module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Line Search for an Oblivious Moving Target", arXiv:2211.03686,
   https://arxiv.org/abs/2211.03686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03686.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `FullKnowledge` Model (Section 2)

Formalizes Section 2 (`sec:full_knowledge`) of
*Line Search for an Oblivious Moving Target* (`arXiv:2211.03686`), where the robot knows both the
target's initial distance `d` and speed `v`, but not which side of the origin it starts on:

- Section 2.1 (`sec:full_knowledge_away`): Algorithm 1 (`fullKnowledgeAwayAlg`) and Theorem 1
  (`thm:full_knowledge_away`), establishing the optimal competitive ratio `1 + 2 / (1 - v)`.
- Section 2.2 (`sec:full_knowledge_toward`): Algorithm 2 (`fullKnowledgeTowardAlg`), Theorem 2
  (`thm:full_knowledge_toward_upper`), Theorem 3 (`thm:full_knowledge_toward_lower`), Theorem 4
  (`thm:waiting`), and Remark 1 (`rmk:waiting`), establishing the optimal competitive ratio
  `1 + 2 / (1 + v)` for `v < 1` and `1 + 1 / v` (achieved by waiting at the origin) for `v ≥ 1`.
-/

public section

namespace Papers.arxiv_2211_03686

open scoped ENNReal

/-! ### Section 2.1: `FullKnowledge/Away` -/

/-- Algorithm 1 (`alg:full_knowledge_away`): move right for time `d / (1 - v)` and then reverse
direction forever. -/
noncomputable def fullKnowledgeAwayAlg (d v : ℝ) (hd : 0 < d) (hv1 : v < 1) : RobotTrajectory :=
  oneTurnTrajectory (d / (1 - v)) (div_nonneg hd.le (by linarith))

/-- Upper bound of Theorem 1 (`thm:full_knowledge_away`): Algorithm 1 achieves competitive ratio at
most `1 + 2 / (1 - v)` for `0 < d` and `0 ≤ v < 1`. -/
theorem fullKnowledgeAwayAlg_cr_le {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    crFullKnowledgeAway (fullKnowledgeAwayAlg d v hd hv1) d v ≤
      ENNReal.ofReal (1 + 2 / (1 - v)) := by
  have h1v : 0 < 1 - v := by linarith
  rw [crFullKnowledgeAway_le_iff]
  intro s
  cases s with
  | right =>
    set t := d / (1 - v)
    have ht0 : 0 ≤ t := div_nonneg hd.le h1v.le
    have heq : (fullKnowledgeAwayAlg d v hd hv1).pos t = Side.right.sign * (d + v * t) := by
      rw [fullKnowledgeAwayAlg, oneTurnTrajectory_pos_of_le _ le_rfl]
      simp only [Side.sign_right, one_mul, t]
      field_simp
      ring
    refine instanceRatio_away_le_of_eq hd hv0 hv1 ht0 heq ?_
    have hval : t * (1 - v) / d = 1 := by
      simp only [t]
      field_simp
    rw [hval]
    have hpos : 0 < 2 / (1 - v) := div_pos (by norm_num) h1v
    linarith
  | left =>
    set t := d / (1 - v) + 2 * d / (1 - v) ^ 2
    have hge : d / (1 - v) ≤ t := by
      have : 0 ≤ 2 * d / (1 - v) ^ 2 := by positivity
      linarith
    have ht0 : 0 ≤ t := le_trans (div_nonneg hd.le h1v.le) hge
    have heq : (fullKnowledgeAwayAlg d v hd hv1).pos t = Side.left.sign * (d + v * t) := by
      rw [fullKnowledgeAwayAlg, oneTurnTrajectory_pos_of_ge _ hge]
      simp only [Side.sign_left, neg_one_mul, t]
      field_simp
      ring
    refine instanceRatio_away_le_of_eq hd hv0 hv1 ht0 heq ?_
    have hval : t * (1 - v) / d = 1 + 2 / (1 - v) := by
      simp only [t]
      field_simp
    exact hval.le

/-- Lower bound of Theorem 1 (`thm:full_knowledge_away`): every valid trajectory has competitive
ratio at least `1 + 2 / (1 - v)` in `FullKnowledge/Away`. -/
theorem fullKnowledgeAway_cr_ge (X : RobotTrajectory) {d v : ℝ}
    (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ENNReal.ofReal (1 + 2 / (1 - v)) ≤ crFullKnowledgeAway X d v := by
  have h1v : 0 < 1 - v := by linarith
  have hopt_r := optimalTime_awayTarget .right hd hv0 hv1
  have hopt_l := optimalTime_awayTarget .left hd hv0 hv1
  have hopt_pos : 0 < d / (1 - v) := div_pos hd h1v
  by_cases hfin_r : meetingTime X (awayTarget .right d v) < ⊤
  · by_cases hfin_l : meetingTime X (awayTarget .left d v) < ⊤
    · obtain ⟨tr, htr0, hmtr, heqr⟩ := exists_meeting_eq_of_lt_top hfin_r
      obtain ⟨tl, htl0, hmtl, heql⟩ := exists_meeting_eq_of_lt_top hfin_l
      simp only [awayTarget_pos, Side.sign_right, one_mul] at heqr
      simp only [awayTarget_pos, Side.sign_left, neg_one_mul] at heql
      have htr_ge : d / (1 - v) ≤ tr := by
        have habs := X.abs_pos_le htr0
        rw [heqr, abs_of_nonneg (by positivity)] at habs
        rw [div_le_iff₀ h1v]
        linarith
      have htl_ge : d / (1 - v) ≤ tl := by
        have habs := X.abs_pos_le htl0
        rw [heql, abs_neg, abs_of_nonneg (by positivity)] at habs
        rw [div_le_iff₀ h1v]
        linarith
      rcases le_total tr tl with hle | hle
      · have hlip := X.sub_le_of_le htr0 hle
        rw [heqr, heql] at hlip
        have hbound : (1 + 2 / (1 - v)) * (d / (1 - v)) ≤ tl := by
          have h1 : (1 - v) * tl ≥ 2 * d + (1 + v) * tr := by linarith
          have h2 : (1 + v) * (d / (1 - v)) ≤ (1 + v) * tr :=
            mul_le_mul_of_nonneg_left htr_ge (by linarith)
          have h3 : (1 - v) * ((1 + 2 / (1 - v)) * (d / (1 - v))) =
              2 * d + (1 + v) * (d / (1 - v)) := by
            field_simp
            ring
          nlinarith
        refine le_trans ?_ (le_crFullKnowledgeAway X .left d v)
        rw [instanceRatio_eq_of_meetingTime_eq hmtl hopt_l hopt_pos]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hopt_pos).mpr hbound)
      · have hlip := X.sub_le_of_le' htl0 hle
        rw [heqr, heql] at hlip
        have hbound : (1 + 2 / (1 - v)) * (d / (1 - v)) ≤ tr := by
          have h1 : (1 - v) * tr ≥ 2 * d + (1 + v) * tl := by linarith
          have h2 : (1 + v) * (d / (1 - v)) ≤ (1 + v) * tl :=
            mul_le_mul_of_nonneg_left htl_ge (by linarith)
          have h3 : (1 - v) * ((1 + 2 / (1 - v)) * (d / (1 - v))) =
              2 * d + (1 + v) * (d / (1 - v)) := by
            field_simp
            ring
          nlinarith
        refine le_trans ?_ (le_crFullKnowledgeAway X .right d v)
        rw [instanceRatio_eq_of_meetingTime_eq hmtr hopt_r hopt_pos]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hopt_pos).mpr hbound)
    · rw [not_lt, top_le_iff] at hfin_l
      refine le_trans le_top ?_
      rw [← instanceRatio_eq_top_of_meetingTime_eq_top hfin_l hopt_l]
      exact le_crFullKnowledgeAway X .left d v
  · rw [not_lt, top_le_iff] at hfin_r
    refine le_trans le_top ?_
    rw [← instanceRatio_eq_top_of_meetingTime_eq_top hfin_r hopt_r]
    exact le_crFullKnowledgeAway X .right d v

/-- Theorem 1 (`thm:full_knowledge_away`): Algorithm 1 achieves exact competitive ratio
`1 + 2 / (1 - v)`. -/
theorem fullKnowledgeAwayAlg_cr_eq {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    crFullKnowledgeAway (fullKnowledgeAwayAlg d v hd hv1) d v =
      ENNReal.ofReal (1 + 2 / (1 - v)) :=
  le_antisymm (fullKnowledgeAwayAlg_cr_le hd hv0 hv1)
    (fullKnowledgeAway_cr_ge _ hd hv0 hv1)

/-- Optimality of Algorithm 1 in `FullKnowledge/Away`: the infimum competitive ratio over all
trajectories is `1 + 2 / (1 - v)`. -/
theorem fullKnowledgeAway_optimal_cr {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (⨅ X : RobotTrajectory, crFullKnowledgeAway X d v) =
      ENNReal.ofReal (1 + 2 / (1 - v)) :=
  le_antisymm
    (iInf_le_of_le (fullKnowledgeAwayAlg d v hd hv1) (fullKnowledgeAwayAlg_cr_le hd hv0 hv1))
    (le_iInf fun X ↦ fullKnowledgeAway_cr_ge X hd hv0 hv1)

/-- Section 4.1 observation (line 605): if an upper bound `vHat < 1` on the target's speed `v` is
known, running Algorithm 1 with speed parameter `vHat` achieves competitive ratio at most
`1 + 2 / (1 - vHat)`. -/
theorem fullKnowledgeAwayAlg_of_speed_upper_bound {d v vHat : ℝ}
    (hd : 0 < d) (hv0 : 0 ≤ v) (hvle : v ≤ vHat) (hvHat : vHat < 1) :
    crFullKnowledgeAway (fullKnowledgeAwayAlg d vHat hd hvHat) d v ≤
      ENNReal.ofReal (1 + 2 / (1 - vHat)) := by
  have hv1 : v < 1 := lt_of_le_of_lt hvle hvHat
  have h1v : 0 < 1 - v := by linarith
  have h1vh : 0 < 1 - vHat := by linarith
  rw [crFullKnowledgeAway_le_iff]
  intro s
  cases s with
  | right =>
    set t := d / (1 - v)
    have ht_le : t ≤ d / (1 - vHat) :=
      div_le_div_of_nonneg_left hd.le h1vh (by linarith)
    have ht0 : 0 ≤ t := div_nonneg hd.le h1v.le
    have heq : (fullKnowledgeAwayAlg d vHat hd hvHat).pos t = Side.right.sign * (d + v * t) := by
      rw [fullKnowledgeAwayAlg, oneTurnTrajectory_pos_of_le _ ht_le]
      simp only [Side.sign_right, one_mul, t]
      field_simp
      ring
    refine instanceRatio_away_le_of_eq hd hv0 hv1 ht0 heq ?_
    have hval : t * (1 - v) / d = 1 := by simp only [t]; field_simp
    rw [hval]
    have hpos : 0 < 2 / (1 - vHat) := div_pos (by norm_num) h1vh
    linarith
  | left =>
    set L := d / (1 - vHat)
    set t := (d + 2 * L) / (1 - v)
    have hge : L ≤ t := by
      rw [le_div_iff₀ h1v]
      have hL_pos : 0 < L := div_pos hd h1vh
      nlinarith
    have ht0 : 0 ≤ t := le_trans (div_nonneg hd.le h1vh.le) hge
    have heq : (fullKnowledgeAwayAlg d vHat hd hvHat).pos t = Side.left.sign * (d + v * t) := by
      rw [fullKnowledgeAwayAlg, oneTurnTrajectory_pos_of_ge _ hge]
      simp only [Side.sign_left, neg_one_mul, t, L]
      field_simp
      ring
    refine instanceRatio_away_le_of_eq hd hv0 hv1 ht0 heq ?_
    have hval : t * (1 - v) / d = 1 + 2 / (1 - vHat) := by
      simp only [t, L]
      field_simp
    exact hval.le

/-! ### Section 2.2: `FullKnowledge/Toward` -/

/-- Algorithm 2 (`alg:full_knowledge_toward`): move right for time `d / (1 + v)` and then reverse
direction forever. -/
noncomputable def fullKnowledgeTowardAlg (d v : ℝ) (hd : 0 < d) (hv0 : 0 ≤ v) : RobotTrajectory :=
  oneTurnTrajectory (d / (1 + v)) (div_nonneg hd.le (by linarith))

/-- Theorem 2 (`thm:full_knowledge_toward_upper`): Algorithm 2 achieves competitive ratio at most
`1 + 2 / (1 + v)` for all `d > 0` and `v ≥ 0`. -/
theorem fullKnowledgeTowardAlg_cr_le {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) :
    crFullKnowledgeToward (fullKnowledgeTowardAlg d v hd hv0) d v ≤
      ENNReal.ofReal (1 + 2 / (1 + v)) := by
  have h1v : 0 < 1 + v := by linarith
  rw [crFullKnowledgeToward_le_iff]
  intro s
  cases s with
  | right =>
    set t := d / (1 + v)
    have ht0 : 0 ≤ t := div_nonneg hd.le h1v.le
    have heq : (fullKnowledgeTowardAlg d v hd hv0).pos t = Side.right.sign * (d - v * t) := by
      rw [fullKnowledgeTowardAlg, oneTurnTrajectory_pos_of_le _ le_rfl]
      simp only [Side.sign_right, one_mul, t]
      field_simp
      ring
    refine instanceRatio_toward_le_of_eq hd hv0 ht0 heq ?_
    have hval : t * (1 + v) / d = 1 := by simp only [t]; field_simp
    rw [hval]
    have hpos : 0 < 2 / (1 + v) := div_pos (by norm_num) h1v
    linarith
  | left =>
    set t := d / (1 + v) + 2 * d / (1 + v) ^ 2
    have hge : d / (1 + v) ≤ t := by
      have : 0 ≤ 2 * d / (1 + v) ^ 2 := by positivity
      linarith
    have ht0 : 0 ≤ t := le_trans (div_nonneg hd.le h1v.le) hge
    have heq : (fullKnowledgeTowardAlg d v hd hv0).pos t = Side.left.sign * (d - v * t) := by
      rw [fullKnowledgeTowardAlg, oneTurnTrajectory_pos_of_ge _ hge]
      simp only [Side.sign_left, neg_one_mul, t]
      field_simp
      ring
    refine instanceRatio_toward_le_of_eq hd hv0 ht0 heq ?_
    have hval : t * (1 + v) / d = 1 + 2 / (1 + v) := by
      simp only [t]
      field_simp
    exact hval.le

/-- Core pairwise meeting-time lower bound for `FullKnowledge/Toward`: if `X` catches both sides at
times `tr` and `tl`, then `(1 + v) * max tr tl + (v - 1) * min tr tl ≥ 2 * d`. -/
private lemma toward_pair_ineq (X : RobotTrajectory) {d v tr tl : ℝ}
    (htr0 : 0 ≤ tr) (htl0 : 0 ≤ tl)
    (heqr : X.pos tr = d - v * tr) (heql : X.pos tl = -(d - v * tl)) :
    2 * d ≤ (1 + v) * max tr tl + (v - 1) * min tr tl := by
  rcases le_total tr tl with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]
    have hlip := X.sub_le_of_le htr0 hle
    rw [heqr, heql] at hlip
    linarith
  · rw [max_eq_left hle, min_eq_right hle]
    have hlip := X.sub_le_of_le' htl0 hle
    rw [heqr, heql] at hlip
    linarith

/-- Theorem 3 (`thm:full_knowledge_toward_lower`): for `0 ≤ v < 1` (in fact `0 ≤ v ≤ 1`), every
online trajectory has competitive ratio at least `1 + 2 / (1 + v)` in `FullKnowledge/Toward`. -/
theorem fullKnowledgeToward_cr_ge_of_lt_one (X : RobotTrajectory) {d v : ℝ}
    (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ENNReal.ofReal (1 + 2 / (1 + v)) ≤ crFullKnowledgeToward X d v := by
  have h1v : 0 < 1 + v := by linarith
  have hopt_r := optimalTime_towardTarget .right hd hv0
  have hopt_l := optimalTime_towardTarget .left hd hv0
  have hopt_pos : 0 < d / (1 + v) := div_pos hd h1v
  by_cases hfin_r : meetingTime X (towardTarget .right d v) < ⊤
  · by_cases hfin_l : meetingTime X (towardTarget .left d v) < ⊤
    · obtain ⟨tr, htr0, hmtr, heqr⟩ := exists_meeting_eq_of_lt_top hfin_r
      obtain ⟨tl, htl0, hmtl, heql⟩ := exists_meeting_eq_of_lt_top hfin_l
      simp only [towardTarget_pos, Side.sign_right, one_mul] at heqr
      simp only [towardTarget_pos, Side.sign_left, neg_one_mul] at heql
      have htr_ge : d / (1 + v) ≤ tr := by
        have habs := X.abs_pos_le htr0
        rw [heqr] at habs
        rw [div_le_iff₀ h1v]
        linarith [le_abs_self (d - v * tr)]
      have htl_ge : d / (1 + v) ≤ tl := by
        have habs := X.abs_pos_le htl0
        rw [heql, abs_neg] at habs
        rw [div_le_iff₀ h1v]
        linarith [le_abs_self (d - v * tl)]
      have hmin_ge : d / (1 + v) ≤ min tr tl := le_min htr_ge htl_ge
      have hpair := toward_pair_ineq X htr0 htl0 heqr heql
      have hmax_ge : (1 + 2 / (1 + v)) * (d / (1 + v)) ≤ max tr tl := by
        have h1 : (v - 1) * min tr tl ≤ (v - 1) * (d / (1 + v)) :=
          mul_le_mul_of_nonpos_left hmin_ge (by linarith)
        have h2 : (1 + v) * ((1 + 2 / (1 + v)) * (d / (1 + v))) + (v - 1) * (d / (1 + v)) =
            2 * d := by
          field_simp
          ring
        nlinarith
      rcases le_total tr tl with hle | hle
      · rw [max_eq_right hle] at hmax_ge
        refine le_trans ?_ (le_crFullKnowledgeToward X .left d v)
        rw [instanceRatio_eq_of_meetingTime_eq hmtl hopt_l hopt_pos]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hopt_pos).mpr hmax_ge)
      · rw [max_eq_left hle] at hmax_ge
        refine le_trans ?_ (le_crFullKnowledgeToward X .right d v)
        rw [instanceRatio_eq_of_meetingTime_eq hmtr hopt_r hopt_pos]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hopt_pos).mpr hmax_ge)
    · rw [not_lt, top_le_iff] at hfin_l
      refine le_trans le_top ?_
      rw [← instanceRatio_eq_top_of_meetingTime_eq_top hfin_l hopt_l]
      exact le_crFullKnowledgeToward X .left d v
  · rw [not_lt, top_le_iff] at hfin_r
    refine le_trans le_top ?_
    rw [← instanceRatio_eq_top_of_meetingTime_eq_top hfin_r hopt_r]
    exact le_crFullKnowledgeToward X .right d v

/-- Optimality of Algorithm 2 in `FullKnowledge/Toward` for `0 ≤ v < 1` (and `v = 1`):
Algorithm 2 attains the optimal competitive ratio `1 + 2 / (1 + v)`. -/
theorem fullKnowledgeTowardAlg_optimal {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    crFullKnowledgeToward (fullKnowledgeTowardAlg d v hd hv0) d v =
        ENNReal.ofReal (1 + 2 / (1 + v)) ∧
      (⨅ X : RobotTrajectory, crFullKnowledgeToward X d v) =
        ENNReal.ofReal (1 + 2 / (1 + v)) := by
  constructor
  · exact le_antisymm (fullKnowledgeTowardAlg_cr_le hd hv0)
      (fullKnowledgeToward_cr_ge_of_lt_one _ hd hv0 hv1)
  · exact le_antisymm
      (iInf_le_of_le (fullKnowledgeTowardAlg d v hd hv0) (fullKnowledgeTowardAlg_cr_le hd hv0))
      (le_iInf fun X ↦ fullKnowledgeToward_cr_ge_of_lt_one X hd hv0 hv1)

/-- Exact instance ratio of the waiting algorithm for any `Toward` target (`d > 0`, `v > 0`):
it catches the target at `t = d / v`, giving ratio `1 + 1 / v`. -/
theorem waitingTrajectory_instanceRatio_toward (s : Side) {d v : ℝ} (hd : 0 < d) (hv : 0 < v) :
    instanceRatio waitingTrajectory (towardTarget s d v) = ENNReal.ofReal (1 + 1 / v) := by
  have h1v : 0 < 1 + v := by linarith
  have hopt := optimalTime_towardTarget s hd hv.le
  have hopt_pos : 0 < d / (1 + v) := div_pos hd h1v
  apply le_antisymm
  · refine instanceRatio_toward_le_of_eq hd hv.le (div_nonneg hd.le hv.le) ?_ ?_
    · simp only [waitingTrajectory_pos]
      have hzero : d - v * (d / v) = 0 := by field_simp; ring
      rw [hzero, mul_zero]
    · have hval : d / v * (1 + v) / d = 1 + 1 / v := by field_simp; ring
      exact hval.le
  · refine le_instanceRatio_of_forall_eq hopt hopt_pos fun t _ heq ↦ ?_
    simp only [waitingTrajectory_pos, towardTarget_pos] at heq
    have hzero : d - v * t = 0 := by
      cases s <;> simp at heq <;> linarith
    have ht : t = d / v := by
      have : v * t = d := by linarith
      field_simp
      linarith
    have hval : (1 + 1 / v) * (d / (1 + v)) = d / v := by field_simp; ring
    rw [hval, ht]

/-- Exact ratio for the waiting algorithm in `FullKnowledge/Toward` for all `v > 0`. -/
theorem waitingTrajectory_crFullKnowledgeToward {d v : ℝ} (hd : 0 < d) (hv : 0 < v) :
    crFullKnowledgeToward waitingTrajectory d v = ENNReal.ofReal (1 + 1 / v) := by
  apply le_antisymm
  · rw [crFullKnowledgeToward_le_iff]
    exact fun s ↦ (waitingTrajectory_instanceRatio_toward s hd hv).le
  · exact le_trans (waitingTrajectory_instanceRatio_toward .right hd hv).ge
      (le_crFullKnowledgeToward waitingTrajectory .right d v)

/-- Remark 1 (`rmk:waiting`): because `waitingTrajectory` makes no use of `d` or `v`, it achieves
competitive ratio `1 + 1 / v` in `NoDistance/Toward` (for every `v > 0`) as well. -/
theorem waitingTrajectory_crNoDistanceToward {v : ℝ} (hv : 0 < v) :
    crNoDistanceToward waitingTrajectory v = ENNReal.ofReal (1 + 1 / v) := by
  apply le_antisymm
  · rw [crNoDistanceToward_le_iff]
    intro s d hd
    exact (waitingTrajectory_instanceRatio_toward s (by linarith) hv).le
  · exact le_trans (waitingTrajectory_instanceRatio_toward .right zero_lt_one hv).ge
      (le_crNoDistanceToward waitingTrajectory .right le_rfl v)

/-- Lower bound of Theorem 4 (`thm:waiting`): whenever `v ≥ 1`, every online trajectory has
competitive ratio at least `1 + 1 / v` in `FullKnowledge/Toward`. -/
theorem fullKnowledgeToward_cr_ge_of_one_le (X : RobotTrajectory) {d v : ℝ}
    (hd : 0 < d) (hv1 : 1 ≤ v) :
    ENNReal.ofReal (1 + 1 / v) ≤ crFullKnowledgeToward X d v := by
  have hv : 0 < v := by linarith
  have h1v : 0 < 1 + v := by linarith
  have hopt_r := optimalTime_towardTarget .right hd hv.le
  have hopt_l := optimalTime_towardTarget .left hd hv.le
  have hopt_pos : 0 < d / (1 + v) := div_pos hd h1v
  by_cases hfin_r : meetingTime X (towardTarget .right d v) < ⊤
  · by_cases hfin_l : meetingTime X (towardTarget .left d v) < ⊤
    · obtain ⟨tr, htr0, hmtr, heqr⟩ := exists_meeting_eq_of_lt_top hfin_r
      obtain ⟨tl, htl0, hmtl, heql⟩ := exists_meeting_eq_of_lt_top hfin_l
      simp only [towardTarget_pos, Side.sign_right, one_mul] at heqr
      simp only [towardTarget_pos, Side.sign_left, neg_one_mul] at heql
      have hpair := toward_pair_ineq X htr0 htl0 heqr heql
      have hmin_le : min tr tl ≤ max tr tl := min_le_max
      have hmax_ge : (1 + 1 / v) * (d / (1 + v)) ≤ max tr tl := by
        have h1 : (v - 1) * min tr tl ≤ (v - 1) * max tr tl :=
          mul_le_mul_of_nonneg_left hmin_le (by linarith)
        have h2 : 2 * d ≤ 2 * v * max tr tl := by linarith
        have h3 : (1 + 1 / v) * (d / (1 + v)) = d / v := by field_simp; ring
        rw [h3, div_le_iff₀ hv]
        linarith
      rcases le_total tr tl with hle | hle
      · rw [max_eq_right hle] at hmax_ge
        refine le_trans ?_ (le_crFullKnowledgeToward X .left d v)
        rw [instanceRatio_eq_of_meetingTime_eq hmtl hopt_l hopt_pos]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hopt_pos).mpr hmax_ge)
      · rw [max_eq_left hle] at hmax_ge
        refine le_trans ?_ (le_crFullKnowledgeToward X .right d v)
        rw [instanceRatio_eq_of_meetingTime_eq hmtr hopt_r hopt_pos]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hopt_pos).mpr hmax_ge)
    · rw [not_lt, top_le_iff] at hfin_l
      refine le_trans le_top ?_
      rw [← instanceRatio_eq_top_of_meetingTime_eq_top hfin_l hopt_l]
      exact le_crFullKnowledgeToward X .left d v
  · rw [not_lt, top_le_iff] at hfin_r
    refine le_trans le_top ?_
    rw [← instanceRatio_eq_top_of_meetingTime_eq_top hfin_r hopt_r]
    exact le_crFullKnowledgeToward X .right d v

/-- Theorem 4 (`thm:waiting`): whenever `v ≥ 1`, the waiting algorithm achieves the optimal
competitive ratio `1 + 1 / v` in `FullKnowledge/Toward`. -/
theorem waitingTrajectory_optimal_of_one_le {d v : ℝ} (hd : 0 < d) (hv1 : 1 ≤ v) :
    crFullKnowledgeToward waitingTrajectory d v = ENNReal.ofReal (1 + 1 / v) ∧
      (⨅ X : RobotTrajectory, crFullKnowledgeToward X d v) = ENNReal.ofReal (1 + 1 / v) := by
  have hv : 0 < v := by linarith
  refine ⟨waitingTrajectory_crFullKnowledgeToward hd hv, le_antisymm ?_ ?_⟩
  · exact iInf_le_of_le waitingTrajectory (waitingTrajectory_crFullKnowledgeToward hd hv).le
  · exact le_iInf fun X ↦ fullKnowledgeToward_cr_ge_of_one_le X hd hv1

end Papers.arxiv_2211_03686
