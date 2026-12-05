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

public import Papers.arxiv_2206_00655.ClosedLocations
public import Papers.arxiv_2206_00655.OpenBounds
public import Papers.arxiv_2206_00655.OpenClaims
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module provides concrete, non-degenerate (`n = 2`, strictly positive span, nonzero prediction
errors `M > 0`, `Δ > 0`, nontrivial trajectories) witnesses inhabiting the definitions, predicates,
and headline theorem hypotheses of `Papers.arxiv_2206_00655`.
-/

namespace Papers.arxiv_2206_00655

public section

/-- Non-degenerate 2-request instance: `q₀ = (0, 0)`, `q₁ = (-2, 1)`, `q₂ = (3, 2)`. -/
public def witnessInst : Instance 2 where
  req
    | 0 => Request.origin
    | 1 => ⟨-2, 1, by norm_num⟩
    | 2 => ⟨3, 2, by norm_num⟩
  req_zero := rfl

/-- Non-degenerate `LOCATIONS` prediction with nonzero error `M = 1` on `witnessInst`:
`p₀ = 0`, `p₁ = -1`, `p₂ = 4`. -/
public def witnessLocPred : LocationsPred 2 where
  pred
    | 0 => 0
    | 1 => -1
    | 2 => 4
  pred_zero := rfl

/-- Non-degenerate `LF` prediction on `witnessInst` guessing final request index `1` (`q₁ = -2`)
while `q₂ = 3` is an optimal final request, giving nonzero final error `Δ > 0`. -/
public def witnessLFPred : LFPred 2 where
  pred := witnessLocPred.pred
  pred_zero := witnessLocPred.pred_zero
  finalIdx := 1

private theorem witnessInst_leftExt : leftExt witnessInst = -2 := by
  refine le_antisymm (leftExt_le witnessInst 1) ?_
  refine le_leftExt_of_forall witnessInst fun i => ?_
  fin_cases i <;> norm_num [witnessInst]

private theorem witnessInst_rightExt : rightExt witnessInst = 3 := by
  refine le_antisymm ?_ (le_rightExt witnessInst 2)
  refine rightExt_le_of_forall witnessInst fun i => ?_
  fin_cases i <;> norm_num [witnessInst]

private theorem witnessInst_span : span witnessInst = 5 := by
  rw [span_eq_right_sub_left, witnessInst_rightExt, witnessInst_leftExt]
  norm_num

private theorem witnessLocPred_maxErr : maxPredErr witnessInst witnessLocPred = 1 := by
  refine le_antisymm ?_ ?_
  · refine maxPredErr_le_of_forall witnessInst witnessLocPred fun i => ?_
    fin_cases i <;> norm_num [witnessInst, witnessLocPred]
  · have := abs_sub_pred_le_maxPredErr witnessInst witnessLocPred 1
    norm_num [witnessInst, witnessLocPred] at this
    exact this

/-- Joint non-vacuity witness for `FARFIRST`, `NEARFIRST`, `PIVOT`, `lemma_LOCATIONS`,
`theorem_FarFirstBound`, `theorem_NearFirstBound`, and `theorem_PivotBound` on a non-degenerate
2-request instance (`span = 5 > 0`, `M = 1 > 0`, `η = 1/5 > 0`, `closedOpt > 0`, `openOpt > 0`). -/
public theorem witness_main_theorems :
    0 < span witnessInst ∧
    0 < maxPredErr witnessInst witnessLocPred ∧
    0 < closedOpt witnessInst ∧
    0 < openOpt witnessInst ∧
    closedMakespan witnessInst (FARFIRST.traj witnessInst witnessLocPred) ≤
      min (3 * (1 + eta witnessInst witnessLocPred) / 2) 3 * closedOpt witnessInst ∧
    openMakespan witnessInst (NEARFIRST.traj witnessInst witnessLocPred) ≤
      min (nearFirstBound (eta witnessInst witnessLocPred)) 3 * openOpt witnessInst ∧
    openMakespan witnessInst (PIVOT.traj witnessInst witnessLFPred) ≤
      min (pivotBound (eta witnessInst witnessLFPred.toLocationsPred)
        (delta witnessInst witnessLFPred.finalIdx)) 3 * openOpt witnessInst := by
  have hspan : 0 < span witnessInst := by rw [witnessInst_span]; norm_num
  have hM : 0 < maxPredErr witnessInst witnessLocPred := by
    rw [witnessLocPred_maxErr]; norm_num
  have hcopt : 0 < closedOpt witnessInst := by
    linarith [two_mul_span_le_closedOpt witnessInst]
  have hoopt : 0 < openOpt witnessInst := by
    linarith [span_le_openOpt witnessInst]
  exact ⟨hspan, hM, hcopt, hoopt,
    theorem_FarFirstBound witnessInst witnessLocPred hspan,
    theorem_NearFirstBound witnessInst witnessLocPred hspan,
    theorem_PivotBound witnessInst witnessLFPred hspan⟩

/-- Concrete non-degenerate trajectory exhibiting a nontrivial phase `[0, 4]` (`IsPhase`,
`def:phase`, `main.tex:387-389`): moves `0 → 2` on `[0, 2]`, returns `2 → 0` on `[2, 4]`. -/
public noncomputable def witnessPhaseTraj : Trajectory where
  pos t := if t ≤ 0 then 0 else if t ≤ 2 then t else if t ≤ 4 then 4 - t else 0
  pos_zero := by simp
  unit_speed := fun t₁ t₂ h₁ h₂ => by
    have hlip : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        |(if a ≤ 0 then (0 : ℝ) else if a ≤ 2 then a else if a ≤ 4 then 4 - a else 0) -
          (if b ≤ 0 then 0 else if b ≤ 2 then b else if b ≤ 4 then 4 - b else 0)| ≤ b - a := by
      intro a b ha hab
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hlip t₁ t₂ h₁ hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hlip t₂ t₁ h₂ hle

/-- Non-vacuity witness for `IsPhase`: `[0, 4]` is a genuine phase of `witnessPhaseTraj`
reaching position `2` at `t = 2`. -/
public theorem witness_isPhase :
    IsPhase witnessPhaseTraj 0 4 ∧ witnessPhaseTraj.pos 2 = 2 := by
  refine ⟨⟨le_rfl, by norm_num, witnessPhaseTraj.pos_zero, by norm_num [witnessPhaseTraj],
    fun t ht1 ht2 => ?_⟩, by norm_num [witnessPhaseTraj]⟩
  dsimp only [witnessPhaseTraj]
  have hnot0 : ¬ t ≤ 0 := not_le.mpr ht1
  simp only [hnot0, ↓reduceIte]
  split_ifs with h2 h4
  · linarith
  · linarith
  · linarith

/-- Joint non-vacuity witness for `claim_OpenChainSaw_repaired` on `fastFinishExInst` over the
non-degenerate interval `[2, 10]` (`2 < 10`, `M = 4 > 0`), and for
`claim_OpenFastFinish_repaired` on `fastFinishExInst`. -/
public theorem witness_openClaims :
    (∀ t' : ℝ, 2 ≤ t' → t' ≤ 10 →
      openDelayD fastFinishExInst
        (runPlanTraj fastFinishExInst (openLRPlanner fastFinishExPred)) t' ≤
        maxPredErr fastFinishExInst fastFinishExPred) ∧
    openMakespan fastFinishExInst
      (runPlanTraj fastFinishExInst (openLRPlanner fastFinishExPred)) ≤
      openChaseTime fastFinishExInst fastFinishExPred
        (runPlanTraj fastFinishExInst (openLRPlanner fastFinishExPred)) +
      openDelayD fastFinishExInst
        (runPlanTraj fastFinishExInst (openLRPlanner fastFinishExPred))
        (openChaseTime fastFinishExInst fastFinishExPred
          (runPlanTraj fastFinishExInst (openLRPlanner fastFinishExPred))) +
      |leftUnrelOpenGe fastFinishExInst
        (openChaseTime fastFinishExInst fastFinishExPred
          (runPlanTraj fastFinishExInst (openLRPlanner fastFinishExPred))) -
        rightExt fastFinishExInst| := by
  refine ⟨?_, claim_OpenFastFinish_repaired fastFinishExInst fastFinishExPred⟩
  set Q := fastFinishExInst
  set P := fastFinishExPred
  set γ := runPlanTraj Q (openLRPlanner P)
  have hi3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by fin_cases i <;> simp
  have hQ0 : Q.req 0 = Request.origin := fastFinishExInst_req_zero
  have hQ1p : (Q.req 1).pos = 1 := fastFinishExInst_req_one_pos
  have hQ1r : (Q.req 1).rel = 10 := fastFinishExInst_req_one_rel
  have hQ2p : (Q.req 2).pos = 5 := fastFinishExInst_req_two_pos
  have hQ2r : (Q.req 2).rel = 0 := fastFinishExInst_req_two_rel
  refine claim_OpenChainSaw_repaired Q P (by norm_num) (by norm_num) (fun i => ?_)
    ⟨1, by rw [hQ1r]⟩ ?_
  · rcases hi3 i with rfl | rfl | rfl
    · left; rw [hQ0]; norm_num
    · right; rw [hQ1r]
    · left; rw [hQ2r]; norm_num
  · have hM_ge : (4 : ℝ) ≤ maxPredErr Q P := by
      have := abs_sub_pred_le_maxPredErr Q P 1
      rw [hQ1p, show P.pred 1 = 5 from fastFinishExPred_pred_one] at this
      norm_num at this
      exact this
    have habs : |γ.pos 2| ≤ 2 := γ.abs_pos_le (by norm_num)
    rw [abs_le] at habs
    have hnot1 : ¬ (Q.req 1).ServedBy γ 2 := by
      rintro ⟨s, hs1, hs2, _⟩; rw [hQ1r] at hs1; linarith
    have hLO_le_pos : leftOut Q γ 2 ≤ γ.pos 2 := leftOut_le_pos Q γ 2
    have hLO_le_1 : leftOut Q γ 2 ≤ 1 := by
      have hle := leftOut_le_of_not_served Q γ 2 hnot1
      rw [hQ1p] at hle; exact hle
    have hR : rightExt Q = 5 := by
      refine le_antisymm ?_ ?_
      · refine rightExt_le_of_forall Q fun i => ?_
        rcases hi3 i with rfl | rfl | rfl
        · rw [hQ0]; norm_num
        · rw [hQ1p]; norm_num
        · rw [hQ2p]
      · have hle := le_rightExt Q 2
        rw [hQ2p] at hle; exact hle
    have hLU2 : leftUnrelOpenGe Q 2 = 1 := by
      rw [leftUnrelOpenGe_eq_leftUnrelGe]
      refine le_antisymm ?_ ?_
      · have hle := leftUnrelGe_le_of_rel_ge Q (rightExt Q) 2 (i := 1) (by rw [hQ1r]; norm_num)
        rw [hQ1p] at hle; exact hle
      · refine le_leftUnrelGe_of_forall Q (rightExt Q) 2 1 (by rw [hR]; norm_num) fun i hi => ?_
        rcases hi3 i with rfl | rfl | rfl
        · rw [hQ0] at hi; norm_num at hi
        · rw [hQ1p]
        · rw [hQ2r] at hi; norm_num at hi
    rw [openDelayD_eq, hLU2, abs_of_nonneg (sub_nonneg.mpr hLO_le_pos),
      abs_of_nonpos (sub_nonpos.mpr hLO_le_1)]
    have h0_serv : (Q.req 0).ServedBy γ 2 :=
      ⟨0, by rw [hQ0]; simp, by norm_num, by rw [hQ0]; simp [γ.pos_zero]⟩
    have hcases : γ.pos 2 ≤ 1 ∨ 1 ≤ γ.pos 2 := le_total _ _
    rcases hcases with hle | hge
    · have hLO_ge_pos : γ.pos 2 ≤ leftOut Q γ 2 := by
        refine le_leftOut_of_forall Q γ 2 le_rfl fun i hi => ?_
        rcases hi3 i with rfl | rfl | rfl
        · exact absurd h0_serv hi
        · rw [hQ1p]; linarith
        · rw [hQ2p]; linarith
      linarith
    · have hLO_ge_1 : 1 ≤ leftOut Q γ 2 := by
        refine le_leftOut_of_forall Q γ 2 hge fun i hi => ?_
        rcases hi3 i with rfl | rfl | rfl
        · exact absurd h0_serv hi
        · rw [hQ1p]
        · rw [hQ2p]; norm_num
      linarith

end

end Papers.arxiv_2206_00655
