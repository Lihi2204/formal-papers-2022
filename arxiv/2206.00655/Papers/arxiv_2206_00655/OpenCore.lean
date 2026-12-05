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

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open Online TSP Algorithms (`NEARFIRST`, `PIVOT`), Robustness, and Delay Bound

This module formalizes Algorithms 2 (`alg:NearFirst`, `main.tex:459-486`) and 3
(`alg:Pivot`, `main.tex:541-565`) together with Lemmas `lem:OpenRobustness`
(`main.tex:507-510, 762-791`) and `lem:OpenDelay` (`main.tex:511-517, 792-880`) of
Gouleakis, Lakis, and Shahkarami, *"Learning-Augmented Algorithms for Online TSP on the
Line"* (`arXiv:2206.00655`).

## Main definitions

* `openLRPlanner`: shared causal left-to-right unit-speed planner for `NEARFIRST` and `PIVOT`.
* `NEARFIRST`: causal `LocationsAlg` (`alg:NearFirst`) for open online TSP under `LOCATIONS`.
* `PIVOT`: causal `LFAlg` (`alg:Pivot`) for open online TSP under `LF`.
* `openDelayD`: the delay potential `D(t) = |pos(t) - L_O(t)| + |L_O(t) - L_U[t]|` from
  Appendix B (`main.tex:803`).

## Main results

* `NEARFIRST_feasibleOpen`, `PIVOT_feasibleOpen`: open feasibility on all instances.
* `lemma_OpenRobustness_nearFirst`, `lemma_OpenRobustness_pivot`: Lemma `lem:OpenRobustness`
  (unconditional `3`-robustness).
* `openLR_delay`, `lemma_OpenDelay_nearFirst`, `lemma_OpenDelay_pivot`: Lemma `lem:OpenDelay`
  (`|ALG| - |OPT| ≤ M + d`).
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Reflection helpers for `LFPred` and `IsOptFinalReq` -/

/-- Reflect an `LF` prediction across the origin (keeping the same final index `f'`). -/
@[expose] public def reflectLFPred {n : ℕ} (P : LFPred n) : LFPred n where
  pred i := -P.pred i
  pred_zero := by simp [P.pred_zero]
  finalIdx := P.finalIdx

public theorem reflectLFPred_pred {n : ℕ} (P : LFPred n) (i : Fin (n + 1)) :
    (reflectLFPred P).pred i = -P.pred i := rfl

public theorem reflectLFPred_finalIdx {n : ℕ} (P : LFPred n) :
    (reflectLFPred P).finalIdx = P.finalIdx := rfl

public theorem reflectLFPred_toLocationsPred {n : ℕ} (P : LFPred n) :
    (reflectLFPred P).toLocationsPred = reflectPred P.toLocationsPred := rfl

public theorem isOptFinalReq_reflect {n : ℕ} {Q : Instance n} {f : Fin (n + 1)} :
    IsOptFinalReq (reflectInst Q) f ↔ IsOptFinalReq Q f := by
  constructor <;> rintro ⟨γ, hvalid, hpos, hrel⟩
  · refine ⟨γ.reflect, ?_, ?_, ?_⟩
    · rw [openOpt_reflect] at hvalid
      have h := (reflect_isOpenValid (Q := Q) (γ := γ.reflect) (T := openOpt Q)).mp
      have hrr : γ.reflect.reflect = γ := by ext t; simp [Trajectory.reflect_pos]
      rw [hrr] at h
      exact h hvalid
    · rw [openOpt_reflect] at hpos
      change -γ.pos (openOpt Q) = (Q.req f).pos
      rw [hpos, reflectInst_req]; simp
    · rw [openOpt_reflect] at hrel
      exact hrel
  · refine ⟨γ.reflect, ?_, ?_, ?_⟩
    · rw [openOpt_reflect]
      exact reflect_isOpenValid.mpr hvalid
    · rw [openOpt_reflect]
      change -γ.pos (openOpt Q) = -(Q.req f).pos
      rw [hpos]
    · rw [openOpt_reflect]
      exact hrel

public theorem finalErr_reflect {n : ℕ} (Q : Instance n) (f' : Fin (n + 1)) :
    finalErr (reflectInst Q) f' = finalErr Q f' := by
  rw [finalErr_eq_sInf, finalErr_eq_sInf]
  congr 1; ext d
  constructor <;> rintro ⟨f, hf, rfl⟩
  · refine ⟨f, isOptFinalReq_reflect.mp hf, ?_⟩
    change |-(Q.req f').pos - -(Q.req f).pos| = |(Q.req f').pos - (Q.req f).pos|
    rw [← abs_neg]; congr 1; ring
  · refine ⟨f, isOptFinalReq_reflect.mpr hf, ?_⟩
    change |(Q.req f').pos - (Q.req f).pos| = |-(Q.req f').pos - -(Q.req f).pos|
    rw [← abs_neg]; congr 1; ring

public theorem delta_reflect {n : ℕ} (Q : Instance n) (f' : Fin (n + 1)) :
    delta (reflectInst Q) f' = delta Q f' := by
  rw [delta_eq_div, delta_eq_div, finalErr_reflect, span_reflect]

/-! ### Shared left-to-right open planner, `NEARFIRST`, and `PIVOT` -/

/-- Minimum predicted location among a nonempty set `U` of unreleased requests. -/
@[expose] public noncomputable def openMinPred {n : ℕ} (P : LocationsPred n)
    (U : Finset (Fin (n + 1))) (hU : U.Nonempty) : ℝ :=
  U.inf' hU P.pred

public theorem openMinPred_eq_inf' {n : ℕ} (P : LocationsPred n)
    (U : Finset (Fin (n + 1))) (hU : U.Nonempty) :
    openMinPred P U hU = U.inf' hU P.pred := rfl

public theorem openMinPred_le {n : ℕ} (P : LocationsPred n) {U : Finset (Fin (n + 1))}
    (hU : U.Nonempty) {i : Fin (n + 1)} (hi : i ∈ U) :
    openMinPred P U hU ≤ P.pred i :=
  Finset.inf'_le P.pred hi

public theorem exists_eq_openMinPred {n : ℕ} (P : LocationsPred n) {U : Finset (Fin (n + 1))}
    (hU : U.Nonempty) :
    ∃ j ∈ U, P.pred j = openMinPred P U hU := by
  obtain ⟨j, hjU, hjmin⟩ := Finset.exists_min_image U P.pred hU
  refine ⟨j, hjU, le_antisymm ?_ (openMinPred_le P hU hjU)⟩
  exact Finset.le_inf' hU P.pred fun i hi => hjmin i hi

public theorem openMinPred_mono {n : ℕ} (P : LocationsPred n) {U₁ U₂ : Finset (Fin (n + 1))}
    (hU₁ : U₁.Nonempty) (hU₂ : U₂.Nonempty) (hsub : U₁ ⊆ U₂) :
    openMinPred P U₂ hU₂ ≤ openMinPred P U₁ hU₁ := by
  exact Finset.le_inf' hU₁ P.pred fun i hi => openMinPred_le P hU₂ (hsub hi)

/-- Shared left-to-right causal step planner for `NEARFIRST` (`alg:NearFirst`) and
`PIVOT` (`alg:Pivot`):
- while unreleased requests `U` remain: `move(min(P' ∪ O)) ⊕ move(min(P'))`;
- once `U = ∅`: if `O = ∅`, stay put; else move to the closer of `min(O)` and `max(O)`
  and then sweep to the other endpoint. -/
@[expose] public noncomputable def openLRPlanner {n : ℕ} (P : LocationsPred n) :
    StepPlanner n where
  targets _ x O U posOf := by
    classical
    exact if hU : U.Nonempty then
      let pMin := openMinPred P U hU
      let Opos := O.image posOf
      [extSet false Opos pMin, pMin]
    else if hO : O.Nonempty then
      let Opos := O.image posOf
      let hOpos : Opos.Nonempty := hO.image posOf
      let mL := Opos.inf' hOpos id
      let mR := Opos.sup' hOpos id
      if x < (mL + mR) / 2 then [mL, mR] else [mR, mL]
    else
      [x]
  local_pos t x O U f₁ f₂ hEq := by
    classical
    have hImg : O.image f₁ = O.image f₂ := Finset.image_congr hEq
    dsimp only
    simp only [hImg]

public theorem openLRPlanner_targets_of_nonempty {n : ℕ} (P : LocationsPred n)
    (t x : ℝ) (O U : Finset (Fin (n + 1))) (posOf : Fin (n + 1) → ℝ) (hU : U.Nonempty) :
    (openLRPlanner P).targets t x O U posOf = by
      classical
      exact [extSet false (O.image posOf) (openMinPred P U hU), openMinPred P U hU] := by
  classical
  dsimp only [openLRPlanner]
  simp only [hU, ↓reduceDIte]

public theorem openLRPlanner_targets_of_empty {n : ℕ} (P : LocationsPred n)
    (t x : ℝ) (O : Finset (Fin (n + 1))) (posOf : Fin (n + 1) → ℝ) :
    (openLRPlanner P).targets t x O ∅ posOf = by
      classical
      exact if hO : O.Nonempty then
        let Opos := O.image posOf
        let hOpos : Opos.Nonempty := hO.image posOf
        let mL := Opos.inf' hOpos id
        let mR := Opos.sup' hOpos id
        if x < (mL + mR) / 2 then [mL, mR] else [mR, mL]
      else [x] := by
  classical
  dsimp only [openLRPlanner]
  simp only [Finset.not_nonempty_empty, ↓reduceDIte]

/-- Algorithm 2 (`alg:NearFirst`, `main.tex:459-486`): `NEARFIRST` for open online TSP under
the `LOCATIONS` prediction model. -/
@[expose] public noncomputable def NEARFIRST : LocationsAlg where
  traj Q P :=
    if |predLeftExt P| < |predRightExt P| then
      runPlanTraj Q (openLRPlanner P)
    else
      (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P))).reflect
  causal Q₁ Q₂ P t ht hEq := by
    split_ifs
    · exact runPlanTraj_causal (openLRPlanner P) Q₁ Q₂ ht hEq
    · change -(runPlanTraj (reflectInst Q₁) (openLRPlanner (reflectPred P))).pos t =
             -(runPlanTraj (reflectInst Q₂) (openLRPlanner (reflectPred P))).pos t
      congr 1
      apply runPlanTraj_causal (openLRPlanner (reflectPred P))
        (reflectInst Q₁) (reflectInst Q₂) ht
      intro i hi
      have h := hEq i hi
      simp only [reflectInst_req, h]

public theorem NEARFIRST_traj_eq {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    NEARFIRST.traj Q P =
      if |predLeftExt P| < |predRightExt P| then
        runPlanTraj Q (openLRPlanner P)
      else
        (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P))).reflect := rfl

/-- Algorithm 3 (`alg:Pivot`, `main.tex:541-565`): `PIVOT` for open online TSP under the
`LF` (`LOCATIONS + FINAL`) prediction model. -/
@[expose] public noncomputable def PIVOT : LFAlg where
  traj Q P :=
    if P.pred P.finalIdx > (predRightExt P.toLocationsPred + predLeftExt P.toLocationsPred) / 2
    then
      runPlanTraj Q (openLRPlanner P.toLocationsPred)
    else
      (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P.toLocationsPred))).reflect
  causal Q₁ Q₂ P t ht hEq := by
    split_ifs
    · exact runPlanTraj_causal (openLRPlanner P.toLocationsPred) Q₁ Q₂ ht hEq
    · change -(runPlanTraj (reflectInst Q₁)
                (openLRPlanner (reflectPred P.toLocationsPred))).pos t =
             -(runPlanTraj (reflectInst Q₂)
                (openLRPlanner (reflectPred P.toLocationsPred))).pos t
      congr 1
      apply runPlanTraj_causal (openLRPlanner (reflectPred P.toLocationsPred))
        (reflectInst Q₁) (reflectInst Q₂) ht
      intro i hi
      have h := hEq i hi
      simp only [reflectInst_req, h]

public theorem PIVOT_traj_eq {n : ℕ} (Q : Instance n) (P : LFPred n) :
    PIVOT.traj Q P =
      if P.pred P.finalIdx > (predRightExt P.toLocationsPred + predLeftExt P.toLocationsPred) / 2
      then
        runPlanTraj Q (openLRPlanner P.toLocationsPred)
      else
        (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P.toLocationsPred))).reflect := rfl

/-! ### 2-target clipping decomposition and final makespan template -/

private theorem hitsSegList_full_two {t x x₁ x₂ y : ℝ}
    (h : (min x x₁ ≤ y ∧ y ≤ max x x₁) ∨ (min x₁ x₂ ≤ y ∧ y ≤ max x₁ x₂)) :
    hitsSegList y ((t, x) :: execTargetsFull t x [x₁, x₂]) := by
  simp only [execTargetsFull_cons, execTargetsFull_nil]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- Exact 3-way case decomposition for executing a 2-target plan `[x₁, x₂]` clipped at `tNext`. -/
public theorem clipped_two_cases {t x tNext x₁ x₂ : ℝ} (_hle : t ≤ tNext) :
    let seg := execTargetsClipped t x tNext [x₁, x₂]
    let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext [x₁, x₂])).2
    let d₁ := |x₁ - x|
    let d₂ := |x₂ - x₁|
    (tNext < t + d₁ ∧
      xNext = (if x ≤ x₁ then x + (tNext - t) else x - (tNext - t)) ∧
      (∀ z, min x xNext ≤ z → z ≤ max x xNext → hitsSegList z ((t, x) :: seg))) ∨
    (t + d₁ ≤ tNext ∧ tNext < t + d₁ + d₂ ∧
      xNext = (if x₁ ≤ x₂ then x₁ + (tNext - (t + d₁)) else x₁ - (tNext - (t + d₁))) ∧
      (∀ z, min x x₁ ≤ z → z ≤ max x x₁ → hitsSegList z ((t, x) :: seg)) ∧
      (∀ z, min x₁ xNext ≤ z → z ≤ max x₁ xNext → hitsSegList z ((t, x) :: seg))) ∨
    (t + d₁ + d₂ ≤ tNext ∧
      xNext = x₂ ∧
      (∀ z, min x x₁ ≤ z → z ≤ max x x₁ → hitsSegList z ((t, x) :: seg)) ∧
      (∀ z, min x₁ x₂ ≤ z → z ≤ max x₁ x₂ → hitsSegList z ((t, x) :: seg))) := by
  dsimp only
  by_cases h1 : t + |x₁ - x| ≤ tNext
  · by_cases h2 : t + |x₁ - x| + |x₂ - x₁| ≤ tNext
    · right; right
      have hseg : execTargetsClipped t x tNext [x₁, x₂] =
          [(t + |x₁ - x|, x₁), (t + |x₁ - x| + |x₂ - x₁|, x₂), (tNext, x₂)] := by
        simp [execTargetsClipped_cons, execTargetsClipped_nil, h1, h2]
      have hxN : ((execTargetsClipped t x tNext [x₁, x₂]).getLast
          (execTargetsClipped_nonempty t x tNext [x₁, x₂])).2 = x₂ := by simp [hseg]
      refine ⟨h2, hxN, ?_, ?_⟩
      · intro z hz1 hz2; rw [hseg]; exact Or.inl ⟨hz1, hz2⟩
      · intro z hz1 hz2; rw [hseg]; exact Or.inr (Or.inl ⟨hz1, hz2⟩)
    · right; left
      have h2' : tNext < t + |x₁ - x| + |x₂ - x₁| := lt_of_not_ge h2
      set x' := if x₁ ≤ x₂ then x₁ + (tNext - (t + |x₁ - x|))
                else x₁ - (tNext - (t + |x₁ - x|))
      have hseg : execTargetsClipped t x tNext [x₁, x₂] =
          [(t + |x₁ - x|, x₁), (tNext, x')] := by
        simp [execTargetsClipped_cons, h1, h2, x']
      have hxN : ((execTargetsClipped t x tNext [x₁, x₂]).getLast
          (execTargetsClipped_nonempty t x tNext [x₁, x₂])).2 = x' := by simp [hseg]
      refine ⟨h1, h2', hxN, ?_, ?_⟩
      · intro z hz1 hz2; rw [hseg]; exact Or.inl ⟨hz1, hz2⟩
      · intro z hz1 hz2; rw [hxN] at hz1 hz2; rw [hseg]; exact Or.inr (Or.inl ⟨hz1, hz2⟩)
  · left
    have h1' : tNext < t + |x₁ - x| := lt_of_not_ge h1
    set x' := if x ≤ x₁ then x + (tNext - t) else x - (tNext - t)
    have hseg : execTargetsClipped t x tNext [x₁, x₂] = [(tNext, x')] := by
      simp [execTargetsClipped_cons, h1, x']
    have hxN : ((execTargetsClipped t x tNext [x₁, x₂]).getLast
        (execTargetsClipped_nonempty t x tNext [x₁, x₂])).2 = x' := by simp [hseg]
    refine ⟨h1', hxN, ?_⟩
    intro z hz1 hz2; rw [hxN] at hz1 hz2; rw [hseg]; exact Or.inl ⟨hz1, hz2⟩

/-- Final makespan extraction for `openLRPlanner`: given a step invariant `Inv`, yields
`(xLast, SLast)` at `lastRel Q` together with an explicit valid open completion time. -/
public theorem openLR_final_makespan {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (Inv : ℝ → ℝ → Finset (Fin (n + 1)) → Prop)
    (hinit : Inv 0 0 ∅)
    (hstep : ∀ (t tNext x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t < tNext →
      (∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel) →
      (∃ i : Fin (n + 1), (Q.req i).rel = tNext) →
      Inv t x S →
      let S' := updateServed Q t S [(t, x)]
      let O := relUnservIdx Q t S'
      let U := unrelIdx Q t
      let ys := (openLRPlanner P).targets t x O U (fun i => (Q.req i).pos)
      let seg := execTargetsClipped t x tNext ys
      let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext ys)).2
      let SNext := updateServed Q t S' ((t, x) :: seg)
      Inv tNext xNext SNext) :
    ∃ (xLast : ℝ) (SLast : Finset (Fin (n + 1))),
      Inv (lastRel Q) xLast SLast ∧
      (runPlanTraj Q (openLRPlanner P)).pos (lastRel Q) = xLast ∧
      (let S' := updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]
       let Opos := unservPosOf Q S'
       (Opos = ∅ ∧ IsOpenValid Q (runPlanTraj Q (openLRPlanner P)) (lastRel Q)) ∨
       ∃ hOpos : Opos.Nonempty,
         let mL := Opos.inf' hOpos id
         let mR := Opos.sup' hOpos id
         let T := lastRel Q + min |mL - xLast| |mR - xLast| + (mR - mL)
         IsOpenValid Q (runPlanTraj Q (openLRPlanner P)) T) := by
  classical
  rcases runPlanWaypoints_induction Q (openLRPlanner P) Inv hinit hstep with
    ⟨xLast, SLast, pref, hInv, _, hW, hS'_serv, hhit_serv⟩
  set tL := lastRel Q
  set S' := updateServed Q tL SLast [(tL, xLast)]
  have hU_empty : unrelIdx Q tL = ∅ := by
    ext i
    rw [mem_unrelIdx]
    simp only [Finset.notMem_empty, iff_false, not_lt]
    exact rel_le_lastRel Q i
  have hO_eq : relUnservIdx Q tL S' = Finset.univ.filter (fun i : Fin (n + 1) => i ∉ S') := by
    ext i
    rw [mem_relUnservIdx]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _; exact rel_le_lastRel Q i
  set O := Finset.univ.filter (fun i : Fin (n + 1) => i ∉ S')
  set Opos := unservPosOf Q S'
  have hpos_tL : (runPlanTraj Q (openLRPlanner P)).pos tL = xLast := by
    have hmem : (tL, xLast) ∈ (runPlanWaypoints Q (openLRPlanner P)).pts := by
      rw [hW]; simp
    exact runPlanTraj_pos_of_mem Q (openLRPlanner P) hmem
  refine ⟨xLast, SLast, hInv, hpos_tL, ?_⟩
  by_cases hO : O.Nonempty
  · right
    have hOpos : Opos.Nonempty := by
      rcases hO with ⟨i, hi⟩
      exact ⟨(Q.req i).pos, (mem_unservPosOf Q S' _).mpr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩⟩
    refine ⟨hOpos, ?_⟩
    set mL := Opos.inf' hOpos id
    set mR := Opos.sup' hOpos id
    have hmLR : mL ≤ mR := by
      rcases hOpos with ⟨y, hy⟩
      exact (Finset.inf'_le id hy).trans (Finset.le_sup' id hy)
    have hU_ne : ¬ (unrelIdx Q tL).Nonempty := by
      rw [hU_empty]; simp
    have hmin_eq :
        (if xLast < (mL + mR) / 2 then |mL - xLast| else |mR - xLast|) =
          min |mL - xLast| |mR - xLast| := by
      split_ifs with hlt
      · refine (min_eq_left ?_).symm
        rcases le_total xLast mL with h1 | h1
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · push Not at hlt
        refine (min_eq_right ?_).symm
        rcases le_total xLast mR with h1 | h1
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    set T := tL + min |mL - xLast| |mR - xLast| + (mR - mL)
    have hT_nn : 0 ≤ T := by
      have := lastRel_nonneg Q
      have hmin_nn : 0 ≤ min |mL - xLast| |mR - xLast| := le_min (abs_nonneg _) (abs_nonneg _)
      linarith
    have hys : (openLRPlanner P).targets tL xLast
        (relUnservIdx Q tL S') (unrelIdx Q tL) (fun i => (Q.req i).pos) =
        if xLast < (mL + mR) / 2 then [mL, mR] else [mR, mL] := by
      dsimp only [openLRPlanner]
      simp only [hU_ne, hO_eq, hO, ↓reduceDIte]
      rfl
    rw [hys] at hhit_serv
    refine ⟨hT_nn, fun i => ?_⟩
    by_cases hi : i ∈ S'
    · exact (hS'_serv i hi).mono (by
        have hmin_nn : 0 ≤ min |mL - xLast| |mR - xLast| := le_min (abs_nonneg _) (abs_nonneg _)
        linarith)
    · have hmemO : (Q.req i).pos ∈ Opos := (mem_unservPosOf Q S' _).mpr ⟨i, hi, rfl⟩
      have hi_ge : mL ≤ (Q.req i).pos := Finset.inf'_le id hmemO
      have hi_le : (Q.req i).pos ≤ mR := Finset.le_sup' id hmemO
      split_ifs at hhit_serv with hlt
      · have hT_eq : tL + targetsLength xLast [mL, mR] = T := by
          simp only [targetsLength_cons, targetsLength_nil, add_zero]
          have : |mL - xLast| = min |mL - xLast| |mR - xLast| := by
            simpa [hlt] using hmin_eq
          rw [abs_of_nonneg (sub_nonneg.mpr hmLR), this]; ring
        change (Q.req i).ServedBy (runPlanTraj Q (openLRPlanner P)) T
        rw [← hT_eq]
        apply hhit_serv i
        apply hitsSegList_full_two
        right
        rw [min_eq_left hmLR, max_eq_right hmLR]
        exact ⟨hi_ge, hi_le⟩
      · have hT_eq : tL + targetsLength xLast [mR, mL] = T := by
          simp only [targetsLength_cons, targetsLength_nil, add_zero]
          have : |mR - xLast| = min |mL - xLast| |mR - xLast| := by
            simpa [hlt] using hmin_eq
          rw [abs_of_nonpos (sub_nonpos.mpr hmLR), this]; ring
        change (Q.req i).ServedBy (runPlanTraj Q (openLRPlanner P)) T
        rw [← hT_eq]
        apply hhit_serv i
        apply hitsSegList_full_two
        right
        rw [min_eq_right hmLR, max_eq_left hmLR]
        exact ⟨hi_ge, hi_le⟩
  · left
    have hO_emp : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp hO
    have hOpos_emp : Opos = ∅ := by
      ext y
      rw [mem_unservPosOf]
      simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i hi _
      have : i ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hO_emp] at this; exact Finset.notMem_empty i this
    refine ⟨hOpos_emp, lastRel_nonneg Q, fun i => ?_⟩
    have hi : i ∈ S' := by
      by_contra hni
      have : i ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩
      rw [hO_emp] at this; exact Finset.notMem_empty i this
    exact hS'_serv i hi

/-! ### Lemma `lem:OpenRobustness` (`3`-robustness of `NEARFIRST` and `PIVOT`) -/

private theorem openLR_robust {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    IsOpenFeasible Q (runPlanTraj Q (openLRPlanner P)) ∧
    openMakespan Q (runPlanTraj Q (openLRPlanner P)) ≤ 3 * openOpt Q := by
  classical
  rcases openLR_final_makespan Q P (fun _ _ _ => True) trivial
      (fun _ _ _ _ _ _ _ _ _ => trivial) with
    ⟨xLast, SLast, _, hpos_tL, hcase⟩
  have htL_opt : lastRel Q ≤ openOpt Q := lastRel_le_openOpt Q
  have hspan_opt : span Q ≤ openOpt Q := span_le_openOpt Q
  have hspan_eq : rightExt Q - leftExt Q = span Q := (span_eq_right_sub_left Q).symm
  have hL0 : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR0 : 0 ≤ rightExt Q := rightExt_nonneg Q
  have hopt_nn : 0 ≤ openOpt Q := (lastRel_nonneg Q).trans htL_opt
  rcases hcase with ⟨_, hvalid⟩ | ⟨hOpos, hvalid⟩
  · exact ⟨⟨_, hvalid⟩, (openMakespan_le hvalid).trans (by linarith)⟩
  · refine ⟨⟨_, hvalid⟩, (openMakespan_le hvalid).trans ?_⟩
    set S' := updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]
    set Opos := unservPosOf Q S'
    set mL := Opos.inf' hOpos id
    set mR := Opos.sup' hOpos id
    have hmL_ge : leftExt Q ≤ mL := by
      refine Finset.le_inf' hOpos id fun y hy => ?_
      rcases (mem_unservPosOf Q S' y).mp hy with ⟨i, _, rfl⟩
      exact leftExt_le Q i
    have hmR_le : mR ≤ rightExt Q := by
      refine Finset.sup'_le hOpos id fun y hy => ?_
      rcases (mem_unservPosOf Q S' y).mp hy with ⟨i, _, rfl⟩
      exact le_rightExt Q i
    have hmLR : mL ≤ mR := by
      rcases hOpos with ⟨y, hy⟩
      exact (Finset.inf'_le id hy).trans (Finset.le_sup' id hy)
    have hx_abs : |xLast| ≤ lastRel Q := by
      rw [← hpos_tL]
      exact (runPlanTraj Q (openLRPlanner P)).abs_pos_le (lastRel_nonneg Q)
    rcases le_total xLast ((mL + mR) / 2) with hleft | hright
    · rcases le_total mL xLast with h1 | h1
      · have hmin_le : min |mL - xLast| |mR - xLast| ≤ xLast - mL := by
          refine (min_le_left _ _).trans_eq ?_
          rw [abs_of_nonpos (sub_nonpos.mpr h1)]; ring
        linarith
      · have hmin_le : min |mL - xLast| |mR - xLast| ≤ mL - xLast :=
          (min_le_left _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr h1))
        have hneg_x : -xLast ≤ lastRel Q := (neg_le_abs xLast).trans hx_abs
        linarith
    · rcases le_total xLast mR with h1 | h1
      · have hmin_le : min |mL - xLast| |mR - xLast| ≤ mR - xLast :=
          (min_le_right _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr h1))
        linarith
      · have hmin_le : min |mL - xLast| |mR - xLast| ≤ xLast - mR := by
          refine (min_le_right _ _).trans_eq ?_
          rw [abs_of_nonpos (sub_nonpos.mpr h1)]; ring
        have hpos_x : xLast ≤ lastRel Q := (le_abs_self xLast).trans hx_abs
        linarith

/-- `NEARFIRST` is open-feasible on every instance. -/
public theorem NEARFIRST_feasibleOpen : NEARFIRST.FeasibleOpen := by
  intro n Q P
  dsimp only [NEARFIRST]
  split_ifs
  · exact (openLR_robust Q P).1
  · rcases (openLR_robust (reflectInst Q) (reflectPred P)).1 with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have h := (reflect_isOpenValid (Q := Q) (T := T)
      (γ := (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P))).reflect)).mp
    have hrr :
        (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P))).reflect.reflect =
        runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P)) := by
      ext t; simp [Trajectory.reflect_pos]
    rw [hrr] at h
    exact h hT

/-- `PIVOT` is open-feasible on every instance. -/
public theorem PIVOT_feasibleOpen : PIVOT.FeasibleOpen := by
  intro n Q P
  dsimp only [PIVOT]
  split_ifs
  · exact (openLR_robust Q P.toLocationsPred).1
  · rcases (openLR_robust (reflectInst Q) (reflectPred P.toLocationsPred)).1 with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have h := (reflect_isOpenValid (Q := Q) (T := T)
      (γ := (runPlanTraj (reflectInst Q)
        (openLRPlanner (reflectPred P.toLocationsPred))).reflect)).mp
    have hrr :
        (runPlanTraj (reflectInst Q)
          (openLRPlanner (reflectPred P.toLocationsPred))).reflect.reflect =
        runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P.toLocationsPred)) := by
      ext t; simp [Trajectory.reflect_pos]
    rw [hrr] at h
    exact h hT

/-- **Lemma `lem:OpenRobustness` (`main.tex:507-510, 762-791`) for `NEARFIRST`**:
`NEARFIRST` is unconditionally `3`-robust. -/
public theorem lemma_OpenRobustness_nearFirst {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    openMakespan Q (NEARFIRST.traj Q P) ≤ 3 * openOpt Q := by
  dsimp only [NEARFIRST]
  split_ifs
  · exact (openLR_robust Q P).2
  · have h := (openLR_robust (reflectInst Q) (reflectPred P)).2
    have hrr :
        (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P))).reflect.reflect =
        runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P)) := by
      ext t; simp [Trajectory.reflect_pos]
    rw [← openOpt_reflect Q, ← openMakespan_reflect Q, hrr]
    exact h

/-- **Lemma `lem:OpenRobustness` (`main.tex:507-510, 762-791`) for `PIVOT`**:
`PIVOT` is unconditionally `3`-robust. -/
public theorem lemma_OpenRobustness_pivot {n : ℕ} (Q : Instance n) (P : LFPred n) :
    openMakespan Q (PIVOT.traj Q P) ≤ 3 * openOpt Q := by
  dsimp only [PIVOT]
  split_ifs
  · exact (openLR_robust Q P.toLocationsPred).2
  · have h := (openLR_robust (reflectInst Q) (reflectPred P.toLocationsPred)).2
    have hrr :
        (runPlanTraj (reflectInst Q)
          (openLRPlanner (reflectPred P.toLocationsPred))).reflect.reflect =
        runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P.toLocationsPred)) := by
      ext t; simp [Trajectory.reflect_pos]
    rw [← openOpt_reflect Q, ← openMakespan_reflect Q, hrr]
    exact h

/-! ### Lemma `lem:OpenDelay` (`|ALG| - |OPT| ≤ M + d`) -/

private def OpenDelayInv {n : ℕ} (Q : Instance n) (P : LocationsPred n) (f : Fin (n + 1))
    (t x : ℝ) (S : Finset (Fin (n + 1))) : Prop :=
  let S' := updateServed Q t S [(t, x)]
  let O := relUnservIdx Q t S'
  let U := unrelIdx Q t
  (∀ hU : U.Nonempty, openMinPred P U hU < x → t + x = 0) ∧
  (∀ y : ℝ, (y = x ∨ ∃ i ∈ O, y = (Q.req i).pos) →
    t + x - 2 * y + rightExt Q ≤ openOpt Q + maxPredErr Q P + |(Q.req f).pos - rightExt Q|)

private theorem openOpt_ge_two_left_add_right_sub_d {n : ℕ} {Q : Instance n} {f : Fin (n + 1)}
    (hf : IsOptFinalReq Q f) :
    2 * |leftExt Q| + rightExt Q ≤ openOpt Q + |(Q.req f).pos - rightExt Q| := by
  have hL : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR : 0 ≤ rightExt Q := rightExt_nonneg Q
  have hfR : (Q.req f).pos ≤ rightExt Q := le_rightExt Q f
  have hd : |(Q.req f).pos - rightExt Q| = rightExt Q - (Q.req f).pos := by
    rw [abs_of_nonpos (sub_nonpos.mpr hfR)]; ring
  rcases openOpt_final_decomp hf with h1 | h2
  · rw [abs_of_nonpos hL] at h1 ⊢
    rw [abs_of_nonneg hR] at h1
    linarith
  · rw [abs_of_nonpos hL] at h2 ⊢
    rw [abs_of_nonneg hR] at h2
    linarith

private theorem openDelay_zero_bound {n : ℕ} {Q : Instance n} {P : LocationsPred n}
    {f : Fin (n + 1)} (hf : IsOptFinalReq Q f) {y : ℝ} (hyL : leftExt Q ≤ y) :
    rightExt Q - 2 * y ≤ openOpt Q + maxPredErr Q P + |(Q.req f).pos - rightExt Q| := by
  have hM0 : 0 ≤ maxPredErr Q P := maxPredErr_nonneg Q P
  have hd0 : 0 ≤ |(Q.req f).pos - rightExt Q| := abs_nonneg _
  have hR_opt : rightExt Q ≤ openOpt Q := by
    have hsp := span_le_openOpt Q
    rw [span_eq_right_sub_left] at hsp
    linarith [leftExt_nonpos Q]
  have hbase := openOpt_ge_two_left_add_right_sub_d hf
  have hL0 : leftExt Q ≤ 0 := leftExt_nonpos Q
  rw [abs_of_nonpos hL0] at hbase
  rcases le_total 0 y with hy | hy <;> linarith

private theorem openLR_delay_init {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {f : Fin (n + 1)} (hf : IsOptFinalReq Q f) :
    OpenDelayInv Q P f 0 0 ∅ := by
  classical
  refine ⟨fun _ _ => by ring, fun y hy => ?_⟩
  have hyL : leftExt Q ≤ y := by
    rcases hy with rfl | ⟨i, _, rfl⟩
    · exact leftExt_nonpos Q
    · exact leftExt_le Q i
  have h := openDelay_zero_bound (P := P) hf hyL
  linarith

private theorem openLR_delay_step {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {f : Fin (n + 1)} (hf : IsOptFinalReq Q f)
    (t tNext x : ℝ) (S : Finset (Fin (n + 1)))
    (_ht0 : 0 ≤ t) (ht_lt : t < tNext)
    (hno_mid : ∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel)
    (htNext_ex : ∃ i : Fin (n + 1), (Q.req i).rel = tNext)
    (hInv : OpenDelayInv Q P f t x S) :
    let S' := updateServed Q t S [(t, x)]
    let O := relUnservIdx Q t S'
    let U := unrelIdx Q t
    let ys := (openLRPlanner P).targets t x O U (fun i => (Q.req i).pos)
    let seg := execTargetsClipped t x tNext ys
    let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext ys)).2
    let SNext := updateServed Q t S' ((t, x) :: seg)
    OpenDelayInv Q P f tNext xNext SNext := by
  classical
  set M := maxPredErr Q P
  set d := |(Q.req f).pos - rightExt Q|
  set R := rightExt Q
  set B := openOpt Q + M + d
  set S' := updateServed Q t S [(t, x)]
  set O := relUnservIdx Q t S'
  set U := unrelIdx Q t
  have hU_ne : U.Nonempty := by
    rcases htNext_ex with ⟨i₀, hi₀⟩
    exact ⟨i₀, (mem_unrelIdx Q t i₀).mpr (by linarith)⟩
  set p := openMinPred P U hU_ne
  set Opos := O.image (fun i => (Q.req i).pos)
  set x₁ := extSet false Opos p
  set seg := execTargetsClipped t x tNext [x₁, p] with hseg_def
  set xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext [x₁, p])).2 with hxNext_def
  set SNext := updateServed Q t S' ((t, x) :: seg)
  suffices hgoal : OpenDelayInv Q P f tNext xNext SNext by
    dsimp only
    have hys : (openLRPlanner P).targets t x O U (fun i => (Q.req i).pos) = [x₁, p] := by
      dsimp only [openLRPlanner]
      simp only [hU_ne, ↓reduceDIte]; rfl
    convert hgoal using 1 <;> simp only [hys, S', O, U, p, Opos, x₁, seg, xNext, SNext]
  set SNext' := updateServed Q tNext SNext [(tNext, xNext)]
  set ONext := relUnservIdx Q tNext SNext'
  set UNext := unrelIdx Q tNext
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
      exact ⟨(mem_relUnservIdx Q t S' i).mpr ⟨hrel, hniS'⟩, hnhit⟩
    · right
      push Not at hrel
      exact ⟨le_antisymm hi.1 (hno_mid i hrel), (mem_unrelIdx Q t i).mpr hrel⟩
  -- Key offline lower bounds
  have hp_opt : tNext - p + R ≤ B := by
    rcases exists_eq_openMinPred P hU_ne with ⟨j, hjU, hjp⟩
    have hjrel : tNext ≤ (Q.req j).rel := hno_mid j ((mem_unrelIdx Q t j).mp hjU)
    have hopt := rel_add_dist_le_openOpt hf j
    have herr := abs_sub_pred_le_maxPredErr Q P j
    rw [hjp] at herr
    have htri1 : (Q.req j).pos - p ≤ M := (abs_le.mp herr).2
    have htri2 : (Q.req f).pos - (Q.req j).pos ≤ |(Q.req j).pos - (Q.req f).pos| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have htri3 : R - (Q.req f).pos ≤ d := by
      rw [show d = |(Q.req f).pos - R| from rfl, abs_sub_comm]; exact le_abs_self _
    linarith
  have hnew_of_le_p : ∀ i ∈ U, (Q.req i).rel = tNext → xNext ≤ p →
      tNext + xNext - 2 * (Q.req i).pos + R ≤ B := by
    intro i hiU hirel hx_le
    have hpi : p ≤ P.pred i := openMinPred_le P hU_ne hiU
    have herr := abs_sub_pred_le_maxPredErr Q P i
    have hpi_q : p - (Q.req i).pos ≤ M := by linarith [(abs_le.mp herr).1]
    have hopt := rel_add_dist_le_openOpt hf i
    rw [hirel] at hopt
    have htri2 : (Q.req f).pos - (Q.req i).pos ≤ |(Q.req i).pos - (Q.req f).pos| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have htri3 : R - (Q.req f).pos ≤ d := by
      rw [show d = |(Q.req f).pos - R| from rfl, abs_sub_comm]; exact le_abs_self _
    linarith
  -- Extract IH
  rcases hInv with ⟨hInv_lt, hInv_y⟩
  have hIH_x : t - x + R ≤ B := by
    have := hInv_y x (Or.inl rfl); linarith
  have hIH_O : ∀ i ∈ O, t + x - 2 * (Q.req i).pos + R ≤ B :=
    fun i hi => hInv_y (Q.req i).pos (Or.inr ⟨i, hi, rfl⟩)
  have hx1_le_p : x₁ ≤ p := extSet_false_le (Or.inr rfl)
  have hO_ge_x1 : ∀ i ∈ O, x₁ ≤ (Q.req i).pos := fun i hi =>
    extSet_false_le (Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hcases := clipped_two_cases (t := t) (x := x) (tNext := tNext) (x₁ := x₁) (x₂ := p)
    (le_of_lt ht_lt)
  dsimp only at hcases
  simp only [← hseg_def] at hcases
  simp only [← hxNext_def] at hcases
  -- Split on the 3 cases of executing `[x₁, p]`
  rcases hcases with ⟨h1, hxN, _⟩ | ⟨h1, h2, hxN, _, hhit2⟩ | ⟨_, hxN, _, hhit2⟩
  · -- Case 1: still moving toward `x₁`
    by_cases hxx1 : x ≤ x₁
    · -- Subcase 1a: moving right from `x` toward `x₁ ≤ p`, so `x ≤ xNext < x₁ ≤ p`
      have hxN' : xNext = x + (tNext - t) := by rw [hxN]; simp [hxx1]
      have hxN_lt1 : xNext < x₁ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxx1)] at h1; linarith
      have hxN_le_p : xNext ≤ p := (le_of_lt hxN_lt1).trans hx1_le_p
      refine ⟨fun hUN hlt =>
          absurd (openMinPred_mono P hUN hU_ne hU_sub) (not_le.mpr (hlt.trans_le hxN_le_p)),
        fun y hy => ?_⟩
      rcases hy with rfl | ⟨i, hiON, rfl⟩
      · linarith
      · rcases hONext_cases i hiON with ⟨hiO, _⟩ | ⟨hirel, hiU⟩
        · have := hO_ge_x1 i hiO; linarith
        · exact hnew_of_le_p i hiU hirel hxN_le_p
    · -- Subcase 1b: moving left toward `x₁ < x`, so `x₁ < xNext < x` and `tNext + xNext = t + x`
      push Not at hxx1
      have hxN' : xNext = x - (tNext - t) := by rw [hxN]; simp [not_le.mpr hxx1]
      have hxN_gt1 : x₁ < xNext := by
        rw [abs_of_neg (sub_neg.mpr hxx1)] at h1; linarith
      have hsum_eq : tNext + xNext = t + x := by linarith
      have hcond1 :
          ∀ hUN : UNext.Nonempty, openMinPred P UNext hUN < xNext → tNext + xNext = 0 := by
        intro hUN hlt
        have hp_lt_x : p < x :=
          (openMinPred_mono P hUN hU_ne hU_sub).trans_lt (hlt.trans (by linarith))
        rw [hsum_eq]
        exact hInv_lt hU_ne hp_lt_x
      refine ⟨hcond1, fun y hy => ?_⟩
      rcases hy with rfl | ⟨i, hiON, rfl⟩
      · rcases exists_eq_extSet_false Opos p with hx1p | ⟨z, hzO, hx1z⟩
        · have hp_lt : p < xNext := by rw [← hx1p]; exact hxN_gt1
          linarith
        · rcases Finset.mem_image.mp hzO with ⟨i, hiO, rfl⟩
          have hqi_lt : (Q.req i).pos < xNext := by rw [← hx1z]; exact hxN_gt1
          linarith [hIH_O i hiO]
      · rcases hONext_cases i hiON with ⟨hiO, _⟩ | ⟨hirel, hiU⟩
        · linarith [hIH_O i hiO]
        · by_cases hlep : xNext ≤ p
          · exact hnew_of_le_p i hiU hirel hlep
          · push Not at hlep
            have hp_lt_x : p < x := hlep.trans (by linarith)
            have htx0 : t + x = 0 := hInv_lt hU_ne hp_lt_x
            have hzero := openDelay_zero_bound (P := P) hf (leftExt_le Q i)
            linarith
  · -- Case 2: reached `x₁`, moving right from `x₁` toward `p`, so `x₁ ≤ xNext < p`
    have hx1_lt_p : x₁ < p := by
      by_contra hge; push Not at hge
      have heq : x₁ = p := le_antisymm hx1_le_p hge
      have habs0 : |p - x₁| = 0 := by rw [heq, sub_self, abs_zero]
      linarith
    have hxN' : xNext = x₁ + (tNext - (t + |x₁ - x|)) := by
      rw [hxN]; simp [le_of_lt hx1_lt_p]
    have hxN_ge1 : x₁ ≤ xNext := by linarith
    have hxN_lt_p : xNext < p := by
      rw [abs_of_pos (sub_pos.mpr hx1_lt_p)] at h2; linarith
    have htxN_le : tNext - xNext + R ≤ B := by
      by_cases hxx1 : x₁ ≤ x
      · rw [abs_of_nonpos (sub_nonpos.mpr hxx1)] at hxN'
        rcases exists_eq_extSet_false Opos p with hx1p | ⟨z, hzO, hx1z⟩
        · exact absurd hx1p (ne_of_lt hx1_lt_p)
        · rcases Finset.mem_image.mp hzO with ⟨i, hiO, rfl⟩
          have hi_b := hIH_O i hiO
          rw [← hx1z] at hi_b
          linarith
      · push Not at hxx1
        rw [abs_of_pos (sub_pos.mpr hxx1)] at hxN'
        linarith
    refine ⟨fun hUN hlt => absurd (openMinPred_mono P hUN hU_ne hU_sub)
        (not_le.mpr (hlt.trans (hxN_lt_p))), fun y hy => ?_⟩
    rcases hy with rfl | ⟨i, hiON, rfl⟩
    · linarith
    · rcases hONext_cases i hiON with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
      · have hgt : xNext < (Q.req i).pos := by
          by_contra hle; push Not at hle
          apply hnhit
          apply hhit2
          · rw [min_eq_left hxN_ge1]; exact hO_ge_x1 i hiO
          · rw [max_eq_right hxN_ge1]; exact hle
        linarith
      · exact hnew_of_le_p i hiU hirel (le_of_lt hxN_lt_p)
  · -- Case 3: reached `p`, so `xNext = p`
    refine ⟨fun hUN hlt => absurd (openMinPred_mono P hUN hU_ne hU_sub)
        (not_le.mpr (by rw [hxN] at hlt; exact hlt)), fun y hy => ?_⟩
    rcases hy with rfl | ⟨i, hiON, rfl⟩
    · rw [hxN]; linarith
    · rcases hONext_cases i hiON with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
      · have hgt : p < (Q.req i).pos := by
          by_contra hle; push Not at hle
          apply hnhit
          apply hhit2
          · rw [min_eq_left hx1_le_p]; exact hO_ge_x1 i hiO
          · rw [max_eq_right hx1_le_p]; exact hle
        rw [hxN]; linarith
      · exact hnew_of_le_p i hiU hirel (le_of_eq hxN)

/-- Core open delay bound for the left-to-right open planner:
`|openLR| - |OPT| ≤ M + |q_f - R|` for every optimal final request `f`. -/
public theorem openLR_delay {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {f : Fin (n + 1)} (hf : IsOptFinalReq Q f) :
    openMakespan Q (runPlanTraj Q (openLRPlanner P)) ≤
      openOpt Q + maxPredErr Q P + |(Q.req f).pos - rightExt Q| := by
  classical
  rcases openLR_final_makespan Q P (OpenDelayInv Q P f)
      (openLR_delay_init Q P hf) (openLR_delay_step Q P hf) with
    ⟨xLast, SLast, hInv, _, hcase⟩
  have hM0 : 0 ≤ maxPredErr Q P := maxPredErr_nonneg Q P
  have hd0 : 0 ≤ |(Q.req f).pos - rightExt Q| := abs_nonneg _
  rcases hcase with ⟨_, hvalid⟩ | ⟨hOpos, hvalid⟩
  · exact (openMakespan_le hvalid).trans (by linarith [lastRel_le_openOpt Q])
  · refine (openMakespan_le hvalid).trans ?_
    set tL := lastRel Q
    set S' := updateServed Q tL SLast [(tL, xLast)]
    set Opos := unservPosOf Q S'
    set mL := Opos.inf' hOpos id
    set mR := Opos.sup' hOpos id
    have hmLR : mL ≤ mR := by
      rcases hOpos with ⟨y, hy⟩
      exact (Finset.inf'_le id hy).trans (Finset.le_sup' id hy)
    have hmR_le : mR ≤ rightExt Q := by
      refine Finset.sup'_le hOpos id fun y hy => ?_
      rcases (mem_unservPosOf Q S' y).mp hy with ⟨i, _, rfl⟩
      exact le_rightExt Q i
    -- Obtain an index `iL ∈ O` achieving `mL`
    obtain ⟨yL, hyL_mem, hyL_min⟩ := Finset.exists_min_image Opos id hOpos
    have hmL_eq : mL = yL :=
      le_antisymm (Finset.inf'_le id hyL_mem) (Finset.le_inf' hOpos id fun y hy => hyL_min y hy)
    rcases (mem_unservPosOf Q S' yL).mp hyL_mem with ⟨iL, hiL_ni, rfl⟩
    have hiL_O' : iL ∈ relUnservIdx Q tL S' :=
      (mem_relUnservIdx Q tL S' iL).mpr ⟨rel_le_lastRel Q iL, hiL_ni⟩
    have hIH_x : tL - xLast + rightExt Q ≤
        openOpt Q + maxPredErr Q P + |(Q.req f).pos - rightExt Q| := by
      have := hInv.2 xLast (Or.inl rfl); linarith
    have hIH_mL : tL + xLast - 2 * mL + rightExt Q ≤
        openOpt Q + maxPredErr Q P + |(Q.req f).pos - rightExt Q| := by
      have := hInv.2 mL (Or.inr ⟨iL, hiL_O', hmL_eq⟩); linarith
    rcases le_total xLast mL with h1 | h1
    · have hmin : min |mL - xLast| |mR - xLast| ≤ mL - xLast :=
        (min_le_left _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr h1))
      linarith
    · rcases le_total xLast mR with h2 | h2
      · have hmin : min |mL - xLast| |mR - xLast| ≤ xLast - mL := by
          refine (min_le_left _ _).trans_eq ?_
          rw [abs_of_nonpos (sub_nonpos.mpr h1)]; ring
        linarith
      · have hmin : min |mL - xLast| |mR - xLast| ≤ xLast - mR := by
          refine (min_le_right _ _).trans_eq ?_
          rw [abs_of_nonpos (sub_nonpos.mpr h2)]; ring
        linarith

/-- **Lemma `lem:OpenDelay` (`main.tex:511-517, 792-880`) for `NEARFIRST`**:
in whichever direction `NEARFIRST` sweeps (`L → R` when `|L_P| < |R_P|`, `R → L` otherwise),
its delay is bounded by `M + d`, where `d` is the distance from `q_f` to the second extreme. -/
public theorem lemma_OpenDelay_nearFirst {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {f : Fin (n + 1)} (hf : IsOptFinalReq Q f) :
    openMakespan Q (NEARFIRST.traj Q P) - openOpt Q ≤
      maxPredErr Q P +
        (if |predLeftExt P| < |predRightExt P|
         then |(Q.req f).pos - rightExt Q|
         else |(Q.req f).pos - leftExt Q|) := by
  dsimp only [NEARFIRST]
  split_ifs with hside
  · linarith [openLR_delay Q P hf]
  · have h := openLR_delay (reflectInst Q) (reflectPred P) (isOptFinalReq_reflect.mpr hf)
    have hrr :
        (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P))).reflect.reflect =
        runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P)) := by
      ext t; simp [Trajectory.reflect_pos]
    rw [← openMakespan_reflect Q, hrr]
    rw [openOpt_reflect, maxPredErr_reflect, rightExt_reflect] at h
    have hd_eq : |((reflectInst Q).req f).pos - -leftExt Q| = |(Q.req f).pos - leftExt Q| := by
      change |-(Q.req f).pos - -leftExt Q| = |(Q.req f).pos - leftExt Q|
      rw [← abs_neg]; congr 1; ring
    rw [hd_eq] at h
    linarith

/-- **Lemma `lem:OpenDelay` (`main.tex:511-517, 792-880`) for `PIVOT`**:
in whichever direction `PIVOT` sweeps, its delay is bounded by `M + d`, where `d` is the
distance from `q_f` to the second extreme. -/
public theorem lemma_OpenDelay_pivot {n : ℕ} (Q : Instance n) (P : LFPred n)
    {f : Fin (n + 1)} (hf : IsOptFinalReq Q f) :
    openMakespan Q (PIVOT.traj Q P) - openOpt Q ≤
      maxPredErr Q P.toLocationsPred +
        (if P.pred P.finalIdx > (predRightExt P.toLocationsPred + predLeftExt P.toLocationsPred) / 2
         then |(Q.req f).pos - rightExt Q|
         else |(Q.req f).pos - leftExt Q|) := by
  dsimp only [PIVOT]
  split_ifs with hside
  · linarith [openLR_delay Q P.toLocationsPred hf]
  · have h := openLR_delay (reflectInst Q) (reflectPred P.toLocationsPred)
      (isOptFinalReq_reflect.mpr hf)
    have hrr :
        (runPlanTraj (reflectInst Q)
          (openLRPlanner (reflectPred P.toLocationsPred))).reflect.reflect =
        runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P.toLocationsPred)) := by
      ext t; simp [Trajectory.reflect_pos]
    rw [← openMakespan_reflect Q, hrr]
    rw [openOpt_reflect, maxPredErr_reflect, rightExt_reflect] at h
    have hd_eq : |((reflectInst Q).req f).pos - -leftExt Q| = |(Q.req f).pos - leftExt Q| := by
      change |-(Q.req f).pos - -leftExt Q| = |(Q.req f).pos - leftExt Q|
      rw [← abs_neg]; congr 1; ring
    rw [hd_eq] at h
    linarith

/-! ### Delay potential `D(t)` from Appendix B (`main.tex:803`) -/

/-- Delay function `D(t) = |pos(t) - L_O(t)| + |L_O(t) - L_U[t]|` from Appendix B
(`main.tex:803`). -/
@[expose] public noncomputable def openDelayD {n : ℕ} (Q : Instance n) (γ : Trajectory)
    (t : ℝ) : ℝ :=
  |γ.pos t - leftOut Q γ t| + |leftOut Q γ t - leftUnrelOpenGe Q t|

public theorem openDelayD_eq {n : ℕ} (Q : Instance n) (γ : Trajectory) (t : ℝ) :
    openDelayD Q γ t = |γ.pos t - leftOut Q γ t| + |leftOut Q γ t - leftUnrelOpenGe Q t| := rfl

/-- Chase time `t_chase` from Appendix B (`main.tex:830`):
`min { t ∈ [0, lastRel Q] | ∀ t' ∈ (t, lastRel Q], D(t') > M }`. -/
@[expose] public noncomputable def openChaseTime {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (γ : Trajectory) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ t ≤ lastRel Q ∧
    ∀ t' : ℝ, t < t' → t' ≤ lastRel Q → maxPredErr Q P < openDelayD Q γ t' }

end

end Papers.arxiv_2206_00655
