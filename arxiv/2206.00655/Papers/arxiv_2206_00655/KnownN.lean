module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Gouleakis, Konstantinos Lakis,
   Golnoosh Shahkarami, "Learning-Augmented Algorithms for Online TSP on the Line",
   arXiv:2206.00655v1, https://arxiv.org/abs/2206.00655v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00655.OptTheory
public import Papers.arxiv_2206_00655.PlanRunner
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Lemmas for the Case of Known `n` (`main.tex:711-757`)

This module formalizes Appendix A (`main.tex:711-757`):

* **Lemma 4 (Appendix A, `main.tex:713-728`)** — open online TSP without predictions when `n` is
  known:
  - `theorem_knownN_open_lower`: for any open-feasible causal `OnlineAlg` and any `ε > 0`, there
    exists an instance `Q` with `0 < span Q` and `(2 - ε) * openOpt Q < openMakespan Q (A.traj Q)`.
  - `knownNOpenAlg`, `knownNOpenAlg_feasibleOpen`, `theorem_knownN_open_upper`: the matching
    causal `OnlineAlg` that waits at the origin until all `n` requests have been released
    (`lastRel Q`) and then sweeps both extremes in the shorter direction, achieving
    `openMakespan Q (knownNOpenAlg.traj Q) ≤ 2 * openOpt Q`.
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Lemma 4 (Appendix A): Open Online TSP with Known `n` (`main.tex:713-728`) -/

private def openKnownNInst (p : ℝ) : Instance 1 where
  req
    | 0 => Request.origin
    | 1 => ⟨p, 1, by norm_num⟩
  req_zero := rfl

private theorem openKnownNInst_openOpt_le (p : ℝ) (hp : |p| = 1) :
    openOpt (openKnownNInst p) ≤ 1 := by
  let W : Waypoints := {
    pts := [(0, 0), (1, p)]
    nonempty := by simp
    head_zero := rfl
    chain := by
      refine List.IsChain.cons_cons ?_ (List.IsChain.singleton _)
      simp [hp]
  }
  refine openOpt_le (γ := W.toTrajectory) ⟨by norm_num, fun i => ?_⟩
  fin_cases i
  · exact ⟨0, by simp [openKnownNInst], by norm_num, W.toTrajectory.pos_zero⟩
  · refine ⟨1, by norm_num [openKnownNInst], le_rfl, ?_⟩
    exact W.pos_of_mem (p := (1, p)) (by simp [W])

private theorem openKnownNInst_span (p : ℝ) (hp : |p| = 1) :
    0 < span (openKnownNInst p) := by
  have hL : leftExt (openKnownNInst p) ≤ p := leftExt_le (openKnownNInst p) 1
  have hR : p ≤ rightExt (openKnownNInst p) := le_rightExt (openKnownNInst p) 1
  have hL0 : leftExt (openKnownNInst p) ≤ 0 := leftExt_nonpos _
  have hR0 : 0 ≤ rightExt (openKnownNInst p) := rightExt_nonneg _
  rw [span_eq_right_sub_left]
  rcases le_or_gt p 0 with h | h
  · rw [abs_of_nonpos h] at hp; linarith
  · rw [abs_of_pos h] at hp; linarith

/-- **Lemma 4 (Appendix A, lower bound, `main.tex:713-723`)**:
for any `ε > 0`, no open-feasible causal algorithm without predictions can be
`(2 - ε)`-competitive for open online TSP on the line even when `n` is known. -/
public theorem theorem_knownN_open_lower (A : OnlineAlg) (hA : A.FeasibleOpen)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (Q : Instance n), 0 < span Q ∧
      (2 - ε) * openOpt Q < openMakespan Q (A.traj Q) := by
  set Qp := openKnownNInst 1
  set Qm := openKnownNInst (-1)
  have hagree : ∀ i : Fin 2, ((Qp.req i).rel < 1 ∨ (Qm.req i).rel < 1) →
      Qp.req i = Qm.req i := by
    intro i hi
    fin_cases i
    · rfl
    · simp [Qp, Qm, openKnownNInst] at hi
  have hpos_eq : (A.traj Qp).pos 1 = (A.traj Qm).pos 1 :=
    A.causal_strict Qp Qm hagree 1 (by norm_num) le_rfl
  by_cases hx : (A.traj Qp).pos 1 ≤ 0
  · refine ⟨1, Qp, openKnownNInst_span 1 (by norm_num), ?_⟩
    have hopt_le : openOpt Qp ≤ 1 := openKnownNInst_openOpt_le 1 (by norm_num)
    have hopt_ge : 1 ≤ openOpt Qp := by
      have := rel_le_openOpt Qp 1
      simpa [Qp, openKnownNInst] using this
    have hopt_eq : openOpt Qp = 1 := le_antisymm hopt_le hopt_ge
    have hms_ge : 2 ≤ openMakespan Qp (A.traj Qp) := by
      have hv := openMakespan_valid (hA Qp)
      rcases hv.2 1 with ⟨s, hs1, hs2, hs3⟩
      have hrel1 : (1 : ℝ) ≤ s := by simpa [Qp, openKnownNInst] using hs1
      have hpos1 : (A.traj Qp).pos s = 1 := by simpa [Qp, openKnownNInst] using hs3
      have hsp := (A.traj Qp).unit_speed s 1 (by linarith) (by norm_num)
      rw [hpos1, abs_of_nonneg (sub_nonneg.mpr hrel1)] at hsp
      have hpos_diff : 1 - (A.traj Qp).pos 1 ≤ |1 - (A.traj Qp).pos 1| := le_abs_self _
      linarith
    rw [hopt_eq]; linarith
  · push Not at hx
    have hxm : 0 < (A.traj Qm).pos 1 := by rwa [← hpos_eq]
    refine ⟨1, Qm, openKnownNInst_span (-1) (by norm_num), ?_⟩
    have hopt_le : openOpt Qm ≤ 1 := openKnownNInst_openOpt_le (-1) (by norm_num)
    have hopt_ge : 1 ≤ openOpt Qm := by
      have := rel_le_openOpt Qm 1
      simpa [Qm, openKnownNInst] using this
    have hopt_eq : openOpt Qm = 1 := le_antisymm hopt_le hopt_ge
    have hms_ge : 2 ≤ openMakespan Qm (A.traj Qm) := by
      have hv := openMakespan_valid (hA Qm)
      rcases hv.2 1 with ⟨s, hs1, hs2, hs3⟩
      have hrel1 : (1 : ℝ) ≤ s := by simpa [Qm, openKnownNInst] using hs1
      have hpos1 : (A.traj Qm).pos s = -1 := by simpa [Qm, openKnownNInst] using hs3
      have hsp := (A.traj Qm).unit_speed s 1 (by linarith) (by norm_num)
      rw [hpos1, abs_of_nonneg (sub_nonneg.mpr hrel1)] at hsp
      have hneg_diff : (A.traj Qm).pos 1 - (-1) ≤ |-1 - (A.traj Qm).pos 1| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    rw [hopt_eq]; linarith

/-- Matching wait-then-sweep open trajectory for known `n`: waits at `0` until `lastRel Q`, then
executes the shorter of `0 → L → R` and `0 → R → L`. -/
private noncomputable def knownNOpenWaypoints {n : ℕ} (Q : Instance n) : Waypoints :=
  let tL := lastRel Q
  let L := leftExt Q
  let R := rightExt Q
  let dL := |L|
  let dR := |R|
  let sp := R - L
  if dL ≤ dR then
    { pts := [(0, 0), (tL, 0), (tL + dL, L), (tL + dL + sp, R)]
      nonempty := by simp
      head_zero := rfl
      chain := by
        have htL : 0 ≤ tL := lastRel_nonneg Q
        have hsp : 0 ≤ sp := sub_nonneg.mpr ((leftExt_nonpos Q).trans (rightExt_nonneg Q))
        refine List.IsChain.cons_cons ⟨htL, by simp [htL]⟩ ?_
        refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg L], by simp [dL]⟩ ?_
        refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
        rw [show tL + dL + sp - (tL + dL) = sp by ring, abs_of_nonneg hsp] }
  else
    { pts := [(0, 0), (tL, 0), (tL + dR, R), (tL + dR + sp, L)]
      nonempty := by simp
      head_zero := rfl
      chain := by
        have htL : 0 ≤ tL := lastRel_nonneg Q
        have hsp : 0 ≤ sp := sub_nonneg.mpr ((leftExt_nonpos Q).trans (rightExt_nonneg Q))
        refine List.IsChain.cons_cons ⟨htL, by simp [htL]⟩ ?_
        refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg R], by simp [dR]⟩ ?_
        refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
        rw [show tL + dR + sp - (tL + dR) = sp by ring, abs_sub_comm, abs_of_nonneg hsp] }

private theorem knownNOpenWaypoints_pos_le_lastRel {n : ℕ} (Q : Instance n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ lastRel Q) :
    (knownNOpenWaypoints Q).toTrajectory.pos t = 0 := by
  unfold knownNOpenWaypoints
  dsimp only
  split_ifs with h
  · have := Waypoints.pos_of_adj
      (W := { pts := [(0, 0), (lastRel Q, 0), (lastRel Q + |leftExt Q|, leftExt Q),
                (lastRel Q + |leftExt Q| + (rightExt Q - leftExt Q), rightExt Q)]
              nonempty := by simp
              head_zero := rfl
              chain := by
                have hsp : 0 ≤ rightExt Q - leftExt Q :=
                  sub_nonneg.mpr ((leftExt_nonpos Q).trans (rightExt_nonneg Q))
                refine List.IsChain.cons_cons ⟨lastRel_nonneg Q, by simp [lastRel_nonneg Q]⟩ ?_
                refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg (leftExt Q)], by simp⟩ ?_
                refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
                rw [show lastRel Q + |leftExt Q| + (rightExt Q - leftExt Q) -
                  (lastRel Q + |leftExt Q|) = rightExt Q - leftExt Q by ring, abs_of_nonneg hsp] })
      (p₁ := []) (p₂ := [(lastRel Q + |leftExt Q|, leftExt Q),
        (lastRel Q + |leftExt Q| + (rightExt Q - leftExt Q), rightExt Q)])
      (a := (0, 0)) (b := (lastRel Q, 0)) rfl ht0 ht
    simpa [linInterp_self] using this
  · have := Waypoints.pos_of_adj
      (W := { pts := [(0, 0), (lastRel Q, 0), (lastRel Q + |rightExt Q|, rightExt Q),
                (lastRel Q + |rightExt Q| + (rightExt Q - leftExt Q), leftExt Q)]
              nonempty := by simp
              head_zero := rfl
              chain := by
                have hsp : 0 ≤ rightExt Q - leftExt Q :=
                  sub_nonneg.mpr ((leftExt_nonpos Q).trans (rightExt_nonneg Q))
                refine List.IsChain.cons_cons ⟨lastRel_nonneg Q, by simp [lastRel_nonneg Q]⟩ ?_
                refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg (rightExt Q)], by simp⟩ ?_
                refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
                rw [show lastRel Q + |rightExt Q| + (rightExt Q - leftExt Q) -
                  (lastRel Q + |rightExt Q|) = rightExt Q - leftExt Q by ring,
                  abs_sub_comm, abs_of_nonneg hsp] })
      (p₁ := []) (p₂ := [(lastRel Q + |rightExt Q|, rightExt Q),
        (lastRel Q + |rightExt Q| + (rightExt Q - leftExt Q), leftExt Q)])
      (a := (0, 0)) (b := (lastRel Q, 0)) rfl ht0 ht
    simpa [linInterp_self] using this

/-- **Lemma 4 (Appendix A, matching algorithm, `main.tex:724-728`)**:
causal `OnlineAlg` for known `n` that waits at the origin until all `n` requests have been
released (`lastRel Q`) and then executes the optimal full sweep. -/
public noncomputable def knownNOpenAlg : OnlineAlg where
  traj Q := (knownNOpenWaypoints Q).toTrajectory
  causal := fun {n} Q₁ Q₂ t ht hagree => by
    by_cases h1 : lastRel Q₁ ≤ t
    · have hQ : Q₁ = Q₂ := by
        cases Q₁; cases Q₂; congr; funext i
        exact hagree i (Or.inl ((rel_le_lastRel _ i).trans h1))
      rw [hQ]
    · push Not at h1
      have h2 : t < lastRel Q₂ := by
        by_contra hle; push Not at hle
        have hQ : Q₁ = Q₂ := by
          cases Q₁; cases Q₂; congr; funext i
          exact hagree i (Or.inr ((rel_le_lastRel _ i).trans hle))
        rw [hQ] at h1; linarith
      rw [knownNOpenWaypoints_pos_le_lastRel Q₁ ht (le_of_lt h1),
        knownNOpenWaypoints_pos_le_lastRel Q₂ ht (le_of_lt h2)]

private theorem knownNOpenAlg_valid {n : ℕ} (Q : Instance n) :
    IsOpenValid Q (knownNOpenAlg.traj Q)
      (lastRel Q + min |leftExt Q| |rightExt Q| + (rightExt Q - leftExt Q)) := by
  have hsp : 0 ≤ rightExt Q - leftExt Q :=
    sub_nonneg.mpr ((leftExt_nonpos Q).trans (rightExt_nonneg Q))
  have hmin : 0 ≤ min |leftExt Q| |rightExt Q| := le_min (abs_nonneg _) (abs_nonneg _)
  refine ⟨by linarith [lastRel_nonneg Q], fun i => ?_⟩
  change (Q.req i).ServedBy (knownNOpenWaypoints Q).toTrajectory _
  unfold knownNOpenWaypoints
  dsimp only
  split_ifs with h
  · set t1 := lastRel Q + |leftExt Q|
    set T := lastRel Q + |leftExt Q| + (rightExt Q - leftExt Q)
    have hT_eq : lastRel Q + min |leftExt Q| |rightExt Q| + (rightExt Q - leftExt Q) = T := by
      rw [min_eq_left h]
    rw [hT_eq]
    let W : Waypoints :=
      { pts := [(0, 0), (lastRel Q, 0), (t1, leftExt Q), (T, rightExt Q)]
        nonempty := by simp
        head_zero := rfl
        chain := by
          have htL : 0 ≤ lastRel Q := lastRel_nonneg Q
          refine List.IsChain.cons_cons ⟨htL, by simp [htL]⟩ ?_
          refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg (leftExt Q)], by simp [t1]⟩ ?_
          refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
          rw [show T - t1 = rightExt Q - leftExt Q by ring, abs_of_nonneg hsp] }
    change (Q.req i).ServedBy W.toTrajectory T
    have hpos1 : W.toTrajectory.pos t1 = leftExt Q :=
      W.pos_of_mem (p := (t1, leftExt Q)) (by simp [W])
    have hpos2 : W.toTrajectory.pos T = rightExt Q :=
      W.pos_of_mem (p := (T, rightExt Q)) (by simp [W])
    rcases W.toTrajectory.exists_pos_between
        (by linarith [lastRel_nonneg Q, abs_nonneg (leftExt Q)])
        (by linarith : t1 ≤ T) (by
          rw [hpos1, hpos2]
          exact ⟨(min_le_left _ _).trans (leftExt_le Q i),
            (le_rightExt Q i).trans (le_max_right _ _)⟩) with ⟨s, ⟨hs1, hs2⟩, hs3⟩
    exact ⟨s, (rel_le_lastRel Q i).trans (by linarith [abs_nonneg (leftExt Q)]), hs2, hs3⟩
  · push Not at h
    set t1 := lastRel Q + |rightExt Q|
    set T := lastRel Q + |rightExt Q| + (rightExt Q - leftExt Q)
    have hT_eq : lastRel Q + min |leftExt Q| |rightExt Q| + (rightExt Q - leftExt Q) = T := by
      rw [min_eq_right (le_of_lt h)]
    rw [hT_eq]
    let W : Waypoints :=
      { pts := [(0, 0), (lastRel Q, 0), (t1, rightExt Q), (T, leftExt Q)]
        nonempty := by simp
        head_zero := rfl
        chain := by
          have htL : 0 ≤ lastRel Q := lastRel_nonneg Q
          refine List.IsChain.cons_cons ⟨htL, by simp [htL]⟩ ?_
          refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg (rightExt Q)], by simp [t1]⟩ ?_
          refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
          rw [show T - t1 = rightExt Q - leftExt Q by ring, abs_sub_comm, abs_of_nonneg hsp] }
    change (Q.req i).ServedBy W.toTrajectory T
    have hpos1 : W.toTrajectory.pos t1 = rightExt Q :=
      W.pos_of_mem (p := (t1, rightExt Q)) (by simp [W])
    have hpos2 : W.toTrajectory.pos T = leftExt Q :=
      W.pos_of_mem (p := (T, leftExt Q)) (by simp [W])
    rcases W.toTrajectory.exists_pos_between
        (by linarith [lastRel_nonneg Q, abs_nonneg (rightExt Q)])
        (by linarith : t1 ≤ T) (by
          rw [hpos1, hpos2]
          exact ⟨(min_le_right _ _).trans (leftExt_le Q i),
            (le_rightExt Q i).trans (le_max_left _ _)⟩) with ⟨s, ⟨hs1, hs2⟩, hs3⟩
    exact ⟨s, (rel_le_lastRel Q i).trans (by linarith [abs_nonneg (rightExt Q)]), hs2, hs3⟩

/-- `knownNOpenAlg` is open-feasible on every instance. -/
public theorem knownNOpenAlg_feasibleOpen : knownNOpenAlg.FeasibleOpen :=
  fun Q => ⟨_, knownNOpenAlg_valid Q⟩

/-- **Lemma 4 (Appendix A, matching upper bound, `main.tex:716-717, 724-728`)**:
`knownNOpenAlg` is `2`-competitive for open online TSP on the line with known `n`. -/
public theorem theorem_knownN_open_upper {n : ℕ} (Q : Instance n) :
    openMakespan Q (knownNOpenAlg.traj Q) ≤ 2 * openOpt Q := by
  have h1 : openMakespan Q (knownNOpenAlg.traj Q) ≤
      lastRel Q + min |leftExt Q| |rightExt Q| + (rightExt Q - leftExt Q) :=
    openMakespan_le (knownNOpenAlg_valid Q)
  have h2 : lastRel Q ≤ openOpt Q := lastRel_le_openOpt Q
  have h3 := min_sweep_le_openOpt Q
  have hL : |leftExt Q| = -leftExt Q := abs_of_nonpos (leftExt_nonpos Q)
  have hR : |rightExt Q| = rightExt Q := abs_of_nonneg (rightExt_nonneg Q)
  rcases le_total |leftExt Q| |rightExt Q| with h | h
  · rw [min_eq_left h] at h1
    have h3' : 2 * |leftExt Q| + |rightExt Q| ≤ openOpt Q := by
      have hm : min (2 * |leftExt Q| + |rightExt Q|) (2 * |rightExt Q| + |leftExt Q|) =
          2 * |leftExt Q| + |rightExt Q| := min_eq_left (by linarith)
      linarith
    linarith
  · rw [min_eq_right h] at h1
    have h3' : 2 * |rightExt Q| + |leftExt Q| ≤ openOpt Q := by
      have hm : min (2 * |leftExt Q| + |rightExt Q|) (2 * |rightExt Q| + |leftExt Q|) =
          2 * |rightExt Q| + |leftExt Q| := min_eq_right (by linarith)
      linarith
    linarith

end

end Papers.arxiv_2206_00655
