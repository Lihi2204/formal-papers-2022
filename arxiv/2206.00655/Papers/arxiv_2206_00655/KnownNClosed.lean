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

public import Papers.arxiv_2206_00655.KnownNClosedMotion
public import Papers.arxiv_2206_00655.KnownN
public import Papers.arxiv_2206_00655.Witnesses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Competitive Analysis of `knownNClosedAlg` (`131/80`) and Refutation of Lemma 5 (Appendix A)

This module completes the inductive proof that `knownNClosedAlg` (`FW4_gold'` at
`cRatio = 131 / 80 = 1.6375`) is `(131 / 80)`-competitive for closed online TSP with known `n`.
Since `131 / 80 = 1.64 - 1 / 400`, this refutes Lemma 5 (Appendix A, `main.tex:730-757`, which
claimed a `1.64` lower bound for closed online TSP even when `n` is known in advance).

## Main results
* `theorem_knownN_closed_upper`: `knownNClosedAlg` achieves ratio `≤ 131 / 80` on every instance.
* `refutation_knownN_closed_exists`: existence of a closed-feasible online algorithm beating `1.64`
  by a uniform positive margin `ε = 1 / 400`.
* `refutation_knownN_closed`: direct negation of the Lemma 5 (Appendix A) `1.64` lower-bound claim.
* `witness_knownN_closed`: non-degenerate witness exercising `knownNClosedAlg` and `knownNOpenAlg`.
-/

namespace Papers.arxiv_2206_00655

public section

/-- `knownNClosedAlg` achieves competitive ratio `131 / 80 = 1.6375 < 1.64` on every instance
of closed online TSP with known `n`. -/
public theorem theorem_knownN_closed_upper {n : ℕ} (Q : Instance n) :
    closedMakespan Q (knownNClosedAlg.traj Q) ≤ (131 / 80 : ℝ) * closedOpt Q := by
  classical
  let Inv : ℝ → ℝ → Finset (Fin (n + 1)) → Prop := fun t x S =>
    GoldInv t x (relPairs Q t) (unservPairsOf Q t (updateServed Q t S [(t, x)]))
  have hinit : Inv 0 0 ∅ := by
    dsimp only [Inv]
    refine GoldInv_arrival GoldInv_init ?_ (Finset.empty_subset _) ?_ ?_ ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_singleton.mp hq]; exact origin_mem_relPairs Q le_rfl
    · intro q hq
      rcases (mem_unservPairsOf Q 0 _ q).mp hq with ⟨i, hrel, _, rfl⟩
      exact (mem_relPairs Q 0 _).mpr ⟨i, hrel, rfl⟩
    · intro q hq
      rcases (mem_relPairs Q 0 q).mp hq with ⟨i, hrel, rfl⟩
      right; exact le_antisymm hrel (Q.req i).rel_nonneg
    · intro q hq _ hqne
      rcases (mem_relPairs Q 0 q).mp hq with ⟨i, hrel, rfl⟩
      refine (mem_unservPairsOf Q 0 _ _).mpr ⟨i, hrel, ?_, rfl⟩
      rw [mem_updateServed]
      simp only [Finset.notMem_empty, false_or, hitsSegList_singleton]
      rintro ⟨_, hpos⟩
      exact hqne hpos
    · intro q hq
      rcases (mem_unservPairsOf Q 0 _ q).mp hq with ⟨i, hrel, hnot, rfl⟩
      right
      refine ⟨le_antisymm hrel (Q.req i).rel_nonneg, ?_⟩
      intro hpos; apply hnot
      rw [mem_updateServed]; right
      exact ⟨hrel, by rw [hitsSegList_singleton]; exact hpos⟩
    · exact ⟨0, origin_mem_relPairs Q le_rfl⟩
  have hstep : ∀ (t tNext x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t < tNext →
      (∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel) →
      (∃ i : Fin (n + 1), (Q.req i).rel = tNext) →
      Inv t x S →
      (∀ i : Fin (n + 1), (Q.req i).ServedBy (runTimedTraj Q fwGoldStepper) t ↔
        i ∈ updateServed Q t S [(t, x)]) →
      let S' := updateServed Q t S [(t, x)]
      let pl := fwGoldStepper.plan t x (relPairs Q t) (unservPairsOf Q t S') false
      let seg := clipTimedTail tNext (t, x) pl.tail
      let xNext := (seg.getLast (clipTimedTail_nonempty tNext (t, x) pl.tail)).2
      let SNext := updateServed Q t S' ((t, x) :: seg)
      Inv tNext xNext SNext := by
    intro t tNext x S ht ht_lt hno_mid htNext_ex hInv hServIff S' pl seg xNext SNext
    dsimp only [Inv]
    have hmot := GoldInv_motion hInv (le_of_lt ht_lt)
    dsimp only at hmot
    set U_mid := filterOutHits (unservPairsOf Q t S') ((t, x) :: seg)
    have hU_mid_eq : unservPairsOf Q t SNext = U_mid := by
      ext q
      simp only [U_mid, mem_filterOutHits, mem_unservPairsOf]
      constructor
      · rintro ⟨i, hrel, hnot, rfl⟩
        rw [mem_updateServed] at hnot; push Not at hnot
        exact ⟨⟨i, hrel, hnot.1, rfl⟩, hnot.2 hrel⟩
      · rintro ⟨⟨i, hrel, hnotS', rfl⟩, hnotHit⟩
        refine ⟨i, hrel, ?_, rfl⟩
        rw [mem_updateServed]; push Not; exact ⟨hnotS', fun _ => hnotHit⟩
    change GoldInv tNext xNext (relPairs Q t) U_mid at hmot
    rw [← hU_mid_eq] at hmot
    have hrel_SNext : ∀ i ∈ SNext, (Q.req i).rel ≤ t := fun i hi => by
      rw [mem_updateServed] at hi
      rcases hi with hS' | ⟨hrel, _⟩
      · rcases (hServIff i).mpr hS' with ⟨s, hs1, hs2, _⟩; exact hs1.trans hs2
      · exact hrel
    have hxNext_hit : hitsSegList xNext ((t, x) :: seg) := by
      have hne := clipTimedTail_nonempty tNext (t, x) pl.tail
      have hmem : (tNext, xNext) ∈ (t, x) :: seg := by
        have hgl : seg.getLast hne = (tNext, xNext) :=
          Prod.ext (clipTimedTail_last_time tNext (t, x) pl.tail) rfl
        exact List.mem_cons_of_mem _ (by rw [← hgl]; exact List.getLast_mem hne)
      have haux : ∀ (l : List (ℝ × ℝ)) (a : ℝ × ℝ), a ∈ l → hitsSegList a.2 l := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons b rest ih =>
          cases rest with
          | nil => intro a ha; rw [List.mem_singleton.mp ha, hitsSegList_singleton]
          | cons c cs =>
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha'
            · rw [hitsSegList_cons]; left; exact ⟨min_le_left _ _, le_max_left _ _⟩
            · rw [hitsSegList_cons]; right; exact ih a ha'
      exact haux ((t, x) :: seg) (tNext, xNext) hmem
    refine GoldInv_arrival hmot ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro q hq
      rcases (mem_relPairs Q t q).mp hq with ⟨i, hrel, rfl⟩
      exact (mem_relPairs Q tNext _).mpr ⟨i, hrel.trans (le_of_lt ht_lt), rfl⟩
    · intro q hq
      rcases (mem_unservPairsOf Q t SNext q).mp hq with ⟨i, hrel, hnot, rfl⟩
      refine (mem_unservPairsOf Q tNext _ _).mpr ⟨i, hrel.trans (le_of_lt ht_lt), ?_, rfl⟩
      rw [mem_updateServed]; push Not
      refine ⟨hnot, fun _ hhit => ?_⟩
      rw [hitsSegList_singleton] at hhit
      apply hnot; rw [mem_updateServed]; right; exact ⟨hrel, hhit ▸ hxNext_hit⟩
    · intro q hq
      rcases (mem_unservPairsOf Q tNext _ q).mp hq with ⟨i, hrel, _, rfl⟩
      exact (mem_relPairs Q tNext _).mpr ⟨i, hrel, rfl⟩
    · intro q hq
      rcases (mem_relPairs Q tNext q).mp hq with ⟨i, hrel, rfl⟩
      rcases le_or_gt (Q.req i).rel t with hle | hgt
      · left; exact (mem_relPairs Q t _).mpr ⟨i, hle, rfl⟩
      · right; exact le_antisymm hrel (hno_mid i hgt)
    · intro q hq hnotS hqne
      rcases (mem_relPairs Q tNext q).mp hq with ⟨i, hrel, rfl⟩
      have hgt : t < (Q.req i).rel := by
        by_contra hle; push Not at hle
        exact hnotS ((mem_relPairs Q t _).mpr ⟨i, hle, rfl⟩)
      refine (mem_unservPairsOf Q tNext _ _).mpr ⟨i, hrel, ?_, rfl⟩
      rw [mem_updateServed]; push Not
      refine ⟨fun hiS => by linarith [hrel_SNext i hiS], fun _ hhit => ?_⟩
      rw [hitsSegList_singleton] at hhit; exact hqne hhit
    · intro q hq
      rcases (mem_unservPairsOf Q tNext _ q).mp hq with ⟨i, hrel, hnot, rfl⟩
      rw [mem_updateServed] at hnot; push Not at hnot
      rcases le_or_gt (Q.req i).rel t with hle | hgt
      · left; exact (mem_unservPairsOf Q t SNext _).mpr ⟨i, hle, hnot.1, rfl⟩
      · right
        refine ⟨le_antisymm hrel (hno_mid i hgt), fun hpos => ?_⟩
        exact hnot.2 hrel (by rw [hitsSegList_singleton]; exact hpos)
    · rcases htNext_ex with ⟨i, hi⟩
      exact ⟨(Q.req i).pos, (mem_relPairs Q tNext _).mpr ⟨i, hi.le, by rw [hi]⟩⟩
  rcases runTimedWaypoints_induction Q fwGoldStepper Inv hinit hstep with
    ⟨xLast, SLast, pref, hInvLast, hServLast, hWLast⟩
  rw [← knownNClosedAlg_traj_eq Q] at hServLast
  have hvalid := knownNClosedAlg_valid_of_state Q xLast SLast pref hServLast hWLast
  set ULast := unservPairsOf Q (lastRel Q) (updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)])
  have hmk : closedMakespan Q (knownNClosedAlg.traj Q) ≤
      lastRel Q + finishDist xLast (unservLeft ULast) (unservRight ULast) :=
    closedMakespan_le hvalid
  have hrel_eq : relPairs Q (lastRel Q) = allPairs Q := relPairs_eq_allPairs Q le_rfl
  have hlast_le_B : lastRel Q ≤ reqPairBound (relPairs Q (lastRel Q))
      (relPairs_nonempty Q (lastRel_nonneg Q)) := by
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => (Q.req i).rel) with
      ⟨i, _, hi⟩
    have hmem : ((Q.req i).pos, (Q.req i).rel) ∈ relPairs Q (lastRel Q) :=
      (mem_relPairs Q (lastRel Q) _).mpr ⟨i, rel_le_lastRel Q i, rfl⟩
    have h1 := single_le_reqPairBound (hS := relPairs_nonempty Q (lastRel_nonneg Q)) hmem
    change (Q.req i).rel + |(Q.req i).pos| ≤ _ at h1
    change lastRel Q = (Q.req i).rel at hi
    linarith [abs_nonneg (Q.req i).pos]
  have hfin_le := goldInv_fin_le_Bt hInvLast hlast_le_B
  have hB_le : reqPairBound (relPairs Q (lastRel Q)) (relPairs_nonempty Q (lastRel_nonneg Q)) ≤
      closedOpt Q := by
    have h1 := reqPairBound_allPairs_le_closedOpt Q
    convert h1 using 1
    congr 1
  have hc : (0 : ℝ) ≤ 131 / 80 := by norm_num
  have hfin_c : lastRel Q + finishDist xLast (unservLeft ULast) (unservRight ULast) ≤
      (131 / 80 : ℝ) * closedOpt Q := by
    calc _ ≤ cRatio * reqPairBound (relPairs Q (lastRel Q))
            (relPairs_nonempty Q (lastRel_nonneg Q)) := hfin_le
      _ = (131 / 80 : ℝ) * reqPairBound (relPairs Q (lastRel Q))
            (relPairs_nonempty Q (lastRel_nonneg Q)) := rfl
      _ ≤ (131 / 80 : ℝ) * closedOpt Q := mul_le_mul_of_nonneg_left hB_le hc
  exact hmk.trans hfin_c

/-- Existence of a closed-feasible online algorithm for known-`n` closed online TSP with competitive
ratio strictly below `1.64` (by margin `ε = 1 / 400`). -/
public theorem refutation_knownN_closed_exists :
    ∃ (A : OnlineAlg), A.FeasibleClosed ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} (Q : Instance n),
        closedMakespan Q (A.traj Q) ≤ (1.64 - ε) * closedOpt Q := by
  refine ⟨knownNClosedAlg, knownNClosedAlg_feasibleClosed, 1 / 400, by norm_num, fun Q => ?_⟩
  have h := theorem_knownN_closed_upper Q
  have heq : (1.64 : ℝ) - 1 / 400 = 131 / 80 := by norm_num
  rw [heq]; exact h

/-- Direct refutation of Lemma 5 (Appendix A, `main.tex:730-757`, `arXiv:2206.00655v1`), which
claimed a `1.64` competitive-ratio lower bound for closed online TSP even when `n` is known in
advance. `knownNClosedAlg` achieves `131 / 80 = 1.64 - 1 / 400` on every instance. -/
public theorem refutation_knownN_closed :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ (A : OnlineAlg), A.FeasibleClosed →
        ∃ (n : ℕ) (Q : Instance n), 0 < span Q ∧
          (1.64 - ε) * closedOpt Q < closedMakespan Q (A.traj Q)) := by
  intro hclaim
  rcases hclaim (1 / 400) (by norm_num) knownNClosedAlg knownNClosedAlg_feasibleClosed with
    ⟨n, Q, _, hgt⟩
  have hle := theorem_knownN_closed_upper Q
  have heq : (1.64 : ℝ) - 1 / 400 = 131 / 80 := by norm_num
  rw [heq] at hgt
  linarith

/-- Non-degenerate witness (`n = 2`, `0 < span witnessInst`, `0 < closedOpt witnessInst`)
jointly exercising `knownNClosedAlg`, `knownNOpenAlg`, `theorem_knownN_closed_upper`, and
`theorem_knownN_open_upper`. -/
public theorem witness_knownN_closed :
    0 < span witnessInst ∧ 0 < closedOpt witnessInst ∧
      closedMakespan witnessInst (knownNClosedAlg.traj witnessInst) ≤
        (131 / 80 : ℝ) * closedOpt witnessInst ∧
      openMakespan witnessInst (knownNOpenAlg.traj witnessInst) ≤
        2 * openOpt witnessInst := by
  have hsp : 0 < span witnessInst := witness_main_theorems.1
  have hcopt : 0 < closedOpt witnessInst := witness_main_theorems.2.2.1
  exact ⟨hsp, hcopt, theorem_knownN_closed_upper witnessInst, theorem_knownN_open_upper witnessInst⟩

end

end Papers.arxiv_2206_00655
