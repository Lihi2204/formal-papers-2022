module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerie King, Alex Thomo, Quinton Yong,
   "Computing (1+epsilon)-Approximate Degeneracy in Sublinear Time", arXiv:2211.04627,
   https://arxiv.org/abs/2211.04627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04627.PeelingIteration

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Count

/-!
# Executable Queue Implementation of Algorithm 1 (Lines 4–25) and Lemma `lem:t(v)value`

This module formalizes the exact two-phase queue state machine of Algorithm 1 (`main.tex:188-209`):
- Phase 1 (`runQueuePhase1`, Lines 6–17): scans active vertices and their neighbor samples,
  recording `Sampled(u)` lists (with multiplicity) and moving vertices whose counter `t(v)` falls
  below `l * k(v) / deg(v)` into `L` and `Q` (at most once per vertex).
- Phase 2 (`runQueuePhase2`, Lines 18–25): drains `Q`, decrementing `t(v)` for each
  `v ∈ Sampled(u)` still in `H` and enqueuing newly peeled vertices.

## Main definitions

- `Papers.arxiv_2211_04627.QueueState`, `Papers.arxiv_2211_04627.runQueuePhase1`,
  `Papers.arxiv_2211_04627.runQueuePhase2`, `Papers.arxiv_2211_04627.runQueueIter`.

## Main results

- `Papers.arxiv_2211_04627.runQueueIter_tVal_eq` (Lemma `lem:t(v)value`, `main.tex:255-261`):
  at Line 26, for every surviving `v ∈ H \ P`, `t(v)` equals the exact number of `v`'s sampled
  neighbors in `H`.
- `Papers.arxiv_2211_04627.runQueueIter_H_eq_sampledPeelFinal`: the surviving set `H` at Line 26
  equals the greatest fixed point `sampledPeelFinal`.
- `Papers.arxiv_2211_04627.runQueueIter_work_le` (`main.tex:367`): total operations in Lines 6–25
  are at most `2 * iterSampleTotal + |activeVerts|`.
-/

public section

namespace Papers.arxiv_2211_04627

open Finset SimpleGraph

section QueueStateMachine

/-- **Executable state of one iteration of Algorithm 1 (Lines 4–25, `main.tex:188-209`)**:
tracks current high-degree set `H`, FIFO queue `Q` of removed nodes pending propagation, the sets
of enqueued/dequeued nodes, per-node `Sampled(u)` lists (with multiplicity), live counters
`t(v)`, and an explicit work counter `work`. -/
structure QueueState (n : ℕ) where
  /-- Current set `H` of surviving high-degree vertices. -/
  H : Finset (Fin n)
  /-- FIFO queue `Q` of vertices moved from `H` to `L` awaiting propagation. -/
  Q : List (Fin n)
  /-- Set of vertices ever enqueued into `Q` (guarantees single enqueue per vertex). -/
  enqueued : Finset (Fin n)
  /-- Set of vertices already dequeued from `Q` and propagated. -/
  dequeued : Finset (Fin n)
  /-- For each `u`, list `Sampled(u)` of nodes `v` that sampled `u` while `u ∈ H`. -/
  sampledBy : Fin n → List (Fin n)
  /-- Current counter `t(v)` for each vertex `v`. -/
  tVal : Fin n → ℕ
  /-- Explicit operation counter (sample steps + queue propagation steps). -/
  work : ℕ

/-- Initial queue state at Lines 4–5 of Algorithm 1. -/
noncomputable def initQueueState {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) : QueueState n where
  H := initHigh A l P
  Q := []
  enqueued := ∅
  dequeued := ∅
  sampledBy := fun _ ↦ []
  tVal := fun v ↦ sampleCount A l P p v
  work := 0

/-- Single sample step (Lines 10–17 of Algorithm 1) for vertex `v` drawing neighbor `u`.
Includes the single-enqueue guard (`v ∈ st.H`, matching `main.tex:367`). -/
noncomputable def queueSampleStep {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (st : QueueState n) (v u : Fin n) : QueueState n := by
  classical
  exact if u ∈ st.H then
    { st with
      sampledBy := Function.update st.sampledBy u (v :: st.sampledBy u)
      work := st.work + 1 }
  else
    let tNew := st.tVal v - 1
    let st1 : QueueState n :=
      { st with tVal := Function.update st.tVal v tNew, work := st.work + 1 }
    if v ∈ st1.H ∧ ¬ keepThreshold A l P p v tNew then
      { st1 with
        H := st1.H.erase v
        Q := st1.Q ++ [v]
        enqueued := insert v st1.enqueued }
    else
      st1

/-- Execute the inner sampling loop (Lines 9–17) for one active vertex `v` across its `k(v)`
samples. -/
noncomputable def queueSampleVertex {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (samples : IterSamples A l P p) (st : QueueState n)
    (v : Fin n) : QueueState n :=
  (List.finRange (sampleCount A l P p v)).foldl
    (fun s i ↦ queueSampleStep A l P p s v (samples v i)) st

/-- Execute Phase 1 (Lines 6–17) across all active vertices in canonical `Fin n` order. -/
noncomputable def runQueuePhase1 {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (samples : IterSamples A l P p) : QueueState n := by
  classical
  exact ((List.finRange n).filter fun v ↦ decide (v ∈ activeVerts A l P)).foldl
    (queueSampleVertex A l P p samples) (initQueueState A l P p)

/-- Single propagation update (Lines 21–25) when `u` is dequeued and `v ∈ Sampled(u)`. -/
noncomputable def queuePropagateStep {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (st : QueueState n) (v : Fin n) : QueueState n := by
  classical
  exact if v ∈ st.H then
    let tNew := st.tVal v - 1
    let st1 : QueueState n :=
      { st with tVal := Function.update st.tVal v tNew, work := st.work + 1 }
    if ¬ keepThreshold A l P p v tNew then
      { st1 with
        H := st1.H.erase v
        Q := st1.Q ++ [v]
        enqueued := insert v st1.enqueued }
    else
      st1
  else
    { st with work := st.work + 1 }

/-- Dequeue one node `u` from `Q` and propagate to every `v ∈ Sampled(u)` (Lines 19–25). -/
noncomputable def queueDequeueOnce {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (st : QueueState n) : QueueState n :=
  match st.Q with
  | [] => st
  | u :: rest =>
    let stPop := { st with Q := rest, dequeued := insert u st.dequeued, work := st.work + 1 }
    (st.sampledBy u).foldl (queuePropagateStep A l P p) stPop

/-- Execute Phase 2 (`while Q ≠ ∅`, Lines 18–25) for up to `fuel` dequeues (with `fuel = n`,
always sufficient because each vertex is enqueued at most once). -/
noncomputable def runQueuePhase2 {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) : ℕ → QueueState n → QueueState n
  | 0, st => st
  | fuel + 1, st =>
    if st.Q.isEmpty then st else runQueuePhase2 A l P p fuel (queueDequeueOnce A l P p st)

/-- Full execution of one iteration of Algorithm 1 (Lines 4–25). -/
noncomputable def runQueueIter {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) : QueueState n :=
  runQueuePhase2 A l P p n (runQueuePhase1 A l P p samples)

/-- Shared set-partition invariants on `(H, Q, enqueued)` maintained throughout Phases 1 and 2. -/
private structure QueueSetsInv {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (st : QueueState n) : Prop where
  hP_sub : P ⊆ st.H
  hH_sub : st.H ⊆ initHigh A l P
  henq_sub : st.enqueued ⊆ activeVerts A l P
  hH_disj_enq : Disjoint st.H st.enqueued
  hQ_nodup : st.Q.Nodup
  hH_union_enq : st.H ∪ st.enqueued = initHigh A l P

private lemma QueueSetsInv.of_eq {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {st st' : QueueState n} (hinv : QueueSetsInv A l P st)
    (hH : st'.H = st.H) (hQ : st'.Q = st.Q) (henq : st'.enqueued = st.enqueued) :
    QueueSetsInv A l P st' :=
  ⟨hH ▸ hinv.hP_sub, hH ▸ hinv.hH_sub, henq ▸ hinv.henq_sub,
    hH ▸ henq ▸ hinv.hH_disj_enq, hQ ▸ hinv.hQ_nodup, hH ▸ henq ▸ hinv.hH_union_enq⟩

private lemma queueSetsInv_enqueue {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {st : QueueState n} (hinv : QueueSetsInv A l P st)
    {v : Fin n} (hvA : v ∈ activeVerts A l P) (hvH : v ∈ st.H) (hv_not_Q : v ∉ st.Q)
    (tv' : Fin n → ℕ) (w' : ℕ) :
    QueueSetsInv A l P
      { st with
        tVal := tv'
        work := w'
        H := st.H.erase v
        Q := st.Q ++ [v]
        enqueued := insert v st.enqueued } := by
  have hvP : v ∉ P := (mem_activeVerts_iff.mp hvA).2
  exact
    { hP_sub := fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hvP (h ▸ hx), hinv.hP_sub hx⟩
      hH_sub := (Finset.erase_subset v st.H).trans hinv.hH_sub
      henq_sub := Finset.insert_subset hvA hinv.henq_sub
      hH_disj_enq := Finset.disjoint_left.mpr fun x hxH hxE ↦ by
        rcases Finset.mem_erase.mp hxH with ⟨hxv, hxH'⟩
        rcases Finset.mem_insert.mp hxE with rfl | hxE'
        · exact hxv rfl
        · exact Finset.disjoint_left.mp hinv.hH_disj_enq hxH' hxE'
      hQ_nodup := List.nodup_append.mpr ⟨hinv.hQ_nodup, List.nodup_singleton v,
        fun x hx y hy hxy ↦ hv_not_Q ((List.mem_singleton.mp hy ▸ hxy) ▸ hx)⟩
      hH_union_enq := by
        dsimp only
        rw [← hinv.hH_union_enq]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
        by_cases hxv : x = v
        · subst hxv; simp [hvH]
        · simp [hxv] }

/-- Structural loop invariant maintained throughout Phase 1 (after scanning prefix `seen` of
`activeVerts`) and Phase 2 (with `seen = activeVerts`). -/
private structure QueueInv {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) (seen : Finset (Fin n)) (st : QueueState n) :
    Prop extends QueueSetsInv A l P st where
  hQ_disj_deq : Disjoint st.Q.toFinset st.dequeued
  hQ_union_deq : st.Q.toFinset ∪ st.dequeued = st.enqueued
  hseen_sub : seen ⊆ activeVerts A l P
  henq_seen : st.enqueued ⊆ seen
  hunseen_t : ∀ v ∉ seen, st.tVal v = sampleCount A l P p v
  hunseen_sb : ∀ v ∉ seen, ∀ u, (st.sampledBy u).count v = 0
  hsb_in_H : ∀ v ∈ seen, ∀ u ∈ st.H,
    (st.sampledBy u).count v = #(Finset.univ.filter fun i ↦ samples v i = u)
  hsb_le : ∀ v ∈ seen, ∀ u,
    (st.sampledBy u).count v ≤ #(Finset.univ.filter fun i ↦ samples v i = u)
  htVal_eq : ∀ v ∈ seen, v ∈ st.H →
    st.tVal v = ∑ u ∈ st.H ∪ st.Q.toFinset, (st.sampledBy u).count v
  htVal_keep : ∀ v ∈ seen, v ∈ st.H → keepThreshold A l P p v (st.tVal v)
  hsb_sum_le : ∑ u : Fin n, (st.sampledBy u).length ≤
    ∑ v ∈ seen, sampleCount A l P p v
  hwork_phase : st.work ≤
    (∑ v ∈ seen, sampleCount A l P p v) +
      ∑ u ∈ st.dequeued, ((st.sampledBy u).length + 1)
  hpre_fix : ∀ S : Finset (Fin n), S ⊆ initHigh A l P →
    (∀ v ∈ S, v ∉ P → keepThreshold A l P p v (sampledInCount (samples v) S)) → S ⊆ st.H

private lemma sum_count_eq_sampledInCount {n k : ℕ} (S : Fin k → Fin n) (T : Finset (Fin n)) :
    ∑ u ∈ T, #(Finset.univ.filter fun i : Fin k ↦ S i = u) = sampledInCount S T := by
  rw [sampledInCount_eq_card_filter, ← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, huT, hi⟩ ↦ hi ▸ huT, fun hiT ↦ ⟨S i, hiT, rfl⟩⟩
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun i h₁ h₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]

/-- Invariant for the inner `for i` loop of `queueSampleVertex` after processing the first `j`
samples of vertex `v` (`v ∈ activeVerts \ seen`). -/
private structure InnerInv {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) (seen : Finset (Fin n)) (v : Fin n)
    (j : ℕ) (st : QueueState n) : Prop extends QueueSetsInv A l P st where
  hdeq_empty : st.dequeued = ∅
  hQ_eq_enq : st.Q.toFinset = st.enqueued
  henq_seen : st.enqueued ⊆ insert v seen
  hother_t : ∀ w ∉ insert v seen, st.tVal w = sampleCount A l P p w
  hother_sb : ∀ w ∉ insert v seen, ∀ u, (st.sampledBy u).count w = 0
  hseen_sb_H : ∀ w ∈ seen, ∀ u ∈ st.H,
    (st.sampledBy u).count w = #(Finset.univ.filter fun i ↦ samples w i = u)
  hseen_sb_le : ∀ w ∈ seen, ∀ u,
    (st.sampledBy u).count w ≤ #(Finset.univ.filter fun i ↦ samples w i = u)
  hseen_t : ∀ w ∈ seen, w ∈ st.H →
    st.tVal w = ∑ u ∈ st.H ∪ st.Q.toFinset, (st.sampledBy u).count w
  hseen_keep : ∀ w ∈ seen, w ∈ st.H → keepThreshold A l P p w (st.tVal w)
  hv_sb_H : ∀ u ∈ st.H,
    (st.sampledBy u).count v =
      #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦ i.val < j ∧ samples v i = u)
  hv_sb_le : ∀ u,
    (st.sampledBy u).count v ≤
      #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦ i.val < j ∧ samples v i = u)
  hv_t : v ∈ st.H →
    st.tVal v = (sampleCount A l P p v - j) +
      ∑ u ∈ st.H ∪ st.Q.toFinset, (st.sampledBy u).count v
  hv_keep : v ∈ st.H → keepThreshold A l P p v (st.tVal v)
  hsb_sum_le : ∑ u : Fin n, (st.sampledBy u).length ≤
    (∑ w ∈ seen, sampleCount A l P p w) + j
  hwork_le : st.work ≤ (∑ w ∈ seen, sampleCount A l P p w) + j
  hpre_fix : ∀ S : Finset (Fin n), S ⊆ initHigh A l P →
    (∀ w ∈ S, w ∉ P → keepThreshold A l P p w (sampledInCount (samples w) S)) → S ⊆ st.H

private lemma sum_length_update_cons {n : ℕ} (f : Fin n → List (Fin n)) (u v : Fin n) :
    ∑ x : Fin n, (Function.update f u (v :: f u) x).length =
      (∑ x : Fin n, (f x).length) + 1 := by
  have h1 : ∑ x ∈ Finset.univ.erase u, (Function.update f u (v :: f u) x).length =
      ∑ x ∈ Finset.univ.erase u, (f x).length :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ (fun x ↦ (f x).length) (Finset.mem_univ u),
    Function.update_self, List.length_cons, h1]
  omega

private lemma queueSampleStep_preserves_innerInv {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} {samples : IterSamples A l P p} {seen : Finset (Fin n)}
    {v : Fin n} (hvA : v ∈ activeVerts A l P) (hv_not_seen : v ∉ seen)
    {j : ℕ} (hj : j < sampleCount A l P p v) {st : QueueState n}
    (hinv : InnerInv A l P p samples seen v j st) :
    InnerInv A l P p samples seen v (j + 1)
      (queueSampleStep A l P p st v (samples v ⟨j, hj⟩)) := by
  classical
  set idx : Fin (sampleCount A l P p v) := ⟨j, hj⟩
  set u := samples v idx
  have hvP : v ∉ P := (mem_activeVerts_iff.mp hvA).2
  have hfilt_step : ∀ x : Fin n,
      (Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦ i.val < j + 1 ∧ samples v i = x) =
      if x = u then
        insert idx (Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
          i.val < j ∧ samples v i = x)
      else
        Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦ i.val < j ∧ samples v i = x := by
    intro x
    split_ifs with hxu
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, heq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heqj
        · exact Or.inr ⟨hlt', heq⟩
        · exact Or.inl (Fin.ext heqj)
      · rintro (rfl | ⟨hlt', heq⟩)
        · exact ⟨Nat.lt_succ_self j, hxu.symm⟩
        · exact ⟨Nat.lt_succ_of_lt hlt', heq⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hlt, heq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heqj
        · exact ⟨hlt', heq⟩
        · have hi : i = idx := Fin.ext heqj
          exact absurd (heq.symm.trans (by rw [hi])) hxu
      · exact fun ⟨hlt', heq⟩ ↦ ⟨Nat.lt_succ_of_lt hlt', heq⟩
  have hidx_not_mem : ∀ x,
      idx ∉ Finset.univ.filter (fun i : Fin (sampleCount A l P p v) ↦
        i.val < j ∧ samples v i = x) := fun x h ↦ by
    have hlt := (Finset.mem_filter.mp h).2.1
    dsimp only [idx] at hlt
    omega
  by_cases huH : u ∈ st.H
  · -- Branch 1: `u ∈ st.H`, prepend `v` to `sampledBy u`.
    have hstep : queueSampleStep A l P p st v u =
        { st with
          sampledBy := Function.update st.sampledBy u (v :: st.sampledBy u)
          work := st.work + 1 } := by
      unfold queueSampleStep
      simp only [huH, ↓reduceIte]
    rw [hstep]
    have hsb_other : ∀ w, w ≠ v → ∀ x,
        (Function.update st.sampledBy u (v :: st.sampledBy u) x).count w =
          (st.sampledBy x).count w := fun w hw x ↦ by
      by_cases hxu : x = u
      · subst hxu; rw [Function.update_self, List.count_cons_of_ne (Ne.symm hw)]
      · rw [Function.update_of_ne hxu]
    have hsb_v : ∀ x,
        (Function.update st.sampledBy u (v :: st.sampledBy u) x).count v =
          (st.sampledBy x).count v + if x = u then 1 else 0 := fun x ↦ by
      by_cases hxu : x = u
      · subst hxu; simp [Function.update_self, List.count_cons_self]
      · simp [hxu]
    refine
      { toQueueSetsInv := hinv.toQueueSetsInv.of_eq rfl rfl rfl
        hdeq_empty := hinv.hdeq_empty
        hQ_eq_enq := hinv.hQ_eq_enq
        henq_seen := hinv.henq_seen
        hother_t := hinv.hother_t
        hother_sb := fun w hw x ↦ by
          dsimp only
          rw [hsb_other w (fun h ↦ hw (h ▸ Finset.mem_insert_self v seen)) x]
          exact hinv.hother_sb w hw x
        hseen_sb_H := fun w hw x hx ↦ by
          dsimp only
          rw [hsb_other w (fun h ↦ hv_not_seen (h ▸ hw)) x]
          exact hinv.hseen_sb_H w hw x hx
        hseen_sb_le := fun w hw x ↦ by
          dsimp only
          rw [hsb_other w (fun h ↦ hv_not_seen (h ▸ hw)) x]
          exact hinv.hseen_sb_le w hw x
        hseen_t := fun w hw hwH ↦ by
          dsimp only
          have hcongr : ∑ x ∈ st.H ∪ st.Q.toFinset,
              (Function.update st.sampledBy u (v :: st.sampledBy u) x).count w =
              ∑ x ∈ st.H ∪ st.Q.toFinset, (st.sampledBy x).count w :=
            Finset.sum_congr rfl fun x _ ↦ hsb_other w (fun h ↦ hv_not_seen (h ▸ hw)) x
          rw [hcongr]
          exact hinv.hseen_t w hw hwH
        hseen_keep := hinv.hseen_keep
        hv_sb_H := fun x hx ↦ by
          dsimp only
          rw [hsb_v x, hfilt_step x]
          split_ifs with hxu
          · rw [Finset.card_insert_of_notMem (hidx_not_mem x), hinv.hv_sb_H x hx]
          · rw [Nat.add_zero, hinv.hv_sb_H x hx]
        hv_sb_le := fun x ↦ by
          dsimp only
          rw [hsb_v x, hfilt_step x]
          split_ifs with hxu
          · rw [Finset.card_insert_of_notMem (hidx_not_mem x)]
            exact Nat.add_le_add_right (hinv.hv_sb_le x) 1
          · rw [Nat.add_zero]; exact hinv.hv_sb_le x
        hv_t := fun hvH ↦ by
          dsimp only
          have hsum_v : ∑ x ∈ st.H ∪ st.Q.toFinset,
              (Function.update st.sampledBy u (v :: st.sampledBy u) x).count v =
              (∑ x ∈ st.H ∪ st.Q.toFinset, (st.sampledBy x).count v) + 1 := by
            simp_rw [hsb_v, Finset.sum_add_distrib]
            have hu_mem : u ∈ st.H ∪ st.Q.toFinset := Finset.mem_union_left _ huH
            rw [Finset.sum_ite_eq' _ u (fun _ ↦ 1)]
            simp only [hu_mem, ↓reduceIte]
          rw [hsum_v, hinv.hv_t hvH]
          omega
        hv_keep := hinv.hv_keep
        hsb_sum_le := by
          dsimp only
          rw [sum_length_update_cons]
          have := hinv.hsb_sum_le
          omega
        hwork_le := by
          dsimp only
          have := hinv.hwork_le
          omega
        hpre_fix := hinv.hpre_fix }
  · -- Branch 2: `u ∉ st.H`, decrement `tVal v` and possibly move `v` from `H` to `L` and `Q`.
    set tNew := st.tVal v - 1
    have hv_sb_le_step : ∀ x, (st.sampledBy x).count v ≤
        #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
          i.val < j + 1 ∧ samples v i = x) := fun x ↦ by
      refine (hinv.hv_sb_le x).trans (Finset.card_le_card fun i hi ↦ ?_)
      rcases Finset.mem_filter.mp hi with ⟨_, hlt, heq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hlt, heq⟩
    have hv_sb_H_step : ∀ x ∈ st.H, (st.sampledBy x).count v =
        #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
          i.val < j + 1 ∧ samples v i = x) := fun x hx ↦ by
      have hxu : x ≠ u := fun h ↦ huH (h ▸ hx)
      rw [hinv.hv_sb_H x hx, hfilt_step x]
      simp only [hxu, ↓reduceIte]
    by_cases hrem : v ∈ st.H ∧ ¬ keepThreshold A l P p v tNew
    · -- Branch 2a: `v` is removed from `H` and appended to `Q`.
      have hstep : queueSampleStep A l P p st v u =
          { st with
            tVal := Function.update st.tVal v tNew
            work := st.work + 1
            H := st.H.erase v
            Q := st.Q ++ [v]
            enqueued := insert v st.enqueued } := by
        unfold queueSampleStep
        simp only [huH, ↓reduceIte, tNew, hrem.1, hrem.2, not_false_eq_true, and_self]
      rw [hstep]
      have hv_not_enq : v ∉ st.enqueued :=
        Finset.disjoint_left.mp hinv.hH_disj_enq hrem.1
      have hv_not_Q : v ∉ st.Q := by
        intro hmem
        exact hv_not_enq (hinv.hQ_eq_enq ▸ List.mem_toFinset.mpr hmem)
      have hHQ_eq : st.H.erase v ∪ (st.Q ++ [v]).toFinset = st.H ∪ st.Q.toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
        by_cases hxv : x = v
        · subst hxv; simp [hrem.1]
        · simp [hxv]
      refine
        { toQueueSetsInv := queueSetsInv_enqueue hinv.toQueueSetsInv hvA hrem.1 hv_not_Q _ _
          hdeq_empty := hinv.hdeq_empty
          hQ_eq_enq := by
            dsimp only
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq, hinv.hQ_eq_enq, Finset.union_singleton]
          henq_seen := Finset.insert_subset (Finset.mem_insert_self v seen) hinv.henq_seen
          hother_t := fun w hw ↦ by
            dsimp only
            have hwv : w ≠ v := fun h ↦ hw (h ▸ Finset.mem_insert_self v seen)
            rw [Function.update_of_ne hwv]
            exact hinv.hother_t w hw
          hother_sb := hinv.hother_sb
          hseen_sb_H := fun w hw x hx ↦ hinv.hseen_sb_H w hw x (Finset.mem_of_mem_erase hx)
          hseen_sb_le := hinv.hseen_sb_le
          hseen_t := fun w hw hwH ↦ by
            dsimp only
            have hwv : w ≠ v := fun h ↦ hv_not_seen (h ▸ hw)
            rw [Function.update_of_ne hwv, hHQ_eq]
            exact hinv.hseen_t w hw (Finset.mem_of_mem_erase hwH)
          hseen_keep := fun w hw hwH ↦ by
            dsimp only
            have hwv : w ≠ v := fun h ↦ hv_not_seen (h ▸ hw)
            rw [Function.update_of_ne hwv]
            exact hinv.hseen_keep w hw (Finset.mem_of_mem_erase hwH)
          hv_sb_H := fun x hx ↦ hv_sb_H_step x (Finset.mem_of_mem_erase hx)
          hv_sb_le := hv_sb_le_step
          hv_t := fun hvH ↦ absurd hvH (Finset.notMem_erase v st.H)
          hv_keep := fun hvH ↦ absurd hvH (Finset.notMem_erase v st.H)
          hsb_sum_le := (hinv.hsb_sum_le).trans (Nat.le_succ _)
          hwork_le := by dsimp only; have := hinv.hwork_le; omega
          hpre_fix := fun S hS hkeep ↦ by
            have hS_sub : S ⊆ st.H := hinv.hpre_fix S hS hkeep
            intro x hxS
            refine Finset.mem_erase.mpr ⟨?_, hS_sub hxS⟩
            intro hxv
            have hvS : v ∈ S := hxv ▸ hxS
            have hcnt_le : sampledInCount (samples v) S ≤ tNew := by
              have hS_in_H : S ⊆ st.H ∪ st.Q.toFinset := hS_sub.trans Finset.subset_union_left
              have hpart1 : #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
                  i.val < j ∧ samples v i ∈ S) ≤
                  ∑ y ∈ st.H ∪ st.Q.toFinset, (st.sampledBy y).count v := by
                calc #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
                        i.val < j ∧ samples v i ∈ S)
                    = ∑ y ∈ S, #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
                        i.val < j ∧ samples v i = y) := by
                      rw [← Finset.card_biUnion]
                      · congr 1; ext i
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
                        exact ⟨fun ⟨hlt, hmem⟩ ↦ ⟨samples v i, hmem, hlt, rfl⟩,
                          fun ⟨y, hyS, hlt, heq⟩ ↦ ⟨hlt, heq ▸ hyS⟩⟩
                      · intro y₁ _ y₂ _ hne
                        refine Finset.disjoint_left.mpr fun i h₁ h₂ ↦ hne ?_
                        rw [← (Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2]
                  _ = ∑ y ∈ S, (st.sampledBy y).count v :=
                      Finset.sum_congr rfl fun y hyS ↦ (hinv.hv_sb_H y (hS_sub hyS)).symm
                  _ ≤ ∑ y ∈ st.H ∪ st.Q.toFinset, (st.sampledBy y).count v :=
                      Finset.sum_le_sum_of_subset hS_in_H
              have hpart2 : #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
                  j + 1 ≤ i.val ∧ samples v i ∈ S) ≤ sampleCount A l P p v - (j + 1) := by
                have hsub : (Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
                    j + 1 ≤ i.val ∧ samples v i ∈ S) ⊆
                    Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦ j + 1 ≤ i.val :=
                  fun _ hi ↦
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
                refine (Finset.card_le_card hsub).trans ?_
                have hinj : #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
                    j + 1 ≤ i.val) ≤ #(Finset.range (sampleCount A l P p v - (j + 1))) :=
                  Finset.card_le_card_of_injOn (fun i ↦ i.val - (j + 1))
                    (fun i hi ↦ by
                      have hle := (Finset.mem_filter.mp hi).2
                      exact Finset.mem_range.mpr (by dsimp only; omega))
                    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
                      have h1 := (Finset.mem_filter.mp hi₁).2
                      have h2 := (Finset.mem_filter.mp hi₂).2
                      dsimp only at heq
                      exact Fin.ext (by omega))
                simpa only [Finset.card_range] using hinj
              have hsplit : sampledInCount (samples v) S ≤
                  #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
                    i.val < j ∧ samples v i ∈ S) +
                  #(Finset.univ.filter fun i : Fin (sampleCount A l P p v) ↦
                    j + 1 ≤ i.val ∧ samples v i ∈ S) := by
                rw [sampledInCount_eq_card_filter]
                refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
                intro i hi
                have hiS : samples v i ∈ S := (Finset.mem_filter.mp hi).2
                have hi_ne : i.val ≠ j := by
                  intro heq
                  have hidx : i = idx := Fin.ext heq
                  have huS : u ∈ S := by dsimp only [u]; rw [← hidx]; exact hiS
                  exact huH (hS_sub huS)
                rcases lt_or_gt_of_ne hi_ne with hlt | hgt
                · exact Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hiS⟩)
                · exact Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hiS⟩)
              have ht_eq := hinv.hv_t hrem.1
              dsimp only [tNew]
              omega
            exact hrem.2 (keepThreshold_mono (hkeep v hvS hvP) hcnt_le) }
    · -- Branch 2b: `v` stays in `H` (or was already removed).
      have hstep : queueSampleStep A l P p st v u =
          { st with tVal := Function.update st.tVal v tNew, work := st.work + 1 } := by
        unfold queueSampleStep
        simp only [huH, ↓reduceIte, tNew, hrem]
      rw [hstep]
      refine
        { toQueueSetsInv := hinv.toQueueSetsInv.of_eq rfl rfl rfl
          hdeq_empty := hinv.hdeq_empty
          hQ_eq_enq := hinv.hQ_eq_enq
          henq_seen := hinv.henq_seen
          hother_t := fun w hw ↦ by
            dsimp only
            have hwv : w ≠ v := fun h ↦ hw (h ▸ Finset.mem_insert_self v seen)
            rw [Function.update_of_ne hwv]
            exact hinv.hother_t w hw
          hother_sb := hinv.hother_sb
          hseen_sb_H := hinv.hseen_sb_H
          hseen_sb_le := hinv.hseen_sb_le
          hseen_t := fun w hw hwH ↦ by
            dsimp only
            have hwv : w ≠ v := fun h ↦ hv_not_seen (h ▸ hw)
            rw [Function.update_of_ne hwv]
            exact hinv.hseen_t w hw hwH
          hseen_keep := fun w hw hwH ↦ by
            dsimp only
            have hwv : w ≠ v := fun h ↦ hv_not_seen (h ▸ hw)
            rw [Function.update_of_ne hwv]
            exact hinv.hseen_keep w hw hwH
          hv_sb_H := hv_sb_H_step
          hv_sb_le := hv_sb_le_step
          hv_t := fun hvH ↦ by
            dsimp only
            rw [Function.update_self]
            have ht_eq := hinv.hv_t hvH
            dsimp only [tNew]
            omega
          hv_keep := fun hvH ↦ by
            dsimp only
            rw [Function.update_self]
            by_contra hnot
            exact hrem ⟨hvH, hnot⟩
          hsb_sum_le := (hinv.hsb_sum_le).trans (Nat.le_succ _)
          hwork_le := by dsimp only; have := hinv.hwork_le; omega
          hpre_fix := hinv.hpre_fix }

private lemma queueSampleVertex_preserves_queueInv {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} (hl : 0 < l) {samples : IterSamples A l P p}
    {seen : Finset (Fin n)} {v : Fin n} (hvA : v ∈ activeVerts A l P) (hv_not_seen : v ∉ seen)
    {st : QueueState n} (hdeq : st.dequeued = ∅) (hinv : QueueInv A l P p samples seen st) :
    (queueSampleVertex A l P p samples st v).dequeued = ∅ ∧
      QueueInv A l P p samples (insert v seen) (queueSampleVertex A l P p samples st v) := by
  have hQ_eq_enq : st.Q.toFinset = st.enqueued := by
    have := hinv.hQ_union_deq
    rwa [hdeq, Finset.union_empty] at this
  have hwork0 : st.work ≤ ∑ w ∈ seen, sampleCount A l P p w := by
    simpa only [hdeq, Finset.sum_empty, add_zero] using hinv.hwork_phase
  have hinit : InnerInv A l P p samples seen v 0 st :=
    { toQueueSetsInv := hinv.toQueueSetsInv
      hdeq_empty := hdeq
      hQ_eq_enq := hQ_eq_enq
      henq_seen := hinv.henq_seen.trans (Finset.subset_insert v seen)
      hother_t := fun w hw ↦ hinv.hunseen_t w (fun h ↦ hw (Finset.mem_insert_of_mem h))
      hother_sb := fun w hw u ↦ hinv.hunseen_sb w (fun h ↦ hw (Finset.mem_insert_of_mem h)) u
      hseen_sb_H := hinv.hsb_in_H
      hseen_sb_le := hinv.hsb_le
      hseen_t := hinv.htVal_eq
      hseen_keep := hinv.htVal_keep
      hv_sb_H := fun u _ ↦ by
        simp [hinv.hunseen_sb v hv_not_seen u]
      hv_sb_le := fun u ↦ by
        simp [hinv.hunseen_sb v hv_not_seen u]
      hv_t := fun _ ↦ by
        have hsum0 : ∑ u ∈ st.H ∪ st.Q.toFinset, (st.sampledBy u).count v = 0 :=
          Finset.sum_eq_zero fun u _ ↦ hinv.hunseen_sb v hv_not_seen u
        rw [hinv.hunseen_t v hv_not_seen, hsum0, Nat.sub_zero, Nat.add_zero]
      hv_keep := fun _ ↦ by
        rw [hinv.hunseen_t v hv_not_seen]
        exact keepThreshold_sampleCount hl hvA
      hsb_sum_le := by simpa only [add_zero] using hinv.hsb_sum_le
      hwork_le := by simpa only [add_zero] using hwork0
      hpre_fix := hinv.hpre_fix }
  have hfold : ∀ (m : ℕ) (hm : m ≤ sampleCount A l P p v),
      InnerInv A l P p samples seen v m
        (((List.finRange (sampleCount A l P p v)).take m).foldl
          (fun s i ↦ queueSampleStep A l P p s v (samples v i)) st) := by
    intro m hm
    induction m with
    | zero => simpa only [List.take_zero, List.foldl_nil] using hinit
    | succ m ih =>
      have htake : (List.finRange (sampleCount A l P p v)).take (m + 1) =
          (List.finRange (sampleCount A l P p v)).take m ++ [⟨m, hm⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact queueSampleStep_preserves_innerInv hvA hv_not_seen hm (ih (Nat.le_of_succ_le hm))
  have hfinal := hfold (sampleCount A l P p v) le_rfl
  rw [List.take_of_length_le (by simp)] at hfinal
  change InnerInv A l P p samples seen v (sampleCount A l P p v)
    (queueSampleVertex A l P p samples st v) at hfinal
  have hsum_ins : ∑ w ∈ insert v seen, sampleCount A l P p w =
      (∑ w ∈ seen, sampleCount A l P p w) + sampleCount A l P p v := by
    rw [Finset.sum_insert hv_not_seen, add_comm]
  refine ⟨hfinal.hdeq_empty,
    { toQueueSetsInv := hfinal.toQueueSetsInv
      hQ_disj_deq := by rw [hfinal.hdeq_empty]; exact Finset.disjoint_empty_right _
      hQ_union_deq := by rw [hfinal.hdeq_empty, Finset.union_empty, hfinal.hQ_eq_enq]
      hseen_sub := Finset.insert_subset hvA hinv.hseen_sub
      henq_seen := hfinal.henq_seen
      hunseen_t := hfinal.hother_t
      hunseen_sb := hfinal.hother_sb
      hsb_in_H := fun w hw u huH ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simpa only [Fin.is_lt, true_and] using hfinal.hv_sb_H u huH
        · exact hfinal.hseen_sb_H w hw' u huH
      hsb_le := fun w hw u ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simpa only [Fin.is_lt, true_and] using hfinal.hv_sb_le u
        · exact hfinal.hseen_sb_le w hw' u
      htVal_eq := fun w hw hwH ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simpa only [Nat.sub_self, zero_add] using hfinal.hv_t hwH
        · exact hfinal.hseen_t w hw' hwH
      htVal_keep := fun w hw hwH ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hfinal.hv_keep hwH
        · exact hfinal.hseen_keep w hw' hwH
      hsb_sum_le := hsum_ins ▸ hfinal.hsb_sum_le
      hwork_phase := by
        rw [hfinal.hdeq_empty, Finset.sum_empty, add_zero, hsum_ins]
        exact hfinal.hwork_le
      hpre_fix := hfinal.hpre_fix }⟩

private lemma runQueuePhase1_inv {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} (hl : 0 < l) (samples : IterSamples A l P p) :
    QueueInv A l P p samples (activeVerts A l P) (runQueuePhase1 A l P p samples) := by
  classical
  have hinit : (initQueueState A l P p).dequeued = ∅ ∧
      QueueInv A l P p samples ∅ (initQueueState A l P p) := by
    refine ⟨rfl,
      { hP_sub := by
          rw [initQueueState, initHigh_eq_union_activeVerts]
          exact Finset.subset_union_left
        hH_sub := Finset.Subset.refl _
        henq_sub := Finset.empty_subset _
        hH_disj_enq := Finset.disjoint_empty_right _
        hQ_nodup := List.nodup_nil
        hQ_disj_deq := Finset.disjoint_empty_right _
        hQ_union_deq := by simp [initQueueState]
        hH_union_enq := by simp [initQueueState]
        hseen_sub := Finset.empty_subset _
        henq_seen := Finset.empty_subset _
        hunseen_t := fun _ _ ↦ rfl
        hunseen_sb := fun _ _ _ ↦ rfl
        hsb_in_H := fun _ h ↦ absurd h (Finset.notMem_empty _)
        hsb_le := fun _ h ↦ absurd h (Finset.notMem_empty _)
        htVal_eq := fun _ h ↦ absurd h (Finset.notMem_empty _)
        htVal_keep := fun _ h ↦ absurd h (Finset.notMem_empty _)
        hsb_sum_le := by simp [initQueueState]
        hwork_phase := by simp [initQueueState]
        hpre_fix := fun _ hS _ ↦ hS }⟩
  have hfold_list : ∀ (L : List (Fin n)) (hnd : L.Nodup)
      (hsub : ∀ v ∈ L, v ∈ activeVerts A l P)
      (seen : Finset (Fin n)) (hdisj : ∀ v ∈ L, v ∉ seen)
      (st : QueueState n), st.dequeued = ∅ → QueueInv A l P p samples seen st →
      (L.foldl (queueSampleVertex A l P p samples) st).dequeued = ∅ ∧
        QueueInv A l P p samples (seen ∪ L.toFinset)
          (L.foldl (queueSampleVertex A l P p samples) st) := by
    intro L
    induction L with
    | nil =>
      intro _ _ seen _ st hdeq hinv
      simpa only [List.foldl_nil, List.toFinset_nil, Finset.union_empty] using ⟨hdeq, hinv⟩
    | cons v vs ih =>
      intro hnd hsub seen hdisj st hdeq hinv
      rcases List.nodup_cons.mp hnd with ⟨hv_not_vs, hnd'⟩
      have hvA : v ∈ activeVerts A l P := hsub v (List.mem_cons_self ..)
      have hv_not_seen : v ∉ seen := hdisj v (List.mem_cons_self ..)
      obtain ⟨hdeq1, hinv1⟩ :=
        queueSampleVertex_preserves_queueInv hl hvA hv_not_seen hdeq hinv
      have hdisj' : ∀ w ∈ vs, w ∉ insert v seen := fun w hw hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hws
        · exact hv_not_vs hw
        · exact hdisj w (List.mem_cons_of_mem v hw) hws
      have hrec := ih hnd' (fun w hw ↦ hsub w (List.mem_cons_of_mem v hw))
        (insert v seen) hdisj' _ hdeq1 hinv1
      have hunion : insert v seen ∪ vs.toFinset = seen ∪ (v :: vs).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
      rw [List.foldl_cons, ← hunion]
      exact hrec
  set L := (List.finRange n).filter fun v ↦ decide (v ∈ activeVerts A l P)
  have hL_nodup : L.Nodup := (List.nodup_finRange n).filter _
  have hL_toFinset : L.toFinset = activeVerts A l P := by
    ext v
    simp [L]
  have hres := hfold_list L hL_nodup (fun v hv ↦ by simpa [L] using hv) ∅
    (fun _ _ ↦ Finset.notMem_empty _) (initQueueState A l P p) hinit.1 hinit.2
  rw [Finset.empty_union, hL_toFinset] at hres
  exact hres.2

/-- Invariant for processing a prefix of `st0.sampledBy u` during `queueDequeueOnce`. -/
private structure PropInv {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) (u : Fin n) (rem : List (Fin n))
    (workBound : ℕ) (st : QueueState n) : Prop extends QueueSetsInv A l P st where
  hQ_disj_deq : Disjoint st.Q.toFinset st.dequeued
  hQ_union_deq : st.Q.toFinset ∪ st.dequeued = st.enqueued
  hu_deq : u ∈ st.dequeued
  hsb_in_H : ∀ v ∈ activeVerts A l P, ∀ x ∈ st.H,
    (st.sampledBy x).count v = #(Finset.univ.filter fun i ↦ samples v i = x)
  hsb_le : ∀ v ∈ activeVerts A l P, ∀ x,
    (st.sampledBy x).count v ≤ #(Finset.univ.filter fun i ↦ samples v i = x)
  htVal_eq : ∀ v ∈ activeVerts A l P, v ∈ st.H →
    st.tVal v = (∑ x ∈ st.H ∪ st.Q.toFinset, (st.sampledBy x).count v) + rem.count v
  htVal_keep : ∀ v ∈ activeVerts A l P, v ∈ st.H → keepThreshold A l P p v (st.tVal v)
  hsb_sum_le : ∑ x : Fin n, (st.sampledBy x).length ≤
    ∑ v ∈ activeVerts A l P, sampleCount A l P p v
  hwork_le : st.work + rem.length ≤ workBound
  hpre_fix : ∀ S : Finset (Fin n), S ⊆ initHigh A l P →
    (∀ v ∈ S, v ∉ P → keepThreshold A l P p v (sampledInCount (samples v) S)) → S ⊆ st.H

private lemma propInv_step_same_sets {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} {samples : IterSamples A l P p} {u v : Fin n}
    {rem : List (Fin n)} {workBound : ℕ} {st : QueueState n}
    (hinv : PropInv A l P p samples u (v :: rem) workBound st)
    (tv' : Fin n → ℕ)
    (htVal_eq : ∀ w ∈ activeVerts A l P, w ∈ st.H →
      tv' w = (∑ x ∈ st.H ∪ st.Q.toFinset, (st.sampledBy x).count w) + rem.count w)
    (htVal_keep : ∀ w ∈ activeVerts A l P, w ∈ st.H → keepThreshold A l P p w (tv' w)) :
    PropInv A l P p samples u rem workBound { st with tVal := tv', work := st.work + 1 } :=
  { toQueueSetsInv := hinv.toQueueSetsInv.of_eq rfl rfl rfl
    hQ_disj_deq := hinv.hQ_disj_deq
    hQ_union_deq := hinv.hQ_union_deq
    hu_deq := hinv.hu_deq
    hsb_in_H := hinv.hsb_in_H
    hsb_le := hinv.hsb_le
    htVal_eq := htVal_eq
    htVal_keep := htVal_keep
    hsb_sum_le := hinv.hsb_sum_le
    hwork_le := by
      dsimp only
      have := hinv.hwork_le
      simp only [List.length_cons] at this
      omega
    hpre_fix := hinv.hpre_fix }

private lemma queuePropagateStep_preserves_propInv {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} {samples : IterSamples A l P p} {u : Fin n}
    {v : Fin n} {rem : List (Fin n)} {workBound : ℕ} {st : QueueState n}
    (hv_not_P : v ∈ activeVerts A l P)
    (hinv : PropInv A l P p samples u (v :: rem) workBound st) :
    PropInv A l P p samples u rem workBound (queuePropagateStep A l P p st v) := by
  classical
  have hvP : v ∉ P := (mem_activeVerts_iff.mp hv_not_P).2
  by_cases hvH : v ∈ st.H
  · set tNew := st.tVal v - 1
    by_cases hrem : ¬ keepThreshold A l P p v tNew
    · have hstep : queuePropagateStep A l P p st v =
          { st with
            tVal := Function.update st.tVal v tNew
            work := st.work + 1
            H := st.H.erase v
            Q := st.Q ++ [v]
            enqueued := insert v st.enqueued } := by
        simp [queuePropagateStep, hvH, tNew, hrem]
      rw [hstep]
      have hv_not_enq : v ∉ st.enqueued := Finset.disjoint_left.mp hinv.hH_disj_enq hvH
      have hv_not_Q : v ∉ st.Q := fun h ↦ hv_not_enq
        (hinv.hQ_union_deq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr h))
      have hv_not_deq : v ∉ st.dequeued := fun h ↦ hv_not_enq
        (hinv.hQ_union_deq ▸ Finset.mem_union_right _ h)
      have hHQ_eq : st.H.erase v ∪ (st.Q ++ [v]).toFinset = st.H ∪ st.Q.toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
        by_cases hxv : x = v
        · subst hxv; simp [hvH]
        · simp [hxv]
      refine
        { toQueueSetsInv := queueSetsInv_enqueue hinv.toQueueSetsInv hv_not_P hvH hv_not_Q _ _
          hQ_disj_deq := Finset.disjoint_left.mpr fun x hxQ hxD ↦ by
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq, Finset.mem_union, Finset.mem_singleton] at hxQ
            rcases hxQ with hxQ' | rfl
            · exact Finset.disjoint_left.mp hinv.hQ_disj_deq hxQ' hxD
            · exact hv_not_deq hxD
          hQ_union_deq := by
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq]
            rw [Finset.union_right_comm, hinv.hQ_union_deq, Finset.union_singleton]
          hu_deq := hinv.hu_deq
          hsb_in_H := fun w hw x hx ↦ hinv.hsb_in_H w hw x (Finset.mem_of_mem_erase hx)
          hsb_le := hinv.hsb_le
          htVal_eq := fun w hw hwH ↦ by
            dsimp only
            have hwv : w ≠ v := (Finset.mem_erase.mp hwH).1
            rw [Function.update_of_ne hwv, hHQ_eq]
            have hprev := hinv.htVal_eq w hw (Finset.mem_of_mem_erase hwH)
            rwa [List.count_cons_of_ne (Ne.symm hwv)] at hprev
          htVal_keep := fun w hw hwH ↦ by
            dsimp only
            have hwv : w ≠ v := (Finset.mem_erase.mp hwH).1
            rw [Function.update_of_ne hwv]
            exact hinv.htVal_keep w hw (Finset.mem_of_mem_erase hwH)
          hsb_sum_le := hinv.hsb_sum_le
          hwork_le := by
            dsimp only
            have := hinv.hwork_le
            simp only [List.length_cons] at this
            omega
          hpre_fix := fun S hS hkeep ↦ by
            have hS_sub : S ⊆ st.H := hinv.hpre_fix S hS hkeep
            intro x hxS
            refine Finset.mem_erase.mpr ⟨?_, hS_sub hxS⟩
            intro hxv
            have hvS : v ∈ S := hxv ▸ hxS
            have hcnt_le : sampledInCount (samples v) S ≤ tNew := by
              have hS_in_HQ : S ⊆ st.H ∪ st.Q.toFinset := hS_sub.trans Finset.subset_union_left
              have hle : sampledInCount (samples v) S ≤
                  ∑ y ∈ st.H ∪ st.Q.toFinset, (st.sampledBy y).count v := by
                rw [← sum_count_eq_sampledInCount (samples v) S]
                calc ∑ y ∈ S, #(Finset.univ.filter fun i ↦ samples v i = y)
                    = ∑ y ∈ S, (st.sampledBy y).count v :=
                      Finset.sum_congr rfl fun y hyS ↦
                        (hinv.hsb_in_H v hv_not_P y (hS_sub hyS)).symm
                  _ ≤ ∑ y ∈ st.H ∪ st.Q.toFinset, (st.sampledBy y).count v :=
                      Finset.sum_le_sum_of_subset hS_in_HQ
              have ht := hinv.htVal_eq v hv_not_P hvH
              rw [List.count_cons_self] at ht
              dsimp only [tNew]
              omega
            exact hrem (keepThreshold_mono (hkeep v hvS hvP) hcnt_le) }
    · push Not at hrem
      have hstep : queuePropagateStep A l P p st v =
          { st with tVal := Function.update st.tVal v tNew, work := st.work + 1 } := by
        unfold queuePropagateStep
        simp only [hvH, ↓reduceIte, tNew, hrem, not_true_eq_false]
      rw [hstep]
      refine propInv_step_same_sets hinv (Function.update st.tVal v tNew)
        (fun w hw hwH ↦ by
          by_cases hwv : w = v
          · subst hwv
            rw [Function.update_self]
            have ht := hinv.htVal_eq w hw hwH
            rw [List.count_cons_self] at ht
            dsimp only [tNew]
            omega
          · rw [Function.update_of_ne hwv]
            have ht := hinv.htVal_eq w hw hwH
            rwa [List.count_cons_of_ne (Ne.symm hwv)] at ht)
        (fun w hw hwH ↦ by
          by_cases hwv : w = v
          · subst hwv; rw [Function.update_self]; exact hrem
          · rw [Function.update_of_ne hwv]; exact hinv.htVal_keep w hw hwH)
  · have hstep : queuePropagateStep A l P p st v = { st with work := st.work + 1 } := by
      unfold queuePropagateStep
      simp only [hvH, ↓reduceIte]
    rw [hstep]
    exact propInv_step_same_sets hinv st.tVal
      (fun w hw hwH ↦ by
        have hwv : w ≠ v := fun h ↦ hvH (h ▸ hwH)
        have ht := hinv.htVal_eq w hw hwH
        rwa [List.count_cons_of_ne (Ne.symm hwv)] at ht)
      hinv.htVal_keep

private lemma queueDequeueOnce_preserves_queueInv {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} {samples : IterSamples A l P p} {st : QueueState n}
    (hinv : QueueInv A l P p samples (activeVerts A l P) st) :
    QueueInv A l P p samples (activeVerts A l P) (queueDequeueOnce A l P p st) ∧
      (st.Q ≠ [] → #st.dequeued < #(queueDequeueOnce A l P p st).dequeued) := by
  cases hQ : st.Q with
  | nil =>
    simp [queueDequeueOnce, hQ, hinv]
  | cons u rest =>
    have hnd := hQ ▸ hinv.hQ_nodup
    rcases List.nodup_cons.mp hnd with ⟨hu_not_rest, hrest_nd⟩
    have hu_not_deq : u ∉ st.dequeued :=
      Finset.disjoint_left.mp hinv.hQ_disj_deq (by simp [hQ])
    have hu_enq : u ∈ st.enqueued :=
      hinv.hQ_union_deq ▸ Finset.mem_union_left _ (by simp [hQ])
    have hu_not_H : u ∉ st.H :=
      Finset.disjoint_right.mp hinv.hH_disj_enq hu_enq
    have hsb_mem_active : ∀ v ∈ st.sampledBy u, v ∈ activeVerts A l P := by
      intro v hv
      by_contra hnot
      have hc0 := hinv.hunseen_sb v hnot u
      have hcpos : 0 < (st.sampledBy u).count v := List.count_pos_iff.mpr hv
      omega
    set stPop : QueueState n :=
      { st with Q := rest, dequeued := insert u st.dequeued, work := st.work + 1 }
    set workBound : ℕ :=
      (∑ v ∈ activeVerts A l P, sampleCount A l P p v) +
        ∑ x ∈ insert u st.dequeued, ((st.sampledBy x).length + 1)
    have hHQ_split : st.H ∪ (u :: rest).toFinset = insert u (st.H ∪ rest.toFinset) := by
      ext x
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      tauto
    have hu_not_Hrest : u ∉ st.H ∪ rest.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hu_not_H, hu_not_rest⟩
    have hpop_inv : PropInv A l P p samples u (st.sampledBy u) workBound stPop :=
      { toQueueSetsInv :=
          ⟨hinv.hP_sub, hinv.hH_sub, hinv.henq_sub, hinv.hH_disj_enq, hrest_nd, hinv.hH_union_enq⟩
        hQ_disj_deq := Finset.disjoint_left.mpr fun x hxR hxD ↦ by
          rcases Finset.mem_insert.mp hxD with rfl | hxD'
          · exact hu_not_rest (List.mem_toFinset.mp hxR)
          · refine Finset.disjoint_left.mp hinv.hQ_disj_deq ?_ hxD'
            rw [hQ]
            exact List.mem_toFinset.mpr (List.mem_cons_of_mem u (List.mem_toFinset.mp hxR))
        hQ_union_deq := by
          dsimp only [stPop]
          rw [← hinv.hQ_union_deq, hQ]
          ext x
          simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
          tauto
        hu_deq := Finset.mem_insert_self u st.dequeued
        hsb_in_H := hinv.hsb_in_H
        hsb_le := hinv.hsb_le
        htVal_eq := fun v hv hvH ↦ by
          have ht := hinv.htVal_eq v hv hvH
          rw [hQ, hHQ_split, Finset.sum_insert hu_not_Hrest] at ht
          dsimp only [stPop]
          omega
        htVal_keep := hinv.htVal_keep
        hsb_sum_le := hinv.hsb_sum_le
        hwork_le := by
          have hwk := hinv.hwork_phase
          dsimp only [stPop, workBound]
          rw [Finset.sum_insert hu_not_deq]
          omega
        hpre_fix := hinv.hpre_fix }
    have hfold : ∀ (L : List (Fin n)) (hL : ∀ v ∈ L, v ∈ activeVerts A l P)
        (s : QueueState n),
        s.sampledBy = st.sampledBy → s.dequeued = insert u st.dequeued →
        (∀ w ∉ activeVerts A l P, s.tVal w = sampleCount A l P p w) →
        PropInv A l P p samples u L workBound s →
        let s' := L.foldl (queuePropagateStep A l P p) s
        s'.sampledBy = st.sampledBy ∧ s'.dequeued = insert u st.dequeued ∧
          (∀ w ∉ activeVerts A l P, s'.tVal w = sampleCount A l P p w) ∧
          PropInv A l P p samples u [] workBound s' := by
      intro L
      induction L with
      | nil =>
        intro _ s hsb hdeq ht0 hp
        exact ⟨hsb, hdeq, ht0, hp⟩
      | cons v vs ih =>
        intro hL s hsb hdeq ht0 hp
        have hvA : v ∈ activeVerts A l P := hL v (List.mem_cons_self ..)
        have hstep_inv := queuePropagateStep_preserves_propInv hvA hp
        have hstep_sb : (queuePropagateStep A l P p s v).sampledBy = st.sampledBy := by
          unfold queuePropagateStep
          dsimp only
          split_ifs <;> exact hsb
        have hstep_deq : (queuePropagateStep A l P p s v).dequeued = insert u st.dequeued := by
          unfold queuePropagateStep
          dsimp only
          split_ifs <;> exact hdeq
        have hstep_t0 : ∀ w ∉ activeVerts A l P,
            (queuePropagateStep A l P p s v).tVal w = sampleCount A l P p w := by
          intro w hw
          have hwv : w ≠ v := fun h ↦ hw (h ▸ hvA)
          unfold queuePropagateStep
          dsimp only
          split_ifs
          · dsimp only; rw [Function.update_of_ne hwv]; exact ht0 w hw
          · dsimp only; rw [Function.update_of_ne hwv]; exact ht0 w hw
          · exact ht0 w hw
        exact ih (fun w hw ↦ hL w (List.mem_cons_of_mem v hw)) _ hstep_sb hstep_deq hstep_t0
          hstep_inv
    obtain ⟨hsb_eq, hdeq_eq, ht0_eq, hfin⟩ :=
      hfold (st.sampledBy u) hsb_mem_active stPop rfl rfl hinv.hunseen_t hpop_inv
    have hres_eq : queueDequeueOnce A l P p st =
        (st.sampledBy u).foldl (queuePropagateStep A l P p) stPop := by
      simp [queueDequeueOnce, hQ, stPop]
    rw [hres_eq]
    refine ⟨
      { toQueueSetsInv := hfin.toQueueSetsInv
        hQ_disj_deq := hfin.hQ_disj_deq
        hQ_union_deq := hfin.hQ_union_deq
        hseen_sub := Finset.Subset.refl _
        henq_seen := hfin.henq_sub
        hunseen_t := ht0_eq
        hunseen_sb := fun v hv x ↦ by rw [hsb_eq]; exact hinv.hunseen_sb v hv x
        hsb_in_H := hfin.hsb_in_H
        hsb_le := hfin.hsb_le
        htVal_eq := fun v hv hvH ↦ by
          simpa only [List.count_nil, add_zero] using hfin.htVal_eq v hv hvH
        htVal_keep := hfin.htVal_keep
        hsb_sum_le := hfin.hsb_sum_le
        hwork_phase := by
          have hw := hfin.hwork_le
          simp only [List.length_nil, add_zero] at hw
          rwa [hdeq_eq, hsb_eq]
        hpre_fix := hfin.hpre_fix },
      fun _ ↦ by rw [hdeq_eq, Finset.card_insert_of_notMem hu_not_deq]; omega⟩

private lemma runQueuePhase2_inv {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} {samples : IterSamples A l P p} :
    ∀ (fuel : ℕ) (st : QueueState n),
      QueueInv A l P p samples (activeVerts A l P) st →
      n - #st.dequeued ≤ fuel →
      (runQueuePhase2 A l P p fuel st).Q = [] ∧
        QueueInv A l P p samples (activeVerts A l P) (runQueuePhase2 A l P p fuel st)
  | 0, st, hinv, hfuel => by
    have hcard_enq : #st.enqueued ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hcard_split : #st.Q.toFinset + #st.dequeued = #st.enqueued := by
      rw [← Finset.card_union_of_disjoint hinv.hQ_disj_deq, hinv.hQ_union_deq]
    have hQ0 : #st.Q.toFinset = 0 := by omega
    have hQnil : st.Q = [] := by
      cases hq : st.Q with
      | nil => rfl
      | cons x xs =>
        have hmem : x ∈ st.Q.toFinset := by simp [hq]
        have hpos : 0 < #st.Q.toFinset := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
    exact ⟨hQnil, hinv⟩
  | fuel + 1, st, hinv, hfuel => by
    rw [runQueuePhase2]
    by_cases hE : st.Q.isEmpty
    · simp only [hE, ↓reduceIte]
      exact ⟨List.isEmpty_iff.mp hE, hinv⟩
    · simp only [hE, Bool.false_eq_true, ↓reduceIte]
      have hne : st.Q ≠ [] := fun h ↦ hE (by simp [h])
      obtain ⟨hinv', hlt⟩ := queueDequeueOnce_preserves_queueInv hinv
      have hlt' := hlt hne
      exact runQueuePhase2_inv fuel (queueDequeueOnce A l P p st) hinv' (by omega)

private lemma runQueueIter_inv {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} (hl : 0 < l) (samples : IterSamples A l P p) :
    (runQueueIter A l P p samples).Q = [] ∧
      QueueInv A l P p samples (activeVerts A l P) (runQueueIter A l P p samples) := by
  exact runQueuePhase2_inv n (runQueuePhase1 A l P p samples) (runQueuePhase1_inv hl samples)
    (Nat.sub_le n _)

/-- **Lemma `lem:t(v)value` (`main.tex:255-261`)**: at Line 26 (upon draining `Q`), for every
surviving unpinned vertex `v ∈ H \ P`, the counter `t(v)` equals the exact number of `v`'s sampled
neighbors lying in `H`. -/
theorem runQueueIter_tVal_eq {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} (hl : 0 < l) (samples : IterSamples A l P p)
    {v : Fin n} (hvH : v ∈ (runQueueIter A l P p samples).H) (hvP : v ∉ P) :
    (runQueueIter A l P p samples).tVal v =
      sampledInCount (samples v) (runQueueIter A l P p samples).H := by
  obtain ⟨hQnil, hinv⟩ := runQueueIter_inv hl samples
  have hvA : v ∈ activeVerts A l P := by
    have hvI := hinv.hH_sub hvH
    rw [initHigh_eq_union_activeVerts, Finset.mem_union] at hvI
    exact hvI.resolve_left hvP
  have ht := hinv.htVal_eq v hvA hvH
  rw [hQnil, List.toFinset_nil, Finset.union_empty] at ht
  rw [ht, ← sum_count_eq_sampledInCount (samples v) (runQueueIter A l P p samples).H]
  exact Finset.sum_congr rfl fun u huH ↦ hinv.hsb_in_H v hvA u huH

/-- **Exact equivalence of queue peeling and greatest-fixed-point sampled peeling**: the final
surviving set `H` at Line 26 of Algorithm 1 equals `sampledPeelFinal`. -/
theorem runQueueIter_H_eq_sampledPeelFinal {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} (hl : 0 < l) (samples : IterSamples A l P p) :
    (runQueueIter A l P p samples).H = sampledPeelFinal A l P p samples := by
  obtain ⟨hQnil, hinv⟩ := runQueueIter_inv hl samples
  refine Finset.Subset.antisymm ?_ ?_
  · refine subset_sampledPeelFinal hinv.hH_sub fun v hvH hvP ↦ ?_
    have hvA : v ∈ activeVerts A l P := by
      have hvI := hinv.hH_sub hvH
      rw [initHigh_eq_union_activeVerts, Finset.mem_union] at hvI
      exact hvI.resolve_left hvP
    rw [← runQueueIter_tVal_eq hl samples hvH hvP]
    exact hinv.htVal_keep v hvA hvH
  · refine hinv.hpre_fix (sampledPeelFinal A l P p samples)
      (sampledPeelFinal_subset_initHigh A l P p samples) ?_
    exact (sampledPeelStep_eq_self_iff (sampledPeelFinal_subset_initHigh A l P p samples)).mp
      (sampledPeelStep_sampledPeelFinal A l P p samples)

/-- **Sample-proportional work bound (`main.tex:367`)**: the total work performed by Lines 6–25
of Algorithm 1 in one iteration is at most `2 * iterSampleTotal + |activeVerts|`. -/
theorem runQueueIter_work_le {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} (hl : 0 < l) (samples : IterSamples A l P p) :
    (runQueueIter A l P p samples).work ≤
      2 * iterSampleTotal A l P p + #(activeVerts A l P) := by
  obtain ⟨_, hinv⟩ := runQueueIter_inv hl samples
  set st := runQueueIter A l P p samples
  have hdeq_sub : st.dequeued ⊆ activeVerts A l P :=
    (Finset.subset_union_right.trans hinv.hQ_union_deq.subset).trans hinv.henq_sub
  have hsum_deq : ∑ u ∈ st.dequeued, ((st.sampledBy u).length + 1) ≤
      (∑ u : Fin n, (st.sampledBy u).length) + #(activeVerts A l P) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    exact Nat.add_le_add (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      (Finset.card_le_card hdeq_sub)
  have hwk := hinv.hwork_phase
  have hsb := hinv.hsb_sum_le
  rw [iterSampleTotal_eq]
  omega

end QueueStateMachine

end Papers.arxiv_2211_04627
