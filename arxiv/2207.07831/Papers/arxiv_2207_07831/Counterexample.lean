module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Singhal, Suman Banerjee, "Utility
   Driven Job Selection Problem on Road Networks", arXiv:2207.07831,
   https://arxiv.org/abs/2207.07831. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07831.BestFirst
public import Papers.arxiv_2207_07831.Defs
public import Papers.arxiv_2207_07831.NearestNeighbor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quadratic Counterexample Refuting Theorem 2's Literal `O(k log k)` Claim

This module constructs an explicit, non-degenerate family of road-network instances
`nnCounterexample k` on the unit-weight complete graph `K_{k+1}` with `k` jobs at pairwise
distinct POIs, strictly positive utilities and priorities, unit durations, and travel budget
`k + 1`. On this family, both variants of Algorithm 2 (`nnSelect` and `nnSelectSort`) accept
all `k` jobs sequentially and perform at least `k * (k + 1)` elementary operations, refuting the
literal `O(k log k)` running-time claim in Theorem 2 (`main.tex:314-316`, `\label{Th:2}`) of
`arXiv:2207.07831`.

## Main definitions

- `Papers.arxiv_2207_07831.FinProblemInstance`: Packaged finite road-network instance for
  asymptotic quantification across graph sizes.
- `Papers.arxiv_2207_07831.completeUnitRoadNetwork`: Unit-weight complete road network `K_{n+1}`.
- `Papers.arxiv_2207_07831.nnCounterexample`: The `k`-job counterexample instance on `K_{k+1}`.

## Main results

- `Papers.arxiv_2207_07831.nnSelect_counterexample_time_ge`,
  `Papers.arxiv_2207_07831.nnSelectSort_counterexample_time_ge`: Quadratic lower bound
  `k * (k + 1)` on the running time of Algorithm 2.
- `Papers.arxiv_2207_07831.theorem2_nn_time_not_isBigO_klogk`,
  `Papers.arxiv_2207_07831.theorem2_nnSort_time_not_isBigO_klogk`: Formal disproofs of the
  literal `O(k log k)` running-time claim in Theorem 2 (`main.tex:314-316`).
-/

public section

namespace Papers.arxiv_2207_07831

open Cslib Cslib.Algorithms.Lean

/-- A finite road-network problem instance packaged over `Fin (numVertices + 1)` POIs and `ℕ` job
identifiers, so asymptotic bounds can quantify uniformly across graph sizes. -/
structure FinProblemInstance where
  /-- One less than the number of POIs (ensuring a nonempty road network). -/
  numVertices : ℕ
  /-- Underlying problem instance on `Fin (numVertices + 1)`. -/
  inst : ProblemInstance (Fin (numVertices + 1)) ℕ

/-- Number of jobs `k` in a `FinProblemInstance`. -/
def FinProblemInstance.numJobs (I : FinProblemInstance) : ℕ :=
  I.inst.jobs.length

/-- Unit-weight complete road network `K_{n+1}` on `Fin (n + 1)` POIs. -/
def completeUnitRoadNetwork (n : ℕ) : RoadNetwork (Fin (n + 1)) where
  graph := (⊤ : SimpleGraph (Fin (n + 1)))
  weight _ := 1
  weight_pos _ _ _ := zero_lt_one
  connected := SimpleGraph.connected_top

/-- In `completeUnitRoadNetwork n`, the travel cost between any two distinct POIs equals `1`. -/
theorem travelCost_completeUnitRoadNetwork_of_ne (n : ℕ) {u v : Fin (n + 1)} (hne : u ≠ v) :
    travelCost (completeUnitRoadNetwork n) u v = 1 := by
  have hadj : (completeUnitRoadNetwork n).graph.Adj u v := hne
  exact travelCost_of_adj (completeUnitRoadNetwork n) hadj

/-- The `i`-th job in the `k`-job counterexample family on `K_{k+1}`:
originates at POI `i + 1`, has strictly positive decreasing utility `2 * k + 2 - i`, start time
`3 * i + 1`, and unit duration `1`. -/
def nnCounterexampleJob (k : ℕ) (i : Fin k) : Job (Fin (k + 1)) ℕ where
  id := i.val
  poi := i.succ
  utility := (2 * k + 2 - i.val : ℕ)
  utility_nonneg := Nat.cast_nonneg _
  startTime := 3 * (i.val : ℝ) + 1
  duration := 1
  duration_pos := zero_lt_one

/-- Explicit counterexample instance of size `k` on `K_{k+1}` with unit travel costs and travel
times, budget `k + 1`, working interval `[0, 3 * k + 2]`, and `k` pairwise-distinct-POI jobs all
accepted sequentially by Algorithm 2. -/
noncomputable def nnCounterexample (k : ℕ) : FinProblemInstance where
  numVertices := k
  inst :=
    { network := completeUnitRoadNetwork k
      travelTime := travelCost (completeUnitRoadNetwork k)
      travelTime_nonneg := fun u v => travelCost_nonneg (completeUnitRoadNetwork k) u v
      jobs := (List.finRange k).map (nnCounterexampleJob k)
      jobs_id_nodup := by
        have hmap : ((List.finRange k).map (nnCounterexampleJob k)).map Job.id = List.range k := by
          refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
          simp [nnCounterexampleJob]
        rw [hmap]
        exact List.nodup_range
      worker :=
        { startPoi := 0
          startTime := 0
          endTime := 3 * (k : ℝ) + 2
          startTime_le_endTime := by positivity
          budget := (k : ℝ) + 1
          budget_nonneg := by positivity } }

/-- The `k`-th counterexample instance has exactly `k` jobs. -/
@[simp]
theorem nnCounterexample_numJobs (k : ℕ) : (nnCounterexample k).numJobs = k := by
  simp [FinProblemInstance.numJobs, nnCounterexample]

private lemma nnCounterexample_priority_lt (k : ℕ) {m : ℕ} (hm : m < k)
    {i : Fin k} (hi : m < i.val) :
    jobPriority (completeUnitRoadNetwork k) (travelCost (completeUnitRoadNetwork k))
        ⟨m, by omega⟩ (nnCounterexampleJob k i) <
      jobPriority (completeUnitRoadNetwork k) (travelCost (completeUnitRoadNetwork k))
        ⟨m, by omega⟩ (nnCounterexampleJob k ⟨m, hm⟩) := by
  have hne_m : (⟨m, by omega⟩ : Fin (k + 1)) ≠ (⟨m, hm⟩ : Fin k).succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hne_i : (⟨m, by omega⟩ : Fin (k + 1)) ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_succ] at this
    omega
  rw [jobPriority_eq_div_duration, jobPriority_eq_div_duration]
  simp only [nnCounterexampleJob]
  rw [travelCost_completeUnitRoadNetwork_of_ne k hne_m,
    travelCost_completeUnitRoadNetwork_of_ne k hne_i]
  have hi_lt : i.val < k := i.isLt
  have hsub_lt : ((2 * k + 2 - i.val : ℕ) : ℝ) < ((2 * k + 2 - m : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * k + 2 - i.val < 2 * k + 2 - m by omega)
  linarith

private lemma nnCounterexample_loop_ge (k : ℕ) :
    ∀ d (m : ℕ) (hm : m + d = k)
      (rem : List (Job (Fin (k + 1)) ℕ)) (chosenRev : List (Job (Fin (k + 1)) ℕ))
      (curTime earned : ℝ),
      List.Perm rem (((List.finRange k).drop m).map (nnCounterexampleJob k)) →
      curTime ≤ 3 * (m : ℝ) →
      d * (d + 1) ≤
        (nnLoop (completeUnitRoadNetwork k) (travelCost (completeUnitRoadNetwork k)) k
          (3 * (k : ℝ) + 2) ⟨m, by omega⟩ curTime ((d : ℝ) + 1) earned chosenRev
          rem).time.time := by
  intro d
  induction d with
  | zero =>
    intro m hm rem chosenRev curTime earned hperm hcur
    simp
  | succ d ih =>
    intro m hm rem chosenRev curTime earned hperm hcur
    have hm_lt : m < k := by omega
    have hdrop : ((List.finRange k).drop m) = ⟨m, hm_lt⟩ :: (List.finRange k).drop (m + 1) := by
      have hlen : m < (List.finRange k).length := by simpa using hm_lt
      rw [List.drop_eq_getElem_cons hlen]
      simp
    have hperm' : List.Perm rem
        (nnCounterexampleJob k ⟨m, hm_lt⟩ ::
          ((List.finRange k).drop (m + 1)).map (nnCounterexampleJob k)) := by
      simpa [hdrop] using hperm
    cases rem with
    | nil =>
      have hlen := hperm'.length_eq
      simp at hlen
    | cons a rest =>
      classical
      have hlen_eq : (a :: rest).length = d + 1 := by
        have h := hperm.length_eq
        simp only [List.length_map, List.length_drop, List.length_finRange] at h
        omega
      have hjm_mem : nnCounterexampleJob k ⟨m, hm_lt⟩ ∈ a :: rest :=
        hperm'.symm.subset List.mem_cons_self
      have hguard : 0 < ((d + 1 : ℕ) : ℝ) + 1 ∧
          ∃ j ∈ a :: rest, curTime ≤ j.startTime := by
        refine ⟨by positivity, nnCounterexampleJob k ⟨m, hm_lt⟩, hjm_mem, ?_⟩
        simp only [nnCounterexampleJob]
        linarith
      have huniq : (extractMaxCons
          (jobPriority (completeUnitRoadNetwork k) (travelCost (completeUnitRoadNetwork k))
            ⟨m, by omega⟩) a rest).1 = nnCounterexampleJob k ⟨m, hm_lt⟩ := by
        refine extractMaxCons_eq_unique_max _ a rest hjm_mem fun y hy hne => ?_
        have hy' := hperm'.subset hy
        rcases List.mem_cons.mp hy' with rfl | hyt
        · exact absurd rfl hne
        · rw [List.mem_map] at hyt
          obtain ⟨i, hi_drop, rfl⟩ := hyt
          have hi_gt : m < i.val := by
            obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hi_drop
            rw [← hget, List.getElem_drop, List.getElem_finRange]
            simp only [Fin.val_cast]
            omega
          exact nnCounterexample_priority_lt k hm_lt hi_gt
      have hne_poi : (⟨m, by omega⟩ : Fin (k + 1)) ≠ (nnCounterexampleJob k ⟨m, hm_lt⟩).poi := by
        intro h
        have := congrArg Fin.val h
        simp [nnCounterexampleJob] at this
      have hfeas : curTime +
            travelCost (completeUnitRoadNetwork k) ⟨m, by omega⟩
              (nnCounterexampleJob k ⟨m, hm_lt⟩).poi ≤
            (nnCounterexampleJob k ⟨m, hm_lt⟩).startTime ∧
          (nnCounterexampleJob k ⟨m, hm_lt⟩).finishTime ≤ 3 * (k : ℝ) + 2 ∧
          travelCost (completeUnitRoadNetwork k) ⟨m, by omega⟩
              (nnCounterexampleJob k ⟨m, hm_lt⟩).poi ≤
            ((d + 1 : ℕ) : ℝ) + 1 := by
        rw [travelCost_completeUnitRoadNetwork_of_ne k hne_poi]
        simp only [Job.finishTime_eq_add, nnCounterexampleJob]
        have hd_nn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
        have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_lt.le
        exact ⟨by linarith, by linarith, by linarith⟩
      have hperm_tail : List.Perm
          (extractMaxCons (jobPriority (completeUnitRoadNetwork k)
            (travelCost (completeUnitRoadNetwork k)) ⟨m, by omega⟩) a rest).2
          (((List.finRange k).drop (m + 1)).map (nnCounterexampleJob k)) := by
        have hp1 := extractMaxCons_perm (jobPriority (completeUnitRoadNetwork k)
          (travelCost (completeUnitRoadNetwork k)) ⟨m, by omega⟩) a rest
        rw [huniq] at hp1
        exact (hp1.trans hperm').cons_inv
      have hstep_eq := nnLoop_cons_accept_time
        (completeUnitRoadNetwork k) (travelCost (completeUnitRoadNetwork k)) k
        (3 * (k : ℝ) + 2) ⟨m, by omega⟩ curTime (((d + 1 : ℕ) : ℝ) + 1) earned chosenRev a rest
        hguard (by dsimp only; rw [huniq]; exact hfeas)
      dsimp only at hstep_eq
      rw [hstep_eq, huniq]
      have hbud_eq : ((d + 1 : ℕ) : ℝ) + 1 -
          travelCost (completeUnitRoadNetwork k) ⟨m, by omega⟩
            (nnCounterexampleJob k ⟨m, hm_lt⟩).poi = (d : ℝ) + 1 := by
        rw [travelCost_completeUnitRoadNetwork_of_ne k hne_poi]
        push_cast
        ring
      have hpoi_eq : (nnCounterexampleJob k ⟨m, hm_lt⟩).poi = ⟨m + 1, by omega⟩ := rfl
      rw [hbud_eq, hpoi_eq]
      have hrec := ih (m + 1) (by omega)
        (extractMaxCons (jobPriority (completeUnitRoadNetwork k)
          (travelCost (completeUnitRoadNetwork k)) ⟨m, by omega⟩) a rest).2
        (nnCounterexampleJob k ⟨m, hm_lt⟩ :: chosenRev)
        (nnCounterexampleJob k ⟨m, hm_lt⟩).finishTime
        (earned + (nnCounterexampleJob k ⟨m, hm_lt⟩).utility)
        hperm_tail
        (by
          simp only [Job.finishTime_eq_add, nnCounterexampleJob]
          push_cast
          linarith)
      have hstep_sq : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
      rw [hlen_eq, hstep_sq]
      omega

private lemma nnCounterexample_loopSort_ge (k : ℕ) :
    ∀ d (m : ℕ) (hm : m + d = k)
      (rem : List (Job (Fin (k + 1)) ℕ)) (chosenRev : List (Job (Fin (k + 1)) ℕ))
      (curTime earned : ℝ),
      List.Perm rem (((List.finRange k).drop m).map (nnCounterexampleJob k)) →
      curTime ≤ 3 * (m : ℝ) →
      d * (d + 1) ≤
        (nnLoopSort (completeUnitRoadNetwork k) (travelCost (completeUnitRoadNetwork k)) k
          (3 * (k : ℝ) + 2) ⟨m, by omega⟩ curTime ((d : ℝ) + 1) earned chosenRev
          rem).time.time := by
  intro d
  induction d with
  | zero =>
    intro m hm rem chosenRev curTime earned hperm hcur
    simp
  | succ d ih =>
    intro m hm rem chosenRev curTime earned hperm hcur
    have hm_lt : m < k := by omega
    have hdrop : ((List.finRange k).drop m) = ⟨m, hm_lt⟩ :: (List.finRange k).drop (m + 1) := by
      have hlen : m < (List.finRange k).length := by simpa using hm_lt
      rw [List.drop_eq_getElem_cons hlen]
      simp
    have hperm' : List.Perm rem
        (nnCounterexampleJob k ⟨m, hm_lt⟩ ::
          ((List.finRange k).drop (m + 1)).map (nnCounterexampleJob k)) := by
      simpa [hdrop] using hperm
    cases rem with
    | nil =>
      have hlen := hperm'.length_eq
      simp at hlen
    | cons a rest =>
      classical
      have hlen_eq : (a :: rest).length = d + 1 := by
        have h := hperm.length_eq
        simp only [List.length_map, List.length_drop, List.length_finRange] at h
        omega
      have hjm_mem : nnCounterexampleJob k ⟨m, hm_lt⟩ ∈ a :: rest :=
        hperm'.symm.subset List.mem_cons_self
      have hguard : 0 < ((d + 1 : ℕ) : ℝ) + 1 ∧
          ∃ j ∈ a :: rest, curTime ≤ j.startTime := by
        refine ⟨by positivity, nnCounterexampleJob k ⟨m, hm_lt⟩, hjm_mem, ?_⟩
        simp only [nnCounterexampleJob]
        linarith
      have huniq : (extractMaxSort
          (jobPriority (completeUnitRoadNetwork k) (travelCost (completeUnitRoadNetwork k))
            ⟨m, by omega⟩) a rest).ret.1 = nnCounterexampleJob k ⟨m, hm_lt⟩ := by
        refine extractMaxSort_eq_unique_max _ a rest hjm_mem fun y hy hne => ?_
        have hy' := hperm'.subset hy
        rcases List.mem_cons.mp hy' with rfl | hyt
        · exact absurd rfl hne
        · rw [List.mem_map] at hyt
          obtain ⟨i, hi_drop, rfl⟩ := hyt
          have hi_gt : m < i.val := by
            obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hi_drop
            rw [← hget, List.getElem_drop, List.getElem_finRange]
            simp only [Fin.val_cast]
            omega
          exact nnCounterexample_priority_lt k hm_lt hi_gt
      have hne_poi : (⟨m, by omega⟩ : Fin (k + 1)) ≠ (nnCounterexampleJob k ⟨m, hm_lt⟩).poi := by
        intro h
        have := congrArg Fin.val h
        simp [nnCounterexampleJob] at this
      have hfeas : curTime +
            travelCost (completeUnitRoadNetwork k) ⟨m, by omega⟩
              (nnCounterexampleJob k ⟨m, hm_lt⟩).poi ≤
            (nnCounterexampleJob k ⟨m, hm_lt⟩).startTime ∧
          (nnCounterexampleJob k ⟨m, hm_lt⟩).finishTime ≤ 3 * (k : ℝ) + 2 ∧
          travelCost (completeUnitRoadNetwork k) ⟨m, by omega⟩
              (nnCounterexampleJob k ⟨m, hm_lt⟩).poi ≤
            ((d + 1 : ℕ) : ℝ) + 1 := by
        rw [travelCost_completeUnitRoadNetwork_of_ne k hne_poi]
        simp only [Job.finishTime_eq_add, nnCounterexampleJob]
        have hd_nn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
        have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_lt.le
        exact ⟨by linarith, by linarith, by linarith⟩
      have hperm_tail : List.Perm
          (extractMaxSort (jobPriority (completeUnitRoadNetwork k)
            (travelCost (completeUnitRoadNetwork k)) ⟨m, by omega⟩) a rest).ret.2
          (((List.finRange k).drop (m + 1)).map (nnCounterexampleJob k)) := by
        have hp1 := extractMaxSort_perm (jobPriority (completeUnitRoadNetwork k)
          (travelCost (completeUnitRoadNetwork k)) ⟨m, by omega⟩) a rest
        rw [huniq] at hp1
        exact (hp1.trans hperm').cons_inv
      have hstep_ge := nnLoopSort_cons_accept_time_ge
        (completeUnitRoadNetwork k) (travelCost (completeUnitRoadNetwork k)) k
        (3 * (k : ℝ) + 2) ⟨m, by omega⟩ curTime (((d + 1 : ℕ) : ℝ) + 1) earned chosenRev a rest
        hguard (by dsimp only; rw [huniq]; exact hfeas)
      dsimp only at hstep_ge
      rw [huniq] at hstep_ge
      have hbud_eq : ((d + 1 : ℕ) : ℝ) + 1 -
          travelCost (completeUnitRoadNetwork k) ⟨m, by omega⟩
            (nnCounterexampleJob k ⟨m, hm_lt⟩).poi = (d : ℝ) + 1 := by
        rw [travelCost_completeUnitRoadNetwork_of_ne k hne_poi]
        push_cast
        ring
      have hpoi_eq : (nnCounterexampleJob k ⟨m, hm_lt⟩).poi = ⟨m + 1, by omega⟩ := rfl
      rw [hbud_eq, hpoi_eq] at hstep_ge
      have hrec := ih (m + 1) (by omega)
        (extractMaxSort (jobPriority (completeUnitRoadNetwork k)
          (travelCost (completeUnitRoadNetwork k)) ⟨m, by omega⟩) a rest).ret.2
        (nnCounterexampleJob k ⟨m, hm_lt⟩ :: chosenRev)
        (nnCounterexampleJob k ⟨m, hm_lt⟩).finishTime
        (earned + (nnCounterexampleJob k ⟨m, hm_lt⟩).utility)
        hperm_tail
        (by
          simp only [Job.finishTime_eq_add, nnCounterexampleJob]
          push_cast
          linarith)
      have hstep_sq : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
      rw [hlen_eq] at hstep_ge
      rw [hstep_sq]
      omega

private lemma nnCounterexample_filter_eq (k : ℕ) :
    (bfsFilterStart 0 ((List.finRange k).map (nnCounterexampleJob k))).ret =
      (List.finRange k).map (nnCounterexampleJob k) := by
  refine bfsFilterStart_eq_self 0 _ ?_
  intro j hj
  rw [List.mem_map] at hj
  obtain ⟨i, _, rfl⟩ := hj
  simp only [nnCounterexampleJob]
  positivity

/-- Quadratic lower bound for `nnSelect` on `nnCounterexample k`: at least `k * (k + 1)`
elementary operations. -/
theorem nnSelect_counterexample_time_ge (k : ℕ) :
    k * (k + 1) ≤ (nnSelect (nnCounterexample k).inst).time.time := by
  have hle := nnLoop_time_le_nnSelect (nnCounterexample k).inst
  have hfilt := nnCounterexample_filter_eq k
  have hloop := nnCounterexample_loop_ge k k 0 (by omega)
    ((List.finRange k).map (nnCounterexampleJob k)) [] 0 0
    (by simp) (by norm_num)
  simp only [nnCounterexample, List.length_map, List.length_finRange] at hle ⊢
  rw [hfilt] at hle
  exact hloop.trans hle

/-- Quadratic lower bound for `nnSelectSort` on `nnCounterexample k`: at least `k * (k + 1)`
elementary operations. -/
theorem nnSelectSort_counterexample_time_ge (k : ℕ) :
    k * (k + 1) ≤ (nnSelectSort (nnCounterexample k).inst).time.time := by
  have hle := nnLoopSort_time_le_nnSelectSort (nnCounterexample k).inst
  have hfilt := nnCounterexample_filter_eq k
  have hloop := nnCounterexample_loopSort_ge k k 0 (by omega)
    ((List.finRange k).map (nnCounterexampleJob k)) [] 0 0
    (by simp) (by norm_num)
  simp only [nnCounterexample, List.length_map, List.length_finRange] at hle ⊢
  rw [hfilt] at hle
  exact hloop.trans hle

private lemma not_costIsBigO_klogk_of_quad_family (cost : FinProblemInstance → ℕ)
    (hquad : ∀ k : ℕ, k * (k + 1) ≤ cost (nnCounterexample k)) :
    ¬ CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ))
        FinProblemInstance.numJobs cost := by
  rintro ⟨f, _, _, hO, hbound⟩
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  let m : ℕ := max N (Nat.ceil (2 * max C 0) + 2)
  let k : ℕ := m * m
  have hm_ge2 : 2 ≤ m := by omega
  have hk_ge4 : 4 ≤ k := by dsimp only [k]; nlinarith
  have hm_geN : N ≤ k := by
    have h1 : N ≤ m := le_max_left _ _
    have h2 : m ≤ m * m := Nat.le_mul_self m
    exact h1.trans h2
  have hm_gt_C : 2 * max C 0 < (m : ℝ) := by
    have h1 : Nat.ceil (2 * max C 0) + 2 ≤ m := le_max_right _ _
    have h2 : 2 * max C 0 ≤ (Nat.ceil (2 * max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 * max C 0) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
  have hlog_k : Real.log (k : ℝ) ≤ 2 * (m : ℝ) := by
    have hk_eq : (k : ℝ) = (m : ℝ) ^ 2 := by
      simp only [k]
      push_cast
      ring
    rw [hk_eq, Real.log_pow]
    push_cast
    linarith
  have hlog_k_nn : 0 ≤ Real.log (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    exact Real.log_nonneg hk1
  have hcost_le : (cost (nnCounterexample k) : ℝ) ≤ f k := by
    simpa only [nnCounterexample_numJobs] using hbound (nnCounterexample k)
  have hf_le : f k ≤ C * ((k : ℝ) * Real.log (k : ℝ)) := by
    have h1 := hN k hm_geN
    have hnorm_g : ‖(k : ℝ) * Real.log (k : ℝ)‖ = (k : ℝ) * Real.log (k : ℝ) :=
      Real.norm_of_nonneg (by positivity)
    rw [hnorm_g] at h1
    exact (le_abs_self (f k)).trans h1
  have hquad_r : ((k * (k + 1) : ℕ) : ℝ) ≤ (cost (nnCounterexample k) : ℝ) :=
    Nat.cast_le.mpr (hquad k)
  have hC_bound : C * ((k : ℝ) * Real.log (k : ℝ)) ≤ (k : ℝ) * (k : ℝ) := by
    have h1 : C * ((k : ℝ) * Real.log (k : ℝ)) ≤ max C 0 * ((k : ℝ) * Real.log (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    have h2 : max C 0 * ((k : ℝ) * Real.log (k : ℝ)) ≤ max C 0 * ((k : ℝ) * (2 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_k (by positivity)) (le_max_right C 0)
    have h3 : max C 0 * ((k : ℝ) * (2 * (m : ℝ))) = (2 * max C 0) * ((m : ℝ) * (k : ℝ)) := by ring
    have h4 : (2 * max C 0) * ((m : ℝ) * (k : ℝ)) ≤ (m : ℝ) * ((m : ℝ) * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hm_gt_C.le (by positivity)
    have h5 : (m : ℝ) * ((m : ℝ) * (k : ℝ)) = (k : ℝ) * (k : ℝ) := by
      simp only [k]
      push_cast
      ring
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hstrict : (k : ℝ) * (k : ℝ) < ((k * (k + 1) : ℕ) : ℝ) := by
    push_cast
    linarith
  linarith

/-- Disproof of the literal `O(k log k)` running-time claim in Theorem 2 (`Th:2`,
`main.tex:314-316`) for Algorithm 2 (`nnSelect`, even with optimal linear-scan selection). -/
theorem theorem2_nn_time_not_isBigO_klogk :
    ¬ CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ))
        FinProblemInstance.numJobs (fun I => (nnSelect I.inst).time.time) :=
  not_costIsBigO_klogk_of_quad_family _ nnSelect_counterexample_time_ge

/-- Disproof of the literal `O(k log k)` running-time claim in Theorem 2 (`Th:2`,
`main.tex:314-316`) for sort-based Algorithm 2 (`nnSelectSort`, matching `main.tex:312`). -/
theorem theorem2_nnSort_time_not_isBigO_klogk :
    ¬ CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ))
        FinProblemInstance.numJobs (fun I => (nnSelectSort I.inst).time.time) :=
  not_costIsBigO_klogk_of_quad_family _ nnSelectSort_counterexample_time_ge

end Papers.arxiv_2207_07831
