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

public import Papers.arxiv_2207_07831.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Best First Search Approach (Algorithm 1 and Theorem 1)

This module formalizes the Best First Search approach (Algorithm 1, `main.tex:186-243`,
`\label{Algo:1}`) and its running-time and space-complexity analysis (Theorem 1,
`main.tex:245-247`, `\label{Ref:Th:1}`) from Mayank Singhal and Suman Banerjee,
*Utility Driven Job Selection Problem on Road Networks* (`arXiv:2207.07831`).

## Main definitions

- `Papers.arxiv_2207_07831.bfsSelect`: Instrumented executable formalization of Algorithm 1
  returning selected jobs and total earned utility inside `TimeM ResourceCost`.
- `Papers.arxiv_2207_07831.maxSameStartCount`: Maximum number `J_t^max` of jobs sharing a
  common starting time (`main.tex:244`).

## Main results

- `Papers.arxiv_2207_07831.bfsSelect_workerFeasible`,
  `Papers.arxiv_2207_07831.bfsSelect_feasible`,
  `Papers.arxiv_2207_07831.bfsSelect_utility_eq`: Feasibility and earned-utility correctness
  of Algorithm 1.
- `Papers.arxiv_2207_07831.selected_jobs_le_min_budget_timespan`: Sharp budget and time-span
  bound `min(B / c_min, Δ / d_min)` on consecutive transitions (`main.tex:244`).
- `Papers.arxiv_2207_07831.theorem1_bfs_time_isBigO_klogk`,
  `Papers.arxiv_2207_07831.theorem1_bfs_time_isBigO`,
  `Papers.arxiv_2207_07831.theorem1_bfs_space_isBigO`: Theorem 1 (label `Ref:Th:1`) proving
  that Algorithm 1 runs in `O(k log k)` (hence `O(k log k + r * k + r * J_t)`) time and `O(k)`
  auxiliary space.
-/

public section

namespace Papers.arxiv_2207_07831

open Cslib Cslib.Algorithms.Lean

universe u v

/-! ### Algorithm 1 Components (`Algo:1`, `main.tex:186-243`) -/

/-- Line 4 of Algorithm 1 (`main.tex:193`): filter out jobs with starting time strictly before
the worker's starting time `w^s`. -/
noncomputable def bfsFilterStart {V : Type u} {ι : Type v}
    (wStart : ℝ) (jobs : List (Job V ι)) : TimeM ResourceCost (List (Job V ι)) := by
  classical
  exact do
    charge (jobs.length + 1) jobs.length
    return jobs.filter (fun j => decide (wStart ≤ j.startTime))

/-- Every job surviving `bfsFilterStart` belongs to the original list. -/
theorem bfsFilterStart_sublist {V : Type u} {ι : Type v} (wStart : ℝ) (jobs : List (Job V ι)) :
    (bfsFilterStart wStart jobs).ret.Sublist jobs := by
  classical
  simp [bfsFilterStart, List.filter_sublist]

/-- Length of the filtered job list never exceeds `jobs.length`. -/
theorem bfsFilterStart_length_le {V : Type u} {ι : Type v} (wStart : ℝ) (jobs : List (Job V ι)) :
    (bfsFilterStart wStart jobs).ret.length ≤ jobs.length :=
  (bfsFilterStart_sublist wStart jobs).length_le

/-- If every job starts at or after `wStart`, `bfsFilterStart` returns `jobs` unchanged. -/
theorem bfsFilterStart_eq_self {V : Type u} {ι : Type v} (wStart : ℝ) (jobs : List (Job V ι))
    (h : ∀ j ∈ jobs, wStart ≤ j.startTime) :
    (bfsFilterStart wStart jobs).ret = jobs := by
  classical
  simp only [bfsFilterStart, TimeM.ret_bind, TimeM.ret_pure, List.filter_eq_self,
    decide_eq_true_eq]
  exact h

/-- Time cost of `bfsFilterStart`. -/
@[simp]
theorem bfsFilterStart_time {V : Type u} {ι : Type v} (wStart : ℝ) (jobs : List (Job V ι)) :
    (bfsFilterStart wStart jobs).time.time = jobs.length + 1 := by
  classical
  simp [bfsFilterStart]

/-- Space cost of `bfsFilterStart`. -/
@[simp]
theorem bfsFilterStart_space {V : Type u} {ι : Type v} (wStart : ℝ) (jobs : List (Job V ι)) :
    (bfsFilterStart wStart jobs).time.space = jobs.length := by
  classical
  simp [bfsFilterStart]

/-- Lines 6–15 of Algorithm 1 (`main.tex:195-211`): scan the sorted job list once to select the
first job feasible from the worker's initial POI, working interval `[w.startTime, w.endTime]`,
and budget. -/
noncomputable def bfsFirstJob {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (w : Worker V) (k : ℕ) :
    List (Job V ι) → TimeM ResourceCost (Option (Job V ι × List (Job V ι)))
  | [] => do
      charge 1 (k + 4)
      return none
  | j :: rest => by
      classical
      exact do
        charge 1 (k + 4)
        if w.startTime + T w.startPoi j.poi ≤ j.startTime ∧
            j.finishTime ≤ w.endTime ∧
            travelCost G w.startPoi j.poi ≤ w.budget then
          return some (j, rest)
        else
          bfsFirstJob G T w k rest

/-- Time cost of `bfsFirstJob` is at most `xs.length + 1`. -/
theorem bfsFirstJob_time_le {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (w : Worker V) (k : ℕ) (xs : List (Job V ι)) :
    (bfsFirstJob G T w k xs).time.time ≤ xs.length + 1 := by
  induction xs with
  | nil =>
    simp [bfsFirstJob]
  | cons j rest ih =>
    classical
    unfold bfsFirstJob
    split_ifs <;>
      simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time, TimeM.time_pure,
        ResourceCost.zero_time, List.length_cons] <;>
      omega

/-- Auxiliary space of `bfsFirstJob` is at most `k + 4`. -/
theorem bfsFirstJob_space_le {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (w : Worker V) (k : ℕ) (xs : List (Job V ι)) :
    (bfsFirstJob G T w k xs).time.space ≤ k + 4 := by
  induction xs with
  | nil =>
    simp [bfsFirstJob]
  | cons j rest ih =>
    classical
    unfold bfsFirstJob
    split_ifs
    · simp
    · simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space]
      exact max_le le_rfl ih

/-- Correctness of `bfsFirstJob`: any selected `(j₁, rest)` is a suffix split of `xs` satisfying
the worker's initial temporal, working-interval (`w.endTime`), and budget constraints. -/
theorem bfsFirstJob_spec {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (w : Worker V) (k : ℕ) (xs : List (Job V ι))
    {j₁ : Job V ι} {rest : List (Job V ι)}
    (h : (bfsFirstJob G T w k xs).ret = some (j₁, rest)) :
    j₁ ∈ xs ∧ (∀ j ∈ rest, j ∈ xs) ∧ rest.length < xs.length ∧
      w.startTime + T w.startPoi j₁.poi ≤ j₁.startTime ∧
      j₁.finishTime ≤ w.endTime ∧
      travelCost G w.startPoi j₁.poi ≤ w.budget := by
  induction xs with
  | nil =>
    simp [bfsFirstJob] at h
  | cons j tail ih =>
    classical
    unfold bfsFirstJob at h
    split_ifs at h with hfeas
    · simp only [TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem j hx, Nat.lt_succ_self _,
        hfeas.1, hfeas.2.1, hfeas.2.2⟩
    · simp only [TimeM.ret_bind] at h
      obtain ⟨hj, hrest, hlen, ht, he, hb⟩ := ih h
      exact ⟨List.mem_cons_of_mem j hj, fun x hx => List.mem_cons_of_mem j (hrest x hx),
        Nat.lt_succ_of_lt hlen, ht, he, hb⟩

/-- Lines 17–22 of Algorithm 1 (`main.tex:214-222`): collect the maximal contiguous prefix of
jobs whose starting time equals `t0` into `J^z`, returning `(J^z, remainder)`. -/
noncomputable def splitStartBlock {V : Type u} {ι : Type v} (t0 : ℝ) :
    List (Job V ι) → List (Job V ι) × List (Job V ι)
  | [] => ([], [])
  | j :: rest => by
      classical
      exact if j.startTime = t0 then
        let p := splitStartBlock t0 rest
        (j :: p.1, p.2)
      else
        ([], j :: rest)

/-- `splitStartBlock` partitions the input list into `group ++ rest`. -/
theorem splitStartBlock_append {V : Type u} {ι : Type v} (t0 : ℝ) (xs : List (Job V ι)) :
    (splitStartBlock t0 xs).1 ++ (splitStartBlock t0 xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons j rest ih =>
    classical
    unfold splitStartBlock
    split_ifs
    · simpa using congrArg (j :: ·) ih
    · rfl

/-- Length partition identity for `splitStartBlock`. -/
theorem splitStartBlock_length_add {V : Type u} {ι : Type v} (t0 : ℝ) (xs : List (Job V ι)) :
    (splitStartBlock t0 xs).1.length + (splitStartBlock t0 xs).2.length = xs.length := by
  have h := congrArg List.length (splitStartBlock_append t0 xs)
  simpa [List.length_append] using h

/-- When the head job has start time `t0`, `splitStartBlock t0 (j :: rest)` puts at least `j`
into the block, strictly decreasing the remainder length. -/
theorem splitStartBlock_cons_self_length_lt {V : Type u} {ι : Type v}
    (j : Job V ι) (rest : List (Job V ι)) :
    (splitStartBlock j.startTime (j :: rest)).2.length < (j :: rest).length := by
  have h1 : (splitStartBlock j.startTime (j :: rest)).1 =
      j :: (splitStartBlock j.startTime rest).1 := by
    classical
    simp [splitStartBlock]
  have hadd := splitStartBlock_length_add j.startTime (j :: rest)
  rw [h1, List.length_cons] at hadd
  omega

/-- Every job in the first component of `splitStartBlock t0 xs` has start time `t0`. -/
theorem splitStartBlock_mem_startTime {V : Type u} {ι : Type v} (t0 : ℝ) (xs : List (Job V ι)) :
    ∀ j ∈ (splitStartBlock t0 xs).1, j.startTime = t0 := by
  induction xs with
  | nil => simp [splitStartBlock]
  | cons a rest ih =>
    classical
    unfold splitStartBlock
    split_ifs with heq
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact heq
      · exact ih j hj'
    · simp

/-- Line 23 of Algorithm 1 (`main.tex:223`, Eq. 2): scan a block `J^z` of same-start-time jobs
and return a temporally, working-interval (`w^f`), and budget-feasible job maximizing
`U(j) - ℂ(curPoi, j.poi)`. -/
noncomputable def bfsChooseBest {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (curPoi : V) (curTime wEnd remBudget : ℝ) :
    List (Job V ι) → Option (Job V ι)
  | [] => none
  | j :: rest => by
      classical
      let tailBest := bfsChooseBest G T curPoi curTime wEnd remBudget rest
      exact if curTime + T curPoi j.poi ≤ j.startTime ∧
          j.finishTime ≤ wEnd ∧
          travelCost G curPoi j.poi ≤ remBudget then
        match tailBest with
        | none => some j
        | some j' =>
          if j'.utility - travelCost G curPoi j'.poi ≤ j.utility - travelCost G curPoi j.poi then
            some j
          else
            some j'
      else
        tailBest

/-- `bfsChooseBest` returns a feasible member of `group` that maximizes
`U(j) - ℂ(curPoi, j.poi)` among all feasible jobs in `group` (`main.tex:181, 223`). -/
theorem bfsChooseBest_spec {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (curPoi : V) (curTime wEnd remBudget : ℝ)
    (group : List (Job V ι)) {jBest : Job V ι}
    (h : bfsChooseBest G T curPoi curTime wEnd remBudget group = some jBest) :
    jBest ∈ group ∧
      curTime + T curPoi jBest.poi ≤ jBest.startTime ∧
      jBest.finishTime ≤ wEnd ∧
      travelCost G curPoi jBest.poi ≤ remBudget ∧
      ∀ j ∈ group, curTime + T curPoi j.poi ≤ j.startTime →
        j.finishTime ≤ wEnd →
        travelCost G curPoi j.poi ≤ remBudget →
        j.utility - travelCost G curPoi j.poi ≤
          jBest.utility - travelCost G curPoi jBest.poi := by
  induction group generalizing jBest with
  | nil => simp [bfsChooseBest] at h
  | cons a rest ih =>
    classical
    unfold bfsChooseBest at h
    split_ifs at h with hfeas
    · cases htail : bfsChooseBest G T curPoi curTime wEnd remBudget rest with
      | none =>
        rw [htail] at h
        dsimp only at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, hfeas.1, hfeas.2.1, hfeas.2.2, fun j hj ht he hb => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact le_rfl
        · exfalso
          have hsome : ∀ (ys : List (Job V ι)),
              (∃ x ∈ ys, curTime + T curPoi x.poi ≤ x.startTime ∧
                x.finishTime ≤ wEnd ∧
                travelCost G curPoi x.poi ≤ remBudget) →
              (bfsChooseBest G T curPoi curTime wEnd remBudget ys).isSome := by
            intro ys
            induction ys with
            | nil => rintro ⟨x, hx, _⟩; simp at hx
            | cons y ys' ih' =>
              rintro ⟨x, hx, hxt, hxe, hxb⟩
              unfold bfsChooseBest
              split_ifs with hyf
              · cases bfsChooseBest G T curPoi curTime wEnd remBudget ys' with
                | none => simp
                | some z =>
                  dsimp only
                  split_ifs <;> simp
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact absurd ⟨hxt, hxe, hxb⟩ hyf
                · exact ih' ⟨x, hx', hxt, hxe, hxb⟩
          have hne := hsome rest ⟨j, hj', ht, he, hb⟩
          simp [htail] at hne
      | some j' =>
        rw [htail] at h
        dsimp only at h
        obtain ⟨hj'mem, hj't, hj'e, hj'b, hj'max⟩ := ih htail
        split_ifs at h with hcmp
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_self, hfeas.1, hfeas.2.1, hfeas.2.2, fun j hj ht he hb => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjrest
          · exact le_rfl
          · exact (hj'max j hjrest ht he hb).trans hcmp
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_of_mem a hj'mem, hj't, hj'e, hj'b, fun j hj ht he hb => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjrest
          · exact le_of_lt (lt_of_not_ge hcmp)
          · exact hj'max j hjrest ht he hb
    · obtain ⟨hmem, ht, he, hb, hmax⟩ := ih h
      refine ⟨List.mem_cons_of_mem a hmem, ht, he, hb, fun j hj hjt hje hjb => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjrest
      · exact absurd ⟨hjt, hje, hjb⟩ hfeas
      · exact hmax j hjrest hjt hje hjb

/-- Lines 15–26 of Algorithm 1 (`main.tex:212-227`): second `while` loop processing remaining
sorted jobs block-by-block by equal starting time, selecting the best feasible job per block. -/
noncomputable def bfsLoop {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι)) :
    List (Job V ι) → TimeM ResourceCost (List (Job V ι) × ℝ)
  | [] => do
      charge 1 (chosenRev.length + 4)
      return (chosenRev, earned)
  | j₀ :: tail => by
      classical
      exact if 0 < remBudget then
        let p := splitStartBlock j₀.startTime (j₀ :: tail)
        let group := p.1
        let nextRem := p.2
        do
          charge (2 * group.length + 1)
            (chosenRev.length + (j₀ :: tail).length + group.length + 4)
          match bfsChooseBest G T curPoi curTime wEnd remBudget group with
          | none =>
              bfsLoop G T k wEnd curPoi curTime remBudget earned chosenRev nextRem
          | some jBest =>
              bfsLoop G T k wEnd jBest.poi jBest.finishTime
                (remBudget - travelCost G curPoi jBest.poi)
                (earned + jBest.utility) (jBest :: chosenRev) nextRem
      else do
        charge 1 (chosenRev.length + (j₀ :: tail).length + 4)
        return (chosenRev, earned)
termination_by rem => rem.length
decreasing_by
  all_goals exact splitStartBlock_cons_self_length_lt j₀ tail

/-- Time bound for `bfsLoop`: total elementary work is at most `3 * rem.length + 1` because
equal-start-time blocks partition `rem`. -/
theorem bfsLoop_time_le {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ)
    (chosenRev rem : List (Job V ι)) :
    (bfsLoop G T k wEnd curPoi curTime remBudget earned chosenRev rem).time.time ≤
      3 * rem.length + 1 := by
  suffices ∀ n (rem : List (Job V ι)), rem.length ≤ n →
      ∀ curPoi curTime remBudget earned chosenRev,
        (bfsLoop G T k wEnd curPoi curTime remBudget earned chosenRev rem).time.time ≤
          3 * rem.length + 1 from
    this rem.length rem le_rfl curPoi curTime remBudget earned chosenRev
  intro n
  induction n with
  | zero =>
    intro rem hlen curPoi curTime remBudget earned chosenRev
    cases rem with
    | nil =>
      unfold bfsLoop
      simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro rem hlen curPoi curTime remBudget earned chosenRev
    cases rem with
    | nil =>
      unfold bfsLoop
      simp
    | cons j₀ tail =>
      classical
      unfold bfsLoop
      split_ifs with hB
      · have hlt : (splitStartBlock j₀.startTime (j₀ :: tail)).2.length < (j₀ :: tail).length :=
          splitStartBlock_cons_self_length_lt j₀ tail
        have hadd := splitStartBlock_length_add j₀.startTime (j₀ :: tail)
        have hgrp_pos : 1 ≤ (splitStartBlock j₀.startTime (j₀ :: tail)).1.length := by
          have : (splitStartBlock j₀.startTime (j₀ :: tail)).1 =
              j₀ :: (splitStartBlock j₀.startTime tail).1 := by
            simp [splitStartBlock]
          rw [this]
          simp
        cases hbest : bfsChooseBest G T curPoi curTime wEnd remBudget
            (splitStartBlock j₀.startTime (j₀ :: tail)).1 with
        | none =>
          dsimp only
          rw [hbest]
          simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time]
          have hrec := ih (splitStartBlock j₀.startTime (j₀ :: tail)).2 (by omega)
            curPoi curTime remBudget earned chosenRev
          omega
        | some jBest =>
          dsimp only
          rw [hbest]
          simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time]
          have hrec := ih (splitStartBlock j₀.startTime (j₀ :: tail)).2 (by omega)
            jBest.poi jBest.finishTime (remBudget - travelCost G curPoi jBest.poi)
            (earned + jBest.utility) (jBest :: chosenRev)
          omega
      · simp

/-- Space bound for `bfsLoop`: peak auxiliary space is at most `3 * k + 4` whenever
`chosenRev.length + rem.length ≤ k`. -/
theorem bfsLoop_space_le {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ)
    (chosenRev rem : List (Job V ι))
    (hlen : chosenRev.length + rem.length ≤ k) :
    (bfsLoop G T k wEnd curPoi curTime remBudget earned chosenRev rem).time.space ≤ 3 * k + 4 := by
  suffices ∀ n (rem : List (Job V ι)), rem.length ≤ n →
      ∀ curPoi curTime remBudget earned chosenRev,
        chosenRev.length + rem.length ≤ k →
        (bfsLoop G T k wEnd curPoi curTime remBudget earned chosenRev rem).time.space ≤
          3 * k + 4 from
    this rem.length rem le_rfl curPoi curTime remBudget earned chosenRev hlen
  intro n
  induction n with
  | zero =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hlen
    cases rem with
    | nil =>
      unfold bfsLoop
      simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space, TimeM.time_pure,
        ResourceCost.zero_space, Nat.max_zero]
      omega
    | cons _ _ => simp at hrem
  | succ n ih =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hlen
    cases rem with
    | nil =>
      unfold bfsLoop
      simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space, TimeM.time_pure,
        ResourceCost.zero_space, Nat.max_zero]
      omega
    | cons j₀ tail =>
      classical
      unfold bfsLoop
      split_ifs with hB
      · have hlt : (splitStartBlock j₀.startTime (j₀ :: tail)).2.length < (j₀ :: tail).length :=
          splitStartBlock_cons_self_length_lt j₀ tail
        have hadd := splitStartBlock_length_add j₀.startTime (j₀ :: tail)
        have hstep_space :
            chosenRev.length + (j₀ :: tail).length +
              (splitStartBlock j₀.startTime (j₀ :: tail)).1.length + 4 ≤ 3 * k + 4 := by
          omega
        cases hbest : bfsChooseBest G T curPoi curTime wEnd remBudget
            (splitStartBlock j₀.startTime (j₀ :: tail)).1 with
        | none =>
          dsimp only
          rw [hbest]
          simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space]
          refine max_le hstep_space
            (ih (splitStartBlock j₀.startTime (j₀ :: tail)).2 (by omega)
              curPoi curTime remBudget earned chosenRev ?_)
          omega
        | some jBest =>
          dsimp only
          rw [hbest]
          simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space]
          refine max_le hstep_space
            (ih (splitStartBlock j₀.startTime (j₀ :: tail)).2 (by omega)
              jBest.poi jBest.finishTime (remBudget - travelCost G curPoi jBest.poi)
              (earned + jBest.utility) (jBest :: chosenRev) ?_)
          simp only [List.length_cons]
          omega
      · simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space, TimeM.time_pure,
          ResourceCost.zero_space, Nat.max_zero]
        omega

/-- Invariant preservation for `bfsLoop`: maintains subset membership, worker feasibility,
accumulated utility equality, and total length bound. -/
private theorem bfsLoop_invariant {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (hT : ∀ a b : V, 0 ≤ T a b) (w : Worker V)
    (allJobs : List (Job V ι)) (k : ℕ)
    (curPoi : V) (curTime remBudget earned : ℝ)
    (chosenRev rem : List (Job V ι))
    (hchosen_ne : chosenRev ≠ [])
    (hcurPoi : curPoi = (chosenRev.reverse.getLast (by simpa using hchosen_ne)).poi)
    (hcurTime : curTime = (chosenRev.reverse.getLast (by simpa using hchosen_ne)).finishTime)
    (hbud : workerTravelCost G w chosenRev.reverse + remBudget = w.budget)
    (hsub_chosen : ∀ j ∈ chosenRev, j ∈ allJobs)
    (hsub_rem : ∀ j ∈ rem, j ∈ allJobs)
    (hfeas : IsWorkerFeasible G T w chosenRev.reverse)
    (hearn : earned = listEarnedUtility chosenRev.reverse)
    (hlen : chosenRev.length + rem.length ≤ k) :
    let res := (bfsLoop G T k w.endTime curPoi curTime remBudget earned chosenRev rem).ret
    (∀ j ∈ res.1.reverse, j ∈ allJobs) ∧
      IsWorkerFeasible G T w res.1.reverse ∧
      res.2 = listEarnedUtility res.1.reverse ∧
      res.1.length ≤ k := by
  suffices ∀ n (rem : List (Job V ι)), rem.length ≤ n →
      ∀ curPoi curTime remBudget earned chosenRev
        (hchosen_ne : chosenRev ≠ []),
        curPoi = (chosenRev.reverse.getLast (by simpa using hchosen_ne)).poi →
        curTime = (chosenRev.reverse.getLast (by simpa using hchosen_ne)).finishTime →
        workerTravelCost G w chosenRev.reverse + remBudget = w.budget →
        (∀ j ∈ chosenRev, j ∈ allJobs) →
        (∀ j ∈ rem, j ∈ allJobs) →
        IsWorkerFeasible G T w chosenRev.reverse →
        earned = listEarnedUtility chosenRev.reverse →
        chosenRev.length + rem.length ≤ k →
        let res := (bfsLoop G T k w.endTime curPoi curTime remBudget earned chosenRev rem).ret
        (∀ j ∈ res.1.reverse, j ∈ allJobs) ∧
          IsWorkerFeasible G T w res.1.reverse ∧
          res.2 = listEarnedUtility res.1.reverse ∧
          res.1.length ≤ k from
    this rem.length rem le_rfl curPoi curTime remBudget earned chosenRev
      hchosen_ne hcurPoi hcurTime hbud hsub_chosen hsub_rem hfeas hearn hlen
  intro n
  induction n with
  | zero =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hchosen_ne _ _ _
      hsub_chosen _ hfeas hearn hlen
    cases rem with
    | nil =>
      unfold bfsLoop
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨fun j hj => hsub_chosen j (List.mem_reverse.mp hj), hfeas, hearn, by omega⟩
    | cons _ _ => simp at hrem
  | succ n ih =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hchosen_ne hcurPoi hcurTime
      hbud hsub_chosen hsub_rem hfeas hearn hlen
    cases rem with
    | nil =>
      unfold bfsLoop
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨fun j hj => hsub_chosen j (List.mem_reverse.mp hj), hfeas, hearn, by omega⟩
    | cons j₀ tail =>
      classical
      unfold bfsLoop
      split_ifs with hB
      · have hlt : (splitStartBlock j₀.startTime (j₀ :: tail)).2.length < (j₀ :: tail).length :=
          splitStartBlock_cons_self_length_lt j₀ tail
        have hadd := splitStartBlock_length_add j₀.startTime (j₀ :: tail)
        have happ := splitStartBlock_append j₀.startTime (j₀ :: tail)
        have hsub_grp : ∀ j ∈ (splitStartBlock j₀.startTime (j₀ :: tail)).1, j ∈ allJobs := by
          intro j hj
          exact hsub_rem j (happ ▸ List.mem_append_left _ hj)
        have hsub_next : ∀ j ∈ (splitStartBlock j₀.startTime (j₀ :: tail)).2, j ∈ allJobs := by
          intro j hj
          exact hsub_rem j (happ ▸ List.mem_append_right _ hj)
        cases hbest : bfsChooseBest G T curPoi curTime w.endTime remBudget
            (splitStartBlock j₀.startTime (j₀ :: tail)).1 with
        | none =>
          dsimp only
          rw [hbest]
          simp only [TimeM.ret_bind]
          exact ih (splitStartBlock j₀.startTime (j₀ :: tail)).2 (by omega)
            curPoi curTime remBudget earned chosenRev hchosen_ne hcurPoi hcurTime
            hbud hsub_chosen hsub_next hfeas hearn (by omega)
        | some jBest =>
          dsimp only
          rw [hbest]
          simp only [TimeM.ret_bind]
          obtain ⟨hjmem, hjt, hje, hjb, -⟩ := bfsChooseBest_spec G T curPoi curTime w.endTime
            remBudget (splitStartBlock j₀.startTime (j₀ :: tail)).1 hbest
          have hrev_ne : chosenRev.reverse ≠ [] := by simpa using hchosen_ne
          have hfeas' : IsWorkerFeasible G T w (jBest :: chosenRev).reverse := by
            rw [List.reverse_cons]
            refine isWorkerFeasible_append_singleton hT hrev_ne hfeas jBest ?_ hje ?_
            · rw [← hcurPoi, ← hcurTime]
              exact hjt
            · rw [← hcurPoi]
              linarith
          have hbud' : workerTravelCost G w (jBest :: chosenRev).reverse +
              (remBudget - travelCost G curPoi jBest.poi) = w.budget := by
            rw [List.reverse_cons]
            cases hcr : chosenRev.reverse with
            | nil => exact absurd hcr hrev_ne
            | cons a r =>
              have hseq := sequenceTravelCost_append_singleton G (a :: r)
                (List.cons_ne_nil a r) jBest
              simp only [List.cons_append, workerTravelCost_cons] at hseq ⊢
              rw [hseq]
              have hlast : (a :: r).getLast (List.cons_ne_nil a r) =
                  chosenRev.reverse.getLast hrev_ne := by
                simp [hcr]
              rw [hlast, ← hcurPoi]
              have hbud_eq : travelCost G w.startPoi a.poi + sequenceTravelCost G (a :: r) +
                  remBudget = w.budget := by
                simpa [hcr, workerTravelCost_cons] using hbud
              linarith
          have hearn' : earned + jBest.utility =
              listEarnedUtility (jBest :: chosenRev).reverse := by
            rw [List.reverse_cons, listEarnedUtility_append_singleton, hearn]
          have hsub_chosen' : ∀ j ∈ jBest :: chosenRev, j ∈ allJobs := by
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hsub_grp j hjmem
            · exact hsub_chosen j hj'
          have hlast_new : ((jBest :: chosenRev).reverse.getLast
              (by simp : (jBest :: chosenRev).reverse ≠ [])) = jBest := by
            simp [List.reverse_cons]
          exact ih (splitStartBlock j₀.startTime (j₀ :: tail)).2 (by omega)
            jBest.poi jBest.finishTime
            (remBudget - travelCost G curPoi jBest.poi) (earned + jBest.utility)
            (jBest :: chosenRev) (List.cons_ne_nil _ _)
            (by rw [hlast_new]) (by rw [hlast_new]) hbud' hsub_chosen' hsub_next
            hfeas' hearn' (by simp only [List.length_cons]; omega)
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨fun j hj => hsub_chosen j (List.mem_reverse.mp hj), hfeas, hearn, by omega⟩

/-- Algorithm 1 (`Algo:1`, `main.tex:186-243`): Best First Search approach for the Utility Driven
Job Selection Problem, returning `(J^w, U^w)` inside `TimeM ResourceCost`. -/
noncomputable def bfsSelect {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    TimeM ResourceCost (List (Job V ι) × ℝ) := do
  charge 3 4
  let filtered ← bfsFilterStart inst.worker.startTime inst.jobs
  let sorted ← mergeSortByKey Job.startTime filtered
  let first ← bfsFirstJob inst.network inst.travelTime inst.worker inst.jobs.length sorted
  match first with
  | none => return ([], 0)
  | some (j₁, rest) =>
      let res ← bfsLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
        j₁.poi j₁.finishTime
        (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi)
        j₁.utility [j₁] rest
      charge res.1.length (2 * inst.jobs.length + 4)
      return (res.1.reverse, res.2)

/-! ### Correctness and Exact Resource Bounds for Algorithm 1 -/

/-- Algorithm 1 outputs a subset of `inst.jobs` that is worker-feasible (hence satisfies both the
temporal and budget constraints), with returned utility equal to `listEarnedUtility`. -/
theorem bfsSelect_correct {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (∀ j ∈ (bfsSelect inst).ret.1, j ∈ inst.jobs) ∧
      IsWorkerFeasible inst.network inst.travelTime inst.worker (bfsSelect inst).ret.1 ∧
      (bfsSelect inst).ret.2 = listEarnedUtility (bfsSelect inst).ret.1 ∧
      (bfsSelect inst).ret.1.length ≤ inst.jobs.length := by
  unfold bfsSelect
  simp only [TimeM.ret_bind]
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  set sorted := (mergeSortByKey Job.startTime filtered).ret
  have hsub_filt : ∀ j ∈ filtered, j ∈ inst.jobs := fun j hj =>
    (bfsFilterStart_sublist inst.worker.startTime inst.jobs).subset hj
  have hperm_sort : List.Perm sorted filtered := mergeSortByKey_perm Job.startTime filtered
  have hsub_sort : ∀ j ∈ sorted, j ∈ inst.jobs := fun j hj =>
    hsub_filt j (hperm_sort.subset hj)
  have hlen_sort : sorted.length ≤ inst.jobs.length := by
    rw [hperm_sort.length_eq]
    exact bfsFilterStart_length_le inst.worker.startTime inst.jobs
  cases hfirst : (bfsFirstJob inst.network inst.travelTime inst.worker inst.jobs.length sorted).ret
    with
  | none =>
    simp only [TimeM.ret_pure]
    refine ⟨by simp, isWorkerFeasible_nil inst.network inst.travelTime inst.worker, by simp,
      Nat.zero_le _⟩
  | some p =>
    rcases p with ⟨j₁, rest⟩
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    obtain ⟨hj₁mem, hrest_mem, hrest_lt, ht₁, he₁, hb₁⟩ :=
      bfsFirstJob_spec inst.network inst.travelTime inst.worker inst.jobs.length sorted hfirst
    have hinv := bfsLoop_invariant inst.network inst.travelTime inst.travelTime_nonneg inst.worker
      inst.jobs inst.jobs.length j₁.poi j₁.finishTime
      (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi)
      j₁.utility [j₁] rest (List.cons_ne_nil _ _) (by simp) (by simp)
      (by simp only [List.reverse_cons, List.reverse_nil, List.nil_append, workerTravelCost_cons,
        sequenceTravelCost_singleton, add_zero]; ring)
      (fun j hj => by
        simp only [List.mem_singleton] at hj
        exact hj ▸ hsub_sort j₁ hj₁mem)
      (fun j hj => hsub_sort j (hrest_mem j hj))
      (isWorkerFeasible_singleton ht₁ he₁ hb₁)
      (by simp)
      (by simp only [List.length_singleton]; omega)
    rcases hinv with ⟨hsub, hfeas, hearn, hlen⟩
    exact ⟨hsub, hfeas, hearn, by simpa only [List.length_reverse] using hlen⟩

/-- Every job chosen by Algorithm 1 belongs to `inst.jobs`. -/
theorem bfsSelect_subset {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    ∀ j ∈ (bfsSelect inst).ret.1, j ∈ inst.jobs :=
  (bfsSelect_correct inst).1

/-- Algorithm 1 produces a worker-feasible job sequence. -/
theorem bfsSelect_workerFeasible {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    IsWorkerFeasible inst.network inst.travelTime inst.worker (bfsSelect inst).ret.1 :=
  (bfsSelect_correct inst).2.1

/-- Algorithm 1 produces a feasible job sequence satisfying the Section 2 temporal and budget
constraints. -/
theorem bfsSelect_feasible {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    IsFeasibleSequence inst.network inst.travelTime inst.worker.budget (bfsSelect inst).ret.1 :=
  (bfsSelect_workerFeasible inst).to_isFeasibleSequence

/-- The utility accumulator returned by Algorithm 1 equals `listEarnedUtility` of the selected
job sequence. -/
theorem bfsSelect_utility_eq {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (bfsSelect inst).ret.2 = listEarnedUtility (bfsSelect inst).ret.1 :=
  (bfsSelect_correct inst).2.2.1

/-- If `inst.jobs` is already sorted by `startTime`, starts at or after `w.startTime`, and its
first job `j₁` is feasible for the worker while no subsequent job can follow `j₁`, then
`bfsSelect` returns `([j₁], j₁.utility)`. -/
theorem bfsSelect_eq_singleton_of_blocked {V : Type u} {ι : Type v}
    (inst : ProblemInstance V ι) (j₁ : Job V ι) (rest : List (Job V ι))
    (hsorted : (mergeSortByKey Job.startTime
      (bfsFilterStart inst.worker.startTime inst.jobs).ret).ret = j₁ :: rest)
    (ht₁ : inst.worker.startTime + inst.travelTime inst.worker.startPoi j₁.poi ≤ j₁.startTime)
    (he₁ : j₁.finishTime ≤ inst.worker.endTime)
    (hb₁ : travelCost inst.network inst.worker.startPoi j₁.poi ≤ inst.worker.budget)
    (hblock : ∀ j ∈ rest, j.startTime < j₁.finishTime + inst.travelTime j₁.poi j.poi) :
    (bfsSelect inst).ret = ([j₁], j₁.utility) := by
  have hloop_none : ∀ (n : ℕ) (xs : List (Job V ι)), xs.length ≤ n →
      (∀ j ∈ xs, j.startTime < j₁.finishTime + inst.travelTime j₁.poi j.poi) →
      ∀ (remB : ℝ),
        (bfsLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
          j₁.poi j₁.finishTime remB j₁.utility [j₁] xs).ret = ([j₁], j₁.utility) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen _ remB
      cases xs with
      | nil => unfold bfsLoop; simp
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen hblk remB
      cases xs with
      | nil => unfold bfsLoop; simp
      | cons a tail =>
        classical
        unfold bfsLoop
        split_ifs with hB
        · dsimp only
          have hlt := splitStartBlock_cons_self_length_lt a tail
          have happ := splitStartBlock_append a.startTime (a :: tail)
          have hbest_none : bfsChooseBest inst.network inst.travelTime j₁.poi j₁.finishTime
              inst.worker.endTime remB (splitStartBlock a.startTime (a :: tail)).1 = none := by
            have hsub : ∀ j ∈ (splitStartBlock a.startTime (a :: tail)).1,
                j.startTime < j₁.finishTime + inst.travelTime j₁.poi j.poi := fun j hj =>
              hblk j (happ ▸ List.mem_append_left _ hj)
            suffices ∀ grp : List (Job V ι),
                (∀ j ∈ grp, j.startTime < j₁.finishTime + inst.travelTime j₁.poi j.poi) →
                bfsChooseBest inst.network inst.travelTime j₁.poi j₁.finishTime
                  inst.worker.endTime remB grp = none
              from this _ hsub
            intro grp hgrp
            induction grp with
            | nil => rfl
            | cons x ys ihy =>
              unfold bfsChooseBest
              have hx := hgrp x List.mem_cons_self
              split_ifs with hf
              · linarith [hf.1]
              · exact ihy fun j hj => hgrp j (List.mem_cons_of_mem x hj)
          rw [hbest_none]
          simp only [TimeM.ret_bind]
          exact ih _ (by omega) (fun j hj => hblk j (happ ▸ List.mem_append_right _ hj)) remB
        · simp
  classical
  unfold bfsSelect
  simp only [TimeM.ret_bind, hsorted]
  have hfirst : (bfsFirstJob inst.network inst.travelTime inst.worker inst.jobs.length
      (j₁ :: rest)).ret = some (j₁, rest) := by
    unfold bfsFirstJob
    have hfeas : inst.worker.startTime + inst.travelTime inst.worker.startPoi j₁.poi ≤
        j₁.startTime ∧ j₁.finishTime ≤ inst.worker.endTime ∧
        travelCost inst.network inst.worker.startPoi j₁.poi ≤
        inst.worker.budget := ⟨ht₁, he₁, hb₁⟩
    simp [hfeas]
  rw [hfirst]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [hloop_none rest.length rest le_rfl hblock]
  simp

/-- When `bfsSelect` sees a two-job sorted list `[j₁, j₂]` where both jobs are feasible in
sequence and have distinct starting times with positive remaining budget after `j₁`, it selects
both jobs `[j₁, j₂]` with utility `j₁.utility + j₂.utility`. -/
theorem bfsSelect_eq_pair {V : Type u} {ι : Type v}
    (inst : ProblemInstance V ι) (j₁ j₂ : Job V ι)
    (hsorted : (mergeSortByKey Job.startTime
      (bfsFilterStart inst.worker.startTime inst.jobs).ret).ret = [j₁, j₂])
    (ht₁ : inst.worker.startTime + inst.travelTime inst.worker.startPoi j₁.poi ≤ j₁.startTime)
    (he₁ : j₁.finishTime ≤ inst.worker.endTime)
    (hb₁ : travelCost inst.network inst.worker.startPoi j₁.poi < inst.worker.budget)
    (ht₂ : j₁.finishTime + inst.travelTime j₁.poi j₂.poi ≤ j₂.startTime)
    (he₂ : j₂.finishTime ≤ inst.worker.endTime)
    (hb₂ : travelCost inst.network inst.worker.startPoi j₁.poi +
      travelCost inst.network j₁.poi j₂.poi ≤ inst.worker.budget) :
    (bfsSelect inst).ret = ([j₁, j₂], j₁.utility + j₂.utility) := by
  classical
  unfold bfsSelect
  simp only [TimeM.ret_bind, hsorted]
  have hfirst : (bfsFirstJob inst.network inst.travelTime inst.worker inst.jobs.length
      [j₁, j₂]).ret = some (j₁, [j₂]) := by
    unfold bfsFirstJob
    have hfeas : inst.worker.startTime + inst.travelTime inst.worker.startPoi j₁.poi ≤
        j₁.startTime ∧ j₁.finishTime ≤ inst.worker.endTime ∧
        travelCost inst.network inst.worker.startPoi j₁.poi ≤
        inst.worker.budget := ⟨ht₁, he₁, hb₁.le⟩
    simp [hfeas]
  rw [hfirst]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hloop : (bfsLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
      j₁.poi j₁.finishTime
      (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi)
      j₁.utility [j₁] [j₂]).ret = ([j₂, j₁], j₁.utility + j₂.utility) := by
    unfold bfsLoop
    have hB : 0 < inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi := by
      linarith
    split_ifs
    dsimp only
    have hblk : splitStartBlock j₂.startTime [j₂] = ([j₂], []) := by
      simp [splitStartBlock]
    rw [hblk]
    have hbest : bfsChooseBest inst.network inst.travelTime j₁.poi j₁.finishTime
        inst.worker.endTime
        (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi) [j₂] =
        some j₂ := by
      unfold bfsChooseBest
      have hf2 : j₁.finishTime + inst.travelTime j₁.poi j₂.poi ≤ j₂.startTime ∧
          j₂.finishTime ≤ inst.worker.endTime ∧
          travelCost inst.network j₁.poi j₂.poi ≤
            inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi :=
        ⟨ht₂, he₂, by linarith⟩
      simp [hf2, bfsChooseBest]
    rw [hbest]
    simp only [TimeM.ret_bind]
    unfold bfsLoop
    simp
  rw [hloop]
  simp

/-- Exact elementary time bound for Algorithm 1: at most `k * ⌈log₂ k⌉ + 7 * k + 6` where
`k = inst.jobs.length`. -/
theorem bfsSelect_time_le {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (bfsSelect inst).time.time ≤
      inst.jobs.length * Nat.clog 2 inst.jobs.length + 7 * inst.jobs.length + 6 := by
  unfold bfsSelect
  simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time, bfsFilterStart_time]
  set k := inst.jobs.length
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  set sorted := (mergeSortByKey Job.startTime filtered).ret
  have hflen : filtered.length ≤ k := bfsFilterStart_length_le inst.worker.startTime inst.jobs
  have hslen : sorted.length = filtered.length := mergeSortByKey_length Job.startTime filtered
  have hsort_t : (mergeSortByKey Job.startTime filtered).time.time ≤
      k * Nat.clog 2 k + k := by
    have h1 := mergeSortByKey_time_le Job.startTime filtered
    have h2 : filtered.length * Nat.clog 2 filtered.length ≤ k * Nat.clog 2 k :=
      Nat.mul_le_mul hflen (Nat.clog_monotone 2 hflen)
    omega
  have hfirst_t : (bfsFirstJob inst.network inst.travelTime inst.worker k sorted).time.time ≤
      k + 1 := by
    have h1 := bfsFirstJob_time_le inst.network inst.travelTime inst.worker k sorted
    omega
  cases hfirst : (bfsFirstJob inst.network inst.travelTime inst.worker k sorted).ret with
  | none =>
    simp only [TimeM.time_pure, ResourceCost.zero_time]
    omega
  | some p =>
    rcases p with ⟨j₁, rest⟩
    simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time, TimeM.time_pure,
      ResourceCost.zero_time]
    obtain ⟨hj₁mem, hrest_mem, hrest_lt, ht₁, he₁, hb₁⟩ :=
      bfsFirstJob_spec inst.network inst.travelTime inst.worker k sorted hfirst
    have hloop_t : (bfsLoop inst.network inst.travelTime k inst.worker.endTime j₁.poi j₁.finishTime
        (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi)
        j₁.utility [j₁] rest).time.time ≤ 3 * k + 1 := by
      have h1 := bfsLoop_time_le inst.network inst.travelTime k inst.worker.endTime j₁.poi
        j₁.finishTime (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi)
        j₁.utility [j₁] rest
      omega
    have hsub_filt : ∀ j ∈ filtered, j ∈ inst.jobs := fun j hj =>
      (bfsFilterStart_sublist inst.worker.startTime inst.jobs).subset hj
    have hsub_sort : ∀ j ∈ sorted, j ∈ inst.jobs := fun j hj =>
      hsub_filt j ((mergeSortByKey_perm Job.startTime filtered).subset hj)
    have hinv := bfsLoop_invariant inst.network inst.travelTime inst.travelTime_nonneg inst.worker
      inst.jobs k j₁.poi j₁.finishTime
      (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi)
      j₁.utility [j₁] rest (List.cons_ne_nil _ _) (by simp) (by simp)
      (by simp only [List.reverse_cons, List.reverse_nil, List.nil_append, workerTravelCost_cons,
        sequenceTravelCost_singleton, add_zero]; ring)
      (fun j hj => by simp only [List.mem_singleton] at hj; exact hj ▸ hsub_sort j₁ hj₁mem)
      (fun j hj => hsub_sort j (hrest_mem j hj))
      (isWorkerFeasible_singleton ht₁ he₁ hb₁)
      (by simp)
      (by simp only [List.length_singleton]; omega)
    have hrev_len : (bfsLoop inst.network inst.travelTime k inst.worker.endTime j₁.poi j₁.finishTime
        (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi)
        j₁.utility [j₁] rest).ret.1.length ≤ k := hinv.2.2.2
    omega

/-- Exact auxiliary space bound for Algorithm 1: at most `3 * k + 4` for
`k = inst.jobs.length`. -/
theorem bfsSelect_space_le {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (bfsSelect inst).time.space ≤ 3 * inst.jobs.length + 4 := by
  unfold bfsSelect
  simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space, bfsFilterStart_space,
    mergeSortByKey_space]
  set k := inst.jobs.length
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  set sorted := (mergeSortByKey Job.startTime filtered).ret
  have hflen : filtered.length ≤ k := bfsFilterStart_length_le inst.worker.startTime inst.jobs
  have hslen : sorted.length = filtered.length := mergeSortByKey_length Job.startTime filtered
  have hfirst_s : (bfsFirstJob inst.network inst.travelTime inst.worker k sorted).time.space ≤
      k + 4 :=
    bfsFirstJob_space_le inst.network inst.travelTime inst.worker k sorted
  refine max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) ?_)))
  cases hfirst : (bfsFirstJob inst.network inst.travelTime inst.worker k sorted).ret with
  | none => simp
  | some p =>
    rcases p with ⟨j₁, rest⟩
    simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space, TimeM.time_pure,
      ResourceCost.zero_space, Nat.max_zero]
    obtain ⟨_, _, hrest_lt, _, _, _⟩ :=
      bfsFirstJob_spec inst.network inst.travelTime inst.worker k sorted hfirst
    have hloop_s := bfsLoop_space_le inst.network inst.travelTime k inst.worker.endTime j₁.poi
      j₁.finishTime (inst.worker.budget - travelCost inst.network inst.worker.startPoi j₁.poi)
      j₁.utility [j₁] rest (by simp only [List.length_singleton]; omega)
    exact max_le hloop_s (by omega)

/-! ### Paper Parameters `J_t^max` and Sharp `min(B / c_min, Δ / d_min)` Bounds (`main.tex:244`) -/

/-- Maximum number `J_t^max` of jobs in `jobs` sharing a common starting time (`main.tex:244`). -/
noncomputable def maxSameStartCount {V : Type u} {ι : Type v} (jobs : List (Job V ι)) : ℕ := by
  classical
  exact jobs.foldr
    (fun j acc => max (jobs.countP (fun j' => decide (j'.startTime = j.startTime))) acc) 0

/-- `maxSameStartCount jobs` never exceeds `jobs.length`. -/
theorem maxSameStartCount_le_length {V : Type u} {ι : Type v} (jobs : List (Job V ι)) :
    maxSameStartCount jobs ≤ jobs.length := by
  classical
  have hgen : ∀ (xs : List (Job V ι)),
      xs.foldr (fun j acc =>
        max (jobs.countP (fun j' => decide (j'.startTime = j.startTime))) acc) 0 ≤ jobs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldr_cons]
      exact max_le (List.countP_le_length) ih
  exact hgen jobs

/-- Sharp budget bound on consecutive transitions (`main.tex:244`): if every consecutive pair of
selected jobs lies at distinct POIs and every distinct-POI travel cost is at least `cmin > 0`,
then the number of transitions `L.length - 1` is at most `B / cmin`. -/
theorem selected_jobs_budget_bound {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {B cmin : ℝ} {L : List (Job V ι)}
    (hcmin : 0 < cmin)
    (hc : ∀ u v : V, u ≠ v → cmin ≤ travelCost G u v)
    (hdiff : L.IsChain (fun j₁ j₂ => j₁.poi ≠ j₂.poi))
    (hbud : SatisfiesBudgetConstraint G B L) :
    ((L.length - 1 : ℕ) : ℝ) ≤ B / cmin := by
  have hcost : ((L.length - 1 : ℕ) : ℝ) * cmin ≤ sequenceTravelCost G L := by
    clear hbud
    induction L with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b tail =>
        rw [List.isChain_cons_cons] at hdiff
        have ih' := ih hdiff.2
        have hstep : cmin ≤ travelCost G a.poi b.poi := hc a.poi b.poi hdiff.1
        simp only [sequenceTravelCost_cons_cons, List.length_cons, Nat.add_sub_cancel] at ih' ⊢
        push_cast
        linarith
  have hle : ((L.length - 1 : ℕ) : ℝ) * cmin ≤ B := hcost.trans hbud.le
  exact (le_div_iff₀ hcmin).mpr hle

/-- Sharp time-span bound on consecutive transitions (`main.tex:244`): under nonnegative travel
times, if all jobs in `L` have duration at least `dmin > 0` and start times in `[tMin, tMax]`
with `tMin ≤ tMax`, then `L.length - 1 ≤ (tMax - tMin) / dmin`. -/
theorem selected_jobs_timespan_bound {V : Type u} {ι : Type v}
    {T : V → V → ℝ} (hT : ∀ u v : V, 0 ≤ T u v) {dmin tMin tMax : ℝ} {L : List (Job V ι)}
    (hdmin : 0 < dmin) (ht : tMin ≤ tMax)
    (hd : ∀ j ∈ L, dmin ≤ j.duration)
    (hrange : ∀ j ∈ L, tMin ≤ j.startTime ∧ j.startTime ≤ tMax)
    (htemp : SatisfiesTemporalConstraint T L) :
    ((L.length - 1 : ℕ) : ℝ) ≤ (tMax - tMin) / dmin := by
  have hspan : ∀ (xs : List (Job V ι)),
      (∀ j ∈ xs, dmin ≤ j.duration) →
      SatisfiesTemporalConstraint T xs →
      ∀ (hxs : xs ≠ []),
        (xs.head hxs).startTime + ((xs.length - 1 : ℕ) : ℝ) * dmin ≤
          (xs.getLast hxs).startTime := by
    intro xs
    induction xs with
    | nil => intro _ _ h; exact absurd rfl h
    | cons a rest ih =>
      intro hd' ht' _
      cases rest with
      | nil => simp
      | cons b tail =>
        rw [satisfiesTemporalConstraint_cons_cons] at ht'
        have hne : b :: tail ≠ [] := List.cons_ne_nil b tail
        have ih' := ih (fun j hj => hd' j (List.mem_cons_of_mem a hj)) ht'.2 hne
        have ha_d : dmin ≤ a.duration := hd' a List.mem_cons_self
        have hT_ab : 0 ≤ T a.poi b.poi := hT a.poi b.poi
        have hstep : a.startTime + dmin ≤ b.startTime := by
          have hfin := ht'.1
          rw [Job.finishTime_eq_add] at hfin
          linarith
        simp only [List.head_cons, List.getLast_cons hne, List.length_cons,
          Nat.add_sub_cancel] at ih' ⊢
        push_cast
        linarith
  cases L with
  | nil =>
    simp only [List.length_nil, Nat.zero_sub, Nat.cast_zero]
    exact div_nonneg (by linarith) hdmin.le
  | cons a rest =>
    have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
    have hs := hspan (a :: rest) hd htemp hne
    have hhead := (hrange a List.mem_cons_self).1
    have hlast := (hrange _ (List.getLast_mem hne)).2
    simp only [List.head_cons] at hs
    exact (le_div_iff₀ hdmin).mpr (by linarith)

/-- Combined budget and time-span bound (`main.tex:244`): under distinct consecutive POIs with
minimum inter-POI cost `cmin > 0` and minimum job duration `dmin > 0` on start-time window
`[tMin, tMax]`, the number of job transitions satisfies
`L.length - 1 ≤ min (B / cmin) ((tMax - tMin) / dmin)`. -/
theorem selected_jobs_le_min_budget_timespan {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} (hT : ∀ u v : V, 0 ≤ T u v)
    {B cmin dmin tMin tMax : ℝ} {L : List (Job V ι)}
    (hcmin : 0 < cmin) (hdmin : 0 < dmin) (ht : tMin ≤ tMax)
    (hc : ∀ u v : V, u ≠ v → cmin ≤ travelCost G u v)
    (hdiff : L.IsChain (fun j₁ j₂ => j₁.poi ≠ j₂.poi))
    (hd : ∀ j ∈ L, dmin ≤ j.duration)
    (hrange : ∀ j ∈ L, tMin ≤ j.startTime ∧ j.startTime ≤ tMax)
    (hfeas : IsFeasibleSequence G T B L) :
    ((L.length - 1 : ℕ) : ℝ) ≤ min (B / cmin) ((tMax - tMin) / dmin) :=
  le_min (selected_jobs_budget_bound hcmin hc hdiff hfeas.budget)
    (selected_jobs_timespan_bound hT hdmin ht hd hrange hfeas.temporal)

/-! ### Theorem 1 (`Ref:Th:1`, `main.tex:245-247`) -/

/-- Strengthened running-time half of Theorem 1 (`Ref:Th:1`, `main.tex:245-247`): Algorithm 1
runs in `O(k log k)` elementary operations, where `k = inst.jobs.length`. -/
theorem theorem1_bfs_time_isBigO_klogk {V : Type u} {ι : Type v} :
    CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ))
      (fun inst : ProblemInstance V ι => inst.jobs.length)
      (fun inst : ProblemInstance V ι => (bfsSelect inst).time.time) := by
  refine CostIsBigO.of_le_nat (F := fun k => 6 + 7 * k + 1 * (k * Nat.clog 2 k)) ?_ ?_ ?_
  · intro a b hab
    dsimp only
    have hmul : a * Nat.clog 2 a ≤ b * Nat.clog 2 b :=
      Nat.mul_le_mul hab (Nat.clog_monotone 2 hab)
    omega
  · exact isBigO_linear_add_mul_clog2 6 7 1
  · intro inst
    have h := bfsSelect_time_le inst
    omega

/-- Theorem 1 (`Ref:Th:1`, `main.tex:245-247`), running-time bound in the paper's exact
three-parameter form `O(k log k + r * k + r * J_t)` for any nonnegative iteration parameter
`r : ProblemInstance V ι → ℕ` and `J_t = maxSameStartCount inst.jobs`. -/
theorem theorem1_bfs_time_isBigO {V : Type u} {ι : Type v}
    (r : ProblemInstance V ι → ℕ) :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ =>
        (p.1 : ℝ) * Real.log (p.1 : ℝ) + (p.2.1 : ℝ) * (p.1 : ℝ) +
          (p.2.1 : ℝ) * (p.2.2 : ℝ))
      (fun inst : ProblemInstance V ι =>
        (inst.jobs.length, r inst, maxSameStartCount inst.jobs))
      (fun inst : ProblemInstance V ι => (bfsSelect inst).time.time) := by
  refine CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ × ℕ => 6 + 7 * p.1 + 1 * (p.1 * Nat.clog 2 p.1)) ?_ ?_ ?_
  · intro p q hpq
    dsimp only
    have h1 : p.1 ≤ q.1 := hpq.1
    have hmul : p.1 * Nat.clog 2 p.1 ≤ q.1 * Nat.clog 2 q.1 :=
      Nat.mul_le_mul h1 (Nat.clog_monotone 2 h1)
    omega
  · have h1 := isBigO_linear_add_mul_clog2 6 7 1
    rw [Asymptotics.isBigO_iff] at h1 ⊢
    obtain ⟨C, hC⟩ := h1
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    refine ⟨max C 0, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨(max N 2, 0, 0), fun p hp => ?_⟩
    have hp1 : N ≤ p.1 := le_trans (le_max_left N 2) hp.1
    have hp2 : 2 ≤ p.1 := le_trans (le_max_right N 2) hp.1
    have hbound := hN p.1 hp1
    have hlog_pos : 0 ≤ Real.log (p.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.1 by omega))
    have hbase_nn : 0 ≤ (p.1 : ℝ) * Real.log (p.1 : ℝ) := by positivity
    have hsum_ge : (p.1 : ℝ) * Real.log (p.1 : ℝ) ≤
        (p.1 : ℝ) * Real.log (p.1 : ℝ) + (p.2.1 : ℝ) * (p.1 : ℝ) +
          (p.2.1 : ℝ) * (p.2.2 : ℝ) := by
      have h1' : 0 ≤ (p.2.1 : ℝ) * (p.1 : ℝ) := by positivity
      have h2' : 0 ≤ (p.2.1 : ℝ) * (p.2.2 : ℝ) := by positivity
      linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hbase_nn] at hbound
    calc ((6 + 7 * p.1 + 1 * (p.1 * Nat.clog 2 p.1) : ℕ) : ℝ)
        ≤ C * ((p.1 : ℝ) * Real.log (p.1 : ℝ)) := hbound
      _ ≤ max C 0 * ((p.1 : ℝ) * Real.log (p.1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hbase_nn
      _ ≤ max C 0 * ((p.1 : ℝ) * Real.log (p.1 : ℝ) + (p.2.1 : ℝ) * (p.1 : ℝ) +
            (p.2.1 : ℝ) * (p.2.2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_ge (le_max_right C 0)
  · intro inst
    dsimp only
    have h := bfsSelect_time_le inst
    omega

/-- Theorem 1 (`Ref:Th:1`, `main.tex:245-247`), space-complexity bound: Algorithm 1 uses `O(k)`
auxiliary space, where `k = inst.jobs.length`. -/
theorem theorem1_bfs_space_isBigO {V : Type u} {ι : Type v} :
    CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ))
      (fun inst : ProblemInstance V ι => inst.jobs.length)
      (fun inst : ProblemInstance V ι => (bfsSelect inst).time.space) :=
  CostIsBigO.of_le_add_mul 4 3 fun inst => by
    have h := bfsSelect_space_le inst
    omega

end Papers.arxiv_2207_07831
