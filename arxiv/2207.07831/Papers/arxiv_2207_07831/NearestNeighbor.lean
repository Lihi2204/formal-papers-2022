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
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nearest Neighbor Search Approach (Algorithm 2 and Repaired Theorem 2)

This module formalizes the Nearest Neighbor Search approach (Algorithm 2, `main.tex:269-310`,
`\label{Algo:2}`), its space-complexity bound (Theorem 2, `main.tex:314-316`, `\label{Th:2}`),
and its sharp repaired running-time bounds completing `main.tex:312` from Mayank Singhal and
Suman Banerjee, *Utility Driven Job Selection Problem on Road Networks* (`arXiv:2207.07831`).
The quadratic counterexample family refuting the literal `O(k log k)` time claim of Theorem 2
lives in `Papers.arxiv_2207_07831.Counterexample`.

Both selection implementations are formalized:
- `nnSelect`: optimal linear-scan max-priority selection per iteration (`O(|J|)` per step).
- `nnSelectSort`: sort-based priority selection via `mergeSortByKey` (`O(|J| log |J|)` per step,
  matching `main.tex:312`).

## Main results

- `Papers.arxiv_2207_07831.nnSelect_correct`,
  `Papers.arxiv_2207_07831.nnSelectSort_correct`: Subset, worker-feasibility, and earned-utility
  correctness for both variants of Algorithm 2.
- `Papers.arxiv_2207_07831.theorem2_nn_space_isBigO`,
  `Papers.arxiv_2207_07831.theorem2_nnSort_space_isBigO`: Faithful `O(k)` auxiliary space
  bound of Theorem 2 (`main.tex:314-316`).
- `Papers.arxiv_2207_07831.theorem2_nn_time_isBigO_iter_mul_k`,
  `Papers.arxiv_2207_07831.theorem2_nn_time_isBigO_sq`,
  `Papers.arxiv_2207_07831.theorem2_nnSort_time_isBigO_iter_mul_klogk`,
  `Papers.arxiv_2207_07831.theorem2_nnSort_time_isBigO_sq_log`,
  `Papers.arxiv_2207_07831.theorem2_nnSort_time_isBigO_klogk_of_bounded_iters`: Sharp repaired
  running-time bounds completing `main.tex:312`.
-/

public section

namespace Papers.arxiv_2207_07831

open Cslib Cslib.Algorithms.Lean

universe u v

/-! ### Max-Priority Selection Helpers -/

/-- Linear-scan extraction of a maximum-score element from a nonempty list `a :: rest`, returning
`(best, remaining)`. -/
noncomputable def extractMaxCons {α : Type u} (score : α → ℝ) :
    α → List α → α × List α
  | a, [] => (a, [])
  | a, b :: rest => by
      classical
      let p := extractMaxCons score b rest
      exact if score p.1 ≤ score a then (a, b :: rest) else (p.1, a :: p.2)

/-- `extractMaxCons` partitions `a :: rest` into `(best, remaining)` as a permutation. -/
theorem extractMaxCons_perm {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    List.Perm ((extractMaxCons score a rest).1 :: (extractMaxCons score a rest).2) (a :: rest) := by
  induction rest generalizing a with
  | nil => simp [extractMaxCons]
  | cons b tail ih =>
    classical
    unfold extractMaxCons
    dsimp only
    split_ifs
    · exact List.Perm.refl _
    · have h1 := ih b
      have h2 : List.Perm ((extractMaxCons score b tail).1 :: a :: (extractMaxCons score b tail).2)
          (a :: (extractMaxCons score b tail).1 :: (extractMaxCons score b tail).2) :=
        List.Perm.swap _ _ _
      exact h2.trans (h1.cons a)

/-- The remaining list returned by `extractMaxCons` has length `rest.length`. -/
@[simp]
theorem extractMaxCons_snd_length {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    (extractMaxCons score a rest).2.length = rest.length := by
  have h := (extractMaxCons_perm score a rest).length_eq
  simp only [List.length_cons] at h
  omega

/-- The element extracted by `extractMaxCons` maximizes `score` over `a :: rest`. -/
theorem extractMaxCons_ge {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    ∀ x ∈ a :: rest, score x ≤ score (extractMaxCons score a rest).1 := by
  induction rest generalizing a with
  | nil =>
    intro x hx
    simp only [List.mem_singleton] at hx
    simp [extractMaxCons, hx]
  | cons b tail ih =>
    classical
    unfold extractMaxCons
    dsimp only
    split_ifs with hle
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact (ih b x hx').trans hle
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_of_lt (lt_of_not_ge hle)
      · exact ih b x hx'

/-- `extractMaxCons` on a singleton list returns `(a, [])`. -/
@[simp]
theorem extractMaxCons_nil {α : Type u} (score : α → ℝ) (a : α) :
    extractMaxCons score a [] = (a, []) := by
  rfl

/-- If the head element `a` achieves at least the score of every element of `rest`, then
`extractMaxCons` selects `a` and leaves `rest` intact. -/
theorem extractMaxCons_eq_head_of_ge {α : Type u} (score : α → ℝ) (a : α) (rest : List α)
    (h : ∀ x ∈ rest, score x ≤ score a) :
    extractMaxCons score a rest = (a, rest) := by
  cases rest with
  | nil => rfl
  | cons b tail =>
    classical
    unfold extractMaxCons
    dsimp only
    have hmem : (extractMaxCons score b tail).1 ∈ b :: tail :=
      (extractMaxCons_perm score b tail).subset List.mem_cons_self
    have hle : score (extractMaxCons score b tail).1 ≤ score a := h _ hmem
    simp [hle]

/-- If `x` has strictly higher `score` than every other element of `a :: rest`, then
`extractMaxCons` returns `x`. -/
theorem extractMaxCons_eq_unique_max {α : Type u} (score : α → ℝ) (a : α) (rest : List α)
    {x : α} (hx : x ∈ a :: rest) (hmax : ∀ y ∈ a :: rest, y ≠ x → score y < score x) :
    (extractMaxCons score a rest).1 = x := by
  by_contra hne
  have hmem : (extractMaxCons score a rest).1 ∈ a :: rest :=
    (extractMaxCons_perm score a rest).subset List.mem_cons_self
  have hlt := hmax _ hmem hne
  have hge := extractMaxCons_ge score a rest x hx
  linarith

/-- Sort-based max-priority extraction (`main.tex:312`): sorts `a :: rest` by descending `score`
via `mergeSortByKey` and returns the head element together with the tail. -/
noncomputable def extractMaxSort {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    TimeM ResourceCost (α × List α) := do
  let sorted ← mergeSortByKey (fun x => -(score x)) (a :: rest)
  match sorted with
  | [] => return (a, rest)
  | x :: xs => return (x, xs)

/-- `extractMaxSort` returns a permutation split of `a :: rest`. -/
theorem extractMaxSort_perm {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    List.Perm ((extractMaxSort score a rest).ret.1 :: (extractMaxSort score a rest).ret.2)
      (a :: rest) := by
  unfold extractMaxSort
  simp only [TimeM.ret_bind]
  have hperm := mergeSortByKey_perm (fun x => -(score x)) (a :: rest)
  cases h : (mergeSortByKey (fun x => -(score x)) (a :: rest)).ret with
  | nil =>
    have hlen := hperm.length_eq
    simp [h] at hlen
  | cons x xs =>
    rw [h] at hperm
    simpa only [TimeM.ret_pure] using hperm

/-- The remaining list returned by `extractMaxSort` has length `rest.length`. -/
@[simp]
theorem extractMaxSort_snd_length {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    (extractMaxSort score a rest).ret.2.length = rest.length := by
  have h := (extractMaxSort_perm score a rest).length_eq
  simp only [List.length_cons] at h
  omega

/-- The element extracted by `extractMaxSort` maximizes `score` over `a :: rest`. -/
theorem extractMaxSort_ge {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    ∀ x ∈ a :: rest, score x ≤ score (extractMaxSort score a rest).ret.1 := by
  unfold extractMaxSort
  simp only [TimeM.ret_bind]
  have hperm := mergeSortByKey_perm (fun x => -(score x)) (a :: rest)
  have hsort := mergeSortByKey_sorted (fun x => -(score x)) (a :: rest)
  cases h : (mergeSortByKey (fun x => -(score x)) (a :: rest)).ret with
  | nil =>
    have hlen := hperm.length_eq
    simp [h] at hlen
  | cons m ms =>
    rw [h] at hperm hsort
    simp only [TimeM.ret_pure]
    intro x hx
    have hx' : x ∈ m :: ms := hperm.symm.subset hx
    rcases List.mem_cons.mp hx' with rfl | hms
    · exact le_rfl
    · rw [List.map_cons, List.pairwise_cons] at hsort
      have hneg := hsort.1 (-(score x)) (List.mem_map_of_mem hms)
      linarith

/-- If `x` has strictly higher `score` than every other element of `a :: rest`, then
`extractMaxSort` returns `x`. -/
theorem extractMaxSort_eq_unique_max {α : Type u} (score : α → ℝ) (a : α) (rest : List α)
    {x : α} (hx : x ∈ a :: rest) (hmax : ∀ y ∈ a :: rest, y ≠ x → score y < score x) :
    (extractMaxSort score a rest).ret.1 = x := by
  by_contra hne
  have hmem : (extractMaxSort score a rest).ret.1 ∈ a :: rest :=
    (extractMaxSort_perm score a rest).subset List.mem_cons_self
  have hlt := hmax _ hmem hne
  have hge := extractMaxSort_ge score a rest x hx
  linarith

/-- Time cost of `extractMaxSort` is at most `(rest.length + 1) * ⌈log₂ (rest.length + 1)⌉ +
(rest.length + 1)`. -/
theorem extractMaxSort_time_le {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    (extractMaxSort score a rest).time.time ≤
      (rest.length + 1) * Nat.clog 2 (rest.length + 1) + (rest.length + 1) := by
  unfold extractMaxSort
  have hle := mergeSortByKey_time_le (fun x => -(score x)) (a :: rest)
  simp only [List.length_cons] at hle
  cases h : (mergeSortByKey (fun x => -(score x)) (a :: rest)).ret with
  | nil =>
    simp only [TimeM.time_bind, h, TimeM.time_pure, add_zero]
    exact hle
  | cons x xs =>
    simp only [TimeM.time_bind, h, TimeM.time_pure, add_zero]
    exact hle

/-- Space cost of `extractMaxSort` is at most `2 * (rest.length + 1)`. -/
theorem extractMaxSort_space_le {α : Type u} (score : α → ℝ) (a : α) (rest : List α) :
    (extractMaxSort score a rest).time.space ≤ 2 * (rest.length + 1) := by
  unfold extractMaxSort
  have hsp : (mergeSortByKey (fun x => -(score x)) (a :: rest)).time.space =
      2 * (rest.length + 1) := by
    simp [mergeSortByKey_space]
  cases h : (mergeSortByKey (fun x => -(score x)) (a :: rest)).ret with
  | nil =>
    simp only [TimeM.time_bind, h, ResourceCost.add_space, TimeM.time_pure,
      ResourceCost.zero_space, Nat.max_zero]
    exact hsp.le
  | cons x xs =>
    simp only [TimeM.time_bind, h, ResourceCost.add_space, TimeM.time_pure,
      ResourceCost.zero_space, Nat.max_zero]
    exact hsp.le

/-! ### Shared State Invariant for Algorithm 2 Loops -/

private structure NNStateInv {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (w : Worker V) (allJobs : List (Job V ι)) (k : ℕ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev rem : List (Job V ι)) : Prop where
  sub_chosen : ∀ j ∈ chosenRev, j ∈ allJobs
  sub_rem : ∀ j ∈ rem, j ∈ allJobs
  feas : IsWorkerFeasible G T w chosenRev.reverse
  earn : earned = listEarnedUtility chosenRev.reverse
  len : chosenRev.length + rem.length ≤ k
  bud : workerTravelCost G w chosenRev.reverse + remBudget = w.budget
  state_nil : chosenRev = [] → curPoi = w.startPoi ∧ curTime = w.startTime
  state_cons : ∀ (hne : chosenRev ≠ []),
    curPoi = (chosenRev.reverse.getLast (by simpa using hne)).poi ∧
    curTime = (chosenRev.reverse.getLast (by simpa using hne)).finishTime

private theorem nnStateInv_step_accept {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} (hT : ∀ a b : V, 0 ≤ T a b) {w : Worker V}
    {allJobs : List (Job V ι)} {k : ℕ}
    {curPoi : V} {curTime remBudget earned : ℝ} {chosenRev rem : List (Job V ι)}
    (hinv : NNStateInv G T w allJobs k curPoi curTime remBudget earned chosenRev rem)
    {jMax : Job V ι} {rem' : List (Job V ι)}
    (hperm : List.Perm (jMax :: rem') rem)
    (htemp : curTime + T curPoi jMax.poi ≤ jMax.startTime)
    (hend : jMax.finishTime ≤ w.endTime)
    (hbud : travelCost G curPoi jMax.poi ≤ remBudget) :
    NNStateInv G T w allJobs k jMax.poi jMax.finishTime
      (remBudget - travelCost G curPoi jMax.poi) (earned + jMax.utility)
      (jMax :: chosenRev) rem' := by
  have hjmem : jMax ∈ allJobs := hinv.sub_rem jMax (hperm.subset List.mem_cons_self)
  have hsub_rem' : ∀ j ∈ rem', j ∈ allJobs := fun j hj =>
    hinv.sub_rem j (hperm.subset (List.mem_cons_of_mem jMax hj))
  have hlen_perm : rem'.length + 1 = rem.length := by
    have h := hperm.length_eq
    simp only [List.length_cons] at h
    exact h
  have hfeas' : IsWorkerFeasible G T w (jMax :: chosenRev).reverse := by
    cases chosenRev with
    | nil =>
      obtain ⟨hpoi, htm⟩ := hinv.state_nil rfl
      have hbud0 : remBudget = w.budget := by
        simpa [workerTravelCost_nil] using hinv.bud
      rw [List.reverse_cons, List.reverse_nil, List.nil_append]
      exact isWorkerFeasible_singleton (hpoi ▸ htm ▸ htemp) hend (hpoi ▸ hbud0 ▸ hbud)
    | cons a tail =>
      have hne : a :: tail ≠ [] := List.cons_ne_nil _ _
      have hrev_ne : (a :: tail).reverse ≠ [] := by simp
      obtain ⟨hpoi, htm⟩ := hinv.state_cons hne
      rw [List.reverse_cons]
      refine isWorkerFeasible_append_singleton hT hrev_ne hinv.feas jMax ?_ hend ?_
      · rw [← hpoi, ← htm]
        exact htemp
      · rw [← hpoi]
        linarith [hinv.bud]
  have hbud' : workerTravelCost G w (jMax :: chosenRev).reverse +
      (remBudget - travelCost G curPoi jMax.poi) = w.budget := by
    cases chosenRev with
    | nil =>
      obtain ⟨hpoi, _⟩ := hinv.state_nil rfl
      have hbud0 : remBudget = w.budget := by
        simpa [workerTravelCost_nil] using hinv.bud
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, workerTravelCost_cons,
        sequenceTravelCost_singleton, add_zero, hpoi]
      linarith
    | cons a tail =>
      have hne : a :: tail ≠ [] := List.cons_ne_nil _ _
      have hrev_ne : (a :: tail).reverse ≠ [] := by simp
      obtain ⟨hpoi, _⟩ := hinv.state_cons hne
      rw [List.reverse_cons]
      cases hcr : (a :: tail).reverse with
      | nil => exact absurd hcr hrev_ne
      | cons x xs =>
        have hseq := sequenceTravelCost_append_singleton G (x :: xs) (List.cons_ne_nil x xs) jMax
        simp only [List.cons_append, workerTravelCost_cons] at hseq ⊢
        rw [hseq]
        have hlast : (x :: xs).getLast (List.cons_ne_nil x xs) =
            (a :: tail).reverse.getLast hrev_ne := by simp [hcr]
        rw [hlast, ← hpoi]
        have hbud_eq : travelCost G w.startPoi x.poi + sequenceTravelCost G (x :: xs) +
            remBudget = w.budget := by
          simpa [hcr, workerTravelCost_cons] using hinv.bud
        linarith
  refine ⟨?_, hsub_rem', hfeas', ?_, ?_, hbud', ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hjmem
    · exact hinv.sub_chosen j hj'
  · rw [List.reverse_cons, listEarnedUtility_append_singleton, hinv.earn]
  · simp only [List.length_cons]
    have := hinv.len
    omega
  · intro h; exact absurd h (List.cons_ne_nil _ _)
  · intro _
    have hlast : ((jMax :: chosenRev).reverse.getLast
        (by simp : (jMax :: chosenRev).reverse ≠ [])) = jMax := by
      simp [List.reverse_cons]
    exact ⟨by rw [hlast], by rw [hlast]⟩

private theorem nnStateInv_step_reject {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {w : Worker V} {allJobs : List (Job V ι)} {k : ℕ}
    {curPoi : V} {curTime remBudget earned : ℝ} {chosenRev rem : List (Job V ι)}
    (hinv : NNStateInv G T w allJobs k curPoi curTime remBudget earned chosenRev rem)
    {jMax : Job V ι} {rem' : List (Job V ι)}
    (hperm : List.Perm (jMax :: rem') rem) :
    NNStateInv G T w allJobs k curPoi curTime remBudget earned chosenRev rem' := by
  have hlen_perm : rem'.length + 1 = rem.length := by
    have h := hperm.length_eq
    simp only [List.length_cons] at h
    exact h
  exact ⟨hinv.sub_chosen,
    fun j hj => hinv.sub_rem j (hperm.subset (List.mem_cons_of_mem jMax hj)),
    hinv.feas, hinv.earn, by have := hinv.len; omega, hinv.bud, hinv.state_nil, hinv.state_cons⟩

/-! ### Algorithm 2 Variant A: Linear-Scan Priority Selection (`nnSelect`) -/

/-- Lines 7–16 of Algorithm 2 (`main.tex:279-293`) with linear-scan priority maximization:
extracts POIs, computes Eq. (3) priorities for all remaining jobs, selects the highest-priority
job in linear time, checks temporal, working-interval (`w^f`), and budget feasibility, and either
accepts or removes it. Returns `(chosenRev, earned, iters)`. -/
noncomputable def nnLoop {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι)) :
    List (Job V ι) → TimeM ResourceCost (List (Job V ι) × ℝ × ℕ)
  | [] => do
      charge 1 (chosenRev.length + 4)
      return (chosenRev, earned, 0)
  | a :: rest => by
      classical
      exact if 0 < remBudget ∧ ∃ j ∈ a :: rest, curTime ≤ j.startTime then
        let p := extractMaxCons (jobPriority G T curPoi) a rest
        let jMax := p.1
        let rem' := p.2
        do
          charge (3 * (a :: rest).length + 1)
            (chosenRev.length + 3 * (a :: rest).length + 4)
          if curTime + T curPoi jMax.poi ≤ jMax.startTime ∧
              jMax.finishTime ≤ wEnd ∧
              travelCost G curPoi jMax.poi ≤ remBudget then
            let res ← nnLoop G T k wEnd jMax.poi jMax.finishTime
              (remBudget - travelCost G curPoi jMax.poi)
              (earned + jMax.utility) (jMax :: chosenRev) rem'
            return (res.1, res.2.1, res.2.2 + 1)
          else
            let res ← nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev rem'
            return (res.1, res.2.1, res.2.2 + 1)
      else do
        charge 1 (chosenRev.length + (a :: rest).length + 4)
        return (chosenRev, earned, 0)
termination_by rem => rem.length
decreasing_by
  all_goals
    simp only [extractMaxCons_snd_length, List.length_cons]
    omega

/-- Algorithm 2 (`Algo:2`, `main.tex:269-310`) with linear-scan max-priority selection. -/
noncomputable def nnSelect {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    TimeM ResourceCost (List (Job V ι) × ℝ) := do
  charge 5 4
  let filtered ← bfsFilterStart inst.worker.startTime inst.jobs
  let res ← nnLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered
  charge res.1.length (2 * inst.jobs.length + 4)
  return (res.1.reverse, res.2.1)

/-- Number of `while`-loop iterations executed by `nnSelect`. -/
noncomputable def nnIters {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) : ℕ :=
  let filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  (nnLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered).ret.2.2

/-- Exact loop bounds for `nnLoop`: iterations `≤ rem.length`, time `≤ iters * (3 * rem.length + 1)
+ 1`, and space `≤ 4 * k + 4`. -/
theorem nnLoop_bounds {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev rem : List (Job V ι))
    (hlen : chosenRev.length + rem.length ≤ k) :
    let m := nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev rem
    m.ret.2.2 ≤ rem.length ∧
      m.time.time ≤ m.ret.2.2 * (3 * rem.length + 1) + 1 ∧
      m.time.space ≤ 4 * k + 4 := by
  suffices ∀ n (rem : List (Job V ι)), rem.length ≤ n →
      ∀ curPoi curTime remBudget earned chosenRev,
        chosenRev.length + rem.length ≤ k →
        let m := nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev rem
        m.ret.2.2 ≤ rem.length ∧
          m.time.time ≤ m.ret.2.2 * (3 * rem.length + 1) + 1 ∧
          m.time.space ≤ 4 * k + 4 from
    this rem.length rem le_rfl curPoi curTime remBudget earned chosenRev hlen
  intro n
  induction n with
  | zero =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hlen
    cases rem with
    | nil =>
      unfold nnLoop
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
        time_charge_time, TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
        time_charge_space, ResourceCost.zero_space, Nat.max_zero, List.length_nil]
      omega
    | cons _ _ => simp at hrem
  | succ n ih =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hlen
    cases rem with
    | nil =>
      unfold nnLoop
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
        time_charge_time, TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
        time_charge_space, ResourceCost.zero_space, Nat.max_zero, List.length_nil]
      omega
    | cons a rest =>
      classical
      unfold nnLoop
      split_ifs with hguard
      · dsimp only
        have hrem'_len : (extractMaxCons (jobPriority G T curPoi) a rest).2.length = rest.length :=
          extractMaxCons_snd_length _ a rest
        simp only [TimeM.ret_bind, TimeM.time_bind, ResourceCost.add_time, time_charge_time,
          ResourceCost.add_space, time_charge_space]
        split_ifs with hfeas
        · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
            TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
            ResourceCost.zero_space, Nat.max_zero]
          have hrec := ih (extractMaxCons (jobPriority G T curPoi) a rest).2
            (by rw [hrem'_len]; simp only [List.length_cons] at hrem; omega)
            (extractMaxCons (jobPriority G T curPoi) a rest).1.poi
            (extractMaxCons (jobPriority G T curPoi) a rest).1.finishTime
            (remBudget - travelCost G curPoi
              (extractMaxCons (jobPriority G T curPoi) a rest).1.poi)
            (earned + (extractMaxCons (jobPriority G T curPoi) a rest).1.utility)
            ((extractMaxCons (jobPriority G T curPoi) a rest).1 :: chosenRev)
            (by simp only [List.length_cons, hrem'_len] at hlen ⊢; omega)
          rcases hrec with ⟨hit, htm, hsp⟩
          rw [hrem'_len] at hit htm
          set q := (nnLoop G T k wEnd
            (extractMaxCons (jobPriority G T curPoi) a rest).1.poi
            (extractMaxCons (jobPriority G T curPoi) a rest).1.finishTime
            (remBudget - travelCost G curPoi
              (extractMaxCons (jobPriority G T curPoi) a rest).1.poi)
            (earned + (extractMaxCons (jobPriority G T curPoi) a rest).1.utility)
            ((extractMaxCons (jobPriority G T curPoi) a rest).1 :: chosenRev)
            (extractMaxCons (jobPriority G T curPoi) a rest).2).ret.2.2
          have hmono := Nat.mul_le_mul_left q
            (show 3 * rest.length + 1 ≤ 3 * (a :: rest).length + 1 by
              simp only [List.length_cons]; omega)
          have hdist : (q + 1) * (3 * (a :: rest).length + 1) =
              q * (3 * (a :: rest).length + 1) + (3 * (a :: rest).length + 1) := by
            rw [Nat.add_mul, one_mul]
          refine ⟨by simp only [List.length_cons]; omega, by omega, max_le (by omega) hsp⟩
        · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
            TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
            ResourceCost.zero_space, Nat.max_zero]
          have hrec := ih (extractMaxCons (jobPriority G T curPoi) a rest).2
            (by rw [hrem'_len]; simp only [List.length_cons] at hrem; omega)
            curPoi curTime remBudget earned chosenRev
            (by simp only [List.length_cons, hrem'_len] at hlen ⊢; omega)
          rcases hrec with ⟨hit, htm, hsp⟩
          rw [hrem'_len] at hit htm
          set q := (nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev
            (extractMaxCons (jobPriority G T curPoi) a rest).2).ret.2.2
          have hmono := Nat.mul_le_mul_left q
            (show 3 * rest.length + 1 ≤ 3 * (a :: rest).length + 1 by
              simp only [List.length_cons]; omega)
          have hdist : (q + 1) * (3 * (a :: rest).length + 1) =
              q * (3 * (a :: rest).length + 1) + (3 * (a :: rest).length + 1) := by
            rw [Nat.add_mul, one_mul]
          refine ⟨by simp only [List.length_cons]; omega, by omega, max_le (by omega) hsp⟩
      · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
          time_charge_time, TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
          time_charge_space, ResourceCost.zero_space, Nat.max_zero]
        omega

private theorem nnLoop_invariant {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (hT : ∀ a b : V, 0 ≤ T a b) (w : Worker V)
    (allJobs : List (Job V ι)) (k : ℕ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev rem : List (Job V ι))
    (hinv : NNStateInv G T w allJobs k curPoi curTime remBudget earned chosenRev rem) :
    let res := (nnLoop G T k w.endTime curPoi curTime remBudget earned chosenRev rem).ret
    (∀ j ∈ res.1.reverse, j ∈ allJobs) ∧
      IsWorkerFeasible G T w res.1.reverse ∧
      res.2.1 = listEarnedUtility res.1.reverse ∧
      res.1.length ≤ k := by
  suffices ∀ n (rem : List (Job V ι)), rem.length ≤ n →
      ∀ curPoi curTime remBudget earned chosenRev,
        NNStateInv G T w allJobs k curPoi curTime remBudget earned chosenRev rem →
        let res := (nnLoop G T k w.endTime curPoi curTime remBudget earned chosenRev rem).ret
        (∀ j ∈ res.1.reverse, j ∈ allJobs) ∧
          IsWorkerFeasible G T w res.1.reverse ∧
          res.2.1 = listEarnedUtility res.1.reverse ∧
          res.1.length ≤ k from
    this rem.length rem le_rfl curPoi curTime remBudget earned chosenRev hinv
  intro n
  induction n with
  | zero =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hinv
    cases rem with
    | nil =>
      unfold nnLoop
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨fun j hj => hinv.sub_chosen j (List.mem_reverse.mp hj), hinv.feas, hinv.earn,
        by have := hinv.len; omega⟩
    | cons _ _ => simp at hrem
  | succ n ih =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hinv
    cases rem with
    | nil =>
      unfold nnLoop
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨fun j hj => hinv.sub_chosen j (List.mem_reverse.mp hj), hinv.feas, hinv.earn,
        by have := hinv.len; omega⟩
    | cons a rest =>
      classical
      unfold nnLoop
      split_ifs with hguard
      · dsimp only
        have hperm := extractMaxCons_perm (jobPriority G T curPoi) a rest
        have hrem'_len : (extractMaxCons (jobPriority G T curPoi) a rest).2.length = rest.length :=
          extractMaxCons_snd_length _ a rest
        simp only [TimeM.ret_bind]
        split_ifs with hfeas
        · have hinv' := nnStateInv_step_accept hT hinv hperm hfeas.1 hfeas.2.1 hfeas.2.2
          simpa only [TimeM.ret_bind, TimeM.ret_pure] using
            ih _ (by rw [hrem'_len]; simp only [List.length_cons] at hrem; omega) _ _ _ _ _ hinv'
        · have hinv' := nnStateInv_step_reject hinv hperm
          simpa only [TimeM.ret_bind, TimeM.ret_pure] using
            ih _ (by rw [hrem'_len]; simp only [List.length_cons] at hrem; omega) _ _ _ _ _ hinv'
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        exact ⟨fun j hj => hinv.sub_chosen j (List.mem_reverse.mp hj), hinv.feas, hinv.earn,
          by have := hinv.len; omega⟩

/-- Correctness of Algorithm 2 (`nnSelect`): returns a worker-feasible subset of `inst.jobs` with
utility equal to `listEarnedUtility`. -/
theorem nnSelect_correct {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (∀ j ∈ (nnSelect inst).ret.1, j ∈ inst.jobs) ∧
      IsWorkerFeasible inst.network inst.travelTime inst.worker (nnSelect inst).ret.1 ∧
      (nnSelect inst).ret.2 = listEarnedUtility (nnSelect inst).ret.1 ∧
      (nnSelect inst).ret.1.length ≤ inst.jobs.length := by
  unfold nnSelect
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  have hinv0 : NNStateInv inst.network inst.travelTime inst.worker inst.jobs inst.jobs.length
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered :=
    ⟨by simp, fun j hj => (bfsFilterStart_sublist inst.worker.startTime inst.jobs).subset hj,
      isWorkerFeasible_nil inst.network inst.travelTime inst.worker, by simp,
      by simp [filtered, bfsFilterStart_length_le],
      by simp [workerTravelCost_nil], fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  have hinv := nnLoop_invariant inst.network inst.travelTime inst.travelTime_nonneg inst.worker
    inst.jobs inst.jobs.length inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 []
    filtered hinv0
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, by simpa only [List.length_reverse] using hinv.2.2.2⟩

/-- Algorithm 2 (`nnSelect`) produces a Section 2 feasible job sequence. -/
theorem nnSelect_feasible {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    IsFeasibleSequence inst.network inst.travelTime inst.worker.budget (nnSelect inst).ret.1 :=
  (nnSelect_correct inst).2.1.to_isFeasibleSequence

/-- The iteration count of `nnSelect` is at most `inst.jobs.length`. -/
theorem nnIters_le_length {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    nnIters inst ≤ inst.jobs.length := by
  unfold nnIters
  dsimp only
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  have hflen : filtered.length ≤ inst.jobs.length :=
    bfsFilterStart_length_le inst.worker.startTime inst.jobs
  have hb := (nnLoop_bounds inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered
    (by simp [hflen])).1
  omega

/-- Exact time bound for `nnSelect` in terms of `k = inst.jobs.length` and `m = nnIters inst`. -/
theorem nnSelect_time_le {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (nnSelect inst).time.time ≤
      2 * inst.jobs.length + nnIters inst * (3 * inst.jobs.length + 1) + 7 := by
  unfold nnSelect nnIters
  dsimp only
  simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time, bfsFilterStart_time,
    TimeM.time_pure, ResourceCost.zero_time]
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  have hflen : filtered.length ≤ inst.jobs.length :=
    bfsFilterStart_length_le inst.worker.startTime inst.jobs
  have hb := (nnLoop_bounds inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered
    (by simp [hflen])).2.1
  have hlen : (nnLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered).ret.1.length ≤
      inst.jobs.length := by
    have hc := (nnSelect_correct inst).2.2.2
    unfold nnSelect at hc
    simpa only [TimeM.ret_bind, TimeM.ret_pure, List.length_reverse] using hc
  have hmono := Nat.mul_le_mul_left
    (nnLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered).ret.2.2
    (show 3 * filtered.length + 1 ≤ 3 * inst.jobs.length + 1 by omega)
  omega

/-- Exact auxiliary space bound for `nnSelect`: at most `4 * k + 4`. -/
theorem nnSelect_space_le {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (nnSelect inst).time.space ≤ 4 * inst.jobs.length + 4 := by
  unfold nnSelect
  simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space, bfsFilterStart_space,
    TimeM.time_pure, ResourceCost.zero_space, Nat.max_zero]
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  have hflen : filtered.length ≤ inst.jobs.length :=
    bfsFilterStart_length_le inst.worker.startTime inst.jobs
  have hsp := (nnLoop_bounds inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered
    (by simp [hflen])).2.2
  exact max_le (by omega) (max_le (by omega) (max_le hsp (by omega)))

/-- One accepted iteration of `nnLoop` adds `3 * (a :: rest).length + 1` to the recursive time. -/
theorem nnLoop_cons_accept_time {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι))
    (a : Job V ι) (rest : List (Job V ι))
    (hguard : 0 < remBudget ∧ ∃ j ∈ a :: rest, curTime ≤ j.startTime)
    (hfeas : let jMax := (extractMaxCons (jobPriority G T curPoi) a rest).1
      curTime + T curPoi jMax.poi ≤ jMax.startTime ∧
        jMax.finishTime ≤ wEnd ∧
        travelCost G curPoi jMax.poi ≤ remBudget) :
    let p := extractMaxCons (jobPriority G T curPoi) a rest
    (nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev (a :: rest)).time.time =
      3 * (a :: rest).length + 1 +
        (nnLoop G T k wEnd p.1.poi p.1.finishTime
          (remBudget - travelCost G curPoi p.1.poi)
          (earned + p.1.utility) (p.1 :: chosenRev) p.2).time.time := by
  classical
  dsimp only
  conv_lhs => unfold nnLoop
  split_ifs
  dsimp only
  simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time]
  split_ifs with h2
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  · exact absurd hfeas h2

/-- The total time of `nnSelect` is at least the time spent in its main `nnLoop`. -/
theorem nnLoop_time_le_nnSelect {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (nnLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 []
      (bfsFilterStart inst.worker.startTime inst.jobs).ret).time.time ≤
      (nnSelect inst).time.time := by
  unfold nnSelect
  simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time, bfsFilterStart_time,
    TimeM.time_pure, ResourceCost.zero_time]
  omega

/-- Return-value characterization of `nnSelect` in terms of `nnLoop`. -/
theorem nnSelect_ret_eq {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    let res := (nnLoop inst.network inst.travelTime inst.jobs.length inst.worker.endTime
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 []
      (bfsFilterStart inst.worker.startTime inst.jobs).ret).ret
    (nnSelect inst).ret = (res.1.reverse, res.2.1) := by
  unfold nnSelect
  simp only [TimeM.ret_bind, TimeM.ret_pure]

/-- Empty-list return value of `nnLoop`. -/
@[simp]
theorem nnLoop_ret_nil {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι)) :
    (nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev []).ret =
      (chosenRev, earned, 0) := by
  unfold nnLoop
  simp

/-- Return value of `nnLoop` when the `while` guard fails. -/
theorem nnLoop_ret_stop {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι))
    (a : Job V ι) (rest : List (Job V ι))
    (hstop : ¬ (0 < remBudget ∧ ∃ j ∈ a :: rest, curTime ≤ j.startTime)) :
    (nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev (a :: rest)).ret =
      (chosenRev, earned, 0) := by
  classical
  unfold nnLoop
  split_ifs
  simp

/-- Return value of `nnLoop` on one accepted step. -/
theorem nnLoop_ret_cons_accept {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι))
    (a : Job V ι) (rest : List (Job V ι))
    (hguard : 0 < remBudget ∧ ∃ j ∈ a :: rest, curTime ≤ j.startTime)
    (hfeas : let jMax := (extractMaxCons (jobPriority G T curPoi) a rest).1
      curTime + T curPoi jMax.poi ≤ jMax.startTime ∧
        jMax.finishTime ≤ wEnd ∧
        travelCost G curPoi jMax.poi ≤ remBudget) :
    let p := extractMaxCons (jobPriority G T curPoi) a rest
    let res := (nnLoop G T k wEnd p.1.poi p.1.finishTime
      (remBudget - travelCost G curPoi p.1.poi)
      (earned + p.1.utility) (p.1 :: chosenRev) p.2).ret
    (nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev (a :: rest)).ret =
      (res.1, res.2.1, res.2.2 + 1) := by
  classical
  dsimp only
  conv_lhs => unfold nnLoop
  split_ifs
  dsimp only
  simp only [TimeM.ret_bind]
  split_ifs with h2
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
  · exact absurd hfeas h2

/-- Return value of `nnLoop` on one rejected step. -/
theorem nnLoop_ret_cons_reject {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι))
    (a : Job V ι) (rest : List (Job V ι))
    (hguard : 0 < remBudget ∧ ∃ j ∈ a :: rest, curTime ≤ j.startTime)
    (hinfeas : let jMax := (extractMaxCons (jobPriority G T curPoi) a rest).1
      ¬ (curTime + T curPoi jMax.poi ≤ jMax.startTime ∧
        jMax.finishTime ≤ wEnd ∧
        travelCost G curPoi jMax.poi ≤ remBudget)) :
    let p := extractMaxCons (jobPriority G T curPoi) a rest
    let res := (nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev p.2).ret
    (nnLoop G T k wEnd curPoi curTime remBudget earned chosenRev (a :: rest)).ret =
      (res.1, res.2.1, res.2.2 + 1) := by
  classical
  dsimp only
  conv_lhs => unfold nnLoop
  split_ifs
  dsimp only
  simp only [TimeM.ret_bind]
  split_ifs with h2
  · exact absurd h2 hinfeas
  · simp only [TimeM.ret_bind, TimeM.ret_pure]

/-! ### Algorithm 2 Variant B: Sort-Based Priority Selection (`nnSelectSort`, `main.tex:312`) -/

/-- Lines 7–16 of Algorithm 2 (`main.tex:279-293, 312`) with sort-based priority selection
(`O(|J| log |J|)` per iteration via `mergeSortByKey`), enforcing temporal, working-interval
(`w^f`), and budget feasibility. -/
noncomputable def nnLoopSort {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι)) :
    List (Job V ι) → TimeM ResourceCost (List (Job V ι) × ℝ × ℕ)
  | [] => do
      charge 1 (chosenRev.length + 4)
      return (chosenRev, earned, 0)
  | a :: rest => by
      classical
      exact if 0 < remBudget ∧ ∃ j ∈ a :: rest, curTime ≤ j.startTime then
        let m := extractMaxSort (jobPriority G T curPoi) a rest
        let jMax := m.ret.1
        let rem' := m.ret.2
        do
          charge (2 * (a :: rest).length + 1)
            (chosenRev.length + 3 * (a :: rest).length + 4)
          TimeM.tick m.time
          if curTime + T curPoi jMax.poi ≤ jMax.startTime ∧
              jMax.finishTime ≤ wEnd ∧
              travelCost G curPoi jMax.poi ≤ remBudget then
            let res ← nnLoopSort G T k wEnd jMax.poi jMax.finishTime
              (remBudget - travelCost G curPoi jMax.poi)
              (earned + jMax.utility) (jMax :: chosenRev) rem'
            return (res.1, res.2.1, res.2.2 + 1)
          else
            let res ← nnLoopSort G T k wEnd curPoi curTime remBudget earned chosenRev rem'
            return (res.1, res.2.1, res.2.2 + 1)
      else do
        charge 1 (chosenRev.length + (a :: rest).length + 4)
        return (chosenRev, earned, 0)
termination_by rem => rem.length
decreasing_by
  all_goals
    simp only [extractMaxSort_snd_length, List.length_cons]
    omega

/-- Algorithm 2 (`Algo:2`, `main.tex:269-310, 312`) with `O(k log k)` sort-based priority
selection per iteration. -/
noncomputable def nnSelectSort {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    TimeM ResourceCost (List (Job V ι) × ℝ) := do
  charge 5 4
  let filtered ← bfsFilterStart inst.worker.startTime inst.jobs
  let res ← nnLoopSort inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered
  charge res.1.length (2 * inst.jobs.length + 4)
  return (res.1.reverse, res.2.1)

/-- Number of `while`-loop iterations executed by `nnSelectSort`. -/
noncomputable def nnItersSort {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) : ℕ :=
  let filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  (nnLoopSort inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered).ret.2.2

/-- Exact loop bounds for `nnLoopSort`: iterations `≤ rem.length`, time
`≤ iters * (3 * rem.length + rem.length * ⌈log₂ rem.length⌉ + 1) + 1`, and space `≤ 4 * k + 4`. -/
theorem nnLoopSort_bounds {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev rem : List (Job V ι))
    (hlen : chosenRev.length + rem.length ≤ k) :
    let m := nnLoopSort G T k wEnd curPoi curTime remBudget earned chosenRev rem
    m.ret.2.2 ≤ rem.length ∧
      m.time.time ≤
        m.ret.2.2 * (3 * rem.length + rem.length * Nat.clog 2 rem.length + 1) + 1 ∧
      m.time.space ≤ 4 * k + 4 := by
  suffices ∀ n (rem : List (Job V ι)), rem.length ≤ n →
      ∀ curPoi curTime remBudget earned chosenRev,
        chosenRev.length + rem.length ≤ k →
        let m := nnLoopSort G T k wEnd curPoi curTime remBudget earned chosenRev rem
        m.ret.2.2 ≤ rem.length ∧
          m.time.time ≤
            m.ret.2.2 * (3 * rem.length + rem.length * Nat.clog 2 rem.length + 1) + 1 ∧
          m.time.space ≤ 4 * k + 4 from
    this rem.length rem le_rfl curPoi curTime remBudget earned chosenRev hlen
  intro n
  induction n with
  | zero =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hlen
    cases rem with
    | nil =>
      unfold nnLoopSort
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
        time_charge_time, TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
        time_charge_space, ResourceCost.zero_space, Nat.max_zero, List.length_nil]
      omega
    | cons _ _ => simp at hrem
  | succ n ih =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hlen
    cases rem with
    | nil =>
      unfold nnLoopSort
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
        time_charge_time, TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
        time_charge_space, ResourceCost.zero_space, Nat.max_zero, List.length_nil]
      omega
    | cons a rest =>
      classical
      unfold nnLoopSort
      split_ifs with hguard
      · dsimp only
        have hrem'_len : (extractMaxSort (jobPriority G T curPoi) a rest).ret.2.length =
            rest.length := extractMaxSort_snd_length _ a rest
        have hsort_t := extractMaxSort_time_le (jobPriority G T curPoi) a rest
        have hsort_s := extractMaxSort_space_le (jobPriority G T curPoi) a rest
        have hclog_mono : rest.length * Nat.clog 2 rest.length ≤
            (rest.length + 1) * Nat.clog 2 (rest.length + 1) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.clog_monotone 2 (Nat.le_succ _))
        simp only [TimeM.ret_bind, TimeM.time_bind, ResourceCost.add_time, time_charge_time,
          TimeM.time_tick, ResourceCost.add_space, time_charge_space]
        split_ifs with hfeas
        · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
            TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
            ResourceCost.zero_space, Nat.max_zero]
          have hrec := ih (extractMaxSort (jobPriority G T curPoi) a rest).ret.2
            (by rw [hrem'_len]; simp only [List.length_cons] at hrem; omega)
            (extractMaxSort (jobPriority G T curPoi) a rest).ret.1.poi
            (extractMaxSort (jobPriority G T curPoi) a rest).ret.1.finishTime
            (remBudget - travelCost G curPoi
              (extractMaxSort (jobPriority G T curPoi) a rest).ret.1.poi)
            (earned + (extractMaxSort (jobPriority G T curPoi) a rest).ret.1.utility)
            ((extractMaxSort (jobPriority G T curPoi) a rest).ret.1 :: chosenRev)
            (by simp only [List.length_cons, hrem'_len] at hlen ⊢; omega)
          rcases hrec with ⟨hit, htm, hsp⟩
          rw [hrem'_len] at hit htm
          set q := (nnLoopSort G T k wEnd
            (extractMaxSort (jobPriority G T curPoi) a rest).ret.1.poi
            (extractMaxSort (jobPriority G T curPoi) a rest).ret.1.finishTime
            (remBudget - travelCost G curPoi
              (extractMaxSort (jobPriority G T curPoi) a rest).ret.1.poi)
            (earned + (extractMaxSort (jobPriority G T curPoi) a rest).ret.1.utility)
            ((extractMaxSort (jobPriority G T curPoi) a rest).ret.1 :: chosenRev)
            (extractMaxSort (jobPriority G T curPoi) a rest).ret.2).ret.2.2
          set wStep :=
            3 * (a :: rest).length + (a :: rest).length * Nat.clog 2 (a :: rest).length + 1
          have hmono := Nat.mul_le_mul_left q
            (show 3 * rest.length + rest.length * Nat.clog 2 rest.length + 1 ≤ wStep by
              simp only [wStep, List.length_cons]; omega)
          have hdist : (q + 1) * wStep = q * wStep + wStep := by
            rw [Nat.add_mul, one_mul]
          refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
          · simp only [wStep, List.length_cons] at hdist hmono ⊢
            omega
          · simp only [List.length_cons] at hlen ⊢
            exact max_le (by omega) (max_le (by omega) hsp)
        · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
            TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
            ResourceCost.zero_space, Nat.max_zero]
          have hrec := ih (extractMaxSort (jobPriority G T curPoi) a rest).ret.2
            (by rw [hrem'_len]; simp only [List.length_cons] at hrem; omega)
            curPoi curTime remBudget earned chosenRev
            (by simp only [List.length_cons, hrem'_len] at hlen ⊢; omega)
          rcases hrec with ⟨hit, htm, hsp⟩
          rw [hrem'_len] at hit htm
          set q := (nnLoopSort G T k wEnd curPoi curTime remBudget earned chosenRev
            (extractMaxSort (jobPriority G T curPoi) a rest).ret.2).ret.2.2
          set wStep :=
            3 * (a :: rest).length + (a :: rest).length * Nat.clog 2 (a :: rest).length + 1
          have hmono := Nat.mul_le_mul_left q
            (show 3 * rest.length + rest.length * Nat.clog 2 rest.length + 1 ≤ wStep by
              simp only [wStep, List.length_cons]; omega)
          have hdist : (q + 1) * wStep = q * wStep + wStep := by
            rw [Nat.add_mul, one_mul]
          refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
          · simp only [wStep, List.length_cons] at hdist hmono ⊢
            omega
          · simp only [List.length_cons] at hlen ⊢
            exact max_le (by omega) (max_le (by omega) hsp)
      · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, ResourceCost.add_time,
          time_charge_time, TimeM.time_pure, ResourceCost.zero_time, ResourceCost.add_space,
          time_charge_space, ResourceCost.zero_space, Nat.max_zero]
        omega

private theorem nnLoopSort_invariant {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (hT : ∀ a b : V, 0 ≤ T a b) (w : Worker V)
    (allJobs : List (Job V ι)) (k : ℕ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev rem : List (Job V ι))
    (hinv : NNStateInv G T w allJobs k curPoi curTime remBudget earned chosenRev rem) :
    let res := (nnLoopSort G T k w.endTime curPoi curTime remBudget earned chosenRev rem).ret
    (∀ j ∈ res.1.reverse, j ∈ allJobs) ∧
      IsWorkerFeasible G T w res.1.reverse ∧
      res.2.1 = listEarnedUtility res.1.reverse ∧
      res.1.length ≤ k := by
  suffices ∀ n (rem : List (Job V ι)), rem.length ≤ n →
      ∀ curPoi curTime remBudget earned chosenRev,
        NNStateInv G T w allJobs k curPoi curTime remBudget earned chosenRev rem →
        let res := (nnLoopSort G T k w.endTime curPoi curTime remBudget earned chosenRev rem).ret
        (∀ j ∈ res.1.reverse, j ∈ allJobs) ∧
          IsWorkerFeasible G T w res.1.reverse ∧
          res.2.1 = listEarnedUtility res.1.reverse ∧
          res.1.length ≤ k from
    this rem.length rem le_rfl curPoi curTime remBudget earned chosenRev hinv
  intro n
  induction n with
  | zero =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hinv
    cases rem with
    | nil =>
      unfold nnLoopSort
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨fun j hj => hinv.sub_chosen j (List.mem_reverse.mp hj), hinv.feas, hinv.earn,
        by have := hinv.len; omega⟩
    | cons _ _ => simp at hrem
  | succ n ih =>
    intro rem hrem curPoi curTime remBudget earned chosenRev hinv
    cases rem with
    | nil =>
      unfold nnLoopSort
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨fun j hj => hinv.sub_chosen j (List.mem_reverse.mp hj), hinv.feas, hinv.earn,
        by have := hinv.len; omega⟩
    | cons a rest =>
      classical
      unfold nnLoopSort
      split_ifs with hguard
      · dsimp only
        have hperm := extractMaxSort_perm (jobPriority G T curPoi) a rest
        have hrem'_len : (extractMaxSort (jobPriority G T curPoi) a rest).ret.2.length =
            rest.length := extractMaxSort_snd_length _ a rest
        simp only [TimeM.ret_bind]
        split_ifs with hfeas
        · have hinv' := nnStateInv_step_accept hT hinv hperm hfeas.1 hfeas.2.1 hfeas.2.2
          simpa only [TimeM.ret_bind, TimeM.ret_pure] using
            ih _ (by rw [hrem'_len]; simp only [List.length_cons] at hrem; omega) _ _ _ _ _ hinv'
        · have hinv' := nnStateInv_step_reject hinv hperm
          simpa only [TimeM.ret_bind, TimeM.ret_pure] using
            ih _ (by rw [hrem'_len]; simp only [List.length_cons] at hrem; omega) _ _ _ _ _ hinv'
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        exact ⟨fun j hj => hinv.sub_chosen j (List.mem_reverse.mp hj), hinv.feas, hinv.earn,
          by have := hinv.len; omega⟩

/-- Correctness of sort-based Algorithm 2 (`nnSelectSort`). -/
theorem nnSelectSort_correct {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (∀ j ∈ (nnSelectSort inst).ret.1, j ∈ inst.jobs) ∧
      IsWorkerFeasible inst.network inst.travelTime inst.worker (nnSelectSort inst).ret.1 ∧
      (nnSelectSort inst).ret.2 = listEarnedUtility (nnSelectSort inst).ret.1 ∧
      (nnSelectSort inst).ret.1.length ≤ inst.jobs.length := by
  unfold nnSelectSort
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  have hinv0 : NNStateInv inst.network inst.travelTime inst.worker inst.jobs inst.jobs.length
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered :=
    ⟨by simp, fun j hj => (bfsFilterStart_sublist inst.worker.startTime inst.jobs).subset hj,
      isWorkerFeasible_nil inst.network inst.travelTime inst.worker, by simp,
      by simp [filtered, bfsFilterStart_length_le],
      by simp [workerTravelCost_nil], fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  have hinv := nnLoopSort_invariant inst.network inst.travelTime inst.travelTime_nonneg inst.worker
    inst.jobs inst.jobs.length inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 []
    filtered hinv0
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, by simpa only [List.length_reverse] using hinv.2.2.2⟩

/-- Algorithm 2 (`nnSelectSort`) produces a Section 2 feasible job sequence. -/
theorem nnSelectSort_feasible {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    IsFeasibleSequence inst.network inst.travelTime inst.worker.budget (nnSelectSort inst).ret.1 :=
  (nnSelectSort_correct inst).2.1.to_isFeasibleSequence

/-- The iteration count of `nnSelectSort` is at most `inst.jobs.length`. -/
theorem nnItersSort_le_length {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    nnItersSort inst ≤ inst.jobs.length := by
  unfold nnItersSort
  dsimp only
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  have hflen : filtered.length ≤ inst.jobs.length :=
    bfsFilterStart_length_le inst.worker.startTime inst.jobs
  have hb := (nnLoopSort_bounds inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered
    (by simp [hflen])).1
  omega

/-- Exact time bound for `nnSelectSort` in terms of `k = inst.jobs.length` and
`m = nnItersSort inst`. -/
theorem nnSelectSort_time_le {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (nnSelectSort inst).time.time ≤
      2 * inst.jobs.length +
        nnItersSort inst *
          (3 * inst.jobs.length + inst.jobs.length * Nat.clog 2 inst.jobs.length + 1) + 7 := by
  unfold nnSelectSort nnItersSort
  dsimp only
  simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time, bfsFilterStart_time,
    TimeM.time_pure, ResourceCost.zero_time]
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  have hflen : filtered.length ≤ inst.jobs.length :=
    bfsFilterStart_length_le inst.worker.startTime inst.jobs
  have hb := (nnLoopSort_bounds inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered
    (by simp [hflen])).2.1
  have hlen : (nnLoopSort inst.network inst.travelTime inst.jobs.length inst.worker.endTime
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered).ret.1.length ≤
      inst.jobs.length := by
    have hc := (nnSelectSort_correct inst).2.2.2
    unfold nnSelectSort at hc
    simpa only [TimeM.ret_bind, TimeM.ret_pure, List.length_reverse] using hc
  have hclog : filtered.length * Nat.clog 2 filtered.length ≤
      inst.jobs.length * Nat.clog 2 inst.jobs.length :=
    Nat.mul_le_mul hflen (Nat.clog_monotone 2 hflen)
  have hmono := Nat.mul_le_mul_left
    (nnLoopSort inst.network inst.travelTime inst.jobs.length inst.worker.endTime
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered).ret.2.2
    (show 3 * filtered.length + filtered.length * Nat.clog 2 filtered.length + 1 ≤
      3 * inst.jobs.length + inst.jobs.length * Nat.clog 2 inst.jobs.length + 1 by omega)
  omega

/-- Exact auxiliary space bound for `nnSelectSort`: at most `4 * k + 4`. -/
theorem nnSelectSort_space_le {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (nnSelectSort inst).time.space ≤ 4 * inst.jobs.length + 4 := by
  unfold nnSelectSort
  simp only [TimeM.time_bind, ResourceCost.add_space, time_charge_space, bfsFilterStart_space,
    TimeM.time_pure, ResourceCost.zero_space, Nat.max_zero]
  set filtered := (bfsFilterStart inst.worker.startTime inst.jobs).ret
  have hflen : filtered.length ≤ inst.jobs.length :=
    bfsFilterStart_length_le inst.worker.startTime inst.jobs
  have hsp := (nnLoopSort_bounds inst.network inst.travelTime inst.jobs.length inst.worker.endTime
    inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 [] filtered
    (by simp [hflen])).2.2
  exact max_le (by omega) (max_le (by omega) (max_le hsp (by omega)))

/-- One accepted iteration of `nnLoopSort` adds at least `2 * (a :: rest).length + 1` to the
recursive time. -/
theorem nnLoopSort_cons_accept_time_ge {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (k : ℕ) (wEnd : ℝ)
    (curPoi : V) (curTime remBudget earned : ℝ) (chosenRev : List (Job V ι))
    (a : Job V ι) (rest : List (Job V ι))
    (hguard : 0 < remBudget ∧ ∃ j ∈ a :: rest, curTime ≤ j.startTime)
    (hfeas : let jMax := (extractMaxSort (jobPriority G T curPoi) a rest).ret.1
      curTime + T curPoi jMax.poi ≤ jMax.startTime ∧
        jMax.finishTime ≤ wEnd ∧
        travelCost G curPoi jMax.poi ≤ remBudget) :
    let p := (extractMaxSort (jobPriority G T curPoi) a rest).ret
    2 * (a :: rest).length + 1 +
        (nnLoopSort G T k wEnd p.1.poi p.1.finishTime
          (remBudget - travelCost G curPoi p.1.poi)
          (earned + p.1.utility) (p.1 :: chosenRev) p.2).time.time ≤
      (nnLoopSort G T k wEnd curPoi curTime remBudget earned chosenRev (a :: rest)).time.time := by
  classical
  dsimp only
  conv_rhs => unfold nnLoopSort
  split_ifs
  dsimp only
  simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time, TimeM.time_tick]
  split_ifs with h2
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    omega
  · exact absurd hfeas h2

/-- The total time of `nnSelectSort` is at least the time spent in its main `nnLoopSort`. -/
theorem nnLoopSort_time_le_nnSelectSort {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    (nnLoopSort inst.network inst.travelTime inst.jobs.length inst.worker.endTime
      inst.worker.startPoi inst.worker.startTime inst.worker.budget 0 []
      (bfsFilterStart inst.worker.startTime inst.jobs).ret).time.time ≤
      (nnSelectSort inst).time.time := by
  unfold nnSelectSort
  simp only [TimeM.time_bind, ResourceCost.add_time, time_charge_time, bfsFilterStart_time,
    TimeM.time_pure, ResourceCost.zero_time]
  omega

/-! ### Theorem 2 Space Complexity (Faithful `O(k)` Bound, `main.tex:314-316`) -/

/-- Theorem 2 (`Th:2`, `main.tex:314-316`), space-complexity half for `nnSelect`: Algorithm 2
uses `O(k)` auxiliary space. -/
theorem theorem2_nn_space_isBigO {V : Type u} {ι : Type v} :
    CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ))
      (fun inst : ProblemInstance V ι => inst.jobs.length)
      (fun inst : ProblemInstance V ι => (nnSelect inst).time.space) :=
  CostIsBigO.of_le_add_mul 4 4 fun inst => by
    have h := nnSelect_space_le inst
    omega

/-- Theorem 2 (`Th:2`, `main.tex:314-316`), space-complexity half for `nnSelectSort`: Algorithm 2
uses `O(k)` auxiliary space. -/
theorem theorem2_nnSort_space_isBigO {V : Type u} {ι : Type v} :
    CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ))
      (fun inst : ProblemInstance V ι => inst.jobs.length)
      (fun inst : ProblemInstance V ι => (nnSelectSort inst).time.space) :=
  CostIsBigO.of_le_add_mul 4 4 fun inst => by
    have h := nnSelectSort_space_le inst
    omega

/-! ### Sharp Repaired Running-Time Theorems for Algorithm 2 (`main.tex:312-316`) -/

/-- Repaired parameterized running-time bound for `nnSelect`: `O(k + m * k)` where `k` is the
number of jobs and `m = nnIters inst` is the number of `while`-loop iterations. -/
theorem theorem2_nn_time_isBigO_iter_mul_k {V : Type u} {ι : Type v} :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ => (p.1 : ℝ) + (p.2 : ℝ) * (p.1 : ℝ))
      (fun inst : ProblemInstance V ι => (inst.jobs.length, nnIters inst))
      (fun inst : ProblemInstance V ι => (nnSelect inst).time.time) := by
  refine CostIsBigO.of_le_nat (F := fun p : ℕ × ℕ => 7 + 2 * p.1 + p.2 * (3 * p.1 + 1))
    ?_ ?_ ?_
  · intro p q hpq
    dsimp only
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    have hmul : p.2 * (3 * p.1 + 1) ≤ q.2 * (3 * q.1 + 1) :=
      Nat.mul_le_mul h2 (by omega)
    omega
  · refine Asymptotics.IsBigO.of_bound 10 ?_
    rw [Filter.eventually_atTop]
    refine ⟨(1, 0), fun p hp => ?_⟩
    have hp1 : 1 ≤ p.1 := hp.1
    have hp1_r : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith
  · intro inst
    have h := nnSelect_time_le inst
    dsimp only
    omega

/-- Repaired worst-case running-time bound for `nnSelect`: `O(k^2)`. -/
theorem theorem2_nn_time_isBigO_sq {V : Type u} {ι : Type v} :
    CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ) ^ 2)
      (fun inst : ProblemInstance V ι => inst.jobs.length)
      (fun inst : ProblemInstance V ι => (nnSelect inst).time.time) := by
  refine CostIsBigO.of_le_nat (F := fun k : ℕ => 7 + 3 * k + 3 * k * k) ?_ ?_ ?_
  · intro a b hab
    dsimp only
    nlinarith
  · refine Asymptotics.IsBigO.of_bound 13 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith
  · intro inst
    have h := nnSelect_time_le inst
    have hit := nnIters_le_length inst
    have hmul : nnIters inst * (3 * inst.jobs.length + 1) ≤
        inst.jobs.length * (3 * inst.jobs.length + 1) :=
      Nat.mul_le_mul_right _ hit
    nlinarith

/-- Repaired parameterized running-time bound for `nnSelectSort` (completing `main.tex:312`):
`O(k log k + m * k log k)` where `k = inst.jobs.length` and `m = nnItersSort inst`. -/
theorem theorem2_nnSort_time_isBigO_iter_mul_klogk {V : Type u} {ι : Type v} :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ =>
        (p.1 : ℝ) * Real.log (p.1 : ℝ) + (p.2 : ℝ) * ((p.1 : ℝ) * Real.log (p.1 : ℝ)))
      (fun inst : ProblemInstance V ι => (inst.jobs.length, nnItersSort inst))
      (fun inst : ProblemInstance V ι => (nnSelectSort inst).time.time) := by
  refine CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ => 7 + 2 * p.1 + p.2 * (3 * p.1 + p.1 * Nat.clog 2 p.1 + 1)) ?_ ?_ ?_
  · intro p q hpq
    dsimp only
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    have hclog : p.1 * Nat.clog 2 p.1 ≤ q.1 * Nat.clog 2 q.1 :=
      Nat.mul_le_mul h1 (Nat.clog_monotone 2 h1)
    have hmul : p.2 * (3 * p.1 + p.1 * Nat.clog 2 p.1 + 1) ≤
        q.2 * (3 * q.1 + q.1 * Nat.clog 2 q.1 + 1) :=
      Nat.mul_le_mul h2 (by omega)
    omega
  · have hO1 := isBigO_linear_add_mul_clog2 7 2 0
    have hO2 := isBigO_linear_add_mul_clog2 1 3 1
    rw [Asymptotics.isBigO_iff] at hO1 hO2
    obtain ⟨C₁, hC₁⟩ := hO1
    obtain ⟨C₂, hC₂⟩ := hO2
    rw [Filter.eventually_atTop] at hC₁ hC₂
    obtain ⟨N₁, hN₁⟩ := hC₁
    obtain ⟨N₂, hN₂⟩ := hC₂
    let C : ℝ := max (max C₁ C₂) 0
    refine Asymptotics.IsBigO.of_bound C ?_
    rw [Filter.eventually_atTop]
    refine ⟨(max (max N₁ N₂) 2, 0), fun p hp => ?_⟩
    have hpN₁ : N₁ ≤ p.1 := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 2)) hp.1
    have hpN₂ : N₂ ≤ p.1 := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 2)) hp.1
    have hp2 : 2 ≤ p.1 := le_trans (le_max_right _ 2) hp.1
    have hlog_nn : 0 ≤ Real.log (p.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.1 by omega))
    have hbase_nn : 0 ≤ (p.1 : ℝ) * Real.log (p.1 : ℝ) := by positivity
    have hb1 := hN₁ p.1 hpN₁
    have hb2 := hN₂ p.1 hpN₂
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hbase_nn] at hb1 hb2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1' : ((7 + 2 * p.1 : ℕ) : ℝ) ≤ C * ((p.1 : ℝ) * Real.log (p.1 : ℝ)) := by
      have hC₁_le : C₁ ≤ C := le_trans (le_max_left C₁ C₂) (le_max_left _ 0)
      have hb1' : ((7 + 2 * p.1 : ℕ) : ℝ) ≤ C₁ * ((p.1 : ℝ) * Real.log (p.1 : ℝ)) := by
        simpa using hb1
      exact hb1'.trans (mul_le_mul_of_nonneg_right hC₁_le hbase_nn)
    have h2' : ((3 * p.1 + p.1 * Nat.clog 2 p.1 + 1 : ℕ) : ℝ) ≤
        C * ((p.1 : ℝ) * Real.log (p.1 : ℝ)) := by
      have hC₂_le : C₂ ≤ C := le_trans (le_max_right C₁ C₂) (le_max_left _ 0)
      have hb2' : ((1 + 3 * p.1 + 1 * (p.1 * Nat.clog 2 p.1) : ℕ) : ℝ) ≤
          C₂ * ((p.1 : ℝ) * Real.log (p.1 : ℝ)) := hb2
      have hcast_eq : ((3 * p.1 + p.1 * Nat.clog 2 p.1 + 1 : ℕ) : ℝ) =
          ((1 + 3 * p.1 + 1 * (p.1 * Nat.clog 2 p.1) : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast_eq]
      exact hb2'.trans (mul_le_mul_of_nonneg_right hC₂_le hbase_nn)
    have hmul' : (p.2 : ℝ) * ((3 * p.1 + p.1 * Nat.clog 2 p.1 + 1 : ℕ) : ℝ) ≤
        (p.2 : ℝ) * (C * ((p.1 : ℝ) * Real.log (p.1 : ℝ))) :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    push_cast at h1' hmul' ⊢
    linarith
  · intro inst
    have h := nnSelectSort_time_le inst
    dsimp only
    omega

/-- Repaired worst-case running-time bound for `nnSelectSort`: `O(k^2 log k)`. -/
theorem theorem2_nnSort_time_isBigO_sq_log {V : Type u} {ι : Type v} :
    CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ) ^ 2 * Real.log (k : ℝ))
      (fun inst : ProblemInstance V ι => inst.jobs.length)
      (fun inst : ProblemInstance V ι => (nnSelectSort inst).time.time) := by
  refine CostIsBigO.of_le_nat
    (F := fun k : ℕ => 7 + 3 * k + 3 * k * k + k * (k * Nat.clog 2 k)) ?_ ?_ ?_
  · intro a b hab
    dsimp only
    have hclog : a * Nat.clog 2 a ≤ b * Nat.clog 2 b :=
      Nat.mul_le_mul hab (Nat.clog_monotone 2 hab)
    have hmul : a * (a * Nat.clog 2 a) ≤ b * (b * Nat.clog 2 b) :=
      Nat.mul_le_mul hab hclog
    nlinarith
  · have hO := isBigO_linear_add_mul_clog2 7 6 1
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨C, hC⟩ := hO
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    filter_upwards [Filter.eventually_ge_atTop (max N 2)] with k hk
    have hkN : N ≤ k := le_trans (le_max_left N 2) hk
    have hk2 : 2 ≤ k := le_trans (le_max_right N 2) hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have hb := hN k hkN
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb ⊢
    have hle_k : ((7 + 3 * k + 3 * k * k + k * (k * Nat.clog 2 k) : ℕ) : ℝ) ≤
        (k : ℝ) * ((7 + 6 * k + 1 * (k * Nat.clog 2 k) : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hmul_b : (k : ℝ) * ((7 + 6 * k + 1 * (k * Nat.clog 2 k) : ℕ) : ℝ) ≤
        (k : ℝ) * (max C 0 * ((k : ℝ) * Real.log (k : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have heq : (k : ℝ) * (max C 0 * ((k : ℝ) * Real.log (k : ℝ))) =
        max C 0 * ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by ring
    linarith
  · intro inst
    have h := nnSelectSort_time_le inst
    have hit := nnItersSort_le_length inst
    have hmul : nnItersSort inst *
        (3 * inst.jobs.length + inst.jobs.length * Nat.clog 2 inst.jobs.length + 1) ≤
        inst.jobs.length *
          (3 * inst.jobs.length + inst.jobs.length * Nat.clog 2 inst.jobs.length + 1) :=
      Nat.mul_le_mul_right _ hit
    nlinarith

/-- Bounded-iteration recovery of Theorem 2 (`main.tex:314-316`): when the number of `while`-loop
iterations of Algorithm 2 is bounded by a fixed constant `R`, `nnSelectSort` runs in `O(k log k)`
time. -/
theorem theorem2_nnSort_time_isBigO_klogk_of_bounded_iters {V : Type u} {ι : Type v} (R : ℕ) :
    CostIsBigO Filter.atTop (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ))
      (fun inst : { inst : ProblemInstance V ι // nnItersSort inst ≤ R } => inst.1.jobs.length)
      (fun inst : { inst : ProblemInstance V ι // nnItersSort inst ≤ R } =>
        (nnSelectSort inst.1).time.time) := by
  refine CostIsBigO.of_le_nat
    (F := fun k : ℕ => (7 + R) + (2 + 3 * R) * k + R * (k * Nat.clog 2 k)) ?_ ?_ ?_
  · intro a b hab
    dsimp only
    have hclog : a * Nat.clog 2 a ≤ b * Nat.clog 2 b :=
      Nat.mul_le_mul hab (Nat.clog_monotone 2 hab)
    have hmul : R * (a * Nat.clog 2 a) ≤ R * (b * Nat.clog 2 b) :=
      Nat.mul_le_mul_left R hclog
    nlinarith
  · exact isBigO_linear_add_mul_clog2 (7 + R) (2 + 3 * R) R
  · rintro ⟨inst, hR⟩
    have h := nnSelectSort_time_le inst
    have hmul : nnItersSort inst *
        (3 * inst.jobs.length + inst.jobs.length * Nat.clog 2 inst.jobs.length + 1) ≤
        R * (3 * inst.jobs.length + inst.jobs.length * Nat.clog 2 inst.jobs.length + 1) :=
      Nat.mul_le_mul_right _ hR
    nlinarith

end Papers.arxiv_2207_07831
