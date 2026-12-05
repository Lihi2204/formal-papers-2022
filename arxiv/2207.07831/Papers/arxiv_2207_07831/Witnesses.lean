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
public import Papers.arxiv_2207_07831.Counterexample
public import Papers.arxiv_2207_07831.Defs
public import Papers.arxiv_2207_07831.NearestNeighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses and Greedy Non-Monotonicity

This module provides:
1. An unconditional non-degenerate witness (`nonvacuity_road_network_job_selection`) on a
   3-POI path road network `0 — 1 — 2` with non-uniform edge weights (`2` and `3`), verifying that
   both branches of `travelCost` (direct edge vs. multi-hop shortest path), `jobPriority`,
   `IsOptimalJobSelection`, `selected_jobs_le_min_budget_timespan`, `bfsSelect`, `nnSelect`, and
   `nnSelectSort` are jointly inhabited on nontrivial intended-domain objects.
2. Concrete formal proofs (`bfsSelect_not_monotone_in_jobs` and `nnSelect_not_monotone_in_jobs`)
   of the paper's second key experimental observation (`main.tex:358`): adding an available job can
   strictly decrease the earned utility of both Algorithm 1 and Algorithm 2 (in contrast to
   `optimal_utility_mono`).
-/

public section

namespace Papers.arxiv_2207_07831

open Cslib Cslib.Algorithms.Lean

/-! ### Non-Degenerate 3-POI Path Road Network Witness -/

/-- Underlying 3-vertex path graph `0 — 1 — 2`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;>
      exact absurd h2 (by decide)⟩

/-- Three-POI path road network `0 — 1 — 2` with non-uniform positive edge weights
`ω(0, 1) = 2` and `ω(1, 2) = 3`. -/
def path3RoadNetwork : RoadNetwork (Fin 3) where
  graph := path3Graph
  weight e := if e = s((0 : Fin 3), 1) then 2 else 3
  weight_pos u v h := by
    split_ifs <;> norm_num
  connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have h01 : path3Graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : path3Graph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have r01 : path3Graph.Reachable 0 1 := h01.reachable
    have r12 : path3Graph.Reachable 1 2 := h12.reachable
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact r01
    · exact r01.trans r12
    · exact r01.symm
    · exact SimpleGraph.Reachable.refl _
    · exact r12
    · exact r12.symm.trans r01.symm
    · exact r12.symm
    · exact SimpleGraph.Reachable.refl _

/-- In `path3RoadNetwork`, adjacent POIs `0` and `1` have travel cost `2`. -/
theorem travelCost_path3_01 : travelCost path3RoadNetwork 0 1 = 2 := by
  have hadj : path3RoadNetwork.graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  rw [travelCost_of_adj path3RoadNetwork hadj]
  simp [path3RoadNetwork]

/-- In `path3RoadNetwork`, adjacent POIs `1` and `2` have travel cost `3`. -/
theorem travelCost_path3_12 : travelCost path3RoadNetwork 1 2 = 3 := by
  have hadj : path3RoadNetwork.graph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rw [travelCost_of_adj path3RoadNetwork hadj]
  have hne : s((1 : Fin 3), 2) ≠ s((0 : Fin 3), 1) := by decide
  simp [path3RoadNetwork, hne]

/-- In `path3RoadNetwork`, non-adjacent POIs `0` and `2` have shortest-path travel cost `5`. -/
theorem travelCost_path3_02 : travelCost path3RoadNetwork 0 2 = 5 := by
  have hnotadj : ¬ path3RoadNetwork.graph.Adj 0 2 := by
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
  rw [travelCost_of_not_adj path3RoadNetwork hnotadj]
  have h01 : path3RoadNetwork.graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : path3RoadNetwork.graph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hup : SimpleGraph.vertexDist path3RoadNetwork.graph path3RoadNetwork.weight 0 2 ≤ 5 := by
    let p : path3RoadNetwork.graph.Walk 0 2 :=
      SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil)
    have hle := SimpleGraph.vertexDist_le path3RoadNetwork.weight_nonneg p
    have hlen : SimpleGraph.walkLength path3RoadNetwork.weight p = 5 := by
      have hne : s((1 : Fin 3), 2) ≠ s((0 : Fin 3), 1) := by decide
      dsimp only [p]
      rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil]
      simp only [path3RoadNetwork, ↓reduceIte, hne]
      norm_num
    linarith
  have hlo : 5 ≤ SimpleGraph.vertexDist path3RoadNetwork.graph path3RoadNetwork.weight 0 2 := by
    obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      path3RoadNetwork.weight_nonneg (path3RoadNetwork.connected 0 2)
    rw [← hp]
    cases p with
    | @cons _ v _ h1 q =>
      have hu1 : v = (1 : Fin 3) := by
        rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      subst hu1
      have hw1 : path3RoadNetwork.weight s((0 : Fin 3), 1) = 2 := by simp [path3RoadNetwork]
      cases q with
      | @cons _ w _ h2 r =>
        have hw_cases : w = 0 ∨ w = 2 := by
          rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h (by decide)
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (by decide)
        have hstep2 : 3 ≤ SimpleGraph.walkLength path3RoadNetwork.weight
            (SimpleGraph.Walk.cons h2 r) := by
          rcases hw_cases with rfl | rfl
          · cases r with
            | @cons _ z _ h3 s =>
              have hr_nn := SimpleGraph.walkLength_nonneg path3RoadNetwork.weight
                path3RoadNetwork.weight_nonneg s
              have hw2 : 2 ≤ path3RoadNetwork.weight s((1 : Fin 3), 0) := by
                simp only [path3RoadNetwork]; split_ifs <;> norm_num
              have hw3 : 2 ≤ path3RoadNetwork.weight s((0 : Fin 3), z) := by
                simp only [path3RoadNetwork]; split_ifs <;> norm_num
              rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons]
              linarith
          · have hr_nn := SimpleGraph.walkLength_nonneg path3RoadNetwork.weight
              path3RoadNetwork.weight_nonneg r
            have hne : s((1 : Fin 3), 2) ≠ s((0 : Fin 3), 1) := by decide
            have hw2 : path3RoadNetwork.weight s((1 : Fin 3), 2) = 3 := by
              simp [path3RoadNetwork, hne]
            rw [SimpleGraph.walkLength_cons, hw2]
            linarith
        rw [SimpleGraph.walkLength_cons, hw1]
        linarith
  linarith

/-- Unconditional intended-domain non-vacuity witness on the 3-POI non-uniform path road network
`path3RoadNetwork`: demonstrates non-degenerate travel costs (both direct and multi-hop),
strictly positive job priority, optimal job selection, and nontrivial feasible outputs of
`bfsSelect`, `nnSelect`, and `nnSelectSort`. -/
theorem nonvacuity_road_network_job_selection :
    ∃ (inst : ProblemInstance (Fin 3) ℕ),
      travelCost inst.network 0 1 = 2 ∧
      travelCost inst.network 1 2 = 3 ∧
      travelCost inst.network 0 2 = 5 ∧
      (∀ j ∈ inst.jobs, 0 < jobPriority inst.network inst.travelTime inst.worker.startPoi j) ∧
      (∃ J I : Finset (Job (Fin 3) ℕ),
        (∀ j, j ∈ J ↔ j ∈ inst.jobs) ∧
        IsOptimalJobSelection inst.network inst.travelTime inst.worker.budget J I ∧
        0 < earnedUtility I) ∧
      (bfsSelect inst).ret.1.length = 2 ∧
      0 < (bfsSelect inst).ret.2 ∧
      IsFeasibleSequence inst.network inst.travelTime inst.worker.budget (nnSelect inst).ret.1 ∧
      IsFeasibleSequence inst.network inst.travelTime inst.worker.budget
        (nnSelectSort inst).ret.1 := by
  classical
  let j₁ : Job (Fin 3) ℕ :=
    { id := 1, poi := 1, utility := 10, utility_nonneg := by norm_num,
      startTime := 3, duration := 2, duration_pos := by norm_num }
  let j₂ : Job (Fin 3) ℕ :=
    { id := 2, poi := 2, utility := 15, utility_nonneg := by norm_num,
      startTime := 9, duration := 2, duration_pos := by norm_num }
  let inst : ProblemInstance (Fin 3) ℕ :=
    { network := path3RoadNetwork
      travelTime := travelCost path3RoadNetwork
      travelTime_nonneg := fun u v => travelCost_nonneg path3RoadNetwork u v
      jobs := [j₁, j₂]
      jobs_id_nodup := by decide
      worker :=
        { startPoi := 0, startTime := 0, endTime := 20, startTime_le_endTime := by norm_num,
          budget := 6, budget_nonneg := by norm_num } }
  have hfilt : (bfsFilterStart 0 [j₁, j₂]).ret = [j₁, j₂] := by
    refine bfsFilterStart_eq_self 0 _ ?_
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · norm_num [j₁]
    · rcases List.mem_singleton.mp hj' with rfl
      norm_num [j₂]
  have hsort : (mergeSortByKey Job.startTime (bfsFilterStart 0 [j₁, j₂]).ret).ret = [j₁, j₂] := by
    rw [hfilt]
    refine mergeSortByKey_eq_self_of_pairwise_lt Job.startTime [j₁, j₂] ?_
    simp [j₁, j₂]; norm_num
  have hbfs : (bfsSelect inst).ret = ([j₁, j₂], 10 + 15) := by
    refine bfsSelect_eq_pair inst j₁ j₂ hsort ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [inst, j₁, travelCost_path3_01]; norm_num
    · simp only [inst, j₁, Job.finishTime_eq_add]; norm_num
    · simp only [inst, j₁, travelCost_path3_01]; norm_num
    · simp only [inst, j₁, j₂, Job.finishTime_eq_add, travelCost_path3_12]; norm_num
    · simp only [inst, j₂, Job.finishTime_eq_add]; norm_num
    · simp only [inst, j₁, j₂, travelCost_path3_01, travelCost_path3_12]; norm_num
  let J : Finset (Job (Fin 3) ℕ) := {j₁, j₂}
  obtain ⟨Iopt, hopt⟩ := exists_optimal_job_selection inst.network inst.travelTime
    inst.worker.budget_nonneg J
  have hopt_pos : 0 < earnedUtility Iopt := by
    have hfeas_j1 : IsFeasibleSubset inst.network inst.travelTime inst.worker.budget {j₁} :=
      isFeasibleSubset_singleton inst.network inst.travelTime inst.worker.budget_nonneg j₁
    have hsub_j1 : ({j₁} : Finset (Job (Fin 3) ℕ)) ⊆ J := by simp [J]
    have hle := hopt.le_optimal hsub_j1 hfeas_j1
    have hu : earnedUtility ({j₁} : Finset (Job (Fin 3) ℕ)) = 10 := by
      rw [earnedUtility_singleton]
    linarith
  refine ⟨inst, travelCost_path3_01, travelCost_path3_12, travelCost_path3_02, ?_,
    ⟨J, Iopt, by simp [J, inst], hopt, hopt_pos⟩, ?_, ?_,
    nnSelect_feasible inst, nnSelectSort_feasible inst⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · refine jobPriority_pos (travelCost_nonneg _ _ _) ?_
      simp only [inst, j₁, travelCost_path3_01]; norm_num
    · rcases List.mem_singleton.mp hj' with rfl
      refine jobPriority_pos (travelCost_nonneg _ _ _) ?_
      simp only [inst, j₂, travelCost_path3_02]; norm_num
  · simp [hbfs]
  · rw [hbfs]; norm_num

/-! ### Greedy Non-Monotonicity under Adding Available Jobs (`main.tex:358`) -/

/-- Formalization of Section 4 Key Observation 2 (`main.tex:358`) for Algorithm 1: adding a single
new job to `J` can strictly decrease the earned utility returned by `bfsSelect` (in contrast to
`optimal_utility_mono`). -/
theorem bfsSelect_not_monotone_in_jobs :
    ∃ (inst₁ inst₂ : ProblemInstance (Fin 3) ℕ),
      inst₁.network = inst₂.network ∧
      inst₁.travelTime = inst₂.travelTime ∧
      inst₁.worker = inst₂.worker ∧
      (∀ j ∈ inst₁.jobs, j ∈ inst₂.jobs) ∧
      (bfsSelect inst₂).ret.2 < (bfsSelect inst₁).ret.2 := by
  let G := completeUnitRoadNetwork 2
  let T := travelCost G
  let w : Worker (Fin 3) :=
    { startPoi := 0, startTime := 0, endTime := 20, startTime_le_endTime := by norm_num,
      budget := 2, budget_nonneg := by norm_num }
  let jA : Job (Fin 3) ℕ :=
    { id := 0, poi := 1, utility := 10, utility_nonneg := by norm_num,
      startTime := 2, duration := 1, duration_pos := by norm_num }
  let jB : Job (Fin 3) ℕ :=
    { id := 1, poi := 2, utility := 10, utility_nonneg := by norm_num,
      startTime := 5, duration := 1, duration_pos := by norm_num }
  let jEarly : Job (Fin 3) ℕ :=
    { id := 2, poi := 1, utility := 5, utility_nonneg := by norm_num,
      startTime := 1, duration := 6, duration_pos := by norm_num }
  let inst₁ : ProblemInstance (Fin 3) ℕ :=
    { network := G, travelTime := T, travelTime_nonneg := travelCost_nonneg G,
      jobs := [jA, jB], jobs_id_nodup := by decide, worker := w }
  let inst₂ : ProblemInstance (Fin 3) ℕ :=
    { network := G, travelTime := T, travelTime_nonneg := travelCost_nonneg G,
      jobs := [jEarly, jA, jB], jobs_id_nodup := by decide, worker := w }
  have hc01 : travelCost G 0 1 = 1 := travelCost_completeUnitRoadNetwork_of_ne 2 (by decide)
  have hc12 : travelCost G 1 2 = 1 := travelCost_completeUnitRoadNetwork_of_ne 2 (by decide)
  have hfilt₁ : (bfsFilterStart 0 [jA, jB]).ret = [jA, jB] := by
    refine bfsFilterStart_eq_self 0 _ fun j hj => ?_
    rcases List.mem_cons.mp hj with rfl | hj'
    · norm_num [jA]
    · rcases List.mem_singleton.mp hj' with rfl; norm_num [jB]
  have hsort₁ : (mergeSortByKey Job.startTime (bfsFilterStart 0 [jA, jB]).ret).ret = [jA, jB] := by
    rw [hfilt₁]
    exact mergeSortByKey_eq_self_of_pairwise_lt Job.startTime [jA, jB] (by simp [jA, jB]; norm_num)
  have hbfs₁ : (bfsSelect inst₁).ret = ([jA, jB], 10 + 10) := by
    refine bfsSelect_eq_pair inst₁ jA jB hsort₁ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [inst₁, w, T, jA, hc01]; norm_num
    · simp only [inst₁, w, jA, Job.finishTime_eq_add]; norm_num
    · simp only [inst₁, w, jA, hc01]; norm_num
    · simp only [inst₁, T, jA, jB, Job.finishTime_eq_add, hc12]; norm_num
    · simp only [inst₁, w, jB, Job.finishTime_eq_add]; norm_num
    · simp only [inst₁, w, jA, jB, hc01, hc12]; norm_num
  have hfilt₂ : (bfsFilterStart 0 [jEarly, jA, jB]).ret = [jEarly, jA, jB] := by
    refine bfsFilterStart_eq_self 0 _ fun j hj => ?_
    rcases List.mem_cons.mp hj with rfl | hj'
    · norm_num [jEarly]
    · rcases List.mem_cons.mp hj' with rfl | hj''
      · norm_num [jA]
      · rcases List.mem_singleton.mp hj'' with rfl; norm_num [jB]
  have hsort₂ : (mergeSortByKey Job.startTime
      (bfsFilterStart 0 [jEarly, jA, jB]).ret).ret = [jEarly, jA, jB] := by
    rw [hfilt₂]
    exact mergeSortByKey_eq_self_of_pairwise_lt Job.startTime [jEarly, jA, jB]
      (by simp [jEarly, jA, jB]; norm_num)
  have hbfs₂ : (bfsSelect inst₂).ret = ([jEarly], 5) := by
    refine bfsSelect_eq_singleton_of_blocked inst₂ jEarly [jA, jB] hsort₂ ?_ ?_ ?_ ?_
    · simp only [inst₂, w, T, jEarly, hc01]; norm_num
    · simp only [inst₂, w, jEarly, Job.finishTime_eq_add]; norm_num
    · simp only [inst₂, w, jEarly, hc01]; norm_num
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · simp only [inst₂, T, jEarly, jA, Job.finishTime_eq_add, travelCost_self]; norm_num
      · rcases List.mem_singleton.mp hj' with rfl
        simp only [inst₂, T, jEarly, jB, Job.finishTime_eq_add, hc12]; norm_num
  refine ⟨inst₁, inst₂, rfl, rfl, rfl, fun j hj => List.mem_cons_of_mem jEarly hj, ?_⟩
  rw [hbfs₁, hbfs₂]
  norm_num

/-- Formalization of Section 4 Key Observation 2 (`main.tex:358`) for Algorithm 2: adding a single
new job to `J` can strictly decrease the earned utility returned by `nnSelect` (in contrast to
`optimal_utility_mono`). -/
theorem nnSelect_not_monotone_in_jobs :
    ∃ (inst₁ inst₂ : ProblemInstance (Fin 3) ℕ),
      inst₁.network = inst₂.network ∧
      inst₁.travelTime = inst₂.travelTime ∧
      inst₁.worker = inst₂.worker ∧
      (∀ j ∈ inst₁.jobs, j ∈ inst₂.jobs) ∧
      (nnSelect inst₂).ret.2 < (nnSelect inst₁).ret.2 := by
  let G := completeUnitRoadNetwork 2
  let T := travelCost G
  let w : Worker (Fin 3) :=
    { startPoi := 0, startTime := 0, endTime := 20, startTime_le_endTime := by norm_num,
      budget := 2, budget_nonneg := by norm_num }
  let jA : Job (Fin 3) ℕ :=
    { id := 0, poi := 1, utility := 11, utility_nonneg := by norm_num,
      startTime := 2, duration := 1, duration_pos := by norm_num }
  let jB : Job (Fin 3) ℕ :=
    { id := 1, poi := 2, utility := 10, utility_nonneg := by norm_num,
      startTime := 5, duration := 1, duration_pos := by norm_num }
  let jTrap : Job (Fin 3) ℕ :=
    { id := 2, poi := 1, utility := 15, utility_nonneg := by norm_num,
      startTime := 4, duration := 1, duration_pos := by norm_num }
  let inst₁ : ProblemInstance (Fin 3) ℕ :=
    { network := G, travelTime := T, travelTime_nonneg := travelCost_nonneg G,
      jobs := [jA, jB], jobs_id_nodup := by decide, worker := w }
  let inst₂ : ProblemInstance (Fin 3) ℕ :=
    { network := G, travelTime := T, travelTime_nonneg := travelCost_nonneg G,
      jobs := [jTrap, jA, jB], jobs_id_nodup := by decide, worker := w }
  have hc01 : travelCost G 0 1 = 1 := travelCost_completeUnitRoadNetwork_of_ne 2 (by decide)
  have hc02 : travelCost G 0 2 = 1 := travelCost_completeUnitRoadNetwork_of_ne 2 (by decide)
  have hc12 : travelCost G 1 2 = 1 := travelCost_completeUnitRoadNetwork_of_ne 2 (by decide)
  have hp_A : jobPriority G T 0 jA = 5 := by
    rw [jobPriority_eq_div_duration]; simp only [T, jA, hc01]; norm_num
  have hp_B : jobPriority G T 0 jB = 9 / 2 := by
    rw [jobPriority_eq_div_duration]; simp only [T, jB, hc02]; norm_num
  have hp_T : jobPriority G T 0 jTrap = 7 := by
    rw [jobPriority_eq_div_duration]; simp only [T, jTrap, hc01]; norm_num
  have hfilt₁ : (bfsFilterStart 0 [jA, jB]).ret = [jA, jB] := by
    refine bfsFilterStart_eq_self 0 _ fun j hj => ?_
    rcases List.mem_cons.mp hj with rfl | hj'
    · norm_num [jA]
    · rcases List.mem_singleton.mp hj' with rfl; norm_num [jB]
  have hfilt₂ : (bfsFilterStart 0 [jTrap, jA, jB]).ret = [jTrap, jA, jB] := by
    refine bfsFilterStart_eq_self 0 _ fun j hj => ?_
    rcases List.mem_cons.mp hj with rfl | hj'
    · norm_num [jTrap]
    · rcases List.mem_cons.mp hj' with rfl | hj''
      · norm_num [jA]
      · rcases List.mem_singleton.mp hj'' with rfl; norm_num [jB]
  have hmax₁ : extractMaxCons (jobPriority G T 0) jA [jB] = (jA, [jB]) := by
    refine extractMaxCons_eq_head_of_ge _ jA [jB] fun j hj => ?_
    rcases List.mem_singleton.mp hj with rfl
    rw [hp_A, hp_B]; norm_num
  have hnn₁ : (nnSelect inst₁).ret.2 = 21 := by
    rw [nnSelect_ret_eq]
    dsimp only [inst₁, w]
    rw [hfilt₁]
    change (nnLoop G T 2 20 0 0 2 0 [] [jA, jB]).ret.2.1 = 21
    have hs1 := nnLoop_ret_cons_accept G T 2 20 0 0 2 0 [] jA [jB]
      ⟨by norm_num, jA, List.mem_cons_self, by norm_num [jA]⟩
      (by dsimp only; rw [hmax₁]; simp only [T, jA, Job.finishTime_eq_add, hc01]; norm_num)
    dsimp only at hs1
    rw [hmax₁] at hs1
    have hmax1b : extractMaxCons (jobPriority G T 1) jB [] = (jB, []) := extractMaxCons_nil _ _
    have hs2 := nnLoop_ret_cons_accept G T 2 20 1 jA.finishTime
      (2 - travelCost G 0 jA.poi) (0 + jA.utility) [jA] jB []
      ⟨by simp only [jA, hc01]; norm_num, jB, List.mem_cons_self,
        by simp only [jA, jB, Job.finishTime_eq_add]; norm_num⟩
      (by dsimp only; rw [hmax1b]; simp only [T, jA, jB, Job.finishTime_eq_add, hc01, hc12]
          norm_num)
    dsimp only at hs2
    rw [hmax1b] at hs2
    rw [hs1, show jA.poi = 1 from rfl, hs2, nnLoop_ret_nil]
    norm_num [jA, jB]
  have hmax₂ : extractMaxCons (jobPriority G T 0) jTrap [jA, jB] = (jTrap, [jA, jB]) := by
    refine extractMaxCons_eq_head_of_ge _ jTrap [jA, jB] fun j hj => ?_
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [hp_A, hp_T]; norm_num
    · rcases List.mem_singleton.mp hj' with rfl
      rw [hp_B, hp_T]; norm_num
  have hnn₂ : (nnSelect inst₂).ret.2 = 15 := by
    rw [nnSelect_ret_eq]
    dsimp only [inst₂, w]
    rw [hfilt₂]
    change (nnLoop G T 3 20 0 0 2 0 [] [jTrap, jA, jB]).ret.2.1 = 15
    have hs1 := nnLoop_ret_cons_accept G T 3 20 0 0 2 0 [] jTrap [jA, jB]
      ⟨by norm_num, jTrap, List.mem_cons_self, by norm_num [jTrap]⟩
      (by dsimp only; rw [hmax₂]; simp only [T, jTrap, Job.finishTime_eq_add, hc01]; norm_num)
    dsimp only at hs1
    rw [hmax₂] at hs1
    have hp_A1 : jobPriority G T 1 jA = 11 := by
      rw [jobPriority_eq_div_duration]; simp only [T, jA, travelCost_self]; norm_num
    have hp_B1 : jobPriority G T 1 jB = 9 / 2 := by
      rw [jobPriority_eq_div_duration]; simp only [T, jB, hc12]; norm_num
    have hmax2b : extractMaxCons (jobPriority G T 1) jA [jB] = (jA, [jB]) := by
      refine extractMaxCons_eq_head_of_ge _ jA [jB] fun j hj => ?_
      rcases List.mem_singleton.mp hj with rfl
      rw [hp_A1, hp_B1]; norm_num
    have hs2 := nnLoop_ret_cons_reject G T 3 20 1 jTrap.finishTime
      (2 - travelCost G 0 jTrap.poi) (0 + jTrap.utility) [jTrap] jA [jB]
      ⟨by simp only [jTrap, hc01]; norm_num, jB, List.mem_cons_of_mem _ List.mem_cons_self,
        by simp only [jTrap, jB, Job.finishTime_eq_add]; norm_num⟩
      (by
        dsimp only
        rw [hmax2b]
        intro h
        have h1 := h.1
        simp only [T, jTrap, jA, Job.finishTime_eq_add, travelCost_self] at h1
        norm_num at h1)
    dsimp only at hs2
    rw [hmax2b] at hs2
    have hmax2c : extractMaxCons (jobPriority G T 1) jB [] = (jB, []) := extractMaxCons_nil _ _
    have hs3 := nnLoop_ret_cons_reject G T 3 20 1 jTrap.finishTime
      (2 - travelCost G 0 jTrap.poi) (0 + jTrap.utility) [jTrap] jB []
      ⟨by simp only [jTrap, hc01]; norm_num, jB, List.mem_cons_self,
        by simp only [jTrap, jB, Job.finishTime_eq_add]; norm_num⟩
      (by
        dsimp only
        rw [hmax2c]
        intro h
        have h1 := h.1
        simp only [T, jTrap, jB, Job.finishTime_eq_add, hc12] at h1
        norm_num at h1)
    dsimp only at hs3
    rw [hmax2c] at hs3
    rw [hs1, show jTrap.poi = 1 from rfl, hs2, hs3, nnLoop_ret_nil]
    norm_num [jTrap]
  refine ⟨inst₁, inst₂, rfl, rfl, rfl, fun j hj => List.mem_cons_of_mem jTrap hj, ?_⟩
  linarith

end Papers.arxiv_2207_07831
