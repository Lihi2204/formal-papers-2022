module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nodari Vakhania, "On Preemptive Scheduling
   of Unrelated Machines Using Linear Programming", arXiv:2205.02351,
   https://arxiv.org/abs/2205.02351. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_02351.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_02351.ScaledSchedule

/-!
# Weaknesses of LP2, LP3, and MILP Relaxations (Sections 5–6)

This module formalizes Sections 5 and 6 of Nodari Vakhania, *On Preemptive Scheduling of
Unrelated Machines Using Linear Programming* (`arXiv:2205.02351`), demonstrating that for
non-simultaneously released jobs (`R | r_j; pmtn | C_max`), no optimal schedule need respect
any optimal distribution of `LP2`, `LP3`, or `MILP`.

## Main definitions

* `Papers.«arxiv-2205.02351».ex2Inst`, `ex2DistA`, `ex2DistB`: Section 5 Example 2.
* `Papers.«arxiv-2205.02351».ex1Family`, `ex1Inst`, `ex1aInst`, `ex1bInst`: the Example 1
  family (`r_4 = 8, 0, 6`) together with Distributions 1–4 and the exact `LP2`/`MILP` optima.

## Main results

* `exists_instance_no_opt_schedule_respects_lp2_or_lp3_opt`: via Example 2 (`ex2Inst`), there
  exists an instance whose globally optimal makespan is `14` (and `MILP` optimum is `14`),
  while every schedule respecting any `LP2`- or `LP3`-optimal distribution (value `12`) has
  makespan at least `15`.
* `exists_instance_no_opt_schedule_respects_milp_opt`: via Example 1b (`ex1bInst`, `r_4 = 6`),
  the unique `MILP`-optimal distribution has value `77 / 4 = 19.25`, every schedule respecting
  it has makespan at least `81 / 4 = 20.25`, whereas the global optimum is `20`.
* `ex1_lp2Opt_unique_and_admits_opt_schedule`, `ex1Dist1_admits_opt_schedule`,
  `ex1Dist2_admits_opt_schedule`, `ex1Dist3_admits_opt_schedule`,
  `ex1Dist4_lp3_milp_optimal_and_splits`, `ex1a_fig5a_feasible`: complete exact analysis of
  Example 1 (Distributions 1–4, exact `LP2` optimum `35 / 2 = 17.5`) and Example 1a.
-/

public section

namespace Papers.arxiv_2205_02351

open Finset

/-! ### Section 5, Example 2: `LP2` and `LP3` optimal distributions vs. optimal schedules -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma fin5_cases (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  fin_cases j <;> simp

private def ex2RelN (j : Fin 4) : ℕ :=
  if j = 0 then 3 else if j = 1 then 5 else if j = 2 then 5 else 1

private def ex2Compat (i : Fin 2) (j : Fin 4) : Bool :=
  if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 0) then false else true

/-- **Section 5, Example 2 (`main.tex:681-696`)**: 2 machines, 4 jobs with prose release times
`r = (3, 5, 5, 1)` (jobs 1 and 4 at times 3 and 1, jobs 2 and 3 at time 5) and processing times
`p_{11} = 9, p_{14} = ∞, p_{21} = ∞, p_{24} = 10, p_{12} = p_{22} = 2, p_{13} = p_{23} = 3`. -/
def ex2Inst : UnrelatedInstance (Fin 2) (Fin 4) where
  release j := (ex2RelN j : ℝ)
  release_nonneg j := Nat.cast_nonneg _
  proc i j :=
    if i = 0 then
      if j = 0 then (9 : ℝ) else if j = 1 then (2 : ℝ) else if j = 2 then (3 : ℝ) else ⊤
    else
      if j = 0 then ⊤ else if j = 1 then (2 : ℝ) else if j = 2 then (3 : ℝ) else (10 : ℝ)
  proc_pos i j := by
    rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      first | exact WithTop.coe_lt_top _ | exact WithTop.coe_lt_coe.mpr (by norm_num)

private lemma ex2Inst_forced (d : Distribution ex2Inst) :
    d.timeMatrix 0 0 = 9 ∧ d.timeMatrix 0 3 = 0 ∧
    d.timeMatrix 1 0 = 0 ∧ d.timeMatrix 1 3 = 10 ∧
    d.timeMatrix 0 1 + d.timeMatrix 1 1 = 2 ∧
    d.timeMatrix 0 2 + d.timeMatrix 1 2 = 3 ∧
    d.x 0 0 = 1 ∧ d.x 1 3 = 1 := by
  have hx03 : d.x 0 3 = 0 := d.zero_of_top 0 3 rfl
  have hx10 : d.x 1 0 = 0 := d.zero_of_top 1 0 rfl
  have hx00 : d.x 0 0 = 1 := by
    have hs := d.sum_eq_one 0; rw [Fin.sum_univ_two] at hs; linarith
  have hx13 : d.x 1 3 = 1 := by
    have hs := d.sum_eq_one 3; rw [Fin.sum_univ_two] at hs; linarith
  have hs1 : d.x 0 1 + d.x 1 1 = 1 := by
    have hs := d.sum_eq_one 1; rw [Fin.sum_univ_two] at hs; exact hs
  have hs2 : d.x 0 2 + d.x 1 2 = 1 := by
    have hs := d.sum_eq_one 2; rw [Fin.sum_univ_two] at hs; exact hs
  have hp00 : ex2Inst.procReal 0 0 = 9 := ex2Inst.procReal_coe (p := 9) rfl
  have hp01 : ex2Inst.procReal 0 1 = 2 := ex2Inst.procReal_coe (p := 2) rfl
  have hp02 : ex2Inst.procReal 0 2 = 3 := ex2Inst.procReal_coe (p := 3) rfl
  have hp11 : ex2Inst.procReal 1 1 = 2 := ex2Inst.procReal_coe (p := 2) rfl
  have hp12 : ex2Inst.procReal 1 2 = 3 := ex2Inst.procReal_coe (p := 3) rfl
  have hp13 : ex2Inst.procReal 1 3 = 10 := ex2Inst.procReal_coe (p := 10) rfl
  refine ⟨?_, d.timeMatrix_eq_zero_of_top rfl, d.timeMatrix_eq_zero_of_top rfl, ?_, ?_, ?_,
    hx00, hx13⟩
  · rw [Distribution.timeMatrix_eq, hx00, hp00]; ring
  · rw [Distribution.timeMatrix_eq, hx13, hp13]; ring
  · rw [Distribution.timeMatrix_eq, Distribution.timeMatrix_eq, hp01, hp11]; linarith
  · rw [Distribution.timeMatrix_eq, Distribution.timeMatrix_eq, hp02, hp12]; linarith

/-- Distribution A of Example 2 (`t_{11}=9, t_{13}=3, t_{22}=2, t_{24}=10`, `main.tex:687-689`),
optimal for both `LP2` and `LP3` at value `12`. -/
def ex2DistA : Distribution ex2Inst where
  x i j :=
    if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = 1 ∧ (j = 1 ∨ j = 3)) then 1 else 0
  nonneg i j := by
    rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      norm_num
  sum_eq_one j := by
    rw [Fin.sum_univ_two]
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num
  zero_of_top i j h := by
    rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by simp [ex2Inst])

/-- Distribution B of Example 2 (`t_{11}=9, t_{12}=2, t_{23}=3, t_{24}=10`, `main.tex:692-696`),
optimal for `MILP` at value `14` and respected by the globally optimal schedule. -/
def ex2DistB : Distribution ex2Inst where
  x i j :=
    if (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ (j = 2 ∨ j = 3)) then 1 else 0
  nonneg i j := by
    rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      norm_num
  sum_eq_one j := by
    rw [Fin.sum_univ_two]
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num
  zero_of_top i j h := by
    rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by simp [ex2Inst])

private lemma ex2DistA_timeMatrix (i : Fin 2) (j : Fin 4) :
    ex2DistA.timeMatrix i j =
      if i = 0 ∧ j = 0 then 9 else if i = 0 ∧ j = 2 then 3
      else if i = 1 ∧ j = 1 then 2 else if i = 1 ∧ j = 3 then 10 else 0 := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 9) rfl]; dsimp [ex2DistA]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 2) rfl]; dsimp [ex2DistA]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 3) rfl]; dsimp [ex2DistA]; norm_num
  · rw [ex2DistA.timeMatrix_eq_zero_of_top rfl]; norm_num
  · rw [ex2DistA.timeMatrix_eq_zero_of_top rfl]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 2) rfl]; dsimp [ex2DistA]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 3) rfl]; dsimp [ex2DistA]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 10) rfl]; dsimp [ex2DistA]; norm_num

private def ex2DistBN (i : Fin 2) (j : Fin 4) : ℕ :=
  if i = 0 ∧ j = 0 then 9 else if i = 0 ∧ j = 1 then 2
  else if i = 1 ∧ j = 2 then 3 else if i = 1 ∧ j = 3 then 10 else 0

private lemma ex2DistB_timeMatrix (i : Fin 2) (j : Fin 4) :
    ex2DistB.timeMatrix i j = (ex2DistBN i j : ℝ) / ((1 : ℕ) : ℝ) := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 9) rfl]
    dsimp [ex2DistB, ex2DistBN]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 2) rfl]
    dsimp [ex2DistB, ex2DistBN]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 3) rfl]
    dsimp [ex2DistB, ex2DistBN]; norm_num
  · rw [ex2DistB.timeMatrix_eq_zero_of_top rfl]; dsimp [ex2DistBN]; norm_num
  · rw [ex2DistB.timeMatrix_eq_zero_of_top rfl]; dsimp [ex2DistBN]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 2) rfl]
    dsimp [ex2DistB, ex2DistBN]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 3) rfl]
    dsimp [ex2DistB, ex2DistBN]; norm_num
  · rw [Distribution.timeMatrix_eq, ex2Inst.procReal_coe (p := 10) rfl]
    dsimp [ex2DistB, ex2DistBN]; norm_num

private lemma ex2_lp2_lower_bound {d : Distribution ex2Inst} {C : ℝ} (h : d.LP2Feasible C) :
    12 ≤ C := by
  obtain ⟨_, hm, _⟩ := (Distribution.lp2Feasible_iff d C).mp h
  obtain ⟨h00, h03, h10, h13, hJ1, hJ2, _, _⟩ := ex2Inst_forced d
  have hm0 := hm 0; have hm1 := hm 1
  rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_four] at hm0 hm1
  linarith

/-- In Example 2, `ex2DistA` is optimal for both `LP2` and `LP3` at value `12`. -/
theorem ex2DistA_lp2_and_lp3_optimal :
    ex2DistA.LP2Optimal 12 ∧ ex2DistA.LP3Optimal 12 := by
  have hlp3 : ex2DistA.LP3Feasible 12 := by
    rw [Distribution.lp3Feasible_iff]
    refine ⟨by norm_num, fun i => ?_, fun j => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_four]
      rcases fin2_cases i with rfl | rfl <;> simp only [ex2DistA_timeMatrix] <;> norm_num
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_two]
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        (simp only [ex2DistA_timeMatrix]; simp only [ex2Inst, ex2RelN]; norm_num)
  have hlp2 : ex2DistA.LP2Feasible 12 := Distribution.lp2Feasible_of_lp3Feasible hlp3
  refine ⟨(Distribution.lp2Optimal_iff _ _).mpr ⟨hlp2, fun _ _ h => ex2_lp2_lower_bound h⟩,
    (Distribution.lp3Optimal_iff _ _).mpr ⟨hlp3, fun _ _ h =>
      ex2_lp2_lower_bound (Distribution.lp2Feasible_of_lp3Feasible h)⟩⟩

/-- Every feasible schedule of Example 2 respecting any `LP2`-optimal (hence any `LP3`-optimal)
distribution has makespan at least `15`. -/
theorem ex2_makespan_ge_15_of_lp2Optimal {d : Distribution ex2Inst} {C : ℝ}
    (hd : d.LP2Optimal C) {S : Schedule (Fin 2) (Fin 4)}
    (hS : S.IsFeasible ex2Inst) (hresp : S.RespectsDistribution d) :
    15 ≤ S.makespan := by
  obtain ⟨hd_feas, hd_min⟩ := (Distribution.lp2Optimal_iff d C).mp hd
  have hA_feas := ((Distribution.lp2Optimal_iff ex2DistA 12).mp ex2DistA_lp2_and_lp3_optimal.1).1
  have hC12 : C = 12 := le_antisymm (hd_min ex2DistA 12 hA_feas) (ex2_lp2_lower_bound hd_feas)
  subst hC12
  obtain ⟨_, hm, _⟩ := (Distribution.lp2Feasible_iff d 12).mp hd_feas
  obtain ⟨h00, h03, h10, h13, hJ1, hJ2, _, _⟩ := ex2Inst_forced d
  have hm0 := hm 0; have hm1 := hm 1
  rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_four] at hm0 hm1
  have hload0 : d.timeMatrix 0 0 + d.timeMatrix 0 1 + d.timeMatrix 0 2 = 12 := by linarith
  have hr := (Schedule.respectsDistribution_iff S d).mp hresp
  have ht00 : 0 < S.timeSpent 0 0 := by rw [hr 0 0, h00]; norm_num
  have h3le : (3 : ℝ) ≤ S.makespan := by
    have hrel := hS.toIsValid.release_le_makespan_of_timeSpent_pos ht00
    simpa [ex2Inst, ex2RelN] using hrel
  have hmb := hS.toIsValid.milp_machine_bound 0 3 h3le
  have hfilt : (Finset.univ.filter fun l : Fin 4 => (3 : ℝ) ≤ ex2Inst.release l) = {0, 1, 2} := by
    ext l
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [ex2Inst, ex2RelN] <;> norm_num
  rw [hfilt] at hmb
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_singleton] at hmb
  rw [hr 0 0, hr 0 1, hr 0 2] at hmb
  linarith

private lemma ex2_milp_lower_bound {d : Distribution ex2Inst} {C : ℝ} (h : d.MILPFeasible C) :
    14 ≤ C := by
  obtain ⟨_, _, _, h1'⟩ := (Distribution.milpFeasible_iff d C).mp h
  obtain ⟨h00, h03, h10, h13, hJ1, hJ2, hx00, hx13⟩ := ex2Inst_forced d
  have h00' := h1' 0 0 (by rw [hx00]; norm_num)
  have h13' := h1' 1 3 (by rw [hx13]; norm_num)
  have hf0 : (Finset.univ.filter fun l : Fin 4 => ex2Inst.release 0 ≤ ex2Inst.release l) =
      {0, 1, 2} := by
    ext l; rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [ex2Inst, ex2RelN] <;> norm_num
  have hf3 : (Finset.univ.filter fun l : Fin 4 => ex2Inst.release 3 ≤ ex2Inst.release l) =
      Finset.univ := by
    ext l; rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [ex2Inst, ex2RelN]
  rw [hf0] at h00'; rw [hf3, Fin.sum_univ_four] at h13'
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_singleton] at h00'
  have hr0 : ex2Inst.release 0 = 3 := by simp [ex2Inst, ex2RelN]
  have hr3 : ex2Inst.release 3 = 1 := by simp [ex2Inst, ex2RelN]
  rw [hr0] at h00'; rw [hr3] at h13'
  linarith

private def ex2OptBlocks : List (ScaledBlock 2 4) :=
  [⟨0, 0, 3, 12⟩, ⟨0, 1, 12, 14⟩, ⟨1, 3, 1, 11⟩, ⟨1, 2, 11, 14⟩]

private lemma ex2OptBlocks_valid :
    scaledBlocksValid ex2OptBlocks ex2RelN ex2Compat = true := by decide

/-- Globally optimal makespan-14 schedule for Example 2 (`main.tex:691-696`, Fig. 3b),
respecting `ex2DistB`. -/
noncomputable def ex2OptSchedule : Schedule (Fin 2) (Fin 4) :=
  scaledBlocksToSchedule 1 Nat.one_pos ex2OptBlocks
    (scaledBlocksValid_start_lt_stop ex2OptBlocks_valid)

/-- In Example 2, `ex2OptSchedule` is globally optimal with makespan `14`, and `ex2DistB` is
`MILP`-optimal with value `14` (showing `MILP` strictly strengthens `LP3` since `12 < 14`). -/
theorem ex2_opt_and_milp_optimal :
    ex2OptSchedule.IsOptimal ex2Inst ∧ ex2OptSchedule.RespectsDistribution ex2DistB ∧
    ex2OptSchedule.makespan = 14 ∧ ex2DistB.MILPOptimal 14 := by
  have hmat : scaledBlocksMatchesMatrix ex2OptBlocks ex2DistBN = true := by decide
  have hmak : scaledBlocksMakespanLe ex2OptBlocks 14 = true := by decide
  have hrel : ∀ j, ex2Inst.release j = (ex2RelN j : ℝ) / ((1 : ℕ) : ℝ) := fun _ => by
    simp [ex2Inst]
  have hcompat : ∀ i j, ex2Compat i j = true → ex2Inst.proc i j ≠ ⊤ := by
    intro i j hc
    rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp [ex2Compat, ex2Inst] at hc ⊢
  obtain ⟨hfeas, hresp, hms⟩ := scaledBlocksToSchedule_sound (d := ex2DistB) Nat.one_pos
    hrel hcompat ex2DistB_timeMatrix ex2OptBlocks_valid hmat hmak
  change ex2OptSchedule.IsFeasible ex2Inst at hfeas
  change ex2OptSchedule.RespectsDistribution ex2DistB at hresp
  change ex2OptSchedule.makespan ≤ ((14 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) at hms
  have hms14 : ex2OptSchedule.makespan ≤ 14 := by simpa using hms
  have hge14 : ∀ S' : Schedule (Fin 2) (Fin 4), S'.IsFeasible ex2Inst → 14 ≤ S'.makespan :=
    fun S' hS' => ex2_milp_lower_bound (Schedule.milpFeasible_toDistribution hS')
  have heq14 : ex2OptSchedule.makespan = 14 := le_antisymm hms14 (hge14 ex2OptSchedule hfeas)
  have hmilp14 : ex2DistB.MILPFeasible 14 := by
    have hmilpS := Schedule.milpFeasible_toDistribution hfeas
    rw [heq14] at hmilpS
    have hdeq : Schedule.toDistribution hfeas = ex2DistB := by
      ext i j
      rw [Distribution.x_eq_timeMatrix_mul_rate, Schedule.toDistribution_timeMatrix,
        (Schedule.respectsDistribution_iff _ _).mp hresp i j,
        ← Distribution.x_eq_timeMatrix_mul_rate]
    rwa [hdeq] at hmilpS
  exact ⟨(Schedule.isOptimal_iff ex2Inst _).mpr ⟨hfeas, fun S' hS' => by linarith [hge14 S' hS']⟩,
    hresp, heq14, (Distribution.milpOptimal_iff _ _).mpr ⟨hmilp14, fun _ _ h =>
      ex2_milp_lower_bound h⟩⟩

/-- **Section 5 headline weakness theorem (`main.tex:614-621, 681-696, 707-709`)**: there exists
an unrelated-machine instance (`ex2Inst`) that admits a globally optimal schedule, yet no
globally optimal schedule respects any `LP2`-optimal or `LP3`-optimal distribution. -/
theorem exists_instance_no_opt_schedule_respects_lp2_or_lp3_opt :
    ∃ (inst : UnrelatedInstance (Fin 2) (Fin 4)),
      (∃ S_opt : Schedule (Fin 2) (Fin 4), S_opt.IsOptimal inst) ∧
      (∀ (d : Distribution inst) (C : ℝ), (d.LP2Optimal C ∨ d.LP3Optimal C) →
        ∀ (S : Schedule (Fin 2) (Fin 4)), S.RespectsDistribution d → ¬ S.IsOptimal inst) := by
  refine ⟨ex2Inst, ⟨ex2OptSchedule, ex2_opt_and_milp_optimal.1⟩, fun d C hd S hresp hSopt => ?_⟩
  have hlp2 : d.LP2Optimal C := by
    rcases hd with h2 | h3
    · exact h2
    · obtain ⟨h3_feas, h3_min⟩ := (Distribution.lp3Optimal_iff d C).mp h3
      have hA3 := ((Distribution.lp3Optimal_iff ex2DistA 12).mp ex2DistA_lp2_and_lp3_optimal.2).1
      have hC12 : C = 12 := le_antisymm (h3_min ex2DistA 12 hA3)
        (ex2_lp2_lower_bound (Distribution.lp2Feasible_of_lp3Feasible h3_feas))
      rw [hC12]
      exact (Distribution.lp2Optimal_iff d 12).mpr
        ⟨Distribution.lp2Feasible_of_lp3Feasible (hC12 ▸ h3_feas),
         fun _ _ h => ex2_lp2_lower_bound h⟩
  obtain ⟨hSfeas, hSmin⟩ := (Schedule.isOptimal_iff ex2Inst S).mp hSopt
  have hopt_feas :=
    ((Schedule.isOptimal_iff ex2Inst ex2OptSchedule).mp ex2_opt_and_milp_optimal.1).1
  have h15 := ex2_makespan_ge_15_of_lp2Optimal hlp2 hSfeas hresp
  have hle14 := hSmin ex2OptSchedule hopt_feas
  linarith [ex2_opt_and_milp_optimal.2.2.1]

/-! ### Sections 5–6, Example 1 family (`r_4 = 8`, `r_4 = 0`, `r_4 = 6`) -/

private def ex1Compat (i : Fin 4) (j : Fin 5) : Bool :=
  if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 4)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (i = 3 ∧ (j = 0 ∨ j = 3)) then true else false

/-- Parametric Example 1 family (`main.tex:533-544, 808-824`): 4 machines (`0..3` for machines
`1..4`) and 5 jobs (`0..4` for jobs `2..6`), with release times `(2, 3, r_4, 0, 5)` and
processing times `p_{*,2} = 16` on machines `2,3,4`, `p_{*,3} = 15` on machines `1,3`, and
`p_{1,4} = p_{2,6} = p_{4,5} = 13`. -/
def ex1Family (r4 : ℝ) (hr4 : 0 ≤ r4) : UnrelatedInstance (Fin 4) (Fin 5) where
  release j :=
    if j = 0 then 2 else if j = 1 then 3 else if j = 2 then r4 else if j = 3 then 0 else 5
  release_nonneg j := by
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> first | exact hr4 | norm_num
  proc i j :=
    if i = 0 then if j = 1 then (15 : ℝ) else if j = 2 then (13 : ℝ) else ⊤
    else if i = 1 then if j = 0 then (16 : ℝ) else if j = 4 then (13 : ℝ) else ⊤
    else if i = 2 then if j = 0 then (16 : ℝ) else if j = 1 then (15 : ℝ) else ⊤
    else if j = 0 then (16 : ℝ) else if j = 3 then (13 : ℝ) else ⊤
  proc_pos i j := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact WithTop.coe_lt_top _ | exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- Section 5 Example 1 instance (`r_4 = 8`). -/
abbrev ex1Inst : UnrelatedInstance (Fin 4) (Fin 5) := ex1Family 8 (by norm_num)

/-- Section 6 Example 1a instance (`r_4 = 0`). -/
abbrev ex1aInst : UnrelatedInstance (Fin 4) (Fin 5) := ex1Family 0 le_rfl

/-- Section 6 Example 1b instance (`r_4 = 6`). -/
abbrev ex1bInst : UnrelatedInstance (Fin 4) (Fin 5) := ex1Family 6 (by norm_num)

private lemma ex1Family_compat {r4 : ℝ} {hr4 : 0 ≤ r4} (i : Fin 4) (j : Fin 5)
    (hc : ex1Compat i j = true) : (ex1Family r4 hr4).proc i j ≠ ⊤ := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp [ex1Compat, ex1Family] at hc ⊢

private lemma ex1Family_procReal {r4 : ℝ} {hr4 : 0 ≤ r4} :
    (ex1Family r4 hr4).procReal 0 1 = 15 ∧ (ex1Family r4 hr4).procReal 0 2 = 13 ∧
    (ex1Family r4 hr4).procReal 1 0 = 16 ∧ (ex1Family r4 hr4).procReal 1 4 = 13 ∧
    (ex1Family r4 hr4).procReal 2 0 = 16 ∧ (ex1Family r4 hr4).procReal 2 1 = 15 ∧
    (ex1Family r4 hr4).procReal 3 0 = 16 ∧ (ex1Family r4 hr4).procReal 3 3 = 13 :=
  ⟨(ex1Family r4 hr4).procReal_coe (p := 15) rfl, (ex1Family r4 hr4).procReal_coe (p := 13) rfl,
   (ex1Family r4 hr4).procReal_coe (p := 16) rfl, (ex1Family r4 hr4).procReal_coe (p := 13) rfl,
   (ex1Family r4 hr4).procReal_coe (p := 16) rfl, (ex1Family r4 hr4).procReal_coe (p := 15) rfl,
   (ex1Family r4 hr4).procReal_coe (p := 16) rfl, (ex1Family r4 hr4).procReal_coe (p := 13) rfl⟩

private lemma ex1Family_forced {r4 : ℝ} {hr4 : 0 ≤ r4} (d : Distribution (ex1Family r4 hr4)) :
    d.timeMatrix 0 0 = 0 ∧ d.timeMatrix 0 3 = 0 ∧ d.timeMatrix 0 4 = 0 ∧
    d.timeMatrix 1 1 = 0 ∧ d.timeMatrix 1 2 = 0 ∧ d.timeMatrix 1 3 = 0 ∧
    d.timeMatrix 2 2 = 0 ∧ d.timeMatrix 2 3 = 0 ∧ d.timeMatrix 2 4 = 0 ∧
    d.timeMatrix 3 1 = 0 ∧ d.timeMatrix 3 2 = 0 ∧ d.timeMatrix 3 4 = 0 ∧
    d.timeMatrix 0 2 = 13 ∧ d.timeMatrix 1 4 = 13 ∧ d.timeMatrix 3 3 = 13 ∧
    d.timeMatrix 0 1 + d.timeMatrix 2 1 = 15 ∧
    d.timeMatrix 1 0 + d.timeMatrix 2 0 + d.timeMatrix 3 0 = 16 ∧
    d.x 0 2 = 1 ∧ d.x 1 4 = 1 ∧ d.x 3 3 = 1 := by
  have hz : ∀ i j, ex1Compat i j = false → d.x i j = 0 := fun i j h => by
    apply d.zero_of_top
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp [ex1Compat, ex1Family] at h ⊢
  have hx02 : d.x 0 2 = 1 := by
    have hs := d.sum_eq_one 2; rw [Fin.sum_univ_four] at hs
    have h1 := hz 1 2 rfl; have h2 := hz 2 2 rfl; have h3 := hz 3 2 rfl; linarith
  have hx14 : d.x 1 4 = 1 := by
    have hs := d.sum_eq_one 4; rw [Fin.sum_univ_four] at hs
    have h0 := hz 0 4 rfl; have h2 := hz 2 4 rfl; have h3 := hz 3 4 rfl; linarith
  have hx33 : d.x 3 3 = 1 := by
    have hs := d.sum_eq_one 3; rw [Fin.sum_univ_four] at hs
    have h0 := hz 0 3 rfl; have h1 := hz 1 3 rfl; have h2 := hz 2 3 rfl; linarith
  have hs1 : d.x 0 1 + d.x 2 1 = 1 := by
    have hs := d.sum_eq_one 1; rw [Fin.sum_univ_four] at hs
    have h1 := hz 1 1 rfl; have h3 := hz 3 1 rfl; linarith
  have hs0 : d.x 1 0 + d.x 2 0 + d.x 3 0 = 1 := by
    have hs := d.sum_eq_one 0; rw [Fin.sum_univ_four] at hs
    have h0 := hz 0 0 rfl; linarith
  have hpr := ex1Family_procReal (r4 := r4) (hr4 := hr4)
  refine ⟨d.timeMatrix_eq_zero_of_top rfl, d.timeMatrix_eq_zero_of_top rfl,
    d.timeMatrix_eq_zero_of_top rfl, d.timeMatrix_eq_zero_of_top rfl,
    d.timeMatrix_eq_zero_of_top rfl, d.timeMatrix_eq_zero_of_top rfl,
    d.timeMatrix_eq_zero_of_top rfl, d.timeMatrix_eq_zero_of_top rfl,
    d.timeMatrix_eq_zero_of_top rfl, d.timeMatrix_eq_zero_of_top rfl,
    d.timeMatrix_eq_zero_of_top rfl, d.timeMatrix_eq_zero_of_top rfl,
    ?_, ?_, ?_, ?_, ?_, hx02, hx14, hx33⟩
  · rw [Distribution.timeMatrix_eq, hx02, hpr.2.1]; ring
  · rw [Distribution.timeMatrix_eq, hx14, hpr.2.2.2.1]; ring
  · rw [Distribution.timeMatrix_eq, hx33, hpr.2.2.2.2.2.2.2]; ring
  · rw [Distribution.timeMatrix_eq, Distribution.timeMatrix_eq, hpr.1, hpr.2.2.2.2.2.1]; linarith
  · rw [Distribution.timeMatrix_eq, Distribution.timeMatrix_eq, Distribution.timeMatrix_eq,
      hpr.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.2.1]; linarith

/-- Helper constructor for distributions of `ex1Family r4 hr4` parameterized by processing times
`(t01, t10, t20, t30)` with `0 ≤ t01 ≤ 15` and `t10 + t20 + t30 = 16`. -/
noncomputable def ex1FamilyDist (r4 : ℝ) (hr4 : 0 ≤ r4) (t01 t10 t20 t30 : ℝ)
    (ht01 : 0 ≤ t01) (ht01' : t01 ≤ 15) (ht10 : 0 ≤ t10) (ht20 : 0 ≤ t20) (ht30 : 0 ≤ t30)
    (hsum : t10 + t20 + t30 = 16) : Distribution (ex1Family r4 hr4) where
  x i j :=
    if i = 0 ∧ j = 1 then t01 / 15
    else if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 0 then t10 / 16
    else if i = 1 ∧ j = 4 then 1
    else if i = 2 ∧ j = 0 then t20 / 16
    else if i = 2 ∧ j = 1 then (15 - t01) / 15
    else if i = 3 ∧ j = 0 then t30 / 16
    else if i = 3 ∧ j = 3 then 1
    else 0
  nonneg i j := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, and_true, and_false, ↓reduceIte] <;> linarith
  sum_eq_one j := by
    rw [Fin.sum_univ_four]
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, and_true, and_false, ↓reduceIte] <;> linarith
  zero_of_top i j h := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by simp [ex1Family])

private lemma ex1FamilyDist_timeMatrix_eq {r4 : ℝ} {hr4 : 0 ≤ r4} {t01 t10 t20 t30 : ℝ}
    {ht01 : 0 ≤ t01} {ht01' : t01 ≤ 15} {ht10 : 0 ≤ t10} {ht20 : 0 ≤ t20} {ht30 : 0 ≤ t30}
    {hsum : t10 + t20 + t30 = 16} (i : Fin 4) (j : Fin 5) :
    (ex1FamilyDist r4 hr4 t01 t10 t20 t30 ht01 ht01' ht10 ht20 ht30 hsum).timeMatrix i j =
      if i = 0 ∧ j = 1 then t01
      else if i = 0 ∧ j = 2 then 13
      else if i = 1 ∧ j = 0 then t10
      else if i = 1 ∧ j = 4 then 13
      else if i = 2 ∧ j = 0 then t20
      else if i = 2 ∧ j = 1 then 15 - t01
      else if i = 3 ∧ j = 0 then t30
      else if i = 3 ∧ j = 3 then 13
      else 0 := by
  have hpr := ex1Family_procReal (r4 := r4) (hr4 := hr4)
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | (rw [Distribution.timeMatrix_eq_zero_of_top _ rfl]; norm_num)
    | (rw [Distribution.timeMatrix_eq]
       simp only [ex1FamilyDist, hpr, Fin.reduceEq, and_true, and_false, ↓reduceIte]
       ring)

private def ex1MatrixN (D t01 t10 t20 t30 : ℕ) (i : Fin 4) (j : Fin 5) : ℕ :=
  if i = 0 ∧ j = 1 then t01
  else if i = 0 ∧ j = 2 then 13 * D
  else if i = 1 ∧ j = 0 then t10
  else if i = 1 ∧ j = 4 then 13 * D
  else if i = 2 ∧ j = 0 then t20
  else if i = 2 ∧ j = 1 then 15 * D - t01
  else if i = 3 ∧ j = 0 then t30
  else if i = 3 ∧ j = 3 then 13 * D
  else 0

/-! #### Section 6, Example 1b (`r_4 = 6`): unique `MILP` optimum vs. optimal schedule -/

/-- The unique `MILP`-optimal distribution for Example 1b (`r_4 = 6`), with exact objective value
`77 / 4 = 19.25` (`t_{13} = 13/4, t_{22} = 17/4, t_{32} = 11/2, t_{33} = 47/4, t_{42} = 25/4`). -/
noncomputable def ex1bMILPOptDist : Distribution ex1bInst :=
  ex1FamilyDist 6 (by norm_num) (13 / 4) (17 / 4) (11 / 2) (25 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma ex1b_milp_lower_and_unique {d : Distribution ex1bInst} {C : ℝ}
    (h : d.MILPFeasible C) :
    77 / 4 ≤ C ∧
      (C = 77 / 4 →
        d.timeMatrix 0 1 = 13 / 4 ∧ d.timeMatrix 1 0 = 17 / 4 ∧
        d.timeMatrix 2 0 = 11 / 2 ∧ d.timeMatrix 2 1 = 47 / 4 ∧
        d.timeMatrix 3 0 = 25 / 4) := by
  obtain ⟨hC0, hm, hj, h1'⟩ := (Distribution.milpFeasible_iff d C).mp h
  obtain ⟨h00, h03, h04, h11, h12, h13, h22, h23, h24, h31, h32, h34, h02, h14, h33, hJ1, hJ0,
    _, _, _⟩ := ex1Family_forced d
  have hC19 : 19 ≤ C := by
    have hj2 := hj 2
    rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_four] at hj2
    have hr2 : ex1bInst.release 2 = 6 := rfl
    rw [hr2] at hj2; linarith
  have hw : d.timeMatrix 3 0 ≤ C - 13 := by
    have hm3 := hm 3
    rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_five] at hm3; linarith
  have ha : d.timeMatrix 0 1 ≤ C - 16 := by
    by_cases hpos : 0 < d.x 0 1
    · have h01 := h1' 0 1 hpos
      have hf1 : (Finset.univ.filter fun l : Fin 5 => ex1bInst.release 1 ≤ ex1bInst.release l) =
          {1, 2, 4} := by
        ext l; rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
          simp [ex1bInst, ex1Family] <;> norm_num
      rw [hf1] at h01
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_singleton] at h01
      have hr1 : ex1bInst.release 1 = 3 := rfl
      rw [hr1] at h01; linarith
    · have hx0 : d.x 0 1 = 0 := le_antisymm (not_lt.mp hpos) (d.nonneg 0 1)
      have ht0 : d.timeMatrix 0 1 = 0 := by rw [Distribution.timeMatrix_eq, hx0, zero_mul]
      linarith
  have hu : d.timeMatrix 1 0 ≤ C - 15 := by
    by_cases hpos : 0 < d.x 1 0
    · have h10 := h1' 1 0 hpos
      have hf0 : (Finset.univ.filter fun l : Fin 5 => ex1bInst.release 0 ≤ ex1bInst.release l) =
          {0, 1, 2, 4} := by
        ext l; rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
          simp [ex1bInst, ex1Family] <;> norm_num
      rw [hf0] at h10
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_singleton] at h10
      have hr0 : ex1bInst.release 0 = 2 := rfl
      rw [hr0] at h10; linarith
    · have hx0 : d.x 1 0 = 0 := le_antisymm (not_lt.mp hpos) (d.nonneg 1 0)
      have ht0 : d.timeMatrix 1 0 = 0 := by rw [Distribution.timeMatrix_eq, hx0, zero_mul]
      linarith
  have hvb : d.timeMatrix 2 0 + d.timeMatrix 2 1 ≤ C - 2 := by
    by_cases hpos0 : 0 < d.x 2 0
    · have h20 := h1' 2 0 hpos0
      have hf0 : (Finset.univ.filter fun l : Fin 5 => ex1bInst.release 0 ≤ ex1bInst.release l) =
          {0, 1, 2, 4} := by
        ext l; rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
          simp [ex1bInst, ex1Family] <;> norm_num
      rw [hf0] at h20
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_singleton] at h20
      have hr0 : ex1bInst.release 0 = 2 := rfl
      rw [hr0] at h20; linarith
    · have hx0 : d.x 2 0 = 0 := le_antisymm (not_lt.mp hpos0) (d.nonneg 2 0)
      have ht0 : d.timeMatrix 2 0 = 0 := by rw [Distribution.timeMatrix_eq, hx0, zero_mul]
      by_cases hpos1 : 0 < d.x 2 1
      · have h21 := h1' 2 1 hpos1
        have hf1 : (Finset.univ.filter fun l : Fin 5 => ex1bInst.release 1 ≤ ex1bInst.release l) =
            {1, 2, 4} := by
          ext l; rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
            simp [ex1bInst, ex1Family] <;> norm_num
        rw [hf1] at h21
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton] at h21
        have hr1 : ex1bInst.release 1 = 3 := rfl
        rw [hr1] at h21; linarith
      · have hx1 : d.x 2 1 = 0 := le_antisymm (not_lt.mp hpos1) (d.nonneg 2 1)
        have ht1 : d.timeMatrix 2 1 = 0 := by rw [Distribution.timeMatrix_eq, hx1, zero_mul]
        linarith
  refine ⟨by linarith, fun hEq => ?_⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- In Example 1b (`r_4 = 6`), `ex1bMILPOptDist` is the unique `MILP`-optimal distribution,
attaining exact value `77 / 4 = 19.25`. -/
theorem ex1b_milp_optimal_unique :
    ex1bMILPOptDist.MILPOptimal (77 / 4) ∧
      ∀ (d : Distribution ex1bInst) (C : ℝ), d.MILPOptimal C →
        C = 77 / 4 ∧ d = ex1bMILPOptDist := by
  have hfeas : ex1bMILPOptDist.MILPFeasible (77 / 4) := by
    rw [Distribution.milpFeasible_iff]
    refine ⟨by norm_num, fun i => ?_, fun j => ?_, fun i j _ => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_five]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [ex1bMILPOptDist, ex1FamilyDist_timeMatrix_eq]; norm_num)
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_four]
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [ex1bMILPOptDist, ex1FamilyDist_timeMatrix_eq]; simp only [ex1bInst, ex1Family];
         norm_num)
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [ex1bMILPOptDist, ex1FamilyDist_timeMatrix_eq]
         simp only [ex1bInst, ex1Family]
         norm_num)
  have hopt : ex1bMILPOptDist.MILPOptimal (77 / 4) :=
    (Distribution.milpOptimal_iff _ _).mpr ⟨hfeas, fun _ _ h => (ex1b_milp_lower_and_unique h).1⟩
  refine ⟨hopt, fun d C hd => ?_⟩
  obtain ⟨hd_feas, hd_min⟩ := (Distribution.milpOptimal_iff d C).mp hd
  have hC : C = 77 / 4 := le_antisymm
    (hd_min ex1bMILPOptDist (77 / 4) hfeas) (ex1b_milp_lower_and_unique hd_feas).1
  obtain ⟨h01, h10, h20, h21, h30⟩ := (ex1b_milp_lower_and_unique hd_feas).2 hC
  obtain ⟨h00, h03, h04, h11, h12, h13, h22, h23, h24, h31, h32, h34, h02, h14, h33, _, _,
    _, _, _⟩ := ex1Family_forced d
  refine ⟨hC, ?_⟩
  ext i j
  rw [Distribution.x_eq_timeMatrix_mul_rate, Distribution.x_eq_timeMatrix_mul_rate]
  congr 1
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ex1bMILPOptDist, ex1FamilyDist_timeMatrix_eq, Fin.reduceEq, and_true, and_false,
      ↓reduceIte]; linarith)

/-- Every feasible schedule of Example 1b respecting `ex1bMILPOptDist` has makespan at least
`81 / 4 = 20.25`. -/
theorem ex1b_makespan_ge_81_div_4_of_milpOpt {S : Schedule (Fin 4) (Fin 5)}
    (hS : S.IsFeasible ex1bInst) (hresp : S.RespectsDistribution ex1bMILPOptDist) :
    81 / 4 ≤ S.makespan := by
  have hr := (Schedule.respectsDistribution_iff S ex1bMILPOptDist).mp hresp
  have ht02 : 0 < S.timeSpent 0 2 := by
    rw [hr 0 2, ex1bMILPOptDist, ex1FamilyDist_timeMatrix_eq]; norm_num
  have h6le : (6 : ℝ) ≤ S.makespan := by
    have hrel := hS.toIsValid.release_le_makespan_of_timeSpent_pos ht02
    simpa [ex1bInst, ex1Family] using hrel
  let sM : Finset (Fin 4) := {0, 1, 2}
  have hsplit := sum_machine_work_le_split hS.toIsValid sM h6le
  have hlhs : ∑ i ∈ sM, ∑ j : Fin 5, S.timeSpent i j = 203 / 4 := by
    simp only [sM, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, Fin.sum_univ_five, hr, ex1bMILPOptDist,
      ex1FamilyDist_timeMatrix_eq]
    norm_num
  have hcard : (sM.card : ℝ) = 3 := by
    have : sM.card = 3 := by decide
    exact_mod_cast this
  have hclip_sum :
      ∑ i ∈ sM, ∑ j : Fin 5, intervalListDuration (clipIntervals 0 6 (S.intervalsOn i j)) ≤ 8 := by
    rw [Finset.sum_comm, Fin.sum_univ_five]
    have hle_job : ∀ j : Fin 5,
        ∑ i ∈ sM, intervalListDuration (clipIntervals 0 6 (S.intervalsOn i j)) ≤
          intervalListDuration (clipIntervals 0 6 (S.jobIntervals j)) := fun j => by
      rw [← clip_job_sum_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => clip_intervalsOn_nonneg S 0 6 i j
    have hj0 : intervalListDuration (clipIntervals 0 6 (S.jobIntervals 0)) ≤ 4 := by
      have h := clip_job_duration_le_sub_release hS.toIsValid 0 (T := 6)
        (by simp [ex1bInst, ex1Family]; norm_num)
      norm_num [ex1bInst, ex1Family] at h; exact h
    have hj1 : intervalListDuration (clipIntervals 0 6 (S.jobIntervals 1)) ≤ 3 := by
      have h := clip_job_duration_le_sub_release hS.toIsValid 1 (T := 6)
        (by simp [ex1bInst, ex1Family]; norm_num)
      norm_num [ex1bInst, ex1Family] at h; exact h
    have hj2 : intervalListDuration (clipIntervals 0 6 (S.jobIntervals 2)) = 0 :=
      hS.toIsValid.clip_job_before_release_eq_zero 2 (T := 6) (by simp [ex1bInst, ex1Family])
    have hj4 : intervalListDuration (clipIntervals 0 6 (S.jobIntervals 4)) ≤ 1 := by
      have h := clip_job_duration_le_sub_release hS.toIsValid 4 (T := 6)
        (by simp [ex1bInst, ex1Family]; norm_num)
      norm_num [ex1bInst, ex1Family] at h; exact h
    have hj3 : ∑ i ∈ sM, intervalListDuration (clipIntervals 0 6 (S.intervalsOn i 3)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have htop : ex1bInst.proc i 3 = ⊤ := by
        simp only [sM, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> rfl
      have hnil : S.intervalsOn i 3 = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨b, hb, ⟨hbm, hbj⟩, rfl⟩ := Schedule.mem_intervalsOn_iff.mp hq
        exact hS.toIsValid.proc_ne_top b hb (hbm ▸ hbj ▸ htop)
      simp [hnil, clipIntervals_nil]
    linarith [hle_job 0, hle_job 1, hle_job 2, hle_job 4]
  rw [hlhs, hcard] at hsplit
  linarith

private def ex1bRelN (j : Fin 5) : ℕ :=
  if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 6 else if j = 3 then 0 else 5

private def ex1bOptBlocks : List (ScaledBlock 4 5) :=
  [⟨0, 1, 3, 7⟩, ⟨0, 2, 7, 20⟩,
   ⟨1, 0, 2, 5⟩, ⟨1, 4, 5, 15⟩, ⟨1, 0, 15, 17⟩, ⟨1, 4, 17, 20⟩,
   ⟨2, 0, 5, 7⟩, ⟨2, 1, 7, 18⟩, ⟨2, 0, 18, 20⟩,
   ⟨3, 3, 0, 7⟩, ⟨3, 0, 7, 14⟩, ⟨3, 3, 14, 20⟩]

private lemma ex1bOptBlocks_valid :
    scaledBlocksValid ex1bOptBlocks ex1bRelN ex1Compat = true := by decide

/-- Globally optimal makespan-20 schedule for Example 1b (`r_4 = 6`). -/
noncomputable def ex1bOptSchedule : Schedule (Fin 4) (Fin 5) :=
  scaledBlocksToSchedule 1 Nat.one_pos ex1bOptBlocks
    (scaledBlocksValid_start_lt_stop ex1bOptBlocks_valid)

/-- In Example 1b (`r_4 = 6`), the globally optimal makespan is `20`, achieved by
`ex1bOptSchedule`. -/
theorem ex1bOptSchedule_isOptimal :
    ex1bOptSchedule.IsOptimal ex1bInst ∧ ex1bOptSchedule.makespan = 20 := by
  let dOpt : Distribution ex1bInst :=
    ex1FamilyDist 6 (by norm_num) 4 5 4 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htm : ∀ i j, dOpt.timeMatrix i j = ((ex1MatrixN 1 4 5 4 7 i j : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    intro i j
    change (ex1FamilyDist 6 (by norm_num) 4 5 4 7 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).timeMatrix i j = _
    rw [ex1FamilyDist_timeMatrix_eq]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ex1MatrixN, Fin.reduceEq, and_true, and_false, ↓reduceIte]; norm_num)
  have hrel : ∀ j, ex1bInst.release j = (ex1bRelN j : ℝ) / ((1 : ℕ) : ℝ) := fun j => by
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ex1bInst, ex1Family, ex1bRelN]
  have hmat : scaledBlocksMatchesMatrix ex1bOptBlocks (ex1MatrixN 1 4 5 4 7) = true := by decide
  have hmak : scaledBlocksMakespanLe ex1bOptBlocks 20 = true := by decide
  obtain ⟨hfeas, _, hms⟩ := scaledBlocksToSchedule_sound (d := dOpt) Nat.one_pos
    hrel ex1Family_compat htm ex1bOptBlocks_valid hmat hmak
  change ex1bOptSchedule.IsFeasible ex1bInst at hfeas
  change ex1bOptSchedule.makespan ≤ ((20 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) at hms
  have hms20 : ex1bOptSchedule.makespan ≤ 20 := by simpa using hms
  have hlb : ∀ S' : Schedule (Fin 4) (Fin 5), S'.IsFeasible ex1bInst → 20 ≤ S'.makespan := by
    intro S' hS'
    obtain ⟨h00, h03, h04, h11, h12, h13, h22, h23, h24, h31, h32, h34, h02, h14, h33, hJ1, hJ0,
      _, _, _⟩ := ex1Family_forced (Schedule.toDistribution hS')
    have ht02 : 0 < S'.timeSpent 0 2 := by
      linarith [Schedule.toDistribution_timeMatrix hS' 0 2]
    have h6le : (6 : ℝ) ≤ S'.makespan := by
      have hr := hS'.toIsValid.release_le_makespan_of_timeSpent_pos ht02
      simpa [ex1bInst, ex1Family] using hr
    have hsplit := sum_machine_work_le_split hS'.toIsValid (Finset.univ : Finset (Fin 4)) h6le
    have hlhs : ∑ i : Fin 4, ∑ j : Fin 5, S'.timeSpent i j = 70 := by
      have htot : ∀ i j, S'.timeSpent i j = (Schedule.toDistribution hS').timeMatrix i j :=
        fun i j => (Schedule.toDistribution_timeMatrix hS' i j).symm
      simp_rw [htot]
      rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_five]
      linarith
    have hclip_sum :
        ∑ i : Fin 4, ∑ j : Fin 5, intervalListDuration (clipIntervals 0 6 (S'.intervalsOn i j)) ≤
          14 := by
      rw [Finset.sum_comm]
      simp_rw [clip_job_sum_eq]
      rw [Fin.sum_univ_five]
      have hj0 := clip_job_duration_le_sub_release hS'.toIsValid 0 (T := 6)
        (by simp [ex1bInst, ex1Family]; norm_num)
      have hj1 := clip_job_duration_le_sub_release hS'.toIsValid 1 (T := 6)
        (by simp [ex1bInst, ex1Family]; norm_num)
      have hj2 := hS'.toIsValid.clip_job_before_release_eq_zero 2 (T := 6)
        (by simp [ex1bInst, ex1Family])
      have hj3 := clip_job_duration_le_sub_release hS'.toIsValid 3 (T := 6)
        (by simp [ex1bInst, ex1Family])
      have hj4 := clip_job_duration_le_sub_release hS'.toIsValid 4 (T := 6)
        (by simp [ex1bInst, ex1Family]; norm_num)
      norm_num [ex1bInst, ex1Family] at hj0 hj1 hj3 hj4
      linarith
    have hcard : ((Finset.univ : Finset (Fin 4)).card : ℝ) = 4 := by norm_num
    rw [hlhs, hcard] at hsplit
    linarith
  exact ⟨(Schedule.isOptimal_iff ex1bInst _).mpr ⟨hfeas, fun S' hS' => by linarith [hlb S' hS']⟩,
    le_antisymm hms20 (hlb ex1bOptSchedule hfeas)⟩

/-- **Section 6 headline weakness theorem (`main.tex:800-803, 815-824`)**: there exists an
unrelated-machine instance (`ex1bInst`) that admits a globally optimal schedule (makespan `20`),
yet no globally optimal schedule respects any `MILP`-optimal distribution (unique `MILP` optimum
has value `77 / 4 = 19.25` and forces makespan `≥ 81 / 4 = 20.25`). -/
theorem exists_instance_no_opt_schedule_respects_milp_opt :
    ∃ (inst : UnrelatedInstance (Fin 4) (Fin 5)),
      (∃ S_opt : Schedule (Fin 4) (Fin 5), S_opt.IsOptimal inst) ∧
      (∀ (d : Distribution inst) (C : ℝ), d.MILPOptimal C →
        ∀ (S : Schedule (Fin 4) (Fin 5)), S.RespectsDistribution d → ¬ S.IsOptimal inst) := by
  refine ⟨ex1bInst, ⟨ex1bOptSchedule, ex1bOptSchedule_isOptimal.1⟩,
    fun d C hd S hresp hSopt => ?_⟩
  obtain ⟨_, rfl⟩ := ex1b_milp_optimal_unique.2 d C hd
  obtain ⟨hSfeas, hSmin⟩ := (Schedule.isOptimal_iff ex1bInst S).mp hSopt
  have hopt_feas :=
    ((Schedule.isOptimal_iff ex1bInst ex1bOptSchedule).mp ex1bOptSchedule_isOptimal.1).1
  have hge := ex1b_makespan_ge_81_div_4_of_milpOpt hSfeas hresp
  have hle := hSmin ex1bOptSchedule hopt_feas
  linarith [ex1bOptSchedule_isOptimal.2]

/-! #### Section 5, Example 1 (`r_4 = 8`): exact `LP2` optimum and Distributions 1–4 -/

private def ex1RelN (j : Fin 5) : ℕ :=
  if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 8 else if j = 3 then 0 else 5

private def ex1RelN2 (j : Fin 5) : ℕ :=
  if j = 0 then 4 else if j = 1 then 6 else if j = 2 then 16 else if j = 3 then 0 else 10

private lemma ex1Inst_rel_eq (j : Fin 5) :
    ex1Inst.release j = (ex1RelN j : ℝ) / ((1 : ℕ) : ℝ) := by
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [ex1Inst, ex1Family, ex1RelN]

private lemma ex1Inst_rel_eq2 (j : Fin 5) :
    ex1Inst.release j = (ex1RelN2 j : ℝ) / ((2 : ℕ) : ℝ) := by
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [ex1Inst, ex1Family, ex1RelN2]

/-- Every feasible schedule of Example 1 (`r_4 = 8`) has makespan at least `21`
(since `r_4 + p_{14} = 8 + 13 = 21`). -/
theorem ex1_makespan_ge_21 {S : Schedule (Fin 4) (Fin 5)} (hS : S.IsFeasible ex1Inst) :
    21 ≤ S.makespan := by
  have hlp3 := Schedule.lp3Feasible_toDistribution hS
  have hj2 := ((Distribution.lp3Feasible_iff _ _).mp hlp3).2.2 2
  obtain ⟨_, _, _, _, h12, _, h22, _, _, _, h32, _, h02, _, _, _, _, _, _, _⟩ :=
    ex1Family_forced (Schedule.toDistribution hS)
  rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_four] at hj2
  have hr2 : ex1Inst.release 2 = 8 := rfl
  rw [hr2] at hj2
  linarith

/-- The unique `LP2`-optimal distribution for Example 1 (`r_4 = 8`), attaining exact real-LP
value `35 / 2 = 17.5` (`t_{13}=9/2, t_{22}=9/2, t_{32}=7, t_{33}=21/2, t_{42}=9/2`). -/
noncomputable def ex1LP2OptDist : Distribution ex1Inst :=
  ex1FamilyDist 8 (by norm_num) (9 / 2) (9 / 2) 7 (9 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Distribution 1 of Example 1 (`main.tex:598-605`: `t_{13}=5, t_{22}=4, t_{32}=8, t_{42}=4`). -/
noncomputable def ex1Dist1 : Distribution ex1Inst :=
  ex1FamilyDist 8 (by norm_num) 5 4 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Distribution 2 of Example 1 (`main.tex:607-609`: `t_{13}=5, t_{22}=5, t_{32}=6, t_{42}=5`). -/
noncomputable def ex1Dist2 : Distribution ex1Inst :=
  ex1FamilyDist 8 (by norm_num) 5 5 6 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Distribution 3 of Example 1 (`main.tex:623-630`: `t_{13}=5, t_{22}=5, t_{32}=4, t_{42}=7`). -/
noncomputable def ex1Dist3 : Distribution ex1Inst :=
  ex1FamilyDist 8 (by norm_num) 5 5 4 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Distribution 4 of Example 1 (`main.tex:632-641`: `t_{13}=5, t_{22}=5, t_{32}=3, t_{42}=8`). -/
noncomputable def ex1Dist4 : Distribution ex1Inst :=
  ex1FamilyDist 8 (by norm_num) 5 5 3 8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def ex1LP2OptBlocks2 : List (ScaledBlock 4 5) :=
  [⟨0, 1, 7, 16⟩, ⟨0, 2, 16, 42⟩,
   ⟨1, 0, 4, 7⟩, ⟨1, 4, 10, 36⟩, ⟨1, 0, 36, 42⟩,
   ⟨2, 0, 7, 21⟩, ⟨2, 1, 21, 42⟩,
   ⟨3, 3, 0, 21⟩, ⟨3, 0, 21, 30⟩, ⟨3, 3, 30, 35⟩]

private def ex1Dist1Blocks : List (ScaledBlock 4 5) :=
  [⟨0, 1, 3, 8⟩, ⟨0, 2, 8, 21⟩,
   ⟨1, 0, 2, 3⟩, ⟨1, 4, 5, 18⟩, ⟨1, 0, 18, 21⟩,
   ⟨2, 0, 3, 11⟩, ⟨2, 1, 11, 21⟩,
   ⟨3, 3, 0, 11⟩, ⟨3, 0, 11, 15⟩, ⟨3, 3, 15, 17⟩]

private def ex1Dist2Blocks : List (ScaledBlock 4 5) :=
  [⟨0, 1, 3, 8⟩, ⟨0, 2, 8, 21⟩,
   ⟨1, 0, 2, 5⟩, ⟨1, 4, 5, 18⟩, ⟨1, 0, 18, 20⟩,
   ⟨2, 0, 5, 11⟩, ⟨2, 1, 11, 21⟩,
   ⟨3, 3, 0, 11⟩, ⟨3, 0, 11, 16⟩, ⟨3, 3, 16, 18⟩]

private def ex1Dist3Blocks : List (ScaledBlock 4 5) :=
  [⟨0, 1, 3, 8⟩, ⟨0, 2, 8, 21⟩,
   ⟨1, 0, 2, 7⟩, ⟨1, 4, 7, 20⟩,
   ⟨2, 0, 7, 11⟩, ⟨2, 1, 11, 21⟩,
   ⟨3, 3, 0, 13⟩, ⟨3, 0, 13, 20⟩]

private def ex1Dist4Blocks : List (ScaledBlock 4 5) :=
  [⟨0, 1, 3, 8⟩, ⟨0, 2, 8, 21⟩,
   ⟨1, 0, 2, 7⟩, ⟨1, 4, 7, 20⟩,
   ⟨2, 0, 7, 10⟩, ⟨2, 1, 10, 20⟩,
   ⟨3, 3, 0, 10⟩, ⟨3, 0, 10, 18⟩, ⟨3, 3, 18, 21⟩]

/-- In Example 1 (`r_4 = 8`), the unique `LP2`-optimal distribution has value `35 / 2 = 17.5`
(tighter than the integer-rounded `18` in `main.tex:596-597`), AND it admits a globally optimal
makespan-21 schedule (note `main.tex:614-616`; the general `LP2`/`LP3` weakness theorem holds
unconditionally via Example 2). -/
theorem ex1_lp2Opt_unique_and_admits_opt_schedule :
    ex1LP2OptDist.LP2Optimal (35 / 2) ∧
    (∀ (d : Distribution ex1Inst) (C : ℝ), d.LP2Optimal C → C = 35 / 2 ∧ d = ex1LP2OptDist) ∧
    ∃ S : Schedule (Fin 4) (Fin 5),
      S.IsOptimal ex1Inst ∧ S.RespectsDistribution ex1LP2OptDist ∧ S.makespan = 21 := by
  have htm2 : ∀ i j, ex1LP2OptDist.timeMatrix i j =
      ((ex1MatrixN 2 9 9 14 9 i j : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := fun i j => by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ex1LP2OptDist, ex1FamilyDist_timeMatrix_eq, ex1MatrixN] <;> norm_num
  have hlb : ∀ (d : Distribution ex1Inst) (C : ℝ), d.LP2Feasible C → 35 / 2 ≤ C := by
    intro d C h
    obtain ⟨_, hm, _⟩ := (Distribution.lp2Feasible_iff d C).mp h
    obtain ⟨h00, h03, h04, h11, h12, h13, h22, h23, h24, h31, h32, h34, h02, h14, h33, hJ1, hJ0,
      _, _, _⟩ := ex1Family_forced d
    have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2; have hm3 := hm 3
    rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_five] at hm0 hm1 hm2 hm3
    linarith
  have hlp2 : ex1LP2OptDist.LP2Feasible (35 / 2) := by
    rw [Distribution.lp2Feasible_iff]
    refine ⟨by norm_num, fun i => ?_, fun j => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_five]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp only [ex1LP2OptDist, ex1FamilyDist_timeMatrix_eq] <;> norm_num
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_four]
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
        simp only [ex1LP2OptDist, ex1FamilyDist_timeMatrix_eq] <;> norm_num
  have hopt : ex1LP2OptDist.LP2Optimal (35 / 2) :=
    (Distribution.lp2Optimal_iff _ _).mpr ⟨hlp2, hlb⟩
  have huniq : ∀ (d : Distribution ex1Inst) (C : ℝ), d.LP2Optimal C →
      C = 35 / 2 ∧ d = ex1LP2OptDist := by
    intro d C hd
    obtain ⟨hd_feas, hd_min⟩ := (Distribution.lp2Optimal_iff d C).mp hd
    have hC : C = 35 / 2 := le_antisymm (hd_min ex1LP2OptDist (35 / 2) hlp2) (hlb d C hd_feas)
    subst hC
    obtain ⟨_, hm, _⟩ := (Distribution.lp2Feasible_iff d (35 / 2)).mp hd_feas
    obtain ⟨h00, h03, h04, h11, h12, h13, h22, h23, h24, h31, h32, h34, h02, h14, h33, hJ1, hJ0,
      _, _, _⟩ := ex1Family_forced d
    have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2; have hm3 := hm 3
    rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_five] at hm0 hm1 hm2 hm3
    refine ⟨rfl, ?_⟩
    ext i j
    rw [Distribution.x_eq_timeMatrix_mul_rate, Distribution.x_eq_timeMatrix_mul_rate]
    congr 1
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ex1LP2OptDist, ex1FamilyDist_timeMatrix_eq, Fin.reduceEq, and_true, and_false,
        ↓reduceIte]; linarith)
  have hv : scaledBlocksValid ex1LP2OptBlocks2 ex1RelN2 ex1Compat = true := by decide
  have hmat : scaledBlocksMatchesMatrix ex1LP2OptBlocks2 (ex1MatrixN 2 9 9 14 9) = true := by decide
  have hmak : scaledBlocksMakespanLe ex1LP2OptBlocks2 42 = true := by decide
  obtain ⟨hfeas, hresp, hms⟩ := scaledBlocksToSchedule_sound (d := ex1LP2OptDist)
    (by decide : 0 < 2) ex1Inst_rel_eq2 ex1Family_compat htm2 hv hmat hmak
  have hms21 :
      (scaledBlocksToSchedule 2 (by decide) ex1LP2OptBlocks2
        (scaledBlocksValid_start_lt_stop hv)).makespan = 21 := by
    have hle : (scaledBlocksToSchedule 2 (by decide) ex1LP2OptBlocks2
        (scaledBlocksValid_start_lt_stop hv)).makespan ≤ 21 := by
      have : ((42 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 21 := by norm_num
      linarith
    exact le_antisymm hle (ex1_makespan_ge_21 hfeas)
  exact ⟨hopt, huniq, _, (Schedule.isOptimal_iff ex1Inst _).mpr ⟨hfeas, fun S' hS' => by
    linarith [ex1_makespan_ge_21 hS']⟩, hresp, hms21⟩

/-- Distribution 1 of Example 1 admits a globally optimal makespan-21 schedule (improving on the
makespan-24 schedule of `main.tex:603-605`, Fig. 2b). -/
theorem ex1Dist1_admits_opt_schedule :
    ∃ S : Schedule (Fin 4) (Fin 5),
      S.IsOptimal ex1Inst ∧ S.RespectsDistribution ex1Dist1 ∧ S.makespan = 21 := by
  have htm1 : ∀ i j, ex1Dist1.timeMatrix i j =
      ((ex1MatrixN 1 5 4 8 4 i j : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := fun i j => by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ex1Dist1, ex1FamilyDist_timeMatrix_eq, ex1MatrixN] <;> norm_num
  have hv : scaledBlocksValid ex1Dist1Blocks ex1RelN ex1Compat = true := by decide
  have hmat : scaledBlocksMatchesMatrix ex1Dist1Blocks (ex1MatrixN 1 5 4 8 4) = true := by decide
  have hmak : scaledBlocksMakespanLe ex1Dist1Blocks 21 = true := by decide
  obtain ⟨hfeas, hresp, hms⟩ := scaledBlocksToSchedule_sound (d := ex1Dist1) Nat.one_pos
    ex1Inst_rel_eq ex1Family_compat htm1 hv hmat hmak
  have hms21 :
      (scaledBlocksToSchedule 1 Nat.one_pos ex1Dist1Blocks
        (scaledBlocksValid_start_lt_stop hv)).makespan = 21 :=
    le_antisymm (by simpa using hms) (ex1_makespan_ge_21 hfeas)
  exact ⟨_, (Schedule.isOptimal_iff ex1Inst _).mpr ⟨hfeas, fun S' hS' => by
    linarith [ex1_makespan_ge_21 hS']⟩, hresp, hms21⟩

/-- Release times of `ex1Inst` (`r = (2, 3, 8, 0, 5)`). -/
theorem ex1Inst_release_eq (j : Fin 5) :
    ex1Inst.release j =
      if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 8 else if j = 3 then 0 else 5 := by
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> norm_num [ex1Inst, ex1Family]

/-- Compatible machine-job pairs of `ex1Inst` have finite processing times. -/
theorem ex1Inst_proc_ne_top {i : Fin 4} {j : Fin 5}
    (h : (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 4)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (i = 3 ∧ (j = 0 ∨ j = 3))) :
    ex1Inst.proc i j ≠ ⊤ := by
  apply ex1Family_compat
  simp [ex1Compat, h]

/-- Processing-time matrix of Distribution 2 of Example 1 (`t = (5, 5, 6, 5)`). -/
theorem ex1Dist2_timeMatrix_eq (i : Fin 4) (j : Fin 5) :
    ex1Dist2.timeMatrix i j =
      if i = 0 ∧ j = 1 then 5
      else if i = 0 ∧ j = 2 then 13
      else if i = 1 ∧ j = 0 then 5
      else if i = 1 ∧ j = 4 then 13
      else if i = 2 ∧ j = 0 then 6
      else if i = 2 ∧ j = 1 then 10
      else if i = 3 ∧ j = 0 then 5
      else if i = 3 ∧ j = 3 then 13
      else 0 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ex1Dist2, ex1FamilyDist_timeMatrix_eq]; norm_num)

/-- Processing-time matrix of Distribution 3 of Example 1 (`t = (5, 5, 4, 7)`). -/
theorem ex1Dist3_timeMatrix_eq (i : Fin 4) (j : Fin 5) :
    ex1Dist3.timeMatrix i j =
      if i = 0 ∧ j = 1 then 5
      else if i = 0 ∧ j = 2 then 13
      else if i = 1 ∧ j = 0 then 5
      else if i = 1 ∧ j = 4 then 13
      else if i = 2 ∧ j = 0 then 4
      else if i = 2 ∧ j = 1 then 10
      else if i = 3 ∧ j = 0 then 7
      else if i = 3 ∧ j = 3 then 13
      else 0 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ex1Dist3, ex1FamilyDist_timeMatrix_eq]; norm_num)

/-- Distribution 2 of Example 1 admits a globally optimal makespan-21 schedule (improving on the
makespan-23 schedule of `main.tex:608-609`, Fig. 2d / Table 3). -/
theorem ex1Dist2_admits_opt_schedule :
    ∃ S : Schedule (Fin 4) (Fin 5),
      S.IsOptimal ex1Inst ∧ S.RespectsDistribution ex1Dist2 ∧ S.makespan = 21 := by
  have htm1 : ∀ i j, ex1Dist2.timeMatrix i j =
      ((ex1MatrixN 1 5 5 6 5 i j : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := fun i j => by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ex1Dist2, ex1FamilyDist_timeMatrix_eq, ex1MatrixN] <;> norm_num
  have hv : scaledBlocksValid ex1Dist2Blocks ex1RelN ex1Compat = true := by decide
  have hmat : scaledBlocksMatchesMatrix ex1Dist2Blocks (ex1MatrixN 1 5 5 6 5) = true := by decide
  have hmak : scaledBlocksMakespanLe ex1Dist2Blocks 21 = true := by decide
  obtain ⟨hfeas, hresp, hms⟩ := scaledBlocksToSchedule_sound (d := ex1Dist2) Nat.one_pos
    ex1Inst_rel_eq ex1Family_compat htm1 hv hmat hmak
  have hms21 :
      (scaledBlocksToSchedule 1 Nat.one_pos ex1Dist2Blocks
        (scaledBlocksValid_start_lt_stop hv)).makespan = 21 :=
    le_antisymm (by simpa using hms) (ex1_makespan_ge_21 hfeas)
  exact ⟨_, (Schedule.isOptimal_iff ex1Inst _).mpr ⟨hfeas, fun S' hS' => by
    linarith [ex1_makespan_ge_21 hS']⟩, hresp, hms21⟩

/-- Distribution 3 of Example 1 admits a globally optimal no-split makespan-21 schedule
(`main.tex:623-630`, Fig. 2e). -/
theorem ex1Dist3_admits_opt_schedule :
    ∃ S : Schedule (Fin 4) (Fin 5),
      S.IsOptimal ex1Inst ∧ S.RespectsDistribution ex1Dist3 ∧ S.IsNoSplit ∧ S.makespan = 21 := by
  have htm1 : ∀ i j, ex1Dist3.timeMatrix i j =
      ((ex1MatrixN 1 5 5 4 7 i j : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := fun i j => by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ex1Dist3, ex1FamilyDist_timeMatrix_eq, ex1MatrixN] <;> norm_num
  have hv : scaledBlocksValid ex1Dist3Blocks ex1RelN ex1Compat = true := by decide
  have hmat : scaledBlocksMatchesMatrix ex1Dist3Blocks (ex1MatrixN 1 5 5 4 7) = true := by decide
  have hmak : scaledBlocksMakespanLe ex1Dist3Blocks 21 = true := by decide
  have h1 : scaledBlocksAtMostOnePerPair ex1Dist3Blocks = true := by decide
  obtain ⟨hfeas, hresp, hms⟩ := scaledBlocksToSchedule_sound (d := ex1Dist3) Nat.one_pos
    ex1Inst_rel_eq ex1Family_compat htm1 hv hmat hmak
  have hns := scaledBlocksToSchedule_isNoSplit Nat.one_pos
    (scaledBlocksValid_start_lt_stop hv) hfeas.toIsValid h1
  have hms21 :
      (scaledBlocksToSchedule 1 Nat.one_pos ex1Dist3Blocks
        (scaledBlocksValid_start_lt_stop hv)).makespan = 21 :=
    le_antisymm (by simpa using hms) (ex1_makespan_ge_21 hfeas)
  exact ⟨_, (Schedule.isOptimal_iff ex1Inst _).mpr ⟨hfeas, fun S' hS' => by
    linarith [ex1_makespan_ge_21 hS']⟩, hresp, hns, hms21⟩

/-- Distribution 4 of Example 1 (`main.tex:632-641, 779-780`, Fig. 2f) is optimal for both `LP3`
and `MILP` at value `21`, and admits a globally optimal makespan-21 schedule that splits Job 5
on Machine 4 (`¬ IsNoSplit`). -/
theorem ex1Dist4_lp3_milp_optimal_and_splits :
    ex1Dist4.LP3Optimal 21 ∧ ex1Dist4.MILPOptimal 21 ∧
    ∃ S : Schedule (Fin 4) (Fin 5),
      S.IsOptimal ex1Inst ∧ S.RespectsDistribution ex1Dist4 ∧ ¬ S.IsNoSplit ∧ S.makespan = 21 := by
  have htm1 : ∀ i j, ex1Dist4.timeMatrix i j =
      ((ex1MatrixN 1 5 5 3 8 i j : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := fun i j => by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ex1Dist4, ex1FamilyDist_timeMatrix_eq, ex1MatrixN] <;> norm_num
  have hv : scaledBlocksValid ex1Dist4Blocks ex1RelN ex1Compat = true := by decide
  have hmat : scaledBlocksMatchesMatrix ex1Dist4Blocks (ex1MatrixN 1 5 5 3 8) = true := by decide
  have hmak : scaledBlocksMakespanLe ex1Dist4Blocks 21 = true := by decide
  obtain ⟨hfeas, hresp, hms⟩ := scaledBlocksToSchedule_sound (d := ex1Dist4) Nat.one_pos
    ex1Inst_rel_eq ex1Family_compat htm1 hv hmat hmak
  let S := scaledBlocksToSchedule 1 Nat.one_pos ex1Dist4Blocks (scaledBlocksValid_start_lt_stop hv)
  have hms21 : S.makespan = 21 := le_antisymm (by simpa using hms) (ex1_makespan_ge_21 hfeas)
  have hmilp21 : ex1Dist4.MILPFeasible 21 := by
    have hmilpS := Schedule.milpFeasible_toDistribution hfeas
    rw [hms21] at hmilpS
    have hdeq : Schedule.toDistribution hfeas = ex1Dist4 := by
      ext i j
      rw [Distribution.x_eq_timeMatrix_mul_rate, Schedule.toDistribution_timeMatrix,
        (Schedule.respectsDistribution_iff _ _).mp hresp i j,
        ← Distribution.x_eq_timeMatrix_mul_rate]
    rwa [hdeq] at hmilpS
  have hlp3_lb : ∀ (d' : Distribution ex1Inst) (C' : ℝ), d'.LP3Feasible C' → 21 ≤ C' := by
    intro d' C' h'
    have hj2 := ((Distribution.lp3Feasible_iff d' C').mp h').2.2 2
    obtain ⟨_, _, _, _, h12, _, h22, _, _, _, h32, _, h02, _, _, _, _, _, _, _⟩ :=
      ex1Family_forced d'
    rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_four] at hj2
    have hr2 : ex1Inst.release 2 = 8 := rfl
    rw [hr2] at hj2; linarith
  have hnot_ns : ¬ S.IsNoSplit := by
    refine not_isNoSplit_of_gap 3 3 (t₁ := 5) (t₂ := 14) (t₃ := 19) (by norm_num) (by norm_num)
      (mem_scaledBlocksToSchedule_activeSet (b := ⟨3, 3, 0, 10⟩)
        (by simp [ex1Dist4Blocks]) (by norm_num))
      (mem_scaledBlocksToSchedule_activeSet (b := ⟨3, 3, 18, 21⟩)
        (by simp [ex1Dist4Blocks]) (by norm_num))
      (not_mem_scaledBlocksToSchedule_activeSet fun b hb hm hj => ?_)
    simp only [ex1Dist4Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (left; linarith) | (right; linarith) | simp at hm hj
  refine ⟨(Distribution.lp3Optimal_iff _ _).mpr
      ⟨Distribution.lp3Feasible_of_milpFeasible hmilp21, hlp3_lb⟩,
    (Distribution.milpOptimal_iff _ _).mpr
      ⟨hmilp21, fun d' C' h' => hlp3_lb d' C' (Distribution.lp3Feasible_of_milpFeasible h')⟩,
    S, (Schedule.isOptimal_iff ex1Inst S).mpr ⟨hfeas, fun S' hS' => by
      linarith [ex1_makespan_ge_21 hS']⟩, hresp, hnot_ns, hms21⟩

/-! #### Section 6, Example 1a (`r_4 = 0`): feasible makespan-20 schedule splitting Job 4 -/

private def ex1aRelN (j : Fin 5) : ℕ :=
  if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 0 else if j = 3 then 0 else 5

private def ex1aFig5aBlocks : List (ScaledBlock 4 5) :=
  [⟨0, 2, 0, 3⟩, ⟨0, 1, 3, 10⟩, ⟨0, 2, 10, 20⟩,
   ⟨1, 0, 2, 5⟩, ⟨1, 4, 5, 18⟩, ⟨1, 0, 18, 20⟩,
   ⟨2, 0, 5, 10⟩, ⟨2, 1, 10, 18⟩,
   ⟨3, 3, 0, 10⟩, ⟨3, 0, 10, 16⟩, ⟨3, 3, 16, 19⟩]

/-- **Section 6, Example 1a (`main.tex:808-813`, Fig. 5a)**: when `r_4 = 0`, Job 4 can be split
around Job 3 on Machine 1 (`t_{13} = 7`), giving a feasible schedule of makespan `20` that is
not no-split (`¬ IsNoSplit`). -/
theorem ex1a_fig5a_feasible :
    ∃ S : Schedule (Fin 4) (Fin 5),
      S.IsFeasible ex1aInst ∧ ¬ S.IsNoSplit ∧ S.makespan ≤ 20 := by
  let d1a : Distribution ex1aInst :=
    ex1FamilyDist 0 le_rfl 7 5 5 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htm : ∀ i j, d1a.timeMatrix i j = ((ex1MatrixN 1 7 5 5 6 i j : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    intro i j
    change (ex1FamilyDist 0 le_rfl 7 5 5 6 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).timeMatrix i j = _
    rw [ex1FamilyDist_timeMatrix_eq]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ex1MatrixN, Fin.reduceEq, and_true, and_false, ↓reduceIte]; norm_num)
  have hrel : ∀ j, ex1aInst.release j = (ex1aRelN j : ℝ) / ((1 : ℕ) : ℝ) := fun j => by
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ex1aInst, ex1Family, ex1aRelN]
  have hv : scaledBlocksValid ex1aFig5aBlocks ex1aRelN ex1Compat = true := by decide
  have hmat : scaledBlocksMatchesMatrix ex1aFig5aBlocks (ex1MatrixN 1 7 5 5 6) = true := by decide
  have hmak : scaledBlocksMakespanLe ex1aFig5aBlocks 20 = true := by decide
  obtain ⟨hfeas, _, hms⟩ := scaledBlocksToSchedule_sound (d := d1a) Nat.one_pos
    hrel ex1Family_compat htm hv hmat hmak
  let S := scaledBlocksToSchedule 1 Nat.one_pos ex1aFig5aBlocks (scaledBlocksValid_start_lt_stop hv)
  have hnot_ns : ¬ S.IsNoSplit := by
    refine not_isNoSplit_of_gap 0 2 (t₁ := 1) (t₂ := 5) (t₃ := 12) (by norm_num) (by norm_num)
      (mem_scaledBlocksToSchedule_activeSet (b := ⟨0, 2, 0, 3⟩)
        (by simp [ex1aFig5aBlocks]) (by norm_num))
      (mem_scaledBlocksToSchedule_activeSet (b := ⟨0, 2, 10, 20⟩)
        (by simp [ex1aFig5aBlocks]) (by norm_num))
      (not_mem_scaledBlocksToSchedule_activeSet fun b hb hm hj => ?_)
    simp only [ex1aFig5aBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (left; linarith) | (right; linarith) | simp at hm hj
  exact ⟨S, hfeas, hnot_ns, by simpa using hms⟩

end Papers.arxiv_2205_02351
