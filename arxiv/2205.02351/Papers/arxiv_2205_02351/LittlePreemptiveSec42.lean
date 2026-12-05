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

public import Papers.arxiv_2205_02351.LittlePreemptive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Counterexamples and Section 4.2 Results

This module formalizes the Section 4.1 sharpness counterexamples and Section 4.2
(`main.tex:461-486`, Abstract `main.tex:100-104`, Intro `main.tex:182-186`) of Nodari Vakhania,
*On Preemptive Scheduling of Unrelated Machines Using Linear Programming* (`arXiv:2205.02351`):

* `section_4_1_preemptions_not_imply_atMostOnePerMachine`: `m = 4` LP2-optimal counterexample
  showing `distPreemptions ≤ m - 1` and `preemptedPartCount ≤ m` do not imply at most one
  preempted part per machine (`main.tex:429-430`).
* `section_4_1_counterexample_two_m_minus_four`: `m = 3` counterexample refuting the paper's
  `2 m - 4` preemption bound (`main.tex:433, 454-458`) both for the literal procedure (which
  attains `4 = 2 m - 2 > 2`) and existentially over all optimal schedules (every optimal schedule
  on the tight `m = 3` instance has `≥ 3 = 2 m - 3 > 2` preemptions).
* `section_4_2_preempted_complete_by_bound`: under `LP3Feasible d C` and at most one preempted
  part per machine, scheduling each preempted job from its release time finishes all preempted
  jobs by time `C` (`main.tex:482-485`).
* `section_4_2_not_optimal_for_lp3_and_milp`: counterexample refuting the abstract/introduction
  optimality claim (`main.tex:100-104, 182-186`): on a 2-machine, 3-job instance, the unique
  LP3- and MILP-optimal distribution (`C_max = 10`, `1 = m - 1` preemption, at most one
  preempted part per machine) has global optimal makespan `12.5 > 10`, and any feasible schedule
  extending the Section 4.2 placement of the preempted job has makespan `≥ 15 > 12.5`.

## Main results

* `section_4_1_preemptions_not_imply_atMostOnePerMachine`.
* `section_4_1_counterexample_two_m_minus_four`.
* `section_4_2_preempted_complete_by_bound`.
* `section_4_2_not_optimal_for_lp3_and_milp`.
-/

public section

namespace Papers.arxiv_2205_02351

open Finset

/-! ### Section 4.1 counterexamples (lines 429–430 and `2 m - 4` bound) -/

/-- Counterexample to the implication in `main.tex:429-430`: on `m = 4` machines and `n = 2`
simultaneously released jobs (`p_{i,j} = 2`), an `LP2`-optimal distribution (`C_max = 2`) has
`2 ≤ 4 - 1` preemptions and `4 ≤ 4` preempted job parts, yet assigns two preempted job parts to
machine 0 (violating `AtMostOnePreemptedPerMachine`). -/
theorem section_4_1_preemptions_not_imply_atMostOnePerMachine :
    ∃ (inst : UnrelatedInstance (Fin 4) (Fin 2)) (d : Distribution inst),
      inst.SimultaneousRelease ∧ d.LP2Optimal 2 ∧
      d.distPreemptions ≤ 4 - 1 ∧ d.preemptedPartCount ≤ 4 ∧
      ¬ d.AtMostOnePreemptedPerMachine := by
  classical
  let inst : UnrelatedInstance (Fin 4) (Fin 2) :=
    { release := fun _ => 0
      release_nonneg := fun _ => le_rfl
      proc := fun _ _ => ((2 : ℝ) : WithTop ℝ)
      proc_pos := fun _ _ => by norm_num }
  let d : Distribution inst :=
    { x := fun i _ => if i = 0 ∨ i = 1 then (1 / 2 : ℝ) else 0
      nonneg := fun i _ => by split_ifs <;> norm_num
      sum_eq_one := fun _ => by rw [Fin.sum_univ_four]; norm_num
      zero_of_top := fun _ _ h => absurd h WithTop.coe_ne_top }
  have htm : ∀ i j, d.timeMatrix i j = if i = 0 ∨ i = 1 then 1 else 0 := by
    intro i j
    rw [Distribution.timeMatrix_eq, UnrelatedInstance.procReal_coe _ (rfl : inst.proc i j = _)]
    dsimp [d]; split_ifs <;> norm_num
  have hLP2 : d.LP2Optimal 2 := by
    rw [Distribution.lp2Optimal_iff, Distribution.lp2Feasible_iff]
    refine ⟨⟨by norm_num, fun i => ?_, fun j => ?_⟩, fun d' C' h' => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_two, htm, htm]
      split_ifs <;> norm_num
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_four, htm, htm, htm, htm]
      norm_num
    · have hjl := ((Distribution.lp2Feasible_iff d' C').mp h').2.2 0
      rw [Distribution.jobLoad_eq_sum] at hjl
      have hsum : ∑ i : Fin 4, d'.timeMatrix i 0 = 2 := by
        have hpr : ∀ i : Fin 4, d'.timeMatrix i 0 = d'.x i 0 * 2 := fun i => by
          rw [Distribution.timeMatrix_eq,
            UnrelatedInstance.procReal_coe _ (rfl : inst.proc i 0 = _)]
        simp_rw [hpr, ← Finset.sum_mul, d'.sum_eq_one, one_mul]
      linarith
  have hcard : ∀ j : Fin 2, d.activeMachinesCard j = 2 := by
    intro j
    rw [d.activeMachinesCard_eq j]
    have heq : (Finset.univ.filter fun i : Fin 4 => 0 < d.timeMatrix i j) = {0, 1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, htm]
      fin_cases i <;> norm_num
    rw [heq]; decide
  have hpre : d.distPreemptions = 2 := by
    rw [d.distPreemptions_eq_sum, Fin.sum_univ_two, hcard 0, hcard 1]
  have hparts : d.preemptedPartCount = 4 := by
    rw [d.preemptedPartCount_eq_sum]
    have hp : ∀ j : Fin 2, d.IsPreemptedJob j := fun j =>
      (d.isPreemptedJob_iff j).mpr ⟨0, 1, by decide, by rw [htm]; norm_num, by rw [htm]; norm_num⟩
    rw [Fin.sum_univ_two]
    simp only [hp 0, hp 1, ↓reduceIte, hcard 0, hcard 1]
  have hnot1 : ¬ d.AtMostOnePreemptedPerMachine := by
    intro h1
    have hp0 : d.IsPreemptedPart 0 0 := (d.isPreemptedPart_iff 0 0).mpr
      ⟨(d.isPreemptedJob_iff 0).mpr
        ⟨0, 1, by decide, by rw [htm]; norm_num, by rw [htm]; norm_num⟩, by rw [htm]; norm_num⟩
    have hp1 : d.IsPreemptedPart 0 1 := (d.isPreemptedPart_iff 0 1).mpr
      ⟨(d.isPreemptedJob_iff 1).mpr
        ⟨0, 1, by decide, by rw [htm]; norm_num, by rw [htm]; norm_num⟩, by rw [htm]; norm_num⟩
    have := (d.atMostOnePreemptedPerMachine_iff.mp h1) 0 0 1 hp0 hp1
    exact absurd this (by decide)
  exact ⟨inst, d, (UnrelatedInstance.simultaneousRelease_iff inst).mpr fun _ => rfl, hLP2,
    by omega, by omega, hnot1⟩

private def sec41Proc1 : Fin 3 → Fin 4 → WithTop ℝ := fun i j =>
  if j = 0 then ((10 : ℝ) : WithTop ℝ)
  else if j = 1 then if i = 0 then ((7 : ℝ) : WithTop ℝ) else ⊤
  else if j = 2 then if i = 1 then ((7 : ℝ) : WithTop ℝ) else ⊤
  else if i = 2 then ((6 : ℝ) : WithTop ℝ) else ⊤

private def sec41Inst1 : UnrelatedInstance (Fin 3) (Fin 4) where
  release := fun _ => 0
  release_nonneg := fun _ => le_rfl
  proc := sec41Proc1
  proc_pos i j := by
    fin_cases i <;> fin_cases j <;> simp [sec41Proc1]

private noncomputable def sec41Dist1 : Distribution sec41Inst1 where
  x i j :=
    if j = 0 then if i = 2 then (4 / 10 : ℝ) else (3 / 10 : ℝ)
    else if j = 1 then if i = 0 then 1 else 0
    else if j = 2 then if i = 1 then 1 else 0
    else if i = 2 then 1 else 0
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> norm_num
  sum_eq_one j := by
    rw [Fin.sum_univ_three]
    fin_cases j <;> norm_num
  zero_of_top i j h := by
    fin_cases i <;> fin_cases j <;> simp [sec41Inst1, sec41Proc1] at h ⊢

private lemma sec41Dist1_tm :
    sec41Dist1.timeMatrix 0 0 = 3 ∧ sec41Dist1.timeMatrix 1 0 = 3 ∧ sec41Dist1.timeMatrix 2 0 = 4 ∧
    sec41Dist1.timeMatrix 0 1 = 7 ∧ sec41Dist1.timeMatrix 1 1 = 0 ∧ sec41Dist1.timeMatrix 2 1 = 0 ∧
    sec41Dist1.timeMatrix 0 2 = 0 ∧ sec41Dist1.timeMatrix 1 2 = 7 ∧ sec41Dist1.timeMatrix 2 2 = 0 ∧
    sec41Dist1.timeMatrix 0 3 = 0 ∧ sec41Dist1.timeMatrix 1 3 = 0 ∧
    sec41Dist1.timeMatrix 2 3 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Distribution.timeMatrix_eq, sec41Inst1.procReal_coe (p := 10) rfl]
    dsimp [sec41Dist1]; norm_num
  · rw [Distribution.timeMatrix_eq, sec41Inst1.procReal_coe (p := 10) rfl]
    dsimp [sec41Dist1]; norm_num
  · rw [Distribution.timeMatrix_eq, sec41Inst1.procReal_coe (p := 10) rfl]
    dsimp [sec41Dist1]; norm_num
  · rw [Distribution.timeMatrix_eq, sec41Inst1.procReal_coe (p := 7) rfl]
    dsimp [sec41Dist1]; norm_num
  · exact sec41Dist1.timeMatrix_eq_zero_of_top rfl
  · exact sec41Dist1.timeMatrix_eq_zero_of_top rfl
  · exact sec41Dist1.timeMatrix_eq_zero_of_top rfl
  · rw [Distribution.timeMatrix_eq, sec41Inst1.procReal_coe (p := 7) rfl]
    dsimp [sec41Dist1]; norm_num
  · exact sec41Dist1.timeMatrix_eq_zero_of_top rfl
  · exact sec41Dist1.timeMatrix_eq_zero_of_top rfl
  · exact sec41Dist1.timeMatrix_eq_zero_of_top rfl
  · rw [Distribution.timeMatrix_eq, sec41Inst1.procReal_coe (p := 6) rfl]
    dsimp [sec41Dist1]; norm_num

private lemma sec41Inst1_opt_preemptions_ge_three
    (hRA_feas : (rightAlignedLittlePreemptiveSchedule sec41Dist1 10).IsFeasible sec41Inst1 ∧
      (rightAlignedLittlePreemptiveSchedule sec41Dist1 10).makespan ≤ 10) :
    ∀ S : Schedule (Fin 3) (Fin 4), S.IsOptimal sec41Inst1 → 3 ≤ S.preemptions := by
  have hfin4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := fun j => by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  intro S hOptS
  obtain ⟨hS, hSopt⟩ := (Schedule.isOptimal_iff sec41Inst1 S).mp hOptS
  have hSm : S.makespan ≤ 10 := (hSopt _ hRA_feas.1).trans hRA_feas.2
  have htop_zero : ∀ i j, sec41Inst1.proc i j = ⊤ → S.timeSpent i j = 0 := fun i j htop =>
    hS.toIsValid.timeSpent_eq_zero_of_top htop
  have ht1 : S.timeSpent 0 1 = 7 ∧ S.timeSpent 1 1 = 0 ∧ S.timeSpent 2 1 = 0 := by
    have h10 := htop_zero 1 1 rfl
    have h20 := htop_zero 2 1 rfl
    have hc := hS.complete 1
    rw [Fin.sum_univ_three, h10, h20, zero_mul, zero_mul, add_zero, add_zero,
      sec41Inst1.rate_coe (p := 7) rfl] at hc
    exact ⟨by linarith, h10, h20⟩
  have ht2 : S.timeSpent 0 2 = 0 ∧ S.timeSpent 1 2 = 7 ∧ S.timeSpent 2 2 = 0 := by
    have h00 := htop_zero 0 2 rfl
    have h20 := htop_zero 2 2 rfl
    have hc := hS.complete 2
    rw [Fin.sum_univ_three, h00, h20, zero_mul, zero_mul, zero_add, add_zero,
      sec41Inst1.rate_coe (p := 7) rfl] at hc
    exact ⟨h00, by linarith, h20⟩
  have ht3 : S.timeSpent 0 3 = 0 ∧ S.timeSpent 1 3 = 0 ∧ S.timeSpent 2 3 = 6 := by
    have h00 := htop_zero 0 3 rfl
    have h10 := htop_zero 1 3 rfl
    have hc := hS.complete 3
    rw [Fin.sum_univ_three, h00, h10, zero_mul, zero_mul, zero_add, zero_add,
      sec41Inst1.rate_coe (p := 6) rfl] at hc
    exact ⟨h00, h10, by linarith⟩
  have ht0_sum : S.timeSpent 0 0 + S.timeSpent 1 0 + S.timeSpent 2 0 = 10 := by
    have hc := hS.complete 0
    rw [Fin.sum_univ_three, sec41Inst1.rate_coe (p := 10) rfl,
      sec41Inst1.rate_coe (p := 10) rfl, sec41Inst1.rate_coe (p := 10) rfl] at hc
    linarith
  have hm0 := (hS.toIsValid.sum_timeSpent_machine_le 0).trans hSm
  have hm1 := (hS.toIsValid.sum_timeSpent_machine_le 1).trans hSm
  have hm2 := (hS.toIsValid.sum_timeSpent_machine_le 2).trans hSm
  rw [Fin.sum_univ_four] at hm0 hm1 hm2
  have ht00 : S.timeSpent 0 0 = 3 := by linarith [ht1, ht2, ht3]
  have ht10 : S.timeSpent 1 0 = 3 := by linarith [ht1, ht2, ht3]
  have ht20 : S.timeSpent 2 0 = 4 := by linarith [ht1, ht2, ht3]
  have hp00 : 1 ≤ S.partsOn 0 0 := hS.toIsValid.one_le_partsOn_of_timeSpent_pos (by linarith)
  have hp10 : 1 ≤ S.partsOn 1 0 := hS.toIsValid.one_le_partsOn_of_timeSpent_pos (by linarith)
  have hp20 : 1 ≤ S.partsOn 2 0 := hS.toIsValid.one_le_partsOn_of_timeSpent_pos (by linarith)
  by_contra hlt3
  have hle2 : S.preemptions ≤ 2 := by omega
  rw [Schedule.preemptions_eq_sum, Fin.sum_univ_four] at hle2
  have hjp0 : S.jobParts 0 = S.partsOn 0 0 + S.partsOn 1 0 + S.partsOn 2 0 := by
    rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
  have hjp1 : S.jobParts 1 = S.partsOn 0 1 + S.partsOn 1 1 + S.partsOn 2 1 := by
    rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
  have hjp2 : S.jobParts 2 = S.partsOn 0 2 + S.partsOn 1 2 + S.partsOn 2 2 := by
    rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
  have hjp3 : S.jobParts 3 = S.partsOn 0 3 + S.partsOn 1 3 + S.partsOn 2 3 := by
    rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
  have hns00 : (S.activeSet 0 0).OrdConnected :=
    (hS.toIsValid.ordConnected_activeSet_iff_partsOn_le_one 0 0).mpr (by omega)
  have hns10 : (S.activeSet 1 0).OrdConnected :=
    (hS.toIsValid.ordConnected_activeSet_iff_partsOn_le_one 1 0).mpr (by omega)
  have hns20 : (S.activeSet 2 0).OrdConnected :=
    (hS.toIsValid.ordConnected_activeSet_iff_partsOn_le_one 2 0).mpr (by omega)
  have hns01 : (S.activeSet 0 1).OrdConnected :=
    (hS.toIsValid.ordConnected_activeSet_iff_partsOn_le_one 0 1).mpr (by omega)
  have hns12 : (S.activeSet 1 2).OrdConnected :=
    (hS.toIsValid.ordConnected_activeSet_iff_partsOn_le_one 1 2).mpr (by omega)
  have hns23 : (S.activeSet 2 3).OrdConnected :=
    (hS.toIsValid.ordConnected_activeSet_iff_partsOn_le_one 2 3).mpr (by omega)
  obtain ⟨a0, ha0⟩ := hS.toIsValid.exists_eq_Ico_of_ordConnected_activeSet hns00 (by linarith)
  obtain ⟨a1, ha1⟩ := hS.toIsValid.exists_eq_Ico_of_ordConnected_activeSet hns10 (by linarith)
  obtain ⟨a2, ha2⟩ := hS.toIsValid.exists_eq_Ico_of_ordConnected_activeSet hns20 (by linarith)
  rw [ht00] at ha0; rw [ht10] at ha1; rw [ht20] at ha2
  have htouch : ∀ (i : Fin 3) (j : Fin 4) (a dur : ℝ),
      0 < dur → S.timeSpent i 0 = dur → S.timeSpent i j = 10 - dur → j ≠ 0 →
      (∀ j' : Fin 4, j' ≠ 0 → j' ≠ j → S.timeSpent i j' = 0) →
      S.activeSet i 0 = Set.Ico a (a + dur) → (S.activeSet i j).OrdConnected →
      0 ≤ a ∧ a + dur ≤ 10 ∧ (a = 0 ∨ a + dur = 10) := by
    intro i j a dur hdur htd htj hj0 hzero ha hnsj
    have hcov : S.machineActiveSet i = Set.Ico 0 10 := by
      apply hS.toIsValid.machineActiveSet_eq_Ico_of_sum_timeSpent_eq (by norm_num)
      · intro b hb _
        exact ⟨(sec41Inst1.release_nonneg b.job).trans (hS.toIsValid.release_le b hb),
          (Schedule.stop_le_makespan hb).trans hSm⟩
      · rw [Fin.sum_univ_four]
        rcases hfin4 j with rfl | rfl | rfl | rfl
        · exact absurd rfl hj0
        · linarith [hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide)]
        · linarith [hzero 1 (by decide) (by decide), hzero 3 (by decide) (by decide)]
        · linarith [hzero 1 (by decide) (by decide), hzero 2 (by decide) (by decide)]
    have ha_ge : 0 ≤ a := by
      have hmem : a ∈ S.activeSet i 0 := by rw [ha]; exact ⟨le_rfl, by linarith⟩
      obtain ⟨b, hb, _, _, hxp⟩ := Schedule.mem_activeSet_iff.mp hmem
      linarith [sec41Inst1.release_nonneg b.job, hS.toIsValid.release_le b hb, hxp.1]
    have ha_le : a + dur ≤ 10 := by
      by_contra hgt; push Not at hgt
      have hmid : (max a 10 + (a + dur)) / 2 ∈ S.activeSet i 0 := by
        rw [ha]
        exact ⟨by linarith [le_max_left a 10, max_lt (by linarith : a < a + dur) hgt],
          by linarith [max_lt (by linarith : a < a + dur) hgt]⟩
      obtain ⟨b, hb, _, _, hxp⟩ := Schedule.mem_activeSet_iff.mp hmid
      linarith [(Schedule.stop_le_makespan hb).trans hSm, hxp.2, le_max_right a 10]
    refine ⟨ha_ge, ha_le, ?_⟩
    by_contra hmid
    push Not at hmid
    have hlt_10 : a + dur < 10 := lt_of_le_of_ne ha_le hmid.2
    have hmem_j : ∀ x ∈ Set.Ico (0 : ℝ) 10, x ∉ Set.Ico a (a + dur) → x ∈ S.activeSet i j := by
      intro x hx hnot
      have hxm : x ∈ S.machineActiveSet i := by rw [hcov]; exact hx
      obtain ⟨b, hb, hbm, hxp⟩ := Schedule.mem_machineActiveSet_iff.mp hxm
      have hbj : b.job = j := by
        by_contra hne
        have hmem : x ∈ S.activeSet i b.job :=
          Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, rfl, hxp⟩
        by_cases hb0 : b.job = 0
        · rw [hb0, ha] at hmem; exact hnot hmem
        · rw [Schedule.activeSet_eq_empty_of_timeSpent_eq_zero (hzero b.job hb0 hne)] at hmem
          exact hmem
      exact Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, hxp⟩
    have h0_in : (0 : ℝ) ∈ S.activeSet i j :=
      hmem_j 0 ⟨le_rfl, by norm_num⟩ fun h => by
        have : 0 < a := lt_of_le_of_ne ha_ge (Ne.symm hmid.1); linarith [h.1]
    have had_in : a + dur ∈ S.activeSet i j :=
      hmem_j (a + dur) ⟨by linarith, hlt_10⟩ fun h => by linarith [h.2]
    have ha_in_j : a ∈ S.activeSet i j := hnsj.out h0_in had_in ⟨ha_ge, by linarith⟩
    have ha_in_0 : a ∈ S.activeSet i 0 := by rw [ha]; exact ⟨le_rfl, by linarith⟩
    exact Set.disjoint_iff.mp (hS.toIsValid.activeSet_disjoint_of_ne_job i hj0) ⟨ha_in_j, ha_in_0⟩
  obtain ⟨_, _, ha0_end⟩ := htouch 0 1 a0 3 (by norm_num) ht00 (by linarith [ht1.1]) (by decide)
    (fun j' h0 h1 => by
      rcases hfin4 j' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h0 | exact absurd rfl h1 | exact ht2.1 | exact ht3.1)
    ha0 hns01
  obtain ⟨_, _, ha1_end⟩ := htouch 1 2 a1 3 (by norm_num) ht10 (by linarith [ht2.2.1]) (by decide)
    (fun j' h0 h2 => by
      rcases hfin4 j' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h0 | exact absurd rfl h2 | exact ht1.2.1 | exact ht3.2.1)
    ha1 hns12
  obtain ⟨_, _, ha2_end⟩ := htouch 2 3 a2 4 (by norm_num) ht20 (by linarith [ht3.2.2]) (by decide)
    (fun j' h0 h3 => by
      rcases hfin4 j' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h0 | exact absurd rfl h3 | exact ht1.2.2 | exact ht2.2.2)
    ha2 hns23
  have hd01 := hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (0 : Fin 3) ≠ 1) 0
  have hd02 := hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (0 : Fin 3) ≠ 2) 0
  have hd12 := hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (1 : Fin 3) ≠ 2) 0
  rw [ha0, ha1, disjoint_Ico_iff (by linarith) (by linarith)] at hd01
  rw [ha0, ha2, disjoint_Ico_iff (by linarith) (by linarith)] at hd02
  rw [ha1, ha2, disjoint_Ico_iff (by linarith) (by linarith)] at hd12
  rcases ha0_end with h0 | h0 <;> rcases ha1_end with h1 | h1
  · rcases hd01 with h | h <;> linarith
  · rcases ha2_end with h2 | h2
    · rcases hd02 with h | h <;> linarith
    · rcases hd12 with h | h <;> linarith
  · rcases ha2_end with h2 | h2
    · rcases hd12 with h | h <;> linarith
    · rcases hd02 with h | h <;> linarith
  · rcases hd01 with h | h <;> linarith

private lemma sec41_counterexample_part1 :
    ∃ (inst : UnrelatedInstance (Fin 3) (Fin 4)) (d : Distribution inst),
      inst.SimultaneousRelease ∧ d.LP2Optimal 10 ∧
      d.distPreemptions = 2 ∧ d.preemptedPartCount = 3 ∧ d.AtMostOnePreemptedPerMachine ∧
      (∀ S : Schedule (Fin 3) (Fin 4), S.IsOptimal inst → 3 ≤ S.preemptions) ∧
      (rightAlignedLittlePreemptiveSchedule d 10).preemptions = 3 := by
  classical
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hfin4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := fun j => by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have htm1 := sec41Dist1_tm
  have hLP2_1 : sec41Dist1.LP2Optimal 10 := by
    rw [Distribution.lp2Optimal_iff, Distribution.lp2Feasible_iff]
    refine ⟨⟨by norm_num, fun i => ?_, fun j => ?_⟩, fun d' C' h' => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_four]
      rcases hfin3 i with rfl | rfl | rfl <;> linarith [htm1]
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_three]
      rcases hfin4 j with rfl | rfl | rfl | rfl <;> linarith [htm1]
    · have hjl := ((Distribution.lp2Feasible_iff d' C').mp h').2.2 0
      rw [Distribution.jobLoad_eq_sum] at hjl
      have hsum : ∑ i : Fin 3, d'.timeMatrix i 0 = 10 := by
        have hpr : ∀ i : Fin 3, d'.timeMatrix i 0 = d'.x i 0 * 10 := fun i => by
          rw [Distribution.timeMatrix_eq, sec41Inst1.procReal_coe (p := 10) rfl]
        simp_rw [hpr, ← Finset.sum_mul, d'.sum_eq_one, one_mul]
      linarith
  have hpre0 : sec41Dist1.IsPreemptedJob 0 := (sec41Dist1.isPreemptedJob_iff 0).mpr
    ⟨0, 1, by decide, by linarith [htm1], by linarith [htm1]⟩
  have hnp1 : ¬ sec41Dist1.IsPreemptedJob 1 := by
    intro h; obtain ⟨i₁, i₂, hne, h1, h2⟩ := (sec41Dist1.isPreemptedJob_iff 1).mp h
    rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
      (try exact hne rfl) <;> linarith [htm1]
  have hnp2 : ¬ sec41Dist1.IsPreemptedJob 2 := by
    intro h; obtain ⟨i₁, i₂, hne, h1, h2⟩ := (sec41Dist1.isPreemptedJob_iff 2).mp h
    rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
      (try exact hne rfl) <;> linarith [htm1]
  have hnp3 : ¬ sec41Dist1.IsPreemptedJob 3 := by
    intro h; obtain ⟨i₁, i₂, hne, h1, h2⟩ := (sec41Dist1.isPreemptedJob_iff 3).mp h
    rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
      (try exact hne rfl) <;> linarith [htm1]
  have h1_1 : sec41Dist1.AtMostOnePreemptedPerMachine := by
    rw [sec41Dist1.atMostOnePreemptedPerMachine_iff]
    intro i j₁ j₂ hp₁ hp₂
    have hj1 : j₁ = 0 := by
      have hjp1 := ((sec41Dist1.isPreemptedPart_iff i j₁).mp hp₁).1
      rcases hfin4 j₁ with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hjp1 hnp1
      · exact absurd hjp1 hnp2
      · exact absurd hjp1 hnp3
    have hj2 : j₂ = 0 := by
      have hjp2 := ((sec41Dist1.isPreemptedPart_iff i j₂).mp hp₂).1
      rcases hfin4 j₂ with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hjp2 hnp1
      · exact absurd hjp2 hnp2
      · exact absurd hjp2 hnp3
    exact hj1.trans hj2.symm
  have hcard0 : sec41Dist1.activeMachinesCard 0 = 3 := by
    rw [sec41Dist1.activeMachinesCard_eq 0]
    have heq : (Finset.univ.filter fun i : Fin 3 => 0 < sec41Dist1.timeMatrix i 0) =
        Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hfin3 i with rfl | rfl | rfl <;> linarith [htm1]
    rw [heq]; decide
  have hcard1 : sec41Dist1.activeMachinesCard 1 = 1 := by
    rw [sec41Dist1.activeMachinesCard_eq 1]
    have heq : (Finset.univ.filter fun i : Fin 3 => 0 < sec41Dist1.timeMatrix i 1) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hfin3 i with rfl | rfl | rfl <;> simp <;> linarith [htm1]
    rw [heq]; decide
  have hcard2 : sec41Dist1.activeMachinesCard 2 = 1 := by
    rw [sec41Dist1.activeMachinesCard_eq 2]
    have heq : (Finset.univ.filter fun i : Fin 3 => 0 < sec41Dist1.timeMatrix i 2) = {1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hfin3 i with rfl | rfl | rfl <;> simp <;> linarith [htm1]
    rw [heq]; decide
  have hcard3 : sec41Dist1.activeMachinesCard 3 = 1 := by
    rw [sec41Dist1.activeMachinesCard_eq 3]
    have heq : (Finset.univ.filter fun i : Fin 3 => 0 < sec41Dist1.timeMatrix i 3) = {2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hfin3 i with rfl | rfl | rfl <;> simp <;> linarith [htm1]
    rw [heq]; decide
  have hdp1 : sec41Dist1.distPreemptions = 2 := by
    rw [sec41Dist1.distPreemptions_eq_sum, Fin.sum_univ_four, hcard0, hcard1, hcard2, hcard3]
  have hpc1 : sec41Dist1.preemptedPartCount = 3 := by
    rw [sec41Dist1.preemptedPartCount_eq_sum, Fin.sum_univ_four]
    simp only [hpre0, hnp1, hnp2, hnp3, ↓reduceIte, hcard0]
  have hLP2_1_feas := ((Distribution.lp2Optimal_iff sec41Dist1 10).mp hLP2_1).1
  have hsim1 : sec41Inst1.SimultaneousRelease :=
    (UnrelatedInstance.simultaneousRelease_iff sec41Inst1).mpr fun _ => rfl
  have hRA_opt := section_4_1_rightAligned_optimal hsim1 hLP2_1 h1_1 (by decide)
  have hRA_feas := section_4_1_rightAligned_feasible hsim1 hLP2_1_feas h1_1 (by decide)
  have hlb_pre := sec41Inst1_opt_preemptions_ge_three ⟨hRA_feas.1, hRA_feas.2.2.1⟩
  have hRA_eq3 : (rightAlignedLittlePreemptiveSchedule sec41Dist1 10).preemptions = 3 :=
    le_antisymm hRA_feas.2.2.2 (hlb_pre _ hRA_opt)
  exact ⟨sec41Inst1, sec41Dist1, hsim1, hLP2_1, hdp1, hpc1, h1_1, hlb_pre, hRA_eq3⟩

private lemma sec41_counterexample_part2 :
    ∃ (inst : UnrelatedInstance (Fin 3) (Fin 4)) (d : Distribution inst),
      inst.SimultaneousRelease ∧ d.LP2Optimal 10 ∧
      d.AtMostOnePreemptedPerMachine ∧
      (littlePreemptiveSchedule d 10).preemptions = 4 := by
  classical
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hfin4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := fun j => by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  -- Part 2: Literal Section 4.1 schedule attains 4 = 2m - 2 preemptions on m = 3.
  let proc2 : Fin 3 → Fin 4 → WithTop ℝ := fun i j =>
    if j = 0 then ((9 : ℝ) : WithTop ℝ)
    else if j = 1 then if i = 0 then ((7 : ℝ) : WithTop ℝ) else ⊤
    else if j = 2 then if i = 1 then ((7 : ℝ) : WithTop ℝ) else ⊤
    else if i = 2 then ((7 : ℝ) : WithTop ℝ) else ⊤
  let inst2 : UnrelatedInstance (Fin 3) (Fin 4) :=
    { release := fun _ => 0
      release_nonneg := fun _ => le_rfl
      proc := proc2
      proc_pos := fun i j => by
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl <;>
          simp [proc2] }
  let d2 : Distribution inst2 :=
    { x := fun i j =>
        if j = 0 then (1 / 3 : ℝ)
        else if j = 1 then if i = 0 then 1 else 0
        else if j = 2 then if i = 1 then 1 else 0
        else if i = 2 then 1 else 0
      nonneg := fun i j => by
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl <;>
          norm_num
      sum_eq_one := fun j => by
        rw [Fin.sum_univ_three]
        rcases hfin4 j with rfl | rfl | rfl | rfl <;> norm_num
      zero_of_top := fun i j h => by
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl <;>
          simp [inst2, proc2] at h ⊢ }
  have htm2 :
      d2.timeMatrix 0 0 = 3 ∧ d2.timeMatrix 1 0 = 3 ∧ d2.timeMatrix 2 0 = 3 ∧
      d2.timeMatrix 0 1 = 7 ∧ d2.timeMatrix 1 1 = 0 ∧ d2.timeMatrix 2 1 = 0 ∧
      d2.timeMatrix 0 2 = 0 ∧ d2.timeMatrix 1 2 = 7 ∧ d2.timeMatrix 2 2 = 0 ∧
      d2.timeMatrix 0 3 = 0 ∧ d2.timeMatrix 1 3 = 0 ∧ d2.timeMatrix 2 3 = 7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Distribution.timeMatrix_eq, inst2.procReal_coe (p := 9) rfl]; dsimp [d2]; norm_num
    · rw [Distribution.timeMatrix_eq, inst2.procReal_coe (p := 9) rfl]; dsimp [d2]; norm_num
    · rw [Distribution.timeMatrix_eq, inst2.procReal_coe (p := 9) rfl]; dsimp [d2]; norm_num
    · rw [Distribution.timeMatrix_eq, inst2.procReal_coe (p := 7) rfl]; dsimp [d2]; norm_num
    · exact d2.timeMatrix_eq_zero_of_top rfl
    · exact d2.timeMatrix_eq_zero_of_top rfl
    · exact d2.timeMatrix_eq_zero_of_top rfl
    · rw [Distribution.timeMatrix_eq, inst2.procReal_coe (p := 7) rfl]; dsimp [d2]; norm_num
    · exact d2.timeMatrix_eq_zero_of_top rfl
    · exact d2.timeMatrix_eq_zero_of_top rfl
    · exact d2.timeMatrix_eq_zero_of_top rfl
    · rw [Distribution.timeMatrix_eq, inst2.procReal_coe (p := 7) rfl]; dsimp [d2]; norm_num
  have hLP2_2 : d2.LP2Optimal 10 := by
    rw [Distribution.lp2Optimal_iff, Distribution.lp2Feasible_iff]
    refine ⟨⟨by norm_num, fun i => ?_, fun j => ?_⟩, fun d' C' h' => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_four]
      rcases hfin3 i with rfl | rfl | rfl <;> linarith [htm2]
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_three]
      rcases hfin4 j with rfl | rfl | rfl | rfl <;> linarith [htm2]
    · have hms := ((Distribution.lp2Feasible_iff d' C').mp h').2.1
      have hm0 := hms 0; have hm1 := hms 1; have hm2 := hms 2
      rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_four] at hm0 hm1 hm2
      have h0 : ∑ i : Fin 3, d'.timeMatrix i 0 = 9 := by
        have hpr : ∀ i : Fin 3, d'.timeMatrix i 0 = d'.x i 0 * 9 := fun i => by
          rw [Distribution.timeMatrix_eq, inst2.procReal_coe (p := 9) rfl]
        simp_rw [hpr, ← Finset.sum_mul, d'.sum_eq_one, one_mul]
      have h1' : d'.timeMatrix 0 1 = 7 := by
        have hsum := d'.sum_eq_one 1
        rw [Fin.sum_univ_three, d'.zero_of_top 1 1 rfl, d'.zero_of_top 2 1 rfl,
          add_zero, add_zero] at hsum
        rw [Distribution.timeMatrix_eq, hsum, one_mul, inst2.procReal_coe (p := 7) rfl]
      have h2' : d'.timeMatrix 1 2 = 7 := by
        have hsum := d'.sum_eq_one 2
        rw [Fin.sum_univ_three, d'.zero_of_top 0 2 rfl, d'.zero_of_top 2 2 rfl,
          zero_add, add_zero] at hsum
        rw [Distribution.timeMatrix_eq, hsum, one_mul, inst2.procReal_coe (p := 7) rfl]
      have h3' : d'.timeMatrix 2 3 = 7 := by
        have hsum := d'.sum_eq_one 3
        rw [Fin.sum_univ_three, d'.zero_of_top 0 3 rfl, d'.zero_of_top 1 3 rfl,
          zero_add, zero_add] at hsum
        rw [Distribution.timeMatrix_eq, hsum, one_mul, inst2.procReal_coe (p := 7) rfl]
      rw [Fin.sum_univ_three] at h0
      linarith [d'.timeMatrix_nonneg 1 1, d'.timeMatrix_nonneg 2 1, d'.timeMatrix_nonneg 0 2,
        d'.timeMatrix_nonneg 2 2, d'.timeMatrix_nonneg 0 3, d'.timeMatrix_nonneg 1 3]
  have hpre0 : d2.IsPreemptedJob 0 := (d2.isPreemptedJob_iff 0).mpr
    ⟨0, 1, by decide, by linarith [htm2], by linarith [htm2]⟩
  have hnp1 : ¬ d2.IsPreemptedJob 1 := by
    intro h; obtain ⟨i₁, i₂, hne, h1, h2⟩ := (d2.isPreemptedJob_iff 1).mp h
    rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
      (try exact hne rfl) <;> linarith [htm2]
  have hnp2 : ¬ d2.IsPreemptedJob 2 := by
    intro h; obtain ⟨i₁, i₂, hne, h1, h2⟩ := (d2.isPreemptedJob_iff 2).mp h
    rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
      (try exact hne rfl) <;> linarith [htm2]
  have hnp3 : ¬ d2.IsPreemptedJob 3 := by
    intro h; obtain ⟨i₁, i₂, hne, h1, h2⟩ := (d2.isPreemptedJob_iff 3).mp h
    rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
      (try exact hne rfl) <;> linarith [htm2]
  have h1_2 : d2.AtMostOnePreemptedPerMachine := by
    rw [d2.atMostOnePreemptedPerMachine_iff]
    intro i j₁ j₂ hp₁ hp₂
    have hj1 : j₁ = 0 := by
      have hjp1 := ((d2.isPreemptedPart_iff i j₁).mp hp₁).1
      rcases hfin4 j₁ with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hjp1 hnp1
      · exact absurd hjp1 hnp2
      · exact absurd hjp1 hnp3
    have hj2 : j₂ = 0 := by
      have hjp2 := ((d2.isPreemptedPart_iff i j₂).mp hp₂).1
      rcases hfin4 j₂ with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hjp2 hnp1
      · exact absurd hjp2 hnp2
      · exact absurd hjp2 hnp3
    exact hj1.trans hj2.symm
  have hLP2_2_feas := ((Distribution.lp2Optimal_iff d2 10).mp hLP2_2).1
  have hsim2 : inst2.SimultaneousRelease :=
    (UnrelatedInstance.simultaneousRelease_iff inst2).mpr fun _ => rfl
  let S := littlePreemptiveSchedule d2 10
  obtain ⟨hSfeas, hSresp, hSm, hSpre⟩ :=
    section_4_1_littlePreemptive_feasible hsim2 hLP2_2_feas h1_2
  have hs1 : preemptedPartStart d2 10 false 1 0 = 3 := by
    rw [preemptedPartStart_false_eq]
    have hf : (Finset.univ.filter fun i' : Fin 3 => i' < 1) = {0} := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i' <;> decide
    rw [hf, Finset.sum_singleton, htm2.1]
  have hs2 : preemptedPartStart d2 10 false 2 0 = 6 := by
    rw [preemptedPartStart_false_eq]
    have hf : (Finset.univ.filter fun i' : Fin 3 => i' < 2) = {0, 1} := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases i' <;> decide
    rw [hf, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), htm2.1, htm2.2.1]; norm_num
  have hact1 : S.activeSet 1 0 = Set.Ico 3 6 := by
    have h := littlePreemptiveSchedule_activeSet_preempted hsim2 hLP2_2_feas h1_2
      (i := 1) (j := 0) ((d2.isPreemptedPart_iff 1 0).mpr ⟨hpre0, by linarith [htm2]⟩)
    rw [hs1, htm2.2.1] at h
    simpa only [show (3 : ℝ) + 3 = 6 by norm_num] using h
  have hact2 : S.activeSet 2 0 = Set.Ico 6 9 := by
    have h := littlePreemptiveSchedule_activeSet_preempted hsim2 hLP2_2_feas h1_2
      (i := 2) (j := 0) ((d2.isPreemptedPart_iff 2 0).mpr ⟨hpre0, by linarith [htm2]⟩)
    rw [hs2, htm2.2.2.1] at h
    simpa only [show (6 : ℝ) + 3 = 9 by norm_num] using h
  have hsplit_of : ∀ (i : Fin 3) (j : Fin 4) (a : ℝ),
      0 < a → a + 3 < 10 → j ≠ 0 →
      S.activeSet i 0 = Set.Ico a (a + 3) → S.timeSpent i j = 7 →
      (∀ j' : Fin 4, j' ≠ 0 → j' ≠ j → S.timeSpent i j' = 0) →
      2 ≤ S.partsOn i j := by
    intro i j a ha ha3 hj0 ha_eq htj hzero
    by_contra hlt2
    have hns : (S.activeSet i j).OrdConnected :=
      (hSfeas.toIsValid.ordConnected_activeSet_iff_partsOn_le_one i j).mpr
        (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt2))
    have hcov : S.machineActiveSet i = Set.Ico 0 10 := by
      apply hSfeas.toIsValid.machineActiveSet_eq_Ico_of_sum_timeSpent_eq (by norm_num)
      · intro b hb _
        exact ⟨(inst2.release_nonneg b.job).trans (hSfeas.toIsValid.release_le b hb),
          (Schedule.stop_le_makespan hb).trans hSm⟩
      · rw [Fin.sum_univ_four]
        have hti0 : S.timeSpent i 0 = 3 := by
          rw [(Schedule.respectsDistribution_iff S d2).mp hSresp i 0]
          rcases hfin3 i with rfl | rfl | rfl <;> linarith [htm2]
        rcases hfin4 j with rfl | rfl | rfl | rfl
        · exact absurd rfl hj0
        · linarith [hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide)]
        · linarith [hzero 1 (by decide) (by decide), hzero 3 (by decide) (by decide)]
        · linarith [hzero 1 (by decide) (by decide), hzero 2 (by decide) (by decide)]
    have hmem_j : ∀ x ∈ Set.Ico (0 : ℝ) 10, x ∉ Set.Ico a (a + 3) → x ∈ S.activeSet i j := by
      intro x hx hnot
      have hxm : x ∈ S.machineActiveSet i := by rw [hcov]; exact hx
      obtain ⟨b, hb, hbm, hxp⟩ := Schedule.mem_machineActiveSet_iff.mp hxm
      have hbj : b.job = j := by
        by_contra hne
        have hmem : x ∈ S.activeSet i b.job :=
          Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, rfl, hxp⟩
        by_cases hb0 : b.job = 0
        · rw [hb0, ha_eq] at hmem; exact hnot hmem
        · rw [Schedule.activeSet_eq_empty_of_timeSpent_eq_zero (hzero b.job hb0 hne)] at hmem
          exact hmem
      exact Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, hxp⟩
    have h0_in : (0 : ℝ) ∈ S.activeSet i j :=
      hmem_j 0 ⟨le_rfl, by norm_num⟩ fun h => by linarith [h.1]
    have ha3_in : a + 3 ∈ S.activeSet i j :=
      hmem_j (a + 3) ⟨by linarith, ha3⟩ fun h => by linarith [h.2]
    have ha_in_j : a ∈ S.activeSet i j := hns.out h0_in ha3_in ⟨ha.le, by linarith⟩
    have ha_in_0 : a ∈ S.activeSet i 0 := by rw [ha_eq]; exact ⟨le_rfl, by linarith⟩
    exact Set.disjoint_iff.mp (hSfeas.toIsValid.activeSet_disjoint_of_ne_job i hj0)
      ⟨ha_in_j, ha_in_0⟩
  have hp12 : 2 ≤ S.partsOn 1 2 := hsplit_of 1 2 3 (by norm_num) (by norm_num) (by decide)
    (by simpa [show (3 : ℝ) + 3 = 6 by norm_num] using hact1)
    (by rw [(Schedule.respectsDistribution_iff S d2).mp hSresp 1 2, htm2.2.2.2.2.2.2.2.1])
    (fun j' h0 h2 => by
      rw [(Schedule.respectsDistribution_iff S d2).mp hSresp 1 j']
      rcases hfin4 j' with rfl | rfl | rfl | rfl <;> simp at h0 h2 ⊢ <;> linarith [htm2])
  have hp23 : 2 ≤ S.partsOn 2 3 := hsplit_of 2 3 6 (by norm_num) (by norm_num) (by decide)
    (by simpa [show (6 : ℝ) + 3 = 9 by norm_num] using hact2)
    (by rw [(Schedule.respectsDistribution_iff S d2).mp hSresp 2 3, htm2.2.2.2.2.2.2.2.2.2.2.2])
    (fun j' h0 h3 => by
      rw [(Schedule.respectsDistribution_iff S d2).mp hSresp 2 j']
      rcases hfin4 j' with rfl | rfl | rfl | rfl <;> simp at h0 h3 ⊢ <;> linarith [htm2])
  have hp00 : 1 ≤ S.partsOn 0 0 := hSfeas.toIsValid.one_le_partsOn_of_timeSpent_pos
    (by rw [(Schedule.respectsDistribution_iff S d2).mp hSresp 0 0]; linarith [htm2])
  have hp10 : 1 ≤ S.partsOn 1 0 := hSfeas.toIsValid.one_le_partsOn_of_timeSpent_pos
    (by rw [(Schedule.respectsDistribution_iff S d2).mp hSresp 1 0]; linarith [htm2])
  have hp20 : 1 ≤ S.partsOn 2 0 := hSfeas.toIsValid.one_le_partsOn_of_timeSpent_pos
    (by rw [(Schedule.respectsDistribution_iff S d2).mp hSresp 2 0]; linarith [htm2])
  have hge4 : 4 ≤ S.preemptions := by
    rw [Schedule.preemptions_eq_sum, Fin.sum_univ_four]
    have h0 : 3 ≤ S.jobParts 0 := by rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]; omega
    have h2 : 2 ≤ S.jobParts 2 := by rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]; omega
    have h3 : 2 ≤ S.jobParts 3 := by rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]; omega
    omega
  exact ⟨inst2, d2, hsim2, hLP2_2, h1_2, le_antisymm hSpre hge4⟩

/-- **Sharpness counterexample to the `2 m - 4` preemption bound (`main.tex:433, 454-458`)**:
1. On a tight `m = 3` simultaneous-release instance (`J0` with `p = 10` on all 3 machines;
   dedicated jobs `E0, E1, E2` with `p = 7, 7, 6`), the unique `LP2`-optimal distribution (`C = 10`)
   satisfies `distPreemptions = 2 = m - 1`, `preemptedPartCount = 3 = m`, and
   `AtMostOnePreemptedPerMachine`, yet **every** optimal preemptive schedule has at least
   `3 = 2 m - 3 > 2 m - 4 = 2` preemptions (matching the sharp right-aligned bound `2 m - 3`).
2. On the `m = 3` instance (`J0` with `p = 9`; dedicated jobs `E0, E1, E2` with `p = 7, 7, 7`),
   the literal Section 4.1 schedule has `4 = 2 m - 2 > 2` preemptions (matching the sharp literal
   bound `2 m - 2`). -/
theorem section_4_1_counterexample_two_m_minus_four :
    (∃ (inst : UnrelatedInstance (Fin 3) (Fin 4)) (d : Distribution inst),
      inst.SimultaneousRelease ∧ d.LP2Optimal 10 ∧
      d.distPreemptions = 2 ∧ d.preemptedPartCount = 3 ∧ d.AtMostOnePreemptedPerMachine ∧
      (∀ S : Schedule (Fin 3) (Fin 4), S.IsOptimal inst → 3 ≤ S.preemptions) ∧
      (rightAlignedLittlePreemptiveSchedule d 10).preemptions = 3) ∧
    (∃ (inst : UnrelatedInstance (Fin 3) (Fin 4)) (d : Distribution inst),
      inst.SimultaneousRelease ∧ d.LP2Optimal 10 ∧
      d.AtMostOnePreemptedPerMachine ∧
      (littlePreemptiveSchedule d 10).preemptions = 4) :=
  ⟨sec41_counterexample_part1, sec41_counterexample_part2⟩

/-! ### Section 4.2: Non-simultaneously released jobs (`LP3`) and optimality refutation -/

/-- **Section 4.2 positive result (`main.tex:482-485`)**: under `LP3Feasible d C` and at most one
preempted job part per machine, scheduling each preempted job `j` starting at its release time
`inst.release j` across its assigned machines in ascending order produces a valid partial schedule
of all preempted parts that completes every preempted job by time `C`. -/
theorem section_4_2_preempted_complete_by_bound {M J : Type*} [Fintype M] [LinearOrder M]
    [Fintype J] {inst : UnrelatedInstance M J} {d : Distribution inst} {C : ℝ}
    (hLP3 : d.LP3Feasible C) (h1 : d.AtMostOnePreemptedPerMachine) :
    ∃ S : Schedule M J,
      S.IsValid inst ∧ S.makespan ≤ C ∧
      ∀ (i : M) (j : J),
        (d.IsPreemptedJob j → S.timeSpent i j = d.timeMatrix i j) ∧
        (¬ d.IsPreemptedJob j → S.timeSpent i j = 0) := by
  classical
  let startTime : M → J → ℝ := fun i j =>
    inst.release j + ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i), d.timeMatrix i' j
  let blockFor : M → List (Block M J) := fun i =>
    if h : ∃ j : J, d.IsPreemptedPart i j then
      let j₀ := Classical.choose h
      have hj₀ : d.IsPreemptedPart i j₀ := Classical.choose_spec h
      [⟨i, j₀, startTime i j₀, startTime i j₀ + d.timeMatrix i j₀,
        by linarith [((d.isPreemptedPart_iff i j₀).mp hj₀).2]⟩]
    else []
  let Ms := (Finset.univ : Finset M).toList
  let S : Schedule M J := ⟨Ms.flatMap blockFor⟩
  have hMs_nodup : Ms.Nodup := Finset.nodup_toList Finset.univ
  have hbf_mem : ∀ (i : M) (b : Block M J), b ∈ blockFor i →
      b.machine = i ∧ d.IsPreemptedPart i b.job ∧
      b.start = startTime i b.job ∧ b.stop = startTime i b.job + d.timeMatrix i b.job := by
    intro i b hb
    unfold blockFor at hb
    split_ifs at hb with hex
    · simp only [List.mem_singleton] at hb; subst hb
      exact ⟨rfl, Classical.choose_spec hex, rfl, rfl⟩
    · simp at hb
  have hdisj_all : ∀ u v : Fin S.blocks.length, u ≠ v →
      (S.blocks[u]).machine = (S.blocks[v]).machine ∨ (S.blocks[u]).job = (S.blocks[v]).job →
      Disjoint (S.blocks[u]).interval (S.blocks[v]).interval := by
    refine pairwise_flatMap_rel (R := fun x y => x.machine = y.machine ∨ x.job = y.job)
      (fun _ _ h => h.imp Eq.symm Eq.symm) blockFor Ms ?_ ?_
    · intro i _ u v huv _
      have hlen : (blockFor i).length ≤ 1 := by unfold blockFor; split_ifs <;> simp
      have hu := u.isLt; have hv := v.isLt
      exact absurd (Fin.ext (by omega)) huv
    · intro u v huv c₁ hc₁ c₂ hc₂ hmj
      have hi_ne : Ms[u] ≠ Ms[v] := fun heq =>
        huv ((List.nodup_iff_injective_getElem.mp hMs_nodup) heq)
      obtain ⟨hm1, _, hs1, he1⟩ := hbf_mem Ms[u] c₁ hc₁
      obtain ⟨hm2, _, hs2, he2⟩ := hbf_mem Ms[v] c₂ hc₂
      rcases hmj with hm | hj
      · exact absurd (hm1.symm.trans (hm.trans hm2)) hi_ne
      · rw [Block.interval_eq, Block.interval_eq,
          disjoint_Ico_iff c₁.start_lt_stop c₂.start_lt_stop]
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · refine Or.inl ?_
          rw [he1, hs2, ← hj]
          simp only [startTime, add_assoc]
          have hnotin : Ms[u] ∉ Finset.univ.filter (fun i' : M => i' < Ms[u]) := by simp
          have hsub : insert Ms[u] (Finset.univ.filter (fun i' : M => i' < Ms[u])) ⊆
              Finset.univ.filter (fun i' : M => i' < Ms[v]) := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            rcases hk with rfl | hk'
            · exact hlt
            · exact hk'.trans hlt
          have hle :
              (∑ i' ∈ Finset.univ.filter (fun i' : M => i' < Ms[u]), d.timeMatrix i' c₁.job) +
              d.timeMatrix Ms[u] c₁.job ≤
              ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < Ms[v]), d.timeMatrix i' c₁.job := by
            rw [add_comm, ← Finset.sum_insert (f := fun k => d.timeMatrix k c₁.job) hnotin]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => d.timeMatrix_nonneg k _
          linarith
        · refine Or.inr ?_
          rw [he2, hs1, hj]
          simp only [startTime, add_assoc]
          have hnotin : Ms[v] ∉ Finset.univ.filter (fun i' : M => i' < Ms[v]) := by simp
          have hsub : insert Ms[v] (Finset.univ.filter (fun i' : M => i' < Ms[v])) ⊆
              Finset.univ.filter (fun i' : M => i' < Ms[u]) := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            rcases hk with rfl | hk'
            · exact hgt
            · exact hk'.trans hgt
          have hle :
              (∑ i' ∈ Finset.univ.filter (fun i' : M => i' < Ms[v]), d.timeMatrix i' c₂.job) +
              d.timeMatrix Ms[v] c₂.job ≤
              ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < Ms[u]), d.timeMatrix i' c₂.job := by
            rw [add_comm, ← Finset.sum_insert (f := fun k => d.timeMatrix k c₂.job) hnotin]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => d.timeMatrix_nonneg k _
          linarith
  have hvalid : S.IsValid inst := by
    refine ⟨fun u v huv hm => hdisj_all u v huv (Or.inl hm),
      fun u v huv hj => hdisj_all u v huv (Or.inr hj), ?_, ?_⟩
    · intro b hb
      obtain ⟨i, _, hbi⟩ := List.mem_flatMap.mp hb
      obtain ⟨_, _, hs, _⟩ := hbf_mem i b hbi
      rw [hs]
      have hnn : 0 ≤ ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i), d.timeMatrix i' b.job :=
        Finset.sum_nonneg fun k _ => d.timeMatrix_nonneg k _
      linarith
    · intro b hb
      obtain ⟨i, _, hbi⟩ := List.mem_flatMap.mp hb
      obtain ⟨hm, hp, _, _⟩ := hbf_mem i b hbi
      intro htop
      have h0 : d.timeMatrix b.machine b.job = 0 := by
        rw [Distribution.timeMatrix_eq, d.zero_of_top _ _ htop, zero_mul]
      linarith [hm ▸ ((d.isPreemptedPart_iff i b.job).mp hp).2]
  have hm : S.makespan ≤ C := by
    rw [Schedule.makespan_le_iff]
    refine ⟨((Distribution.lp3Feasible_iff d C).mp hLP3).1, fun b hb => ?_⟩
    obtain ⟨i, _, hbi⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, _, he⟩ := hbf_mem i b hbi
    rw [he]
    have hjl := ((Distribution.lp3Feasible_iff d C).mp hLP3).2.2 b.job
    rw [Distribution.jobLoad_eq_sum] at hjl
    have hnotin : i ∉ Finset.univ.filter (fun i' : M => i' < i) := by simp
    have hle : (∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i), d.timeMatrix i' b.job) +
        d.timeMatrix i b.job ≤ ∑ i' : M, d.timeMatrix i' b.job := by
      rw [add_comm, ← Finset.sum_insert (f := fun k => d.timeMatrix k b.job) hnotin]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => d.timeMatrix_nonneg k _
    simp only [startTime]; linarith
  have htime : ∀ i j, S.timeSpent i j = if d.IsPreemptedJob j then d.timeMatrix i j else 0 := by
    intro i j
    rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map]
    have hflat : S.blocks.filter (fun b => decide (b.machine = i ∧ b.job = j)) =
        (blockFor i).filter (fun b => decide (b.job = j)) := by
      have h1' : S.blocks.filter (fun b => decide (b.machine = i ∧ b.job = j)) =
          Ms.flatMap fun i' =>
            (blockFor i').filter fun b => decide (b.machine = i ∧ b.job = j) := by
        simp [S, List.filter_flatMap]
      rw [h1']
      have hother : ∀ i' : M, i' ≠ i →
          (blockFor i').filter (fun b => decide (b.machine = i ∧ b.job = j)) = [] := by
        intro i' hne
        rw [List.filter_eq_nil_iff]
        intro b hb hdec
        exact hne ((hbf_mem i' b hb).1.symm.trans (of_decide_eq_true hdec).1)
      have hsame : (blockFor i).filter (fun b => decide (b.machine = i ∧ b.job = j)) =
          (blockFor i).filter (fun b => decide (b.job = j)) :=
        List.filter_congr fun b hb => by simp [(hbf_mem i b hb).1]
      have hgen : ∀ L : List M, L.Nodup → i ∈ L →
          (L.flatMap fun i' =>
            (blockFor i').filter fun b => decide (b.machine = i ∧ b.job = j)) =
          (blockFor i).filter (fun b => decide (b.job = j)) := by
        intro L hnd hmem
        induction L with
        | nil => simp at hmem
        | cons x tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons]
          rcases List.mem_cons.mp hmem with rfl | htl
          · have htl_nil : (tl.flatMap fun i' =>
                (blockFor i').filter fun b => decide (b.machine = i ∧ b.job = j)) = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro y hy; exact hother y fun h => hnd.1 (h ▸ hy)
            rw [hsame, htl_nil, List.append_nil]
          · rw [hother x (fun h => hnd.1 (h ▸ htl)), List.nil_append]
            exact ih hnd.2 htl
      exact hgen Ms hMs_nodup (Finset.mem_toList.mpr (Finset.mem_univ i))
    rw [hflat]
    by_cases hex : ∃ j : J, d.IsPreemptedPart i j
    · set j₀ := Classical.choose hex
      have hj₀ : d.IsPreemptedPart i j₀ := Classical.choose_spec hex
      have hbf_eq : blockFor i =
          [⟨i, j₀, startTime i j₀, startTime i j₀ + d.timeMatrix i j₀,
            by linarith [((d.isPreemptedPart_iff i j₀).mp hj₀).2]⟩] := by
        unfold blockFor; simp only [hex, ↓reduceDIte]; rfl
      rw [hbf_eq]
      by_cases hjj0 : j₀ = j
      · subst hjj0
        have hpj₀ : d.IsPreemptedJob j₀ := ((d.isPreemptedPart_iff i j₀).mp hj₀).1
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil, List.map_singleton,
          intervalListDuration_cons, intervalListDuration_nil, add_zero, hpj₀]
        ring
      · simp only [List.filter_cons, decide_eq_false hjj0, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.map_nil, intervalListDuration_nil]
        split_ifs with hpj
        · symm
          by_contra hnz
          have hpos : 0 < d.timeMatrix i j :=
            lt_of_le_of_ne (d.timeMatrix_nonneg i j) (Ne.symm hnz)
          exact hjj0 ((d.atMostOnePreemptedPerMachine_iff.mp h1) i j₀ j hj₀
            ((d.isPreemptedPart_iff i j).mpr ⟨hpj, hpos⟩))
        · rfl
    · have hbf_eq : blockFor i = [] := by unfold blockFor; simp only [hex, ↓reduceDIte]
      rw [hbf_eq]
      push Not at hex
      simp only [List.filter_nil, List.map_nil, intervalListDuration_nil]
      split_ifs with hpj
      · symm
        exact le_antisymm
          (not_lt.mp fun hpos => hex j ((d.isPreemptedPart_iff i j).mpr ⟨hpj, hpos⟩))
          (d.timeMatrix_nonneg i j)
      · rfl
  exact ⟨S, hvalid, hm, fun i j =>
    ⟨fun hp => by simp only [htime i j, hp, ↓reduceIte],
     fun hnp => by simp only [htime i j, hnp, ↓reduceIte]⟩⟩

/-- **Refutation of the Section 4.2 Abstract/Introduction Optimality Claim
(`main.tex:100-104`, `main.tex:182-186`)**:
There exists a 2-machine, 3-job instance of `R | r_j; pmtn | C_max` (`J0: r=0, p_{0,0}=p_{1,0}=10`;
`J1: r=5, p_{0,1}=5`; `J2: r=5, p_{1,2}=5`) and a distribution `d` such that:
1. `d` is simultaneously **optimal** for `LP3(C_max)` and `MILP(C_max)` at `C_max = 10`;
2. `d` has `1 = m - 1` preemption, `2 = m` preempted parts, and at most one preempted part per
   machine (`AtMostOnePreemptedPerMachine`);
3. Every feasible schedule `S` has makespan `≥ 12.5` (and an explicit feasible schedule respecting
   `d` achieves the global optimum `12.5`), so no schedule achieves `C_max = 10`;
4. Every feasible schedule extending the Section 4.2 placement of the preempted job `J0`
   (`[0, 5)` on machine 0, `[5, 10)` on machine 1) has makespan `≥ 15 > 12.5`. -/
theorem section_4_2_not_optimal_for_lp3_and_milp :
    ∃ (inst : UnrelatedInstance (Fin 2) (Fin 3)) (d : Distribution inst)
      (S_opt : Schedule (Fin 2) (Fin 3)),
      d.LP3Optimal 10 ∧ d.MILPOptimal 10 ∧
      d.distPreemptions = 1 ∧ d.preemptedPartCount = 2 ∧ d.AtMostOnePreemptedPerMachine ∧
      d.timeMatrix 0 0 = 5 ∧ d.timeMatrix 1 0 = 5 ∧
      S_opt.IsOptimal inst ∧ S_opt.RespectsDistribution d ∧ S_opt.makespan = 25 / 2 ∧
      (∀ S : Schedule (Fin 2) (Fin 3), S.IsFeasible inst → 25 / 2 ≤ S.makespan) ∧
      (∀ S : Schedule (Fin 2) (Fin 3), S.IsFeasible inst →
        Set.Ico (0 : ℝ) 5 ⊆ S.activeSet 0 0 → Set.Ico (5 : ℝ) 10 ⊆ S.activeSet 1 0 →
        15 ≤ S.makespan) := by
  classical
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let rel : Fin 3 → ℝ := fun j => if j = 0 then 0 else 5
  let prc : Fin 2 → Fin 3 → WithTop ℝ := fun i j =>
    if j = 0 then ((10 : ℝ) : WithTop ℝ)
    else if j = 1 then if i = 0 then ((5 : ℝ) : WithTop ℝ) else ⊤
    else if i = 1 then ((5 : ℝ) : WithTop ℝ) else ⊤
  let inst : UnrelatedInstance (Fin 2) (Fin 3) :=
    { release := rel
      release_nonneg := fun j => by dsimp [rel]; split_ifs <;> norm_num
      proc := prc
      proc_pos := fun i j => by
        rcases hfin2 i with rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;> simp [prc] }
  let d : Distribution inst :=
    { x := fun i j =>
        if j = 0 then (1 / 2 : ℝ)
        else if j = 1 then if i = 0 then 1 else 0
        else if i = 1 then 1 else 0
      nonneg := fun i j => by
        rcases hfin2 i with rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;> norm_num
      sum_eq_one := fun j => by
        rw [Fin.sum_univ_two]
        rcases hfin3 j with rfl | rfl | rfl <;> norm_num
      zero_of_top := fun i j h => by
        rcases hfin2 i with rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
          simp [inst, prc] at h ⊢ }
  have htm : d.timeMatrix 0 0 = 5 ∧ d.timeMatrix 1 0 = 5 ∧
      d.timeMatrix 0 1 = 5 ∧ d.timeMatrix 1 1 = 0 ∧
      d.timeMatrix 0 2 = 0 ∧ d.timeMatrix 1 2 = 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Distribution.timeMatrix_eq, inst.procReal_coe (p := 10) rfl]; dsimp [d]; norm_num
    · rw [Distribution.timeMatrix_eq, inst.procReal_coe (p := 10) rfl]; dsimp [d]; norm_num
    · rw [Distribution.timeMatrix_eq, inst.procReal_coe (p := 5) rfl]; dsimp [d]; norm_num
    · exact d.timeMatrix_eq_zero_of_top rfl
    · exact d.timeMatrix_eq_zero_of_top rfl
    · rw [Distribution.timeMatrix_eq, inst.procReal_coe (p := 5) rfl]; dsimp [d]; norm_num
  have hlb_lp2 : ∀ (d' : Distribution inst) (C' : ℝ), d'.LP2Feasible C' → 10 ≤ C' := by
    intro d' C' h'
    have hjl := ((Distribution.lp2Feasible_iff d' C').mp h').2.2 0
    rw [Distribution.jobLoad_eq_sum] at hjl
    have hsum : ∑ i : Fin 2, d'.timeMatrix i 0 = 10 := by
      have hpr : ∀ i : Fin 2, d'.timeMatrix i 0 = d'.x i 0 * 10 := fun i => by
        rw [Distribution.timeMatrix_eq, inst.procReal_coe (p := 10) rfl]
      simp_rw [hpr, ← Finset.sum_mul, d'.sum_eq_one, one_mul]
    linarith
  have hmilp : d.MILPFeasible 10 := by
    rw [Distribution.milpFeasible_iff]
    refine ⟨by norm_num, fun i => ?_, fun j => ?_, fun i j _ => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_three]
      rcases hfin2 i with rfl | rfl <;> linarith [htm]
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_two]
      rcases hfin3 j with rfl | rfl | rfl <;> simp [inst, rel] <;> linarith [htm]
    · rw [Finset.sum_filter, Fin.sum_univ_three]
      rcases hfin2 i with rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
        (simp only [inst, rel, Fin.reduceEq, ↓reduceIte, htm.1, htm.2.1, htm.2.2.1,
           htm.2.2.2.1, htm.2.2.2.2.1, htm.2.2.2.2.2]
         norm_num)
  have hlp3 : d.LP3Feasible 10 := Distribution.lp3Feasible_of_milpFeasible hmilp
  have hLP3_opt : d.LP3Optimal 10 :=
    (Distribution.lp3Optimal_iff d 10).mpr
      ⟨hlp3, fun d' C' h => hlb_lp2 d' C' (Distribution.lp2Feasible_of_lp3Feasible h)⟩
  have hMILP_opt : d.MILPOptimal 10 :=
    (Distribution.milpOptimal_iff d 10).mpr
      ⟨hmilp, fun d' C' h =>
        hlb_lp2 d' C'
          (Distribution.lp2Feasible_of_lp3Feasible (Distribution.lp3Feasible_of_milpFeasible h))⟩
  have hpre0 : d.IsPreemptedJob 0 := (d.isPreemptedJob_iff 0).mpr
    ⟨0, 1, by decide, by linarith [htm], by linarith [htm]⟩
  have hnp1 : ¬ d.IsPreemptedJob 1 := by
    intro h; obtain ⟨i₁, i₂, hne, h1, h2⟩ := (d.isPreemptedJob_iff 1).mp h
    rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl <;>
      (try exact hne rfl) <;> linarith [htm]
  have hnp2 : ¬ d.IsPreemptedJob 2 := by
    intro h; obtain ⟨i₁, i₂, hne, h1, h2⟩ := (d.isPreemptedJob_iff 2).mp h
    rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl <;>
      (try exact hne rfl) <;> linarith [htm]
  have h1 : d.AtMostOnePreemptedPerMachine := by
    rw [d.atMostOnePreemptedPerMachine_iff]
    intro i j₁ j₂ hp₁ hp₂
    have hj1 : j₁ = 0 := by
      have hjp1 := ((d.isPreemptedPart_iff i j₁).mp hp₁).1
      rcases hfin3 j₁ with rfl | rfl | rfl
      · rfl
      · exact absurd hjp1 hnp1
      · exact absurd hjp1 hnp2
    have hj2 : j₂ = 0 := by
      have hjp2 := ((d.isPreemptedPart_iff i j₂).mp hp₂).1
      rcases hfin3 j₂ with rfl | rfl | rfl
      · rfl
      · exact absurd hjp2 hnp1
      · exact absurd hjp2 hnp2
    exact hj1.trans hj2.symm
  have hcard0 : d.activeMachinesCard 0 = 2 := by
    rw [d.activeMachinesCard_eq 0]
    have heq : (Finset.univ.filter fun i : Fin 2 => 0 < d.timeMatrix i 0) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hfin2 i with rfl | rfl <;> linarith [htm]
    rw [heq]; decide
  have hcard1 : d.activeMachinesCard 1 = 1 := by
    rw [d.activeMachinesCard_eq 1]
    have heq : (Finset.univ.filter fun i : Fin 2 => 0 < d.timeMatrix i 1) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hfin2 i with rfl | rfl <;> simp <;> linarith [htm]
    rw [heq]; decide
  have hcard2 : d.activeMachinesCard 2 = 1 := by
    rw [d.activeMachinesCard_eq 2]
    have heq : (Finset.univ.filter fun i : Fin 2 => 0 < d.timeMatrix i 2) = {1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hfin2 i with rfl | rfl <;> simp <;> linarith [htm]
    rw [heq]; decide
  have hdp : d.distPreemptions = 1 := by
    rw [d.distPreemptions_eq_sum, Fin.sum_univ_three, hcard0, hcard1, hcard2]
  have hpc : d.preemptedPartCount = 2 := by
    rw [d.preemptedPartCount_eq_sum, Fin.sum_univ_three]
    simp only [hpre0, hnp1, hnp2, ↓reduceIte, hcard0]
  have hlb_sched : ∀ S : Schedule (Fin 2) (Fin 3), S.IsFeasible inst → 25 / 2 ≤ S.makespan := by
    intro S hS
    have ht1 : S.timeSpent 0 1 = 5 ∧ S.timeSpent 1 1 = 0 := by
      have h10 := hS.toIsValid.timeSpent_eq_zero_of_top (rfl : inst.proc 1 1 = ⊤)
      have hc := hS.complete 1
      rw [Fin.sum_univ_two, h10, zero_mul, add_zero, inst.rate_coe (p := 5) rfl] at hc
      exact ⟨by linarith, h10⟩
    have ht2 : S.timeSpent 0 2 = 0 ∧ S.timeSpent 1 2 = 5 := by
      have h00 := hS.toIsValid.timeSpent_eq_zero_of_top (rfl : inst.proc 0 2 = ⊤)
      have hc := hS.complete 2
      rw [Fin.sum_univ_two, h00, zero_mul, zero_add, inst.rate_coe (p := 5) rfl] at hc
      exact ⟨h00, by linarith⟩
    have ht0 : S.timeSpent 0 0 + S.timeSpent 1 0 = 10 := by
      have hc := hS.complete 0
      rw [Fin.sum_univ_two, inst.rate_coe (p := 10) rfl, inst.rate_coe (p := 10) rfl] at hc
      linarith
    have h5le : 5 ≤ S.makespan := by
      by_contra hlt; push Not at hlt
      have hnil : S.intervalsOn 0 1 = [] := by
        rw [Schedule.intervalsOn_eq_filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro b hb' hdec
        have hbj := (of_decide_eq_true hdec).2
        have hr := hS.toIsValid.release_le b hb'
        rw [hbj] at hr
        have hr1 : inst.release 1 = 5 := by simp [inst, rel]
        rw [hr1] at hr
        linarith [b.start_lt_stop, Schedule.stop_le_makespan hb']
      have h0 : S.timeSpent 0 1 = 0 := by rw [Schedule.timeSpent_eq_duration, hnil]; simp
      linarith [ht1.1]
    have hclip_m : ∀ i : Fin 2,
        intervalListDuration (clipIntervals 0 5 (S.machineIntervals i)) +
          intervalListDuration (clipIntervals 5 S.makespan (S.machineIntervals i)) =
          ∑ j : Fin 3, S.timeSpent i j := by
      intro i
      rw [S.sum_timeSpent_over_jobs i]
      exact intervalListDuration_clip_add
        (fun p hp => by
          obtain ⟨b, hb, _, rfl⟩ := Schedule.mem_machineIntervals_iff.mp hp
          exact ⟨(inst.release_nonneg b.job).trans (hS.toIsValid.release_le b hb),
            Schedule.stop_le_makespan hb⟩)
        (fun p hp => by
          obtain ⟨b, _, _, rfl⟩ := Schedule.mem_machineIntervals_iff.mp hp
          exact b.start_lt_stop)
    have hafter_m : ∀ i : Fin 2,
        intervalListDuration (clipIntervals 5 S.makespan (S.machineIntervals i)) ≤
          S.makespan - 5 := fun i =>
      interval_pack_sum_le h5le
        (intervalListDisjoint_clip (hS.toIsValid.machineIntervals_disjoint i)) clipIntervals_subset
    have hclip_drop : ∀ (i : Fin 2),
        clipIntervals 0 5 (S.machineIntervals i) = clipIntervals 0 5 (S.intervalsOn i 0) := by
      intro i
      have hdrop : ∀ L : List (Block (Fin 2) (Fin 3)),
          (∀ b ∈ L, inst.release b.job ≤ b.start) →
          clipIntervals 0 5 ((L.filter fun b => decide (b.machine = i)).map
            fun b => (b.start, b.stop)) =
          clipIntervals 0 5 ((L.filter fun b => decide (b.machine = i ∧ b.job = 0)).map
            fun b => (b.start, b.stop)) := by
        intro L hrel
        induction L with
        | nil => simp [clipIntervals_nil]
        | cons b tl ih =>
          have htl := ih fun c hc => hrel c (List.mem_cons_of_mem _ hc)
          have hrb := hrel b List.mem_cons_self
          simp only [List.filter_cons]
          by_cases hm : b.machine = i
          · by_cases hj : b.job = 0
            · simp only [hm, hj, and_self, decide_true, ↓reduceIte, List.map_cons,
                clipIntervals_cons, htl]
            · have hge5 : 5 ≤ b.start := by
                have : inst.release b.job = 5 := by simp [inst, rel, hj]
                linarith
              have hnotlt : ¬ max b.start 0 < min b.stop 5 := by
                intro h; have := lt_of_le_of_lt (le_max_left b.start 0) h
                linarith [min_le_right b.stop 5]
              simp only [hm, hj, and_false, decide_true, decide_false, Bool.false_eq_true,
                ↓reduceIte, List.map_cons, clipIntervals_cons, hnotlt, htl]
          · simp only [hm, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, htl]
      rw [Schedule.machineIntervals_eq_filter_map, Schedule.intervalsOn_eq_filter_map]
      exact hdrop S.blocks hS.toIsValid.release_le
    have hbefore_le :
        intervalListDuration (clipIntervals 0 5 (S.machineIntervals 0)) +
          intervalListDuration (clipIntervals 0 5 (S.machineIntervals 1)) ≤ 5 := by
      rw [hclip_drop 0, hclip_drop 1]
      have hperm : (S.intervalsOn 0 0 ++ S.intervalsOn 1 0).Perm (S.jobIntervals 0) := by
        have hsplit : ∀ L : List (Block (Fin 2) (Fin 3)),
            ((L.filter fun b => decide (b.machine = 0 ∧ b.job = 0)) ++
              (L.filter fun b => decide (b.machine = 1 ∧ b.job = 0))).Perm
              (L.filter fun b => decide (b.job = 0)) := by
          intro L
          induction L with
          | nil => simp
          | cons b tl ih =>
            simp only [List.filter_cons]
            rcases hfin2 b.machine with hm0 | hm1 <;> by_cases hj : b.job = 0
            · simp only [hm0, hj, and_self, decide_true, ↓reduceIte,
                show (0 : Fin 2) ≠ 1 by decide, false_and, decide_false, Bool.false_eq_true,
                List.cons_append]
              exact ih.cons b
            · simp only [hm0, hj, and_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ih
            · simp only [hm1, hj, and_self, decide_true, ↓reduceIte,
                show (1 : Fin 2) ≠ 0 by decide, false_and, decide_false, Bool.false_eq_true]
              exact List.perm_middle.trans (ih.cons b)
            · simp only [hm1, hj, and_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ih
        have hp := (hsplit S.blocks).map fun b => (b.start, b.stop)
        simpa only [Schedule.intervalsOn_eq_filter_map, Schedule.jobIntervals_eq_filter_map,
          List.map_append] using hp
      have hclip_perm : (clipIntervals 0 5 (S.intervalsOn 0 0) ++
          clipIntervals 0 5 (S.intervalsOn 1 0)).Perm (clipIntervals 0 5 (S.jobIntervals 0)) := by
        rw [← clipIntervals_append]
        exact clipIntervals_perm hperm
      rw [← intervalListDuration_append, intervalListDuration_perm hclip_perm]
      simpa only [sub_zero] using interval_pack_sum_le (by norm_num : (0 : ℝ) ≤ 5)
        (intervalListDisjoint_clip (hS.toIsValid.jobIntervals_disjoint 0)) clipIntervals_subset
    have hc0 := hclip_m 0; have hc1 := hclip_m 1
    rw [Fin.sum_univ_three] at hc0 hc1
    linarith [hafter_m 0, hafter_m 1]
  let b1 : Block (Fin 2) (Fin 3) := ⟨0, 0, 0, 5 / 2, by norm_num⟩
  let b2 : Block (Fin 2) (Fin 3) := ⟨0, 1, 5, 10, by norm_num⟩
  let b3 : Block (Fin 2) (Fin 3) := ⟨0, 0, 10, 25 / 2, by norm_num⟩
  let b4 : Block (Fin 2) (Fin 3) := ⟨1, 0, 5 / 2, 15 / 2, by norm_num⟩
  let b5 : Block (Fin 2) (Fin 3) := ⟨1, 2, 15 / 2, 25 / 2, by norm_num⟩
  let S_opt : Schedule (Fin 2) (Fin 3) := ⟨[b1, b2, b3, b4, b5]⟩
  have hSopt_disj : ∀ u v : Fin S_opt.blocks.length, u ≠ v →
      (S_opt.blocks[u]).machine = (S_opt.blocks[v]).machine ∨
        (S_opt.blocks[u]).job = (S_opt.blocks[v]).job →
      Disjoint (S_opt.blocks[u]).interval (S_opt.blocks[v]).interval := by
    apply Schedule.pairwise_of_listPairwise
      (R := fun x y => x.machine = y.machine ∨ x.job = y.job)
      (fun _ _ h => h.imp Eq.symm Eq.symm)
    simp only [S_opt, List.pairwise_cons, List.Pairwise.nil, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (intro hmj
       first
       | (rw [Block.interval_eq, Block.interval_eq,
            disjoint_Ico_iff (by dsimp [b1, b2, b3, b4, b5]; norm_num)
              (by dsimp [b1, b2, b3, b4, b5]; norm_num)]
          first
          | (left; dsimp [b1, b2, b3, b4, b5]; norm_num; done)
          | (right; dsimp [b1, b2, b3, b4, b5]; norm_num; done))
       | (simp only [b2, b3, b4, b5, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at hmj
          rcases hmj with h | h <;> omega))
  have hSopt_valid : S_opt.IsValid inst := by
    refine ⟨fun u v huv hm => hSopt_disj u v huv (Or.inl hm),
      fun u v huv hj => hSopt_disj u v huv (Or.inr hj), ?_, ?_⟩
    · intro b hb
      simp only [S_opt, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
        simp [b1, b2, b3, b4, b5, inst, rel] <;> norm_num
    · intro b hb
      simp only [S_opt, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
        simp [b1, b2, b3, b4, b5, inst, prc]
  have hSopt_resp : S_opt.RespectsDistribution d := by
    rw [Schedule.respectsDistribution_iff]
    intro i j
    rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map]
    (rcases hfin2 i with rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
      simp [S_opt, b1, b2, b3, b4, b5, htm]) <;> norm_num
  have hSopt_feas : S_opt.IsFeasible inst := by
    refine ⟨hSopt_valid, fun j => ?_⟩
    have hsum := d.sum_eq_one j
    convert hsum using 2 with i
    rw [(Schedule.respectsDistribution_iff S_opt d).mp hSopt_resp i j,
      ← Distribution.x_eq_timeMatrix_mul_rate]
  have hSopt_m_le : S_opt.makespan ≤ 25 / 2 := by
    rw [Schedule.makespan_le_iff]
    refine ⟨by norm_num, fun b hb => ?_⟩
    simp only [S_opt, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> (dsimp [b1, b2, b3, b4, b5]; norm_num)
  have hSopt_m_eq : S_opt.makespan = 25 / 2 := le_antisymm hSopt_m_le (hlb_sched S_opt hSopt_feas)
  have hSopt_opt : S_opt.IsOptimal inst :=
    (Schedule.isOptimal_iff inst S_opt).mpr
      ⟨hSopt_feas, fun S' hS' => hSopt_m_eq ▸ hlb_sched S' hS'⟩
  have h42_ge15 : ∀ S : Schedule (Fin 2) (Fin 3), S.IsFeasible inst →
      Set.Ico (0 : ℝ) 5 ⊆ S.activeSet 0 0 → Set.Ico (5 : ℝ) 10 ⊆ S.activeSet 1 0 →
      15 ≤ S.makespan := by
    intro S hS _ h10_sub
    have ht12 : S.timeSpent 1 2 = 5 := by
      have h00 := hS.toIsValid.timeSpent_eq_zero_of_top (rfl : inst.proc 0 2 = ⊤)
      have hc := hS.complete 2
      rw [Fin.sum_univ_two, h00, zero_mul, zero_add, inst.rate_coe (p := 5) rfl] at hc
      linarith
    have hge10 : 10 ≤ S.makespan := by
      have h10_le : ∀ x ∈ Set.Ico (5 : ℝ) 10, x < S.makespan := fun x hx => by
        obtain ⟨b, hb, _, _, hxp⟩ := Schedule.mem_activeSet_iff.mp (h10_sub hx)
        exact lt_of_lt_of_le hxp.2 (Schedule.stop_le_makespan hb)
      by_contra hlt; push Not at hlt
      have hmid : (max 5 S.makespan + 10) / 2 ∈ Set.Ico (5 : ℝ) 10 :=
        ⟨by linarith [le_max_left (5 : ℝ) S.makespan, max_lt (by norm_num : (5 : ℝ) < 10) hlt],
         by linarith [max_lt (by norm_num : (5 : ℝ) < 10) hlt]⟩
      linarith [h10_le _ hmid, le_max_right (5 : ℝ) S.makespan]
    have hsub10 : ∀ p ∈ S.intervalsOn 1 2, 10 ≤ p.1 ∧ p.2 ≤ S.makespan := by
      intro p hp
      obtain ⟨b, hb, ⟨hbm, hbj⟩, rfl⟩ := Schedule.mem_intervalsOn_iff.mp hp
      refine ⟨?_, Schedule.stop_le_makespan hb⟩
      by_contra hlt; push Not at hlt
      have hrb : 5 ≤ b.start := by
        have := hS.toIsValid.release_le b hb
        rw [hbj] at this
        have hr2 : inst.release 2 = 5 := by simp [inst, rel]
        rwa [hr2] at this
      have hmem2 : b.start ∈ S.activeSet 1 2 :=
        Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, le_rfl, b.start_lt_stop⟩
      have hmem0 : b.start ∈ S.activeSet 1 0 := h10_sub ⟨hrb, hlt⟩
      exact Set.disjoint_iff.mp
        (hS.toIsValid.activeSet_disjoint_of_ne_job 1 (by decide : (2 : Fin 3) ≠ 0))
        ⟨hmem2, hmem0⟩
    have hpack := interval_pack_sum_le hge10
      (hS.toIsValid.intervalsOn_disjoint 1 2) hsub10
    rw [← Schedule.timeSpent_eq_duration] at hpack
    linarith
  exact ⟨inst, d, S_opt, hLP3_opt, hMILP_opt, hdp, hpc, h1, htm.1, htm.2.1,
    hSopt_opt, hSopt_resp, hSopt_m_eq, hlb_sched, h42_ge15⟩

/-- **Negated-universal refutation of the Section 4.2 optimality claim
(`main.tex:100-104`, `main.tex:182-186`)**: it is false that whenever a distribution `d` is
`LP3`- and `MILP`-optimal at `C` with at most `m - 1` preemptions and
`AtMostOnePreemptedPerMachine`, there exists a globally optimal schedule achieving makespan `C`
or extending the Section 4.2 preempted-job placement. -/
theorem section_4_2_optimality_disproof :
    ¬ ∀ (inst : UnrelatedInstance (Fin 2) (Fin 3)) (d : Distribution inst) (C : ℝ),
      d.LP3Optimal C → d.MILPOptimal C → d.distPreemptions ≤ 1 →
      d.AtMostOnePreemptedPerMachine →
      ∃ S : Schedule (Fin 2) (Fin 3),
        S.IsOptimal inst ∧
        (S.makespan = C ∨
          (Set.Ico (0 : ℝ) (d.timeMatrix 0 0) ⊆ S.activeSet 0 0 ∧
           Set.Ico (d.timeMatrix 0 0) (d.timeMatrix 0 0 + d.timeMatrix 1 0) ⊆
             S.activeSet 1 0)) := by
  intro h
  obtain ⟨inst, d, S_opt, hLP3, hMILP, hpre, _, h1, htm00, htm10, hSopt_opt, _, hms, hlb, h42⟩ :=
    section_4_2_not_optimal_for_lp3_and_milp
  obtain ⟨S, hSopt, hcase⟩ := h inst d 10 hLP3 hMILP (by omega) h1
  have hSfeas := ((Schedule.isOptimal_iff inst S).mp hSopt).1
  rcases hcase with hC | ⟨h0, h10⟩
  · linarith [hlb S hSfeas]
  · rw [htm00] at h0 h10
    rw [htm10] at h10
    have hge15 := h42 S hSfeas h0 (by simpa [show (5 : ℝ) + 5 = 10 by norm_num] using h10)
    have hle_opt := ((Schedule.isOptimal_iff inst S).mp hSopt).2 S_opt
      ((Schedule.isOptimal_iff inst S_opt).mp hSopt_opt).1
    linarith

end Papers.arxiv_2205_02351
