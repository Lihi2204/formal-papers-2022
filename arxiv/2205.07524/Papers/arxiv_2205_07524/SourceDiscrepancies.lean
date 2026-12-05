module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Kaan Topaloglu, Banu Kabakulak, "A
   Two-Phase Method for Production Planning and Machine Speed Optimization Problem",
   arXiv:2205.07524 (v1), https://arxiv.org/abs/2205.07524. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07524.ComputationalScenarios

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancies and Concrete Counterexamples (`arXiv:2205.07524v1`)

This module records three repairable discrepancies found in the compiled LaTeX source of Mustafa
Kaan Topaloglu and Banu Kabakulak, *A Two-Phase Method for Production Planning and Machine Speed
Optimization Problem* (`arXiv:2205.07524v1`), together with concrete counterexamples on the
paper's own Turkish felt factory parameter carrier (`feltLSMSParams`, `feltBenchmarkParams`). All
three discrepancies are documented in `README.md#formalization-notes` and repaired in
`LSMSModel.lean`, `Subproblems.lean`, `TwoPhaseHeuristic.lean`, and `ComputationalScenarios.lean`.

1. **Discrepancy 1 — Horizon-Sum Constraint (4) vs. Zero-WIP Crane Transfer (`main.tex:296, 320,
   475, 477, 542, 548`)**: Equation (4) sums chemical-product production over the
   entire planning horizon ($\sum_t y_{i,1,t} = \sum_t y_{i,2,t}$ for $i \in \{3, 4\}$) rather than
   enforcing per-period balance ($y_{i,1,t} = y_{i,2,t}$ for each $t$). On the concrete 3-period
   felt factory instance `discrepancy1Params` (`cap = .low`, `inv = .low`, zero initial WIP),
   `discrepancy1Solution` satisfies `IsLSMSFeasible` yet produces 25 units of chemical cylinder on
   PL2 in period 0 while PL1 produces 0 units (`exists_lsmsFeasible_pl2_before_pl1_and_surpass`),
   surpassing the single-period PL1 bound $12.6$ with zero prior WIP (contradicting `main.tex:548`)
   and forcing `sp2OptimalSpeed ... pl2 0 = 25.2 < 26.6` (contradicting `main.tex:475, 477, 542`).
   *Repair*: `SatisfiesPerPeriodChemicalFlow` and `IsLSMSFeasiblePerPeriod` (`LSMSModel.lean`),
   under which `felt_pl2_sp2OptimalSpeed_eq` and `felt_finished_output_surpass_requires_prior_wip`
   hold without extra assumptions (`ComputationalScenarios.lean`).
2. **Discrepancy 2 — Omitted Constraints (3) and (11) in Literal $\text{SP}_1$ and $\text{SP}_2$
   (`main.tex:350-351, 360-364`)**: The compiled subproblem displays list constraints
   `(13), (4)–(7), (9)–(10)` for $\text{SP}_1$ (omitting route-gating Eq. (3) and
   zero-cylinder-WIP Eq. (11)) and `(15)–(18), (8)–(10)` for $\text{SP}_2$ (omitting Eq. (11)). On
   `feltBenchmarkParams`, `exists_sp1Literal_not_lsmsFeasible` exhibits a literal $\text{SP}_1$
   solution violating both Eq. (3) and Eq. (11) (hence infeasible for LSMS), and
   `exists_sp2Literal_not_unique_and_violates_nowip` exhibits two literal $\text{SP}_2$ solutions
   with identical $\hat{y}$ and $v$ but distinct cylinder WIP $u_{1,0} \in \{0, 1\}$, violating
   Eq. (11) and breaking inventory uniqueness.
   *Repair*: `IsSP1Feasible` (adding (3) and (11)) and `IsSP2Feasible` (adding (11)) in
   `Subproblems.lean`.
3. **Discrepancy 3 — Inverted Loop-Termination Flag in Algorithm 1 (`main.tex:374, 386, 388,
   395-400`)**: Algorithm 1 initializes `loop ← true` (Step 0), loops `While loop ← true` (Step 2),
   sets `condition ← true` when $(y, v, s, u)$ changes and `condition ← false` otherwise
   (Steps 9–11), and then continues on `condition ← false` (Step 13) while setting `loop ← false`
   on `condition ← true` (Step 14). As proved in `algorithm1LiteralLoopNext_fixedPoint_continues`
   and `algorithm1LiteralLoopNext_changed_halts`, this halts immediately after the first improving
   iteration and loops forever at a fixed point.
   *Repair*: `twoPhaseIter` (`TwoPhaseHeuristic.lean`) stops upon reaching a fixed point and
   continues when consecutive solutions differ, bounded by `Tmax`.

## Main declarations

* `Papers.arxiv_2205_07524.discrepancy1Params`,
  `Papers.arxiv_2205_07524.discrepancy1Solution`,
  `Papers.arxiv_2205_07524.exists_lsmsFeasible_pl2_before_pl1_and_surpass`,
  `Papers.arxiv_2205_07524.exists_lsmsFeasible_felt_pl2_sp2OptimalSpeed_lt`.
* `Papers.arxiv_2205_07524.exists_sp1Literal_not_lsmsFeasible`,
  `Papers.arxiv_2205_07524.exists_sp2Literal_not_unique_and_violates_nowip`.
* `Papers.arxiv_2205_07524.algorithm1LiteralLoopNext_fixedPoint_continues`,
  `Papers.arxiv_2205_07524.algorithm1LiteralLoopNext_changed_halts`.

## Source correspondence

* `main.tex:296, 320, 475, 477, 542, 548` (Discrepancy 1): `discrepancy1Params`,
  `discrepancy1Solution`, `exists_lsmsFeasible_pl2_before_pl1_and_surpass`,
  `exists_lsmsFeasible_felt_pl2_sp2OptimalSpeed_lt`.
* `main.tex:350-351, 360-364` (Discrepancy 2): `exists_sp1Literal_not_lsmsFeasible`,
  `exists_sp2Literal_not_unique_and_violates_nowip`.
* `main.tex:374, 386, 388, 395-400` (Discrepancy 3):
  `algorithm1LiteralLoopNext_fixedPoint_continues`, `algorithm1LiteralLoopNext_changed_halts`.

## Formalization Notes

All three discrepancies formalized here are logged in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2205_07524

/-! ### Discrepancy 1: Horizon-Sum Equation (4) vs. Per-Period Crane Transfer -/

/-- Three-period demand profile for Discrepancy 1: 25 units of Chemical Cylinder ($i = 3$)
demanded in period 0 and 0 in all other product-period pairs. -/
def discrepancy1Demand (i : ProductIdx) (t : Fin 3) : ℝ :=
  if i = chemCylinder ∧ t.val = 0 then 25 else 0

/-- Concrete 3-period felt factory parameter instance (`cap = .low`, `inv = .low`, zero initial
inventories) used to witness Discrepancy 1. -/
def discrepancy1Params : LSMSParams 3 :=
  feltLSMSParams .low .low discrepancy1Demand

/-- Schedule on `discrepancy1Params` that processes 25 units of Chemical Cylinder on PL2 in
period 0 while PL1 produces 0 units in period 0 and 12.5 units in each of periods 1 and 2,
satisfying the literal horizon-sum constraint (4) ($\sum_t y_{3,1,t} = 25 = \sum_t y_{3,2,t}$). -/
def discrepancy1Solution : LSMSSolution 3 where
  y := fun i m t ↦
    if i = chemCylinder ∧ m = pl1 then
      if t.val = 0 then 0 else 12.5
    else if i = chemCylinder ∧ m = pl2 ∧ t.val = 0 then 25
    else 0
  s := fun _ _ ↦ 0
  u := fun _ _ ↦ 0
  v := fun m _ ↦
    match m.val with
    | 0 => 50
    | 1 => 22.2
    | _ => 80

/-- `discrepancy1Solution` satisfies every constraint (2)–(11) of the literal compiled LSMS model
on `discrepancy1Params`. -/
theorem isLSMSFeasible_discrepancy1Solution :
    IsLSMSFeasible discrepancy1Params discrepancy1Solution := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m t
    change ∑ i : ProductIdx, discrepancy1Solution.y i m t * discrepancy1Solution.v m t ≤ 630
    rw [Fin.sum_univ_four]
    fin_cases m <;> fin_cases t <;>
      simp only [discrepancy1Solution, chemCylinder_def, pl1_def, pl2_def] <;>
      norm_num
  · intro i m t
    rw [LSMSParams.totalDemand_def, Fin.sum_univ_three]
    change discrepancy1Solution.y i m t ≤
      (discrepancy1Demand i 0 + discrepancy1Demand i 1 + discrepancy1Demand i 2) * routeMatrix i m
    fin_cases i <;> fin_cases m <;> fin_cases t <;>
      simp only [discrepancy1Demand, discrepancy1Solution,
        routeMatrix_def, routeMatrixNat_def, chemCylinder_def, pl1_def, pl2_def, cm_def] <;>
      norm_num
  · constructor
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [discrepancy1Solution, chemCylinder_def, pl1_def, pl2_def]
      norm_num
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [discrepancy1Solution, chemPlaque_def, chemCylinder_def, pl1_def, pl2_def]
      norm_num
  · intro i t
    rw [prevEndInv_def, prevPeriodVal_def]
    change (if t.val = 0 then (0 : ℝ) else 0) + discrepancy1Solution.y i (lastMachine i) t =
      discrepancy1Demand i t + 0
    fin_cases i <;> fin_cases t <;>
      simp only [discrepancy1Demand, discrepancy1Solution, chemCylinder_def, pl1_def, pl2_def] <;>
      norm_num
  · intro t
    rw [prevWipInv_def, prevPeriodVal_def]
    change (if t.val = 0 then (0 : ℝ) else 0) + discrepancy1Solution.y nonChemPlaque pl1 t =
      discrepancy1Solution.y nonChemPlaque cm t + 0
    fin_cases t <;>
      simp only [discrepancy1Solution, nonChemPlaque_def, chemCylinder_def, pl1_def, cm_def] <;>
      norm_num
  · intro t
    rw [prevWipInv_def, prevPeriodVal_def]
    change (if t.val = 0 then (0 : ℝ) else 0) + discrepancy1Solution.y chemPlaque pl2 t =
      discrepancy1Solution.y chemPlaque cm t + 0
    fin_cases t <;>
      simp only [discrepancy1Solution, chemPlaque_def, chemCylinder_def, pl2_def, cm_def] <;>
      norm_num
  · intro m t
    fin_cases m
    · change (50 : ℝ) ≤ 50 ∧ (50 : ℝ) ≤ 80; norm_num
    · change (22.2 : ℝ) ≤ 22.2 ∧ (22.2 : ℝ) ≤ 26.6; norm_num
    · change (80 : ℝ) ≤ 80 ∧ (80 : ℝ) ≤ 80; norm_num
  · intro t
    change ∑ i : ProductIdx, discrepancy1Solution.s i t ≤ 6
    rw [Fin.sum_univ_four]
    simp only [discrepancy1Solution]
    norm_num
  · intro t
    change ∑ i : ProductIdx, discrepancy1Solution.u i t ≤ 3
    rw [Fin.sum_univ_four]
    simp only [discrepancy1Solution]
    norm_num
  · intro t
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
    intro i m t
    fin_cases i <;> fin_cases m <;> fin_cases t <;>
      simp only [discrepancy1Solution, chemCylinder_def, pl1_def, pl2_def] <;>
      norm_num

/-- **Counterexample to literal Eq. (4) vs. `main.tex:320, 548`**: under the literal horizon-sum
chemical-flow constraint (4) (`IsLSMSFeasible`), the concrete felt factory instance
`discrepancy1Params` admits a feasible schedule in which period 0 produces 0 units on PL1 and 25
units of finished chemical cylinder on PL2, surpassing the single-period PL1 maximum
`maxSinglePeriodPL1Output .low = 12.6` with zero prior WIP inventory. -/
theorem exists_lsmsFeasible_pl2_before_pl1_and_surpass :
    ∃ sol : LSMSSolution 3,
      IsLSMSFeasible discrepancy1Params sol ∧
      sol.y chemCylinder pl1 0 = 0 ∧
      sol.y chemCylinder pl2 0 = 25 ∧
      maxSinglePeriodPL1Output .low < ∑ i : ProductIdx, sol.y i (lastMachine i) 0 ∧
      prevWipInv discrepancy1Params sol.u nonChemPlaque 0 +
        prevWipInv discrepancy1Params sol.u chemPlaque 0 = 0 := by
  refine ⟨discrepancy1Solution, isLSMSFeasible_discrepancy1Solution, ?_, ?_, ?_, ?_⟩
  · simp [discrepancy1Solution]
  · simp [discrepancy1Solution, pl2_def, pl1_def]
  · rw [maxSinglePeriodPL1Output_low, Fin.sum_univ_four]
    simp only [discrepancy1Solution, lastMachine_nonChemCylinder, lastMachine_nonChemPlaque,
      lastMachine_chemCylinder, lastMachine_chemPlaque, nonChemCylinder_def, nonChemPlaque_def,
      chemCylinder_def, chemPlaque_def, pl1_def, pl2_def, cm_def]
    norm_num
  · rw [prevWipInv_def, prevWipInv_def, prevPeriodVal_def, prevPeriodVal_def]
    change (if (0 : Fin 3).val = 0 then (0 : ℝ) else 0) +
      (if (0 : Fin 3).val = 0 then (0 : ℝ) else 0) = 0
    norm_num

/-- **Counterexample to literal Eq. (4) vs. `main.tex:475, 477, 542`**: under the literal
horizon-sum constraint (4) (`IsLSMSFeasible`), `discrepancy1Params` admits a feasible schedule
whose $\text{SP}_2$-optimal unit processing time on PL2 in period 0 is $630 / 25 = 25.2 < 26.6$,
refuting the paper's claim that PL2 always operates at $v_2^{\max} = 26.6$ without per-period
chemical balance. -/
theorem exists_lsmsFeasible_felt_pl2_sp2OptimalSpeed_lt :
    ∃ sol : LSMSSolution 3,
      IsLSMSFeasible discrepancy1Params sol ∧
      sp2OptimalSpeed discrepancy1Params sol.y pl2 0 = 25.2 ∧
      sp2OptimalSpeed discrepancy1Params sol.y pl2 0 < feltVMax pl2 := by
  refine ⟨discrepancy1Solution, isLSMSFeasible_discrepancy1Solution, ?_, ?_⟩
  · have hSum : ∑ i : ProductIdx, discrepancy1Solution.y i pl2 0 = 25 := by
      rw [Fin.sum_univ_four]
      simp only [discrepancy1Solution, chemCylinder_def, pl1_def, pl2_def]
      norm_num
    rw [sp2OptimalSpeed_def, hSum]
    change (if (25 : ℝ) ≤ 0 then (26.6 : ℝ) else min 26.6 (630 / 25)) = 25.2
    norm_num
  · have hSum : ∑ i : ProductIdx, discrepancy1Solution.y i pl2 0 = 25 := by
      rw [Fin.sum_univ_four]
      simp only [discrepancy1Solution, chemCylinder_def, pl1_def, pl2_def]
      norm_num
    rw [sp2OptimalSpeed_def, hSum, feltVMax_pl2]
    change (if (25 : ℝ) ≤ 0 then (26.6 : ℝ) else min 26.6 (630 / 25)) < 26.6
    norm_num

/-! ### Discrepancy 2: Omitted Constraints (3) and (11) in Literal $\text{SP}_1$ / $\text{SP}_2$ -/

/-- **Counterexample to literal $\text{SP}_1$ (`main.tex:351`)**: on `feltBenchmarkParams` with
fixed speed `vHat := (jitSolution feltBenchmarkParams).v`, omitting Eqs. (3) and (11) in literal
$\text{SP}_1$ admits a feasible point `(y', s', u')` that produces on the forbidden pair
`(nonChemCylinder, pl2)` (violating Eq. (3)) and stores cylinder WIP `u' nonChemCylinder 0 = 1`
(violating Eq. (11)), hence is infeasible for the full LSMS model. -/
theorem exists_sp1Literal_not_lsmsFeasible :
    let jit := jitSolution feltBenchmarkParams
    ∃ x : SP1Vars 10,
      IsSP1FeasibleLiteral feltBenchmarkParams jit.v x ∧
      ¬ SatisfiesTotalDemandBound feltBenchmarkParams x.1 ∧
      ¬ SatisfiesZeroCylinderWip x.2.2 ∧
      ¬ IsLSMSFeasible feltBenchmarkParams ⟨x.1, x.2.1, x.2.2, jit.v⟩ := by
  dsimp only
  set jit := jitSolution feltBenchmarkParams
  let y' : ProductIdx → MachineIdx → Fin 10 → ℝ := fun i m t ↦
    if i = nonChemCylinder ∧ m = pl2 ∧ t = 0 then 1 else jit.y i m t
  let u' : ProductIdx → Fin 10 → ℝ := fun i t ↦
    if i = nonChemCylinder ∧ t = 0 then 1 else 0
  have hFeas := isLSMSFeasible_jit_feltBenchmarkParams
  have hSP1Jit := (isLSMSFeasible_iff_sp1_and_speedBounds feltBenchmarkParams jit).mp hFeas |>.1
  have hv2 : ∀ t : Fin 10, jit.v pl2 t = 26.6 := fun t ↦
    felt_pl2_sp2OptimalSpeed_eq .low .low feltBenchmarkDemand
      isLSMSFeasiblePerPeriod_jit_feltBenchmarkParams t
  have hLit : IsSP1FeasibleLiteral feltBenchmarkParams jit.v (y', jit.s, u') := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hSP1Jit.2.2.2.2.2.2.1, ?_, ?_⟩
    · intro m t
      by_cases hmt : m = pl2 ∧ t = 0
      · rcases hmt with ⟨rfl, rfl⟩
        change ∑ i : ProductIdx, y' i pl2 0 * jit.v pl2 0 ≤ 630
        rw [Fin.sum_univ_four, hv2 0]
        simp only [y', jit, jitSolution_y, nonChemCylinder_def, pl2_def]
        rw [show routeMatrix 1 1 = 0 from routeMatrix_nonChemPlaque_pl2,
          show routeMatrix 2 1 = 1 from routeMatrix_chemCylinder_pl2,
          show routeMatrix 3 1 = 1 from routeMatrix_chemPlaque_pl2]
        change (1 : ℝ) * 26.6 + (10 * 0.04 * 0) * 26.6 + (10 * 0.64 * 1) * 26.6 +
          (10 * 0.16 * 1) * 26.6 ≤ 630
        norm_num
      · change ∑ i : ProductIdx, y' i m t * jit.v m t ≤ feltBenchmarkParams.mCap t
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) (hFeas.1 m t)
        have hne : ¬ (i = nonChemCylinder ∧ m = pl2 ∧ t = 0) := fun h ↦ hmt ⟨h.2.1, h.2.2⟩
        simp only [y', hne, ↓reduceIte]
        rfl
    · constructor
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        change y' chemCylinder pl1 t = y' chemCylinder pl2 t
        have h1 : y' chemCylinder pl1 t = jit.y chemCylinder pl1 t := by
          simp [y', chemCylinder_def, nonChemCylinder_def]
        have h2 : y' chemCylinder pl2 t = jit.y chemCylinder pl2 t := by
          simp [y', chemCylinder_def, nonChemCylinder_def]
        rw [h1, h2]
        exact (isLSMSFeasiblePerPeriod_jit_feltBenchmarkParams.2 t).1
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        change y' chemPlaque pl1 t = y' chemPlaque pl2 t
        have h1 : y' chemPlaque pl1 t = jit.y chemPlaque pl1 t := by
          simp [y', chemPlaque_def, nonChemCylinder_def]
        have h2 : y' chemPlaque pl2 t = jit.y chemPlaque pl2 t := by
          simp [y', chemPlaque_def, nonChemCylinder_def]
        rw [h1, h2]
        exact (isLSMSFeasiblePerPeriod_jit_feltBenchmarkParams.2 t).2
    · intro i t
      change prevEndInv feltBenchmarkParams jit.s i t + y' i (lastMachine i) t =
        feltBenchmarkParams.d i t + jit.s i t
      have hne : ¬ (i = nonChemCylinder ∧ lastMachine i = pl2 ∧ t = 0) := by
        rintro ⟨rfl, hlast, _⟩
        cases hlast
      have hy : y' i (lastMachine i) t = jit.y i (lastMachine i) t := by
        simp only [y', hne, ↓reduceIte]
      rw [hy]
      exact hFeas.2.2.2.1 i t
    · intro t
      have hu : u' nonChemPlaque = jit.u nonChemPlaque := by
        funext s; simp [u', jit, jitSolution_u, nonChemPlaque_def, nonChemCylinder_def]
      have hy1 : y' nonChemPlaque pl1 t = jit.y nonChemPlaque pl1 t := by
        simp [y', nonChemPlaque_def, nonChemCylinder_def]
      have hy3 : y' nonChemPlaque cm t = jit.y nonChemPlaque cm t := by
        simp [y', nonChemPlaque_def, nonChemCylinder_def]
      simpa only [prevWipInv_def, hu, hy1, hy3] using hFeas.2.2.2.2.1 t
    · intro t
      have hu : u' chemPlaque = jit.u chemPlaque := by
        funext s; simp [u', jit, jitSolution_u, chemPlaque_def, nonChemCylinder_def]
      have hy2 : y' chemPlaque pl2 t = jit.y chemPlaque pl2 t := by
        simp [y', chemPlaque_def, nonChemCylinder_def]
      have hy3 : y' chemPlaque cm t = jit.y chemPlaque cm t := by
        simp [y', chemPlaque_def, nonChemCylinder_def]
      simpa only [prevWipInv_def, hu, hy2, hy3] using hFeas.2.2.2.2.2.1 t
    · intro t
      change ∑ i : ProductIdx, u' i t ≤ 3
      rw [Fin.sum_univ_four]
      simp only [u', nonChemCylinder_def]
      by_cases ht0 : t = 0
      · simp [ht0]
      · simp [ht0]
    · refine ⟨fun i m t ↦ ?_, fun _ _ ↦ le_rfl, fun i t ↦ ?_⟩
      · dsimp only [y']
        split_ifs
        · norm_num
        · exact hFeas.2.2.2.2.2.2.2.2.2.2.1 i m t
      · dsimp only [u']
        split_ifs <;> norm_num
  have hNotDem : ¬ SatisfiesTotalDemandBound feltBenchmarkParams y' := by
    intro hDem
    have h0 := hDem nonChemCylinder pl2 0
    simp only [y', routeMatrix_nonChemCylinder_pl2, mul_zero, and_self, ↓reduceIte] at h0
    linarith
  have hNotZero : ¬ SatisfiesZeroCylinderWip u' := by
    intro hZero
    have h0 := (hZero 0).1
    simp only [u', and_self, ↓reduceIte] at h0
    norm_num at h0
  exact ⟨(y', jit.s, u'), hLit, hNotDem, hNotZero, fun hLSMS ↦ hNotDem hLSMS.2.1⟩

/-- **Counterexample to literal $\text{SP}_2$ (`main.tex:364`)**: on `feltBenchmarkParams` with
fixed production $\hat{y} = (\mathrm{jitSolution}\ \mathrm{feltBenchmarkParams}).y$, omitting
Eq. (11) in literal $\text{SP}_2$ admits two feasible points with identical speeds $v$ and
end-item inventories $s$ but distinct WIP trajectories ($u_{1,0} = 0$ vs. $u_{1,0} = 1$), breaking
inventory uniqueness and producing an LSMS-infeasible point. -/
theorem exists_sp2Literal_not_unique_and_violates_nowip :
    let jit := jitSolution feltBenchmarkParams
    ∃ x₁ x₂ : SP2Vars 10,
      IsSP2FeasibleLiteral feltBenchmarkParams jit.y x₁ ∧
      IsSP2FeasibleLiteral feltBenchmarkParams jit.y x₂ ∧
      x₁.1 = x₂.1 ∧
      x₁.2.2 ≠ x₂.2.2 ∧
      ¬ SatisfiesZeroCylinderWip x₂.2.2 ∧
      ¬ IsLSMSFeasible feltBenchmarkParams ⟨jit.y, x₂.2.1, x₂.2.2, x₂.1⟩ := by
  dsimp only
  set jit := jitSolution feltBenchmarkParams
  let u' : ProductIdx → Fin 10 → ℝ := fun i t ↦
    if i = nonChemCylinder ∧ t = 0 then 1 else 0
  have hFeas := isLSMSFeasible_jit_feltBenchmarkParams
  have hSP2Jit := (isLSMSFeasible_iff_sp1_and_sp2 feltBenchmarkParams jit).mp hFeas |>.2
  have hLit₁ : IsSP2FeasibleLiteral feltBenchmarkParams jit.y (jit.v, jit.s, jit.u) :=
    hSP2Jit.to_literal
  have hLit₂ : IsSP2FeasibleLiteral feltBenchmarkParams jit.y (jit.v, jit.s, u') := by
    refine ⟨hSP2Jit.1, hSP2Jit.2.1, ?_, ?_, hSP2Jit.2.2.2.2.1, hSP2Jit.2.2.2.2.2.1, ?_,
      fun _ _ ↦ le_rfl, ?_⟩
    · intro t
      have hu : u' nonChemPlaque = jit.u nonChemPlaque := by
        funext s; simp [u', jit, jitSolution_u, nonChemPlaque_def, nonChemCylinder_def]
      simpa only [prevWipInv_def, hu] using hSP2Jit.2.2.1 t
    · intro t
      have hu : u' chemPlaque = jit.u chemPlaque := by
        funext s; simp [u', jit, jitSolution_u, chemPlaque_def, nonChemCylinder_def]
      simpa only [prevWipInv_def, hu] using hSP2Jit.2.2.2.1 t
    · intro t
      change ∑ i : ProductIdx, u' i t ≤ 3
      rw [Fin.sum_univ_four]
      simp only [u', nonChemCylinder_def]
      by_cases ht0 : t = 0
      · simp [ht0]
      · simp [ht0]
    · intro i t
      dsimp only [u']
      split_ifs <;> norm_num
  have hNe : jit.u ≠ u' := by
    intro hEq
    have h0 := congrArg (fun f ↦ f nonChemCylinder 0) hEq
    simp only [jit, jitSolution_u, u', and_self, ↓reduceIte] at h0
    norm_num at h0
  have hNotZero : ¬ SatisfiesZeroCylinderWip u' := by
    intro hZero
    have h0 := (hZero 0).1
    simp only [u', and_self, ↓reduceIte] at h0
    norm_num at h0
  exact ⟨(jit.v, jit.s, jit.u), (jit.v, jit.s, u'), hLit₁, hLit₂, rfl, hNe, hNotZero,
    fun hLSMS ↦ hNotZero hLSMS.2.2.2.2.2.2.2.2.2.1⟩

/-! ### Discrepancy 3: Inverted Termination Flag in Algorithm 1 -/

/-- **Discrepancy 3a (`main.tex:374, 386, 388, 395-400`)**: in the literal pseudocode of
Algorithm 1, when two consecutive iterations produce identical solutions (`changed = false`),
Step 11 sets `condition ← false` and Step 13 leaves `loop = true`, causing an infinite loop at a
fixed point. -/
theorem algorithm1LiteralLoopNext_fixedPoint_continues :
    algorithm1LiteralLoopNext false = true := rfl

/-- **Discrepancy 3b (`main.tex:374, 386, 388, 395-400`)**: in the literal pseudocode of
Algorithm 1, when two consecutive iterations produce distinct solutions (`changed = true`),
Step 10 sets `condition ← true` and Step 14 sets `loop ← false`, causing premature termination
after the first improving iteration. -/
theorem algorithm1LiteralLoopNext_changed_halts :
    algorithm1LiteralLoopNext true = false := rfl

end Papers.arxiv_2205_07524

end
