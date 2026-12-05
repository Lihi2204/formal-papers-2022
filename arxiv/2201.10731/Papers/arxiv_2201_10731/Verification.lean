module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minling Feng, Kunpeng Wu, Shaofeng Lu, "A
   fast-solved model for energy-efficient train control based on convex optimization",
   arXiv:2201.10731 (v1), https://arxiv.org/abs/2201.10731. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2201_10731.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent Verification Simulation Procedure and Recalculation Discrepancy Analysis

This module formalizes the independent verification simulation procedure used to recalculate net
electrical energy consumption and actual train running time for candidate position-speed
trajectories, proves its exact loop-to-sum equivalence, conservation laws, and piecewise-linear
epigraph equivalence, derives exact segmentwise and cumulative discretization discrepancy formulas
between the recalculation simulator and the discrete energy-efficient train control (EETC)
optimization model, and instantiates the analysis on the 238-segment Qingdao Metro Line 11
benchmark under standard Lean axioms.

Given $N + 1$ candidate position-speed points $(d_k, v_k)_{k=0}^N$, over each segment
$i \in \{0, \dots, N - 1\}$ connecting $(d_i, v_i)$ (`castSucc`) to $(d_{i+1}, v_{i+1})$ (`succ`),
the verification simulator evaluates segment average speed $v_{\mathrm{ave}} = (v_{i+1} + v_i) / 2$,
segment length $\Delta d_i = d_{i+1} - d_i$, elapsed segment time $\Delta d_i / v_{\mathrm{ave}}$,
Davis drag energy $e_1 = (A + B v_{\mathrm{ave}} + C v_{\mathrm{ave}}^2)\Delta d_i$, kinetic energy
change $e_2 = \frac{1}{2} M (v_{i+1}^2 - v_i^2)$, gravitational potential energy change
$e_3 = M g \Delta H_i$, net mechanical work $e_4 = e_1 + e_2 + e_3$, and electrical energy via
traction/regenerative-braking sign branching ($e_4 / \eta_t$ if $e_4 \ge 0$, else $e_4 \eta_b$).

## Main declarations

- **Verification simulation quantities and accumulator loop**:
  `Papers.arxiv_2201_10731.simAvgSpeed`, `Papers.arxiv_2201_10731.simAvgSpeed_pos`,
  `Papers.arxiv_2201_10731.simSegDist`, `Papers.arxiv_2201_10731.simSegTime`,
  `Papers.arxiv_2201_10731.simSegTime_pos`, `Papers.arxiv_2201_10731.simDragEnergy`,
  `Papers.arxiv_2201_10731.simKineticEnergyChange`,
  `Papers.arxiv_2201_10731.simPotentialEnergyChange`, `Papers.arxiv_2201_10731.simMechEnergy`,
  `Papers.arxiv_2201_10731.simElecEnergyStep`, `Papers.arxiv_2201_10731.simSegElecEnergy`,
  `Papers.arxiv_2201_10731.simTotalEnergy`, `Papers.arxiv_2201_10731.simTotalTime`,
  `Papers.arxiv_2201_10731.verificationProcedureLoop`,
  `Papers.arxiv_2201_10731.verificationProcedureLoop_eq_totals`.
- **Conservation laws and epigraph equivalence**: `Papers.arxiv_2201_10731.sum_simSegDist`,
  `Papers.arxiv_2201_10731.uniformGrid`, `Papers.arxiv_2201_10731.simSegDist_uniformGrid`,
  `Papers.arxiv_2201_10731.sum_simSegDist_uniformGrid_eq_totalDist`,
  `Papers.arxiv_2201_10731.sum_simKineticEnergyChange`,
  `Papers.arxiv_2201_10731.sum_simKineticEnergyChange_eq_zero`,
  `Papers.arxiv_2201_10731.sum_simMechEnergy`,
  `Papers.arxiv_2201_10731.simElecEnergyStep_eq_max`,
  `Papers.arxiv_2201_10731.simElecEnergyStep_mul_segLen_eq_minSegmentElecEnergy`.
- **Recalculation vs. optimization discrepancy analysis**:
  `Papers.arxiv_2201_10731.simEnergyDiscrepancy`, `Papers.arxiv_2201_10731.simTimeDiscrepancy`,
  `Papers.arxiv_2201_10731.simTimeDiscrepancy_eq_sum_segTime_sub`,
  `Papers.arxiv_2201_10731.simTotalTime_const_eq_journeyTime`,
  `Papers.arxiv_2201_10731.simTotalEnergy_const_eq_netElectricalEnergy`,
  `Papers.arxiv_2201_10731.simDiscrepancy_eq_zero_of_isOrigOptimal_const`,
  `Papers.arxiv_2201_10731.simSegTime_sub_modelSegTime`,
  `Papers.arxiv_2201_10731.simSegTime_gt_div_iff`,
  `Papers.arxiv_2201_10731.simSegTime_lt_div_iff`,
  `Papers.arxiv_2201_10731.simSegTime_eq_div_iff`,
  `Papers.arxiv_2201_10731.simTotalTime_le_journeyTime_add_boundary`,
  `Papers.arxiv_2201_10731.simTotalTime_lt_journeyTime_of_boundary_eq`,
  `Papers.arxiv_2201_10731.simMechEnergy_sub_modelWork`.
- **Qingdao Metro Line 11 ($N = 238$) recalculation instantiation**:
  `Papers.arxiv_2201_10731.qingdaoUniformGrid`,
  `Papers.arxiv_2201_10731.qingdaoSim_sum_segDist_eq_totalDist`,
  `Papers.arxiv_2201_10731.qingdaoSim_energyDiscrepancy_cruise_eq_zero`,
  `Papers.arxiv_2201_10731.qingdaoSim_timeDiscrepancy_cruise_eq_zero`,
  `Papers.arxiv_2201_10731.qingdaoSim_loop_cruise`,
  `Papers.arxiv_2201_10731.qingdaoSim_timeDiscrepancy_perturbed_lt_zero`,
  `Papers.arxiv_2201_10731.qingdaoSim_timeDiscrepancy_perturbed_ne_zero`,
  `Papers.arxiv_2201_10731.qingdaoSim_energyDiscrepancy_perturbed_ne_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.10731v1`):
-  and  (Appendix C, Procedure 1, lines 361–390):
  line 375: `simAvgSpeed`, `simAvgSpeed_pos`; line 376: `simSegDist`, `sum_simSegDist`,
  `uniformGrid`, `simSegDist_uniformGrid`, `sum_simSegDist_uniformGrid_eq_totalDist`; line 377:
  `simSegTime`, `simSegTime_pos`, `simTotalTime`; line 378: `simDragEnergy`; line 379:
  `simKineticEnergyChange`, `sum_simKineticEnergyChange`, `sum_simKineticEnergyChange_eq_zero`;
  line 380: `simPotentialEnergyChange`; line 381: `simMechEnergy`, `sum_simMechEnergy`; lines
  382–386: `simElecEnergyStep`, `simElecEnergyStep_eq_max`,
  `simElecEnergyStep_mul_segLen_eq_minSegmentElecEnergy`, `simSegElecEnergy`, `simTotalEnergy`;
  lines 373–388: `verificationProcedureLoop`, `verificationProcedureLoop_eq_totals`.
- Section 3.1 and  (Table 3 and notes `a`, `b`, lines 259–285):
  note `a`: `simEnergyDiscrepancy`, `simTotalEnergy_const_eq_netElectricalEnergy`,
  `simMechEnergy_sub_modelWork`, `simDiscrepancy_eq_zero_of_isOrigOptimal_const`; note `b`:
  `simTimeDiscrepancy`, `simTimeDiscrepancy_eq_sum_segTime_sub`,
  `simTotalTime_const_eq_journeyTime`, `simSegTime_sub_modelSegTime`, `simSegTime_gt_div_iff`,
  `simSegTime_lt_div_iff`, `simSegTime_eq_div_iff`, `simTotalTime_le_journeyTime_add_boundary`,
  `simTotalTime_lt_journeyTime_of_boundary_eq`; Qingdao Metro Line 11 ($N = 238$) recalculation:
  `qingdaoUniformGrid`, `qingdaoSim_sum_segDist_eq_totalDist`,
  `qingdaoSim_energyDiscrepancy_cruise_eq_zero`, `qingdaoSim_timeDiscrepancy_cruise_eq_zero`,
  `qingdaoSim_loop_cruise`, `qingdaoSim_timeDiscrepancy_perturbed_lt_zero`,
  `qingdaoSim_timeDiscrepancy_perturbed_ne_zero`,
  `qingdaoSim_energyDiscrepancy_perturbed_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10731

/-! ### Verification Simulation Quantities and Imperative Loop -/

section SimulationProcedure

/-- Segment average speed $(v_{i+1} + v_i) / 2$ across segment $i$ connecting `v i.castSucc` to
`v i.succ`. -/
noncomputable def simAvgSpeed {N : ℕ} (v : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  (v i.succ + v i.castSucc) / 2

/-- Definitional expansion of `simAvgSpeed`. -/
lemma simAvgSpeed_def {N : ℕ} (v : Fin (N + 1) → ℝ) (i : Fin N) :
    simAvgSpeed v i = (v i.succ + v i.castSucc) / 2 := rfl

@[simp, grind =] lemma simAvgSpeed_apply {N : ℕ} (v : Fin (N + 1) → ℝ) (i : Fin N) :
    simAvgSpeed v i = (v i.succ + v i.castSucc) / 2 := rfl

/-- On any strictly positive candidate speed profile, every segment average speed is positive. -/
theorem simAvgSpeed_pos {N : ℕ} {v : Fin (N + 1) → ℝ} (hv : IsPositiveSpeed v) (i : Fin N) :
    0 < simAvgSpeed v i := by
  rw [simAvgSpeed_def]
  linarith [isPositiveSpeed_iff.mp hv i.succ, isPositiveSpeed_iff.mp hv i.castSucc]

private lemma simAvgSpeed_const {N : ℕ} (s : ℝ) (i : Fin N) :
    simAvgSpeed (fun _ : Fin (N + 1) ↦ s) i = s := by rw [simAvgSpeed_def]; ring

/-- Segment distance increment $d_{i+1} - d_i$ between consecutive candidate positions. -/
def simSegDist {N : ℕ} (d : Fin (N + 1) → ℝ) (i : Fin N) : ℝ := d i.succ - d i.castSucc

/-- Definitional expansion of `simSegDist`. -/
lemma simSegDist_def {N : ℕ} (d : Fin (N + 1) → ℝ) (i : Fin N) :
    simSegDist d i = d i.succ - d i.castSucc := rfl

@[simp, grind =] lemma simSegDist_apply {N : ℕ} (d : Fin (N + 1) → ℝ) (i : Fin N) :
    simSegDist d i = d i.succ - d i.castSucc := rfl

/-- Recalculated segment running time $(d_{i+1} - d_i) / v_{\mathrm{ave}}$ across segment $i$. -/
noncomputable def simSegTime {N : ℕ} (d v : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  simSegDist d i / simAvgSpeed v i

/-- Definitional expansion of `simSegTime`. -/
lemma simSegTime_def {N : ℕ} (d v : Fin (N + 1) → ℝ) (i : Fin N) :
    simSegTime d v i = simSegDist d i / simAvgSpeed v i := rfl

@[simp, grind =] lemma simSegTime_apply {N : ℕ} (d v : Fin (N + 1) → ℝ) (i : Fin N) :
    simSegTime d v i = simSegDist d i / simAvgSpeed v i := rfl

/-- Recalculated segment running time is positive for positive segment length and speeds. -/
theorem simSegTime_pos {N : ℕ} {d v : Fin (N + 1) → ℝ} {i : Fin N}
    (hd : 0 < simSegDist d i) (hv : IsPositiveSpeed v) : 0 < simSegTime d v i :=
  simSegTime_def d v i ▸ div_pos hd (simAvgSpeed_pos hv i)

/-- Segment drag energy $e_1 = (A + B v_{\mathrm{ave}} + C v_{\mathrm{ave}}^2)(d_{i+1} - d_i)$
evaluated at the segment average speed. -/
noncomputable def simDragEnergy {N : ℕ} (A B C : ℝ) (d v : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  davisDrag A B C (simAvgSpeed v i) * simSegDist d i

/-- Definitional expansion of `simDragEnergy`. -/
lemma simDragEnergy_def {N : ℕ} (A B C : ℝ) (d v : Fin (N + 1) → ℝ) (i : Fin N) :
    simDragEnergy A B C d v i = davisDrag A B C (simAvgSpeed v i) * simSegDist d i := rfl

@[simp, grind =] lemma simDragEnergy_apply {N : ℕ} (A B C : ℝ) (d v : Fin (N + 1) → ℝ) (i : Fin N) :
    simDragEnergy A B C d v i = davisDrag A B C (simAvgSpeed v i) * simSegDist d i := rfl

/-- Segment kinetic energy change $e_2 = \frac{1}{2} M (v_{i+1}^2 - v_i^2)$ across segment $i$. -/
noncomputable def simKineticEnergyChange {N : ℕ} (M : ℝ) (v : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  (1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2)

/-- Definitional expansion of `simKineticEnergyChange`. -/
lemma simKineticEnergyChange_def {N : ℕ} (M : ℝ) (v : Fin (N + 1) → ℝ) (i : Fin N) :
    simKineticEnergyChange M v i = (1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) := rfl

@[simp, grind =] lemma simKineticEnergyChange_apply {N : ℕ} (M : ℝ) (v : Fin (N + 1) → ℝ)
    (i : Fin N) :
    simKineticEnergyChange M v i = (1 / 2 : ℝ) * M * ((v i.succ) ^ 2 - (v i.castSucc) ^ 2) := rfl

/-- Segment gravitational potential energy change $e_3 = M g \Delta H_i$ across segment $i$. -/
def simPotentialEnergyChange {N : ℕ} (M g : ℝ) (ΔH : Fin N → ℝ) (i : Fin N) : ℝ := M * g * ΔH i

/-- Definitional expansion of `simPotentialEnergyChange`. -/
lemma simPotentialEnergyChange_def {N : ℕ} (M g : ℝ) (ΔH : Fin N → ℝ) (i : Fin N) :
    simPotentialEnergyChange M g ΔH i = M * g * ΔH i := rfl

@[simp, grind =] lemma simPotentialEnergyChange_apply {N : ℕ} (M g : ℝ) (ΔH : Fin N → ℝ)
    (i : Fin N) : simPotentialEnergyChange M g ΔH i = M * g * ΔH i := rfl

/-- Total mechanical energy $e_4 = e_1 + e_2 + e_3$ required by the train across segment $i$. -/
noncomputable def simMechEnergy {N : ℕ} (A B C M g : ℝ) (ΔH : Fin N → ℝ)
    (d v : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  simDragEnergy A B C d v i + simKineticEnergyChange M v i + simPotentialEnergyChange M g ΔH i

/-- Definitional expansion of `simMechEnergy`. -/
lemma simMechEnergy_def {N : ℕ} (A B C M g : ℝ) (ΔH : Fin N → ℝ)
    (d v : Fin (N + 1) → ℝ) (i : Fin N) :
    simMechEnergy A B C M g ΔH d v i =
      simDragEnergy A B C d v i + simKineticEnergyChange M v i +
        simPotentialEnergyChange M g ΔH i := rfl

@[simp, grind =] lemma simMechEnergy_apply {N : ℕ} (A B C M g : ℝ) (ΔH : Fin N → ℝ)
    (d v : Fin (N + 1) → ℝ) (i : Fin N) :
    simMechEnergy A B C M g ΔH d v i =
      simDragEnergy A B C d v i + simKineticEnergyChange M v i +
        simPotentialEnergyChange M g ΔH i := rfl

/-- Piecewise-linear traction and regenerative braking electrical conversion step mapping segment
mechanical energy $e_4$ to $e_4 / \eta_t$ when $0 \le e_4$ and $e_4 \eta_b$ when $e_4 < 0$. -/
noncomputable def simElecEnergyStep (ηt ηb e4 : ℝ) : ℝ := if 0 ≤ e4 then e4 / ηt else e4 * ηb

/-- Definitional expansion of `simElecEnergyStep`. -/
lemma simElecEnergyStep_def (ηt ηb e4 : ℝ) :
    simElecEnergyStep ηt ηb e4 = if 0 ≤ e4 then e4 / ηt else e4 * ηb := rfl

@[simp, grind =] lemma simElecEnergyStep_apply (ηt ηb e4 : ℝ) :
    simElecEnergyStep ηt ηb e4 = if 0 ≤ e4 then e4 / ηt else e4 * ηb := rfl

/-- Segment electrical energy consumed or regenerated on segment $i$ for train control program `P`
and position-speed profile `(d, v)`. -/
noncomputable def simSegElecEnergy {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  simElecEnergyStep P.etaTrac P.etaBrake
    (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i)

/-- Definitional expansion of `simSegElecEnergy`. -/
lemma simSegElecEnergy_def {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) (i : Fin N) :
    simSegElecEnergy P d v i =
      simElecEnergyStep P.etaTrac P.etaBrake
        (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i) := rfl

@[simp, grind =] lemma simSegElecEnergy_apply {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) (i : Fin N) :
    simSegElecEnergy P d v i =
      simElecEnergyStep P.etaTrac P.etaBrake
        (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i) := rfl

/-- Total recalculated net electrical energy across all `N` segments. -/
noncomputable def simTotalEnergy {N : ℕ} (P : TrainControlProgram N) (d v : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin N,
    simElecEnergyStep P.etaTrac P.etaBrake
      (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i)

/-- Definitional expansion of `simTotalEnergy`. -/
lemma simTotalEnergy_def {N : ℕ} (P : TrainControlProgram N) (d v : Fin (N + 1) → ℝ) :
    simTotalEnergy P d v =
      ∑ i : Fin N,
        simElecEnergyStep P.etaTrac P.etaBrake
          (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i) := rfl

@[simp, grind =] lemma simTotalEnergy_apply {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) :
    simTotalEnergy P d v =
      ∑ i : Fin N,
        simElecEnergyStep P.etaTrac P.etaBrake
          (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i) := rfl

/-- Total recalculated train running time across all `N` segments. -/
noncomputable def simTotalTime {N : ℕ} (d v : Fin (N + 1) → ℝ) : ℝ := ∑ i : Fin N, simSegTime d v i

/-- Definitional expansion of `simTotalTime`. -/
lemma simTotalTime_def {N : ℕ} (d v : Fin (N + 1) → ℝ) :
    simTotalTime d v = ∑ i : Fin N, simSegTime d v i := rfl

@[simp, grind =] lemma simTotalTime_apply {N : ℕ} (d v : Fin (N + 1) → ℝ) :
    simTotalTime d v = ∑ i : Fin N, simSegTime d v i := rfl

/-- Imperative state-accumulator loop initializing `(e, t) := (0, 0)` and folding segment
electrical energy and segment running time sequentially over `i : Fin N`. -/
noncomputable def verificationProcedureLoop {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) : ℝ × ℝ :=
  Fin.foldl N (fun (et : ℝ × ℝ) i ↦
    (et.1 + simElecEnergyStep P.etaTrac P.etaBrake
        (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i),
      et.2 + simSegTime d v i)) (0, 0)

/-- Definitional expansion of `verificationProcedureLoop`. -/
lemma verificationProcedureLoop_def {N : ℕ} (P : TrainControlProgram N) (d v : Fin (N + 1) → ℝ) :
    verificationProcedureLoop P d v =
      Fin.foldl N (fun (et : ℝ × ℝ) i ↦
        (et.1 + simElecEnergyStep P.etaTrac P.etaBrake
            (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i),
          et.2 + simSegTime d v i)) (0, 0) := rfl

@[simp, grind =] lemma verificationProcedureLoop_apply {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) :
    verificationProcedureLoop P d v =
      Fin.foldl N (fun (et : ℝ × ℝ) i ↦
        (et.1 + simElecEnergyStep P.etaTrac P.etaBrake
            (simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff d v i),
          et.2 + simSegTime d v i)) (0, 0) := rfl

private lemma fin_foldl_add_pair :
    ∀ (n : ℕ) (g₁ g₂ : Fin n → ℝ),
      Fin.foldl n (fun (et : ℝ × ℝ) i ↦ (et.1 + g₁ i, et.2 + g₂ i)) (0, 0) =
        (∑ i : Fin n, g₁ i, ∑ i : Fin n, g₂ i)
  | 0, _, _ => by simp
  | n + 1, g₁, g₂ => by
    rw [Fin.foldl_succ_last,
      fin_foldl_add_pair n (fun i ↦ g₁ i.castSucc) (fun i ↦ g₂ i.castSucc)]
    simp [Fin.sum_univ_castSucc]

/-- Exact equivalence between the imperative `Fin.foldl` verification procedure loop and the
closed-form cumulative pair `(simTotalEnergy P d v, simTotalTime d v)`. -/
theorem verificationProcedureLoop_eq_totals {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) :
    verificationProcedureLoop P d v = (simTotalEnergy P d v, simTotalTime d v) := by
  rw [verificationProcedureLoop_def, simTotalEnergy_def, simTotalTime_def]
  exact fin_foldl_add_pair N _ _

end SimulationProcedure

/-! ### Conservation Laws and Epigraph Equivalence -/

section ConservationAndEpigraph

private lemma sum_fin_succ_sub_castSucc :
    ∀ {N : ℕ} (φ : Fin (N + 1) → ℝ),
      (∑ i : Fin N, (φ i.succ - φ i.castSucc)) = φ (Fin.last N) - φ 0
  | 0, _ => by simp
  | N + 1, φ => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun j : Fin (N + 1) ↦ φ j.castSucc)
    have hcongr :
        (∑ i : Fin N, (φ i.castSucc.succ - φ i.castSucc.castSucc)) =
          ∑ i : Fin N, (φ i.succ.castSucc - φ i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih, Fin.succ_last, Fin.castSucc_zero]; ring

/-- Position telescoping across all `N` segments: cumulative segment distance equals terminal
position `d (Fin.last N)` minus initial position `d 0`. -/
theorem sum_simSegDist {N : ℕ} (d : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, simSegDist d i) = d (Fin.last N) - d 0 :=
  sum_fin_succ_sub_castSucc d

/-- Uniform spatial grid $d_k = d_0 + k \Delta d$ partitioning the route into `N` equal segments
of length `Δd` starting at `d₀`. -/
def uniformGrid {N : ℕ} (d₀ Δd : ℝ) (k : Fin (N + 1)) : ℝ := d₀ + (k.val : ℝ) * Δd

/-- Definitional expansion of `uniformGrid`. -/
lemma uniformGrid_def {N : ℕ} (d₀ Δd : ℝ) (k : Fin (N + 1)) :
    uniformGrid d₀ Δd k = d₀ + (k.val : ℝ) * Δd := rfl

@[simp, grind =] lemma uniformGrid_apply {N : ℕ} (d₀ Δd : ℝ) (k : Fin (N + 1)) :
    uniformGrid d₀ Δd k = d₀ + (k.val : ℝ) * Δd := rfl

/-- Every segment of `uniformGrid d₀ Δd` has exact length `Δd`. -/
theorem simSegDist_uniformGrid {N : ℕ} (d₀ Δd : ℝ) (i : Fin N) :
    simSegDist (uniformGrid d₀ Δd) i = Δd := by
  simp only [simSegDist_apply, uniformGrid_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  ring

/-- On an equal-segment partition `IsEqualSegmentPartition N D Δd`, cumulative segment distance of
`uniformGrid d₀ Δd` equals the total route distance `D`. -/
theorem sum_simSegDist_uniformGrid_eq_totalDist {N : ℕ} {D Δd : ℝ} (d₀ : ℝ)
    (hpart : IsEqualSegmentPartition N D Δd) :
    (∑ i : Fin N, simSegDist (uniformGrid d₀ Δd) i) = D := by
  have hcongr : (∑ i : Fin N, simSegDist (uniformGrid d₀ Δd) i) = ∑ _i : Fin N, Δd :=
    Finset.sum_congr rfl fun i _ ↦ simSegDist_uniformGrid d₀ Δd i
  rw [hcongr, ← isEqualSegmentPartition_def]; exact hpart

/-- Kinetic energy telescoping across all `N` segments: cumulative segment kinetic energy change
equals $\frac{1}{2} M (v_N^2 - v_0^2)$. -/
theorem sum_simKineticEnergyChange {N : ℕ} (M : ℝ) (v : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, simKineticEnergyChange M v i) =
      (1 / 2 : ℝ) * M * ((v (Fin.last N)) ^ 2 - (v 0) ^ 2) := by
  simp only [simKineticEnergyChange_apply, ← Finset.mul_sum]
  rw [sum_fin_succ_sub_castSucc (fun k ↦ (v k) ^ 2)]

/-- When departure speed `v 0` and arrival speed `v (Fin.last N)` coincide, net kinetic energy
change across the journey vanishes identically. -/
theorem sum_simKineticEnergyChange_eq_zero {N : ℕ} (M : ℝ) {v : Fin (N + 1) → ℝ}
    (hv : v (Fin.last N) = v 0) : (∑ i : Fin N, simKineticEnergyChange M v i) = 0 := by
  rw [sum_simKineticEnergyChange, hv, sub_self, mul_zero]

/-- Global lossless mechanical energy identity for the verification simulator: cumulative segment
mechanical energy decomposes into cumulative drag energy plus terminal-minus-initial kinetic energy
and net gravitational potential energy change. -/
theorem sum_simMechEnergy {N : ℕ} (A B C M g : ℝ) (ΔH : Fin N → ℝ) (d v : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, simMechEnergy A B C M g ΔH d v i) =
      (∑ i : Fin N, simDragEnergy A B C d v i) +
        (1 / 2 : ℝ) * M * ((v (Fin.last N)) ^ 2 - (v 0) ^ 2) +
        M * g * ∑ i : Fin N, ΔH i := by
  simp only [simMechEnergy_apply, Finset.sum_add_distrib, sum_simKineticEnergyChange,
    simPotentialEnergyChange_apply, ← Finset.mul_sum]

/-- Under physical traction and regenerative braking efficiencies (`0 < ηt` and `ηb * ηt ≤ 1`),
the imperative sign-branching step `simElecEnergyStep ηt ηb e4` coincides identically with the
pointwise convex maximum `max (e4 / ηt) (e4 * ηb)`. -/
theorem simElecEnergyStep_eq_max {ηt ηb e4 : ℝ} (hηt : 0 < ηt) (hη : ηb * ηt ≤ 1) :
    simElecEnergyStep ηt ηb e4 = max (e4 / ηt) (e4 * ηb) := by
  rw [simElecEnergyStep_def]
  split_ifs with he4
  · symm; rw [max_eq_left_iff, le_div_iff₀ hηt]; nlinarith
  · symm; rw [max_eq_right_iff, div_le_iff₀ hηt]; nlinarith

/-- Exact agreement between the verification simulator's electrical conversion step on mechanical
work `Fi * Δd` and the optimization model's piecewise-linear electrical epigraph envelope
`minSegmentElecEnergy Δd ηt ηb Fi` whenever `0 < ηt` and `ηb * ηt ≤ 1`. -/
theorem simElecEnergyStep_mul_segLen_eq_minSegmentElecEnergy {Δd ηt ηb Fi : ℝ}
    (hηt : 0 < ηt) (hη : ηb * ηt ≤ 1) :
    simElecEnergyStep ηt ηb (Fi * Δd) = minSegmentElecEnergy Δd ηt ηb Fi := by
  rw [simElecEnergyStep_eq_max hηt hη, minSegmentElecEnergy_apply]

end ConservationAndEpigraph

/-! ### Analytical Discrepancy Between Recalculation and Optimization Model -/

section DiscrepancyAnalysis

/-- Difference `simTotalEnergy P d z.1 - netElectricalEnergy z.2.2.2` between independently
recalculated electrical energy consumption and the optimization model's objective value. -/
noncomputable def simEnergyDiscrepancy {N : ℕ} (P : TrainControlProgram N)
    (d : Fin (N + 1) → ℝ) (z : OrigDecision N) : ℝ :=
  simTotalEnergy P d z.1 - netElectricalEnergy z.2.2.2

/-- Definitional expansion of `simEnergyDiscrepancy`. -/
lemma simEnergyDiscrepancy_def {N : ℕ} (P : TrainControlProgram N)
    (d : Fin (N + 1) → ℝ) (z : OrigDecision N) :
    simEnergyDiscrepancy P d z = simTotalEnergy P d z.1 - netElectricalEnergy z.2.2.2 := rfl

@[simp, grind =] lemma simEnergyDiscrepancy_apply {N : ℕ} (P : TrainControlProgram N)
    (d : Fin (N + 1) → ℝ) (z : OrigDecision N) :
    simEnergyDiscrepancy P d z = simTotalEnergy P d z.1 - netElectricalEnergy z.2.2.2 := rfl

/-- Difference `simTotalTime d v - P.targetTime` between independently recalculated train running
time and the preset target running time. -/
noncomputable def simTimeDiscrepancy {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) : ℝ := simTotalTime d v - P.targetTime

/-- Definitional expansion of `simTimeDiscrepancy`. -/
lemma simTimeDiscrepancy_def {N : ℕ} (P : TrainControlProgram N) (d v : Fin (N + 1) → ℝ) :
    simTimeDiscrepancy P d v = simTotalTime d v - P.targetTime := rfl

@[simp, grind =] lemma simTimeDiscrepancy_apply {N : ℕ} (P : TrainControlProgram N)
    (d v : Fin (N + 1) → ℝ) : simTimeDiscrepancy P d v = simTotalTime d v - P.targetTime := rfl

/-- For any punctual trajectory `IsPunctual P.segLen P.targetTime v`, the cumulative running-time
discrepancy on `uniformGrid d₀ P.segLen` decomposes into the sum of segmentwise differences
`simSegTime (uniformGrid d₀ P.segLen) v i - P.segLen / v i.succ`. -/
theorem simTimeDiscrepancy_eq_sum_segTime_sub {N : ℕ} {P : TrainControlProgram N}
    {v : Fin (N + 1) → ℝ} (d₀ : ℝ) (hpunc : IsPunctual P.segLen P.targetTime v) :
    simTimeDiscrepancy P (uniformGrid d₀ P.segLen) v =
      ∑ i : Fin N, (simSegTime (uniformGrid d₀ P.segLen) v i - P.segLen / v i.succ) := by
  have hT : journeyTime P.segLen v = P.targetTime :=
    (isPunctual_iff P.segLen P.targetTime v).mp hpunc
  rw [simTimeDiscrepancy_def, ← hT, simTotalTime_def, journeyTime_def, ← Finset.sum_sub_distrib]

/-- Exact zero running-time discrepancy on constant-speed cruising trajectories: for any constant
speed profile `fun _ ↦ s` on `uniformGrid d₀ P.segLen`, `simTotalTime` equals `journeyTime`. -/
theorem simTotalTime_const_eq_journeyTime {N : ℕ} (P : TrainControlProgram N) (d₀ s : ℝ) :
    simTotalTime (uniformGrid d₀ P.segLen) (fun _ : Fin (N + 1) ↦ s) =
      journeyTime P.segLen (fun _ : Fin (N + 1) ↦ s) := by
  rw [simTotalTime_def, journeyTime_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [simSegTime_def, simSegDist_uniformGrid, simAvgSpeed_const]

/-- Exact zero electrical-energy discrepancy on constant-speed cruising trajectories: when
`0 < P.etaTrac`, `P.etaBrake * P.etaTrac ≤ 1`, and `(fun _ ↦ s, f, F, E)` satisfies Davis drag,
mechanical energy balance, and tight segment electrical conversion, `simTotalEnergy` equals
`netElectricalEnergy E`. -/
theorem simTotalEnergy_const_eq_netElectricalEnergy {N : ℕ} {P : TrainControlProgram N}
    {f F E : Fin N → ℝ} (d₀ s : ℝ) (hηt : 0 < P.etaTrac) (hη : P.etaBrake * P.etaTrac ≤ 1)
    (hdavis : IsDavisDrag P.davisA P.davisB P.davisC (fun _ : Fin (N + 1) ↦ s) f)
    (hmech : IsMechanicalEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff
      (fun _ : Fin (N + 1) ↦ s) f F)
    (hE : ∀ i : Fin N, E i = minSegmentElecEnergy P.segLen P.etaTrac P.etaBrake (F i)) :
    simTotalEnergy P (uniformGrid d₀ P.segLen) (fun _ : Fin (N + 1) ↦ s) =
      netElectricalEnergy E := by
  rw [simTotalEnergy_def, netElectricalEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : f i = davisDrag P.davisA P.davisB P.davisC s :=
    (isDavisDrag_iff P.davisA P.davisB P.davisC (fun _ : Fin (N + 1) ↦ s) f).mp hdavis i
  have hwork := work_eq_of_isMechanicalEnergyBalanced hmech i
  have hmech_eq : simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff
      (uniformGrid d₀ P.segLen) (fun _ : Fin (N + 1) ↦ s) i = F i * P.segLen := by
    rw [simMechEnergy_def, simDragEnergy_def, simSegDist_uniformGrid, simAvgSpeed_const,
      simKineticEnergyChange_def, simPotentialEnergyChange_def, ← hfi]; linarith
  rw [hmech_eq, simElecEnergyStep_mul_segLen_eq_minSegmentElecEnergy hηt hη, hE i]

/-- Any constant-speed global optimum `z` of the original EETC problem with `0 < P.etaTrac` and
`P.etaBrake * P.etaTrac ≤ 1` incurs exact zero energy discrepancy and exact zero running-time
discrepancy on `uniformGrid d₀ P.segLen`. -/
theorem simDiscrepancy_eq_zero_of_isOrigOptimal_const {N : ℕ} {P : TrainControlProgram N}
    {z : OrigDecision N} (d₀ s : ℝ) (hηt : 0 < P.etaTrac) (hη : P.etaBrake * P.etaTrac ≤ 1)
    (hopt : P.IsOrigOptimal z) (hv : z.1 = fun _ : Fin (N + 1) ↦ s) :
    simEnergyDiscrepancy P (uniformGrid d₀ P.segLen) z = 0 ∧
      simTimeDiscrepancy P (uniformGrid d₀ P.segLen) z.1 = 0 := by
  have hz : P.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2 :=
    (P.mem_origFeasibleSet_iff z).mp ((P.isOrigOptimal_iff z).mp hopt).1
  have hE := elecEnergy_eq_minSegmentElecEnergy_of_isOrigOptimal hopt
  have hdavis := hv ▸ hz.davisDrag
  have hmech := hv ▸ hz.mechanicalEnergyBalanced
  have hpunc : journeyTime P.segLen (fun _ : Fin (N + 1) ↦ s) = P.targetTime :=
    (isPunctual_iff P.segLen P.targetTime (fun _ : Fin (N + 1) ↦ s)).mp (hv ▸ hz.punctual)
  exact ⟨by rw [simEnergyDiscrepancy_def, hv,
      simTotalEnergy_const_eq_netElectricalEnergy d₀ s hηt hη hdavis hmech hE, sub_self],
    by rw [simTimeDiscrepancy_def, hv, simTotalTime_const_eq_journeyTime P d₀ s, hpunc, sub_self]⟩

/-- Exact segmentwise running-time discretization formula on `uniformGrid d₀ Δd`: for any positive
speed profile `v`, the difference between midpoint-speed segment time and right-endpoint model
segment time equals $\Delta d (v_{i+1} - v_i) / ((v_{i+1} + v_i) v_{i+1})$. -/
theorem simSegTime_sub_modelSegTime {N : ℕ} (d₀ Δd : ℝ) {v : Fin (N + 1) → ℝ}
    (hv : IsPositiveSpeed v) (i : Fin N) :
    simSegTime (uniformGrid d₀ Δd) v i - Δd / v i.succ =
      Δd * (v i.succ - v i.castSucc) / ((v i.succ + v i.castSucc) * v i.succ) := by
  have hsucc : 0 < v i.succ := isPositiveSpeed_iff.mp hv i.succ
  have hcast : 0 < v i.castSucc := isPositiveSpeed_iff.mp hv i.castSucc
  have hsum_ne : v i.succ + v i.castSucc ≠ 0 := (add_pos hsucc hcast).ne'
  have hsucc_ne : v i.succ ≠ 0 := hsucc.ne'
  rw [simSegTime_def, simSegDist_uniformGrid, simAvgSpeed_def]; field_simp; ring

private lemma simSegTime_den_pos {N : ℕ} {v : Fin (N + 1) → ℝ} (hv : IsPositiveSpeed v)
    (i : Fin N) : 0 < (v i.succ + v i.castSucc) * v i.succ :=
  mul_pos (add_pos (isPositiveSpeed_iff.mp hv i.succ) (isPositiveSpeed_iff.mp hv i.castSucc))
    (isPositiveSpeed_iff.mp hv i.succ)

/-- When `0 < Δd` and `IsPositiveSpeed v`, recalculated segment time strictly exceeds the
optimization model's segment time `Δd / v i.succ` if and only if the train accelerates across
segment `i` (`v i.castSucc < v i.succ`). -/
theorem simSegTime_gt_div_iff {N : ℕ} {d₀ Δd : ℝ} {v : Fin (N + 1) → ℝ}
    (hΔd : 0 < Δd) (hv : IsPositiveSpeed v) (i : Fin N) :
    Δd / v i.succ < simSegTime (uniformGrid d₀ Δd) v i ↔ v i.castSucc < v i.succ := by
  rw [← sub_pos, simSegTime_sub_modelSegTime d₀ Δd hv i,
    div_pos_iff_of_pos_right (simSegTime_den_pos hv i), mul_pos_iff_of_pos_left hΔd, sub_pos]

/-- When `0 < Δd` and `IsPositiveSpeed v`, recalculated segment time is strictly less than
`Δd / v i.succ` if and only if the train decelerates across segment `i`
(`v i.succ < v i.castSucc`). -/
theorem simSegTime_lt_div_iff {N : ℕ} {d₀ Δd : ℝ} {v : Fin (N + 1) → ℝ}
    (hΔd : 0 < Δd) (hv : IsPositiveSpeed v) (i : Fin N) :
    simSegTime (uniformGrid d₀ Δd) v i < Δd / v i.succ ↔ v i.succ < v i.castSucc := by
  have hden := simSegTime_den_pos hv i
  rw [← sub_neg, simSegTime_sub_modelSegTime d₀ Δd hv i, div_neg_iff]
  refine ⟨fun h ↦ ?_, fun hlt ↦ Or.inr ⟨mul_neg_of_pos_of_neg hΔd (sub_neg.mpr hlt), hden⟩⟩
  rcases h with ⟨_, hden_lt⟩ | ⟨hnum_lt, _⟩
  · linarith
  · have hsub : v i.succ - v i.castSucc < 0 := by nlinarith
    linarith

/-- When `0 < Δd` and `IsPositiveSpeed v`, recalculated segment time agrees with `Δd / v i.succ`
if and only if speed is constant across segment `i` (`v i.succ = v i.castSucc`). -/
theorem simSegTime_eq_div_iff {N : ℕ} {d₀ Δd : ℝ} {v : Fin (N + 1) → ℝ}
    (hΔd : 0 < Δd) (hv : IsPositiveSpeed v) (i : Fin N) :
    simSegTime (uniformGrid d₀ Δd) v i = Δd / v i.succ ↔ v i.succ = v i.castSucc := by
  rw [← sub_eq_zero, simSegTime_sub_modelSegTime d₀ Δd hv i, div_eq_zero_iff, mul_eq_zero,
    sub_eq_zero]
  simp [hΔd.ne', (simSegTime_den_pos hv i).ne']

private lemma harmonic_trapezoid_diff {Δd x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Δd / x + Δd / y) / 2 - Δd / ((x + y) / 2) =
      Δd * (x - y) ^ 2 / (2 * x * y * (x + y)) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hxy0 : x + y ≠ 0 := (add_pos hx hy).ne'
  field_simp; ring

private lemma simSegTime_le_avg_inv {N : ℕ} {d₀ Δd : ℝ} {v : Fin (N + 1) → ℝ}
    (hΔd : 0 ≤ Δd) (hv : IsPositiveSpeed v) (i : Fin N) :
    simSegTime (uniformGrid d₀ Δd) v i ≤ (Δd / v i.succ + Δd / v i.castSucc) / 2 := by
  have hsucc : 0 < v i.succ := isPositiveSpeed_iff.mp hv i.succ
  have hcast : 0 < v i.castSucc := isPositiveSpeed_iff.mp hv i.castSucc
  have hdiff := harmonic_trapezoid_diff (Δd := Δd) hsucc hcast
  have hxy : 0 < v i.succ + v i.castSucc := add_pos hsucc hcast
  have hnn : 0 ≤ Δd * (v i.succ - v i.castSucc) ^ 2 /
      (2 * v i.succ * v i.castSucc * (v i.succ + v i.castSucc)) := by positivity
  rw [simSegTime_def, simSegDist_uniformGrid, simAvgSpeed_def]; linarith

private lemma simSegTime_lt_avg_inv_of_ne {N : ℕ} {d₀ Δd : ℝ} {v : Fin (N + 1) → ℝ}
    (hΔd : 0 < Δd) (hv : IsPositiveSpeed v) {i : Fin N} (hne : v i.succ ≠ v i.castSucc) :
    simSegTime (uniformGrid d₀ Δd) v i < (Δd / v i.succ + Δd / v i.castSucc) / 2 := by
  have hsucc : 0 < v i.succ := isPositiveSpeed_iff.mp hv i.succ
  have hcast : 0 < v i.castSucc := isPositiveSpeed_iff.mp hv i.castSucc
  have hdiff := harmonic_trapezoid_diff (Δd := Δd) hsucc hcast
  have hxy : 0 < v i.succ + v i.castSucc := add_pos hsucc hcast
  have hsq : 0 < (v i.succ - v i.castSucc) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hpos : 0 < Δd * (v i.succ - v i.castSucc) ^ 2 /
      (2 * v i.succ * v i.castSucc * (v i.succ + v i.castSucc)) := by positivity
  rw [simSegTime_def, simSegDist_uniformGrid, simAvgSpeed_def]; linarith

private lemma sum_avg_inv_eq_journeyTime_add_boundary {N : ℕ} (Δd : ℝ) (v : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (Δd / v i.succ + Δd / v i.castSucc) / 2) =
      journeyTime Δd v + (Δd / 2) * (1 / v 0 - 1 / v (Fin.last N)) := by
  have htele := sum_fin_succ_sub_castSucc (fun k : Fin (N + 1) ↦ Δd / v k)
  have hcast_sum : (∑ i : Fin N, Δd / v i.castSucc) =
      (∑ i : Fin N, Δd / v i.succ) - (Δd / v (Fin.last N) - Δd / v 0) := by
    rw [Finset.sum_sub_distrib] at htele; linarith
  have hsplit : (∑ i : Fin N, (Δd / v i.succ + Δd / v i.castSucc) / 2) =
      ((∑ i : Fin N, Δd / v i.succ) + ∑ i : Fin N, Δd / v i.castSucc) / 2 := by
    simp only [div_eq_mul_inv _ (2 : ℝ), ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [hsplit, hcast_sum, journeyTime_def]; ring

/-- Global trapezoidal-harmonic running-time bound: for `0 ≤ Δd` and `IsPositiveSpeed v`,
`simTotalTime` is bounded above by `journeyTime Δd v` plus the endpoint reciprocal-speed boundary
term `(Δd / 2) * (1 / v 0 - 1 / v (Fin.last N))`. -/
theorem simTotalTime_le_journeyTime_add_boundary {N : ℕ} {d₀ Δd : ℝ} {v : Fin (N + 1) → ℝ}
    (hΔd : 0 ≤ Δd) (hv : IsPositiveSpeed v) :
    simTotalTime (uniformGrid d₀ Δd) v ≤
      journeyTime Δd v + (Δd / 2) * (1 / v 0 - 1 / v (Fin.last N)) := by
  rw [simTotalTime_def, ← sum_avg_inv_eq_journeyTime_add_boundary]
  exact Finset.sum_le_sum fun i _ ↦ simSegTime_le_avg_inv hΔd hv i

/-- Whenever `0 < Δd`, `IsPositiveSpeed v`, boundary speeds match (`v (Fin.last N) = v 0`), and at
least one segment has non-constant speed (`v i.succ ≠ v i.castSucc`), recalculated running time is
strictly smaller than `journeyTime Δd v`. -/
theorem simTotalTime_lt_journeyTime_of_boundary_eq {N : ℕ} {d₀ Δd : ℝ} {v : Fin (N + 1) → ℝ}
    (hΔd : 0 < Δd) (hv : IsPositiveSpeed v) (hbdry : v (Fin.last N) = v 0)
    (hne : ∃ i : Fin N, v i.succ ≠ v i.castSucc) :
    simTotalTime (uniformGrid d₀ Δd) v < journeyTime Δd v := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hlt := Finset.sum_lt_sum (fun i _ ↦ simSegTime_le_avg_inv (d₀ := d₀) hΔd.le hv i)
    ⟨i₀, Finset.mem_univ i₀, simSegTime_lt_avg_inv_of_ne (d₀ := d₀) hΔd hv hi₀⟩
  rw [← simTotalTime_def, sum_avg_inv_eq_journeyTime_add_boundary, hbdry, sub_self, mul_zero,
    add_zero] at hlt
  exact hlt

/-- Exact segmentwise mechanical-energy discretization formula on `uniformGrid d₀ P.segLen`: when
`(v, f, F)` satisfies Davis drag and mechanical energy balance, kinetic and potential energy terms
cancel identically and `simMechEnergy - F i * P.segLen` isolates the midpoint-versus-right-endpoint
Davis drag quadrature difference. -/
theorem simMechEnergy_sub_modelWork {N : ℕ} (P : TrainControlProgram N) (d₀ : ℝ)
    {v : Fin (N + 1) → ℝ} {f F : Fin N → ℝ}
    (hdavis : IsDavisDrag P.davisA P.davisB P.davisC v f)
    (hmech : IsMechanicalEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff v f F)
    (i : Fin N) :
    simMechEnergy P.davisA P.davisB P.davisC P.mass P.gravity P.altitudeDiff
        (uniformGrid d₀ P.segLen) v i - F i * P.segLen =
      (P.davisB * (simAvgSpeed v i - v i.succ) +
        P.davisC * ((simAvgSpeed v i) ^ 2 - (v i.succ) ^ 2)) * P.segLen := by
  have hfi : f i = davisDrag P.davisA P.davisB P.davisC (v i.succ) :=
    (isDavisDrag_iff P.davisA P.davisB P.davisC v f).mp hdavis i
  have hwork := work_eq_of_isMechanicalEnergyBalanced hmech i
  rw [simMechEnergy_def, simDragEnergy_def, simSegDist_uniformGrid, simKineticEnergyChange_def,
    simPotentialEnergyChange_def, hwork, hfi, davisDrag_apply, davisDrag_apply]; ring

end DiscrepancyAnalysis

/-! ### Qingdao Metro Line 11 ($N = 238$) Verification Instantiation -/

section QingdaoVerification

/-- Uniform 238-segment spatial grid starting at `0 m` with segment length `2707 / 238 m` for the
Qingdao Metro Line 11 benchmark. -/
noncomputable def qingdaoUniformGrid : Fin 239 → ℝ := uniformGrid 0 qingdaoMetroBenchmark.segLen

/-- Definitional expansion of `qingdaoUniformGrid`. -/
lemma qingdaoUniformGrid_def :
    qingdaoUniformGrid = uniformGrid 0 qingdaoMetroBenchmark.segLen := rfl

@[simp, grind =] lemma qingdaoUniformGrid_apply (k : Fin 239) :
    qingdaoUniformGrid k = (k.val : ℝ) * qingdaoMetroBenchmark.segLen := by
  simp [qingdaoUniformGrid]

/-- Cumulative segment distance across `qingdaoUniformGrid` equals the full `2707 m` inter-station
route length of `qingdaoMetroBenchmark`. -/
theorem qingdaoSim_sum_segDist_eq_totalDist :
    (∑ i : Fin 238, simSegDist qingdaoUniformGrid i) = qingdaoMetroBenchmark.totalDist :=
  sum_simSegDist_uniformGrid_eq_totalDist 0 qingdaoMetroBenchmark_isEqualSegmentPartition

private lemma qingdaoEta_bounds : 0 < qingdaoMetroBenchmark.etaTrac ∧
    qingdaoMetroBenchmark.etaBrake * qingdaoMetroBenchmark.etaTrac ≤ 1 := by
  have h1 : qingdaoMetroBenchmark.etaTrac = 0.9 := rfl
  have h2 : qingdaoMetroBenchmark.etaBrake = 0.6 := rfl
  rw [h1, h2]; constructor <;> norm_num

/-- Exact zero electrical-energy recalculation discrepancy for the feasible constant-speed cruising
trajectory `qingdaoDecisionOf qingdaoCruiseSpeed` on `qingdaoMetroBenchmark`. -/
theorem qingdaoSim_energyDiscrepancy_cruise_eq_zero :
    simEnergyDiscrepancy qingdaoMetroBenchmark qingdaoUniformGrid
      (qingdaoDecisionOf qingdaoCruiseSpeed) = 0 := by
  obtain ⟨hηt, hη⟩ := qingdaoEta_bounds
  have hfeas := qingdaoCruiseDecision_isOrigFeasible
  have hcruise : qingdaoCruiseSpeed = fun _ : Fin 239 ↦ (2707 / 140 : ℝ) := rfl
  have hdec : (qingdaoDecisionOf qingdaoCruiseSpeed).1 = qingdaoCruiseSpeed ∧
      (qingdaoDecisionOf qingdaoCruiseSpeed).2.2.2 = qingdaoElecEnergyOf qingdaoCruiseSpeed :=
    ⟨rfl, rfl⟩
  rw [simEnergyDiscrepancy_def, qingdaoUniformGrid_def, hdec.1, hdec.2]
  have heq := simTotalEnergy_const_eq_netElectricalEnergy (P := qingdaoMetroBenchmark)
    (E := qingdaoElecEnergyOf qingdaoCruiseSpeed) 0 (2707 / 140 : ℝ) hηt hη
    (hcruise ▸ hfeas.davisDrag) (hcruise ▸ hfeas.mechanicalEnergyBalanced) (fun _ ↦ rfl)
  rw [← hcruise] at heq; linarith

/-- Exact zero running-time recalculation discrepancy for the feasible constant-speed cruising
trajectory `qingdaoCruiseSpeed` on `qingdaoMetroBenchmark`. -/
theorem qingdaoSim_timeDiscrepancy_cruise_eq_zero :
    simTimeDiscrepancy qingdaoMetroBenchmark qingdaoUniformGrid qingdaoCruiseSpeed = 0 := by
  have hcruise : qingdaoCruiseSpeed = fun _ : Fin 239 ↦ (2707 / 140 : ℝ) := rfl
  have hpunc : journeyTime qingdaoMetroBenchmark.segLen qingdaoCruiseSpeed =
      qingdaoMetroBenchmark.targetTime :=
    (isPunctual_iff qingdaoMetroBenchmark.segLen qingdaoMetroBenchmark.targetTime
      qingdaoCruiseSpeed).mp qingdaoCruiseDecision_isOrigFeasible.punctual
  rw [simTimeDiscrepancy_def, qingdaoUniformGrid_def, hcruise,
    simTotalTime_const_eq_journeyTime qingdaoMetroBenchmark 0 (2707 / 140 : ℝ), ← hcruise, hpunc,
    sub_self]

/-- On `qingdaoCruiseSpeed`, the imperative verification procedure loop returns the exact model
objective value and exact `140 s` target running time. -/
theorem qingdaoSim_loop_cruise :
    verificationProcedureLoop qingdaoMetroBenchmark qingdaoUniformGrid qingdaoCruiseSpeed =
      (netElectricalEnergy (qingdaoDecisionOf qingdaoCruiseSpeed).2.2.2,
        qingdaoMetroBenchmark.targetTime) := by
  rw [verificationProcedureLoop_eq_totals]
  have he := qingdaoSim_energyDiscrepancy_cruise_eq_zero
  have ht := qingdaoSim_timeDiscrepancy_cruise_eq_zero
  have hdec1 : (qingdaoDecisionOf qingdaoCruiseSpeed).1 = qingdaoCruiseSpeed := rfl
  rw [simEnergyDiscrepancy_def, hdec1] at he; rw [simTimeDiscrepancy_def] at ht
  exact Prod.ext (by linarith) (by linarith)

/-- On the non-constant punctual feasible trajectory `qingdaoPerturbedSpeed`, recalculated running
time is strictly smaller than the `140 s` target running time (`simTimeDiscrepancy < 0`). -/
theorem qingdaoSim_timeDiscrepancy_perturbed_lt_zero :
    simTimeDiscrepancy qingdaoMetroBenchmark qingdaoUniformGrid qingdaoPerturbedSpeed < 0 := by
  have hseg : qingdaoMetroBenchmark.segLen = 2707 / 238 := rfl
  have hΔd : 0 < qingdaoMetroBenchmark.segLen := by linarith
  have hfeas := qingdaoPerturbedDecision_isOrigFeasible
  have hpunc : journeyTime qingdaoMetroBenchmark.segLen qingdaoPerturbedSpeed =
      qingdaoMetroBenchmark.targetTime :=
    (isPunctual_iff qingdaoMetroBenchmark.segLen qingdaoMetroBenchmark.targetTime
      qingdaoPerturbedSpeed).mp hfeas.punctual
  have hbdry : qingdaoPerturbedSpeed (Fin.last 238) = qingdaoPerturbedSpeed 0 := rfl
  have hne : ∃ i : Fin 238,
      qingdaoPerturbedSpeed i.succ ≠ qingdaoPerturbedSpeed i.castSucc := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hs : qingdaoPerturbedSpeed (⟨0, by omega⟩ : Fin 238).succ = 96 / 5 := rfl
    have hc : qingdaoPerturbedSpeed (⟨0, by omega⟩ : Fin 238).castSucc = 2707 / 140 := rfl
    rw [hs, hc]; norm_num
  have hlt := simTotalTime_lt_journeyTime_of_boundary_eq (d₀ := 0) hΔd
    hfeas.speedLimited.isPositiveSpeed hbdry hne
  rw [simTimeDiscrepancy_def, qingdaoUniformGrid_def, ← hpunc]; linarith

/-- Non-constant feasible speed trajectories on the 238-segment Qingdao Metro Line 11 benchmark
exhibit strictly nonzero running-time recalculation discrepancy despite satisfying exact model
punctuality `journeyTime = 140`. -/
theorem qingdaoSim_timeDiscrepancy_perturbed_ne_zero :
    simTimeDiscrepancy qingdaoMetroBenchmark qingdaoUniformGrid qingdaoPerturbedSpeed ≠ 0 :=
  qingdaoSim_timeDiscrepancy_perturbed_lt_zero.ne

private lemma qingdaoPerturbedSpeed_of_three_le {k : Fin 239} (hk : 3 ≤ k.val) :
    qingdaoPerturbedSpeed k = 2707 / 140 := by
  have hpert : qingdaoPerturbedSpeed k =
      if k.val = 1 then (96 / 5 : ℝ) else if k.val = 2 then 259872 / 13345 else 2707 / 140 := rfl
  have hk1 : k.val ≠ 1 := by omega
  have hk2 : k.val ≠ 2 := by omega
  rw [hpert]; simp [hk1, hk2]

private lemma qingdaoPerturbed_segElecDiff_zero_of_three_le {i : Fin 238} (hi : 3 ≤ i.val) :
    simSegElecEnergy qingdaoMetroBenchmark qingdaoUniformGrid qingdaoPerturbedSpeed i -
      qingdaoElecEnergyOf qingdaoPerturbedSpeed i = 0 := by
  obtain ⟨hηt, hη⟩ := qingdaoEta_bounds
  have hvc := qingdaoPerturbedSpeed_of_three_le (k := i.castSucc)
    (by simp [Fin.val_castSucc]; omega)
  have hvs := qingdaoPerturbedSpeed_of_three_le (k := i.succ) (by simp [Fin.val_succ]; omega)
  have hfeas := qingdaoPerturbedDecision_isOrigFeasible
  have hsub := simMechEnergy_sub_modelWork qingdaoMetroBenchmark 0
    hfeas.davisDrag hfeas.mechanicalEnergyBalanced i
  have havg : simAvgSpeed qingdaoPerturbedSpeed i = qingdaoPerturbedSpeed i.succ := by
    rw [simAvgSpeed_def, hvc, hvs]; ring
  rw [havg, sub_self, mul_zero, sub_self, mul_zero, add_zero, zero_mul, sub_eq_zero] at hsub
  have helec : qingdaoElecEnergyOf qingdaoPerturbedSpeed i =
      minSegmentElecEnergy qingdaoMetroBenchmark.segLen qingdaoMetroBenchmark.etaTrac
        qingdaoMetroBenchmark.etaBrake (qingdaoEffortOf qingdaoPerturbedSpeed i) := rfl
  rw [simSegElecEnergy_def, qingdaoUniformGrid_def, hsub,
    simElecEnergyStep_mul_segLen_eq_minSegmentElecEnergy hηt hη, helec, sub_self]

/-- On the non-constant feasible trajectory `qingdaoDecisionOf qingdaoPerturbedSpeed`, recalculated
net electrical energy also differs strictly from the optimization objective value
(`simEnergyDiscrepancy ≠ 0`). -/
theorem qingdaoSim_energyDiscrepancy_perturbed_ne_zero :
    simEnergyDiscrepancy qingdaoMetroBenchmark qingdaoUniformGrid
      (qingdaoDecisionOf qingdaoPerturbedSpeed) ≠ 0 := by
  have hdec1 : (qingdaoDecisionOf qingdaoPerturbedSpeed).1 = qingdaoPerturbedSpeed := rfl
  have hdec4 : (qingdaoDecisionOf qingdaoPerturbedSpeed).2.2.2 =
      qingdaoElecEnergyOf qingdaoPerturbedSpeed := rfl
  have hsum_seg : simTotalEnergy qingdaoMetroBenchmark qingdaoUniformGrid qingdaoPerturbedSpeed =
      ∑ i : Fin 238,
        simSegElecEnergy qingdaoMetroBenchmark qingdaoUniformGrid qingdaoPerturbedSpeed i := rfl
  rw [simEnergyDiscrepancy_def, hdec1, hdec4, hsum_seg, netElectricalEnergy_def,
    ← Finset.sum_sub_distrib]
  let i₀ : Fin 238 := ⟨0, by omega⟩
  let i₁ : Fin 238 := ⟨1, by omega⟩
  let i₂ : Fin 238 := ⟨2, by omega⟩
  let g (i : Fin 238) : ℝ :=
    simSegElecEnergy qingdaoMetroBenchmark qingdaoUniformGrid qingdaoPerturbedSpeed i -
      qingdaoElecEnergyOf qingdaoPerturbedSpeed i
  change (∑ i : Fin 238, g i) ≠ 0
  have hsub : (∑ i : Fin 238, g i) = ∑ i ∈ ({i₀, i₁, i₂} : Finset (Fin 238)), g i := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact qingdaoPerturbed_segElecDiff_zero_of_three_le
      (by
        have h0 : i.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
        have h2 : i.val ≠ 2 := fun h ↦ hi.2.2 (Fin.ext h)
        omega)
  have h012 : i₀ ∉ ({i₁, i₂} : Finset (Fin 238)) := by decide
  have h12 : i₁ ≠ i₂ := by decide
  rw [hsub, Finset.sum_insert h012, Finset.sum_pair h12]
  let rawSeg (i : Fin 238) : ℝ :=
    simElecEnergyStep qingdaoMetroBenchmark.etaTrac qingdaoMetroBenchmark.etaBrake
      (davisDrag qingdaoMetroBenchmark.davisA qingdaoMetroBenchmark.davisB
          qingdaoMetroBenchmark.davisC (simAvgSpeed qingdaoPerturbedSpeed i) *
          qingdaoMetroBenchmark.segLen +
        simKineticEnergyChange qingdaoMetroBenchmark.mass qingdaoPerturbedSpeed i +
        simPotentialEnergyChange qingdaoMetroBenchmark.mass qingdaoMetroBenchmark.gravity
          qingdaoMetroBenchmark.altitudeDiff i) - qingdaoElecEnergyOf qingdaoPerturbedSpeed i
  have hg_eq (i : Fin 238) : g i = rawSeg i := by
    dsimp only [g, rawSeg]
    rw [simSegElecEnergy_def, simMechEnergy_def, simDragEnergy_def, qingdaoUniformGrid_def,
      simSegDist_uniformGrid]
  let stepDiff (vs vc : ℝ) : ℝ :=
    simElecEnergyStep 0.9 0.6
      (davisDrag 3.0016 (0.02016 * 3.6) (0.00069692 * 3.6 ^ 2) ((vs + vc) / 2) * (2707 / 238) +
        (1 / 2 : ℝ) * 144 * (vs ^ 2 - vc ^ 2) + 144 * 9.81 * 0.01) -
    max (((1 / 2 : ℝ) * 144 * (vs ^ 2 - vc ^ 2) +
        davisDrag 3.0016 (0.02016 * 3.6) (0.00069692 * 3.6 ^ 2) vs * (2707 / 238) +
        144 * 9.81 * 0.01) / (2707 / 238) * (2707 / 238) / 0.9)
      (((1 / 2 : ℝ) * 144 * (vs ^ 2 - vc ^ 2) +
        davisDrag 3.0016 (0.02016 * 3.6) (0.00069692 * 3.6 ^ 2) vs * (2707 / 238) +
        144 * 9.81 * 0.01) / (2707 / 238) * (2707 / 238) * 0.6)
  have hr0 : rawSeg i₀ = stepDiff (96 / 5) (2707 / 140) := rfl
  have hr1 : rawSeg i₁ = stepDiff (259872 / 13345) (96 / 5) := rfl
  have hr2 : rawSeg i₂ = stepDiff (2707 / 140) (259872 / 13345) := rfl
  rw [hg_eq i₀, hg_eq i₁, hg_eq i₂, hr0, hr1, hr2]; dsimp only [stepDiff]
  simp only [simElecEnergyStep_apply, davisDrag_apply]; norm_num

end QingdaoVerification

end Papers.arxiv_2201_10731
