module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Azoulay, Nico Carballal, "Lithium-Ion
   Battery Charging Schedule Optimization to Balance Battery Usage and Degradation",
   arXiv:2205.15440 (v1), https://arxiv.org/abs/2205.15440. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact

/-!
# Battery Dynamics, Feasibility Constraints, and Degradation Model

Formalization of the discrete-time lithium-ion battery state-of-charge (SOC) dynamics, box and
state constraints, 1C cumulative degradation, current-rate scaling factor, and quarter-square
per-step and total degradation model from Azoulay and Carballal (*Lithium-Ion Battery Charging
Schedule Optimization to Balance Battery Usage and Degradation*, `arXiv:2205.15440`), proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Battery parameters & Sony US18650V3 benchmark**: `BatteryParams`,
  `BatteryParams.nominalPower`, `IsPhysicalBatteryParams`, `sonyUS18650V3Params`,
  `isPhysicalBatteryParams_sonyUS18650V3Params`, `sonyUS18650V3Params_maxCurrentRate_lt_one`.
- **Discrete-time SOC dynamics & feasible schedules**: `socStep`, `socTrajectory`,
  `socTrajectory_eq_add_sum_filter`, `socTrajectory_last`, `socTrajectory_zero_schedule`,
  `IsPowerFeasible`, `IsSocFeasible`, `IsScheduleFeasible`, `feasibleScheduleSet`,
  `convex_feasibleScheduleSet`, `isClosed_feasibleScheduleSet`, `isCompact_feasibleScheduleSet`,
  `isBounded_feasibleScheduleSet`, `feasibleScheduleSet_nonempty`.
- **1C degradation & convexity monotonicity**: `stepDeg1C`, `stepDeg1C_zero_schedule`,
  `stepDeg1C_eq_zero_iff`, `convex_increment_le_of_le`, `strictConvex_increment_lt_of_lt`,
  `benchmarkCumDeg1C`, `strictMono_benchmarkCumDeg1C`, `strictConvexOn_benchmarkCumDeg1C`,
  `benchmarkCumDeg1C_eighty_to_hundred_gt_forty_to_sixty`.
- **Current rate & scaling factor**: `currentRate`, `psiDisplayedFormula2`,
  `psiDisplayedBranch2_empty`, `psiDisplayedFormula2_at_one_ne`,
  `psiDisplayedFormula2_at_two_ne`, `psiScaling`, `psiScaling_zero`, `psiScaling_one`,
  `psiScaling_two`, `psiScaling_eq_of_mem_Icc`, `psiScaling_eq_of_one_le`,
  `psiScaling_affine_unique`, `monotone_psiScaling`, `strictMonoOn_psiScaling_Ici`,
  `lipschitzWith_one_psiScaling`, `continuous_psiScaling`.
- **Step and total degradation**: `stepDegradation`, `stepDegradation_eq_mul`,
  `totalDegradation`, `stepDegradation_nonneg`, `totalDegradation_nonneg`,
  `totalDegradation_zero_schedule`, `totalDegradation_eq_zero_iff`,
  `totalDegradation_eq_zero_iff_of_feasible`, `continuous_totalDegradation`,
  `stepDegradation_linear_sonyUS18650V3`.

## Source correspondence

- Parameters (Table 1, Section Approach / Battery Degradation Model):
  `BatteryParams`, `IsPhysicalBatteryParams`, `sonyUS18650V3Params`.
- SOC update and constraints: `socStep`, `socTrajectory`, `IsPowerFeasible`, `IsSocFeasible`,
  `IsScheduleFeasible`, `feasibleScheduleSet`.
- 1C degradation and high-SOC sensitivity: `stepDeg1C`, `convex_increment_le_of_le`,
  `benchmarkCumDeg1C`, `benchmarkCumDeg1C_eighty_to_hundred_gt_forty_to_sixty`.
- Current rate and current scaling factor `ψ_t`: `currentRate`, `psiDisplayedFormula2`,
  `psiScaling`.
- Quarter-square step degradation `d_t` and total degradation `D`: `stepDegradation`,
  `stepDegradation_eq_mul`, `totalDegradation`.

## Formalization Notes

- In the displayed piecewise definition of `ψ_t(i_t)`, the second guard is written `1 ≤ i ≤ 0`
  (an empty interval on `ℝ`) and the second expression is written `1 + 0.2956 i_t` (missing
  the shift `i_t - 1`, which evaluates to `1.2956` at `i_t = 1` and `1.5912` at `i_t = 2` instead
  of `1` and `1.2956`). Formalized via `psiDisplayedBranch2_empty`,
  `psiDisplayedFormula2_at_one_ne`, `psiDisplayedFormula2_at_two_ne`, and the unique continuous
  piecewise-linear interpolant `psiScaling` matching the prose values at `0`, `1`, and `2`.
-/

namespace Papers.arxiv_2205_15440

public section

open scoped BigOperators

/-! ### Battery Physical Parameters and Sony US18650V3 Benchmark -/

/-- Physical parameters defining a discrete-time battery model: time step `deltaT` (hours), nominal
voltage `vNom` (volts), 1C current rating `iOneC` (amperes), and maximum charge/discharge power
magnitude `pMax` (watts). -/
@[ext]
structure BatteryParams where
  /-- Duration of each discrete trading interval `ΔT` (hours). -/
  deltaT : ℝ
  /-- Constant nominal operating voltage `V_nom` (volts). -/
  vNom : ℝ
  /-- Constant 1C current rating `I_{1C}` (amperes). -/
  iOneC : ℝ
  /-- Maximum admissible battery power magnitude `P^{b,\max}` (watts). -/
  pMax : ℝ

/-- Nominal 1C power `V_nom * I_{1C}` (watts) of a battery parameter specification. -/
def BatteryParams.nominalPower (bp : BatteryParams) : ℝ := bp.vNom * bp.iOneC

lemma BatteryParams.nominalPower_def (bp : BatteryParams) :
    bp.nominalPower = bp.vNom * bp.iOneC := by rfl

attribute [grind =] BatteryParams.nominalPower_def

/-- Physical positivity predicate on `BatteryParams`: strictly positive time step, nominal
voltage, 1C current rating, and maximum power limit. -/
def IsPhysicalBatteryParams (bp : BatteryParams) : Prop :=
  0 < bp.deltaT ∧ 0 < bp.vNom ∧ 0 < bp.iOneC ∧ 0 < bp.pMax

lemma isPhysicalBatteryParams_def (bp : BatteryParams) :
    IsPhysicalBatteryParams bp ↔
      0 < bp.deltaT ∧ 0 < bp.vNom ∧ 0 < bp.iOneC ∧ 0 < bp.pMax := by rfl

@[grind =]
lemma isPhysicalBatteryParams_iff (bp : BatteryParams) :
    IsPhysicalBatteryParams bp ↔
      0 < bp.deltaT ∧ 0 < bp.vNom ∧ 0 < bp.iOneC ∧ 0 < bp.pMax := by rfl

lemma IsPhysicalBatteryParams.deltaT_pos {bp : BatteryParams}
    (h : IsPhysicalBatteryParams bp) : 0 < bp.deltaT := h.1

lemma IsPhysicalBatteryParams.vNom_pos {bp : BatteryParams}
    (h : IsPhysicalBatteryParams bp) : 0 < bp.vNom := h.2.1

lemma IsPhysicalBatteryParams.iOneC_pos {bp : BatteryParams}
    (h : IsPhysicalBatteryParams bp) : 0 < bp.iOneC := h.2.2.1

lemma IsPhysicalBatteryParams.pMax_pos {bp : BatteryParams}
    (h : IsPhysicalBatteryParams bp) : 0 < bp.pMax := h.2.2.2

lemma IsPhysicalBatteryParams.nominalPower_pos {bp : BatteryParams}
    (h : IsPhysicalBatteryParams bp) : 0 < bp.nominalPower := by
  rw [BatteryParams.nominalPower_def]
  exact mul_pos h.vNom_pos h.iOneC_pos

lemma IsPhysicalBatteryParams.nominalPower_ne_zero {bp : BatteryParams}
    (h : IsPhysicalBatteryParams bp) : bp.nominalPower ≠ 0 :=
  h.nominalPower_pos.ne'

/-- Benchmark parameters for the Sony US18650V3 lithium-ion battery: `ΔT = 1` hr,
`V_nom = 3.7` V, `I_{1C} = 2.15` A, and `P^{b,\max} = 5` W. -/
noncomputable def sonyUS18650V3Params : BatteryParams where
  deltaT := 1
  vNom := 37 / 10
  iOneC := 43 / 20
  pMax := 5

@[simp, grind =]
lemma sonyUS18650V3Params_deltaT : sonyUS18650V3Params.deltaT = 1 := by rfl

@[simp, grind =]
lemma sonyUS18650V3Params_vNom : sonyUS18650V3Params.vNom = 37 / 10 := by rfl

@[simp, grind =]
lemma sonyUS18650V3Params_iOneC : sonyUS18650V3Params.iOneC = 43 / 20 := by rfl

@[simp, grind =]
lemma sonyUS18650V3Params_pMax : sonyUS18650V3Params.pMax = 5 := by rfl

@[grind =]
lemma sonyUS18650V3Params_nominalPower :
    sonyUS18650V3Params.nominalPower = 1591 / 200 := by
  rw [BatteryParams.nominalPower_def]
  norm_num

/-- The Sony US18650V3 benchmark parameters satisfy `IsPhysicalBatteryParams`. -/
theorem isPhysicalBatteryParams_sonyUS18650V3Params :
    IsPhysicalBatteryParams sonyUS18650V3Params := by
  rw [isPhysicalBatteryParams_iff]
  norm_num

/-- For the Sony US18650V3 parameters, `P^{b,\max} / (V_nom * I_{1C}) = 1000 / 1591`. -/
lemma sonyUS18650V3Params_maxCurrentRate_eq :
    sonyUS18650V3Params.pMax / sonyUS18650V3Params.nominalPower = 1000 / 1591 := by
  rw [sonyUS18650V3Params_nominalPower, sonyUS18650V3Params_pMax]
  norm_num

/-- Any feasible Sony US18650V3 power level induces a maximum C-rate strictly below `1`. -/
theorem sonyUS18650V3Params_maxCurrentRate_lt_one :
    sonyUS18650V3Params.pMax / sonyUS18650V3Params.nominalPower < 1 := by
  rw [sonyUS18650V3Params_maxCurrentRate_eq]
  norm_num

/-! ### Discrete-Time SOC Trajectory and Schedule Feasibility -/

/-- Single-step SOC update `SOC_t = SOC_{t-1} + (P_t^b * ΔT) / (V_nom * I_{1C})`. -/
noncomputable def socStep (bp : BatteryParams) (socPrev p : ℝ) : ℝ :=
  socPrev + (p * bp.deltaT) / (bp.vNom * bp.iOneC)

lemma socStep_def (bp : BatteryParams) (socPrev p : ℝ) :
    socStep bp socPrev p = socPrev + (p * bp.deltaT) / (bp.vNom * bp.iOneC) := by rfl

@[simp, grind =]
lemma socStep_zero (bp : BatteryParams) (socPrev : ℝ) :
    socStep bp socPrev 0 = socPrev := by
  simp [socStep_def bp]

/-- Multi-step discrete-time SOC trajectory over horizon `T`, starting at `soc0` at index `0` and
applying `socStep` at each step `t : Fin T`. -/
noncomputable def socTrajectory (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) : Fin (T + 1) → ℝ :=
  Fin.induction soc0 (fun k prev => socStep bp prev (P k))

lemma socTrajectory_def (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    socTrajectory bp soc0 P = Fin.induction soc0 (fun k prev => socStep bp prev (P k)) := by rfl

@[simp, grind =]
lemma socTrajectory_zero (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    socTrajectory bp soc0 P 0 = soc0 := by
  rw [socTrajectory_def bp]
  simp

@[simp, grind =]
lemma socTrajectory_succ (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) (k : Fin T) :
    socTrajectory bp soc0 P k.succ = socStep bp (socTrajectory bp soc0 P k.castSucc) (P k) := by
  rw [socTrajectory_def bp]
  simp

private lemma socTrajectory_aux_eq (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    ∀ n : ℕ, ∀ hn : n < T + 1,
      socTrajectory bp soc0 P ⟨n, hn⟩ =
        soc0 + (∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < n), P j) * bp.deltaT /
          (bp.vNom * bp.iOneC)
  | 0, hn => by
      have h0 : (⟨0, hn⟩ : Fin (T + 1)) = 0 := Fin.ext rfl
      rw [h0, socTrajectory_zero]
      simp
  | n + 1, hn => by
      have hnT : n < T := Nat.succ_lt_succ_iff.mp hn
      let k : Fin T := ⟨n, hnT⟩
      have hsucc : (⟨n + 1, hn⟩ : Fin (T + 1)) = k.succ := Fin.ext rfl
      have ih := socTrajectory_aux_eq bp soc0 P n (Nat.lt_of_succ_lt hn)
      have hcast : k.castSucc = ⟨n, Nat.lt_of_succ_lt hn⟩ := Fin.ext rfl
      rw [hsucc, socTrajectory_succ, socStep_def, hcast, ih]
      have hfilt :
          Finset.univ.filter (fun j : Fin T => (j : ℕ) < n + 1) =
            insert k (Finset.univ.filter (fun j : Fin T => (j : ℕ) < n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        change (j : ℕ) < n + 1 ↔ (j : ℕ) = n ∨ (j : ℕ) < n
        omega
      have hk_not_mem : k ∉ Finset.univ.filter (fun j : Fin T => (j : ℕ) < n) := by
        simp [k]
      rw [hfilt, Finset.sum_insert hk_not_mem]
      ring

/-- Closed-form telescoping sum formula for the SOC trajectory at any time index `k`. -/
theorem socTrajectory_eq_add_sum_filter (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (k : Fin (T + 1)) :
    socTrajectory bp soc0 P k =
      soc0 +
        (∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), P j) * bp.deltaT /
          (bp.vNom * bp.iOneC) := by
  simpa using socTrajectory_aux_eq bp soc0 P k.1 k.2

/-- Terminal SOC at the end of the horizon `T` equals `soc0` plus the net energy contribution. -/
theorem socTrajectory_last (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    socTrajectory bp soc0 P (Fin.last T) =
      soc0 + (∑ t : Fin T, P t) * bp.deltaT / (bp.vNom * bp.iOneC) := by
  rw [socTrajectory_eq_add_sum_filter bp]
  have hfilt : Finset.univ.filter (fun j : Fin T => (j : ℕ) < (Fin.last T : ℕ)) = Finset.univ := by
    ext j
    simp
  rw [hfilt]

/-- An idle (zero-power) schedule keeps the SOC identically equal to `soc0`. -/
@[simp, grind =]
theorem socTrajectory_zero_schedule (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (k : Fin (T + 1)) : socTrajectory bp soc0 (0 : Fin T → ℝ) k = soc0 := by
  rw [socTrajectory_eq_add_sum_filter bp]
  simp

/-- Affine shift in initial SOC translates the entire trajectory uniformly. -/
theorem socTrajectory_add_init (bp : BatteryParams) (soc0 d : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (k : Fin (T + 1)) :
    socTrajectory bp (soc0 + d) P k = socTrajectory bp soc0 P k + d := by
  simp only [socTrajectory_eq_add_sum_filter bp]
  ring

/-- Additivity of the SOC trajectory perturbation from zero initial SOC. -/
theorem socTrajectory_add (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P Q : Fin T → ℝ) (k : Fin (T + 1)) :
    socTrajectory bp soc0 (P + Q) k =
      socTrajectory bp soc0 P k + (socTrajectory bp 0 Q k - 0) := by
  simp only [socTrajectory_eq_add_sum_filter bp, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- Scaling of the SOC increment under scalar multiplication of the power schedule. -/
theorem socTrajectory_smul (bp : BatteryParams) (soc0 c : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (k : Fin (T + 1)) :
    socTrajectory bp soc0 (c • P) k =
      soc0 + c * (socTrajectory bp 0 P k) := by
  simp only [socTrajectory_eq_add_sum_filter bp, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Affine combination property of `socTrajectory` in the power schedule. -/
theorem socTrajectory_convexComb (bp : BatteryParams) (soc0 a b : ℝ) (hab : a + b = 1)
    {T : ℕ} (P Q : Fin T → ℝ) (k : Fin (T + 1)) :
    socTrajectory bp soc0 (a • P + b • Q) k =
      a * socTrajectory bp soc0 P k + b * socTrajectory bp soc0 Q k := by
  simp only [socTrajectory_eq_add_sum_filter, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  calc soc0 + (a * ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), P j +
      b * ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), Q j) * bp.deltaT /
        (bp.vNom * bp.iOneC)
    _ = (a + b) * soc0 +
        (a * ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), P j +
          b * ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), Q j) * bp.deltaT /
            (bp.vNom * bp.iOneC) := by rw [hab, one_mul]
    _ = a * (soc0 +
          (∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), P j) * bp.deltaT /
            (bp.vNom * bp.iOneC)) +
        b * (soc0 +
          (∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), Q j) * bp.deltaT /
            (bp.vNom * bp.iOneC)) := by ring

/-- Continuity of the coordinate evaluation `P ↦ socTrajectory bp soc0 P k`. -/
theorem continuous_socTrajectory (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (k : Fin (T + 1)) :
    Continuous (fun P : Fin T → ℝ => socTrajectory bp soc0 P k) := by
  simp_rw [socTrajectory_eq_add_sum_filter bp]
  refine continuous_const.add ?_
  refine Continuous.div_const ?_ _
  refine Continuous.mul ?_ continuous_const
  exact continuous_finsetSum _ fun j _ => continuous_apply j

/-- Power feasibility constraint `|P_t^b| ≤ P^{b,\max}` for all `t : Fin T`. -/
def IsPowerFeasible (bp : BatteryParams) {T : ℕ} (P : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, |P t| ≤ bp.pMax

lemma isPowerFeasible_def (bp : BatteryParams) {T : ℕ} (P : Fin T → ℝ) :
    IsPowerFeasible bp P ↔ ∀ t : Fin T, |P t| ≤ bp.pMax := by rfl

@[grind =]
lemma isPowerFeasible_iff (bp : BatteryParams) {T : ℕ} (P : Fin T → ℝ) :
    IsPowerFeasible bp P ↔ ∀ t : Fin T, |P t| ≤ bp.pMax := by rfl

/-- SOC feasibility constraint `0 ≤ SOC_t ≤ 100` for all `t ∈ {1, ..., T}` (represented by
`t.succ` for `t : Fin T`). -/
def IsSocFeasible (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, 0 ≤ socTrajectory bp soc0 P t.succ ∧ socTrajectory bp soc0 P t.succ ≤ 100

lemma isSocFeasible_def (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    IsSocFeasible bp soc0 P ↔
      ∀ t : Fin T, 0 ≤ socTrajectory bp soc0 P t.succ ∧ socTrajectory bp soc0 P t.succ ≤ 100 :=
  by rfl

@[grind =]
lemma isSocFeasible_iff (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    IsSocFeasible bp soc0 P ↔
      ∀ t : Fin T, 0 ≤ socTrajectory bp soc0 P t.succ ∧ socTrajectory bp soc0 P t.succ ≤ 100 :=
  by rfl

/-- Combined schedule feasibility: both power magnitude limits and SOC bounds `[0, 100]` hold. -/
def IsScheduleFeasible (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) : Prop :=
  IsPowerFeasible bp P ∧ IsSocFeasible bp soc0 P

lemma isScheduleFeasible_def (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    IsScheduleFeasible bp soc0 P ↔ IsPowerFeasible bp P ∧ IsSocFeasible bp soc0 P := by rfl

@[grind =]
lemma isScheduleFeasible_iff (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    IsScheduleFeasible bp soc0 P ↔ IsPowerFeasible bp P ∧ IsSocFeasible bp soc0 P := by rfl

/-- Under `0 ≤ soc0 ≤ 100` and `IsSocFeasible`, every node `k : Fin (T + 1)` (including `0`)
satisfies `0 ≤ SOC_k ≤ 100`. -/
theorem socTrajectory_mem_Icc_of_isSocFeasible {bp : BatteryParams} {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {T : ℕ} {P : Fin T → ℝ}
    (hP : IsSocFeasible bp soc0 P) (k : Fin (T + 1)) :
    0 ≤ socTrajectory bp soc0 P k ∧ socTrajectory bp soc0 P k ≤ 100 := by
  induction k using Fin.cases with
  | zero => simpa using hsoc0
  | succ t => exact (isSocFeasible_iff bp soc0 P).mp hP t

/-- The zero power schedule is feasible whenever `0 ≤ soc0 ≤ 100` and `0 ≤ bp.pMax`. -/
theorem isScheduleFeasible_zero {bp : BatteryParams} (hp : 0 ≤ bp.pMax) {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (T : ℕ) :
    IsScheduleFeasible bp soc0 (0 : Fin T → ℝ) := by
  rw [isScheduleFeasible_iff]
  refine ⟨?_, ?_⟩
  · intro t
    simpa using hp
  · intro t
    simpa using hsoc0

/-- Set of all feasible power schedules `P : Fin T → ℝ` over horizon `T`. -/
def feasibleScheduleSet (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) : Set (Fin T → ℝ) :=
  {P : Fin T → ℝ | IsScheduleFeasible bp soc0 P}

lemma mem_feasibleScheduleSet_iff (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) (P : Fin T → ℝ) :
    P ∈ feasibleScheduleSet bp soc0 T ↔ IsScheduleFeasible bp soc0 P := by rfl

@[grind =]
lemma mem_feasibleScheduleSet (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) (P : Fin T → ℝ) :
    P ∈ feasibleScheduleSet bp soc0 T ↔ IsPowerFeasible bp P ∧ IsSocFeasible bp soc0 P :=
  by rfl

/-- `feasibleScheduleSet` is nonempty whenever `0 ≤ bp.pMax` and `0 ≤ soc0 ≤ 100`. -/
theorem feasibleScheduleSet_nonempty {bp : BatteryParams} (hp : 0 ≤ bp.pMax) {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (T : ℕ) :
    (feasibleScheduleSet bp soc0 T).Nonempty :=
  ⟨0, isScheduleFeasible_zero hp hsoc0 T⟩

/-- `feasibleScheduleSet` is convex in `Fin T → ℝ`. -/
theorem convex_feasibleScheduleSet (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) :
    Convex ℝ (feasibleScheduleSet bp soc0 T) := by
  intro P hP Q hQ a b ha hb hab
  rw [mem_feasibleScheduleSet] at hP hQ ⊢
  refine ⟨?_, ?_⟩
  · intro t
    have hPt := hP.1 t
    have hQt := hQ.1 t
    calc |a * P t + b * Q t|
      _ ≤ |a * P t| + |b * Q t| := abs_add_le _ _
      _ = a * |P t| + b * |Q t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * bp.pMax + b * bp.pMax := by
        gcongr
      _ = bp.pMax := by linear_combination bp.pMax * hab
  · intro t
    have hPt := hP.2 t
    have hQt := hQ.2 t
    rw [socTrajectory_convexComb bp soc0 a b hab P Q t.succ]
    refine ⟨by nlinarith [hPt.1, hQt.1], by nlinarith [hPt.2, hQt.2]⟩

/-- `feasibleScheduleSet` is closed in `Fin T → ℝ`. -/
theorem isClosed_feasibleScheduleSet (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) :
    IsClosed (feasibleScheduleSet bp soc0 T) := by
  have hset : feasibleScheduleSet bp soc0 T =
      (⋂ t : Fin T, {P : Fin T → ℝ | |P t| ≤ bp.pMax}) ∩
        (⋂ t : Fin T,
          {P : Fin T → ℝ | 0 ≤ socTrajectory bp soc0 P t.succ} ∩
          {P : Fin T → ℝ | socTrajectory bp soc0 P t.succ ≤ 100}) := by
    ext P
    simp only [mem_feasibleScheduleSet, isPowerFeasible_iff, isSocFeasible_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun t => ?_
    exact isClosed_le (continuous_abs.comp (continuous_apply t)) continuous_const
  · refine isClosed_iInter fun t => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (continuous_socTrajectory bp soc0 t.succ)
    · exact isClosed_le (continuous_socTrajectory bp soc0 t.succ) continuous_const

/-- `feasibleScheduleSet` is compact in `Fin T → ℝ`. -/
theorem isCompact_feasibleScheduleSet (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) :
    IsCompact (feasibleScheduleSet bp soc0 T) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin T => Set.Icc (-bp.pMax) bp.pMax) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_feasibleScheduleSet bp soc0 T) ?_
  intro P hP t _
  rw [mem_feasibleScheduleSet] at hP
  exact abs_le.mp (hP.1 t)

/-- `feasibleScheduleSet` is bounded in `Fin T → ℝ`. -/
theorem isBounded_feasibleScheduleSet (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) :
    Bornology.IsBounded (feasibleScheduleSet bp soc0 T) :=
  (isCompact_feasibleScheduleSet bp soc0 T).isBounded

/-! ### 1C Cumulative Degradation and High-SOC Convexity Sensitivity -/

/-- Step 1C degradation `d_t^{1C} = |δ^{1C}(SOC_t) - δ^{1C}(SOC_{t-1})|` for an arbitrary
cumulative 1C degradation profile `δ1C : ℝ → ℝ`. -/
noncomputable def stepDeg1C (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) : ℝ :=
  |δ1C (socTrajectory bp soc0 P t.succ) - δ1C (socTrajectory bp soc0 P t.castSucc)|

lemma stepDeg1C_def (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) :
    stepDeg1C bp δ1C soc0 P t =
      |δ1C (socTrajectory bp soc0 P t.succ) - δ1C (socTrajectory bp soc0 P t.castSucc)| := by rfl

lemma stepDeg1C_nonneg (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) : 0 ≤ stepDeg1C bp δ1C soc0 P t := by
  rw [stepDeg1C_def bp]
  exact abs_nonneg _

/-- At zero power, `stepDeg1C` vanishes unconditionally for every cumulative profile `δ1C`. -/
@[simp, grind =]
theorem stepDeg1C_zero_schedule (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (t : Fin T) : stepDeg1C bp δ1C soc0 (0 : Fin T → ℝ) t = 0 := by
  simp [stepDeg1C_def bp]

/-- Continuity of `P ↦ stepDeg1C bp δ1C soc0 P t` whenever `δ1C` is continuous. -/
theorem continuous_stepDeg1C (bp : BatteryParams) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C)
    (soc0 : ℝ) {T : ℕ} (t : Fin T) :
    Continuous (fun P : Fin T → ℝ => stepDeg1C bp δ1C soc0 P t) := by
  simp_rw [stepDeg1C_def]
  exact Continuous.abs ((hδ.comp (continuous_socTrajectory bp soc0 t.succ)).sub
    (hδ.comp (continuous_socTrajectory bp soc0 t.castSucc)))

/-- On a strictly monotone region containing both `SOC_{t-1}` and `SOC_t`, `d_t^{1C} = 0` iff
`P_t = 0` (under physical battery parameters). -/
theorem stepDeg1C_eq_zero_iff {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    {δ1C : ℝ → ℝ} {s : Set ℝ} (hδ : StrictMonoOn δ1C s) {soc0 : ℝ} {T : ℕ}
    {P : Fin T → ℝ} {t : Fin T}
    (hprev : socTrajectory bp soc0 P t.castSucc ∈ s)
    (hsucc : socTrajectory bp soc0 P t.succ ∈ s) :
    stepDeg1C bp δ1C soc0 P t = 0 ↔ P t = 0 := by
  rw [stepDeg1C_def, abs_eq_zero, sub_eq_zero, hδ.injOn.eq_iff hsucc hprev,
    socTrajectory_succ, socStep_def, add_eq_left, div_eq_zero_iff, mul_eq_zero]
  have hden : bp.vNom * bp.iOneC ≠ 0 := hbp.nominalPower_ne_zero
  have hdt : bp.deltaT ≠ 0 := hbp.deltaT_pos.ne'
  simp [hden, hdt]

private lemma mem_of_convex_between {s : Set ℝ} (hs : Convex ℝ s) {a b c : ℝ}
    (ha : a ∈ s) (hc : c ∈ s) (hab : a ≤ b) (hbc : b ≤ c) : b ∈ s := by
  rcases eq_or_lt_of_le (hab.trans hbc) with h_eq | hac
  · have : b = a := le_antisymm (hbc.trans h_eq.symm.le) hab
    rwa [this]
  · refine hs.segment_subset ha hc ⟨1 - (b - a) / (c - a), (b - a) / (c - a), ?_, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one (sub_pos.mpr hac)]
      linarith
    · exact div_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hac.le)
    · simp only [smul_eq_mul]
      field_simp
      ring

/-- General convexity slope-comparison property: if `δ1C` is convex on `s` and
`s₁, s₂ + Δ ∈ s` with `s₁ ≤ s₂` and `0 ≤ Δ`, then charging by `Δ` from `s₂` causes at least as
much cumulative degradation increment as charging by `Δ` from `s₁`. -/
theorem convex_increment_le_of_le {δ1C : ℝ → ℝ} {s : Set ℝ} (hconv : ConvexOn ℝ s δ1C)
    {s₁ s₂ Δ : ℝ} (hs₁ : s₁ ∈ s) (hs₂Δ : s₂ + Δ ∈ s) (hs₁₂ : s₁ ≤ s₂) (hΔ : 0 ≤ Δ) :
    δ1C (s₁ + Δ) - δ1C s₁ ≤ δ1C (s₂ + Δ) - δ1C s₂ := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔpos
  · simp
  rcases eq_or_lt_of_le hs₁₂ with rfl | hs₁₂lt
  · exact le_rfl
  have hs₂ : s₂ ∈ s := mem_of_convex_between hconv.1 hs₁ hs₂Δ hs₁₂lt.le (by linarith)
  have hs₁Δ : s₁ + Δ ∈ s := mem_of_convex_between hconv.1 hs₁ hs₂Δ (by linarith) (by linarith)
  have h1 : (δ1C (s₁ + Δ) - δ1C s₁) / ((s₁ + Δ) - s₁) ≤
      (δ1C (s₂ + Δ) - δ1C s₁) / ((s₂ + Δ) - s₁) :=
    hconv.secant_mono hs₁ hs₁Δ hs₂Δ (by linarith) (by linarith) (by linarith)
  have h2 : (δ1C (s₂ + Δ) - δ1C s₁) / ((s₂ + Δ) - s₁) ≤
      (δ1C (s₂ + Δ) - δ1C s₂) / ((s₂ + Δ) - s₂) := by
    have hsec := hconv.secant_mono hs₂Δ hs₁ hs₂ (by linarith) (by linarith) (by linarith)
    have hle1 : (δ1C s₁ - δ1C (s₂ + Δ)) / (s₁ - (s₂ + Δ)) =
        (δ1C (s₂ + Δ) - δ1C s₁) / ((s₂ + Δ) - s₁) := by
      rw [← neg_div_neg_eq]; ring_nf
    have hle2 : (δ1C s₂ - δ1C (s₂ + Δ)) / (s₂ - (s₂ + Δ)) =
        (δ1C (s₂ + Δ) - δ1C s₂) / ((s₂ + Δ) - s₂) := by
      rw [← neg_div_neg_eq]; ring_nf
    linarith
  have hcomb := h1.trans h2
  have hden1 : (s₁ + Δ) - s₁ = Δ := by ring
  have hden2 : (s₂ + Δ) - s₂ = Δ := by ring
  rw [hden1, hden2, div_le_div_iff_of_pos_right hΔpos] at hcomb
  exact hcomb

/-- Strict convexity yields strictly greater degradation increments at strictly higher SOC levels
for positive charge increments `0 < Δ`. -/
theorem strictConvex_increment_lt_of_lt {δ1C : ℝ → ℝ} {s : Set ℝ}
    (hconv : StrictConvexOn ℝ s δ1C) {s₁ s₂ Δ : ℝ} (hs₁ : s₁ ∈ s) (hs₂Δ : s₂ + Δ ∈ s)
    (hs₁₂ : s₁ < s₂) (hΔ : 0 < Δ) :
    δ1C (s₁ + Δ) - δ1C s₁ < δ1C (s₂ + Δ) - δ1C s₂ := by
  have hs₂ : s₂ ∈ s := mem_of_convex_between hconv.1 hs₁ hs₂Δ hs₁₂.le (by linarith)
  have hs₁Δ : s₁ + Δ ∈ s := mem_of_convex_between hconv.1 hs₁ hs₂Δ (by linarith) (by linarith)
  have h1 : (δ1C (s₁ + Δ) - δ1C s₁) / ((s₁ + Δ) - s₁) <
      (δ1C (s₂ + Δ) - δ1C s₁) / ((s₂ + Δ) - s₁) :=
    hconv.secant_strict_mono hs₁ hs₁Δ hs₂Δ (by linarith) (by linarith) (by linarith)
  have h2 : (δ1C (s₂ + Δ) - δ1C s₁) / ((s₂ + Δ) - s₁) <
      (δ1C (s₂ + Δ) - δ1C s₂) / ((s₂ + Δ) - s₂) := by
    have hsec := hconv.secant_strict_mono hs₂Δ hs₁ hs₂ (by linarith) (by linarith) (by linarith)
    have hle1 : (δ1C s₁ - δ1C (s₂ + Δ)) / (s₁ - (s₂ + Δ)) =
        (δ1C (s₂ + Δ) - δ1C s₁) / ((s₂ + Δ) - s₁) := by
      rw [← neg_div_neg_eq]; ring_nf
    have hle2 : (δ1C s₂ - δ1C (s₂ + Δ)) / (s₂ - (s₂ + Δ)) =
        (δ1C (s₂ + Δ) - δ1C s₂) / ((s₂ + Δ) - s₂) := by
      rw [← neg_div_neg_eq]; ring_nf
    linarith
  have hcomb := h1.trans h2
  have hden1 : (s₁ + Δ) - s₁ = Δ := by ring
  have hden2 : (s₂ + Δ) - s₂ = Δ := by ring
  rw [hden1, hden2, div_lt_div_iff_of_pos_right hΔ] at hcomb
  exact hcomb

/-- Smooth convex strictly increasing benchmark cumulative 1C degradation profile
`δ(s) = exp (s / 100) - 1`, vanishing at `0` and satisfying higher degradation at high SOC. -/
noncomputable def benchmarkCumDeg1C (s : ℝ) : ℝ := Real.exp (s / 100) - 1

lemma benchmarkCumDeg1C_def (s : ℝ) : benchmarkCumDeg1C s = Real.exp (s / 100) - 1 := by rfl

@[simp, grind =]
lemma benchmarkCumDeg1C_zero : benchmarkCumDeg1C 0 = 0 := by
  simp [benchmarkCumDeg1C_def]

/-- `benchmarkCumDeg1C` is continuous on `ℝ`. -/
theorem continuous_benchmarkCumDeg1C : Continuous benchmarkCumDeg1C := by
  unfold benchmarkCumDeg1C
  fun_prop

/-- `benchmarkCumDeg1C` is strictly increasing on `ℝ`. -/
theorem strictMono_benchmarkCumDeg1C : StrictMono benchmarkCumDeg1C := by
  intro a b hab
  simp only [benchmarkCumDeg1C_def, sub_lt_sub_iff_right, Real.exp_lt_exp]
  linarith

/-- `benchmarkCumDeg1C` is strictly convex on `ℝ`. -/
theorem strictConvexOn_benchmarkCumDeg1C : StrictConvexOn ℝ Set.univ benchmarkCumDeg1C := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [benchmarkCumDeg1C_def, smul_eq_mul]
  have hlin : (a * x + b * y) / 100 = a * (x / 100) + b * (y / 100) := by ring
  have hxy' : x / 100 ≠ y / 100 := by
    intro h
    apply hxy
    linarith
  have hexp := strictConvexOn_exp.2 (Set.mem_univ (x / 100)) (Set.mem_univ (y / 100))
    hxy' ha hb hab
  simp only [smul_eq_mul] at hexp
  calc Real.exp ((a * x + b * y) / 100) - 1
    _ = Real.exp (a * (x / 100) + b * (y / 100)) - 1 := by rw [hlin]
    _ < a * Real.exp (x / 100) + b * Real.exp (y / 100) - 1 := by linarith
    _ = a * Real.exp (x / 100) + b * Real.exp (y / 100) - (a + b) := by rw [hab]
    _ = a * (Real.exp (x / 100) - 1) + b * (Real.exp (y / 100) - 1) := by ring

/-- Charging `benchmarkCumDeg1C` from `80%` to `100%` incurs strictly greater 1C degradation than
charging from `40%` to `60%`. -/
theorem benchmarkCumDeg1C_eighty_to_hundred_gt_forty_to_sixty :
    benchmarkCumDeg1C 60 - benchmarkCumDeg1C 40 <
      benchmarkCumDeg1C 100 - benchmarkCumDeg1C 80 := by
  have h := strictConvex_increment_lt_of_lt strictConvexOn_benchmarkCumDeg1C
    (s₁ := 40) (s₂ := 80) (Δ := 20) (Set.mem_univ _) (Set.mem_univ _)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### Current Rate and Current Scaling Factor (Including Displayed Formula Discrepancy) -/

/-- Normalized C-rate `i_t = |P_t^b| / (V_nom * I_{1C})`. -/
noncomputable def currentRate (bp : BatteryParams) (p : ℝ) : ℝ :=
  |p| / (bp.vNom * bp.iOneC)

lemma currentRate_def (bp : BatteryParams) (p : ℝ) :
    currentRate bp p = |p| / (bp.vNom * bp.iOneC) := by rfl

@[simp, grind =]
lemma currentRate_zero (bp : BatteryParams) : currentRate bp 0 = 0 := by
  simp [currentRate_def bp]

@[simp, grind =]
lemma currentRate_neg (bp : BatteryParams) (p : ℝ) : currentRate bp (-p) = currentRate bp p := by
  simp [currentRate_def bp, abs_neg]

lemma currentRate_nonneg {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp) (p : ℝ) :
    0 ≤ currentRate bp p := by
  rw [currentRate_def]
  exact div_nonneg (abs_nonneg p) hbp.nominalPower_pos.le

lemma currentRate_pos_iff {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp) (p : ℝ) :
    0 < currentRate bp p ↔ p ≠ 0 := by
  rw [currentRate_def]
  constructor
  · intro h
    by_contra hp
    subst hp
    simp at h
  · intro hp
    exact div_pos (abs_pos.mpr hp) hbp.nominalPower_pos

lemma currentRate_eq_zero_iff {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp) (p : ℝ) :
    currentRate bp p = 0 ↔ p = 0 := by
  simp [currentRate_def, hbp.vNom_pos.ne', hbp.iOneC_pos.ne']

lemma currentRate_le_of_abs_le {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    {p : ℝ} (hp : |p| ≤ bp.pMax) :
    currentRate bp p ≤ bp.pMax / bp.nominalPower := by
  rw [currentRate_def, BatteryParams.nominalPower_def]
  exact div_le_div_of_nonneg_right hp hbp.nominalPower_pos.le

lemma currentRate_lt_one_of_sonyUS18650V3 {p : ℝ} (hp : |p| ≤ sonyUS18650V3Params.pMax) :
    currentRate sonyUS18650V3Params p < 1 :=
  (currentRate_le_of_abs_le isPhysicalBatteryParams_sonyUS18650V3Params hp).trans_lt
    sonyUS18650V3Params_maxCurrentRate_lt_one

/-- Literal second branch expression `1 + 0.2956 * i` from the displayed equation for `ψ_t`. -/
noncomputable def psiDisplayedFormula2 (i : ℝ) : ℝ := 1 + (2956 / 10000 : ℝ) * i

lemma psiDisplayedFormula2_def (i : ℝ) :
    psiDisplayedFormula2 i = 1 + (2956 / 10000 : ℝ) * i := by rfl

/-- The literal guard `1 ≤ i ∧ i ≤ 0` on the second branch of the displayed formula is empty. -/
theorem psiDisplayedBranch2_empty : ∀ i : ℝ, ¬ (1 ≤ i ∧ i ≤ 0) := by
  intro i hi
  linarith

/-- The literal second expression `1 + 0.2956 * i` fails to satisfy `ψ(1) = 1`. -/
theorem psiDisplayedFormula2_at_one_ne : psiDisplayedFormula2 1 ≠ 1 := by
  rw [psiDisplayedFormula2_def]
  norm_num

/-- The literal second expression `1 + 0.2956 * i` fails to satisfy `ψ(2) = 1.2956`. -/
theorem psiDisplayedFormula2_at_two_ne : psiDisplayedFormula2 2 ≠ 12956 / 10000 := by
  rw [psiDisplayedFormula2_def]
  norm_num

/-- Repaired continuous piecewise-linear current scaling factor `ψ(i)` matching the prose
specification `(0, 0)`, `(1, 1)`, `(2, 1.2956)`: `0` for `i ≤ 0`, `i` on `[0, 1]`, and
`1 + 0.2956 * (i - 1)` for `1 ≤ i`. -/
noncomputable def psiScaling (i : ℝ) : ℝ :=
  if i ≤ 1 then max 0 i else 1 + (2956 / 10000 : ℝ) * (i - 1)

lemma psiScaling_def (i : ℝ) :
    psiScaling i = if i ≤ 1 then max 0 i else 1 + (2956 / 10000 : ℝ) * (i - 1) := by rfl

lemma psiScaling_eq_if_three (i : ℝ) :
    psiScaling i =
      if i ≤ 0 then 0 else if i ≤ 1 then i else 1 + (2956 / 10000 : ℝ) * (i - 1) := by
  rw [psiScaling_def]
  split_ifs with h1 h0
  · exact max_eq_left h0
  · exact max_eq_right (le_of_not_ge h0)
  · exfalso; linarith
  · rfl

@[simp, grind =]
lemma psiScaling_zero : psiScaling 0 = 0 := by
  simp [psiScaling_def]

@[simp, grind =]
lemma psiScaling_one : psiScaling 1 = 1 := by
  simp [psiScaling_def]

@[simp, grind =]
lemma psiScaling_two : psiScaling 2 = 12956 / 10000 := by
  rw [psiScaling_def]
  split_ifs with h
  · exfalso; linarith
  · norm_num

lemma psiScaling_eq_zero_of_nonpos {i : ℝ} (hi : i ≤ 0) : psiScaling i = 0 := by
  rw [psiScaling_def]
  split_ifs with h1
  · exact max_eq_left hi
  · exfalso; linarith

lemma psiScaling_eq_of_mem_Icc {i : ℝ} (hi0 : 0 ≤ i) (hi1 : i ≤ 1) : psiScaling i = i := by
  rw [psiScaling_def]
  split_ifs
  exact max_eq_right hi0

lemma psiScaling_eq_of_one_le {i : ℝ} (hi : 1 ≤ i) :
    psiScaling i = 1 + (2956 / 10000 : ℝ) * (i - 1) := by
  rw [psiScaling_def]
  split_ifs with h
  · have heq : i = 1 := le_antisymm h hi
    rw [heq]
    norm_num
  · rfl

/-- Uniqueness of the affine interpolant `a + b * i` passing through `(1, 1)` and `(2, 1.2956)`. -/
theorem psiScaling_affine_unique {a b : ℝ} (h1 : a + b * 1 = 1)
    (h2 : a + b * 2 = 12956 / 10000) :
    ∀ i : ℝ, a + b * i = 1 + (2956 / 10000 : ℝ) * (i - 1) := by
  have hb : b = 2956 / 10000 := by linarith
  have ha : a = 1 - 2956 / 10000 := by linarith
  intro i
  rw [ha, hb]
  ring

@[simp]
lemma psiScaling_nonneg (i : ℝ) : 0 ≤ psiScaling i := by
  rw [psiScaling_def]
  split_ifs with h1
  · exact le_max_left _ _
  · have hlt : 1 < i := lt_of_not_ge h1
    nlinarith

lemma psiScaling_eq_zero_iff (i : ℝ) : psiScaling i = 0 ↔ i ≤ 0 := by
  constructor
  · intro h
    by_contra hi
    have hpos : 0 < i := lt_of_not_ge hi
    rw [psiScaling_def] at h
    split_ifs at h with h1
    · have : max 0 i = i := max_eq_right hpos.le
      linarith
    · have : 1 < i := lt_of_not_ge h1
      nlinarith
  · exact psiScaling_eq_zero_of_nonpos

lemma psiScaling_pos_iff (i : ℝ) : 0 < psiScaling i ↔ 0 < i := by
  rw [lt_iff_le_and_ne]
  have hne : (0 ≠ psiScaling i) ↔ 0 < i := by
    rw [ne_comm, ne_eq, psiScaling_eq_zero_iff, not_le]
  simp only [psiScaling_nonneg, true_and]
  exact hne

/-- `psiScaling` is monotone on all of `ℝ`. -/
theorem monotone_psiScaling : Monotone psiScaling := by
  intro x y hxy
  rw [psiScaling_def, psiScaling_def]
  split_ifs with hx hy hy
  · exact max_le_max_left 0 hxy
  · have hy1 : 1 < y := lt_of_not_ge hy
    have hxm : max 0 x ≤ 1 := max_le zero_le_one hx
    have : 1 ≤ 1 + (2956 / 10000 : ℝ) * (y - 1) := by nlinarith
    exact hxm.trans this
  · exfalso
    exact hx (hxy.trans hy)
  · nlinarith

/-- `psiScaling` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_psiScaling_Ici : StrictMonoOn psiScaling (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  rw [psiScaling_def, psiScaling_def]
  split_ifs with hx1 hy1 hy1
  · rwa [max_eq_right hx0, max_eq_right (hx0.trans hxy.le)]
  · have hy1' : 1 < y := lt_of_not_ge hy1
    rw [max_eq_right hx0]
    nlinarith
  · exfalso
    exact hx1 (hxy.le.trans hy1)
  · nlinarith

/-- `psiScaling` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_psiScaling : LipschitzWith 1 psiScaling := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (psiScaling x) (psiScaling y)]
    exact this y x (le_of_not_ge hxy)
  have hmono : psiScaling x ≤ psiScaling y := monotone_psiScaling hxy
  rw [abs_sub_comm (psiScaling x) (psiScaling y), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hxy)]
  rw [psiScaling_eq_if_three, psiScaling_eq_if_three]
  split_ifs <;> linarith

/-- `psiScaling` is continuous on `ℝ`. -/
theorem continuous_psiScaling : Continuous psiScaling :=
  lipschitzWith_one_psiScaling.continuous

/-! ### Step Degradation `d_t` and Total Degradation `D` -/

/-- Quarter-square step degradation `d_t = ((d_t^{1C} + ψ_t)/2)^2 - ((d_t^{1C} - ψ_t)/2)^2`. -/
noncomputable def stepDegradation (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) : ℝ :=
  ((stepDeg1C bp δ1C soc0 P t + psiScaling (currentRate bp (P t))) / 2) ^ 2 -
    ((stepDeg1C bp δ1C soc0 P t - psiScaling (currentRate bp (P t))) / 2) ^ 2

lemma stepDegradation_def (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) :
    stepDegradation bp δ1C soc0 P t =
      ((stepDeg1C bp δ1C soc0 P t + psiScaling (currentRate bp (P t))) / 2) ^ 2 -
        ((stepDeg1C bp δ1C soc0 P t - psiScaling (currentRate bp (P t))) / 2) ^ 2 := by rfl

/-- Polarization identity reducing the quarter-square formula to `d_t^{1C} * ψ_t`. -/
@[simp, grind =]
theorem stepDegradation_eq_mul (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) :
    stepDegradation bp δ1C soc0 P t =
      stepDeg1C bp δ1C soc0 P t * psiScaling (currentRate bp (P t)) := by
  rw [stepDegradation_def bp]
  ring

/-- Total degradation `D = ∑ t, d_t` over the finite horizon `T`. -/
noncomputable def totalDegradation (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, stepDegradation bp δ1C soc0 P t

lemma totalDegradation_def (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) :
    totalDegradation bp δ1C soc0 P = ∑ t : Fin T, stepDegradation bp δ1C soc0 P t := by rfl

/-- Step degradation is unconditionally nonnegative. -/
theorem stepDegradation_nonneg (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) : 0 ≤ stepDegradation bp δ1C soc0 P t := by
  rw [stepDegradation_eq_mul]
  exact mul_nonneg (stepDeg1C_nonneg bp δ1C soc0 P t) (psiScaling_nonneg _)

/-- Total degradation is unconditionally nonnegative. -/
theorem totalDegradation_nonneg (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) : 0 ≤ totalDegradation bp δ1C soc0 P := by
  rw [totalDegradation_def]
  exact Finset.sum_nonneg fun t _ => stepDegradation_nonneg bp δ1C soc0 P t

/-- Step degradation vanishes under the zero power schedule. -/
@[grind =]
theorem stepDegradation_zero_schedule (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (t : Fin T) : stepDegradation bp δ1C soc0 (0 : Fin T → ℝ) t = 0 := by
  rw [stepDegradation_eq_mul bp]
  simp

/-- Total degradation vanishes under the zero power schedule. -/
@[simp, grind =]
theorem totalDegradation_zero_schedule (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ)
    (T : ℕ) : totalDegradation bp δ1C soc0 (0 : Fin T → ℝ) = 0 := by
  simp [totalDegradation_def bp]

/-- Characterization of zero step degradation on a strictly monotone region of `δ1C`. -/
theorem stepDegradation_eq_zero_iff {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    {δ1C : ℝ → ℝ} {s : Set ℝ} (hδ : StrictMonoOn δ1C s) {soc0 : ℝ} {T : ℕ}
    {P : Fin T → ℝ} {t : Fin T}
    (hprev : socTrajectory bp soc0 P t.castSucc ∈ s)
    (hsucc : socTrajectory bp soc0 P t.succ ∈ s) :
    stepDegradation bp δ1C soc0 P t = 0 ↔ P t = 0 := by
  rw [stepDegradation_eq_mul, mul_eq_zero,
    stepDeg1C_eq_zero_iff hbp hδ hprev hsucc, psiScaling_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · have hle : 0 ≤ currentRate bp (P t) := currentRate_nonneg hbp (P t)
      have heq : currentRate bp (P t) = 0 := le_antisymm h hle
      exact (currentRate_eq_zero_iff hbp (P t)).mp heq
  · intro h
    exact Or.inl h

/-- On any strictly monotone cumulative 1C degradation profile `δ1C`, total degradation vanishes
if and only if the battery remains idle (`P = 0`) at every step. -/
theorem totalDegradation_eq_zero_iff {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    {δ1C : ℝ → ℝ} (hδ : StrictMono δ1C) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    totalDegradation bp δ1C soc0 P = 0 ↔ P = 0 := by
  rw [totalDegradation_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ => stepDegradation_nonneg bp δ1C soc0 P t)]
  have hmonoOn : StrictMonoOn δ1C Set.univ := fun _ _ _ _ h => hδ h
  constructor
  · intro h
    ext t
    have ht := h t (Finset.mem_univ t)
    exact (stepDegradation_eq_zero_iff hbp hmonoOn (Set.mem_univ _) (Set.mem_univ _)).mp ht
  · intro h t _
    rw [h, stepDegradation_zero_schedule]

/-- On feasible schedules with `0 ≤ soc0 ≤ 100`, strict monotonicity of `δ1C` on `[0, 100]`
implies that zero total degradation occurs if and only if `P = 0`. -/
theorem totalDegradation_eq_zero_iff_of_feasible {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : StrictMonoOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {T : ℕ} {P : Fin T → ℝ}
    (hP : IsScheduleFeasible bp soc0 P) :
    totalDegradation bp δ1C soc0 P = 0 ↔ P = 0 := by
  rw [totalDegradation_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ => stepDegradation_nonneg bp δ1C soc0 P t)]
  constructor
  · intro h
    ext t
    have ht := h t (Finset.mem_univ t)
    have hprev := socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP.2 t.castSucc
    have hsucc := socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP.2 t.succ
    exact (stepDegradation_eq_zero_iff hbp hδ hprev hsucc).mp ht
  · intro h t _
    rw [h, stepDegradation_zero_schedule]

/-- Continuity of `P ↦ stepDegradation bp δ1C soc0 P t` whenever `δ1C` is continuous. -/
theorem continuous_stepDegradation (bp : BatteryParams) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C)
    (soc0 : ℝ) {T : ℕ} (t : Fin T) :
    Continuous (fun P : Fin T → ℝ => stepDegradation bp δ1C soc0 P t) := by
  simp_rw [stepDegradation_eq_mul]
  refine (continuous_stepDeg1C bp hδ soc0 t).mul ?_
  refine continuous_psiScaling.comp ?_
  simp_rw [currentRate_def]
  exact Continuous.div_const (continuous_abs.comp (continuous_apply t)) _

/-- Continuity of `P ↦ totalDegradation bp δ1C soc0 P` whenever `δ1C` is continuous. -/
theorem continuous_totalDegradation (bp : BatteryParams) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C)
    (soc0 : ℝ) (T : ℕ) :
    Continuous (fun P : Fin T → ℝ => totalDegradation bp δ1C soc0 P) := by
  simp_rw [totalDegradation_def]
  exact continuous_finsetSum _ fun t _ => continuous_stepDegradation bp hδ soc0 t

/-- For a linear 1C profile `δ1C(s) = κ * s` (`0 ≤ κ`) on a power-feasible Sony US18650V3
schedule (`|P t| ≤ 5`, where `currentRate < 1`), step degradation is exact quadratic
`κ * ΔT / (V_nom * I_{1C})^2 * (P t)^2`. -/
theorem stepDegradation_linear_sonyUS18650V3 {κ : ℝ} (hκ : 0 ≤ κ) (soc0 : ℝ) {T : ℕ}
    {P : Fin T → ℝ} (hP : IsPowerFeasible sonyUS18650V3Params P) (t : Fin T) :
    stepDegradation sonyUS18650V3Params (fun s => κ * s) soc0 P t =
      κ * sonyUS18650V3Params.deltaT / sonyUS18650V3Params.nominalPower ^ 2 * (P t) ^ 2 := by
  have hphys := isPhysicalBatteryParams_sonyUS18650V3Params
  have hrate_nonneg : 0 ≤ currentRate sonyUS18650V3Params (P t) :=
    currentRate_nonneg hphys (P t)
  have hrate_lt : currentRate sonyUS18650V3Params (P t) < 1 :=
    currentRate_lt_one_of_sonyUS18650V3 (hP t)
  have hpsi : psiScaling (currentRate sonyUS18650V3Params (P t)) =
      currentRate sonyUS18650V3Params (P t) :=
    psiScaling_eq_of_mem_Icc hrate_nonneg hrate_lt.le
  have hnp_nonneg : 0 ≤ sonyUS18650V3Params.vNom * sonyUS18650V3Params.iOneC :=
    hphys.nominalPower_pos.le
  rw [stepDegradation_eq_mul, stepDeg1C_def, socTrajectory_succ, socStep_def, hpsi,
    currentRate_def, BatteryParams.nominalPower_def]
  have hdiff :
      κ * (socTrajectory sonyUS18650V3Params soc0 P t.castSucc +
        P t * sonyUS18650V3Params.deltaT /
          (sonyUS18650V3Params.vNom * sonyUS18650V3Params.iOneC)) -
      κ * socTrajectory sonyUS18650V3Params soc0 P t.castSucc =
      κ * (P t * sonyUS18650V3Params.deltaT /
        (sonyUS18650V3Params.vNom * sonyUS18650V3Params.iOneC)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg hκ, abs_div, abs_mul,
    abs_of_nonneg hphys.deltaT_pos.le, abs_of_nonneg hnp_nonneg]
  have hsq : |P t| * |P t| = (P t) ^ 2 := by
    rw [← sq, sq_abs]
  calc κ * (|P t| * sonyUS18650V3Params.deltaT /
        (sonyUS18650V3Params.vNom * sonyUS18650V3Params.iOneC)) *
      (|P t| / (sonyUS18650V3Params.vNom * sonyUS18650V3Params.iOneC))
    _ = κ * sonyUS18650V3Params.deltaT /
          (sonyUS18650V3Params.vNom * sonyUS18650V3Params.iOneC) ^ 2 * (|P t| * |P t|) := by
      ring
    _ = κ * sonyUS18650V3Params.deltaT /
          sonyUS18650V3Params.nominalPower ^ 2 * (P t) ^ 2 := by
      rw [hsq, BatteryParams.nominalPower_def]

end

end Papers.arxiv_2205_15440
