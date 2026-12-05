module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2201_04521.PhaseG

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Pareto Tradeoffs and Phase-$G$ Characteristics

Formalizes the cumulative constituent objectives $(\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3)$ and
the $\mathcal{J}_3$-constrained fuel–discomfort Pareto front from Section 4.3
(`numerics.tex:146–157`), together with the Pontryagin / method-of-characteristics three-stage
structure, strong-convexity optimality, almost-everywhere uniqueness, and analytical Example 1
instantiations in Phase $G$ from Section 5 (`examples.tex:13–33`) of Mallory E. Gaspard and
Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521`,
CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.cumFuelCost`, `cumComfortCost`, `cumTimeCost`, `fuelComfortPair`,
  `cumConstituentCost`: cumulative fuel ($\mathcal{J}_1$), acceleration-discomfort
  ($\mathcal{J}_2$), and travel-time ($\mathcal{J}_3$) objectives along a trajectory.
* `Papers.arxiv_2201_04521.phaseGCost_eq_weighted_cumCosts`,
  `phaseGCost_eq_weightedObj_constituents`: exact weighted decomposition of $\mathcal{J}_G$ into
  $(\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3)$.
* `Papers.arxiv_2201_04521.admPhaseGSet`, `admTd`, `isEfficient_fuelComfort_of_constrained_min`,
  `isEfficient_fuelComfort_of_phaseGOptimal`, `isWeaklyEfficient_fuelComfort_of_phaseGOptimal`,
  `isEfficient_benchmarkSignal_at_vBar`: $\mathcal{J}_3$-constrained Pareto efficiency
  (`Multiobjective.IsEfficient` and `Multiobjective.IsWeaklyEfficient`) of $K$-optimal trajectories
  with $\mathcal{J}_3 = T^\dagger$.
* `Papers.arxiv_2201_04521.phaseGOptAccel`, `unique_minimizer_phaseGHamiltonian_nonneg`,
  `phaseGHamiltonian_strong_convexity_controlSet`: unique pointwise Hamiltonian minimizer via
  `Dynamics.quadControlObjective` and `Dynamics.quadControlMinimizer` on $[-\alpha, \beta]$.
* `Papers.arxiv_2201_04521.characteristicAccel`, `characteristic_costate_ode_solution`,
  `characteristicAccel_three_stages_of_pos`, `characteristicAccel_three_stages`,
  `hjb_characteristic_control_three_stages`: characteristic costate evolution ($\dot{p}_d = 0$,
  $\dot{p}_v = p_d \ge 0$) and decomposition of optimal Phase-$G$ controls into at most three
  stages ((1) $a = \beta$, (2) linearly decreasing acceleration to $0$, and (3) coasting $a = 0$).
* `Papers.arxiv_2201_04521.characteristicControl`, `phaseGCost_sub_characteristicControl_ge`,
  `phaseGCost_le_of_characteristicControl_fixed_horizon`,
  `ae_eq_characteristicControl_of_phaseGCost_eq`, `isEfficient_fuelComfort_characteristicControl`:
  global optimality, $L^2$ almost-everywhere uniqueness, and $\mathcal{J}_3$-constrained Pareto
  efficiency over all measurable controls in `controlSet S`.
* `Papers.arxiv_2201_04521.example1Signal`, `example1Start`, `example1ControlA`,
  `example1HorizonA`, `example1ControlA_admissible_and_costs`,
  `isEfficient_example1CharacteristicB`: analytical Example 1 instantiations from
  $(d_0, v_0) = (80, 0)$ under $(c_1, c_2, c_3) = (0.025, 0.025, 0.95)$.

## Source correspondence

* `numerics.tex` lines 146–157 (Section 4.3): `cumFuelCost`,
  `cumComfortCost`, `cumTimeCost`, `fuelComfortPair`, `phaseGCost_eq_weighted_cumCosts`, `admTd`,
  `isEfficient_fuelComfort_of_phaseGOptimal`, `isWeaklyEfficient_fuelComfort_of_phaseGOptimal`.
* `examples.tex` lines 13–33 (Section 5, Example 1 and Figure 2):
  `phaseGOptAccel`, `characteristicAccel`, `characteristicAccel_three_stages`,
  `hjb_characteristic_control_three_stages`, `characteristicControl`,
  `phaseGCost_le_of_characteristicControl_fixed_horizon`,
  `ae_eq_characteristicControl_of_phaseGCost_eq`, `isEfficient_fuelComfort_characteristicControl`,
  `example1ControlA_admissible_and_costs`, `isEfficient_example1CharacteristicB`.

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter InnerProductSpace MeasureTheory Metric Set Topology

/-! ### Cumulative Constituent Costs and Weighted Scalarization (`numerics.tex:146–153`) -/

section ConstituentCosts

/-- Cumulative fuel-consumption cost $\mathcal{J}_1 = \int_t^T \gamma [a(r)]_+\,dr$
(`numerics.tex:149–152`). -/
def cumFuelCost (gamma t T : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ r in t..T, fuelRunningCost gamma (a r)

/-- Cumulative acceleration-discomfort cost $\mathcal{J}_2 = \int_t^T a(r)^2\,dr$
(`numerics.tex:149–152`). -/
def cumComfortCost (t T : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ r in t..T, comfortRunningCost (a r)

/-- Cumulative travel-time cost $\mathcal{J}_3 = T - t = \int_t^T 1\,dr$
(`numerics.tex:149–152`). -/
def cumTimeCost (t T : ℝ) : ℝ :=
  T - t

/-- Two-criterion fuel–discomfort vector $(\mathcal{J}_1, \mathcal{J}_2)$ evaluated on `Fin 2`
(`numerics.tex:154–157`). -/
def fuelComfortPair (gamma t T : ℝ) (a : ℝ → ℝ) : Fin 2 → ℝ :=
  ![cumFuelCost gamma t T a, cumComfortCost t T a]

/-- Full three-criterion cumulative cost vector $(\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3)$
(`numerics.tex:151–152`). -/
def cumConstituentCost (gamma t T : ℝ) (a : ℝ → ℝ) : Fin 3 → ℝ :=
  ![cumFuelCost gamma t T a, cumComfortCost t T a, cumTimeCost t T]

lemma cumFuelCost_def (gamma t T : ℝ) (a : ℝ → ℝ) :
    cumFuelCost gamma t T a = ∫ r in t..T, fuelRunningCost gamma (a r) := by rw [cumFuelCost]
lemma cumComfortCost_def (t T : ℝ) (a : ℝ → ℝ) :
    cumComfortCost t T a = ∫ r in t..T, comfortRunningCost (a r) := by rw [cumComfortCost]
lemma cumTimeCost_def (t T : ℝ) : cumTimeCost t T = T - t := by rw [cumTimeCost]
lemma fuelComfortPair_def (gamma t T : ℝ) (a : ℝ → ℝ) :
    fuelComfortPair gamma t T a = ![cumFuelCost gamma t T a, cumComfortCost t T a] := by
  rw [fuelComfortPair]
lemma cumConstituentCost_def (gamma t T : ℝ) (a : ℝ → ℝ) :
    cumConstituentCost gamma t T a =
      ![cumFuelCost gamma t T a, cumComfortCost t T a, cumTimeCost t T] := by
  rw [cumConstituentCost]

@[simp, grind =] lemma cumFuelCost_apply (gamma t T : ℝ) (a : ℝ → ℝ) :
    cumFuelCost gamma t T a = ∫ r in t..T, fuelRunningCost gamma (a r) := by rw [cumFuelCost]
@[simp, grind =] lemma cumComfortCost_apply (t T : ℝ) (a : ℝ → ℝ) :
    cumComfortCost t T a = ∫ r in t..T, comfortRunningCost (a r) := by rw [cumComfortCost]
@[simp, grind =] lemma cumTimeCost_apply (t T : ℝ) : cumTimeCost t T = T - t := by rw [cumTimeCost]
@[simp, grind =] lemma fuelComfortPair_zero (gamma t T : ℝ) (a : ℝ → ℝ) :
    fuelComfortPair gamma t T a 0 = cumFuelCost gamma t T a := by simp [fuelComfortPair_def]
@[simp, grind =] lemma fuelComfortPair_one (gamma t T : ℝ) (a : ℝ → ℝ) :
    fuelComfortPair gamma t T a 1 = cumComfortCost t T a := by simp [fuelComfortPair_def]
@[simp, grind =] lemma cumConstituentCost_zero (gamma t T : ℝ) (a : ℝ → ℝ) :
    cumConstituentCost gamma t T a 0 = cumFuelCost gamma t T a := by simp [cumConstituentCost_def]
@[simp, grind =] lemma cumConstituentCost_one (gamma t T : ℝ) (a : ℝ → ℝ) :
    cumConstituentCost gamma t T a 1 = cumComfortCost t T a := by simp [cumConstituentCost_def]
@[simp, grind =] lemma cumConstituentCost_two (gamma t T : ℝ) (a : ℝ → ℝ) :
    cumConstituentCost gamma t T a 2 = cumTimeCost t T := by simp [cumConstituentCost_def]

/-- `cumTimeCost t T` equals the integral of the unit running cost $K_3 \equiv 1$ over $[t, T]$. -/
theorem cumTimeCost_eq_integral (t T : ℝ) (a : ℝ → ℝ) :
    cumTimeCost t T = ∫ r in t..T, timeRunningCost (a r) := by
  simp [intervalIntegral.integral_const]

/-- Proportionality scaling $\mathcal{J}_1(\gamma) = \gamma \mathcal{J}_1(1)$ of `cumFuelCost`. -/
theorem cumFuelCost_eq_mul_one (gamma t T : ℝ) (a : ℝ → ℝ) :
    cumFuelCost gamma t T a = gamma * cumFuelCost 1 t T a := by
  simp only [cumFuelCost_apply, fuelRunningCost_apply, one_mul, intervalIntegral.integral_const_mul]

/-- Any bounded measurable acceleration has an interval-integrable fuel running cost. -/
theorem intervalIntegrable_fuelRunningCost {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) (gamma s₁ s₂ : ℝ) :
    IntervalIntegrable (fun r ↦ fuelRunningCost gamma (a r)) volume s₁ s₂ := by
  have hm : Measurable (fun r ↦ fuelRunningCost gamma (a r)) := by
    simp only [fuelRunningCost_apply]; exact (ha_meas.max measurable_const).const_mul gamma
  refine intervalIntegrable_of_measurable_bounded hm (M := |gamma| * max M 0) (fun s ↦ ?_) s₁ s₂
  rw [fuelRunningCost_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (a s) 0)]
  have ha_le : a s ≤ M := (le_abs_self (a s)).trans (by simpa [Real.norm_eq_abs] using ha_bdd s)
  exact mul_le_mul_of_nonneg_left
    (max_le (ha_le.trans (le_max_left M 0)) (le_max_right M 0)) (abs_nonneg gamma)

/-- Any bounded measurable acceleration has an interval-integrable comfort running cost. -/
theorem intervalIntegrable_comfortRunningCost {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) (s₁ s₂ : ℝ) :
    IntervalIntegrable (fun r ↦ comfortRunningCost (a r)) volume s₁ s₂ := by
  have hm : Measurable (fun r ↦ comfortRunningCost (a r)) := by
    simp only [comfortRunningCost_apply]; exact ha_meas.pow_const 2
  refine intervalIntegrable_of_measurable_bounded hm (M := (max M 0) ^ 2) (fun s ↦ ?_) s₁ s₂
  rw [comfortRunningCost_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs : |a s| ≤ max M 0 :=
    (by simpa [Real.norm_eq_abs] using ha_bdd s : |a s| ≤ M).trans (le_max_left M 0)
  nlinarith [abs_le.mp habs, le_max_right M 0]

/-- Nonnegativity of `cumFuelCost` for $\gamma \ge 0$ and $t \le T$. -/
theorem cumFuelCost_nonneg {gamma t T : ℝ} (hgamma : 0 ≤ gamma) (htT : t ≤ T) (a : ℝ → ℝ) :
    0 ≤ cumFuelCost gamma t T a := by
  rw [cumFuelCost_apply]
  exact intervalIntegral.integral_nonneg htT fun r _ ↦ by
    rw [fuelRunningCost_apply]; exact mul_nonneg hgamma (le_max_right (a r) 0)

/-- Nonnegativity of `cumComfortCost` for $t \le T$. -/
theorem cumComfortCost_nonneg {t T : ℝ} (htT : t ≤ T) (a : ℝ → ℝ) :
    0 ≤ cumComfortCost t T a := by
  rw [cumComfortCost_apply]
  exact intervalIntegral.integral_nonneg htT fun r _ ↦ by
    rw [comfortRunningCost_apply]; exact sq_nonneg (a r)

/-- Nonnegativity of `cumTimeCost` for $t \le T$. -/
theorem cumTimeCost_nonneg {t T : ℝ} (htT : t ≤ T) : 0 ≤ cumTimeCost t T := by
  rw [cumTimeCost_apply]; exact sub_nonneg.mpr htT

/-- **Weighted Constituent Decomposition of `phaseGCost` (`numerics.tex:147–152`)**: for any
nonzero fuel proportionality constant $\gamma \ne 0$ and bounded measurable control $a$,
$\mathcal{J}_G = (c_1 / \gamma) \mathcal{J}_1 + c_2 \mathcal{J}_2 + c_3 \mathcal{J}_3$. -/
theorem phaseGCost_eq_weighted_cumCosts (S : TrafficSignal) (x : StateVec) (t T : ℝ)
    {gamma : ℝ} (hgamma : gamma ≠ 0) {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) :
    phaseGCost S x t T a =
      (S.c1 / gamma) * cumFuelCost gamma t T a + S.c2 * cumComfortCost t T a +
        S.c3 * cumTimeCost t T := by
  have hi1 := (intervalIntegrable_fuelRunningCost ha_meas ha_bdd gamma t T).const_mul (S.c1 / gamma)
  have hi2 := (intervalIntegrable_comfortRunningCost ha_meas ha_bdd t T).const_mul S.c2
  have hi3 : IntervalIntegrable (fun r ↦ S.c3 * timeRunningCost (a r)) volume t T := by
    simp only [timeRunningCost_apply, mul_one]; exact intervalIntegrable_const
  rw [phaseGCost_apply, show (fun r ↦ runningCost S (odeTraj t x a r) (a r)) =
      fun r ↦ (S.c1 / gamma) * fuelRunningCost gamma (a r) + S.c2 * comfortRunningCost (a r) +
        S.c3 * timeRunningCost (a r) from
      funext fun r ↦ runningCost_eq_weighted_constituents S (odeTraj t x a r) (a r) hgamma,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← cumTimeCost_eq_integral t T a, cumFuelCost_apply,
    cumComfortCost_apply]

/-- Specialization of `phaseGCost_eq_weighted_cumCosts` to `controlSet S`-valued controls. -/
theorem phaseGCost_eq_weighted_cumCosts_of_mem_controlSet (S : TrafficSignal) (x : StateVec)
    (t T : ℝ) {gamma : ℝ} (hgamma : gamma ≠ 0) {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) :
    phaseGCost S x t T a =
      (S.c1 / gamma) * cumFuelCost gamma t T a + S.c2 * cumComfortCost t T a +
        S.c3 * cumTimeCost t T :=
  phaseGCost_eq_weighted_cumCosts S x t T hgamma ha_meas (control_norm_bound ha_mem)

/-- Representation of `phaseGCost` as `Multiobjective.weightedObj` on the three-criterion map
`cumConstituentCost`. -/
theorem phaseGCost_eq_weightedObj_constituents (S : TrafficSignal) (x : StateVec) (t T : ℝ)
    {gamma : ℝ} (hgamma : gamma ≠ 0) {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) :
    phaseGCost S x t T a =
      Multiobjective.weightedObj ![S.c1 / gamma, S.c2, S.c3]
        (fun p : (ℝ → ℝ) × ℝ ↦ cumConstituentCost gamma t p.2 p.1) (a, T) := by
  rw [phaseGCost_eq_weighted_cumCosts_of_mem_controlSet S x t T hgamma ha_meas ha_mem,
    Multiobjective.weightedObj_apply, Fin.sum_univ_three]
  simp [add_assoc]

/-- Representation of `phaseGCost` as the two-criterion `Multiobjective.weightedObj` of
`fuelComfortPair` plus $c_3 \mathcal{J}_3$. -/
theorem phaseGCost_eq_weightedObj_fuelComfort_add_time (S : TrafficSignal) (x : StateVec)
    (t T : ℝ) {gamma : ℝ} (hgamma : gamma ≠ 0) {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) :
    phaseGCost S x t T a =
      Multiobjective.weightedObj ![S.c1 / gamma, S.c2]
        (fun p : (ℝ → ℝ) × ℝ ↦ fuelComfortPair gamma t p.2 p.1) (a, T) +
        S.c3 * cumTimeCost t T := by
  rw [phaseGCost_eq_weighted_cumCosts_of_mem_controlSet S x t T hgamma ha_meas ha_mem,
    Multiobjective.weightedObj_fin_two, fuelComfortPair_zero, fuelComfortPair_one]
  simp

end ConstituentCosts

/-! ### $\mathcal{J}_3$-Constrained Fuel–Discomfort Pareto Efficiency (`numerics.tex:153–157`) -/

section ParetoEfficiency

/-- Set of all admissible Phase-$G$ control-horizon pairs `(a, T)` starting from `(t, x)`. -/
def admPhaseGSet (S : TrafficSignal) (x : StateVec) (t : ℝ) : Set ((ℝ → ℝ) × ℝ) :=
  {p | IsAdmissiblePhaseG S t x p.1 p.2}

/-- $\mathcal{J}_3$-constrained Phase-$G$ feasible set of admissible pairs `(a, T)` reaching
$d^*$ in at most $T^\dagger$ seconds (`numerics.tex:154–155`). -/
def admTd (S : TrafficSignal) (x : StateVec) (t Td : ℝ) : Set ((ℝ → ℝ) × ℝ) :=
  {p | IsAdmissiblePhaseG S t x p.1 p.2 ∧ cumTimeCost t p.2 ≤ Td}

lemma admPhaseGSet_def (S : TrafficSignal) (x : StateVec) (t : ℝ) :
    admPhaseGSet S x t = {p | IsAdmissiblePhaseG S t x p.1 p.2} := by rw [admPhaseGSet]
lemma admTd_def (S : TrafficSignal) (x : StateVec) (t Td : ℝ) :
    admTd S x t Td = {p | IsAdmissiblePhaseG S t x p.1 p.2 ∧ cumTimeCost t p.2 ≤ Td} := by
  rw [admTd]

@[simp, grind =] lemma mem_admPhaseGSet_iff {S : TrafficSignal} {x : StateVec} {t : ℝ}
    {p : (ℝ → ℝ) × ℝ} : p ∈ admPhaseGSet S x t ↔ IsAdmissiblePhaseG S t x p.1 p.2 := by
  rw [admPhaseGSet_def]; rfl

@[simp, grind =] lemma mem_admTd_iff {S : TrafficSignal} {x : StateVec} {t Td : ℝ}
    {p : (ℝ → ℝ) × ℝ} :
    p ∈ admTd S x t Td ↔ IsAdmissiblePhaseG S t x p.1 p.2 ∧ cumTimeCost t p.2 ≤ Td := by
  rw [admTd_def]; rfl

theorem admTd_subset_admPhaseGSet (S : TrafficSignal) (x : StateVec) (t Td : ℝ) :
    admTd S x t Td ⊆ admPhaseGSet S x t := fun _ hp ↦ (mem_admTd_iff.mp hp).1

/-- An admissible Phase-$G$ pair `(a_star, T_star)` achieves `phaseGValue S x` if and only if it
minimizes `phaseGCost S x t` over `admPhaseGSet S x t`. -/
theorem phaseGCost_eq_phaseGValue_iff_isMinOn {S : TrafficSignal} {x : StateVec} {t : ℝ}
    {a_star : ℝ → ℝ} {T_star : ℝ} (hadm : IsAdmissiblePhaseG S t x a_star T_star) :
    phaseGCost S x t T_star a_star = phaseGValue S x ↔
      IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost S x t p.2 p.1)
        (admPhaseGSet S x t) (a_star, T_star) := by
  rw [phaseGValue_eq_sInf_at S x t, isMinOn_iff]
  have hbdd : BddBelow {c : ℝ | ∃ a T, IsAdmissiblePhaseG S t x a T ∧ c = phaseGCost S x t T a} :=
    ⟨0, fun _ ⟨a, _, ha, hc⟩ ↦ hc ▸ phaseGCost_nonneg (isAdmissiblePhaseG_iff.mp ha).2.2.1 a⟩
  have hne : {c : ℝ | ∃ a T, IsAdmissiblePhaseG S t x a T ∧ c = phaseGCost S x t T a}.Nonempty :=
    ⟨phaseGCost S x t T_star a_star, a_star, T_star, hadm, rfl⟩
  refine ⟨fun heq p hp ↦ ?_, fun hmin ↦ le_antisymm
    (le_csInf hne fun _ h ↦ by
      rcases h with ⟨a, T, ha, rfl⟩; exact hmin (a, T) (mem_admPhaseGSet_iff.mpr ha))
    (csInf_le hbdd ⟨a_star, T_star, hadm, rfl⟩)⟩
  dsimp only; rw [heq]; exact csInf_le hbdd ⟨p.1, p.2, mem_admPhaseGSet_iff.mp hp, rfl⟩

private lemma isMinOn_weightedObj_constituents_of_phaseGOptimal {S : TrafficSignal} {x : StateVec}
    {t gamma : ℝ} (hgamma : gamma ≠ 0) {a_star : ℝ → ℝ} {T_star : ℝ}
    (hadm : IsAdmissiblePhaseG S t x a_star T_star)
    (hmin : IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost S x t p.2 p.1)
      (admPhaseGSet S x t) (a_star, T_star)) :
    IsMinOn (Multiobjective.weightedObj ![S.c1 / gamma, S.c2, S.c3]
      (fun p : (ℝ → ℝ) × ℝ ↦ cumConstituentCost gamma t p.2 p.1))
      (admPhaseGSet S x t) (a_star, T_star) := by
  rcases isAdmissiblePhaseG_iff.mp hadm with ⟨hm_star, hmem_star, _⟩
  rw [isMinOn_iff] at hmin ⊢
  intro p hp
  rcases isAdmissiblePhaseG_iff.mp (mem_admPhaseGSet_iff.mp hp) with ⟨hm_p, hmem_p, _⟩
  have e1 := phaseGCost_eq_weightedObj_constituents S x t T_star hgamma hm_star hmem_star
  have e2 := phaseGCost_eq_weightedObj_constituents S x t p.2 hgamma hm_p hmem_p
  have hle := hmin p hp
  dsimp only at hle ⊢; rwa [← e1, ← e2]

/-- Full three-criterion Pareto efficiency of any Phase-$G$ $K$-optimal trajectory when
$\gamma, c_1, c_2, c_3 > 0$. -/
theorem isEfficient_cumConstituentCost_of_phaseGOptimal {S : TrafficSignal} {x : StateVec}
    {t gamma : ℝ} (hgamma : 0 < gamma) (hc1 : 0 < S.c1) (hc2 : 0 < S.c2) (hc3 : 0 < S.c3)
    {a_star : ℝ → ℝ} {T_star : ℝ} (hadm : IsAdmissiblePhaseG S t x a_star T_star)
    (hmin : IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost S x t p.2 p.1)
      (admPhaseGSet S x t) (a_star, T_star)) :
    Multiobjective.IsEfficient (admPhaseGSet S x t)
      (fun p ↦ cumConstituentCost gamma t p.2 p.1) (a_star, T_star) :=
  Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![S.c1 / gamma, S.c2, S.c3])
    (mem_admPhaseGSet_iff.mpr hadm)
    (fun i ↦ by fin_cases i <;> [exact div_pos hc1 hgamma; exact hc2; exact hc3])
    (isMinOn_weightedObj_constituents_of_phaseGOptimal hgamma.ne' hadm hmin)

/-- Weak three-criterion Pareto efficiency of any Phase-$G$ $K$-optimal trajectory when
$\gamma > 0$ and at least one weight $c_i$ is strictly positive. -/
theorem isWeaklyEfficient_cumConstituentCost_of_phaseGOptimal {S : TrafficSignal} {x : StateVec}
    {t gamma : ℝ} (hgamma : 0 < gamma) (hc_pos : 0 < S.c1 ∨ 0 < S.c2 ∨ 0 < S.c3)
    {a_star : ℝ → ℝ} {T_star : ℝ} (hadm : IsAdmissiblePhaseG S t x a_star T_star)
    (hmin : IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost S x t p.2 p.1)
      (admPhaseGSet S x t) (a_star, T_star)) :
    Multiobjective.IsWeaklyEfficient (admPhaseGSet S x t)
      (fun p ↦ cumConstituentCost gamma t p.2 p.1) (a_star, T_star) :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj (w := ![S.c1 / gamma, S.c2, S.c3])
    (mem_admPhaseGSet_iff.mpr hadm)
    (fun i ↦ by fin_cases i <;> [exact div_nonneg S.c1_nonneg hgamma.le; exact S.c2_nonneg;
      exact S.c3_nonneg])
    (by rcases hc_pos with h1 | h2 | h3; exacts [⟨0, div_pos h1 hgamma⟩, ⟨1, h2⟩, ⟨2, h3⟩])
    (isMinOn_weightedObj_constituents_of_phaseGOptimal hgamma.ne' hadm hmin)

/-- **$\mathcal{J}_3$-Constrained Fuel–Discomfort Pareto Efficiency (`numerics.tex:154–157`)**:
if $\gamma > 0$, $c_1 > 0$, $c_2 > 0$, and `(a_star, T_star)` minimizes `phaseGCost` over
`admTd S x t Td` with $\mathcal{J}_3(T^*) = T^\dagger$, then `(a_star, T_star)` is Pareto efficient
(`Multiobjective.IsEfficient`) for $(\mathcal{J}_1, \mathcal{J}_2)$ on `admTd S x t Td`. -/
theorem isEfficient_fuelComfort_of_constrained_min {S : TrafficSignal} {x : StateVec}
    {t Td gamma : ℝ} (hgamma : 0 < gamma) (hc1 : 0 < S.c1) (hc2 : 0 < S.c2)
    {a_star : ℝ → ℝ} {T_star : ℝ} (hmem_star : (a_star, T_star) ∈ admTd S x t Td)
    (htime_eq : cumTimeCost t T_star = Td)
    (hmin : IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost S x t p.2 p.1)
      (admTd S x t Td) (a_star, T_star)) :
    Multiobjective.IsEfficient (admTd S x t Td)
      (fun p ↦ fuelComfortPair gamma t p.2 p.1) (a_star, T_star) := by
  rw [Multiobjective.isEfficient_iff_eq_of_le]
  refine ⟨hmem_star, fun p hp hle ↦ ?_⟩
  rcases mem_admTd_iff.mp hmem_star with ⟨hadm_star, _⟩
  rcases mem_admTd_iff.mp hp with ⟨hadm_p, htime_p⟩
  rcases isAdmissiblePhaseG_iff.mp hadm_star with ⟨hm_star, hctrl_star, _⟩
  rcases isAdmissiblePhaseG_iff.mp hadm_p with ⟨hm_p, hctrl_p, _⟩
  have h1_le : cumFuelCost gamma t p.2 p.1 ≤ cumFuelCost gamma t T_star a_star := by
    simpa using hle 0
  have h2_le : cumComfortCost t p.2 p.1 ≤ cumComfortCost t T_star a_star := by simpa using hle 1
  have h3_le : S.c3 * cumTimeCost t p.2 ≤ S.c3 * cumTimeCost t T_star :=
    mul_le_mul_of_nonneg_left (htime_eq ▸ htime_p) S.c3_nonneg
  have hw1 : 0 < S.c1 / gamma := div_pos hc1 hgamma
  have heq_star := phaseGCost_eq_weighted_cumCosts_of_mem_controlSet S x t T_star hgamma.ne'
    hm_star hctrl_star
  have heq_p := phaseGCost_eq_weighted_cumCosts_of_mem_controlSet S x t p.2 hgamma.ne' hm_p hctrl_p
  have hcost_ge : phaseGCost S x t T_star a_star ≤ phaseGCost S x t p.2 p.1 :=
    isMinOn_iff.mp hmin p hp
  have h1_eq : cumFuelCost gamma t p.2 p.1 = cumFuelCost gamma t T_star a_star := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne h1_le hne) hw1,
      mul_le_mul_of_nonneg_left h2_le hc2.le]
  have h2_eq : cumComfortCost t p.2 p.1 = cumComfortCost t T_star a_star := by
    by_contra hne
    linarith [mul_le_mul_of_nonneg_left h1_le hw1.le,
      mul_lt_mul_of_pos_left (lt_of_le_of_ne h2_le hne) hc2]
  ext i; fin_cases i
  · simpa only [Fin.zero_eta, fuelComfortPair_zero] using h1_eq
  · simpa only [Fin.mk_one, fuelComfortPair_one] using h2_eq

/-- **HJB Scalarization to $\mathcal{J}_3$-Constrained Pareto Front (`numerics.tex:155–157`)**:
any unconstrained Phase-$G$ $K$-optimal trajectory `(a_star, T_star)` with $\gamma, c_1, c_2 > 0$
and $\mathcal{J}_3(T^*) = T^\dagger$ lies on the $\mathcal{J}_3$-constrained Pareto front of
`admTd S x t Td`. -/
theorem isEfficient_fuelComfort_of_phaseGOptimal {S : TrafficSignal} {x : StateVec}
    {t Td gamma : ℝ} (hgamma : 0 < gamma) (hc1 : 0 < S.c1) (hc2 : 0 < S.c2)
    {a_star : ℝ → ℝ} {T_star : ℝ} (hadm : IsAdmissiblePhaseG S t x a_star T_star)
    (htime_eq : cumTimeCost t T_star = Td)
    (hmin : IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost S x t p.2 p.1)
      (admPhaseGSet S x t) (a_star, T_star)) :
    Multiobjective.IsEfficient (admTd S x t Td)
      (fun p ↦ fuelComfortPair gamma t p.2 p.1) (a_star, T_star) :=
  isEfficient_fuelComfort_of_constrained_min hgamma hc1 hc2
    (mem_admTd_iff.mpr ⟨hadm, htime_eq.le⟩) htime_eq
    (hmin.of_subset (admTd_subset_admPhaseGSet S x t Td))

/-- Value-function form of `isEfficient_fuelComfort_of_phaseGOptimal`: any admissible Phase-$G$
trajectory achieving `phaseGCost S x t T_star a_star = phaseGValue S x` with $\gamma, c_1, c_2 > 0$
and $\mathcal{J}_3 = T^\dagger$ is Pareto efficient on `admTd S x t Td`. -/
theorem isEfficient_fuelComfort_of_eq_phaseGValue {S : TrafficSignal} {x : StateVec}
    {t Td gamma : ℝ} (hgamma : 0 < gamma) (hc1 : 0 < S.c1) (hc2 : 0 < S.c2)
    {a_star : ℝ → ℝ} {T_star : ℝ} (hadm : IsAdmissiblePhaseG S t x a_star T_star)
    (htime_eq : cumTimeCost t T_star = Td)
    (hval : phaseGCost S x t T_star a_star = phaseGValue S x) :
    Multiobjective.IsEfficient (admTd S x t Td)
      (fun p ↦ fuelComfortPair gamma t p.2 p.1) (a_star, T_star) :=
  isEfficient_fuelComfort_of_phaseGOptimal hgamma hc1 hc2 hadm htime_eq
    ((phaseGCost_eq_phaseGValue_iff_isMinOn hadm).mp hval)

/-- Weak $\mathcal{J}_3$-constrained Pareto efficiency on `admTd S x t Td` under extreme weights
($c_1 > 0 \lor c_2 > 0$). -/
theorem isWeaklyEfficient_fuelComfort_of_constrained_min {S : TrafficSignal} {x : StateVec}
    {t Td gamma : ℝ} (hgamma : 0 < gamma) (hc_pos : 0 < S.c1 ∨ 0 < S.c2)
    {a_star : ℝ → ℝ} {T_star : ℝ} (hmem_star : (a_star, T_star) ∈ admTd S x t Td)
    (htime_eq : cumTimeCost t T_star = Td)
    (hmin : IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost S x t p.2 p.1)
      (admTd S x t Td) (a_star, T_star)) :
    Multiobjective.IsWeaklyEfficient (admTd S x t Td)
      (fun p ↦ fuelComfortPair gamma t p.2 p.1) (a_star, T_star) := by
  rw [Multiobjective.isWeaklyEfficient_iff]
  refine ⟨hmem_star, fun p hp hdom ↦ ?_⟩
  rcases mem_admTd_iff.mp hmem_star with ⟨hadm_star, _⟩
  rcases mem_admTd_iff.mp hp with ⟨hadm_p, htime_p⟩
  rcases isAdmissiblePhaseG_iff.mp hadm_star with ⟨hm_star, hctrl_star, _⟩
  rcases isAdmissiblePhaseG_iff.mp hadm_p with ⟨hm_p, hctrl_p, _⟩
  rw [Multiobjective.stronglyDominates_fin_two] at hdom
  rcases hdom with ⟨h1_lt, h2_lt⟩
  simp only [fuelComfortPair_zero, fuelComfortPair_one] at h1_lt h2_lt
  have h3_le : S.c3 * cumTimeCost t p.2 ≤ S.c3 * cumTimeCost t T_star :=
    mul_le_mul_of_nonneg_left (htime_eq ▸ htime_p) S.c3_nonneg
  have heq_star := phaseGCost_eq_weighted_cumCosts_of_mem_controlSet S x t T_star hgamma.ne'
    hm_star hctrl_star
  have heq_p := phaseGCost_eq_weighted_cumCosts_of_mem_controlSet S x t p.2 hgamma.ne' hm_p hctrl_p
  have hcost_ge : phaseGCost S x t T_star a_star ≤ phaseGCost S x t p.2 p.1 :=
    isMinOn_iff.mp hmin p hp
  rcases hc_pos with hc1 | hc2
  · linarith [mul_lt_mul_of_pos_left h1_lt (div_pos hc1 hgamma),
      mul_le_mul_of_nonneg_left h2_lt.le S.c2_nonneg]
  · linarith [mul_le_mul_of_nonneg_left h1_lt.le (div_nonneg S.c1_nonneg hgamma.le),
      mul_lt_mul_of_pos_left h2_lt hc2]

/-- Unconstrained HJB specialization of `isWeaklyEfficient_fuelComfort_of_constrained_min`. -/
theorem isWeaklyEfficient_fuelComfort_of_phaseGOptimal {S : TrafficSignal} {x : StateVec}
    {t Td gamma : ℝ} (hgamma : 0 < gamma) (hc_pos : 0 < S.c1 ∨ 0 < S.c2)
    {a_star : ℝ → ℝ} {T_star : ℝ} (hadm : IsAdmissiblePhaseG S t x a_star T_star)
    (htime_eq : cumTimeCost t T_star = Td)
    (hmin : IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost S x t p.2 p.1)
      (admPhaseGSet S x t) (a_star, T_star)) :
    Multiobjective.IsWeaklyEfficient (admTd S x t Td)
      (fun p ↦ fuelComfortPair gamma t p.2 p.1) (a_star, T_star) :=
  isWeaklyEfficient_fuelComfort_of_constrained_min hgamma hc_pos
    (mem_admTd_iff.mpr ⟨hadm, htime_eq.le⟩) htime_eq
    (hmin.of_subset (admTd_subset_admPhaseGSet S x t Td))

/-- Non-vacuous `benchmarkSignal` instantiation at the speed limit $\bar{v} = 20.12$: for every
$d \in [-100, 100]$, $c_1, c_2 > 0$, $c_3 \ge 0$, and $\gamma > 0$, coasting $a \equiv 0$ achieves
`phaseGValue` (`phaseGValue_at_vBar`) and is $\mathcal{J}_3$-constrained Pareto efficient on
`admTd`. -/
theorem isEfficient_benchmarkSignal_at_vBar {c1 c2 c3 gamma d : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 ≤ c3) (hgamma : 0 < gamma)
    (hd : d ∈ Set.Icc (-100 : ℝ) 100) :
    let S := benchmarkSignal c1 c2 c3 hc1.le hc2.le hc3
    let T_star := (d - (-100)) / (2012 / 100)
    Multiobjective.IsEfficient (admTd S (stateVec d (2012 / 100)) 0 T_star)
      (fun p ↦ fuelComfortPair gamma 0 p.2 p.1) (fun _ ↦ 0, T_star) := by
  intro S T_star
  have hv_pos : (0 : ℝ) < 2012 / 100 := by norm_num
  have hmul_T : (2012 / 100 : ℝ) * T_star = d - (-100) := by
    dsimp [T_star]; field_simp [hv_pos.ne']
  have hadm : IsAdmissiblePhaseG S 0 (stateVec d (2012 / 100)) (fun _ ↦ 0) T_star := by
    rw [isAdmissiblePhaseG_iff]
    refine ⟨measurable_const, fun _ ↦ zero_mem_controlSet S,
      div_nonneg (sub_nonneg.mpr hd.1) hv_pos.le, fun r hr ↦ ?_, ?_, fun r hr ↦ ?_⟩
    · rw [odeTraj_const, mem_spatialDomain_iff, dCoord_stateVec, vCoord_stateVec]
      simp only [S, benchmarkSignal_dStar, benchmarkSignal_dBar, benchmarkSignal_vBar]
      have h1 : 0 ≤ (2012 / 100 : ℝ) * (r - 0) := mul_nonneg hv_pos.le (sub_nonneg.mpr hr.1)
      have h2 : (2012 / 100 : ℝ) * (r - 0) ≤ d - (-100) :=
        (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hv_pos.le).trans_eq hmul_T
      exact ⟨⟨by linarith, by linarith [hd.2]⟩, ⟨by norm_num, by norm_num⟩⟩
    · rw [odeTraj_const, dCoord_stateVec]
      simp only [S, benchmarkSignal_dStar]; linarith [hmul_T]
    · rw [odeTraj_const, dCoord_stateVec]
      simp only [S, benchmarkSignal_dStar]
      linarith [(mul_lt_mul_of_pos_left (by linarith [hr.2] : r - 0 < T_star) hv_pos).trans_eq
        hmul_T]
  have hval : phaseGCost S (stateVec d (2012 / 100)) 0 T_star (fun _ ↦ 0) =
      phaseGValue S (stateVec d (2012 / 100)) := by
    have hv := phaseGValue_at_vBar (S := S) (d := d) (by simpa [S] using hd)
    simp only [S, benchmarkSignal_vBar, benchmarkSignal_dStar, benchmarkSignal_c3] at hv
    rw [hv, phaseGCost_apply]
    simp only [S, runningCost_apply, benchmarkSignal_c3, max_self, mul_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, T_star]
    ring
  exact isEfficient_fuelComfort_of_eq_phaseGValue hgamma (by simpa [S] using hc1)
    (by simpa [S] using hc2) hadm (by simp [cumTimeCost_apply]) hval

end ParetoEfficiency

/-! ### Pointwise Hamiltonian Minimization and 3-Stage Characteristics (`examples.tex:16–18`) -/

section Characteristics

/-- Canonical Phase-$G$ optimal acceleration $a^*(p_v) = \mathrm{proj}_{[0, \beta]}(-(c_1 + p_v) /
(2 c_2))$ expressed via `Dynamics.quadControlMinimizer`. -/
def phaseGOptAccel (S : TrafficSignal) (pv : ℝ) : ℝ :=
  Dynamics.quadControlMinimizer S.beta_pos.le S.c2 (-(S.c1 + pv))

lemma phaseGOptAccel_def (S : TrafficSignal) (pv : ℝ) :
    phaseGOptAccel S pv = Dynamics.quadControlMinimizer S.beta_pos.le S.c2 (-(S.c1 + pv)) := by
  rw [phaseGOptAccel]
@[simp, grind =] lemma phaseGOptAccel_apply (S : TrafficSignal) (pv : ℝ) :
    phaseGOptAccel S pv = Dynamics.quadControlMinimizer S.beta_pos.le S.c2 (-(S.c1 + pv)) := by
  rw [phaseGOptAccel]

theorem phaseGOptAccel_mem_Icc (S : TrafficSignal) (pv : ℝ) :
    phaseGOptAccel S pv ∈ Set.Icc 0 S.beta := by
  rw [phaseGOptAccel_apply]
  exact Dynamics.quadControlMinimizer_mem_Icc S.beta_pos.le S.c2 (-(S.c1 + pv))

theorem phaseGOptAccel_mem_controlSet (S : TrafficSignal) (pv : ℝ) :
    phaseGOptAccel S pv ∈ controlSet S := by
  have h := phaseGOptAccel_mem_Icc S pv
  exact mem_controlSet_iff.mpr ⟨(neg_nonpos.mpr S.alpha_pos.le).trans h.1, h.2⟩

/-- On $[0, \beta]$, the Phase-$G$ Pontryagin Hamiltonian coincides with
`Dynamics.quadControlObjective S.c2 (-(S.c1 + vCoord p)) (S.c3 - dCoord p * vCoord x) u`. -/
theorem pontryaginHamiltonian_nonneg_eq_quadControlObjective (S : TrafficSignal) (s : ℝ)
    (x p : StateVec) {u : ℝ} (hu : 0 ≤ u) :
    Dynamics.pontryaginHamiltonian (fun _ y w ↦ dynField y w)
        (fun _ y w ↦ runningCost S y w) s x p u =
      Dynamics.quadControlObjective S.c2 (-(S.c1 + vCoord p)) (S.c3 - dCoord p * vCoord x) u := by
  have hp_inner : ⟪p, dynField x u⟫_ℝ = -dCoord p * vCoord x + vCoord p * u := by
    rw [dynField_apply, ← stateVec_eta p, inner_stateVec, dCoord_stateVec, vCoord_stateVec]; ring
  rw [Dynamics.pontryaginHamiltonian_apply, Dynamics.quadControlObjective_apply, runningCost_apply,
    max_eq_left hu, hp_inner]
  ring

/-- **Unique Pointwise Hamiltonian Minimizer on $[0, \beta]$**: when $c_2 > 0$, `a ∈ [0, β]`
minimizes $u \mapsto K(\mathbf{x}, u) + \langle \mathbf{p}, \boldsymbol{f}(\mathbf{x}, u)\rangle$
over $[0, \beta]$ if and only if `a = phaseGOptAccel S (vCoord p)`. -/
theorem unique_minimizer_phaseGHamiltonian_nonneg {S : TrafficSignal} (hc2 : 0 < S.c2)
    (x p : StateVec) {a : ℝ} (ha : a ∈ Set.Icc 0 S.beta) :
    IsMinOn (fun u ↦ runningCost S x u + ⟪p, dynField x u⟫_ℝ) (Set.Icc 0 S.beta) a ↔
      a = phaseGOptAccel S (vCoord p) := by
  have hcongr : ∀ u ∈ Set.Icc 0 S.beta, runningCost S x u + ⟪p, dynField x u⟫_ℝ =
      Dynamics.quadControlObjective S.c2 (-(S.c1 + vCoord p)) (S.c3 - dCoord p * vCoord x) u :=
    fun u hu ↦ pontryaginHamiltonian_nonneg_eq_quadControlObjective S 0 x p hu.1
  have hiff : IsMinOn (fun u ↦ runningCost S x u + ⟪p, dynField x u⟫_ℝ) (Set.Icc 0 S.beta) a ↔
      IsMinOn (Dynamics.quadControlObjective S.c2 (-(S.c1 + vCoord p))
        (S.c3 - dCoord p * vCoord x)) (Set.Icc 0 S.beta) a := by
    rw [isMinOn_iff, isMinOn_iff]
    exact ⟨fun h u hu ↦ by rw [← hcongr a ha, ← hcongr u hu]; exact h u hu,
      fun h u hu ↦ by rw [hcongr a ha, hcongr u hu]; exact h u hu⟩
  rw [hiff, Dynamics.isMinOn_quadControlObjective_iff S.beta_pos.le hc2 ha, phaseGOptAccel_apply]

/-- **Strong-Convexity Variational Gap over the Full Control Set $[-\alpha, \beta]$**: whenever
$c_2 > 0$ and $p_v \le 0$, `phaseGOptAccel S (vCoord p)` satisfies the $c_2$-strongly convex
Pontryagin optimality inequality against *every* signed control $u \in [-\alpha, \beta]$, including
braking controls $u < 0$. -/
theorem phaseGHamiltonian_strong_convexity_controlSet {S : TrafficSignal} (hc2 : 0 < S.c2)
    (x p : StateVec) (hpv : vCoord p ≤ 0) {u : ℝ} (hu : u ∈ controlSet S) :
    runningCost S x (phaseGOptAccel S (vCoord p)) + ⟪p, dynField x (phaseGOptAccel S (vCoord p))⟫_ℝ
        + S.c2 * (u - phaseGOptAccel S (vCoord p)) ^ 2 ≤
      runningCost S x u + ⟪p, dynField x u⟫_ℝ := by
  let aStar := phaseGOptAccel S (vCoord p)
  have haStar_Icc : aStar ∈ Set.Icc 0 S.beta := phaseGOptAccel_mem_Icc S (vCoord p)
  have hp_inner : ∀ w, ⟪p, dynField x w⟫_ℝ = -dCoord p * vCoord x + vCoord p * w := fun w ↦ by
    rw [dynField_apply, ← stateVec_eta p, inner_stateVec, dCoord_stateVec, vCoord_stateVec]; ring
  rcases le_or_gt 0 u with hu_nn | hu_neg
  · have hu_Icc : u ∈ Set.Icc 0 S.beta := ⟨hu_nn, (mem_controlSet_iff.mp hu).2⟩
    have hgap := Dynamics.quadControlObjective_minimizer_add_sq_le S.beta_pos.le hc2 hu_Icc
      (a := -(S.c1 + vCoord p)) (c := S.c3 - dCoord p * vCoord x)
    have h1 := pontryaginHamiltonian_nonneg_eq_quadControlObjective S 0 x p haStar_Icc.1
    have h2 := pontryaginHamiltonian_nonneg_eq_quadControlObjective S 0 x p hu_nn
    simp only [Dynamics.pontryaginHamiltonian_apply, Dynamics.quadControlObjective_apply]
      at hgap h1 h2
    dsimp [aStar] at h1; rw [phaseGOptAccel_apply] at h1 ⊢; linarith
  · have hexpand : (runningCost S x u + ⟪p, dynField x u⟫_ℝ) -
        (runningCost S x aStar + ⟪p, dynField x aStar⟫_ℝ + S.c2 * (u - aStar) ^ 2) =
        u * (vCoord p + 2 * S.c2 * aStar) - aStar * (S.c1 + 2 * S.c2 * aStar + vCoord p) := by
      rw [runningCost_apply, runningCost_apply, max_eq_right hu_neg.le, max_eq_left haStar_Icc.1,
        hp_inner u, hp_inner aStar]; ring
    change runningCost S x aStar + ⟪p, dynField x aStar⟫_ℝ + S.c2 * (u - aStar) ^ 2 ≤
      runningCost S x u + ⟪p, dynField x u⟫_ℝ
    rcases le_or_gt 0 (S.c1 + vCoord p) with hsum | hsum
    · have ha0 : aStar = 0 := by
        dsimp [aStar]; rw [phaseGOptAccel_apply]
        exact Dynamics.quadControlMinimizer_eq_left_of_le S.beta_pos.le hc2 (by linarith)
      rw [ha0] at hexpand ⊢; linarith [mul_nonneg_of_nonpos_of_nonpos hu_neg.le hpv]
    · have ha_ub : aStar ≤ -(S.c1 + vCoord p) / (2 * S.c2) := by
        dsimp [aStar]
        rw [phaseGOptAccel_apply, Dynamics.quadControlMinimizer_apply, Set.coe_projIcc]
        exact max_le (div_nonneg (by linarith) (by linarith)) (min_le_right _ _)
      have h2c2 : 2 * S.c2 * aStar ≤ -(S.c1 + vCoord p) := by
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * S.c2)).mp ha_ub; linarith
      linarith [mul_nonneg_of_nonpos_of_nonpos hu_neg.le
        (by linarith [S.c1_nonneg] : vCoord p + 2 * S.c2 * aStar ≤ 0),
        mul_nonneg_of_nonpos_of_nonpos (by linarith [haStar_Icc.1] : -aStar ≤ 0)
        (by linarith : S.c1 + 2 * S.c2 * aStar + vCoord p ≤ 0)]

/-- Characteristic acceleration profile $\max(0, \min(\beta, a_0 - m (s - t_0)))$ generated by
projecting an affine decreasing switching function onto $[0, \beta]$ (`examples.tex:16–17`). -/
def characteristicAccel (beta a₀ m t₀ s : ℝ) : ℝ :=
  max 0 (min beta (a₀ - m * (s - t₀)))

lemma characteristicAccel_def (beta a₀ m t₀ s : ℝ) :
    characteristicAccel beta a₀ m t₀ s = max 0 (min beta (a₀ - m * (s - t₀))) := by
  rw [characteristicAccel]
@[simp, grind =] lemma characteristicAccel_apply (beta a₀ m t₀ s : ℝ) :
    characteristicAccel beta a₀ m t₀ s = max 0 (min beta (a₀ - m * (s - t₀))) := by
  rw [characteristicAccel]

theorem continuous_characteristicAccel (beta a₀ m t₀ : ℝ) :
    Continuous (characteristicAccel beta a₀ m t₀) := by
  rw [show characteristicAccel beta a₀ m t₀ =
      fun s ↦ max 0 (min beta (a₀ - m * (s - t₀))) from funext (characteristicAccel_def _ _ _ _)]
  fun_prop

theorem measurable_characteristicAccel (beta a₀ m t₀ : ℝ) :
    Measurable (characteristicAccel beta a₀ m t₀) :=
  (continuous_characteristicAccel beta a₀ m t₀).measurable

theorem characteristicAccel_mem_Icc {beta : ℝ} (hbeta : 0 ≤ beta) (a₀ m t₀ s : ℝ) :
    characteristicAccel beta a₀ m t₀ s ∈ Set.Icc 0 beta := by
  rw [characteristicAccel_apply]; exact ⟨le_max_left _ _, max_le hbeta (min_le_left _ _)⟩

theorem antitone_characteristicAccel (beta a₀ : ℝ) {m : ℝ} (hm : 0 ≤ m) (t₀ : ℝ) :
    Antitone (characteristicAccel beta a₀ m t₀) := fun s₁ s₂ hs ↦ by
  simp only [characteristicAccel_apply]
  exact max_le_max_left 0 (min_le_min_left beta
    (by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hs t₀) hm]))

/-- Evaluating `phaseGOptAccel` along an affine velocity costate $p_v(s) = p_{v,0} + p_d (s - t_0)$
yields `characteristicAccel`. -/
theorem phaseGOptAccel_affine_eq_characteristicAccel {S : TrafficSignal} (hc2 : 0 < S.c2)
    (pv₀ pd t₀ s : ℝ) :
    phaseGOptAccel S (pv₀ + pd * (s - t₀)) =
      characteristicAccel S.beta (-(S.c1 + pv₀) / (2 * S.c2)) (pd / (2 * S.c2)) t₀ s := by
  rw [phaseGOptAccel_apply, Dynamics.quadControlMinimizer_apply, Set.coe_projIcc,
    characteristicAccel_apply]
  congr 2; field_simp [hc2.ne']; ring

/-- **Phase-$G$ Characteristic Costate Evolution (`eqn:hjb_stationary`, `examples.tex:16`)**:
along any continuous costate curve `p : ℝ → StateVec` satisfying the stationary HJB / Pontryagin
adjoint ODE $\dot{p}_d = 0$ and $\dot{p}_v = p_d$ on $(t_0, T)$, $p_d$ is constant and $p_v$ grows
affinely with slope $p_d(t_0)$. -/
theorem characteristic_costate_ode_solution {t₀ T : ℝ} {p : ℝ → StateVec}
    (hp_cont : ContinuousOn p (Set.Icc t₀ T))
    (hpd_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt (fun u ↦ dCoord (p u)) 0 s)
    (hpv_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt (fun u ↦ vCoord (p u)) (dCoord (p s)) s) :
    ∀ s ∈ Set.Icc t₀ T,
      dCoord (p s) = dCoord (p t₀) ∧
      vCoord (p s) = vCoord (p t₀) + dCoord (p t₀) * (s - t₀) := by
  have hpd_const : ∀ s ∈ Set.Icc t₀ T, dCoord (p s) = dCoord (p t₀) := fun s hs ↦ by
    have hc := (continuous_dCoord.comp_continuousOn hp_cont).mono (Set.Icc_subset_Icc_right hs.2)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc
      (fun u hu ↦ hpd_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_zero, Function.comp_apply] at hint; linarith
  intro s hs; refine ⟨hpd_const s hs, ?_⟩
  have hc := (continuous_vCoord.comp_continuousOn hp_cont).mono (Set.Icc_subset_Icc_right hs.2)
  have hd : ∀ u ∈ Set.Ioo t₀ s, HasDerivAt (fun w ↦ vCoord (p w)) (dCoord (p t₀)) u := fun u hu ↦ by
    have h1 := hpv_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩
    rwa [hpd_const u ⟨hu.1.le, hu.2.le.trans hs.2⟩] at h1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc hd
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, Function.comp_apply] at hint
  linarith [mul_comm (s - t₀) (dCoord (p t₀))]

/-- **Global Three-Stage Switching Formula for `0 < m` (`examples.tex:16–17`)**: when $\beta > 0$
and $m > 0$, the exact switching instants $t_1 = t_0 + (a_0 - \beta)/m < t_2 = t_0 + a_0/m$
partition $\mathbb{R}$ into Stage (1) $a = \beta$ on $(-\infty, t_1]$, Stage (2) linearly
decreasing acceleration $m (t_2 - s)$ on $[t_1, t_2]$, and Stage (3) coasting $a = 0$ on
$[t_2, \infty)$. -/
theorem characteristicAccel_three_stages_of_pos {beta : ℝ} (hbeta : 0 < beta) (a₀ : ℝ)
    {m : ℝ} (hm : 0 < m) (t₀ : ℝ) :
    let t₁ := t₀ + (a₀ - beta) / m
    let t₂ := t₀ + a₀ / m
    t₁ < t₂ ∧
      (∀ s ≤ t₁, characteristicAccel beta a₀ m t₀ s = beta) ∧
      (∀ s ∈ Set.Icc t₁ t₂,
        characteristicAccel beta a₀ m t₀ s = a₀ - m * (s - t₀) ∧
          a₀ - m * (s - t₀) = m * (t₂ - s)) ∧
      (∀ s, t₂ ≤ s → characteristicAccel beta a₀ m t₀ s = 0) := by
  intro t₁ t₂
  have ht₁₂ : t₁ < t₂ := by
    dsimp [t₁, t₂]; linarith [(div_lt_div_iff_of_pos_right hm).mpr (by linarith : a₀ - beta < a₀)]
  refine ⟨ht₁₂, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [characteristicAccel_apply]
    have hst : s - t₀ ≤ (a₀ - beta) / m := by dsimp [t₁] at hs; linarith
    have hm_le := (le_div_iff₀ hm).mp hst
    rw [min_eq_left (by linarith), max_eq_right hbeta.le]
  · have hlo : (a₀ - beta) / m ≤ s - t₀ := by dsimp [t₁] at hs; linarith [hs.1]
    have hhi : s - t₀ ≤ a₀ / m := by dsimp [t₂] at hs; linarith [hs.2]
    have hm_lo := (div_le_iff₀ hm).mp hlo
    have hm_hi := (le_div_iff₀ hm).mp hhi
    refine ⟨?_, by dsimp [t₂]; field_simp [hm.ne']; ring⟩
    rw [characteristicAccel_apply, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [characteristicAccel_apply]
    have hhi : a₀ / m ≤ s - t₀ := by dsimp [t₂] at hs; linarith
    have hm_hi := (div_le_iff₀ hm).mp hhi
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- **Clamped Three-Stage Partition of `[t₀, T]` (`examples.tex:16–17`)**: for any $\beta > 0$,
$m \ge 0$, and $t_0 \le T$, there exist clamped switching instants $t_0 \le \tau_1 \le \tau_2 \le T$
such that every active stage holds on its entire closed subinterval:
(1) $t_0 < \tau_1 \implies a \equiv \beta$ on $[t_0, \tau_1]$,
(2) $\tau_1 < \tau_2 \implies a(s) = a_0 - m(s - t_0)$ on $[\tau_1, \tau_2]$, and
(3) $\tau_2 < T \implies a \equiv 0$ on $[\tau_2, T]$ (including at $\tau_2$). -/
theorem characteristicAccel_three_stages {beta : ℝ} (hbeta : 0 < beta) (a₀ : ℝ) {m : ℝ}
    (hm : 0 ≤ m) {t₀ T : ℝ} (ht₀T : t₀ ≤ T) :
    ∃ τ₁ τ₂ : ℝ, t₀ ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ T ∧
      (t₀ < τ₁ → ∀ s ∈ Set.Icc t₀ τ₁, characteristicAccel beta a₀ m t₀ s = beta) ∧
      (τ₁ < τ₂ → ∀ s ∈ Set.Icc τ₁ τ₂, characteristicAccel beta a₀ m t₀ s = a₀ - m * (s - t₀)) ∧
      (τ₂ < T → ∀ s ∈ Set.Icc τ₂ T, characteristicAccel beta a₀ m t₀ s = 0) := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · by_cases ha_hi : beta ≤ a₀
    · refine ⟨T, T, ht₀T, le_rfl, le_rfl, fun _ s _ ↦ ?_, fun h ↦ absurd h (lt_irrefl T),
        fun h ↦ absurd h (lt_irrefl T)⟩
      rw [characteristicAccel_apply]; simp [min_eq_left ha_hi, max_eq_right hbeta.le]
    · push Not at ha_hi
      by_cases ha_lo : 0 < a₀
      · refine ⟨t₀, T, le_rfl, ht₀T, le_rfl, fun h ↦ absurd h (lt_irrefl t₀), fun _ s _ ↦ ?_,
          fun h ↦ absurd h (lt_irrefl T)⟩
        rw [characteristicAccel_apply]; simp [min_eq_right ha_hi.le, max_eq_right ha_lo.le]
      · push Not at ha_lo
        refine ⟨t₀, t₀, le_rfl, le_rfl, ht₀T, fun h ↦ absurd h (lt_irrefl t₀),
          fun h ↦ absurd h (lt_irrefl t₀), fun _ s _ ↦ ?_⟩
        rw [characteristicAccel_apply]; simpa using max_eq_left ((min_le_right _ _).trans ha_lo)
  · obtain ⟨ht₁₂, h1, h2, h3⟩ := characteristicAccel_three_stages_of_pos hbeta a₀ hm_pos t₀
    let t₁ := t₀ + (a₀ - beta) / m
    let t₂ := t₀ + a₀ / m
    let τ₁ := max t₀ (min T t₁)
    let τ₂ := max t₀ (min T t₂)
    refine ⟨τ₁, τ₂, le_max_left _ _, max_le_max_left t₀ (min_le_min_left T ht₁₂.le),
      max_le ht₀T (min_le_left _ _), fun hgt s hs ↦ ?_, fun hlt s hs ↦ ?_, fun hltT s hs ↦ ?_⟩
    · have ht₀_le_t₁ : t₀ ≤ t₁ := by
        by_contra h; linarith [max_le le_rfl ((min_le_right T t₁).trans (not_le.mp h).le)]
      exact h1 s (hs.2.trans (max_le ht₀_le_t₁ (min_le_right T t₁)))
    · have ht₀_le_t₂ : t₀ ≤ t₂ := by
        by_contra h
        linarith [le_max_left t₀ (min T t₁),
          max_le le_rfl ((min_le_right T t₂).trans (not_le.mp h).le)]
      have ht₁_le_τ₁ : t₁ ≤ τ₁ := by
        by_contra h
        have hT : T ≤ t₁ := by
          by_contra hT; linarith [(le_min (not_le.mp hT).le le_rfl).trans (le_max_right t₀ _)]
        have hτ₁_T : τ₁ = T := by dsimp [τ₁]; rw [min_eq_left hT, max_eq_right ht₀T]
        linarith [max_le ht₀T (min_le_left T t₂) (a := t₀)]
      exact (h2 s ⟨ht₁_le_τ₁.trans hs.1, hs.2.trans (max_le ht₀_le_t₂ (min_le_right T t₂))⟩).1
    · have ht₂_le_T : t₂ ≤ T := by
        by_contra h
        exact hltT.ne (by dsimp [τ₂]; rw [min_eq_left (not_le.mp h).le, max_eq_right ht₀T])
      exact h3 s (((min_eq_right ht₂_le_T).symm.le.trans (le_max_right t₀ _)).trans hs.1)

/-- **Method-of-Characteristics Three-Stage Theorem for Stationary Phase-$G$ HJB
(`eqn:hjb_stationary`, `examples.tex:16–17`)**: along any continuous costate curve `p` solving the
Phase-$G$ characteristic ODE ($\dot{p}_d = 0$, $\dot{p}_v = p_d$) with $c_2 > 0$ and
$p_d(t_0) \ge 0$, the unique $[0, \beta]$-Hamiltonian-minimizing control `s ↦ phaseGOptAccel S
(vCoord (p s))` coincides on $[t_0, T]$ with `characteristicAccel` and decomposes into at most the
three stages (1) $a = \beta$, (2) linearly decreasing acceleration to $0$, and (3) coasting
$a = 0$. -/
theorem hjb_characteristic_control_three_stages {S : TrafficSignal} (hc2 : 0 < S.c2)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {p : ℝ → StateVec}
    (hp_cont : ContinuousOn p (Set.Icc t₀ T)) (hpd_nn : 0 ≤ dCoord (p t₀))
    (hpd_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt (fun u ↦ dCoord (p u)) 0 s)
    (hpv_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt (fun u ↦ vCoord (p u)) (dCoord (p s)) s) :
    let a₀ := -(S.c1 + vCoord (p t₀)) / (2 * S.c2)
    let m := dCoord (p t₀) / (2 * S.c2)
    (∀ s ∈ Set.Icc t₀ T,
      phaseGOptAccel S (vCoord (p s)) = characteristicAccel S.beta a₀ m t₀ s) ∧
    ∃ τ₁ τ₂ : ℝ, t₀ ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ T ∧
      (t₀ < τ₁ → ∀ s ∈ Set.Icc t₀ τ₁, phaseGOptAccel S (vCoord (p s)) = S.beta) ∧
      (τ₁ < τ₂ → ∀ s ∈ Set.Icc τ₁ τ₂,
        phaseGOptAccel S (vCoord (p s)) = a₀ - m * (s - t₀)) ∧
      (τ₂ < T → ∀ s ∈ Set.Icc τ₂ T, phaseGOptAccel S (vCoord (p s)) = 0) := by
  intro a₀ m
  have hsol := characteristic_costate_ode_solution hp_cont hpd_deriv hpv_deriv
  have heq : ∀ s ∈ Set.Icc t₀ T,
      phaseGOptAccel S (vCoord (p s)) = characteristicAccel S.beta a₀ m t₀ s := fun s hs ↦ by
    rw [(hsol s hs).2, phaseGOptAccel_affine_eq_characteristicAccel hc2]
  obtain ⟨τ₁, τ₂, h1, h2, h3, hs1, hs2, hs3⟩ :=
    characteristicAccel_three_stages S.beta_pos a₀ (m := m) (div_nonneg hpd_nn (by linarith)) ht₀T
  exact ⟨heq, τ₁, τ₂, h1, h2, h3,
    fun hgt s hs ↦ (heq s ⟨hs.1, hs.2.trans (h2.trans h3)⟩).trans (hs1 hgt s hs),
    fun hlt s hs ↦ (heq s ⟨h1.trans hs.1, hs.2.trans h3⟩).trans (hs2 hlt s hs),
    fun hltT s hs ↦ (heq s ⟨(h1.trans h2).trans hs.1, hs.2⟩).trans (hs3 hltT s hs)⟩

end Characteristics

/-! ### Global Optimality, Uniqueness, and Example 1 Instantiations (`examples.tex:16–32`) -/

section OptimalityAndExamples

/-- Canonical fixed-horizon Phase-$G$ characteristic control
$a^*(s) = \mathrm{proj}_{[0, \beta]}((p_d (T - s) - c_1) / (2 c_2))$ associated with costate
$p(s) = (p_d, -p_d (T - s))$ satisfying terminal velocity transversality $p_v(T) = 0$. -/
def characteristicControl (S : TrafficSignal) (pd T s : ℝ) : ℝ :=
  phaseGOptAccel S (-pd * (T - s))

lemma characteristicControl_def (S : TrafficSignal) (pd T s : ℝ) :
    characteristicControl S pd T s = phaseGOptAccel S (-pd * (T - s)) := by
  rw [characteristicControl]
@[simp, grind =] lemma characteristicControl_apply (S : TrafficSignal) (pd T s : ℝ) :
    characteristicControl S pd T s = phaseGOptAccel S (-pd * (T - s)) := by
  rw [characteristicControl]

/-- `characteristicControl` is an instance of `characteristicAccel` at any reference time $t_0$. -/
theorem characteristicControl_eq_characteristicAccel {S : TrafficSignal} (hc2 : 0 < S.c2)
    (pd T t₀ s : ℝ) :
    characteristicControl S pd T s =
      characteristicAccel S.beta ((pd * (T - t₀) - S.c1) / (2 * S.c2))
        (pd / (2 * S.c2)) t₀ s := by
  have hlin : -pd * (T - s) = (-pd * (T - t₀)) + pd * (s - t₀) := by ring
  rw [characteristicControl_apply, hlin, phaseGOptAccel_affine_eq_characteristicAccel hc2]
  congr 2; ring

theorem continuous_characteristicControl (S : TrafficSignal) (pd T : ℝ) :
    Continuous (characteristicControl S pd T) := by
  have hfun : characteristicControl S pd T =
      fun s ↦ (Set.projIcc 0 S.beta S.beta_pos.le
        ((-(S.c1 + -pd * (T - s))) / (2 * S.c2)) : ℝ) := by
    ext s
    rw [characteristicControl_apply, phaseGOptAccel_apply, Dynamics.quadControlMinimizer_apply]
  rw [hfun]; exact continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))

theorem measurable_characteristicControl (S : TrafficSignal) (pd T : ℝ) :
    Measurable (characteristicControl S pd T) :=
  (continuous_characteristicControl S pd T).measurable

theorem characteristicControl_mem_Icc (S : TrafficSignal) (pd T s : ℝ) :
    characteristicControl S pd T s ∈ Set.Icc 0 S.beta := by
  rw [characteristicControl_apply]; exact phaseGOptAccel_mem_Icc S (-pd * (T - s))

theorem characteristicControl_mem_controlSet (S : TrafficSignal) (pd T s : ℝ) :
    characteristicControl S pd T s ∈ controlSet S := by
  rw [characteristicControl_apply]; exact phaseGOptAccel_mem_controlSet S (-pd * (T - s))

private lemma integral_affine_costate_mul_accel {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) (t₀ T d₀ v₀ pd pv₀ : ℝ) :
    let pv : ℝ → ℝ := fun s ↦ pv₀ + pd * (s - t₀)
    IntervalIntegrable (fun s ↦ pv s * a s) volume t₀ T ∧
      (∫ s in t₀..T, pv s * a s) =
        (pd * odePos t₀ d₀ v₀ a T + pv T * odeVel t₀ v₀ a T) - (pd * d₀ + pv₀ * v₀) := by
  intro pv
  let V : ℝ → ℝ := odeVel t₀ v₀ a
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have ha_bdd' : ∀ s, ‖a s‖ ≤ max M 0 := fun s ↦ (ha_bdd s).trans (le_max_left M 0)
  have ha_int : IntervalIntegrable a volume t₀ T :=
    intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' t₀ T
  have hV_Lip : LipschitzWith (Real.toNNReal (max M 0)) V := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [Real.coe_toNNReal _ hM0, Real.dist_eq, Real.dist_eq]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' t₀ r₁)
      (intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' r₁ r₂)
    have hdiff : V r₁ - V r₂ = -(∫ s in r₁..r₂, a s) := by simp only [V, odeVel_def]; linarith
    rw [hdiff, abs_neg]
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := r₁) (b := r₂) (C := max M 0) fun s _ ↦ ha_bdd' s
  have hpv_Lip : LipschitzWith (Real.toNNReal |pd|) pv := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [Real.coe_toNNReal _ (abs_nonneg pd), Real.dist_eq, Real.dist_eq]
    have heq : pv r₁ - pv r₂ = pd * (r₁ - r₂) := by dsimp [pv]; ring
    rw [heq, abs_mul]
  have hV_AC : AbsolutelyContinuousOnInterval V t₀ T :=
    hV_Lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hpv_AC : AbsolutelyContinuousOnInterval pv t₀ T :=
    hpv_Lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hpv_deriv : ∀ s, deriv pv s = pd := fun s ↦ by
    rw [((((hasDerivAt_id' s).sub_const t₀).const_mul pd).const_add pv₀).deriv]; ring
  have hae_V : ∀ᵐ s ∂volume, s ∈ Set.uIcc t₀ T → deriv V s = a s := by
    filter_upwards [ha_int.ae_hasDerivAt_integral] with s hs hmem
    have hd : HasDerivAt V (a s) s := by
      rw [show V = fun x ↦ v₀ + ∫ u in t₀..x, a u from funext (odeVel_def t₀ v₀ a)]
      exact (hs hmem t₀ Set.left_mem_uIcc).const_add v₀
    exact hd.deriv
  have hv_cont : Continuous V := continuous_odeVel_of_bounded ha_meas ha_bdd'
  have hpv_cont : Continuous pv := by dsimp [pv]; fun_prop
  have hint_prod : IntervalIntegrable (fun s ↦ pv s * a s) volume t₀ T := by
    let Bp : ℝ := |pv₀| + |pd| * |T - t₀|
    refine (intervalIntegrable_const (c := Bp * max M 0)).mono_fun'
      (hpv_cont.measurable.mul ha_meas).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_
    have hs_Icc : s ∈ Set.uIcc t₀ T := Set.uIoc_subset_uIcc hs
    have hst : |s - t₀| ≤ |T - t₀| := by
      rcases le_total t₀ T with htr | hrt
      · rw [Set.uIcc_of_le htr] at hs_Icc
        rw [abs_of_nonneg (sub_nonneg.mpr hs_Icc.1), abs_of_nonneg (sub_nonneg.mpr htr)]
        linarith [hs_Icc.2]
      · rw [Set.uIcc_of_ge hrt] at hs_Icc
        rw [abs_of_nonpos (sub_nonpos.mpr hs_Icc.2), abs_of_nonpos (sub_nonpos.mpr hrt)]
        linarith [hs_Icc.1]
    have hp_le : ‖pv s‖ ≤ Bp := by
      rw [Real.norm_eq_abs]
      calc |pv₀ + pd * (s - t₀)| ≤ |pv₀| + |pd * (s - t₀)| := abs_add_le _ _
        _ = |pv₀| + |pd| * |s - t₀| := by rw [abs_mul]
        _ ≤ Bp := by dsimp [Bp]; linarith [mul_le_mul_of_nonneg_left hst (abs_nonneg pd)]
    dsimp only; rw [norm_mul]
    exact mul_le_mul hp_le (ha_bdd' s) (norm_nonneg _) ((norm_nonneg _).trans hp_le)
  refine ⟨hint_prod, ?_⟩
  have hibp := hpv_AC.integral_deriv_mul_eq_sub hV_AC
  have hcongr : (∫ s in t₀..T, deriv pv s * V s + pv s * deriv V s) =
      ∫ s in t₀..T, pd * V s + pv s * a s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_V] with s hs hmem
    rw [hpv_deriv s, hs (Set.uIoc_subset_uIcc hmem)]
  have hint_pdV : IntervalIntegrable (fun s ↦ pd * V s) volume t₀ T :=
    (hv_cont.const_mul pd).intervalIntegrable t₀ T
  rw [hcongr, intervalIntegral.integral_add hint_pdV hint_prod,
    intervalIntegral.integral_const_mul] at hibp
  have hpos_eq : odePos t₀ d₀ v₀ a T = d₀ - ∫ s in t₀..T, V s := odePos_def t₀ d₀ v₀ a T
  dsimp [V, pv] at hibp hpos_eq ⊢
  rw [odeVel_self t₀ v₀ a] at hibp
  simp only [sub_self, mul_zero, add_zero] at hibp
  rw [hpos_eq, mul_sub]
  linarith

private lemma diff_control_bdd {S : TrafficSignal} {a b : ℝ → ℝ}
    (ha : ∀ s, a s ∈ controlSet S) (hb : ∀ s, b s ∈ controlSet S) (s : ℝ) :
    ‖a s - b s‖ ≤ 2 * max S.alpha S.beta := by
  linarith [norm_sub_le (a s) (b s), control_norm_bound ha s, control_norm_bound hb s]

/-- **$L^2$ Strong-Convexity Variational Gap for `characteristicControl`**: if $c_2 > 0$,
$p_d \ge 0$, $t_0 \le T$, and `characteristicControl S pd T` reaches $d^*$ at time $T$, then for
*every* measurable control $a : \mathbb{R} \to [-\alpha, \beta]$,
$p_d (d^* - d(T)) + c_2 \int_{t_0}^T (a(s) - a^*(s))^2\,ds \le \mathcal{J}_G(a) -
\mathcal{J}_G(a^*)$. -/
theorem phaseGCost_sub_characteristicControl_ge {S : TrafficSignal} (hc2 : 0 < S.c2)
    {pd t₀ T : ℝ} (hpd : 0 ≤ pd) (ht₀T : t₀ ≤ T) {x₀ : StateVec}
    (hhit_star : dCoord (odeTraj t₀ x₀ (characteristicControl S pd T) T) = S.dStar)
    {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) :
    pd * (S.dStar - dCoord (odeTraj t₀ x₀ a T)) +
        S.c2 * (∫ s in t₀..T, (a s - characteristicControl S pd T s) ^ 2) ≤
      phaseGCost S x₀ t₀ T a - phaseGCost S x₀ t₀ T (characteristicControl S pd T) := by
  let aStar := characteristicControl S pd T
  have haStar_meas : Measurable aStar := measurable_characteristicControl S pd T
  have haStar_mem : ∀ s, aStar s ∈ controlSet S := characteristicControl_mem_controlSet S pd T
  let pv : ℝ → ℝ := fun s ↦ (-pd * (T - t₀)) + pd * (s - t₀)
  have hpv_eq : ∀ s, pv s = -pd * (T - s) := fun s ↦ by dsimp [pv]; ring
  obtain ⟨hint_pv_a, hibp_a⟩ := integral_affine_costate_mul_accel ha_meas
    (control_norm_bound ha_mem) t₀ T (dCoord x₀) (vCoord x₀) pd (-pd * (T - t₀))
  obtain ⟨hint_pv_star, hibp_star⟩ := integral_affine_costate_mul_accel haStar_meas
    (control_norm_bound haStar_mem) t₀ T (dCoord x₀) (vCoord x₀) pd (-pd * (T - t₀))
  dsimp only at hibp_a hibp_star
  have hpv_T : -pd * (T - t₀) + pd * (T - t₀) = 0 := by ring
  rw [hpv_T, zero_mul, add_zero] at hibp_a hibp_star
  have hd_star : odePos t₀ (dCoord x₀) (vCoord x₀) aStar T = S.dStar := by
    simpa [dCoord_odeTraj] using hhit_star
  rw [hd_star] at hibp_star; rw [← dCoord_odeTraj t₀ x₀ a T] at hibp_a
  have hsq_int : IntervalIntegrable (fun s ↦ S.c2 * (a s - aStar s) ^ 2) volume t₀ T := by
    have hi := intervalIntegrable_comfortRunningCost (ha_meas.sub haStar_meas)
      (diff_control_bdd ha_mem haStar_mem) t₀ T
    simpa [comfortRunningCost_apply] using hi.const_mul S.c2
  have hK_a := intervalIntegrable_runningCost (t := t₀) (x := x₀) ha_meas ha_mem t₀ T
  have hK_star := intervalIntegrable_runningCost (t := t₀) (x := x₀) haStar_meas haStar_mem t₀ T
  have hpt : ∀ s ∈ Set.Icc t₀ T,
      runningCost S (odeTraj t₀ x₀ aStar s) (aStar s) + pv s * aStar s +
          S.c2 * (a s - aStar s) ^ 2 ≤
        runningCost S (odeTraj t₀ x₀ a s) (a s) + pv s * a s := by
    intro s hs
    let p : StateVec := stateVec pd (pv s)
    have hpv_nonpos : vCoord p ≤ 0 := by
      rw [vCoord_stateVec, hpv_eq s]; nlinarith [sub_nonneg.mpr hs.2]
    have hsc := phaseGHamiltonian_strong_convexity_controlSet hc2 (stateVec 0 0) p hpv_nonpos
      (ha_mem s)
    have hinner : ∀ w, ⟪p, dynField (stateVec 0 0) w⟫_ℝ = pv s * w := fun w ↦ by
      simp [p, dynField_apply, inner_stateVec]
    have haStar_s : phaseGOptAccel S (vCoord p) = aStar s := by
      simp [p, hpv_eq s, aStar, characteristicControl_apply]
    have hK_indep : ∀ y w, runningCost S y w = runningCost S (stateVec 0 0) w := fun _ _ ↦ by
      rw [runningCost_apply, runningCost_apply]
    rw [hinner, hinner, haStar_s] at hsc
    rwa [hK_indep (odeTraj t₀ x₀ aStar s), hK_indep (odeTraj t₀ x₀ a s)]
  have hint_le := intervalIntegral.integral_mono_on ht₀T
    ((hK_star.add hint_pv_star).add hsq_int) (hK_a.add hint_pv_a) hpt
  rw [intervalIntegral.integral_add (hK_star.add hint_pv_star) hsq_int,
    intervalIntegral.integral_add hK_star hint_pv_star,
    intervalIntegral.integral_add hK_a hint_pv_a,
    intervalIntegral.integral_const_mul, ← phaseGCost_apply, ← phaseGCost_apply] at hint_le
  change (∫ s in t₀..T, pv s * a s) = _ at hibp_a
  change (∫ s in t₀..T, pv s * aStar s) = _ at hibp_star
  linarith

/-- **Fixed-Horizon Global Optimality of Three-Stage `characteristicControl`
(`examples.tex:16–17`)**: whenever $c_2 > 0$, $p_d \ge 0$, $t_0 \le T$, and
`characteristicControl S pd T` reaches $d^*$ at time $T$, it globally minimizes `phaseGCost` over
all measurable controls $a : \mathbb{R} \to [-\alpha, \beta]$ reaching $d(T) \le d^*$. -/
theorem phaseGCost_le_of_characteristicControl_fixed_horizon {S : TrafficSignal} (hc2 : 0 < S.c2)
    {pd t₀ T : ℝ} (hpd : 0 ≤ pd) (ht₀T : t₀ ≤ T) {x₀ : StateVec}
    (hhit_star : dCoord (odeTraj t₀ x₀ (characteristicControl S pd T) T) = S.dStar)
    {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S)
    (hhit : dCoord (odeTraj t₀ x₀ a T) ≤ S.dStar) :
    phaseGCost S x₀ t₀ T (characteristicControl S pd T) ≤ phaseGCost S x₀ t₀ T a := by
  have hgap := phaseGCost_sub_characteristicControl_ge hc2 hpd ht₀T hhit_star ha_meas ha_mem
  have hnn1 : 0 ≤ pd * (S.dStar - dCoord (odeTraj t₀ x₀ a T)) :=
    mul_nonneg hpd (sub_nonneg.mpr hhit)
  have hnn2 : 0 ≤ S.c2 * ∫ s in t₀..T, (a s - characteristicControl S pd T s) ^ 2 :=
    mul_nonneg hc2.le (intervalIntegral.integral_nonneg ht₀T fun s _ ↦ sq_nonneg _)
  linarith

/-- **Almost-Everywhere Uniqueness of Optimal Fixed-Horizon Control**: any measurable control
$a : \mathbb{R} \to [-\alpha, \beta]$ reaching $d(T) \le d^*$ with the same `phaseGCost` as
`characteristicControl S pd T` ($c_2 > 0$, $p_d \ge 0$) agrees with `characteristicControl S pd T`
almost everywhere on $(t_0, T]$. -/
theorem ae_eq_characteristicControl_of_phaseGCost_eq {S : TrafficSignal} (hc2 : 0 < S.c2)
    {pd t₀ T : ℝ} (hpd : 0 ≤ pd) (ht₀T : t₀ ≤ T) {x₀ : StateVec}
    (hhit_star : dCoord (odeTraj t₀ x₀ (characteristicControl S pd T) T) = S.dStar)
    {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S)
    (hhit : dCoord (odeTraj t₀ x₀ a T) ≤ S.dStar)
    (heq : phaseGCost S x₀ t₀ T a = phaseGCost S x₀ t₀ T (characteristicControl S pd T)) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ T)), a s = characteristicControl S pd T s := by
  let aStar := characteristicControl S pd T
  have hgap := phaseGCost_sub_characteristicControl_ge hc2 hpd ht₀T hhit_star ha_meas ha_mem
  have hnn1 : 0 ≤ pd * (S.dStar - dCoord (odeTraj t₀ x₀ a T)) :=
    mul_nonneg hpd (sub_nonneg.mpr hhit)
  have hnn_int : 0 ≤ ∫ s in t₀..T, (a s - aStar s) ^ 2 :=
    intervalIntegral.integral_nonneg ht₀T fun s _ ↦ sq_nonneg _
  have hint_zero : ∫ s in t₀..T, (a s - aStar s) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc2) hnn_int
  rw [intervalIntegral.integral_of_le ht₀T] at hint_zero
  have hint_sq : Integrable (fun s ↦ (a s - aStar s) ^ 2) (volume.restrict (Set.Ioc t₀ T)) := by
    have hm : Measurable (fun s ↦ a s - aStar s) :=
      ha_meas.sub (measurable_characteristicControl S pd T)
    have hi := intervalIntegrable_comfortRunningCost hm
      (diff_control_bdd ha_mem (characteristicControl_mem_controlSet S pd T)) t₀ T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀T] at hi
    simpa only [comfortRunningCost_apply] using hi.integrable
  have hae_zero := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun s ↦ sq_nonneg (a s - aStar s)) hint_sq).mp hint_zero
  filter_upwards [hae_zero] with s hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

private lemma integral_splice_zero_tail {f : ℝ → ℝ} (hf0 : f 0 = 0) {t₀ T' T : ℝ}
    (ht₀T' : t₀ ≤ T') (hT'T : T' ≤ T) {a : ℝ → ℝ}
    (hi1 : IntervalIntegrable (fun r ↦ f (if r < T' then a r else 0)) volume t₀ T')
    (hi2 : IntervalIntegrable (fun r ↦ f (if r < T' then a r else 0)) volume T' T) :
    (∫ r in t₀..T, f (if r < T' then a r else 0)) = ∫ r in t₀..T', f (a r) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have htail : ∫ r in T'..T, f (if r < T' then a r else 0) = 0 := by
    have hc : ∫ r in T'..T, f (if r < T' then a r else 0) = ∫ _ in T'..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
      rw [Set.uIoc_of_le hT'T] at hs
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le), hf0]
    rw [hc, intervalIntegral.integral_zero]
  have hhead : ∫ r in t₀..T', f (if r < T' then a r else 0) = ∫ r in t₀..T', f (a r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton T')] with s hsT' hs
    rw [Set.uIoc_of_le ht₀T'] at hs
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.lt_of_ne hsT') h]
  linarith

/-- **Three-Stage `characteristicControl` Lies on the $\mathcal{J}_3$-Constrained Pareto Front
(`numerics.tex:154–157`, `examples.tex:19, 32`)**: whenever $\gamma, c_1, c_2 > 0$, $p_d \ge 0$,
and `(characteristicControl S pd T, T)` is Phase-$G$ admissible from `(t₀, x₀)`, it globally
minimizes $(c_1 / \gamma)\mathcal{J}_1 + c_2 \mathcal{J}_2$ over *all* `(a, T') ∈ admTd S x₀ t₀
(T - t₀)` and hence satisfies `Multiobjective.IsEfficient`. -/
theorem isEfficient_fuelComfort_characteristicControl {S : TrafficSignal} {gamma : ℝ}
    (hgamma : 0 < gamma) (hc1 : 0 < S.c1) (hc2 : 0 < S.c2) {pd t₀ T : ℝ} (hpd : 0 ≤ pd)
    {x₀ : StateVec} (hadm_star : IsAdmissiblePhaseG S t₀ x₀ (characteristicControl S pd T) T) :
    Multiobjective.IsEfficient (admTd S x₀ t₀ (T - t₀))
      (fun p ↦ fuelComfortPair gamma t₀ p.2 p.1) (characteristicControl S pd T, T) := by
  classical
  rcases isAdmissiblePhaseG_iff.mp hadm_star with ⟨hm_star, hctrl_star, ht₀T, _, hhit_star, _⟩
  let S₀ : TrafficSignal := { S with c3 := 0, c3_nonneg := le_rfl }
  have hchar_eq : characteristicControl S₀ pd T = characteristicControl S pd T := by
    ext s
    simp [characteristicControl_apply, phaseGOptAccel_apply, Dynamics.quadControlMinimizer_apply,
      S₀]
  have hctrl_eq : controlSet S₀ = controlSet S := by rw [controlSet_def, controlSet_def]
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![S.c1 / gamma, S.c2])
    (mem_admTd_iff.mpr ⟨hadm_star, by simp [cumTimeCost_apply]⟩)
    (fun i ↦ by fin_cases i <;> [exact div_pos hc1 hgamma; exact hc2]) ?_
  rw [isMinOn_iff]
  rintro ⟨a, T'⟩ hp
  rcases mem_admTd_iff.mp hp with ⟨hadm, hT'_le⟩
  rw [cumTimeCost_apply] at hT'_le
  have hT'_le_T : T' ≤ T := by linarith
  rcases isAdmissiblePhaseG_iff.mp hadm with ⟨ha_meas, ha_mem, ht₀T', hdom, hhit, _⟩
  obtain ⟨haExt_meas, haExt_mem, _, hsecond⟩ :=
    odeTraj_splice ht₀T' ha_meas measurable_const ha_mem (fun _ ↦ zero_mem_controlSet S)
  let aExt : ℝ → ℝ := fun s ↦ if s < T' then a s else 0
  have hv_T' : 0 ≤ vCoord (odeTraj t₀ x₀ a T') :=
    (mem_spatialDomain_iff.mp (hdom T' ⟨ht₀T', le_rfl⟩)).2.1
  have hd_Ext : dCoord (odeTraj t₀ x₀ aExt T) ≤ S₀.dStar := by
    rw [hsecond T hT'_le_T, ← stateVec_eta (odeTraj t₀ x₀ a T'), odeTraj_const, dCoord_stateVec,
      hhit]
    have hstep : 0 ≤ vCoord (odeTraj t₀ x₀ a T') * (T - T') :=
      mul_nonneg hv_T' (sub_nonneg.mpr hT'_le_T)
    change S.dStar - vCoord (odeTraj t₀ x₀ a T') * (T - T') - 0 / 2 * (T - T') ^ 2 ≤ S.dStar
    linarith
  have haExt_mem₀ : ∀ s, aExt s ∈ controlSet S₀ := fun s ↦ hctrl_eq ▸ haExt_mem s
  have hle₀ := phaseGCost_le_of_characteristicControl_fixed_horizon (S := S₀) hc2 hpd ht₀T
    (by rwa [hchar_eq]) haExt_meas haExt_mem₀ hd_Ext
  rw [hchar_eq] at hle₀
  have hcost_star := phaseGCost_eq_weightedObj_fuelComfort_add_time S₀ x₀ t₀ T hgamma.ne'
    hm_star (fun s ↦ hctrl_eq ▸ hctrl_star s)
  have hcost_ext := phaseGCost_eq_weightedObj_fuelComfort_add_time S₀ x₀ t₀ T hgamma.ne'
    haExt_meas haExt_mem₀
  have hS₀_c : S₀.c1 = S.c1 ∧ S₀.c2 = S.c2 ∧ S₀.c3 = 0 := ⟨rfl, rfl, rfl⟩
  rw [hS₀_c.1, hS₀_c.2.1, hS₀_c.2.2, zero_mul, add_zero] at hcost_star hcost_ext
  have hfuel_eq : cumFuelCost gamma t₀ T aExt = cumFuelCost gamma t₀ T' a := by
    rw [cumFuelCost_apply, cumFuelCost_apply]
    exact integral_splice_zero_tail (by simp [fuelRunningCost_apply]) ht₀T' hT'_le_T
      (intervalIntegrable_fuelRunningCost haExt_meas (control_norm_bound haExt_mem) gamma t₀ T')
      (intervalIntegrable_fuelRunningCost haExt_meas (control_norm_bound haExt_mem) gamma T' T)
  have hcomf_eq : cumComfortCost t₀ T aExt = cumComfortCost t₀ T' a := by
    rw [cumComfortCost_apply, cumComfortCost_apply]
    exact integral_splice_zero_tail (by simp [comfortRunningCost_apply]) ht₀T' hT'_le_T
      (intervalIntegrable_comfortRunningCost haExt_meas (control_norm_bound haExt_mem) t₀ T')
      (intervalIntegrable_comfortRunningCost haExt_meas (control_norm_bound haExt_mem) T' T)
  have hpair_eq : Multiobjective.weightedObj ![S.c1 / gamma, S.c2]
        (fun p : (ℝ → ℝ) × ℝ ↦ fuelComfortPair gamma t₀ p.2 p.1) (aExt, T) =
      Multiobjective.weightedObj ![S.c1 / gamma, S.c2]
        (fun p : (ℝ → ℝ) × ℝ ↦ fuelComfortPair gamma t₀ p.2 p.1) (a, T') := by
    simp only [Multiobjective.weightedObj_fin_two, fuelComfortPair_zero, fuelComfortPair_one,
      hfuel_eq, hcomf_eq]
  linarith

private lemma integral_quad_shift (t r q₀ q₁ q₂ : ℝ) :
    (∫ s in t..r, q₀ + q₁ * (s - t) + q₂ * (s - t) ^ 2) =
      q₀ * (r - t) + (q₁ / 2) * (r - t) ^ 2 + (q₂ / 3) * (r - t) ^ 3 := by
  have hd : ∀ s ∈ Set.uIcc t r, HasDerivAt
      (fun w ↦ q₀ * (w - t) + (q₁ / 2) * (w - t) ^ 2 + (q₂ / 3) * (w - t) ^ 3)
      (q₀ + q₁ * (s - t) + q₂ * (s - t) ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun w ↦ w - t) 1 s := (hasDerivAt_id' s).sub_const t
    convert ((h1.const_mul q₀).add ((h1.pow 2).const_mul (q₁ / 2))).add
      ((h1.pow 3).const_mul (q₂ / 3)) using 1; push_cast; ring
  have hint : IntervalIntegrable (fun s ↦ q₀ + q₁ * (s - t) + q₂ * (s - t) ^ 2) volume t r := by
    refine Continuous.intervalIntegrable ?_ t r; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

private lemma odeTraj_affine (t d₀ v₀ c₀ c₁ r : ℝ) :
    odeVel t v₀ (fun s ↦ c₀ + c₁ * (s - t)) r =
      v₀ + c₀ * (r - t) + (c₁ / 2) * (r - t) ^ 2 ∧
    odePos t d₀ v₀ (fun s ↦ c₀ + c₁ * (s - t)) r =
      d₀ - v₀ * (r - t) - (c₀ / 2) * (r - t) ^ 2 - (c₁ / 6) * (r - t) ^ 3 ∧
    (∫ s in t..r, comfortRunningCost (c₀ + c₁ * (s - t))) =
      c₀ ^ 2 * (r - t) + c₀ * c₁ * (r - t) ^ 2 + (c₁ ^ 2 / 3) * (r - t) ^ 3 := by
  have hv_all : ∀ u, odeVel t v₀ (fun s ↦ c₀ + c₁ * (s - t)) u =
      v₀ + c₀ * (u - t) + (c₁ / 2) * (u - t) ^ 2 := fun u ↦ by
    rw [odeVel_def, show (fun s ↦ c₀ + c₁ * (s - t)) =
      fun s ↦ c₀ + c₁ * (s - t) + 0 * (s - t) ^ 2 from funext fun _ ↦ by ring,
      integral_quad_shift]; ring
  refine ⟨hv_all r, ?_, ?_⟩
  · rw [odePos_def, show (fun s ↦ odeVel t v₀ (fun s ↦ c₀ + c₁ * (s - t)) s) =
      fun s ↦ v₀ + c₀ * (s - t) + (c₁ / 2) * (s - t) ^ 2 from funext hv_all,
      integral_quad_shift]; ring
  · rw [show (fun s ↦ comfortRunningCost (c₀ + c₁ * (s - t))) =
      fun s ↦ c₀ ^ 2 + (2 * c₀ * c₁) * (s - t) + c₁ ^ 2 * (s - t) ^ 2 from
      funext fun s ↦ by rw [comfortRunningCost_apply]; ring, integral_quad_shift]; ring

private lemma cumFuelCost_of_nonneg {a : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (ha_nn : ∀ s ∈ Set.Icc t T, 0 ≤ a s) (gamma v₀ : ℝ) :
    cumFuelCost gamma t T a = gamma * (odeVel t v₀ a T - v₀) := by
  rw [cumFuelCost_apply, odeVel_def]
  have hcongr : ∫ r in t..T, fuelRunningCost gamma (a r) = ∫ r in t..T, gamma * a r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le htT] at hr; rw [fuelRunningCost_apply, max_eq_left (ha_nn r hr)]
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

private lemma admissible_of_coasting_tail {S : TrafficSignal} {x₀ : StateVec}
    (hx₀_hi : dCoord x₀ ≤ S.dBar) {a : ℝ → ℝ} {t₂ T : ℝ}
    (hmeas : Measurable a) (hmem : ∀ s, a s ∈ controlSet S)
    (ht₂ : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (hv_bounds : ∀ r ∈ Set.Icc 0 T, vCoord (odeTraj 0 x₀ a r) ∈ Set.Icc 0 S.vBar)
    (hhit : dCoord (odeTraj 0 x₀ a T) = S.dStar)
    (hd_t₂ : S.dStar < dCoord (odeTraj 0 x₀ a t₂))
    (hpre_tail : ∀ r ∈ Set.Ioo t₂ T, S.dStar < dCoord (odeTraj 0 x₀ a r)) :
    IsAdmissiblePhaseG S 0 x₀ a T := by
  rw [isAdmissiblePhaseG_iff]
  have hT_nn : 0 ≤ T := ht₂.trans ht₂T
  refine ⟨hmeas, hmem, hT_nn, fun r hr ↦ ?_, hhit, fun r hr ↦ ?_⟩
  · rw [mem_spatialDomain_iff]
    have hd_hi := odePos_antitoneOn hmeas hmem (t := 0) (t₁ := 0) (t₂ := T) (x := x₀)
      (fun s hs ↦ (hv_bounds s hs).1) ⟨le_rfl, hT_nn⟩ hr hr.1
    rw [odeTraj_self] at hd_hi
    have hd_lo := odePos_antitoneOn hmeas hmem (t := 0) (t₁ := 0) (t₂ := T) (x := x₀)
      (fun s hs ↦ (hv_bounds s hs).1) hr ⟨hT_nn, le_rfl⟩ hr.2
    exact ⟨⟨by linarith [hhit], hd_hi.trans hx₀_hi⟩, hv_bounds r hr⟩
  · by_cases hr2 : r ≤ t₂
    · exact hd_t₂.trans_le (odePos_antitoneOn hmeas hmem (t := 0) (t₁ := 0) (t₂ := T) (x := x₀)
        (fun s hs ↦ (hv_bounds s hs).1) ⟨hr.1, hr.2.le⟩ ⟨ht₂, ht₂T⟩ hr2)
    · exact hpre_tail r ⟨not_le.mp hr2, hr.2⟩

/-- Section 5 Example 1 traffic-signal configuration with $(c_1, c_2, c_3) = (0.025, 0.025, 0.95)$
(`examples.tex:30`). -/
def example1Signal : TrafficSignal :=
  benchmarkSignal (25 / 1000) (25 / 1000) (95 / 100) (by norm_num) (by norm_num) (by norm_num)

/-- Section 5 Example 1 initial state $(d_0, v_0) = (80, 0)$ (`examples.tex:18, 29`). -/
def example1Start : StateVec := stateVec 80 0

/-- Analytical three-stage optimal control for Example 1A (`examples.tex:17–18, 30–31`, Figure 2A),
switching from Stage (1) $a = 3.8$ at $t_1 = 15593 / 4750$ to Stage (2) linear ramp-down and
entering Stage (3) coasting $a = 0$ at $t_2 = 34707 / 4750$. -/
def example1ControlA : ℝ → ℝ :=
  characteristicAccel (38 / 10) (34707 / 5030) (475 / 503) 0

/-- Exact analytical arrival time $T^* = 8401403749 / 716775000 \approx 11.721\,\mathrm{s}$ of
`example1ControlA` at $d^* = -100$ (`examples.tex:31`). -/
def example1HorizonA : ℝ := 8401403749 / 716775000

lemma example1Signal_def :
    example1Signal =
      benchmarkSignal (25 / 1000) (25 / 1000) (95 / 100)
        (by norm_num) (by norm_num) (by norm_num) := by rw [example1Signal]
lemma example1Start_def : example1Start = stateVec 80 0 := by rw [example1Start]
lemma example1ControlA_def :
    example1ControlA = characteristicAccel (38 / 10) (34707 / 5030) (475 / 503) 0 := by
  rw [example1ControlA]
lemma example1HorizonA_def : example1HorizonA = 8401403749 / 716775000 := by
  rw [example1HorizonA]

/-- **Example 1A Genuine Three-Stage Admissibility and Exact Constituent Costs (`examples.tex:18,
30–31`, Figure 2A)**: starting from $(80, 0)$ under $(c_1, c_2, c_3) = (0.025, 0.025, 0.95)$,
`example1ControlA` exhibits all three strictly positive stages (`0 < t₁ < t₂ < T*`), is Phase-$G$
admissible, and achieves exact constituent costs $\mathcal{J}_1 = 2012/100 = 20.12$,
$\mathcal{J}_2 = 1251967/18750 \approx 66.77$, and $\mathcal{J}_3 = 8401403749/716775000 \approx
11.72\,\mathrm{s}$. -/
theorem example1ControlA_admissible_and_costs :
    let t₁ : ℝ := 15593 / 4750
    let t₂ : ℝ := 34707 / 4750
    0 < t₁ ∧ t₁ < t₂ ∧ t₂ < example1HorizonA ∧
      (∀ s ≤ t₁, example1ControlA s = 38 / 10) ∧
      (∀ s ∈ Set.Icc t₁ t₂, example1ControlA s = (475 / 503) * (t₂ - s)) ∧
      (∀ s, t₂ ≤ s → example1ControlA s = 0) ∧
      IsAdmissiblePhaseG example1Signal 0 example1Start example1ControlA example1HorizonA ∧
      cumFuelCost 1 0 example1HorizonA example1ControlA = 2012 / 100 ∧
      cumComfortCost 0 example1HorizonA example1ControlA = 1251967 / 18750 ∧
      cumTimeCost 0 example1HorizonA = 8401403749 / 716775000 := by
  intro t₁ t₂
  obtain ⟨_, hs1, hs2, hs3⟩ := characteristicAccel_three_stages_of_pos
    (by norm_num : (0 : ℝ) < 38 / 10) (34707 / 5030) (by norm_num : (0 : ℝ) < 475 / 503) 0
  have ht₁_eq : 0 + (34707 / 5030 - 38 / 10 : ℝ) / (475 / 503) = t₁ := by dsimp [t₁]; norm_num
  have ht₂_eq : 0 + (34707 / 5030 : ℝ) / (475 / 503) = t₂ := by dsimp [t₂]; norm_num
  rw [ht₁_eq] at hs1 hs2; rw [ht₂_eq] at hs2 hs3
  have hst1 : ∀ s ≤ t₁, example1ControlA s = 38 / 10 := fun s hs ↦ by
    rw [example1ControlA_def]; exact hs1 s hs
  have hst2 : ∀ s ∈ Set.Icc t₁ t₂, example1ControlA s = (475 / 503) * (t₂ - s) := fun s hs ↦ by
    rw [example1ControlA_def]; exact (hs2 s hs).1.trans (hs2 s hs).2
  have hst3 : ∀ s, t₂ ≤ s → example1ControlA s = 0 := fun s hs ↦ by
    rw [example1ControlA_def]; exact hs3 s hs
  have hmeas : Measurable example1ControlA := by
    rw [example1ControlA_def]; exact measurable_characteristicAccel _ _ _ _
  have hIcc : ∀ s, example1ControlA s ∈ Set.Icc 0 (38 / 10) := fun s ↦ by
    rw [example1ControlA_def]; exact characteristicAccel_mem_Icc (by norm_num) _ _ _ s
  have hmem : ∀ s, example1ControlA s ∈ controlSet example1Signal := fun s ↦ by
    rw [mem_controlSet_iff, example1Signal_def, benchmarkSignal_alpha, benchmarkSignal_beta]
    exact ⟨by linarith [(hIcc s).1], (hIcc s).2⟩
  have htraj1 : ∀ r ∈ Set.Icc 0 t₁, odeTraj 0 example1Start example1ControlA r =
      stateVec (80 - (19 / 10) * r ^ 2) ((38 / 10) * r) := fun r hr ↦ by
    rw [odeTraj_congr_Ico (b := t₁) (a₂ := fun _ ↦ (38 / 10 : ℝ))
      (fun s hs ↦ hst1 s hs.2.le) r hr, example1Start_def, odeTraj_const]
    congr 1 <;> ring
  have hx1 : odeTraj 0 example1Start example1ControlA t₁ =
      stateVec (706858351 / 11875000) (15593 / 1250) := by
    rw [htraj1 t₁ ⟨by dsimp [t₁]; norm_num, le_rfl⟩]; congr 1 <;> dsimp [t₁] <;> norm_num
  let f₂ : ℝ → ℝ := fun s ↦ (38 / 10) + (-475 / 503) * (s - t₁)
  have hf₂_eq : ∀ s ∈ Set.Icc t₁ t₂, example1ControlA s = f₂ s := fun s hs ↦ by
    rw [hst2 s hs]; dsimp [f₂, t₁, t₂]; ring
  have htraj2 : ∀ r ∈ Set.Icc t₁ t₂, odeTraj 0 example1Start example1ControlA r =
      stateVec (706858351 / 11875000 - (15593 / 1250) * (r - t₁) -
        (19 / 10) * (r - t₁) ^ 2 + (475 / 3018) * (r - t₁) ^ 3)
        (15593 / 1250 + (38 / 10) * (r - t₁) - (475 / 1006) * (r - t₁) ^ 2) := fun r hr ↦ by
    rw [← odeTraj_concat hmeas hmem (t₁ := t₁), hx1,
      odeTraj_congr_Ico (b := t₂) (a₂ := f₂) (fun s hs ↦ hf₂_eq s ⟨hs.1, hs.2.le⟩) r hr]
    obtain ⟨hv, hp, _⟩ := odeTraj_affine t₁ (706858351 / 11875000) (15593 / 1250)
      (38 / 10) (-475 / 503) r
    rw [odeTraj_def, dCoord_stateVec, vCoord_stateVec, hp, hv]; congr 1 <;> ring
  have hx2 : odeTraj 0 example1Start example1ControlA t₂ =
      stateVec (-398382551 / 35625000) (2012 / 100) := by
    rw [htraj2 t₂ ⟨by dsimp [t₁, t₂]; norm_num, le_rfl⟩]; congr 1 <;> dsimp [t₁, t₂] <;> norm_num
  have htraj3 : ∀ r, t₂ ≤ r → odeTraj 0 example1Start example1ControlA r =
      stateVec (-398382551 / 35625000 - (2012 / 100) * (r - t₂)) (2012 / 100) := fun r hr ↦ by
    rw [← odeTraj_concat hmeas hmem (t₁ := t₂), hx2,
      odeTraj_congr_Ico (b := r) (a₂ := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hst3 s hs.1) r ⟨hr, le_rfl⟩,
      odeTraj_const]
    congr 1 <;> ring
  have hv_bounds : ∀ r ∈ Set.Icc 0 example1HorizonA,
      vCoord (odeTraj 0 example1Start example1ControlA r) ∈
        Set.Icc 0 example1Signal.vBar := fun r hr ↦ by
    rw [example1Signal_def, benchmarkSignal_vBar]
    by_cases hr1 : r ≤ t₁
    · rw [htraj1 r ⟨hr.1, hr1⟩, vCoord_stateVec]; dsimp [t₁] at hr1
      exact ⟨by linarith [hr.1], by linarith⟩
    · push Not at hr1
      by_cases hr2 : r ≤ t₂
      · rw [htraj2 r ⟨hr1.le, hr2⟩, vCoord_stateVec]
        have hrew : 15593 / 1250 + (38 / 10) * (r - t₁) - (475 / 1006) * (r - t₁) ^ 2 =
            2012 / 100 - (475 / 1006) * (t₂ - r) ^ 2 := by dsimp [t₁, t₂]; ring
        rw [hrew]
        have hsq_le : (t₂ - r) ^ 2 ≤ (t₂ - t₁) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hmul_le := mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 475 / 1006)
        have hval_lo : (475 / 1006 : ℝ) * (t₂ - t₁) ^ 2 ≤ 2012 / 100 := by dsimp [t₁, t₂]; norm_num
        exact ⟨by linarith, by nlinarith [sq_nonneg (t₂ - r)]⟩
      · rw [htraj3 r (not_le.mp hr2).le, vCoord_stateVec]; exact ⟨by norm_num, le_rfl⟩
  have hhit : dCoord (odeTraj 0 example1Start example1ControlA example1HorizonA) =
      example1Signal.dStar := by
    rw [htraj3 example1HorizonA (by rw [example1HorizonA_def]; dsimp [t₂]; norm_num),
      dCoord_stateVec, example1HorizonA_def, example1Signal_def, benchmarkSignal_dStar]
    dsimp [t₂]; norm_num
  have hadm := admissible_of_coasting_tail (t₂ := t₂) (T := example1HorizonA)
    (by rw [example1Start_def, dCoord_stateVec, example1Signal_def, benchmarkSignal_dBar]; norm_num)
    hmeas hmem (by dsimp [t₂]; norm_num)
    (by rw [example1HorizonA_def]; dsimp [t₂]; norm_num) hv_bounds hhit
    (by rw [hx2, dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]; norm_num)
    (fun r hr ↦ by
      rw [htraj3 r hr.1.le, dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]
      have hr_lt : r < 8401403749 / 716775000 := by rw [← example1HorizonA_def]; exact hr.2
      dsimp [t₂]; linarith)
  have hfuel : cumFuelCost 1 0 example1HorizonA example1ControlA = 2012 / 100 := by
    rw [cumFuelCost_of_nonneg (by rw [example1HorizonA_def]; norm_num)
      (fun s _ ↦ (hIcc s).1) 1 (vCoord example1Start), ← vCoord_odeTraj,
      htraj3 example1HorizonA (by rw [example1HorizonA_def]; dsimp [t₂]; norm_num),
      vCoord_stateVec, example1Start_def, vCoord_stateVec]; ring
  have hcomf : cumComfortCost 0 example1HorizonA example1ControlA = 1251967 / 18750 := by
    have hi := intervalIntegrable_comfortRunningCost hmeas (control_norm_bound hmem)
    rw [cumComfortCost_apply, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t₂)
      (hi t₂ example1HorizonA), ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t₁)
      (hi t₁ t₂)]
    have hc1 : ∫ r in (0 : ℝ)..t₁, comfortRunningCost (example1ControlA r) =
        (38 / 10) ^ 2 * t₁ := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (38 / 10 : ℝ) ^ 2) fun s hs ↦ by
        rw [Set.uIcc_of_le (by dsimp [t₁]; norm_num)] at hs
        rw [comfortRunningCost_apply, hst1 s hs.2]]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hc2 : ∫ r in t₁..t₂, comfortRunningCost (example1ControlA r) =
        (38 / 10) ^ 2 * (t₂ - t₁) + (38 / 10) * (-475 / 503) * (t₂ - t₁) ^ 2 +
          ((-475 / 503) ^ 2 / 3) * (t₂ - t₁) ^ 3 := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ comfortRunningCost (f₂ s)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by dsimp [t₁, t₂]; norm_num)] at hs; rw [hf₂_eq s hs]]
      exact (odeTraj_affine t₁ 0 0 (38 / 10) (-475 / 503) t₂).2.2
    have hc3 : ∫ r in t₂..example1HorizonA, comfortRunningCost (example1ControlA r) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by rw [example1HorizonA_def]; dsimp [t₂]; norm_num)] at hs
        rw [comfortRunningCost_apply, hst3 s hs.1, zero_pow (by decide : 2 ≠ 0)]]
      exact intervalIntegral.integral_zero
    rw [hc1, hc2, hc3]; dsimp [t₁, t₂]; norm_num
  refine ⟨by dsimp [t₁]; norm_num, by dsimp [t₁, t₂]; norm_num,
    by rw [example1HorizonA_def]; dsimp [t₂]; norm_num, hst1, hst2, hst3, hadm, hfuel, hcomf, ?_⟩
  rw [cumTimeCost_apply, example1HorizonA_def]; ring

/-- **Example 1B Concrete `characteristicControl` Pareto Front & Global Optimality Instantiation
(`examples.tex:18–19, 32`, Figure 2B)**: starting from $(80, 0)$ under `example1Signal` with
costate $p_d = 3 / 2000$ and travel horizon $T = 110 / 3 \approx 36.67\,\mathrm{s}$
($p_v(T) = 0$), `characteristicControl example1Signal (3 / 2000) (110 / 3)` is Phase-$G$
admissible, achieves $(\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3) = (6, 12 / 5, 110 / 3)$,
globally minimizes `phaseGCost` at horizon $110 / 3$, and lies on the $\mathcal{J}_3$-constrained
Pareto front `Multiobjective.IsEfficient` of `admTd`. -/
theorem isEfficient_example1CharacteristicB :
    let aStar := characteristicControl example1Signal (3 / 2000) (110 / 3)
    IsAdmissiblePhaseG example1Signal 0 example1Start aStar (110 / 3) ∧
      cumFuelCost 1 0 (110 / 3) aStar = 6 ∧
      cumComfortCost 0 (110 / 3) aStar = 12 / 5 ∧
      (∀ a, Measurable a → (∀ s, a s ∈ controlSet example1Signal) →
        dCoord (odeTraj 0 example1Start a (110 / 3)) ≤ -100 →
        phaseGCost example1Signal example1Start 0 (110 / 3) aStar ≤
          phaseGCost example1Signal example1Start 0 (110 / 3) a) ∧
      Multiobjective.IsEfficient (admTd example1Signal example1Start 0 (110 / 3))
        (fun p ↦ fuelComfortPair 1 0 p.2 p.1) (aStar, 110 / 3) := by
  intro aStar
  have hc2 : 0 < example1Signal.c2 := by rw [example1Signal_def, benchmarkSignal_c2]; norm_num
  have hc1 : 0 < example1Signal.c1 := by rw [example1Signal_def, benchmarkSignal_c1]; norm_num
  have haStar_char : ∀ s, aStar s = characteristicAccel (38 / 10) (3 / 5) (3 / 100) 0 s := by
    intro s; dsimp [aStar]
    rw [characteristicControl_eq_characteristicAccel hc2 (3 / 2000) (110 / 3) 0 s]
    simp only [example1Signal_def, benchmarkSignal_beta, benchmarkSignal_c1, benchmarkSignal_c2]
    have ha0 : ((3 / 2000 : ℝ) * (110 / 3 - 0) - 25 / 1000) / (2 * (25 / 1000)) = 3 / 5 := by
      norm_num
    have hm0 : (3 / 2000 : ℝ) / (2 * (25 / 1000)) = 3 / 100 := by norm_num
    rw [ha0, hm0]
  obtain ⟨_, _, hs2, hs3⟩ := characteristicAccel_three_stages_of_pos
    (by norm_num : (0 : ℝ) < 38 / 10) (3 / 5) (by norm_num : (0 : ℝ) < 3 / 100) 0
  have ht₁_eq : 0 + (3 / 5 - 38 / 10 : ℝ) / (3 / 100) = -320 / 3 := by norm_num
  have ht₂_eq : 0 + (3 / 5 : ℝ) / (3 / 100) = 20 := by norm_num
  rw [ht₁_eq] at hs2; rw [ht₂_eq] at hs2 hs3
  let fB : ℝ → ℝ := fun s ↦ (3 / 5) + (-3 / 100) * (s - 0)
  have hst2 : ∀ s ∈ Set.Icc (0 : ℝ) 20, aStar s = fB s := fun s hs ↦ by
    rw [haStar_char s, (hs2 s ⟨by linarith [hs.1], hs.2⟩).1]; dsimp [fB]; ring
  have hst3 : ∀ s, (20 : ℝ) ≤ s → aStar s = 0 := fun s hs ↦ by rw [haStar_char s]; exact hs3 s hs
  have hmeas : Measurable aStar := measurable_characteristicControl _ _ _
  have hmem : ∀ s, aStar s ∈ controlSet example1Signal := characteristicControl_mem_controlSet _ _ _
  have hIcc : ∀ s, aStar s ∈ Set.Icc 0 example1Signal.beta := characteristicControl_mem_Icc _ _ _
  have htraj2 : ∀ r ∈ Set.Icc (0 : ℝ) 20, odeTraj 0 example1Start aStar r =
      stateVec (80 - (3 / 10) * r ^ 2 + (1 / 200) * r ^ 3) ((3 / 5) * r - (3 / 200) * r ^ 2) :=
    fun r hr ↦ by
      rw [odeTraj_congr_Ico (b := 20) (a₂ := fB) (fun s hs ↦ hst2 s ⟨hs.1, hs.2.le⟩) r hr]
      obtain ⟨hv, hp, _⟩ := odeTraj_affine 0 80 0 (3 / 5) (-3 / 100) r
      rw [example1Start_def, odeTraj_def, dCoord_stateVec, vCoord_stateVec, hp, hv]
      congr 1 <;> ring
  have hx20 : odeTraj 0 example1Start aStar 20 = stateVec 0 6 := by
    rw [htraj2 20 ⟨by norm_num, le_rfl⟩]; congr 1 <;> norm_num
  have htraj3 : ∀ r, (20 : ℝ) ≤ r → odeTraj 0 example1Start aStar r =
      stateVec (-(6 : ℝ) * (r - 20)) 6 := fun r hr ↦ by
    rw [← odeTraj_concat hmeas hmem (t₁ := 20), hx20,
      odeTraj_congr_Ico (b := r) (a₂ := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hst3 s hs.1) r ⟨hr, le_rfl⟩,
      odeTraj_const]
    congr 1 <;> ring
  have hv_bounds : ∀ r ∈ Set.Icc (0 : ℝ) (110 / 3),
      vCoord (odeTraj 0 example1Start aStar r) ∈ Set.Icc 0 example1Signal.vBar := fun r hr ↦ by
    rw [example1Signal_def, benchmarkSignal_vBar]
    by_cases hr20 : r ≤ 20
    · rw [htraj2 r ⟨hr.1, hr20⟩, vCoord_stateVec]
      have hrew : (3 / 5 : ℝ) * r - (3 / 200) * r ^ 2 = 6 - (3 / 200) * (20 - r) ^ 2 := by ring
      rw [hrew]
      have hsq_le : (20 - r) ^ 2 ≤ 20 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [hr.1]) 2
      have hmul_le := mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 3 / 200)
      exact ⟨by norm_num at hmul_le; linarith, by nlinarith [sq_nonneg (20 - r)]⟩
    · rw [htraj3 r (not_le.mp hr20).le, vCoord_stateVec]; exact ⟨by norm_num, by norm_num⟩
  have hhit : dCoord (odeTraj 0 example1Start aStar (110 / 3)) = example1Signal.dStar := by
    rw [htraj3 (110 / 3) (by norm_num), dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]
    norm_num
  have hadm := admissible_of_coasting_tail (t₂ := 20) (T := 110 / 3)
    (by rw [example1Start_def, dCoord_stateVec, example1Signal_def, benchmarkSignal_dBar]; norm_num)
    hmeas hmem (by norm_num) (by norm_num) hv_bounds hhit
    (by rw [hx20, dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]; norm_num)
    (fun r hr ↦ by
      rw [htraj3 r hr.1.le, dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]
      linarith [hr.2])
  have hfuel : cumFuelCost 1 0 (110 / 3) aStar = 6 := by
    rw [cumFuelCost_of_nonneg (by norm_num) (fun s _ ↦ (hIcc s).1) 1 (vCoord example1Start),
      ← vCoord_odeTraj, htraj3 (110 / 3) (by norm_num), vCoord_stateVec, example1Start_def,
      vCoord_stateVec]; ring
  have hcomf : cumComfortCost 0 (110 / 3) aStar = 12 / 5 := by
    have hi := intervalIntegrable_comfortRunningCost hmeas (control_norm_bound hmem)
    rw [cumComfortCost_apply, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 20)
      (hi 20 (110 / 3))]
    have hc2_int : ∫ r in (0 : ℝ)..20, comfortRunningCost (aStar r) = 12 / 5 := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ comfortRunningCost (fB s)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hs; rw [hst2 s hs]]
      rw [(odeTraj_affine 0 0 0 (3 / 5) (-3 / 100) 20).2.2]; norm_num
    have hc3_int : ∫ r in (20 : ℝ)..(110 / 3), comfortRunningCost (aStar r) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hs
        rw [comfortRunningCost_apply, hst3 s hs.1, zero_pow (by decide : 2 ≠ 0)]]
      exact intervalIntegral.integral_zero
    rw [hc2_int, hc3_int]; ring
  refine ⟨hadm, hfuel, hcomf, fun a ha_m ha_c ha_d ↦ ?_, ?_⟩
  · exact phaseGCost_le_of_characteristicControl_fixed_horizon hc2 (by norm_num) (by norm_num)
      hhit ha_m ha_c (by rw [example1Signal_def, benchmarkSignal_dStar]; exact ha_d)
  · have heff := isEfficient_fuelComfort_characteristicControl (gamma := 1) zero_lt_one hc1 hc2
      (by norm_num : (0 : ℝ) ≤ 3 / 2000) hadm
    rwa [sub_zero] at heff

end OptimalityAndExamples

end Papers.arxiv_2201_04521
