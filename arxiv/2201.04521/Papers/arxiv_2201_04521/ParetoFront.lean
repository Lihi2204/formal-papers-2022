module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521v1,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2201_04521.PhaseG

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Constituent Costs & Pareto Front

Formalizes the cumulative constituent objectives $(\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3)$ and
the $\mathcal{J}_3$-constrained fuel–discomfort Pareto front from Section 4.3
(`numerics.tex:146–157`) of Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under
Traffic Signal Uncertainty"* (`arXiv:2201.04521v1`, CC BY 4.0).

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

## Source correspondence

* `numerics.tex` lines 146–157 (Section 4.3).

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
    admPhaseGSet S x t = {p | IsAdmissiblePhaseG S t x p.1 p.2} := by
  have _ := S; rw [admPhaseGSet]
lemma admTd_def (S : TrafficSignal) (x : StateVec) (t Td : ℝ) :
    admTd S x t Td = {p | IsAdmissiblePhaseG S t x p.1 p.2 ∧ cumTimeCost t p.2 ≤ Td} := by
  have _ := S; rw [admTd]

@[simp, grind =] lemma mem_admPhaseGSet_iff {S : TrafficSignal} {x : StateVec} {t : ℝ}
    {p : (ℝ → ℝ) × ℝ} : p ∈ admPhaseGSet S x t ↔ IsAdmissiblePhaseG S t x p.1 p.2 := by
  rw [admPhaseGSet_def]; rfl

@[grind =] lemma mem_admTd_iff {S : TrafficSignal} {x : StateVec} {t Td : ℝ}
    {p : (ℝ → ℝ) × ℝ} :
    p ∈ admTd S x t Td ↔ IsAdmissiblePhaseG S t x p.1 p.2 ∧ cumTimeCost t p.2 ≤ Td := by
  rw [admTd_def]; rfl

theorem admTd_subset_admPhaseGSet (S : TrafficSignal) (x : StateVec) (t Td : ℝ) :
    admTd S x t Td ⊆ admPhaseGSet S x t := fun _ hp ↦ (mem_admTd_iff (S := S)).mp hp |>.1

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

end Papers.arxiv_2201_04521
