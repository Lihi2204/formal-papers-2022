module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12685.HourlyCostCurve
public import Papers.arxiv_2207_12685.RobustLinearDuality

/-!
# Coupled Multiphase Feeder Aggregation Witness and Section IV Case-Study Matrix

This module provides end-to-end joint instantiation and non-vacuity witnesses across Sections II,
III, and IV of Bai Cui, Ahmed Zamzam, and Andrey Bernstein, *"Enabling Grid-Aware Market
Participation of Aggregate Flexible Resources"* (`arXiv:2207.12685v1`), proved under standard Lean
axioms:

1. **Coupled three-phase two-period feeder instance (`T = 2`)**:
   - Concrete wye- and delta-phase PV inverters (`witnessPVInverter`, `witnessDeltaPVInverter`),
     well-formed battery energy storage unit (`witnessEnergyStorage`,
     `isWellFormedEnergyStorage_witnessEnergyStorage`), and HVAC unit (`witnessHVACUnit`), with
     verified profiles (`isPVFeasible_witnessProfiles`, `isBatteryFeasibleFin_witnessProfiles`,
     `isHVACFeasibleFin_witnessHVACProfile`).
   - Nonzero linearized voltage sensitivity matrices (`witnessVoltageMatDP`, `witnessVoltageMatYP`,
     `witnessVoltageMatYQ`), substation aggregation matrix (`witnessSubstationMatrix`), and stacked
     polyhedral system (`witnessFeederW`, `witnessFeederU`) combining DER rate limits,
     inter-temporal battery state-of-charge coupling, and linearized multiphase voltage magnitude
     bounds.
   - `exists_twoPeriodFeeder_distinct_disaggregations`: non-degenerate disaggregation non-uniqueness
     on `(witnessFeederW, witnessFeederU)` ($\mathbf{p}_1 \ne \mathbf{p}_2$ satisfying all PV,
     battery SoC, HVAC comfort, and voltage band constraints while realizing identical substation
     power $\mathbf{D}\mathbf{p}_1 + \mathbf{b} = \mathbf{D}\mathbf{p}_2 + \mathbf{b}$).
2. **End-to-end cost-curve synthesis (`exists_twoPeriodFeeder_cost_curves`)**:
   - Metric boundedness of `Matrix.matrixPolyhedron witnessFeederW witnessFeederU`, strict box
     inequality `aggPowerLower < aggPowerUpper` at every time step (`0 < boxVolume`), nonemptiness
     of $\mathcal{D}^+$ and $\mathcal{D}$, finiteness of $\mathcal{I}$, single-stage LP duality
     certificates, and robustly feasible linear and concave quadratic generation cost curves on
     `(witnessSubstationMatrix, 0, witnessFeederW, witnessFeederU)`.
3. **Section IV-A Equation (35a) printed matrix witness**:
   - `printedSimQuadMatrix`, `printedSimQuadMatrix_not_negSemidef`, and
     `printedSimQuadMatrix_posSemidef`: explicit verification that the $4 \times 4$ matrix printed
     in Equation (35a) (lines 812–818) is positive semidefinite with strictly positive diagonal
     entry $Q_{00} = 0.52 \times 10^{-6} > 0$, so $-\mathbf{Q} \not\succeq 0$ unless the omitted
     leading minus sign is restored.

## Main declarations

- `Papers.arxiv_2207_12685.witnessPVInverter`,
  `Papers.arxiv_2207_12685.witnessDeltaPVInverter`,
  `Papers.arxiv_2207_12685.witnessDeltaPVProfile`,
  `Papers.arxiv_2207_12685.witnessEnergyStorage`,
  `Papers.arxiv_2207_12685.witnessHVACUnit`,
  `Papers.arxiv_2207_12685.isWellFormedEnergyStorage_witnessEnergyStorage`,
  `Papers.arxiv_2207_12685.isPVFeasible_witnessProfiles`,
  `Papers.arxiv_2207_12685.isBatteryFeasibleFin_witnessProfiles`,
  `Papers.arxiv_2207_12685.isHVACFeasibleFin_witnessHVACProfile`.
- `Papers.arxiv_2207_12685.witnessVoltageMatDP`,
  `Papers.arxiv_2207_12685.witnessVoltageMatYP`,
  `Papers.arxiv_2207_12685.witnessVoltageMatYQ`,
  `Papers.arxiv_2207_12685.witnessSubstationMatrix`,
  `Papers.arxiv_2207_12685.witnessFeederW`,
  `Papers.arxiv_2207_12685.witnessFeederU`,
  `Papers.arxiv_2207_12685.recession_eq_zero_witnessFeederW`,
  `Papers.arxiv_2207_12685.isBounded_witnessFeeder`,
  `Papers.arxiv_2207_12685.exists_twoPeriodFeeder_distinct_disaggregations`,
  `Papers.arxiv_2207_12685.exists_twoPeriodFeeder_cost_curves`.
- `Papers.arxiv_2207_12685.printedSimQuadMatrix`,
  `Papers.arxiv_2207_12685.printedSimQuadMatrix_not_negSemidef`,
  `Papers.arxiv_2207_12685.printedSimQuadMatrix_posSemidef`.

## Source correspondence

- Section II-A–II-B (lines 486–560) and Section III-A–III-B (lines 586–740): joint instantiation of
  all standing and theorem hypotheses on `(witnessSubstationMatrix, 0, witnessFeederW,
  witnessFeederU)` (`exists_twoPeriodFeeder_distinct_disaggregations`,
  `exists_twoPeriodFeeder_cost_curves`).
- Section IV-A, lines 812–818, Equation (35a): `printedSimQuadMatrix`,
  `printedSimQuadMatrix_not_negSemidef`, `printedSimQuadMatrix_posSemidef`.
-/

public section

namespace Papers.arxiv_2207_12685

open Matrix BigOperators Set

/-! ### 1. Coupled three-phase two-period feeder instance (`T = 2`) -/

/-- Concrete two-period ($T = 2$) PV inverter model on wye phases `ThreePhase` with available
solar power $\bar{P}^{(R)}(t) = 2$ and power factor $\psi^{(R)} = 1/10$. -/
noncomputable def witnessPVInverter : PVInverter ThreePhase 2 where
  pMax := fun _ _ ↦ 2
  psi := fun _ ↦ 1 / 10

/-- Concrete two-period ($T = 2$) delta-connected PV inverter on `DeltaPhase` with available power
$\bar{P}^{(R)}_\Delta(t) = 1$ and power factor $\psi^{(R)}_\Delta = 0$. -/
noncomputable def witnessDeltaPVInverter : PVInverter DeltaPhase 2 where
  pMax := fun _ _ ↦ 1
  psi := fun _ ↦ 0

/-- Delta-connected PV dispatch injecting $1$ on delta phase `ab` in both periods. -/
def witnessDeltaPVProfile : DeltaPhase → Fin 2 → ℝ
  | .phaseAB, _ => 1
  | _, _ => 0

/-- Concrete energy storage unit on wye phases `ThreePhase` with charging/discharging limits
$[-1, 1]$, power factor $\psi^{(B)} = 0$, retention efficiency $\kappa = 9/10$, state-of-charge
limits $[1, 5]$, initial state of charge $e(0) = 3$, and step duration $\tau = 1$. -/
noncomputable def witnessEnergyStorage : EnergyStorage ThreePhase where
  pMin := fun _ ↦ -1
  pMax := fun _ ↦ 1
  psi := fun _ ↦ 0
  kappa := fun _ ↦ 9 / 10
  eMin := fun _ ↦ 1
  eMax := fun _ ↦ 5
  eInit := fun _ ↦ 3
  tau := 1

/-- Concrete two-period ($T = 2$) HVAC unit on wye phases `ThreePhase` with power capacity
$\bar{P}^{(h)}(t) = 2$, power factor $\psi^{(h)} = 1/5$, indoor comfort limits $[20, 24]$, thermal
parameters $\alpha = 1/5$ and $\beta = -1/2$, outdoor temperature $H^{\mathrm{out}}(t) = 25$,
initial indoor temperature $H^{\mathrm{in}}(0) = 22$, and step duration $\tau = 1$. -/
noncomputable def witnessHVACUnit : HVACUnit ThreePhase 2 where
  pMax := fun _ _ ↦ 2
  psi := fun _ ↦ 1 / 5
  hMin := fun _ ↦ 20
  hMax := fun _ ↦ 24
  alpha := fun _ ↦ 1 / 5
  beta := fun _ ↦ -(1 / 2)
  hOut := fun _ _ ↦ 25
  hInit := fun _ ↦ 22
  tau := 1

/-- `witnessEnergyStorage` satisfies all physical well-formedness conditions. -/
theorem isWellFormedEnergyStorage_witnessEnergyStorage :
    IsWellFormedEnergyStorage witnessEnergyStorage := by
  rw [isWellFormedEnergyStorage_iff]
  refine ⟨by norm_num [witnessEnergyStorage], fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    norm_num [witnessEnergyStorage]

/-- Baseline three-phase two-period PV dispatch: PV injects $1$ on phase `a` at every period. -/
def witnessPVProfile₁ : ThreePhase → Fin 2 → ℝ
  | .phaseA, _ => 1
  | _, _ => 0

/-- Perturbed three-phase two-period PV dispatch: PV injects $1/2$ on phase `a` in each period. -/
noncomputable def witnessPVProfile₂ : ThreePhase → Fin 2 → ℝ
  | .phaseA, _ => 1 / 2
  | _, _ => 0

/-- Baseline three-phase two-period battery active power profile: $p^{(B)}_1(t) = 0$. -/
def witnessBatteryProfile₁ : ThreePhase → Fin 2 → ℝ := fun _ _ ↦ 0

/-- Perturbed three-phase two-period battery active power profile: $p^{(B)}_2(t) = -1/2$ on
phase `a`. -/
noncomputable def witnessBatteryProfile₂ : ThreePhase → Fin 2 → ℝ
  | .phaseA, _ => -(1 / 2)
  | _, _ => 0

/-- Common three-phase two-period HVAC active power profile: $p^{(h)}(t) = 1$ on phase `a`. -/
def witnessHVACProfile : ThreePhase → Fin 2 → ℝ
  | .phaseA, _ => 1
  | _, _ => 0

/-- `witnessPVProfile₁`, `witnessPVProfile₂`, and `witnessDeltaPVProfile` are feasible for their
respective wye and delta PV inverters. -/
theorem isPVFeasible_witnessProfiles :
    IsPVFeasible witnessPVInverter witnessPVProfile₁
        (pvReactiveFromActive witnessPVInverter witnessPVProfile₁) ∧
      IsPVFeasible witnessPVInverter witnessPVProfile₂
        (pvReactiveFromActive witnessPVInverter witnessPVProfile₂) ∧
      IsPVFeasible witnessDeltaPVInverter witnessDeltaPVProfile
        (pvReactiveFromActive witnessDeltaPVInverter witnessDeltaPVProfile) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isPVFeasible_pvReactiveFromActive_iff, isPVActiveBounded_iff]
    intro ph t; cases ph <;> fin_cases t <;> norm_num [witnessPVInverter, witnessPVProfile₁]
  · rw [isPVFeasible_pvReactiveFromActive_iff, isPVActiveBounded_iff]
    intro ph t; cases ph <;> fin_cases t <;> norm_num [witnessPVInverter, witnessPVProfile₂]
  · rw [isPVFeasible_pvReactiveFromActive_iff, isPVActiveBounded_iff]
    intro ph t; cases ph <;> fin_cases t <;>
      norm_num [witnessDeltaPVInverter, witnessDeltaPVProfile]

/-- Both `witnessBatteryProfile₁` and `witnessBatteryProfile₂` satisfy all charging rate, reactive
power-factor, and multi-period state-of-charge bounds for `witnessEnergyStorage`. -/
theorem isBatteryFeasibleFin_witnessProfiles :
    IsBatteryFeasibleFin witnessEnergyStorage witnessBatteryProfile₁
        (batteryReactiveFromActive witnessEnergyStorage witnessBatteryProfile₁) ∧
      IsBatteryFeasibleFin witnessEnergyStorage witnessBatteryProfile₂
        (batteryReactiveFromActive witnessEnergyStorage witnessBatteryProfile₂) := by
  constructor
  · rw [isBatteryFeasibleFin_iff, isBatteryRateBounded_iff, isBatteryReactiveLinked_iff,
      isBatterySoCBoundedFin_iff]
    refine ⟨fun ph t ↦ ?_, fun ph t ↦ batteryReactiveFromActive_apply _ _ ph t, fun ph t ↦ ?_⟩
    · cases ph <;> fin_cases t <;> norm_num [witnessEnergyStorage, witnessBatteryProfile₁]
    · rw [batterySoCFin_eq_closed_form]
      cases ph <;> fin_cases t <;>
        norm_num [Finset.sum_range_succ, extendFinProfile_apply_lt, witnessEnergyStorage,
          witnessBatteryProfile₁]
  · rw [isBatteryFeasibleFin_iff, isBatteryRateBounded_iff, isBatteryReactiveLinked_iff,
      isBatterySoCBoundedFin_iff]
    refine ⟨fun ph t ↦ ?_, fun ph t ↦ batteryReactiveFromActive_apply _ _ ph t, fun ph t ↦ ?_⟩
    · cases ph <;> fin_cases t <;> norm_num [witnessEnergyStorage, witnessBatteryProfile₂]
    · rw [batterySoCFin_eq_closed_form]
      cases ph <;> fin_cases t <;>
        norm_num [Finset.sum_range_succ, extendFinProfile_apply_lt, witnessEnergyStorage,
          witnessBatteryProfile₂]

/-- `witnessHVACProfile` satisfies all active rate, reactive power-factor, and multi-period indoor
comfort temperature bounds $[20, 24]$ for `witnessHVACUnit`. -/
theorem isHVACFeasibleFin_witnessHVACProfile :
    IsHVACFeasibleFin witnessHVACUnit witnessHVACProfile
      (hvacReactiveFromActive witnessHVACUnit witnessHVACProfile) := by
  rw [isHVACFeasibleFin_iff, isHVACRateBounded_iff, isHVACReactiveLinked_iff,
    isHVACTempBoundedFin_iff]
  refine ⟨fun ph t ↦ ?_, fun ph t ↦ hvacReactiveFromActive_apply _ _ ph t, fun ph t ↦ ?_⟩
  · cases ph <;> fin_cases t <;> norm_num [witnessHVACUnit, witnessHVACProfile]
  · rw [hvacIndoorTempFin_eq_autonomous_add_control, hvacAutonomousTemp_def]
    cases ph <;> fin_cases t <;>
      norm_num [Finset.sum_range_succ, extendFinProfile_apply_lt, witnessHVACUnit,
        witnessHVACProfile]

/-- Non-trivial delta active-power voltage sensitivity matrix coupling delta phase `ab` to wye
phase `a` at matching time steps with gain `1 / 200`. -/
noncomputable def witnessVoltageMatDP :
    Matrix (ThreePhase × Fin 2) (DeltaPhase × Fin 2) ℝ :=
  Matrix.of fun (ph, t) (dph, s) ↦
    if t = s ∧ ph = .phaseA ∧ dph = .phaseAB then (1 / 200 : ℝ) else 0

/-- Non-trivial wye active-power voltage sensitivity matrix
$\mathbf{M}^{(p)}_Y = \frac{1}{100} I$ on `ThreePhase × Fin 2`. -/
noncomputable def witnessVoltageMatYP :
    Matrix (ThreePhase × Fin 2) (ThreePhase × Fin 2) ℝ :=
  (1 / 100 : ℝ) • (1 : Matrix (ThreePhase × Fin 2) (ThreePhase × Fin 2) ℝ)

/-- Non-trivial wye reactive-power voltage sensitivity matrix
$\mathbf{M}^{(q)}_Y = \frac{1}{200} I$ on `ThreePhase × Fin 2`. -/
noncomputable def witnessVoltageMatYQ :
    Matrix (ThreePhase × Fin 2) (ThreePhase × Fin 2) ℝ :=
  (1 / 200 : ℝ) • (1 : Matrix (ThreePhase × Fin 2) (ThreePhase × Fin 2) ℝ)

/-- Two-period aggregation matrix
$\mathbf{D} : \mathrm{Matrix}\,(\mathrm{Fin}\,2)\,(\mathrm{Fin}\,6)\,\mathbb{R}$
summing net nodal active injection $p^{(B)}(t) - p^{(R)}(t) - p^{(h)}(t)$ at each time step
$t \in \{0, 1\}$ for the phase-`a` DER vector
$(p^{(B)}(0), p^{(B)}(1), p^{(R)}(0), p^{(R)}(1), p^{(h)}(0), p^{(h)}(1))$. -/
def witnessSubstationMatrix : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of ![![1, 0, -1, 0, -1, 0], ![0, 1, 0, -1, 0, -1]]

/-- Instantaneous DER rate box matrix $\begin{bmatrix} I_6 \\ -I_6 \end{bmatrix}$ encoding
$-1 \le p^{(B)}(t) \le 1$, $0 \le p^{(R)}(t) \le 2$, and $0 \le p^{(h)}(t) \le 2$. -/
def witnessBoxW : Matrix (Fin 6 ⊕ Fin 6) (Fin 6) ℝ :=
  compileBoxMatrix (1 : Matrix (Fin 6) (Fin 6) ℝ)

/-- Right-hand side vector for `witnessBoxW`. -/
def witnessBoxU : Fin 6 ⊕ Fin 6 → ℝ :=
  compileBoxRHS ![-1, -1, 0, 0, 0, 0] ![1, 1, 2, 2, 2, 2] 0

/-- Inter-temporal battery SoC coupling rows encoding $-23/10 \le p^{(B)}(0) \le 17/10$ and
$-257/100 \le \frac{9}{10} p^{(B)}(0) + p^{(B)}(1) \le 143/100$ (i.e. $1 \le e_a(t) \le 5$). -/
noncomputable def witnessSoCW : Matrix (Fin 2 ⊕ Fin 2) (Fin 6) ℝ :=
  compileBoxMatrix (Matrix.of ![![(1 : ℝ), 0, 0, 0, 0, 0], ![(9 : ℝ) / 10, 1, 0, 0, 0, 0]])

/-- Right-hand side vector for `witnessSoCW`. -/
noncomputable def witnessSoCU : Fin 2 ⊕ Fin 2 → ℝ :=
  compileBoxRHS ![-23 / 10, -257 / 100] ![17 / 10, 143 / 100] 0

/-- Linearized voltage-band rows encoding $-1/20 \le \mathbf{v}_a(t) - 1 \le 1/20$ under
`witnessVoltageMatYP` and `witnessVoltageMatYQ`. -/
noncomputable def witnessVoltW : Matrix (Fin 2 ⊕ Fin 2) (Fin 6) ℝ :=
  compileBoxMatrix (Matrix.of
    ![![(1 / 100 : ℝ), 0, -(21 / 2000), 0, -(11 / 1000), 0],
      ![0, (1 / 100 : ℝ), 0, -(21 / 2000), 0, -(11 / 1000)]])

/-- Right-hand side vector for `witnessVoltW`. -/
noncomputable def witnessVoltU : Fin 2 ⊕ Fin 2 → ℝ :=
  compileBoxRHS ![-1 / 20, -1 / 20] ![1 / 20, 1 / 20] 0

/-- Stacked polyhedral constraint matrix $\mathbf{W}$ combining DER rate limits, inter-temporal
battery state-of-charge coupling rows, and linearized multiphase voltage magnitude bounds. -/
noncomputable def witnessFeederW :
    Matrix (((Fin 6 ⊕ Fin 6) ⊕ (Fin 2 ⊕ Fin 2)) ⊕ (Fin 2 ⊕ Fin 2)) (Fin 6) ℝ :=
  stackConstraintMatrix (stackConstraintMatrix witnessBoxW witnessSoCW) witnessVoltW

/-- Stacked polyhedral right-hand side vector $\mathbf{u}$ for `witnessFeederW`. -/
noncomputable def witnessFeederU :
    ((Fin 6 ⊕ Fin 6) ⊕ (Fin 2 ⊕ Fin 2)) ⊕ (Fin 2 ⊕ Fin 2) → ℝ :=
  stackConstraintRHS (stackConstraintRHS witnessBoxU witnessSoCU) witnessVoltU

/-- Projection from coupled feeder feasibility `(witnessFeederW, witnessFeederU)` to its
instantaneous DER rate box `(witnessBoxW, witnessBoxU)`. -/
lemma isCompactDERFeasible_witnessBox_of_witnessFeeder {p : Fin 6 → ℝ}
    (hp : IsCompactDERFeasible witnessFeederW witnessFeederU p) :
    IsCompactDERFeasible witnessBoxW witnessBoxU p := by
  rw [witnessFeederW, witnessFeederU, isCompactDERFeasible_stackConstraint_iff,
    isCompactDERFeasible_stackConstraint_iff] at hp
  exact hp.1.1

/-- The stacked feeder polyhedron `witnessFeederW *ᵥ p ≤ witnessFeederU` has trivial recession
cone `{0}`. -/
theorem recession_eq_zero_witnessFeederW :
    ∀ r : Fin 6 → ℝ, witnessFeederW *ᵥ r ≤ 0 → r = 0 :=
  recession_eq_zero_of_stack_left witnessVoltW
    (recession_eq_zero_of_stack_left witnessSoCW recession_eq_zero_compileBox_one)

/-- The coupled feeder polyhedron `Matrix.matrixPolyhedron witnessFeederW witnessFeederU` is
metrically bounded. -/
theorem isBounded_witnessFeeder :
    Bornology.IsBounded (Matrix.matrixPolyhedron witnessFeederW witnessFeederU) :=
  isBounded_matrixPolyhedron_of_forall_mulVec_le_zero witnessFeederU
    recession_eq_zero_witnessFeederW

/-- Zero DER dispatch `0 : Fin 6 → ℝ` is feasible on the coupled feeder `(witnessFeederW,
witnessFeederU)`. -/
lemma isCompactDERFeasible_witnessFeeder_zero :
    IsCompactDERFeasible witnessFeederW witnessFeederU 0 := by
  rw [witnessFeederW, witnessFeederU, isCompactDERFeasible_stackConstraint_iff,
    isCompactDERFeasible_stackConstraint_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [witnessBoxW, witnessBoxU, isCompactDERFeasible_compileBox_iff]
    constructor <;> (intro i; fin_cases i <;> norm_num [Matrix.mulVec_zero])
  · rw [witnessSoCW, witnessSoCU, isCompactDERFeasible_compileBox_iff]
    constructor <;> (intro i; fin_cases i <;> norm_num [Matrix.mulVec_zero])
  · rw [witnessVoltW, witnessVoltU, isCompactDERFeasible_compileBox_iff]
    constructor <;> (intro i; fin_cases i <;> norm_num [Matrix.mulVec_zero])

/-- Baseline DER dispatch `![0, 0, 1, 1, 1, 1]` is feasible on `(witnessFeederW,
witnessFeederU)`. -/
lemma isCompactDERFeasible_witnessFeeder_baseline :
    IsCompactDERFeasible witnessFeederW witnessFeederU ![(0 : ℝ), 0, 1, 1, 1, 1] := by
  rw [witnessFeederW, witnessFeederU, isCompactDERFeasible_stackConstraint_iff,
    isCompactDERFeasible_stackConstraint_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [witnessBoxW, witnessBoxU, isCompactDERFeasible_compileBox_iff]
    constructor <;> (intro i; fin_cases i <;> norm_num [Matrix.one_mulVec])
  · rw [witnessSoCW, witnessSoCU, isCompactDERFeasible_compileBox_iff]
    constructor <;>
      (intro i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_six])
  · rw [witnessVoltW, witnessVoltU, isCompactDERFeasible_compileBox_iff]
    constructor <;>
      (intro i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_six])

/-- Non-degenerate three-phase multi-period disaggregation theorem: the compiled feeder polyhedron
`(witnessFeederW, witnessFeederU)` is bounded and admits two distinct feasible DER dispatch vectors
$\mathbf{p}_1 \ne \mathbf{p}_2$ satisfying $\mathbf{W}\mathbf{p}_i \le \mathbf{u}$, all three-phase
PV, battery SoC, and HVAC comfort constraints, and non-trivial linearized voltage magnitude bounds
$[95/100, 105/100]$, while realizing the exact same aggregate substation active power profile
$\mathbf{D}\mathbf{p}_1 + \mathbf{b} = \mathbf{D}\mathbf{p}_2 + \mathbf{b}$. -/
theorem exists_twoPeriodFeeder_distinct_disaggregations (b : Fin 2 → ℝ) :
    witnessVoltageMatDP ≠ 0 ∧
      witnessVoltageMatYP ≠ 0 ∧
      witnessVoltageMatYQ ≠ 0 ∧
      Bornology.IsBounded (Matrix.matrixPolyhedron witnessFeederW witnessFeederU) ∧
      ∃ p₁ p₂ : Fin 6 → ℝ,
        p₁ ≠ p₂ ∧
        IsCompactDERFeasible witnessFeederW witnessFeederU p₁ ∧
        IsCompactDERFeasible witnessFeederW witnessFeederU p₂ ∧
        IsVoltageMagBounded (fun _ : ThreePhase × Fin 2 ↦ (95 : ℝ) / 100)
          (fun _ : ThreePhase × Fin 2 ↦ (105 : ℝ) / 100)
          (linearVoltageMag witnessVoltageMatDP
            (0 : Matrix (ThreePhase × Fin 2) (DeltaPhase × Fin 2) ℝ)
            witnessVoltageMatYP witnessVoltageMatYQ (fun _ ↦ 1)
            (fun (dph, t) ↦ nodalActiveInjection 0 (witnessDeltaPVProfile dph t) 0 0)
            (fun (dph, t) ↦ nodalReactiveInjection 0
              (pvReactiveFromActive witnessDeltaPVInverter witnessDeltaPVProfile dph t) 0 0)
            (fun (ph, t) ↦ nodalActiveInjection (witnessBatteryProfile₁ ph t)
              (witnessPVProfile₁ ph t) (witnessHVACProfile ph t) 0)
            (fun (ph, t) ↦ nodalReactiveInjection
              (batteryReactiveFromActive witnessEnergyStorage witnessBatteryProfile₁ ph t)
              (pvReactiveFromActive witnessPVInverter witnessPVProfile₁ ph t)
              (hvacReactiveFromActive witnessHVACUnit witnessHVACProfile ph t) 0)) ∧
        IsVoltageMagBounded (fun _ : ThreePhase × Fin 2 ↦ (95 : ℝ) / 100)
          (fun _ : ThreePhase × Fin 2 ↦ (105 : ℝ) / 100)
          (linearVoltageMag witnessVoltageMatDP
            (0 : Matrix (ThreePhase × Fin 2) (DeltaPhase × Fin 2) ℝ)
            witnessVoltageMatYP witnessVoltageMatYQ (fun _ ↦ 1)
            (fun (dph, t) ↦ nodalActiveInjection 0 (witnessDeltaPVProfile dph t) 0 0)
            (fun (dph, t) ↦ nodalReactiveInjection 0
              (pvReactiveFromActive witnessDeltaPVInverter witnessDeltaPVProfile dph t) 0 0)
            (fun (ph, t) ↦ nodalActiveInjection (witnessBatteryProfile₂ ph t)
              (witnessPVProfile₂ ph t) (witnessHVACProfile ph t) 0)
            (fun (ph, t) ↦ nodalReactiveInjection
              (batteryReactiveFromActive witnessEnergyStorage witnessBatteryProfile₂ ph t)
              (pvReactiveFromActive witnessPVInverter witnessPVProfile₂ ph t)
              (hvacReactiveFromActive witnessHVACUnit witnessHVACProfile ph t) 0)) ∧
        aggregateSubstationPower witnessSubstationMatrix b p₁ =
          aggregateSubstationPower witnessSubstationMatrix b p₂ ∧
        aggregateSubstationPower witnessSubstationMatrix b p₁ ∈
          feasibleAggregateSet witnessSubstationMatrix b witnessFeederW witnessFeederU := by
  refine ⟨?_, ?_, ?_, isBounded_witnessFeeder, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h (.phaseA, 0)) (.phaseAB, 0)
    norm_num [witnessVoltageMatDP] at h00
  · intro h
    have h00 := congrFun (congrFun h (.phaseA, 0)) (.phaseA, 0)
    norm_num [witnessVoltageMatYP] at h00
  · intro h
    have h00 := congrFun (congrFun h (.phaseA, 0)) (.phaseA, 0)
    norm_num [witnessVoltageMatYQ] at h00
  let p₁ : Fin 6 → ℝ := ![(0 : ℝ), 0, 1, 1, 1, 1]
  let p₂ : Fin 6 → ℝ := ![-(1 / 2 : ℝ), -(1 / 2), 1 / 2, 1 / 2, 1, 1]
  have hp₁_feas : IsCompactDERFeasible witnessFeederW witnessFeederU p₁ :=
    isCompactDERFeasible_witnessFeeder_baseline
  have hp₂_feas : IsCompactDERFeasible witnessFeederW witnessFeederU p₂ := by
    rw [witnessFeederW, witnessFeederU, isCompactDERFeasible_stackConstraint_iff,
      isCompactDERFeasible_stackConstraint_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [witnessBoxW, witnessBoxU, isCompactDERFeasible_compileBox_iff]
      constructor <;> (intro i; fin_cases i <;> norm_num [p₂, Matrix.one_mulVec])
    · rw [witnessSoCW, witnessSoCU, isCompactDERFeasible_compileBox_iff]
      constructor <;>
        (intro i; fin_cases i <;> norm_num [p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_six])
    · rw [witnessVoltW, witnessVoltU, isCompactDERFeasible_compileBox_iff]
      constructor <;>
        (intro i; fin_cases i <;> norm_num [p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_six])
  refine ⟨p₁, p₂, ?_, hp₁_feas, hp₂_feas, ?_, ?_, ?_,
    mem_feasibleAggregateSet_iff.mpr ⟨p₁, rfl, hp₁_feas⟩⟩
  · intro h
    have h0 : p₁ 0 = p₂ 0 := congrFun h 0
    norm_num [p₁, p₂] at h0
  · rw [isVoltageMagBounded_iff_forall]
    rintro ⟨ph, t⟩
    rw [linearVoltageMag_apply]
    have hdp :
        (witnessVoltageMatDP *ᵥ
          fun (x : DeltaPhase × Fin 2) ↦
            nodalActiveInjection 0 (witnessDeltaPVProfile x.1 x.2) 0 0) (ph, t) =
          if ph = .phaseA then -(1 / 200 : ℝ) else 0 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, witnessVoltageMatDP,
        Matrix.of_apply, nodalActiveInjection_apply]
      cases ph <;> fin_cases t <;>
        norm_num [Fin.sum_univ_two, Fintype.sum_unique, witnessDeltaPVProfile]
    have hdp_bound : -(1 / 200 : ℝ) ≤ (witnessVoltageMatDP *ᵥ
        fun (x : DeltaPhase × Fin 2) ↦
          nodalActiveInjection 0 (witnessDeltaPVProfile x.1 x.2) 0 0) (ph, t) ∧
        (witnessVoltageMatDP *ᵥ
          fun (x : DeltaPhase × Fin 2) ↦
            nodalActiveInjection 0 (witnessDeltaPVProfile x.1 x.2) 0 0) (ph, t) ≤ 0 := by
      rw [hdp]; split_ifs <;> norm_num
    have hwy :
        (witnessVoltageMatYP *ᵥ (fun (x : ThreePhase × Fin 2) ↦
          nodalActiveInjection (witnessBatteryProfile₁ x.1 x.2)
            (witnessPVProfile₁ x.1 x.2) (witnessHVACProfile x.1 x.2) 0)) (ph, t) +
        (witnessVoltageMatYQ *ᵥ (fun (x : ThreePhase × Fin 2) ↦
          nodalReactiveInjection
            (batteryReactiveFromActive witnessEnergyStorage witnessBatteryProfile₁ x.1 x.2)
            (pvReactiveFromActive witnessPVInverter witnessPVProfile₁ x.1 x.2)
            (hvacReactiveFromActive witnessHVACUnit witnessHVACProfile x.1 x.2) 0)) (ph, t) +
        1 ∈ Set.Icc ((96 : ℝ) / 100) ((104 : ℝ) / 100) := by
      rw [Set.mem_Icc]
      cases ph <;> fin_cases t <;>
        norm_num [witnessVoltageMatYP, witnessVoltageMatYQ, Matrix.smul_mulVec,
          Matrix.one_mulVec, nodalActiveInjection_apply, nodalReactiveInjection_apply,
          pvReactiveFromActive_apply, batteryReactiveFromActive_apply, hvacReactiveFromActive_apply,
          witnessBatteryProfile₁, witnessPVProfile₁, witnessHVACProfile,
          witnessEnergyStorage, witnessPVInverter, witnessHVACUnit]
    simp only [Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    simp only [Set.mem_Icc] at hwy
    exact ⟨by linarith [hdp_bound.1, hwy.1], by linarith [hdp_bound.2, hwy.2]⟩
  · rw [isVoltageMagBounded_iff_forall]
    rintro ⟨ph, t⟩
    rw [linearVoltageMag_apply]
    have hdp :
        (witnessVoltageMatDP *ᵥ
          fun (x : DeltaPhase × Fin 2) ↦
            nodalActiveInjection 0 (witnessDeltaPVProfile x.1 x.2) 0 0) (ph, t) =
          if ph = .phaseA then -(1 / 200 : ℝ) else 0 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, witnessVoltageMatDP,
        Matrix.of_apply, nodalActiveInjection_apply]
      cases ph <;> fin_cases t <;>
        norm_num [Fin.sum_univ_two, Fintype.sum_unique, witnessDeltaPVProfile]
    have hdp_bound : -(1 / 200 : ℝ) ≤ (witnessVoltageMatDP *ᵥ
        fun (x : DeltaPhase × Fin 2) ↦
          nodalActiveInjection 0 (witnessDeltaPVProfile x.1 x.2) 0 0) (ph, t) ∧
        (witnessVoltageMatDP *ᵥ
          fun (x : DeltaPhase × Fin 2) ↦
            nodalActiveInjection 0 (witnessDeltaPVProfile x.1 x.2) 0 0) (ph, t) ≤ 0 := by
      rw [hdp]; split_ifs <;> norm_num
    have hwy :
        (witnessVoltageMatYP *ᵥ (fun (x : ThreePhase × Fin 2) ↦
          nodalActiveInjection (witnessBatteryProfile₂ x.1 x.2)
            (witnessPVProfile₂ x.1 x.2) (witnessHVACProfile x.1 x.2) 0)) (ph, t) +
        (witnessVoltageMatYQ *ᵥ (fun (x : ThreePhase × Fin 2) ↦
          nodalReactiveInjection
            (batteryReactiveFromActive witnessEnergyStorage witnessBatteryProfile₂ x.1 x.2)
            (pvReactiveFromActive witnessPVInverter witnessPVProfile₂ x.1 x.2)
            (hvacReactiveFromActive witnessHVACUnit witnessHVACProfile x.1 x.2) 0)) (ph, t) +
        1 ∈ Set.Icc ((96 : ℝ) / 100) ((104 : ℝ) / 100) := by
      rw [Set.mem_Icc]
      cases ph <;> fin_cases t <;>
        norm_num [witnessVoltageMatYP, witnessVoltageMatYQ, Matrix.smul_mulVec,
          Matrix.one_mulVec, nodalActiveInjection_apply, nodalReactiveInjection_apply,
          pvReactiveFromActive_apply, batteryReactiveFromActive_apply, hvacReactiveFromActive_apply,
          witnessBatteryProfile₂, witnessPVProfile₂, witnessHVACProfile,
          witnessEnergyStorage, witnessPVInverter, witnessHVACUnit]
    simp only [Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    simp only [Set.mem_Icc] at hwy
    exact ⟨by linarith [hdp_bound.1, hwy.1], by linarith [hdp_bound.2, hwy.2]⟩
  · ext t
    fin_cases t <;>
      simp [aggregateSubstationPower_apply, witnessSubstationMatrix, p₁, p₂] <;>
      norm_num

/-! ### 2. End-to-end cost-curve synthesis on the coupled feeder (`witnessFeederW`) -/

/-- **End-to-end Section II $\to$ Section III coupled feeder cost-curve theorem**: on the full
coupled two-period ($T = 2$) multiphase feeder aggregation instance `(witnessSubstationMatrix, 0,
witnessFeederW, witnessFeederU)` (combining DER rate limits, inter-temporal battery SoC coupling,
and linearized voltage magnitude bounds) with $0 < c_b = 1 < c_s = 2$:
1. `Matrix.matrixPolyhedron witnessFeederW witnessFeederU` is nonempty and metrically bounded;
2. The substation power box bounds satisfy `aggPowerLower < aggPowerUpper` at every time slot
   $t \in \{0, 1\}$, so `0 < boxVolume`;
3. Both $\mathcal{D}^+$ and $\mathcal{D}$ are nonempty and $\mathcal{I} =
   \mathrm{extremePoints}(\mathcal{D})$ is finite;
4. The linear cost curve $(\mathbf{y}, z) = (\mathbf{1}, 16)$ is robustly feasible over both
   $\mathcal{D}^+$ and $\mathcal{D}$ and admits dual multipliers $(\boldsymbol{\lambda},
   \boldsymbol{\mu})$ satisfying the single-stage LP `IsSingleStageLPFeasible`;
5. For every $\alpha \ge 0$, the concave quadratic cost curve
   $q(\mathbf{p}^0) = -\alpha \|\mathbf{p}^0\|^2 + (1 + 10\alpha)\mathbf{1}^\top \mathbf{p}^0 +
   (16 + 150\alpha)$ is robustly feasible over both $\mathcal{D}^+$ and $\mathcal{D}$ and
   satisfies `IsExtremePointQuadFeasible`. -/
theorem exists_twoPeriodFeeder_cost_curves {alpha : ℝ} (halpha : 0 ≤ alpha) :
    let D := witnessSubstationMatrix
    let W := witnessFeederW
    let u := witnessFeederU
    Bornology.IsBounded (Matrix.matrixPolyhedron W u) ∧
    (∀ t : Fin 2, aggPowerLower D 0 W u t < aggPowerUpper D 0 W u t) ∧
    0 < boxVolume (aggPowerLower D 0 W u) (aggPowerUpper D 0 W u) ∧
    (orthogDisaggSet D 0 W u).Nonempty ∧
    (polyDisaggSet D 0 W u).Nonempty ∧
    (Set.extremePoints ℝ (polyDisaggSet D 0 W u)).Finite ∧
    IsRobustLinearFeasibleOrthog D 0 W u 1 2 (onesVec (Fin 2)) 16 ∧
    IsRobustLinearFeasible D 0 W u 1 2 (onesVec (Fin 2)) 16 ∧
    (∃ lam mu, IsSingleStageLPFeasible D 0 W u 1 2 (onesVec (Fin 2)) 16 lam mu) ∧
    IsRobustQuadFeasibleOrthog D 0 W u 1 2
      ((-alpha) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1 + 10 * alpha) (16 + 150 * alpha) ∧
    IsRobustQuadFeasible D 0 W u 1 2
      ((-alpha) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1 + 10 * alpha) (16 + 150 * alpha) ∧
    IsExtremePointQuadFeasible D 0 W u 1 2
      ((-alpha) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1 + 10 * alpha) (16 + 150 * alpha) := by
  intro D W u
  have hp_zero : IsCompactDERFeasible W u 0 := isCompactDERFeasible_witnessFeeder_zero
  have hp_base : IsCompactDERFeasible W u ![(0 : ℝ), 0, 1, 1, 1, 1] :=
    isCompactDERFeasible_witnessFeeder_baseline
  have hbox_lt : ∀ t : Fin 2, aggPowerLower D 0 W u t < aggPowerUpper D 0 W u t := by
    intro t
    refine aggPowerLower_lt_aggPowerUpper_of_lt isBounded_witnessFeeder hp_base hp_zero ?_
    fin_cases t <;>
      simp [D, witnessSubstationMatrix, aggregateSubstationPower_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_six]
  have hne_poly : (polyDisaggSet D 0 W u).Nonempty :=
    (polyDisaggSet_nonempty_iff_exists_mulVec_le D 0 W u).mpr
      ⟨0, isCompactDERFeasible_iff.mp hp_zero⟩
  have hne_orthog : (orthogDisaggSet D 0 W u).Nonempty :=
    (orthogDisaggSet_nonempty_iff_polyDisaggSet_nonempty D 0 W u).mpr hne_poly
  have hD00 : D 0 0 = 1 := rfl
  have hD01 : D 0 1 = 0 := rfl
  have hD02 : D 0 2 = -1 := rfl
  have hD03 : D 0 3 = 0 := rfl
  have hD04 : D 0 4 = -1 := rfl
  have hD05 : D 0 5 = 0 := rfl
  have hD10 : D 1 0 = 0 := rfl
  have hD11 : D 1 1 = 1 := rfl
  have hD12 : D 1 2 = 0 := rfl
  have hD13 : D 1 3 = -1 := rfl
  have hD14 : D 1 4 = 0 := rfl
  have hD15 : D 1 5 = -1 := rfl
  have hlin_poly : IsRobustLinearFeasible D 0 W u 1 2 (onesVec (Fin 2)) 16 := by
    rw [isRobustLinearFeasible_iff]
    rintro ⟨p0, pG, pL⟩ hw
    obtain ⟨hp0, hW, _, hpL⟩ := mem_polyDisaggSet_iff.mp hw
    have hbox_feas : IsCompactDERFeasible witnessBoxW witnessBoxU (pG - pL) :=
      isCompactDERFeasible_witnessBox_of_witnessFeeder (isCompactDERFeasible_iff.mpr hW)
    have hbox : (![(-1 : ℝ), -1, 0, 0, 0, 0]) ≤
        (1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ (pG - pL) + 0 ∧
        (1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ (pG - pL) + 0 ≤ ![(1 : ℝ), 1, 2, 2, 2, 2] := by
      rwa [witnessBoxW, witnessBoxU, isCompactDERFeasible_compileBox_iff] at hbox_feas
    have hp_low := hbox.1
    have hp_up := hbox.2
    simp only [Matrix.one_mulVec, add_zero, Pi.le_def, Pi.sub_apply] at hp_low hp_up
    have h0 : (-1 : ℝ) ≤ pG 0 - pL 0 := by simpa using hp_low 0
    have h1 : (-1 : ℝ) ≤ pG 1 - pL 1 := by simpa using hp_low 1
    have h2 : pG 2 - pL 2 ≤ 2 := by simpa using hp_up 2
    have h3 : pG 3 - pL 3 ≤ 2 := by simpa using hp_up 3
    have h4 : pG 4 - pL 4 ≤ 2 := by simpa using hp_up 4
    have h5 : pG 5 - pL 5 ≤ 2 := by simpa using hp_up 5
    have hp0_0 : p0 0 = (pG 0 - pL 0) - (pG 2 - pL 2) - (pG 4 - pL 4) := by
      have ht := congrFun hp0 0
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, mulVec, dotProduct, Fin.sum_univ_six,
        Pi.sub_apply, hD00, hD01, hD02, hD03, hD04, hD05] at ht
      linarith
    have hp0_1 : p0 1 = (pG 1 - pL 1) - (pG 3 - pL 3) - (pG 5 - pL 5) := by
      have ht := congrFun hp0 1
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, mulVec, dotProduct, Fin.sum_univ_six,
        Pi.sub_apply, hD10, hD11, hD12, hD13, hD14, hD15] at ht
      linarith
    have hpL0 : 0 ≤ pL 0 := hpL 0
    have hpL1 : 0 ≤ pL 1 := hpL 1
    have hpL2 : 0 ≤ pL 2 := hpL 2
    have hpL3 : 0 ≤ pL 3 := hpL 3
    have hpL4 : 0 ≤ pL 4 := hpL 4
    have hpL5 : 0 ≤ pL 5 := hpL 5
    simp only [customerPayment_eq_sum, linearCostCurve_apply, dotProduct_onesVec, Fin.sum_univ_two,
      Fin.sum_univ_six, hp0_0, hp0_1]
    linarith
  have hQpsd : (-((-alpha) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef := by
    have heq : -((-alpha) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        alpha • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; simp
    rw [heq]
    exact Matrix.PosDef.one.posSemidef.smul halpha
  have hquad_poly :
      IsRobustQuadFeasible D 0 W u 1 2
        ((-alpha) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1 + 10 * alpha)
        (16 + 150 * alpha) := by
    rw [isRobustQuadFeasible_iff]
    refine ⟨hQpsd, fun w hw ↦ ?_⟩
    have hlin_w := (isRobustLinearFeasible_iff.mp hlin_poly) w hw
    obtain ⟨hp0, hW, _, _⟩ := mem_polyDisaggSet_iff.mp hw
    have hbox_feas : IsCompactDERFeasible witnessBoxW witnessBoxU (w.2.1 - w.2.2) :=
      isCompactDERFeasible_witnessBox_of_witnessFeeder (isCompactDERFeasible_iff.mpr hW)
    have hbox : (![(-1 : ℝ), -1, 0, 0, 0, 0]) ≤
        (1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ (w.2.1 - w.2.2) + 0 ∧
        (1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ (w.2.1 - w.2.2) + 0 ≤ ![(1 : ℝ), 1, 2, 2, 2, 2] := by
      rwa [witnessBoxW, witnessBoxU, isCompactDERFeasible_compileBox_iff] at hbox_feas
    have hp_low := hbox.1
    have hp_up := hbox.2
    simp only [Matrix.one_mulVec, add_zero, Pi.le_def, Pi.sub_apply] at hp_low hp_up
    have h0_l : (-1 : ℝ) ≤ w.2.1 0 - w.2.2 0 := by simpa using hp_low 0
    have h0_u : w.2.1 0 - w.2.2 0 ≤ 1 := by simpa using hp_up 0
    have h1_l : (-1 : ℝ) ≤ w.2.1 1 - w.2.2 1 := by simpa using hp_low 1
    have h1_u : w.2.1 1 - w.2.2 1 ≤ 1 := by simpa using hp_up 1
    have h2_l : (0 : ℝ) ≤ w.2.1 2 - w.2.2 2 := by simpa using hp_low 2
    have h2_u : w.2.1 2 - w.2.2 2 ≤ 2 := by simpa using hp_up 2
    have h3_l : (0 : ℝ) ≤ w.2.1 3 - w.2.2 3 := by simpa using hp_low 3
    have h3_u : w.2.1 3 - w.2.2 3 ≤ 2 := by simpa using hp_up 3
    have h4_l : (0 : ℝ) ≤ w.2.1 4 - w.2.2 4 := by simpa using hp_low 4
    have h4_u : w.2.1 4 - w.2.2 4 ≤ 2 := by simpa using hp_up 4
    have h5_l : (0 : ℝ) ≤ w.2.1 5 - w.2.2 5 := by simpa using hp_low 5
    have h5_u : w.2.1 5 - w.2.2 5 ≤ 2 := by simpa using hp_up 5
    have hp0_0 : w.1 0 = (w.2.1 0 - w.2.2 0) - (w.2.1 2 - w.2.2 2) - (w.2.1 4 - w.2.2 4) := by
      have ht := congrFun hp0 0
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, mulVec, dotProduct, Fin.sum_univ_six,
        Pi.sub_apply, hD00, hD01, hD02, hD03, hD04, hD05] at ht
      linarith
    have hp0_1 : w.1 1 = (w.2.1 1 - w.2.2 1) - (w.2.1 3 - w.2.2 3) - (w.2.1 5 - w.2.2 5) := by
      have ht := congrFun hp0 1
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, mulVec, dotProduct, Fin.sum_univ_six,
        Pi.sub_apply, hD10, hD11, hD12, hD13, hD14, hD15] at ht
      linarith
    have hsq0 : (w.1 0) ^ 2 ≤ 25 := by nlinarith
    have hsq1 : (w.1 1) ^ 2 ≤ 25 := by nlinarith
    have hsum0 : -5 ≤ w.1 0 := by linarith
    have hsum1 : -5 ≤ w.1 1 := by linarith
    have hquad_eval :
        quadCostCurve ((-alpha) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun _ ↦ 1 + 10 * alpha) (16 + 150 * alpha) w.1 =
        linearCostCurve (onesVec (Fin 2)) 16 w.1 +
          alpha *
            ((25 - (w.1 0) ^ 2) + (25 - (w.1 1) ^ 2) + 10 * (w.1 0 + 5) + 10 * (w.1 1 + 5)) := by
      simp only [quadCostCurve_apply, linearCostCurve_apply, dotProduct, Fin.sum_univ_two,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, onesVec_apply]
      ring
    have hbonus :
        0 ≤ alpha *
          ((25 - (w.1 0) ^ 2) + (25 - (w.1 1) ^ 2) + 10 * (w.1 0 + 5) + 10 * (w.1 1 + 5)) :=
      mul_nonneg halpha (by linarith)
    rw [hquad_eval]
    linarith
  exact ⟨isBounded_witnessFeeder, hbox_lt, boxVolume_pos hbox_lt, hne_orthog, hne_poly,
    finite_extremePoints_polyDisaggSet D 0 W u, hlin_poly.to_orthog, hlin_poly,
    (isRobustLinearFeasible_iff_exists_isSingleStageLPFeasible hne_poly 1 2 _ _).mp hlin_poly,
    hquad_poly.to_orthog, hquad_poly,
    (isRobustQuadFeasible_iff_isExtremePointQuadFeasible_of_isBounded
      isBounded_witnessFeeder (by norm_num) _ _ _).mp hquad_poly⟩

/-! ### 3. Section IV-A Equation (35a) printed matrix witness -/

/-- The $4 \times 4$ quadratic coefficient matrix printed in Equation (35a) of `arXiv:2207.12685v1`
(lines 812–818). -/
noncomputable def printedSimQuadMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (10 : ℝ) ^ (-6 : ℤ) • Matrix.of
    ![![0.52, 0.05, 0.06, 0.06],
      ![0.05, 0.07, 0.01, 0],
      ![0.06, 0.01, 0.04, 0.01],
      ![0.06, 0, 0.01, 0.04]]

/-- **Source erratum witness for Equation (35a)**: the $4 \times 4$ matrix `printedSimQuadMatrix`
printed in Equation (35a) (lines 812–818 of `arXiv:2207.12685v1`) has strictly positive diagonal
entry $Q_{00} = 0.52 \times 10^{-6} > 0$ and hence is **not** negative semidefinite
(`¬ (-printedSimQuadMatrix).PosSemidef`). -/
theorem printedSimQuadMatrix_not_negSemidef :
    ¬ (-printedSimQuadMatrix).PosSemidef := by
  intro hpsd
  have hdiag : 0 ≤ -printedSimQuadMatrix 0 0 := hpsd.diag_nonneg (i := (0 : Fin 4))
  dsimp [printedSimQuadMatrix] at hdiag
  change 0 ≤ -((10 : ℝ) ^ (-6 : ℤ) * 0.52) at hdiag
  norm_num at hdiag

/-- **Sign repair for Equation (35a)**: the printed matrix `printedSimQuadMatrix` itself is
positive semidefinite, so restoring the omitted leading minus sign (`-printedSimQuadMatrix`) yields
a valid concave curvature matrix `(-(-printedSimQuadMatrix)).PosSemidef`. -/
theorem printedSimQuadMatrix_posSemidef :
    printedSimQuadMatrix.PosSemidef := by
  have hHerm : printedSimQuadMatrix.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [printedSimQuadMatrix]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hq :
      star v ⬝ᵥ (printedSimQuadMatrix *ᵥ v) =
        (10 : ℝ) ^ (-6 : ℤ) * ((1 / 100 : ℝ) * (
          17 * (v 0) ^ 2 + (v 1) ^ 2 + 5 * (v 0 + v 1) ^ 2 + (v 1 + v 2) ^ 2 +
            (v 2 + v 3) ^ 2 + 2 * (3 * v 0 + v 2) ^ 2 + 3 * (2 * v 0 + v 3) ^ 2)) := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, printedSimQuadMatrix,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    ring
  rw [hq]
  positivity

end Papers.arxiv_2207_12685
