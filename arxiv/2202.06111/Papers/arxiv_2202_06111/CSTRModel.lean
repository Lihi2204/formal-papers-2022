module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamin Decardi-Nelson and Jinfeng Liu, "An efficient implementation of graph-based invariant
set algorithm for constrained nonlinear dynamical systems", arXiv:2202.06111 (v1),
https://arxiv.org/abs/2202.06111. Original paper copyright (c) 2022 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_06111.AdaptiveSubdivision

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nonlinear Continuously Stirred Tank Reactor (CSTR) Benchmark and GIS Instantiation

Formalization of Section 4 (, Equation 3a–3b ,
Table 2 ) of Benjamin Decardi-Nelson and Jinfeng Liu, *An efficient
implementation of graph-based invariant set algorithm for constrained nonlinear dynamical systems*
(`arXiv:2202.06111v1`):

1. **Physical parameters, state/input constraints, and discretized dynamics**:
   exact parameters (`q = 100`, `V = 100`, `c_Af = 1`, `T_f = 350`, `E/R = 8750`,
   `k_0 = 7.2 × 10^10`, `-ΔH = 5 × 10^4`, `UA = 5 × 10^4`, `c_p = 0.239`, `ρ = 1000`),
   forward Euler step size `h = 0.1`, box constraints `X = [0, 1] × [345, 355]` (`cstrStateSet`)
   and `U = [285, 315]` (`cstrInputSet`), continuous-time ODE `cstrContRhs`, and discrete-time
   transition map `cstrEulerStep`.
2. **Smoothness, nontrivial control invariance, and finite-time exit**:
   smoothness `ContDiffOn ℝ ⊤` on `X × U`, exact analytical steady state
   `(c_A^*, 350)` belonging to `largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet`
   (establishing nonemptiness of `R_X`), and explicit one-step constraint exit from `(0, 345)`
   for every admissible coolant temperature `u ∈ U` (establishing `R_X ⊂neq X`).
3. **Standard and adaptive GIS convergence on the CSTR model**:
   direct instantiation of exact intersection convergence
   (`iInter_coveringUnion_gisSubdivideIter_cstr_eq`), open-neighborhood convergence
   (`exists_coveringUnion_gisSubdivideIter_cstr_subset_of_isOpen`), and adaptive
   outer-approximation preservation (`largestControlInvariantSet_cstr_subset_adaptiveGisIter`).

## Main declarations

- **Model & constraints**: `cstrDilutionRate`, `cstrThermalRxnFactor`, `cstrHeatTransferFactor`,
  `cstrPreExp`, `cstrActTemp`, `cstrStepSize`, `cstrBoxX`, `cstrBoxU`, `cstrStateSet`,
  `cstrInputSet`, `cstrContRhs`, `cstrEulerStep`.
- **Smoothness & invariant set structure**: `contDiffOn_cstrEulerStep`,
  `continuousOn_cstrEulerStep`, `cstrSteadyCA`, `cstrSteadyTc`, `cstrSteadyState`,
  `cstrSteadyInput`, `cstrSteadyState_mem_largestControlInvariantSet`,
  `cstrExitState_mem_diff_largestControlInvariantSet`.
- **GIS convergence on CSTR**: `iInter_coveringUnion_gisSubdivideIter_cstr_eq`,
  `exists_coveringUnion_gisSubdivideIter_cstr_subset_of_isOpen`,
  `largestControlInvariantSet_cstr_subset_adaptiveGisIter`.

## Source correspondence

- `main.tex` (`arXiv:2202.06111v1`), Section 4,
  Section 4.1 (, , lines 438–466),
  Section 4.2 (lines 468–493), and Section 4.3 (lines 496–504).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2202_06111

/-! ### 1. CSTR Parameters, Box Constraints, and Discretized State-Space Model -/

section ModelDefinition

/-- Dilution rate `q / V = 100.0 / 100.0 = 1` (`min⁻¹`). -/
def cstrDilutionRate : ℝ := 1

/-- Exothermic reaction thermal factor `(-ΔH) / (ρ c_p) = 50000 / 239` (`K·L/mol`). -/
def cstrThermalRxnFactor : ℝ := 50000 / 239

/-- Cooling jacket heat-transfer factor `UA / (V ρ c_p) = 500 / 239` (`min⁻¹`). -/
def cstrHeatTransferFactor : ℝ := 500 / 239

/-- Arrhenius pre-exponential factor `k_0 = 7.2 × 10^10` (`min⁻¹`). -/
def cstrPreExp : ℝ := 72000000000

/-- Activation temperature `E / R = 8750.0` (`K`). -/
def cstrActTemp : ℝ := 8750

/-- Forward Euler discretization sampling time `h = 0.1` (`min`). -/
def cstrStepSize : ℝ := 1 / 10

/-- State constraint box `X = [0.0, 1.0] × [345.0, 355.0]` for `(c_A, T)`. -/
def cstrBoxX : BoxIntegral.Box (Fin 2) where
  lower := fun i ↦ if i = 0 then 0 else 345
  upper := fun i ↦ if i = 0 then 1 else 355
  lower_lt_upper i := by fin_cases i <;> simp ; norm_num

/-- Control input constraint box `U = [285.0, 315.0]` for coolant temperature `T_c`. -/
def cstrBoxU : BoxIntegral.Box (Fin 1) where
  lower := fun _ ↦ 285
  upper := fun _ ↦ 315
  lower_lt_upper _ := by norm_num

/-- State constraint set `X = closedBoxSet cstrBoxX ⊆ ℝ²`. -/
def cstrStateSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBoxSet cstrBoxX

/-- Control input constraint set `U = closedBoxSet cstrBoxU ⊆ ℝ¹`. -/
def cstrInputSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  closedBoxSet cstrBoxU

@[simp]
theorem mem_cstrStateSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cstrStateSet ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 345 ≤ x 1 ∧ x 1 ≤ 355 := by
  rw [cstrStateSet, mem_closedBoxSet_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [cstrBoxX, ↓reduceIte, Fin.reduceEq] at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  · rintro ⟨h0a, h0b, h1a, h1b⟩ i
    fin_cases i
    · simp only [cstrBoxX]; exact ⟨h0a, h0b⟩
    · simp only [cstrBoxX]; exact ⟨h1a, h1b⟩

@[simp]
theorem mem_cstrInputSet_iff {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ cstrInputSet ↔ 285 ≤ u 0 ∧ u 0 ≤ 315 := by
  rw [cstrInputSet, mem_closedBoxSet_iff]
  constructor
  · intro h
    simpa [cstrBoxU] using h 0
  · intro h i
    fin_cases i
    simpa [cstrBoxU] using h

/-- Continuous-time CSTR vector field `(dc_A/dt, dT/dt)` from Equation (3a)–(3b). -/
def cstrContRhs (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  let cA := x 0
  let temp := x 1
  let tc := u 0
  let rxn := cstrPreExp * Real.exp (-cstrActTemp / temp) * cA
  WithLp.toLp 2 fun i ↦
    if i = 0 then
      cstrDilutionRate * (1 - cA) - rxn
    else
      cstrDilutionRate * (350 - temp) + cstrThermalRxnFactor * rxn +
        cstrHeatTransferFactor * (tc - temp)

/-- Forward Euler discrete-time CSTR transition map `x⁺ = x + h · f_ode(x, u)` (`h = 0.1`). -/
def cstrEulerStep (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  x + cstrStepSize • cstrContRhs x u

@[simp]
theorem cstrEulerStep_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    cstrEulerStep x u 0 =
      x 0 + cstrStepSize *
        (cstrDilutionRate * (1 - x 0) - cstrPreExp * Real.exp (-cstrActTemp / x 1) * x 0) := by
  simp [cstrEulerStep, cstrContRhs]

@[simp]
theorem cstrEulerStep_apply_one (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    cstrEulerStep x u 1 =
      x 1 + cstrStepSize *
        (cstrDilutionRate * (350 - x 1) +
          cstrThermalRxnFactor * (cstrPreExp * Real.exp (-cstrActTemp / x 1) * x 0) +
          cstrHeatTransferFactor * (u 0 - x 1)) := by
  simp [cstrEulerStep, cstrContRhs]

end ModelDefinition

/-! ### 2. Smoothness, Steady-State Control Invariance, and Constraint Exit -/

section SmoothnessAndInvariance

/-- The discrete-time CSTR map `(x, u) ↦ cstrEulerStep x u` is `C^∞` on
`cstrStateSet × cstrInputSet`. -/
theorem contDiffOn_cstrEulerStep :
    ContDiffOn ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ cstrEulerStep p.1 p.2)
      (cstrStateSet ×ˢ cstrInputSet) := by
  let S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    cstrStateSet ×ˢ cstrInputSet
  let coordCA : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let coordT : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).comp (ContinuousLinearMap.fst ℝ _ _)
  let coordTc : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ _ _)
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (0 : ℝ) else 1
  have hT_ne : ∀ p ∈ S, coordT p ≠ 0 := by
    intro p hp
    have hT_ge : 345 ≤ p.1 1 := (mem_cstrStateSet_iff.mp hp.1).2.2.1
    have hT_eq : coordT p = p.1 1 := rfl
    linarith
  have hCA : ContDiffOn ℝ ⊤ coordCA S := coordCA.contDiff.contDiffOn
  have hT : ContDiffOn ℝ ⊤ coordT S := coordT.contDiff.contDiffOn
  have hTc : ContDiffOn ℝ ⊤ coordTc S := coordTc.contDiff.contDiffOn
  have hexp : ContDiffOn ℝ ⊤ (fun p ↦ Real.exp (-cstrActTemp / coordT p)) S :=
    (contDiffOn_const.div hT hT_ne).exp
  have hrxn : ContDiffOn ℝ ⊤
      (fun p ↦ cstrPreExp * Real.exp (-cstrActTemp / coordT p) * coordCA p) S :=
    (contDiffOn_const.mul hexp).mul hCA
  have hf0 : ContDiffOn ℝ ⊤ (fun p ↦ cstrEulerStep p.1 p.2 0) S := by
    have hEq : (fun p ↦ cstrEulerStep p.1 p.2 0) =
        fun p ↦ coordCA p + cstrStepSize * (cstrDilutionRate * (1 - coordCA p) -
          (cstrPreExp * Real.exp (-cstrActTemp / coordT p) * coordCA p)) := by
      ext p
      simp [coordCA, coordT]
    rw [hEq]
    exact hCA.add (contDiffOn_const.mul
      ((contDiffOn_const.mul (contDiffOn_const.sub hCA)).sub hrxn))
  have hf1 : ContDiffOn ℝ ⊤ (fun p ↦ cstrEulerStep p.1 p.2 1) S := by
    have hEq : (fun p ↦ cstrEulerStep p.1 p.2 1) =
        fun p ↦ coordT p + cstrStepSize *
          (cstrDilutionRate * (350 - coordT p) +
            cstrThermalRxnFactor * (cstrPreExp * Real.exp (-cstrActTemp / coordT p) * coordCA p) +
            cstrHeatTransferFactor * (coordTc p - coordT p)) := by
      ext p
      simp [coordCA, coordT, coordTc]
    rw [hEq]
    exact hT.add (contDiffOn_const.mul
      (((contDiffOn_const.mul (contDiffOn_const.sub hT)).add
        (contDiffOn_const.mul hrxn)).add
        (contDiffOn_const.mul (hTc.sub hT))))
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      cstrEulerStep p.1 p.2) =
      fun p ↦ cstrEulerStep p.1 p.2 0 • e0 + cstrEulerStep p.1 p.2 1 • e1 := by
    ext p i
    fin_cases i <;> simp [e0, e1]
  rw [heq]
  exact (hf0.smul contDiffOn_const).add (hf1.smul contDiffOn_const)

/-- Continuity of `cstrEulerStep` on `cstrStateSet × cstrInputSet`. -/
theorem continuousOn_cstrEulerStep :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ cstrEulerStep p.1 p.2)
      (cstrStateSet ×ˢ cstrInputSet) :=
  contDiffOn_cstrEulerStep.continuousOn

/-- Analytical steady-state reactant concentration `c_A* = 1 / (1 + k_0 exp(-25))` at
`T = 350 K`. -/
def cstrSteadyCA : ℝ :=
  1 / (1 + cstrPreExp * Real.exp (-25))

/-- Analytical steady-state coolant temperature `T_c* = 350 - 100 (1 - c_A*)` (`K`). -/
def cstrSteadyTc : ℝ :=
  350 - 100 * (1 - cstrSteadyCA)

/-- Analytical steady state `x* = (c_A*, 350)` of the CSTR model at reactor temperature `350 K`. -/
def cstrSteadyState : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then cstrSteadyCA else 350

/-- Analytical steady-state coolant temperature `u* = [T_c*]` sustaining `cstrSteadyState`. -/
def cstrSteadyInput : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ cstrSteadyTc

private lemma cstrSteadyCA_bounds : 0 < cstrSteadyCA ∧ cstrSteadyCA < 1 := by
  have hr_pos : 0 < cstrPreExp * Real.exp (-25) := by
    have : (0 : ℝ) < cstrPreExp := by norm_num [cstrPreExp]
    positivity
  rw [cstrSteadyCA]
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma cstrSteadyTc_bounds : 285 ≤ cstrSteadyTc ∧ cstrSteadyTc ≤ 315 := by
  set r : ℝ := cstrPreExp * Real.exp (-25)
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < cstrPreExp := by norm_num [cstrPreExp]
    positivity
  have hexp25_eq : Real.exp 25 = (Real.exp 1) ^ 25 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp25_lo : (71800000000 : ℝ) < Real.exp 25 := by
    have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2718 / 1000 : ℝ) ^ 25 < (Real.exp 1) ^ 25 :=
      pow_lt_pow_left₀ he (by norm_num) (by decide : 25 ≠ 0)
    rw [← hexp25_eq] at hpow
    norm_num at hpow
    linarith
  have hexp25_hi : Real.exp 25 < (72500000000 : ℝ) := by
    have he : Real.exp 1 < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 25 < (2719 / 1000 : ℝ) ^ 25 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide : 25 ≠ 0)
    rw [← hexp25_eq] at hpow
    norm_num at hpow
    linarith
  have hr_hi : r < 360 / 359 := by
    have hinv : Real.exp (-25) < (71800000000 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp25_lo
    dsimp [r, cstrPreExp]
    nlinarith
  have hr_lo : 144 / 145 < r := by
    have hinv : (72500000000 : ℝ)⁻¹ < Real.exp (-25) := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (Real.exp_pos 25) hexp25_hi
    dsimp [r, cstrPreExp]
    nlinarith
  have h1m_eq : 1 - cstrSteadyCA = 1 - 1 / (1 + r) := rfl
  have h1m_hi : 1 - cstrSteadyCA < 65 / 100 := by
    have hinv : 1 / (1 + (360 / 359 : ℝ)) < 1 / (1 + r) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have h1m_lo : 35 / 100 < 1 - cstrSteadyCA := by
    have hinv : 1 / (1 + r) < 1 / (1 + (144 / 145 : ℝ)) :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  rw [cstrSteadyTc]
  exact ⟨by linarith, by linarith⟩

/-- The analytical steady state `cstrSteadyState` is a fixed point under `cstrSteadyInput`. -/
theorem cstrEulerStep_steadyState :
    cstrEulerStep cstrSteadyState cstrSteadyInput = cstrSteadyState := by
  set r : ℝ := cstrPreExp * Real.exp (-25)
  have h1r : 1 + r ≠ 0 := by
    have : (0 : ℝ) < cstrPreExp := by norm_num [cstrPreExp]
    positivity
  have hact : -cstrActTemp / (cstrSteadyState 1) = -25 := by
    change -8750 / (350 : ℝ) = -25
    norm_num
  have hrxn : cstrPreExp * Real.exp (-cstrActTemp / cstrSteadyState 1) * cstrSteadyState 0 =
      1 - cstrSteadyCA := by
    rw [hact]
    change r * (1 / (1 + r)) = 1 - 1 / (1 + r)
    field_simp
    ring
  ext i
  fin_cases i
  · change cstrEulerStep cstrSteadyState cstrSteadyInput 0 = cstrSteadyCA
    rw [cstrEulerStep_apply_zero, hrxn]
    change cstrSteadyCA + cstrStepSize * (cstrDilutionRate * (1 - cstrSteadyCA) -
      (1 - cstrSteadyCA)) = cstrSteadyCA
    rw [cstrDilutionRate]
    ring
  · change cstrEulerStep cstrSteadyState cstrSteadyInput 1 = 350
    rw [cstrEulerStep_apply_one, hrxn]
    change 350 + cstrStepSize *
      (cstrDilutionRate * (350 - 350) + cstrThermalRxnFactor * (1 - cstrSteadyCA) +
        cstrHeatTransferFactor * (cstrSteadyTc - 350)) = 350
    rw [cstrSteadyTc, cstrThermalRxnFactor, cstrHeatTransferFactor]
    ring

/-- The analytical steady state `cstrSteadyState` belongs to the largest control invariant set
`largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet`, so `R_X` is nonempty. -/
theorem cstrSteadyState_mem_largestControlInvariantSet :
    cstrSteadyState ∈ largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet := by
  have hxX : cstrSteadyState ∈ cstrStateSet := by
    rw [mem_cstrStateSet_iff]
    rcases cstrSteadyCA_bounds with ⟨h0, h1⟩
    change 0 ≤ cstrSteadyCA ∧ cstrSteadyCA ≤ 1 ∧ (345 : ℝ) ≤ 350 ∧ (350 : ℝ) ≤ 355
    exact ⟨h0.le, h1.le, by norm_num, by norm_num⟩
  have huU : cstrSteadyInput ∈ cstrInputSet := by
    rw [mem_cstrInputSet_iff]
    rcases cstrSteadyTc_bounds with ⟨hlo, hhi⟩
    exact ⟨hlo, hhi⟩
  have hinv : Dynamics.IsControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet
      {cstrSteadyState} := by
    refine ⟨Set.singleton_subset_iff.mpr hxX, ?_⟩
    rintro x rfl
    exact ⟨cstrSteadyInput, huU, cstrEulerStep_steadyState⟩
  exact subset_largestControlInvariantSet_of_isControlInvariantSet
    cstrEulerStep cstrStateSet cstrInputSet hinv rfl

/-- Boundary state `(0, 345)` belongs to `cstrStateSet`, yet every admissible control input
`u ∈ cstrInputSet` drives the reactor temperature strictly below `345 K` in one Euler step; hence
`(0, 345) ∉ largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet` and `R_X ⊂neq X`. -/
theorem cstrExitState_mem_diff_largestControlInvariantSet :
    let xExit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 345
    xExit ∈ cstrStateSet ∧
      xExit ∉ largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet := by
  intro xExit
  have hxX : xExit ∈ cstrStateSet := by
    rw [mem_cstrStateSet_iff]
    simp [xExit]
    norm_num
  refine ⟨hxX, fun hxR ↦ ?_⟩
  obtain ⟨u, huU, hstepR⟩ :=
    exists_step_mem_largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet hxR
  have hstepX : cstrEulerStep xExit u ∈ cstrStateSet :=
    largestControlInvariantSet_subset cstrEulerStep cstrStateSet cstrInputSet hstepR
  have hu_le : u 0 ≤ 315 := (mem_cstrInputSet_iff.mp huU).2
  have hT_ge : 345 ≤ cstrEulerStep xExit u 1 := (mem_cstrStateSet_iff.mp hstepX).2.2.1
  have hx0 : xExit 0 = 0 := by simp [xExit]
  have hx1 : xExit 1 = 345 := by simp [xExit]
  have hT_eq : cstrEulerStep xExit u 1 =
      345 + (1 / 10 : ℝ) * (5 + (500 / 239 : ℝ) * (u 0 - 345)) := by
    rw [cstrEulerStep_apply_one, hx0, hx1]
    simp [cstrStepSize, cstrDilutionRate, cstrHeatTransferFactor]
    ring
  rw [hT_eq] at hT_ge
  linarith

end SmoothnessAndInvariance

/-! ### 3. Standard and Adaptive GIS Convergence on the CSTR Model -/

section CSTRConvergence

/-- Exact intersection convergence of the standard GIS algorithm on the CSTR model starting from
the single-box initial covering `{cstrBoxX}`:
`⋂ k : ℕ, coveringUnion (gisSubdivideIter _ cstrEulerStep cstrInputSet {cstrBoxX} k)` equals
`largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet`. -/
theorem iInter_coveringUnion_gisSubdivideIter_cstr_eq :
    (⋂ k : ℕ, coveringUnion
      (gisSubdivideIter (by norm_num : 0 < 2) cstrEulerStep cstrInputSet {cstrBoxX} k)) =
      largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet := by
  have hU_compact : IsCompact cstrInputSet := isCompact_closedBoxSet cstrBoxU
  have hC₀ : coveringUnion ({cstrBoxX} : Finset (BoxIntegral.Box (Fin 2))) = cstrStateSet := by
    ext x
    simp [cstrStateSet]
  exact iInter_coveringUnion_gisSubdivideIter_eq (by norm_num : 0 < 2)
    cstrEulerStep cstrStateSet cstrInputSet hU_compact continuousOn_cstrEulerStep hC₀

/-- Open-neighborhood convergence of the standard GIS algorithm on the CSTR model: every open
neighborhood `W` of `largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet` contains
the GIS outer approximation after finitely many subdivision steps. -/
theorem exists_coveringUnion_gisSubdivideIter_cstr_subset_of_isOpen
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hRW : largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet ⊆ W) :
    ∃ K : ℕ, ∀ k ≥ K,
      coveringUnion
        (gisSubdivideIter (by norm_num : 0 < 2) cstrEulerStep cstrInputSet {cstrBoxX} k) ⊆ W := by
  have hU_compact : IsCompact cstrInputSet := isCompact_closedBoxSet cstrBoxU
  have hC₀ : coveringUnion ({cstrBoxX} : Finset (BoxIntegral.Box (Fin 2))) = cstrStateSet := by
    ext x
    simp [cstrStateSet]
  exact exists_coveringUnion_gisSubdivideIter_subset_of_isOpen (by norm_num : 0 < 2)
    cstrEulerStep cstrStateSet cstrInputSet hU_compact continuousOn_cstrEulerStep hC₀
    hW hRW

/-- Outer-approximation invariance of the adaptive GIS algorithm on the CSTR model for any
enlargement factor `δ > 0`, neighbor parameter `N` (such as `N = 3`), and iteration `k ∈ ℕ`. -/
theorem largestControlInvariantSet_cstr_subset_adaptiveGisIter
    (δ : ℝ) (hδ : 0 < δ) (N k : ℕ) :
    largestControlInvariantSet cstrEulerStep cstrStateSet cstrInputSet ⊆
      coveringUnion
        (adaptiveGisIter (by norm_num : 0 < 2) cstrEulerStep cstrInputSet {cstrBoxX} δ hδ N k) := by
  induction k with
  | zero =>
    intro x hx
    simp only [adaptiveGisIter_zero, mem_coveringUnion_iff, Finset.mem_singleton, exists_eq_left]
    exact largestControlInvariantSet_subset cstrEulerStep cstrStateSet cstrInputSet hx
  | succ k ih =>
    rw [adaptiveGisIter_succ]
    exact subset_coveringUnion_nonLeavingCells_adaptive
      cstrEulerStep cstrStateSet cstrInputSet _ _ ih

end CSTRConvergence

end Papers.arxiv_2202_06111
