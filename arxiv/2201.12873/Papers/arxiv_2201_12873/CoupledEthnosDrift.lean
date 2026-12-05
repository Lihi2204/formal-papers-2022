module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2201_12873.Defs
public import Papers.arxiv_2201_12873.ThreeVarEquilibria
public import Papers.arxiv_2201_12873.PrismGlobalODE
public import Papers.arxiv_2201_12873.VectorAdditiveSDE

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.Progressive

/-!
# Six-Variable Coupled Interacting Ethnoses Drift and Truncation (Section 5, Equation (12))

Parameters, state splitting, time-dependent log-space drift, lagged noise driver, radial prism
truncation, and dissipative outer-slab sign for Section 5 (`Gumilev9.tex`, equation (12)
, lines 314–351) of Piunovskiy and Vasiev, *"Modelling Ethnogenesis"*
(`arXiv:2201.12873v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parameters and state splitting**: `CoupledEthnosParams`, `CoupledEthnosParams.IsStandard`,
   `fig8Params`, `ethnosOne`, `ethnosTwo`, `pairEthnos`, `expVec6`, and `logVec6`.
2. **Time-dependent log-space drift and lagged noise**: `coupledLogDrift`, `coupledNoisePath`,
   continuity, adaptedness, and freezing of the younger ethnos on `[0, T₁]`
   (`coupledEthnos_second_frozen_on_Icc`).
3. **Truncated six-variable drift and dissipative slab sign**: `truncatedCoupledLogDrift`,
   `truncatedCoupledLogDrift_eq_of_mem_logPrism`, `isUniformVectorDrift_truncatedCoupledLogDrift`,
   and `coupledLogDrift_nonpos_on_slab`.

## Main declarations

* `Papers.arxiv_2201_12873.CoupledEthnosParams`,
  `Papers.arxiv_2201_12873.CoupledEthnosParams.IsStandard`,
  `Papers.arxiv_2201_12873.fig8Params`, `Papers.arxiv_2201_12873.ethnosOne`,
  `Papers.arxiv_2201_12873.ethnosTwo`, `Papers.arxiv_2201_12873.pairEthnos`,
  `Papers.arxiv_2201_12873.expVec6`, `Papers.arxiv_2201_12873.logVec6`.
* `Papers.arxiv_2201_12873.coupledLogDrift`, `Papers.arxiv_2201_12873.coupledNoisePath`,
  `Papers.arxiv_2201_12873.continuous_coupledNoisePath`,
  `Papers.arxiv_2201_12873.adapted_coupledNoisePath`,
  `Papers.arxiv_2201_12873.coupledEthnos_second_frozen_on_Icc`.
* `Papers.arxiv_2201_12873.truncatedCoupledLogDrift`,
  `Papers.arxiv_2201_12873.truncatedCoupledLogDrift_eq_of_mem_logPrism`,
  `Papers.arxiv_2201_12873.isUniformVectorDrift_truncatedCoupledLogDrift`,
  `Papers.arxiv_2201_12873.coupledLogDrift_nonpos_on_slab`.

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`), Section 5, Equation (12)
  (, lines 320–338) and Figure 8 parameters (lines 344–347).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Metric TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2201_12873

/-! ### 1. Interaction parameters and six-dimensional state splitting -/

section ParametersAndSplitting

/-- Parameter bundle for the six-variable coupled interacting ethnoses SDE (`Gumilev9.tex`,
Section 5, equation (12), lines 314–338). -/
@[ext]
structure CoupledEthnosParams where
  /-- Common underlying three-variable ethnogenesis parameters of each isolated ethnos. -/
  base : ThreeVarParams
  /-- Diffusion amplitude `σ₁` for passionaries `X₁, X₂`. -/
  σ₁ : ℝ
  /-- Diffusion amplitude `σ₂` for harmonious populations `Y₁, Y₂`. -/
  σ₂ : ℝ
  /-- Diffusion amplitude `σ₃` for subpassionaries `Z₁, Z₂`. -/
  σ₃ : ℝ
  /-- Suppression strength `c₁` of the second ethnos's passionaries on the first. -/
  c₁ : ℝ
  /-- Suppression strength `c₂` of the first ethnos's passionaries on the second. -/
  c₂ : ℝ
  /-- Birth time lag `T₁ ≥ 0` at which the younger ethnos appears. -/
  T₁ : ℝ
  /-- Communication delay `T₂ ≥ 0` after `T₁`, so interaction starts at `T₁ + T₂`. -/
  T₂ : ℝ

/-- Standing parameter regime (`Gumilev9.tex`, lines 290, 316, 338). -/
@[expose] def CoupledEthnosParams.IsStandard (q : CoupledEthnosParams) : Prop :=
  q.base.IsStandard ∧ 0 < q.σ₁ ∧ 0 < q.σ₂ ∧ 0 < q.σ₃ ∧
    0 < q.c₁ ∧ 0 < q.c₂ ∧ 0 ≤ q.T₁ ∧ 0 ≤ q.T₂

/-- Definitional unfolding of `CoupledEthnosParams.IsStandard`. -/
theorem CoupledEthnosParams.isStandard_def (q : CoupledEthnosParams) :
    q.IsStandard = (q.base.IsStandard ∧ 0 < q.σ₁ ∧ 0 < q.σ₂ ∧ 0 < q.σ₃ ∧
      0 < q.c₁ ∧ 0 < q.c₂ ∧ 0 ≤ q.T₁ ∧ 0 ≤ q.T₂) := rfl

/-- Logical characterization of `CoupledEthnosParams.IsStandard`. -/
@[grind =]
theorem CoupledEthnosParams.isStandard_iff {q : CoupledEthnosParams} :
    q.IsStandard ↔ q.base.IsStandard ∧ 0 < q.σ₁ ∧ 0 < q.σ₂ ∧ 0 < q.σ₃ ∧
      0 < q.c₁ ∧ 0 < q.c₂ ∧ 0 ≤ q.T₁ ∧ 0 ≤ q.T₂ := Iff.rfl

/-- Benchmark parameter bundle from Figure 8 (`Gumilev9.tex`, lines 344–347). -/
@[expose] def fig8Params (σ₁ σ₂ σ₃ T₁ T₂ : ℝ) : CoupledEthnosParams where
  base := fig4Params; σ₁ := σ₁; σ₂ := σ₂; σ₃ := σ₃
  c₁ := 22 / 100; c₂ := 22 / 100; T₁ := T₁; T₂ := T₂

/-- `fig8Params` satisfies `CoupledEthnosParams.IsStandard` when `σ₁, σ₂, σ₃ > 0` and
`T₁, T₂ ≥ 0`. -/
theorem fig8Params_isStandard {σ₁ σ₂ σ₃ T₁ T₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hσ₃ : 0 < σ₃) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    (fig8Params σ₁ σ₂ σ₃ T₁ T₂).IsStandard := by
  refine ⟨?_, hσ₁, hσ₂, hσ₃, by dsimp [fig8Params]; norm_num,
    by dsimp [fig8Params]; norm_num, hT₁, hT₂⟩
  simp only [ThreeVarParams.isStandard_iff, fig8Params, fig4Params_α₁, fig4Params_α₂,
    fig4Params_y₀, fig4Params_z₀, fig4Params_β₁₂, fig4Params_β₁₃, fig4Params_β₂₁,
    fig4Params_β₂₃, fig4Params_β₃₁, fig4Params_β₃₂, fig4Params_γ₁, fig4Params_γ₂,
    fig4Params_γ₃]
  norm_num

/-- Projection onto the first ethnos `(X₁, Y₁, Z₁)`. -/
@[expose] def ethnosOne (u : Fin 6 → ℝ) : Fin 3 → ℝ := ![u 0, u 1, u 2]

/-- Definitional unfolding of `ethnosOne`. -/
theorem ethnosOne_def (u : Fin 6 → ℝ) : ethnosOne u = ![u 0, u 1, u 2] := rfl
@[simp] theorem ethnosOne_zero (u : Fin 6 → ℝ) : ethnosOne u 0 = u 0 := rfl
@[simp] theorem ethnosOne_one (u : Fin 6 → ℝ) : ethnosOne u 1 = u 1 := rfl
@[simp] theorem ethnosOne_two (u : Fin 6 → ℝ) : ethnosOne u 2 = u 2 := rfl

/-- Projection onto the second (time-lagged) ethnos `(X₂, Y₂, Z₂)`. -/
@[expose] def ethnosTwo (u : Fin 6 → ℝ) : Fin 3 → ℝ := ![u 3, u 4, u 5]

/-- Definitional unfolding of `ethnosTwo`. -/
theorem ethnosTwo_def (u : Fin 6 → ℝ) : ethnosTwo u = ![u 3, u 4, u 5] := rfl
@[simp] theorem ethnosTwo_zero (u : Fin 6 → ℝ) : ethnosTwo u 0 = u 3 := rfl
@[simp] theorem ethnosTwo_one (u : Fin 6 → ℝ) : ethnosTwo u 1 = u 4 := rfl
@[simp] theorem ethnosTwo_two (u : Fin 6 → ℝ) : ethnosTwo u 2 = u 5 := rfl

/-- Pairing two three-variable ethnos states `u₁, u₂ : Fin 3 → ℝ` into `Fin 6 → ℝ`. -/
@[expose] def pairEthnos (u₁ u₂ : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![u₁ 0, u₁ 1, u₁ 2, u₂ 0, u₂ 1, u₂ 2]

/-- Definitional unfolding of `pairEthnos`. -/
theorem pairEthnos_def (u₁ u₂ : Fin 3 → ℝ) :
    pairEthnos u₁ u₂ = ![u₁ 0, u₁ 1, u₁ 2, u₂ 0, u₂ 1, u₂ 2] := rfl
@[simp] theorem pairEthnos_zero (u₁ u₂ : Fin 3 → ℝ) : pairEthnos u₁ u₂ 0 = u₁ 0 := rfl
@[simp] theorem pairEthnos_one (u₁ u₂ : Fin 3 → ℝ) : pairEthnos u₁ u₂ 1 = u₁ 1 := rfl
@[simp] theorem pairEthnos_two (u₁ u₂ : Fin 3 → ℝ) : pairEthnos u₁ u₂ 2 = u₁ 2 := rfl
@[simp] theorem pairEthnos_three (u₁ u₂ : Fin 3 → ℝ) : pairEthnos u₁ u₂ 3 = u₂ 0 := rfl
@[simp] theorem pairEthnos_four (u₁ u₂ : Fin 3 → ℝ) : pairEthnos u₁ u₂ 4 = u₂ 1 := rfl
@[simp] theorem pairEthnos_five (u₁ u₂ : Fin 3 → ℝ) : pairEthnos u₁ u₂ 5 = u₂ 2 := rfl
@[simp] theorem ethnosOne_pairEthnos (u₁ u₂ : Fin 3 → ℝ) : ethnosOne (pairEthnos u₁ u₂) = u₁ := by
  ext i; fin_cases i <;> rfl
@[simp] theorem ethnosTwo_pairEthnos (u₁ u₂ : Fin 3 → ℝ) : ethnosTwo (pairEthnos u₁ u₂) = u₂ := by
  ext i; fin_cases i <;> rfl
@[simp] theorem pairEthnos_ethnosOne_ethnosTwo (u : Fin 6 → ℝ) :
    pairEthnos (ethnosOne u) (ethnosTwo u) = u := by
  ext i; fin_cases i <;> rfl

/-- Six-dimensional coordinatewise exponential map `v ↦ (e^{v₀}, ..., e^{v₅})`. -/
@[expose] def expVec6 (v : Fin 6 → ℝ) : Fin 6 → ℝ := fun i ↦ Real.exp (v i)

/-- Definitional unfolding of `expVec6`. -/
theorem expVec6_def (v : Fin 6 → ℝ) : expVec6 v = fun i ↦ Real.exp (v i) := rfl
theorem expVec6_apply (v : Fin 6 → ℝ) (i : Fin 6) : expVec6 v i = Real.exp (v i) := rfl
/-- Every coordinate of `expVec6 v` is strictly positive. -/
theorem expVec6_pos (v : Fin 6 → ℝ) (i : Fin 6) : 0 < expVec6 v i := Real.exp_pos (v i)

/-- Six-dimensional coordinatewise logarithmic map `u ↦ (ln u₀, ..., ln u₅)`. -/
@[expose] def logVec6 (u : Fin 6 → ℝ) : Fin 6 → ℝ := fun i ↦ Real.log (u i)

/-- Definitional unfolding of `logVec6`. -/
theorem logVec6_def (u : Fin 6 → ℝ) : logVec6 u = fun i ↦ Real.log (u i) := rfl
theorem logVec6_apply (u : Fin 6 → ℝ) (i : Fin 6) : logVec6 u i = Real.log (u i) := rfl
@[simp] theorem expVec6_pairEthnos (v₁ v₂ : Fin 3 → ℝ) :
    expVec6 (pairEthnos v₁ v₂) = pairEthnos (expVec v₁) (expVec v₂) := by
  ext i; fin_cases i <;> rfl
@[simp] theorem logVec6_pairEthnos (u₁ u₂ : Fin 3 → ℝ) :
    logVec6 (pairEthnos u₁ u₂) = pairEthnos (logVec u₁) (logVec u₂) := by
  ext i; fin_cases i <;> rfl

end ParametersAndSplitting

/-! ### 2. Time-dependent log-space drift and lagged noise path (`Gumilev9.tex`, eq. (12)) -/

section DriftAndNoise

/-- Time-dependent logarithmic drift of the six-variable coupled ethnoses system (12)
(`Gumilev9.tex`, lines 320–337). -/
@[expose] def coupledLogDrift (q : CoupledEthnosParams) (t : ℝ) (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  pairEthnos
    ![logThreeVarField q.base (ethnosOne v) 0 -
        if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₁ * Real.exp (v 3) else 0,
      logThreeVarField q.base (ethnosOne v) 1,
      logThreeVarField q.base (ethnosOne v) 2]
    (if q.T₁ ≤ t then
      ![logThreeVarField q.base (ethnosTwo v) 0 -
          if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₂ * Real.exp (v 0) else 0,
        logThreeVarField q.base (ethnosTwo v) 1,
        logThreeVarField q.base (ethnosTwo v) 2]
     else 0)

/-- Definitional unfolding of `coupledLogDrift`. -/
theorem coupledLogDrift_def (q : CoupledEthnosParams) (t : ℝ) (v : Fin 6 → ℝ) :
    coupledLogDrift q t v = pairEthnos
      ![logThreeVarField q.base (ethnosOne v) 0 -
          if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₁ * Real.exp (v 3) else 0,
        logThreeVarField q.base (ethnosOne v) 1, logThreeVarField q.base (ethnosOne v) 2]
      (if q.T₁ ≤ t then
        ![logThreeVarField q.base (ethnosTwo v) 0 -
            if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₂ * Real.exp (v 0) else 0,
          logThreeVarField q.base (ethnosTwo v) 1, logThreeVarField q.base (ethnosTwo v) 2]
       else 0) := rfl

@[simp] theorem coupledLogDrift_zero (q : CoupledEthnosParams) (t : ℝ) (v : Fin 6 → ℝ) :
    coupledLogDrift q t v 0 = logThreeVarField q.base (ethnosOne v) 0 -
      if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₁ * Real.exp (v 3) else 0 := rfl
@[simp] theorem coupledLogDrift_one (q : CoupledEthnosParams) (t : ℝ) (v : Fin 6 → ℝ) :
    coupledLogDrift q t v 1 = logThreeVarField q.base (ethnosOne v) 1 := rfl
@[simp] theorem coupledLogDrift_two (q : CoupledEthnosParams) (t : ℝ) (v : Fin 6 → ℝ) :
    coupledLogDrift q t v 2 = logThreeVarField q.base (ethnosOne v) 2 := rfl
@[simp] theorem coupledLogDrift_three (q : CoupledEthnosParams) (t : ℝ) (v : Fin 6 → ℝ) :
    coupledLogDrift q t v 3 = if q.T₁ ≤ t then
      logThreeVarField q.base (ethnosTwo v) 0 -
        if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₂ * Real.exp (v 0) else 0 else 0 := by
  simp only [coupledLogDrift, pairEthnos_three]; split_ifs <;> rfl
@[simp] theorem coupledLogDrift_four (q : CoupledEthnosParams) (t : ℝ) (v : Fin 6 → ℝ) :
    coupledLogDrift q t v 4 =
      if q.T₁ ≤ t then logThreeVarField q.base (ethnosTwo v) 1 else 0 := by
  simp only [coupledLogDrift, pairEthnos_four]; split_ifs <;> rfl
@[simp] theorem coupledLogDrift_five (q : CoupledEthnosParams) (t : ℝ) (v : Fin 6 → ℝ) :
    coupledLogDrift q t v 5 =
      if q.T₁ ≤ t then logThreeVarField q.base (ethnosTwo v) 2 else 0 := by
  simp only [coupledLogDrift, pairEthnos_five]; split_ifs <;> rfl

/-- Time-lagged six-dimensional additive noise driver for equation (12). -/
@[expose] def coupledNoisePath (q : CoupledEthnosParams) (w : ℝ≥0 → Fin 6 → ℝ)
    (t : ℝ≥0) : Fin 6 → ℝ :=
  ![q.σ₁ * w t 0, q.σ₂ * w t 1, q.σ₃ * w t 2,
    if q.T₁ ≤ (t : ℝ) then q.σ₁ * (w t 3 - w q.T₁.toNNReal 3) else 0,
    if q.T₁ ≤ (t : ℝ) then q.σ₂ * (w t 4 - w q.T₁.toNNReal 4) else 0,
    if q.T₁ ≤ (t : ℝ) then q.σ₃ * (w t 5 - w q.T₁.toNNReal 5) else 0]

/-- Definitional unfolding of `coupledNoisePath`. -/
theorem coupledNoisePath_def (q : CoupledEthnosParams) (w : ℝ≥0 → Fin 6 → ℝ) (t : ℝ≥0) :
    coupledNoisePath q w t = ![q.σ₁ * w t 0, q.σ₂ * w t 1, q.σ₃ * w t 2,
      if q.T₁ ≤ (t : ℝ) then q.σ₁ * (w t 3 - w q.T₁.toNNReal 3) else 0,
      if q.T₁ ≤ (t : ℝ) then q.σ₂ * (w t 4 - w q.T₁.toNNReal 4) else 0,
      if q.T₁ ≤ (t : ℝ) then q.σ₃ * (w t 5 - w q.T₁.toNNReal 5) else 0] := rfl

@[simp] theorem coupledNoisePath_zero (q : CoupledEthnosParams) (w : ℝ≥0 → Fin 6 → ℝ) (t : ℝ≥0) :
    coupledNoisePath q w t 0 = q.σ₁ * w t 0 := rfl
@[simp] theorem coupledNoisePath_one (q : CoupledEthnosParams) (w : ℝ≥0 → Fin 6 → ℝ) (t : ℝ≥0) :
    coupledNoisePath q w t 1 = q.σ₂ * w t 1 := rfl
@[simp] theorem coupledNoisePath_two (q : CoupledEthnosParams) (w : ℝ≥0 → Fin 6 → ℝ) (t : ℝ≥0) :
    coupledNoisePath q w t 2 = q.σ₃ * w t 2 := rfl
@[simp] theorem coupledNoisePath_three (q : CoupledEthnosParams) (w : ℝ≥0 → Fin 6 → ℝ) (t : ℝ≥0) :
    coupledNoisePath q w t 3 =
      if q.T₁ ≤ (t : ℝ) then q.σ₁ * (w t 3 - w q.T₁.toNNReal 3) else 0 := rfl
@[simp] theorem coupledNoisePath_four (q : CoupledEthnosParams) (w : ℝ≥0 → Fin 6 → ℝ) (t : ℝ≥0) :
    coupledNoisePath q w t 4 =
      if q.T₁ ≤ (t : ℝ) then q.σ₂ * (w t 4 - w q.T₁.toNNReal 4) else 0 := rfl
@[simp] theorem coupledNoisePath_five (q : CoupledEthnosParams) (w : ℝ≥0 → Fin 6 → ℝ) (t : ℝ≥0) :
    coupledNoisePath q w t 5 =
      if q.T₁ ≤ (t : ℝ) then q.σ₃ * (w t 5 - w q.T₁.toNNReal 5) else 0 := rfl

/-- At `t = 0`, `coupledNoisePath q w 0 = 0` whenever `0 ≤ q.T₁` and `w 0 = 0`. -/
@[simp]
theorem coupledNoisePath_apply_zero (q : CoupledEthnosParams) {w : ℝ≥0 → Fin 6 → ℝ}
    (hT₁ : 0 ≤ q.T₁) (hw0 : w 0 = 0) : coupledNoisePath q w 0 = 0 := by
  ext i
  fin_cases i
  · simp [hw0]
  · simp [hw0]
  · simp [hw0]
  · simp only [Fin.reduceFinMk, coupledNoisePath_three, NNReal.coe_zero, Pi.zero_apply]
    by_cases hle : q.T₁ ≤ 0
    · simp [le_antisymm hle hT₁]
    · simp [hle]
  · simp only [Fin.reduceFinMk, coupledNoisePath_four, NNReal.coe_zero, Pi.zero_apply]
    by_cases hle : q.T₁ ≤ 0
    · simp [le_antisymm hle hT₁]
    · simp [hle]
  · simp only [Fin.reduceFinMk, coupledNoisePath_five, NNReal.coe_zero, Pi.zero_apply]
    by_cases hle : q.T₁ ≤ 0
    · simp [le_antisymm hle hT₁]
    · simp [hle]

private lemma continuous_laggedIncrement {w : ℝ≥0 → Fin 6 → ℝ} (hw : Continuous w)
    (T : ℝ) (c : ℝ) (j : Fin 6) :
    Continuous (fun t : ℝ≥0 ↦ if T ≤ (t : ℝ) then c * (w t j - w T.toNNReal j) else 0) := by
  have heq : (fun t : ℝ≥0 ↦ if T ≤ (t : ℝ) then c * (w t j - w T.toNNReal j) else 0) =
      fun t : ℝ≥0 ↦ if t ∈ Ici T.toNNReal then c * (w t j - w T.toNNReal j) else 0 := by
    ext t
    have hiff : T ≤ (t : ℝ) ↔ t ∈ Ici T.toNNReal := by rw [mem_Ici, Real.toNNReal_le_iff_le_coe]
    by_cases h : T ≤ (t : ℝ)
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp h) hn]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
        ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp) h]
  rw [heq]
  refine Continuous.if (fun t ht ↦ ?_) (continuous_const.mul
    (((continuous_apply j).comp hw).sub continuous_const)) continuous_const
  have hge : T.toNNReal ≤ t :=
    (isClosed_Ici (a := T.toNNReal)).closure_subset (by simpa only [Set.ofPred_mem_eq] using ht.1)
  have hle : t ≤ T.toNNReal := le_of_not_gt fun hgt ↦
    ht.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioi_mem_nhds hgt) fun _ h ↦ h.le))
  have heq_t : t = T.toNNReal := le_antisymm hle hge
  subst heq_t; simp

/-- Path continuity of `coupledNoisePath q w` on `ℝ≥0` when `w` is continuous. -/
theorem continuous_coupledNoisePath (q : CoupledEthnosParams) {w : ℝ≥0 → Fin 6 → ℝ}
    (hw : Continuous w) : Continuous (coupledNoisePath q w) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_const.mul ((continuous_apply 0).comp hw)
  · exact continuous_const.mul ((continuous_apply 1).comp hw)
  · exact continuous_const.mul ((continuous_apply 2).comp hw)
  · exact continuous_laggedIncrement hw q.T₁ q.σ₁ 3
  · exact continuous_laggedIncrement hw q.T₁ q.σ₂ 4
  · exact continuous_laggedIncrement hw q.T₁ q.σ₃ 5

/-- Filtration adaptedness of `coupledNoisePath` when `W` is `(ℱ_t)`-adapted. -/
theorem adapted_coupledNoisePath {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (q : CoupledEthnosParams) {W : ℝ≥0 → Ω → Fin 6 → ℝ}
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin 6), Measurable[ℱ t] (fun ω ↦ W t ω i))
    (t : ℝ≥0) (i : Fin 6) :
    Measurable[ℱ t] (fun ω ↦ coupledNoisePath q (fun s ↦ W s ω) t i) := by
  have hlag (c : ℝ) (j : Fin 6) : Measurable[ℱ t]
      (fun ω ↦ if q.T₁ ≤ (t : ℝ) then c * (W t ω j - W q.T₁.toNNReal ω j) else 0) := by
    by_cases hle : q.T₁ ≤ (t : ℝ)
    · have hWT : Measurable[ℱ t] (fun ω ↦ W q.T₁.toNNReal ω j) :=
        (hW_adap q.T₁.toNNReal j).mono (ℱ.mono (Real.toNNReal_le_iff_le_coe.mpr hle)) le_rfl
      have heq : (fun ω ↦ if q.T₁ ≤ (t : ℝ) then c * (W t ω j - W q.T₁.toNNReal ω j) else 0) =
          fun ω ↦ c * (W t ω j - W q.T₁.toNNReal ω j) :=
        funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hle hn
      rw [heq]; exact measurable_const.mul ((hW_adap t j).sub hWT)
    · have heq : (fun ω ↦ if q.T₁ ≤ (t : ℝ) then c * (W t ω j - W q.T₁.toNNReal ω j) else 0) =
          fun _ ↦ 0 := funext fun _ ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp hle
      rw [heq]; exact measurable_const
  fin_cases i
  · exact measurable_const.mul (hW_adap t 0)
  · exact measurable_const.mul (hW_adap t 1)
  · exact measurable_const.mul (hW_adap t 2)
  · exact hlag q.σ₁ 3
  · exact hlag q.σ₂ 4
  · exact hlag q.σ₃ 5

/-- **Freezing of the younger ethnos on `[0, T₁]`** (`Gumilev9.tex`, line 333): coordinates
`3, 4, 5` remain constant equal to `logVec u₀ 0, logVec u₀ 1, logVec u₀ 2` for `t ∈ [0, T₁]`. -/
theorem coupledEthnos_second_frozen_on_Icc (q : CoupledEthnosParams) (hT₁ : 0 ≤ q.T₁)
    (u₀ : Fin 3 → ℝ) {w V : ℝ≥0 → Fin 6 → ℝ}
    (hV : SolvesPathwiseVecAdditiveSDE (coupledLogDrift q)
      (pairEthnos (logVec u₀) (logVec u₀)) (coupledNoisePath q w) V)
    {t : ℝ≥0} (ht : t ∈ Icc 0 q.T₁.toNNReal) :
    V t 3 = logVec u₀ 0 ∧ V t 4 = logVec u₀ 1 ∧ V t 5 = logVec u₀ 2 := by
  have ht_le : (t : ℝ) ≤ q.T₁ := (Real.le_toNNReal_iff_coe_le hT₁).mp ht.2
  have hnoise_at (s : ℝ≥0) (hs : s ≤ q.T₁.toNNReal) (j : Fin 6) (hj : 3 ≤ (j : ℕ)) :
      coupledNoisePath q w s j = 0 := by
    fin_cases j <;> simp at hj <;> dsimp only [coupledNoisePath] <;>
      (split_ifs with hle
       · have heq : s = q.T₁.toNNReal := le_antisymm hs (Real.toNNReal_le_iff_le_coe.mpr hle)
         simp [heq]
       · rfl)
  have hint_zero (j : Fin 6) (hj : 3 ≤ (j : ℕ)) :
      (∫ s in (0 : ℝ)..(t : ℝ), coupledLogDrift q s (V s.toNNReal) j) = 0 := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine integral_eq_zero_of_ae ?_
    have hne_T : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (t : ℝ))), s ≠ q.T₁ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ s : ℝ ∂volume, s ≠ q.T₁ := by
        rw [ae_iff]
        simp [measure_singleton]
      filter_upwards [hne] with s hs _
      exact hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_T] with s hs hsne
    have hnot : ¬ (q.T₁ ≤ s) := not_le.mpr (lt_of_le_of_ne (hs.2.trans ht_le) hsne)
    fin_cases j <;> simp at hj <;> simp [hnot]
  have hcoord (j : Fin 6) (hj : 3 ≤ (j : ℕ)) :
      V t j = pairEthnos (logVec u₀) (logVec u₀) j := by
    have h := hV.eq_at t j
    rwa [hint_zero j hj, hnoise_at t ht.2 j hj, hnoise_at 0 bot_le j hj,
      sub_zero, add_zero, add_zero] at h
  exact ⟨hcoord 3 (by decide), hcoord 4 (by decide), hcoord 5 (by decide)⟩

end DriftAndNoise

/-! ### 3. Truncated six-variable drift, uniform bounds, and dissipative slab sign -/

section TruncatedCoupledDrift

/-- Radially truncated six-variable logarithmic drift projecting both ethnoses onto
`logPrism a b c` via `radialPrismProj a b c`. -/
@[expose] def truncatedCoupledLogDrift (q : CoupledEthnosParams) (a b c : ℝ) (t : ℝ)
    (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  pairEthnos
    ![truncatedLogThreeVarField q.base a b c (ethnosOne v) 0 -
        if q.T₁ + q.T₂ ≤ t then
          q.base.γ₁ * q.c₁ * Real.exp (radialPrismProj a b c (ethnosTwo v) 0)
        else 0,
      truncatedLogThreeVarField q.base a b c (ethnosOne v) 1,
      truncatedLogThreeVarField q.base a b c (ethnosOne v) 2]
    (if q.T₁ ≤ t then
      ![truncatedLogThreeVarField q.base a b c (ethnosTwo v) 0 -
          if q.T₁ + q.T₂ ≤ t then
            q.base.γ₁ * q.c₂ * Real.exp (radialPrismProj a b c (ethnosOne v) 0)
          else 0,
        truncatedLogThreeVarField q.base a b c (ethnosTwo v) 1,
        truncatedLogThreeVarField q.base a b c (ethnosTwo v) 2]
     else 0)

/-- Definitional unfolding of `truncatedCoupledLogDrift`. -/
theorem truncatedCoupledLogDrift_def (q : CoupledEthnosParams) (a b c : ℝ) (t : ℝ)
    (v : Fin 6 → ℝ) :
    truncatedCoupledLogDrift q a b c t v = pairEthnos
      ![truncatedLogThreeVarField q.base a b c (ethnosOne v) 0 -
          if q.T₁ + q.T₂ ≤ t then
            q.base.γ₁ * q.c₁ * Real.exp (radialPrismProj a b c (ethnosTwo v) 0) else 0,
        truncatedLogThreeVarField q.base a b c (ethnosOne v) 1,
        truncatedLogThreeVarField q.base a b c (ethnosOne v) 2]
      (if q.T₁ ≤ t then
        ![truncatedLogThreeVarField q.base a b c (ethnosTwo v) 0 -
            if q.T₁ + q.T₂ ≤ t then
              q.base.γ₁ * q.c₂ * Real.exp (radialPrismProj a b c (ethnosOne v) 0) else 0,
          truncatedLogThreeVarField q.base a b c (ethnosTwo v) 1,
          truncatedLogThreeVarField q.base a b c (ethnosTwo v) 2]
       else 0) := rfl

@[simp] theorem truncatedCoupledLogDrift_zero (q : CoupledEthnosParams) (a b c t : ℝ)
    (v : Fin 6 → ℝ) :
    truncatedCoupledLogDrift q a b c t v 0 =
      truncatedLogThreeVarField q.base a b c (ethnosOne v) 0 -
        if q.T₁ + q.T₂ ≤ t then
          q.base.γ₁ * q.c₁ * Real.exp (radialPrismProj a b c (ethnosTwo v) 0) else 0 := rfl
@[simp] theorem truncatedCoupledLogDrift_one (q : CoupledEthnosParams) (a b c t : ℝ)
    (v : Fin 6 → ℝ) :
    truncatedCoupledLogDrift q a b c t v 1 =
      truncatedLogThreeVarField q.base a b c (ethnosOne v) 1 := rfl
@[simp] theorem truncatedCoupledLogDrift_two (q : CoupledEthnosParams) (a b c t : ℝ)
    (v : Fin 6 → ℝ) :
    truncatedCoupledLogDrift q a b c t v 2 =
      truncatedLogThreeVarField q.base a b c (ethnosOne v) 2 := rfl
@[simp] theorem truncatedCoupledLogDrift_three (q : CoupledEthnosParams) (a b c t : ℝ)
    (v : Fin 6 → ℝ) :
    truncatedCoupledLogDrift q a b c t v 3 =
      if q.T₁ ≤ t then truncatedLogThreeVarField q.base a b c (ethnosTwo v) 0 -
        if q.T₁ + q.T₂ ≤ t then
          q.base.γ₁ * q.c₂ * Real.exp (radialPrismProj a b c (ethnosOne v) 0) else 0 else 0 := by
  simp only [truncatedCoupledLogDrift, pairEthnos_three]; split_ifs <;> rfl
@[simp] theorem truncatedCoupledLogDrift_four (q : CoupledEthnosParams) (a b c t : ℝ)
    (v : Fin 6 → ℝ) :
    truncatedCoupledLogDrift q a b c t v 4 =
      if q.T₁ ≤ t then truncatedLogThreeVarField q.base a b c (ethnosTwo v) 1 else 0 := by
  simp only [truncatedCoupledLogDrift, pairEthnos_four]; split_ifs <;> rfl
@[simp] theorem truncatedCoupledLogDrift_five (q : CoupledEthnosParams) (a b c t : ℝ)
    (v : Fin 6 → ℝ) :
    truncatedCoupledLogDrift q a b c t v 5 =
      if q.T₁ ≤ t then truncatedLogThreeVarField q.base a b c (ethnosTwo v) 2 else 0 := by
  simp only [truncatedCoupledLogDrift, pairEthnos_five]; split_ifs <;> rfl

/-- When both `ethnosOne v` and `ethnosTwo v` lie in `logPrism a b c`, `truncatedCoupledLogDrift`
coincides with `coupledLogDrift`. -/
theorem truncatedCoupledLogDrift_eq_of_mem_logPrism (q : CoupledEthnosParams) {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (t : ℝ) {v : Fin 6 → ℝ}
    (hv₁ : ethnosOne v ∈ logPrism a b c) (hv₂ : ethnosTwo v ∈ logPrism a b c) :
    truncatedCoupledLogDrift q a b c t v = coupledLogDrift q t v := by
  have hr₁ := radialPrismProj_eq_self_of_mem ha hb hc hv₁
  have hr₂ := radialPrismProj_eq_self_of_mem ha hb hc hv₂
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, truncatedCoupledLogDrift_zero, coupledLogDrift_zero,
      truncatedLogThreeVarField_def, hr₁, hr₂, ethnosTwo_zero]
  · simp only [Fin.mk_one, Fin.isValue, truncatedCoupledLogDrift_one, coupledLogDrift_one,
      truncatedLogThreeVarField_def, hr₁]
  · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_two, coupledLogDrift_two,
      truncatedLogThreeVarField_def, hr₁]
  · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_three, coupledLogDrift_three,
      truncatedLogThreeVarField_def, hr₁, hr₂, ethnosOne_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_four, coupledLogDrift_four,
      truncatedLogThreeVarField_def, hr₂]
  · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_five, coupledLogDrift_five,
      truncatedLogThreeVarField_def, hr₂]

private lemma norm_ethnos_sub_le (v w : Fin 6 → ℝ) :
    ‖ethnosOne v - ethnosOne w‖ ≤ ∑ j : Fin 6, |v j - w j| ∧
    ‖ethnosTwo v - ethnosTwo w‖ ≤ ∑ j : Fin 6, |v j - w j| := by
  have hnonneg : 0 ≤ ∑ j : Fin 6, |v j - w j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨(pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_,
    (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_⟩ <;>
  · rw [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases i <;> exact Finset.single_le_sum (f := fun j : Fin 6 ↦ |v j - w j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

/-- The radially truncated six-variable drift `truncatedCoupledLogDrift q a b c` is a
`(K, B)`-uniform vector drift on `Fin 6 → ℝ` whenever `1 < a`, `1 < b`, and `1 < c`. -/
theorem isUniformVectorDrift_truncatedCoupledLogDrift (q : CoupledEthnosParams) {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    ∃ K B : ℝ, IsUniformVectorDrift (truncatedCoupledLogDrift q a b c) K B := by
  obtain ⟨K₁, hK₁⟩ := lipschitzWith_truncatedLogThreeVarField q.base ha hb hc
  obtain ⟨K₂, hK₂⟩ := lipschitzWith_expVec_radialPrismProj ha hb hc
  obtain ⟨M₀, hM₀⟩ := norm_truncatedLogThreeVarField_le q.base ha hb hc
  have hcont_f : Continuous (truncatedLogThreeVarField q.base a b c) := hK₁.continuous
  have hcont_e : Continuous (fun u : Fin 3 → ℝ ↦ Real.exp (radialPrismProj a b c u 0)) :=
    (continuous_apply 0).comp hK₂.continuous
  let K : ℝ := (K₁ : ℝ) + |q.base.γ₁| * (|q.c₁| + |q.c₂|) * (K₂ : ℝ)
  let B : ℝ := (M₀ : ℝ) + |q.base.γ₁| * (|q.c₁| + |q.c₂|) * a
  have _ha0 : 0 ≤ a := by linarith
  have hK_nn : 0 ≤ K := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hrad_exp_le (u : Fin 3 → ℝ) : |Real.exp (radialPrismProj a b c u 0)| ≤ a := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (radialPrismProj_mem_logPrism ha hb hc u).1).trans_eq
      (Real.exp_log (by linarith))
  have hrad_exp_lip (u w : Fin 3 → ℝ) :
      |Real.exp (radialPrismProj a b c u 0) - Real.exp (radialPrismProj a b c w 0)| ≤
        (K₂ : ℝ) * ‖u - w‖ := by
    rw [← Real.dist_eq, ← dist_eq_norm]
    exact (dist_le_pi_dist (expVec (radialPrismProj a b c u))
      (expVec (radialPrismProj a b c w)) 0).trans (hK₂.dist_le_mul u w)
  have htrunc_le (u : Fin 3 → ℝ) (j : Fin 3) :
      |truncatedLogThreeVarField q.base a b c u j| ≤ (M₀ : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (truncatedLogThreeVarField q.base a b c u) j).trans (hM₀ u)
  have htrunc_lip (u w : Fin 3 → ℝ) (j : Fin 3) :
      |truncatedLogThreeVarField q.base a b c u j -
        truncatedLogThreeVarField q.base a b c w j| ≤ (K₁ : ℝ) * ‖u - w‖ := by
    rw [← Real.dist_eq, ← dist_eq_norm]
    exact (dist_le_pi_dist (truncatedLogThreeVarField q.base a b c u)
      (truncatedLogThreeVarField q.base a b c w) j).trans (hK₁.dist_le_mul u w)
  refine ⟨K, B, hK_nn, hB_nn, ?_, ?_, ?_⟩
  · intro x hx i
    have hx1 : Continuous (fun s : ℝ ↦ ethnosOne (x s.toNNReal)) := continuous_pi fun j ↦ by
      fin_cases j <;> exact ((continuous_apply _).comp hx).comp continuous_real_toNNReal
    have hx2 : Continuous (fun s : ℝ ↦ ethnosTwo (x s.toNNReal)) := continuous_pi fun j ↦ by
      fin_cases j <;> exact ((continuous_apply _).comp hx).comp continuous_real_toNNReal
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, truncatedCoupledLogDrift_zero]
      exact ((continuous_apply 0).comp (hcont_f.comp hx1)).measurable.sub
        (Measurable.ite (measurableSet_Ici : MeasurableSet (Ici (q.T₁ + q.T₂)))
          (measurable_const.mul (hcont_e.comp hx2).measurable) measurable_const)
    · simp only [Fin.mk_one, Fin.isValue, truncatedCoupledLogDrift_one]
      exact ((continuous_apply 1).comp (hcont_f.comp hx1)).measurable
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_two]
      exact ((continuous_apply 2).comp (hcont_f.comp hx1)).measurable
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_three]
      exact Measurable.ite (measurableSet_Ici : MeasurableSet (Ici q.T₁))
        (((continuous_apply 0).comp (hcont_f.comp hx2)).measurable.sub
          (Measurable.ite (measurableSet_Ici : MeasurableSet (Ici (q.T₁ + q.T₂)))
            (measurable_const.mul (hcont_e.comp hx1).measurable) measurable_const))
        measurable_const
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_four]
      exact Measurable.ite (measurableSet_Ici : MeasurableSet (Ici q.T₁))
        ((continuous_apply 1).comp (hcont_f.comp hx2)).measurable measurable_const
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_five]
      exact Measurable.ite (measurableSet_Ici : MeasurableSet (Ici q.T₁))
        ((continuous_apply 2).comp (hcont_f.comp hx2)).measurable measurable_const
  · intro s v i
    have hextra (γc : ℝ) (u : Fin 3 → ℝ) :
        |if q.T₁ + q.T₂ ≤ s then q.base.γ₁ * γc * Real.exp (radialPrismProj a b c u 0) else 0| ≤
          |q.base.γ₁| * |γc| * a := by
      split_ifs
      · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hrad_exp_le u) (by positivity)
      · rw [abs_zero]; positivity
    have hM_le_B : (M₀ : ℝ) ≤ B := by
      dsimp [B]; nlinarith [show 0 ≤ |q.base.γ₁| * (|q.c₁| + |q.c₂|) * a by positivity]
    have hB1 : (M₀ : ℝ) + |q.base.γ₁| * |q.c₁| * a ≤ B := by
      dsimp [B]; nlinarith [show 0 ≤ |q.base.γ₁| * |q.c₂| * a by positivity]
    have hB2 : (M₀ : ℝ) + |q.base.γ₁| * |q.c₂| * a ≤ B := by
      dsimp [B]; nlinarith [show 0 ≤ |q.base.γ₁| * |q.c₁| * a by positivity]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, truncatedCoupledLogDrift_zero]
      exact (abs_sub _ _).trans ((add_le_add (htrunc_le _ 0) (hextra _ _)).trans hB1)
    · simp only [Fin.mk_one, Fin.isValue, truncatedCoupledLogDrift_one]
      exact (htrunc_le _ 1).trans hM_le_B
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_two]
      exact (htrunc_le _ 2).trans hM_le_B
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_three]
      by_cases hT₁ : q.T₁ ≤ s
      · simp only [hT₁, ↓reduceIte]
        exact (abs_sub _ _).trans ((add_le_add (htrunc_le _ 0) (hextra _ _)).trans hB2)
      · simp only [hT₁, ↓reduceIte, abs_zero]; exact hB_nn
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_four]; split_ifs
      · exact (htrunc_le _ 1).trans hM_le_B
      · rw [abs_zero]; exact hB_nn
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_five]; split_ifs
      · exact (htrunc_le _ 2).trans hM_le_B
      · rw [abs_zero]; exact hB_nn
  · intro s v w i
    set S := ∑ j : Fin 6, |v j - w j|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨h1, h2⟩ := norm_ethnos_sub_le v w
    have hK₁_le : (K₁ : ℝ) * S ≤ K * S := by
      dsimp [K]; nlinarith [show 0 ≤ |q.base.γ₁| * (|q.c₁| + |q.c₂|) * (K₂ : ℝ) * S by positivity]
    have hK_c1 : (K₁ : ℝ) * S + |q.base.γ₁| * |q.c₁| * (K₂ : ℝ) * S ≤ K * S := by
      dsimp [K]; nlinarith [show 0 ≤ |q.base.γ₁| * |q.c₂| * (K₂ : ℝ) * S by positivity]
    have hK_c2 : (K₁ : ℝ) * S + |q.base.γ₁| * |q.c₂| * (K₂ : ℝ) * S ≤ K * S := by
      dsimp [K]; nlinarith [show 0 ≤ |q.base.γ₁| * |q.c₁| * (K₂ : ℝ) * S by positivity]
    have hextra_lip (γc : ℝ) (u₁ u₂ : Fin 3 → ℝ) (hu : ‖u₁ - u₂‖ ≤ S) :
        |(if q.T₁ + q.T₂ ≤ s then
            q.base.γ₁ * γc * Real.exp (radialPrismProj a b c u₁ 0) else 0) -
          (if q.T₁ + q.T₂ ≤ s then
            q.base.γ₁ * γc * Real.exp (radialPrismProj a b c u₂ 0) else 0)| ≤
          |q.base.γ₁| * |γc| * (K₂ : ℝ) * S := by
      split_ifs
      · rw [← mul_sub, abs_mul, abs_mul]
        have hm := mul_le_mul_of_nonneg_left
          ((hrad_exp_lip u₁ u₂).trans (mul_le_mul_of_nonneg_left hu K₂.coe_nonneg))
          (by positivity : 0 ≤ |q.base.γ₁| * |γc|)
        linarith [show |q.base.γ₁| * |γc| * ((K₂ : ℝ) * S) =
          |q.base.γ₁| * |γc| * (K₂ : ℝ) * S by ring]
      · rw [sub_self, abs_zero]; positivity
    have hcoord_lip (u₁ u₂ : Fin 3 → ℝ) (hu : ‖u₁ - u₂‖ ≤ S) (j : Fin 3) :
        |truncatedLogThreeVarField q.base a b c u₁ j -
          truncatedLogThreeVarField q.base a b c u₂ j| ≤ (K₁ : ℝ) * S :=
      (htrunc_lip _ _ j).trans (mul_le_mul_of_nonneg_left hu K₁.coe_nonneg)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, truncatedCoupledLogDrift_zero]; rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans
        ((add_le_add (hcoord_lip _ _ h1 0) (hextra_lip _ _ _ h2)).trans hK_c1)
    · simp only [Fin.mk_one, Fin.isValue, truncatedCoupledLogDrift_one]
      exact (hcoord_lip _ _ h1 1).trans hK₁_le
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_two]
      exact (hcoord_lip _ _ h1 2).trans hK₁_le
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_three]
      by_cases hT₁ : q.T₁ ≤ s
      · simp only [hT₁, ↓reduceIte]; rw [sub_sub_sub_comm]
        exact (abs_sub _ _).trans
          ((add_le_add (hcoord_lip _ _ h2 0) (hextra_lip _ _ _ h1)).trans hK_c2)
      · simp only [hT₁, ↓reduceIte, sub_self, abs_zero]; exact mul_nonneg hK_nn hS_nn
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_four]; split_ifs
      · exact (hcoord_lip _ _ h2 1).trans hK₁_le
      · rw [sub_self, abs_zero]; exact mul_nonneg hK_nn hS_nn
    · simp only [Fin.reduceFinMk, Fin.isValue, truncatedCoupledLogDrift_five]; split_ifs
      · exact (hcoord_lip _ _ h2 2).trans hK₁_le
      · rw [sub_self, abs_zero]; exact mul_nonneg hK_nn hS_nn

/-- Dissipative outer-slab sign property on any `IsPrismSequence q.base u₀ k a b c`: because
`-γ₁ c₁ X₂ ≤ 0` and `-γ₁ c₂ X₁ ≤ 0` are nonpositive, every coordinate `i : Fin 6` of
`coupledLogDrift q t v` is nonpositive (and `< 0` for `i = 0, 1, 2`) on the outer slab. -/
theorem coupledLogDrift_nonpos_on_slab {q : CoupledEthnosParams} (hq : q.IsStandard)
    {u₀ : Fin 3 → ℝ} {k : ℝ} (hk : 0 ≤ k) {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence q.base u₀ k a b c) (m : ℕ) (t : ℝ) {v : Fin 6 → ℝ} :
    (ethnosOne v ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1)) →
      Real.log (a m) ≤ v 0 → coupledLogDrift q t v 0 < 0) ∧
    (ethnosOne v ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1)) →
      Real.log (b m) ≤ v 1 → coupledLogDrift q t v 1 < 0) ∧
    (ethnosOne v ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1)) →
      Real.log (c m) ≤ v 2 → coupledLogDrift q t v 2 < 0) ∧
    (ethnosTwo v ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1)) →
      Real.log (a m) ≤ v 3 → coupledLogDrift q t v 3 ≤ 0) ∧
    (ethnosTwo v ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1)) →
      Real.log (b m) ≤ v 4 → coupledLogDrift q t v 4 ≤ 0) ∧
    (ethnosTwo v ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1)) →
      Real.log (c m) ≤ v 5 → coupledLogDrift q t v 5 ≤ 0) := by
  obtain ⟨hbase, _, _, _, hc₁, hc₂, _, _⟩ := hq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hγ₁, hγ₂, hγ₃⟩ := hbase
  obtain ⟨ha_m, hb_m, hc_m⟩ := hseq.one_lt hk m
  obtain ⟨ha_s, hb_s, hc_s⟩ := hseq.one_lt hk (m + 1)
  have hexp_eq (u : Fin 3 → ℝ) : expVec u = ![Real.exp (u 0), Real.exp (u 1), Real.exp (u 2)] := by
    ext j; fin_cases j <;> rfl
  have hexp_bound {r x : ℝ} (hr : 0 < r) (hx : x ≤ Real.log r) : Real.exp x ≤ r :=
    (Real.exp_le_exp.mpr hx).trans (Real.exp_log hr).le
  have hexp_low {r x : ℝ} (hr : 0 < r) (hx : Real.log r ≤ x) : r ≤ Real.exp x :=
    (Real.exp_log hr).symm.trans_le (Real.exp_le_exp.mpr hx)
  have hlog_neg_zero (u : Fin 3 → ℝ)
      (hu : u ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1))) (hu0 : Real.log (a m) ≤ u 0) :
      logThreeVarField q.base u 0 < 0 := by
    rw [logThreeVarField_apply, threeVarRate_zero, hexp_eq]
    exact mul_neg_of_pos_of_neg hγ₁ (hseq.2.2.2.2.1 m _ _ _
      (hexp_low (by linarith) hu0) (hexp_bound (by linarith) hu.1)
      (Real.exp_pos _) (hexp_bound (by linarith) hu.2.1)
      (Real.exp_pos _) (hexp_bound (by linarith) hu.2.2))
  have hlog_neg_one (u : Fin 3 → ℝ)
      (hu : u ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1))) (hu1 : Real.log (b m) ≤ u 1) :
      logThreeVarField q.base u 1 < 0 := by
    rw [logThreeVarField_apply, threeVarRate_one, hexp_eq]
    exact mul_neg_of_pos_of_neg hγ₂ (hseq.2.2.2.2.2.1 m _ _ _
      (Real.exp_pos _) (hexp_bound (by linarith) hu.1)
      (hexp_low (by linarith) hu1) (hexp_bound (by linarith) hu.2.1)
      (Real.exp_pos _) (hexp_bound (by linarith) hu.2.2))
  have hlog_neg_two (u : Fin 3 → ℝ)
      (hu : u ∈ logPrism (a (m + 1)) (b (m + 1)) (c (m + 1))) (hu2 : Real.log (c m) ≤ u 2) :
      logThreeVarField q.base u 2 < 0 := by
    rw [logThreeVarField_apply, threeVarRate_two, hexp_eq]
    exact mul_neg_of_pos_of_neg hγ₃ (hseq.2.2.2.2.2.2 m _ _ _
      (Real.exp_pos _) (hexp_bound (by linarith) hu.1)
      (Real.exp_pos _) (hexp_bound (by linarith) hu.2.1)
      (hexp_low (by linarith) hu2) (hexp_bound (by linarith) hu.2.2))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv₁ hv0
    simp only [coupledLogDrift_zero]
    have hbase0 := hlog_neg_zero (ethnosOne v) hv₁ hv0
    have hcoup : 0 ≤ if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₁ * Real.exp (v 3) else 0 := by
      split_ifs <;> positivity
    linarith
  · intro hv₁ hv1; simp only [coupledLogDrift_one]; exact hlog_neg_one (ethnosOne v) hv₁ hv1
  · intro hv₁ hv2; simp only [coupledLogDrift_two]; exact hlog_neg_two (ethnosOne v) hv₁ hv2
  · intro hv₂ hv3
    by_cases hT₁ : q.T₁ ≤ t
    · simp only [coupledLogDrift_three, hT₁, ↓reduceIte]
      have hbase0 := hlog_neg_zero (ethnosTwo v) hv₂ hv3
      have hcoup : 0 ≤ if q.T₁ + q.T₂ ≤ t then q.base.γ₁ * q.c₂ * Real.exp (v 0) else 0 := by
        split_ifs <;> positivity
      linarith
    · simp [coupledLogDrift_three, hT₁]
  · intro hv₂ hv4
    by_cases hT₁ : q.T₁ ≤ t
    · simp only [coupledLogDrift_four, hT₁, ↓reduceIte]
      exact (hlog_neg_one (ethnosTwo v) hv₂ hv4).le
    · simp [coupledLogDrift_four, hT₁]
  · intro hv₂ hv5
    by_cases hT₁ : q.T₁ ≤ t
    · simp only [coupledLogDrift_five, hT₁, ↓reduceIte]
      exact (hlog_neg_two (ethnosTwo v) hv₂ hv5).le
    · simp [coupledLogDrift_five, hT₁]

end TruncatedCoupledDrift

end Papers.arxiv_2201_12873

end
end
