module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Ecker, K. Schlacher, M. Schöberl,
   "Observer Design for an Inertia Wheel Pendulum with Static Friction", arXiv:2204.12269 (v1),
   https://arxiv.org/abs/2204.12269, DOI: https://doi.org/10.1016/j.ifacol.2022.09.114. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12269.SwitchedObserverSynthesis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Laboratory Demonstrator Synthesis and Switching Witness

Section 4.1–4.2 laboratory drop-down initialization ($x_0, \hat{x}_0$), Table-1 inertia wheel
pendulum RK4 bidirectional Bayes-factor switching witnesses, and joint laboratory demonstrator
synthesis theorem for L. Ecker, K. Schlacher, and M. Schöberl, *Observer Design for an Inertia
Wheel Pendulum with Static Friction* (`arXiv:2204.12269v1`).

## Main declarations

- **Drop-down initial states**: `Papers.arxiv_2204_12269.labInitState`,
  `Papers.arxiv_2204_12269.labInitState_eq_zero`, `Papers.arxiv_2204_12269.labInitEstimate`,
  `Papers.arxiv_2204_12269.labInitError_ne_zero`,
  `Papers.arxiv_2204_12269.iwpMomentumLinearMap_labInitError_ne_zero`,
  `Papers.arxiv_2204_12269.isInStiction_labInitState`.
- **Table-1 RK4 bidirectional Bayes-factor switching witnesses**:
  `Papers.arxiv_2204_12269.iwpNonStickingRK4Step_lab_unit_torque_zero_neg`,
  `Papers.arxiv_2204_12269.exists_bidirectional_iwp_rk4_switching_witness_lab`.
- **Joint laboratory synthesis**:
  `Papers.arxiv_2204_12269.inertia_wheel_pendulum_laboratory_synthesis`.

## Source correspondence

- `ifacconf.tex`, Section 4.1 and
  Section 4.2 (, drop-down initial state $x_0$, mismatched
  observer initialization $\hat{x}_0$, EKF/$\mathrm{NO}_{\mathrm{L}}$ covariances, dead-beat
  gains, and $\mathrm{NO}_{\mathrm{P}}$ parameters $\alpha = 10$, $\beta = 5$):
  `Papers.arxiv_2204_12269.labInitState` through
  `Papers.arxiv_2204_12269.inertia_wheel_pendulum_laboratory_synthesis`.

## Formalization notes

- As documented in `Papers.arxiv_2204_12269.LagrangianAndFriction`,
  `Papers.arxiv_2204_12269.PortHamiltonianModel`, and
  `Papers.arxiv_2204_12269.PassiveErrorObserver`, both effective stiction inertias
  (`labTheta1 + labTheta2` and `labTheta1`) are verified in
  `Papers.arxiv_2204_12269.exists_bidirectional_iwp_rk4_switching_witness_lab` and
  `Papers.arxiv_2204_12269.inertia_wheel_pendulum_laboratory_synthesis`, while the sticking
  port-Hamiltonian system uses the repaired dissipation matrix
  `Papers.arxiv_2204_12269.stickingPHDissipation` ($\mathrm{diag}(0, d_1)$).
-/

@[expose] public section

namespace Papers.arxiv_2204_12269

open Filter Matrix MeasureTheory ProbabilityTheory Dynamics
open scoped ENNReal Matrix NNReal Topology

/-! ### Section 4.1–4.2 Laboratory Demonstrator Synthesis and Switching Witness -/

section LaboratoryDemonstratorSynthesis

/-- Laboratory demonstrator initial plant state $x_0 = [0, 0, 0]^T$ for the drop-down experiment. -/
def labInitState : Fin 3 → ℝ := ![0, 0, 0]
theorem labInitState_def : labInitState = ![0, 0, 0] := rfl
@[simp, grind =] theorem labInitState_apply (i : Fin 3) : labInitState i = 0 := by
  fin_cases i <;> rfl
/-- Vector-level identity `labInitState = 0`. -/
theorem labInitState_eq_zero : labInitState = 0 := by ext i; exact labInitState_apply i
/-- Intentionally mismatched initial observer state estimate $\hat{x}_0 = [-\pi/10, 1, 1]^T$. -/
noncomputable def labInitEstimate : Fin 3 → ℝ := ![-Real.pi / 10, 1, 1]
theorem labInitEstimate_def : labInitEstimate = ![-Real.pi / 10, 1, 1] := rfl
@[simp, grind =] theorem labInitEstimate_zero : labInitEstimate 0 = -Real.pi / 10 := rfl
@[simp, grind =] theorem labInitEstimate_one : labInitEstimate 1 = 1 := rfl
@[simp, grind =] theorem labInitEstimate_two : labInitEstimate 2 = 1 := rfl
/-- Non-vanishing initial estimation error `labInitState - labInitEstimate ≠ 0` between the
laboratory initial plant state and initial observer estimate. -/
theorem labInitError_ne_zero : labInitState - labInitEstimate ≠ 0 := by
  intro h; have h1 := congr_fun h 1
  simp only [Pi.sub_apply, labInitState_apply, labInitEstimate_one, zero_sub, Pi.zero_apply] at h1
  norm_num at h1
/-- Non-vanishing initial momentum estimation error under
`Papers.arxiv_2204_12269.iwpMomentumLinearMap`. -/
theorem iwpMomentumLinearMap_labInitError_ne_zero :
    iwpMomentumLinearMap labTheta1 labTheta2 (labInitState - labInitEstimate) ≠ 0 := by
  intro h; have h0 := congr_fun h 0
  simp only [iwpMomentumLinearMap_apply_zero, Pi.sub_apply, labInitState_apply,
    labInitEstimate_zero, zero_sub, neg_div, neg_neg, Pi.zero_apply] at h0
  linarith [div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 10)]
/-- At `Papers.arxiv_2204_12269.labInitState` with `M = 0`, the laboratory demonstrator
satisfies `Papers.arxiv_2204_12269.IsInStiction`. -/
theorem isInStiction_labInitState :
    IsInStiction labTheta1 labTheta2 labA labD1 labRS (labInitState 0) (labInitState 1) 0 := by
  rw [labInitState_apply, labInitState_apply]
  exact isInStiction_origin labTheta1 labTheta2 labA labD1 labRS_pos
/-- On the Table-1 laboratory parameters, starting at `xHatPrev = 0` under unit motor torque
`M = 1` and zero process noise `w = 0`, `Papers.arxiv_2204_12269.iwpNonStickingRK4Step`
produces a strictly negative one-step pendulum angle prediction. -/
theorem iwpNonStickingRK4Step_lab_unit_torque_zero_neg :
    iwpNonStickingRK4Step labTheta1 labTheta2 labA labD1 labD2 labRC labRS labW20
      labSamplingTime 0 1 0 0 < 0 := by
  rw [iwpNonStickingRK4Step_def, rk4ControlledStep_eq_stages]
  set f : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z ↦
    nonAdherentVectorField labTheta1 labTheta2 labA labD1 labD2 1
      (stribeckFriction labRC labRS labW20 (z 2)) z + 0
  set k₁ : Fin 3 → ℝ := f 0
  set z₂ : Fin 3 → ℝ := (0 : Fin 3 → ℝ) + (labSamplingTime / 2) • k₁
  set k₂ : Fin 3 → ℝ := f z₂
  set z₃ : Fin 3 → ℝ := (0 : Fin 3 → ℝ) + (labSamplingTime / 2) • k₂
  set k₃ : Fin 3 → ℝ := f z₃
  set z₄ : Fin 3 → ℝ := (0 : Fin 3 → ℝ) + labSamplingTime • k₃
  set k₄ : Fin 3 → ℝ := f z₄
  set θc : ℝ := iwpReducedInertia labTheta1 labTheta2
  have hMs : ∀ ω : ℝ, -0.0026 ≤ stribeckFriction labRC labRS labW20 ω ∧
      stribeckFriction labRC labRS labW20 ω ≤ 0.0026 := fun ω ↦ by
    have h := abs_stribeckFriction_le labRC_pos.le labRS_pos.le labW20 ω
    rw [labRC_def, labRS_def] at h; exact abs_le.mp (h.trans_eq (by norm_num))
  have hinvθ₁ : 19 ≤ 1 / labTheta1 ∧ 1 / labTheta1 ≤ 20 := by rw [labTheta1_def]; norm_num
  have hinvθc : 904 ≤ 1 / θc ∧ 1 / θc ≤ 905 := by
    simp only [θc, iwpReducedInertia_def, labTheta1_def, labTheta2_def]; norm_num
  have hk1_0 : k₁ 0 = 0 := by simp [k₁, f]
  have hk1_1 : -20 ≤ k₁ 1 ∧ k₁ 1 ≤ -19 := by
    have heq : k₁ 1 = -(1 / labTheta1) := by
      simp only [k₁, f, nonAdherentVectorField_one, Pi.zero_apply,
        Real.sin_zero, mul_zero, sub_zero, add_zero]
      rw [stribeckFriction_zero labRC labRS labW20, add_zero]; ring
    constructor <;> linarith
  have hk1_2 : 904 ≤ k₁ 2 ∧ k₁ 2 ≤ 905 := by
    have heq : k₁ 2 = 1 / θc := by
      simp only [k₁, f, θc, nonAdherentVectorField_two, Pi.zero_apply,
        Real.sin_zero, mul_zero, zero_add, add_zero]
      rw [stribeckFriction_zero labRC labRS labW20]; ring
    constructor <;> linarith
  have hz2_0 : z₂ 0 = 0 := by simp [z₂, hk1_0]
  have hz2_1 : -0.05 ≤ z₂ 1 ∧ z₂ 1 ≤ -0.0475 := by
    have heq : z₂ 1 = 0.0025 * k₁ 1 := by
      simp only [z₂, Pi.smul_apply, smul_eq_mul, zero_add, labSamplingTime_def]; ring
    constructor <;> linarith
  have hz2_2 : 2.26 ≤ z₂ 2 ∧ z₂ 2 ≤ 2.2625 := by
    have heq : z₂ 2 = 0.0025 * k₁ 2 := by
      simp only [z₂, Pi.smul_apply, smul_eq_mul, zero_add, labSamplingTime_def]; ring
    constructor <;> linarith
  have hk2_0 : -0.05 ≤ k₂ 0 ∧ k₂ 0 ≤ -0.0475 := by
    have heq : k₂ 0 = z₂ 1 := by simp [k₂, f]
    rwa [heq]
  have hk2_1 : -20.06 ≤ k₂ 1 ∧ k₂ 1 ≤ -18.9 := by
    obtain ⟨hMs2_lo, hMs2_hi⟩ := hMs (z₂ 2)
    set num₂ : ℝ := labA * Real.sin (z₂ 0) - labD1 * z₂ 1 + labD2 * z₂ 2 - 1 +
      stribeckFriction labRC labRS labW20 (z₂ 2)
    have heq : k₂ 1 = (1 / labTheta1) * num₂ := by
      simp only [k₂, f, num₂, nonAdherentVectorField_one, add_zero]
    have hnum2 : -1.003 ≤ num₂ ∧ num₂ ≤ -0.996 := by
      dsimp only [num₂]; rw [hz2_0, Real.sin_zero, mul_zero, zero_sub, labD1_def, labD2_def]
      constructor <;> linarith
    rw [heq]; constructor <;> nlinarith
  have hk2_2 : 890 ≤ k₂ 2 ∧ k₂ 2 ≤ 908 := by
    obtain ⟨hMs2_lo, hMs2_hi⟩ := hMs (z₂ 2)
    have heq : k₂ 2 = labD1 * (1 / labTheta1) * z₂ 1 +
        (1 / θc) * (1 - stribeckFriction labRC labRS labW20 (z₂ 2) - labD2 * z₂ 2) := by
      simp only [k₂, f, θc, nonAdherentVectorField_two, add_zero]
      rw [hz2_0, Real.sin_zero]; ring
    have hlin1 : -0.01 ≤ labD1 * (1 / labTheta1) * z₂ 1 ∧
        labD1 * (1 / labTheta1) * z₂ 1 ≤ 0 := by rw [labD1_def]; constructor <;> nlinarith
    have hfac2 : 0.99 ≤ 1 - stribeckFriction labRC labRS labW20 (z₂ 2) - labD2 * z₂ 2 ∧
        1 - stribeckFriction labRC labRS labW20 (z₂ 2) - labD2 * z₂ 2 ≤ 1.003 := by
      rw [labD2_def]; constructor <;> linarith
    rw [heq]; constructor <;> nlinarith
  have hz3_0 : -0.000125 ≤ z₃ 0 ∧ z₃ 0 ≤ 0 := by
    have heq : z₃ 0 = 0.0025 * k₂ 0 := by
      simp only [z₃, Pi.smul_apply, smul_eq_mul, zero_add, labSamplingTime_def]; ring
    constructor <;> linarith
  have hsin3 : -0.000125 ≤ Real.sin (z₃ 0) ∧ Real.sin (z₃ 0) ≤ 0.000125 :=
    abs_le.mp (Real.abs_sin_le_abs.trans (abs_le.mpr ⟨by linarith, by linarith⟩))
  have hz3_1 : -0.05015 ≤ z₃ 1 ∧ z₃ 1 ≤ -0.04725 := by
    have heq : z₃ 1 = 0.0025 * k₂ 1 := by
      simp only [z₃, Pi.smul_apply, smul_eq_mul, zero_add, labSamplingTime_def]; ring
    constructor <;> linarith
  have hz3_2 : 2.225 ≤ z₃ 2 ∧ z₃ 2 ≤ 2.27 := by
    have heq : z₃ 2 = 0.0025 * k₂ 2 := by
      simp only [z₃, Pi.smul_apply, smul_eq_mul, zero_add, labSamplingTime_def]; ring
    constructor <;> linarith
  have hk3_0 : k₃ 0 < 0 := by
    have heq : k₃ 0 = z₃ 1 := by simp [k₃, f]
    linarith
  have hk3_1 : k₃ 1 < 0 := by
    obtain ⟨hMs3_lo, hMs3_hi⟩ := hMs (z₃ 2)
    set num₃ : ℝ := labA * Real.sin (z₃ 0) - labD1 * z₃ 1 + labD2 * z₃ 2 - 1 +
      stribeckFriction labRC labRS labW20 (z₃ 2)
    have heq : k₃ 1 = (1 / labTheta1) * num₃ := by
      simp only [k₃, f, num₃, nonAdherentVectorField_one, add_zero]
    have hnum3 : num₃ ≤ -0.996 := by
      dsimp only [num₃]; rw [labA_def, labD1_def, labD2_def]; linarith
    rw [heq]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hk4_0 : k₄ 0 < 0 := by
    have heq : k₄ 0 = labSamplingTime * k₃ 1 := by simp [k₄, z₄, f]
    rw [heq]; exact mul_neg_of_pos_of_neg labSamplingTime_pos hk3_1
  have hsum : k₁ 0 + 2 * k₂ 0 + 2 * k₃ 0 + k₄ 0 < 0 := by linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
  exact mul_neg_of_pos_of_neg (div_pos labSamplingTime_pos (by norm_num)) hsum

private lemma exists_bidirectional_iwp_rk4_switching_witness_of_inertia (θSt : ℝ) :
    iwpStickingRK4Step θSt labA labD1 labSamplingTime 0 1 0 0 = 0 ∧
      iwpNonStickingRK4Step labTheta1 labTheta2 labA labD1 labD2 labRC labRS labW20
        labSamplingTime 0 1 0 0 < 0 ∧
      ∃ y₁ y₂ : ℝ,
        1 < iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
            labTheta1 labTheta2 θSt labA labD1 labD2 labRC labRS labW20
            labSamplingTime 1 0 y₁ ∧
          iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
            labTheta1 labTheta2 θSt labA labD1 labD2 labRC labRS labW20
            labSamplingTime 1 0 y₂ < 1 := by
  have hp2 : iwpStickingRK4Step θSt labA labD1 labSamplingTime 0 1 0 0 = 0 := by
    rw [iwpStickingRK4Step_zero_state, Pi.zero_apply]
  have hp1 : iwpNonStickingRK4Step labTheta1 labTheta2 labA labD1 labD2 labRC labRS labW20
      labSamplingTime 0 1 0 0 < 0 := iwpNonStickingRK4Step_lab_unit_torque_zero_neg
  refine ⟨hp2, hp1, iwpNonStickingRK4Step labTheta1 labTheta2 labA labD1 labD2 labRC labRS labW20
    labSamplingTime 0 1 0 0, 0, ?_, ?_⟩
  · rw [one_lt_iwpModelBayesFactor_gaussian_iff labNoiseVarNNReal_ne_zero, sub_self, abs_zero,
      hp2, sub_zero, abs_pos]
    exact hp1.ne
  · rw [iwpModelBayesFactor_gaussian_lt_one_iff labNoiseVarNNReal_ne_zero, hp2, sub_self,
      abs_zero, zero_sub, abs_neg, abs_pos]
    exact hp1.ne

/-- **Concrete Table-1 IWP RK4 bidirectional Bayes-factor switching witness**: on the Table-1
laboratory demonstrator parameters with measurement variance `labNoiseVarNNReal` (`R = 0.001`), at
`xHatPrev = 0` and unit motor torque `M = 1`, the sticking RK4 predictor vanishes (`= 0`) for both
`θSt = labTheta1 + labTheta2` and `θSt = labTheta1` while the non-sticking RK4 predictor is
strictly negative (`< 0`), and there exist output measurements `y₁, y₂ : ℝ` such that
`1 < Papers.arxiv_2204_12269.iwpModelBayesFactor` at `y₁` (selecting $M_1$) and
`Papers.arxiv_2204_12269.iwpModelBayesFactor < 1` at `y₂` (selecting $M_2$) for both inertias.
-/
theorem exists_bidirectional_iwp_rk4_switching_witness_lab :
    iwpStickingRK4Step (labTheta1 + labTheta2) labA labD1 labSamplingTime 0 1 0 0 = 0 ∧
      iwpStickingRK4Step labTheta1 labA labD1 labSamplingTime 0 1 0 0 = 0 ∧
      iwpNonStickingRK4Step labTheta1 labTheta2 labA labD1 labD2 labRC labRS labW20
        labSamplingTime 0 1 0 0 < 0 ∧
      (∃ y₁ y₂ : ℝ,
        1 < iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
            labTheta1 labTheta2 (labTheta1 + labTheta2) labA labD1 labD2 labRC labRS labW20
            labSamplingTime 1 0 y₁ ∧
          iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
            labTheta1 labTheta2 (labTheta1 + labTheta2) labA labD1 labD2 labRC labRS labW20
            labSamplingTime 1 0 y₂ < 1) ∧
      (∃ y₁ y₂ : ℝ,
        1 < iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
            labTheta1 labTheta2 labTheta1 labA labD1 labD2 labRC labRS labW20
            labSamplingTime 1 0 y₁ ∧
          iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
            labTheta1 labTheta2 labTheta1 labA labD1 labD2 labRC labRS labW20
            labSamplingTime 1 0 y₂ < 1) := by
  obtain ⟨hsum0, hneg, hex_sum⟩ :=
    exists_bidirectional_iwp_rk4_switching_witness_of_inertia (labTheta1 + labTheta2)
  obtain ⟨h10, -, hex_1⟩ := exists_bidirectional_iwp_rk4_switching_witness_of_inertia labTheta1
  exact ⟨hsum0, h10, hneg, hex_sum, hex_1⟩

/-- Joint synthesis theorem on the Table-1 laboratory demonstrator parameters
(`labTheta1`, `labTheta2`, `labA`, `labD1`, `labD2`, `labRC`, `labRS`, `labW20`,
`labSamplingTime`, `labInitState`, `labInitEstimate`, `labInitCovP`, `labProcessCovQ`,
`labMeasCovR`, `labAlpha`, `labBeta`, `labNoiseVarNNReal`), certifying:
1. Lagrangian mass-matrix `PosDef`, Stribeck `StrictAntiOn` on `(0, ∞)`, stiction and
   switched-field stationarity at `Papers.arxiv_2204_12269.labInitState`;
2. `Dynamics.IsPortHamiltonian` for non-sticking 3D and sticking 2D models (`labTheta1` and
   `labTheta1 + labTheta2`);
3. EKF `labInitCovP.PosDef`, `labProcessCovQ.PosSemidef`, and `labMeasCovR.PosDef`;
4. Continuous and sampled-data (`labSamplingTime = 0.005`) observability and three-step dead-beat
   annihilation of `labInitState - labInitEstimate ≠ 0`;
5. Passive-observer desired dissipation `PosDef`, initial error Hamiltonian positivity, and
   Hurwitz stability of all closed-loop error matrices at `(labAlpha, labBeta)`;
6. Gaussian conditional output density positivity at `labNoiseVarNNReal` and minimum-innovation
   switching equivalence for `Papers.arxiv_2204_12269.iwpModelBayesFactor`;
7. Uniform exponential decay of the switched passive observer ($\mathrm{NO}_{\mathrm{P}}$) in both
   non-sticking (`∀ s, 1 < K s`) and stiction (`∀ s, K s ≤ 1`) regimes;
8. Concrete Table-1 IWP RK4 bidirectional Bayes-factor switching witness at `xHatPrev = 0`, `M = 1`.
-/
theorem inertia_wheel_pendulum_laboratory_synthesis :
    ((iwpMassMatrix labTheta1 labTheta2).PosDef ∧
      StrictAntiOn (stribeckFriction labRC labRS labW20) (Set.Ioi 0) ∧
      IsInStiction labTheta1 labTheta2 labA labD1 labRS (labInitState 0) (labInitState 1) 0 ∧
      iwpSwitchedVectorField labTheta1 labTheta2 (labTheta1 + labTheta2) labA labD1 labD2
        labRC labRS labW20 0 labInitState = 0) ∧
    (IsPortHamiltonian iwpPHInterconnection (iwpPHDissipation labD1 labD2)
        (iwpShiftedHamiltonian labTheta1 labTheta2 labA)
          (iwpHamiltonianGrad labTheta1 labTheta2 labA) ∧
      IsPortHamiltonian stickingPHInterconnection (stickingPHDissipation labD1)
        (stickingShiftedHamiltonian labTheta1 labA) (stickingHamiltonianGrad labTheta1 labA) ∧
      IsPortHamiltonian stickingPHInterconnection (stickingPHDissipation labD1)
        (stickingShiftedHamiltonian (labTheta1 + labTheta2) labA)
        (stickingHamiltonianGrad (labTheta1 + labTheta2) labA)) ∧
    (labInitCovP.PosDef ∧ labProcessCovQ.PosSemidef ∧ labMeasCovR.PosDef) ∧
    (Matrix.IsObservable (nonStickingLinearA labTheta1 labTheta2 labD1 labD2) nonStickingOutputC ∧
      Matrix.IsObservable (sampledTransition (nonStickingLinearA labTheta1 labTheta2 labD1 labD2)
        labSamplingTime) nonStickingOutputC ∧
      Matrix.IsObservable (sampledTransition (stickingLinearA labTheta1 labD1) labSamplingTime)
        stickingOutputC ∧
      Matrix.IsObservable (sampledTransition (stickingLinearA (labTheta1 + labTheta2) labD1)
        labSamplingTime) stickingOutputC ∧
      (∃ Kd, (sampledTransition (nonStickingLinearA labTheta1 labTheta2 labD1 labD2)
          labSamplingTime - Kd * nonStickingOutputC) ^ 3 = 0 ∧
        ((sampledTransition (nonStickingLinearA labTheta1 labTheta2 labD1 labD2) labSamplingTime -
          Kd * nonStickingOutputC) ^ 3) *ᵥ (labInitState - labInitEstimate) = 0 ∧
        labInitState - labInitEstimate ≠ 0)) ∧
    ((nonStickingDesiredR labD1 labD2 labBeta).PosDef ∧ (stickingDesiredR labD1 labBeta).PosDef ∧
      0 < nonStickingErrorHamiltonian labAlpha labTheta1 labTheta2
        (iwpMomentumLinearMap labTheta1 labTheta2 (labInitState - labInitEstimate)) ∧
      ((iwpPHInterconnection - nonStickingDesiredR labD1 labD2 labBeta) *
        nonStickingErrorHessian labAlpha labTheta1 labTheta2).IsHurwitzStable ∧
      ((stickingPHInterconnection - stickingDesiredR labD1 labBeta) *
        stickingErrorHessian labAlpha labTheta1).IsHurwitzStable ∧
      ((stickingPHInterconnection - stickingDesiredR labD1 labBeta) *
        stickingErrorHessian labAlpha (labTheta1 + labTheta2)).IsHurwitzStable) ∧
    (∀ xHatPrev yk,
      0 < condOutputDensity (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal) iwpAngleOutput
          (iwpStickingRK4Step (labTheta1 + labTheta2) labA labD1 labSamplingTime xHatPrev 0 0) yk ∧
        (1 < iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
            labTheta1 labTheta2 (labTheta1 + labTheta2) labA labD1 labD2 labRC labRS labW20
            labSamplingTime 0 xHatPrev yk ↔
          |yk - iwpNonStickingRK4Step labTheta1 labTheta2 labA labD1 labD2 labRC labRS labW20
              labSamplingTime xHatPrev 0 0 0| <
            |yk - iwpStickingRK4Step (labTheta1 + labTheta2) labA labD1 labSamplingTime
              xHatPrev 0 0 0|)) ∧
    ((∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
        ∀ (θSt a : ℝ) (K u : ℝ → ℝ) (xp xpHat : ℝ → Fin 3 → ℝ),
          (∀ s, HasDerivAt xp (phVectorField iwpPHInterconnection (iwpPHDissipation labD1 labD2)
            iwpPHInputMatrix (iwpHamiltonianGrad labTheta1 labTheta2 a) (xp s) ![u s]) s) →
          (∀ s, HasDerivAt xpHat (switchedPassiveObserverField labTheta1 labTheta2 θSt a
            labD1 labD2 labAlpha labBeta (K s) (u s) (xp s 0) (xpHat s)) s) →
          (∀ s, 1 < K s) → ‖xp t - xpHat t‖ ≤ C * Real.exp (-γ * t) * ‖xp 0 - xpHat 0‖) ∧
      (∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
        ∀ (θSt a : ℝ) (K M Ms : ℝ → ℝ) (x xpHat : ℝ → Fin 3 → ℝ),
          (∀ s, HasDerivAt x (nonAdherentVectorField labTheta1 labTheta2 a labD1 labD2
            (M s) (Ms s) (x s)) s) →
          (∀ s, HasDerivAt xpHat (switchedPassiveObserverField labTheta1 labTheta2 θSt a
            labD1 labD2 labAlpha labBeta (K s) (M s - Ms s) (x s 0) (xpHat s)) s) →
          (∀ s, 1 < K s) →
          let xHat := fun s ↦ (iwpMomentumEquiv labTheta1_pos.ne' labTheta2_pos.ne').symm (xpHat s)
          ‖x t - xHat t‖ ≤ C * Real.exp (-γ * t) * ‖x 0 - xHat 0‖) ∧
      (∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
        ∀ (a : ℝ) (K u : ℝ → ℝ) (xp xpHat : ℝ → Fin 3 → ℝ),
          (∀ s, HasDerivAt (fun τ ↦ ![xp τ 0, xp τ 1])
            (phVectorField stickingPHInterconnection (stickingPHDissipation labD1)
              (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad (labTheta1 + labTheta2) a)
              ![xp s 0, xp s 1] 0) s) →
          (∀ s, HasDerivAt xpHat (switchedPassiveObserverField labTheta1 labTheta2
            (labTheta1 + labTheta2) a labD1 labD2 labAlpha labBeta
            (K s) (u s) (xp s 0) (xpHat s)) s) → (∀ s, K s ≤ 1) →
          ‖![xp t 0, xp t 1] - ![xpHat t 0, xpHat t 1]‖ ≤
            C * Real.exp (-γ * t) * ‖![xp 0 0, xp 0 1] - ![xpHat 0 0, xpHat 0 1]‖ ∧
          xpHat t 2 = xpHat 0 2) ∧
      (∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
        ∀ (a : ℝ) (K u : ℝ → ℝ) (xp xpHat : ℝ → Fin 3 → ℝ),
          (∀ s, HasDerivAt (fun τ ↦ ![xp τ 0, xp τ 1])
            (phVectorField stickingPHInterconnection (stickingPHDissipation labD1)
              (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad labTheta1 a)
              ![xp s 0, xp s 1] 0) s) →
          (∀ s, HasDerivAt xpHat (switchedPassiveObserverField labTheta1 labTheta2
            labTheta1 a labD1 labD2 labAlpha labBeta (K s) (u s) (xp s 0) (xpHat s)) s) →
          (∀ s, K s ≤ 1) →
          ‖![xp t 0, xp t 1] - ![xpHat t 0, xpHat t 1]‖ ≤
            C * Real.exp (-γ * t) * ‖![xp 0 0, xp 0 1] - ![xpHat 0 0, xpHat 0 1]‖ ∧
          xpHat t 2 = xpHat 0 2)) ∧
    (iwpStickingRK4Step (labTheta1 + labTheta2) labA labD1 labSamplingTime 0 1 0 0 = 0 ∧
      iwpStickingRK4Step labTheta1 labA labD1 labSamplingTime 0 1 0 0 = 0 ∧
      iwpNonStickingRK4Step labTheta1 labTheta2 labA labD1 labD2 labRC labRS labW20
        labSamplingTime 0 1 0 0 < 0 ∧
      (∃ y₁ y₂ : ℝ, 1 < iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
          labTheta1 labTheta2 (labTheta1 + labTheta2) labA labD1 labD2 labRC labRS labW20
          labSamplingTime 1 0 y₁ ∧
        iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
          labTheta1 labTheta2 (labTheta1 + labTheta2) labA labD1 labD2 labRC labRS labW20
          labSamplingTime 1 0 y₂ < 1) ∧
      (∃ y₁ y₂ : ℝ, 1 < iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
          labTheta1 labTheta2 labTheta1 labA labD1 labD2 labRC labRS labW20
          labSamplingTime 1 0 y₁ ∧
        iwpModelBayesFactor (ProbabilityTheory.gaussianPDFReal 0 labNoiseVarNNReal)
          labTheta1 labTheta2 labTheta1 labA labD1 labD2 labRC labRS labW20
          labSamplingTime 1 0 y₂ < 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨posDef_iwpMassMatrix labTheta1_pos labTheta2_pos,
      strictAntiOn_stribeckFriction_Ioi labRC_lt_labRS labW20_pos.ne', isInStiction_labInitState,
        ?_⟩
    rw [labInitState_eq_zero, iwpSwitchedVectorField_origin_eq_zero]
  · exact ⟨isPortHamiltonian_iwp labTheta1_pos labTheta2_pos labD1_pos.le labD2_pos.le labA,
      isPortHamiltonian_sticking labTheta1_pos labD1_pos.le labA,
      isPortHamiltonian_sticking (add_pos labTheta1_pos labTheta2_pos) labD1_pos.le labA⟩
  · exact ⟨posDef_labInitCovP, posSemidef_labProcessCovQ, posDef_labMeasCovR⟩
  · obtain ⟨Kd, hpow, _⟩ := exists_deadBeat_gain_sampled_nonSticking_lab
    refine ⟨isObservable_nonStickingLinearA labTheta1_pos labTheta2 labD1 labD2_pos,
      isObservable_sampled_nonSticking_lab, isObservable_sampled_sticking_lab,
      isObservable_sampled_sticking (labTheta1 + labTheta2) labD1 labSamplingTime_pos.ne',
      ⟨Kd, hpow, ?_, labInitError_ne_zero⟩⟩
    rw [hpow, Matrix.zero_mulVec]
  · exact ⟨posDef_nonStickingDesiredR labBeta_pos labD1_pos labD2_pos,
      posDef_stickingDesiredR_lab, nonStickingErrorHamiltonian_pos_of_ne_zero labAlpha_pos
        labTheta1_pos labTheta2_pos iwpMomentumLinearMap_labInitError_ne_zero,
      isHurwitzStable_passiveClosedLoop_lab⟩
  · intro xHatPrev yk
    exact ⟨condOutputDensity_gaussian_pos labNoiseVarNNReal_ne_zero iwpAngleOutput _ yk,
      one_lt_iwpModelBayesFactor_gaussian_iff labNoiseVarNNReal_ne_zero labTheta1 labTheta2
        (labTheta1 + labTheta2) labA labD1 labD2 labRC labRS labW20 labSamplingTime 0 xHatPrev yk⟩
  · obtain ⟨C₁, γ₁, hC₁, hγ₁, hdec₁⟩ := exists_exp_decay_switchedPassiveObserver_stiction_regime
      labAlpha_pos labBeta_pos (add_pos labTheta1_pos labTheta2_pos) labD1_pos.le
    obtain ⟨C₂, γ₂, hC₂, hγ₂, hdec₂⟩ := exists_exp_decay_switchedPassiveObserver_stiction_regime
      labAlpha_pos labBeta_pos labTheta1_pos labD1_pos.le
    exact ⟨exists_exp_decay_switchedPassiveObserver_nonSticking_regime
        labAlpha_pos labBeta_pos labTheta1_pos labTheta2_pos labD1_pos labD2_pos,
      exists_exp_decay_switchedPassiveObserver_nonSticking_regime_vel
        labAlpha_pos labBeta_pos labTheta1_pos labTheta2_pos labD1_pos labD2_pos,
      ⟨C₁, γ₁, hC₁, hγ₁,
        fun t ht a K u xp xpHat ↦ hdec₁ t ht labTheta1 labTheta2 a labD2 K u xp xpHat⟩,
      ⟨C₂, γ₂, hC₂, hγ₂,
        fun t ht a K u xp xpHat ↦ hdec₂ t ht labTheta1 labTheta2 a labD2 K u xp xpHat⟩⟩
  · exact exists_bidirectional_iwp_rk4_switching_witness_lab

end LaboratoryDemonstratorSynthesis

end Papers.arxiv_2204_12269
