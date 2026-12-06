module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverter Control Loops, Park Transformation, and Cross-Axis Decoupling (`arXiv:2209.06760v1`)

This module formalizes Section II-B (Voltage and Current Control Loops) of Mohammad Pirani,
Mehdi Hosseinzadeh, Joshua A. Taylor, and Bruno Sinopoli, *Optimal Active Fault Detection in
Inverter-Based Grids* (`arXiv:2209.06760v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Voltage and Current PI Control Loops**:
  - `voltageError`, `piIntegral`, `piIntegral_zero`, `piController`, `piController_zero_init`,
    `piController_eq_add_piIntegral`, `hasDerivAt_piIntegral`, `hasDerivAt_piIntegral'`.
  - `inverterACVoltageDQ`, `IsThreePhaseCurrentDynamics`.
- **Amplitude-Invariant Synchronous Park Transformation**:
  - `parkMatrixDQ`, `parkRightInvABC`, `parkMatrixDQ_mul_parkRightInvABC`,
    `hasDerivAt_parkMatrixDQ_mulVec`.
- **Cross-Coupled and Decoupled $dq$-Frame Current Dynamics**:
  - `IsCoupledDQCurrentDynamics`, `isCoupledDQCurrentDynamics_of_threePhase`,
    `decouplingControlDQ`, `IsDecoupledDQCurrentDynamics`,
    `isDecoupledDQCurrentDynamics_of_decouplingControlDQ`, `exists_threePhaseCurrentDynamics`.

## Source correspondence

- Eq. (1): `voltageError`, `piIntegral`, `piController`,
  `piController_zero_init`, `hasDerivAt_piIntegral`.
- Eq. (2): `inverterACVoltageDQ`.
- Eq. (3): `IsThreePhaseCurrentDynamics`.
- Eq. (4): `parkMatrixDQ`, `parkRightInvABC`,
  `parkMatrixDQ_mul_parkRightInvABC`, `hasDerivAt_parkMatrixDQ_mulVec`,
  `IsCoupledDQCurrentDynamics`, `isCoupledDQCurrentDynamics_of_threePhase`.
- Eqs. (5)–(6): `decouplingControlDQ`, `IsDecoupledDQCurrentDynamics`,
  `isDecoupledDQCurrentDynamics_of_decouplingControlDQ`.
-/

public section

namespace Papers.arxiv_2209_06760

open scoped Interval Matrix Real

/-! ### 1. Voltage and Current PI Control Loops -/

/-- Point-of-common-coupling tracking error $e_V(t) = V_{\mathrm{PCC}}^{\mathrm{ref}}(t) -
V_{\mathrm{PCC}}(t)$. -/
def voltageError (vRef vPCC : ℝ → ℝ) (t : ℝ) : ℝ := vRef t - vPCC t

lemma voltageError_def (vRef vPCC : ℝ → ℝ) :
    voltageError vRef vPCC = fun t ↦ vRef t - vPCC t := by rfl

@[simp, grind =] lemma voltageError_apply (vRef vPCC : ℝ → ℝ) (t : ℝ) :
    voltageError vRef vPCC t = vRef t - vPCC t := by rfl

/-- Integral-path state $z(t) = z_0 + k_i \int_0^t e(\tau)\,d\tau$ of a PI controller with integral
gain $k_i$ and initial state $z_0$ at $t = 0$. -/
noncomputable def piIntegral (ki : ℝ) (e : ℝ → ℝ) (z0 : ℝ) (t : ℝ) : ℝ :=
  z0 + ki * ∫ τ in (0 : ℝ)..t, e τ

lemma piIntegral_def (ki : ℝ) (e : ℝ → ℝ) (z0 : ℝ) :
    piIntegral ki e z0 = fun t ↦ z0 + ki * ∫ τ in (0 : ℝ)..t, e τ := by rfl

@[simp, grind =] lemma piIntegral_apply (ki : ℝ) (e : ℝ → ℝ) (z0 : ℝ) (t : ℝ) :
    piIntegral ki e z0 t = z0 + ki * ∫ τ in (0 : ℝ)..t, e τ := by rfl

/-- At $t = 0$, the PI integral state `piIntegral ki e z0 0` equals its initial value `z0`. -/
lemma piIntegral_zero (ki : ℝ) (e : ℝ → ℝ) (z0 : ℝ) :
    piIntegral ki e z0 0 = z0 := by simp

/-- Proportional-integral controller output $u(t) = k_p e(t) + (z_0 + k_i \int_0^t e(\tau)\,d\tau)$,
matching the outer voltage controller (`eqn:control1`) and inner current controller at $z_0 = 0$. -/
noncomputable def piController (kp ki : ℝ) (e : ℝ → ℝ) (z0 : ℝ) (t : ℝ) : ℝ :=
  kp * e t + (z0 + ki * ∫ τ in (0 : ℝ)..t, e τ)

lemma piController_def (kp ki : ℝ) (e : ℝ → ℝ) (z0 : ℝ) :
    piController kp ki e z0 = fun t ↦ kp * e t + (z0 + ki * ∫ τ in (0 : ℝ)..t, e τ) := by rfl

@[grind =] lemma piController_apply (kp ki : ℝ) (e : ℝ → ℝ) (z0 : ℝ) (t : ℝ) :
    piController kp ki e z0 t = kp * e t + (z0 + ki * ∫ τ in (0 : ℝ)..t, e τ) := by rfl

/-- Zero-initial-state PI controller output
$u(t) = k_p e(t) + k_i \int_0^t e(\tau)\,d\tau$, matching Eq. (1). -/
@[simp, grind =] lemma piController_zero_init (kp ki : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    piController kp ki e 0 t = kp * e t + ki * ∫ τ in (0 : ℝ)..t, e τ := by
  simp [piController_apply]

/-- Decomposition of `piController` into proportional term plus `piIntegral` state. -/
theorem piController_eq_add_piIntegral (kp ki : ℝ) (e : ℝ → ℝ) (z0 : ℝ) (t : ℝ) :
    piController kp ki e z0 t = kp * e t + piIntegral ki e z0 t := by rfl

/-- For a continuous error signal $e$, the integral state $z(t) = z_0 + k_i \int_0^t e(\tau)\,d\tau$
is differentiable everywhere with derivative $\dot{z}(t) = k_i e(t)$. -/
theorem hasDerivAt_piIntegral {ki : ℝ} {e : ℝ → ℝ} (he : Continuous e) (z0 t : ℝ) :
    HasDerivAt (fun s ↦ z0 + ki * ∫ τ in (0 : ℝ)..s, e τ) (ki * e t) t := by
  have hint : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, e τ) (e t) t :=
    intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable 0 t)
      he.aestronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt
  simpa using (hint.const_mul ki).const_add z0

/-- Named `piIntegral` form of `hasDerivAt_piIntegral` for a continuous error signal $e$. -/
theorem hasDerivAt_piIntegral' {ki : ℝ} {e : ℝ → ℝ} (he : Continuous e) (z0 t : ℝ) :
    HasDerivAt (piIntegral ki e z0) (ki * e t) t := hasDerivAt_piIntegral he z0 t

/-- Inverter AC output voltage in the $dq$ frame $V_i^{dq} = \frac{1}{2} V_{\mathrm{DC}} u_I^{dq}$
as a function of the duty-cycle vector $u_I = (u_I^d, u_I^q)$ (`eqn:hvs8hobiuaf`). -/
noncomputable def inverterACVoltageDQ (p : InverterCircuit) (uI : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ (1 / 2 : ℝ) * p.vDC * uI j

lemma inverterACVoltageDQ_def (p : InverterCircuit) (uI : Fin 2 → ℝ) :
    inverterACVoltageDQ p uI = fun j ↦ (1 / 2 : ℝ) * p.vDC * uI j := by rfl

@[simp, grind =]
lemma inverterACVoltageDQ_apply (p : InverterCircuit) (uI : Fin 2 → ℝ) (j : Fin 2) :
    inverterACVoltageDQ p uI j = (1 / 2 : ℝ) * p.vDC * uI j := by rfl

/-- Balanced three-phase $abc$ converter filter inductor current dynamics
$V_C^j(t) = V_i^j(t) - R_1 I_i^j(t) - L_1 \frac{d I_i^j}{dt}(t)$ for $j \in \{a, b, c\}$
(`eqn:cn0898586a`). -/
def IsThreePhaseCurrentDynamics (p : InverterCircuit) (vC vI iI : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, ∀ j : Fin 3, ∃ dI : ℝ,
    HasDerivAt (fun s ↦ iI s j) dI t ∧ vC t j = vI t j - p.R1 * iI t j - p.L1 * dI

lemma isThreePhaseCurrentDynamics_def (p : InverterCircuit) (vC vI iI : ℝ → Fin 3 → ℝ) :
    IsThreePhaseCurrentDynamics p vC vI iI = (∀ t : ℝ, ∀ j : Fin 3, ∃ dI : ℝ,
      HasDerivAt (fun s ↦ iI s j) dI t ∧ vC t j = vI t j - p.R1 * iI t j - p.L1 * dI) := by rfl

@[simp, grind =] lemma isThreePhaseCurrentDynamics_iff (p : InverterCircuit)
    (vC vI iI : ℝ → Fin 3 → ℝ) :
    IsThreePhaseCurrentDynamics p vC vI iI ↔ ∀ t : ℝ, ∀ j : Fin 3, ∃ dI : ℝ,
      HasDerivAt (fun s ↦ iI s j) dI t ∧ vC t j = vI t j - p.R1 * iI t j - p.L1 * dI := by
  exact Iff.rfl

/-! ### 2. Synchronous Park Transformation and Time-Derivative Identity -/

/-- Amplitude-invariant $2 \times 3$ Park transformation matrix from three-phase $abc$ coordinates
to synchronous $dq$ coordinates at electrical angle $\theta$:
$\frac{2}{3}\begin{bmatrix} \cos\theta & \cos(\theta - 2\pi/3) & \cos(\theta + 2\pi/3) \\
-\sin\theta & -\sin(\theta - 2\pi/3) & -\sin(\theta + 2\pi/3) \end{bmatrix}$. -/
noncomputable def parkMatrixDQ (θ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => (2 / 3 : ℝ) * Real.cos θ
    | 0, 1 => (2 / 3 : ℝ) * Real.cos (θ - 2 * π / 3)
    | 0, 2 => (2 / 3 : ℝ) * Real.cos (θ + 2 * π / 3)
    | 1, 0 => -((2 / 3 : ℝ) * Real.sin θ)
    | 1, 1 => -((2 / 3 : ℝ) * Real.sin (θ - 2 * π / 3))
    | 1, 2 => -((2 / 3 : ℝ) * Real.sin (θ + 2 * π / 3))

lemma parkMatrixDQ_def (θ : ℝ) :
    parkMatrixDQ θ = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => (2 / 3 : ℝ) * Real.cos θ
      | 0, 1 => (2 / 3 : ℝ) * Real.cos (θ - 2 * π / 3)
      | 0, 2 => (2 / 3 : ℝ) * Real.cos (θ + 2 * π / 3)
      | 1, 0 => -((2 / 3 : ℝ) * Real.sin θ)
      | 1, 1 => -((2 / 3 : ℝ) * Real.sin (θ - 2 * π / 3))
      | 1, 2 => -((2 / 3 : ℝ) * Real.sin (θ + 2 * π / 3)) := by rfl

@[simp, grind =] lemma parkMatrixDQ_zero_zero (θ : ℝ) :
    parkMatrixDQ θ 0 0 = (2 / 3 : ℝ) * Real.cos θ := by rfl
@[simp, grind =] lemma parkMatrixDQ_zero_one (θ : ℝ) :
    parkMatrixDQ θ 0 1 = (2 / 3 : ℝ) * Real.cos (θ - 2 * π / 3) := by rfl
@[simp, grind =] lemma parkMatrixDQ_zero_two (θ : ℝ) :
    parkMatrixDQ θ 0 2 = (2 / 3 : ℝ) * Real.cos (θ + 2 * π / 3) := by rfl
@[simp, grind =] lemma parkMatrixDQ_one_zero (θ : ℝ) :
    parkMatrixDQ θ 1 0 = -((2 / 3 : ℝ) * Real.sin θ) := by rfl
@[simp, grind =] lemma parkMatrixDQ_one_one (θ : ℝ) :
    parkMatrixDQ θ 1 1 = -((2 / 3 : ℝ) * Real.sin (θ - 2 * π / 3)) := by rfl
@[simp, grind =] lemma parkMatrixDQ_one_two (θ : ℝ) :
    parkMatrixDQ θ 1 2 = -((2 / 3 : ℝ) * Real.sin (θ + 2 * π / 3)) := by rfl

/-- Right-inverse $3 \times 2$ inverse-Park transformation matrix mapping synchronous $dq$
coordinates to balanced zero-sequence-free three-phase $abc$ coordinates at angle $\theta$:
$\begin{bmatrix} \cos\theta & -\sin\theta \\ \cos(\theta - 2\pi/3) & -\sin(\theta - 2\pi/3) \\
\cos(\theta + 2\pi/3) & -\sin(\theta + 2\pi/3) \end{bmatrix}$. -/
noncomputable def parkRightInvABC (θ : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.cos (θ - 2 * π / 3)
    | 1, 1 => -Real.sin (θ - 2 * π / 3)
    | 2, 0 => Real.cos (θ + 2 * π / 3)
    | 2, 1 => -Real.sin (θ + 2 * π / 3)

lemma parkRightInvABC_def (θ : ℝ) :
    parkRightInvABC θ = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => Real.cos θ
      | 0, 1 => -Real.sin θ
      | 1, 0 => Real.cos (θ - 2 * π / 3)
      | 1, 1 => -Real.sin (θ - 2 * π / 3)
      | 2, 0 => Real.cos (θ + 2 * π / 3)
      | 2, 1 => -Real.sin (θ + 2 * π / 3) := by rfl

@[simp, grind =] lemma parkRightInvABC_zero_zero (θ : ℝ) : parkRightInvABC θ 0 0 = Real.cos θ := by
  rfl
@[simp, grind =] lemma parkRightInvABC_zero_one (θ : ℝ) : parkRightInvABC θ 0 1 = -Real.sin θ := by
  rfl
@[simp, grind =] lemma parkRightInvABC_one_zero (θ : ℝ) :
    parkRightInvABC θ 1 0 = Real.cos (θ - 2 * π / 3) := by rfl
@[simp, grind =] lemma parkRightInvABC_one_one (θ : ℝ) :
    parkRightInvABC θ 1 1 = -Real.sin (θ - 2 * π / 3) := by rfl
@[simp, grind =] lemma parkRightInvABC_two_zero (θ : ℝ) :
    parkRightInvABC θ 2 0 = Real.cos (θ + 2 * π / 3) := by rfl
@[simp, grind =] lemma parkRightInvABC_two_one (θ : ℝ) :
    parkRightInvABC θ 2 1 = -Real.sin (θ + 2 * π / 3) := by rfl

private lemma cos_two_pi_div_three : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The inverse-Park matrix `parkRightInvABC θ` is a right inverse of `parkMatrixDQ θ` for every
angle $\theta \in \mathbb{R}$. -/
theorem parkMatrixDQ_mul_parkRightInvABC (θ : ℝ) :
    parkMatrixDQ θ * parkRightInvABC θ = 1 := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue]
  · change parkMatrixDQ θ 0 0 * parkRightInvABC θ 0 0 +
        parkMatrixDQ θ 0 1 * parkRightInvABC θ 1 0 +
        parkMatrixDQ θ 0 2 * parkRightInvABC θ 2 0 = 1
    simp only [parkMatrixDQ_zero_zero, parkMatrixDQ_zero_one, parkMatrixDQ_zero_two,
      parkRightInvABC_zero_zero, parkRightInvABC_one_zero, parkRightInvABC_two_zero,
      Real.cos_sub, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
    linear_combination hsc + (1 / 3 : ℝ) * Real.sin θ ^ 2 * hs3
  · change parkMatrixDQ θ 0 0 * parkRightInvABC θ 0 1 +
        parkMatrixDQ θ 0 1 * parkRightInvABC θ 1 1 +
        parkMatrixDQ θ 0 2 * parkRightInvABC θ 2 1 = 0
    simp only [parkMatrixDQ_zero_zero, parkMatrixDQ_zero_one, parkMatrixDQ_zero_two,
      parkRightInvABC_zero_one, parkRightInvABC_one_one, parkRightInvABC_two_one,
      Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add,
      cos_two_pi_div_three, sin_two_pi_div_three]
    linear_combination (1 / 3 : ℝ) * Real.sin θ * Real.cos θ * hs3
  · change parkMatrixDQ θ 1 0 * parkRightInvABC θ 0 0 +
        parkMatrixDQ θ 1 1 * parkRightInvABC θ 1 0 +
        parkMatrixDQ θ 1 2 * parkRightInvABC θ 2 0 = 0
    simp only [parkMatrixDQ_one_zero, parkMatrixDQ_one_one, parkMatrixDQ_one_two,
      parkRightInvABC_zero_zero, parkRightInvABC_one_zero, parkRightInvABC_two_zero,
      Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add,
      cos_two_pi_div_three, sin_two_pi_div_three]
    linear_combination (1 / 3 : ℝ) * Real.sin θ * Real.cos θ * hs3
  · change parkMatrixDQ θ 1 0 * parkRightInvABC θ 0 1 +
        parkMatrixDQ θ 1 1 * parkRightInvABC θ 1 1 +
        parkMatrixDQ θ 1 2 * parkRightInvABC θ 2 1 = 1
    simp only [parkMatrixDQ_one_zero, parkMatrixDQ_one_one, parkMatrixDQ_one_two,
      parkRightInvABC_zero_one, parkRightInvABC_one_one, parkRightInvABC_two_one,
      Real.sin_sub, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three]
    linear_combination hsc + (1 / 3 : ℝ) * Real.cos θ ^ 2 * hs3

private lemma hasDerivAt_cos_shift {θ : ℝ → ℝ} {ω t : ℝ} (hθ : HasDerivAt θ ω t) (δ : ℝ) :
    HasDerivAt (fun s ↦ (2 / 3 : ℝ) * Real.cos (θ s + δ))
      (-ω * ((2 / 3 : ℝ) * Real.sin (θ t + δ))) t := by
  convert (hθ.add_const δ).cos.const_mul (2 / 3 : ℝ) using 1; ring

private lemma hasDerivAt_neg_sin_shift {θ : ℝ → ℝ} {ω t : ℝ} (hθ : HasDerivAt θ ω t) (δ : ℝ) :
    HasDerivAt (fun s ↦ -((2 / 3 : ℝ) * Real.sin (θ s + δ)))
      (-ω * ((2 / 3 : ℝ) * Real.cos (θ t + δ))) t := by
  convert ((hθ.add_const δ).sin.const_mul (2 / 3 : ℝ)).neg using 1; ring

/-- Time-derivative identity for the synchronous Park transformation `parkMatrixDQ (θ t) *ᵥ iI t`
along an angle trajectory with instantaneous angular velocity $\dot{\theta}(t) = \omega$:
$\frac{d}{dt}(P(\theta) I_i)_d = \omega I_i^q + (P(\theta) \dot{I}_i)_d$ and
$\frac{d}{dt}(P(\theta) I_i)_q = -\omega I_i^d + (P(\theta) \dot{I}_i)_q$. -/
theorem hasDerivAt_parkMatrixDQ_mulVec {θ : ℝ → ℝ} {ω t : ℝ} {iI : ℝ → Fin 3 → ℝ}
    {dI : Fin 3 → ℝ} (hθ : HasDerivAt θ ω t)
    (hi : ∀ k : Fin 3, HasDerivAt (fun s ↦ iI s k) (dI k) t) :
    HasDerivAt (fun s ↦ (parkMatrixDQ (θ s) *ᵥ iI s) 0)
        (ω * (parkMatrixDQ (θ t) *ᵥ iI t) 1 + (parkMatrixDQ (θ t) *ᵥ dI) 0) t ∧
      HasDerivAt (fun s ↦ (parkMatrixDQ (θ s) *ᵥ iI s) 1)
        (-ω * (parkMatrixDQ (θ t) *ᵥ iI t) 0 + (parkMatrixDQ (θ t) *ᵥ dI) 1) t := by
  have hc0 : HasDerivAt (fun s ↦ (2 / 3 : ℝ) * Real.cos (θ s))
      (-ω * ((2 / 3 : ℝ) * Real.sin (θ t))) t := by simpa using hasDerivAt_cos_shift hθ 0
  have hc1 : HasDerivAt (fun s ↦ (2 / 3 : ℝ) * Real.cos (θ s - 2 * π / 3))
      (-ω * ((2 / 3 : ℝ) * Real.sin (θ t - 2 * π / 3))) t := by
    simpa [sub_eq_add_neg] using hasDerivAt_cos_shift hθ (-(2 * π / 3))
  have hc2 := hasDerivAt_cos_shift hθ (2 * π / 3)
  have hs0 : HasDerivAt (fun s ↦ -((2 / 3 : ℝ) * Real.sin (θ s)))
      (-ω * ((2 / 3 : ℝ) * Real.cos (θ t))) t := by simpa using hasDerivAt_neg_sin_shift hθ 0
  have hs1 : HasDerivAt (fun s ↦ -((2 / 3 : ℝ) * Real.sin (θ s - 2 * π / 3)))
      (-ω * ((2 / 3 : ℝ) * Real.cos (θ t - 2 * π / 3))) t := by
    simpa [sub_eq_add_neg] using hasDerivAt_neg_sin_shift hθ (-(2 * π / 3))
  have hs2 := hasDerivAt_neg_sin_shift hθ (2 * π / 3)
  constructor
  · have hd0 := ((hc0.mul (hi 0)).add (hc1.mul (hi 1))).add (hc2.mul (hi 2))
    have hfun0 : (fun s ↦ (parkMatrixDQ (θ s) *ᵥ iI s) 0) =
        ((((fun s ↦ (2 / 3 : ℝ) * Real.cos (θ s)) * fun s ↦ iI s 0) +
          (fun s ↦ (2 / 3 : ℝ) * Real.cos (θ s - 2 * π / 3)) * fun s ↦ iI s 1) +
          (fun s ↦ (2 / 3 : ℝ) * Real.cos (θ s + 2 * π / 3)) * fun s ↦ iI s 2) := by
      ext s; simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    rw [hfun0]; convert hd0 using 1
    simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Fin.isValue,
      parkMatrixDQ_zero_zero, parkMatrixDQ_zero_one, parkMatrixDQ_zero_two,
      parkMatrixDQ_one_zero, parkMatrixDQ_one_one, parkMatrixDQ_one_two]; ring
  · have hd1 := ((hs0.mul (hi 0)).add (hs1.mul (hi 1))).add (hs2.mul (hi 2))
    have hfun1 : (fun s ↦ (parkMatrixDQ (θ s) *ᵥ iI s) 1) =
        ((((fun s ↦ -((2 / 3 : ℝ) * Real.sin (θ s))) * fun s ↦ iI s 0) +
          (fun s ↦ -((2 / 3 : ℝ) * Real.sin (θ s - 2 * π / 3))) * fun s ↦ iI s 1) +
          (fun s ↦ -((2 / 3 : ℝ) * Real.sin (θ s + 2 * π / 3))) * fun s ↦ iI s 2) := by
      ext s; simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    rw [hfun1]; convert hd1 using 1
    simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Fin.isValue,
      parkMatrixDQ_zero_zero, parkMatrixDQ_zero_one, parkMatrixDQ_zero_two,
      parkMatrixDQ_one_zero, parkMatrixDQ_one_one, parkMatrixDQ_one_two]; ring

/-! ### 3. Cross-Coupled and Decoupled dq-Frame Current Dynamics -/

/-- Cross-coupled synchronous $dq$-frame filter inductor current dynamics (`eqn:c568ssbg86a`):
$V_C^d = \frac{1}{2} V_{\mathrm{DC}} u_I^d - R_1 I_i^d + \omega L_1 I_i^q - L_1 \frac{d I_i^d}{dt}$
and
$V_C^q = \frac{1}{2} V_{\mathrm{DC}} u_I^q - R_1 I_i^q - \omega L_1 I_i^d - L_1 \frac{d I_i^q}{dt}$.
-/
def IsCoupledDQCurrentDynamics (p : InverterCircuit) (ω : ℝ)
    (vCDQ uIDQ iIDQ : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ, ∃ dId dIq : ℝ,
    HasDerivAt (fun s ↦ iIDQ s 0) dId t ∧ HasDerivAt (fun s ↦ iIDQ s 1) dIq t ∧
    vCDQ t 0 = (1 / 2 : ℝ) * p.vDC * uIDQ t 0 - p.R1 * iIDQ t 0 +
      ω * p.L1 * iIDQ t 1 - p.L1 * dId ∧
    vCDQ t 1 = (1 / 2 : ℝ) * p.vDC * uIDQ t 1 - p.R1 * iIDQ t 1 -
      ω * p.L1 * iIDQ t 0 - p.L1 * dIq

lemma isCoupledDQCurrentDynamics_def (p : InverterCircuit) (ω : ℝ)
    (vCDQ uIDQ iIDQ : ℝ → Fin 2 → ℝ) :
    IsCoupledDQCurrentDynamics p ω vCDQ uIDQ iIDQ = (∀ t : ℝ, ∃ dId dIq : ℝ,
      HasDerivAt (fun s ↦ iIDQ s 0) dId t ∧ HasDerivAt (fun s ↦ iIDQ s 1) dIq t ∧
      vCDQ t 0 = (1 / 2 : ℝ) * p.vDC * uIDQ t 0 - p.R1 * iIDQ t 0 +
        ω * p.L1 * iIDQ t 1 - p.L1 * dId ∧
      vCDQ t 1 = (1 / 2 : ℝ) * p.vDC * uIDQ t 1 - p.R1 * iIDQ t 1 -
        ω * p.L1 * iIDQ t 0 - p.L1 * dIq) := by rfl

@[simp, grind =] lemma isCoupledDQCurrentDynamics_iff (p : InverterCircuit) (ω : ℝ)
    (vCDQ uIDQ iIDQ : ℝ → Fin 2 → ℝ) :
    IsCoupledDQCurrentDynamics p ω vCDQ uIDQ iIDQ ↔ ∀ t : ℝ, ∃ dId dIq : ℝ,
      HasDerivAt (fun s ↦ iIDQ s 0) dId t ∧ HasDerivAt (fun s ↦ iIDQ s 1) dIq t ∧
      vCDQ t 0 = (1 / 2 : ℝ) * p.vDC * uIDQ t 0 - p.R1 * iIDQ t 0 +
        ω * p.L1 * iIDQ t 1 - p.L1 * dId ∧
      vCDQ t 1 = (1 / 2 : ℝ) * p.vDC * uIDQ t 1 - p.R1 * iIDQ t 1 -
        ω * p.L1 * iIDQ t 0 - p.L1 * dIq := by exact Iff.rfl

/-- Applying the Park transformation `parkMatrixDQ (θ t)` to three-phase inductor dynamics
(`IsThreePhaseCurrentDynamics`) with synchronous angular velocity $\dot{\theta}(t) = \omega$ and
inverter $dq$ AC voltage `inverterACVoltageDQ p (uIDQ t)` yields the coupled $dq$ dynamics
`IsCoupledDQCurrentDynamics` (`eqn:c568ssbg86a`). -/
theorem isCoupledDQCurrentDynamics_of_threePhase {p : InverterCircuit} {ω : ℝ} {θ : ℝ → ℝ}
    {vC vI iI : ℝ → Fin 3 → ℝ} {uIDQ : ℝ → Fin 2 → ℝ}
    (hθ : ∀ t : ℝ, HasDerivAt θ ω t) (h3 : IsThreePhaseCurrentDynamics p vC vI iI)
    (hvI : ∀ t : ℝ, parkMatrixDQ (θ t) *ᵥ vI t = inverterACVoltageDQ p (uIDQ t)) :
    IsCoupledDQCurrentDynamics p ω (fun t ↦ parkMatrixDQ (θ t) *ᵥ vC t) uIDQ
      (fun t ↦ parkMatrixDQ (θ t) *ᵥ iI t) := by
  intro t
  choose dI hdI hvC using h3 t
  obtain ⟨hd, hq⟩ := hasDerivAt_parkMatrixDQ_mulVec (hθ t) hdI
  refine ⟨ω * (parkMatrixDQ (θ t) *ᵥ iI t) 1 + (parkMatrixDQ (θ t) *ᵥ dI) 0,
    -ω * (parkMatrixDQ (θ t) *ᵥ iI t) 0 + (parkMatrixDQ (θ t) *ᵥ dI) 1, hd, hq, ?_, ?_⟩
  · have hv0 := congr_fun (hvI t) 0
    simp only [inverterACVoltageDQ_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three,
      Fin.isValue] at hv0 ⊢
    rw [hvC 0, hvC 1, hvC 2]; linear_combination hv0
  · have hv1 := congr_fun (hvI t) 1
    simp only [inverterACVoltageDQ_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three,
      Fin.isValue] at hv1 ⊢
    rw [hvC 0, hvC 1, hvC 2]; linear_combination hv1

/-- Feedforward cross-axis decoupling duty-cycle law
$u_I^d = \frac{2(\hat{u}_I^d - L_1 \omega I_i^q)}{V_{\mathrm{DC}}}$,
$u_I^q = \frac{2(\hat{u}_I^q + L_1 \omega I_i^d)}{V_{\mathrm{DC}}}$. -/
noncomputable def decouplingControlDQ (p : InverterCircuit) (ω : ℝ)
    (uHat iI : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * (uHat 0 - p.L1 * ω * iI 1) / p.vDC, 2 * (uHat 1 + p.L1 * ω * iI 0) / p.vDC]

lemma decouplingControlDQ_def (p : InverterCircuit) (ω : ℝ) (uHat iI : Fin 2 → ℝ) :
    decouplingControlDQ p ω uHat iI =
      ![2 * (uHat 0 - p.L1 * ω * iI 1) / p.vDC, 2 * (uHat 1 + p.L1 * ω * iI 0) / p.vDC] := by rfl

@[simp, grind =] lemma decouplingControlDQ_zero (p : InverterCircuit) (ω : ℝ)
    (uHat iI : Fin 2 → ℝ) :
    decouplingControlDQ p ω uHat iI 0 = 2 * (uHat 0 - p.L1 * ω * iI 1) / p.vDC := by rfl

@[simp, grind =] lemma decouplingControlDQ_one (p : InverterCircuit) (ω : ℝ)
    (uHat iI : Fin 2 → ℝ) :
    decouplingControlDQ p ω uHat iI 1 = 2 * (uHat 1 + p.L1 * ω * iI 0) / p.vDC := by rfl

/-- Decoupled synchronous $dq$-frame filter inductor current dynamics (`eqn:c56168sd4gaga`):
$V_C^d = \hat{u}_I^d - R_1 I_i^d - L_1 \frac{d I_i^d}{dt}$ and
$V_C^q = \hat{u}_I^q - R_1 I_i^q - L_1 \frac{d I_i^q}{dt}$. -/
def IsDecoupledDQCurrentDynamics (p : InverterCircuit)
    (vCDQ uHatDQ iIDQ : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ, ∃ dId dIq : ℝ,
    HasDerivAt (fun s ↦ iIDQ s 0) dId t ∧ HasDerivAt (fun s ↦ iIDQ s 1) dIq t ∧
    vCDQ t 0 = uHatDQ t 0 - p.R1 * iIDQ t 0 - p.L1 * dId ∧
    vCDQ t 1 = uHatDQ t 1 - p.R1 * iIDQ t 1 - p.L1 * dIq

lemma isDecoupledDQCurrentDynamics_def (p : InverterCircuit)
    (vCDQ uHatDQ iIDQ : ℝ → Fin 2 → ℝ) :
    IsDecoupledDQCurrentDynamics p vCDQ uHatDQ iIDQ = (∀ t : ℝ, ∃ dId dIq : ℝ,
      HasDerivAt (fun s ↦ iIDQ s 0) dId t ∧ HasDerivAt (fun s ↦ iIDQ s 1) dIq t ∧
      vCDQ t 0 = uHatDQ t 0 - p.R1 * iIDQ t 0 - p.L1 * dId ∧
      vCDQ t 1 = uHatDQ t 1 - p.R1 * iIDQ t 1 - p.L1 * dIq) := by rfl

@[simp, grind =] lemma isDecoupledDQCurrentDynamics_iff (p : InverterCircuit)
    (vCDQ uHatDQ iIDQ : ℝ → Fin 2 → ℝ) :
    IsDecoupledDQCurrentDynamics p vCDQ uHatDQ iIDQ ↔ ∀ t : ℝ, ∃ dId dIq : ℝ,
      HasDerivAt (fun s ↦ iIDQ s 0) dId t ∧ HasDerivAt (fun s ↦ iIDQ s 1) dIq t ∧
      vCDQ t 0 = uHatDQ t 0 - p.R1 * iIDQ t 0 - p.L1 * dId ∧
      vCDQ t 1 = uHatDQ t 1 - p.R1 * iIDQ t 1 - p.L1 * dIq := by exact Iff.rfl

/-- Whenever $V_{\mathrm{DC}} \neq 0$, substituting the decoupling control law
`decouplingControlDQ p ω (uHatDQ t) (iIDQ t)` into `IsCoupledDQCurrentDynamics` cancels the
$\pm \omega L_1 I_i$ cross-coupling terms and yields `IsDecoupledDQCurrentDynamics`
(`eqn:c56168sd4gaga`). -/
theorem isDecoupledDQCurrentDynamics_of_decouplingControlDQ {p : InverterCircuit}
    (hvDC : p.vDC ≠ 0) {ω : ℝ} {vCDQ uHatDQ iIDQ : ℝ → Fin 2 → ℝ}
    (hc : IsCoupledDQCurrentDynamics p ω vCDQ
      (fun t ↦ decouplingControlDQ p ω (uHatDQ t) (iIDQ t)) iIDQ) :
    IsDecoupledDQCurrentDynamics p vCDQ uHatDQ iIDQ := by
  intro t
  obtain ⟨dId, dIq, hdId, hdIq, eq0, eq1⟩ := hc t
  refine ⟨dId, dIq, hdId, hdIq, ?_, ?_⟩
  · dsimp only at eq0; rw [decouplingControlDQ_zero] at eq0; rw [eq0]; field_simp [hvDC]; ring
  · dsimp only at eq1; rw [decouplingControlDQ_one] at eq1; rw [eq1]; field_simp [hvDC]; ring

/-- Concrete non-trivial producer witness for `IsThreePhaseCurrentDynamics` and
`isCoupledDQCurrentDynamics_of_threePhase`: for any `p : InverterCircuit`, angular frequency
`ω : ℝ`, and duty-cycle trajectory `uIDQ : ℝ → Fin 2 → ℝ`, taking electrical angle
$\theta(t) = \omega t$ and balanced non-zero three-phase current
$I_i(t) = P_{\mathrm{inv}}(\omega t)\,[1, 0]^\top$ produces trajectories $V_C, V_i, I_i$
satisfying `IsThreePhaseCurrentDynamics p vC vI iI`,
$P(\omega t)\,V_i(t) = \frac{1}{2} V_{\mathrm{DC}} u_I^{dq}(t)$, and
$P(\omega t)\,I_i(t) = [1, 0]^\top$. -/
theorem exists_threePhaseCurrentDynamics (p : InverterCircuit) (ω : ℝ)
    (uIDQ : ℝ → Fin 2 → ℝ) :
    ∃ vC vI iI : ℝ → Fin 3 → ℝ,
      IsThreePhaseCurrentDynamics p vC vI iI ∧
      (∀ t : ℝ, parkMatrixDQ (ω * t) *ᵥ vI t = inverterACVoltageDQ p (uIDQ t)) ∧
      (fun t : ℝ ↦ parkMatrixDQ (ω * t) *ᵥ iI t) = fun _ ↦ ![1, 0] := by
  let iI : ℝ → Fin 3 → ℝ := fun t ↦ parkRightInvABC (ω * t) *ᵥ ![1, 0]
  let dI : ℝ → Fin 3 → ℝ := fun t ↦
    ![-ω * Real.sin (ω * t),
      -ω * Real.sin (ω * t - 2 * π / 3),
      -ω * Real.sin (ω * t + 2 * π / 3)]
  let vI : ℝ → Fin 3 → ℝ := fun t ↦
    parkRightInvABC (ω * t) *ᵥ inverterACVoltageDQ p (uIDQ t)
  let vC : ℝ → Fin 3 → ℝ := fun t ↦ vI t - p.R1 • iI t - p.L1 • dI t
  refine ⟨vC, vI, iI, ?_, ?_, ?_⟩
  · intro t j
    have hcos : ∀ δ : ℝ, HasDerivAt (fun s ↦ Real.cos (ω * s + δ))
        (-ω * Real.sin (ω * t + δ)) t := by
      intro δ
      have hlin : HasDerivAt (fun s : ℝ ↦ ω * s + δ) ω t := by
        simpa using ((hasDerivAt_id t).const_mul ω).add_const δ
      convert hlin.cos using 1
      ring
    refine ⟨dI t j, ?_, rfl⟩
    fin_cases j
    · have hfun : (fun s ↦ iI s 0) = fun s ↦ Real.cos (ω * s) := by
        ext s; simp [iI, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ iI s 0) (dI t 0) t
      rw [hfun]
      simpa [dI] using hcos 0
    · have hfun : (fun s ↦ iI s 1) = fun s ↦ Real.cos (ω * s - 2 * π / 3) := by
        ext s; simp [iI, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ iI s 1) (dI t 1) t
      rw [hfun]
      simpa [dI, sub_eq_add_neg] using hcos (-(2 * π / 3))
    · have hfun : (fun s ↦ iI s 2) = fun s ↦ Real.cos (ω * s + 2 * π / 3) := by
        ext s; simp [iI, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ iI s 2) (dI t 2) t
      rw [hfun]
      simpa [dI] using hcos (2 * π / 3)
  · intro t
    dsimp only [vI]
    rw [Matrix.mulVec_mulVec, parkMatrixDQ_mul_parkRightInvABC, Matrix.one_mulVec]
  · ext t j
    dsimp only [iI]
    rw [Matrix.mulVec_mulVec, parkMatrixDQ_mul_parkRightInvABC, Matrix.one_mulVec]

attribute [nolint defsWithUnderscore]
  voltageError piIntegral piController inverterACVoltageDQ IsThreePhaseCurrentDynamics
  parkMatrixDQ parkRightInvABC IsCoupledDQCurrentDynamics decouplingControlDQ
  IsDecoupledDQCurrentDynamics

end Papers.arxiv_2209_06760
