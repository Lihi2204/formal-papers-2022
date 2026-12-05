module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jeltsema, "Time-Varying Capacitors
   as Lossless Two-Port Devices", arXiv:2210.14057, https://arxiv.org/abs/2210.14057. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14057.OnePortODE
public import PaperLib.Dynamics.Flow.DissipativeSystem.Passivity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two-Port Completeness, Electromechanical Coupling, and the Two-Capacitor Paradox

This module formalizes Sections 5, 6, and 7 of Dimitri Jeltsema, *Time-Varying Capacitors as
Lossless Two-Port Devices* (`arXiv:2210.14057v1`), proving all results in Lean with standard
axioms on real-valued functions, Euclidean two-port spaces, and Lebesgue interval integrals.

Augmenting the one-port time-varying capacitor with the capacitance-rate input $\dot{C}(t) = U(t)$
elevates the stored electrostatic energy $S(Q, C) = \frac{1}{2C}Q^2$ to a time-invariant state
function whose partial derivatives yield the conjugated port outputs $V = Q/C$ and
$F = -\frac{1}{2C^2}Q^2$. Along admissible trajectories, $\frac{d}{dt}S(Q(t), C(t)) = V(t)I(t) +
F(t)U(t)$, certifying that the two-port capacitor behavior is lossless passive (hence passive
and cyclo-lossless passive) with respect to the power-conjugate inner-product supply rate.
Coupling the capacitance $C(\Theta)$ to a rotating plate of moment of inertia $J$ and angular
momentum $P = J\dot{\Theta}$ cancels the internal back-EMF torque in the total electromechanical
energy $S(Q, C(\Theta)) + \frac{1}{2J}P^2$, leaving only electrical and external mechanical port
power. Integrating $F(t)U(t)$ across a charge-conserving linear capacitance transition from $C_0$
to $2C_0$ accounts for the exact $-\frac{1}{4C_0}Q^2$ energy difference in the two-capacitor
paradox, and the final section establishes the dual two-port differential power balance for a
time-varying inductor $\Phi(t) = L(t)I(t)$.

## Main declarations

- **Two-port capacitor energy, outputs, and differential power balance (Section 5.1)**:
  - `Papers.arxiv_2210_14057.twoPortCapEnergy`, `Papers.arxiv_2210_14057.twoPortCapEnergy_def`,
    `Papers.arxiv_2210_14057.twoPortCapEnergy_apply`,
    `Papers.arxiv_2210_14057.twoPortCapEnergy_nonneg`,
    `Papers.arxiv_2210_14057.twoPortCapEnergy_eq_zero_iff`.
  - `Papers.arxiv_2210_14057.twoPortCapVoltage`,
    `Papers.arxiv_2210_14057.twoPortCapVoltage_def`,
    `Papers.arxiv_2210_14057.twoPortCapVoltage_apply`,
    `Papers.arxiv_2210_14057.twoPortCapForce`, `Papers.arxiv_2210_14057.twoPortCapForce_def`,
    `Papers.arxiv_2210_14057.twoPortCapForce_apply`.
  - `Papers.arxiv_2210_14057.hasDerivAt_twoPortCapEnergy_left`,
    `Papers.arxiv_2210_14057.hasDerivAt_twoPortCapEnergy_right`,
    `Papers.arxiv_2210_14057.hasDerivAt_twoPortCapEnergy`.
- **Behavioral two-port port-Hamiltonian passivity (Section 5.1)**:
  - `Papers.arxiv_2210_14057.twoPortCapBehavior`,
    `Papers.arxiv_2210_14057.twoPortCapBehavior_def`,
    `Papers.arxiv_2210_14057.mem_twoPortCapBehavior_iff`,
    `Papers.arxiv_2210_14057.twoPortCapBehavior_nonempty`.
  - `Papers.arxiv_2210_14057.hasLocallyIntegrableSupply_twoPortCapBehavior`,
    `Papers.arxiv_2210_14057.isLosslessStorageFunction_twoPortCapBehavior`,
    `Papers.arxiv_2210_14057.isLosslessPassiveBehavior_twoPortCapBehavior`,
    `Papers.arxiv_2210_14057.isPassiveBehavior_twoPortCapBehavior`,
    `Papers.arxiv_2210_14057.isCycloLosslessPassiveBehavior_twoPortCapBehavior`,
    `Papers.arxiv_2210_14057.nonneg_integral_passivity_twoPortCapBehavior_of_uncharged`.
- **Coupled electromechanical capacitor dynamics (Section 5.2)**:
  - `Papers.arxiv_2210_14057.electromechEnergy`,
    `Papers.arxiv_2210_14057.electromechEnergy_def`,
    `Papers.arxiv_2210_14057.electromechEnergy_apply`,
    `Papers.arxiv_2210_14057.electromechEnergy_nonneg`.
  - `Papers.arxiv_2210_14057.hasDerivAt_electromechEnergy`,
    `Papers.arxiv_2210_14057.hasDerivAt_electromechEnergy_zero_torque`.
- **Charge-conserving transition and two-capacitor paradox (Section 6)**:
  - `Papers.arxiv_2210_14057.stepRampInput`, `Papers.arxiv_2210_14057.stepRampInput_def`,
    `Papers.arxiv_2210_14057.stepRampInput_apply`,
    `Papers.arxiv_2210_14057.stepRampCap`, `Papers.arxiv_2210_14057.stepRampCap_def`,
    `Papers.arxiv_2210_14057.stepRampCap_apply`,
    `Papers.arxiv_2210_14057.stepRampCap_pos`, `Papers.arxiv_2210_14057.continuous_stepRampCap`.
  - `Papers.arxiv_2210_14057.integral_twoPortCapForce_stepRamp`,
    `Papers.arxiv_2210_14057.twoPortCapEnergy_double_init`,
    `Papers.arxiv_2210_14057.twoPortCapEnergy_double`,
    `Papers.arxiv_2210_14057.twoCapacitorParadox_mechanical_work`,
    `Papers.arxiv_2210_14057.tendsto_twoCapacitorParadox_mechanical_work`,
    `Papers.arxiv_2210_14057.integral_twoPortCapForce_unitStep`,
    `Papers.arxiv_2210_14057.integral_twoPortCapForce_unitStep_eq_paradox_iff`,
    `Papers.arxiv_2210_14057.tendsto_integral_stepRampInput_mul`,
    `Papers.arxiv_2210_14057.tendsto_integral_unitStepInput_mul`.
- **Inductive dual two-port power balance (Section 7)**:
  - `Papers.arxiv_2210_14057.inductorFlux`, `Papers.arxiv_2210_14057.inductorFlux_def`,
    `Papers.arxiv_2210_14057.inductorFlux_apply`,
    `Papers.arxiv_2210_14057.inductorVoltage`, `Papers.arxiv_2210_14057.inductorVoltage_def`,
    `Papers.arxiv_2210_14057.inductorVoltage_apply`,
    `Papers.arxiv_2210_14057.hasDerivAt_inductorFlux`,
    `Papers.arxiv_2210_14057.deriv_inductorFlux_eq_inductorVoltage`.
  - `Papers.arxiv_2210_14057.twoPortInductorEnergy`,
    `Papers.arxiv_2210_14057.twoPortInductorEnergy_def`,
    `Papers.arxiv_2210_14057.twoPortInductorEnergy_apply`,
    `Papers.arxiv_2210_14057.twoPortInductorCurrent`,
    `Papers.arxiv_2210_14057.twoPortInductorCurrent_def`,
    `Papers.arxiv_2210_14057.twoPortInductorCurrent_apply`,
    `Papers.arxiv_2210_14057.twoPortInductorForce`,
    `Papers.arxiv_2210_14057.twoPortInductorForce_def`,
    `Papers.arxiv_2210_14057.twoPortInductorForce_apply`,
    `Papers.arxiv_2210_14057.hasDerivAt_twoPortInductorEnergy`,
    `Papers.arxiv_2210_14057.twoPortInductorBehavior`,
    `Papers.arxiv_2210_14057.isLosslessPassiveBehavior_twoPortInductorBehavior`.

## Source correspondence

Corresponds to Dimitri Jeltsema, *Time-Varying Capacitors as Lossless Two-Port Devices*,
`arXiv:2210.14057v1` (`Jeltsema_TV_caps_V10.tex`, lines 219–337):
- Section 5.1: `\label{eq:TVC_complete_states}`, and `\label{eq:TVC_complete_S}`
  (lines 227–256).
- Section 5.2: angular momentum $P = J\dot{\Theta}$ and position-modulated
  capacitance $Q(t) = C(\Theta(t))V(t)$ (lines 257–269).
- Section 6: `\label{eq:changing_C}`, mechanical work integral, and impulsive limit $T \to 0^+$
  (lines 270–323).
- Section 7 (`Final remarks`): time-varying inductor flux $\Phi(t) = L(t)I(t)$ and voltage
  $V(t) = L(t)\dot{I}(t) + \dot{L}(t)I(t)$ (lines 330–334).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_14057

open PaperLib.Dynamics

/-! ### Section 5.1: Two-Port Capacitor Energy, Conjugated Outputs, and Power Balance -/

/-- Stored electrostatic energy $S(Q, C) = \frac{1}{2C}Q^2$ of a two-port time-varying
capacitor as a time-invariant function of charge $Q$ and capacitance $C$. -/
noncomputable def twoPortCapEnergy (Q C : ℝ) : ℝ :=
  (1 / (2 * C)) * Q ^ 2

/-- Definitional equality for `twoPortCapEnergy`. -/
theorem twoPortCapEnergy_def :
    twoPortCapEnergy = fun Q C ↦ (1 / (2 * C)) * Q ^ 2 :=
  rfl

/-- Evaluation of `twoPortCapEnergy` at charge `Q` and capacitance `C`. -/
@[simp, grind =]
theorem twoPortCapEnergy_apply (Q C : ℝ) :
    twoPortCapEnergy Q C = (1 / (2 * C)) * Q ^ 2 :=
  rfl

/-- Stored electrostatic energy is nonnegative whenever capacitance `C` is positive. -/
theorem twoPortCapEnergy_nonneg {Q C : ℝ} (hC : 0 < C) :
    0 ≤ twoPortCapEnergy Q C := by
  rw [twoPortCapEnergy_apply]
  positivity

/-- For nonzero capacitance `C`, the stored electrostatic energy vanishes if and only if the
charge `Q` is zero. -/
theorem twoPortCapEnergy_eq_zero_iff {Q C : ℝ} (hC : C ≠ 0) :
    twoPortCapEnergy Q C = 0 ↔ Q = 0 := by
  rw [twoPortCapEnergy_apply, mul_eq_zero, sq_eq_zero_iff]
  exact or_iff_right (one_div_ne_zero (mul_ne_zero two_ne_zero hC))

/-- Conjugated electrical port output $V(Q, C) = Q / C = \partial_Q S(Q, C)$. -/
noncomputable def twoPortCapVoltage (Q C : ℝ) : ℝ :=
  Q / C

/-- Definitional equality for `twoPortCapVoltage`. -/
theorem twoPortCapVoltage_def :
    twoPortCapVoltage = fun Q C ↦ Q / C :=
  rfl

/-- Evaluation of `twoPortCapVoltage` at charge `Q` and capacitance `C`. -/
@[simp, grind =]
theorem twoPortCapVoltage_apply (Q C : ℝ) :
    twoPortCapVoltage Q C = Q / C :=
  rfl

/-- Conjugated mechanical port output (back EMF)
$F(Q, C) = -\frac{1}{2C^2}Q^2 = \partial_C S(Q, C)$. -/
noncomputable def twoPortCapForce (Q C : ℝ) : ℝ :=
  -(1 / (2 * C ^ 2)) * Q ^ 2

/-- Definitional equality for `twoPortCapForce`. -/
theorem twoPortCapForce_def :
    twoPortCapForce = fun Q C ↦ -(1 / (2 * C ^ 2)) * Q ^ 2 :=
  rfl

/-- Evaluation of `twoPortCapForce` at charge `Q` and capacitance `C`. -/
@[simp, grind =]
theorem twoPortCapForce_apply (Q C : ℝ) :
    twoPortCapForce Q C = -(1 / (2 * C ^ 2)) * Q ^ 2 :=
  rfl

/-- Partial derivative of `twoPortCapEnergy` with respect to charge `Q` equals
`twoPortCapVoltage Q C` whenever `C ≠ 0`. -/
theorem hasDerivAt_twoPortCapEnergy_left (Q : ℝ) {C : ℝ} (hC : C ≠ 0) :
    HasDerivAt (fun q ↦ twoPortCapEnergy q C) (twoPortCapVoltage Q C) Q := by
  have hpow : HasDerivAt (fun q : ℝ ↦ q ^ 2) ((2 : ℕ) * Q ^ (2 - 1)) Q := hasDerivAt_pow 2 Q
  have hmul : HasDerivAt (fun q : ℝ ↦ (1 / (2 * C)) * q ^ 2)
      ((1 / (2 * C)) * ((2 : ℕ) * Q ^ (2 - 1))) Q := hpow.const_mul (1 / (2 * C))
  have hval : (1 / (2 * C)) * ((2 : ℕ) * Q ^ (2 - 1)) = twoPortCapVoltage Q C := by
    rw [twoPortCapVoltage_apply]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hC]
  simpa only [twoPortCapEnergy_def, hval] using hmul

/-- Partial derivative of `twoPortCapEnergy` with respect to capacitance `C` equals
`twoPortCapForce Q C` whenever `C ≠ 0`. -/
theorem hasDerivAt_twoPortCapEnergy_right (Q : ℝ) {C : ℝ} (hC : C ≠ 0) :
    HasDerivAt (fun c ↦ twoPortCapEnergy Q c) (twoPortCapForce Q C) C := by
  have hlin : HasDerivAt (fun c : ℝ ↦ 2 * c) 2 C := by
    simpa using hasDerivAt_const_mul (2 : ℝ)
  have hinv : HasDerivAt (fun c : ℝ ↦ (2 * c)⁻¹) (-2 / (2 * C) ^ 2) C :=
    hlin.inv (mul_ne_zero two_ne_zero hC)
  have hmul : HasDerivAt (fun c : ℝ ↦ (1 / (2 * c)) * Q ^ 2)
      ((-2 / (2 * C) ^ 2) * Q ^ 2) C := by
    simpa only [one_div] using hinv.mul_const (Q ^ 2)
  have hval : (-2 / (2 * C) ^ 2) * Q ^ 2 = twoPortCapForce Q C := by
    rw [twoPortCapForce_apply]
    field_simp [hC]
  simpa only [twoPortCapEnergy_def, hval] using hmul

/-- Two-port differential power-balance identity: along trajectories with `C t ≠ 0`,
$\frac{d}{dt}S(Q(t), C(t)) = V(t)I(t) + F(t)U(t)$. -/
theorem hasDerivAt_twoPortCapEnergy {Q C : ℝ → ℝ} {i' u' t : ℝ} (hC : C t ≠ 0)
    (hQ : HasDerivAt Q i' t) (hC' : HasDerivAt C u' t) :
    HasDerivAt (fun τ ↦ twoPortCapEnergy (Q τ) (C τ))
      (twoPortCapVoltage (Q t) (C t) * i' + twoPortCapForce (Q t) (C t) * u') t := by
  have h2C : 2 * C t ≠ 0 := mul_ne_zero two_ne_zero hC
  have hcoeff : HasDerivAt (fun τ ↦ 1 / (2 * C τ)) (-(1 / (2 * C t ^ 2)) * u') t := by
    have h1 : HasDerivAt (fun τ ↦ (2 * C τ)⁻¹) (-(2 * u') / (2 * C t) ^ 2) t :=
      (hC'.const_mul (2 : ℝ)).inv h2C
    have hval : -(2 * u') / (2 * C t) ^ 2 = -(1 / (2 * C t ^ 2)) * u' := by
      field_simp [hC]
    simpa only [one_div, hval] using h1
  have hqsq : HasDerivAt (fun τ ↦ Q τ ^ 2) ((2 : ℕ) * Q t ^ (2 - 1) * i') t :=
    hQ.pow 2
  have hprod : HasDerivAt (fun τ ↦ (1 / (2 * C τ)) * Q τ ^ 2)
      ((-(1 / (2 * C t ^ 2)) * u') * Q t ^ 2 +
        (1 / (2 * C t)) * ((2 : ℕ) * Q t ^ (2 - 1) * i')) t :=
    hcoeff.fun_mul hqsq
  have hval : (-(1 / (2 * C t ^ 2)) * u') * Q t ^ 2 +
      (1 / (2 * C t)) * ((2 : ℕ) * Q t ^ (2 - 1) * i') =
      twoPortCapVoltage (Q t) (C t) * i' + twoPortCapForce (Q t) (C t) * u' := by
    rw [twoPortCapVoltage_apply, twoPortCapForce_apply]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hC]
    ring
  simpa only [twoPortCapEnergy_def, hval] using hprod

/-! ### Section 5.1: Behavioral Two-Port Port-Hamiltonian Passivity -/

/-- Behavioral two-port port-Hamiltonian model of a lossless time-varying capacitor with state
`(Q, C) : {x : ℝ × ℝ // 0 < x.2}`, input `u(t) = (I(t), U(t)) ∈ EuclideanSpace ℝ (Fin 2)`, and
conjugated output `y(t) = (V(t), F(t)) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def twoPortCapBehavior :
    Set ((ℝ → {x : ℝ × ℝ // 0 < x.2}) ×
      (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
  {xw | let Q : ℝ → ℝ := fun t ↦ (xw.1 t).1.1
    let C : ℝ → ℝ := fun t ↦ (xw.1 t).1.2
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (xw.2 t).1
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (xw.2 t).2
    Differentiable ℝ Q ∧
      Differentiable ℝ C ∧
      Continuous u ∧
      (∀ t : ℝ, HasDerivAt Q (u t 0) t) ∧
      (∀ t : ℝ, HasDerivAt C (u t 1) t) ∧
      (∀ t : ℝ, y t 0 = twoPortCapVoltage (Q t) (C t)) ∧
      ∀ t : ℝ, y t 1 = twoPortCapForce (Q t) (C t)}

/-- Definitional equality for `twoPortCapBehavior`. -/
theorem twoPortCapBehavior_def :
    twoPortCapBehavior =
      {xw : (ℝ → {x : ℝ × ℝ // 0 < x.2}) ×
        (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) |
        Differentiable ℝ (fun t ↦ (xw.1 t).1.1) ∧
          Differentiable ℝ (fun t ↦ (xw.1 t).1.2) ∧
          Continuous (fun t ↦ (xw.2 t).1) ∧
          (∀ t : ℝ, HasDerivAt (fun τ ↦ (xw.1 τ).1.1) ((xw.2 t).1 0) t) ∧
          (∀ t : ℝ, HasDerivAt (fun τ ↦ (xw.1 τ).1.2) ((xw.2 t).1 1) t) ∧
          (∀ t : ℝ, (xw.2 t).2 0 = twoPortCapVoltage (xw.1 t).1.1 (xw.1 t).1.2) ∧
          ∀ t : ℝ, (xw.2 t).2 1 = twoPortCapForce (xw.1 t).1.1 (xw.1 t).1.2} :=
  rfl

/-- Membership characterization for `twoPortCapBehavior`. -/
@[simp, grind =]
theorem mem_twoPortCapBehavior_iff
    {xw : (ℝ → {x : ℝ × ℝ // 0 < x.2}) ×
      (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} :
    xw ∈ twoPortCapBehavior ↔
      Differentiable ℝ (fun t ↦ (xw.1 t).1.1) ∧
        Differentiable ℝ (fun t ↦ (xw.1 t).1.2) ∧
        Continuous (fun t ↦ (xw.2 t).1) ∧
        (∀ t : ℝ, HasDerivAt (fun τ ↦ (xw.1 τ).1.1) ((xw.2 t).1 0) t) ∧
        (∀ t : ℝ, HasDerivAt (fun τ ↦ (xw.1 τ).1.2) ((xw.2 t).1 1) t) ∧
        (∀ t : ℝ, (xw.2 t).2 0 = twoPortCapVoltage (xw.1 t).1.1 (xw.1 t).1.2) ∧
        ∀ t : ℝ, (xw.2 t).2 1 = twoPortCapForce (xw.1 t).1.1 (xw.1 t).1.2 :=
  Iff.rfl

/-- Any initial charge `Q₀` and positive capacitance `C₀ > 0` witness a stationary equilibrium
trajectory in `twoPortCapBehavior`. -/
theorem exists_mem_twoPortCapBehavior_of_pos (Q₀ : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ xw ∈ twoPortCapBehavior, xw.1 0 = ⟨(Q₀, C₀), hC₀⟩ := by
  let y₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![twoPortCapVoltage Q₀ C₀, twoPortCapForce Q₀ C₀]
  refine ⟨(fun _ ↦ ⟨(Q₀, C₀), hC₀⟩, fun _ ↦ (0, y₀)), ?_, rfl⟩
  rw [mem_twoPortCapBehavior_iff]
  refine ⟨differentiable_const Q₀, differentiable_const C₀, continuous_const,
    fun t ↦ ?_, fun t ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · simpa using hasDerivAt_const t Q₀
  · simpa using hasDerivAt_const t C₀

/-- The two-port time-varying capacitor behavior is nonempty. -/
theorem twoPortCapBehavior_nonempty : twoPortCapBehavior.Nonempty := by
  obtain ⟨xw, hxw, _⟩ := exists_mem_twoPortCapBehavior_of_pos 0 zero_lt_one
  exact ⟨xw, hxw⟩

private lemma passivitySupplyRate_twoPortCapBehavior_eq
    {xw : (ℝ → {x : ℝ × ℝ // 0 < x.2}) ×
      (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hxw : xw ∈ twoPortCapBehavior) (t : ℝ) :
    passivitySupplyRate (xw.2 t) =
      twoPortCapVoltage (xw.1 t).1.1 (xw.1 t).1.2 * (xw.2 t).1 0 +
        twoPortCapForce (xw.1 t).1.1 (xw.1 t).1.2 * (xw.2 t).1 1 := by
  obtain ⟨-, -, -, -, -, hy0, hy1⟩ := mem_twoPortCapBehavior_iff.mp hxw
  rw [passivitySupplyRate_euclideanSpace, Fin.sum_univ_two]
  change (xw.2 t).2 0 * (xw.2 t).1 0 + (xw.2 t).2 1 * (xw.2 t).1 1 = _
  rw [hy0 t, hy1 t]

/-- Every admissible trajectory in `twoPortCapBehavior` has locally Lebesgue interval-integrable
passivity supply rate. -/
theorem hasLocallyIntegrableSupply_twoPortCapBehavior :
    HasLocallyIntegrableSupply twoPortCapBehavior passivitySupplyRate := by
  rw [hasLocallyIntegrableSupply_iff]
  intro xw hxw t₁ t₂
  obtain ⟨hQ_diff, hC_diff, hu_cont, -, -, -, -⟩ := mem_twoPortCapBehavior_iff.mp hxw
  have hQ_cont : Continuous (fun t ↦ (xw.1 t).1.1) := hQ_diff.continuous
  have hC_cont : Continuous (fun t ↦ (xw.1 t).1.2) := hC_diff.continuous
  have hC_ne : ∀ t : ℝ, (xw.1 t).1.2 ≠ 0 := fun t ↦ (xw.1 t).2.ne'
  have hV_cont : Continuous (fun t ↦ twoPortCapVoltage (xw.1 t).1.1 (xw.1 t).1.2) :=
    hQ_cont.div hC_cont hC_ne
  have hF_cont : Continuous (fun t ↦ twoPortCapForce (xw.1 t).1.1 (xw.1 t).1.2) := by
    have hden : ∀ t : ℝ, 2 * (xw.1 t).1.2 ^ 2 ≠ 0 :=
      fun t ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hC_ne t))
    have hfrac : Continuous (fun t ↦ (1 : ℝ) / (2 * (xw.1 t).1.2 ^ 2)) :=
      continuous_const.div (continuous_const.mul (hC_cont.pow 2)) hden
    exact hfrac.neg.mul (hQ_cont.pow 2)
  have hu0_cont : Continuous (fun t ↦ (xw.2 t).1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hu_cont
  have hu1_cont : Continuous (fun t ↦ (xw.2 t).1 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hu_cont
  have hsup_eq : (fun t ↦ passivitySupplyRate (xw.2 t)) =
      fun t ↦ twoPortCapVoltage (xw.1 t).1.1 (xw.1 t).1.2 * (xw.2 t).1 0 +
        twoPortCapForce (xw.1 t).1.1 (xw.1 t).1.2 * (xw.2 t).1 1 :=
    funext (passivitySupplyRate_twoPortCapBehavior_eq hxw)
  rw [hsup_eq]
  exact ((hV_cont.mul hu0_cont).add (hF_cont.mul hu1_cont)).intervalIntegrable t₁ t₂

/-- The electrostatic stored energy $S(Q, C) = \frac{1}{2C}Q^2$ is a lossless passive storage
function for `twoPortCapBehavior`. -/
theorem isLosslessStorageFunction_twoPortCapBehavior :
    IsLosslessStorageFunction twoPortCapBehavior passivitySupplyRate
      (fun x : {x : ℝ × ℝ // 0 < x.2} ↦ twoPortCapEnergy x.1.1 x.1.2) := by
  refine isLosslessStorageFunction_of_forall_hasDerivAt
    hasLocallyIntegrableSupply_twoPortCapBehavior fun xw hxw t ↦ ?_
  obtain ⟨-, -, -, hQ, hC, -, -⟩ := mem_twoPortCapBehavior_iff.mp hxw
  rw [passivitySupplyRate_twoPortCapBehavior_eq hxw t]
  exact hasDerivAt_twoPortCapEnergy (xw.1 t).2.ne' (hQ t) (hC t)

/-- The two-port time-varying capacitor behavior is lossless passive. -/
theorem isLosslessPassiveBehavior_twoPortCapBehavior :
    IsLosslessPassiveBehavior twoPortCapBehavior := by
  rw [isLosslessPassiveBehavior_iff, isLosslessBehavior_iff]
  exact ⟨fun x ↦ twoPortCapEnergy x.1.1 x.1.2, fun x ↦ twoPortCapEnergy_nonneg x.2,
    isLosslessStorageFunction_twoPortCapBehavior⟩

/-- The two-port time-varying capacitor behavior is passive. -/
theorem isPassiveBehavior_twoPortCapBehavior :
    IsPassiveBehavior twoPortCapBehavior :=
  isLosslessPassiveBehavior_twoPortCapBehavior.isPassiveBehavior

/-- The two-port time-varying capacitor behavior is cyclo-lossless passive. -/
theorem isCycloLosslessPassiveBehavior_twoPortCapBehavior :
    IsCycloLosslessPassiveBehavior twoPortCapBehavior :=
  isLosslessPassiveBehavior_twoPortCapBehavior.isCycloLosslessPassiveBehavior

/-- Along any admissible trajectory of `twoPortCapBehavior` initialized in an uncharged state
$Q(0) = 0$, the cumulative two-port supplied energy
$\int_0^t (V(\tau)I(\tau) + F(\tau)U(\tau))\,d\tau$ is nonnegative for every $t \ge 0$. -/
theorem nonneg_integral_passivity_twoPortCapBehavior_of_uncharged
    {xw : (ℝ → {x : ℝ × ℝ // 0 < x.2}) ×
      (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hxw : xw ∈ twoPortCapBehavior) (hQ₀ : (xw.1 0).1.1 = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ τ in (0 : ℝ)..t, passivitySupplyRate (xw.2 τ) := by
  have hS₀ : twoPortCapEnergy (xw.1 0).1.1 (xw.1 0).1.2 = 0 := by
    rw [hQ₀, twoPortCapEnergy_apply]
    ring
  simp_rw [passivitySupplyRate_apply]
  exact nonneg_integral_passivity_of_grounded
    isLosslessStorageFunction_twoPortCapBehavior.isStorageFunction
    (fun x ↦ twoPortCapEnergy_nonneg x.2) hxw hS₀ ht

/-! ### Section 5.2: Mechanical Side of the Picture -/

/-- Total stored energy $H(Q, \Theta, P) = S(Q, C(\Theta)) + \frac{1}{2J}P^2$ of an
electromechanical variable-capacitance device with moment of inertia $J$, angular displacement
$\Theta$, and angular momentum $P$. -/
noncomputable def electromechEnergy (C : ℝ → ℝ) (J Q Θ P : ℝ) : ℝ :=
  twoPortCapEnergy Q (C Θ) + (1 / (2 * J)) * P ^ 2

/-- Definitional equality for `electromechEnergy`. -/
theorem electromechEnergy_def (C : ℝ → ℝ) :
    electromechEnergy C = fun J Q Θ P ↦ twoPortCapEnergy Q (C Θ) + (1 / (2 * J)) * P ^ 2 :=
  rfl

/-- Evaluation of `electromechEnergy`. -/
@[simp, grind =]
theorem electromechEnergy_apply (C : ℝ → ℝ) (J Q Θ P : ℝ) :
    electromechEnergy C J Q Θ P = twoPortCapEnergy Q (C Θ) + (1 / (2 * J)) * P ^ 2 :=
  rfl

/-- Total electromechanical energy is nonnegative whenever $C(\Theta) > 0$ and $J > 0$. -/
theorem electromechEnergy_nonneg {C : ℝ → ℝ} {J Q Θ P : ℝ} (hC : 0 < C Θ) (hJ : 0 < J) :
    0 ≤ electromechEnergy C J Q Θ P := by
  rw [electromechEnergy_apply]
  have hcap := twoPortCapEnergy_nonneg (Q := Q) hC
  positivity

/-- Power balance of the coupled electromechanical capacitor: with constitutive voltage
$V = Q(t)/C(\Theta(t))$, angular velocity $\dot{\Theta}(t) = P(t)/J$, and mechanical momentum
equation $\dot{P}(t) = -F(Q(t), C(\Theta(t)))C'(\Theta(t)) + \tau_{\mathrm{ext}}$, the internal
coupling torque cancels and $\frac{d}{dt}\bigl(S(Q(t), C(\Theta(t))) + \frac{1}{2J}P(t)^2\bigr) =
V I(t) + \tau_{\mathrm{ext}} \frac{P(t)}{J}$. -/
theorem hasDerivAt_electromechEnergy {C Q Θ P : ℝ → ℝ} {J c' i' τ_ext t : ℝ}
    (hJ : J ≠ 0) (hC_ne : C (Θ t) ≠ 0) (hC : HasDerivAt C c' (Θ t))
    (hΘ : HasDerivAt Θ (P t / J) t)
    (hP : HasDerivAt P (-twoPortCapForce (Q t) (C (Θ t)) * c' + τ_ext) t)
    (hQ : HasDerivAt Q i' t) :
    HasDerivAt (fun τ ↦ electromechEnergy C J (Q τ) (Θ τ) (P τ))
      ((Q t / C (Θ t)) * i' + τ_ext * (P t / J)) t := by
  have hCΘ : HasDerivAt (fun τ ↦ C (Θ τ)) (c' * (P t / J)) t := hC.comp t hΘ
  have hcap : HasDerivAt (fun τ ↦ twoPortCapEnergy (Q τ) (C (Θ τ)))
      (twoPortCapVoltage (Q t) (C (Θ t)) * i' +
        twoPortCapForce (Q t) (C (Θ t)) * (c' * (P t / J))) t :=
    hasDerivAt_twoPortCapEnergy hC_ne hQ hCΘ
  have hPsq : HasDerivAt (fun τ ↦ P τ ^ 2)
      ((2 : ℕ) * P t ^ (2 - 1) * (-twoPortCapForce (Q t) (C (Θ t)) * c' + τ_ext)) t :=
    hP.pow 2
  have hkin : HasDerivAt (fun τ ↦ (1 / (2 * J)) * P τ ^ 2)
      ((1 / (2 * J)) * ((2 : ℕ) * P t ^ (2 - 1) *
        (-twoPortCapForce (Q t) (C (Θ t)) * c' + τ_ext))) t :=
    hPsq.const_mul (1 / (2 * J))
  have hval : twoPortCapVoltage (Q t) (C (Θ t)) * i' +
      twoPortCapForce (Q t) (C (Θ t)) * (c' * (P t / J)) +
      (1 / (2 * J)) * ((2 : ℕ) * P t ^ (2 - 1) *
        (-twoPortCapForce (Q t) (C (Θ t)) * c' + τ_ext)) =
      (Q t / C (Θ t)) * i' + τ_ext * (P t / J) := by
    rw [twoPortCapVoltage_apply]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hJ]
    ring
  simpa only [electromechEnergy_def, hval] using hcap.fun_add hkin

/-- Corollary: under zero external mechanical torque ($\tau_{\mathrm{ext}} = 0$), the coupled
electromechanical capacitor is lossless passive at its electrical port $(I, V)$. -/
theorem hasDerivAt_electromechEnergy_zero_torque {C Q Θ P : ℝ → ℝ} {J c' i' t : ℝ}
    (hJ : J ≠ 0) (hC_ne : C (Θ t) ≠ 0) (hC : HasDerivAt C c' (Θ t))
    (hΘ : HasDerivAt Θ (P t / J) t)
    (hP : HasDerivAt P (-twoPortCapForce (Q t) (C (Θ t)) * c') t)
    (hQ : HasDerivAt Q i' t) :
    HasDerivAt (fun τ ↦ electromechEnergy C J (Q τ) (Θ τ) (P τ))
      ((Q t / C (Θ t)) * i') t := by
  have hP' : HasDerivAt P (-twoPortCapForce (Q t) (C (Θ t)) * c' + 0) t := by
    simpa only [add_zero] using hP
  simpa only [zero_mul, add_zero] using
    hasDerivAt_electromechEnergy hJ hC_ne hC hΘ hP' hQ

/-! ### Section 6: A Two Capacitor-Like "Paradox" -/

/-- Piecewise-constant mechanical capacitance-rate input $U(t) = (C_1 - C_0)/T$ on $[0, T)$ and
$0$ outside $[0, T)$ driving a linear transition from $C_0$ to $C_1$ over duration $T$. -/
noncomputable def stepRampInput (C₀ C₁ T t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < T then (C₁ - C₀) / T else 0

/-- Definitional equality for `stepRampInput`. -/
theorem stepRampInput_def :
    stepRampInput = fun C₀ C₁ T t ↦ if 0 ≤ t ∧ t < T then (C₁ - C₀) / T else 0 :=
  rfl

/-- Evaluation of `stepRampInput`. -/
@[simp, grind =]
theorem stepRampInput_apply (C₀ C₁ T t : ℝ) :
    stepRampInput C₀ C₁ T t = if 0 ≤ t ∧ t < T then (C₁ - C₀) / T else 0 :=
  rfl

/-- Continuous piecewise-linear capacitance trajectory transitioning from $C_0$ at $t \le 0$ to
$C_1$ at $t \ge T$ via $C(t) = C_0 + \frac{C_1 - C_0}{T}t$ on $[0, T)$. -/
noncomputable def stepRampCap (C₀ C₁ T t : ℝ) : ℝ :=
  if t < 0 then C₀ else if t < T then C₀ + ((C₁ - C₀) / T) * t else C₁

/-- Definitional equality for `stepRampCap`. -/
theorem stepRampCap_def :
    stepRampCap = fun C₀ C₁ T t ↦
      if t < 0 then C₀ else if t < T then C₀ + ((C₁ - C₀) / T) * t else C₁ :=
  rfl

/-- Evaluation of `stepRampCap`. -/
@[simp, grind =]
theorem stepRampCap_apply (C₀ C₁ T t : ℝ) :
    stepRampCap C₀ C₁ T t =
      if t < 0 then C₀ else if t < T then C₀ + ((C₁ - C₀) / T) * t else C₁ :=
  rfl

/-- Evaluating `stepRampCap C₀ C₁ T` at $t = 0$ yields $C_0$ whenever $T > 0$. -/
theorem stepRampCap_zero (C₀ C₁ : ℝ) {T : ℝ} (hT : 0 < T) :
    stepRampCap C₀ C₁ T 0 = C₀ := by
  simp [stepRampCap_apply, hT]

/-- Evaluating `stepRampCap C₀ C₁ T` at $t = T$ yields $C_1$ whenever $T > 0$. -/
theorem stepRampCap_self (C₀ C₁ : ℝ) {T : ℝ} (hT : 0 < T) :
    stepRampCap C₀ C₁ T T = C₁ := by
  simp [stepRampCap_apply, hT.not_gt]

/-- On the open interval $(0, T)$, `stepRampCap C₀ C₁ T t` equals $C_0 + \frac{C_1 - C_0}{T}t$. -/
theorem stepRampCap_of_mem_Ioo {C₀ C₁ T t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    stepRampCap C₀ C₁ T t = C₀ + ((C₁ - C₀) / T) * t := by
  rw [stepRampCap_apply, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr ht.1.le h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h ht.2).elim)]

/-- If $C_0 > 0$, $C_1 > 0$, and $T > 0$, then `stepRampCap C₀ C₁ T t` is strictly positive for
every $t \in \mathbb{R}$. -/
theorem stepRampCap_pos {C₀ C₁ T : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hT : 0 < T) (t : ℝ) :
    0 < stepRampCap C₀ C₁ T t := by
  rw [stepRampCap_apply]
  split_ifs with ht₀ htT
  · exact hC₀
  · have ht_nonneg : 0 ≤ t := not_lt.mp ht₀
    have hcomb : C₀ + ((C₁ - C₀) / T) * t = C₀ * (1 - t / T) + C₁ * (t / T) := by
      field_simp [hT.ne']
      ring
    rw [hcomb]
    have h1 : 0 < 1 - t / T := sub_pos.mpr ((div_lt_one hT).mpr htT)
    have h2 : 0 ≤ t / T := div_nonneg ht_nonneg hT.le
    positivity
  · exact hC₁

private lemma stepRampCap_eq_add_mul_max_min (C₀ C₁ : ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    stepRampCap C₀ C₁ T t = C₀ + ((C₁ - C₀) / T) * max 0 (min T t) := by
  rw [stepRampCap_apply]
  split_ifs with ht₀ htT
  · have hmin : min T t = t := min_eq_right (ht₀.trans hT).le
    rw [hmin, max_eq_left ht₀.le, mul_zero, add_zero]
  · have ht_nonneg : 0 ≤ t := not_lt.mp ht₀
    have hmin : min T t = t := min_eq_right htT.le
    rw [hmin, max_eq_right ht_nonneg]
  · have ht_ge : T ≤ t := not_lt.mp htT
    have hmin : min T t = T := min_eq_left ht_ge
    rw [hmin, max_eq_right hT.le]
    field_simp [hT.ne']
    ring

/-- For $T > 0$, the piecewise-linear capacitance trajectory `stepRampCap C₀ C₁ T` is continuous
on $\mathbb{R}$. -/
theorem continuous_stepRampCap (C₀ C₁ : ℝ) {T : ℝ} (hT : 0 < T) :
    Continuous (stepRampCap C₀ C₁ T) := by
  have hfun : stepRampCap C₀ C₁ T = fun t ↦ C₀ + ((C₁ - C₀) / T) * max 0 (min T t) :=
    funext (stepRampCap_eq_add_mul_max_min C₀ C₁ hT)
  rw [hfun]
  exact continuous_const.add
    (continuous_const.mul (continuous_const.max (continuous_const.min continuous_id)))

/-- Mechanical work done across a charge-conserving linear capacitance transition from $C_0 > 0$
to $C_1 > 0$ over duration $T > 0$:
$\int_0^T F(Q, C(t))U(t)\,dt = S(Q, C_1) - S(Q, C_0)$. -/
theorem integral_twoPortCapForce_stepRamp (Q : ℝ) {C₀ C₁ T : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, twoPortCapForce Q (stepRampCap C₀ C₁ T t) * stepRampInput C₀ C₁ T t =
      twoPortCapEnergy Q C₁ - twoPortCapEnergy Q C₀ := by
  have hcont : Continuous (fun t ↦ twoPortCapEnergy Q (stepRampCap C₀ C₁ T t)) := by
    have hcap_cont := continuous_stepRampCap C₀ C₁ hT
    have hcap_ne : ∀ t : ℝ, stepRampCap C₀ C₁ T t ≠ 0 :=
      fun t ↦ (stepRampCap_pos hC₀ hC₁ hT t).ne'
    have hfrac : Continuous (fun t ↦ (1 : ℝ) / (2 * stepRampCap C₀ C₁ T t)) :=
      continuous_const.div (continuous_const.mul hcap_cont)
        (fun t ↦ mul_ne_zero two_ne_zero (hcap_ne t))
    exact hfrac.mul continuous_const
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ twoPortCapEnergy Q (stepRampCap C₀ C₁ T τ))
        (twoPortCapForce Q (stepRampCap C₀ C₁ T t) * stepRampInput C₀ C₁ T t) t := by
    intro t ht
    have hlin : HasDerivAt (fun τ : ℝ ↦ C₀ + ((C₁ - C₀) / T) * τ) ((C₁ - C₀) / T) t := by
      simpa using (hasDerivAt_const t C₀).fun_add (hasDerivAt_const_mul ((C₁ - C₀) / T))
    have heq_nhds : stepRampCap C₀ C₁ T =ᶠ[nhds t] fun τ ↦ C₀ + ((C₁ - C₀) / T) * τ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      exact stepRampCap_of_mem_Ioo hτ
    have hcap_deriv : HasDerivAt (stepRampCap C₀ C₁ T) (stepRampInput C₀ C₁ T t) t := by
      rw [stepRampInput_apply, ite_eq_left_iff.mpr (fun h ↦ (h ⟨ht.1.le, ht.2⟩).elim)]
      exact hlin.congr_of_eventuallyEq heq_nhds
    have hfull := hasDerivAt_twoPortCapEnergy (stepRampCap_pos hC₀ hC₁ hT t).ne'
      (hasDerivAt_const t Q) hcap_deriv
    simpa only [mul_zero, zero_add] using hfull
  have hint : IntervalIntegrable
      (fun t ↦ twoPortCapForce Q (stepRampCap C₀ C₁ T t) * stepRampInput C₀ C₁ T t)
      MeasureTheory.volume 0 T := by
    let g : ℝ → ℝ := fun t ↦ twoPortCapForce Q (stepRampCap C₀ C₁ T t) * ((C₁ - C₀) / T)
    have hg_cont : Continuous g := by
      have hcap_cont := continuous_stepRampCap C₀ C₁ hT
      have hcap_ne : ∀ t : ℝ, stepRampCap C₀ C₁ T t ≠ 0 :=
        fun t ↦ (stepRampCap_pos hC₀ hC₁ hT t).ne'
      have hfrac : Continuous (fun t ↦ (1 : ℝ) / (2 * stepRampCap C₀ C₁ T t ^ 2)) :=
        continuous_const.div (continuous_const.mul (hcap_cont.pow 2))
          (fun t ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hcap_ne t)))
      exact (hfrac.neg.mul continuous_const).mul continuous_const
    refine IntervalIntegrable.congr_ae (hg_cont.intervalIntegrable 0 T) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton T)] with t ht ht_ne
    rw [Set.uIoc_of_le hT.le] at ht
    have ht_lt : t < T := lt_of_le_of_ne ht.2 ht_ne
    simp [g, stepRampInput_apply, ht.1.le, ht_lt]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hderiv hint
      hcont.continuousAt.continuousWithinAt hcont.continuousAt.continuousWithinAt]
  dsimp only
  rw [stepRampCap_self C₀ C₁ hT, stepRampCap_zero C₀ C₁ hT]

/-- Initial stored energy $S(Q, C_0) = \frac{1}{2C_0}Q^2$ before capacitance doubling. -/
theorem twoPortCapEnergy_double_init (Q C₀ : ℝ) :
    twoPortCapEnergy Q C₀ = (1 / (2 * C₀)) * Q ^ 2 :=
  rfl

/-- Final stored energy $S(Q, 2C_0) = \frac{1}{4C_0}Q^2$ after capacitance doubling. -/
theorem twoPortCapEnergy_double (Q C₀ : ℝ) :
    twoPortCapEnergy Q (2 * C₀) = (1 / (4 * C₀)) * Q ^ 2 := by
  rw [twoPortCapEnergy_apply]
  ring

/-- Resolution of the two-capacitor paradox for any finite transition duration $T > 0$:
the mechanical work extracted during a charge-conserving capacitance doubling from $C_0$ to $2C_0$
equals $-\frac{1}{4C_0}Q^2$, accounting for the exact drop from $\frac{1}{2C_0}Q^2$ to
$\frac{1}{4C_0}Q^2$. -/
theorem twoCapacitorParadox_mechanical_work (Q : ℝ) {C₀ T : ℝ} (hC₀ : 0 < C₀) (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T,
      twoPortCapForce Q (stepRampCap C₀ (2 * C₀) T t) * stepRampInput C₀ (2 * C₀) T t =
      -(1 / (4 * C₀)) * Q ^ 2 := by
  rw [integral_twoPortCapForce_stepRamp Q hC₀ (mul_pos two_pos hC₀) hT,
    twoPortCapEnergy_double, twoPortCapEnergy_double_init]
  ring

/-- Impulsive switching limit $T \to 0^+$: the mechanical work integral
$\int_0^T F(Q, C(t))U(t)\,dt$ converges to $-\frac{1}{4C_0}Q^2$ as $T \to 0^+$. -/
theorem tendsto_twoCapacitorParadox_mechanical_work (Q : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    Filter.Tendsto
      (fun T ↦ ∫ t in (0 : ℝ)..T,
        twoPortCapForce Q (stepRampCap C₀ (2 * C₀) T t) * stepRampInput C₀ (2 * C₀) T t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (4 * C₀)) * Q ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (twoCapacitorParadox_mechanical_work Q hC₀ hT).symm

/-- Mechanical work integral for the unit-step capacitance transition $C_1 = C_0 + 1$ driven by
$U(t) = 1/T$ on $[0, T)$:
$\int_0^T F(Q, C(t))U(t)\,dt = -\frac{1}{2C_0(C_0 + 1)}Q^2$. -/
theorem integral_twoPortCapForce_unitStep (Q : ℝ) {C₀ T : ℝ} (hC₀ : 0 < C₀) (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T,
      twoPortCapForce Q (stepRampCap C₀ (C₀ + 1) T t) * stepRampInput C₀ (C₀ + 1) T t =
      -(1 / (2 * C₀ * (C₀ + 1))) * Q ^ 2 := by
  have hC₁ : 0 < C₀ + 1 := by linarith
  rw [integral_twoPortCapForce_stepRamp Q hC₀ hC₁ hT,
    twoPortCapEnergy_apply, twoPortCapEnergy_apply]
  field_simp [hC₀.ne', hC₁.ne']
  ring

/-- For $C_0 > 0$, $T > 0$, and $Q \neq 0$, the unit-step mechanical work
$-\frac{1}{2C_0(C_0+1)}Q^2$ matches the doubling value $-\frac{1}{4C_0}Q^2$ if and only if
$C_0 = 1$. -/
theorem integral_twoPortCapForce_unitStep_eq_paradox_iff {Q C₀ T : ℝ}
    (hC₀ : 0 < C₀) (hT : 0 < T) (hQ : Q ≠ 0) :
    (∫ t in (0 : ℝ)..T,
      twoPortCapForce Q (stepRampCap C₀ (C₀ + 1) T t) * stepRampInput C₀ (C₀ + 1) T t) =
      -(1 / (4 * C₀)) * Q ^ 2 ↔ C₀ = 1 := by
  rw [integral_twoPortCapForce_unitStep Q hC₀ hT]
  have hC₁ : C₀ + 1 ≠ 0 := by linarith
  have hQ₂ : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  constructor
  · intro heq
    have hcoeff : -(1 / (2 * C₀ * (C₀ + 1))) = -(1 / (4 * C₀)) := mul_right_cancel₀ hQ₂ heq
    field_simp [hC₀.ne', hC₁] at hcoeff
    linarith
  · rintro rfl
    ring

/-- Distributional Dirac-delta limit of the step-ramp mechanical input (Eq. (32)): for any
continuous test function $\varphi : \mathbb{R} \to \mathbb{R}$,
$\lim_{T \to 0^+} \int_0^T U_T(t)\varphi(t)\,dt = (C_1 - C_0)\varphi(0)$, where
$U_T(t) = \frac{C_1 - C_0}{T}\mathbf{1}_{[0, T)}(t)$. -/
theorem tendsto_integral_stepRampInput_mul (C₀ C₁ : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Filter.Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, stepRampInput C₀ C₁ T t * φ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((C₁ - C₀) * φ 0)) := by
  have havg : Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := (0 : ℝ)))
      (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun {T} hT_pos hT_dist ↦ ?_⟩
    rw [Set.mem_Ioi] at hT_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hT_pos] at hT_dist
    have hconst_int : ∫ _ in (0 : ℝ)..T, φ 0 = T * φ 0 := by
      simp [smul_eq_mul]
    have hsub_eq : T⁻¹ * (∫ t in (0 : ℝ)..T, φ t) - φ 0 =
        T⁻¹ * ∫ t in (0 : ℝ)..T, (φ t - φ 0) := by
      rw [intervalIntegral.integral_sub (hφ.intervalIntegrable 0 T)
        (continuous_const.intervalIntegrable 0 T), hconst_int]
      field_simp [hT_pos.ne']
    rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
    have hbound : |∫ t in (0 : ℝ)..T, (φ t - φ 0)| ≤ (ε / 2) * |T - 0| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t : ℝ ↦ φ t - φ 0) (a := (0 : ℝ)) (b := T) (C := ε / 2)
          fun t ht ↦ by
            rw [Set.uIoc_of_le hT_pos.le, Set.mem_Ioc] at ht
            have ht_dist : dist t 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
              exact ht.2.trans_lt hT_dist
            simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδ ht_dist).le
    rw [sub_zero, abs_of_pos hT_pos] at hbound
    calc
      T⁻¹ * |∫ t in (0 : ℝ)..T, (φ t - φ 0)| ≤ T⁻¹ * ((ε / 2) * T) := by gcongr
      _ = ε / 2 := by field_simp [hT_pos.ne']
      _ < ε := half_lt_self hε
  have hlim : Filter.Tendsto (fun T : ℝ ↦ (C₁ - C₀) * (T⁻¹ * ∫ t in (0 : ℝ)..T, φ t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((C₁ - C₀) * φ 0)) :=
    havg.const_mul (C₁ - C₀)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT_pos : 0 < T := hT
  have hint_eq : ∫ t in (0 : ℝ)..T, stepRampInput C₀ C₁ T t * φ t =
      ∫ t in (0 : ℝ)..T, ((C₁ - C₀) / T) * φ t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      (MeasureTheory.measure_singleton T)] with t ht_ne ht
    rw [Set.uIoc_of_le hT_pos.le] at ht
    have ht_lt : t < T := lt_of_le_of_ne ht.2 ht_ne
    simp [stepRampInput_apply, ht.1.le, ht_lt]
  rw [hint_eq, intervalIntegral.integral_const_mul, div_eq_mul_inv]
  ring

/-- Unit-step Dirac approximate-identity limit $\lim_{T \to 0^+} \int_0^T U_T(t)\varphi(t)\,dt =
\varphi(0)$ for $U_T(t) = \frac{1}{T}\mathbf{1}_{[0, T)}(t)$ (Eq. (32)). -/
theorem tendsto_integral_unitStepInput_mul {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Filter.Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, stepRampInput 0 1 T t * φ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) := by
  simpa using tendsto_integral_stepRampInput_mul 0 1 hφ

/-! ### Section 7: Final Remarks — Inductive Dual Two-Port Model -/

/-- Constitutive magnetic flux-linkage $\Phi(t) = L(t)I(t)$ of a linear time-varying inductor. -/
def inductorFlux (L I : ℝ → ℝ) (t : ℝ) : ℝ :=
  L t * I t

/-- Definitional equality for `inductorFlux`. -/
theorem inductorFlux_def (L I : ℝ → ℝ) :
    inductorFlux L I = fun t ↦ L t * I t :=
  rfl

/-- Evaluation of `inductorFlux` at time `t`. -/
@[simp, grind =]
theorem inductorFlux_apply (L I : ℝ → ℝ) (t : ℝ) :
    inductorFlux L I t = L t * I t :=
  rfl

/-- Induced inductor terminal voltage $V(t) = L(t)\dot{I}(t) + \dot{L}(t)I(t)$ obtained by
differentiating $\Phi(t) = L(t)I(t)$ via Faraday's law. -/
noncomputable def inductorVoltage (L I : ℝ → ℝ) (t : ℝ) : ℝ :=
  L t * deriv I t + deriv L t * I t

/-- Definitional equality for `inductorVoltage`. -/
theorem inductorVoltage_def (L I : ℝ → ℝ) :
    inductorVoltage L I = fun t ↦ L t * deriv I t + deriv L t * I t :=
  rfl

/-- Evaluation of `inductorVoltage` at time `t`. -/
@[simp, grind =]
theorem inductorVoltage_apply (L I : ℝ → ℝ) (t : ℝ) :
    inductorVoltage L I t = L t * deriv I t + deriv L t * I t :=
  rfl

/-- Product-rule derivative of the magnetic flux $\Phi(t) = L(t)I(t)$ when $L$ has derivative $l'$
and $I$ has derivative $i'$ at $t$. -/
theorem hasDerivAt_inductorFlux {L I : ℝ → ℝ} {l' i' t : ℝ}
    (hL : HasDerivAt L l' t) (hI : HasDerivAt I i' t) :
    HasDerivAt (inductorFlux L I) (L t * i' + l' * I t) t := by
  simpa only [inductorFlux_def, add_comm] using hL.fun_mul hI

/-- When $L$ and $I$ are differentiable at $t$, the time derivative of the magnetic flux
$\Phi(t) = L(t)I(t)$ equals $L(t)\dot{I}(t) + \dot{L}(t)I(t)$. -/
theorem deriv_inductorFlux_eq_inductorVoltage {L I : ℝ → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ L t) (hI : DifferentiableAt ℝ I t) :
    deriv (inductorFlux L I) t = inductorVoltage L I t :=
  (hasDerivAt_inductorFlux hL.hasDerivAt hI.hasDerivAt).deriv

/-- Stored magnetic energy $S(\Phi, L) = \frac{1}{2L}\Phi^2$ of a two-port time-varying
inductor as a time-invariant function of flux-linkage $\Phi$ and inductance $L$. -/
noncomputable def twoPortInductorEnergy (Φ L : ℝ) : ℝ :=
  (1 / (2 * L)) * Φ ^ 2

/-- Definitional equality for `twoPortInductorEnergy`. -/
theorem twoPortInductorEnergy_def :
    twoPortInductorEnergy = fun Φ L ↦ (1 / (2 * L)) * Φ ^ 2 :=
  rfl

/-- Evaluation of `twoPortInductorEnergy` at flux `Φ` and inductance `L`. -/
@[simp, grind =]
theorem twoPortInductorEnergy_apply (Φ L : ℝ) :
    twoPortInductorEnergy Φ L = (1 / (2 * L)) * Φ ^ 2 :=
  rfl

/-- Stored magnetic energy is nonnegative whenever inductance `L` is positive. -/
theorem twoPortInductorEnergy_nonneg {Φ L : ℝ} (hL : 0 < L) :
    0 ≤ twoPortInductorEnergy Φ L := by
  rw [twoPortInductorEnergy_apply]
  positivity

/-- Conjugated electrical port current $I(\Phi, L) = \Phi / L = \partial_\Phi S(\Phi, L)$. -/
noncomputable def twoPortInductorCurrent (Φ L : ℝ) : ℝ :=
  Φ / L

/-- Definitional equality for `twoPortInductorCurrent`. -/
theorem twoPortInductorCurrent_def :
    twoPortInductorCurrent = fun Φ L ↦ Φ / L :=
  rfl

/-- Evaluation of `twoPortInductorCurrent` at flux `Φ` and inductance `L`. -/
@[simp, grind =]
theorem twoPortInductorCurrent_apply (Φ L : ℝ) :
    twoPortInductorCurrent Φ L = Φ / L :=
  rfl

/-- Conjugated mechanical port output
$F(\Phi, L) = -\frac{1}{2L^2}\Phi^2 = \partial_L S(\Phi, L)$. -/
noncomputable def twoPortInductorForce (Φ L : ℝ) : ℝ :=
  -(1 / (2 * L ^ 2)) * Φ ^ 2

/-- Definitional equality for `twoPortInductorForce`. -/
theorem twoPortInductorForce_def :
    twoPortInductorForce = fun Φ L ↦ -(1 / (2 * L ^ 2)) * Φ ^ 2 :=
  rfl

/-- Evaluation of `twoPortInductorForce` at flux `Φ` and inductance `L`. -/
@[simp, grind =]
theorem twoPortInductorForce_apply (Φ L : ℝ) :
    twoPortInductorForce Φ L = -(1 / (2 * L ^ 2)) * Φ ^ 2 :=
  rfl

/-- Dual two-port differential power-balance identity for a time-varying inductor: along
trajectories with $L(t) \neq 0$, $\dot{\Phi}(t) = V(t) = v'$, and $\dot{L}(t) = U(t) = u'$,
$\frac{d}{dt}S(\Phi(t), L(t)) = I(t)V(t) + F(t)U(t)$. -/
theorem hasDerivAt_twoPortInductorEnergy {Φ L : ℝ → ℝ} {v' u' t : ℝ} (hL : L t ≠ 0)
    (hΦ : HasDerivAt Φ v' t) (hL' : HasDerivAt L u' t) :
    HasDerivAt (fun τ ↦ twoPortInductorEnergy (Φ τ) (L τ))
      (twoPortInductorCurrent (Φ t) (L t) * v' + twoPortInductorForce (Φ t) (L t) * u') t :=
  hasDerivAt_twoPortCapEnergy hL hΦ hL'

/-- Behavioral two-port port-Hamiltonian model of a lossless time-varying inductor with state
`(Φ, L) : {x : ℝ × ℝ // 0 < x.2}`, input `u(t) = (V(t), U(t)) ∈ EuclideanSpace ℝ (Fin 2)`, and
conjugated output `y(t) = (I(t), F(t)) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def twoPortInductorBehavior :
    Set ((ℝ → {x : ℝ × ℝ // 0 < x.2}) ×
      (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
  twoPortCapBehavior

/-- The two-port time-varying inductor behavior is lossless passive with stored magnetic energy
$S(\Phi, L) = \frac{1}{2L}\Phi^2$. -/
theorem isLosslessPassiveBehavior_twoPortInductorBehavior :
    IsLosslessPassiveBehavior twoPortInductorBehavior :=
  isLosslessPassiveBehavior_twoPortCapBehavior

end Papers.arxiv_2210_14057
