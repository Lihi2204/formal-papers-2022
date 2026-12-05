module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Petrella, Remi Abgrall, Siddhartha
   Mishra, "On the discrete equation model for compressible multiphase fluid flows",
   arXiv:2204.01083, https://arxiv.org/abs/2204.01083, DOI:
   https://doi.org/10.1016/j.jcp.2023.111974. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Compressible Euler Equations, Stiffened-Gas Thermodynamics, and Control-Volume Balance

One-dimensional compressible Euler system, moving-interval Reynolds transport, multi-subcell
control-volume conservation balance, stiffened-gas thermodynamics, two-phase mixture relations,
and Section 5 benchmark parameters for biphasic compressible fluid flows, following Section 2
and Section 5 of Marco Petrella, Rémi Abgrall, and Siddhartha Mishra, *On the discrete equation
model for compressible multiphase fluid flows* (`arXiv:2204.01083v1`).

## Main declarations

- **Two-phase index (`Fin 2`)**: `Papers.«arxiv-2204.01083».otherPhase`,
  `Papers.«arxiv-2204.01083».eq_otherPhase_of_ne`,
  `Papers.«arxiv-2204.01083».sum_fin_two_otherPhase`.
- **1D Euler, moving-interval transport, and control-volume balance**:
  `Papers.«arxiv-2204.01083».eulerConsState`, `Papers.«arxiv-2204.01083».eulerFlux1D`,
  `Papers.«arxiv-2204.01083».IsClassicalEuler1DSolution`,
  `Papers.«arxiv-2204.01083».isClassicalEuler1DSolution_advectedEntropyWave`,
  `Papers.«arxiv-2204.01083».hasDerivAt_movingIntervalIntegral`,
  `Papers.«arxiv-2204.01083».integral_interval_deriv_t_add_eq`,
  `Papers.«arxiv-2204.01083».weakCharacteristicTransport_eq_sub`,
  `Papers.«arxiv-2204.01083».weakCharacteristicTransport_eq_zero`,
  `Papers.«arxiv-2204.01083».weakCharacteristicTransport_field_eq_zero`,
  `Papers.«arxiv-2204.01083».movingSubcell_euler_balance`,
  `Papers.«arxiv-2204.01083».controlVolume_subcell_euler_balance`,
  `Papers.«arxiv-2204.01083».controlVolume_euler_balance`.
- **Stiffened-gas thermodynamics and two-phase mixtures**:
  `Papers.«arxiv-2204.01083».thermoSoundSpeedSq`,
  `Papers.«arxiv-2204.01083».thermoSoundSpeed`,
  `Papers.«arxiv-2204.01083».thermoSoundSpeed_sq_mul_deriv_p`,
  `Papers.«arxiv-2204.01083».stiffenedGasPressure`,
  `Papers.«arxiv-2204.01083».stiffenedGasInternalEnergy`,
  `Papers.«arxiv-2204.01083».stiffenedGasSoundSpeedSq`,
  `Papers.«arxiv-2204.01083».stiffenedGasSoundSpeed`,
  `Papers.«arxiv-2204.01083».thermoSoundSpeed_stiffenedGasInternalEnergy`,
  `Papers.«arxiv-2204.01083».mixtureDensity`, `Papers.«arxiv-2204.01083».mixtureVelocity`,
  `Papers.«arxiv-2204.01083».mixturePressure`,
  `Papers.«arxiv-2204.01083».sec5Test1Alpha`, `Papers.«arxiv-2204.01083».sec5Test1Rho`,
  `Papers.«arxiv-2204.01083».sec5Test1Vel`, `Papers.«arxiv-2204.01083».sec5Test1PressL`,
  `Papers.«arxiv-2204.01083».sec5Test1PressR`, `Papers.«arxiv-2204.01083».sec5Test3AlphaL`,
  `Papers.«arxiv-2204.01083».sec5Test3AlphaR`, `Papers.«arxiv-2204.01083».sec5Test3PressL`,
  `Papers.«arxiv-2204.01083».sec5Test3PressR`, `Papers.«arxiv-2204.01083».sec5Test4Alpha`,
  `Papers.«arxiv-2204.01083».sec5Test4VelL`, `Papers.«arxiv-2204.01083».sec5Test4VelR`,
  `Papers.«arxiv-2204.01083».sec5Test4Press`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.01083v1`):
- `\label{Euler}`, `\label{eq:characteristi}`, `\label{CharEq}`, `\label{scheme_exact}`
  (Section 2, lines 78–291).
- `\label{sec:numex}` (Section 5, lines 1091–1124, 1194–1247, 1302–1338).

## Formalization notes

None.
-/

namespace Papers.arxiv_2204_01083

open CompressibleEuler

@[expose] public section

noncomputable section

/-! ### Two-Phase Index Involution on `Fin 2` -/

/-- Complementary phase index $1 - p$ on `Fin 2` (`0` for $\Sigma_1$, `1` for $\Sigma_2$). -/
def otherPhase (p : Fin 2) : Fin 2 := 1 - p
theorem otherPhase_def (p : Fin 2) : otherPhase p = 1 - p := rfl
@[simp, grind =] theorem otherPhase_zero : otherPhase 0 = 1 := rfl
@[simp, grind =] theorem otherPhase_one : otherPhase 1 = 0 := rfl
@[simp, grind =] theorem otherPhase_otherPhase (p : Fin 2) : otherPhase (otherPhase p) = p := by
  fin_cases p <;> rfl

/-- The complementary phase `otherPhase p` is distinct from `p`. -/
theorem otherPhase_ne (p : Fin 2) : otherPhase p ≠ p := by fin_cases p <;> decide

/-- Any phase index `q : Fin 2` distinct from `p` equals `otherPhase p`. -/
theorem eq_otherPhase_of_ne {p q : Fin 2} (h : p ≠ q) : q = otherPhase p := by
  fin_cases p <;> fin_cases q <;> simp_all

/-- Summing `f k (otherPhase k)` over `Fin 2` pairs `(p, otherPhase p)` with `(otherPhase p, p)`. -/
theorem sum_fin_two_otherPhase {M : Type*} [AddCommMonoid M]
    (f : Fin 2 → Fin 2 → M) (p : Fin 2) :
    ∑ k : Fin 2, f k (otherPhase k) = f p (otherPhase p) + f (otherPhase p) p := by
  fin_cases p <;> simp [Fin.sum_univ_two, add_comm]

/-! ### One-Dimensional Compressible Euler System and Thermodynamics -/

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (m : Fin 3) :
    P m := by fin_cases m; exacts [h0, h1, h2]

/-- Conservative 1D Euler state vector $\mathbf{U} = [\rho, \rho u, \rho E]^T \in \mathbb{R}^3$. -/
def eulerConsState (ρ u E : ℝ) : Fin 3 → ℝ := ![ρ, ρ * u, ρ * E]
theorem eulerConsState_def (ρ u E : ℝ) : eulerConsState ρ u E = ![ρ, ρ * u, ρ * E] := rfl
@[simp, grind =] theorem eulerConsState_zero (ρ u E : ℝ) : eulerConsState ρ u E 0 = ρ := rfl
@[simp, grind =] theorem eulerConsState_one (ρ u E : ℝ) : eulerConsState ρ u E 1 = ρ * u := rfl
@[simp, grind =] theorem eulerConsState_two (ρ u E : ℝ) : eulerConsState ρ u E 2 = ρ * E := rfl

/-- Physical 1D Euler flux $\mathbf{F} = [\rho u, \rho u^2 + p, (\rho E + p) u]^T$. -/
def eulerFlux1D (ρ u p E : ℝ) : Fin 3 → ℝ := ![ρ * u, ρ * u ^ 2 + p, (ρ * E + p) * u]
theorem eulerFlux1D_def (ρ u p E : ℝ) :
    eulerFlux1D ρ u p E = ![ρ * u, ρ * u ^ 2 + p, (ρ * E + p) * u] := rfl
@[simp, grind =] theorem eulerFlux1D_zero (ρ u p E : ℝ) : eulerFlux1D ρ u p E 0 = ρ * u := rfl
@[simp, grind =] theorem eulerFlux1D_one (ρ u p E : ℝ) :
    eulerFlux1D ρ u p E 1 = ρ * u ^ 2 + p := rfl
@[simp, grind =] theorem eulerFlux1D_two (ρ u p E : ℝ) :
    eulerFlux1D ρ u p E 2 = (ρ * E + p) * u := rfl

/-- Specific total energy $E = e + u^2 / 2$ written as $\frac{1}{2} u^2 + e$. -/
private lemma specificTotalEnergy_eq_kinetic_add_internal (e u : ℝ) :
    specificTotalEnergy e u = u ^ 2 / 2 + e := by rw [specificTotalEnergy_def]; ring

/-- Classical pointwise solution of $\partial_t \mathbf{U} + \partial_x \mathbf{F} = \mathbf{0}$
on $I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
def IsClassicalEuler1DSolution (I Ω : Set ℝ) (U F : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, ∀ m : Fin 3,
    DifferentiableAt ℝ (fun s ↦ U (s, x) m) t ∧ DifferentiableAt ℝ (fun y ↦ F (t, y) m) x ∧
    deriv (fun s ↦ U (s, x) m) t + deriv (fun y ↦ F (t, y) m) x = 0
@[simp, grind =] theorem isClassicalEuler1DSolution_iff
    {I Ω : Set ℝ} {U F : ℝ × ℝ → Fin 3 → ℝ} :
    IsClassicalEuler1DSolution I Ω U F ↔ ∀ t ∈ I, ∀ x ∈ Ω, ∀ m : Fin 3,
      DifferentiableAt ℝ (fun s ↦ U (s, x) m) t ∧ DifferentiableAt ℝ (fun y ↦ F (t, y) m) x ∧
      deriv (fun s ↦ U (s, x) m) t + deriv (fun y ↦ F (t, y) m) x = 0 := Iff.rfl

private lemma isClassicalEuler1DSolution_of_hasDerivAt {I Ω : Set ℝ} {U F : ℝ × ℝ → Fin 3 → ℝ}
    {dF : ℝ → ℝ → Fin 3 → ℝ}
    (hU : ∀ t ∈ I, ∀ x ∈ Ω, ∀ m : Fin 3, HasDerivAt (fun s ↦ U (s, x) m) (-dF t x m) t)
    (hF : ∀ t ∈ I, ∀ x ∈ Ω, ∀ m : Fin 3, HasDerivAt (fun y ↦ F (t, y) m) (dF t x m) x) :
    IsClassicalEuler1DSolution I Ω U F := fun t ht x hx m ↦
  ⟨(hU t ht x hx m).differentiableAt, (hF t ht x hx m).differentiableAt,
    by rw [(hU t ht x hx m).deriv, (hF t ht x hx m).deriv, neg_add_cancel]⟩

/-- Squared thermodynamic sound speed $a^2(\rho, p) = p / (\rho^2 \partial_p e) -
\partial_\rho e / \partial_p e$ for a general EOS $e = e(\rho, p)$. -/
def thermoSoundSpeedSq (e : ℝ → ℝ → ℝ) (ρ p : ℝ) : ℝ :=
  p / (ρ ^ 2 * deriv (e ρ) p) - deriv (fun r ↦ e r p) ρ / deriv (e ρ) p
theorem thermoSoundSpeedSq_def (e : ℝ → ℝ → ℝ) (ρ p : ℝ) :
    thermoSoundSpeedSq e ρ p =
      p / (ρ ^ 2 * deriv (e ρ) p) - deriv (fun r ↦ e r p) ρ / deriv (e ρ) p := rfl

/-- Thermodynamic sound speed $a(\rho, p) = \sqrt{a^2(\rho, p)}$ for a general EOS $e(\rho, p)$. -/
def thermoSoundSpeed (e : ℝ → ℝ → ℝ) (ρ p : ℝ) : ℝ := Real.sqrt (thermoSoundSpeedSq e ρ p)
theorem thermoSoundSpeed_def (e : ℝ → ℝ → ℝ) (ρ p : ℝ) :
    thermoSoundSpeed e ρ p = Real.sqrt (thermoSoundSpeedSq e ρ p) := rfl

/-- Fundamental thermodynamic identity $\rho^2 a(\rho, p)^2 \partial_p e(\rho, p) =
p - \rho^2 \partial_\rho e(\rho, p)$ for $\rho \ne 0$, $\partial_p e > 0$, and $a^2 \ge 0$. -/
theorem thermoSoundSpeed_sq_mul_deriv_p {e : ℝ → ℝ → ℝ} {ρ p : ℝ}
    (hρ : ρ ≠ 0) (hep : 0 < deriv (e ρ) p) (ha : 0 ≤ thermoSoundSpeedSq e ρ p) :
    ρ ^ 2 * (thermoSoundSpeed e ρ p) ^ 2 * deriv (e ρ) p =
      p - ρ ^ 2 * deriv (fun r ↦ e r p) ρ := by
  rw [thermoSoundSpeed_def, Real.sq_sqrt ha, thermoSoundSpeedSq_def]; field_simp [hρ, hep.ne']

/-- Stiffened-gas pressure $p(\rho, e) = (\gamma - 1) \rho e - \gamma \pi_0$. -/
def stiffenedGasPressure (γ π₀ ρ e : ℝ) : ℝ := (γ - 1) * ρ * e - γ * π₀
theorem stiffenedGasPressure_def (γ π₀ ρ e : ℝ) :
    stiffenedGasPressure γ π₀ ρ e = (γ - 1) * ρ * e - γ * π₀ := rfl

/-- Stiffened-gas internal energy $e(\rho, p) = (p + \gamma \pi_0) / ((\gamma - 1)\rho)$. -/
def stiffenedGasInternalEnergy (γ π₀ ρ p : ℝ) : ℝ := (p + γ * π₀) / ((γ - 1) * ρ)
theorem stiffenedGasInternalEnergy_def (γ π₀ ρ p : ℝ) :
    stiffenedGasInternalEnergy γ π₀ ρ p = (p + γ * π₀) / ((γ - 1) * ρ) := rfl

/-- Squared local sound speed $a^2(\rho, p) = \gamma (p + \pi_0) / \rho$ for a stiffened gas. -/
def stiffenedGasSoundSpeedSq (γ π₀ ρ p : ℝ) : ℝ := γ * (p + π₀) / ρ
theorem stiffenedGasSoundSpeedSq_def (γ π₀ ρ p : ℝ) :
    stiffenedGasSoundSpeedSq γ π₀ ρ p = γ * (p + π₀) / ρ := rfl

/-- Local sound speed $a(\rho, p) = \sqrt{\gamma (p + \pi_0) / \rho}$ for a stiffened gas. -/
def stiffenedGasSoundSpeed (γ π₀ ρ p : ℝ) : ℝ := Real.sqrt (stiffenedGasSoundSpeedSq γ π₀ ρ p)
theorem stiffenedGasSoundSpeed_def (γ π₀ ρ p : ℝ) :
    stiffenedGasSoundSpeed γ π₀ ρ p = Real.sqrt (stiffenedGasSoundSpeedSq γ π₀ ρ p) := rfl

/-- Evaluating `stiffenedGasPressure` on `stiffenedGasInternalEnergy` recovers $p$ ($\gamma > 1$,
$\rho > 0$). -/
theorem stiffenedGasPressure_stiffenedGasInternalEnergy {γ π₀ ρ p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) :
    stiffenedGasPressure γ π₀ ρ (stiffenedGasInternalEnergy γ π₀ ρ p) = p := by
  rw [stiffenedGasPressure_def, stiffenedGasInternalEnergy_def]
  field_simp [sub_ne_zero.mpr hγ.ne', hρ.ne']; ring

/-- Evaluating `stiffenedGasInternalEnergy` on `stiffenedGasPressure` recovers $e$ ($\gamma > 1$,
$\rho > 0$). -/
theorem stiffenedGasInternalEnergy_stiffenedGasPressure {γ π₀ ρ e : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) :
    stiffenedGasInternalEnergy γ π₀ ρ (stiffenedGasPressure γ π₀ ρ e) = e := by
  rw [stiffenedGasInternalEnergy_def, stiffenedGasPressure_def]
  field_simp [sub_ne_zero.mpr hγ.ne', hρ.ne']; ring

/-- Exact pressure derivative $\partial_p e(\rho, p) = 1 / ((\gamma - 1)\rho)$ of
`stiffenedGasInternalEnergy`. -/
theorem hasDerivAt_stiffenedGasInternalEnergy_p (γ π₀ ρ p : ℝ) :
    HasDerivAt (stiffenedGasInternalEnergy γ π₀ ρ) (1 / ((γ - 1) * ρ)) p :=
  ((hasDerivAt_id p).add_const (γ * π₀)).div_const ((γ - 1) * ρ)
@[simp, grind =] theorem deriv_stiffenedGasInternalEnergy_p (γ π₀ ρ p : ℝ) :
    deriv (stiffenedGasInternalEnergy γ π₀ ρ) p = 1 / ((γ - 1) * ρ) :=
  (hasDerivAt_stiffenedGasInternalEnergy_p γ π₀ ρ p).deriv

/-- Exact density derivative $\partial_\rho e(\rho, p) = -(p + \gamma \pi_0) / ((\gamma - 1)\rho^2)$
of `stiffenedGasInternalEnergy` when $\gamma > 1$ and $\rho > 0$. -/
theorem hasDerivAt_stiffenedGasInternalEnergy_rho {γ π₀ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (p : ℝ) :
    HasDerivAt (fun r ↦ stiffenedGasInternalEnergy γ π₀ r p)
      (-(p + γ * π₀) / ((γ - 1) * ρ ^ 2)) ρ := by
  have hfun : (fun r ↦ stiffenedGasInternalEnergy γ π₀ r p) =
      fun r ↦ ((p + γ * π₀) / (γ - 1)) * r⁻¹ := by
    ext r; rw [stiffenedGasInternalEnergy_def, div_mul_eq_div_div, div_eq_mul_inv]
  rw [hfun]; convert (hasDerivAt_inv hρ.ne').const_mul ((p + γ * π₀) / (γ - 1)) using 1
  field_simp [sub_ne_zero.mpr hγ.ne', hρ.ne']
@[simp] theorem deriv_stiffenedGasInternalEnergy_rho {γ π₀ ρ : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (p : ℝ) :
    deriv (fun r ↦ stiffenedGasInternalEnergy γ π₀ r p) ρ = -(p + γ * π₀) / ((γ - 1) * ρ ^ 2) :=
  (hasDerivAt_stiffenedGasInternalEnergy_rho hγ hρ p).deriv

/-- Nonnegativity of `stiffenedGasSoundSpeedSq` when $\gamma > 1$, $\rho > 0$, $p + \pi_0 \ge 0$. -/
theorem stiffenedGasSoundSpeedSq_nonneg {γ π₀ ρ p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 ≤ p + π₀) : 0 ≤ stiffenedGasSoundSpeedSq γ π₀ ρ p := by
  rw [stiffenedGasSoundSpeedSq_def]; have hγ0 : 0 < γ := zero_lt_one.trans hγ; positivity

/-- Strict positivity of `stiffenedGasSoundSpeed` when $\gamma > 1$, $\rho > 0$, $p + \pi_0 > 0$. -/
theorem stiffenedGasSoundSpeed_pos {γ π₀ ρ p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p + π₀) : 0 < stiffenedGasSoundSpeed γ π₀ ρ p := by
  rw [stiffenedGasSoundSpeed_def, stiffenedGasSoundSpeedSq_def]
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; exact Real.sqrt_pos.mpr (by positivity)

/-- For $\gamma > 1$ and $\rho > 0$, `thermoSoundSpeedSq` on `stiffenedGasInternalEnergy` equals
`stiffenedGasSoundSpeedSq`. -/
theorem thermoSoundSpeedSq_stiffenedGasInternalEnergy {γ π₀ ρ : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (p : ℝ) :
    thermoSoundSpeedSq (stiffenedGasInternalEnergy γ π₀) ρ p =
      stiffenedGasSoundSpeedSq γ π₀ ρ p := by
  rw [thermoSoundSpeedSq_def, deriv_stiffenedGasInternalEnergy_p,
    deriv_stiffenedGasInternalEnergy_rho hγ hρ p, stiffenedGasSoundSpeedSq_def]
  field_simp [sub_ne_zero.mpr hγ.ne', hρ.ne']; ring

/-- For $\gamma > 1$ and $\rho > 0$, `thermoSoundSpeed` on `stiffenedGasInternalEnergy` equals
`stiffenedGasSoundSpeed`. -/
theorem thermoSoundSpeed_stiffenedGasInternalEnergy {γ π₀ ρ : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (p : ℝ) :
    thermoSoundSpeed (stiffenedGasInternalEnergy γ π₀) ρ p = stiffenedGasSoundSpeed γ π₀ ρ p := by
  rw [thermoSoundSpeed_def, stiffenedGasSoundSpeed_def,
    thermoSoundSpeedSq_stiffenedGasInternalEnergy hγ hρ p]

/-- At $\pi_0 = 0$, `stiffenedGasPressure` reduces to `polytropicPressure`. -/
@[simp, grind =] theorem stiffenedGasPressure_zero_pi (γ ρ e : ℝ) :
    stiffenedGasPressure γ 0 ρ e = polytropicPressure γ ρ e := by
  rw [stiffenedGasPressure_def, polytropicPressure_def]; ring

/-- At $\pi_0 = 0$, `stiffenedGasSoundSpeedSq` reduces to `polytropicSoundSpeedSq`. -/
@[simp, grind =] theorem stiffenedGasSoundSpeedSq_zero_pi (γ ρ p : ℝ) :
    stiffenedGasSoundSpeedSq γ 0 ρ p = polytropicSoundSpeedSq γ ρ p := by
  rw [stiffenedGasSoundSpeedSq_def, polytropicSoundSpeedSq_def]; ring

/-- Smooth traveling density wave $\rho(t, x) = \rho_0 + A \sin(x - u_0 t)$. -/
def advectedEntropyDensity (ρ₀ A u₀ : ℝ) (tx : ℝ × ℝ) : ℝ := ρ₀ + A * Real.sin (tx.2 - u₀ * tx.1)
theorem advectedEntropyDensity_def (ρ₀ A u₀ : ℝ) (tx : ℝ × ℝ) :
    advectedEntropyDensity ρ₀ A u₀ tx = ρ₀ + A * Real.sin (tx.2 - u₀ * tx.1) := rfl

/-- When $|A| < \rho_0$, the traveling density wave is strictly positive everywhere. -/
theorem advectedEntropyDensity_pos {ρ₀ A : ℝ} (hA : |A| < ρ₀) (u₀ : ℝ) (tx : ℝ × ℝ) :
    0 < advectedEntropyDensity ρ₀ A u₀ tx := by
  rw [advectedEntropyDensity_def]
  have hmul : |A * Real.sin (tx.2 - u₀ * tx.1)| ≤ |A| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_sin_le_one _)
  linarith [neg_abs_le (A * Real.sin (tx.2 - u₀ * tx.1))]

/-- Conservative state of the pressure-balanced advected entropy wave under a stiffened-gas EOS. -/
def advectedEntropyConsState (γ π₀ ρ₀ A u₀ p₀ : ℝ) (tx : ℝ × ℝ) : Fin 3 → ℝ :=
  let ρ := advectedEntropyDensity ρ₀ A u₀ tx
  eulerConsState ρ u₀ (specificTotalEnergy (stiffenedGasInternalEnergy γ π₀ ρ p₀) u₀)
theorem advectedEntropyConsState_def (γ π₀ ρ₀ A u₀ p₀ : ℝ) (tx : ℝ × ℝ) :
    advectedEntropyConsState γ π₀ ρ₀ A u₀ p₀ tx =
      let ρ := advectedEntropyDensity ρ₀ A u₀ tx
      eulerConsState ρ u₀ (specificTotalEnergy (stiffenedGasInternalEnergy γ π₀ ρ p₀) u₀) := rfl

/-- Physical 1D Euler flux of the pressure-balanced advected entropy wave. -/
def advectedEntropyFlux (γ π₀ ρ₀ A u₀ p₀ : ℝ) (tx : ℝ × ℝ) : Fin 3 → ℝ :=
  let ρ := advectedEntropyDensity ρ₀ A u₀ tx
  eulerFlux1D ρ u₀ p₀ (specificTotalEnergy (stiffenedGasInternalEnergy γ π₀ ρ p₀) u₀)
theorem advectedEntropyFlux_def (γ π₀ ρ₀ A u₀ p₀ : ℝ) (tx : ℝ × ℝ) :
    advectedEntropyFlux γ π₀ ρ₀ A u₀ p₀ tx =
      let ρ := advectedEntropyDensity ρ₀ A u₀ tx
      eulerFlux1D ρ u₀ p₀ (specificTotalEnergy (stiffenedGasInternalEnergy γ π₀ ρ p₀) u₀) := rfl

private lemma hasDerivAt_advectedEntropyDensity_t (ρ₀ A u₀ t x : ℝ) :
    HasDerivAt (fun s ↦ advectedEntropyDensity ρ₀ A u₀ (s, x))
      (-A * u₀ * Real.cos (x - u₀ * t)) t := by
  have hlin : HasDerivAt (fun s ↦ x - u₀ * s) (-u₀) t := by
    simpa using ((hasDerivAt_id t).const_mul u₀).const_sub x
  simpa only [advectedEntropyDensity_def] using
    ((hlin.sin.const_mul A).const_add ρ₀).congr_deriv (by ring)

private lemma hasDerivAt_advectedEntropyDensity_x (ρ₀ A u₀ t x : ℝ) :
    HasDerivAt (fun y ↦ advectedEntropyDensity ρ₀ A u₀ (t, y)) (A * Real.cos (x - u₀ * t)) x := by
  have hlin : HasDerivAt (fun y ↦ y - u₀ * t) 1 x := (hasDerivAt_id x).sub_const (u₀ * t)
  simpa only [advectedEntropyDensity_def] using
    ((hlin.sin.const_mul A).const_add ρ₀).congr_deriv (by ring)

private lemma mul_specificTotalEnergy_stiffenedGas {γ π₀ ρ u₀ p₀ : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) :
    ρ * specificTotalEnergy (stiffenedGasInternalEnergy γ π₀ ρ p₀) u₀ =
      (p₀ + γ * π₀) / (γ - 1) + ρ * (u₀ ^ 2 / 2) := by
  rw [specificTotalEnergy_def, stiffenedGasInternalEnergy_def]
  field_simp [sub_ne_zero.mpr hγ.ne', hρ.ne']

/-- For $\gamma > 1$ and $|A| < \rho_0$, the smooth traveling density wave
$\rho(t, x) = \rho_0 + A \sin(x - u_0 t)$ at constant velocity $u_0$ and constant pressure $p_0$
is an exact classical solution of the 1D compressible Euler equations on $I \times \Omega$. -/
theorem isClassicalEuler1DSolution_advectedEntropyWave {γ π₀ ρ₀ A : ℝ}
    (hγ : 1 < γ) (hA : |A| < ρ₀) (u₀ p₀ : ℝ) (I Ω : Set ℝ) :
    IsClassicalEuler1DSolution I Ω
      (advectedEntropyConsState γ π₀ ρ₀ A u₀ p₀) (advectedEntropyFlux γ π₀ ρ₀ A u₀ p₀) := by
  let dF : ℝ → ℝ → Fin 3 → ℝ := fun t x ↦
    ![A * u₀ * Real.cos (x - u₀ * t), A * u₀ ^ 2 * Real.cos (x - u₀ * t),
      A * u₀ * (u₀ ^ 2 / 2) * Real.cos (x - u₀ * t)]
  apply isClassicalEuler1DSolution_of_hasDerivAt (dF := dF)
  · intro t _ x _; refine forall_fin_three ?_ ?_ ?_
    · simpa only [advectedEntropyConsState_def, eulerConsState_zero, dF, Matrix.cons_val_zero]
        using (hasDerivAt_advectedEntropyDensity_t ρ₀ A u₀ t x).congr_deriv (by ring)
    · simpa only [advectedEntropyConsState_def, eulerConsState_one, dF, Matrix.cons_val_one,
        Matrix.cons_val_zero] using
        ((hasDerivAt_advectedEntropyDensity_t ρ₀ A u₀ t x).mul_const u₀).congr_deriv (by ring)
    · have hfun : (fun s ↦ advectedEntropyConsState γ π₀ ρ₀ A u₀ p₀ (s, x) 2) =
          fun s ↦ (p₀ + γ * π₀) / (γ - 1) + advectedEntropyDensity ρ₀ A u₀ (s, x) * (u₀ ^ 2 / 2) :=
        funext fun s ↦ mul_specificTotalEnergy_stiffenedGas hγ
          (advectedEntropyDensity_pos hA u₀ (s, x))
      rw [hfun]; change HasDerivAt _ (-(A * u₀ * (u₀ ^ 2 / 2) * Real.cos (x - u₀ * t))) t
      exact (((hasDerivAt_advectedEntropyDensity_t ρ₀ A u₀ t x).mul_const
        (u₀ ^ 2 / 2)).const_add ((p₀ + γ * π₀) / (γ - 1))).congr_deriv (by ring)
  · intro t _ x _; refine forall_fin_three ?_ ?_ ?_
    · simpa only [advectedEntropyFlux_def, eulerFlux1D_zero, dF, Matrix.cons_val_zero] using
        ((hasDerivAt_advectedEntropyDensity_x ρ₀ A u₀ t x).mul_const u₀).congr_deriv (by ring)
    · simpa only [advectedEntropyFlux_def, eulerFlux1D_one, dF, Matrix.cons_val_one,
        Matrix.cons_val_zero] using
        (((hasDerivAt_advectedEntropyDensity_x ρ₀ A u₀ t x).mul_const
          (u₀ ^ 2)).add_const p₀).congr_deriv (by ring)
    · have hfun : (fun y ↦ advectedEntropyFlux γ π₀ ρ₀ A u₀ p₀ (t, y) 2) =
          fun y ↦ (((p₀ + γ * π₀) / (γ - 1) + p₀) * u₀) +
            advectedEntropyDensity ρ₀ A u₀ (t, y) * ((u₀ ^ 2 / 2) * u₀) := by
        ext y; simp only [advectedEntropyFlux_def, eulerFlux1D_two]
        rw [mul_specificTotalEnergy_stiffenedGas hγ (advectedEntropyDensity_pos hA u₀ (t, y))]; ring
      rw [hfun]; change HasDerivAt _ (A * u₀ * (u₀ ^ 2 / 2) * Real.cos (x - u₀ * t)) x
      exact (((hasDerivAt_advectedEntropyDensity_x ρ₀ A u₀ t x).mul_const
        ((u₀ ^ 2 / 2) * u₀)).const_add (((p₀ + γ * π₀) / (γ - 1) + p₀) * u₀)).congr_deriv (by ring)

/-! ### Moving-Interval Leibniz Rule, Weak Characteristic Transport, and Subcell Balance -/

private lemma intervalIntegrable_prod_right {E : Type*} [NormedAddCommGroup E]
    {W : Set (ℝ × ℝ)} {h : ℝ × ℝ → E} (hh : ContinuousOn h W) {r a b : ℝ}
    (hsub : ∀ x ∈ Set.uIcc a b, (r, x) ∈ W) :
    IntervalIntegrable (fun x ↦ h (r, x)) MeasureTheory.volume a b :=
  (hh.comp (continuous_const.prodMk continuous_id).continuousOn
    fun x hx ↦ hsub x hx).intervalIntegrable

private lemma abs_sub_le_of_mem_uIcc {a b x : ℝ} (hx : x ∈ Set.uIcc a b) : |x - a| ≤ |b - a| := by
  rcases le_total a b with h | h <;> simp [Set.uIcc_of_le, Set.uIcc_of_ge, h] at hx
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

private lemma hasDerivAt_zero_of_eventually_norm_le {f : ℝ → ℝ} {r₀ : ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in nhds r₀, |f r| ≤ ε * |r - r₀|) : HasDerivAt f 0 r₀ := by
  have hf0 : f r₀ = 0 := abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    have h := (hf ε hε).self_of_nhds; simp only [sub_self, abs_zero, mul_zero] at h; linarith)
    (abs_nonneg _))
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have ht : Filter.Tendsto (fun h : ℝ ↦ r₀ + h) (nhds 0) (nhds r₀) := by
    simpa using (tendsto_const_nhds (x := r₀)).add (Filter.tendsto_id (x := nhds (0 : ℝ)))
  filter_upwards [ht.eventually (hf c hc)] with h hh
  simpa [hf0, Real.norm_eq_abs] using hh

private lemma hasDerivAt_movingEndpoint_integral {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g W) {ξ : ℝ → ℝ} {σ₀ r₀ : ℝ}
    (hξ : HasDerivAt ξ σ₀ r₀) (hmem : (r₀, ξ r₀) ∈ W) :
    HasDerivAt (fun r ↦ ∫ x in ξ r₀..ξ r, g (r, x)) (σ₀ * g (r₀, ξ r₀)) r₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW (r₀, ξ r₀) hmem
  have hcont0 : ContinuousOn (fun x ↦ g (r₀, x)) (Metric.ball (ξ r₀) δ) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      hball (by simpa [Prod.dist_eq, hδ] using hx)
  have hf₁ : HasDerivAt (fun r ↦ ∫ x in ξ r₀..ξ r, g (r₀, x)) (g (r₀, ξ r₀) * σ₀) r₀ :=
    (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hcont0.stronglyMeasurableAtFilter Metric.isOpen_ball (ξ r₀) (Metric.mem_ball_self hδ))
      (hcont0.continuousAt (Metric.ball_mem_nhds (ξ r₀) hδ))).comp r₀ hξ
  have hf₂ : HasDerivAt (fun r ↦ ∫ x in ξ r₀..ξ r, (g (r, x) - g (r₀, x))) 0 r₀ := by
    refine hasDerivAt_zero_of_eventually_norm_le fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hξ.differentiableAt.isBigO_sub
    have hC : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    obtain ⟨η, hη, hgη⟩ := Metric.continuousAt_iff.mp
      (hg.continuousAt (hW.mem_nhds hmem)) (ε / (2 * max M 1)) (by positivity)
    filter_upwards [Metric.ball_mem_nhds r₀ (lt_min hδ hη),
      Metric.tendsto_nhds.mp hξ.continuousAt (min δ η) (lt_min hδ hη), hM] with r hr hξr hMr
    rw [Metric.mem_ball, Real.dist_eq] at hr; rw [Real.dist_eq] at hξr
    have hbound : ∀ x ∈ Set.uIoc (ξ r₀) (ξ r), ‖g (r, x) - g (r₀, x)‖ ≤ ε / max M 1 :=
      fun x hx ↦ by
        have hx' := (abs_sub_le_of_mem_uIcc (Set.uIoc_subset_uIcc hx)).trans_lt
          (hξr.trans_le (min_le_right _ _))
        have hpt : ∀ s, |s - r₀| < η → |g (s, x) - g (r₀, ξ r₀)| < ε / (2 * max M 1) :=
          fun s hs ↦ by
            simpa [Real.dist_eq] using hgη (show dist (s, x) (r₀, ξ r₀) < η by
              simp only [Prod.dist_eq, Real.dist_eq]; exact max_lt hs hx')
        rw [Real.norm_eq_abs, show g (r, x) - g (r₀, x) =
          (g (r, x) - g (r₀, ξ r₀)) - (g (r₀, x) - g (r₀, ξ r₀)) by ring]
        linarith [abs_sub (g (r, x) - g (r₀, ξ r₀)) (g (r₀, x) - g (r₀, ξ r₀)),
          hpt r (hr.trans_le (min_le_right _ _)), hpt r₀ (by simpa using hη),
          show ε / (2 * max M 1) + ε / (2 * max M 1) = ε / max M 1 by ring]
    calc |∫ x in ξ r₀..ξ r, (g (r, x) - g (r₀, x))|
        ≤ (ε / max M 1) * |ξ r - ξ r₀| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ (ε / max M 1) * (max M 1 * |r - r₀|) := mul_le_mul_of_nonneg_left
          (hMr.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _))) (by positivity)
      _ = ε * |r - r₀| := by field_simp [hC.ne']
  have hev : (fun r ↦ ∫ x in ξ r₀..ξ r, g (r, x)) =ᶠ[nhds r₀]
      fun r ↦ (∫ x in ξ r₀..ξ r, g (r₀, x)) + ∫ x in ξ r₀..ξ r, (g (r, x) - g (r₀, x)) := by
    filter_upwards [Metric.ball_mem_nhds r₀ hδ, Metric.tendsto_nhds.mp hξ.continuousAt δ hδ] with
      r hr hξr
    have hint : ∀ s, |s - r₀| < δ → IntervalIntegrable (fun x ↦ g (s, x))
        MeasureTheory.volume (ξ r₀) (ξ r) := fun s hs ↦ intervalIntegrable_prod_right hg
      fun x hx ↦ hball (Metric.mem_ball.mpr (by
        simp only [Prod.dist_eq, Real.dist_eq]
        exact max_lt hs ((abs_sub_le_of_mem_uIcc hx).trans_lt (by simpa [Real.dist_eq] using hξr))))
    rw [intervalIntegral.integral_sub (hint r (by simpa [Real.dist_eq] using hr))
      (hint r₀ (by simpa using hδ))]; ring
  simpa [mul_comm (g (r₀, ξ r₀)) σ₀] using (hf₁.add hf₂).congr_of_eventuallyEq hev

private lemma movingInterval_tube {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {ξL ξR : ℝ → ℝ} {r₀ : ℝ} (hξL : ContinuousAt ξL r₀) (hξR : ContinuousAt ξR r₀)
    (hsub : ∀ x ∈ Set.uIcc (ξL r₀) (ξR r₀), (r₀, x) ∈ W) :
    ∃ δ > 0, ∃ a b : ℝ, Metric.closedBall r₀ δ ×ˢ Set.Icc a b ⊆ W ∧
      ξL r₀ ∈ Set.Icc a b ∧ ξR r₀ ∈ Set.Icc a b ∧
      ∀ᶠ r in nhds r₀, r ∈ Metric.closedBall r₀ δ ∧ ξL r ∈ Set.Icc a b ∧ ξR r ∈ Set.Icc a b := by
  obtain ⟨u, v, huo, hvo, hr₀u, huv_sub, huvW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_uIcc (a := ξL r₀) (b := ξR r₀)) hW (by rintro ⟨r, x⟩ ⟨rfl, hx⟩; exact hsub x hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (huo.mem_nhds (hr₀u (Set.mem_singleton r₀)))
  obtain ⟨η, hη, hthick⟩ :=
    (isCompact_uIcc (a := ξL r₀) (b := ξR r₀)).exists_thickening_subset_open hvo huv_sub
  let m := min (ξL r₀) (ξR r₀) - η / 2; let M := max (ξL r₀) (ξR r₀) + η / 2
  have hIcc_v : Set.Icc m M ⊆ v := fun x ⟨hax, hxb⟩ ↦ hthick (Metric.mem_thickening_iff.mpr (by
    dsimp only [m, M] at hax hxb
    rcases le_total x (min (ξL r₀) (ξR r₀)) with hxm | hmx
    · refine ⟨_, ⟨le_rfl, min_le_max⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    · rcases le_total x (max (ξL r₀) (ξR r₀)) with hxM | hMx
      · exact ⟨x, ⟨hmx, hxM⟩, by rw [dist_self]; exact hη⟩
      · refine ⟨_, ⟨min_le_max, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith))
  have hnhd : ∀ z ∈ Set.uIcc (ξL r₀) (ξR r₀), Set.Ioo m M ∈ nhds z :=
    fun z hz ↦ by dsimp only [m, M]; exact Ioo_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])
  refine ⟨δ / 2, half_pos hδ, m, M, fun p hp ↦ huvW ⟨hball (Metric.closedBall_subset_ball
    (half_lt_self hδ) hp.1), hIcc_v hp.2⟩, Set.Ioo_subset_Icc_self (mem_of_mem_nhds
    (hnhd _ Set.left_mem_uIcc)), Set.Ioo_subset_Icc_self (mem_of_mem_nhds
    (hnhd _ Set.right_mem_uIcc)), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds r₀ (half_pos hδ), hξL.preimage_mem_nhds
    (hnhd _ Set.left_mem_uIcc), hξR.preimage_mem_nhds (hnhd _ Set.right_mem_uIcc)] with r hr hL hR
  exact ⟨hr, Set.Ioo_subset_Icc_self hL, Set.Ioo_subset_Icc_self hR⟩

private lemma movingInterval_split {K : Set (ℝ × ℝ)} {ξL ξR : ℝ → ℝ} {δ a b r r₀ : ℝ}
    {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h K) (hsub : Metric.closedBall r₀ δ ×ˢ Set.Icc a b ⊆ K)
    (hr : r ∈ Metric.closedBall r₀ δ) (hL₀ : ξL r₀ ∈ Set.Icc a b) (hR₀ : ξR r₀ ∈ Set.Icc a b)
    (hLr : ξL r ∈ Set.Icc a b) (hRr : ξR r ∈ Set.Icc a b) :
    ∫ x in ξL r..ξR r, h (r, x) = (∫ x in ξL r₀..ξR r₀, h (r, x)) +
      (∫ x in ξR r₀..ξR r, h (r, x)) - ∫ x in ξL r₀..ξL r, h (r, x) := by
  have hint : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
      IntervalIntegrable (fun x ↦ h (r, x)) MeasureTheory.volume u v := fun hu hv ↦
    intervalIntegrable_prod_right hh fun x hx ↦ hsub ⟨hr, Set.ordConnected_Icc.uIcc_subset hu hv hx⟩
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint hLr hL₀) (hint hL₀ hRr)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint hL₀ hR₀) (hint hR₀ hRr)
  have h3 : (∫ x in ξL r..ξL r₀, h (r, x)) = -∫ x in ξL r₀..ξL r, h (r, x) :=
    intervalIntegral.integral_symm (ξL r₀) (ξL r)
  linarith

/-- Moving-interval Leibniz rule: differentiation of $r \mapsto \int_{\xi_L(r)}^{\xi_R(r)}
g(r, x)\,dx$ with moving endpoints having velocities $\sigma_L(r_0), \sigma_R(r_0)$. -/
theorem hasDerivAt_movingIntervalIntegral {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {g gt : ℝ × ℝ → ℝ} (hg : ContinuousOn g W)
    (hgt_deriv : ∀ p ∈ W, HasDerivAt (fun s ↦ g (s, p.2)) (gt p) p.1)
    (hgt_cont : ContinuousOn gt W) {ξL ξR : ℝ → ℝ} {σL₀ σR₀ r₀ : ℝ}
    (hξL : HasDerivAt ξL σL₀ r₀) (hξR : HasDerivAt ξR σR₀ r₀)
    (hsub : ∀ x ∈ Set.uIcc (ξL r₀) (ξR r₀), (r₀, x) ∈ W) :
    HasDerivAt (fun r ↦ ∫ x in ξL r..ξR r, g (r, x))
      ((∫ x in ξL r₀..ξR r₀, gt (r₀, x)) + σR₀ * g (r₀, ξR r₀) - σL₀ * g (r₀, ξL r₀)) r₀ := by
  obtain ⟨δ, hδ, a, b, hKW, hL₀, hR₀, hnhds⟩ :=
    movingInterval_tube hW hξL.continuousAt hξR.continuousAt hsub
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    ((isCompact_closedBall r₀ δ).prod isCompact_Icc) (hgt_cont.mono hKW)
  have hsub₀ := Set.ordConnected_Icc.uIcc_subset hL₀ hR₀
  have hr₀ : r₀ ∈ Metric.closedBall r₀ δ := Metric.mem_closedBall_self hδ.le
  have hball_mem : ∀ᶠ r in nhds r₀, r ∈ Metric.closedBall r₀ δ :=
    Metric.closedBall_mem_nhds r₀ hδ
  have hT₁ : HasDerivAt (fun r ↦ ∫ x in ξL r₀..ξR r₀, g (r, x))
      (∫ x in ξL r₀..ξR r₀, gt (r₀, x)) r₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) hball_mem
      (hball_mem.mono fun r hr ↦ ((hg.comp
        (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
        hKW ⟨hr, hsub₀ (Set.uIoc_subset_uIcc hx)⟩).aestronglyMeasurable measurableSet_uIoc))
      (intervalIntegrable_prod_right hg fun x hx ↦ hKW ⟨hr₀, hsub₀ hx⟩)
      ((hgt_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
        hKW ⟨hr₀, hsub₀ (Set.uIoc_subset_uIcc hx)⟩).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun x hx r hr ↦ hC (r, x) ⟨hr, hsub₀ (Set.uIoc_subset_uIcc hx)⟩)
      intervalIntegrable_const (Filter.Eventually.of_forall fun x hx r hr ↦
        hgt_deriv (r, x) (hKW ⟨hr, hsub₀ (Set.uIoc_subset_uIcc hx)⟩))).2
  have hev : (fun r ↦ ∫ x in ξL r..ξR r, g (r, x)) =ᶠ[nhds r₀]
      fun r ↦ (∫ x in ξL r₀..ξR r₀, g (r, x)) + (∫ x in ξR r₀..ξR r, g (r, x)) -
        ∫ x in ξL r₀..ξL r, g (r, x) :=
    hnhds.mono fun r ⟨hr, hLr, hRr⟩ ↦ movingInterval_split hg hKW hr hL₀ hR₀ hLr hRr
  exact ((hT₁.add (hasDerivAt_movingEndpoint_integral hW hg hξR
    (hsub _ Set.right_mem_uIcc))).sub (hasDerivAt_movingEndpoint_integral hW hg hξL
    (hsub _ Set.left_mem_uIcc))).congr_of_eventuallyEq hev

private lemma continuousAt_movingIntervalIntegral {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h W) {ξL ξR : ℝ → ℝ} {r₀ : ℝ}
    (hξL : ContinuousAt ξL r₀) (hξR : ContinuousAt ξR r₀)
    (hsub : ∀ x ∈ Set.uIcc (ξL r₀) (ξR r₀), (r₀, x) ∈ W) :
    ContinuousAt (fun r ↦ ∫ x in ξL r..ξR r, h (r, x)) r₀ := by
  obtain ⟨δ, hδ, a, b, hKW, hL₀, hR₀, hnhds⟩ := movingInterval_tube hW hξL hξR hsub
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    ((isCompact_closedBall r₀ δ).prod isCompact_Icc) (hh.mono hKW)
  have hsub₀ := Set.ordConnected_Icc.uIcc_subset hL₀ hR₀
  have hball_mem : ∀ᶠ r in nhds r₀, r ∈ Metric.closedBall r₀ δ :=
    Metric.closedBall_mem_nhds r₀ hδ
  have hc₁ : ContinuousAt (fun r ↦ ∫ x in ξL r₀..ξR r₀, h (r, x)) r₀ :=
    intervalIntegral.continuousAt_of_dominated_interval (μ := MeasureTheory.volume)
      (hball_mem.mono fun r hr ↦ ((hh.comp
        (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
        hKW ⟨hr, hsub₀ (Set.uIoc_subset_uIcc hx)⟩).aestronglyMeasurable measurableSet_uIoc))
      (hball_mem.mono fun r hr ↦ Filter.Eventually.of_forall
        fun x hx ↦ hC (r, x) ⟨hr, hsub₀ (Set.uIoc_subset_uIcc hx)⟩)
      intervalIntegrable_const (Filter.Eventually.of_forall fun x hx ↦
        ContinuousAt.comp (g := h) (f := fun s : ℝ ↦ (s, x))
          (hh.continuousAt (hW.mem_nhds (hsub x (Set.uIoc_subset_uIcc hx))))
          (continuousAt_id.prodMk continuousAt_const))
  have hc_end : ∀ (ξ : ℝ → ℝ), ContinuousAt ξ r₀ → ξ r₀ ∈ Set.Icc a b →
      (∀ᶠ r in nhds r₀, ξ r ∈ Set.Icc a b) →
      Filter.Tendsto (fun r ↦ ∫ x in ξ r₀..ξ r, h (r, x)) (nhds r₀) (nhds 0) :=
    fun ξ hξ hξ₀ hξr ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hball_mem.mp (hξr.mono fun r hxr hr ↦
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ hC (r, x)
          ⟨hr, Set.ordConnected_Icc.uIcc_subset hξ₀ hxr (Set.uIoc_subset_uIcc hx)⟩))
      (by
        simpa [Real.norm_eq_abs] using
          (tendsto_const_nhds (x := C)).mul (hξ.sub (continuousAt_const (y := ξ r₀))).norm))
  have hev : (fun r ↦ ∫ x in ξL r..ξR r, h (r, x)) =ᶠ[nhds r₀]
      fun r ↦ (∫ x in ξL r₀..ξR r₀, h (r, x)) + (∫ x in ξR r₀..ξR r, h (r, x)) -
        ∫ x in ξL r₀..ξL r, h (r, x) :=
    hnhds.mono fun r ⟨hr, hLr, hRr⟩ ↦ movingInterval_split hh hKW hr hL₀ hR₀ hLr hRr
  have htend : Filter.Tendsto
      (fun r ↦ (∫ x in ξL r₀..ξR r₀, h (r, x)) + (∫ x in ξR r₀..ξR r, h (r, x)) -
        ∫ x in ξL r₀..ξL r, h (r, x))
      (nhds r₀) (nhds (∫ x in ξL r₀..ξR r₀, h (r₀, x))) := by
    simpa using (hc₁.tendsto.add (hc_end ξR hξR hR₀ (hnhds.mono fun _ h ↦ h.2.2))).sub
      (hc_end ξL hξL hL₀ (hnhds.mono fun _ h ↦ h.2.1))
  exact htend.congr' hev.symm

/-- Integrated moving-interval Leibniz identity (`\ref{CharEq}`, `\ref{scheme_exact}`). -/
theorem integral_interval_deriv_t_add_eq {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {g gt : ℝ × ℝ → ℝ} (hg : ContinuousOn g W)
    (hgt_deriv : ∀ p ∈ W, HasDerivAt (fun s ↦ g (s, p.2)) (gt p) p.1)
    (hgt_cont : ContinuousOn gt W) {ξL ξR σL σR : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hξL : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt ξL (σL r) r)
    (hξR : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt ξR (σR r) r)
    (hσL : ContinuousOn σL (Set.uIcc t₁ t₂)) (hσR : ContinuousOn σR (Set.uIcc t₁ t₂))
    (hsub : ∀ r ∈ Set.uIcc t₁ t₂, ∀ x ∈ Set.uIcc (ξL r) (ξR r), (r, x) ∈ W) :
    ∫ r in t₁..t₂,
        ((∫ x in ξL r..ξR r, gt (r, x)) + σR r * g (r, ξR r) - σL r * g (r, ξL r)) =
      (∫ x in ξL t₂..ξR t₂, g (t₂, x)) - (∫ x in ξL t₁..ξR t₁, g (t₁, x)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hasDerivAt_movingIntervalIntegral hW hg hgt_deriv hgt_cont
      (hξL r hr) (hξR r hr) (hsub r hr)) (ContinuousOn.intervalIntegrable fun r hr ↦ ?_)
  have hξLc := (hξL r hr).continuousAt; have hξRc := (hξR r hr).continuousAt
  have hgR : ContinuousAt (fun s ↦ g (s, ξR s)) r :=
    ContinuousAt.comp (g := g) (f := fun s ↦ (s, ξR s))
      (hg.continuousAt (hW.mem_nhds (hsub r hr _ Set.right_mem_uIcc)))
      (continuousAt_id.prodMk hξRc)
  have hgL : ContinuousAt (fun s ↦ g (s, ξL s)) r :=
    ContinuousAt.comp (g := g) (f := fun s ↦ (s, ξL s))
      (hg.continuousAt (hW.mem_nhds (hsub r hr _ Set.left_mem_uIcc)))
      (continuousAt_id.prodMk hξLc)
  exact ((continuousAt_movingIntervalIntegral hW hgt_cont hξLc hξRc
    (hsub r hr)).continuousWithinAt.add ((hσR r hr).mul hgR.continuousWithinAt)).sub
    ((hσL r hr).mul hgL.continuousWithinAt)

private lemma contDiff_partial {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∀ r x, HasDerivAt (fun s ↦ f (s, x)) (deriv (fun s ↦ f (s, x)) r) r) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f (s, p.2)) p.1) ∧
    (∀ r x, HasDerivAt (fun y ↦ f (r, y)) (deriv (fun y ↦ f (r, y)) x) x) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f (p.1, y)) p.2) := by
  have hdt : ∀ r x, HasDerivAt (fun s ↦ f (s, x)) (fderiv ℝ f (r, x) (1, 0)) r := fun r x ↦
    (hf.differentiable one_ne_zero (r, x)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
  have hdy : ∀ r x, HasDerivAt (fun y ↦ f (r, y)) (fderiv ℝ f (r, x) (0, 1)) x := fun r x ↦
    (hf.differentiable one_ne_zero (r, x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x r).prodMk (hasDerivAt_id x))
  refine ⟨fun r x ↦ (hdt r x).congr_deriv (hdt r x).deriv.symm, ?_,
    fun r x ↦ (hdy r x).congr_deriv (hdy r x).deriv.symm, ?_⟩ <;>
    [simp_rw [fun p : ℝ × ℝ ↦ (hdt p.1 p.2).deriv];
     simp_rw [fun p : ℝ × ℝ ↦ (hdy p.1 p.2).deriv]] <;>
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Weak form of the topological characteristic transport identity (`\ref{CharEq}`,
lines 141–143) on a moving interval $(\xi_L(t), \xi_R(t))$ for any $C^1$ test function
$\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
theorem weakCharacteristicTransport_eq_sub {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ξL ξR σL σR : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hξL : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt ξL (σL r) r)
    (hξR : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt ξR (σR r) r)
    (hσL : ContinuousOn σL (Set.uIcc t₁ t₂)) (hσR : ContinuousOn σR (Set.uIcc t₁ t₂)) :
    ∫ r in t₁..t₂,
        ((∫ x in ξL r..ξR r, deriv (fun s ↦ φ (s, x)) r) +
          σR r * φ (r, ξR r) - σL r * φ (r, ξL r)) =
      (∫ x in ξL t₂..ξR t₂, φ (t₂, x)) - (∫ x in ξL t₁..ξR t₁, φ (t₁, x)) :=
  integral_interval_deriv_t_add_eq isOpen_univ hφ.continuous.continuousOn
    (fun p _ ↦ (contDiff_partial hφ).1 p.1 p.2) (contDiff_partial hφ).2.1.continuousOn
    hξL hξR hσL hσR (fun _ _ _ _ ↦ Set.mem_univ _)

/-- Vanishing of the weak characteristic transport functional (`\ref{CharEq}`, lines 141–143)
when $\varphi(t_1, \cdot) = \varphi(t_2, \cdot) = 0$. -/
theorem weakCharacteristicTransport_eq_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ξL ξR σL σR : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hξL : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt ξL (σL r) r)
    (hξR : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt ξR (σR r) r)
    (hσL : ContinuousOn σL (Set.uIcc t₁ t₂)) (hσR : ContinuousOn σR (Set.uIcc t₁ t₂))
    (ht₁ : ∀ x, φ (t₁, x) = 0) (ht₂ : ∀ x, φ (t₂, x) = 0) :
    ∫ r in t₁..t₂,
        ((∫ x in ξL r..ξR r, deriv (fun s ↦ φ (s, x)) r) +
          σR r * φ (r, ξR r) - σL r * φ (r, ξL r)) = 0 := by
  rw [weakCharacteristicTransport_eq_sub hφ hξL hξR hσL hσR]; simp [ht₁, ht₂]

/-- Distributional characteristic transport identity (`\ref{CharEq}`, lines 141–143) for a
$C^1$ velocity field $\sigma(t, x)$ whose characteristics move at speed $\sigma$:
$\int_{t_1}^{t_2} \int_{\xi_L(t)}^{\xi_R(t)} (\partial_t \varphi + \sigma \partial_x \varphi +
(\partial_x \sigma) \varphi)\,dx\,dt = 0$. -/
theorem weakCharacteristicTransport_field_eq_zero {φ σ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hσ : ContDiff ℝ 1 σ) {ξL ξR : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hξL : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt ξL (σ (r, ξL r)) r)
    (hξR : ∀ r ∈ Set.uIcc t₁ t₂, HasDerivAt ξR (σ (r, ξR r)) r)
    (ht₁ : ∀ x, φ (t₁, x) = 0) (ht₂ : ∀ x, φ (t₂, x) = 0) :
    ∫ r in t₁..t₂, ∫ x in ξL r..ξR r,
        (deriv (fun s ↦ φ (s, x)) r + σ (r, x) * deriv (fun y ↦ φ (r, y)) x +
          deriv (fun y ↦ σ (r, y)) x * φ (r, x)) = 0 := by
  obtain ⟨_, hφt_cont, hφy, hφy_cont⟩ := contDiff_partial hφ
  obtain ⟨_, _, hσy, hσy_cont⟩ := contDiff_partial hσ
  have hibp : ∀ r, (∫ x in ξL r..ξR r, deriv (fun s ↦ φ (s, x)) r) +
      σ (r, ξR r) * φ (r, ξR r) - σ (r, ξL r) * φ (r, ξL r) =
      ∫ x in ξL r..ξR r, (deriv (fun s ↦ φ (s, x)) r + σ (r, x) * deriv (fun y ↦ φ (r, y)) x +
        deriv (fun y ↦ σ (r, y)) x * φ (r, x)) := fun r ↦ by
    have hint : ∀ {f : ℝ × ℝ → ℝ}, Continuous f →
        IntervalIntegrable (fun x ↦ f (r, x)) MeasureTheory.volume (ξL r) (ξR r) := fun hf ↦
      (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint1 : IntervalIntegrable (fun x ↦ deriv (fun s ↦ φ (s, x)) r)
        MeasureTheory.volume (ξL r) (ξR r) := hint hφt_cont
    have hint2 : IntervalIntegrable (fun x ↦ σ (r, x) * deriv (fun y ↦ φ (r, y)) x)
        MeasureTheory.volume (ξL r) (ξR r) := hint (hσ.continuous.mul hφy_cont)
    have hint3 : IntervalIntegrable (fun x ↦ deriv (fun y ↦ σ (r, y)) x * φ (r, x))
        MeasureTheory.volume (ξL r) (ξR r) := hint (hσy_cont.mul hφ.continuous)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun x ↦ σ (r, x)) (v := fun x ↦ φ (r, x))
      (hσ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun x _ ↦ hσy r x) (fun x _ ↦ hφy r x) (hint hσy_cont) (hint hφy_cont)
    rw [intervalIntegral.integral_add
        (f := fun x ↦ deriv (fun s ↦ φ (s, x)) r + σ (r, x) * deriv (fun y ↦ φ (r, y)) x)
        (g := fun x ↦ deriv (fun y ↦ σ (r, y)) x * φ (r, x)) (hint1.add hint2) hint3,
      intervalIntegral.integral_add
        (f := fun x ↦ deriv (fun s ↦ φ (s, x)) r)
        (g := fun x ↦ σ (r, x) * deriv (fun y ↦ φ (r, y)) x) hint1 hint2,
      hparts]; ring
  simpa only [hibp] using weakCharacteristicTransport_eq_zero hφ hξL hξR
    (hσ.continuous.comp_continuousOn (continuousOn_id.prodMk fun r hr ↦
      (hξL r hr).continuousAt.continuousWithinAt))
    (hσ.continuous.comp_continuousOn (continuousOn_id.prodMk fun r hr ↦
      (hξR r hr).continuousAt.continuousWithinAt)) ht₁ ht₂

/-- Moving-subcell space-time Reynolds-transport conservation balance (`\ref{scheme_exact}`,
lines 284–291) for any classical 1D Euler solution $(\mathbf{U}, \mathbf{F})$ on $I \times
\Omega$ and moving subcell $(\xi_L(r), \xi_R(r))$ with interface speeds $\sigma_L, \sigma_R$. -/
theorem movingSubcell_euler_balance {I Ω : Set ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    {U F : ℝ × ℝ → Fin 3 → ℝ} (hsol : IsClassicalEuler1DSolution I Ω U F)
    (hU_cont : ContinuousOn U (I ×ˢ Ω))
    (hUt_cont : ∀ m : Fin 3,
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ U (s', p.2) m) p.1) (I ×ˢ Ω))
    (hF_cont : ContinuousOn F (I ×ˢ Ω))
    {ξL ξR σL σR : ℝ → ℝ} {t s : ℝ}
    (hξL : ∀ r ∈ Set.uIcc t (t + s), HasDerivAt ξL (σL r) r)
    (hξR : ∀ r ∈ Set.uIcc t (t + s), HasDerivAt ξR (σR r) r)
    (hσL : ContinuousOn σL (Set.uIcc t (t + s)))
    (hσR : ContinuousOn σR (Set.uIcc t (t + s)))
    (hrI : ∀ r ∈ Set.uIcc t (t + s), r ∈ I)
    (hxΩ : ∀ r ∈ Set.uIcc t (t + s), ∀ x ∈ Set.uIcc (ξL r) (ξR r), x ∈ Ω) :
    (∫ x in ξL (t + s)..ξR (t + s), U (t + s, x)) - (∫ x in ξL t..ξR t, U (t, x)) +
      ∫ r in t..t + s,
        ((F (r, ξR r) - σR r • U (r, ξR r)) - (F (r, ξL r) - σL r • U (r, ξL r))) = 0 := by
  have hsub : ∀ r ∈ Set.uIcc t (t + s), ∀ x ∈ Set.uIcc (ξL r) (ξR r), (r, x) ∈ I ×ˢ Ω :=
    fun r hr x hx ↦ ⟨hrI r hr, hxΩ r hr x hx⟩
  have hξc : ∀ {ξ σ : ℝ → ℝ}, (∀ r ∈ Set.uIcc t (t + s), HasDerivAt ξ (σ r) r) →
      ContinuousOn (fun r ↦ (r, ξ r)) (Set.uIcc t (t + s)) :=
    fun hξ ↦ continuousOn_id.prodMk fun r hr ↦ (hξ r hr).continuousAt.continuousWithinAt
  have hint3 : IntervalIntegrable
      (fun r ↦ (F (r, ξR r) - σR r • U (r, ξR r)) - (F (r, ξL r) - σL r • U (r, ξL r)))
      MeasureTheory.volume t (t + s) :=
    (((hF_cont.comp (hξc hξR) fun r hr ↦ hsub r hr _ Set.right_mem_uIcc).sub
      (hσR.smul (hU_cont.comp (hξc hξR) fun r hr ↦ hsub r hr _ Set.right_mem_uIcc))).sub
      ((hF_cont.comp (hξc hξL) fun r hr ↦ hsub r hr _ Set.left_mem_uIcc).sub
      (hσL.smul (hU_cont.comp (hξc hξL) fun r hr ↦
        hsub r hr _ Set.left_mem_uIcc)))).intervalIntegrable
  ext m
  let proj : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) m
  change proj ((∫ x in ξL (t + s)..ξR (t + s), U (t + s, x)) - (∫ x in ξL t..ξR t, U (t, x)) +
    ∫ r in t..t + s,
      ((F (r, ξR r) - σR r • U (r, ξR r)) - (F (r, ξL r) - σL r • U (r, ξL r)))) = 0
  rw [map_add, map_sub, ← proj.intervalIntegral_comp_comm (intervalIntegrable_prod_right hU_cont
    fun x hx ↦ hsub (t + s) Set.right_mem_uIcc x hx), ← proj.intervalIntegral_comp_comm
    (intervalIntegrable_prod_right hU_cont fun x hx ↦ hsub t Set.left_mem_uIcc x hx),
    ← proj.intervalIntegral_comp_comm hint3]
  simp only [ContinuousLinearMap.proj_apply, proj]
  have hleib := integral_interval_deriv_t_add_eq (hI.prod hΩ)
    (proj.continuous.comp_continuousOn hU_cont)
    (fun p hp ↦ (hsol p.1 hp.1 p.2 hp.2 m).1.hasDerivAt) (hUt_cont m) hξL hξR hσL hσR hsub
  dsimp only [Function.comp_def, ContinuousLinearMap.proj_apply, proj] at hleib
  have hr_congr : Set.EqOn
      (fun r ↦ (∫ x in ξL r..ξR r, deriv (fun s' ↦ U (s', x) m) r) +
        σR r * U (r, ξR r) m - σL r * U (r, ξL r) m)
      (fun r ↦ -((F (r, ξR r) m - σR r * U (r, ξR r) m) -
        (F (r, ξL r) m - σL r * U (r, ξL r) m))) (Set.uIcc t (t + s)) := fun r hr ↦ by
    have hspace : (∫ x in ξL r..ξR r, deriv (fun s' ↦ U (s', x) m) r) =
        F (r, ξL r) m - F (r, ξR r) m := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ -F (r, x) m)
        (f' := fun x ↦ deriv (fun s' ↦ U (s', x) m) r) (fun x hx ↦ by
          obtain ⟨_, hFx, hpde⟩ := hsol r (hrI r hr) x (hxΩ r hr x hx) m
          exact hFx.hasDerivAt.neg.congr_deriv (by linarith))
        (intervalIntegrable_prod_right (hUt_cont m) fun x hx ↦ hsub r hr x hx)
      linarith
    dsimp only; rw [hspace]; ring
  rw [intervalIntegral.integral_congr hr_congr, intervalIntegral.integral_neg] at hleib
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

private lemma mono_of_succ_le {N : ℕ} {f : ℕ → ℝ} (hf : ∀ j < N, f j ≤ f (j + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) : f a ≤ f b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hak
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hak) (Nat.le_of_succ_le hb)).trans
        (hf k (Nat.lt_of_succ_le hb))

private lemma subcell_mem_uIcc {N : ℕ} {f : ℕ → ℝ} (hf : ∀ j < N, f j ≤ f (j + 1))
    {j : ℕ} (hj : j < N) {x : ℝ} (hx : x ∈ Set.uIcc (f j) (f (j + 1))) :
    x ∈ Set.uIcc (f 0) (f N) := by
  have hjj : f j ≤ f (j + 1) := hf j hj
  rw [Set.uIcc_of_le hjj] at hx
  exact Set.Icc_subset_uIcc
    ⟨(mono_of_succ_le hf (Nat.zero_le j) (Nat.le_of_lt hj)).trans hx.1,
     hx.2.trans (mono_of_succ_le hf (Nat.succ_le_of_lt hj) le_rfl)⟩

private lemma sum_range_sub_eq {M : Type*} [AddCommGroup M] (f : ℕ → M) (N : ℕ) :
    ∑ j ∈ Finset.range N, (f (j + 1) - f j) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel

/-- Multi-subcell moving control-volume conservation balance (`\ref{scheme_exact}`,
lines 284–291) for any classical 1D Euler solution $(\mathbf{U}, \mathbf{F})$ on $I \times
\Omega$ partitioned by ordered moving interfaces $\xi_0(r) \le \xi_1(r) \le \dots \le \xi_N(r)$
with interface speeds $\sigma_0, \dots, \sigma_N$. -/
theorem controlVolume_subcell_euler_balance {I Ω : Set ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    {U F : ℝ × ℝ → Fin 3 → ℝ} (hsol : IsClassicalEuler1DSolution I Ω U F)
    (hU_cont : ContinuousOn U (I ×ˢ Ω))
    (hUt_cont : ∀ m : Fin 3,
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ U (s', p.2) m) p.1) (I ×ˢ Ω))
    (hF_cont : ContinuousOn F (I ×ˢ Ω))
    {N : ℕ} {ξ σ : ℕ → ℝ → ℝ} {t s : ℝ}
    (hξ : ∀ j ≤ N, ∀ r ∈ Set.uIcc t (t + s), HasDerivAt (ξ j) (σ j r) r)
    (hσ : ∀ j ≤ N, ContinuousOn (σ j) (Set.uIcc t (t + s)))
    (hrI : ∀ r ∈ Set.uIcc t (t + s), r ∈ I)
    (hxΩ : ∀ r ∈ Set.uIcc t (t + s), ∀ x ∈ Set.uIcc (ξ 0 r) (ξ N r), x ∈ Ω)
    (hξ_le : ∀ j < N, ∀ r ∈ Set.uIcc t (t + s), ξ j r ≤ ξ (j + 1) r) :
    (∫ x in ξ 0 (t + s)..ξ N (t + s), U (t + s, x)) - (∫ x in ξ 0 t..ξ N t, U (t, x)) +
      ∑ j ∈ Finset.range N, ∫ r in t..t + s,
        ((F (r, ξ (j + 1) r) - σ (j + 1) r • U (r, ξ (j + 1) r)) -
          (F (r, ξ j r) - σ j r • U (r, ξ j r))) = 0 := by
  have hsub_cell : ∀ j < N, ∀ r ∈ Set.uIcc t (t + s),
      ∀ x ∈ Set.uIcc (ξ j r) (ξ (j + 1) r), x ∈ Ω := fun j hj r hr x hx ↦
    hxΩ r hr x (subcell_mem_uIcc (hξ_le · · r hr) hj hx)
  have hcell : ∀ j ∈ Finset.range N,
      (∫ x in ξ j (t + s)..ξ (j + 1) (t + s), U (t + s, x)) -
        (∫ x in ξ j t..ξ (j + 1) t, U (t, x)) +
        ∫ r in t..t + s,
          ((F (r, ξ (j + 1) r) - σ (j + 1) r • U (r, ξ (j + 1) r)) -
            (F (r, ξ j r) - σ j r • U (r, ξ j r))) = 0 := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    exact movingSubcell_euler_balance hI hΩ hsol hU_cont hUt_cont hF_cont
      (hξ j (Nat.le_of_lt hj)) (hξ (j + 1) (Nat.succ_le_of_lt hj))
      (hσ j (Nat.le_of_lt hj)) (hσ (j + 1) (Nat.succ_le_of_lt hj))
      hrI (hsub_cell j hj)
  have hsum := Finset.sum_eq_zero hcell
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hspatial : ∀ r ∈ Set.uIcc t (t + s),
      ∑ j ∈ Finset.range N, ∫ x in ξ j r..ξ (j + 1) r, U (r, x) =
        ∫ x in ξ 0 r..ξ N r, U (r, x) := fun r hr ↦
    intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      intervalIntegrable_prod_right hU_cont fun x hx ↦ ⟨hrI r hr, hsub_cell j hj r hr x hx⟩
  rw [hspatial (t + s) Set.right_mem_uIcc, hspatial t Set.left_mem_uIcc] at hsum
  exact hsum

/-- Outer control-volume boundary conservation balance obtained by telescoping
`controlVolume_subcell_euler_balance` across all interior moving interfaces $j = 1, \dots, N - 1$.
-/
theorem controlVolume_euler_balance {I Ω : Set ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    {U F : ℝ × ℝ → Fin 3 → ℝ} (hsol : IsClassicalEuler1DSolution I Ω U F)
    (hU_cont : ContinuousOn U (I ×ˢ Ω))
    (hUt_cont : ∀ m : Fin 3,
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ U (s', p.2) m) p.1) (I ×ˢ Ω))
    (hF_cont : ContinuousOn F (I ×ˢ Ω))
    {N : ℕ} {ξ σ : ℕ → ℝ → ℝ} {t s : ℝ}
    (hξ : ∀ j ≤ N, ∀ r ∈ Set.uIcc t (t + s), HasDerivAt (ξ j) (σ j r) r)
    (hσ : ∀ j ≤ N, ContinuousOn (σ j) (Set.uIcc t (t + s)))
    (hrI : ∀ r ∈ Set.uIcc t (t + s), r ∈ I)
    (hxΩ : ∀ r ∈ Set.uIcc t (t + s), ∀ x ∈ Set.uIcc (ξ 0 r) (ξ N r), x ∈ Ω)
    (hξ_le : ∀ j < N, ∀ r ∈ Set.uIcc t (t + s), ξ j r ≤ ξ (j + 1) r) :
    (∫ x in ξ 0 (t + s)..ξ N (t + s), U (t + s, x)) - (∫ x in ξ 0 t..ξ N t, U (t, x)) +
      ((∫ r in t..t + s, (F (r, ξ N r) - σ N r • U (r, ξ N r))) -
        (∫ r in t..t + s, (F (r, ξ 0 r) - σ 0 r • U (r, ξ 0 r)))) = 0 := by
  have hbal := controlVolume_subcell_euler_balance hI hΩ hsol hU_cont hUt_cont hF_cont
    hξ hσ hrI hxΩ hξ_le
  have hint : ∀ j ≤ N, IntervalIntegrable
      (fun r ↦ F (r, ξ j r) - σ j r • U (r, ξ j r)) MeasureTheory.volume t (t + s) :=
    fun j hj ↦ by
      have hpath : ContinuousOn (fun r ↦ (r, ξ j r)) (Set.uIcc t (t + s)) :=
        continuousOn_id.prodMk fun r hr ↦ (hξ j hj r hr).continuousAt.continuousWithinAt
      have hmem : ∀ r ∈ Set.uIcc t (t + s), (r, ξ j r) ∈ I ×ˢ Ω := fun r hr ↦
        ⟨hrI r hr, hxΩ r hr (ξ j r) (Set.Icc_subset_uIcc
          ⟨mono_of_succ_le (fun k hk ↦ hξ_le k hk r hr) (Nat.zero_le j) hj,
           mono_of_succ_le (fun k hk ↦ hξ_le k hk r hr) hj le_rfl⟩)⟩
      exact ((hF_cont.comp hpath hmem).sub
        ((hσ j hj).smul (hU_cont.comp hpath hmem))).intervalIntegrable
  have hsum_eq : (∑ j ∈ Finset.range N, ∫ r in t..t + s,
      ((F (r, ξ (j + 1) r) - σ (j + 1) r • U (r, ξ (j + 1) r)) -
        (F (r, ξ j r) - σ j r • U (r, ξ j r)))) =
      (∫ r in t..t + s, (F (r, ξ N r) - σ N r • U (r, ξ N r))) -
        (∫ r in t..t + s, (F (r, ξ 0 r) - σ 0 r • U (r, ξ 0 r))) := by
    rw [Finset.sum_congr rfl fun j hj ↦
      intervalIntegral.integral_sub
        (hint (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
        (hint j (Nat.le_of_lt (Finset.mem_range.mp hj)))]
    exact sum_range_sub_eq
      (fun j ↦ ∫ r in t..t + s, (F (r, ξ j r) - σ j r • U (r, ξ j r))) N
  rw [hsum_eq] at hbal
  exact hbal
/-- Benchmark air-like gas-phase adiabatic exponent $\gamma_1 = 7 / 5$. -/
def sec5GasGamma : ℝ := 7 / 5
theorem sec5GasGamma_def : sec5GasGamma = 7 / 5 := rfl

/-- Benchmark gas-phase stiffening pressure $\pi_1 = 0$. -/
def sec5GasPi : ℝ := 0
theorem sec5GasPi_def : sec5GasPi = 0 := rfl

/-- Benchmark water-like liquid-phase adiabatic exponent $\gamma_2 = 22 / 5$. -/
def sec5LiquidGamma : ℝ := 22 / 5
theorem sec5LiquidGamma_def : sec5LiquidGamma = 22 / 5 := rfl

/-- Benchmark liquid-phase stiffening pressure $\pi_2 = 6 \times 10^8\,\mathrm{Pa}$. -/
def sec5LiquidPi : ℝ := 6 * 10 ^ 8
theorem sec5LiquidPi_def : sec5LiquidPi = 6 * 10 ^ 8 := rfl

/-- Benchmark gas sound speed: at $\rho_1 = 50$ and $p_1 = 175000$, $a_1 = 70$. -/
theorem stiffenedGasSoundSpeed_sec5Gas_benchmark :
    stiffenedGasSoundSpeed sec5GasGamma sec5GasPi 50 175000 = 70 := by
  rw [stiffenedGasSoundSpeed_def, stiffenedGasSoundSpeedSq_def, sec5GasGamma_def, sec5GasPi_def,
    show (7 / 5 : ℝ) * (175000 + 0) / 50 = 70 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- Benchmark liquid sound speed: at $\rho_2 = 1000$ and $p_2 = 5 \times 10^8$, $a_2 = 2200$. -/
theorem stiffenedGasSoundSpeed_sec5Liquid_benchmark :
    stiffenedGasSoundSpeed sec5LiquidGamma sec5LiquidPi 1000 (5 * 10 ^ 8) = 2200 := by
  rw [stiffenedGasSoundSpeed_def, stiffenedGasSoundSpeedSq_def, sec5LiquidGamma_def,
    sec5LiquidPi_def, show (22 / 5 : ℝ) * (5 * 10 ^ 8 + 6 * 10 ^ 8) / 1000 = 2200 ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]

/-- Non-degenerate global witness for `IsClassicalEuler1DSolution` with benchmark gas parameters,
strictly positive non-constant density, wave speed $u_0 = 3$, and pressure $p_0 = 10^5$. -/
theorem isClassicalEuler1DSolution_sec5Gas_witness :
    IsClassicalEuler1DSolution Set.univ Set.univ
      (advectedEntropyConsState sec5GasGamma sec5GasPi 50 10 3 (10 ^ 5))
      (advectedEntropyFlux sec5GasGamma sec5GasPi 50 10 3 (10 ^ 5)) ∧
    advectedEntropyDensity 50 10 3 (0, Real.pi / 2) ≠ advectedEntropyDensity 50 10 3 (0, 0) := by
  refine ⟨isClassicalEuler1DSolution_advectedEntropyWave (by rw [sec5GasGamma_def]; norm_num)
    (by norm_num) 3 (10 ^ 5) Set.univ Set.univ, fun h ↦ ?_⟩
  simp only [advectedEntropyDensity_def, mul_zero, sub_zero, Real.sin_pi_div_two, Real.sin_zero]
    at h; norm_num at h

/-- Mixture density $\rho = \alpha_1 \rho_1 + \alpha_2 \rho_2$ of a two-phase state. -/
def mixtureDensity (α ρ : Fin 2 → ℝ) : ℝ := α 0 * ρ 0 + α 1 * ρ 1
theorem mixtureDensity_def (α ρ : Fin 2 → ℝ) : mixtureDensity α ρ = α 0 * ρ 0 + α 1 * ρ 1 := rfl

/-- Mass-weighted mixture velocity $u = (\alpha_1 \rho_1 u_1 + \alpha_2 \rho_2 u_2) / \rho$. -/
def mixtureVelocity (α ρ u : Fin 2 → ℝ) : ℝ :=
  (α 0 * ρ 0 * u 0 + α 1 * ρ 1 * u 1) / mixtureDensity α ρ
theorem mixtureVelocity_def (α ρ u : Fin 2 → ℝ) :
    mixtureVelocity α ρ u = (α 0 * ρ 0 * u 0 + α 1 * ρ 1 * u 1) / mixtureDensity α ρ := rfl

/-- Volume-weighted mixture pressure $p = \alpha_1 p_1 + \alpha_2 p_2$. -/
def mixturePressure (α p : Fin 2 → ℝ) : ℝ := α 0 * p 0 + α 1 * p 1
theorem mixturePressure_def (α p : Fin 2 → ℝ) : mixturePressure α p = α 0 * p 0 + α 1 * p 1 := rfl

/-- Strict positivity of `mixtureDensity` when $\alpha_k \ge 0$, $\alpha_0 + \alpha_1 > 0$, and
$\rho_k > 0$. -/
theorem mixtureDensity_pos {α ρ : Fin 2 → ℝ}
    (hα0 : 0 ≤ α 0) (hα1 : 0 ≤ α 1) (hαsum : 0 < α 0 + α 1) (hρ0 : 0 < ρ 0) (hρ1 : 0 < ρ 1) :
    0 < mixtureDensity α ρ := by
  rw [mixtureDensity_def]; rcases eq_or_lt_of_le hα0 with h0 | h0
  · linarith [mul_pos (by linarith : 0 < α 1) hρ1, mul_nonneg hα0 hρ0.le]
  · linarith [mul_pos h0 hρ0, mul_nonneg hα1 hρ1.le]

/-- Convex-combination bounds for `mixtureDensity` under $\alpha_k \ge 0$ and
$\alpha_0 + \alpha_1 = 1$. -/
theorem mixtureDensity_mem_Icc {α ρ : Fin 2 → ℝ}
    (hα0 : 0 ≤ α 0) (hα1 : 0 ≤ α 1) (hαsum : α 0 + α 1 = 1) :
    mixtureDensity α ρ ∈ Set.Icc (min (ρ 0) (ρ 1)) (max (ρ 0) (ρ 1)) := by
  rw [mixtureDensity_def]; refine ⟨?_, ?_⟩
  · rw [← one_mul (min (ρ 0) (ρ 1)), ← hαsum, add_mul]
    linarith [mul_le_mul_of_nonneg_left (min_le_left (ρ 0) (ρ 1)) hα0,
      mul_le_mul_of_nonneg_left (min_le_right (ρ 0) (ρ 1)) hα1]
  · rw [← one_mul (max (ρ 0) (ρ 1)), ← hαsum, add_mul]
    linarith [mul_le_mul_of_nonneg_left (le_max_left (ρ 0) (ρ 1)) hα0,
      mul_le_mul_of_nonneg_left (le_max_right (ρ 0) (ρ 1)) hα1]

/-- Convex-combination bounds for `mixturePressure` under $\alpha_k \ge 0$ and
$\alpha_0 + \alpha_1 = 1$. -/
theorem mixturePressure_mem_Icc {α p : Fin 2 → ℝ}
    (hα0 : 0 ≤ α 0) (hα1 : 0 ≤ α 1) (hαsum : α 0 + α 1 = 1) :
    mixturePressure α p ∈ Set.Icc (min (p 0) (p 1)) (max (p 0) (p 1)) :=
  mixtureDensity_mem_Icc hα0 hα1 hαsum

/-- Mass-weighted convex-combination bounds for `mixtureVelocity` when $\alpha_k \ge 0$,
$\alpha_0 + \alpha_1 > 0$, and $\rho_k > 0$. -/
theorem mixtureVelocity_mem_Icc {α ρ u : Fin 2 → ℝ}
    (hα0 : 0 ≤ α 0) (hα1 : 0 ≤ α 1) (hαsum : 0 < α 0 + α 1) (hρ0 : 0 < ρ 0) (hρ1 : 0 < ρ 1) :
    mixtureVelocity α ρ u ∈ Set.Icc (min (u 0) (u 1)) (max (u 0) (u 1)) := by
  have hmix : 0 < mixtureDensity α ρ := mixtureDensity_pos hα0 hα1 hαsum hρ0 hρ1
  have hm0 : 0 ≤ α 0 * ρ 0 := mul_nonneg hα0 hρ0.le
  have hm1 : 0 ≤ α 1 * ρ 1 := mul_nonneg hα1 hρ1.le
  rw [mixtureVelocity_def]; refine ⟨(le_div_iff₀ hmix).mpr ?_, (div_le_iff₀ hmix).mpr ?_⟩ <;>
    rw [mixtureDensity_def]
  · nlinarith [min_le_left (u 0) (u 1), min_le_right (u 0) (u 1)]
  · nlinarith [le_max_left (u 0) (u 1), le_max_right (u 0) (u 1)]

/-- Two-phase vector of Section 5 adiabatic exponents $[\gamma_1, \gamma_2] = [7/5, 22/5]$. -/
def sec5Gamma : Fin 2 → ℝ := ![sec5GasGamma, sec5LiquidGamma]
@[simp, grind =] theorem sec5Gamma_zero : sec5Gamma 0 = sec5GasGamma := rfl
@[simp, grind =] theorem sec5Gamma_one : sec5Gamma 1 = sec5LiquidGamma := rfl

/-- Two-phase vector of Section 5 stiffening pressures $[\pi_1, \pi_2] = [0, 6 \times 10^8]$. -/
def sec5Pi : Fin 2 → ℝ := ![sec5GasPi, sec5LiquidPi]
@[simp, grind =] theorem sec5Pi_zero : sec5Pi 0 = sec5GasPi := rfl
@[simp, grind =] theorem sec5Pi_one : sec5Pi 1 = sec5LiquidPi := rfl

private lemma one_lt_sec5Gamma (k : Fin 2) : 1 < sec5Gamma k := by
  fin_cases k <;> norm_num [sec5GasGamma_def, sec5LiquidGamma_def]

/-- Test 1 (Section 5.1) initial volume fractions $\alpha = [0.5, 0.5]$. -/
def sec5Test1Alpha : Fin 2 → ℝ := ![1 / 2, 1 / 2]
@[simp, grind =] theorem sec5Test1Alpha_zero : sec5Test1Alpha 0 = 1 / 2 := rfl
@[simp, grind =] theorem sec5Test1Alpha_one : sec5Test1Alpha 1 = 1 / 2 := rfl
/-- Test 1 (Section 5.1) initial phase densities $\rho = [50, 1000]$. -/
def sec5Test1Rho : Fin 2 → ℝ := ![50, 1000]
@[simp, grind =] theorem sec5Test1Rho_zero : sec5Test1Rho 0 = 50 := rfl
@[simp, grind =] theorem sec5Test1Rho_one : sec5Test1Rho 1 = 1000 := rfl
/-- Test 1 (Section 5.1) initial phase velocities $u = [0, 0]$. -/
def sec5Test1Vel : Fin 2 → ℝ := ![0, 0]
@[simp, grind =] theorem sec5Test1Vel_zero : sec5Test1Vel 0 = 0 := rfl
@[simp, grind =] theorem sec5Test1Vel_one : sec5Test1Vel 1 = 0 := rfl
/-- Test 1 (Section 5.1) left initial phase pressures $p_L = [10^9, 10^9]$. -/
def sec5Test1PressL : Fin 2 → ℝ := ![10 ^ 9, 10 ^ 9]
@[simp, grind =] theorem sec5Test1PressL_zero : sec5Test1PressL 0 = 10 ^ 9 := rfl
@[simp, grind =] theorem sec5Test1PressL_one : sec5Test1PressL 1 = 10 ^ 9 := rfl
/-- Test 1 (Section 5.1) right initial phase pressures $p_R = [10^5, 10^5]$. -/
def sec5Test1PressR : Fin 2 → ℝ := ![10 ^ 5, 10 ^ 5]
@[simp, grind =] theorem sec5Test1PressR_zero : sec5Test1PressR 0 = 10 ^ 5 := rfl
@[simp, grind =] theorem sec5Test1PressR_one : sec5Test1PressR 1 = 10 ^ 5 := rfl

/-- Test 3 (Section 5.2, nearly pure phases) left initial volume fractions
$\alpha_L = [10^{-6}, 1 - 10^{-6}]$. -/
def sec5Test3AlphaL : Fin 2 → ℝ := ![10 ^ (-6 : ℤ), 1 - 10 ^ (-6 : ℤ)]
@[simp, grind =] theorem sec5Test3AlphaL_zero : sec5Test3AlphaL 0 = 10 ^ (-6 : ℤ) := rfl
@[simp, grind =] theorem sec5Test3AlphaL_one : sec5Test3AlphaL 1 = 1 - 10 ^ (-6 : ℤ) := rfl
/-- Test 3 (Section 5.2, nearly pure phases) right initial volume fractions
$\alpha_R = [1 - 10^{-6}, 10^{-6}]$. -/
def sec5Test3AlphaR : Fin 2 → ℝ := ![1 - 10 ^ (-6 : ℤ), 10 ^ (-6 : ℤ)]
@[simp, grind =] theorem sec5Test3AlphaR_zero : sec5Test3AlphaR 0 = 1 - 10 ^ (-6 : ℤ) := rfl
@[simp, grind =] theorem sec5Test3AlphaR_one : sec5Test3AlphaR 1 = 10 ^ (-6 : ℤ) := rfl
/-- Test 3 (Section 5.2) left initial phase pressures $p_L = [2 \times 10^8, 2 \times 10^8]$. -/
def sec5Test3PressL : Fin 2 → ℝ := ![2 * 10 ^ 8, 2 * 10 ^ 8]
@[simp, grind =] theorem sec5Test3PressL_zero : sec5Test3PressL 0 = 2 * 10 ^ 8 := rfl
@[simp, grind =] theorem sec5Test3PressL_one : sec5Test3PressL 1 = 2 * 10 ^ 8 := rfl
/-- Test 3 (Section 5.2) right initial phase pressures $p_R = [10^5, 10^5]$. -/
def sec5Test3PressR : Fin 2 → ℝ := ![10 ^ 5, 10 ^ 5]
@[simp, grind =] theorem sec5Test3PressR_zero : sec5Test3PressR 0 = 10 ^ 5 := rfl
@[simp, grind =] theorem sec5Test3PressR_one : sec5Test3PressR 1 = 10 ^ 5 := rfl

/-- Test 4 (Section 5.3, cavitation) initial volume fractions $\alpha = [10^{-2}, 1 - 10^{-2}]$. -/
def sec5Test4Alpha : Fin 2 → ℝ := ![10 ^ (-2 : ℤ), 1 - 10 ^ (-2 : ℤ)]
@[simp, grind =] theorem sec5Test4Alpha_zero : sec5Test4Alpha 0 = 10 ^ (-2 : ℤ) := rfl
@[simp, grind =] theorem sec5Test4Alpha_one : sec5Test4Alpha 1 = 1 - 10 ^ (-2 : ℤ) := rfl
/-- Test 4 (Section 5.3, cavitation) left initial phase velocities $u_L = [-10, -10]$. -/
def sec5Test4VelL : Fin 2 → ℝ := ![-10, -10]
@[simp, grind =] theorem sec5Test4VelL_zero : sec5Test4VelL 0 = -10 := rfl
@[simp, grind =] theorem sec5Test4VelL_one : sec5Test4VelL 1 = -10 := rfl
/-- Test 4 (Section 5.3, cavitation) right initial phase velocities $u_R = [10, 10]$. -/
def sec5Test4VelR : Fin 2 → ℝ := ![10, 10]
@[simp, grind =] theorem sec5Test4VelR_zero : sec5Test4VelR 0 = 10 := rfl
@[simp, grind =] theorem sec5Test4VelR_one : sec5Test4VelR 1 = 10 := rfl
/-- Test 4 (Section 5.3, cavitation) initial phase pressures $p = [10^5, 10^5]$. -/
def sec5Test4Press : Fin 2 → ℝ := ![10 ^ 5, 10 ^ 5]
@[simp, grind =] theorem sec5Test4Press_zero : sec5Test4Press 0 = 10 ^ 5 := rfl
@[simp, grind =] theorem sec5Test4Press_one : sec5Test4Press 1 = 10 ^ 5 := rfl

/-- Volume-fraction nonnegativity and saturation across Tests 1, 3, and 4. -/
theorem sec5Test1Alpha_nonneg (k : Fin 2) : 0 ≤ sec5Test1Alpha k := by fin_cases k <;> simp
theorem sec5Test1Alpha_sum : sec5Test1Alpha 0 + sec5Test1Alpha 1 = 1 := by simp; norm_num
theorem sec5Test3AlphaL_nonneg (k : Fin 2) : 0 ≤ sec5Test3AlphaL k := by fin_cases k <;> norm_num
theorem sec5Test3AlphaL_sum : sec5Test3AlphaL 0 + sec5Test3AlphaL 1 = 1 := by simp
theorem sec5Test3AlphaR_nonneg (k : Fin 2) : 0 ≤ sec5Test3AlphaR k := by fin_cases k <;> norm_num
theorem sec5Test3AlphaR_sum : sec5Test3AlphaR 0 + sec5Test3AlphaR 1 = 1 := by simp
theorem sec5Test4Alpha_nonneg (k : Fin 2) : 0 ≤ sec5Test4Alpha k := by fin_cases k <;> norm_num
theorem sec5Test4Alpha_sum : sec5Test4Alpha 0 + sec5Test4Alpha 1 = 1 := by simp

private lemma sec5SoundSpeed_pos {p : Fin 2 → ℝ} (h0 : 0 < p 0 + sec5GasPi)
    (h1 : 0 < p 1 + sec5LiquidPi) (k : Fin 2) :
    0 < stiffenedGasSoundSpeed (sec5Gamma k) (sec5Pi k) (sec5Test1Rho k) (p k) := by
  refine stiffenedGasSoundSpeed_pos (one_lt_sec5Gamma k) (by fin_cases k <;> simp) ?_
  fin_cases k <;> simp [h0, h1]

/-- Strict positivity of benchmark phase densities and stiffened-gas sound speeds across
Tests 1, 3, and 4. -/
theorem sec5Test1Rho_pos (k : Fin 2) : 0 < sec5Test1Rho k := by fin_cases k <;> simp
theorem stiffenedGasSoundSpeed_sec5Test1L_pos (k : Fin 2) :
    0 < stiffenedGasSoundSpeed (sec5Gamma k) (sec5Pi k) (sec5Test1Rho k) (sec5Test1PressL k) :=
  sec5SoundSpeed_pos (by norm_num [sec5GasPi_def]) (by norm_num [sec5LiquidPi_def]) k
theorem stiffenedGasSoundSpeed_sec5Test1R_pos (k : Fin 2) :
    0 < stiffenedGasSoundSpeed (sec5Gamma k) (sec5Pi k) (sec5Test1Rho k) (sec5Test1PressR k) :=
  sec5SoundSpeed_pos (by norm_num [sec5GasPi_def]) (by norm_num [sec5LiquidPi_def]) k
theorem stiffenedGasSoundSpeed_sec5Test3L_pos (k : Fin 2) :
    0 < stiffenedGasSoundSpeed (sec5Gamma k) (sec5Pi k) (sec5Test1Rho k) (sec5Test3PressL k) :=
  sec5SoundSpeed_pos (by norm_num [sec5GasPi_def]) (by norm_num [sec5LiquidPi_def]) k
theorem stiffenedGasSoundSpeed_sec5Test3R_pos (k : Fin 2) :
    0 < stiffenedGasSoundSpeed (sec5Gamma k) (sec5Pi k) (sec5Test1Rho k) (sec5Test3PressR k) :=
  stiffenedGasSoundSpeed_sec5Test1R_pos k
theorem stiffenedGasSoundSpeed_sec5Test4_pos (k : Fin 2) :
    0 < stiffenedGasSoundSpeed (sec5Gamma k) (sec5Pi k) (sec5Test1Rho k) (sec5Test4Press k) :=
  stiffenedGasSoundSpeed_sec5Test1R_pos k

/-- Exact initial mixture densities, velocities, and pressures for Tests 1, 3, and 4. -/
theorem mixtureDensity_sec5Test1 : mixtureDensity sec5Test1Alpha sec5Test1Rho = 525 := by
  simp [mixtureDensity_def]; norm_num
theorem mixtureVelocity_sec5Test1 :
    mixtureVelocity sec5Test1Alpha sec5Test1Rho sec5Test1Vel = 0 := by simp [mixtureVelocity_def]
theorem mixturePressure_sec5Test1L :
    mixturePressure sec5Test1Alpha sec5Test1PressL = 10 ^ 9 := by
  simp [mixturePressure_def]; norm_num
theorem mixturePressure_sec5Test1R :
    mixturePressure sec5Test1Alpha sec5Test1PressR = 10 ^ 5 := by
  simp [mixturePressure_def]; norm_num
theorem mixtureDensity_sec5Test3L :
    mixtureDensity sec5Test3AlphaL sec5Test1Rho = 1000 - 950 * 10 ^ (-6 : ℤ) := by
  simp [mixtureDensity_def]; ring
theorem mixtureDensity_sec5Test3R :
    mixtureDensity sec5Test3AlphaR sec5Test1Rho = 50 + 950 * 10 ^ (-6 : ℤ) := by
  simp [mixtureDensity_def]; ring
theorem mixtureVelocity_sec5Test3L :
    mixtureVelocity sec5Test3AlphaL sec5Test1Rho sec5Test1Vel = 0 := by simp [mixtureVelocity_def]
theorem mixtureVelocity_sec5Test3R :
    mixtureVelocity sec5Test3AlphaR sec5Test1Rho sec5Test1Vel = 0 := by simp [mixtureVelocity_def]
theorem mixturePressure_sec5Test3L :
    mixturePressure sec5Test3AlphaL sec5Test3PressL = 2 * 10 ^ 8 := by
  simp [mixturePressure_def]; ring
theorem mixturePressure_sec5Test3R :
    mixturePressure sec5Test3AlphaR sec5Test3PressR = 10 ^ 5 := by
  simp [mixturePressure_def]; ring
theorem mixtureDensity_sec5Test4 :
    mixtureDensity sec5Test4Alpha sec5Test1Rho = 1981 / 2 := by
  simp [mixtureDensity_def]; norm_num
theorem mixtureVelocity_sec5Test4L :
    mixtureVelocity sec5Test4Alpha sec5Test1Rho sec5Test4VelL = -10 := by
  rw [mixtureVelocity_def, mixtureDensity_sec5Test4]; simp; norm_num
theorem mixtureVelocity_sec5Test4R :
    mixtureVelocity sec5Test4Alpha sec5Test1Rho sec5Test4VelR = 10 := by
  rw [mixtureVelocity_def, mixtureDensity_sec5Test4]; simp; norm_num
theorem mixturePressure_sec5Test4 :
    mixturePressure sec5Test4Alpha sec5Test4Press = 10 ^ 5 := by
  simp [mixturePressure_def]; ring

end

end

end Papers.arxiv_2204_01083
