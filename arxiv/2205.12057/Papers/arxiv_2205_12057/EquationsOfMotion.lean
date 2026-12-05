module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Polekhin, "Asymptotically Stable Non-Falling Solutions
   of the Kapitza-Whitney Pendulum", arXiv:2205.12057 (v1),
   https://arxiv.org/abs/2205.12057. Copyright © 2022 Ivan Polekhin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Equations of Motion, Effective Potential Force, and A Priori Bounds (`arXiv:2205.12057`)

Equations of motion, averaging identity, critical-point structure of the effective restoring force,
inverse forcing construction (Lemma 1), and momentum rectangle bound (Lemma 2) for the
Kapitza--Whitney pendulum from Ivan Polekhin's preprint (`main.tex`,
Sections 2.1, 3.1, 4.1, and 4.2).

## Main declarations

- **Section 2.1 (Pendulum kinematics, Lagrangian, Eqs. (1)--(3), averaging)**:
  `Papers.arxiv_2205_12057.pendulumCartesianX`, `Papers.arxiv_2205_12057.pendulumCartesianY`,
  `Papers.arxiv_2205_12057.pendulumKineticEnergy`,
  `Papers.arxiv_2205_12057.pendulumPotentialEnergy`,
  `Papers.arxiv_2205_12057.pendulumLagrangian`,
  `Papers.arxiv_2205_12057.pendulumKineticEnergy_eq_half_m_vel_sq`,
  `Papers.arxiv_2205_12057.eulerLagrange_pendulumLagrangian`,
  `Papers.arxiv_2205_12057.IsPendulumForcedSol`, `Papers.arxiv_2205_12057.originalField`,
  `Papers.arxiv_2205_12057.isPendulumForcedSol_unit_iff_isOriginalSystemSol`,
  `Papers.arxiv_2205_12057.fastPivotLaw`, `Papers.arxiv_2205_12057.hasDerivAt_fastPivotLaw`,
  `Papers.arxiv_2205_12057.hasDerivAt_deriv_fastPivotLaw`,
  `Papers.arxiv_2205_12057.averagedField`, `Papers.arxiv_2205_12057.averagedField3D`,
  `Papers.arxiv_2205_12057.isNonautODESolOn_averagedField_iff_averagedField3D`,
  `Papers.arxiv_2205_12057.originalField_fastPivot_fourier_decomp`,
  `Papers.arxiv_2205_12057.integral_originalField_fastPivot_eq_averagedField`.
- **Section 3.1 (Non-falling solutions and critical points of `\Phi(\varphi)`)**:
  `Papers.arxiv_2205_12057.IsNonFalling`, `Papers.arxiv_2205_12057.IsStrictNonFalling`,
  `Papers.arxiv_2205_12057.upwardEquilibrium`,
  `Papers.arxiv_2205_12057.isNonautPeriodicODESol_upwardEquilibrium`,
  `Papers.arxiv_2205_12057.isStrictNonFalling_upwardEquilibrium`,
  `Papers.arxiv_2205_12057.kapitzaEffectiveForce`,
  `Papers.arxiv_2205_12057.kapitzaLambdaOne`, `Papers.arxiv_2205_12057.kapitzaLambdaTwo`,
  `Papers.arxiv_2205_12057.phiMinOne`, `Papers.arxiv_2205_12057.phiMaxOne`,
  `Papers.arxiv_2205_12057.phiMaxTwo`, `Papers.arxiv_2205_12057.phiMinTwo`,
  `Papers.arxiv_2205_12057.hasDerivAt_kapitzaEffectiveForce`,
  `Papers.arxiv_2205_12057.deriv_kapitzaEffectiveForce_phiMinOne`,
  `Papers.arxiv_2205_12057.deriv_kapitzaEffectiveForce_phiMaxOne`,
  `Papers.arxiv_2205_12057.deriv_kapitzaEffectiveForce_phiMaxTwo`,
  `Papers.arxiv_2205_12057.deriv_kapitzaEffectiveForce_phiMinTwo`,
  `Papers.arxiv_2205_12057.kapitzaEffectiveForce_phiMaxTwo_pos`,
  `Papers.arxiv_2205_12057.kapitzaEffectiveForce_phiMinTwo_neg`,
  `Papers.arxiv_2205_12057.strictAntiOn_kapitzaEffectiveForce`,
  `Papers.arxiv_2205_12057.tendsto_phiMaxTwo_two`,
  `Papers.arxiv_2205_12057.tendsto_phiMinTwo_two`,
  `Papers.arxiv_2205_12057.tendsto_phiMaxTwo_atTop`,
  `Papers.arxiv_2205_12057.tendsto_phiMinTwo_atTop`,
  `Papers.arxiv_2205_12057.tendsto_phiOne_limits`.
- **Section 4.1 (Lemma 1: inverse horizontal forcing)**:
  `Papers.arxiv_2205_12057.inverseForcing`,
  `Papers.arxiv_2205_12057.existsUnique_periodic_forcing_of_strictNonFalling`,
  `Papers.arxiv_2205_12057.analyticOnNhd_inverseForcing`,
  `Papers.arxiv_2205_12057.polekhinCosineSol`,
  `Papers.arxiv_2205_12057.existsUnique_periodic_forcing_polekhinCosineSol`.
- **Section 4.2 (Lemma 2: a priori momentum rectangle)**:
  `Papers.arxiv_2205_12057.averagedMomentumBound`,
  `Papers.arxiv_2205_12057.mem_Icc_averagedMomentumBound_of_periodic_nonFalling`.

## Source correspondence

- `main.tex`: Section 2.1 (`\eqref{eq1}`, `\eqref{eq2}`,
  `\eqref{eq3}`, lines 90--142); Section 3.1 (critical points of `\Phi(\varphi)`, lines 263--281);
  Section 4.1 (Lemma 1 and `\varphi_1(t) = \pi - A \cos t`, lines 344--386); Section 4.2 (Lemma 2,
  lines 446--455).

## Formalization Notes

- Section 2.1 (line 100): the preprint displays
  `T = \frac{m}{2}(ml^2 \dot\varphi^2 + 2\dot h \dot\varphi l \sin\varphi)`, omitting `\dot h^2`
  from `(x')^2 + (y')^2` and inserting an extra factor `m` on `l^2 \dot\varphi^2`; we formalize
  `(m / 2) * (l ^ 2 * \dot\varphi ^ 2 + 2 * \dot h * \dot\varphi * l * \sin\varphi + \dot h ^ 2)`
  matching `(m / 2) * (x' ^ 2 + y' ^ 2)` and the Euler--Lagrange equation on line 104.
- Section 3.1 (line 267): the preprint mentions two local maxima and two local minima of `\Phi`
  inside `(\pi/2, 3\pi/2)` and writes `f < 0` for `\Phi < 0`; on `[0, 2\pi]`, for `a^2 > 2`,
  `\Phi` has four critical points (`\varphi_{\min}^1, \varphi_{\max}^2, \varphi_{\min}^2,
  \varphi_{\max}^1`), of which precisely `\varphi_{\max}^2 < \pi < \varphi_{\min}^2` lie in
  `(\pi/2, 3\pi/2)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2205_12057

/-! ## Section 2.1: Planar Pendulum Kinematics, Lagrangian, and Equations (1)--(3) -/

section PlanarPendulum

/-- Horizontal Cartesian coordinate `x = l * sin φ` of the pendulum bob. -/
noncomputable def pendulumCartesianX (l φ : ℝ) : ℝ := l * Real.sin φ
theorem pendulumCartesianX_def (l φ : ℝ) : pendulumCartesianX l φ = l * Real.sin φ := rfl

/-- Vertical Cartesian coordinate `y = h - l * cos φ` of the pendulum bob with pivot height `h`. -/
noncomputable def pendulumCartesianY (l hval φ : ℝ) : ℝ := hval - l * Real.cos φ
theorem pendulumCartesianY_def (l hval φ : ℝ) :
    pendulumCartesianY l hval φ = hval - l * Real.cos φ := rfl

/-- Exact kinetic energy `(m / 2) * (l ^ 2 * φdot ^ 2 + 2 * hdot * φdot * l * sin φ + hdot ^ 2)`. -/
noncomputable def pendulumKineticEnergy (m l hdot φ φdot : ℝ) : ℝ :=
  (m / 2) * (l ^ 2 * φdot ^ 2 + 2 * hdot * φdot * l * Real.sin φ + hdot ^ 2)
theorem pendulumKineticEnergy_def (m l hdot φ φdot : ℝ) :
    pendulumKineticEnergy m l hdot φ φdot =
      (m / 2) * (l ^ 2 * φdot ^ 2 + 2 * hdot * φdot * l * Real.sin φ + hdot ^ 2) := rfl

/-- Gravitational potential energy `-m * g * l * cos φ` relative to the moving pivot. -/
noncomputable def pendulumPotentialEnergy (m g l φ : ℝ) : ℝ := -m * g * l * Real.cos φ
theorem pendulumPotentialEnergy_def (m g l φ : ℝ) :
    pendulumPotentialEnergy m g l φ = -m * g * l * Real.cos φ := rfl

/-- Lagrangian `L = T - Π` of the planar pendulum with moving vertical pivot. -/
noncomputable def pendulumLagrangian (m g l hdot φ φdot : ℝ) : ℝ :=
  pendulumKineticEnergy m l hdot φ φdot - pendulumPotentialEnergy m g l φ
theorem pendulumLagrangian_def (m g l hdot φ φdot : ℝ) :
    pendulumLagrangian m g l hdot φ φdot =
      pendulumKineticEnergy m l hdot φ φdot - pendulumPotentialEnergy m g l φ := rfl

/-- The kinetic energy `pendulumKineticEnergy` equals `(m / 2) * (x' ^ 2 + y' ^ 2)` along any
differentiable trajectory `(h, φ)`. -/
theorem pendulumKineticEnergy_eq_half_m_vel_sq {m l : ℝ} {h φ : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h t) (hφ : DifferentiableAt ℝ φ t) :
    ∃ xdot ydot : ℝ,
      HasDerivAt (fun s ↦ pendulumCartesianX l (φ s)) xdot t ∧
      HasDerivAt (fun s ↦ pendulumCartesianY l (h s) (φ s)) ydot t ∧
      pendulumKineticEnergy m l (deriv h t) (φ t) (deriv φ t) =
        (m / 2) * (xdot ^ 2 + ydot ^ 2) := by
  have hx : HasDerivAt (fun s ↦ pendulumCartesianX l (φ s))
      (l * (Real.cos (φ t) * deriv φ t)) t := by
    have hcomp : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * deriv φ t) t :=
      (Real.hasDerivAt_sin (φ t)).comp t hφ.hasDerivAt
    simpa only [pendulumCartesianX_def] using hcomp.const_mul l
  have hy : HasDerivAt (fun s ↦ pendulumCartesianY l (h s) (φ s))
      (deriv h t - l * (-Real.sin (φ t) * deriv φ t)) t := by
    have hcomp : HasDerivAt (fun s ↦ l * Real.cos (φ s)) (l * (-Real.sin (φ t) * deriv φ t)) t :=
      ((Real.hasDerivAt_cos (φ t)).comp t hφ.hasDerivAt).const_mul l
    simpa only [pendulumCartesianY_def] using hh.hasDerivAt.fun_sub hcomp
  refine ⟨_, _, hx, hy, ?_⟩
  rw [pendulumKineticEnergy_def]
  linear_combination -(m / 2) * l ^ 2 * deriv φ t ^ 2 * Real.sin_sq_add_cos_sq (φ t)

/-- Along a twice-differentiable trajectory `(h, φ)`, the Euler--Lagrange operator
`d/dt (∂L/∂φdot) - ∂L/∂φ` of `pendulumLagrangian` evaluates to
`m * l ^ 2 * φ'' + m * h'' * l * sin φ + m * g * l * sin φ`. -/
theorem eulerLagrange_pendulumLagrangian {m g l : ℝ} {h φ : ℝ → ℝ} {t : ℝ}
    (hh2 : DifferentiableAt ℝ (deriv h) t) (hφ1 : Differentiable ℝ φ)
    (hφ2 : DifferentiableAt ℝ (deriv φ) t) :
    HasDerivAt (fun s ↦ m * l ^ 2 * deriv φ s + m * deriv h s * l * Real.sin (φ s))
      (m * l ^ 2 * deriv (deriv φ) t + m * deriv (deriv h) t * l * Real.sin (φ t) +
        m * deriv h t * l * (Real.cos (φ t) * deriv φ t)) t ∧
    (m * l ^ 2 * deriv (deriv φ) t + m * deriv (deriv h) t * l * Real.sin (φ t) +
      m * deriv h t * l * (Real.cos (φ t) * deriv φ t)) -
      (m * deriv h t * deriv φ t * l * Real.cos (φ t) - m * g * l * Real.sin (φ t)) =
      m * l ^ 2 * deriv (deriv φ) t + m * deriv (deriv h) t * l * Real.sin (φ t) +
        m * g * l * Real.sin (φ t) := by
  have hd1 := hφ2.hasDerivAt.const_mul (m * l ^ 2)
  have hsin : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * deriv φ t) t :=
    (Real.hasDerivAt_sin (φ t)).comp t (hφ1 t).hasDerivAt
  have hd2 := (((hh2.hasDerivAt.const_mul m).mul_const l).mul hsin).congr_deriv
    (show _ = m * deriv (deriv h) t * l * Real.sin (φ t) +
      m * deriv h t * l * (Real.cos (φ t) * deriv φ t) by ring)
  exact ⟨(hd1.add hd2).congr_deriv (by ring), by ring⟩

/-- Global solution predicate for the forced damped pendulum equation `\eqref{eq1}`. -/
def IsPendulumForcedSol (m g l μ : ℝ) (h F φ : ℝ → ℝ) : Prop :=
  (∀ t, DifferentiableAt ℝ φ t) ∧ (∀ t, DifferentiableAt ℝ (deriv φ) t) ∧
  ∀ t : ℝ, m * l ^ 2 * deriv (deriv φ) t + m * deriv (deriv h) t * l * Real.sin (φ t) =
    -m * g * l * Real.sin (φ t) - μ * l ^ 2 * deriv φ t + F t * l * Real.cos (φ t)
theorem isPendulumForcedSol_def (m g l μ : ℝ) (h F φ : ℝ → ℝ) :
    IsPendulumForcedSol m g l μ h F φ =
      ((∀ t, DifferentiableAt ℝ φ t) ∧ (∀ t, DifferentiableAt ℝ (deriv φ) t) ∧
       ∀ t : ℝ, m * l ^ 2 * deriv (deriv φ) t + m * deriv (deriv h) t * l * Real.sin (φ t) =
         -m * g * l * Real.sin (φ t) - μ * l ^ 2 * deriv φ t + F t * l * Real.cos (φ t)) := rfl
@[simp, grind =]
theorem isPendulumForcedSol_iff {m g l μ : ℝ} {h F φ : ℝ → ℝ} :
    IsPendulumForcedSol m g l μ h F φ ↔
      (∀ t, DifferentiableAt ℝ φ t) ∧ (∀ t, DifferentiableAt ℝ (deriv φ) t) ∧
      ∀ t : ℝ, m * l ^ 2 * deriv (deriv φ) t + m * deriv (deriv h) t * l * Real.sin (φ t) =
        -m * g * l * Real.sin (φ t) - μ * l ^ 2 * deriv φ t + F t * l * Real.cos (φ t) := Iff.rfl

/-- Planar vector field of the original first-order system `\eqref{eq2}` in `(φ, p)` coordinates,
where `p = φ' + h' sin φ`. -/
noncomputable def originalField (μ : ℝ) (hdot F : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 - hdot t * Real.sin z.1,
    -Real.sin z.1 - μ * z.2 + μ * hdot t * Real.sin z.1 + hdot t * z.2 * Real.cos z.1 -
      hdot t ^ 2 * Real.sin z.1 * Real.cos z.1 + F t * Real.cos z.1)
theorem originalField_def (μ : ℝ) (hdot F : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    originalField μ hdot F t z =
      (z.2 - hdot t * Real.sin z.1,
        -Real.sin z.1 - μ * z.2 + μ * hdot t * Real.sin z.1 + hdot t * z.2 * Real.cos z.1 -
          hdot t ^ 2 * Real.sin z.1 * Real.cos z.1 + F t * Real.cos z.1) := rfl
@[simp, grind =]
theorem originalField_apply (μ : ℝ) (hdot F : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    originalField μ hdot F t z =
      (z.2 - hdot t * Real.sin z.1,
        -Real.sin z.1 - μ * z.2 + μ * hdot t * Real.sin z.1 + hdot t * z.2 * Real.cos z.1 -
          hdot t ^ 2 * Real.sin z.1 * Real.cos z.1 + F t * Real.cos z.1) := rfl

/-- Equivalence between unit-parameter `\eqref{eq1}` (`m = g = l = 1`) and the first-order
system `\eqref{eq2}` under the momentum transformation `p(t) = φ'(t) + h'(t) sin(φ(t))`. -/
theorem isPendulumForcedSol_unit_iff_isOriginalSystemSol {μ : ℝ} {h F φ : ℝ → ℝ}
    (hh2 : ∀ t, DifferentiableAt ℝ (deriv h) t) :
    IsPendulumForcedSol 1 1 1 μ h F φ ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ (φ s, deriv φ s + deriv h s * Real.sin (φ s)))
        (originalField μ (deriv h) F t (φ t, deriv φ t + deriv h t * Real.sin (φ t))) t := by
  constructor
  · rintro ⟨hφ1, hφ2, heq⟩ t
    have hfst : HasDerivAt φ
        ((deriv φ t + deriv h t * Real.sin (φ t)) - deriv h t * Real.sin (φ t)) t := by
      simpa only [add_sub_cancel_right] using (hφ1 t).hasDerivAt
    have hsin : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * deriv φ t) t :=
      (Real.hasDerivAt_sin (φ t)).comp t (hφ1 t).hasDerivAt
    have hsnd : HasDerivAt (fun s ↦ deriv φ s + deriv h s * Real.sin (φ s))
        (-Real.sin (φ t) - μ * (deriv φ t + deriv h t * Real.sin (φ t)) +
          μ * deriv h t * Real.sin (φ t) +
          deriv h t * (deriv φ t + deriv h t * Real.sin (φ t)) * Real.cos (φ t) -
          deriv h t ^ 2 * Real.sin (φ t) * Real.cos (φ t) + F t * Real.cos (φ t)) t := by
      have heq_t := heq t; simp only [one_mul, one_pow, mul_one] at heq_t
      exact ((hφ2 t).hasDerivAt.add ((hh2 t).hasDerivAt.mul hsin)).congr_deriv
        (by linear_combination heq_t)
    exact hfst.prodMk hsnd
  · intro hsys
    have hφ1 : ∀ t, DifferentiableAt ℝ φ t := fun t ↦
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsys t)).differentiableAt
    have hp1 : ∀ t, DifferentiableAt ℝ (fun s ↦ deriv φ s + deriv h s * Real.sin (φ s)) t :=
      fun t ↦
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsys t)).differentiableAt
    have hφ2 : ∀ t, DifferentiableAt ℝ (deriv φ) t := fun t ↦ by
      have hsin :=
        (hh2 t).mul ((Real.hasDerivAt_sin (φ t)).comp t (hφ1 t).hasDerivAt).differentiableAt
      have heq : (fun s ↦ (deriv φ s + deriv h s * Real.sin (φ s)) -
          deriv h s * Real.sin (φ s)) = deriv φ := by ext s; ring
      exact heq ▸ (hp1 t).sub hsin
    refine ⟨hφ1, hφ2, fun t ↦ ?_⟩
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsys t)
    have hsin : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * deriv φ t) t :=
      (Real.hasDerivAt_sin (φ t)).comp t (hφ1 t).hasDerivAt
    have heq_deriv := hsnd.unique ((hφ2 t).hasDerivAt.add ((hh2 t).hasDerivAt.mul hsin))
    simp only [one_mul, one_pow, mul_one]
    simp only [originalField_apply, ContinuousLinearMap.coe_snd'] at heq_deriv
    linear_combination -heq_deriv

/-- Rapid vertical pivot oscillation law `h(t) = a * ε * sin (t / ε)`. -/
noncomputable def fastPivotLaw (a ε t : ℝ) : ℝ := a * ε * Real.sin (t / ε)
theorem fastPivotLaw_def (a ε t : ℝ) : fastPivotLaw a ε t = a * ε * Real.sin (t / ε) := rfl
@[simp, grind =]
theorem fastPivotLaw_apply (a ε t : ℝ) : fastPivotLaw a ε t = a * ε * Real.sin (t / ε) := rfl

/-- First derivative `h'(t) = a * cos (t / ε)` of `fastPivotLaw` for `ε ≠ 0`. -/
theorem hasDerivAt_fastPivotLaw {a ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (fastPivotLaw a ε) (a * Real.cos (t / ε)) t := by
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / ε)) (Real.cos (t / ε) * (1 / ε)) t :=
    (Real.hasDerivAt_sin (t / ε)).comp (h := fun s : ℝ ↦ s / ε) t ((hasDerivAt_id' t).div_const ε)
  exact (hsin.const_mul (a * ε)).congr_deriv (by field_simp [hε])

/-- Second derivative `h''(t) = -(a / ε) * sin (t / ε)` of `fastPivotLaw` for `ε ≠ 0`. -/
theorem hasDerivAt_deriv_fastPivotLaw {a ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (deriv (fastPivotLaw a ε)) (-(a / ε) * Real.sin (t / ε)) t := by
  rw [show deriv (fastPivotLaw a ε) = fun s ↦ a * Real.cos (s / ε) from
    funext fun s ↦ (hasDerivAt_fastPivotLaw hε s).deriv]
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s / ε)) (-Real.sin (t / ε) * (1 / ε)) t :=
    (Real.hasDerivAt_cos (t / ε)).comp (h := fun s : ℝ ↦ s / ε) t ((hasDerivAt_id' t).div_const ε)
  exact (hcos.const_mul a).congr_deriv (by ring)

/-- Planar vector field of the averaged system `\eqref{eq3}` in `(φ, p)` coordinates. -/
noncomputable def averagedField (a μ : ℝ) (F : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -Real.sin z.1 - μ * z.2 - (a ^ 2 / 4) * Real.sin (2 * z.1) + F s * Real.cos z.1)
theorem averagedField_def (a μ : ℝ) (F : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    averagedField a μ F s z =
      (z.2, -Real.sin z.1 - μ * z.2 - (a ^ 2 / 4) * Real.sin (2 * z.1) + F s * Real.cos z.1) := rfl
@[simp, grind =]
theorem averagedField_apply (a μ : ℝ) (F : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    averagedField a μ F s z =
      (z.2, -Real.sin z.1 - μ * z.2 - (a ^ 2 / 4) * Real.sin (2 * z.1) + F s * Real.cos z.1) := rfl

/-- Augmented 3D autonomous vector field of `\eqref{eq3}` in `(φ, p, s)` coordinates (`s' = 1`). -/
noncomputable def averagedField3D (a μ : ℝ) (F : ℝ → ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.2.1, -Real.sin w.1 - μ * w.2.1 - (a ^ 2 / 4) * Real.sin (2 * w.1) + F w.2.2 * Real.cos w.1, 1)
theorem averagedField3D_def (a μ : ℝ) (F : ℝ → ℝ) (w : ℝ × ℝ × ℝ) :
    averagedField3D a μ F w =
      (w.2.1,
        -Real.sin w.1 - μ * w.2.1 - (a ^ 2 / 4) * Real.sin (2 * w.1) + F w.2.2 * Real.cos w.1,
        1) := rfl
@[simp, grind =]
theorem averagedField3D_apply (a μ : ℝ) (F : ℝ → ℝ) (w : ℝ × ℝ × ℝ) :
    averagedField3D a μ F w =
      (w.2.1,
        -Real.sin w.1 - μ * w.2.1 - (a ^ 2 / 4) * Real.sin (2 * w.1) + F w.2.2 * Real.cos w.1,
        1) := rfl

/-- Solutions of the planar nonautonomous averaged system
`ODE.IsNonautODESolOn (averagedField a μ F)` correspond equivalently to solutions of the 3D
autonomous system `averagedField3D` along `s(t) = t`. -/
theorem isNonautODESolOn_averagedField_iff_averagedField3D {a μ : ℝ} {F : ℝ → ℝ}
    {z : ℝ → ℝ × ℝ} {S : Set ℝ} :
    ODE.IsNonautODESolOn (averagedField a μ F) z S ↔
      ∀ t ∈ S, HasDerivWithinAt (fun u ↦ ((z u).1, (z u).2, u))
        (averagedField3D a μ F ((z t).1, (z t).2, t)) S t := by
  simp only [ODE.isNonautODESolOn_iff, averagedField_apply, averagedField3D_apply]
  refine ⟨fun hz t ht ↦ ?_, fun hw t ht ↦ ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)).prodMk
        (hasDerivWithinAt_id t S))
  · exact ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
      (hw t ht)).prodMk (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hw t ht))

/-- Exact Fourier decomposition of `originalField` along the fast-oscillating pivot velocity
`h'(t) = a * cos (t / ε)` (`ε ≠ 0`), exhibiting the averaged vector field plus zero-mean
first- and second-harmonic terms in `t / ε`. -/
theorem originalField_fastPivot_fourier_decomp (a μ : ℝ) (F : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (t : ℝ) (z : ℝ × ℝ) :
    originalField μ (deriv (fastPivotLaw a ε)) F t z =
      averagedField a μ F t z +
        (-a * Real.sin z.1 * Real.cos (t / ε),
          (μ * a * Real.sin z.1 + a * z.2 * Real.cos z.1) * Real.cos (t / ε) -
            (a ^ 2 / 4) * Real.sin (2 * z.1) * Real.cos (2 * (t / ε))) := by
  have hcos2 : Real.cos (t / ε) ^ 2 = (1 + Real.cos (2 * (t / ε))) / 2 := by
    rw [Real.cos_two_mul]; ring
  rw [originalField_apply, averagedField_apply, (hasDerivAt_fastPivotLaw hε t).deriv]
  ext <;> simp only [Prod.fst_add, Prod.snd_add]
  · ring
  · linear_combination -(a ^ 2 * Real.sin z.1 * Real.cos z.1) * hcos2 +
      (a ^ 2 / 4) * (1 + Real.cos (2 * (t / ε))) * Real.sin_two_mul z.1

private lemma integral_cos_two_pi : ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos τ = 0 := by
  rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]

private lemma integral_cos_sq_two_pi : ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos τ ^ 2 = Real.pi := by
  rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]; ring

/-- Fast-oscillation period-average identity: averaging the original planar system `\eqref{eq2}`
with frozen slow time `s` and fast pivot velocity `τ ↦ a * cos τ` over one fast period `[0, 2π]`
recovers the averaged planar vector field `\eqref{eq3}` `averagedField a μ F s z`. -/
theorem integral_originalField_fastPivot_eq_averagedField (a μ : ℝ) (F : ℝ → ℝ) (s : ℝ)
    (z : ℝ × ℝ) :
    (2 * Real.pi)⁻¹ •
        ∫ τ in (0 : ℝ)..(2 * Real.pi),
          originalField μ (fun τ' ↦ a * Real.cos τ') (fun _ ↦ F s) τ z =
      averagedField a μ F s z := by
  let g : ℝ → ℝ × ℝ := fun τ ↦ originalField μ (fun τ' ↦ a * Real.cos τ') (fun _ ↦ F s) τ z
  have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    (show Continuous g by dsimp only [g, originalField_def]; fun_prop).intervalIntegrable _ _
  have hfst_eq : (∫ τ in (0 : ℝ)..(2 * Real.pi), (g τ).1) = 2 * Real.pi * z.2 := by
    have h2 : IntervalIntegrable (fun τ : ℝ ↦ (a * Real.sin z.1) * Real.cos τ)
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun τ : ℝ ↦ (a * Real.sin z.1) * Real.cos τ).intervalIntegrable _ _
    have hsub : (fun τ ↦ (g τ).1) = (fun τ ↦ z.2 - (a * Real.sin z.1) * Real.cos τ) := by
      ext τ; dsimp only [g, originalField_apply]; ring
    rw [hsub, intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos_two_pi]
    simp
  have hsnd_eq : (∫ τ in (0 : ℝ)..(2 * Real.pi), (g τ).2) =
      2 * Real.pi * (-Real.sin z.1 - μ * z.2 - (a ^ 2 / 4) * Real.sin (2 * z.1) +
        F s * Real.cos z.1) := by
    let c₀ : ℝ := -Real.sin z.1 - μ * z.2 + F s * Real.cos z.1
    let c₁ : ℝ := μ * a * Real.sin z.1 + a * z.2 * Real.cos z.1
    let c₂ : ℝ := a ^ 2 * Real.sin z.1 * Real.cos z.1
    have hsub : (fun τ ↦ (g τ).2) = fun τ ↦ (c₀ + c₁ * Real.cos τ) - c₂ * Real.cos τ ^ 2 := by
      ext τ; dsimp only [g, originalField_apply, c₀, c₁, c₂]; ring
    have hc₁ : IntervalIntegrable (fun τ : ℝ ↦ c₁ * Real.cos τ) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun τ : ℝ ↦ c₁ * Real.cos τ).intervalIntegrable _ _
    have hc₂ : IntervalIntegrable (fun τ : ℝ ↦ c₂ * Real.cos τ ^ 2) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun τ : ℝ ↦ c₂ * Real.cos τ ^ 2).intervalIntegrable _ _
    rw [hsub, intervalIntegral.integral_sub (intervalIntegrable_const.add hc₁) hc₂,
      intervalIntegral.integral_add intervalIntegrable_const hc₁, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_cos_two_pi,
      intervalIntegral.integral_const_mul, integral_cos_sq_two_pi]
    dsimp only [c₀, c₁, c₂]; rw [smul_eq_mul, Real.sin_two_mul z.1]; ring
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    have h1 : (∫ τ in (0 : ℝ)..(2 * Real.pi), (g τ).1) =
        (∫ τ in (0 : ℝ)..(2 * Real.pi), g τ).1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hg_int
    rw [← h1, hfst_eq, inv_mul_cancel_left₀ hpi, averagedField_apply]
  · simp only [Prod.smul_snd, smul_eq_mul]
    have h2 : (∫ τ in (0 : ℝ)..(2 * Real.pi), (g τ).2) =
        (∫ τ in (0 : ℝ)..(2 * Real.pi), g τ).2 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hg_int
    rw [← h2, hsnd_eq, inv_mul_cancel_left₀ hpi, averagedField_apply]

end PlanarPendulum

/-! ## Section 3.1: Non-Falling Solutions and Effective Restoring Force `Φ(φ)` -/

section EffectiveForce

/-- A trajectory `φ : ℝ → ℝ` is **non-falling** if `φ t ∈ [π / 2, 3 * π / 2]` for all `t`. -/
def IsNonFalling (φ : ℝ → ℝ) : Prop := ∀ t : ℝ, φ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2)
theorem isNonFalling_def (φ : ℝ → ℝ) :
    IsNonFalling φ = ∀ t : ℝ, φ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := rfl
@[simp, grind =]
theorem isNonFalling_iff {φ : ℝ → ℝ} :
    IsNonFalling φ ↔ ∀ t : ℝ, φ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := Iff.rfl

/-- A trajectory `φ : ℝ → ℝ` is **strictly non-falling** if `φ t ∈ (π / 2, 3 * π / 2)` for all
`t`. -/
def IsStrictNonFalling (φ : ℝ → ℝ) : Prop := ∀ t : ℝ, φ t ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2)
theorem isStrictNonFalling_def (φ : ℝ → ℝ) :
    IsStrictNonFalling φ = ∀ t : ℝ, φ t ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := rfl
@[simp, grind =]
theorem isStrictNonFalling_iff {φ : ℝ → ℝ} :
    IsStrictNonFalling φ ↔ ∀ t : ℝ, φ t ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := Iff.rfl

/-- Every strictly non-falling trajectory is non-falling. -/
theorem IsStrictNonFalling.isNonFalling {φ : ℝ → ℝ} (h : IsStrictNonFalling φ) :
    IsNonFalling φ := fun t ↦ Ioo_subset_Icc_self (h t)

/-- On `(π / 2, 3 * π / 2)`, `cos (φ t) < 0` and in particular `cos (φ t) ≠ 0`. -/
theorem IsStrictNonFalling.cos_neg {φ : ℝ → ℝ} (h : IsStrictNonFalling φ) (t : ℝ) :
    Real.cos (φ t) < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (h t).1 (by linarith [(h t).2])

/-- The upward vertical equilibrium `(π, 0)` in `(φ, p)` coordinates. -/
noncomputable def upwardEquilibrium : ℝ → ℝ × ℝ := fun _ ↦ (Real.pi, 0)
theorem upwardEquilibrium_def : upwardEquilibrium = fun _ : ℝ ↦ (Real.pi, 0) := rfl
@[simp, grind =]
theorem upwardEquilibrium_apply (t : ℝ) : upwardEquilibrium t = (Real.pi, 0) := rfl

/-- With zero horizontal force `F = 0`, the upward equilibrium `(π, 0)` is a `2π`-periodic
solution of the averaged system `\eqref{eq3}` for all `a, μ : ℝ`. -/
theorem isNonautPeriodicODESol_upwardEquilibrium (a μ : ℝ) :
    ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ 0) upwardEquilibrium := by
  refine ⟨fun _ ↦ rfl, fun t ↦ ?_⟩
  have hval : averagedField a μ 0 t (upwardEquilibrium t) = 0 := by
    simp only [upwardEquilibrium_apply, averagedField_apply, Pi.zero_apply, Real.sin_pi, neg_zero,
      mul_zero, sub_zero, zero_mul, add_zero]
    rw [show (2 : ℝ) * Real.pi = Real.pi * 2 by ring] at *
    have hsin2pi : Real.sin (Real.pi * 2) = 0 := by rw [mul_comm, Real.sin_two_pi]
    rw [hsin2pi, mul_zero, sub_zero]; rfl
  exact hval ▸ hasDerivAt_const t (Real.pi, (0 : ℝ))

/-- The upward equilibrium angle `φ(t) = π` is strictly non-falling. -/
theorem isStrictNonFalling_upwardEquilibrium :
    IsStrictNonFalling (fun t ↦ (upwardEquilibrium t).1) := fun _ ↦ by
  simp only [upwardEquilibrium_apply]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Effective restoring force `Φ(φ) = -sin φ - (a ^ 2 / 4) * sin (2 φ)` of `\eqref{eq3}`. -/
noncomputable def kapitzaEffectiveForce (a φ : ℝ) : ℝ :=
  -Real.sin φ - (a ^ 2 / 4) * Real.sin (2 * φ)
theorem kapitzaEffectiveForce_def (a φ : ℝ) :
    kapitzaEffectiveForce a φ = -Real.sin φ - (a ^ 2 / 4) * Real.sin (2 * φ) := rfl
@[simp, grind =]
theorem kapitzaEffectiveForce_apply (a φ : ℝ) :
    kapitzaEffectiveForce a φ = -Real.sin φ - (a ^ 2 / 4) * Real.sin (2 * φ) := rfl

/-- Positive root `λ₁ = (-1 + √(1 + 2 a ^ 4)) / (2 a ^ 2)` of `a ^ 2 λ ^ 2 + λ - a ^ 2 / 2 = 0`. -/
noncomputable def kapitzaLambdaOne (a : ℝ) : ℝ := (-1 + Real.sqrt (1 + 2 * a ^ 4)) / (2 * a ^ 2)
theorem kapitzaLambdaOne_def (a : ℝ) :
    kapitzaLambdaOne a = (-1 + Real.sqrt (1 + 2 * a ^ 4)) / (2 * a ^ 2) := rfl

/-- Negative root `λ₂ = (-1 - √(1 + 2 a ^ 4)) / (2 a ^ 2)` of `a ^ 2 λ ^ 2 + λ - a ^ 2 / 2 = 0`. -/
noncomputable def kapitzaLambdaTwo (a : ℝ) : ℝ := (-1 - Real.sqrt (1 + 2 * a ^ 4)) / (2 * a ^ 2)
theorem kapitzaLambdaTwo_def (a : ℝ) :
    kapitzaLambdaTwo a = (-1 - Real.sqrt (1 + 2 * a ^ 4)) / (2 * a ^ 2) := rfl

/-- Lower-hemisphere critical angle `φ_{\min}^1 = arccos λ₁`. -/
noncomputable def phiMinOne (a : ℝ) : ℝ := Real.arccos (kapitzaLambdaOne a)
theorem phiMinOne_def (a : ℝ) : phiMinOne a = Real.arccos (kapitzaLambdaOne a) := rfl

/-- Lower-hemisphere critical angle `φ_{\max}^1 = 2 π - arccos λ₁`. -/
noncomputable def phiMaxOne (a : ℝ) : ℝ := 2 * Real.pi - Real.arccos (kapitzaLambdaOne a)
theorem phiMaxOne_def (a : ℝ) : phiMaxOne a = 2 * Real.pi - Real.arccos (kapitzaLambdaOne a) := rfl

/-- Upper-hemisphere critical angle `φ_{\max}^2 = arccos λ₂` (local maximum for `2 < a^2`). -/
noncomputable def phiMaxTwo (a : ℝ) : ℝ := Real.arccos (kapitzaLambdaTwo a)
theorem phiMaxTwo_def (a : ℝ) : phiMaxTwo a = Real.arccos (kapitzaLambdaTwo a) := rfl

/-- Upper-hemisphere critical angle `φ_{\min}^2 = 2 π - arccos λ₂` (local minimum for `2 < a^2`). -/
noncomputable def phiMinTwo (a : ℝ) : ℝ := 2 * Real.pi - Real.arccos (kapitzaLambdaTwo a)
theorem phiMinTwo_def (a : ℝ) : phiMinTwo a = 2 * Real.pi - Real.arccos (kapitzaLambdaTwo a) := rfl

/-- Derivative formula `Φ'(φ) = -cos φ - (a ^ 2 / 2) * cos (2 φ)`. -/
theorem hasDerivAt_kapitzaEffectiveForce (a φ : ℝ) :
    HasDerivAt (kapitzaEffectiveForce a) (-Real.cos φ - (a ^ 2 / 2) * Real.cos (2 * φ)) φ :=
  ((Real.hasDerivAt_sin φ).neg.sub
    (((Real.hasDerivAt_sin (2 * φ)).comp φ ((hasDerivAt_id' φ).const_mul 2)).const_mul
      (a ^ 2 / 4))).congr_deriv (by ring)

private lemma deriv_kapitzaEffectiveForce_eq_quad (a φ : ℝ) :
    deriv (kapitzaEffectiveForce a) φ = -(a ^ 2 * Real.cos φ ^ 2 + Real.cos φ - a ^ 2 / 2) := by
  rw [(hasDerivAt_kapitzaEffectiveForce a φ).deriv, Real.cos_two_mul]; ring
private lemma quad_kapitzaLambdaOne {a : ℝ} (ha : a ≠ 0) :
    a ^ 2 * kapitzaLambdaOne a ^ 2 + kapitzaLambdaOne a - a ^ 2 / 2 = 0 := by
  have hsq : Real.sqrt (1 + 2 * a ^ 4) ^ 2 = 1 + 2 * a ^ 4 := Real.sq_sqrt (by positivity)
  rw [kapitzaLambdaOne_def]; field_simp [pow_ne_zero 2 ha]; rw [mul_comm (a ^ 4) 2]
  linear_combination hsq
private lemma quad_kapitzaLambdaTwo {a : ℝ} (ha : a ≠ 0) :
    a ^ 2 * kapitzaLambdaTwo a ^ 2 + kapitzaLambdaTwo a - a ^ 2 / 2 = 0 := by
  have hsq : Real.sqrt (1 + 2 * a ^ 4) ^ 2 = 1 + 2 * a ^ 4 := Real.sq_sqrt (by positivity)
  rw [kapitzaLambdaTwo_def]; field_simp [pow_ne_zero 2 ha]; rw [mul_comm (a ^ 4) 2]
  linear_combination hsq
/-- For `a ≠ 0`, `λ₁ ∈ (0, 1)`. -/
theorem kapitzaLambdaOne_mem_Ioo {a : ℝ} (ha : a ≠ 0) : kapitzaLambdaOne a ∈ Ioo 0 1 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have h1 : 1 < Real.sqrt (1 + 2 * a ^ 4) := by
    have ha4 : 0 < a ^ 4 := by positivity
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have h2 : Real.sqrt (1 + 2 * a ^ 4) < 1 + 2 * a ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + 2 * a ^ 2)]
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  rw [kapitzaLambdaOne_def]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
/-- For `2 < a ^ 2`, `λ₂ ∈ (-1, 0)`. -/
theorem kapitzaLambdaTwo_mem_Ioo {a : ℝ} (ha : 2 < a ^ 2) : kapitzaLambdaTwo a ∈ Ioo (-1) 0 := by
  have ha2 : 0 < a ^ 2 := by linarith
  have hgt_one : 1 < Real.sqrt (1 + 2 * a ^ 4) := by
    have ha4 : 0 < a ^ 4 := pow_pos ha2 2 |>.trans_eq (by ring)
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hlt_quad : Real.sqrt (1 + 2 * a ^ 4) < 2 * a ^ 2 - 1 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * a ^ 2 - 1)]
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  rw [kapitzaLambdaTwo_def]
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    div_neg_of_neg_of_pos (by linarith) (by linarith)⟩

/-- For `a ≠ 0`, `phiMinOne a ∈ (0, π / 2)`. -/
theorem phiMinOne_mem_Ioo {a : ℝ} (ha : a ≠ 0) : phiMinOne a ∈ Ioo 0 (Real.pi / 2) :=
  ⟨Real.arccos_pos.mpr (kapitzaLambdaOne_mem_Ioo ha).2,
    Real.arccos_lt_pi_div_two.mpr (kapitzaLambdaOne_mem_Ioo ha).1⟩
/-- For `a ≠ 0`, `phiMaxOne a ∈ (3 * π / 2, 2 * π)`. -/
theorem phiMaxOne_mem_Ioo {a : ℝ} (ha : a ≠ 0) :
    phiMaxOne a ∈ Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
  have h := phiMinOne_mem_Ioo ha
  rw [phiMaxOne_def, ← phiMinOne_def]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
/-- For `2 < a ^ 2`, `phiMaxTwo a ∈ (π / 2, π)`. -/
theorem phiMaxTwo_mem_Ioo {a : ℝ} (ha : 2 < a ^ 2) : phiMaxTwo a ∈ Ioo (Real.pi / 2) Real.pi :=
  ⟨Real.pi_div_two_lt_arccos.mpr (kapitzaLambdaTwo_mem_Ioo ha).2,
    Real.arccos_lt_pi.mpr (kapitzaLambdaTwo_mem_Ioo ha).1⟩
/-- For `2 < a ^ 2`, `phiMinTwo a ∈ (π, 3 * π / 2)`. -/
theorem phiMinTwo_mem_Ioo {a : ℝ} (ha : 2 < a ^ 2) :
    phiMinTwo a ∈ Ioo Real.pi (3 * Real.pi / 2) := by
  have h := phiMaxTwo_mem_Ioo ha
  rw [phiMinTwo_def, ← phiMaxTwo_def]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
/-- `phiMinTwo a = 2 * π - phiMaxTwo a`. -/
theorem phiMinTwo_eq_two_pi_sub_phiMaxTwo (a : ℝ) : phiMinTwo a = 2 * Real.pi - phiMaxTwo a := rfl

/-- Critical-point identity `Φ'(phiMinOne a) = 0` for `a ≠ 0`. -/
theorem deriv_kapitzaEffectiveForce_phiMinOne {a : ℝ} (ha : a ≠ 0) :
    deriv (kapitzaEffectiveForce a) (phiMinOne a) = 0 := by
  have hlam := kapitzaLambdaOne_mem_Ioo ha
  rw [deriv_kapitzaEffectiveForce_eq_quad, phiMinOne_def,
    Real.cos_arccos (by linarith [hlam.1]) hlam.2.le, quad_kapitzaLambdaOne ha, neg_zero]
/-- Critical-point identity `Φ'(phiMaxOne a) = 0` for `a ≠ 0`. -/
theorem deriv_kapitzaEffectiveForce_phiMaxOne {a : ℝ} (ha : a ≠ 0) :
    deriv (kapitzaEffectiveForce a) (phiMaxOne a) = 0 := by
  have hlam := kapitzaLambdaOne_mem_Ioo ha
  rw [deriv_kapitzaEffectiveForce_eq_quad, phiMaxOne_def, Real.cos_two_pi_sub,
    Real.cos_arccos (by linarith [hlam.1]) hlam.2.le, quad_kapitzaLambdaOne ha, neg_zero]
/-- Critical-point identity `Φ'(phiMaxTwo a) = 0` for `2 < a ^ 2`. -/
theorem deriv_kapitzaEffectiveForce_phiMaxTwo {a : ℝ} (ha : 2 < a ^ 2) :
    deriv (kapitzaEffectiveForce a) (phiMaxTwo a) = 0 := by
  have ha0 : a ≠ 0 := by intro h; subst h; linarith
  have hlam := kapitzaLambdaTwo_mem_Ioo ha
  rw [deriv_kapitzaEffectiveForce_eq_quad, phiMaxTwo_def,
    Real.cos_arccos hlam.1.le (by linarith [hlam.2]), quad_kapitzaLambdaTwo ha0, neg_zero]
/-- Critical-point identity `Φ'(phiMinTwo a) = 0` for `2 < a ^ 2`. -/
theorem deriv_kapitzaEffectiveForce_phiMinTwo {a : ℝ} (ha : 2 < a ^ 2) :
    deriv (kapitzaEffectiveForce a) (phiMinTwo a) = 0 := by
  have ha0 : a ≠ 0 := by intro h; subst h; linarith
  have hlam := kapitzaLambdaTwo_mem_Ioo ha
  rw [deriv_kapitzaEffectiveForce_eq_quad, phiMinTwo_def, Real.cos_two_pi_sub,
    Real.cos_arccos hlam.1.le (by linarith [hlam.2]), quad_kapitzaLambdaTwo ha0, neg_zero]

/-- On `(phiMaxTwo a, phiMinTwo a)`, `Φ'` is strictly negative for `2 < a ^ 2`. -/
theorem deriv_kapitzaEffectiveForce_neg_of_mem_Ioo {a φ : ℝ} (ha : 2 < a ^ 2)
    (hφ : φ ∈ Ioo (phiMaxTwo a) (phiMinTwo a)) :
    deriv (kapitzaEffectiveForce a) φ < 0 := by
  have ha0 : a ≠ 0 := by intro h; subst h; linarith
  have hmax := phiMaxTwo_mem_Ioo ha
  have hlam := kapitzaLambdaTwo_mem_Ioo ha
  have hcos_lt : Real.cos φ < kapitzaLambdaTwo a := by
    have hcos_max : Real.cos (phiMaxTwo a) = kapitzaLambdaTwo a := by
      rw [phiMaxTwo_def, Real.cos_arccos hlam.1.le (by linarith [hlam.2])]
    rcases le_total φ Real.pi with hle | hge
    · rw [← hcos_max]
      exact Real.strictAntiOn_cos ⟨by linarith [hmax.1, Real.pi_pos], hmax.2.le⟩
        ⟨by linarith [hmax.1, hφ.1, Real.pi_pos], hle⟩ hφ.1
    · have hlt_sym : phiMaxTwo a < 2 * Real.pi - φ := by
        have hlt2 : φ < 2 * Real.pi - phiMaxTwo a := by
          simpa only [phiMinTwo_eq_two_pi_sub_phiMaxTwo] using hφ.2
        linarith
      have hge_max : 0 ≤ phiMaxTwo a := by linarith [hmax.1, Real.pi_pos]
      rw [← Real.cos_two_pi_sub φ, ← hcos_max]
      exact Real.strictAntiOn_cos ⟨hge_max, hmax.2.le⟩
        ⟨by linarith [hge_max, hlt_sym], by linarith⟩ hlt_sym
  have hlam1_pos : 0 < kapitzaLambdaOne a := (kapitzaLambdaOne_mem_Ioo ha0).1
  have hprod : (Real.cos φ - kapitzaLambdaOne a) * (Real.cos φ - kapitzaLambdaTwo a) > 0 :=
    mul_pos_of_neg_of_neg (by linarith [hlam.2]) (by linarith)
  have hfac : a ^ 2 * Real.cos φ ^ 2 + Real.cos φ - a ^ 2 / 2 =
      a ^ 2 * ((Real.cos φ - kapitzaLambdaOne a) * (Real.cos φ - kapitzaLambdaTwo a)) := by
    have hsum : kapitzaLambdaOne a + kapitzaLambdaTwo a = -1 / a ^ 2 := by
      rw [kapitzaLambdaOne_def, kapitzaLambdaTwo_def]; field_simp [pow_ne_zero 2 ha0]; ring
    have hprod_roots : kapitzaLambdaOne a * kapitzaLambdaTwo a = -1 / 2 := by
      rw [kapitzaLambdaOne_def, kapitzaLambdaTwo_def]
      have hsq : Real.sqrt (1 + 2 * a ^ 4) ^ 2 = 1 + 2 * a ^ 4 := Real.sq_sqrt (by positivity)
      field_simp [pow_ne_zero 2 ha0]; linear_combination -hsq
    have hlin : a ^ 2 * ((Real.cos φ - kapitzaLambdaOne a) * (Real.cos φ - kapitzaLambdaTwo a)) =
        a ^ 2 * Real.cos φ ^ 2 - a ^ 2 * (kapitzaLambdaOne a + kapitzaLambdaTwo a) * Real.cos φ +
          a ^ 2 * (kapitzaLambdaOne a * kapitzaLambdaTwo a) := by ring
    rw [hlin, hsum, hprod_roots]; field_simp [pow_ne_zero 2 ha0]; ring
  rw [deriv_kapitzaEffectiveForce_eq_quad, hfac]
  exact neg_lt_zero.mpr (mul_pos (by linarith) hprod)

/-- For `2 < a ^ 2`, `Φ(φ)` is strictly decreasing on `[phiMaxTwo a, phiMinTwo a]`. -/
theorem strictAntiOn_kapitzaEffectiveForce {a : ℝ} (ha : 2 < a ^ 2) :
    StrictAntiOn (kapitzaEffectiveForce a) (Icc (phiMaxTwo a) (phiMinTwo a)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (by fun_prop : Continuous fun x ↦ -Real.sin x - (a ^ 2 / 4) * Real.sin (2 * x)).continuousOn
    fun φ hφ ↦ ?_
  rw [interior_Icc] at hφ; exact deriv_kapitzaEffectiveForce_neg_of_mem_Ioo ha hφ
/-- Odd symmetry `Φ(2 * π - φ) = -Φ(φ)`. -/
theorem kapitzaEffectiveForce_two_pi_sub (a φ : ℝ) :
    kapitzaEffectiveForce a (2 * Real.pi - φ) = -kapitzaEffectiveForce a φ := by
  simp only [kapitzaEffectiveForce_apply, Real.sin_two_pi_sub]
  have hsin2 : Real.sin (2 * (2 * Real.pi - φ)) = -Real.sin (2 * φ) := by
    rw [show 2 * (2 * Real.pi - φ) = ((2 : ℕ) : ℝ) * (2 * Real.pi) - 2 * φ by push_cast; ring,
      Real.sin_nat_mul_two_pi_sub]
  rw [hsin2]; ring
/-- For `2 < a ^ 2`, `Φ(phiMaxTwo a) > 0` and `Φ(phiMinTwo a) = -Φ(phiMaxTwo a) < 0`. -/
theorem kapitzaEffectiveForce_phiMaxTwo_pos {a : ℝ} (ha : 2 < a ^ 2) :
    0 < kapitzaEffectiveForce a (phiMaxTwo a) := by
  have hmax := phiMaxTwo_mem_Ioo ha; have hmin := phiMinTwo_mem_Ioo ha
  have hpi_val : kapitzaEffectiveForce a Real.pi = 0 := by
    rw [kapitzaEffectiveForce_apply, Real.sin_pi, Real.sin_two_pi]; ring
  rw [← hpi_val]
  exact strictAntiOn_kapitzaEffectiveForce ha ⟨le_rfl, (lt_trans hmax.2 hmin.1).le⟩
    ⟨hmax.2.le, hmin.1.le⟩ hmax.2
/-- `Φ(phiMinTwo a) = -Φ(phiMaxTwo a)`. -/
theorem kapitzaEffectiveForce_phiMinTwo_eq_neg (a : ℝ) :
    kapitzaEffectiveForce a (phiMinTwo a) = -kapitzaEffectiveForce a (phiMaxTwo a) :=
  kapitzaEffectiveForce_two_pi_sub a (phiMaxTwo a)
/-- For `2 < a ^ 2`, `Φ(phiMinTwo a) < 0`. -/
theorem kapitzaEffectiveForce_phiMinTwo_neg {a : ℝ} (ha : 2 < a ^ 2) :
    kapitzaEffectiveForce a (phiMinTwo a) < 0 := by
  rw [kapitzaEffectiveForce_phiMinTwo_eq_neg]
  exact neg_lt_zero.mpr (kapitzaEffectiveForce_phiMaxTwo_pos ha)
/-- Sign of `Φ'` on `[phiMaxTwo a, phiMinTwo a]` (`Φ' ≤ 0`), matching line 297. -/
theorem deriv_kapitzaEffectiveForce_nonpos_on_Icc {a φ : ℝ} (ha : 2 < a ^ 2)
    (hφ : φ ∈ Icc (phiMaxTwo a) (phiMinTwo a)) :
    deriv (kapitzaEffectiveForce a) φ ≤ 0 := by
  rcases hφ.1.eq_or_lt with rfl | h1
  · exact (deriv_kapitzaEffectiveForce_phiMaxTwo ha).le
  · rcases hφ.2.eq_or_lt with rfl | h2
    · exact (deriv_kapitzaEffectiveForce_phiMinTwo ha).le
    · exact (deriv_kapitzaEffectiveForce_neg_of_mem_Ioo ha ⟨h1, h2⟩).le

private lemma tendsto_sqrt_inv_quartic_add_two :
    Tendsto (fun a : ℝ ↦ Real.sqrt ((a ^ 4)⁻¹ + 2)) atTop (𝓝 (Real.sqrt 2)) := by
  have hinv_a4 : Tendsto (fun a : ℝ ↦ (a ^ 4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  exact (Real.continuous_sqrt.tendsto 2).comp
    (by simpa using hinv_a4.add (tendsto_const_nhds (x := (2 : ℝ))))
private lemma sqrt_one_add_two_mul_pow_four {a : ℝ} (ha : 0 < a) :
    Real.sqrt (1 + 2 * a ^ 4) = a ^ 2 * Real.sqrt ((a ^ 4)⁻¹ + 2) := by
  have hinner : 1 + 2 * a ^ 4 = (a ^ 2) ^ 2 * ((a ^ 4)⁻¹ + 2) := by
    field_simp [pow_ne_zero 4 ha.ne']
  rw [hinner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_pos ha 2).le]

/-- Asymptotic limit as `a ^ 2 → 2`: `phiMaxTwo a → π`. -/
theorem tendsto_phiMaxTwo_two : Tendsto phiMaxTwo (𝓝[>] (Real.sqrt 2)) (𝓝 Real.pi) := by
  have ha2 : Tendsto (fun a : ℝ ↦ a ^ 2) (𝓝[>] (Real.sqrt 2)) (𝓝 2) := by
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      (by fun_prop : ContinuousAt (fun a : ℝ ↦ a ^ 2) (Real.sqrt 2)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hlam : Tendsto kapitzaLambdaTwo (𝓝[>] (Real.sqrt 2)) (𝓝 (-1)) := by
    have hsq2 : Tendsto (fun a : ℝ ↦ (a ^ 2) ^ 2) (𝓝[>] (Real.sqrt 2)) (𝓝 4) := by
      convert ha2.pow 2 using 2; norm_num
    have harg : Tendsto (fun a : ℝ ↦ 1 + 2 * a ^ 4) (𝓝[>] (Real.sqrt 2)) (𝓝 9) := by
      rw [show (fun a : ℝ ↦ 1 + 2 * a ^ 4) = fun a ↦ 1 + 2 * (a ^ 2) ^ 2 by ext a; ring]
      convert (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hsq2) using 2; norm_num
    have hsqrt : Tendsto (fun a : ℝ ↦ Real.sqrt (1 + 2 * a ^ 4)) (𝓝[>] (Real.sqrt 2)) (𝓝 3) := by
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h9]; exact (Real.continuous_sqrt.tendsto 9).comp harg
    have hnum : Tendsto (fun a : ℝ ↦ -1 - Real.sqrt (1 + 2 * a ^ 4))
        (𝓝[>] (Real.sqrt 2)) (𝓝 (-4)) := by
      convert (tendsto_const_nhds (x := (-1 : ℝ))).sub hsqrt using 2; norm_num
    have hden : Tendsto (fun a : ℝ ↦ 2 * a ^ 2) (𝓝[>] (Real.sqrt 2)) (𝓝 4) := by
      convert (tendsto_const_nhds (x := (2 : ℝ))).mul ha2 using 2; norm_num
    rw [show kapitzaLambdaTwo = fun a ↦ (-1 - Real.sqrt (1 + 2 * a ^ 4)) / (2 * a ^ 2) from rfl]
    convert hnum.div hden (by norm_num) using 2; norm_num
  rw [show phiMaxTwo = fun a ↦ Real.arccos (kapitzaLambdaTwo a) from rfl, ← Real.arccos_neg_one]
  exact (Real.continuous_arccos.tendsto (-1)).comp hlam
/-- Asymptotic limit as `a ^ 2 → 2`: `phiMinTwo a → π`. -/
theorem tendsto_phiMinTwo_two : Tendsto phiMinTwo (𝓝[>] (Real.sqrt 2)) (𝓝 Real.pi) := by
  rw [show phiMinTwo = fun a ↦ 2 * Real.pi - phiMaxTwo a from rfl]
  convert (tendsto_const_nhds (x := 2 * Real.pi)).sub tendsto_phiMaxTwo_two using 2; ring
/-- Asymptotic limit as `a → ∞`: `phiMaxTwo a → 3 * π / 4`. -/
theorem tendsto_phiMaxTwo_atTop : Tendsto phiMaxTwo atTop (𝓝 (3 * Real.pi / 4)) := by
  have hinv_a2 : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have heq : (fun a : ℝ ↦ (-(a ^ 2)⁻¹ - Real.sqrt ((a ^ 4)⁻¹ + 2)) / 2) =ᶠ[atTop]
      kapitzaLambdaTwo := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [kapitzaLambdaTwo_def, sqrt_one_add_two_mul_pow_four ha]; field_simp [(pow_pos ha 2).ne']
  have hlam : Tendsto kapitzaLambdaTwo atTop (𝓝 (-(Real.sqrt 2 / 2))) := by
    refine Tendsto.congr' heq ?_
    have hnum : Tendsto (fun a : ℝ ↦ -(a ^ 2)⁻¹ - Real.sqrt ((a ^ 4)⁻¹ + 2)) atTop
        (𝓝 (-Real.sqrt 2)) := by simpa using hinv_a2.neg.sub tendsto_sqrt_inv_quartic_add_two
    simpa [neg_div] using hnum.div_const 2
  rw [← (by rw [Real.arccos_neg, ← Real.cos_pi_div_four,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]; ring :
      Real.arccos (-(Real.sqrt 2 / 2)) = 3 * Real.pi / 4)]
  exact (Real.continuous_arccos.tendsto _).comp hlam
/-- Asymptotic limit as `a → ∞`: `phiMinTwo a → 5 * π / 4`. -/
theorem tendsto_phiMinTwo_atTop : Tendsto phiMinTwo atTop (𝓝 (5 * Real.pi / 4)) := by
  rw [show phiMinTwo = fun a ↦ 2 * Real.pi - phiMaxTwo a from rfl]
  convert (tendsto_const_nhds (x := 2 * Real.pi)).sub tendsto_phiMaxTwo_atTop using 2; ring
/-- Asymptotic limits of `phiMinOne` and `phiMaxOne` as `a → 0⁺` (`→ π/2, 3π/2`) and as
`a → ∞` (`→ π/4, 7π/4`). -/
theorem tendsto_phiOne_limits :
    Tendsto phiMinOne (𝓝[>] 0) (𝓝 (Real.pi / 2)) ∧
    Tendsto phiMaxOne (𝓝[>] 0) (𝓝 (3 * Real.pi / 2)) ∧
    Tendsto phiMinOne atTop (𝓝 (Real.pi / 4)) ∧
    Tendsto phiMaxOne atTop (𝓝 (7 * Real.pi / 4)) := by
  have hlam0 : Tendsto kapitzaLambdaOne (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun a : ℝ ↦ a ^ 2 / (1 + Real.sqrt (1 + 2 * a ^ 4))) =ᶠ[𝓝[>] 0]
        kapitzaLambdaOne := by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      have hpos : 0 < 1 + Real.sqrt (1 + 2 * a ^ 4) := by positivity
      have hsq : Real.sqrt (1 + 2 * a ^ 4) ^ 2 = 1 + 2 * a ^ 4 := Real.sq_sqrt (by positivity)
      rw [kapitzaLambdaOne_def]
      field_simp [pow_ne_zero 2 ha.ne', hpos.ne']; rw [mul_comm (a ^ 4) 2]; linarith
    refine Tendsto.congr' heq ?_
    have ha2 : Tendsto (fun a : ℝ ↦ a ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2 : Continuous (fun a : ℝ ↦ a ^ 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h4 : Tendsto (fun a : ℝ ↦ 1 + 2 * a ^ 4) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun a : ℝ ↦ 1 + 2 * a ^ 4).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hrad : Tendsto (fun a : ℝ ↦ Real.sqrt (1 + 2 * a ^ 4)) (𝓝[>] 0) (𝓝 1) := by
      have hcomp := (Real.continuous_sqrt.tendsto 1).comp h4; rwa [Real.sqrt_one] at hcomp
    have hden : Tendsto (fun a : ℝ ↦ 1 + Real.sqrt (1 + 2 * a ^ 4)) (𝓝[>] 0) (𝓝 2) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).add hrad using 2; norm_num
    convert ha2.div hden (by norm_num) using 2; norm_num
  have hphiMin0 : Tendsto phiMinOne (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    rw [show phiMinOne = fun a ↦ Real.arccos (kapitzaLambdaOne a) from rfl, ← Real.arccos_zero]
    exact (Real.continuous_arccos.tendsto 0).comp hlam0
  have hphiMax0 : Tendsto phiMaxOne (𝓝[>] 0) (𝓝 (3 * Real.pi / 2)) := by
    rw [show phiMaxOne = fun a ↦ 2 * Real.pi - phiMinOne a from rfl]
    convert (tendsto_const_nhds (x := 2 * Real.pi)).sub hphiMin0 using 2; ring
  have hinv_a2 : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have heqTop : (fun a : ℝ ↦ (-(a ^ 2)⁻¹ + Real.sqrt ((a ^ 4)⁻¹ + 2)) / 2) =ᶠ[atTop]
      kapitzaLambdaOne := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [kapitzaLambdaOne_def, sqrt_one_add_two_mul_pow_four ha]; field_simp [(pow_pos ha 2).ne']
  have hlamTop : Tendsto kapitzaLambdaOne atTop (𝓝 (Real.sqrt 2 / 2)) := by
    refine Tendsto.congr' heqTop ?_
    exact (by simpa using hinv_a2.neg.add tendsto_sqrt_inv_quartic_add_two :
      Tendsto (fun a : ℝ ↦ -(a ^ 2)⁻¹ + Real.sqrt ((a ^ 4)⁻¹ + 2)) atTop
        (𝓝 (Real.sqrt 2))).div_const 2
  have hphiMinTop : Tendsto phiMinOne atTop (𝓝 (Real.pi / 4)) := by
    rw [← (by rw [← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] :
        Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4)]
    exact (Real.continuous_arccos.tendsto _).comp hlamTop
  have hphiMaxTop : Tendsto phiMaxOne atTop (𝓝 (7 * Real.pi / 4)) := by
    rw [show phiMaxOne = fun a ↦ 2 * Real.pi - phiMinOne a from rfl]
    convert (tendsto_const_nhds (x := 2 * Real.pi)).sub hphiMinTop using 2; ring
  exact ⟨hphiMin0, hphiMax0, hphiMinTop, hphiMaxTop⟩

end EffectiveForce

/-! ## Section 4.1: Lemma 1 — Inverse Horizontal Forcing -/

section InverseForcing

/-- Explicit inverse horizontal forcing function associated with a trajectory `φ`:
`F(t) = (φ''(t) + sin(φ(t)) + μ φ'(t) + (a ^ 2 / 4) sin(2 φ(t))) / cos(φ(t))`. -/
noncomputable def inverseForcing (a μ : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv (deriv φ) t + Real.sin (φ t) + μ * deriv φ t + (a ^ 2 / 4) * Real.sin (2 * φ t)) /
    Real.cos (φ t)
theorem inverseForcing_def (a μ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    inverseForcing a μ φ t =
      (deriv (deriv φ) t + Real.sin (φ t) + μ * deriv φ t + (a ^ 2 / 4) * Real.sin (2 * φ t)) /
        Real.cos (φ t) := rfl

/-- **Lemma 1** (Section 4.1): for any `a, μ : ℝ` and any `C²`, `2π`-periodic, strictly
non-falling function `φ : ℝ → ℝ`, there exists a unique `2π`-periodic function `F : ℝ → ℝ`
(namely `inverseForcing a μ φ`) such that `t ↦ (φ t, deriv φ t)` is a `2π`-periodic solution of
the averaged system `\eqref{eq3}` (`ODE.IsNonautPeriodicODESol (2 * π) (averagedField a μ F)`). -/
theorem existsUnique_periodic_forcing_of_strictNonFalling (a μ : ℝ) {φ : ℝ → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    (hφ_nf : IsStrictNonFalling φ) :
    ∃! F : ℝ → ℝ, Function.Periodic F (2 * Real.pi) ∧
      ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F)
        (fun t ↦ (φ t, deriv φ t)) := by
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  have hdφ_diff : Differentiable ℝ (deriv φ) := hφ_c2.differentiable_deriv_two
  have hdφ_per : Function.Periodic (deriv φ) (2 * Real.pi) := hφ_per.deriv
  have hddφ_per : Function.Periodic (deriv (deriv φ)) (2 * Real.pi) := hdφ_per.deriv
  have hcos_ne : ∀ t, Real.cos (φ t) ≠ 0 := fun t ↦ (hφ_nf.cos_neg t).ne
  refine ⟨inverseForcing a μ φ, ⟨fun t ↦ ?_, ⟨fun t ↦ Prod.ext (hφ_per t) (hdφ_per t),
    fun t ↦ ?_⟩⟩, ?_⟩
  · simp only [inverseForcing_def, hφ_per t, hdφ_per t, hddφ_per t]
  · refine (hφ_diff t).hasDerivAt.prodMk ((hdφ_diff t).hasDerivAt.congr_deriv ?_)
    simp only [averagedField_apply, inverseForcing_def, div_mul_cancel₀ _ (hcos_ne t)]; ring
  · rintro F ⟨_, hsol⟩; ext t
    have heq := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol.2 t)).unique
      (hdφ_diff t).hasDerivAt
    simp only [averagedField_apply, ContinuousLinearMap.coe_snd'] at heq
    rw [inverseForcing_def]; field_simp [hcos_ne t]; linear_combination 4 * heq

/-- Real analyticity of `inverseForcing a μ φ` whenever `φ` is real analytic and strictly
non-falling. -/
theorem analyticOnNhd_inverseForcing (a μ : ℝ) {φ : ℝ → ℝ}
    (hφ_an : AnalyticOnNhd ℝ φ univ) (hφ_nf : IsStrictNonFalling φ) :
    AnalyticOnNhd ℝ (inverseForcing a μ φ) univ := by
  have hsinφ : AnalyticOnNhd ℝ (fun t ↦ Real.sin (φ t)) univ :=
    fun t ht ↦ Real.analyticAt_sin.comp (hφ_an t ht)
  have hsin2φ : AnalyticOnNhd ℝ (fun t ↦ Real.sin (2 * φ t)) univ :=
    fun t ht ↦ Real.analyticAt_sin.comp (analyticAt_const.mul (hφ_an t ht))
  have hcosφ : AnalyticOnNhd ℝ (fun t ↦ Real.cos (φ t)) univ :=
    fun t ht ↦ Real.analyticAt_cos.comp (hφ_an t ht)
  exact ((((hφ_an.deriv.deriv.add hsinφ).add (analyticOnNhd_const.mul hφ_an.deriv)).add
    (analyticOnNhd_const.mul hsin2φ))).div hcosφ fun t _ ↦ (hφ_nf.cos_neg t).ne

/-- Polekhin's one-parameter cosine trajectory family `φ_A(t) = π - A * cos t`. -/
noncomputable def polekhinCosineSol (A t : ℝ) : ℝ := Real.pi - A * Real.cos t
theorem polekhinCosineSol_def (A t : ℝ) : polekhinCosineSol A t = Real.pi - A * Real.cos t := rfl
@[simp, grind =]
theorem polekhinCosineSol_apply (A t : ℝ) : polekhinCosineSol A t = Real.pi - A * Real.cos t := rfl
/-- For every amplitude `A ∈ [0, π / 2)` (including Polekhin's benchmark `A = π / 4`),
`polekhinCosineSol A` is real analytic, `2π`-periodic, and strictly non-falling, and therefore
realizes a unique `2π`-periodic forcing `F = inverseForcing a μ (polekhinCosineSol A)` in
`\eqref{eq3}`. -/
theorem existsUnique_periodic_forcing_polekhinCosineSol (a μ : ℝ) {A : ℝ}
    (hA : A ∈ Ico 0 (Real.pi / 2)) :
    AnalyticOnNhd ℝ (inverseForcing a μ (polekhinCosineSol A)) univ ∧
    ∃! F : ℝ → ℝ, Function.Periodic F (2 * Real.pi) ∧
      ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F)
        (fun t ↦ (polekhinCosineSol A t, deriv (polekhinCosineSol A) t)) := by
  have hφ_an : AnalyticOnNhd ℝ (polekhinCosineSol A) univ := by
    rw [show polekhinCosineSol A = fun t ↦ Real.pi - A * Real.cos t from rfl]
    exact analyticOnNhd_const.sub (analyticOnNhd_const.mul Real.analyticOnNhd_cos)
  have hφ_per : Function.Periodic (polekhinCosineSol A) (2 * Real.pi) := fun t ↦ by
    simp only [polekhinCosineSol_apply, Real.cos_add_two_pi]
  have hφ_nf : IsStrictNonFalling (polekhinCosineSol A) := fun t ↦ by
    have hbound1 : A * Real.cos t ≤ A := mul_le_of_le_one_right hA.1 (Real.cos_le_one t)
    have hbound2 : -A ≤ A * Real.cos t := by nlinarith [hA.1, Real.neg_one_le_cos t]
    rw [polekhinCosineSol_apply]; exact ⟨by linarith [hA.2], by linarith [hA.2]⟩
  exact ⟨analyticOnNhd_inverseForcing a μ hφ_an hφ_nf,
    existsUnique_periodic_forcing_of_strictNonFalling a μ
      (hφ_an.contDiff.of_le le_top) hφ_per hφ_nf⟩

end InverseForcing

/-! ## Section 4.2: Lemma 2 — A Priori Momentum Rectangle -/

section MomentumRectangle
/-- A priori momentum bound `P = (1 + a ^ 2 / 4 + max |F|) / μ` from Lemma 2. -/
noncomputable def averagedMomentumBound (a μ : ℝ) (F : ℝ → ℝ) : ℝ :=
  (1 + a ^ 2 / 4 + sSup (Set.range (fun t ↦ |F t|))) / μ
theorem averagedMomentumBound_def (a μ : ℝ) (F : ℝ → ℝ) :
    averagedMomentumBound a μ F =
      (1 + a ^ 2 / 4 + sSup (Set.range (fun t ↦ |F t|))) / μ := rfl
private lemma periodic_shift_mem_Icc (t : ℝ) :
    t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))
  have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
  exact ⟨by linarith, by linarith⟩
private lemma abs_le_sSup_range_of_periodic {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_per : Function.Periodic F (2 * Real.pi)) (t : ℝ) :
    |F t| ≤ sSup (Set.range (fun s ↦ |F s|)) := by
  have hIcc : BddAbove ((fun s ↦ |F s|) '' Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.bddAbove_image hF_cont.abs.continuousOn
  have hrange_eq : Set.range (fun s ↦ |F s|) = (fun s ↦ |F s|) '' Icc 0 (2 * Real.pi) := by
    refine Subset.antisymm ?_ (image_subset_range _ _); rintro _ ⟨s, rfl⟩
    exact ⟨_, periodic_shift_mem_Icc s, by
      dsimp only; rw [hF_per.sub_int_mul_eq (x := s) ⌊s / (2 * Real.pi)⌋]⟩
  rw [hrange_eq]; exact le_csSup hIcc (hrange_eq ▸ ⟨t, rfl⟩)
/-- **Lemma 2** (Section 4.2): for `0 < μ` and any continuous `2π`-periodic horizontal force
`F : ℝ → ℝ`, every `2π`-periodic non-falling solution `z(t) = (φ(t), p(t))` of the averaged
system `\eqref{eq3}` stays inside the compact rectangle
`[π / 2, 3 * π / 2] × [-averagedMomentumBound a μ F, averagedMomentumBound a μ F]` for all `t`. -/
theorem mem_Icc_averagedMomentumBound_of_periodic_nonFalling {a μ : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_per : Function.Periodic F (2 * Real.pi))
    {z : ℝ → ℝ × ℝ}
    (hz_sol : ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) z)
    (hz_nf : IsNonFalling (fun t ↦ (z t).1)) :
    ∀ t : ℝ, (z t).1 ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) ∧
      (z t).2 ∈ Icc (-averagedMomentumBound a μ F) (averagedMomentumBound a μ F) := by
  let p : ℝ → ℝ := fun t ↦ (z t).2
  have hp_cont : Continuous p := continuous_snd.comp hz_sol.continuous
  have hp_per : Function.Periodic p (2 * Real.pi) := fun t ↦ by dsimp only [p]; rw [hz_sol.1 t]
  have hp_deriv : ∀ t : ℝ, HasDerivAt p
      (-Real.sin (z t).1 - μ * p t - (a ^ 2 / 4) * Real.sin (2 * (z t).1) +
        F t * Real.cos (z t).1) t := fun t ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz_sol.2 t)
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨tMax, _, htMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr h2pi.le) (hp_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  obtain ⟨tMin, _, htMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr h2pi.le) (hp_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  have hp_global_max : ∀ t : ℝ, p t ≤ p tMax := fun t ↦ by
    have hle : p (t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) ≤ p tMax :=
      htMax (periodic_shift_mem_Icc t)
    rwa [hp_per.sub_int_mul_eq ⌊t / (2 * Real.pi)⌋] at hle
  have hp_global_min : ∀ t : ℝ, p tMin ≤ p t := fun t ↦ by
    have hle : p tMin ≤ p (t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) :=
      htMin (periodic_shift_mem_Icc t)
    rwa [hp_per.sub_int_mul_eq ⌊t / (2 * Real.pi)⌋] at hle
  have hmax_deriv : deriv p tMax = 0 :=
    ((isMaxOn_univ_iff.mpr hp_global_max).isLocalMax Filter.univ_mem).deriv_eq_zero
  have hmin_deriv : deriv p tMin = 0 :=
    ((isMinOn_univ_iff.mpr hp_global_min).isLocalMin Filter.univ_mem).deriv_eq_zero
  have hmax_eq : μ * p tMax = -Real.sin (z tMax).1 - (a ^ 2 / 4) * Real.sin (2 * (z tMax).1) +
      F tMax * Real.cos (z tMax).1 := by
    have h := (hp_deriv tMax).deriv; rw [hmax_deriv] at h; linarith
  have hmin_eq : μ * p tMin = -Real.sin (z tMin).1 - (a ^ 2 / 4) * Real.sin (2 * (z tMin).1) +
      F tMin * Real.cos (z tMin).1 := by
    have h := (hp_deriv tMin).deriv; rw [hmin_deriv] at h; linarith
  have hrhs_bound : ∀ t : ℝ,
      |-Real.sin (z t).1 - (a ^ 2 / 4) * Real.sin (2 * (z t).1) + F t * Real.cos (z t).1| ≤
        1 + a ^ 2 / 4 + sSup (Set.range (fun s ↦ |F s|)) := fun t ↦ by
    have h1 : |-Real.sin (z t).1| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one _
    have h2 : |(a ^ 2 / 4) * Real.sin (2 * (z t).1)| ≤ a ^ 2 / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h3 : |F t * Real.cos (z t).1| ≤ sSup (Set.range (fun s ↦ |F s|)) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (abs_le_sSup_range_of_periodic hF_cont hF_per t)
    linarith [abs_sub (-Real.sin (z t).1) ((a ^ 2 / 4) * Real.sin (2 * (z t).1)),
      abs_add_le (-Real.sin (z t).1 - (a ^ 2 / 4) * Real.sin (2 * (z t).1))
        (F t * Real.cos (z t).1)]
  have hP_max : p tMax ≤ averagedMomentumBound a μ F :=
    (averagedMomentumBound_def a μ F).symm ▸ (le_div_iff₀ hμ).mpr
      (mul_comm (p tMax) μ ▸ (le_abs_self _).trans (hmax_eq ▸ hrhs_bound tMax))
  have hP_min : -averagedMomentumBound a μ F ≤ p tMin := by
    rw [averagedMomentumBound_def, neg_le, le_div_iff₀ hμ, mul_comm, mul_neg]
    exact (neg_le_abs _).trans (hmin_eq ▸ hrhs_bound tMin)
  exact fun t ↦ ⟨hz_nf t, ⟨hP_min.trans (hp_global_min t), (hp_global_max t).trans hP_max⟩⟩
end MomentumRectangle
end Papers.arxiv_2205_12057
