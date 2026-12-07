module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06296.DeformationMap
public import Papers.arxiv_2209_06296.ModMaxHamiltonian
public import Papers.arxiv_2209_06296.ModMaxLagrangian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Action Flow, Energy Transfer, Hannay Angle, Covariant Derivative, and Non-Vacuity

This module formalizes the remaining dynamical and geometric properties of `arXiv:2209.06296v2`
under standard Lean axioms: the integral action $\sqrt{T\overline{T}}$ flow (Section 2.1,
`2209.06296v2.tex:185`), the slow-envelope energy-transfer beat mechanism and quarter-period swap
(Section 7.1), the Hannay holonomy angle and covariant oscillator derivative (Section 7.2), and
joint
intended-domain non-vacuity theorems witnessing the numerical parameter regimes of Figures 1 and 2
as well as the 3D/4D ModMax symmetry theorems.

## Main declarations

* `Papers.arxiv_2209_06296.deformedAction`, `hasDerivAt_deformedAction_gamma`,
  `hasDerivAt_deformedAction_gamma_of_continuous`, `hasDerivAt_deformedAction_lagrangianSol`:
  the integral action $S_{NL}(\gamma)$ and $\partial_\gamma S_{NL} = \int dt\, O^\gamma$.
* `Papers.arxiv_2209_06296.energyTransferAlpha`, `energyTransferBeta`,
  `energyTransferEnvelopeSq`, `lagrangianSolQ_eq_energyTransfer`,
  `energyTransfer_quadrature_sum`, `energyTransfer_component_envelope`,
  `energyTransfer_swap`: slow-envelope beat amplitudes and exact energy exchange.
* `Papers.arxiv_2209_06296.hannayAngle`, `hannayAngle_lagrangianMomentum`,
  `hannayAngle_hamiltonianSol`: Hannay phase shift $2\pi(1 + B/A) = 2\pi(1 - C_2)$ and
  conservation along trajectories.
* `Papers.arxiv_2209_06296.covDerivVec`, `covDerivCurve`,
  `deformedLagrangian_eq_covDerivVec`, `covDeriv_twice_lagrangianSolQ`: covariant derivative
  rewriting $L = \frac{1}{2} C_1 \|Dq\|^2 - \frac{1}{2 C_1} \|q\|^2$ and
  $D^2 q = -(C_1^2)^{-1} q$.
* `Papers.arxiv_2209_06296.figure1_joint_nonvacuity`, `figure2_joint_nonvacuity`,
  `modMax3D_and_4D_joint_nonvacuity`: joint intended-domain non-vacuity checks.

## Source correspondence

* Section 2.1 (`2209.06296v2.tex:184-187`): integral action flow $dS_{NL}/d\gamma = \int dt\,
  O^\gamma$.
* Section 7.1 (`2209.06296v2.tex:777-805`): slow-envelope vectors $(\alpha, \beta)$ and energy
  transfer between the two coupled oscillators.
* Section 7.2 (`2209.06296v2.tex:807-828`): Hannay angle $\Theta_H$ and covariant derivative.
* Introduction Figure 1 (`2209.06296v2.tex:69`) and Section 7.1 Figure 2 (`2209.06296v2.tex:803`):
  concrete initial-data regimes verified jointly non-vacuous.

## Formalization notes

* In `2209.06296v2.tex:818`, $\Theta_H$ is printed with a minus sign on the $\sinh\gamma$ term;
  from $C_2 = -B / A$, the exact formula has $+ \rho
  \sinh\gamma / \sqrt{\sigma^2 - \rho^2}$.
* In `2209.06296v2.tex:822, 826`, eq. (822) prints $q^j$ for the differentiated vector $v^j$ and
  eq. (826) omits a factor $\frac{1}{2}$ in $L$; the repaired identity
  $L = \frac{1}{2} C_1 \|Dq\|^2 - \frac{1}{2 C_1} \|q\|^2$ is proved here (counterexamples in
  `Papers/arxiv_2209_06296/Errata.lean`).
-/

public section

namespace Papers.arxiv_2209_06296

open scoped ContDiff RealInnerProductSpace

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 2.1: Integral action $\sqrt{T\overline{T}}$ flow -/

/-- The deformed action functional $S_{NL}(\gamma) = \int_a^b L(\gamma, q(t), v(t))\, dt$ along a
trajectory pair `(q, v)`. -/
noncomputable def deformedAction (γ a b : ℝ) (q v : ℝ → Vec2) : ℝ :=
  ∫ t in a..b, deformedLagrangian γ (q t) (v t)

theorem deformedAction_def :
    deformedAction = fun γ a b q v ↦ ∫ t in a..b, deformedLagrangian γ (q t) (v t) := (rfl)

@[simp] theorem deformedAction_apply (γ a b : ℝ) (q v : ℝ → Vec2) :
    deformedAction γ a b q v = ∫ t in a..b, deformedLagrangian γ (q t) (v t) := (rfl)

/-- Integral $\sqrt{T\overline{T}}$ action flow equation
$\frac{dS_{NL}}{d\gamma} = \int_a^b O^\gamma(q(t), v(t))\, dt$ (`2209.06296v2.tex:185`). -/
theorem hasDerivAt_deformedAction_gamma (γ a b : ℝ) {q v : ℝ → Vec2}
    (hL₀ : IntervalIntegrable (fun t ↦ lagrangian0 (q t) (v t)) MeasureTheory.volume a b)
    (hΔ : IntervalIntegrable (fun t ↦ Real.sqrt (energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2))
      MeasureTheory.volume a b) :
    HasDerivAt (fun g ↦ deformedAction g a b q v)
      (∫ t in a..b, lagrangianFlowOp γ (q t) (v t)) γ := by
  let iL := ∫ t in a..b, lagrangian0 (q t) (v t)
  let iΔ := ∫ t in a..b, Real.sqrt (energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2)
  have hact (g : ℝ) : deformedAction g a b q v = Real.cosh g * iL + Real.sinh g * iΔ := by
    rw [deformedAction_apply]
    simp only [deformedLagrangian_apply]
    rw [intervalIntegral.integral_add (hL₀.mul_const _) (hΔ.const_mul _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      mul_comm (Real.cosh g) iL]
  have hflow : ∫ t in a..b, lagrangianFlowOp γ (q t) (v t) =
      Real.sinh γ * iL + Real.cosh γ * iΔ := by
    simp only [lagrangianFlowOp_apply]
    rw [intervalIntegral.integral_add (hL₀.mul_const _) (hΔ.const_mul _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      mul_comm (Real.sinh γ) iL]
  rw [funext hact, hflow]
  exact (((Real.hasDerivAt_cosh γ).mul_const iL).add
    ((Real.hasDerivAt_sinh γ).mul_const iΔ)).congr_deriv (by ring)

/-- Action flow equation for any continuous curve pair `(q, v)`. -/
theorem hasDerivAt_deformedAction_gamma_of_continuous (γ a b : ℝ) {q v : ℝ → Vec2}
    (hq : Continuous q) (hv : Continuous v) :
    HasDerivAt (fun g ↦ deformedAction g a b q v)
      (∫ t in a..b, lagrangianFlowOp γ (q t) (v t)) γ := by
  have hL₀ : Continuous fun t ↦ lagrangian0 (q t) (v t) := by
    simp only [lagrangian0_def]
    exact continuous_const.mul ((hv.norm.pow 2).sub (hq.norm.pow 2))
  have hE₀ : Continuous fun t ↦ energy0 (q t) (v t) := by
    simp only [energy0_def]
    exact continuous_const.mul ((hv.norm.pow 2).add (hq.norm.pow 2))
  have hJ₀ : Continuous fun t ↦ angMom0 (q t) (v t) := by
    simp only [angMom0_def]
    exact hv.inner (rot90.continuous.comp hq)
  have hΔ : Continuous fun t ↦ Real.sqrt (energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2) :=
    ((hE₀.pow 2).sub (hJ₀.pow 2)).sqrt
  exact hasDerivAt_deformedAction_gamma γ a b (hL₀.intervalIntegrable a b)
    (hΔ.intervalIntegrable a b)

private theorem continuous_lagrangianSolV (γ : ℝ) (q₀ v₀ : Vec2) :
    Continuous (lagrangianSolV γ q₀ v₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_lagrangianSolV γ q₀ v₀ t).continuousAt

/-- Action flow equation evaluated along the exact nonlinear Euler–Lagrange trajectory
`(lagrangianSolQ γ q₀ v₀, lagrangianSolV γ q₀ v₀)`. -/
theorem hasDerivAt_deformedAction_lagrangianSol (γ₀ γ a b : ℝ) (q₀ v₀ : Vec2) :
    HasDerivAt (fun g ↦ deformedAction g a b (lagrangianSolQ γ₀ q₀ v₀) (lagrangianSolV γ₀ q₀ v₀))
      (∫ t in a..b, lagrangianFlowOp γ (lagrangianSolQ γ₀ q₀ v₀ t) (lagrangianSolV γ₀ q₀ v₀ t))
      γ :=
  hasDerivAt_deformedAction_gamma_of_continuous γ a b
    (contDiff_lagrangianSolQ γ₀ q₀ v₀).continuous (continuous_lagrangianSolV γ₀ q₀ v₀)

/-! ### Section 7.1: Energy transfer and slow-envelope modulation -/

/-- Slowly varying cosine-envelope vector $\alpha(t)$ in `2209.06296v2.tex:785`. -/
noncomputable def energyTransferAlpha (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) : Vec2 :=
  Real.cos (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • q₀ -
    Real.sin (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • rot90 q₀

theorem energyTransferAlpha_def :
    energyTransferAlpha = fun γ q₀ v₀ t ↦
      Real.cos (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • q₀ -
        Real.sin (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • rot90 q₀ := (rfl)

@[simp] theorem energyTransferAlpha_apply (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    energyTransferAlpha γ q₀ v₀ t =
      Real.cos (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • q₀ -
        Real.sin (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • rot90 q₀ := (rfl)

/-- Slowly varying sine-envelope vector $\beta(t)$ in `2209.06296v2.tex:789`. -/
noncomputable def energyTransferBeta (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) : Vec2 :=
  let p₀ := lagrangianMomentum γ q₀ v₀
  Real.cos (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • p₀ -
    Real.sin (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • rot90 p₀

theorem energyTransferBeta_def :
    energyTransferBeta = fun γ q₀ v₀ t ↦
      let p₀ := lagrangianMomentum γ q₀ v₀
      Real.cos (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • p₀ -
        Real.sin (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • rot90 p₀ := (rfl)

@[simp] theorem energyTransferBeta_apply (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    energyTransferBeta γ q₀ v₀ t =
      Real.cos (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • lagrangianMomentum γ q₀ v₀ -
        Real.sin (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • rot90 (lagrangianMomentum γ q₀ v₀) :=
  (rfl)

/-- Decomposition $q(t) = \cos(t / C_1)\,\alpha(t) + \sin(t / C_1)\,\beta(t)$
(`2209.06296v2.tex:793`). -/
theorem lagrangianSolQ_eq_energyTransfer (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    lagrangianSolQ γ q₀ v₀ t =
      Real.cos (t / coeffC1 γ q₀ v₀) • energyTransferAlpha γ q₀ v₀ t +
        Real.sin (t / coeffC1 γ q₀ v₀) • energyTransferBeta γ q₀ v₀ t := by
  rw [lagrangianSolQ_apply, energyTransferAlpha_apply, energyTransferBeta_apply]

private theorem norm_sq_planarRot (θ : ℝ) (u : Vec2) :
    ‖Real.cos θ • u - Real.sin θ • rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, norm_rot90, inner_smul_left, inner_smul_right,
    inner_rot90_self]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, RCLike.conj_to_real, mul_zero, sub_zero]
  linear_combination ‖u‖ ^ 2 * Real.cos_sq_add_sin_sq θ

theorem norm_sq_energyTransferAlpha (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    ‖energyTransferAlpha γ q₀ v₀ t‖ ^ 2 = ‖q₀‖ ^ 2 :=
  norm_sq_planarRot _ q₀

theorem norm_sq_energyTransferBeta (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    ‖energyTransferBeta γ q₀ v₀ t‖ ^ 2 = ‖lagrangianMomentum γ q₀ v₀‖ ^ 2 :=
  norm_sq_planarRot _ (lagrangianMomentum γ q₀ v₀)

/-- Instantaneous squared envelope amplitude $A_i(t) = (\alpha^i(t))^2 + (\beta^i(t))^2$ of the
$i$-th oscillator coordinate. -/
noncomputable def energyTransferEnvelopeSq (γ : ℝ) (q₀ v₀ : Vec2) (i : Fin 2) (t : ℝ) : ℝ :=
  energyTransferAlpha γ q₀ v₀ t i ^ 2 + energyTransferBeta γ q₀ v₀ t i ^ 2

theorem energyTransferEnvelopeSq_def :
    energyTransferEnvelopeSq = fun γ q₀ v₀ i t ↦
      energyTransferAlpha γ q₀ v₀ t i ^ 2 + energyTransferBeta γ q₀ v₀ t i ^ 2 := (rfl)

@[simp] theorem energyTransferEnvelopeSq_apply (γ : ℝ) (q₀ v₀ : Vec2) (i : Fin 2) (t : ℝ) :
    energyTransferEnvelopeSq γ q₀ v₀ i t =
      energyTransferAlpha γ q₀ v₀ t i ^ 2 + energyTransferBeta γ q₀ v₀ t i ^ 2 := (rfl)

/-- Conservation of total squared envelope $A_0(t) + A_1(t) = \|q_0\|^2 + \|p_0\|^2$ across the
two coupled oscillators. -/
theorem energyTransfer_quadrature_sum (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    energyTransferEnvelopeSq γ q₀ v₀ 0 t + energyTransferEnvelopeSq γ q₀ v₀ 1 t =
      ‖q₀‖ ^ 2 + ‖lagrangianMomentum γ q₀ v₀‖ ^ 2 := by
  rw [energyTransferEnvelopeSq_apply, energyTransferEnvelopeSq_apply,
    ← norm_sq_energyTransferAlpha γ q₀ v₀ t, ← norm_sq_energyTransferBeta γ q₀ v₀ t,
    norm_sq_eq_two, norm_sq_eq_two]
  ring

/-- Exact anti-phase modulation of the component envelopes $A_0(t)$ and $A_1(t)$ at beat frequency
$2 C_2 / C_1$. -/
theorem energyTransfer_component_envelope (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    let p₀ := lagrangianMomentum γ q₀ v₀
    let θ := 2 * (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t)
    let M := (1 / 2 : ℝ) * (‖q₀‖ ^ 2 + ‖p₀‖ ^ 2)
    let Δc := (1 / 2 : ℝ) * ((q₀ 0 ^ 2 - q₀ 1 ^ 2) + (p₀ 0 ^ 2 - p₀ 1 ^ 2))
    let Δs := -(q₀ 0 * q₀ 1 + p₀ 0 * p₀ 1)
    energyTransferEnvelopeSq γ q₀ v₀ 0 t = M + (Δc * Real.cos θ + Δs * Real.sin θ) ∧
      energyTransferEnvelopeSq γ q₀ v₀ 1 t = M - (Δc * Real.cos θ + Δs * Real.sin θ) := by
  intro p₀ θ M Δc Δs
  set φ := coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t
  have hcos2 : Real.cos θ = Real.cos φ ^ 2 - Real.sin φ ^ 2 := by
    dsimp only [θ]; rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq φ]; ring
  have hsin2 : Real.sin θ = 2 * Real.sin φ * Real.cos φ := by
    dsimp only [θ]; exact Real.sin_two_mul φ
  have hM : M = (1 / 2 : ℝ) * (q₀ 0 ^ 2 + q₀ 1 ^ 2 + (p₀ 0 ^ 2 + p₀ 1 ^ 2)) := by
    dsimp only [M]; rw [norm_sq_eq_two, norm_sq_eq_two]
  constructor
  · simp only [energyTransferEnvelopeSq_apply, energyTransferAlpha_apply, energyTransferBeta_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero]
    change (Real.cos φ * q₀ 0 - Real.sin φ * q₀ 1) ^ 2 +
        (Real.cos φ * p₀ 0 - Real.sin φ * p₀ 1) ^ 2 = M + (Δc * Real.cos θ + Δs * Real.sin θ)
    rw [hcos2, hsin2, hM]
    dsimp only [Δc, Δs]
    linear_combination
      (1 / 2 : ℝ) * (q₀ 0 ^ 2 + q₀ 1 ^ 2 + p₀ 0 ^ 2 + p₀ 1 ^ 2) * Real.cos_sq_add_sin_sq φ
  · simp only [energyTransferEnvelopeSq_apply, energyTransferAlpha_apply, energyTransferBeta_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_one]
    change (Real.cos φ * q₀ 1 - Real.sin φ * -q₀ 0) ^ 2 +
        (Real.cos φ * p₀ 1 - Real.sin φ * -p₀ 0) ^ 2 = M - (Δc * Real.cos θ + Δs * Real.sin θ)
    rw [hcos2, hsin2, hM]
    dsimp only [Δc, Δs]
    linear_combination
      (1 / 2 : ℝ) * (q₀ 0 ^ 2 + q₀ 1 ^ 2 + p₀ 0 ^ 2 + p₀ 1 ^ 2) * Real.cos_sq_add_sin_sq φ

/-- Exact quarter-beat energy swap between the two oscillator coordinates after time shift
$\tau = \frac{\pi C_1}{2 C_2}$ (`2209.06296v2.tex:779-795`). -/
theorem energyTransfer_swap (γ : ℝ) {q₀ v₀ : Vec2}
    (hc1 : coeffC1 γ q₀ v₀ ≠ 0) (hc2 : coeffC2 γ q₀ v₀ ≠ 0) (t : ℝ) :
    let τ := Real.pi * coeffC1 γ q₀ v₀ / (2 * coeffC2 γ q₀ v₀)
    energyTransferEnvelopeSq γ q₀ v₀ 0 (t + τ) = energyTransferEnvelopeSq γ q₀ v₀ 1 t ∧
      energyTransferEnvelopeSq γ q₀ v₀ 1 (t + τ) = energyTransferEnvelopeSq γ q₀ v₀ 0 t := by
  intro τ
  have h1 := energyTransfer_component_envelope γ q₀ v₀ t
  have h2 := energyTransfer_component_envelope γ q₀ v₀ (t + τ)
  dsimp only at h1 h2
  have harg : 2 * (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * (t + τ)) =
      2 * (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) + Real.pi := by
    dsimp only [τ]; field_simp [hc1, hc2]
  rw [harg, Real.cos_add_pi, Real.sin_add_pi] at h2
  exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩

/-! ### Section 7.2: Hannay angle and covariant derivative -/

/-- Hannay holonomy angle $\Theta_H = 2\pi(1 + B / A)$ (`2209.06296v2.tex:813`). -/
noncomputable def hannayAngle (γ : ℝ) (q p : Vec2) : ℝ :=
  2 * Real.pi * (1 + freqB γ q p / freqA γ q p)

theorem hannayAngle_def :
    hannayAngle = fun γ q p ↦ 2 * Real.pi * (1 + freqB γ q p / freqA γ q p) := (rfl)

@[simp] theorem hannayAngle_apply (γ : ℝ) (q p : Vec2) :
    hannayAngle γ q p = 2 * Real.pi * (1 + freqB γ q p / freqA γ q p) := (rfl)

/-- Shift form $\Theta_H = 2\pi + B t'$ with period $t' = 2\pi / A$ (`2209.06296v2.tex:813`). -/
theorem hannayAngle_eq_add_period (γ : ℝ) {q p : Vec2} (hA : freqA γ q p ≠ 0) :
    hannayAngle γ q p = 2 * Real.pi + freqB γ q p * (2 * Real.pi / freqA γ q p) := by
  rw [hannayAngle_apply]; field_simp [hA]

/-- At $\gamma = 0$, the two oscillators are in phase: $\Theta_H = 2\pi$
(`2209.06296v2.tex:820`). -/
theorem hannayAngle_zero (q p : Vec2) : hannayAngle 0 q p = 2 * Real.pi := by
  simp [hannayAngle_apply, freqA_apply, freqB_apply]

/-- Repaired configuration-space Hannay angle formula (`2209.06296v2.tex:818`):
$\Theta_H = 2\pi(1 - C_2) = 2\pi\left(1 + \frac{\rho\sinh\gamma}{\sqrt{\sigma^2 - \rho^2}}\right)$.
-/
theorem hannayAngle_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    hannayAngle γ q (lagrangianMomentum γ q v) = 2 * Real.pi * (1 - coeffC2 γ q v) ∧
      hannayAngle γ q (lagrangianMomentum γ q v) =
        2 * Real.pi * (1 + angMom0 q v * Real.sinh γ /
          Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) := by
  have hBdivA : freqB γ q (lagrangianMomentum γ q v) / freqA γ q (lagrangianMomentum γ q v) =
      -coeffC2 γ q v := by
    rw [freqB_lagrangianMomentum γ hpos hc1, freqA_lagrangianMomentum γ hpos hc1]
    field_simp [ne_of_gt hc1]
  have h1 : hannayAngle γ q (lagrangianMomentum γ q v) = 2 * Real.pi * (1 - coeffC2 γ q v) := by
    rw [hannayAngle_apply, hBdivA, sub_eq_add_neg]
  refine ⟨h1, ?_⟩
  rw [h1, coeffC2_apply, sub_neg_eq_add]

/-- Conservation of the Hannay angle along `(hamiltonianSolQ, hamiltonianSolP)`. -/
theorem hannayAngle_hamiltonianSol (γ : ℝ) (q₀ p₀ : Vec2) (t : ℝ) :
    hannayAngle γ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) =
      hannayAngle γ q₀ p₀ := by
  rw [hannayAngle_apply, hannayAngle_apply, freqA_hamiltonianSol, freqB_hamiltonianSol]

/-- Algebraic covariant velocity operator $D_q v = v + \frac{C_2}{C_1} J_2 q$. -/
noncomputable def covDerivVec (C₁ C₂ : ℝ) (q v : Vec2) : Vec2 := v + (C₂ / C₁) • rot90 q

theorem covDerivVec_def :
    covDerivVec = fun C₁ C₂ q v ↦ v + (C₂ / C₁) • rot90 q := (rfl)

@[simp] theorem covDerivVec_apply (C₁ C₂ : ℝ) (q v : Vec2) :
    covDerivVec C₁ C₂ q v = v + (C₂ / C₁) • rot90 q := (rfl)

/-- Covariant time derivative $(D u)(t) = \dot{u}(t) + \frac{C_2}{C_1} J_2 u(t)$
(`2209.06296v2.tex:822`, with the connection acting on the differentiated vector $u$). -/
noncomputable def covDerivCurve (C₁ C₂ : ℝ) (u : ℝ → Vec2) (t : ℝ) : Vec2 :=
  deriv u t + (C₂ / C₁) • rot90 (u t)

theorem covDerivCurve_def :
    covDerivCurve = fun C₁ C₂ u t ↦ deriv u t + (C₂ / C₁) • rot90 (u t) := (rfl)

@[simp] theorem covDerivCurve_apply (C₁ C₂ : ℝ) (u : ℝ → Vec2) (t : ℝ) :
    covDerivCurve C₁ C₂ u t = deriv u t + (C₂ / C₁) • rot90 (u t) := (rfl)

theorem covDerivCurve_lagrangianSolQ (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    covDerivCurve (coeffC1 γ q₀ v₀) (coeffC2 γ q₀ v₀) (lagrangianSolQ γ q₀ v₀) t =
      covDerivVec (coeffC1 γ q₀ v₀) (coeffC2 γ q₀ v₀)
        (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) := by
  rw [covDerivCurve_apply, covDerivVec_apply, (hasDerivAt_lagrangianSolQ γ q₀ v₀ t).deriv]

/-- Repaired covariant-derivative formula for `deformedLagrangian` (`2209.06296v2.tex:826`):
$L = \frac{1}{2} C_1 \|D q\|^2 - \frac{1}{2 C_1} \|q\|^2$. -/
theorem deformedLagrangian_eq_covDerivVec (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    deformedLagrangian γ q v =
      (1 / 2 : ℝ) * coeffC1 γ q v * ‖covDerivVec (coeffC1 γ q v) (coeffC2 γ q v) q v‖ ^ 2 -
        (1 / (2 * coeffC1 γ q v)) * ‖q‖ ^ 2 := by
  rw [deformedLagrangian_eq_coeffC1_quad γ hpos hc1, covDerivVec_apply, norm_add_sq_real,
    norm_smul, norm_rot90, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
    ← angMom0_apply]
  field_simp [hc1]; ring

/-- Second covariant derivative equation $D^2 q(t) = -(C_1^2)^{-1} q(t)$ along the exact
nonlinear Euler–Lagrange solution `lagrangianSolQ`. -/
theorem covDeriv_twice_lagrangianSolQ (γ : ℝ) {q₀ v₀ : Vec2}
    (hc1 : coeffC1 γ q₀ v₀ ≠ 0) (t : ℝ) :
    covDerivCurve (coeffC1 γ q₀ v₀) (coeffC2 γ q₀ v₀)
        (covDerivCurve (coeffC1 γ q₀ v₀) (coeffC2 γ q₀ v₀) (lagrangianSolQ γ q₀ v₀)) t =
      -((coeffC1 γ q₀ v₀ ^ 2)⁻¹ • lagrangianSolQ γ q₀ v₀ t) := by
  set C₁ := coeffC1 γ q₀ v₀; set C₂ := coeffC2 γ q₀ v₀
  have hw_eq : covDerivCurve C₁ C₂ (lagrangianSolQ γ q₀ v₀) =
      fun s ↦ lagrangianSolV γ q₀ v₀ s + (C₂ / C₁) • rot90 (lagrangianSolQ γ q₀ v₀ s) :=
    funext fun s ↦ by
      rw [covDerivCurve_lagrangianSolQ, covDerivVec_apply]
  have hqrot : HasDerivAt (fun s ↦ rot90 (lagrangianSolQ γ q₀ v₀ s))
      (rot90 (lagrangianSolV γ q₀ v₀ t)) t :=
    rot90.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lagrangianSolQ γ q₀ v₀ t)
  have hw_deriv : HasDerivAt (covDerivCurve C₁ C₂ (lagrangianSolQ γ q₀ v₀))
      (((C₂ ^ 2 - 1) / C₁ ^ 2) • lagrangianSolQ γ q₀ v₀ t -
        (C₂ / C₁) • rot90 (lagrangianSolV γ q₀ v₀ t)) t := by
    rw [hw_eq]
    refine ((hasDerivAt_lagrangianSolV γ q₀ v₀ t).add
      (hqrot.const_smul (C₂ / C₁))).congr_deriv ?_
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [covDerivCurve_apply, hw_deriv.deriv, hw_eq]
  simp only [map_add, map_smul, rot90_rot90, smul_add, smul_smul, smul_neg]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hc1]; ring

/-! ### Intended-domain joint non-vacuity checks -/

private theorem cosh_one_gt : (153 / 100 : ℝ) < Real.cosh 1 := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_neg_one_gt_d9
  rw [Real.cosh_eq]
  linarith

private theorem sinh_one_lt : Real.sinh 1 < (118 / 100 : ℝ) := by
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.exp_neg_one_gt_d9
  rw [Real.sinh_eq]
  linarith

private theorem sinh_one_pos : (0 : ℝ) < Real.sinh 1 := by
  rw [Real.sinh_pos_iff]; norm_num

/-- Intended-domain joint non-vacuity for the Hamiltonian system at the exact parameter values of
Figure 1 (`2209.06296v2.tex:69`): $\gamma = 1$, $q_0 = (0.7, 1)$, $p_0 = (0.2, 0.5)$. -/
theorem figure1_joint_nonvacuity (t : ℝ) :
    let q₀ : Vec2 := !₂[7 / 10, 1]
    let p₀ : Vec2 := !₂[1 / 5, 1 / 2]
    0 < dualityCharge q₀ p₀ ^ 2 - rotCharge q₀ p₀ ^ 2 ∧
      0 < freqA 1 q₀ p₀ ∧ freqB 1 q₀ p₀ ≠ 0 ∧ hannayAngle 1 q₀ p₀ ≠ 2 * Real.pi ∧
      deformedHamiltonian 1 (hamiltonianSolQ 1 q₀ p₀ t) (hamiltonianSolP 1 q₀ p₀ t) =
        deformedHamiltonian 1 q₀ p₀ ∧
      HasDerivAt (fun s ↦ toCotangent (hamiltonianSolQ 1 q₀ p₀ s) (hamiltonianSolP 1 q₀ p₀ s))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (cotangentObs (deformedHamiltonian 1))
          (toCotangent (hamiltonianSolQ 1 q₀ p₀ t) (hamiltonianSolP 1 q₀ p₀ t))) t := by
  intro q₀ p₀
  have hs : dualityCharge q₀ p₀ = 89 / 100 := by
    rw [dualityCharge_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, p₀]; norm_num
  have hj : rotCharge q₀ p₀ = -3 / 20 := by
    rw [rotCharge_apply, inner_rot90_eq_two]; simp [q₀, p₀]; norm_num
  have hdisc_eq : dualityCharge q₀ p₀ ^ 2 - rotCharge q₀ p₀ ^ 2 = 481 / 625 := by
    rw [hs, hj]; norm_num
  have hpos : 0 < dualityCharge q₀ p₀ ^ 2 - rotCharge q₀ p₀ ^ 2 := by rw [hdisc_eq]; norm_num
  have hΔ_lb : (87 / 100 : ℝ) < Real.sqrt (481 / 625) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hA : 0 < freqA 1 q₀ p₀ := by
    rw [freqA_apply, hdisc_eq, hs]
    have hdiv : (89 / 100 : ℝ) * Real.sinh 1 / Real.sqrt (481 / 625) <
        (89 / 100 : ℝ) * (118 / 100 : ℝ) / (87 / 100 : ℝ) :=
      div_lt_div₀ (mul_lt_mul_of_pos_left sinh_one_lt (by norm_num)) hΔ_lb.le (by positivity)
        (by norm_num)
    linarith [cosh_one_gt]
  have hB : freqB 1 q₀ p₀ ≠ 0 := by
    rw [freqB_apply, hdisc_eq, hj]
    exact div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt sinh_one_pos))
      (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hhan : hannayAngle 1 q₀ p₀ ≠ 2 * Real.pi := by
    rw [hannayAngle_apply]
    intro h
    have h1 : 1 + freqB 1 q₀ p₀ / freqA 1 q₀ p₀ = 1 :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
    exact div_ne_zero hB (ne_of_gt hA) (by linarith)
  exact ⟨hpos, hA, hB, hhan, deformedHamiltonian_hamiltonianSol 1 q₀ p₀ t,
    hasDerivAt_toCotangent_hamiltonianSol 1 hpos t⟩

/-- Intended-domain joint non-vacuity for the Lagrangian system and energy transfer at the exact
parameter values of Figure 2 (`2209.06296v2.tex:803`):
$\gamma = 1$, $q_0 = (1.5, 0.3)$, $v_0 = (-5.1, 1)$. -/
theorem figure2_joint_nonvacuity (a b : ℝ) :
    let q₀ : Vec2 := !₂[3 / 2, 3 / 10]
    let v₀ : Vec2 := !₂[-51 / 10, 1]
    let τ := Real.pi * coeffC1 1 q₀ v₀ / (2 * coeffC2 1 q₀ v₀)
    0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧
      0 < coeffC1 1 q₀ v₀ ∧ coeffC2 1 q₀ v₀ ≠ 0 ∧
      energyTransferEnvelopeSq 1 q₀ v₀ 1 0 < energyTransferEnvelopeSq 1 q₀ v₀ 0 0 ∧
      energyTransferEnvelopeSq 1 q₀ v₀ 0 τ < energyTransferEnvelopeSq 1 q₀ v₀ 1 τ ∧
      TauCeti.IsActionStationary ∞ (fun _ ↦ lagrangianPair 1) (lagrangianSolQ 1 q₀ v₀) a b := by
  intro q₀ v₀ τ
  have hσ : energy0 q₀ v₀ = 587 / 40 := by
    rw [energy0_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, v₀]; norm_num
  have hρ : angMom0 q₀ v₀ = -303 / 100 := by
    rw [angMom0_apply, inner_rot90_eq_two]; simp [q₀, v₀]; norm_num
  have hdisc_eq : energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 = 8246989 / 40000 := by
    rw [hσ, hρ]; norm_num
  have hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 := by rw [hdisc_eq]; norm_num
  have hC1 : 0 < coeffC1 1 q₀ v₀ := coeffC1_pos_of_nonneg zero_le_one q₀ v₀
  have hC2 : coeffC2 1 q₀ v₀ ≠ 0 := by
    rw [coeffC2_apply, hdisc_eq, hρ, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt sinh_one_pos))
      (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hΔ_lb : (14 : ℝ) < Real.sqrt (8246989 / 40000) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hC1_gt : (2 : ℝ) < coeffC1 1 q₀ v₀ := by
    have hs1 : (1 : ℝ) < Real.sinh 1 := by
      rw [Real.sinh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]
    have hΔ_ub : Real.sqrt (8246989 / 40000) < 15 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hnum : (1 / 2 : ℝ) * 15 < (587 / 40 : ℝ) * Real.sinh 1 := by nlinarith [hs1]
    have hterm : (1 / 2 : ℝ) < (587 / 40 : ℝ) * Real.sinh 1 / Real.sqrt (8246989 / 40000) :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by nlinarith)
    rw [coeffC1_apply, hdisc_eq, hσ]; linarith [cosh_one_gt]
  have hC2_bd : |coeffC2 1 q₀ v₀| < (1 / 2 : ℝ) := by
    rw [coeffC2_apply, hdisc_eq, hρ, abs_neg, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8246989 / 40000)), abs_mul,
      abs_of_pos sinh_one_pos, show |(-303 / 100 : ℝ)| = 303 / 100 by norm_num]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [sinh_one_lt, hΔ_lb]
  have hgap : energyTransferEnvelopeSq 1 q₀ v₀ 1 0 < energyTransferEnvelopeSq 1 q₀ v₀ 0 0 := by
    have h0 := energyTransfer_component_envelope 1 q₀ v₀ 0
    dsimp only at h0
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero] at h0
    set p₀ := lagrangianMomentum 1 q₀ v₀
    have hq0 : q₀ 0 = 3 / 2 := by simp [q₀]
    have hq1 : q₀ 1 = 3 / 10 := by simp [q₀]
    have hv0 : v₀ 0 = -51 / 10 := by simp [v₀]
    have hv1 : v₀ 1 = 1 := by simp [v₀]
    have hp₀_1 : |p₀ 1| < coeffC1 1 q₀ v₀ + 1 := by
      have hbd := abs_lt.mp hC2_bd
      simp only [p₀, lagrangianMomentum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rot90_apply_one, hq0, hv1]
      rw [abs_lt]; constructor <;> nlinarith
    have hp_sq : p₀ 1 ^ 2 < p₀ 0 ^ 2 := by
      have hp1_sq : p₀ 1 ^ 2 < (coeffC1 1 q₀ v₀ + 1) ^ 2 :=
        sq_lt_sq' (abs_lt.mp hp₀_1).1 (abs_lt.mp hp₀_1).2
      have hbd := abs_lt.mp hC2_bd
      have hp0_big : 4 * coeffC1 1 q₀ v₀ < -p₀ 0 := by
        simp only [p₀, lagrangianMomentum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          rot90_apply_zero, hq1, hv0]
        linarith
      nlinarith
    have hq_sq : q₀ 1 ^ 2 < q₀ 0 ^ 2 := by rw [hq0, hq1]; norm_num
    rw [h0.1, h0.2]
    linarith
  have hswap := energyTransfer_swap 1 (ne_of_gt hC1) hC2 0
  dsimp only at hswap
  rw [zero_add] at hswap
  refine ⟨hpos, hC1, hC2, hgap, ?_, isActionStationary_lagrangianSolQ 1 hpos hC1 a b⟩
  rwa [hswap.1, hswap.2]

/-- Intended-domain joint non-vacuity for the 3D Hamiltonian (`modMaxHamiltonian3D_symmetries`)
and 4D Lagrangian (`modMaxLagrangian4D_conformal_and_duality`) ModMax symmetry theorems on
non-degenerate crossed/dyonic electromagnetic fields. -/
theorem modMax3D_and_4D_joint_nonvacuity (γ : ℝ) :
    let D₀ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    let B₀ : Vec3 := WithLp.toLp 2 ![0, 2, 0]
    let F₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
    0 < modMaxS D₀ B₀ ^ 2 - modMaxP D₀ B₀ ^ 2 ∧ 0 < modMaxP D₀ B₀ ∧
      (⟪D₀, constitutiveE (modMaxHamiltonian3D γ) D₀ B₀⟫ +
          ⟪constitutiveH (modMaxHamiltonian3D γ) D₀ B₀, B₀⟫ =
        2 * modMaxHamiltonian3D γ D₀ B₀ ∧
      ⟪constitutiveE (modMaxHamiltonian3D γ) D₀ B₀, B₀⟫ =
        ⟪D₀, constitutiveH (modMaxHamiltonian3D γ) D₀ B₀⟫ ∧
      SatisfiesLorentzCondition (modMaxHamiltonian3D γ) D₀ B₀) ∧
    F₀.transpose = -F₀ ∧ 0 < faradayS F₀ ^ 2 + faradayP F₀ ^ 2 ∧
      (let S := faradayS F₀; let P := faradayP F₀
       let L := modMaxLagrangian4D γ S P
       let L_S := deriv (fun s ↦ modMaxLagrangian4D γ s P) S
       let L_P := deriv (fun p ↦ modMaxLagrangian4D γ S p) P
       let E := excitationTensor L_S L_P F₀
       L_S * S + L_P * P = L ∧ Matrix.trace (lagrangianStressTensor L L_S L_P F₀) = 0 ∧
         ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D E μ ν * raiseIdx E μ ν =
           ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F₀ μ ν * raiseIdx F₀ μ ν) := by
  intro D₀ B₀ F₀
  have hD : ‖D₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [D₀]
  have hB : ‖B₀‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [B₀]; norm_num
  have hP0 : ‖cross3 D₀ B₀‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [D₀, B₀, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    norm_num
  have hS : modMaxS D₀ B₀ = 5 / 2 := by rw [modMaxS_apply, hD, hB]; norm_num
  have hP : modMaxP D₀ B₀ = 2 := by
    rw [modMaxP_apply, ← Real.sqrt_sq (norm_nonneg _), hP0, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hreg3 : 0 < modMaxS D₀ B₀ ^ 2 - modMaxP D₀ B₀ ^ 2 := by rw [hS, hP]; norm_num
  have hp3 : 0 < modMaxP D₀ B₀ := by rw [hP]; norm_num
  have hF0_skew : F₀.transpose = -F₀ := by
    ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [F₀]
  have hS4 : faradayS F₀ = 0 := by
    simp [faradayS_apply, Fin.sum_univ_four, raiseIdx_apply, F₀]
  have hP4 : faradayP F₀ = -1 := by
    rw [faradayP_apply, hodgeDual4D_def]
    simp [Fin.sum_univ_four, raiseIdx_apply, F₀]
    norm_num
  have hreg4 : 0 < faradayS F₀ ^ 2 + faradayP F₀ ^ 2 := by rw [hS4, hP4]; norm_num
  exact ⟨hreg3, hp3, modMaxHamiltonian3D_symmetries γ hreg3 hp3, hF0_skew, hreg4,
    modMaxLagrangian4D_conformal_and_duality γ hF0_skew hreg4⟩

end Papers.arxiv_2209_06296
