module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Cenk Demir, Miroslav Krstic,
   "Event-Triggered Safe Stabilizing Boundary Control for the Stefan PDE System with Actuator
   Dynamics", arXiv:2210.01454 (v1), https://arxiv.org/abs/2210.01454. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.IntegralEquation.ShiftVolterra
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# PDE-ODE Backstepping Kernels and Operators for the Stefan Problem

Formalizes the PDE-ODE Volterra backstepping transformation, inverse damped-harmonic gain kernel,
spatial derivative profiles, boundary identities, and two-sided $L^2([0, s]) \times \mathbb{R}$
norm equivalence bounds from Section III-B of Koga, Demir, and Krstic (`arXiv:2210.01454v1`), under
standard Lean axioms.

Given thermal diffusivity $\alpha > 0$, Stefan coefficient $\beta > 0$, gain $c_1 > 0$, and
coupling parameter $0 < \varepsilon < 2\sqrt{\alpha c_1} / \beta$, the forward linear kernel
$\phi(x) = c_1 \beta^{-1} x - \varepsilon$ and the inverse damped-oscillatory kernel
$\psi(x) = e^{\bar\lambda x}(p_1 \sin(\omega x) + \varepsilon \cos(\omega x))$ satisfy a
second-order homogeneous gain ODE and exact Volterra resolvent identity on $\mathbb{R}$.
Consequently, the
coupled PDE-ODE transformations mapping $(h, X)$ to $(w, X)$ and back are mutually inverse on
$C([0, s], \mathbb{R}) \times \mathbb{R}$, transform the moving-interface ODE $\dot X = -\beta
h_x(s, t)$ into the damped target ODE $\dot X = -c_1 X - \beta w_x(s, t)$ when $h(s, t) = 0$, map
the actuated left boundary condition $h_x(0, t) = -h_2(t)/k$ into the $h_3$-coupled Robin/Volterra
target boundary condition at $x = 0$, and satisfy explicit two-sided $L^2([0, s]) \times
\mathbb{R}$ norm bounds uniformly for $0 \le s \le s_r$.

## Main declarations

* Forward and inverse kernels: `stefanFwdKernel`, `stefanInvLambda`, `stefanInvOmega`,
  `stefanInvP1`, `stefanInvKernel`, `stefanInvKernelDeriv`, `stefanInvDiscr_pos`,
  `stefanInvOmega_pos`, `hasDerivAt_stefanInvKernel`, `stefanInvKernelDeriv_zero`,
  `hasDerivAt_stefanInvKernelDeriv`,
  `stefanFwdKernel_add_stefanInvKernel_add_integral_eq_zero`,
  `stefanFwdKernel_add_stefanInvKernel_add_integral_comm_eq_zero`,
  `abs_stefanFwdKernel_le_of_mem_Icc`, `abs_stefanInvKernel_le_of_mem_Icc`,
  `abs_stefanInvKernel_le_three_mul_sqrt_div`.
* Forward and inverse PDE-ODE backstepping operators: `stefanBackstepFwd`, `stefanBackstepInv`,
  `continuousOn_stefanBackstepFwd`, `continuousOn_stefanBackstepInv`, `stefanBackstepFwd_self`,
  `stefanBackstepInv_self`, `stefanBackstepInv_stefanBackstepFwd`,
  `stefanBackstepFwd_stefanBackstepInv`, `eqOn_stefanBackstepFwd_iff`.
* Spatial derivatives and target boundary identities: `stefanBackstepFwdX`,
  `hasDerivWithinAt_stefanBackstepFwd`, `hasDerivAt_stefanBackstepFwd`,
  `hasDerivWithinAt_stefanBackstepFwdX`, `hasDerivAt_stefanBackstepFwdX`,
  `mul_stefanBackstepFwdXX_eq`, `stefanBackstepFwdX_self_of_eq_zero`,
  `neg_beta_mul_hx_self_eq`, `stefanBackstepFwdX_zero_eq`, `stefanBackstepFwdX_zero_eq_tarBC2`.
* Two-sided $L^2([0, s]) \times \mathbb{R}$ norm bounds and witnesses:
  `stefanBackstepFwdL2Const`, `stefanBackstepInvL2Const`, `stefanBackstepInvUniformL2Const`,
  `integral_stefanBackstepFwd_sq_add_sq_le`, `integral_stefanBackstepInv_sq_add_sq_le`,
  `integral_sq_add_sq_le_stefanBackstepFwd`, `integral_sq_add_sq_le_stefanBackstepInv`,
  `integral_stefanBackstepInv_sq_add_sq_le_uniform`, `stefanBackstep_gain_regime_witness`,
  `stefanInvOmega_eq_zero_at_critical_eps`.

## Source correspondence

Equations refer to Section III-B (`tex/ControlDesign.tex`, `arXiv:2210.01454v1`):
* Eq. (43): `stefanFwdKernel`, `hasDerivAt_stefanFwdKernel`, `deriv_stefanFwdKernel`,
  `abs_stefanFwdKernel_le_of_mem_Icc`.
* Eq. (45): `stefanInvLambda`, `stefanInvOmega`, `stefanInvP1`, `stefanInvKernel`,
  `stefanInvKernelDeriv`, `stefanInvDiscr_pos`, `stefanInvOmega_pos`,
  `hasDerivAt_stefanInvKernel`, `stefanInvKernelDeriv_zero`, `hasDerivAt_stefanInvKernelDeriv`,
  `stefanFwdKernel_add_stefanInvKernel_add_integral_eq_zero`,
  `stefanFwdKernel_add_stefanInvKernel_add_integral_comm_eq_zero`,
  `abs_stefanInvKernel_le_of_mem_Icc`, `abs_stefanInvKernel_le_three_mul_sqrt_div`.
* Eqs. (42) and (44): `stefanBackstepFwd`, `stefanBackstepInv`,
  `stefanBackstepInv_stefanBackstepFwd`, `stefanBackstepFwd_stefanBackstepInv`,
  `eqOn_stefanBackstepFwd_iff`, `integral_stefanBackstepFwd_sq_add_sq_le`,
  `integral_stefanBackstepInv_sq_add_sq_le`.
* Eq. (46): `stefanBackstepFwdX`, `hasDerivWithinAt_stefanBackstepFwd`,
  `hasDerivWithinAt_stefanBackstepFwdX`, `mul_stefanBackstepFwdXX_eq`.
* Eq. (47): `stefanBackstepFwdX_zero_eq`, `stefanBackstepFwdX_zero_eq_tarBC2`.
* Eq. (49): `stefanBackstepFwd_self`, `stefanBackstepFwd_self_of_eq_zero`.
* Eq. (50): `stefanBackstepFwdX_self_of_eq_zero`, `neg_beta_mul_hx_self_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_01454

open Set intervalIntegral MeasureTheory

/-! ### 1. Forward and Inverse Volterra Backstepping Kernels -/

section FwdKernel

/-- Forward linear PDE-ODE backstepping kernel $\phi(x) = c_1 \beta^{-1} x - \varepsilon$. -/
@[expose] noncomputable def stefanFwdKernel (c₁ β ε x : ℝ) : ℝ := c₁ * β⁻¹ * x - ε
theorem stefanFwdKernel_def (c₁ β ε : ℝ) : stefanFwdKernel c₁ β ε = fun x ↦ c₁ * β⁻¹ * x - ε := rfl
@[simp, grind =] theorem stefanFwdKernel_apply (c₁ β ε x : ℝ) :
    stefanFwdKernel c₁ β ε x = c₁ * β⁻¹ * x - ε := rfl
/-- Evaluation of `stefanFwdKernel` at $x = 0$: $\phi(0) = -\varepsilon$. -/
theorem stefanFwdKernel_zero (c₁ β ε : ℝ) : stefanFwdKernel c₁ β ε 0 = -ε := by simp
/-- Continuity of $x \mapsto \phi(x)$ on $\mathbb{R}$. -/
theorem continuous_stefanFwdKernel (c₁ β ε : ℝ) : Continuous (stefanFwdKernel c₁ β ε) :=
  (continuous_const.mul continuous_id).sub continuous_const
/-- Spatial derivative of `stefanFwdKernel`: $\phi'(x) = c_1 \beta^{-1}$. -/
theorem hasDerivAt_stefanFwdKernel (c₁ β ε x : ℝ) :
    HasDerivAt (stefanFwdKernel c₁ β ε) (c₁ * β⁻¹) x := by
  simpa [stefanFwdKernel_def] using ((hasDerivAt_id x).const_mul (c₁ * β⁻¹)).sub_const ε
@[simp, grind =] theorem deriv_stefanFwdKernel (c₁ β ε x : ℝ) :
    deriv (stefanFwdKernel c₁ β ε) x = c₁ * β⁻¹ :=
  (hasDerivAt_stefanFwdKernel c₁ β ε x).deriv
/-- Uniform bound $|\phi(z)| \le c_1 \beta^{-1} s_r + \varepsilon$ on $[-s_r, 0]$ for
$\beta > 0$, $c_1 \ge 0$, and $\varepsilon \ge 0$. -/
theorem abs_stefanFwdKernel_le_of_mem_Icc {c₁ β ε sr z : ℝ}
    (hβ : 0 < β) (hc₁ : 0 ≤ c₁) (hε : 0 ≤ ε) (hz : z ∈ Icc (-sr) 0) :
    |stefanFwdKernel c₁ β ε z| ≤ c₁ * β⁻¹ * sr + ε := by
  have hslope : 0 ≤ c₁ * β⁻¹ := mul_nonneg hc₁ (inv_nonneg.mpr hβ.le)
  rw [stefanFwdKernel_apply, abs_le]
  exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
end FwdKernel

section InvKernelDefs
/-- Exponential growth/decay rate $\bar\lambda = \frac{\beta \varepsilon}{2\alpha}$ of the inverse
backstepping kernel. -/
@[expose] noncomputable def stefanInvLambda (α β ε : ℝ) : ℝ := β * ε / (2 * α)
theorem stefanInvLambda_def (α β ε : ℝ) : stefanInvLambda α β ε = β * ε / (2 * α) := rfl
@[simp, grind =] theorem stefanInvLambda_apply (α β ε : ℝ) :
    stefanInvLambda α β ε = β * ε / (2 * α) := rfl
/-- Oscillation frequency $\omega = \sqrt{\frac{4\alpha c_1 - (\varepsilon\beta)^2}{4\alpha^2}}$ of
the inverse backstepping kernel. -/
@[expose] noncomputable def stefanInvOmega (α β c₁ ε : ℝ) : ℝ :=
  Real.sqrt ((4 * α * c₁ - (ε * β) ^ 2) / (4 * α ^ 2))
theorem stefanInvOmega_def (α β c₁ ε : ℝ) :
    stefanInvOmega α β c₁ ε = Real.sqrt ((4 * α * c₁ - (ε * β) ^ 2) / (4 * α ^ 2)) := rfl
@[simp, grind =] theorem stefanInvOmega_apply (α β c₁ ε : ℝ) :
    stefanInvOmega α β c₁ ε = Real.sqrt ((4 * α * c₁ - (ε * β) ^ 2) / (4 * α ^ 2)) := rfl
/-- Sine coefficient $p_1 = -\frac{2\alpha c_1 - (\varepsilon\beta)^2}{2\alpha \beta \omega}$ of
the inverse backstepping kernel. -/
@[expose] noncomputable def stefanInvP1 (α β c₁ ε : ℝ) : ℝ :=
  -(2 * α * c₁ - (ε * β) ^ 2) / (2 * α * β * stefanInvOmega α β c₁ ε)
theorem stefanInvP1_def (α β c₁ ε : ℝ) : stefanInvP1 α β c₁ ε =
    -(2 * α * c₁ - (ε * β) ^ 2) / (2 * α * β * stefanInvOmega α β c₁ ε) := rfl
@[simp, grind =] theorem stefanInvP1_apply (α β c₁ ε : ℝ) : stefanInvP1 α β c₁ ε =
    -(2 * α * c₁ - (ε * β) ^ 2) / (2 * α * β * stefanInvOmega α β c₁ ε) := rfl
/-- Inverse damped-harmonic PDE-ODE backstepping kernel
$\psi(x) = e^{\bar\lambda x}(p_1 \sin(\omega x) + \varepsilon \cos(\omega x))$. -/
@[expose] noncomputable def stefanInvKernel (α β c₁ ε x : ℝ) : ℝ :=
  Real.exp (stefanInvLambda α β ε * x) *
    (stefanInvP1 α β c₁ ε * Real.sin (stefanInvOmega α β c₁ ε * x) +
      ε * Real.cos (stefanInvOmega α β c₁ ε * x))
theorem stefanInvKernel_def (α β c₁ ε : ℝ) : stefanInvKernel α β c₁ ε = fun x ↦
    Real.exp (stefanInvLambda α β ε * x) *
      (stefanInvP1 α β c₁ ε * Real.sin (stefanInvOmega α β c₁ ε * x) +
        ε * Real.cos (stefanInvOmega α β c₁ ε * x)) := rfl
@[simp, grind =] theorem stefanInvKernel_apply (α β c₁ ε x : ℝ) : stefanInvKernel α β c₁ ε x =
    Real.exp (stefanInvLambda α β ε * x) *
      (stefanInvP1 α β c₁ ε * Real.sin (stefanInvOmega α β c₁ ε * x) +
        ε * Real.cos (stefanInvOmega α β c₁ ε * x)) := rfl
/-- Evaluation of `stefanInvKernel` at $x = 0$: $\psi(0) = \varepsilon$. -/
theorem stefanInvKernel_zero (α β c₁ ε : ℝ) : stefanInvKernel α β c₁ ε 0 = ε := by simp
/-- Continuity of $x \mapsto \psi(x)$ on $\mathbb{R}$. -/
theorem continuous_stefanInvKernel (α β c₁ ε : ℝ) : Continuous (stefanInvKernel α β c₁ ε) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
/-- Explicit first spatial derivative $\psi'(x)$ of `stefanInvKernel`. -/
@[expose] noncomputable def stefanInvKernelDeriv (α β c₁ ε x : ℝ) : ℝ :=
  Real.exp (stefanInvLambda α β ε * x) *
    ((stefanInvLambda α β ε * stefanInvP1 α β c₁ ε - stefanInvOmega α β c₁ ε * ε) *
        Real.sin (stefanInvOmega α β c₁ ε * x) +
      (stefanInvOmega α β c₁ ε * stefanInvP1 α β c₁ ε + stefanInvLambda α β ε * ε) *
        Real.cos (stefanInvOmega α β c₁ ε * x))
theorem stefanInvKernelDeriv_def (α β c₁ ε : ℝ) : stefanInvKernelDeriv α β c₁ ε = fun x ↦
    Real.exp (stefanInvLambda α β ε * x) *
      ((stefanInvLambda α β ε * stefanInvP1 α β c₁ ε - stefanInvOmega α β c₁ ε * ε) *
          Real.sin (stefanInvOmega α β c₁ ε * x) +
        (stefanInvOmega α β c₁ ε * stefanInvP1 α β c₁ ε + stefanInvLambda α β ε * ε) *
          Real.cos (stefanInvOmega α β c₁ ε * x)) := rfl
@[simp, grind =] theorem stefanInvKernelDeriv_apply (α β c₁ ε x : ℝ) :
    stefanInvKernelDeriv α β c₁ ε x =
      Real.exp (stefanInvLambda α β ε * x) *
        ((stefanInvLambda α β ε * stefanInvP1 α β c₁ ε - stefanInvOmega α β c₁ ε * ε) *
            Real.sin (stefanInvOmega α β c₁ ε * x) +
          (stefanInvOmega α β c₁ ε * stefanInvP1 α β c₁ ε + stefanInvLambda α β ε * ε) *
            Real.cos (stefanInvOmega α β c₁ ε * x)) := rfl
/-- Continuity of $x \mapsto \psi'(x)$ on $\mathbb{R}$. -/
theorem continuous_stefanInvKernelDeriv (α β c₁ ε : ℝ) :
    Continuous (stefanInvKernelDeriv α β c₁ ε) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
private lemma hasDerivAt_exp_mul_sin_add_cos (μ ω a b x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (μ * y) * (a * Real.sin (ω * y) + b * Real.cos (ω * y)))
      (Real.exp (μ * x) * ((μ * a - ω * b) * Real.sin (ω * x) +
        (ω * a + μ * b) * Real.cos (ω * x))) x := by
  have hexp : HasDerivAt (fun y ↦ Real.exp (μ * y)) (Real.exp (μ * x) * μ) x := by
    simpa [mul_one] using ((hasDerivAt_id x).const_mul μ).exp
  have hsin : HasDerivAt (fun y ↦ a * Real.sin (ω * y)) (a * (Real.cos (ω * x) * ω)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul ω).sin).const_mul a
  have hcos : HasDerivAt (fun y ↦ b * Real.cos (ω * y)) (b * (-Real.sin (ω * x) * ω)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul ω).cos).const_mul b
  exact (hexp.mul (hsin.add hcos)).congr_deriv (by dsimp only [Pi.add_apply]; ring)
/-- First derivative of `stefanInvKernel`: $\psi$ has derivative `stefanInvKernelDeriv` at every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_stefanInvKernel (α β c₁ ε x : ℝ) :
    HasDerivAt (stefanInvKernel α β c₁ ε) (stefanInvKernelDeriv α β c₁ ε x) x :=
  hasDerivAt_exp_mul_sin_add_cos (stefanInvLambda α β ε) (stefanInvOmega α β c₁ ε)
    (stefanInvP1 α β c₁ ε) ε x
@[simp, grind =] theorem deriv_stefanInvKernel (α β c₁ ε x : ℝ) :
    deriv (stefanInvKernel α β c₁ ε) x = stefanInvKernelDeriv α β c₁ ε x :=
  (hasDerivAt_stefanInvKernel α β c₁ ε x).deriv
end InvKernelDefs

section InvKernelGainRegime

variable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
include hα hβ

/-- Positivity of $\bar\lambda = \frac{\beta\varepsilon}{2\alpha}$ for $\alpha, \beta,
\varepsilon > 0$. -/
theorem stefanInvLambda_pos {ε : ℝ} (hε : 0 < ε) : 0 < stefanInvLambda α β ε := by
  rw [stefanInvLambda_apply]
  positivity

/-- Uniform bound $|\psi(z)| \le |p_1| + \varepsilon$ for $z \le 0$ and $\alpha, \beta,
\varepsilon > 0$. -/
theorem abs_stefanInvKernel_le_of_nonpos (c₁ : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℝ} (hz : z ≤ 0) :
    |stefanInvKernel α β c₁ ε z| ≤ |stefanInvP1 α β c₁ ε| + ε := by
  have hμ : 0 < stefanInvLambda α β ε := stefanInvLambda_pos hα hβ hε
  have hexp_le : Real.exp (stefanInvLambda α β ε * z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ.le hz)
  have hexp_pos : 0 < Real.exp (stefanInvLambda α β ε * z) := Real.exp_pos _
  let θ := stefanInvOmega α β c₁ ε * z
  have htrig : |stefanInvP1 α β c₁ ε * Real.sin θ + ε * Real.cos θ| ≤
      |stefanInvP1 α β c₁ ε| + ε := by
    calc |stefanInvP1 α β c₁ ε * Real.sin θ + ε * Real.cos θ|
        ≤ |stefanInvP1 α β c₁ ε * Real.sin θ| + |ε * Real.cos θ| := abs_add_le _ _
      _ = |stefanInvP1 α β c₁ ε| * |Real.sin θ| + ε * |Real.cos θ| := by
          rw [abs_mul, abs_mul, abs_of_pos hε]
      _ ≤ |stefanInvP1 α β c₁ ε| * 1 + ε * 1 := by
          gcongr
          · exact Real.abs_sin_le_one θ
          · exact Real.abs_cos_le_one θ
      _ = |stefanInvP1 α β c₁ ε| + ε := by ring
  rw [stefanInvKernel_apply, abs_mul, abs_of_pos hexp_pos]
  exact (mul_le_mul hexp_le htrig (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Uniform bound $|\psi(z)| \le |p_1| + \varepsilon$ on $[-s_r, 0]$ for $\alpha, \beta,
\varepsilon > 0$. -/
theorem abs_stefanInvKernel_le_of_mem_Icc (c₁ : ℝ) {ε : ℝ} (hε : 0 < ε) {sr z : ℝ}
    (hz : z ∈ Icc (-sr) 0) :
    |stefanInvKernel α β c₁ ε z| ≤ |stefanInvP1 α β c₁ ε| + ε :=
  abs_stefanInvKernel_le_of_nonpos hα hβ c₁ hε hz.2

end InvKernelGainRegime

section UnderdampedRegime

variable {α β c₁ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hε : 0 < ε)
  (hε_lt : ε < 2 * Real.sqrt (α * c₁) / β)
include hα hβ hc₁ hε hε_lt

/-- Under the underdamped gain condition $0 < \varepsilon < 2\sqrt{\alpha c_1} / \beta$, the
discriminant $4\alpha c_1 - (\varepsilon\beta)^2$ is strictly positive. -/
theorem stefanInvDiscr_pos : 0 < 4 * α * c₁ - (ε * β) ^ 2 := by
  have hεβ : ε * β < 2 * Real.sqrt (α * c₁) := (lt_div_iff₀ hβ).mp hε_lt
  have hsq : (ε * β) ^ 2 < (2 * Real.sqrt (α * c₁)) ^ 2 :=
    sq_lt_sq' (by linarith [mul_pos hε hβ, Real.sqrt_nonneg (α * c₁)]) hεβ
  have h4 : (2 * Real.sqrt (α * c₁)) ^ 2 = 4 * α * c₁ := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hα.le hc₁.le)]
    ring
  linarith

/-- Strict positivity of the inverse kernel oscillation frequency $\omega > 0$ under
$0 < \varepsilon < 2\sqrt{\alpha c_1} / \beta$. -/
theorem stefanInvOmega_pos : 0 < stefanInvOmega α β c₁ ε := by
  rw [stefanInvOmega_apply]
  exact Real.sqrt_pos.mpr (div_pos (stefanInvDiscr_pos hα hβ hc₁ hε hε_lt) (by positivity))

/-- Squared oscillation frequency identity $\omega^2 = \frac{4\alpha c_1 -
(\varepsilon\beta)^2}{4\alpha^2}$ in the underdamped gain regime. -/
theorem stefanInvOmega_sq :
    stefanInvOmega α β c₁ ε ^ 2 = (4 * α * c₁ - (ε * β) ^ 2) / (4 * α ^ 2) := by
  rw [stefanInvOmega_apply,
    Real.sq_sqrt (div_nonneg (stefanInvDiscr_pos hα hβ hc₁ hε hε_lt).le (by positivity))]

/-- Characteristic root identity $\bar\lambda^2 + \omega^2 = \frac{c_1}{\alpha}$ in the
underdamped gain regime. -/
theorem stefanInvLambda_sq_add_stefanInvOmega_sq :
    stefanInvLambda α β ε ^ 2 + stefanInvOmega α β c₁ ε ^ 2 = c₁ / α := by
  rw [stefanInvLambda_apply, stefanInvOmega_sq hα hβ hc₁ hε hε_lt]
  field_simp [hα.ne']
  ring

/-- Initial derivative condition $\psi'(0) = \frac{\beta^2 \varepsilon^2 - \alpha c_1}{\alpha
\beta}$ in the underdamped gain regime. -/
theorem stefanInvKernelDeriv_zero :
    stefanInvKernelDeriv α β c₁ ε 0 = (β ^ 2 * ε ^ 2 - α * c₁) / (α * β) := by
  have hω : stefanInvOmega α β c₁ ε ≠ 0 := (stefanInvOmega_pos hα hβ hc₁ hε hε_lt).ne'
  rw [stefanInvKernelDeriv_apply]
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, zero_add, mul_one, one_mul]
  rw [stefanInvP1_apply, stefanInvLambda_apply]
  field_simp [hω, hα.ne', hβ.ne']
  ring

/-- Second-order homogeneous gain ODE for `stefanInvKernel`:
$\psi''(x) = \frac{\beta\varepsilon}{\alpha}\psi'(x) - \frac{c_1}{\alpha}\psi(x)$ on $\mathbb{R}$.
-/
theorem hasDerivAt_stefanInvKernelDeriv (x : ℝ) :
    HasDerivAt (stefanInvKernelDeriv α β c₁ ε)
      ((β * ε / α) * stefanInvKernelDeriv α β c₁ ε x -
        (c₁ / α) * stefanInvKernel α β c₁ ε x) x := by
  let μ := stefanInvLambda α β ε
  let ω := stefanInvOmega α β c₁ ε
  let p₁ := stefanInvP1 α β c₁ ε
  have hd := hasDerivAt_exp_mul_sin_add_cos μ ω (μ * p₁ - ω * ε) (ω * p₁ + μ * ε) x
  have h2μ : 2 * μ = β * ε / α := by
    dsimp only [μ]
    rw [stefanInvLambda_apply]
    field_simp [hα.ne']
  have hsum : μ ^ 2 + ω ^ 2 = c₁ / α :=
    stefanInvLambda_sq_add_stefanInvOmega_sq hα hβ hc₁ hε hε_lt
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  calc Real.exp (μ * x) *
          ((μ * (μ * p₁ - ω * ε) - ω * (ω * p₁ + μ * ε)) * Real.sin (ω * x) +
            (ω * (μ * p₁ - ω * ε) + μ * (ω * p₁ + μ * ε)) * Real.cos (ω * x))
      = (2 * μ) * stefanInvKernelDeriv α β c₁ ε x -
          (μ ^ 2 + ω ^ 2) * stefanInvKernel α β c₁ ε x := by
        dsimp only [μ, ω, p₁]
        rw [stefanInvKernelDeriv_apply, stefanInvKernel_apply]
        ring
    _ = (β * ε / α) * stefanInvKernelDeriv α β c₁ ε x -
          (c₁ / α) * stefanInvKernel α β c₁ ε x := by
        rw [h2μ, hsum]

/-- Exact Volterra resolvent identity on $\mathbb{R}$:
$\phi(z) + \psi(z) + \frac{\beta}{\alpha}\int_0^z \psi(r)\phi(z - r)\,\mathrm{d}r = 0$. -/
theorem stefanFwdKernel_add_stefanInvKernel_add_integral_eq_zero (z : ℝ) :
    stefanFwdKernel c₁ β ε z + stefanInvKernel α β c₁ ε z +
      (β / α) * (∫ r in (0 : ℝ)..z, stefanInvKernel α β c₁ ε r *
        stefanFwdKernel c₁ β ε (z - r)) = 0 := by
  let φ := stefanFwdKernel c₁ β ε
  let ψ := stefanInvKernel α β c₁ ε
  let ψ' := stefanInvKernelDeriv α β c₁ ε
  have hψ_cont : Continuous ψ := continuous_stefanInvKernel α β c₁ ε
  have hrψ_cont : Continuous (fun r : ℝ ↦ r * ψ r) := continuous_id.mul hψ_cont
  have hd_I₀ : ∀ u : ℝ, HasDerivAt (fun v ↦ ∫ r in (0 : ℝ)..v, ψ r) (ψ u) u := fun u ↦
    integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 u)
      (hψ_cont.stronglyMeasurableAtFilter volume (nhds u)) hψ_cont.continuousAt
  have hd_I₁ : ∀ u : ℝ, HasDerivAt (fun v ↦ ∫ r in (0 : ℝ)..v, r * ψ r) (u * ψ u) u := fun u ↦
    integral_hasDerivAt_right (hrψ_cont.intervalIntegrable 0 u)
      (hrψ_cont.stronglyMeasurableAtFilter volume (nhds u)) hrψ_cont.continuousAt
  let F : ℝ → ℝ := fun u ↦ φ u + ψ u + (β / α) * ∫ r in (0 : ℝ)..u, ψ r * φ (u - r)
  let G : ℝ → ℝ := fun u ↦
    c₁ * β⁻¹ + ψ' u - (β * ε / α) * ψ u + (c₁ / α) * ∫ r in (0 : ℝ)..u, ψ r
  have hconv_split : ∀ u : ℝ, (∫ r in (0 : ℝ)..u, ψ r * φ (u - r)) =
      φ u * (∫ r in (0 : ℝ)..u, ψ r) - (c₁ * β⁻¹) * ∫ r in (0 : ℝ)..u, r * ψ r := fun u ↦ by
    have hpt : (fun r ↦ ψ r * φ (u - r)) =
        fun r ↦ φ u * ψ r - (c₁ * β⁻¹) * (r * ψ r) := funext fun r ↦ by
      dsimp only [φ]
      rw [stefanFwdKernel_apply, stefanFwdKernel_apply]
      ring
    rw [hpt, intervalIntegral.integral_sub
        ((hψ_cont.intervalIntegrable 0 u).const_mul (φ u))
        ((hrψ_cont.intervalIntegrable 0 u).const_mul (c₁ * β⁻¹)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hdF : ∀ u : ℝ, HasDerivAt F (G u) u := fun u ↦ by
    have hd_conv : HasDerivAt (fun v ↦ ∫ r in (0 : ℝ)..v, ψ r * φ (v - r))
        (c₁ * β⁻¹ * (∫ r in (0 : ℝ)..u, ψ r) - ε * ψ u) u := by
      have hd_rhs := ((hasDerivAt_stefanFwdKernel c₁ β ε u).mul (hd_I₀ u)).sub
        ((hd_I₁ u).const_mul (c₁ * β⁻¹))
      refine (hd_rhs.congr_of_eventuallyEq
        (Filter.Eventually.of_forall hconv_split)).congr_deriv ?_
      rw [stefanFwdKernel_apply]
      ring
    refine (((hasDerivAt_stefanFwdKernel c₁ β ε u).add
      (hasDerivAt_stefanInvKernel α β c₁ ε u)).add
      (hd_conv.const_mul (β / α))).congr_deriv ?_
    dsimp only [G, ψ']
    field_simp [hα.ne', hβ.ne']
    ring
  have hdG : ∀ u : ℝ, HasDerivAt G 0 u := fun u ↦ by
    have hd := (((hasDerivAt_const u (c₁ * β⁻¹)).add
      (hasDerivAt_stefanInvKernelDeriv hα hβ hc₁ hε hε_lt u)).sub
      ((hasDerivAt_stefanInvKernel α β c₁ ε u).const_mul (β * ε / α))).add
      ((hd_I₀ u).const_mul (c₁ / α))
    exact hd.congr_deriv (by dsimp only [ψ, ψ']; ring)
  have hG0 : G 0 = 0 := by
    dsimp only [G, ψ, ψ']
    rw [intervalIntegral.integral_same, mul_zero, add_zero,
      stefanInvKernelDeriv_zero hα hβ hc₁ hε hε_lt, stefanInvKernel_zero]
    field_simp [hα.ne', hβ.ne']
    ring
  have hG_eq : ∀ u : ℝ, G u = 0 := fun u ↦
    (is_const_of_deriv_eq_zero (fun v ↦ (hdG v).differentiableAt)
      (fun v ↦ (hdG v).deriv) u 0).trans hG0
  have hF0 : F 0 = 0 := by
    dsimp only [F, φ, ψ]
    rw [stefanFwdKernel_zero, stefanInvKernel_zero, intervalIntegral.integral_same]
    ring
  exact (is_const_of_deriv_eq_zero (fun v ↦ (hdF v).differentiableAt)
    (fun v ↦ (hdF v).deriv.trans (hG_eq v)) z 0).trans hF0

/-- Commuted Volterra resolvent identity on $\mathbb{R}$:
$\phi(z) + \psi(z) + \frac{\beta}{\alpha}\int_0^z \phi(r)\psi(z - r)\,\mathrm{d}r = 0$. -/
theorem stefanFwdKernel_add_stefanInvKernel_add_integral_comm_eq_zero (z : ℝ) :
    stefanFwdKernel c₁ β ε z + stefanInvKernel α β c₁ ε z +
      (β / α) * (∫ r in (0 : ℝ)..z, stefanFwdKernel c₁ β ε r *
        stefanInvKernel α β c₁ ε (z - r)) = 0 := by
  rw [PaperLib.MeasureTheory.integral_shift_conv_comm]
  exact stefanFwdKernel_add_stefanInvKernel_add_integral_eq_zero hα hβ hc₁ hε hε_lt z

end UnderdampedRegime

section UniformHalfRangeBound

variable {α β c₁ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁)
  (hε_mem : ε ∈ Ioo 0 (Real.sqrt (α * c₁) / β))
include hα hβ hc₁ hε_mem

/-- On the half-range interval $\varepsilon \in (0, \sqrt{\alpha c_1}/\beta)$, the sine amplitude
satisfies the $\varepsilon$-independent bound $|p_1| < 2\sqrt{\alpha c_1} / \beta$. -/
theorem abs_stefanInvP1_lt_of_mem_Ioo :
    |stefanInvP1 α β c₁ ε| < 2 * Real.sqrt (α * c₁) / β := by
  have hsqrt_pos : 0 < Real.sqrt (α * c₁) := Real.sqrt_pos.mpr (mul_pos hα hc₁)
  have hdiv_pos : 0 < Real.sqrt (α * c₁) / β := div_pos hsqrt_pos hβ
  have hε_lt2 : ε < 2 * Real.sqrt (α * c₁) / β :=
    hε_mem.2.trans (div_lt_div_of_pos_right (by linarith) hβ)
  have hεβ : ε * β < Real.sqrt (α * c₁) := (lt_div_iff₀ hβ).mp hε_mem.2
  have hεβ_sq : (ε * β) ^ 2 < α * c₁ := by
    have hsq := sq_lt_sq' (by linarith [mul_pos hε_mem.1 hβ]) hεβ
    rwa [Real.sq_sqrt (mul_nonneg hα.le hc₁.le)] at hsq
  have hεβ_pos : 0 < (ε * β) ^ 2 := sq_pos_of_pos (mul_pos hε_mem.1 hβ)
  have hω_pos : 0 < stefanInvOmega α β c₁ ε :=
    stefanInvOmega_pos hα hβ hc₁ hε_mem.1 hε_lt2
  have hω_lb : Real.sqrt (α * c₁) / (2 * α) < stefanInvOmega α β c₁ ε := by
    have hsq_lt : (Real.sqrt (α * c₁) / (2 * α)) ^ 2 < stefanInvOmega α β c₁ ε ^ 2 := by
      rw [div_pow, Real.sq_sqrt (mul_nonneg hα.le hc₁.le), show (2 * α) ^ 2 = 4 * α ^ 2 by ring,
        stefanInvOmega_sq hα hβ hc₁ hε_mem.1 hε_lt2]
      have hnum : α * c₁ < 4 * α * c₁ - (ε * β) ^ 2 := by linarith [mul_pos hα hc₁, hεβ_sq]
      exact div_lt_div_of_pos_right hnum (by positivity)
    exact lt_of_pow_lt_pow_left₀ 2 hω_pos.le hsq_lt
  have hden_lb : β * Real.sqrt (α * c₁) < 2 * α * β * stefanInvOmega α β c₁ ε := by
    have hm := mul_lt_mul_of_pos_left hω_lb (show (0 : ℝ) < 2 * α * β by positivity)
    have hsimp : 2 * α * β * (Real.sqrt (α * c₁) / (2 * α)) = β * Real.sqrt (α * c₁) := by
      field_simp [hα.ne']
    linarith
  have hnum_pos : 0 < 2 * α * c₁ - (ε * β) ^ 2 := by linarith [mul_pos hα hc₁]
  have hnum_ub : 2 * α * c₁ - (ε * β) ^ 2 < 2 * α * c₁ := by linarith
  rw [stefanInvP1_apply, abs_div, abs_neg, abs_of_pos hnum_pos,
    abs_of_pos (by positivity : 0 < 2 * α * β * stefanInvOmega α β c₁ ε)]
  calc (2 * α * c₁ - (ε * β) ^ 2) / (2 * α * β * stefanInvOmega α β c₁ ε)
      < (2 * α * c₁) / (β * Real.sqrt (α * c₁)) :=
        div_lt_div₀ hnum_ub hden_lb.le (by positivity) (by positivity)
    _ = 2 * Real.sqrt (α * c₁) / β := by
        set r := Real.sqrt (α * c₁)
        have hr2 : α * c₁ = r * r := (Real.mul_self_sqrt (mul_nonneg hα.le hc₁.le)).symm
        rw [show 2 * α * c₁ = 2 * (α * c₁) by ring, hr2]
        field_simp [hβ.ne', hsqrt_pos.ne']

/-- $\varepsilon$-independent uniform bound $|\psi(z)| \le 3\sqrt{\alpha c_1}/\beta$ for all
$\varepsilon \in (0, \sqrt{\alpha c_1}/\beta)$ and $z \le 0$. -/
theorem abs_stefanInvKernel_le_three_mul_sqrt_div {z : ℝ} (hz : z ≤ 0) :
    |stefanInvKernel α β c₁ ε z| ≤ 3 * Real.sqrt (α * c₁) / β := by
  have h1 := abs_stefanInvKernel_le_of_nonpos hα hβ c₁ hε_mem.1 hz
  have h2 := abs_stefanInvP1_lt_of_mem_Ioo hα hβ hc₁ hε_mem
  have hsum : 2 * Real.sqrt (α * c₁) / β + Real.sqrt (α * c₁) / β =
      3 * Real.sqrt (α * c₁) / β := by ring
  linarith [hε_mem.2]

/-- $\varepsilon$-independent uniform bound $|\psi(z)| \le 3\sqrt{\alpha c_1}/\beta$ on
$[-s_r, 0]$ for $\varepsilon \in (0, \sqrt{\alpha c_1}/\beta)$. -/
theorem abs_stefanInvKernel_le_three_mul_sqrt_div_of_mem_Icc {sr z : ℝ}
    (hz : z ∈ Icc (-sr) 0) :
    |stefanInvKernel α β c₁ ε z| ≤ 3 * Real.sqrt (α * c₁) / β :=
  abs_stefanInvKernel_le_three_mul_sqrt_div hα hβ hc₁ hε_mem hz.2

end UniformHalfRangeBound

/-! ### 2. Forward and Inverse PDE-ODE Backstepping Operators -/

section BackstepOps

/-- Forward PDE-ODE Volterra backstepping transformation
$w(x) = h(x) - \frac{\beta}{\alpha}\int_x^s \phi(x - y) h(y)\,\mathrm{d}y - \phi(x - s) X$. -/
@[expose] noncomputable def stefanBackstepFwd (α β c₁ ε s : ℝ) (h : ℝ → ℝ) (X x : ℝ) : ℝ :=
  h x - (β / α) * (∫ y in x..s, stefanFwdKernel c₁ β ε (x - y) * h y) -
    stefanFwdKernel c₁ β ε (x - s) * X
theorem stefanBackstepFwd_def (α β c₁ ε s : ℝ) (h : ℝ → ℝ) (X : ℝ) :
    stefanBackstepFwd α β c₁ ε s h X = fun x ↦
      h x - (β / α) * (∫ y in x..s, stefanFwdKernel c₁ β ε (x - y) * h y) -
        stefanFwdKernel c₁ β ε (x - s) * X := rfl
@[simp, grind =] theorem stefanBackstepFwd_apply (α β c₁ ε s : ℝ) (h : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepFwd α β c₁ ε s h X x =
      h x - (β / α) * (∫ y in x..s, stefanFwdKernel c₁ β ε (x - y) * h y) -
        stefanFwdKernel c₁ β ε (x - s) * X := rfl
/-- Inverse PDE-ODE Volterra backstepping transformation
$h(x) = w(x) - \frac{\beta}{\alpha}\int_x^s \psi(x - y) w(y)\,\mathrm{d}y - \psi(x - s) X$. -/
@[expose] noncomputable def stefanBackstepInv (α β c₁ ε s : ℝ) (w : ℝ → ℝ) (X x : ℝ) : ℝ :=
  w x - (β / α) * (∫ y in x..s, stefanInvKernel α β c₁ ε (x - y) * w y) -
    stefanInvKernel α β c₁ ε (x - s) * X
theorem stefanBackstepInv_def (α β c₁ ε s : ℝ) (w : ℝ → ℝ) (X : ℝ) :
    stefanBackstepInv α β c₁ ε s w X = fun x ↦
      w x - (β / α) * (∫ y in x..s, stefanInvKernel α β c₁ ε (x - y) * w y) -
        stefanInvKernel α β c₁ ε (x - s) * X := rfl
@[simp, grind =] theorem stefanBackstepInv_apply (α β c₁ ε s : ℝ) (w : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepInv α β c₁ ε s w X x =
      w x - (β / α) * (∫ y in x..s, stefanInvKernel α β c₁ ε (x - y) * w y) -
        stefanInvKernel α β c₁ ε (x - s) * X := rfl
/-- Zero-state preservation for `stefanBackstepFwd`. -/
theorem stefanBackstepFwd_zero (α β c₁ ε s x : ℝ) :
    stefanBackstepFwd α β c₁ ε s 0 0 x = 0 := by simp
/-- Zero-state preservation for `stefanBackstepInv`. -/
theorem stefanBackstepInv_zero (α β c₁ ε s x : ℝ) :
    stefanBackstepInv α β c₁ ε s 0 0 x = 0 := by simp
/-- Scalar-multiplication linearity of `stefanBackstepFwd`. -/
theorem stefanBackstepFwd_smul (α β c₁ ε s a : ℝ) (h : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepFwd α β c₁ ε s (a • h) (a * X) x =
      a * stefanBackstepFwd α β c₁ ε s h X x := by
  rw [stefanBackstepFwd_apply, stefanBackstepFwd_apply, Pi.smul_apply, smul_eq_mul,
    show (fun y ↦ stefanFwdKernel c₁ β ε (x - y) * (a • h) y) =
      fun y ↦ a * (stefanFwdKernel c₁ β ε (x - y) * h y) from
        funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    intervalIntegral.integral_const_mul]; ring
/-- Negation linearity of `stefanBackstepFwd`. -/
theorem stefanBackstepFwd_neg (α β c₁ ε s : ℝ) (h : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepFwd α β c₁ ε s (-h) (-X) x = -stefanBackstepFwd α β c₁ ε s h X x := by
  simpa [neg_one_smul] using stefanBackstepFwd_smul α β c₁ ε s (-1) h X x
/-- Scalar-multiplication linearity of `stefanBackstepInv`. -/
theorem stefanBackstepInv_smul (α β c₁ ε s a : ℝ) (w : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepInv α β c₁ ε s (a • w) (a * X) x =
      a * stefanBackstepInv α β c₁ ε s w X x := by
  rw [stefanBackstepInv_apply, stefanBackstepInv_apply, Pi.smul_apply, smul_eq_mul,
    show (fun y ↦ stefanInvKernel α β c₁ ε (x - y) * (a • w) y) =
      fun y ↦ a * (stefanInvKernel α β c₁ ε (x - y) * w y) from
        funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    intervalIntegral.integral_const_mul]; ring
/-- Negation linearity of `stefanBackstepInv`. -/
theorem stefanBackstepInv_neg (α β c₁ ε s : ℝ) (w : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepInv α β c₁ ε s (-w) (-X) x = -stefanBackstepInv α β c₁ ε s w X x := by
  simpa [neg_one_smul] using stefanBackstepInv_smul α β c₁ ε s (-1) w X x
/-- Additive linearity of `stefanBackstepFwd` under interval integrability. -/
theorem stefanBackstepFwd_add {α β c₁ ε s : ℝ} {h₁ h₂ : ℝ → ℝ} {X₁ X₂ x : ℝ}
    (hi₁ : IntervalIntegrable (fun y ↦ stefanFwdKernel c₁ β ε (x - y) * h₁ y) volume x s)
    (hi₂ : IntervalIntegrable (fun y ↦ stefanFwdKernel c₁ β ε (x - y) * h₂ y) volume x s) :
    stefanBackstepFwd α β c₁ ε s (h₁ + h₂) (X₁ + X₂) x =
      stefanBackstepFwd α β c₁ ε s h₁ X₁ x + stefanBackstepFwd α β c₁ ε s h₂ X₂ x := by
  rw [stefanBackstepFwd_apply, stefanBackstepFwd_apply, stefanBackstepFwd_apply, Pi.add_apply,
    show (fun y ↦ stefanFwdKernel c₁ β ε (x - y) * (h₁ + h₂) y) =
      fun y ↦ stefanFwdKernel c₁ β ε (x - y) * h₁ y +
        stefanFwdKernel c₁ β ε (x - y) * h₂ y from funext fun _ ↦ mul_add _ _ _,
    intervalIntegral.integral_add hi₁ hi₂]; ring
/-- Subtractive linearity of `stefanBackstepFwd` under interval integrability. -/
theorem stefanBackstepFwd_sub {α β c₁ ε s : ℝ} {h₁ h₂ : ℝ → ℝ} {X₁ X₂ x : ℝ}
    (hi₁ : IntervalIntegrable (fun y ↦ stefanFwdKernel c₁ β ε (x - y) * h₁ y) volume x s)
    (hi₂ : IntervalIntegrable (fun y ↦ stefanFwdKernel c₁ β ε (x - y) * h₂ y) volume x s) :
    stefanBackstepFwd α β c₁ ε s (h₁ - h₂) (X₁ - X₂) x =
      stefanBackstepFwd α β c₁ ε s h₁ X₁ x - stefanBackstepFwd α β c₁ ε s h₂ X₂ x := by
  have hi₂_neg : IntervalIntegrable
      (fun y ↦ stefanFwdKernel c₁ β ε (x - y) * (-h₂) y) volume x s :=
    (show (fun y ↦ stefanFwdKernel c₁ β ε (x - y) * (-h₂) y) =
      -fun y ↦ stefanFwdKernel c₁ β ε (x - y) * h₂ y from funext fun _ ↦ mul_neg _ _) ▸ hi₂.neg
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    stefanBackstepFwd_add hi₁ hi₂_neg, stefanBackstepFwd_neg]
/-- Additive linearity of `stefanBackstepInv` under interval integrability. -/
theorem stefanBackstepInv_add {α β c₁ ε s : ℝ} {w₁ w₂ : ℝ → ℝ} {X₁ X₂ x : ℝ}
    (hi₁ : IntervalIntegrable (fun y ↦ stefanInvKernel α β c₁ ε (x - y) * w₁ y) volume x s)
    (hi₂ : IntervalIntegrable (fun y ↦ stefanInvKernel α β c₁ ε (x - y) * w₂ y) volume x s) :
    stefanBackstepInv α β c₁ ε s (w₁ + w₂) (X₁ + X₂) x =
      stefanBackstepInv α β c₁ ε s w₁ X₁ x + stefanBackstepInv α β c₁ ε s w₂ X₂ x := by
  rw [stefanBackstepInv_apply, stefanBackstepInv_apply, stefanBackstepInv_apply, Pi.add_apply,
    show (fun y ↦ stefanInvKernel α β c₁ ε (x - y) * (w₁ + w₂) y) =
      fun y ↦ stefanInvKernel α β c₁ ε (x - y) * w₁ y +
        stefanInvKernel α β c₁ ε (x - y) * w₂ y from funext fun _ ↦ mul_add _ _ _,
    intervalIntegral.integral_add hi₁ hi₂]; ring
/-- Subtractive linearity of `stefanBackstepInv` under interval integrability. -/
theorem stefanBackstepInv_sub {α β c₁ ε s : ℝ} {w₁ w₂ : ℝ → ℝ} {X₁ X₂ x : ℝ}
    (hi₁ : IntervalIntegrable (fun y ↦ stefanInvKernel α β c₁ ε (x - y) * w₁ y) volume x s)
    (hi₂ : IntervalIntegrable (fun y ↦ stefanInvKernel α β c₁ ε (x - y) * w₂ y) volume x s) :
    stefanBackstepInv α β c₁ ε s (w₁ - w₂) (X₁ - X₂) x =
      stefanBackstepInv α β c₁ ε s w₁ X₁ x - stefanBackstepInv α β c₁ ε s w₂ X₂ x := by
  have hi₂_neg : IntervalIntegrable
      (fun y ↦ stefanInvKernel α β c₁ ε (x - y) * (-w₂) y) volume x s :=
    (show (fun y ↦ stefanInvKernel α β c₁ ε (x - y) * (-w₂) y) =
      -fun y ↦ stefanInvKernel α β c₁ ε (x - y) * w₂ y from funext fun _ ↦ mul_neg _ _) ▸ hi₂.neg
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    stefanBackstepInv_add hi₁ hi₂_neg, stefanBackstepInv_neg]
/-- Pointwise congruence of `stefanBackstepFwd` on `Set.uIcc x s`. -/
theorem stefanBackstepFwd_congr_eqOn {α β c₁ ε s : ℝ} {h₁ h₂ : ℝ → ℝ} {X x : ℝ}
    (hEq : EqOn h₁ h₂ (uIcc x s)) :
    stefanBackstepFwd α β c₁ ε s h₁ X x = stefanBackstepFwd α β c₁ ε s h₂ X x := by
  rw [stefanBackstepFwd_apply, stefanBackstepFwd_apply, hEq left_mem_uIcc,
    integral_congr fun _ hy ↦ by rw [hEq hy]]
/-- Pointwise congruence of `stefanBackstepInv` on `Set.uIcc x s`. -/
theorem stefanBackstepInv_congr_eqOn {α β c₁ ε s : ℝ} {w₁ w₂ : ℝ → ℝ} {X x : ℝ}
    (hEq : EqOn w₁ w₂ (uIcc x s)) :
    stefanBackstepInv α β c₁ ε s w₁ X x = stefanBackstepInv α β c₁ ε s w₂ X x := by
  rw [stefanBackstepInv_apply, stefanBackstepInv_apply, hEq left_mem_uIcc,
    integral_congr fun _ hy ↦ by rw [hEq hy]]
/-- Right-interface evaluation of `stefanBackstepFwd` at $x = s$: $w(s) = h(s) + \varepsilon X$. -/
theorem stefanBackstepFwd_self (α β c₁ ε s : ℝ) (h : ℝ → ℝ) (X : ℝ) :
    stefanBackstepFwd α β c₁ ε s h X s = h s + ε * X := by simp [sub_neg_eq_add]
/-- Target moving-interface Dirichlet condition $w(s) = \varepsilon X$ when $h(s) = 0$. -/
theorem stefanBackstepFwd_self_of_eq_zero (α β c₁ ε s : ℝ) {h : ℝ → ℝ} (X : ℝ) (hhs : h s = 0) :
    stefanBackstepFwd α β c₁ ε s h X s = ε * X := by rw [stefanBackstepFwd_self, hhs, zero_add]
/-- Right-interface evaluation of `stefanBackstepInv` at $x = s$: $h(s) = w(s) - \varepsilon X$. -/
theorem stefanBackstepInv_self (α β c₁ ε s : ℝ) (w : ℝ → ℝ) (X : ℝ) :
    stefanBackstepInv α β c₁ ε s w X s = w s - ε * X := by simp
/-- Inverse interface vanishing $h(s) = 0$ when $w(s) = \varepsilon X$. -/
theorem stefanBackstepInv_self_of_eq (α β c₁ ε s : ℝ) {w : ℝ → ℝ} (X : ℝ) (hws : w s = ε * X) :
    stefanBackstepInv α β c₁ ε s w X s = 0 := by rw [stefanBackstepInv_self, hws, sub_self]

private lemma continuousOn_kernel_shift_integral {K u : ℝ → ℝ} {s : ℝ}
    (hK : Continuous K) (hs : 0 ≤ s) (hu : ContinuousOn u (Icc 0 s)) :
    ContinuousOn (fun x ↦ ∫ y in x..s, K (x - y) * u y) (Icc 0 s) :=
  continuousOn_integral_of_continuousOn
    ((hK.comp (continuous_snd.sub continuous_fst)).continuousOn.mul
      (hu.comp continuousOn_fst fun _ hp ↦ hp.1))
    continuousOn_id continuousOn_const (mapsTo_id _) fun _ _ ↦ ⟨hs, le_rfl⟩

/-- Continuity of `stefanBackstepFwd` on $[0, s]$ ($0 \le s$) for continuous $h$. -/
theorem continuousOn_stefanBackstepFwd (α β c₁ ε : ℝ) {s : ℝ} (hs : 0 ≤ s) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) (X : ℝ) :
    ContinuousOn (stefanBackstepFwd α β c₁ ε s h X) (Icc 0 s) :=
  (hh.sub (continuousOn_const.mul
    (continuousOn_kernel_shift_integral (continuous_stefanFwdKernel c₁ β ε) hs hh))).sub
    (((continuous_stefanFwdKernel c₁ β ε).comp
      (continuous_id.sub continuous_const)).mul continuous_const).continuousOn

/-- Continuity of `stefanBackstepInv` on $[0, s]$ ($0 \le s$) for continuous $w$. -/
theorem continuousOn_stefanBackstepInv (α β c₁ ε : ℝ) {s : ℝ} (hs : 0 ≤ s) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 s)) (X : ℝ) :
    ContinuousOn (stefanBackstepInv α β c₁ ε s w X) (Icc 0 s) :=
  (hw.sub (continuousOn_const.mul
    (continuousOn_kernel_shift_integral (continuous_stefanInvKernel α β c₁ ε) hs hw))).sub
    (((continuous_stefanInvKernel α β c₁ ε).comp
      (continuous_id.sub continuous_const)).mul continuous_const).continuousOn

end BackstepOps

section BackstepInversion

variable {α β c₁ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hε : 0 < ε)
  (hε_lt : ε < 2 * Real.sqrt (α * c₁) / β)
include hα hβ

private lemma stefanBackstepFwd_eq_shiftVolterraFwd (s : ℝ) (h : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepFwd α β c₁ ε s h X x =
      PaperLib.MeasureTheory.shiftVolterraFwd (fun z ↦ (β / α) * stefanFwdKernel c₁ β ε z)
        s h ((α / β) * X) x := by
  rw [stefanBackstepFwd_apply, PaperLib.MeasureTheory.shiftVolterraFwd_apply,
    show (fun σ ↦ (β / α) * stefanFwdKernel c₁ β ε (x - σ) * h σ) =
      fun σ ↦ (β / α) * (stefanFwdKernel c₁ β ε (x - σ) * h σ) from funext fun _ ↦ mul_assoc ..,
    intervalIntegral.integral_const_mul]
  congr 1
  field_simp [hα.ne', hβ.ne']

private lemma stefanBackstepInv_eq_shiftVolterraInv (s : ℝ) (w : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepInv α β c₁ ε s w X x =
      PaperLib.MeasureTheory.shiftVolterraInv (fun z ↦ -(β / α) * stefanInvKernel α β c₁ ε z)
        s w ((α / β) * X) x := by
  rw [stefanBackstepInv_apply, PaperLib.MeasureTheory.shiftVolterraInv_apply,
    show (fun σ ↦ -(β / α) * stefanInvKernel α β c₁ ε (x - σ) * w σ) =
      fun σ ↦ -(β / α) * (stefanInvKernel α β c₁ ε (x - σ) * w σ) from funext fun _ ↦ mul_assoc ..,
    intervalIntegral.integral_const_mul]
  have hmul : -(β / α) * stefanInvKernel α β c₁ ε (x - s) * (α / β * X) =
      -(stefanInvKernel α β c₁ ε (x - s) * X) := by
    field_simp [hα.ne', hβ.ne']
  rw [hmul]
  ring

include hc₁ hε hε_lt

private lemma isShiftVolterraInversePair_stefanScaled :
    PaperLib.MeasureTheory.IsShiftVolterraInversePair
      (fun z ↦ (β / α) * stefanFwdKernel c₁ β ε z)
      (fun z ↦ -(β / α) * stefanInvKernel α β c₁ ε z) := by
  rw [PaperLib.MeasureTheory.isShiftVolterraInversePair_iff]
  intro z
  have hres := stefanFwdKernel_add_stefanInvKernel_add_integral_comm_eq_zero hα hβ hc₁ hε hε_lt z
  rw [show (fun τ ↦ (β / α) * stefanFwdKernel c₁ β ε τ *
        (-(β / α) * stefanInvKernel α β c₁ ε (z - τ))) =
      fun τ ↦ -((β / α) * (β / α)) *
        (stefanFwdKernel c₁ β ε τ * stefanInvKernel α β c₁ ε (z - τ)) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]
  linear_combination (β / α) * hres

/-- Left-after-right mutual inversion: applying `stefanBackstepInv` to `stefanBackstepFwd`
recovers $h(x)$ whenever $h$ is continuous on `Set.uIcc x s` and
$0 < \varepsilon < 2\sqrt{\alpha c_1}/\beta$. -/
theorem stefanBackstepInv_stefanBackstepFwd {s : ℝ} {h : ℝ → ℝ} (X : ℝ) {x : ℝ}
    (hh : ContinuousOn h (uIcc x s)) :
    stefanBackstepInv α β c₁ ε s (stefanBackstepFwd α β c₁ ε s h X) X x = h x := by
  rw [stefanBackstepInv_eq_shiftVolterraInv hα hβ,
    show stefanBackstepFwd α β c₁ ε s h X =
      PaperLib.MeasureTheory.shiftVolterraFwd (fun z ↦ (β / α) * stefanFwdKernel c₁ β ε z)
        s h ((α / β) * X) from funext (stefanBackstepFwd_eq_shiftVolterraFwd hα hβ s h X)]
  exact PaperLib.MeasureTheory.shiftVolterraInv_shiftVolterraFwd
    (isShiftVolterraInversePair_stefanScaled hα hβ hc₁ hε hε_lt)
    (continuous_const.mul (continuous_stefanFwdKernel c₁ β ε))
    (continuous_const.mul (continuous_stefanInvKernel α β c₁ ε))
    ((α / β) * X) hh

/-- Right-after-left mutual inversion: applying `stefanBackstepFwd` to `stefanBackstepInv`
recovers $w(x)$ whenever $w$ is continuous on `Set.uIcc x s` and
$0 < \varepsilon < 2\sqrt{\alpha c_1}/\beta$. -/
theorem stefanBackstepFwd_stefanBackstepInv {s : ℝ} {w : ℝ → ℝ} (X : ℝ) {x : ℝ}
    (hw : ContinuousOn w (uIcc x s)) :
    stefanBackstepFwd α β c₁ ε s (stefanBackstepInv α β c₁ ε s w X) X x = w x := by
  rw [stefanBackstepFwd_eq_shiftVolterraFwd hα hβ,
    show stefanBackstepInv α β c₁ ε s w X =
      PaperLib.MeasureTheory.shiftVolterraInv (fun z ↦ -(β / α) * stefanInvKernel α β c₁ ε z)
        s w ((α / β) * X) from funext (stefanBackstepInv_eq_shiftVolterraInv hα hβ s w X)]
  exact PaperLib.MeasureTheory.shiftVolterraFwd_shiftVolterraInv
    (isShiftVolterraInversePair_stefanScaled hα hβ hc₁ hε hε_lt)
    (continuous_const.mul (continuous_stefanFwdKernel c₁ β ε))
    (continuous_const.mul (continuous_stefanInvKernel α β c₁ ε))
    ((α / β) * X) hw

/-- Equivalence on $[0, s]$ ($0 \le s$) between $w = \mathrm{stefanBackstepFwd}(h, X)$ and
$h = \mathrm{stefanBackstepInv}(w, X)$ for continuous profiles $h, w$. -/
theorem eqOn_stefanBackstepFwd_iff {s : ℝ} (hs : 0 ≤ s) {h w : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) (hw : ContinuousOn w (Icc 0 s)) (X : ℝ) :
    EqOn w (stefanBackstepFwd α β c₁ ε s h X) (Icc 0 s) ↔
      EqOn h (stefanBackstepInv α β c₁ ε s w X) (Icc 0 s) := by
  rw [show stefanBackstepFwd α β c₁ ε s h X =
      PaperLib.MeasureTheory.shiftVolterraFwd (fun z ↦ (β / α) * stefanFwdKernel c₁ β ε z)
        s h ((α / β) * X) from funext (stefanBackstepFwd_eq_shiftVolterraFwd hα hβ s h X),
    show stefanBackstepInv α β c₁ ε s w X =
      PaperLib.MeasureTheory.shiftVolterraInv (fun z ↦ -(β / α) * stefanInvKernel α β c₁ ε z)
        s w ((α / β) * X) from funext (stefanBackstepInv_eq_shiftVolterraInv hα hβ s w X)]
  exact PaperLib.MeasureTheory.eqOn_shiftVolterraFwd_iff
    (isShiftVolterraInversePair_stefanScaled hα hβ hc₁ hε hε_lt)
    (continuous_const.mul (continuous_stefanFwdKernel c₁ β ε))
    (continuous_const.mul (continuous_stefanInvKernel α β c₁ ε))
    ⟨hs, le_rfl⟩ hh hw ((α / β) * X)

end BackstepInversion

/-! ### 3. Spatial Derivatives and Target Boundary Identities -/

section SpatialDerivs

/-- First spatial derivative profile of `stefanBackstepFwd`:
$w_x(x) = h_x(x) - \frac{\beta\varepsilon}{\alpha} h(x) - \frac{c_1}{\alpha}\int_x^s h(y)\,
\mathrm{d}y - \frac{c_1}{\beta} X$. -/
@[expose] noncomputable def stefanBackstepFwdX (α β c₁ ε s : ℝ) (h hx : ℝ → ℝ) (X x : ℝ) : ℝ :=
  hx x - (β * ε / α) * h x - (c₁ / α) * (∫ y in x..s, h y) - (c₁ / β) * X
theorem stefanBackstepFwdX_def (α β c₁ ε s : ℝ) (h hx : ℝ → ℝ) (X : ℝ) :
    stefanBackstepFwdX α β c₁ ε s h hx X = fun x ↦
      hx x - (β * ε / α) * h x - (c₁ / α) * (∫ y in x..s, h y) - (c₁ / β) * X := rfl
@[simp, grind =] theorem stefanBackstepFwdX_apply (α β c₁ ε s : ℝ) (h hx : ℝ → ℝ) (X x : ℝ) :
    stefanBackstepFwdX α β c₁ ε s h hx X x =
      hx x - (β * ε / α) * h x - (c₁ / α) * (∫ y in x..s, h y) - (c₁ / β) * X := rfl

/-- Continuity of `stefanBackstepFwdX` on $[0, s]$ ($0 \le s$) for continuous $h$ and $h_x$. -/
theorem continuousOn_stefanBackstepFwdX (α β c₁ ε : ℝ) {s : ℝ} (hs : 0 ≤ s) {h hx : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) (hhx : ContinuousOn hx (Icc 0 s)) (X : ℝ) :
    ContinuousOn (stefanBackstepFwdX α β c₁ ε s h hx X) (Icc 0 s) :=
  ((hhx.sub (continuousOn_const.mul hh)).sub (continuousOn_const.mul
    ((continuousOn_kernel_shift_integral (K := fun _ ↦ (1 : ℝ)) continuous_const hs hh).congr
      fun _ _ ↦ by simp))).sub continuousOn_const

private lemma hasDerivAt_shift_sub_const {K : ℝ → ℝ} {d s x : ℝ} (hd : HasDerivAt K d (x - s)) :
    HasDerivAt (fun y ↦ K (y - s)) d x :=
  ((hd.comp x ((hasDerivAt_id' x).sub_const s)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one d)

private lemma hasDerivWithinAt_shift_lower {K K' v : ℝ → ℝ} {s x : ℝ}
    (hK : Continuous K) (hK' : Continuous K') (hd : ∀ z, HasDerivAt K (K' z) z)
    (hv : ContinuousOn v (Icc 0 s)) (hx : x ∈ Icc 0 s) :
    HasDerivWithinAt (fun y ↦ ∫ σ in y..s, K (y - σ) * v σ)
      (-K 0 * v x + ∫ σ in x..s, K' (x - σ) * v σ) (Icc 0 s) x := by
  simpa only [sub_self] using hasDerivWithinAt_integral_kernel_mul_lower
    (K := fun y σ ↦ K (y - σ)) (Kx := fun y σ ↦ K' (y - σ))
    (hK.comp (continuous_fst.sub continuous_snd)).continuousOn
    (hK'.comp (continuous_fst.sub continuous_snd)).continuousOn
    (fun y _ σ _ ↦ (hasDerivAt_shift_sub_const (hd (y - σ))).hasDerivWithinAt) hv
    ⟨hx.1.trans hx.2, le_rfl⟩ hx

/-- Relative first spatial derivative of `stefanBackstepFwd` within $[0, s]$ ($\beta > 0$). -/
theorem hasDerivWithinAt_stefanBackstepFwd (α : ℝ) {β : ℝ} (hβ : 0 < β) (c₁ ε : ℝ) {s : ℝ}
    {h hx : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 s)) (X : ℝ) {x : ℝ} (hx_mem : x ∈ Icc 0 s)
    (hhx : HasDerivWithinAt h (hx x) (Icc 0 s) x) :
    HasDerivWithinAt (stefanBackstepFwd α β c₁ ε s h X)
      (stefanBackstepFwdX α β c₁ ε s h hx X x) (Icc 0 s) x := by
  have hint := hasDerivWithinAt_shift_lower (continuous_stefanFwdKernel c₁ β ε)
    continuous_const (hasDerivAt_stefanFwdKernel c₁ β ε) hh hx_mem
  have hbnd := (hasDerivAt_shift_sub_const
    (hasDerivAt_stefanFwdKernel c₁ β ε (x - s))).mul_const X
  refine ((hhx.sub (hint.const_mul (β / α))).sub hbnd.hasDerivWithinAt).congr_deriv ?_
  rw [stefanFwdKernel_zero, intervalIntegral.integral_const_mul, stefanBackstepFwdX_apply]
  have hcancel : (β / α) * (c₁ * β⁻¹) = c₁ / α := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (c₁ * α⁻¹) * mul_inv_cancel₀ hβ.ne'
  calc hx x - β / α * (-(-ε) * h x + c₁ * β⁻¹ * ∫ σ in x..s, h σ) - c₁ * β⁻¹ * X
      = hx x - (β * ε / α) * h x - ((β / α) * (c₁ * β⁻¹)) * (∫ σ in x..s, h σ) -
          (c₁ / β) * X := by
        rw [div_eq_mul_inv c₁ β]
        ring
    _ = hx x - (β * ε / α) * h x - (c₁ / α) * (∫ y in x..s, h y) - (c₁ / β) * X := by
        rw [hcancel]

/-- Two-sided first spatial derivative of `stefanBackstepFwd` on $(0, s)$ ($\beta > 0$). -/
theorem hasDerivAt_stefanBackstepFwd (α : ℝ) {β : ℝ} (hβ : 0 < β) (c₁ ε : ℝ) {s : ℝ}
    {h hx : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 s)) (X : ℝ) {x : ℝ} (hx_mem : x ∈ Ioo 0 s)
    (hhx : HasDerivAt h (hx x) x) :
    HasDerivAt (stefanBackstepFwd α β c₁ ε s h X)
      (stefanBackstepFwdX α β c₁ ε s h hx X x) x :=
  (hasDerivWithinAt_stefanBackstepFwd α hβ c₁ ε hh X (Ioo_subset_Icc_self hx_mem)
    hhx.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx_mem.1 hx_mem.2)

/-- Relative second spatial derivative of `stefanBackstepFwd` within $[0, s]$: `stefanBackstepFwdX`
has relative derivative $h_{xx}(x) - \frac{\beta\varepsilon}{\alpha} h_x(x) + \frac{c_1}{\alpha}
h(x)$ within $[0, s]$. -/
theorem hasDerivWithinAt_stefanBackstepFwdX (α β c₁ ε : ℝ) {s : ℝ} {h hx hxx : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) (X : ℝ) {x : ℝ} (hx_mem : x ∈ Icc 0 s)
    (hhx : HasDerivWithinAt h (hx x) (Icc 0 s) x)
    (hhxx : HasDerivWithinAt hx (hxx x) (Icc 0 s) x) :
    HasDerivWithinAt (stefanBackstepFwdX α β c₁ ε s h hx X)
      (hxx x - (β * ε / α) * hx x + (c₁ / α) * h x) (Icc 0 s) x := by
  have hint : HasDerivWithinAt (fun y ↦ ∫ σ in y..s, h σ) (-h x) (Icc 0 s) x :=
    ((hasDerivWithinAt_shift_lower (K := fun _ ↦ (1 : ℝ)) (K' := fun _ ↦ (0 : ℝ))
      continuous_const continuous_const (fun z ↦ hasDerivAt_const z (1 : ℝ)) hh hx_mem).congr
      (fun _ _ ↦ by simp) (by simp)).congr_deriv (by simp)
  exact (((hhxx.sub (hhx.const_mul (β * ε / α))).sub
    (hint.const_mul (c₁ / α))).sub_const ((c₁ / β) * X)).congr_deriv (by ring)

/-- Two-sided second spatial derivative of `stefanBackstepFwd` on $(0, s)$: `stefanBackstepFwdX`
has derivative $h_{xx}(x) - \frac{\beta\varepsilon}{\alpha} h_x(x) + \frac{c_1}{\alpha} h(x)$ at
every $x \in (0, s)$. -/
theorem hasDerivAt_stefanBackstepFwdX (α β c₁ ε : ℝ) {s : ℝ} {h hx hxx : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) (X : ℝ) {x : ℝ} (hx_mem : x ∈ Ioo 0 s)
    (hhx : HasDerivAt h (hx x) x) (hhxx : HasDerivAt hx (hxx x) x) :
    HasDerivAt (stefanBackstepFwdX α β c₁ ε s h hx X)
      (hxx x - (β * ε / α) * hx x + (c₁ / α) * h x) x :=
  (hasDerivWithinAt_stefanBackstepFwdX α β c₁ ε hh X (Ioo_subset_Icc_self hx_mem)
    hhx.hasDerivWithinAt hhxx.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx_mem.1 hx_mem.2)

/-- Interior second derivative of `stefanBackstepFwd` in `deriv` form on $(0, s)$ ($\beta > 0$). -/
theorem hasDerivAt_deriv_stefanBackstepFwd (α : ℝ) {β : ℝ} (hβ : 0 < β) (c₁ ε : ℝ) {s : ℝ}
    {h hx hxx : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 s))
    (hh' : ∀ y ∈ Ioo 0 s, HasDerivAt h (hx y) y) (X : ℝ) {x : ℝ} (hx_mem : x ∈ Ioo 0 s)
    (hhxx : HasDerivAt hx (hxx x) x) :
    HasDerivAt (deriv (stefanBackstepFwd α β c₁ ε s h X))
      (hxx x - (β * ε / α) * hx x + (c₁ / α) * h x) x :=
  (hasDerivAt_stefanBackstepFwdX α β c₁ ε hh X hx_mem (hh' x hx_mem) hhxx).congr_of_eventuallyEq
    (by
      filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with y hy
      exact (hasDerivAt_stefanBackstepFwd α hβ c₁ ε hh X hy (hh' y hy)).deriv)

/-- Spatial integration-by-parts identity for the target PDE diffusion term: for $\alpha, \beta > 0$
and $x \in [0, s]$,
$\alpha(h_{xx}(x) - \frac{\beta\varepsilon}{\alpha}h_x(x) + \frac{c_1}{\alpha}h(x)) =
\alpha h_{xx}(x) - \beta \int_x^s \phi(x - y) h_{yy}(y)\,\mathrm{d}y +
\beta \phi(x - s) h_x(s) + c_1 h(s)$. -/
theorem mul_stefanBackstepFwdXX_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (c₁ ε : ℝ) {s : ℝ}
    {h hx hxx : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 s)) (hhx : ContinuousOn hx (Icc 0 s))
    (hdh : ∀ y ∈ Ioo 0 s, HasDerivAt h (hx y) y)
    (hdhx : ∀ y ∈ Ioo 0 s, HasDerivAt hx (hxx y) y)
    {x : ℝ} (hx_mem : x ∈ Icc 0 s) (hint_hxx : IntervalIntegrable hxx volume x s) :
    α * (hxx x - (β * ε / α) * hx x + (c₁ / α) * h x) =
      α * hxx x - β * (∫ y in x..s, stefanFwdKernel c₁ β ε (x - y) * hxx y) +
        β * stefanFwdKernel c₁ β ε (x - s) * hx s + c₁ * h s := by
  have hsub_uIcc : uIcc x s ⊆ Icc 0 s := uIcc_of_le hx_mem.2 ▸ Icc_subset_Icc_left hx_mem.1
  have hsub_Ioo : ∀ y ∈ Ioo (min x s) (max x s), y ∈ Ioo 0 s := fun y hy ↦ by
    rw [min_eq_left hx_mem.2, max_eq_right hx_mem.2] at hy
    exact ⟨lt_of_le_of_lt hx_mem.1 hy.1, hy.2⟩
  have hibp1 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun y ↦ stefanFwdKernel c₁ β ε (x - y))
    (v := hx) (u' := fun _ ↦ -(c₁ * β⁻¹)) (v' := hxx)
    (((continuous_stefanFwdKernel c₁ β ε).comp
      (continuous_const.sub continuous_id)).continuousOn)
    (hhx.mono hsub_uIcc)
    (fun y _ ↦ (((hasDerivAt_stefanFwdKernel c₁ β ε (x - y)).comp y
      ((hasDerivAt_const y x).sub (hasDerivAt_id y))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring))
    (fun y hy ↦ hdhx y (hsub_Ioo y hy))
    intervalIntegrable_const hint_hxx
  have hibp2 : (∫ y in x..s, hx y) = h s - h x :=
    integral_eq_sub_of_hasDerivAt_of_le hx_mem.2 (hh.mono (Icc_subset_Icc_left hx_mem.1))
      (fun y hy ↦ hdh y ⟨lt_of_le_of_lt hx_mem.1 hy.1, hy.2⟩)
      ((hhx.mono hsub_uIcc).intervalIntegrable)
  rw [show (fun y ↦ -(c₁ * β⁻¹) * hx y) = fun y ↦ -(c₁ * β⁻¹) * hx y from rfl,
    intervalIntegral.integral_const_mul, hibp2, sub_self, stefanFwdKernel_zero] at hibp1
  rw [hibp1]
  field_simp [hα.ne', hβ.ne']
  ring

/-- Right-interface evaluation of `stefanBackstepFwdX` at $x = s$:
$w_x(s) = h_x(s) - \frac{\beta\varepsilon}{\alpha} h(s) - \frac{c_1}{\beta} X$. -/
theorem stefanBackstepFwdX_self (α β c₁ ε s : ℝ) (h hx : ℝ → ℝ) (X : ℝ) :
    stefanBackstepFwdX α β c₁ ε s h hx X s = hx s - (β * ε / α) * h s - (c₁ / β) * X := by
  simp

/-- Right-interface evaluation of `stefanBackstepFwdX` when $h(s) = 0$:
$w_x(s) = h_x(s) - \frac{c_1}{\beta} X$. -/
theorem stefanBackstepFwdX_self_of_eq_zero (α β c₁ ε s : ℝ) {h : ℝ → ℝ} (hx : ℝ → ℝ) (X : ℝ)
    (hhs : h s = 0) :
    stefanBackstepFwdX α β c₁ ε s h hx X s = hx s - (c₁ / β) * X := by
  rw [stefanBackstepFwdX_self, hhs, mul_zero, sub_zero]

/-- Target moving-interface ODE identity: when $\beta > 0$ and $h(s) = 0$,
$-\beta h_x(s) = -c_1 X - \beta w_x(s)$. -/
theorem neg_beta_mul_hx_self_eq (α : ℝ) {β : ℝ} (hβ : 0 < β) (c₁ ε s : ℝ) {h : ℝ → ℝ}
    (hx : ℝ → ℝ) (X : ℝ) (hhs : h s = 0) :
    -β * hx s = -c₁ * X - β * stefanBackstepFwdX α β c₁ ε s h hx X s := by
  rw [stefanBackstepFwdX_self_of_eq_zero α β c₁ ε s hx X hhs]
  field_simp [hβ.ne']
  ring

/-- Left-boundary evaluation of `stefanBackstepFwdX` at $x = 0$: when $k > 0$,
$h_x(0) = -h_2 / k$, and $h_3 = -h_2 - c_1\left(\frac{k}{\alpha}\int_0^s h(y)\,\mathrm{d}y +
\frac{k}{\beta} X\right)$, one has $w_x(0) = \frac{h_3}{k} - \frac{\beta\varepsilon}{\alpha} h(0)$.
-/
theorem stefanBackstepFwdX_zero_eq (α β c₁ ε s : ℝ) {k h₂ h₃ : ℝ} (hk : 0 < k) {h hx : ℝ → ℝ}
    (X : ℝ) (hhx0 : hx 0 = -h₂ / k)
    (hh₃ : h₃ = -h₂ - c₁ * ((k / α) * (∫ y in (0 : ℝ)..s, h y) + (k / β) * X)) :
    stefanBackstepFwdX α β c₁ ε s h hx X 0 = h₃ / k - (β * ε / α) * h 0 := by
  rw [stefanBackstepFwdX_apply, hhx0, hh₃]
  field_simp [hk.ne']
  ring

/-- Target left-boundary Robin/Volterra identity at $x = 0$: in the underdamped gain regime on
$[0, s]$ ($0 \le s$), substituting $h(0) = \mathrm{stefanBackstepInv}(w, X)(0)$ into
`stefanBackstepFwdX_zero_eq` yields
$w_x(0) = \frac{h_3}{k} - \frac{\beta}{\alpha}\varepsilon\,\mathrm{stefanBackstepInv}(w, X)(0)$. -/
theorem stefanBackstepFwdX_zero_eq_tarBC2 {α β c₁ ε s k h₂ h₃ : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hε_lt : ε < 2 * Real.sqrt (α * c₁) / β) (hs : 0 ≤ s) {h hx : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) (X : ℝ) (hhx0 : hx 0 = -h₂ / k)
    (hh₃ : h₃ = -h₂ - c₁ * ((k / α) * (∫ y in (0 : ℝ)..s, h y) + (k / β) * X)) :
    stefanBackstepFwdX α β c₁ ε s h hx X 0 =
      h₃ / k - (β / α) * ε *
        stefanBackstepInv α β c₁ ε s (stefanBackstepFwd α β c₁ ε s h X) X 0 := by
  rw [stefanBackstepInv_stefanBackstepFwd hα hβ hc₁ hε hε_lt X (uIcc_of_le hs ▸ hh),
    stefanBackstepFwdX_zero_eq α β c₁ ε s hk X hhx0 hh₃]
  ring

end SpatialDerivs

/-! ### 4. Two-Sided $L^2([0, s]) \times \mathbb{R}$ Norm Bounds -/

section L2Bounds

/-- Explicit positive constant bounding the coupled $L^2([0, s]) \times \mathbb{R}$ squared norm
of `stefanBackstepFwd` uniformly for $0 \le s \le s_r$. -/
@[expose] noncomputable def stefanBackstepFwdL2Const (α β c₁ ε sr : ℝ) : ℝ :=
  3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (c₁ * β⁻¹ * sr + ε) ^ 2
theorem stefanBackstepFwdL2Const_def (α β c₁ ε sr : ℝ) : stefanBackstepFwdL2Const α β c₁ ε sr =
    3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (c₁ * β⁻¹ * sr + ε) ^ 2 := rfl
@[simp, grind =] theorem stefanBackstepFwdL2Const_apply (α β c₁ ε sr : ℝ) :
    stefanBackstepFwdL2Const α β c₁ ε sr =
      3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (c₁ * β⁻¹ * sr + ε) ^ 2 := rfl
/-- Strict positivity of `stefanBackstepFwdL2Const` for $s_r \ge 0$. -/
theorem stefanBackstepFwdL2Const_pos (α β c₁ ε : ℝ) {sr : ℝ} (hsr : 0 ≤ sr) :
    0 < stefanBackstepFwdL2Const α β c₁ ε sr := by rw [stefanBackstepFwdL2Const_apply]; positivity
/-- Explicit positive constant bounding the coupled $L^2([0, s]) \times \mathbb{R}$ squared norm
of `stefanBackstepInv` uniformly for $0 \le s \le s_r$. -/
@[expose] noncomputable def stefanBackstepInvL2Const (α β c₁ ε sr : ℝ) : ℝ :=
  3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (|stefanInvP1 α β c₁ ε| + ε) ^ 2
theorem stefanBackstepInvL2Const_def (α β c₁ ε sr : ℝ) : stefanBackstepInvL2Const α β c₁ ε sr =
    3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (|stefanInvP1 α β c₁ ε| + ε) ^ 2 := rfl
@[simp, grind =] theorem stefanBackstepInvL2Const_apply (α β c₁ ε sr : ℝ) :
    stefanBackstepInvL2Const α β c₁ ε sr =
      3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (|stefanInvP1 α β c₁ ε| + ε) ^ 2 := rfl
/-- Strict positivity of `stefanBackstepInvL2Const` for $s_r \ge 0$. -/
theorem stefanBackstepInvL2Const_pos (α β c₁ ε : ℝ) {sr : ℝ} (hsr : 0 ≤ sr) :
    0 < stefanBackstepInvL2Const α β c₁ ε sr := by rw [stefanBackstepInvL2Const_apply]; positivity
/-- Explicit $\varepsilon$-independent positive constant bounding the coupled $L^2([0, s]) \times
\mathbb{R}$ squared norm of `stefanBackstepInv` uniformly for $0 \le s \le s_r$ and
$\varepsilon \in (0, \sqrt{\alpha c_1}/\beta)$. -/
@[expose] noncomputable def stefanBackstepInvUniformL2Const (α β c₁ sr : ℝ) : ℝ :=
  3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (3 * Real.sqrt (α * c₁) / β) ^ 2
theorem stefanBackstepInvUniformL2Const_def (α β c₁ sr : ℝ) :
    stefanBackstepInvUniformL2Const α β c₁ sr =
      3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (3 * Real.sqrt (α * c₁) / β) ^ 2 := rfl
@[simp, grind =] theorem stefanBackstepInvUniformL2Const_apply (α β c₁ sr : ℝ) :
    stefanBackstepInvUniformL2Const α β c₁ sr =
      3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * (3 * Real.sqrt (α * c₁) / β) ^ 2 := rfl
/-- Strict positivity of `stefanBackstepInvUniformL2Const` for $s_r \ge 0$. -/
theorem stefanBackstepInvUniformL2Const_pos (α β c₁ : ℝ) {sr : ℝ} (hsr : 0 ≤ sr) :
    0 < stefanBackstepInvUniformL2Const α β c₁ sr := by
  rw [stefanBackstepInvUniformL2Const_apply]; positivity

private lemma integral_sq_nonneg_Icc {s : ℝ} (hs : 0 ≤ s) (u : ℝ → ℝ) :
    0 ≤ ∫ x in (0 : ℝ)..s, u x ^ 2 :=
  intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _

private lemma integral_backstep_op_sq_add_sq_le {α β s sr B X : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ sr) (hB : 0 ≤ B) {K u : ℝ → ℝ}
    (hK : Continuous K) (hu : ContinuousOn u (Icc 0 s))
    (hK_bd : ∀ z ∈ Icc (-sr) 0, |K z| ≤ B) :
    (∫ x in (0 : ℝ)..s, (u x - (β / α) * (∫ y in x..s, K (x - y) * u y) - K (x - s) * X) ^ 2) +
        X ^ 2 ≤
      (3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * B ^ 2) * ((∫ x in (0 : ℝ)..s, u x ^ 2) + X ^ 2) := by
  set U := ∫ x in (0 : ℝ)..s, u x ^ 2
  set F : ℝ → ℝ := fun x ↦ u x - (β / α) * (∫ y in x..s, K (x - y) * u y) - K (x - s) * X
  have hF : ContinuousOn F (Icc 0 s) :=
    (hu.sub (continuousOn_const.mul (continuousOn_kernel_shift_integral hK hs hu))).sub
      ((hK.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn
  have hK_sq : ∀ z ∈ Icc (-s) 0, K z ^ 2 ≤ B ^ 2 := fun z hz ↦ by
    have hmem : z ∈ Icc (-sr) 0 := ⟨by linarith [hz.1], hz.2⟩
    have habs := hK_bd z hmem
    nlinarith [sq_abs (K z), abs_nonneg (K z)]
  have hpt : ∀ x ∈ Icc 0 s,
      F x ^ 2 ≤ 3 * (u x ^ 2 + (β / α) ^ 2 * s * B ^ 2 * U + B ^ 2 * X ^ 2) := fun x hx ↦ by
    have hKx : ContinuousOn (fun y ↦ K (x - y)) (Icc x s) :=
      (hK.comp (continuous_const.sub continuous_id)).continuousOn
    have hux : ContinuousOn u (Icc x s) := hu.mono (Icc_subset_Icc_left hx.1)
    have hKu_int : IntervalIntegrable (fun y ↦ K (x - y) * u y) volume x s :=
      (hKx.mul hux).intervalIntegrable_of_Icc hx.2
    have hKu2_int : IntervalIntegrable (fun y ↦ (K (x - y) * u y) ^ 2) volume x s :=
      ((hKx.mul hux).pow 2).intervalIntegrable_of_Icc hx.2
    have hu2_int : IntervalIntegrable (fun y ↦ u y ^ 2) volume x s :=
      (hux.pow 2).intervalIntegrable_of_Icc hx.2
    have hmono : (∫ y in x..s, (K (x - y) * u y) ^ 2) ≤ B ^ 2 * ∫ y in x..s, u y ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on hx.2 hKu2_int (hu2_int.const_mul (B ^ 2)) fun y hy ↦ by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (hK_sq (x - y) ⟨by linarith [hx.1, hy.2], by linarith [hy.1]⟩) (sq_nonneg _)
    have hsub : (∫ y in x..s, u y ^ 2) ≤ U := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (((hu.mono (Icc_subset_Icc_right hx.2)).pow 2).intervalIntegrable_of_Icc hx.1) hu2_int
      simp only [Pi.pow_apply] at hadj
      linarith [integral_sq_nonneg_Icc hx.1 u, hadj]
    have hcs : (∫ y in x..s, K (x - y) * u y) ^ 2 ≤ s * B ^ 2 * U := by
      have h1 := sq_integral_le_sub_mul_integral_sq hx.2 hKu_int hKu2_int
      have h2 : (s - x) * (∫ y in x..s, (K (x - y) * u y) ^ 2) ≤ (s - x) * (B ^ 2 * U) :=
        mul_le_mul_of_nonneg_left
          (hmono.trans (mul_le_mul_of_nonneg_left hsub (sq_nonneg B))) (sub_nonneg.mpr hx.2)
      have h3 : (s - x) * (B ^ 2 * U) ≤ s * B ^ 2 * U := by
        have hBU : 0 ≤ B ^ 2 * U := mul_nonneg (sq_nonneg B) (integral_sq_nonneg_Icc hs u)
        nlinarith [hx.1]
      linarith
    have hterm2 : ((β / α) * ∫ y in x..s, K (x - y) * u y) ^ 2 ≤
        (β / α) ^ 2 * s * B ^ 2 * U := by
      rw [mul_pow, mul_assoc ((β / α) ^ 2), mul_assoc ((β / α) ^ 2)]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have hterm3 : (K (x - s) * X) ^ 2 ≤ B ^ 2 * X ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (hK_sq (x - s) ⟨by linarith [hx.1], by linarith [hx.2]⟩) (sq_nonneg X)
    set A₁ := u x
    set A₂ := (β / α) * ∫ y in x..s, K (x - y) * u y
    set A₃ := K (x - s) * X
    change (A₁ - A₂ - A₃) ^ 2 ≤ _
    nlinarith [sq_nonneg (A₁ + A₂), sq_nonneg (A₁ + A₃), sq_nonneg (A₂ - A₃)]
  have hu2_0s : IntervalIntegrable (fun x ↦ u x ^ 2) volume 0 s :=
    (hu.pow 2).intervalIntegrable_of_Icc hs
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (β / α) ^ 2 * s * B ^ 2 * U) volume 0 s :=
    intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun _ : ℝ ↦ B ^ 2 * X ^ 2) volume 0 s :=
    intervalIntegrable_const
  have hint := integral_mono_on (μ := volume) hs ((hF.pow 2).intervalIntegrable_of_Icc hs)
    (((hu2_0s.add hc1).add hc2).const_mul 3) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hu2_0s.add hc1) hc2,
    intervalIntegral.integral_add hu2_0s hc1, intervalIntegral.integral_const,
    intervalIntegral.integral_const] at hint
  simp only [Pi.pow_apply, sub_zero, smul_eq_mul] at hint
  dsimp only [F] at hint
  change (∫ x in (0 : ℝ)..s, F x ^ 2) + X ^ 2 ≤
    (3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * B ^ 2) * (U + X ^ 2)
  have hint' : ∫ x in (0 : ℝ)..s, F x ^ 2 ≤
      3 * (U + s * ((β / α) ^ 2 * s * B ^ 2 * U) + s * (B ^ 2 * X ^ 2)) := hint
  have hU_nn : 0 ≤ U := integral_sq_nonneg_Icc hs u
  have hs2 : s ^ 2 ≤ sr ^ 2 := pow_le_pow_left₀ hs hsr 2
  have hsr_nn : 0 ≤ sr := hs.trans hsr
  set C := 3 + 3 * ((β / α) ^ 2 * sr ^ 2 + sr) * B ^ 2
  have hcU : 3 + 3 * (β / α) ^ 2 * s ^ 2 * B ^ 2 ≤ C := by
    have h1 : (β / α) ^ 2 * s ^ 2 ≤ (β / α) ^ 2 * sr ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
    have h2 : (β / α) ^ 2 * s ^ 2 * B ^ 2 ≤ ((β / α) ^ 2 * sr ^ 2 + sr) * B ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
    linarith
  have hcX : 1 + 3 * s * B ^ 2 ≤ C := by
    have h1 : 0 ≤ (β / α) ^ 2 * sr ^ 2 := by positivity
    have h2 : s * B ^ 2 ≤ ((β / α) ^ 2 * sr ^ 2 + sr) * B ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
    linarith
  have hU_term := mul_le_mul_of_nonneg_right hcU hU_nn
  have hX_term := mul_le_mul_of_nonneg_right hcX (sq_nonneg X)
  have hring : 3 * (U + s * ((β / α) ^ 2 * s * B ^ 2 * U) + s * (B ^ 2 * X ^ 2)) + X ^ 2 =
      (3 + 3 * (β / α) ^ 2 * s ^ 2 * B ^ 2) * U + (1 + 3 * s * B ^ 2) * X ^ 2 := by ring
  linarith [hint']

/-- Forward coupled $L^2([0, s]) \times \mathbb{R}$ norm bound for $0 \le s \le s_r$, $\beta > 0$,
$c_1 \ge 0$, and $\varepsilon \ge 0$. -/
theorem integral_stefanBackstepFwd_sq_add_sq_le (α : ℝ) {β c₁ ε s sr : ℝ}
    (hβ : 0 < β) (hc₁ : 0 ≤ c₁) (hε : 0 ≤ ε) (hs : 0 ≤ s) (hsr : s ≤ sr)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 s)) (X : ℝ) :
    (∫ x in (0 : ℝ)..s, stefanBackstepFwd α β c₁ ε s h X x ^ 2) + X ^ 2 ≤
      stefanBackstepFwdL2Const α β c₁ ε sr * ((∫ x in (0 : ℝ)..s, h x ^ 2) + X ^ 2) := by
  have hsr_nn : 0 ≤ sr := hs.trans hsr
  have hB : 0 ≤ c₁ * β⁻¹ * sr + ε :=
    add_nonneg (mul_nonneg (mul_nonneg hc₁ (inv_nonneg.mpr hβ.le)) hsr_nn) hε
  exact integral_backstep_op_sq_add_sq_le hs hsr hB (continuous_stefanFwdKernel c₁ β ε) hh
    fun z hz ↦ abs_stefanFwdKernel_le_of_mem_Icc hβ hc₁ hε hz

/-- Inverse coupled $L^2([0, s]) \times \mathbb{R}$ norm bound for $0 \le s \le s_r$ and
$\alpha, \beta, \varepsilon > 0$. -/
theorem integral_stefanBackstepInv_sq_add_sq_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (c₁ : ℝ)
    {ε s sr : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (hsr : s ≤ sr)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 s)) (X : ℝ) :
    (∫ x in (0 : ℝ)..s, stefanBackstepInv α β c₁ ε s w X x ^ 2) + X ^ 2 ≤
      stefanBackstepInvL2Const α β c₁ ε sr * ((∫ x in (0 : ℝ)..s, w x ^ 2) + X ^ 2) := by
  have hB : 0 ≤ |stefanInvP1 α β c₁ ε| + ε := add_nonneg (abs_nonneg _) hε.le
  exact integral_backstep_op_sq_add_sq_le hs hsr hB (continuous_stefanInvKernel α β c₁ ε) hw
    fun z hz ↦ abs_stefanInvKernel_le_of_mem_Icc hα hβ c₁ hε hz

/-- Reverse coupled $L^2([0, s]) \times \mathbb{R}$ norm bound recovering $\|h\|_{L^2}^2 + X^2$
from `stefanBackstepFwd` in the underdamped gain regime ($0 \le s \le s_r$). -/
theorem integral_sq_add_sq_le_stefanBackstepFwd {α β c₁ ε s sr : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hε_lt : ε < 2 * Real.sqrt (α * c₁) / β) (hs : 0 ≤ s) (hsr : s ≤ sr)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 s)) (X : ℝ) :
    (∫ x in (0 : ℝ)..s, h x ^ 2) + X ^ 2 ≤
      stefanBackstepInvL2Const α β c₁ ε sr *
        ((∫ x in (0 : ℝ)..s, stefanBackstepFwd α β c₁ ε s h X x ^ 2) + X ^ 2) := by
  have hcongr : (∫ x in (0 : ℝ)..s, h x ^ 2) =
      ∫ x in (0 : ℝ)..s,
        stefanBackstepInv α β c₁ ε s (stefanBackstepFwd α β c₁ ε s h X) X x ^ 2 :=
    integral_congr fun x hx ↦ by
      have hmem : uIcc x s ⊆ Icc 0 s :=
        uIcc_subset_Icc (uIcc_of_le hs ▸ hx) ⟨hs, le_rfl⟩
      rw [stefanBackstepInv_stefanBackstepFwd hα hβ hc₁ hε hε_lt X (hh.mono hmem)]
  rw [hcongr]
  exact integral_stefanBackstepInv_sq_add_sq_le hα hβ c₁ hε hs hsr
    (continuousOn_stefanBackstepFwd α β c₁ ε hs hh X) X

/-- Reverse coupled $L^2([0, s]) \times \mathbb{R}$ norm bound recovering $\|w\|_{L^2}^2 + X^2$
from `stefanBackstepInv` in the underdamped gain regime ($0 \le s \le s_r$). -/
theorem integral_sq_add_sq_le_stefanBackstepInv {α β c₁ ε s sr : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hε_lt : ε < 2 * Real.sqrt (α * c₁) / β) (hs : 0 ≤ s) (hsr : s ≤ sr)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 s)) (X : ℝ) :
    (∫ x in (0 : ℝ)..s, w x ^ 2) + X ^ 2 ≤
      stefanBackstepFwdL2Const α β c₁ ε sr *
        ((∫ x in (0 : ℝ)..s, stefanBackstepInv α β c₁ ε s w X x ^ 2) + X ^ 2) := by
  have hcongr : (∫ x in (0 : ℝ)..s, w x ^ 2) =
      ∫ x in (0 : ℝ)..s,
        stefanBackstepFwd α β c₁ ε s (stefanBackstepInv α β c₁ ε s w X) X x ^ 2 :=
    integral_congr fun x hx ↦ by
      have hmem : uIcc x s ⊆ Icc 0 s :=
        uIcc_subset_Icc (uIcc_of_le hs ▸ hx) ⟨hs, le_rfl⟩
      rw [stefanBackstepFwd_stefanBackstepInv hα hβ hc₁ hε hε_lt X (hw.mono hmem)]
  rw [hcongr]
  exact integral_stefanBackstepFwd_sq_add_sq_le α hβ hc₁.le hε.le hs hsr
    (continuousOn_stefanBackstepInv α β c₁ ε hs hw X) X

/-- $\varepsilon$-independent inverse coupled $L^2([0, s]) \times \mathbb{R}$ norm bound for
$0 \le s \le s_r$ and $\varepsilon \in (0, \sqrt{\alpha c_1}/\beta)$. -/
theorem integral_stefanBackstepInv_sq_add_sq_le_uniform {α β c₁ ε s sr : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hε_mem : ε ∈ Ioo 0 (Real.sqrt (α * c₁) / β)) (hs : 0 ≤ s) (hsr : s ≤ sr)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 s)) (X : ℝ) :
    (∫ x in (0 : ℝ)..s, stefanBackstepInv α β c₁ ε s w X x ^ 2) + X ^ 2 ≤
      stefanBackstepInvUniformL2Const α β c₁ sr * ((∫ x in (0 : ℝ)..s, w x ^ 2) + X ^ 2) := by
  have hB : 0 ≤ 3 * Real.sqrt (α * c₁) / β := by positivity
  exact integral_backstep_op_sq_add_sq_le hs hsr hB (continuous_stefanInvKernel α β c₁ ε) hw
    fun z hz ↦ abs_stefanInvKernel_le_three_mul_sqrt_div_of_mem_Icc hα hβ hc₁ hε_mem hz

end L2Bounds

/-! ### 5. Non-Vacuity and Gain-Regime Sharpness Checks -/

/-- Concrete non-vacuity witness in the underdamped Stefan gain regime: at $\alpha = \beta = c_1 =
\varepsilon = s = 1$ with $h(x) = 1 - x$ ($h(1) = 0$) and $X = 1$, the gain condition holds,
$\omega = \sqrt{3} / 2 > 0$, $w(1) = 1$, and `stefanBackstepInv` recovers $h(0) = 1$. -/
theorem stefanBackstep_gain_regime_witness :
    (1 : ℝ) < 2 * Real.sqrt (1 * 1) / 1 ∧
      stefanInvOmega 1 1 1 1 = Real.sqrt 3 / 2 ∧
      0 < stefanInvOmega 1 1 1 1 ∧
      stefanBackstepFwd 1 1 1 1 1 (fun x ↦ 1 - x) 1 1 = 1 ∧
      stefanBackstepInv 1 1 1 1 1
        (stefanBackstepFwd 1 1 1 1 1 (fun x ↦ 1 - x) 1) 1 0 = 1 := by
  have hlt : (1 : ℝ) < 2 * Real.sqrt (1 * 1) / 1 := by norm_num
  have hω : stefanInvOmega 1 1 1 1 = Real.sqrt 3 / 2 := by
    rw [stefanInvOmega_apply, show ((4 * 1 * 1 - (1 * 1) ^ 2) / (4 * 1 ^ 2) : ℝ) = 3 / 4 by
      norm_num, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 from by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨hlt, hω, stefanInvOmega_pos one_pos one_pos one_pos one_pos hlt, ?_, ?_⟩
  · rw [stefanBackstepFwd_self_of_eq_zero 1 1 1 1 1 1 (by ring)]
    ring
  · exact (stefanBackstepInv_stefanBackstepFwd one_pos one_pos one_pos one_pos hlt (s := 1)
      (h := fun x ↦ 1 - x) 1 (x := 0)
      (continuous_const.fun_sub continuous_id').continuousOn).trans (by ring)

/-- Sharpness of the upper gain bound $\varepsilon < 2\sqrt{\alpha c_1}/\beta$: at the critical
value $\varepsilon = 2$ for $\alpha = \beta = c_1 = 1$, the oscillation frequency vanishes
($\omega = 0$). -/
theorem stefanInvOmega_eq_zero_at_critical_eps :
    stefanInvOmega 1 1 1 2 = 0 ∧ ¬ 0 < stefanInvOmega 1 1 1 2 := by
  have h0 : stefanInvOmega 1 1 1 2 = 0 := by
    rw [stefanInvOmega_apply]
    norm_num
  exact ⟨h0, by rw [h0]; exact lt_irrefl 0⟩

end Papers.arxiv_2210_01454
