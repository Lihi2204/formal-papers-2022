module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Nakao, Jiajie Chen, Jingmei Qiu, "An
   Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for solving convection and
   convection-diffusion equations", arXiv:2204.03682v1, https://arxiv.org/abs/2204.03682v1, DOI:
   https://doi.org/10.1016/j.jcp.2022.111589. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03682.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Analytical Solutions and Conservation Properties for the Section 4 Benchmarks

Exact PDE verification (`HasDerivAt`), spatial periodicity (`Function.Periodic`),
divergence-free velocity fields, `modifiedFlux` cancellation, and 1D/2D Fokker–Planck
Maxwellian equilibria, Gaussian moments, and mixture macro-parameter conservation for
Examples 1–8 and 10–15 in Section 4 (see `ViscousBurgers` for Example 9).

## Main declarations

- Pure 1D convection (`ELRKFV_paper.tex:662-741`): `sol1DTransportConst`,
  `sol1DTransportVarSpace`, `sol1DTransportVarSpaceExt`, `sol1DTransportVarTime`.
- Pure 2D convection (`ELRKFV_paper.tex:797-956`): `sol2DTransportConst`, `rigidVelocity`,
  `sol2DRigidBody`, `rigidBodyNonSymInit`, `rigidBodySquareInit`, `swirlVelX`, `swirlVelY`,
  `swirlTimeCoeff`, `cosineBell2D`, `levequeDiskInit`.
- 1D convection-diffusion (`ELRKFV_paper.tex:1043-1211`): `sol1DCDConst`, `sol1DCDVar`,
  `sol1DCDVarSource`, `maxwellian1D`.
- 2D convection-diffusion (`ELRKFV_paper.tex:1279-1519`): `sol2DCDConst`, `sol2DCDRigidBody`,
  `sol2DCDRigidBodySource`, `sol2DViscousBurgers`, `sol2DViscousBurgersSource`, `maxwellian2D`.
-/

public section

namespace Papers.arxiv_2204_03682

open Real Set MeasureTheory Filter
open scoped ContDiff Topology NNReal

section OneDHyperbolic

/-! ### Example 1: 1D transport with constant coefficient (`\label{1Dtransport_constant}`) -/

/-- Exact solution `u(x, t) = sin (x - t)` for 1D constant-coefficient transport. -/
noncomputable def sol1DTransportConst (x t : ℝ) : ℝ :=
  Real.sin (x - t)

lemma sol1DTransportConst_def (x t : ℝ) :
    sol1DTransportConst x t = Real.sin (x - t) := by rfl

@[simp, grind =] lemma sol1DTransportConst_apply (x t : ℝ) :
    sol1DTransportConst x t = Real.sin (x - t) := by rfl

/-- Spatial `2 * π`-periodicity of `sol1DTransportConst`. -/
theorem sol1DTransportConst_periodic (t : ℝ) :
    Function.Periodic (fun x ↦ sol1DTransportConst x t) (2 * Real.pi) := by
  intro x
  simp only [sol1DTransportConst_apply]
  have : x + 2 * Real.pi - t = (x - t) + 2 * Real.pi := by ring
  rw [this, Real.sin_add_two_pi]

/-- Exact time derivative of `sol1DTransportConst`. -/
theorem hasDerivAt_t_sol1DTransportConst (x t : ℝ) :
    HasDerivAt (fun s ↦ sol1DTransportConst x s) (-Real.cos (x - t)) t := by
  have hx : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t :=
    (hasDerivAt_id' t).const_sub x
  simpa [sol1DTransportConst_def, mul_neg, mul_one] using hx.sin

/-- Exact spatial derivative of `sol1DTransportConst`. -/
theorem hasDerivAt_x_sol1DTransportConst (x t : ℝ) :
    HasDerivAt (fun y ↦ sol1DTransportConst y t) (Real.cos (x - t)) x := by
  have hy : HasDerivAt (fun y : ℝ ↦ y - t) 1 x :=
    (hasDerivAt_id' x).sub_const t
  simpa [sol1DTransportConst_def] using hy.sin

/-- `sol1DTransportConst` satisfies `u_t + u_x = 0` everywhere. -/
theorem sol1DTransportConst_pde (x t : ℝ) :
    deriv (fun s ↦ sol1DTransportConst x s) t +
      deriv (fun y ↦ sol1DTransportConst y t) x = 0 := by
  rw [(hasDerivAt_t_sol1DTransportConst x t).deriv,
    (hasDerivAt_x_sol1DTransportConst x t).deriv]
  ring

/-- Exact characteristic tracing (`ν = 1`) annihilates the modified flux `f(u) - ν u`. -/
theorem modifiedFlux_linear_unit (u : ℝ) :
    modifiedFlux (fun v ↦ v) 1 u = 0 := by
  simp [modifiedFlux_apply]

/-! ### Example 2: 1D variable-coefficient transport (`\label{1Dtransport_variablespace}`) -/

/-- Exact solution `u(x, t) = sin (2 arctan (exp (-t) * tan (x / 2))) / sin x` for 1D variable
transport. -/
noncomputable def sol1DTransportVarSpace (x t : ℝ) : ℝ :=
  Real.sin (2 * Real.arctan (Real.exp (-t) * Real.tan (x / 2))) / Real.sin x

lemma sol1DTransportVarSpace_def (x t : ℝ) :
    sol1DTransportVarSpace x t =
      Real.sin (2 * Real.arctan (Real.exp (-t) * Real.tan (x / 2))) / Real.sin x := by rfl

@[simp, grind =] lemma sol1DTransportVarSpace_apply (x t : ℝ) :
    sol1DTransportVarSpace x t =
      Real.sin (2 * Real.arctan (Real.exp (-t) * Real.tan (x / 2))) / Real.sin x := by rfl

/-- Smooth global extension `(exp t * cos (x / 2) ^ 2 + exp (-t) * sin (x / 2) ^ 2)⁻¹` of
`sol1DTransportVarSpace`. -/
noncomputable def sol1DTransportVarSpaceExt (x t : ℝ) : ℝ :=
  (Real.exp t * (Real.cos (x / 2)) ^ 2 + Real.exp (-t) * (Real.sin (x / 2)) ^ 2)⁻¹

lemma sol1DTransportVarSpaceExt_def (x t : ℝ) :
    sol1DTransportVarSpaceExt x t =
      (Real.exp t * (Real.cos (x / 2)) ^ 2 + Real.exp (-t) * (Real.sin (x / 2)) ^ 2)⁻¹ := by rfl

@[simp, grind =] lemma sol1DTransportVarSpaceExt_apply (x t : ℝ) :
    sol1DTransportVarSpaceExt x t =
      (Real.exp t * (Real.cos (x / 2)) ^ 2 + Real.exp (-t) * (Real.sin (x / 2)) ^ 2)⁻¹ := by rfl

/-- Positivity of the denominator in `sol1DTransportVarSpaceExt`. -/
lemma varSpaceDenom_pos (x t : ℝ) :
    0 < Real.exp t * (Real.cos (x / 2)) ^ 2 + Real.exp (-t) * (Real.sin (x / 2)) ^ 2 := by
  have h1 := Real.exp_pos t
  have h2 := Real.exp_pos (-t)
  have hsc := Real.cos_sq_add_sin_sq (x / 2)
  nlinarith [min_le_left (Real.exp t) (Real.exp (-t)),
    min_le_right (Real.exp t) (Real.exp (-t)), lt_min h1 h2,
    sq_nonneg (Real.cos (x / 2)), sq_nonneg (Real.sin (x / 2))]

/-- Trigonometric identity showing `sol1DTransportVarSpace` coincides with
`sol1DTransportVarSpaceExt` whenever `sin x ≠ 0`. -/
theorem sol1DTransportVarSpace_eq_ext {x : ℝ} (hx : Real.sin x ≠ 0) (t : ℝ) :
    sol1DTransportVarSpace x t = sol1DTransportVarSpaceExt x t := by
  have hx2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    simpa [show 2 * (x / 2) = x by ring] using Real.sin_two_mul (x / 2)
  have hs : Real.sin (x / 2) ≠ 0 := fun h0 ↦ hx (by rw [hx2, h0, mul_zero, zero_mul])
  have hc : Real.cos (x / 2) ≠ 0 := fun h0 ↦ hx (by rw [hx2, h0, mul_zero])
  set a := Real.exp (-t) * Real.tan (x / 2)
  have h2art : Real.sin (2 * Real.arctan a) = 2 * a / (1 + a ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm,
      Real.mul_self_sqrt (by positivity)]; ring
  rw [sol1DTransportVarSpace_apply, sol1DTransportVarSpaceExt_apply, h2art, hx2]
  simp only [a, Real.tan_eq_sin_div_cos, Real.exp_neg]
  have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hden : Real.exp t * (Real.cos (x / 2)) ^ 2 + (Real.exp t)⁻¹ * (Real.sin (x / 2)) ^ 2 ≠ 0 :=
    by simpa [Real.exp_neg] using (varSpaceDenom_pos x t).ne'
  field_simp [hexp, hs, hc, hden]

/-- Spatial `2 * π`-periodicity of `sol1DTransportVarSpace`. -/
theorem sol1DTransportVarSpace_periodic (t : ℝ) :
    Function.Periodic (fun x ↦ sol1DTransportVarSpace x t) (2 * Real.pi) := fun x ↦ by
  simp only [sol1DTransportVarSpace_apply]
  rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.tan_add_pi, Real.sin_add_two_pi]

/-- Spatial `2 * π`-periodicity of `sol1DTransportVarSpaceExt`. -/
theorem sol1DTransportVarSpaceExt_periodic (t : ℝ) :
    Function.Periodic (fun x ↦ sol1DTransportVarSpaceExt x t) (2 * Real.pi) := fun x ↦ by
  simp only [sol1DTransportVarSpaceExt_apply]
  rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- Exact `t`-derivative of `sol1DTransportVarSpaceExt`. -/
theorem hasDerivAt_t_sol1DTransportVarSpaceExt (x t : ℝ) :
    HasDerivAt (fun s ↦ sol1DTransportVarSpaceExt x s)
      (-(Real.exp t * (Real.cos (x / 2)) ^ 2 - Real.exp (-t) * (Real.sin (x / 2)) ^ 2) *
        (sol1DTransportVarSpaceExt x t) ^ 2) t := by
  have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hd := ((Real.hasDerivAt_exp t).mul_const ((Real.cos (x / 2)) ^ 2)).fun_add
    (hneg.mul_const ((Real.sin (x / 2)) ^ 2))
  convert hd.fun_inv (varSpaceDenom_pos x t).ne' using 1
  · ext s; rw [sol1DTransportVarSpaceExt_apply]
  · rw [sol1DTransportVarSpaceExt_apply, inv_pow]; ring

/-- Exact `x`-derivative of `x ↦ sin x * sol1DTransportVarSpaceExt x t`. -/
theorem hasDerivAt_flux_sol1DTransportVarSpaceExt (x t : ℝ) :
    HasDerivAt (fun y ↦ Real.sin y * sol1DTransportVarSpaceExt y t)
      ((Real.exp t * (Real.cos (x / 2)) ^ 2 - Real.exp (-t) * (Real.sin (x / 2)) ^ 2) *
        (sol1DTransportVarSpaceExt x t) ^ 2) x := by
  let denom : ℝ → ℝ :=
    fun y ↦ Real.exp t * (Real.cos (y / 2)) ^ 2 + Real.exp (-t) * (Real.sin (y / 2)) ^ 2
  have hy2 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
  have hden : HasDerivAt denom
      (Real.exp t * (2 * Real.cos (x / 2) ^ (2 - 1) * (-Real.sin (x / 2) * (1 / 2))) +
        Real.exp (-t) * (2 * Real.sin (x / 2) ^ (2 - 1) * (Real.cos (x / 2) * (1 / 2)))) x :=
    ((hy2.cos.fun_pow 2).const_mul (Real.exp t)).fun_add
      ((hy2.sin.fun_pow 2).const_mul (Real.exp (-t)))
  have hinv := hden.fun_inv (varSpaceDenom_pos x t).ne'
  convert (Real.hasDerivAt_sin x).fun_mul hinv using 1
  · ext y; rw [sol1DTransportVarSpaceExt_apply]
  · have hsinx : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      simpa [show 2 * (x / 2) = x by ring] using Real.sin_two_mul (x / 2)
    have hcosx : Real.cos x = (Real.cos (x / 2)) ^ 2 - (Real.sin (x / 2)) ^ 2 := by
      simpa [show 2 * (x / 2) = x by ring] using Real.cos_two_mul' (x / 2)
    have hne : denom x ≠ 0 := (varSpaceDenom_pos x t).ne'
    have h1 := Real.cos_sq_add_sin_sq (x / 2)
    rw [sol1DTransportVarSpaceExt_apply]
    change (Real.exp t * (Real.cos (x / 2)) ^ 2 - Real.exp (-t) * (Real.sin (x / 2)) ^ 2) *
      ((denom x)⁻¹) ^ 2 = _
    field_simp [hne]; dsimp only [denom]; rw [hsinx, hcosx]
    linear_combination -(Real.exp t * (Real.cos (x / 2)) ^ 2 -
      Real.exp (-t) * (Real.sin (x / 2)) ^ 2) * h1

/-- `sol1DTransportVarSpaceExt` solves `u_t + (sin x * u)_x = 0` everywhere on `ℝ × ℝ`. -/
theorem sol1DTransportVarSpaceExt_pde (x t : ℝ) :
    deriv (fun s ↦ sol1DTransportVarSpaceExt x s) t +
      deriv (fun y ↦ Real.sin y * sol1DTransportVarSpaceExt y t) x = 0 := by
  rw [(hasDerivAt_t_sol1DTransportVarSpaceExt x t).deriv,
    (hasDerivAt_flux_sol1DTransportVarSpaceExt x t).deriv]; ring

/-- `sol1DTransportVarSpace` solves `u_t + (sin x * u)_x = 0` away from `sin x = 0`. -/
theorem sol1DTransportVarSpace_pde {x : ℝ} (hx : Real.sin x ≠ 0) (t : ℝ) :
    deriv (fun s ↦ sol1DTransportVarSpace x s) t +
      deriv (fun y ↦ Real.sin y * sol1DTransportVarSpace y t) x = 0 := by
  have ht_eq : (fun s ↦ sol1DTransportVarSpace x s) = fun s ↦ sol1DTransportVarSpaceExt x s :=
    funext fun s ↦ sol1DTransportVarSpace_eq_ext hx s
  have hx_nhd : ∀ᶠ y in 𝓝 x, Real.sin y ≠ 0 :=
    (isOpen_ne.preimage Real.continuous_sin).mem_nhds hx
  have hx_eq : (fun y ↦ Real.sin y * sol1DTransportVarSpace y t) =ᶠ[𝓝 x]
      fun y ↦ Real.sin y * sol1DTransportVarSpaceExt y t :=
    hx_nhd.mono fun y hy ↦ by dsimp only; rw [sol1DTransportVarSpace_eq_ext hy t]
  rw [ht_eq, hx_eq.deriv_eq]; exact sol1DTransportVarSpaceExt_pde x t

/-! ### Example 3: 1D variable-time transport (`\label{1Dtransport_variabletime}`) -/

/-- Exact solution `u(x, t) = exp (-5 * (x - log (t + 1) - π) ^ 2)` for 1D variable-time
transport. -/
noncomputable def sol1DTransportVarTime (x t : ℝ) : ℝ :=
  Real.exp (-5 * (x - Real.log (t + 1) - Real.pi) ^ 2)

lemma sol1DTransportVarTime_def (x t : ℝ) :
    sol1DTransportVarTime x t = Real.exp (-5 * (x - Real.log (t + 1) - Real.pi) ^ 2) := by rfl

@[simp, grind =] lemma sol1DTransportVarTime_apply (x t : ℝ) :
    sol1DTransportVarTime x t = Real.exp (-5 * (x - Real.log (t + 1) - Real.pi) ^ 2) := by rfl

/-- Exact `t`-derivative of `sol1DTransportVarTime` for `t > -1`. -/
theorem hasDerivAt_t_sol1DTransportVarTime (x : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ sol1DTransportVarTime x s)
      (10 * (x - Real.log (t + 1) - Real.pi) / (t + 1) * sol1DTransportVarTime x t) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (t + 1)⁻¹ t := by
    simpa using ((hasDerivAt_id' t).add_const 1).log ht1
  convert (((hlog.const_sub x).sub_const Real.pi).fun_pow 2).const_mul (-5) |>.exp using 1
  · ext s; rw [sol1DTransportVarTime_apply]
  · rw [sol1DTransportVarTime_apply]; field_simp [ht1]; ring

/-- Exact `x`-derivative of `y ↦ sol1DTransportVarTime y t / (t + 1)`. -/
theorem hasDerivAt_flux_sol1DTransportVarTime (x t : ℝ) :
    HasDerivAt (fun y ↦ sol1DTransportVarTime y t / (t + 1))
      (-10 * (x - Real.log (t + 1) - Real.pi) / (t + 1) * sol1DTransportVarTime x t) x := by
  have harg := ((hasDerivAt_id' x).sub_const (Real.log (t + 1))).sub_const Real.pi
  convert (((harg.fun_pow 2).const_mul (-5)).exp).div_const (t + 1) using 1
  · ext y; rw [sol1DTransportVarTime_apply]
  · rw [sol1DTransportVarTime_apply]; ring

/-- `sol1DTransportVarTime` solves `u_t + (u / (t + 1))_x = 0` for `t > -1`. -/
theorem sol1DTransportVarTime_pde (x : ℝ) {t : ℝ} (ht : -1 < t) :
    deriv (fun s ↦ sol1DTransportVarTime x s) t +
      deriv (fun y ↦ sol1DTransportVarTime y t / (t + 1)) x = 0 := by
  rw [(hasDerivAt_t_sol1DTransportVarTime x ht).deriv,
    (hasDerivAt_flux_sol1DTransportVarTime x t).deriv]; ring

end OneDHyperbolic

section TwoDHyperbolic

/-! ### Example 4: 2D transport with constant coefficient (`\label{2Dtransport_constant}`) -/

/-- Exact solution `u(x, y, t) = sin (x + y - 2 * t)` for 2D constant-coefficient transport. -/
noncomputable def sol2DTransportConst (x y t : ℝ) : ℝ :=
  Real.sin (x + y - 2 * t)

lemma sol2DTransportConst_def (x y t : ℝ) :
    sol2DTransportConst x y t = Real.sin (x + y - 2 * t) := by rfl

@[simp, grind =] lemma sol2DTransportConst_apply (x y t : ℝ) :
    sol2DTransportConst x y t = Real.sin (x + y - 2 * t) := by rfl

/-- `2 * π`-periodicity of `sol2DTransportConst` in `x`. -/
theorem sol2DTransportConst_periodic_x (y t : ℝ) :
    Function.Periodic (fun x ↦ sol2DTransportConst x y t) (2 * Real.pi) := fun x ↦ by
  simp only [sol2DTransportConst_apply]
  rw [show x + 2 * Real.pi + y - 2 * t = (x + y - 2 * t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- `2 * π`-periodicity of `sol2DTransportConst` in `y`. -/
theorem sol2DTransportConst_periodic_y (x t : ℝ) :
    Function.Periodic (fun y ↦ sol2DTransportConst x y t) (2 * Real.pi) := fun y ↦ by
  simp only [sol2DTransportConst_apply]
  rw [show x + (y + 2 * Real.pi) - 2 * t = (x + y - 2 * t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- `sol2DTransportConst` solves `u_t + u_x + u_y = 0` everywhere. -/
theorem sol2DTransportConst_pde (x y t : ℝ) :
    deriv (fun s ↦ sol2DTransportConst x y s) t +
      deriv (fun z ↦ sol2DTransportConst z y t) x +
      deriv (fun z ↦ sol2DTransportConst x z t) y = 0 := by
  have ht : HasDerivAt (fun s ↦ sol2DTransportConst x y s) (-2 * Real.cos (x + y - 2 * t)) t := by
    simpa [sol2DTransportConst_def, mul_comm] using
      (((hasDerivAt_id' t).const_mul 2).const_sub (x + y)).sin
  have hx : HasDerivAt (fun z ↦ sol2DTransportConst z y t) (Real.cos (x + y - 2 * t)) x := by
    simpa [sol2DTransportConst_def] using (((hasDerivAt_id' x).add_const y).sub_const (2 * t)).sin
  have hy : HasDerivAt (fun z ↦ sol2DTransportConst x z t) (Real.cos (x + y - 2 * t)) y := by
    simpa [sol2DTransportConst_def] using (((hasDerivAt_id' y).const_add x).sub_const (2 * t)).sin
  rw [ht.deriv, hx.deriv, hy.deriv]; ring

/-! ### Example 5: Rigid body rotation (`\label{2Dtransport_rigidbody}`) -/

/-- Rigid-body rotation velocity field `(-y, x)`. -/
def rigidVelocity (x y : ℝ) : ℝ × ℝ := (-y, x)

lemma rigidVelocity_def (x y : ℝ) : rigidVelocity x y = (-y, x) := by rfl

@[simp, grind =] lemma rigidVelocity_apply (x y : ℝ) : rigidVelocity x y = (-y, x) := by rfl

/-- The rigid-body rotation velocity field `(-y, x)` is divergence-free. -/
theorem rigidVelocity_div_free (x y : ℝ) :
    deriv (fun z ↦ (rigidVelocity z y).1) x +
      deriv (fun z ↦ (rigidVelocity x z).2) y = 0 := by
  simp [rigidVelocity_apply]

/-- Symmetric Gaussian exact solution `exp (-3 * (x ^ 2 + y ^ 2))` for rigid-body rotation. -/
noncomputable def sol2DRigidBody (x y _t : ℝ) : ℝ :=
  Real.exp (-3 * (x ^ 2 + y ^ 2))

lemma sol2DRigidBody_def (x y t : ℝ) :
    sol2DRigidBody x y t = Real.exp (-3 * (x ^ 2 + y ^ 2)) := by rfl

@[simp, grind =] lemma sol2DRigidBody_apply (x y t : ℝ) :
    sol2DRigidBody x y t = Real.exp (-3 * (x ^ 2 + y ^ 2)) := by rfl

/-- `sol2DRigidBody` satisfies `u_t - y u_x + x u_y = 0` everywhere. -/
theorem sol2DRigidBody_pde (x y t : ℝ) :
    deriv (fun s ↦ sol2DRigidBody x y s) t -
      y * deriv (fun z ↦ sol2DRigidBody z y t) x +
      x * deriv (fun z ↦ sol2DRigidBody x z t) y = 0 := by
  have ht : deriv (fun s ↦ sol2DRigidBody x y s) t = 0 := by simp [sol2DRigidBody_apply]
  have hx : HasDerivAt (fun z ↦ sol2DRigidBody z y t) (-6 * x * sol2DRigidBody x y t) x := by
    convert ((((hasDerivAt_id' x).fun_pow 2).add_const (y ^ 2)).const_mul (-3)).exp using 1
    · ext z; rw [sol2DRigidBody_apply]
    · rw [sol2DRigidBody_apply]; ring
  have hy : HasDerivAt (fun z ↦ sol2DRigidBody x z t) (-6 * y * sol2DRigidBody x y t) y := by
    convert ((((hasDerivAt_id' y).fun_pow 2).const_add (x ^ 2)).const_mul (-3)).exp using 1
    · ext z; rw [sol2DRigidBody_apply]
    · rw [sol2DRigidBody_apply]; ring
  rw [ht, hx.deriv, hy.deriv]; ring

/-- Non-symmetric Gaussian initial condition `exp (-3 * x ^ 2 - 2 * y ^ 2)` for rigid-body
rotation. -/
noncomputable def rigidBodyNonSymInit (x y : ℝ) : ℝ :=
  Real.exp (-3 * x ^ 2 - 2 * y ^ 2)

lemma rigidBodyNonSymInit_def (x y : ℝ) :
    rigidBodyNonSymInit x y = Real.exp (-3 * x ^ 2 - 2 * y ^ 2) := by rfl

@[simp, grind =] lemma rigidBodyNonSymInit_apply (x y : ℝ) :
    rigidBodyNonSymInit x y = Real.exp (-3 * x ^ 2 - 2 * y ^ 2) := by rfl

/-- Boundedness `0 < rigidBodyNonSymInit x y ≤ 1` of the non-symmetric Gaussian initial data. -/
theorem rigidBodyNonSymInit_bounds (x y : ℝ) :
    0 < rigidBodyNonSymInit x y ∧ rigidBodyNonSymInit x y ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, sq_nonneg y])⟩

/-- Discontinuous square indicator initial condition on `[-π / 2, π / 2] ^ 2`. -/
noncomputable def rigidBodySquareInit (x y : ℝ) : ℝ :=
  if x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) then 1 else 0

lemma rigidBodySquareInit_def (x y : ℝ) :
    rigidBodySquareInit x y =
      if x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
          y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) then 1 else 0 := by rfl

@[simp, grind =] lemma rigidBodySquareInit_apply (x y : ℝ) :
    rigidBodySquareInit x y =
      if x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
          y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) then 1 else 0 := by rfl

/-- The square indicator initial condition takes values in `[0, 1]`. -/
theorem rigidBodySquareInit_bounds (x y : ℝ) :
    0 ≤ rigidBodySquareInit x y ∧ rigidBodySquareInit x y ≤ 1 := by
  rw [rigidBodySquareInit_apply]; split_ifs <;> norm_num

/-! ### Example 6: Swirling deformation and cosine bell (`\label{2Dtransport_swirling}`) -/

/-- Horizontal swirling velocity component `a(x, y, t) = -(cos (x / 2)) ^ 2 * sin y * g t`. -/
noncomputable def swirlVelX (g : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -(Real.cos (x / 2)) ^ 2 * Real.sin y * g t

lemma swirlVelX_def (g : ℝ → ℝ) (x y t : ℝ) :
    swirlVelX g x y t = -(Real.cos (x / 2)) ^ 2 * Real.sin y * g t := by rfl

@[simp, grind =] lemma swirlVelX_apply (g : ℝ → ℝ) (x y t : ℝ) :
    swirlVelX g x y t = -(Real.cos (x / 2)) ^ 2 * Real.sin y * g t := by rfl

/-- Vertical swirling velocity component `b(x, y, t) = sin x * (cos (y / 2)) ^ 2 * g t`. -/
noncomputable def swirlVelY (g : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  Real.sin x * (Real.cos (y / 2)) ^ 2 * g t

lemma swirlVelY_def (g : ℝ → ℝ) (x y t : ℝ) :
    swirlVelY g x y t = Real.sin x * (Real.cos (y / 2)) ^ 2 * g t := by rfl

@[simp, grind =] lemma swirlVelY_apply (g : ℝ → ℝ) (x y t : ℝ) :
    swirlVelY g x y t = Real.sin x * (Real.cos (y / 2)) ^ 2 * g t := by rfl

/-- Time-reversing swirling amplitude `cos (π * t / Tf) * π`. -/
noncomputable def swirlTimeCoeff (Tf t : ℝ) : ℝ :=
  Real.cos (Real.pi * t / Tf) * Real.pi

lemma swirlTimeCoeff_def (Tf t : ℝ) :
    swirlTimeCoeff Tf t = Real.cos (Real.pi * t / Tf) * Real.pi := by rfl

@[simp, grind =] lemma swirlTimeCoeff_apply (Tf t : ℝ) :
    swirlTimeCoeff Tf t = Real.cos (Real.pi * t / Tf) * Real.pi := by rfl

/-- Boundedness `|swirlTimeCoeff Tf t| ≤ π`. -/
theorem abs_swirlTimeCoeff_le (Tf t : ℝ) : |swirlTimeCoeff Tf t| ≤ Real.pi := by
  rw [swirlTimeCoeff_apply, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_of_le_one_left Real.pi_pos.le (Real.abs_cos_le_one _)

/-- Exact `x`-derivative of `swirlVelX g`. -/
theorem hasDerivAt_x_swirlVelX (g : ℝ → ℝ) (x y t : ℝ) :
    HasDerivAt (fun z ↦ swirlVelX g z y t) (1 / 2 * Real.sin x * Real.sin y * g t) x := by
  have hx2 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
  have hc2 := (hx2.cos.fun_pow 2).fun_neg
  convert (hc2.mul_const (Real.sin y)).mul_const (g t) using 1
  · ext z; rw [swirlVelX_apply]
  · have hsinx : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      simpa [show 2 * (x / 2) = x by ring] using Real.sin_two_mul (x / 2)
    rw [hsinx]; ring

/-- Exact `y`-derivative of `swirlVelY g`. -/
theorem hasDerivAt_y_swirlVelY (g : ℝ → ℝ) (x y t : ℝ) :
    HasDerivAt (fun z ↦ swirlVelY g x z t) (-(1 / 2 * Real.sin x * Real.sin y * g t)) y := by
  have hy2 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) y := (hasDerivAt_id' y).div_const 2
  have hc2 := (hy2.cos.fun_pow 2).const_mul (Real.sin x)
  convert hc2.mul_const (g t) using 1
  · ext z; rw [swirlVelY_apply]
  · have hsiny : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
      simpa [show 2 * (y / 2) = y by ring] using Real.sin_two_mul (y / 2)
    rw [hsiny]; ring

/-- The swirling deformation velocity field `(swirlVelX g, swirlVelY g)` is divergence-free. -/
theorem swirlVel_div_free (g : ℝ → ℝ) (x y t : ℝ) :
    deriv (fun z ↦ swirlVelX g z y t) x + deriv (fun z ↦ swirlVelY g x z t) y = 0 := by
  rw [(hasDerivAt_x_swirlVelX g x y t).deriv, (hasDerivAt_y_swirlVelY g x y t).deriv]; ring

/-- `2 * π`-periodicity of `swirlVelX` in both spatial variables. -/
theorem swirlVelX_periodic (g : ℝ → ℝ) (x y t : ℝ) :
    swirlVelX g (x + 2 * Real.pi) y t = swirlVelX g x y t ∧
      swirlVelX g x (y + 2 * Real.pi) t = swirlVelX g x y t := by
  simp only [swirlVelX_apply]
  refine ⟨?_, by rw [Real.sin_add_two_pi]⟩
  rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.cos_add_pi]; ring

/-- `2 * π`-periodicity of `swirlVelY` in both spatial variables. -/
theorem swirlVelY_periodic (g : ℝ → ℝ) (x y t : ℝ) :
    swirlVelY g (x + 2 * Real.pi) y t = swirlVelY g x y t ∧
      swirlVelY g x (y + 2 * Real.pi) t = swirlVelY g x y t := by
  simp only [swirlVelY_apply]
  refine ⟨by rw [Real.sin_add_two_pi], ?_⟩
  rw [show (y + 2 * Real.pi) / 2 = y / 2 + Real.pi by ring, Real.cos_add_pi]; ring

/-- Smooth (`C^5`) cosine bell initial condition centered at `(x0, y0)` with radius `r0`. -/
noncomputable def cosineBell2D (x0 y0 r0 x y : ℝ) : ℝ :=
  let r := Real.sqrt ((x - x0) ^ 2 + (y - y0) ^ 2)
  if r < r0 then r0 * (Real.cos (r * Real.pi / (2 * r0))) ^ 6 else 0

lemma cosineBell2D_def (x0 y0 r0 x y : ℝ) :
    cosineBell2D x0 y0 r0 x y =
      if Real.sqrt ((x - x0) ^ 2 + (y - y0) ^ 2) < r0 then
        r0 * (Real.cos (Real.sqrt ((x - x0) ^ 2 + (y - y0) ^ 2) * Real.pi / (2 * r0))) ^ 6
      else 0 := by rfl

@[simp, grind =] lemma cosineBell2D_apply (x0 y0 r0 x y : ℝ) :
    cosineBell2D x0 y0 r0 x y =
      if Real.sqrt ((x - x0) ^ 2 + (y - y0) ^ 2) < r0 then
        r0 * (Real.cos (Real.sqrt ((x - x0) ^ 2 + (y - y0) ^ 2) * Real.pi / (2 * r0))) ^ 6
      else 0 := by rfl

/-- Boundedness `0 ≤ cosineBell2D x0 y0 r0 x y ≤ r0` when `0 ≤ r0`. -/
theorem cosineBell2D_bounds {r0 : ℝ} (hr0 : 0 ≤ r0) (x0 y0 x y : ℝ) :
    0 ≤ cosineBell2D x0 y0 r0 x y ∧ cosineBell2D x0 y0 r0 x y ≤ r0 := by
  rw [cosineBell2D_apply]
  split_ifs
  · refine ⟨by positivity, mul_le_of_le_one_right hr0 ?_⟩
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]
    exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one _)
  · exact ⟨le_rfl, hr0⟩

/-- Compact support: `cosineBell2D` vanishes whenever `r0 ≤ √((x - x0) ^ 2 + (y - y0) ^ 2)`. -/
theorem cosineBell2D_eq_zero_of_le {x0 y0 r0 x y : ℝ}
    (h : r0 ≤ Real.sqrt ((x - x0) ^ 2 + (y - y0) ^ 2)) :
    cosineBell2D x0 y0 r0 x y = 0 := by
  rw [cosineBell2D_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr h))]

/-- Peak value `r0` at the center `(x0, y0)` when `0 < r0`. -/
theorem cosineBell2D_center {r0 : ℝ} (hr0 : 0 < r0) (x0 y0 : ℝ) :
    cosineBell2D x0 y0 r0 x0 y0 = r0 := by
  rw [cosineBell2D_apply]; simp [hr0]

private lemma hasDerivAt_ite_pos {p q : ℝ → ℝ}
    (hp : ∀ u, HasDerivAt p (q u) u) (hp0 : p 0 = 0) (hq0 : q 0 = 0) (u : ℝ) :
    HasDerivAt (fun x ↦ if 0 < x then p x else 0) (if 0 < u then q u else 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu.not_gt]
    exact (hasDerivAt_const u 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hu) fun x (hx : x < 0) ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt)
  · rw [ite_eq_right_iff.mpr (lt_irrefl 0).elim, hasDerivAt_iff_isLittleO_nhds_zero]
    have hpo : p =o[𝓝 0] (fun h : ℝ ↦ h) := by
      simpa [hp0, hq0] using (hasDerivAt_iff_isLittleO_nhds_zero.mp (hp 0))
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
      (Asymptotics.isLittleO_iff.mp hpo hc).mono fun h hh ↦ ?_
    simp only [zero_add, sub_zero, smul_zero, lt_irrefl, ↓reduceIte, Real.norm_eq_abs] at hh ⊢
    split_ifs <;> [exact hh; (rw [abs_zero]; exact mul_nonneg hc.le (abs_nonneg h))]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    exact (hp u).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun x (hx : 0 < x) ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hx h)

private noncomputable def bell0 (u : ℝ) : ℝ :=
  if 0 < u then (Real.sin u) ^ 6 else 0

private lemma contDiff_bell0 : ContDiff ℝ 5 bell0 := by
  let p1 : ℝ → ℝ := fun x ↦ 6 * (Real.sin x) ^ 5 * Real.cos x
  let p2 : ℝ → ℝ := fun x ↦ 30 * (Real.sin x) ^ 4 - 36 * (Real.sin x) ^ 6
  let p3 : ℝ → ℝ := fun x ↦ (120 * (Real.sin x) ^ 3 - 216 * (Real.sin x) ^ 5) * Real.cos x
  let p4 : ℝ → ℝ := fun x ↦
    360 * (Real.sin x) ^ 2 - 1560 * (Real.sin x) ^ 4 + 1296 * (Real.sin x) ^ 6
  let p5 : ℝ → ℝ := fun x ↦
    (720 * Real.sin x - 6240 * (Real.sin x) ^ 3 + 7776 * (Real.sin x) ^ 5) * Real.cos x
  let t (f : ℝ → ℝ) (u : ℝ) := if 0 < u then f u else 0
  have hb0 : ∀ u, HasDerivAt bell0 (t p1 u) u := fun u ↦
    hasDerivAt_ite_pos (fun x ↦ (Real.hasDerivAt_sin x).fun_pow 6) (by simp) (by simp) u
  have hb1 : ∀ u, HasDerivAt (t p1) (t p2 u) u := fun u ↦
    hasDerivAt_ite_pos (fun x ↦ by
      have h1 := (((Real.hasDerivAt_sin x).fun_pow 5).const_mul 6).fun_mul (Real.hasDerivAt_cos x)
      convert h1 using 1
      linear_combination -30 * (Real.sin x) ^ 4 * Real.cos_sq_add_sin_sq x)
      (by simp [p1]) (by simp [p2]) u
  have hb2 : ∀ u, HasDerivAt (t p2) (t p3 u) u := fun u ↦
    hasDerivAt_ite_pos (fun x ↦ by
      have h1 := (((Real.hasDerivAt_sin x).fun_pow 4).const_mul 30).fun_sub
        (((Real.hasDerivAt_sin x).fun_pow 6).const_mul 36)
      convert h1 using 1; dsimp only [p3]; ring) (by simp [p2]) (by simp [p3]) u
  have hb3 : ∀ u, HasDerivAt (t p3) (t p4 u) u := fun u ↦
    hasDerivAt_ite_pos (fun x ↦ by
      have h1 := ((((Real.hasDerivAt_sin x).fun_pow 3).const_mul 120).fun_sub
        (((Real.hasDerivAt_sin x).fun_pow 5).const_mul 216)).fun_mul (Real.hasDerivAt_cos x)
      convert h1 using 1
      linear_combination -(360 * (Real.sin x) ^ 2 - 1080 * (Real.sin x) ^ 4) *
        Real.cos_sq_add_sin_sq x) (by simp [p3]) (by simp [p4]) u
  have hb4 : ∀ u, HasDerivAt (t p4) (t p5 u) u := fun u ↦
    hasDerivAt_ite_pos (fun x ↦ by
      have h1 := ((((Real.hasDerivAt_sin x).fun_pow 2).const_mul 360).fun_sub
        (((Real.hasDerivAt_sin x).fun_pow 4).const_mul 1560)).fun_add
        (((Real.hasDerivAt_sin x).fun_pow 6).const_mul 1296)
      convert h1 using 1; dsimp only [p5]; ring) (by simp [p4]) (by simp [p5]) u
  have hc5 : Continuous (t p5) := by
    have heq : t p5 = fun u ↦ p5 (max u 0) := funext fun u ↦ by
      dsimp only [t]; split_ifs with h
      · rw [max_eq_left h.le]
      · simp [p5, max_eq_right (le_of_not_gt h)]
    rw [heq]; fun_prop
  have step : ∀ (n : ℕ) {f g : ℝ → ℝ}, (∀ u, HasDerivAt f (g u) u) → ContDiff ℝ n g →
      ContDiff ℝ (n + 1 : ℕ) f := fun n {f g} hf hg ↦ by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    exact ⟨fun u ↦ (hf u).differentiableAt, by simp,
      by rwa [show deriv f = g from funext fun u ↦ (hf u).deriv]⟩
  exact step 4 hb0 (step 3 hb1 (step 2 hb2 (step 1 hb3 (step 0 hb4 (contDiff_zero.mpr hc5)))))

private noncomputable def cosSqrtSeries (c : ℝ) : ℕ → ℝ :=
  fun n ↦ (-1) ^ n * (c ^ 2) ^ n / ((2 * n).factorial : ℝ)

private lemma contDiff_cosSqrt (c : ℝ) :
    ContDiff ℝ 5 (FormalMultilinearSeries.ofScalarsSum (𝕜 := ℝ) (E := ℝ) (cosSqrtSeries c)) := by
  let p := FormalMultilinearSeries.ofScalars ℝ (cosSqrtSeries c)
  have hrad : p.radius = ⊤ := FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦ by
    refine (Real.summable_pow_div_factorial (c ^ 2 * (r : ℝ))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [cosSqrtSeries, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (sq_nonneg c), Nat.abs_cast]
    rw [mul_pow, ← mul_div_right_comm]
    refine div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_
    exact_mod_cast Nat.factorial_le (by omega)
  have hfp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    simpa [hrad] using p.hasFPowerSeriesOnBall (by simp [hrad])
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    have : Metric.eball (0 : ℝ) ⊤ = Set.univ := by ext x; simp
    simpa [this] using hfp.analyticOnNhd
  exact han.contDiff

private lemma ofScalarsSum_cosSqrtSeries {c s : ℝ} (hs : 0 ≤ s) :
    FormalMultilinearSeries.ofScalarsSum (𝕜 := ℝ) (E := ℝ) (cosSqrtSeries c) s =
      Real.cos (c * Real.sqrt s) := by
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum, Real.cos_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [cosSqrtSeries, smul_eq_mul, mul_pow, pow_mul, Real.sq_sqrt hs]; ring

/-- Global `C^5` smoothness of `cosineBell2D` on `ℝ × ℝ` when `0 < r0`. -/
theorem contDiff_cosineBell2D {r0 : ℝ} (hr0 : 0 < r0) (x0 y0 : ℝ) :
    ContDiff ℝ 5 (fun p : ℝ × ℝ ↦ cosineBell2D x0 y0 r0 p.1 p.2) := by
  let s : ℝ × ℝ → ℝ := fun p ↦ (p.1 - x0) ^ 2 + (p.2 - y0) ^ 2
  have hs_diff : ContDiff ℝ 5 s := by fun_prop
  let U1 : Set (ℝ × ℝ) := {p | s p < r0 ^ 2}
  let U2 : Set (ℝ × ℝ) := {p | 0 < s p}
  have hcover : U1 ∪ U2 = Set.univ := by
    ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, U1, U2]
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (p.1 - x0)) (sq_nonneg (p.2 - y0))) with h0 | hp
    · left; rw [show s p = 0 from h0.symm]; positivity
    · right; exact hp
  let f1 : ℝ × ℝ → ℝ := fun p ↦ r0 * (FormalMultilinearSeries.ofScalarsSum
    (𝕜 := ℝ) (E := ℝ) (cosSqrtSeries (Real.pi / (2 * r0))) (s p)) ^ 6
  have hf1 : ContDiffOn ℝ 5 f1 U1 :=
    (contDiff_const.mul (((contDiff_cosSqrt (Real.pi / (2 * r0))).comp hs_diff).pow 6)).contDiffOn
  have hf1_eq : ContDiffOn ℝ 5 (fun p : ℝ × ℝ ↦ cosineBell2D x0 y0 r0 p.1 p.2) U1 := by
    refine hf1.congr fun p hp ↦ ?_
    have hs0 : 0 ≤ s p := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hlt : Real.sqrt (s p) < r0 := (Real.sqrt_lt' hr0).mpr hp
    rw [cosineBell2D_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    simp only [f1, ofScalarsSum_cosSqrtSeries hs0]
    rw [show Real.sqrt ((p.1 - x0) ^ 2 + (p.2 - y0) ^ 2) * Real.pi / (2 * r0) =
      Real.pi / (2 * r0) * Real.sqrt (s p) by dsimp only [s]; ring]
  let f2 : ℝ × ℝ → ℝ := fun p ↦ r0 * bell0 ((r0 - Real.sqrt (s p)) * Real.pi / (2 * r0))
  have hsqrt : ContDiffOn ℝ 5 (fun p : ℝ × ℝ ↦ Real.sqrt (s p)) U2 :=
    ContDiffOn.sqrt hs_diff.contDiffOn fun p hp ↦ ne_of_gt hp
  have hf2 : ContDiffOn ℝ 5 f2 U2 := contDiffOn_const.mul (contDiff_bell0.comp_contDiffOn
    (((contDiffOn_const.sub hsqrt).mul contDiffOn_const).div_const (2 * r0)))
  have hf2_eq : ContDiffOn ℝ 5 (fun p : ℝ × ℝ ↦ cosineBell2D x0 y0 r0 p.1 p.2) U2 := by
    refine hf2.congr fun p _ ↦ ?_
    rw [cosineBell2D_apply]; simp only [f2, bell0]
    have hpi : 0 < Real.pi / (2 * r0) := by positivity
    have hiff : Real.sqrt (s p) < r0 ↔ 0 < (r0 - Real.sqrt (s p)) * Real.pi / (2 * r0) := by
      rw [mul_div_assoc, mul_pos_iff_of_pos_right hpi, sub_pos]
    split_ifs with h1 h2 h2
    · rw [← Real.sin_pi_div_two_sub]; congr 1; dsimp only [s]; field_simp [hr0.ne']
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · ring
  exact contDiff_of_contDiffOn_union_of_isOpen hf1_eq hf2_eq hcover
    (isOpen_lt hs_diff.continuous continuous_const)
    (isOpen_lt continuous_const hs_diff.continuous)

/-- Continuity of `cosineBell2D` on `ℝ × ℝ` when `0 < r0`. -/
theorem continuous_cosineBell2D {r0 : ℝ} (hr0 : 0 < r0) (x0 y0 : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ cosineBell2D x0 y0 r0 p.1 p.2) :=
  (contDiff_cosineBell2D hr0 x0 y0).continuous

/-- Discontinuous disk indicator initial condition for swirling deformation (`r0 = 8 * π / 5`,
center `(π, π)`). -/
noncomputable def levequeDiskInit (x y : ℝ) : ℝ :=
  if Real.sqrt ((x - Real.pi) ^ 2 + (y - Real.pi) ^ 2) < 8 * Real.pi / 5 then 1 else 0

lemma levequeDiskInit_def (x y : ℝ) :
    levequeDiskInit x y =
      if Real.sqrt ((x - Real.pi) ^ 2 + (y - Real.pi) ^ 2) < 8 * Real.pi / 5 then 1 else 0 :=
  by rfl

@[simp, grind =] lemma levequeDiskInit_apply (x y : ℝ) :
    levequeDiskInit x y =
      if Real.sqrt ((x - Real.pi) ^ 2 + (y - Real.pi) ^ 2) < 8 * Real.pi / 5 then 1 else 0 :=
  by rfl

/-- Boundedness `0 ≤ levequeDiskInit x y ≤ 1`. -/
theorem levequeDiskInit_bounds (x y : ℝ) :
    0 ≤ levequeDiskInit x y ∧ levequeDiskInit x y ≤ 1 := by
  rw [levequeDiskInit_apply]; split_ifs <;> norm_num

end TwoDHyperbolic

section OneDConvectionDiffusion

/-! ### Example 7: 1D constant-coefficient convection-diffusion (`\label{1D_CD_constant}`) -/

/-- Exact solution `u(x, t) = sin (x - t) * exp (-ε * t)` for 1D constant-coefficient
convection-diffusion. -/
noncomputable def sol1DCDConst (ε x t : ℝ) : ℝ :=
  Real.sin (x - t) * Real.exp (-ε * t)

lemma sol1DCDConst_def (ε x t : ℝ) :
    sol1DCDConst ε x t = Real.sin (x - t) * Real.exp (-ε * t) := by rfl

@[simp, grind =] lemma sol1DCDConst_apply (ε x t : ℝ) :
    sol1DCDConst ε x t = Real.sin (x - t) * Real.exp (-ε * t) := by rfl

/-- Spatial `2 * π`-periodicity of `sol1DCDConst`. -/
theorem sol1DCDConst_periodic (ε t : ℝ) :
    Function.Periodic (fun x ↦ sol1DCDConst ε x t) (2 * Real.pi) := fun x ↦ by
  simp only [sol1DCDConst_apply]
  rw [show x + 2 * Real.pi - t = (x - t) + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- `sol1DCDConst` satisfies `u_t + u_x = ε u_xx` everywhere. -/
theorem sol1DCDConst_pde (ε x t : ℝ) :
    deriv (fun s ↦ sol1DCDConst ε x s) t + deriv (fun y ↦ sol1DCDConst ε y t) x =
      ε * deriv (fun y ↦ deriv (fun z ↦ sol1DCDConst ε z t) y) x := by
  have ht : HasDerivAt (fun s ↦ sol1DCDConst ε x s)
      ((-Real.cos (x - t) - ε * Real.sin (x - t)) * Real.exp (-ε * t)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (x - s)) (-Real.cos (x - t)) t := by
      simpa using ((hasDerivAt_id' t).const_sub x).sin
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-ε * s)) (-ε * Real.exp (-ε * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-ε)).exp
    convert hs.fun_mul he using 1 <;> [ext s; ring]
    simp
  have hx1 : ∀ y, HasDerivAt (fun z ↦ sol1DCDConst ε z t)
      (Real.cos (y - t) * Real.exp (-ε * t)) y := fun y ↦ by
    simpa [sol1DCDConst_apply] using (((hasDerivAt_id' y).sub_const t).sin).mul_const _
  have hx2 : HasDerivAt (fun y ↦ deriv (fun z ↦ sol1DCDConst ε z t) y)
      (-Real.sin (x - t) * Real.exp (-ε * t)) x := by
    convert (((hasDerivAt_id' x).sub_const t).cos).mul_const (Real.exp (-ε * t)) using 1
    · ext y; exact (hx1 y).deriv
    · ring
  rw [ht.deriv, (hx1 x).deriv, hx2.deriv]; ring

/-! ### Example 8: 1D variable-coefficient convection-diffusion (`\label{1D_CD_variable}`) -/

/-- Exact solution `u(x, t) = sin x * exp (-ε * t)` for 1D variable-coefficient
convection-diffusion. -/
noncomputable def sol1DCDVar (ε x t : ℝ) : ℝ :=
  Real.sin x * Real.exp (-ε * t)

lemma sol1DCDVar_def (ε x t : ℝ) :
    sol1DCDVar ε x t = Real.sin x * Real.exp (-ε * t) := by rfl

@[simp, grind =] lemma sol1DCDVar_apply (ε x t : ℝ) :
    sol1DCDVar ε x t = Real.sin x * Real.exp (-ε * t) := by rfl

/-- Source term `g(x, t) = sin (2 * x) * exp (-ε * t)` for 1D variable-coefficient
convection-diffusion. -/
noncomputable def sol1DCDVarSource (ε x t : ℝ) : ℝ :=
  Real.sin (2 * x) * Real.exp (-ε * t)

lemma sol1DCDVarSource_def (ε x t : ℝ) :
    sol1DCDVarSource ε x t = Real.sin (2 * x) * Real.exp (-ε * t) := by rfl

@[simp, grind =] lemma sol1DCDVarSource_apply (ε x t : ℝ) :
    sol1DCDVarSource ε x t = Real.sin (2 * x) * Real.exp (-ε * t) := by rfl

/-- Spatial `2 * π`-periodicity of `sol1DCDVar` and `sol1DCDVarSource`. -/
theorem sol1DCDVar_periodic (ε t : ℝ) :
    Function.Periodic (fun x ↦ sol1DCDVar ε x t) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ sol1DCDVarSource ε x t) (2 * Real.pi) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp only [sol1DCDVar_apply, sol1DCDVarSource_apply]
  · rw [Real.sin_add_two_pi]
  · rw [show 2 * (x + 2 * Real.pi) = 2 * x + ((2 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

/-- `sol1DCDVar` satisfies `u_t + (sin x * u)_x = ε u_xx + g` everywhere. -/
theorem sol1DCDVar_pde (ε x t : ℝ) :
    deriv (fun s ↦ sol1DCDVar ε x s) t + deriv (fun y ↦ Real.sin y * sol1DCDVar ε y t) x =
      ε * deriv (fun y ↦ deriv (fun z ↦ sol1DCDVar ε z t) y) x + sol1DCDVarSource ε x t := by
  have ht : HasDerivAt (fun s ↦ sol1DCDVar ε x s) (-ε * Real.sin x * Real.exp (-ε * t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-ε)).exp).const_mul (Real.sin x) using 1
    · ext s; simp
    · ring
  have hflux : HasDerivAt (fun y ↦ Real.sin y * sol1DCDVar ε y t)
      (Real.sin (2 * x) * Real.exp (-ε * t)) x := by
    convert (((Real.hasDerivAt_sin x).fun_pow 2).mul_const (Real.exp (-ε * t))) using 1
    · ext y; simp [sq]; ring
    · rw [Real.sin_two_mul]; ring
  have hx1 : ∀ y, HasDerivAt (fun z ↦ sol1DCDVar ε z t) (Real.cos y * Real.exp (-ε * t)) y :=
    fun y ↦ by
      simpa [sol1DCDVar_apply] using (Real.hasDerivAt_sin y).mul_const (Real.exp (-ε * t))
  have hx2 : HasDerivAt (fun y ↦ deriv (fun z ↦ sol1DCDVar ε z t) y)
      (-Real.sin x * Real.exp (-ε * t)) x := by
    convert (Real.hasDerivAt_cos x).mul_const (Real.exp (-ε * t)) using 1
    ext y; exact (hx1 y).deriv
  rw [ht.deriv, hflux.deriv, hx2.deriv, sol1DCDVarSource_apply]; ring

/-! ### Example 10: 0D1V Leonard–Bernstein Fokker–Planck (`\label{1DFP}`) -/

/-- 1D Maxwellian equilibrium `f_M(v) = (n / √(2 π R T)) * exp (-(v - vbar) ^ 2 / (2 R T))`. -/
noncomputable def maxwellian1D (n R T vbar v : ℝ) : ℝ :=
  n / Real.sqrt (2 * Real.pi * R * T) * Real.exp (-((v - vbar) ^ 2) / (2 * R * T))

lemma maxwellian1D_def (n R T vbar v : ℝ) :
    maxwellian1D n R T vbar v =
      n / Real.sqrt (2 * Real.pi * R * T) * Real.exp (-((v - vbar) ^ 2) / (2 * R * T)) := by rfl

@[simp, grind =] lemma maxwellian1D_apply (n R T vbar v : ℝ) :
    maxwellian1D n R T vbar v =
      n / Real.sqrt (2 * Real.pi * R * T) * Real.exp (-((v - vbar) ^ 2) / (2 * R * T)) := by rfl

private lemma maxwellian1D_eq_gaussianPDFReal (n : ℝ) {R T : ℝ} (hRT : 0 < R * T) (vbar v : ℝ) :
    maxwellian1D n R T vbar v =
      n * ProbabilityTheory.gaussianPDFReal vbar (Real.toNNReal (R * T)) v := by
  rw [maxwellian1D_apply, ProbabilityTheory.gaussianPDFReal_def]
  simp only [Real.coe_toNNReal _ hRT.le]
  rw [show 2 * Real.pi * R * T = 2 * Real.pi * (R * T) by ring,
    show -((v - vbar) ^ 2) / (2 * R * T) = -(v - vbar) ^ 2 / (2 * (R * T)) by ring]
  ring

/-- `maxwellian1D` is an exact stationary solution of the 1D Fokker–Planck equation
`-(1 / ε) ((v - vbar) f)_v = (1 / ε) D f_vv` whenever `D = R * T` and `R * T ≠ 0`. -/
theorem maxwellian1D_stationary_fp (n : ℝ) {R T D : ℝ} (hRT : R * T ≠ 0) (hD : D = R * T)
    (vbar ε v : ℝ) :
    -(1 / ε) * deriv (fun w ↦ (w - vbar) * maxwellian1D n R T vbar w) v =
      (1 / ε) * D * deriv (fun w ↦ deriv (fun z ↦ maxwellian1D n R T vbar z) w) v := by
  have hR := left_ne_zero_of_mul hRT
  have hT := right_ne_zero_of_mul hRT
  have hf : ∀ w, HasDerivAt (fun z ↦ maxwellian1D n R T vbar z)
      (-(w - vbar) / (R * T) * maxwellian1D n R T vbar w) w := fun w ↦ by
    have h1 := ((((hasDerivAt_id' w).sub_const vbar).fun_pow 2).fun_neg.div_const
      (2 * R * T)).exp.const_mul (n / Real.sqrt (2 * Real.pi * R * T))
    convert h1 using 1
    · ext z; rw [maxwellian1D_apply]
    · rw [maxwellian1D_apply]; field_simp [hR, hT]; ring
  have hflux : HasDerivAt (fun w ↦ (w - vbar) * maxwellian1D n R T vbar w)
      (maxwellian1D n R T vbar v + (v - vbar) * (-(v - vbar) / (R * T) *
        maxwellian1D n R T vbar v)) v := by
    convert ((hasDerivAt_id' v).sub_const vbar).fun_mul (hf v) using 1; ring
  have hf2 : HasDerivAt (fun w ↦ deriv (fun z ↦ maxwellian1D n R T vbar z) w)
      (-(1 / (R * T)) * maxwellian1D n R T vbar v + -(v - vbar) / (R * T) *
        (-(v - vbar) / (R * T) * maxwellian1D n R T vbar v)) v := by
    convert (((hasDerivAt_id' v).sub_const vbar).fun_neg.div_const (R * T)).fun_mul (hf v) using 1
    · ext w; exact (hf w).deriv
    · ring
  rw [hflux.deriv, hf2.deriv, hD]; field_simp [hR, hT]; ring

/-- Paper parameters (`ε = 1, R = 1/6, T = 3, D = 1/2, n = π, vbar = 0`) for `\ref{1DFP}`. -/
theorem maxwellian1D_paper_params (v : ℝ) :
    2 * (1 / 6 : ℝ) * 3 = 1 ∧ 2 * (1 / 2 : ℝ) = 1 ∧
      -(1 / (1 : ℝ)) * deriv (fun w ↦ (w - 0) * maxwellian1D Real.pi (1 / 6) 3 0 w) v =
        (1 / (1 : ℝ)) * (1 / 2) *
          deriv (fun w ↦ deriv (fun z ↦ maxwellian1D Real.pi (1 / 6) 3 0 z) w) v :=
  ⟨by norm_num, by norm_num,
    maxwellian1D_stationary_fp Real.pi (by norm_num) (by norm_num) 0 1 v⟩

private lemma integrable_poly_mul_gaussianPDFReal (vbar : ℝ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (c : ℝ) :
    Integrable (fun v ↦ v * ProbabilityTheory.gaussianPDFReal vbar v₀ v) ∧
      Integrable (fun v ↦ (v - c) ^ 2 * ProbabilityTheory.gaussianPDFReal vbar v₀ v) := by
  let μ := ProbabilityTheory.gaussianReal vbar v₀
  have hiff : ∀ g : ℝ → ℝ,
      Integrable g μ ↔ Integrable (fun x ↦ g x * ProbabilityTheory.gaussianPDFReal vbar v₀ x) :=
    fun g ↦ by
      dsimp only [μ]
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero vbar hv₀,
        integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF vbar v₀)
          (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
      simp_rw [ProbabilityTheory.toReal_gaussianPDF]
  have hid1 : Integrable id μ := (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hsub2 : MemLp (fun x : ℝ ↦ x - c) 2 μ :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const c)
  have hsq : Integrable (fun x : ℝ ↦ (x - c) ^ 2) μ := by
    simpa [sq, Pi.mul_def] using hsub2.integrable_mul hsub2
  exact ⟨(hiff id).mp hid1, (hiff _).mp hsq⟩

/-- Integrability of `maxwellian1D` and its first/second moments when `0 < R * T`. -/
lemma integrable_moments_maxwellian1D (n : ℝ) {R T : ℝ} (hRT : 0 < R * T) (vbar c : ℝ) :
    Integrable (fun v ↦ maxwellian1D n R T vbar v) ∧
      Integrable (fun v ↦ v * maxwellian1D n R T vbar v) ∧
      Integrable (fun v ↦ (v - c) ^ 2 * maxwellian1D n R T vbar v) := by
  have hv₀ : Real.toNNReal (R * T) ≠ 0 := (Real.toNNReal_pos.mpr hRT).ne'
  have hm := integrable_poly_mul_gaussianPDFReal vbar hv₀ c
  simp_rw [maxwellian1D_eq_gaussianPDFReal n hRT]
  refine ⟨(ProbabilityTheory.integrable_gaussianPDFReal vbar _).const_mul n, ?_, ?_⟩
  · simpa [mul_left_comm, mul_assoc] using hm.1.const_mul n
  · simpa [mul_left_comm, mul_assoc] using hm.2.const_mul n

/-- Exact 1D Maxwellian moments: total density `n`, bulk momentum `n * vbar`, and shifted
second moment `R * n * T + n * (vbar - c) ^ 2` (temperature moment at `c = vbar`). -/
theorem maxwellian1D_moments (n : ℝ) {R T : ℝ} (hRT : 0 < R * T) (vbar c : ℝ) :
    (∫ v, maxwellian1D n R T vbar v = n) ∧
      (∫ v, v * maxwellian1D n R T vbar v = n * vbar) ∧
      (∫ v, (v - c) ^ 2 * maxwellian1D n R T vbar v = R * n * T + n * (vbar - c) ^ 2) := by
  let v₀ := Real.toNNReal (R * T)
  have hv₀ : v₀ ≠ 0 := (Real.toNNReal_pos.mpr hRT).ne'
  have h0 : ∫ v, maxwellian1D n R T vbar v = n := by
    simp_rw [maxwellian1D_eq_gaussianPDFReal n hRT, integral_const_mul]
    rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one vbar (Real.toNNReal_pos.mpr hRT).ne',
      mul_one]
  have h1 : ∫ v, v * maxwellian1D n R T vbar v = n * vbar := by
    have hsm : (∫ v, ProbabilityTheory.gaussianPDFReal vbar v₀ v • v) = vbar := by
      rw [← ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv₀,
        ProbabilityTheory.integral_id_gaussianReal]
    calc
      ∫ v, v * maxwellian1D n R T vbar v
          = n * ∫ v, ProbabilityTheory.gaussianPDFReal vbar v₀ v • v := by
            simp_rw [maxwellian1D_eq_gaussianPDFReal n hRT, smul_eq_mul, ← integral_const_mul]
            congr 1; ext v; ring
      _ = n * vbar := by rw [hsm]
  have hvar : ∫ v, (v - vbar) ^ 2 * maxwellian1D n R T vbar v = R * n * T := by
    have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := vbar) (v := v₀)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
      ProbabilityTheory.integral_id_gaussianReal,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv₀] at hv
    calc
      ∫ v, (v - vbar) ^ 2 * maxwellian1D n R T vbar v
          = n * ∫ v, ProbabilityTheory.gaussianPDFReal vbar v₀ v • (v - vbar) ^ 2 := by
            simp_rw [maxwellian1D_eq_gaussianPDFReal n hRT, smul_eq_mul, ← integral_const_mul]
            congr 1; ext v; ring
      _ = n * (v₀ : ℝ) := by rw [hv]
      _ = R * n * T := by simp only [v₀, Real.coe_toNNReal _ hRT.le]; ring
  refine ⟨h0, h1, ?_⟩
  have hm := integrable_moments_maxwellian1D n hRT vbar vbar
  have hint_lin : Integrable (fun v ↦ (v - vbar) * maxwellian1D n R T vbar v) := by
    convert hm.2.1.sub (hm.1.const_mul vbar) using 1
    ext v; dsimp [Pi.sub_apply]; ring
  have hsub1 : ∫ v, (v - vbar) * maxwellian1D n R T vbar v = 0 := by
    rw [show (fun v ↦ (v - vbar) * maxwellian1D n R T vbar v) =
        fun v ↦ v * maxwellian1D n R T vbar v - vbar * maxwellian1D n R T vbar v by ext v; ring,
      integral_sub hm.2.1 (hm.1.const_mul vbar), integral_const_mul, h1, h0]; ring
  have hsplit : (fun v ↦ (v - c) ^ 2 * maxwellian1D n R T vbar v) =
      (fun v ↦ ((v - vbar) ^ 2 * maxwellian1D n R T vbar v +
        (2 * (vbar - c)) * ((v - vbar) * maxwellian1D n R T vbar v)) +
        (vbar - c) ^ 2 * maxwellian1D n R T vbar v) := by ext v; ring
  have hint_add : Integrable (fun v ↦ (v - vbar) ^ 2 * maxwellian1D n R T vbar v +
      (2 * (vbar - c)) * ((v - vbar) * maxwellian1D n R T vbar v)) :=
    hm.2.2.add (hint_lin.const_mul (2 * (vbar - c)))
  rw [hsplit, integral_add hint_add (hm.1.const_mul _),
    integral_add hm.2.2 (hint_lin.const_mul (2 * (vbar - c))),
    integral_const_mul, integral_const_mul, hvar, hsub1, h0]; ring

end OneDConvectionDiffusion

section TwoDConvectionDiffusion

/-! ### Example 11: 2D constant-coefficient convection-diffusion (`\label{2D_CD_constant}`) -/

/-- Exact solution `u(x, y, t) = exp (-2 * ε * t) * sin (x + y - 2 * t)` for 2D
constant-coefficient convection-diffusion. -/
noncomputable def sol2DCDConst (ε x y t : ℝ) : ℝ :=
  Real.exp (-2 * ε * t) * Real.sin (x + y - 2 * t)

lemma sol2DCDConst_def (ε x y t : ℝ) :
    sol2DCDConst ε x y t = Real.exp (-2 * ε * t) * Real.sin (x + y - 2 * t) := by rfl

@[simp, grind =] lemma sol2DCDConst_apply (ε x y t : ℝ) :
    sol2DCDConst ε x y t = Real.exp (-2 * ε * t) * Real.sin (x + y - 2 * t) := by rfl

/-- `2 * π`-periodicity of `sol2DCDConst` in `x` and `y`. -/
theorem sol2DCDConst_periodic (ε x y t : ℝ) :
    sol2DCDConst ε (x + 2 * Real.pi) y t = sol2DCDConst ε x y t ∧
      sol2DCDConst ε x (y + 2 * Real.pi) t = sol2DCDConst ε x y t := by
  simp only [sol2DCDConst_apply]
  refine ⟨?_, ?_⟩
  · rw [show x + 2 * Real.pi + y - 2 * t = (x + y - 2 * t) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  · rw [show x + (y + 2 * Real.pi) - 2 * t = (x + y - 2 * t) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]

/-- `sol2DCDConst` satisfies `u_t + u_x + u_y = ε (u_xx + u_yy)` everywhere. -/
theorem sol2DCDConst_pde (ε x y t : ℝ) :
    deriv (fun s ↦ sol2DCDConst ε x y s) t +
      deriv (fun z ↦ sol2DCDConst ε z y t) x +
      deriv (fun z ↦ sol2DCDConst ε x z t) y =
      ε * (deriv (fun z ↦ deriv (fun w ↦ sol2DCDConst ε w y t) z) x +
        deriv (fun z ↦ deriv (fun w ↦ sol2DCDConst ε x w t) z) y) := by
  have ht : HasDerivAt (fun s ↦ sol2DCDConst ε x y s)
      (Real.exp (-2 * ε * t) * (-2 * ε * Real.sin (x + y - 2 * t) -
        2 * Real.cos (x + y - 2 * t))) t := by
    have he := ((hasDerivAt_id' t).const_mul (-2 * ε)).exp
    have hs := (((hasDerivAt_id' t).const_mul 2).const_sub (x + y)).sin
    convert he.fun_mul hs using 1 <;> [ext s; ring]
    simp
  have hx1 : ∀ z, HasDerivAt (fun w ↦ sol2DCDConst ε w y t)
      (Real.exp (-2 * ε * t) * Real.cos (z + y - 2 * t)) z := fun z ↦ by
    simpa [sol2DCDConst_apply] using
      (((hasDerivAt_id' z).add_const y).sub_const (2 * t)).sin.const_mul (Real.exp (-2 * ε * t))
  have hx2 : HasDerivAt (fun z ↦ deriv (fun w ↦ sol2DCDConst ε w y t) z)
      (-Real.exp (-2 * ε * t) * Real.sin (x + y - 2 * t)) x := by
    convert (((hasDerivAt_id' x).add_const y).sub_const (2 * t)).cos.const_mul
      (Real.exp (-2 * ε * t)) using 1
    · ext z; exact (hx1 z).deriv
    · ring
  have hy1 : ∀ z, HasDerivAt (fun w ↦ sol2DCDConst ε x w t)
      (Real.exp (-2 * ε * t) * Real.cos (x + z - 2 * t)) z := fun z ↦ by
    simpa [sol2DCDConst_apply] using
      (((hasDerivAt_id' z).const_add x).sub_const (2 * t)).sin.const_mul (Real.exp (-2 * ε * t))
  have hy2 : HasDerivAt (fun z ↦ deriv (fun w ↦ sol2DCDConst ε x w t) z)
      (-Real.exp (-2 * ε * t) * Real.sin (x + y - 2 * t)) y := by
    convert (((hasDerivAt_id' y).const_add x).sub_const (2 * t)).cos.const_mul
      (Real.exp (-2 * ε * t)) using 1
    · ext z; exact (hy1 z).deriv
    · ring
  rw [ht.deriv, (hx1 x).deriv, (hy1 y).deriv, hx2.deriv, hy2.deriv]; ring

/-! ### Example 12: Rigid body rotation with diffusion (`\label{2D_CD_rigidbody}`) -/

/-- Exact solution `u(x, y, t) = exp (-(x ^ 2 + 3 * y ^ 2 + 2 * ε * t))` for rigid-body
rotation with diffusion. -/
noncomputable def sol2DCDRigidBody (ε x y t : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 + 3 * y ^ 2 + 2 * ε * t))

lemma sol2DCDRigidBody_def (ε x y t : ℝ) :
    sol2DCDRigidBody ε x y t = Real.exp (-(x ^ 2 + 3 * y ^ 2 + 2 * ε * t)) := by rfl

@[simp, grind =] lemma sol2DCDRigidBody_apply (ε x y t : ℝ) :
    sol2DCDRigidBody ε x y t = Real.exp (-(x ^ 2 + 3 * y ^ 2 + 2 * ε * t)) := by rfl

/-- Source term `g(x, y, t) = (6 ε - 4 x y - 4 ε (x ^ 2 + 9 y ^ 2)) * u(x, y, t)` for
rigid-body rotation with diffusion. -/
noncomputable def sol2DCDRigidBodySource (ε x y t : ℝ) : ℝ :=
  (6 * ε - 4 * x * y - 4 * ε * (x ^ 2 + 9 * y ^ 2)) * sol2DCDRigidBody ε x y t

lemma sol2DCDRigidBodySource_def (ε x y t : ℝ) :
    sol2DCDRigidBodySource ε x y t =
      (6 * ε - 4 * x * y - 4 * ε * (x ^ 2 + 9 * y ^ 2)) * sol2DCDRigidBody ε x y t := by rfl

@[simp, grind =] lemma sol2DCDRigidBodySource_apply (ε x y t : ℝ) :
    sol2DCDRigidBodySource ε x y t =
      (6 * ε - 4 * x * y - 4 * ε * (x ^ 2 + 9 * y ^ 2)) * sol2DCDRigidBody ε x y t := by rfl

/-- `sol2DCDRigidBody` solves `u_t - y u_x + x u_y = ε (u_xx + u_yy) + g` everywhere. -/
theorem sol2DCDRigidBody_pde (ε x y t : ℝ) :
    deriv (fun s ↦ sol2DCDRigidBody ε x y s) t -
      y * deriv (fun z ↦ sol2DCDRigidBody ε z y t) x +
      x * deriv (fun z ↦ sol2DCDRigidBody ε x z t) y =
      ε * (deriv (fun z ↦ deriv (fun w ↦ sol2DCDRigidBody ε w y t) z) x +
        deriv (fun z ↦ deriv (fun w ↦ sol2DCDRigidBody ε x w t) z) y) +
        sol2DCDRigidBodySource ε x y t := by
  have ht : HasDerivAt (fun s ↦ sol2DCDRigidBody ε x y s)
      (-2 * ε * sol2DCDRigidBody ε x y t) t := by
    convert ((((hasDerivAt_id' t).const_mul (2 * ε)).const_add
      (x ^ 2 + 3 * y ^ 2)).fun_neg).exp using 1
    · ext s; simp [add_assoc]
    · simp; ring
  have hx1 : ∀ z, HasDerivAt (fun w ↦ sol2DCDRigidBody ε w y t)
      (-2 * z * sol2DCDRigidBody ε z y t) z := fun z ↦ by
    convert ((((hasDerivAt_id' z).fun_pow 2).add_const
      (3 * y ^ 2 + 2 * ε * t)).fun_neg).exp using 1
    · ext w; simp [add_assoc]
    · simp [add_assoc]; ring
  have hx2 : HasDerivAt (fun z ↦ deriv (fun w ↦ sol2DCDRigidBody ε w y t) z)
      ((-2 + 4 * x ^ 2) * sol2DCDRigidBody ε x y t) x := by
    convert ((hasDerivAt_id' x).const_mul (-2)).fun_mul (hx1 x) using 1
    · ext z; rw [(hx1 z).deriv]
    · ring
  have hy1 : ∀ z, HasDerivAt (fun w ↦ sol2DCDRigidBody ε x w t)
      (-6 * z * sol2DCDRigidBody ε x z t) z := fun z ↦ by
    convert ((((((hasDerivAt_id' z).fun_pow 2).const_mul 3).const_add (x ^ 2)).add_const
      (2 * ε * t)).fun_neg).exp using 1
    · ext w; simp [add_assoc]
    · simp [add_assoc]; ring
  have hy2 : HasDerivAt (fun z ↦ deriv (fun w ↦ sol2DCDRigidBody ε x w t) z)
      ((-6 + 36 * y ^ 2) * sol2DCDRigidBody ε x y t) y := by
    convert ((hasDerivAt_id' y).const_mul (-6)).fun_mul (hy1 y) using 1
    · ext z; rw [(hy1 z).deriv]
    · ring
  rw [ht.deriv, (hx1 x).deriv, (hy1 y).deriv, hx2.deriv, hy2.deriv, sol2DCDRigidBodySource_apply]
  ring

/-! ### Example 13: Swirling deformation with diffusion (`\label{2D_CD_swirling}`) -/

/-- Equivalence of conservative divergence form `∂_x (a u) + ∂_y (b u)` and advective form
`a u_x + b u_y` for the swirling velocity field `(swirlVelX f, swirlVelY f)` at any
differentiable point of `u`. -/
theorem swirl_conservative_eq_advective {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x y t ux uy : ℝ}
    (hx : HasDerivAt (fun z ↦ u z y) ux x) (hy : HasDerivAt (fun z ↦ u x z) uy y) :
    deriv (fun z ↦ swirlVelX f z y t * u z y) x +
      deriv (fun z ↦ swirlVelY f x z t * u x z) y =
      swirlVelX f x y t * ux + swirlVelY f x y t * uy := by
  rw [((hasDerivAt_x_swirlVelX f x y t).fun_mul hx).deriv,
    ((hasDerivAt_y_swirlVelY f x y t).fun_mul hy).deriv]
  ring

/-- Parameters of the swirling cosine-bell diffusion benchmark (`Tf ≠ 0`, `t = 0, Tf/2, Tf`). -/
theorem swirlTimeCoeff_values {Tf : ℝ} (hTf : Tf ≠ 0) :
    swirlTimeCoeff Tf 0 = Real.pi ∧
      swirlTimeCoeff Tf (Tf / 2) = 0 ∧
      swirlTimeCoeff Tf Tf = -Real.pi := by
  simp only [swirlTimeCoeff_apply, mul_zero, zero_div, Real.cos_zero, one_mul, true_and]
  refine ⟨?_, ?_⟩
  · rw [show Real.pi * (Tf / 2) / Tf = Real.pi / 2 by field_simp [hTf], Real.cos_pi_div_two,
      zero_mul]
  · rw [show Real.pi * Tf / Tf = Real.pi by field_simp [hTf], Real.cos_pi, neg_one_mul]

/-! ### Example 14: 2D viscous Burgers' equation (`\label{2D_viscousburgers}`) -/

/-- Exact solution `u(x, y, t) = exp (-2 * ε * t) * sin (x + y)` for 2D viscous Burgers'. -/
noncomputable def sol2DViscousBurgers (ε x y t : ℝ) : ℝ :=
  Real.exp (-2 * ε * t) * Real.sin (x + y)

lemma sol2DViscousBurgers_def (ε x y t : ℝ) :
    sol2DViscousBurgers ε x y t = Real.exp (-2 * ε * t) * Real.sin (x + y) := by rfl

@[simp, grind =] lemma sol2DViscousBurgers_apply (ε x y t : ℝ) :
    sol2DViscousBurgers ε x y t = Real.exp (-2 * ε * t) * Real.sin (x + y) := by rfl

/-- Source term `g(x, y, t) = exp (-4 * ε * t) * sin (2 * (x + y))` for 2D viscous Burgers'. -/
noncomputable def sol2DViscousBurgersSource (ε x y t : ℝ) : ℝ :=
  Real.exp (-4 * ε * t) * Real.sin (2 * (x + y))

lemma sol2DViscousBurgersSource_def (ε x y t : ℝ) :
    sol2DViscousBurgersSource ε x y t = Real.exp (-4 * ε * t) * Real.sin (2 * (x + y)) := by rfl

@[simp, grind =] lemma sol2DViscousBurgersSource_apply (ε x y t : ℝ) :
    sol2DViscousBurgersSource ε x y t = Real.exp (-4 * ε * t) * Real.sin (2 * (x + y)) := by rfl

/-- `2 * π`-periodicity of `sol2DViscousBurgers` and `sol2DViscousBurgersSource` in `x`
and `y`. -/
theorem sol2DViscousBurgers_periodic (ε x y t : ℝ) :
    sol2DViscousBurgers ε (x + 2 * Real.pi) y t = sol2DViscousBurgers ε x y t ∧
      sol2DViscousBurgers ε x (y + 2 * Real.pi) t = sol2DViscousBurgers ε x y t := by
  simp only [sol2DViscousBurgers_apply]
  refine ⟨?_, ?_⟩
  · rw [show x + 2 * Real.pi + y = (x + y) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  · rw [show x + (y + 2 * Real.pi) = (x + y) + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- `sol2DViscousBurgers` solves `u_t + (u^2/2)_x + (u^2/2)_y = ε (u_xx + u_yy) + g`. -/
theorem sol2DViscousBurgers_pde (ε x y t : ℝ) :
    deriv (fun s ↦ sol2DViscousBurgers ε x y s) t +
      deriv (fun z ↦ (sol2DViscousBurgers ε z y t) ^ 2 / 2) x +
      deriv (fun z ↦ (sol2DViscousBurgers ε x z t) ^ 2 / 2) y =
      ε * (deriv (fun z ↦ deriv (fun w ↦ sol2DViscousBurgers ε w y t) z) x +
        deriv (fun z ↦ deriv (fun w ↦ sol2DViscousBurgers ε x w t) z) y) +
        sol2DViscousBurgersSource ε x y t := by
  have ht : HasDerivAt (fun s ↦ sol2DViscousBurgers ε x y s)
      (-2 * ε * sol2DViscousBurgers ε x y t) t := by
    convert (((hasDerivAt_id' t).const_mul (-2 * ε)).exp).mul_const (Real.sin (x + y)) using 1
    · ext s; simp
    · simp; ring
  have hx1 : ∀ z, HasDerivAt (fun w ↦ sol2DViscousBurgers ε w y t)
      (Real.exp (-2 * ε * t) * Real.cos (z + y)) z := fun z ↦ by
    simpa [sol2DViscousBurgers_apply] using
      (((hasDerivAt_id' z).add_const y).sin).const_mul (Real.exp (-2 * ε * t))
  have hy1 : ∀ z, HasDerivAt (fun w ↦ sol2DViscousBurgers ε x w t)
      (Real.exp (-2 * ε * t) * Real.cos (x + z)) z := fun z ↦ by
    simpa [sol2DViscousBurgers_apply] using
      (((hasDerivAt_id' z).const_add x).sin).const_mul (Real.exp (-2 * ε * t))
  have hfx : HasDerivAt (fun z ↦ (sol2DViscousBurgers ε z y t) ^ 2 / 2)
      (sol2DViscousBurgers ε x y t * (Real.exp (-2 * ε * t) * Real.cos (x + y))) x := by
    convert (((hx1 x).fun_pow 2).div_const 2) using 1; ring
  have hfy : HasDerivAt (fun z ↦ (sol2DViscousBurgers ε x z t) ^ 2 / 2)
      (sol2DViscousBurgers ε x y t * (Real.exp (-2 * ε * t) * Real.cos (x + y))) y := by
    convert (((hy1 y).fun_pow 2).div_const 2) using 1; ring
  have hx2 : HasDerivAt (fun z ↦ deriv (fun w ↦ sol2DViscousBurgers ε w y t) z)
      (-sol2DViscousBurgers ε x y t) x := by
    convert (((hasDerivAt_id' x).add_const y).cos).const_mul (Real.exp (-2 * ε * t)) using 1
    · ext z; exact (hx1 z).deriv
    · simp
  have hy2 : HasDerivAt (fun z ↦ deriv (fun w ↦ sol2DViscousBurgers ε x w t) z)
      (-sol2DViscousBurgers ε x y t) y := by
    convert (((hasDerivAt_id' y).const_add x).cos).const_mul (Real.exp (-2 * ε * t)) using 1
    · ext z; exact (hy1 z).deriv
    · simp
  rw [ht.deriv, hfx.deriv, hfy.deriv, hx2.deriv, hy2.deriv,
    sol2DViscousBurgers_apply, sol2DViscousBurgersSource_apply]
  have hexp4 : Real.exp (-2 * ε * t) * Real.exp (-2 * ε * t) = Real.exp (-4 * ε * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.sin_two_mul]
  linear_combination 2 * Real.sin (x + y) * Real.cos (x + y) * hexp4

/-! ### Example 15: 0D2V Fokker–Planck and two-Maxwellian mixture (`\label{2DFP,2maxwells}`) -/

/-- 2D Maxwellian equilibrium
`(n / (2 π R T)) * exp (-((vx - vbarx)^2 + (vy - vbary)^2) / (2 R T))`. -/
noncomputable def maxwellian2D (n R T vbarx vbary vx vy : ℝ) : ℝ :=
  n / (2 * Real.pi * R * T) *
    Real.exp (-(((vx - vbarx) ^ 2 + (vy - vbary) ^ 2) / (2 * R * T)))

lemma maxwellian2D_def (n R T vbarx vbary vx vy : ℝ) :
    maxwellian2D n R T vbarx vbary vx vy =
      n / (2 * Real.pi * R * T) *
        Real.exp (-(((vx - vbarx) ^ 2 + (vy - vbary) ^ 2) / (2 * R * T))) := by rfl

@[simp, grind =] lemma maxwellian2D_apply (n R T vbarx vbary vx vy : ℝ) :
    maxwellian2D n R T vbarx vbary vx vy =
      n / (2 * Real.pi * R * T) *
        Real.exp (-(((vx - vbarx) ^ 2 + (vy - vbary) ^ 2) / (2 * R * T))) := by rfl

/-- Factorization of `maxwellian2D` as a product of two 1D Maxwellians when `0 < R * T`. -/
lemma maxwellian2D_eq_factor (n : ℝ) {R T : ℝ} (hRT : 0 < R * T) (vbarx vbary vx vy : ℝ) :
    maxwellian2D n R T vbarx vbary vx vy =
      n * (maxwellian1D 1 R T vbarx vx * maxwellian1D 1 R T vbary vy) := by
  have hpos : 0 < 2 * Real.pi * R * T := by
    rw [mul_assoc]; exact mul_pos (by positivity) hRT
  have hR := left_ne_zero_of_mul hRT.ne'
  have hT := right_ne_zero_of_mul hRT.ne'
  have hne : Real.sqrt (2 * Real.pi * R * T) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [maxwellian2D_apply, maxwellian1D_apply, maxwellian1D_apply,
    show -(((vx - vbarx) ^ 2 + (vy - vbary) ^ 2) / (2 * R * T)) =
      -((vx - vbarx) ^ 2) / (2 * R * T) + -((vy - vbary) ^ 2) / (2 * R * T) by ring, Real.exp_add]
  field_simp [hne, hR, hT, Real.pi_pos.ne']
  rw [Real.sq_sqrt hpos.le]; ring

/-- `maxwellian2D` is an exact stationary solution of the 2D Fokker–Planck equation
`-(1/ε) ((vx - vbarx) f)_vx - (1/ε) ((vy - vbary) f)_vy = (1/ε) D (f_vxvx + f_vyvy)`. -/
theorem maxwellian2D_stationary_fp (n : ℝ) {R T D : ℝ} (hRT : 0 < R * T) (hD : D = R * T)
    (vbarx vbary ε vx vy : ℝ) :
    -(1 / ε) * deriv (fun wx ↦ (wx - vbarx) * maxwellian2D n R T vbarx vbary wx vy) vx -
        (1 / ε) * deriv (fun wy ↦ (wy - vbary) * maxwellian2D n R T vbarx vbary vx wy) vy =
      (1 / ε) * D *
        (deriv (fun wx ↦ deriv (fun zx ↦ maxwellian2D n R T vbarx vbary zx vy) wx) vx +
          deriv (fun wy ↦ deriv (fun zy ↦ maxwellian2D n R T vbarx vbary vx zy) wy) vy) := by
  let cx := n * maxwellian1D 1 R T vbary vy
  let cy := n * maxwellian1D 1 R T vbarx vx
  have hfx : (fun wx ↦ maxwellian2D n R T vbarx vbary wx vy) =
      fun wx ↦ cx * maxwellian1D 1 R T vbarx wx := by
    ext wx; rw [maxwellian2D_eq_factor n hRT]; simp only [cx]; ring
  have hfy : (fun wy ↦ maxwellian2D n R T vbarx vbary vx wy) =
      fun wy ↦ cy * maxwellian1D 1 R T vbary wy := by
    ext wy; rw [maxwellian2D_eq_factor n hRT]; simp only [cy]; ring
  have hx1 : (fun wx ↦ (wx - vbarx) * maxwellian2D n R T vbarx vbary wx vy) =
      fun wx ↦ cx * ((wx - vbarx) * maxwellian1D 1 R T vbarx wx) := by
    ext wx; rw [maxwellian2D_eq_factor n hRT]; simp only [cx]; ring
  have hy1 : (fun wy ↦ (wy - vbary) * maxwellian2D n R T vbarx vbary vx wy) =
      fun wy ↦ cy * ((wy - vbary) * maxwellian1D 1 R T vbary wy) := by
    ext wy; rw [maxwellian2D_eq_factor n hRT]; simp only [cy]; ring
  have hxd : deriv (fun wx ↦ deriv (fun zx ↦ maxwellian2D n R T vbarx vbary zx vy) wx) vx =
      cx * deriv (fun wx ↦ deriv (fun zx ↦ maxwellian1D 1 R T vbarx zx) wx) vx := by
    simp_rw [hfx, deriv_const_mul_field']
  have hyd : deriv (fun wy ↦ deriv (fun zy ↦ maxwellian2D n R T vbarx vbary vx zy) wy) vy =
      cy * deriv (fun wy ↦ deriv (fun zy ↦ maxwellian1D 1 R T vbary zy) wy) vy := by
    simp_rw [hfy, deriv_const_mul_field']
  rw [hx1, hy1, deriv_const_mul_field', deriv_const_mul_field', hxd, hyd]
  linear_combination cx * maxwellian1D_stationary_fp 1 hRT.ne' hD vbarx ε vx +
    cy * maxwellian1D_stationary_fp 1 hRT.ne' hD vbary ε vy

private lemma integral_iterated_add {g1 g2 : ℝ → ℝ → ℝ}
    (hg1 : ∀ vx, Integrable (g1 vx)) (hg2 : ∀ vx, Integrable (g2 vx))
    (hi1 : Integrable (fun vx ↦ ∫ vy, g1 vx vy))
    (hi2 : Integrable (fun vx ↦ ∫ vy, g2 vx vy)) :
    (∫ vx, ∫ vy, (g1 vx vy + g2 vx vy)) =
      (∫ vx, ∫ vy, g1 vx vy) + (∫ vx, ∫ vy, g2 vx vy) := by
  simp_rw [fun vx ↦ integral_add (hg1 vx) (hg2 vx)]; exact integral_add hi1 hi2

private lemma integral_mul_maxwellian2D (g h : ℝ → ℝ) (n : ℝ) {R T : ℝ} (hRT : 0 < R * T)
    (vbarx vbary : ℝ) (hg : Integrable (fun vx ↦ g vx * maxwellian1D 1 R T vbarx vx))
    (hh : Integrable (fun vy ↦ h vy * maxwellian1D 1 R T vbary vy)) :
    (∀ vx, Integrable (fun vy ↦ g vx * h vy * maxwellian2D n R T vbarx vbary vx vy)) ∧
      Integrable (fun vx ↦ ∫ vy, g vx * h vy * maxwellian2D n R T vbarx vbary vx vy) ∧
      (∫ vx, ∫ vy, g vx * h vy * maxwellian2D n R T vbarx vbary vx vy =
        n * (∫ vx, g vx * maxwellian1D 1 R T vbarx vx) *
          (∫ vy, h vy * maxwellian1D 1 R T vbary vy)) := by
  have hfac : ∀ vx vy, g vx * h vy * maxwellian2D n R T vbarx vbary vx vy =
      (n * (g vx * maxwellian1D 1 R T vbarx vx)) * (h vy * maxwellian1D 1 R T vbary vy) := by
    intro vx vy; rw [maxwellian2D_eq_factor n hRT]; ring
  have hin : ∀ vx, Integrable (fun vy ↦ g vx * h vy * maxwellian2D n R T vbarx vbary vx vy) :=
    fun vx ↦ by simpa only [hfac] using hh.const_mul _
  have hout_eq : (fun vx ↦ ∫ vy, g vx * h vy * maxwellian2D n R T vbarx vbary vx vy) =
      fun vx ↦ (n * ∫ vy, h vy * maxwellian1D 1 R T vbary vy) *
        (g vx * maxwellian1D 1 R T vbarx vx) := by
    ext vx; simp_rw [hfac, integral_const_mul]; ring
  refine ⟨hin, ?_, ?_⟩
  · rw [hout_eq]; exact hg.const_mul _
  · rw [hout_eq, integral_const_mul]; ring

private lemma sq_moment_maxwellian2D_info (n : ℝ) {R T : ℝ} (hRT : 0 < R * T)
    (vbarx vbary cx cy : ℝ) :
    (∀ vx, Integrable (fun vy ↦
      ((vx - cx) ^ 2 + (vy - cy) ^ 2) * maxwellian2D n R T vbarx vbary vx vy)) ∧
      Integrable (fun vx ↦ ∫ vy,
        ((vx - cx) ^ 2 + (vy - cy) ^ 2) * maxwellian2D n R T vbarx vbary vx vy) ∧
      (∫ vx, ∫ vy, ((vx - cx) ^ 2 + (vy - cy) ^ 2) *
        maxwellian2D n R T vbarx vbary vx vy =
        2 * R * n * T + n * ((vbarx - cx) ^ 2 + (vbary - cy) ^ 2)) := by
  have hix := integrable_moments_maxwellian1D 1 hRT vbarx cx
  have hiy := integrable_moments_maxwellian1D 1 hRT vbary cy
  have mx := maxwellian1D_moments 1 hRT vbarx cx
  have my := maxwellian1D_moments 1 hRT vbary cy
  have hx := integral_mul_maxwellian2D (fun vx ↦ (vx - cx) ^ 2) (fun _ ↦ 1) n hRT vbarx vbary
    hix.2.2 (by simpa using hiy.1)
  have hy := integral_mul_maxwellian2D (fun _ ↦ 1) (fun vy ↦ (vy - cy) ^ 2) n hRT vbarx vbary
    (by simpa using hix.1) hiy.2.2
  have hsplit : ∀ vx vy, ((vx - cx) ^ 2 + (vy - cy) ^ 2) * maxwellian2D n R T vbarx vbary vx vy =
      (vx - cx) ^ 2 * 1 * maxwellian2D n R T vbarx vbary vx vy +
      1 * (vy - cy) ^ 2 * maxwellian2D n R T vbarx vbary vx vy := fun vx vy ↦ by ring
  refine ⟨fun vx ↦ ?_, ?_, ?_⟩
  · simp_rw [hsplit]; exact (hx.1 vx).add (hy.1 vx)
  · simp_rw [hsplit, fun vx ↦ integral_add (hx.1 vx) (hy.1 vx)]
    exact hx.2.1.add hy.2.1
  · simp_rw [hsplit]
    rw [integral_iterated_add hx.1 hy.1 hx.2.1 hy.2.1, hx.2.2, hy.2.2]
    have hx1 : ∫ vx, 1 * maxwellian1D 1 R T vbarx vx = 1 := by simpa using mx.1
    have hy1 : ∫ vy, 1 * maxwellian1D 1 R T vbary vy = 1 := by simpa using my.1
    rw [hx1, hy1, mx.2.2, my.2.2]; ring

/-- Exact 2D Maxwellian macro-parameters (`n`, `vbar`, shifted second moment, and temperature
`T` at `cx = vbarx, cy = vbary`) matching `ELRKFV_paper.tex:1509-1516`. -/
theorem maxwellian2D_moments (n : ℝ) {R T : ℝ} (hRT : 0 < R * T) (vbarx vbary cx cy : ℝ) :
    (∫ vx, ∫ vy, maxwellian2D n R T vbarx vbary vx vy = n) ∧
      (∫ vx, ∫ vy, vx * maxwellian2D n R T vbarx vbary vx vy = n * vbarx) ∧
      (∫ vx, ∫ vy, vy * maxwellian2D n R T vbarx vbary vx vy = n * vbary) ∧
      (∫ vx, ∫ vy, ((vx - cx) ^ 2 + (vy - cy) ^ 2) *
        maxwellian2D n R T vbarx vbary vx vy =
        2 * R * n * T + n * ((vbarx - cx) ^ 2 + (vbary - cy) ^ 2)) := by
  have hix := integrable_moments_maxwellian1D 1 hRT vbarx 0
  have hiy := integrable_moments_maxwellian1D 1 hRT vbary 0
  have mx := maxwellian1D_moments 1 hRT vbarx 0
  have my := maxwellian1D_moments 1 hRT vbary 0
  have h0 := integral_mul_maxwellian2D (fun _ ↦ 1) (fun _ ↦ 1) n hRT vbarx vbary
    (by simpa using hix.1) (by simpa using hiy.1)
  have h1 := integral_mul_maxwellian2D (fun vx ↦ vx) (fun _ ↦ 1) n hRT vbarx vbary
    hix.2.1 (by simpa using hiy.1)
  have h2 := integral_mul_maxwellian2D (fun _ ↦ 1) (fun vy ↦ vy) n hRT vbarx vbary
    (by simpa using hix.1) hiy.2.1
  have hsq := sq_moment_maxwellian2D_info n hRT vbarx vbary cx cy
  refine ⟨?_, ?_, ?_, hsq.2.2⟩
  · have h0' := h0.2.2; simp only [one_mul] at h0'; rw [h0', mx.1, my.1]; ring
  · have h1' := h1.2.2; simp only [mul_one, one_mul] at h1'; rw [h1', mx.2.1, my.1]; ring
  · have h2' := h2.2.2; simp only [one_mul] at h2'; rw [h2', mx.1, my.2.1]; ring

/-- Macro-parameter conservation laws for a two-Maxwellian mixture `f1 + f2` (`n_mix`, `vbar_mix`,
and König/Huygens mixture temperature `T_mix`). -/
theorem maxwellian2D_mixture_macro {n1 n2 R T1 T2 v1x v1y v2x v2y : ℝ}
    (hR : 0 < R) (hT1 : 0 < T1) (hT2 : 0 < T2) (hn : n1 + n2 ≠ 0) :
    let f1 := maxwellian2D n1 R T1 v1x v1y
    let f2 := maxwellian2D n2 R T2 v2x v2y
    let vmX := (n1 * v1x + n2 * v2x) / (n1 + n2)
    let vmY := (n1 * v1y + n2 * v2y) / (n1 + n2)
    (∫ vx, ∫ vy, (f1 vx vy + f2 vx vy) = n1 + n2) ∧
      ((1 / (n1 + n2)) * ∫ vx, ∫ vy, vx * (f1 vx vy + f2 vx vy) = vmX) ∧
      ((1 / (n1 + n2)) * ∫ vx, ∫ vy, vy * (f1 vx vy + f2 vx vy) = vmY) ∧
      ((1 / (2 * R * (n1 + n2))) *
          ∫ vx, ∫ vy, ((vx - vmX) ^ 2 + (vy - vmY) ^ 2) * (f1 vx vy + f2 vx vy) =
        (n1 * T1 + n2 * T2) / (n1 + n2) +
          (n1 * n2) / (2 * R * (n1 + n2) ^ 2) * ((v1x - v2x) ^ 2 + (v1y - v2y) ^ 2)) := by
  have hRT1 := mul_pos hR hT1
  have hRT2 := mul_pos hR hT2
  let vmX := (n1 * v1x + n2 * v2x) / (n1 + n2)
  let vmY := (n1 * v1y + n2 * v2y) / (n1 + n2)
  have i1 := integrable_moments_maxwellian1D 1 hRT1 v1x 0
  have j1 := integrable_moments_maxwellian1D 1 hRT1 v1y 0
  have i2 := integrable_moments_maxwellian1D 1 hRT2 v2x 0
  have j2 := integrable_moments_maxwellian1D 1 hRT2 v2y 0
  have p01 := integral_mul_maxwellian2D (fun _ ↦ 1) (fun _ ↦ 1) n1 hRT1 v1x v1y
    (by simpa using i1.1) (by simpa using j1.1)
  have p02 := integral_mul_maxwellian2D (fun _ ↦ 1) (fun _ ↦ 1) n2 hRT2 v2x v2y
    (by simpa using i2.1) (by simpa using j2.1)
  have px1 := integral_mul_maxwellian2D (fun vx ↦ vx) (fun _ ↦ 1) n1 hRT1 v1x v1y
    i1.2.1 (by simpa using j1.1)
  have px2 := integral_mul_maxwellian2D (fun vx ↦ vx) (fun _ ↦ 1) n2 hRT2 v2x v2y
    i2.2.1 (by simpa using j2.1)
  have py1 := integral_mul_maxwellian2D (fun _ ↦ 1) (fun vy ↦ vy) n1 hRT1 v1x v1y
    (by simpa using i1.1) j1.2.1
  have py2 := integral_mul_maxwellian2D (fun _ ↦ 1) (fun vy ↦ vy) n2 hRT2 v2x v2y
    (by simpa using i2.1) j2.2.1
  have ps1 := sq_moment_maxwellian2D_info n1 hRT1 v1x v1y vmX vmY
  have ps2 := sq_moment_maxwellian2D_info n2 hRT2 v2x v2y vmX vmY
  have hm1 := maxwellian2D_moments n1 hRT1 v1x v1y vmX vmY
  have hm2 := maxwellian2D_moments n2 hRT2 v2x v2y vmX vmY
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hadd0 := integral_iterated_add p01.1 p02.1 p01.2.1 p02.2.1
    simp only [one_mul] at hadd0
    rw [hadd0, hm1.1, hm2.1]
  · simp_rw [mul_add]
    rw [integral_iterated_add (by simpa using px1.1) (by simpa using px2.1)
      (by simpa using px1.2.1) (by simpa using px2.2.1), hm1.2.1, hm2.2.1]
    field_simp [hn]
  · simp_rw [mul_add]
    rw [integral_iterated_add (by simpa using py1.1) (by simpa using py2.1)
      (by simpa using py1.2.1) (by simpa using py2.2.1), hm1.2.2.1, hm2.2.2.1]
    field_simp [hn]
  · simp_rw [mul_add]
    rw [integral_iterated_add ps1.1 ps2.1 ps1.2.1 ps2.2.1, hm1.2.2.2, hm2.2.2.2]
    dsimp only [vmX, vmY]; field_simp [hR.ne', hn]; ring

/-- Verification of the two-Maxwellian Table `\ref{2maxwells}` (`ELRKFV_paper.tex:1493-1502`)
parameters (`R = 1 / 6`, `n ≈ π`, `vbar ≈ 0`, `T ≈ 3` within `1e-10`). -/
theorem table_2maxwells_accuracy :
    let n1 : ℝ := 1.990964530353041
    let n2 : ℝ := 1.150628123236752
    let v1x : ℝ := 0.4979792385268875
    let v2x : ℝ := -0.8616676237412346
    let T1 : ℝ := 2.46518981703837
    let T2 : ℝ := 0.4107062104302872
    let R : ℝ := 1 / 6
    let vmX := (n1 * v1x + n2 * v2x) / (n1 + n2)
    let Tmix := (n1 * T1 + n2 * T2) / (n1 + n2) +
      (n1 * n2) / (2 * R * (n1 + n2) ^ 2) * (v1x - v2x) ^ 2
    |(n1 + n2) - Real.pi| < (1e-10 : ℝ) ∧
      |vmX| < (1e-10 : ℝ) ∧ |Tmix - 3| < (1e-10 : ℝ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  norm_num [abs_lt] at *
  exact ⟨by linarith, by linarith⟩

end TwoDConvectionDiffusion

end Papers.arxiv_2204_03682
