module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donna Calhoun, Erik Chudzik, Christiane
   Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement",
   arXiv:2205.07572, https://arxiv.org/abs/2205.07572, DOI:
   https://doi.org/10.1007/s10915-023-02106-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2205_07572.CartesianGrid
public import Papers.arxiv_2205_07572.ScalarEquations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Active Flux Methods for Variable-Coefficient Advective Transport (Sections 4.2 and 4.3)

Formalization of Sections 4.2 (Solid-body rotation, Remark 4.1) and
4.3 (Swirl flow, Theorem 4.2 `\label{theo:constant}`) of Donna Calhoun,
Erik Chudzik, and Christiane Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh
Refinement" (`arXiv:2205.07572`, CC BY 4.0), carried directly on canonical `ℝ → ℝ → ℝ`,
`ℝ → ℝ → ℝ → ℝ`, `ℤ × ℤ`, and `GridCellStorage` carriers:

1. **Variable-coefficient advective transport and stream-function velocities**:
   - Conservative and advective variable-coefficient PDE predicates (`IsVarAdvConsSol2D`,
     `IsVarAdvSol2D`, `IsSpaceTimeAdvConsSol2D`, `IsSpaceTimeAdvSol2D`) and divergence-free
     equivalences (`isVarAdvConsSol2D_iff_adv`, `isSpaceTimeAdvConsSol2D_iff_adv`).
   - General stream-function velocities `streamVelX`, `streamVelY` and Schwarz symmetry proof
     `isSpatialDivFree_streamVel` for $C^2$ stream functions.
2. **Solid-body rotation (`\label{sec:solidBody}`, Remark 4.1)**:
   - Stream function `solidBodyStream`, velocity components `solidBodyVelX`, `solidBodyVelY`,
     stream-function derivatives, divergence-free property `isSpatialDivFree_solidBody`, and
     equivalence of conservative `\label{eqn:solidbody}` and advective `\label{eqn:solidbody2}`.
   - Analytical characteristics `solidBodyCharX`, `solidBodyCharY` solving
     `\label{eqn:characteristics_adv}` with existence, ODE uniqueness, semigroup law, radius
     conservation, $2n$-periodicity, and exact PDE evolution `solidBody_exact_evolution`.
   - Solid-body Active Flux numerical fluxes `solidBodyFluxF` and `solidBodyFluxG` via
     `simpsonFlux2D`, closed-form constant-state flux formulas, and constant-state preservation
     `solidBody_preserves_constant_states` (and end-to-end `GridCellStorage` version).
3. **Swirl flow (`\label{sec:swirl}`, Theorem 4.2 `\label{theo:constant}`)**:
   - Time-dependent swirl stream function `swirlStream`, staggered finite-difference velocities
     `fdVelX`, `fdVelY` for arbitrary `Ψ : ℝ → ℝ → ℝ → ℝ`, and exact
     discrete divergence cancellation `fdVel_discrete_div_free`.
   - Classical RK4 backward characteristic tracer `rk4Step2D` / `rk4Back2D`, modified
     constant-state-preserving Simpson fluxes `swirlFluxF` and
     `swirlFluxG`, time-level cancellation `swirlTimeLevelCancel`,
     Theorem 4.2 (`swirl_preserves_constant_states`, `swirlActiveFlux_preserves_constant_states`,
     and `swirl_stream_preserves_constant_states`), concrete non-trivial cancellation witnesses at
     `(0, 0)` and `(1, 1)`, and a sharpness witness showing why staggered `fdVel` and modified
     fluxes are needed.

## Main declarations

- `IsVarAdvConsSol2D`, `IsVarAdvSol2D`, `IsSpaceTimeAdvConsSol2D`, `IsSpaceTimeAdvSol2D`,
  `IsSpatialDivFree`, `IsSpaceTimeDivFree`, `streamVelX`, `streamVelY`,
  `isSpatialDivFree_streamVel`, `isVarAdvConsSol2D_iff_adv`, `isSpaceTimeAdvConsSol2D_iff_adv`.
- `solidBodyStream`, `solidBodyVelX`, `solidBodyVelY`, `solidBodyVelX_eq_neg_dy_stream`,
  `solidBodyVelY_eq_dx_stream`, `isSpatialDivFree_solidBody`,
  `isVarAdvConsSol2D_solidBody_iff_adv`, `solidBodyCharX`, `solidBodyCharY`,
  `solidBodyChar_solves_ode`, `solidBodyChar_unique_of_ode`, `solidBodyCharX_periodic_two_nat`,
  `solidBodyCharY_periodic_two_nat`, `solidBody_exact_evolution`,
  `solidBody_solution_periodic_two_nat`, `solidBodyPointVal`, `solidBodyFluxF`, `solidBodyFluxG`,
  `solidBodyFluxF_const`, `solidBodyFluxG_const`, `solidBody_preserves_constant_states`,
  `solidBodyActiveFlux_preserves_constant_states`.
- `swirlStream`, `fdVelX`, `fdVelY`, `fdVel_discrete_div_free`, `rk4Step2D`, `rk4Back2D`,
  `swirlPointVal`, `swirlFluxF`, `swirlFluxG`, `swirlFluxF_eq_iterated_simpsonAvg`,
  `swirlFluxG_eq_iterated_simpsonAvg`, `swirlTimeLevelCancel`, `swirl_preserves_constant_states`,
  `swirlActiveFlux_preserves_constant_states`, `swirl_stream_preserves_constant_states`,
  `swirl_constant_state_witness_origin`, `swirl_stream_constant_state_witness`,
  `not_naiveSimpson_preserves_constant_states`.

## Source correspondence

- `af_amr.tex`:
  - Section 4.2, equations (546)–(573), and Remark 4.1.
  - Section 4.3, and Theorem 4.2.

## Formalization Notes

None in the theorem statements; in the proof display of `\label{theo:constant}` in Section 4.3
(line 799), the final term $\Psi(x_{i-\frac{1}{2}}, y_{j+\frac{1}{2}}, t_n)$ is a minor
typographical subscript slip for $\Psi(x_{i-\frac{1}{2}}, y_{j-\frac{1}{2}}, t_n)$, leaving the
theorem and equality untouched.
-/

@[expose] public section

namespace Papers.arxiv_2205_07572

open NumericalAnalysis.FiniteVolume Quadrature

/-! ### 1. Variable-Coefficient Advective Transport and Stream Functions -/

section VariableAdvection

/-- Conservative form of the 2D spatially varying linear advective transport equation
$\partial_t q + \partial_x (a(x, y) q) + \partial_y (b(x, y) q) = 0$. -/
def IsVarAdvConsSol2D (a b : ℝ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t,
    dt q x y t +
      dx (fun x' y' t' ↦ a x' y' * q x' y' t') x y t +
      dy (fun x' y' t' ↦ b x' y' * q x' y' t') x y t = 0

/-- Advective form of the 2D spatially varying linear advection equation
$\partial_t q + a(x, y) \partial_x q + b(x, y) \partial_y q = 0$. -/
def IsVarAdvSol2D (a b : ℝ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, dt q x y t + a x y * dx q x y t + b x y * dy q x y t = 0

theorem isVarAdvConsSol2D_iff (a b : ℝ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ) :
    IsVarAdvConsSol2D a b q ↔
      ∀ x y t, dt q x y t + dx (fun x' y' t' ↦ a x' y' * q x' y' t') x y t +
        dy (fun x' y' t' ↦ b x' y' * q x' y' t') x y t = 0 := Iff.rfl

theorem isVarAdvSol2D_iff (a b : ℝ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ) :
    IsVarAdvSol2D a b q ↔
      ∀ x y t, dt q x y t + a x y * dx q x y t + b x y * dy q x y t = 0 := Iff.rfl

/-- Conservative form of the 2D space-time varying advective transport equation
$\partial_t q + \partial_x (a(x, y, t) q) + \partial_y (b(x, y, t) q) = 0$. -/
def IsSpaceTimeAdvConsSol2D (a b q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t,
    dt q x y t +
      dx (fun x' y' t' ↦ a x' y' t' * q x' y' t') x y t +
      dy (fun x' y' t' ↦ b x' y' t' * q x' y' t') x y t = 0

/-- Advective form of the 2D space-time varying linear advection equation
$\partial_t q + a(x, y, t) \partial_x q + b(x, y, t) \partial_y q = 0$. -/
def IsSpaceTimeAdvSol2D (a b q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, dt q x y t + a x y t * dx q x y t + b x y t * dy q x y t = 0

theorem isSpaceTimeAdvConsSol2D_iff (a b q : ℝ → ℝ → ℝ → ℝ) :
    IsSpaceTimeAdvConsSol2D a b q ↔
      ∀ x y t, dt q x y t + dx (fun x' y' t' ↦ a x' y' t' * q x' y' t') x y t +
        dy (fun x' y' t' ↦ b x' y' t' * q x' y' t') x y t = 0 := Iff.rfl

theorem isSpaceTimeAdvSol2D_iff (a b q : ℝ → ℝ → ℝ → ℝ) :
    IsSpaceTimeAdvSol2D a b q ↔
      ∀ x y t, dt q x y t + a x y t * dx q x y t + b x y t * dy q x y t = 0 := Iff.rfl

/-- Divergence-free condition $\partial_x a(x, y) + \partial_y b(x, y) = 0$ for a spatial
velocity field $(a, b)$. -/
def IsSpatialDivFree (a b : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, deriv (fun s ↦ a s y) x + deriv (fun s ↦ b x s) y = 0

theorem isSpatialDivFree_iff (a b : ℝ → ℝ → ℝ) :
    IsSpatialDivFree a b ↔ ∀ x y, deriv (fun s ↦ a s y) x + deriv (fun s ↦ b x s) y = 0 := Iff.rfl

/-- Spatial divergence-free condition $\partial_x a(x, y, t) + \partial_y b(x, y, t) = 0$ for a
space-time velocity field $(a, b)$. -/
def IsSpaceTimeDivFree (a b : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, dx a x y t + dy b x y t = 0

theorem isSpaceTimeDivFree_iff (a b : ℝ → ℝ → ℝ → ℝ) :
    IsSpaceTimeDivFree a b ↔ ∀ x y t, dx a x y t + dy b x y t = 0 := Iff.rfl

/-- First velocity component $a(x, y) = -\partial_y \Psi(x, y)$ induced by a 2D stream function
$\Psi$. -/
noncomputable def streamVelX (Ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := -deriv (fun s ↦ Ψ x s) y

/-- Second velocity component $b(x, y) = \partial_x \Psi(x, y)$ induced by a 2D stream function
$\Psi$. -/
noncomputable def streamVelY (Ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s ↦ Ψ s y) x

theorem streamVelX_def (Ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamVelX Ψ x y = -deriv (fun s ↦ Ψ x s) y := rfl

theorem streamVelY_def (Ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamVelY Ψ x y = deriv (fun s ↦ Ψ s y) x := rfl

private lemma fderiv_fst_slice2 {f : ℝ × ℝ → ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x, y)) :
    deriv (fun s ↦ f (s, y)) x = fderiv ℝ f (x, y) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  simpa [Function.comp_def] using (hf.hasFDerivAt.comp_hasDerivAt x h1).deriv

private lemma fderiv_snd_slice2 {f : ℝ × ℝ → ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x, y)) :
    deriv (fun s ↦ f (x, s)) y = fderiv ℝ f (x, y) (0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  simpa [Function.comp_def] using (hf.hasFDerivAt.comp_hasDerivAt y h1).deriv

/-- Any $C^2$ stream function $\Psi : \mathbb{R}^2 \to \mathbb{R}$ induces a divergence-free
velocity field $(-\partial_y \Psi, \partial_x \Psi)$ via Schwarz's theorem. -/
theorem isSpatialDivFree_streamVel {Ψ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ)) :
    IsSpatialDivFree (streamVelX Ψ) (streamVelY Ψ) := by
  intro x y
  have h1 : ContDiff ℝ (1 + 1 : ℕ∞) (Function.uncurry Ψ) := hΨ
  let gx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry Ψ) q (1, 0)
  let gy : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry Ψ) q (0, 1)
  have hDx : ContDiff ℝ 1 gx := (h1.fderiv_right (by norm_cast)).clm_apply contDiff_const
  have hDy : ContDiff ℝ 1 gy := (h1.fderiv_right (by norm_cast)).clm_apply contDiff_const
  have hF : HasFDerivAt gy ((fderiv ℝ (fderiv ℝ (Function.uncurry Ψ)) (x, y)).flip (0, 1)) (x, y) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, y)
      (((hΨ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  have hG : HasFDerivAt gx ((fderiv ℝ (fderiv ℝ (Function.uncurry Ψ)) (x, y)).flip (1, 0)) (x, y) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, y)
      (((hΨ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  have hsy : ∀ u v, deriv (fun s ↦ Ψ u s) v = gy (u, v) := fun u v ↦
    fderiv_snd_slice2 ((hΨ.differentiable (by simp)) (u, v))
  have hsx : ∀ u v, streamVelY Ψ u v = gx (u, v) := fun u v ↦
    fderiv_fst_slice2 ((hΨ.differentiable (by simp)) (u, v))
  have hdx_neg : deriv (fun s ↦ streamVelX Ψ s y) x = -deriv (fun s ↦ gy (s, y)) x := by
    simp only [streamVelX_def, hsy]
    exact deriv.fun_neg
  have hdx_eval : deriv (fun s ↦ gy (s, y)) x =
      (fderiv ℝ (fderiv ℝ (Function.uncurry Ψ)) (x, y)) (1, 0) (0, 1) := by
    rw [fderiv_fst_slice2 ((hDy.differentiable one_ne_zero) (x, y)), hF.fderiv]; rfl
  have hdy_eval : deriv (fun s ↦ streamVelY Ψ x s) y =
      (fderiv ℝ (fderiv ℝ (Function.uncurry Ψ)) (x, y)) (0, 1) (1, 0) := by
    simp_rw [hsx]
    rw [fderiv_snd_slice2 ((hDx.differentiable one_ne_zero) (x, y)), hG.fderiv]; rfl
  rw [hdx_neg, hdx_eval, hdy_eval, (hΨ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]
  ring

/-- Equivalence of conservative and advective forms for space-time varying advection under
coordinatewise spatial differentiability and spatial divergence-freeness. -/
theorem isSpaceTimeAdvConsSol2D_iff_adv {a b q : ℝ → ℝ → ℝ → ℝ}
    (hax : ∀ x y t, DifferentiableAt ℝ (fun s ↦ a s y t) x)
    (hby : ∀ x y t, DifferentiableAt ℝ (fun s ↦ b x s t) y)
    (hqx : ∀ x y t, DifferentiableAt ℝ (fun s ↦ q s y t) x)
    (hqy : ∀ x y t, DifferentiableAt ℝ (fun s ↦ q x s t) y)
    (hdiv : IsSpaceTimeDivFree a b) :
    IsSpaceTimeAdvConsSol2D a b q ↔ IsSpaceTimeAdvSol2D a b q := by
  simp only [isSpaceTimeAdvConsSol2D_iff, isSpaceTimeAdvSol2D_iff]
  refine forall₃_congr fun x y t ↦ ?_
  have hdxm : dx (fun x' y' t' ↦ a x' y' t' * q x' y' t') x y t =
      dx a x y t * q x y t + a x y t * dx q x y t := by
    rw [dx_def, dx_def, dx_def]; exact ((hax x y t).hasDerivAt.mul (hqx x y t).hasDerivAt).deriv
  have hdym : dy (fun x' y' t' ↦ b x' y' t' * q x' y' t') x y t =
      dy b x y t * q x y t + b x y t * dy q x y t := by
    rw [dy_def, dy_def, dy_def]; exact ((hby x y t).hasDerivAt.mul (hqy x y t).hasDerivAt).deriv
  have hcancel : dx a x y t * q x y t + dy b x y t * q x y t = 0 := by
    rw [← add_mul, hdiv x y t, zero_mul]
  rw [hdxm, hdym]
  constructor <;> intro h <;> linarith

/-- Equivalence of conservative and advective forms for spatially varying advection under
coordinatewise spatial differentiability and divergence-freeness. -/
theorem isVarAdvConsSol2D_iff_adv {a b : ℝ → ℝ → ℝ} {q : ℝ → ℝ → ℝ → ℝ}
    (hax : ∀ x y, DifferentiableAt ℝ (fun s ↦ a s y) x)
    (hby : ∀ x y, DifferentiableAt ℝ (fun s ↦ b x s) y)
    (hqx : ∀ x y t, DifferentiableAt ℝ (fun s ↦ q s y t) x)
    (hqy : ∀ x y t, DifferentiableAt ℝ (fun s ↦ q x s t) y)
    (hdiv : IsSpatialDivFree a b) :
    IsVarAdvConsSol2D a b q ↔ IsVarAdvSol2D a b q := by
  have hst := isSpaceTimeAdvConsSol2D_iff_adv
    (a := fun x y _ ↦ a x y) (b := fun x y _ ↦ b x y) (q := q)
    (fun x y _ ↦ hax x y) (fun x y _ ↦ hby x y) hqx hqy (fun x y _ ↦ hdiv x y)
  simpa only [IsVarAdvConsSol2D, IsVarAdvSol2D, IsSpaceTimeAdvConsSol2D, IsSpaceTimeAdvSol2D]
    using hst

end VariableAdvection

/-! ### 2. Solid-Body Rotation (Section 4.2 and Remark 4.1) -/

section SolidBodyRotation

/-- Stream function $\Psi(x, y) = \frac{\pi}{2}(x^2 + y^2)$ for solid-body rotation. -/
noncomputable def solidBodyStream (x y : ℝ) : ℝ := (Real.pi / 2) * (x ^ 2 + y ^ 2)

/-- Horizontal velocity component $a(x, y) = -\pi y$ for solid-body rotation. -/
noncomputable def solidBodyVelX (_ y : ℝ) : ℝ := -Real.pi * y

/-- Vertical velocity component $b(x, y) = \pi x$ for solid-body rotation. -/
noncomputable def solidBodyVelY (x _ : ℝ) : ℝ := Real.pi * x

theorem solidBodyStream_def (x y : ℝ) :
    solidBodyStream x y = (Real.pi / 2) * (x ^ 2 + y ^ 2) := rfl

theorem solidBodyVelX_def (x y : ℝ) : solidBodyVelX x y = -Real.pi * y := rfl

theorem solidBodyVelY_def (x y : ℝ) : solidBodyVelY x y = Real.pi * x := rfl

/-- Exact $x$-partial derivative $\partial_x \Psi(x, y) = \pi x$ of `solidBodyStream`. -/
theorem hasDerivAt_solidBodyStream_x (x y : ℝ) :
    HasDerivAt (fun s ↦ solidBodyStream s y) (Real.pi * x) x := by
  have h := ((hasDerivAt_pow 2 x).fun_add (hasDerivAt_const x (y ^ 2))).const_mul (Real.pi / 2)
  have hd : Real.pi / 2 * (((2 : ℕ) : ℝ) * x ^ (2 - 1) + 0) = Real.pi * x := by
    norm_num; ring
  simpa only [solidBodyStream_def, hd] using h

/-- Exact $y$-partial derivative $\partial_y \Psi(x, y) = \pi y$ of `solidBodyStream`. -/
theorem hasDerivAt_solidBodyStream_y (x y : ℝ) :
    HasDerivAt (fun s ↦ solidBodyStream x s) (Real.pi * y) y := by
  have h := ((hasDerivAt_const y (x ^ 2)).fun_add (hasDerivAt_pow 2 y)).const_mul (Real.pi / 2)
  have hd : Real.pi / 2 * (0 + ((2 : ℕ) : ℝ) * y ^ (2 - 1)) = Real.pi * y := by
    norm_num; ring
  simpa only [solidBodyStream_def, hd] using h

/-- Verification that $a(x, y) = -\partial_y \Psi(x, y)$ for solid-body rotation. -/
theorem solidBodyVelX_eq_neg_dy_stream (x y : ℝ) :
    solidBodyVelX x y = -deriv (fun s ↦ solidBodyStream x s) y := by
  rw [(hasDerivAt_solidBodyStream_y x y).deriv, solidBodyVelX_def]; ring

/-- Verification that $b(x, y) = \partial_x \Psi(x, y)$ for solid-body rotation. -/
theorem solidBodyVelY_eq_dx_stream (x y : ℝ) :
    solidBodyVelY x y = deriv (fun s ↦ solidBodyStream s y) x := by
  rw [(hasDerivAt_solidBodyStream_x x y).deriv, solidBodyVelY_def]

theorem solidBodyVelX_eq_streamVelX (x y : ℝ) :
    solidBodyVelX x y = streamVelX solidBodyStream x y := solidBodyVelX_eq_neg_dy_stream x y

theorem solidBodyVelY_eq_streamVelY (x y : ℝ) :
    solidBodyVelY x y = streamVelY solidBodyStream x y := solidBodyVelY_eq_dx_stream x y

/-- The solid-body rotation velocity field $(-\pi y, \pi x)$ is divergence-free. -/
theorem isSpatialDivFree_solidBody : IsSpatialDivFree solidBodyVelX solidBodyVelY := by
  intro x y
  simp only [solidBodyVelX_def, solidBodyVelY_def, deriv_const', add_zero]

/-- Equivalence between conservative and advective forms of the solid-body rotation PDE under
coordinatewise spatial differentiability. -/
theorem isVarAdvConsSol2D_solidBody_iff_adv {q : ℝ → ℝ → ℝ → ℝ}
    (hqx : ∀ x y t, DifferentiableAt ℝ (fun s ↦ q s y t) x)
    (hqy : ∀ x y t, DifferentiableAt ℝ (fun s ↦ q x s t) y) :
    IsVarAdvConsSol2D solidBodyVelX solidBodyVelY q ↔
      IsVarAdvSol2D solidBodyVelX solidBodyVelY q :=
  isVarAdvConsSol2D_iff_adv
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    hqx hqy isSpatialDivFree_solidBody

/-- Jointly differentiable specialization of `isVarAdvConsSol2D_solidBody_iff_adv`. -/
theorem isVarAdvConsSol2D_solidBody_iff_adv_of_differentiable {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2)) :
    IsVarAdvConsSol2D solidBodyVelX solidBodyVelY q ↔
      IsVarAdvSol2D solidBodyVelX solidBodyVelY q :=
  isVarAdvConsSol2D_solidBody_iff_adv
    (fun x y t ↦ differentiableAt_x_of_joint (hq (x, y, t)))
    (fun x y t ↦ differentiableAt_y_of_joint (hq (x, y, t)))

/-- Analytical $x$-characteristic $x(t) = -y_0 \sin(\pi t) + x_0 \cos(\pi t)$ for solid-body
rotation starting at $(x_0, y_0)$. -/
noncomputable def solidBodyCharX (x₀ y₀ t : ℝ) : ℝ :=
  -y₀ * Real.sin (Real.pi * t) + x₀ * Real.cos (Real.pi * t)

/-- Analytical $y$-characteristic $y(t) = y_0 \cos(\pi t) + x_0 \sin(\pi t)$ for solid-body
rotation starting at $(x_0, y_0)$. -/
noncomputable def solidBodyCharY (x₀ y₀ t : ℝ) : ℝ :=
  y₀ * Real.cos (Real.pi * t) + x₀ * Real.sin (Real.pi * t)

theorem solidBodyCharX_def (x₀ y₀ t : ℝ) :
    solidBodyCharX x₀ y₀ t = -y₀ * Real.sin (Real.pi * t) + x₀ * Real.cos (Real.pi * t) := rfl

theorem solidBodyCharY_def (x₀ y₀ t : ℝ) :
    solidBodyCharY x₀ y₀ t = y₀ * Real.cos (Real.pi * t) + x₀ * Real.sin (Real.pi * t) := rfl

@[simp, grind =]
theorem solidBodyCharX_zero (x₀ y₀ : ℝ) : solidBodyCharX x₀ y₀ 0 = x₀ := by
  simp [solidBodyCharX_def]

@[simp, grind =]
theorem solidBodyCharY_zero (x₀ y₀ : ℝ) : solidBodyCharY x₀ y₀ 0 = y₀ := by
  simp [solidBodyCharY_def]

/-- Exact time derivative of `solidBodyCharX` satisfying $x'(t) = a(x(t), y(t))$. -/
theorem solidBodyCharX_hasDerivAt (x₀ y₀ t : ℝ) :
    HasDerivAt (solidBodyCharX x₀ y₀)
      (solidBodyVelX (solidBodyCharX x₀ y₀ t) (solidBodyCharY x₀ y₀ t)) t := by
  have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h := ((hpi.sin).const_mul (-y₀)).fun_add ((hpi.cos).const_mul x₀)
  have hd : -y₀ * (Real.cos (Real.pi * t) * Real.pi) + x₀ * (-Real.sin (Real.pi * t) * Real.pi) =
      solidBodyVelX (solidBodyCharX x₀ y₀ t) (solidBodyCharY x₀ y₀ t) := by
    simp only [solidBodyVelX_def, solidBodyCharY_def]; ring
  rwa [hd] at h

/-- Exact time derivative of `solidBodyCharY` satisfying $y'(t) = b(x(t), y(t))$. -/
theorem solidBodyCharY_hasDerivAt (x₀ y₀ t : ℝ) :
    HasDerivAt (solidBodyCharY x₀ y₀)
      (solidBodyVelY (solidBodyCharX x₀ y₀ t) (solidBodyCharY x₀ y₀ t)) t := by
  have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h := ((hpi.cos).const_mul y₀).fun_add ((hpi.sin).const_mul x₀)
  have hd : y₀ * (-Real.sin (Real.pi * t) * Real.pi) + x₀ * (Real.cos (Real.pi * t) * Real.pi) =
      solidBodyVelY (solidBodyCharX x₀ y₀ t) (solidBodyCharY x₀ y₀ t) := by
    simp only [solidBodyVelY_def, solidBodyCharX_def]; ring
  rwa [hd] at h

/-- `(solidBodyCharX x₀ y₀, solidBodyCharY x₀ y₀)` solves the solid-body characteristic ODE
system with initial condition `(x₀, y₀)`. -/
theorem solidBodyChar_solves_ode (x₀ y₀ : ℝ) :
    solidBodyCharX x₀ y₀ 0 = x₀ ∧ solidBodyCharY x₀ y₀ 0 = y₀ ∧
      ∀ t,
        HasDerivAt (solidBodyCharX x₀ y₀)
            (solidBodyVelX (solidBodyCharX x₀ y₀ t) (solidBodyCharY x₀ y₀ t)) t ∧
          HasDerivAt (solidBodyCharY x₀ y₀)
            (solidBodyVelY (solidBodyCharX x₀ y₀ t) (solidBodyCharY x₀ y₀ t)) t :=
  ⟨solidBodyCharX_zero x₀ y₀, solidBodyCharY_zero x₀ y₀,
    fun t ↦ ⟨solidBodyCharX_hasDerivAt x₀ y₀ t, solidBodyCharY_hasDerivAt x₀ y₀ t⟩⟩

/-- **Uniqueness of solid-body characteristics**: any differentiable trajectory $(x, y)$ solving
the solid-body characteristic ODE with $(x(0), y(0)) = (x_0, y_0)$ agrees with
`(solidBodyCharX x₀ y₀, solidBodyCharY x₀ y₀)` everywhere. -/
theorem solidBodyChar_unique_of_ode {x y : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀)
    (hx : ∀ t, HasDerivAt x (solidBodyVelX (x t) (y t)) t)
    (hy : ∀ t, HasDerivAt y (solidBodyVelY (x t) (y t)) t) (t : ℝ) :
    x t = solidBodyCharX x₀ y₀ t ∧ y t = solidBodyCharY x₀ y₀ t := by
  let u : ℝ → ℝ := fun s ↦ x s * Real.cos (Real.pi * s) + y s * Real.sin (Real.pi * s)
  let v : ℝ → ℝ := fun s ↦ -x s * Real.sin (Real.pi * s) + y s * Real.cos (Real.pi * s)
  have hu : ∀ s, HasDerivAt u 0 s := by
    intro s
    have hpi : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    have hsum := ((hx s).fun_mul hpi.cos).fun_add ((hy s).fun_mul hpi.sin)
    convert hsum using 1
    simp only [solidBodyVelX_def, solidBodyVelY_def]; ring
  have hv : ∀ s, HasDerivAt v 0 s := by
    intro s
    have hpi : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    have hsum := (((hx s).fun_neg).fun_mul hpi.sin).fun_add ((hy s).fun_mul hpi.cos)
    convert hsum using 1
    simp only [solidBodyVelX_def, solidBodyVelY_def]; ring
  have hu0 : u t = x₀ := by
    rw [is_const_of_deriv_eq_zero (fun s ↦ (hu s).differentiableAt)
      (fun s ↦ (hu s).deriv) t 0]
    simp [u, hx0, hy0]
  have hv0 : v t = y₀ := by
    rw [is_const_of_deriv_eq_zero (fun s ↦ (hv s).differentiableAt)
      (fun s ↦ (hv s).deriv) t 0]
    simp [v, hx0, hy0]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
  constructor
  · calc
      x t = x t * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := by
            rw [hsc, mul_one]
      _ = u t * Real.cos (Real.pi * t) - v t * Real.sin (Real.pi * t) := by
            dsimp [u, v]; ring
      _ = solidBodyCharX x₀ y₀ t := by rw [hu0, hv0, solidBodyCharX_def]; ring
  · calc
      y t = y t * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := by
            rw [hsc, mul_one]
      _ = u t * Real.sin (Real.pi * t) + v t * Real.cos (Real.pi * t) := by
            dsimp [u, v]; ring
      _ = solidBodyCharY x₀ y₀ t := by rw [hu0, hv0, solidBodyCharY_def]; ring

/-- Semigroup flow property for `solidBodyCharX`. -/
theorem solidBodyCharX_add (x₀ y₀ s t : ℝ) :
    solidBodyCharX (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) t =
      solidBodyCharX x₀ y₀ (s + t) := by
  simp only [solidBodyCharX_def, solidBodyCharY_def, mul_add, Real.sin_add, Real.cos_add]; ring

/-- Semigroup flow property for `solidBodyCharY`. -/
theorem solidBodyCharY_add (x₀ y₀ s t : ℝ) :
    solidBodyCharY (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) t =
      solidBodyCharY x₀ y₀ (s + t) := by
  simp only [solidBodyCharX_def, solidBodyCharY_def, mul_add, Real.sin_add, Real.cos_add]; ring

/-- Exact radius-squared preservation along solid-body rotation characteristics. -/
theorem solidBodyChar_norm_sq (x₀ y₀ t : ℝ) :
    solidBodyCharX x₀ y₀ t ^ 2 + solidBodyCharY x₀ y₀ t ^ 2 = x₀ ^ 2 + y₀ ^ 2 := by
  simp only [solidBodyCharX_def, solidBodyCharY_def]
  linear_combination (x₀ ^ 2 + y₀ ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * t)

/-- Integer $2k$-periodicity of `solidBodyCharX`. -/
theorem solidBodyCharX_periodic_two_int (x₀ y₀ : ℝ) (k : ℤ) :
    solidBodyCharX x₀ y₀ (2 * (k : ℝ)) = x₀ := by
  have hs : Real.sin (Real.pi * (2 * (k : ℝ))) = 0 := by
    rw [show Real.pi * (2 * (k : ℝ)) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  have hc : Real.cos (Real.pi * (2 * (k : ℝ))) = 1 := by
    rw [show Real.pi * (2 * (k : ℝ)) = (k : ℝ) * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
  rw [solidBodyCharX_def, hs, hc]; ring

/-- Integer $2k$-periodicity of `solidBodyCharY`. -/
theorem solidBodyCharY_periodic_two_int (x₀ y₀ : ℝ) (k : ℤ) :
    solidBodyCharY x₀ y₀ (2 * (k : ℝ)) = y₀ := by
  have hs : Real.sin (Real.pi * (2 * (k : ℝ))) = 0 := by
    rw [show Real.pi * (2 * (k : ℝ)) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  have hc : Real.cos (Real.pi * (2 * (k : ℝ))) = 1 := by
    rw [show Real.pi * (2 * (k : ℝ)) = (k : ℝ) * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
  rw [solidBodyCharY_def, hs, hc]; ring

/-- Natural $2n$-periodicity of `solidBodyCharX`: after $n \in \mathbb{N}$ full rotations ($t =
2n$), every characteristic returns to its initial $x_0$-coordinate. -/
@[simp, grind =]
theorem solidBodyCharX_periodic_two_nat (x₀ y₀ : ℝ) (n : ℕ) :
    solidBodyCharX x₀ y₀ (2 * (n : ℝ)) = x₀ := by
  simpa using solidBodyCharX_periodic_two_int x₀ y₀ (n : ℤ)

/-- Natural $2n$-periodicity of `solidBodyCharY`: after $n \in \mathbb{N}$ full rotations ($t =
2n$), every characteristic returns to its initial $y_0$-coordinate. -/
@[simp, grind =]
theorem solidBodyCharY_periodic_two_nat (x₀ y₀ : ℝ) (n : ℕ) :
    solidBodyCharY x₀ y₀ (2 * (n : ℝ)) = y₀ := by
  simpa using solidBodyCharY_periodic_two_int x₀ y₀ (n : ℤ)

/-- **Exact evolution formula for solid-body rotation**: any jointly differentiable solution $q$
of `IsVarAdvSol2D solidBodyVelX solidBodyVelY q` satisfies
$q(x, y, t + \tau) = q(x(-\tau), y(-\tau), t)$. -/
theorem solidBody_exact_evolution {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2))
    (hsol : IsVarAdvSol2D solidBodyVelX solidBodyVelY q) (x y t τ : ℝ) :
    q x y (t + τ) = q (solidBodyCharX x y (-τ)) (solidBodyCharY x y (-τ)) t := by
  let x₀ := solidBodyCharX x y (-(t + τ))
  let y₀ := solidBodyCharY x y (-(t + τ))
  have hconst : ∀ s, HasDerivAt
      (fun r ↦ q (solidBodyCharX x₀ y₀ r) (solidBodyCharY x₀ y₀ r) r) 0 s := by
    intro s
    have hcomp : HasDerivAt (fun r ↦ q (solidBodyCharX x₀ y₀ r) (solidBodyCharY x₀ y₀ r) r)
        (solidBodyVelX (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) *
            dx q (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) s +
          solidBodyVelY (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) *
            dy q (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) s +
          1 * dt q (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) s) s := by
      simpa only [id_eq] using
        hasDerivAt_comp_prod3 (hq (solidBodyCharX x₀ y₀ s, solidBodyCharY x₀ y₀ s, s))
          (solidBodyCharX_hasDerivAt x₀ y₀ s) (solidBodyCharY_hasDerivAt x₀ y₀ s)
          (hasDerivAt_id s)
    have hpde := hsol (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) s
    have hz : solidBodyVelX (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) *
          dx q (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) s +
        solidBodyVelY (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) *
          dy q (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) s +
        1 * dt q (solidBodyCharX x₀ y₀ s) (solidBodyCharY x₀ y₀ s) s = 0 := by linarith
    rwa [hz] at hcomp
  have heq := is_const_of_deriv_eq_zero
    (fun s ↦ (hconst s).differentiableAt) (fun s ↦ (hconst s).deriv) (t + τ) t
  have hx1 : solidBodyCharX x₀ y₀ (t + τ) = x := by
    dsimp [x₀, y₀]; rw [solidBodyCharX_add, neg_add_cancel, solidBodyCharX_zero]
  have hy1 : solidBodyCharY x₀ y₀ (t + τ) = y := by
    dsimp [x₀, y₀]; rw [solidBodyCharY_add, neg_add_cancel, solidBodyCharY_zero]
  have hx2 : solidBodyCharX x₀ y₀ t = solidBodyCharX x y (-τ) := by
    dsimp [x₀, y₀]; rw [solidBodyCharX_add, show -(t + τ) + t = -τ by ring]
  have hy2 : solidBodyCharY x₀ y₀ t = solidBodyCharY x y (-τ) := by
    dsimp [x₀, y₀]; rw [solidBodyCharY_add, show -(t + τ) + t = -τ by ring]
  rwa [hx1, hy1, hx2, hy2] at heq

/-- **Periodic return at $t = 2n$**: any jointly differentiable solution $q$ of the solid-body
rotation PDE agrees with its initial data at $t = 2n$ for every $n \in \mathbb{N}$. -/
theorem solidBody_solution_periodic_two_nat {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2))
    (hsol : IsVarAdvSol2D solidBodyVelX solidBodyVelY q) (x y : ℝ) (n : ℕ) :
    q x y (2 * (n : ℝ)) = q x y 0 := by
  have hev := solidBody_exact_evolution hq hsol x y 0 (2 * (n : ℝ))
  have hx : solidBodyCharX x y (-(2 * (n : ℝ))) = x := by
    simpa [Int.cast_neg, Int.cast_natCast] using solidBodyCharX_periodic_two_int x y (-(n : ℤ))
  have hy : solidBodyCharY x y (-(2 * (n : ℝ))) = y := by
    simpa [Int.cast_neg, Int.cast_natCast] using solidBodyCharY_periodic_two_int x y (-(n : ℤ))
  simpa [hx, hy] using hev

/-- Any differentiable initial profile $q_0 : \mathbb{R}^2 \to \mathbb{R}$ transported backward
along solid-body characteristics solves both the advective and conservative forms of the
solid-body rotation equation and is $2n$-periodic in time. -/
theorem isVarAdvSol2D_solidBody_of_profile {q₀ : ℝ × ℝ → ℝ} (hq₀ : Differentiable ℝ q₀) :
    let q : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ q₀ (solidBodyCharX x y (-t), solidBodyCharY x y (-t))
    IsVarAdvSol2D solidBodyVelX solidBodyVelY q ∧
      IsVarAdvConsSol2D solidBodyVelX solidBodyVelY q ∧
      ∀ x y (n : ℕ), q x y (2 * (n : ℝ)) = q x y 0 := by
  intro q
  have hchar : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦
      (solidBodyCharX p.1 p.2.1 (-p.2.2), solidBodyCharY p.1 p.2.1 (-p.2.2))) := by
    simp only [solidBodyCharX_def, solidBodyCharY_def]
    have hx : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) := differentiable_fst
    have hy : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) :=
      differentiable_fst.comp differentiable_snd
    have ht : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ Real.pi * -p.2.2) :=
      ((differentiable_snd.comp differentiable_snd).neg).const_mul Real.pi
    exact ((hy.neg.mul ht.sin).add (hx.mul ht.cos)).prodMk
      ((hy.mul ht.cos).add (hx.mul ht.sin))
  have hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2) := hq₀.comp hchar
  have hadv : IsVarAdvSol2D solidBodyVelX solidBodyVelY q := by
    intro x y t
    have harg : HasDerivAt (fun s : ℝ ↦ Real.pi * (-s)) (-Real.pi) t := by
      simpa using (hasDerivAt_id t).neg.const_mul Real.pi
    have hcx : HasDerivAt (fun s ↦ solidBodyCharX x y (-s))
        (y * Real.pi * Real.cos (Real.pi * t) - x * Real.pi * Real.sin (Real.pi * t)) t := by
      have h := ((harg.sin).const_mul (-y)).fun_add ((harg.cos).const_mul x)
      have hd : -y * (Real.cos (Real.pi * -t) * -Real.pi) +
          x * (-Real.sin (Real.pi * -t) * -Real.pi) =
          y * Real.pi * Real.cos (Real.pi * t) - x * Real.pi * Real.sin (Real.pi * t) := by
        rw [show Real.pi * -t = -(Real.pi * t) by ring, Real.cos_neg, Real.sin_neg]; ring
      simpa only [solidBodyCharX_def, hd] using h
    have hcy : HasDerivAt (fun s ↦ solidBodyCharY x y (-s))
        (-y * Real.pi * Real.sin (Real.pi * t) - x * Real.pi * Real.cos (Real.pi * t)) t := by
      have h := ((harg.cos).const_mul y).fun_add ((harg.sin).const_mul x)
      have hd : y * (-Real.sin (Real.pi * -t) * -Real.pi) +
          x * (Real.cos (Real.pi * -t) * -Real.pi) =
          -y * Real.pi * Real.sin (Real.pi * t) - x * Real.pi * Real.cos (Real.pi * t) := by
        rw [show Real.pi * -t = -(Real.pi * t) by ring, Real.cos_neg, Real.sin_neg]; ring
      simpa only [solidBodyCharY_def, hd] using h
    have hdx_in : HasDerivAt (fun s ↦ solidBodyCharX s y (-t)) (Real.cos (Real.pi * t)) x := by
      have h := (hasDerivAt_const x (-y * Real.sin (Real.pi * (-t)))).fun_add
        ((hasDerivAt_id x).mul_const (Real.cos (Real.pi * (-t))))
      have hd : 0 + 1 * Real.cos (Real.pi * (-t)) = Real.cos (Real.pi * t) := by
        rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.cos_neg]; ring
      simpa [solidBodyCharX_def, hd] using h
    have hdy_in : HasDerivAt (fun s ↦ solidBodyCharY x s (-t)) (Real.cos (Real.pi * t)) y := by
      have h := ((hasDerivAt_id y).mul_const (Real.cos (Real.pi * (-t)))).fun_add
        (hasDerivAt_const y (x * Real.sin (Real.pi * (-t))))
      have hd : 1 * Real.cos (Real.pi * (-t)) + 0 = Real.cos (Real.pi * t) := by
        rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.cos_neg]; ring
      simpa [solidBodyCharY_def, hd] using h
    have hdx_y : HasDerivAt (fun s ↦ solidBodyCharY s y (-t)) (-Real.sin (Real.pi * t)) x := by
      have h := (hasDerivAt_const x (y * Real.cos (Real.pi * (-t)))).fun_add
        ((hasDerivAt_id x).mul_const (Real.sin (Real.pi * (-t))))
      have hd : 0 + 1 * Real.sin (Real.pi * (-t)) = -Real.sin (Real.pi * t) := by
        rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.sin_neg]; ring
      simpa [solidBodyCharY_def, hd] using h
    have hdy_x : HasDerivAt (fun s ↦ solidBodyCharX x s (-t)) (Real.sin (Real.pi * t)) y := by
      have h := ((hasDerivAt_id y).neg.mul_const (Real.sin (Real.pi * (-t)))).fun_add
        (hasDerivAt_const y (x * Real.cos (Real.pi * (-t))))
      have hd : -1 * Real.sin (Real.pi * (-t)) + 0 = Real.sin (Real.pi * t) := by
        rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.sin_neg]; ring
      simpa [solidBodyCharX_def, hd] using h
    let u := solidBodyCharX x y (-t)
    let v := solidBodyCharY x y (-t)
    rw [dt_def, dx_def, dy_def,
      (hasDerivAt_comp_prod2 (hq₀ (u, v)) hcx hcy).deriv,
      (hasDerivAt_comp_prod2 (hq₀ (u, v)) hdx_in hdx_y).deriv,
      (hasDerivAt_comp_prod2 (hq₀ (u, v)) hdy_x hdy_in).deriv]
    simp only [solidBodyVelX_def, solidBodyVelY_def]; ring
  exact ⟨hadv, (isVarAdvConsSol2D_solidBody_iff_adv_of_differentiable hq).mpr hadv,
    fun x y n ↦ solidBody_solution_periodic_two_nat hq hadv x y n⟩

/-- Concrete non-constant solid-body rotation solution witness:
$q(x, y, t) = x \cos(\pi t) + y \sin(\pi t)$ satisfies both forms of the solid-body PDE,
is spatially non-constant, reverses sign at $t = 1$, and returns to its initial value at $t = 2$. -/
theorem solidBody_rotation_witness :
    let q : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ x * Real.cos (Real.pi * t) + y * Real.sin (Real.pi * t)
    IsVarAdvSol2D solidBodyVelX solidBodyVelY q ∧
      IsVarAdvConsSol2D solidBodyVelX solidBodyVelY q ∧
      q 1 0 0 ≠ q 0 0 0 ∧ q 1 0 1 = -1 ∧ q 1 0 2 = 1 := by
  intro q
  have hprof := isVarAdvSol2D_solidBody_of_profile (q₀ := fun p : ℝ × ℝ ↦ p.1) differentiable_fst
  have hqeq : (fun x y t ↦ solidBodyCharX x y (-t)) = q := by
    ext x y t; simp only [solidBodyCharX_def, q, mul_neg, Real.sin_neg, Real.cos_neg]; ring
  rw [hqeq] at hprof
  refine ⟨hprof.1, hprof.2.1, ?_, ?_, ?_⟩
  · simp [q]
  · simp [q]
  · have h2 : Real.pi * 2 = (1 : ℕ) * (2 * Real.pi) := by ring
    simp [q, h2]

/-- Upwind point-value evaluation at $(x, y)$ over time step $\tau$ for solid-body rotation:
$q^n(x(-\tau), y(-\tau))$. -/
noncomputable def solidBodyPointVal (qN : ℝ → ℝ → ℝ) (tau x y : ℝ) : ℝ :=
  qN (solidBodyCharX x y (-tau)) (solidBodyCharY x y (-tau))

theorem solidBodyPointVal_def (qN : ℝ → ℝ → ℝ) (tau x y : ℝ) :
    solidBodyPointVal qN tau x y = qN (solidBodyCharX x y (-tau)) (solidBodyCharY x y (-tau)) := rfl

@[simp, grind =]
theorem solidBodyPointVal_zero (qN : ℝ → ℝ → ℝ) (x y : ℝ) :
    solidBodyPointVal qN 0 x y = qN x y := by simp [solidBodyPointVal_def]

theorem solidBodyPointVal_const (C tau x y : ℝ) :
    solidBodyPointVal (fun _ _ ↦ C) tau x y = C := rfl

/-- Active Flux numerical flux $F_{i+1/2, j}$ for solid-body rotation computed via the 9-point
space-time Simpson rule `simpsonFlux2D` with characteristics traced back from $q^n$. -/
noncomputable def solidBodyFluxF (qN : ℝ → ℝ → ℝ) (dt dx dy : ℝ) (i j : ℤ) : ℝ :=
  let xE := cellRightEdge dx i
  let yM := cellLeftEdge dy j
  let yC := cellCenter dy j
  let yP := cellRightEdge dy j
  simpsonFlux2D (fun p : (ℝ × ℝ) × ℝ ↦ solidBodyVelX p.1.1 p.1.2 * p.2)
    ((xE, yM), solidBodyPointVal qN 0 xE yM)
    ((xE, yC), solidBodyPointVal qN 0 xE yC)
    ((xE, yP), solidBodyPointVal qN 0 xE yP)
    ((xE, yM), solidBodyPointVal qN (dt / 2) xE yM)
    ((xE, yC), solidBodyPointVal qN (dt / 2) xE yC)
    ((xE, yP), solidBodyPointVal qN (dt / 2) xE yP)
    ((xE, yM), solidBodyPointVal qN dt xE yM)
    ((xE, yC), solidBodyPointVal qN dt xE yC)
    ((xE, yP), solidBodyPointVal qN dt xE yP)

/-- Active Flux numerical flux $G_{i, j+1/2}$ for solid-body rotation computed via the 9-point
space-time Simpson rule `simpsonFlux2D` with characteristics traced back from $q^n$. -/
noncomputable def solidBodyFluxG (qN : ℝ → ℝ → ℝ) (dt dx dy : ℝ) (i j : ℤ) : ℝ :=
  let xM := cellLeftEdge dx i
  let xC := cellCenter dx i
  let xP := cellRightEdge dx i
  let yE := cellRightEdge dy j
  simpsonFlux2D (fun p : (ℝ × ℝ) × ℝ ↦ solidBodyVelY p.1.1 p.1.2 * p.2)
    ((xM, yE), solidBodyPointVal qN 0 xM yE)
    ((xC, yE), solidBodyPointVal qN 0 xC yE)
    ((xP, yE), solidBodyPointVal qN 0 xP yE)
    ((xM, yE), solidBodyPointVal qN (dt / 2) xM yE)
    ((xC, yE), solidBodyPointVal qN (dt / 2) xC yE)
    ((xP, yE), solidBodyPointVal qN (dt / 2) xP yE)
    ((xM, yE), solidBodyPointVal qN dt xM yE)
    ((xC, yE), solidBodyPointVal qN dt xC yE)
    ((xP, yE), solidBodyPointVal qN dt xP yE)

theorem solidBodyFluxF_def (qN : ℝ → ℝ → ℝ) (dt dx dy : ℝ) (i j : ℤ) :
    let xE := cellRightEdge dx i; let yM := cellLeftEdge dy j
    let yC := cellCenter dy j; let yP := cellRightEdge dy j
    solidBodyFluxF qN dt dx dy i j =
      (1 / 36 : ℝ) *
        (solidBodyVelX xE yM * solidBodyPointVal qN 0 xE yM +
          4 * (solidBodyVelX xE yC * solidBodyPointVal qN 0 xE yC) +
          solidBodyVelX xE yP * solidBodyPointVal qN 0 xE yP +
          4 * (solidBodyVelX xE yM * solidBodyPointVal qN (dt / 2) xE yM) +
          16 * (solidBodyVelX xE yC * solidBodyPointVal qN (dt / 2) xE yC) +
          4 * (solidBodyVelX xE yP * solidBodyPointVal qN (dt / 2) xE yP) +
          solidBodyVelX xE yM * solidBodyPointVal qN dt xE yM +
          4 * (solidBodyVelX xE yC * solidBodyPointVal qN dt xE yC) +
          solidBodyVelX xE yP * solidBodyPointVal qN dt xE yP) := by
  simp only [solidBodyFluxF, simpsonFlux2D_def]

theorem solidBodyFluxG_def (qN : ℝ → ℝ → ℝ) (dt dx dy : ℝ) (i j : ℤ) :
    let xM := cellLeftEdge dx i; let xC := cellCenter dx i
    let xP := cellRightEdge dx i; let yE := cellRightEdge dy j
    solidBodyFluxG qN dt dx dy i j =
      (1 / 36 : ℝ) *
        (solidBodyVelY xM yE * solidBodyPointVal qN 0 xM yE +
          4 * (solidBodyVelY xC yE * solidBodyPointVal qN 0 xC yE) +
          solidBodyVelY xP yE * solidBodyPointVal qN 0 xP yE +
          4 * (solidBodyVelY xM yE * solidBodyPointVal qN (dt / 2) xM yE) +
          16 * (solidBodyVelY xC yE * solidBodyPointVal qN (dt / 2) xC yE) +
          4 * (solidBodyVelY xP yE * solidBodyPointVal qN (dt / 2) xP yE) +
          solidBodyVelY xM yE * solidBodyPointVal qN dt xM yE +
          4 * (solidBodyVelY xC yE * solidBodyPointVal qN dt xC yE) +
          solidBodyVelY xP yE * solidBodyPointVal qN dt xP yE) := by
  simp only [solidBodyFluxG, simpsonFlux2D_def]

/-- Exact constant-state formula for `solidBodyFluxF`:
$F_{i+1/2, j} = -\frac{C \pi}{6}(y_{j-1/2} + 4 y_j + y_{j+1/2})$. -/
theorem solidBodyFluxF_const (C dt dx dy : ℝ) (i j : ℤ) :
    solidBodyFluxF (fun _ _ ↦ C) dt dx dy i j =
      -(C * Real.pi / 6) * (cellLeftEdge dy j + 4 * cellCenter dy j + cellRightEdge dy j) := by
  rw [solidBodyFluxF_def]; simp only [solidBodyPointVal_const, solidBodyVelX_def]; ring

/-- Exact constant-state formula for `solidBodyFluxG`:
$G_{i, j+1/2} = \frac{C \pi}{6}(x_{i-1/2} + 4 x_i + x_{i+1/2})$. -/
theorem solidBodyFluxG_const (C dt dx dy : ℝ) (i j : ℤ) :
    solidBodyFluxG (fun _ _ ↦ C) dt dx dy i j =
      (C * Real.pi / 6) * (cellLeftEdge dx i + 4 * cellCenter dx i + cellRightEdge dx i) := by
  rw [solidBodyFluxG_def]; simp only [solidBodyPointVal_const, solidBodyVelY_def]; ring

/-- On a uniform Cartesian grid, `solidBodyFluxF` on a constant state simplifies to
$-C \pi y_j$. -/
theorem solidBodyFluxF_const_eq_center (C dt dx dy : ℝ) (i j : ℤ) :
    solidBodyFluxF (fun _ _ ↦ C) dt dx dy i j = -(C * Real.pi) * cellCenter dy j := by
  rw [solidBodyFluxF_const, cellLeftEdge_def, cellCenter_def, cellRightEdge_def]; ring

/-- On a uniform Cartesian grid, `solidBodyFluxG` on a constant state simplifies to
$C \pi x_i$. -/
theorem solidBodyFluxG_const_eq_center (C dt dx dy : ℝ) (i j : ℤ) :
    solidBodyFluxG (fun _ _ ↦ C) dt dx dy i j = (C * Real.pi) * cellCenter dx i := by
  rw [solidBodyFluxG_const, cellLeftEdge_def, cellCenter_def, cellRightEdge_def]; ring

/-- Constant 4-DOF-per-cell Active Flux storage with value `C` at every cell average, corner, and
edge midpoint. -/
def advConstStorage (C : ℝ) : GridCellStorage where
  qAvg _ _ := C
  qLeft _ _ := C
  qCorner _ _ := C
  qBottom _ _ := C

/-- Reconstructing from `advConstStorage C` recovers the constant function `C` everywhere on
$\mathbb{R}^2$. -/
theorem adv_globalReconstruct_const (C dx dy : ℝ) (p : ℝ × ℝ) :
    globalReconstruct dx dy (advConstStorage C) p = C := by
  let c₀ : BiquadraticCoeff := ⟨fun a b ↦ if a = 0 ∧ b = 0 then C else 0⟩
  have hev : ∀ ξ η, evalBiquadratic c₀ ξ η = C := fun ξ η ↦ by
    rw [evalBiquadratic_eq]; simp [c₀]
  have havg : cellAverageRef c₀ = C := by
    rw [cellAverageRef_eq]; simp [c₀]
  have hc : reconstructBiquadratic ((advConstStorage C).cellDofs
      (cellIndex dx p.1) (cellIndex dy p.2)) = c₀ := by
    symm
    refine eq_reconstructBiquadratic_of_dofsOfBiquadratic_eq ?_
    ext <;> first | exact hev _ _ | exact havg
  change evalBiquadratic (reconstructBiquadratic ((advConstStorage C).cellDofs
    (cellIndex dx p.1) (cellIndex dy p.2))) _ _ = C
  rw [hc]
  exact hev _ _

/-- **Constant-state preservation for solid-body rotation**: on any regular Cartesian grid, if all
degrees of freedom at time $t_n$ equal $C \in \mathbb{R}$, then $F_{i+1/2, j}$ is independent of
$i$, $G_{i, j+1/2}$ is independent of $j$, all flux differences cancel, and the finite-volume update
leaves every cell average equal to $C$. -/
theorem solidBody_preserves_constant_states (C dt dx dy : ℝ) (i j : ℤ) :
    let F := solidBodyFluxF (fun _ _ ↦ C) dt dx dy
    let G := solidBodyFluxG (fun _ _ ↦ C) dt dx dy
    F i j = F (i - 1) j ∧ G i j = G i (j - 1) ∧
      fvUpdate2D dt dx dy (fun _ _ ↦ C) F G i j = C := by
  intro F G
  have hFx : F i j = F (i - 1) j := by simp only [F, solidBodyFluxF_const]
  have hGy : G i j = G i (j - 1) := by simp only [G, solidBodyFluxG_const]
  refine ⟨hFx, hGy, ?_⟩
  rw [fvUpdate2D_def, hFx, hGy, sub_self, sub_self, mul_zero, mul_zero, sub_zero, sub_zero]

/-- **End-to-end Active Flux constant-state preservation for solid-body rotation**: starting from
`advConstStorage C`, the global piecewise biquadratic reconstruction `q^n` equals `C`, all
traced-back point values at `t_{n+1/2}` and `t_{n+1}` equal `C`, and updating both cell averages
(via `fvUpdate2D`) and point values (via `solidBodyPointVal`) yields `advConstStorage C`. -/
theorem solidBodyActiveFlux_preserves_constant_states (C dt dx dy : ℝ) :
    let s := advConstStorage C
    let qN : ℝ → ℝ → ℝ := fun x y ↦ globalReconstruct dx dy s (x, y)
    let sNext : GridCellStorage :=
      { qAvg := fvUpdate2D dt dx dy s.qAvg
          (solidBodyFluxF qN dt dx dy) (solidBodyFluxG qN dt dx dy)
        qLeft := fun i j ↦ solidBodyPointVal qN dt (cellLeftEdge dx i) (cellCenter dy j)
        qCorner := fun i j ↦ solidBodyPointVal qN dt (cellLeftEdge dx i) (cellLeftEdge dy j)
        qBottom := fun i j ↦ solidBodyPointVal qN dt (cellCenter dx i) (cellLeftEdge dy j) }
    sNext = s := by
  intro s qN sNext
  have hqN : qN = fun _ _ ↦ C := by ext x y; exact adv_globalReconstruct_const C dx dy (x, y)
  ext i j
  · simp only [sNext, hqN]; exact (solidBody_preserves_constant_states C dt dx dy i j).2.2
  · simp [sNext, hqN, s, advConstStorage, solidBodyPointVal_const]
  · simp [sNext, hqN, s, advConstStorage, solidBodyPointVal_const]
  · simp [sNext, hqN, s, advConstStorage, solidBodyPointVal_const]

/-- Concrete non-vacuity witness for solid-body constant-state preservation: at cell `(1, 1)`
with $C = 2$ and $\Delta x = \Delta y = 1$, both numerical fluxes are nonzero (`-2 * Real.pi` and
`2 * Real.pi`), yet opposite-face flux differences vanish and `fvUpdate2D` equals `2`. -/
theorem solidBodyFlux_const_witness (dt : ℝ) :
    let F := solidBodyFluxF (fun _ _ ↦ (2 : ℝ)) dt 1 1
    let G := solidBodyFluxG (fun _ _ ↦ (2 : ℝ)) dt 1 1
    F 1 1 = -(2 * Real.pi) ∧ G 1 1 = 2 * Real.pi ∧
      F 1 1 - F 0 1 = 0 ∧ G 1 1 - G 1 0 = 0 ∧
      fvUpdate2D dt 1 1 (fun _ _ ↦ (2 : ℝ)) F G 1 1 = 2 := by
  intro F G
  have h1 := solidBodyFluxF_const_eq_center 2 dt 1 1 1 1
  have h2 := solidBodyFluxG_const_eq_center 2 dt 1 1 1 1
  have hC1 : cellCenter (1 : ℝ) 1 = 1 := by simp [cellCenter_def]
  rw [hC1] at h1 h2
  have hp := solidBody_preserves_constant_states 2 dt 1 1 1 1
  refine ⟨by linarith, by linarith, sub_eq_zero.mpr hp.1, sub_eq_zero.mpr hp.2.1, hp.2.2⟩

end SolidBodyRotation

/-! ### 3. Swirl Flow and Constant-State Preservation (Section 4.3 and Theorem 4.2) -/

section SwirlFlow

/-- Time-dependent swirl stream function
$\Psi(x, y, t) = \frac{1}{\pi} \sin^2(\pi x) \sin^2(\pi y) \cos(\pi t)$. -/
noncomputable def swirlStream (x y t : ℝ) : ℝ :=
  (1 / Real.pi) * Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 * Real.cos (Real.pi * t)

theorem swirlStream_def (x y t : ℝ) :
    swirlStream x y t =
      (1 / Real.pi) * Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 *
        Real.cos (Real.pi * t) := rfl

/-- Exact spatial $x$-derivative of `swirlStream`:
$\partial_x \Psi(x, y, t) = \sin(2 \pi x) \sin^2(\pi y) \cos(\pi t)$. -/
theorem hasDerivAt_swirlStream_x (x y t : ℝ) :
    HasDerivAt (fun s ↦ swirlStream s y t)
      (Real.sin (2 * Real.pi * x) * Real.sin (Real.pi * y) ^ 2 * Real.cos (Real.pi * t)) x := by
  have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h := (((hpi.sin.fun_pow 2).const_mul (1 / Real.pi)).mul_const
    (Real.sin (Real.pi * y) ^ 2 * Real.cos (Real.pi * t)))
  have h2 : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  convert h using 1
  · ext s; simp only [swirlStream_def]; ring
  · rw [h2]; field_simp [Real.pi_ne_zero]; ring

/-- Exact spatial $y$-derivative of `swirlStream`:
$\partial_y \Psi(x, y, t) = \sin^2(\pi x) \sin(2 \pi y) \cos(\pi t)$. -/
theorem hasDerivAt_swirlStream_y (x y t : ℝ) :
    HasDerivAt (fun s ↦ swirlStream x s t)
      (Real.sin (Real.pi * x) ^ 2 * Real.sin (2 * Real.pi * y) * Real.cos (Real.pi * t)) y := by
  have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  have h := (((hpi.sin.fun_pow 2).const_mul ((1 / Real.pi) * Real.sin (Real.pi * x) ^ 2)).mul_const
    (Real.cos (Real.pi * t)))
  have h2 : Real.sin (2 * Real.pi * y) = 2 * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) := by
    rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.sin_two_mul]
  have hd : ((1 / Real.pi * Real.sin (Real.pi * x) ^ 2) *
        (((2 : ℕ) : ℝ) * Real.sin (Real.pi * y) ^ (2 - 1) * (Real.cos (Real.pi * y) * Real.pi))) *
      Real.cos (Real.pi * t) =
      Real.sin (Real.pi * x) ^ 2 * Real.sin (2 * Real.pi * y) * Real.cos (Real.pi * t) := by
    rw [h2]; field_simp [Real.pi_ne_zero]; norm_num; ring
  simpa only [swirlStream_def, hd] using h

/-- The analytical swirl velocity field $(-\partial_y \Psi, \partial_x \Psi)$ is spatially
divergence-free. -/
theorem swirlStream_exact_div_free :
    IsSpaceTimeDivFree
      (fun x y t ↦ -deriv (fun s ↦ swirlStream x s t) y)
      (fun x y t ↦ deriv (fun s ↦ swirlStream s y t) x) := by
  intro x y t
  have hax : (fun s ↦ -deriv (fun r ↦ swirlStream s r t) y) =
      fun s ↦ -(Real.sin (Real.pi * s) ^ 2 * Real.sin (2 * Real.pi * y) *
        Real.cos (Real.pi * t)) := by
    ext s; rw [(hasDerivAt_swirlStream_y s y t).deriv]
  have hby : (fun s ↦ deriv (fun r ↦ swirlStream r s t) x) =
      fun s ↦ Real.sin (2 * Real.pi * x) * Real.sin (Real.pi * s) ^ 2 *
        Real.cos (Real.pi * t) := by
    ext s; rw [(hasDerivAt_swirlStream_x x s t).deriv]
  have hdx' : HasDerivAt (fun s ↦ -(Real.sin (Real.pi * s) ^ 2 * Real.sin (2 * Real.pi * y) *
        Real.cos (Real.pi * t)))
      (-(Real.pi * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
        Real.cos (Real.pi * t))) x := by
    have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have h := ((hpi.sin.fun_pow 2).mul_const
      (Real.sin (2 * Real.pi * y) * Real.cos (Real.pi * t))).fun_neg
    have h2 : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    have hd : -(((2 : ℕ) : ℝ) * Real.sin (Real.pi * x) ^ (2 - 1) *
          (Real.cos (Real.pi * x) * Real.pi) *
          (Real.sin (2 * Real.pi * y) * Real.cos (Real.pi * t))) =
        -(Real.pi * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
          Real.cos (Real.pi * t)) := by
      rw [h2, h21, pow_one]; ring
    have h' := hd ▸ h
    simpa only [mul_assoc] using h'
  have hdy' : HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * x) * Real.sin (Real.pi * s) ^ 2 *
        Real.cos (Real.pi * t))
      (Real.pi * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
        Real.cos (Real.pi * t)) y := by
    have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have h := ((hpi.sin.fun_pow 2).const_mul (Real.sin (2 * Real.pi * x))).mul_const
      (Real.cos (Real.pi * t))
    have h2 : Real.sin (2 * Real.pi * y) = 2 * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) := by
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.sin_two_mul]
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    have hd : Real.sin (2 * Real.pi * x) *
          (((2 : ℕ) : ℝ) * Real.sin (Real.pi * y) ^ (2 - 1) *
            (Real.cos (Real.pi * y) * Real.pi)) *
          Real.cos (Real.pi * t) =
        Real.pi * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
          Real.cos (Real.pi * t) := by
      rw [h2, h21, pow_one]; ring
    simpa only [hd] using h
  rw [dx_def, dy_def, hax, hby, hdx'.deriv, hdy'.deriv]; ring

/-- Unit $x$-periodicity of `swirlStream`. -/
theorem swirlStream_periodic_x (x y t : ℝ) : swirlStream (x + 1) y t = swirlStream x y t := by
  simp only [swirlStream_def, mul_add, mul_one, Real.sin_add_pi, neg_sq]

/-- Unit $y$-periodicity of `swirlStream`. -/
theorem swirlStream_periodic_y (x y t : ℝ) : swirlStream x (y + 1) t = swirlStream x y t := by
  simp only [swirlStream_def, mul_add, mul_one, Real.sin_add_pi, neg_sq]

/-- Time $2$-periodicity of `swirlStream`. -/
theorem swirlStream_periodic_t (x y t : ℝ) : swirlStream x y (t + 2) = swirlStream x y t := by
  rw [swirlStream_def, swirlStream_def, mul_add, mul_comm Real.pi 2, Real.cos_add_two_pi]

/-- Flow reversal zero crossing of `swirlStream` at $t = 1 / 2$. -/
theorem swirlStream_half_time (x y : ℝ) : swirlStream x y (1 / 2) = 0 := by
  rw [swirlStream_def, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  ring

/-- Staggered central finite-difference horizontal velocity
$a(x, y, t) = -\frac{\Psi(x, y + \Delta y / 2, t) - \Psi(x, y - \Delta y / 2, t)}{\Delta y}$
for an arbitrary space-time stream function $\Psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def fdVelX (Ψ : ℝ → ℝ → ℝ → ℝ) (dy x y t : ℝ) : ℝ :=
  -(Ψ x (y + dy / 2) t - Ψ x (y - dy / 2) t) / dy

/-- Staggered central finite-difference vertical velocity
$b(x, y, t) = \frac{\Psi(x + \Delta x / 2, y, t) - \Psi(x - \Delta x / 2, y, t)}{\Delta x}$
for an arbitrary space-time stream function $\Psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def fdVelY (Ψ : ℝ → ℝ → ℝ → ℝ) (dx x y t : ℝ) : ℝ :=
  (Ψ (x + dx / 2) y t - Ψ (x - dx / 2) y t) / dx

theorem fdVelX_def (Ψ : ℝ → ℝ → ℝ → ℝ) (dy x y t : ℝ) :
    fdVelX Ψ dy x y t = -(Ψ x (y + dy / 2) t - Ψ x (y - dy / 2) t) / dy := rfl

theorem fdVelY_def (Ψ : ℝ → ℝ → ℝ → ℝ) (dx x y t : ℝ) :
    fdVelY Ψ dx x y t = (Ψ (x + dx / 2) y t - Ψ (x - dx / 2) y t) / dx := rfl

/-- Evaluation of `fdVelX` at the cell-$j$ vertical edge midpoint `(x, cellCenter dy j)` in
terms of the cell-$j$ bottom and top edges `cellLeftEdge dy j` and `cellRightEdge dy j`. -/
theorem fdVelX_edge_eq (Ψ : ℝ → ℝ → ℝ → ℝ) (dy x t : ℝ) (j : ℤ) :
    fdVelX Ψ dy x (cellCenter dy j) t =
      -(Ψ x (cellRightEdge dy j) t - Ψ x (cellLeftEdge dy j) t) / dy := by
  have hp : cellCenter dy j + dy / 2 = cellRightEdge dy j := by
    rw [cellCenter_def, cellRightEdge_def]; ring
  have hm : cellCenter dy j - dy / 2 = cellLeftEdge dy j := by
    rw [cellCenter_def, cellLeftEdge_def]; ring
  rw [fdVelX_def, hp, hm]

/-- Evaluation of `fdVelY` at the cell-$i$ horizontal edge midpoint `(cellCenter dx i, y)` in
terms of the cell-$i$ left and right edges `cellLeftEdge dx i` and `cellRightEdge dx i`. -/
theorem fdVelY_edge_eq (Ψ : ℝ → ℝ → ℝ → ℝ) (dx y t : ℝ) (i : ℤ) :
    fdVelY Ψ dx (cellCenter dx i) y t =
      (Ψ (cellRightEdge dx i) y t - Ψ (cellLeftEdge dx i) y t) / dx := by
  have hp : cellCenter dx i + dx / 2 = cellRightEdge dx i := by
    rw [cellCenter_def, cellRightEdge_def]; ring
  have hm : cellCenter dx i - dx / 2 = cellLeftEdge dx i := by
    rw [cellCenter_def, cellLeftEdge_def]; ring
  rw [fdVelY_def, hp, hm]

/-- **Exact discrete divergence cancellation**: for an arbitrary stream function
$\Psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and nonzero mesh widths
$\Delta x \neq 0$, $\Delta y \neq 0$, the staggered finite-difference velocities `fdVelX Ψ dy` and
`fdVelY Ψ dx` have identically zero discrete divergence on every cell $(i, j)$ at every time
$t$. -/
theorem fdVel_discrete_div_free (Ψ : ℝ → ℝ → ℝ → ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (i j : ℤ) (t : ℝ) :
    (fdVelX Ψ dy (cellRightEdge dx i) (cellCenter dy j) t -
        fdVelX Ψ dy (cellLeftEdge dx i) (cellCenter dy j) t) / dx +
      (fdVelY Ψ dx (cellCenter dx i) (cellRightEdge dy j) t -
        fdVelY Ψ dx (cellCenter dx i) (cellLeftEdge dy j) t) / dy = 0 := by
  rw [fdVelX_edge_eq, fdVelX_edge_eq, fdVelY_edge_eq, fdVelY_edge_eq]
  field_simp [hdx, hdy]; ring

/-- Single step of the classical fourth-order Runge-Kutta (RK4) integrator from `(p, t)` with step
`h` for the characteristic ODE $(x'(t), y'(t)) = (a(x, y, t), b(x, y, t))$. -/
noncomputable def rk4Step2D (a b : ℝ → ℝ → ℝ → ℝ) (h t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let k1x := a p.1 p.2 t; let k1y := b p.1 p.2 t
  let k2x := a (p.1 + (h / 2) * k1x) (p.2 + (h / 2) * k1y) (t + h / 2)
  let k2y := b (p.1 + (h / 2) * k1x) (p.2 + (h / 2) * k1y) (t + h / 2)
  let k3x := a (p.1 + (h / 2) * k2x) (p.2 + (h / 2) * k2y) (t + h / 2)
  let k3y := b (p.1 + (h / 2) * k2x) (p.2 + (h / 2) * k2y) (t + h / 2)
  let k4x := a (p.1 + h * k3x) (p.2 + h * k3y) (t + h)
  let k4y := b (p.1 + h * k3x) (p.2 + h * k3y) (t + h)
  (p.1 + (h / 6) * (k1x + 2 * k2x + 2 * k3x + k4x),
   p.2 + (h / 6) * (k1y + 2 * k2y + 2 * k3y + k4y))

/-- Multi-step classical RK4 backward characteristic integration from `tStart` backwards by `tau`
over `nSteps` uniform substeps. -/
noncomputable def rk4Back2D (a b : ℝ → ℝ → ℝ → ℝ) (nSteps : ℕ) (tStart tau : ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  if nSteps = 0 then p
  else
    let h := -tau / (nSteps : ℝ)
    (Nat.rec (motive := fun _ ↦ ℝ × ℝ × ℝ) (tStart, p)
      (fun _ st ↦ (st.1 + h, rk4Step2D a b h st.1 st.2)) nSteps).2

@[simp, grind =]
theorem rk4Step2D_zero (a b : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    rk4Step2D a b 0 t p = p := by ext <;> simp [rk4Step2D]

@[simp, grind =]
theorem rk4Back2D_zero (a b : ℝ → ℝ → ℝ → ℝ) (nSteps : ℕ) (tStart : ℝ) (p : ℝ × ℝ) :
    rk4Back2D a b nSteps tStart 0 p = p := by
  rw [rk4Back2D]
  split_ifs with hn
  · rfl
  · have hz : -(0 : ℝ) / (nSteps : ℝ) = 0 := by ring
    suffices ∀ m : ℕ,
        (Nat.rec (motive := fun _ ↦ ℝ × ℝ × ℝ) (tStart, p)
          (fun _ st ↦ (st.1 + 0, rk4Step2D a b 0 st.1 st.2)) m) = (tStart, p) by
      simpa [hz] using congrArg Prod.snd (this nSteps)
    intro m; induction m with
    | zero => rfl
    | succ m ih => dsimp only; rw [ih, add_zero, rk4Step2D_zero]

/-- On a constant velocity field `(u, v)`, one backward RK4 step recovers the exact upwind point
`(p.1 - u * tau, p.2 - v * tau)`. -/
theorem rk4Back2D_const_vel (u v tStart tau : ℝ) (p : ℝ × ℝ) :
    rk4Back2D (fun _ _ _ ↦ u) (fun _ _ _ ↦ v) 1 tStart tau p =
      (p.1 - u * tau, p.2 - v * tau) := by
  simp only [rk4Back2D, one_ne_zero, ↓reduceIte, Nat.cast_one, rk4Step2D]
  ext <;> dsimp <;> ring

/-- Point-value update at `(x, y)` after elapsed time `tau` from `t0` obtained by tracing back
along `rk4Back2D` and evaluating `qN`. -/
noncomputable def swirlPointVal (qN : ℝ → ℝ → ℝ) (a b : ℝ → ℝ → ℝ → ℝ) (nSteps : ℕ)
    (t0 tau x y : ℝ) : ℝ :=
  let p := rk4Back2D a b nSteps (t0 + tau) tau (x, y)
  qN p.1 p.2

theorem swirlPointVal_def (qN : ℝ → ℝ → ℝ) (a b : ℝ → ℝ → ℝ → ℝ) (nSteps : ℕ)
    (t0 tau x y : ℝ) :
    swirlPointVal qN a b nSteps t0 tau x y =
      let p := rk4Back2D a b nSteps (t0 + tau) tau (x, y)
      qN p.1 p.2 := rfl

@[simp, grind =]
theorem swirlPointVal_zero (qN : ℝ → ℝ → ℝ) (a b : ℝ → ℝ → ℝ → ℝ) (nSteps : ℕ)
    (t0 x y : ℝ) : swirlPointVal qN a b nSteps t0 0 x y = qN x y := by
  simp [swirlPointVal_def]

theorem swirlPointVal_const (C : ℝ) (a b : ℝ → ℝ → ℝ → ℝ) (nSteps : ℕ)
    (t0 tau x y : ℝ) : swirlPointVal (fun _ _ ↦ C) a b nSteps t0 tau x y = C := rfl

/-- Modified constant-state-preserving horizontal Active Flux Simpson flux $F_{i+1/2, j}$ for
time-dependent advective transport, evaluating `a` at the edge midpoint $x_{i+1/2}, y_j$ at each
Simpson time level $t_0, t_0 + \Delta t/2, t_0 + \Delta t$. -/
noncomputable def swirlFluxF (a : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt dx dy : ℝ) (i j : ℤ) : ℝ :=
  let xE := cellRightEdge dx i; let yM := cellLeftEdge dy j
  let yC := cellCenter dy j; let yP := cellRightEdge dy j
  (1 / 6 : ℝ) *
    ((1 / 6 : ℝ) * a xE yC t0 * (q0 xE yM + 4 * q0 xE yC + q0 xE yP) +
      (4 / 6 : ℝ) * a xE yC (t0 + dt / 2) * (qHalf xE yM + 4 * qHalf xE yC + qHalf xE yP) +
      (1 / 6 : ℝ) * a xE yC (t0 + dt) * (q1 xE yM + 4 * q1 xE yC + q1 xE yP))

/-- Modified constant-state-preserving vertical Active Flux Simpson flux $G_{i, j+1/2}$ for
time-dependent advective transport, evaluating `b` at the edge midpoint $x_i, y_{j+1/2}$ at each
Simpson time level $t_0, t_0 + \Delta t/2, t_0 + \Delta t$. -/
noncomputable def swirlFluxG (b : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt dx dy : ℝ) (i j : ℤ) : ℝ :=
  let xM := cellLeftEdge dx i; let xC := cellCenter dx i
  let xP := cellRightEdge dx i; let yE := cellRightEdge dy j
  (1 / 6 : ℝ) *
    ((1 / 6 : ℝ) * b xC yE t0 * (q0 xM yE + 4 * q0 xC yE + q0 xP yE) +
      (4 / 6 : ℝ) * b xC yE (t0 + dt / 2) * (qHalf xM yE + 4 * qHalf xC yE + qHalf xP yE) +
      (1 / 6 : ℝ) * b xC yE (t0 + dt) * (q1 xM yE + 4 * q1 xC yE + q1 xP yE))

theorem swirlFluxF_def (a : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt dx dy : ℝ) (i j : ℤ) :
    let xE := cellRightEdge dx i; let yM := cellLeftEdge dy j
    let yC := cellCenter dy j; let yP := cellRightEdge dy j
    swirlFluxF a q0 qHalf q1 t0 dt dx dy i j =
      (1 / 6 : ℝ) *
        ((1 / 6 : ℝ) * a xE yC t0 * (q0 xE yM + 4 * q0 xE yC + q0 xE yP) +
          (4 / 6 : ℝ) * a xE yC (t0 + dt / 2) * (qHalf xE yM + 4 * qHalf xE yC + qHalf xE yP) +
          (1 / 6 : ℝ) * a xE yC (t0 + dt) * (q1 xE yM + 4 * q1 xE yC + q1 xE yP)) := rfl

theorem swirlFluxG_def (b : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt dx dy : ℝ) (i j : ℤ) :
    let xM := cellLeftEdge dx i; let xC := cellCenter dx i
    let xP := cellRightEdge dx i; let yE := cellRightEdge dy j
    swirlFluxG b q0 qHalf q1 t0 dt dx dy i j =
      (1 / 6 : ℝ) *
        ((1 / 6 : ℝ) * b xC yE t0 * (q0 xM yE + 4 * q0 xC yE + q0 xP yE) +
          (4 / 6 : ℝ) * b xC yE (t0 + dt / 2) * (qHalf xM yE + 4 * qHalf xC yE + qHalf xP yE) +
          (1 / 6 : ℝ) * b xC yE (t0 + dt) * (q1 xM yE + 4 * q1 xC yE + q1 xP yE)) := rfl

/-- Iterated `Quadrature.simpsonAvg` characterization of `swirlFluxF` matching the separated
space-time integral approximation. -/
theorem swirlFluxF_eq_iterated_simpsonAvg (a q : ℝ → ℝ → ℝ → ℝ) (t0 dt dx dy : ℝ) (i j : ℤ) :
    swirlFluxF a (fun x y ↦ q x y t0) (fun x y ↦ q x y (t0 + dt / 2))
        (fun x y ↦ q x y (t0 + dt)) t0 dt dx dy i j =
      simpsonAvg (fun t ↦ a (cellRightEdge dx i) (cellCenter dy j) t *
        simpsonAvg (fun y ↦ q (cellRightEdge dx i) y t) (cellLeftEdge dy j) (cellRightEdge dy j))
        t0 (t0 + dt) := by
  have hy : (cellLeftEdge dy j + cellRightEdge dy j) / 2 = cellCenter dy j :=
    (cellCenter_eq_midpoint dy j).symm
  have ht : (t0 + (t0 + dt)) / 2 = t0 + dt / 2 := by ring
  rw [swirlFluxF_def, simpsonAvg_def]; simp only [simpsonAvg_def, hy, ht]; ring

/-- Iterated `Quadrature.simpsonAvg` characterization of `swirlFluxG` matching the separated
space-time integral approximation. -/
theorem swirlFluxG_eq_iterated_simpsonAvg (b q : ℝ → ℝ → ℝ → ℝ) (t0 dt dx dy : ℝ) (i j : ℤ) :
    swirlFluxG b (fun x y ↦ q x y t0) (fun x y ↦ q x y (t0 + dt / 2))
        (fun x y ↦ q x y (t0 + dt)) t0 dt dx dy i j =
      simpsonAvg (fun t ↦ b (cellCenter dx i) (cellRightEdge dy j) t *
        simpsonAvg (fun x ↦ q x (cellRightEdge dy j) t) (cellLeftEdge dx i) (cellRightEdge dx i))
        t0 (t0 + dt) := by
  have hx : (cellLeftEdge dx i + cellRightEdge dx i) / 2 = cellCenter dx i :=
    (cellCenter_eq_midpoint dx i).symm
  have ht : (t0 + (t0 + dt)) / 2 = t0 + dt / 2 := by ring
  rw [swirlFluxG_def, simpsonAvg_def]; simp only [simpsonAvg_def, hx, ht]; ring

/-- Constant-state evaluation of `swirlFluxF`. -/
theorem swirlFluxF_const (a : ℝ → ℝ → ℝ → ℝ) (C t0 dt dx dy : ℝ) (i j : ℤ) :
    swirlFluxF a (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) t0 dt dx dy i j =
      (C / 6) * (a (cellRightEdge dx i) (cellCenter dy j) t0 +
        4 * a (cellRightEdge dx i) (cellCenter dy j) (t0 + dt / 2) +
        a (cellRightEdge dx i) (cellCenter dy j) (t0 + dt)) := by
  rw [swirlFluxF_def]; ring

/-- Constant-state evaluation of `swirlFluxG`. -/
theorem swirlFluxG_const (b : ℝ → ℝ → ℝ → ℝ) (C t0 dt dx dy : ℝ) (i j : ℤ) :
    swirlFluxG b (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) t0 dt dx dy i j =
      (C / 6) * (b (cellCenter dx i) (cellRightEdge dy j) t0 +
        4 * b (cellCenter dx i) (cellRightEdge dy j) (t0 + dt / 2) +
        b (cellCenter dx i) (cellRightEdge dy j) (t0 + dt)) := by
  rw [swirlFluxG_def]; ring

/-- **Single-time-level flux-difference cancellation**: at every fixed time `t`, the staggered
finite-difference flux differences across cell `(i, j)` sum to zero for an arbitrary stream
function `Ψ` whenever `dx ≠ 0` and `dy ≠ 0`. -/
theorem swirlTimeLevelCancel (Ψ : ℝ → ℝ → ℝ → ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (C dt t : ℝ) (i j : ℤ) :
    -(C * dt / (6 * dx)) *
        (fdVelX Ψ dy (cellRightEdge dx i) (cellCenter dy j) t -
          fdVelX Ψ dy (cellLeftEdge dx i) (cellCenter dy j) t) -
      (C * dt / (6 * dy)) *
        (fdVelY Ψ dx (cellCenter dx i) (cellRightEdge dy j) t -
          fdVelY Ψ dx (cellCenter dx i) (cellLeftEdge dy j) t) = 0 := by
  have heq :
      -(C * dt / (6 * dx)) *
          (fdVelX Ψ dy (cellRightEdge dx i) (cellCenter dy j) t -
            fdVelX Ψ dy (cellLeftEdge dx i) (cellCenter dy j) t) -
        (C * dt / (6 * dy)) *
          (fdVelY Ψ dx (cellCenter dx i) (cellRightEdge dy j) t -
            fdVelY Ψ dx (cellCenter dx i) (cellLeftEdge dy j) t) =
      -(C * dt / 6) *
        ((fdVelX Ψ dy (cellRightEdge dx i) (cellCenter dy j) t -
            fdVelX Ψ dy (cellLeftEdge dx i) (cellCenter dy j) t) / dx +
          (fdVelY Ψ dx (cellCenter dx i) (cellRightEdge dy j) t -
            fdVelY Ψ dx (cellCenter dx i) (cellLeftEdge dy j) t) / dy) := by ring
  rw [heq, fdVel_discrete_div_free Ψ hdx hdy i j t, mul_zero]

/-- **Constant-state preservation for general stream-function swirl schemes**: for an arbitrary
stream function $\Psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and nonzero
regular grid spacings $\Delta x \neq 0$, $\Delta y \neq 0$, the Active Flux method using
staggered finite-difference velocities `fdVelX Ψ dy`, `fdVelY Ψ dx` and modified Simpson fluxes
`swirlFluxF`, `swirlFluxG` preserves every constant state $C \in \mathbb{R}$ over a step from
$t_0$ to $t_0 + \Delta t$. -/
theorem swirl_preserves_constant_states (Ψ : ℝ → ℝ → ℝ → ℝ) {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (C t0 dt : ℝ) (i j : ℤ) :
    let a := fdVelX Ψ dy
    let b := fdVelY Ψ dx
    let F := swirlFluxF a (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) t0 dt dx dy
    let G := swirlFluxG b (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) t0 dt dx dy
    fvUpdate2D dt dx dy (fun _ _ ↦ C) F G i j = C := by
  intro a b F G
  have hFx0 : F i j = (C / 6) * (a (cellRightEdge dx i) (cellCenter dy j) t0 +
      4 * a (cellRightEdge dx i) (cellCenter dy j) (t0 + dt / 2) +
      a (cellRightEdge dx i) (cellCenter dy j) (t0 + dt)) :=
    swirlFluxF_const a C t0 dt dx dy i j
  have hFx1 : F (i - 1) j = (C / 6) * (a (cellLeftEdge dx i) (cellCenter dy j) t0 +
      4 * a (cellLeftEdge dx i) (cellCenter dy j) (t0 + dt / 2) +
      a (cellLeftEdge dx i) (cellCenter dy j) (t0 + dt)) := by
    simpa [cellRightEdge_eq_succ_cellLeftEdge] using swirlFluxF_const a C t0 dt dx dy (i - 1) j
  have hGy0 : G i j = (C / 6) * (b (cellCenter dx i) (cellRightEdge dy j) t0 +
      4 * b (cellCenter dx i) (cellRightEdge dy j) (t0 + dt / 2) +
      b (cellCenter dx i) (cellRightEdge dy j) (t0 + dt)) :=
    swirlFluxG_const b C t0 dt dx dy i j
  have hGy1 : G i (j - 1) = (C / 6) * (b (cellCenter dx i) (cellLeftEdge dy j) t0 +
      4 * b (cellCenter dx i) (cellLeftEdge dy j) (t0 + dt / 2) +
      b (cellCenter dx i) (cellLeftEdge dy j) (t0 + dt)) := by
    simpa [cellRightEdge_eq_succ_cellLeftEdge] using swirlFluxG_const b C t0 dt dx dy i (j - 1)
  have h0 := swirlTimeLevelCancel Ψ hdx hdy C dt t0 i j
  have hh := swirlTimeLevelCancel Ψ hdx hdy C dt (t0 + dt / 2) i j
  have h1 := swirlTimeLevelCancel Ψ hdx hdy C dt (t0 + dt) i j
  rw [fvUpdate2D_def, hFx0, hFx1, hGy0, hGy1]
  dsimp only [a, b] at h0 hh h1 ⊢
  linear_combination h0 + 4 * hh + h1

/-- **End-to-end Active Flux constant-state preservation for general stream functions**: starting
from `advConstStorage C`, the global reconstruction `qN`, RK4 backward characteristic point
values at `t_n, t_{n+1/2}, t_{n+1}`, and conservative finite-volume update with `swirlFluxF` and
`swirlFluxG` preserve `advConstStorage C` identically. -/
theorem swirlActiveFlux_preserves_constant_states (Ψ : ℝ → ℝ → ℝ → ℝ) {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (nSteps : ℕ) (C t0 dt : ℝ) :
    let a := fdVelX Ψ dy
    let b := fdVelY Ψ dx
    let s := advConstStorage C
    let qN : ℝ → ℝ → ℝ := fun x y ↦ globalReconstruct dx dy s (x, y)
    let q0 := fun x y ↦ swirlPointVal qN a b nSteps t0 0 x y
    let qHalf := fun x y ↦ swirlPointVal qN a b nSteps t0 (dt / 2) x y
    let q1 := fun x y ↦ swirlPointVal qN a b nSteps t0 dt x y
    let sNext : GridCellStorage :=
      { qAvg := fvUpdate2D dt dx dy s.qAvg
          (swirlFluxF a q0 qHalf q1 t0 dt dx dy) (swirlFluxG b q0 qHalf q1 t0 dt dx dy)
        qLeft := fun i j ↦ q1 (cellLeftEdge dx i) (cellCenter dy j)
        qCorner := fun i j ↦ q1 (cellLeftEdge dx i) (cellLeftEdge dy j)
        qBottom := fun i j ↦ q1 (cellCenter dx i) (cellLeftEdge dy j) }
    sNext = s := by
  intro a b s qN q0 qHalf q1 sNext
  have hqN : qN = fun _ _ ↦ C := by ext x y; exact adv_globalReconstruct_const C dx dy (x, y)
  have hq0 : q0 = fun _ _ ↦ C := by ext x y; simp [q0, hqN]
  have hqH : qHalf = fun _ _ ↦ C := by ext x y; simp [qHalf, hqN, swirlPointVal_const]
  have hq1 : q1 = fun _ _ ↦ C := by ext x y; simp [q1, hqN, swirlPointVal_const]
  ext i j
  · simp only [sNext, hq0, hqH, hq1]
    exact swirl_preserves_constant_states Ψ hdx hdy C t0 dt i j
  · simp [sNext, hq1, s, advConstStorage]
  · simp [sNext, hq1, s, advConstStorage]
  · simp [sNext, hq1, s, advConstStorage]

/-- Constant-state preservation specialized to `swirlStream` at discrete time step $t_n = n \Delta
t$. -/
theorem swirl_stream_preserves_constant_states {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (nSteps : ℕ) (C dt : ℝ) (n : ℕ) (i j : ℤ) :
    let t0 := timePoint dt n
    let a := fdVelX swirlStream dy
    let b := fdVelY swirlStream dx
    let s := advConstStorage C
    let qN : ℝ → ℝ → ℝ := fun x y ↦ globalReconstruct dx dy s (x, y)
    let q0 := fun x y ↦ swirlPointVal qN a b nSteps t0 0 x y
    let qHalf := fun x y ↦ swirlPointVal qN a b nSteps t0 (dt / 2) x y
    let q1 := fun x y ↦ swirlPointVal qN a b nSteps t0 dt x y
    fvUpdate2D dt dx dy s.qAvg
      (swirlFluxF a q0 qHalf q1 t0 dt dx dy) (swirlFluxG b q0 qHalf q1 t0 dt dx dy) i j = C := by
  intro t0 a b s qN q0 qHalf q1
  have hs := swirlActiveFlux_preserves_constant_states swirlStream hdx hdy nSteps C t0 dt
  exact congrFun (congrFun (congrArg GridCellStorage.qAvg hs) i) j

/-- Concrete non-trivial cancellation witness at cell `(0, 0)`: for $\Psi(x, y, t) = x y (t + 1)$
with $\Delta x = \Delta y = 1$, $t_0 = 0$, $\Delta t = 1$, and $C = 1$, opposite-face flux
differences `F 0 0 - F (-1) 0` and `G 0 0 - G 0 (-1)` are nonzero (`-3/2` and `3/2`), each of the
three time levels $t_n = 0$, $t_{n+1/2} = 1/2$, $t_{n+1} = 1$ has nonzero canceling $x$- and
$y$-contributions, and `fvUpdate2D` equals `1`. -/
theorem swirl_constant_state_witness_origin :
    let Ψ : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ x * y * (t + 1)
    let a := fdVelX Ψ 1
    let b := fdVelY Ψ 1
    let F := swirlFluxF a (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) 0 1 1 1
    let G := swirlFluxG b (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) 0 1 1 1
    F 0 0 - F (-1) 0 = -(3 / 2 : ℝ) ∧ G 0 0 - G 0 (-1) = (3 / 2 : ℝ) ∧
      a (cellRightEdge 1 0) (cellCenter 1 0) 0 -
        a (cellLeftEdge 1 0) (cellCenter 1 0) 0 = -1 ∧
      b (cellCenter 1 0) (cellRightEdge 1 0) 0 -
        b (cellCenter 1 0) (cellLeftEdge 1 0) 0 = 1 ∧
      a (cellRightEdge 1 0) (cellCenter 1 0) (1 / 2) -
        a (cellLeftEdge 1 0) (cellCenter 1 0) (1 / 2) = -(3 / 2 : ℝ) ∧
      b (cellCenter 1 0) (cellRightEdge 1 0) (1 / 2) -
        b (cellCenter 1 0) (cellLeftEdge 1 0) (1 / 2) = (3 / 2 : ℝ) ∧
      a (cellRightEdge 1 0) (cellCenter 1 0) 1 -
        a (cellLeftEdge 1 0) (cellCenter 1 0) 1 = -2 ∧
      b (cellCenter 1 0) (cellRightEdge 1 0) 1 -
        b (cellCenter 1 0) (cellLeftEdge 1 0) 1 = 2 ∧
      fvUpdate2D 1 1 1 (fun _ _ ↦ (1 : ℝ)) F G 0 0 = 1 := by
  intro Ψ a b F G
  have hF0 : F 0 0 = -(3 / 4 : ℝ) := by
    simp only [F, swirlFluxF_const, a, fdVelX_def, Ψ, cellRightEdge_def, cellCenter_def]; norm_num
  have hFm1 : F (-1) 0 = (3 / 4 : ℝ) := by
    simp only [F, swirlFluxF_const, a, fdVelX_def, Ψ, cellRightEdge_def, cellCenter_def]; norm_num
  have hG0 : G 0 0 = (3 / 4 : ℝ) := by
    simp only [G, swirlFluxG_const, b, fdVelY_def, Ψ, cellRightEdge_def, cellCenter_def]; norm_num
  have hGm1 : G 0 (-1) = -(3 / 4 : ℝ) := by
    simp only [G, swirlFluxG_const, b, fdVelY_def, Ψ, cellRightEdge_def, cellCenter_def]; norm_num
  refine ⟨by rw [hF0, hFm1]; norm_num, by rw [hG0, hGm1]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a, fdVelX_def, Ψ, cellRightEdge_def, cellLeftEdge_def, cellCenter_def]; norm_num
  · simp [b, fdVelY_def, Ψ, cellRightEdge_def, cellLeftEdge_def, cellCenter_def]; norm_num
  · simp [a, fdVelX_def, Ψ, cellRightEdge_def, cellLeftEdge_def, cellCenter_def]; norm_num
  · simp [b, fdVelY_def, Ψ, cellRightEdge_def, cellLeftEdge_def, cellCenter_def]; norm_num
  · simp [a, fdVelX_def, Ψ, cellRightEdge_def, cellLeftEdge_def, cellCenter_def]; norm_num
  · simp [b, fdVelY_def, Ψ, cellRightEdge_def, cellLeftEdge_def, cellCenter_def]; norm_num
  · exact swirl_preserves_constant_states Ψ one_ne_zero one_ne_zero 1 0 1 0 0

/-- Concrete non-trivial witness for `swirlStream` at cell `(1, 1)` with $\Delta x = \Delta y =
1 / 3$, $t_0 = 0$, $\Delta t = 1 / 2$, and $C = 1$: individual time-level velocity differences are
nonzero at $t = 0$ and $t = 1/4$, yet opposite-face flux differences cancel and `fvUpdate2D`
preserves `1`. -/
theorem swirl_stream_constant_state_witness :
    let hxStep := (1 / 3 : ℝ)
    let hyStep := (1 / 3 : ℝ)
    let a := fdVelX swirlStream hyStep
    let b := fdVelY swirlStream hxStep
    let F := swirlFluxF a (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ))
      0 (1 / 2) hxStep hyStep
    let G := swirlFluxG b (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ))
      0 (1 / 2) hxStep hyStep
    a (cellRightEdge hxStep 1) (cellCenter hyStep 1) 0 -
        a (cellLeftEdge hxStep 1) (cellCenter hyStep 1) 0 = -(27 / (16 * Real.pi)) ∧
      b (cellCenter hxStep 1) (cellRightEdge hyStep 1) 0 -
        b (cellCenter hxStep 1) (cellLeftEdge hyStep 1) 0 = 27 / (16 * Real.pi) ∧
      F 1 1 - F 0 1 ≠ 0 ∧ G 1 1 - G 1 0 ≠ 0 ∧
      fvUpdate2D (1 / 2) hxStep hyStep (fun _ _ ↦ (1 : ℝ)) F G 1 1 = 1 := by
  intro hxStep hyStep a b F G
  have hxR : Real.pi * cellRightEdge hxStep 1 = Real.pi / 2 := by
    simp [hxStep, cellRightEdge_def]; ring
  have hxL : Real.pi * cellLeftEdge hxStep 1 = Real.pi / 6 := by
    simp [hxStep, cellLeftEdge_def]; ring
  have hyR : Real.pi * cellRightEdge hyStep 1 = Real.pi / 2 := by
    simp [hyStep, cellRightEdge_def]; ring
  have hyL : Real.pi * cellLeftEdge hyStep 1 = Real.pi / 6 := by
    simp [hyStep, cellLeftEdge_def]; ring
  have hax : ∀ t, a (cellRightEdge hxStep 1) (cellCenter hyStep 1) t -
      a (cellLeftEdge hxStep 1) (cellCenter hyStep 1) t =
      -(27 / (16 * Real.pi)) * Real.cos (Real.pi * t) := by
    intro t; dsimp only [a]; rw [fdVelX_edge_eq, fdVelX_edge_eq]
    simp only [swirlStream_def, hxR, hxL, hyR, hyL, Real.sin_pi_div_two, Real.sin_pi_div_six,
      hyStep]
    field_simp [Real.pi_ne_zero]; ring
  have hby : ∀ t, b (cellCenter hxStep 1) (cellRightEdge hyStep 1) t -
      b (cellCenter hxStep 1) (cellLeftEdge hyStep 1) t =
      (27 / (16 * Real.pi)) * Real.cos (Real.pi * t) := by
    intro t; dsimp only [b]; rw [fdVelY_edge_eq, fdVelY_edge_eq]
    simp only [swirlStream_def, hxR, hxL, hyR, hyL, Real.sin_pi_div_two, Real.sin_pi_div_six,
      hxStep]
    field_simp [Real.pi_ne_zero]; ring
  have hcos : Real.cos (Real.pi * ((0 : ℝ) + 1 / 2)) = 0 := by
    rw [show Real.pi * ((0 : ℝ) + 1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hq : Real.pi * ((0 : ℝ) + (1 / 2 : ℝ) / 2) = Real.pi / 4 := by ring
  have hFdiff : F 1 1 - F 0 1 =
      -(9 / (32 * Real.pi)) * (1 + 4 * Real.cos (Real.pi / 4)) := by
    have h1 := swirlFluxF_const a 1 0 (1 / 2) hxStep hyStep 1 1
    have h0 := swirlFluxF_const a 1 0 (1 / 2) hxStep hyStep 0 1
    rw [cellRightEdge_eq_succ_cellLeftEdge, zero_add] at h0
    dsimp only [F]; rw [h1, h0]
    have hc : (1 / 6 : ℝ) * (a (cellRightEdge hxStep 1) (cellCenter hyStep 1) 0 +
          4 * a (cellRightEdge hxStep 1) (cellCenter hyStep 1) (0 + 1 / 2 / 2) +
          a (cellRightEdge hxStep 1) (cellCenter hyStep 1) (0 + 1 / 2)) -
        (1 / 6 : ℝ) * (a (cellLeftEdge hxStep 1) (cellCenter hyStep 1) 0 +
          4 * a (cellLeftEdge hxStep 1) (cellCenter hyStep 1) (0 + 1 / 2 / 2) +
          a (cellLeftEdge hxStep 1) (cellCenter hyStep 1) (0 + 1 / 2)) =
        (1 / 6 : ℝ) * ((a (cellRightEdge hxStep 1) (cellCenter hyStep 1) 0 -
            a (cellLeftEdge hxStep 1) (cellCenter hyStep 1) 0) +
          4 * (a (cellRightEdge hxStep 1) (cellCenter hyStep 1) (0 + 1 / 2 / 2) -
            a (cellLeftEdge hxStep 1) (cellCenter hyStep 1) (0 + 1 / 2 / 2)) +
          (a (cellRightEdge hxStep 1) (cellCenter hyStep 1) (0 + 1 / 2) -
            a (cellLeftEdge hxStep 1) (cellCenter hyStep 1) (0 + 1 / 2))) := by ring
    rw [hc, hax 0, hax (0 + 1 / 2 / 2), hax (0 + 1 / 2), mul_zero, Real.cos_zero, hcos, hq]; ring
  have hGdiff : G 1 1 - G 1 0 =
      (9 / (32 * Real.pi)) * (1 + 4 * Real.cos (Real.pi / 4)) := by
    have h1 := swirlFluxG_const b 1 0 (1 / 2) hxStep hyStep 1 1
    have h0 := swirlFluxG_const b 1 0 (1 / 2) hxStep hyStep 1 0
    rw [cellRightEdge_eq_succ_cellLeftEdge, zero_add] at h0
    dsimp only [G]; rw [h1, h0]
    have hc : (1 / 6 : ℝ) * (b (cellCenter hxStep 1) (cellRightEdge hyStep 1) 0 +
          4 * b (cellCenter hxStep 1) (cellRightEdge hyStep 1) (0 + 1 / 2 / 2) +
          b (cellCenter hxStep 1) (cellRightEdge hyStep 1) (0 + 1 / 2)) -
        (1 / 6 : ℝ) * (b (cellCenter hxStep 1) (cellLeftEdge hyStep 1) 0 +
          4 * b (cellCenter hxStep 1) (cellLeftEdge hyStep 1) (0 + 1 / 2 / 2) +
          b (cellCenter hxStep 1) (cellLeftEdge hyStep 1) (0 + 1 / 2)) =
        (1 / 6 : ℝ) * ((b (cellCenter hxStep 1) (cellRightEdge hyStep 1) 0 -
            b (cellCenter hxStep 1) (cellLeftEdge hyStep 1) 0) +
          4 * (b (cellCenter hxStep 1) (cellRightEdge hyStep 1) (0 + 1 / 2 / 2) -
            b (cellCenter hxStep 1) (cellLeftEdge hyStep 1) (0 + 1 / 2 / 2)) +
          (b (cellCenter hxStep 1) (cellRightEdge hyStep 1) (0 + 1 / 2) -
            b (cellCenter hxStep 1) (cellLeftEdge hyStep 1) (0 + 1 / 2))) := by ring
    rw [hc, hby 0, hby (0 + 1 / 2 / 2), hby (0 + 1 / 2), mul_zero, Real.cos_zero, hcos, hq]; ring
  have hcospos : 0 < 1 + 4 * Real.cos (Real.pi / 4) := by
    have hc : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have hFne : F 1 1 - F 0 1 ≠ 0 := by
    rw [hFdiff]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) Real.pi_ne_zero))) hcospos.ne'
  have hGne : G 1 1 - G 1 0 ≠ 0 := by
    rw [hGdiff]
    exact mul_ne_zero (div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)) hcospos.ne'
  refine ⟨by simpa using hax 0, by simpa using hby 0, hFne, hGne, ?_⟩
  exact swirl_preserves_constant_states swirlStream
    (by norm_num [hxStep]) (by norm_num [hyStep]) 1 0 (1 / 2) 1 1

/-- **Sharpness witness**: for the degree-5 stream function $\Psi(x, y, t) = (x + 1/2)^5 (y +
1/2)$ on cell `(0, 0)` with $\Delta x = \Delta y = 1$, naive `simpsonFlux2D` evaluated with exact
pointwise velocities $(-\partial_y \Psi, \partial_x \Psi)$ fails to preserve the constant state
$C = 1$ (yielding `23 / 24 ≠ 1`), whereas `swirlFluxF` and `swirlFluxG` with `fdVelX` and `fdVelY`
preserve `1` exactly. -/
theorem not_naiveSimpson_preserves_constant_states :
    let Ψ : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ (x + 1 / 2) ^ 5 * (y + 1 / 2)
    let aExact : ℝ → ℝ → ℝ := fun x _ ↦ -(x + 1 / 2) ^ 5
    let bExact : ℝ → ℝ → ℝ := fun x y ↦ 5 * (x + 1 / 2) ^ 4 * (y + 1 / 2)
    let FNaive : ℤ → ℤ → ℝ := fun i j ↦
      let xE := cellRightEdge 1 i
      simpsonFlux2D id
        (aExact xE (cellLeftEdge 1 j)) (aExact xE (cellCenter 1 j)) (aExact xE (cellRightEdge 1 j))
        (aExact xE (cellLeftEdge 1 j)) (aExact xE (cellCenter 1 j)) (aExact xE (cellRightEdge 1 j))
        (aExact xE (cellLeftEdge 1 j)) (aExact xE (cellCenter 1 j)) (aExact xE (cellRightEdge 1 j))
    let GNaive : ℤ → ℤ → ℝ := fun i j ↦
      let yE := cellRightEdge 1 j
      simpsonFlux2D id
        (bExact (cellLeftEdge 1 i) yE) (bExact (cellCenter 1 i) yE) (bExact (cellRightEdge 1 i) yE)
        (bExact (cellLeftEdge 1 i) yE) (bExact (cellCenter 1 i) yE) (bExact (cellRightEdge 1 i) yE)
        (bExact (cellLeftEdge 1 i) yE) (bExact (cellCenter 1 i) yE) (bExact (cellRightEdge 1 i) yE)
    fvUpdate2D 1 1 1 (fun _ _ ↦ (1 : ℝ)) FNaive GNaive 0 0 = (23 / 24 : ℝ) ∧
      fvUpdate2D 1 1 1 (fun _ _ ↦ (1 : ℝ)) FNaive GNaive 0 0 ≠ 1 ∧
      fvUpdate2D 1 1 1 (fun _ _ ↦ (1 : ℝ))
        (swirlFluxF (fdVelX Ψ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 1 1 1)
        (swirlFluxG (fdVelY Ψ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 1 1 1)
        0 0 = 1 := by
  intro Ψ aExact bExact FNaive GNaive
  have hval : fvUpdate2D 1 1 1 (fun _ _ ↦ (1 : ℝ)) FNaive GNaive 0 0 = (23 / 24 : ℝ) := by
    simp only [fvUpdate2D_def, FNaive, GNaive, simpsonFlux2D_def, aExact, bExact,
      cellLeftEdge_def, cellCenter_def, cellRightEdge_def, id_eq]
    norm_num
  refine ⟨hval, by rw [hval]; norm_num, ?_⟩
  exact swirl_preserves_constant_states Ψ one_ne_zero one_ne_zero 1 0 1 0 0

end SwirlFlow

end Papers.arxiv_2205_07572
