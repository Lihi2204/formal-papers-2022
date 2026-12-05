module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method for second-order partial differential equations: application to a nonlinear
   telegrapher equation", arXiv:2205.08823 (v1), https://arxiv.org/abs/2205.08823v1, DOI:
   https://doi.org/10.1016/j.padiff.2022.100392. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2205_08823.MatrixBlues
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Telegrapher Equation and Closed-Form Matrix Green Function

This module formalizes Section 3 (`sec:telegrapher`, Eqs. `eq:telegrapher_linear`–`eq:zeroth-order`)
of Berx and Indekeu (`arXiv:2205.08823v1`), covering:

1. The linear telegrapher operator $u_{tt} + \alpha u_t - c^2 u_{xx}$ and its exact parameter
   limits to the wave equation ($\alpha \to 0$) and diffusion equation ($\alpha \to \infty$ with
   $c^2 / \alpha = D$).
2. The quadratic nonlinear telegrapher equation $u_{tt} + \alpha u_t - c^2 u_{xx} + u^2 = 1$ and
   its equivalence with the two-component first-order companion system.
3. The closed-form $2 \times 2$ matrix exponential Green function kernel $\exp(t A)$ (Eq.
   `eq:green_matrix`) and its $\alpha = 0$ limit, proved via linear ODE uniqueness together with
   the exact power identity $A^{k+1} = (-\alpha)^k A$.
4. The closed-form zeroth-order BLUES approximant $\mathbf{U}^{(0)}(x,t)$ (Eq. `eq:zeroth-order`)
   and its initial-value / linear-PDE verification.

## Main declarations

- `Papers.arxiv_2205_08823.linearTelegrapherOp`: Linear telegrapher differential operator
  $u_{tt} + \alpha u_t - c^2 u_{xx}$.
- `Papers.arxiv_2205_08823.tendsto_linearTelegrapherOp_wave`: Wave-equation limit as
  $\alpha \to 0$.
- `Papers.arxiv_2205_08823.tendsto_linearTelegrapherOp_diffusion`: Diffusion-equation limit as
  $\alpha \to \infty$ with $c^2 / \alpha \to D$.
- `Papers.arxiv_2205_08823.nonlinearTelegrapherOp`: Quadratic nonlinear telegrapher operator
  $u_{tt} + \alpha u_t - c^2 u_{xx} + u^2$.
- `Papers.arxiv_2205_08823.telegrapherCoeffMatrix`: $2 \times 2$ linear matrix $A$ of Eq.
  `eq:linear_coefficients`.
- `Papers.arxiv_2205_08823.telegrapherResidualOp`: Nonlinear + spatial residual operator
  $\mathcal{R}_x(u,v) = (0, c^2 u_{xx} - u^2)^\top$.
- `Papers.arxiv_2205_08823.telegrapher_firstOrder_iff`: Exact equivalence between the scalar
  nonlinear telegrapher equation and the two-component first-order vector system.
- `Papers.arxiv_2205_08823.bluesKernel_telegrapherCoeffMatrix`: Closed-form matrix exponential
  $\exp(t A)$ for $\alpha \ne 0$ (Eq. `eq:green_matrix`).
- `Papers.arxiv_2205_08823.bluesKernel_telegrapherCoeffMatrix_zero`: Matrix exponential
  $\exp(t A)$ in the undamped $\alpha = 0$ limit.
- `Papers.arxiv_2205_08823.telegrapherZerothApprox`: Closed-form zeroth BLUES approximant
  $\mathbf{U}^{(0)}(x,t)$ (Eq. `eq:zeroth-order`).
- `Papers.arxiv_2205_08823.bluesIter_zero_telegrapher`: Proof that the zeroth BLUES iterate
  equals `telegrapherZerothApprox` for $\alpha \ne 0$.

## Source correspondence

- `BLUES_telegrapher16May_elsarticle.tex`, Section 3
  (`sec:telegrapher`, Eqs. `eq:telegrapher_linear`–`eq:zeroth-order`, lines 202–288).

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2205_08823

open Filter MeasureTheory Topology
open scoped Matrix

public section

/-- Second partial derivative with respect to the second argument $t$ at $(x, t)$. -/
noncomputable def dt2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun r ↦ u x r) s) t

theorem dt2_def (u : ℝ → ℝ → ℝ) :
    dt2 u = fun x t ↦ deriv (fun s ↦ deriv (fun r ↦ u x r) s) t := by
  unfold dt2
  rfl

@[simp]
theorem dt2_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dt2 u x t = deriv (fun s ↦ deriv (fun r ↦ u x r) s) t := by
  unfold dt2
  rfl

/-- Second partial derivative with respect to the first argument $x$ at $(x, t)$. -/
noncomputable def dx2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ deriv (fun z ↦ u z t) y) x

theorem dx2_def (u : ℝ → ℝ → ℝ) :
    dx2 u = fun x t ↦ deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
  unfold dx2
  rfl

@[simp]
theorem dx2_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dx2 u x t = deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
  unfold dx2
  rfl

/-- Linear telegrapher differential operator
$\mathcal{L}_{\mathrm{lin}}^{\alpha, c} u(x,t) = u_{tt}(x,t) + \alpha u_t(x,t) - c^2 u_{xx}(x,t)$
(Eq. `eq:telegrapher_linear`). -/
noncomputable def linearTelegrapherOp (α c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dt2 u x t + α * deriv (fun s ↦ u x s) t - c ^ 2 * dx2 u x t

theorem linearTelegrapherOp_def (α c : ℝ) (u : ℝ → ℝ → ℝ) :
    linearTelegrapherOp α c u = fun x t ↦
      dt2 u x t + α * deriv (fun s ↦ u x s) t - c ^ 2 * dx2 u x t := by
  unfold linearTelegrapherOp
  rfl

@[simp]
theorem linearTelegrapherOp_apply (α c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearTelegrapherOp α c u x t =
      dt2 u x t + α * deriv (fun s ↦ u x s) t - c ^ 2 * dx2 u x t := by
  unfold linearTelegrapherOp
  rfl

/-- Wave-equation limit of the linear telegrapher operator (line 208): for fixed wave speed $c$,
$\lim_{\alpha \to 0} (u_{tt} + \alpha u_t - c^2 u_{xx}) = u_{tt} - c^2 u_{xx}$. -/
theorem tendsto_linearTelegrapherOp_wave (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    Tendsto (fun α ↦ linearTelegrapherOp α c u x t) (nhds 0)
      (nhds (dt2 u x t - c ^ 2 * dx2 u x t)) := by
  simp only [linearTelegrapherOp_apply]
  have h1 : Tendsto (fun α : ℝ ↦ dt2 u x t + α * deriv (fun s ↦ u x s) t - c ^ 2 * dx2 u x t)
      (nhds 0)
      (nhds (dt2 u x t + 0 * deriv (fun s ↦ u x s) t - c ^ 2 * dx2 u x t)) :=
    (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)).sub tendsto_const_nhds
  simpa using h1

/-- Diffusion-equation limit of the linear telegrapher operator (line 208): as $\alpha \to \infty$
and $c \to \infty$ with diffusivity $c^2 / \alpha \to D$, the rescaled operator
$\alpha^{-1}(u_{tt} + \alpha u_t - c^2 u_{xx})$ converges to $u_t - D u_{xx}$. -/
theorem tendsto_linearTelegrapherOp_diffusion {ι : Type*} {l : Filter ι}
    {α c : ι → ℝ} (D : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hα : Tendsto α l atTop)
    (hcD : Tendsto (fun i ↦ c i ^ 2 / α i) l (nhds D)) :
    Tendsto (fun i ↦ (α i)⁻¹ * linearTelegrapherOp (α i) (c i) u x t) l
      (nhds (deriv (fun s ↦ u x s) t - D * dx2 u x t)) := by
  have hinv : Tendsto (fun i ↦ (α i)⁻¹) l (nhds 0) :=
    tendsto_inv_atTop_zero.comp hα
  have hne : ∀ᶠ i in l, α i ≠ 0 :=
    (hα.eventually_gt_atTop 0).mono fun _ h ↦ h.ne'
  have heq : (fun i ↦ (α i)⁻¹ * linearTelegrapherOp (α i) (c i) u x t) =ᶠ[l]
      fun i ↦ (α i)⁻¹ * dt2 u x t + deriv (fun s ↦ u x s) t - (c i ^ 2 / α i) * dx2 u x t := by
    filter_upwards [hne] with i hi
    simp only [linearTelegrapherOp_apply]
    field_simp [hi]
  refine Tendsto.congr' heq.symm ?_
  have hlim : Tendsto (fun i ↦ (α i)⁻¹ * dt2 u x t + deriv (fun s ↦ u x s) t -
      (c i ^ 2 / α i) * dx2 u x t) l
      (nhds (0 * dt2 u x t + deriv (fun s ↦ u x s) t - D * dx2 u x t)) :=
    ((hinv.mul tendsto_const_nhds).add tendsto_const_nhds).sub (hcD.mul tendsto_const_nhds)
  simpa using hlim

/-- Quadratic nonlinear telegrapher operator
$\widetilde{\mathcal{N}}_{t,x}^{[2]} u = u_{tt} + \alpha u_t - c^2 u_{xx} + u^2$
(Eq. `eq:telegrapher`). -/
noncomputable def nonlinearTelegrapherOp (α c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dt2 u x t + α * deriv (fun s ↦ u x s) t - c ^ 2 * dx2 u x t + (u x t) ^ 2

theorem nonlinearTelegrapherOp_def (α c : ℝ) (u : ℝ → ℝ → ℝ) :
    nonlinearTelegrapherOp α c u = fun x t ↦
      dt2 u x t + α * deriv (fun s ↦ u x s) t - c ^ 2 * dx2 u x t + (u x t) ^ 2 := by
  unfold nonlinearTelegrapherOp
  rfl

@[simp]
theorem nonlinearTelegrapherOp_apply (α c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    nonlinearTelegrapherOp α c u x t =
      dt2 u x t + α * deriv (fun s ↦ u x s) t - c ^ 2 * dx2 u x t + (u x t) ^ 2 := by
  unfold nonlinearTelegrapherOp
  rfl

/-- $2 \times 2$ linear matrix $A = \begin{pmatrix} 0 & 1 \\ 0 & -\alpha \end{pmatrix}$ of
Eq. `eq:linear_coefficients`, equal to `companionMatrix ![0, -α]`. -/
def telegrapherCoeffMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  companionMatrix ![0, -α]

theorem telegrapherCoeffMatrix_def (α : ℝ) :
    telegrapherCoeffMatrix α = companionMatrix ![0, -α] := by
  unfold telegrapherCoeffMatrix
  rfl

@[simp]
theorem telegrapherCoeffMatrix_00 (α : ℝ) : telegrapherCoeffMatrix α 0 0 = 0 := by
  unfold telegrapherCoeffMatrix
  simp

@[simp]
theorem telegrapherCoeffMatrix_01 (α : ℝ) : telegrapherCoeffMatrix α 0 1 = 1 := by
  unfold telegrapherCoeffMatrix
  simp

@[simp]
theorem telegrapherCoeffMatrix_10 (α : ℝ) : telegrapherCoeffMatrix α 1 0 = 0 := by
  unfold telegrapherCoeffMatrix
  simp

@[simp]
theorem telegrapherCoeffMatrix_11 (α : ℝ) : telegrapherCoeffMatrix α 1 1 = -α := by
  unfold telegrapherCoeffMatrix
  simp

/-- First-order vector nonlinear operator $\mathcal{N}_{t,x} \mathbf{U}$ for Eq.
`eq:telegrapher_matrix`:
$\mathcal{N}_{t,x}(u, v) = (u_t - v, \; v_t + \alpha v - c^2 u_{xx} + u^2)^\top$. -/
noncomputable def telegrapherVecNonlinearOp (α c : ℝ)
    (U : ℝ → ℝ → (Fin 2 → ℝ)) (x t : ℝ) : Fin 2 → ℝ :=
  ![deriv (fun s ↦ U x s 0) t - U x t 1,
    deriv (fun s ↦ U x s 1) t + α * U x t 1 -
      c ^ 2 * dx2 (fun y s ↦ U y s 0) x t + (U x t 0) ^ 2]

theorem telegrapherVecNonlinearOp_def (α c : ℝ) (U : ℝ → ℝ → (Fin 2 → ℝ)) :
    telegrapherVecNonlinearOp α c U = fun x t ↦
      ![deriv (fun s ↦ U x s 0) t - U x t 1,
        deriv (fun s ↦ U x s 1) t + α * U x t 1 -
          c ^ 2 * dx2 (fun y s ↦ U y s 0) x t + (U x t 0) ^ 2] := by
  unfold telegrapherVecNonlinearOp
  rfl

@[simp]
theorem telegrapherVecNonlinearOp_apply_0 (α c : ℝ) (U : ℝ → ℝ → (Fin 2 → ℝ)) (x t : ℝ) :
    telegrapherVecNonlinearOp α c U x t 0 = deriv (fun s ↦ U x s 0) t - U x t 1 := by
  unfold telegrapherVecNonlinearOp
  rfl

@[simp]
theorem telegrapherVecNonlinearOp_apply_1 (α c : ℝ) (U : ℝ → ℝ → (Fin 2 → ℝ)) (x t : ℝ) :
    telegrapherVecNonlinearOp α c U x t 1 =
      deriv (fun s ↦ U x s 1) t + α * U x t 1 -
        c ^ 2 * dx2 (fun y s ↦ U y s 0) x t + (U x t 0) ^ 2 := by
  unfold telegrapherVecNonlinearOp
  rfl

/-- Residual operator $\mathcal{R}_x \mathbf{U} = \mathcal{L}_t \mathbf{U} -
\mathcal{N}_{t,x} \mathbf{U} = (0, c^2 u_{xx} - u^2)^\top$ (Eq. `eq:operators_and_source`). -/
noncomputable def telegrapherResidualOp (c : ℝ)
    (U : ℝ → ℝ → (Fin 2 → ℝ)) (x t : ℝ) : Fin 2 → ℝ :=
  ![0, c ^ 2 * dx2 (fun y s ↦ U y s 0) x t - (U x t 0) ^ 2]

theorem telegrapherResidualOp_def (c : ℝ) (U : ℝ → ℝ → (Fin 2 → ℝ)) :
    telegrapherResidualOp c U = fun x t ↦
      ![0, c ^ 2 * dx2 (fun y s ↦ U y s 0) x t - (U x t 0) ^ 2] := by
  unfold telegrapherResidualOp
  rfl

@[simp]
theorem telegrapherResidualOp_apply_0 (c : ℝ) (U : ℝ → ℝ → (Fin 2 → ℝ)) (x t : ℝ) :
    telegrapherResidualOp c U x t 0 = 0 := by
  unfold telegrapherResidualOp
  rfl

@[simp]
theorem telegrapherResidualOp_apply_1 (c : ℝ) (U : ℝ → ℝ → (Fin 2 → ℝ)) (x t : ℝ) :
    telegrapherResidualOp c U x t 1 =
      c ^ 2 * dx2 (fun y s ↦ U y s 0) x t - (U x t 0) ^ 2 := by
  unfold telegrapherResidualOp
  rfl

/-- Constant source vector $\boldsymbol{\psi}(x,t) = (0, 1)^\top$ for Eq.
`eq:telegrapher_matrix`. -/
def telegrapherSource : ℝ → ℝ → (Fin 2 → ℝ) :=
  fun _ _ ↦ ![0, 1]

@[simp]
theorem telegrapherSource_apply_0 (x t : ℝ) : telegrapherSource x t 0 = 0 := by
  unfold telegrapherSource
  rfl

@[simp]
theorem telegrapherSource_apply_1 (x t : ℝ) : telegrapherSource x t 1 = 1 := by
  unfold telegrapherSource
  rfl

/-- Initial condition vector $\mathbf{C}(x) = (f(x), g(x))^\top$ for Eq. `eq:telegrapher`. -/
def telegrapherInit (f g : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  ![f x, g x]

@[simp]
theorem telegrapherInit_apply_0 (f g : ℝ → ℝ) (x : ℝ) : telegrapherInit f g x 0 = f x := by
  unfold telegrapherInit
  rfl

@[simp]
theorem telegrapherInit_apply_1 (f g : ℝ → ℝ) (x : ℝ) : telegrapherInit f g x 1 = g x := by
  unfold telegrapherInit
  rfl

/-- Exact residual decomposition: for any differentiable-in-time trajectory $\mathbf{U}$,
`residualOp (linearTimeOp (telegrapherCoeffMatrix α)) (telegrapherVecNonlinearOp α c) U`
equals `telegrapherResidualOp c U` (Eq. `eq:operators_and_source`). -/
theorem telegrapher_residualOp_eq (α c : ℝ) (U : ℝ → ℝ → (Fin 2 → ℝ)) (x t : ℝ)
    (hdiff : DifferentiableAt ℝ (fun s ↦ U x s) t) :
    residualOp (linearTimeOp (telegrapherCoeffMatrix α)) (telegrapherVecNonlinearOp α c) U x t =
      telegrapherResidualOp c U x t := by
  have hd0 : deriv (fun s ↦ U x s) t 0 = deriv (fun s ↦ U x s 0) t :=
    ((hasDerivAt_pi.mp hdiff.hasDerivAt) 0).deriv.symm
  have hd1 : deriv (fun s ↦ U x s) t 1 = deriv (fun s ↦ U x s 1) t :=
    ((hasDerivAt_pi.mp hdiff.hasDerivAt) 1).deriv.symm
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [residualOp_apply, linearTimeOp_apply, telegrapherVecNonlinearOp_apply_0,
      telegrapherResidualOp_apply_0, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, telegrapherCoeffMatrix_00, telegrapherCoeffMatrix_01, zero_mul, one_mul,
      zero_add, hd0]
    ring
  · simp only [residualOp_apply, linearTimeOp_apply, telegrapherVecNonlinearOp_apply_1,
      telegrapherResidualOp_apply_1, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, telegrapherCoeffMatrix_10, telegrapherCoeffMatrix_11, zero_mul, zero_add,
      hd1]
    ring

/-- Any solution `(u, v)` of the first-order vector system `telegrapherVecNonlinearOp α c` with
initial datum `(f, g)` and source `(0, 1)` satisfies `v = u_t` and solves the scalar second-order
nonlinear telegrapher PDE `nonlinearTelegrapherOp α c u = 1` (Eqs.
`eq:telegrapher`–`eq:telegrapher_vectorial`). -/
theorem telegrapher_of_firstOrder (α c : ℝ) (f g : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (x : ℝ)
    (hinit : ![u x 0, v x 0] = telegrapherInit f g x)
    (hsys : ∀ t, telegrapherVecNonlinearOp α c (fun y s ↦ ![u y s, v y s]) x t =
      telegrapherSource x t) :
    (∀ t, v x t = deriv (fun s ↦ u x s) t) ∧
      u x 0 = f x ∧
      deriv (fun s ↦ u x s) 0 = g x ∧
      ∀ t, nonlinearTelegrapherOp α c u x t = 1 := by
  have hv_eq : ∀ t, v x t = deriv (fun s ↦ u x s) t := by
    intro t
    have h0 := congrFun (hsys t) 0
    simp only [telegrapherVecNonlinearOp_apply_0, telegrapherSource_apply_0,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  refine ⟨hv_eq, ?_, ?_, ?_⟩
  · simpa using congrFun hinit 0
  · have h0 : v x 0 = g x := by simpa using congrFun hinit 1
    rw [← hv_eq 0]
    exact h0
  · intro t
    have h1 := congrFun (hsys t) 1
    simp only [telegrapherVecNonlinearOp_apply_1, telegrapherSource_apply_1,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hv_fun : (fun s ↦ v x s) = fun s ↦ deriv (fun r ↦ u x r) s := funext hv_eq
    rw [hv_fun, hv_eq t] at h1
    simpa [nonlinearTelegrapherOp_apply, dt2] using h1

/-- Equivalence between the scalar second-order nonlinear telegrapher PDE (Eq. `eq:telegrapher`)
and the two-component first-order vector system $\mathcal{N}_{t,x} \mathbf{U} = (0, 1)^\top$
(Eqs. `eq:telegrapher_matrix`–`eq:telegrapher_vectorial`) when $v = u_t$. -/
theorem telegrapher_firstOrder_iff (α c : ℝ) (f g : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (x : ℝ)
    (hv : ∀ t, v x t = deriv (fun s ↦ u x s) t) :
    (u x 0 = f x ∧ deriv (fun s ↦ u x s) 0 = g x ∧
        ∀ t, nonlinearTelegrapherOp α c u x t = 1) ↔
      (![u x 0, v x 0] = telegrapherInit f g x ∧
        ∀ t, telegrapherVecNonlinearOp α c (fun y s ↦ ![u y s, v y s]) x t =
          telegrapherSource x t) := by
  constructor
  · rintro ⟨hu0, hdu0, hpde⟩
    refine ⟨?_, ?_⟩
    · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simpa using hu0
      · simpa [hv 0] using hdu0
    · intro t
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp [hv t]
      · have hp := hpde t
        have hv_fun : (fun s ↦ v x s) = fun s ↦ deriv (fun r ↦ u x r) s := funext hv
        simp only [telegrapherVecNonlinearOp_apply_1, telegrapherSource_apply_1,
          Matrix.cons_val_zero, Matrix.cons_val_one, hv_fun, hv t]
        simpa [nonlinearTelegrapherOp_apply, dt2_apply] using hp
  · rintro ⟨hinit, hsys⟩
    exact (telegrapher_of_firstOrder α c f g u v x hinit hsys).2

/-- Exact power recurrence for `telegrapherCoeffMatrix α`: $A^2 = -\alpha A$. -/
theorem telegrapherCoeffMatrix_sq (α : ℝ) :
    telegrapherCoeffMatrix α ^ 2 = (-α) • telegrapherCoeffMatrix α := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Induction formula $A^{k+1} = (-\alpha)^k A$ for all $k \in \mathbb{N}$. -/
theorem telegrapherCoeffMatrix_pow_succ (α : ℝ) (k : ℕ) :
    telegrapherCoeffMatrix α ^ (k + 1) = (-α) ^ k • telegrapherCoeffMatrix α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, ← sq, telegrapherCoeffMatrix_sq, smul_smul, pow_succ]

private theorem eq_bluesKernel_of_matrixODE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hM0 : M 0 = 1)
    (hM_deriv : ∀ t i j, HasDerivAt (fun s ↦ M s i j) ((A * M t) i j) t)
    (t : ℝ) :
    M t = bluesKernel A t := by
  classical
  ext i j
  let U : ℝ → ℝ → (Fin n → ℝ) := fun _ s k ↦ M s k j
  have hdiff : ∀ s, DifferentiableAt ℝ (fun r ↦ U 0 r) s := by
    intro s
    rw [differentiableAt_pi]
    intro k
    exact (hM_deriv s k j).differentiableAt
  have hL : ∀ s, linearTimeOp A U 0 s = 0 := by
    intro s
    funext k
    have hk : deriv (fun r ↦ U 0 r) s k = deriv (fun r ↦ M r k j) s :=
      ((hasDerivAt_pi.mp (hdiff s).hasDerivAt) k).deriv.symm
    rw [linearTimeOp_apply, Pi.sub_apply, hk, (hM_deriv s k j).deriv]
    simp only [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    ring
  have hcont : Continuous (fun s ↦ linearTimeOp A U 0 s) := by
    simp_rw [hL]
    exact continuous_const
  have hrep := eq_bluesDuhamel_of_differentiable A U 0 t hdiff hcont
  have hduhamel : bluesDuhamel A (fun y ↦ U y 0) (linearTimeOp A U) 0 t =
      bluesKernel A t *ᵥ U 0 0 := by
    simp only [bluesDuhamel_apply]
    have hi : ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ linearTimeOp A U 0 s = 0 := by
      have hz : (fun s ↦ bluesKernel A (t - s) *ᵥ linearTimeOp A U 0 s) = fun _ ↦ 0 := by
        funext s
        rw [hL s, Matrix.mulVec_zero]
      rw [hz, intervalIntegral.integral_zero]
    rw [hi, add_zero]
  rw [hduhamel] at hrep
  have hrep_i := congrFun hrep i
  change M t i j = (bluesKernel A t *ᵥ fun k ↦ M 0 k j) i at hrep_i
  rw [hrep_i]
  simp only [Matrix.mulVec, dotProduct, hM0, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

/-- Closed-form $2 \times 2$ matrix exponential Green function kernel (Eq. `eq:green_matrix`):
for $\alpha \ne 0$,
$$\exp(t A) =
\begin{pmatrix} 1 & \frac{1 - e^{-\alpha t}}{\alpha} \\ 0 & e^{-\alpha t} \end{pmatrix}.$$ -/
theorem bluesKernel_telegrapherCoeffMatrix {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    bluesKernel (telegrapherCoeffMatrix α) t =
      Matrix.of ![![1, (1 - Real.exp (-α * t)) / α], ![0, Real.exp (-α * t)]] := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Matrix.of ![![1, (1 - Real.exp (-α * s)) / α], ![0, Real.exp (-α * s)]]
  refine (eq_bluesKernel_of_matrixODE (telegrapherCoeffMatrix α) M ?_ ?_ t).symm
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  · intro s i j
    have hexp : HasDerivAt (fun r ↦ Real.exp (-α * r)) (-α * Real.exp (-α * s)) s := by
      have hmul : HasDerivAt (fun r : ℝ ↦ -α * r) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      have hc := (Real.hasDerivAt_exp (-α * s)).comp s hmul
      simpa [Function.comp_def, mul_comm] using hc
    fin_cases i <;> fin_cases j
    · simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (1 : ℝ)
    · have hfrac : HasDerivAt (fun r ↦ (1 - Real.exp (-α * r)) / α)
          (Real.exp (-α * s)) s := by
        have h1 := ((hasDerivAt_const s (1 : ℝ)).sub hexp).div_const α
        refine h1.congr_deriv ?_
        field_simp [hα]
        ring
      refine hfrac.congr_deriv ?_
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (0 : ℝ)
    · refine hexp.congr_deriv ?_
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix exponential Green function kernel in the undamped ($\alpha = 0$) limit:
$\exp(t A_0) = \begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix}$. -/
theorem bluesKernel_telegrapherCoeffMatrix_zero (t : ℝ) :
    bluesKernel (telegrapherCoeffMatrix 0) t =
      Matrix.of ![![1, t], ![0, 1]] := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![1, s], ![0, 1]]
  refine (eq_bluesKernel_of_matrixODE (telegrapherCoeffMatrix 0) M ?_ ?_ t).symm
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  · intro s i j
    fin_cases i <;> fin_cases j
    · simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (1 : ℝ)
    · have hid : HasDerivAt (fun r : ℝ ↦ r) 1 s := hasDerivAt_id' s
      simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hid
    · simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (0 : ℝ)
    · simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (1 : ℝ)

@[simp]
theorem bluesKernel_telegrapherCoeffMatrix_00 {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    bluesKernel (telegrapherCoeffMatrix α) t 0 0 = 1 := by
  rw [bluesKernel_telegrapherCoeffMatrix hα t]
  rfl

@[simp]
theorem bluesKernel_telegrapherCoeffMatrix_01 {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    bluesKernel (telegrapherCoeffMatrix α) t 0 1 = (1 - Real.exp (-α * t)) / α := by
  rw [bluesKernel_telegrapherCoeffMatrix hα t]
  rfl

@[simp]
theorem bluesKernel_telegrapherCoeffMatrix_10 {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    bluesKernel (telegrapherCoeffMatrix α) t 1 0 = 0 := by
  rw [bluesKernel_telegrapherCoeffMatrix hα t]
  rfl

@[simp]
theorem bluesKernel_telegrapherCoeffMatrix_11 {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    bluesKernel (telegrapherCoeffMatrix α) t 1 1 = Real.exp (-α * t) := by
  rw [bluesKernel_telegrapherCoeffMatrix hα t]
  rfl

/-- Closed-form zeroth-order BLUES approximant $\mathbf{U}^{(0)}(x,t)$ for the nonlinear
telegrapher equation (Eq. `eq:zeroth-order`):
$$u^{(0)}(x,t) = f(x) + \frac{t}{\alpha} + \frac{1 - \alpha g(x)}{\alpha^2}(e^{-\alpha t} - 1),
\qquad
v^{(0)}(x,t) = \frac{1}{\alpha} - \frac{1 - \alpha g(x)}{\alpha} e^{-\alpha t}.$$ -/
noncomputable def telegrapherZerothApprox (α : ℝ) (f g : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  ![f x + t / α + (1 - α * g x) / α ^ 2 * (Real.exp (-α * t) - 1),
    1 / α - (1 - α * g x) / α * Real.exp (-α * t)]

theorem telegrapherZerothApprox_def (α : ℝ) (f g : ℝ → ℝ) :
    telegrapherZerothApprox α f g = fun x t ↦
      ![f x + t / α + (1 - α * g x) / α ^ 2 * (Real.exp (-α * t) - 1),
        1 / α - (1 - α * g x) / α * Real.exp (-α * t)] := by
  unfold telegrapherZerothApprox
  rfl

@[simp]
theorem telegrapherZerothApprox_0 (α : ℝ) (f g : ℝ → ℝ) (x t : ℝ) :
    telegrapherZerothApprox α f g x t 0 =
      f x + t / α + (1 - α * g x) / α ^ 2 * (Real.exp (-α * t) - 1) := by
  unfold telegrapherZerothApprox
  rfl

@[simp]
theorem telegrapherZerothApprox_1 (α : ℝ) (f g : ℝ → ℝ) (x t : ℝ) :
    telegrapherZerothApprox α f g x t 1 =
      1 / α - (1 - α * g x) / α * Real.exp (-α * t) := by
  unfold telegrapherZerothApprox
  rfl

private theorem integral_exp_neg_mul {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) = (1 - Real.exp (-α * t)) / α := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ α⁻¹ * Real.exp (-α * (t - r))) (Real.exp (-α * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun r ↦ -α * (t - r)) α s := by
      have hsub : HasDerivAt (fun r ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
      simpa using hsub.const_mul (-α)
    have h2 := (Real.hasDerivAt_exp (-α * (t - s))).comp s h1
    have h3 := h2.const_mul α⁻¹
    refine h3.congr_deriv ?_
    field_simp [hα]
  have hcont : Continuous (fun s ↦ Real.exp (-α * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero] at hftc
  rw [hftc]
  field_simp [hα]

private theorem integral_one_sub_exp_neg_div {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (1 - Real.exp (-α * (t - s))) / α =
      t / α + (Real.exp (-α * t) - 1) / α ^ 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s))) volume 0 t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  have heq : (fun s ↦ (1 - Real.exp (-α * (t - s))) / α) =
      fun s ↦ α⁻¹ * ((1 : ℝ) - Real.exp (-α * (t - s))) := by
    funext s
    ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, integral_exp_neg_mul hα t]
  field_simp [hα]
  ring

/-- Verification of Eq. `eq:zeroth-order`: for $\alpha \ne 0$, the zeroth BLUES iterate
`bluesIter (telegrapherCoeffMatrix α) R (telegrapherInit f g) telegrapherSource`
equals the closed-form formula `telegrapherZerothApprox α f g`. -/
theorem bluesIter_zero_telegrapher {α : ℝ} (hα : α ≠ 0)
    (R : (ℝ → ℝ → (Fin 2 → ℝ)) → ℝ → ℝ → (Fin 2 → ℝ))
    (f g : ℝ → ℝ) (x t : ℝ) :
    bluesIter (telegrapherCoeffMatrix α) R (telegrapherInit f g) telegrapherSource 0 x t =
      telegrapherZerothApprox α f g x t := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [bluesIter_zero]
    rw [bluesDuhamel_channel_decoupling (telegrapherCoeffMatrix α) (telegrapherInit f g)
      telegrapherSource x t 0 (fun _ j hj ↦ by fin_cases j <;> simp at hj ⊢) continuous_const]
    have hmul : (bluesKernel (telegrapherCoeffMatrix α) t *ᵥ telegrapherInit f g x) 0 =
        f x + ((1 - Real.exp (-α * t)) / α) * g x := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        bluesKernel_telegrapherCoeffMatrix_00 hα, bluesKernel_telegrapherCoeffMatrix_01 hα]
    have hint : (∫ s in (0 : ℝ)..t,
        bluesKernel (telegrapherCoeffMatrix α) (t - s) 0 (Fin.last 1) *
          telegrapherSource x s (Fin.last 1)) =
        t / α + (Real.exp (-α * t) - 1) / α ^ 2 := by
      have hcongr : (fun s ↦ bluesKernel (telegrapherCoeffMatrix α) (t - s) 0 (Fin.last 1) *
          telegrapherSource x s (Fin.last 1)) =
          fun s ↦ (1 - Real.exp (-α * (t - s))) / α := by
        funext s
        change bluesKernel (telegrapherCoeffMatrix α) (t - s) 0 1 * telegrapherSource x s 1 = _
        rw [bluesKernel_telegrapherCoeffMatrix_01 hα, telegrapherSource_apply_1, mul_one]
      rw [hcongr, integral_one_sub_exp_neg_div hα t]
    rw [hmul, hint, telegrapherZerothApprox_0]
    field_simp [hα]
    ring
  · rw [bluesIter_zero]
    rw [bluesDuhamel_channel_decoupling (telegrapherCoeffMatrix α) (telegrapherInit f g)
      telegrapherSource x t 1 (fun _ j hj ↦ by fin_cases j <;> simp at hj ⊢) continuous_const]
    have hmul : (bluesKernel (telegrapherCoeffMatrix α) t *ᵥ telegrapherInit f g x) 1 =
        Real.exp (-α * t) * g x := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        bluesKernel_telegrapherCoeffMatrix_10 hα, bluesKernel_telegrapherCoeffMatrix_11 hα]
    have hint : (∫ s in (0 : ℝ)..t,
        bluesKernel (telegrapherCoeffMatrix α) (t - s) 1 (Fin.last 1) *
          telegrapherSource x s (Fin.last 1)) =
        (1 - Real.exp (-α * t)) / α := by
      have hcongr : (fun s ↦ bluesKernel (telegrapherCoeffMatrix α) (t - s) 1 (Fin.last 1) *
          telegrapherSource x s (Fin.last 1)) =
          fun s ↦ Real.exp (-α * (t - s)) := by
        funext s
        change bluesKernel (telegrapherCoeffMatrix α) (t - s) 1 1 * telegrapherSource x s 1 = _
        rw [bluesKernel_telegrapherCoeffMatrix_11 hα, telegrapherSource_apply_1, mul_one]
      rw [hcongr, integral_exp_neg_mul hα t]
    rw [hmul, hint, telegrapherZerothApprox_1]
    field_simp [hα]
    ring

/-- The closed-form zeroth-order approximant `telegrapherZerothApprox α f g` satisfies the initial
conditions $(u^{(0)}(x,0), v^{(0)}(x,0)) = (f(x), g(x))$ and solves the linear part
$\mathcal{L}_t \mathbf{U}^{(0)} = (0, 1)^\top$ (for $\alpha \ne 0$). -/
theorem linearTimeOp_telegrapherZerothApprox {α : ℝ} (hα : α ≠ 0)
    (f g : ℝ → ℝ) (x t : ℝ) :
    telegrapherZerothApprox α f g x 0 = telegrapherInit f g x ∧
    linearTimeOp (telegrapherCoeffMatrix α) (telegrapherZerothApprox α f g) x t =
      telegrapherSource x t := by
  have heq : telegrapherZerothApprox α f g =
      bluesDuhamel (telegrapherCoeffMatrix α) (telegrapherInit f g) telegrapherSource := by
    funext y s
    simpa [bluesIter_zero] using
      (bluesIter_zero_telegrapher hα (telegrapherResidualOp 0) f g y s).symm
  rw [heq]
  exact ⟨bluesDuhamel_init _ _ _ x,
    linearTimeOp_bluesDuhamel _ _ _ x t continuous_const⟩

end

end Papers.arxiv_2205_08823
