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

public import Papers.arxiv_2205_07572.SphericalMean
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Dimensional Acoustics, Eymann–Roe Evolution, and Acoustic CFL

This module formalizes the 2D linear acoustic wave system, Eymann–Roe exact evolution formulas,
and acoustic CFL disc containment from Section 2.3 (`\label{sec:2_2}`, Acoustics) of Calhoun,
Chudzik, and Helzel (arXiv:2205.07572), building on `SphericalMean`.

## Main declarations

* `Papers.arxiv_2205_07572.IsAcousticSol2D`,
  `Papers.arxiv_2205_07572.isAcousticSol2D_vorticity_stationary`,
  `Papers.arxiv_2205_07572.isAcousticSol2D_pressure_waveEq`,
  `Papers.arxiv_2205_07572.isAcousticSol2D_vel_waveEq`,
  `Papers.arxiv_2205_07572.isAcousticSol2D_vel_waveEq_of_const_vorticity`
* `Papers.arxiv_2205_07572.eymannRoePressure`, `Papers.arxiv_2205_07572.eymannRoeVelX`,
  `Papers.arxiv_2205_07572.eymannRoeVelY`,
  `Papers.arxiv_2205_07572.eymannRoe_initial_values`,
  `Papers.arxiv_2205_07572.contDiff_eymannRoe`,
  `Papers.arxiv_2205_07572.isAcousticSol2D_eymannRoe`,
  `Papers.arxiv_2205_07572.eymannRoe_quadratic_witness`
* `Papers.arxiv_2205_07572.acousticCfl`, `Papers.arxiv_2205_07572.closedDisc2D`,
  `Papers.arxiv_2205_07572.disc_subset_two_cells_of_acousticCfl`,
  `Papers.arxiv_2205_07572.disc_subset_two_cells_horiz_of_acousticCfl`,
  `Papers.arxiv_2205_07572.disc_subset_four_cells_of_acousticCfl`

## Source correspondence

* `af_amr.tex`: Section 2.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07572

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

section AcousticSystem

/-- Classical solution predicate for the 2D linear acoustic equations
`\partial_t p + c (\partial_x u + \partial_y v) = 0`,
`\partial_t u + c \partial_x p = 0`, `\partial_t v + c \partial_y p = 0`. -/
def IsAcousticSol2D (c : ℝ) (p u v : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t,
    dt' p x y t + c * (dx' u x y t + dy' v x y t) = 0 ∧
      dt' u x y t + c * dx' p x y t = 0 ∧
      dt' v x y t + c * dy' p x y t = 0

theorem isAcousticSol2D_def (c : ℝ) (p u v : ℝ → ℝ → ℝ → ℝ) :
    IsAcousticSol2D c p u v ↔
      ∀ x y t,
        dt' p x y t + c * (dx' u x y t + dy' v x y t) = 0 ∧
          dt' u x y t + c * dx' p x y t = 0 ∧
          dt' v x y t + c * dy' p x y t = 0 :=
  Iff.rfl

/-- **Stationarity of vorticity**: for any $C^2$ solution $(p, u, v)$ of the 2D acoustic
equations, the vorticity $\omega = \partial_x v - \partial_y u$ satisfies
$\partial_t (\partial_x v - \partial_y u) = 0$. -/
theorem isAcousticSol2D_vorticity_stationary {c : ℝ} {p u v : ℝ → ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2))
    (hu : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2))
    (hv : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2))
    (hsol : IsAcousticSol2D c p u v) :
    ∀ x y t, dt' (fun x y t ↦ dx' v x y t - dy' u x y t) x y t = 0 := by
  intro x y t
  have h1u : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) := hu
  have h1v : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) := hv
  have hdxv : DifferentiableAt ℝ (fun s ↦ dx' v x y s) t :=
    differentiableAt_t_slice (contDiff_dx' h1v) x y t
  have hdyu : DifferentiableAt ℝ (fun s ↦ dy' u x y s) t :=
    differentiableAt_t_slice (contDiff_dy' h1u) x y t
  have hdt_v : (fun a b s ↦ dt' v a b s) = fun a b s ↦ -(c * dy' p a b s) := by
    ext a b s
    linarith [(hsol a b s).2.2]
  have hdt_u : (fun a b s ↦ dt' u a b s) = fun a b s ↦ -(c * dx' p a b s) := by
    ext a b s
    linarith [(hsol a b s).2.1]
  have hdx_dt_v : dx' (dt' v) x y t = -(c * dx' (dy' p) x y t) := by
    change deriv (fun s ↦ dt' v s y t) x = _
    simp_rw [hdt_v, deriv.fun_neg, deriv_const_mul_field]
    rfl
  have hdy_dt_u : dy' (dt' u) x y t = -(c * dy' (dx' p) x y t) := by
    change deriv (fun s ↦ dt' u x s t) y = _
    simp_rw [hdt_u, deriv.fun_neg, deriv_const_mul_field]
    rfl
  rw [dt'_def, deriv_fun_sub hdxv hdyu]
  change dt' (dx' v) x y t - dt' (dy' u) x y t = 0
  rw [dt'_dx'_eq_dx'_dt' hv x y t, dt'_dy'_eq_dy'_dt' hu x y t, hdx_dt_v, hdy_dt_u,
    dx'_dy'_eq_dy'_dx' hp x y t]
  ring

/-- **Second-order acoustic pressure wave equation**: for any $C^2$ solution $(p, u, v)$ of
`IsAcousticSol2D`, the pressure satisfies the homogeneous 2D wave equation
$\partial_{tt} p - c^2 \Delta p = 0$. -/
theorem isAcousticSol2D_pressure_waveEq {c : ℝ} {p u v : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2))
    (hv : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2))
    (hsol : IsAcousticSol2D c p u v) :
    ∀ x y t, dt' (dt' p) x y t - c ^ 2 * laplacian2D' p x y t = 0 := by
  intro x y t
  have h1u : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) := hu
  have h1v : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) := hv
  have hdt_p : (fun a b s ↦ dt' p a b s) =
      fun a b s ↦ -(c * (dx' u a b s + dy' v a b s)) := by
    ext a b s
    linarith [(hsol a b s).1]
  have hdt_u : (fun a b s ↦ dt' u a b s) = fun a b s ↦ -(c * dx' p a b s) := by
    ext a b s
    linarith [(hsol a b s).2.1]
  have hdt_v : (fun a b s ↦ dt' v a b s) = fun a b s ↦ -(c * dy' p a b s) := by
    ext a b s
    linarith [(hsol a b s).2.2]
  have hdxu_t : DifferentiableAt ℝ (fun s ↦ dx' u x y s) t :=
    differentiableAt_t_slice (contDiff_dx' h1u) x y t
  have hdyv_t : DifferentiableAt ℝ (fun s ↦ dy' v x y s) t :=
    differentiableAt_t_slice (contDiff_dy' h1v) x y t
  have hdx_dt_u : dx' (dt' u) x y t = -(c * dx' (dx' p) x y t) := by
    change deriv (fun s ↦ dt' u s y t) x = _
    simp_rw [hdt_u, deriv.fun_neg, deriv_const_mul_field]
    rfl
  have hdy_dt_v : dy' (dt' v) x y t = -(c * dy' (dy' p) x y t) := by
    change deriv (fun s ↦ dt' v x s t) y = _
    simp_rw [hdt_v, deriv.fun_neg, deriv_const_mul_field]
    rfl
  have hdt_dt_p : dt' (dt' p) x y t = -(c * (dt' (dx' u) x y t + dt' (dy' v) x y t)) := by
    change deriv (fun s ↦ dt' p x y s) t = _
    simp_rw [hdt_p, deriv.fun_neg, deriv_const_mul_field, deriv_fun_add hdxu_t hdyv_t]
    rfl
  rw [hdt_dt_p, dt'_dx'_eq_dx'_dt' hu x y t, dt'_dy'_eq_dy'_dt' hv x y t, hdx_dt_u, hdy_dt_v,
    laplacian2D'_def]
  ring

/-- **Second-order acoustic velocity wave system**: for any $C^2$ solution $(p, u, v)$ of
`IsAcousticSol2D`, the velocity satisfies
$\partial_{tt} \vec{u} - c^2 \Delta \vec{u} = c^2 \nabla \times (0, 0, \omega)^T$, whose
Cartesian components are $(c^2 \partial_y \omega, -c^2 \partial_x \omega)$ for
$\omega = \partial_x v - \partial_y u$. -/
theorem isAcousticSol2D_vel_waveEq {c : ℝ} {p u v : ℝ → ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2))
    (hu : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2))
    (hv : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2))
    (hsol : IsAcousticSol2D c p u v) :
    ∀ x y t,
      dt' (dt' u) x y t - c ^ 2 * laplacian2D' u x y t =
          c ^ 2 * dy' (vorticity2D' u v) x y t ∧
        dt' (dt' v) x y t - c ^ 2 * laplacian2D' v x y t =
          -(c ^ 2 * dx' (vorticity2D' u v) x y t) := by
  intro x y t
  have h1u : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) := hu
  have h1v : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) := hv
  have hdt_p : (fun a b s ↦ dt' p a b s) =
      fun a b s ↦ -(c * (dx' u a b s + dy' v a b s)) := by
    ext a b s
    linarith [(hsol a b s).1]
  have hdt_u : (fun a b s ↦ dt' u a b s) = fun a b s ↦ -(c * dx' p a b s) := by
    ext a b s
    linarith [(hsol a b s).2.1]
  have hdt_v : (fun a b s ↦ dt' v a b s) = fun a b s ↦ -(c * dy' p a b s) := by
    ext a b s
    linarith [(hsol a b s).2.2]
  have hdt_dt_u : dt' (dt' u) x y t = -(c * dt' (dx' p) x y t) := by
    change deriv (fun s ↦ dt' u x y s) t = _
    simp_rw [hdt_u, deriv.fun_neg, deriv_const_mul_field]
    rfl
  have hdt_dt_v : dt' (dt' v) x y t = -(c * dt' (dy' p) x y t) := by
    change deriv (fun s ↦ dt' v x y s) t = _
    simp_rw [hdt_v, deriv.fun_neg, deriv_const_mul_field]
    rfl
  have hdxu_x : DifferentiableAt ℝ (fun s ↦ dx' u s y t) x :=
    differentiableAt_x_slice (contDiff_dx' h1u) x y t
  have hdyv_x : DifferentiableAt ℝ (fun s ↦ dy' v s y t) x :=
    differentiableAt_x_slice (contDiff_dy' h1v) x y t
  have hdxu_y : DifferentiableAt ℝ (fun s ↦ dx' u x s t) y :=
    differentiableAt_y_slice (contDiff_dx' h1u) x y t
  have hdyv_y : DifferentiableAt ℝ (fun s ↦ dy' v x s t) y :=
    differentiableAt_y_slice (contDiff_dy' h1v) x y t
  have hdxv_x : DifferentiableAt ℝ (fun s ↦ dx' v s y t) x :=
    differentiableAt_x_slice (contDiff_dx' h1v) x y t
  have hdyu_x : DifferentiableAt ℝ (fun s ↦ dy' u s y t) x :=
    differentiableAt_x_slice (contDiff_dy' h1u) x y t
  have hdxv_y : DifferentiableAt ℝ (fun s ↦ dx' v x s t) y :=
    differentiableAt_y_slice (contDiff_dx' h1v) x y t
  have hdyu_y : DifferentiableAt ℝ (fun s ↦ dy' u x s t) y :=
    differentiableAt_y_slice (contDiff_dy' h1u) x y t
  have hdx_dt_p : dx' (dt' p) x y t = -(c * (dx' (dx' u) x y t + dx' (dy' v) x y t)) := by
    change deriv (fun s ↦ dt' p s y t) x = _
    simp_rw [hdt_p, deriv.fun_neg, deriv_const_mul_field, deriv_fun_add hdxu_x hdyv_x]
    rfl
  have hdy_dt_p : dy' (dt' p) x y t = -(c * (dy' (dx' u) x y t + dy' (dy' v) x y t)) := by
    change deriv (fun s ↦ dt' p x s t) y = _
    simp_rw [hdt_p, deriv.fun_neg, deriv_const_mul_field, deriv_fun_add hdxu_y hdyv_y]
    rfl
  have hdy_vor : dy' (vorticity2D' u v) x y t = dy' (dx' v) x y t - dy' (dy' u) x y t :=
    deriv_fun_sub hdxv_y hdyu_y
  have hdx_vor : dx' (vorticity2D' u v) x y t = dx' (dx' v) x y t - dx' (dy' u) x y t :=
    deriv_fun_sub hdxv_x hdyu_x
  constructor
  · rw [hdt_dt_u, dt'_dx'_eq_dx'_dt' hp x y t, hdx_dt_p, dx'_dy'_eq_dy'_dx' hv x y t,
      laplacian2D'_def, hdy_vor]
    ring
  · rw [hdt_dt_v, dt'_dy'_eq_dy'_dt' hp x y t, hdy_dt_p, ← dx'_dy'_eq_dy'_dx' hu x y t,
      laplacian2D'_def, hdx_vor]
    ring

/-- **Homogeneous velocity wave equations under constant vorticity**: if the vorticity
$\omega = \partial_x v - \partial_y u$ is spatially constant, then both velocity components $u$
and $v$ satisfy $\partial_{tt} u - c^2 \Delta u = 0$ and $\partial_{tt} v - c^2 \Delta v = 0$. -/
theorem isAcousticSol2D_vel_waveEq_of_const_vorticity {c : ℝ} {p u v : ℝ → ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2))
    (hu : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2))
    (hv : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2))
    (hsol : IsAcousticSol2D c p u v) (ω₀ : ℝ)
    (hω : ∀ x y t, vorticity2D' u v x y t = ω₀) :
    ∀ x y t,
      dt' (dt' u) x y t - c ^ 2 * laplacian2D' u x y t = 0 ∧
        dt' (dt' v) x y t - c ^ 2 * laplacian2D' v x y t = 0 := by
  intro x y t
  obtain ⟨hu_eq, hv_eq⟩ := isAcousticSol2D_vel_waveEq hp hu hv hsol x y t
  have hdy : dy' (vorticity2D' u v) x y t = 0 := by
    change deriv (fun s ↦ vorticity2D' u v x s t) y = 0
    simp_rw [hω, deriv_const]
  have hdx : dx' (vorticity2D' u v) x y t = 0 := by
    change deriv (fun s ↦ vorticity2D' u v s y t) x = 0
    simp_rw [hω, deriv_const]
  rw [hdy, mul_zero] at hu_eq
  rw [hdx, mul_zero, neg_zero] at hv_eq
  exact ⟨hu_eq, hv_eq⟩

end AcousticSystem

section EymannRoe

/-- Eymann–Roe exact evolution formula for the acoustic pressure:
$P(x, y, t) = M_{ct}\{p_0\}(x, y) + c t (\partial_R M_{ct}\{p_0\}(x, y) -
M_{ct}\{\nabla \cdot \vec{u}_0\}(x, y))$. -/
noncomputable def eymannRoePressure (c : ℝ) (p₀ u₀ v₀ : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  sphericalMean2DAng p₀ (c * t) x y +
    c * t *
      (deriv (fun r ↦ sphericalMean2DAng p₀ r x y) (c * t) -
        sphericalMean2DAng (div2D u₀ v₀) (c * t) x y)

/-- Eymann–Roe exact evolution formula for the $x$-velocity:
$U(x, y, t) = M_{ct}\{u_0\}(x, y) + c t (\partial_R M_{ct}\{u_0\}(x, y) -
M_{ct}\{\partial_x p_0\}(x, y))$. -/
noncomputable def eymannRoeVelX (c : ℝ) (p₀ u₀ : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  sphericalMean2DAng u₀ (c * t) x y +
    c * t *
      (deriv (fun r ↦ sphericalMean2DAng u₀ r x y) (c * t) -
        sphericalMean2DAng (dx2 p₀) (c * t) x y)

/-- Eymann–Roe exact evolution formula for the $y$-velocity:
$V(x, y, t) = M_{ct}\{v_0\}(x, y) + c t (\partial_R M_{ct}\{v_0\}(x, y) -
M_{ct}\{\partial_y p_0\}(x, y))$. -/
noncomputable def eymannRoeVelY (c : ℝ) (p₀ v₀ : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  sphericalMean2DAng v₀ (c * t) x y +
    c * t *
      (deriv (fun r ↦ sphericalMean2DAng v₀ r x y) (c * t) -
        sphericalMean2DAng (dy2 p₀) (c * t) x y)

theorem eymannRoePressure_def (c : ℝ) (p₀ u₀ v₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    eymannRoePressure c p₀ u₀ v₀ x y t =
      sphericalMean2DAng p₀ (c * t) x y +
        c * t *
          (deriv (fun r ↦ sphericalMean2DAng p₀ r x y) (c * t) -
            sphericalMean2DAng (div2D u₀ v₀) (c * t) x y) := rfl

theorem eymannRoeVelX_def (c : ℝ) (p₀ u₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    eymannRoeVelX c p₀ u₀ x y t =
      sphericalMean2DAng u₀ (c * t) x y +
        c * t *
          (deriv (fun r ↦ sphericalMean2DAng u₀ r x y) (c * t) -
            sphericalMean2DAng (dx2 p₀) (c * t) x y) := rfl

theorem eymannRoeVelY_def (c : ℝ) (p₀ v₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    eymannRoeVelY c p₀ v₀ x y t =
      sphericalMean2DAng v₀ (c * t) x y +
        c * t *
          (deriv (fun r ↦ sphericalMean2DAng v₀ r x y) (c * t) -
            sphericalMean2DAng (dy2 p₀) (c * t) x y) := rfl

/-- At `t = 0`, the Eymann–Roe evolution formulas recover the initial values `(p₀, u₀, v₀)`. -/
theorem eymannRoe_initial_values (c : ℝ) (p₀ u₀ v₀ : ℝ → ℝ → ℝ) (x y : ℝ) :
    eymannRoePressure c p₀ u₀ v₀ x y 0 = p₀ x y ∧
      eymannRoeVelX c p₀ u₀ x y 0 = u₀ x y ∧
      eymannRoeVelY c p₀ v₀ x y 0 = v₀ x y := by
  simp [eymannRoePressure, eymannRoeVelX, eymannRoeVelY]

private lemma deriv_sphericalMean2D_eq_ang {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    deriv (fun r ↦ sphericalMean2D f r x y) R =
      deriv (fun r ↦ sphericalMean2DAng f r x y) R := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hR] with r hr
  exact sphericalMean2D_eq_sphericalMean2DAng hf hr x y

/-- For `c * t > 0` and $C^1$ initial data, `eymannRoePressure`, `eymannRoeVelX`, and
`eymannRoeVelY` agree with the singular disc spherical mean formula `sphericalMean2D`. -/
theorem eymannRoe_eq_sphericalMean2D {c : ℝ} {p₀ u₀ v₀ : ℝ → ℝ → ℝ}
    (hp₀ : ContDiff ℝ 1 (Function.uncurry p₀))
    (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀))
    (hv₀ : ContDiff ℝ 1 (Function.uncurry v₀))
    {x y t : ℝ} (hct : 0 < c * t) :
    eymannRoePressure c p₀ u₀ v₀ x y t =
        sphericalMean2D p₀ (c * t) x y +
          c * t *
            (deriv (fun r ↦ sphericalMean2D p₀ r x y) (c * t) -
              sphericalMean2D (div2D u₀ v₀) (c * t) x y) ∧
      eymannRoeVelX c p₀ u₀ x y t =
        sphericalMean2D u₀ (c * t) x y +
          c * t *
            (deriv (fun r ↦ sphericalMean2D u₀ r x y) (c * t) -
              sphericalMean2D (dx2 p₀) (c * t) x y) ∧
      eymannRoeVelY c p₀ v₀ x y t =
        sphericalMean2D v₀ (c * t) x y +
          c * t *
            (deriv (fun r ↦ sphericalMean2D v₀ r x y) (c * t) -
              sphericalMean2D (dy2 p₀) (c * t) x y) := by
  have hp1 : ContDiff ℝ (0 + 1 : ℕ∞) (Function.uncurry p₀) := hp₀
  have hu1 : ContDiff ℝ (0 + 1 : ℕ∞) (Function.uncurry u₀) := hu₀
  have hv1 : ContDiff ℝ (0 + 1 : ℕ∞) (Function.uncurry v₀) := hv₀
  have hdiv_c : Continuous (Function.uncurry (div2D u₀ v₀)) :=
    (contDiff_div2D hu1 hv1).continuous
  have hdx_c : Continuous (Function.uncurry (dx2 p₀)) := (contDiff_dx2 hp1).continuous
  have hdy_c : Continuous (Function.uncurry (dy2 p₀)) := (contDiff_dy2 hp1).continuous
  refine ⟨?_, ?_, ?_⟩
  · rw [eymannRoePressure_def, sphericalMean2D_eq_sphericalMean2DAng hp₀.continuous hct,
      deriv_sphericalMean2D_eq_ang hp₀.continuous hct,
      sphericalMean2D_eq_sphericalMean2DAng hdiv_c hct]
  · rw [eymannRoeVelX_def, sphericalMean2D_eq_sphericalMean2DAng hu₀.continuous hct,
      deriv_sphericalMean2D_eq_ang hu₀.continuous hct,
      sphericalMean2D_eq_sphericalMean2DAng hdx_c hct]
  · rw [eymannRoeVelY_def, sphericalMean2D_eq_sphericalMean2DAng hv₀.continuous hct,
      deriv_sphericalMean2D_eq_ang hv₀.continuous hct,
      sphericalMean2D_eq_sphericalMean2DAng hdy_c hct]

/-- Smoothness preservation for the Eymann–Roe evolution formulas: if `(p₀, u₀, v₀)` are
`C^(n + 1)`, then `eymannRoePressure`, `eymannRoeVelX`, and `eymannRoeVelY` are `C^n`. In
particular, `C^3` initial data produce `C^2` solutions. -/
theorem contDiff_eymannRoe {n : ℕ∞} {c : ℝ} {p₀ u₀ v₀ : ℝ → ℝ → ℝ}
    (hp₀ : ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry p₀))
    (hu₀ : ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry u₀))
    (hv₀ : ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry v₀)) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ eymannRoePressure c p₀ u₀ v₀ q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ eymannRoeVelX c p₀ u₀ q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ eymannRoeVelY c p₀ v₀ q.1 q.2.1 q.2.2) := by
  have hradial_cd : ∀ {f : ℝ → ℝ → ℝ}, ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry f) →
      ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦
        deriv (fun r ↦ sphericalMean2DAng f r q.2.1 q.2.2) q.1) := by
    intro f hf
    have hM : ContDiff ℝ (n + 1 : ℕ∞)
        (fun q : ℝ × ℝ × ℝ ↦ sphericalMean2DAng f q.1 q.2.1 q.2.2) :=
      contDiff_sphericalMean2DAng hf
    have hfun : (fun q : ℝ × ℝ × ℝ ↦ deriv (fun r ↦ sphericalMean2DAng f r q.2.1 q.2.2) q.1) =
        fun q : ℝ × ℝ × ℝ ↦
          fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ sphericalMean2DAng f p.1 p.2.1 p.2.2) q (1, 0, 0) := by
      ext q
      have hM1 : DifferentiableAt ℝ
          (fun p : ℝ × ℝ × ℝ ↦ sphericalMean2DAng f p.1 p.2.1 p.2.2) q :=
        (hM.differentiable (by simp)) q
      have hslice : HasDerivAt (fun r ↦ sphericalMean2DAng f r q.2.1 q.2.2)
          (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ sphericalMean2DAng f p.1 p.2.1 p.2.2)
            q (1, 0, 0)) q.1 := by
        have hpair : HasDerivAt (fun r : ℝ ↦ (r, q.2.1, q.2.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) q.1 :=
          (hasDerivAt_id q.1).prodMk ((hasDerivAt_const q.1 q.2.1).prodMk
            (hasDerivAt_const q.1 q.2.2))
        simpa [Function.comp_def] using hM1.hasFDerivAt.comp_hasDerivAt q.1 hpair
      exact hslice.deriv
    rw [hfun]
    exact (hM.fderiv_right (by norm_cast)).clm_apply contDiff_const
  have hct : ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ (c * q.2.2, q.1, q.2.1)) :=
    (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hM_comp : ∀ {g : ℝ → ℝ → ℝ}, ContDiff ℝ n (Function.uncurry g) →
      ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ sphericalMean2DAng g (c * q.2.2) q.1 q.2.1) := by
    intro g hg
    exact (contDiff_sphericalMean2DAng hg).comp hct
  have hR_comp : ∀ {f : ℝ → ℝ → ℝ}, ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry f) →
      ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦
        deriv (fun r ↦ sphericalMean2DAng f r q.1 q.2.1) (c * q.2.2)) := by
    intro f hf
    exact (hradial_cd hf).comp hct
  have hct_mul : ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ c * q.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast le_self_add (a := n) (b := (1 : ℕ∞))
  refine ⟨?_, ?_, ?_⟩
  · exact (hM_comp (hp₀.of_le hle)).add
      (hct_mul.mul ((hR_comp hp₀).sub (hM_comp (contDiff_div2D hu₀ hv₀))))
  · exact (hM_comp (hu₀.of_le hle)).add
      (hct_mul.mul ((hR_comp hu₀).sub (hM_comp (contDiff_dx2 hp₀))))
  · exact (hM_comp (hv₀.of_le hle)).add
      (hct_mul.mul ((hR_comp hv₀).sub (hM_comp (contDiff_dy2 hp₀))))

/-- **Exact Eymann–Roe acoustic solution theorem**: for $C^2$ (hence also $C^3$) initial data
`(p₀, u₀, v₀)` with spatially constant vorticity `∀ x y, vorticity2D u₀ v₀ x y = ω₀`, the
Eymann–Roe evolution formulas `(eymannRoePressure, eymannRoeVelX, eymannRoeVelY)` define an
exact classical solution of `IsAcousticSol2D c`. -/
theorem isAcousticSol2D_eymannRoe (c : ℝ) {p₀ u₀ v₀ : ℝ → ℝ → ℝ}
    (hp₀ : ContDiff ℝ 2 (Function.uncurry p₀))
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀))
    (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀))
    (ω₀ : ℝ) (hω : ∀ x y, vorticity2D u₀ v₀ x y = ω₀) :
    IsAcousticSol2D c (eymannRoePressure c p₀ u₀ v₀) (eymannRoeVelX c p₀ u₀)
      (eymannRoeVelY c p₀ v₀) := by
  have hp1 : ContDiff ℝ 1 (Function.uncurry p₀) := hp₀.of_le one_le_two
  have hu1 : ContDiff ℝ 1 (Function.uncurry u₀) := hu₀.of_le one_le_two
  have hv1 : ContDiff ℝ 1 (Function.uncurry v₀) := hv₀.of_le one_le_two
  have hp2 : ContDiff ℝ (1 + 1 : ℕ∞) (Function.uncurry p₀) := hp₀
  have hu2 : ContDiff ℝ (1 + 1 : ℕ∞) (Function.uncurry u₀) := hu₀
  have hv2 : ContDiff ℝ (1 + 1 : ℕ∞) (Function.uncurry v₀) := hv₀
  have hdiv1 : ContDiff ℝ 1 (Function.uncurry (div2D u₀ v₀)) := contDiff_div2D hu2 hv2
  have hdxp1 : ContDiff ℝ 1 (Function.uncurry (dx2 p₀)) := contDiff_dx2 hp2
  have hdyp1 : ContDiff ℝ 1 (Function.uncurry (dy2 p₀)) := contDiff_dy2 hp2
  have hdxu1 : ContDiff ℝ 1 (Function.uncurry (dx2 u₀)) := contDiff_dx2 hu2
  have hdyv1 : ContDiff ℝ 1 (Function.uncurry (dy2 v₀)) := contDiff_dy2 hv2
  have hdxv1 : ContDiff ℝ 1 (Function.uncurry (dx2 v₀)) := contDiff_dx2 hv2
  have hdyu1 : ContDiff ℝ 1 (Function.uncurry (dy2 u₀)) := contDiff_dy2 hu2
  have hP_eq : ∀ x y t, eymannRoePressure c p₀ u₀ v₀ x y t =
      deriv (fun s ↦ s * sphericalMean2DAng p₀ s x y) (c * t) -
        (c * t) * sphericalMean2DAng (div2D u₀ v₀) (c * t) x y := by
    intro x y t
    have hd := (hasDerivAt_id (c * t)).fun_mul (hasDerivAt_sphericalMean2DAng_R hp1 (c * t) x y)
    have hmul_d : deriv (fun s ↦ s * sphericalMean2DAng p₀ s x y) (c * t) =
        sphericalMean2DAng p₀ (c * t) x y +
          (c * t) * deriv (fun s ↦ sphericalMean2DAng p₀ s x y) (c * t) := by
      simpa [deriv_sphericalMean2DAng_R hp1] using hd.deriv
    rw [eymannRoePressure_def, hmul_d]
    ring
  have hU_eq : ∀ x y t, eymannRoeVelX c p₀ u₀ x y t =
      deriv (fun s ↦ s * sphericalMean2DAng u₀ s x y) (c * t) -
        (c * t) * sphericalMean2DAng (dx2 p₀) (c * t) x y := by
    intro x y t
    have hd := (hasDerivAt_id (c * t)).fun_mul (hasDerivAt_sphericalMean2DAng_R hu1 (c * t) x y)
    have hmul_d : deriv (fun s ↦ s * sphericalMean2DAng u₀ s x y) (c * t) =
        sphericalMean2DAng u₀ (c * t) x y +
          (c * t) * deriv (fun s ↦ sphericalMean2DAng u₀ s x y) (c * t) := by
      simpa [deriv_sphericalMean2DAng_R hu1] using hd.deriv
    rw [eymannRoeVelX_def, hmul_d]
    ring
  have hV_eq : ∀ x y t, eymannRoeVelY c p₀ v₀ x y t =
      deriv (fun s ↦ s * sphericalMean2DAng v₀ s x y) (c * t) -
        (c * t) * sphericalMean2DAng (dy2 p₀) (c * t) x y := by
    intro x y t
    have hd := (hasDerivAt_id (c * t)).fun_mul (hasDerivAt_sphericalMean2DAng_R hv1 (c * t) x y)
    have hmul_d : deriv (fun s ↦ s * sphericalMean2DAng v₀ s x y) (c * t) =
        sphericalMean2DAng v₀ (c * t) x y +
          (c * t) * deriv (fun s ↦ sphericalMean2DAng v₀ s x y) (c * t) := by
      simpa [deriv_sphericalMean2DAng_R hv1] using hd.deriv
    rw [eymannRoeVelY_def, hmul_d]
    ring
  have hdt_gen : ∀ {f g : ℝ → ℝ → ℝ},
      ContDiff ℝ 2 (Function.uncurry f) → ContDiff ℝ 1 (Function.uncurry g) →
      ∀ x y t,
        deriv (fun s ↦ deriv (fun r ↦ r * sphericalMean2DAng f r x y) (c * s) -
          (c * s) * sphericalMean2DAng g (c * s) x y) t =
        c * ((c * t) * sphericalMean2DAng (laplacian2D f) (c * t) x y -
          (sphericalMean2DAng g (c * t) x y +
            (c * t) * sphericalMean2DRadialDeriv g (c * t) x y)) := by
    intro f g hf hg x y t
    have hct : HasDerivAt (fun s ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hd1 : HasDerivAt
        (fun s ↦ deriv (fun r ↦ r * sphericalMean2DAng f r x y) (c * s))
        (((c * t) * sphericalMean2DAng (laplacian2D f) (c * t) x y) * c) t :=
      (hasDerivAt_deriv_mul_sphericalMean2DAng hf (c * t) x y).comp t hct
    have hd2 : HasDerivAt (fun s ↦ (c * s) * sphericalMean2DAng g (c * s) x y)
        (c * sphericalMean2DAng g (c * t) x y +
          (c * t) * (sphericalMean2DRadialDeriv g (c * t) x y * c)) t := by
      have hM : HasDerivAt (fun s ↦ sphericalMean2DAng g (c * s) x y)
          (sphericalMean2DRadialDeriv g (c * t) x y * c) t :=
        (hasDerivAt_sphericalMean2DAng_R hg (c * t) x y).comp t hct
      exact hct.fun_mul hM
    have hdiff := hd1.fun_sub hd2
    rw [hdiff.deriv]
    ring
  have hP_x : ∀ x y t,
      dx' (eymannRoePressure c p₀ u₀ v₀) x y t =
        sphericalMean2DAng (dx2 p₀) (c * t) x y +
          (c * t) * (sphericalMean2DRadialDeriv (dx2 p₀) (c * t) x y -
            sphericalMean2DAng (dx2 (div2D u₀ v₀)) (c * t) x y) := by
    intro x y t
    have heq : (fun s ↦ eymannRoePressure c p₀ u₀ v₀ s y t) =
        fun s ↦ sphericalMean2DAng p₀ (c * t) s y +
          (c * t) * (sphericalMean2DRadialDeriv p₀ (c * t) s y -
            sphericalMean2DAng (div2D u₀ v₀) (c * t) s y) := by
      ext s
      rw [eymannRoePressure_def, deriv_sphericalMean2DAng_R hp1]
    have hd := (hasDerivAt_sphericalMean2DAng_x hp1 (c * t) x y).fun_add
      (((hasDerivAt_sphericalMean2DRadialDeriv_x hp₀ (c * t) x y).fun_sub
        (hasDerivAt_sphericalMean2DAng_x hdiv1 (c * t) x y)).const_mul (c * t))
    rw [dx'_def, heq, hd.deriv]
  have hP_y : ∀ x y t,
      dy' (eymannRoePressure c p₀ u₀ v₀) x y t =
        sphericalMean2DAng (dy2 p₀) (c * t) x y +
          (c * t) * (sphericalMean2DRadialDeriv (dy2 p₀) (c * t) x y -
            sphericalMean2DAng (dy2 (div2D u₀ v₀)) (c * t) x y) := by
    intro x y t
    have heq : (fun s ↦ eymannRoePressure c p₀ u₀ v₀ x s t) =
        fun s ↦ sphericalMean2DAng p₀ (c * t) x s +
          (c * t) * (sphericalMean2DRadialDeriv p₀ (c * t) x s -
            sphericalMean2DAng (div2D u₀ v₀) (c * t) x s) := by
      ext s
      rw [eymannRoePressure_def, deriv_sphericalMean2DAng_R hp1]
    have hd := (hasDerivAt_sphericalMean2DAng_y hp1 (c * t) x y).fun_add
      (((hasDerivAt_sphericalMean2DRadialDeriv_y hp₀ (c * t) x y).fun_sub
        (hasDerivAt_sphericalMean2DAng_y hdiv1 (c * t) x y)).const_mul (c * t))
    rw [dy'_def, heq, hd.deriv]
  have hU_x : ∀ x y t,
      dx' (eymannRoeVelX c p₀ u₀) x y t =
        sphericalMean2DAng (dx2 u₀) (c * t) x y +
          (c * t) * (sphericalMean2DRadialDeriv (dx2 u₀) (c * t) x y -
            sphericalMean2DAng (dx2 (dx2 p₀)) (c * t) x y) := by
    intro x y t
    have heq : (fun s ↦ eymannRoeVelX c p₀ u₀ s y t) =
        fun s ↦ sphericalMean2DAng u₀ (c * t) s y +
          (c * t) * (sphericalMean2DRadialDeriv u₀ (c * t) s y -
            sphericalMean2DAng (dx2 p₀) (c * t) s y) := by
      ext s
      rw [eymannRoeVelX_def, deriv_sphericalMean2DAng_R hu1]
    have hd := (hasDerivAt_sphericalMean2DAng_x hu1 (c * t) x y).fun_add
      (((hasDerivAt_sphericalMean2DRadialDeriv_x hu₀ (c * t) x y).fun_sub
        (hasDerivAt_sphericalMean2DAng_x hdxp1 (c * t) x y)).const_mul (c * t))
    rw [dx'_def, heq, hd.deriv]
  have hV_y : ∀ x y t,
      dy' (eymannRoeVelY c p₀ v₀) x y t =
        sphericalMean2DAng (dy2 v₀) (c * t) x y +
          (c * t) * (sphericalMean2DRadialDeriv (dy2 v₀) (c * t) x y -
            sphericalMean2DAng (dy2 (dy2 p₀)) (c * t) x y) := by
    intro x y t
    have heq : (fun s ↦ eymannRoeVelY c p₀ v₀ x s t) =
        fun s ↦ sphericalMean2DAng v₀ (c * t) x s +
          (c * t) * (sphericalMean2DRadialDeriv v₀ (c * t) x s -
            sphericalMean2DAng (dy2 p₀) (c * t) x s) := by
      ext s
      rw [eymannRoeVelY_def, deriv_sphericalMean2DAng_R hv1]
    have hd := (hasDerivAt_sphericalMean2DAng_y hv1 (c * t) x y).fun_add
      (((hasDerivAt_sphericalMean2DRadialDeriv_y hv₀ (c * t) x y).fun_sub
        (hasDerivAt_sphericalMean2DAng_y hdyp1 (c * t) x y)).const_mul (c * t))
    rw [dy'_def, heq, hd.deriv]
  intro x y t
  refine ⟨?_, ?_, ?_⟩
  · have hPt : dt' (eymannRoePressure c p₀ u₀ v₀) x y t =
        c * ((c * t) * sphericalMean2DAng (laplacian2D p₀) (c * t) x y -
          (sphericalMean2DAng (div2D u₀ v₀) (c * t) x y +
            (c * t) * sphericalMean2DRadialDeriv (div2D u₀ v₀) (c * t) x y)) := by
      have heq : (fun s ↦ eymannRoePressure c p₀ u₀ v₀ x y s) =
          fun s ↦ deriv (fun r ↦ r * sphericalMean2DAng p₀ r x y) (c * s) -
            (c * s) * sphericalMean2DAng (div2D u₀ v₀) (c * s) x y :=
        funext fun s ↦ hP_eq x y s
      rw [dt'_def, heq, hdt_gen hp₀ hdiv1 x y t]
    have hsum_mean_div :
        sphericalMean2DAng (dx2 u₀) (c * t) x y + sphericalMean2DAng (dy2 v₀) (c * t) x y =
          sphericalMean2DAng (div2D u₀ v₀) (c * t) x y := by
      rw [← sphericalMean2DAng_add hdxu1.continuous hdyv1.continuous]
      rfl
    have hsum_mean_lap :
        sphericalMean2DAng (dx2 (dx2 p₀)) (c * t) x y +
          sphericalMean2DAng (dy2 (dy2 p₀)) (c * t) x y =
          sphericalMean2DAng (laplacian2D p₀) (c * t) x y := by
      rw [← sphericalMean2DAng_add (contDiff_dx2 (n := 0) hdxp1).continuous
        (contDiff_dy2 (n := 0) hdyp1).continuous]
      rfl
    have hsum_rderiv :
        sphericalMean2DRadialDeriv (dx2 u₀) (c * t) x y +
          sphericalMean2DRadialDeriv (dy2 v₀) (c * t) x y =
          sphericalMean2DRadialDeriv (div2D u₀ v₀) (c * t) x y := by
      rw [← deriv_sphericalMean2DAng_R hdxu1, ← deriv_sphericalMean2DAng_R hdyv1,
        ← deriv_sphericalMean2DAng_R hdiv1]
      have hsum_ang : (fun r ↦ sphericalMean2DAng (div2D u₀ v₀) r x y) =
          fun r ↦ sphericalMean2DAng (dx2 u₀) r x y + sphericalMean2DAng (dy2 v₀) r x y := by
        ext r
        exact sphericalMean2DAng_add hdxu1.continuous hdyv1.continuous r x y
      rw [hsum_ang, deriv_fun_add
        (hasDerivAt_sphericalMean2DAng_R hdxu1 (c * t) x y).differentiableAt
        (hasDerivAt_sphericalMean2DAng_R hdyv1 (c * t) x y).differentiableAt]
    rw [hPt, hU_x, hV_y]
    linear_combination
      c * (hsum_mean_div + (c * t) * hsum_rderiv - (c * t) * hsum_mean_lap)
  · have hUt : dt' (eymannRoeVelX c p₀ u₀) x y t =
        c * ((c * t) * sphericalMean2DAng (laplacian2D u₀) (c * t) x y -
          (sphericalMean2DAng (dx2 p₀) (c * t) x y +
            (c * t) * sphericalMean2DRadialDeriv (dx2 p₀) (c * t) x y)) := by
      have heq : (fun s ↦ eymannRoeVelX c p₀ u₀ x y s) =
          fun s ↦ deriv (fun r ↦ r * sphericalMean2DAng u₀ r x y) (c * s) -
            (c * s) * sphericalMean2DAng (dx2 p₀) (c * s) x y :=
        funext fun s ↦ hU_eq x y s
      rw [dt'_def, heq, hdt_gen hu₀ hdxp1 x y t]
    have hlap_eq : laplacian2D u₀ = dx2 (div2D u₀ v₀) := by
      ext a b
      have hdy_vor : dy2 (vorticity2D u₀ v₀) a b = 0 := by
        change deriv (fun s ↦ vorticity2D u₀ v₀ a s) b = 0
        simp_rw [hω, deriv_const]
      have hdy_vor_exp : dy2 (vorticity2D u₀ v₀) a b =
          dy2 (dx2 v₀) a b - dy2 (dy2 u₀) a b := by
        change deriv (fun s ↦ dx2 v₀ a s - dy2 u₀ a s) b = _
        exact deriv_fun_sub
          (hasDerivAt_dy2 ((hdxv1.differentiable one_ne_zero) (a, b))).differentiableAt
          (hasDerivAt_dy2 ((hdyu1.differentiable one_ne_zero) (a, b))).differentiableAt
      have hdx_div_exp : dx2 (div2D u₀ v₀) a b = dx2 (dx2 u₀) a b + dx2 (dy2 v₀) a b := by
        change deriv (fun s ↦ dx2 u₀ s b + dy2 v₀ s b) a = _
        exact deriv_fun_add
          (hasDerivAt_dx2 ((hdxu1.differentiable one_ne_zero) (a, b))).differentiableAt
          (hasDerivAt_dx2 ((hdyv1.differentiable one_ne_zero) (a, b))).differentiableAt
      rw [laplacian2D_def, hdx_div_exp, ← dx2_def, ← dy2_def]
      have hsch : dx2 (dy2 v₀) a b = dy2 (dx2 v₀) a b := dx2_dy2_eq_dy2_dx2 hv₀ a b
      linarith
    rw [hUt, hP_x, hlap_eq]
    ring
  · have hVt : dt' (eymannRoeVelY c p₀ v₀) x y t =
        c * ((c * t) * sphericalMean2DAng (laplacian2D v₀) (c * t) x y -
          (sphericalMean2DAng (dy2 p₀) (c * t) x y +
            (c * t) * sphericalMean2DRadialDeriv (dy2 p₀) (c * t) x y)) := by
      have heq : (fun s ↦ eymannRoeVelY c p₀ v₀ x y s) =
          fun s ↦ deriv (fun r ↦ r * sphericalMean2DAng v₀ r x y) (c * s) -
            (c * s) * sphericalMean2DAng (dy2 p₀) (c * s) x y :=
        funext fun s ↦ hV_eq x y s
      rw [dt'_def, heq, hdt_gen hv₀ hdyp1 x y t]
    have hlap_eq : laplacian2D v₀ = dy2 (div2D u₀ v₀) := by
      ext a b
      have hdx_vor : dx2 (vorticity2D u₀ v₀) a b = 0 := by
        change deriv (fun s ↦ vorticity2D u₀ v₀ s b) a = 0
        simp_rw [hω, deriv_const]
      have hdx_vor_exp : dx2 (vorticity2D u₀ v₀) a b =
          dx2 (dx2 v₀) a b - dx2 (dy2 u₀) a b := by
        change deriv (fun s ↦ dx2 v₀ s b - dy2 u₀ s b) a = _
        exact deriv_fun_sub
          (hasDerivAt_dx2 ((hdxv1.differentiable one_ne_zero) (a, b))).differentiableAt
          (hasDerivAt_dx2 ((hdyu1.differentiable one_ne_zero) (a, b))).differentiableAt
      have hdy_div_exp : dy2 (div2D u₀ v₀) a b = dy2 (dx2 u₀) a b + dy2 (dy2 v₀) a b := by
        change deriv (fun s ↦ dx2 u₀ a s + dy2 v₀ a s) b = _
        exact deriv_fun_add
          (hasDerivAt_dy2 ((hdxu1.differentiable one_ne_zero) (a, b))).differentiableAt
          (hasDerivAt_dy2 ((hdyv1.differentiable one_ne_zero) (a, b))).differentiableAt
      rw [laplacian2D_def, hdy_div_exp, ← dx2_def, ← dy2_def]
      have hsch : dx2 (dy2 u₀) a b = dy2 (dx2 u₀) a b := dx2_dy2_eq_dy2_dx2 hu₀ a b
      linarith
    rw [hVt, hP_y, hlap_eq]
    ring

/-- Explicit quadratic polynomial non-vacuity witness for the Eymann–Roe evolution formulas and
`IsAcousticSol2D`: starting from `(p₀(x, y) = x² + y², u₀ = 0, v₀ = 0)`, the Eymann–Roe formulas
reproduce `P(x, y, t) = x² + y² + 2(ct)²`, `U(x, y, t) = -2cxt`, `V(x, y, t) = -2cyt` and
satisfy `IsAcousticSol2D c P U V`. -/
theorem eymannRoe_quadratic_witness (c : ℝ) :
    let p₀ : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 + y ^ 2
    let u₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let v₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsAcousticSol2D c (eymannRoePressure c p₀ u₀ v₀) (eymannRoeVelX c p₀ u₀)
        (eymannRoeVelY c p₀ v₀) ∧
      (∀ x y t, eymannRoePressure c p₀ u₀ v₀ x y t = x ^ 2 + y ^ 2 + 2 * (c * t) ^ 2) ∧
      (∀ x y t, eymannRoeVelX c p₀ u₀ x y t = -(2 * c * x * t)) ∧
      (∀ x y t, eymannRoeVelY c p₀ v₀ x y t = -(2 * c * y * t)) := by
  intro p₀ u₀ v₀
  have hp₀ : ContDiff ℝ 2 (Function.uncurry p₀) := by
    have hfun : Function.uncurry p₀ = fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 := rfl
    rw [hfun]
    exact (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hu₀ : ContDiff ℝ 2 (Function.uncurry u₀) := contDiff_const
  have hv₀ : ContDiff ℝ 2 (Function.uncurry v₀) := contDiff_const
  have hω : ∀ x y, vorticity2D u₀ v₀ x y = 0 := by
    intro x y
    simp [vorticity2D_def, dx2_def, dy2_def, u₀, v₀]
  have hsol := isAcousticSol2D_eymannRoe c hp₀ hu₀ hv₀ 0 hω
  have hcos : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by rw [integral_cos]; simp
  have hsin : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ = 0 := by rw [integral_sin]; simp
  have hsin_pi2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by rw [integral_sin]; simp
  have hsin3_pi2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 3 = 2 / 3 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := Real.pi / 2)
      (f := fun θ ↦ -Real.cos θ + Real.cos θ ^ 3 / 3)
      (f' := fun θ ↦ Real.sin θ ^ 3)
      (fun θ _ ↦ by
        have hd1 := (Real.hasDerivAt_cos θ).neg
        have hd2 := ((Real.hasDerivAt_cos θ).pow 3).div_const 3
        refine (hd1.fun_add hd2).congr_deriv ?_
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        linear_combination -(Real.sin θ) * hcs)
      ((Real.continuous_sin.pow 3).intervalIntegrable _ _)
    rw [hftc]
    norm_num
  have hM_p₀ : ∀ r x y, sphericalMean2DAng p₀ r x y = x ^ 2 + y ^ 2 + (2 / 3 : ℝ) * r ^ 2 := by
    intro r x y
    rw [sphericalMean2DAng_def]
    have hinner : ∀ φ : ℝ,
        (∫ θ in (0 : ℝ)..(Real.pi / 2),
          p₀ (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) * Real.sin θ) =
        (x ^ 2 + y ^ 2) * 1 +
          2 * r * (x * Real.cos φ + y * Real.sin φ) *
            (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2) +
          r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (2 / 3) := by
      intro φ
      have hpt : ∀ θ,
          p₀ (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) * Real.sin θ =
          (x ^ 2 + y ^ 2) * Real.sin θ +
            2 * r * (x * Real.cos φ + y * Real.sin φ) * Real.sin θ ^ 2 +
            r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.sin θ ^ 3 := by
        intro θ; simp only [p₀]; ring
      simp_rw [hpt]
      have hi1 : IntervalIntegrable (fun θ ↦ (x ^ 2 + y ^ 2) * Real.sin θ) volume 0 (Real.pi / 2) :=
        (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ ↦
          2 * r * (x * Real.cos φ + y * Real.sin φ) * Real.sin θ ^ 2) volume 0 (Real.pi / 2) :=
        (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun θ ↦
          r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.sin θ ^ 3) volume 0 (Real.pi / 2) :=
        (continuous_const.mul (Real.continuous_sin.pow 3)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hsin_pi2, hsin3_pi2]
    simp_rw [hinner]
    have hcs_phi : ∀ φ, Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq
    simp_rw [hcs_phi, mul_one]
    let S2 : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2
    have ho1 : IntervalIntegrable (fun _ : ℝ ↦ x ^ 2 + y ^ 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have ho2 : IntervalIntegrable (fun φ ↦ 2 * r * (x * Real.cos φ + y * Real.sin φ) * S2)
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin))).mul continuous_const).intervalIntegrable _ _
    have ho3 : IntervalIntegrable (fun _ : ℝ ↦ r ^ 2 * (2 / 3 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    change (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((x ^ 2 + y ^ 2 + 2 * r * (x * Real.cos φ + y * Real.sin φ) * S2) + r ^ 2 * (2 / 3)) = _
    rw [intervalIntegral.integral_add (ho1.add ho2) ho3, intervalIntegral.integral_add ho1 ho2]
    have hzero_phi :
        (∫ φ in (0 : ℝ)..(2 * Real.pi), 2 * r * (x * Real.cos φ + y * Real.sin φ) * S2) = 0 := by
      have hrw : (fun φ ↦ 2 * r * (x * Real.cos φ + y * Real.sin φ) * S2) =
          fun φ ↦ (2 * r * S2 * x) * Real.cos φ + (2 * r * S2 * y) * Real.sin φ := by
        ext φ; ring
      rw [hrw, intervalIntegral.integral_add
        (f := fun φ ↦ (2 * r * S2 * x) * Real.cos φ)
        (g := fun φ ↦ (2 * r * S2 * y) * Real.sin φ)
        ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)
        ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin]
      simp
    rw [hzero_phi, add_zero, intervalIntegral.integral_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  have hdx_p₀ : dx2 p₀ = fun x _ ↦ 2 * x := by
    ext x y
    have hd : HasDerivAt (fun s ↦ p₀ s y) (2 * x) x := by
      simpa [p₀, two_mul, pow_one] using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    exact hd.deriv
  have hdy_p₀ : dy2 p₀ = fun _ y ↦ 2 * y := by
    ext x y
    have hd : HasDerivAt (fun s ↦ p₀ x s) (2 * y) y := by
      simpa [p₀, two_mul, pow_one] using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    exact hd.deriv
  have hM_dx : ∀ r x y, sphericalMean2DAng (dx2 p₀) r x y = 2 * x := by
    intro r x y
    rw [hdx_p₀, sphericalMean2DAng_def]
    let S2 : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2
    have hinner : ∀ φ : ℝ,
        (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (x + r * Real.sin θ * Real.cos φ) * Real.sin θ) =
        2 * x + (2 * r * Real.cos φ) * S2 := by
      intro φ
      have hpt : ∀ θ, 2 * (x + r * Real.sin θ * Real.cos φ) * Real.sin θ =
          (2 * x) * Real.sin θ + (2 * r * Real.cos φ) * Real.sin θ ^ 2 := by
        intro θ; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_add
          (f := fun θ ↦ (2 * x) * Real.sin θ) (g := fun θ ↦ (2 * r * Real.cos φ) * Real.sin θ ^ 2)
          ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin_pi2, mul_one]
    simp_rw [hinner]
    rw [intervalIntegral.integral_add (f := fun _ ↦ 2 * x) (g := fun φ ↦ 2 * r * Real.cos φ * S2)
        intervalIntegrable_const
        (((continuous_const.mul Real.continuous_cos).mul continuous_const).intervalIntegrable
          _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hzero : (∫ φ in (0 : ℝ)..(2 * Real.pi), 2 * r * Real.cos φ * S2) = 0 := by
      have hrw : (fun φ ↦ 2 * r * Real.cos φ * S2) = fun φ ↦ (2 * r * S2) * Real.cos φ := by
        ext φ; ring
      rw [hrw, intervalIntegral.integral_const_mul, hcos, mul_zero]
    rw [hzero, add_zero]
    field_simp [Real.two_pi_pos.ne']
  have hM_dy : ∀ r x y, sphericalMean2DAng (dy2 p₀) r x y = 2 * y := by
    intro r x y
    rw [hdy_p₀, sphericalMean2DAng_def]
    let S2 : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2
    have hinner : ∀ φ : ℝ,
        (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (y + r * Real.sin θ * Real.sin φ) * Real.sin θ) =
        2 * y + (2 * r * Real.sin φ) * S2 := by
      intro φ
      have hpt : ∀ θ, 2 * (y + r * Real.sin θ * Real.sin φ) * Real.sin θ =
          (2 * y) * Real.sin θ + (2 * r * Real.sin φ) * Real.sin θ ^ 2 := by
        intro θ; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_add
          (f := fun θ ↦ (2 * y) * Real.sin θ) (g := fun θ ↦ (2 * r * Real.sin φ) * Real.sin θ ^ 2)
          ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin_pi2, mul_one]
    simp_rw [hinner]
    rw [intervalIntegral.integral_add (f := fun _ ↦ 2 * y) (g := fun φ ↦ 2 * r * Real.sin φ * S2)
        intervalIntegrable_const
        (((continuous_const.mul Real.continuous_sin).mul continuous_const).intervalIntegrable
          _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hzero : (∫ φ in (0 : ℝ)..(2 * Real.pi), 2 * r * Real.sin φ * S2) = 0 := by
      have hrw : (fun φ ↦ 2 * r * Real.sin φ * S2) = fun φ ↦ (2 * r * S2) * Real.sin φ := by
        ext φ; ring
      rw [hrw, intervalIntegral.integral_const_mul, hsin, mul_zero]
    rw [hzero, add_zero]
    field_simp [Real.two_pi_pos.ne']
  refine ⟨hsol, ?_, ?_, ?_⟩
  · intro x y t
    have hdiv0 : div2D u₀ v₀ = fun _ _ ↦ 0 := by
      ext a b; simp [div2D_def, dx2_def, dy2_def, u₀, v₀]
    have hderiv_p : deriv (fun r ↦ sphericalMean2DAng p₀ r x y) (c * t) =
        (4 / 3 : ℝ) * (c * t) := by
      have hfun : (fun r ↦ sphericalMean2DAng p₀ r x y) =
          fun r ↦ x ^ 2 + y ^ 2 + (2 / 3 : ℝ) * r ^ 2 := funext fun r ↦ hM_p₀ r x y
      rw [hfun]
      have hd : HasDerivAt (fun r : ℝ ↦ x ^ 2 + y ^ 2 + (2 / 3 : ℝ) * r ^ 2)
          ((4 / 3 : ℝ) * (c * t)) (c * t) := by
        have hpow := ((hasDerivAt_pow 2 (c * t)).const_mul (2 / 3 : ℝ)).const_add (x ^ 2 + y ^ 2)
        refine hpow.congr_deriv ?_
        ring
      exact hd.deriv
    rw [eymannRoePressure_def, hM_p₀, hderiv_p, hdiv0, sphericalMean2DAng_const]
    ring
  · intro x y t
    have hMu : ∀ r, sphericalMean2DAng u₀ r x y = 0 := fun r ↦ sphericalMean2DAng_const 0 r x y
    rw [eymannRoeVelX_def, hMu, show (fun r ↦ sphericalMean2DAng u₀ r x y) = fun _ ↦ 0 from
      funext hMu, deriv_const, hM_dx]
    ring
  · intro x y t
    have hMv : ∀ r, sphericalMean2DAng v₀ r x y = 0 := fun r ↦ sphericalMean2DAng_const 0 r x y
    rw [eymannRoeVelY_def, hMv, show (fun r ↦ sphericalMean2DAng v₀ r x y) = fun _ ↦ 0 from
      funext hMv, deriv_const, hM_dy]
    ring

end EymannRoe

/-! ### 3. Acoustic CFL Disc Containment -/

section AcousticCFL

/-- Courant–Friedrichs–Lewy ratio for the 2D acoustic Active Flux method:
`\mathrm{CFL}_a := \max(c \Delta t / \Delta x, c \Delta t / \Delta y)`. -/
noncomputable def acousticCfl (c Δt Δx Δy : ℝ) : ℝ := max (c * Δt / Δx) (c * Δt / Δy)

theorem acousticCfl_def (c Δt Δx Δy : ℝ) :
    acousticCfl c Δt Δx Δy = max (c * Δt / Δx) (c * Δt / Δy) := rfl

/-- Closed Euclidean disc of radius `r` centered at `(cx, cy)`. -/
def closedDisc2D (cx cy r : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ r ^ 2}

theorem mem_closedDisc2D_iff {cx cy r : ℝ} {p : ℝ × ℝ} :
    p ∈ closedDisc2D cx cy r ↔ (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ r ^ 2 :=
  Iff.rfl

private lemma abs_sub_le_of_mem_closedDisc2D {cx cy r : ℝ} (hr : 0 ≤ r) {p : ℝ × ℝ}
    (hp : p ∈ closedDisc2D cx cy r) :
    |p.1 - cx| ≤ r ∧ |p.2 - cy| ≤ r := by
  have hxsq : (p.1 - cx) ^ 2 ≤ r ^ 2 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hp
  have hysq : (p.2 - cy) ^ 2 ≤ r ^ 2 := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hp
  exact ⟨(abs_le_of_sq_le_sq' hxsq hr).2 |> fun _ ↦ by
    rwa [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr, Real.sqrt_le_sqrt_iff (sq_nonneg _)],
    by rwa [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr, Real.sqrt_le_sqrt_iff (sq_nonneg _)]⟩

private lemma cfl_half_bounds {c Δt Δx Δy : ℝ}
    (hdx : 0 < Δx) (hdy : 0 < Δy) (hcfl : acousticCfl c Δt Δx Δy ≤ 1 / 2) :
    c * Δt ≤ Δx / 2 ∧ c * Δt ≤ Δy / 2 := by
  have hx : c * Δt ≤ Δx / 2 := by
    have h1 : c * Δt / Δx ≤ 1 / 2 := le_trans (le_max_left _ _) hcfl
    exact (div_le_iff₀ hdx).mp h1 |>.trans_eq (by ring)
  have hy : c * Δt ≤ Δy / 2 := by
    have h2 : c * Δt / Δy ≤ 1 / 2 := le_trans (le_max_right _ _) hcfl
    exact (div_le_iff₀ hdy).mp h2 |>.trans_eq (by ring)
  exact ⟨hx, hy⟩

private lemma closedDisc2D_subset_box_of_acousticCfl {c Δt Δx Δy : ℝ}
    (hc : 0 < c) (hdx : 0 < Δx) (hdy : 0 < Δy) (hdt : 0 ≤ Δt)
    (hcfl : acousticCfl c Δt Δx Δy ≤ 1 / 2) (cx cy : ℝ) :
    closedDisc2D cx cy (c * Δt) ⊆
      Icc (cx - Δx / 2) (cx + Δx / 2) ×ˢ Icc (cy - Δy / 2) (cy + Δy / 2) := by
  obtain ⟨hx_bound, hy_bound⟩ := cfl_half_bounds hdx hdy hcfl
  intro p hp
  obtain ⟨hx_abs, hy_abs⟩ := abs_sub_le_of_mem_closedDisc2D (mul_nonneg hc.le hdt) hp
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx_abs
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy_abs
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Acoustic CFL containment around a vertical edge midpoint**: when `0 < c`, `0 < Δx`,
`0 < Δy`, `0 ≤ Δt`, and `acousticCfl c Δt Δx Δy ≤ 1 / 2`, the closed disc of radius `c * Δt`
centered at the edge midpoint `(x_{i+1/2}, y_j)` lies inside the union of the two adjacent grid
cells `[x_{i-1/2}, x_{i+1/2}] × [y_{j-1/2}, y_{j+1/2}]` and
`[x_{i+1/2}, x_{i+3/2}] × [y_{j-1/2}, y_{j+1/2}]` (which equals
`[x_{i-1/2}, x_{i+3/2}] × [y_{j-1/2}, y_{j+1/2}]`). -/
theorem disc_subset_two_cells_of_acousticCfl {c Δt Δx Δy : ℝ}
    (hc : 0 < c) (hdx : 0 < Δx) (hdy : 0 < Δy) (hdt : 0 ≤ Δt)
    (hcfl : acousticCfl c Δt Δx Δy ≤ 1 / 2) (xHalf yCenter : ℝ) :
    closedDisc2D xHalf yCenter (c * Δt) ⊆
      (Icc (xHalf - Δx) xHalf ×ˢ Icc (yCenter - Δy / 2) (yCenter + Δy / 2)) ∪
        (Icc xHalf (xHalf + Δx) ×ˢ Icc (yCenter - Δy / 2) (yCenter + Δy / 2)) ∧
      closedDisc2D xHalf yCenter (c * Δt) ⊆
        Icc (xHalf - Δx) (xHalf + Δx) ×ˢ Icc (yCenter - Δy / 2) (yCenter + Δy / 2) := by
  have hbox := closedDisc2D_subset_box_of_acousticCfl hc hdx hdy hdt hcfl xHalf yCenter
  have hrect : closedDisc2D xHalf yCenter (c * Δt) ⊆
      Icc (xHalf - Δx) (xHalf + Δx) ×ˢ Icc (yCenter - Δy / 2) (yCenter + Δy / 2) := by
    intro p hp
    obtain ⟨⟨hxL, hxR⟩, hy⟩ := hbox hp
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  refine ⟨fun p hp ↦ ?_, hrect⟩
  obtain ⟨⟨hxL, hxR⟩, hy⟩ := hrect hp
  rcases le_total p.1 xHalf with hle | hge
  · exact Or.inl ⟨⟨hxL, hle⟩, hy⟩
  · exact Or.inr ⟨⟨hge, hxR⟩, hy⟩

/-- **Acoustic CFL containment around a horizontal edge midpoint**: under `acousticCfl ≤ 1 / 2`,
the closed disc of radius `c * Δt` centered at `(x_i, y_{j+1/2})` lies inside the union of the
two vertically adjacent grid cells `[x_{i-1/2}, x_{i+1/2}] × [y_{j-1/2}, y_{j+1/2}]` and
`[x_{i-1/2}, x_{i+1/2}] × [y_{j+1/2}, y_{j+3/2}]`. -/
theorem disc_subset_two_cells_horiz_of_acousticCfl {c Δt Δx Δy : ℝ}
    (hc : 0 < c) (hdx : 0 < Δx) (hdy : 0 < Δy) (hdt : 0 ≤ Δt)
    (hcfl : acousticCfl c Δt Δx Δy ≤ 1 / 2) (xCenter yHalf : ℝ) :
    closedDisc2D xCenter yHalf (c * Δt) ⊆
      (Icc (xCenter - Δx / 2) (xCenter + Δx / 2) ×ˢ Icc (yHalf - Δy) yHalf) ∪
        (Icc (xCenter - Δx / 2) (xCenter + Δx / 2) ×ˢ Icc yHalf (yHalf + Δy)) := by
  have hbox := closedDisc2D_subset_box_of_acousticCfl hc hdx hdy hdt hcfl xCenter yHalf
  intro p hp
  obtain ⟨hx, ⟨hyB, hyT⟩⟩ := hbox hp
  rcases le_total p.2 yHalf with hle | hge
  · exact Or.inl ⟨hx, ⟨by linarith, hle⟩⟩
  · exact Or.inr ⟨hx, ⟨hge, by linarith⟩⟩

/-- **Acoustic CFL containment around a grid corner**: when `0 < c`, `0 < Δx`, `0 < Δy`,
`0 ≤ Δt`, and `acousticCfl c Δt Δx Δy ≤ 1 / 2`, the closed disc of radius `c * Δt` centered at
the corner `(x_{i+1/2}, y_{j+1/2})` lies inside the union of the four adjacent grid cells
(which equals `[x_{i-1/2}, x_{i+3/2}] × [y_{j-1/2}, y_{j+3/2}]`). -/
theorem disc_subset_four_cells_of_acousticCfl {c Δt Δx Δy : ℝ}
    (hc : 0 < c) (hdx : 0 < Δx) (hdy : 0 < Δy) (hdt : 0 ≤ Δt)
    (hcfl : acousticCfl c Δt Δx Δy ≤ 1 / 2) (xHalf yHalf : ℝ) :
    closedDisc2D xHalf yHalf (c * Δt) ⊆
      (Icc (xHalf - Δx) xHalf ×ˢ Icc (yHalf - Δy) yHalf) ∪
        (Icc xHalf (xHalf + Δx) ×ˢ Icc (yHalf - Δy) yHalf) ∪
        (Icc (xHalf - Δx) xHalf ×ˢ Icc yHalf (yHalf + Δy)) ∪
        (Icc xHalf (xHalf + Δx) ×ˢ Icc yHalf (yHalf + Δy)) ∧
      closedDisc2D xHalf yHalf (c * Δt) ⊆
        Icc (xHalf - Δx) (xHalf + Δx) ×ˢ Icc (yHalf - Δy) (yHalf + Δy) := by
  have hbox := closedDisc2D_subset_box_of_acousticCfl hc hdx hdy hdt hcfl xHalf yHalf
  have hrect : closedDisc2D xHalf yHalf (c * Δt) ⊆
      Icc (xHalf - Δx) (xHalf + Δx) ×ˢ Icc (yHalf - Δy) (yHalf + Δy) := by
    intro p hp
    obtain ⟨⟨hxL, hxR⟩, ⟨hyB, hyT⟩⟩ := hbox hp
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨fun p hp ↦ ?_, hrect⟩
  obtain ⟨⟨hxL, hxR⟩, ⟨hyB, hyT⟩⟩ := hrect hp
  rcases le_total p.1 xHalf with hxle | hxge <;> rcases le_total p.2 yHalf with hyle | hyge
  · exact Or.inl (Or.inl (Or.inl ⟨⟨hxL, hxle⟩, ⟨hyB, hyle⟩⟩))
  · exact Or.inl (Or.inr ⟨⟨hxL, hxle⟩, ⟨hyge, hyT⟩⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨⟨hxge, hxR⟩, ⟨hyB, hyle⟩⟩))
  · exact Or.inr ⟨⟨hxge, hxR⟩, ⟨hyge, hyT⟩⟩

end AcousticCFL

end Papers.arxiv_2205_07572
