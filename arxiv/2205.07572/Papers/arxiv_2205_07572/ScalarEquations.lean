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

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scalar Hyperbolic Equations for the Cartesian Grid Active Flux Method

Formalization of Sections 2.1 and 2.2 of Calhoun, Chudzik, and Helzel,
"The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement" (`arXiv:2205.07572`),
carried directly on canonical `ℝ × ℝ → ℝ` and `ℝ → ℝ → ℝ → ℝ` function spaces and `ℤ × ℤ`
uniform Cartesian grid coordinates:

1. **2D Linear Advection**:
   - Temporal and spatial partial derivatives `dt`, `dx`, `dy` via `deriv` and the advection PDE
     predicate `IsAdvectionSol2D`.
   - Traveling-wave solution theorem `isAdvectionSol2D_travelingWave` and characteristic constancy
     converse `eq_characteristic_of_isAdvectionSol2D`.
   - Exact point-value update evaluators `advectionPointHalf` and `advectionPointNext`, the 2D
     Courant number `advectionCfl`, one-cell upwind domain-of-dependence containment
     `upwind_mem_neighbor_cells_of_cfl`, and the practical $\mathrm{CFL} \le 0.75$ corollary.
2. **2D Burgers' Equation**:
   - Conservative (`IsBurgersConsSol2D`) and advective (`IsBurgersAdvSol2D`) forms of the 2D
     inviscid Burgers equation and their equivalence `isBurgersConsSol2D_iff_isBurgersAdvSol2D`.
   - Characteristic invariance `burgers_constant_along_characteristics` and derivation of the
     Burgers PDE from the implicit characteristic relation `isBurgersAdvSol2D_of_implicit` and
     `isBurgersAdvSol2D_of_eq_time_zero`, illustrated by a non-constant rational solution.
   - Picard fixed-point operator `burgersCharStep`, iterative updates `burgersIter`,
     `burgersIterHalf`, and `burgersIterNext`, neighboring cell-average initial guesses
     `burgersInitEdgeX`, `burgersInitCorner`, and `burgersInitEdgeY`, Lipschitz and contraction
     theorems (`lipschitzWith_burgersCharStep`, `contractingWith_burgersCharStep` in both
     supremum and Euclidean metrics), unique fixed-point existence
     `existsUnique_burgersChar_fixedPt`, geometric convergence `burgersIter_dist_fixedPt_le`,
     and one-order-per-iteration accuracy gain `burgersIter_order_of_first_order_init`.

## Main declarations

- `Papers.arxiv_2205_07572`: `dt`, `dx`, `dy`, `partial₁`, `partial₂`, `partial₁_def`,
  `partial₂_def`, `IsAdvectionSol2D`, `isAdvectionSol2D_travelingWave`,
  `eq_characteristic_of_isAdvectionSol2D`, `advectionPointHalf`, `advectionPointNext`,
  `advectionCfl`, `upwind_mem_neighbor_cells_of_cfl`,
  `upwind_mem_neighbor_cells_of_cfl_three_quarters`, `IsBurgersConsSol2D`, `IsBurgersAdvSol2D`,
  `isBurgersConsSol2D_iff_isBurgersAdvSol2D`, `burgers_constant_along_characteristics`,
  `burgersAdvEqAt_of_implicit`, `isBurgersAdvSol2D_of_implicit`,
  `isBurgersAdvSol2D_of_eq_time_zero`, `burgersCharStep`, `burgersIter`, `burgersIterHalf`,
  `burgersIterNext`, `burgersInitEdgeX`, `burgersInitCorner`, `burgersInitEdgeY`,
  `lipschitzWith_burgersCharStep`, `contractingWith_burgersCharStep`,
  `lipschitzWith_burgersCharStep_euclidean`, `contractingWith_burgersCharStep_euclidean`,
  `existsUnique_burgersChar_fixedPt`, `burgersIter_dist_fixedPt_le`,
  `burgersIter_order_of_first_order_init`, `tendsto_burgersIter_fixedPt`.

## Source correspondence

- `af_amr.tex`:
  - `\label{sec:2_1}`, `\label{eqn:advection2d}`: `dt`, `dx`, `dy`, `IsAdvectionSol2D`,
    `isAdvectionSol2D_travelingWave`, `eq_characteristic_of_isAdvectionSol2D`.
  - `\label{eqn:advection-update}`: `advectionPointHalf`, `advectionPointNext`,
    `advectionPointHalf_corner`, `advectionPointNext_corner`.
  - `\label{eqn:cfl-adv}`: `advectionCfl`, `upwind_mem_neighbor_cells_of_cfl`,
    `upwind_mem_neighbor_cells_of_cfl_three_quarters`.
  - `\label{sec:2-Burgers}`, `\label{eqn:burgers2d}`: `IsBurgersConsSol2D`, `IsBurgersAdvSol2D`,
    `isBurgersConsSol2D_iff_isBurgersAdvSol2D`.
  - `\label{eqn:burgers-sol}`: `burgers_constant_along_characteristics`,
    `isBurgersAdvSol2D_of_implicit`, `isBurgersAdvSol2D_of_eq_time_zero`.
  - `\label{eqn:Burgers-iterativ}` and lines 269–280: `burgersCharStep`, `burgersIter`,
    `burgersIterHalf`, `burgersIterNext`, `burgersInitEdgeX`, `burgersInitCorner`,
    `burgersInitEdgeY`, `lipschitzWith_burgersCharStep`, `contractingWith_burgersCharStep`,
    `existsUnique_burgersChar_fixedPt`, `burgersIter_order_of_first_order_init`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07572

open NumericalAnalysis.FiniteVolume

/-! ### Partial Derivatives and Chain-Rule Helpers -/

section PartialDerivatives

/-- Temporal partial derivative $\partial_t q(x, y, t)$ of a scalar field $q$. -/
noncomputable def dt (q : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ q x y s) t

/-- Spatial $x$-partial derivative $\partial_x q(x, y, t)$ of a scalar field $q$. -/
noncomputable def dx (q : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ q s y t) x

/-- Spatial $y$-partial derivative $\partial_y q(x, y, t)$ of a scalar field $q$. -/
noncomputable def dy (q : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ q x s t) y

/-- First partial derivative $\partial_1 q_0(u, v)$ of a 2D spatial function $q_0$. -/
noncomputable def partial₁ (q₀ : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun s ↦ q₀ (s, v)) u

/-- Second partial derivative $\partial_2 q_0(u, v)$ of a 2D spatial function $q_0$. -/
noncomputable def partial₂ (q₀ : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun s ↦ q₀ (u, s)) v

theorem dt_def (q : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dt q x y t = deriv (fun s ↦ q x y s) t := rfl

theorem dx_def (q : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dx q x y t = deriv (fun s ↦ q s y t) x := rfl

theorem dy_def (q : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dy q x y t = deriv (fun s ↦ q x s t) y := rfl

theorem partial₁_def (q₀ : ℝ × ℝ → ℝ) (u v : ℝ) :
    partial₁ q₀ u v = deriv (fun s ↦ q₀ (s, v)) u := rfl

theorem partial₂_def (q₀ : ℝ × ℝ → ℝ) (u v : ℝ) :
    partial₂ q₀ u v = deriv (fun s ↦ q₀ (u, s)) v := rfl

theorem dt_const (c x y t : ℝ) : dt (fun _ _ _ ↦ c) x y t = 0 := by
  simp [dt_def]

theorem dx_const (c x y t : ℝ) : dx (fun _ _ _ ↦ c) x y t = 0 := by
  simp [dx_def]

theorem dy_const (c x y t : ℝ) : dy (fun _ _ _ ↦ c) x y t = 0 := by
  simp [dy_def]

/-- Chain rule along a differentiable 2D curve: if `q₀` is differentiable at `(γ₁ s, γ₂ s)`, then
`r ↦ q₀ (γ₁ r, γ₂ r)` has derivative `γ₁' * partial₁ q₀ (γ₁ s) (γ₂ s) + γ₂' * partial₂ q₀ ...`. -/
theorem hasDerivAt_comp_prod2 {q₀ : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' s : ℝ}
    (hq₀ : DifferentiableAt ℝ q₀ (γ₁ s, γ₂ s))
    (hγ₁ : HasDerivAt γ₁ γ₁' s) (hγ₂ : HasDerivAt γ₂ γ₂' s) :
    HasDerivAt (fun r ↦ q₀ (γ₁ r, γ₂ r))
      (γ₁' * partial₁ q₀ (γ₁ s) (γ₂ s) + γ₂' * partial₂ q₀ (γ₁ s) (γ₂ s)) s := by
  let L := fderiv ℝ q₀ (γ₁ s, γ₂ s)
  have hF : HasFDerivAt q₀ L (γ₁ s, γ₂ s) := hq₀.hasFDerivAt
  have h1 : HasDerivAt (fun r ↦ (r, γ₂ s)) (1, 0) (γ₁ s) :=
    (hasDerivAt_id (γ₁ s)).prodMk (hasDerivAt_const (γ₁ s) (γ₂ s))
  have h2 : HasDerivAt (fun r ↦ (γ₁ s, r)) (0, 1) (γ₂ s) :=
    (hasDerivAt_const (γ₂ s) (γ₁ s)).prodMk (hasDerivAt_id (γ₂ s))
  have hp1 : partial₁ q₀ (γ₁ s) (γ₂ s) = L (1, 0) :=
    (hF.comp_hasDerivAt (γ₁ s) h1).deriv
  have hp2 : partial₂ q₀ (γ₁ s) (γ₂ s) = L (0, 1) :=
    (hF.comp_hasDerivAt (γ₂ s) h2).deriv
  have hL : L (γ₁', γ₂') =
      γ₁' * partial₁ q₀ (γ₁ s) (γ₂ s) + γ₂' * partial₂ q₀ (γ₁ s) (γ₂ s) := by
    have hsplit : (γ₁', γ₂') = γ₁' • (1, (0 : ℝ)) + γ₂' • ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp1, hp2]
  rw [← hL]
  exact hF.comp_hasDerivAt s (hγ₁.prodMk hγ₂)

/-- Chain rule along a differentiable 3D space-time curve: if `q` is jointly differentiable at
`(γ₁ s, γ₂ s, γ₃ s)`, then `r ↦ q (γ₁ r) (γ₂ r) (γ₃ r)` has derivative
`γ₁' * dx q ... + γ₂' * dy q ... + γ₃' * dt q ...`. -/
theorem hasDerivAt_comp_prod3 {q : ℝ → ℝ → ℝ → ℝ} {γ₁ γ₂ γ₃ : ℝ → ℝ} {γ₁' γ₂' γ₃' s : ℝ}
    (hq : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2) (γ₁ s, γ₂ s, γ₃ s))
    (hγ₁ : HasDerivAt γ₁ γ₁' s) (hγ₂ : HasDerivAt γ₂ γ₂' s) (hγ₃ : HasDerivAt γ₃ γ₃' s) :
    HasDerivAt (fun r ↦ q (γ₁ r) (γ₂ r) (γ₃ r))
      (γ₁' * dx q (γ₁ s) (γ₂ s) (γ₃ s) + γ₂' * dy q (γ₁ s) (γ₂ s) (γ₃ s) +
        γ₃' * dt q (γ₁ s) (γ₂ s) (γ₃ s)) s := by
  let Q : ℝ × ℝ × ℝ → ℝ := fun p ↦ q p.1 p.2.1 p.2.2
  let L := fderiv ℝ Q (γ₁ s, γ₂ s, γ₃ s)
  have hF : HasFDerivAt Q L (γ₁ s, γ₂ s, γ₃ s) := hq.hasFDerivAt
  have h1 : HasDerivAt (fun r ↦ (r, (γ₂ s, γ₃ s))) (1, (0, 0)) (γ₁ s) :=
    (hasDerivAt_id (γ₁ s)).prodMk
      ((hasDerivAt_const (γ₁ s) (γ₂ s)).prodMk (hasDerivAt_const (γ₁ s) (γ₃ s)))
  have h2 : HasDerivAt (fun r ↦ (γ₁ s, (r, γ₃ s))) (0, (1, 0)) (γ₂ s) :=
    (hasDerivAt_const (γ₂ s) (γ₁ s)).prodMk
      ((hasDerivAt_id (γ₂ s)).prodMk (hasDerivAt_const (γ₂ s) (γ₃ s)))
  have h3 : HasDerivAt (fun r ↦ (γ₁ s, (γ₂ s, r))) (0, (0, 1)) (γ₃ s) :=
    (hasDerivAt_const (γ₃ s) (γ₁ s)).prodMk
      ((hasDerivAt_const (γ₃ s) (γ₂ s)).prodMk (hasDerivAt_id (γ₃ s)))
  have hdx : dx q (γ₁ s) (γ₂ s) (γ₃ s) = L (1, (0, 0)) := by
    have h := (hF.comp_hasDerivAt (γ₁ s) h1).deriv
    simpa only [Function.comp_def, Q, dx_def] using h
  have hdy : dy q (γ₁ s) (γ₂ s) (γ₃ s) = L (0, (1, 0)) := by
    have h := (hF.comp_hasDerivAt (γ₂ s) h2).deriv
    simpa only [Function.comp_def, Q, dy_def] using h
  have hdt : dt q (γ₁ s) (γ₂ s) (γ₃ s) = L (0, (0, 1)) := by
    have h := (hF.comp_hasDerivAt (γ₃ s) h3).deriv
    simpa only [Function.comp_def, Q, dt_def] using h
  have hL : L (γ₁', (γ₂', γ₃')) =
      γ₁' * dx q (γ₁ s) (γ₂ s) (γ₃ s) + γ₂' * dy q (γ₁ s) (γ₂ s) (γ₃ s) +
        γ₃' * dt q (γ₁ s) (γ₂ s) (γ₃ s) := by
    have hsplit : (γ₁', (γ₂', γ₃')) =
        γ₁' • (1, ((0 : ℝ), (0 : ℝ))) + γ₂' • ((0 : ℝ), (1, (0 : ℝ))) +
          γ₃' • ((0 : ℝ), ((0 : ℝ), 1)) := by
      ext <;> simp
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hdx, hdy, hdt]
  rw [← hL]
  simpa only [Function.comp_def, Q] using hF.comp_hasDerivAt s (hγ₁.prodMk (hγ₂.prodMk hγ₃))

/-- Coordinate $x$-differentiability deduced from joint differentiability of `q`. -/
theorem differentiableAt_x_of_joint {q : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hq : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2) (x, y, t)) :
    DifferentiableAt ℝ (fun s ↦ q s y t) x :=
  (hasDerivAt_comp_prod3 hq (hasDerivAt_id x) (hasDerivAt_const x y)
    (hasDerivAt_const x t)).differentiableAt

/-- Coordinate $y$-differentiability deduced from joint differentiability of `q`. -/
theorem differentiableAt_y_of_joint {q : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hq : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2) (x, y, t)) :
    DifferentiableAt ℝ (fun s ↦ q x s t) y :=
  (hasDerivAt_comp_prod3 hq (hasDerivAt_const y x) (hasDerivAt_id y)
    (hasDerivAt_const y t)).differentiableAt

/-- Coordinate $t$-differentiability deduced from joint differentiability of `q`. -/
theorem differentiableAt_t_of_joint {q : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hq : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2) (x, y, t)) :
    DifferentiableAt ℝ (fun s ↦ q x y s) t :=
  (hasDerivAt_comp_prod3 hq (hasDerivAt_const t x) (hasDerivAt_const t y)
    (hasDerivAt_id t)).differentiableAt

end PartialDerivatives

/-! ### Section 2.1: 2D Linear Advection Equation -/

section LinearAdvection

/-- Two-dimensional linear advection equation $\partial_t q + a \partial_x q + b \partial_y q = 0$
for constant advection speeds $a, b \in \mathbb{R}$. -/
def IsAdvectionSol2D (a b : ℝ) (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, dt q x y t + a * dx q x y t + b * dy q x y t = 0

theorem isAdvectionSol2D_iff (a b : ℝ) (q : ℝ → ℝ → ℝ → ℝ) :
    IsAdvectionSol2D a b q ↔ ∀ x y t, dt q x y t + a * dx q x y t + b * dy q x y t = 0 :=
  Iff.rfl

/-- Every constant scalar field solves the 2D linear advection equation. -/
theorem isAdvectionSol2D_const (a b c : ℝ) :
    IsAdvectionSol2D a b (fun _ _ _ ↦ c) := by
  intro x y t
  rw [dt_const, dx_const, dy_const]
  ring

/-- Traveling waves $q(x, y, t) = q_0(x - a t, y - b t)$ generated by a differentiable profile
$q_0 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ solve the 2D linear advection equation and
satisfy the exact evolution identity $q(x, y, t + \tau) = q(x - a \tau, y - b \tau, t)$. -/
theorem isAdvectionSol2D_travelingWave (a b : ℝ) {q₀ : ℝ × ℝ → ℝ} (hq₀ : Differentiable ℝ q₀) :
    IsAdvectionSol2D a b (fun x y t ↦ q₀ (x - a * t, y - b * t)) ∧
      ∀ x y t τ,
        q₀ (x - a * (t + τ), y - b * (t + τ)) =
          q₀ ((x - a * τ) - a * t, (y - b * τ) - b * t) := by
  refine ⟨fun x y t ↦ ?_, fun x y t τ ↦ ?_⟩
  · have hdt : HasDerivAt (fun s ↦ q₀ (x - a * s, y - b * s))
        ((-a) * partial₁ q₀ (x - a * t, y - b * t).1 (x - a * t, y - b * t).2 +
          (-b) * partial₂ q₀ (x - a * t, y - b * t).1 (x - a * t, y - b * t).2) t := by
      have hx : HasDerivAt (fun s ↦ x - a * s) (-a) t := by
        simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul a)
      have hy : HasDerivAt (fun s ↦ y - b * s) (-b) t := by
        simpa using (hasDerivAt_const t y).fun_sub ((hasDerivAt_id t).const_mul b)
      exact hasDerivAt_comp_prod2 (hq₀ (x - a * t, y - b * t)) hx hy
    have hdx : HasDerivAt (fun s ↦ q₀ (s - a * t, y - b * t))
        (1 * partial₁ q₀ (x - a * t, y - b * t).1 (x - a * t, y - b * t).2 +
          0 * partial₂ q₀ (x - a * t, y - b * t).1 (x - a * t, y - b * t).2) x := by
      have hx : HasDerivAt (fun s ↦ s - a * t) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (a * t)
      have hy : HasDerivAt (fun _ : ℝ ↦ y - b * t) 0 x := hasDerivAt_const x (y - b * t)
      exact hasDerivAt_comp_prod2 (hq₀ (x - a * t, y - b * t)) hx hy
    have hdy : HasDerivAt (fun s ↦ q₀ (x - a * t, s - b * t))
        (0 * partial₁ q₀ (x - a * t, y - b * t).1 (x - a * t, y - b * t).2 +
          1 * partial₂ q₀ (x - a * t, y - b * t).1 (x - a * t, y - b * t).2) y := by
      have hx : HasDerivAt (fun _ : ℝ ↦ x - a * t) 0 y := hasDerivAt_const y (x - a * t)
      have hy : HasDerivAt (fun s ↦ s - b * t) 1 y := by
        simpa using (hasDerivAt_id y).sub_const (b * t)
      exact hasDerivAt_comp_prod2 (hq₀ (x - a * t, y - b * t)) hx hy
    rw [dt_def, dx_def, dy_def, hdt.deriv, hdx.deriv, hdy.deriv]
    ring
  · congr 1
    ext <;> dsimp <;> ring

/-- Non-constant witness: $q_0(x, y) = x + 2 y$ yields a non-constant solution to the 2D
advection equation with speeds $a = 1$, $b = 3$. -/
theorem isAdvectionSol2D_affine_witness :
    IsAdvectionSol2D 1 3 (fun x y t ↦ (x - 1 * t) + 2 * (y - 3 * t)) ∧
      (fun x y t : ℝ ↦ (x - 1 * t) + 2 * (y - 3 * t)) 1 0 0 ≠
        (fun x y t : ℝ ↦ (x - 1 * t) + 2 * (y - 3 * t)) 0 0 0 := by
  have hq₀ : Differentiable ℝ (fun p : ℝ × ℝ ↦ p.1 + 2 * p.2) :=
    differentiable_fst.add (differentiable_snd.const_mul 2)
  refine ⟨(isAdvectionSol2D_travelingWave 1 3 hq₀).1, ?_⟩
  norm_num

/-- Non-tautology witness: $q(x, y, t) = t$ does not satisfy `IsAdvectionSol2D a b`. -/
theorem not_isAdvectionSol2D_time (a b : ℝ) :
    ¬ IsAdvectionSol2D a b (fun _ _ t ↦ t) := by
  intro h
  have h0 := h 0 0 0
  rw [dt_def, dx_def, dy_def] at h0
  simp at h0

/-- Along any characteristic line $t \mapsto (x_0 + a t, y_0 + b t, t)$, a jointly differentiable
solution of the 2D advection equation has zero total time derivative. -/
theorem deriv_characteristic_eq_zero_of_isAdvectionSol2D {a b : ℝ} {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2))
    (hsol : IsAdvectionSol2D a b q) (x₀ y₀ t : ℝ) :
    deriv (fun s ↦ q (x₀ + a * s) (y₀ + b * s) s) t = 0 := by
  have hx : HasDerivAt (fun s ↦ x₀ + a * s) a t := by
    simpa using (hasDerivAt_const t x₀).fun_add ((hasDerivAt_id t).const_mul a)
  have hy : HasDerivAt (fun s ↦ y₀ + b * s) b t := by
    simpa using (hasDerivAt_const t y₀).fun_add ((hasDerivAt_id t).const_mul b)
  have hcomp := hasDerivAt_comp_prod3 (hq (x₀ + a * t, y₀ + b * t, t)) hx hy (hasDerivAt_id t)
  have hcomp' : deriv (fun s ↦ q (x₀ + a * s) (y₀ + b * s) s) t =
      a * dx q (x₀ + a * t) (y₀ + b * t) t +
        b * dy q (x₀ + a * t) (y₀ + b * t) t +
        1 * dt q (x₀ + a * t) (y₀ + b * t) t := by
    simpa only [id_eq] using hcomp.deriv
  rw [hcomp']
  have hpde := hsol (x₀ + a * t) (y₀ + b * t) t
  linarith

/-- Any jointly differentiable solution of the 2D advection equation is constant along every
characteristic line $t \mapsto (x_0 + a t, y_0 + b t, t)$. -/
theorem characteristic_const_of_isAdvectionSol2D {a b : ℝ} {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2))
    (hsol : IsAdvectionSol2D a b q) (x₀ y₀ t₁ t₂ : ℝ) :
    q (x₀ + a * t₁) (y₀ + b * t₁) t₁ = q (x₀ + a * t₂) (y₀ + b * t₂) t₂ := by
  have hdiff : Differentiable ℝ (fun s ↦ q (x₀ + a * s) (y₀ + b * s) s) := by
    intro s
    have hx : HasDerivAt (fun r ↦ x₀ + a * r) a s := by
      simpa using (hasDerivAt_const s x₀).fun_add ((hasDerivAt_id s).const_mul a)
    have hy : HasDerivAt (fun r ↦ y₀ + b * r) b s := by
      simpa using (hasDerivAt_const s y₀).fun_add ((hasDerivAt_id s).const_mul b)
    simpa only [id_eq] using (hasDerivAt_comp_prod3 (hq (x₀ + a * s, y₀ + b * s, s)) hx hy
      (hasDerivAt_id s)).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff
    (deriv_characteristic_eq_zero_of_isAdvectionSol2D hq hsol x₀ y₀) t₁ t₂

/-- Exact evolution formula for jointly differentiable 2D advection solutions:
$q(x, y, t + \tau) = q(x - a \tau, y - b \tau, t)$. -/
theorem eq_characteristic_of_isAdvectionSol2D {a b : ℝ} {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2))
    (hsol : IsAdvectionSol2D a b q) (x y t τ : ℝ) :
    q x y (t + τ) = q (x - a * τ) (y - b * τ) t := by
  have hc := characteristic_const_of_isAdvectionSol2D hq hsol
    (x - a * (t + τ)) (y - b * (t + τ)) (t + τ) t
  have hx1 : x - a * (t + τ) + a * (t + τ) = x := by ring
  have hy1 : y - b * (t + τ) + b * (t + τ) = y := by ring
  have hx2 : x - a * (t + τ) + a * t = x - a * τ := by ring
  have hy2 : y - b * (t + τ) + b * t = y - b * τ := by ring
  rw [hx1, hy1, hx2, hy2] at hc
  exact hc

/-- Exact half-step upwind point-value evaluator
$q^n(x - a \frac{\Delta t}{2}, y - b \frac{\Delta t}{2})$ for 2D linear advection. -/
noncomputable def advectionPointHalf (qN : ℝ → ℝ → ℝ) (a b dt x y : ℝ) : ℝ :=
  qN (x - a * (dt / 2)) (y - b * (dt / 2))

/-- Exact full-step upwind point-value evaluator $q^n(x - a \Delta t, y - b \Delta t)$ for
2D linear advection. -/
def advectionPointNext (qN : ℝ → ℝ → ℝ) (a b dt x y : ℝ) : ℝ :=
  qN (x - a * dt) (y - b * dt)

theorem advectionPointHalf_def (qN : ℝ → ℝ → ℝ) (a b dt x y : ℝ) :
    advectionPointHalf qN a b dt x y = qN (x - a * (dt / 2)) (y - b * (dt / 2)) := rfl

theorem advectionPointNext_def (qN : ℝ → ℝ → ℝ) (a b dt x y : ℝ) :
    advectionPointNext qN a b dt x y = qN (x - a * dt) (y - b * dt) := rfl

theorem advectionPointHalf_const (c a b dt x y : ℝ) :
    advectionPointHalf (fun _ _ ↦ c) a b dt x y = c := rfl

theorem advectionPointNext_const (c a b dt x y : ℝ) :
    advectionPointNext (fun _ _ ↦ c) a b dt x y = c := rfl

/-- Half-step upwind point update at the cell corner $(x_{i + 1/2}, y_{j - 1/2})$. -/
theorem advectionPointHalf_corner (qN : ℝ → ℝ → ℝ) (a b dt dx dy : ℝ) (i j : ℤ) :
    advectionPointHalf qN a b dt (cellRightEdge dx i) (cellLeftEdge dy j) =
      qN (cellRightEdge dx i - a * (dt / 2)) (cellLeftEdge dy j - b * (dt / 2)) := rfl

/-- Full-step upwind point update at the cell corner $(x_{i + 1/2}, y_{j - 1/2})$. -/
theorem advectionPointNext_corner (qN : ℝ → ℝ → ℝ) (a b dt dx dy : ℝ) (i j : ℤ) :
    advectionPointNext qN a b dt (cellRightEdge dx i) (cellLeftEdge dy j) =
      qN (cellRightEdge dx i - a * dt) (cellLeftEdge dy j - b * dt) := rfl

/-- Two-dimensional Courant–Friedrichs–Lewy (CFL) number
$\max(|a|\,\Delta t / \Delta x,\, |b|\,\Delta t / \Delta y)$ for constant-speed advection. -/
noncomputable def advectionCfl (a b dt dx dy : ℝ) : ℝ :=
  max (|a| * dt / dx) (|b| * dt / dy)

theorem advectionCfl_def (a b dt dx dy : ℝ) :
    advectionCfl a b dt dx dy = max (|a| * dt / dx) (|b| * dt / dy) := rfl

/-- Nonnegativity of `advectionCfl` for positive $x$-mesh width and nonnegative time step. -/
theorem advectionCfl_nonneg {a b dt dx dy : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt) :
    0 ≤ advectionCfl a b dt dx dy := by
  rw [advectionCfl_def]
  exact le_max_of_le_left (div_nonneg (mul_nonneg (abs_nonneg a) hdt) hdx.le)

/-- General $x$-displacement bound $|a \tau| \le c\,\Delta x$ implied by
`advectionCfl a b dt dx dy ≤ c` for $0 \le \tau \le \Delta t$ and $\Delta x > 0$. -/
theorem abs_mul_le_dx_of_advectionCfl_le {a b dt dx dy τ c : ℝ}
    (hdx : 0 < dx) (hτ0 : 0 ≤ τ) (hτdt : τ ≤ dt) (hcfl : advectionCfl a b dt dx dy ≤ c) :
    |a * τ| ≤ c * dx := by
  have hx : |a| * dt / dx ≤ c := (le_max_left _ _).trans hcfl
  have hx' : |a| * dt ≤ c * dx := (div_le_iff₀ hdx).mp hx
  rw [abs_mul, abs_of_nonneg hτ0]
  exact (mul_le_mul_of_nonneg_left hτdt (abs_nonneg a)).trans hx'

/-- General $y$-displacement bound $|b \tau| \le c\,\Delta y$ implied by
`advectionCfl a b dt dx dy ≤ c` for $0 \le \tau \le \Delta t$ and $\Delta y > 0$. -/
theorem abs_mul_le_dy_of_advectionCfl_le {a b dt dx dy τ c : ℝ}
    (hdy : 0 < dy) (hτ0 : 0 ≤ τ) (hτdt : τ ≤ dt) (hcfl : advectionCfl a b dt dx dy ≤ c) :
    |b * τ| ≤ c * dy := by
  have hy : |b| * dt / dy ≤ c := (le_max_right _ _).trans hcfl
  have hy' : |b| * dt ≤ c * dy := (div_le_iff₀ hdy).mp hy
  rw [abs_mul, abs_of_nonneg hτ0]
  exact (mul_le_mul_of_nonneg_left hτdt (abs_nonneg b)).trans hy'

/-- Under `advectionCfl a b dt dx dy ≤ 1` with $0 < \Delta x$, $0 < \Delta y$, and
$0 \le \tau \le \Delta t$, tracing back any point $(x, y)$ in cell $(i, j)$ gives an upwind point
$(x - a\tau, y - b\tau)$ inside the one-cell stencil
$[x_{i - 3/2}, x_{i + 3/2}] \times [y_{j - 3/2}, y_{j + 3/2}]$. -/
theorem upwind_mem_neighbor_cells_of_cfl {a b dt dx dy τ x y : ℝ} {i j : ℤ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hτ0 : 0 ≤ τ) (hτdt : τ ≤ dt)
    (hcfl : advectionCfl a b dt dx dy ≤ 1)
    (hx : x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i))
    (hy : y ∈ Set.Icc (cellLeftEdge dy j) (cellRightEdge dy j)) :
    x - a * τ ∈ Set.Icc (cellLeftEdge dx (i - 1)) (cellRightEdge dx (i + 1)) ∧
      y - b * τ ∈ Set.Icc (cellLeftEdge dy (j - 1)) (cellRightEdge dy (j + 1)) := by
  have hax : |a * τ| ≤ dx := by
    simpa using abs_mul_le_dx_of_advectionCfl_le hdx hτ0 hτdt hcfl
  have hby : |b * τ| ≤ dy := by
    simpa using abs_mul_le_dy_of_advectionCfl_le hdy hτ0 hτdt hcfl
  obtain ⟨hax_lo, hax_hi⟩ := abs_le.mp hax
  obtain ⟨hby_lo, hby_hi⟩ := abs_le.mp hby
  have hxL : cellLeftEdge dx (i - 1) = cellLeftEdge dx i - dx := by
    rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_sub, Int.cast_one]; ring
  have hxR : cellRightEdge dx (i + 1) = cellRightEdge dx i + dx := by
    rw [cellRightEdge_def, cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
  have hyL : cellLeftEdge dy (j - 1) = cellLeftEdge dy j - dy := by
    rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_sub, Int.cast_one]; ring
  have hyR : cellRightEdge dy (j + 1) = cellRightEdge dy j + dy := by
    rw [cellRightEdge_def, cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [hx.1]
  · linarith [hx.2]
  · linarith [hy.1]
  · linarith [hy.2]

/-- Practical CFL $\le 0.75$ corollary: every point in cell $(i, j)$ traces back inside the
one-cell stencil and satisfies the stricter three-quarters-cell propagation bounds
$|a\tau| \le 0.75\,\Delta x$ and $|b\tau| \le 0.75\,\Delta y$. -/
theorem upwind_mem_neighbor_cells_of_cfl_three_quarters {a b dt dx dy τ x y : ℝ} {i j : ℤ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hτ0 : 0 ≤ τ) (hτdt : τ ≤ dt)
    (hcfl : advectionCfl a b dt dx dy ≤ (0.75 : ℝ))
    (hx : x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i))
    (hy : y ∈ Set.Icc (cellLeftEdge dy j) (cellRightEdge dy j)) :
    (x - a * τ ∈ Set.Icc (cellLeftEdge dx (i - 1)) (cellRightEdge dx (i + 1)) ∧
      y - b * τ ∈ Set.Icc (cellLeftEdge dy (j - 1)) (cellRightEdge dy (j + 1))) ∧
      |a * τ| ≤ (0.75 : ℝ) * dx ∧ |b * τ| ≤ (0.75 : ℝ) * dy :=
  ⟨upwind_mem_neighbor_cells_of_cfl hdx hdy hτ0 hτdt (hcfl.trans (by norm_num)) hx hy,
    abs_mul_le_dx_of_advectionCfl_le hdx hτ0 hτdt hcfl,
    abs_mul_le_dy_of_advectionCfl_le hdy hτ0 hτdt hcfl⟩

/-- Stencil locality for `advectionPointHalf` and `advectionPointNext`: under
`advectionCfl a b dt dx dy ≤ 1` with $0 \le \Delta t$, if two reconstructions agree on the
one-cell neighborhood of cell $(i, j)$, they give identical half-step and full-step corner
updates at $(x_{i + 1/2}, y_{j - 1/2})$. -/
theorem advectionPoint_corner_congr_of_cfl {qN₁ qN₂ : ℝ → ℝ → ℝ} {a b dt dx dy : ℝ} {i j : ℤ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt) (hcfl : advectionCfl a b dt dx dy ≤ 1)
    (heq : ∀ x' y',
      x' ∈ Set.Icc (cellLeftEdge dx (i - 1)) (cellRightEdge dx (i + 1)) →
      y' ∈ Set.Icc (cellLeftEdge dy (j - 1)) (cellRightEdge dy (j + 1)) →
      qN₁ x' y' = qN₂ x' y') :
    advectionPointHalf qN₁ a b dt (cellRightEdge dx i) (cellLeftEdge dy j) =
        advectionPointHalf qN₂ a b dt (cellRightEdge dx i) (cellLeftEdge dy j) ∧
      advectionPointNext qN₁ a b dt (cellRightEdge dx i) (cellLeftEdge dy j) =
        advectionPointNext qN₂ a b dt (cellRightEdge dx i) (cellLeftEdge dy j) := by
  have hx : cellRightEdge dx i ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) :=
    ⟨(cellLeftEdge_lt_cellRightEdge hdx i).le, le_rfl⟩
  have hy : cellLeftEdge dy j ∈ Set.Icc (cellLeftEdge dy j) (cellRightEdge dy j) :=
    ⟨le_rfl, (cellLeftEdge_lt_cellRightEdge hdy j).le⟩
  have hHalf := upwind_mem_neighbor_cells_of_cfl (τ := dt / 2) hdx hdy
    (by positivity) (by linarith) hcfl hx hy
  have hNext := upwind_mem_neighbor_cells_of_cfl (τ := dt) hdx hdy hdt le_rfl hcfl hx hy
  exact ⟨heq _ _ hHalf.1 hHalf.2, heq _ _ hNext.1 hNext.2⟩

/-- Non-vacuity witness: the test parameters $(a, b, \Delta t, \Delta x, \Delta y) =
(1, 1/2, 3/4, 1, 1)$ give exact Courant number $0.75$. -/
theorem advectionCfl_witness : advectionCfl 1 (1 / 2) (3 / 4) 1 1 = (0.75 : ℝ) := by
  rw [advectionCfl_def]
  norm_num

/-- Sharpness witness: when `advectionCfl > 1` (here $a = 2, \Delta t = 1, \Delta x = 1$), the
upwind point from the left edge of cell $0$ exits the one-cell neighborhood $[-3/2, 3/2]$. -/
theorem not_upwind_mem_neighbor_of_cfl_gt_one :
    1 < advectionCfl 2 0 1 1 1 ∧
      cellLeftEdge 1 0 - 2 * 1 ∉ Set.Icc (cellLeftEdge 1 (0 - 1)) (cellRightEdge 1 (0 + 1)) := by
  rw [advectionCfl_def, cellLeftEdge_def, cellLeftEdge_def, cellRightEdge_def, Set.mem_Icc]
  norm_num

end LinearAdvection

/-! ### Section 2.2: 2D Inviscid Burgers' Equation -/

section BurgersEquation

/-- Conservative form of the 2D inviscid Burgers equation
$\partial_t q + \partial_x(\frac{1}{2} q^2) + \partial_y(\frac{1}{2} q^2) = 0$. -/
def IsBurgersConsSol2D (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t,
    dt q x y t +
      dx (fun x' y' t' ↦ (1 / 2 : ℝ) * q x' y' t' ^ 2) x y t +
      dy (fun x' y' t' ↦ (1 / 2 : ℝ) * q x' y' t' ^ 2) x y t = 0

/-- Advective (quasilinear) form of the 2D inviscid Burgers equation
$\partial_t q + q\,\partial_x q + q\,\partial_y q = 0$. -/
def IsBurgersAdvSol2D (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, dt q x y t + q x y t * dx q x y t + q x y t * dy q x y t = 0

theorem isBurgersConsSol2D_iff (q : ℝ → ℝ → ℝ → ℝ) :
    IsBurgersConsSol2D q ↔
      ∀ x y t,
        dt q x y t +
          dx (fun x' y' t' ↦ (1 / 2 : ℝ) * q x' y' t' ^ 2) x y t +
          dy (fun x' y' t' ↦ (1 / 2 : ℝ) * q x' y' t' ^ 2) x y t = 0 :=
  Iff.rfl

theorem isBurgersAdvSol2D_iff (q : ℝ → ℝ → ℝ → ℝ) :
    IsBurgersAdvSol2D q ↔
      ∀ x y t, dt q x y t + q x y t * dx q x y t + q x y t * dy q x y t = 0 :=
  Iff.rfl

/-- Helper identity: $\partial_x(\frac{1}{2} q^2) = q\,\partial_x q$ whenever $q$ is
differentiable in $x$. -/
private theorem dx_half_sq {q : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hx : DifferentiableAt ℝ (fun s ↦ q s y t) x) :
    dx (fun x' y' t' ↦ (1 / 2 : ℝ) * q x' y' t' ^ 2) x y t = q x y t * dx q x y t := by
  have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * q s y t ^ 2)
      ((1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * q x y t ^ (2 - 1) * dx q x y t)) x :=
    (hx.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
  rw [dx_def, hsq.deriv]
  ring

/-- Helper identity: $\partial_y(\frac{1}{2} q^2) = q\,\partial_y q$ whenever $q$ is
differentiable in $y$. -/
private theorem dy_half_sq {q : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hy : DifferentiableAt ℝ (fun s ↦ q x s t) y) :
    dy (fun x' y' t' ↦ (1 / 2 : ℝ) * q x' y' t' ^ 2) x y t = q x y t * dy q x y t := by
  have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * q x s t ^ 2)
      ((1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * q x y t ^ (2 - 1) * dy q x y t)) y :=
    (hy.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
  rw [dy_def, hsq.deriv]
  ring

/-- Smooth equivalence of conservative and advective forms of the 2D Burgers equation under
coordinatewise spatial differentiability. -/
theorem isBurgersConsSol2D_iff_isBurgersAdvSol2D {q : ℝ → ℝ → ℝ → ℝ}
    (hx : ∀ x y t, DifferentiableAt ℝ (fun s ↦ q s y t) x)
    (hy : ∀ x y t, DifferentiableAt ℝ (fun s ↦ q x s t) y) :
    IsBurgersConsSol2D q ↔ IsBurgersAdvSol2D q := by
  simp only [isBurgersConsSol2D_iff, isBurgersAdvSol2D_iff]
  constructor <;> intro h x y t
  · have hxy := h x y t
    rw [dx_half_sq (hx x y t), dy_half_sq (hy x y t)] at hxy
    exact hxy
  · rw [dx_half_sq (hx x y t), dy_half_sq (hy x y t)]
    exact h x y t

/-- Joint-differentiability specialization of `isBurgersConsSol2D_iff_isBurgersAdvSol2D`. -/
theorem isBurgersConsSol2D_iff_isBurgersAdvSol2D_of_differentiable {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2)) :
    IsBurgersConsSol2D q ↔ IsBurgersAdvSol2D q :=
  isBurgersConsSol2D_iff_isBurgersAdvSol2D
    (fun x y t ↦ differentiableAt_x_of_joint (hq (x, y, t)))
    (fun x y t ↦ differentiableAt_y_of_joint (hq (x, y, t)))

/-- Characteristic invariance for the 2D Burgers equation: along any characteristic trajectory
$(x(t), y(t))$ satisfying $x'(t) = q(x(t), y(t), t)$ and $y'(t) = q(x(t), y(t), t)$, a jointly
differentiable solution $q$ of `IsBurgersAdvSol2D q` is constant, the characteristic is a straight
line, and $q$ satisfies the implicit characteristic evolution formula along the trajectory. -/
theorem burgers_constant_along_characteristics {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2))
    (hsol : IsBurgersAdvSol2D q) {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (q (x t) (y t) t) t)
    (hy : ∀ t, HasDerivAt y (q (x t) (y t) t) t) :
    (∀ t, q (x t) (y t) t = q (x 0) (y 0) 0) ∧
      (∀ t, x t = x 0 + q (x 0) (y 0) 0 * t ∧ y t = y 0 + q (x 0) (y 0) 0 * t) ∧
      (∀ t, q (x t) (y t) t = q (x t - q (x t) (y t) t * t) (y t - q (x t) (y t) t * t) 0) := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ q (x s) (y s) s) 0 t := by
    intro t
    have hcomp : HasDerivAt (fun s ↦ q (x s) (y s) s)
        (q (x t) (y t) t * dx q (x t) (y t) t +
          q (x t) (y t) t * dy q (x t) (y t) t + 1 * dt q (x t) (y t) t) t := by
      simpa only [id_eq] using
        hasDerivAt_comp_prod3 (hq (x t, y t, t)) (hx t) (hy t) (hasDerivAt_id t)
    have hpde := hsol (x t) (y t) t
    have hzero : q (x t) (y t) t * dx q (x t) (y t) t +
        q (x t) (y t) t * dy q (x t) (y t) t + 1 * dt q (x t) (y t) t = 0 := by
      linarith
    rwa [hzero] at hcomp
  have hconst : ∀ t, q (x t) (y t) t = q (x 0) (y 0) 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have hline : ∀ t, x t = x 0 + q (x 0) (y 0) 0 * t ∧ y t = y 0 + q (x 0) (y 0) 0 * t := by
    let w := q (x 0) (y 0) 0
    have hxlin : ∀ t, x t - w * t = x 0 - w * 0 := by
      intro t
      have hdiffx : ∀ s, HasDerivAt (fun r ↦ x r - w * r) 0 s := by
        intro s
        have hxs : HasDerivAt x w s := by simpa [w, hconst s] using hx s
        have hws : HasDerivAt (fun r ↦ w * r) w s := by
          simpa using (hasDerivAt_id s).const_mul w
        simpa using hxs.fun_sub hws
      exact is_const_of_deriv_eq_zero (fun s ↦ (hdiffx s).differentiableAt)
        (fun s ↦ (hdiffx s).deriv) t 0
    have hylin : ∀ t, y t - w * t = y 0 - w * 0 := by
      intro t
      have hdiffy : ∀ s, HasDerivAt (fun r ↦ y r - w * r) 0 s := by
        intro s
        have hys : HasDerivAt y w s := by simpa [w, hconst s] using hy s
        have hws : HasDerivAt (fun r ↦ w * r) w s := by
          simpa using (hasDerivAt_id s).const_mul w
        simpa using hys.fun_sub hws
      exact is_const_of_deriv_eq_zero (fun s ↦ (hdiffy s).differentiableAt)
        (fun s ↦ (hdiffy s).deriv) t 0
    intro t
    constructor
    · linarith [hxlin t]
    · linarith [hylin t]
  refine ⟨hconst, hline, fun t ↦ ?_⟩
  obtain ⟨hxt, hyt⟩ := hline t
  rw [hconst t]
  have hrx : x t - q (x 0) (y 0) 0 * t = x 0 := by linarith
  have hry : y t - q (x 0) (y 0) 0 * t = y 0 := by linarith
  rw [hrx, hry]

/-- Pointwise differential identity for the implicit Burgers characteristic equation:
whenever $q$ and $q_0$ are differentiable at $(x, y, t)$ and $(x - q t, y - q t)$ respectively,
and $q(x', y', t') = q_0(x' - q(x', y', t') t',\, y' - q(x', y', t') t')$ holds near $(x, y, t)$
along the coordinate axes, the Jacobian factor $1 + t(\partial_1 q_0 + \partial_2 q_0)$ is
automatically nonzero and $q$ satisfies the 2D Burgers equation at $(x, y, t)$. -/
theorem burgersAdvEqAt_of_implicit {q₀ : ℝ × ℝ → ℝ} {q : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hq₀ : DifferentiableAt ℝ q₀ (x - q x y t * t, y - q x y t * t))
    (hqx : DifferentiableAt ℝ (fun s ↦ q s y t) x)
    (hqy : DifferentiableAt ℝ (fun s ↦ q x s t) y)
    (hqt : DifferentiableAt ℝ (fun s ↦ q x y s) t)
    (hevx : ∀ᶠ s in nhds x, q s y t = q₀ (s - q s y t * t, y - q s y t * t))
    (hevy : ∀ᶠ s in nhds y, q x s t = q₀ (x - q x s t * t, s - q x s t * t))
    (hevt : ∀ᶠ s in nhds t, q x y s = q₀ (x - q x y s * s, y - q x y s * s)) :
    1 + t * (partial₁ q₀ (x - q x y t * t) (y - q x y t * t) +
        partial₂ q₀ (x - q x y t * t) (y - q x y t * t)) ≠ 0 ∧
      dt q x y t + q x y t * dx q x y t + q x y t * dy q x y t = 0 := by
  let u := x - q x y t * t
  let v := y - q x y t * t
  let p₁ := partial₁ q₀ u v
  let p₂ := partial₂ q₀ u v
  have hcompx : HasDerivAt (fun s ↦ q₀ (s - q s y t * t, y - q s y t * t))
      ((1 - dx q x y t * t) * p₁ + (-(dx q x y t * t)) * p₂) x := by
    have ha : HasDerivAt (fun s ↦ s - q s y t * t) (1 - dx q x y t * t) x :=
      (hasDerivAt_id x).fun_sub (hqx.hasDerivAt.mul_const t)
    have hb : HasDerivAt (fun s ↦ y - q s y t * t) (-(dx q x y t * t)) x := by
      have h : HasDerivAt (fun s ↦ y - q s y t * t) (0 - dx q x y t * t) x :=
        (hasDerivAt_const x y).fun_sub (hqx.hasDerivAt.mul_const t)
      simpa only [zero_sub] using h
    exact hasDerivAt_comp_prod2 hq₀ ha hb
  have hcompy : HasDerivAt (fun s ↦ q₀ (x - q x s t * t, s - q x s t * t))
      ((-(dy q x y t * t)) * p₁ + (1 - dy q x y t * t) * p₂) y := by
    have ha : HasDerivAt (fun s ↦ x - q x s t * t) (-(dy q x y t * t)) y := by
      have h : HasDerivAt (fun s ↦ x - q x s t * t) (0 - dy q x y t * t) y :=
        (hasDerivAt_const y x).fun_sub (hqy.hasDerivAt.mul_const t)
      simpa only [zero_sub] using h
    have hb : HasDerivAt (fun s ↦ s - q x s t * t) (1 - dy q x y t * t) y :=
      (hasDerivAt_id y).fun_sub (hqy.hasDerivAt.mul_const t)
    exact hasDerivAt_comp_prod2 hq₀ ha hb
  have hcompt : HasDerivAt (fun s ↦ q₀ (x - q x y s * s, y - q x y s * s))
      ((-(dt q x y t * t + q x y t * 1)) * p₁ + (-(dt q x y t * t + q x y t * 1)) * p₂) t := by
    have hprod : HasDerivAt (fun s ↦ q x y s * s) (dt q x y t * t + q x y t * 1) t :=
      hqt.hasDerivAt.mul (hasDerivAt_id t)
    have ha : HasDerivAt (fun s ↦ x - q x y s * s) (-(dt q x y t * t + q x y t * 1)) t := by
      have h : HasDerivAt (fun s ↦ x - q x y s * s) (0 - (dt q x y t * t + q x y t * 1)) t :=
        (hasDerivAt_const t x).fun_sub hprod
      simpa only [zero_sub] using h
    have hb : HasDerivAt (fun s ↦ y - q x y s * s) (-(dt q x y t * t + q x y t * 1)) t := by
      have h : HasDerivAt (fun s ↦ y - q x y s * s) (0 - (dt q x y t * t + q x y t * 1)) t :=
        (hasDerivAt_const t y).fun_sub hprod
      simpa only [zero_sub] using h
    exact hasDerivAt_comp_prod2 hq₀ ha hb
  have hqx_eq : dx q x y t = (1 - dx q x y t * t) * p₁ + (-(dx q x y t * t)) * p₂ := by
    calc
      dx q x y t = deriv (fun s ↦ q s y t) x := dx_def q x y t
      _ = deriv (fun s ↦ q₀ (s - q s y t * t, y - q s y t * t)) x :=
        Filter.EventuallyEq.deriv_eq hevx
      _ = (1 - dx q x y t * t) * p₁ + (-(dx q x y t * t)) * p₂ := hcompx.deriv
  have hqy_eq : dy q x y t = (-(dy q x y t * t)) * p₁ + (1 - dy q x y t * t) * p₂ := by
    calc
      dy q x y t = deriv (fun s ↦ q x s t) y := dy_def q x y t
      _ = deriv (fun s ↦ q₀ (x - q x s t * t, s - q x s t * t)) y :=
        Filter.EventuallyEq.deriv_eq hevy
      _ = (-(dy q x y t * t)) * p₁ + (1 - dy q x y t * t) * p₂ := hcompy.deriv
  have hqt_eq : dt q x y t =
      (-(dt q x y t * t + q x y t * 1)) * p₁ + (-(dt q x y t * t + q x y t * 1)) * p₂ := by
    calc
      dt q x y t = deriv (fun s ↦ q x y s) t := dt_def q x y t
      _ = deriv (fun s ↦ q₀ (x - q x y s * s, y - q x y s * s)) t :=
        Filter.EventuallyEq.deriv_eq hevt
      _ = (-(dt q x y t * t + q x y t * 1)) * p₁ +
          (-(dt q x y t * t + q x y t * 1)) * p₂ := hcompt.deriv
  have hinv : (1 + t * (p₁ + p₂)) * (1 - t * (dx q x y t + dy q x y t)) = 1 := by
    linear_combination -t * hqx_eq - t * hqy_eq
  have hne : 1 + t * (p₁ + p₂) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hinv
    norm_num at hinv
  have hscaled : (1 + t * (p₁ + p₂)) *
      (dt q x y t + q x y t * dx q x y t + q x y t * dy q x y t) = 0 := by
    linear_combination hqt_eq + q x y t * hqx_eq + q x y t * hqy_eq
  exact ⟨hne, (mul_eq_zero.mp hscaled).resolve_left hne⟩

/-- Any differentiable field $q$ satisfying the global implicit characteristic identity
$q(x, y, t) = q_0(x - q(x, y, t) t,\, y - q(x, y, t) t)$ solves both the advective and
conservative forms of the 2D Burgers equation. -/
theorem isBurgersAdvSol2D_of_implicit {q₀ : ℝ × ℝ → ℝ} {q : ℝ → ℝ → ℝ → ℝ}
    (hq₀ : Differentiable ℝ q₀)
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2))
    (himp : ∀ x y t, q x y t = q₀ (x - q x y t * t, y - q x y t * t)) :
    IsBurgersAdvSol2D q ∧ IsBurgersConsSol2D q := by
  have hadv : IsBurgersAdvSol2D q := by
    intro x y t
    exact (burgersAdvEqAt_of_implicit (hq₀ _)
      (differentiableAt_x_of_joint (hq (x, y, t)))
      (differentiableAt_y_of_joint (hq (x, y, t)))
      (differentiableAt_t_of_joint (hq (x, y, t)))
      (Filter.Eventually.of_forall fun s ↦ himp s y t)
      (Filter.Eventually.of_forall fun s ↦ himp x s t)
      (Filter.Eventually.of_forall fun s ↦ himp x y s)).2
  exact ⟨hadv, (isBurgersConsSol2D_iff_isBurgersAdvSol2D_of_differentiable hq).mpr hadv⟩

/-- Specialization of `isBurgersAdvSol2D_of_implicit` directly to the initial slice
$q_0(x, y) = q(x, y, 0)$ in the implicit Burgers representation
$q(x, y, t) = q(x - q(x, y, t) t,\, y - q(x, y, t) t,\, 0)$. -/
theorem isBurgersAdvSol2D_of_eq_time_zero {q : ℝ → ℝ → ℝ → ℝ}
    (hq : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ q p.1 p.2.1 p.2.2))
    (himp : ∀ x y t, q x y t = q (x - q x y t * t) (y - q x y t * t) 0) :
    IsBurgersAdvSol2D q ∧ IsBurgersConsSol2D q := by
  have hq₀ : Differentiable ℝ (fun p : ℝ × ℝ ↦ q p.1 p.2 0) :=
    hq.comp (differentiable_fst.prodMk (differentiable_snd.prodMk (differentiable_const 0)))
  exact isBurgersAdvSol2D_of_implicit hq₀ hq himp

/-- Non-constant nonlinear witness: $q(x, y, t) = (x + y) / (1 + 2 t)$ satisfies the 2D Burgers
equation and the implicit characteristic equation for all $t \neq -1/2$. -/
theorem burgers_rational_witness {x y t : ℝ} (ht : 1 + 2 * t ≠ 0) :
    let q : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦ (x' + y') / (1 + 2 * t')
    q x y t = (x - q x y t * t) + (y - q x y t * t) ∧
      dt q x y t + q x y t * dx q x y t + q x y t * dy q x y t = 0 := by
  intro q
  let q₀ : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have himp_at : ∀ x' y' t', 1 + 2 * t' ≠ 0 →
      q x' y' t' = q₀ (x' - q x' y' t' * t', y' - q x' y' t' * t') := by
    intro x' y' t' ht'
    dsimp [q, q₀]
    field_simp [ht']
    ring
  have hopen : ∀ᶠ t' in nhds t, 1 + 2 * t' ≠ 0 := by
    have hcont : Continuous fun t' : ℝ ↦ 1 + 2 * t' :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact hcont.continuousAt.eventually_ne ht
  have hqx : DifferentiableAt ℝ (fun s ↦ q s y t) x :=
    ((differentiableAt_id.add_const y).div_const (1 + 2 * t))
  have hqy : DifferentiableAt ℝ (fun s ↦ q x s t) y :=
    (((differentiableAt_const x).add differentiableAt_id).div_const (1 + 2 * t))
  have hqt : DifferentiableAt ℝ (fun s ↦ q x y s) t :=
    (differentiableAt_const (x + y)).div
      ((differentiableAt_const 1).add (differentiableAt_id.const_mul 2)) ht
  have hpde := (burgersAdvEqAt_of_implicit
    (differentiable_fst.add differentiable_snd _)
    hqx hqy hqt
    (Filter.Eventually.of_forall fun s ↦ himp_at s y t ht)
    (Filter.Eventually.of_forall fun s ↦ himp_at x s t ht)
    (hopen.mono fun s hs ↦ himp_at x y s hs)).2
  exact ⟨himp_at x y t ht, hpde⟩

/-- Picard fixed-point step $w \mapsto q^n(x - w \tau, y - w \tau)$ for approximating the
implicit Burgers characteristic wave speed at $(x, y)$ over time step $\tau$. -/
def burgersCharStep (qN : ℝ → ℝ → ℝ) (x y tau w : ℝ) : ℝ :=
  qN (x - w * tau) (y - w * tau)

theorem burgersCharStep_def (qN : ℝ → ℝ → ℝ) (x y tau w : ℝ) :
    burgersCharStep qN x y tau w = qN (x - w * tau) (y - w * tau) := rfl

@[simp, grind =]
theorem burgersCharStep_zero_tau (qN : ℝ → ℝ → ℝ) (x y w : ℝ) :
    burgersCharStep qN x y 0 w = qN x y := by
  simp [burgersCharStep_def]

theorem burgersCharStep_const (c x y tau w : ℝ) :
    burgersCharStep (fun _ _ ↦ c) x y tau w = c := rfl

/-- Picard iteration $w^\ell = (q^n(x - (\cdot)\,\tau, y - (\cdot)\,\tau))^\ell(w^0)$ for the
2D Burgers characteristic wave speed. -/
def burgersIter (qN : ℝ → ℝ → ℝ) (x y tau w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | ℓ + 1 => burgersCharStep qN x y tau (burgersIter qN x y tau w₀ ℓ)

@[simp, grind =]
theorem burgersIter_zero (qN : ℝ → ℝ → ℝ) (x y tau w₀ : ℝ) :
    burgersIter qN x y tau w₀ 0 = w₀ := rfl

@[simp, grind =]
theorem burgersIter_succ (qN : ℝ → ℝ → ℝ) (x y tau w₀ : ℝ) (ℓ : ℕ) :
    burgersIter qN x y tau w₀ (ℓ + 1) =
      burgersCharStep qN x y tau (burgersIter qN x y tau w₀ ℓ) := rfl

/-- Equivalence between `burgersIter` and `Function.iterate` of `burgersCharStep`. -/
theorem burgersIter_eq_iterate (qN : ℝ → ℝ → ℝ) (x y tau w₀ : ℝ) (ℓ : ℕ) :
    burgersIter qN x y tau w₀ ℓ = (burgersCharStep qN x y tau)^[ℓ] w₀ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [burgersIter_succ, Function.iterate_succ_apply', ih]

/-- Half-step Picard iteration $\bigl(Q_{x, y}^{n+1/2}\bigr)^\ell$ with $\tau = \Delta t / 2$. -/
noncomputable def burgersIterHalf (qN : ℝ → ℝ → ℝ) (x y dt w₀ : ℝ) (ℓ : ℕ) : ℝ :=
  burgersIter qN x y (dt / 2) w₀ ℓ

/-- Full-step Picard iteration $\bigl(Q_{x, y}^{n+1}\bigr)^\ell$ with $\tau = \Delta t$. -/
def burgersIterNext (qN : ℝ → ℝ → ℝ) (x y dt w₀ : ℝ) (ℓ : ℕ) : ℝ :=
  burgersIter qN x y dt w₀ ℓ

theorem burgersIterHalf_def (qN : ℝ → ℝ → ℝ) (x y dt w₀ : ℝ) (ℓ : ℕ) :
    burgersIterHalf qN x y dt w₀ ℓ = burgersIter qN x y (dt / 2) w₀ ℓ := rfl

theorem burgersIterNext_def (qN : ℝ → ℝ → ℝ) (x y dt w₀ : ℝ) (ℓ : ℕ) :
    burgersIterNext qN x y dt w₀ ℓ = burgersIter qN x y dt w₀ ℓ := rfl

/-- Initial wave-speed guess at vertical edge $(i - 1/2, j)$ obtained by averaging the two
horizontally adjacent cell averages $\frac{1}{2}(Q_{i-1, j}^n + Q_{i, j}^n)$. -/
noncomputable def burgersInitEdgeX (Q : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (Q (i - 1) j + Q i j)

/-- Initial wave-speed guess at cell corner $(i - 1/2, j - 1/2)$ obtained by averaging the four
adjacent cell averages $\frac{1}{4}(Q_{i-1, j}^n + Q_{i, j}^n + Q_{i-1, j-1}^n + Q_{i, j-1}^n)$.
-/
noncomputable def burgersInitCorner (Q : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 4 : ℝ) * (Q (i - 1) j + Q i j + Q (i - 1) (j - 1) + Q i (j - 1))

/-- Initial wave-speed guess at horizontal edge $(i, j - 1/2)$ obtained by averaging the two
vertically adjacent cell averages $\frac{1}{2}(Q_{i, j}^n + Q_{i, j-1}^n)$. -/
noncomputable def burgersInitEdgeY (Q : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (Q i j + Q i (j - 1))

theorem burgersInitEdgeX_def (Q : ℤ → ℤ → ℝ) (i j : ℤ) :
    burgersInitEdgeX Q i j = (1 / 2 : ℝ) * (Q (i - 1) j + Q i j) := rfl

theorem burgersInitCorner_def (Q : ℤ → ℤ → ℝ) (i j : ℤ) :
    burgersInitCorner Q i j =
      (1 / 4 : ℝ) * (Q (i - 1) j + Q i j + Q (i - 1) (j - 1) + Q i (j - 1)) := rfl

theorem burgersInitEdgeY_def (Q : ℤ → ℤ → ℝ) (i j : ℤ) :
    burgersInitEdgeY Q i j = (1 / 2 : ℝ) * (Q i j + Q i (j - 1)) := rfl

theorem burgersInitEdgeX_const (c : ℝ) (i j : ℤ) :
    burgersInitEdgeX (fun _ _ ↦ c) i j = c := by
  rw [burgersInitEdgeX_def]; ring

theorem burgersInitCorner_const (c : ℝ) (i j : ℤ) :
    burgersInitCorner (fun _ _ ↦ c) i j = c := by
  rw [burgersInitCorner_def]; ring

theorem burgersInitEdgeY_const (c : ℝ) (i j : ℤ) :
    burgersInitEdgeY (fun _ _ ↦ c) i j = c := by
  rw [burgersInitEdgeY_def]; ring

/-- Bounds preservation of the three cell-average initial wave-speed guesses. -/
theorem burgersInit_mem_Icc {Q : ℤ → ℤ → ℝ} {m M : ℝ}
    (hQ : ∀ a b, Q a b ∈ Set.Icc m M) (i j : ℤ) :
    burgersInitEdgeX Q i j ∈ Set.Icc m M ∧
      burgersInitCorner Q i j ∈ Set.Icc m M ∧
      burgersInitEdgeY Q i j ∈ Set.Icc m M := by
  have h1 := hQ (i - 1) j
  have h2 := hQ i j
  have h3 := hQ (i - 1) (j - 1)
  have h4 := hQ i (j - 1)
  rw [burgersInitEdgeX_def, burgersInitCorner_def, burgersInitEdgeY_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- Any global supremum-norm Lipschitz constant `L` for `qN` is automatically nonnegative. -/
theorem nonneg_of_sup_lipschitz {qN : ℝ → ℝ → ℝ} {L : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂, |qN x₁ y₁ - qN x₂ y₂| ≤ L * max |x₁ - x₂| |y₁ - y₂|) :
    0 ≤ L := by
  have h := hLip 1 0 0 0
  have hmax : max |(1 : ℝ) - 0| |(0 : ℝ) - 0| = 1 := by norm_num
  rw [hmax, mul_one] at h
  exact (abs_nonneg _).trans h

/-- Any global Euclidean-norm Lipschitz constant `L` for `qN` is automatically nonnegative. -/
theorem nonneg_of_euclidean_lipschitz {qN : ℝ → ℝ → ℝ} {L : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂,
      |qN x₁ y₁ - qN x₂ y₂| ≤ L * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) :
    0 ≤ L := by
  have h := hLip 1 0 0 0
  have hsq : Real.sqrt (((1 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2) = 1 := by norm_num
  rw [hsq, mul_one] at h
  exact (abs_nonneg _).trans h

/-- Lipschitz bound for `burgersCharStep` under a supremum-norm Lipschitz hypothesis on `qN` and
`0 ≤ tau`. -/
theorem lipschitzWith_burgersCharStep {qN : ℝ → ℝ → ℝ} {L x y tau : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂, |qN x₁ y₁ - qN x₂ y₂| ≤ L * max |x₁ - x₂| |y₁ - y₂|)
    (hτ : 0 ≤ tau) :
    LipschitzWith ⟨L * tau, mul_nonneg (nonneg_of_sup_lipschitz hLip) hτ⟩
      (burgersCharStep qN x y tau) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, burgersCharStep_def, burgersCharStep_def]
  have hx : |(x - w₁ * tau) - (x - w₂ * tau)| = tau * |w₁ - w₂| := by
    rw [show (x - w₁ * tau) - (x - w₂ * tau) = -(tau * (w₁ - w₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg hτ]
  have hy : |(y - w₁ * tau) - (y - w₂ * tau)| = tau * |w₁ - w₂| := by
    rw [show (y - w₁ * tau) - (y - w₂ * tau) = -(tau * (w₁ - w₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg hτ]
  calc
    |qN (x - w₁ * tau) (y - w₁ * tau) - qN (x - w₂ * tau) (y - w₂ * tau)|
        ≤ L * max |(x - w₁ * tau) - (x - w₂ * tau)| |(y - w₁ * tau) - (y - w₂ * tau)| :=
      hLip _ _ _ _
    _ = L * (tau * |w₁ - w₂|) := by rw [hx, hy, max_self]
    _ = ((⟨L * tau, mul_nonneg (nonneg_of_sup_lipschitz hLip) hτ⟩ : NNReal) : ℝ) * |w₁ - w₂| := by
      simp [mul_assoc]

/-- Contraction property of `burgersCharStep` on `ℝ` when `qN` is `L`-Lipschitz in the supremum
norm and `L * tau < 1` with `0 ≤ tau`. -/
theorem contractingWith_burgersCharStep {qN : ℝ → ℝ → ℝ} {L x y tau : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂, |qN x₁ y₁ - qN x₂ y₂| ≤ L * max |x₁ - x₂| |y₁ - y₂|)
    (hτ : 0 ≤ tau) (hr : L * tau < 1) :
    ContractingWith ⟨L * tau, mul_nonneg (nonneg_of_sup_lipschitz hLip) hτ⟩
      (burgersCharStep qN x y tau) :=
  ⟨NNReal.coe_lt_coe.mp hr, lipschitzWith_burgersCharStep hLip hτ⟩

/-- Euclidean-norm Lipschitz bound for `burgersCharStep`: if `qN` is `L`-Lipschitz in the
Euclidean norm on $\mathbb{R}^2$ and `0 ≤ tau`, then `burgersCharStep qN x y tau` has Lipschitz
constant $\sqrt{2}\,L\,\tau$. -/
theorem lipschitzWith_burgersCharStep_euclidean {qN : ℝ → ℝ → ℝ} {L x y tau : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂,
      |qN x₁ y₁ - qN x₂ y₂| ≤ L * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2))
    (hτ : 0 ≤ tau) :
    LipschitzWith
      ⟨Real.sqrt 2 * L * tau,
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (nonneg_of_euclidean_lipschitz hLip)) hτ⟩
      (burgersCharStep qN x y tau) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, burgersCharStep_def, burgersCharStep_def]
  have hsq : Real.sqrt (((x - w₁ * tau) - (x - w₂ * tau)) ^ 2 +
      ((y - w₁ * tau) - (y - w₂ * tau)) ^ 2) = Real.sqrt 2 * (tau * |w₁ - w₂|) := by
    have heq : ((x - w₁ * tau) - (x - w₂ * tau)) ^ 2 + ((y - w₁ * tau) - (y - w₂ * tau)) ^ 2 =
        2 * (tau * (w₁ - w₂)) ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hτ]
  calc
    |qN (x - w₁ * tau) (y - w₁ * tau) - qN (x - w₂ * tau) (y - w₂ * tau)|
        ≤ L * Real.sqrt (((x - w₁ * tau) - (x - w₂ * tau)) ^ 2 +
            ((y - w₁ * tau) - (y - w₂ * tau)) ^ 2) := hLip _ _ _ _
    _ = Real.sqrt 2 * L * tau * |w₁ - w₂| := by rw [hsq]; ring
    _ = ((⟨Real.sqrt 2 * L * tau,
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
            (nonneg_of_euclidean_lipschitz hLip)) hτ⟩ : NNReal) : ℝ) * |w₁ - w₂| := by
      rfl

/-- Euclidean-norm contraction property of `burgersCharStep` when $\sqrt{2}\,L\,\tau < 1$. -/
theorem contractingWith_burgersCharStep_euclidean {qN : ℝ → ℝ → ℝ} {L x y tau : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂,
      |qN x₁ y₁ - qN x₂ y₂| ≤ L * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2))
    (hτ : 0 ≤ tau) (hr : Real.sqrt 2 * L * tau < 1) :
    ContractingWith
      ⟨Real.sqrt 2 * L * tau,
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (nonneg_of_euclidean_lipschitz hLip)) hτ⟩
      (burgersCharStep qN x y tau) :=
  ⟨NNReal.coe_lt_coe.mp hr, lipschitzWith_burgersCharStep_euclidean hLip hτ⟩

/-- Existence and uniqueness of the fixed point $w^* = q^n(x - w^*\tau, y - w^*\tau)$ when `qN`
is `L`-Lipschitz in the supremum norm and $0 \le \tau$ with $L \tau < 1$. -/
theorem existsUnique_burgersChar_fixedPt {qN : ℝ → ℝ → ℝ} {L x y tau : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂, |qN x₁ y₁ - qN x₂ y₂| ≤ L * max |x₁ - x₂| |y₁ - y₂|)
    (hτ : 0 ≤ tau) (hr : L * tau < 1) :
    ∃! w, burgersCharStep qN x y tau w = w := by
  have hc := contractingWith_burgersCharStep (x := x) (y := y) hLip hτ hr
  refine ⟨hc.fixedPoint (burgersCharStep qN x y tau), hc.fixedPoint_isFixedPt, fun w hw ↦ ?_⟩
  exact hc.fixedPoint_unique hw

/-- Geometric error decay at each Picard step: for any fixed point $w^*$ of `burgersCharStep`,
$|w^\ell - w^*| \le (L \tau)^\ell\,|w^0 - w^*|$. -/
theorem burgersIter_dist_fixedPt_le {qN : ℝ → ℝ → ℝ} {L x y tau w₀ wStar : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂, |qN x₁ y₁ - qN x₂ y₂| ≤ L * max |x₁ - x₂| |y₁ - y₂|)
    (hτ : 0 ≤ tau) (hw : burgersCharStep qN x y tau wStar = wStar) (ℓ : ℕ) :
    |burgersIter qN x y tau w₀ ℓ - wStar| ≤ (L * tau) ^ ℓ * |w₀ - wStar| := by
  have hl := lipschitzWith_burgersCharStep (x := x) (y := y) hLip hτ
  have hLτ : 0 ≤ L * tau := mul_nonneg (nonneg_of_sup_lipschitz hLip) hτ
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [burgersIter_succ]
    have hstep := hl.dist_le_mul (burgersIter qN x y tau w₀ ℓ) wStar
    rw [hw, Real.dist_eq, Real.dist_eq] at hstep
    calc
      |burgersCharStep qN x y tau (burgersIter qN x y tau w₀ ℓ) - wStar|
          ≤ (L * tau) * |burgersIter qN x y tau w₀ ℓ - wStar| := hstep
      _ ≤ (L * tau) * ((L * tau) ^ ℓ * |w₀ - wStar|) := mul_le_mul_of_nonneg_left ih hLτ
      _ = (L * tau) ^ (ℓ + 1) * |w₀ - wStar| := by ring

/-- Order-improvement theorem: starting from a first-order accurate initial guess
$|w^0 - w^*| \le C \tau$, the $\ell$-th Picard iterate satisfies
$|w^\ell - w^*| \le C L^\ell \tau^{\ell + 1}$, gaining one power of $\tau$ per iteration. -/
theorem burgersIter_order_of_first_order_init {qN : ℝ → ℝ → ℝ} {L x y tau w₀ wStar C : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂, |qN x₁ y₁ - qN x₂ y₂| ≤ L * max |x₁ - x₂| |y₁ - y₂|)
    (hτ : 0 ≤ tau) (hw : burgersCharStep qN x y tau wStar = wStar)
    (hinit : |w₀ - wStar| ≤ C * tau) (ℓ : ℕ) :
    |burgersIter qN x y tau w₀ ℓ - wStar| ≤ C * L ^ ℓ * tau ^ (ℓ + 1) := by
  have hLτ : 0 ≤ L * tau := mul_nonneg (nonneg_of_sup_lipschitz hLip) hτ
  calc
    |burgersIter qN x y tau w₀ ℓ - wStar|
        ≤ (L * tau) ^ ℓ * |w₀ - wStar| := burgersIter_dist_fixedPt_le hLip hτ hw ℓ
    _ ≤ (L * tau) ^ ℓ * (C * tau) := mul_le_mul_of_nonneg_left hinit (pow_nonneg hLτ ℓ)
    _ = C * L ^ ℓ * tau ^ (ℓ + 1) := by rw [mul_pow]; ring

/-- Convergence of the Picard iterates and a priori contraction error bound in terms of the initial
residual $|w^0 - \mathrm{step}(w^0)|$. -/
theorem tendsto_burgersIter_fixedPt {qN : ℝ → ℝ → ℝ} {L x y tau w₀ : ℝ}
    (hLip : ∀ x₁ y₁ x₂ y₂, |qN x₁ y₁ - qN x₂ y₂| ≤ L * max |x₁ - x₂| |y₁ - y₂|)
    (hτ : 0 ≤ tau) (hr : L * tau < 1) :
    ∃! wStar, burgersCharStep qN x y tau wStar = wStar ∧
      Filter.Tendsto (burgersIter qN x y tau w₀) Filter.atTop (nhds wStar) ∧
      ∀ ℓ : ℕ, |burgersIter qN x y tau w₀ ℓ - wStar| ≤
        |w₀ - burgersCharStep qN x y tau w₀| * (L * tau) ^ ℓ / (1 - L * tau) := by
  have hc := contractingWith_burgersCharStep (x := x) (y := y) hLip hτ hr
  let wStar := hc.fixedPoint (burgersCharStep qN x y tau)
  refine ⟨wStar, ⟨hc.fixedPoint_isFixedPt, ?_, ?_⟩, fun w hw ↦ hc.fixedPoint_unique hw.1⟩
  · exact (hc.tendsto_iterate_fixedPoint w₀).congr fun ℓ ↦
      (burgersIter_eq_iterate qN x y tau w₀ ℓ).symm
  · intro ℓ
    have hap := hc.apriori_dist_iterate_fixedPoint_le w₀ ℓ
    rw [← burgersIter_eq_iterate, Real.dist_eq, Real.dist_eq] at hap
    exact hap

/-- Non-vacuity witness: for $q^n(x, y) = \frac{1}{2}(x + y)$ and $\tau = \frac{1}{2}$,
`burgersCharStep` contracts with Lipschitz constant $1/2 < 1$ and unique fixed point
$(x + y) / 3$. -/
theorem burgersCharStep_contraction_witness (x y : ℝ) :
    ContractingWith ⟨1 / 2, by norm_num⟩
      (burgersCharStep (fun x' y' ↦ (1 / 2 : ℝ) * (x' + y')) x y (1 / 2)) ∧
      burgersCharStep (fun x' y' ↦ (1 / 2 : ℝ) * (x' + y')) x y (1 / 2) ((x + y) / 3) =
        (x + y) / 3 := by
  have hLip : ∀ x₁ y₁ x₂ y₂ : ℝ,
      |(1 / 2 : ℝ) * (x₁ + y₁) - (1 / 2 : ℝ) * (x₂ + y₂)| ≤ 1 * max |x₁ - x₂| |y₁ - y₂| := by
    intro x₁ y₁ x₂ y₂
    have hsum : |(1 / 2 : ℝ) * (x₁ + y₁) - (1 / 2 : ℝ) * (x₂ + y₂)| =
        (1 / 2 : ℝ) * |(x₁ - x₂) + (y₁ - y₂)| := by
      rw [show (1 / 2 : ℝ) * (x₁ + y₁) - (1 / 2 : ℝ) * (x₂ + y₂) =
        (1 / 2 : ℝ) * ((x₁ - x₂) + (y₁ - y₂)) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri : |(x₁ - x₂) + (y₁ - y₂)| ≤ |x₁ - x₂| + |y₁ - y₂| := abs_add_le _ _
    have hmax : |x₁ - x₂| + |y₁ - y₂| ≤ 2 * max |x₁ - x₂| |y₁ - y₂| := by
      linarith [le_max_left |x₁ - x₂| |y₁ - y₂|, le_max_right |x₁ - x₂| |y₁ - y₂|]
    linarith
  have hc := contractingWith_burgersCharStep (x := x) (y := y) (tau := (1 / 2 : ℝ))
    hLip (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simpa [show (⟨(1 : ℝ) * (1 / 2 : ℝ),
      mul_nonneg (nonneg_of_sup_lipschitz hLip) (by norm_num)⟩ : NNReal) =
      ⟨1 / 2, by norm_num⟩ by ext; norm_num] using hc
  · rw [burgersCharStep_def]; ring

/-- Sharpness witness: at the boundary $L \tau = 1$ (with $q^n(x', y') = -\frac{1}{2}(x' + y')$,
$L = 1$, $\tau = 1$, $x = 1$, $y = 0$), `burgersCharStep` admits no fixed point. -/
theorem not_exists_burgersChar_fixedPt_at_boundary :
    ¬ ∃ w, burgersCharStep (fun x' y' ↦ -(1 / 2 : ℝ) * (x' + y')) 1 0 1 w = w := by
  rintro ⟨w, hw⟩
  rw [burgersCharStep_def] at hw
  linarith

end BurgersEquation

end Papers.arxiv_2205_07572
