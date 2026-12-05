module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Babaei, Kimia Mohammadi Mohammadi,
   Zeinab Hajimohammadi, Kourosh Parand, "JDNN: Jacobi Deep Neural Network for Solving Telegraph
   Equation", arXiv:2212.12700, https://arxiv.org/abs/2212.12700. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Telegraph Equations, Spatial Laplacian Bridges, and Exact Examples

This module formalizes the continuous partial differential equation formulations and benchmark
exact solutions from Sections 1, 2, and 5 of Babaei, Mohammadi Mohammadi, Hajimohammadi, and
Parand, *JDNN: Jacobi Deep Neural Network for Solving Telegraph Equation* (`arXiv:2212.12700`),
proved under standard Lean axioms.

## Main declarations

- **General `d`-dimensional telegraph PDE**: `telegraphResidual`, `telegraphResidual_def`,
  `telegraphResidual_eq_zero_iff`, `IsTelegraphPDE`, `isTelegraphPDE_iff`.
- **1D and 2D initial-boundary value problems**: `telegraphResidual1D`,
  `telegraphResidual1D_def`, `telegraphResidual1D_eq_zero_iff`, `IsTelegraphIBVP1D`,
  `isTelegraphIBVP1D_iff`, `IsTelegraphIBVP2D`, `isTelegraphIBVP2D_iff`.
- **Euclidean Laplacian coordinate bridges**: `laplacian_finOne_eq_iteratedDeriv`,
  `laplacian_finOne_eq_iteratedDeriv_coord`, `laplacian_finOne_comp_coord`,
  `telegraphResidual_one_eq_telegraphResidual1D`, `laplacian_finTwo_eq_iteratedDeriv`,
  `laplacian_finTwo_eq_iteratedDeriv_coord`.
- **Benchmark domain and Examples 1–4**: `unitSquare2D`, `unitSquare2D_def`,
  `mem_unitSquare2D_iff`, `ex1Exact`, `ex1Exact1D`, `ex1Exact_solves_pde`,
  `ex1Exact1D_solves_ibvp`, `ex2Exact`, `ex2Exact1D`, `ex2RHS`, `ex2RHS1D`,
  `ex2Exact_solves_pde`, `ex2Exact1D_solves_ibvp`, `ex3Exact`, `ex3RHS`,
  `ex3Exact_solves_pde`, `ex3Exact_solves_telegraph_repaired`,
  `ex3_velocity_ic_counterexample`, `ex3_velocity_ic_ne_printed`, `ex3_printed_ibvp_false`,
  `ex4Exact`, `ex4RHS`, `ex4Exact_solves_pde`, `ex4Exact_solves_telegraph`.

## Source correspondence

- `main.tex` (up to `\end{document}`):
  - Section 1: `telegraphResidual`, `IsTelegraphPDE`.
  - Section 2 (`\label{qlm1m}`–`\label{qlmmm}`): `telegraphResidual1D`, `IsTelegraphIBVP1D`
    (retaining the linear `+ β * u` term of `\ref{qlm1m}` and parameterizing Dirichlet boundary
    data `h₁ t`, `h₂ t` by time `t > 0` at `x = A` and `x = B`).
  - Section 2 (`\label{qlm1n}`–`\label{qlm3n}`): `IsTelegraphIBVP2D` on `Ω, Γ` with Dirichlet
    boundary data `u x t = h x t` on `Γ`.
  - Section 5 Example 1: `ex1Exact`, `ex1Exact1D`, `ex1Exact_solves_pde`,
    `ex1Exact1D_solves_ibvp`.
  - Section 5 Example 2: `ex2Exact`, `ex2Exact1D`, `ex2RHS`, `ex2RHS1D`,
    `ex2Exact_solves_pde`, `ex2Exact1D_solves_ibvp`.
  - Section 5 Example 3: `ex3Exact`, `ex3RHS`, `ex3Exact_solves_pde`,
    `ex3Exact_solves_telegraph_repaired`.
  - Section 5 Example 4: `ex4Exact`, `ex4RHS`, `ex4Exact_solves_pde`,
    `ex4Exact_solves_telegraph`.

## Formalization Notes

- **Section 5, Example 3 (`\label{ex3}`, `arXiv:2212.12700`, lines 494 and 501)**:
  The printed velocity initial condition states `u_t(x, y, 0) = x₁^2 + x₂^2 + 1` on
  `0 ≤ x₁, x₂ ≤ 1`, whereas the stated exact solution `u(x₁, x₂, t) = x₁^2 + x₂^2 + t` has
  `∂_t u(x₁, x₂, 0) = 1`. The repaired velocity initial condition `fun _ ↦ 1` is proved in
  `ex3Exact_solves_telegraph_repaired`, while `ex3_velocity_ic_counterexample`,
  `ex3_velocity_ic_ne_printed`, and `ex3_printed_ibvp_false` verify the discrepancy at
  `x₀ = (1, 0) ∈ [0, 1]²` and for every `x ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2212_12700

noncomputable section

open InnerProductSpace Laplacian
open scoped Topology

/-! ### Telegraph PDE and Initial-Boundary Value Formulations -/

section TelegraphEquations

/-- Pointwise residual of the `d`-dimensional telegraph equation
`∂_t² u + 2 α ∂_t u + β^2 u = Δ_x u + f(x, t)` at spatial point `x` and time `t`. -/
def telegraphResidual (d : ℕ) (α β : ℝ)
    (u f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  iteratedDeriv 2 (u x) t + 2 * α * iteratedDeriv 1 (u x) t + β ^ 2 * u x t -
    (Δ (fun y ↦ u y t) x + f x t)

/-- Definitional unfolding of `telegraphResidual`. -/
theorem telegraphResidual_def (d : ℕ) (α β : ℝ)
    (u f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    telegraphResidual d α β u f x t =
      iteratedDeriv 2 (u x) t + 2 * α * iteratedDeriv 1 (u x) t + β ^ 2 * u x t -
        (Δ (fun y ↦ u y t) x + f x t) := rfl

/-- Characterization of `telegraphResidual = 0` as equality of the telegraph operator and
`Δ_x u + f`. -/
@[simp, grind =]
theorem telegraphResidual_eq_zero_iff (d : ℕ) (α β : ℝ)
    (u f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    telegraphResidual d α β u f x t = 0 ↔
      iteratedDeriv 2 (u x) t + 2 * α * iteratedDeriv 1 (u x) t + β ^ 2 * u x t =
        Δ (fun y ↦ u y t) x + f x t :=
  sub_eq_zero

/-- Classical solution predicate for the `d`-dimensional telegraph PDE
`∂_t² u + 2 α ∂_t u + β^2 u = Δ_x u + f(x, t)` with explicit `C²` regularity in time and space. -/
def IsTelegraphPDE (d : ℕ) (α β : ℝ)
    (u f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ x, ContDiff ℝ 2 (u x)) ∧
    (∀ t, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
    (∀ x t, telegraphResidual d α β u f x t = 0)

/-- Characterization of `IsTelegraphPDE`. -/
theorem isTelegraphPDE_iff (d : ℕ) (α β : ℝ)
    (u f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsTelegraphPDE d α β u f ↔
      (∀ x, ContDiff ℝ 2 (u x)) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
        (∀ x t, telegraphResidual d α β u f x t = 0) :=
  Iff.rfl

/-- Pointwise residual of the 1D telegraph equation with linear reaction term `β u`:
`∂_t² u + 2 α ∂_t u + β u = ∂_x² u + f(x, t)` at `(x, t)`. -/
def telegraphResidual1D (α β : ℝ) (u f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv 2 (u x) t + 2 * α * iteratedDeriv 1 (u x) t + β * u x t -
    (iteratedDeriv 2 (fun y ↦ u y t) x + f x t)

/-- Definitional unfolding of `telegraphResidual1D`. -/
theorem telegraphResidual1D_def (α β : ℝ) (u f : ℝ → ℝ → ℝ) (x t : ℝ) :
    telegraphResidual1D α β u f x t =
      iteratedDeriv 2 (u x) t + 2 * α * iteratedDeriv 1 (u x) t + β * u x t -
        (iteratedDeriv 2 (fun y ↦ u y t) x + f x t) := rfl

/-- Characterization of `telegraphResidual1D = 0` as the 1D telegraph PDE identity. -/
@[simp, grind =]
theorem telegraphResidual1D_eq_zero_iff (α β : ℝ) (u f : ℝ → ℝ → ℝ) (x t : ℝ) :
    telegraphResidual1D α β u f x t = 0 ↔
      iteratedDeriv 2 (u x) t + 2 * α * iteratedDeriv 1 (u x) t + β * u x t =
        iteratedDeriv 2 (fun y ↦ u y t) x + f x t :=
  sub_eq_zero

/-- Classical initial-boundary value problem predicate for the 1D telegraph equation on
`Ω ⊆ [A, B]` and `t > 0`, with explicit `C²` regularity in time and space, initial position `g₁`,
initial velocity `g₂`, and Dirichlet boundary data `h₁`, `h₂` at `A` and `B`. -/
def IsTelegraphIBVP1D (α β A B : ℝ) (Ω : Set ℝ)
    (u f : ℝ → ℝ → ℝ) (g₁ g₂ h₁ h₂ : ℝ → ℝ) : Prop :=
  (Ω ⊆ Set.Icc A B) ∧
    (∀ x ∈ Ω, ContDiff ℝ 2 (u x)) ∧
    (∀ t > 0, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
    (∀ x ∈ Ω, ∀ t > 0, telegraphResidual1D α β u f x t = 0) ∧
    (∀ x ∈ Ω, u x 0 = g₁ x) ∧
    (∀ x ∈ Ω, iteratedDeriv 1 (u x) 0 = g₂ x) ∧
    (∀ t > 0, u A t = h₁ t) ∧
    (∀ t > 0, u B t = h₂ t)

/-- Characterization of `IsTelegraphIBVP1D`. -/
theorem isTelegraphIBVP1D_iff (α β A B : ℝ) (Ω : Set ℝ)
    (u f : ℝ → ℝ → ℝ) (g₁ g₂ h₁ h₂ : ℝ → ℝ) :
    IsTelegraphIBVP1D α β A B Ω u f g₁ g₂ h₁ h₂ ↔
      (Ω ⊆ Set.Icc A B) ∧
        (∀ x ∈ Ω, ContDiff ℝ 2 (u x)) ∧
        (∀ t > 0, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
        (∀ x ∈ Ω, ∀ t > 0, telegraphResidual1D α β u f x t = 0) ∧
        (∀ x ∈ Ω, u x 0 = g₁ x) ∧
        (∀ x ∈ Ω, iteratedDeriv 1 (u x) 0 = g₂ x) ∧
        (∀ t > 0, u A t = h₁ t) ∧
        (∀ t > 0, u B t = h₂ t) :=
  Iff.rfl

/-- Classical initial-boundary value problem predicate for the 2D telegraph equation on domain `Ω`
with boundary `Γ` for `t > 0`, explicit `C²` regularity in time and space, initial position `g₁`,
initial velocity `g₂`, and Dirichlet boundary condition `u x t = h x t` on `Γ`. -/
def IsTelegraphIBVP2D (α β : ℝ) (Ω Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (u f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, ContDiff ℝ 2 (u x)) ∧
    (∀ t > 0, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
    (∀ x ∈ Ω, ∀ t > 0, telegraphResidual 2 α β u f x t = 0) ∧
    (∀ x ∈ Ω, u x 0 = g₁ x) ∧
    (∀ x ∈ Ω, iteratedDeriv 1 (u x) 0 = g₂ x) ∧
    (∀ x ∈ Γ, ∀ t > 0, u x t = h x t)

/-- Characterization of `IsTelegraphIBVP2D`. -/
theorem isTelegraphIBVP2D_iff (α β : ℝ) (Ω Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (u f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsTelegraphIBVP2D α β Ω Γ u f g₁ g₂ h ↔
      (∀ x ∈ Ω, ContDiff ℝ 2 (u x)) ∧
        (∀ t > 0, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
        (∀ x ∈ Ω, ∀ t > 0, telegraphResidual 2 α β u f x t = 0) ∧
        (∀ x ∈ Ω, u x 0 = g₁ x) ∧
        (∀ x ∈ Ω, iteratedDeriv 1 (u x) 0 = g₂ x) ∧
        (∀ x ∈ Γ, ∀ t > 0, u x t = h x t) :=
  Iff.rfl

end TelegraphEquations

/-! ### Euclidean Laplacian Coordinate Bridges -/

section LaplacianBridges

private noncomputable def finOneLinearIsometry :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun s := WithLp.toLp 2 ![s]
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv s := rfl
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Fin.default_eq_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    rfl

/-- The Laplacian on `EuclideanSpace ℝ (Fin 1)` expressed as the second directional derivative
along `EuclideanSpace.single 0 1` at `0`. -/
theorem laplacian_finOne_eq_iteratedDeriv (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Δ φ x = iteratedDeriv 2 (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single 0 1)) 0 := by
  let l := finOneLinearIsometry
  have hcomp : φ = (fun s : ℝ ↦ φ (WithLp.toLp 2 ![s])) ∘ l := by
    funext y
    exact congrArg φ (l.left_inv y).symm
  have hΔ : Δ φ x = iteratedDeriv 2 (fun s : ℝ ↦ φ (WithLp.toLp 2 ![s])) (x 0) := by
    conv_lhs => rw [hcomp]
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right l
      (fun s : ℝ ↦ φ (WithLp.toLp 2 ![s])), Function.comp_apply,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real]
    rfl
  have hshift :
      (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single 0 1)) =
        fun s : ℝ ↦ φ (WithLp.toLp 2 ![x 0 + s]) := by
    funext s
    congr 1
    ext i
    fin_cases i
    simp
  rw [hΔ, hshift]
  have hcomp_add := iteratedDeriv_comp_const_add 2 (fun s : ℝ ↦ φ (WithLp.toLp 2 ![s])) (x 0)
  have hev := congrFun hcomp_add 0
  simpa only [Function.comp_apply, add_zero] using hev.symm

/-- The Laplacian on `EuclideanSpace ℝ (Fin 1)` expressed as `iteratedDeriv 2` in the single
coordinate `s ↦ φ (WithLp.toLp 2 ![s])` evaluated at `x 0`. -/
theorem laplacian_finOne_eq_iteratedDeriv_coord (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Δ φ x = iteratedDeriv 2 (fun s : ℝ ↦ φ (WithLp.toLp 2 ![s])) (x 0) := by
  rw [laplacian_finOne_eq_iteratedDeriv]
  have hshift :
      (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single 0 1)) =
        fun s : ℝ ↦ φ (WithLp.toLp 2 ![x 0 + s]) := by
    funext s
    congr 1
    ext i
    fin_cases i
    simp
  rw [hshift]
  have hev := congrFun
    (iteratedDeriv_comp_const_add 2 (fun s : ℝ ↦ φ (WithLp.toLp 2 ![s])) (x 0)) 0
  simpa only [Function.comp_apply, add_zero] using hev

/-- For any scalar function `g : ℝ → ℝ`, the Laplacian of `y ↦ g (y 0)` on
`EuclideanSpace ℝ (Fin 1)` equals `iteratedDeriv 2 g (x 0)`. -/
theorem laplacian_finOne_comp_coord (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) x = iteratedDeriv 2 g (x 0) := by
  rw [laplacian_finOne_eq_iteratedDeriv_coord]
  simp

/-- Bridge between the 1D telegraph residual (`telegraphResidual1D`) and the `d = 1` case of the
`d`-dimensional telegraph residual (`telegraphResidual 1`) when `β₀ ^ 2 = β`. -/
theorem telegraphResidual_one_eq_telegraphResidual1D (α β₀ β : ℝ) (hβ : β₀ ^ 2 = β)
    (u f : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    telegraphResidual 1 α β₀ (fun y s ↦ u (y 0) s) (fun y s ↦ f (y 0) s) x t =
      telegraphResidual1D α β u f (x 0) t := by
  rw [telegraphResidual_def, telegraphResidual1D_def,
    laplacian_finOne_comp_coord (fun y ↦ u y t) x, hβ]

private lemma iteratedFDeriv_two_diag_eq_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {x : E} (v : E) (hφ : ContDiffAt ℝ 2 φ x) :
    iteratedFDeriv ℝ 2 φ x ![v, v] = iteratedDeriv 2 (fun s : ℝ ↦ φ (x + s • v)) 0 := by
  let γ : ℝ → E := fun s ↦ x + s • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ s, HasDerivAt γ v s := fun s ↦ by
    simpa [γ] using (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const v)
  have hdiff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ (γ s) := by
    have hcd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
    have h0 : γ 0 = x := by simp [γ]
    filter_upwards [hγ_cont.continuousAt.eventually (h0 ▸ hcd_ev)] with s hs
    exact hs.differentiableAt (by norm_num)
  have hderiv_ev : deriv (fun r ↦ φ (γ r)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ φ (γ s) v := by
    filter_upwards [hdiff_ev] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).deriv
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ φ) (γ 0) := by
    have h0 : γ 0 = x := by simp [γ]
    rw [h0]
    exact (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_apply_deriv :
      HasDerivAt (fun s ↦ fderiv ℝ φ (γ s) v) (fderiv ℝ (fderiv ℝ φ) (γ 0) v v) 0 := by
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ φ (γ s)) (fderiv ℝ (fderiv ℝ φ) (γ 0) v) 0 :=
      hf'_diff.hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have h0 : γ 0 = x := by simp [γ]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, h_apply_deriv.deriv, h0,
    iteratedFDeriv_two_apply]
  rfl

/-- The Laplacian of a `C²` function `φ` on `EuclideanSpace ℝ (Fin 2)` equals the sum of its two
second directional derivatives along `EuclideanSpace.single 0 1` and
`EuclideanSpace.single 1 1`. -/
theorem laplacian_finTwo_eq_iteratedDeriv {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) :
    Δ φ x =
      iteratedDeriv 2 (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single 0 1)) 0 +
        iteratedDeriv 2 (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single 1 1)) 0 := by
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 2) ℝ)) x
  rw [hlap, Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply]
  rw [iteratedFDeriv_two_diag_eq_iteratedDeriv (EuclideanSpace.single 0 1) hφ,
    iteratedFDeriv_two_diag_eq_iteratedDeriv (EuclideanSpace.single 1 1) hφ]

/-- Coordinate form of the Laplacian of a `C²` function `φ` on `EuclideanSpace ℝ (Fin 2)` in terms
of `iteratedDeriv 2` in each coordinate. -/
theorem laplacian_finTwo_eq_iteratedDeriv_coord {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) :
    Δ φ x =
      iteratedDeriv 2 (fun s : ℝ ↦ φ (WithLp.toLp 2 ![s, x 1])) (x 0) +
        iteratedDeriv 2 (fun s : ℝ ↦ φ (WithLp.toLp 2 ![x 0, s])) (x 1) := by
  rw [laplacian_finTwo_eq_iteratedDeriv hφ]
  have h0 :
      (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single 0 1)) =
        fun s : ℝ ↦ φ (WithLp.toLp 2 ![x 0 + s, x 1]) := by
    funext s
    congr 1
    ext i
    fin_cases i <;> simp
  have h1 :
      (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single 1 1)) =
        fun s : ℝ ↦ φ (WithLp.toLp 2 ![x 0, x 1 + s]) := by
    funext s
    congr 1
    ext i
    fin_cases i <;> simp
  rw [h0, h1]
  have hev0 := congrFun
    (iteratedDeriv_comp_const_add 2 (fun s : ℝ ↦ φ (WithLp.toLp 2 ![s, x 1])) (x 0)) 0
  have hev1 := congrFun
    (iteratedDeriv_comp_const_add 2 (fun s : ℝ ↦ φ (WithLp.toLp 2 ![x 0, s])) (x 1)) 0
  simp only [add_zero] at hev0 hev1
  rw [hev0, hev1]

end LaplacianBridges

/-! ### Benchmark Domain and Examples 1–4 -/

section Examples

/-- The closed unit square `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `unitSquare2D`. -/
@[simp, grind =]
theorem mem_unitSquare2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquare2D ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-! #### Shared Smoothness and Second-Derivative Helpers -/

private lemma contDiff_coord_fn {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma iteratedDeriv_one_const_add (a t : ℝ) :
    iteratedDeriv 1 (fun s : ℝ ↦ a + s) t = 1 := by
  rw [iteratedDeriv_one]
  simp

private lemma iteratedDeriv_two_const_add (a t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ a + s) t = 0 := by
  have h1 : iteratedDeriv 1 (fun s : ℝ ↦ a + s) = fun _ ↦ (1 : ℝ) :=
    funext (iteratedDeriv_one_const_add a)
  rw [iteratedDeriv_succ, h1]
  simp

private lemma iteratedDeriv_two_sq_add_const (c x : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2 + c) x = 2 := by
  have h1 : iteratedDeriv 1 (fun s : ℝ ↦ s ^ 2 + c) = fun s ↦ 2 * s := by
    funext s
    rw [iteratedDeriv_one]
    simp
  rw [iteratedDeriv_succ, h1]
  simp

private lemma iteratedDeriv_one_const_mul_cos (c t : ℝ) :
    iteratedDeriv 1 (fun s : ℝ ↦ c * Real.cos s) t = -(c * Real.sin t) := by
  rw [iteratedDeriv_one]
  simp [mul_neg]

private lemma iteratedDeriv_two_const_mul_cos (c t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ c * Real.cos s) t = -(c * Real.cos t) := by
  have h1 : iteratedDeriv 1 (fun s : ℝ ↦ c * Real.cos s) = fun s ↦ -(c * Real.sin s) :=
    funext (iteratedDeriv_one_const_mul_cos c)
  rw [iteratedDeriv_succ, h1]
  simp

private lemma iteratedDeriv_two_const_mul_sin (c x : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ c * Real.sin s) x = -(c * Real.sin x) := by
  have h1 : iteratedDeriv 1 (fun s : ℝ ↦ c * Real.sin s) = fun s ↦ c * Real.cos s := by
    funext s
    rw [iteratedDeriv_one]
    exact ((Real.hasDerivAt_sin s).const_mul c).deriv
  rw [iteratedDeriv_succ, h1]
  simp [mul_neg]

/-! #### Example 1: `u(x, t) = exp(x - t)` -/

/-- Exact solution of Example 1 in `EuclideanSpace ℝ (Fin 1)` coordinates:
`ex1Exact x t = Real.exp (x 0 - t)`. -/
def ex1Exact (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  Real.exp (x 0 - t)

/-- Definitional unfolding of `ex1Exact`. -/
theorem ex1Exact_def (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ex1Exact x t = Real.exp (x 0 - t) := rfl

/-- Exact solution of Example 1 in scalar 1D coordinates: `ex1Exact1D x t = Real.exp (x - t)`. -/
def ex1Exact1D (x t : ℝ) : ℝ :=
  Real.exp (x - t)

/-- Definitional unfolding of `ex1Exact1D`. -/
theorem ex1Exact1D_def (x t : ℝ) :
    ex1Exact1D x t = Real.exp (x - t) := rfl

/-- `ex1Exact x` is smooth (`C^∞`) in time for every `x : EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_ex1Exact_time (x : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ ⊤ (ex1Exact x) :=
  Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)

/-- `y ↦ ex1Exact y t` is smooth (`C^∞`) in space for every `t : ℝ`. -/
theorem contDiff_ex1Exact_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ex1Exact y t) :=
  Real.contDiff_exp.comp ((contDiff_coord_fn 0).sub contDiff_const)

/-- `ex1Exact1D x` is smooth (`C^∞`) in time for every `x : ℝ`. -/
theorem contDiff_ex1Exact1D_time (x : ℝ) : ContDiff ℝ ⊤ (ex1Exact1D x) :=
  Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)

/-- `y ↦ ex1Exact1D y t` is smooth (`C^∞`) in space for every `t : ℝ`. -/
theorem contDiff_ex1Exact1D_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ ex1Exact1D y t) :=
  Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)

private lemma iteratedDeriv_one_exp_const_sub (a t : ℝ) :
    iteratedDeriv 1 (fun s : ℝ ↦ Real.exp (a - s)) t = -Real.exp (a - t) := by
  rw [iteratedDeriv_one]
  have hd : HasDerivAt (fun s : ℝ ↦ a - s) (-1) t := by
    simpa using (hasDerivAt_const t a).fun_sub (hasDerivAt_id t)
  exact ((Real.hasDerivAt_exp (a - t)).comp t hd).deriv.trans (by simp)

private lemma iteratedDeriv_two_exp_const_sub (a t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.exp (a - s)) t = Real.exp (a - t) := by
  have h1 : iteratedDeriv 1 (fun s : ℝ ↦ Real.exp (a - s)) = fun s ↦ -Real.exp (a - s) :=
    funext (iteratedDeriv_one_exp_const_sub a)
  rw [iteratedDeriv_succ, h1]
  have hd : HasDerivAt (fun s : ℝ ↦ a - s) (-1) t := by
    simpa using (hasDerivAt_const t a).fun_sub (hasDerivAt_id t)
  exact (((Real.hasDerivAt_exp (a - t)).comp t hd).neg).deriv.trans (by simp)

private lemma iteratedDeriv_two_exp_sub_const (t x : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.exp (s - t)) x = Real.exp (x - t) := by
  have h1 : iteratedDeriv 1 (fun s : ℝ ↦ Real.exp (s - t)) = fun s ↦ Real.exp (s - t) := by
    funext s
    rw [iteratedDeriv_one]
    simp
  rw [iteratedDeriv_succ, h1]
  simp

/-- `ex1Exact` has vanishing 1D telegraph residual for `α = 1 / 2`, `β = 1`, and `f = 0`. -/
theorem ex1Exact_residual_eq_zero (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    telegraphResidual 1 (1 / 2) 1 ex1Exact (fun _ _ ↦ 0) x t = 0 := by
  rw [telegraphResidual_def, laplacian_finOne_eq_iteratedDeriv_coord]
  have hfun_x : (fun s : ℝ ↦ ex1Exact (WithLp.toLp 2 ![s]) t) = fun s ↦ Real.exp (s - t) := by
    funext s; simp [ex1Exact_def]
  have hfun_t : ex1Exact x = fun s ↦ Real.exp (x 0 - s) := funext (ex1Exact_def x)
  rw [hfun_x, hfun_t, iteratedDeriv_two_exp_const_sub, iteratedDeriv_one_exp_const_sub,
    iteratedDeriv_two_exp_sub_const]
  dsimp only
  ring

/-- `ex1Exact` solves the global `d = 1` telegraph PDE for `α = 1 / 2`, `β = 1`, and `f = 0`. -/
theorem ex1Exact_solves_pde :
    IsTelegraphPDE 1 (1 / 2) 1 ex1Exact (fun _ _ ↦ 0) := by
  refine ⟨fun x ↦ (contDiff_ex1Exact_time x).of_le le_top,
    fun t ↦ (contDiff_ex1Exact_space t).of_le le_top, ex1Exact_residual_eq_zero⟩

/-- `ex1Exact1D` solves the 1D telegraph IBVP on `[0, 4]` with `α = 1 / 2`, `β = 1`, `f = 0`,
initial data `g₁(x) = exp(x)`, `g₂(x) = -exp(x)`, and boundary data `h₁(t) = exp(-t)`,
`h₂(t) = exp(4 - t)`. -/
theorem ex1Exact1D_solves_ibvp :
    IsTelegraphIBVP1D (1 / 2) 1 0 4 (Set.Icc 0 4) ex1Exact1D (fun _ _ ↦ 0)
      Real.exp (fun x ↦ -Real.exp x) (fun t ↦ Real.exp (-t)) (fun t ↦ Real.exp (4 - t)) := by
  refine ⟨Set.Subset.rfl, fun x _ ↦ (contDiff_ex1Exact1D_time x).of_le le_top,
    fun t _ ↦ (contDiff_ex1Exact1D_space t).of_le le_top, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ t _
    rw [telegraphResidual1D_def]
    have hfun_t : ex1Exact1D x = fun s ↦ Real.exp (x - s) := funext (ex1Exact1D_def x)
    have hfun_x : (fun y : ℝ ↦ ex1Exact1D y t) = fun y ↦ Real.exp (y - t) :=
      funext fun y ↦ ex1Exact1D_def y t
    rw [hfun_t, hfun_x, iteratedDeriv_two_exp_const_sub, iteratedDeriv_one_exp_const_sub,
      iteratedDeriv_two_exp_sub_const]
    dsimp only
    ring
  · intro x _; simp [ex1Exact1D_def]
  · intro x _
    have hfun_t : ex1Exact1D x = fun s ↦ Real.exp (x - s) := funext (ex1Exact1D_def x)
    rw [hfun_t, iteratedDeriv_one_exp_const_sub, sub_zero]
  · intro t _; simp [ex1Exact1D_def]
  · intro t _; simp [ex1Exact1D_def]

/-! #### Example 2: `u(x, t) = x^2 + t` -/

/-- Exact solution of Example 2 in `EuclideanSpace ℝ (Fin 1)` coordinates:
`ex2Exact x t = (x 0) ^ 2 + t`. -/
def ex2Exact (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  (x 0) ^ 2 + t

/-- Definitional unfolding of `ex2Exact`. -/
theorem ex2Exact_def (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ex2Exact x t = (x 0) ^ 2 + t := rfl

/-- Exact solution of Example 2 in scalar 1D coordinates: `ex2Exact1D x t = x ^ 2 + t`. -/
def ex2Exact1D (x t : ℝ) : ℝ :=
  x ^ 2 + t

/-- Definitional unfolding of `ex2Exact1D`. -/
theorem ex2Exact1D_def (x t : ℝ) :
    ex2Exact1D x t = x ^ 2 + t := rfl

/-- Source function of Example 2 in `EuclideanSpace ℝ (Fin 1)` coordinates:
`ex2RHS x t = (x 0) ^ 2 + t - 1`. -/
def ex2RHS (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  (x 0) ^ 2 + t - 1

/-- Definitional unfolding of `ex2RHS`. -/
theorem ex2RHS_def (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ex2RHS x t = (x 0) ^ 2 + t - 1 := rfl

/-- Source function of Example 2 in scalar 1D coordinates: `ex2RHS1D x t = x ^ 2 + t - 1`. -/
def ex2RHS1D (x t : ℝ) : ℝ :=
  x ^ 2 + t - 1

/-- Definitional unfolding of `ex2RHS1D`. -/
theorem ex2RHS1D_def (x t : ℝ) :
    ex2RHS1D x t = x ^ 2 + t - 1 := rfl

/-- `ex2Exact x` is smooth (`C^∞`) in time for every `x : EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_ex2Exact_time (x : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ ⊤ (ex2Exact x) :=
  contDiff_const.add contDiff_id

/-- `y ↦ ex2Exact y t` is smooth (`C^∞`) in space for every `t : ℝ`. -/
theorem contDiff_ex2Exact_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ex2Exact y t) :=
  ((contDiff_coord_fn 0).pow 2).add contDiff_const

/-- `ex2Exact1D x` is smooth (`C^∞`) in time for every `x : ℝ`. -/
theorem contDiff_ex2Exact1D_time (x : ℝ) : ContDiff ℝ ⊤ (ex2Exact1D x) :=
  contDiff_const.add contDiff_id

/-- `y ↦ ex2Exact1D y t` is smooth (`C^∞`) in space for every `t : ℝ`. -/
theorem contDiff_ex2Exact1D_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ ex2Exact1D y t) :=
  (contDiff_id.pow 2).add contDiff_const

/-- `ex2Exact` has vanishing telegraph residual for `α = 1 / 2`, `β = 1`, and source `ex2RHS`. -/
theorem ex2Exact_residual_eq_zero (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    telegraphResidual 1 (1 / 2) 1 ex2Exact ex2RHS x t = 0 := by
  rw [telegraphResidual_def, laplacian_finOne_eq_iteratedDeriv_coord]
  have hfun_x : (fun s : ℝ ↦ ex2Exact (WithLp.toLp 2 ![s]) t) = fun s ↦ s ^ 2 + t := by
    funext s; simp [ex2Exact_def]
  have hfun_t : ex2Exact x = fun s ↦ (x 0) ^ 2 + s := funext (ex2Exact_def x)
  rw [hfun_x, hfun_t, iteratedDeriv_two_const_add, iteratedDeriv_one_const_add,
    iteratedDeriv_two_sq_add_const, ex2RHS_def]
  dsimp only
  ring

/-- `ex2Exact` solves the global `d = 1` telegraph PDE for `α = 1 / 2`, `β = 1`, and source
`ex2RHS`. -/
theorem ex2Exact_solves_pde :
    IsTelegraphPDE 1 (1 / 2) 1 ex2Exact ex2RHS := by
  refine ⟨fun x ↦ (contDiff_ex2Exact_time x).of_le le_top,
    fun t ↦ (contDiff_ex2Exact_space t).of_le le_top, ex2Exact_residual_eq_zero⟩

/-- `ex2Exact1D` solves the 1D telegraph IBVP on `[0, 1]` with `α = 1 / 2`, `β = 1`, source
`ex2RHS1D`, initial data `g₁(x) = x^2`, `g₂(x) = 1`, and boundary data `h₁(t) = t`,
`h₂(t) = 1 + t`. -/
theorem ex2Exact1D_solves_ibvp :
    IsTelegraphIBVP1D (1 / 2) 1 0 1 (Set.Icc 0 1) ex2Exact1D ex2RHS1D
      (fun x ↦ x ^ 2) (fun _ ↦ 1) (fun t ↦ t) (fun t ↦ 1 + t) := by
  refine ⟨Set.Subset.rfl, fun x _ ↦ (contDiff_ex2Exact1D_time x).of_le le_top,
    fun t _ ↦ (contDiff_ex2Exact1D_space t).of_le le_top, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ t _
    rw [telegraphResidual1D_def]
    have hfun_t : ex2Exact1D x = fun s ↦ x ^ 2 + s := funext (ex2Exact1D_def x)
    have hfun_x : (fun y : ℝ ↦ ex2Exact1D y t) = fun y ↦ y ^ 2 + t :=
      funext fun y ↦ ex2Exact1D_def y t
    rw [hfun_t, hfun_x, iteratedDeriv_two_const_add, iteratedDeriv_one_const_add,
      iteratedDeriv_two_sq_add_const, ex2RHS1D_def]
    dsimp only
    ring
  · intro x _; simp [ex2Exact1D_def]
  · intro x _
    have hfun_t : ex2Exact1D x = fun s ↦ x ^ 2 + s := funext (ex2Exact1D_def x)
    rw [hfun_t, iteratedDeriv_one_const_add]
  · intro t _; simp [ex2Exact1D_def]
  · intro t _; simp [ex2Exact1D_def]

/-! #### Example 3: `u(x₁, x₂, t) = x₁^2 + x₂^2 + t` -/

/-- Exact solution of Example 3 on `EuclideanSpace ℝ (Fin 2)`:
`ex3Exact x t = (x 0) ^ 2 + (x 1) ^ 2 + t`. -/
def ex3Exact (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + t

/-- Definitional unfolding of `ex3Exact`. -/
theorem ex3Exact_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ex3Exact x t = (x 0) ^ 2 + (x 1) ^ 2 + t := rfl

/-- Source function of Example 3 on `EuclideanSpace ℝ (Fin 2)`:
`ex3RHS x t = -2 + (x 0) ^ 2 + (x 1) ^ 2 + t`. -/
def ex3RHS (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  -2 + (x 0) ^ 2 + (x 1) ^ 2 + t

/-- Definitional unfolding of `ex3RHS`. -/
theorem ex3RHS_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ex3RHS x t = -2 + (x 0) ^ 2 + (x 1) ^ 2 + t := rfl

/-- `ex3Exact x` is smooth (`C^∞`) in time for every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_ex3Exact_time (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (ex3Exact x) :=
  contDiff_const.add contDiff_id

/-- `y ↦ ex3Exact y t` is smooth (`C^∞`) in space for every `t : ℝ`. -/
theorem contDiff_ex3Exact_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex3Exact y t) :=
  (((contDiff_coord_fn 0).pow 2).add ((contDiff_coord_fn 1).pow 2)).add contDiff_const

/-- `ex3Exact` has vanishing 2D telegraph residual for `α = 1`, `β = 1`, and source `ex3RHS`. -/
theorem ex3Exact_residual_eq_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    telegraphResidual 2 1 1 ex3Exact ex3RHS x t = 0 := by
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex3Exact y t) x :=
    ((contDiff_ex3Exact_space t).of_le le_top).contDiffAt
  rw [telegraphResidual_def, laplacian_finTwo_eq_iteratedDeriv_coord hcd]
  have h0 : (fun s : ℝ ↦ ex3Exact (WithLp.toLp 2 ![s, x 1]) t) =
      fun s ↦ s ^ 2 + ((x 1) ^ 2 + t) := by
    funext s; simp [ex3Exact_def, add_assoc]
  have h1 : (fun s : ℝ ↦ ex3Exact (WithLp.toLp 2 ![x 0, s]) t) =
      fun s ↦ s ^ 2 + ((x 0) ^ 2 + t) := by
    funext s; simp [ex3Exact_def]; ring
  have hfun_t : ex3Exact x = fun s ↦ ((x 0) ^ 2 + (x 1) ^ 2) + s := funext (ex3Exact_def x)
  rw [h0, h1, hfun_t, iteratedDeriv_two_const_add, iteratedDeriv_one_const_add,
    iteratedDeriv_two_sq_add_const, iteratedDeriv_two_sq_add_const, ex3RHS_def]
  dsimp only
  ring

/-- `ex3Exact` solves the global 2D telegraph PDE for `α = 1`, `β = 1`, and source `ex3RHS`. -/
theorem ex3Exact_solves_pde :
    IsTelegraphPDE 2 1 1 ex3Exact ex3RHS := by
  refine ⟨fun x ↦ (contDiff_ex3Exact_time x).of_le le_top,
    fun t ↦ (contDiff_ex3Exact_space t).of_le le_top, ex3Exact_residual_eq_zero⟩

/-- Repaired 2D telegraph IBVP solution theorem for Example 3 on `[0, 1]²` with `α = 1`, `β = 1`,
source `ex3RHS`, initial position `g₁(x) = (x 0)^2 + (x 1)^2`, and repaired velocity initial
condition `g₂(x) = 1`. -/
theorem ex3Exact_solves_telegraph_repaired :
    IsTelegraphIBVP2D 1 1 unitSquare2D (frontier unitSquare2D) ex3Exact ex3RHS
      (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2) (fun _ ↦ 1) ex3Exact := by
  refine ⟨fun x _ ↦ (contDiff_ex3Exact_time x).of_le le_top,
    fun t _ ↦ (contDiff_ex3Exact_space t).of_le le_top,
    fun x _ t _ ↦ ex3Exact_residual_eq_zero x t, ?_, ?_, ?_⟩
  · intro x _; simp [ex3Exact_def]
  · intro x _
    have hfun_t : ex3Exact x = fun s ↦ ((x 0) ^ 2 + (x 1) ^ 2) + s := funext (ex3Exact_def x)
    rw [hfun_t, iteratedDeriv_one_const_add]
  · intro x _ t _; rfl

/-- Counterexample witness on `[0, 1]²` showing the discrepancy in the printed velocity initial
condition of Example 3: `x₀ = (1, 0)` lies in `unitSquare2D`, `iteratedDeriv 1 (ex3Exact x₀) 0 = 1`,
and `1 ≠ (x₀ 0) ^ 2 + (x₀ 1) ^ 2 + 1`. -/
theorem ex3_velocity_ic_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    x₀ ∈ unitSquare2D ∧
      iteratedDeriv 1 (ex3Exact x₀) 0 = 1 ∧
      (1 : ℝ) ≠ (x₀ 0) ^ 2 + (x₀ 1) ^ 2 + 1 := by
  intro x₀
  have hmem : x₀ ∈ unitSquare2D := by
    rw [mem_unitSquare2D_iff]
    intro i
    fin_cases i <;> simp [x₀]
  have hderiv : iteratedDeriv 1 (ex3Exact x₀) 0 = 1 := by
    have hfun_t : ex3Exact x₀ = fun s ↦ ((x₀ 0) ^ 2 + (x₀ 1) ^ 2) + s := funext (ex3Exact_def x₀)
    rw [hfun_t, iteratedDeriv_one_const_add]
  have hne : (1 : ℝ) ≠ (x₀ 0) ^ 2 + (x₀ 1) ^ 2 + 1 := by
    simp [x₀]
  exact ⟨hmem, hderiv, hne⟩

/-- For every nonzero spatial point `x : EuclideanSpace ℝ (Fin 2)`, the time derivative of
`ex3Exact x` at `t = 0` differs from the printed velocity initial condition
`(x 0) ^ 2 + (x 1) ^ 2 + 1`. -/
theorem ex3_velocity_ic_ne_printed (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) :
    iteratedDeriv 1 (ex3Exact x) 0 ≠ (x 0) ^ 2 + (x 1) ^ 2 + 1 := by
  have hfun_t : ex3Exact x = fun s ↦ ((x 0) ^ 2 + (x 1) ^ 2) + s := funext (ex3Exact_def x)
  rw [hfun_t, iteratedDeriv_one_const_add]
  intro heq
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 = 0 := by linarith
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  apply hx
  ext i
  fin_cases i <;> simp [hx0, hx1]

/-- `ex3Exact` does not satisfy `IsTelegraphIBVP2D` with the unpatched printed velocity initial
condition `fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 + 1` on `unitSquare2D`. -/
theorem ex3_printed_ibvp_false :
    ¬ IsTelegraphIBVP2D 1 1 unitSquare2D (frontier unitSquare2D) ex3Exact ex3RHS
      (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2) (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 + 1) ex3Exact := by
  intro h
  rcases ex3_velocity_ic_counterexample with ⟨hmem, hderiv, hne⟩
  have hic := (isTelegraphIBVP2D_iff 1 1 unitSquare2D (frontier unitSquare2D) ex3Exact ex3RHS
    (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2) (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 + 1)
    ex3Exact).1 h |>.2.2.2.2.1 (WithLp.toLp 2 ![1, 0]) hmem
  rw [hderiv] at hic
  exact hne hic

/-! #### Example 4: `u(x₁, x₂, t) = cos(t) sin(x₁) sin(x₂)` -/

/-- Exact solution of Example 4 on `EuclideanSpace ℝ (Fin 2)`:
`ex4Exact x t = Real.cos t * Real.sin (x 0) * Real.sin (x 1)`. -/
def ex4Exact (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.cos t * Real.sin (x 0) * Real.sin (x 1)

/-- Definitional unfolding of `ex4Exact`. -/
theorem ex4Exact_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ex4Exact x t = Real.cos t * Real.sin (x 0) * Real.sin (x 1) := rfl

/-- Source function of Example 4 on `EuclideanSpace ℝ (Fin 2)`:
`ex4RHS x t = 2 * Real.sin (x 0) * Real.sin (x 1) * (Real.cos t - Real.sin t)`. -/
def ex4RHS (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  2 * Real.sin (x 0) * Real.sin (x 1) * (Real.cos t - Real.sin t)

/-- Definitional unfolding of `ex4RHS`. -/
theorem ex4RHS_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ex4RHS x t = 2 * Real.sin (x 0) * Real.sin (x 1) * (Real.cos t - Real.sin t) := rfl

/-- `ex4Exact x` is smooth (`C^∞`) in time for every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_ex4Exact_time (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (ex4Exact x) :=
  (Real.contDiff_cos.mul contDiff_const).mul contDiff_const

/-- `y ↦ ex4Exact y t` is smooth (`C^∞`) in space for every `t : ℝ`. -/
theorem contDiff_ex4Exact_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex4Exact y t) :=
  (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_coord_fn 0))).mul
    (Real.contDiff_sin.comp (contDiff_coord_fn 1))

/-- `ex4Exact` has vanishing 2D telegraph residual for `α = 1`, `β = 1`, and source `ex4RHS`. -/
theorem ex4Exact_residual_eq_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    telegraphResidual 2 1 1 ex4Exact ex4RHS x t = 0 := by
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex4Exact y t) x :=
    ((contDiff_ex4Exact_space t).of_le le_top).contDiffAt
  rw [telegraphResidual_def, laplacian_finTwo_eq_iteratedDeriv_coord hcd]
  have h0 : (fun s : ℝ ↦ ex4Exact (WithLp.toLp 2 ![s, x 1]) t) =
      fun s ↦ (Real.cos t * Real.sin (x 1)) * Real.sin s := by
    funext s; simp [ex4Exact_def]; ring
  have h1 : (fun s : ℝ ↦ ex4Exact (WithLp.toLp 2 ![x 0, s]) t) =
      fun s ↦ (Real.cos t * Real.sin (x 0)) * Real.sin s := by
    funext s; simp [ex4Exact_def]
  have hfun_t : ex4Exact x = fun s ↦ (Real.sin (x 0) * Real.sin (x 1)) * Real.cos s := by
    funext s; simp [ex4Exact_def]; ring
  rw [h0, h1, hfun_t, iteratedDeriv_two_const_mul_cos, iteratedDeriv_one_const_mul_cos,
    iteratedDeriv_two_const_mul_sin, iteratedDeriv_two_const_mul_sin, ex4RHS_def]
  dsimp only
  ring

/-- `ex4Exact` solves the global 2D telegraph PDE for `α = 1`, `β = 1`, and source `ex4RHS`. -/
theorem ex4Exact_solves_pde :
    IsTelegraphPDE 2 1 1 ex4Exact ex4RHS := by
  refine ⟨fun x ↦ (contDiff_ex4Exact_time x).of_le le_top,
    fun t ↦ (contDiff_ex4Exact_space t).of_le le_top, ex4Exact_residual_eq_zero⟩

/-- `ex4Exact` solves the 2D telegraph IBVP on `[0, 1]²` with `α = 1`, `β = 1`, source `ex4RHS`,
initial position `g₁(x) = sin(x 0) sin(x 1)`, initial velocity `g₂ = 0`, and boundary data
extracted from `ex4Exact`. -/
theorem ex4Exact_solves_telegraph :
    IsTelegraphIBVP2D 1 1 unitSquare2D (frontier unitSquare2D) ex4Exact ex4RHS
      (fun x ↦ Real.sin (x 0) * Real.sin (x 1)) (fun _ ↦ 0) ex4Exact := by
  refine ⟨fun x _ ↦ (contDiff_ex4Exact_time x).of_le le_top,
    fun t _ ↦ (contDiff_ex4Exact_space t).of_le le_top,
    fun x _ t _ ↦ ex4Exact_residual_eq_zero x t, ?_, ?_, ?_⟩
  · intro x _; simp [ex4Exact_def]
  · intro x _
    have hfun_t : ex4Exact x = fun s ↦ (Real.sin (x 0) * Real.sin (x 1)) * Real.cos s := by
      funext s; simp [ex4Exact_def]; ring
    rw [hfun_t, iteratedDeriv_one_const_mul_cos, Real.sin_zero, mul_zero, neg_zero]
  · intro x _ t _; rfl

end Examples

end

end Papers.arxiv_2212_12700
