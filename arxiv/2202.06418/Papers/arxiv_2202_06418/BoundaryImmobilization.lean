module

/- Source paper attribution (adapted work):
   Adapted from: Evangelos F. Magirou, Paraskevas Vassalos, and Nikolaos Barakitis,
   "On a Boundary Updating Method for the Scalar Stefan Problem", arXiv:2202.06418,
   https://arxiv.org/abs/2202.06418. Copyright (c) 2022 Evangelos F. Magirou, Paraskevas
   Vassalos, and Nikolaos Barakitis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_06418.Defs
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Boundary Immobilization and Crank–Nicolson Discretization (`arXiv:2202.06418v1`, Section 4)

Coordinate immobilization transformation $\xi = x / s(t)$, chain-rule derivatives and the
transformed advection–diffusion PDE, transformed initial, Dirichlet, Neumann, and Stefan interface
conditions, Crank–Nicolson finite-difference discretization, tridiagonal linear system
$L^n f^n = R^n f^{n-1} + E^n$, strict row diagonal dominance and invertibility of $L^n$,
discrete $L^2$ error and dyadic convergence order, and verification on the exact exponential
benchmark solution for Magirou, Vassalos, and Barakitis (`arXiv:2202.06418v1`, Section 4).

## Main declarations

* **Boundary immobilization coordinate transformation**:
  `Papers.arxiv_2202_06418.immobilizeTemp`,
  `Papers.arxiv_2202_06418.immobilizeTemp_def`,
  `Papers.arxiv_2202_06418.immobilizeTemp_apply`,
  `Papers.arxiv_2202_06418.recoverTemp`,
  `Papers.arxiv_2202_06418.recoverTemp_def`,
  `Papers.arxiv_2202_06418.recoverTemp_apply`,
  `Papers.arxiv_2202_06418.recoverTemp_immobilizeTemp`,
  `Papers.arxiv_2202_06418.immobilizeTemp_recoverTemp`.
* **Chain-rule derivatives and transformed parabolic PDE**:
  `Papers.arxiv_2202_06418.hasDerivAt_immobilizeTemp_xi`,
  `Papers.arxiv_2202_06418.deriv_immobilizeTemp_xi`,
  `Papers.arxiv_2202_06418.deriv_deriv_immobilizeTemp_xi`,
  `Papers.arxiv_2202_06418.hasDerivAt_immobilizeTemp_t`,
  `Papers.arxiv_2202_06418.immobilized_heat_pde`.
* **Transformed initial, boundary, Stefan interface, and integral identities**:
  `Papers.arxiv_2202_06418.immobilizeTemp_zero_time`,
  `Papers.arxiv_2202_06418.immobilizeTemp_dirichlet_left`,
  `Papers.arxiv_2202_06418.hasDerivWithinAt_immobilizeTemp_neumann_left`,
  `Papers.arxiv_2202_06418.hasDerivWithinAt_immobilizeTemp_literalNeumann_left`,
  `Papers.arxiv_2202_06418.hasDerivWithinAt_immobilizeTemp_stefan_right`,
  `Papers.arxiv_2202_06418.hasDerivWithinAt_immobilizeTemp_stefan_right_dirichlet`,
  `Papers.arxiv_2202_06418.integral_eq_mul_integral_immobilizeTemp`,
  `Papers.arxiv_2202_06418.hasDerivAt_sq_half_eq_mul_deriv`.
* **Crank–Nicolson scheme and tridiagonal linear system**:
  `Papers.arxiv_2202_06418.bimRho`,
  `Papers.arxiv_2202_06418.bimRho_def`,
  `Papers.arxiv_2202_06418.bimRho_apply`,
  `Papers.arxiv_2202_06418.bimSigma`,
  `Papers.arxiv_2202_06418.bimSigma_def`,
  `Papers.arxiv_2202_06418.bimSigma_apply`,
  `Papers.arxiv_2202_06418.bimLeftMatrix`,
  `Papers.arxiv_2202_06418.bimLeftMatrix_def`,
  `Papers.arxiv_2202_06418.bimLeftMatrix_apply`,
  `Papers.arxiv_2202_06418.bimRightMatrix`,
  `Papers.arxiv_2202_06418.bimRightMatrix_def`,
  `Papers.arxiv_2202_06418.bimRightMatrix_apply`,
  `Papers.arxiv_2202_06418.bimRhsVector`,
  `Papers.arxiv_2202_06418.bimRhsVector_def`,
  `Papers.arxiv_2202_06418.bimRhsVector_apply`,
  `Papers.arxiv_2202_06418.bim_cn_interior_eq_iff`,
  `Papers.arxiv_2202_06418.bim_cn_left_ghost_eq_iff`,
  `Papers.arxiv_2202_06418.bimMatrixSystem_iff_nodal`,
  `Papers.arxiv_2202_06418.bimLeftMatrix_isStrictlyRowDiagDominant`,
  `Papers.arxiv_2202_06418.bimLeftMatrix_isUnit`,
  `Papers.arxiv_2202_06418.bimLeftMatrix_mulVec_bijective`.
* **Discrete $L^2$ error, convergence order, and exact benchmark witness**:
  `Papers.arxiv_2202_06418.dyadicGridStep`,
  `Papers.arxiv_2202_06418.dyadicGridStep_def`,
  `Papers.arxiv_2202_06418.dyadicGridStep_apply`,
  `Papers.arxiv_2202_06418.discreteL2Error`,
  `Papers.arxiv_2202_06418.discreteL2Error_def`,
  `Papers.arxiv_2202_06418.discreteL2Error_apply`,
  `Papers.arxiv_2202_06418.empiricalConvergenceOrder`,
  `Papers.arxiv_2202_06418.empiricalConvergenceOrder_def`,
  `Papers.arxiv_2202_06418.empiricalConvergenceOrder_apply`,
  `Papers.arxiv_2202_06418.discreteL2Error_nonneg`,
  `Papers.arxiv_2202_06418.log_dyadicGridStep_div_succ`,
  `Papers.arxiv_2202_06418.empiricalConvergenceOrder_of_exact_power`,
  `Papers.arxiv_2202_06418.immobilize_exactStefan_witness`.

## Source correspondence

Corresponds to Section 4 (, lines 290–474) of
`StefanVer3a.tex` (`arXiv:2202.06418v1`):

* Equations `\eqref{eq:spatial transformation}`–`\eqref{eq:Neumann boundary transformed}`
  (lines 294–311): `immobilizeTemp`, `recoverTemp`, `recoverTemp_immobilizeTemp`,
  `immobilizeTemp_recoverTemp`, `hasDerivAt_immobilizeTemp_xi`, `deriv_immobilizeTemp_xi`,
  `deriv_deriv_immobilizeTemp_xi`, `hasDerivAt_immobilizeTemp_t`, `immobilized_heat_pde`,
  `immobilizeTemp_zero_time`, `immobilizeTemp_dirichlet_left`,
  `hasDerivWithinAt_immobilizeTemp_neumann_left`,
  `hasDerivWithinAt_immobilizeTemp_literalNeumann_left`,
  `hasDerivWithinAt_immobilizeTemp_stefan_right`,
  `hasDerivWithinAt_immobilizeTemp_stefan_right_dirichlet`,
  `integral_eq_mul_integral_immobilizeTemp`, `hasDerivAt_sq_half_eq_mul_deriv`.
* Crank–Nicolson equations `\eqref{eq:Equation i=1..N-1}`–`\eqref{eq:Equation i=N}` and matrices
  `\eqref{Matrix:Left matrix}`–`\eqref{Matrix:Right matrix}` (lines 312–386):
  `bimRho`, `bimSigma`, `bimLeftMatrix`, `bimRightMatrix`, `bimRhsVector`,
  `bim_cn_interior_eq_iff`, `bim_cn_left_ghost_eq_iff`, `bimMatrixSystem_iff_nodal`,
  `bimLeftMatrix_isStrictlyRowDiagDominant`, `bimLeftMatrix_isUnit`,
  `bimLeftMatrix_mulVec_bijective`.
* Section 4.2 (, lines 404–448): `dyadicGridStep`, `discreteL2Error`,
  `empiricalConvergenceOrder`, `discreteL2Error_nonneg`, `log_dyadicGridStep_div_succ`,
  `empiricalConvergenceOrder_of_exact_power`, `immobilize_exactStefan_witness`.

## Formalization Notes

Statement discrepancies and formalization notes for `arXiv:2202.06418v1` Section 4:

1. **Missing $s(t)$ factor in the transformed Stefan condition (line 303)**:
   Line 303 states $\beta \frac{ds}{dt} = -\frac{\partial F}{\partial \xi}\big|_{\xi=1}$. Under
   $\xi = x / s(t)$, $\frac{\partial F}{\partial \xi}(1, t) = s(t)\frac{\partial U}{\partial x}
   (s(t), t)$, so the exact transformed interface condition is
   $\frac{\partial F}{\partial \xi}(1, t) = -s(t)\beta(s(t))\frac{ds}{dt}$, proven in
   `hasDerivWithinAt_immobilizeTemp_stefan_right`.
2. **Sign convention in `\eqref{eq:Neumann boundary transformed}` (line 308 vs line 335)**:
   Equation `\eqref{eq:Neumann boundary transformed}` writes $\frac{\partial F}{\partial \xi}
   \big|_{\xi=0} = s(t)h(t)$, whereas the ghost-point substitution $F_{-1}^n = F_1^n - 2h^n s^n
   \Delta\xi$ on line 335 uses the inward flux $-U_x(0, t) = h(t)$ ($\frac{\partial F}{\partial \xi}
   (0, t) = -s(t)h(t)$). Both signs are formalized in
   `hasDerivWithinAt_immobilizeTemp_neumann_left` and
   `hasDerivWithinAt_immobilizeTemp_literalNeumann_left`.
3. **Typographical slips in Section 4.1 (lines 326 and 398)**:
   Line 326 prints $z^n = z(d\Delta t)$ for $z(n\Delta t)$, and line 398 of the implementation
   pseudocode writes $F(:, n) = (R^n)^{-1}(L^n F(:, n-1) + E^n)$ with $L^n$ and $R^n$ swapped
   relative to equation (383) ($L^n f^n = R^n F^{n-1} + E^n$).
-/

public section

namespace Papers.arxiv_2202_06418

open scoped Topology
open Matrix MovingBoundaryHeat

/-! ### 1. Boundary immobilization coordinate transformation -/

section CoordinateTransform

/-- Immobilized temperature profile `F(ξ, t) = U(ξ * s(t), t)` on the fixed spatial domain
`ξ ∈ [0, 1]` corresponding to `ξ = x / s(t)`. -/
@[expose] def immobilizeTemp (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  U (ξ * s t) t

theorem immobilizeTemp_def (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (ξ t : ℝ) :
    immobilizeTemp s U ξ t = U (ξ * s t) t := rfl

@[simp, grind =]
theorem immobilizeTemp_apply (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (ξ t : ℝ) :
    immobilizeTemp s U ξ t = U (ξ * s t) t := rfl

/-- Physical temperature profile `U(x, t) = F(x / s(t), t)` recovered from an immobilized profile
`F` when `s(t) ≠ 0`. -/
@[expose] noncomputable def recoverTemp (s : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  F (x / s t) t

theorem recoverTemp_def (s : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    recoverTemp s F x t = F (x / s t) t := rfl

@[simp, grind =]
theorem recoverTemp_apply (s : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    recoverTemp s F x t = F (x / s t) t := rfl

/-- Recovering after immobilizing returns the original temperature profile whenever `s t ≠ 0`. -/
theorem recoverTemp_immobilizeTemp {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {ξ t : ℝ} (hs : s t ≠ 0) :
    recoverTemp s (immobilizeTemp s U) ξ t = U ξ t := by
  simp only [recoverTemp_apply, immobilizeTemp_apply, div_mul_cancel₀ _ hs]

/-- Immobilizing after recovering returns the immobilized temperature profile whenever
`s t ≠ 0`. -/
theorem immobilizeTemp_recoverTemp {s : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {x t : ℝ} (hs : s t ≠ 0) :
    immobilizeTemp s (recoverTemp s F) x t = F x t := by
  simp only [immobilizeTemp_apply, recoverTemp_apply, mul_div_cancel_right₀ _ hs]

end CoordinateTransform

/-! ### 2. Chain-rule derivatives and transformed parabolic PDE -/

section TransformedPDE

/-- First spatial derivative `∂_ξ F(ξ, t) = s(t) ∂_x U(ξ s(t), t)` of the immobilized profile. -/
theorem hasDerivAt_immobilizeTemp_xi {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {ξ t : ℝ}
    (hU : DifferentiableAt ℝ (fun y ↦ U y t) (ξ * s t)) :
    HasDerivAt (fun η ↦ immobilizeTemp s U η t) (s t * deriv (fun y ↦ U y t) (ξ * s t)) ξ := by
  have hlin : HasDerivAt (fun η ↦ η * s t) (s t) ξ := by
    have hmul := (hasDerivAt_id ξ).mul_const (s t)
    rwa [one_mul] at hmul
  have hcomp := hU.hasDerivAt.comp ξ hlin
  have hval : deriv (fun y ↦ U y t) (ξ * s t) * s t = s t * deriv (fun y ↦ U y t) (ξ * s t) :=
    mul_comm _ _
  rwa [hval] at hcomp

/-- Unbundled `deriv` form of `hasDerivAt_immobilizeTemp_xi`. -/
theorem deriv_immobilizeTemp_xi {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {ξ t : ℝ}
    (hU : DifferentiableAt ℝ (fun y ↦ U y t) (ξ * s t)) :
    deriv (fun η ↦ immobilizeTemp s U η t) ξ = s t * deriv (fun y ↦ U y t) (ξ * s t) :=
  (hasDerivAt_immobilizeTemp_xi hU).deriv

/-- Second spatial derivative `∂_ξ² F(ξ, t) = s(t)² ∂_x² U(ξ s(t), t)` of the immobilized
profile. -/
theorem deriv_deriv_immobilizeTemp_xi {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {ξ t : ℝ}
    (hU : ContDiffAt ℝ 2 (fun y ↦ U y t) (ξ * s t)) :
    deriv (fun η ↦ deriv (fun ζ ↦ immobilizeTemp s U ζ t) η) ξ =
      (s t) ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z t) y) (ξ * s t) := by
  have hev_y : ∀ᶠ y in 𝓝 (ξ * s t), DifferentiableAt ℝ (fun z ↦ U z t) y := by
    have hcd1 : ContDiffAt ℝ 1 (fun z ↦ U z t) (ξ * s t) := hU.of_le (by decide)
    filter_upwards [hcd1.eventually (by decide)] with y hy
    exact hy.differentiableAt one_ne_zero
  have hcont : ContinuousAt (fun η ↦ η * s t) ξ := (continuous_id.mul continuous_const).continuousAt
  have hev_eta : ∀ᶠ η in 𝓝 ξ, DifferentiableAt ℝ (fun z ↦ U z t) (η * s t) :=
    hcont.eventually hev_y
  have heq :
      (fun η ↦ deriv (fun ζ ↦ immobilizeTemp s U ζ t) η) =ᶠ[𝓝 ξ]
        fun η ↦ s t * deriv (fun z ↦ U z t) (η * s t) := by
    filter_upwards [hev_eta] with η hη
    exact deriv_immobilizeTemp_xi hη
  rw [heq.deriv_eq]
  have hd_u : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ U z t) y) (ξ * s t) :=
    (ContDiffAt.derivWithin hU (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlin : HasDerivAt (fun η ↦ η * s t) (s t) ξ := by
    have hmul := (hasDerivAt_id ξ).mul_const (s t)
    rwa [one_mul] at hmul
  have hcomp :
      HasDerivAt (fun η ↦ s t * deriv (fun z ↦ U z t) (η * s t))
        (s t * (deriv (fun y ↦ deriv (fun z ↦ U z t) y) (ξ * s t) * s t)) ξ :=
    (HasDerivAt.comp (h₂ := fun y ↦ deriv (fun z ↦ U z t) y) (h := fun η ↦ η * s t) ξ
      hd_u.hasDerivAt hlin).const_mul (s t)
  rw [hcomp.deriv]
  ring

/-- Time derivative `∂_t F(ξ, t) = ∂_t U(ξ s(t), t) + ξ s'(t) ∂_x U(ξ s(t), t)` along fixed
immobilized coordinate `ξ`. -/
theorem hasDerivAt_immobilizeTemp_t {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {ξ t : ℝ}
    (hU : DifferentiableAt ℝ (Function.uncurry U) (ξ * s t, t))
    (hs : DifferentiableAt ℝ s t) :
    HasDerivAt (fun τ ↦ immobilizeTemp s U ξ τ)
      (deriv (fun τ ↦ U (ξ * s t) τ) t + ξ * deriv s t * deriv (fun y ↦ U y t) (ξ * s t)) t := by
  let F : ℝ × ℝ → ℝ := Function.uncurry U
  have hUF : HasFDerivAt F (fderiv ℝ F (ξ * s t, t)) (ξ * s t, t) := hU.hasFDerivAt
  have hg : HasDerivAt (fun τ ↦ (ξ * s τ, τ)) (ξ * deriv s t, 1) t := by
    have h1 : HasDerivAt (fun τ ↦ ξ * s τ) (ξ * deriv s t) t := by
      have hmul := (hasDerivAt_const t ξ).mul hs.hasDerivAt
      have hval : 0 * s t + ξ * deriv s t = ξ * deriv s t := by ring
      rwa [hval] at hmul
    exact h1.prodMk (hasDerivAt_id t)
  have hcomp :
      HasDerivAt (fun τ ↦ F (ξ * s τ, τ))
        (fderiv ℝ F (ξ * s t, t) (ξ * deriv s t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun τ ↦ (ξ * s τ, τ)) t hUF hg
  have hx_curve : HasDerivAt (fun y ↦ (y, t)) (1, 0) (ξ * s t) :=
    (hasDerivAt_id (ξ * s t)).prodMk (hasDerivAt_const (ξ * s t) t)
  have hx_deriv :
      deriv (fun y ↦ U y t) (ξ * s t) = fderiv ℝ F (ξ * s t, t) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun y ↦ (y, t)) (ξ * s t) hUF hx_curve).deriv
  have ht_curve : HasDerivAt (fun τ ↦ (ξ * s t, τ)) (0, 1) t :=
    (hasDerivAt_const t (ξ * s t)).prodMk (hasDerivAt_id t)
  have ht_deriv :
      deriv (fun τ ↦ U (ξ * s t) τ) t = fderiv ℝ F (ξ * s t, t) (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun τ ↦ (ξ * s t, τ)) t hUF ht_curve).deriv
  have hvec : (ξ * deriv s t, (1 : ℝ)) = (ξ * deriv s t) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), 1) := by
    ext <;> simp
  have hlin :
      fderiv ℝ F (ξ * s t, t) (ξ * deriv s t, 1) =
        deriv (fun τ ↦ U (ξ * s t) τ) t + ξ * deriv s t * deriv (fun y ↦ U y t) (ξ * s t) := by
    rw [hvec, map_add, map_smul, smul_eq_mul, ← hx_deriv, ← ht_deriv]
    ring
  rwa [hlin] at hcomp

/-- Transformed parabolic PDE `\eqref{eq:standard parabolic tranformed}`:
`∂_ξ² F = s(t)² ∂_t F - s(t) ξ s'(t) ∂_ξ F` at every interior point `(ξ s(t), t) ∈ Q_{s, T}`. -/
theorem immobilized_heat_pde {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {ξ t : ℝ}
    (hp : (ξ * s t, t) ∈ movingHeatOpen s T)
    (hU : IsFixedBoundaryHeatSol T s U)
    (hU_diff : DifferentiableAt ℝ (Function.uncurry U) (ξ * s t, t))
    (hs_diff : DifferentiableAt ℝ s t) :
    deriv (fun η ↦ deriv (fun ζ ↦ immobilizeTemp s U ζ t) η) ξ =
      (s t) ^ 2 * deriv (fun τ ↦ immobilizeTemp s U ξ τ) t -
        s t * ξ * deriv s t * deriv (fun η ↦ immobilizeTemp s U η t) ξ := by
  have hcd : ContDiffAt ℝ 2 (fun y ↦ U y t) (ξ * s t) := hU.contDiffAt_space hp
  have hd1 : DifferentiableAt ℝ (fun y ↦ U y t) (ξ * s t) := hcd.differentiableAt (by decide)
  rw [deriv_deriv_immobilizeTemp_xi hcd,
    (hasDerivAt_immobilizeTemp_t hU_diff hs_diff).deriv,
    deriv_immobilizeTemp_xi hd1,
    hU.heat_eq hp]
  ring

end TransformedPDE

/-! ### 3. Transformed initial, boundary, Stefan interface, and integral identities -/

section BoundaryAndIntegral

/-- Transformed initial condition `F(ξ, 0) = 0` when `s(0) = 0` and `U(0, 0) = 0`. -/
theorem immobilizeTemp_zero_time {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hs0 : s 0 = 0)
    (hU0 : U 0 0 = 0) (ξ : ℝ) :
    immobilizeTemp s U ξ 0 = 0 := by
  simp [immobilizeTemp_apply, hs0, hU0]

/-- Transformed Dirichlet boundary condition `F(0, t) = g(t)` at `ξ = 0`. -/
theorem immobilizeTemp_dirichlet_left {s g : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {t : ℝ}
    (hU0 : U 0 t = g t) :
    immobilizeTemp s U 0 t = g t := by
  simp [immobilizeTemp_apply, hU0]

private lemma mapsTo_mul_Icc {c : ℝ} (hc : 0 ≤ c) :
    Set.MapsTo (fun η : ℝ ↦ η * c) (Set.Icc 0 1) (Set.Icc 0 c) := by
  intro η hη
  exact ⟨mul_nonneg hη.1 hc, by simpa using mul_le_mul_of_nonneg_right hη.2 hc⟩

/-- Transformed Neumann boundary condition at `ξ = 0` under inward heat flux `-U_x(0, t) = h(t)`:
`∂_ξ F(0, t) = -s(t) h(t)`. -/
theorem hasDerivWithinAt_immobilizeTemp_neumann_left {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryNeumannSol T s h U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (hst : 0 < s t) :
    HasDerivWithinAt (fun η ↦ immobilizeTemp s U η t) (-s t * h t) (Set.Icc 0 1) 0 := by
  have hd0 : HasDerivWithinAt (fun y ↦ U y t) (-h t) (Set.Icc 0 (s t)) (0 * s t) := by
    simpa only [zero_mul] using hU.hasDerivWithinAt_zero ht hst
  have hlin : HasDerivWithinAt (fun η : ℝ ↦ η * s t) (s t) (Set.Icc 0 1) 0 := by
    have hmul := ((hasDerivAt_id (0 : ℝ)).mul_const (s t)).hasDerivWithinAt (s := Set.Icc 0 1)
    rwa [one_mul] at hmul
  have hcomp := hd0.comp (0 : ℝ) hlin (mapsTo_mul_Icc hst.le)
  have hval : -h t * s t = -s t * h t := by ring
  rwa [hval] at hcomp

/-- Transformed Neumann boundary condition at `ξ = 0` under literal `U_x(0, t) = h(t)`:
`∂_ξ F(0, t) = s(t) h(t)` (`\eqref{eq:Neumann boundary transformed}`). -/
theorem hasDerivWithinAt_immobilizeTemp_literalNeumann_left {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryLiteralNeumannSol T s h U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hst : 0 < s t) :
    HasDerivWithinAt (fun η ↦ immobilizeTemp s U η t) (s t * h t) (Set.Icc 0 1) 0 := by
  have hneg := hasDerivWithinAt_immobilizeTemp_neumann_left
    (isFixedBoundaryLiteralNeumannSol_iff_neumannNeg.mp hU) ht hst
  have hval : -s t * -h t = s t * h t := by ring
  rwa [hval] at hneg

private lemma hasDerivWithinAt_immobilizeTemp_stefan_right_aux {T : ℝ} {β s : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} (hU : IsFixedBoundaryHeatSol T s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hst : 0 < s t)
    (hstef : β (s t) * derivWithin s (Set.Ioc 0 T) t =
      -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t)) :
    HasDerivWithinAt (fun η ↦ immobilizeTemp s U η t)
      (-s t * β (s t) * derivWithin s (Set.Ioc 0 T) t) (Set.Icc 0 1) 1 := by
  have hd1 : HasDerivWithinAt (fun y ↦ U y t)
      (derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t)) (Set.Icc 0 (s t)) (1 * s t) := by
    simpa only [one_mul] using hU.hasDerivWithinAt_right_of_mem_Ioc ht hst
  have hlin : HasDerivWithinAt (fun η : ℝ ↦ η * s t) (s t) (Set.Icc 0 1) 1 := by
    have hmul := ((hasDerivAt_id (1 : ℝ)).mul_const (s t)).hasDerivWithinAt (s := Set.Icc 0 1)
    rwa [one_mul] at hmul
  have hcomp := hd1.comp (1 : ℝ) hlin (mapsTo_mul_Icc hst.le)
  have hval :
      derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t) * s t =
        -s t * β (s t) * derivWithin s (Set.Ioc 0 T) t := by
    linear_combination (s t) * hstef
  rwa [hval] at hcomp

/-- Transformed Stefan interface condition at `ξ = 1` for a Neumann Stefan solution:
`∂_ξ F(1, t) = -s(t) β(s(t)) s'(t)`, capturing the `s(t)` factor omitted in line 303. -/
theorem hasDerivWithinAt_immobilizeTemp_stefan_right {T : ℝ} {β h s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanNeumannSol T β h s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (hst : 0 < s t) :
    HasDerivWithinAt (fun η ↦ immobilizeTemp s U η t)
      (-s t * β (s t) * derivWithin s (Set.Ioc 0 T) t) (Set.Icc 0 1) 1 :=
  hasDerivWithinAt_immobilizeTemp_stefan_right_aux hsol.fixedSol.heatSol ht hst
    (hsol.stefan_cond ht)

/-- Transformed Stefan interface condition at `ξ = 1` for a Dirichlet Stefan solution. -/
theorem hasDerivWithinAt_immobilizeTemp_stefan_right_dirichlet {T : ℝ} {β g s : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} (hsol : IsStefanDirichletSol T β g s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hst : 0 < s t) :
    HasDerivWithinAt (fun η ↦ immobilizeTemp s U η t)
      (-s t * β (s t) * derivWithin s (Set.Ioc 0 T) t) (Set.Icc 0 1) 1 :=
  hasDerivWithinAt_immobilizeTemp_stefan_right_aux hsol.fixedSol.heatSol ht hst
    (hsol.stefan_cond ht)

/-- Change-of-variables identity `∫_0^{s(t)} U(x, t) dx = s(t) ∫_0^1 F(ξ, t) dξ` under the
boundary-immobilization transformation `ξ = x / s(t)`. -/
theorem integral_eq_mul_integral_immobilizeTemp (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) :
    ∫ x in (0 : ℝ)..(s t), U x t = s t * ∫ ξ in (0 : ℝ)..(1 : ℝ), immobilizeTemp s U ξ t := by
  by_cases hs : s t = 0
  · simp [hs]
  · have hcomp :=
      intervalIntegral.integral_comp_mul_right (fun y ↦ U y t) hs (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    calc
      ∫ x in (0 : ℝ)..(s t), U x t
          = s t * ((s t)⁻¹ * ∫ x in (0 : ℝ)..(s t), U x t) := by
            rw [mul_inv_cancel_left₀ hs]
      _ = s t * ∫ ξ in (0 : ℝ)..(1 : ℝ), immobilizeTemp s U ξ t := by
            rw [← hcomp]
            rfl

/-- Squared-boundary derivative identity `d/dt (z(t) / 2) = s(t) s'(t)` for `z(t) = s(t)²`
(line 311). -/
theorem hasDerivAt_sq_half_eq_mul_deriv {s : ℝ → ℝ} {s' t : ℝ} (hs : HasDerivAt s s' t) :
    HasDerivAt (fun τ ↦ (s τ) ^ 2 / 2) (s t * s') t := by
  have hsq : HasDerivAt (fun τ ↦ (s τ) ^ 2) (s' * s t + s t * s') t := by
    have hm : HasDerivAt (fun τ ↦ s τ * s τ) (s' * s t + s t * s') t := hs.mul hs
    simpa only [sq] using hm
  have hhalf : HasDerivAt (fun τ ↦ (s τ) ^ 2 / 2) ((s' * s t + s t * s') / 2) t :=
    hsq.div_const 2
  have hval : (s' * s t + s t * s') / 2 = s t * s' := by ring
  rwa [hval] at hhalf

end BoundaryAndIntegral

/-! ### 4. Crank–Nicolson discretization and tridiagonal linear system -/

section CrankNicolson

/-- Crank–Nicolson parabolic mesh ratio `ρ^n = z^{n - 1/2} * (2 Δξ² / Δt)` (line 328). -/
@[expose] noncomputable def bimRho (dξ dt zMid : ℝ) : ℝ :=
  zMid * (2 * dξ ^ 2 / dt)

theorem bimRho_def (dξ dt zMid : ℝ) :
    bimRho dξ dt zMid = zMid * (2 * dξ ^ 2 / dt) := rfl

@[simp, grind =]
theorem bimRho_apply (dξ dt zMid : ℝ) :
    bimRho dξ dt zMid = zMid * (2 * dξ ^ 2 / dt) := rfl

/-- Crank–Nicolson advection coefficient `σ_i^n = (ξ_i / 4) * (dz/dt)^n * Δξ` (line 328). -/
@[expose] noncomputable def bimSigma (dξ ξ dzdt : ℝ) : ℝ :=
  ξ / 4 * dzdt * dξ

theorem bimSigma_def (dξ ξ dzdt : ℝ) :
    bimSigma dξ ξ dzdt = ξ / 4 * dzdt * dξ := rfl

@[simp, grind =]
theorem bimSigma_apply (dξ ξ dzdt : ℝ) :
    bimSigma dξ ξ dzdt = ξ / 4 * dzdt * dξ := rfl

/-- Left-hand tridiagonal matrix `L^n ∈ ℝ^{(N+1) × (N+1)}` of the Crank–Nicolson boundary
immobilization scheme (`\eqref{Matrix:Left matrix}`, lines 349–360). -/
@[expose] noncomputable def bimLeftMatrix (N : ℕ) (ρ : ℝ) (σ : ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j ↦
    if i.val = 0 then
      if j.val = 0 then -(2 + ρ) else if j.val = 1 then 2 else 0
    else if i.val = N then
      if j.val = N then -(2 + ρ) else 0
    else
      if j.val + 1 = i.val then 1 - σ i.val
      else if j.val = i.val then -(2 + ρ)
      else if j.val = i.val + 1 then 1 + σ i.val
      else 0

theorem bimLeftMatrix_def (N : ℕ) (ρ : ℝ) (σ : ℕ → ℝ) :
    bimLeftMatrix N ρ σ =
      fun i j ↦
        if i.val = 0 then
          if j.val = 0 then -(2 + ρ) else if j.val = 1 then 2 else 0
        else if i.val = N then
          if j.val = N then -(2 + ρ) else 0
        else
          if j.val + 1 = i.val then 1 - σ i.val
          else if j.val = i.val then -(2 + ρ)
          else if j.val = i.val + 1 then 1 + σ i.val
          else 0 := rfl

@[simp, grind =]
theorem bimLeftMatrix_apply (N : ℕ) (ρ : ℝ) (σ : ℕ → ℝ) (i j : Fin (N + 1)) :
    bimLeftMatrix N ρ σ i j =
      if i.val = 0 then
        if j.val = 0 then -(2 + ρ) else if j.val = 1 then 2 else 0
      else if i.val = N then
        if j.val = N then -(2 + ρ) else 0
      else
        if j.val + 1 = i.val then 1 - σ i.val
        else if j.val = i.val then -(2 + ρ)
        else if j.val = i.val + 1 then 1 + σ i.val
        else 0 := rfl

/-- Right-hand tridiagonal matrix `R^n ∈ ℝ^{(N+1) × (N+1)}` of the Crank–Nicolson boundary
immobilization scheme (`\eqref{Matrix:Right matrix}`, lines 364–375). -/
@[expose] noncomputable def bimRightMatrix (N : ℕ) (ρ : ℝ) (σ : ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j ↦
    if i.val = 0 then
      if j.val = 0 then 2 - ρ else if j.val = 1 then -2 else 0
    else if i.val = N then
      if j.val = N then 2 - ρ else 0
    else
      if j.val + 1 = i.val then -1 + σ i.val
      else if j.val = i.val then 2 - ρ
      else if j.val = i.val + 1 then -1 - σ i.val
      else 0

theorem bimRightMatrix_def (N : ℕ) (ρ : ℝ) (σ : ℕ → ℝ) :
    bimRightMatrix N ρ σ =
      fun i j ↦
        if i.val = 0 then
          if j.val = 0 then 2 - ρ else if j.val = 1 then -2 else 0
        else if i.val = N then
          if j.val = N then 2 - ρ else 0
        else
          if j.val + 1 = i.val then -1 + σ i.val
          else if j.val = i.val then 2 - ρ
          else if j.val = i.val + 1 then -1 - σ i.val
          else 0 := rfl

@[simp, grind =]
theorem bimRightMatrix_apply (N : ℕ) (ρ : ℝ) (σ : ℕ → ℝ) (i j : Fin (N + 1)) :
    bimRightMatrix N ρ σ i j =
      if i.val = 0 then
        if j.val = 0 then 2 - ρ else if j.val = 1 then -2 else 0
      else if i.val = N then
        if j.val = N then 2 - ρ else 0
      else
        if j.val + 1 = i.val then -1 + σ i.val
        else if j.val = i.val then 2 - ρ
        else if j.val = i.val + 1 then -1 - σ i.val
        else 0 := rfl

/-- Boundary forcing vector `E^n = [4 Δξ (s^n h^n + s^{n-1} h^{n-1}) / 2, 0, ..., 0]^T`
(line 378). -/
@[expose] noncomputable def bimRhsVector (N : ℕ) (dξ sPrev hPrev sCurr hCurr : ℝ) :
    Fin (N + 1) → ℝ :=
  fun i ↦ if i.val = 0 then 4 * dξ * ((sCurr * hCurr + sPrev * hPrev) / 2) else 0

theorem bimRhsVector_def (N : ℕ) (dξ sPrev hPrev sCurr hCurr : ℝ) :
    bimRhsVector N dξ sPrev hPrev sCurr hCurr =
      fun i ↦ if i.val = 0 then 4 * dξ * ((sCurr * hCurr + sPrev * hPrev) / 2) else 0 := rfl

@[simp, grind =]
theorem bimRhsVector_apply (N : ℕ) (dξ sPrev hPrev sCurr hCurr : ℝ) (i : Fin (N + 1)) :
    bimRhsVector N dξ sPrev hPrev sCurr hCurr i =
      if i.val = 0 then 4 * dξ * ((sCurr * hCurr + sPrev * hPrev) / 2) else 0 := rfl

/-- Algebraic equivalence between the raw Crank–Nicolson interior discretization (line 331) and
the grouped tridiagonal equation `\eqref{eq:Equation i=1..N-1}` (line 332). -/
theorem bim_cn_interior_eq_iff
    (ρ σ fCurrPrev fCurrCurr fCurrNext fPrevPrev fPrevCurr fPrevNext : ℝ) :
    (fCurrNext - 2 * fCurrCurr + fCurrPrev) + (fPrevNext - 2 * fPrevCurr + fPrevPrev) =
        ρ * (fCurrCurr - fPrevCurr) -
          σ * ((fCurrNext - fCurrPrev) + (fPrevNext - fPrevPrev)) ↔
      (1 - σ) * fCurrPrev - (2 + ρ) * fCurrCurr + (1 + σ) * fCurrNext =
        -(1 - σ) * fPrevPrev + (2 - ρ) * fPrevCurr - (1 + σ) * fPrevNext := by
  constructor <;> intro h <;> linarith

/-- Algebraic equivalence between the `i = 0` Crank–Nicolson stencil with second-order ghost-point
elimination `F_{-1} = F_1 - 2 h s Δξ` and equation `\eqref{eq:Equation i=0}` (line 338). -/
theorem bim_cn_left_ghost_eq_iff
    (ρ dξ sPrev hPrev sCurr hCurr fCurr0 fCurr1 fPrev0 fPrev1 : ℝ) :
    let fCurrNeg1 := fCurr1 - 2 * hCurr * sCurr * dξ
    let fPrevNeg1 := fPrev1 - 2 * hPrev * sPrev * dξ
    (fCurr1 - 2 * fCurr0 + fCurrNeg1) + (fPrev1 - 2 * fPrev0 + fPrevNeg1) =
        ρ * (fCurr0 - fPrev0) ↔
      -(2 + ρ) * fCurr0 + 2 * fCurr1 =
        (2 - ρ) * fPrev0 - 2 * fPrev1 + 4 * dξ * ((sCurr * hCurr + sPrev * hPrev) / 2) := by
  dsimp only
  constructor <;> intro h <;> linarith

private lemma sum_fin_row_zero {N : ℕ} (hN : 1 ≤ N) (g : Fin (N + 1) → ℝ)
    (hg : ∀ j : Fin (N + 1), j.val ≠ 0 → j.val ≠ 1 → g j = 0) :
    ∑ j : Fin (N + 1), g j = g ⟨0, Nat.zero_lt_succ N⟩ + g ⟨1, Nat.succ_lt_succ hN⟩ := by
  let j0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  let j1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
  have h01 : j0 ≠ j1 := by simp [j0, j1]
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j0),
    ← Finset.add_sum_erase (Finset.univ.erase j0) g
      (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, g j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    exact hg j (fun h ↦ hj.2.1 (Fin.ext h)) (fun h ↦ hj.1 (Fin.ext h))
  rw [hrest, add_zero]

private lemma sum_fin_row_interior {N : ℕ} (i : Fin (N + 1)) (hi0 : 0 < i.val) (hiN : i.val < N)
    (g : Fin (N + 1) → ℝ)
    (hg : ∀ j : Fin (N + 1), j.val + 1 ≠ i.val → j.val ≠ i.val → j.val ≠ i.val + 1 → g j = 0) :
    ∑ j : Fin (N + 1), g j =
      g ⟨i.val - 1, by omega⟩ + g i + g ⟨i.val + 1, by omega⟩ := by
  let jm : Fin (N + 1) := ⟨i.val - 1, by omega⟩
  let jp : Fin (N + 1) := ⟨i.val + 1, by omega⟩
  have hm_ne_i : jm ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [jm] at hv
    omega
  have hp_ne_i : jp ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [jp] at hv
    omega
  have hp_ne_m : jp ≠ jm := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [jp, jm] at hv
    omega
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ jm),
    ← Finset.add_sum_erase (Finset.univ.erase jm) g
      (Finset.mem_erase.mpr ⟨hm_ne_i.symm, Finset.mem_univ i⟩),
    ← Finset.add_sum_erase ((Finset.univ.erase jm).erase i) g
      (Finset.mem_erase.mpr ⟨hp_ne_i, Finset.mem_erase.mpr ⟨hp_ne_m, Finset.mem_univ jp⟩⟩)]
  have hrest : ∑ j ∈ ((Finset.univ.erase jm).erase i).erase jp, g j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
    refine hg j (fun h ↦ hj.2.2.1 (Fin.ext (by dsimp [jm]; omega)))
      (fun h ↦ hj.2.1 (Fin.ext h)) (fun h ↦ hj.1 (Fin.ext h))
  rw [hrest, add_zero, ← add_assoc]

private lemma bimLeftMatrix_mulVec_row_zero {N : ℕ} (hN : 1 ≤ N) (ρ : ℝ) (σ : ℕ → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (bimLeftMatrix N ρ σ *ᵥ f) ⟨0, Nat.zero_lt_succ N⟩ =
      -(2 + ρ) * f ⟨0, Nat.zero_lt_succ N⟩ + 2 * f ⟨1, Nat.succ_lt_succ hN⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_row_zero hN]
  · simp
  · intro j hj0 hj1
    simp [hj0, hj1]

private lemma bimRightMatrix_mulVec_row_zero {N : ℕ} (hN : 1 ≤ N) (ρ : ℝ) (σ : ℕ → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (bimRightMatrix N ρ σ *ᵥ f) ⟨0, Nat.zero_lt_succ N⟩ =
      (2 - ρ) * f ⟨0, Nat.zero_lt_succ N⟩ - 2 * f ⟨1, Nat.succ_lt_succ hN⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_row_zero hN]
  · simp [sub_eq_add_neg]
  · intro j hj0 hj1
    simp [hj0, hj1]

private lemma bimLeftMatrix_mulVec_row_interior {N : ℕ} (ρ : ℝ) (σ : ℕ → ℝ)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (hi0 : 0 < i.val) (hiN : i.val < N) :
    (bimLeftMatrix N ρ σ *ᵥ f) i =
      (1 - σ i.val) * f ⟨i.val - 1, by omega⟩ -
        (2 + ρ) * f i + (1 + σ i.val) * f ⟨i.val + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_row_interior i hi0 hiN]
  · have hi0' : i.val ≠ 0 := hi0.ne'
    have hiN' : i.val ≠ N := hiN.ne
    have hm1 : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi0
    have hp1 : ¬(i.val + 1 + 1 = i.val) := by omega
    have hp2 : ¬(i.val + 1 = i.val) := by omega
    simp only [bimLeftMatrix_apply, hi0', hiN', hm1, hp1, hp2, ↓reduceIte]
    ring
  · intro j hjm hji hjp
    have hi0' : i.val ≠ 0 := hi0.ne'
    have hiN' : i.val ≠ N := hiN.ne
    simp [hi0', hiN', hjm, hji, hjp]

private lemma bimRightMatrix_mulVec_row_interior {N : ℕ} (ρ : ℝ) (σ : ℕ → ℝ)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (hi0 : 0 < i.val) (hiN : i.val < N) :
    (bimRightMatrix N ρ σ *ᵥ f) i =
      -(1 - σ i.val) * f ⟨i.val - 1, by omega⟩ +
        (2 - ρ) * f i - (1 + σ i.val) * f ⟨i.val + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_row_interior i hi0 hiN]
  · have hi0' : i.val ≠ 0 := hi0.ne'
    have hiN' : i.val ≠ N := hiN.ne
    have hm1 : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi0
    have hp1 : ¬(i.val + 1 + 1 = i.val) := by omega
    have hp2 : ¬(i.val + 1 = i.val) := by omega
    simp only [bimRightMatrix_apply, hi0', hiN', hm1, hp1, hp2, ↓reduceIte]
    ring
  · intro j hjm hji hjp
    have hi0' : i.val ≠ 0 := hi0.ne'
    have hiN' : i.val ≠ N := hiN.ne
    simp [hi0', hiN', hjm, hji, hjp]

private lemma bimLeftMatrix_mulVec_row_last {N : ℕ} (hN : 1 ≤ N) (ρ : ℝ) (σ : ℕ → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (bimLeftMatrix N ρ σ *ᵥ f) ⟨N, Nat.lt_succ_self N⟩ =
      -(2 + ρ) * f ⟨N, Nat.lt_succ_self N⟩ := by
  let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have hN0 : N ≠ 0 := by omega
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single iN]
  · simp [iN, hN0]
  · intro j _ hj
    have hjN : j.val ≠ N := fun h ↦ hj (Fin.ext h)
    simp [hN0, hjN]
  · intro h
    exact absurd (Finset.mem_univ iN) h

private lemma bimRightMatrix_mulVec_row_last {N : ℕ} (hN : 1 ≤ N) (ρ : ℝ) (σ : ℕ → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (bimRightMatrix N ρ σ *ᵥ f) ⟨N, Nat.lt_succ_self N⟩ =
      (2 - ρ) * f ⟨N, Nat.lt_succ_self N⟩ := by
  let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have hN0 : N ≠ 0 := by omega
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single iN]
  · simp [iN, hN0]
  · intro j _ hj
    have hjN : j.val ≠ N := fun h ↦ hj (Fin.ext h)
    simp [hN0, hjN]
  · intro h
    exact absurd (Finset.mem_univ iN) h

/-- Equivalence between the matrix system `L^n f^n = R^n f^{n-1} + E^n` (line 383) and the
coupled nodal Crank–Nicolson equations `\eqref{eq:Equation i=0}`, `\eqref{eq:Equation i=1..N-1}`,
and `\eqref{eq:Equation i=N}` (lines 332–344). -/
theorem bimMatrixSystem_iff_nodal {N : ℕ} (hN : 1 ≤ N) (ρ dξ sPrev hPrev sCurr hCurr : ℝ)
    (σ : ℕ → ℝ) (fCurr fPrev : Fin (N + 1) → ℝ) :
    bimLeftMatrix N ρ σ *ᵥ fCurr =
        bimRightMatrix N ρ σ *ᵥ fPrev + bimRhsVector N dξ sPrev hPrev sCurr hCurr ↔
      (-(2 + ρ) * fCurr ⟨0, Nat.zero_lt_succ N⟩ + 2 * fCurr ⟨1, Nat.succ_lt_succ hN⟩ =
          (2 - ρ) * fPrev ⟨0, Nat.zero_lt_succ N⟩ - 2 * fPrev ⟨1, Nat.succ_lt_succ hN⟩ +
            4 * dξ * ((sCurr * hCurr + sPrev * hPrev) / 2)) ∧
        (∀ (i : Fin (N + 1)) (hi0 : 0 < i.val) (hiN : i.val < N),
          (1 - σ i.val) * fCurr ⟨i.val - 1, by omega⟩ -
              (2 + ρ) * fCurr i + (1 + σ i.val) * fCurr ⟨i.val + 1, by omega⟩ =
            -(1 - σ i.val) * fPrev ⟨i.val - 1, by omega⟩ +
              (2 - ρ) * fPrev i - (1 + σ i.val) * fPrev ⟨i.val + 1, by omega⟩) ∧
        (-(2 + ρ) * fCurr ⟨N, Nat.lt_succ_self N⟩ =
          (2 - ρ) * fPrev ⟨N, Nat.lt_succ_self N⟩) := by
  constructor
  · intro hmat
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun hmat ⟨0, Nat.zero_lt_succ N⟩
      rw [Pi.add_apply, bimLeftMatrix_mulVec_row_zero hN, bimRightMatrix_mulVec_row_zero hN] at h0
      simpa using h0
    · intro i hi0 hiN
      have hi := congrFun hmat i
      have hi0' : i.val ≠ 0 := hi0.ne'
      rw [Pi.add_apply, bimLeftMatrix_mulVec_row_interior ρ σ fCurr i hi0 hiN,
        bimRightMatrix_mulVec_row_interior ρ σ fPrev i hi0 hiN] at hi
      simpa [hi0'] using hi
    · have hlast := congrFun hmat ⟨N, Nat.lt_succ_self N⟩
      have hN0 : N ≠ 0 := by omega
      rw [Pi.add_apply, bimLeftMatrix_mulVec_row_last hN,
        bimRightMatrix_mulVec_row_last hN] at hlast
      simpa [hN0] using hlast
  · rintro ⟨h0, hint, hlast⟩
    ext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hi0
      subst hi_eq
      rw [Pi.add_apply, bimLeftMatrix_mulVec_row_zero hN, bimRightMatrix_mulVec_row_zero hN]
      simpa using h0
    · by_cases hiN : i.val = N
      · have hi_eq : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hiN
        subst hi_eq
        rw [Pi.add_apply, bimLeftMatrix_mulVec_row_last hN, bimRightMatrix_mulVec_row_last hN]
        simpa [hi0] using hlast
      · have hi0_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hiN_lt : i.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiN
        rw [Pi.add_apply, bimLeftMatrix_mulVec_row_interior ρ σ fCurr i hi0_pos hiN_lt,
          bimRightMatrix_mulVec_row_interior ρ σ fPrev i hi0_pos hiN_lt]
        simpa [hi0] using hint i hi0_pos hiN_lt

private lemma bimLeftMatrix_rowDomMargin_ge {N : ℕ} {ρ : ℝ} {σ : ℕ → ℝ} (hρ : 0 < ρ)
    (hσ : ∀ i : Fin (N + 1), |σ i| ≤ 1) (i : Fin (N + 1)) :
    ρ ≤ (bimLeftMatrix N ρ σ).rowDomMargin i := by
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def, Real.norm_eq_abs]
  simp only [Real.norm_eq_abs]
  have hdiag : |bimLeftMatrix N ρ σ i i| = 2 + ρ := by
    by_cases hi0 : i.val = 0
    · simp only [bimLeftMatrix_apply, hi0, ↓reduceIte]
      rw [abs_neg, abs_of_pos (by linarith)]
    · by_cases hiN : i.val = N
      · have hN0 : N ≠ 0 := by omega
        simp only [bimLeftMatrix_apply, hiN, hN0, ↓reduceIte]
        rw [abs_neg, abs_of_pos (by linarith)]
      · have hself1 : ¬(i.val + 1 = i.val) := by omega
        simp only [bimLeftMatrix_apply, hi0, hiN, hself1, ↓reduceIte]
        rw [abs_neg, abs_of_pos (by linarith)]
  rw [hdiag]
  suffices hsum : ∑ j ∈ Finset.univ.erase i, |bimLeftMatrix N ρ σ i j| ≤ 2 by linarith
  by_cases hi0 : i.val = 0
  · by_cases hN0 : N = 0
    · subst hN0
      have herase : (Finset.univ.erase i : Finset (Fin 1)) = ∅ := by
        ext j
        simp [Subsingleton.elim j i]
      rw [herase]
      simp
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      let j1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN1⟩
      have hj1_ne : j1 ≠ i := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [j1] at hv
        omega
      rw [Finset.sum_eq_single j1]
      · simp [j1, hi0]
      · intro j hj hjj1
        have hj_ne_i : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj_val0 : j.val ≠ 0 := fun h ↦ hj_ne_i (Fin.ext (h.trans hi0.symm))
        have hj_val1 : j.val ≠ 1 := fun h ↦ hjj1 (Fin.ext h)
        simp [hi0, hj_val0, hj_val1]
      · intro h
        exact absurd (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1⟩) h
  · by_cases hiN : i.val = N
    · have hN0 : N ≠ 0 := by omega
      have hzero : ∑ j ∈ Finset.univ.erase i, |bimLeftMatrix N ρ σ i j| = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_ne_i : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj_valN : j.val ≠ N := fun h ↦ hj_ne_i (Fin.ext (h.trans hiN.symm))
        simp [hiN, hN0, hj_valN]
      rw [hzero]
      norm_num
    · have hi0_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hiN_lt : i.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiN
      let jm : Fin (N + 1) := ⟨i.val - 1, by omega⟩
      let jp : Fin (N + 1) := ⟨i.val + 1, by omega⟩
      have hjm_ne : jm ≠ i := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [jm] at hv
        omega
      have hjp_ne : jp ≠ i := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [jp] at hv
        omega
      have hjp_ne_jm : jp ≠ jm := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [jp, jm] at hv
        omega
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hjm_ne, Finset.mem_univ jm⟩),
        ← Finset.add_sum_erase ((Finset.univ.erase i).erase jm) _
          (Finset.mem_erase.mpr ⟨hjp_ne_jm, Finset.mem_erase.mpr ⟨hjp_ne, Finset.mem_univ jp⟩⟩)]
      have hrest :
          ∑ j ∈ ((Finset.univ.erase i).erase jm).erase jp, |bimLeftMatrix N ρ σ i j| = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
        have hjm1 : j.val + 1 ≠ i.val := fun h ↦ hj.2.1 (Fin.ext (by dsimp [jm]; omega))
        have hji : j.val ≠ i.val := fun h ↦ hj.2.2.1 (Fin.ext h)
        have hjp1 : j.val ≠ i.val + 1 := fun h ↦ hj.1 (Fin.ext h)
        simp [hi0, hiN, hjm1, hji, hjp1]
      rw [hrest, add_zero]
      have hm1 : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi0_pos
      have hp1 : ¬(i.val + 1 + 1 = i.val) := by omega
      have hp2 : ¬(i.val + 1 = i.val) := by omega
      have hσ_b : -1 ≤ σ i.val ∧ σ i.val ≤ 1 := abs_le.mp (hσ i)
      have h_entry_m : |bimLeftMatrix N ρ σ i jm| = 1 - σ i.val := by
        simp only [bimLeftMatrix_apply, hi0, hiN, jm, hm1, ↓reduceIte]
        exact abs_of_nonneg (by linarith)
      have h_entry_p : |bimLeftMatrix N ρ σ i jp| = 1 + σ i.val := by
        simp only [bimLeftMatrix_apply, hi0, hiN, jp, hp1, hp2, ↓reduceIte]
        exact abs_of_nonneg (by linarith)
      rw [h_entry_m, h_entry_p]
      linarith

/-- Strict row diagonal dominance of `L^n` whenever `ρ > 0` and `|σ_i^n| ≤ 1` for all
`i : Fin (N + 1)`. -/
theorem bimLeftMatrix_isStrictlyRowDiagDominant {N : ℕ} {ρ : ℝ} {σ : ℕ → ℝ} (hρ : 0 < ρ)
    (hσ : ∀ i : Fin (N + 1), |σ i| ≤ 1) :
    (bimLeftMatrix N ρ σ).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin hρ (bimLeftMatrix_rowDomMargin_ge hρ hσ)

/-- Matrix invertibility (`IsUnit`) of `L^n` whenever `ρ > 0` and `|σ_i^n| ≤ 1` for all
`i : Fin (N + 1)`. -/
theorem bimLeftMatrix_isUnit {N : ℕ} {ρ : ℝ} {σ : ℕ → ℝ} (hρ : 0 < ρ)
    (hσ : ∀ i : Fin (N + 1), |σ i| ≤ 1) :
    IsUnit (bimLeftMatrix N ρ σ) :=
  (bimLeftMatrix_isStrictlyRowDiagDominant hρ hσ).isUnit

/-- Bijectivity of `f ↦ L^n *ᵥ f` whenever `ρ > 0` and `|σ_i^n| ≤ 1` for all
`i : Fin (N + 1)`. -/
theorem bimLeftMatrix_mulVec_bijective {N : ℕ} {ρ : ℝ} {σ : ℕ → ℝ} (hρ : 0 < ρ)
    (hσ : ∀ i : Fin (N + 1), |σ i| ≤ 1) :
    Function.Bijective (bimLeftMatrix N ρ σ).mulVec :=
  (bimLeftMatrix_isStrictlyRowDiagDominant hρ hσ).mulVec_bijective

end CrankNicolson

/-! ### 5. Discrete $L^2$ error, convergence order, and exact benchmark witness -/

section DiscreteErrorAndBenchmark

/-- Dyadic spatial mesh step `Δξ_k = 2^{-k} Δξ_0` (Section 4.2, line 418). -/
@[expose] noncomputable def dyadicGridStep (dξ₀ : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k * dξ₀

theorem dyadicGridStep_def (dξ₀ : ℝ) (k : ℕ) :
    dyadicGridStep dξ₀ k = (2 : ℝ)⁻¹ ^ k * dξ₀ := rfl

@[simp, grind =]
theorem dyadicGridStep_apply (dξ₀ : ℝ) (k : ℕ) :
    dyadicGridStep dξ₀ k = (2 : ℝ)⁻¹ ^ k * dξ₀ := rfl

/-- Discrete $L^2$ error `E_k^n = (Δξ ∑_{i=0}^N (F_i - T_i)²)^{1/2}` (Section 4.2, line 426). -/
@[expose] noncomputable def discreteL2Error (dξ : ℝ) (N : ℕ) (numVals exactVals : ℕ → ℝ) : ℝ :=
  Real.sqrt (dξ * ∑ i ∈ Finset.range (N + 1), (numVals i - exactVals i) ^ 2)

theorem discreteL2Error_def (dξ : ℝ) (N : ℕ) (numVals exactVals : ℕ → ℝ) :
    discreteL2Error dξ N numVals exactVals =
      Real.sqrt (dξ * ∑ i ∈ Finset.range (N + 1), (numVals i - exactVals i) ^ 2) := rfl

@[simp, grind =]
theorem discreteL2Error_apply (dξ : ℝ) (N : ℕ) (numVals exactVals : ℕ → ℝ) :
    discreteL2Error dξ N numVals exactVals =
      Real.sqrt (dξ * ∑ i ∈ Finset.range (N + 1), (numVals i - exactVals i) ^ 2) := rfl

/-- Empirical order of convergence `p = log(E_k / E_{k+1}) / log(Δξ_k / Δξ_{k+1})`
(Section 4.2, line 430). -/
@[expose] noncomputable def empiricalConvergenceOrder (ePrev eCurr dξPrev dξCurr : ℝ) : ℝ :=
  Real.log (ePrev / eCurr) / Real.log (dξPrev / dξCurr)

theorem empiricalConvergenceOrder_def (ePrev eCurr dξPrev dξCurr : ℝ) :
    empiricalConvergenceOrder ePrev eCurr dξPrev dξCurr =
      Real.log (ePrev / eCurr) / Real.log (dξPrev / dξCurr) := rfl

@[simp, grind =]
theorem empiricalConvergenceOrder_apply (ePrev eCurr dξPrev dξCurr : ℝ) :
    empiricalConvergenceOrder ePrev eCurr dξPrev dξCurr =
      Real.log (ePrev / eCurr) / Real.log (dξPrev / dξCurr) := rfl

/-- Nonnegativity of the discrete $L^2$ error. -/
theorem discreteL2Error_nonneg (dξ : ℝ) (N : ℕ) (numVals exactVals : ℕ → ℝ) :
    0 ≤ discreteL2Error dξ N numVals exactVals :=
  Real.sqrt_nonneg _

/-- Logarithmic step ratio `log(Δξ_k / Δξ_{k+1}) = log 2` for dyadic grid refinement `Δξ_0 > 0`. -/
theorem log_dyadicGridStep_div_succ {dξ₀ : ℝ} (hd : 0 < dξ₀) (k : ℕ) :
    Real.log (dyadicGridStep dξ₀ k / dyadicGridStep dξ₀ (k + 1)) = Real.log 2 := by
  have hpow_ne : (2 : ℝ)⁻¹ ^ k ≠ 0 := by positivity
  have hratio : dyadicGridStep dξ₀ k / dyadicGridStep dξ₀ (k + 1) = 2 := by
    simp only [dyadicGridStep_apply, pow_succ]
    calc
      (2 : ℝ)⁻¹ ^ k * dξ₀ / ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ * dξ₀)
          = ((2 : ℝ)⁻¹ ^ k * dξ₀) / ((2 : ℝ)⁻¹ ^ k * dξ₀ * (2 : ℝ)⁻¹) := by ring
      _ = ((2 : ℝ)⁻¹)⁻¹ := by
          rw [div_mul_eq_div_div, div_self (mul_ne_zero hpow_ne hd.ne'), one_div]
      _ = 2 := inv_inv 2
  rw [hratio]

/-- If `E_{k+1} = 2^{-p} E_k` with `E_k > 0` under dyadic refinement `Δξ_0 > 0`, then the
empirical convergence order equals `p`. -/
theorem empiricalConvergenceOrder_of_exact_power {ePrev eCurr dξ₀ p : ℝ}
    (he : 0 < ePrev) (hratio : eCurr = (2 : ℝ)⁻¹ ^ p * ePrev) (hd : 0 < dξ₀) (k : ℕ) :
    empiricalConvergenceOrder ePrev eCurr (dyadicGridStep dξ₀ k) (dyadicGridStep dξ₀ (k + 1)) =
      p := by
  have heratio : ePrev / eCurr = (2 : ℝ) ^ p := by
    calc
      ePrev / eCurr = (ePrev / ePrev) / (2 : ℝ)⁻¹ ^ p := by rw [hratio]; ring
      _ = 1 / (2 : ℝ)⁻¹ ^ p := by rw [div_self he.ne']
      _ = (2 : ℝ) ^ p := by rw [one_div, ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) p, inv_inv]
  rw [empiricalConvergenceOrder_apply, heratio,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2) p, log_dyadicGridStep_div_succ hd k]
  exact mul_div_cancel_right₀ p (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- Active benchmark witness on the exact exponential Stefan solution
`(exactStefanS, exactStefanU)`:
1. `immobilizeTemp exactStefanS exactStefanU ξ t = Real.exp (t * (1 - ξ)) - 1`;
2. `F = immobilizeTemp exactStefanS exactStefanU` satisfies the transformed parabolic PDE
   `\eqref{eq:standard parabolic tranformed}` on every interior point
   `(ξ * s(t), t) ∈ Q_{s, T}`;
3. `F(0, t) = Real.exp t - 1` (`\eqref{eq:Dirichlet boundary transformed}`),
   `∂_ξ F(0, t) = -s(t) Real.exp t`, and `∂_ξ F(1, t) = -s(t) * 1 * s'(t)` for `0 < t`. -/
theorem immobilize_exactStefan_witness :
    (∀ ξ t : ℝ,
      immobilizeTemp exactStefanS exactStefanU ξ t = Real.exp (t * (1 - ξ)) - 1) ∧
    (∀ {T ξ t : ℝ}, (ξ * exactStefanS t, t) ∈ movingHeatOpen exactStefanS T →
      deriv (fun η ↦ deriv (fun ζ ↦ immobilizeTemp exactStefanS exactStefanU ζ t) η) ξ =
        (exactStefanS t) ^ 2 * deriv (fun τ ↦ immobilizeTemp exactStefanS exactStefanU ξ τ) t -
          exactStefanS t * ξ * deriv exactStefanS t *
            deriv (fun η ↦ immobilizeTemp exactStefanS exactStefanU η t) ξ) ∧
    (∀ t : ℝ, immobilizeTemp exactStefanS exactStefanU 0 t = Real.exp t - 1) ∧
    (∀ {t : ℝ}, 0 < t →
      HasDerivWithinAt (fun η ↦ immobilizeTemp exactStefanS exactStefanU η t)
        (-exactStefanS t * Real.exp t) (Set.Icc 0 1) 0) ∧
    (∀ {t : ℝ}, 0 < t →
      HasDerivWithinAt (fun η ↦ immobilizeTemp exactStefanS exactStefanU η t)
        (-exactStefanS t * 1 * derivWithin exactStefanS (Set.Ioc 0 (t + 1)) t)
        (Set.Icc 0 1) 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ t
    simp only [immobilizeTemp_apply, exactStefanS_apply, exactStefanU_apply]
    ring_nf
  · intro T ξ t hp
    have hT : 0 < T := lt_trans hp.1 hp.2.1
    have hU : IsFixedBoundaryHeatSol T exactStefanS exactStefanU :=
      (isStefanDirichletSol_exactStefan hT).fixedSol.heatSol
    have hU_diff :
        DifferentiableAt ℝ (Function.uncurry exactStefanU) (ξ * exactStefanS t, t) := by
      have huc : Differentiable ℝ (Function.uncurry exactStefanU) := by
        change Differentiable ℝ (fun p : ℝ × ℝ ↦ Real.exp (p.2 - p.1) - 1)
        fun_prop
      exact huc.differentiableAt
    have hs_diff : DifferentiableAt ℝ exactStefanS t := differentiable_id.differentiableAt
    exact immobilized_heat_pde hp hU hU_diff hs_diff
  · intro t
    exact immobilizeTemp_dirichlet_left (g := fun τ ↦ Real.exp τ - 1)
      (by rw [exactStefanU_apply, sub_zero])
  · intro t ht
    have hsol := isStefanNeumannSol_exactStefan (by linarith : 0 < t + 1)
    exact hasDerivWithinAt_immobilizeTemp_neumann_left hsol.fixedSol ⟨ht, by linarith⟩
      (by simpa using ht)
  · intro t ht
    have hsol := isStefanNeumannSol_exactStefan (by linarith : 0 < t + 1)
    exact hasDerivWithinAt_immobilizeTemp_stefan_right hsol ⟨ht, by linarith⟩
      (by simpa using ht)

end DiscreteErrorAndBenchmark

end Papers.arxiv_2202_06418
