module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06467.EnergyEstimates

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Papers.arxiv_2205_06467.OddInterfaceDynamics

/-!
# Moving-Boundary Rescaled Coordinates and Ghost-Point Discretization

This module formalizes the moving-boundary coordinate transformation $y = x / \xi(t)$ and the
central-difference ghost-point interface discretization from Subsections 3.2 and 3.3 of
Pelinovsky and de Rijk (`arXiv:2205.06467`).

## Main declarations

- `Papers.arxiv_2205_06467.rescaledProfile`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_rescaled_neg_iff`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_rescaled_pos_iff`,
  `Papers.arxiv_2205_06467.rescaled_interface_ode`,
  `Papers.arxiv_2205_06467.rescaled_interface_deriv_eq_of_odd_bvp`,
  `Papers.arxiv_2205_06467.rescaledCompactMass`,
  `Papers.arxiv_2205_06467.rescaledCompactEnergy`: moving-boundary rescaling
  $w(t, y) = u(t, \xi(t) y)$ and compact-region mass/energy integrals, with spatial/temporal chain
  rules, regional modular Burgers' PDE equivalences, far-field limit equivalence, rescaled
  interface ODE formulas, and change-of-variables identities linking
  `rescaledCompactMass`/`rescaledCompactEnergy` to `compactIntervalMass`/`compactIntervalEnergy`.
- `Papers.arxiv_2205_06467.ghostRight`, `Papers.arxiv_2205_06467.ghostLeft`,
  `Papers.arxiv_2205_06467.ghost_point_system_iff`,
  `Papers.arxiv_2205_06467.discreteInterfaceVel`,
  `Papers.arxiv_2205_06467.discreteInterfaceSlope`,
  `Papers.arxiv_2205_06467.discreteInterfaceCurvLeft`,
  `Papers.arxiv_2205_06467.discreteInterfaceCurvRight`: ghost-point coupling linear system
  existence and uniqueness, discrete interface velocity, slope, one-sided curvatures, and jump
  consistency.

## Source correspondence

`MBevaporation7.tex`:
- Subsection 3.2: `rescaledProfile`, `deriv_rescaledProfile`,
  `deriv_deriv_rescaledProfile`, `hasDerivAt_rescaledProfile_time`, `rescaled_pde_neg_iff`,
  `rescaled_pde_pos_iff`, `modularBurgersResidual_rescaled_neg_iff`,
  `modularBurgersResidual_rescaled_pos_iff`, `tendsto_rescaledProfile_atTop_iff`,
  `rescaled_interface_ode`, `rescaled_interface_deriv_eq_of_odd_bvp`, `ghostRight`, `ghostLeft`,
  `ghost_point_system_iff`, `discreteInterfaceVel`,
  `ghostLeft_interface_vel_eq_discreteInterfaceVel`,
  `ghostRight_interface_vel_eq_discreteInterfaceVel`, `discreteNeumann_iff`.
- Subsection 3.3: `discreteInterfaceSlope`, `discreteInterfaceCurvLeft`,
  `discreteInterfaceCurvRight`, `ghostRight_slope_eq_discreteInterfaceSlope`,
  `ghostLeft_slope_eq_discreteInterfaceSlope`, `ghostRight_curv_eq_discreteInterfaceCurvLeft`,
  `ghostLeft_curv_eq_discreteInterfaceCurvRight`, `discreteInterfaceCurv_jump`.
- Subsection 3.4: `rescaledCompactMass`, `rescaledCompactEnergy`,
  `rescaledCompactMass_rescaledProfile`, `rescaledCompactEnergy_rescaledProfile`,
  `rescaledCompactMass_rescaledProfile_eq_compactIntervalMass`,
  `rescaledCompactEnergy_rescaledProfile_eq_compactIntervalEnergy`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter intervalIntegral MeasureTheory Set
open scoped Topology

/-! ### Rescaled moving-boundary coordinate transformation -/

/-- Moving-boundary coordinate transformation $w(t, y) = u(t, \xi(t) y)$ mapping $x \in (0, \xi(t))$
and $x \in (\xi(t), \infty)$ to the fixed intervals $y \in (0, 1)$ and $y \in (1, \infty)$. -/
def rescaledProfile (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t y : ℝ) : ℝ := u t (ξ t * y)

theorem rescaledProfile_def (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t y : ℝ) :
    rescaledProfile u ξ t y = u t (ξ t * y) := by rfl

@[simp, grind =]
theorem rescaledProfile_apply (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t y : ℝ) :
    rescaledProfile u ξ t y = u t (ξ t * y) := by rfl

/-- Evaluation of `rescaledProfile` at the origin $y = 0$. -/
theorem rescaledProfile_zero (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t : ℝ) :
    rescaledProfile u ξ t 0 = u t 0 := by simp

/-- Evaluation of `rescaledProfile` at the normalized interface $y = 1$. -/
theorem rescaledProfile_one (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t : ℝ) :
    rescaledProfile u ξ t 1 = u t (ξ t) := by simp

/-- Spatial differentiability of `rescaledProfile u ξ t` at $y$ is equivalent to spatial
differentiability of `u t` at $\xi(t) y$ whenever $\xi(t) > 0$. -/
theorem differentiableAt_rescaledProfile_iff {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t y : ℝ}
    (hξ : 0 < ξ t) :
    DifferentiableAt ℝ (rescaledProfile u ξ t) y ↔ DifferentiableAt ℝ (u t) (ξ t * y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp y (differentiableAt_id.const_mul (ξ t))⟩
  have hy : DifferentiableAt ℝ (rescaledProfile u ξ t) ((ξ t)⁻¹ * (ξ t * y)) := by
    rwa [inv_mul_cancel_left₀ hξ.ne']
  refine (hy.comp (ξ t * y) (differentiableAt_id.const_mul (ξ t)⁻¹)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x ↦ by simp [mul_inv_cancel_left₀ hξ.ne']

/-- First spatial derivative $\partial_y w(t, y) = \xi(t) \, \partial_x u(t, \xi(t) y)$. -/
theorem deriv_rescaledProfile (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t y : ℝ) :
    deriv (rescaledProfile u ξ t) y = ξ t * deriv (u t) (ξ t * y) := by
  rw [funext (rescaledProfile_def u ξ t)]
  simpa [smul_eq_mul] using deriv_comp_mul_left (ξ t) (u t) y

/-- Second spatial derivative $\partial_{yy} w(t, y) = \xi(t)^2 \, \partial_{xx} u(t, \xi(t) y)$. -/
theorem deriv_deriv_rescaledProfile (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t y : ℝ) :
    deriv (deriv (rescaledProfile u ξ t)) y = ξ t ^ 2 * deriv (deriv (u t)) (ξ t * y) := by
  rw [funext (deriv_rescaledProfile u ξ t), deriv_const_mul_field]
  have h2 : deriv (fun z ↦ deriv (u t) (ξ t * z)) y = ξ t * deriv (deriv (u t)) (ξ t * y) := by
    simpa [smul_eq_mul] using deriv_comp_mul_left (ξ t) (deriv (u t)) y
  rw [h2]; ring

/-- Temporal `HasDerivAt` chain rule for `rescaledProfile`: for jointly Fréchet differentiable $u$
at $(t, \xi(t) y)$ and $\xi'(t) = \xi'$, the time derivative of $s \mapsto u(s, \xi(s) y)$ at $t$ is
$\partial_t u(t, \xi(t) y) + \xi' y \, \partial_x u(t, \xi(t) y)$. -/
theorem hasDerivAt_rescaledProfile_time {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t y ξ' : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, ξ t * y)) (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s ↦ rescaledProfile u ξ s y)
      (deriv (fun s ↦ u s (ξ t * y)) t + ξ' * y * deriv (u t) (ξ t * y)) t := by
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ U (t, ξ t * y)
  have hU : HasFDerivAt U L (t, ξ t * y) := hu.hasFDerivAt
  have h_ut : HasDerivAt (fun s ↦ u s (ξ t * y)) (L (1, 0)) t := by
    simpa [Function.comp_def, U] using
      hU.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (ξ t * y)))
  have h_ux : HasDerivAt (u t) (L (0, 1)) (ξ t * y) := by
    simpa [Function.comp_def, U] using
      hU.comp_hasDerivAt (ξ t * y)
        ((hasDerivAt_const (ξ t * y) t).prodMk (hasDerivAt_id (ξ t * y)))
  have h_comp : HasDerivAt (fun s ↦ u s (ξ s * y)) (L (1, ξ' * y)) t := by
    simpa [Function.comp_def, U] using
      hU.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hξ.mul_const y))
  have hL_split : (1, ξ' * y) = ((1 : ℝ), (0 : ℝ)) + (ξ' * y) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [funext fun s ↦ rescaledProfile_def u ξ s y]
  refine h_comp.congr_deriv ?_
  rw [hL_split, L.map_add, L.map_smul, smul_eq_mul, h_ut.deriv, h_ux.deriv]

/-- Temporal `deriv` formula for `rescaledProfile` under joint Fréchet differentiability of $u$ at
$(t, \xi(t) y)$ and differentiability of $\xi$ at $t$. -/
theorem deriv_rescaledProfile_time {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t y : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, ξ t * y))
    (hξ : HasDerivAt ξ (deriv ξ t) t) :
    deriv (fun s ↦ rescaledProfile u ξ s y) t =
      deriv (fun s ↦ u s (ξ t * y)) t + deriv ξ t * y * deriv (u t) (ξ t * y) :=
  (hasDerivAt_rescaledProfile_time hu hξ).deriv

/-- Equivalence between $u_t = -u_x + u_{xx}$ at $(t, \xi(t) y)$ and
$w_t = \xi(t)^{-1} (\xi'(t) y - 1) w_y + \xi(t)^{-2} w_{yy}$ when $\xi(t) > 0$. -/
theorem rescaled_pde_neg_iff {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t y : ℝ}
    (hξ_pos : 0 < ξ t) (hu : DifferentiableAt ℝ (Function.uncurry u) (t, ξ t * y))
    (hξ : HasDerivAt ξ (deriv ξ t) t) :
    deriv (fun s ↦ u s (ξ t * y)) t =
        -deriv (u t) (ξ t * y) + deriv (deriv (u t)) (ξ t * y) ↔
      deriv (fun s ↦ rescaledProfile u ξ s y) t =
        (ξ t)⁻¹ * (deriv ξ t * y - 1) * deriv (rescaledProfile u ξ t) y +
          (ξ t ^ 2)⁻¹ * deriv (deriv (rescaledProfile u ξ t)) y := by
  rw [deriv_rescaledProfile_time hu hξ, deriv_rescaledProfile, deriv_deriv_rescaledProfile]
  have hne : ξ t ≠ 0 := hξ_pos.ne'
  have hrhs : (ξ t)⁻¹ * (deriv ξ t * y - 1) * (ξ t * deriv (u t) (ξ t * y)) +
      (ξ t ^ 2)⁻¹ * (ξ t ^ 2 * deriv (deriv (u t)) (ξ t * y)) =
        deriv ξ t * y * deriv (u t) (ξ t * y) - deriv (u t) (ξ t * y) +
          deriv (deriv (u t)) (ξ t * y) := by field_simp [hne]
  rw [hrhs]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between $u_t = u_x + u_{xx}$ at $(t, \xi(t) y)$ and
$w_t = \xi(t)^{-1} (\xi'(t) y + 1) w_y + \xi(t)^{-2} w_{yy}$ when $\xi(t) > 0$. -/
theorem rescaled_pde_pos_iff {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t y : ℝ}
    (hξ_pos : 0 < ξ t) (hu : DifferentiableAt ℝ (Function.uncurry u) (t, ξ t * y))
    (hξ : HasDerivAt ξ (deriv ξ t) t) :
    deriv (fun s ↦ u s (ξ t * y)) t =
        deriv (u t) (ξ t * y) + deriv (deriv (u t)) (ξ t * y) ↔
      deriv (fun s ↦ rescaledProfile u ξ s y) t =
        (ξ t)⁻¹ * (deriv ξ t * y + 1) * deriv (rescaledProfile u ξ t) y +
          (ξ t ^ 2)⁻¹ * deriv (deriv (rescaledProfile u ξ t)) y := by
  rw [deriv_rescaledProfile_time hu hξ, deriv_rescaledProfile, deriv_deriv_rescaledProfile]
  have hne : ξ t ≠ 0 := hξ_pos.ne'
  have hrhs : (ξ t)⁻¹ * (deriv ξ t * y + 1) * (ξ t * deriv (u t) (ξ t * y)) +
      (ξ t ^ 2)⁻¹ * (ξ t ^ 2 * deriv (deriv (u t)) (ξ t * y)) =
        deriv ξ t * y * deriv (u t) (ξ t * y) + deriv (u t) (ξ t * y) +
          deriv (deriv (u t)) (ξ t * y) := by field_simp [hne]
  rw [hrhs]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between `modularBurgersResidual u t (ξ t * y) = 0` and the negative-branch
rescaled PDE $w_t = \xi(t)^{-1} (\xi'(t) y - 1) w_y + \xi(t)^{-2} w_{yy}$ when $\xi(t) > 0$
and $w(t, \cdot) < 0$ near $y$. -/
theorem modularBurgersResidual_rescaled_neg_iff {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t y : ℝ}
    (hξ_pos : 0 < ξ t) (hu : DifferentiableAt ℝ (Function.uncurry u) (t, ξ t * y))
    (hξ : HasDerivAt ξ (deriv ξ t) t)
    (hneg : ∀ᶠ z in 𝓝 y, rescaledProfile u ξ t z < 0) :
    modularBurgersResidual u t (ξ t * y) = 0 ↔
      deriv (fun s ↦ rescaledProfile u ξ s y) t =
        (ξ t)⁻¹ * (deriv ξ t * y - 1) * deriv (rescaledProfile u ξ t) y +
          (ξ t ^ 2)⁻¹ * deriv (deriv (rescaledProfile u ξ t)) y := by
  have htend : Tendsto (fun x : ℝ ↦ (ξ t)⁻¹ * x) (𝓝 (ξ t * y)) (𝓝 y) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (ξ t)⁻¹ * x) (ξ t * y) := by fun_prop
    simpa [inv_mul_cancel_left₀ hξ_pos.ne'] using hcont.tendsto
  have hneg_u : ∀ᶠ x in 𝓝 (ξ t * y), u t x < 0 := by
    filter_upwards [htend.eventually hneg] with x hx
    simpa [rescaledProfile_apply, mul_inv_cancel_left₀ hξ_pos.ne'] using hx
  exact (modularBurgersResidual_eq_zero_iff_of_eventually_neg hneg_u).trans
    (rescaled_pde_neg_iff hξ_pos hu hξ)

/-- Equivalence between `modularBurgersResidual u t (ξ t * y) = 0` and the positive-branch
rescaled PDE $w_t = \xi(t)^{-1} (\xi'(t) y + 1) w_y + \xi(t)^{-2} w_{yy}$ when $\xi(t) > 0$
and $w(t, \cdot) > 0$ near $y$. -/
theorem modularBurgersResidual_rescaled_pos_iff {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t y : ℝ}
    (hξ_pos : 0 < ξ t) (hu : DifferentiableAt ℝ (Function.uncurry u) (t, ξ t * y))
    (hξ : HasDerivAt ξ (deriv ξ t) t)
    (hpos : ∀ᶠ z in 𝓝 y, 0 < rescaledProfile u ξ t z) :
    modularBurgersResidual u t (ξ t * y) = 0 ↔
      deriv (fun s ↦ rescaledProfile u ξ s y) t =
        (ξ t)⁻¹ * (deriv ξ t * y + 1) * deriv (rescaledProfile u ξ t) y +
          (ξ t ^ 2)⁻¹ * deriv (deriv (rescaledProfile u ξ t)) y := by
  have htend : Tendsto (fun x : ℝ ↦ (ξ t)⁻¹ * x) (𝓝 (ξ t * y)) (𝓝 y) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (ξ t)⁻¹ * x) (ξ t * y) := by fun_prop
    simpa [inv_mul_cancel_left₀ hξ_pos.ne'] using hcont.tendsto
  have hpos_u : ∀ᶠ x in 𝓝 (ξ t * y), 0 < u t x := by
    filter_upwards [htend.eventually hpos] with x hx
    simpa [rescaledProfile_apply, mul_inv_cancel_left₀ hξ_pos.ne'] using hx
  exact (modularBurgersResidual_eq_zero_iff_of_eventually_pos hpos_u).trans
    (rescaled_pde_pos_iff hξ_pos hu hξ)

/-- Far-field boundary condition equivalence: for $\xi(t) > 0$, $w(t, y) \to 1$ as $y \to +\infty$
if and only if $u(t, x) \to 1$ as $x \to +\infty$. -/
theorem tendsto_rescaledProfile_atTop_iff {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t : ℝ} (hξ : 0 < ξ t) :
    Tendsto (rescaledProfile u ξ t) atTop (𝓝 1) ↔ Tendsto (u t) atTop (𝓝 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (h.comp (tendsto_id.const_mul_atTop' hξ)).congr fun y ↦ (rescaledProfile_def u ξ t y).symm⟩
  refine (h.comp (tendsto_id.const_mul_atTop' (inv_pos.mpr hξ))).congr fun x ↦ ?_
  simp [Function.comp_apply, mul_inv_cancel_left₀ hξ.ne']

/-- Right-hand second-derivative limit across $y = 1$ under $y = x / \xi(t)$ for $\xi(t) > 0$. -/
theorem tendsto_deriv_deriv_rescaledProfile_nhdsGT_one {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    {t uxxPos : ℝ} (hξ : 0 < ξ t)
    (hPos : Tendsto (deriv (deriv (u t))) (𝓝[>] (ξ t)) (𝓝 uxxPos)) :
    Tendsto (deriv (deriv (rescaledProfile u ξ t))) (𝓝[>] 1) (𝓝 (ξ t ^ 2 * uxxPos)) := by
  have hcont : Continuous fun y : ℝ ↦ ξ t * y := by fun_prop
  have hmul : Tendsto (fun y : ℝ ↦ ξ t * y) (𝓝[>] 1) (𝓝[>] (ξ t)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [mul_one] using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    simpa using mul_lt_mul_of_pos_left hy hξ
  exact ((hPos.comp hmul).const_mul (ξ t ^ 2)).congr
    fun y ↦ (deriv_deriv_rescaledProfile u ξ t y).symm

/-- Left-hand second-derivative limit across $y = 1$ under $y = x / \xi(t)$ for $\xi(t) > 0$. -/
theorem tendsto_deriv_deriv_rescaledProfile_nhdsLT_one {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    {t uxxNeg : ℝ} (hξ : 0 < ξ t)
    (hNeg : Tendsto (deriv (deriv (u t))) (𝓝[<] (ξ t)) (𝓝 uxxNeg)) :
    Tendsto (deriv (deriv (rescaledProfile u ξ t))) (𝓝[<] 1) (𝓝 (ξ t ^ 2 * uxxNeg)) := by
  have hcont : Continuous fun y : ℝ ↦ ξ t * y := by fun_prop
  have hmul : Tendsto (fun y : ℝ ↦ ξ t * y) (𝓝[<] 1) (𝓝[<] (ξ t)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [mul_one] using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1)
    simpa using mul_lt_mul_of_pos_left hy hξ
  exact ((hNeg.comp hmul).const_mul (ξ t ^ 2)).congr
    fun y ↦ (deriv_deriv_rescaledProfile u ξ t y).symm

/-- Transformation of the one-sided second-derivative limits and both interface velocity formulas
under $y = x / \xi(t)$ when $\xi(t) > 0$ and $w_y(t, 1) > 0$. -/
theorem rescaled_interface_ode {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t uxxPos uxxNeg : ℝ}
    (hξ : 0 < ξ t) (hwy : 0 < deriv (rescaledProfile u ξ t) 1)
    (hPos : Tendsto (deriv (deriv (u t))) (𝓝[>] (ξ t)) (𝓝 uxxPos))
    (hNeg : Tendsto (deriv (deriv (u t))) (𝓝[<] (ξ t)) (𝓝 uxxNeg)) :
    0 < deriv (u t) (ξ t) ∧
      Tendsto (deriv (deriv (rescaledProfile u ξ t))) (𝓝[>] 1) (𝓝 (ξ t ^ 2 * uxxPos)) ∧
      Tendsto (deriv (deriv (rescaledProfile u ξ t))) (𝓝[<] 1) (𝓝 (ξ t ^ 2 * uxxNeg)) ∧
      -1 - uxxPos / deriv (u t) (ξ t) =
        -1 - (ξ t ^ 2 * uxxPos) / (ξ t * deriv (rescaledProfile u ξ t) 1) ∧
      1 - uxxNeg / deriv (u t) (ξ t) =
        1 - (ξ t ^ 2 * uxxNeg) / (ξ t * deriv (rescaledProfile u ξ t) 1) := by
  have hwy_eq : deriv (rescaledProfile u ξ t) 1 = ξ t * deriv (u t) (ξ t) := by
    simpa using deriv_rescaledProfile u ξ t 1
  have hux_pos : 0 < deriv (u t) (ξ t) := pos_of_mul_pos_right (hwy_eq ▸ hwy) hξ.le
  refine ⟨hux_pos, tendsto_deriv_deriv_rescaledProfile_nhdsGT_one hξ hPos,
    tendsto_deriv_deriv_rescaledProfile_nhdsLT_one hξ hNeg, ?_, ?_⟩ <;>
    · rw [hwy_eq]; field_simp [hξ.ne', hux_pos.ne']

/-- Moving-interface ODE `\eqref{dynamics-interface-new}` in rescaled coordinates: when
$\xi(t_0) > 0$, $u(t, \xi(t)) = 0$ near $t_0$, $w(t_0, \cdot)$ changes sign from negative on
$(1 - \delta, 1)$ to positive on $(1, 1 + \delta)$ with $w_y(t_0, 1) > 0$, and $u$ solves the
modular Burgers' equation on both sides of $\xi(t_0)$, then
$\xi'(t_0) = -1 - w_{yy}(t_0, 1+0) / (\xi(t_0) w_y(t_0, 1)) =
1 - w_{yy}(t_0, 1-0) / (\xi(t_0) w_y(t_0, 1))$. -/
theorem rescaled_interface_deriv_eq_of_odd_bvp {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    {t₀ ξ' wyyPos wyyNeg : ℝ}
    (hξ_pos : 0 < ξ t₀)
    (hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t₀, ξ t₀))
    (hξ : HasDerivAt ξ ξ' t₀)
    (hzero : ∀ᶠ t in 𝓝 t₀, u t (ξ t) = 0)
    (hwy_cont : ContinuousAt (deriv (rescaledProfile u ξ t₀)) 1)
    (hut_cont : ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) t₀) (ξ t₀))
    (hwy_pos : Tendsto (deriv (deriv (rescaledProfile u ξ t₀))) (𝓝[>] 1) (𝓝 wyyPos))
    (hwy_neg : Tendsto (deriv (deriv (rescaledProfile u ξ t₀))) (𝓝[<] 1) (𝓝 wyyNeg))
    (hsign_neg : ∀ᶠ y in 𝓝[<] 1, rescaledProfile u ξ t₀ y < 0)
    (hsign_pos : ∀ᶠ y in 𝓝[>] 1, 0 < rescaledProfile u ξ t₀ y)
    (hpde_neg : ∀ᶠ x in 𝓝[<] (ξ t₀), modularBurgersResidual u t₀ x = 0)
    (hpde_pos : ∀ᶠ x in 𝓝[>] (ξ t₀), modularBurgersResidual u t₀ x = 0)
    (hslope_pos : 0 < deriv (rescaledProfile u ξ t₀) 1) :
    ξ' = -1 - wyyPos / (ξ t₀ * deriv (rescaledProfile u ξ t₀) 1) ∧
      ξ' = 1 - wyyNeg / (ξ t₀ * deriv (rescaledProfile u ξ t₀) 1) := by
  have hξ_ne : ξ t₀ ≠ 0 := hξ_pos.ne'
  have hinv_pos : 0 < (ξ t₀)⁻¹ := inv_pos.mpr hξ_pos
  have hcont : Continuous fun x : ℝ ↦ (ξ t₀)⁻¹ * x := by fun_prop
  have hcomp_cont : ContinuousAt (fun x ↦ deriv (rescaledProfile u ξ t₀) ((ξ t₀)⁻¹ * x)) (ξ t₀) :=
    hwy_cont.comp_of_eq hcont.continuousAt (inv_mul_cancel₀ hξ_ne)
  have hux_fn : deriv (u t₀) = fun x ↦ (ξ t₀)⁻¹ * deriv (rescaledProfile u ξ t₀) ((ξ t₀)⁻¹ * x) :=
    funext fun x ↦ by
      rw [deriv_rescaledProfile, mul_inv_cancel_left₀ hξ_ne, inv_mul_cancel_left₀ hξ_ne]
  have hux_cont : ContinuousAt (deriv (u t₀)) (ξ t₀) := by
    rw [hux_fn]
    exact continuousAt_const.mul hcomp_cont
  have hmul_gt : Tendsto (fun x : ℝ ↦ (ξ t₀)⁻¹ * x) (𝓝[>] (ξ t₀)) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [inv_mul_cancel₀ hξ_ne] using
        (hcont.tendsto (ξ t₀)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : ξ t₀ < x)
    have hlt := mul_lt_mul_of_pos_left hx hinv_pos
    rwa [inv_mul_cancel₀ hξ_ne] at hlt
  have hmul_lt : Tendsto (fun x : ℝ ↦ (ξ t₀)⁻¹ * x) (𝓝[<] (ξ t₀)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [inv_mul_cancel₀ hξ_ne] using
        (hcont.tendsto (ξ t₀)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < ξ t₀)
    have hlt := mul_lt_mul_of_pos_left hx hinv_pos
    rwa [inv_mul_cancel₀ hξ_ne] at hlt
  have huxx_fn : ∀ x, (ξ t₀ ^ 2)⁻¹ * deriv (deriv (rescaledProfile u ξ t₀)) ((ξ t₀)⁻¹ * x) =
      deriv (deriv (u t₀)) x := fun x ↦ by
    rw [deriv_deriv_rescaledProfile, mul_inv_cancel_left₀ hξ_ne,
      inv_mul_cancel_left₀ (pow_ne_zero 2 hξ_ne)]
  have huxx_pos : Tendsto (deriv (deriv (u t₀))) (𝓝[>] (ξ t₀)) (𝓝 ((ξ t₀ ^ 2)⁻¹ * wyyPos)) :=
    ((hwy_pos.comp hmul_gt).const_mul (ξ t₀ ^ 2)⁻¹).congr huxx_fn
  have huxx_neg : Tendsto (deriv (deriv (u t₀))) (𝓝[<] (ξ t₀)) (𝓝 ((ξ t₀ ^ 2)⁻¹ * wyyNeg)) :=
    ((hwy_neg.comp hmul_lt).const_mul (ξ t₀ ^ 2)⁻¹).congr huxx_fn
  have hsign_neg_x : ∀ᶠ x in 𝓝[<] (ξ t₀), u t₀ x < 0 := by
    filter_upwards [hmul_lt.eventually hsign_neg] with x hx
    simpa [rescaledProfile_apply, mul_inv_cancel_left₀ hξ_ne] using hx
  have hsign_pos_x : ∀ᶠ x in 𝓝[>] (ξ t₀), 0 < u t₀ x := by
    filter_upwards [hmul_gt.eventually hsign_pos] with x hx
    simpa [rescaledProfile_apply, mul_inv_cancel_left₀ hξ_ne] using hx
  have hwy_eq : deriv (rescaledProfile u ξ t₀) 1 = ξ t₀ * deriv (u t₀) (ξ t₀) := by
    simpa using deriv_rescaledProfile u ξ t₀ 1
  have hslope_pos_x : 0 < deriv (u t₀) (ξ t₀) :=
    pos_of_mul_pos_right (hwy_eq ▸ hslope_pos) hξ_pos.le
  obtain ⟨h1, h2⟩ := interface_deriv_eq_of_odd_bvp hu_diff hξ hzero hux_cont hut_cont huxx_pos
    huxx_neg hsign_neg_x hsign_pos_x hpde_neg hpde_pos hslope_pos_x
  refine ⟨?_, ?_⟩
  · rw [h1, hwy_eq]
    field_simp [hξ_ne, hslope_pos_x.ne']
  · rw [h2, hwy_eq]
    field_simp [hξ_ne, hslope_pos_x.ne']

/-- Rescaled compact-region mass $\mathcal{M}(t) = \xi(t) \int_0^1 w(t, y)\,dy$. -/
def rescaledCompactMass (w : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ξ t * ∫ y in (0 : ℝ)..1, w t y

theorem rescaledCompactMass_def (w : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t : ℝ) :
    rescaledCompactMass w ξ t = ξ t * ∫ y in (0 : ℝ)..1, w t y := by rfl

@[simp, grind =]
theorem rescaledCompactMass_apply (w : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t : ℝ) :
    rescaledCompactMass w ξ t = ξ t * ∫ y in (0 : ℝ)..1, w t y := by rfl

/-- Rescaled compact-region energy $\mathcal{E}(t) = \xi(t) \int_0^1 w(t, y)^2\,dy$. -/
def rescaledCompactEnergy (w : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ξ t * ∫ y in (0 : ℝ)..1, w t y ^ 2

theorem rescaledCompactEnergy_def (w : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t : ℝ) :
    rescaledCompactEnergy w ξ t = ξ t * ∫ y in (0 : ℝ)..1, w t y ^ 2 := by rfl

@[simp, grind =]
theorem rescaledCompactEnergy_apply (w : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (t : ℝ) :
    rescaledCompactEnergy w ξ t = ξ t * ∫ y in (0 : ℝ)..1, w t y ^ 2 := by rfl

/-- Change-of-variables identity $\mathcal{M}(t) = \int_0^{\xi(t)} u(t, x)\,dx$ for $\xi(t) > 0$. -/
theorem rescaledCompactMass_rescaledProfile {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t : ℝ} (hξ : 0 < ξ t) :
    rescaledCompactMass (rescaledProfile u ξ) ξ t = ∫ x in (0 : ℝ)..(ξ t), u t x := by
  rw [rescaledCompactMass_def]
  simp only [rescaledProfile_apply]
  rw [intervalIntegral.integral_comp_mul_left (f := u t) hξ.ne']
  simp [mul_inv_cancel_left₀ hξ.ne']

/-- Equivalence between `rescaledCompactMass (rescaledProfile u ξ) ξ t` and
`compactIntervalMass u (fun _ ↦ 0) ξ t` when $\xi(t) > 0$. -/
theorem rescaledCompactMass_rescaledProfile_eq_compactIntervalMass
    {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t : ℝ} (hξ : 0 < ξ t) :
    rescaledCompactMass (rescaledProfile u ξ) ξ t = compactIntervalMass u (fun _ ↦ 0) ξ t := by
  rw [rescaledCompactMass_rescaledProfile hξ, compactIntervalMass_apply]

/-- Change-of-variables identity $\mathcal{E}(t) = \int_0^{\xi(t)} u(t, x)^2\,dx$ for
$\xi(t) > 0$. -/
theorem rescaledCompactEnergy_rescaledProfile {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t : ℝ} (hξ : 0 < ξ t) :
    rescaledCompactEnergy (rescaledProfile u ξ) ξ t = ∫ x in (0 : ℝ)..(ξ t), u t x ^ 2 := by
  rw [rescaledCompactEnergy_def]
  have hint :=
    intervalIntegral.integral_comp_mul_left (f := fun x ↦ u t x ^ 2) (a := (0 : ℝ)) (b := 1) hξ.ne'
  simp only [rescaledProfile_apply, hint, mul_zero, mul_one, smul_eq_mul,
    mul_inv_cancel_left₀ hξ.ne']

/-- Equivalence between `rescaledCompactEnergy (rescaledProfile u ξ) ξ t` and
`compactIntervalEnergy u (fun _ ↦ 0) ξ t` when $\xi(t) > 0$. -/
theorem rescaledCompactEnergy_rescaledProfile_eq_compactIntervalEnergy
    {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t : ℝ} (hξ : 0 < ξ t) :
    rescaledCompactEnergy (rescaledProfile u ξ) ξ t =
      compactIntervalEnergy u (fun _ ↦ 0) ξ t := by
  rw [rescaledCompactEnergy_rescaledProfile hξ, compactIntervalEnergy_apply]

/-! ### Central-difference ghost-point coupling and discrete interface formulas -/

/-- Right ghost value $v_{N+1} = (2 u_{N+1} - h \xi u_{N-1}) / (2 - h \xi)$ at $y_{N+1} = 1 + h$. -/
def ghostRight (h ξ uNext uPrev : ℝ) : ℝ := (2 * uNext - h * ξ * uPrev) / (2 - h * ξ)

theorem ghostRight_def (h ξ uNext uPrev : ℝ) :
    ghostRight h ξ uNext uPrev = (2 * uNext - h * ξ * uPrev) / (2 - h * ξ) := by rfl

@[simp, grind =]
theorem ghostRight_apply (h ξ uNext uPrev : ℝ) :
    ghostRight h ξ uNext uPrev = (2 * uNext - h * ξ * uPrev) / (2 - h * ξ) := by rfl

/-- Left ghost value $v_{N-1} = (2 u_{N-1} - h \xi u_{N+1}) / (2 - h \xi)$ at $y_{N-1} = 1 - h$. -/
def ghostLeft (h ξ uNext uPrev : ℝ) : ℝ := (2 * uPrev - h * ξ * uNext) / (2 - h * ξ)

theorem ghostLeft_def (h ξ uNext uPrev : ℝ) :
    ghostLeft h ξ uNext uPrev = (2 * uPrev - h * ξ * uNext) / (2 - h * ξ) := by rfl

@[simp, grind =]
theorem ghostLeft_apply (h ξ uNext uPrev : ℝ) :
    ghostLeft h ξ uNext uPrev = (2 * uPrev - h * ξ * uNext) / (2 - h * ξ) := by rfl

/-- Existence and uniqueness of the central-difference ghost-point linear system across $y = 1$
whenever $h \ne 0$ and $h \xi \ne 2$. -/
theorem ghost_point_system_iff {h ξ uNext uPrev vPlus vMinus : ℝ}
    (hh : h ≠ 0) (hξ : h * ξ ≠ 2) :
    (vPlus - uPrev) / (2 * h) = (uNext - vMinus) / (2 * h) ∧
        (uNext + vMinus) / h ^ 2 - (vPlus + uPrev) / h ^ 2 =
          -2 * ξ * ((vPlus - uPrev) / (2 * h)) ↔
      vPlus = ghostRight h ξ uNext uPrev ∧ vMinus = ghostLeft h ξ uNext uPrev := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hden : 2 - h * ξ ≠ 0 := sub_ne_zero.mpr hξ.symm
  rw [ghostRight_def, ghostLeft_def]
  constructor
  · rintro ⟨heq1, heq2⟩
    have hsum : vPlus - uPrev = uNext - vMinus := (div_left_inj₀ h2h).mp heq1
    have hvMinus_expr : vMinus = uNext + uPrev - vPlus := by linarith
    have heq2_clear : ((uNext + vMinus) - (vPlus + uPrev)) = -h * ξ * (vPlus - uPrev) := by
      have hmul := congrArg (· * h ^ 2) heq2
      field_simp [hh, h2h, hh2] at hmul
      linarith
    have hvPlus : vPlus = (2 * uNext - h * ξ * uPrev) / (2 - h * ξ) :=
      (eq_div_iff hden).mpr (by rw [hvMinus_expr] at heq2_clear; linarith)
    refine ⟨hvPlus, ?_⟩
    rw [hvMinus_expr, hvPlus]; field_simp [hden]; ring
  · rintro ⟨rfl, rfl⟩
    exact ⟨by field_simp [h2h, hden]; ring, by field_simp [hh, h2h, hh2, hden]; ring⟩

/-- Existence and uniqueness of the ghost-point linear system for $0 < h$ and $h \xi < 2$. -/
theorem ghost_point_system_iff_of_lt_two {h ξ uNext uPrev vPlus vMinus : ℝ}
    (hh : 0 < h) (hξ : h * ξ < 2) :
    (vPlus - uPrev) / (2 * h) = (uNext - vMinus) / (2 * h) ∧
        (uNext + vMinus) / h ^ 2 - (vPlus + uPrev) / h ^ 2 =
          -2 * ξ * ((vPlus - uPrev) / (2 * h)) ↔
      vPlus = ghostRight h ξ uNext uPrev ∧ vMinus = ghostLeft h ξ uNext uPrev :=
  ghost_point_system_iff hh.ne' hξ.ne

/-- Central-difference Neumann boundary condition at $y_M = L$:
$(u_{M+1} - u_{M-1}) / (2 h) = 0$ holds if and only if $u_{M+1} = u_{M-1}$ when $h \neq 0$. -/
theorem discreteNeumann_iff {h uNext uPrev : ℝ} (hh : h ≠ 0) :
    (uNext - uPrev) / (2 * h) = 0 ↔ uNext = uPrev := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  rw [div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun H ↦ H.resolve_right h2h, fun H ↦ Or.inl H⟩

/-- Discrete interface velocity $-(2 - h \xi)(u_{N+1} + u_{N-1}) / (h \xi (u_{N+1} - u_{N-1}))$. -/
def discreteInterfaceVel (h ξ uNext uPrev : ℝ) : ℝ :=
  -((2 - h * ξ) * (uNext + uPrev)) / (h * ξ * (uNext - uPrev))

theorem discreteInterfaceVel_def (h ξ uNext uPrev : ℝ) :
    discreteInterfaceVel h ξ uNext uPrev =
      -((2 - h * ξ) * (uNext + uPrev)) / (h * ξ * (uNext - uPrev)) := by rfl

@[simp, grind =]
theorem discreteInterfaceVel_apply (h ξ uNext uPrev : ℝ) :
    discreteInterfaceVel h ξ uNext uPrev =
      -((2 - h * ξ) * (uNext + uPrev)) / (h * ξ * (uNext - uPrev)) := by rfl

/-- Discrete spatial slope $(u_{N+1} - u_{N-1}) / (h \xi (2 - h \xi))$ of $u_x(t, \xi(t))$. -/
def discreteInterfaceSlope (h ξ uNext uPrev : ℝ) : ℝ :=
  (uNext - uPrev) / (h * ξ * (2 - h * ξ))

theorem discreteInterfaceSlope_def (h ξ uNext uPrev : ℝ) :
    discreteInterfaceSlope h ξ uNext uPrev = (uNext - uPrev) / (h * ξ * (2 - h * ξ)) := by rfl

@[simp, grind =]
theorem discreteInterfaceSlope_apply (h ξ uNext uPrev : ℝ) :
    discreteInterfaceSlope h ξ uNext uPrev = (uNext - uPrev) / (h * ξ * (2 - h * ξ)) := by rfl

/-- Discrete left curvature $2 (u_{N+1} + u_{N-1} (1 - h \xi)) / (h^2 \xi^2 (2 - h \xi))$. -/
def discreteInterfaceCurvLeft (h ξ uNext uPrev : ℝ) : ℝ :=
  2 * (uNext + uPrev * (1 - h * ξ)) / (h ^ 2 * ξ ^ 2 * (2 - h * ξ))

theorem discreteInterfaceCurvLeft_def (h ξ uNext uPrev : ℝ) :
    discreteInterfaceCurvLeft h ξ uNext uPrev =
      2 * (uNext + uPrev * (1 - h * ξ)) / (h ^ 2 * ξ ^ 2 * (2 - h * ξ)) := by rfl

@[simp, grind =]
theorem discreteInterfaceCurvLeft_apply (h ξ uNext uPrev : ℝ) :
    discreteInterfaceCurvLeft h ξ uNext uPrev =
      2 * (uNext + uPrev * (1 - h * ξ)) / (h ^ 2 * ξ ^ 2 * (2 - h * ξ)) := by rfl

/-- Discrete right curvature $2 (u_{N-1} + u_{N+1} (1 - h \xi)) / (h^2 \xi^2 (2 - h \xi))$. -/
def discreteInterfaceCurvRight (h ξ uNext uPrev : ℝ) : ℝ :=
  2 * (uPrev + uNext * (1 - h * ξ)) / (h ^ 2 * ξ ^ 2 * (2 - h * ξ))

theorem discreteInterfaceCurvRight_def (h ξ uNext uPrev : ℝ) :
    discreteInterfaceCurvRight h ξ uNext uPrev =
      2 * (uPrev + uNext * (1 - h * ξ)) / (h ^ 2 * ξ ^ 2 * (2 - h * ξ)) := by rfl

@[simp, grind =]
theorem discreteInterfaceCurvRight_apply (h ξ uNext uPrev : ℝ) :
    discreteInterfaceCurvRight h ξ uNext uPrev =
      2 * (uPrev + uNext * (1 - h * ξ)) / (h ^ 2 * ξ ^ 2 * (2 - h * ξ)) := by rfl

/-- Central-difference slope from $v_{N+1}$ equals `discreteInterfaceSlope`. -/
theorem ghostRight_slope_eq_discreteInterfaceSlope {h ξ uNext uPrev : ℝ}
    (hh : 0 < h) (hξ : 0 < ξ) (hlt : h * ξ < 2) :
    (ghostRight h ξ uNext uPrev - uPrev) / (2 * h * ξ) =
      discreteInterfaceSlope h ξ uNext uPrev := by
  have hden : 2 - h * ξ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [ghostRight_def, discreteInterfaceSlope_def]; field_simp [hh.ne', hξ.ne', hden]; ring

/-- Central-difference slope from $v_{N-1}$ also equals `discreteInterfaceSlope`. -/
theorem ghostLeft_slope_eq_discreteInterfaceSlope {h ξ uNext uPrev : ℝ}
    (hh : 0 < h) (hξ : 0 < ξ) (hlt : h * ξ < 2) :
    (uNext - ghostLeft h ξ uNext uPrev) / (2 * h * ξ) =
      discreteInterfaceSlope h ξ uNext uPrev := by
  have hden : 2 - h * ξ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [ghostLeft_def, discreteInterfaceSlope_def]; field_simp [hh.ne', hξ.ne', hden]; ring

/-- Central-difference left second derivative from $v_{N+1}$ equals `discreteInterfaceCurvLeft`. -/
theorem ghostRight_curv_eq_discreteInterfaceCurvLeft {h ξ uNext uPrev : ℝ}
    (hh : 0 < h) (hξ : 0 < ξ) (hlt : h * ξ < 2) :
    (ghostRight h ξ uNext uPrev + uPrev) / (h ^ 2 * ξ ^ 2) =
      discreteInterfaceCurvLeft h ξ uNext uPrev := by
  have hden : 2 - h * ξ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [ghostRight_def, discreteInterfaceCurvLeft_def]; field_simp [hh.ne', hξ.ne', hden]; ring

/-- Central-difference right second derivative from $v_{N-1}$ equals
`discreteInterfaceCurvRight`. -/
theorem ghostLeft_curv_eq_discreteInterfaceCurvRight {h ξ uNext uPrev : ℝ}
    (hh : 0 < h) (hξ : 0 < ξ) (hlt : h * ξ < 2) :
    (uNext + ghostLeft h ξ uNext uPrev) / (h ^ 2 * ξ ^ 2) =
      discreteInterfaceCurvRight h ξ uNext uPrev := by
  have hden : 2 - h * ξ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [ghostLeft_def, discreteInterfaceCurvRight_def]; field_simp [hh.ne', hξ.ne', hden]; ring

/-- Consistency of the discrete one-sided curvatures with the interface jump condition:
`discreteInterfaceCurvRight - discreteInterfaceCurvLeft = -2 * discreteInterfaceSlope`. -/
theorem discreteInterfaceCurv_jump {h ξ uNext uPrev : ℝ}
    (hh : h ≠ 0) (hξ : ξ ≠ 0) (hden : 2 - h * ξ ≠ 0) :
    discreteInterfaceCurvRight h ξ uNext uPrev - discreteInterfaceCurvLeft h ξ uNext uPrev =
      -2 * discreteInterfaceSlope h ξ uNext uPrev := by
  rw [discreteInterfaceCurvRight_def, discreteInterfaceCurvLeft_def, discreteInterfaceSlope_def]
  field_simp [hh, hξ, hden]
  ring

/-- Substituting $v_{N-1}$ into the right-limit rescaled interface equation yields
`discreteInterfaceVel`. -/
theorem ghostLeft_interface_vel_eq_discreteInterfaceVel {h ξ uNext uPrev : ℝ}
    (hh : 0 < h) (hξ : 0 < ξ) (hlt : h * ξ < 2) (hu : uNext ≠ uPrev) :
    -1 - ((uNext + ghostLeft h ξ uNext uPrev) / h ^ 2) /
        (ξ * ((uNext - ghostLeft h ξ uNext uPrev) / (2 * h))) =
      discreteInterfaceVel h ξ uNext uPrev := by
  have hden : 2 - h * ξ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hsub : uNext - uPrev ≠ 0 := sub_ne_zero.mpr hu
  have hdiff : uNext - ghostLeft h ξ uNext uPrev = 2 * (uNext - uPrev) / (2 - h * ξ) := by
    rw [ghostLeft_def]; field_simp [hden]; ring
  have hsum : uNext + ghostLeft h ξ uNext uPrev =
      2 * (uNext * (1 - h * ξ) + uPrev) / (2 - h * ξ) := by
    rw [ghostLeft_def]; field_simp [hden]; ring
  rw [hdiff, hsum, discreteInterfaceVel_def]; field_simp [hh.ne', hξ.ne', hden, hsub]; ring

/-- Substituting $v_{N+1}$ into the left-limit rescaled interface equation also yields
`discreteInterfaceVel`. -/
theorem ghostRight_interface_vel_eq_discreteInterfaceVel {h ξ uNext uPrev : ℝ}
    (hh : 0 < h) (hξ : 0 < ξ) (hlt : h * ξ < 2) (hu : uNext ≠ uPrev) :
    1 - ((ghostRight h ξ uNext uPrev + uPrev) / h ^ 2) /
        (ξ * ((ghostRight h ξ uNext uPrev - uPrev) / (2 * h))) =
      discreteInterfaceVel h ξ uNext uPrev := by
  have hden : 2 - h * ξ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hsub : uNext - uPrev ≠ 0 := sub_ne_zero.mpr hu
  have hdiff : ghostRight h ξ uNext uPrev - uPrev = 2 * (uNext - uPrev) / (2 - h * ξ) := by
    rw [ghostRight_def]; field_simp [hden]; ring
  have hsum : ghostRight h ξ uNext uPrev + uPrev =
      2 * (uNext + uPrev * (1 - h * ξ)) / (2 - h * ξ) := by
    rw [ghostRight_def]; field_simp [hden]; ring
  rw [hdiff, hsum, discreteInterfaceVel_def]; field_simp [hh.ne', hξ.ne', hden, hsub]; ring

end Papers.arxiv_2205_06467
