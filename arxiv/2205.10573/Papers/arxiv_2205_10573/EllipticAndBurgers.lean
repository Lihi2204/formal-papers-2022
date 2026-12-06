module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Darcy Elliptic Equations and Viscous Burgers Flux Bridge

Formalization of the 1D and 2D smooth Darcy elliptic boundary-value benchmark problems and the
conservative flux-form viscous Burgers residual bridge from V. Fanaskov and I. Oseledets,
*Spectral Neural Operators* (`arXiv:2205.10573v2`) under standard Lean axioms:

1. **1D Darcy elliptic BVP**: smooth uniformly elliptic coefficient `darcyCoeff1D`
   (`1 < k(x) < 21`), exact classical solution `elliptic1DSol` of `-(k(x) u'(x))' = 1` on `[-1, 1]`
   with homogeneous Dirichlet boundary conditions `u(-1) = u(1) = 0`, flux derivative identity,
   instantiation on `darcyCoeff1D g`, and classical uniqueness `elliptic1D_unique`.
2. **2D separable Darcy elliptic operator**: 1D factor `darcyCoeff2DFactor` (`1 < k(x) < 7`),
   product diffusion coefficient `darcyCoeff2D` (`1 < a(x, y) < 49`), divergence-form operator
   `elliptic2DOp`, and classical Dirichlet energy identity and strict coercivity
   `elliptic2DOp_energy_coercive` on `[-1, 1]^2`.
3. **Viscous Burgers conservative flux bridge**: flux-form residual `burgersFluxResidual` and
   exact pointwise equivalence `burgersFluxResidual_eq_viscousBurgersResidual` with
   `TauCeti.PDE.viscousBurgersResidual`.

## Main declarations

* `darcyCoeff1D`, `darcyCoeff1D_def`, `darcyCoeff1D_apply`, `darcyCoeff1D_bounds`,
  `continuous_darcyCoeff1D`.
* `elliptic1DSol`, `elliptic1DSol_def`, `elliptic1DSol_apply`, `elliptic1DSol_neg_one`,
  `elliptic1DSol_one`, `hasDerivAt_elliptic1DSol`, `hasDerivAt_neg_mul_deriv_elliptic1DSol`,
  `hasDerivAt_neg_darcyCoeff1D_mul_deriv_elliptic1DSol`, `elliptic1D_unique`.
* `darcyCoeff2DFactor`, `darcyCoeff2DFactor_def`, `darcyCoeff2DFactor_apply`,
  `darcyCoeff2DFactor_bounds`, `darcyCoeff2D`, `darcyCoeff2D_def`, `darcyCoeff2D_apply`,
  `darcyCoeff2D_bounds`, `elliptic2DOp`, `elliptic2DOp_def`, `elliptic2DOp_apply`,
  `elliptic2DOp_energy_coercive`.
* `burgersFluxResidual`, `burgersFluxResidual_def`, `burgersFluxResidual_apply`,
  `burgersFluxResidual_eq_viscousBurgersResidual`.

## Source correspondence

* V. Fanaskov and I. Oseledets, *Spectral Neural Operators*, `arXiv:2205.10573v2`
  (`https://arxiv.org/abs/2205.10573`, CC0 1.0): Section 5 (Numerical examples), Section 5.1.3
  (Elliptic equation, Eqs. (7)–(8)), and Section 5.1.4 (1D viscous Burgers equation).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10573

open TauCeti.PDE MeasureTheory intervalIntegral
open scoped Topology

/-! ### Hyperbolic Tangent Bounds and Smoothness -/

private lemma abs_tanh_lt_one (z : ℝ) : |Real.tanh z| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos z),
    div_lt_one (Real.cosh_pos z)]
  have hsq : |Real.sinh z| ^ 2 < (Real.cosh z) ^ 2 := by
    rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq z]
  nlinarith [abs_nonneg (Real.sinh z), Real.cosh_pos z]

private lemma contDiff_tanh : ContDiff ℝ (⊤ : ℕ∞) Real.tanh := by
  rw [show Real.tanh = fun z : ℝ ↦ Real.sinh z / Real.cosh z from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun z ↦ (Real.cosh_pos z).ne'

/-! ### 1D Smooth Darcy Elliptic Boundary-Value Problem -/

/-- Smooth 1D Darcy diffusion coefficient `k(x) = 10 * (tanh(g(x)) + 1) + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def darcyCoeff1D (g : ℝ → ℝ) (x : ℝ) : ℝ := 10 * (Real.tanh (g x) + 1) + 1

/-- Definitional expansion of `darcyCoeff1D`. -/
theorem darcyCoeff1D_def (g : ℝ → ℝ) : darcyCoeff1D g = fun x ↦ 10 * (Real.tanh (g x) + 1) + 1 := by
  rfl

/-- Pointwise evaluation of `darcyCoeff1D`. -/
@[simp, grind =] theorem darcyCoeff1D_apply (g : ℝ → ℝ) (x : ℝ) :
    darcyCoeff1D g x = 10 * (Real.tanh (g x) + 1) + 1 := by rfl

/-- Strict uniform ellipticity and upper bound `1 < darcyCoeff1D g x < 21` for all `x : ℝ`. -/
theorem darcyCoeff1D_bounds (g : ℝ → ℝ) (x : ℝ) :
    1 < darcyCoeff1D g x ∧ darcyCoeff1D g x < 21 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (abs_tanh_lt_one (g x))
  rw [darcyCoeff1D_apply]; exact ⟨by linarith, by linarith⟩

/-- Continuity of `darcyCoeff1D g` whenever `g` is continuous. -/
theorem continuous_darcyCoeff1D {g : ℝ → ℝ} (hg : Continuous g) : Continuous (darcyCoeff1D g) :=
  (continuous_const.mul ((contDiff_tanh.continuous.comp hg).add continuous_const)).add
    continuous_const

/-- Exact classical solution of the 1D Dirichlet elliptic BVP `-(k(x) u'(x))' = 1`,
`u(-1) = u(1) = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def elliptic1DSol (k : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..x,
    ((∫ s in (-1 : ℝ)..1, s / k s) / (∫ s in (-1 : ℝ)..1, 1 / k s) - y) / k y

/-- Definitional expansion of `elliptic1DSol`. -/
theorem elliptic1DSol_def (k : ℝ → ℝ) : elliptic1DSol k = fun x ↦ ∫ y in (-1 : ℝ)..x,
    ((∫ s in (-1 : ℝ)..1, s / k s) / (∫ s in (-1 : ℝ)..1, 1 / k s) - y) / k y := by rfl

/-- Pointwise evaluation of `elliptic1DSol`. -/
@[simp, grind =] theorem elliptic1DSol_apply (k : ℝ → ℝ) (x : ℝ) : elliptic1DSol k x =
    ∫ y in (-1 : ℝ)..x,
      ((∫ s in (-1 : ℝ)..1, s / k s) / (∫ s in (-1 : ℝ)..1, 1 / k s) - y) / k y := by rfl

/-- Left homogeneous Dirichlet boundary value `elliptic1DSol k (-1) = 0`. -/
theorem elliptic1DSol_neg_one (k : ℝ → ℝ) : elliptic1DSol k (-1) = 0 := by
  rw [elliptic1DSol_apply, intervalIntegral.integral_same]

/-- Right homogeneous Dirichlet boundary value `elliptic1DSol k 1 = 0` for any continuous
strictly positive diffusion coefficient on `[-1, 1]`. -/
theorem elliptic1DSol_one {k : ℝ → ℝ} (hk_cont : Continuous k)
    (hk_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < k x) : elliptic1DSol k 1 = 0 := by
  let I₀ : ℝ := ∫ s in (-1 : ℝ)..1, 1 / k s; let I₁ : ℝ := ∫ s in (-1 : ℝ)..1, s / k s
  have hinv_cont : ContinuousOn (fun s ↦ 1 / k s) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.div hk_cont.continuousOn fun s hs ↦ (hk_pos s hs).ne'
  have hs_cont : ContinuousOn (fun s ↦ s / k s) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_id.div hk_cont.continuousOn fun s hs ↦ (hk_pos s hs).ne'
  have hI₀_pos : 0 < I₀ := intervalIntegral.integral_pos (by norm_num) hinv_cont
    (fun s hs ↦ div_nonneg zero_le_one (hk_pos s ⟨hs.1.le, hs.2⟩).le)
    ⟨0, by norm_num, div_pos zero_lt_one (hk_pos 0 (by norm_num))⟩
  rw [elliptic1DSol_apply]; change (∫ y in (-1 : ℝ)..1, (I₁ / I₀ - y) / k y) = 0
  rw [show (fun y : ℝ ↦ (I₁ / I₀ - y) / k y) = fun y : ℝ ↦ (I₁ / I₀) * (1 / k y) - y / k y from
      funext fun y ↦ by ring,
    intervalIntegral.integral_sub ((hinv_cont.const_mul (I₁ / I₀)).intervalIntegrable_of_Icc
      (by norm_num)) (hs_cont.intervalIntegrable_of_Icc (by norm_num)),
    intervalIntegral.integral_const_mul]
  change (I₁ / I₀) * I₀ - I₁ = 0; rw [div_mul_cancel₀ _ hI₀_pos.ne', sub_self]

/-- Pointwise flux identity for `elliptic1DSol k` at every `x ∈ [-1, 1]`. -/
theorem hasDerivAt_elliptic1DSol {k : ℝ → ℝ} (hk_cont : Continuous k)
    (hk_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < k x) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (elliptic1DSol k)
      (((∫ s in (-1 : ℝ)..1, s / k s) / (∫ s in (-1 : ℝ)..1, 1 / k s) - x) / k x) x := by
  let c : ℝ := (∫ s in (-1 : ℝ)..1, s / k s) / (∫ s in (-1 : ℝ)..1, 1 / k s)
  let F : ℝ → ℝ := fun y ↦ (c - y) / k y
  have hcontOn : ContinuousOn F (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).div hk_cont.continuousOn fun y hy ↦ (hk_pos y hy).ne'
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcontOn.mono (Set.uIcc_subset_Icc (by norm_num) hx)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter (isOpen_compl_singleton.preimage hk_cont)
      ((continuousOn_const.sub continuousOn_id).div hk_cont.continuousOn fun _ hy ↦ hy) x
      (hk_pos x hx).ne')
    ((continuousAt_const.sub continuousAt_id).div hk_cont.continuousAt (hk_pos x hx).ne')

/-- Classical satisfaction of `-(k(y) u'(y))' = 1` on `(-1, 1)` by `elliptic1DSol k`. -/
theorem hasDerivAt_neg_mul_deriv_elliptic1DSol {k : ℝ → ℝ} (hk_cont : Continuous k)
    (hk_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < k x) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y ↦ -(k y * deriv (elliptic1DSol k) y)) 1 x := by
  let c : ℝ := (∫ s in (-1 : ℝ)..1, s / k s) / (∫ s in (-1 : ℝ)..1, 1 / k s)
  have hev : (fun y ↦ -(k y * deriv (elliptic1DSol k) y)) =ᶠ[𝓝 x] fun y ↦ y - c := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    rw [(hasDerivAt_elliptic1DSol hk_cont hk_pos hyIcc).deriv,
      mul_div_cancel₀ _ (hk_pos y hyIcc).ne']; dsimp [c]; ring
  exact ((hasDerivAt_id x).sub_const c).congr_of_eventuallyEq hev

/-- Unconditional instantiation of the 1D Darcy elliptic BVP on `darcyCoeff1D g` for every
continuous profile `g : ℝ → ℝ`. -/
theorem hasDerivAt_neg_darcyCoeff1D_mul_deriv_elliptic1DSol {g : ℝ → ℝ} (hg : Continuous g) :
    elliptic1DSol (darcyCoeff1D g) (-1) = 0 ∧
      elliptic1DSol (darcyCoeff1D g) 1 = 0 ∧
      ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt
        (fun y ↦ -(darcyCoeff1D g y * deriv (elliptic1DSol (darcyCoeff1D g)) y)) 1 x := by
  have hk_cont : Continuous (darcyCoeff1D g) := continuous_darcyCoeff1D hg
  have hk_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < darcyCoeff1D g x := fun x _ ↦
    lt_trans zero_lt_one (darcyCoeff1D_bounds g x).1
  exact ⟨elliptic1DSol_neg_one _, elliptic1DSol_one hk_cont hk_pos,
    fun x hx ↦ hasDerivAt_neg_mul_deriv_elliptic1DSol hk_cont hk_pos hx⟩

/-- Classical uniqueness for the 1D Dirichlet elliptic BVP `-(k u')' = 1`, `u(-1) = u(1) = 0` on
`[-1, 1]`. -/
theorem elliptic1D_unique {k u v : ℝ → ℝ} (hk_pos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < k x)
    (hu_cont : ContinuousOn u (Set.Icc (-1 : ℝ) 1))
    (hv_cont : ContinuousOn v (Set.Icc (-1 : ℝ) 1))
    (hu_diff : DifferentiableOn ℝ u (Set.Ioo (-1 : ℝ) 1))
    (hv_diff : DifferentiableOn ℝ v (Set.Ioo (-1 : ℝ) 1))
    (hu_pde : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun y ↦ -(k y * deriv u y)) 1 x)
    (hv_pde : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun y ↦ -(k y * deriv v y)) 1 x)
    (hu_bc : u (-1) = 0 ∧ u 1 = 0) (hv_bc : v (-1) = 0 ∧ v 1 = 0) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, u x = v x := by
  let w : ℝ → ℝ := u - v; let J : ℝ → ℝ := fun y ↦ k y * (deriv u y - deriv v y)
  have hJ_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt J 0 x := fun x hx ↦ by
    have hsub := (hv_pde x hx).sub (hu_pde x hx); rw [sub_self] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp [J]; ring)
  have hJ_const : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, J x = J 0 := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun y hy ↦ (hJ_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hJ_deriv y hy).deriv) hx (by norm_num)
  have hw_cont : ContinuousOn w (Set.Icc (-1 : ℝ) 1) := hu_cont.sub hv_cont
  obtain ⟨ξ, hξ, hw'_zero⟩ := exists_deriv_eq_zero (by norm_num : (-1 : ℝ) < 1) hw_cont
    (by dsimp [w]; rw [hu_bc.1, hv_bc.1, hu_bc.2, hv_bc.2])
  have hJ0 : J 0 = 0 := by
    rw [← hJ_const ξ hξ]; dsimp [J]
    rw [← deriv_sub ((hu_diff ξ hξ).differentiableAt (isOpen_Ioo.mem_nhds hξ))
      ((hv_diff ξ hξ).differentiableAt (isOpen_Ioo.mem_nhds hξ))]
    change k ξ * deriv w ξ = 0; rw [hw'_zero, mul_zero]
  have hw'_all : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv w x = 0 := fun x hx ↦ by
    have hJx : k x * deriv w x = 0 := by
      change k x * deriv (u - v) x = 0
      rw [deriv_sub ((hu_diff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx))
        ((hv_diff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx))]
      exact (hJ_const x hx).trans hJ0
    exact (mul_eq_zero.mp hJx).resolve_left (hk_pos x hx).ne'
  intro x hx
  have hw_neg_one : w (-1) = 0 := by dsimp [w]; rw [hu_bc.1, hv_bc.1, sub_self]
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact sub_eq_zero.mp hw_neg_one
  · obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope w hgt
      (hw_cont.mono (Set.Icc_subset_Icc_right hx.2))
      ((hu_diff.sub hv_diff).mono (Set.Ioo_subset_Ioo_right hx.2))
    rw [hw'_all η ⟨hη.1, lt_of_lt_of_le hη.2 hx.2⟩, hw_neg_one, sub_zero,
      eq_comm, div_eq_zero_iff] at hslope
    exact sub_eq_zero.mp (hslope.resolve_right (sub_ne_zero.mpr hgt.ne'))

/-! ### 2D Separable Darcy Elliptic Operator and Energy Coercivity -/

/-- 1D factor `k(x) = 3 * (tanh(g(x)) + 1) + 1` of the separable 2D Darcy diffusion
coefficient. -/
@[nolint defsWithUnderscore]
noncomputable def darcyCoeff2DFactor (g : ℝ → ℝ) (x : ℝ) : ℝ := 3 * (Real.tanh (g x) + 1) + 1

/-- Definitional expansion of `darcyCoeff2DFactor`. -/
theorem darcyCoeff2DFactor_def (g : ℝ → ℝ) :
    darcyCoeff2DFactor g = fun x ↦ 3 * (Real.tanh (g x) + 1) + 1 := by rfl

/-- Pointwise evaluation of `darcyCoeff2DFactor`. -/
@[simp, grind =] theorem darcyCoeff2DFactor_apply (g : ℝ → ℝ) (x : ℝ) :
    darcyCoeff2DFactor g x = 3 * (Real.tanh (g x) + 1) + 1 := by rfl

/-- Strict uniform bounds `1 < darcyCoeff2DFactor g x < 7` for all `x : ℝ`. -/
theorem darcyCoeff2DFactor_bounds (g : ℝ → ℝ) (x : ℝ) :
    1 < darcyCoeff2DFactor g x ∧ darcyCoeff2DFactor g x < 7 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (abs_tanh_lt_one (g x))
  rw [darcyCoeff2DFactor_apply]; exact ⟨by linarith, by linarith⟩

/-- Separable 2D Darcy diffusion coefficient
`a(x, y) = darcyCoeff2DFactor g₁ x * darcyCoeff2DFactor g₂ y`. -/
@[nolint defsWithUnderscore]
noncomputable def darcyCoeff2D (g₁ g₂ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  darcyCoeff2DFactor g₁ x * darcyCoeff2DFactor g₂ y

/-- Definitional expansion of `darcyCoeff2D`. -/
theorem darcyCoeff2D_def (g₁ g₂ : ℝ → ℝ) :
    darcyCoeff2D g₁ g₂ = fun x y ↦ darcyCoeff2DFactor g₁ x * darcyCoeff2DFactor g₂ y := by rfl

/-- Pointwise evaluation of `darcyCoeff2D`. -/
@[simp, grind =] theorem darcyCoeff2D_apply (g₁ g₂ : ℝ → ℝ) (x y : ℝ) :
    darcyCoeff2D g₁ g₂ x y = darcyCoeff2DFactor g₁ x * darcyCoeff2DFactor g₂ y := by rfl

/-- Strict uniform ellipticity and upper bound `1 < darcyCoeff2D g₁ g₂ x y < 49` on `ℝ²`. -/
theorem darcyCoeff2D_bounds (g₁ g₂ : ℝ → ℝ) (x y : ℝ) :
    1 < darcyCoeff2D g₁ g₂ x y ∧ darcyCoeff2D g₁ g₂ x y < 49 := by
  obtain ⟨hl1, hu1⟩ := darcyCoeff2DFactor_bounds g₁ x
  obtain ⟨hl2, hu2⟩ := darcyCoeff2DFactor_bounds g₂ y
  rw [darcyCoeff2D_apply]; exact ⟨by nlinarith, by nlinarith⟩

/-- 2D divergence-form elliptic operator
`L_a u(x, y) = -∂_x(a(x, y) ∂_x u(x, y)) - ∂_y(a(x, y) ∂_y u(x, y))`. -/
@[nolint defsWithUnderscore]
noncomputable def elliptic2DOp (a u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -deriv (fun s ↦ a s y * deriv (fun τ ↦ u τ y) s) x -
    deriv (fun s ↦ a x s * deriv (fun τ ↦ u x τ) s) y

/-- Definitional expansion of `elliptic2DOp`. -/
theorem elliptic2DOp_def (a u : ℝ → ℝ → ℝ) : elliptic2DOp a u = fun x y ↦
    -deriv (fun s ↦ a s y * deriv (fun τ ↦ u τ y) s) x -
      deriv (fun s ↦ a x s * deriv (fun τ ↦ u x τ) s) y := by rfl

/-- Pointwise evaluation of `elliptic2DOp`. -/
@[simp, grind =] theorem elliptic2DOp_apply (a u : ℝ → ℝ → ℝ) (x y : ℝ) :
    elliptic2DOp a u x y = -deriv (fun s ↦ a s y * deriv (fun τ ↦ u τ y) s) x -
      deriv (fun s ↦ a x s * deriv (fun τ ↦ u x τ) s) y := by rfl

private lemma ibp_zero_boundary_1D {J w : ℝ → ℝ} (hJ : ContDiff ℝ 1 J) (hw : ContDiff ℝ 1 w)
    (hw_bc : w (-1) = 0 ∧ w 1 = 0) :
    ∫ s in (-1 : ℝ)..1, (-deriv J s) * w s = ∫ s in (-1 : ℝ)..1, J s * deriv w s := by
  have hint1 : IntervalIntegrable (fun s ↦ deriv J s * w s) volume (-1) 1 :=
    ((hJ.continuous_deriv le_rfl).mul hw.continuous).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable (fun s ↦ J s * deriv w s) volume (-1) 1 :=
    (hJ.continuous.mul (hw.continuous_deriv le_rfl)).intervalIntegrable (-1) 1
  have hftc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun τ ↦ J τ * w τ) (deriv J s * w s + J s * deriv w s) s := fun s _ ↦
    (hJ.differentiable one_ne_zero s).hasDerivAt.mul (hw.differentiable one_ne_zero s).hasDerivAt
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hint1.add hint2)
  rw [hw_bc.1, hw_bc.2, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hint1 hint2] at hsum
  have hneg : (∫ s in (-1 : ℝ)..1, (-deriv J s) * w s) = -(∫ s in (-1 : ℝ)..1, deriv J s * w s) :=
    by simp_rw [neg_mul]; exact intervalIntegral.integral_neg
  linarith

private lemma deriv_fst_eq_fderiv {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F s p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (1, 0) := by
  ext ⟨x, y⟩
  have hd := (hF.differentiable one_ne_zero).differentiableAt (x := (x, y))
  exact (hd.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y))).deriv

private lemma deriv_snd_eq_fderiv {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F p.1 s) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (0, 1) := by
  ext ⟨x, y⟩
  have hd := (hF.differentiable one_ne_zero).differentiableAt (x := (x, y))
  exact (hd.hasFDerivAt.comp_hasDerivAt y
    (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y))).deriv

private lemma contDiff_slice_fst {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F))
    (y : ℝ) : ContDiff ℝ 1 (fun x ↦ F x y) := hF.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_slice_snd {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F))
    (x : ℝ) : ContDiff ℝ 1 (fun y ↦ F x y) := hF.comp (contDiff_const.prodMk contDiff_id)

private lemma swap_intervalIntegral_2D {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, G (x, y)) =
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, G (x, y) := by
  symm; refine MeasureTheory.intervalIntegral_intervalIntegral_swap (F := Function.curry G) ?_
  exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le (by norm_num)]))
      (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le (by norm_num)])))

private lemma intervalIntegrable_2D_outer {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    IntervalIntegrable (fun y ↦ ∫ x in (-1 : ℝ)..1, G (x, y)) volume (-1) 1 :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x ↦ G (x, y)) (hG.comp continuous_swap) (-1) 1).intervalIntegrable (-1) 1

private lemma intervalIntegrable_2D_inner {G : ℝ × ℝ → ℝ} (hG : Continuous G) (y : ℝ) :
    IntervalIntegrable (fun x ↦ G (x, y)) volume (-1) 1 :=
  (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-1) 1

/-- Classical divergence-theorem / Dirichlet energy identity and strict coercivity on `[-1, 1]^2`
for `elliptic2DOp (darcyCoeff2D g₁ g₂)` on `C^2` test functions vanishing on `∂([-1, 1]^2)`. -/
theorem elliptic2DOp_energy_coercive {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hbc_x : ∀ y ∈ Set.Icc (-1 : ℝ) 1, u (-1) y = 0 ∧ u 1 y = 0)
    (hbc_y : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u x (-1) = 0 ∧ u x 1 = 0) :
    let a := darcyCoeff2D g₁ g₂
    let ux : ℝ → ℝ → ℝ := fun x y ↦ deriv (fun τ ↦ u τ y) x
    let uy : ℝ → ℝ → ℝ := fun x y ↦ deriv (fun τ ↦ u x τ) y
    (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, elliptic2DOp a u x y * u x y =
      ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, a x y * ((ux x y) ^ 2 + (uy x y) ^ 2)) ∧
    (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, ((ux x y) ^ 2 + (uy x y) ^ 2) ≤
      ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, elliptic2DOp a u x y * u x y) := by
  intro a ux uy
  have htanh1 : ContDiff ℝ 1 Real.tanh := contDiff_tanh.of_le (by decide)
  have hf1 : ContDiff ℝ 1 (darcyCoeff2DFactor g₁) :=
    (contDiff_const.mul ((htanh1.comp hg₁).add contDiff_const)).add contDiff_const
  have hf2 : ContDiff ℝ 1 (darcyCoeff2DFactor g₂) :=
    (contDiff_const.mul ((htanh1.comp hg₂).add contDiff_const)).add contDiff_const
  have ha_c1 : ContDiff ℝ 1 (Function.uncurry a) :=
    (hf1.comp contDiff_fst).mul (hf2.comp contDiff_snd)
  have hu_c1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hux_c1 : ContDiff ℝ 1 (Function.uncurry ux) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1)
    rw [deriv_fst_eq_fderiv hu_c1]
    exact (hu.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have huy_c1 : ContDiff ℝ 1 (Function.uncurry uy) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2)
    rw [deriv_snd_eq_fderiv hu_c1]
    exact (hu.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  let Jx : ℝ → ℝ → ℝ := fun x y ↦ a x y * ux x y; let Jy : ℝ → ℝ → ℝ := fun x y ↦ a x y * uy x y
  have hJx_c1 : ContDiff ℝ 1 (Function.uncurry Jx) := ha_c1.mul hux_c1
  have hJy_c1 : ContDiff ℝ 1 (Function.uncurry Jy) := ha_c1.mul huy_c1
  have hdJx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Jx s p.2) p.1) := by
    rw [deriv_fst_eq_fderiv hJx_c1]
    exact (hJx_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdJy_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Jy p.1 s) p.2) := by
    rw [deriv_snd_eq_fderiv hJy_c1]
    exact (hJy_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ (-deriv (fun s ↦ Jx s p.2) p.1) * u p.1 p.2) :=
    hdJx_cont.neg.mul hu.continuous
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ (-deriv (fun s ↦ Jy p.1 s) p.2) * u p.1 p.2) :=
    hdJy_cont.neg.mul hu.continuous
  have hc3 : Continuous (fun p : ℝ × ℝ ↦ a p.1 p.2 * (ux p.1 p.2) ^ 2) :=
    ha_c1.continuous.mul (hux_c1.continuous.pow 2)
  have hc4 : Continuous (fun p : ℝ × ℝ ↦ a p.1 p.2 * (uy p.1 p.2) ^ 2) :=
    ha_c1.continuous.mul (huy_c1.continuous.pow 2)
  have hid : (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, elliptic2DOp a u x y * u x y) =
      ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, a x y * ((ux x y) ^ 2 + (uy x y) ^ 2) := by
    have hsplit_in : ∀ y : ℝ, (∫ x in (-1 : ℝ)..1, elliptic2DOp a u x y * u x y) =
        (∫ x in (-1 : ℝ)..1, (-deriv (fun s ↦ Jx s y) x) * u x y) +
          (∫ x in (-1 : ℝ)..1, (-deriv (fun s ↦ Jy x s) y) * u x y) := fun y ↦ by
      rw [← intervalIntegral.integral_add (intervalIntegrable_2D_inner hc1 y)
        (intervalIntegrable_2D_inner hc2 y)]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [elliptic2DOp_apply]; dsimp [Jx, Jy, ux, uy]; ring
    simp_rw [hsplit_in]
    rw [intervalIntegral.integral_add (intervalIntegrable_2D_outer hc1)
      (intervalIntegrable_2D_outer hc2)]
    have hA_eq : (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, (-deriv (fun s ↦ Jx s y) x) * u x y) =
        ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, a x y * (ux x y) ^ 2 :=
      intervalIntegral.integral_congr fun y hy ↦
        (ibp_zero_boundary_1D (contDiff_slice_fst hJx_c1 y) (contDiff_slice_fst hu_c1 y)
          (hbc_x y ((Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)) ▸ hy))).trans
          (intervalIntegral.integral_congr fun x _ ↦ by dsimp [Jx, ux]; ring)
    have hB_eq : (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, (-deriv (fun s ↦ Jy x s) y) * u x y) =
        ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, a x y * (uy x y) ^ 2 := by
      rw [swap_intervalIntegral_2D hc2, swap_intervalIntegral_2D hc4]
      exact intervalIntegral.integral_congr fun x hx ↦
        (ibp_zero_boundary_1D (contDiff_slice_snd hJy_c1 x) (contDiff_slice_snd hu_c1 x)
          (hbc_y x ((Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)) ▸ hx))).trans
          (intervalIntegral.integral_congr fun y _ ↦ by dsimp [Jy, uy]; ring)
    rw [hA_eq, hB_eq, ← intervalIntegral.integral_add (intervalIntegrable_2D_outer hc3)
      (intervalIntegrable_2D_outer hc4)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← intervalIntegral.integral_add (intervalIntegrable_2D_inner hc3 y)
      (intervalIntegrable_2D_inner hc4 y)]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hc_grad : Continuous (fun p : ℝ × ℝ ↦ (ux p.1 p.2) ^ 2 + (uy p.1 p.2) ^ 2) :=
    (hux_c1.continuous.pow 2).add (huy_c1.continuous.pow 2)
  have hc_agrad :
      Continuous (fun p : ℝ × ℝ ↦ a p.1 p.2 * ((ux p.1 p.2) ^ 2 + (uy p.1 p.2) ^ 2)) :=
    ha_c1.continuous.mul hc_grad
  refine ⟨hid, hid ▸ intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_2D_outer hc_grad) (intervalIntegrable_2D_outer hc_agrad) fun y _ ↦
      intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_2D_inner hc_grad y)
        (intervalIntegrable_2D_inner hc_agrad y) fun x _ ↦ ?_⟩
  have ha1 : 1 ≤ a x y := (darcyCoeff2D_bounds g₁ g₂ x y).1.le
  have hgrad : 0 ≤ (ux x y) ^ 2 + (uy x y) ^ 2 := by positivity
  nlinarith

/-! ### Conservative Flux-Form Viscous Burgers Residual Bridge -/

/-- Conservative flux-form residual `∂_t u(x, t) + (1 / 2) ∂_x(u(x, t)^2) - ν ∂_{xx} u(x, t)` of the
1D viscous Burgers equation. -/
@[nolint defsWithUnderscore]
noncomputable def burgersFluxResidual (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + (1 / 2) * deriv (fun y ↦ (u y t) ^ 2) x -
    ν * deriv (deriv (fun y ↦ u y t)) x

/-- Definitional expansion of `burgersFluxResidual`. -/
theorem burgersFluxResidual_def (ν : ℝ) (u : ℝ → ℝ → ℝ) : burgersFluxResidual ν u = fun x t ↦
    deriv (fun s ↦ u x s) t + (1 / 2) * deriv (fun y ↦ (u y t) ^ 2) x -
      ν * deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Pointwise evaluation of `burgersFluxResidual`. -/
@[simp, grind =] theorem burgersFluxResidual_apply (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersFluxResidual ν u x t =
      deriv (fun s ↦ u x s) t + (1 / 2) * deriv (fun y ↦ (u y t) ^ 2) x -
        ν * deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Exact pointwise agreement between the conservative flux-form Burgers residual
`burgersFluxResidual` and `viscousBurgersResidual` whenever `y ↦ u y t` is differentiable at `x`. -/
theorem burgersFluxResidual_eq_viscousBurgersResidual (ν : ℝ) {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    burgersFluxResidual ν u x t = viscousBurgersResidual ν u x t := by
  have hsq : HasDerivAt (fun y ↦ (u y t) ^ 2) (2 * u x t * deriv (fun y ↦ u y t) x) x := by
    rw [show (fun y ↦ (u y t) ^ 2) = fun y ↦ u y t * u y t from funext fun _ ↦ sq _]
    exact (hu.hasDerivAt.mul hu.hasDerivAt).congr_deriv (by ring)
  rw [burgersFluxResidual_apply, viscousBurgersResidual_apply, hsq.deriv]; ring

end Papers.arxiv_2205_10573
