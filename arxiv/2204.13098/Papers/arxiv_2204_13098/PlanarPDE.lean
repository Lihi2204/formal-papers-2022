module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Julian Adamek, Martin Kunz,
   Pan Shi, Peter Wittwer, "A new instability in clustering dark energy?", arXiv:2204.13098
   (v1), https://arxiv.org/abs/2204.13098v1, DOI: https://doi.org/10.1088/1361-6382/ace148.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13098.FieldEquations
public import Papers.arxiv_2204_13098.CurvatureBlowupODE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# 1+1D Planar Symmetric $k$-Essence PDE and Finite-Time Curvature Blow-Up

This module formalizes Section 4.2 (`Planar`, lines 508–628) of Hassani, Adamek, Kunz, Shi, and
Wittwer, *"A new instability in clustering dark energy?"* (`arXiv:2204.13098v1`), using standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `dt1`, `dx1`, `solvesPlanarPDE`, `hasPlanarIC`: 1+1D temporal and spatial derivatives, the
  non-cosmological planar $k$-essence PDE $\partial_\tau^2 \pi = c_s^2 \partial_x^2 \pi +
  \alpha (\partial_x \pi)^2$, and initial data $\pi(0, x) = 0$,
  $\partial_\tau \pi(0, x) = \alpha \Psi(x)$.
* `planeWave_field_derivs` and `solvesPlanarPDE_iff_threeD_reduced`: reduction of the 3+1D
  plane-symmetric operators `dt`, `spaceGrad`, `spaceLapl` to `dt1`, `dx1` for
  $\pi_{\mathrm{3D}}(\tau, x) = \pi(\tau, x_0)$.
* `planarPDE_zeroCs_rescale`: rescaling $\pi \mapsto \alpha \pi$ for $c_s^2 = 0$.
* `solvesPlanarGradPDE`, `solvesPlanarGradPDE_of_solvesPlanarPDE`, and
  `stationary_extremum_of_solvesPlanarGradPDE`: the spatial gradient PDE
  $\partial_\tau^2 D = 2 D \partial_x D$ and stationary-extrema theorem $D(\tau, x_s) = 0$ via
  Grönwall's inequality (`TauCeti.eq_zero_on_interval_of_deriv_le_mul`).
* `solvesPlanarCurvaturePDE`, `solvesPlanarCurvaturePDE_of_solvesPlanarGradPDE`, and
  `curvature_at_extremum_solvesCurvatureODEOn`: the curvature PDE
  $\partial_\tau^2 \kappa = 2 \kappa^2 + 2 D \partial_x \kappa$ and closure to
  `SolvesCurvatureODEOn` at stationary extrema.
* `planarPDE_min_finiteTime_blowup` and `planarPDE_max_finiteTime_blowup`: full 1+1D PDE
  finite-time blow-up theorems at minima ($\tau_b$) and maxima ($2\tau_b$).
* `cosine_worked_example`, `linearWave_solvesPlanarPDE`, `planarHopfCole_solvesPlanarPDE`, and
  `planarPDE_joint_nonvacuity_witness`: worked cosine initial profile ($\tau_b \approx 76.02$),
  $\alpha = 0$ traveling wave limit, global 1+1D Hopf–Cole solution, and non-vacuity witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13098

open Filter InnerProductSpace Set Topology
open scoped Gradient Laplacian

/-! ### Section 1: 1+1D Planar PDE, 3+1D Plane-Wave Bridge, and Rescaling -/

/-- Conformal-time partial derivative $\partial_\tau f(\tau, x)$ for 1+1D fields. -/
def dt1 (f : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (fun t ↦ f t x) τ

/-- Unapplied definitional equality for `dt1`. -/
theorem dt1_def : dt1 = fun f τ x ↦ deriv (fun t ↦ f t x) τ := by rfl

/-- Pointwise evaluation of `dt1`. -/
@[simp]
theorem dt1_apply (f : ℝ → ℝ → ℝ) (τ x : ℝ) :
    dt1 f τ x = deriv (fun t ↦ f t x) τ := by rfl

/-- Spatial partial derivative $\partial_x f(\tau, x)$ for 1+1D fields. -/
def dx1 (f : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (f τ) x

/-- Unapplied definitional equality for `dx1`. -/
theorem dx1_def : dx1 = fun f τ x ↦ deriv (f τ) x := by rfl

/-- Pointwise evaluation of `dx1`. -/
@[simp]
theorem dx1_apply (f : ℝ → ℝ → ℝ) (τ x : ℝ) :
    dx1 f τ x = deriv (f τ) x := by rfl

/-- Predicate stating that `π` solves the 1+1D planar $k$-essence PDE
$\partial_\tau^2 \pi = c_s^2 \partial_x^2 \pi + \alpha (\partial_x \pi)^2$ on `S`. -/
def solvesPlanarPDE (c_s2 alpha : ℝ) (π : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ τ x, (τ, x) ∈ S →
    dt1 (dt1 π) τ x = c_s2 * dx1 (dx1 π) τ x + alpha * dx1 π τ x ^ 2

/-- Unapplied definitional equality for `solvesPlanarPDE`. -/
theorem solvesPlanarPDE_def :
    solvesPlanarPDE = fun c_s2 alpha π S ↦ ∀ τ x, (τ, x) ∈ S →
      dt1 (dt1 π) τ x = c_s2 * dx1 (dx1 π) τ x + alpha * dx1 π τ x ^ 2 := by rfl

/-- Unfolding lemma for `solvesPlanarPDE`. -/
@[simp]
theorem solvesPlanarPDE_iff (c_s2 alpha : ℝ) (π : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    solvesPlanarPDE c_s2 alpha π S ↔ ∀ τ x, (τ, x) ∈ S →
      dt1 (dt1 π) τ x = c_s2 * dx1 (dx1 π) τ x + alpha * dx1 π τ x ^ 2 := by rfl

/-- Initial conditions $\pi(0, x) = 0$ and $\partial_\tau \pi(0, x) = \alpha \Psi(x)$ on `U`. -/
def hasPlanarIC (alpha : ℝ) (Ψ : ℝ → ℝ) (π : ℝ → ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, π 0 x = 0 ∧ dt1 π 0 x = alpha * Ψ x

/-- Unapplied definitional equality for `hasPlanarIC`. -/
theorem hasPlanarIC_def :
    hasPlanarIC = fun alpha Ψ π U ↦
      ∀ x ∈ U, π 0 x = 0 ∧ dt1 π 0 x = alpha * Ψ x := by rfl

/-- Unfolding lemma for `hasPlanarIC`. -/
@[simp]
theorem hasPlanarIC_iff (alpha : ℝ) (Ψ : ℝ → ℝ) (π : ℝ → ℝ → ℝ) (U : Set ℝ) :
    hasPlanarIC alpha Ψ π U ↔ ∀ x ∈ U, π 0 x = 0 ∧ dt1 π 0 x = alpha * Ψ x := by rfl

private lemma hasGradientAt_proj0 (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let q : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) q x := q.hasFDerivAt
  refine hq.congr_fderiv ?_
  ext v
  rw [toDual_apply_apply, PiLp.inner_apply]
  simp [q, EuclideanSpace.basisFun_apply]

private lemma laplacian_proj0 (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x = 0 := by
  let q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) = fun _ ↦ q :=
    funext fun y ↦ q.hasFDerivAt.fderiv
  rw [TauCeti.laplacian_eq_traceL, hfd, (hasFDerivAt_const q x).fderiv, map_zero]

/-- **3+1D plane-wave operator reduction**: for a plane-symmetric field
$\pi_{\mathrm{3D}}(\tau, x) = \pi(\tau, x_0)$ on `EuclideanSpace ℝ (Fin 3)`, the 3+1D operators
`dt`, `spaceGrad`, `spaceLapl` reduce to `dt1`, `dx1`, and `dx1 (dx1 π)`. -/
theorem planeWave_field_derivs (π : ℝ → ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dt (fun t y ↦ π t (y 0)) τ x = dt1 π τ (x 0) ∧
      dt (dt (fun t y ↦ π t (y 0))) τ x = dt1 (dt1 π) τ (x 0) ∧
      (DifferentiableAt ℝ (π τ) (x 0) →
        spaceGrad (fun t y ↦ π t (y 0)) τ x =
          dx1 π τ (x 0) • EuclideanSpace.basisFun (Fin 3) ℝ 0) ∧
      (ContDiffAt ℝ 2 (π τ) (x 0) →
        spaceLapl (fun t y ↦ π t (y 0)) τ x = dx1 (dx1 π) τ (x 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dt_apply, dt1_apply]
  · simp only [dt_apply, dt1_apply]
  · intro hdiff
    rw [spaceGrad_apply, dx1_apply]
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 3) ↦ π τ (y 0)) =
        (π τ) ∘ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) := rfl
    rw [hcomp]
    exact (HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      hdiff.hasDerivAt (hasGradientAt_proj0 x)).gradient
  · intro hcd
    rw [spaceLapl_apply]
    let q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
    have hq_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x :=
      q.contDiff.contDiffAt
    have hq_grad : ‖∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x‖ = 1 := by
      rw [(hasGradientAt_proj0 x).gradient]
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 3) ↦ π τ (y 0)) =
        (π τ) ∘ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) := rfl
    rw [hcomp, hcd.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) hq_cd,
      hq_grad, laplacian_proj0 x]
    simp [dx1_def]

/-- **Equivalence between 1+1D planar PDE and 3+1D plane-symmetric PDE** (`main.tex` Eq. 512):
on a domain where `π τ` is spatially $C^2$, `solvesPlanarPDE c_s2 alpha π S` holds if and only
if $\pi_{\mathrm{3D}}(\tau, x) = \pi(\tau, x_0)$ solves the 3+1D PDE
$\partial_\tau^2 \pi_{\mathrm{3D}} = c_s^2 \nabla^2 \pi_{\mathrm{3D}} +
\alpha (\vec{\nabla}\pi_{\mathrm{3D}})^2$. -/
theorem solvesPlanarPDE_iff_threeD_reduced (c_s2 alpha : ℝ)
    {π : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hπ : ∀ τ x, (τ, x) ∈ S → ContDiffAt ℝ 2 (π τ) x) :
    solvesPlanarPDE c_s2 alpha π S ↔
      ∀ τ (x : EuclideanSpace ℝ (Fin 3)), (τ, x 0) ∈ S →
        dt (dt (fun t y ↦ π t (y 0))) τ x =
          c_s2 * spaceLapl (fun t y ↦ π t (y 0)) τ x +
            alpha * ⟪spaceGrad (fun t y ↦ π t (y 0)) τ x,
              spaceGrad (fun t y ↦ π t (y 0)) τ x⟫_ℝ := by
  have he0_inner :
      ⟪EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0, one_pow]
  have hpoint : ∀ τ (x : EuclideanSpace ℝ (Fin 3)), (τ, x 0) ∈ S →
      (dt (dt (fun t y ↦ π t (y 0))) τ x =
        c_s2 * spaceLapl (fun t y ↦ π t (y 0)) τ x +
          alpha * ⟪spaceGrad (fun t y ↦ π t (y 0)) τ x,
            spaceGrad (fun t y ↦ π t (y 0)) τ x⟫_ℝ ↔
       dt1 (dt1 π) τ (x 0) =
        c_s2 * dx1 (dx1 π) τ (x 0) + alpha * dx1 π τ (x 0) ^ 2) := by
    intro τ x htx
    have hcd := hπ τ (x 0) htx
    have hd := hcd.differentiableAt (by norm_num)
    obtain ⟨_, hdt2, hgrad, hlap⟩ := planeWave_field_derivs π τ x
    rw [hdt2, hlap hcd, hgrad hd, real_inner_smul_left, real_inner_smul_right, he0_inner]
    ring_nf
  constructor
  · intro hsol τ x htx
    exact (hpoint τ x htx).mpr (hsol τ (x 0) htx)
  · intro h3d τ y hty
    let x : EuclideanSpace ℝ (Fin 3) := y • EuclideanSpace.basisFun (Fin 3) ℝ 0
    have hx0 : x 0 = y := by simp [x, EuclideanSpace.basisFun_apply]
    have h := (hpoint τ x (hx0 ▸ hty)).mp (h3d τ x (hx0 ▸ hty))
    rwa [hx0] at h

private lemma dt1_const_smul (α : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) :
    dt1 (fun t y ↦ α * f t y) τ x = α * dt1 f τ x := by
  rw [dt1_apply, dt1_apply, deriv_const_mul_field]

private lemma dx1_const_smul (α : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) :
    dx1 (fun t y ↦ α * f t y) τ x = α * dx1 f τ x := by
  rw [dx1_apply, dx1_apply, deriv_const_mul_field]

/-- **Rescaling of the $c_s^2 = 0$ planar PDE and initial data** (`main.tex` Eqs. 517–527):
for $\alpha \neq 0$, multiplying $\pi \mapsto \alpha \pi$ transforms
$\partial_\tau^2 \pi = \alpha (\partial_x \pi)^2$ with initial slope $\Psi$ into
$\partial_\tau^2 \tilde{\pi} = (\partial_x \tilde{\pi})^2$ with initial slope $\alpha \Psi$. -/
theorem planarPDE_zeroCs_rescale {α : ℝ} (hα : α ≠ 0) {Ψ : ℝ → ℝ}
    {π : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {U : Set ℝ} :
    (solvesPlanarPDE 0 α π S ∧ hasPlanarIC 1 Ψ π U) ↔
      (solvesPlanarPDE 0 1 (fun τ x ↦ α * π τ x) S ∧
        hasPlanarIC α Ψ (fun τ x ↦ α * π τ x) U) := by
  have hdt2 : ∀ τ x, dt1 (dt1 (fun t y ↦ α * π t y)) τ x = α * dt1 (dt1 π) τ x := by
    intro τ x
    have hfun : (fun t ↦ dt1 (fun s y ↦ α * π s y) t x) = fun t ↦ α * dt1 π t x :=
      funext fun t ↦ dt1_const_smul α π t x
    rw [dt1_apply, hfun, deriv_const_mul_field, ← dt1_apply]
  simp only [solvesPlanarPDE_iff, hasPlanarIC_iff, zero_mul, zero_add, one_mul]
  constructor
  · rintro ⟨hpde, hic⟩
    refine ⟨fun τ x htx ↦ ?_, fun x hxU ↦ ?_⟩
    · rw [hdt2, dx1_const_smul, hpde τ x htx]; ring
    · obtain ⟨h0, h1⟩ := hic x hxU
      exact ⟨by rw [h0, mul_zero], by rw [dt1_const_smul, h1]⟩
  · rintro ⟨hpde, hic⟩
    refine ⟨fun τ x htx ↦ ?_, fun x hxU ↦ ?_⟩
    · have h := hpde τ x htx
      rw [hdt2, dx1_const_smul] at h
      have hsq : (α * dx1 π τ x) ^ 2 = α * (α * dx1 π τ x ^ 2) := by ring
      rw [hsq] at h
      exact mul_left_cancel₀ hα h
    · obtain ⟨h0, h1⟩ := hic x hxU
      rw [dt1_const_smul] at h1
      exact ⟨(mul_eq_zero.mp h0).resolve_left hα, mul_left_cancel₀ hα h1⟩

/-! ### Section 2: Spatial Gradient PDE `eq_k` and Stationary Extrema -/

/-- Predicate stating that $D = \partial_x \pi$ solves $\partial_\tau^2 D = 2 D \partial_x D$ on
`S`, Eq. (538) of `arXiv:2204.13098v1`. -/
def solvesPlanarGradPDE (D : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ τ x, (τ, x) ∈ S → dt1 (dt1 D) τ x = 2 * D τ x * dx1 D τ x

/-- Unapplied definitional equality for `solvesPlanarGradPDE`. -/
theorem solvesPlanarGradPDE_def :
    solvesPlanarGradPDE = fun D S ↦
      ∀ τ x, (τ, x) ∈ S → dt1 (dt1 D) τ x = 2 * D τ x * dx1 D τ x := by rfl

/-- Unfolding lemma for `solvesPlanarGradPDE`. -/
@[simp]
theorem solvesPlanarGradPDE_iff (D : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    solvesPlanarGradPDE D S ↔
      ∀ τ x, (τ, x) ∈ S → dt1 (dt1 D) τ x = 2 * D τ x * dx1 D τ x := by rfl

private lemma contDiffAt_partial {f g : ℝ → ℝ → ℝ} {n : ℕ} {τ x : ℝ} (v : ℝ × ℝ)
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) (τ, x))
    (hev : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry f) p →
      fderiv ℝ (Function.uncurry f) p v = g p.1 p.2) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (Function.uncurry g) (τ, x) := by
  have hu_nhds : ∀ᶠ p in 𝓝 (τ, x), DifferentiableAt ℝ (Function.uncurry f) p :=
    hf.eventually_differentiableAt (by exact_mod_cast Nat.succ_pos n)
  have hfev : Function.uncurry g =ᶠ[𝓝 (τ, x)] fun p ↦ fderiv ℝ (Function.uncurry f) p v :=
    hu_nhds.mono fun p hp ↦ (hev p hp).symm
  have hfd : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ (Function.uncurry f)) (τ, x) :=
    hf.fderiv_right (m := (n : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp (τ, x)
    hfd).congr_of_eventuallyEq hfev

private lemma contDiffAt_dt1 {f : ℝ → ℝ → ℝ} {n : ℕ} {τ x : ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) (τ, x)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (Function.uncurry (dt1 f)) (τ, x) := by
  refine contDiffAt_partial ((1 : ℝ), (0 : ℝ)) hf fun p hp ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  rw [dt1_apply]; exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv.symm

private lemma contDiffAt_dx1 {f : ℝ → ℝ → ℝ} {n : ℕ} {τ x : ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) (τ, x)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (Function.uncurry (dx1 f)) (τ, x) := by
  refine contDiffAt_partial ((0 : ℝ), (1 : ℝ)) hf fun p hp ↦ ?_
  have hline : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  rw [dx1_apply]; exact (hp.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv.symm

private lemma dt1_dx1_comm {f : ℝ → ℝ → ℝ} {τ x : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (τ, x)) :
    dt1 (dx1 f) τ x = dx1 (dt1 f) τ x := by
  let u := Function.uncurry f
  have hu : ContDiffAt ℝ 2 u (τ, x) := hf
  have hu_nhds := hu.eventually_differentiableAt (by norm_num)
  have hD₂ : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (τ, x)) (τ, x) :=
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h_ev_t : (fun t : ℝ ↦ dx1 f t x) =ᶠ[𝓝 τ] fun t ↦ fderiv ℝ u (t, x) (0, 1) := by
    filter_upwards [(continuous_id.prodMk continuous_const).tendsto τ hu_nhds] with t ht
    have hline : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
    rw [dx1_apply]; exact (ht.hasFDerivAt.comp_hasDerivAt x hline).deriv
  have h_ev_x : (fun y : ℝ ↦ dt1 f τ y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u (τ, y) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).tendsto x hu_nhds] with y hy
    have hline : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) τ :=
      (hasDerivAt_id' τ).prodMk (hasDerivAt_const τ y)
    rw [dt1_apply]; exact (hy.hasFDerivAt.comp_hasDerivAt τ hline).deriv
  have hD_t : HasDerivAt (fun t ↦ fderiv ℝ u (t, x)) (fderiv ℝ (fderiv ℝ u) (τ, x) (1, 0)) τ :=
    hD₂.comp_hasDerivAt τ ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ x))
  have hD_x : HasDerivAt (fun y ↦ fderiv ℝ u (τ, y)) (fderiv ℝ (fderiv ℝ u) (τ, x) (0, 1)) x :=
    hD₂.comp_hasDerivAt x ((hasDerivAt_const x τ).prodMk (hasDerivAt_id' x))
  have hd_t : HasDerivAt (fun t ↦ fderiv ℝ u (t, x) (0, 1))
      (fderiv ℝ (fderiv ℝ u) (τ, x) (1, 0) (0, 1)) τ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt τ hD_t
  have hd_x : HasDerivAt (fun y ↦ fderiv ℝ u (τ, y) (1, 0))
      (fderiv ℝ (fderiv ℝ u) (τ, x) (0, 1) (1, 0)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x hD_x
  rw [dt1_apply, Filter.EventuallyEq.deriv_eq h_ev_t, hd_t.deriv,
    dx1_apply, Filter.EventuallyEq.deriv_eq h_ev_x, hd_x.deriv]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

private lemma dt1_dt1_dx1_eq {f : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {τ x : ℝ}
    (hS : IsOpen S) (hf : ContDiffOn ℝ 3 (Function.uncurry f) S) (htx : (τ, x) ∈ S) :
    dt1 (dt1 (dx1 f)) τ x = dx1 (dt1 (dt1 f)) τ x := by
  have hcomm_t : (fun t ↦ dt1 (dx1 f) t x) =ᶠ[𝓝 τ] fun t ↦ dx1 (dt1 f) t x := by
    have htend : Tendsto (fun t : ℝ ↦ (t, x)) (𝓝 τ) (𝓝 (τ, x)) :=
      (continuous_id.prodMk continuous_const).tendsto τ
    filter_upwards [htend (hS.mem_nhds htx)] with t ht
    exact dt1_dx1_comm ((hf.contDiffAt (hS.mem_nhds ht)).of_le (by norm_num))
  have hdt1_cd : ContDiffAt ℝ 2 (Function.uncurry (dt1 f)) (τ, x) :=
    contDiffAt_dt1 (hf.contDiffAt (hS.mem_nhds htx))
  rw [dt1_apply, Filter.EventuallyEq.deriv_eq hcomm_t, ← dt1_apply (dx1 (dt1 f)) τ x,
    dt1_dx1_comm hdt1_cd]

/-- **Spatial gradient PDE** (`main.tex` Eq. 538): if $\pi \in C^3(S)$ solves
$\partial_\tau^2 \pi = (\partial_x \pi)^2$ on an open set `S`, then $D := \partial_x \pi$ solves
$\partial_\tau^2 D = 2 D \partial_x D$ on `S`. -/
theorem solvesPlanarGradPDE_of_solvesPlanarPDE {π : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hπ : ContDiffOn ℝ 3 (Function.uncurry π) S)
    (hsol : solvesPlanarPDE 0 1 π S) :
    solvesPlanarGradPDE (dx1 π) S := by
  intro τ x htx
  rw [dt1_dt1_dx1_eq hS hπ htx]
  have hev : (fun y ↦ dt1 (dt1 π) τ y) =ᶠ[𝓝 x] fun y ↦ dx1 π τ y ^ 2 := by
    have htend : Tendsto (fun y : ℝ ↦ (τ, y)) (𝓝 x) (𝓝 (τ, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    filter_upwards [htend (hS.mem_nhds htx)] with y hy
    simpa using hsol τ y hy
  have hD_diff : DifferentiableAt ℝ (fun y ↦ dx1 π τ y) x := by
    have hD_cd := contDiffAt_dx1 (hf := hπ.contDiffAt (hS.mem_nhds htx)) (n := 2)
    exact (hD_cd.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  rw [dx1_apply, Filter.EventuallyEq.deriv_eq hev, (hD_diff.hasDerivAt.fun_pow 2).deriv]
  simp only [dx1_def]
  ring

/-- **Initial conditions for $D = \partial_x \pi$** (`main.tex` lines 541–543): under
`hasPlanarIC α Ψ π U` and `solvesPlanarPDE 0 1 π S`, at any $x \in U$ with $(0, x) \in S$ we have
$D(0, x) = 0$, $\partial_\tau D(0, x) = \alpha \Psi'(x)$, and $\partial_\tau^2 D(0, x) = 0$. -/
theorem planarGrad_ic_of_hasPlanarIC {α : ℝ} {Ψ : ℝ → ℝ} {π : ℝ → ℝ → ℝ}
    {S : Set (ℝ × ℝ)} {U : Set ℝ} (hS : IsOpen S) (hU : IsOpen U)
    (hπ : ContDiffOn ℝ 3 (Function.uncurry π) S) (hsol : solvesPlanarPDE 0 1 π S)
    (hic : hasPlanarIC α Ψ π U) {x : ℝ} (hxU : x ∈ U) (hxS : (0, x) ∈ S) :
    dx1 π 0 x = 0 ∧ dt1 (dx1 π) 0 x = α * deriv Ψ x ∧ dt1 (dt1 (dx1 π)) 0 x = 0 := by
  have hpi0 : (fun y ↦ π 0 y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (hic y hy).1
  have hD0 : dx1 π 0 x = 0 := by
    rw [dx1_apply, Filter.EventuallyEq.deriv_eq hpi0, deriv_const]
  have hdt0 : (fun y ↦ dt1 π 0 y) =ᶠ[𝓝 x] fun y ↦ α * Ψ y := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (hic y hy).2
  have hD_t0 : dt1 (dx1 π) 0 x = α * deriv Ψ x := by
    have hcd : ContDiffAt ℝ 2 (Function.uncurry π) (0, x) :=
      (hπ.contDiffAt (hS.mem_nhds hxS)).of_le (by norm_num)
    rw [dt1_dx1_comm hcd, dx1_apply, Filter.EventuallyEq.deriv_eq hdt0, deriv_const_mul_field]
  have hgrad := solvesPlanarGradPDE_of_solvesPlanarPDE hS hπ hsol 0 x hxS
  rw [hD0, mul_zero, zero_mul] at hgrad
  exact ⟨hD0, hD_t0, hgrad⟩

/-- **Stationary extrema theorem** (`main.tex` line 544): if $D$ solves
$\partial_\tau^2 D = 2 D \partial_x D$ along $[0, T) \times \{x_s\}$ with $D(0, x_s) = 0$ and
$\partial_\tau D(0, x_s) = 0$, then $D(\tau, x_s) = 0$ for all $\tau \in [0, T)$. Proved via
Grönwall's inequality (`TauCeti.eq_zero_on_interval_of_deriv_le_mul`) on the energy
$E(\tau) = D(\tau, x_s)^2 + (\partial_\tau D(\tau, x_s))^2$. -/
theorem stationary_extremum_of_solvesPlanarGradPDE {D : ℝ → ℝ → ℝ} {T x_s : ℝ}
    (hsol : solvesPlanarGradPDE D (Set.Ico 0 T ×ˢ {x_s}))
    (hD_cont : ContinuousOn (fun τ ↦ D τ x_s) (Set.Ico 0 T))
    (hDt_cont : ContinuousOn (fun τ ↦ dt1 D τ x_s) (Set.Ico 0 T))
    (hDx_cont : ContinuousOn (fun τ ↦ dx1 D τ x_s) (Set.Ico 0 T))
    (hD_diff : ∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun t ↦ D t x_s) τ)
    (hDt_diff : ∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun t ↦ dt1 D t x_s) τ)
    (hD0 : D 0 x_s = 0) (hDt0 : dt1 D 0 x_s = 0) :
    ∀ τ ∈ Set.Ico 0 T, D τ x_s = 0 := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · exact hD0
  · let E : ℝ → ℝ := fun t ↦ D t x_s ^ 2 + dt1 D t x_s ^ 2
    have hsub : Set.Icc 0 τ ⊆ Set.Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
    have hEc : ContinuousOn E (Set.Icc 0 τ) :=
      (hD_cont.mono hsub).pow 2 |>.add ((hDt_cont.mono hsub).pow 2)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.add (continuousOn_const.mul (hDx_cont.mono hsub)) :
        ContinuousOn (fun t ↦ 1 + 2 * dx1 D t x_s) (Set.Icc 0 τ))
    have hdE : ∀ t ∈ Set.Ioo 0 τ, HasDerivAt E
        (2 * D t x_s * dt1 D t x_s * (1 + 2 * dx1 D t x_s)) t := fun t ht ↦ by
      have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, ht.2.trans hτ.2⟩
      have d1 : HasDerivAt (fun s ↦ D s x_s) (dt1 D t x_s) t := (hD_diff t htT).hasDerivAt
      have d2 : HasDerivAt (fun s ↦ dt1 D s x_s) (2 * D t x_s * dx1 D t x_s) t := by
        rw [← hsol t x_s ⟨⟨htT.1.le, htT.2⟩, rfl⟩]
        exact (hDt_diff t htT).hasDerivAt
      convert (d1.pow 2).add (d2.pow 2) using 1
      ring
    have hE' : ∀ t ∈ Set.Ioo 0 τ, deriv E t ≤ M * E t := fun t ht ↦ by
      have hbd : |1 + 2 * dx1 D t x_s| ≤ M := by
        simpa only [Real.norm_eq_abs, Pi.add_apply] using hM t ⟨ht.1.le, ht.2.le⟩
      have hab : 2 * |D t x_s| * |dt1 D t x_s| ≤ E t := by
        dsimp only [E]
        nlinarith [sq_nonneg (|D t x_s| - |dt1 D t x_s|), sq_abs (D t x_s),
          sq_abs (dt1 D t x_s)]
      rw [(hdE t ht).deriv]
      have h1 : 2 * D t x_s * dt1 D t x_s * (1 + 2 * dx1 D t x_s) ≤
          (2 * |D t x_s| * |dt1 D t x_s|) * |1 + 2 * dx1 D t x_s| := by
        calc 2 * D t x_s * dt1 D t x_s * (1 + 2 * dx1 D t x_s)
            ≤ |2 * D t x_s * dt1 D t x_s * (1 + 2 * dx1 D t x_s)| := le_abs_self _
          _ = (2 * |D t x_s| * |dt1 D t x_s|) * |1 + 2 * dx1 D t x_s| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      exact h1.trans ((mul_le_mul hab hbd (by positivity) (by positivity)).trans_eq (mul_comm _ _))
    have hE0 : E 0 = 0 := by dsimp only [E]; rw [hD0, hDt0]; ring
    have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hEc
      (fun t ht ↦ (hdE t ht).differentiableAt) hE0
      (fun t _ ↦ by dsimp only [E]; positivity) hE' (Set.right_mem_Icc.mpr hτ.1)
    dsimp only [E] at hzero
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (dt1 D τ x_s)])

/-! ### Section 3: Curvature PDE `eq_curvature_app` and Closed ODE at Extrema -/

/-- Predicate stating that $\kappa = \partial_x D$ solves the curvature PDE
$\partial_\tau^2 \kappa = 2 \kappa^2 + 2 D \partial_x \kappa$ on `S`, Eq. (549) of
`arXiv:2204.13098v1`. -/
def solvesPlanarCurvaturePDE (κ D : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ τ x, (τ, x) ∈ S → dt1 (dt1 κ) τ x = 2 * κ τ x ^ 2 + 2 * D τ x * dx1 κ τ x

/-- Unapplied definitional equality for `solvesPlanarCurvaturePDE`. -/
theorem solvesPlanarCurvaturePDE_def :
    solvesPlanarCurvaturePDE = fun κ D S ↦
      ∀ τ x, (τ, x) ∈ S → dt1 (dt1 κ) τ x = 2 * κ τ x ^ 2 + 2 * D τ x * dx1 κ τ x := by rfl

/-- Unfolding lemma for `solvesPlanarCurvaturePDE`. -/
@[simp]
theorem solvesPlanarCurvaturePDE_iff (κ D : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    solvesPlanarCurvaturePDE κ D S ↔ ∀ τ x, (τ, x) ∈ S →
      dt1 (dt1 κ) τ x = 2 * κ τ x ^ 2 + 2 * D τ x * dx1 κ τ x := by rfl

/-- **Curvature PDE** (`main.tex` Eq. 549): if $D \in C^3(S)$ solves
$\partial_\tau^2 D = 2 D \partial_x D$ on an open set `S`, then $\kappa := \partial_x D$ solves
$\partial_\tau^2 \kappa = 2 \kappa^2 + 2 D \partial_x \kappa$ on `S`. -/
theorem solvesPlanarCurvaturePDE_of_solvesPlanarGradPDE {D : ℝ → ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hD : ContDiffOn ℝ 3 (Function.uncurry D) S)
    (hsol : solvesPlanarGradPDE D S) :
    solvesPlanarCurvaturePDE (dx1 D) D S := by
  intro τ x htx
  rw [dt1_dt1_dx1_eq hS hD htx]
  have hev : (fun y ↦ dt1 (dt1 D) τ y) =ᶠ[𝓝 x] fun y ↦ 2 * D τ y * dx1 D τ y := by
    have htend : Tendsto (fun y : ℝ ↦ (τ, y)) (𝓝 x) (𝓝 (τ, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    filter_upwards [htend (hS.mem_nhds htx)] with y hy
    exact hsol τ y hy
  have hD_cd : ContDiffAt ℝ 3 (Function.uncurry D) (τ, x) := hD.contDiffAt (hS.mem_nhds htx)
  have hD_diff : DifferentiableAt ℝ (fun y ↦ D τ y) x :=
    (hD_cd.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hκ_diff : DifferentiableAt ℝ (fun y ↦ dx1 D τ y) x :=
    ((contDiffAt_dx1 hD_cd).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  rw [dx1_apply, Filter.EventuallyEq.deriv_eq hev,
    (((hD_diff.hasDerivAt.const_mul 2).fun_mul hκ_diff.hasDerivAt)).deriv]
  simp only [dx1_def]
  ring

private lemma contDiffAt_slice_t {f : ℝ → ℝ → ℝ} {n : WithTop ℕ∞} {τ x : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (τ, x)) :
    ContDiffAt ℝ n (fun t ↦ f t x) τ :=
  hf.comp τ (contDiffAt_id.prodMk contDiffAt_const)

/-- **Closed curvature ODE at stationary extrema** (`main.tex` Eqs. 556–563): if $\pi \in C^4(S)$
solves `solvesPlanarPDE 0 1 π S` with `hasPlanarIC α Ψ π U` and $x_s \in U$ is a critical point of
$\Psi$ ($\Psi'(x_s) = 0$), then $\kappa(\tau, x_s) = \partial_x^2 \pi(\tau, x_s)$ and
$\partial_\tau \kappa(\tau, x_s)$ solve `SolvesCurvatureODEOn` on $[0, T)$ with initial slope
$\mu = \alpha \Psi''(x_s)$. -/
theorem curvature_at_extremum_solvesCurvatureODEOn {α T x_s : ℝ} {Ψ : ℝ → ℝ}
    {π : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {U : Set ℝ}
    (hT : 0 < T) (hS : IsOpen S) (hU : IsOpen U) (hx_s : x_s ∈ U)
    (hsub : Set.Ico 0 T ×ˢ {x_s} ⊆ S)
    (hπ : ContDiffOn ℝ 4 (Function.uncurry π) S)
    (hsol : solvesPlanarPDE 0 1 π S)
    (hic : hasPlanarIC α Ψ π U)
    (hext : deriv Ψ x_s = 0) :
    SolvesCurvatureODEOn (fun τ ↦ dx1 (dx1 π) τ x_s)
      (fun τ ↦ dt1 (dx1 (dx1 π)) τ x_s) T (α * deriv (deriv Ψ) x_s) := by
  let D : ℝ → ℝ → ℝ := dx1 π
  let κ : ℝ → ℝ → ℝ := dx1 D
  have hπ3 : ContDiffOn ℝ 3 (Function.uncurry π) S := hπ.of_le (by norm_num)
  have hD_cd : ∀ p ∈ S, ContDiffAt ℝ 3 (Function.uncurry D) p := fun p hp ↦
    contDiffAt_dx1 (hπ.contDiffAt (hS.mem_nhds hp))
  have hD_on : ContDiffOn ℝ 3 (Function.uncurry D) S := fun p hp ↦ (hD_cd p hp).contDiffWithinAt
  have hκ_cd : ∀ p ∈ S, ContDiffAt ℝ 2 (Function.uncurry κ) p := fun p hp ↦
    contDiffAt_dx1 (hD_cd p hp)
  have hκt_cd : ∀ p ∈ S, ContDiffAt ℝ 1 (Function.uncurry (dt1 κ)) p := fun p hp ↦
    contDiffAt_dt1 (hκ_cd p hp)
  have hgrad := solvesPlanarGradPDE_of_solvesPlanarPDE hS hπ3 hsol
  have hcurv := solvesPlanarCurvaturePDE_of_solvesPlanarGradPDE hS hD_on hgrad
  have h0S : (0, x_s) ∈ S := hsub ⟨Set.left_mem_Ico.mpr hT, Set.mem_singleton x_s⟩
  obtain ⟨hD0, hDt0, _⟩ := planarGrad_ic_of_hasPlanarIC hS hU hπ3 hsol hic hx_s h0S
  rw [hext, mul_zero] at hDt0
  have hD_stat : ∀ τ ∈ Set.Ico 0 T, D τ x_s = 0 := by
    refine stationary_extremum_of_solvesPlanarGradPDE (fun τ x htx ↦ hgrad τ x (hsub htx))
      (fun τ hτ ↦ (contDiffAt_slice_t (hD_cd (τ, x_s)
        (hsub ⟨hτ, rfl⟩))).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (contDiffAt_slice_t (contDiffAt_dt1 (n := 2)
        ((hD_cd (τ, x_s) (hsub ⟨hτ, rfl⟩)).of_le
          (by norm_num)))).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (contDiffAt_slice_t (hκ_cd (τ, x_s)
        (hsub ⟨hτ, rfl⟩))).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (contDiffAt_slice_t (hD_cd (τ, x_s)
        (hsub ⟨⟨hτ.1.le, hτ.2⟩, rfl⟩))).differentiableAt (by norm_num))
      (fun τ hτ ↦ (contDiffAt_slice_t (contDiffAt_dt1 (n := 2)
        ((hD_cd (τ, x_s) (hsub ⟨⟨hτ.1.le, hτ.2⟩, rfl⟩)).of_le
          (by norm_num)))).differentiableAt (by norm_num))
      hD0 hDt0
  have hκ0 : κ 0 x_s = 0 := by
    have hev : (fun y ↦ D 0 y) =ᶠ[𝓝 x_s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hx_s] with y hy
      have h0y : (fun z ↦ π 0 z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact (hic z hz).1
      dsimp only [D]; rw [dx1_apply, Filter.EventuallyEq.deriv_eq h0y, deriv_const]
    dsimp only [κ]; rw [dx1_apply, Filter.EventuallyEq.deriv_eq hev, deriv_const]
  have hκt0 : dt1 κ 0 x_s = α * deriv (deriv Ψ) x_s := by
    have hcomm : dt1 (dx1 D) 0 x_s = dx1 (dt1 D) 0 x_s :=
      dt1_dx1_comm ((hD_cd (0, x_s) h0S).of_le (by norm_num))
    have hev : (fun y ↦ dt1 D 0 y) =ᶠ[𝓝 x_s] fun y ↦ α * deriv Ψ y := by
      have htend : Tendsto (fun y : ℝ ↦ ((0 : ℝ), y)) (𝓝 x_s) (𝓝 ((0 : ℝ), x_s)) :=
        (continuous_const.prodMk continuous_id).tendsto x_s
      filter_upwards [hU.mem_nhds hx_s, htend (hS.mem_nhds h0S)] with y hyU hyS
      have hcomm_y : dt1 (dx1 π) 0 y = dx1 (dt1 π) 0 y :=
        dt1_dx1_comm ((hπ.contDiffAt (hS.mem_nhds hyS)).of_le (by norm_num))
      have hdt_y : (fun z ↦ dt1 π 0 z) =ᶠ[𝓝 y] fun z ↦ α * Ψ z := by
        filter_upwards [hU.mem_nhds hyU] with z hz
        exact (hic z hz).2
      dsimp only [D]
      rw [hcomm_y, dx1_apply, Filter.EventuallyEq.deriv_eq hdt_y, deriv_const_mul_field]
    dsimp only [κ]
    rw [hcomm, dx1_apply, Filter.EventuallyEq.deriv_eq hev, deriv_const_mul_field]
  have hderiv_all : ∀ τ ∈ Set.Ico 0 T,
      HasDerivAt (fun t ↦ κ t x_s) (dt1 κ τ x_s) τ ∧
        HasDerivAt (fun t ↦ dt1 κ t x_s) (2 * κ τ x_s ^ 2) τ := fun τ hτ ↦ by
    have hτS : (τ, x_s) ∈ S := hsub ⟨hτ, rfl⟩
    refine ⟨((contDiffAt_slice_t (hκ_cd (τ, x_s) hτS)).differentiableAt
        (by norm_num)).hasDerivAt, ?_⟩
    have heq := hcurv τ x_s hτS
    rw [hD_stat τ hτ, mul_zero, zero_mul, add_zero] at heq
    rw [← heq]
    exact ((contDiffAt_slice_t (hκt_cd (τ, x_s) hτS)).differentiableAt
      (by norm_num)).hasDerivAt
  rw [solvesCurvatureODEOn_iff]
  refine ⟨hT, hκ0, hκt0,
    fun τ hτ ↦ (hderiv_all τ hτ).1.continuousAt.continuousWithinAt,
    fun τ hτ ↦ (hderiv_all τ hτ).2.continuousAt.continuousWithinAt,
    (hderiv_all 0 (Set.left_mem_Ico.mpr hT)).1.hasDerivWithinAt,
    (hderiv_all 0 (Set.left_mem_Ico.mpr hT)).2.hasDerivWithinAt,
    fun τ hτ ↦ hderiv_all τ ⟨hτ.1.le, hτ.2⟩⟩

/-! ### Section 4: Full 1+1D PDE Finite-Time Blow-Up Theorems -/

/-- **1+1D planar PDE finite-time blow-up at minima** (`main.tex` Eqs. 570–585):
if $\pi \in C^4(S)$ solves $\partial_\tau^2 \pi = (\partial_x \pi)^2$ on $[0, T) \times U$ with
initial data $\pi(0, x) = 0$, $\partial_\tau \pi(0, x) = \alpha \Psi(x)$, and $x_s \in U$ is a
non-degenerate minimum of $\alpha \Psi$ ($\Psi'(x_s) = 0$, $c := \alpha \Psi''(x_s) > 0$), then
$T \le \tau_b(c)$, $\kappa(\tau, x_s) = \partial_x^2 \pi(\tau, x_s)$ agrees with the exact
minimum ODE solution on $[0, T)$, and if $T = \tau_b(c)$ then $\kappa(\tau, x_s) \to +\infty$
as $\tau \to \tau_b(c)^-$. -/
theorem planarPDE_min_finiteTime_blowup {α T x_s : ℝ} {Ψ : ℝ → ℝ}
    {π : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {U : Set ℝ}
    (hT : 0 < T) (hS : IsOpen S) (hU : IsOpen U) (hx_s : x_s ∈ U)
    (hsub : Set.Ico 0 T ×ˢ U ⊆ S)
    (hπ : ContDiffOn ℝ 4 (Function.uncurry π) S)
    (hsol : solvesPlanarPDE 0 1 π S)
    (hic : hasPlanarIC α Ψ π U)
    (hext : deriv Ψ x_s = 0)
    (hc : 0 < α * deriv (deriv Ψ) x_s) :
    let c := α * deriv (deriv Ψ) x_s
    let κ := dx1 (dx1 π)
    T ≤ blowupTime c ∧
      (∀ τ ∈ Set.Ico 0 T,
        κ τ x_s = universalCurvature c (τ + blowupTime c / 2) ∧
          dt1 κ τ x_s = deriv (universalCurvature c) (τ + blowupTime c / 2)) ∧
      (T = blowupTime c → Tendsto (fun τ ↦ κ τ x_s) (𝓝[<] blowupTime c) atTop) := by
  have hsub_pt : Set.Ico 0 T ×ˢ {x_s} ⊆ S :=
    (Set.prod_mono_right (Set.singleton_subset_iff.mpr hx_s)).trans hsub
  exact curvatureODE_min_unique_and_maxTime hc
    (curvature_at_extremum_solvesCurvatureODEOn hT hS hU hx_s hsub_pt hπ hsol hic hext)

/-- **1+1D planar PDE finite-time blow-up at maxima** (`main.tex` lines 587–592):
if $\pi \in C^4(S)$ solves $\partial_\tau^2 \pi = (\partial_x \pi)^2$ on $[0, T) \times U$ with
initial data $\pi(0, x) = 0$, $\partial_\tau \pi(0, x) = \alpha \Psi(x)$, and $x_s \in U$ is a
non-degenerate maximum of $\alpha \Psi$ ($\Psi'(x_s) = 0$, $\alpha \Psi''(x_s) = -c$ with $c > 0$),
then $T \le 2 \tau_b(c)$, $\kappa(\tau, x_s)$ agrees with the exact maximum ODE solution on
$[0, T)$ (flattening at $\tau_b(c)/2$ and switching sign at $\tau_b(c)$), and if
$T = 2 \tau_b(c)$ then $\kappa(\tau, x_s) \to +\infty$ as $\tau \to (2 \tau_b(c))^-$. -/
theorem planarPDE_max_finiteTime_blowup {α T x_s c : ℝ} {Ψ : ℝ → ℝ}
    {π : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {U : Set ℝ}
    (hT : 0 < T) (hS : IsOpen S) (hU : IsOpen U) (hx_s : x_s ∈ U)
    (hsub : Set.Ico 0 T ×ˢ U ⊆ S)
    (hπ : ContDiffOn ℝ 4 (Function.uncurry π) S)
    (hsol : solvesPlanarPDE 0 1 π S)
    (hic : hasPlanarIC α Ψ π U)
    (hext : deriv Ψ x_s = 0)
    (hc : 0 < c) (hc_eq : α * deriv (deriv Ψ) x_s = -c) :
    let κ := dx1 (dx1 π)
    T ≤ 2 * blowupTime c ∧
      (∀ τ ∈ Set.Ico 0 T,
        κ τ x_s = universalCurvature c (τ - blowupTime c / 2) ∧
          dt1 κ τ x_s = deriv (universalCurvature c) (τ - blowupTime c / 2)) ∧
      (blowupTime c / 2 < T →
        κ (blowupTime c / 2) x_s = -((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ∧
          dt1 κ (blowupTime c / 2) x_s = 0) ∧
      (blowupTime c < T →
        κ (blowupTime c) x_s = 0 ∧ dt1 κ (blowupTime c) x_s = c) ∧
      (T = 2 * blowupTime c → Tendsto (fun τ ↦ κ τ x_s) (𝓝[<] (2 * blowupTime c)) atTop) := by
  have hsub_pt : Set.Ico 0 T ×ˢ {x_s} ⊆ S :=
    (Set.prod_mono_right (Set.singleton_subset_iff.mpr hx_s)).trans hsub
  have hode := curvature_at_extremum_solvesCurvatureODEOn hT hS hU hx_s hsub_pt hπ hsol hic hext
  rw [hc_eq] at hode
  obtain ⟨hle, hagree, hblow⟩ := curvatureODE_max_unique_and_maxTime hc hode
  have hτb : 0 < blowupTime c := blowupTime_pos hc
  refine ⟨hle, hagree, ?_, ?_, hblow⟩
  · intro hhalf
    obtain ⟨h1, h2⟩ := hagree (blowupTime c / 2) ⟨by positivity, hhalf⟩
    rw [sub_self, universalCurvature_zero hc] at h1
    rw [sub_self, deriv_universalCurvature_zero hc] at h2
    exact ⟨h1, h2⟩
  · intro hfull
    obtain ⟨h1, h2⟩ := hagree (blowupTime c) ⟨hτb.le, hfull⟩
    have hdiff : blowupTime c - blowupTime c / 2 = blowupTime c / 2 := by ring
    rw [hdiff, universalCurvature_half_blowupTime hc] at h1
    rw [hdiff, deriv_universalCurvature_half_blowupTime hc] at h2
    exact ⟨h1, h2⟩

/-! ### Section 5: Worked Cosine Example, Linear Wave Limit, Hopf–Cole, and Non-Vacuity -/

/-- Scaling identity for the blow-up time: `blowupTime c = blowupTime 1 * c ^ (-(1 / 3 : ℝ))`
for `c > 0`. -/
theorem blowupTime_scale {c : ℝ} (hc : 0 < c) :
    blowupTime c = blowupTime 1 * c ^ (-(1 / 3 : ℝ)) := by
  rw [blowupTime_def, blowupTime_def, mul_one, mul_assoc]
  congr 1
  rw [show (3 / (4 * c) : ℝ) = (3 / 4 : ℝ) * c⁻¹ by ring,
    Real.mul_rpow (by norm_num) (inv_pos.mpr hc).le,
    ← Real.rpow_neg_one, ← Real.rpow_mul hc.le]
  ring_nf

/-- Cubed scaling identity for the blow-up time: `blowupTime c ^ 3 = blowupTime 1 ^ 3 / c` for
`c > 0`. -/
theorem blowupTime_pow_three {c : ℝ} (hc : 0 < c) :
    blowupTime c ^ 3 = blowupTime 1 ^ 3 / c := by
  rw [blowupTime_scale hc, mul_pow, ← Real.rpow_natCast (c ^ _) 3, ← Real.rpow_mul hc.le,
    show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]

/-- **Worked cosine example** (`main.tex` lines 606–608): for
$\Psi(x) = \cos(4\pi x / 2048)$ at the minimum $x_s = 512$, we have $\Psi'(512) = 0$,
$\Psi''(512) = (\pi / 512)^2 \in (3.76 \times 10^{-5}, 3.77 \times 10^{-5})$, and
$\tau_b(\Psi''(512)) \in (75.5, 76.5)$ (around $76.02$). -/
theorem cosine_worked_example :
    let Ψ : ℝ → ℝ := fun x ↦ Real.cos (4 * Real.pi * x / 2048)
    deriv Ψ 512 = 0 ∧
      deriv (deriv Ψ) 512 = (Real.pi / 512) ^ 2 ∧
      (3.76e-5 < deriv (deriv Ψ) 512 ∧ deriv (deriv Ψ) 512 < 3.77e-5) ∧
      (75.5 < blowupTime (deriv (deriv Ψ) 512) ∧
        blowupTime (deriv (deriv Ψ) 512) < 76.5) := by
  let Ψ : ℝ → ℝ := fun x ↦ Real.cos (4 * Real.pi * x / 2048)
  have hlin : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 4 * Real.pi * y / 2048) (Real.pi / 512) x :=
    fun x ↦ ((hasDerivAt_id' x).const_mul (Real.pi / 512)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring) |>.congr_deriv (by ring)
  have hd1 : ∀ x : ℝ, HasDerivAt Ψ (-(Real.pi / 512) * Real.sin (Real.pi * x / 512)) x :=
    fun x ↦ ((Real.hasDerivAt_cos _).comp x (hlin x) :
      HasDerivAt (fun y ↦ Real.cos (4 * Real.pi * y / 2048)) _ x).congr_deriv (by
      rw [show 4 * Real.pi * x / 2048 = Real.pi * x / 512 by ring]; ring)
  have hderiv1 : deriv Ψ = fun x ↦ -(Real.pi / 512) * Real.sin (Real.pi * x / 512) :=
    funext fun x ↦ (hd1 x).deriv
  have hderiv512 : deriv Ψ 512 = 0 := by
    rw [hderiv1]; dsimp only
    rw [show Real.pi * (512 : ℝ) / 512 = Real.pi by ring, Real.sin_pi, mul_zero]
  have hd2 : HasDerivAt (deriv Ψ)
      (-((Real.pi / 512) ^ 2) * Real.cos (Real.pi * 512 / 512)) 512 := by
    rw [hderiv1]
    have hlin2 : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 512) (Real.pi / 512) 512 :=
      ((hasDerivAt_id' 512).const_mul (Real.pi / 512)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by ring) |>.congr_deriv (by ring)
    have hs : HasDerivAt (fun y ↦ Real.sin (Real.pi * y / 512))
        (Real.cos (Real.pi * 512 / 512) * (Real.pi / 512)) 512 :=
      (Real.hasDerivAt_sin _).comp 512 hlin2
    exact (hs.const_mul (-(Real.pi / 512))).congr_deriv (by ring)
  have hderiv2 : deriv (deriv Ψ) 512 = (Real.pi / 512) ^ 2 := by
    rw [hd2.deriv, show Real.pi * (512 : ℝ) / 512 = Real.pi by ring, Real.cos_pi]; ring
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hc_pos : 0 < (Real.pi / 512) ^ 2 := sq_pos_of_pos (div_pos Real.pi_pos (by norm_num))
  have hc_lo : ((3.1415 : ℝ) / 512) ^ 2 < (Real.pi / 512) ^ 2 := by gcongr
  have hc_hi : (Real.pi / 512) ^ 2 < ((3.1416 : ℝ) / 512) ^ 2 := by gcongr
  obtain ⟨hb1_lo, hb1_hi⟩ := blowupTime_one_bounds
  have hτ_pos : 0 < blowupTime ((Real.pi / 512) ^ 2) := blowupTime_pos hc_pos
  have hpow : blowupTime ((Real.pi / 512) ^ 2) ^ 3 =
      blowupTime 1 ^ 3 / (Real.pi / 512) ^ 2 := blowupTime_pow_three hc_pos
  have hb1_cube_lo : (2.54 : ℝ) ^ 3 < blowupTime 1 ^ 3 :=
    (pow_lt_pow_iff_left₀ (by norm_num) (by linarith) (by norm_num)).mpr hb1_lo
  have hb1_cube_hi : blowupTime 1 ^ 3 < (2.56 : ℝ) ^ 3 :=
    (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mpr hb1_hi
  have hcube_lo : (75.5 : ℝ) ^ 3 < blowupTime ((Real.pi / 512) ^ 2) ^ 3 := by
    rw [hpow, lt_div_iff₀ hc_pos]
    have hnum : (75.5 : ℝ) ^ 3 * ((3.1416 : ℝ) / 512) ^ 2 < (2.54 : ℝ) ^ 3 := by norm_num
    nlinarith
  have hcube_hi : blowupTime ((Real.pi / 512) ^ 2) ^ 3 < (76.5 : ℝ) ^ 3 := by
    rw [hpow, div_lt_iff₀ hc_pos]
    have hnum : (2.56 : ℝ) ^ 3 < (76.5 : ℝ) ^ 3 * ((3.1415 : ℝ) / 512) ^ 2 := by norm_num
    nlinarith
  refine ⟨hderiv512, hderiv2, ⟨hderiv2 ▸ lt_trans (by norm_num) hc_lo,
    hderiv2 ▸ hc_hi.trans (by norm_num)⟩, ?_, ?_⟩
  · rw [hderiv2]; exact (pow_lt_pow_iff_left₀ (by norm_num) hτ_pos.le (by norm_num)).mp hcube_lo
  · rw [hderiv2]; exact (pow_lt_pow_iff_left₀ hτ_pos.le (by norm_num) (by norm_num)).mp hcube_hi

/-- **Linear wave limit** (`main.tex` line 610): for $\alpha = 0$, any $C^2$ traveling wave
$\pi(\tau, x) = f(x - c_s \tau)$ solves `solvesPlanarPDE (c_s ^ 2) 0`. -/
theorem linearWave_solvesPlanarPDE (c_s : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    solvesPlanarPDE (c_s ^ 2) 0 (fun τ x ↦ f (x - c_s * τ)) Set.univ := by
  intro τ x _
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable one_ne_zero
  have ht1 : ∀ t, dt1 (fun s y ↦ f (y - c_s * s)) t x = -c_s * deriv f (x - c_s * t) := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ x - c_s * s) (-c_s) t := by
      simpa using ((hasDerivAt_id t).const_mul c_s).const_sub x
    have hc : HasDerivAt (fun s : ℝ ↦ f (x - c_s * s)) (deriv f (x - c_s * t) * (-c_s)) t :=
      (hf1 (x - c_s * t)).hasDerivAt.comp t hlin
    rw [dt1_apply, hc.deriv]; ring
  have ht2 : dt1 (dt1 (fun s y ↦ f (y - c_s * s))) τ x =
      c_s ^ 2 * deriv (deriv f) (x - c_s * τ) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ x - c_s * s) (-c_s) τ := by
      simpa using ((hasDerivAt_id τ).const_mul c_s).const_sub x
    have hc : HasDerivAt (fun t ↦ deriv f (x - c_s * t))
        (deriv (deriv f) (x - c_s * τ) * (-c_s)) τ := (hf2 _).hasDerivAt.comp τ hlin
    rw [dt1_apply, show (fun t ↦ dt1 (fun s y ↦ f (y - c_s * s)) t x) =
      fun t ↦ -c_s * deriv f (x - c_s * t) from funext ht1, (hc.const_mul (-c_s)).deriv]; ring
  have hx1 : ∀ y, dx1 (fun s z ↦ f (z - c_s * s)) τ y = deriv f (y - c_s * τ) := fun y ↦ by
    have hc : HasDerivAt (fun z : ℝ ↦ f (z - c_s * τ)) (deriv f (y - c_s * τ) * 1) y :=
      (hf1 _).hasDerivAt.comp y ((hasDerivAt_id y).sub_const _)
    rw [dx1_apply, hc.deriv, mul_one]
  have hx2 : dx1 (dx1 (fun s z ↦ f (z - c_s * s))) τ x = deriv (deriv f) (x - c_s * τ) := by
    have hc : HasDerivAt (fun z ↦ deriv f (z - c_s * τ)) (deriv (deriv f) (x - c_s * τ) * 1) x :=
      (hf2 _).hasDerivAt.comp x ((hasDerivAt_id x).sub_const _)
    rw [dx1_apply, show dx1 (fun s z ↦ f (z - c_s * s)) τ =
      fun y ↦ deriv f (y - c_s * τ) from funext hx1, hc.deriv, mul_one]
  rw [ht2, hx2, zero_mul, add_zero]

/-- **Global 1+1D Hopf–Cole exact solution** (`main.tex` Eq. 622): for $c_s \neq 0$,
$\alpha \neq 0$, and any $C : \mathbb{R}$,
$$\pi(\tau, x) = \frac{c_s^2}{\alpha}\left(\ln\cosh\frac{C x}{c_s} + \frac{1}{2} C^2 \tau^2\right)$$
solves `solvesPlanarPDE (c_s ^ 2) α π Set.univ` globally on $\mathbb{R} \times \mathbb{R}$. -/
theorem planarHopfCole_solvesPlanarPDE {c_s α : ℝ} (hc : c_s ≠ 0) (hα : α ≠ 0) (C : ℝ) :
    solvesPlanarPDE (c_s ^ 2) α
      (fun τ x ↦ (c_s ^ 2 / α) * (Real.log (Real.cosh (C * x / c_s)) + (1 / 2) * C ^ 2 * τ ^ 2))
      Set.univ := by
  intro τ x _
  let π : ℝ → ℝ → ℝ :=
    fun t y ↦ (c_s ^ 2 / α) * (Real.log (Real.cosh (C * y / c_s)) + (1 / 2) * C ^ 2 * t ^ 2)
  have ht1 : ∀ t, dt1 π t x = (c_s ^ 2 / α) * (C ^ 2 * t) := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * C ^ 2 * s ^ 2)
        ((1 / 2) * C ^ 2 * (2 * t)) t :=
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * C ^ 2)).congr_deriv (by ring)
    have hd := (hp.const_add (Real.log (Real.cosh (C * x / c_s)))).const_mul (c_s ^ 2 / α)
    rw [dt1_apply, show (fun s ↦ π s x) = fun s ↦
      (c_s ^ 2 / α) * (Real.log (Real.cosh (C * x / c_s)) + 1 / 2 * C ^ 2 * s ^ 2) from rfl,
      hd.deriv]; ring
  have ht2 : dt1 (dt1 π) τ x = (c_s ^ 2 / α) * C ^ 2 := by
    have hd : HasDerivAt (fun t ↦ (c_s ^ 2 / α) * (C ^ 2 * t)) ((c_s ^ 2 / α) * C ^ 2) τ := by
      simpa using (((hasDerivAt_id τ).const_mul (C ^ 2)).const_mul (c_s ^ 2 / α))
    rw [dt1_apply, show (fun t ↦ dt1 π t x) = fun t ↦ (c_s ^ 2 / α) * (C ^ 2 * t) from
      funext ht1, hd.deriv]
  have hlin : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ C * z / c_s) (C / c_s) y := fun y ↦
    ((hasDerivAt_id' y).const_mul (C / c_s)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by ring) |>.congr_deriv (by ring)
  have hx1 : ∀ y, dx1 π τ y = (c_s * C / α) * Real.tanh (C * y / c_s) := fun y ↦ by
    have hlc : HasDerivAt (fun z : ℝ ↦ Real.log (Real.cosh (C * z / c_s)))
        (Real.tanh (C * y / c_s) * (C / c_s)) y := (Real.hasDerivAt_log_cosh _).comp y (hlin y)
    rw [dx1_apply, ((hlc.add_const ((1 / 2) * C ^ 2 * τ ^ 2)).const_mul (c_s ^ 2 / α)).deriv]
    field_simp [hc, hα]
  have hx2 : dx1 (dx1 π) τ x = (C ^ 2 / α) * (1 - Real.tanh (C * x / c_s) ^ 2) := by
    have htanh : HasDerivAt (fun y : ℝ ↦ Real.tanh (C * y / c_s))
        ((1 / Real.cosh (C * x / c_s) ^ 2) * (C / c_s)) x :=
      (Real.hasDerivAt_tanh _).comp x (hlin x)
    rw [dx1_apply, show dx1 π τ = fun y ↦ (c_s * C / α) * Real.tanh (C * y / c_s) from
      funext hx1, (htanh.const_mul (c_s * C / α)).deriv, ← Real.one_sub_tanh_sq (C * x / c_s)]
    field_simp [hc, hα]
  change dt1 (dt1 π) τ x = c_s ^ 2 * dx1 (dx1 π) τ x + α * dx1 π τ x ^ 2
  rw [ht2, hx2, hx1 x]; field_simp [hc, hα]; ring

private lemma contDiffOn_universalCurvature (c : ℝ) (hc : 0 < c) :
    ContDiffOn ℝ 4 (universalCurvature c)
      (Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) := by
  let I : Set ℝ := Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)
  let U := universalCurvature c
  have hU_diff : DifferentiableOn ℝ U I := fun s hs ↦
    (hasDerivAt_universalCurvature hc hs).differentiableAt.differentiableWithinAt
  have hU'_diff : DifferentiableOn ℝ (deriv U) I := fun s hs ↦
    (hasDerivAt_deriv_universalCurvature hc hs).differentiableAt.differentiableWithinAt
  have hU''_eq : EqOn (deriv (deriv U)) (fun s ↦ 2 * U s ^ 2) I :=
    fun s hs ↦ (hasDerivAt_deriv_universalCurvature hc hs).deriv
  have hU''_cd0 : ContDiffOn ℝ 0 (deriv (deriv U)) I :=
    (contDiffOn_zero.mpr (continuousOn_const.mul (hU_diff.continuousOn.pow 2))).congr hU''_eq
  have hU'_cd1 : ContDiffOn ℝ 1 (deriv U) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨hU'_diff, by simp, hU''_cd0⟩
  have hU_cd2 : ContDiffOn ℝ 2 U I :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨hU_diff, by simp, hU'_cd1⟩
  have hU''_cd2 : ContDiffOn ℝ 2 (deriv (deriv U)) I :=
    (contDiffOn_const.mul (hU_cd2.pow 2)).congr hU''_eq
  have hU'_cd3 : ContDiffOn ℝ 3 (deriv U) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨hU'_diff, by simp, hU''_cd2⟩
  exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨hU_diff, by simp, hU'_cd3⟩

/-- **Joint non-vacuity witness**: constructs a genuine non-constant $C^4$ quadratic blow-up
solution $\pi(\tau, x) = \frac{1}{2} U(\tau + \tau_b(1)/2) x^2$ (`main.tex` footnote 2)
satisfying all hypotheses and conclusions of `solvesPlanarPDE`, `hasPlanarIC`,
`solvesPlanarGradPDE`, `solvesPlanarCurvaturePDE`, `stationary_extremum_of_solvesPlanarGradPDE`,
and `planarPDE_min_finiteTime_blowup` at $T = \tau_b(1)$, together with a global non-singular
Hopf–Cole solution for $c_s^2 = 1$, $\alpha = 1$. -/
theorem planarPDE_joint_nonvacuity_witness :
    ∃ (S : Set (ℝ × ℝ)) (U : Set ℝ) (π : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ) (x_s T : ℝ),
      IsOpen S ∧ IsOpen U ∧ 0 < T ∧ x_s ∈ U ∧ Set.Ico 0 T ×ˢ U ⊆ S ∧
      ContDiffOn ℝ 4 (Function.uncurry π) S ∧
      solvesPlanarPDE 0 1 π S ∧ hasPlanarIC 1 Ψ π U ∧
      solvesPlanarGradPDE (dx1 π) S ∧
      solvesPlanarCurvaturePDE (dx1 (dx1 π)) (dx1 π) S ∧
      deriv Ψ x_s = 0 ∧ 0 < deriv (deriv Ψ) x_s ∧ T = blowupTime (1 * deriv (deriv Ψ) x_s) ∧
      (∀ τ ∈ Set.Ico 0 T, dx1 π τ x_s = 0) ∧
      Tendsto (fun τ ↦ dx1 (dx1 π) τ x_s) (𝓝[<] T) atTop ∧
      (∃ πHC : ℝ → ℝ → ℝ, solvesPlanarPDE 1 1 πHC Set.univ ∧ dx1 (dx1 πHC) 0 0 ≠ 0) := by
  let T := blowupTime 1
  have hT : 0 < T := blowupTime_pos one_pos
  let S : Set (ℝ × ℝ) := Set.Ioo (-(2 * T)) T ×ˢ Set.univ
  let π : ℝ → ℝ → ℝ := fun τ x ↦ universalCurvature 1 (τ + T / 2) * x ^ 2 / 2
  let Ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hsub : Set.Ico 0 T ×ˢ (Set.univ : Set ℝ) ⊆ S := fun ⟨τ, x⟩ ⟨hτ, _⟩ ↦
    ⟨⟨by linarith [hτ.1], hτ.2⟩, Set.mem_univ x⟩
  have hcd_shift : ContDiffOn ℝ 4 (fun p : ℝ × ℝ ↦ universalCurvature 1 (p.1 + T / 2)) S :=
    (contDiffOn_universalCurvature 1 one_pos).comp (contDiff_fst.add contDiff_const).contDiffOn
      fun p hp ↦ ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hπ_cd : ContDiffOn ℝ 4 (Function.uncurry π) S :=
    ((hcd_shift.mul (contDiff_snd.pow 2).contDiffOn).div_const 2).congr fun ⟨τ, x⟩ _ ↦ rfl
  have hdx1 : ∀ τ x, dx1 π τ x = universalCurvature 1 (τ + T / 2) * x := fun τ x ↦ by
    have hd : HasDerivAt (π τ) (universalCurvature 1 (τ + T / 2) * x) x :=
      (((hasDerivAt_pow 2 x).const_mul (universalCurvature 1 (τ + T / 2))).div_const 2).congr_deriv
        (by ring)
    rw [dx1_apply, hd.deriv]
  have hdx2 : ∀ τ x, dx1 (dx1 π) τ x = universalCurvature 1 (τ + T / 2) := fun τ x ↦ by
    have hd : HasDerivAt (fun y ↦ universalCurvature 1 (τ + T / 2) * y)
        (universalCurvature 1 (τ + T / 2)) x := by
      simpa using (hasDerivAt_id x).const_mul (universalCurvature 1 (τ + T / 2))
    rw [dx1_apply, show dx1 π τ = fun y ↦ universalCurvature 1 (τ + T / 2) * y from
      funext (hdx1 τ), hd.deriv]
  have hdt1 : ∀ τ ∈ Set.Ioo (-(2 * T)) T, ∀ x : ℝ,
      dt1 π τ x = deriv (universalCurvature 1) (τ + T / 2) * x ^ 2 / 2 := fun τ hτ x ↦ by
    have hs : τ + T / 2 ∈ Set.Ioo (-(3 / 2 * T)) (3 / 2 * T) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd_shift : HasDerivAt (fun t ↦ universalCurvature 1 (t + T / 2))
        (deriv (universalCurvature 1) (τ + T / 2) * 1) τ :=
      (hasDerivAt_universalCurvature one_pos hs).comp τ ((hasDerivAt_id' τ).add_const (T / 2))
    rw [dt1_apply, ((hd_shift.mul_const (x ^ 2)).div_const 2).deriv]; ring
  have hsol : solvesPlanarPDE 0 1 π S := fun τ x htx ↦ by
    have hs : τ + T / 2 ∈ Set.Ioo (-(3 / 2 * T)) (3 / 2 * T) :=
      ⟨by linarith [htx.1.1], by linarith [htx.1.2]⟩
    have hev : (fun t ↦ dt1 π t x) =ᶠ[𝓝 τ]
        fun t ↦ deriv (universalCurvature 1) (t + T / 2) * x ^ 2 / 2 :=
      eventually_of_mem (isOpen_Ioo.mem_nhds htx.1) fun t ht ↦ hdt1 t ht x
    have hd_shift : HasDerivAt (fun t ↦ deriv (universalCurvature 1) (t + T / 2))
        (2 * universalCurvature 1 (τ + T / 2) ^ 2 * 1) τ := by
      simpa [Function.comp_def] using (hasDerivAt_deriv_universalCurvature one_pos hs).comp τ
        ((hasDerivAt_id' τ).add_const (T / 2))
    rw [dt1_apply, Filter.EventuallyEq.deriv_eq hev,
      ((hd_shift.mul_const (x ^ 2)).div_const 2).deriv, hdx1 τ x, hdx2 τ x]; ring
  have hic : hasPlanarIC 1 Ψ π Set.univ := fun x _ ↦ ⟨by
    dsimp only [π]; rw [zero_add, universalCurvature_half_blowupTime one_pos]; ring, by
    rw [hdt1 0 ⟨by linarith, hT⟩ x, zero_add, deriv_universalCurvature_half_blowupTime one_pos]
    dsimp only [Ψ]; ring⟩
  have hΨ1 : deriv Ψ 0 = 0 := by simp [Ψ]
  have hΨ2 : deriv (deriv Ψ) 0 = 1 := by
    rw [show deriv Ψ = id from funext fun x ↦
      (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring) : HasDerivAt Ψ x x).deriv]
    exact (hasDerivAt_id (0 : ℝ)).deriv
  have hgrad := solvesPlanarGradPDE_of_solvesPlanarPDE hS (hπ_cd.of_le (by norm_num)) hsol
  have hD_cd : ContDiffOn ℝ 3 (Function.uncurry (dx1 π)) S := fun p hp ↦
    (contDiffAt_dx1 (hπ_cd.contDiffAt (hS.mem_nhds hp))).contDiffWithinAt
  have hcurv := solvesPlanarCurvaturePDE_of_solvesPlanarGradPDE hS hD_cd hgrad
  have hmin := planarPDE_min_finiteTime_blowup hT hS isOpen_univ (Set.mem_univ (0 : ℝ)) hsub
    hπ_cd hsol hic hΨ1 (by rw [hΨ2]; norm_num)
  let πHC : ℝ → ℝ → ℝ := fun τ x ↦
    ((1 : ℝ) ^ 2 / 1) * (Real.log (Real.cosh (1 * x / 1)) + (1 / 2) * (1 : ℝ) ^ 2 * τ ^ 2)
  have hHC_sol : solvesPlanarPDE 1 1 πHC Set.univ := by
    simpa [πHC] using
      planarHopfCole_solvesPlanarPDE (c_s := 1) (α := 1) one_ne_zero one_ne_zero 1
  have hHC_curv : dx1 (dx1 πHC) 0 0 ≠ 0 := by
    have h1 : ∀ y, dx1 πHC 0 y = Real.tanh y := fun y ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ (1 : ℝ) * z / 1) 1 y := by simpa using hasDerivAt_id' y
      have hlc : HasDerivAt (fun z : ℝ ↦ Real.log (Real.cosh (1 * z / 1)))
          (Real.tanh (1 * y / 1) * 1) y := (Real.hasDerivAt_log_cosh _).comp y hlin
      have hd := (hlc.add_const ((1 / 2) * (1 : ℝ) ^ 2 * 0 ^ 2)).const_mul ((1 : ℝ) ^ 2 / 1)
      rw [dx1_apply, hd.deriv]; simp
    rw [dx1_apply, show dx1 πHC 0 = Real.tanh from funext h1, (Real.hasDerivAt_tanh 0).deriv,
      Real.cosh_zero]; norm_num
  refine ⟨S, Set.univ, π, Ψ, 0, T, hS, isOpen_univ, hT, Set.mem_univ 0, hsub, hπ_cd, hsol, hic,
    hgrad, hcurv, hΨ1, by rw [hΨ2]; norm_num, by rw [hΨ2, mul_one],
    fun τ _ ↦ by rw [hdx1 τ 0, mul_zero], ?_, ⟨πHC, hHC_sol, hHC_curv⟩⟩
  have hblow := hmin.2.2 (by rw [hΨ2, mul_one]); rwa [hΨ2, mul_one] at hblow

end Papers.arxiv_2204_13098
