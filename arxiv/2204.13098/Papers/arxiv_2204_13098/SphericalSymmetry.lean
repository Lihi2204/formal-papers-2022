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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Spherically Symmetric $k$-Essence Dynamics in Conformal Cosmology

This module formalizes the radial calculus, PDE reduction, matter-domination simplification,
and extremum separation of Section 4.1 (`Spherically`, lines 413–461) of Hassani, Adamek, Kunz,
Shi, and Wittwer, *"A new instability in clustering dark energy?"* (`arXiv:2204.13098v1`), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Asymptotics, the exact
$\Psi_2 < 0$ solution, scaling invariance, and the spherical Hopf–Cole solution (lines 462–502)
are formalized in `Papers/arxiv_2204_13098/SphericalHopfCole.lean`.

## Main definitions and results

* `hasGradientAt_comp_norm`, `spaceGrad_radial`, `inner_spaceGrad_radial`, `spaceLapl_radial`,
  `spaceDiv_radial_gradCube`: radial gradient, Laplacian, and cubic-gradient divergence formulas
  on `EuclideanSpace ℝ (Fin 3)` away from the origin.
* `solvesSecondOrderKessenceSmallCs`, `solvesSphericalPDE`,
  `solvesSecondOrderKessenceSmallCs_radial_iff_solvesSphericalPDE`: reduction of the small-$c_s^2$
  3D PDE to the 1+1D spherical PDE Eq. (4.3) in $e$-fold time $N$ and radius $r = \|x\|$.
* `hubbleSq`, `hubble`, `deriv_log_hubble_eq`, `solvesLinearPsiODE`, `solvesSphericalPDEMatter`,
  `solvesSphericalPDE_matterDom_iff`, `linear_eq_matterDom`, `linearizedMatterODE_decay`:
  late-time Hubble evolution, linear potential ODE Eq. (4.6), matter-domination reduction
  Eq. (4.7), and linear stability for $w < 0$.
* `potentialQuad`, `piTildeAnsatz`, `solvesEpsilon0ODE`, `solvesEpsilon2ODE`,
  `piTildeAnsatz_solvesSphericalPDEMatter_iff`: bidirectional separation near a potential extremum
  into the coupled ODEs Eqs. (4.10)–(4.11).
-/

namespace Papers.arxiv_2204_13098

open InnerProductSpace Topology Filter
open scoped Gradient Laplacian

public section

/-! ### 1. 3D Radial Calculus on `EuclideanSpace ℝ (Fin 3)` -/

private lemma contDiffAt_deriv_of_two {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 f r) :
    HasDerivAt (deriv f) (deriv (deriv f) r) r :=
  ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt

/-- Gradient of the Euclidean norm away from the origin. -/
theorem hasGradientAt_norm_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : E} (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (TauCeti.hasFDerivAt_norm_of_ne hx).congr_fderiv ?_
  ext v
  simp

/-- Chain rule for the gradient of a radial function `y ↦ f ‖y‖` away from the origin. -/
theorem hasGradientAt_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : ℝ → ℝ} {df : ℝ} {x : E}
    (hf : HasDerivAt f df ‖x‖) (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ f ‖y‖) ((df / ‖x‖) • x) x := by
  have hc := hf.comp_hasGradientAt (hasGradientAt_norm_of_ne hx)
  rwa [smul_smul, ← div_eq_mul_inv] at hc

/-- Spatial gradient of a radial field `f t ‖y‖` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem spaceGrad_radial {f : ℝ → ℝ → ℝ} {df : ℝ} {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : HasDerivAt (f τ) df ‖x‖) (hx : x ≠ 0) :
    spaceGrad (fun t y ↦ f t ‖y‖) τ x = (df / ‖x‖) • x := by
  rw [spaceGrad_apply]
  exact (hasGradientAt_comp_norm hf hx).gradient

/-- Inner product of spatial gradients of two radial fields away from the origin. -/
theorem inner_spaceGrad_radial {f g : ℝ → ℝ → ℝ} {df dg : ℝ} {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : HasDerivAt (f τ) df ‖x‖)
    (hg : HasDerivAt (g τ) dg ‖x‖) (hx : x ≠ 0) :
    ⟪spaceGrad (fun t y ↦ f t ‖y‖) τ x, spaceGrad (fun t y ↦ g t ‖y‖) τ x⟫_ℝ = df * dg := by
  rw [spaceGrad_radial hf hx, spaceGrad_radial hg hx, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

/-- Spatial Laplacian of a $C^2$ radial field `f t ‖y‖` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem spaceLapl_radial {f : ℝ → ℝ → ℝ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 (f τ) ‖x‖) (hx : x ≠ 0) :
    spaceLapl (fun t y ↦ f t ‖y‖) τ x =
      deriv (deriv (f τ)) ‖x‖ + 2 * deriv (f τ) ‖x‖ / ‖x‖ := by
  rw [spaceLapl_apply, hf.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
  norm_num

/-- Divergence of the cubic gradient field `⟪∇F, ∇F⟫ • ∇F` for a $C^2$ radial field
`F t y = f t ‖y‖` away from the origin. -/
theorem spaceDiv_radial_gradCube {f : ℝ → ℝ → ℝ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 (f τ) ‖x‖) (hx : x ≠ 0) :
    spaceDiv (fun t y ↦
      ⟪spaceGrad (fun s z ↦ f s ‖z‖) t y, spaceGrad (fun s z ↦ f s ‖z‖) t y⟫_ℝ •
        spaceGrad (fun s z ↦ f s ‖z‖) t y) τ x =
      deriv (f τ) ‖x‖ ^ 2 *
        (2 * deriv (f τ) ‖x‖ + 3 * ‖x‖ * deriv (deriv (f τ)) ‖x‖) / ‖x‖ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let F : ℝ → E → ℝ := fun s z ↦ f s ‖z‖
  have hne : ∀ᶠ y : E in 𝓝 x, y ≠ 0 := eventually_ne_nhds hx
  have hdiff_ev : ∀ᶠ r in 𝓝 ‖x‖, DifferentiableAt ℝ (f τ) r :=
    hf.eventually_differentiableAt (by norm_num)
  have htend_norm : Tendsto (fun y : E ↦ ‖y‖) (𝓝 x) (𝓝 ‖x‖) :=
    continuous_norm.continuousAt.tendsto
  have heq :
      (fun y : E ↦ ⟪spaceGrad F τ y, spaceGrad F τ y⟫_ℝ • spaceGrad F τ y) =ᶠ[𝓝 x]
      (fun y : E ↦ (deriv (f τ) ‖y‖ ^ 3 / ‖y‖) • y) := by
    filter_upwards [hne, htend_norm hdiff_ev] with y hy hyd
    rw [spaceGrad_radial hyd.hasDerivAt hy, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, smul_smul]
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    congr 1
    field_simp
  rw [spaceDiv_congr_nhds (G := fun _ y ↦ (deriv (f τ) ‖y‖ ^ 3 / ‖y‖) • y) heq]
  have hd1 : HasDerivAt (f τ) (deriv (f τ) ‖x‖) ‖x‖ :=
    (hf.differentiableAt two_ne_zero).hasDerivAt
  have hd2 : HasDerivAt (deriv (f τ)) (deriv (deriv (f τ)) ‖x‖) ‖x‖ :=
    contDiffAt_deriv_of_two hf
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let g : ℝ → ℝ := fun r ↦ deriv (f τ) r ^ 3 / r
  let dg : ℝ :=
    (3 * deriv (f τ) ‖x‖ ^ 2 * deriv (deriv (f τ)) ‖x‖ * ‖x‖ - deriv (f τ) ‖x‖ ^ 3) / ‖x‖ ^ 2
  have hdg : HasDerivAt g dg ‖x‖ := by
    have hp : HasDerivAt (fun r ↦ deriv (f τ) r ^ 3)
        (3 * deriv (f τ) ‖x‖ ^ 2 * deriv (deriv (f τ)) ‖x‖) ‖x‖ := by
      have h := (hasDerivAt_pow 3 (deriv (f τ) ‖x‖)).comp ‖x‖ hd2
      simpa [Function.comp_def] using h
    have hd_num : DifferentiableAt ℝ (fun r ↦ deriv (f τ) r ^ 3) ‖x‖ := hp.differentiableAt
    have hd_r : DifferentiableAt ℝ (fun r : ℝ ↦ r) ‖x‖ := differentiableAt_id
    have hdiff : DifferentiableAt ℝ g ‖x‖ := hd_num.div hd_r hnorm
    have hval : deriv g ‖x‖ = dg := by
      rw [show g = fun r ↦ deriv (f τ) r ^ 3 / r from rfl,
        deriv_fun_div hd_num hd_r hnorm, hp.deriv, deriv_id'']
      dsimp only [dg]; ring
    exact hval ▸ hdiff.hasDerivAt
  have hnorm_fd : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
    TauCeti.hasFDerivAt_norm_of_ne hx
  have hg_fd : HasFDerivAt (fun y : E ↦ g ‖y‖) ((dg / ‖x‖) • innerSL ℝ x) x := by
    have hc := hdg.comp_hasFDerivAt x hnorm_fd
    rwa [smul_smul, ← div_eq_mul_inv] at hc
  let T : E →L[ℝ] E :=
    ((dg / ‖x‖) • innerSL ℝ x).smulRight x + g ‖x‖ • ContinuousLinearMap.id ℝ E
  have hd_id : DifferentiableAt ℝ (fun y : E ↦ y) x := differentiableAt_id
  have hfd_smul : fderiv ℝ (fun y : E ↦ g ‖y‖ • y) x = T := by
    rw [fderiv_fun_smul hg_fd.differentiableAt hd_id, hg_fd.fderiv, fderiv_fun_id, add_comm]
  rw [spaceDiv_apply]
  change LinearMap.trace ℝ E (fderiv ℝ (fun y : E ↦ g ‖y‖ • y) x : E →ₗ[ℝ] E) = _
  rw [hfd_smul]
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, ⟪b i, (T : E →ₗ[ℝ] E) (b i)⟫_ℝ =
      (dg / ‖x‖) * ⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ + g ‖x‖ * ⟪b i, b i⟫_ℝ := by
    intro i
    change ⟪b i, T (b i)⟫_ℝ = _
    dsimp only [T]
    rw [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
      coe_innerSL_apply, show (ContinuousLinearMap.id ℝ E) (b i) = b i from rfl, smul_eq_mul,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ i, (dg / ‖x‖) * ⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ = (dg / ‖x‖) * ‖x‖ ^ 2 := by
    rw [← b.sum_sq_inner_left x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (b i) x]; ring
  have h2 : ∑ i, g ‖x‖ * ⟪b i, b i⟫_ℝ = 3 * g ‖x‖ := by
    simp_rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [E]
    rw [finrank_euclideanSpace_fin, nsmul_eq_mul]
    norm_num
  rw [h1, h2]
  dsimp only [g, dg]
  field_simp
  ring

/-! ### 2. Spherical PDE Reduction (Eqs. (4.1)–(4.3)) -/

/-- Left-hand side of the small-$c_s^2$ second-order $k$-essence PDE (`main.tex` lines 418–423),
keeping $c_s^2$ strictly in the $-c_s^2 \nabla^2 \pi$ restoring force and setting $\Phi = \Psi$. -/
noncomputable def secondOrderSmallCsLHS (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dt (dt π) τ x
    + H τ * (1 - 3 * w) * dt π τ x
    + (deriv H τ - 3 * w * H τ ^ 2) * π τ x
    - dt Ψ τ x
    + 3 * H τ * w * Ψ τ x
    - c_s2 * spaceLapl π τ x

/-- Unapplied definitional equality for `secondOrderSmallCsLHS`. -/
theorem secondOrderSmallCsLHS_def :
    secondOrderSmallCsLHS = fun w c_s2 H Ψ π τ x ↦
      dt (dt π) τ x
        + H τ * (1 - 3 * w) * dt π τ x
        + (deriv H τ - 3 * w * H τ ^ 2) * π τ x
        - dt Ψ τ x
        + 3 * H τ * w * Ψ τ x
        - c_s2 * spaceLapl π τ x := by rfl

/-- Pointwise evaluation of `secondOrderSmallCsLHS`. -/
@[simp]
theorem secondOrderSmallCsLHS_apply (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    secondOrderSmallCsLHS w c_s2 H Ψ π τ x =
      dt (dt π) τ x
        + H τ * (1 - 3 * w) * dt π τ x
        + (deriv H τ - 3 * w * H τ ^ 2) * π τ x
        - dt Ψ τ x
        + 3 * H τ * w * Ψ τ x
        - c_s2 * spaceLapl π τ x := by rfl

/-- Nonlinear right-hand side of the small-$c_s^2$ second-order $k$-essence PDE
(`main.tex` lines 418–423) with $c_s^2$ neglected in the nonlinear coefficients and $\Phi = \Psi$.
-/
noncomputable def secondOrderSmallCsRHS (w : ℝ) (H : ℝ → ℝ)
    (Ψ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(H τ / 2) * (3 * w - 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
    + 2 * ⟪spaceGrad π τ x, spaceGrad (dt π) τ x⟫_ℝ
    + (dt π τ x + H τ * π τ x - Ψ τ x) * spaceLapl π τ x
    - ⟪spaceGrad Ψ τ x, spaceGrad π τ x⟫_ℝ
    - (1 / 2) * spaceDiv
        (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x

/-- Unapplied definitional equality for `secondOrderSmallCsRHS`. -/
theorem secondOrderSmallCsRHS_def :
    secondOrderSmallCsRHS = fun w H Ψ π τ x ↦
      -(H τ / 2) * (3 * w - 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
        + 2 * ⟪spaceGrad π τ x, spaceGrad (dt π) τ x⟫_ℝ
        + (dt π τ x + H τ * π τ x - Ψ τ x) * spaceLapl π τ x
        - ⟪spaceGrad Ψ τ x, spaceGrad π τ x⟫_ℝ
        - (1 / 2) * spaceDiv
            (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x := by rfl

/-- Pointwise evaluation of `secondOrderSmallCsRHS`. -/
@[simp]
theorem secondOrderSmallCsRHS_apply (w : ℝ) (H : ℝ → ℝ)
    (Ψ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    secondOrderSmallCsRHS w H Ψ π τ x =
      -(H τ / 2) * (3 * w - 2) * ⟪spaceGrad π τ x, spaceGrad π τ x⟫_ℝ
        + 2 * ⟪spaceGrad π τ x, spaceGrad (dt π) τ x⟫_ℝ
        + (dt π τ x + H τ * π τ x - Ψ τ x) * spaceLapl π τ x
        - ⟪spaceGrad Ψ τ x, spaceGrad π τ x⟫_ℝ
        - (1 / 2) * spaceDiv
            (fun t y ↦ ⟪spaceGrad π t y, spaceGrad π t y⟫_ℝ • spaceGrad π t y) τ x := by rfl

/-- Predicate stating that `π` solves the small-$c_s^2$ second-order $k$-essence PDE on `S`. -/
def solvesSecondOrderKessenceSmallCs (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ τ x, (τ, x) ∈ S →
    secondOrderSmallCsLHS w c_s2 H Ψ π τ x = secondOrderSmallCsRHS w H Ψ π τ x

/-- Unapplied definitional equality for `solvesSecondOrderKessenceSmallCs`. -/
theorem solvesSecondOrderKessenceSmallCs_def :
    solvesSecondOrderKessenceSmallCs = fun w c_s2 H Ψ π S ↦
      ∀ τ x, (τ, x) ∈ S →
        secondOrderSmallCsLHS w c_s2 H Ψ π τ x = secondOrderSmallCsRHS w H Ψ π τ x := by rfl

/-- Unfolding lemma for `solvesSecondOrderKessenceSmallCs`. -/
@[simp]
theorem solvesSecondOrderKessenceSmallCs_iff (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :
    solvesSecondOrderKessenceSmallCs w c_s2 H Ψ π S ↔
      ∀ τ x, (τ, x) ∈ S →
        secondOrderSmallCsLHS w c_s2 H Ψ π τ x = secondOrderSmallCsRHS w H Ψ π τ x := by rfl

/-- Relation between `secondOrderSmallCsLHS`/`RHS` and `secondOrderLHS`/`NonlinearRHS` from
`FieldEquations.lean` with $c_s^2 = 0$ outside the $-c_s^2 \nabla^2\pi$ restoring force and
$\Phi = \Psi$. -/
theorem secondOrderSmallCs_eq_zeroCs_restoring (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Ψ π : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    secondOrderSmallCsLHS w c_s2 H Ψ π τ x =
        secondOrderLHS w 0 H Ψ Ψ π τ x - c_s2 * spaceLapl π τ x ∧
      secondOrderSmallCsRHS w H Ψ π τ x =
        secondOrderNonlinearRHS w 0 H Ψ Ψ π τ x := by
  rw [secondOrderSmallCsLHS_apply, secondOrderSmallCsRHS_apply, secondOrderLHS_apply,
    secondOrderNonlinearRHS_apply]
  constructor <;> ring

/-- Left-hand side of the spherically symmetric $k$-essence PDE in $(N, r)$ coordinates,
Eq. (4.3) of `arXiv:2204.13098v1`. -/
noncomputable def sphericalPDELHS (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Psi piTilde : ℝ → ℝ → ℝ) (N r : ℝ) : ℝ :=
  let dlogH := deriv (fun n ↦ Real.log (H n)) N
  let d2logH := deriv (deriv (fun n ↦ Real.log (H n))) N
  let dNpi := deriv (fun n ↦ piTilde n r) N
  let d2Npi := deriv (deriv (fun n ↦ piTilde n r)) N
  let drpi := deriv (piTilde N) r
  let d2rpi := deriv (deriv (piTilde N)) r
  let dNPsi := deriv (fun n ↦ Psi n r) N
  d2Npi
    + (1 - 3 * w - dlogH) * dNpi
    + (3 * w * (dlogH - 1) - d2logH) * piTilde N r
    - (c_s2 / H N ^ 2) * ((2 / r) * drpi + d2rpi)
    + 3 * w * Psi N r
    - dNPsi

/-- Unapplied definitional equality for `sphericalPDELHS`. -/
theorem sphericalPDELHS_def :
    sphericalPDELHS = fun w c_s2 H Psi piTilde N r ↦
      let dlogH := deriv (fun n ↦ Real.log (H n)) N
      let d2logH := deriv (deriv (fun n ↦ Real.log (H n))) N
      let dNpi := deriv (fun n ↦ piTilde n r) N
      let d2Npi := deriv (deriv (fun n ↦ piTilde n r)) N
      let drpi := deriv (piTilde N) r
      let d2rpi := deriv (deriv (piTilde N)) r
      let dNPsi := deriv (fun n ↦ Psi n r) N
      d2Npi
        + (1 - 3 * w - dlogH) * dNpi
        + (3 * w * (dlogH - 1) - d2logH) * piTilde N r
        - (c_s2 / H N ^ 2) * ((2 / r) * drpi + d2rpi)
        + 3 * w * Psi N r
        - dNPsi := by rfl

/-- Pointwise evaluation of `sphericalPDELHS`. -/
@[simp]
theorem sphericalPDELHS_apply (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Psi piTilde : ℝ → ℝ → ℝ) (N r : ℝ) :
    sphericalPDELHS w c_s2 H Psi piTilde N r =
      deriv (deriv (fun n ↦ piTilde n r)) N
        + (1 - 3 * w - deriv (fun n ↦ Real.log (H n)) N) * deriv (fun n ↦ piTilde n r) N
        + (3 * w * (deriv (fun n ↦ Real.log (H n)) N - 1)
            - deriv (deriv (fun n ↦ Real.log (H n))) N) * piTilde N r
        - (c_s2 / H N ^ 2) * ((2 / r) * deriv (piTilde N) r + deriv (deriv (piTilde N)) r)
        + 3 * w * Psi N r
        - deriv (fun n ↦ Psi n r) N := by rfl

/-- Right-hand side of the spherically symmetric $k$-essence PDE in $(N, r)$ coordinates,
Eq. (4.3) of `arXiv:2204.13098v1`. -/
noncomputable def sphericalPDERHS (w : ℝ) (H : ℝ → ℝ)
    (Psi piTilde : ℝ → ℝ → ℝ) (N r : ℝ) : ℝ :=
  let dlogH := deriv (fun n ↦ Real.log (H n)) N
  let dNpi := deriv (fun n ↦ piTilde n r) N
  let drpi := deriv (piTilde N) r
  let d2rpi := deriv (deriv (piTilde N)) r
  let drdNpi := deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r
  let drPsi := deriv (Psi N) r
  ((2 - 3 * w - 4 * dlogH) / (2 * H N ^ 2)) * drpi ^ 2
    - ((drPsi - 2 * drdNpi) / H N ^ 2) * drpi
    + (((1 - dlogH) * piTilde N r + dNpi - Psi N r) / (H N ^ 2 * r)) *
        (2 * drpi + r * d2rpi)
    - (drpi ^ 2 * (2 * drpi + 3 * r * d2rpi)) / (2 * H N ^ 4 * r)

/-- Unapplied definitional equality for `sphericalPDERHS`. -/
theorem sphericalPDERHS_def :
    sphericalPDERHS = fun w H Psi piTilde N r ↦
      let dlogH := deriv (fun n ↦ Real.log (H n)) N
      let dNpi := deriv (fun n ↦ piTilde n r) N
      let drpi := deriv (piTilde N) r
      let d2rpi := deriv (deriv (piTilde N)) r
      let drdNpi := deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r
      let drPsi := deriv (Psi N) r
      ((2 - 3 * w - 4 * dlogH) / (2 * H N ^ 2)) * drpi ^ 2
        - ((drPsi - 2 * drdNpi) / H N ^ 2) * drpi
        + (((1 - dlogH) * piTilde N r + dNpi - Psi N r) / (H N ^ 2 * r)) *
            (2 * drpi + r * d2rpi)
        - (drpi ^ 2 * (2 * drpi + 3 * r * d2rpi)) / (2 * H N ^ 4 * r) := by rfl

/-- Pointwise evaluation of `sphericalPDERHS`. -/
@[simp]
theorem sphericalPDERHS_apply (w : ℝ) (H : ℝ → ℝ)
    (Psi piTilde : ℝ → ℝ → ℝ) (N r : ℝ) :
    sphericalPDERHS w H Psi piTilde N r =
      ((2 - 3 * w - 4 * deriv (fun n ↦ Real.log (H n)) N) / (2 * H N ^ 2)) *
          deriv (piTilde N) r ^ 2
        - ((deriv (Psi N) r - 2 * deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r) /
            H N ^ 2) * deriv (piTilde N) r
        + (((1 - deriv (fun n ↦ Real.log (H n)) N) * piTilde N r
            + deriv (fun n ↦ piTilde n r) N - Psi N r) / (H N ^ 2 * r)) *
            (2 * deriv (piTilde N) r + r * deriv (deriv (piTilde N)) r)
        - (deriv (piTilde N) r ^ 2 *
            (2 * deriv (piTilde N) r + 3 * r * deriv (deriv (piTilde N)) r)) /
            (2 * H N ^ 4 * r) := by rfl

/-- Predicate stating that `piTilde` solves the spherical 1+1D PDE Eq. (4.3) on `J`. -/
def solvesSphericalPDE (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Psi piTilde : ℝ → ℝ → ℝ) (J : Set (ℝ × ℝ)) : Prop :=
  ∀ N r, (N, r) ∈ J →
    sphericalPDELHS w c_s2 H Psi piTilde N r = sphericalPDERHS w H Psi piTilde N r

/-- Unapplied definitional equality for `solvesSphericalPDE`. -/
theorem solvesSphericalPDE_def :
    solvesSphericalPDE = fun w c_s2 H Psi piTilde J ↦
      ∀ N r, (N, r) ∈ J →
        sphericalPDELHS w c_s2 H Psi piTilde N r = sphericalPDERHS w H Psi piTilde N r := by rfl

/-- Unfolding lemma for `solvesSphericalPDE`. -/
@[simp]
theorem solvesSphericalPDE_iff (w c_s2 : ℝ) (H : ℝ → ℝ)
    (Psi piTilde : ℝ → ℝ → ℝ) (J : Set (ℝ × ℝ)) :
    solvesSphericalPDE w c_s2 H Psi piTilde J ↔
      ∀ N r, (N, r) ∈ J →
        sphericalPDELHS w c_s2 H Psi piTilde N r = sphericalPDERHS w H Psi piTilde N r := by rfl

/-- Pointwise residual identity linking the 3D small-$c_s^2$ PDE and the 1+1D spherical PDE
Eq. (4.3) via $\pi(\tau, x) = \tilde{\pi}(N(\tau), \|x\|)/\mathcal{H}(N(\tau))$. -/
theorem secondOrderSmallCs_radial_sub_eq
    {w c_s2 : ℝ} {H : ℝ → ℝ} {Psi piTilde : ℝ → ℝ → ℝ} {Nτ : ℝ → ℝ}
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hNτ : ∀ᶠ t in 𝓝 τ, HasDerivAt Nτ (H (Nτ t)) t)
    (hH_ne : H (Nτ τ) ≠ 0) (hH_cd : ContDiffAt ℝ 2 H (Nτ τ))
    (hPsi_cd : ContDiffAt ℝ 1 (Function.uncurry Psi) (Nτ τ, ‖x‖))
    (hpi_cd : ContDiffAt ℝ 2 (Function.uncurry piTilde) (Nτ τ, ‖x‖)) :
    secondOrderSmallCsLHS w c_s2 (fun t ↦ H (Nτ t))
        (fun t y ↦ Psi (Nτ t) ‖y‖) (fun t y ↦ piTilde (Nτ t) ‖y‖ / H (Nτ t)) τ x -
      secondOrderSmallCsRHS w (fun t ↦ H (Nτ t))
        (fun t y ↦ Psi (Nτ t) ‖y‖) (fun t y ↦ piTilde (Nτ t) ‖y‖ / H (Nτ t)) τ x =
      H (Nτ τ) * (sphericalPDELHS w c_s2 H Psi piTilde (Nτ τ) ‖x‖ -
        sphericalPDERHS w H Psi piTilde (Nτ τ) ‖x‖) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let N₀ := Nτ τ
  let r₀ := ‖x‖
  let logH : ℝ → ℝ := fun n ↦ Real.log (H n)
  let u := Function.uncurry piTilde
  let v := Function.uncurry Psi
  have hNτ₀ : HasDerivAt Nτ (H N₀) τ := hNτ.self_of_nhds
  have hNτ_cont : ContinuousAt Nτ τ := hNτ₀.continuousAt
  have hlogH_cd : ContDiffAt ℝ 2 logH N₀ := hH_cd.log hH_ne
  have hlogH_d1 : HasDerivAt logH (deriv logH N₀) N₀ :=
    (hlogH_cd.differentiableAt two_ne_zero).hasDerivAt
  have hlogH_d2 : HasDerivAt (deriv logH) (deriv (deriv logH) N₀) N₀ :=
    contDiffAt_deriv_of_two hlogH_cd
  have hH_ev : ∀ᶠ n in 𝓝 N₀, H n ≠ 0 ∧ DifferentiableAt ℝ H n :=
    (hH_cd.continuousAt.eventually_ne hH_ne).and (hH_cd.eventually_differentiableAt (by norm_num))
  have hu_ev : ∀ᶠ q in 𝓝 (N₀, r₀), DifferentiableAt ℝ u q :=
    hpi_cd.eventually_differentiableAt (by norm_num)
  have hdt_pi_ev :
      (fun p : ℝ × E ↦ dt (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) p.1 p.2) =ᶠ[𝓝 (τ, x)]
      (fun p : ℝ × E ↦
        deriv (fun n ↦ piTilde n ‖p.2‖) (Nτ p.1) -
          deriv logH (Nτ p.1) * piTilde (Nτ p.1) ‖p.2‖) := by
    have h1 : ∀ᶠ p : ℝ × E in 𝓝 (τ, x), HasDerivAt Nτ (H (Nτ p.1)) p.1 :=
      (continuousAt_fst (p := (τ, x))).tendsto.eventually hNτ
    have h2 : ∀ᶠ p : ℝ × E in 𝓝 (τ, x), H (Nτ p.1) ≠ 0 ∧ DifferentiableAt ℝ H (Nτ p.1) :=
      (hNτ_cont.comp (continuousAt_fst (p := (τ, x)))).tendsto.eventually hH_ev
    have h3 : ∀ᶠ p : ℝ × E in 𝓝 (τ, x), DifferentiableAt ℝ u (Nτ p.1, ‖p.2‖) :=
      ((hNτ_cont.comp (continuousAt_fst (p := (τ, x)))).prodMk
        (continuous_norm.continuousAt.comp (continuousAt_snd (p := (τ, x))))).tendsto.eventually
        hu_ev
    filter_upwards [h1, h2, h3] with p hpN ⟨hpH_ne, hpH_d⟩ hpu
    have hpN' : HasDerivAt Nτ (H (Nτ p.1)) p.1 := hpN
    have hpu' : DifferentiableAt ℝ u (Nτ p.1, ‖p.2‖) := hpu
    have hline : HasDerivAt (fun n : ℝ ↦ (n, ‖p.2‖)) (1, 0) (Nτ p.1) :=
      (hasDerivAt_id (Nτ p.1)).prodMk (hasDerivAt_const (Nτ p.1) ‖p.2‖)
    have hpi_n : DifferentiableAt ℝ (fun n ↦ piTilde n ‖p.2‖) (Nτ p.1) := by
      have hcomp := hpu'.hasFDerivAt.comp_hasDerivAt (Nτ p.1) hline
      exact hcomp.differentiableAt
    have hnum : HasDerivAt (fun s ↦ piTilde (Nτ s) ‖p.2‖)
        (deriv (fun n ↦ piTilde n ‖p.2‖) (Nτ p.1) * H (Nτ p.1)) p.1 :=
      hpi_n.hasDerivAt.comp p.1 hpN'
    have hden : HasDerivAt (fun s ↦ H (Nτ s)) (deriv H (Nτ p.1) * H (Nτ p.1)) p.1 :=
      hpH_d.hasDerivAt.comp p.1 hpN'
    rw [dt_apply, (hnum.fun_div hden hpH_ne).deriv, deriv.log hpH_d hpH_ne]
    field_simp
  have hdt_pi :
      dt (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ x =
        deriv (fun n ↦ piTilde n r₀) N₀ - deriv logH N₀ * piTilde N₀ r₀ :=
    hdt_pi_ev.self_of_nhds
  have hpi_time_cd : ContDiffAt ℝ 2 (fun n ↦ piTilde n r₀) N₀ :=
    show ContDiffAt ℝ 2 (u ∘ fun n : ℝ ↦ (n, r₀)) N₀ from
      hpi_cd.comp N₀ ((contDiff_id.prodMk contDiff_const).contDiffAt :
        ContDiffAt ℝ 2 (fun n : ℝ ↦ (n, r₀)) N₀)
  have hpi_time_d1 : HasDerivAt (fun n ↦ piTilde n r₀) (deriv (fun n ↦ piTilde n r₀) N₀) N₀ :=
    (hpi_time_cd.differentiableAt two_ne_zero).hasDerivAt
  have hpi_time_d2 :
      HasDerivAt (deriv (fun n ↦ piTilde n r₀)) (deriv (deriv (fun n ↦ piTilde n r₀)) N₀) N₀ :=
    contDiffAt_deriv_of_two hpi_time_cd
  have hdt_dt_pi :
      dt (dt (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s))) τ x =
        H N₀ * deriv (deriv (fun n ↦ piTilde n r₀)) N₀
          - H N₀ * deriv (deriv logH) N₀ * piTilde N₀ r₀
          - H N₀ * deriv logH N₀ * deriv (fun n ↦ piTilde n r₀) N₀ := by
    have hslice_t :
        (fun t ↦ dt (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) t x) =ᶠ[𝓝 τ]
        (fun t ↦ deriv (fun n ↦ piTilde n r₀) (Nτ t) - deriv logH (Nτ t) * piTilde (Nτ t) r₀) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hdt_pi_ev
    rw [dt_apply, Filter.EventuallyEq.deriv_eq hslice_t]
    have hdA : HasDerivAt (fun t ↦ deriv (fun n ↦ piTilde n r₀) (Nτ t))
        (deriv (deriv (fun n ↦ piTilde n r₀)) N₀ * H N₀) τ :=
      hpi_time_d2.comp τ hNτ₀
    have hdB : HasDerivAt (fun t ↦ deriv logH (Nτ t)) (deriv (deriv logH) N₀ * H N₀) τ :=
      hlogH_d2.comp τ hNτ₀
    have hdC : HasDerivAt (fun t ↦ piTilde (Nτ t) r₀) (deriv (fun n ↦ piTilde n r₀) N₀ * H N₀) τ :=
      hpi_time_d1.comp τ hNτ₀
    rw [(hdA.fun_sub (hdB.fun_mul hdC)).deriv]
    ring
  have hH_d1 : HasDerivAt H (deriv H N₀) N₀ := (hH_cd.differentiableAt two_ne_zero).hasDerivAt
  have hdHτ : deriv (fun t ↦ H (Nτ t)) τ = H N₀ ^ 2 * deriv logH N₀ := by
    have hdH := hH_d1.comp τ hNτ₀
    rw [show (fun t ↦ H (Nτ t)) = H ∘ Nτ from rfl, hdH.deriv,
      deriv.log hH_d1.differentiableAt hH_ne]
    field_simp
  have hPsi_time_d : HasDerivAt (fun n ↦ Psi n r₀) (deriv (fun n ↦ Psi n r₀) N₀) N₀ := by
    have hcd : ContDiffAt ℝ 1 (fun n ↦ Psi n r₀) N₀ :=
      show ContDiffAt ℝ 1 (v ∘ fun n : ℝ ↦ (n, r₀)) N₀ from
        hPsi_cd.comp N₀ ((contDiff_id.prodMk contDiff_const).contDiffAt :
          ContDiffAt ℝ 1 (fun n : ℝ ↦ (n, r₀)) N₀)
    exact (hcd.differentiableAt one_ne_zero).hasDerivAt
  have hdt_Psi : dt (fun t y ↦ Psi (Nτ t) ‖y‖) τ x = H N₀ * deriv (fun n ↦ Psi n r₀) N₀ := by
    have hdP := hPsi_time_d.comp τ hNτ₀
    rw [dt_apply, show (fun t ↦ Psi (Nτ t) ‖x‖) = (fun n ↦ Psi n r₀) ∘ Nτ from rfl, hdP.deriv]
    ring
  have hPsi_rad_d : HasDerivAt (Psi N₀) (deriv (Psi N₀) r₀) r₀ := by
    have hcd : ContDiffAt ℝ 1 (Psi N₀) r₀ :=
      show ContDiffAt ℝ 1 (v ∘ fun r : ℝ ↦ (N₀, r)) r₀ from
        hPsi_cd.comp r₀ ((contDiff_const.prodMk contDiff_id).contDiffAt :
          ContDiffAt ℝ 1 (fun r : ℝ ↦ (N₀, r)) r₀)
    exact (hcd.differentiableAt one_ne_zero).hasDerivAt
  have hgrad_Psi :
      spaceGrad (fun t y ↦ Psi (Nτ t) ‖y‖) τ x = (deriv (Psi N₀) r₀ / r₀) • x :=
    spaceGrad_radial hPsi_rad_d hx
  have hpi_rad_cd : ContDiffAt ℝ 2 (piTilde N₀) r₀ :=
    show ContDiffAt ℝ 2 (u ∘ fun r : ℝ ↦ (N₀, r)) r₀ from
      hpi_cd.comp r₀ ((contDiff_const.prodMk contDiff_id).contDiffAt :
        ContDiffAt ℝ 2 (fun r : ℝ ↦ (N₀, r)) r₀)
  have hpi_rad_d1 : HasDerivAt (piTilde N₀) (deriv (piTilde N₀) r₀) r₀ :=
    (hpi_rad_cd.differentiableAt two_ne_zero).hasDerivAt
  have hpi_div_cd : ContDiffAt ℝ 2 (fun r ↦ piTilde N₀ r / H N₀) r₀ :=
    hpi_rad_cd.div_const (H N₀)
  have hpi_div_d1 : HasDerivAt (fun r ↦ piTilde N₀ r / H N₀) (deriv (piTilde N₀) r₀ / H N₀) r₀ :=
    hpi_rad_d1.div_const (H N₀)
  have hgrad_pi :
      spaceGrad (fun t y ↦ piTilde (Nτ t) ‖y‖ / H (Nτ t)) τ x =
        ((deriv (piTilde N₀) r₀ / H N₀) / r₀) • x := by
    rw [show spaceGrad (fun t y ↦ piTilde (Nτ t) ‖y‖ / H (Nτ t)) τ x =
        spaceGrad (fun _ y ↦ piTilde N₀ ‖y‖ / H N₀) τ x by simp only [spaceGrad_apply, N₀]]
    exact spaceGrad_radial (f := fun _ r ↦ piTilde N₀ r / H N₀) hpi_div_d1 hx
  have hlapl_pi :
      spaceLapl (fun t y ↦ piTilde (Nτ t) ‖y‖ / H (Nτ t)) τ x =
        (deriv (deriv (piTilde N₀)) r₀ + 2 * deriv (piTilde N₀) r₀ / r₀) / H N₀ := by
    have hlap_eq :
        spaceLapl (fun t y ↦ piTilde (Nτ t) ‖y‖ / H (Nτ t)) τ x =
          spaceLapl (fun _ y ↦ piTilde N₀ ‖y‖ / H N₀) τ x := by
      simp only [spaceLapl_apply, N₀]
    rw [hlap_eq, spaceLapl_radial (f := fun _ r ↦ piTilde N₀ r / H N₀) (τ := τ) hpi_div_cd hx]
    have hd_fun : deriv (fun r ↦ piTilde N₀ r / H N₀) = fun r ↦ deriv (piTilde N₀) r / H N₀ := by
      ext r; exact deriv_div_const (H N₀)
    have hd2_fun : deriv (deriv (fun r ↦ piTilde N₀ r / H N₀)) r₀ =
        deriv (deriv (piTilde N₀)) r₀ / H N₀ := by
      rw [hd_fun]; exact deriv_div_const (H N₀)
    rw [hd2_fun, deriv_div_const]
    ring
  have hdiv_pi :
      spaceDiv (fun t y ↦
        ⟪spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) t y,
          spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) t y⟫_ℝ •
        spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) t y) τ x =
        (deriv (piTilde N₀) r₀ ^ 2 *
          (2 * deriv (piTilde N₀) r₀ + 3 * r₀ * deriv (deriv (piTilde N₀)) r₀) / r₀) /
          H N₀ ^ 3 := by
    let G0 : E → E := fun y ↦
      ⟪spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ y,
        spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ y⟫_ℝ •
      spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ y
    let G1 : ℝ → E → E := fun t y ↦
      ⟪spaceGrad (fun _ z ↦ piTilde N₀ ‖z‖ / H N₀) t y,
        spaceGrad (fun _ z ↦ piTilde N₀ ‖z‖ / H N₀) t y⟫_ℝ •
      spaceGrad (fun _ z ↦ piTilde N₀ ‖z‖ / H N₀) t y
    have heqG : G0 = G1 τ := by
      ext y i
      simp [G0, G1, spaceGrad_apply, N₀]
    rw [show spaceDiv (fun t y ↦
      ⟪spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) t y,
        spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) t y⟫_ℝ •
      spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) t y) τ x = spaceDiv G1 τ x from by
        simp only [spaceDiv_apply]; exact congrArg (fun F ↦ LinearMap.trace ℝ E
          (fderiv ℝ F x : E →ₗ[ℝ] E)) heqG]
    rw [spaceDiv_radial_gradCube (f := fun _ r ↦ piTilde N₀ r / H N₀) hpi_div_cd hx]
    have hd_fun : deriv (fun r ↦ piTilde N₀ r / H N₀) = fun r ↦ deriv (piTilde N₀) r / H N₀ := by
      ext r; exact deriv_div_const (H N₀)
    have hd2_fun : deriv (deriv (fun r ↦ piTilde N₀ r / H N₀)) r₀ =
        deriv (deriv (piTilde N₀)) r₀ / H N₀ := by
      rw [hd_fun]; exact deriv_div_const (H N₀)
    rw [hd2_fun, deriv_div_const]
    ring
  have hg_diff : DifferentiableAt ℝ (fun s ↦ deriv (fun n ↦ piTilde n s) N₀) r₀ := by
    have hev_s : (fun s ↦ deriv (fun n ↦ piTilde n s) N₀) =ᶠ[𝓝 r₀]
        (fun s ↦ fderiv ℝ u (N₀, s) (1, 0)) := by
      have htend : Tendsto (fun s : ℝ ↦ (N₀, s)) (𝓝 r₀) (𝓝 (N₀, r₀)) :=
        (continuous_const.prodMk continuous_id).tendsto r₀
      filter_upwards [htend hu_ev] with s hs
      have hline : HasDerivAt (fun n : ℝ ↦ (n, s)) (1, 0) N₀ :=
        (hasDerivAt_id N₀).prodMk (hasDerivAt_const N₀ s)
      exact (hs.hasFDerivAt.comp_hasDerivAt N₀ hline).deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_s
    have hD2 : DifferentiableAt ℝ (fderiv ℝ u) (N₀, r₀) :=
      (hpi_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hslice : DifferentiableAt ℝ (fun s : ℝ ↦ (N₀, s)) r₀ :=
      (differentiableAt_const N₀).prodMk differentiableAt_id
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt).comp r₀
      (hD2.comp r₀ hslice)
  have hgrad_dtpi :
      spaceGrad (dt (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s))) τ x =
        ((deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N₀) r₀ -
          deriv logH N₀ * deriv (piTilde N₀) r₀) / r₀) • x := by
    have hslice_x :
        (fun y : E ↦ dt (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ y) =ᶠ[𝓝 x]
        (fun y : E ↦ deriv (fun n ↦ piTilde n ‖y‖) N₀ - deriv logH N₀ * piTilde N₀ ‖y‖) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hdt_pi_ev
    rw [spaceGrad_congr_nhds
      (g := fun _ y ↦ deriv (fun n ↦ piTilde n ‖y‖) N₀ - deriv logH N₀ * piTilde N₀ ‖y‖) hslice_x]
    have hg_rad : HasDerivAt (fun s ↦ deriv (fun n ↦ piTilde n s) N₀ - deriv logH N₀ * piTilde N₀ s)
        (deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N₀) r₀ - deriv logH N₀ * deriv (piTilde N₀) r₀)
        r₀ :=
      hg_diff.hasDerivAt.sub (hpi_rad_d1.const_mul (deriv logH N₀))
    exact spaceGrad_radial
      (f := fun _ s ↦ deriv (fun n ↦ piTilde n s) N₀ - deriv logH N₀ * piTilde N₀ s) hg_rad hx
  have hr₀ : r₀ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinner_grad :
      ⟪spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ x,
        spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ x⟫_ℝ =
        (deriv (piTilde N₀) r₀ / H N₀) ^ 2 := by
    rw [hgrad_pi, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖x‖ = r₀ from rfl]
    field_simp
  have hinner_dtgrad :
      ⟪spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ x,
        spaceGrad (dt (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s))) τ x⟫_ℝ =
        (deriv (piTilde N₀) r₀ / H N₀) *
          (deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N₀) r₀ -
            deriv logH N₀ * deriv (piTilde N₀) r₀) := by
    rw [hgrad_pi, hgrad_dtpi, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖x‖ = r₀ from rfl]
    field_simp
  have hinner_Psigrad :
      ⟪spaceGrad (fun t y ↦ Psi (Nτ t) ‖y‖) τ x,
        spaceGrad (fun s z ↦ piTilde (Nτ s) ‖z‖ / H (Nτ s)) τ x⟫_ℝ =
        deriv (Psi N₀) r₀ * (deriv (piTilde N₀) r₀ / H N₀) := by
    rw [hgrad_Psi, hgrad_pi, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖x‖ = r₀ from rfl]
    field_simp
  rw [secondOrderSmallCsLHS_apply, secondOrderSmallCsRHS_apply, hdt_dt_pi, hdt_pi, hdHτ, hdt_Psi,
    hlapl_pi, hinner_grad, hinner_dtgrad, hinner_Psigrad, hdiv_pi,
    sphericalPDELHS_apply, sphericalPDERHS_apply]
  change _ = H N₀ * _
  simp only [N₀, r₀, logH]
  field_simp
  ring

/-- On any open time domain `T` where `Nτ` satisfies $dN/d\tau = \mathcal{H}(N)$ with
$\mathcal{H} \neq 0$, a radial $C^2$ field $\pi(\tau, x) = \tilde{\pi}(N(\tau), \|x\|) /
\mathcal{H}(N(\tau))$ solves the 3D small-$c_s^2$ PDE on $T \times (\mathbb{R}^3 \setminus \{0\})$
if and only if $\tilde{\pi}$ solves the 1+1D spherical PDE Eq. (4.3) on $N(T) \times (0, \infty)$.
-/
theorem solvesSecondOrderKessenceSmallCs_radial_iff_solvesSphericalPDE
    {w c_s2 : ℝ} {H : ℝ → ℝ} {Psi piTilde : ℝ → ℝ → ℝ} {Nτ : ℝ → ℝ}
    {T : Set ℝ} (hT : IsOpen T)
    (hNτ : ∀ τ ∈ T, HasDerivAt Nτ (H (Nτ τ)) τ)
    (hH_ne : ∀ τ ∈ T, H (Nτ τ) ≠ 0)
    (hH_cd : ∀ τ ∈ T, ContDiffAt ℝ 2 H (Nτ τ))
    (hPsi_cd : ∀ τ ∈ T, ∀ {r : ℝ}, 0 < r → ContDiffAt ℝ 1 (Function.uncurry Psi) (Nτ τ, r))
    (hpi_cd : ∀ τ ∈ T, ∀ {r : ℝ}, 0 < r → ContDiffAt ℝ 2 (Function.uncurry piTilde) (Nτ τ, r)) :
    solvesSecondOrderKessenceSmallCs w c_s2 (fun τ ↦ H (Nτ τ))
        (fun τ x ↦ Psi (Nτ τ) ‖x‖) (fun τ x ↦ piTilde (Nτ τ) ‖x‖ / H (Nτ τ))
        (T ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) ↔
      solvesSphericalPDE w c_s2 H Psi piTilde ((Nτ '' T) ×ˢ Set.Ioi (0 : ℝ)) := by
  constructor
  · intro hsol N r hNr
    rcases hNr with ⟨⟨τ, hτ, rfl⟩, hr : 0 < r⟩
    let x : EuclideanSpace ℝ (Fin 3) := r • EuclideanSpace.basisFun (Fin 3) ℝ 0
    have hx_norm : ‖x‖ = r := by
      simp [x, norm_smul, abs_of_pos hr]
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx_norm
      linarith
    have hNτ_nhds : ∀ᶠ t in 𝓝 τ, HasDerivAt Nτ (H (Nτ t)) t :=
      Filter.eventually_of_mem (hT.mem_nhds hτ) hNτ
    have hres := secondOrderSmallCs_radial_sub_eq (w := w) (c_s2 := c_s2) (H := H)
      (Psi := Psi) (piTilde := piTilde) hx hNτ_nhds (hH_ne τ hτ) (hH_cd τ hτ)
      (by rw [hx_norm]; exact hPsi_cd τ hτ hr) (by rw [hx_norm]; exact hpi_cd τ hτ hr)
    have hpt := hsol τ x ⟨hτ, hx⟩
    rw [sub_eq_zero.mpr hpt, eq_comm, mul_eq_zero] at hres
    rcases hres with h0 | hdiff
    · exact absurd h0 (hH_ne τ hτ)
    · rw [hx_norm] at hdiff
      exact sub_eq_zero.mp hdiff
  · intro hsol τ x htx
    rcases htx with ⟨hτ, hx : x ≠ 0⟩
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hNτ_nhds : ∀ᶠ t in 𝓝 τ, HasDerivAt Nτ (H (Nτ t)) t :=
      Filter.eventually_of_mem (hT.mem_nhds hτ) hNτ
    have hres := secondOrderSmallCs_radial_sub_eq (w := w) (c_s2 := c_s2) (H := H)
      (Psi := Psi) (piTilde := piTilde) hx hNτ_nhds (hH_ne τ hτ) (hH_cd τ hτ)
      (hPsi_cd τ hτ hr) (hpi_cd τ hτ hr)
    have hpt := hsol (Nτ τ) ‖x‖ ⟨⟨τ, hτ, rfl⟩, hr⟩
    rw [hpt, sub_self, mul_zero] at hres
    exact sub_eq_zero.mp hres

/-! ### 3. Late-Time Hubble Function, Potential ODE & Matter Domination -/

/-- Late-time conformal Hubble squared $\mathcal{H}^2(N)$ neglecting radiation,
Eq. (4.4) of `arXiv:2204.13098v1`. -/
noncomputable def hubbleSq (H₀ Ωm w N : ℝ) : ℝ :=
  H₀ ^ 2 * (Ωm * Real.exp (-N) + (1 - Ωm) * Real.exp (-(1 + 3 * w) * N))

/-- Unapplied definitional equality for `hubbleSq`. -/
theorem hubbleSq_def :
    hubbleSq = fun H₀ Ωm w N ↦
      H₀ ^ 2 * (Ωm * Real.exp (-N) + (1 - Ωm) * Real.exp (-(1 + 3 * w) * N)) := by rfl

/-- Pointwise evaluation of `hubbleSq`. -/
@[simp]
theorem hubbleSq_apply (H₀ Ωm w N : ℝ) :
    hubbleSq H₀ Ωm w N =
      H₀ ^ 2 * (Ωm * Real.exp (-N) + (1 - Ωm) * Real.exp (-(1 + 3 * w) * N)) := by rfl

/-- Late-time conformal Hubble parameter $\mathcal{H}(N) = \sqrt{\mathcal{H}^2(N)}$. -/
noncomputable def hubble (H₀ Ωm w N : ℝ) : ℝ :=
  Real.sqrt (hubbleSq H₀ Ωm w N)

/-- Unapplied definitional equality for `hubble`. -/
theorem hubble_def :
    hubble = fun H₀ Ωm w N ↦ Real.sqrt (hubbleSq H₀ Ωm w N) := by rfl

/-- Pointwise evaluation of `hubble`. -/
@[simp]
theorem hubble_apply (H₀ Ωm w N : ℝ) :
    hubble H₀ Ωm w N = Real.sqrt (hubbleSq H₀ Ωm w N) := by rfl

/-- Logarithmic $e$-fold derivative $\partial_N \ln \mathcal{H}$, Eq. (4.5) of
`arXiv:2204.13098v1`. -/
theorem deriv_log_hubble_eq {H₀ Ωm w N : ℝ} (hH : 0 < hubbleSq H₀ Ωm w N) :
    deriv (fun n ↦ Real.log (hubble H₀ Ωm w n)) N =
        deriv (hubbleSq H₀ Ωm w) N / (2 * hubbleSq H₀ Ωm w N) ∧
      deriv (fun n ↦ Real.log (hubble H₀ Ωm w n)) N =
        -(Ωm + (1 + 3 * w) * (1 - Ωm) * Real.exp (-3 * w * N)) /
          (2 * Ωm + 2 * (1 - Ωm) * Real.exp (-3 * w * N)) := by
  have hd_sq : ∀ n : ℝ,
      HasDerivAt (hubbleSq H₀ Ωm w)
        (H₀ ^ 2 * (-Ωm * Real.exp (-n) - (1 + 3 * w) * (1 - Ωm) * Real.exp (-(1 + 3 * w) * n)))
        n := by
    intro n
    have h1 : HasDerivAt (fun m : ℝ ↦ Real.exp (-m)) (Real.exp (-n) * (-1)) n := by
      simpa using ((hasDerivAt_id n).neg).exp
    have h2 : HasDerivAt (fun m : ℝ ↦ Real.exp (-(1 + 3 * w) * m))
        (Real.exp (-(1 + 3 * w) * n) * (-(1 + 3 * w))) n := by
      simpa using (((hasDerivAt_id n).const_mul (-(1 + 3 * w)))).exp
    have hdiff : DifferentiableAt ℝ (hubbleSq H₀ Ωm w) n := by
      change DifferentiableAt ℝ
        (fun m ↦ H₀ ^ 2 * (Ωm * Real.exp (-m) + (1 - Ωm) * Real.exp (-(1 + 3 * w) * m))) n
      exact ((h1.differentiableAt.const_mul Ωm).fun_add
        (h2.differentiableAt.const_mul (1 - Ωm))).const_mul (H₀ ^ 2)
    have hd_val : deriv (hubbleSq H₀ Ωm w) n =
        H₀ ^ 2 * (-Ωm * Real.exp (-n) - (1 + 3 * w) * (1 - Ωm) * Real.exp (-(1 + 3 * w) * n)) := by
      change deriv
        (fun m ↦ H₀ ^ 2 * (Ωm * Real.exp (-m) + (1 - Ωm) * Real.exp (-(1 + 3 * w) * m))) n = _
      rw [deriv_const_mul _ ((h1.differentiableAt.const_mul Ωm).fun_add
        (h2.differentiableAt.const_mul (1 - Ωm))),
        deriv_fun_add (h1.differentiableAt.const_mul Ωm) (h2.differentiableAt.const_mul (1 - Ωm)),
        deriv_const_mul _ h1.differentiableAt, deriv_const_mul _ h2.differentiableAt, h1.deriv,
        h2.deriv]
      ring
    exact hd_val ▸ hdiff.hasDerivAt
  have hsqrt_ne : Real.sqrt (hubbleSq H₀ Ωm w N) ≠ 0 :=
    (Real.sqrt_pos.mpr hH).ne'
  have hd_hubble :
      HasDerivAt (hubble H₀ Ωm w)
        ((H₀ ^ 2 * (-Ωm * Real.exp (-N) -
          (1 + 3 * w) * (1 - Ωm) * Real.exp (-(1 + 3 * w) * N))) /
          (2 * Real.sqrt (hubbleSq H₀ Ωm w N))) N :=
    ((hd_sq N).sqrt hH.ne' : _)
  have hd_log :
      HasDerivAt (fun n ↦ Real.log (hubble H₀ Ωm w n))
        (((H₀ ^ 2 * (-Ωm * Real.exp (-N) -
          (1 + 3 * w) * (1 - Ωm) * Real.exp (-(1 + 3 * w) * N))) /
          (2 * Real.sqrt (hubbleSq H₀ Ωm w N))) / Real.sqrt (hubbleSq H₀ Ωm w N)) N := by
    simpa [hubble_apply] using hd_hubble.log hsqrt_ne
  have hderiv_sq :
      deriv (hubbleSq H₀ Ωm w) N =
        H₀ ^ 2 * (-Ωm * Real.exp (-N) - (1 + 3 * w) * (1 - Ωm) * Real.exp (-(1 + 3 * w) * N)) :=
    (hd_sq N).deriv
  have hsq_sqrt : Real.sqrt (hubbleSq H₀ Ωm w N) ^ 2 = hubbleSq H₀ Ωm w N :=
    Real.sq_sqrt hH.le
  have h1 : deriv (fun n ↦ Real.log (hubble H₀ Ωm w n)) N =
      deriv (hubbleSq H₀ Ωm w) N / (2 * hubbleSq H₀ Ωm w N) := by
    rw [hd_log.deriv, hderiv_sq, div_div, mul_assoc (2 : ℝ), ← sq, hsq_sqrt]
  refine ⟨h1, ?_⟩
  rw [h1, hderiv_sq, hubbleSq_apply]
  have hexp_split : Real.exp (-(1 + 3 * w) * N) = Real.exp (-N) * Real.exp (-3 * w * N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split]
  have hH₀_ne : H₀ ≠ 0 := by
    intro h0
    rw [h0] at hH
    simp [hubbleSq_apply] at hH
  have hden_ne : 2 * Ωm + 2 * (1 - Ωm) * Real.exp (-3 * w * N) ≠ 0 := by
    intro h0
    have hsum : Ωm + (1 - Ωm) * Real.exp (-3 * w * N) = 0 := by linarith
    have hsq0 : hubbleSq H₀ Ωm w N = 0 := by
      rw [hubbleSq_apply, hexp_split]
      calc H₀ ^ 2 * (Ωm * Real.exp (-N) + (1 - Ωm) * (Real.exp (-N) * Real.exp (-3 * w * N)))
          = H₀ ^ 2 * Real.exp (-N) * (Ωm + (1 - Ωm) * Real.exp (-3 * w * N)) := by ring
        _ = 0 := by rw [hsum, mul_zero]
    linarith
  have hexp_ne : Real.exp (-N) ≠ 0 := (Real.exp_pos (-N)).ne'
  field_simp
  ring

/-- Linear matter-perturbation potential ODE Eq. (4.6) (`psi_eq`, `main.tex:434`). -/
def solvesLinearPsiODE (H₀ Ωm w : ℝ) (Psi : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ N ∈ I,
    let dlogH := deriv (fun n ↦ Real.log (hubble H₀ Ωm w n)) N
    deriv (deriv Psi) N
      + (3 + dlogH) * deriv Psi N
      + (2 - 3 * Ωm / (2 * Ωm + 2 * (1 - Ωm) * Real.exp (-3 * w * N)) + dlogH) * Psi N = 0

/-- Unapplied definitional equality for `solvesLinearPsiODE`. -/
theorem solvesLinearPsiODE_def :
    solvesLinearPsiODE = fun H₀ Ωm w Psi I ↦
      ∀ N ∈ I,
        let dlogH := deriv (fun n ↦ Real.log (hubble H₀ Ωm w n)) N
        deriv (deriv Psi) N
          + (3 + dlogH) * deriv Psi N
          + (2 - 3 * Ωm / (2 * Ωm + 2 * (1 - Ωm) * Real.exp (-3 * w * N)) + dlogH) * Psi N = 0 := by
  rfl

/-- Unfolding lemma for `solvesLinearPsiODE`. -/
@[simp]
theorem solvesLinearPsiODE_iff (H₀ Ωm w : ℝ) (Psi : ℝ → ℝ) (I : Set ℝ) :
    solvesLinearPsiODE H₀ Ωm w Psi I ↔
      ∀ N ∈ I,
        let dlogH := deriv (fun n ↦ Real.log (hubble H₀ Ωm w n)) N
        deriv (deriv Psi) N
          + (3 + dlogH) * deriv Psi N
          + (2 - 3 * Ωm / (2 * Ωm + 2 * (1 - Ωm) * Real.exp (-3 * w * N)) + dlogH) *
              Psi N = 0 := by
  rfl

/-- Matter-domination ($\Omega_m = 1$) Hubble squared $\mathcal{H}^2 = H_0^2 e^{-N}$. -/
theorem hubbleSq_matterDom (H₀ w N : ℝ) :
    hubbleSq H₀ 1 w N = H₀ ^ 2 * Real.exp (-N) := by
  simp [hubbleSq_apply]

/-- Matter-domination ($\Omega_m = 1$) Hubble parameter $\mathcal{H} = |H_0| e^{-N/2}$. -/
theorem hubble_matterDom_abs (H₀ w N : ℝ) :
    hubble H₀ 1 w N = |H₀| * Real.exp (-N / 2) := by
  rw [hubble_apply, hubbleSq_matterDom, Real.sqrt_mul (sq_nonneg H₀), Real.sqrt_sq_eq_abs]
  congr 1
  have h : Real.exp (-N) = Real.exp (-N / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h, Real.sqrt_sq (Real.exp_pos _).le]

/-- Matter-domination ($\Omega_m = 1$) Hubble parameter $\mathcal{H} = H_0 e^{-N/2}$ for
$H_0 \ge 0$. -/
theorem hubble_matterDom {H₀ : ℝ} (hH₀ : 0 ≤ H₀) (w N : ℝ) :
    hubble H₀ 1 w N = H₀ * Real.exp (-N / 2) := by
  rw [hubble_matterDom_abs, abs_of_nonneg hH₀]

/-- Logarithmic $e$-fold derivative in matter domination ($\Omega_m = 1$, $H_0 \neq 0$):
$\partial_N \ln \mathcal{H} = -1/2$. -/
theorem deriv_log_hubble_matterDom {H₀ : ℝ} (hH₀ : H₀ ≠ 0) (w N : ℝ) :
    deriv (fun n ↦ Real.log (hubble H₀ 1 w n)) N = -1 / 2 := by
  have hHpos : 0 < hubbleSq H₀ 1 w N := by
    rw [hubbleSq_matterDom]
    exact mul_pos (sq_pos_iff.mpr hH₀) (Real.exp_pos (-N))
  have h := (deriv_log_hubble_eq hHpos).2
  simp only [sub_self, zero_mul, mul_zero, add_zero, mul_one] at h
  linarith

/-- In matter domination ($\Omega_m = 1$, $H_0 \neq 0$), any time-independent gravitational
potential $\Psi(N) = \Psi_0$ solves the linear potential ODE Eq. (4.6). -/
theorem const_solvesLinearPsiODE_matterDom {H₀ : ℝ} (hH₀ : H₀ ≠ 0) (w Ψ₀ : ℝ) (I : Set ℝ) :
    solvesLinearPsiODE H₀ 1 w (fun _ ↦ Ψ₀) I := by
  intro N _
  have hdlog : deriv (fun n ↦ Real.log (hubble H₀ 1 w n)) N = -1 / 2 :=
    deriv_log_hubble_matterDom hH₀ w N
  simp only [deriv_const, hdlog, sub_self, zero_mul, mul_zero, add_zero, mul_one]
  norm_num

/-- Left-hand side of the matter-domination spherical PDE Eq. (4.7) (`main.tex:439`). -/
noncomputable def sphericalPDEMatterLHS (w c_s2 H₀ : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (N r : ℝ) : ℝ :=
  deriv (deriv (fun n ↦ piTilde n r)) N
    + (3 / 2) * (1 - 2 * w) * deriv (fun n ↦ piTilde n r) N
    - (9 / 2) * w * piTilde N r
    - (c_s2 / H₀ ^ 2) * ((2 / r) * deriv (piTilde N) r + deriv (deriv (piTilde N)) r) *
        Real.exp N
    + 3 * w * Psi r

/-- Unapplied definitional equality for `sphericalPDEMatterLHS`. -/
theorem sphericalPDEMatterLHS_def :
    sphericalPDEMatterLHS = fun w c_s2 H₀ Psi piTilde N r ↦
      deriv (deriv (fun n ↦ piTilde n r)) N
        + (3 / 2) * (1 - 2 * w) * deriv (fun n ↦ piTilde n r) N
        - (9 / 2) * w * piTilde N r
        - (c_s2 / H₀ ^ 2) * ((2 / r) * deriv (piTilde N) r + deriv (deriv (piTilde N)) r) *
            Real.exp N
        + 3 * w * Psi r := by rfl

/-- Pointwise evaluation of `sphericalPDEMatterLHS`. -/
@[simp]
theorem sphericalPDEMatterLHS_apply (w c_s2 H₀ : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (N r : ℝ) :
    sphericalPDEMatterLHS w c_s2 H₀ Psi piTilde N r =
      deriv (deriv (fun n ↦ piTilde n r)) N
        + (3 / 2) * (1 - 2 * w) * deriv (fun n ↦ piTilde n r) N
        - (9 / 2) * w * piTilde N r
        - (c_s2 / H₀ ^ 2) * ((2 / r) * deriv (piTilde N) r + deriv (deriv (piTilde N)) r) *
            Real.exp N
        + 3 * w * Psi r := by rfl

/-- Right-hand side of the matter-domination spherical PDE Eq. (4.7) (`main.tex:439-440`). -/
noncomputable def sphericalPDEMatterRHS (H₀ w : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (N r : ℝ) : ℝ :=
  let dNpi := deriv (fun n ↦ piTilde n r) N
  let drpi := deriv (piTilde N) r
  let d2rpi := deriv (deriv (piTilde N)) r
  let drdNpi := deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r
  let drPsi := deriv Psi r
  ((4 - 3 * w) / (2 * H₀ ^ 2)) * drpi ^ 2 * Real.exp N
    - ((drPsi - 2 * drdNpi) / H₀ ^ 2) * drpi * Real.exp N
    + ((3 * piTilde N r + 2 * dNpi - 2 * Psi r) / (2 * H₀ ^ 2 * r)) *
        (2 * drpi + r * d2rpi) * Real.exp N
    - (drpi ^ 2 * (2 * drpi + 3 * r * d2rpi)) / (2 * H₀ ^ 4 * r) * Real.exp (2 * N)

/-- Unapplied definitional equality for `sphericalPDEMatterRHS`. -/
theorem sphericalPDEMatterRHS_def :
    sphericalPDEMatterRHS = fun H₀ w Psi piTilde N r ↦
      let dNpi := deriv (fun n ↦ piTilde n r) N
      let drpi := deriv (piTilde N) r
      let d2rpi := deriv (deriv (piTilde N)) r
      let drdNpi := deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r
      let drPsi := deriv Psi r
      ((4 - 3 * w) / (2 * H₀ ^ 2)) * drpi ^ 2 * Real.exp N
        - ((drPsi - 2 * drdNpi) / H₀ ^ 2) * drpi * Real.exp N
        + ((3 * piTilde N r + 2 * dNpi - 2 * Psi r) / (2 * H₀ ^ 2 * r)) *
            (2 * drpi + r * d2rpi) * Real.exp N
        - (drpi ^ 2 * (2 * drpi + 3 * r * d2rpi)) / (2 * H₀ ^ 4 * r) * Real.exp (2 * N) := by rfl

/-- Pointwise evaluation of `sphericalPDEMatterRHS`. -/
@[simp]
theorem sphericalPDEMatterRHS_apply (H₀ w : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (N r : ℝ) :
    sphericalPDEMatterRHS H₀ w Psi piTilde N r =
      ((4 - 3 * w) / (2 * H₀ ^ 2)) * deriv (piTilde N) r ^ 2 * Real.exp N
        - ((deriv Psi r - 2 * deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r) / H₀ ^ 2) *
            deriv (piTilde N) r * Real.exp N
        + ((3 * piTilde N r + 2 * deriv (fun n ↦ piTilde n r) N - 2 * Psi r) /
            (2 * H₀ ^ 2 * r)) *
            (2 * deriv (piTilde N) r + r * deriv (deriv (piTilde N)) r) * Real.exp N
        - (deriv (piTilde N) r ^ 2 *
            (2 * deriv (piTilde N) r + 3 * r * deriv (deriv (piTilde N)) r)) /
            (2 * H₀ ^ 4 * r) * Real.exp (2 * N) := by rfl

/-- Predicate stating that `piTilde` solves the matter-domination spherical PDE Eq. (4.7)
on `J`. -/
def solvesSphericalPDEMatter (w c_s2 H₀ : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (J : Set (ℝ × ℝ)) : Prop :=
  ∀ N r, (N, r) ∈ J →
    sphericalPDEMatterLHS w c_s2 H₀ Psi piTilde N r =
      sphericalPDEMatterRHS H₀ w Psi piTilde N r

/-- Unapplied definitional equality for `solvesSphericalPDEMatter`. -/
theorem solvesSphericalPDEMatter_def :
    solvesSphericalPDEMatter = fun w c_s2 H₀ Psi piTilde J ↦
      ∀ N r, (N, r) ∈ J →
        sphericalPDEMatterLHS w c_s2 H₀ Psi piTilde N r =
          sphericalPDEMatterRHS H₀ w Psi piTilde N r := by rfl

/-- Unfolding lemma for `solvesSphericalPDEMatter`. -/
@[simp]
theorem solvesSphericalPDEMatter_iff (w c_s2 H₀ : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (J : Set (ℝ × ℝ)) :
    solvesSphericalPDEMatter w c_s2 H₀ Psi piTilde J ↔
      ∀ N r, (N, r) ∈ J →
        sphericalPDEMatterLHS w c_s2 H₀ Psi piTilde N r =
          sphericalPDEMatterRHS H₀ w Psi piTilde N r := by rfl

/-- Equivalence between Eq. (4.3) in matter domination ($\Omega_m = 1$, $H_0 \neq 0$,
time-independent $\Psi$) and Eq. (4.7) (`eq:sphericalPDEmatter`). -/
theorem solvesSphericalPDE_matterDom_iff {w c_s2 H₀ : ℝ} (hH₀ : H₀ ≠ 0)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (J : Set (ℝ × ℝ)) :
    solvesSphericalPDE w c_s2 (hubble H₀ 1 w) (fun _ r ↦ Psi r) piTilde J ↔
      solvesSphericalPDEMatter w c_s2 H₀ Psi piTilde J := by
  have hdlog_fun :
      deriv (fun n ↦ Real.log (hubble H₀ 1 w n)) = fun _ ↦ (-1 / 2 : ℝ) := by
    ext n; exact deriv_log_hubble_matterDom hH₀ w n
  have hident : ∀ N r,
      sphericalPDELHS w c_s2 (hubble H₀ 1 w) (fun _ s ↦ Psi s) piTilde N r =
        sphericalPDEMatterLHS w c_s2 H₀ Psi piTilde N r ∧
      sphericalPDERHS w (hubble H₀ 1 w) (fun _ s ↦ Psi s) piTilde N r =
        sphericalPDEMatterRHS H₀ w Psi piTilde N r := by
    intro N r
    have hd1 : deriv (fun n ↦ Real.log (hubble H₀ 1 w n)) N = -1 / 2 :=
      deriv_log_hubble_matterDom hH₀ w N
    have hd2 : deriv (deriv (fun n ↦ Real.log (hubble H₀ 1 w n))) N = 0 := by
      rw [hdlog_fun, deriv_const]
    have h_neg : Real.exp (-N) = (Real.exp N)⁻¹ := Real.exp_neg N
    have h_two : Real.exp (2 * N) = Real.exp N ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hH2 : hubble H₀ 1 w N ^ 2 = H₀ ^ 2 * (Real.exp N)⁻¹ := by
      rw [hubble_apply, Real.sq_sqrt (by rw [hubbleSq_matterDom]; positivity),
        hubbleSq_matterDom, h_neg]
    have hH4 : hubble H₀ 1 w N ^ 4 = H₀ ^ 4 * (Real.exp N ^ 2)⁻¹ := by
      calc hubble H₀ 1 w N ^ 4 = (hubble H₀ 1 w N ^ 2) ^ 2 := by ring
        _ = (H₀ ^ 2 * (Real.exp N)⁻¹) ^ 2 := by rw [hH2]
        _ = H₀ ^ 4 * (Real.exp N ^ 2)⁻¹ := by ring
    rw [sphericalPDELHS_apply, sphericalPDERHS_apply, sphericalPDEMatterLHS_apply,
      sphericalPDEMatterRHS_apply, hd1, hd2, hH2, hH4, h_two]
    simp only [deriv_const]
    have hH0sq : H₀ ^ 2 ≠ 0 := pow_ne_zero 2 hH₀
    have hexp_ne : Real.exp N ≠ 0 := (Real.exp_pos N).ne'
    constructor
    · field_simp; ring
    · by_cases hr0 : r = 0
      · subst hr0; simp only [mul_zero, div_zero, zero_mul, sub_zero, add_zero]
        field_simp; ring
      · field_simp; ring
  constructor
  · intro hsol N r hNr
    have ⟨hl, hr⟩ := hident N r
    rw [← hl, ← hr]
    exact hsol N r hNr
  · intro hsol N r hNr
    have ⟨hl, hr⟩ := hident N r
    rw [hl, hr]
    exact hsol N r hNr

/-- Exact linear matter-domination equilibrium: when $\Psi(r) = \Psi_0$ is constant,
$\tilde{\pi}(N, r) = \frac{2}{3} \Psi_0$ solves Eq. (4.7) on any set `J` for all $w, c_s^2$ and
$H_0 \neq 0$. -/
theorem linear_eq_matterDom (w c_s2 H₀ Ψ₀ : ℝ) (J : Set (ℝ × ℝ)) :
    solvesSphericalPDEMatter w c_s2 H₀ (fun _ ↦ Ψ₀) (fun _ _ ↦ (2 / 3) * Ψ₀) J := by
  intro N r _
  rw [sphericalPDEMatterLHS_apply, sphericalPDEMatterRHS_apply]
  simp only [deriv_const, deriv_const', mul_zero, zero_mul, add_zero, sub_zero,
    zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- General homogeneous solution $u(N) = c_1 e^{-3N/2} + c_2 e^{3wN}$ of the linearized
matter-domination ODE $u'' + \frac{3}{2}(1 - 2w)u' - \frac{9}{2}w u = 0$, and asymptotic decay
to $0$ as $N \to +\infty$ for $w < 0$ (`main.tex` line 442). -/
theorem linearizedMatterODE_sol (w c₁ c₂ N : ℝ) :
    let u : ℝ → ℝ := fun n ↦ c₁ * Real.exp (-3 / 2 * n) + c₂ * Real.exp (3 * w * n)
    deriv (deriv u) N + (3 / 2) * (1 - 2 * w) * deriv u N - (9 / 2) * w * u N = 0 := by
  intro u
  have hd1 : ∀ n, HasDerivAt u
      (c₁ * (Real.exp (-3 / 2 * n) * (-3 / 2)) + c₂ * (Real.exp (3 * w * n) * (3 * w))) n := by
    intro n
    have ha : HasDerivAt (fun m : ℝ ↦ c₁ * Real.exp (-3 / 2 * m))
        (c₁ * (Real.exp (-3 / 2 * n) * (-3 / 2))) n := by
      simpa using (((hasDerivAt_id n).const_mul (-3 / 2 : ℝ)).exp).const_mul c₁
    have hb : HasDerivAt (fun m : ℝ ↦ c₂ * Real.exp (3 * w * m))
        (c₂ * (Real.exp (3 * w * n) * (3 * w))) n := by
      simpa using (((hasDerivAt_id n).const_mul (3 * w)).exp).const_mul c₂
    exact ha.fun_add hb
  have hdu_fun : deriv u = fun n ↦
      c₁ * (Real.exp (-3 / 2 * n) * (-3 / 2)) + c₂ * (Real.exp (3 * w * n) * (3 * w)) := by
    ext n; exact (hd1 n).deriv
  have hd2 : deriv (deriv u) N =
      (-3 / 2) * c₁ * (Real.exp (-3 / 2 * N) * (-3 / 2)) +
        (3 * w) * c₂ * (Real.exp (3 * w * N) * (3 * w)) := by
    rw [hdu_fun]
    have ha : HasDerivAt (fun m : ℝ ↦ c₁ * (Real.exp (-3 / 2 * m) * (-3 / 2)))
        (c₁ * (Real.exp (-3 / 2 * N) * (-3 / 2) * (-3 / 2))) N := by
      have h := (((hasDerivAt_id N).const_mul (-3 / 2 : ℝ)).exp).mul_const (-3 / 2 : ℝ) |>.const_mul
        c₁
      simpa using h
    have hb : HasDerivAt (fun m : ℝ ↦ c₂ * (Real.exp (3 * w * m) * (3 * w)))
        (c₂ * (Real.exp (3 * w * N) * (3 * w) * (3 * w))) N := by
      have h := (((hasDerivAt_id N).const_mul (3 * w)).exp).mul_const (3 * w) |>.const_mul c₂
      simpa using h
    rw [(ha.fun_add hb).deriv]
    ring
  rw [(hd1 N).deriv, hd2]
  dsimp only [u]
  ring

/-- Linear stability for $w < 0$: every homogeneous mode $c_1 e^{-3N/2} + c_2 e^{3wN}$ solves the
linearized matter-domination ODE and tends to $0$ as $N \to +\infty$. -/
theorem linearizedMatterODE_decay {w c₁ c₂ : ℝ} (hw : w < 0) :
    let u : ℝ → ℝ := fun N ↦ c₁ * Real.exp (-3 / 2 * N) + c₂ * Real.exp (3 * w * N)
    (∀ N : ℝ, deriv (deriv u) N + (3 / 2) * (1 - 2 * w) * deriv u N - (9 / 2) * w * u N = 0) ∧
    Tendsto u atTop (𝓝 0) := by
  refine ⟨fun N ↦ linearizedMatterODE_sol w c₁ c₂ N, ?_⟩
  have h1 : Tendsto (fun N : ℝ ↦ c₁ * Real.exp (-3 / 2 * N)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun N : ℝ ↦ (3 / 2 : ℝ) * N) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have hexp : Tendsto (fun N : ℝ ↦ Real.exp (-3 / 2 * N)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun N ↦ ?_
      dsimp only [Function.comp_def]; congr 1; ring
    simpa only [mul_zero] using hexp.const_mul c₁
  have h2 : Tendsto (fun N : ℝ ↦ c₂ * Real.exp (3 * w * N)) atTop (𝓝 0) := by
    have hpos : 0 < -(3 * w) := by linarith
    have hmul : Tendsto (fun N : ℝ ↦ -(3 * w) * N) atTop atTop :=
      tendsto_id.const_mul_atTop hpos
    have hexp : Tendsto (fun N : ℝ ↦ Real.exp (3 * w * N)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun N ↦ ?_
      dsimp only [Function.comp_def]; congr 1; ring
    simpa only [mul_zero] using hexp.const_mul c₂
  simpa only [add_zero] using h1.add h2

/-! ### 4. Separation near a Potential Extremum into $(\epsilon_0, \epsilon_2)$ -/

/-- Quadratic potential expansion $\Psi(r) = \Psi_0 + \frac{1}{2} r^2 H_0^2 \Psi_2$ near an
extremum, Eq. (4.8) of `arXiv:2204.13098v1`. -/
noncomputable def potentialQuad (Ψ₀ H₀ Ψ₂ r : ℝ) : ℝ :=
  Ψ₀ + (1 / 2) * r ^ 2 * H₀ ^ 2 * Ψ₂

/-- Unapplied definitional equality for `potentialQuad`. -/
theorem potentialQuad_def :
    potentialQuad = fun Ψ₀ H₀ Ψ₂ r ↦ Ψ₀ + (1 / 2) * r ^ 2 * H₀ ^ 2 * Ψ₂ := by rfl

/-- Pointwise evaluation of `potentialQuad`. -/
@[simp]
theorem potentialQuad_apply (Ψ₀ H₀ Ψ₂ r : ℝ) :
    potentialQuad Ψ₀ H₀ Ψ₂ r = Ψ₀ + (1 / 2) * r ^ 2 * H₀ ^ 2 * Ψ₂ := by rfl

/-- Extremum ansatz $\tilde{\pi}(N, r) = \frac{2}{3}\Psi_0 + \frac{1}{3} r^2 H_0^2 \Psi_2 +
\frac{4 c_s^2}{5 - 15 w}\Psi_2 e^N + \epsilon_0(N) + \frac{1}{2} r^2 H_0^2 \epsilon_2(N)$,
Eq. (4.9) of `arXiv:2204.13098v1`. -/
noncomputable def piTildeAnsatz (w c_s2 Ψ₀ H₀ Ψ₂ : ℝ) (eps₀ eps₂ : ℝ → ℝ)
    (N r : ℝ) : ℝ :=
  (2 / 3) * Ψ₀ + (1 / 3) * r ^ 2 * H₀ ^ 2 * Ψ₂
    + (4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N
    + eps₀ N + (1 / 2) * r ^ 2 * H₀ ^ 2 * eps₂ N

/-- Unapplied definitional equality for `piTildeAnsatz`. -/
theorem piTildeAnsatz_def :
    piTildeAnsatz = fun w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ N r ↦
      (2 / 3) * Ψ₀ + (1 / 3) * r ^ 2 * H₀ ^ 2 * Ψ₂
        + (4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N
        + eps₀ N + (1 / 2) * r ^ 2 * H₀ ^ 2 * eps₂ N := by rfl

/-- Pointwise evaluation of `piTildeAnsatz`. -/
@[simp]
theorem piTildeAnsatz_apply (w c_s2 Ψ₀ H₀ Ψ₂ : ℝ) (eps₀ eps₂ : ℝ → ℝ) (N r : ℝ) :
    piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ N r =
      (2 / 3) * Ψ₀ + (1 / 3) * r ^ 2 * H₀ ^ 2 * Ψ₂
        + (4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N
        + eps₀ N + (1 / 2) * r ^ 2 * H₀ ^ 2 * eps₂ N := by rfl

/-- Left-hand side of the $\epsilon_0$ ODE Eq. (4.10) (`eq:epsilon0`). -/
noncomputable def epsilon0ODELHS (w : ℝ) (eps₀ : ℝ → ℝ) (N : ℝ) : ℝ :=
  deriv (deriv eps₀) N + (3 / 2) * (1 - 2 * w) * deriv eps₀ N - (9 / 2) * w * eps₀ N

/-- Unapplied definitional equality for `epsilon0ODELHS`. -/
theorem epsilon0ODELHS_def :
    epsilon0ODELHS = fun w eps₀ N ↦
      deriv (deriv eps₀) N + (3 / 2) * (1 - 2 * w) * deriv eps₀ N - (9 / 2) * w * eps₀ N := by rfl

/-- Pointwise evaluation of `epsilon0ODELHS`. -/
@[simp]
theorem epsilon0ODELHS_apply (w : ℝ) (eps₀ : ℝ → ℝ) (N : ℝ) :
    epsilon0ODELHS w eps₀ N =
      deriv (deriv eps₀) N + (3 / 2) * (1 - 2 * w) * deriv eps₀ N - (9 / 2) * w * eps₀ N := by rfl

/-- Right-hand side of the $\epsilon_0$ ODE Eq. (4.10) (`eq:epsilon0`). -/
noncomputable def epsilon0ODERHS (w c_s2 Ψ₂ : ℝ) (eps₀ eps₂ : ℝ → ℝ) (N : ℝ) : ℝ :=
  (1 / 2) * (2 * Ψ₂ + 3 * eps₂ N) *
      (3 * eps₀ N + 2 * deriv eps₀ N + (4 * c_s2 / (1 - 3 * w)) * Ψ₂ * Real.exp N) * Real.exp N
    + 3 * c_s2 * eps₂ N * Real.exp N

/-- Unapplied definitional equality for `epsilon0ODERHS`. -/
theorem epsilon0ODERHS_def :
    epsilon0ODERHS = fun w c_s2 Ψ₂ eps₀ eps₂ N ↦
      (1 / 2) * (2 * Ψ₂ + 3 * eps₂ N) *
          (3 * eps₀ N + 2 * deriv eps₀ N + (4 * c_s2 / (1 - 3 * w)) * Ψ₂ * Real.exp N) *
          Real.exp N
        + 3 * c_s2 * eps₂ N * Real.exp N := by rfl

/-- Pointwise evaluation of `epsilon0ODERHS`. -/
@[simp]
theorem epsilon0ODERHS_apply (w c_s2 Ψ₂ : ℝ) (eps₀ eps₂ : ℝ → ℝ) (N : ℝ) :
    epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N =
      (1 / 2) * (2 * Ψ₂ + 3 * eps₂ N) *
          (3 * eps₀ N + 2 * deriv eps₀ N + (4 * c_s2 / (1 - 3 * w)) * Ψ₂ * Real.exp N) *
          Real.exp N
        + 3 * c_s2 * eps₂ N * Real.exp N := by rfl

/-- Predicate stating that `(eps₀, eps₂)` solves the $\epsilon_0$ ODE Eq. (4.10) on `I`. -/
def solvesEpsilon0ODE (w c_s2 Ψ₂ : ℝ) (eps₀ eps₂ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ N ∈ I, epsilon0ODELHS w eps₀ N = epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N

/-- Unapplied definitional equality for `solvesEpsilon0ODE`. -/
theorem solvesEpsilon0ODE_def :
    solvesEpsilon0ODE = fun w c_s2 Ψ₂ eps₀ eps₂ I ↦
      ∀ N ∈ I, epsilon0ODELHS w eps₀ N = epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N := by rfl

/-- Unfolding lemma for `solvesEpsilon0ODE`. -/
@[simp]
theorem solvesEpsilon0ODE_iff (w c_s2 Ψ₂ : ℝ) (eps₀ eps₂ : ℝ → ℝ) (I : Set ℝ) :
    solvesEpsilon0ODE w c_s2 Ψ₂ eps₀ eps₂ I ↔
      ∀ N ∈ I, epsilon0ODELHS w eps₀ N = epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N := by rfl

/-- Left-hand side of the $\epsilon_2$ ODE Eq. (4.11) (`eq:epsilon2`). -/
noncomputable def epsilon2ODELHS (w : ℝ) (eps₂ : ℝ → ℝ) (N : ℝ) : ℝ :=
  deriv (deriv eps₂) N + (3 / 2) * (1 - 2 * w) * deriv eps₂ N - (9 / 2) * w * eps₂ N

/-- Unapplied definitional equality for `epsilon2ODELHS`. -/
theorem epsilon2ODELHS_def :
    epsilon2ODELHS = fun w eps₂ N ↦
      deriv (deriv eps₂) N + (3 / 2) * (1 - 2 * w) * deriv eps₂ N - (9 / 2) * w * eps₂ N := by rfl

/-- Pointwise evaluation of `epsilon2ODELHS`. -/
@[simp]
theorem epsilon2ODELHS_apply (w : ℝ) (eps₂ : ℝ → ℝ) (N : ℝ) :
    epsilon2ODELHS w eps₂ N =
      deriv (deriv eps₂) N + (3 / 2) * (1 - 2 * w) * deriv eps₂ N - (9 / 2) * w * eps₂ N := by rfl

/-- Right-hand side of the $\epsilon_2$ ODE Eq. (4.11) (`eq:epsilon2`). -/
noncomputable def epsilon2ODERHS (w Ψ₂ : ℝ) (eps₂ : ℝ → ℝ) (N : ℝ) : ℝ :=
  ((2 / 3) * Ψ₂ + eps₂ N) *
      ((1 / 3) * (2 - 6 * w) * Ψ₂ + (1 / 2) * (17 - 6 * w) * eps₂ N + 7 * deriv eps₂ N) *
      Real.exp N
    - 5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3 * Real.exp (2 * N)

/-- Unapplied definitional equality for `epsilon2ODERHS`. -/
theorem epsilon2ODERHS_def :
    epsilon2ODERHS = fun w Ψ₂ eps₂ N ↦
      ((2 / 3) * Ψ₂ + eps₂ N) *
          ((1 / 3) * (2 - 6 * w) * Ψ₂ + (1 / 2) * (17 - 6 * w) * eps₂ N + 7 * deriv eps₂ N) *
          Real.exp N
        - 5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3 * Real.exp (2 * N) := by rfl

/-- Pointwise evaluation of `epsilon2ODERHS`. -/
@[simp]
theorem epsilon2ODERHS_apply (w Ψ₂ : ℝ) (eps₂ : ℝ → ℝ) (N : ℝ) :
    epsilon2ODERHS w Ψ₂ eps₂ N =
      ((2 / 3) * Ψ₂ + eps₂ N) *
          ((1 / 3) * (2 - 6 * w) * Ψ₂ + (1 / 2) * (17 - 6 * w) * eps₂ N + 7 * deriv eps₂ N) *
          Real.exp N
        - 5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3 * Real.exp (2 * N) := by rfl

/-- Predicate stating that `eps₂` solves the $\epsilon_2$ ODE Eq. (4.11) on `I`. -/
def solvesEpsilon2ODE (w Ψ₂ : ℝ) (eps₂ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ N ∈ I, epsilon2ODELHS w eps₂ N = epsilon2ODERHS w Ψ₂ eps₂ N

/-- Unapplied definitional equality for `solvesEpsilon2ODE`. -/
theorem solvesEpsilon2ODE_def :
    solvesEpsilon2ODE = fun w Ψ₂ eps₂ I ↦
      ∀ N ∈ I, epsilon2ODELHS w eps₂ N = epsilon2ODERHS w Ψ₂ eps₂ N := by rfl

/-- Unfolding lemma for `solvesEpsilon2ODE`. -/
@[simp]
theorem solvesEpsilon2ODE_iff (w Ψ₂ : ℝ) (eps₂ : ℝ → ℝ) (I : Set ℝ) :
    solvesEpsilon2ODE w Ψ₂ eps₂ I ↔
      ∀ N ∈ I, epsilon2ODELHS w eps₂ N = epsilon2ODERHS w Ψ₂ eps₂ N := by rfl

/-- Exact polynomial separation identity for the extremum ansatz Eq. (4.9) inside the
matter-domination spherical PDE Eq. (4.7). -/
theorem piTildeAnsatz_sphericalPDEMatter_sub_eq
    {w c_s2 Ψ₀ H₀ Ψ₂ N r : ℝ} (hH₀ : H₀ ≠ 0) (hw : w ≠ 1 / 3) (hr : r ≠ 0)
    {eps₀ eps₂ : ℝ → ℝ} (h0 : ContDiffAt ℝ 2 eps₀ N) (h2 : ContDiffAt ℝ 2 eps₂ N) :
    sphericalPDEMatterLHS w c_s2 H₀ (potentialQuad Ψ₀ H₀ Ψ₂)
        (piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂) N r -
      sphericalPDEMatterRHS H₀ w (potentialQuad Ψ₀ H₀ Ψ₂)
        (piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂) N r =
      (epsilon0ODELHS w eps₀ N - epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N) +
        (1 / 2) * H₀ ^ 2 * r ^ 2 * (epsilon2ODELHS w eps₂ N - epsilon2ODERHS w Ψ₂ eps₂ N) := by
  let α := (4 * c_s2 / (5 - 15 * w)) * Ψ₂
  have hd_N : ∀ s m : ℝ, DifferentiableAt ℝ eps₀ m → DifferentiableAt ℝ eps₂ m →
      deriv (fun n ↦ piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ n s) m =
        α * Real.exp m + deriv eps₀ m + (1 / 2) * s ^ 2 * H₀ ^ 2 * deriv eps₂ m := by
    intro s m hm0 hm2
    have hda : DifferentiableAt ℝ (fun n ↦ (2 / 3) * Ψ₀ + (1 / 3) * s ^ 2 * H₀ ^ 2 * Ψ₂) m :=
      differentiableAt_const _
    have hdb : DifferentiableAt ℝ (fun n ↦ α * Real.exp n) m :=
      (Real.differentiableAt_exp).const_mul α
    have hdc : DifferentiableAt ℝ (fun n ↦ (1 / 2) * s ^ 2 * H₀ ^ 2 * eps₂ n) m :=
      hm2.const_mul _
    rw [show (fun n ↦ piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ n s) =
        fun n ↦ ((2 / 3) * Ψ₀ + (1 / 3) * s ^ 2 * H₀ ^ 2 * Ψ₂ + α * Real.exp n + eps₀ n) +
          (1 / 2) * s ^ 2 * H₀ ^ 2 * eps₂ n from rfl,
      deriv_fun_add ((hda.fun_add hdb).fun_add hm0) hdc,
      deriv_fun_add (hda.fun_add hdb) hm0,
      deriv_fun_add hda hdb, deriv_const, deriv_const_mul _ Real.differentiableAt_exp,
      Real.deriv_exp, deriv_const_mul _ hm2]
    ring
  have h0_ev : ∀ᶠ m in 𝓝 N, DifferentiableAt ℝ eps₀ m :=
    h0.eventually_differentiableAt (by norm_num)
  have h2_ev : ∀ᶠ m in 𝓝 N, DifferentiableAt ℝ eps₂ m :=
    h2.eventually_differentiableAt (by norm_num)
  have hd0_1 : HasDerivAt eps₀ (deriv eps₀ N) N := (h0.differentiableAt two_ne_zero).hasDerivAt
  have hd2_1 : HasDerivAt eps₂ (deriv eps₂ N) N := (h2.differentiableAt two_ne_zero).hasDerivAt
  have hd0_2 : HasDerivAt (deriv eps₀) (deriv (deriv eps₀) N) N := contDiffAt_deriv_of_two h0
  have hd2_2 : HasDerivAt (deriv eps₂) (deriv (deriv eps₂) N) N := contDiffAt_deriv_of_two h2
  have hd_N_r :
      deriv (fun n ↦ piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ n r) N =
        α * Real.exp N + deriv eps₀ N + (1 / 2) * r ^ 2 * H₀ ^ 2 * deriv eps₂ N :=
    hd_N r N hd0_1.differentiableAt hd2_1.differentiableAt
  have hd2_N_r :
      deriv (deriv (fun n ↦ piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ n r)) N =
        α * Real.exp N + deriv (deriv eps₀) N +
          (1 / 2) * r ^ 2 * H₀ ^ 2 * deriv (deriv eps₂) N := by
    have hev : (fun m ↦ deriv (fun n ↦ piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ n r) m) =ᶠ[𝓝 N]
        (fun m ↦ α * Real.exp m + deriv eps₀ m + (1 / 2) * r ^ 2 * H₀ ^ 2 * deriv eps₂ m) := by
      filter_upwards [h0_ev, h2_ev] with m hm0 hm2
      exact hd_N r m hm0 hm2
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hdb : DifferentiableAt ℝ (fun m ↦ α * Real.exp m) N :=
      Real.differentiableAt_exp.const_mul α
    have hdc : DifferentiableAt ℝ (fun m ↦ (1 / 2) * r ^ 2 * H₀ ^ 2 * deriv eps₂ m) N :=
      hd2_2.differentiableAt.const_mul _
    rw [deriv_fun_add (hdb.fun_add hd0_2.differentiableAt) hdc,
      deriv_fun_add hdb hd0_2.differentiableAt, deriv_const_mul _ Real.differentiableAt_exp,
      Real.deriv_exp, deriv_const_mul _ hd2_2.differentiableAt]
  have hdr_dN :
      deriv (fun s ↦ deriv (fun n ↦ piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ n s) N) r =
        r * H₀ ^ 2 * deriv eps₂ N := by
    have heq : (fun s ↦ deriv (fun n ↦ piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ n s) N) =
        (fun s ↦ α * Real.exp N + deriv eps₀ N + (1 / 2) * s ^ 2 * H₀ ^ 2 * deriv eps₂ N) := by
      ext s; exact hd_N s N hd0_1.differentiableAt hd2_1.differentiableAt
    have hd := (hasDerivAt_const r (α * Real.exp N + deriv eps₀ N)).fun_add
      ((((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).mul_const (H₀ ^ 2)).mul_const (deriv eps₂ N))
    rw [heq, hd.deriv]; ring
  have hdr_pi_fun :
      deriv (piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ N) =
        fun s ↦ s * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N) := by
    ext s
    have h1 := (hasDerivAt_const s ((2 / 3) * Ψ₀)).fun_add
      ((((hasDerivAt_pow 2 s).const_mul (1 / 3 : ℝ)).mul_const (H₀ ^ 2)).mul_const Ψ₂)
    have h2 := (h1.fun_add (hasDerivAt_const s (α * Real.exp N))).fun_add
      (hasDerivAt_const s (eps₀ N))
    have h3 := h2.fun_add
      ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const (H₀ ^ 2)).mul_const (eps₂ N))
    change deriv (fun t ↦ (2 / 3) * Ψ₀ + (1 / 3) * t ^ 2 * H₀ ^ 2 * Ψ₂ +
      α * Real.exp N + eps₀ N + (1 / 2) * t ^ 2 * H₀ ^ 2 * eps₂ N) s = _
    rw [h3.deriv]; ring
  have hdr_pi :
      deriv (piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ N) r =
        r * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N) := by
    rw [hdr_pi_fun]
  have hd2r_pi :
      deriv (deriv (piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂ N)) r =
        H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N) := by
    rw [hdr_pi_fun]
    have h : HasDerivAt (fun s : ℝ ↦ s * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N))
        (1 * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N)) r :=
      ((hasDerivAt_id r).mul_const (H₀ ^ 2)).mul_const ((2 / 3) * Ψ₂ + eps₂ N)
    rw [h.deriv, one_mul]
  have hdr_Psi : deriv (potentialQuad Ψ₀ H₀ Ψ₂) r = r * H₀ ^ 2 * Ψ₂ := by
    have hd := (hasDerivAt_const r Ψ₀).fun_add
      ((((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).mul_const (H₀ ^ 2)).mul_const Ψ₂)
    rw [show potentialQuad Ψ₀ H₀ Ψ₂ = fun s ↦ Ψ₀ + (1 / 2) * s ^ 2 * H₀ ^ 2 * Ψ₂ from rfl,
      hd.deriv]
    ring
  have hw1 : 1 - 3 * w ≠ 0 := by intro h; apply hw; linarith
  have hw5 : 5 - 15 * w ≠ 0 := by intro h; apply hw; linarith
  rw [sphericalPDEMatterLHS_apply, sphericalPDEMatterRHS_apply, hd2_N_r, hd_N_r, hdr_pi, hd2r_pi,
    hdr_dN, hdr_Psi, potentialQuad_apply, piTildeAnsatz_apply,
    epsilon0ODELHS_apply, epsilon0ODERHS_apply, epsilon2ODELHS_apply, epsilon2ODERHS_apply]
  dsimp only [α]
  have hexp : Real.exp (2 * N) = Real.exp N ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp, show (5 - 15 * w : ℝ) = 5 * (1 - 3 * w) by ring]
  field_simp
  ring

/-- Bidirectional separation of the extremum ansatz Eq. (4.9) in the matter-domination
spherical PDE Eq. (4.7) for $H_0 \neq 0$ and $w \neq 1/3$ (`main.tex:445-461`). -/
theorem piTildeAnsatz_solvesSphericalPDEMatter_iff
    {w c_s2 Ψ₀ H₀ Ψ₂ : ℝ} (hH₀ : H₀ ≠ 0) (hw : w ≠ 1 / 3)
    {eps₀ eps₂ : ℝ → ℝ} {I : Set ℝ}
    (h0 : ∀ N ∈ I, ContDiffAt ℝ 2 eps₀ N) (h2 : ∀ N ∈ I, ContDiffAt ℝ 2 eps₂ N) :
    solvesSphericalPDEMatter w c_s2 H₀ (potentialQuad Ψ₀ H₀ Ψ₂)
        (piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂) (I ×ˢ Set.Ioi (0 : ℝ)) ↔
      solvesEpsilon0ODE w c_s2 Ψ₂ eps₀ eps₂ I ∧ solvesEpsilon2ODE w Ψ₂ eps₂ I := by
  constructor
  · intro hsol
    have hsep : ∀ N ∈ I, ∀ r : ℝ, 0 < r →
        (epsilon0ODELHS w eps₀ N - epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N) +
          (1 / 2) * H₀ ^ 2 * r ^ 2 *
            (epsilon2ODELHS w eps₂ N - epsilon2ODERHS w Ψ₂ eps₂ N) = 0 := by
      intro N hN r hr
      have hres := piTildeAnsatz_sphericalPDEMatter_sub_eq (w := w) (c_s2 := c_s2) (Ψ₀ := Ψ₀)
        (Ψ₂ := Ψ₂) hH₀ hw hr.ne' (h0 N hN) (h2 N hN)
      rw [hsol N r ⟨hN, hr⟩, sub_self] at hres
      exact hres.symm
    refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
    · have h1 := hsep N hN 1 zero_lt_one
      have h2' := hsep N hN 2 zero_lt_two
      have ha : epsilon0ODELHS w eps₀ N - epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N = 0 := by
        linarith
      exact sub_eq_zero.mp ha
    · have h1 := hsep N hN 1 zero_lt_one
      have h2' := hsep N hN 2 zero_lt_two
      have hb :
          (1 / 2) * H₀ ^ 2 * (epsilon2ODELHS w eps₂ N - epsilon2ODERHS w Ψ₂ eps₂ N) = 0 := by
        linarith
      have hH_ne : (1 / 2 : ℝ) * H₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hH₀)
      rcases mul_eq_zero.mp hb with hzero | he2
      · exact absurd hzero hH_ne
      · exact sub_eq_zero.mp he2
  · rintro ⟨hs0, hs2⟩ N r ⟨hN, hr : 0 < r⟩
    have hres := piTildeAnsatz_sphericalPDEMatter_sub_eq (w := w) (c_s2 := c_s2) (Ψ₀ := Ψ₀)
      (Ψ₂ := Ψ₂) hH₀ hw hr.ne' (h0 N hN) (h2 N hN)
    rw [hs0 N hN, hs2 N hN, sub_self, sub_self, mul_zero, add_zero] at hres
    exact sub_eq_zero.mp hres

end

end Papers.arxiv_2204_13098
