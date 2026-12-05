module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05954.WaterWaveEquations

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Variational Derivatives of the Water Wave Residual and Non-Vacuity Witness

This module formalizes the analytical Fréchet/variational derivatives of the traveling water wave
residual operator from Section 2.2 (`eq:R:frechet`, `eq:dot:R:def`, `eq:lin:R`), the constant-mode
kernel property (Remark `rmk:eta:mean`), the zero-amplitude linearization (`eq:uhat:zro:amp`), and
a concrete smooth intended-domain non-vacuity witness for `arXiv:2208.05954v2`, proven under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.linSurfaceArclengthSq`, `linSurfaceCurvature`, `linBernoulliExpr`,
  and `linResidualOp`: directional variations `J̇`, `κ̇`, the linearized Bernoulli expression, and
  the Fréchet derivative `D_q ℛ[q] q̇`.
* `Papers.arxiv_2208_05954.hasDerivAt_surfaceArclengthSq`, `hasDerivAt_surfaceCurvature`,
  `hasDerivAt_bernoulliExpr`, and `hasDerivAt_residualOp`: rigorous variational derivatives at
  `ε = 0` via `HasDerivAt` under smoothness and the nonzero arclength guard `J ≠ 0`.
* `Papers.arxiv_2208_05954.linResidualOp_const_eta`: constant perturbations `(c, 0, 0)` lie in
  the kernel of `D_q ℛ[η, τ, b]`.
* `Papers.arxiv_2208_05954.linSurfaceArclengthSq_zero_amp`, `linSurfaceCurvature_zero_amp`, and
  `linResidualOp_zero_amp`: exact zero-amplitude linearization formulas at the flat state `η = 0`.
* `Papers.arxiv_2208_05954.sampleWaveProfile`: concrete smooth, real, even, mean-zero wave
  profile `a * cos α₁` with explicit Hilbert transform, arclength `1 + 2 a cos α₁ + a²`, strict
  positivity `J > 0` for `0 < a < 1 / 2`, and vanishing physical mean after shift adjustment.

## Source correspondence

* `bifurcation.tex` `eq:R:frechet`, `eq:dot:R:def`, `eq:lin:R`: `linSurfaceArclengthSq`,
  `linSurfaceCurvature`, `linBernoulliExpr`, `linResidualOp`, `hasDerivAt_surfaceArclengthSq`,
  `hasDerivAt_surfaceCurvature`, `hasDerivAt_bernoulliExpr`, `hasDerivAt_residualOp`.
* `bifurcation.tex` `rmk:eta:mean`, `eq:uhat:zro:amp`: `linResidualOp_const_eta`,
  `linResidualOp_zero_amp`, `sampleWaveProfile`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate Real

namespace Papers.arxiv_2208_05954

/-- Positivity of the period `2 * π` for `Circle2Pi`. -/
local instance instFactPosTwoPiVariational : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 7: Variational Derivative Formulas via `HasDerivAt` -/

/-- Directional variation `J̇ = 2 ((1 + ∂_α ξ)(∂_α ξ̇) + (∂_α η)(∂_α η̇))`. -/
def linSurfaceArclengthSq (k : ℝ) (η η_dot : Torus2 → ℝ) (x : Torus2) : ℝ :=
  2 * ((1 + dirDeriv k (hilbertTransform k η) x) * dirDeriv k (hilbertTransform k η_dot) x +
    dirDeriv k η x * dirDeriv k η_dot x)

theorem linSurfaceArclengthSq_def (k : ℝ) (η η_dot : Torus2 → ℝ) :
    linSurfaceArclengthSq k η η_dot = fun x : Torus2 ↦
      2 * ((1 + dirDeriv k (hilbertTransform k η) x) * dirDeriv k (hilbertTransform k η_dot) x +
        dirDeriv k η x * dirDeriv k η_dot x) := by
  rfl

theorem linSurfaceArclengthSq_apply (k : ℝ) (η η_dot : Torus2 → ℝ) (x : Torus2) :
    linSurfaceArclengthSq k η η_dot x =
      2 * ((1 + dirDeriv k (hilbertTransform k η) x) * dirDeriv k (hilbertTransform k η_dot) x +
        dirDeriv k η x * dirDeriv k η_dot x) := by
  rfl

/-- Directional variation `κ̇` of the free-surface curvature. -/
def linSurfaceCurvature (k : ℝ) (η η_dot : Torus2 → ℝ) (x : Torus2) : ℝ :=
  let ξ := hilbertTransform k η
  let ξ_dot := hilbertTransform k η_dot
  let J := surfaceArclengthSq k η x
  let κ := surfaceCurvature k η x
  let J_dot := linSurfaceArclengthSq k η η_dot x;
  -(3 * κ / (2 * J)) * J_dot +
    (1 / J ^ ((3 : ℝ) / 2)) *
      (dirDeriv k (dirDeriv k η) x * dirDeriv k ξ_dot x +
       (1 + dirDeriv k ξ x) * dirDeriv k (dirDeriv k η_dot) x -
       dirDeriv k (dirDeriv k ξ) x * dirDeriv k η_dot x -
       dirDeriv k η x * dirDeriv k (dirDeriv k ξ_dot) x)

theorem linSurfaceCurvature_def (k : ℝ) (η η_dot : Torus2 → ℝ) :
    linSurfaceCurvature k η η_dot = fun x : Torus2 ↦
      -(3 * surfaceCurvature k η x / (2 * surfaceArclengthSq k η x)) *
        linSurfaceArclengthSq k η η_dot x +
        (1 / (surfaceArclengthSq k η x) ^ ((3 : ℝ) / 2)) *
          (dirDeriv k (dirDeriv k η) x * dirDeriv k (hilbertTransform k η_dot) x +
           (1 + dirDeriv k (hilbertTransform k η) x) * dirDeriv k (dirDeriv k η_dot) x -
           dirDeriv k (dirDeriv k (hilbertTransform k η)) x * dirDeriv k η_dot x -
           dirDeriv k η x * dirDeriv k (dirDeriv k (hilbertTransform k η_dot)) x) := by
  rfl

theorem linSurfaceCurvature_apply (k : ℝ) (η η_dot : Torus2 → ℝ) (x : Torus2) :
    linSurfaceCurvature k η η_dot x =
      -(3 * surfaceCurvature k η x / (2 * surfaceArclengthSq k η x)) *
        linSurfaceArclengthSq k η η_dot x +
        (1 / (surfaceArclengthSq k η x) ^ ((3 : ℝ) / 2)) *
          (dirDeriv k (dirDeriv k η) x * dirDeriv k (hilbertTransform k η_dot) x +
           (1 + dirDeriv k (hilbertTransform k η) x) * dirDeriv k (dirDeriv k η_dot) x -
           dirDeriv k (dirDeriv k (hilbertTransform k η)) x * dirDeriv k η_dot x -
           dirDeriv k η x * dirDeriv k (dirDeriv k (hilbertTransform k η_dot)) x) := by
  rfl

/-- Directional variation of the Bernoulli expression inside the mean-zero projection `P`. -/
def linBernoulliExpr (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ)
    (η_dot : Torus2 → ℝ) (τ_dot b_dot : ℝ) (x : Torus2) : ℝ :=
  (1 / (2 * surfaceArclengthSq k η x)) * b_dot -
    (b / (2 * surfaceArclengthSq k η x ^ 2)) * linSurfaceArclengthSq k η η_dot x +
    g * η_dot x - τ * linSurfaceCurvature k η η_dot x - surfaceCurvature k η x * τ_dot

theorem linBernoulliExpr_def (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ)
    (η_dot : Torus2 → ℝ) (τ_dot b_dot : ℝ) :
    linBernoulliExpr k g η τ b η_dot τ_dot b_dot = fun x : Torus2 ↦
      (1 / (2 * surfaceArclengthSq k η x)) * b_dot -
        (b / (2 * surfaceArclengthSq k η x ^ 2)) * linSurfaceArclengthSq k η η_dot x +
        g * η_dot x - τ * linSurfaceCurvature k η η_dot x - surfaceCurvature k η x * τ_dot := by
  rfl

theorem linBernoulliExpr_apply (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ)
    (η_dot : Torus2 → ℝ) (τ_dot b_dot : ℝ) (x : Torus2) :
    linBernoulliExpr k g η τ b η_dot τ_dot b_dot x =
      (1 / (2 * surfaceArclengthSq k η x)) * b_dot -
        (b / (2 * surfaceArclengthSq k η x ^ 2)) * linSurfaceArclengthSq k η η_dot x +
        g * η_dot x - τ * linSurfaceCurvature k η η_dot x - surfaceCurvature k η x * τ_dot := by
  rfl

/-- Fréchet derivative `D_q ℛ[q] q̇ = P[ḃ/(2J) - b J̇/(2J²) + g η̇ - τ κ̇ - κ τ̇]`. -/
def linResidualOp (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ)
    (η_dot : Torus2 → ℝ) (τ_dot b_dot : ℝ) : Torus2 → ℝ :=
  projNonzero (linBernoulliExpr k g η τ b η_dot τ_dot b_dot)

theorem linResidualOp_def (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ)
    (η_dot : Torus2 → ℝ) (τ_dot b_dot : ℝ) :
    linResidualOp k g η τ b η_dot τ_dot b_dot =
      projNonzero (linBernoulliExpr k g η τ b η_dot τ_dot b_dot) := by
  rfl

@[simp]
theorem linResidualOp_apply (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ)
    (η_dot : Torus2 → ℝ) (τ_dot b_dot : ℝ) (x : Torus2) :
    linResidualOp k g η τ b η_dot τ_dot b_dot x =
      linBernoulliExpr k g η τ b η_dot τ_dot b_dot x -
        torusMean (linBernoulliExpr k g η τ b η_dot τ_dot b_dot) := by
  rw [linResidualOp_def, projNonzero_apply]

private lemma dirDeriv_affine {f f_dot : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (hf_dot : IsSmoothTorus2 f_dot) (k ε : ℝ) (x : Torus2) :
    dirDeriv k (fun y ↦ f y + ε * f_dot y) x = dirDeriv k f x + ε * dirDeriv k f_dot x := by
  rw [dirDeriv_add hf (hf_dot.smul ε) k x, dirDeriv_smul ε hf_dot k x]

private lemma hilbertTransform_affine {f f_dot : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (hf_dot : IsSmoothTorus2 f_dot) (k ε : ℝ) (x : Torus2) :
    hilbertTransform k (fun y ↦ f y + ε * f_dot y) x =
      hilbertTransform k f x + ε * hilbertTransform k f_dot x := by
  rw [hilbertTransform_add hf (hf_dot.smul ε) k x, hilbertTransform_smul ε f_dot k x]

private lemma hilbertTransform_affine_fun {f f_dot : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (hf_dot : IsSmoothTorus2 f_dot) (k ε : ℝ) :
    hilbertTransform k (fun y ↦ f y + ε * f_dot y) =
      fun y ↦ hilbertTransform k f y + ε * hilbertTransform k f_dot y :=
  funext (hilbertTransform_affine hf hf_dot k ε)

private lemma dirDeriv_affine_fun {f f_dot : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (hf_dot : IsSmoothTorus2 f_dot) (k ε : ℝ) :
    dirDeriv k (fun y ↦ f y + ε * f_dot y) =
      fun y ↦ dirDeriv k f y + ε * dirDeriv k f_dot y :=
  funext (dirDeriv_affine hf hf_dot k ε)

private lemma hasDerivAt_surfaceArclengthSq_at {k : ℝ} {η η_dot : Torus2 → ℝ}
    (hη : IsSmoothTorus2 η) (hη_dot : IsSmoothTorus2 η_dot) (ε : ℝ) (x : Torus2) :
    HasDerivAt (fun t : ℝ ↦ surfaceArclengthSq k (fun y ↦ η y + t * η_dot y) x)
      (linSurfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) η_dot x) ε := by
  have hξ := hη.hilbertTransform k
  have hξ_dot := hη_dot.hilbertTransform k
  set u : ℝ := 1 + dirDeriv k (hilbertTransform k η) x
  set u' : ℝ := dirDeriv k (hilbertTransform k η_dot) x
  set v : ℝ := dirDeriv k η x
  set v' : ℝ := dirDeriv k η_dot x
  have hfun : (fun t : ℝ ↦ surfaceArclengthSq k (fun y ↦ η y + t * η_dot y) x) =
      fun t : ℝ ↦ (u + t * u') ^ 2 + (v + t * v') ^ 2 := by
    ext t
    simp only [surfaceArclengthSq_def, hilbertTransform_affine_fun hη hη_dot k t,
      dirDeriv_affine_fun hξ hξ_dot k t, dirDeriv_affine_fun hη hη_dot k t, u, u', v, v']
    ring
  rw [hfun]
  have hu : HasDerivAt (fun t : ℝ ↦ u + t * u') u' ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const u').const_add u
  have hv : HasDerivAt (fun t : ℝ ↦ v + t * v') v' ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const v').const_add v
  have hsq1 : HasDerivAt (fun t : ℝ ↦ (u + t * u') ^ 2) (2 * (u + ε * u') * u') ε := by
    convert hu.pow 2 using 1
    ring
  have hsq2 : HasDerivAt (fun t : ℝ ↦ (v + t * v') ^ 2) (2 * (v + ε * v') * v') ε := by
    convert hv.pow 2 using 1
    ring
  refine (hsq1.add hsq2).congr_deriv ?_
  simp only [linSurfaceArclengthSq_apply, hilbertTransform_affine_fun hη hη_dot k ε,
    dirDeriv_affine_fun hξ hξ_dot k ε, dirDeriv_affine_fun hη hη_dot k ε, u, u', v, v']
  ring

/-- Variational derivative `J̇` at `ε = 0` via `HasDerivAt`. -/
theorem hasDerivAt_surfaceArclengthSq {k : ℝ} {η η_dot : Torus2 → ℝ}
    (hη : IsSmoothTorus2 η) (hη_dot : IsSmoothTorus2 η_dot) (x : Torus2) :
    HasDerivAt (fun ε : ℝ ↦ surfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) x)
      (linSurfaceArclengthSq k η η_dot x) 0 := by
  simpa using hasDerivAt_surfaceArclengthSq_at hη hη_dot 0 x

private lemma hasDerivAt_surfaceCurvature_at {k : ℝ} {η η_dot : Torus2 → ℝ}
    (hη : IsSmoothTorus2 η) (hη_dot : IsSmoothTorus2 η_dot) (ε : ℝ) (x : Torus2)
    (hJ : 0 < surfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) x) :
    HasDerivAt (fun t : ℝ ↦ surfaceCurvature k (fun y ↦ η y + t * η_dot y) x)
      (linSurfaceCurvature k (fun y ↦ η y + ε * η_dot y) η_dot x) ε := by
  have hξ := hη.hilbertTransform k
  have hξ_dot := hη_dot.hilbertTransform k
  have hdη := hη.dirDeriv k
  have hdη_dot := hη_dot.dirDeriv k
  have hdξ := hξ.dirDeriv k
  have hdξ_dot := hξ_dot.dirDeriv k
  set u : ℝ := 1 + dirDeriv k (hilbertTransform k η) x
  set u' : ℝ := dirDeriv k (hilbertTransform k η_dot) x
  set v : ℝ := dirDeriv k η x
  set v' : ℝ := dirDeriv k η_dot x
  set w : ℝ := dirDeriv k (dirDeriv k η) x
  set w' : ℝ := dirDeriv k (dirDeriv k η_dot) x
  set z : ℝ := dirDeriv k (dirDeriv k (hilbertTransform k η)) x
  set z' : ℝ := dirDeriv k (dirDeriv k (hilbertTransform k η_dot)) x
  have hfun : (fun t : ℝ ↦ surfaceCurvature k (fun y ↦ η y + t * η_dot y) x) =
      fun t : ℝ ↦ ((u + t * u') * (w + t * w') - (v + t * v') * (z + t * z')) /
        (surfaceArclengthSq k (fun y ↦ η y + t * η_dot y) x) ^ ((3 : ℝ) / 2) := by
    ext t
    simp only [surfaceCurvature_def, hilbertTransform_affine_fun hη hη_dot k t,
      dirDeriv_affine_fun hξ hξ_dot k t, dirDeriv_affine_fun hη hη_dot k t,
      dirDeriv_affine_fun hdη hdη_dot k t, dirDeriv_affine_fun hdξ hdξ_dot k t,
      u, u', v, v', w, w', z, z']
    ring
  rw [hfun]
  have hu : HasDerivAt (fun t : ℝ ↦ u + t * u') u' ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const u').const_add u
  have hv : HasDerivAt (fun t : ℝ ↦ v + t * v') v' ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const v').const_add v
  have hw : HasDerivAt (fun t : ℝ ↦ w + t * w') w' ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const w').const_add w
  have hz : HasDerivAt (fun t : ℝ ↦ z + t * z') z' ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const z').const_add z
  have hnum : HasDerivAt (fun t : ℝ ↦ (u + t * u') * (w + t * w') - (v + t * v') * (z + t * z'))
      ((u' * (w + ε * w') + (u + ε * u') * w') - (v' * (z + ε * z') + (v + ε * v') * z')) ε :=
    (hu.mul hw).sub (hv.mul hz)
  have hJ_deriv := hasDerivAt_surfaceArclengthSq_at (k := k) hη hη_dot ε x
  have hden : HasDerivAt
      (fun t : ℝ ↦ (surfaceArclengthSq k (fun y ↦ η y + t * η_dot y) x) ^ ((3 : ℝ) / 2))
      (linSurfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) η_dot x * ((3 : ℝ) / 2) *
        (surfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) x) ^ (((3 : ℝ) / 2) - 1)) ε :=
    hJ_deriv.rpow_const (Or.inl hJ.ne')
  have hden_ne : (surfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) x) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hJ _).ne'
  refine (hnum.div hden hden_ne).congr_deriv ?_
  set Jε := surfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) x
  have hrpow1 : Jε ^ (((3 : ℝ) / 2) - 1) = Jε ^ ((1 : ℝ) / 2) := by
    congr 1
    norm_num
  have hrpow2 : Jε ^ ((3 : ℝ) / 2) = Jε ^ ((1 : ℝ) / 2) * Jε := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hJ, Real.rpow_one]
  have hJ_ne : Jε ≠ 0 := hJ.ne'
  have h12_ne : Jε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hJ _).ne'
  rw [linSurfaceCurvature_apply, surfaceCurvature_def]
  change (((u' * (w + ε * w') + (u + ε * u') * w') - (v' * (z + ε * z') + (v + ε * v') * z')) *
      Jε ^ ((3 : ℝ) / 2) -
    ((u + ε * u') * (w + ε * w') - (v + ε * v') * (z + ε * z')) *
      (linSurfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) η_dot x * ((3 : ℝ) / 2) *
        Jε ^ (((3 : ℝ) / 2) - 1))) / (Jε ^ ((3 : ℝ) / 2)) ^ 2 =
    -(3 * (((1 + dirDeriv k (hilbertTransform k (fun y ↦ η y + ε * η_dot y)) x) *
          dirDeriv k (dirDeriv k (fun y ↦ η y + ε * η_dot y)) x -
        dirDeriv k (fun y ↦ η y + ε * η_dot y) x *
          dirDeriv k (dirDeriv k (hilbertTransform k (fun y ↦ η y + ε * η_dot y))) x) /
        Jε ^ ((3 : ℝ) / 2)) / (2 * Jε)) *
      linSurfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) η_dot x +
    (1 / Jε ^ ((3 : ℝ) / 2)) *
      (dirDeriv k (dirDeriv k (fun y ↦ η y + ε * η_dot y)) x *
          dirDeriv k (hilbertTransform k η_dot) x +
       (1 + dirDeriv k (hilbertTransform k (fun y ↦ η y + ε * η_dot y)) x) *
          dirDeriv k (dirDeriv k η_dot) x -
       dirDeriv k (dirDeriv k (hilbertTransform k (fun y ↦ η y + ε * η_dot y))) x *
          dirDeriv k η_dot x -
       dirDeriv k (fun y ↦ η y + ε * η_dot y) x *
          dirDeriv k (dirDeriv k (hilbertTransform k η_dot)) x)
  rw [hrpow1, hrpow2]
  simp only [hilbertTransform_affine_fun hη hη_dot k ε,
    dirDeriv_affine_fun hξ hξ_dot k ε, dirDeriv_affine_fun hη hη_dot k ε,
    dirDeriv_affine_fun hdη hdη_dot k ε, dirDeriv_affine_fun hdξ hdξ_dot k ε,
    u, u', v, v', w, w', z, z']
  field_simp
  ring

/-- Variational derivative `κ̇` at `ε = 0` via `HasDerivAt` when `J ≠ 0`. -/
theorem hasDerivAt_surfaceCurvature {k : ℝ} {η η_dot : Torus2 → ℝ}
    (hη : IsSmoothTorus2 η) (hη_dot : IsSmoothTorus2 η_dot) (x : Torus2)
    (hJ : surfaceArclengthSq k η x ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ surfaceCurvature k (fun y ↦ η y + ε * η_dot y) x)
      (linSurfaceCurvature k η η_dot x) 0 := by
  have hJ_pos : 0 < surfaceArclengthSq k η x :=
    (surfaceArclengthSq_pos_iff_ne_zero k η x).2 hJ
  simpa using hasDerivAt_surfaceCurvature_at hη hη_dot 0 x (by simpa using hJ_pos)

private lemma hasDerivAt_bernoulliExpr_at {k g : ℝ} {η : Torus2 → ℝ} (τ b : ℝ)
    {η_dot : Torus2 → ℝ} (τ_dot b_dot : ℝ) (hη : IsSmoothTorus2 η)
    (hη_dot : IsSmoothTorus2 η_dot) (ε : ℝ) (x : Torus2)
    (hJ : 0 < surfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) x) :
    HasDerivAt
      (fun t : ℝ ↦
        bernoulliExpr k g (fun y ↦ η y + t * η_dot y) (τ + t * τ_dot) (b + t * b_dot) x)
      (linBernoulliExpr k g (fun y ↦ η y + ε * η_dot y) (τ + ε * τ_dot) (b + ε * b_dot)
        η_dot τ_dot b_dot x) ε := by
  have hfun : (fun t : ℝ ↦
        bernoulliExpr k g (fun y ↦ η y + t * η_dot y) (τ + t * τ_dot) (b + t * b_dot) x) =
      fun t : ℝ ↦ (b + t * b_dot) / (2 * surfaceArclengthSq k (fun y ↦ η y + t * η_dot y) x) +
        g * (η x + t * η_dot x) -
        (τ + t * τ_dot) * surfaceCurvature k (fun y ↦ η y + t * η_dot y) x :=
    funext fun t ↦ bernoulliExpr_def k g (fun y ↦ η y + t * η_dot y) (τ + t * τ_dot)
      (b + t * b_dot) x
  rw [hfun]
  have hb : HasDerivAt (fun t : ℝ ↦ b + t * b_dot) b_dot ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const b_dot).const_add b
  have hτ : HasDerivAt (fun t : ℝ ↦ τ + t * τ_dot) τ_dot ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const τ_dot).const_add τ
  have hη_at : HasDerivAt (fun t : ℝ ↦ η x + t * η_dot x) (η_dot x) ε := by
    simpa [add_comm] using ((hasDerivAt_id ε).mul_const (η_dot x)).const_add (η x)
  have hJ_deriv := (hasDerivAt_surfaceArclengthSq_at (k := k) hη hη_dot ε x).const_mul 2
  have h2J_ne : 2 * surfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) x ≠ 0 :=
    mul_ne_zero two_ne_zero hJ.ne'
  have hterm1 := hb.div hJ_deriv h2J_ne
  have hterm2 := hη_at.const_mul g
  have hκ_deriv := hasDerivAt_surfaceCurvature_at hη hη_dot ε x hJ
  have hterm3 := hτ.mul hκ_deriv
  refine ((hterm1.add hterm2).sub hterm3).congr_deriv ?_
  rw [linBernoulliExpr_apply]
  have hJ_ne : surfaceArclengthSq k (fun y ↦ η y + ε * η_dot y) x ≠ 0 := hJ.ne'
  field_simp
  ring

/-- Pointwise variational derivative of the Bernoulli expression at `ε = 0` via `HasDerivAt`. -/
theorem hasDerivAt_bernoulliExpr {k g : ℝ} {η : Torus2 → ℝ} (τ b : ℝ)
    {η_dot : Torus2 → ℝ} (τ_dot b_dot : ℝ) (hη : IsSmoothTorus2 η)
    (hη_dot : IsSmoothTorus2 η_dot) (x : Torus2)
    (hJ : surfaceArclengthSq k η x ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        bernoulliExpr k g (fun y ↦ η y + ε * η_dot y) (τ + ε * τ_dot) (b + ε * b_dot) x)
      (linBernoulliExpr k g η τ b η_dot τ_dot b_dot x) 0 := by
  have hJ_pos : 0 < surfaceArclengthSq k η x :=
    (surfaceArclengthSq_pos_iff_ne_zero k η x).2 hJ
  simpa using hasDerivAt_bernoulliExpr_at τ b τ_dot b_dot hη hη_dot 0 x (by simpa using hJ_pos)

/-- Variational derivative `ℛ̇(q, q̇) = d/dε|_{ε=0} ℛ[q + ε q̇]` via `HasDerivAt` when `J ≠ 0`. -/
theorem hasDerivAt_residualOp {k g : ℝ} {η : Torus2 → ℝ} (τ b : ℝ)
    {η_dot : Torus2 → ℝ} (τ_dot b_dot : ℝ) (hη : IsSmoothTorus2 η)
    (hη_dot : IsSmoothTorus2 η_dot)
    (hJ : ∀ y : Torus2, surfaceArclengthSq k η y ≠ 0) (x : Torus2) :
    HasDerivAt
      (fun ε : ℝ ↦
        residualOp k g (fun y ↦ η y + ε * η_dot y) (τ + ε * τ_dot) (b + ε * b_dot) x)
      (linResidualOp k g η τ b η_dot τ_dot b_dot x) 0 := by
  have hJ_pos : ∀ y : Torus2, 0 < surfaceArclengthSq k η y :=
    fun y ↦ (surfaceArclengthSq_pos_iff_ne_zero k η y).2 (hJ y)
  have hB_pt := hasDerivAt_bernoulliExpr (g := g) τ b τ_dot b_dot hη hη_dot x (hJ x)
  have hJ_cont : Continuous (surfaceArclengthSq k η) := continuous_surfaceArclengthSq hη
  obtain ⟨y₀, _, hy₀⟩ :=
    isCompact_univ.exists_isMinOn ⟨0, Set.mem_univ _⟩ hJ_cont.continuousOn
  set m : ℝ := surfaceArclengthSq k η y₀
  have hm : 0 < m := hJ_pos y₀
  have hcross_cont : Continuous (fun y : Torus2 ↦
      |(1 + dirDeriv k (hilbertTransform k η) y) * dirDeriv k (hilbertTransform k η_dot) y +
        dirDeriv k η y * dirDeriv k η_dot y|) := by
    have h1 := ((hη.hilbertTransform k).dirDeriv k).continuous
    have h2 := ((hη_dot.hilbertTransform k).dirDeriv k).continuous
    have h3 := (hη.dirDeriv k).continuous
    have h4 := (hη_dot.dirDeriv k).continuous
    fun_prop
  obtain ⟨y₁, _, hy₁⟩ :=
    isCompact_univ.exists_isMaxOn ⟨0, Set.mem_univ _⟩ hcross_cont.continuousOn
  set M : ℝ :=
    |(1 + dirDeriv k (hilbertTransform k η) y₁) * dirDeriv k (hilbertTransform k η_dot) y₁ +
      dirDeriv k η y₁ * dirDeriv k η_dot y₁|
  have hM : 0 ≤ M := abs_nonneg _
  set δ : ℝ := m / (4 * (M + 1))
  have hδ : 0 < δ := by positivity
  have hJ_unif : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ y : Torus2,
      m / 2 ≤ surfaceArclengthSq k (fun z ↦ η z + ε * η_dot z) y := by
    intro ε hε y
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hξ := hη.hilbertTransform k
    have hξ_dot := hη_dot.hilbertTransform k
    set u := 1 + dirDeriv k (hilbertTransform k η) y
    set u' := dirDeriv k (hilbertTransform k η_dot) y
    set v := dirDeriv k η y
    set v' := dirDeriv k η_dot y
    have hJy : surfaceArclengthSq k (fun z ↦ η z + ε * η_dot z) y =
        surfaceArclengthSq k η y + 2 * ε * (u * u' + v * v') +
          ε ^ 2 * (u' ^ 2 + v' ^ 2) := by
      simp only [surfaceArclengthSq_def, hilbertTransform_affine_fun hη hη_dot k ε,
        dirDeriv_affine_fun hξ hξ_dot k ε, dirDeriv_affine_fun hη hη_dot k ε, u, u', v, v']
      ring
    have hmy : m ≤ surfaceArclengthSq k η y := hy₀ (Set.mem_univ y)
    have hMy : |u * u' + v * v'| ≤ M := hy₁ (Set.mem_univ y)
    have hcross : -(m / 2) ≤ 2 * ε * (u * u' + v * v') := by
      have habs : |2 * ε * (u * u' + v * v')| ≤ m / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
        calc
          2 * |ε| * |u * u' + v * v'| ≤ 2 * δ * M := by gcongr
          _ = m / 2 * (M / (M + 1)) := by
              dsimp only [δ]
              field_simp
              ring
          _ ≤ m / 2 * 1 := by
              gcongr
              rw [div_le_one (by positivity)]
              linarith
          _ = m / 2 := mul_one _
      exact neg_le_of_abs_le habs
    have hsq : 0 ≤ ε ^ 2 * (u' ^ 2 + v' ^ 2) := by positivity
    linarith
  have hJ_pos_ball : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ y : Torus2,
      0 < surfaceArclengthSq k (fun z ↦ η z + ε * η_dot z) y :=
    fun ε hε y ↦ lt_of_lt_of_le (by positivity) (hJ_unif ε hε y)
  have hB_int : ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      Integrable
        (bernoulliExpr k g (fun z ↦ η z + ε * η_dot z) (τ + ε * τ_dot) (b + ε * b_dot))
        haarTorus2 := by
    intro ε hε
    exact (continuous_bernoulliExpr (hη.add (hη_dot.smul ε))
      (fun y ↦ (hJ_pos_ball ε hε y).ne') (τ + ε * τ_dot)
      (b + ε * b_dot)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF_meas : ∀ᶠ ε in nhds (0 : ℝ),
      AEStronglyMeasurable
        (bernoulliExpr k g (fun z ↦ η z + ε * η_dot z) (τ + ε * τ_dot) (b + ε * b_dot))
        haarTorus2 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun ε hε ↦
      (hB_int ε hε).aestronglyMeasurable
  set K : Set (ℝ × Torus2) := Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ (Set.univ : Set Torus2)
  have hK_compact : IsCompact K := (isCompact_closedBall 0 (δ / 2)).prod isCompact_univ
  have hK_sub : ∀ p ∈ K, p.1 ∈ Metric.ball (0 : ℝ) δ := by
    intro p hp
    rw [Set.mem_prod, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hp
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  have hξ := hη.hilbertTransform k
  have hξ_dot := hη_dot.hilbertTransform k
  have hdη := hη.dirDeriv k
  have hdη_dot := hη_dot.dirDeriv k
  have hdξ := hξ.dirDeriv k
  have hdξ_dot := hξ_dot.dirDeriv k
  have hc_snd : Continuous (Prod.snd : ℝ × Torus2 → Torus2) := continuous_snd
  have h1 : Continuous (fun p : ℝ × Torus2 ↦ dirDeriv k (hilbertTransform k η) p.2) :=
    ((hξ.dirDeriv k).continuous).comp hc_snd
  have h2 : Continuous (fun p : ℝ × Torus2 ↦ dirDeriv k (hilbertTransform k η_dot) p.2) :=
    ((hξ_dot.dirDeriv k).continuous).comp hc_snd
  have h3 : Continuous (fun p : ℝ × Torus2 ↦ dirDeriv k η p.2) :=
    (hdη.continuous).comp hc_snd
  have h4 : Continuous (fun p : ℝ × Torus2 ↦ dirDeriv k η_dot p.2) :=
    (hdη_dot.continuous).comp hc_snd
  have h5 : Continuous (fun p : ℝ × Torus2 ↦ dirDeriv k (dirDeriv k η) p.2) :=
    ((hdη.dirDeriv k).continuous).comp hc_snd
  have h6 : Continuous (fun p : ℝ × Torus2 ↦ dirDeriv k (dirDeriv k η_dot) p.2) :=
    ((hdη_dot.dirDeriv k).continuous).comp hc_snd
  have h7 :
      Continuous (fun p : ℝ × Torus2 ↦ dirDeriv k (dirDeriv k (hilbertTransform k η)) p.2) :=
    ((hdξ.dirDeriv k).continuous).comp hc_snd
  have h8 : Continuous (fun p : ℝ × Torus2 ↦
      dirDeriv k (dirDeriv k (hilbertTransform k η_dot)) p.2) :=
    ((hdξ_dot.dirDeriv k).continuous).comp hc_snd
  have hJ_pair : Continuous (fun p : ℝ × Torus2 ↦
      surfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) p.2) := by
    have heq :
        (fun p : ℝ × Torus2 ↦ surfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) p.2) =
        fun p : ℝ × Torus2 ↦
          (1 + (dirDeriv k (hilbertTransform k η) p.2 +
            p.1 * dirDeriv k (hilbertTransform k η_dot) p.2)) ^ 2 +
          (dirDeriv k η p.2 + p.1 * dirDeriv k η_dot p.2) ^ 2 := by
      ext p
      simp only [surfaceArclengthSq_def, hilbertTransform_affine_fun hη hη_dot k p.1,
        dirDeriv_affine_fun hξ hξ_dot k p.1, dirDeriv_affine_fun hη hη_dot k p.1]
    rw [heq]
    fun_prop
  have hJdot_pair : Continuous (fun p : ℝ × Torus2 ↦
      linSurfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) η_dot p.2) := by
    have heq : (fun p : ℝ × Torus2 ↦
        linSurfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) η_dot p.2) =
        fun p : ℝ × Torus2 ↦
          2 * ((1 + (dirDeriv k (hilbertTransform k η) p.2 +
            p.1 * dirDeriv k (hilbertTransform k η_dot) p.2)) *
            dirDeriv k (hilbertTransform k η_dot) p.2 +
            (dirDeriv k η p.2 + p.1 * dirDeriv k η_dot p.2) * dirDeriv k η_dot p.2) := by
      ext p
      simp only [linSurfaceArclengthSq_apply, hilbertTransform_affine_fun hη hη_dot k p.1,
        dirDeriv_affine_fun hξ hξ_dot k p.1, dirDeriv_affine_fun hη hη_dot k p.1]
    rw [heq]
    fun_prop
  have hκ_pair : ContinuousOn (fun p : ℝ × Torus2 ↦
      surfaceCurvature k (fun z ↦ η z + p.1 * η_dot z) p.2) K := by
    have heq : (fun p : ℝ × Torus2 ↦ surfaceCurvature k (fun z ↦ η z + p.1 * η_dot z) p.2) =
        fun p : ℝ × Torus2 ↦
          ((1 + (dirDeriv k (hilbertTransform k η) p.2 +
            p.1 * dirDeriv k (hilbertTransform k η_dot) p.2)) *
            (dirDeriv k (dirDeriv k η) p.2 + p.1 * dirDeriv k (dirDeriv k η_dot) p.2) -
            (dirDeriv k η p.2 + p.1 * dirDeriv k η_dot p.2) *
            (dirDeriv k (dirDeriv k (hilbertTransform k η)) p.2 +
              p.1 * dirDeriv k (dirDeriv k (hilbertTransform k η_dot)) p.2)) /
          (surfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) p.2) ^ ((3 : ℝ) / 2) := by
      ext p
      simp only [surfaceCurvature_def, hilbertTransform_affine_fun hη hη_dot k p.1,
        dirDeriv_affine_fun hξ hξ_dot k p.1, dirDeriv_affine_fun hη hη_dot k p.1,
        dirDeriv_affine_fun hdη hdη_dot k p.1, dirDeriv_affine_fun hdξ hdξ_dot k p.1]
    rw [heq]
    refine ContinuousOn.div (by fun_prop)
      (hJ_pair.continuousOn.rpow_const fun p hp ↦
        Or.inl (hJ_pos_ball p.1 (hK_sub p hp) p.2).ne')
      fun p hp ↦ (Real.rpow_pos_of_pos (hJ_pos_ball p.1 (hK_sub p hp) p.2) _).ne'
  have hκdot_pair : ContinuousOn (fun p : ℝ × Torus2 ↦
      linSurfaceCurvature k (fun z ↦ η z + p.1 * η_dot z) η_dot p.2) K := by
    have heq : (fun p : ℝ × Torus2 ↦
        linSurfaceCurvature k (fun z ↦ η z + p.1 * η_dot z) η_dot p.2) =
        fun p : ℝ × Torus2 ↦
          -(3 * surfaceCurvature k (fun z ↦ η z + p.1 * η_dot z) p.2 /
            (2 * surfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) p.2)) *
            linSurfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) η_dot p.2 +
          (1 / (surfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) p.2) ^ ((3 : ℝ) / 2)) *
            ((dirDeriv k (dirDeriv k η) p.2 + p.1 * dirDeriv k (dirDeriv k η_dot) p.2) *
              dirDeriv k (hilbertTransform k η_dot) p.2 +
             (1 + (dirDeriv k (hilbertTransform k η) p.2 +
              p.1 * dirDeriv k (hilbertTransform k η_dot) p.2)) *
              dirDeriv k (dirDeriv k η_dot) p.2 -
             (dirDeriv k (dirDeriv k (hilbertTransform k η)) p.2 +
              p.1 * dirDeriv k (dirDeriv k (hilbertTransform k η_dot)) p.2) *
              dirDeriv k η_dot p.2 -
             (dirDeriv k η p.2 + p.1 * dirDeriv k η_dot p.2) *
              dirDeriv k (dirDeriv k (hilbertTransform k η_dot)) p.2) := by
      ext p
      simp only [linSurfaceCurvature_apply, hilbertTransform_affine_fun hη hη_dot k p.1,
        dirDeriv_affine_fun hξ hξ_dot k p.1, dirDeriv_affine_fun hη hη_dot k p.1,
        dirDeriv_affine_fun hdη hdη_dot k p.1, dirDeriv_affine_fun hdξ hdξ_dot k p.1]
    rw [heq]
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.mul ?_ hJdot_pair.continuousOn
      refine ContinuousOn.neg ?_
      exact ContinuousOn.div (continuousOn_const.mul hκ_pair)
        (continuousOn_const.mul hJ_pair.continuousOn)
        fun p hp ↦ mul_ne_zero two_ne_zero (hJ_pos_ball p.1 (hK_sub p hp) p.2).ne'
    · refine ContinuousOn.mul ?_ (by fun_prop)
      exact ContinuousOn.div continuousOn_const
        (hJ_pair.continuousOn.rpow_const fun p hp ↦
          Or.inl (hJ_pos_ball p.1 (hK_sub p hp) p.2).ne')
        fun p hp ↦ (Real.rpow_pos_of_pos (hJ_pos_ball p.1 (hK_sub p hp) p.2) _).ne'
  have hF'_cont : ContinuousOn (fun p : ℝ × Torus2 ↦
      linBernoulliExpr k g (fun z ↦ η z + p.1 * η_dot z) (τ + p.1 * τ_dot) (b + p.1 * b_dot)
        η_dot τ_dot b_dot p.2) K := by
    have hηdot_cont := hη_dot.continuous.comp hc_snd
    have heq : (fun p : ℝ × Torus2 ↦
        linBernoulliExpr k g (fun z ↦ η z + p.1 * η_dot z) (τ + p.1 * τ_dot) (b + p.1 * b_dot)
          η_dot τ_dot b_dot p.2) =
        fun p : ℝ × Torus2 ↦
          (1 / (2 * surfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) p.2)) * b_dot -
          ((b + p.1 * b_dot) /
            (2 * surfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) p.2 ^ 2)) *
            linSurfaceArclengthSq k (fun z ↦ η z + p.1 * η_dot z) η_dot p.2 +
          g * η_dot p.2 -
          (τ + p.1 * τ_dot) * linSurfaceCurvature k (fun z ↦ η z + p.1 * η_dot z) η_dot p.2 -
          surfaceCurvature k (fun z ↦ η z + p.1 * η_dot z) p.2 * τ_dot :=
      funext fun p ↦ linBernoulliExpr_apply k g (fun z ↦ η z + p.1 * η_dot z) (τ + p.1 * τ_dot)
        (b + p.1 * b_dot) η_dot τ_dot b_dot p.2
    rw [heq]
    refine ContinuousOn.sub
      (ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_) ?_) ?_
    · exact (ContinuousOn.div continuousOn_const (continuousOn_const.mul hJ_pair.continuousOn)
        fun p hp ↦ mul_ne_zero two_ne_zero (hJ_pos_ball p.1 (hK_sub p hp) p.2).ne').mul
        continuousOn_const
    · refine ContinuousOn.mul ?_ hJdot_pair.continuousOn
      exact ContinuousOn.div (by fun_prop)
        (continuousOn_const.mul (hJ_pair.continuousOn.pow 2))
        fun p hp ↦
          mul_ne_zero two_ne_zero (sq_pos_of_pos (hJ_pos_ball p.1 (hK_sub p hp) p.2)).ne'
    · exact continuousOn_const.mul hηdot_cont.continuousOn
    · exact (by fun_prop : ContinuousOn (fun p : ℝ × Torus2 ↦ τ + p.1 * τ_dot) K).mul
        hκdot_pair
    · exact hκ_pair.mul continuousOn_const
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hF'_cont
  have hF'_meas :
      AEStronglyMeasurable (linBernoulliExpr k g η τ b η_dot τ_dot b_dot) haarTorus2 := by
    have hcont0 : Continuous (linBernoulliExpr k g η τ b η_dot τ_dot b_dot) := by
      have hcomp : Continuous (fun y : Torus2 ↦
          linBernoulliExpr k g (fun z ↦ η z + (0 : ℝ) * η_dot z) (τ + (0 : ℝ) * τ_dot)
            (b + (0 : ℝ) * b_dot) η_dot τ_dot b_dot y) := by
        rw [continuous_iff_continuousAt]
        intro y
        have hmem : ((0 : ℝ), y) ∈ interior K := by
          rw [interior_prod_eq, interior_univ, Set.mem_prod]
          exact ⟨mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 (half_pos hδ)),
            Set.mem_univ y⟩
        exact (hF'_cont.continuousAt (mem_interior_iff_mem_nhds.1 hmem)).comp
          (continuousAt_const.prodMk continuousAt_id)
      simpa using hcomp
    exact hcont0.aestronglyMeasurable
  have hMean_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) (δ / 2))
    (F := fun ε y ↦
      bernoulliExpr k g (fun z ↦ η z + ε * η_dot z) (τ + ε * τ_dot) (b + ε * b_dot) y)
    (F' := fun ε y ↦ linBernoulliExpr k g (fun z ↦ η z + ε * η_dot z) (τ + ε * τ_dot)
      (b + ε * b_dot) η_dot τ_dot b_dot y)
    (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds 0 (half_pos hδ))
    hF_meas
    (by simpa using hB_int 0 (Metric.mem_ball_self hδ))
    (by simpa using hF'_meas)
    (Filter.Eventually.of_forall fun y ε hε ↦
      hC (ε, y) ⟨Metric.ball_subset_closedBall hε, Set.mem_univ y⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun y ε hε ↦
      hasDerivAt_bernoulliExpr_at τ b τ_dot b_dot hη hη_dot ε y
        (hJ_pos_ball ε (Metric.ball_subset_ball (half_le_self hδ.le) hε) y))).2
  have hsub : (fun ε : ℝ ↦
      residualOp k g (fun y ↦ η y + ε * η_dot y) (τ + ε * τ_dot) (b + ε * b_dot) x) =
      (fun ε : ℝ ↦
        bernoulliExpr k g (fun y ↦ η y + ε * η_dot y) (τ + ε * τ_dot) (b + ε * b_dot) x) -
      (fun ε : ℝ ↦ ∫ y : Torus2,
        bernoulliExpr k g (fun z ↦ η z + ε * η_dot z) (τ + ε * τ_dot) (b + ε * b_dot) y
          ∂haarTorus2) := by
    ext ε
    simp only [residualOp_apply, torusMean_def, Pi.sub_apply]
  rw [hsub]
  have hlin : linResidualOp k g η τ b η_dot τ_dot b_dot x =
      linBernoulliExpr k g η τ b η_dot τ_dot b_dot x -
      ∫ y : Torus2, linBernoulliExpr k g (fun z ↦ η z + (0 : ℝ) * η_dot z)
        (τ + (0 : ℝ) * τ_dot) (b + (0 : ℝ) * b_dot) η_dot τ_dot b_dot y ∂haarTorus2 := by
    simp [linResidualOp_apply, torusMean_def]
  rw [hlin]
  exact hB_pt.sub hMean_deriv

/-- A constant perturbation `(c, 0, 0)` lies in the kernel of `D_q ℛ[η, τ, b]`. -/
theorem linResidualOp_const_eta (k g : ℝ) (η : Torus2 → ℝ) (τ b c : ℝ) :
    linResidualOp k g η τ b (fun _ ↦ c) 0 0 = 0 := by
  have hξ_dot : hilbertTransform k (fun _ : Torus2 ↦ c) = 0 := hilbertTransform_const k c
  have hd_dot : dirDeriv k (fun _ : Torus2 ↦ c) = 0 := dirDeriv_const k c
  have hd0 : dirDeriv k (0 : Torus2 → ℝ) = 0 := dirDeriv_const k 0
  have hJ_dot : ∀ x : Torus2, linSurfaceArclengthSq k η (fun _ ↦ c) x = 0 := by
    intro x
    simp only [linSurfaceArclengthSq_apply, hξ_dot, hd_dot, hd0, Pi.zero_apply]
    ring
  have hκ_dot : ∀ x : Torus2, linSurfaceCurvature k η (fun _ ↦ c) x = 0 := by
    intro x
    simp only [linSurfaceCurvature_apply, hJ_dot x, hξ_dot, hd_dot, hd0, Pi.zero_apply]
    ring
  have hB_const : linBernoulliExpr k g η τ b (fun _ ↦ c) 0 0 = fun _ : Torus2 ↦ g * c := by
    ext x
    rw [linBernoulliExpr_apply, hJ_dot x, hκ_dot x]
    ring
  ext x
  rw [linResidualOp_apply, hB_const, torusMean_const, sub_self, Pi.zero_apply]

/-- At the flat free surface `η = 0`, the squared arclength element is identically `1`. -/
theorem surfaceArclengthSq_zero (k : ℝ) (x : Torus2) :
    surfaceArclengthSq k 0 x = 1 := by
  have hξ0 : hilbertTransform k (0 : Torus2 → ℝ) = 0 := hilbertTransform_const k 0
  have hd0 : dirDeriv k (0 : Torus2 → ℝ) = 0 := dirDeriv_const k 0
  simp only [surfaceArclengthSq_def, hξ0, hd0, Pi.zero_apply]
  ring

/-- At the flat free surface `η = 0`, the free-surface curvature vanishes identically. -/
theorem surfaceCurvature_zero (k : ℝ) (x : Torus2) :
    surfaceCurvature k 0 x = 0 := by
  have hξ0 : hilbertTransform k (0 : Torus2 → ℝ) = 0 := hilbertTransform_const k 0
  have hd0 : dirDeriv k (0 : Torus2 → ℝ) = 0 := dirDeriv_const k 0
  simp only [surfaceCurvature_def, hξ0, hd0, Pi.zero_apply]
  ring

/-- Zero-amplitude variation `J̇ = 2 ∂_α H[η̇]` at the flat free surface `η = 0`. -/
theorem linSurfaceArclengthSq_zero_amp (k : ℝ) (η_dot : Torus2 → ℝ) (x : Torus2) :
    linSurfaceArclengthSq k 0 η_dot x = 2 * dirDeriv k (hilbertTransform k η_dot) x := by
  have hξ0 : hilbertTransform k (0 : Torus2 → ℝ) = 0 := hilbertTransform_const k 0
  have hd0 : dirDeriv k (0 : Torus2 → ℝ) = 0 := dirDeriv_const k 0
  simp only [linSurfaceArclengthSq_apply, hξ0, hd0, Pi.zero_apply]
  ring

/-- Zero-amplitude curvature variation `κ̇ = ∂_α² η̇` at the flat free surface `η = 0`. -/
theorem linSurfaceCurvature_zero_amp (k : ℝ) (η_dot : Torus2 → ℝ) (x : Torus2) :
    linSurfaceCurvature k 0 η_dot x = dirDeriv k (dirDeriv k η_dot) x := by
  have hξ0 : hilbertTransform k (0 : Torus2 → ℝ) = 0 := hilbertTransform_const k 0
  have hd0 : dirDeriv k (0 : Torus2 → ℝ) = 0 := dirDeriv_const k 0
  simp only [linSurfaceCurvature_apply, surfaceArclengthSq_zero, surfaceCurvature_zero, hξ0, hd0,
    Pi.zero_apply, Real.one_rpow]
  ring

/-- Zero-amplitude linearization of the residual operator at the flat free surface `η = 0`. -/
theorem linResidualOp_zero_amp (k g τ b : ℝ) (η_dot : Torus2 → ℝ) :
    linResidualOp k g 0 τ b η_dot 0 0 =
      projNonzero (fun x ↦ -b * dirDeriv k (hilbertTransform k η_dot) x +
        g * η_dot x - τ * dirDeriv k (dirDeriv k η_dot) x) := by
  rw [linResidualOp_def]
  congr 1
  ext x
  rw [linBernoulliExpr_apply, surfaceArclengthSq_zero, surfaceCurvature_zero,
    linSurfaceArclengthSq_zero_amp, linSurfaceCurvature_zero_amp]
  ring

/-! ### Section 9: Concrete Intended-Domain Non-Vacuity Witness -/

/-- Explicit periodic traveling-wave profile `η(α₁, α₂) = a cos α₁` on `Torus2`. -/
def sampleWaveProfile (a : ℝ) : Torus2 → ℝ :=
  fun x ↦ a * (fourier (1 : ℤ) x.1).re

theorem sampleWaveProfile_def (a : ℝ) :
    sampleWaveProfile a = fun x : Torus2 ↦ a * (fourier (1 : ℤ) x.1).re := by
  rfl

@[simp]
theorem sampleWaveProfile_apply (a : ℝ) (x : Torus2) :
    sampleWaveProfile a x = a * (fourier (1 : ℤ) x.1).re := by
  rfl

theorem sampleWaveProfile_coe (a α₁ α₂ : ℝ) :
    sampleWaveProfile a ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) = a * Real.cos α₁ := by
  simp only [sampleWaveProfile_apply, fourier_coe_apply, Int.cast_one, mul_one]
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : 2 * (π : ℂ) * Complex.I * (α₁ : ℂ) / (2 * π) = (α₁ : ℂ) * Complex.I := by
    field_simp
  rw [hexp, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem sampleWaveProfile_smooth (a : ℝ) : IsSmoothTorus2 (sampleWaveProfile a) := by
  rw [isSmoothTorus2_def]
  have heq : torusLift (sampleWaveProfile a) = fun p : ℝ × ℝ ↦ a * Real.cos p.1 := by
    ext p
    rw [torusLift_apply]
    exact sampleWaveProfile_coe a p.1 p.2
  rw [heq]
  exact contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)

theorem sampleWaveProfile_ne_zero {a : ℝ} (ha : a ≠ 0) :
    sampleWaveProfile a ≠ 0 := by
  intro h0
  have hval : sampleWaveProfile a (0, 0) = 0 := congrFun h0 (0, 0)
  have hcoe := sampleWaveProfile_coe a 0 0
  simp only [AddCircle.coe_zero, Real.cos_zero, mul_one] at hcoe
  rw [hcoe] at hval
  exact ha hval

theorem sampleWaveProfile_even (a : ℝ) : IsEvenTorus (sampleWaveProfile a) := by
  rw [isEvenTorus_iff]
  intro x
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  simp only [Prod.neg_mk, ← AddCircle.coe_neg, sampleWaveProfile_coe, Real.cos_neg]

theorem sampleWaveProfile_real (a : ℝ) :
    IsRealTorus (fun x ↦ (sampleWaveProfile a x : ℂ)) :=
  isRealTorus_iff.2 fun _ ↦ Complex.conj_ofReal _

theorem sampleWaveProfile_mean_zero (a : ℝ) :
    torusMean (sampleWaveProfile a) = 0 := by
  have hint := (sampleWaveProfile_smooth a).integrable
  rw [haarTorus2_def] at hint
  rw [torusMean_def, haarTorus2_def, integral_prod _ hint]
  simp_rw [sampleWaveProfile_apply, integral_const, probReal_univ, one_smul]
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0
      (fun t : Circle2Pi ↦ a * (fourier (1 : ℤ) t).re),
    zero_add]
  have hcongr : (∫ α₁ in (0 : ℝ)..2 * π, a * (fourier (1 : ℤ) (α₁ : Circle2Pi)).re) =
      ∫ α₁ in (0 : ℝ)..2 * π, a * Real.cos α₁ := by
    refine intervalIntegral.integral_congr fun α₁ _ ↦ ?_
    exact sampleWaveProfile_coe a α₁ 0
  have hcos : (∫ x : ℝ in (0 : ℝ)..2 * π, Real.cos x) = Real.sin (2 * π) - Real.sin 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable _ _)
  rw [hcongr, intervalIntegral.integral_const_mul, hcos, Real.sin_two_pi, Real.sin_zero,
    sub_self, mul_zero, smul_zero]

private lemma sampleWaveProfile_complex_eq (a : ℝ) (x : Torus2) :
    (sampleWaveProfile a x : ℂ) =
      ((a / 2 : ℝ) : ℂ) * torusFourier (1, 0) x +
      ((a / 2 : ℝ) : ℂ) * torusFourier (-1, 0) x := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  rw [sampleWaveProfile_coe, torusFourier_coe_apply, torusFourier_coe_apply]
  push_cast
  have h1 : Complex.I * ((1 : ℂ) * (α₁ : ℂ) + (0 : ℂ) * (α₂ : ℂ)) = (α₁ : ℂ) * Complex.I := by
    ring
  have h2 : Complex.I * ((-1 : ℂ) * (α₁ : ℂ) + (0 : ℂ) * (α₂ : ℂ)) = -(α₁ : ℂ) * Complex.I := by
    ring
  rw [h1, h2, Complex.cos]
  ring

theorem hilbertTransform_sampleWaveProfile (k a : ℝ) (x : Torus2) :
    hilbertTransform k (sampleWaveProfile a) x = a * (fourier (1 : ℤ) x.1).im := by
  have hfun : (fun y : Torus2 ↦ (sampleWaveProfile a y : ℂ)) =
      fun y ↦ ((a / 2 : ℝ) : ℂ) * torusFourier (1, 0) y +
        ((a / 2 : ℝ) : ℂ) * torusFourier (-1, 0) y :=
    funext (sampleWaveProfile_complex_eq a)
  have ha1 :
      Integrable (fun y : Torus2 ↦ ((a / 2 : ℝ) : ℂ) * torusFourier (1, 0) y) haarTorus2 :=
    (continuous_const.mul (continuous_torusFourier (1, 0))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ha2 :
      Integrable (fun y : Torus2 ↦ ((a / 2 : ℝ) : ℂ) * torusFourier (-1, 0) y) haarTorus2 :=
    (continuous_const.mul (continuous_torusFourier (-1, 0))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hcoeff : ∀ j : ℤ × ℤ, torusFourierCoeff (fun y ↦ (sampleWaveProfile a y : ℂ)) j =
      (if j = (1, 0) then ((a / 2 : ℝ) : ℂ) else 0) +
      (if j = (-1, 0) then ((a / 2 : ℝ) : ℂ) else 0) := by
    intro j
    have hadd := torusFourierCoeff_add ha1 ha2 j
    rw [hfun, hadd, torusFourierCoeff_smul, torusFourierCoeff_smul,
      torusFourierCoeff_torusFourier, torusFourierCoeff_torusFourier]
    simp
  simp only [hilbertTransform_apply, hilbertTransformC_def, hcoeff]
  have hterm : ∀ j : ℤ × ℤ,
      hilbertMult k j *
        ((if j = (1, 0) then ((a / 2 : ℝ) : ℂ) else 0) +
         (if j = (-1, 0) then ((a / 2 : ℝ) : ℂ) else 0)) *
        torusFourier j x =
      (if j = (1, 0) then hilbertMult k (1, 0) * ((a / 2 : ℝ) : ℂ) * torusFourier (1, 0) x
        else 0) +
      (if j = (-1, 0) then hilbertMult k (-1, 0) * ((a / 2 : ℝ) : ℂ) * torusFourier (-1, 0) x
        else 0) := by
    intro j
    by_cases h1 : j = (1, 0)
    · subst h1
      have hne : ((1, 0) : ℤ × ℤ) ≠ (-1, 0) := by decide
      simp [hne]
    · by_cases h2 : j = (-1, 0)
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp_rw [hterm]
  have hs1 : Summable fun j : ℤ × ℤ ↦
      if j = (1, 0) then hilbertMult k (1, 0) * ((a / 2 : ℝ) : ℂ) * torusFourier (1, 0) x
        else 0 :=
    (hasSum_ite_eq (1, 0) _).summable
  have hs2 : Summable fun j : ℤ × ℤ ↦
      if j = (-1, 0) then hilbertMult k (-1, 0) * ((a / 2 : ℝ) : ℂ) * torusFourier (-1, 0) x
        else 0 :=
    (hasSum_ite_eq (-1, 0) _).summable
  rw [hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq]
  have hm1 : hilbertMult k (1, 0) = -Complex.I := by
    simp [hilbertMult_apply]
  have hm2 : hilbertMult k (-1, 0) = Complex.I := by
    simp only [hilbertMult_apply, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero, add_zero,
      Real.sign_neg, Real.sign_one, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  rw [hm1, hm2]
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  rw [torusFourier_coe_apply, torusFourier_coe_apply, fourier_coe_apply]
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1' : Complex.I * ((1 : ℂ) * (α₁ : ℂ) + (0 : ℂ) * (α₂ : ℂ)) = (α₁ : ℂ) * Complex.I := by
    ring
  have h2' : Complex.I * ((-1 : ℂ) * (α₁ : ℂ) + (0 : ℂ) * (α₂ : ℂ)) =
      -(α₁ : ℂ) * Complex.I := by
    ring
  have h3 : 2 * (π : ℂ) * Complex.I * (1 : ℂ) * α₁ / (2 * π) = α₁ * Complex.I := by
    field_simp
  rw [h1', h2', h3]
  simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have hcalc : (-Complex.I * ((a : ℂ) / 2) * (Complex.cos α₁ + Complex.sin α₁ * Complex.I) +
      Complex.I * ((a : ℂ) / 2) * (Complex.cos α₁ + -Complex.sin α₁ * Complex.I)) =
      ((a * Real.sin α₁ : ℝ) : ℂ) := by
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      -Complex.I * (a / 2) * (Complex.cos α₁ + Complex.sin α₁ * Complex.I) +
          Complex.I * (a / 2) * (Complex.cos α₁ + -Complex.sin α₁ * Complex.I)
          = -((a : ℂ) * Complex.sin α₁) * (Complex.I * Complex.I) := by ring
      _ = (a : ℂ) * Complex.sin α₁ := by rw [hI2]; ring
  rw [hcalc, Complex.ofReal_re]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]

theorem surfaceArclengthSq_sampleWaveProfile (k a α₁ α₂ : ℝ) :
    surfaceArclengthSq k (sampleWaveProfile a) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      1 + 2 * a * Real.cos α₁ + a ^ 2 := by
  have hξ_eq : hilbertTransform k (sampleWaveProfile a) =
      fun x : Torus2 ↦ a * (fourier (1 : ℤ) x.1).im :=
    funext (hilbertTransform_sampleWaveProfile k a)
  have hξ_coe : ∀ u v : ℝ,
      hilbertTransform k (sampleWaveProfile a) ((u : Circle2Pi), (v : Circle2Pi)) =
        a * Real.sin u := by
    intro u v
    rw [hξ_eq]
    dsimp only
    rw [fourier_coe_apply]
    push_cast
    have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hexp : 2 * (π : ℂ) * Complex.I * (1 : ℂ) * u / (2 * π) = u * Complex.I := by
      field_simp
    rw [hexp, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  have hd0 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hd_eta : dirDeriv k (sampleWaveProfile a) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      -a * Real.sin α₁ := by
    rw [dirDeriv_apply, partialAlpha1_def, partialAlpha2_def, smul_eq_mul]
    have h1 : (fun t : ℝ ↦ sampleWaveProfile a ((α₁ : Circle2Pi) + (t : Circle2Pi),
        (α₂ : Circle2Pi))) = fun t : ℝ ↦ a * Real.cos (α₁ + t) := by
      ext t
      rw [← AddCircle.coe_add, sampleWaveProfile_coe]
    have h2 : (fun t : ℝ ↦ sampleWaveProfile a ((α₁ : Circle2Pi),
        (α₂ : Circle2Pi) + (t : Circle2Pi))) = fun _ : ℝ ↦ a * Real.cos α₁ := by
      ext t
      rw [← AddCircle.coe_add, sampleWaveProfile_coe]
    rw [h1, h2, deriv_const]
    have hd1 : HasDerivAt (fun t : ℝ ↦ a * Real.cos (α₁ + t)) (-a * Real.sin α₁) 0 := by
      convert (hd0.const_add α₁).cos.const_mul a using 1
      simp only [add_zero]
      ring
    rw [hd1.deriv]
    ring
  have hd_xi : dirDeriv k (hilbertTransform k (sampleWaveProfile a))
      ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) = a * Real.cos α₁ := by
    rw [dirDeriv_apply, partialAlpha1_def, partialAlpha2_def, smul_eq_mul]
    have h1 : (fun t : ℝ ↦ hilbertTransform k (sampleWaveProfile a)
        ((α₁ : Circle2Pi) + (t : Circle2Pi), (α₂ : Circle2Pi))) =
        fun t : ℝ ↦ a * Real.sin (α₁ + t) := by
      ext t
      rw [← AddCircle.coe_add, hξ_coe]
    have h2 : (fun t : ℝ ↦ hilbertTransform k (sampleWaveProfile a)
        ((α₁ : Circle2Pi), (α₂ : Circle2Pi) + (t : Circle2Pi))) =
        fun _ : ℝ ↦ a * Real.sin α₁ := by
      ext t
      rw [← AddCircle.coe_add, hξ_coe]
    rw [h1, h2, deriv_const]
    have hd1 : HasDerivAt (fun t : ℝ ↦ a * Real.sin (α₁ + t)) (a * Real.cos α₁) 0 := by
      convert (hd0.const_add α₁).sin.const_mul a using 1
      simp only [add_zero, mul_one]
    rw [hd1.deriv]
    ring
  rw [surfaceArclengthSq_def, hd_xi, hd_eta]
  have hsc : Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq α₁
  calc
    (1 + a * Real.cos α₁) ^ 2 + (-a * Real.sin α₁) ^ 2
        = 1 + 2 * a * Real.cos α₁ + a ^ 2 * (Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2) := by ring
    _ = 1 + 2 * a * Real.cos α₁ + a ^ 2 := by rw [hsc, mul_one]

/-- Strict positivity `J > 0` everywhere on `Torus2` for `sampleWaveProfile a` (`0 < a < 1/2`). -/
theorem surfaceArclengthSq_sampleWaveProfile_pos (k : ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (x : Torus2) :
    0 < surfaceArclengthSq k (sampleWaveProfile a) x := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  rw [surfaceArclengthSq_sampleWaveProfile]
  have hcos : -1 ≤ Real.cos α₁ := Real.neg_one_le_cos α₁
  nlinarith

theorem sampleWaveProfile_adjusted_physicalMean_zero (k a : ℝ) :
    torusMean (fun x ↦ adjustPhysicalZeroMean k (sampleWaveProfile a) x *
      (1 + dirDeriv k
        (hilbertTransform k (adjustPhysicalZeroMean k (sampleWaveProfile a))) x)) = 0 :=
  physicalMean_adjustPhysicalZeroMean (sampleWaveProfile_smooth a)

end Papers.arxiv_2208_05954

end
