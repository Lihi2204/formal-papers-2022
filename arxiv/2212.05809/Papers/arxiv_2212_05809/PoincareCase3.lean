/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_05809.Poincare

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Azimuthal Radial-Derivative Bound and Case (iii) Cylindrical Poincaré Estimate

Formalizes the sharp azimuthal bound `∫_0^{2π} (∂_θ u^r)^2 dθ ≤ r^2 ∫_0^{2π} |∇u|^2 dθ` under
axisymmetry of `u^θ` (`\eqref{eq: DV'_estimate}`), the corrected Case (iii) cylindrical Poincaré
inequality (`\eqref{eq: Poincare_case3}`), and the counterexample when the swirl term is omitted.

## Main declarations

* `Papers.arxiv_2212_05809.integral_cylPartialTheta_cylRadialComp_sq_le`:
  sharp azimuthal bound `∫_0^{2π} (∂_θ u^r)^2 dθ ≤ r^2 ∫_0^{2π} |∇u|^2 dθ` when `u^θ` is
  axisymmetric (`\eqref{eq: DV'_estimate}`).
* `Papers.arxiv_2212_05809.poincare_annulus_box_case3`:
  box-gradient Poincaré bound on `O_R` (`\eqref{eq: Poincare_case3}`).
* `Papers.arxiv_2212_05809.poincare_annulus_case3`:
  sharp cylindrical Poincaré estimate for Case (iii) (`\eqref{eq: Poincare_case3}`).
* `Papers.arxiv_2212_05809.not_poincare_annulus_case3_without_swirl`:
  counterexample showing the swirl term is necessary in `\eqref{eq: Poincare_case3}`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809):
* Section 3.1 (`\eqref{eq: DV'_estimate}`): `integral_cylPartialTheta_cylRadialComp_sq_le`.
* Section 3.3 (`\eqref{eq: Poincare_case3}`): `poincare_annulus_box_case3`,
  `poincare_annulus_case3`, `not_poincare_annulus_case3_without_swirl`.

## Formalization Notes

In `\eqref{eq: Poincare_case3}` of `arXiv:2212.05809v1`, the bound
`‖u^r‖_{L^2(O_R)} ≤ C R ‖∇ u‖_{L^2(O_R)}` omits the azimuthal frame-derivative contribution
`u^θ` in `∂_θ u^r = (∂_θ u) · e_r + u^θ`: for the constant horizontal field `u(x) = (1, 0, 0)`,
`∇ · u = 0`, `∇ u = 0`, and `∫_0^{2π} ∫_0^1 u^r dz dθ = 0`, while `‖u^r‖_{L^2(O_R)}^2 = π(R - 1/2)`.
`poincare_annulus_case3` includes the sharp `‖u^θ‖_{L^2(O_R)}^2` term, and
`not_poincare_annulus_case3_without_swirl` witnesses the counterexample without it.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

section Case3Poincare

private abbrev e3' (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

private lemma continuous_intervalIntegral_pair' {α : Type*} [TopologicalSpace α]
    {F : α × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    Continuous (fun x : α ↦ ∫ y in a..b, F (x, y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y ↦ F (x, y)) hF a b

private lemma contDiff_cylPoint' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylPoint (r p) (θ p) (z p)) := by
  have heq : (fun p ↦ cylPoint (r p) (θ p) (z p)) =
      fun p ↦ (r p * Real.cos (θ p)) • e3' 0 + (r p * Real.sin (θ p)) • e3' 1 + (z p) • e3' 2 := by
    funext p; ext i; fin_cases i <;> simp [cylPoint_def, vec3_apply, e3', EuclideanSpace.single]
  rw [heq]
  exact (((hr.mul (Real.contDiff_cos.comp hθ)).smul contDiff_const).add
    ((hr.mul (Real.contDiff_sin.comp hθ)).smul contDiff_const)).add (hz.smul contDiff_const)

private lemma contDiff_cylRadialComp'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylRadialComp u (r p) (θ p) (z p)) := by
  have hpt := contDiff_cylPoint' hr hθ hz
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hu.comp hpt) |>.mul
    (Real.contDiff_cos.comp hθ)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hu.comp hpt) |>.mul
      (Real.contDiff_sin.comp hθ))

private lemma contDiff_cylSwirlComp'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylSwirlComp u (r p) (θ p) (z p)) := by
  have hpt := contDiff_cylPoint' hr hθ hz
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hu.comp hpt) |>.neg.mul
    (Real.contDiff_sin.comp hθ)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hu.comp hpt) |>.mul
      (Real.contDiff_cos.comp hθ))

private lemma continuous_vecPartialDeriv'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) :
    Continuous (fun x ↦ vecPartialDeriv i u x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma continuous_cylPoint_prod3' :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylPoint p.1.1 p.1.2 p.2) :=
  (contDiff_cylPoint' (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous

private lemma deriv_cylRadialComp_r_eq'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    deriv (fun ρ ↦ cylRadialComp u ρ θ z) r =
      (vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.sin θ) * Real.cos θ +
        (vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.sin θ) * Real.sin θ := by
  have hc0 : DifferentiableAt ℝ (fun ρ ↦ u (cylPoint ρ θ z) 0) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint' contDiff_id contDiff_const contDiff_const))).differentiable
      (by simp) r
  have hc1 : DifferentiableAt ℝ (fun ρ ↦ u (cylPoint ρ θ z) 1) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint' contDiff_id contDiff_const contDiff_const))).differentiable
      (by simp) r
  have h0 : deriv (fun ρ ↦ u (cylPoint ρ θ z) 0) r =
      Real.cos θ * vecPartialDeriv 0 u (cylPoint r θ z) 0 +
      Real.sin θ * vecPartialDeriv 1 u (cylPoint r θ z) 0 := by
    have hd := deriv_cylPoint_r (f := fun y ↦ u y 0)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 0,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 0]
  have h1 : deriv (fun ρ ↦ u (cylPoint ρ θ z) 1) r =
      Real.cos θ * vecPartialDeriv 0 u (cylPoint r θ z) 1 +
      Real.sin θ * vecPartialDeriv 1 u (cylPoint r θ z) 1 := by
    have hd := deriv_cylPoint_r (f := fun y ↦ u y 1)
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 1,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 1]
  change deriv (fun ρ ↦ u (cylPoint ρ θ z) 0 * Real.cos θ +
    u (cylPoint ρ θ z) 1 * Real.sin θ) r = _
  rw [deriv_fun_add (hc0.mul_const _) (hc1.mul_const _),
    deriv_mul_const_field, deriv_mul_const_field, h0, h1]
  ring

private lemma deriv_cylRadialComp_theta_eq'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    deriv (fun φ ↦ cylRadialComp u r φ z) θ =
      r * (-(vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.sin θ) * Real.sin θ +
        (vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.sin θ) * Real.cos θ) +
        cylSwirlComp u r θ z := by
  have hc0 : DifferentiableAt ℝ (fun φ ↦ u (cylPoint r φ z) 0) θ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint' contDiff_const contDiff_id contDiff_const))).differentiable
      (by simp) θ
  have hc1 : DifferentiableAt ℝ (fun φ ↦ u (cylPoint r φ z) 1) θ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint' contDiff_const contDiff_id contDiff_const))).differentiable
      (by simp) θ
  have h0 : deriv (fun φ ↦ u (cylPoint r φ z) 0) θ =
      -r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) 0 +
      r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) 0 := by
    have hd := deriv_cylPoint_theta (f := fun y ↦ u y 0)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 0,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 0]
  have h1 : deriv (fun φ ↦ u (cylPoint r φ z) 1) θ =
      -r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) 1 +
      r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) 1 := by
    have hd := deriv_cylPoint_theta (f := fun y ↦ u y 1)
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 1,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 1]
  change deriv (fun φ ↦ u (cylPoint r φ z) 0 * Real.cos φ +
    u (cylPoint r φ z) 1 * Real.sin φ) θ = _
  rw [deriv_fun_add (hc0.fun_mul Real.differentiableAt_cos)
      (hc1.fun_mul Real.differentiableAt_sin),
    deriv_fun_mul hc0 Real.differentiableAt_cos, deriv_fun_mul hc1 Real.differentiableAt_sin,
    Real.deriv_cos, Real.deriv_sin, h0, h1]
  simp only [cylSwirlComp_def]
  ring

private lemma deriv_cylRadialComp_z_eq'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    deriv (fun ζ ↦ cylRadialComp u r θ ζ) z =
      vecPartialDeriv 2 u (cylPoint r θ z) 0 * Real.cos θ +
        vecPartialDeriv 2 u (cylPoint r θ z) 1 * Real.sin θ := by
  have hc0 : DifferentiableAt ℝ (fun ζ ↦ u (cylPoint r θ ζ) 0) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint' contDiff_const contDiff_const contDiff_id))).differentiable
      (by simp) z
  have hc1 : DifferentiableAt ℝ (fun ζ ↦ u (cylPoint r θ ζ) 1) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint' contDiff_const contDiff_const contDiff_id))).differentiable
      (by simp) z
  have h0 : deriv (fun ζ ↦ u (cylPoint r θ ζ) 0) z =
      vecPartialDeriv 2 u (cylPoint r θ z) 0 := by
    have hd := deriv_cylPoint_z (f := fun y ↦ u y 0)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 2 0]
  have h1 : deriv (fun ζ ↦ u (cylPoint r θ ζ) 1) z =
      vecPartialDeriv 2 u (cylPoint r θ z) 1 := by
    have hd := deriv_cylPoint_z (f := fun y ↦ u y 1)
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 2 1]
  change deriv (fun ζ ↦ u (cylPoint r θ ζ) 0 * Real.cos θ +
    u (cylPoint r θ ζ) 1 * Real.sin θ) z = _
  rw [deriv_fun_add (hc0.mul_const _) (hc1.mul_const _),
    deriv_mul_const_field, deriv_mul_const_field, h0, h1]

private lemma continuous_deriv_cylRadialComp_r'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun ρ ↦ cylRadialComp u ρ p.1.2 p.2) p.1.1) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun ρ ↦ cylRadialComp u ρ p.1.2 p.2) p.1.1) =
      fun p ↦
        (vecPartialDeriv 0 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
            vecPartialDeriv 1 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.sin p.1.2) * Real.cos p.1.2 +
          (vecPartialDeriv 0 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.cos p.1.2 +
            vecPartialDeriv 1 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2) * Real.sin p.1.2 :=
    funext fun p ↦ deriv_cylRadialComp_r_eq' hu p.1.1 p.1.2 p.2
  rw [heq]
  have hpt := continuous_cylPoint_prod3'
  have hth : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
  have hcos := Real.continuous_cos.comp hth
  have hsin := Real.continuous_sin.comp hth
  exact ((((continuous_vecPartialDeriv' hu 0 0).comp hpt).mul hcos).add
    (((continuous_vecPartialDeriv' hu 1 0).comp hpt).mul hsin) |>.mul hcos).add
    ((((continuous_vecPartialDeriv' hu 0 1).comp hpt).mul hcos).add
      (((continuous_vecPartialDeriv' hu 1 1).comp hpt).mul hsin) |>.mul hsin)

private lemma continuous_deriv_cylRadialComp_theta'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ cylRadialComp u p.1.1 φ p.2) p.1.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ cylRadialComp u p.1.1 φ p.2) p.1.2) =
      fun p ↦
        p.1.1 * (-(vecPartialDeriv 0 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
            vecPartialDeriv 0 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2) * Real.sin p.1.2 +
          (vecPartialDeriv 1 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
            vecPartialDeriv 1 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2) * Real.cos p.1.2) +
          cylSwirlComp u p.1.1 p.1.2 p.2 :=
    funext fun p ↦ deriv_cylRadialComp_theta_eq' hu p.1.1 p.1.2 p.2
  rw [heq]
  have hpt := continuous_cylPoint_prod3'
  have hth : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
  have hcos := Real.continuous_cos.comp hth
  have hsin := Real.continuous_sin.comp hth
  have hsw := (contDiff_cylSwirlComp' hu (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous
  exact ((continuous_fst.comp continuous_fst).mul
    (((((continuous_vecPartialDeriv' hu 0 0).comp hpt).mul hcos).add
      (((continuous_vecPartialDeriv' hu 0 1).comp hpt).mul hsin)).neg.mul hsin |>.add
      ((((continuous_vecPartialDeriv' hu 1 0).comp hpt).mul hcos).add
        (((continuous_vecPartialDeriv' hu 1 1).comp hpt).mul hsin) |>.mul hcos))).add hsw

private lemma continuous_deriv_cylRadialComp_z'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun ζ ↦ cylRadialComp u p.1.1 p.1.2 ζ) p.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun ζ ↦ cylRadialComp u p.1.1 p.1.2 ζ) p.2) =
      fun p ↦
        vecPartialDeriv 2 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
          vecPartialDeriv 2 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2 :=
    funext fun p ↦ deriv_cylRadialComp_z_eq' hu p.1.1 p.1.2 p.2
  rw [heq]
  have hpt := continuous_cylPoint_prod3'
  have hth : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
  exact (((continuous_vecPartialDeriv' hu 2 0).comp hpt).mul (Real.continuous_cos.comp hth)).add
    (((continuous_vecPartialDeriv' hu 2 1).comp hpt).mul (Real.continuous_sin.comp hth))

private lemma hasDerivAt_intervalIntegral_unit_param' {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s))
      (∫ s in (0 : ℝ)..1, deriv (fun y ↦ F (y, s)) x₀) x₀ := by
  have hcont : Continuous (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F (y, s)) x₀) := by
    have heq : (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F (y, s)) x₀) =
        fun s : ℝ ↦ (fderiv ℝ F (x₀, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      funext s
      exact ((hF.differentiable (by simp) (x₀, s)).hasFDerivAt.comp x₀
        ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const s x₀))).fderiv
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))
  refine (TauCeti.PDE.hasFDerivAt_intervalIntegral_unit hF x₀).hasDerivAt.congr_deriv ?_
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  simpa [ContinuousLinearMap.apply_apply] using hcomm.symm

private lemma intervalIntegral_abs_le_sqrt_sq' {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ∫ t in a..b, |g t| ≤ Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.2 hlt
  have hI2_nn : 0 ≤ ∫ t in a..b, g t ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg (g t)
  have hM_nn : 0 ≤ Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) := Real.sqrt_nonneg _
  have hM_sq : Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) ^ 2 =
      (b - a) * ∫ t in a..b, g t ^ 2 := Real.sq_sqrt (mul_nonneg hba.le hI2_nn)
  have hint_abs := hg.abs.intervalIntegrable_of_Icc (μ := volume) hab
  have hint_sq : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Mε : ℝ := Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) + ε
  have hMε_pos : 0 < Mε := by positivity
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (Mε / (b - a)) ^ 2) volume a b :=
    intervalIntegrable_const
  have hint_le := intervalIntegral.integral_mono_on hab (hint_abs.const_mul (2 * (Mε / (b - a))))
    (hint_sq.add hint_c) fun t _ ↦ by
      have hsq : 0 ≤ (|g t| - Mε / (b - a)) ^ 2 := sq_nonneg _
      have habs : |g t| ^ 2 = g t ^ 2 := sq_abs (g t)
      nlinarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_sq hint_c,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le hba.le
  have halg1 : (b - a) * (2 * (Mε / (b - a)) * ∫ t in a..b, |g t|) =
      2 * Mε * ∫ t in a..b, |g t| := by field_simp [hba.ne']
  have halg2 : (b - a) * ((∫ t in a..b, g t ^ 2) + (b - a) * (Mε / (b - a)) ^ 2) =
      (b - a) * (∫ t in a..b, g t ^ 2) + Mε ^ 2 := by field_simp [hba.ne']
  rw [halg1, halg2] at hmul
  have hM_le : Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) ^ 2 ≤ Mε ^ 2 := by nlinarith
  nlinarith

/-- **Azimuthal gradient bound for `u^r` under axisymmetric `u^θ` (`\eqref{eq: DV'_estimate}`)**:
when `u^θ` is axisymmetric, `∫_0^{2π} (∂_θ u^r)^2 dθ ≤ r^2 ∫_0^{2π} |∇u|^2 dθ` for every `r > 0`. -/
theorem integral_cylPartialTheta_cylRadialComp_sq_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (haxi : IsAxisymmetricCylComp (cylSwirlComp u))
    {r : ℝ} (hr : 0 < r) (z : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), cylPartialTheta (cylRadialComp u) r θ z ^ 2 ≤
      r ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), gradNormSq3 u (cylPoint r θ z) := by
  have htwoPi_pos : 0 < 2 * Real.pi := by positivity
  let g : ℝ → ℝ := fun θ ↦ ⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, radialUnit θ⟫_ℝ
  have hg_cont : Continuous g := by
    have hvec_deriv (θ : ℝ) : deriv (fun φ ↦ u (cylPoint r φ z)) θ =
        (-r * Real.sin θ) • vecPartialDeriv 0 u (cylPoint r θ z) +
          (r * Real.cos θ) • vecPartialDeriv 1 u (cylPoint r θ z) := by
      have hline : HasDerivAt (fun φ ↦ cylPoint r φ z)
          ((-r * Real.sin θ) • e3' 0 + (r * Real.cos θ) • e3' 1) θ := by
        have hfun : (fun φ ↦ cylPoint r φ z) =
            fun φ ↦ (r * Real.cos φ) • e3' 0 + (r * Real.sin φ) • e3' 1 + z • e3' 2 := by
          funext φ; ext i
          fin_cases i <;> simp [cylPoint_def, vec3_apply, e3', EuclideanSpace.single]
        rw [hfun]
        have hc : HasDerivAt (fun φ ↦ r * Real.cos φ) (-r * Real.sin θ) θ := by
          simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
        have hs : HasDerivAt (fun φ ↦ r * Real.sin φ) (r * Real.cos θ) θ := by
          simpa using (Real.hasDerivAt_sin θ).const_mul r
        simpa using ((hc.smul_const (e3' 0)).add (hs.smul_const (e3' 1))).add_const (z • e3' 2)
      have hcomp : HasDerivAt (fun φ ↦ u (cylPoint r φ z))
          ((fderiv ℝ u (cylPoint r θ z))
            ((-r * Real.sin θ) • e3' 0 + (r * Real.cos θ) • e3' 1)) θ :=
        (hu.differentiable (by simp) (cylPoint r θ z)).hasFDerivAt.comp_hasDerivAt θ hline
      rw [hcomp.deriv, map_add, map_smul, map_smul]
      rfl
    have heq : g = fun θ ↦
        (-r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) 0 +
          r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) 0) * Real.cos θ +
        (-r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) 1 +
          r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) 1) * Real.sin θ := by
      funext θ
      dsimp only [g]
      rw [hvec_deriv θ,
        ← vec3_eta (vecPartialDeriv 0 u (cylPoint r θ z)),
        ← vec3_eta (vecPartialDeriv 1 u (cylPoint r θ z)),
        smul_vec3, smul_vec3, vec3_add, radialUnit_def, inner_vec3]
      simp only [vec3_zero, vec3_one]
      ring
    rw [heq]
    have hpt : Continuous (fun θ : ℝ ↦ cylPoint r θ z) :=
      (contDiff_cylPoint' contDiff_const contDiff_id contDiff_const).continuous
    exact ((((continuous_const.mul Real.continuous_sin).mul
        ((continuous_vecPartialDeriv' hu 0 0).comp hpt)).add
      ((continuous_const.mul Real.continuous_cos).mul
        ((continuous_vecPartialDeriv' hu 1 0).comp hpt))).mul Real.continuous_cos).add
      ((((continuous_const.mul Real.continuous_sin).mul
          ((continuous_vecPartialDeriv' hu 0 1).comp hpt)).add
        ((continuous_const.mul Real.continuous_cos).mul
          ((continuous_vecPartialDeriv' hu 1 1).comp hpt))).mul Real.continuous_sin)
  have hrel (θ : ℝ) : cylPartialTheta (cylRadialComp u) r θ z = g θ + cylSwirlComp u r 0 z := by
    have hd := deriv_cylRadialComp_theta_eq' hu r θ z
    have hvec_deriv : deriv (fun φ ↦ u (cylPoint r φ z)) θ =
        (-r * Real.sin θ) • vecPartialDeriv 0 u (cylPoint r θ z) +
          (r * Real.cos θ) • vecPartialDeriv 1 u (cylPoint r θ z) := by
      have hline : HasDerivAt (fun φ ↦ cylPoint r φ z)
          ((-r * Real.sin θ) • e3' 0 + (r * Real.cos θ) • e3' 1) θ := by
        have hfun : (fun φ ↦ cylPoint r φ z) =
            fun φ ↦ (r * Real.cos φ) • e3' 0 + (r * Real.sin φ) • e3' 1 + z • e3' 2 := by
          funext φ; ext i
          fin_cases i <;> simp [cylPoint_def, vec3_apply, e3', EuclideanSpace.single]
        rw [hfun]
        have hc : HasDerivAt (fun φ ↦ r * Real.cos φ) (-r * Real.sin θ) θ := by
          simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
        have hs : HasDerivAt (fun φ ↦ r * Real.sin φ) (r * Real.cos θ) θ := by
          simpa using (Real.hasDerivAt_sin θ).const_mul r
        simpa using ((hc.smul_const (e3' 0)).add (hs.smul_const (e3' 1))).add_const (z • e3' 2)
      have hcomp : HasDerivAt (fun φ ↦ u (cylPoint r φ z))
          ((fderiv ℝ u (cylPoint r θ z))
            ((-r * Real.sin θ) • e3' 0 + (r * Real.cos θ) • e3' 1)) θ :=
        (hu.differentiable (by simp) (cylPoint r θ z)).hasFDerivAt.comp_hasDerivAt θ hline
      rw [hcomp.deriv, map_add, map_smul, map_smul]
      rfl
    have h1 : g θ = r * (-(vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.sin θ) * Real.sin θ +
        (vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.sin θ) * Real.cos θ) := by
      dsimp only [g]
      rw [hvec_deriv,
        ← vec3_eta (vecPartialDeriv 0 u (cylPoint r θ z)),
        ← vec3_eta (vecPartialDeriv 1 u (cylPoint r θ z)),
        smul_vec3, smul_vec3, vec3_add, radialUnit_def, inner_vec3]
      simp only [vec3_zero, vec3_one]
      ring
    dsimp only [cylPartialTheta_def]
    rw [hd, h1, haxi r hr θ 0 z]
  have hmean_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), cylPartialTheta (cylRadialComp u) r θ z = 0 := by
    have hG : ContDiff ℝ ∞ (fun φ : ℝ ↦ cylRadialComp u r φ z) :=
      contDiff_cylRadialComp' hu contDiff_const contDiff_id contDiff_const
    dsimp only [cylPartialTheta_def]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hG.differentiable (by simp) θ).hasDerivAt)
      (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).intervalIntegrable 0
        (2 * Real.pi))]
    simp [cylRadialComp_def, cylPoint_def, Real.cos_two_pi, Real.sin_two_pi]
  set c : ℝ := cylSwirlComp u r 0 z
  have hint_g := hg_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hint_g2 : IntervalIntegrable (fun θ ↦ g θ ^ 2) volume 0 (2 * Real.pi) :=
    (hg_cont.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hgc : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) + (2 * Real.pi) * c = 0 := by
    have hsum : (∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + c)) = 0 := by
      simpa [hrel] using hmean_zero
    rw [intervalIntegral.integral_add hint_g intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hsum
    simpa using hsum
  have hsq_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), cylPartialTheta (cylRadialComp u) r θ z ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) - (2 * Real.pi) * c ^ 2 := by
    have hfun : (fun θ ↦ cylPartialTheta (cylRadialComp u) r θ z ^ 2) =
        fun θ ↦ g θ ^ 2 + 2 * c * g θ + c ^ 2 := by
      funext θ; rw [hrel θ]; ring
    rw [hfun, intervalIntegral.integral_add (hint_g2.add (hint_g.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_add hint_g2 (hint_g.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    linear_combination 2 * c * hgc
  have hpt_g2 (θ : ℝ) : g θ ^ 2 ≤ r ^ 2 * gradNormSq3 u (cylPoint r θ z) := by
    have hcs : |g θ| ≤ ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ := by
      have hru : ‖radialUnit θ‖ = 1 := by
        have hsq : ‖radialUnit θ‖ ^ 2 = 1 := by
          rw [radialUnit_def, norm_sq_vec3]; have hsc := Real.sin_sq_add_cos_sq θ; linarith
        nlinarith [norm_nonneg (radialUnit θ)]
      simpa [g, hru] using abs_real_inner_le_norm (deriv (fun φ ↦ u (cylPoint r φ z)) θ)
        (radialUnit θ)
    have hsq1 : g θ ^ 2 ≤ ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [gradNormSq3_at_cylPoint hr θ z (hu.differentiable (by simp) _)]
    have hmul : r ^ 2 * (r⁻¹ ^ 2 * ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ ^ 2) =
        ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ ^ 2 := by
      have : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp
      linear_combination ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ ^ 2 * this
    nlinarith [sq_nonneg r, sq_nonneg ‖deriv (fun ρ ↦ u (cylPoint ρ θ z)) r‖,
      sq_nonneg ‖deriv (fun ζ ↦ u (cylPoint r θ ζ)) z‖]
  have hgn_cont : Continuous (fun θ : ℝ ↦ gradNormSq3 u (cylPoint r θ z)) := by
    have hpt : Continuous (fun θ : ℝ ↦ cylPoint r θ z) :=
      (contDiff_cylPoint' contDiff_const contDiff_id contDiff_const).continuous
    have heq : (fun θ ↦ gradNormSq3 u (cylPoint r θ z)) = fun θ ↦
        ((vecPartialDeriv 0 u (cylPoint r θ z) 0 ^ 2 + vecPartialDeriv 0 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 0 u (cylPoint r θ z) 2 ^ 2) +
          (vecPartialDeriv 1 u (cylPoint r θ z) 0 ^ 2 + vecPartialDeriv 1 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 1 u (cylPoint r θ z) 2 ^ 2)) +
          (vecPartialDeriv 2 u (cylPoint r θ z) 0 ^ 2 + vecPartialDeriv 2 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 2 u (cylPoint r θ z) 2 ^ 2) := by
      funext θ; simp only [gradNormSq3_def, Fin.sum_univ_three]
    rw [heq]
    exact ((((continuous_vecPartialDeriv' hu 0 0).comp hpt).pow 2).add
      (((continuous_vecPartialDeriv' hu 0 1).comp hpt).pow 2) |>.add
      (((continuous_vecPartialDeriv' hu 0 2).comp hpt).pow 2)).add
      ((((continuous_vecPartialDeriv' hu 1 0).comp hpt).pow 2).add
        (((continuous_vecPartialDeriv' hu 1 1).comp hpt).pow 2) |>.add
        (((continuous_vecPartialDeriv' hu 1 2).comp hpt).pow 2)) |>.add
      ((((continuous_vecPartialDeriv' hu 2 0).comp hpt).pow 2).add
        (((continuous_vecPartialDeriv' hu 2 1).comp hpt).pow 2) |>.add
        (((continuous_vecPartialDeriv' hu 2 2).comp hpt).pow 2))
  have hint_mono : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * gradNormSq3 u (cylPoint r θ z) :=
    intervalIntegral.integral_mono_on htwoPi_pos.le hint_g2
      ((hgn_cont.const_mul (r ^ 2)).intervalIntegrable 0 (2 * Real.pi))
      fun θ _ ↦ hpt_g2 θ
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hc2_nn : 0 ≤ (2 * Real.pi) * c ^ 2 := mul_nonneg htwoPi_pos.le (sq_nonneg c)
  linarith

private lemma continuous_cylRadialComp_sq_mul_r'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylRadialComp u p.1.1 p.1.2 p.2 ^ 2 * p.1.1) :=
  ((contDiff_cylRadialComp' hu (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous.pow 2).mul
    (continuous_fst.comp continuous_fst)

private lemma continuous_cylBoxGrad_mul_r'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      (deriv (fun ρ ↦ cylRadialComp u ρ p.1.2 p.2) p.1.1 ^ 2 +
        deriv (fun φ ↦ cylRadialComp u p.1.1 φ p.2) p.1.2 ^ 2 +
        deriv (fun ζ ↦ cylRadialComp u p.1.1 p.1.2 ζ) p.2 ^ 2) * p.1.1) :=
  ((((continuous_deriv_cylRadialComp_r' hu).pow 2).add
    ((continuous_deriv_cylRadialComp_theta' hu).pow 2)).add
    ((continuous_deriv_cylRadialComp_z' hu).pow 2)).mul (continuous_fst.comp continuous_fst)

/-- **Cylindrical box Poincaré inequality for Case (iii)**: on `O_R` (`R ≥ 2`), since
`∫_0^{2π} ∫_0^1 u^r(r, θ, z) dz dθ = 0` for every `r > 0`, `‖u^r‖_{L^2(O_R)}^2` is bounded by
`128 * ‖overline{∇} u^r‖_{L^2(O_R)}^2`. -/
theorem poincare_annulus_box_case3
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodicInZ u) (hdiv : ∀ x, divergence3 u x = 0)
    {R : ℝ} (hR : 2 ≤ R) :
    ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        cylRadialComp u r θ z ^ 2 * r ≤
      128 * ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2 +
          deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 +
          deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) * r := by
  have htwoPi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((continuous_intervalIntegral_pair'
      (continuous_intervalIntegral_pair' (continuous_cylRadialComp_sq_mul_r' hu) 0 1)
      0 (2 * Real.pi)).intervalIntegrable _ _)
    (((continuous_intervalIntegral_pair'
      (continuous_intervalIntegral_pair' (continuous_cylBoxGrad_mul_r' hu) 0 1)
      0 (2 * Real.pi)).const_mul 128).intervalIntegrable _ _)
    fun r hr ↦ ?_
  have hr_pos : 0 < r := by linarith [hr.1]
  simp_rw [intervalIntegral.integral_mul_const]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hr_pos.le
  let fz : ℝ → ℝ := fun θ ↦ ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z
  have hfz_cd : ContDiff ℝ ∞ fz :=
    TauCeti.PDE.contDiff_intervalIntegral_unit
      (contDiff_cylRadialComp' hu (contDiff_const (c := r)) contDiff_fst contDiff_snd)
  have hstep_z (θ : ℝ) :
      (∫ z in (0 : ℝ)..1, cylRadialComp u r θ z ^ 2) ≤
        2 * (∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) +
          2 * fz θ ^ 2 := by
    have hur_cd : ContDiff ℝ ∞ (fun ζ : ℝ ↦ cylRadialComp u r θ ζ) :=
      contDiff_cylRadialComp' hu (contDiff_const (c := r)) (contDiff_const (c := θ)) contDiff_id
    have hcd_z : ContDiff ℝ ∞ (fun ζ : ℝ ↦ cylRadialComp u r θ ζ - fz θ) :=
      hur_cd.sub (contDiff_const (c := fz θ))
    have hmean_z : ∫ z in (0 : ℝ)..1, (cylRadialComp u r θ z - fz θ) = 0 := by
      rw [intervalIntegral.integral_sub (f := fun ζ ↦ cylRadialComp u r θ ζ) (g := fun _ ↦ fz θ)
        (hur_cd.continuous.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [fz]; ring
    have hp_z := poincare_interval_zero_mean (hcd_z.of_le (by simp)).contDiffOn hmean_z
    have hderiv_sub : (fun z ↦ deriv (fun ζ ↦ cylRadialComp u r θ ζ - fz θ) z ^ 2) =
        fun z ↦ deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2 := by
      funext z
      have hd : HasDerivAt (fun ζ ↦ cylRadialComp u r θ ζ - fz θ)
          (deriv (fun ζ ↦ cylRadialComp u r θ ζ) z) z := by
        simpa using (hur_cd.differentiable (by simp) z).hasDerivAt.sub_const (fz θ)
      rw [hd.deriv]
    rw [hderiv_sub] at hp_z
    have hint1 := (hur_cd.continuous.pow 2).intervalIntegrable (μ := volume) 0 1
    have hint2 := (hcd_z.continuous.pow 2).intervalIntegrable (μ := volume) 0 1
    calc ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z ^ 2
        ≤ ∫ z in (0 : ℝ)..1, (2 * (cylRadialComp u r θ z - fz θ) ^ 2 + 2 * fz θ ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one hint1
            ((hint2.const_mul 2).add intervalIntegrable_const) fun z _ ↦ by
              nlinarith [sq_nonneg (cylRadialComp u r θ z - 2 * fz θ)]
      _ = 2 * (∫ z in (0 : ℝ)..1, (cylRadialComp u r θ z - fz θ) ^ 2) + 2 * fz θ ^ 2 := by
          rw [intervalIntegral.integral_add (f := fun z ↦ 2 * (cylRadialComp u r θ z - fz θ) ^ 2)
            (g := fun _ ↦ 2 * fz θ ^ 2) (hint2.const_mul 2) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ 2 * (∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) +
            2 * fz θ ^ 2 := by linarith
  have hpair (θ : ℝ) : Continuous (fun z : ℝ ↦ ((r, θ), z)) :=
    (continuous_const.prodMk continuous_const).prodMk continuous_id
  have hpair2 : Continuous (fun p : ℝ × ℝ ↦ ((r, p.1), p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hcont_uz2 := continuous_intervalIntegral_pair'
    ((contDiff_cylRadialComp' hu (contDiff_const (c := r)) contDiff_fst contDiff_snd).continuous.pow
      2) 0 1
  have hcont_dz2 := continuous_intervalIntegral_pair'
    (((continuous_deriv_cylRadialComp_z' hu).comp hpair2).pow 2) 0 1
  have hcont_dth2 := continuous_intervalIntegral_pair'
    (((continuous_deriv_cylRadialComp_theta' hu).comp hpair2).pow 2) 0 1
  have hint_th1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z ^ 2) ≤
      2 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) +
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), fz θ ^ 2 := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z ^ 2
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (2 * (∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) +
              2 * fz θ ^ 2) :=
          intervalIntegral.integral_mono_on htwoPi_le
            (hcont_uz2.intervalIntegrable 0 (2 * Real.pi))
            (((hcont_dz2.const_mul 2).add
              ((hfz_cd.continuous.pow 2).const_mul 2)).intervalIntegrable 0 (2 * Real.pi))
            fun θ _ ↦ hstep_z θ
      _ = 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) +
            2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), fz θ ^ 2 := by
          rw [intervalIntegral.integral_add
            (f := fun θ ↦ 2 * ∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2)
            (g := fun θ ↦ 2 * fz θ ^ 2)
            ((hcont_dz2.const_mul 2).intervalIntegrable 0 (2 * Real.pi))
            (((hfz_cd.continuous.pow 2).const_mul 2).intervalIntegrable 0 (2 * Real.pi)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let h : ℝ → ℝ := fun s ↦ fz ((2 * Real.pi) * s)
  have hh_cd : ContDiff ℝ ∞ h := hfz_cd.comp (contDiff_const.mul contDiff_id)
  have hh_mean : ∫ s in (0 : ℝ)..1, h s = 0 := by
    have hsc := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) fz (2 * Real.pi)
    rw [smul_eq_mul, mul_zero, mul_one,
      zero_theta_z_mean_cylRadialComp hu hper hdiv hr_pos] at hsc
    exact (mul_eq_zero.mp hsc).resolve_left (by positivity)
  have hp_h := poincare_interval_zero_mean (hh_cd.of_le (by simp)).contDiffOn hh_mean
  have hfz_deriv (θ : ℝ) :
      deriv fz θ = ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ :=
    (hasDerivAt_intervalIntegral_unit_param'
      (contDiff_cylRadialComp' hu (contDiff_const (c := r)) contDiff_fst contDiff_snd) θ).deriv
  have hh_deriv (s : ℝ) : deriv h s = (2 * Real.pi) * deriv fz ((2 * Real.pi) * s) := by
    have hd1 : HasDerivAt (fun t ↦ (2 * Real.pi) * t) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have hd2 : HasDerivAt fz (deriv fz ((2 * Real.pi) * s)) ((2 * Real.pi) * s) :=
      (hfz_cd.differentiable (by simp) _).hasDerivAt
    exact (hd2.comp s hd1).congr_deriv (by ring) |>.deriv
  have hfz_deriv_sq (θ : ℝ) :
      deriv fz θ ^ 2 ≤ ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 := by
    have hcs := intervalIntegral_abs_le_sqrt_sq' zero_le_one
      ((continuous_deriv_cylRadialComp_theta' hu).comp (hpair θ)).continuousOn
    simp only [sub_zero, one_mul] at hcs
    have hI2_nn : 0 ≤ ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ sq_nonneg _
    have habs : |deriv fz θ| ≤
        Real.sqrt (∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2) := by
      rw [hfz_deriv θ]
      exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hcs
    calc deriv fz θ ^ 2 = |deriv fz θ| ^ 2 := (sq_abs _).symm
      _ ≤ Real.sqrt (∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 := Real.sq_sqrt hI2_nn
  have hint_fz2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), fz θ ^ 2) ≤
      (2 * Real.pi) ^ 2 *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 := by
    have hsc1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun θ ↦ fz θ ^ 2) (2 * Real.pi)
    have hsc2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun θ ↦ deriv fz θ ^ 2) (2 * Real.pi)
    rw [smul_eq_mul, mul_zero, mul_one] at hsc1 hsc2
    have hdh_int : (∫ s in (0 : ℝ)..1, deriv h s ^ 2) =
        (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv fz θ ^ 2 := by
      have heq_dh : (fun s : ℝ ↦ deriv h s ^ 2) =
          fun s : ℝ ↦ (2 * Real.pi) ^ 2 * deriv fz ((2 * Real.pi) * s) ^ 2 := by
        funext s; rw [hh_deriv s]; ring
      rw [heq_dh, intervalIntegral.integral_const_mul, ← hsc2]; ring
    have hmono_th := intervalIntegral.integral_mono_on htwoPi_le
      (((hfz_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
        |>.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hcont_dth2.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      fun θ _ ↦ hfz_deriv_sq θ
    dsimp only [Function.comp_apply, Pi.pow_apply] at hmono_th
    simp only [fderiv_apply_one_eq_deriv] at hmono_th
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), fz θ ^ 2
        = (2 * Real.pi) * ∫ s in (0 : ℝ)..1, h s ^ 2 := hsc1.symm
      _ ≤ (2 * Real.pi) * ∫ s in (0 : ℝ)..1, deriv h s ^ 2 :=
          mul_le_mul_of_nonneg_left hp_h htwoPi_le
      _ = (2 * Real.pi) ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv fz θ ^ 2 := by
          rw [hdh_int]; ring
      _ ≤ (2 * Real.pi) ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 :=
          mul_le_mul_of_nonneg_left hmono_th (sq_nonneg _)
  let Idr := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ z in (0 : ℝ)..1, deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2
  let Idth := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2
  let Idz := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2
  have hId_nn (g : ℝ → ℝ → ℝ) :
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g θ z ^ 2 :=
    intervalIntegral.integral_nonneg htwoPi_le fun θ _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ sq_nonneg _
  have hIdr_nn := hId_nn fun θ z ↦ deriv (fun ρ ↦ cylRadialComp u ρ θ z) r
  have hIdth_nn := hId_nn fun θ z ↦ deriv (fun φ ↦ cylRadialComp u r φ z) θ
  have hIdz_nn := hId_nn fun θ z ↦ deriv (fun ζ ↦ cylRadialComp u r θ ζ) z
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hc_le : 2 * (2 * Real.pi) ^ 2 ≤ 128 := by nlinarith [Real.pi_pos]
  have hsum_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2 +
          deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 +
          deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) = Idr + Idth + Idz := by
    have hcr2 := ((continuous_deriv_cylRadialComp_r' hu).comp hpair2).pow 2
    have hct2 := ((continuous_deriv_cylRadialComp_theta' hu).comp hpair2).pow 2
    have hcz2 := ((continuous_deriv_cylRadialComp_z' hu).comp hpair2).pow 2
    have hin (θ : ℝ) : (∫ z in (0 : ℝ)..1,
          deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2 +
            deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 +
            deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) =
        (∫ z in (0 : ℝ)..1, deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2) +
          (∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2) +
          (∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) := by
      have hi1 : IntervalIntegrable
          (fun z ↦ deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2) volume 0 1 :=
        (hcr2.comp ((continuous_const (y := θ)).prodMk continuous_id)).intervalIntegrable
          (μ := volume) 0 1
      have hi2 : IntervalIntegrable
          (fun z ↦ deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2) volume 0 1 :=
        (hct2.comp ((continuous_const (y := θ)).prodMk continuous_id)).intervalIntegrable
          (μ := volume) 0 1
      have hi3 : IntervalIntegrable
          (fun z ↦ deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) volume 0 1 :=
        (hcz2.comp ((continuous_const (y := θ)).prodMk continuous_id)).intervalIntegrable
          (μ := volume) 0 1
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    simp_rw [hin]
    have ho1 : IntervalIntegrable
        (fun θ ↦ ∫ z in (0 : ℝ)..1, deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2)
        volume 0 (2 * Real.pi) :=
      (continuous_intervalIntegral_pair' hcr2 0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have ho2 : IntervalIntegrable
        (fun θ ↦ ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2)
        volume 0 (2 * Real.pi) :=
      (continuous_intervalIntegral_pair' hct2 0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have ho3 : IntervalIntegrable
        (fun θ ↦ ∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2)
        volume 0 (2 * Real.pi) :=
      (continuous_intervalIntegral_pair' hcz2 0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add (ho1.add ho2) ho3, intervalIntegral.integral_add ho1 ho2]
  rw [hsum_eq]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z ^ 2) ≤
    128 * (Idr + Idth + Idz)
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z ^ 2) ≤
      2 * Idz + 2 * ((2 * Real.pi) ^ 2 * Idth) := by linarith [hint_th1, hint_fz2]
  nlinarith

private lemma trig_rot_sq_le (a b θ : ℝ) :
    (a * Real.cos θ + b * Real.sin θ) ^ 2 ≤ a ^ 2 + b ^ 2 ∧
      (-a * Real.sin θ + b * Real.cos θ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h1 : 0 ≤ (-a * Real.sin θ + b * Real.cos θ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (a * Real.cos θ + b * Real.sin θ) ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

private lemma tripleIntegral_mono' {a b c d e f : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    {F G : (ℝ × ℝ) × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ∀ z ∈ Icc e f, F ((x, y), z) ≤ G ((x, y), z)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, F ((x, y), z)) ≤
      ∫ x in a..b, ∫ y in c..d, ∫ z in e..f, G ((x, y), z) :=
  intervalIntegral.integral_mono_on hab
    ((continuous_intervalIntegral_pair' (continuous_intervalIntegral_pair' hF e f)
      c d).intervalIntegrable a b)
    ((continuous_intervalIntegral_pair' (continuous_intervalIntegral_pair' hG e f)
      c d).intervalIntegrable a b)
    fun x hx ↦ intervalIntegral.integral_mono_on hcd
      ((continuous_intervalIntegral_pair'
        (hF.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) e f)
        |>.intervalIntegrable c d)
      ((continuous_intervalIntegral_pair'
        (hG.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) e f)
        |>.intervalIntegrable c d)
      fun y hy ↦ intervalIntegral.integral_mono_on hef
        ((hF.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
          |>.intervalIntegrable (μ := volume) e f)
        ((hG.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
          |>.intervalIntegrable (μ := volume) e f)
        fun z hz ↦ hFG x hx y hy z hz

private lemma tripleIntegral_const_mul_add {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    (hf₁ : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ f₁ p.1.1 p.1.2 p.2))
    (hf₂ : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ f₂ p.1.1 p.1.2 p.2))
    (a b c d e f K C₁ : ℝ) :
    (∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, K * (C₁ * f₁ r θ z + f₂ r θ z)) =
      K * (C₁ * (∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, f₁ r θ z) +
        (∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, f₂ r θ z)) := by
  have hz (r θ : ℝ) : (∫ z in e..f, K * (C₁ * f₁ r θ z + f₂ r θ z)) =
      K * (C₁ * (∫ z in e..f, f₁ r θ z) + (∫ z in e..f, f₂ r θ z)) := by
    have hp : Continuous (fun z : ℝ ↦ ((r, θ), z)) :=
      (continuous_const.prodMk continuous_const).prodMk continuous_id
    have hi₁ : IntervalIntegrable (fun z ↦ f₁ r θ z) volume e f :=
      (hf₁.comp hp).intervalIntegrable (μ := volume) e f
    have hi₂ : IntervalIntegrable (fun z ↦ f₂ r θ z) volume e f :=
      (hf₂.comp hp).intervalIntegrable (μ := volume) e f
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi₁.const_mul C₁) hi₂, intervalIntegral.integral_const_mul]
  simp_rw [hz]
  have hθ (r : ℝ) : (∫ θ in c..d, K * (C₁ * (∫ z in e..f, f₁ r θ z) + (∫ z in e..f, f₂ r θ z))) =
      K * (C₁ * (∫ θ in c..d, ∫ z in e..f, f₁ r θ z) + (∫ θ in c..d, ∫ z in e..f, f₂ r θ z)) := by
    have hp2 : Continuous (fun p : ℝ × ℝ ↦ ((r, p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have ho₁ : IntervalIntegrable (fun θ ↦ ∫ z in e..f, f₁ r θ z) volume c d :=
      (continuous_intervalIntegral_pair' (hf₁.comp hp2) e f).intervalIntegrable (μ := volume) c d
    have ho₂ : IntervalIntegrable (fun θ ↦ ∫ z in e..f, f₂ r θ z) volume c d :=
      (continuous_intervalIntegral_pair' (hf₂.comp hp2) e f).intervalIntegrable (μ := volume) c d
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ho₁.const_mul C₁) ho₂, intervalIntegral.integral_const_mul]
  simp_rw [hθ]
  have hG₁ : Continuous (fun r : ℝ ↦ ∫ θ in c..d, ∫ z in e..f, f₁ r θ z) :=
    continuous_intervalIntegral_pair' (continuous_intervalIntegral_pair' hf₁ e f) c d
  have hG₂ : Continuous (fun r : ℝ ↦ ∫ θ in c..d, ∫ z in e..f, f₂ r θ z) :=
    continuous_intervalIntegral_pair' (continuous_intervalIntegral_pair' hf₂ e f) c d
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hG₁.const_mul C₁).intervalIntegrable (μ := volume) a b)
      (hG₂.intervalIntegrable (μ := volume) a b), intervalIntegral.integral_const_mul]

/-- **Corrected cylindrical Poincaré inequality for Case (iii) (`\eqref{eq: Poincare_case3}`)**:
for any smooth, `z`-periodic, divergence-free vector field `u` on `ℝ³` and `R ≥ 2`,
`‖u^r‖_{L^2(O_R)}^2 ≤ 512 (R^2 ‖∇ u‖_{L^2(O_R)}^2 + ‖u^θ‖_{L^2(O_R)}^2)`. -/
theorem poincare_annulus_case3
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodicInZ u) (hdiv : ∀ x, divergence3 u x = 0)
    {R : ℝ} (hR : 2 ≤ R) :
    ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        cylRadialComp u r θ z ^ 2 * r ≤
      512 * (R ^ 2 * (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
              gradNormSq3 u (cylPoint r θ z) * r) +
          ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            cylSwirlComp u r θ z ^ 2 * r) := by
  have hbox := poincare_annulus_box_case3 hu hper hdiv hR
  have hpt (r : ℝ) (hr : r ∈ Icc (R - 1) R) (θ z : ℝ) :
      (deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2 +
          deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 +
          deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) * r ≤
        4 * (R ^ 2 * (gradNormSq3 u (cylPoint r θ z) * r) +
          cylSwirlComp u r θ z ^ 2 * r) := by
    have hr_pos : 0 < r := by linarith [hr.1]
    have hr2_le : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2 2
    have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
    have hgn_eq : gradNormSq3 u (cylPoint r θ z) =
        (vecPartialDeriv 0 u (cylPoint r θ z) 0 ^ 2 + vecPartialDeriv 0 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 0 u (cylPoint r θ z) 2 ^ 2) +
          (vecPartialDeriv 1 u (cylPoint r θ z) 0 ^ 2 + vecPartialDeriv 1 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 1 u (cylPoint r θ z) 2 ^ 2) +
          (vecPartialDeriv 2 u (cylPoint r θ z) 0 ^ 2 + vecPartialDeriv 2 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 2 u (cylPoint r θ z) 2 ^ 2) := by
      simp only [gradNormSq3_def, Fin.sum_univ_three]
    have hgn_nn : 0 ≤ gradNormSq3 u (cylPoint r θ z) := gradNormSq3_nonneg u _
    have hsq02 : 0 ≤ vecPartialDeriv 0 u (cylPoint r θ z) 2 ^ 2 := sq_nonneg _
    have hsq12 : 0 ≤ vecPartialDeriv 1 u (cylPoint r θ z) 2 ^ 2 := sq_nonneg _
    have hsq22 : 0 ≤ vecPartialDeriv 2 u (cylPoint r θ z) 2 ^ 2 := sq_nonneg _
    have hsq0 : 0 ≤ vecPartialDeriv 0 u (cylPoint r θ z) 0 ^ 2 +
        vecPartialDeriv 0 u (cylPoint r θ z) 1 ^ 2 +
        vecPartialDeriv 0 u (cylPoint r θ z) 2 ^ 2 := by positivity
    have hsq1 : 0 ≤ vecPartialDeriv 1 u (cylPoint r θ z) 0 ^ 2 +
        vecPartialDeriv 1 u (cylPoint r θ z) 1 ^ 2 +
        vecPartialDeriv 1 u (cylPoint r θ z) 2 ^ 2 := by positivity
    have hsq2 : 0 ≤ vecPartialDeriv 2 u (cylPoint r θ z) 0 ^ 2 +
        vecPartialDeriv 2 u (cylPoint r θ z) 1 ^ 2 +
        vecPartialDeriv 2 u (cylPoint r θ z) 2 ^ 2 := by positivity
    have hdr_le : deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2 ≤
        gradNormSq3 u (cylPoint r θ z) := by
      rw [deriv_cylRadialComp_r_eq' hu r θ z]
      have h1 := (trig_rot_sq_le
        (vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.sin θ)
        (vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.sin θ) θ).1
      have h2 := (trig_rot_sq_le (vecPartialDeriv 0 u (cylPoint r θ z) 0)
        (vecPartialDeriv 1 u (cylPoint r θ z) 0) θ).1
      have h3 := (trig_rot_sq_le (vecPartialDeriv 0 u (cylPoint r θ z) 1)
        (vecPartialDeriv 1 u (cylPoint r θ z) 1) θ).1
      linarith [hgn_eq]
    have hdth_le : deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 ≤
        2 * (R ^ 2 * gradNormSq3 u (cylPoint r θ z)) + 2 * cylSwirlComp u r θ z ^ 2 := by
      rw [deriv_cylRadialComp_theta_eq' hu r θ z]
      set A := -(vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.sin θ) * Real.sin θ +
        (vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.sin θ) * Real.cos θ
      have hsplit : (r * A + cylSwirlComp u r θ z) ^ 2 ≤
          2 * (r ^ 2 * A ^ 2) + 2 * cylSwirlComp u r θ z ^ 2 := by
        nlinarith [sq_nonneg (r * A - cylSwirlComp u r θ z)]
      have hA_le : A ^ 2 ≤ gradNormSq3 u (cylPoint r θ z) := by
        have h1 := (trig_rot_sq_le
          (vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.cos θ +
            vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.sin θ)
          (vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.cos θ +
            vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.sin θ) θ).2
        have h2 := (trig_rot_sq_le (vecPartialDeriv 0 u (cylPoint r θ z) 0)
          (vecPartialDeriv 0 u (cylPoint r θ z) 1) θ).1
        have h3 := (trig_rot_sq_le (vecPartialDeriv 1 u (cylPoint r θ z) 0)
          (vecPartialDeriv 1 u (cylPoint r θ z) 1) θ).1
        linarith [hgn_eq]
      have hrA := mul_le_mul hr2_le hA_le (sq_nonneg A) (sq_nonneg R)
      linarith
    have hdz_le : deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2 ≤
        gradNormSq3 u (cylPoint r θ z) := by
      rw [deriv_cylRadialComp_z_eq' hu r θ z]
      have h1 := (trig_rot_sq_le (vecPartialDeriv 2 u (cylPoint r θ z) 0)
        (vecPartialDeriv 2 u (cylPoint r θ z) 1) θ).1
      linarith [hgn_eq]
    have h1R : gradNormSq3 u (cylPoint r θ z) ≤ R ^ 2 * gradNormSq3 u (cylPoint r θ z) := by
      simpa using mul_le_mul_of_nonneg_right hR2_ge1 hgn_nn
    have hS_nn : 0 ≤ cylSwirlComp u r θ z ^ 2 := sq_nonneg _
    have hsum : deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2 +
          deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 +
          deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2 ≤
        4 * (R ^ 2 * gradNormSq3 u (cylPoint r θ z)) + 4 * cylSwirlComp u r θ z ^ 2 := by
      linarith
    calc (deriv (fun ρ ↦ cylRadialComp u ρ θ z) r ^ 2 +
            deriv (fun φ ↦ cylRadialComp u r φ z) θ ^ 2 +
            deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2) * r
        ≤ (4 * (R ^ 2 * gradNormSq3 u (cylPoint r θ z)) + 4 * cylSwirlComp u r θ z ^ 2) * r :=
          mul_le_mul_of_nonneg_right hsum hr_pos.le
      _ = 4 * (R ^ 2 * (gradNormSq3 u (cylPoint r θ z) * r) + cylSwirlComp u r θ z ^ 2 * r) := by
          ring
  have hcont_gn : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      gradNormSq3 u (cylPoint p.1.1 p.1.2 p.2) * p.1.1) := by
    have hgn_cont : Continuous (gradNormSq3 u) := by
      have heq : gradNormSq3 u = fun x ↦
          ((vecPartialDeriv 0 u x 0 ^ 2 + vecPartialDeriv 0 u x 1 ^ 2 +
              vecPartialDeriv 0 u x 2 ^ 2) +
            (vecPartialDeriv 1 u x 0 ^ 2 + vecPartialDeriv 1 u x 1 ^ 2 +
              vecPartialDeriv 1 u x 2 ^ 2)) +
            (vecPartialDeriv 2 u x 0 ^ 2 + vecPartialDeriv 2 u x 1 ^ 2 +
              vecPartialDeriv 2 u x 2 ^ 2) := by
        funext x; simp only [gradNormSq3_def, Fin.sum_univ_three]
      rw [heq]
      exact ((((continuous_vecPartialDeriv' hu 0 0).pow 2).add
        ((continuous_vecPartialDeriv' hu 0 1).pow 2) |>.add
        ((continuous_vecPartialDeriv' hu 0 2).pow 2)).add
        (((continuous_vecPartialDeriv' hu 1 0).pow 2).add
          ((continuous_vecPartialDeriv' hu 1 1).pow 2) |>.add
          ((continuous_vecPartialDeriv' hu 1 2).pow 2))).add
        (((continuous_vecPartialDeriv' hu 2 0).pow 2).add
          ((continuous_vecPartialDeriv' hu 2 1).pow 2) |>.add
          ((continuous_vecPartialDeriv' hu 2 2).pow 2))
    exact (hgn_cont.comp continuous_cylPoint_prod3').mul (continuous_fst.comp continuous_fst)
  have hcont_sw : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      cylSwirlComp u p.1.1 p.1.2 p.2 ^ 2 * p.1.1) :=
    ((contDiff_cylSwirlComp' hu (contDiff_fst.comp contDiff_fst)
      (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous.pow 2).mul
      (continuous_fst.comp continuous_fst)
  have hint_mono := tripleIntegral_mono' (a := R - 1) (b := R) (c := 0) (d := 2 * Real.pi)
    (e := 0) (f := 1) (by linarith) (by positivity) zero_le_one
    (continuous_cylBoxGrad_mul_r' hu) (((hcont_gn.const_mul (R ^ 2)).add hcont_sw).const_mul 4)
    fun r hr θ _ z _ ↦ hpt r hr θ z
  dsimp only [Pi.add_apply] at hint_mono
  rw [tripleIntegral_const_mul_add hcont_gn hcont_sw (R - 1) R 0 (2 * Real.pi) 0 1 4 (R ^ 2)]
    at hint_mono
  linarith

/-- **Counterexample to `\eqref{eq: Poincare_case3}` without the swirl term**: for the constant
horizontal field `u(x) = (1, 0, 0)`, `u` is smooth, `z`-periodic, and divergence-free with
`gradNormSq3 u = 0`, yet `‖u^r‖_{L^2(O_R)}^2 = π(R - 1/2) > 0` for every `R ≥ 2`. -/
theorem not_poincare_annulus_case3_without_swirl :
    ∃ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ u ∧ IsPeriodicInZ u ∧ (∀ x, divergence3 u x = 0) ∧
      ∀ {R : ℝ}, 2 ≤ R →
        (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          gradNormSq3 u (cylPoint r θ z) * r = 0) ∧
        0 < ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          cylRadialComp u r θ z ^ 2 * r := by
  refine ⟨fun _ ↦ vec3 1 0 0, contDiff_const, fun _ _ _ ↦ rfl, fun x ↦ ?_, fun {R} hR ↦ ⟨?_, ?_⟩⟩
  · simp [divergence3_def, vecPartialDeriv_def]
  · simp [gradNormSq3_def, vecPartialDeriv_def]
  · have hur (r θ z : ℝ) : cylRadialComp (fun _ ↦ vec3 1 0 0) r θ z = Real.cos θ := by
      simp [cylRadialComp_def, vec3_apply]
    simp_rw [hur, intervalIntegral.integral_const, sub_zero, one_smul]
    have hcos2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
      have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun φ ↦ (φ + Real.sin φ * Real.cos φ) / 2) (Real.cos θ ^ 2) θ := fun θ _ ↦ by
        refine (((hasDerivAt_id θ).add
          ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))).div_const 2).congr_deriv ?_
        have hsc := Real.sin_sq_add_cos_sq θ
        linarith [show Real.cos θ * Real.cos θ = Real.cos θ ^ 2 by ring,
          show Real.sin θ * (-Real.sin θ) = -Real.sin θ ^ 2 by ring]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi))]
      simp [Real.sin_two_pi, Real.cos_two_pi]
    have hr_int : ∫ r in (R - 1)..R, r = R - 1 / 2 := by
      have hd : ∀ r ∈ uIcc (R - 1) R, HasDerivAt (fun ρ ↦ ρ ^ 2 / 2) r r := fun r _ ↦ by
        simpa [sq] using (((hasDerivAt_id r).mul (hasDerivAt_id r)).div_const 2).congr_deriv
          (by ring : (1 * r + r * 1) / 2 = r)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id.intervalIntegrable (μ := volume) _ _)]
      ring
    simp_rw [intervalIntegral.integral_mul_const, hcos2]
    rw [intervalIntegral.integral_const_mul, hr_int]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith

end Case3Poincare

end Papers.arxiv_2212_05809
