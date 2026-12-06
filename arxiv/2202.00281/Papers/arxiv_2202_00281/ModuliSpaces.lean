/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "The Gradient flow
   equation of Rabinowitz action functional in a symplectization", arXiv:2202.00281,
   https://arxiv.org/abs/2202.00281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_00281.Symplectization

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Moduli Spaces of Gradient Flow Lines and Construction of `Ψ` and `Φ`

Formalizes Sections 1 and 4 of Urs Frauenfelder, *"The Gradient flow equation of Rabinowitz action
functional in a symplectization"* (`arXiv:2202.00281`):

1. **Free loop space `ℒ = C^∞(S¹, N)` and cylinder space `C^∞(ℝ × S¹, N)`**:
   `SmoothLoop`, `SmoothCylinder`, tangent velocity fields `dt` and `ds`, loop pullback integrals
   `∫₀¹ u^* λ`, and the Stokes / Cartan variational identity
   `∂_s ∫₀¹ u_s^* λ = ∫₀¹ dλ(∂_s u, ∂_t u) dt` (`hasDerivAt_loopPullbackIntegral`).
2. **Rabinowitz gradient flow equation `(3)` and constrained area gradient flow equation `(4)`**:
   `IsRabinowitzFlowSol`, `rabinowitzEnergy` `E(u, τ)`, `ModuliSpace1` `ℳ₁`,
   `IsConstrainedAreaFlowSol`, `constrainedAreaEnergy` `E(v)`, and `ModuliSpace2` `ℳ₂`.
3. **Symplectization radial shift `σ_u(s)` and the map `Ψ : ℳ₁ → ℳ₂` (Section 1)**:
   `shiftAngle u s = -ln (∫₀¹ H(u(s, t)) dt + 1)` (with the corrected `+ 1` sign; see
   `README.md#formalization-notes`), asymptotic vanishing `lim_{s → ±∞} σ_u(s) = 0`, and
   `psiMap : ModuliSpace1 → ModuliSpace2`.
4. **Lagrange multiplier formula (`Lemma 5`, equation `(16)`) and construction of `Φ : ℳ₂ → ℳ₁`
   (Section 4)**: `lagrangeMultiplier_eq_area`, `areaSlope` `b_v(s) = ∂_s ∫₀¹ v_s^* λ ≥ 0`,
   `integral_areaSlope_eq_energy` `‖b_v‖_{L¹} = E(v)`, and `phiMap : ModuliSpace2 → ModuliSpace1`.

## Main declarations

* `Papers.arxiv_2202_00281.SmoothLoop`, `Papers.arxiv_2202_00281.SmoothCylinder`
* `Papers.arxiv_2202_00281.hasDerivAt_loopPullbackIntegral`
* `Papers.arxiv_2202_00281.IsRabinowitzFlowSol`, `Papers.arxiv_2202_00281.rabinowitzEnergy`,
  `Papers.arxiv_2202_00281.ModuliSpace1`
* `Papers.arxiv_2202_00281.IsConstrainedAreaFlowSol`,
  `Papers.arxiv_2202_00281.constrainedAreaEnergy`, `Papers.arxiv_2202_00281.ModuliSpace2`
* `Papers.arxiv_2202_00281.shiftAngle`, `Papers.arxiv_2202_00281.psiCylinder`,
  `Papers.arxiv_2202_00281.psiMap`
* `Papers.arxiv_2202_00281.lagrangeMultiplier_eq_area`, `Papers.arxiv_2202_00281.areaSlope`,
  `Papers.arxiv_2202_00281.integral_areaSlope_eq_energy`, `Papers.arxiv_2202_00281.phiMap`

## Source correspondence

* Section 1 (`arXiv:2202.00281`, lines 73–149, equations `(3)` and `(4)`):
  `IsRabinowitzFlowSol`, `rabinowitzEnergy`, `ModuliSpace1`, `IsConstrainedAreaFlowSol`,
  `constrainedAreaEnergy`, `ModuliSpace2`, `shiftAngle`, `psiMap`.
* Section 4 (`arXiv:2202.00281`, lines 494–566, `Lemma 5`, equation `(16)`):
  `lagrangeMultiplier_eq_area`, `areaSlope`, `integral_areaSlope_eq_energy`, `phiMap`.

## Formalization Notes

* In Section 1 (line 137) and Section 5 (line 597), the source prints
  `σ_u(s) = -ln (∫₀¹ H(u(s, t)) dt - 1)` instead of `-ln (∫₀¹ H(u(s, t)) dt + 1)`.
  `shiftAngle` uses `+ 1`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2202_00281

/-! ### Smooth loops and cylinders on a manifold -/

section LoopsAndCylinders

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A smooth free loop `u ∈ ℒ = C^∞(S¹, N)` on `S¹ = ℝ / ℤ`, represented by its `1`-periodic
lift `ℝ → N`. -/
@[ext]
structure SmoothLoop (I : ModelWithCorners ℝ E H) (N : Type*)
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] where
  /-- Underlying `1`-periodic smooth map `ℝ → N`. -/
  toFun : ℝ → N
  /-- Smoothness of the loop. -/
  smooth : ContMDiff 𝓘(ℝ) I ∞ toFun
  /-- `1`-periodicity `u(t + 1) = u(t)` on `S¹ = ℝ / ℤ`. -/
  periodic : ∀ t : ℝ, toFun (t + 1) = toFun t

/-- A smooth `1`-periodic cylinder `u ∈ C^∞(ℝ × S¹, N)` on `ℝ × S¹`, represented by its
`1`-periodic lift `ℝ × ℝ → N`. -/
@[ext]
structure SmoothCylinder (I : ModelWithCorners ℝ E H) (N : Type*)
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] where
  /-- Underlying smooth map `ℝ × ℝ → N`. -/
  toFun : ℝ × ℝ → N
  /-- Smoothness on `ℝ × ℝ`. -/
  smooth : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ toFun
  /-- `1`-periodicity in the circle variable `t`: `u(s, t + 1) = u(s, t)`. -/
  periodic : ∀ s t : ℝ, toFun (s, t + 1) = toFun (s, t)

variable {I : ModelWithCorners ℝ E H} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

@[nolint defsWithUnderscore]
instance : CoeFun (SmoothLoop I N) (fun _ ↦ ℝ → N) where
  coe u := u.toFun

/-- Loop velocity tangent vector `∂_t u(t) ∈ T_{u(t)} N`. -/
def SmoothLoop.dt (u : SmoothLoop I N) (t : ℝ) : TangentSpace I (u t) :=
  mfderiv 𝓘(ℝ) I u t (1 : ℝ)

/-- Definitional expansion of `SmoothLoop.dt`. -/
theorem SmoothLoop.dt_def (u : SmoothLoop I N) (t : ℝ) :
    u.dt t = mfderiv 𝓘(ℝ) I u t (1 : ℝ) := by rfl

/-- Pullback integral `∫_{S¹} u^* θ = ∫₀¹ θ_{u(t)}(∂_t u(t)) dt` of a `1`-form `θ`. -/
def SmoothLoop.pullbackIntegral (u : SmoothLoop I N) (θ : SmoothForm I N ℝ 1) : ℝ :=
  ∫ t in (0 : ℝ)..1, θ.1 (u t) ![u.dt t]

/-- Definitional expansion of `SmoothLoop.pullbackIntegral`. -/
theorem SmoothLoop.pullbackIntegral_def (u : SmoothLoop I N) (θ : SmoothForm I N ℝ 1) :
    u.pullbackIntegral θ = ∫ t in (0 : ℝ)..1, θ.1 (u t) ![u.dt t] := by rfl

/-- Mean value `∫₀¹ f(u(t)) dt` of a function `f : N → ℝ` along a loop `u`. -/
def SmoothLoop.meanValue (u : SmoothLoop I N) (f : N → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (u t)

/-- Definitional expansion of `SmoothLoop.meanValue`. -/
theorem SmoothLoop.meanValue_def (u : SmoothLoop I N) (f : N → ℝ) :
    u.meanValue f = ∫ t in (0 : ℝ)..1, f (u t) := by rfl

@[nolint defsWithUnderscore]
instance : CoeFun (SmoothCylinder I N) (fun _ ↦ ℝ × ℝ → N) where
  coe u := u.toFun

/-- Partial derivative `∂_s u(s, t) ∈ T_{u(s, t)} N` along the cylinder axis `ℝ`. -/
def SmoothCylinder.ds (u : SmoothCylinder I N) (p : ℝ × ℝ) : TangentSpace I (u p) :=
  mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u p (1, 0)

/-- Definitional expansion of `SmoothCylinder.ds`. -/
theorem SmoothCylinder.ds_def (u : SmoothCylinder I N) (p : ℝ × ℝ) :
    u.ds p = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u p (1, 0) := by rfl

/-- Partial derivative `∂_t u(s, t) ∈ T_{u(s, t)} N` along the circle `S¹`. -/
def SmoothCylinder.dt (u : SmoothCylinder I N) (p : ℝ × ℝ) : TangentSpace I (u p) :=
  mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u p (0, 1)

/-- Definitional expansion of `SmoothCylinder.dt`. -/
theorem SmoothCylinder.dt_def (u : SmoothCylinder I N) (p : ℝ × ℝ) :
    u.dt p = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u p (0, 1) := by rfl

/-- Time-slice loop `u_s = u(s, ·) ∈ ℒ` at `s ∈ ℝ`. -/
def SmoothCylinder.slice (u : SmoothCylinder I N) (s : ℝ) : SmoothLoop I N where
  toFun t := u (s, t)
  smooth := u.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  periodic t := u.periodic s t

@[simp]
theorem SmoothCylinder.slice_apply (u : SmoothCylinder I N) (s t : ℝ) :
    u.slice s t = u (s, t) := by rfl

theorem SmoothCylinder.slice_dt (u : SmoothCylinder I N) (s t : ℝ) :
    (u.slice s).dt t = u.dt (s, t) := by
  have hcomp : (u.slice s).toFun = u.toFun ∘ fun τ : ℝ ↦ (s, τ) := rfl
  have hm : mfderiv 𝓘(ℝ) I (u.toFun ∘ fun τ : ℝ ↦ (s, τ)) t (1 : ℝ) =
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u.toFun (s, t)
        (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun τ : ℝ ↦ (s, τ)) t (1 : ℝ)) := by
    rw [mfderiv_comp t (u.smooth.mdifferentiableAt (x := (s, t)) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (x := t)
        (by norm_num : (∞ : ℕ∞ω) ≠ 0))]
    rfl
  rw [SmoothLoop.dt, hcomp, hm]
  have hslice_mf : mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun τ : ℝ ↦ (s, τ)) t (1 : ℝ) = (0, 1) := by
    have hmf : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun τ : ℝ ↦ (s, τ)) t
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) s t).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ)) t)
    rw [hmf.mfderiv]
    exact Prod.ext rfl rfl
  rw [hslice_mf, SmoothCylinder.dt]

theorem SmoothCylinder.ds_periodic (u : SmoothCylinder I N) (s t : ℝ) :
    u.ds (s, t + 1) = u.ds (s, t) := by
  have h1 : mfderiv 𝓘(ℝ) I (fun σ : ℝ ↦ u (σ, t + 1)) s (1 : ℝ) =
      u.ds (s, t + 1) := by
    have hcomp : (fun σ : ℝ ↦ u (σ, t + 1)) = u.toFun ∘ fun σ : ℝ ↦ (σ, t + 1) := rfl
    have hm : mfderiv 𝓘(ℝ) I (u.toFun ∘ fun σ : ℝ ↦ (σ, t + 1)) s (1 : ℝ) =
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u.toFun (s, t + 1)
          (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun σ : ℝ ↦ (σ, t + 1)) s (1 : ℝ)) := by
      rw [mfderiv_comp (f := fun σ : ℝ ↦ (σ, t + 1)) s
        (u.smooth.mdifferentiableAt (x := (s, t + 1)) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
        ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (x := s)
          (by norm_num : (∞ : ℕ∞ω) ≠ 0))]
      rfl
    have hmf : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun σ : ℝ ↦ (σ, t + 1)) s
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ)) s).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (t + 1) s)
    rw [hcomp, hm, hmf.mfderiv]
    exact congrArg (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u.toFun (s, t + 1)) (Prod.ext rfl rfl)
  have h0 : mfderiv 𝓘(ℝ) I (fun σ : ℝ ↦ u (σ, t)) s (1 : ℝ) =
      u.ds (s, t) := by
    have hcomp : (fun σ : ℝ ↦ u (σ, t)) = u.toFun ∘ fun σ : ℝ ↦ (σ, t) := rfl
    have hm : mfderiv 𝓘(ℝ) I (u.toFun ∘ fun σ : ℝ ↦ (σ, t)) s (1 : ℝ) =
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u.toFun (s, t)
          (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun σ : ℝ ↦ (σ, t)) s (1 : ℝ)) := by
      rw [mfderiv_comp (f := fun σ : ℝ ↦ (σ, t)) s
        (u.smooth.mdifferentiableAt (x := (s, t)) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
        ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (x := s)
          (by norm_num : (∞ : ℕ∞ω) ≠ 0))]
      rfl
    have hmf : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun σ : ℝ ↦ (σ, t)) s
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ)) s).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) t s)
    rw [hcomp, hm, hmf.mfderiv]
    exact congrArg (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u.toFun (s, t)) (Prod.ext rfl rfl)
  have hfun : (fun σ : ℝ ↦ u (σ, t + 1)) = (fun σ : ℝ ↦ u (σ, t)) :=
    funext fun σ ↦ u.periodic σ t
  rw [← h1, ← h0, hfun]
  rfl

private lemma SmoothCylinder.smooth_model (u : SmoothCylinder I N) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u.toFun := by
  intro p
  have h := (contMDiffAt_iff.mp (u.smooth p)).2
  have hrange : Set.range (𝓘(ℝ).prod 𝓘(ℝ)) = univ := by ext x; simp
  rw [hrange, contDiffWithinAt_univ] at h
  rw [contMDiffAt_iff]
  refine ⟨u.smooth.continuous.continuousAt, ?_⟩
  rw [𝓘(ℝ, ℝ × ℝ).range_eq_univ, contDiffWithinAt_univ]
  exact h

private lemma SmoothCylinder.mfderiv_model_eq (u : SmoothCylinder I N) (p : ℝ × ℝ) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I u.toFun p v = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u.toFun p v := by
  have hm_prod : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) I u.toFun p v =
      fderivWithin ℝ (writtenInExtChartAt (𝓘(ℝ).prod 𝓘(ℝ)) I p u.toFun)
        (Set.range (𝓘(ℝ).prod 𝓘(ℝ))) (extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) p p) v := by
    simp only [mfderiv, u.smooth.mdifferentiableAt (x := p) (by norm_num : (∞ : ℕ∞ω) ≠ 0),
      ↓reduceIte]
    rfl
  have hm_mod : mfderiv 𝓘(ℝ, ℝ × ℝ) I u.toFun p v =
      fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) I p u.toFun)
        (Set.range 𝓘(ℝ, ℝ × ℝ)) (extChartAt 𝓘(ℝ, ℝ × ℝ) p p) v := by
    simp only [mfderiv, u.smooth_model.mdifferentiableAt (x := p) (by norm_num : (∞ : ℕ∞ω) ≠ 0),
      ↓reduceIte]
    rfl
  have hrange : Set.range (𝓘(ℝ).prod 𝓘(ℝ)) = Set.range 𝓘(ℝ, ℝ × ℝ) := by
    ext x; simp
  rw [hm_mod, hm_prod, hrange]
  rfl

/-- Smoothness of the model-space pullback
`(fun p ↦ (SmoothForm.mpullback u.toFun u.smooth_model θ).1 p)` on `ℝ × ℝ`. -/
private lemma contDiff_mpullback_cylinder (u : SmoothCylinder I N)
    (θ : SmoothForm I N ℝ 1) :
    let f : (ℝ × ℝ) → ((ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :=
      fun p ↦ (SmoothForm.mpullback u.toFun u.smooth_model θ).1 p
    ContDiff ℝ ∞ f := by
  let β : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 := SmoothForm.mpullback u.toFun u.smooth_model θ
  let f : (ℝ × ℝ) → ((ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) := fun x ↦ β.1 x
  change ContDiff ℝ ∞ f
  rw [contDiff_iff_contDiffAt]
  intro p
  have h := RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt β.1 (β.contMDiff p)
  rw [𝓘(ℝ, ℝ × ℝ).range_eq_univ, contDiffWithinAt_univ] at h
  have hin : RoughForm.inChartAt (I := 𝓘(ℝ, ℝ × ℝ)) β.1 p = f := by
    ext x w
    rw [RoughForm.inChartAt_apply]
    simp [mfderivWithin_univ, mfderiv_id]
    rfl
  rw [hin] at h
  exact h

/-- Smoothness of `(s, t) ↦ ω_{u(s, t)}(∂_s u(s, t), ∂_t u(s, t))` for any smooth `2`-form `ω`
and smooth cylinder `u`. -/
theorem contDiff_eval₂_ds_dt (u : SmoothCylinder I N) (η : SmoothForm I N ℝ 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ η.eval₂ (u p) (u.ds p) (u.dt p)) := by
  let β : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 2 := SmoothForm.mpullback u.toFun u.smooth_model η
  let f : (ℝ × ℝ) → ((ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) := fun x ↦ β.1 x
  have hβ_cd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have h := RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt β.1 (β.contMDiff p)
    rw [𝓘(ℝ, ℝ × ℝ).range_eq_univ, contDiffWithinAt_univ] at h
    have hin : RoughForm.inChartAt (I := 𝓘(ℝ, ℝ × ℝ)) β.1 p = f := by
      ext x w
      rw [RoughForm.inChartAt_apply]
      simp [mfderivWithin_univ, mfderiv_id]
      rfl
    rwa [hin] at h
  have happ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ f p ![(1, 0), (0, 1)]) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ)).contDiff.comp
      hβ_cd
  have heq : (fun p : ℝ × ℝ ↦ η.eval₂ (u p) (u.ds p) (u.dt p)) =
      (fun p : ℝ × ℝ ↦ f p ![(1, 0), (0, 1)]) := by
    ext p
    let v₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (1, 0)
    let v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (0, 1)
    have h1 : f p ![(1, 0), (0, 1)] = β.eval₂ p v₁ v₂ :=
      (SmoothBundleForm.eval₂_apply β p v₁ v₂).symm
    rw [h1, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
    dsimp only [β]
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    refine congrArg (fun w : Fin 2 → TangentSpace I (u.toFun p) ↦ η.val (u.toFun p) w) ?_
    ext i
    fin_cases i
    · exact (u.mfderiv_model_eq p (1, 0)).symm
    · exact (u.mfderiv_model_eq p (0, 1)).symm
  rw [heq]
  exact happ

/-- **Cartan / Stokes identity on `ℝ × S¹`**: for any smooth `1`-form `θ` on `N` and smooth
`1`-periodic cylinder `u`,
`∂_s ∫₀¹ u_s^* θ = ∫₀¹ (dθ)_{u(s, t)}(∂_s u(s, t), ∂_t u(s, t)) dt`. -/
theorem hasDerivAt_loopPullbackIntegral (u : SmoothCylinder I N)
    (θ : SmoothForm I N ℝ 1) (s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ (u.slice σ).pullbackIntegral θ)
      (∫ t in (0 : ℝ)..1, (mextDerivₗ I 1 θ).eval₂ (u (s, t)) (u.ds (s, t)) (u.dt (s, t))) s := by
  let β : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 := SmoothForm.mpullback u.toFun u.smooth_model θ
  let Q : ℝ → ℝ → ℝ := fun σ t ↦ β.1 (σ, t) ![(0, 1)]
  let P : ℝ → ℝ → ℝ := fun σ t ↦ β.1 (σ, t) ![(1, 0)]
  have hβ_cd := contDiff_mpullback_cylinder u θ
  dsimp only at hβ_cd
  have hQ_smooth : ContDiff ℝ ∞ Q.uncurry :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (![(0, 1)] : Fin 1 → ℝ × ℝ)).contDiff.comp hβ_cd
  have hP_smooth : ContDiff ℝ ∞ P.uncurry :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (![(1, 0)] : Fin 1 → ℝ × ℝ)).contDiff.comp hβ_cd
  have hslice_eq : ∀ σ : ℝ, (u.slice σ).pullbackIntegral θ = ∫ t in (0 : ℝ)..1, Q σ t := by
    intro σ
    simp only [SmoothLoop.pullbackIntegral, SmoothCylinder.slice_dt, Q, β,
      SmoothForm.coe_mpullback, mpullback_apply, SmoothCylinder.dt]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    ext i
    fin_cases i
    exact (u.mfderiv_model_eq (σ, t) (0, 1)).symm
  have hQ_c1 : ContDiff ℝ 1 Q.uncurry :=
    hQ_smooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hP_slice : ContDiff ℝ ∞ (fun τ : ℝ ↦ P s τ) :=
    hP_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hP_c1 : ContDiff ℝ 1 (fun τ : ℝ ↦ P s τ) :=
    hP_slice.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have h1_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun σ ↦ Q σ t) s 1) volume 0 1 := by
    have hcont : Continuous (fun t ↦ fderiv ℝ (fun σ ↦ Q σ t) s 1) := by
      have hfd := (contDiff_one_iff_fderiv.mp hQ_c1).2
      have hlin : Continuous (fun t : ℝ ↦
          (fderiv ℝ Q.uncurry (s, t)) ((1 : ℝ), (0 : ℝ))) :=
        hfd.comp (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const
      refine hlin.congr fun t ↦ ?_
      have hcomp : (fun σ ↦ Q σ t) = Q.uncurry ∘ (fun σ ↦ (σ, t)) := rfl
      have hd1 : DifferentiableAt ℝ Q.uncurry (s, t) :=
        hQ_smooth.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
      have hd2 : HasFDerivAt (fun σ : ℝ ↦ (σ, t))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
        (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
      rw [hcomp, fderiv_comp s hd1 hd2.differentiableAt, hd2.fderiv]
      simp
    exact hcont.intervalIntegrable 0 1
  have h2_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun τ ↦ P s τ) t 1) volume 0 1 := by
    have hcont : Continuous (fun t ↦ fderiv ℝ (fun τ ↦ P s τ) t 1) :=
      ((contDiff_one_iff_fderiv.mp hP_c1).2.clm_apply continuous_const)
    exact hcont.intervalIntegrable 0 1
  have hdiff_int : HasDerivAt (fun σ : ℝ ↦ ∫ t in (0 : ℝ)..1, Q σ t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun σ ↦ Q σ t) s 1) s := by
    have hf := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (x₀ := s) (u := univ) univ_mem (a := 0) (b := 1) hQ_c1.contDiffOn
    have h1_clm : IntervalIntegrable (fun t ↦ fderiv ℝ (fun σ ↦ Q σ t) s) volume 0 1 := by
      have hcont : Continuous (fun t ↦ fderiv ℝ (fun σ ↦ Q σ t) s) := by
        have hfd := (contDiff_one_iff_fderiv.mp hQ_c1).2
        have hlin : Continuous (fun t : ℝ ↦
            (fderiv ℝ Q.uncurry (s, t)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
          (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).continuous₂.comp₂
            (hfd.comp (continuous_const.prodMk continuous_id)) continuous_const
        refine hlin.congr fun t ↦ ?_
        have hcomp : (fun σ ↦ Q σ t) = Q.uncurry ∘ (fun σ ↦ (σ, t)) := rfl
        have hd1 : DifferentiableAt ℝ Q.uncurry (s, t) :=
          hQ_smooth.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
        have hd2 : HasFDerivAt (fun σ : ℝ ↦ (σ, t))
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
          (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
        rw [hcomp, fderiv_comp s hd1 hd2.differentiableAt, hd2.fderiv]
      exact hcont.intervalIntegrable 0 1
    have happ : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun σ ↦ Q σ t) s) (1 : ℝ) =
        ∫ t in (0 : ℝ)..1, fderiv ℝ (fun σ ↦ Q σ t) s (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact ContinuousLinearMap.integral_apply
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1_clm) (1 : ℝ)
    rw [← happ]
    exact hf.hasDerivAt
  have hpointwise : ∀ t : ℝ,
      fderiv ℝ (fun σ ↦ Q σ t) s 1 - fderiv ℝ (fun τ ↦ P s τ) t 1 =
        (mextDerivₗ I 1 θ).eval₂ (u (s, t)) (u.ds (s, t)) (u.dt (s, t)) := by
    intro t
    have hnat := SmoothForm.mextDerivₗ_mpullback u.toFun u.smooth_model 1 θ
    have heval : (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 β).val (s, t) ![(1, 0), (0, 1)] =
        (SmoothForm.mpullback u.toFun u.smooth_model (mextDerivₗ I 1 θ)).val (s, t)
          ![(1, 0), (0, 1)] := by
      rw [hnat]
    let βFun : (ℝ × ℝ) → ((ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) := fun y ↦ β.1 y
    have hβ_diff : DifferentiableAt ℝ βFun (s, t) :=
      (hβ_cd.contDiffAt (x := (s, t))).differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    have hmext : (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 β).val (s, t) ![(1, 0), (0, 1)] =
        extDeriv βFun (s, t) ![(1, 0), (0, 1)] := by
      rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv]
      rfl
    rw [hmext, extDeriv_apply_pair_of_differentiableAt hβ_diff ((1 : ℝ), (0 : ℝ))
      ((0 : ℝ), (1 : ℝ))] at heval
    have h1 : fderiv ℝ (fun y : ℝ × ℝ ↦ β.1 y ![(0, 1)]) (s, t) (1, 0) =
        fderiv ℝ (fun σ ↦ Q σ t) s 1 := by
      have hcomp : (fun σ ↦ Q σ t) = (fun y : ℝ × ℝ ↦ β.1 y ![(0, 1)]) ∘ (fun σ ↦ (σ, t)) := rfl
      have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ β.1 y ![(0, 1)]) (s, t) :=
        hQ_smooth.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
      have hd2 : HasFDerivAt (fun σ : ℝ ↦ (σ, t))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
        (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
      rw [hcomp, fderiv_comp s hd1 hd2.differentiableAt, hd2.fderiv]
      simp
    have h2 : fderiv ℝ (fun y : ℝ × ℝ ↦ β.1 y ![(1, 0)]) (s, t) (0, 1) =
        fderiv ℝ (fun τ ↦ P s τ) t 1 := by
      have hcomp : (fun τ ↦ P s τ) = (fun y : ℝ × ℝ ↦ β.1 y ![(1, 0)]) ∘ (fun τ ↦ (s, τ)) := rfl
      have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ β.1 y ![(1, 0)]) (s, t) :=
        hP_smooth.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
      have hd2 : HasFDerivAt (fun τ : ℝ ↦ (s, τ))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
        (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)
      rw [hcomp, fderiv_comp t hd1 hd2.differentiableAt, hd2.fderiv]
      simp
    rw [← h1, ← h2]
    have heval2 :
        (fderiv ℝ (fun y : ℝ × ℝ ↦ (β.1 y : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) ![(0, 1)]) (s, t)) (1, 0) -
        (fderiv ℝ (fun y : ℝ × ℝ ↦ (β.1 y : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) ![(1, 0)]) (s, t)) (0, 1) =
        (SmoothForm.mpullback u.toFun u.smooth_model (mextDerivₗ I 1 θ)).val (s, t)
          ![(1, 0), (0, 1)] := by
      convert heval using 2 <;>
        { congr 2; ext y; congr 1; ext i; fin_cases i; rfl }
    refine heval2.trans ?_
    simp only [SmoothForm.coe_mpullback, mpullback_apply,
      SmoothBundleForm.eval₂_apply, SmoothCylinder.ds, SmoothCylinder.dt]
    congr 1
    ext i
    fin_cases i
    · exact u.mfderiv_model_eq (s, t) (1, 0)
    · exact u.mfderiv_model_eq (s, t) (0, 1)
  have hP_ftc : ∫ t in (0 : ℝ)..1, fderiv ℝ (fun τ ↦ P s τ) t 1 = 0 := by
    have hP_diff : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ ↦ P s τ)
        (fderiv ℝ (fun τ ↦ P s τ) t 1) t := fun t _ ↦
      (hP_slice.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt.hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_diff h2_int]
    have hP10 : P s 1 = P s 0 := by
      have hp_eq : u (s, 1) = u (s, 0) := by
        rw [← zero_add (1 : ℝ)]
        exact u.periodic s 0
      have hd0 : u.ds (s, 1) = u.ds (s, 0) := by
        rw [← zero_add (1 : ℝ)]
        exact u.ds_periodic s 0
      have h1 : P s 1 = θ.1 (u (s, 1)) ![u.ds (s, 1)] := by
        simp only [P, β, SmoothForm.coe_mpullback, mpullback_apply, SmoothCylinder.ds]
        congr 1; ext i; fin_cases i
        exact u.mfderiv_model_eq (s, 1) (1, 0)
      have h0 : P s 0 = θ.1 (u (s, 0)) ![u.ds (s, 0)] := by
        simp only [P, β, SmoothForm.coe_mpullback, mpullback_apply, SmoothCylinder.ds]
        congr 1; ext i; fin_cases i
        exact u.mfderiv_model_eq (s, 0) (1, 0)
      rw [h1, h0]
      exact congrArg₂ (fun p v ↦ θ.1 p ![v]) hp_eq hd0
    linarith
  have hint_eq : ∫ t in (0 : ℝ)..1, fderiv ℝ (fun σ ↦ Q σ t) s 1 =
      ∫ t in (0 : ℝ)..1, (mextDerivₗ I 1 θ).eval₂ (u (s, t)) (u.ds (s, t)) (u.dt (s, t)) := by
    have hsub := intervalIntegral.integral_sub h1_int h2_int
    simp_rw [hpointwise] at hsub
    linarith
  rw [funext hslice_eq, ← hint_eq]
  exact hdiff_int

end LoopsAndCylinders

/-! ### Gradient flow equations and moduli spaces `ℳ₁` and `ℳ₂` (Section 1) -/

section GradientFlowEquations

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The **Rabinowitz action functional** on the symplectization `ℝ × M`:
`𝒜^H(u, τ) = -∫_{S¹} u^* λ + τ ∫₀¹ H(u(t)) dt`, where `λ = e^r α`. -/
def rabinowitzAction (α : SmoothForm I M ℝ 1)
    (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ) : ℝ :=
  -u.pullbackIntegral α.symplectization + τ * u.meanValue symplectizationHam

theorem rabinowitzAction_def (α : SmoothForm I M ℝ 1)
    (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ) :
    rabinowitzAction I α u τ =
      -u.pullbackIntegral α.symplectization + τ * u.meanValue symplectizationHam := by rfl

variable (I) in
/-- Solution predicate for the **Rabinowitz gradient flow equation** `(3)`:
* `∂_s u(s, t) + J_t(u(s, t))(∂_t u(s, t) - τ(s) X_H(u(s, t))) = 0`,
* `∂_s τ(s) + ∫₀¹ H(u(s, t)) dt = 0`. -/
structure IsRabinowitzFlowSol (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ → ℝ) : Prop where
  /-- Smoothness `τ ∈ C^∞(ℝ, ℝ)`. -/
  smooth_tau : ContDiff ℝ ∞ τ
  /-- Cylinder flow equation `∂_s u + J_t(u)(∂_t u - τ(s) X_H(u)) = 0`. -/
  pde : ∀ s t : ℝ, u.ds (s, t) +
    J t (u (s, t)) (u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))) = 0
  /-- Multiplier flow equation `∂_s τ(s) + ∫₀¹ H(u(s, t)) dt = 0`. -/
  mean_eq : ∀ s : ℝ, deriv τ s + (u.slice s).meanValue symplectizationHam = 0

variable (I) in
/-- Slice geometric energy density `s ↦ ∫₀¹ ω(∂_s u(s, t), J_t(u(s, t)) ∂_s u(s, t)) dt`. -/
def symplectizationSliceEnergy (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (symplectizationOmega I α).eval₂ (u (s, t)) (u.ds (s, t)) (J t (u (s, t)) (u.ds (s, t)))

theorem symplectizationSliceEnergy_def (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) :
    symplectizationSliceEnergy I α J u s =
      ∫ t in (0 : ℝ)..1,
        (symplectizationOmega I α).eval₂ (u (s, t)) (u.ds (s, t))
          (J t (u (s, t)) (u.ds (s, t))) := by rfl

variable (I) in
/-- Finite-energy predicate `E(u, τ) < ∞` for a Rabinowitz gradient flow trajectory. -/
structure HasFiniteRabinowitzEnergy (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ → ℝ) : Prop where
  /-- Integrability of the slice geometric energy. -/
  integrable_slice : Integrable (symplectizationSliceEnergy I α J u) volume
  /-- Integrability of `(∂_s τ)²`. -/
  integrable_deriv_tau_sq : Integrable (fun s : ℝ ↦ (deriv τ s) ^ 2) volume

variable (I) in
/-- Total energy `E(u, τ) = ∫_{-∞}^∞ ∫₀¹ ω(∂_s u, J_t ∂_s u) dt ds + ∫_{-∞}^∞ (∂_s τ)² ds`. -/
def rabinowitzEnergy (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ → ℝ) : ℝ :=
  (∫ s : ℝ, symplectizationSliceEnergy I α J u s) + ∫ s : ℝ, (deriv τ s) ^ 2

variable (I) in
/-- **Moduli space `ℳ₁`** of finite-energy gradient flow lines `(u, τ)` of equation `(3)`. -/
@[ext]
structure ModuliSpace1 (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)) where
  /-- Cylinder component `u ∈ C^∞(ℝ × S¹, ℝ × M)`. -/
  u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)
  /-- Lagrange multiplier trajectory `τ ∈ C^∞(ℝ, ℝ)`. -/
  τ : ℝ → ℝ
  /-- Solution of equation `(3)`. -/
  isSol : IsRabinowitzFlowSol I α J u τ
  /-- Finite energy `E(u, τ) < ∞`. -/
  finiteEnergy : HasFiniteRabinowitzEnergy I α J u τ

variable (I) in
/-- Solution predicate for the **constrained area gradient flow equation** `(4)`:
* `∂_s v(s, t) + J_t(v(s, t))(∂_t v(s, t) - τ(s) X_H(v(s, t))) = 0`,
* `∫₀¹ H(v(s, t)) dt = 0`. -/
structure IsConstrainedAreaFlowSol (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ → ℝ) : Prop where
  /-- Smoothness `τ ∈ C^∞(ℝ, ℝ)`. -/
  smooth_tau : ContDiff ℝ ∞ τ
  /-- Cylinder flow equation `∂_s v + J_t(v)(∂_t v - τ(s) X_H(v)) = 0`. -/
  pde : ∀ s t : ℝ, v.ds (s, t) +
    J t (v (s, t)) (v.dt (s, t) - τ s • symplectizationHamField I α (v (s, t))) = 0
  /-- Zero-mean-Hamiltonian constraint `∫₀¹ H(v(s, t)) dt = 0`. -/
  mean_zero : ∀ s : ℝ, (v.slice s).meanValue symplectizationHam = 0

variable (I) in
/-- Finite-energy predicate `E(v) < ∞` for a constrained area gradient flow trajectory. -/
structure HasFiniteConstrainedAreaEnergy (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) : Prop where
  /-- Integrability of the slice geometric energy. -/
  integrable_slice : Integrable (symplectizationSliceEnergy I α J v) volume

variable (I) in
/-- Energy `E(v) = ∫_{-∞}^∞ ∫₀¹ ω(∂_s v(s, t), J_t(v(s, t)) ∂_s v(s, t)) dt ds` of a solution of
equation `(4)`. -/
def constrainedAreaEnergy (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) : ℝ :=
  ∫ s : ℝ, symplectizationSliceEnergy I α J v s

theorem constrainedAreaEnergy_def (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M))
    (v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    constrainedAreaEnergy I α J v = ∫ s : ℝ, symplectizationSliceEnergy I α J v s := by rfl

variable (I) in
/-- **Moduli space `ℳ₂`** of finite-energy solutions `(v, τ)` of the constrained area gradient flow
equation `(4)` (note the source's typographical slip `J_t(u(s, t))` in equation `(4)`
is corrected to `J_t(v(s, t))`; see `README.md#formalization-notes`). -/
@[ext]
structure ModuliSpace2 (α : SmoothForm I M ℝ 1)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)) where
  /-- Cylinder component `v ∈ C^∞(ℝ × S¹, ℝ × M)`. -/
  v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)
  /-- Lagrange multiplier `τ ∈ C^∞(ℝ, ℝ)` (uniquely determined by `v` via `Lemma 5`). -/
  τ : ℝ → ℝ
  /-- Solution of equation `(4)`. -/
  isSol : IsConstrainedAreaFlowSol I α J v τ
  /-- Finite energy `E(v) < ∞`. -/
  finiteEnergy : HasFiniteConstrainedAreaEnergy I α J v

end GradientFlowEquations

/-! ### Radial shifts of cylinders -/

section CylinderShifts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- Time-dependent radial shift `(c_* u)(s, t) = (c(s) + r_u(s, t), x_u(s, t))` of a cylinder `u`
by a smooth function `c : ℝ → ℝ`. -/
def rShiftCylinder (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M) where
  toFun p := rShift (c p.1) (u p)
  smooth := by
    have hc_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ c p.1) :=
      hc.contMDiff.comp contMDiff_fst
    have h1 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ c p.1 + (u p).1) :=
      hc_md.add (contMDiff_fst.comp u.smooth)
    have h2 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ (fun p : ℝ × ℝ ↦ (u p).2) :=
      contMDiff_snd.comp u.smooth
    simpa only [rShift_apply] using h1.prodMk h2
  periodic s t := by
    simp only [rShift_apply, u.periodic s t]

@[simp]
theorem rShiftCylinder_apply (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (p : ℝ × ℝ) :
    rShiftCylinder I c hc u p = rShift (c p.1) (u p) := by rfl

/-- Partial derivative `∂_t (c_* u)(s, t) = d(c(s)_*) (∂_t u(s, t))` along the circle `S¹`. -/
theorem dt_rShiftCylinder (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s t : ℝ) :
    (rShiftCylinder I c hc u).dt (s, t) = rShiftTangent I (c s) (u (s, t)) (u.dt (s, t)) := by
  have hslice : ((rShiftCylinder I c hc u).slice s).toFun = rShift (c s) ∘ (u.slice s).toFun := rfl
  have h1 := SmoothCylinder.slice_dt (rShiftCylinder I c hc u) s t
  have h2 := SmoothCylinder.slice_dt u s t
  rw [← h1, ← h2, SmoothLoop.dt, SmoothLoop.dt, hslice,
    mfderiv_comp t ((contMDiff_rShift (I := I) (c s)).mdifferentiableAt (x := u (s, t))
      (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      ((u.slice s).smooth.mdifferentiableAt (x := t) (by norm_num : (∞ : ℕ∞ω) ≠ 0))]
  exact mfderiv_rShift_apply (c s) (u (s, t)) _

private lemma ds_eq_mfderiv_slice (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s t : ℝ) :
    u.ds (s, t) = mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (fun σ : ℝ ↦ u (σ, t)) s (1 : ℝ) := by
  have hcomp : (fun σ : ℝ ↦ u (σ, t)) = u.toFun ∘ fun σ : ℝ ↦ (σ, t) := rfl
  have hm : mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (u.toFun ∘ fun σ : ℝ ↦ (σ, t)) s (1 : ℝ) =
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) u.toFun (s, t)
        (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun σ : ℝ ↦ (σ, t)) s (1 : ℝ)) := by
    rw [mfderiv_comp (f := fun σ : ℝ ↦ (σ, t)) s
      (u.smooth.mdifferentiableAt (x := (s, t)) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (x := s)
        (by norm_num : (∞ : ℕ∞ω) ≠ 0))]
    rfl
  have hmf : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun σ : ℝ ↦ (σ, t)) s
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ)) s).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) t s)
  rw [hcomp, hm, hmf.mfderiv]
  exact (congrArg (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) u.toFun (s, t))
    (Prod.ext rfl rfl)).symm

/-- Partial derivative `∂_s (c_* u)(s, t) = d(c(s)_*) (∂_s u(s, t)) + c'(s) ∂_r` along `ℝ`. -/
theorem ds_rShiftCylinder (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s t : ℝ) :
    (rShiftCylinder I c hc u).ds (s, t) =
      rShiftTangent I (c s) (u (s, t)) (u.ds (s, t)) +
        deriv c s • liouvilleTangent I (rShift (c s) (u (s, t))) := by
  let Φ : ℝ × (ℝ × M) → ℝ × M := fun q ↦ rShift (c q.1) q.2
  have hΦ_smooth : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) ∞ Φ := by
    have hc_md : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) ∞ (fun q : ℝ × (ℝ × M) ↦ c q.1) :=
      hc.contMDiff.comp contMDiff_fst
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) ∞
        (fun q : ℝ × (ℝ × M) ↦ c q.1 + q.2.1) :=
      hc_md.add (contMDiff_fst.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) I ∞ (fun q : ℝ × (ℝ × M) ↦ q.2.2) :=
      contMDiff_snd.comp contMDiff_snd
    simpa only [Φ, rShift_apply] using h1.prodMk h2
  let γ : ℝ → ℝ × (ℝ × M) := fun σ ↦ (σ, u (σ, t))
  have hγ_smooth : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ γ :=
    contMDiff_id.prodMk (u.smooth.comp (contMDiff_id.prodMk contMDiff_const))
  have hcomp : (fun σ : ℝ ↦ (rShiftCylinder I c hc u) (σ, t)) = Φ ∘ γ :=
    funext fun σ ↦ rfl
  have hγ_mf : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) γ s
      ((ContinuousLinearMap.id ℝ ℝ).prod (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (fun σ : ℝ ↦ u (σ, t)) s)) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ)) s).prodMk
      ((u.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (x := s)
        (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  let d₁ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (s, u (s, t)) :=
    ((ContinuousLinearMap.id ℝ ℝ).prod
      (0 : ℝ →L[ℝ] TangentSpace (𝓘(ℝ).prod I) (u (s, t)))) (1 : ℝ)
  let d₂ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (s, u (s, t)) :=
    ((0 : TangentSpace (𝓘(ℝ).prod I) (u (s, t)) →L[ℝ] TangentSpace 𝓘(ℝ) s).prod
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓘(ℝ).prod I) (u (s, t))))) (u.ds (s, t))
  have hchain : (rShiftCylinder I c hc u).ds (s, t) =
      mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) Φ (s, u (s, t)) (d₂ + d₁) := by
    rw [ds_eq_mfderiv_slice, hcomp,
      mfderiv_comp (f := γ) s
        (hΦ_smooth.mdifferentiableAt (x := (s, u (s, t))) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
        (hγ_smooth.mdifferentiableAt (x := s) (by norm_num : (∞ : ℕ∞ω) ≠ 0)),
      hγ_mf.mfderiv]
    change mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) Φ (s, u (s, t)) _ = _
    congr 1
    apply (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (s, u (s, t))).injective
    rw [map_add, Manifold.tangentSpaceProdEquiv_apply,
      Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
    refine Prod.ext ?_ ?_
    · exact (zero_add _).symm
    · change ((mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (fun σ : ℝ ↦ u (σ, t)) s) (1 : ℝ)) = u.ds (s, t) + 0
      rw [← ds_eq_mfderiv_slice, add_zero]
  rw [hchain, map_add]
  congr 1
  · have hcomp2 : rShift (c s) = Φ ∘ fun q : ℝ × M ↦ (s, q) := rfl
    have hmf2 : HasMFDerivAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (fun q : ℝ × M ↦ (s, q))
        (u (s, t))
        ((0 : TangentSpace (𝓘(ℝ).prod I) (u (s, t)) →L[ℝ] TangentSpace 𝓘(ℝ) s).prod
          (ContinuousLinearMap.id ℝ (TangentSpace (𝓘(ℝ).prod I) (u (s, t))))) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ).prod I) (I' := 𝓘(ℝ)) s (u (s, t))).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ).prod I) (u (s, t)))
    have h1 := mfderiv_comp (f := fun q : ℝ × M ↦ (s, q)) (u (s, t))
      (hΦ_smooth.mdifferentiableAt (x := (s, u (s, t))) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (x := u (s, t))
        (by norm_num : (∞ : ℕ∞ω) ≠ 0))
    have h1_app : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (rShift (c s)) (u (s, t)) (u.ds (s, t)) =
        mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) Φ (s, u (s, t)) d₂ := by
      have happ := congrFun (congrArg DFunLike.coe h1) (u.ds (s, t))
      rw [← hcomp2, hmf2.mfderiv] at happ
      exact happ
    rw [← h1_app, mfderiv_rShift_apply]
  · let ψ : ℝ → ℝ × M := fun σ ↦ rShift (c σ) (u (s, t))
    have hcomp3 : ψ = Φ ∘ fun σ : ℝ ↦ (σ, u (s, t)) := rfl
    have hmf3 : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (fun σ : ℝ ↦ (σ, u (s, t))) s
        ((ContinuousLinearMap.id ℝ ℝ).prod
          (0 : ℝ →L[ℝ] TangentSpace (𝓘(ℝ).prod I) (u (s, t)))) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ)) s).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod I) (u (s, t)) s)
    have h3 := mfderiv_comp (f := fun σ : ℝ ↦ (σ, u (s, t))) s
      (hΦ_smooth.mdifferentiableAt (x := (s, u (s, t))) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (x := s)
        (by norm_num : (∞ : ℕ∞ω) ≠ 0))
    have h3_app : mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) ψ s (1 : ℝ) =
        mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) Φ (s, u (s, t)) d₁ := by
      have happ := congrFun (congrArg DFunLike.coe h3) (1 : ℝ)
      rw [← hcomp3, hmf3.mfderiv] at happ
      exact happ
    rw [← h3_app]
    have hψ_comp : ψ = (fun r : ℝ ↦ (r, (u (s, t)).2)) ∘ fun σ : ℝ ↦ c σ + (u (s, t)).1 :=
      funext fun σ ↦ by simp only [ψ, rShift_apply, Function.comp_apply]
    have hline_mf : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, (u (s, t)).2))
        (c s + (u (s, t)).1) ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] _)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ)) (c s + (u (s, t)).1)).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) (u (s, t)).2 (c s + (u (s, t)).1))
    have hscal_der : HasDerivAt (fun σ : ℝ ↦ c σ + (u (s, t)).1) (deriv c s) s :=
      ((hc.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt).add_const _
    rw [hψ_comp,
      mfderiv_comp (f := fun σ : ℝ ↦ c σ + (u (s, t)).1) s
        hline_mf.mdifferentiableAt hscal_der.hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
      hline_mf.mfderiv, hscal_der.hasFDerivAt.hasMFDerivAt.mfderiv]
    have hpt : (c s + (u (s, t)).1, (u (s, t)).2) = rShift (c s) (u (s, t)) :=
      (rShift_apply (c s) (u (s, t))).symm
    rw [← hpt]
    apply (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I)
      (c s + (u (s, t)).1, (u (s, t)).2)).injective
    change (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I)
        (c s + (u (s, t)).1, (u (s, t)).2))
        (((ContinuousLinearMap.id ℝ ℝ).prod 0)
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c s)) (1 : ℝ))) =
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I)
        (c s + (u (s, t)).1, (u (s, t)).2))
        (deriv c s • liouvilleTangent I (c s + (u (s, t)).1, (u (s, t)).2))
    have happ := Manifold.tangentSpaceProdEquiv_apply (I := 𝓘(ℝ)) (J := I)
      (c s + (u (s, t)).1, (u (s, t)).2)
      (((ContinuousLinearMap.id ℝ ℝ).prod 0)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c s)) (1 : ℝ)))
    rw [map_smul, tangentSpaceProdEquiv_liouvilleTangent, happ]
    exact Prod.ext
      (by
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
          NormedSpace.fromTangentSpace_symm_apply]
        exact (mul_one _).symm)
      (by simp only [ContinuousLinearMap.prod_apply, zero_apply, Prod.smul_mk, smul_zero]; rfl)

end CylinderShifts

attribute [nolint defsWithUnderscore]
  SmoothLoop.toFun
  SmoothLoop.dt
  SmoothLoop.pullbackIntegral
  SmoothLoop.meanValue
  SmoothCylinder.toFun
  SmoothCylinder.ds
  SmoothCylinder.dt
  SmoothCylinder.slice
  rabinowitzAction
  symplectizationSliceEnergy
  rabinowitzEnergy
  ModuliSpace1.u
  ModuliSpace1.τ
  constrainedAreaEnergy
  ModuliSpace2.v
  ModuliSpace2.τ
  rShiftCylinder

end Papers.arxiv_2202_00281
