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

public import Papers.arxiv_2202_00281.PsiMap

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lagrange Multiplier Area Formula and Construction of the Inverse Map `Φ : ℳ₂ → ℳ₁`

Formalizes Section 4 of Urs Frauenfelder, *"The Gradient flow equation of Rabinowitz action
functional in a symplectization"* (`arXiv:2202.00281`, lines 494–567):

1. **Lagrange multiplier formula (`Lemma 4.1`, )**:
   `lagrangeMultiplier_eq_area` proving `τ(s) = ∫₀¹ v_s^* λ` for every solution `(v, τ)` of
   .
2. **Area slope `b_v(s) = ∂_s ∫₀¹ v_s^* λ` and `L¹`-energy identity**:
   `areaSlope`, `areaSlope_eq_sliceEnergy`, `areaSlope_nonneg`, `contDiff_areaSlope`,
   `integrable_areaSlope`, and `integral_areaSlope_eq_energy` (`‖b_v‖_{L¹} = E(v)`).
3. **Kazdan–Warner radial shift `ρ_v` and construction of `Φ : ℳ₂ → ℳ₁`**:
   `phiRadius`, `phiCylinder` `u_v = (-ρ_v)_* v`, `phiMultiplier` `∫₀¹ v_s^* λ + ∂_s ρ_v`,
   `isRabinowitzFlowSol_phiMap`, `sliceEnergy_phiCylinder`,
   `hasFiniteRabinowitzEnergy_phiMap`, and `phiMap`.

## Main declarations

* `Papers.arxiv_2202_00281.lagrangeMultiplier_eq_area`
* `Papers.arxiv_2202_00281.areaSlope`, `Papers.arxiv_2202_00281.areaSlope_eq_sliceEnergy`,
  `Papers.arxiv_2202_00281.areaSlope_nonneg`, `Papers.arxiv_2202_00281.contDiff_areaSlope`,
  `Papers.arxiv_2202_00281.integrable_areaSlope`,
  `Papers.arxiv_2202_00281.integral_areaSlope_eq_energy`
* `Papers.arxiv_2202_00281.phiRadius`, `Papers.arxiv_2202_00281.phiCylinder`,
  `Papers.arxiv_2202_00281.phiMultiplier`, `Papers.arxiv_2202_00281.phiMap`

## Source correspondence

* Section 4 (`arXiv:2202.00281`, lines 494–567, `Lemma 4.1` , ):
  `lagrangeMultiplier_eq_area`, `areaSlope`, `integral_areaSlope_eq_energy`, `phiMap`.

## Formalization Notes

* Section 3 (lines 306–307, 354–355) asserts smoothness and `b_v ∈ L¹(ℝ)` imply `b_v ∈ L²(ℝ)`.
  On unbounded `ℝ`, `phiRadius` and `phiMap` take `hb2 : MemLp (areaSlope I α v.v) 2 volume`
  explicitly; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Manifold MeasureTheory RealLineElliptic Set TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Manifold NNReal Topology

namespace Papers.arxiv_2202_00281

local instance instFactOneLeTwoPhi : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma contDiff_cylinder_fst' (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (u p).1) := by
  have h1 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ (u p).1) :=
    contMDiff_fst.comp u.smooth
  rw [contDiff_iff_contDiffAt]
  intro p
  have h := (contMDiffAt_iff.mp (h1 p)).2
  have hr : Set.range (𝓘(ℝ).prod 𝓘(ℝ)) = univ := by ext x; simp
  rw [hr, contDiffWithinAt_univ] at h
  exact h

private lemma hasDerivAt_parametric_intervalIntegral_zero_one' {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ ∫ t in (0 : ℝ)..1, f (σ, t))
      (∫ t in (0 : ℝ)..1, deriv (fun σ : ℝ ↦ f (σ, t)) s) s := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hfd := (contDiff_one_iff_fderiv.mp hf1).2
  have hf1' : ContDiffOn ℝ 1 (Function.uncurry fun σ t ↦ f (σ, t)) (univ ×ˢ [[(0 : ℝ), 1]]) :=
    hf1.contDiffOn
  have hf_int := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := s) (u := univ) univ_mem (a := 0) (b := 1) hf1'
  have h1_clm : IntervalIntegrable (fun t ↦ fderiv ℝ (fun σ ↦ f (σ, t)) s) volume 0 1 := by
    have hcont : Continuous (fun t ↦ fderiv ℝ (fun σ ↦ f (σ, t)) s) := by
      have hlin : Continuous (fun t : ℝ ↦
          (fderiv ℝ f (s, t)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
        (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).continuous₂.comp₂
          (hfd.comp (continuous_const.prodMk continuous_id)) continuous_const
      refine hlin.congr fun t ↦ ?_
      have hcomp : (fun σ ↦ f (σ, t)) = f ∘ (fun σ ↦ (σ, t)) := rfl
      have hd1 : DifferentiableAt ℝ f (s, t) :=
        hf.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
      have hd2 : HasFDerivAt (fun σ : ℝ ↦ (σ, t))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
        (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
      rw [hcomp, fderiv_comp s hd1 hd2.differentiableAt, hd2.fderiv]
    exact hcont.intervalIntegrable 0 1
  have happ : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun σ ↦ f (σ, t)) s) (1 : ℝ) =
      ∫ t in (0 : ℝ)..1, deriv (fun σ ↦ f (σ, t)) s := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact ContinuousLinearMap.integral_apply
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1_clm) (1 : ℝ)
  rw [← happ]
  exact hf_int.hasDerivAt

private lemma ds_eq_mfderiv_slice'' (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s t : ℝ) :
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
  rw [u.ds_def, hcomp, hm, hmf.mfderiv]
  exact congrArg (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) u.toFun (s, t))
    (Prod.ext rfl rfl)

private lemma hasDerivAt_symplectizationHam_slice'
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s t : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ symplectizationHam (u (σ, t)))
      (mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (u (s, t)) (u.ds (s, t))) s := by
  let γ : ℝ → ℝ × M := fun σ ↦ u (σ, t)
  have hγ_smooth : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ γ :=
    u.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ_md : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) γ s :=
    hγ_smooth.mdifferentiableAt (x := s) (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hH_md : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) (symplectizationHam (M := M)) (γ s) :=
    contMDiff_symplectizationHam.mdifferentiableAt (x := γ s) (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hcomp_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (symplectizationHam (M := M) ∘ γ) s :=
    hH_md.comp s hγ_md
  have hcomp : HasDerivAt (symplectizationHam (M := M) ∘ γ)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (symplectizationHam (M := M) ∘ γ) s (1 : ℝ)) s := by
    rw [mfderiv_eq_fderiv]
    exact hcomp_md.differentiableAt.hasFDerivAt.hasDerivAt
  rw [mfderiv_comp s hH_md hγ_md] at hcomp
  change HasDerivAt (symplectizationHam (M := M) ∘ γ)
    ((mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (symplectizationHam (M := M)) (u (s, t)))
      ((mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) γ s) (1 : ℝ))) s at hcomp
  have hval : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (symplectizationHam (M := M)) (u (s, t)))
      ((mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) γ s) (1 : ℝ)) =
      mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (u (s, t)) (u.ds (s, t)) := by
    rw [← ds_eq_mfderiv_slice'' u s t]
    rfl
  rwa [hval] at hcomp

private lemma integral_eval₂_symplectizationHamField_eq_zero_of_meanZero [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)}
    (hmean : ∀ s : ℝ, (v.slice s).meanValue symplectizationHam = 0) (s : ℝ) :
    ∫ t in (0 : ℝ)..1,
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
        (symplectizationHamField I α (v (s, t))) = 0 := by
  have heq : (fun σ : ℝ ↦ (v.slice σ).meanValue symplectizationHam + 1) =
      fun σ : ℝ ↦ ∫ t in (0 : ℝ)..1, Real.exp (v (σ, t)).1 :=
    funext fun σ ↦ by
      rw [meanValue_symplectizationHam_add_one_eq]
      simp only [SmoothCylinder.slice_apply]
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (v p).1) :=
    Real.contDiff_exp.comp (contDiff_cylinder_fst' v)
  have hd := hasDerivAt_parametric_intervalIntegral_zero_one' hcd s
  rw [← heq] at hd
  have hconst : (fun σ : ℝ ↦ (v.slice σ).meanValue symplectizationHam + 1) =
      fun _ : ℝ ↦ (1 : ℝ) := funext fun σ ↦ by rw [hmean σ, zero_add]
  rw [hconst] at hd
  have h0 := (hasDerivAt_const s (1 : ℝ)).unique hd
  have hcongr : (∫ t in (0 : ℝ)..1, deriv (fun σ : ℝ ↦ Real.exp (v (σ, t)).1) s) =
      ∫ t in (0 : ℝ)..1,
        (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
          (symplectizationHamField I α (v (s, t))) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (v (σ, t)).1)
        (mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (v (s, t)) (v.ds (s, t))) s := by
      simpa only [symplectizationHam_def, sub_add_cancel] using
        (hasDerivAt_symplectizationHam_slice' v s t).add_const (1 : ℝ)
    rw [hd1.deriv, eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα]
  rw [← hcongr]
  exact h0.symm

end Helpers

/-! ### Lemma 4.1: Lagrange multiplier equals area -/

section AreaAndSlope

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Pairing `ω_p(w, ∂_r) = -λ_p(w)` on the symplectization `ℝ × M`. -/
theorem eval₂_symplectizationOmega_liouvilleTangent_right (α : SmoothForm I M ℝ 1)
    (p : ℝ × M) (w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationOmega I α).eval₂ p w (liouvilleTangent I p) =
      -α.symplectization.1 p ![w] := by
  rw [symplectizationOmega_def, SmoothForm.eval₂_mextDerivₗ_symplectization,
    SmoothForm.symplectization_apply, tangentSpaceProdEquiv_liouvilleTangent]
  dsimp only
  rw [ContinuousLinearEquiv.apply_symm_apply, one_mul]
  have h1 : α.1 p.2 (![(0 : TangentSpace I p.2)] : Fin 1 → TangentSpace I p.2) = 0 := by
    have hz : (![(0 : TangentSpace I p.2)] : Fin 1 → TangentSpace I p.2) = 0 := by
      ext i
      fin_cases i
      rfl
    rw [hz]
    exact (α.1 p.2).map_zero
  have h2 : (mextDerivₗ I 1 α).eval₂ p.2 (Manifold.tangentSpaceProdEquiv p w).2
      (0 : TangentSpace I p.2) = 0 := by
    rw [← SmoothForm.bilinFormAt_apply, map_zero]
  rw [h1, h2]
  ring

/-- **Lemma 4.1**: for every solution `(v, τ)` of the constrained area gradient
flow equation , the Lagrange multiplier equals the symplectic area
`τ(s) = ∫₀¹ v_s^* λ` for all `s ∈ ℝ`. -/
theorem lagrangeMultiplier_eq_area
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsConstrainedAreaFlowSol I α J v τ) (s : ℝ) :
    τ s = (v.slice s).pullbackIntegral α.symplectization := by
  have hzero := integral_eval₂_symplectizationHamField_eq_zero_of_meanZero hα hsol.mean_zero s
  have hpoint : ∀ t : ℝ,
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
        (symplectizationHamField I α (v (s, t))) =
      α.symplectization.1 ((v.slice s) t) ![(v.slice s).dt t] -
        τ s * Real.exp (v (s, t)).1 := by
    intro t
    have hpde := hsol.pde s t
    have hds : v.ds (s, t) =
        -(J t (v (s, t)) (v.dt (s, t))) +
          τ s • J t (v (s, t)) (symplectizationHamField I α (v (s, t))) := by
      change v.ds (s, t) + ((J t).toEndomorphism (v (s, t)))
        (v.dt (s, t) - τ s • symplectizationHamField I α (v (s, t))) = 0 at hpde
      rw [map_sub, map_smul] at hpde
      exact eq_of_sub_eq_zero (by rw [← hpde]; abel)
    rw [hds, ← SmoothForm.bilinFormAt_apply, map_add, LinearMap.add_apply, map_neg,
      LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply]
    have hterm1 : -((symplectizationOmega I α).eval₂ (v (s, t))
        (J t (v (s, t)) (v.dt (s, t))) (symplectizationHamField I α (v (s, t)))) =
        α.symplectization.1 ((v.slice s) t) ![(v.slice s).dt t] := by
      have hxh : symplectizationHamField I α (v (s, t)) =
          J t (v (s, t)) (liouvilleTangent I (v (s, t))) :=
        (hJ.map_liouville t (v (s, t))).symm
      rw [hxh, hJ.eval₂_symplectizationOmega_J_apply_J,
        eval₂_symplectizationOmega_liouvilleTangent_right, neg_neg, SmoothCylinder.slice_dt,
        SmoothCylinder.slice_apply]
    have hterm2 : τ s * (symplectizationOmega I α).eval₂ (v (s, t))
        (J t (v (s, t)) (symplectizationHamField I α (v (s, t))))
        (symplectizationHamField I α (v (s, t))) =
        -(τ s * Real.exp (v (s, t)).1) := by
      rw [hJ.map_reeb t (v (s, t)), ← SmoothForm.bilinFormAt_apply, map_neg, LinearMap.neg_apply,
        SmoothForm.bilinFormAt_apply,
        eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα,
        mvfderiv_symplectizationHam_apply, tangentSpaceProdEquiv_liouvilleTangent]
      dsimp only
      rw [ContinuousLinearEquiv.apply_symm_apply, mul_one]
      ring
    rw [hterm1, hterm2]
    ring
  have h1_cont : Continuous (fun t : ℝ ↦
      α.symplectization.1 ((v.slice s) t) ![(v.slice s).dt t]) := by
    let γ : SmoothForm 𝓘(ℝ) ℝ ℝ 1 :=
      SmoothForm.mpullback (v.slice s).toFun (v.slice s).smooth α.symplectization
    let f : ℝ → (ℝ [⋀^Fin 1]→L[ℝ] ℝ) := fun t ↦ γ.1 t
    have hγ_cd : ContDiff ℝ ∞ f := by
      rw [contDiff_iff_contDiffAt]
      intro t
      have h := RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt γ.1 (γ.contMDiff t)
      rw [𝓘(ℝ).range_eq_univ, contDiffWithinAt_univ] at h
      have hin : RoughForm.inChartAt (I := 𝓘(ℝ)) γ.1 t = f := by
        ext τ
        rw [RoughForm.inChartAt_apply]
        simp [mfderivWithin_univ, mfderiv_id]
        rfl
      rwa [hin] at h
    have happ : Continuous (fun t : ℝ ↦ f t ![(1 : ℝ)]) :=
      ((ContinuousAlternatingMap.apply ℝ ℝ ℝ (![(1 : ℝ)] : Fin 1 → ℝ)).contDiff.comp
        hγ_cd).continuous
    refine happ.congr fun t ↦ ?_
    simp only [f, γ, SmoothForm.coe_mpullback, SmoothLoop.dt_def]
    let w₁ : TangentSpace 𝓘(ℝ) t := (1 : ℝ)
    change mpullback 𝓘(ℝ) (𝓘(ℝ).prod I) (v.slice s).toFun α.symplectization.1 t ![w₁] = _
    rw [mpullback_apply]
    exact congrArg (α.symplectization.1 ((v.slice s) t)) (by ext i; fin_cases i; rfl)
  have h2_cont : Continuous (fun t : ℝ ↦ τ s * Real.exp (v (s, t)).1) := by
    have hfst : Continuous (fun t : ℝ ↦ Real.exp (v (s, t)).1) :=
      (Real.continuous_exp.comp (continuous_fst.comp (v.slice s).smooth.continuous)).congr
        fun t ↦ congrArg (fun p : ℝ × M ↦ Real.exp p.1) (SmoothCylinder.slice_apply v s t)
    exact continuous_const.mul hfst
  rw [intervalIntegral.integral_congr fun t _ ↦ hpoint t,
    intervalIntegral.integral_sub (h1_cont.intervalIntegrable 0 1) (h2_cont.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at hzero
  simp_rw [← SmoothCylinder.slice_apply v s] at hzero
  rw [← meanValue_symplectizationHam_add_one_eq (v.slice s),
    hsol.mean_zero s, zero_add, mul_one, ← SmoothLoop.pullbackIntegral_def] at hzero
  linarith

variable (I) in
/-- The area slope function `b_v(s) = ∂_s ∫₀¹ v_s^* λ` associated to a cylinder `v`. -/
def areaSlope (α : SmoothForm I M ℝ 1)
    (v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) : ℝ :=
  deriv (fun σ : ℝ ↦ (v.slice σ).pullbackIntegral α.symplectization) s

omit [FiniteDimensional ℝ E] in
/-- Stokes representation `b_v(s) = ∫₀¹ ω(∂_s v(s, t), ∂_t v(s, t)) dt`. -/
theorem areaSlope_eq_integral_omega (α : SmoothForm I M ℝ 1)
    (v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) :
    areaSlope I α v s =
      ∫ t in (0 : ℝ)..1,
        (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t)) (v.dt (s, t)) := by
  rw [symplectizationOmega_def]
  exact (hasDerivAt_loopPullbackIntegral v α.symplectization s).deriv

omit [FiniteDimensional ℝ E] in
/-- Smoothness `b_v ∈ C^∞(ℝ, ℝ)` of the area slope function. -/
theorem contDiff_areaSlope (α : SmoothForm I M ℝ 1)
    (v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    ContDiff ℝ ∞ (areaSlope I α v) := by
  have heq : areaSlope I α v = fun s : ℝ ↦
      ∫ t in (0 : ℝ)..1, (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t)) (v.dt (s, t)) :=
    funext fun s ↦ areaSlope_eq_integral_omega α v s
  rw [heq]
  exact (contDiff_eval₂_ds_dt v (symplectizationOmega I α)).parametric_intervalIntegral

/-- Along any solution `(v, τ)` of , `b_v(s) = ∫₀¹ ω(∂_s v, J_t ∂_s v) dt`. -/
theorem areaSlope_eq_sliceEnergy
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsConstrainedAreaFlowSol I α J v τ) (s : ℝ) :
    areaSlope I α v s = symplectizationSliceEnergy I α J v s := by
  rw [areaSlope_eq_integral_omega, symplectizationSliceEnergy_def]
  have hpoint : ∀ t : ℝ,
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t)) (v.dt (s, t)) =
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t)) (J t (v (s, t)) (v.ds (s, t))) +
        τ s * (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
          (symplectizationHamField I α (v (s, t))) := by
    intro t
    have hdt : v.dt (s, t) =
        J t (v (s, t)) (v.ds (s, t)) + τ s • symplectizationHamField I α (v (s, t)) := by
      have h1 := hJ.J_ds_eq_of_pde hsol.pde s t
      exact eq_of_sub_eq_zero (by rw [h1]; abel)
    rw [hdt, ← SmoothForm.bilinFormAt_apply, map_add, map_smul, smul_eq_mul,
      SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply]
  have h1_cont : Continuous (fun t : ℝ ↦
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t)) (J t (v (s, t)) (v.ds (s, t)))) :=
    (hJ.contDiff_sliceEnergy_integrand_of_pde hsol.smooth_tau hsol.pde).continuous.comp
      (continuous_const.prodMk continuous_id)
  have h2_cont : Continuous (fun t : ℝ ↦
      τ s * (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
        (symplectizationHamField I α (v (s, t)))) := by
    have hcd : ContDiff ℝ ∞ (fun w : ℝ × ℝ ↦ Real.exp (v w).1) :=
      Real.contDiff_exp.comp (contDiff_cylinder_fst' v)
    have hfd :=
      (contDiff_one_iff_fderiv.mp (hcd.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))).2
    have hlin : Continuous (fun t : ℝ ↦
        (fderiv ℝ (fun w : ℝ × ℝ ↦ Real.exp (v w).1) (s, t)) ((1 : ℝ), (0 : ℝ))) :=
      hfd.comp (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const
    refine continuous_const.mul (hlin.congr fun t ↦ ?_)
    have hd1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (v (σ, t)).1)
        (mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (v (s, t)) (v.ds (s, t))) s := by
      simpa only [symplectizationHam_def, sub_add_cancel] using
        (hasDerivAt_symplectizationHam_slice' v s t).add_const (1 : ℝ)
    have hcomp : (fun σ : ℝ ↦ Real.exp (v (σ, t)).1) =
        (fun w : ℝ × ℝ ↦ Real.exp (v w).1) ∘ (fun σ ↦ (σ, t)) := rfl
    have hda : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ Real.exp (v w).1) (s, t) :=
      hcd.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    have hdb : HasFDerivAt (fun σ : ℝ ↦ (σ, t))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
    have hder : deriv (fun σ : ℝ ↦ Real.exp (v (σ, t)).1) s =
        (fderiv ℝ (fun w : ℝ × ℝ ↦ Real.exp (v w).1) (s, t)) ((1 : ℝ), (0 : ℝ)) := by
      rw [← fderiv_apply_one_eq_deriv, hcomp, fderiv_comp s hda hdb.differentiableAt, hdb.fderiv]
      simp
    rw [← hder, hd1.deriv, eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα]
  rw [intervalIntegral.integral_congr fun t _ ↦ hpoint t,
    intervalIntegral.integral_add (h1_cont.intervalIntegrable 0 1) (h2_cont.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,
    integral_eval₂_symplectizationHamField_eq_zero_of_meanZero hα hsol.mean_zero s,
    mul_zero, add_zero]

/-- Nonnegativity `b_v(s) ≥ 0` for every solution `(v, τ)` of . -/
theorem areaSlope_nonneg
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsConstrainedAreaFlowSol I α J v τ) (s : ℝ) :
    0 ≤ areaSlope I α v s := by
  rw [areaSlope_eq_sliceEnergy hα hJ hsol s, symplectizationSliceEnergy_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
  exact hJ.eval₂_symplectizationOmega_J_self_nonneg t _ _

/-- Integrability `b_v ∈ L¹(ℝ)` for every finite-energy solution `(v, τ) ∈ ℳ₂`. -/
theorem integrable_areaSlope
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsConstrainedAreaFlowSol I α J v τ)
    (hen : HasFiniteConstrainedAreaEnergy I α J v) :
    Integrable (areaSlope I α v) volume := by
  have heq : areaSlope I α v = symplectizationSliceEnergy I α J v :=
    funext fun s ↦ areaSlope_eq_sliceEnergy hα hJ hsol s
  rw [heq]
  exact hen.integrable_slice

/-- **Energy identity `‖b_v‖_{L¹} = E(v)`** for every `(v, τ) ∈ ℳ₂`. -/
theorem integral_areaSlope_eq_energy
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {v : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsConstrainedAreaFlowSol I α J v τ) :
    ∫ s : ℝ, areaSlope I α v s = constrainedAreaEnergy I α J v := by
  have heq : areaSlope I α v = symplectizationSliceEnergy I α J v :=
    funext fun s ↦ areaSlope_eq_sliceEnergy hα hJ hsol s
  rw [heq, constrainedAreaEnergy_def]

end AreaAndSlope

/-! ### Construction of `Φ : ℳ₂ → ℳ₁` via the Kazdan–Warner ODE -/

section PhiMapConstruction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- Unique `W^{2,2}(ℝ)` solution `ρ_v` of the Kazdan–Warner ODE :
`∂_s^2 ρ_v = 1 - e^{-ρ_v} - b_v` (`ρ_v ≥ 0`). -/
def phiRadius (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) : ℝ → ℝ :=
  h2ContCLM (Classical.choose (existsUnique_kazdanWarner
    (contDiff_areaSlope α v.v)
    (areaSlope_nonneg hα hJ v.isSol)
    (integrable_areaSlope hα hJ v.isSol v.finiteEnergy)
    hb2).exists)

private lemma phiRadius_spec {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    IsKazdanWarnerSol (areaSlope I α v.v) (Classical.choose (existsUnique_kazdanWarner
      (contDiff_areaSlope α v.v)
      (areaSlope_nonneg hα hJ v.isSol)
      (integrable_areaSlope hα hJ v.isSol v.finiteEnergy)
      hb2).exists) ∧
    ∀ s : ℝ, 0 ≤ h2ContCLM (Classical.choose (existsUnique_kazdanWarner
      (contDiff_areaSlope α v.v)
      (areaSlope_nonneg hα hJ v.isSol)
      (integrable_areaSlope hα hJ v.isSol v.finiteEnergy)
      hb2).exists) s :=
  Classical.choose_spec (existsUnique_kazdanWarner
    (contDiff_areaSlope α v.v)
    (areaSlope_nonneg hα hJ v.isSol)
    (integrable_areaSlope hα hJ v.isSol v.finiteEnergy)
    hb2).exists

variable (I) in
theorem contDiff_phiRadius (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    ContDiff ℝ ∞ (phiRadius I α hα hJ v hb2) := by
  rw [phiRadius]
  exact contDiff_h2ContCLM_of_isKazdanWarnerSol (contDiff_areaSlope α v.v)
    (phiRadius_spec hα hJ v hb2).1

theorem iteratedDeriv_two_phiRadius {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) (s : ℝ) :
    iteratedDeriv 2 (phiRadius I α hα hJ v hb2) s =
      1 - Real.exp (-phiRadius I α hα hJ v hb2 s) - areaSlope I α v.v s := by
  rw [phiRadius]
  exact (phiRadius_spec hα hJ v hb2).1.iteratedDeriv_two s

theorem phiRadius_nonneg {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) (s : ℝ) :
    0 ≤ phiRadius I α hα hJ v hb2 s := by
  rw [phiRadius]
  exact (phiRadius_spec hα hJ v hb2).2 s

theorem tendsto_phiRadius_atTop {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    Tendsto (phiRadius I α hα hJ v hb2) atTop (𝓝 0) :=
  tendsto_h2ContCLM_atTop _

theorem tendsto_phiRadius_atBot {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    Tendsto (phiRadius I α hα hJ v hb2) atBot (𝓝 0) :=
  tendsto_h2ContCLM_atBot _

variable (I) in
/-- Cylinder component `u_v = (-ρ_v)_* v` of `Φ(v)`. -/
def phiCylinder (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M) :=
  rShiftCylinder I (fun s ↦ -phiRadius I α hα hJ v hb2 s)
    (contDiff_phiRadius I α hα hJ v hb2).neg v.v

/-- Definitional expansion of `phiCylinder`. -/
theorem phiCylinder_def (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    phiCylinder I α hα hJ v hb2 =
      rShiftCylinder I (fun s ↦ -phiRadius I α hα hJ v hb2 s)
        (contDiff_phiRadius I α hα hJ v hb2).neg v.v :=
  (rfl)

variable (I) in
/-- Lagrange multiplier `∫₀¹ v_s^* λ + ∂_s ρ_v` of `Φ(v)`. -/
def phiMultiplier (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) (s : ℝ) : ℝ :=
  (v.v.slice s).pullbackIntegral α.symplectization +
    deriv (phiRadius I α hα hJ v hb2) s

/-- Definitional expansion of `phiMultiplier`. -/
theorem phiMultiplier_def (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) (s : ℝ) :
    phiMultiplier I α hα hJ v hb2 s =
      (v.v.slice s).pullbackIntegral α.symplectization +
        deriv (phiRadius I α hα hJ v hb2) s :=
  (rfl)

/-- `(phiCylinder ..., phiMultiplier ...)` solves the Rabinowitz gradient flow equation
. -/
theorem isRabinowitzFlowSol_phiMap {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    IsRabinowitzFlowSol I α J
      (phiCylinder I α hα hJ v hb2) (phiMultiplier I α hα hJ v hb2) := by
  let ρ := phiRadius I α hα hJ v hb2
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_phiRadius I α hα hJ v hb2
  have harea_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (v.v.slice s).pullbackIntegral α.symplectization) := by
    have h1 : ContDiff ℝ 1 (fun s : ℝ ↦ (v.v.slice s).pullbackIntegral α.symplectization) :=
      contDiff_one_iff_deriv.mpr
        ⟨fun s ↦ (hasDerivAt_loopPullbackIntegral v.v α.symplectization s).differentiableAt,
          (contDiff_areaSlope α v.v).continuous⟩
    rw [contDiff_infty_iff_deriv]
    exact ⟨h1.differentiable one_ne_zero, contDiff_areaSlope α v.v⟩
  refine ⟨harea_cd.add (ContDiff.deriv' hρ_cd), ?_, ?_⟩
  · intro s t
    have hpde := hJ.rShiftCylinder_pde (fun σ ↦ -ρ σ) hρ_cd.neg v.isSol.pde s t
    have hτ_eq : v.τ s = (v.v.slice s).pullbackIntegral α.symplectization :=
      lagrangeMultiplier_eq_area hα hJ v.isSol s
    have hder_neg : deriv (fun σ ↦ -ρ σ) s = -deriv ρ s := deriv.neg
    have hscal : v.τ s - deriv (fun σ ↦ -ρ σ) s = phiMultiplier I α hα hJ v hb2 s := by
      rw [hτ_eq, hder_neg]
      dsimp only [phiMultiplier]
      ring
    rwa [hscal] at hpde
  · intro s
    have hd1 : HasDerivAt (fun σ : ℝ ↦ (v.v.slice σ).pullbackIntegral α.symplectization)
        (areaSlope I α v.v s) s := by
      rw [areaSlope_eq_integral_omega, symplectizationOmega_def]
      exact hasDerivAt_loopPullbackIntegral v.v α.symplectization s
    have hd2 : HasDerivAt (deriv ρ) (iteratedDeriv 2 ρ s) s := by
      have h := ((ContDiff.deriv' hρ_cd).contDiffAt (x := s).differentiableAt
        (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt
      have h2 : iteratedDeriv 2 ρ s = deriv (deriv ρ) s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [h2]
    have hder : deriv (phiMultiplier I α hα hJ v hb2) s =
        areaSlope I α v.v s + iteratedDeriv 2 ρ s :=
      (hd1.add hd2).deriv
    rw [hder, iteratedDeriv_two_phiRadius hα hJ v hb2 s]
    have hmean : ((phiCylinder I α hα hJ v hb2).slice s).meanValue symplectizationHam =
        Real.exp (-ρ s) - 1 := by
      rw [phiCylinder, meanValue_symplectizationHam_rShift, v.isSol.mean_zero s, zero_add, mul_one]
    rw [hmean]
    ring

/-- Slice energy identity for `u_v = (-ρ_v)_* v`:
`∫₀¹ ω(∂_s u_v, J_t ∂_s u_v) dt = e^{-ρ_v(s)} (∫₀¹ ω(∂_s v, J_t ∂_s v) dt + (ρ_v'(s))²)`. -/
theorem sliceEnergy_phiCylinder {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) (s : ℝ) :
    symplectizationSliceEnergy I α J (phiCylinder I α hα hJ v hb2) s =
      Real.exp (-phiRadius I α hα hJ v hb2 s) *
        (symplectizationSliceEnergy I α J v.v s +
          (deriv (phiRadius I α hα hJ v hb2) s) ^ 2) := by
  let c : ℝ → ℝ := fun σ ↦ -phiRadius I α hα hJ v hb2 σ
  let hc : ContDiff ℝ ∞ c := (contDiff_phiRadius I α hα hJ v hb2).neg
  let u := phiCylinder I α hα hJ v hb2
  let p := fun t : ℝ ↦ v.v (s, t)
  let q := fun t : ℝ ↦ rShift (c s) (p t)
  let A : ∀ t : ℝ, TangentSpace (𝓘(ℝ).prod I) (q t) :=
    fun t ↦ rShiftTangent I (c s) (p t) (v.v.ds (s, t))
  let B : ∀ t : ℝ, TangentSpace (𝓘(ℝ).prod I) (q t) :=
    fun t ↦ deriv c s • liouvilleTangent I (q t)
  let T1 : ℝ → ℝ := fun t ↦ (symplectizationOmega I α).eval₂ (q t) (A t) (J t (q t) (A t))
  let T2 : ℝ → ℝ := fun t ↦
    deriv c s * (symplectizationOmega I α).eval₂ (q t) (A t) (symplectizationHamField I α (q t))
  let T3 : ℝ → ℝ := fun t ↦ (deriv c s) ^ 2 * Real.exp (q t).1
  have hpoint : ∀ t : ℝ,
      (symplectizationOmega I α).eval₂ (u (s, t)) (u.ds (s, t)) (J t (u (s, t)) (u.ds (s, t))) =
      T1 t + 2 * T2 t + T3 t := by
    intro t
    have hu_eq : u (s, t) = q t := rShiftCylinder_apply _ _ v.v (s, t)
    have hds_eq : u.ds (s, t) = A t + B t := ds_rShiftCylinder c hc v.v s t
    have hJ_eq : J t (q t) (A t + B t) =
        J t (q t) (A t) + deriv c s • symplectizationHamField I α (q t) := by
      change ((J t).toEndomorphism (q t)) (A t + B t) =
        ((J t).toEndomorphism (q t)) (A t) + deriv c s • symplectizationHamField I α (q t)
      rw [map_add]
      congr 1
      dsimp only [B]
      have hml : ((J t).toEndomorphism (q t)) (liouvilleTangent I (q t)) =
          symplectizationHamField I α (q t) := hJ.map_liouville t (q t)
      rw [map_smul, hml]
    have h3 : (symplectizationOmega I α).eval₂ (q t) (B t) (J t (q t) (A t)) = T2 t := by
      dsimp only [B, T2]
      rw [← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        SmoothForm.bilinFormAt_apply]
      congr 1
      have hinv := hJ.eval₂_symplectizationOmega_J_apply_J t (q t)
        (liouvilleTangent I (q t)) (J t (q t) (A t))
      have hsq : (J t (q t)) (J t (q t) (A t)) = -(A t) := by
        have h := DFunLike.congr_fun ((J t).square_neg (q t)) (A t)
        rw [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply] at h
        exact h
      rw [hJ.map_liouville t (q t), hsq] at hinv
      have halt := SmoothForm.isAlt_bilinFormAt (symplectizationOmega I α) (q t)
      have hskew : ∀ x y : TangentSpace (𝓘(ℝ).prod I) (q t),
          (symplectizationOmega I α).eval₂ (q t) x y =
            -(symplectizationOmega I α).eval₂ (q t) y x := by
        intro x y
        have h0 : (symplectizationOmega I α).bilinFormAt (q t) (x + y) (x + y) = 0 := halt (x + y)
        simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h0
        rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply]
        linarith
      have hneg : (symplectizationOmega I α).eval₂ (q t)
          (symplectizationHamField I α (q t)) (-(A t)) =
          -(symplectizationOmega I α).eval₂ (q t)
            (symplectizationHamField I α (q t)) (A t) := by
        rw [← SmoothForm.bilinFormAt_apply, map_neg, SmoothForm.bilinFormAt_apply]
      have hskew_app := hskew (symplectizationHamField I α (q t)) (A t)
      simp only [SmoothBundleForm.eval₂_apply] at hinv hneg hskew_app ⊢
      linarith
    have h4 : deriv c s *
        (symplectizationOmega I α).eval₂ (q t) (B t) (symplectizationHamField I α (q t)) =
        T3 t := by
      dsimp only [B, T3]
      rw [← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        SmoothForm.bilinFormAt_apply,
        eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα,
        mvfderiv_symplectizationHam_apply, tangentSpaceProdEquiv_liouvilleTangent]
      dsimp only
      rw [ContinuousLinearEquiv.apply_symm_apply]
      ring
    rw [hu_eq, hds_eq, hJ_eq]
    simp only [← SmoothForm.bilinFormAt_apply, map_add, map_smul, LinearMap.add_apply,
      smul_eq_mul]
    rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply,
      SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply, mul_add, h3, h4]
    dsimp only [T1, T2]
    ring
  have hT1_eq : ∀ t : ℝ, T1 t = Real.exp (c s) *
      (symplectizationOmega I α).eval₂ (p t) (v.v.ds (s, t)) (J t (p t) (v.v.ds (s, t))) :=
    fun t ↦ by
      dsimp only [T1, A]
      have hJr : ((J t).toEndomorphism (q t)) ((rShiftTangent I (c s) (p t)) (v.v.ds (s, t))) =
          rShiftTangent I (c s) (p t) (((J t).toEndomorphism (p t)) (v.v.ds (s, t))) :=
        hJ.rInvariant t (c s) (p t) (v.v.ds (s, t))
      change (symplectizationOmega I α).eval₂ (q t) ((rShiftTangent I (c s) (p t)) (v.v.ds (s, t)))
          (((J t).toEndomorphism (q t)) ((rShiftTangent I (c s) (p t)) (v.v.ds (s, t)))) =
        Real.exp (c s) * (symplectizationOmega I α).eval₂ (p t) (v.v.ds (s, t))
          (((J t).toEndomorphism (p t)) (v.v.ds (s, t)))
      rw [hJr, eval₂_symplectizationOmega_rShiftTangent]
  have hT2_eq : ∀ t : ℝ, T2 t =
      deriv c s * Real.exp (c s) *
        (symplectizationOmega I α).eval₂ (p t) (v.v.ds (s, t))
          (symplectizationHamField I α (p t)) := fun t ↦ by
    dsimp only [T2, A]
    rw [← rShiftTangent_symplectizationHamField α (c s) (p t),
      eval₂_symplectizationOmega_rShiftTangent]
    ring
  have hT3_eq : ∀ t : ℝ, T3 t = (deriv c s) ^ 2 * Real.exp (c s) * Real.exp (p t).1 := fun t ↦ by
    dsimp only [T3, q]
    rw [rShift_fst, Real.exp_add]
    ring
  have h1_cont : Continuous (fun t : ℝ ↦
      (symplectizationOmega I α).eval₂ (p t) (v.v.ds (s, t)) (J t (p t) (v.v.ds (s, t)))) :=
    (hJ.contDiff_sliceEnergy_integrand_of_pde v.isSol.smooth_tau v.isSol.pde).continuous.comp
      (continuous_const.prodMk continuous_id)
  have h2_cont : Continuous (fun t : ℝ ↦
      (symplectizationOmega I α).eval₂ (p t) (v.v.ds (s, t))
        (symplectizationHamField I α (p t))) := by
    have hcd : ContDiff ℝ ∞ (fun w : ℝ × ℝ ↦ Real.exp (v.v w).1) :=
      Real.contDiff_exp.comp (contDiff_cylinder_fst' v.v)
    have hfd :=
      (contDiff_one_iff_fderiv.mp (hcd.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))).2
    have hlin : Continuous (fun t : ℝ ↦
        (fderiv ℝ (fun w : ℝ × ℝ ↦ Real.exp (v.v w).1) (s, t)) ((1 : ℝ), (0 : ℝ))) :=
      hfd.comp (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const
    refine hlin.congr fun t ↦ ?_
    have hd1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (v.v (σ, t)).1)
        (mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (v.v (s, t)) (v.v.ds (s, t))) s := by
      simpa only [symplectizationHam_def, sub_add_cancel] using
        (hasDerivAt_symplectizationHam_slice' v.v s t).add_const (1 : ℝ)
    have hcomp : (fun σ : ℝ ↦ Real.exp (v.v (σ, t)).1) =
        (fun w : ℝ × ℝ ↦ Real.exp (v.v w).1) ∘ (fun σ ↦ (σ, t)) := rfl
    have hda : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ Real.exp (v.v w).1) (s, t) :=
      hcd.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    have hdb : HasFDerivAt (fun σ : ℝ ↦ (σ, t))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
    have hder : deriv (fun σ : ℝ ↦ Real.exp (v.v (σ, t)).1) s =
        (fderiv ℝ (fun w : ℝ × ℝ ↦ Real.exp (v.v w).1) (s, t)) ((1 : ℝ), (0 : ℝ)) := by
      rw [← fderiv_apply_one_eq_deriv, hcomp, fderiv_comp s hda hdb.differentiableAt, hdb.fderiv]
      simp
    rw [← hder, hd1.deriv, eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα]
  have h3_cont : Continuous (fun t : ℝ ↦ Real.exp (p t).1) :=
    (Real.continuous_exp.comp (continuous_fst.comp (v.v.slice s).smooth.continuous)).congr
      fun t ↦ by
        dsimp only [p]
        exact congrArg (fun q : ℝ × M ↦ Real.exp q.1) (SmoothCylinder.slice_apply v.v s t)
  have hT2_int : ∫ t in (0 : ℝ)..1, T2 t = 0 := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hT2_eq t, intervalIntegral.integral_const_mul,
      integral_eval₂_symplectizationHamField_eq_zero_of_meanZero hα v.isSol.mean_zero s, mul_zero]
  have hT3_int : ∫ t in (0 : ℝ)..1, T3 t = (deriv c s) ^ 2 * Real.exp (c s) := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hT3_eq t, intervalIntegral.integral_const_mul]
    dsimp only [p]
    simp_rw [← SmoothCylinder.slice_apply v.v s]
    rw [← meanValue_symplectizationHam_add_one_eq (v.v.slice s), v.isSol.mean_zero s, zero_add,
      mul_one]
  have hT1_int : ∫ t in (0 : ℝ)..1, T1 t =
      Real.exp (c s) * symplectizationSliceEnergy I α J v.v s := by
    rw [symplectizationSliceEnergy_def, intervalIntegral.integral_congr fun t _ ↦ hT1_eq t,
      intervalIntegral.integral_const_mul]
  have hT2_cont : Continuous T2 :=
    (continuous_const.mul h2_cont).congr fun t ↦ (hT2_eq t).symm
  have h1_int : IntervalIntegrable T1 volume 0 1 :=
    ((continuous_const.mul h1_cont).congr fun t ↦ (hT1_eq t).symm).intervalIntegrable 0 1
  have h2_int : IntervalIntegrable (fun t ↦ 2 * T2 t) volume 0 1 :=
    (continuous_const.mul hT2_cont).intervalIntegrable 0 1
  have h12_int : IntervalIntegrable (fun t ↦ T1 t + 2 * T2 t) volume 0 1 := h1_int.add h2_int
  have h3_int : IntervalIntegrable T3 volume 0 1 :=
    ((continuous_const.mul h3_cont).congr fun t ↦ (hT3_eq t).symm).intervalIntegrable 0 1
  rw [symplectizationSliceEnergy_def, intervalIntegral.integral_congr fun t _ ↦ hpoint t,
    intervalIntegral.integral_add h12_int h3_int,
    intervalIntegral.integral_add h1_int h2_int,
    intervalIntegral.integral_const_mul, hT1_int, hT2_int, hT3_int]
  have hder_c : deriv c s = -deriv (phiRadius I α hα hJ v hb2) s := deriv.neg
  dsimp only [c] at hder_c ⊢
  rw [hder_c]
  ring

/-- Finite energy `E(Φ(v)) < ∞` for every `v ∈ ℳ₂` with `b_v ∈ L²(ℝ)`. -/
theorem hasFiniteRabinowitzEnergy_phiMap {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    HasFiniteRabinowitzEnergy I α J
      (phiCylinder I α hα hJ v hb2) (phiMultiplier I α hα hJ v hb2) := by
  let ρWkp := Classical.choose (existsUnique_kazdanWarner
    (contDiff_areaSlope α v.v)
    (areaSlope_nonneg hα hJ v.isSol)
    (integrable_areaSlope hα hJ v.isSol v.finiteEnergy)
    hb2).exists
  let ρ := phiRadius I α hα hJ v hb2
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_phiRadius I α hα hJ v hb2
  have hsol_u := isRabinowitzFlowSol_phiMap hα hJ v hb2
  have hρ_sq_int : Integrable (fun s : ℝ ↦ (ρ s) ^ 2) volume := by
    have hmem : MemLp ρ 2 volume :=
      (Lp.memLp (h2ValueL ρWkp)).ae_eq (h2ContCLM_ae_eq ρWkp).symm
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hρ_cd.continuous.aestronglyMeasurable).mp hmem
  have hdρ_sq_int : Integrable (fun s : ℝ ↦ (deriv ρ s) ^ 2) volume := by
    have hmem : MemLp (deriv ρ) 2 volume := by
      have h1 : deriv (h2ContCLM ρWkp) = h2DerivContCLM ρWkp := deriv_h2ContCLM ρWkp
      change MemLp (deriv (h2ContCLM ρWkp)) 2 volume
      rw [h1]
      exact (Lp.memLp (h2DerivL ρWkp)).ae_eq (h2DerivContCLM_ae_eq ρWkp).symm
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm
        (hρ_cd.continuous_deriv
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).aestronglyMeasurable).mp hmem
  refine ⟨?_, ?_⟩
  · have hcont_u : Continuous (symplectizationSliceEnergy I α J (phiCylinder I α hα hJ v hb2)) :=
      (hJ.contDiff_sliceEnergy_of_pde hsol_u.smooth_tau hsol_u.pde).continuous
    refine (v.finiteEnergy.integrable_slice.add hdρ_sq_int).mono' hcont_u.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hnn : 0 ≤ symplectizationSliceEnergy I α J (phiCylinder I α hα hJ v hb2) s := by
      rw [symplectizationSliceEnergy_def]
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
      exact hJ.eval₂_symplectizationOmega_J_self_nonneg t _ _
    have hslice_nn : 0 ≤ symplectizationSliceEnergy I α J v.v s := by
      rw [symplectizationSliceEnergy_def]
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
      exact hJ.eval₂_symplectizationOmega_J_self_nonneg t _ _
    have hexp_le : Real.exp (-ρ s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [phiRadius_nonneg hα hJ v hb2 s])
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Pi.add_apply,
      sliceEnergy_phiCylinder hα hJ v hb2 s]
    nlinarith [sq_nonneg (deriv ρ s)]
  · have hcont_dτ : Continuous (deriv (phiMultiplier I α hα hJ v hb2)) :=
      hsol_u.smooth_tau.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hmeas_sq :
        AEStronglyMeasurable (fun s ↦ deriv (phiMultiplier I α hα hJ v hb2) s ^ 2) volume :=
      (Continuous.pow (f := fun s ↦ deriv (phiMultiplier I α hα hJ v hb2) s)
        hcont_dτ 2).aestronglyMeasurable
    refine hρ_sq_int.mono' hmeas_sq (Filter.Eventually.of_forall fun s ↦ ?_)
    have hder : deriv (phiMultiplier I α hα hJ v hb2) s = 1 - Real.exp (-ρ s) := by
      have h := hsol_u.mean_eq s
      have hmean : ((phiCylinder I α hα hJ v hb2).slice s).meanValue symplectizationHam =
          Real.exp (-ρ s) - 1 := by
        rw [phiCylinder, meanValue_symplectizationHam_rShift, v.isSol.mean_zero s, zero_add,
          mul_one]
      rw [hmean] at h
      linarith
    rw [Real.norm_eq_abs, abs_pow, sq_abs, hder]
    have hρ_nn : 0 ≤ ρ s := phiRadius_nonneg hα hJ v hb2 s
    have h1 : 0 ≤ 1 - Real.exp (-ρ s) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -ρ s ≤ 0)]
    have h2 : 1 - Real.exp (-ρ s) ≤ ρ s := by
      linarith [Real.add_one_le_exp (-ρ s)]
    nlinarith

variable (I) in
/-- **The inverse map `Φ : ℳ₂ → ℳ₁`** constructed via the Kazdan–Warner ODE :
`Φ(v) = ((-ρ_v)_* v, ∫₀¹ v^* λ + ∂_s ρ_v)`. -/
def phiMap (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) : ModuliSpace1 I α J where
  u := phiCylinder I α hα hJ v hb2
  τ := phiMultiplier I α hα hJ v hb2
  isSol := isRabinowitzFlowSol_phiMap hα hJ v hb2
  finiteEnergy := hasFiniteRabinowitzEnergy_phiMap hα hJ v hb2

@[simp]
theorem phiMap_u (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    (phiMap I α hα hJ v hb2).u = phiCylinder I α hα hJ v hb2 :=
  (rfl)

@[simp]
theorem phiMap_τ (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) (hb2 : MemLp (areaSlope I α v.v) 2 volume) :
    (phiMap I α hα hJ v hb2).τ = phiMultiplier I α hα hJ v hb2 :=
  (rfl)

end PhiMapConstruction

end Papers.arxiv_2202_00281
