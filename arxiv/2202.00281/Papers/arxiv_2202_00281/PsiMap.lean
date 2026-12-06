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

public import Papers.arxiv_2202_00281.ModuliSpaces

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.Sobolev.RealLineElliptic

/-!
# The Radial Shift `σ_u(s)` and the Forward Map `Ψ : ℳ₁ → ℳ₂`

Formalizes Section 1 of Urs Frauenfelder, *"The Gradient flow equation of Rabinowitz action
functional in a symplectization"* (`arXiv:2202.00281`, lines 121–149):

1. **Positivity of `∫₀¹ H(w(t)) dt + 1` and the radial shift `σ_u(s)`**:
   `meanValue_symplectizationHam_add_one_pos`, `shiftAngle u s = -ln (∫₀¹ H(u(s, t)) dt + 1)`
   (with the corrected `+ 1` sign; see `README.md#formalization-notes`),
   `contDiff_shiftAngle`, and `meanValue_symplectizationHam_shiftAngle` showing
   `∫₀¹ H(σ_u(s)_* u(s, t)) dt = 0`.
2. **Riemannian Cauchy–Schwarz inequality and asymptotic decay `lim_{s → ±∞} σ_u(s) = 0`**:
   `IsSFTLikeFamily.eval₂_symplectizationOmega_J_cauchy_schwarz`, `tendsto_shiftAngle_atTop`,
   and `tendsto_shiftAngle_atBot` via the `H¹(ℝ)` decay of
   `s ↦ √(∫₀¹ e^{r_u(s, t)} dt) - 1`.
3. **Slice energy transformation and construction of `Ψ : ℳ₁ → ℳ₂`**:
   `sliceEnergy_psiCylinder` proving
   `∫₀¹ ω(∂_s v, J_t ∂_s v) dt = e^{σ_u(s)} ∫₀¹ ω(∂_s u, J_t ∂_s u) dt - (σ_u'(s))²`,
   finite energy `hasFiniteConstrainedAreaEnergy_psiMap`, and
   `psiMap : ModuliSpace1 → ModuliSpace2`.

## Main declarations

* `Papers.arxiv_2202_00281.shiftAngle`, `Papers.arxiv_2202_00281.contDiff_shiftAngle`,
  `Papers.arxiv_2202_00281.meanValue_symplectizationHam_shiftAngle`,
  `Papers.arxiv_2202_00281.eq_shiftAngle_of_meanValue_rShift_eq_zero`
* `Papers.arxiv_2202_00281.tendsto_shiftAngle_atTop`,
  `Papers.arxiv_2202_00281.tendsto_shiftAngle_atBot`
* `Papers.arxiv_2202_00281.psiCylinder`, `Papers.arxiv_2202_00281.psiMultiplier`,
  `Papers.arxiv_2202_00281.sliceEnergy_psiCylinder`, `Papers.arxiv_2202_00281.psiMap`

## Source correspondence

* Section 1 (`arXiv:2202.00281`, lines 121–149): `shiftAngle`, `psiCylinder`, `psiMap`.

## Formalization Notes

* Section 1 (line 137) and Section 5 (line 597) print
  `σ_u(s) = -ln (∫₀¹ H(u(s, t)) dt - 1)` instead of `-ln (∫₀¹ H(u(s, t)) dt + 1)`.
  `shiftAngle` uses `+ 1`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Manifold MeasureTheory RealLineElliptic Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Manifold NNReal Topology

namespace Papers.arxiv_2202_00281

local instance instFactOneLeTwoPsi : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Helper calculus and integral lemmas -/

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma contDiff_cylinder_fst (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (u p).1) := by
  have h1 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ (u p).1) :=
    contMDiff_fst.comp u.smooth
  rw [contDiff_iff_contDiffAt]
  intro p
  have h := (contMDiffAt_iff.mp (h1 p)).2
  have hr : Set.range (𝓘(ℝ).prod 𝓘(ℝ)) = univ := by ext x; simp
  rw [hr, contDiffWithinAt_univ] at h
  exact h

private lemma hasDerivAt_parametric_intervalIntegral_zero_one {f : ℝ × ℝ → ℝ}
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

private lemma ds_eq_mfderiv_slice' (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s t : ℝ) :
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

private lemma hasDerivAt_symplectizationHam_slice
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
    rw [← ds_eq_mfderiv_slice' u s t]
    rfl
  rwa [hval] at hcomp

private lemma intervalIntegral_sq_le_mul_of_pointwise {f a b : ℝ → ℝ}
    (hf : Continuous f) (ha : Continuous a) (hb : Continuous b)
    (ha_nn : ∀ t, 0 ≤ a t) (hb_nn : ∀ t, 0 ≤ b t)
    (hpt : ∀ t, (f t) ^ 2 ≤ a t * b t) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ (∫ t in (0 : ℝ)..1, a t) * (∫ t in (0 : ℝ)..1, b t) := by
  let A : ℝ := ∫ t in (0 : ℝ)..1, a t
  let B : ℝ := ∫ t in (0 : ℝ)..1, b t
  let F : ℝ := ∫ t in (0 : ℝ)..1, f t
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ha_nn t
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hb_nn t
  have hquad : ∀ c : ℝ, 2 * c * F ≤ A + c ^ 2 * B := by
    intro c
    have hint_le : ∫ t in (0 : ℝ)..1, (2 * c * f t) ≤
        ∫ t in (0 : ℝ)..1, (a t + c ^ 2 * b t) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hf.const_mul (2 * c)).intervalIntegrable (μ := volume) 0 1)
        ((ha.add (hb.const_mul (c ^ 2))).intervalIntegrable (μ := volume) 0 1) fun t _ ↦ ?_
      have hsq1 : 0 ≤ (a t - c ^ 2 * b t) ^ 2 := sq_nonneg _
      have hsq2 : (2 * c * f t) ^ 2 ≤ (a t + c ^ 2 * b t) ^ 2 := by
        have h1 : (2 * c * f t) ^ 2 = 4 * c ^ 2 * (f t) ^ 2 := by ring
        rw [h1]
        nlinarith [hpt t, sq_nonneg c]
      have hrhs_nn : 0 ≤ a t + c ^ 2 * b t := by
        nlinarith [ha_nn t, hb_nn t, sq_nonneg c]
      nlinarith
    have h1 : ∫ t in (0 : ℝ)..1, (2 * c * f t) = 2 * c * F :=
      intervalIntegral.integral_const_mul (2 * c) f
    have h2 : ∫ t in (0 : ℝ)..1, (a t + c ^ 2 * b t) = A + c ^ 2 * B := by
      rw [intervalIntegral.integral_add (ha.intervalIntegrable (μ := volume) 0 1)
        ((hb.const_mul (c ^ 2)).intervalIntegrable (μ := volume) 0 1),
        intervalIntegral.integral_const_mul]
    linarith
  by_cases hB0 : B = 0
  · have hb_ae : b =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
        (Filter.Eventually.of_forall hb_nn)
        (hb.intervalIntegrable (μ := volume) 0 1)).mp hB0
    have hf_ae : f =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
      filter_upwards [hb_ae] with t ht
      have hft := hpt t
      rw [ht, Pi.zero_apply, mul_zero] at hft
      exact sq_eq_zero_iff.mp (le_antisymm hft (sq_nonneg _))
    have hF0 : F = 0 := by
      dsimp only [F]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_eq_zero_of_ae hf_ae]
    change F ^ 2 ≤ A * B
    rw [hB0, hF0]
    norm_num
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    have hq := hquad (F / B)
    have hcalc : (2 * (F / B) * F) * B = 2 * F ^ 2 := by
      field_simp [hB0]
    have hcalc2 : (A + (F / B) ^ 2 * B) * B = A * B + F ^ 2 := by
      field_simp [hB0]
    have hmul := mul_le_mul_of_nonneg_right hq hB_nn
    change F ^ 2 ≤ A * B
    linarith

end Helpers

/-! ### The radial shift `σ_u(s)` -/

section ShiftAngle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Expansion `∫₀¹ H(w(t)) dt + 1 = ∫₀¹ e^{r_w(t)} dt`. -/
theorem meanValue_symplectizationHam_add_one_eq
    (w : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) :
    w.meanValue symplectizationHam + 1 = ∫ t in (0 : ℝ)..1, Real.exp (w t).1 := by
  have hw_cont : Continuous (fun t : ℝ ↦ (w t).1) :=
    continuous_fst.comp w.smooth.continuous
  have h1 : IntervalIntegrable (fun t : ℝ ↦ symplectizationHam (w t)) volume 0 1 := by
    have hc : Continuous (fun t : ℝ ↦ symplectizationHam (w t)) := by
      simp_rw [symplectizationHam_def]
      exact (Real.continuous_exp.comp hw_cont).sub continuous_const
    exact hc.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  calc w.meanValue symplectizationHam + 1
      = (∫ t in (0 : ℝ)..1, symplectizationHam (w t)) + ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        rw [SmoothLoop.meanValue_def, intervalIntegral.integral_const, smul_eq_mul, mul_one,
          sub_zero]
    _ = ∫ t in (0 : ℝ)..1, (symplectizationHam (w t) + 1) :=
        (intervalIntegral.integral_add h1 h2).symm
    _ = ∫ t in (0 : ℝ)..1, Real.exp (w t).1 :=
        intervalIntegral.integral_congr fun t _ ↦ symplectizationHam_add_one (w t)

/-- Strict positivity `∫₀¹ H(w(t)) dt + 1 > 0` for every smooth loop `w` in `ℝ × M`. -/
theorem meanValue_symplectizationHam_add_one_pos
    (w : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) :
    0 < w.meanValue symplectizationHam + 1 := by
  rw [meanValue_symplectizationHam_add_one_eq]
  have hw_cont : Continuous (fun t : ℝ ↦ Real.exp (w t).1) :=
    Real.continuous_exp.comp (continuous_fst.comp w.smooth.continuous)
  exact intervalIntegral.integral_pos zero_lt_one hw_cont.continuousOn
    (fun t _ ↦ Real.exp_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

variable (I) in
/-- The radial shift angle `σ_u(s) = -ln (∫₀¹ H(u(s, t)) dt + 1)` uniquely normalizing
`∫₀¹ H(σ_u(s)_* u(s, t)) dt = 0`. -/
def shiftAngle (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) : ℝ :=
  -Real.log ((u.slice s).meanValue symplectizationHam + 1)

theorem exp_neg_shiftAngle (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) :
    Real.exp (-shiftAngle I u s) = (u.slice s).meanValue symplectizationHam + 1 := by
  rw [shiftAngle, neg_neg]
  exact Real.exp_log (meanValue_symplectizationHam_add_one_pos (u.slice s))

theorem exp_shiftAngle (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) :
    Real.exp (shiftAngle I u s) = ((u.slice s).meanValue symplectizationHam + 1)⁻¹ := by
  rw [shiftAngle, Real.exp_neg,
    Real.exp_log (meanValue_symplectizationHam_add_one_pos (u.slice s))]

/-- Smoothness `σ_u ∈ C^∞(ℝ, ℝ)` of the radial shift angle. -/
theorem contDiff_shiftAngle (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    ContDiff ℝ ∞ (shiftAngle I u) := by
  let g : ℝ → ℝ := fun s ↦ (u.slice s).meanValue symplectizationHam + 1
  have hg_eq : g = fun s ↦ ∫ t in (0 : ℝ)..1, Real.exp (u (s, t)).1 :=
    funext fun s ↦ by
      dsimp only [g]
      rw [meanValue_symplectizationHam_add_one_eq]
      simp only [SmoothCylinder.slice_apply]
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [hg_eq]
    exact (Real.contDiff_exp.comp (contDiff_cylinder_fst u)).parametric_intervalIntegral
  rw [contDiff_iff_contDiffAt]
  intro s
  have hpos : g s ≠ 0 := (meanValue_symplectizationHam_add_one_pos (u.slice s)).ne'
  exact ((Real.contDiffAt_log.mpr hpos).comp s hg_cd.contDiffAt).neg

/-- Mean value of `H` along a radially shifted cylinder `c_* u`. -/
theorem meanValue_symplectizationHam_rShift (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) :
    ((rShiftCylinder I c hc u).slice s).meanValue symplectizationHam =
      Real.exp (c s) * ((u.slice s).meanValue symplectizationHam + 1) - 1 := by
  have hu_cont : Continuous (fun t : ℝ ↦ symplectizationHam (u (s, t)) + 1) := by
    have hc0' : Continuous (fun t : ℝ ↦ Real.exp ((u.slice s) t).1) :=
      Real.continuous_exp.comp (continuous_fst.comp (u.slice s).smooth.continuous)
    have hc0 : Continuous (fun t : ℝ ↦ Real.exp (u (s, t)).1) :=
      hc0'.congr fun t ↦ by rw [SmoothCylinder.slice_apply]
    exact hc0.congr fun t ↦ (symplectizationHam_add_one (u (s, t))).symm
  have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (c s) * (symplectizationHam (u (s, t)) + 1))
      volume 0 1 :=
    (hu_cont.const_mul _).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  calc ((rShiftCylinder I c hc u).slice s).meanValue symplectizationHam
      = ∫ t in (0 : ℝ)..1, (Real.exp (c s) * (symplectizationHam (u (s, t)) + 1) - 1) := by
        rw [SmoothLoop.meanValue_def]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [SmoothCylinder.slice_apply, rShiftCylinder_apply, symplectizationHam_rShift]
    _ = (∫ t in (0 : ℝ)..1, Real.exp (c s) * (symplectizationHam (u (s, t)) + 1)) -
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_sub h1 h2
    _ = Real.exp (c s) * ((u.slice s).meanValue symplectizationHam + 1) - 1 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, one_smul]
        congr 2
        calc (∫ t in (0 : ℝ)..1, (symplectizationHam (u (s, t)) + 1))
            = (∫ t in (0 : ℝ)..1, symplectizationHam (u (s, t))) + ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
              intervalIntegral.integral_add
                ((hu_cont.sub continuous_const).congr (fun _ ↦ add_sub_cancel_right _ _)
                  |>.intervalIntegrable 0 1) h2
          _ = (u.slice s).meanValue symplectizationHam + 1 := by
              rw [SmoothLoop.meanValue_def, intervalIntegral.integral_const]
              simp only [SmoothCylinder.slice_apply, smul_eq_mul, mul_one, sub_zero]

/-- The radial shift `σ_u(s)_* u` satisfies the zero-mean-Hamiltonian constraint
`∫₀¹ H(σ_u(s)_* u(s, t)) dt = 0`. -/
theorem meanValue_symplectizationHam_shiftAngle
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) :
    ((rShiftCylinder I (shiftAngle I u) (contDiff_shiftAngle u) u).slice s).meanValue
      symplectizationHam = 0 := by
  rw [meanValue_symplectizationHam_rShift, exp_shiftAngle,
    inv_mul_cancel₀ (meanValue_symplectizationHam_add_one_pos (u.slice s)).ne', sub_self]

/-- Uniqueness of the radial shift normalizing `∫₀¹ H(c(s)_* u(s, t)) dt = 0`. -/
theorem eq_shiftAngle_of_meanValue_rShift_eq_zero (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ)
    (h0 : ((rShiftCylinder I c hc u).slice s).meanValue symplectizationHam = 0) :
    c s = shiftAngle I u s := by
  rw [meanValue_symplectizationHam_rShift, sub_eq_zero] at h0
  have hexp : Real.exp (c s) = ((u.slice s).meanValue symplectizationHam + 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left h0
  have hlog := congrArg Real.log hexp
  rw [Real.log_exp, Real.log_inv] at hlog
  exact hlog

end ShiftAngle

/-! ### Cauchy–Schwarz inequality for `ω(·, J_t ·)` and asymptotic decay of `σ_u` -/

section AsymptoticDecay

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **Cauchy–Schwarz inequality for the Riemannian metric `ω(·, J_t ·)`**:
`(ω_p(v, J_t(p) w))² ≤ ω_p(v, J_t(p) v) · ω_p(w, J_t(p) w)`. -/
theorem IsSFTLikeFamily.eval₂_symplectizationOmega_J_cauchy_schwarz
    {α : SmoothForm I M ℝ 1} {hα : α.IsContactForm}
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J) (t : ℝ) (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    ((symplectizationOmega I α).eval₂ p v (J t p w)) ^ 2 ≤
      ((symplectizationOmega I α).eval₂ p v (J t p v)) *
        ((symplectizationOmega I α).eval₂ p w (J t p w)) := by
  let B : TangentSpace (𝓘(ℝ).prod I) p → TangentSpace (𝓘(ℝ).prod I) p → ℝ :=
    fun a b ↦ (symplectizationOmega I α).eval₂ p a (J t p b)
  have hB_symm : ∀ a b, B a b = B b a := by
    intro a b
    dsimp only [B]
    have hinv := hJ.eval₂_symplectizationOmega_J_apply_J t p a (J t p b)
    have hsq : (J t p) (J t p b) = -b := by
      have h := DFunLike.congr_fun ((J t).square_neg p) b
      rw [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply] at h
      exact h
    rw [hsq] at hinv
    have halt := SmoothForm.isAlt_bilinFormAt (symplectizationOmega I α) p
    have hskew : ∀ x y : TangentSpace (𝓘(ℝ).prod I) p,
        (symplectizationOmega I α).eval₂ p x y = -(symplectizationOmega I α).eval₂ p y x := by
      intro x y
      have h0 : (symplectizationOmega I α).bilinFormAt p (x + y) (x + y) = 0 := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h0
      rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply]
      linarith
    have hneg : (symplectizationOmega I α).eval₂ p (J t p a) (-b) =
        -(symplectizationOmega I α).eval₂ p (J t p a) b := by
      rw [← SmoothForm.bilinFormAt_apply, map_neg, SmoothForm.bilinFormAt_apply]
    linarith [hinv, hneg, hskew (J t p a) b]
  have hB_add_left : ∀ a b c, B (a + b) c = B a c + B b c := fun a b c ↦ by
    dsimp only [B]
    rw [← SmoothForm.bilinFormAt_apply, map_add, LinearMap.add_apply,
      SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply]
  have hB_smul_left : ∀ (r : ℝ) a b, B (r • a) b = r * B a b := fun r a b ↦ by
    dsimp only [B]
    rw [← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      SmoothForm.bilinFormAt_apply]
  have hB_quad : ∀ r : ℝ, 0 ≤ B v v + 2 * r * B v w + r ^ 2 * B w w := fun r ↦ by
    have hnn := hJ.eval₂_symplectizationOmega_J_self_nonneg t p (v + r • w)
    change 0 ≤ B (v + r • w) (v + r • w) at hnn
    rw [hB_add_left, hB_smul_left, hB_symm v (v + r • w), hB_add_left, hB_smul_left,
      hB_symm w (v + r • w), hB_add_left, hB_smul_left, hB_symm w v] at hnn
    linarith
  by_cases hww : B w w = 0
  · have hvw : B v w = 0 := by
      by_contra hne
      have hq := hB_quad (-(B v v + 1) / (2 * B v w))
      rw [hww, mul_zero, add_zero] at hq
      have h2 : 2 * B v w ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : 2 * (-(B v v + 1) / (2 * B v w)) * B v w = -(B v v + 1) := by
        field_simp [hne]
      linarith
    change B v w ^ 2 ≤ B v v * B w w
    rw [hww, hvw]
    norm_num
  · have hww_pos : 0 < B w w :=
      lt_of_le_of_ne (hJ.eval₂_symplectizationOmega_J_self_nonneg t p w) (Ne.symm hww)
    have hq := hB_quad (-B v w / B w w)
    have hcalc : B v v + 2 * (-B v w / B w w) * B v w + (-B v w / B w w) ^ 2 * B w w =
        (B v v * B w w - B v w ^ 2) / B w w := by
      field_simp [hww]
      ring
    rw [hcalc, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · change B v w ^ 2 ≤ B v v * B w w
      linarith
    · linarith

omit [FiniteDimensional ℝ E] in
/-- Along any solution `(u, τ)` of `∂_s u + J_t(u)(∂_t u - τ(s) X_H(u)) = 0`, we have
`J_t(u(s, t)) ∂_s u(s, t) = ∂_t u(s, t) - τ(s) X_H(u(s, t))`. -/
theorem IsSFTLikeFamily.J_ds_eq_of_pde
    {α : SmoothForm I M ℝ 1} {hα : α.IsContactForm}
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (_hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hpde : ∀ s t : ℝ, u.ds (s, t) +
      J t (u (s, t)) (u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))) = 0)
    (s t : ℝ) :
    J t (u (s, t)) (u.ds (s, t)) =
      u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t)) := by
  let w := u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))
  have h1 := congrArg (J t (u (s, t))) (hpde s t)
  change ((J t).toEndomorphism (u (s, t))) (u.ds (s, t) + (J t).toEndomorphism (u (s, t)) w) =
    ((J t).toEndomorphism (u (s, t))) 0 at h1
  rw [map_add, map_zero] at h1
  have hsq : ((J t).toEndomorphism (u (s, t))) (((J t).toEndomorphism (u (s, t))) w) = -w := by
    have h := DFunLike.congr_fun ((J t).square_neg (u (s, t))) w
    rw [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply] at h
    exact h
  rw [hsq, ← sub_eq_add_neg] at h1
  exact eq_of_sub_eq_zero h1

/-- Smoothness of the energy density `(s, t) ↦ ω(∂_s u(s, t), J_t(u(s, t)) ∂_s u(s, t))` along any
solution `(u, τ)` of `∂_s u + J_t(u)(∂_t u - τ(s) X_H(u)) = 0` with `τ ∈ C^∞`. -/
theorem IsSFTLikeFamily.contDiff_sliceEnergy_integrand_of_pde
    {α : SmoothForm I M ℝ 1} {hα : α.IsContactForm}
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ)
    (hpde : ∀ s t : ℝ, u.ds (s, t) +
      J t (u (s, t)) (u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))) = 0) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (symplectizationOmega I α).eval₂ (u p) (u.ds p) (J p.2 (u p) (u.ds p))) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (symplectizationOmega I α).eval₂ (u p) (u.ds p) (u.dt p)) :=
    contDiff_eval₂_ds_dt u (symplectizationOmega I α)
  have hH_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (u p).1) :=
    Real.contDiff_exp.comp (contDiff_cylinder_fst u)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (symplectizationOmega I α).eval₂ (u p) (u.ds p) (symplectizationHamField I α (u p))) := by
    have hfd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ Real.exp (u q).1) p) ((1 : ℝ), (0 : ℝ))) :=
      ((contDiff_infty_iff_fderiv.mp hH_cd).2).clm_apply contDiff_const
    have hfun : (fun p : ℝ × ℝ ↦
        (fderiv ℝ (fun q : ℝ × ℝ ↦ Real.exp (u q).1) p) ((1 : ℝ), (0 : ℝ))) =
        fun p : ℝ × ℝ ↦
          (symplectizationOmega I α).eval₂ (u p) (u.ds p) (symplectizationHamField I α (u p)) := by
      ext ⟨s, t⟩
      have hd1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (u (σ, t)).1)
          (mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (u (s, t)) (u.ds (s, t))) s := by
        simpa only [symplectizationHam_def, sub_add_cancel] using
          (hasDerivAt_symplectizationHam_slice u s t).add_const (1 : ℝ)
      have hcomp : (fun σ : ℝ ↦ Real.exp (u (σ, t)).1) =
          (fun q : ℝ × ℝ ↦ Real.exp (u q).1) ∘ (fun σ ↦ (σ, t)) := rfl
      have hda : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (u q).1) (s, t) :=
        hH_cd.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
      have hdb : HasFDerivAt (fun σ : ℝ ↦ (σ, t))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
        (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
      have hder : deriv (fun σ : ℝ ↦ Real.exp (u (σ, t)).1) s =
          (fderiv ℝ (fun q : ℝ × ℝ ↦ Real.exp (u q).1) (s, t)) ((1 : ℝ), (0 : ℝ)) := by
        rw [← fderiv_apply_one_eq_deriv, hcomp, fderiv_comp s hda hdb.differentiableAt, hdb.fderiv]
        simp
      rw [← hder, hd1.deriv, eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα]
    rwa [hfun] at hfd
  have heq : (fun p : ℝ × ℝ ↦
      (symplectizationOmega I α).eval₂ (u p) (u.ds p) (J p.2 (u p) (u.ds p))) =
      fun p : ℝ × ℝ ↦
        (symplectizationOmega I α).eval₂ (u p) (u.ds p) (u.dt p) -
          τ p.1 * (symplectizationOmega I α).eval₂ (u p) (u.ds p)
            (symplectizationHamField I α (u p)) := by
    ext ⟨s, t⟩
    rw [hJ.J_ds_eq_of_pde hpde s t, ← SmoothForm.bilinFormAt_apply, map_sub, map_smul,
      SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply, smul_eq_mul]
  rw [heq]
  exact h1.sub ((hτ.comp contDiff_fst).mul h2)

/-- Smoothness of `s ↦ symplectizationSliceEnergy I α J u s` along any solution `(u, τ)` of
`∂_s u + J_t(u)(∂_t u - τ(s) X_H(u)) = 0` with `τ ∈ C^∞`. -/
theorem IsSFTLikeFamily.contDiff_sliceEnergy_of_pde
    {α : SmoothForm I M ℝ 1} {hα : α.IsContactForm}
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ)
    (hpde : ∀ s t : ℝ, u.ds (s, t) +
      J t (u (s, t)) (u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))) = 0) :
    ContDiff ℝ ∞ (symplectizationSliceEnergy I α J u) := by
  have heq : symplectizationSliceEnergy I α J u = fun s : ℝ ↦
      ∫ t in (0 : ℝ)..1,
        (symplectizationOmega I α).eval₂ (u (s, t)) (u.ds (s, t))
          (J t (u (s, t)) (u.ds (s, t))) :=
    funext fun s ↦ symplectizationSliceEnergy_def α J u s
  rw [heq]
  exact (hJ.contDiff_sliceEnergy_integrand_of_pde hτ hpde).parametric_intervalIntegral

private lemma hasDerivAt_meanValue_symplectizationHam_add_one
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ (u.slice σ).meanValue symplectizationHam + 1)
      (∫ t in (0 : ℝ)..1,
        (symplectizationOmega I α).eval₂ (u (s, t)) (u.ds (s, t))
          (symplectizationHamField I α (u (s, t)))) s := by
  have heq : (fun σ : ℝ ↦ (u.slice σ).meanValue symplectizationHam + 1) =
      fun σ : ℝ ↦ ∫ t in (0 : ℝ)..1, Real.exp (u (σ, t)).1 :=
    funext fun σ ↦ by
      rw [meanValue_symplectizationHam_add_one_eq]
      simp only [SmoothCylinder.slice_apply]
  rw [heq]
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (u p).1) :=
    Real.contDiff_exp.comp (contDiff_cylinder_fst u)
  have hd := hasDerivAt_parametric_intervalIntegral_zero_one hcd s
  have hcongr : (∫ t in (0 : ℝ)..1, deriv (fun σ : ℝ ↦ Real.exp (u (σ, t)).1) s) =
      ∫ t in (0 : ℝ)..1,
        (symplectizationOmega I α).eval₂ (u (s, t)) (u.ds (s, t))
          (symplectizationHamField I α (u (s, t))) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (u (σ, t)).1)
        (mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (u (s, t)) (u.ds (s, t))) s := by
      simpa only [symplectizationHam_def, sub_add_cancel] using
        (hasDerivAt_symplectizationHam_slice u s t).add_const (1 : ℝ)
    rw [hd1.deriv, eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα]
  rwa [hcongr] at hd

private lemma deriv_meanValue_add_one_sq_le
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ)
    (hpde : ∀ s t : ℝ, u.ds (s, t) +
      J t (u (s, t)) (u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))) = 0)
    (s : ℝ) :
    (deriv (fun σ : ℝ ↦ (u.slice σ).meanValue symplectizationHam + 1) s) ^ 2 ≤
      symplectizationSliceEnergy I α J u s *
        ((u.slice s).meanValue symplectizationHam + 1) := by
  rw [(hasDerivAt_meanValue_symplectizationHam_add_one hα u s).deriv,
    symplectizationSliceEnergy_def, meanValue_symplectizationHam_add_one_eq]
  refine intervalIntegral_sq_le_mul_of_pointwise ?_ ?_ ?_ ?_ ?_ ?_
  · have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (u p).1) :=
      Real.contDiff_exp.comp (contDiff_cylinder_fst u)
    have hcont : Continuous (fun t : ℝ ↦ deriv (fun σ : ℝ ↦ Real.exp (u (σ, t)).1) s) := by
      have hfd :=
        (contDiff_one_iff_fderiv.mp (hcd.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))).2
      have hlin : Continuous (fun t : ℝ ↦
          (fderiv ℝ (fun p : ℝ × ℝ ↦ Real.exp (u p).1) (s, t)) ((1 : ℝ), (0 : ℝ))) :=
        hfd.comp (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const
      refine hlin.congr fun t ↦ ?_
      have hcomp : (fun σ : ℝ ↦ Real.exp (u (σ, t)).1) =
          (fun p : ℝ × ℝ ↦ Real.exp (u p).1) ∘ (fun σ ↦ (σ, t)) := rfl
      have hd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.exp (u p).1) (s, t) :=
        hcd.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
      have hd2 : HasFDerivAt (fun σ : ℝ ↦ (σ, t))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
        (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
      rw [← fderiv_apply_one_eq_deriv, hcomp, fderiv_comp s hd1 hd2.differentiableAt, hd2.fderiv]
      simp
    refine hcont.congr fun t ↦ ?_
    have hd1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (u (σ, t)).1)
        (mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (u (s, t)) (u.ds (s, t))) s := by
      simpa only [symplectizationHam_def, sub_add_cancel] using
        (hasDerivAt_symplectizationHam_slice u s t).add_const (1 : ℝ)
    rw [hd1.deriv, eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα]
  · exact (hJ.contDiff_sliceEnergy_integrand_of_pde hτ hpde).continuous.comp
      (continuous_const.prodMk continuous_id)
  · exact Real.continuous_exp.comp (continuous_fst.comp (u.slice s).smooth.continuous)
  · intro t
    exact hJ.eval₂_symplectizationOmega_J_self_nonneg t (u (s, t)) (u.ds (s, t))
  · intro _
    exact Real.exp_nonneg _
  · intro t
    have hcs := hJ.eval₂_symplectizationOmega_J_cauchy_schwarz t (u (s, t))
      (u.ds (s, t)) (liouvilleTangent I (u (s, t)))
    rw [hJ.map_liouville t (u (s, t))] at hcs
    have hliouv : (symplectizationOmega I α).eval₂ (u (s, t))
        (liouvilleTangent I (u (s, t))) (symplectizationHamField I α (u (s, t))) =
        Real.exp (u (s, t)).1 := by
      rw [eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα,
        mvfderiv_symplectizationHam_apply, tangentSpaceProdEquiv_liouvilleTangent]
      dsimp only
      rw [ContinuousLinearEquiv.apply_symm_apply, mul_one]
    rw [u.slice_apply]
    rwa [hliouv] at hcs

private lemma tendsto_sqrt_meanValue_add_one_sub_one
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsRabinowitzFlowSol I α J u τ)
    (hen : HasFiniteRabinowitzEnergy I α J u τ) :
    let g : ℝ → ℝ := fun s ↦ Real.sqrt ((u.slice s).meanValue symplectizationHam + 1) - 1
    Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  let Iu : ℝ → ℝ := fun s ↦ (u.slice s).meanValue symplectizationHam + 1
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (Iu s) - 1
  have hIu_pos : ∀ s, 0 < Iu s := fun s ↦ meanValue_symplectizationHam_add_one_pos (u.slice s)
  have hIu_cd : ContDiff ℝ ∞ Iu := by
    have heq : Iu = fun s ↦ ∫ t in (0 : ℝ)..1, Real.exp (u (s, t)).1 :=
      funext fun s ↦ by
        dsimp only [Iu]
        rw [meanValue_symplectizationHam_add_one_eq]
        simp only [SmoothCylinder.slice_apply]
    rw [heq]
    exact (Real.contDiff_exp.comp (contDiff_cylinder_fst u)).parametric_intervalIntegral
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro s
    exact ((Real.contDiffAt_sqrt (hIu_pos s).ne').comp s hIu_cd.contDiffAt).sub contDiffAt_const
  have hg_deriv : ∀ s : ℝ, deriv g s = deriv Iu s / (2 * Real.sqrt (Iu s)) := fun s ↦ by
    have hd := ((Real.hasDerivAt_sqrt (hIu_pos s).ne').comp s
      (hIu_cd.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt).sub_const 1
    change deriv (fun x ↦ Real.sqrt (Iu x) - 1) s = deriv Iu s / (2 * Real.sqrt (Iu s))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hd.deriv
  have hg_memLp : MemLp g 2 (volume : Measure ℝ) := by
    have hdom : MemLp (fun s : ℝ ↦ deriv τ s) 2 (volume : Measure ℝ) :=
      (memLp_two_iff_integrable_sq_norm
        (hsol.smooth_tau.continuous_deriv
          (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).aestronglyMeasurable).mpr
        (by simpa [Real.norm_eq_abs, sq_abs] using hen.integrable_deriv_tau_sq)
    refine hdom.norm.mono' hg_cd.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Real.norm_eq_abs]
    have hs_nn : 0 ≤ Real.sqrt (Iu s) := Real.sqrt_nonneg (Iu s)
    have hmul : (Real.sqrt (Iu s) - 1) * (Real.sqrt (Iu s) + 1) = Iu s - 1 := by
      nlinarith [Real.sq_sqrt (hIu_pos s).le]
    have hdiff : Iu s - 1 = -deriv τ s := by
      dsimp only [Iu]
      linarith [hsol.mean_eq s]
    have habs : |g s| * (Real.sqrt (Iu s) + 1) = |deriv τ s| := by
      rw [← abs_of_pos (by linarith : 0 < Real.sqrt (Iu s) + 1), ← abs_mul, hmul, hdiff, abs_neg]
    have hge1 : 1 ≤ Real.sqrt (Iu s) + 1 := by linarith
    nlinarith [abs_nonneg (g s)]
  have hdg_memLp : MemLp (deriv g) 2 (volume : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq_norm
      (hg_cd.continuous_deriv
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).aestronglyMeasurable).mpr ?_
    refine (hen.integrable_slice.const_mul (1 / 4 : ℝ)).mono'
      ((hg_cd.continuous_deriv
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs, hg_deriv s, div_pow]
    have hden : (2 * Real.sqrt (Iu s)) ^ 2 = 4 * Iu s := by
      nlinarith [Real.sq_sqrt (hIu_pos s).le]
    have h4 : 0 < 4 * Iu s := mul_pos (by norm_num) (hIu_pos s)
    rw [hden, abs_of_nonneg (div_nonneg (sq_nonneg _) h4.le), div_le_iff₀ h4]
    have hbound := deriv_meanValue_add_one_sq_le hα hJ hsol.smooth_tau hsol.pde s
    nlinarith [hIu_pos s]
  have htop_eq : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [htop_eq]
  have hdg0' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [htop_eq]
  let gW1 : W1p (volume : Measure ℝ) ⊤ 2 :=
    W1p.mk (hg0'.toLp g) (hdg0'.toLp (deriv g)) <| by
      have hw := hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
        ((hg_cd.continuous_fderiv
          (by norm_num : (∞ : ℕ∞ω) ≠ 0)).locallyIntegrable.locallyIntegrableOn _)
        (fun x _ ↦ hg_cd.differentiable (by norm_num : (∞ : ℕ∞ω) ≠ 0) x)
      refine (hw.congr_ae hg0'.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [hdg0'.coeFn_toLp] with x hx
      rw [hx]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp
  have hae : (h1ValueL gW1 : ℝ → ℝ) =ᵐ[volume] g := by
    filter_upwards [hg0'.coeFn_toLp.filter_mono (ae_mono htop_eq.ge)] with x hx
    rw [coeFn_h1ValueL, W1p.value_mk]
    exact hx
  have hrep : (h1ContCLM gW1 : ℝ → ℝ) = g :=
    funext fun s ↦ h1ContCLM_eq_of_continuous_ae_eq gW1 hg_cd.continuous hae s
  exact ⟨by simpa only [hrep] using tendsto_h1ContCLM_atTop gW1,
    by simpa only [hrep] using tendsto_h1ContCLM_atBot gW1⟩

/-- **Asymptotic vanishing `lim_{s → +∞} σ_u(s) = 0`** for every `(u, τ) ∈ ℳ₁`. -/
theorem tendsto_shiftAngle_atTop
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsRabinowitzFlowSol I α J u τ)
    (hen : HasFiniteRabinowitzEnergy I α J u τ) :
    Tendsto (shiftAngle I u) atTop (𝓝 0) := by
  have hg := (tendsto_sqrt_meanValue_add_one_sub_one hα hJ hsol hen).1
  have hsqrt : Tendsto (fun s : ℝ ↦ Real.sqrt ((u.slice s).meanValue symplectizationHam + 1))
      atTop (𝓝 1) := by
    simpa using hg.add_const (1 : ℝ)
  have hIu : Tendsto (fun s : ℝ ↦ (u.slice s).meanValue symplectizationHam + 1)
      atTop (𝓝 1) := by
    have hsq := hsqrt.mul hsqrt
    simp only [mul_one] at hsq
    refine hsq.congr fun s ↦ ?_
    exact Real.mul_self_sqrt (meanValue_symplectizationHam_add_one_pos (u.slice s)).le
  have hlog : Tendsto (fun s : ℝ ↦ Real.log ((u.slice s).meanValue symplectizationHam + 1))
      atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hIu
  rw [Real.log_one] at hlog
  have heq : shiftAngle I u =
      fun s : ℝ ↦ -Real.log ((u.slice s).meanValue symplectizationHam + 1) := rfl
  rw [heq]
  simpa using hlog.neg

/-- **Asymptotic vanishing `lim_{s → -∞} σ_u(s) = 0`** for every `(u, τ) ∈ ℳ₁`. -/
theorem tendsto_shiftAngle_atBot
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsRabinowitzFlowSol I α J u τ)
    (hen : HasFiniteRabinowitzEnergy I α J u τ) :
    Tendsto (shiftAngle I u) atBot (𝓝 0) := by
  have hg := (tendsto_sqrt_meanValue_add_one_sub_one hα hJ hsol hen).2
  have hsqrt : Tendsto (fun s : ℝ ↦ Real.sqrt ((u.slice s).meanValue symplectizationHam + 1))
      atBot (𝓝 1) := by
    simpa using hg.add_const (1 : ℝ)
  have hIu : Tendsto (fun s : ℝ ↦ (u.slice s).meanValue symplectizationHam + 1)
      atBot (𝓝 1) := by
    have hsq := hsqrt.mul hsqrt
    simp only [mul_one] at hsq
    refine hsq.congr fun s ↦ ?_
    exact Real.mul_self_sqrt (meanValue_symplectizationHam_add_one_pos (u.slice s)).le
  have hlog : Tendsto (fun s : ℝ ↦ Real.log ((u.slice s).meanValue symplectizationHam + 1))
      atBot (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hIu
  rw [Real.log_one] at hlog
  have heq : shiftAngle I u =
      fun s : ℝ ↦ -Real.log ((u.slice s).meanValue symplectizationHam + 1) := rfl
  rw [heq]
  simpa using hlog.neg

end AsymptoticDecay

/-! ### Construction of `Ψ : ℳ₁ → ℳ₂` -/

section PsiMapConstruction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- Cylinder component `Ψ(u, τ) = (σ_u)_* u` of the forward map `Ψ : ℳ₁ → ℳ₂`. -/
def psiCylinder (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M) :=
  rShiftCylinder I (shiftAngle I u) (contDiff_shiftAngle u) u

omit [FiniteDimensional ℝ E] in
/-- Definitional expansion of `psiCylinder`. -/
theorem psiCylinder_def (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    psiCylinder I u = rShiftCylinder I (shiftAngle I u) (contDiff_shiftAngle u) u := by rfl

variable (I) in
/-- Lagrange multiplier `τ - ∂_s σ_u` of `Ψ(u, τ)`. -/
def psiMultiplier (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ → ℝ) (s : ℝ) : ℝ :=
  τ s - deriv (shiftAngle I u) s

omit [FiniteDimensional ℝ E] in
/-- Definitional expansion of `psiMultiplier`. -/
theorem psiMultiplier_def (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ → ℝ) (s : ℝ) :
    psiMultiplier I u τ s = τ s - deriv (shiftAngle I u) s := by rfl

omit [FiniteDimensional ℝ E] in
/-- **PDE invariance under radial shifts**: if `(u, τ)` solves the first equation of
equation `(3)`, then `(c_* u, τ - ∂_s c)` solves the first equation of equation `(4)` for any
smooth `c : ℝ → ℝ`. -/
theorem IsSFTLikeFamily.rShiftCylinder_pde
    {α : SmoothForm I M ℝ 1} {hα : α.IsContactForm}
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hpde : ∀ s t : ℝ, u.ds (s, t) +
      J t (u (s, t)) (u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))) = 0)
    (s t : ℝ) :
    (rShiftCylinder I c hc u).ds (s, t) +
      J t ((rShiftCylinder I c hc u) (s, t))
        ((rShiftCylinder I c hc u).dt (s, t) -
          (τ s - deriv c s) •
            symplectizationHamField I α ((rShiftCylinder I c hc u) (s, t))) = 0 := by
  let v := rShiftCylinder I c hc u
  have hv_pt : v (s, t) = rShift (c s) (u (s, t)) := rShiftCylinder_apply c hc u (s, t)
  have hds := ds_rShiftCylinder c hc u s t
  have hdt := dt_rShiftCylinder c hc u s t
  have hX : symplectizationHamField I α (rShift (c s) (u (s, t))) =
      rShiftTangent I (c s) (u (s, t)) (symplectizationHamField I α (u (s, t))) :=
    (rShiftTangent_symplectizationHamField α (c s) (u (s, t))).symm
  have hlin1 : (rShiftCylinder I c hc u).dt (s, t) -
      (τ s - deriv c s) • symplectizationHamField I α ((rShiftCylinder I c hc u) (s, t)) =
      rShiftTangent I (c s) (u (s, t))
        (u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))) +
      deriv c s • symplectizationHamField I α (rShift (c s) (u (s, t))) := by
    rw [hdt, hv_pt, hX, map_sub, map_smul, sub_smul]
    abel
  have hJr := hJ.rInvariant t (c s) (u (s, t))
  have hJm := hJ.map_reeb t (rShift (c s) (u (s, t)))
  have hp := hpde s t
  rw [hds, hlin1, hv_pt]
  dsimp only at hJr hJm hp ⊢
  rw [map_add, map_smul, hJr, hJm, add_add_add_comm, ← map_add, hp, map_zero, zero_add,
    smul_neg, add_neg_cancel]

omit [FiniteDimensional ℝ E] in
/-- `(psiCylinder I u, psiMultiplier I u τ)` solves the constrained area gradient flow equation
`(4)` whenever `(u, τ)` solves equation `(3)`. -/
theorem isConstrainedAreaFlowSol_psiMap
    {α : SmoothForm I M ℝ 1} {hα : α.IsContactForm}
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsRabinowitzFlowSol I α J u τ) :
    IsConstrainedAreaFlowSol I α J (psiCylinder I u) (psiMultiplier I u τ) where
  smooth_tau := hsol.smooth_tau.sub (ContDiff.deriv' (contDiff_shiftAngle u))
  pde s t := hJ.rShiftCylinder_pde (shiftAngle I u) (contDiff_shiftAngle u) hsol.pde s t
  mean_zero s := meanValue_symplectizationHam_shiftAngle u s

/-- **Slice energy identity for `v = (σ_u)_* u`**:
`∫₀¹ ω(∂_s v, J_t ∂_s v) dt = e^{σ_u(s)} ∫₀¹ ω(∂_s u, J_t ∂_s u) dt - (σ_u'(s))²`. -/
theorem sliceEnergy_psiCylinder
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ)
    (hpde : ∀ s t : ℝ, u.ds (s, t) +
      J t (u (s, t)) (u.dt (s, t) - τ s • symplectizationHamField I α (u (s, t))) = 0)
    (s : ℝ) :
    symplectizationSliceEnergy I α J (psiCylinder I u) s =
      Real.exp (shiftAngle I u s) * symplectizationSliceEnergy I α J u s -
        (deriv (shiftAngle I u) s) ^ 2 := by
  let c := shiftAngle I u
  let hc := contDiff_shiftAngle u
  let v := psiCylinder I u
  let p := fun t : ℝ ↦ u (s, t)
  let q := fun t : ℝ ↦ rShift (c s) (p t)
  let A : ∀ t : ℝ, TangentSpace (𝓘(ℝ).prod I) (q t) :=
    fun t ↦ rShiftTangent I (c s) (p t) (u.ds (s, t))
  let B : ∀ t : ℝ, TangentSpace (𝓘(ℝ).prod I) (q t) :=
    fun t ↦ deriv c s • liouvilleTangent I (q t)
  let T1 : ℝ → ℝ := fun t ↦ (symplectizationOmega I α).eval₂ (q t) (A t) (J t (q t) (A t))
  let T2 : ℝ → ℝ := fun t ↦
    deriv c s * (symplectizationOmega I α).eval₂ (q t) (A t) (symplectizationHamField I α (q t))
  let T3 : ℝ → ℝ := fun t ↦ (deriv c s) ^ 2 * Real.exp (q t).1
  have hpoint : ∀ t : ℝ,
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t)) (J t (v (s, t)) (v.ds (s, t))) =
      T1 t + 2 * T2 t + T3 t := by
    intro t
    have hv_eq : v (s, t) = q t := rShiftCylinder_apply c hc u (s, t)
    have hds_eq : v.ds (s, t) = A t + B t := ds_rShiftCylinder c hc u s t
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
        rw [ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.id_apply] at h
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
      linarith [hinv, hneg, hskew (symplectizationHamField I α (q t)) (A t)]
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
    rw [hv_eq, hds_eq, hJ_eq]
    simp only [← SmoothForm.bilinFormAt_apply, map_add, map_smul, LinearMap.add_apply,
      smul_eq_mul]
    rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply,
      SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply, mul_add, h3, h4]
    dsimp only [T1, T2]
    ring
  have hT1_eq : ∀ t : ℝ, T1 t = Real.exp (c s) *
      (symplectizationOmega I α).eval₂ (p t) (u.ds (s, t)) (J t (p t) (u.ds (s, t))) := fun t ↦ by
    dsimp only [T1, A]
    have hJr : ((J t).toEndomorphism (q t)) ((rShiftTangent I (c s) (p t)) (u.ds (s, t))) =
        rShiftTangent I (c s) (p t) (((J t).toEndomorphism (p t)) (u.ds (s, t))) :=
      hJ.rInvariant t (c s) (p t) (u.ds (s, t))
    change (symplectizationOmega I α).eval₂ (q t) ((rShiftTangent I (c s) (p t)) (u.ds (s, t)))
        (((J t).toEndomorphism (q t)) ((rShiftTangent I (c s) (p t)) (u.ds (s, t)))) =
      Real.exp (c s) * (symplectizationOmega I α).eval₂ (p t) (u.ds (s, t))
        (((J t).toEndomorphism (p t)) (u.ds (s, t)))
    rw [hJr, eval₂_symplectizationOmega_rShiftTangent]
  have hT2_rel : ∀ t : ℝ,
      (symplectizationOmega I α).eval₂ (q t) (A t) (symplectizationHamField I α (q t)) =
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
          (symplectizationHamField I α (v (s, t))) -
        deriv c s * Real.exp (q t).1 := fun t ↦ by
    have hv_eq : v (s, t) = q t := rShiftCylinder_apply c hc u (s, t)
    have hds_eq : v.ds (s, t) = A t + B t := ds_rShiftCylinder c hc u s t
    rw [hv_eq, hds_eq]
    simp only [← SmoothForm.bilinFormAt_apply, map_add, LinearMap.add_apply]
    rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply]
    have hB_xh : (symplectizationOmega I α).eval₂ (q t) (B t) (symplectizationHamField I α (q t)) =
        deriv c s * Real.exp (q t).1 := by
      dsimp only [B]
      rw [← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        SmoothForm.bilinFormAt_apply,
        eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα,
        mvfderiv_symplectizationHam_apply, tangentSpaceProdEquiv_liouvilleTangent]
      dsimp only
      rw [ContinuousLinearEquiv.apply_symm_apply, mul_one]
    linarith
  have hzero_deriv : ∫ t in (0 : ℝ)..1,
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
        (symplectizationHamField I α (v (s, t))) = 0 := by
    have hd := hasDerivAt_meanValue_symplectizationHam_add_one hα v s
    have hconst : (fun σ : ℝ ↦ (v.slice σ).meanValue symplectizationHam + 1) =
        fun _ : ℝ ↦ (1 : ℝ) := funext fun σ ↦ by
      dsimp only [v, psiCylinder]
      rw [meanValue_symplectizationHam_shiftAngle u σ, zero_add]
    rw [hconst] at hd
    have h0 := (hasDerivAt_const s (1 : ℝ)).unique hd
    exact h0.symm
  have hexp_int : ∫ t in (0 : ℝ)..1, Real.exp (q t).1 = 1 := by
    have h1 := meanValue_symplectizationHam_add_one_eq (v.slice s)
    dsimp only [v, psiCylinder] at h1
    rw [meanValue_symplectizationHam_shiftAngle u s, zero_add] at h1
    simpa only [SmoothCylinder.slice_apply, rShiftCylinder_apply] using h1.symm
  have hT2_cont : Continuous (fun t : ℝ ↦
      (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
        (symplectizationHamField I α (v (s, t)))) := by
    have hcd : ContDiff ℝ ∞ (fun w : ℝ × ℝ ↦ Real.exp (v w).1) :=
      Real.contDiff_exp.comp (contDiff_cylinder_fst v)
    have hfd :=
      (contDiff_one_iff_fderiv.mp (hcd.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))).2
    have hlin : Continuous (fun t : ℝ ↦
        (fderiv ℝ (fun w : ℝ × ℝ ↦ Real.exp (v w).1) (s, t)) ((1 : ℝ), (0 : ℝ))) :=
      hfd.comp (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const
    refine hlin.congr fun t ↦ ?_
    have hd1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (v (σ, t)).1)
        (mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) (v (s, t)) (v.ds (s, t))) s := by
      simpa only [symplectizationHam_def, sub_add_cancel] using
        (hasDerivAt_symplectizationHam_slice v s t).add_const (1 : ℝ)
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
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (q t).1) := by
    have hq_eq : (fun t : ℝ ↦ Real.exp (q t).1) = fun t : ℝ ↦ Real.exp ((v.slice s) t).1 :=
      funext fun t ↦ by
        rw [SmoothCylinder.slice_apply]
        dsimp only [v, psiCylinder, q, p, c]
        rw [rShiftCylinder_apply]
    rw [hq_eq]
    exact Real.continuous_exp.comp (continuous_fst.comp (v.slice s).smooth.continuous)
  have hT1_cont : Continuous T1 := by
    have hT1_eq' : T1 = fun t ↦ Real.exp (c s) *
        (symplectizationOmega I α).eval₂ (u (s, t)) (u.ds (s, t)) (J t (u (s, t)) (u.ds (s, t))) :=
      funext hT1_eq
    rw [hT1_eq']
    exact continuous_const.mul
      ((hJ.contDiff_sliceEnergy_integrand_of_pde hτ hpde).continuous.comp
        (continuous_const.prodMk continuous_id))
  have hT2_int : ∫ t in (0 : ℝ)..1, T2 t = -(deriv c s) ^ 2 := by
    have hcongr : ∀ t : ℝ, T2 t =
        deriv c s * (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
          (symplectizationHamField I α (v (s, t))) -
        (deriv c s) ^ 2 * Real.exp (q t).1 := fun t ↦ by
      dsimp only [T2]
      rw [hT2_rel t]
      ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hcongr t,
      intervalIntegral.integral_sub
        ((hT2_cont.const_mul _).intervalIntegrable 0 1)
        ((hexp_cont.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hzero_deriv, hexp_int]
    ring
  have hT3_int : ∫ t in (0 : ℝ)..1, T3 t = (deriv c s) ^ 2 := by
    dsimp only [T3]
    rw [intervalIntegral.integral_const_mul, hexp_int, mul_one]
  have hT1_int : ∫ t in (0 : ℝ)..1, T1 t =
      Real.exp (c s) * symplectizationSliceEnergy I α J u s := by
    rw [symplectizationSliceEnergy_def, intervalIntegral.integral_congr fun t _ ↦ hT1_eq t,
      intervalIntegral.integral_const_mul]
  have hT2_fun_cont : Continuous T2 := by
    have hcongr : T2 = fun t : ℝ ↦
        deriv c s * (symplectizationOmega I α).eval₂ (v (s, t)) (v.ds (s, t))
          (symplectizationHamField I α (v (s, t))) -
        (deriv c s) ^ 2 * Real.exp (q t).1 := funext fun t ↦ by
      dsimp only [T2]
      rw [hT2_rel t]
      ring
    rw [hcongr]
    exact (continuous_const.mul hT2_cont).sub (continuous_const.mul hexp_cont)
  have hT3_fun_cont : Continuous T3 := continuous_const.mul hexp_cont
  have h12_int : IntervalIntegrable (fun t ↦ T1 t + 2 * T2 t) volume 0 1 :=
    (hT1_cont.add (continuous_const.mul hT2_fun_cont)).intervalIntegrable 0 1
  have h1_int : IntervalIntegrable T1 volume 0 1 := hT1_cont.intervalIntegrable 0 1
  have h2_int : IntervalIntegrable (fun t ↦ 2 * T2 t) volume 0 1 :=
    (continuous_const.mul hT2_fun_cont).intervalIntegrable 0 1
  have h3_int : IntervalIntegrable T3 volume 0 1 := hT3_fun_cont.intervalIntegrable 0 1
  rw [symplectizationSliceEnergy_def, intervalIntegral.integral_congr fun t _ ↦ hpoint t,
    intervalIntegral.integral_add h12_int h3_int,
    intervalIntegral.integral_add h1_int h2_int,
    intervalIntegral.integral_const_mul, hT1_int, hT2_int, hT3_int]
  ring

/-- Finite energy `E(Ψ(u, τ)) < ∞` for every `(u, τ) ∈ ℳ₁`. -/
theorem hasFiniteConstrainedAreaEnergy_psiMap
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    {u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)} {τ : ℝ → ℝ}
    (hsol : IsRabinowitzFlowSol I α J u τ)
    (hen : HasFiniteRabinowitzEnergy I α J u τ) :
    HasFiniteConstrainedAreaEnergy I α J (psiCylinder I u) where
  integrable_slice := by
    have htop := tendsto_shiftAngle_atTop hα hJ hsol hen
    have hbot := tendsto_shiftAngle_atBot hα hJ hsol hen
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let R : ℝ := max (max |R₁| |R₂|) 1
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      (contDiff_shiftAngle u).continuous.continuousOn
    let C : ℝ := max M₀ 1
    have hbound : ∀ s : ℝ, shiftAngle I u s ≤ C := by
      intro s
      by_cases hs : s ∈ Icc (-R) R
      · have hb := hM₀ s hs
        rw [Real.norm_eq_abs] at hb
        exact (le_abs_self _).trans (hb.trans (le_max_left _ _))
      · have habs : R < |s| := not_le.mp fun hle ↦ hs (mem_Icc.mpr (abs_le.mp hle))
        rcases le_abs.mp habs.le with hge | hle
        · have hR₁_le : R₁ ≤ s :=
            (le_abs_self R₁).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hge))
          have hb := hR₁ s hR₁_le
          rw [Real.dist_eq, sub_zero, abs_lt] at hb
          linarith [le_max_right M₀ 1]
        · have hs_le_R₂ : s ≤ R₂ := by
            have h1 : |R₂| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
            linarith [neg_abs_le R₂]
          have hb := hR₂ s hs_le_R₂
          rw [Real.dist_eq, sub_zero, abs_lt] at hb
          linarith [le_max_right M₀ 1]
    have hsol_v := isConstrainedAreaFlowSol_psiMap hJ hsol
    have hcont_v : Continuous (symplectizationSliceEnergy I α J (psiCylinder I u)) :=
      (hJ.contDiff_sliceEnergy_of_pde hsol_v.smooth_tau hsol_v.pde).continuous
    refine (hen.integrable_slice.const_mul (Real.exp C)).mono' hcont_v.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hnn : 0 ≤ symplectizationSliceEnergy I α J (psiCylinder I u) s := by
      rw [symplectizationSliceEnergy_def]
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
      exact hJ.eval₂_symplectizationOmega_J_self_nonneg t _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn,
      sliceEnergy_psiCylinder hα hJ hsol.smooth_tau hsol.pde s]
    have hslice_nn : 0 ≤ symplectizationSliceEnergy I α J u s := by
      rw [symplectizationSliceEnergy_def]
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
      exact hJ.eval₂_symplectizationOmega_J_self_nonneg t _ _
    have hexp_le : Real.exp (shiftAngle I u s) ≤ Real.exp C :=
      Real.exp_le_exp.mpr (hbound s)
    nlinarith [sq_nonneg (deriv (shiftAngle I u) s)]

variable (I) in
/-- **The forward map `Ψ : ℳ₁ → ℳ₂`** sending `(u, τ)` to `((σ_u)_* u, τ - ∂_s σ_u)`. -/
def psiMap {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (x : ModuliSpace1 I α J) : ModuliSpace2 I α J where
  v := psiCylinder I x.u
  τ := psiMultiplier I x.u x.τ
  isSol := isConstrainedAreaFlowSol_psiMap hJ x.isSol
  finiteEnergy := hasFiniteConstrainedAreaEnergy_psiMap hα hJ x.isSol x.finiteEnergy

@[simp]
theorem psiMap_v {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (x : ModuliSpace1 I α J) :
    (psiMap I hα hJ x).v = psiCylinder I x.u := by rfl

@[simp]
theorem psiMap_τ {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (x : ModuliSpace1 I α J) :
    (psiMap I hα hJ x).τ = psiMultiplier I x.u x.τ := by rfl

end PsiMapConstruction

attribute [nolint defsWithUnderscore]
  shiftAngle
  psiCylinder
  psiMultiplier
  psiMap

end Papers.arxiv_2202_00281

