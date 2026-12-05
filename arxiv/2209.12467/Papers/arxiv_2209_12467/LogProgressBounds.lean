/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v1),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.FisherSnedecor.ChiSquared
import TauCeti.Probability.Distributions.FisherSnedecor.Moments
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Log-Progress Exponential and Moment Bounds for the (1+1)-ES

Establishes the Gaussian orthogonal-projection F-distribution ratio bound, Lemma 3
(`lemma:variancebound`), its `L¹`/`L²` moment corollaries, and the norm-ratio bounds used in
Theorem 2 (`thm:lowerconvergencerate`) of Morinaga, Fukuchi, Sakuma, and Akimoto
(`arXiv:2209.12467v1`).

## Main declarations
- `ae_add_smul_ne_zero`, `ae_norm_sq_sub_inner_sq_pos`, `integrable_proj_ratio_stdGaussian`,
  `integral_proj_ratio_stdGaussian`: orthogonal-projection F-distribution ratio bounds (`3 < d`).
- `logProgress`, `logProgress_def`, `logProgress_eq_min`, `log_esNext_div_eq_logProgress`,
  `measurable_logProgress`: one-step logarithmic progress and characterizations.
- `integrable_exp_abs_logProgress`, `lemma_variancebound`, `integrable_abs_logProgress`,
  `integrable_logProgress`, `integral_abs_logProgress_le`, `integrable_sq_logProgress`,
  `integral_sq_logProgress_le`: Lemma 3 (`lemma:variancebound`) and its `L¹`/`L²` corollaries.
- `min_log_norm_ratio_le_log_esNext_norm_div`, `integrable_min_log_norm_ratio`,
  `integral_min_log_norm_ratio_ge`, `integrable_sq_min_log_norm_ratio`,
  `integral_sq_min_log_norm_ratio_le`: Akimoto et al. (2022) Lemma 4.6 and `L²` norm-ratio bound.

## Source correspondence (`template.tex`, `arXiv:2209.12467v1`)
- Lemma 3 (`lemma:variancebound`, L665–677; Appendix proof `apdx:lemma:variancebound`, L2665–2759)
- Theorem 2 (`thm:lowerconvergencerate`, L2127–2160) norm-ratio expectation and variance bounds

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

variable {d : ℕ}

/-! ### Elementary Helpers -/

private lemma norm_inv_smul_eq_one {m : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0) :
    ‖‖m‖⁻¹ • m‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hm)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]

private lemma sq_le_two_mul_exp_abs_sub_one (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp |x| - 1) := by
  have h3 := Real.sum_le_exp_of_nonneg (abs_nonneg x) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h3
  linarith [abs_nonneg x]

/-! ### Orthogonal-Projection Chi-Squared and F-Distribution Ratio Bounds -/

private lemma norm_sq_starProjection_span_unit {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖(Submodule.span ℝ {u}).starProjection z‖ ^ 2 = ⟪u, z⟫_ℝ ^ 2 := by
  rw [show (Submodule.span ℝ {u}).starProjection z = ⟪u, z⟫_ℝ • u by
    simpa [hu] using Submodule.starProjection_singleton (𝕜 := ℝ) (v := u) z,
    norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]

private lemma norm_sq_starProjection_orth_unit {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖(Submodule.span ℝ {u})ᗮ.starProjection z‖ ^ 2 = ‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2 := by
  linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection z (Submodule.span ℝ {u}),
    norm_sq_starProjection_span_unit hu z]

private lemma hasLaw_inner_sq_stdGaussian {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫_ℝ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 1) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hfr : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 :=
    finrank_span_singleton (by intro h0; rw [h0, norm_zero] at hu; norm_num at hu)
  have hmap := (Submodule.span ℝ {u}).map_norm_sq_starProjection_stdGaussian
  rw [hfr, Nat.cast_one, show (fun z ↦ ‖(Submodule.span ℝ {u}).starProjection z‖ ^ 2) =
    fun z ↦ ⟪u, z⟫_ℝ ^ 2 from funext (norm_sq_starProjection_span_unit hu)] at hmap
  exact ⟨by fun_prop, hmap⟩

private lemma hasLaw_orth_norm_sq_stdGaussian (hd : 1 ≤ d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 1))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hfr : Module.finrank ℝ (Submodule.span ℝ {u})ᗮ = d - 1 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 :=
      finrank_span_singleton (by intro h0; rw [h0, norm_zero] at hu; norm_num at hu)
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
    rw [h1, finrank_euclideanSpace_fin] at hsum; omega
  have hmap := (Submodule.span ℝ {u})ᗮ.map_norm_sq_starProjection_stdGaussian
  rw [hfr, Nat.cast_sub hd, Nat.cast_one, show (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖(Submodule.span ℝ {u})ᗮ.starProjection z‖ ^ 2) = fun z ↦ ‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2 from
    funext (norm_sq_starProjection_orth_unit hu)] at hmap
  exact ⟨by fun_prop, hmap⟩

private lemma hasLaw_scaled_proj_ratio_stdGaussian (hd : 1 < d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦
        ((d : ℝ) - 1) * (⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)))
      (TauCeti.Probability.fisherSnedecorMeasure 1 ((d : ℝ) - 1))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let K : Bool → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun b ↦ if b then Submodule.span ℝ {u} else (Submodule.span ℝ {u})ᗮ
  have hK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij; cases i <;> cases j
    · exact (hij rfl).elim
    · exact (Submodule.isOrtho_orthogonal_right (Submodule.span ℝ {u})).symm
    · exact Submodule.isOrtho_orthogonal_right (Submodule.span ℝ {u})
    · exact (hij rfl).elim
  have hind := (TauCeti.Probability.iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian K hK)
    |>.indepFun (by decide : true ≠ false)
  rw [show (fun z ↦ ‖(K true).orthogonalProjectionOnto z‖ ^ 2) = fun z ↦ ⟪u, z⟫_ℝ ^ 2 from
      funext fun z ↦ by
        rw [← Submodule.norm_coe, ← Submodule.starProjection_apply]
        exact norm_sq_starProjection_span_unit hu z,
    show (fun z ↦ ‖(K false).orthogonalProjectionOnto z‖ ^ 2) =
        fun z ↦ ‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2 from funext fun z ↦ by
      rw [← Submodule.norm_coe, ← Submodule.starProjection_apply]
      exact norm_sq_starProjection_orth_unit hu z] at hind
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [Nat.one_lt_cast (α := ℝ).mpr hd]
  have hF := TauCeti.Probability.hasLaw_fisherSnedecor_of_chiSquared one_pos hd1 hind
    (hasLaw_inner_sq_stdGaussian hu) (hasLaw_orth_norm_sq_stdGaussian (by omega) hu)
  rwa [show (fun z : EuclideanSpace ℝ (Fin d) ↦
      ⟪u, z⟫_ℝ ^ 2 / 1 / ((‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2) / ((d : ℝ) - 1))) =
      fun z ↦ ((d : ℝ) - 1) * (⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)) from funext fun z ↦ by
    by_cases h0 : ‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2 = 0
    · simp [h0]
    · field_simp [h0, hd1.ne']] at hF

private lemma proj_ratio_eq_inv_mul {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)) =
      fun z ↦ c⁻¹ * (c * (⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2))) :=
  funext fun _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- For any `0 < d`, `m ∈ ℝ^d`, and `σ > 0`, a standard Gaussian perturbation `m + σ • z`
almost surely avoids the origin. -/
lemma ae_add_smul_ne_zero (hd : 0 < d) (m : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)), m + σ • z ≠ 0 := by
  have hnull : NullSingletonClass (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine IsGaussian.nullSingletonClass fun x hx ↦ ?_
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hcf := congrArg (fun μ ↦ ‖charFun μ e‖) hx
    rw [charFun_stdGaussian, charFun_dirac, show ‖e‖ = 1 by simp [e], Complex.ofReal_one, one_pow,
      show (-1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal,
      show ‖Complex.exp ((⟪x, e⟫_ℝ : ℂ) * Complex.I)‖ = 1 by simp [mul_comm]] at hcf
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) < 0)]
  filter_upwards [Measure.ae_ne (stdGaussian (EuclideanSpace ℝ (Fin d))) (-(σ⁻¹ • m))] with z hz h0
  exact hz (by rw [← one_smul ℝ z, ← inv_mul_cancel₀ hσ.ne', mul_smul,
    eq_neg_of_add_eq_zero_right h0, smul_neg])

/-- For `1 < d` and any unit vector `u ∈ ℝ^d`, the squared orthogonal complement norm
`‖z‖^2 - ⟪u, z⟫^2` is almost surely positive under the standard Gaussian law. -/
lemma ae_norm_sq_sub_inner_sq_pos (hd : 1 < d) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)), 0 < ‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [Nat.one_lt_cast (α := ℝ).mpr hd]
  have hlaw := hasLaw_orth_norm_sq_stdGaussian (by omega) hu
  exact (ae_map_iff hlaw.aemeasurable measurableSet_Ioi).mp
    (hlaw.map_eq.symm ▸ TauCeti.Probability.ae_pos_chiSquaredMeasure hd1)

/-- For `3 < d` and any unit vector `u ∈ ℝ^d`, the projection ratio
`⟪u, z⟫^2 / (‖z‖^2 - ⟪u, z⟫^2)` is integrable under the standard Gaussian law. -/
lemma integrable_proj_ratio_stdGaussian (hd : 3 < d) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    Integrable (fun z ↦ ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hd3 : (3 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hF := hasLaw_scaled_proj_ratio_stdGaussian (by omega) hu
  have hint : Integrable id (TauCeti.Probability.fisherSnedecorMeasure 1 ((d : ℝ) - 1)) :=
    (TauCeti.Probability.integrable_id_fisherSnedecorMeasure_iff one_pos hd1).mpr (by linarith)
  rw [← hF.map_eq] at hint; rw [proj_ratio_eq_inv_mul hd1.ne' u]
  exact ((integrable_map_measure aestronglyMeasurable_id hF.aemeasurable).mp hint).const_mul _

/-- For `3 < d` and any unit vector `u ∈ ℝ^d`, the expectation of the projection ratio
`⟪u, z⟫^2 / (‖z‖^2 - ⟪u, z⟫^2)` under the standard Gaussian law equals `1 / (d - 3)`. -/
lemma integral_proj_ratio_stdGaussian (hd : 3 < d) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∫ z, ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      1 / ((d : ℝ) - 3) := by
  have hd3 : (3 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hF := hasLaw_scaled_proj_ratio_stdGaussian (by omega) hu
  have hmap := integral_map hF.aemeasurable (aestronglyMeasurable_id : AEStronglyMeasurable id _)
  simp only [id_eq] at hmap
  rw [hF.map_eq, TauCeti.Probability.integral_id_fisherSnedecorMeasure one_pos (by linarith)]
    at hmap
  rw [proj_ratio_eq_inv_mul hd1.ne' u, integral_const_mul, ← hmap,
    show (d : ℝ) - 1 - 2 = (d : ℝ) - 3 by ring]
  field_simp [hd1.ne', (by linarith : (d : ℝ) - 3 ≠ 0)]

/-! ### Log-Progress and Lemma 3 (`lemma:variancebound`) -/

/-- One-step logarithmic objective progress
`log (f (m + σ z) / f m) · 𝟙_{f (m + σ z) ≤ f m}` of the (1+1)-ES. -/
noncomputable def logProgress (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (f (θ.1 + esSigma θ • z) / f θ.1) *
    Set.indicator {z | f (θ.1 + esSigma θ • z) ≤ f θ.1} 1 z

/-- Definitional equation for `logProgress`. -/
lemma logProgress_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d)
    (z : EuclideanSpace ℝ (Fin d)) :
    logProgress f θ z = Real.log (f (θ.1 + esSigma θ • z) / f θ.1) *
      Set.indicator {z | f (θ.1 + esSigma θ • z) ≤ f θ.1} 1 z := by rfl

/-- When `f (m + σ z) > 0` and `f m > 0`, `logProgress f θ z = min (log (f (m + σ z) / f m)) 0`. -/
lemma logProgress_eq_min {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ESState d}
    {z : EuclideanSpace ℝ (Fin d)} (hfz : 0 < f (θ.1 + esSigma θ • z)) (hfm : 0 < f θ.1) :
    logProgress f θ z = min (Real.log (f (θ.1 + esSigma θ • z) / f θ.1)) 0 := by
  rw [logProgress_def]; by_cases hle : f (θ.1 + esSigma θ • z) ≤ f θ.1
  · rw [Set.indicator_of_mem hle, Pi.one_apply, mul_one]
    exact (min_eq_left (Real.log_nonpos (div_nonneg hfz.le hfm.le) ((div_le_one hfm).mpr hle))).symm
  · rw [Set.indicator_of_notMem hle, mul_zero]
    exact (min_eq_right (Real.log_nonneg ((one_le_div hfm).mpr (lt_of_not_ge hle).le))).symm

/-- `log (f (esNext p f θ z).1 / f θ.1) = logProgress f θ z` whenever `f θ.1 ≠ 0`. -/
lemma log_esNext_div_eq_logProgress (p : ESParams) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ESState d} (hfm : f θ.1 ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    Real.log (f (esNext p f θ z).1 / f θ.1) = logProgress f θ z := by
  rw [esNext_fst, logProgress_def]; split_ifs with h
  · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem h, mul_zero, div_self hfm, Real.log_one]

/-- Measurability of `z ↦ logProgress f θ z` for any measurable objective `f`. -/
lemma measurable_logProgress {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (θ : ESState d) : Measurable (logProgress f θ) := by
  rw [show logProgress f θ = fun z ↦ Real.log (f (θ.1 + esSigma θ • z) / f θ.1) *
      Set.indicator {w | f (θ.1 + esSigma θ • w) ≤ f θ.1} 1 z from funext (logProgress_def f θ)]
  have hfc : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ f (θ.1 + esSigma θ • z)) :=
    hf.comp (by fun_prop)
  exact (Real.measurable_log.comp (hfc.div_const _)).mul
    (measurable_const.indicator (measurableSet_le hfc measurable_const))

private lemma norm_sq_add_smul_ge_orth_ratio {m z : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0) (σ : ℝ)
    (hz : 0 < ‖z‖ ^ 2 - ⟪‖m‖⁻¹ • m, z⟫_ℝ ^ 2) :
    (‖z‖ ^ 2 - ⟪‖m‖⁻¹ • m, z⟫_ℝ ^ 2) / ‖z‖ ^ 2 ≤ ‖m + σ • z‖ ^ 2 / ‖m‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin d) := ‖m‖⁻¹ • m
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hz_pos : 0 < ‖z‖ ^ 2 := by linarith [sq_nonneg ⟪u, z⟫_ℝ]
  have hinner : ⟪m, z⟫_ℝ = ‖m‖ * ⟪u, z⟫_ℝ := by
    simp only [u, real_inner_smul_left]; field_simp [hm_pos.ne']
  have hexp : ‖m + σ • z‖ ^ 2 = ‖m‖ ^ 2 + 2 * σ * ‖m‖ * ⟪u, z⟫_ℝ + σ ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hinner, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  rw [div_le_div_iff₀ hz_pos (sq_pos_of_pos hm_pos), hexp]
  nlinarith [sq_nonneg (σ * ‖z‖ ^ 2 + ‖m‖ * ⟪u, z⟫_ℝ)]

private lemma ae_exp_abs_logProgress_le {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 1 < d)
    (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)),
      Real.exp |logProgress f θ z| ≤
        (U / L) * (1 + ⟪‖θ.1‖⁻¹ • θ.1, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪‖θ.1‖⁻¹ • θ.1, z⟫_ℝ ^ 2)) := by
  let u : EuclideanSpace ℝ (Fin d) := ‖θ.1‖⁻¹ • θ.1
  have hm : θ.1 ≠ 0 := mem_esStateZero.mp hθ
  have hm_pos : 0 < ‖θ.1‖ := norm_pos_iff.mpr hm
  filter_upwards [ae_add_smul_ne_zero (by omega) θ.1 (esSigma_pos θ),
    ae_norm_sq_sub_inner_sq_pos hd (norm_inv_smul_eq_one hm)] with z hmz hden
  have hz_pos : 0 < ‖z‖ ^ 2 := by linarith [sq_nonneg ⟪u, z⟫_ℝ]
  have hL := hf.L_pos; have hU := hf.U_pos
  have hratio_f : (L / U) * (‖θ.1 + esSigma θ • z‖ ^ 2 / ‖θ.1‖ ^ 2) ≤
      f (θ.1 + esSigma θ • z) / f θ.1 := by
    rw [le_div_iff₀ (hf.pos_of_ne_zero _ hm)]
    have hmul := mul_le_mul_of_nonneg_left (hf.le_half_U_mul_norm_sq θ.1)
      (by positivity : 0 ≤ (L / U) * (‖θ.1 + esSigma θ • z‖ ^ 2 / ‖θ.1‖ ^ 2))
    have halg : (L / U) * (‖θ.1 + esSigma θ • z‖ ^ 2 / ‖θ.1‖ ^ 2) * (U / 2 * ‖θ.1‖ ^ 2) =
        L / 2 * ‖θ.1 + esSigma θ • z‖ ^ 2 := by field_simp [hU.ne', hm_pos.ne']
    linarith [hf.half_L_mul_norm_sq_le (θ.1 + esSigma θ • z)]
  let c : ℝ := (L / U) * ((‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2) / ‖z‖ ^ 2)
  have hc_pos : 0 < c := mul_pos (div_pos hL hU) (div_pos hden hz_pos)
  have hc_le_one : c ≤ 1 := by
    have h1 : L / U ≤ 1 := (div_le_one hU).mpr hf.L_le_U
    have h2 : (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2) / ‖z‖ ^ 2 ≤ 1 :=
      (div_le_one hz_pos).mpr (by linarith [sq_nonneg ⟪u, z⟫_ℝ])
    nlinarith [div_nonneg hL.le hU.le, div_nonneg hden.le hz_pos.le]
  have hc_le_f : c ≤ f (θ.1 + esSigma θ • z) / f θ.1 :=
    (mul_le_mul_of_nonneg_left (norm_sq_add_smul_ge_orth_ratio hm (esSigma θ) hden)
      (div_nonneg hL.le hU.le)).trans hratio_f
  have habs : |logProgress f θ z| ≤ -Real.log c := by
    rw [logProgress_eq_min (hf.pos_of_ne_zero _ hmz) (hf.pos_of_ne_zero _ hm),
      abs_of_nonpos (min_le_right _ _)]
    linarith [le_min (Real.log_le_log hc_pos hc_le_f) (Real.log_nonpos hc_pos.le hc_le_one)]
  calc
    Real.exp |logProgress f θ z| ≤ c⁻¹ := by
      rw [← Real.exp_log hc_pos, ← Real.exp_neg]; exact Real.exp_le_exp.mpr habs
    _ = (U / L) * (1 + ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)) := by
      simp only [c, mul_inv, inv_div]; rw [one_add_div hden.ne']; ring

section Lemma3

variable {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Integrability of `exp |logProgress f θ z|` under the standard Gaussian law for `3 < d`
and `f` satisfying Assumption 1 (prerequisite for Lemma 3). -/
lemma integrable_exp_abs_logProgress (hd : 3 < d) (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    Integrable (fun z ↦ Real.exp |logProgress f θ z|) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hu := norm_inv_smul_eq_one (mem_esStateZero.mp hθ)
  refine (((integrable_const (1 : ℝ)).add (integrable_proj_ratio_stdGaussian hd hu)).const_mul
    (U / L)).mono' ((Real.continuous_exp.measurable.comp (continuous_abs.measurable.comp
      (measurable_logProgress hf.measurable θ))).aestronglyMeasurable) ?_
  filter_upwards [ae_exp_abs_logProgress_le (by omega) hf hθ] with z hz
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **Lemma 3 (`lemma:variancebound`)**: Under Assumption 1 and `3 < d`, for every `θ ∈ Θ_0`,
`𝔼[exp |logProgress f θ z|] ≤ (U / L) * (1 + 1 / (d - 3))`. -/
lemma lemma_variancebound (hd : 3 < d) (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    ∫ z, Real.exp |logProgress f θ z| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      (U / L) * (1 + 1 / ((d : ℝ) - 3)) := by
  have hu := norm_inv_smul_eq_one (mem_esStateZero.mp hθ)
  have hle := integral_mono_ae (integrable_exp_abs_logProgress hd hf hθ)
    (((integrable_const (1 : ℝ)).add (integrable_proj_ratio_stdGaussian hd hu)).const_mul (U / L))
    (ae_exp_abs_logProgress_le (by omega) hf hθ)
  dsimp only [Pi.add_apply] at hle
  rwa [integral_const_mul, integral_add (integrable_const 1)
    (integrable_proj_ratio_stdGaussian hd hu), integral_const, probReal_univ, one_smul,
    integral_proj_ratio_stdGaussian hd hu] at hle

/-- Integrability of `|logProgress f θ z|` under Assumption 1 and `3 < d`. -/
lemma integrable_abs_logProgress (hd : 3 < d) (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    Integrable (fun z ↦ |logProgress f θ z|) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ((integrable_exp_abs_logProgress hd hf hθ).sub (integrable_const (1 : ℝ))).mono'
    (continuous_abs.measurable.comp (measurable_logProgress hf.measurable θ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.sub_apply]; rw [Real.norm_of_nonneg (abs_nonneg _)]
  linarith [Real.add_one_le_exp |logProgress f θ z|]

/-- Integrability of `logProgress f θ` under Assumption 1 and `3 < d`. -/
lemma integrable_logProgress (hd : 3 < d) (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    Integrable (logProgress f θ) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (integrable_norm_iff (measurable_logProgress hf.measurable θ).aestronglyMeasurable).mp
    (by simpa only [Real.norm_eq_abs] using integrable_abs_logProgress hd hf hθ)

/-- First absolute moment bound on `logProgress` from Lemma 3:
`𝔼[|logProgress f θ z|] ≤ (U / L) * (1 + 1 / (d - 3)) - 1`. -/
lemma integral_abs_logProgress_le (hd : 3 < d) (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    ∫ z, |logProgress f θ z| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      (U / L) * (1 + 1 / ((d : ℝ) - 3)) - 1 := by
  have h1 := integral_mono (integrable_abs_logProgress hd hf hθ)
    ((integrable_exp_abs_logProgress hd hf hθ).sub (integrable_const (1 : ℝ)))
    (fun z ↦ by dsimp only [Pi.sub_apply]; linarith [Real.add_one_le_exp |logProgress f θ z|])
  dsimp only [Pi.sub_apply] at h1
  rw [integral_sub (integrable_exp_abs_logProgress hd hf hθ) (integrable_const 1),
    integral_const, probReal_univ, one_smul] at h1
  linarith [lemma_variancebound hd hf hθ]

/-- Integrability of `(logProgress f θ z)^2` under Assumption 1 and `3 < d`. -/
lemma integrable_sq_logProgress (hd : 3 < d) (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    Integrable (fun z ↦ (logProgress f θ z) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (((integrable_exp_abs_logProgress hd hf hθ).sub (integrable_const (1 : ℝ))).const_mul 2)
    |>.mono' ((measurable_logProgress hf.measurable θ).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_two_mul_exp_abs_sub_one (logProgress f θ z)

/-- Second moment bound on `logProgress` from Lemma 3:
`𝔼[(logProgress f θ z)^2] ≤ 2 * ((U / L) * (1 + 1 / (d - 3)) - 1)`. -/
lemma integral_sq_logProgress_le (hd : 3 < d) (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    ∫ z, (logProgress f θ z) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      2 * ((U / L) * (1 + 1 / ((d : ℝ) - 3)) - 1) := by
  have h1 := integral_mono (integrable_sq_logProgress hd hf hθ)
    (((integrable_exp_abs_logProgress hd hf hθ).sub (integrable_const (1 : ℝ))).const_mul 2)
    (fun z ↦ sq_le_two_mul_exp_abs_sub_one (logProgress f θ z))
  dsimp only [Pi.sub_apply] at h1
  rw [integral_const_mul, integral_sub (integrable_exp_abs_logProgress hd hf hθ)
    (integrable_const 1), integral_const, probReal_univ, one_smul] at h1
  linarith [lemma_variancebound hd hf hθ]

end Lemma3

/-! ### Norm-Ratio Expectation and `L²` Bounds (Akimoto et al. 2022, Lemma 4.6) -/

/-- Lower bound comparing one-step log-norm progress under any objective `f` to
`min (log (‖m + σ z‖ / ‖m‖)) 0`. -/
lemma min_log_norm_ratio_le_log_esNext_norm_div (p : ESParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    (z : EuclideanSpace ℝ (Fin d)) :
    min (Real.log (‖θ.1 + esSigma θ • z‖ / ‖θ.1‖)) 0 ≤
      Real.log (‖(esNext p f θ z).1‖ / ‖θ.1‖) := by
  rw [esNext_fst]; split_ifs
  · exact min_le_left _ _
  · rw [div_self (norm_ne_zero_iff.mpr (mem_esStateZero.mp hθ)), Real.log_one]
    exact min_le_right _ _

private lemma two_mul_neg_min_log_norm_ratio_le {m z : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) (hden : 0 < ‖z‖ ^ 2 - ⟪‖m‖⁻¹ • m, z⟫_ℝ ^ 2) :
    2 * (-min (Real.log (‖m + σ • z‖ / ‖m‖)) 0) ≤
      Set.indicator {w : EuclideanSpace ℝ (Fin d) | ⟪‖m‖⁻¹ • m, w⟫_ℝ ≤ 0}
        (fun w ↦ Real.log (1 + ⟪‖m‖⁻¹ • m, w⟫_ℝ ^ 2 / (‖w‖ ^ 2 - ⟪‖m‖⁻¹ • m, w⟫_ℝ ^ 2))) z := by
  let u : EuclideanSpace ℝ (Fin d) := ‖m‖⁻¹ • m
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hz_pos : 0 < ‖z‖ ^ 2 := by linarith [sq_nonneg ⟪u, z⟫_ℝ]
  by_cases hle : ‖m + σ • z‖ ≤ ‖m‖
  · have hu_le : ⟪u, z⟫_ℝ ≤ 0 := by
      have hinner : ⟪m, z⟫_ℝ = ‖m‖ * ⟪u, z⟫_ℝ := by
        simp only [u, real_inner_smul_left]; field_simp [hm_pos.ne']
      have hsq : ‖m + σ • z‖ ^ 2 ≤ ‖m‖ ^ 2 := by nlinarith [norm_nonneg (m + σ • z)]
      rw [norm_add_sq_real, real_inner_smul_right, hinner, norm_smul, Real.norm_eq_abs,
        abs_of_pos hσ] at hsq
      have hprod : 2 * σ * ‖m‖ * ⟪u, z⟫_ℝ ≤ 0 := by nlinarith [sq_nonneg (σ * ‖z‖)]
      nlinarith [mul_pos (mul_pos (two_pos : (0 : ℝ) < 2) hσ) hm_pos]
    rw [Set.indicator_of_mem (show z ∈ {w : EuclideanSpace ℝ (Fin d) | ⟪u, w⟫_ℝ ≤ 0} from hu_le),
      min_eq_left (Real.log_nonpos (div_nonneg (norm_nonneg _) hm_pos.le)
        ((div_le_one hm_pos).mpr hle))]
    have h2log : 2 * (-Real.log (‖m + σ • z‖ / ‖m‖)) = -Real.log (‖m + σ • z‖ ^ 2 / ‖m‖ ^ 2) := by
      rw [← div_pow, Real.log_pow, Nat.cast_ofNat]; ring
    have hlog_le := Real.log_le_log (div_pos hden hz_pos) (norm_sq_add_smul_ge_orth_ratio hm σ hden)
    have hinv : -Real.log ((‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2) / ‖z‖ ^ 2) =
        Real.log (1 + ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)) := by
      rw [← Real.log_inv, inv_div, one_add_div hden.ne']; congr 1; ring
    linarith
  · rw [min_eq_right (Real.log_nonneg ((one_le_div hm_pos).mpr (lt_of_not_ge hle).le)),
      neg_zero, mul_zero]
    have hlog_nn : 0 ≤ Real.log (1 + ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)) :=
      Real.log_nonneg (by linarith [div_nonneg (sq_nonneg ⟪u, z⟫_ℝ) hden.le])
    by_cases hmem : z ∈ {w : EuclideanSpace ℝ (Fin d) | ⟪u, w⟫_ℝ ≤ 0}
    · rwa [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]

private lemma neg_min_log_norm_ratio_le_half_indicator_ratio {m z : EuclideanSpace ℝ (Fin d)}
    (hm : m ≠ 0) {σ : ℝ} (hσ : 0 < σ) (hden : 0 < ‖z‖ ^ 2 - ⟪‖m‖⁻¹ • m, z⟫_ℝ ^ 2) :
    -min (Real.log (‖m + σ • z‖ / ‖m‖)) 0 ≤
      (1 / 2 : ℝ) * Set.indicator {w : EuclideanSpace ℝ (Fin d) | ⟪‖m‖⁻¹ • m, w⟫_ℝ ≤ 0}
        (fun w ↦ ⟪‖m‖⁻¹ • m, w⟫_ℝ ^ 2 / (‖w‖ ^ 2 - ⟪‖m‖⁻¹ • m, w⟫_ℝ ^ 2)) z := by
  have h2 := two_mul_neg_min_log_norm_ratio_le hm hσ hden
  by_cases hmem : z ∈ {w : EuclideanSpace ℝ (Fin d) | ⟪‖m‖⁻¹ • m, w⟫_ℝ ≤ 0}
  · rw [Set.indicator_of_mem hmem] at h2 ⊢
    have hr := div_nonneg (sq_nonneg ⟪‖m‖⁻¹ • m, z⟫_ℝ) hden.le
    linarith [Real.log_le_sub_one_of_pos (by linarith :
      0 < 1 + ⟪‖m‖⁻¹ • m, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪‖m‖⁻¹ • m, z⟫_ℝ ^ 2))]
  · rw [Set.indicator_of_notMem hmem] at h2 ⊢; linarith

private lemma integral_halfspace_proj_ratio (hd : 3 < d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    ∫ z, Set.indicator {w : EuclideanSpace ℝ (Fin d) | ⟪u, w⟫_ℝ ≤ 0}
        (fun w ↦ ⟪u, w⟫_ℝ ^ 2 / (‖w‖ ^ 2 - ⟪u, w⟫_ℝ ^ 2)) z
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (1 / 2) * ∫ z, ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)
  let sNeg : Set (EuclideanSpace ℝ (Fin d)) := {w | ⟪u, w⟫_ℝ ≤ 0}
  let sPos : Set (EuclideanSpace ℝ (Fin d)) := {w | 0 ≤ ⟪u, w⟫_ℝ}
  have hintNeg := (integrable_proj_ratio_stdGaussian hd hu).indicator
    (s := sNeg) (measurableSet_le (by fun_prop) measurable_const)
  have hintPos := (integrable_proj_ratio_stdGaussian hd hu).indicator
    (s := sPos) (measurableSet_le measurable_const (by fun_prop))
  have hsymm : ∫ z, Set.indicator sNeg g z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ z, Set.indicator sPos g z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
    have hmap := stdGaussian_map e
    nth_rw 1 [← hmap]
    rw [integral_map e.continuous.measurable.aemeasurable
      (hmap.symm ▸ hintNeg.aestronglyMeasurable)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hg_neg : g (e z) = g z := by change g (-z) = g z; simp [g, inner_neg_right, norm_neg]
    have hmem : e z ∈ sNeg ↔ z ∈ sPos := by change -z ∈ sNeg ↔ z ∈ sPos; simp [sNeg, sPos]
    by_cases hz : z ∈ sPos
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz, hg_neg]
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  have hae_ne : ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ⟪u, z⟫_ℝ ≠ 0 := by
    have hlaw := hasLaw_inner_sq_stdGaussian hu
    filter_upwards [(ae_map_iff hlaw.aemeasurable measurableSet_Ioi).mp
      (hlaw.map_eq.symm ▸ TauCeti.Probability.ae_pos_chiSquaredMeasure one_pos)] with z hz h0
    rw [h0, zero_pow two_ne_zero] at hz; exact lt_irrefl 0 hz
  have hsum : ∫ z, Set.indicator sNeg g z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) +
      ∫ z, Set.indicator sPos g z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ z, g z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [← integral_add hintNeg hintPos]
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with z hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [Set.indicator_of_mem (show z ∈ sNeg from hlt.le),
        Set.indicator_of_notMem (show z ∉ sPos from not_le.mpr hlt), add_zero]
    · rw [Set.indicator_of_notMem (show z ∉ sNeg from not_le.mpr hgt),
        Set.indicator_of_mem (show z ∈ sPos from hgt.le), zero_add]
  linarith

/-- Integrability of `min (log (‖m + σ z‖ / ‖m‖)) 0` under the standard Gaussian law
for `3 < d`, `m ≠ 0`, and `σ > 0`. -/
lemma integrable_min_log_norm_ratio (hd : 3 < d) {m : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z ↦ min (Real.log (‖m + σ • z‖ / ‖m‖)) 0)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hu := norm_inv_smul_eq_one hm
  refine ((integrable_proj_ratio_stdGaussian hd hu).const_mul (1 / 2 : ℝ)).mono'
    ((Real.measurable_log.comp (by fun_prop)).min measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_norm_sq_sub_inner_sq_pos (by omega) hu] with z hden
  rw [Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _)]
  have h1 := neg_min_log_norm_ratio_le_half_indicator_ratio hm hσ hden
  by_cases hmem : z ∈ {w : EuclideanSpace ℝ (Fin d) | ⟪‖m‖⁻¹ • m, w⟫_ℝ ≤ 0}
  · rwa [Set.indicator_of_mem hmem] at h1
  · rw [Set.indicator_of_notMem hmem, mul_zero] at h1
    exact h1.trans (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hden.le))

/-- **Akimoto–Auger–Glasmachers–Morinaga (2022) Lemma 4.6** (used in Theorem 2):
for `3 < d`, `m ≠ 0`, and `σ > 0`, `-(1 / d) ≤ 𝔼[min (log (‖m + σ z‖ / ‖m‖)) 0]`. -/
lemma integral_min_log_norm_ratio_ge (hd : 3 < d) {m : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    -(1 / (d : ℝ)) ≤
      ∫ z, min (Real.log (‖m + σ • z‖ / ‖m‖)) 0 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let u : EuclideanSpace ℝ (Fin d) := ‖m‖⁻¹ • m
  have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hm
  have hae : ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)), -min (Real.log (‖m + σ • z‖ / ‖m‖)) 0 ≤
      (1 / 2 : ℝ) * Set.indicator {w | ⟪u, w⟫_ℝ ≤ 0}
        (fun w ↦ ⟪u, w⟫_ℝ ^ 2 / (‖w‖ ^ 2 - ⟪u, w⟫_ℝ ^ 2)) z := by
    filter_upwards [ae_norm_sq_sub_inner_sq_pos (by omega) hu] with z hden
    exact neg_min_log_norm_ratio_le_half_indicator_ratio hm hσ hden
  have hle := integral_mono_ae (integrable_min_log_norm_ratio hd hm hσ).neg
    (((integrable_proj_ratio_stdGaussian hd hu).indicator
      (s := {w | ⟪u, w⟫_ℝ ≤ 0}) (measurableSet_le (by fun_prop) measurable_const)).const_mul
      (1 / 2 : ℝ)) hae
  dsimp only [Pi.neg_apply] at hle
  rw [integral_neg, integral_const_mul, integral_halfspace_proj_ratio hd hu,
    integral_proj_ratio_stdGaussian hd hu, one_div_mul_one_div, one_div_mul_one_div,
    show 2 * (2 * ((d : ℝ) - 3)) = 4 * ((d : ℝ) - 3) by ring] at hle
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
  linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (d : ℝ))
    (by linarith : (d : ℝ) ≤ 4 * ((d : ℝ) - 3))]

private lemma ae_sq_min_log_norm_ratio_le (hd : 1 < d) {m : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)), (min (Real.log (‖m + σ • z‖ / ‖m‖)) 0) ^ 2 ≤
      (1 / 2 : ℝ) * (⟪‖m‖⁻¹ • m, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪‖m‖⁻¹ • m, z⟫_ℝ ^ 2)) := by
  let u : EuclideanSpace ℝ (Fin d) := ‖m‖⁻¹ • m
  filter_upwards [ae_norm_sq_sub_inner_sq_pos hd (norm_inv_smul_eq_one hm)] with z hden
  let t : ℝ := -min (Real.log (‖m + σ • z‖ / ‖m‖)) 0
  have ht_nn : 0 ≤ t := neg_nonneg.mpr (min_le_right _ _)
  have hr_nn : 0 ≤ ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2) := div_nonneg (sq_nonneg _) hden.le
  have h2t_le : 2 * t ≤ Real.log (1 + ⟪u, z⟫_ℝ ^ 2 / (‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2)) := by
    have h2 := two_mul_neg_min_log_norm_ratio_le hm hσ hden
    by_cases hmem : z ∈ {w : EuclideanSpace ℝ (Fin d) | ⟪u, w⟫_ℝ ≤ 0}
    · rwa [Set.indicator_of_mem hmem] at h2
    · rw [Set.indicator_of_notMem hmem] at h2; exact h2.trans (Real.log_nonneg (by linarith))
  have hexp_le := (Real.exp_le_exp.mpr h2t_le).trans_eq (Real.exp_log (by linarith))
  have hsq_exp := sq_le_two_mul_exp_abs_sub_one (2 * t)
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 * t)] at hsq_exp
  rw [show (min (Real.log (‖m + σ • z‖ / ‖m‖)) 0) ^ 2 = t ^ 2 by simp [t]]; linarith

/-- Integrability of `(min (log (‖m + σ z‖ / ‖m‖)) 0)^2` under the standard Gaussian law
for `3 < d`, `m ≠ 0`, and `σ > 0`. -/
lemma integrable_sq_min_log_norm_ratio (hd : 3 < d) {m : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z ↦ (min (Real.log (‖m + σ • z‖ / ‖m‖)) 0) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ((integrable_proj_ratio_stdGaussian hd (norm_inv_smul_eq_one hm)).const_mul (1 / 2)).mono'
    (((Real.measurable_log.comp (by fun_prop)).min measurable_const).pow_const
      2).aestronglyMeasurable ?_
  filter_upwards [ae_sq_min_log_norm_ratio_le (by omega) hm hσ] with z hz
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- Second moment bound on `min (log (‖m + σ z‖ / ‖m‖)) 0` for `3 < d`, `m ≠ 0`, and `σ > 0`:
`𝔼[(min (log (‖m + σ z‖ / ‖m‖)) 0)^2] ≤ 1 / (2 * (d - 3))`. -/
lemma integral_sq_min_log_norm_ratio_le (hd : 3 < d) {m : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ z, (min (Real.log (‖m + σ • z‖ / ‖m‖)) 0) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      1 / (2 * ((d : ℝ) - 3)) := by
  have hu := norm_inv_smul_eq_one hm
  have hle := integral_mono_ae (integrable_sq_min_log_norm_ratio hd hm hσ)
    ((integrable_proj_ratio_stdGaussian hd hu).const_mul (1 / 2 : ℝ))
    (ae_sq_min_log_norm_ratio_le (by omega) hm hσ)
  rwa [integral_const_mul, integral_proj_ratio_stdGaussian hd hu, one_div_mul_one_div] at hle

end Papers.arxiv_2209_12467
