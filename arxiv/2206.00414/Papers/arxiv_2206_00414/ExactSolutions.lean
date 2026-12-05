module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2206_00414.Defs

import PaperLib.Analysis.PDE.PeriodicSolenoidal
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exact Smooth Spatially Periodic Incompressible Toner–Tu Solutions

This module constructs concrete non-degenerate smooth spatially `1`-periodic solutions of the
dimensionless incompressible Toner–Tu equations (`IsPeriodicITTSolutionOn`):

1. Spatially uniform frozen flocking states `u(t, x) = \sqrt{\mathcal{A}_0} e_0` (`p = 0`).
2. Spatially uniform growing and decaying Bernoulli–logistic flows `u(t, x) = a(t) e_0` (`p = 0`)
   saturating `\frac{1}{2} \dot{H}_0 = \alpha_0 H_0 - \mathrm{Re}_\beta H_0^2`.
3. Zero-mean divergence-free three-dimensional Beltrami/helical Fourier modes `helicalMode k`.
4. Stationary non-constant zero-mean 3D helical Beltrami solutions when
   `(2 \pi k)^2 / \mathrm{Re}_\nu < \alpha_0`.
5. Time-dependent decaying zero-mean 3D helical Beltrami solutions when
   `\alpha_0 < (2 \pi k)^2 / \mathrm{Re}_\nu`.

## Main declarations

* `Papers.arxiv_2206_00414.uniformFrozenVelocity`,
  `Papers.arxiv_2206_00414.isPeriodicITTSolutionOn_uniformFrozenVelocity`.
* `Papers.arxiv_2206_00414.bernoulliDenom`,
  `Papers.arxiv_2206_00414.bernoulliDomain`,
  `Papers.arxiv_2206_00414.uniformBernoulliVelocity`,
  `Papers.arxiv_2206_00414.isPeriodicITTSolutionOn_uniformBernoulliVelocity`.
* `Papers.arxiv_2206_00414.helicalMode`,
  `Papers.arxiv_2206_00414.isPeriodicZeroMean_helicalMode`,
  `Papers.arxiv_2206_00414.laplacian_helicalMode`.
* `Papers.arxiv_2206_00414.stationaryHelicalVelocity`,
  `Papers.arxiv_2206_00414.isPeriodicITTSolutionOn_stationaryHelicalVelocity`.
* `Papers.arxiv_2206_00414.decayingHelicalVelocity`,
  `Papers.arxiv_2206_00414.isPeriodicITTSolutionOn_decayingHelicalVelocity`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{nv2}`, `\label{ee3c}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Spatially Uniform Frozen Flocking States -/

/-- Spatially uniform equilibrated flocking velocity `u(t, x) = \sqrt{\mathcal{A}_0} e_0`. -/
def uniformFrozenVelocity (d : ℕ) (P : DimensionlessITT) (e₀ : EuclideanSpace ℝ (Fin d))
    (_t : ℝ) (_x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Real.sqrt P.activityParam • e₀

theorem uniformFrozenVelocity_def (d : ℕ) (P : DimensionlessITT)
    (e₀ : EuclideanSpace ℝ (Fin d)) :
    uniformFrozenVelocity d P e₀ = fun _ _ ↦ Real.sqrt P.activityParam • e₀ := by rfl

@[simp, grind =]
theorem uniformFrozenVelocity_apply (d : ℕ) (P : DimensionlessITT)
    (e₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    uniformFrozenVelocity d P e₀ t x = Real.sqrt P.activityParam • e₀ := by rfl

/-- For every unit direction `e₀`, `uniformFrozenVelocity d P e₀` with zero pressure solves the
dimensionless periodic ITT system globally in time. -/
theorem isPeriodicITTSolutionOn_uniformFrozenVelocity {d : ℕ} (P : DimensionlessITT)
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) :
    IsPeriodicITTSolutionOn d P Set.univ (uniformFrozenVelocity d P e₀) (fun _ _ ↦ 0) := by
  refine IsPeriodicITTSolutionOn.of_contDiff isOpen_univ
    (by rw [uniformFrozenVelocity_def]; exact contDiff_const) contDiff_const
    (fun _ _ ↦ by rw [uniformFrozenVelocity_def]; exact isSpatiallyPeriodic_const 1 _)
    (fun _ _ ↦ isSpatiallyPeriodic_zero 1)
    (fun _ _ x ↦ by simp [TauCeti.PDE.pointwiseDiv_apply, uniformFrozenVelocity_def])
    (fun t _ x ↦ ?_)
  have hdt : timeDerivVec (uniformFrozenVelocity d P e₀) t x = 0 := by
    rw [timeDerivVec_apply, uniformFrozenVelocity_def]
    exact deriv_const t _
  have hconv : TauCeti.PDE.directionalConvection (uniformFrozenVelocity d P e₀ t)
      (uniformFrozenVelocity d P e₀ t) x = 0 := by
    rw [TauCeti.PDE.directionalConvection_apply]
    simp [uniformFrozenVelocity_def]
  have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  have hlap : Δ (uniformFrozenVelocity d P e₀ t) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    simp [uniformFrozenVelocity_def]
  have hnorm2 : ‖uniformFrozenVelocity d P e₀ t x‖ ^ 2 = P.activityParam := by
    rw [uniformFrozenVelocity_apply, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt P.activityParam_pos.le]
  rw [hdt, hconv, hgrad, hlap, hnorm2, zero_add, zero_add, smul_zero, add_zero,
    uniformFrozenVelocity_apply, smul_smul P.Re_β P.activityParam, P.reBeta_mul_activityParam,
    sub_self]

/-- Unit-box kinetic energy `H_0 = \mathcal{A}_0` of the uniform frozen flocking state. -/
theorem unitSobolevEnergy_zero_uniformFrozenVelocity {d : ℕ} (P : DimensionlessITT)
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) (t : ℝ) :
    unitSobolevEnergy 0 (uniformFrozenVelocity d P e₀ t) = P.activityParam := by
  rw [unitSobolevEnergy_zero]
  have hpt : ∀ x, ‖uniformFrozenVelocity d P e₀ t x‖ ^ 2 = P.activityParam := fun _ ↦ by
    rw [uniformFrozenVelocity_apply, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt P.activityParam_pos.le]
  simp only [hpt, setIntegral_const, Measure.real_def, volume_unitPeriodicBox_eq d,
    ENNReal.toReal_one, one_smul]

/-! ### 2. Growing and Decaying Bernoulli–Logistic Uniform Flows -/

/-- Denominator `1 + (\mathcal{A}_0 / E_0 - 1) e^{-2 \alpha_0 t}` of the Bernoulli–logistic
solution with initial kinetic energy `E_0`. -/
def bernoulliDenom (P : DimensionlessITT) (E₀ t : ℝ) : ℝ :=
  1 + (P.activityParam / E₀ - 1) * Real.exp (-2 * P.α₀ * t)

theorem bernoulliDenom_def (P : DimensionlessITT) (E₀ t : ℝ) :
    bernoulliDenom P E₀ t = 1 + (P.activityParam / E₀ - 1) * Real.exp (-2 * P.α₀ * t) := by rfl

@[simp, grind =]
theorem bernoulliDenom_apply (P : DimensionlessITT) (E₀ t : ℝ) :
    bernoulliDenom P E₀ t = 1 + (P.activityParam / E₀ - 1) * Real.exp (-2 * P.α₀ * t) := by rfl

/-- Open maximal existence time interval where `bernoulliDenom P E₀ t > 0`. -/
def bernoulliDomain (P : DimensionlessITT) (E₀ : ℝ) : Set ℝ :=
  {t : ℝ | 0 < bernoulliDenom P E₀ t}

theorem bernoulliDomain_def (P : DimensionlessITT) (E₀ : ℝ) :
    bernoulliDomain P E₀ = {t : ℝ | 0 < bernoulliDenom P E₀ t} := by rfl

@[simp, grind =]
theorem mem_bernoulliDomain_iff {P : DimensionlessITT} {E₀ t : ℝ} :
    t ∈ bernoulliDomain P E₀ ↔ 0 < bernoulliDenom P E₀ t := by rfl

/-- Openness of the maximal Bernoulli–logistic existence interval `bernoulliDomain P E₀`. -/
theorem isOpen_bernoulliDomain (P : DimensionlessITT) (E₀ : ℝ) :
    IsOpen (bernoulliDomain P E₀) := by
  rw [bernoulliDomain_def]
  exact isOpen_lt continuous_const (continuous_const.add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

/-- Forward global existence `[0, \infty) \subseteq \mathrm{bernoulliDomain}(P, E_0)` for every
positive initial energy `E_0 > 0`. -/
theorem Ici_subset_bernoulliDomain {P : DimensionlessITT} {E₀ : ℝ} (hE₀ : 0 < E₀) :
    Set.Ici (0 : ℝ) ⊆ bernoulliDomain P E₀ := by
  intro t ht
  rw [mem_bernoulliDomain_iff, bernoulliDenom_apply]
  have hexp_le : Real.exp (-2 * P.α₀ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [P.α₀_pos, show (0 : ℝ) ≤ t from ht])
  have hexp_pos : 0 < Real.exp (-2 * P.α₀ * t) := Real.exp_pos _
  rcases le_or_gt E₀ P.activityParam with hle | hgt
  · have h1 := (one_le_div hE₀).mpr hle
    nlinarith
  · have h1 := div_pos P.activityParam_pos hE₀
    have h2 := (div_lt_one hE₀).mpr hgt
    nlinarith

/-- Time-dependent Bernoulli–logistic speed `a(t) = \sqrt{\mathcal{A}_0 / \mathrm{denom}(t)}`. -/
def bernoulliAmplitude (P : DimensionlessITT) (E₀ t : ℝ) : ℝ :=
  Real.sqrt (P.activityParam / bernoulliDenom P E₀ t)

theorem bernoulliAmplitude_def (P : DimensionlessITT) (E₀ t : ℝ) :
    bernoulliAmplitude P E₀ t = Real.sqrt (P.activityParam / bernoulliDenom P E₀ t) := by rfl

@[simp, grind =]
theorem bernoulliAmplitude_apply (P : DimensionlessITT) (E₀ t : ℝ) :
    bernoulliAmplitude P E₀ t = Real.sqrt (P.activityParam / bernoulliDenom P E₀ t) := by rfl

/-- Spatially uniform time-dependent Bernoulli–logistic velocity `u(t, x) = a(t) e_0`. -/
def uniformBernoulliVelocity (d : ℕ) (P : DimensionlessITT) (E₀ : ℝ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (_x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  bernoulliAmplitude P E₀ t • e₀

theorem uniformBernoulliVelocity_def (d : ℕ) (P : DimensionlessITT) (E₀ : ℝ)
    (e₀ : EuclideanSpace ℝ (Fin d)) :
    uniformBernoulliVelocity d P E₀ e₀ = fun t _ ↦ bernoulliAmplitude P E₀ t • e₀ := by rfl

@[simp, grind =]
theorem uniformBernoulliVelocity_apply (d : ℕ) (P : DimensionlessITT) (E₀ : ℝ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    uniformBernoulliVelocity d P E₀ e₀ t x = bernoulliAmplitude P E₀ t • e₀ := by rfl

/-- For every unit vector `e₀`, `uniformBernoulliVelocity d P E₀ e₀` with zero pressure solves the
dimensionless periodic ITT equations on `bernoulliDomain P E₀`. -/
theorem isPeriodicITTSolutionOn_uniformBernoulliVelocity {d : ℕ} (P : DimensionlessITT)
    {E₀ : ℝ} {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) :
    IsPeriodicITTSolutionOn d P (bernoulliDomain P E₀)
      (uniformBernoulliVelocity d P E₀ e₀) (fun _ _ ↦ 0) := by
  have hden_cd : ContDiff ℝ ∞ (bernoulliDenom P E₀) := by
    change ContDiff ℝ ∞ (fun t ↦ 1 + (P.activityParam / E₀ - 1) * Real.exp (-2 * P.α₀ * t))
    exact contDiff_const.add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have ha_cd : ContDiffOn ℝ ∞ (bernoulliAmplitude P E₀) (bernoulliDomain P E₀) := by
    change ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt (P.activityParam / bernoulliDenom P E₀ t))
      (bernoulliDomain P E₀)
    exact ContDiffOn.sqrt
      (contDiffOn_const.div hden_cd.contDiffOn fun _ ht ↦ ne_of_gt (mem_bernoulliDomain_iff.mp ht))
      fun _ ht ↦ div_ne_zero P.activityParam_pos.ne' (ne_of_gt (mem_bernoulliDomain_iff.mp ht))
  refine IsPeriodicITTSolutionOn.of_contDiffOn (isOpen_bernoulliDomain P E₀)
    ((ha_cd.comp contDiffOn_fst fun _ (hq : _ ∈ bernoulliDomain P E₀ ×ˢ Set.univ) ↦ hq.1).smul
      contDiffOn_const)
    (fun _ _ ↦ isSpatiallyPeriodic_const 1 _) (fun _ _ ↦ isSpatiallyPeriodic_zero 1)
    (fun _ _ ↦ contDiff_const)
    (fun _ _ x ↦ by simp [TauCeti.PDE.pointwiseDiv_apply, uniformBernoulliVelocity_def])
    (fun t ht x ↦ ?_)
  have hden_pos : 0 < bernoulliDenom P E₀ t := mem_bernoulliDomain_iff.mp ht
  have hq_pos : 0 < P.activityParam / bernoulliDenom P E₀ t :=
    div_pos P.activityParam_pos hden_pos
  have ha_pos : 0 < bernoulliAmplitude P E₀ t := by
    rw [bernoulliAmplitude_apply]
    exact Real.sqrt_pos.mpr hq_pos
  have ha_sq : bernoulliAmplitude P E₀ t ^ 2 = P.activityParam / bernoulliDenom P E₀ t := by
    rw [bernoulliAmplitude_apply]
    exact Real.sq_sqrt hq_pos.le
  have hden_deriv : HasDerivAt (bernoulliDenom P E₀)
      ((P.activityParam / E₀ - 1) * (-2 * P.α₀ * Real.exp (-2 * P.α₀ * t))) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * P.α₀ * τ) (-2 * P.α₀) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2 * P.α₀)
    have h2 := (h1.exp.const_mul (P.activityParam / E₀ - 1)).const_add (1 : ℝ)
    have hfun : (fun τ ↦ 1 + (P.activityParam / E₀ - 1) * Real.exp (-2 * P.α₀ * τ)) =
        bernoulliDenom P E₀ := funext fun τ ↦ (bernoulliDenom_apply P E₀ τ).symm
    rw [hfun] at h2
    exact h2.congr_deriv (by ring)
  have hq_deriv : HasDerivAt (fun τ ↦ P.activityParam / bernoulliDenom P E₀ τ)
      (-(P.activityParam * ((P.activityParam / E₀ - 1) *
          (-2 * P.α₀ * Real.exp (-2 * P.α₀ * t)))) /
        bernoulliDenom P E₀ t ^ 2) t :=
    ((hasDerivAt_const t P.activityParam).div hden_deriv hden_pos.ne').congr_deriv (by ring)
  have ha_deriv : HasDerivAt (bernoulliAmplitude P E₀)
      (P.α₀ * bernoulliAmplitude P E₀ t - P.Re_β * bernoulliAmplitude P E₀ t ^ 3) t := by
    have hsq_d := hq_deriv.sqrt hq_pos.ne'
    have hfun_a : (fun y ↦ Real.sqrt (P.activityParam / bernoulliDenom P E₀ y)) =
        bernoulliAmplitude P E₀ := funext fun y ↦ (bernoulliAmplitude_apply P E₀ y).symm
    rw [hfun_a, ← bernoulliAmplitude_apply P E₀ t] at hsq_d
    refine hsq_d.congr_deriv ?_
    have hnum : -(P.activityParam * ((P.activityParam / E₀ - 1) *
        (-2 * P.α₀ * Real.exp (-2 * P.α₀ * t)))) =
        2 * P.α₀ * P.activityParam * (bernoulliDenom P E₀ t - 1) := by
      rw [bernoulliDenom_apply]
      ring
    rw [hnum]
    have hb0 := hden_pos.ne'
    have ha0 := ha_pos.ne'
    have h1 : 2 * P.α₀ * P.activityParam * (bernoulliDenom P E₀ t - 1) /
        bernoulliDenom P E₀ t ^ 2 / (2 * bernoulliAmplitude P E₀ t) =
        P.α₀ * (P.activityParam / bernoulliDenom P E₀ t) / bernoulliAmplitude P E₀ t -
          P.α₀ * (P.activityParam / bernoulliDenom P E₀ t) / bernoulliDenom P E₀ t /
            bernoulliAmplitude P E₀ t := by field_simp
    have hA : P.α₀ = P.Re_β * P.activityParam := P.reBeta_mul_activityParam.symm
    rw [h1, hA]
    field_simp
    rw [ha_sq]
    field_simp
  have hdt : timeDerivVec (uniformBernoulliVelocity d P E₀ e₀) t x =
      (P.α₀ * bernoulliAmplitude P E₀ t - P.Re_β * bernoulliAmplitude P E₀ t ^ 3) • e₀ := by
    rw [timeDerivVec_apply]
    have hfun : (fun τ ↦ uniformBernoulliVelocity d P E₀ e₀ τ x) =
        fun τ ↦ bernoulliAmplitude P E₀ τ • e₀ := funext fun τ ↦
      uniformBernoulliVelocity_apply d P E₀ e₀ τ x
    rw [hfun, (ha_deriv.smul_const e₀).deriv]
  have hconv : TauCeti.PDE.directionalConvection (uniformBernoulliVelocity d P E₀ e₀ t)
      (uniformBernoulliVelocity d P E₀ e₀ t) x = 0 := by
    rw [TauCeti.PDE.directionalConvection_apply]
    simp [uniformBernoulliVelocity_def]
  have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  have hlap : Δ (uniformBernoulliVelocity d P E₀ e₀ t) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    simp [uniformBernoulliVelocity_def]
  have hnorm2 : ‖uniformBernoulliVelocity d P E₀ e₀ t x‖ ^ 2 =
      bernoulliAmplitude P E₀ t ^ 2 := by
    rw [uniformBernoulliVelocity_apply, norm_smul, he₀, mul_one, Real.norm_of_nonneg ha_pos.le]
  rw [hdt, hconv, hgrad, hlap, hnorm2, add_zero, add_zero, smul_zero, add_zero,
    uniformBernoulliVelocity_apply, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- Unit-box kinetic energy `H_0(t) = \mathcal{A}_0 / \mathrm{bernoulliDenom}(P, E_0, t)` of the
uniform Bernoulli–logistic flow. -/
theorem unitSobolevEnergy_zero_uniformBernoulliVelocity {d : ℕ} (P : DimensionlessITT)
    {E₀ : ℝ} {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    {t : ℝ} (ht : t ∈ bernoulliDomain P E₀) :
    unitSobolevEnergy 0 (uniformBernoulliVelocity d P E₀ e₀ t) =
      P.activityParam / bernoulliDenom P E₀ t := by
  have hq : 0 ≤ P.activityParam / bernoulliDenom P E₀ t :=
    div_nonneg P.activityParam_pos.le (mem_bernoulliDomain_iff.mp ht).le
  rw [unitSobolevEnergy_zero]
  have hpt : ∀ x, ‖uniformBernoulliVelocity d P E₀ e₀ t x‖ ^ 2 =
      P.activityParam / bernoulliDenom P E₀ t := fun _ ↦ by
    rw [uniformBernoulliVelocity_apply, bernoulliAmplitude_apply, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq]
  simp only [hpt, setIntegral_const, Measure.real_def, volume_unitPeriodicBox_eq d,
    ENNReal.toReal_one, one_smul]

/-! ### 3. Three-Dimensional Helical Beltrami Modes -/

/-- Three-dimensional Beltrami/helical Fourier mode
`w_k(x) = (\cos(2\pi k x_2), \sin(2\pi k x_2), 0)`. -/
def helicalMode (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k : ℝ) * x 2),
    Real.sin (2 * Real.pi * (k : ℝ) * x 2), 0]

theorem helicalMode_def (k : ℤ) :
    helicalMode k = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k : ℝ) * x 2),
        Real.sin (2 * Real.pi * (k : ℝ) * x 2), 0] := by rfl

@[simp, grind =]
theorem helicalMode_apply_zero (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalMode k x 0 = Real.cos (2 * Real.pi * (k : ℝ) * x 2) := by rfl

@[simp, grind =]
theorem helicalMode_apply_one (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalMode k x 1 = Real.sin (2 * Real.pi * (k : ℝ) * x 2) := by rfl

@[simp, grind =]
theorem helicalMode_apply_two (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalMode k x 2 = 0 := by rfl

/-- Pointwise unit Euclidean norm `\|w_k(x)\| = 1` of every helical mode. -/
theorem norm_helicalMode (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : ‖helicalMode k x‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [helicalMode_apply_zero, helicalMode_apply_one, helicalMode_apply_two,
    Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma add_single_apply_two (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (s : ℝ) :
    (x + s • EuclideanSpace.single j (1 : ℝ)) 2 = x 2 + if j = 2 then s else 0 := by
  fin_cases j <;> simp [PiLp.add_apply, EuclideanSpace.single]

/-- Spatial `1`-periodicity of `helicalMode k` on `\mathbb{R}^3`. -/
theorem isSpatiallyPeriodic_helicalMode (k : ℤ) :
    IsSpatiallyPeriodic 1 (helicalMode k) := by
  intro x j
  have hx2 := add_single_apply_two x j 1
  by_cases hj : j = 2
  · rw [hj] at hx2
    simp only [↓reduceIte] at hx2
    have harg : 2 * Real.pi * (k : ℝ) *
        (x + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 2 =
        2 * Real.pi * (k : ℝ) * x 2 + (k : ℤ) * (2 * Real.pi) := by
      rw [hj, hx2]
      push_cast
      ring
    ext i
    fin_cases i
    · change helicalMode k _ 0 = helicalMode k x 0
      rw [helicalMode_apply_zero, helicalMode_apply_zero, harg, Real.cos_add_int_mul_two_pi]
    · change helicalMode k _ 1 = helicalMode k x 1
      rw [helicalMode_apply_one, helicalMode_apply_one, harg, Real.sin_add_int_mul_two_pi]
    · change helicalMode k _ 2 = helicalMode k x 2
      rw [helicalMode_apply_two, helicalMode_apply_two]
  · simp only [hj, ↓reduceIte, add_zero] at hx2
    ext i
    fin_cases i
    · change helicalMode k _ 0 = helicalMode k x 0
      rw [helicalMode_apply_zero, helicalMode_apply_zero, hx2]
    · change helicalMode k _ 1 = helicalMode k x 1
      rw [helicalMode_apply_one, helicalMode_apply_one, hx2]
    · change helicalMode k _ 2 = helicalMode k x 2
      rw [helicalMode_apply_two, helicalMode_apply_two]

private lemma contDiff_helical_vec {m : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ m f₁) (hf₂ : ContDiff ℝ m f₂) :
    ContDiff ℝ m
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![f₁ (x 2), f₂ (x 2), 0]) := by
  have hx2 : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hpi : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin 3) ↦ ![f₁ (x 2), f₂ (x 2), 0]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hf₁.comp hx2
    · exact hf₂.comp hx2
    · exact contDiff_const
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

/-- Global `C^\infty` smoothness of `helicalMode k`. -/
theorem contDiff_helicalMode (k : ℤ) : ContDiff ℝ ∞ (helicalMode k) := by
  rw [helicalMode_def]
  exact contDiff_helical_vec (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_coordPartial_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single j (1 : ℝ)))
      (coordPartial j f x) 0 := by
  have harg : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  rw [coordPartial_apply]
  exact hf0.comp_hasDerivAt (0 : ℝ) harg

private lemma hasDerivAt_helical_cos (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) *
        (x + s • EuclideanSpace.single j (1 : ℝ)) 2))
      (if j = 2 then -(2 * Real.pi * (k : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * x 2) else 0)
      0 := by
  simp_rw [add_single_apply_two]
  by_cases hj : j = 2
  · simp only [hj, ↓reduceIte]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (k : ℝ) * (x 2 + s))
        (2 * Real.pi * (k : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 2)).const_mul (2 * Real.pi * (k : ℝ))
    have hcos := (Real.hasDerivAt_cos (2 * Real.pi * (k : ℝ) * (x 2 + 0))).scomp (0 : ℝ) hlin
    exact hcos.congr_deriv (by rw [add_zero]; simp only [smul_eq_mul]; ring)
  · simp only [hj, ↓reduceIte, add_zero]
    exact hasDerivAt_const 0 _

private lemma hasDerivAt_helical_sin (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) *
        ((x + s • EuclideanSpace.single j (1 : ℝ)) 2)))
      (if j = 2 then (2 * Real.pi * (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * x 2) else 0)
      0 := by
  simp_rw [add_single_apply_two]
  by_cases hj : j = 2
  · simp only [hj, ↓reduceIte]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (k : ℝ) * (x 2 + s))
        (2 * Real.pi * (k : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 2)).const_mul (2 * Real.pi * (k : ℝ))
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * (x 2 + 0))).scomp (0 : ℝ) hlin
    exact hsin.congr_deriv (by rw [add_zero]; simp only [smul_eq_mul])
  · simp only [hj, ↓reduceIte, add_zero]
    exact hasDerivAt_const 0 _

/-- Coordinate partial derivatives of `helicalMode k`. -/
theorem coordPartial_helicalMode (k : ℤ) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial j (helicalMode k) x =
      if j = 2 then
        WithLp.toLp 2 ![-(2 * Real.pi * (k : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * x 2),
          (2 * Real.pi * (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * x 2), 0]
      else 0 := by
  have hd : DifferentiableAt ℝ (helicalMode k) x :=
    (contDiff_helicalMode k).differentiable (by simp) x
  have hpi : HasDerivAt (fun s : ℝ ↦ ![
      Real.cos (2 * Real.pi * (k : ℝ) * ((x + s • EuclideanSpace.single j (1 : ℝ)) 2)),
      Real.sin (2 * Real.pi * (k : ℝ) * ((x + s • EuclideanSpace.single j (1 : ℝ)) 2)), 0])
      ![if j = 2 then -(2 * Real.pi * (k : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * x 2) else 0,
        if j = 2 then (2 * Real.pi * (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * x 2) else 0,
        0] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_helical_cos k x j
    · exact hasDerivAt_helical_sin k x j
    · exact hasDerivAt_const 0 (0 : ℝ)
  have hvec :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hpi
  have hfun : (fun s : ℝ ↦ helicalMode k (x + s • EuclideanSpace.single j (1 : ℝ))) =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv ∘
        fun s : ℝ ↦ ![
          Real.cos (2 * Real.pi * (k : ℝ) * ((x + s • EuclideanSpace.single j (1 : ℝ)) 2)),
          Real.sin (2 * Real.pi * (k : ℝ) * ((x + s • EuclideanSpace.single j (1 : ℝ)) 2)),
          0] := rfl
  have hlhs := hasDerivAt_coordPartial_line hd j
  rw [hfun] at hlhs
  rw [hlhs.unique hvec]
  split_ifs with hj <;> ext i <;> fin_cases i <;> simp

/-- Every nonzero helical mode `helicalMode k` (`k \ne 0`) is `1`-periodic with zero spatial mean
over `unitPeriodicBox 3`. -/
theorem isPeriodicZeroMean_helicalMode {k : ℤ} (hk : k ≠ 0) :
    IsPeriodicZeroMean 1 (helicalMode k) := by
  refine ⟨isSpatiallyPeriodic_helicalMode k, ?_⟩
  let c : ℝ := 2 * Real.pi * (k : ℝ)
  have hc0 : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
  let prim : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    WithLp.toLp 2 ![c⁻¹ * Real.sin (c * x 2), -(c⁻¹ * Real.cos (c * x 2)), 0]
  have hprim_per : IsSpatiallyPeriodic 1 prim := by
    intro x j
    have hx2 := add_single_apply_two x j 1
    by_cases hj : j = 2
    · rw [hj] at hx2
      simp only [↓reduceIte] at hx2
      have harg : c * (x + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 2 =
          c * x 2 + (k : ℤ) * (2 * Real.pi) := by
        rw [hj, hx2]
        dsimp only [c]
        ring
      ext i
      fin_cases i
      · change c⁻¹ * Real.sin (c * (x + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 2) =
          c⁻¹ * Real.sin (c * x 2)
        rw [harg, Real.sin_add_int_mul_two_pi]
      · change -(c⁻¹ * Real.cos (c * (x + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 2)) =
          -(c⁻¹ * Real.cos (c * x 2))
        rw [harg, Real.cos_add_int_mul_two_pi]
      · rfl
    · simp only [hj, ↓reduceIte, add_zero] at hx2
      ext i
      fin_cases i
      · change c⁻¹ * Real.sin (c * (x + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 2) =
          c⁻¹ * Real.sin (c * x 2)
        rw [hx2]
      · change -(c⁻¹ * Real.cos (c * (x + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 2)) =
          -(c⁻¹ * Real.cos (c * x 2))
        rw [hx2]
      · rfl
  have hprim_cd : ContDiff ℝ 1 prim :=
    contDiff_helical_vec
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).neg
  have hderiv_prim : coordPartial 2 prim = helicalMode k := by
    ext x i
    have hd : DifferentiableAt ℝ prim x := hprim_cd.differentiable one_ne_zero x
    have h0 := (hasDerivAt_helical_sin k x 2).const_mul c⁻¹
    have h1 : HasDerivAt
        (fun s : ℝ ↦ -(c⁻¹ * Real.cos (c *
          ((x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2))))
        (-(c⁻¹ * (-(2 * Real.pi * (k : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * x 2)))) 0 := by
      convert ((hasDerivAt_helical_cos k x 2).const_mul c⁻¹).neg using 1
      simp [c]
    have hpi : HasDerivAt (fun s : ℝ ↦ ![
        c⁻¹ * Real.sin (c * ((x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2)),
        -(c⁻¹ * Real.cos (c * ((x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2))), 0])
        ![c⁻¹ * (c * Real.cos (c * x 2)), -(c⁻¹ * (-c * Real.sin (c * x 2))), 0] 0 := by
      rw [hasDerivAt_pi]
      intro l
      fin_cases l
      · simpa [c] using h0
      · simpa [c] using h1
      · exact hasDerivAt_const 0 (0 : ℝ)
    have hvec :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hpi
    rw [(hasDerivAt_coordPartial_line hd 2).unique hvec]
    fin_cases i
    · change c⁻¹ * (c * Real.cos (c * x 2)) = Real.cos (2 * Real.pi * (k : ℝ) * x 2)
      rw [inv_mul_cancel_left₀ hc0]
    · change -(c⁻¹ * (-c * Real.sin (c * x 2))) = Real.sin (2 * Real.pi * (k : ℝ) * x 2)
      have hmul : -(c⁻¹ * (-c * Real.sin (c * x 2))) = c⁻¹ * (c * Real.sin (c * x 2)) := by ring
      rw [hmul, inv_mul_cancel_left₀ hc0]
    · rfl
  rw [← hderiv_prim]
  exact setIntegral_coordPartial_periodicBox_eq_zero zero_lt_one hprim_per hprim_cd 2

/-- Pointwise incompressibility `\mathrm{div}(w_k) = 0` of `helicalMode k`. -/
theorem pointwiseDiv_helicalMode (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (helicalMode k) x = 0 := by
  have hd := (contDiff_helicalMode k).differentiable (by simp) x
  rw [pointwiseDiv_eq_sum_coordPartial hd, Fin.sum_univ_three]
  have hcomp : ∀ j : Fin 3,
      coordPartial j (fun y ↦ helicalMode k y j) x =
        coordPartial j (helicalMode k) x j := fun j ↦ by
    rw [coordPartial_apply, coordPartial_apply]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ T (EuclideanSpace.single j 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  simp_rw [hcomp, coordPartial_helicalMode]
  simp [Fin.reduceEq]

/-- Vanishing self-advection `(w_k \cdot \nabla) w_k = 0` for `helicalMode k`. -/
theorem directionalConvection_helicalMode_self (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.directionalConvection (helicalMode k) (helicalMode k) x = 0 := by
  rw [TauCeti.PDE.directionalConvection_apply]
  have hdecomp : helicalMode k x =
      ∑ j : Fin 3, (helicalMode k x j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hdecomp]
  rw [map_sum, Fin.sum_univ_three]
  simp_rw [map_smul, ← coordPartial_apply, coordPartial_helicalMode]
  simp [Fin.reduceEq]

/-- Vector Laplacian eigenvalue identity `\Delta w_k = -(2 \pi k)^2 w_k` for `helicalMode k`. -/
theorem laplacian_helicalMode (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (helicalMode k) x = -((2 * Real.pi * (k : ℝ)) ^ 2) • helicalMode k x := by
  rw [laplacian_eq_sum_coordPartial ((contDiff_helicalMode k).of_le (by norm_num)) x,
    Fin.sum_univ_three]
  have h01 : coordPartial 0 (helicalMode k) = 0 := funext fun y ↦ by
    rw [coordPartial_helicalMode]
    simp [Fin.reduceEq]
  have h11 : coordPartial 1 (helicalMode k) = 0 := funext fun y ↦ by
    rw [coordPartial_helicalMode]
    simp [Fin.reduceEq]
  rw [h01, h11]
  have hz0 : coordPartial 0 (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
    simp [coordPartial_apply]
  have hz1 : coordPartial 1 (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
    simp [coordPartial_apply]
  rw [hz0, hz1, zero_add, zero_add]
  have h2 : coordPartial 2 (helicalMode k) =
      fun y ↦ (2 * Real.pi * (k : ℝ)) •
        WithLp.toLp 2 ![-Real.sin (2 * Real.pi * (k : ℝ) * y 2),
          Real.cos (2 * Real.pi * (k : ℝ) * y 2), 0] := by
    ext y i
    rw [coordPartial_helicalMode]
    fin_cases i <;> simp
  rw [h2]
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (2 * Real.pi * (k : ℝ)) •
        WithLp.toLp 2 ![-Real.sin (2 * Real.pi * (k : ℝ) * y 2),
          Real.cos (2 * Real.pi * (k : ℝ) * y 2), 0]) x :=
    ((contDiff_helical_vec
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).const_smul
      (2 * Real.pi * (k : ℝ))).differentiable one_ne_zero x
  have hpi : HasDerivAt (fun s : ℝ ↦ ![
      -Real.sin (2 * Real.pi * (k : ℝ) *
        ((x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2)),
      Real.cos (2 * Real.pi * (k : ℝ) *
        ((x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2)),
      0])
      ![-((2 * Real.pi * (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * x 2)),
        -(2 * Real.pi * (k : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * x 2), 0] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (hasDerivAt_helical_sin k x 2).neg
    · exact hasDerivAt_helical_cos k x 2
    · exact hasDerivAt_const 0 (0 : ℝ)
  have hvec :=
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hpi).const_smul (2 * Real.pi * (k : ℝ))
  rw [(hasDerivAt_coordPartial_line hd 2).unique hvec]
  ext i
  fin_cases i
  · change (2 * Real.pi * (k : ℝ)) *
        -((2 * Real.pi * (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * x 2)) =
      -((2 * Real.pi * (k : ℝ)) ^ 2) * Real.cos (2 * Real.pi * (k : ℝ) * x 2)
    ring
  · change (2 * Real.pi * (k : ℝ)) *
        (-(2 * Real.pi * (k : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * x 2)) =
      -((2 * Real.pi * (k : ℝ)) ^ 2) * Real.sin (2 * Real.pi * (k : ℝ) * x 2)
    ring
  · simp

theorem unitSobolevEnergy_zero_helicalMode (k : ℤ) :
    unitSobolevEnergy 0 (helicalMode k) = 1 := by
  rw [unitSobolevEnergy_zero]
  simp only [norm_helicalMode, one_pow, setIntegral_const, Measure.real,
    volume_unitPeriodicBox_eq 3, ENNReal.toReal_one, one_smul]

@[simp]
theorem unitSobolevEnergy_one_helicalMode (k : ℤ) :
    unitSobolevEnergy 1 (helicalMode k) = (2 * Real.pi * (k : ℝ)) ^ 2 := by
  rw [unitSobolevEnergy_succ_right 0 ((contDiff_helicalMode k).of_le (by norm_num)),
    Fin.sum_univ_three]
  have h01 : unitSobolevEnergy 0 (coordPartial 0 (helicalMode k)) = 0 := by
    rw [unitSobolevEnergy_zero]
    simp_rw [coordPartial_helicalMode]
    simp [Fin.reduceEq]
  have h11 : unitSobolevEnergy 0 (coordPartial 1 (helicalMode k)) = 0 := by
    rw [unitSobolevEnergy_zero]
    simp_rw [coordPartial_helicalMode]
    simp [Fin.reduceEq]
  rw [h01, h11, zero_add, zero_add, unitSobolevEnergy_zero]
  have hpt : ∀ x, ‖coordPartial 2 (helicalMode k) x‖ ^ 2 = (2 * Real.pi * (k : ℝ)) ^ 2 :=
      fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [coordPartial_helicalMode, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hid : (-(2 * Real.pi * (k : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * x 2)) ^ 2 +
        ((2 * Real.pi * (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * x 2)) ^ 2 =
        (2 * Real.pi * (k : ℝ)) ^ 2 *
          (Real.sin (2 * Real.pi * (k : ℝ) * x 2) ^ 2 +
            Real.cos (2 * Real.pi * (k : ℝ) * x 2) ^ 2) := by ring
    rw [hid, Real.sin_sq_add_cos_sq, mul_one]
  simp only [hpt, setIntegral_const, Measure.real, volume_unitPeriodicBox_eq 3, ENNReal.toReal_one,
    one_smul]

/-! ### 4. Stationary Zero-Mean Three-Dimensional Helical Beltrami Solutions -/

/-- Stationary non-constant zero-mean 3D helical Beltrami ITT velocity (`p = 0`) when
`(2 \pi k)^2 / \mathrm{Re}_\nu < \alpha_0`. -/
def stationaryHelicalVelocity (P : DimensionlessITT) (k : ℤ)
    (_t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt ((P.α₀ - (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) / P.Re_β) • helicalMode k x

theorem stationaryHelicalVelocity_def (P : DimensionlessITT) (k : ℤ) :
    stationaryHelicalVelocity P k = fun _ x ↦
      Real.sqrt ((P.α₀ - (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) / P.Re_β) • helicalMode k x := by
  rfl

@[simp, grind =]
theorem stationaryHelicalVelocity_apply (P : DimensionlessITT) (k : ℤ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    stationaryHelicalVelocity P k t x =
      Real.sqrt ((P.α₀ - (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) / P.Re_β) • helicalMode k x := by
  rfl

/-- Whenever `(2 \pi k)^2 / \mathrm{Re}_\nu < \alpha_0`, `stationaryHelicalVelocity P k` with zero
pressure solves the 3D dimensionless periodic ITT equations globally in time. -/
theorem isPeriodicITTSolutionOn_stationaryHelicalVelocity (P : DimensionlessITT) (k : ℤ)
    (hk : (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν < P.α₀) :
    IsPeriodicITTSolutionOn 3 P Set.univ (stationaryHelicalVelocity P k) (fun _ _ ↦ 0) := by
  let a : ℝ := Real.sqrt ((P.α₀ - (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) / P.Re_β)
  have ha_sq : a ^ 2 = (P.α₀ - (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) / P.Re_β :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hk.le) P.Re_β_pos.le)
  have hu_cd : ContDiff ℝ ∞ (Function.uncurry (stationaryHelicalVelocity P k)) := by
    rw [stationaryHelicalVelocity_def]
    exact ((contDiff_helicalMode k).comp contDiff_snd).const_smul a
  refine IsPeriodicITTSolutionOn.of_contDiff isOpen_univ hu_cd contDiff_const
    (fun _ _ ↦ by
      rw [stationaryHelicalVelocity_def]
      exact (isSpatiallyPeriodic_helicalMode k).const_smul a)
    (fun _ _ ↦ isSpatiallyPeriodic_zero 1)
    (fun _ _ x ↦ by
      rw [TauCeti.PDE.pointwiseDiv_apply, stationaryHelicalVelocity_def, fderiv_const_smul_uncond]
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (a • (fderiv ℝ (helicalMode k) x :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) = 0
      rw [map_smul, smul_eq_mul, ← TauCeti.PDE.pointwiseDiv_apply, pointwiseDiv_helicalMode,
        mul_zero])
    (fun t _ x ↦ ?_)
  have hdt : timeDerivVec (stationaryHelicalVelocity P k) t x = 0 := by
    rw [timeDerivVec_apply, stationaryHelicalVelocity_def]
    exact deriv_const t _
  have hconv : TauCeti.PDE.directionalConvection (stationaryHelicalVelocity P k t)
      (stationaryHelicalVelocity P k t) x = 0 := by
    rw [TauCeti.PDE.directionalConvection_apply, stationaryHelicalVelocity_def,
      fderiv_const_smul_uncond, smul_apply, map_smul, smul_smul,
      ← TauCeti.PDE.directionalConvection_apply, directionalConvection_helicalMode_self, smul_zero]
  have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  have hlap : Δ (stationaryHelicalVelocity P k t) x =
      (a * -((2 * Real.pi * (k : ℝ)) ^ 2)) • helicalMode k x := by
    rw [stationaryHelicalVelocity_def, laplacian_const_smul, laplacian_helicalMode, smul_smul]
  have hnorm2 : ‖stationaryHelicalVelocity P k t x‖ ^ 2 = a ^ 2 := by
    rw [stationaryHelicalVelocity_apply, norm_smul, norm_helicalMode, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hdt, hconv, hgrad, hlap, hnorm2, zero_add, zero_add, stationaryHelicalVelocity_apply,
    smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul, mul_assoc P.Re_β]
  have hcoeff : P.α₀ * a + P.Re_ν⁻¹ * (a * -((2 * Real.pi * (k : ℝ)) ^ 2)) -
      P.Re_β * (a ^ 2 * a) = 0 := by
    rw [ha_sq]
    dsimp only [a]
    have hβ0 := P.Re_β_pos.ne'
    field_simp
    ring
  dsimp only [a] at hcoeff ⊢
  rw [hcoeff, zero_smul]

/-- For `k \ne 0`, `stationaryHelicalVelocity P k t` is `1`-periodic with zero spatial mean. -/
theorem isPeriodicZeroMean_stationaryHelicalVelocity (P : DimensionlessITT) {k : ℤ}
    (hk : k ≠ 0) (t : ℝ) :
    IsPeriodicZeroMean 1 (stationaryHelicalVelocity P k t) := by
  rw [stationaryHelicalVelocity_def]
  exact (isPeriodicZeroMean_helicalMode hk).smul _

/-- Unit-box kinetic energy of `stationaryHelicalVelocity P k` when
`(2 \pi k)^2 / \mathrm{Re}_\nu \le \alpha_0`. -/
theorem unitSobolevEnergy_zero_stationaryHelicalVelocity (P : DimensionlessITT) (k : ℤ)
    (hk : (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν ≤ P.α₀) (t : ℝ) :
    unitSobolevEnergy 0 (stationaryHelicalVelocity P k t) =
      (P.α₀ - (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) / P.Re_β := by
  have hq : 0 ≤ (P.α₀ - (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) / P.Re_β :=
    div_nonneg (sub_nonneg.mpr hk) P.Re_β_pos.le
  rw [unitSobolevEnergy_zero]
  have hpt : ∀ x, ‖stationaryHelicalVelocity P k t x‖ ^ 2 =
      (P.α₀ - (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) / P.Re_β := fun x ↦ by
    rw [stationaryHelicalVelocity_apply, norm_smul, norm_helicalMode, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq]
  simp only [hpt, setIntegral_const, Measure.real, volume_unitPeriodicBox_eq 3, ENNReal.toReal_one,
    one_smul]

/-! ### 5. Decaying Zero-Mean Three-Dimensional Helical Beltrami Solutions -/

/-- Denominator `e^{2\gamma t}/a_0^2 + (\mathrm{Re}_\beta/\gamma)(e^{2\gamma t} - 1)` for a
decaying 3D helical mode with `\gamma = (2\pi k)^2 / \mathrm{Re}_\nu - \alpha_0 > 0`. -/
def decayingHelicalDenom (P : DimensionlessITT) (k : ℤ) (a₀ t : ℝ) : ℝ :=
  Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) / a₀ ^ 2 +
    (P.Re_β / ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀)) *
      (Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) - 1)

theorem decayingHelicalDenom_def (P : DimensionlessITT) (k : ℤ) (a₀ t : ℝ) :
    decayingHelicalDenom P k a₀ t =
      Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) / a₀ ^ 2 +
        (P.Re_β / ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀)) *
          (Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) - 1) := by rfl

@[simp, grind =]
theorem decayingHelicalDenom_apply (P : DimensionlessITT) (k : ℤ) (a₀ t : ℝ) :
    decayingHelicalDenom P k a₀ t =
      Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) / a₀ ^ 2 +
        (P.Re_β / ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀)) *
          (Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) - 1) := by rfl

/-- Open positivity time domain where `decayingHelicalDenom P k a₀ t > 0`. -/
def decayingHelicalDomain (P : DimensionlessITT) (k : ℤ) (a₀ : ℝ) : Set ℝ :=
  {t : ℝ | 0 < decayingHelicalDenom P k a₀ t}

theorem decayingHelicalDomain_def (P : DimensionlessITT) (k : ℤ) (a₀ : ℝ) :
    decayingHelicalDomain P k a₀ = {t : ℝ | 0 < decayingHelicalDenom P k a₀ t} := by rfl

@[simp, grind =]
theorem mem_decayingHelicalDomain_iff {P : DimensionlessITT} {k : ℤ} {a₀ t : ℝ} :
    t ∈ decayingHelicalDomain P k a₀ ↔ 0 < decayingHelicalDenom P k a₀ t := by rfl

/-- Openness of `decayingHelicalDomain P k a₀`. -/
theorem isOpen_decayingHelicalDomain (P : DimensionlessITT) (k : ℤ) (a₀ : ℝ) :
    IsOpen (decayingHelicalDomain P k a₀) := by
  rw [decayingHelicalDomain_def]
  exact isOpen_lt continuous_const
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _).add
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const)))

/-- Forward global existence `[0, \infty) \subseteq \mathrm{decayingHelicalDomain}(P, k, a_0)` when
`\alpha_0 < (2 \pi k)^2 / \mathrm{Re}_\nu` and `a_0 > 0`. -/
theorem Ici_subset_decayingHelicalDomain {P : DimensionlessITT} {k : ℤ} {a₀ : ℝ}
    (hk : P.α₀ < (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) (ha₀ : 0 < a₀) :
    Set.Ici (0 : ℝ) ⊆ decayingHelicalDomain P k a₀ := by
  intro t ht
  rw [mem_decayingHelicalDomain_iff, decayingHelicalDenom_apply]
  have hγ : 0 < (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀ := sub_pos.mpr hk
  have hexp : 1 ≤ Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hγ.le) ht)
  have h1 : 0 < Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) / a₀ ^ 2 :=
    div_pos (Real.exp_pos _) (sq_pos_of_pos ha₀)
  have h2 : 0 ≤ (P.Re_β / ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀)) *
      (Real.exp (2 * ((2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀) * t) - 1) :=
    mul_nonneg (div_nonneg P.Re_β_pos.le hγ.le) (sub_nonneg.mpr hexp)
  linarith

/-- Decaying helical mode amplitude
`a(t) = (\mathrm{decayingHelicalDenom}(P, k, a_0, t))^{-1/2}`. -/
def decayingHelicalAmplitude (P : DimensionlessITT) (k : ℤ) (a₀ t : ℝ) : ℝ :=
  (decayingHelicalDenom P k a₀ t) ^ (-(1 : ℝ) / 2)

theorem decayingHelicalAmplitude_def (P : DimensionlessITT) (k : ℤ) (a₀ t : ℝ) :
    decayingHelicalAmplitude P k a₀ t =
      (decayingHelicalDenom P k a₀ t) ^ (-(1 : ℝ) / 2) := by rfl

@[simp, grind =]
theorem decayingHelicalAmplitude_apply (P : DimensionlessITT) (k : ℤ) (a₀ t : ℝ) :
    decayingHelicalAmplitude P k a₀ t =
      (decayingHelicalDenom P k a₀ t) ^ (-(1 : ℝ) / 2) := by rfl

/-- Time-dependent decaying zero-mean 3D helical Beltrami ITT velocity `u(t, x) = a(t) w_k(x)`. -/
def decayingHelicalVelocity (P : DimensionlessITT) (k : ℤ) (a₀ : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  decayingHelicalAmplitude P k a₀ t • helicalMode k x

theorem decayingHelicalVelocity_def (P : DimensionlessITT) (k : ℤ) (a₀ : ℝ) :
    decayingHelicalVelocity P k a₀ = fun t x ↦
      decayingHelicalAmplitude P k a₀ t • helicalMode k x := by rfl

@[simp, grind =]
theorem decayingHelicalVelocity_apply (P : DimensionlessITT) (k : ℤ) (a₀ : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    decayingHelicalVelocity P k a₀ t x =
      decayingHelicalAmplitude P k a₀ t • helicalMode k x := by rfl

/-- Whenever `\alpha_0 < (2 \pi k)^2 / \mathrm{Re}_\nu` and `a_0 > 0`,
`decayingHelicalVelocity P k a₀` with zero pressure solves the 3D dimensionless periodic ITT
equations on `decayingHelicalDomain P k a₀`. -/
theorem isPeriodicITTSolutionOn_decayingHelicalVelocity (P : DimensionlessITT) (k : ℤ) {a₀ : ℝ}
    (hk : P.α₀ < (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν) (ha₀ : 0 < a₀) :
    IsPeriodicITTSolutionOn 3 P (decayingHelicalDomain P k a₀)
      (decayingHelicalVelocity P k a₀) (fun _ _ ↦ 0) := by
  let γ : ℝ := (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν - P.α₀
  have hγ : 0 < γ := sub_pos.mpr hk
  have hden_cd : ContDiff ℝ ∞ (fun t ↦ decayingHelicalDenom P k a₀ t) := by
    simp only [decayingHelicalDenom_apply]
    exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const _).add
      (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
        contDiff_const))
  have ha_cd : ContDiffOn ℝ ∞ (decayingHelicalAmplitude P k a₀)
      (decayingHelicalDomain P k a₀) := by
    have hlog := Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const (c := -(1 : ℝ) / 2)).mul (ContDiffOn.log hden_cd.contDiffOn
        fun t ht ↦ ne_of_gt (mem_decayingHelicalDomain_iff.mp ht)))
    refine hlog.congr fun t ht ↦ ?_
    dsimp only [Function.comp_apply]
    rw [decayingHelicalAmplitude_apply,
      Real.rpow_def_of_pos (mem_decayingHelicalDomain_iff.mp ht)]
    exact congrArg Real.exp (by ring)
  have hu_cd : ContDiffOn ℝ ∞ (Function.uncurry (decayingHelicalVelocity P k a₀))
      (decayingHelicalDomain P k a₀ ×ˢ Set.univ) := by
    rw [decayingHelicalVelocity_def]
    exact (ha_cd.comp contDiffOn_fst
      fun _ (hq : _ ∈ decayingHelicalDomain P k a₀ ×ˢ Set.univ) ↦ hq.1).smul
      ((contDiff_helicalMode k).comp contDiff_snd).contDiffOn
  refine IsPeriodicITTSolutionOn.of_contDiffOn (isOpen_decayingHelicalDomain P k a₀) hu_cd
    (fun t _ ↦ by
      rw [decayingHelicalVelocity_def]
      exact (isSpatiallyPeriodic_helicalMode k).const_smul (decayingHelicalAmplitude P k a₀ t))
    (fun _ _ ↦ isSpatiallyPeriodic_zero 1) (fun _ _ ↦ contDiff_const)
    (fun t _ x ↦ by
      rw [TauCeti.PDE.pointwiseDiv_apply, decayingHelicalVelocity_def, fderiv_const_smul_uncond]
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (decayingHelicalAmplitude P k a₀ t • (fderiv ℝ (helicalMode k) x :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) = 0
      rw [map_smul, smul_eq_mul, ← TauCeti.PDE.pointwiseDiv_apply, pointwiseDiv_helicalMode,
        mul_zero])
    (fun t ht x ↦ ?_)
  have hden_pos : 0 < decayingHelicalDenom P k a₀ t := mem_decayingHelicalDomain_iff.mp ht
  have ha_pos : 0 < decayingHelicalAmplitude P k a₀ t := by
    rw [decayingHelicalAmplitude_apply]
    exact Real.rpow_pos_of_pos hden_pos _
  have hden_deriv : HasDerivAt (decayingHelicalDenom P k a₀)
      (2 * γ * decayingHelicalDenom P k a₀ t + 2 * P.Re_β) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * γ * τ) (2 * γ) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * γ)
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * γ * τ))
        (2 * γ * Real.exp (2 * γ * t)) t :=
      ((Real.hasDerivAt_exp (2 * γ * t)).scomp t hlin).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hsum_d := (hexp_d.div_const (a₀ ^ 2)).add
      ((hexp_d.sub_const 1).const_mul (P.Re_β / γ))
    have hsum_d' : HasDerivAt (decayingHelicalDenom P k a₀)
        ((2 * γ * Real.exp (2 * γ * t)) / a₀ ^ 2 +
          (P.Re_β / γ) * (2 * γ * Real.exp (2 * γ * t))) t :=
      hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
        (decayingHelicalDenom_apply P k a₀ τ).symm)
    refine hsum_d'.congr_deriv ?_
    rw [decayingHelicalDenom_apply]
    change (2 * γ * Real.exp (2 * γ * t)) / a₀ ^ 2 +
        (P.Re_β / γ) * (2 * γ * Real.exp (2 * γ * t)) =
      2 * γ * (Real.exp (2 * γ * t) / a₀ ^ 2 + (P.Re_β / γ) * (Real.exp (2 * γ * t) - 1)) +
        2 * P.Re_β
    have hγ0 := hγ.ne'
    field_simp
    ring
  have ha_deriv : HasDerivAt (decayingHelicalAmplitude P k a₀)
      (-γ * decayingHelicalAmplitude P k a₀ t -
        P.Re_β * decayingHelicalAmplitude P k a₀ t ^ 3) t := by
    have hrp := hden_deriv.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hden_pos.ne')
    have hfun_a : (fun τ ↦ decayingHelicalDenom P k a₀ τ ^ (-(1 : ℝ) / 2)) =
        decayingHelicalAmplitude P k a₀ :=
      funext fun τ ↦ (decayingHelicalAmplitude_apply P k a₀ τ).symm
    rw [hfun_a] at hrp
    refine hrp.congr_deriv ?_
    have hpow1 : decayingHelicalDenom P k a₀ t ^ (-(1 : ℝ) / 2 - 1) =
        decayingHelicalAmplitude P k a₀ t ^ 3 := by
      rw [decayingHelicalAmplitude_apply, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hden_pos.le]
      congr 1
      norm_num
    have hpow2 : decayingHelicalDenom P k a₀ t * decayingHelicalAmplitude P k a₀ t ^ 3 =
        decayingHelicalAmplitude P k a₀ t := by
      rw [decayingHelicalAmplitude_apply, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hden_pos.le,
        ← Real.rpow_one_add' hden_pos.le (by norm_num)]
      congr 1
      norm_num
    rw [hpow1]
    calc (2 * γ * decayingHelicalDenom P k a₀ t + 2 * P.Re_β) *
          (-(1 : ℝ) / 2) * decayingHelicalAmplitude P k a₀ t ^ 3
        = -γ * (decayingHelicalDenom P k a₀ t * decayingHelicalAmplitude P k a₀ t ^ 3) -
          P.Re_β * decayingHelicalAmplitude P k a₀ t ^ 3 := by ring
      _ = -γ * decayingHelicalAmplitude P k a₀ t -
          P.Re_β * decayingHelicalAmplitude P k a₀ t ^ 3 := by rw [hpow2]
  have hdt : timeDerivVec (decayingHelicalVelocity P k a₀) t x =
      (-γ * decayingHelicalAmplitude P k a₀ t -
        P.Re_β * decayingHelicalAmplitude P k a₀ t ^ 3) • helicalMode k x := by
    rw [timeDerivVec_apply]
    have hfun : (fun τ ↦ decayingHelicalVelocity P k a₀ τ x) =
        fun τ ↦ decayingHelicalAmplitude P k a₀ τ • helicalMode k x :=
      funext fun τ ↦ decayingHelicalVelocity_apply P k a₀ τ x
    rw [hfun, (ha_deriv.smul_const (helicalMode k x)).deriv]
  have hconv : TauCeti.PDE.directionalConvection (decayingHelicalVelocity P k a₀ t)
      (decayingHelicalVelocity P k a₀ t) x = 0 := by
    rw [TauCeti.PDE.directionalConvection_apply, decayingHelicalVelocity_def,
      fderiv_const_smul_uncond, smul_apply, map_smul, smul_smul,
      ← TauCeti.PDE.directionalConvection_apply, directionalConvection_helicalMode_self, smul_zero]
  have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  have hlap : Δ (decayingHelicalVelocity P k a₀ t) x =
      (decayingHelicalAmplitude P k a₀ t * -((2 * Real.pi * (k : ℝ)) ^ 2)) •
        helicalMode k x := by
    rw [decayingHelicalVelocity_def, laplacian_const_smul, laplacian_helicalMode, smul_smul]
  have hnorm2 : ‖decayingHelicalVelocity P k a₀ t x‖ ^ 2 =
      decayingHelicalAmplitude P k a₀ t ^ 2 := by
    rw [decayingHelicalVelocity_apply, norm_smul, norm_helicalMode, mul_one,
      Real.norm_of_nonneg ha_pos.le]
  rw [hdt, hconv, hgrad, hlap, hnorm2, add_zero, add_zero, decayingHelicalVelocity_apply,
    smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul]
  congr 1
  dsimp only [γ]
  field_simp
  ring

/-- Unit-box kinetic energy `H_0(t) = a(t)^2` of `decayingHelicalVelocity P k a₀`. -/
theorem unitSobolevEnergy_zero_decayingHelicalVelocity (P : DimensionlessITT) (k : ℤ)
    (a₀ t : ℝ) :
    unitSobolevEnergy 0 (decayingHelicalVelocity P k a₀ t) =
      decayingHelicalAmplitude P k a₀ t ^ 2 := by
  rw [unitSobolevEnergy_zero, decayingHelicalVelocity_def]
  have hpt : ∀ x, ‖decayingHelicalAmplitude P k a₀ t • helicalMode k x‖ ^ 2 =
      decayingHelicalAmplitude P k a₀ t ^ 2 := fun _ ↦ by
    rw [norm_smul, norm_helicalMode, mul_one, Real.norm_eq_abs, sq_abs]
  simp only [hpt, setIntegral_const, Measure.real, volume_unitPeriodicBox_eq 3, ENNReal.toReal_one,
    one_smul]

/-- Unit-box enstrophy `H_1(t) = a(t)^2 (2 \pi k)^2` of `decayingHelicalVelocity P k a₀`. -/
theorem unitSobolevEnergy_one_decayingHelicalVelocity (P : DimensionlessITT) (k : ℤ)
    (a₀ t : ℝ) :
    unitSobolevEnergy 1 (decayingHelicalVelocity P k a₀ t) =
      decayingHelicalAmplitude P k a₀ t ^ 2 * (2 * Real.pi * (k : ℝ)) ^ 2 := by
  rw [decayingHelicalVelocity_def,
    unitSobolevEnergy_succ_right 0
      (((contDiff_helicalMode k).const_smul (decayingHelicalAmplitude P k a₀ t)).of_le
        (by norm_num)),
    Fin.sum_univ_three]
  have hterm : ∀ j : Fin 3, unitSobolevEnergy 0
      (coordPartial j (fun x ↦ decayingHelicalAmplitude P k a₀ t • helicalMode k x)) =
      decayingHelicalAmplitude P k a₀ t ^ 2 *
        unitSobolevEnergy 0 (coordPartial j (helicalMode k)) := fun j ↦ by
    have hcp : coordPartial j (fun x ↦ decayingHelicalAmplitude P k a₀ t • helicalMode k x) =
        fun x ↦ decayingHelicalAmplitude P k a₀ t • coordPartial j (helicalMode k) x :=
      funext fun x ↦ by
        rw [coordPartial_apply, coordPartial_apply, fderiv_const_smul_uncond, smul_apply]
    rw [hcp, unitSobolevEnergy_zero, unitSobolevEnergy_zero, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_periodicBox 3 1) fun x _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hterm 0, hterm 1, hterm 2, ← mul_add, ← mul_add]
  have hsum := unitSobolevEnergy_one_helicalMode k
  rw [unitSobolevEnergy_succ_right 0 ((contDiff_helicalMode k).of_le (by norm_num)),
    Fin.sum_univ_three, add_assoc] at hsum
  rw [add_assoc, hsum]

end Papers.arxiv_2206_00414

end
