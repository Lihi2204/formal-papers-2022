module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vanderbei, "Flat Map of a Sphere via
   Stress Minimization", arXiv:2204.02798 (v1), https://arxiv.org/abs/2204.02798. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ClairautSurface.Revolution
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stress Functional for Axisymmetric Sphere Flattening

This module formalizes the geometric setup, 3D axisymmetric surface-of-revolution grounding,
meridian arc-length calculation, tangential and circumferential stress components, two-component
and flattened-disk stress functionals, and compiled-source discrepancy disproofs for
axisymmetric maps
of the unit sphere onto a flat disk.

## Main declarations

* `northernInterval`, `meridianPoint`, `ggvProfile`, `IsAdmissibleProfile`: colatitude domain
  `[0, π / 2]`, unit-sphere meridian, GGV linear profile `θ ↦ θ`, and `C^2` admissibility.
* `unstretchedSphereMap`, `stretchedSphereMap`, `flattenedDiskMap`, `ggvFlattenedMap`: 3D
  axisymmetric surface-of-revolution embeddings in `ℝ³` grounding the sphere, stretched shell,
  flattened disk, and GGV polar map.
* `tangentialStress`, `radialRatio`, `circumferentialStress`, `stress2D`, `flatStress`:
  meridional and hoop stresses linked to `ParametricSurface.firstFundForm`, and total stress
  linked to the 2D Hausdorff surface integral over the northern unit hemisphere.
* `not_intervalIntegrable_flatStressIntegrand_of_map_zero_eq_one` and
  `intervalIntegrable_flatStressIntegrand_sqrt`: disproofs of finite stress under `f(0) = 1` and
  of infinite stress for `f(θ) = c √θ`.

## Source correspondence & errata

* `MinStressFlatMap.tex` (, Section 2–3, lines 199–355): colatitude coordinates,
  3D sphere and flattened-disk geometry, stresses `σ(θ)`, `ρ(θ)`, and stress functional `S(f)`.
* Line 268 prints `f(0) = 1` instead of `f(0) = 0`; any right-continuous profile with `f(0) ≠ 0`
  has infinite (non-integrable) stress.
* Lines 326–329 claim that `f(θ) ≈ c √θ` has infinite stress because `ρ(θ) → +∞`; for `c > 0`,
  `ρ(θ) → +∞` holds, yet the weighted stress integrand is uniformly bounded and integrable.
-/

public section

namespace Papers.arxiv_2204_02798

open Set Filter MeasureTheory intervalIntegral ParametricSurface PaperLib PaperLib.ParametricSurface
open scoped MeasureTheory

/-- The northern-hemisphere colatitude domain `[0, π / 2]`, where `θ = 0` is the north pole and
`θ = π / 2` is the equator. -/
noncomputable def northernInterval : Set ℝ := Icc 0 (Real.pi / 2)

theorem northernInterval_def : northernInterval = Icc 0 (Real.pi / 2) := by
  unfold northernInterval; rfl

@[simp, grind =]
theorem mem_northernInterval {θ : ℝ} : θ ∈ northernInterval ↔ 0 ≤ θ ∧ θ ≤ Real.pi / 2 := by
  rw [northernInterval_def]; exact Iff.rfl

theorem zero_lt_half_pi : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos

theorem zero_mem_northernInterval : (0 : ℝ) ∈ northernInterval :=
  mem_northernInterval.mpr ⟨le_rfl, le_of_lt zero_lt_half_pi⟩

theorem half_pi_mem_northernInterval : Real.pi / 2 ∈ northernInterval :=
  mem_northernInterval.mpr ⟨le_of_lt zero_lt_half_pi, le_rfl⟩

theorem uniqueDiffOn_northernInterval : UniqueDiffOn ℝ northernInterval := by
  rw [northernInterval_def]; exact uniqueDiffOn_Icc zero_lt_half_pi

theorem sin_pos_of_mem_northernInterval_of_ne_zero {θ : ℝ} (hθ : θ ∈ northernInterval)
    (h0 : θ ≠ 0) : 0 < Real.sin θ := by
  rcases mem_northernInterval.mp hθ with ⟨hlo, hhi⟩
  have hpos : 0 < θ := lt_of_le_of_ne hlo (Ne.symm h0)
  have hlt : θ < Real.pi := by linarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

theorem sin_ne_zero_of_mem_northernInterval_of_ne_zero {θ : ℝ} (hθ : θ ∈ northernInterval)
    (h0 : θ ≠ 0) : Real.sin θ ≠ 0 :=
  ne_of_gt (sin_pos_of_mem_northernInterval_of_ne_zero hθ h0)

theorem sin_nonneg_of_mem_northernInterval {θ : ℝ} (hθ : θ ∈ northernInterval) :
    0 ≤ Real.sin θ := by
  by_cases h0 : θ = 0
  · simp [h0]
  · exact le_of_lt (sin_pos_of_mem_northernInterval_of_ne_zero hθ h0)

theorem cos_nonneg_of_mem_northernInterval {θ : ℝ} (hθ : θ ∈ northernInterval) :
    0 ≤ Real.cos θ := by
  rcases mem_northernInterval.mp hθ with ⟨hlo, hhi⟩
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩

theorem cos_pos_of_mem_northernInterval_of_lt {θ : ℝ} (hθ : θ ∈ northernInterval)
    (hlt : θ < Real.pi / 2) : 0 < Real.cos θ := by
  rcases mem_northernInterval.mp hθ with ⟨hlo, _⟩
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩

/-- Unstretched unit-sphere meridian slice `(x(θ), y(θ)) = (sin θ, cos θ)` for colatitude `θ`. -/
noncomputable def meridianPoint (θ : ℝ) : ℝ × ℝ := (Real.sin θ, Real.cos θ)

theorem meridianPoint_def (θ : ℝ) : meridianPoint θ = (Real.sin θ, Real.cos θ) := by
  unfold meridianPoint; rfl

@[simp, grind =]
theorem meridianPoint_fst (θ : ℝ) : (meridianPoint θ).1 = Real.sin θ := by
  rw [meridianPoint_def]

@[simp, grind =]
theorem meridianPoint_snd (θ : ℝ) : (meridianPoint θ).2 = Real.cos θ := by
  rw [meridianPoint_def]

/-- Every point on the unstretched meridian lies on the unit circle `x(θ)^2 + y(θ)^2 = 1`. -/
theorem meridianPoint_norm_sq (θ : ℝ) :
    (meridianPoint θ).1 ^ 2 + (meridianPoint θ).2 ^ 2 = 1 := by
  simp [Real.sin_sq_add_cos_sq]

/-- The unstretched meridian is parametrized by arc length: `x'(θ)^2 + y'(θ)^2 = 1`. -/
theorem meridianPoint_speed_sq (θ : ℝ) :
    (deriv (fun t ↦ (meridianPoint t).1) θ) ^ 2 +
      (deriv (fun t ↦ (meridianPoint t).2) θ) ^ 2 = 1 := by
  have h1 : deriv (fun t ↦ (meridianPoint t).1) θ = Real.cos θ := by
    simp [(Real.hasDerivAt_sin θ).deriv]
  have h2 : deriv (fun t ↦ (meridianPoint t).2) θ = -Real.sin θ := by
    simp [(Real.hasDerivAt_cos θ).deriv]
  rw [h1, h2]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Tangential (meridional) stress `σ(θ) = √(f'(θ)^2 + g'(θ)^2) - 1` along the stretched meridian
curve `θ ↦ (f(θ), g(θ))`, using derivatives within `northernInterval`. -/
noncomputable def tangentialStress (f g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (derivWithin f northernInterval θ ^ 2 + derivWithin g northernInterval θ ^ 2) - 1

theorem tangentialStress_def (f g : ℝ → ℝ) (θ : ℝ) :
    tangentialStress f g θ =
      Real.sqrt
        (derivWithin f northernInterval θ ^ 2 + derivWithin g northernInterval θ ^ 2) - 1 := by
  unfold tangentialStress; rfl

@[simp, grind =]
theorem tangentialStress_apply (f g : ℝ → ℝ) (θ : ℝ) :
    tangentialStress f g θ =
      Real.sqrt
        (derivWithin f northernInterval θ ^ 2 + derivWithin g northernInterval θ ^ 2) - 1 := by
  rw [tangentialStress_def]

/-- For a flattened map (`g = 0`) with `f'(θ) ≥ 0`, the tangential stress reduces to `f'(θ) - 1`. -/
theorem tangentialStress_zero_of_nonneg {f : ℝ → ℝ} {θ : ℝ}
    (hf : 0 ≤ derivWithin f northernInterval θ) :
    tangentialStress f 0 θ = derivWithin f northernInterval θ - 1 := by
  have h0 : derivWithin (0 : ℝ → ℝ) northernInterval θ = 0 := by simp
  simp [h0, Real.sqrt_sq hf]

/-- Circumferential stretch ratio `f(θ) / sin θ`, continuously extended at the pole `θ = 0` by
`derivWithin f northernInterval 0`. -/
noncomputable def radialRatio (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ = 0 then derivWithin f northernInterval 0 else f θ / Real.sin θ

theorem radialRatio_def (f : ℝ → ℝ) (θ : ℝ) :
    radialRatio f θ = if θ = 0 then derivWithin f northernInterval 0 else f θ / Real.sin θ := by
  unfold radialRatio; rfl

@[simp, grind =]
theorem radialRatio_zero (f : ℝ → ℝ) :
    radialRatio f 0 = derivWithin f northernInterval 0 := by
  simp [radialRatio_def]

theorem radialRatio_of_ne_zero (f : ℝ → ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    radialRatio f θ = f θ / Real.sin θ := by
  simp [radialRatio_def, hθ]

theorem radialRatio_mul_sin {f : ℝ → ℝ} (hf0 : f 0 = 0) {θ : ℝ}
    (hθ : θ ∈ northernInterval) :
    radialRatio f θ * Real.sin θ = f θ := by
  by_cases h0 : θ = 0
  · simp [h0, hf0]
  · rw [radialRatio_of_ne_zero f h0, div_mul_cancel₀]
    exact sin_ne_zero_of_mem_northernInterval_of_ne_zero hθ h0

theorem radialRatio_add {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f northernInterval 0)
    (hg : DifferentiableWithinAt ℝ g northernInterval 0) (θ : ℝ) :
    radialRatio (f + g) θ = radialRatio f θ + radialRatio g θ := by
  by_cases h0 : θ = 0
  · subst h0
    simp [radialRatio_def, derivWithin_add hf hg]
  · simp [radialRatio_def, h0, add_div]

theorem radialRatio_smul {f : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f northernInterval 0) (c : ℝ) (θ : ℝ) :
    radialRatio (c • f) θ = c * radialRatio f θ := by
  by_cases h0 : θ = 0
  · subst h0
    simp [radialRatio_def, derivWithin_const_smul c hf]
  · simp [radialRatio_def, h0, mul_div_assoc]

theorem radialRatio_sub {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f northernInterval 0)
    (hg : DifferentiableWithinAt ℝ g northernInterval 0) (θ : ℝ) :
    radialRatio (f - g) θ = radialRatio f θ - radialRatio g θ := by
  by_cases h0 : θ = 0
  · subst h0
    simp [radialRatio_def, derivWithin_sub hf hg]
  · simp [radialRatio_def, h0, sub_div]

/-- Circumferential (hoop) stress `ρ(θ) = f(θ) / sin θ - 1` perpendicular to the meridian slice,
extended continuously at the pole `θ = 0` by `f'(0) - 1`. -/
noncomputable def circumferentialStress (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  radialRatio f θ - 1

theorem circumferentialStress_def (f : ℝ → ℝ) (θ : ℝ) :
    circumferentialStress f θ = radialRatio f θ - 1 := by
  unfold circumferentialStress; rfl

@[simp, grind =]
theorem circumferentialStress_apply (f : ℝ → ℝ) (θ : ℝ) :
    circumferentialStress f θ = radialRatio f θ - 1 := by
  rw [circumferentialStress_def]

theorem circumferentialStress_of_ne_zero (f : ℝ → ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    circumferentialStress f θ = f θ / Real.sin θ - 1 := by
  simp [radialRatio_of_ne_zero f hθ]

/-- A radial profile `f : ℝ → ℝ` is admissible if it is `C^2` on `[0, π / 2]` and maps the north
pole `θ = 0` to the origin `f(0) = 0`. -/
def IsAdmissibleProfile (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f northernInterval ∧ f 0 = 0

theorem isAdmissibleProfile_def (f : ℝ → ℝ) :
    IsAdmissibleProfile f ↔ ContDiffOn ℝ 2 f northernInterval ∧ f 0 = 0 := by
  unfold IsAdmissibleProfile; exact Iff.rfl

@[simp, grind =]
theorem isAdmissibleProfile_iff {f : ℝ → ℝ} :
    IsAdmissibleProfile f ↔ ContDiffOn ℝ 2 f northernInterval ∧ f 0 = 0 :=
  isAdmissibleProfile_def f

theorem IsAdmissibleProfile.contDiffOn {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ContDiffOn ℝ 2 f northernInterval :=
  (isAdmissibleProfile_def f).mp hf |>.1

theorem IsAdmissibleProfile.map_zero {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    f 0 = 0 :=
  (isAdmissibleProfile_def f).mp hf |>.2

theorem IsAdmissibleProfile.differentiableOn {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    DifferentiableOn ℝ f northernInterval :=
  hf.contDiffOn.differentiableOn (by decide)

theorem IsAdmissibleProfile.continuousOn {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ContinuousOn f northernInterval :=
  hf.differentiableOn.continuousOn

theorem IsAdmissibleProfile.continuousOn_derivWithin {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ContinuousOn (derivWithin f northernInterval) northernInterval :=
  hf.contDiffOn.continuousOn_derivWithin uniqueDiffOn_northernInterval (by decide)

theorem IsAdmissibleProfile.contDiffOn_derivWithin {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ContDiffOn ℝ 1 (derivWithin f northernInterval) northernInterval :=
  hf.contDiffOn.derivWithin uniqueDiffOn_northernInterval (by decide)

theorem IsAdmissibleProfile.differentiableOn_derivWithin {f : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) :
    DifferentiableOn ℝ (derivWithin f northernInterval) northernInterval :=
  hf.contDiffOn_derivWithin.differentiableOn (by decide)

theorem IsAdmissibleProfile.continuousOn_secondDerivWithin {f : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) :
    ContinuousOn (derivWithin (derivWithin f northernInterval) northernInterval)
      northernInterval :=
  hf.contDiffOn_derivWithin.continuousOn_derivWithin uniqueDiffOn_northernInterval le_rfl

theorem isAdmissibleProfile_zero : IsAdmissibleProfile 0 :=
  (isAdmissibleProfile_def 0).mpr ⟨contDiffOn_const, rfl⟩

theorem IsAdmissibleProfile.add {f g : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hg : IsAdmissibleProfile g) :
    IsAdmissibleProfile (f + g) :=
  (isAdmissibleProfile_def _).mpr
    ⟨hf.contDiffOn.add hg.contDiffOn, by simp [hf.map_zero, hg.map_zero]⟩

theorem IsAdmissibleProfile.smul {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) (c : ℝ) :
    IsAdmissibleProfile (c • f) :=
  (isAdmissibleProfile_def _).mpr ⟨hf.contDiffOn.const_smul c, by simp [hf.map_zero]⟩

theorem IsAdmissibleProfile.sub {f g : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hg : IsAdmissibleProfile g) :
    IsAdmissibleProfile (f - g) :=
  (isAdmissibleProfile_def _).mpr
    ⟨hf.contDiffOn.sub hg.contDiffOn, by simp [hf.map_zero, hg.map_zero]⟩

/-- The Gott–Goldberg–Vanderbei (GGV) azimuthal-equidistant radial profile `θ ↦ θ`. -/
def ggvProfile (θ : ℝ) : ℝ := θ

theorem ggvProfile_def (θ : ℝ) : ggvProfile θ = θ := by
  unfold ggvProfile; rfl

@[simp, grind =]
theorem ggvProfile_apply (θ : ℝ) : ggvProfile θ = θ :=
  ggvProfile_def θ

theorem isAdmissibleProfile_ggvProfile : IsAdmissibleProfile ggvProfile :=
  (isAdmissibleProfile_def _).mpr ⟨contDiffOn_id, rfl⟩

/-- Limit of `f(θ) / sin θ` as `θ → 0⁺` for a function differentiable within `[0, π / 2]` at `0`
with `f(0) = 0`. -/
theorem tendsto_radialRatio_nhdsWithin_zero {f : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f northernInterval 0) (hf0 : f 0 = 0) :
    Tendsto (fun θ ↦ f θ / Real.sin θ) (nhdsWithin 0 (Ioi 0))
      (nhds (derivWithin f northernInterval 0)) := by
  have hmem : northernInterval \ {0} ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (Real.pi / 2), isOpen_Iio, zero_lt_half_pi, ?_⟩
    rintro x ⟨hxlt, hxgt⟩
    exact ⟨mem_northernInterval.mpr ⟨le_of_lt hxgt, le_of_lt hxlt⟩, ne_of_gt hxgt⟩
  have hslope_f : Tendsto (fun θ ↦ θ⁻¹ * f θ) (nhdsWithin 0 (Ioi 0))
      (nhds (derivWithin f northernInterval 0)) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hf.hasDerivWithinAt).mono_left
      (le_inf inf_le_left (le_principal_iff.mpr hmem))
    refine ht.congr fun θ ↦ ?_
    simp [slope_def_field, hf0, div_eq_inv_mul]
  have hslope_sin : Tendsto (fun θ ↦ θ⁻¹ * Real.sin θ) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun x hx ↦ ne_of_gt hx
    have ht := (Real.hasDerivAt_sin 0).tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
    simpa using ht
  have hdiv : Tendsto (fun θ ↦ (θ⁻¹ * f θ) / (θ⁻¹ * Real.sin θ)) (nhdsWithin 0 (Ioi 0))
      (nhds (derivWithin f northernInterval 0 / 1)) :=
    hslope_f.div hslope_sin one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  field_simp [hθ0]

/-- Continuity of the circumferential stretch ratio `radialRatio f` on `[0, π / 2]`. -/
theorem continuousOn_radialRatio {f : ℝ → ℝ}
    (hf : ContinuousOn f northernInterval)
    (hf0_diff : DifferentiableWithinAt ℝ f northernInterval 0) (hf0 : f 0 = 0) :
    ContinuousOn (radialRatio f) northernInterval := by
  intro θ hθ
  by_cases h0 : θ = 0
  · subst h0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ht := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_radialRatio_nhdsWithin_zero hf0_diff hf0) ε hε
    rcases ht with ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
    rw [radialRatio_zero]
    by_cases hx0 : x = 0
    · simp [hx0, hε]
    · have hxpos : 0 < x := lt_of_le_of_ne (mem_northernInterval.mp hx).1 (Ne.symm hx0)
      rw [radialRatio_of_ne_zero f hx0]
      exact hdist hxpos hxd
  · have hsin : Real.sin θ ≠ 0 := sin_ne_zero_of_mem_northernInterval_of_ne_zero hθ h0
    have hcont_div : ContinuousWithinAt (fun x ↦ f x / Real.sin x) northernInterval θ :=
      (hf θ hθ).div Real.continuous_sin.continuousWithinAt hsin
    refine hcont_div.congr_of_eventuallyEq ?_ (radialRatio_of_ne_zero f h0)
    rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨|θ|, abs_pos.mpr h0, fun x hx _ ↦ ?_⟩
    have hx0 : x ≠ 0 := by
      intro hxz
      subst hxz
      simp at hx
    exact radialRatio_of_ne_zero f hx0

/-- Continuity of the circumferential stress `circumferentialStress f` on `[0, π / 2]`. -/
theorem continuousOn_circumferentialStress {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ContinuousOn (circumferentialStress f) northernInterval := by
  have h := (continuousOn_radialRatio hf.continuousOn
    (hf.differentiableOn 0 zero_mem_northernInterval) hf.map_zero).sub
    (continuousOn_const (c := (1 : ℝ)))
  exact h.congr fun θ _ ↦ circumferentialStress_def f θ

/-- Integrand of the general two-component stress functional for meridian profile `(f, g)`. -/
noncomputable def stress2DIntegrand (f g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ((tangentialStress f g θ) ^ 2 + (circumferentialStress f θ) ^ 2) * (2 * Real.pi * Real.sin θ)

theorem stress2DIntegrand_def (f g : ℝ → ℝ) (θ : ℝ) :
    stress2DIntegrand f g θ =
      ((tangentialStress f g θ) ^ 2 + (circumferentialStress f θ) ^ 2) *
        (2 * Real.pi * Real.sin θ) := by
  unfold stress2DIntegrand; rfl

/-- General two-component total surface stress functional
`∫_0^{π/2} (σ(θ)^2 + ρ(θ)^2) 2π sin θ dθ`. -/
noncomputable def stress2D (f g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), stress2DIntegrand f g θ

theorem stress2D_def (f g : ℝ → ℝ) :
    stress2D f g = ∫ θ in (0 : ℝ)..(Real.pi / 2), stress2DIntegrand f g θ := by
  unfold stress2D; rfl

/-- Integrand of the flattened-disk stress functional `S(f)`. -/
noncomputable def flatStressIntegrand (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ((derivWithin f northernInterval θ - 1) ^ 2 + (circumferentialStress f θ) ^ 2) *
    (2 * Real.pi * Real.sin θ)

theorem flatStressIntegrand_def (f : ℝ → ℝ) (θ : ℝ) :
    flatStressIntegrand f θ =
      ((derivWithin f northernInterval θ - 1) ^ 2 + (circumferentialStress f θ) ^ 2) *
        (2 * Real.pi * Real.sin θ) := by
  unfold flatStressIntegrand; rfl

/-- Flattened-disk stress functional
`S(f) = ∫_0^{π/2} ((f'(θ) - 1)^2 + (f(θ) / sin θ - 1)^2) 2π sin θ dθ`. -/
noncomputable def flatStress (f : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), flatStressIntegrand f θ

theorem flatStress_def (f : ℝ → ℝ) :
    flatStress f = ∫ θ in (0 : ℝ)..(Real.pi / 2), flatStressIntegrand f θ := by
  unfold flatStress; rfl

theorem continuousOn_flatStressIntegrand {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ContinuousOn (flatStressIntegrand f) northernInterval := by
  have h1 : ContinuousOn (fun θ ↦ (derivWithin f northernInterval θ - 1) ^ 2) northernInterval :=
    (hf.continuousOn_derivWithin.sub (continuousOn_const (c := (1 : ℝ)))).pow 2
  have h2 : ContinuousOn (fun θ ↦ (circumferentialStress f θ) ^ 2) northernInterval :=
    (continuousOn_circumferentialStress hf).pow 2
  have h3 : ContinuousOn (fun θ ↦ 2 * Real.pi * Real.sin θ) northernInterval :=
    (continuousOn_const (c := 2 * Real.pi)).mul Real.continuous_sin.continuousOn
  exact ((h1.add h2).mul h3).congr fun θ _ ↦ flatStressIntegrand_def f θ

theorem intervalIntegrable_flatStressIntegrand {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    IntervalIntegrable (flatStressIntegrand f) volume 0 (Real.pi / 2) := by
  refine (continuousOn_flatStressIntegrand hf).intervalIntegrable_of_Icc ?_
  exact le_of_lt zero_lt_half_pi

theorem flatStressIntegrand_nonneg {f : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ northernInterval) :
    0 ≤ flatStressIntegrand f θ := by
  rw [flatStressIntegrand_def]
  refine mul_nonneg ?_ ?_
  · positivity
  · exact mul_nonneg (by positivity) (sin_nonneg_of_mem_northernInterval hθ)

/-- The flattened-disk stress functional `S(f)` is nonnegative for every function `f`. -/
theorem flatStress_nonneg (f : ℝ → ℝ) : 0 ≤ flatStress f := by
  rw [flatStress_def]
  refine integral_nonneg (le_of_lt zero_lt_half_pi) fun θ hθ ↦ ?_
  exact flatStressIntegrand_nonneg (mem_northernInterval.mpr hθ)

/-- For a flattened profile (`g = 0`) with `f'(θ) ≥ 0` on `[0, π / 2]`,
`stress2D f 0 = flatStress f`. -/
theorem stress2D_zero_eq_flatStress {f : ℝ → ℝ}
    (hf : ∀ θ ∈ northernInterval, 0 ≤ derivWithin f northernInterval θ) :
    stress2D f 0 = flatStress f := by
  rw [stress2D_def, flatStress_def]
  refine integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (le_of_lt zero_lt_half_pi)] at hθ
  rw [stress2DIntegrand_def, flatStressIntegrand_def,
    tangentialStress_zero_of_nonneg (hf θ (mem_northernInterval.mpr hθ))]

/-- Benchmark evaluation: the degenerate zero map `f = 0` has total stress `S(0) = 4π`. -/
theorem flatStress_zero : flatStress 0 = 4 * Real.pi := by
  rw [flatStress_def]
  have heq : EqOn (flatStressIntegrand 0) (fun θ ↦ 4 * Real.pi * Real.sin θ)
      (uIcc 0 (Real.pi / 2)) := by
    intro θ _
    by_cases h0 : θ = 0
    · simp [flatStressIntegrand_def, radialRatio_def, h0]
    · simp [flatStressIntegrand_def, radialRatio_def, h0]
      ring
  rw [integral_congr heq, intervalIntegral.integral_const_mul]
  have hsin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by simp
  rw [hsin]
  ring

/-! ### 3D Axisymmetric Surface-of-Revolution Grounding -/

/-- The unstretched unit sphere in `ℝ³` parametrized by colatitude `θ = p 0` and longitude
`λ = p 1`: `(sin θ cos λ, sin θ sin λ, cos θ)`. -/
noncomputable def unstretchedSphereMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  ParametricSurface.surfaceOfRevolution Real.sin Real.cos

theorem unstretchedSphereMap_def :
    unstretchedSphereMap = ParametricSurface.surfaceOfRevolution Real.sin Real.cos := by
  unfold unstretchedSphereMap; rfl

@[simp, grind =]
theorem unstretchedSphereMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    unstretchedSphereMap p = ParametricSurface.surfaceOfRevolution Real.sin Real.cos p := by
  rw [unstretchedSphereMap_def]

/-- Every point of `unstretchedSphereMap` has Euclidean norm `1`. -/
theorem norm_unstretchedSphereMap (p : EuclideanSpace ℝ (Fin 2)) :
    ‖unstretchedSphereMap p‖ = 1 := by
  have hsq : ‖unstretchedSphereMap p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [unstretchedSphereMap_apply, surfaceOfRevolution_def, mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (p 1), Real.sin_sq_add_cos_sq (p 0),
      sq_nonneg (Real.sin (p 0))]
  nlinarith [norm_nonneg (unstretchedSphereMap p)]

/-- Every point of `unstretchedSphereMap` lies on the unit sphere `S² ⊂ ℝ³`. -/
theorem unstretchedSphereMap_mem_sphere (p : EuclideanSpace ℝ (Fin 2)) :
    unstretchedSphereMap p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_unstretchedSphereMap p)

theorem differentiableAt_unstretchedSphereMap (p : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ unstretchedSphereMap p := by
  rw [unstretchedSphereMap_def]
  exact differentiableAt_surfaceOfRevolution Real.differentiable_sin.differentiableAt
    Real.differentiable_cos.differentiableAt

/-- Axisymmetric stretched sphere map `(f(θ) cos λ, f(θ) sin λ, g(θ))` in `ℝ³`. -/
noncomputable def stretchedSphereMap (f g : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  ParametricSurface.surfaceOfRevolution f g

theorem stretchedSphereMap_def (f g : ℝ → ℝ) :
    stretchedSphereMap f g = ParametricSurface.surfaceOfRevolution f g := by
  unfold stretchedSphereMap; rfl

@[simp, grind =]
theorem stretchedSphereMap_apply (f g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stretchedSphereMap f g p = ParametricSurface.surfaceOfRevolution f g p := by
  rw [stretchedSphereMap_def]

/-- Fully flattened axisymmetric disk map `(f(θ) cos λ, f(θ) sin λ, 0)` in `z = 0`. -/
noncomputable def flattenedDiskMap (f : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  stretchedSphereMap f 0

theorem flattenedDiskMap_def (f : ℝ → ℝ) :
    flattenedDiskMap f = stretchedSphereMap f 0 := by unfold flattenedDiskMap; rfl

@[simp, grind =]
theorem flattenedDiskMap_apply (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    flattenedDiskMap f p = ParametricSurface.surfaceOfRevolution f 0 p := by
  rw [flattenedDiskMap_def, stretchedSphereMap_apply]

/-- The Gott–Goldberg–Vanderbei (GGV) azimuthal-equidistant flattened map in polar coordinates
`(r, φ) = (θ, λ)`, embedded in the equatorial plane as `(θ cos λ, θ sin λ, 0)`. -/
noncomputable def ggvFlattenedMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  flattenedDiskMap ggvProfile

theorem ggvFlattenedMap_def :
    ggvFlattenedMap = flattenedDiskMap ggvProfile := by unfold ggvFlattenedMap; rfl

@[simp, grind =]
theorem ggvFlattenedMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ggvFlattenedMap p = WithLp.toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), 0] := by
  rw [ggvFlattenedMap_def, flattenedDiskMap_apply, surfaceOfRevolution_def, ggvProfile_def]; rfl

/-- The `(0, 0)` entry of the first fundamental form of `stretchedSphereMap f g` is
`f'(θ)^2 + g'(θ)^2`. -/
theorem firstFundForm_stretchedSphereMap_zero_zero {f g : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (p 0)) (hg : DifferentiableAt ℝ g (p 0)) :
    firstFundForm (stretchedSphereMap f g) p 0 0 = deriv f (p 0) ^ 2 + deriv g (p 0) ^ 2 := by
  rw [stretchedSphereMap_def, firstFundForm_apply,
    inner_paramTangent_surfaceOfRevolution_zero_self hf hg]

/-- The `(1, 1)` entry of the first fundamental form of `stretchedSphereMap f g` is `f(θ)^2`. -/
theorem firstFundForm_stretchedSphereMap_one_one {f g : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (p 0)) (hg : DifferentiableAt ℝ g (p 0)) :
    firstFundForm (stretchedSphereMap f g) p 1 1 = f (p 0) ^ 2 := by
  rw [stretchedSphereMap_def, firstFundForm_apply,
    inner_paramTangent_surfaceOfRevolution_one_self hf hg]

/-- The first fundamental form of the unstretched unit sphere is `diag(1, sin^2 θ)`. -/
theorem firstFundForm_unstretchedSphereMap (p : EuclideanSpace ℝ (Fin 2)) :
    firstFundForm unstretchedSphereMap p = Matrix.diagonal ![1, Real.sin (p 0) ^ 2] := by
  rw [unstretchedSphereMap_def]
  refine firstFundForm_surfaceOfRevolution Real.differentiable_sin.differentiableAt
    Real.differentiable_cos.differentiableAt ?_
  rw [(Real.hasDerivAt_sin (p 0)).deriv, (Real.hasDerivAt_cos (p 0)).deriv]
  nlinarith [Real.sin_sq_add_cos_sq (p 0)]

/-- On `(0, π / 2)`, `σ(θ)` equals `√(I_{00}) - 1` for `stretchedSphereMap f g`. -/
theorem tangentialStress_eq_sqrt_firstFundForm {f g : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (lam : ℝ) (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    tangentialStress f g θ =
      Real.sqrt (firstFundForm (stretchedSphereMap f g) (WithLp.toLp 2 ![θ, lam]) 0 0) - 1 := by
  have hp0 : (WithLp.toLp 2 ![θ, lam] : EuclideanSpace ℝ (Fin 2)) 0 = θ := rfl
  have hmem : northernInterval ∈ nhds θ := by
    rw [northernInterval_def]; exact Icc_mem_nhds hθ.1 hθ.2
  rw [tangentialStress_def, derivWithin_of_mem_nhds hmem, derivWithin_of_mem_nhds hmem,
    firstFundForm_stretchedSphereMap_zero_zero (hp0.symm ▸ hf) (hp0.symm ▸ hg), hp0]

/-- On `(0, π / 2)` with `f(θ) ≥ 0`, `ρ(θ)` equals `√(I_{11}) / √(I^0_{11}) - 1`. -/
theorem circumferentialStress_eq_sqrt_firstFundForm_div {f g : ℝ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (lam : ℝ)
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (hf_nonneg : 0 ≤ f θ) :
    circumferentialStress f θ =
      Real.sqrt (firstFundForm (stretchedSphereMap f g) (WithLp.toLp 2 ![θ, lam]) 1 1) /
        Real.sqrt (firstFundForm unstretchedSphereMap (WithLp.toLp 2 ![θ, lam]) 1 1) - 1 := by
  have hp0 : (WithLp.toLp 2 ![θ, lam] : EuclideanSpace ℝ (Fin 2)) 0 = θ := rfl
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    sin_nonneg_of_mem_northernInterval (mem_northernInterval.mpr ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩)
  rw [circumferentialStress_of_ne_zero f (ne_of_gt hθ.1),
    firstFundForm_stretchedSphereMap_one_one (hp0.symm ▸ hf) (hp0.symm ▸ hg),
    firstFundForm_unstretchedSphereMap]
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.sqrt_sq hf_nonneg, Real.sqrt_sq hsin_nonneg]

/-- The surface area element of `unstretchedSphereMap` is `sin θ` on `θ ∈ [0, π / 2]`. -/
theorem surfaceAreaElement_unstretchedSphereMap {θ : ℝ} (hθ : θ ∈ northernInterval) (lam : ℝ) :
    surfaceAreaElement unstretchedSphereMap (WithLp.toLp 2 ![θ, lam]) = Real.sin θ := by
  rw [surfaceAreaElement_eq_sqrt_det_firstFundForm, firstFundForm_unstretchedSphereMap,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    Real.sqrt_sq (sin_nonneg_of_mem_northernInterval hθ)]

/-- Open parameter rectangle `(0, π / 2) × (0, 2π)` parametrizing the northern hemisphere. -/
noncomputable def northernParamDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo 0 (Real.pi / 2) ∧ p 1 ∈ Ioo 0 (2 * Real.pi)}

theorem northernParamDomain_def : northernParamDomain =
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo 0 (Real.pi / 2) ∧ p 1 ∈ Ioo 0 (2 * Real.pi)} := by
  unfold northernParamDomain; rfl

@[simp, grind =]
theorem mem_northernParamDomain {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ northernParamDomain ↔ p 0 ∈ Ioo 0 (Real.pi / 2) ∧ p 1 ∈ Ioo 0 (2 * Real.pi) := by
  rw [northernParamDomain_def]; rfl

private theorem measurableSet_northernParamDomain : MeasurableSet northernParamDomain := by
  rw [northernParamDomain_def]
  exact ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet

/-- The surface area element of `unstretchedSphereMap` is nonzero on `northernParamDomain`. -/
theorem surfaceAreaElement_unstretchedSphereMap_ne_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ northernParamDomain) : surfaceAreaElement unstretchedSphereMap p ≠ 0 := by
  have hp' := mem_northernParamDomain.mp hp
  have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hθ : p 0 ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt hp'.1.1, le_of_lt hp'.1.2⟩
  rw [hp_eq, surfaceAreaElement_unstretchedSphereMap hθ (p 1)]
  exact sin_ne_zero_of_mem_northernInterval_of_ne_zero hθ (ne_of_gt hp'.1.1)

/-- The parametrization `unstretchedSphereMap` is injective on `northernParamDomain`. -/
theorem injOn_unstretchedSphereMap_northernParamDomain :
    InjOn unstretchedSphereMap northernParamDomain := by
  intro p hp q hq heq
  have hp' := mem_northernParamDomain.mp hp
  have hq' := mem_northernParamDomain.mp hq
  have hθ : p 0 = q 0 := Real.injOn_cos
    ⟨le_of_lt hp'.1.1, by linarith [hp'.1.2, Real.pi_pos]⟩
    ⟨le_of_lt hq'.1.1, by linarith [hq'.1.2, Real.pi_pos]⟩
    (by simpa [unstretchedSphereMap_apply, surfaceOfRevolution_def] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq)
  have hsin_ne : Real.sin (p 0) ≠ 0 :=
    sin_ne_zero_of_mem_northernInterval_of_ne_zero
      (mem_northernInterval.mpr ⟨le_of_lt hp'.1.1, le_of_lt hp'.1.2⟩) (ne_of_gt hp'.1.1)
  have hcos : Real.cos (p 1) = Real.cos (q 1) := mul_left_cancel₀ (hθ ▸ hsin_ne) <| by
    simpa [unstretchedSphereMap_apply, surfaceOfRevolution_def, hθ] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  have hsin : Real.sin (p 1) = Real.sin (q 1) := mul_left_cancel₀ (hθ ▸ hsin_ne) <| by
    simpa [unstretchedSphereMap_apply, surfaceOfRevolution_def, hθ] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  have hcos_sub : Real.cos (p 1 - q 1) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; linarith [Real.sin_sq_add_cos_sq (q 1)]
  have hsin_sub : Real.sin (p 1 - q 1) = 0 := by rw [Real.sin_sub, hsin, hcos]; ring
  rcases Real.sin_eq_zero_iff.mp hsin_sub with ⟨k, hk⟩
  have hk_lt : (k : ℤ) < 2 := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith [hp'.2.2, hq'.2.1, hk] : (k : ℝ) * Real.pi < 2 * Real.pi) Real.pi_pos.le
  have hk_gt : (-2 : ℤ) < k := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith [hp'.2.1, hq'.2.2, hk] : (-2 : ℝ) * Real.pi < (k : ℝ) * Real.pi) Real.pi_pos.le
  have hk0 : k = 0 := by
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
    · exfalso; rw [← hk] at hcos_sub; simp at hcos_sub; norm_num at hcos_sub
    · rfl
    · exfalso; rw [← hk] at hcos_sub; simp at hcos_sub; norm_num at hcos_sub
  ext i; fin_cases i
  exacts [hθ, by dsimp; rw [hk0] at hk; simp at hk; linarith]

private noncomputable def coordEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_coordEquiv : MeasurePreserving coordEquiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- The 1D colatitude stress functional `stress2D f g` equals the 2D parameter-domain integral
over `(0, π / 2) × (0, 2π)` weighted by `sin θ`. -/
theorem stress2D_eq_integral_northernParamDomain (f g : ℝ → ℝ) :
    stress2D f g =
      ∫ p in northernParamDomain,
        (tangentialStress f g (p 0) ^ 2 + circumferentialStress f (p 0) ^ 2) * Real.sin (p 0) := by
  let F : ℝ → ℝ := fun θ ↦
    (tangentialStress f g θ ^ 2 + circumferentialStress f θ ^ 2) * Real.sin θ
  let S : Set (ℝ × ℝ) := Ioo 0 (Real.pi / 2) ×ˢ Ioo 0 (2 * Real.pi)
  have hpre : northernParamDomain = coordEquiv ⁻¹' S := by
    ext p; simp [coordEquiv, northernParamDomain_def, MeasurableEquiv.finTwoArrow, S]
  have h1 : (∫ p in northernParamDomain, F (p 0)) = ∫ z in S, F z.1 * (1 : ℝ) := by
    rw [hpre]
    simpa [coordEquiv, MeasurableEquiv.finTwoArrow] using
      measurePreserving_coordEquiv.setIntegral_preimage_emb coordEquiv.measurableEmbedding
        (fun z : ℝ × ℝ ↦ F z.1 * (1 : ℝ)) S
  have hprod : (∫ z in S, F z.1 * (1 : ℝ)) =
      (∫ θ in Ioo 0 (Real.pi / 2), F θ) * ∫ _ in Ioo 0 (2 * Real.pi), (1 : ℝ) := by
    rw [Measure.volume_eq_prod]; exact MeasureTheory.setIntegral_prod_mul F (fun _ : ℝ ↦ 1) _ _
  rw [h1, hprod, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal (by positivity), ← MeasureTheory.integral_mul_const,
    stress2D_def, intervalIntegral.integral_of_le zero_lt_half_pi.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  simp only [F, stress2DIntegrand_def]; ring

/-- The total stress functional `stress2D f g` equals the 2D Hausdorff surface integral of
`σ(θ)^2 + ρ(θ)^2` over `unstretchedSphereMap '' northernParamDomain ⊂ S²` with `θ = arccos(x₂)`. -/
theorem stress2D_eq_surfaceIntegral_northernHemisphere (f g : ℝ → ℝ) :
    stress2D f g =
      ∫ x in unstretchedSphereMap '' northernParamDomain,
        (tangentialStress f g (Real.arccos (x 2)) ^ 2 +
          circumferentialStress f (Real.arccos (x 2)) ^ 2) ∂μHE[2] := by
  rw [integral_image_eq_integral_mul_surfaceAreaElement measurableSet_northernParamDomain
    (fun p _ ↦ differentiableAt_unstretchedSphereMap p)
    (fun p hp ↦ surfaceAreaElement_unstretchedSphereMap_ne_zero hp)
    injOn_unstretchedSphereMap_northernParamDomain, stress2D_eq_integral_northernParamDomain]
  refine setIntegral_congr_fun measurableSet_northernParamDomain fun p hp ↦ ?_
  have hp' := mem_northernParamDomain.mp hp
  have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hθ_mem : p 0 ∈ northernInterval :=
    mem_northernInterval.mpr ⟨le_of_lt hp'.1.1, le_of_lt hp'.1.2⟩
  have harccos : Real.arccos (unstretchedSphereMap p 2) = p 0 := by
    have h2 : unstretchedSphereMap p 2 = Real.cos (p 0) := by
      simp [unstretchedSphereMap_apply, surfaceOfRevolution_def]
    rw [h2]
    exact Real.arccos_cos (le_of_lt hp'.1.1) (by linarith [hp'.1.2, Real.pi_pos])
  rw [harccos, hp_eq, surfaceAreaElement_unstretchedSphereMap hθ_mem (p 1)]; rfl

/-! ### Disproof of Finite Stress under the Boundary Condition `f(0) = 1` -/

private lemma exists_inv_lower_bound_of_map_zero_ne_zero {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f northernInterval 0) (hf0 : f 0 ≠ 0) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ Real.pi / 2 ∧ 0 < c ∧
      ∀ θ ∈ Ioc 0 δ, c * θ⁻¹ ≤ circumferentialStress f θ ^ 2 * (2 * Real.pi * Real.sin θ) := by
  set a : ℝ := |f 0|
  rcases Metric.continuousWithinAt_iff.mp hf (a / 2) (half_pos (abs_pos.mpr hf0)) with
    ⟨δ₁, hδ₁, hdist⟩
  set δ : ℝ := min (δ₁ / 2) (min (a / 4) (Real.pi / 2))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hδ₁) (lt_min (by positivity [abs_pos.mpr hf0]) zero_lt_half_pi)
  have hδ_pi : δ ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_a : δ ≤ a / 4 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨δ, 2 * Real.pi * (a / 4) ^ 2, hδ_pos, hδ_pi, by positivity [abs_pos.mpr hf0],
    fun θ hθ ↦ ?_⟩
  have hθ_mem : θ ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2.trans hδ_pi⟩
  have hf_close : |f θ - f 0| < a / 2 := by
    have hθ_dist : dist θ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact lt_of_le_of_lt hθ.2 ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
    simpa [Real.dist_eq] using hdist hθ_mem hθ_dist
  have hf_abs : a / 2 ≤ |f θ| := by
    have htri := abs_sub_abs_le_abs_sub (f 0) (f θ); rw [abs_sub_comm] at htri; linarith
  have hsin_pos : 0 < Real.sin θ :=
    sin_pos_of_mem_northernInterval_of_ne_zero hθ_mem (ne_of_gt hθ.1)
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ.1.le
  have hratio_lb : a / 4 / Real.sin θ ≤ |f θ / Real.sin θ - 1| := by
    have h1 : 1 ≤ a / 4 / Real.sin θ := (one_le_div hsin_pos).mpr (by linarith [hθ.2, hδ_a])
    have h2 : a / 2 / Real.sin θ ≤ |f θ / Real.sin θ| := by
      rw [abs_div, abs_of_pos hsin_pos]; exact div_le_div_of_nonneg_right hf_abs hsin_pos.le
    have h3 : |f θ / Real.sin θ| - 1 ≤ |f θ / Real.sin θ - 1| := by
      simpa [abs_one] using abs_sub_abs_le_abs_sub (f θ / Real.sin θ) 1
    linarith [show a / 2 / Real.sin θ - a / 4 / Real.sin θ = a / 4 / Real.sin θ by ring]
  have hsq_lb : (a / 4 / Real.sin θ) ^ 2 ≤ circumferentialStress f θ ^ 2 := by
    rw [circumferentialStress_of_ne_zero f (ne_of_gt hθ.1), ← sq_abs (f θ / Real.sin θ - 1)]
    exact pow_le_pow_left₀ (by positivity) hratio_lb 2
  calc
    2 * Real.pi * (a / 4) ^ 2 * θ⁻¹ ≤ 2 * Real.pi * (a / 4) ^ 2 * (Real.sin θ)⁻¹ := by gcongr
    _ = (a / 4 / Real.sin θ) ^ 2 * (2 * Real.pi * Real.sin θ) := by field_simp [ne_of_gt hsin_pos]
    _ ≤ circumferentialStress f θ ^ 2 * (2 * Real.pi * Real.sin θ) := by gcongr

private lemma lintegral_eq_top_of_inv_lower_bound {F : ℝ → ℝ} {δ c : ℝ}
    (hδ_pos : 0 < δ) (hδ_pi : δ ≤ Real.pi / 2) (hc : 0 < c)
    (hlb : ∀ θ ∈ Ioc 0 δ, c * θ⁻¹ ≤ F θ) :
    ∫⁻ θ in Ioc 0 (Real.pi / 2), ENNReal.ofReal (F θ) = ⊤ := by
  by_contra hlt
  have hcont : ContinuousOn (fun θ : ℝ ↦ c * θ⁻¹) (Ioc 0 δ) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx.1)
  have hle : ∫⁻ θ in Ioc 0 δ, ‖c * θ⁻¹‖ₑ ≤ ∫⁻ θ in Ioc 0 (Real.pi / 2), ENNReal.ofReal (F θ) :=
    le_trans (setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ by
        rw [Real.eNorm_eq_ofReal (by positivity [hθ.1])]; exact ENNReal.ofReal_le_ofReal (hlb θ hθ))
      (lintegral_mono_set (Ioc_subset_Ioc_right hδ_pi))
  have hinv_c : IntegrableOn (fun θ : ℝ ↦ c * θ⁻¹) (Ioc 0 δ) volume :=
    ⟨hcont.aestronglyMeasurable measurableSet_Ioc, lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hlt)⟩
  have hinv : IntervalIntegrable (fun θ : ℝ ↦ θ⁻¹) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le]
    exact IntegrableOn.congr_fun (hinv_c.const_mul c⁻¹)
      (fun _ _ ↦ by simp [ne_of_gt hc]) measurableSet_Ioc
  have hnot : ¬ IntervalIntegrable (fun θ : ℝ ↦ θ⁻¹) volume 0 δ := by
    rw [intervalIntegrable_inv_iff]; push Not; exact ⟨ne_of_lt hδ_pos, left_mem_uIcc⟩
  exact hnot hinv

private lemma not_intervalIntegrable_of_inv_lower_bound {F : ℝ → ℝ} {δ c : ℝ}
    (hδ_pos : 0 < δ) (hδ_pi : δ ≤ Real.pi / 2) (hc : 0 < c)
    (hlb : ∀ θ ∈ Ioc 0 δ, c * θ⁻¹ ≤ F θ) :
    ¬ IntervalIntegrable F volume 0 (Real.pi / 2) := fun hint ↦
  (lt_of_le_of_lt (lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_lt_half_pi.le).mp hint).2).ne
    (lintegral_eq_top_of_inv_lower_bound hδ_pos hδ_pi hc hlb)

private lemma two_pi_sin_nonneg {θ δ : ℝ} (hθ : θ ∈ Ioc 0 δ) (hδ : δ ≤ Real.pi / 2) :
    0 ≤ 2 * Real.pi * Real.sin θ := mul_nonneg (by positivity)
  (sin_nonneg_of_mem_northernInterval (mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2.trans hδ⟩))

/-- If `f` is continuous from the right at `θ = 0` with `f(0) ≠ 0`, then `ρ(θ)^2 · 2π sin θ` is
not integrable on `[0, π / 2]`. -/
theorem not_intervalIntegrable_circumferentialStress_sq_mul_of_map_zero_ne_zero {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f northernInterval 0) (hf0 : f 0 ≠ 0) :
    ¬ IntervalIntegrable (fun θ ↦ circumferentialStress f θ ^ 2 * (2 * Real.pi * Real.sin θ))
        volume 0 (Real.pi / 2) := by
  rcases exists_inv_lower_bound_of_map_zero_ne_zero hf hf0 with ⟨δ, c, hδ_pos, hδ_pi, hc, hlb⟩
  exact not_intervalIntegrable_of_inv_lower_bound hδ_pos hδ_pi hc hlb

/-- If `f` is continuous from the right at `θ = 0` with `f(0) ≠ 0`, then `flatStressIntegrand f` is
not integrable on `[0, π / 2]`. -/
theorem not_intervalIntegrable_flatStressIntegrand_of_map_zero_ne_zero {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f northernInterval 0) (hf0 : f 0 ≠ 0) :
    ¬ IntervalIntegrable (flatStressIntegrand f) volume 0 (Real.pi / 2) := by
  rcases exists_inv_lower_bound_of_map_zero_ne_zero hf hf0 with ⟨δ, c, hδ_pos, hδ_pi, hc, hlb⟩
  refine not_intervalIntegrable_of_inv_lower_bound hδ_pos hδ_pi hc fun θ hθ ↦ (hlb θ hθ).trans ?_
  rw [flatStressIntegrand_def]
  nlinarith [sq_nonneg (derivWithin f northernInterval θ - 1), two_pi_sin_nonneg hθ hδ_pi]

/-- Disproof of finite stress under `f(0) = 1`: every profile continuous from the right at `0` with
`f(0) = 1` has a non-integrable flattened stress integrand on `[0, π / 2]`. -/
theorem not_intervalIntegrable_flatStressIntegrand_of_map_zero_eq_one {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f northernInterval 0) (hf0 : f 0 = 1) :
    ¬ IntervalIntegrable (flatStressIntegrand f) volume 0 (Real.pi / 2) :=
  not_intervalIntegrable_flatStressIntegrand_of_map_zero_ne_zero hf (by simp [hf0])

/-- Disproof of finite two-component surface stress under `f(0) = 1`: for any vertical profile `g`,
if `f` is continuous from the right at `0` with `f(0) = 1`, `stress2DIntegrand f g` is not
integrable on `[0, π / 2]`. -/
theorem not_intervalIntegrable_stress2DIntegrand_of_map_zero_eq_one {f g : ℝ → ℝ}
    (hf : ContinuousWithinAt f northernInterval 0) (hf0 : f 0 = 1) :
    ¬ IntervalIntegrable (stress2DIntegrand f g) volume 0 (Real.pi / 2) := by
  rcases exists_inv_lower_bound_of_map_zero_ne_zero hf (by simp [hf0]) with
    ⟨δ, c, hδ_pos, hδ_pi, hc, hlb⟩
  refine not_intervalIntegrable_of_inv_lower_bound hδ_pos hδ_pi hc fun θ hθ ↦ (hlb θ hθ).trans ?_
  rw [stress2DIntegrand_def]
  nlinarith [sq_nonneg (tangentialStress f g θ), two_pi_sin_nonneg hθ hδ_pi]

/-- In `ℝ≥0∞`, the total flattened stress integral of any profile continuous at `0` with
`f(0) = 1` is literally `∞`. -/
theorem lintegral_flatStressIntegrand_eq_top_of_map_zero_eq_one {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f northernInterval 0) (hf0 : f 0 = 1) :
    ∫⁻ θ in Ioc 0 (Real.pi / 2), ENNReal.ofReal (flatStressIntegrand f θ) = ⊤ := by
  rcases exists_inv_lower_bound_of_map_zero_ne_zero hf (by simp [hf0]) with
    ⟨δ, c, hδ_pos, hδ_pi, hc, hlb⟩
  refine lintegral_eq_top_of_inv_lower_bound hδ_pos hδ_pi hc fun θ hθ ↦ (hlb θ hθ).trans ?_
  rw [flatStressIntegrand_def]
  nlinarith [sq_nonneg (derivWithin f northernInterval θ - 1), two_pi_sin_nonneg hθ hδ_pi]

/-- In `ℝ≥0∞`, the general two-component stress integral of any profile continuous from the right
at `0` with `f(0) = 1` is literally `∞`. -/
theorem lintegral_stress2DIntegrand_eq_top_of_map_zero_eq_one {f g : ℝ → ℝ}
    (hf : ContinuousWithinAt f northernInterval 0) (hf0 : f 0 = 1) :
    ∫⁻ θ in Ioc 0 (Real.pi / 2), ENNReal.ofReal (stress2DIntegrand f g θ) = ⊤ := by
  rcases exists_inv_lower_bound_of_map_zero_ne_zero hf (by simp [hf0]) with
    ⟨δ, c, hδ_pos, hδ_pi, hc, hlb⟩
  refine lintegral_eq_top_of_inv_lower_bound hδ_pos hδ_pi hc fun θ hθ ↦ (hlb θ hθ).trans ?_
  rw [stress2DIntegrand_def]
  nlinarith [sq_nonneg (tangentialStress f g θ), two_pi_sin_nonneg hθ hδ_pi]

/-- Any profile satisfying `f(0) = 1` cannot satisfy the Euler–Lagrange equation on `[0, π / 2]`,
since evaluating at `θ = 0` gives `-1 = 0`. -/
theorem not_eulerLagrangeODE_of_map_zero_eq_one {f : ℝ → ℝ} (hf0 : f 0 = 1) :
    ¬ (∀ θ ∈ northernInterval,
      Real.sin θ ^ 2 * derivWithin (derivWithin f northernInterval) northernInterval θ +
        Real.sin θ * Real.cos θ * derivWithin f northernInterval θ - f θ =
        Real.sin θ * Real.cos θ - Real.sin θ) := by
  intro hode
  have h0 := hode 0 zero_mem_northernInterval
  simp [hf0] at h0

/-- Non-vacuity witness for `f(0) = 1`: there exist `C^2` monotone profiles `f, g` on `[0, π / 2]`
with `f(0) = 1`, `g(π / 2) = 0`, `f' ≥ 0`, `g' ≤ 0` whose stress integrand is non-integrable. -/
theorem exists_smooth_monotone_map_zero_eq_one :
    ∃ f g : ℝ → ℝ, ContDiffOn ℝ 2 f northernInterval ∧ ContDiffOn ℝ 2 g northernInterval ∧
      f 0 = 1 ∧ g (Real.pi / 2) = 0 ∧
      (∀ θ ∈ northernInterval, 0 ≤ derivWithin f northernInterval θ) ∧
      (∀ θ ∈ northernInterval, derivWithin g northernInterval θ ≤ 0) ∧
      ¬ IntervalIntegrable (stress2DIntegrand f g) volume 0 (Real.pi / 2) := by
  refine ⟨fun θ ↦ 1 + θ, Real.cos, contDiffOn_const.add contDiffOn_id,
    Real.contDiff_cos.contDiffOn, by simp, Real.cos_pi_div_two, ?_, ?_, ?_⟩
  · intro θ hθ
    have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 northernInterval θ := by
      simpa using ((hasDerivAt_id θ).const_add (1 : ℝ)).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_northernInterval θ hθ)]; norm_num
  · intro θ hθ
    rw [(Real.hasDerivAt_cos θ).hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval θ hθ)]
    linarith [sin_nonneg_of_mem_northernInterval hθ]
  · exact not_intervalIntegrable_stress2DIntegrand_of_map_zero_eq_one
      (continuous_const.add continuous_id).continuousWithinAt (by simp)

/-! ### Square-Root Profile `f(θ) = c √θ`: Blow-Up of `ρ(θ)` with Finite Total Stress -/

/-- For `c > 0`, `ρ(θ) = c √θ / sin θ - 1` of `f(θ) = c √θ` diverges to `+∞` as `θ → 0⁺`. -/
theorem tendsto_circumferentialStress_sqrt {c : ℝ} (hc : 0 < c) :
    Tendsto (circumferentialStress (fun θ ↦ c * Real.sqrt θ)) (nhdsWithin 0 (Ioi 0)) atTop := by
  have hsqrt_tendsto : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto,
        Filter.eventually_of_mem self_mem_nhdsWithin fun _ hθ ↦ Real.sqrt_pos.mpr hθ⟩
  refine tendsto_atTop_mono' _ ?_ (((tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto).const_mul_atTop hc)
    |>.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hmem : Ioo (0 : ℝ) (Real.pi / 2) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Iio (Real.pi / 2), isOpen_Iio, zero_lt_half_pi, fun _ h ↦ ⟨h.2, h.1⟩⟩
  filter_upwards [hmem] with θ hθ
  have hsin_pos : 0 < Real.sin θ := sin_pos_of_mem_northernInterval_of_ne_zero
    (mem_northernInterval.mpr ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩) (ne_of_gt hθ.1)
  have hsqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ.1
  rw [circumferentialStress_of_ne_zero _ (ne_of_gt hθ.1)]
  have hdiv : c * (Real.sqrt θ)⁻¹ ≤ c * Real.sqrt θ / Real.sin θ := by
    have heq : c * (Real.sqrt θ)⁻¹ = c * Real.sqrt θ / θ := by
      have hsq : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.1.le
      field_simp [ne_of_gt hsqrt_pos, ne_of_gt hθ.1]; nlinarith
    rw [heq]; exact div_le_div_of_nonneg_left (by positivity) hsin_pos (Real.sin_le hθ.1.le)
  dsimp only [Function.comp_apply]; linarith

private lemma derivWithin_mul_sqrt {c θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    derivWithin (fun t ↦ c * Real.sqrt t) northernInterval θ = c / (2 * Real.sqrt θ) := by
  have hmem : θ ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2⟩
  rw [((Real.hasDerivAt_sqrt (ne_of_gt hθ.1)).const_mul c).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_northernInterval θ hmem)]; ring

/-- Disproof of infinite total stress for `f(θ) = c √θ`: although `ρ(θ) → +∞` as `θ → 0⁺` for
`c > 0`, `flatStressIntegrand f` is uniformly bounded on `(0, π / 2]` and integrable on
`[0, π / 2]`. -/
theorem intervalIntegrable_flatStressIntegrand_sqrt (c : ℝ) :
    IntervalIntegrable (flatStressIntegrand (fun θ ↦ c * Real.sqrt θ))
      volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_lt_half_pi.le]
  let g : ℝ → ℝ := fun θ ↦
    ((c / (2 * Real.sqrt θ) - 1) ^ 2 + (c * Real.sqrt θ / Real.sin θ - 1) ^ 2) *
      (2 * Real.pi * Real.sin θ)
  let J : Set ℝ := Ioc 0 (Real.pi / 2)
  have heq : EqOn (flatStressIntegrand (fun θ ↦ c * Real.sqrt θ)) g J := fun θ hθ ↦ by
    rw [flatStressIntegrand_def, derivWithin_mul_sqrt hθ,
      circumferentialStress_of_ne_zero _ (ne_of_gt hθ.1)]
  have hg_cont : ContinuousOn g J := by
    have h1 : ContinuousOn (fun θ : ℝ ↦ c / (2 * Real.sqrt θ) - 1) J :=
      (continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
        (fun θ (hθ : θ ∈ J) ↦ mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hθ.1)))).sub
        continuousOn_const
    have h2 : ContinuousOn (fun θ : ℝ ↦ c * Real.sqrt θ / Real.sin θ - 1) J :=
      ((continuousOn_const.mul Real.continuous_sqrt.continuousOn).div
        Real.continuous_sin.continuousOn (fun θ (hθ : θ ∈ J) ↦
          sin_ne_zero_of_mem_northernInterval_of_ne_zero
            (mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2⟩) (ne_of_gt hθ.1))).sub
        continuousOn_const
    exact ((h1.pow 2).add (h2.pow 2)).mul (continuousOn_const.mul Real.continuous_sin.continuousOn)
  let M : ℝ := (c ^ 2 / 2 + Real.pi + Real.pi * c ^ 2 + 2) * (2 * Real.pi)
  have hg_int : IntegrableOn g (Ioc 0 (Real.pi / 2)) volume := by
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hsin_pos : 0 < Real.sin θ := sin_pos_of_mem_northernInterval_of_ne_zero
      (mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2⟩) (ne_of_gt hθ.1)
    have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le hθ.1.le
    have hsin_le_one : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hsq_sqrt : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.1.le
    set u : ℝ := c / (2 * Real.sqrt θ)
    set v : ℝ := c * Real.sqrt θ / Real.sin θ
    have hterm1 : (u - 1) ^ 2 * Real.sin θ ≤ c ^ 2 / 2 + Real.pi := by
      have hsq : (u - 1) ^ 2 ≤ 2 * u ^ 2 + 2 := by nlinarith [sq_nonneg (u + 1)]
      have hprod : (2 * u ^ 2 + 2) * θ = c ^ 2 / 2 + 2 * θ := by
        have hne : Real.sqrt θ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hθ.1)
        dsimp only [u]; field_simp [hne]; rw [hsq_sqrt]; ring
      have h1 : (u - 1) ^ 2 * Real.sin θ ≤ (2 * u ^ 2 + 2) * θ := le_trans (by gcongr) (by gcongr)
      linarith [hθ.2]
    have hterm2 : (v - 1) ^ 2 * Real.sin θ ≤ Real.pi * c ^ 2 + 2 := by
      have hsq : (v - 1) ^ 2 ≤ 2 * v ^ 2 + 2 := by nlinarith [sq_nonneg (v + 1)]
      have hdiv_le : θ / Real.sin θ ≤ Real.pi / 2 := by
        rw [div_le_iff₀ hsin_pos]
        have hmul := mul_le_mul_of_nonneg_left (Real.mul_le_sin hθ.1.le hθ.2) zero_lt_half_pi.le
        linarith [show Real.pi / 2 * (2 / Real.pi * θ) = θ by field_simp [ne_of_gt Real.pi_pos]]
      have hprod : (2 * v ^ 2 + 2) * Real.sin θ = 2 * c ^ 2 * (θ / Real.sin θ) + 2 * Real.sin θ :=
        by dsimp only [v]; rw [div_pow, mul_pow, hsq_sqrt]; field_simp [ne_of_gt hsin_pos]
      have h1 : (v - 1) ^ 2 * Real.sin θ ≤ 2 * c ^ 2 * (θ / Real.sin θ) + 2 * Real.sin θ := by
        rw [← hprod]; gcongr
      nlinarith [sq_nonneg c]
    rw [Real.norm_of_nonneg (by dsimp only [g]; positivity),
      show g θ = ((u - 1) ^ 2 * Real.sin θ + (v - 1) ^ 2 * Real.sin θ) * (2 * Real.pi) by
        dsimp only [g, u, v]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact hg_int.congr_fun heq.symm measurableSet_Ioc

/-- For `c ≥ 0`, `stress2DIntegrand (fun θ ↦ c * Real.sqrt θ) 0` is integrable on `[0, π / 2]`. -/
theorem intervalIntegrable_stress2DIntegrand_sqrt {c : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable (stress2DIntegrand (fun θ ↦ c * Real.sqrt θ) 0) volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_lt_half_pi.le]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_lt_half_pi.le).mp
    (intervalIntegrable_flatStressIntegrand_sqrt c)).congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  rw [flatStressIntegrand_def, stress2DIntegrand_def, tangentialStress_zero_of_nonneg]
  rw [derivWithin_mul_sqrt hθ]; positivity

/-- In `ℝ≥0∞`, the flattened stress integral of `f(θ) = c √θ` is finite (`< ⊤`). -/
theorem lintegral_flatStressIntegrand_sqrt_lt_top (c : ℝ) :
    ∫⁻ θ in Ioc 0 (Real.pi / 2),
      ENNReal.ofReal (flatStressIntegrand (fun θ ↦ c * Real.sqrt θ) θ) < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_lt_half_pi.le).mp
      (intervalIntegrable_flatStressIntegrand_sqrt c)).2

/-- In `ℝ≥0∞`, the general two-component stress integral of `f(θ) = c √θ` with `g = 0` (`c ≥ 0`)
is finite (`< ⊤`). -/
theorem lintegral_stress2DIntegrand_sqrt_lt_top {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ θ in Ioc 0 (Real.pi / 2),
      ENNReal.ofReal (stress2DIntegrand (fun θ ↦ c * Real.sqrt θ) 0 θ) < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_lt_half_pi.le).mp
      (intervalIntegrable_stress2DIntegrand_sqrt hc)).2

/-- For `c ≠ 0`, the square-root profile `f(θ) = c √θ` is not differentiable within `[0, π / 2]`
at `θ = 0`, because its difference quotient `|c| / √θ` diverges to `+∞` as `θ → 0⁺`. -/
theorem not_differentiableWithinAt_sqrt_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ DifferentiableWithinAt ℝ (fun θ ↦ c * Real.sqrt θ) northernInterval 0 := by
  intro hdiff
  have hmem : northernInterval \ {0} ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (Real.pi / 2), isOpen_Iio, zero_lt_half_pi, ?_⟩
    rintro x ⟨hxlt, hxgt⟩
    exact ⟨mem_northernInterval.mpr ⟨le_of_lt hxgt, le_of_lt hxlt⟩, ne_of_gt hxgt⟩
  have hslope_nhds :
      Tendsto (fun θ ↦ ‖slope (fun t ↦ c * Real.sqrt t) 0 θ‖)
        (nhdsWithin 0 (Ioi 0))
        (nhds ‖derivWithin (fun t ↦ c * Real.sqrt t) northernInterval 0‖) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt).mono_left
      (le_inf inf_le_left (le_principal_iff.mpr hmem))).norm
  have hsqrt_tendsto : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto,
        Filter.eventually_of_mem self_mem_nhdsWithin fun _ hθ ↦ Real.sqrt_pos.mpr hθ⟩
  have hslope_atTop :
      Tendsto (fun θ ↦ ‖slope (fun t ↦ c * Real.sqrt t) 0 θ‖)
        (nhdsWithin 0 (Ioi 0)) atTop := by
    refine (((tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto).const_mul_atTop
      (abs_pos.mpr hc))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    have hθ0 : θ ≠ 0 := ne_of_gt hθ
    have hsqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
    have hsqrt0 : Real.sqrt θ ≠ 0 := ne_of_gt hsqrt_pos
    have hsq : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
    have hquot : slope (fun t ↦ c * Real.sqrt t) 0 θ = c * (Real.sqrt θ)⁻¹ := by
      rw [slope_def_field]
      simp only [Real.sqrt_zero, mul_zero, sub_zero]
      field_simp [hθ0, hsqrt0]
      nlinarith
    dsimp only [Function.comp_apply]
    rw [hquot, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hsqrt_pos]
  exact not_tendsto_nhds_of_tendsto_atTop hslope_atTop _ hslope_nhds

/-- For `c ≠ 0`, `f(θ) = c √θ` is not an admissible profile on `[0, π / 2]` because it fails to be
differentiable from the right at `θ = 0`. -/
theorem not_isAdmissibleProfile_sqrt {c : ℝ} (hc : c ≠ 0) :
    ¬ IsAdmissibleProfile (fun θ ↦ c * Real.sqrt θ) := fun hf ↦
  not_differentiableWithinAt_sqrt_zero hc (hf.differentiableOn 0 zero_mem_northernInterval)

/-! ### Sphere-Radius Rescaling Geometry -/

/-- The unstretched sphere of radius `R` in `ℝ³` parametrized by colatitude `θ = p 0` and
longitude `λ = p 1`: `(R sin θ cos λ, R sin θ sin λ, R cos θ)`. -/
noncomputable def sphereMapOfRadius (R : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  ParametricSurface.surfaceOfRevolution (fun θ ↦ R * Real.sin θ) (fun θ ↦ R * Real.cos θ)

theorem sphereMapOfRadius_def (R : ℝ) :
    sphereMapOfRadius R =
      ParametricSurface.surfaceOfRevolution (fun θ ↦ R * Real.sin θ) (fun θ ↦ R * Real.cos θ) := by
  unfold sphereMapOfRadius; rfl

@[simp, grind =]
theorem sphereMapOfRadius_apply (R : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sphereMapOfRadius R p =
      ParametricSurface.surfaceOfRevolution (fun θ ↦ R * Real.sin θ)
        (fun θ ↦ R * Real.cos θ) p := by
  rw [sphereMapOfRadius_def]

/-- Every point of `sphereMapOfRadius R` with `0 ≤ R` has Euclidean norm `R`. -/
theorem norm_sphereMapOfRadius {R : ℝ} (hR : 0 ≤ R) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖sphereMapOfRadius R p‖ = R := by
  have hsq : ‖sphereMapOfRadius R p‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [sphereMapOfRadius_apply, surfaceOfRevolution_def, mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (p 1), Real.sin_sq_add_cos_sq (p 0),
      sq_nonneg (R * Real.sin (p 0))]
  nlinarith [norm_nonneg (sphereMapOfRadius R p)]

/-- Rescaling the sphere radius by `R ≠ 0` leaves the tangential strain `(R f)'(θ) / R - 1`
invariant. -/
theorem tangentialStrain_rescaled_sphere {f : ℝ → ℝ} {θ R : ℝ}
    (hf : DifferentiableWithinAt ℝ f northernInterval θ) (hR : R ≠ 0) :
    derivWithin (R • f) northernInterval θ / R - 1 = derivWithin f northernInterval θ - 1 := by
  rw [derivWithin_const_smul R hf, smul_eq_mul, mul_div_cancel_left₀ _ hR]

/-- At the north pole `θ = 0`, the rescaled circumferential stretch ratio
`radialRatio (R • f) 0 / R` equals `derivWithin f northernInterval 0`. -/
theorem radialRatio_rescaled_sphere_zero {f : ℝ → ℝ} {R : ℝ}
    (hf : DifferentiableWithinAt ℝ f northernInterval 0) (hR : R ≠ 0) :
    radialRatio (R • f) 0 / R = derivWithin f northernInterval 0 := by
  rw [radialRatio_smul hf R 0, mul_div_cancel_left₀ _ hR, radialRatio_zero]

/-- Rescaling the sphere radius by `R ≠ 0` leaves the circumferential strain
`radialRatio (R • f) θ / R - 1` equal to `circumferentialStress f θ` for all `θ`. -/
theorem circumferentialStrain_rescaled_sphere {f : ℝ → ℝ} {R : ℝ}
    (hf : DifferentiableWithinAt ℝ f northernInterval 0) (hR : R ≠ 0) (θ : ℝ) :
    radialRatio (R • f) θ / R - 1 = circumferentialStress f θ := by
  rw [radialRatio_smul hf R θ, mul_div_cancel_left₀ _ hR, circumferentialStress_def]

/-- For a sphere of radius `R > 0` with unstretched meridian `(R sin θ, R cos θ)` and stretched
flattened meridian `(R f(θ), 0)`, the surface stress integral equals `R^2 · flatStress f`. -/
theorem flatStress_rescaled_sphere {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f northernInterval) {R : ℝ} (hR : 0 < R) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((derivWithin (R • f) northernInterval θ / R - 1) ^ 2 +
        (radialRatio (R • f) θ / R - 1) ^ 2) * (2 * Real.pi * (R * Real.sin θ)) * R) =
    R ^ 2 * flatStress f := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hf0 : DifferentiableWithinAt ℝ f northernInterval 0 := hf 0 zero_mem_northernInterval
  have heq : EqOn
      (fun θ ↦ ((derivWithin (R • f) northernInterval θ / R - 1) ^ 2 +
        (radialRatio (R • f) θ / R - 1) ^ 2) * (2 * Real.pi * (R * Real.sin θ)) * R)
      (fun θ ↦ R ^ 2 * flatStressIntegrand f θ)
      (uIcc 0 (Real.pi / 2)) := by
    intro θ hθ
    rw [uIcc_of_le zero_lt_half_pi.le] at hθ
    have hθ_mem : θ ∈ northernInterval := mem_northernInterval.mpr hθ
    dsimp only
    rw [tangentialStrain_rescaled_sphere (hf θ hθ_mem) hR0,
      circumferentialStrain_rescaled_sphere hf0 hR0 θ, flatStressIntegrand_def]
    ring
  rw [integral_congr heq, intervalIntegral.integral_const_mul, flatStress_def]

/-- Corollary of `flatStress_rescaled_sphere` for an admissible profile `f`. -/
theorem flatStress_rescaled_sphere_of_admissible {f : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) {R : ℝ} (hR : 0 < R) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((derivWithin (R • f) northernInterval θ / R - 1) ^ 2 +
        (radialRatio (R • f) θ / R - 1) ^ 2) * (2 * Real.pi * (R * Real.sin θ)) * R) =
    R ^ 2 * flatStress f :=
  flatStress_rescaled_sphere hf.differentiableOn hR

end Papers.arxiv_2204_02798
