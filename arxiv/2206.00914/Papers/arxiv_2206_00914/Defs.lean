module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions and Standing Assumptions for Non-Local Kinetic Traffic Models

This module formalizes the standing assumptions, microscopic particle update rules, direct and
inverse binary interaction maps, kernel moments, reflected kernel convolution, and velocity and
headway distribution moments for Chiarello and Tosin's non-local kinetic traffic models.

## Main declarations

- `IsForwardLookingKernel`: Standing Assumption 2.1 (`ass:B`) for forward-looking, non-negative,
  bounded interaction kernels compactly supported in `[0, η]`.
- `kernelMass`, `kernelFirstMoment`: Zeroth and first spatial moments `ℬ₀` and `ℬ₁` (`eq:B0.B1`).
- `reflectKernel`, `reflectKernel_convolution_apply`: Reflected kernel `B̃(y) = B(-y)` and its
  evaluation via `MeasureTheory.convolution` (`eq:1st_order.non-local`).
- `IsOptimalSpeed`: Standing Assumption 2.2 (`ass:V`) bounding `𝒱(ρ)` in `[0, 1]` for `ρ ≥ 0`.
- `IsGeneralisedFTLInteraction`: Standing Assumption 4.1 (`ass:Psi`) for headway interaction
  families `Ψ_λ(s) = λ s ψ_λ(s)`.
- `velDensity`, `velMomentum`, `velSecondMoment`, `velMeanSpeed`, `velEnergy`: Velocity moments
  on `[0, 1]`.
- `headwayDensity`, `headwayFirstMoment`, `headwaySecondMoment`, `headwayMean`, `headwayEnergy`:
  Space-headway moments on `(0, ∞)`.
- `ovParticleStep`, `ovLeaderStep`, `ovDirectVel`, `ovInverseVel`: Optimal speed particle updates
  (`eq:OV_particle.1`, `eq:OV_particle.2`) and binary interaction maps (`eq:int.OV`).
- `ftlParticleStep`, `ftlLeaderStep`, `ftlDirectVel`, `ftlInverseVel`: Follow-the-Leader particle
  updates (`eq:FTL_particle.1`, `eq:FTL_particle.2`) and binary interaction maps (`eq:int.FTL`).
- `genFTLParticleStep`, `genFTLLeaderStep`, `genFTLDirectHeadway`, `genFTLInteractionRate`:
  Generalised FTL particle updates (`eq:sFTL_particle.1`, `eq:sFTL_particle.2`), direct headway map
  (`eq:int.sFTL`), and cutoff interaction rate (`eq:Theta.3`).
- `linearGainIntegral_change_of_vars`, `hasDerivAt_intervalIntegral_zero_one`,
  `hasDerivAt_setIntegral_Ioi`: Shared linear change-of-variables and parametric differentiation
  under the integral sign helpers.

## Source correspondence

- `CfTa-kinetic_nonlocal.tex` (`arXiv:2206.00914v2`), Sections 2–4:
  `ass:B`, `ass:V`, `ass:Psi`, `eq:OV_particle.1`, `eq:OV_particle.2`, `eq:Theta.1`, `eq:int.OV`,
  `eq:1st_order.non-local`, `eq:FTL_particle.1`, `eq:FTL_particle.2`, `eq:int.FTL`, `eq:B0.B1`,
  `eq:sFTL_particle.1`, `eq:sFTL_particle.2`, `eq:Theta.3`, `eq:int.sFTL`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set Filter
open scoped Topology

/-! ### Standing Assumptions (`ass:B`, `ass:V`, `ass:Psi`) -/

/-- Standing Assumption 2.1 (`ass:B`): the interaction kernel `B : ℝ → ℝ` is non-negative,
measurable, vanishes outside `[0, η]` (`0 < η`), and is bounded above by `M_B`. -/
def IsForwardLookingKernel (B : ℝ → ℝ) (η M_B : ℝ) : Prop :=
  0 < η ∧ 0 ≤ M_B ∧ Measurable B ∧
    (∀ y : ℝ, 0 ≤ B y) ∧
    (∀ y : ℝ, y ∉ Icc 0 η → B y = 0) ∧
    (∀ y : ℝ, B y ≤ M_B)

lemma isForwardLookingKernel_def (B : ℝ → ℝ) (η M_B : ℝ) :
    IsForwardLookingKernel B η M_B ↔
      0 < η ∧ 0 ≤ M_B ∧ Measurable B ∧
        (∀ y : ℝ, 0 ≤ B y) ∧
        (∀ y : ℝ, y ∉ Icc 0 η → B y = 0) ∧
        (∀ y : ℝ, B y ≤ M_B) :=
  Iff.rfl

/-- A forward-looking kernel vanishes for negative relative positions `y < 0` (Remark 2.2). -/
lemma IsForwardLookingKernel.eq_zero_of_neg {B : ℝ → ℝ} {η M_B y : ℝ}
    (hB : IsForwardLookingKernel B η M_B) (hy : y < 0) : B y = 0 :=
  hB.2.2.2.2.1 y (fun h ↦ not_le.mpr hy h.1)

/-- A forward-looking kernel vanishes beyond its interaction horizon `y > η`. -/
lemma IsForwardLookingKernel.eq_zero_of_gt {B : ℝ → ℝ} {η M_B y : ℝ}
    (hB : IsForwardLookingKernel B η M_B) (hy : η < y) : B y = 0 :=
  hB.2.2.2.2.1 y (fun h ↦ not_le.mpr hy h.2)

/-- Every forward-looking kernel is integrable on `ℝ` with respect to Lebesgue measure. -/
lemma IsForwardLookingKernel.integrable {B : ℝ → ℝ} {η M_B : ℝ}
    (hB : IsForwardLookingKernel B η M_B) : Integrable B volume := by
  have h_eq : B = (Icc 0 η).indicator B := by
    ext y
    by_cases hy : y ∈ Icc 0 η
    · simp [hy]
    · simp [hy, hB.2.2.2.2.1 y hy]
  rw [h_eq]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  refine Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hB.2.2.1.aestronglyMeasurable
    (M := M_B) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (hB.2.2.2.1 y)]
  exact hB.2.2.2.2.2 y

/-- The first-moment integrand `y ↦ y * B y` of a forward-looking kernel is integrable on `ℝ`. -/
lemma IsForwardLookingKernel.integrable_mul_id {B : ℝ → ℝ} {η M_B : ℝ}
    (hB : IsForwardLookingKernel B η M_B) : Integrable (fun y ↦ y * B y) volume := by
  have h_eq : (fun y ↦ y * B y) = (Icc 0 η).indicator (fun y ↦ y * B y) := by
    ext y
    by_cases hy : y ∈ Icc 0 η
    · simp [hy]
    · simp [hy, hB.2.2.2.2.1 y hy]
  rw [h_eq]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  have hmeas : Measurable (fun y : ℝ ↦ y * B y) := measurable_id.mul hB.2.2.1
  refine Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hmeas.aestronglyMeasurable
    (M := η * M_B) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards with y hy
  rw [Real.norm_of_nonneg (mul_nonneg hy.1 (hB.2.2.2.1 y))]
  exact mul_le_mul hy.2 (hB.2.2.2.2.2 y) (hB.2.2.2.1 y) hB.1.le

/-- Zeroth spatial moment `ℬ₀ := ∫ y, B y` of an interaction kernel (`eq:B0.B1`). -/
noncomputable def kernelMass (B : ℝ → ℝ) : ℝ :=
  ∫ y : ℝ, B y

lemma kernelMass_def (B : ℝ → ℝ) : kernelMass B = ∫ y : ℝ, B y := rfl

/-- First spatial moment `ℬ₁ := ∫ y, y * B y` of an interaction kernel (`eq:B0.B1`). -/
noncomputable def kernelFirstMoment (B : ℝ → ℝ) : ℝ :=
  ∫ y : ℝ, y * B y

lemma kernelFirstMoment_def (B : ℝ → ℝ) : kernelFirstMoment B = ∫ y : ℝ, y * B y := rfl

lemma IsForwardLookingKernel.kernelMass_nonneg {B : ℝ → ℝ} {η M_B : ℝ}
    (hB : IsForwardLookingKernel B η M_B) : 0 ≤ kernelMass B :=
  integral_nonneg hB.2.2.2.1

lemma IsForwardLookingKernel.kernelFirstMoment_nonneg {B : ℝ → ℝ} {η M_B : ℝ}
    (hB : IsForwardLookingKernel B η M_B) : 0 ≤ kernelFirstMoment B := by
  refine integral_nonneg fun y ↦ ?_
  by_cases hy : y ∈ Icc 0 η
  · exact mul_nonneg hy.1 (hB.2.2.2.1 y)
  · simp [hB.2.2.2.2.1 y hy]

/-- If a forward-looking kernel has positive total mass `ℬ₀ > 0`, then its first moment
satisfies `ℬ₁ > 0` (`eq:ARZ` anisotropy discussion). -/
lemma IsForwardLookingKernel.kernelFirstMoment_pos {B : ℝ → ℝ} {η M_B : ℝ}
    (hB : IsForwardLookingKernel B η M_B) (hpos : 0 < kernelMass B) :
    0 < kernelFirstMoment B := by
  have hsupp : ∀ y, y ∉ Ioi (0 : ℝ) → y * B y = 0 := by
    intro y hy
    rcases lt_or_eq_of_le (not_lt.mp hy) with hlt | rfl
    · simp [hB.eq_zero_of_neg hlt]
    · simp
  have hrew : kernelFirstMoment B = ∫ y in Ioi (0 : ℝ), y * B y := by
    rw [kernelFirstMoment_def, ← integral_indicator measurableSet_Ioi]
    congr 1; ext y; by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy, hsupp]
  have hpos_B : 0 < ∫ y in Ioi (0 : ℝ), B y := by
    have hB_eq : ∫ y : ℝ, B y = ∫ y in Ioi (0 : ℝ), B y := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)} : Set ℝ) = 0)] with y hy
      by_cases hy0 : y ∈ Ioi (0 : ℝ)
      · simp [hy0]
      · have hle : y ≤ 0 := not_lt.mp hy0
        have hlt : y < 0 := lt_of_le_of_ne hle (by simpa using hy)
        simp [hy0, hB.eq_zero_of_neg hlt]
    rwa [← hB_eq]
  rw [hrew, integral_pos_iff_support_of_nonneg]
  · by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hae : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), y * B y = 0 :=
      (Measure.measure_support_eq_zero_iff (volume.restrict (Ioi (0 : ℝ)))).mp hzero
    have hae_B : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), B y = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with y hy hmul
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hy)
    have h0 : ∫ y in Ioi (0 : ℝ), B y = 0 := integral_eq_zero_of_ae hae_B
    linarith
  · intro y
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · exact mul_nonneg hy.le (hB.2.2.2.1 y)
    · simp [hsupp y hy]
  · exact hB.integrable_mul_id.integrableOn

/-- Reflected interaction kernel `B̃(y) := B(-y)` (`eq:1st_order.non-local`). -/
def reflectKernel (B : ℝ → ℝ) (y : ℝ) : ℝ :=
  B (-y)

@[simp]
lemma reflectKernel_apply (B : ℝ → ℝ) (y : ℝ) : reflectKernel B y = B (-y) := rfl

/-- Evaluation of the reflected kernel convolution `(B̃ * g)(x) = ∫ x_*, B(x_* - x) g(x_*)`
(`eq:1st_order.non-local`). -/
@[simp]
lemma reflectKernel_convolution_apply (B g : ℝ → ℝ) (x : ℝ) :
    (convolution (reflectKernel B) g (ContinuousLinearMap.mul ℝ ℝ) volume) x =
      ∫ xStar : ℝ, B (xStar - x) * g xStar := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply', reflectKernel_apply]
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := by
    refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
    have hfun : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) = fun t ↦ (-1 : ℝ) * t := by
      ext t; simp
    rw [hfun, Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have h1 : (∫ t : ℝ, B (-t) * g (x - t)) = ∫ t : ℝ, B t * g (x + t) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [sub_eq_add_neg]
  have h2 := integral_add_right_eq_self (fun u : ℝ ↦ B (u - x) * g u) x (μ := volume)
  rw [h1, ← h2]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  ring_nf

/-- Standing Assumption 2.2 (`ass:V`): the optimal speed function `𝒱 : ℝ → ℝ` satisfies
`0 ≤ 𝒱(ρ) ≤ 1` for all `ρ ≥ 0`. -/
def IsOptimalSpeed (V : ℝ → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → V ρ ∈ Icc (0 : ℝ) 1

lemma isOptimalSpeed_def (V : ℝ → ℝ) :
    IsOptimalSpeed V ↔ ∀ ρ : ℝ, 0 ≤ ρ → V ρ ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Standing Assumption 4.1 (`ass:Psi`): for `λ > 0` and `s ≥ 0`, `Ψ_λ(s) = λ s ψ_λ(s)` where
`0 ≤ ψ_λ(s) ≤ C` uniformly in `λ > 0, s ≥ 0` and `lim_{λ → 0⁺} ψ_λ(s) = 1` for every `s ≥ 0`. -/
def IsGeneralisedFTLInteraction (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∃ (ψ : ℝ → ℝ → ℝ) (C : ℝ),
    0 < C ∧
    (∀ lam s : ℝ, 0 < lam → 0 ≤ s → Ψ lam s = lam * s * ψ lam s) ∧
    (∀ lam s : ℝ, 0 < lam → 0 ≤ s → 0 ≤ ψ lam s ∧ ψ lam s ≤ C) ∧
    (∀ s : ℝ, 0 ≤ s → Tendsto (fun lam ↦ ψ lam s) (nhdsWithin 0 (Ioi 0)) (nhds 1))

lemma isGeneralisedFTLInteraction_def (Ψ : ℝ → ℝ → ℝ) :
    IsGeneralisedFTLInteraction Ψ ↔
      ∃ (ψ : ℝ → ℝ → ℝ) (C : ℝ),
        0 < C ∧
        (∀ lam s : ℝ, 0 < lam → 0 ≤ s → Ψ lam s = lam * s * ψ lam s) ∧
        (∀ lam s : ℝ, 0 < lam → 0 ≤ s → 0 ≤ ψ lam s ∧ ψ lam s ≤ C) ∧
        (∀ s : ℝ, 0 ≤ s → Tendsto (fun lam ↦ ψ lam s) (nhdsWithin 0 (Ioi 0)) (nhds 1)) :=
  Iff.rfl

/-! ### Velocity Moments on `[0, 1]` and Headway Moments on `(0, ∞)` -/

/-- Traffic density `ρ(x) := ∫₀¹ f(x, v) dv` as zeroth `v`-moment (`sect:kinetic`). -/
noncomputable def velDensity (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, f x v

lemma velDensity_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    velDensity f x = ∫ v in (0 : ℝ)..1, f x v := rfl

/-- Traffic momentum `ρ(x) u(x) := ∫₀¹ v f(x, v) dv` as first `v`-moment. -/
noncomputable def velMomentum (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v * f x v

lemma velMomentum_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    velMomentum f x = ∫ v in (0 : ℝ)..1, v * f x v := rfl

/-- Second velocity moment `ρ(x) E(x) := ∫₀¹ v² f(x, v) dv`. -/
noncomputable def velSecondMoment (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v ^ 2 * f x v

lemma velSecondMoment_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    velSecondMoment f x = ∫ v in (0 : ℝ)..1, v ^ 2 * f x v := rfl

/-- Mean traffic speed `u(x) := (1 / ρ(x)) ∫₀¹ v f(x, v) dv`. -/
noncomputable def velMeanSpeed (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  velMomentum f x / velDensity f x

lemma velMeanSpeed_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    velMeanSpeed f x = velMomentum f x / velDensity f x := rfl

/-- Kinetic energy per unit density `E(x) := (1 / ρ(x)) ∫₀¹ v² f(x, v) dv` (`eq:int.v^2Q`). -/
noncomputable def velEnergy (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  velSecondMoment f x / velDensity f x

lemma velEnergy_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    velEnergy f x = velSecondMoment f x / velDensity f x := rfl

@[simp]
lemma velDensity_mul_velMeanSpeed {f : ℝ → ℝ → ℝ} {x : ℝ} (hρ : velDensity f x ≠ 0) :
    velDensity f x * velMeanSpeed f x = velMomentum f x :=
  mul_div_cancel₀ _ hρ

@[simp]
lemma velDensity_mul_velEnergy {f : ℝ → ℝ → ℝ} {x : ℝ} (hρ : velDensity f x ≠ 0) :
    velDensity f x * velEnergy f x = velSecondMoment f x :=
  mul_div_cancel₀ _ hρ

/-- Traffic density `ρ(x) := ∫₀^∞ f(x, s) ds` for headway distributions (`sect:gen_FTL`). -/
noncomputable def headwayDensity (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), f x s

lemma headwayDensity_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    headwayDensity f x = ∫ s in Ioi (0 : ℝ), f x s := rfl

/-- First headway moment `ρ(x) h(x) := ∫₀^∞ s f(x, s) ds`. -/
noncomputable def headwayFirstMoment (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s * f x s

lemma headwayFirstMoment_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    headwayFirstMoment f x = ∫ s in Ioi (0 : ℝ), s * f x s := rfl

/-- Second headway moment `ρ(x) E(x) := ∫₀^∞ s² f(x, s) ds`. -/
noncomputable def headwaySecondMoment (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ 2 * f x s

lemma headwaySecondMoment_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    headwaySecondMoment f x = ∫ s in Ioi (0 : ℝ), s ^ 2 * f x s := rfl

/-- Mean space headway `h(x) := (1 / ρ(x)) ∫₀^∞ s f(x, s) ds` (`eq:int.s^2Q`). -/
noncomputable def headwayMean (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  headwayFirstMoment f x / headwayDensity f x

lemma headwayMean_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    headwayMean f x = headwayFirstMoment f x / headwayDensity f x := rfl

/-- Second-order headway energy `E(x) := (1 / ρ(x)) ∫₀^∞ s² f(x, s) ds` (`eq:int.s^2Q`). -/
noncomputable def headwayEnergy (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  headwaySecondMoment f x / headwayDensity f x

lemma headwayEnergy_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    headwayEnergy f x = headwaySecondMoment f x / headwayDensity f x := rfl

@[simp]
lemma headwayDensity_mul_headwayMean {f : ℝ → ℝ → ℝ} {x : ℝ} (hρ : headwayDensity f x ≠ 0) :
    headwayDensity f x * headwayMean f x = headwayFirstMoment f x :=
  mul_div_cancel₀ _ hρ

@[simp]
lemma headwayDensity_mul_headwayEnergy {f : ℝ → ℝ → ℝ} {x : ℝ} (hρ : headwayDensity f x ≠ 0) :
    headwayDensity f x * headwayEnergy f x = headwaySecondMoment f x :=
  mul_div_cancel₀ _ hρ

/-! ### Particle Update Rules and Binary Interaction Maps -/

/-- Discrete-time update for the optimal speed particle model (`eq:OV_particle.1`). -/
def ovParticleStep (dt a vOpt : ℝ) (theta : Bool) (xv : ℝ × ℝ) : ℝ × ℝ :=
  (xv.1 + xv.2 * dt, xv.2 + a * (if theta then 1 else 0) * (vOpt - xv.2))

@[simp]
lemma ovParticleStep_apply (dt a vOpt : ℝ) (theta : Bool) (x v : ℝ) :
    ovParticleStep dt a vOpt theta (x, v) =
      (x + v * dt, v + a * (if theta then 1 else 0) * (vOpt - v)) := rfl

/-- Direct binary speed update `v' = v + a (𝒱(ρ(x_*)) - v)` (`eq:int.OV`). -/
def ovDirectVel (a vOpt v : ℝ) : ℝ :=
  v + a * (vOpt - v)

@[simp]
lemma ovDirectVel_apply (a vOpt v : ℝ) : ovDirectVel a vOpt v = v + a * (vOpt - v) := rfl

/-- Inverse binary speed map `'v = v - (a / (1 - a))(𝒱(ρ(x_*)) - v)` (`sect:kinetic`). -/
noncomputable def ovInverseVel (a vOpt v : ℝ) : ℝ :=
  v - (a / (1 - a)) * (vOpt - v)

@[simp]
lemma ovInverseVel_apply (a vOpt v : ℝ) :
    ovInverseVel a vOpt v = v - (a / (1 - a)) * (vOpt - v) := rfl

lemma ovInverseVel_ovDirectVel {a : ℝ} (ha : a ≠ 1) (vOpt v : ℝ) :
    ovInverseVel a vOpt (ovDirectVel a vOpt v) = v := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  simp only [ovInverseVel_apply, ovDirectVel_apply]
  field_simp [h1]
  ring

lemma ovDirectVel_ovInverseVel {a : ℝ} (ha : a ≠ 1) (vOpt v : ℝ) :
    ovDirectVel a vOpt (ovInverseVel a vOpt v) = v := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  simp only [ovDirectVel_apply, ovInverseVel_apply]
  field_simp [h1]
  ring

/-- Discrete-time update for the Follow-the-Leader particle model (`eq:FTL_particle.1`). -/
def ftlParticleStep (dt lam vStar : ℝ) (theta : Bool) (xv : ℝ × ℝ) : ℝ × ℝ :=
  (xv.1 + xv.2 * dt, xv.2 + lam * (if theta then 1 else 0) * (vStar - xv.2))

@[simp]
lemma ftlParticleStep_apply (dt lam vStar : ℝ) (theta : Bool) (x v : ℝ) :
    ftlParticleStep dt lam vStar theta (x, v) =
      (x + v * dt, v + lam * (if theta then 1 else 0) * (vStar - v)) := rfl

/-- Direct FTL binary speed update `v' = v + λ(v_* - v)` (`eq:int.FTL`). -/
def ftlDirectVel (lam vStar v : ℝ) : ℝ :=
  v + lam * (vStar - v)

@[simp]
lemma ftlDirectVel_apply (lam vStar v : ℝ) : ftlDirectVel lam vStar v = v + lam * (vStar - v) := rfl

/-- Inverse FTL binary speed map `'v = v - (λ / (1 - λ))(v_* - v)` (`sect:FTL`). -/
noncomputable def ftlInverseVel (lam vStar v : ℝ) : ℝ :=
  v - (lam / (1 - lam)) * (vStar - v)

@[simp]
lemma ftlInverseVel_apply (lam vStar v : ℝ) :
    ftlInverseVel lam vStar v = v - (lam / (1 - lam)) * (vStar - v) := rfl

lemma ftlInverseVel_ftlDirectVel {lam : ℝ} (hlam : lam ≠ 1) (vStar v : ℝ) :
    ftlInverseVel lam vStar (ftlDirectVel lam vStar v) = v := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  simp only [ftlInverseVel_apply, ftlDirectVel_apply]
  field_simp [h1]
  ring

lemma ftlDirectVel_ftlInverseVel {lam : ℝ} (hlam : lam ≠ 1) (vStar v : ℝ) :
    ftlDirectVel lam vStar (ftlInverseVel lam vStar v) = v := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  simp only [ftlDirectVel_apply, ftlInverseVel_apply]
  field_simp [h1]
  ring

/-- Discrete-time update for the generalised FTL particle model (`eq:sFTL_particle.1`). -/
def genFTLParticleStep (V psi : ℝ → ℝ) (dt : ℝ) (theta : Bool) (sStar : ℝ) (xs : ℝ × ℝ) :
    ℝ × ℝ :=
  (xs.1 + V xs.2 * dt, xs.2 + (if theta then 1 else 0) * (psi sStar - psi xs.2))

@[simp]
lemma genFTLParticleStep_apply (V psi : ℝ → ℝ) (dt : ℝ) (theta : Bool) (sStar x s : ℝ) :
    genFTLParticleStep V psi dt theta sStar (x, s) =
      (x + V s * dt, s + (if theta then 1 else 0) * (psi sStar - psi s)) := rfl

/-- Direct generalised FTL headway update `s' = s + Ψ_λ(s_*) - Ψ_λ(s)` (`eq:int.sFTL`). -/
def genFTLDirectHeadway (psi : ℝ → ℝ) (s sStar : ℝ) : ℝ :=
  s + psi sStar - psi s

@[simp]
lemma genFTLDirectHeadway_apply (psi : ℝ → ℝ) (s sStar : ℝ) :
    genFTLDirectHeadway psi s sStar = s + psi sStar - psi s := rfl

/-- Cutoff interaction probability `(1 / λ) χ(s' ≥ 0) B(x_* - x) Δt` (`eq:Theta.3`). -/
noncomputable def genFTLInteractionRate (B psi : ℝ → ℝ) (lam dt x xStar s sStar : ℝ) : ℝ :=
  (1 / lam) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * B (xStar - x) * dt

@[simp]
lemma genFTLInteractionRate_apply (B psi : ℝ → ℝ) (lam dt x xStar s sStar : ℝ) :
    genFTLInteractionRate B psi lam dt x xStar s sStar =
      (1 / lam) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * B (xStar - x) * dt :=
  rfl

/-- Discrete-time update for the non-interacting leader vehicle in the optimal speed model
(`eq:OV_particle.2`). -/
def ovLeaderStep (dt : ℝ) (xvStar : ℝ × ℝ) : ℝ × ℝ :=
  (xvStar.1 + xvStar.2 * dt, xvStar.2)

@[simp]
lemma ovLeaderStep_apply (dt xStar vStar : ℝ) :
    ovLeaderStep dt (xStar, vStar) = (xStar + vStar * dt, vStar) := rfl

/-- Under Assumption `ass:B`, the Bernoulli interaction probability `B(y) Δt` (`eq:Theta.1`) lies in
`[0, 1]` whenever `0 ≤ Δt` and `Δt * M_B ≤ 1`. -/
lemma IsForwardLookingKernel.interactionProb_mem_Icc {B : ℝ → ℝ} {η M_B dt y : ℝ}
    (hB : IsForwardLookingKernel B η M_B) (hdt : 0 ≤ dt) (hdtM : dt * M_B ≤ 1) :
    B y * dt ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (hB.2.2.2.1 y) hdt, ?_⟩
  calc
    B y * dt ≤ M_B * dt := mul_le_mul_of_nonneg_right (hB.2.2.2.2.2 y) hdt
    _ = dt * M_B := mul_comm _ _
    _ ≤ 1 := hdtM

/-- Discrete-time update for the non-interacting leading vehicle in the FTL model
(`eq:FTL_particle.2`). -/
def ftlLeaderStep (dt : ℝ) (xvStar : ℝ × ℝ) : ℝ × ℝ :=
  (xvStar.1 + xvStar.2 * dt, xvStar.2)

@[simp]
lemma ftlLeaderStep_apply (dt xStar vStar : ℝ) :
    ftlLeaderStep dt (xStar, vStar) = (xStar + vStar * dt, vStar) := rfl

/-- Discrete-time update for the non-interacting leading vehicle in the generalised FTL model
(`eq:sFTL_particle.2`). -/
def genFTLLeaderStep (V : ℝ → ℝ) (dt : ℝ) (xsStar : ℝ × ℝ) : ℝ × ℝ :=
  (xsStar.1 + V xsStar.2 * dt, xsStar.2)

@[simp]
lemma genFTLLeaderStep_apply (V : ℝ → ℝ) (dt xStar sStar : ℝ) :
    genFTLLeaderStep V dt (xStar, sStar) = (xStar + V sStar * dt, sStar) := rfl

/-- Under Assumption `ass:B`, the cutoff Bernoulli interaction probability
`(1 / λ) χ(s' ≥ 0) B(x_* - x) Δt` (`eq:Theta.3`) lies in `[0, 1]` whenever `λ > 0`, `0 ≤ Δt`,
and `Δt * M_B ≤ λ`. -/
lemma IsForwardLookingKernel.genFTLInteractionRate_mem_Icc {B : ℝ → ℝ} {η M_B : ℝ}
    (psi : ℝ → ℝ) {lam dt x xStar s sStar : ℝ}
    (hB : IsForwardLookingKernel B η M_B) (hlam : 0 < lam) (hdt : 0 ≤ dt)
    (hdtM : dt * M_B ≤ lam) :
    genFTLInteractionRate B psi lam dt x xStar s sStar ∈ Icc (0 : ℝ) 1 := by
  rw [genFTLInteractionRate_apply]
  have hchi_nn : (0 : ℝ) ≤ if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0 := by
    split_ifs <;> norm_num
  have hchi_le : (if 0 ≤ genFTLDirectHeadway psi s sStar then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg zero_le_one hlam.le) hchi_nn)
    (hB.2.2.2.1 _)) hdt, ?_⟩
  calc
    (1 / lam) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * B (xStar - x) * dt
      ≤ (1 / lam) * 1 * M_B * dt := by
        refine mul_le_mul_of_nonneg_right ?_ hdt
        refine mul_le_mul ?_ (hB.2.2.2.2.2 _) (hB.2.2.2.1 _) ?_
        · exact mul_le_mul_of_nonneg_left hchi_le (div_nonneg zero_le_one hlam.le)
        · exact mul_nonneg (div_nonneg zero_le_one hlam.le) zero_le_one
    _ = (dt * M_B) / lam := by ring
    _ ≤ 1 := (div_le_one hlam).mpr hdtM

/-! ### Shared Linear Change-of-Variables & Parametric Integral Differentiation Helpers -/

/-- Shared 1D linear change-of-variables identity on `[0, 1]` for `w ↦ w + α (target - w)`
with `α ∈ [0, 1)` and `target ∈ [0, 1]`, used by both optimal speed (`eq:int.OV`) and
Follow-the-Leader (`eq:int.FTL`) strong-to-weak transitions. -/
lemma linearGainIntegral_change_of_vars {α target : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (htarget : target ∈ Icc (0 : ℝ) 1) (φ g : ℝ → ℝ) :
    (∫ v in (0 : ℝ)..1,
        φ v * ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g (v - (α / (1 - α)) * (target - v)))) =
      ∫ w in (0 : ℝ)..1, φ (w + α * (target - w)) * g w := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have h1ane : 1 - α ≠ 0 := h1a.ne'
  have hlo : -α * target / (1 - α) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [hα0, htarget.1]) h1a.le
  have hhi : 1 ≤ (1 - α * target) / (1 - α) := by
    rw [le_div_iff₀ h1a]
    nlinarith [hα0, htarget.2]
  have hrew_inv : ∀ v, v - (α / (1 - α)) * (target - v) = (v - α * target) / (1 - α) := by
    intro v; field_simp [h1ane]; ring
  have hrew_dir : ∀ w, w + α * (target - w) = (1 - α) * w + α * target := fun w ↦ by ring
  have hsub :
      (∫ v in (0 : ℝ)..1,
        φ v * ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g ((v - α * target) / (1 - α)))) =
      (1 - α) * ∫ w in (-α * target / (1 - α))..((1 - α * target) / (1 - α)),
        φ ((1 - α) * w + α * target) * ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g w) := by
    have hcomp := intervalIntegral.integral_comp_div_sub h1ane (α * target / (1 - α))
      (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun w ↦ φ ((1 - α) * w + α * target) * ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g w))
    have hsimp :
        (∫ v in (0 : ℝ)..1,
          φ ((1 - α) * (v / (1 - α) - α * target / (1 - α)) + α * target) *
            ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g (v / (1 - α) - α * target / (1 - α)))) =
        ∫ v in (0 : ℝ)..1,
          φ v * ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g ((v - α * target) / (1 - α))) := by
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have hv1 : v / (1 - α) - α * target / (1 - α) = (v - α * target) / (1 - α) := by ring
      have hv2 : (1 - α) * ((v - α * target) / (1 - α)) + α * target = v := by
        field_simp [h1ane]; ring
      rw [hv1, hv2]
    rw [← hsimp, hcomp]
    have ha0' : 0 / (1 - α) - α * target / (1 - α) = -α * target / (1 - α) := by ring
    have ha1' : 1 / (1 - α) - α * target / (1 - α) = (1 - α * target) / (1 - α) := by ring
    rw [ha0', ha1', smul_eq_mul]
  have hIoc :
      (∫ w in (-α * target / (1 - α))..((1 - α * target) / (1 - α)),
        φ ((1 - α) * w + α * target) * (Icc (0 : ℝ) 1).indicator g w) =
      ∫ w in (0 : ℝ)..1, φ (w + α * (target - w)) * g w := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le zero_le_one]
    have hfun : (fun w ↦ φ ((1 - α) * w + α * target) * (Icc (0 : ℝ) 1).indicator g w) =
        (Icc (0 : ℝ) 1).indicator (fun w ↦ φ (w + α * (target - w)) * g w) := by
      ext w
      by_cases hw : w ∈ Icc (0 : ℝ) 1
      · simp [hw, (hrew_dir w).symm]
      · simp [hw]
    rw [hfun, setIntegral_indicator measurableSet_Icc]
    have hae :
        (Ioc (-α * target / (1 - α)) ((1 - α * target) / (1 - α)) ∩ Icc (0 : ℝ) 1 : Set ℝ)
          =ᵐ[volume] Ioc (0 : ℝ) 1 := by
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)} : Set ℝ) = 0)] with w hw
      simp only [mem_compl_iff, mem_singleton_iff] at hw
      simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      constructor
      · intro h; exact ⟨lt_of_le_of_ne h.2.1 (Ne.symm hw), h.2.2⟩
      · intro h; exact ⟨⟨lt_of_le_of_lt hlo h.1, h.2.trans hhi⟩, ⟨h.1.le, h.2⟩⟩
    rw [setIntegral_congr_set hae]
  calc
    (∫ v in (0 : ℝ)..1,
        φ v * ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g (v - (α / (1 - α)) * (target - v))))
      = (∫ v in (0 : ℝ)..1,
          φ v * ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g ((v - α * target) / (1 - α)))) := by
        refine intervalIntegral.integral_congr fun v _ ↦ by rw [hrew_inv v]
    _ = (1 - α) * ∫ w in (-α * target / (1 - α))..((1 - α * target) / (1 - α)),
          φ ((1 - α) * w + α * target) * ((1 / (1 - α)) * (Icc (0 : ℝ) 1).indicator g w) := hsub
    _ = ∫ w in (-α * target / (1 - α))..((1 - α * target) / (1 - α)),
          φ ((1 - α) * w + α * target) * (Icc (0 : ℝ) 1).indicator g w := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w _ ↦ ?_
        field_simp [h1ane]
    _ = ∫ w in (0 : ℝ)..1, φ (w + α * (target - w)) * g w := hIoc

/-- Parametric differentiation under the interval integral `∫ v in 0..1, F p v`. -/
lemma hasDerivAt_intervalIntegral_zero_one {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {p₀ : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 p₀)
    (hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Ioc 0 1)))
    (hF_int : IntervalIntegrable (F p₀) volume 0 1)
    (hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (Ioc 0 1)))
    (h_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ p ∈ s, ‖F' p v‖ ≤ bound v)
    (hbound_int : IntervalIntegrable bound volume 0 1)
    (h_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ p ∈ s, HasDerivAt (fun q ↦ F q v) (F' p v) p) :
    HasDerivAt (fun p ↦ ∫ v in (0 : ℝ)..1, F p v) (∫ v in (0 : ℝ)..1, F' p₀ v) p₀ := by
  have hrew : (fun p ↦ ∫ v in (0 : ℝ)..1, F p v) = fun p ↦ ∫ v in Ioc (0 : ℝ) 1, F p v := by
    ext p; exact intervalIntegral.integral_of_le zero_le_one
  rw [hrew, intervalIntegral.integral_of_le zero_le_one]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hF_int)
    hF'_meas h_bound
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hbound_int) h_diff).2

/-- Parametric differentiation under the improper integral `∫ s in Ioi 0, F p s`. -/
lemma hasDerivAt_setIntegral_Ioi {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {p₀ : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 p₀)
    (hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Ioi 0)))
    (hF_int : IntegrableOn (F p₀) (Ioi 0) volume)
    (hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (Ioi 0)))
    (h_bound : ∀ᵐ r ∂(volume.restrict (Ioi 0)), ∀ p ∈ s, ‖F' p r‖ ≤ bound r)
    (hbound_int : IntegrableOn bound (Ioi 0) volume)
    (h_diff : ∀ᵐ r ∂(volume.restrict (Ioi 0)), ∀ p ∈ s, HasDerivAt (fun q ↦ F q r) (F' p r) p) :
    HasDerivAt (fun p ↦ ∫ r in Ioi (0 : ℝ), F p r) (∫ r in Ioi (0 : ℝ), F' p₀ r) p₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2

end Papers.arxiv_2206_00914
