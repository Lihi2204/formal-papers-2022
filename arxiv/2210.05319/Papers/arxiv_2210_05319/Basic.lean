module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr B Mucha, Jan Peszek, "A fuzzy
   q-closest alignment model", arXiv:2210.05319, https://arxiv.org/abs/2210.05319, DOI:
   https://doi.org/10.1088/1361-6544/ad5781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.QuantileRadius
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Phase Space, Fuzzy Perception Kernels, and Quantile Interaction Radius

This module establishes the foundational phase-space geometry, fuzzy perception kernels,
smoothed ball weights, local velocity moments, and quantile-type interaction radius `R[μ](x)`
for the kinetic fuzzy $q$-closest alignment model (`arXiv:2210.05319v1`).

## Main declarations

- `PhaseSpace`, `phaseMk`, `phasePos`, `phaseVel`, `phasePosCLM`, `phaseVelCLM`, `phaseMkCLM`,
  `diamX`, `diamV`: canonical Euclidean $L^2$ phase space $\mathbb{R}^d \times \mathbb{R}^d$,
  projections, Lipschitz/norm/inner-product identities, and spatial/velocity support diameters.
- `IsFuzzyKernel`, `IsFuzzyKernel.of_continuous`, `IsFuzzyKernel.supBound`,
  `canonicalFuzzyKernel`, `isFuzzyKernel_canonicalFuzzyKernel`, `not_isFuzzyKernel_zero`:
  fuzzy perception kernel predicate, normalized smooth bump witness, and zero counterexample.
- `ballKernelWeight`, `mollifiedMassDensity`, `mollifiedVelMoment`, `mollifiedSpatialMeasure`,
  `admissibleFuzzyRadii`, `fuzzyRadius`, `fuzzyRadius_eq_quantileBallRadius`:
  smoothed ball weights, Fubini convolution identities for local moments, and bridge to
  `MeasureTheory.quantileBallRadius`.
- `lipschitzWith_one_fuzzyRadius`, `abs_fuzzyRadius_sub_le_dist`,
  `abs_fuzzyRadius_sub_le_dist_of_isBounded`, `lipschitzWith_one_fuzzyRadius_of_isBounded`,
  `fuzzyRadius_le_diamX_add_sigma`, `fuzzyRadius_pos`, `integral_ballKernelWeight_fuzzyRadius_eq`,
  `abs_ballKernelWeight_fuzzyRadius_sub_le_dist`:
  $1$-Lipschitz regularity (both for `ENNReal.ofReal η < μ Set.univ` and across all `η ≤ 1` on
  bounded-support probability measures), support-diameter bound, exact quantile attainment, and
  moving-ball shell-cap stability.
- `admissibleFuzzyRadii_empty_of_measure_lt`, `fuzzy_radius_plateau_nonunique_witness`,
  `ballKernelWeight_eq_of_sum_eq`, `ballKernelWeight_ae_eq_of_integral_eq`:
  mass-threshold sharpness, plateau non-uniqueness witness, and plateau drift-invariance.

## Source correspondence

- `main.tex` (`arXiv:2210.05319v1`):
  - `\eqref{phi}` (lines 216–220): `IsFuzzyKernel`, `canonicalFuzzyKernel`.
  - `\eqref{defr}` (line 257): `admissibleFuzzyRadii`, `fuzzyRadius`.
  - Definition 1 (`\label{weaksol}`, lines 471–474): `diamX`, `diamV`.
  - Remark 2 (`\label{rem-convol}`, `\eqref{m1-m0}`, lines 502–516): `mollifiedMassDensity`,
    `mollifiedVelMoment`, `setIntegral_mollifiedMassDensity_ball`,
    `setIntegral_mollifiedVelMoment_ball`.
  - Lemma 1 (`\label{lem:R}`, `\eqref{Lip-R}`, `\eqref{R-bound}`, lines 524–578):
    `abs_fuzzyRadius_sub_le_dist`, `lipschitzWith_one_fuzzyRadius`,
    `abs_fuzzyRadius_sub_le_dist_of_isBounded`, `lipschitzWith_one_fuzzyRadius_of_isBounded`,
    `fuzzyRadius_le_diamX_add_sigma`, `ae_fuzzyRadius_le_diamX_add_sigma`.

## Formalization Notes

1. Line 525 (Lemma `\ref{lem:R}`) states $R[\mu]$ for an arbitrary positive Radon measure without
   the mass-threshold guard used in the proof at line 571 ($1 > \eta$); when
   `(μ Set.univ).toReal < η`, no positive radius captures mass `η`
   (`admissibleFuzzyRadii_empty_of_measure_lt`).
2. Lines 232 & 239 state uniqueness of `R` solving `∑_j ∫_{B(x_i, R)} φ(z - x_j) dz = q`;
   `fuzzy_radius_plateau_nonunique_witness` exhibits a continuum plateau of solutions on separated
   configurations, while `ballKernelWeight_eq_of_sum_eq` and `ballKernelWeight_ae_eq_of_integral_eq`
   verify that individual kernel weights (and hence the dynamics) are invariant across any plateau.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_05319

/-! ### Part 1: Canonical Euclidean Phase Space and Support Diameters -/

section PhaseSpace

/-- Canonical Euclidean $L^2$ phase space $\mathbb{R}^d \times \mathbb{R}^d$ of position-velocity
pairs `(x, v)`. -/
abbrev PhaseSpace (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

/-- Construct a phase-space point `(x, v)` in `PhaseSpace d`. -/
def phaseMk {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) : PhaseSpace d := WithLp.toLp 2 (x, v)
theorem phaseMk_def {d : ℕ} : (@phaseMk d) = fun x v ↦ WithLp.toLp 2 (x, v) := rfl

/-- Spatial position projection `x` of a phase-space point `z = (x, v)`. -/
def phasePos {d : ℕ} (z : PhaseSpace d) : EuclideanSpace ℝ (Fin d) := z.ofLp.1
theorem phasePos_def {d : ℕ} : (@phasePos d) = fun z ↦ z.ofLp.1 := rfl

/-- Velocity projection `v` of a phase-space point `z = (x, v)`. -/
def phaseVel {d : ℕ} (z : PhaseSpace d) : EuclideanSpace ℝ (Fin d) := z.ofLp.2
theorem phaseVel_def {d : ℕ} : (@phaseVel d) = fun z ↦ z.ofLp.2 := rfl

@[simp, grind =] theorem phasePos_phaseMk {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phasePos (phaseMk x v) = x := rfl
@[simp, grind =] theorem phaseVel_phaseMk {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phaseVel (phaseMk x v) = v := rfl
@[simp, grind =] theorem phaseMk_phasePos_phaseVel {d : ℕ} (z : PhaseSpace d) :
    phaseMk (phasePos z) (phaseVel z) = z := rfl

/-- Spatial projection as a continuous linear map `PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
def phasePosCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
theorem phasePosCLM_def (d : ℕ) :
    phasePosCLM d = WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := rfl
@[simp, grind =] theorem phasePosCLM_apply {d : ℕ} (z : PhaseSpace d) :
    phasePosCLM d z = phasePos z := rfl

/-- Velocity projection as a continuous linear map `PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
def phaseVelCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
theorem phaseVelCLM_def (d : ℕ) :
    phaseVelCLM d = WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := rfl
@[simp, grind =] theorem phaseVelCLM_apply {d : ℕ} (z : PhaseSpace d) :
    phaseVelCLM d z = phaseVel z := rfl

/-- Pairing `(x, v) ↦ phaseMk x v` as a continuous linear map. -/
def phaseMkCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] PhaseSpace d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).symm
theorem phaseMkCLM_def (d : ℕ) :
    phaseMkCLM d = (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).symm := rfl
@[simp, grind =]
theorem phaseMkCLM_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseMkCLM d p = phaseMk p.1 p.2 := rfl

@[simp] theorem phasePos_zero {d : ℕ} : phasePos (0 : PhaseSpace d) = 0 := rfl
@[simp] theorem phaseVel_zero {d : ℕ} : phaseVel (0 : PhaseSpace d) = 0 := rfl
@[simp] theorem phaseMk_zero {d : ℕ} : phaseMk (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := rfl
@[simp] theorem phasePos_add {d : ℕ} (z z' : PhaseSpace d) :
    phasePos (z + z') = phasePos z + phasePos z' := rfl
@[simp] theorem phaseVel_add {d : ℕ} (z z' : PhaseSpace d) :
    phaseVel (z + z') = phaseVel z + phaseVel z' := rfl
@[simp] theorem phasePos_sub {d : ℕ} (z z' : PhaseSpace d) :
    phasePos (z - z') = phasePos z - phasePos z' := rfl
@[simp] theorem phaseVel_sub {d : ℕ} (z z' : PhaseSpace d) :
    phaseVel (z - z') = phaseVel z - phaseVel z' := rfl
@[simp] theorem phasePos_neg {d : ℕ} (z : PhaseSpace d) : phasePos (-z) = -phasePos z := rfl
@[simp] theorem phaseVel_neg {d : ℕ} (z : PhaseSpace d) : phaseVel (-z) = -phaseVel z := rfl
@[simp] theorem phasePos_smul {d : ℕ} (c : ℝ) (z : PhaseSpace d) :
    phasePos (c • z) = c • phasePos z := rfl
@[simp] theorem phaseVel_smul {d : ℕ} (c : ℝ) (z : PhaseSpace d) :
    phaseVel (c • z) = c • phaseVel z := rfl
@[simp] theorem phaseMk_add {d : ℕ} (x x' v v' : EuclideanSpace ℝ (Fin d)) :
    phaseMk (x + x') (v + v') = phaseMk x v + phaseMk x' v' := rfl
@[simp] theorem phaseMk_sub {d : ℕ} (x x' v v' : EuclideanSpace ℝ (Fin d)) :
    phaseMk (x - x') (v - v') = phaseMk x v - phaseMk x' v' := rfl
@[simp] theorem phaseMk_neg {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phaseMk (-x) (-v) = -phaseMk x v := rfl
@[simp] theorem phaseMk_smul {d : ℕ} (c : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    phaseMk (c • x) (c • v) = c • phaseMk x v := rfl

/-- Equality on `PhaseSpace d` reduces to equality of position and velocity coordinates. -/
theorem phaseSpace_eq_iff {d : ℕ} {z z' : PhaseSpace d} :
    z = z' ↔ phasePos z = phasePos z' ∧ phaseVel z = phaseVel z' :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hx, hv⟩ ↦ by
    rw [← phaseMk_phasePos_phaseVel z, ← phaseMk_phasePos_phaseVel z', hx, hv]⟩

/-- `phaseMk` is injective in `(x, v)`. -/
theorem phaseMk_injective {d : ℕ} :
    Function.Injective (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phaseMk p.1 p.2) := fun _ _ h ↦
  Prod.ext (congrArg phasePos h) (congrArg phaseVel h)

@[fun_prop] theorem continuous_phasePos {d : ℕ} : Continuous (@phasePos d) :=
  (phasePosCLM d).continuous
@[fun_prop] theorem continuous_phaseVel {d : ℕ} : Continuous (@phaseVel d) :=
  (phaseVelCLM d).continuous
@[fun_prop] theorem continuous_phaseMk {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ phaseMk p.1 p.2) :=
  (phaseMkCLM d).continuous
@[fun_prop] theorem measurable_phasePos {d : ℕ} : Measurable (@phasePos d) :=
  continuous_phasePos.measurable
@[fun_prop] theorem measurable_phaseVel {d : ℕ} : Measurable (@phaseVel d) :=
  continuous_phaseVel.measurable
@[fun_prop] theorem measurable_phaseMk {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ phaseMk p.1 p.2) :=
  continuous_phaseMk.measurable

/-- Squared Euclidean norm on `PhaseSpace d` in terms of position and velocity norms. -/
theorem norm_phaseSpace_sq {d : ℕ} (z : PhaseSpace d) :
    ‖z‖ ^ 2 = ‖phasePos z‖ ^ 2 + ‖phaseVel z‖ ^ 2 := by
  simpa [phasePos_def, phaseVel_def] using WithLp.prod_norm_sq_eq_of_L2 z

/-- Squared Euclidean norm of `phaseMk x v`. -/
theorem norm_phaseMk_sq {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    ‖phaseMk x v‖ ^ 2 = ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
  simpa using norm_phaseSpace_sq (phaseMk x v)

/-- Squared Euclidean distance on `PhaseSpace d` splits orthogonally into spatial and velocity
components. -/
theorem dist_phaseSpace_sq {d : ℕ} (z z' : PhaseSpace d) :
    dist z z' ^ 2 = dist (phasePos z) (phasePos z') ^ 2 + dist (phaseVel z) (phaseVel z') ^ 2 := by
  simp only [dist_eq_norm, ← phasePos_sub, ← phaseVel_sub]
  exact norm_phaseSpace_sq (z - z')

/-- Inner product on `PhaseSpace d` splits into spatial and velocity inner products. -/
theorem inner_phaseSpace {d : ℕ} (z z' : PhaseSpace d) :
    inner ℝ z z' = inner ℝ (phasePos z) (phasePos z') + inner ℝ (phaseVel z) (phaseVel z') :=
  WithLp.prod_inner_apply z z'

/-- Position distance is bounded by phase-space distance. -/
theorem dist_phasePos_le {d : ℕ} (z z' : PhaseSpace d) :
    dist (phasePos z) (phasePos z') ≤ dist z z' :=
  le_of_sq_le_sq (by rw [dist_phaseSpace_sq]; exact le_add_of_nonneg_right (sq_nonneg _))
    dist_nonneg

/-- Velocity distance is bounded by phase-space distance. -/
theorem dist_phaseVel_le {d : ℕ} (z z' : PhaseSpace d) :
    dist (phaseVel z) (phaseVel z') ≤ dist z z' :=
  le_of_sq_le_sq (by rw [dist_phaseSpace_sq]; exact le_add_of_nonneg_left (sq_nonneg _))
    dist_nonneg

/-- Position projection `phasePos` is $1$-Lipschitz. -/
theorem lipschitzWith_one_phasePos {d : ℕ} : LipschitzWith 1 (@phasePos d) :=
  LipschitzWith.of_dist_le_mul fun z z' ↦ by simpa using dist_phasePos_le z z'

/-- Velocity projection `phaseVel` is $1$-Lipschitz. -/
theorem lipschitzWith_one_phaseVel {d : ℕ} : LipschitzWith 1 (@phaseVel d) :=
  LipschitzWith.of_dist_le_mul fun z z' ↦ by simpa using dist_phaseVel_le z z'

/-- Position norm is bounded by phase-space norm. -/
theorem norm_phasePos_le {d : ℕ} (z : PhaseSpace d) : ‖phasePos z‖ ≤ ‖z‖ := by
  simpa [dist_zero_right] using dist_phasePos_le z 0

/-- Velocity norm is bounded by phase-space norm. -/
theorem norm_phaseVel_le {d : ℕ} (z : PhaseSpace d) : ‖phaseVel z‖ ≤ ‖z‖ := by
  simpa [dist_zero_right] using dist_phaseVel_le z 0

/-- Triangle bound for the phase-space distance between `phaseMk x v` and `phaseMk x' v'`. -/
theorem dist_phaseMk_le_add {d : ℕ} (x v x' v' : EuclideanSpace ℝ (Fin d)) :
    dist (phaseMk x v) (phaseMk x' v') ≤ dist x x' + dist v v' := by
  have hsq : dist (phaseMk x v) (phaseMk x' v') ^ 2 ≤ (dist x x' + dist v v') ^ 2 := by
    rw [dist_phaseSpace_sq, phasePos_phaseMk, phasePos_phaseMk, phaseVel_phaseMk, phaseVel_phaseMk]
    nlinarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := v) (y := v')]
  exact le_of_sq_le_sq hsq (add_nonneg dist_nonneg dist_nonneg)

/-- Spatial support diameter $\mathrm{diam}_x(\mathrm{supp}\,\mu)$ of a phase-space measure
`μ`. -/
def diamX {d : ℕ} (μ : Measure (PhaseSpace d)) : ℝ := Metric.diam (phasePos '' μ.support)

theorem diamX_def {d : ℕ} (μ : Measure (PhaseSpace d)) :
    diamX μ = Metric.diam (phasePos '' μ.support) := rfl

/-- Velocity support diameter $\mathrm{diam}_v(\mathrm{supp}\,\mu)$ of a phase-space measure
`μ`. -/
def diamV {d : ℕ} (μ : Measure (PhaseSpace d)) : ℝ := Metric.diam (phaseVel '' μ.support)

theorem diamV_def {d : ℕ} (μ : Measure (PhaseSpace d)) :
    diamV μ = Metric.diam (phaseVel '' μ.support) := rfl

/-- Spatial support diameter is nonnegative. -/
theorem diamX_nonneg {d : ℕ} (μ : Measure (PhaseSpace d)) : 0 ≤ diamX μ := Metric.diam_nonneg

/-- Velocity support diameter is nonnegative. -/
theorem diamV_nonneg {d : ℕ} (μ : Measure (PhaseSpace d)) : 0 ≤ diamV μ := Metric.diam_nonneg

/-- Spatial projection of a bounded measure support is bounded. -/
theorem isBounded_phasePos_image {d : ℕ} {μ : Measure (PhaseSpace d)}
    (hμ : Bornology.IsBounded μ.support) : Bornology.IsBounded (phasePos '' μ.support) :=
  lipschitzWith_one_phasePos.isBounded_image hμ

/-- Velocity projection of a bounded measure support is bounded. -/
theorem isBounded_phaseVel_image {d : ℕ} {μ : Measure (PhaseSpace d)}
    (hμ : Bornology.IsBounded μ.support) : Bornology.IsBounded (phaseVel '' μ.support) :=
  lipschitzWith_one_phaseVel.isBounded_image hμ

/-- Spatial distance between two points of a bounded support is at most `diamX μ`. -/
theorem dist_phasePos_le_diamX {d : ℕ} {μ : Measure (PhaseSpace d)}
    (hμ : Bornology.IsBounded μ.support) {z z' : PhaseSpace d}
    (hz : z ∈ μ.support) (hz' : z' ∈ μ.support) :
    dist (phasePos z) (phasePos z') ≤ diamX μ :=
  Metric.dist_le_diam_of_mem (isBounded_phasePos_image hμ)
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hz')

/-- Velocity distance between two points of a bounded support is at most `diamV μ`. -/
theorem dist_phaseVel_le_diamV {d : ℕ} {μ : Measure (PhaseSpace d)}
    (hμ : Bornology.IsBounded μ.support) {z z' : PhaseSpace d}
    (hz : z ∈ μ.support) (hz' : z' ∈ μ.support) :
    dist (phaseVel z) (phaseVel z') ≤ diamV μ :=
  Metric.dist_le_diam_of_mem (isBounded_phaseVel_image hμ)
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hz')

/-- A finite phase-space measure with bounded support has integrable velocity coordinate. -/
theorem integrable_phaseVel_of_isBounded_support {d : ℕ} {μ : Measure (PhaseSpace d)}
    [IsFiniteMeasure μ] (hμ : Bornology.IsBounded μ.support) :
    Integrable phaseVel μ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp hμ
  refine Integrable.of_bound continuous_phaseVel.aestronglyMeasurable R ?_
  filter_upwards [μ.support_mem_ae] with z hz
  have hball : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR hz)
  rw [dist_zero_right] at hball
  exact (norm_phaseVel_le z).trans hball

/-- A finite phase-space measure with bounded support has finite `p`-moment. -/
theorem hasFiniteMoment_of_isBounded_support {d : ℕ} {p : ℝ≥0∞} {μ : Measure (PhaseSpace d)}
    [IsFiniteMeasure μ] (hμ : Bornology.IsBounded μ.support) :
    TauCeti.HasFiniteMoment p μ :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hμ μ.support_mem_ae

end PhaseSpace

/-! ### Part 2: Fuzzy Perception Kernels and Smooth Bump Witness -/

section FuzzyKernel

/-- Predicate characterizing an admissible fuzzy perception kernel `φ : ℝ^d → ℝ` with interaction
range `σ > 0`: `φ` is `AEStronglyMeasurable`, nonnegative, uniformly bounded above, topologically
supported in `Metric.ball 0 σ`, and integrates to `1` against Lebesgue `volume`. -/
structure IsFuzzyKernel {d : ℕ} (σ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Perception range `σ` is strictly positive. -/
  sigma_pos : 0 < σ
  /-- `φ` is almost everywhere strongly measurable against Lebesgue `volume`. -/
  aestronglyMeasurable : AEStronglyMeasurable φ volume
  /-- `φ` is pointwise nonnegative. -/
  nonneg : ∀ x, 0 ≤ φ x
  /-- `φ` is uniformly bounded above. -/
  bddAbove : ∃ M : ℝ, ∀ x, φ x ≤ M
  /-- Topological support of `φ` is contained in `Metric.ball 0 σ`. -/
  tsupport_subset : tsupport φ ⊆ Metric.ball 0 σ
  /-- `φ` has unit total Lebesgue integral. -/
  integral_eq_one : ∫ x, φ x = 1

/-- Construct `IsFuzzyKernel σ φ` from continuity instead of separate measurability and uniform
boundedness hypotheses, using compactness of `Metric.closedBall 0 σ` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsFuzzyKernel.of_continuous {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : 0 < σ) (hcont : Continuous φ) (hnn : ∀ x, 0 ≤ φ x)
    (hsupp : tsupport φ ⊆ Metric.ball 0 σ) (hint : ∫ x, φ x = 1) :
    IsFuzzyKernel σ φ where
  sigma_pos := hσ
  aestronglyMeasurable := hcont.aestronglyMeasurable
  nonneg := hnn
  bddAbove := by
    have hcomp : HasCompactSupport φ :=
      IsCompact.of_isClosed_subset (isCompact_closedBall 0 σ) isClosed_closure
        (hsupp.trans Metric.ball_subset_closedBall)
    obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcomp
    exact ⟨M, fun x ↦ (le_abs_self (φ x)).trans (by simpa [Real.norm_eq_abs] using hM x)⟩
  tsupport_subset := hsupp
  integral_eq_one := hint

namespace IsFuzzyKernel

variable {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The support of a fuzzy perception kernel lies in `Metric.ball 0 σ`. -/
theorem support_subset (hφ : IsFuzzyKernel σ φ) : Function.support φ ⊆ Metric.ball 0 σ :=
  (subset_tsupport φ).trans hφ.tsupport_subset

/-- Every fuzzy perception kernel has compact support. -/
theorem hasCompactSupport (hφ : IsFuzzyKernel σ φ) : HasCompactSupport φ :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 σ) isClosed_closure
    (hφ.tsupport_subset.trans Metric.ball_subset_closedBall)

variable (hφ : IsFuzzyKernel σ φ)

/-- Canonical uniform upper bound `sSup (Set.range φ)` of a fuzzy perception kernel. -/
def supBound {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hφ : IsFuzzyKernel σ φ) : ℝ :=
  sSup (Set.range φ)

theorem supBound_def : hφ.supBound = sSup (Set.range φ) := rfl

/-- `hφ.supBound` is nonnegative. -/
theorem supBound_nonneg : 0 ≤ hφ.supBound := by
  rw [supBound_def]
  obtain ⟨M, hM⟩ := hφ.bddAbove
  exact (hφ.nonneg 0).trans (le_csSup ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩ ⟨0, rfl⟩)

/-- Every value `φ x` is at most `hφ.supBound`. -/
theorem le_supBound (x : EuclideanSpace ℝ (Fin d)) : φ x ≤ hφ.supBound := by
  rw [supBound_def]
  obtain ⟨M, hM⟩ := hφ.bddAbove
  exact le_csSup ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩ ⟨x, rfl⟩

/-- Every absolute value `|φ x|` is at most `hφ.supBound`. -/
theorem abs_le_supBound (x : EuclideanSpace ℝ (Fin d)) : |φ x| ≤ hφ.supBound := by
  rw [abs_of_nonneg (hφ.nonneg x)]
  exact hφ.le_supBound x

/-- `hφ.supBound` is strictly positive since `∫ x, φ x = 1`. -/
theorem supBound_pos : 0 < hφ.supBound := by
  by_contra hle
  push Not at hle
  have hzero : ∀ x, φ x = 0 := fun x ↦ le_antisymm ((hφ.le_supBound x).trans hle) (hφ.nonneg x)
  have hint : ∫ x, φ x = 0 := by simp [hzero]
  linarith [hφ.integral_eq_one]

include hφ in
/-- Every fuzzy perception kernel is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable : Integrable φ volume := by
  have hdom : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ).indicator
      fun _ ↦ hφ.supBound) volume :=
    (integrableOn_const (C := hφ.supBound) (hs := measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball
  refine Integrable.mono' hdom hφ.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ
  · rw [Set.indicator_of_mem hu, Real.norm_eq_abs]
    exact hφ.abs_le_supBound u
  · have hzero : φ u = 0 := Function.notMem_support.mp fun hmem ↦ hu (hφ.support_subset hmem)
    rw [Set.indicator_of_notMem hu, hzero, norm_zero]

end IsFuzzyKernel

/-- Canonical smooth bump parameters on `EuclideanSpace ℝ (Fin d)` with radii `(σ / 4, σ / 2)`
when `0 < σ` and `(1, 2)` otherwise. -/
def canonicalFuzzyBump (d : ℕ) (σ : ℝ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := if 0 < σ then σ / 4 else 1
  rOut := if 0 < σ then σ / 2 else 2
  rIn_pos := by split_ifs <;> positivity
  rIn_lt_rOut := by split_ifs <;> linarith

/-- Canonical $C^\infty$ normalized fuzzy perception kernel on `EuclideanSpace ℝ (Fin d)`
with support inside `Metric.closedBall 0 (σ / 2) ⊆ Metric.ball 0 σ` when `0 < σ`. -/
def canonicalFuzzyKernel (d : ℕ) (σ : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (canonicalFuzzyBump d σ).normed volume

theorem canonicalFuzzyKernel_def (d : ℕ) (σ : ℝ) :
    canonicalFuzzyKernel d σ = (canonicalFuzzyBump d σ).normed volume := rfl

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `canonicalFuzzyKernel d σ` for every `σ : ℝ`. -/
theorem contDiff_canonicalFuzzyKernel {d : ℕ} (σ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (canonicalFuzzyKernel d σ) :=
  (canonicalFuzzyBump d σ).contDiff_normed

/-- Pointwise nonnegativity of `canonicalFuzzyKernel d σ`. -/
theorem canonicalFuzzyKernel_nonneg {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ canonicalFuzzyKernel d σ x :=
  (canonicalFuzzyBump d σ).nonneg_normed x

/-- Unit integral of `canonicalFuzzyKernel d σ`. -/
theorem integral_canonicalFuzzyKernel {d : ℕ} (σ : ℝ) :
    ∫ x, canonicalFuzzyKernel d σ x = 1 :=
  (canonicalFuzzyBump d σ).integral_normed

/-- Topological support of `canonicalFuzzyKernel d σ`. -/
theorem tsupport_canonicalFuzzyKernel {d : ℕ} (σ : ℝ) :
    tsupport (canonicalFuzzyKernel d σ) = Metric.closedBall 0 (if 0 < σ then σ / 2 else 2) :=
  (canonicalFuzzyBump d σ).tsupport_normed_eq

/-- For every `σ > 0` and `d : ℕ`, `canonicalFuzzyKernel d σ` satisfies `IsFuzzyKernel σ`. -/
theorem isFuzzyKernel_canonicalFuzzyKernel {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    IsFuzzyKernel σ (canonicalFuzzyKernel d σ) := by
  refine IsFuzzyKernel.of_continuous hσ (contDiff_canonicalFuzzyKernel σ).continuous
    (canonicalFuzzyKernel_nonneg σ) ?_ (integral_canonicalFuzzyKernel σ)
  rw [tsupport_canonicalFuzzyKernel]
  split_ifs
  exact Metric.closedBall_subset_ball (by linarith)

/-- Negative witness: the zero function is never a fuzzy perception kernel for any `σ : ℝ`. -/
theorem not_isFuzzyKernel_zero (d : ℕ) (σ : ℝ) :
    ¬ IsFuzzyKernel σ (0 : EuclideanSpace ℝ (Fin d) → ℝ) := fun h ↦ by
  have hint := h.integral_eq_one
  simp at hint

end FuzzyKernel

/-! ### Part 3: Smoothed Ball Weight, Local Moments, Fuzzy Radius, and Lipschitz Regularity -/

section BallWeightAndMoments

/-- Smoothed open-ball kernel weight `∫ z in Metric.ball x r, φ (z - y)` measuring how much of the
perception mass around `y` falls inside `Metric.ball x r`. -/
def ballKernelWeight {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z in Metric.ball x r, φ (z - y)

theorem ballKernelWeight_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ballKernelWeight φ x r y = ∫ z in Metric.ball x r, φ (z - y) := rfl

/-- Nonnegativity of `ballKernelWeight` for nonnegative kernels. -/
theorem ballKernelWeight_nonneg {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ u, 0 ≤ φ u) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ballKernelWeight φ x r y :=
  setIntegral_nonneg measurableSet_ball fun z _ ↦ hφ (z - y)

/-- For `r ≤ 0`, `ballKernelWeight φ x r y = 0`. -/
theorem ballKernelWeight_eq_zero_of_nonpos {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≤ 0) (y : EuclideanSpace ℝ (Fin d)) :
    ballKernelWeight φ x r y = 0 := by
  rw [ballKernelWeight_def, Metric.ball_eq_empty.mpr hr, setIntegral_empty]

/-- Monotonicity of `ballKernelWeight` in the ball radius `r`. -/
theorem ballKernelWeight_mono {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (x : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (y : EuclideanSpace ℝ (Fin d)) :
    ballKernelWeight φ x r₁ y ≤ ballKernelWeight φ x r₂ y := by
  rw [ballKernelWeight_def, ballKernelWeight_def]
  have hint : Integrable (fun z ↦ φ (z - y)) volume :=
    (measurePreserving_sub_right volume y).integrable_comp_of_integrable hφ.integrable
  exact setIntegral_mono_set hint.integrableOn (ae_of_all _ fun z ↦ hφ.nonneg (z - y))
    (ae_of_all _ fun z hz ↦ Metric.ball_subset_ball hr hz)

/-- Upper bound `ballKernelWeight φ x r y ≤ 1` for every fuzzy perception kernel. -/
theorem ballKernelWeight_le_one {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ballKernelWeight φ x r y ≤ 1 := by
  rw [ballKernelWeight_def]
  have hint : Integrable (fun z ↦ φ (z - y)) volume :=
    (measurePreserving_sub_right volume y).integrable_comp_of_integrable hφ.integrable
  calc ∫ z in Metric.ball x r, φ (z - y)
      ≤ ∫ z, φ (z - y) := setIntegral_le_integral hint (ae_of_all _ fun z ↦ hφ.nonneg (z - y))
    _ = 1 := by rw [integral_sub_right_eq_self φ y, hφ.integral_eq_one]

/-- Full capture identity: whenever `dist y x + σ ≤ r`, the support of `z ↦ φ (z - y)` is
contained in `Metric.ball x r`, so `ballKernelWeight φ x r y = 1`. -/
theorem ballKernelWeight_eq_one_of_dist_add_le {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : dist y x + σ ≤ r) :
    ballKernelWeight φ x r y = 1 := by
  rw [ballKernelWeight_def, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_sub_right_eq_self φ y, hφ.integral_eq_one]
  · intro z hz
    by_contra hne
    have hzy : dist z y < σ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hφ.support_subset (Function.mem_support.mpr hne)
    exact hz (Metric.mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith)))

/-- Moving-center Lipschitz bound on `ballKernelWeight φ x r y` in `y` (`d ≥ 1`). -/
theorem abs_ballKernelWeight_sub_le_dist_center {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ)
    (x y y' : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    |ballKernelWeight φ x r y - ballKernelWeight φ x r y'| ≤
      2 * hφ.supBound * MeasureTheory.shellCapConst d σ * dist y y' := by
  rw [ballKernelWeight_def, ballKernelWeight_def]
  exact MeasureTheory.abs_setIntegral_ball_sub_le_dist_center hφ.aestronglyMeasurable
    hφ.sigma_pos hφ.support_subset hφ.abs_le_supBound x y y' r

/-- Continuity of `y ↦ ballKernelWeight φ x r y` for every dimension `d : ℕ`. -/
theorem continuous_ballKernelWeight_right {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Continuous (fun y ↦ ballKernelWeight φ x r y) := by
  by_cases hd : d = 0
  · subst hd
    exact continuous_of_discreteTopology
  · have : NeZero d := ⟨hd⟩
    have hsup := hφ.supBound_nonneg
    have hcap := MeasureTheory.shellCapConst_nonneg d σ
    refine (LipschitzWith.of_dist_le_mul (K := (⟨2 * hφ.supBound *
        MeasureTheory.shellCapConst d σ, by positivity⟩ : ℝ≥0)) fun y y' ↦ ?_).continuous
    rw [Real.dist_eq]
    change |ballKernelWeight φ x r y - ballKernelWeight φ x r y'| ≤
      2 * hφ.supBound * MeasureTheory.shellCapConst d σ * dist y y'
    exact abs_ballKernelWeight_sub_le_dist_center hφ x y y' r

/-- Continuity of `w ↦ ballKernelWeight φ x r (phasePos w)` on `PhaseSpace d`. -/
theorem continuous_ballKernelWeight_phasePos {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Continuous (fun w : PhaseSpace d ↦ ballKernelWeight φ x r (phasePos w)) :=
  (continuous_ballKernelWeight_right hφ x r).comp continuous_phasePos

/-- Integrability of `w ↦ ballKernelWeight φ x r (phasePos w)` against any finite measure `μ`. -/
theorem integrable_ballKernelWeight_phasePos {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Integrable (fun w ↦ ballKernelWeight φ x r (phasePos w)) μ :=
  Integrable.of_bound (continuous_ballKernelWeight_phasePos hφ x r).aestronglyMeasurable 1 <|
    ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ballKernelWeight_nonneg hφ.nonneg _ _ _)]
      exact ballKernelWeight_le_one hφ _ _ _

/-- Mollified spatial mass density $(\phi * m_0 \mu)(z) = \int \phi(z - x)\, d\mu(x, v)$. -/
def mollifiedMassDensity {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (PhaseSpace d)) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w, φ (z - phasePos w) ∂μ

theorem mollifiedMassDensity_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (PhaseSpace d)) (z : EuclideanSpace ℝ (Fin d)) :
    mollifiedMassDensity φ μ z = ∫ w, φ (z - phasePos w) ∂μ := rfl

/-- Nonnegativity of `mollifiedMassDensity φ μ z`. -/
theorem mollifiedMassDensity_nonneg {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ u, 0 ≤ φ u) (μ : Measure (PhaseSpace d)) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mollifiedMassDensity φ μ z :=
  integral_nonneg fun w ↦ hφ (z - phasePos w)

/-- Mollified first velocity moment $(\phi * m_1 \mu)(z) = \int \phi(z - x)\, v\, d\mu(x, v)$. -/
def mollifiedVelMoment {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (PhaseSpace d)) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ w, φ (z - phasePos w) • phaseVel w ∂μ

theorem mollifiedVelMoment_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (PhaseSpace d)) (z : EuclideanSpace ℝ (Fin d)) :
    mollifiedVelMoment φ μ z = ∫ w, φ (z - phasePos w) • phaseVel w ∂μ := rfl

/-- The Lebesgue-absolutely-continuous spatial measure with density `mollifiedMassDensity φ μ`. -/
def mollifiedSpatialMeasure {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (PhaseSpace d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (mollifiedMassDensity φ μ z)

theorem mollifiedSpatialMeasure_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (PhaseSpace d)) :
    mollifiedSpatialMeasure φ μ =
      volume.withDensity (fun z ↦ ENNReal.ofReal (mollifiedMassDensity φ μ z)) := rfl

/-- `mollifiedSpatialMeasure φ μ` is always absolutely continuous with respect to Lebesgue
`volume`. -/
theorem mollifiedSpatialMeasure_absolutelyContinuous {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (PhaseSpace d)) :
    mollifiedSpatialMeasure φ μ ≪ volume := by
  rw [mollifiedSpatialMeasure_def]
  exact withDensity_absolutelyContinuous volume _

private lemma quasiMeasurePreserving_sub_phasePos {d : ℕ} (μ : Measure (PhaseSpace d))
    [IsFiniteMeasure μ] :
    QuasiMeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ p.1 - phasePos p.2)
      (volume.prod μ) volume := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply_symm (measurableSet_preimage (by fun_prop) hs)]
  have hconst : ∀ w : PhaseSpace d, volume ((fun z : EuclideanSpace ℝ (Fin d) ↦ (z, w)) ⁻¹'
      ((fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ p.1 - phasePos p.2) ⁻¹' s)) = 0 :=
    fun w ↦ by
      have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ (z, w)) ⁻¹'
          ((fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦
            p.1 - phasePos p.2) ⁻¹' s) = (· - phasePos w) ⁻¹' s := rfl
      rw [hpre, (measurePreserving_sub_right volume (phasePos w)).measure_preimage
        hs.nullMeasurableSet, hs0]
  rw [lintegral_congr hconst, lintegral_zero]

private lemma integrable_prod_kernel {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ] :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ φ (p.1 - phasePos p.2))
      (volume.prod μ) := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ φ (p.1 - phasePos p.2))
      (volume.prod μ) :=
    hφ.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_phasePos μ)
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun w ↦
    (measurePreserving_sub_right volume (phasePos w)).integrable_comp_of_integrable hφ.integrable,
    ?_⟩
  have hconst : (fun w : PhaseSpace d ↦ ∫ z, ‖φ (z - phasePos w)‖ ∂volume) = fun _ ↦ 1 := by
    ext w
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _)]
    rw [integral_sub_right_eq_self φ (phasePos w), hφ.integral_eq_one]
  rw [hconst]
  exact integrable_const 1

private lemma integrable_prod_kernel_indicator {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦
      (Metric.ball x r).indicator (fun z ↦ φ (z - phasePos p.2)) p.1) (volume.prod μ) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦
      (Metric.ball x r).indicator (fun z ↦ φ (z - phasePos p.2)) p.1) =
      ((Metric.ball x r ×ˢ (Set.univ : Set (PhaseSpace d))).indicator
        fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ φ (p.1 - phasePos p.2)) := by
    ext ⟨z, w⟩
    by_cases hz : z ∈ Metric.ball x r <;> simp [hz]
  rw [heq]
  exact (integrable_prod_kernel hφ μ).indicator (measurableSet_ball.prod MeasurableSet.univ)

/-- Fubini identity for `mollifiedMassDensity`: integrating over `Metric.ball x r` yields the
`μ`-integral of `ballKernelWeight φ x r (phasePos w)`. -/
theorem setIntegral_mollifiedMassDensity_ball {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∫ z in Metric.ball x r, mollifiedMassDensity φ μ z =
      ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ := by
  have hint := integrable_prod_kernel_indicator hφ μ x r
  have h1 : ∫ z in Metric.ball x r, mollifiedMassDensity φ μ z =
      ∫ z, ∫ w, (Metric.ball x r).indicator (fun u ↦ φ (u - phasePos w)) z ∂μ ∂volume := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Metric.ball x r
    · simp [hz, mollifiedMassDensity_def]
    · simp [hz]
  rw [h1, ← integral_prod _ hint, integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [integral_indicator measurableSet_ball, ballKernelWeight_def]

/-- Fubini identity for `mollifiedVelMoment` when `Integrable phaseVel μ`. -/
theorem setIntegral_mollifiedVelMoment_ball {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ]
    (hvel : Integrable phaseVel μ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∫ z in Metric.ball x r, mollifiedVelMoment φ μ z =
      ∫ w, ballKernelWeight φ x r (phasePos w) • phaseVel w ∂μ := by
  have hmeas_k : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ φ (p.1 - phasePos p.2))
      (volume.prod μ) :=
    hφ.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_phasePos μ)
  have hmeas_v : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ phaseVel p.2) (volume.prod μ) :=
    hvel.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ φ (p.1 - phasePos p.2) • phaseVel p.2)
      (volume.prod μ) := hmeas_k.smul hmeas_v
  have hint_full : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦ φ (p.1 - phasePos p.2) • phaseVel p.2)
      (volume.prod μ) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_of_all _ fun w ↦
      ((measurePreserving_sub_right volume (phasePos w)).integrable_comp_of_integrable
        hφ.integrable).smul_const (phaseVel w), ?_⟩
    have hfn : (fun w : PhaseSpace d ↦ ∫ z, ‖φ (z - phasePos w) • phaseVel w‖ ∂volume) =
        fun w ↦ ‖phaseVel w‖ := by
      ext w
      simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _), integral_mul_const,
        integral_sub_right_eq_self φ (phasePos w), hφ.integral_eq_one, one_mul]
    rw [hfn]
    exact hvel.norm
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦
      (Metric.ball x r).indicator (fun z ↦ φ (z - phasePos p.2) • phaseVel p.2) p.1) =
      ((Metric.ball x r ×ˢ (Set.univ : Set (PhaseSpace d))).indicator
        fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦
          φ (p.1 - phasePos p.2) • phaseVel p.2) := by
    ext ⟨z, w⟩
    by_cases hz : z ∈ Metric.ball x r <;> simp [hz]
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × PhaseSpace d ↦
      (Metric.ball x r).indicator (fun z ↦ φ (z - phasePos p.2) • phaseVel p.2) p.1)
      (volume.prod μ) := by
    rw [heq]
    exact hint_full.indicator (measurableSet_ball.prod MeasurableSet.univ)
  have h1 : ∫ z in Metric.ball x r, mollifiedVelMoment φ μ z =
      ∫ z, ∫ w, (Metric.ball x r).indicator
        (fun u ↦ φ (u - phasePos w) • phaseVel w) z ∂μ ∂volume := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Metric.ball x r
    · simp [hz, mollifiedVelMoment_def]
    · simp [hz]
  rw [h1, ← integral_prod _ hint, integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [integral_indicator measurableSet_ball, ballKernelWeight_def, integral_smul_const]

/-- `mollifiedMassDensity φ μ` is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_mollifiedMassDensity {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ] :
    Integrable (mollifiedMassDensity φ μ) volume :=
  (integrable_prod_kernel hφ μ).integral_prod_left

/-- Total-mass conservation: `mollifiedSpatialMeasure φ μ Set.univ = μ Set.univ`. -/
theorem mollifiedSpatialMeasure_univ {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ] :
    mollifiedSpatialMeasure φ μ Set.univ = μ Set.univ := by
  have hden_int := integrable_mollifiedMassDensity hφ μ
  have hden_nn : 0 ≤ᵐ[volume] mollifiedMassDensity φ μ :=
    ae_of_all _ fun z ↦ mollifiedMassDensity_nonneg hφ.nonneg μ z
  have htot : ∫ z, mollifiedMassDensity φ μ z = (μ Set.univ).toReal := by
    have hprod := integrable_prod_kernel hφ μ
    calc ∫ z, mollifiedMassDensity φ μ z
        = ∫ z, ∫ w, φ (z - phasePos w) ∂μ ∂volume := rfl
      _ = ∫ w, ∫ z, φ (z - phasePos w) ∂volume ∂μ := by
          rw [← integral_prod _ hprod, integral_prod_symm _ hprod]
      _ = ∫ _w : PhaseSpace d, (1 : ℝ) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only
          rw [integral_sub_right_eq_self φ (phasePos w), hφ.integral_eq_one]
      _ = (μ Set.univ).toReal := by simp [measureReal_def]
  rw [mollifiedSpatialMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hden_int hden_nn, htot,
    ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]

/-- `mollifiedSpatialMeasure φ μ` is a finite measure whenever `μ` is finite and `hφ` is a fuzzy
kernel. -/
theorem isFiniteMeasure_mollifiedSpatialMeasure {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (mollifiedSpatialMeasure φ μ) :=
  ⟨by rw [mollifiedSpatialMeasure_univ hφ μ]; exact measure_lt_top μ Set.univ⟩

/-- Extended-real ball measure of `mollifiedSpatialMeasure φ μ`. -/
theorem mollifiedSpatialMeasure_ball {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mollifiedSpatialMeasure φ μ (Metric.ball x r) =
      ENNReal.ofReal (∫ w, ballKernelWeight φ x r (phasePos w) ∂μ) := by
  have hden_int := (integrable_mollifiedMassDensity hφ μ).integrableOn (s := Metric.ball x r)
  have hden_nn : 0 ≤ᵐ[volume.restrict (Metric.ball x r)] mollifiedMassDensity φ μ :=
    ae_of_all _ fun z ↦ mollifiedMassDensity_nonneg hφ.nonneg μ z
  rw [mollifiedSpatialMeasure_def, withDensity_apply _ measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal hden_int hden_nn,
    setIntegral_mollifiedMassDensity_ball hφ μ x r]

/-- Real-valued ball measure of `mollifiedSpatialMeasure φ μ`. -/
theorem mollifiedSpatialMeasure_real_ball {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (mollifiedSpatialMeasure φ μ).real (Metric.ball x r) =
      ∫ z in Metric.ball x r, mollifiedMassDensity φ μ z := by
  rw [measureReal_def, mollifiedSpatialMeasure_ball hφ μ x r,
    setIntegral_mollifiedMassDensity_ball hφ μ x r,
    ENNReal.toReal_ofReal (integral_nonneg fun w ↦ ballKernelWeight_nonneg hφ.nonneg _ _ _)]

/-- Set of admissible radii `r > 0` capturing at least `η` smoothed mass around `x`. -/
def admissibleFuzzyRadii {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (x : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {r : ℝ | 0 < r ∧ η ≤ ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ}

theorem admissibleFuzzyRadii_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (x : EuclideanSpace ℝ (Fin d)) :
    admissibleFuzzyRadii φ η μ x =
      {r : ℝ | 0 < r ∧ η ≤ ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ} := rfl

@[simp, grind =]
theorem mem_admissibleFuzzyRadii {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ}
    {μ : Measure (PhaseSpace d)} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    r ∈ admissibleFuzzyRadii φ η μ x ↔
      0 < r ∧ η ≤ ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ := Iff.rfl

/-- Fuzzy interaction radius $R[\mu](x)$: infimum of positive radii `r` such that
`η ≤ ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ`. -/
def fuzzyRadius {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ η ≤ ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ}

theorem fuzzyRadius_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (x : EuclideanSpace ℝ (Fin d)) :
    fuzzyRadius φ η μ x =
      sInf {r : ℝ | 0 < r ∧ η ≤ ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ} := rfl

theorem fuzzyRadius_eq_sInf_admissibleFuzzyRadii {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (μ : Measure (PhaseSpace d)) (x : EuclideanSpace ℝ (Fin d)) :
    fuzzyRadius φ η μ x = sInf (admissibleFuzzyRadii φ η μ x) := rfl

/-- `fuzzyRadius φ η μ x` is always nonnegative. -/
theorem fuzzyRadius_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fuzzyRadius φ η μ x :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- `fuzzyRadius φ η μ x` coincides with
`MeasureTheory.quantileBallRadius (mollifiedSpatialMeasure φ μ) η x`. -/
theorem fuzzyRadius_eq_quantileBallRadius {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η : ℝ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) :
    fuzzyRadius φ η μ x =
      MeasureTheory.quantileBallRadius (mollifiedSpatialMeasure φ μ) η x := by
  rw [fuzzyRadius_def, MeasureTheory.quantileBallRadius_def]
  congr 1
  ext r
  rw [MeasureTheory.mem_admissibleQuantileRadii, mollifiedSpatialMeasure_ball hφ μ x r]
  have hint_nn : 0 ≤ ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ :=
    integral_nonneg fun w ↦ ballKernelWeight_nonneg hφ.nonneg _ _ _
  simp [ENNReal.ofReal_le_ofReal_iff hint_nn]

/-- Pointwise $1$-Lipschitz bound `|fuzzyRadius φ η μ x - fuzzyRadius φ η μ x'| ≤ dist x x'`
whenever `ENNReal.ofReal η < μ Set.univ`. -/
theorem abs_fuzzyRadius_sub_le_dist {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ]
    (hη : ENNReal.ofReal η < μ Set.univ) (x x' : EuclideanSpace ℝ (Fin d)) :
    |fuzzyRadius φ η μ x - fuzzyRadius φ η μ x'| ≤ dist x x' := by
  rw [fuzzyRadius_eq_quantileBallRadius hφ η μ x,
    fuzzyRadius_eq_quantileBallRadius hφ η μ x']
  refine MeasureTheory.abs_quantileBallRadius_sub_le_dist ?_ x x'
  rwa [mollifiedSpatialMeasure_univ hφ μ]

/-- Global $1$-Lipschitz continuity of `x ↦ fuzzyRadius φ η μ x` whenever
`ENNReal.ofReal η < μ Set.univ`. -/
theorem lipschitzWith_one_fuzzyRadius {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ]
    (hη : ENNReal.ofReal η < μ Set.univ) :
    LipschitzWith 1 (fuzzyRadius φ η μ) :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_fuzzyRadius_sub_le_dist hφ hη x x'

/-- Continuity of `x ↦ fuzzyRadius φ η μ x` when `ENNReal.ofReal η < μ Set.univ`. -/
theorem continuous_fuzzyRadius {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ]
    (hη : ENNReal.ofReal η < μ Set.univ) :
    Continuous (fuzzyRadius φ η μ) :=
  (lipschitzWith_one_fuzzyRadius hφ hη).continuous

/-- Pointwise $1$-Lipschitz bound `|fuzzyRadius φ η μ x - fuzzyRadius φ η μ x'| ≤ dist x x'`
across all `η ≤ 1` (including `η = 1`) for any bounded-support probability measure `μ`. -/
theorem abs_fuzzyRadius_sub_le_dist_of_isBounded {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₁ : η ≤ 1)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] (hsupp : Bornology.IsBounded μ.support)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    |fuzzyRadius φ η μ x - fuzzyRadius φ η μ x'| ≤ dist x x' := by
  have hne : ∀ c : EuclideanSpace ℝ (Fin d), (admissibleFuzzyRadii φ η μ c).Nonempty := fun c ↦ by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall c).mp (isBounded_phasePos_image hsupp)
    set r₀ : ℝ := max R 0 + σ
    have hae : ∀ᵐ w ∂μ, ballKernelWeight φ c r₀ (phasePos w) = 1 := by
      filter_upwards [μ.support_mem_ae] with w hw
      have hd := (Metric.mem_closedBall.mp
        (hR (mem_image_of_mem phasePos hw))).trans (le_max_left R 0)
      exact ballKernelWeight_eq_one_of_dist_add_le hφ (by dsimp only [r₀]; linarith)
    refine ⟨r₀, mem_admissibleFuzzyRadii.mpr ⟨add_pos_of_nonneg_of_pos (le_max_right R 0)
      hφ.sigma_pos, ?_⟩⟩
    rw [integral_congr_ae hae]; simpa using hη₁
  have hstep : ∀ a b : EuclideanSpace ℝ (Fin d),
      fuzzyRadius φ η μ a ≤ fuzzyRadius φ η μ b + dist a b := fun a b ↦ by
    rw [fuzzyRadius_eq_sInf_admissibleFuzzyRadii, fuzzyRadius_eq_sInf_admissibleFuzzyRadii,
      ← sub_le_iff_le_add]
    refine le_csInf (hne b) fun r hr ↦ ?_
    rw [mem_admissibleFuzzyRadii] at hr
    have hmem : r + dist a b ∈ admissibleFuzzyRadii φ η μ a := by
      rw [mem_admissibleFuzzyRadii]
      refine ⟨add_pos_of_pos_of_nonneg hr.1 dist_nonneg, hr.2.trans ?_⟩
      refine integral_mono (integrable_ballKernelWeight_phasePos hφ μ b r)
        (integrable_ballKernelWeight_phasePos hφ μ a (r + dist a b)) fun w ↦ ?_
      rw [ballKernelWeight_def, ballKernelWeight_def]
      have hint : Integrable (fun z ↦ φ (z - phasePos w)) volume :=
        (measurePreserving_sub_right volume (phasePos w)).integrable_comp_of_integrable
          hφ.integrable
      exact setIntegral_mono_set hint.integrableOn
        (ae_of_all _ fun z ↦ hφ.nonneg (z - phasePos w))
        (ae_of_all _ fun z hz ↦ Metric.mem_ball.mpr
          ((dist_triangle z b a).trans_lt (by linarith [Metric.mem_ball.mp hz, dist_comm a b])))
    linarith [csInf_le ⟨0, fun _ hs ↦ (mem_admissibleFuzzyRadii.mp hs).1.le⟩ hmem]
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hstep x x'], by linarith [hstep x' x, dist_comm x x']⟩

/-- Global $1$-Lipschitz continuity of `x ↦ fuzzyRadius φ η μ x` across all `η ≤ 1` for any
bounded-support probability measure `μ`. -/
theorem lipschitzWith_one_fuzzyRadius_of_isBounded {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₁ : η ≤ 1)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] (hsupp : Bornology.IsBounded μ.support) :
    LipschitzWith 1 (fuzzyRadius φ η μ) :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_fuzzyRadius_sub_le_dist_of_isBounded hφ hη₁ hsupp x x'

/-- Support-diameter upper bound: for every `z ∈ μ.support` of a bounded-support finite measure `μ`
with `ENNReal.ofReal η ≤ μ Set.univ`, `|fuzzyRadius φ η μ (phasePos z)| ≤ diamX μ + σ`. -/
theorem fuzzyRadius_le_diamX_add_sigma {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ]
    (hη : ENNReal.ofReal η ≤ μ Set.univ) (hsupp : Bornology.IsBounded μ.support)
    {z : PhaseSpace d} (hz : z ∈ μ.support) :
    |fuzzyRadius φ η μ (phasePos z)| ≤ diamX μ + σ := by
  rw [abs_of_nonneg (fuzzyRadius_nonneg φ η μ (phasePos z))]
  have hr_pos : 0 < diamX μ + σ := add_pos_of_nonneg_of_pos (diamX_nonneg μ) hφ.sigma_pos
  have hae : ∀ᵐ w ∂μ, ballKernelWeight φ (phasePos z) (diamX μ + σ) (phasePos w) = 1 := by
    filter_upwards [μ.support_mem_ae] with w hw
    exact ballKernelWeight_eq_one_of_dist_add_le hφ
      (by linarith [dist_phasePos_le_diamX hsupp hw hz])
  have hint_eq : ∫ w, ballKernelWeight φ (phasePos z) (diamX μ + σ) (phasePos w) ∂μ =
      (μ Set.univ).toReal := by
    rw [integral_congr_ae hae]
    simp [measureReal_def]
  have hη_le : η ≤ (μ Set.univ).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hη
    rcases le_or_gt η 0 with h | h
    · exact h.trans ENNReal.toReal_nonneg
    · rwa [ENNReal.toReal_ofReal h.le] at h1
  exact csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨hr_pos, hint_eq ▸ hη_le⟩

/-- Almost-everywhere support-diameter upper bound `|fuzzyRadius φ η μ (phasePos z)| ≤ diamX μ + σ`
on any bounded-support finite measure `μ` with `ENNReal.ofReal η ≤ μ Set.univ`. -/
theorem ae_fuzzyRadius_le_diamX_add_sigma {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ]
    (hη : ENNReal.ofReal η ≤ μ Set.univ) (hsupp : Bornology.IsBounded μ.support) :
    ∀ᵐ z ∂μ, |fuzzyRadius φ η μ (phasePos z)| ≤ diamX μ + σ := by
  filter_upwards [μ.support_mem_ae] with z hz
  exact fuzzyRadius_le_diamX_add_sigma hφ hη hsupp hz

/-- Strict positivity of `fuzzyRadius φ η μ x` for `d ≥ 1`, `0 < η`, and
`ENNReal.ofReal η < μ Set.univ`. -/
theorem fuzzyRadius_pos {d : ℕ} [NeZero d] {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) {μ : Measure (PhaseSpace d)}
    [IsFiniteMeasure μ] (hη : ENNReal.ofReal η < μ Set.univ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < fuzzyRadius φ η μ x := by
  have : IsFiniteMeasure (mollifiedSpatialMeasure φ μ) :=
    isFiniteMeasure_mollifiedSpatialMeasure hφ μ
  rw [fuzzyRadius_eq_quantileBallRadius hφ η μ x]
  refine MeasureTheory.quantileBallRadius_pos_of_absolutelyContinuous
    (mollifiedSpatialMeasure_absolutelyContinuous φ μ) hη₀ ?_ x
  rwa [mollifiedSpatialMeasure_univ hφ μ]

/-- Exact mass attainment at `fuzzyRadius φ η μ x`: for `d ≥ 1`, `0 < η`, and
`ENNReal.ofReal η < μ Set.univ`, the weighted integral at `fuzzyRadius φ η μ x` equals `η`. -/
theorem integral_ballKernelWeight_fuzzyRadius_eq {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η)
    {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ] (hη : ENNReal.ofReal η < μ Set.univ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ w, ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) ∂μ = η := by
  have : IsFiniteMeasure (mollifiedSpatialMeasure φ μ) :=
    isFiniteMeasure_mollifiedSpatialMeasure hφ μ
  have hatt := MeasureTheory.measureReal_ball_quantileBallRadius_eq_of_absolutelyContinuous
    (mollifiedSpatialMeasure_absolutelyContinuous φ μ) hη₀
    (by rwa [mollifiedSpatialMeasure_univ hφ μ]) x
  rw [mollifiedSpatialMeasure_real_ball hφ μ x, setIntegral_mollifiedMassDensity_ball hφ μ x,
    ← fuzzyRadius_eq_quantileBallRadius hφ η μ x] at hatt
  exact hatt

/-- Uniform shell-cap Lipschitz estimate for `x ↦ ballKernelWeight φ x (fuzzyRadius φ η μ x) y`
with constant `4 * hφ.supBound * shellCapConst d σ`. -/
theorem abs_ballKernelWeight_fuzzyRadius_sub_le_dist {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ] (hη : ENNReal.ofReal η < μ Set.univ)
    (x x' y : EuclideanSpace ℝ (Fin d)) :
    |ballKernelWeight φ x (fuzzyRadius φ η μ x) y -
        ballKernelWeight φ x' (fuzzyRadius φ η μ x') y| ≤
      4 * hφ.supBound * MeasureTheory.shellCapConst d σ * dist x x' := by
  rw [ballKernelWeight_def, ballKernelWeight_def, fuzzyRadius_eq_quantileBallRadius hφ η μ x,
    fuzzyRadius_eq_quantileBallRadius hφ η μ x']
  refine MeasureTheory.abs_setIntegral_ball_quantileBallRadius_sub_le_dist
    hφ.aestronglyMeasurable hφ.sigma_pos hφ.support_subset hφ.abs_le_supBound ?_ x x' y
  rwa [mollifiedSpatialMeasure_univ hφ μ]

/-- Joint Lipschitz estimate in `(x, y)` for `ballKernelWeight φ x (fuzzyRadius φ η μ x) y`. -/
theorem abs_ballKernelWeight_fuzzyRadius_sub_le {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ] (hη : ENNReal.ofReal η < μ Set.univ)
    (x x' y y' : EuclideanSpace ℝ (Fin d)) :
    |ballKernelWeight φ x (fuzzyRadius φ η μ x) y -
        ballKernelWeight φ x' (fuzzyRadius φ η μ x') y'| ≤
      4 * hφ.supBound * MeasureTheory.shellCapConst d σ * dist x x' +
        2 * hφ.supBound * MeasureTheory.shellCapConst d σ * dist y y' := by
  rw [ballKernelWeight_def, ballKernelWeight_def, fuzzyRadius_eq_quantileBallRadius hφ η μ x,
    fuzzyRadius_eq_quantileBallRadius hφ η μ x']
  refine MeasureTheory.abs_setIntegral_ball_quantileBallRadius_sub_le
    hφ.aestronglyMeasurable hφ.sigma_pos hφ.support_subset hφ.abs_le_supBound ?_ x x' y y'
  rwa [mollifiedSpatialMeasure_univ hφ μ]

/-- Mass-threshold sharpness witness: when `(μ Set.univ).toReal < η`, no positive radius captures
smoothed mass `η`, so `admissibleFuzzyRadii φ η μ x = ∅`. -/
theorem admissibleFuzzyRadii_empty_of_measure_lt {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ] (hμ : (μ Set.univ).toReal < η)
    (x : EuclideanSpace ℝ (Fin d)) :
    admissibleFuzzyRadii φ η μ x = ∅ := by
  ext r
  simp only [mem_admissibleFuzzyRadii, mem_empty_iff_false, iff_false]
  rintro ⟨_, hr⟩
  have hle : ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ ≤ (μ Set.univ).toReal := by
    calc ∫ w, ballKernelWeight φ x r (phasePos w) ∂μ
        ≤ ∫ _w : PhaseSpace d, (1 : ℝ) ∂μ :=
          integral_mono (integrable_ballKernelWeight_phasePos hφ μ x r) (integrable_const 1)
            fun w ↦ ballKernelWeight_le_one hφ x r (phasePos w)
      _ = (μ Set.univ).toReal := by simp [measureReal_def]
  linarith

/-- Consequently `fuzzyRadius φ η μ x = 0` when `(μ Set.univ).toReal < η`. -/
theorem fuzzyRadius_eq_zero_of_measure_lt {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ]
    (hμ : (μ Set.univ).toReal < η) (x : EuclideanSpace ℝ (Fin d)) :
    fuzzyRadius φ η μ x = 0 := by
  rw [fuzzyRadius_eq_sInf_admissibleFuzzyRadii, admissibleFuzzyRadii_empty_of_measure_lt hφ hμ x,
    Real.sInf_empty]

/-- Plateau non-uniqueness witness: on `EuclideanSpace ℝ (Fin 1)` with `σ = 1 / 4`,
`φ = canonicalFuzzyKernel 1 (1 / 4)`, and `x = ![0, EuclideanSpace.single 0 10]`, every radius
`r ∈ Set.Icc (1 / 4) (39 / 4)` yields the exact same total smoothed particle weight `1`. -/
theorem fuzzy_radius_plateau_nonunique_witness :
    let φ := canonicalFuzzyKernel 1 (1 / 4)
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 10]
    (1 / 4 : ℝ) < 39 / 4 ∧
      ∀ r ∈ Set.Icc (1 / 4 : ℝ) (39 / 4), ∑ j : Fin 2, ballKernelWeight φ (x 0) r (x j) = 1 := by
  dsimp only
  set φ := canonicalFuzzyKernel 1 (1 / 4)
  set x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 10]
  have hφ : IsFuzzyKernel (1 / 4) φ := isFuzzyKernel_canonicalFuzzyKernel (by norm_num)
  refine ⟨by norm_num, fun r hr ↦ ?_⟩
  have h0 : ballKernelWeight φ (x 0) r (x 0) = 1 :=
    ballKernelWeight_eq_one_of_dist_add_le hφ (by simp [x]; linarith [hr.1])
  have h1 : ballKernelWeight φ (x 0) r (x 1) = 0 := by
    rw [ballKernelWeight_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    by_contra hne
    have hzx1 : dist z (x 1) < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hφ.support_subset (Function.mem_support.mpr hne)
    have hzx0 : dist z (x 0) < r := Metric.mem_ball.mp hz
    have hx01 : dist (x 0) (x 1) = 10 := by simp [x, dist_zero_left]
    linarith [dist_triangle (x 0) z (x 1), dist_comm z (x 0), hr.2]
  rw [Fin.sum_univ_two, h0, h1, add_zero]

/-- Plateau drift invariance (discrete sum form): if two radii give the same total smoothed
particle weight around `x`, then every individual kernel weight is identical at both radii. -/
theorem ballKernelWeight_eq_of_sum_eq {d N : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (x : EuclideanSpace ℝ (Fin d))
    (p : Fin N → EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hsum : ∑ j : Fin N, ballKernelWeight φ x r₁ (p j) =
      ∑ j : Fin N, ballKernelWeight φ x r₂ (p j)) :
    ∀ j : Fin N, ballKernelWeight φ x r₁ (p j) = ballKernelWeight φ x r₂ (p j) := by
  rcases le_total r₁ r₂ with hr | hr
  · exact fun j ↦ (Finset.sum_eq_sum_iff_of_le
      (fun k _ ↦ ballKernelWeight_mono hφ x hr (p k))).mp hsum j (Finset.mem_univ j)
  · exact fun j ↦ ((Finset.sum_eq_sum_iff_of_le
      (fun k _ ↦ ballKernelWeight_mono hφ x hr (p k))).mp hsum.symm j (Finset.mem_univ j)).symm

/-- Plateau drift invariance (measure integral form): if two radii give the same total smoothed
measure around `x`, then the kernel weights agree `μ`-almost everywhere. -/
theorem ballKernelWeight_ae_eq_of_integral_eq {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (μ : Measure (PhaseSpace d)) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hint : ∫ w, ballKernelWeight φ x r₁ (phasePos w) ∂μ =
      ∫ w, ballKernelWeight φ x r₂ (phasePos w) ∂μ) :
    ∀ᵐ w ∂μ, ballKernelWeight φ x r₁ (phasePos w) = ballKernelWeight φ x r₂ (phasePos w) := by
  have hi₁ := integrable_ballKernelWeight_phasePos hφ μ x r₁
  have hi₂ := integrable_ballKernelWeight_phasePos hφ μ x r₂
  rcases le_total r₁ r₂ with hr | hr
  · exact (integral_eq_iff_of_ae_le hi₁ hi₂
      (ae_of_all _ fun w ↦ ballKernelWeight_mono hφ x hr (phasePos w))).mp hint
  · exact ((integral_eq_iff_of_ae_le hi₂ hi₁
      (ae_of_all _ fun w ↦ ballKernelWeight_mono hφ x hr (phasePos w))).mp hint.symm).mono
      fun _ h ↦ h.symm

end BallWeightAndMoments

end Papers.arxiv_2210_05319
