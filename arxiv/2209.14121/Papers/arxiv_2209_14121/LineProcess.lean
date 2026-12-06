module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Planar Poisson Line Processes and Triangle Intersection Intensities

This module formalizes the parameterization of lines in the Euclidean plane `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`), non-degenerate directional distributions on `[0, π)`, stationary
Poisson line processes `X = X(γ, G)`, their intersection intensities `λ(θ)` and `λ` with fixed and
random lines, and the Poisson hitting law for lines intersecting two sides of a triangle without
hitting the third side.

## Main declarations

* `Papers.arxiv_2209_14121.PlanarLine`, `Papers.arxiv_2209_14121.lineSet`,
  `Papers.arxiv_2209_14121.wrapAngle`: lines in `EuclideanSpace ℝ (Fin 2)` parametrized by
  orientation angle `θ ∈ [0, π)` and signed distance `d ∈ ℝ`, with periodic extension to `[-π, π)`.
* `Papers.arxiv_2209_14121.NonDegenerateDirectionalMeasure`: probability measures `G` on `[0, π)`
  satisfying `G {θ} < 1` for every `θ ∈ [0, π)`.
* `Papers.arxiv_2209_14121.lineIntensityMeasure`,
  `Papers.arxiv_2209_14121.IsStationaryPoissonLineProcess`: stationary Poisson line process on
  `[0, π) × ℝ` with intensity `γ > 0` and directional distribution `G`, instantiated by the
  canonical Poisson law `(lineIntensityMeasure γ G).poissonLaw`.
* `Papers.arxiv_2209_14121.directionalIntensity`,
  `Papers.arxiv_2209_14121.jointIntersectionIntensity`,
  `Papers.arxiv_2209_14121.jointAngleDensity`: intersection intensity `λ(θ)`, total
  intersection intensity `λ`, and joint angle density `(θ, θ') ↦ |sin(θ - θ')| / λ`.
* `Papers.arxiv_2209_14121.segmentSet`, `Papers.arxiv_2209_14121.segmentHittingLines`,
  `Papers.arxiv_2209_14121.lineIntensityMeasure_segmentHittingLines`,
  `Papers.arxiv_2209_14121.hitParam`, `Papers.arxiv_2209_14121.fixedLineNonParallelSet`,
  `Papers.arxiv_2209_14121.isPoissonRandomMeasure_fixedLineIntersection_marked`,
  `Papers.arxiv_2209_14121.isPoissonRandomMeasure_fixedLineIntersection`: segment hitting
  intensities and fixed-line intersection Poisson point processes.
* `Papers.arxiv_2209_14121.triangleTwoSideHittingMean`,
  `Papers.arxiv_2209_14121.triangleTwoSideHittingLines`,
  `Papers.arxiv_2209_14121.lineIntensityMeasure_triangleTwoSideHittingLines`,
  `Papers.arxiv_2209_14121.hasLaw_triangleTwoSideHittingCount`,
  `Papers.arxiv_2209_14121.measureReal_zero_triangleTwoSideHitting`,
  `Papers.arxiv_2209_14121.poissonMeasure_real_zero_triangleTwoSideHittingMean`: mean, Poisson
  count law, and void probability for lines hitting sides `1` and `2` without side `3`.

## Source correspondence

* Section 2 in `Triangles_Final.tex` (`arXiv:2209.14121`):
  `PlanarLine`, `dirVec`, `normalVec`, `lineSet`, `wrapAngle`.
* Eq. (3) (Section 2.1) in `Triangles_Final.tex`:
  `directionalIntensity`, `directionalIntensity_pos`, `hitParam`,
  `mem_lineSet_mkPlanarLine_iff_eq_hitParam`,
  `isPoissonRandomMeasure_fixedLineIntersection_marked`,
  `isPoissonRandomMeasure_fixedLineIntersection`.
* Eq. (4) and Eq. (5) in `Triangles_Final.tex`:
  `jointIntersectionIntensity`, `jointIntersectionIntensity_pos`, `jointAngleDensity`,
  `setIntegral_jointAngleDensity`.
* Section 2.1 ("Intersection with a triangle") in
  `Triangles_Final.tex`:
  `segmentHittingLines`, `lineIntensityMeasure_segmentHittingLines`, `triangleTwoSideHittingMean`,
  `triangleTwoSideHittingLines`, `lineIntensityMeasure_triangleTwoSideHittingLines`,
  `hasLaw_triangleTwoSideHittingCount`, `measureReal_zero_triangleTwoSideHitting`,
  `poissonMeasure_real_zero_triangleTwoSideHittingMean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2209_14121

/-! ### Planar lines and angle normalization -/

/-- The plane `ℝ²` modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- Unit direction vector in `Plane2` making north-east angle `θ` with the horizontal axis. -/
@[expose] def dirVec (θ : ℝ) : Plane2 := !₂[Real.cos θ, Real.sin θ]

/-- Unit normal vector in `Plane2` orthogonal to `dirVec θ`. -/
@[expose] def normalVec (θ : ℝ) : Plane2 := !₂[-Real.sin θ, Real.cos θ]

/-- A line in `Plane2` parametrized by orientation angle `θ ∈ [0, π)` and signed distance `d` from
the origin. -/
@[ext]
structure PlanarLine where
  /-- Orientation angle `θ ∈ [0, π)` with the eastern horizontal. -/
  angle : ℝ
  /-- Proof that `0 ≤ angle`. -/
  angle_nonneg : 0 ≤ angle
  /-- Proof that `angle < π`. -/
  angle_lt_pi : angle < Real.pi
  /-- Signed distance `d ∈ ℝ` from the origin. -/
  dist : ℝ

/-- The affine subset of `Plane2` determined by a `PlanarLine` `(θ, d)`. -/
@[expose] def lineSet (L : PlanarLine) : Set Plane2 :=
  {x : Plane2 | ⟪x, normalVec L.angle⟫_ℝ = L.dist}

/-- The closed half-plane bounded by `L` containing the origin (for `L.dist ≥ 0`,
`⟪x, normalVec L.angle⟫ ≤ L.dist`, and symmetrically for `L.dist < 0`). -/
@[expose] def originHalfPlane (L : PlanarLine) : Set Plane2 :=
  if 0 ≤ L.dist then {x : Plane2 | ⟪x, normalVec L.angle⟫_ℝ ≤ L.dist}
  else {x : Plane2 | L.dist ≤ ⟪x, normalVec L.angle⟫_ℝ}

/-- Periodic reduction of an arbitrary real angle `θ` modulo `π` into `[0, π)`. -/
@[expose] def wrapAngle (θ : ℝ) : ℝ :=
  θ - Real.pi * (⌊θ / Real.pi⌋ : ℝ)

lemma dirVec_def (θ : ℝ) : dirVec θ = !₂[Real.cos θ, Real.sin θ] := rfl

lemma normalVec_def (θ : ℝ) : normalVec θ = !₂[-Real.sin θ, Real.cos θ] := rfl

lemma lineSet_def (L : PlanarLine) :
    lineSet L = {x : Plane2 | ⟪x, normalVec L.angle⟫_ℝ = L.dist} := rfl

@[simp]
lemma mem_lineSet_iff (L : PlanarLine) (x : Plane2) :
    x ∈ lineSet L ↔ ⟪x, normalVec L.angle⟫_ℝ = L.dist := by
  rw [lineSet_def L]; exact Iff.rfl

lemma originHalfPlane_def (L : PlanarLine) :
    originHalfPlane L =
      if 0 ≤ L.dist then {x : Plane2 | ⟪x, normalVec L.angle⟫_ℝ ≤ L.dist}
      else {x : Plane2 | L.dist ≤ ⟪x, normalVec L.angle⟫_ℝ} := rfl

lemma zero_mem_originHalfPlane (L : PlanarLine) : (0 : Plane2) ∈ originHalfPlane L := by
  rw [originHalfPlane_def L]; split_ifs with h
  · simpa [mem_ofPred_eq] using h
  · simpa [mem_ofPred_eq] using le_of_not_ge h

lemma wrapAngle_def (θ : ℝ) : wrapAngle θ = θ - Real.pi * (⌊θ / Real.pi⌋ : ℝ) := rfl

lemma wrapAngle_nonneg (θ : ℝ) : 0 ≤ wrapAngle θ := by
  rw [wrapAngle_def]
  have hmul := mul_le_mul_of_nonneg_left (Int.floor_le (θ / Real.pi)) Real.pi_pos.le
  rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at hmul; linarith

lemma wrapAngle_lt_pi (θ : ℝ) : wrapAngle θ < Real.pi := by
  rw [wrapAngle_def]
  have hmul := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (θ / Real.pi)) Real.pi_pos
  rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at hmul; linarith

lemma wrapAngle_eq_self {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi) : wrapAngle θ = θ := by
  rw [wrapAngle_def, Int.floor_eq_zero_iff.mpr ⟨div_nonneg h0 Real.pi_pos.le,
    (div_lt_one Real.pi_pos).mpr hpi⟩]; simp

lemma wrapAngle_add_pi (θ : ℝ) : wrapAngle (θ + Real.pi) = wrapAngle θ := by
  rw [wrapAngle_def, wrapAngle_def,
    show (θ + Real.pi) / Real.pi = θ / Real.pi + 1 by rw [add_div, div_self Real.pi_pos.ne'],
    Int.floor_add_one]; push_cast; ring

lemma abs_sin_wrapAngle_sub (θ θ' : ℝ) :
    |Real.sin (wrapAngle θ - wrapAngle θ')| = |Real.sin (θ - θ')| := by
  rw [wrapAngle_def, wrapAngle_def, show (θ - Real.pi * (⌊θ / Real.pi⌋ : ℝ)) -
      (θ' - Real.pi * (⌊θ' / Real.pi⌋ : ℝ)) =
      (θ - θ') + ((⌊θ' / Real.pi⌋ - ⌊θ / Real.pi⌋ : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- The line in `Plane2` obtained from an arbitrary angle `θ ∈ ℝ` and signed distance `d ∈ ℝ`,
flipping the sign of `d` whenever `⌊θ / π⌋` is odd so the geometric line is invariant under
`(θ, d) ↦ (θ + π, -d)`. -/
@[expose] def mkPlanarLine (θ d : ℝ) : PlanarLine where
  angle := wrapAngle θ
  angle_nonneg := wrapAngle_nonneg θ
  angle_lt_pi := wrapAngle_lt_pi θ
  dist := ((-1 : ℝ) ^ ⌊θ / Real.pi⌋) * d

lemma mkPlanarLine_angle (θ d : ℝ) : (mkPlanarLine θ d).angle = wrapAngle θ := rfl

lemma mkPlanarLine_dist (θ d : ℝ) :
    (mkPlanarLine θ d).dist = ((-1 : ℝ) ^ ⌊θ / Real.pi⌋) * d := rfl

lemma lineSet_mkPlanarLine_add_pi (θ d : ℝ) :
    lineSet (mkPlanarLine (θ + Real.pi) (-d)) = lineSet (mkPlanarLine θ d) := by
  ext x; simp only [mem_lineSet_iff, mkPlanarLine_angle, mkPlanarLine_dist, wrapAngle_add_pi]
  rw [show (θ + Real.pi) / Real.pi = θ / Real.pi + 1 by rw [add_div, div_self Real.pi_pos.ne'],
    Int.floor_add_one, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring_nf

/-! ### Directional distributions and stationary Poisson line processes -/

/-- A directional distribution `G` on `[0, π)` is a probability measure supported on `Ico 0 π` that
is non-degenerate, i.e. `G {θ} < 1` for every `θ ∈ [0, π)`. -/
structure NonDegenerateDirectionalMeasure (G : Measure ℝ) : Prop where
  /-- `G` is a probability measure on `ℝ`. -/
  isProbability : IsProbabilityMeasure G
  /-- `G` is concentrated on `[0, π)`. -/
  support_Ico : G (Ico 0 Real.pi)ᶜ = 0
  /-- No single orientation carries full mass `1`. -/
  atom_lt_one : ∀ θ ∈ Ico 0 Real.pi, G {θ} < 1

private lemma NonDegenerateDirectionalMeasure.measure_Ico {G : Measure ℝ}
    (hG : NonDegenerateDirectionalMeasure G) : G (Ico 0 Real.pi) = 1 := by
  have := hG.isProbability
  have hc := prob_compl_eq_one_sub (μ := G)
    (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) Real.pi))
  rw [hG.support_Ico] at hc; exact (tsub_eq_zero_iff_le.mp hc.symm).antisymm' prob_le_one

/-- Intensity measure `γ (G ⊗ Leb)` on `[0, π) × ℝ` of a stationary Poisson line process with
intensity `γ > 0` and directional distribution `G`. -/
@[expose] def lineIntensityMeasure (γ : ℝ) (G : Measure ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal γ) • ((G.restrict (Ico 0 Real.pi)).prod volume)

lemma lineIntensityMeasure_def (γ : ℝ) (G : Measure ℝ) :
    lineIntensityMeasure γ G = (ENNReal.ofReal γ) • ((G.restrict (Ico 0 Real.pi)).prod volume) :=
  rfl

instance instSigmaFiniteLineIntensityMeasure (γ : ℝ) (G : Measure ℝ) [IsFiniteMeasure G] :
    SigmaFinite (lineIntensityMeasure γ G) := by
  change SigmaFinite (Real.toNNReal γ • ((G.restrict (Ico 0 Real.pi)).prod volume))
  infer_instance

/-- A random point measure `X` on `(Ω, P)` is a stationary Poisson line process with intensity `γ`
and directional distribution `G` if `X` is a Poisson random measure with intensity measure
`lineIntensityMeasure γ G`. -/
@[expose] def IsStationaryPoissonLineProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Measure (ℝ × ℝ)) (γ : ℝ) (G : Measure ℝ) : Prop :=
  IsPoissonRandomMeasure P X (lineIntensityMeasure γ G)

lemma isStationaryPoissonLineProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Measure (ℝ × ℝ)) (γ : ℝ) (G : Measure ℝ) :
    IsStationaryPoissonLineProcess P X γ G ↔
      IsPoissonRandomMeasure P X (lineIntensityMeasure γ G) := Iff.rfl

/-- Canonical realization of a stationary Poisson line process on the configuration space
`Measure (ℝ × ℝ)` via `(lineIntensityMeasure γ G).poissonLaw`. -/
theorem isStationaryPoissonLineProcess_poissonLaw (γ : ℝ) (G : Measure ℝ) [IsFiniteMeasure G] :
    IsStationaryPoissonLineProcess (lineIntensityMeasure γ G).poissonLaw id γ G :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf

/-! ### Intersection intensities `λ(θ)` and `λ` -/

/-- Intersection intensity function `λ(θ) = ∫_{θ' ∈ [0, π)} |sin(θ - θ')| G(dθ')` of a stationary
Poisson line process with unit intensity and directional distribution `G`. -/
@[expose] def directionalIntensity (G : Measure ℝ) (θ : ℝ) : ℝ :=
  ∫ θ' in Ico 0 Real.pi, |Real.sin (θ - θ')| ∂G

lemma directionalIntensity_def (G : Measure ℝ) (θ : ℝ) :
    directionalIntensity G θ = ∫ θ' in Ico 0 Real.pi, |Real.sin (θ - θ')| ∂G := rfl

lemma directionalIntensity_nonneg (G : Measure ℝ) (θ : ℝ) :
    0 ≤ directionalIntensity G θ :=
  setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _

lemma directionalIntensity_add_pi (G : Measure ℝ) (θ : ℝ) :
    directionalIntensity G (θ + Real.pi) = directionalIntensity G θ := by
  refine setIntegral_congr_fun measurableSet_Ico fun θ' _ ↦ ?_
  rw [show θ + Real.pi - θ' = (θ - θ') + Real.pi by ring, Real.sin_add_pi, abs_neg]

lemma integrableOn_abs_sin_sub (G : Measure ℝ) [IsFiniteMeasure G] (θ : ℝ) :
    IntegrableOn (fun θ' ↦ |Real.sin (θ - θ')|) (Ico 0 Real.pi) G :=
  Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (hs := measure_ne_top G _))
    (Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ' ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact Real.abs_sin_le_one _)

private lemma sin_sub_ne_zero_of_mem_Ico {θ θ' : ℝ}
    (hθ : θ ∈ Ico 0 Real.pi) (hθ' : θ' ∈ Ico 0 Real.pi) (hne : θ' ≠ θ) :
    Real.sin (θ - θ') ≠ 0 := by
  rw [ne_eq, Real.sin_eq_zero_iff]; rintro ⟨k, hk⟩
  rcases lt_trichotomy k 0 with hk' | rfl | hk'
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk'
    nlinarith [Real.pi_pos, hθ.1, hθ'.2]
  · simp only [Int.cast_zero, zero_mul] at hk; exact hne (by linarith)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hk'
    nlinarith [Real.pi_pos, hθ.2, hθ'.1]

/-- For a non-degenerate directional distribution `G`, `λ(θ) > 0` for every `θ ∈ [0, π)`. -/
theorem directionalIntensity_pos {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G)
    {θ : ℝ} (hθ : θ ∈ Ico 0 Real.pi) :
    0 < directionalIntensity G θ := by
  have := hG.isProbability
  rw [directionalIntensity_def, setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (integrableOn_abs_sin_sub G θ)]
  refine lt_of_lt_of_le ?_ (measure_mono (show (Ico 0 Real.pi \ {θ}) ⊆
      Function.support (fun θ' ↦ |Real.sin (θ - θ')|) ∩ Ico 0 Real.pi from
    fun θ' ⟨hm, hne⟩ ↦ ⟨abs_ne_zero.mpr (sin_sub_ne_zero_of_mem_Ico hθ hm hne), hm⟩))
  rw [measure_sdiff (singleton_subset_iff.mpr hθ) (measurableSet_singleton θ).nullMeasurableSet
    (measure_ne_top G _), hG.measure_Ico]
  exact tsub_pos_of_lt (hG.atom_lt_one θ hθ)

/-- Total intersection intensity `λ = ∫_0^π λ(θ) G(dθ)` of a stationary Poisson line process. -/
@[expose] def jointIntersectionIntensity (G : Measure ℝ) : ℝ :=
  ∫ θ in Ico 0 Real.pi, directionalIntensity G θ ∂G

lemma jointIntersectionIntensity_def (G : Measure ℝ) :
    jointIntersectionIntensity G = ∫ θ in Ico 0 Real.pi, directionalIntensity G θ ∂G := rfl

lemma jointIntersectionIntensity_nonneg (G : Measure ℝ) :
    0 ≤ jointIntersectionIntensity G :=
  setIntegral_nonneg measurableSet_Ico fun θ _ ↦ directionalIntensity_nonneg G θ

/-- For a non-degenerate directional distribution `G`, `λ > 0`. -/
theorem jointIntersectionIntensity_pos {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G) :
    0 < jointIntersectionIntensity G := by
  have := hG.isProbability
  have hint : IntegrableOn (directionalIntensity G) (Ico 0 Real.pi) G := by
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (hs := measure_ne_top G _))
      (?_) (Filter.Eventually.of_forall fun θ ↦ ?_)
    · exact (continuous_iff_continuousAt.mpr fun θ₀ ↦
        tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (Filter.Eventually.of_forall fun _ ↦ (Real.continuous_sin.comp
            (continuous_const.sub continuous_id)).abs.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact Real.abs_sin_le_one _)
          (integrableOn_const (hs := measure_ne_top G _))
          (Filter.Eventually.of_forall fun _ ↦ (Real.continuous_sin.comp
            (continuous_id.sub continuous_const)).abs.tendsto θ₀)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (directionalIntensity_nonneg G θ)]
      exact (setIntegral_mono_on (integrableOn_abs_sin_sub G θ)
        (integrableOn_const (hs := measure_ne_top G _)) measurableSet_Ico
        fun _ _ ↦ Real.abs_sin_le_one _).trans (by
          rw [setIntegral_const, smul_eq_mul, mul_one]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one]))
  rw [jointIntersectionIntensity_def, setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun θ ↦ directionalIntensity_nonneg G θ) hint]
  refine lt_of_lt_of_le (by rw [hG.measure_Ico]; exact zero_lt_one) (measure_mono
    fun θ hθ ↦ ⟨ne_of_gt (directionalIntensity_pos hG hθ), hθ⟩)

/-- Joint density `(θ, θ') ↦ |sin(θ - θ')| / λ` with respect to `G ⊗ G` of the orientation angles
at the intersection of two random lines from `X(γ, G)`. -/
@[expose] def jointAngleDensity (G : Measure ℝ) (θ θ' : ℝ) : ℝ :=
  |Real.sin (θ - θ')| / jointIntersectionIntensity G

lemma jointAngleDensity_def (G : Measure ℝ) (θ θ' : ℝ) :
    jointAngleDensity G θ θ' = |Real.sin (θ - θ')| / jointIntersectionIntensity G := rfl

lemma jointAngleDensity_nonneg (G : Measure ℝ) (θ θ' : ℝ) :
    0 ≤ jointAngleDensity G θ θ' :=
  div_nonneg (abs_nonneg _) (jointIntersectionIntensity_nonneg G)

/-- The joint orientation density `jointAngleDensity G` integrates to `1` over `[0, π) × [0, π)`
with respect to `G ⊗ G`. -/
theorem setIntegral_jointAngleDensity {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G) :
    ∫ p in Ico 0 Real.pi ×ˢ Ico 0 Real.pi, jointAngleDensity G p.1 p.2 ∂(G.prod G) = 1 := by
  have := hG.isProbability
  simp only [jointAngleDensity_def, div_eq_mul_inv]; rw [integral_mul_const]
  have hprod : (∫ p in Ico 0 Real.pi ×ˢ Ico 0 Real.pi, |Real.sin (p.1 - p.2)| ∂(G.prod G)) =
      jointIntersectionIntensity G := by
    rw [← Measure.prod_restrict, integral_prod (fun p : ℝ × ℝ ↦ |Real.sin (p.1 - p.2)|)
      (Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const _)
        (Real.continuous_sin.comp (continuous_fst.sub continuous_snd)).abs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact Real.abs_sin_le_one _))]
    rfl
  rw [hprod, mul_inv_cancel₀ (ne_of_gt (jointIntersectionIntensity_pos hG))]

/-! ### Intersection of a Poisson line process with a triangle -/

/-- Mean number `(γ / 2)(t₁ λ(θ₁) + t₂ λ(θ₂) - t₃ λ(θ₃))` of lines of `X(γ, G)` intersecting sides
`1` and `2` of a triangle with side lengths `t₁, t₂, t₃` and side angles `θ₁, θ₂, θ₃`, without
intersecting side `3`. -/
@[expose] def triangleTwoSideHittingMean (γ : ℝ) (G : Measure ℝ) (t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  (γ / 2) * (t₁ * directionalIntensity G θ₁ + t₂ * directionalIntensity G θ₂ -
    t₃ * directionalIntensity G θ₃)

lemma triangleTwoSideHittingMean_def (γ : ℝ) (G : Measure ℝ) (t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ) :
    triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃ =
      (γ / 2) * (t₁ * directionalIntensity G θ₁ + t₂ * directionalIntensity G θ₂ -
        t₃ * directionalIntensity G θ₃) := rfl

private lemma abs_sin_triangle_le {t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht₃ : 0 ≤ t₃) (hclose : t₁ • dirVec θ₁ + t₂ • dirVec θ₂ + t₃ • dirVec θ₃ = 0) (θ' : ℝ) :
    t₃ * |Real.sin (θ₃ - θ')| ≤ t₁ * |Real.sin (θ₁ - θ')| + t₂ * |Real.sin (θ₂ - θ')| := by
  have h0 : t₁ * Real.cos θ₁ + t₂ * Real.cos θ₂ + t₃ * Real.cos θ₃ = 0 := by
    simpa [dirVec_def] using congr_arg (fun v : Plane2 ↦ v 0) hclose
  have h1 : t₁ * Real.sin θ₁ + t₂ * Real.sin θ₂ + t₃ * Real.sin θ₃ = 0 := by
    simpa [dirVec_def] using congr_arg (fun v : Plane2 ↦ v 1) hclose
  have hid : t₃ * Real.sin (θ₃ - θ') = -(t₁ * Real.sin (θ₁ - θ') + t₂ * Real.sin (θ₂ - θ')) := by
    simp only [Real.sin_sub]; linear_combination Real.cos θ' * h1 - Real.sin θ' * h0
  calc
    t₃ * |Real.sin (θ₃ - θ')| = |t₃ * Real.sin (θ₃ - θ')| := by rw [abs_mul, abs_of_nonneg ht₃]
    _ = |t₁ * Real.sin (θ₁ - θ') + t₂ * Real.sin (θ₂ - θ')| := by rw [hid, abs_neg]
    _ ≤ |t₁ * Real.sin (θ₁ - θ')| + |t₂ * Real.sin (θ₂ - θ')| := abs_add_le _ _
    _ = t₁ * |Real.sin (θ₁ - θ')| + t₂ * |Real.sin (θ₂ - θ')| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]

/-- By the Crofton–Steiner triangle inequality for `d_G(u, v) = ‖u - v‖ λ(θ_{uv})`,
`t₃ λ(θ₃) ≤ t₁ λ(θ₁) + t₂ λ(θ₂)` whenever the three triangle edge vectors satisfy
`t₁ dirVec θ₁ + t₂ dirVec θ₂ + t₃ dirVec θ₃ = 0`. -/
theorem triangleTwoSideHittingMean_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (G : Measure ℝ) [IsFiniteMeasure G]
    {t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (hclose : t₁ • dirVec θ₁ + t₂ • dirVec θ₂ + t₃ • dirVec θ₃ = 0) :
    0 ≤ triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃ := by
  rw [triangleTwoSideHittingMean_def]; refine mul_nonneg (by linarith) (sub_nonneg.mpr ?_)
  simp only [directionalIntensity_def]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_abs_sin_sub G θ₁).const_mul t₁)
      ((integrableOn_abs_sin_sub G θ₂).const_mul t₂)]
  exact setIntegral_mono_on ((integrableOn_abs_sin_sub G θ₃).const_mul t₃)
    (((integrableOn_abs_sin_sub G θ₁).const_mul t₁).add
      ((integrableOn_abs_sin_sub G θ₂).const_mul t₂))
    measurableSet_Ico fun θ' _ ↦ abs_sin_triangle_le ht₁ ht₂ ht₃ hclose θ'

/-- Probability `exp(-(γ / 2)(t₁ λ(θ₁) + t₂ λ(θ₂) - t₃ λ(θ₃)))` that a Poisson random variable
with mean `triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃` takes the value `0`, i.e., no lines
of `X(γ, G)` intersect sides `1` and `2` of the triangle without hitting side `3`. -/
@[expose] def triangleTwoSideVoidProb (γ : ℝ) (G : Measure ℝ) (t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  Real.exp (-triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃)

lemma triangleTwoSideVoidProb_def (γ : ℝ) (G : Measure ℝ) (t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ) :
    triangleTwoSideVoidProb γ G t₁ t₂ t₃ θ₁ θ₂ θ₃ =
      Real.exp (-triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃) := rfl

theorem poissonMeasure_real_zero_triangleTwoSideHittingMean
    {γ : ℝ} (hγ : 0 ≤ γ) (G : Measure ℝ) [IsFiniteMeasure G]
    {t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (hclose : t₁ • dirVec θ₁ + t₂ • dirVec θ₂ + t₃ • dirVec θ₃ = 0) :
    (poissonMeasure (triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃).toNNReal).real {0} =
      triangleTwoSideVoidProb γ G t₁ t₂ t₃ θ₁ θ₂ θ₃ := by
  rw [ProbabilityTheory.poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (triangleTwoSideHittingMean_nonneg hγ G ht₁ ht₂ ht₃ hclose),
    triangleTwoSideVoidProb_def]; simp

/-! ### Line-segment hitting sets and fixed-line intersections -/

private lemma inner_dirVec_normalVec (θ θ' : ℝ) :
    ⟪dirVec θ, normalVec θ'⟫_ℝ = Real.sin (θ - θ') := by
  rw [dirVec_def, normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]; simp [Real.sin_sub]; ring

private lemma inner_normalVec_normalVec (θ θ' : ℝ) :
    ⟪normalVec θ, normalVec θ'⟫_ℝ = Real.cos (θ - θ') := by
  rw [normalVec_def, normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]; simp [Real.cos_sub]; ring

private lemma inner_diff_dirVec {a b : Plane2} {t θ θ' : ℝ} (hab : b - a = t • dirVec θ) :
    ⟪b, normalVec θ'⟫_ℝ - ⟪a, normalVec θ'⟫_ℝ = t * Real.sin (θ - θ') := by
  rw [← inner_sub_left, hab, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_dirVec_normalVec]

/-- Closed line segment between `a` and `b` in `Plane2`. -/
@[expose] def segmentSet (a b : Plane2) : Set Plane2 :=
  {x | ∃ s ∈ Icc (0 : ℝ) 1, x = (1 - s) • a + s • b}

lemma segmentSet_def (a b : Plane2) :
    segmentSet a b = {x | ∃ s ∈ Icc (0 : ℝ) 1, x = (1 - s) • a + s • b} := rfl

lemma mem_segmentSet_iff {a b x : Plane2} :
    x ∈ segmentSet a b ↔ ∃ s ∈ Icc (0 : ℝ) 1, x = (1 - s) • a + s • b := Iff.rfl

/-- Line coordinates `(θ, d) ∈ [0, π) × ℝ` whose line meets `segmentSet a b`. -/
@[expose] def segmentHittingLines (a b : Plane2) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico 0 Real.pi ∧
    ∃ s ∈ Icc (0 : ℝ) 1, ⟪(1 - s) • a + s • b, normalVec p.1⟫_ℝ = p.2}

lemma segmentHittingLines_def (a b : Plane2) : segmentHittingLines a b =
    {p | p.1 ∈ Ico 0 Real.pi ∧
      ∃ s ∈ Icc (0 : ℝ) 1, ⟪(1 - s) • a + s • b, normalVec p.1⟫_ℝ = p.2} := rfl

lemma mem_segmentHittingLines_iff_nonempty_inter {a b : Plane2} {p : ℝ × ℝ} :
    p ∈ segmentHittingLines a b ↔ ∃ h0 : 0 ≤ p.1, ∃ hpi : p.1 < Real.pi,
      (lineSet ⟨p.1, h0, hpi, p.2⟩ ∩ segmentSet a b).Nonempty := by
  rw [segmentHittingLines_def, mem_ofPred_eq]
  refine ⟨fun ⟨⟨h0, hpi⟩, s, hs, hd⟩ ↦ ⟨h0, hpi, (1 - s) • a + s • b, hd, s, hs, rfl⟩, ?_⟩
  rintro ⟨h0, hpi, _, hxL, s, hs, rfl⟩; exact ⟨⟨h0, hpi⟩, s, hs, hxL⟩

lemma mem_segmentHittingLines_iff {a b : Plane2} {p : ℝ × ℝ} : p ∈ segmentHittingLines a b ↔
    p.1 ∈ Ico 0 Real.pi ∧ p.2 ∈ uIcc ⟪a, normalVec p.1⟫_ℝ ⟪b, normalVec p.1⟫_ℝ := by
  rw [segmentHittingLines_def, mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
  set u := ⟪a, normalVec p.1⟫_ℝ; set v := ⟪b, normalVec p.1⟫_ℝ
  simp_rw [show ∀ s : ℝ, ⟪(1 - s) • a + s • b, normalVec p.1⟫_ℝ = (1 - s) * u + s * v by
    intro s; rw [inner_add_left, inner_smul_left, inner_smul_left]; simp [u, v]]
  refine ⟨fun ⟨s, ⟨hs0, hs1⟩, hs⟩ ↦ ⟨by nlinarith [min_le_left u v, min_le_right u v],
      by nlinarith [le_max_left u v, le_max_right u v]⟩, fun ⟨hmin, hmax⟩ ↦ ?_⟩
  rcases lt_trichotomy u v with hlt | huv | hgt
  · rw [min_eq_left hlt.le] at hmin; rw [max_eq_right hlt.le] at hmax
    exact ⟨(p.2 - u) / (v - u), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, by field_simp [(sub_pos.mpr hlt).ne']; ring⟩
  · simp only [huv, min_self, max_self] at hmin hmax
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [huv, le_antisymm hmax hmin]⟩
  · rw [min_eq_right hgt.le] at hmin; rw [max_eq_left hgt.le] at hmax
    exact ⟨(u - p.2) / (u - v), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, by field_simp [(sub_pos.mpr hgt).ne']; ring⟩

lemma measurableSet_segmentHittingLines (a b : Plane2) :
    MeasurableSet (segmentHittingLines a b) := by
  have hm (x : Plane2) : Measurable fun p : ℝ × ℝ ↦ ⟪x, normalVec p.1⟫_ℝ := by
    simp only [normalVec_def, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    fun_prop
  rw [show segmentHittingLines a b = (Prod.fst ⁻¹' Ico 0 Real.pi) ∩
      {p : ℝ × ℝ | min ⟪a, normalVec p.1⟫_ℝ ⟪b, normalVec p.1⟫_ℝ ≤ p.2} ∩
      {p : ℝ × ℝ | p.2 ≤ max ⟪a, normalVec p.1⟫_ℝ ⟪b, normalVec p.1⟫_ℝ} by
    ext p; simp [mem_segmentHittingLines_iff, uIcc, and_assoc]]
  exact ((measurable_fst measurableSet_Ico).inter
    (measurableSet_le ((hm a).min (hm b)) measurable_snd)).inter
    (measurableSet_le measurable_snd ((hm a).max (hm b)))

/-- Intensity of lines of `X(γ, G)` hitting a segment of length `t` and angle `θ` is
`γ * t * λ(θ)`. -/
theorem lineIntensityMeasure_segmentHittingLines {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Measure ℝ) [IsFiniteMeasure G] {a b : Plane2} {t θ : ℝ}
    (ht : 0 ≤ t) (hab : b - a = t • dirVec θ) :
    lineIntensityMeasure γ G (segmentHittingLines a b) =
      ENNReal.ofReal (γ * t * directionalIntensity G θ) := by
  have hsec (θ' : ℝ) (hθ' : θ' ∈ Ico 0 Real.pi) :
      volume (Prod.mk θ' ⁻¹' segmentHittingLines a b) =
        ENNReal.ofReal (t * |Real.sin (θ - θ')|) := by
    rw [show Prod.mk θ' ⁻¹' segmentHittingLines a b =
        uIcc ⟪a, normalVec θ'⟫_ℝ ⟪b, normalVec θ'⟫_ℝ by
      ext d; simp [mem_preimage, mem_segmentHittingLines_iff, hθ'],
      Real.volume_interval, inner_diff_dirVec hab, abs_mul, abs_of_nonneg ht]
  rw [lineIntensityMeasure_def, smul_apply, smul_eq_mul,
    Measure.prod_apply (measurableSet_segmentHittingLines a b),
    ← lintegral_indicator measurableSet_Ico, lintegral_indicator measurableSet_Ico,
    setLIntegral_congr_fun measurableSet_Ico hsec,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_abs_sin_sub G θ).const_mul t)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg ht (abs_nonneg _)),
    integral_const_mul, ← directionalIntensity_def, ← ENNReal.ofReal_mul hγ, mul_assoc]

/-- Signed parameter along `L₀` where the non-parallel line `mkPlanarLine θ' d'` hits `L₀`. -/
@[expose] def hitParam (L₀ : PlanarLine) (θ' d' : ℝ) : ℝ :=
  (d' - L₀.dist * Real.cos (L₀.angle - θ')) / Real.sin (L₀.angle - θ')

lemma hitParam_def (L₀ : PlanarLine) (θ' d' : ℝ) : hitParam L₀ θ' d' =
    (d' - L₀.dist * Real.cos (L₀.angle - θ')) / Real.sin (L₀.angle - θ') := rfl

lemma paramPoint_mem_lineSet (L₀ : PlanarLine) (t : ℝ) :
    (L₀.dist • normalVec L₀.angle + t • dirVec L₀.angle) ∈ lineSet L₀ := by
  rw [mem_lineSet_iff, inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply,
    starRingEnd_apply, star_trivial, star_trivial, inner_normalVec_normalVec,
    inner_dirVec_normalVec, sub_self, Real.cos_zero, Real.sin_zero]; ring

/-- Intersection of `L₀` with a non-parallel line `mkPlanarLine θ' d'` (`θ' ∈ [0, π)`). -/
theorem mem_lineSet_mkPlanarLine_iff_eq_hitParam (L₀ : PlanarLine) {θ' d' t : ℝ}
    (hθ' : θ' ∈ Ico 0 Real.pi) (hne : θ' ≠ L₀.angle) :
    (L₀.dist • normalVec L₀.angle + t • dirVec L₀.angle) ∈ lineSet (mkPlanarLine θ' d') ↔
      t = hitParam L₀ θ' d' := by
  have hfl : ⌊θ' / Real.pi⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hθ'.1 Real.pi_pos.le, (div_lt_one Real.pi_pos).mpr hθ'.2⟩
  have hs : Real.sin (L₀.angle - θ') ≠ 0 :=
    sin_sub_ne_zero_of_mem_Ico ⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩ hθ' hne
  rw [mem_lineSet_iff, mkPlanarLine_angle, wrapAngle_eq_self hθ'.1 hθ'.2, mkPlanarLine_dist,
    hfl, zpow_zero, one_mul, inner_add_left, inner_smul_left, inner_smul_left,
    starRingEnd_apply, starRingEnd_apply, star_trivial, star_trivial,
    inner_normalVec_normalVec, inner_dirVec_normalVec, hitParam_def]
  exact ⟨fun h ↦ by field_simp [hs]; linarith, fun h ↦ by rw [h]; field_simp [hs]; ring⟩

/-- Line coordinates `(θ', d') ∈ [0, π) × ℝ` not parallel to `L₀`. -/
@[expose] def fixedLineNonParallelSet (L₀ : PlanarLine) : Set (ℝ × ℝ) :=
  (Ico 0 Real.pi \ {L₀.angle}) ×ˢ univ

lemma fixedLineNonParallelSet_def (L₀ : PlanarLine) :
    fixedLineNonParallelSet L₀ = (Ico 0 Real.pi \ {L₀.angle}) ×ˢ univ := rfl

lemma measurableSet_fixedLineNonParallelSet (L₀ : PlanarLine) :
    MeasurableSet (fixedLineNonParallelSet L₀) :=
  (measurableSet_Ico.diff (measurableSet_singleton _)).prod MeasurableSet.univ

private lemma measurable_hitParamPair (L₀ : PlanarLine) :
    Measurable fun p : ℝ × ℝ ↦ (hitParam L₀ p.1 p.2, p.1) := by
  refine Measurable.prodMk ?_ measurable_fst; simp only [hitParam_def]
  exact (measurable_snd.sub (measurable_const.mul
    (Real.continuous_cos.comp (continuous_const.sub continuous_fst)).measurable)).div
    (Real.continuous_sin.comp (continuous_const.sub continuous_fst)).measurable

lemma withDensity_abs_sin_univ (G : Measure ℝ) [IsFiniteMeasure G] (θ : ℝ) :
    (G.withDensity fun θ' ↦
      if θ' ∈ Ico 0 Real.pi then ENNReal.ofReal |Real.sin (θ - θ')| else 0) univ =
      ENNReal.ofReal (directionalIntensity G θ) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    show (fun θ' ↦ if θ' ∈ Ico 0 Real.pi then ENNReal.ofReal |Real.sin (θ - θ')| else 0) =
      (Ico 0 Real.pi).indicator (fun θ' ↦ ENNReal.ofReal |Real.sin (θ - θ')|) by
        ext θ'; simp [indicator, mem_Ico],
    lintegral_indicator measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_abs_sin_sub G θ)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _), directionalIntensity_def]

private lemma map_restrict_lineIntensityMeasure_fixedLine
    (γ : ℝ) (G : Measure ℝ) [IsFiniteMeasure G] (L₀ : PlanarLine) :
    ((lineIntensityMeasure γ G).restrict (fixedLineNonParallelSet L₀)).map
        (fun p ↦ (hitParam L₀ p.1 p.2, p.1)) =
      ENNReal.ofReal γ • (volume.prod (G.withDensity fun θ' ↦
        if θ' ∈ Ico 0 Real.pi then ENNReal.ofReal |Real.sin (L₀.angle - θ')| else 0)) := by
  set f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (hitParam L₀ p.1 p.2, p.1)
  set w : ℝ → ℝ≥0∞ := fun θ' ↦
    if θ' ∈ Ico 0 Real.pi then ENNReal.ofReal |Real.sin (L₀.angle - θ')| else 0
  have hf : Measurable f := measurable_hitParamPair L₀
  have hw : Measurable w := Measurable.ite measurableSet_Ico
    (Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs.measurable.ennreal_ofReal
    measurable_const
  rw [lineIntensityMeasure_def, Measure.restrict_smul, Measure.map_smul _ hf.aemeasurable,
    fixedLineNonParallelSet_def, ← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict (measurableSet_Ico.diff (measurableSet_singleton L₀.angle)),
    inter_eq_left.mpr sdiff_subset]
  congr 1; ext E hE
  rw [Measure.map_apply hf hE, Measure.prod_apply (hf hE), Measure.prod_apply_symm hE,
    lintegral_withDensity_eq_lintegral_mul G hw (measurable_measure_prodMk_right hE),
    ← lintegral_indicator (measurableSet_Ico.diff (measurableSet_singleton L₀.angle))]
  refine lintegral_congr fun θ' ↦ ?_
  by_cases hθ' : θ' ∈ Ico 0 Real.pi \ {L₀.angle}
  · have hs : Real.sin (L₀.angle - θ') ≠ 0 :=
      sin_sub_ne_zero_of_mem_Ico ⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩ hθ'.1 hθ'.2
    rw [indicator_of_mem hθ', show Prod.mk θ' ⁻¹' (f ⁻¹' E) =
        (fun d' ↦ d' + (-(L₀.dist * Real.cos (L₀.angle - θ')))) ⁻¹'
          ((· * (Real.sin (L₀.angle - θ'))⁻¹) ⁻¹' {t : ℝ | (t, θ') ∈ E}) by
        ext d'; simp [f, hitParam_def, div_eq_mul_inv, sub_eq_add_neg],
      measure_preimage_add_right, Real.volume_preimage_mul_right (inv_ne_zero hs), inv_inv,
      Pi.mul_apply]; dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hθ'.1 h]; rfl
  · rw [indicator_of_notMem hθ', Pi.mul_apply]; dsimp only [w]; split_ifs with hIco
    · simp [show θ' = L₀.angle by by_contra hne; exact hθ' ⟨hIco, hne⟩]
    · simp

/-- Marked Poisson point process obtained by intersecting `X(γ, G)` with a fixed line `L₀`. -/
theorem isPoissonRandomMeasure_fixedLineIntersection_marked
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Measure (ℝ × ℝ)}
    {γ : ℝ} {G : Measure ℝ} [IsFiniteMeasure G]
    (hX : IsStationaryPoissonLineProcess P X γ G) (L₀ : PlanarLine) :
    IsPoissonRandomMeasure P
      (fun ω ↦ ((X ω).restrict (fixedLineNonParallelSet L₀)).map
        (fun p ↦ (hitParam L₀ p.1 p.2, p.1)))
      (ENNReal.ofReal γ • (volume.prod (G.withDensity fun θ' ↦
        if θ' ∈ Ico 0 Real.pi then ENNReal.ofReal |Real.sin (L₀.angle - θ')| else 0))) := by
  have h := ((isStationaryPoissonLineProcess_iff _ _ _ _).mp hX).restrict
    (measurableSet_fixedLineNonParallelSet L₀) |>.map (measurable_hitParamPair L₀)
  rwa [map_restrict_lineIntensityMeasure_fixedLine] at h

/-- Ground Poisson point process on `ℝ` of intersections of `X(γ, G)` with `L₀`, having intensity
`γ λ(L₀.angle)`. -/
theorem isPoissonRandomMeasure_fixedLineIntersection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Measure (ℝ × ℝ)}
    {γ : ℝ} (hγ : 0 ≤ γ) {G : Measure ℝ} [IsFiniteMeasure G]
    (hX : IsStationaryPoissonLineProcess P X γ G) (L₀ : PlanarLine) :
    IsPoissonRandomMeasure P
      (fun ω ↦ (((X ω).restrict (fixedLineNonParallelSet L₀)).map
        (fun p ↦ (hitParam L₀ p.1 p.2, p.1))).map Prod.fst)
      (ENNReal.ofReal (γ * directionalIntensity G L₀.angle) • volume) := by
  have hmarked := (isPoissonRandomMeasure_fixedLineIntersection_marked hX L₀).map measurable_fst
  have hmap : (ENNReal.ofReal γ • ((volume : Measure ℝ).prod (G.withDensity fun θ' ↦
      if θ' ∈ Ico 0 Real.pi then ENNReal.ofReal |Real.sin (L₀.angle - θ')| else 0))).map
      Prod.fst = ENNReal.ofReal (γ * directionalIntensity G L₀.angle) • volume := by
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
      withDensity_abs_sin_univ G L₀.angle, smul_smul, ← ENNReal.ofReal_mul hγ]
  rwa [hmap] at hmarked

/-! ### Triangle two-side hitting Poisson law -/

/-- Line coordinates `(θ, d) ∈ [0, π) × ℝ` meeting sides `v₁v₂` and `v₂v₃` without `v₃v₁`. -/
@[expose] def triangleTwoSideHittingLines (v₁ v₂ v₃ : Plane2) : Set (ℝ × ℝ) :=
  (segmentHittingLines v₁ v₂ ∩ segmentHittingLines v₂ v₃) \ segmentHittingLines v₃ v₁

lemma triangleTwoSideHittingLines_def (v₁ v₂ v₃ : Plane2) : triangleTwoSideHittingLines v₁ v₂ v₃ =
    (segmentHittingLines v₁ v₂ ∩ segmentHittingLines v₂ v₃) \ segmentHittingLines v₃ v₁ := rfl

lemma measurableSet_triangleTwoSideHittingLines (v₁ v₂ v₃ : Plane2) :
    MeasurableSet (triangleTwoSideHittingLines v₁ v₂ v₃) :=
  ((measurableSet_segmentHittingLines v₁ v₂).inter
    (measurableSet_segmentHittingLines v₂ v₃)).diff (measurableSet_segmentHittingLines v₃ v₁)

private lemma volume_uIcc_inter_sdiff_of_le {x₁ x₂ x₃ : ℝ} (h13 : x₁ ≤ x₃) :
    volume ((uIcc x₁ x₂ ∩ uIcc x₂ x₃) \ uIcc x₃ x₁) =
      ENNReal.ofReal ((|x₂ - x₁| + |x₃ - x₂| - |x₁ - x₃|) / 2) := by
  rcases le_total x₂ x₁ with h21 | h12
  · rw [uIcc_of_ge h21, uIcc_of_le (h21.trans h13), uIcc_of_ge h13,
      show (Icc x₂ x₁ ∩ Icc x₂ x₃) \ Icc x₁ x₃ = Ico x₂ x₁ by
        ext y; simp only [mem_sdiff, mem_inter_iff, mem_Icc, mem_Ico]
        exact ⟨fun ⟨⟨h, _⟩, n⟩ ↦ ⟨h.1, lt_of_not_ge fun h1 ↦ n ⟨h1, h.2.trans h13⟩⟩,
          fun ⟨a, b⟩ ↦ ⟨⟨⟨a, b.le⟩, ⟨a, b.le.trans h13⟩⟩, fun ⟨h1, _⟩ ↦ b.not_ge h1⟩⟩,
      Real.volume_Ico, abs_of_nonpos (sub_nonpos.mpr h21),
      abs_of_nonneg (sub_nonneg.mpr (h21.trans h13)), abs_of_nonpos (sub_nonpos.mpr h13)]; ring_nf
  · rcases le_total x₂ x₃ with h23 | h32
    · rw [uIcc_of_le h12, uIcc_of_le h23, uIcc_of_ge h13,
        show (Icc x₁ x₂ ∩ Icc x₂ x₃) \ Icc x₁ x₃ = ∅ by
          ext y; simp only [mem_sdiff, mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
          rintro ⟨⟨a, b⟩, n⟩; exact n ⟨a.1, b.2⟩,
        measure_empty, abs_of_nonneg (sub_nonneg.mpr h12),
        abs_of_nonneg (sub_nonneg.mpr h23), abs_of_nonpos (sub_nonpos.mpr h13)]; ring_nf; simp
    · rw [uIcc_of_le h12, uIcc_of_ge h32, uIcc_of_ge h13,
        show (Icc x₁ x₂ ∩ Icc x₃ x₂) \ Icc x₁ x₃ = Ioc x₃ x₂ by
          ext y; simp only [mem_sdiff, mem_inter_iff, mem_Icc, mem_Ioc]
          exact ⟨fun ⟨⟨a, _⟩, n⟩ ↦ ⟨lt_of_not_ge fun h3 ↦ n ⟨a.1, h3⟩, a.2⟩,
            fun ⟨a, b⟩ ↦ ⟨⟨⟨h13.trans a.le, b⟩, ⟨a.le, b⟩⟩, fun ⟨_, h3⟩ ↦ a.not_ge h3⟩⟩,
        Real.volume_Ioc, abs_of_nonneg (sub_nonneg.mpr h12),
        abs_of_nonpos (sub_nonpos.mpr h32), abs_of_nonpos (sub_nonpos.mpr h13)]; ring_nf

private lemma volume_uIcc_inter_sdiff (x₁ x₂ x₃ : ℝ) :
    volume ((uIcc x₁ x₂ ∩ uIcc x₂ x₃) \ uIcc x₃ x₁) =
      ENNReal.ofReal ((|x₂ - x₁| + |x₃ - x₂| - |x₁ - x₃|) / 2) := by
  rcases le_total x₁ x₃ with h13 | h31
  · exact volume_uIcc_inter_sdiff_of_le h13
  · rw [show (uIcc x₁ x₂ ∩ uIcc x₂ x₃) \ uIcc x₃ x₁ = (uIcc x₃ x₂ ∩ uIcc x₂ x₁) \ uIcc x₁ x₃ by
        rw [uIcc_comm x₁ x₂, uIcc_comm x₂ x₃, inter_comm, uIcc_comm x₃ x₁],
      volume_uIcc_inter_sdiff_of_le h31, abs_sub_comm x₂ x₃, abs_sub_comm x₁ x₂,
      abs_sub_comm x₃ x₁, add_comm |x₃ - x₂|]

/-- Intensity measure of lines of `X(γ, G)` hitting sides `v₁v₂` and `v₂v₃` without `v₃v₁`
equals `(γ / 2)(t₁ λ(θ₁) + t₂ λ(θ₂) - t₃ λ(θ₃))`. -/
theorem lineIntensityMeasure_triangleTwoSideHittingLines
    {γ : ℝ} (hγ : 0 ≤ γ) (G : Measure ℝ) [IsFiniteMeasure G]
    {v₁ v₂ v₃ : Plane2} {t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (h₁ : v₂ - v₁ = t₁ • dirVec θ₁) (h₂ : v₃ - v₂ = t₂ • dirVec θ₂)
    (h₃ : v₁ - v₃ = t₃ • dirVec θ₃) :
    lineIntensityMeasure γ G (triangleTwoSideHittingLines v₁ v₂ v₃) =
      ENNReal.ofReal (triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃) := by
  let f : ℝ → ℝ := fun θ' ↦
    (t₁ * |Real.sin (θ₁ - θ')| + t₂ * |Real.sin (θ₂ - θ')| - t₃ * |Real.sin (θ₃ - θ')|) / 2
  have hsec (θ' : ℝ) (hθ' : θ' ∈ Ico 0 Real.pi) :
      volume (Prod.mk θ' ⁻¹' triangleTwoSideHittingLines v₁ v₂ v₃) = ENNReal.ofReal (f θ') := by
    rw [show Prod.mk θ' ⁻¹' triangleTwoSideHittingLines v₁ v₂ v₃ =
        (uIcc ⟪v₁, normalVec θ'⟫_ℝ ⟪v₂, normalVec θ'⟫_ℝ ∩
          uIcc ⟪v₂, normalVec θ'⟫_ℝ ⟪v₃, normalVec θ'⟫_ℝ) \
            uIcc ⟪v₃, normalVec θ'⟫_ℝ ⟪v₁, normalVec θ'⟫_ℝ by
        ext d; simp only [triangleTwoSideHittingLines_def, mem_preimage, mem_sdiff, mem_inter_iff,
          mem_segmentHittingLines_iff, hθ', true_and],
      volume_uIcc_inter_sdiff, inner_diff_dirVec h₁, inner_diff_dirVec h₂,
      inner_diff_dirVec h₃, abs_mul, abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂,
      abs_of_nonneg ht₃]
  have hf_nn : ∀ θ', 0 ≤ f θ' := fun θ' ↦ by
    have hle := abs_sin_triangle_le ht₁ ht₂ ht₃ (by rw [← h₁, ← h₂, ← h₃]; abel) θ'
    dsimp [f]; linarith
  have hi (t θ : ℝ) : IntegrableOn (fun θ' ↦ t * |Real.sin (θ - θ')|) (Ico 0 Real.pi) G :=
    (integrableOn_abs_sin_sub G θ).const_mul t
  have hi12 : IntegrableOn
      (fun θ' ↦ t₁ * |Real.sin (θ₁ - θ')| + t₂ * |Real.sin (θ₂ - θ')|) (Ico 0 Real.pi) G :=
    (hi t₁ θ₁).add (hi t₂ θ₂)
  have hint : IntegrableOn f (Ico 0 Real.pi) G := (hi12.sub (hi t₃ θ₃)).div_const 2
  rw [lineIntensityMeasure_def, smul_apply, smul_eq_mul,
    Measure.prod_apply (measurableSet_triangleTwoSideHittingLines v₁ v₂ v₃),
    ← lintegral_indicator measurableSet_Ico, lintegral_indicator measurableSet_Ico,
    setLIntegral_congr_fun measurableSet_Ico hsec,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf_nn),
    ← ENNReal.ofReal_mul hγ, triangleTwoSideHittingMean_def]; congr 1
  simp only [f, div_eq_mul_inv, mul_comm _ (2⁻¹ : ℝ)]
  rw [integral_const_mul, integral_sub hi12 (hi t₃ θ₃), integral_add (hi t₁ θ₁) (hi t₂ θ₂),
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [directionalIntensity_def]; ring

/-- The count of lines of `X(γ, G)` hitting sides `v₁v₂` and `v₂v₃` without `v₃v₁` is Poisson
with mean `triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃`. -/
theorem hasLaw_triangleTwoSideHittingCount
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Measure (ℝ × ℝ)}
    {γ : ℝ} (hγ : 0 ≤ γ) {G : Measure ℝ} [IsFiniteMeasure G]
    (hX : IsStationaryPoissonLineProcess P X γ G) {v₁ v₂ v₃ : Plane2} {t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (h₁ : v₂ - v₁ = t₁ • dirVec θ₁)
    (h₂ : v₃ - v₂ = t₂ • dirVec θ₂) (h₃ : v₁ - v₃ = t₃ • dirVec θ₃) :
    HasLaw (fun ω ↦ ⌊(X ω (triangleTwoSideHittingLines v₁ v₂ v₃)).toNNReal⌋₊)
      (poissonMeasure (triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃).toNNReal) P := by
  have hmean := lineIntensityMeasure_triangleTwoSideHittingLines hγ G ht₁ ht₂ ht₃ h₁ h₂ h₃
  have hlaw := ((isStationaryPoissonLineProcess_iff _ _ _ _).mp hX).hasLaw_natFloor
    (measurableSet_triangleTwoSideHittingLines v₁ v₂ v₃)
    (by rw [hmean]; exact ENNReal.ofReal_lt_top)
  rwa [hmean, ← ENNReal.ofNNReal_toNNReal, ENNReal.toNNReal_coe] at hlaw

/-- Zero-hit probability `exp(-(γ / 2)(t₁ λ(θ₁) + t₂ λ(θ₂) - t₃ λ(θ₃)))` for lines of `X(γ, G)`
hitting sides `v₁v₂` and `v₂v₃` without hitting `v₃v₁`. -/
theorem measureReal_zero_triangleTwoSideHitting
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Measure (ℝ × ℝ)}
    {γ : ℝ} (hγ : 0 ≤ γ) {G : Measure ℝ} [IsFiniteMeasure G]
    (hX : IsStationaryPoissonLineProcess P X γ G) {v₁ v₂ v₃ : Plane2} {t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (h₁ : v₂ - v₁ = t₁ • dirVec θ₁)
    (h₂ : v₃ - v₂ = t₂ • dirVec θ₂) (h₃ : v₁ - v₃ = t₃ • dirVec θ₃) :
    P.real {ω | X ω (triangleTwoSideHittingLines v₁ v₂ v₃) = 0} =
      triangleTwoSideVoidProb γ G t₁ t₂ t₃ θ₁ θ₂ θ₃ := by
  have hfin : lineIntensityMeasure γ G (triangleTwoSideHittingLines v₁ v₂ v₃) < ∞ := by
    rw [lineIntensityMeasure_triangleTwoSideHittingLines hγ G ht₁ ht₂ ht₃ h₁ h₂ h₃]
    exact ENNReal.ofReal_lt_top
  have hset : {ω | X ω (triangleTwoSideHittingLines v₁ v₂ v₃) = 0} =ᵐ[P]
      {ω | ⌊(X ω (triangleTwoSideHittingLines v₁ v₂ v₃)).toNNReal⌋₊ = 0} := by
    filter_upwards [((isStationaryPoissonLineProcess_iff _ _ _ _).mp hX).ae_natCast_natFloor_eq
      (measurableSet_triangleTwoSideHittingLines v₁ v₂ v₃) hfin] with ω hω
    exact ⟨fun h ↦ Nat.cast_eq_zero.mp (hω.trans h),
      fun h ↦ hω.symm.trans (Nat.cast_eq_zero.mpr h)⟩
  have hlaw := hasLaw_triangleTwoSideHittingCount hγ hX ht₁ ht₂ ht₃ h₁ h₂ h₃
  have hpre : P {ω | ⌊(X ω (triangleTwoSideHittingLines v₁ v₂ v₃)).toNNReal⌋₊ = 0} =
      poissonMeasure (triangleTwoSideHittingMean γ G t₁ t₂ t₃ θ₁ θ₂ θ₃).toNNReal {0} := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_singleton 0)]; rfl
  rw [measureReal_def, measure_congr hset, hpre, ← measureReal_def,
    poissonMeasure_real_zero_triangleTwoSideHittingMean hγ G ht₁ ht₂ ht₃
      (by rw [← h₁, ← h₂, ← h₃]; abel)]

end Papers.arxiv_2209_14121
