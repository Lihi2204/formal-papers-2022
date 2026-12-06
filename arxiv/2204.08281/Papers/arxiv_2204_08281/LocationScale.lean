module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitas Ray, Dmitriy Drusvyatskiy, Maryam
   Fazel, Lillian J. Ratliff, "Decision-Dependent Risk Minimization in Geometrically Decaying
   Dynamic Environments", arXiv:2204.08281 (v1), https://arxiv.org/abs/2204.08281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2204_08281.Preliminaries

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Parametric Location-Scale Families and Performative Smoothness

This module formalizes the parametric location-scale distribution family `z = ζ + A x`
(`D(x) = P.map (ζ ↦ ζ + A x)`), its mean vector and covariance operator, mixture dominance and
`‖A‖`-sensitivity in `1`-Wasserstein distance, the parametric gradient formula for performative
risk, the sharp `C^2` smoothness and Hessian-Lipschitz bounds for performative risk, and a
standing-assumption-compliant 1D counterexample refuting the Lipschitz constants printed in Lemma 1
of `arXiv:2204.08281v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.IsLocationScaleFamily`: location-scale family
  `D(x) = P.map (ζ ↦ ζ + A x)` driven by a probability measure `P` with finite second moment and a
  continuous linear sensitivity operator `A : E →L[ℝ] Z`.
- `Papers.arxiv_2204_08281.locationScaleMean`, `Papers.arxiv_2204_08281.locationScaleCov`:
  mean vector `μ = E_{ζ ~ P}[ζ]` and covariance operator `Σ = E_{ζ ~ P}[(ζ - μ)(ζ - μ)ᵀ]`.
- `Papers.arxiv_2204_08281.isMixtureDominant_of_isLocationScaleFamily`,
  `Papers.arxiv_2204_08281.isFiniteFirstMomentProb_of_isLocationScaleFamily`,
  `Papers.arxiv_2204_08281.wasserstein1_locationScale_le`: mixture dominance, finite first moment
  of `D(x)`, and `‖A‖`-Lipschitz continuity in `wasserstein1`.
- `Papers.arxiv_2204_08281.hasGradientAt_performativeRisk_of_isLocationScaleFamily`,
  `Papers.arxiv_2204_08281.gradient_performativeRisk_of_isLocationScaleFamily`:
  `∇ L(x) = E_{z ~ D(x)}[∇_x ℓ(x, z) + A^* ∇_z ℓ(x, z)]`.
- `Papers.arxiv_2204_08281.isSmoothPerformativeRisk_of_isLocationScaleFamily`: sharp parametric
  smoothness `G = β (1 + ‖A‖^2)` and `H = ρ (1 + ‖A‖^2)^(3/2)` of `performativeRisk ℓ D`.
- `Papers.arxiv_2204_08281.exists_counterexample_lemma_parametric`: smooth strongly convex 1D
  location-scale instance satisfying all standing assumptions with `0 < ξ - 2 γ β` that violates
  both constants `G_paper` and `H_paper` printed in Lemma 1.

## Source correspondence

- Section 2 (`prelims.tex:82–85`): `IsLocationScaleFamily`, `locationScaleMean`, `locationScaleCov`,
  `isMixtureDominant_of_isLocationScaleFamily`, `wasserstein1_locationScale_le`.
- Section 2 & Appendix A, Lemma 1 (`prelims.tex:86–90`, `2022aaai_final.tex:202–224`):
  `hasGradientAt_performativeRisk_of_isLocationScaleFamily`,
  `gradient_performativeRisk_of_isLocationScaleFamily`,
  `isSmoothPerformativeRisk_of_isLocationScaleFamily`, `exists_counterexample_lemma_parametric`.

## Formalization Notes

In `arXiv:2204.08281v1`, Lemma 1 (`prelims.tex:86–90`, proved in Appendix A,
`2022aaai_final.tex:202–224`) writes `∇ L(x) = E[Vᵀ ∇_{x,z} ℓ(x, ζ + A x)]` and
`∇² L(x) = E[Vᵀ ∇² ℓ(x, ζ + A x) V]` with the block-diagonal matrix `V = diag(I, A)` of operator
norm `max(1, ‖A‖)`, deducing `G_paper = √(β² max(1, ‖A‖²) (1 + ‖A‖²))` and
`H_paper = √(ρ² max(1, ‖A‖⁴) (1 + ‖A‖²))`. By the chain rule on `(x, z) = (x, ζ + A x)`, the
Jacobian of `x ↦ (x, ζ + A x)` is the tall block operator `J : v ↦ (v, A v)` of operator norm
`‖J‖ ≤ √(1 + ‖A‖²)` rather than `diag(I, A)`, and the third-derivative bound picks up three factors
of `‖J‖` (`‖J‖³ ≤ (1 + ‖A‖²)^(3/2)`). The sharp universal constants `G = β (1 + ‖A‖²)` and
`H = ρ (1 + ‖A‖²)^(3/2)` are proved in `isSmoothPerformativeRisk_of_isLocationScaleFamily`, and
`exists_counterexample_lemma_parametric` exhibits a smooth strongly convex 1D location-scale
problem satisfying all standing assumptions with `0 < ξ - 2 γ β` for which both `G_paper` and
`H_paper` fail.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 1. Parametric location-scale family, mean, covariance, and sensitivity -/

section LocationScaleFamily

/-- Parametric location-scale family `D(x) = P.map (ζ ↦ ζ + A x)` with finite second moment. -/
@[nolint defsWithUnderscore]
def IsLocationScaleFamily {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    (D : E → Measure Z) (P : Measure Z) (A : E →L[ℝ] Z) : Prop :=
  IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P ∧ ∀ x : E, D x = P.map (fun ζ ↦ ζ + A x)

/-- Definitional unfolding of `IsLocationScaleFamily`. -/
theorem isLocationScaleFamily_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    (D : E → Measure Z) (P : Measure Z) (A : E →L[ℝ] Z) :
    IsLocationScaleFamily D P A = (IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P ∧
      ∀ x : E, D x = P.map (fun ζ ↦ ζ + A x)) := by rfl

/-- Equivalence characterization of `IsLocationScaleFamily`. -/
@[simp, grind =]
theorem isLocationScaleFamily_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z} :
    IsLocationScaleFamily D P A ↔ IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P ∧
      ∀ x : E, D x = P.map (fun ζ ↦ ζ + A x) := by rfl

/-- Mean vector `μ = E_{ζ ~ P}[ζ]` of the base noise law `P`. -/
@[nolint defsWithUnderscore]
noncomputable def locationScaleMean {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] (P : Measure Z) : Z := ∫ ζ, ζ ∂P

/-- Definitional unfolding of `locationScaleMean`. -/
theorem locationScaleMean_def {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] (P : Measure Z) : locationScaleMean P = ∫ ζ, ζ ∂P := by rfl

/-- Covariance operator `Σ = E_{ζ ~ P}[(ζ - μ)(ζ - μ)ᵀ] : Z →L[ℝ] Z` of the base noise law `P`. -/
@[nolint defsWithUnderscore]
noncomputable def locationScaleCov {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [MeasurableSpace Z] (P : Measure Z) : Z →L[ℝ] Z :=
  ∫ ζ, (innerSL ℝ (ζ - locationScaleMean P)).smulRight (ζ - locationScaleMean P) ∂P

/-- Definitional unfolding of `locationScaleCov`. -/
theorem locationScaleCov_def {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [MeasurableSpace Z] (P : Measure Z) :
    locationScaleCov P =
      ∫ ζ, (innerSL ℝ (ζ - locationScaleMean P)).smulRight (ζ - locationScaleMean P) ∂P := by rfl

/-- Pointwise action of `locationScaleCov P` when `P` has finite second moment. -/
theorem locationScaleCov_apply {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {P : Measure Z}
    [IsProbabilityMeasure P] (h2 : TauCeti.HasFiniteMoment 2 P) (u : Z) :
    locationScaleCov P u =
      ∫ ζ, ⟪ζ - locationScaleMean P, u⟫_ℝ • (ζ - locationScaleMean P) ∂P := by
  set μ := locationScaleMean P
  let Φ : Z → Z →L[ℝ] Z := fun ζ ↦ (innerSL ℝ (ζ - μ)).smulRight (ζ - μ)
  have hsq_int : Integrable (fun ζ : Z ↦ ‖ζ - μ‖ ^ 2) P :=
    (h2.memLp_id.sub (memLp_const μ)).integrable_norm_pow two_ne_zero
  have hΦ_cont : Continuous Φ := by unfold Φ; fun_prop
  have hΦ_int : Integrable Φ P := hsq_int.mono' hΦ_cont.aestronglyMeasurable (.of_forall fun ζ ↦ by
    dsimp [Φ]; rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq])
  rw [locationScaleCov_def, ContinuousLinearMap.integral_apply hΦ_int u]; rfl

/-- Location-scale families satisfy `IsMixtureDominant` whenever `z ↦ ℓ x z` is convex and
continuous with integrable shifts. -/
theorem isMixtureDominant_of_isLocationScaleFamily {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    (hLS : IsLocationScaleFamily D P A) (hconv : ∀ x ∈ X, ConvexOn ℝ Set.univ (fun z ↦ ℓ x z))
    (hcont : ∀ x ∈ X, Continuous (ℓ x))
    (hint : ∀ x ∈ X, ∀ y : E, Integrable (fun ζ ↦ ℓ x (ζ + A y)) P) :
    IsMixtureDominant X ℓ D := by
  have hmeas_shift : ∀ y : E, AEMeasurable (fun ζ : Z ↦ ζ + A y) P := fun y ↦
    (measurable_id.add_const (A y)).aemeasurable
  have hintD : ∀ x ∈ X, ∀ y ∈ X, Integrable (ℓ x) (D y) := fun x hx y _ ↦ by
    rw [hLS.2.2 y, integrable_map_measure (hcont x hx).aestronglyMeasurable (hmeas_shift y)]
    exact hint x hx y
  rw [isMixtureDominant_iff_linear hintD]
  intro x hx v _ w _ s hs₀ hs₁
  have hmap_int : ∀ y : E, ∫ z, ℓ x z ∂(D y) = ∫ ζ, ℓ x (ζ + A y) ∂P := fun y ↦ by
    rw [hLS.2.2 y, integral_map (hmeas_shift y) (hcont x hx).aestronglyMeasurable]
  rw [hmap_int, hmap_int, hmap_int, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x hx v).const_mul s) ((hint x hx w).const_mul (1 - s))]
  refine integral_mono (hint x hx (s • v + (1 - s) • w))
    (((hint x hx v).const_mul s).add ((hint x hx w).const_mul (1 - s))) fun ζ ↦ ?_
  have hlin : ζ + A (s • v + (1 - s) • w) = s • (ζ + A v) + (1 - s) • (ζ + A w) := by
    rw [map_add, map_smul, map_smul]; module
  rw [hlin]
  simpa only [smul_eq_mul] using (hconv x hx).2 (mem_univ _) (mem_univ _) hs₀.le
    (sub_nonneg.mpr hs₁.le) (add_sub_cancel s 1)

private lemma hasFiniteMoment_one_of_two {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    {P : Measure Z} [IsProbabilityMeasure P]
    (h2 : TauCeti.HasFiniteMoment 2 P) : TauCeti.HasFiniteMoment 1 P :=
  let ⟨z₀, hz₀⟩ := TauCeti.hasFiniteMoment_def.mp h2
  TauCeti.hasFiniteMoment_def.mpr ⟨z₀, hz₀.mono_exponent one_le_two⟩

/-- Every induced law `D x` of a location-scale family satisfies `IsFiniteFirstMomentProb`. -/
theorem isFiniteFirstMomentProb_of_isLocationScaleFamily {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z} (hLS : IsLocationScaleFamily D P A)
    (x : E) : IsFiniteFirstMomentProb (D x) := by
  have _ := hLS.1
  have h1 := hasFiniteMoment_one_of_two hLS.2.1
  have hshift_meas : Measurable (fun ζ : Z ↦ ζ + A x) := measurable_id.add_const (A x)
  have hshift_lip : LipschitzWith 1 (fun ζ : Z ↦ ζ + A x) :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
  rw [isFiniteFirstMomentProb_iff, hLS.2.2 x]
  exact ⟨inferInstance, h1.map (fun _ ↦ measurable_edist_right) hshift_meas hshift_lip⟩

/-- Location-scale families are `‖A‖`-Lipschitz in `wasserstein1`:
`wasserstein1 (D x) (D x') ≤ ‖A‖ * ‖x - x'‖`. -/
theorem wasserstein1_locationScale_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    (hLS : IsLocationScaleFamily D P A) (x x' : E) :
    wasserstein1 (D x) (D x') ≤ ‖A‖ * ‖x - x'‖ := by
  have _ := hLS.1
  let s₁ : Z → Z := fun ζ ↦ ζ + A x
  let s₂ : Z → Z := fun ζ ↦ ζ + A x'
  have hs₁ : Continuous s₁ := continuous_id.add continuous_const
  have hs₂ : Continuous s₂ := continuous_id.add continuous_const
  have hmap := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 1) (TauCeti.isCoupling_graphPlan_id P)
    hs₁.aestronglyMeasurable hs₂.aestronglyMeasurable
  let φ : Z × Z → ℝ≥0∞ := fun q ↦ edist (s₁ q.1) (s₂ q.2)
  have hφ : Continuous φ :=
    continuous_edist.comp ((hs₁.comp continuous_fst).prodMk (hs₂.comp continuous_snd))
  have hobj : eLpNorm φ 1 (TauCeti.graphPlan id P) = ENNReal.ofReal ‖A x - A x'‖ := by
    rw [TauCeti.graphPlan_def]
    have hdiag : Measurable (fun ζ : Z ↦ (ζ, id ζ)) := measurable_id.prodMk measurable_id
    rw [eLpNorm_map_measure hφ.aestronglyMeasurable hdiag.aemeasurable]
    have hconst : φ ∘ (fun ζ : Z ↦ (ζ, id ζ)) = fun _ : Z ↦ ENNReal.ofReal ‖A x - A x'‖ := by
      ext ζ; simp [φ, s₁, s₂, edist_dist, dist_eq_norm]
    rw [hconst, eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero P)]; simp
  rw [show (fun q : Z × Z ↦ edist (s₁ q.1) (s₂ q.2)) = φ from rfl, hobj,
    ← hLS.2.2 x, ← hLS.2.2 x'] at hmap
  have hle : wasserstein1 (D x) (D x') ≤ ‖A x - A x'‖ := by
    rw [wasserstein1_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmap).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  exact hle.trans (by rw [← map_sub]; exact A.le_opNorm (x - x'))

end LocationScaleFamily

/-! ### 2. Parametric gradient and sharp `C^2` smoothness (Lemma 1) -/

section ParametricSmoothness

private noncomputable def inlLp2LS (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : E →L[ℝ] WithLp 2 (E × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E Z).symm.toContinuousLinearMap.comp (.inl ℝ E Z)

private noncomputable def inrLp2LS (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Z →L[ℝ] WithLp 2 (E × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E Z).symm.toContinuousLinearMap.comp (.inr ℝ E Z)

private noncomputable def graphMapLp2LS {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : E →L[ℝ] Z) : E →L[ℝ] WithLp 2 (E × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E Z).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ E).prod A)

private lemma inlLp2LS_apply {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : E) :
    inlLp2LS E Z v = WithLp.toLp 2 (v, (0 : Z)) := rfl

private lemma inrLp2LS_apply {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (w : Z) :
    inrLp2LS E Z w = WithLp.toLp 2 ((0 : E), w) := rfl

private lemma graphMapLp2LS_apply {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : E →L[ℝ] Z) (v : E) :
    graphMapLp2LS A v = WithLp.toLp 2 (v, A v) := rfl

private lemma norm_graphMapLp2LS_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : E →L[ℝ] Z) :
    ‖graphMapLp2LS A‖ ≤ Real.sqrt (1 + ‖A‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (graphMapLp2LS A v)), ← Real.sqrt_sq (norm_nonneg v),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [graphMapLp2LS_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  have hAv : ‖A v‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
  linarith

private lemma graphMapLp2LS_adjoint_apply {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (A : E →L[ℝ] Z) (p : WithLp 2 (E × Z)) :
    (graphMapLp2LS A).adjoint p = p.fst + A.adjoint p.snd := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, graphMapLp2LS_apply, WithLp.prod_inner_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    WithLp.ofLp_fst, WithLp.ofLp_snd]

private lemma withLp2LS_ext {E Z : Type*} {p q : WithLp 2 (E × Z)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

section SharpLemma2

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- Under `StandingAssumptions` and `IsLocationScaleFamily D P A`, `performativeRisk ℓ D` has
gradient `∫ z, (gradX ℓ x z + A.adjoint (gradZ ℓ x z)) ∂(D x)` at every `x : E`. -/
theorem hasGradientAt_performativeRisk_of_isLocationScaleFamily
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) (x₀ : E) :
    HasGradientAt (performativeRisk ℓ D)
      (∫ z, (gradX ℓ x₀ z + A.adjoint (gradZ ℓ x₀ z)) ∂(D x₀)) x₀ := by
  have _ := hLS.1
  let J := graphMapLp2LS A
  let embedZ : Z →L[ℝ] WithLp 2 (E × Z) := inrLp2LS E Z
  have hembed : Continuous embedZ := embedZ.continuous
  have hcont_loss : Continuous (jointLoss ℓ) := hStand.contDiff_jointLoss.continuous
  have hsum_pt : ∀ (x : E) (ζ : Z), embedZ ζ + J x = WithLp.toLp 2 (x, ζ + A x) := fun x ζ ↦
    withLp2LS_ext (by simp [embedZ, inrLp2LS_apply, J, graphMapLp2LS_apply])
      (by simp [embedZ, inrLp2LS_apply, J, graphMapLp2LS_apply])
  have hcx : ∀ x : E, Continuous (ℓ x) := fun x ↦ by
    have hc : Continuous (fun z : Z ↦ jointLoss ℓ (embedZ z + inlLp2LS E Z x)) :=
      hcont_loss.comp (hembed.add continuous_const)
    refine hc.congr fun z ↦ ?_
    have heq : embedZ z + inlLp2LS E Z x = WithLp.toLp 2 (x, z) :=
      withLp2LS_ext (by simp [embedZ, inrLp2LS_apply, inlLp2LS_apply])
        (by simp [embedZ, inrLp2LS_apply, inlLp2LS_apply])
    rw [heq, jointLoss_toLp]
  have hshift : ∀ x : E, AEMeasurable (fun ζ : Z ↦ ζ + A x) P := fun x ↦
    (measurable_id.add_const (A x)).aemeasurable
  let F : E → Z → ℝ := fun x ζ ↦ jointLoss ℓ (embedZ ζ + J x)
  have hPR_eq : performativeRisk ℓ D = fun x ↦ ∫ ζ, F x ζ ∂P := by
    ext x
    rw [performativeRisk_def, hLS.2.2 x, integral_map (hshift x) (hcx x).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ζ ↦ by dsimp [F]; rw [hsum_pt x ζ, jointLoss_toLp])
  rw [hPR_eq, hasGradientAt_iff_hasFDerivAt_innerSL]
  let G : E → Z → E := fun x ζ ↦ J.adjoint (gradient (jointLoss ℓ) (embedZ ζ + J x))
  let F' : E → Z → E →L[ℝ] ℝ := fun x ζ ↦ innerSL ℝ (G x ζ)
  have hF_int : ∀ x : E, Integrable (F x) P := fun x ↦ by
    have hprob := isFiniteFirstMomentProb_of_isLocationScaleFamily hLS x
    have hint_Dx := hStand.integrable_loss x hprob
    rw [hLS.2.2 x, integrable_map_measure (hcx x).aestronglyMeasurable (hshift x)] at hint_Dx
    exact hint_Dx.congr (.of_forall fun ζ ↦ by
      dsimp [F, Function.comp_def]; rw [hsum_pt x ζ, jointLoss_toLp])
  have hgrad_cont : Continuous (gradient (jointLoss ℓ)) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨β, hStand.beta_nonneg⟩) fun p₁ p₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hStand.lip_gradient_jointLoss p₁ p₂).continuous
  have hG_cont : ∀ x : E, Continuous (G x) := fun x ↦
    J.adjoint.continuous.comp (hgrad_cont.comp (hembed.add continuous_const))
  have hG_bound : ∀ (x : E) (ζ : Z), ‖G x ζ‖ ≤ ‖J‖ * L := fun x ζ ↦ by
    calc ‖G x ζ‖ ≤ ‖J.adjoint‖ * ‖gradient (jointLoss ℓ) (embedZ ζ + J x)‖ := J.adjoint.le_opNorm _
      _ = ‖J‖ * ‖gradient (jointLoss ℓ) (embedZ ζ + J x)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖J‖ * L := mul_le_mul_of_nonneg_left
          (norm_gradient_jointLoss_le hStand.L_nonneg hStand.lip_jointLoss _) (norm_nonneg J)
  have hG_int : Integrable (G x₀) P :=
    Integrable.of_bound (hG_cont x₀).aestronglyMeasurable (‖J‖ * L) (.of_forall (hG_bound x₀))
  have hF'_meas : AEStronglyMeasurable (F' x₀) P :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hG_int.aestronglyMeasurable
  have h_diff : ∀ᵐ ζ ∂P, ∀ x ∈ Set.univ, HasFDerivAt (F · ζ) (F' x ζ) x := by
    refine .of_forall fun ζ x _ ↦ ?_
    have hpath : HasFDerivAt (fun y : E ↦ embedZ ζ + J y) J x :=
      (J.hasFDerivAt (x := x)).const_add (embedZ ζ)
    have hcomp := (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hStand.differentiable_jointLoss (embedZ ζ + J x)).hasGradientAt).comp x hpath
    have hfun : (jointLoss ℓ ∘ fun y : E ↦ embedZ ζ + J y) = (F · ζ) := rfl
    have hclm : (innerSL ℝ (gradient (jointLoss ℓ) (embedZ ζ + J x))).comp J = F' x ζ := by
      ext v
      simp only [F', G, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.adjoint_inner_left]
    rwa [hfun, hclm] at hcomp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := F) (F' := F')
    Filter.univ_mem (Eventually.of_forall fun x ↦ (hF_int x).aestronglyMeasurable) (hF_int x₀)
    hF'_meas (.of_forall fun ζ x _ ↦ by rw [innerSL_apply_norm]; exact hG_bound x ζ)
    (integrable_const (‖J‖ * L)) h_diff
  have hcomm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (∫ ζ, G x₀ ζ ∂P) = ∫ ζ, F' x₀ ζ ∂P :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hG_int).symm
  have hV_cont : Continuous (fun z : Z ↦ gradX ℓ x₀ z + A.adjoint (gradZ ℓ x₀ z)) := by
    have hgx : Continuous (gradX ℓ x₀) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨β, hStand.beta_nonneg⟩) fun z₁ z₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hStand.norm_gradX_sub_right x₀ z₁ z₂).continuous
    have hgz : Continuous (gradZ ℓ x₀) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨β, hStand.beta_nonneg⟩) fun z₁ z₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hStand.norm_gradZ_sub_right x₀ z₁ z₂).continuous
    exact hgx.add (A.adjoint.continuous.comp hgz)
  have hmap_eq : ∫ ζ, G x₀ ζ ∂P =
      ∫ z, (gradX ℓ x₀ z + A.adjoint (gradZ ℓ x₀ z)) ∂(D x₀) := by
    rw [hLS.2.2 x₀, integral_map (hshift x₀) hV_cont.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp [G, J]
    rw [hsum_pt x₀ ζ, gradient_jointLoss_eq (hStand.differentiable_jointLoss _),
      graphMapLp2LS_adjoint_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  rwa [← hcomm, hmap_eq] at hderiv

/-- Explicit formula for `gradient (performativeRisk ℓ D) x` under `StandingAssumptions` and
`IsLocationScaleFamily`. -/
theorem gradient_performativeRisk_of_isLocationScaleFamily
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) (x : E) :
    gradient (performativeRisk ℓ D) x =
      ∫ z, (gradX ℓ x z + A.adjoint (gradZ ℓ x z)) ∂(D x) :=
  (hasGradientAt_performativeRisk_of_isLocationScaleFamily hStand hLS x).gradient

/-- Sharp parametric smoothness of performative risk under a location-scale distribution family:
under `StandingAssumptions`, `IsLocationScaleFamily D P A`, `C^2` smoothness of `jointLoss ℓ`, and
`ρ`-Lipschitz joint Hessian `fderiv ℝ (gradient (jointLoss ℓ))` (`0 ≤ ρ`), `performativeRisk ℓ D`
satisfies `IsSmoothPerformativeRisk` with constants `G = β * (1 + ‖A‖ ^ 2)` and
`H = ρ * (1 + ‖A‖ ^ 2) ^ ((3 : ℝ) / 2)`. -/
theorem isSmoothPerformativeRisk_of_isLocationScaleFamily
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ ρ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) (hC2 : ContDiff ℝ 2 (jointLoss ℓ)) (hρ : 0 ≤ ρ)
    (hLipHess : ∀ p₁ p₂ : WithLp 2 (E × Z),
      ‖fderiv ℝ (gradient (jointLoss ℓ)) p₁ - fderiv ℝ (gradient (jointLoss ℓ)) p₂‖ ≤
        ρ * ‖p₁ - p₂‖) :
    IsSmoothPerformativeRisk ℓ D (β * (1 + ‖A‖ ^ 2)) (ρ * (1 + ‖A‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
  have _ := hLS.1
  let J := graphMapLp2LS A
  let embedZ : Z →L[ℝ] WithLp 2 (E × Z) := inrLp2LS E Z
  have hJ_le : ‖J‖ ≤ Real.sqrt (1 + ‖A‖ ^ 2) := norm_graphMapLp2LS_le A
  have hJ_sq : ‖J‖ ^ 2 ≤ 1 + ‖A‖ ^ 2 := by
    calc ‖J‖ ^ 2 ≤ Real.sqrt (1 + ‖A‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg J) hJ_le 2
      _ = 1 + ‖A‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hJ_cube : ‖J‖ ^ 3 ≤ (1 + ‖A‖ ^ 2) ^ ((3 : ℝ) / 2) := by
    have h1 : ‖J‖ ^ 3 ≤ Real.sqrt (1 + ‖A‖ ^ 2) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg J) hJ_le 3
    have h2 : Real.sqrt (1 + ‖A‖ ^ 2) ^ 3 = (1 + ‖A‖ ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num
    exact h1.trans_eq h2
  have hgrad_c1 : ContDiff ℝ 1 (gradient (jointLoss ℓ)) := by
    have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ (jointLoss ℓ)) :=
      (contDiff_succ_iff_fderiv.mp hC2).2.2
    exact (InnerProductSpace.toDual ℝ (WithLp 2 (E × Z))).symm.contDiff.comp hfderiv_c1
  have hgrad_diff : Differentiable ℝ (gradient (jointLoss ℓ)) :=
    hgrad_c1.differentiable one_ne_zero
  let G : E → Z → E := fun x ζ ↦ J.adjoint (gradient (jointLoss ℓ) (embedZ ζ + J x))
  have hsum_pt : ∀ (x : E) (ζ : Z), embedZ ζ + J x = WithLp.toLp 2 (x, ζ + A x) := fun x ζ ↦
    withLp2LS_ext (by simp [embedZ, inrLp2LS_apply, J, graphMapLp2LS_apply])
      (by simp [embedZ, inrLp2LS_apply, J, graphMapLp2LS_apply])
  have hshift : ∀ x : E, AEMeasurable (fun ζ : Z ↦ ζ + A x) P := fun x ↦
    (measurable_id.add_const (A x)).aemeasurable
  have hG_cont : ∀ x : E, Continuous (G x) := fun x ↦
    J.adjoint.continuous.comp (hgrad_c1.continuous.comp (embedZ.continuous.add continuous_const))
  have hG_bound : ∀ (x : E) (ζ : Z), ‖G x ζ‖ ≤ ‖J‖ * L := fun x ζ ↦ by
    calc ‖G x ζ‖ ≤ ‖J.adjoint‖ * ‖gradient (jointLoss ℓ) (embedZ ζ + J x)‖ := J.adjoint.le_opNorm _
      _ = ‖J‖ * ‖gradient (jointLoss ℓ) (embedZ ζ + J x)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖J‖ * L := mul_le_mul_of_nonneg_left
          (norm_gradient_jointLoss_le hStand.L_nonneg hStand.lip_jointLoss _) (norm_nonneg J)
  have hG_int : ∀ x : E, Integrable (G x) P := fun x ↦
    Integrable.of_bound (hG_cont x).aestronglyMeasurable (‖J‖ * L) (.of_forall (hG_bound x))
  have hgradPR_eq : ∀ x : E, gradient (performativeRisk ℓ D) x = ∫ ζ, G x ζ ∂P := fun x ↦ by
    have hV_cont : Continuous (fun z : Z ↦ gradX ℓ x z + A.adjoint (gradZ ℓ x z)) := by
      have hgx : Continuous (gradX ℓ x) :=
        (LipschitzWith.of_dist_le_mul (K := ⟨β, hStand.beta_nonneg⟩) fun z₁ z₂ ↦ by
          rw [dist_eq_norm, dist_eq_norm]; exact hStand.norm_gradX_sub_right x z₁ z₂).continuous
      have hgz : Continuous (gradZ ℓ x) :=
        (LipschitzWith.of_dist_le_mul (K := ⟨β, hStand.beta_nonneg⟩) fun z₁ z₂ ↦ by
          rw [dist_eq_norm, dist_eq_norm]; exact hStand.norm_gradZ_sub_right x z₁ z₂).continuous
      exact hgx.add (A.adjoint.continuous.comp hgz)
    rw [gradient_performativeRisk_of_isLocationScaleFamily hStand hLS x, hLS.2.2 x,
      integral_map (hshift x) hV_cont.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp [G, J]
    rw [hsum_pt x ζ, gradient_jointLoss_eq (hStand.differentiable_jointLoss _),
      graphMapLp2LS_adjoint_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  have hG_lip_pt : ∀ (x y : E) (ζ : Z), ‖G x ζ - G y ζ‖ ≤ β * ‖J‖ ^ 2 * ‖x - y‖ := fun x y ζ ↦ by
    dsimp [G]
    rw [← map_sub]
    calc ‖J.adjoint (gradient (jointLoss ℓ) (embedZ ζ + J x) -
            gradient (jointLoss ℓ) (embedZ ζ + J y))‖
        ≤ ‖J.adjoint‖ * ‖gradient (jointLoss ℓ) (embedZ ζ + J x) -
            gradient (jointLoss ℓ) (embedZ ζ + J y)‖ := J.adjoint.le_opNorm _
      _ = ‖J‖ * ‖gradient (jointLoss ℓ) (embedZ ζ + J x) -
            gradient (jointLoss ℓ) (embedZ ζ + J y)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖J‖ * (β * ‖(embedZ ζ + J x) - (embedZ ζ + J y)‖) :=
          mul_le_mul_of_nonneg_left (hStand.lip_gradient_jointLoss _ _) (norm_nonneg J)
      _ = ‖J‖ * (β * ‖J (x - y)‖) := by rw [add_sub_add_left_eq_sub, ← map_sub]
      _ ≤ ‖J‖ * (β * (‖J‖ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (J.le_opNorm _) hStand.beta_nonneg)
            (norm_nonneg J)
      _ = β * ‖J‖ ^ 2 * ‖x - y‖ := by ring
  have hGrad_lip : ∀ x y : E,
      ‖gradient (performativeRisk ℓ D) x - gradient (performativeRisk ℓ D) y‖ ≤
        β * (1 + ‖A‖ ^ 2) * ‖x - y‖ := fun x y ↦ by
    rw [hgradPR_eq x, hgradPR_eq y, ← integral_sub (hG_int x) (hG_int y)]
    calc ‖∫ ζ, (G x ζ - G y ζ) ∂P‖ ≤ ∫ ζ, ‖G x ζ - G y ζ‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ζ, β * ‖J‖ ^ 2 * ‖x - y‖ ∂P :=
          integral_mono ((hG_int x).sub (hG_int y)).norm (integrable_const _) (hG_lip_pt x y)
      _ = β * ‖J‖ ^ 2 * ‖x - y‖ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ β * (1 + ‖A‖ ^ 2) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJ_sq hStand.beta_nonneg) (norm_nonneg _)
  let Jstar : WithLp 2 (E × Z) →L[ℝ] E := ContinuousLinearMap.adjoint J
  have hJstar_norm : ‖Jstar‖ = ‖J‖ := LinearIsometryEquiv.norm_map _ J
  let G' : E → Z → E →L[ℝ] E := fun x ζ ↦
    Jstar.comp ((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x)).comp J)
  have hhess_norm : ∀ p : WithLp 2 (E × Z), ‖fderiv ℝ (gradient (jointLoss ℓ)) p‖ ≤ β := fun p ↦
    (hgrad_diff p).hasFDerivAt.le_of_lip' hStand.beta_nonneg
      (.of_forall fun q ↦ hStand.lip_gradient_jointLoss q p)
  have hG'_bound : ∀ (x : E) (ζ : Z), ‖G' x ζ‖ ≤ β * ‖J‖ ^ 2 := fun x ζ ↦ by
    dsimp [G']
    have h1 := ContinuousLinearMap.opNorm_comp_le Jstar
      ((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x)).comp J)
    have h2 := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x)) J
    calc ‖Jstar.comp ((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x)).comp J)‖
        ≤ ‖J‖ * (‖fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x)‖ * ‖J‖) := by
          rw [hJstar_norm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg J))
      _ ≤ ‖J‖ * (β * ‖J‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hhess_norm _) (norm_nonneg J)) (norm_nonneg J)
      _ = β * ‖J‖ ^ 2 := by ring
  have hG'_cont : ∀ x : E, Continuous (G' x) := fun x ↦ by
    let K : ℝ≥0 := ⟨ρ * ‖embedZ‖ * ‖J‖ ^ 2, by positivity⟩
    have hK : (K : ℝ) = ρ * ‖embedZ‖ * ‖J‖ ^ 2 := rfl
    refine (LipschitzWith.of_dist_le_mul (K := K) fun ζ₁ ζ₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : G' x ζ₁ - G' x ζ₂ = Jstar.comp
        (((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ₁ + J x)) -
          (fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ₂ + J x))).comp J) := by
      ext v; simp [G']
    rw [hsub]
    have h1 := ContinuousLinearMap.opNorm_comp_le Jstar
      (((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ₁ + J x)) -
        (fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ₂ + J x))).comp J)
    have h2 := ContinuousLinearMap.opNorm_comp_le
      ((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ₁ + J x)) -
        (fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ₂ + J x))) J
    calc _ ≤ ‖J‖ * (‖fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ₁ + J x) -
              fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ₂ + J x)‖ * ‖J‖) := by
            rw [hJstar_norm] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg J))
      _ ≤ ‖J‖ * ((ρ * ‖(embedZ ζ₁ + J x) - (embedZ ζ₂ + J x)‖) * ‖J‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hLipHess _ _) (norm_nonneg J)) (norm_nonneg J)
      _ = ‖J‖ * ((ρ * ‖embedZ (ζ₁ - ζ₂)‖) * ‖J‖) := by rw [add_sub_add_right_eq_sub, ← map_sub]
      _ ≤ ‖J‖ * ((ρ * (‖embedZ‖ * ‖ζ₁ - ζ₂‖)) * ‖J‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (embedZ.le_opNorm _) hρ) (norm_nonneg J))
            (norm_nonneg J)
      _ = (K : ℝ) * ‖ζ₁ - ζ₂‖ := by rw [hK]; ring
  have hG'_int : ∀ x : E, Integrable (G' x) P := fun x ↦
    Integrable.of_bound (hG'_cont x).aestronglyMeasurable (β * ‖J‖ ^ 2) (.of_forall (hG'_bound x))
  have hHasFDeriv_grad : ∀ x₀ : E,
      HasFDerivAt (gradient (performativeRisk ℓ D)) (∫ ζ, G' x₀ ζ ∂P) x₀ := fun x₀ ↦ by
    have hfun_eq : gradient (performativeRisk ℓ D) = fun x ↦ ∫ ζ, G x ζ ∂P := funext hgradPR_eq
    rw [hfun_eq]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := G) (F' := G')
      Filter.univ_mem (Eventually.of_forall fun x ↦ (hG_int x).aestronglyMeasurable) (hG_int x₀)
      (hG'_int x₀).aestronglyMeasurable (.of_forall fun ζ x _ ↦ hG'_bound x ζ)
      (integrable_const (β * ‖J‖ ^ 2)) (.of_forall fun ζ x _ ↦ ?_)
    have hpath : HasFDerivAt (fun y : E ↦ embedZ ζ + J y) J x :=
      (J.hasFDerivAt (x := x)).const_add (embedZ ζ)
    have hinner := (hgrad_diff (embedZ ζ + J x)).hasFDerivAt.comp x hpath
    exact Jstar.hasFDerivAt.comp x hinner
  have hfderiv_grad_eq : ∀ x : E, fderiv ℝ (gradient (performativeRisk ℓ D)) x = ∫ ζ, G' x ζ ∂P :=
    fun x ↦ (hHasFDeriv_grad x).fderiv
  have hG'_lip_pt : ∀ (x y : E) (ζ : Z), ‖G' x ζ - G' y ζ‖ ≤ ρ * ‖J‖ ^ 3 * ‖x - y‖ :=
    fun x y ζ ↦ by
      have hsub : G' x ζ - G' y ζ = Jstar.comp
          (((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x)) -
            (fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J y))).comp J) := by
        ext v; simp [G']
      rw [hsub]
      have h1 := ContinuousLinearMap.opNorm_comp_le Jstar
        (((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x)) -
          (fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J y))).comp J)
      have h2 := ContinuousLinearMap.opNorm_comp_le
        ((fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x)) -
          (fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J y))) J
      calc _ ≤ ‖J‖ * (‖fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J x) -
                fderiv ℝ (gradient (jointLoss ℓ)) (embedZ ζ + J y)‖ * ‖J‖) := by
              rw [hJstar_norm] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg J))
        _ ≤ ‖J‖ * ((ρ * ‖(embedZ ζ + J x) - (embedZ ζ + J y)‖) * ‖J‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hLipHess _ _) (norm_nonneg J)) (norm_nonneg J)
        _ = ‖J‖ * ((ρ * ‖J (x - y)‖) * ‖J‖) := by rw [add_sub_add_left_eq_sub, ← map_sub]
        _ ≤ ‖J‖ * ((ρ * (‖J‖ * ‖x - y‖)) * ‖J‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (J.le_opNorm _) hρ) (norm_nonneg J))
              (norm_nonneg J)
        _ = ρ * ‖J‖ ^ 3 * ‖x - y‖ := by ring
  have hHess_lip : ∀ x y : E,
      ‖fderiv ℝ (gradient (performativeRisk ℓ D)) x -
        fderiv ℝ (gradient (performativeRisk ℓ D)) y‖ ≤
          ρ * (1 + ‖A‖ ^ 2) ^ ((3 : ℝ) / 2) * ‖x - y‖ := fun x y ↦ by
    rw [hfderiv_grad_eq x, hfderiv_grad_eq y, ← integral_sub (hG'_int x) (hG'_int y)]
    calc ‖∫ ζ, (G' x ζ - G' y ζ) ∂P‖ ≤ ∫ ζ, ‖G' x ζ - G' y ζ‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ζ, ρ * ‖J‖ ^ 3 * ‖x - y‖ ∂P :=
          integral_mono ((hG'_int x).sub (hG'_int y)).norm (integrable_const _) (hG'_lip_pt x y)
      _ = ρ * ‖J‖ ^ 3 * ‖x - y‖ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ρ * (1 + ‖A‖ ^ 2) ^ ((3 : ℝ) / 2) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_cube hρ) (norm_nonneg _)
  have hPR_diff : Differentiable ℝ (performativeRisk ℓ D) := fun x ↦
    (hasGradientAt_performativeRisk_of_isLocationScaleFamily hStand hLS x).differentiableAt
  have hgrad_diff_PR : Differentiable ℝ (gradient (performativeRisk ℓ D)) := fun x ↦
    (hHasFDeriv_grad x).differentiableAt
  have hfderiv_grad_cont : Continuous (fderiv ℝ (gradient (performativeRisk ℓ D))) :=
    (LipschitzWith.of_dist_le_mul
      (K := ⟨ρ * (1 + ‖A‖ ^ 2) ^ ((3 : ℝ) / 2), by positivity⟩) fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hHess_lip x y).continuous
  have hgrad_c1_PR : ContDiff ℝ 1 (gradient (performativeRisk ℓ D)) :=
    contDiff_one_iff_fderiv.mpr ⟨hgrad_diff_PR, hfderiv_grad_cont⟩
  have hfderiv_PR_c1 : ContDiff ℝ 1 (fderiv ℝ (performativeRisk ℓ D)) := by
    rw [← toDual_comp_gradient]
    exact (InnerProductSpace.toDual ℝ E).contDiff.comp hgrad_c1_PR
  have hPR_c2 : ContDiff ℝ 2 (performativeRisk ℓ D) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    exact ⟨hPR_diff, by simp, hfderiv_PR_c1⟩
  rw [isSmoothPerformativeRisk_iff]
  exact ⟨hPR_c2, mul_nonneg hStand.beta_nonneg (by positivity), by positivity, hGrad_lip,
    hHess_lip⟩

end SharpLemma2

/-! ### 3. Standing-assumption-compliant counterexample to the printed constants -/

section Counterexample

private noncomputable def cePsi (t : ℝ) : ℝ := Real.log (Real.cosh t)

private lemma contDiff_cePsi (n : WithTop ℕ∞) : ContDiff ℝ n cePsi :=
  Real.contDiff_cosh.log fun t ↦ (Real.cosh_pos t).ne'

private lemma hasDerivAt_cePsi (t : ℝ) : HasDerivAt cePsi (Real.tanh t) t := by
  have hlog : HasDerivAt cePsi (Real.sinh t / Real.cosh t) t :=
    (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at hlog

private lemma abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
    div_le_one (Real.cosh_pos t)]
  have hsq : Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  simpa [Real.sqrt_sq_eq_abs, abs_of_pos (Real.cosh_pos t)] using Real.sqrt_le_sqrt hsq

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have heq : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
  linear_combination -(Real.cosh_sq_sub_sinh_sq t) / Real.cosh t ^ 2

private lemma sech_sq_le_one (t : ℝ) : 1 / Real.cosh t ^ 2 ≤ 1 :=
  div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh t]) (by positivity)

private lemma tanh_sq_add_sech_sq (t : ℝ) : Real.tanh t ^ 2 + 1 / Real.cosh t ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, ← add_div,
    div_eq_iff (pow_ne_zero 2 (Real.cosh_pos t).ne')]
  linarith [Real.cosh_sq_sub_sinh_sq t]

private lemma hasDerivAt_sech_sq (t : ℝ) :
    HasDerivAt (fun s ↦ 1 / Real.cosh s ^ 2) (-2 * Real.tanh t / Real.cosh t ^ 2) t := by
  have hpow : HasDerivAt (fun s ↦ Real.cosh s ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
    have hm := (Real.hasDerivAt_cosh t).mul (Real.hasDerivAt_cosh t)
    have hfun : Real.cosh * Real.cosh = fun s ↦ Real.cosh s ^ 2 := by ext s; simp [sq]
    rw [hfun] at hm
    exact hm.congr_deriv (by ring)
  convert (hasDerivAt_const t (1 : ℝ)).div hpow (pow_ne_zero 2 (Real.cosh_pos t).ne') using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']
  ring

private lemma abs_deriv_sech_sq_le (t : ℝ) :
    |-2 * Real.tanh t / Real.cosh t ^ 2| ≤ (77 : ℝ) / 100 := by
  have hsq : (-2 * Real.tanh t / Real.cosh t ^ 2) ^ 2 ≤ ((77 : ℝ) / 100) ^ 2 := by
    set u := Real.tanh t ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu1 : u ≤ 1 := by
      have h1 := abs_tanh_le_one t
      have h2 : |Real.tanh t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, one_pow] at h2
    have hsech : 1 / Real.cosh t ^ 2 = 1 - u := by linarith [tanh_sq_add_sech_sq t]
    have hlhs : (-2 * Real.tanh t / Real.cosh t ^ 2) ^ 2 = 4 * u * (1 - u) ^ 2 := by
      have hrewrite : -2 * Real.tanh t / Real.cosh t ^ 2 =
          (-2 * Real.tanh t) * (1 / Real.cosh t ^ 2) := by ring
      rw [hrewrite, mul_pow, hsech]
      dsimp [u]
      ring
    rw [hlhs]
    have h16_27 : 4 * u * (1 - u) ^ 2 ≤ (16 : ℝ) / 27 := by
      have hfac : (16 : ℝ) / 27 - 4 * u * (1 - u) ^ 2 =
          (4 / 27) * (3 * u - 1) ^ 2 * (4 - 3 * u) := by ring
      have hpos : 0 ≤ (4 / 27) * (3 * u - 1) ^ 2 * (4 - 3 * u) :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith)
      linarith
    linarith
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt

private lemma abs_cePsi_sub_le (t₁ t₂ : ℝ) : |cePsi t₁ - cePsi t₂| ≤ |t₁ - t₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_cePsi t).hasDerivWithinAt)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_tanh_le_one t)
    (mem_univ t₂) (mem_univ t₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_tanh_sub_le (t₁ t₂ : ℝ) : |Real.tanh t₁ - Real.tanh t₂| ≤ |t₁ - t₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_tanh t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact sech_sq_le_one t)
    (mem_univ t₂) (mem_univ t₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_sech_sq_sub_le (t₁ t₂ : ℝ) :
    |1 / Real.cosh t₁ ^ 2 - 1 / Real.cosh t₂ ^ 2| ≤ ((77 : ℝ) / 100) * |t₁ - t₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_sech_sq t).hasDerivWithinAt)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_deriv_sech_sq_le t)
    (mem_univ t₂) (mem_univ t₁)
  simpa only [Real.norm_eq_abs] using h

private lemma cosh_le_100_div_99_of_abs_le {t : ℝ} (ht : |t| ≤ (1 : ℝ) / 100) :
    Real.cosh t ≤ (100 : ℝ) / 99 := by
  have habs := abs_le.mp ht
  have hexp1 : Real.exp t ≤ (100 : ℝ) / 99 := by
    have h1 : 1 - t ≤ Real.exp (-t) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
    have hpos : (99 : ℝ) / 100 ≤ 1 - t := by linarith
    rw [show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]]
    have hle := inv_anti₀ (by positivity : (0 : ℝ) < 99 / 100) (hpos.trans h1)
    norm_num at hle
    exact hle
  have hexp2 : Real.exp (-t) ≤ (100 : ℝ) / 99 := by
    have h1 : 1 + t ≤ Real.exp t := by simpa [add_comm] using Real.add_one_le_exp t
    have hpos : (99 : ℝ) / 100 ≤ 1 + t := by linarith
    rw [Real.exp_neg]
    have hle := inv_anti₀ (by positivity : (0 : ℝ) < 99 / 100) (hpos.trans h1)
    norm_num at hle
    exact hle
  rw [Real.cosh_eq]
  linarith

private noncomputable def ceLoss (x z : ℝ) : ℝ :=
  (8500 : ℝ) * cePsi (x / 100) + cePsi (x + (1 / 5 : ℝ) * z)

private noncomputable def ceW : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (1 / 5 : ℝ))
private noncomputable def ceE1 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))

private lemma norm_ceW_sq : ‖ceW‖ ^ 2 = (26 : ℝ) / 25 := by
  rw [ceW, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  norm_num

private lemma norm_ceE1 : ‖ceE1‖ = 1 := by
  rw [ceE1, WithLp.norm_toLp_fst]; norm_num

private lemma jointLoss_ceLoss_eq (p : WithLp 2 (ℝ × ℝ)) :
    jointLoss ceLoss p = (8500 : ℝ) * cePsi (⟪ceE1, p⟫_ℝ / 100) + cePsi ⟪ceW, p⟫_ℝ := by
  have h1 : ⟪ceE1, p⟫_ℝ = p.fst := by
    simp [ceE1, WithLp.prod_inner_apply]
  have h2 : ⟪ceW, p⟫_ℝ = p.fst + (1 / 5 : ℝ) * p.snd := by
    simp [ceW, WithLp.prod_inner_apply, mul_comm]
  rw [jointLoss_def, h1, h2]; rfl

private lemma hasGradientAt_jointLoss_ceLoss (p : WithLp 2 (ℝ × ℝ)) :
    HasGradientAt (jointLoss ceLoss)
      (((85 : ℝ) * Real.tanh (⟪ceE1, p⟫_ℝ / 100)) • ceE1 + Real.tanh ⟪ceW, p⟫_ℝ • ceW) p := by
  have heq : jointLoss ceLoss =
      fun q ↦ (8500 : ℝ) * cePsi (⟪ceE1, q⟫_ℝ / 100) + cePsi ⟪ceW, q⟫_ℝ :=
    funext jointLoss_ceLoss_eq
  rw [heq, hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1_lin : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ ⟪ceE1, q⟫_ℝ / 100)
      ((1 / 100 : ℝ) • innerSL ℝ ceE1) p := by
    have hd := ((1 / 100 : ℝ) • innerSL ℝ ceE1).hasFDerivAt (x := p)
    refine hd.congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
    simp [smul_apply, div_eq_inv_mul]
  have h1_psi := (hasDerivAt_cePsi (⟪ceE1, p⟫_ℝ / 100)).comp_hasFDerivAt p h1_lin
  have h1 := h1_psi.const_mul (8500 : ℝ)
  have h2 := (hasDerivAt_cePsi ⟪ceW, p⟫_ℝ).comp_hasFDerivAt p
    ((innerSL ℝ ceW).hasFDerivAt (x := p))
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_add_left, real_inner_smul_left, smul_eq_mul]
  ring

private lemma gradient_jointLoss_ceLoss (p : WithLp 2 (ℝ × ℝ)) :
    gradient (jointLoss ceLoss) p =
      ((85 : ℝ) * Real.tanh (⟪ceE1, p⟫_ℝ / 100)) • ceE1 + Real.tanh ⟪ceW, p⟫_ℝ • ceW :=
  (hasGradientAt_jointLoss_ceLoss p).gradient

private lemma hasFDerivAt_gradient_ceLoss (p : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt (gradient (jointLoss ceLoss))
      ((((17 / 20 : ℝ) * (1 / Real.cosh (⟪ceE1, p⟫_ℝ / 100) ^ 2)) •
          (innerSL ℝ ceE1).smulRight ceE1) +
        ((1 / Real.cosh ⟪ceW, p⟫_ℝ ^ 2) • (innerSL ℝ ceW).smulRight ceW)) p := by
  have heq : gradient (jointLoss ceLoss) =
      fun q ↦ ((85 : ℝ) * Real.tanh (⟪ceE1, q⟫_ℝ / 100)) • ceE1 + Real.tanh ⟪ceW, q⟫_ℝ • ceW :=
    funext gradient_jointLoss_ceLoss
  rw [heq]
  have h1_lin : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ ⟪ceE1, q⟫_ℝ / 100)
      ((1 / 100 : ℝ) • innerSL ℝ ceE1) p := by
    have hd := ((1 / 100 : ℝ) • innerSL ℝ ceE1).hasFDerivAt (x := p)
    refine hd.congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
    simp [smul_apply, div_eq_inv_mul]
  have h1_sc := ((hasDerivAt_tanh (⟪ceE1, p⟫_ℝ / 100)).comp_hasFDerivAt p h1_lin).const_mul 85
  have h2_sc := (hasDerivAt_tanh ⟪ceW, p⟫_ℝ).comp_hasFDerivAt p
    ((innerSL ℝ ceW).hasFDerivAt (x := p))
  refine ((h1_sc.smul_const ceE1).add (h2_sc.smul_const ceW)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  congr 2; ring

/-- Standing-assumption-compliant counterexample to the block-diagonal smoothness constants
`G_paper` and `H_paper`: on `E = Z = ℝ`, with decision set `X = [-1, 1]` (`r = R = 1`), base law
`P = Measure.dirac 0`, sensitivity `A = (1 / 5) • id`, and smooth strongly convex loss
`ℓ(x, z) = 8500 log(cosh(x / 100)) + log(cosh(x + z / 5))`, all hypotheses of `IsDecisionSet`,
`StandingAssumptions` (with `0 < ξ - 2 * γ * β`), `IsMixtureDominant`, `IsLocationScaleFamily`,
`ContDiff ℝ 2 (jointLoss ℓ)`, and `ρ`-Lipschitz joint Hessian hold, yet both constants `G_paper`
and `H_paper` are violated by `performativeRisk ℓ D`. -/
theorem exists_counterexample_lemma_parametric :
    ∃ (X : Set ℝ) (r R : ℝ) (ℓ : ℝ → ℝ → ℝ) (D : ℝ → Measure ℝ) (P : Measure ℝ)
      (A : ℝ →L[ℝ] ℝ) (L β ξ γ ρ : ℝ),
      IsDecisionSet X r R ∧
      StandingAssumptions X ℓ D L β ξ γ ∧
      0 < ξ - 2 * γ * β ∧
      IsMixtureDominant X ℓ D ∧
      IsLocationScaleFamily D P A ∧
      ContDiff ℝ 2 (jointLoss ℓ) ∧
      0 ≤ ρ ∧
      (∀ p₁ p₂ : WithLp 2 (ℝ × ℝ),
        ‖fderiv ℝ (gradient (jointLoss ℓ)) p₁ - fderiv ℝ (gradient (jointLoss ℓ)) p₂‖ ≤
          ρ * ‖p₁ - p₂‖) ∧
      ¬ IsSmoothPerformativeRisk ℓ D
          (Real.sqrt (β ^ 2 * max 1 (‖A‖ ^ 2) * (1 + ‖A‖ ^ 2)))
          (Real.sqrt (ρ ^ 2 * max 1 (‖A‖ ^ 4) * (1 + ‖A‖ ^ 2))) ∧
      (∃ x y : ℝ, x ≠ y ∧
        Real.sqrt (β ^ 2 * max 1 (‖A‖ ^ 2) * (1 + ‖A‖ ^ 2)) * ‖x - y‖ <
          ‖gradient (performativeRisk ℓ D) x - gradient (performativeRisk ℓ D) y‖) ∧
      (∃ x y : ℝ, x ≠ y ∧
        Real.sqrt (ρ ^ 2 * max 1 (‖A‖ ^ 4) * (1 + ‖A‖ ^ 2)) * ‖x - y‖ <
          ‖fderiv ℝ (gradient (performativeRisk ℓ D)) x -
            fderiv ℝ (gradient (performativeRisk ℓ D)) y‖) := by
  let X : Set ℝ := Metric.closedBall 0 1
  let P : Measure ℝ := Measure.dirac 0
  let A : ℝ →L[ℝ] ℝ := (1 / 5 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let D : ℝ → Measure ℝ := fun x ↦ P.map (fun ζ ↦ ζ + A x)
  have hX : IsDecisionSet X 1 1 := by
    rw [isDecisionSet_iff]
    exact ⟨Metric.isClosed_closedBall, convex_closedBall 0 1, one_pos, one_pos, Subset.rfl,
      Subset.rfl⟩
  have hLS : IsLocationScaleFamily D P A :=
    ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 0, fun _ ↦ rfl⟩
  have hAnorm : ‖A‖ = 1 / 5 := by
    rw [norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs]; norm_num
  have hceW_norm : ‖ceW‖ = Real.sqrt (26 / 25) := by
    rw [← Real.sqrt_sq (norm_nonneg ceW), norm_ceW_sq]
  have hceW_le : ‖ceW‖ ≤ (51 : ℝ) / 50 := by
    rw [hceW_norm, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 51 / 50)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hC2 : ContDiff ℝ 2 (jointLoss ceLoss) := by
    have heq : jointLoss ceLoss =
        fun q ↦ (8500 : ℝ) * cePsi (⟪ceE1, q⟫_ℝ / 100) + cePsi ⟪ceW, q⟫_ℝ :=
      funext jointLoss_ceLoss_eq
    rw [heq]
    have hc1 : ContDiff ℝ 2 (fun q : WithLp 2 (ℝ × ℝ) ↦ ⟪ceE1, q⟫_ℝ / 100) :=
      ((innerSL ℝ ceE1).contDiff).div_const 100
    have hc2 : ContDiff ℝ 2 (fun q : WithLp 2 (ℝ × ℝ) ↦ ⟪ceW, q⟫_ℝ) :=
      (innerSL ℝ ceW).contDiff
    exact (contDiff_const.mul ((contDiff_cePsi 2).comp hc1)).add ((contDiff_cePsi 2).comp hc2)
  have hLipL : ∀ p₁ p₂ : WithLp 2 (ℝ × ℝ), |jointLoss ceLoss p₁ - jointLoss ceLoss p₂| ≤
      90 * ‖p₁ - p₂‖ := fun p₁ p₂ ↦ by
    rw [jointLoss_ceLoss_eq, jointLoss_ceLoss_eq]
    have hd1 : |cePsi (⟪ceE1, p₁⟫_ℝ / 100) - cePsi (⟪ceE1, p₂⟫_ℝ / 100)| ≤
        (1 / 100 : ℝ) * ‖p₁ - p₂‖ := by
      refine (abs_cePsi_sub_le _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 100), ← inner_sub_right]
      calc |⟪ceE1, p₁ - p₂⟫_ℝ| / 100 ≤ (‖ceE1‖ * ‖p₁ - p₂‖) / 100 :=
            div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)
        _ = (1 / 100 : ℝ) * ‖p₁ - p₂‖ := by rw [norm_ceE1]; ring
    have hd2 : |cePsi ⟪ceW, p₁⟫_ℝ - cePsi ⟪ceW, p₂⟫_ℝ| ≤ (51 / 50 : ℝ) * ‖p₁ - p₂‖ := by
      refine (abs_cePsi_sub_le _ _).trans ?_
      rw [← inner_sub_right]
      calc |⟪ceW, p₁ - p₂⟫_ℝ| ≤ ‖ceW‖ * ‖p₁ - p₂‖ := abs_real_inner_le_norm _ _
        _ ≤ (51 / 50 : ℝ) * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right hceW_le (norm_nonneg _)
    have htri : |(8500 * cePsi (⟪ceE1, p₁⟫_ℝ / 100) + cePsi ⟪ceW, p₁⟫_ℝ) -
          (8500 * cePsi (⟪ceE1, p₂⟫_ℝ / 100) + cePsi ⟪ceW, p₂⟫_ℝ)| ≤
        8500 * |cePsi (⟪ceE1, p₁⟫_ℝ / 100) - cePsi (⟪ceE1, p₂⟫_ℝ / 100)| +
          |cePsi ⟪ceW, p₁⟫_ℝ - cePsi ⟪ceW, p₂⟫_ℝ| := by
      calc _ = |8500 * (cePsi (⟪ceE1, p₁⟫_ℝ / 100) - cePsi (⟪ceE1, p₂⟫_ℝ / 100)) +
              (cePsi ⟪ceW, p₁⟫_ℝ - cePsi ⟪ceW, p₂⟫_ℝ)| := by ring_nf
        _ ≤ |8500 * (cePsi (⟪ceE1, p₁⟫_ℝ / 100) - cePsi (⟪ceE1, p₂⟫_ℝ / 100))| +
              |cePsi ⟪ceW, p₁⟫_ℝ - cePsi ⟪ceW, p₂⟫_ℝ| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8500)]
    have hn : 0 ≤ ‖p₁ - p₂‖ := norm_nonneg _
    linarith
  have hLipBeta : ∀ p₁ p₂ : WithLp 2 (ℝ × ℝ),
      ‖gradient (jointLoss ceLoss) p₁ - gradient (jointLoss ceLoss) p₂‖ ≤
        (189 / 100 : ℝ) * ‖p₁ - p₂‖ := fun p₁ p₂ ↦ by
    rw [gradient_jointLoss_ceLoss, gradient_jointLoss_ceLoss, add_sub_add_comm, ← sub_smul,
      ← sub_smul]
    have hb1 : ‖(85 * Real.tanh (⟪ceE1, p₁⟫_ℝ / 100) -
          85 * Real.tanh (⟪ceE1, p₂⟫_ℝ / 100)) • ceE1‖ ≤ (17 / 20 : ℝ) * ‖p₁ - p₂‖ := by
      rw [norm_smul, norm_ceE1, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 85)]
      have ht := abs_tanh_sub_le (⟪ceE1, p₁⟫_ℝ / 100) (⟪ceE1, p₂⟫_ℝ / 100)
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 100), ← inner_sub_right] at ht
      have hcs : |⟪ceE1, p₁ - p₂⟫_ℝ| ≤ ‖p₁ - p₂‖ := by
        simpa [norm_ceE1] using abs_real_inner_le_norm ceE1 (p₁ - p₂)
      linarith
    have hb2 : ‖(Real.tanh ⟪ceW, p₁⟫_ℝ - Real.tanh ⟪ceW, p₂⟫_ℝ) • ceW‖ ≤
        (26 / 25 : ℝ) * ‖p₁ - p₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.tanh ⟪ceW, p₁⟫_ℝ - Real.tanh ⟪ceW, p₂⟫_ℝ| * ‖ceW‖
          ≤ |⟪ceW, p₁ - p₂⟫_ℝ| * ‖ceW‖ := by
            rw [inner_sub_right]
            exact mul_le_mul_of_nonneg_right (abs_tanh_sub_le _ _) (norm_nonneg _)
        _ ≤ (‖ceW‖ * ‖p₁ - p₂‖) * ‖ceW‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖ceW‖ ^ 2 * ‖p₁ - p₂‖ := by ring
        _ = (26 / 25 : ℝ) * ‖p₁ - p₂‖ := by rw [norm_ceW_sq]
    exact (norm_add_le _ _).trans (by linarith)
  have hLipRho : ∀ p₁ p₂ : WithLp 2 (ℝ × ℝ),
      ‖fderiv ℝ (gradient (jointLoss ceLoss)) p₁ - fderiv ℝ (gradient (jointLoss ceLoss)) p₂‖ ≤
        (83 / 100 : ℝ) * ‖p₁ - p₂‖ := fun p₁ p₂ ↦ by
    rw [(hasFDerivAt_gradient_ceLoss p₁).fderiv, (hasFDerivAt_gradient_ceLoss p₂).fderiv,
      add_sub_add_comm, ← sub_smul, ← sub_smul]
    have hr1 : ‖((17 / 20 : ℝ) * (1 / Real.cosh (⟪ceE1, p₁⟫_ℝ / 100) ^ 2) -
          (17 / 20 : ℝ) * (1 / Real.cosh (⟪ceE1, p₂⟫_ℝ / 100) ^ 2)) •
          (innerSL ℝ ceE1).smulRight ceE1‖ ≤
        ((17 / 2000 : ℝ) * (77 / 100)) * ‖p₁ - p₂‖ := by
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_ceE1,
        mul_one, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 17 / 20)]
      have hs := abs_sech_sq_sub_le (⟪ceE1, p₁⟫_ℝ / 100) (⟪ceE1, p₂⟫_ℝ / 100)
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 100), ← inner_sub_right] at hs
      have hcs : |⟪ceE1, p₁ - p₂⟫_ℝ| ≤ ‖p₁ - p₂‖ := by
        simpa [norm_ceE1] using abs_real_inner_le_norm ceE1 (p₁ - p₂)
      linarith
    have hr2 : ‖(1 / Real.cosh ⟪ceW, p₁⟫_ℝ ^ 2 - 1 / Real.cosh ⟪ceW, p₂⟫_ℝ ^ 2) •
          (innerSL ℝ ceW).smulRight ceW‖ ≤
        ((77 / 100 : ℝ) * (26 / 25) * (51 / 50)) * ‖p₁ - p₂‖ := by
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, ← sq,
        norm_ceW_sq, Real.norm_eq_abs]
      have hs := abs_sech_sq_sub_le ⟪ceW, p₁⟫_ℝ ⟪ceW, p₂⟫_ℝ
      rw [← inner_sub_right] at hs
      have hcs : |⟪ceW, p₁ - p₂⟫_ℝ| ≤ (51 / 50 : ℝ) * ‖p₁ - p₂‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hceW_le (norm_nonneg _))
      nlinarith
    have hn : 0 ≤ ‖p₁ - p₂‖ := norm_nonneg _
    exact (norm_add_le _ _).trans (by linarith)
  have hSC : ∀ z : ℝ, StrongConvexOn X (4 / 5) (fun x ↦ ceLoss x z) := fun z ↦ by
    rw [strongConvexOn_iff_convex]
    let g : ℝ → ℝ := fun x ↦ ceLoss x z - (4 / 5 : ℝ) / 2 * ‖x‖ ^ 2
    let g' : ℝ → ℝ := fun x ↦ 85 * Real.tanh (x / 100) + Real.tanh (x + (1 / 5 : ℝ) * z) -
      (4 / 5 : ℝ) * x
    let g'' : ℝ → ℝ := fun x ↦ (17 / 20 : ℝ) * (1 / Real.cosh (x / 100) ^ 2) +
      1 / Real.cosh (x + (1 / 5 : ℝ) * z) ^ 2 - 4 / 5
    have hg_eq : g = fun x ↦
        8500 * cePsi (x / 100) + cePsi (x + (1 / 5 : ℝ) * z) - (2 / 5 : ℝ) * (x * x) := by
      ext x; simp only [g, ceLoss, Real.norm_eq_abs, sq_abs]; ring
    have hg' : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
      rw [hg_eq]
      have h1 := ((hasDerivAt_cePsi (x / 100)).comp x ((hasDerivAt_id x).div_const 100)).const_mul
        8500
      have h2 := (hasDerivAt_cePsi (x + (1 / 5 : ℝ) * z)).comp x
        ((hasDerivAt_id x).add_const ((1 / 5 : ℝ) * z))
      have h3 := ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (2 / 5 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by dsimp [g']; ring)
    have hg'' : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x ↦ by
      have h1 := ((hasDerivAt_tanh (x / 100)).comp x ((hasDerivAt_id x).div_const 100)).const_mul 85
      have h2 := (hasDerivAt_tanh (x + (1 / 5 : ℝ) * z)).comp x
        ((hasDerivAt_id x).add_const ((1 / 5 : ℝ) * z))
      have h3 := (hasDerivAt_id x).const_mul (4 / 5 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by dsimp [g'']; ring)
    refine convexOn_of_hasDerivWithinAt2_nonneg hX.convex
      (fun x _ ↦ (hg' x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg' x).hasDerivWithinAt) (fun x _ ↦ (hg'' x).hasDerivWithinAt) fun x hx ↦ ?_
    have hxX : |x| ≤ 1 := by
      simpa [X, Metric.mem_closedBall, Real.dist_eq] using interior_subset hx
    have h100 : |(100 : ℝ)| = 100 := abs_of_pos (by positivity)
    have hch : Real.cosh (x / 100) ≤ (100 : ℝ) / 99 :=
      cosh_le_100_div_99_of_abs_le (by rw [abs_div, h100]; linarith)
    have hch_sq : Real.cosh (x / 100) ^ 2 ≤ ((100 : ℝ) / 99) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hch 2
    have hsech_lb : ((99 : ℝ) / 100) ^ 2 ≤ 1 / Real.cosh (x / 100) ^ 2 := by
      rw [le_div_iff₀ (pow_pos (Real.cosh_pos _) 2)]
      calc ((99 : ℝ) / 100) ^ 2 * Real.cosh (x / 100) ^ 2
          ≤ ((99 : ℝ) / 100) ^ 2 * ((100 : ℝ) / 99) ^ 2 :=
            mul_le_mul_of_nonneg_left hch_sq (by positivity)
        _ = 1 := by norm_num
    have hnonneg2 : 0 ≤ 1 / Real.cosh (x + (1 / 5 : ℝ) * z) ^ 2 := by positivity
    dsimp [g'']; linarith
  have hStand : StandingAssumptions X ceLoss D 90 (189 / 100) (4 / 5) (1 / 5) := by
    rw [standingAssumptions_iff]
    refine ⟨hC2.of_le one_le_two, ⟨by norm_num, hLipL⟩, ⟨by norm_num, hLipBeta⟩,
      ⟨by norm_num, hSC⟩, ⟨by norm_num, isFiniteFirstMomentProb_of_isLocationScaleFamily hLS, ?_⟩⟩
    intro x _ x' _
    simpa [hAnorm] using wasserstein1_locationScale_le hLS x x'
  have hcont_ceLoss : ∀ x : ℝ, Continuous (ceLoss x) := fun x ↦
    continuous_const.add ((contDiff_cePsi 1).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  have hMix : IsMixtureDominant X ceLoss D := by
    refine isMixtureDominant_of_isLocationScaleFamily hLS (fun x _ ↦ ?_)
      (fun x _ ↦ hcont_ceLoss x) (fun x _ y ↦ integrable_dirac (by simp))
    let fz : ℝ → ℝ := fun z ↦ ceLoss x z
    let fz' : ℝ → ℝ := fun z ↦ (1 / 5 : ℝ) * Real.tanh (x + (1 / 5 : ℝ) * z)
    let fz'' : ℝ → ℝ := fun z ↦ (1 / 25 : ℝ) * (1 / Real.cosh (x + (1 / 5 : ℝ) * z) ^ 2)
    have hfz' : ∀ z : ℝ, HasDerivAt fz (fz' z) z := fun z ↦ by
      have h2 := (hasDerivAt_cePsi (x + (1 / 5 : ℝ) * z)).comp z
        (((hasDerivAt_id z).const_mul (1 / 5 : ℝ)).const_add x)
      exact ((hasDerivAt_const z (8500 * cePsi (x / 100))).add h2).congr_deriv
        (by dsimp [fz']; ring)
    have hfz'' : ∀ z : ℝ, HasDerivAt fz' (fz'' z) z := fun z ↦ by
      have h2 := (hasDerivAt_tanh (x + (1 / 5 : ℝ) * z)).comp z
        (((hasDerivAt_id z).const_mul (1 / 5 : ℝ)).const_add x)
      exact (h2.const_mul (1 / 5 : ℝ)).congr_deriv (by dsimp [fz'']; ring)
    exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun z _ ↦ (hfz' z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hfz' z).hasDerivWithinAt) (fun z _ ↦ (hfz'' z).hasDerivWithinAt)
      fun z _ ↦ by dsimp [fz'']; positivity
  have hPR_formula : performativeRisk ceLoss D =
      fun x ↦ 8500 * cePsi (x / 100) + cePsi ((26 / 25 : ℝ) * x) := by
    ext x
    have hsh : AEMeasurable (fun ζ : ℝ ↦ ζ + A x) (Measure.dirac 0) :=
      (measurable_id.add_const (A x)).aemeasurable
    rw [performativeRisk_def, hLS.2.2 x, integral_map hsh (hcont_ceLoss x).aestronglyMeasurable,
      integral_dirac]
    simp only [zero_add, A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ceLoss]
    congr 2; ring
  let gPR : ℝ → ℝ := fun x ↦
    85 * Real.tanh (x / 100) + (26 / 25 : ℝ) * Real.tanh ((26 / 25 : ℝ) * x)
  let hPR : ℝ → ℝ := fun x ↦ (17 / 20 : ℝ) * (1 / Real.cosh (x / 100) ^ 2) +
    (26 / 25 : ℝ) ^ 2 * (1 / Real.cosh ((26 / 25 : ℝ) * x) ^ 2)
  let tPR : ℝ → ℝ := fun x ↦
    (17 / 2000 : ℝ) * (-2 * Real.tanh (x / 100) / Real.cosh (x / 100) ^ 2) +
      (26 / 25 : ℝ) ^ 3 *
        (-2 * Real.tanh ((26 / 25 : ℝ) * x) / Real.cosh ((26 / 25 : ℝ) * x) ^ 2)
  have hPR_deriv : ∀ x : ℝ, HasDerivAt (performativeRisk ceLoss D) (gPR x) x := fun x ↦ by
    rw [hPR_formula]
    have h1 := ((hasDerivAt_cePsi (x / 100)).comp x
      ((hasDerivAt_id x).div_const 100)).const_mul 8500
    have h2 := (hasDerivAt_cePsi ((26 / 25 : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (26 / 25))
    exact (h1.add h2).congr_deriv (by dsimp [gPR]; ring)
  have hgradPR : gradient (performativeRisk ceLoss D) = gPR := by
    ext x; rw [gradient_eq_deriv', (hPR_deriv x).deriv]
  have hgPR_deriv : ∀ x : ℝ, HasDerivAt gPR (hPR x) x := fun x ↦ by
    have h1 := ((hasDerivAt_tanh (x / 100)).comp x ((hasDerivAt_id x).div_const 100)).const_mul 85
    have h2 := ((hasDerivAt_tanh ((26 / 25 : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (26 / 25))).const_mul (26 / 25)
    exact (h1.add h2).congr_deriv (by dsimp [hPR]; ring)
  have hhPR_deriv : ∀ x : ℝ, HasDerivAt hPR (tPR x) x := fun x ↦ by
    have h1 := ((hasDerivAt_sech_sq (x / 100)).comp x
      ((hasDerivAt_id x).div_const 100)).const_mul (17 / 20)
    have h2 := ((hasDerivAt_sech_sq ((26 / 25 : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (26 / 25))).const_mul ((26 / 25) ^ 2)
    exact (h1.add h2).congr_deriv (by dsimp [tPR]; ring)
  have hnorm_span : ∀ c : ℝ, ‖ContinuousLinearMap.toSpanSingleton ℝ c‖ = |c| := fun c ↦ by
    rw [← ContinuousLinearMap.toSpanSingletonLIE_apply, LinearIsometryEquiv.norm_map,
      Real.norm_eq_abs]
  have hfderiv_grad_norm : ∀ x y : ℝ,
      ‖fderiv ℝ (gradient (performativeRisk ceLoss D)) x -
        fderiv ℝ (gradient (performativeRisk ceLoss D)) y‖ = |hPR x - hPR y| := fun x y ↦ by
    rw [hgradPR, (hgPR_deriv x).hasFDerivAt.fderiv, (hgPR_deriv y).hasFDerivAt.fderiv,
      ← ContinuousLinearMap.toSpanSingletonLIE_apply,
      ← ContinuousLinearMap.toSpanSingletonLIE_apply, ← map_sub, LinearIsometryEquiv.norm_map,
      Real.norm_eq_abs]
  set G_paper := Real.sqrt ((189 / 100 : ℝ) ^ 2 * max 1 (‖A‖ ^ 2) * (1 + ‖A‖ ^ 2))
  have hG_paper_lt : G_paper < hPR 0 := by
    have hmax : max (1 : ℝ) (‖A‖ ^ 2) = 1 := max_eq_left (by rw [hAnorm]; norm_num)
    have hh0 : hPR 0 = (4829 : ℝ) / 2500 := by
      dsimp [hPR]; rw [zero_div, mul_zero, Real.cosh_zero]; norm_num
    have hrad : (189 / 100 : ℝ) ^ 2 * max 1 (‖A‖ ^ 2) * (1 + ‖A‖ ^ 2) <
        ((4829 : ℝ) / 2500) ^ 2 := by rw [hmax, hAnorm]; norm_num
    rw [hh0, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4829 / 2500)]
    exact Real.sqrt_lt_sqrt (by positivity) hrad
  obtain ⟨x₁, hx₁_ne, hx₁_gt⟩ :
      ∃ x₁ : ℝ, x₁ ≠ 0 ∧ G_paper * ‖x₁ - 0‖ <
        ‖gradient (performativeRisk ceLoss D) x₁ - gradient (performativeRisk ceLoss D) 0‖ := by
    by_contra! hle
    have hderiv_le : |hPR 0| ≤ G_paper := by
      have hf := (hgPR_deriv 0).hasFDerivAt.le_of_lip' (Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall fun x ↦ by
          by_cases hx : x = 0
          · subst hx; simp
          · rw [← hgradPR]; exact hle x hx)
      rwa [hnorm_span] at hf
    have hh0_pos : 0 < hPR 0 := by dsimp [hPR]; positivity
    linarith [abs_of_pos hh0_pos]
  set H_paper := Real.sqrt ((83 / 100 : ℝ) ^ 2 * max 1 (‖A‖ ^ 4) * (1 + ‖A‖ ^ 2))
  let x₀ : ℝ := (25 / 26 : ℝ) * Real.log 2
  have hx₀_pos : 0 < x₀ := mul_pos (by positivity) (Real.log_pos one_lt_two)
  have hH_paper_lt : H_paper < |tPR x₀| := by
    have hmax4 : max (1 : ℝ) (‖A‖ ^ 4) = 1 := max_eq_left (by rw [hAnorm]; norm_num)
    have h26 : (26 / 25 : ℝ) * x₀ = Real.log 2 := by dsimp [x₀]; ring
    have hch_log2 : Real.cosh (Real.log 2) = 5 / 4 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log two_pos]; norm_num
    have hsh_log2 : Real.sinh (Real.log 2) = 3 / 4 := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_log two_pos]; norm_num
    have hth_log2 : Real.tanh (Real.log 2) = 3 / 5 := by
      rw [Real.tanh_eq_sinh_div_cosh, hsh_log2, hch_log2]; norm_num
    have hterm1_neg :
        (17 / 2000 : ℝ) * (-2 * Real.tanh (x₀ / 100) / Real.cosh (x₀ / 100) ^ 2) < 0 := by
      have hsh_pos : 0 < Real.sinh (x₀ / 100) := Real.sinh_pos_iff.mpr (by positivity)
      have hth_pos : 0 < Real.tanh (x₀ / 100) := by
        rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh_pos (Real.cosh_pos _)
      have hfrac_neg : -2 * Real.tanh (x₀ / 100) / Real.cosh (x₀ / 100) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (pow_pos (Real.cosh_pos _) 2)
      nlinarith
    have hterm2_eq :
        (26 / 25 : ℝ) ^ 3 * (-2 * Real.tanh ((26 / 25 : ℝ) * x₀) /
          Real.cosh ((26 / 25 : ℝ) * x₀) ^ 2) = -((26 / 25 : ℝ) ^ 3 * (96 / 125)) := by
      rw [h26, hth_log2, hch_log2]; norm_num
    have htPR_lt : tPR x₀ < -((26 / 25 : ℝ) ^ 3 * (96 / 125)) := by
      dsimp [tPR]; rw [hterm2_eq]; linarith
    have habs_gt : (26 / 25 : ℝ) ^ 3 * (96 / 125) < |tPR x₀| := by
      have hneg : tPR x₀ < 0 := by linarith
      rw [abs_of_neg hneg]; linarith
    have hHp_lt_rat : H_paper < (26 / 25 : ℝ) ^ 3 * (96 / 125) := by
      have hrad : (83 / 100 : ℝ) ^ 2 * max 1 (‖A‖ ^ 4) * (1 + ‖A‖ ^ 2) <
          ((26 / 25 : ℝ) ^ 3 * (96 / 125)) ^ 2 := by rw [hmax4, hAnorm]; norm_num
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (26 / 25) ^ 3 * (96 / 125))]
      exact Real.sqrt_lt_sqrt (by positivity) hrad
    exact hHp_lt_rat.trans habs_gt
  obtain ⟨x₂, hx₂_ne, hx₂_gt⟩ :
      ∃ x₂ : ℝ, x₂ ≠ x₀ ∧ H_paper * ‖x₂ - x₀‖ <
        ‖fderiv ℝ (gradient (performativeRisk ceLoss D)) x₂ -
          fderiv ℝ (gradient (performativeRisk ceLoss D)) x₀‖ := by
    by_contra! hle
    have hderiv_le : |tPR x₀| ≤ H_paper := by
      have hf := (hhPR_deriv x₀).hasFDerivAt.le_of_lip' (Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall fun x ↦ by
          by_cases hx : x = x₀
          · subst hx; simp
          · rw [Real.norm_eq_abs, ← hfderiv_grad_norm x x₀]
            exact hle x hx)
      rwa [hnorm_span] at hf
    linarith
  have hnotSmooth : ¬ IsSmoothPerformativeRisk ceLoss D G_paper H_paper := fun hs ↦
    not_le_of_gt hx₁_gt (hs.lip_gradient x₁ 0)
  refine ⟨X, 1, 1, ceLoss, D, P, A, 90, 189 / 100, 4 / 5, 1 / 5, 83 / 100,
    hX, hStand, by norm_num, hMix, hLS, hC2, by norm_num, hLipRho, hnotSmooth,
    ⟨x₁, 0, hx₁_ne, hx₁_gt⟩, ⟨x₂, x₀, hx₂_ne, hx₂_gt⟩⟩

end Counterexample

end ParametricSmoothness

end Papers.arxiv_2204_08281
