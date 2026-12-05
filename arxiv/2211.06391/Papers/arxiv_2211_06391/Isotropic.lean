module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Yotam Yaniv, Deanna
   Needell, "Online Signal Recovery via Heavy Ball Kaczmarz", arXiv:2211.06391 (v1),
   https://arxiv.org/abs/2211.06391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Papers.arxiv_2211_06391.Defs

import Papers.arxiv_2211_06391.MatrixExpectation
import Papers.arxiv_2211_06391.Convergence

/-!
# Isotropic Measurement Specializations for Online Heavy Ball Kaczmarz

Formalizes the isotropic measurement distribution specializations from lines 141–145 of
`asilomarPaper.tex` (`arXiv:2211.06391v1`): whenever the expected
normalized outer-product matrix satisfies `W = (1 / n) I`, the momentum convergence inequality
simplifies to `β + β² < 1 / (4n)` and guarantees linear convergence in expectation of `OHBK(β)`.

This holds for:
- coordinate sign-flip and coordinate-swap invariant measurements `φ`,
- measurements whose normalized direction `φ / ‖φ‖` is coordinate sign-flip and coordinate-swap
  invariant,
- measurements whose normalized direction `φ / ‖φ‖` is uniformly distributed on the unit sphere,
- measurements uniformly distributed on the unit sphere of `ℝⁿ`, and
- standard `n`-dimensional Gaussian measurements.

## Main declarations

- `Papers.arxiv_2211_06391.ohbk_isotropic_linear_convergence`: linear convergence in expectation
  under `β + β² < 1 / (4n)` for sign-flip and coordinate-swap invariant i.i.d. measurements.
- `Papers.arxiv_2211_06391.ohbk_unit_sign_perm_linear_convergence`: linear convergence in
  expectation under `β + β² < 1 / (4n)` when sign-flip and coordinate-swap invariance hold on the
  normalized direction `φ / ‖φ‖`.
- `Papers.arxiv_2211_06391.ohbk_unit_sphere_direction_linear_convergence`: linear convergence in
  expectation under `β + β² < 1 / (4n)` when `φ / ‖φ‖` is uniformly distributed on the unit sphere.
- `Papers.arxiv_2211_06391.ohbk_uniform_sphere_linear_convergence`: linear convergence in
  expectation under `β + β² < 1 / (4n)` for uniform unit-sphere measurements.
- `Papers.arxiv_2211_06391.ohbk_std_gaussian_linear_convergence`: linear convergence in
  expectation under `β + β² < 1 / (4n)` for standard `n`-dimensional Gaussian measurements.

## Source correspondence

Corresponds to `asilomarPaper.tex` (`arXiv:2211.06391v1`),
Section 3, lines 141–145 (isotropic distribution specializations of `\label{thm:1}`).
-/

public section

namespace Papers.arxiv_2211_06391

private lemma ohbk_linear_convergence_of_smul_one {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    (hW : expectedNormalizedOuterProd μ (φ 1) =
      (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hβ_iso : β + β ^ 2 < 1 / (4 * (n : ℝ))) :
    ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ,
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
          q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 := by
  have hcond : ohbkConvergenceCond β
      (sigmaMin (expectedNormalizedOuterProd μ (φ 1)))
      (sigmaMax (expectedNormalizedOuterProd μ (φ 1))) := by
    rw [hW, ohbkConvergenceCond_smul_one_iff]
    exact hβ_iso
  exact ohbk_linear_convergence_in_expectation hβ x₀ xStar hφ hindep hident hcond

/-- **Isotropic specialization (sign-flip and coordinate-swap invariant measurements)**: for i.i.d.
measurable measurements `{φ_t}_{t ≥ 1}` in `ℝⁿ` (`n ≥ 1`) with `φ_1 ≠ 0` almost surely and law
invariant under coordinate sign flips and coordinate swaps, `W = (1 / n) I`, so any `β ≥ 0` with
`β + β² < 1 / (4n)` guarantees linear convergence in expectation of `OHBK(β)`. -/
theorem ohbk_isotropic_linear_convergence {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    (hne : ∀ᵐ ω ∂μ, φ 1 ω ≠ 0)
    (hsign : ∀ i : Fin n,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2 (Function.update (φ 1 ω).ofLp i (-((φ 1 ω).ofLp i)))) μ =
      MeasureTheory.Measure.map (φ 1) μ)
    (hswap : ∀ i j : Fin n,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2 ((φ 1 ω).ofLp ∘ Equiv.swap i j)) μ =
      MeasureTheory.Measure.map (φ 1) μ)
    (hβ_iso : β + β ^ 2 < 1 / (4 * (n : ℝ))) :
    ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ,
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
          q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 :=
  ohbk_linear_convergence_of_smul_one hβ x₀ xStar hφ hindep hident
    (expectedNormalizedOuterProd_eq_smul_one_of_sign_perm_invariant (hφ 1) hne hsign hswap) hβ_iso

/-- **Isotropic specialization (sign-flip and coordinate-swap invariant unit direction)**: for
i.i.d. measurable measurements `{φ_t}_{t ≥ 1}` in `ℝⁿ` (`n ≥ 1`) with `φ_1 ≠ 0` almost surely such
that the normalized direction `‖φ_1‖⁻¹ • φ_1` has law invariant under coordinate sign flips and
coordinate swaps, `W = (1 / n) I`, so any `β ≥ 0` with `β + β² < 1 / (4n)` guarantees linear
convergence in expectation of `OHBK(β)`. -/
theorem ohbk_unit_sign_perm_linear_convergence {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    (hne : ∀ᵐ ω ∂μ, φ 1 ω ≠ 0)
    (hsign : ∀ i : Fin n,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2
          (Function.update (‖φ 1 ω‖⁻¹ • φ 1 ω).ofLp i (-((‖φ 1 ω‖⁻¹ • φ 1 ω).ofLp i)))) μ =
      MeasureTheory.Measure.map (fun ω ↦ ‖φ 1 ω‖⁻¹ • φ 1 ω) μ)
    (hswap : ∀ i j : Fin n,
      MeasureTheory.Measure.map
        (fun ω ↦ WithLp.toLp 2 ((‖φ 1 ω‖⁻¹ • φ 1 ω).ofLp ∘ Equiv.swap i j)) μ =
      MeasureTheory.Measure.map (fun ω ↦ ‖φ 1 ω‖⁻¹ • φ 1 ω) μ)
    (hβ_iso : β + β ^ 2 < 1 / (4 * (n : ℝ))) :
    ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ,
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
          q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 :=
  ohbk_linear_convergence_of_smul_one hβ x₀ xStar hφ hindep hident
    (expectedNormalizedOuterProd_eq_smul_one_of_unit_sign_perm_invariant (hφ 1) hne hsign hswap)
    hβ_iso

/-- **Uniform unit-sphere direction specialization**: for i.i.d. measurable measurements
`{φ_t}_{t ≥ 1}` in `ℝⁿ` (`n ≥ 1`) with `φ_1 ≠ 0` almost surely whose normalized direction
`TauCeti.sphereDirection e (φ 1)` is uniformly distributed on the unit sphere, `W = (1 / n) I`, so
any `β ≥ 0` with `β + β² < 1 / (4n)` guarantees linear convergence in expectation of `OHBK(β)`. -/
theorem ohbk_unit_sphere_direction_linear_convergence {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hne : ∀ᵐ ω ∂μ, φ 1 ω ≠ 0)
    (hlaw : ProbabilityTheory.HasLaw (fun ω ↦ TauCeti.sphereDirection e (φ 1 ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) μ)
    (hβ_iso : β + β ^ 2 < 1 / (4 * (n : ℝ))) :
    ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ,
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
          q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 :=
  ohbk_linear_convergence_of_smul_one hβ x₀ xStar hφ hindep hident
    (expectedNormalizedOuterProd_eq_smul_one_of_unit_uniformSphere hne hlaw) hβ_iso

/-- **Uniform unit-sphere measurement specialization**: for i.i.d. measurable measurements
`{φ_t}_{t ≥ 1}` in `ℝⁿ` (`n ≥ 1`) uniformly distributed on the unit sphere, `W = (1 / n) I`, so
any `β ≥ 0` with `β + β² < 1 / (4n)` guarantees linear convergence in expectation of `OHBK(β)`. -/
theorem ohbk_uniform_sphere_linear_convergence {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    (hlaw : ProbabilityTheory.HasLaw (φ 1)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (↑)) μ)
    (hβ_iso : β + β ^ 2 < 1 / (4 * (n : ℝ))) :
    ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ,
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
          q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 := by
  have : MeasureTheory.IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have : MeasureTheory.IsProbabilityMeasure
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n))) :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff
      measurable_subtype_coe.aemeasurable).mpr this
  have : MeasureTheory.IsProbabilityMeasure μ := hlaw.isProbabilityMeasure
  exact ohbk_linear_convergence_of_smul_one hβ x₀ xStar hφ hindep hident
    (expectedNormalizedOuterProd_eq_smul_one_of_uniformSphere hlaw) hβ_iso

/-- **Standard Gaussian measurement specialization**: for i.i.d. measurable measurements
`{φ_t}_{t ≥ 1}` in `ℝⁿ` (`n ≥ 1`) with the standard `n`-dimensional Gaussian law, `W = (1 / n) I`,
so any `β ≥ 0` with `β + β² < 1 / (4n)` guarantees linear convergence in expectation of
`OHBK(β)`. -/
theorem ohbk_std_gaussian_linear_convergence {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    (hlaw : ProbabilityTheory.HasLaw (φ 1)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hβ_iso : β + β ^ 2 < 1 / (4 * (n : ℝ))) :
    ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ,
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
          q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 := by
  have : MeasureTheory.IsProbabilityMeasure μ := hlaw.isProbabilityMeasure
  exact ohbk_linear_convergence_of_smul_one hβ x₀ xStar hφ hindep hident
    (expectedNormalizedOuterProd_eq_smul_one_of_stdGaussian hlaw) hβ_iso

end Papers.arxiv_2211_06391
