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

public import Papers.arxiv_2204_08281.LocationScale
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# First-Order Gradient Estimator, Trajectory Laws, and Finite Variance

This module formalizes the parametric first-order stochastic gradient estimator `foGradEst`,
epoch risk `foEpochRisk`, constructive Markov-kernel trajectory probability laws `foPathLaw` for
Algorithm 2 of `arXiv:2204.08281v1`, and Assumption 6 (`HasFiniteGradVariance`) together with
Lemma 4 (`sufficient_variance_foGradEst`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.foGradEst`, `Papers.arxiv_2204_08281.foExpectedGrad`,
  `Papers.arxiv_2204_08281.foEpochRisk`: parametric first-order gradient estimator
  `∇_x ℓ(x, z) + (1 - λ^n) A^* ∇_z ℓ(x, z)`, its expectation, and the `n`-step epoch risk
  `L_t(x) = E_{z ~ T^n(p_{t-1}, x)}[ℓ(x, z)]`.
- `Papers.arxiv_2204_08281.foHistSpace`, `Papers.arxiv_2204_08281.foIter`,
  `Papers.arxiv_2204_08281.foDist`, `Papers.arxiv_2204_08281.foPathLaw`: constructive
  Markov-kernel trajectory laws via `Measure.compProd` with `IsProbabilityMeasure (foPathLaw ...)`.
- `Papers.arxiv_2204_08281.HasFiniteGradVariance`,
  `Papers.arxiv_2204_08281.sufficient_variance_foGradEst`,
  `Papers.arxiv_2204_08281.hasFiniteGradVariance_of_sufficient_variance`,
  `Papers.arxiv_2204_08281.hasFiniteGradVariance_of_standingAssumptions`: Assumption 6 and
  Lemma 4 variance bound `2 (s₁² + ‖A‖² s₂²)`.

## Source correspondence

- Section 3.2 & Algorithm 2 (`results_empirical.tex:72–90`, `2022aaai_final.tex:144–159`):
  `foGradEst`, `foExpectedGrad`, `foEpochRisk`, `hasGradientAt_foEpochRisk`, `foIter`, `foDist`,
  `foPathLaw`.
- Section 3.2 (`results_empirical.tex:102–113`): `HasFiniteGradVariance`,
  `sufficient_variance_foGradEst`, `hasFiniteGradVariance_of_sufficient_variance`,
  `hasFiniteGradVariance_of_standingAssumptions`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 1. First-order gradient estimator, epoch risk, and unbiasedness -/

section GradientEstimator

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Parametric first-order stochastic gradient estimator at `(x, z)`:
`foGradEst lam n A ℓ x z = gradX ℓ x z + (1 - lam ^ n) • A.adjoint (gradZ ℓ x z)`. -/
@[nolint defsWithUnderscore]
noncomputable def foGradEst (lam : ℝ) (n : ℕ) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ)
    (x : E) (z : Z) : E :=
  gradX ℓ x z + (1 - lam ^ n) • A.adjoint (gradZ ℓ x z)

/-- Definitional unfolding of `foGradEst`. -/
theorem foGradEst_def (lam : ℝ) (n : ℕ) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (x : E) (z : Z) :
    foGradEst lam n A ℓ x z = gradX ℓ x z + (1 - lam ^ n) • A.adjoint (gradZ ℓ x z) := by rfl

/-- When `n = 0`, `foGradEst lam 0 A ℓ x z = gradX ℓ x z`. -/
@[simp, grind =]
theorem foGradEst_zero_steps (lam : ℝ) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (x : E) (z : Z) :
    foGradEst lam 0 A ℓ x z = gradX ℓ x z := by
  simp [foGradEst_def]

/-- Norm bound `‖foGradEst lam n A ℓ x z‖ ≤ L * (1 + ‖A‖)` under `0 ≤ lam ≤ 1` and joint
`L`-Lipschitz loss `ℓ`. -/
theorem norm_foGradEst_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (n : ℕ)
    (A : E →L[ℝ] Z) {ℓ : E → Z → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ p₁ p₂ : WithLp 2 (E × Z), |jointLoss ℓ p₁ - jointLoss ℓ p₂| ≤ L * ‖p₁ - p₂‖)
    (x : E) (z : Z) : ‖foGradEst lam n A ℓ x z‖ ≤ L * (1 + ‖A‖) := by
  have hx : ‖gradX ℓ x z‖ ≤ L := norm_gradX_le hL hLip x z
  have hz : ‖gradZ ℓ x z‖ ≤ L := norm_gradZ_le hL hLip x z
  have hwt₀ : 0 ≤ 1 - lam ^ n := sub_nonneg.mpr (pow_le_one₀ hlam₀ hlam₁)
  have hwt₁ : 1 - lam ^ n ≤ 1 := sub_le_self 1 (pow_nonneg hlam₀ n)
  rw [foGradEst_def]
  calc ‖gradX ℓ x z + (1 - lam ^ n) • A.adjoint (gradZ ℓ x z)‖
      ≤ ‖gradX ℓ x z‖ + ‖(1 - lam ^ n) • A.adjoint (gradZ ℓ x z)‖ := norm_add_le _ _
    _ ≤ L + (1 - lam ^ n) * (‖A.adjoint‖ * ‖gradZ ℓ x z‖) := by
        rw [norm_smul, Real.norm_of_nonneg hwt₀]
        exact add_le_add hx (mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) hwt₀)
    _ = L + (1 - lam ^ n) * (‖A‖ * ‖gradZ ℓ x z‖) := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ L + 1 * (‖A‖ * L) := by
        gcongr
    _ = L * (1 + ‖A‖) := by ring

/-- Pointwise Lipschitz bound in `z` for `foGradEst`:
`‖foGradEst lam n A ℓ x z₁ - foGradEst lam n A ℓ x z₂‖ ≤ β * √(1 + ‖A‖^2) * ‖z₁ - z₂‖`. -/
theorem norm_foGradEst_sub_right {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (n : ℕ)
    (A : E →L[ℝ] Z) {ℓ : E → Z → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hd : Differentiable ℝ (jointLoss ℓ))
    (hβlip : ∀ p₁ p₂ : WithLp 2 (E × Z),
      ‖gradient (jointLoss ℓ) p₁ - gradient (jointLoss ℓ) p₂‖ ≤ β * ‖p₁ - p₂‖)
    (x : E) (z₁ z₂ : Z) :
    ‖foGradEst lam n A ℓ x z₁ - foGradEst lam n A ℓ x z₂‖ ≤
      β * Real.sqrt (1 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ := by
  have hx : ‖gradX ℓ x z₁ - gradX ℓ x z₂‖ ≤ β * ‖z₁ - z₂‖ := by
    have := norm_gradX_sub_le hd hβlip x x z₁ z₂
    have hnorm : ‖WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂)‖ = ‖z₁ - z₂‖ := by
      have heq : WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂) =
          WithLp.toLp 2 ((0 : E), z₁ - z₂) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      rw [heq, WithLp.norm_toLp_snd]
    rwa [hnorm] at this
  have hz : ‖gradZ ℓ x z₁ - gradZ ℓ x z₂‖ ≤ β * ‖z₁ - z₂‖ := by
    have := norm_gradZ_sub_le hd hβlip x x z₁ z₂
    have hnorm : ‖WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂)‖ = ‖z₁ - z₂‖ := by
      have heq : WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂) =
          WithLp.toLp 2 ((0 : E), z₁ - z₂) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      rw [heq, WithLp.norm_toLp_snd]
    rwa [hnorm] at this
  have hwt₀ : 0 ≤ 1 - lam ^ n := sub_nonneg.mpr (pow_le_one₀ hlam₀ hlam₁)
  have hwt₁ : 1 - lam ^ n ≤ 1 := sub_le_self 1 (pow_nonneg hlam₀ n)
  have hsum : ‖foGradEst lam n A ℓ x z₁ - foGradEst lam n A ℓ x z₂‖ ≤
      (1 + ‖A‖) * (β * ‖z₁ - z₂‖) := by
    rw [foGradEst_def, foGradEst_def, add_sub_add_comm, ← smul_sub, ← map_sub]
    calc ‖(gradX ℓ x z₁ - gradX ℓ x z₂) +
          (1 - lam ^ n) • A.adjoint (gradZ ℓ x z₁ - gradZ ℓ x z₂)‖
        ≤ ‖gradX ℓ x z₁ - gradX ℓ x z₂‖ +
            ‖(1 - lam ^ n) • A.adjoint (gradZ ℓ x z₁ - gradZ ℓ x z₂)‖ := norm_add_le _ _
      _ ≤ β * ‖z₁ - z₂‖ + (1 - lam ^ n) * (‖A.adjoint‖ * ‖gradZ ℓ x z₁ - gradZ ℓ x z₂‖) := by
          rw [norm_smul, Real.norm_of_nonneg hwt₀]
          exact add_le_add hx (mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) hwt₀)
      _ = β * ‖z₁ - z₂‖ + (1 - lam ^ n) * (‖A‖ * ‖gradZ ℓ x z₁ - gradZ ℓ x z₂‖) := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ β * ‖z₁ - z₂‖ + 1 * (‖A‖ * (β * ‖z₁ - z₂‖)) := by
          gcongr
      _ = (1 + ‖A‖) * (β * ‖z₁ - z₂‖) := by ring
  -- Actually `gradX x z₁ - gradX x z₂` and `A^* (gradZ x z₁ - gradZ x z₂)` satisfy the sharper
  -- `‖u + c A^* v‖ ≤ √(1 + ‖A‖^2) √(‖u‖^2 + ‖v‖^2) = √(1 + ‖A‖^2) ‖∇ℓ(x,z₁) - ∇ℓ(x,z₂)‖`:
  have hsharp : ‖gradX ℓ x z₁ - gradX ℓ x z₂ +
        (1 - lam ^ n) • A.adjoint (gradZ ℓ x z₁ - gradZ ℓ x z₂)‖ ≤
      Real.sqrt (1 + ‖A‖ ^ 2) * (β * ‖z₁ - z₂‖) := by
    set u := gradX ℓ x z₁ - gradX ℓ x z₂
    set v := gradZ ℓ x z₁ - gradZ ℓ x z₂
    have hcs_real : (‖u‖ + (1 - lam ^ n) * ‖A‖ * ‖v‖) ^ 2 ≤
        (1 + ‖A‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have hc : ((1 - lam ^ n) * ‖A‖) ^ 2 ≤ ‖A‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ hwt₀ hwt₁)
      have hsq1 : (‖u‖ + (1 - lam ^ n) * ‖A‖ * ‖v‖) ^ 2 ≤
          (1 + ((1 - lam ^ n) * ‖A‖) ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        have hid : (1 + ((1 - lam ^ n) * ‖A‖) ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) -
            (‖u‖ + (1 - lam ^ n) * ‖A‖ * ‖v‖) ^ 2 =
            ((1 - lam ^ n) * ‖A‖ * ‖u‖ - ‖v‖) ^ 2 := by ring
        linarith [sq_nonneg ((1 - lam ^ n) * ‖A‖ * ‖u‖ - ‖v‖)]
      exact hsq1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hnorm_joint : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ (β * ‖z₁ - z₂‖) ^ 2 := by
      set δ := gradient (jointLoss ℓ) (WithLp.toLp 2 (x, z₁)) -
        gradient (jointLoss ℓ) (WithLp.toLp 2 (x, z₂))
      have hu_eq : u = δ.fst := by simp [u, δ, gradient_jointLoss_eq (hd _)]
      have hv_eq : v = δ.snd := by simp [v, δ, gradient_jointLoss_eq (hd _)]
      rw [hu_eq, hv_eq, ← WithLp.prod_norm_sq_eq_of_L2]
      have hlip_δ : ‖δ‖ ≤ β * ‖z₁ - z₂‖ := by
        simpa [δ, show ‖WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂)‖ = ‖z₁ - z₂‖ by
          have heq : WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂) =
              WithLp.toLp 2 ((0 : E), z₁ - z₂) :=
            WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
          rw [heq, WithLp.norm_toLp_snd]] using
            hβlip (WithLp.toLp 2 (x, z₁)) (WithLp.toLp 2 (x, z₂))
      exact pow_le_pow_left₀ (norm_nonneg _) hlip_δ 2
    have htri : ‖u + (1 - lam ^ n) • A.adjoint v‖ ≤ ‖u‖ + (1 - lam ^ n) * ‖A‖ * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      have hsm : ‖(1 - lam ^ n) • A.adjoint v‖ ≤ (1 - lam ^ n) * ‖A‖ * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hwt₀, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa [LinearIsometryEquiv.norm_map] using A.adjoint.le_opNorm v) hwt₀
      exact add_le_add le_rfl hsm
    have hsq_final : (‖u + (1 - lam ^ n) • A.adjoint v‖) ^ 2 ≤
        (Real.sqrt (1 + ‖A‖ ^ 2) * (β * ‖z₁ - z₂‖)) ^ 2 := by
      calc ‖u + (1 - lam ^ n) • A.adjoint v‖ ^ 2
          ≤ (‖u‖ + (1 - lam ^ n) * ‖A‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (1 + ‖A‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := hcs_real
        _ ≤ (1 + ‖A‖ ^ 2) * (β * ‖z₁ - z₂‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hnorm_joint (by positivity)
        _ = (Real.sqrt (1 + ‖A‖ ^ 2) * (β * ‖z₁ - z₂‖)) ^ 2 := by
            rw [mul_pow (Real.sqrt (1 + ‖A‖ ^ 2)), Real.sq_sqrt (by positivity)]
    have hrt := Real.sqrt_le_sqrt hsq_final
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hβ (norm_nonneg _)))] at hrt
  rw [foGradEst_def, foGradEst_def, add_sub_add_comm, ← smul_sub, ← map_sub]
  exact hsharp.trans_eq (by ring)

/-- Continuity of `z ↦ foGradEst lam n A ℓ x z` under `StandingAssumptions`. -/
theorem continuous_foGradEst_right [MeasurableSpace Z] {X : Set E} {ℓ : E → Z → ℝ}
    {D : E → Measure Z} {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (n : ℕ) (A : E →L[ℝ] Z) (x : E) :
    Continuous (fun z ↦ foGradEst lam n A ℓ x z) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨β * Real.sqrt (1 + ‖A‖ ^ 2), mul_nonneg hStand.beta_nonneg (Real.sqrt_nonneg _)⟩)
    fun z₁ z₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_foGradEst_sub_right hlam₀ hlam₁ n A hStand.beta_nonneg hStand.differentiable_jointLoss
    hStand.lip_gradient_jointLoss x z₁ z₂

/-- Measurable-space version of `foGradEst` integrability against `IsFiniteFirstMomentProb`. -/
theorem integrable_foGradEst [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (n : ℕ) (A : E →L[ℝ] Z) {p : Measure Z} (hp : IsFiniteFirstMomentProb p) (x : E) :
    Integrable (fun z ↦ foGradEst lam n A ℓ x z) p := by
  have _ := hp.isProbabilityMeasure
  exact Integrable.of_bound
    (continuous_foGradEst_right hStand hlam₀ hlam₁ n A x).aestronglyMeasurable
    (L * (1 + ‖A‖)) (.of_forall fun z ↦ norm_foGradEst_le hlam₀ hlam₁ n A hStand.L_nonneg
      hStand.lip_jointLoss x z)

/-- Expected first-order stochastic gradient `μ(x) = E_{z ~ p}[foGradEst lam n A ℓ x z]`. -/
@[nolint defsWithUnderscore]
noncomputable def foExpectedGrad [MeasurableSpace Z] (lam : ℝ) (n : ℕ) (A : E →L[ℝ] Z)
    (ℓ : E → Z → ℝ) (p : Measure Z) (x : E) : E :=
  ∫ z, foGradEst lam n A ℓ x z ∂p

/-- Definitional unfolding of `foExpectedGrad`. -/
theorem foExpectedGrad_def [MeasurableSpace Z] (lam : ℝ) (n : ℕ) (A : E →L[ℝ] Z)
    (ℓ : E → Z → ℝ) (p : Measure Z) (x : E) :
    foExpectedGrad lam n A ℓ p x = ∫ z, foGradEst lam n A ℓ x z ∂p := by rfl

/-- Decomposition
`foExpectedGrad lam n A ℓ p x = ∫ z, gradX ℓ x z ∂p + (1 - lam^n) • A^* (∫ z, gradZ ℓ x z ∂p)`. -/
theorem foExpectedGrad_eq [MeasurableSpace Z] [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (lam : ℝ) (n : ℕ) (A : E →L[ℝ] Z)
    {p : Measure Z} (hp : IsFiniteFirstMomentProb p) (x : E) :
    foExpectedGrad lam n A ℓ p x =
      ∫ z, gradX ℓ x z ∂p + (1 - lam ^ n) • A.adjoint (∫ z, gradZ ℓ x z ∂p) := by
  have hgx := hStand.integrable_gradX x hp
  have hgz := hStand.integrable_gradZ x hp
  have hAgz : Integrable (fun z ↦ (1 - lam ^ n) • A.adjoint (gradZ ℓ x z)) p :=
    (A.adjoint.integrable_comp hgz).smul (1 - lam ^ n)
  rw [foExpectedGrad_def]
  simp only [foGradEst_def]
  rw [integral_add hgx hAgz, integral_smul, ContinuousLinearMap.integral_comp_comm _ hgz]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] in
/-- Epoch expected risk `L_t(x) = expectedLoss ℓ (transitionIter lam D n pPrev x) x`. -/
@[nolint defsWithUnderscore]
noncomputable def foEpochRisk [MeasurableSpace Z] (lam : ℝ) (D : E → Measure Z) (n : ℕ)
    (pPrev : Measure Z) (ℓ : E → Z → ℝ) (x : E) : ℝ :=
  expectedLoss ℓ (transitionIter lam D n pPrev x) x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] in
/-- Definitional unfolding of `foEpochRisk`. -/
theorem foEpochRisk_def [MeasurableSpace Z] (lam : ℝ) (D : E → Measure Z) (n : ℕ)
    (pPrev : Measure Z) (ℓ : E → Z → ℝ) (x : E) :
    foEpochRisk lam D n pPrev ℓ x = expectedLoss ℓ (transitionIter lam D n pPrev x) x := by rfl

/-- Convex-combination identity for `foEpochRisk` under `0 ≤ lam ≤ 1`:
`L_t(x) = lam ^ n * expectedLoss ℓ pPrev x + (1 - lam ^ n) * performativeRisk ℓ D x`. -/
theorem foEpochRisk_eq [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (n : ℕ) {pPrev : Measure Z} (hpPrev : IsFiniteFirstMomentProb pPrev) (x : E) :
    foEpochRisk lam D n pPrev ℓ x =
      lam ^ n * expectedLoss ℓ pPrev x + (1 - lam ^ n) * performativeRisk ℓ D x := by
  rw [foEpochRisk_def, expectedLoss_def,
    integral_transitionIter hlam₀ hlam₁ n (hStand.integrable_loss x hpPrev)
      (hStand.integrable_loss x (hStand.prob_D x)),
    smul_eq_mul, smul_eq_mul, ← expectedLoss_def, ← performativeRisk_def]

/-- Exact Fréchet gradient of the epoch risk `foEpochRisk lam D n pPrev ℓ` under a location-scale
family `IsLocationScaleFamily D P A`:
`∇ L_t(x) = ∫ z, gradX ℓ x z ∂(T^n(pPrev, x)) + (1 - lam^n) • A^* (∫ z, gradZ ℓ x z ∂D(x))`. -/
theorem hasGradientAt_foEpochRisk [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (n : ℕ) {pPrev : Measure Z} (hpPrev : IsFiniteFirstMomentProb pPrev) (x₀ : E) :
    HasGradientAt (foEpochRisk lam D n pPrev ℓ)
      (∫ z, gradX ℓ x₀ z ∂(transitionIter lam D n pPrev x₀) +
        (1 - lam ^ n) • A.adjoint (∫ z, gradZ ℓ x₀ z ∂(D x₀))) x₀ := by
  have heq : foEpochRisk lam D n pPrev ℓ = fun x ↦
      lam ^ n * expectedLoss ℓ pPrev x + (1 - lam ^ n) * performativeRisk ℓ D x :=
    funext (foEpochRisk_eq hStand hlam₀ hlam₁ n hpPrev)
  have hf1 : HasFDerivAt (fun x ↦ lam ^ n * expectedLoss ℓ pPrev x)
      ((lam ^ n) • (InnerProductSpace.toDual ℝ E) (∫ z, gradX ℓ x₀ z ∂pPrev)) x₀ := by
    have hm := (hStand.hasGradientAt_expectedLoss hpPrev x₀).hasFDerivAt.const_smul (lam ^ n)
    change HasFDerivAt (fun x ↦ lam ^ n * expectedLoss ℓ pPrev x)
      ((lam ^ n) • (InnerProductSpace.toDual ℝ E) (∫ z, gradX ℓ x₀ z ∂pPrev)) x₀
    exact hm
  have hf2 : HasFDerivAt (fun x ↦ (1 - lam ^ n) * performativeRisk ℓ D x)
      ((1 - lam ^ n) • (InnerProductSpace.toDual ℝ E)
        (∫ z, (gradX ℓ x₀ z + A.adjoint (gradZ ℓ x₀ z)) ∂(D x₀))) x₀ := by
    have hm :=
      (hasGradientAt_performativeRisk_of_isLocationScaleFamily hStand hLS x₀).hasFDerivAt.const_smul
        (1 - lam ^ n)
    change HasFDerivAt (fun x ↦ (1 - lam ^ n) * performativeRisk ℓ D x)
      ((1 - lam ^ n) • (InnerProductSpace.toDual ℝ E)
        (∫ z, (gradX ℓ x₀ z + A.adjoint (gradZ ℓ x₀ z)) ∂(D x₀))) x₀
    exact hm
  have hgD := hStand.integrable_gradX x₀ (hStand.prob_D x₀)
  have hgzD := hStand.integrable_gradZ x₀ (hStand.prob_D x₀)
  have hsum : HasGradientAt (fun x ↦
        lam ^ n * expectedLoss ℓ pPrev x + (1 - lam ^ n) * performativeRisk ℓ D x)
      (lam ^ n • ∫ z, gradX ℓ x₀ z ∂pPrev +
        (1 - lam ^ n) • ∫ z, (gradX ℓ x₀ z + A.adjoint (gradZ ℓ x₀ z)) ∂(D x₀)) x₀ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
    exact hf1.add hf2
  rw [← heq] at hsum
  have hgrad_eq : lam ^ n • ∫ z, gradX ℓ x₀ z ∂pPrev +
      (1 - lam ^ n) • ∫ z, (gradX ℓ x₀ z + A.adjoint (gradZ ℓ x₀ z)) ∂(D x₀) =
      ∫ z, gradX ℓ x₀ z ∂(transitionIter lam D n pPrev x₀) +
        (1 - lam ^ n) • A.adjoint (∫ z, gradZ ℓ x₀ z ∂(D x₀)) := by
    rw [integral_transitionIter hlam₀ hlam₁ n (hStand.integrable_gradX x₀ hpPrev) hgD,
      integral_add hgD (A.adjoint.integrable_comp hgzD), smul_add,
      ContinuousLinearMap.integral_comp_comm _ hgzD]
    abel
  rwa [← hgrad_eq]

/-- Gradient formula `gradient (foEpochRisk lam D n pPrev ℓ) x`. -/
theorem gradient_foEpochRisk [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hLS : IsLocationScaleFamily D P A) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (n : ℕ) {pPrev : Measure Z} (hpPrev : IsFiniteFirstMomentProb pPrev) (x : E) :
    gradient (foEpochRisk lam D n pPrev ℓ) x =
      ∫ z, gradX ℓ x z ∂(transitionIter lam D n pPrev x) +
        (1 - lam ^ n) • A.adjoint (∫ z, gradZ ℓ x z ∂(D x)) :=
  (hasGradientAt_foEpochRisk hStand hLS hlam₀ hlam₁ n hpPrev x).gradient

end GradientEstimator

/-! ### 2. Algorithm 2 trajectory and constructive Markov-kernel path law -/

section TrajectoryAndLaw

universe u_fo
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- History space `(z₁, ..., z_T)` of noise realizations up to epoch `T` for Algorithm 2. -/
@[expose, nolint defsWithUnderscore] def foHistSpace (Z : Type u_fo) : ℕ → Type u_fo
  | 0 => PUnit.{u_fo + 1}
  | T + 1 => foHistSpace Z T × Z

/-- Definitional unfolding of `foHistSpace` at `0`. -/
theorem foHistSpace_zero (Z : Type u_fo) : foHistSpace Z 0 = PUnit.{u_fo + 1} := rfl

/-- Definitional unfolding of `foHistSpace` at `T + 1`. -/
theorem foHistSpace_succ (Z : Type u_fo) (T : ℕ) :
    foHistSpace Z (T + 1) = (foHistSpace Z T × Z) := rfl

/-- Canonical measurable space on `foHistSpace Z T`. -/
@[nolint defsWithUnderscore]
instance instMeasurableSpaceFoHistSpace {Z : Type u_fo} [MeasurableSpace Z] :
    (T : ℕ) → MeasurableSpace (foHistSpace Z T)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u_fo + 1})
  | T + 1 =>
    let _ : MeasurableSpace (foHistSpace Z T) := instMeasurableSpaceFoHistSpace T
    inferInstanceAs (MeasurableSpace (foHistSpace Z T × Z))

/-- Deterministic recursion for Algorithm 2 iterates `(x_t, p_{t-1})` indexed by `k : ℕ` where
`k = 0` gives `(x₁, p₀)` and epoch step `k ↦ k + 1` updates using `η (k + 1)` and `n (k + 1)`:
`foState X lam D A ℓ η n x₁ p₀ T ω = (x_{T+1}, p_T)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def foState [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z)
    (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) :
    (T : ℕ) → foHistSpace Z T → E × Measure Z
  | 0, _ => (x₁, p₀)
  | T + 1, ω =>
    let st := foState X lam D A ℓ η n x₁ p₀ T ω.1
    let pCur := transitionIter lam D (n (T + 1)) st.2 st.1
    let xNext := projSet X (st.1 - η (T + 1) • foGradEst lam (n (T + 1)) A ℓ st.1 ω.2)
    (xNext, pCur)

/-- Algorithm 2 decision iterate `x_{t}` (`foIter ... (t - 1) ω`, so `foIter ... 0 _ = x₁`,
`foIter ... 1 (_, z₁) = x₂`, etc.). -/
@[expose, nolint defsWithUnderscore]
noncomputable def foIter [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z)
    (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z)
    (T : ℕ) (ω : foHistSpace Z T) : E :=
  (foState X lam D A ℓ η n x₁ p₀ T ω).1

/-- Algorithm 2 distribution state `p_t` (`foDist ... 0 _ = p₀`,
`foDist ... (T + 1) (ω, z) = transitionIter lam D (n (T + 1)) (foDist ... T ω) ...`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def foDist [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z)
    (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z)
    (T : ℕ) (ω : foHistSpace Z T) : Measure Z :=
  (foState X lam D A ℓ η n x₁ p₀ T ω).2

/-- Initial decision iterate `foIter ... 0 ω = x₁`. -/
@[simp, grind =]
theorem foIter_zero [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (ω : foHistSpace Z 0) :
    foIter X lam D A ℓ η n x₁ p₀ 0 ω = x₁ := rfl

/-- Initial distribution `foDist ... 0 ω = p₀`. -/
@[simp, grind =]
theorem foDist_zero [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (ω : foHistSpace Z 0) :
    foDist X lam D A ℓ η n x₁ p₀ 0 ω = p₀ := rfl

/-- Successor recurrence for `foIter`:
`x_{T+2} = projSet X (x_{T+1} - η (T + 1) • foGradEst lam (n (T + 1)) A ℓ x_{T+1} z_{T+1})`. -/
theorem foIter_succ [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) (ω : foHistSpace Z T) (z : Z) :
    foIter X lam D A ℓ η n x₁ p₀ (T + 1) (ω, z) =
      projSet X (foIter X lam D A ℓ η n x₁ p₀ T ω -
        η (T + 1) • foGradEst lam (n (T + 1)) A ℓ (foIter X lam D A ℓ η n x₁ p₀ T ω) z) := rfl

/-- Successor recurrence for `foDist`:
`p_{T+1} = transitionIter lam D (n (T + 1)) p_T x_{T+1}` (independent of `z`). -/
theorem foDist_succ [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) (ω : foHistSpace Z T) (z : Z) :
    foDist X lam D A ℓ η n x₁ p₀ (T + 1) (ω, z) =
      transitionIter lam D (n (T + 1))
        (foDist X lam D A ℓ η n x₁ p₀ T ω) (foIter X lam D A ℓ η n x₁ p₀ T ω) := rfl

/-- The distribution `p_{T+1}` depends only on the history `ω : foHistSpace Z T` before drawing
`z_{T+1}`; we expose it directly as `foNextDist`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def foNextDist [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z)
    (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z)
    (T : ℕ) (ω : foHistSpace Z T) : Measure Z :=
  transitionIter lam D (n (T + 1))
    (foDist X lam D A ℓ η n x₁ p₀ T ω) (foIter X lam D A ℓ η n x₁ p₀ T ω)

/-- Definitional unfolding of `foNextDist`. -/
theorem foNextDist_def [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) (ω : foHistSpace Z T) :
    foNextDist X lam D A ℓ η n x₁ p₀ T ω =
      transitionIter lam D (n (T + 1))
        (foDist X lam D A ℓ η n x₁ p₀ T ω) (foIter X lam D A ℓ η n x₁ p₀ T ω) := rfl

/-- `foDist ... (T + 1) (ω, z) = foNextDist ... T ω`. -/
@[simp, grind =]
theorem foDist_succ_eq_foNextDist [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] (X : Set E) (lam : ℝ) (D : E → Measure Z)
    (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ)
    (ω : foHistSpace Z T) (z : Z) :
    foDist X lam D A ℓ η n x₁ p₀ (T + 1) (ω, z) = foNextDist X lam D A ℓ η n x₁ p₀ T ω := rfl

/-- All iterates `foIter ... T ω` with `T ≥ 1` lie in `X`, and if `x₁ ∈ X` then all iterates
`T ≥ 0` lie in `X`. -/
theorem foIter_mem [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (lam : ℝ) (D : E → Measure Z) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (η : ℕ → ℝ) (n : ℕ → ℕ)
    {x₁ : E} (hx₁ : x₁ ∈ X) (p₀ : Measure Z) :
    ∀ (T : ℕ) (ω : foHistSpace Z T), foIter X lam D A ℓ η n x₁ p₀ T ω ∈ X
  | 0, _ => hx₁
  | _ + 1, _ => projSet_mem hXne hXcl hXconv _

/-- Every distribution `foDist ... T ω` along Algorithm 2 satisfies `IsFiniteFirstMomentProb`. -/
theorem isFiniteFirstMomentProb_foDist [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [OpensMeasurableSpace Z] {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {D : E → Measure Z}
    (hD : ∀ x : E, IsFiniteFirstMomentProb (D x)) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (X : Set E)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀) :
    ∀ (T : ℕ) (ω : foHistSpace Z T), IsFiniteFirstMomentProb (foDist X lam D A ℓ η n x₁ p₀ T ω)
  | 0, _ => hp₀
  | T + 1, ω => isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁ (n (T + 1))
      (isFiniteFirstMomentProb_foDist hlam₀ hlam₁ hD A ℓ X η n x₁ hp₀ T ω.1)
      (hD (foIter X lam D A ℓ η n x₁ p₀ T ω.1))

/-- Every next-step sampling distribution `foNextDist ... T ω` satisfies
`IsFiniteFirstMomentProb`. -/
theorem isFiniteFirstMomentProb_foNextDist [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [OpensMeasurableSpace Z] {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {D : E → Measure Z}
    (hD : ∀ x : E, IsFiniteFirstMomentProb (D x)) (A : E →L[ℝ] Z) (ℓ : E → Z → ℝ) (X : Set E)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (T : ℕ) (ω : foHistSpace Z T) :
    IsFiniteFirstMomentProb (foNextDist X lam D A ℓ η n x₁ p₀ T ω) :=
  isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁ (n (T + 1))
    (isFiniteFirstMomentProb_foDist hlam₀ hlam₁ hD A ℓ X η n x₁ hp₀ T ω)
    (hD (foIter X lam D A ℓ η n x₁ p₀ T ω))

/-- Joint continuity of `(x, z) ↦ foGradEst lam n A ℓ x z` under `StandingAssumptions`. -/
private lemma continuous_foGradEst_uncurry [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    {L β ξ γ : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ) (lam : ℝ) (n : ℕ)
    (A : E →L[ℝ] Z) :
    Continuous (fun q : E × Z ↦ foGradEst lam n A ℓ q.1 q.2) := by
  have hgrad_cont : Continuous (gradient (jointLoss ℓ)) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨β, hStand.beta_nonneg⟩) fun p₁ p₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hStand.lip_gradient_jointLoss p₁ p₂).continuous
  have htoLp : Continuous (fun q : E × Z ↦ WithLp.toLp 2 q) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E Z).symm.continuous
  have hfst : Continuous (fun q : E × Z ↦ gradX ℓ q.1 q.2) := by
    have heq : (fun q : E × Z ↦ gradX ℓ q.1 q.2) =
        fun q ↦ (gradient (jointLoss ℓ) (WithLp.toLp 2 q)).fst := by
      ext q; rw [gradient_jointLoss_eq (hStand.differentiable_jointLoss _), WithLp.toLp_fst]
    rw [heq]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E Z).continuous.fst).comp
      (hgrad_cont.comp htoLp)
  have hsnd : Continuous (fun q : E × Z ↦ gradZ ℓ q.1 q.2) := by
    have heq : (fun q : E × Z ↦ gradZ ℓ q.1 q.2) =
        fun q ↦ (gradient (jointLoss ℓ) (WithLp.toLp 2 q)).snd := by
      ext q; rw [gradient_jointLoss_eq (hStand.differentiable_jointLoss _), WithLp.toLp_snd]
    rw [heq]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E Z).continuous.snd).comp
      (hgrad_cont.comp htoLp)
  exact hfst.add (continuous_const.smul (A.adjoint.continuous.comp hsnd))

end TrajectoryAndLaw

section TrajectoryMeasurability

/-- Measurability of `D : E → Measure Z` for a location-scale family `D(x) = P.map (· + A x)`. -/
theorem measurable_D_of_isLocationScaleFamily {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {D : E → Measure Z} {P : Measure Z} {A : E →L[ℝ] Z}
    (hLS : IsLocationScaleFamily D P A) : Measurable D := by
  have _ := (isLocationScaleFamily_iff.mp hLS).1
  have hD_eq : D = fun x ↦ P.map (fun ζ ↦ ζ + A x) := funext (isLocationScaleFamily_iff.mp hLS).2.2
  rw [hD_eq]
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hadd : Measurable (fun q : E × Z ↦ q.2 + A q.1) :=
    measurable_snd.add (A.continuous.measurable.comp measurable_fst)
  have hpre : MeasurableSet {q : E × Z | q.2 + A q.1 ∈ s} := hadd hs
  have hcoe : (fun x : E ↦ P.map (fun ζ ↦ ζ + A x) s) =
      fun x ↦ P (Prod.mk x ⁻¹' {q : E × Z | q.2 + A q.1 ∈ s}) := by
    ext x
    rw [Measure.map_apply (measurable_id'.add_const (A x)) hs]
    rfl
  rw [hcoe]
  exact measurable_measure_prodMk_left hpre

/-- Measurability of `transitionIter lam D n p x` in `(p, x)`. -/
private lemma measurable_transitionIter_pair {E' Z : Type*} [MeasurableSpace E'] [MeasurableSpace Z]
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {D : E' → Measure Z} (hD : Measurable D)
    (n : ℕ) :
    Measurable (fun q : Measure Z × E' ↦ transitionIter lam D n q.1 q.2) := by
  have heq : (fun q : Measure Z × E' ↦ transitionIter lam D n q.1 q.2) =
      fun q ↦ ENNReal.ofReal (lam ^ n) • q.1 + ENNReal.ofReal (1 - lam ^ n) • D q.2 := by
    ext q; rw [transitionIter_eq_closedForm hlam₀ hlam₁]
  rw [heq]
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hfn : (fun q : Measure Z × E' ↦
      (ENNReal.ofReal (lam ^ n) • q.1 + ENNReal.ofReal (1 - lam ^ n) • D q.2) s) =
      fun q ↦ ENNReal.ofReal (lam ^ n) * q.1 s + ENNReal.ofReal (1 - lam ^ n) * D q.2 s := by
    ext q; simp [add_apply, smul_apply, smul_eq_mul]
  rw [hfn]
  have hm1 : Measurable (fun q : Measure Z × E' ↦ ENNReal.ofReal (lam ^ n) * q.1 s) :=
    measurable_const.mul ((Measure.measurable_coe hs).comp measurable_fst)
  have hm2 : Measurable (fun q : Measure Z × E' ↦ ENNReal.ofReal (1 - lam ^ n) * D q.2 s) :=
    measurable_const.mul ((Measure.measurable_coe hs).comp (hD.comp measurable_snd))
  exact hm1.add hm2

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Joint measurability of `foIter ... T` and `foDist ... T` when `D` is measurable. -/
theorem measurable_foIter_and_foDist [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) :
    ∀ T : ℕ, Measurable (foIter X lam D A ℓ η n x₁ p₀ T) ∧
      Measurable (foDist X lam D A ℓ η n x₁ p₀ T)
  | 0 => ⟨measurable_const, measurable_const⟩
  | T + 1 => by
    obtain ⟨hx_m, hp_m⟩ := measurable_foIter_and_foDist hXne hXcl hXconv hStand hDmeas
      hlam₀ hlam₁ A η n x₁ p₀ T
    have hproj : Measurable (projSet X) := measurable_projSet hXne hXcl hXconv
    have hgrad_c : Continuous (fun q : E × Z ↦ foGradEst lam (n (T + 1)) A ℓ q.1 q.2) :=
      continuous_foGradEst_uncurry hStand lam (n (T + 1)) A
    have hx_next : Measurable (foIter X lam D A ℓ η n x₁ p₀ (T + 1)) := by
      have hcont_step : Continuous (fun q : E × Z ↦ q.1 - η (T + 1) •
          foGradEst lam (n (T + 1)) A ℓ q.1 q.2) :=
        continuous_fst.sub (continuous_const.smul hgrad_c)
      have hmeas_step : Measurable (fun q : E × Z ↦ q.1 - η (T + 1) •
          foGradEst lam (n (T + 1)) A ℓ q.1 q.2) := hcont_step.measurable
      have heq : foIter X lam D A ℓ η n x₁ p₀ (T + 1) =
          fun ω : foHistSpace Z (T + 1) ↦ projSet X ((fun q : E × Z ↦
            q.1 - η (T + 1) • foGradEst lam (n (T + 1)) A ℓ q.1 q.2)
              (foIter X lam D A ℓ η n x₁ p₀ T ω.1, ω.2)) :=
        funext fun ω ↦ foIter_succ X lam D A ℓ η n x₁ p₀ T ω.1 ω.2
      rw [heq]
      have hfst_m : Measurable (fun ω : foHistSpace Z (T + 1) ↦
          foIter X lam D A ℓ η n x₁ p₀ T ω.1) := hx_m.comp measurable_fst
      have hpair : Measurable (fun ω : foHistSpace Z (T + 1) ↦
          (foIter X lam D A ℓ η n x₁ p₀ T ω.1, ω.2)) := hfst_m.prodMk measurable_snd
      exact hproj.comp (hmeas_step.comp hpair)
    have hp_next : Measurable (foDist X lam D A ℓ η n x₁ p₀ (T + 1)) := by
      have hpair : Measurable (fun ω : foHistSpace Z (T + 1) ↦
          (foDist X lam D A ℓ η n x₁ p₀ T ω.1, foIter X lam D A ℓ η n x₁ p₀ T ω.1)) :=
        (hp_m.comp measurable_fst).prodMk (hx_m.comp measurable_fst)
      exact (measurable_transitionIter_pair hlam₀ hlam₁ hDmeas (n (T + 1))).comp hpair
    exact ⟨hx_next, hp_next⟩

/-- Measurability of `foIter ... T`. -/
theorem measurable_foIter [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) :
    Measurable (foIter X lam D A ℓ η n x₁ p₀ T) :=
  (measurable_foIter_and_foDist hXne hXcl hXconv hStand hDmeas hlam₀ hlam₁ A η n x₁ p₀ T).1

/-- Measurability of `foDist ... T`. -/
theorem measurable_foDist [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) :
    Measurable (foDist X lam D A ℓ η n x₁ p₀ T) :=
  (measurable_foIter_and_foDist hXne hXcl hXconv hStand hDmeas hlam₀ hlam₁ A η n x₁ p₀ T).2

/-- Measurability of `foNextDist ... T`. -/
theorem measurable_foNextDist [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) :
    Measurable (foNextDist X lam D A ℓ η n x₁ p₀ T) := by
  have hx := measurable_foIter hXne hXcl hXconv hStand hDmeas hlam₀ hlam₁ A η n x₁ p₀ T
  have hp := measurable_foDist hXne hXcl hXconv hStand hDmeas hlam₀ hlam₁ A η n x₁ p₀ T
  exact (measurable_transitionIter_pair hlam₀ hlam₁ hDmeas (n (T + 1))).comp (hp.prodMk hx)

/-- Step transition kernel sampling `z_{T+1} ~ foNextDist ... T ω` given history
`ω : foHistSpace Z T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def foStepKernel [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (X : Set E) (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (L β ξ γ : ℝ)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) :
    Kernel (foHistSpace Z T) Z where
  toFun := foNextDist X lam D A ℓ η n x₁ p₀ T
  measurable' := measurable_foNextDist hXne hXcl hXconv hStand hDmeas hlam₀ hlam₁ A η n x₁ p₀ T

/-- Pointwise evaluation of `foStepKernel`. -/
@[simp, grind =]
theorem foStepKernel_apply [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (X : Set E) (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (L β ξ γ : ℝ)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) (ω : foHistSpace Z T) :
    (foStepKernel X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas
      lam hlam₀ hlam₁ A η n x₁ p₀ T) ω =
      foNextDist X lam D A ℓ η n x₁ p₀ T ω := rfl

/-- `foStepKernel` is a Markov kernel whenever `p₀` and all `D x` satisfy
`IsFiniteFirstMomentProb`. -/
theorem isMarkovKernel_foStepKernel [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (T : ℕ) :
    IsMarkovKernel (foStepKernel X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas
      lam hlam₀ hlam₁ A η n x₁ p₀ T) :=
  ⟨fun ω ↦ (isFiniteFirstMomentProb_foNextDist hlam₀ hlam₁ hStand.prob_D A ℓ X η n x₁
    hp₀ T ω).isProbabilityMeasure⟩

/-- Constructive joint probability law on `foHistSpace Z T` of the first `T` draws
`(z₁, ..., z_T)` generated by Algorithm 2 via `Measure.compProd`. -/
@[expose, nolint defsWithUnderscore] noncomputable def foPathLaw [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (X : Set E) (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (L β ξ γ : ℝ)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) :
    (T : ℕ) → Measure (foHistSpace Z T)
  | 0 => Measure.dirac PUnit.unit
  | T + 1 =>
    foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T ⊗ₘ
      foStepKernel X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T

/-- `foPathLaw ... 0` is `Measure.dirac PUnit.unit`. -/
theorem foPathLaw_zero [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z]
    (X : Set E) (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (L β ξ γ : ℝ)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) :
    foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ 0 =
      Measure.dirac PUnit.unit := rfl

/-- `foPathLaw ... (T + 1) = foPathLaw ... T ⊗ₘ foStepKernel ... T`. -/
theorem foPathLaw_succ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z]
    (X : Set E) (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (L β ξ γ : ℝ)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (T : ℕ) :
    foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ (T + 1) =
      foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T ⊗ₘ
        foStepKernel X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T :=
  rfl

/-- Every `foPathLaw ... T` is a probability measure. -/
theorem isProbabilityMeasure_foPathLaw [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀) :
    ∀ T : ℕ, IsProbabilityMeasure
      (foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T)
  | 0 => by
      rw [foPathLaw_zero]
      exact Measure.dirac.isProbabilityMeasure
  | T + 1 => by
      have _ : IsProbabilityMeasure
          (foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T) :=
        isProbabilityMeasure_foPathLaw hXne hXcl hXconv hStand hDmeas hlam₀ hlam₁ A η n
          x₁ hp₀ T
      have _ : IsMarkovKernel
          (foStepKernel X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n
            x₁ p₀ T) :=
        isMarkovKernel_foStepKernel hXne hXcl hXconv hStand hDmeas hlam₀ hlam₁ A η n
          x₁ hp₀ T
      have hprob : IsProbabilityMeasure
          (foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T ⊗ₘ
            foStepKernel X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n
              x₁ p₀ T) :=
        inferInstance
      rw [foPathLaw_succ]
      exact hprob

/-- Integrability of `‖foIter ... T ω - x*‖^2` under `foPathLaw ... T` when `X` is bounded
(e.g. a decision set) and `x₁, x* ∈ X`. -/
theorem integrable_norm_foIter_sub_sq [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Z] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} {r R : ℝ} (hX : IsDecisionSet X r R)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) {x₁ xStar : E} (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀) (T : ℕ) :
    Integrable (fun ω ↦ ‖foIter X lam D A ℓ η n x₁ p₀ T ω - xStar‖ ^ 2)
      (foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand hDmeas
        lam hlam₀ hlam₁ A η n x₁ p₀ T) := by
  have _ := isProbabilityMeasure_foPathLaw hX.nonempty hX.isClosed hX.convex hStand hDmeas
    hlam₀ hlam₁ A η n x₁ hp₀ T
  have hm := measurable_foIter hX.nonempty hX.isClosed hX.convex hStand hDmeas
    hlam₀ hlam₁ A η n x₁ p₀ T
  refine Integrable.of_bound
    (((hm.sub_const xStar).norm.pow_const 2).aestronglyMeasurable)
    ((2 * R) ^ 2) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hmem := foIter_mem hX.nonempty hX.isClosed hX.convex lam D A ℓ η n hx₁ p₀ T ω
  exact pow_le_pow_left₀ (norm_nonneg _) (hX.norm_sub_le_two_mul hmem hxStar) 2


/-- Tower-property expectation identity for `foPathLaw ... (T + 1)`:
`∫ ω, F ω ∂foPathLaw ... (T + 1) = ∫ ω₀, (∫ z, F (ω₀, z) ∂foNextDist ... T ω₀) ∂foPathLaw ... T`.
-/
theorem integral_foPathLaw_succ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Z] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z]
    {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hDmeas : Measurable D)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z)
    (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀)
    (T : ℕ) {F : foHistSpace Z (T + 1) → ℝ}
    (hF : Integrable F (foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas
      lam hlam₀ hlam₁ A η n x₁ p₀ (T + 1))) :
    (∫ ω, F ω ∂foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas
      lam hlam₀ hlam₁ A η n x₁ p₀ (T + 1)) =
      ∫ ω₀, (∫ z, F (ω₀, z) ∂foNextDist X lam D A ℓ η n x₁ p₀ T ω₀)
        ∂foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas
          lam hlam₀ hlam₁ A η n x₁ p₀ T := by
  have _ := isProbabilityMeasure_foPathLaw hXne hXcl hXconv hStand hDmeas
    hlam₀ hlam₁ A η n x₁ hp₀ T
  have _ := isMarkovKernel_foStepKernel hXne hXcl hXconv hStand hDmeas
    hlam₀ hlam₁ A η n x₁ hp₀ T
  change (∫ ω : foHistSpace Z T × Z, F ω
      ∂(foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T ⊗ₘ
        foStepKernel X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas
          lam hlam₀ hlam₁ A η n x₁ p₀ T)) = _
  change Integrable F
      (foPathLaw X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas lam hlam₀ hlam₁ A η n x₁ p₀ T ⊗ₘ
        foStepKernel X hXne hXcl hXconv ℓ D L β ξ γ hStand hDmeas
          lam hlam₀ hlam₁ A η n x₁ p₀ T) at hF
  exact Measure.integral_compProd hF

end TrajectoryMeasurability

/-! ### 3. Assumption 6 (finite gradient variance) and Lemma 4 -/

section FiniteVariance

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]

/-- **Assumption 6 (`a:finite_variance`)**: along the Algorithm 2 trajectory driven by
`(X, lam, D, A, ℓ, η, n, x₁, p₀)`, the first-order gradient estimator `foGradEst` at epoch
`t = T + 1` has conditional variance `≤ σ^2` (`0 < σ`) under every realized epoch distribution
`p_t = foNextDist X lam D A ℓ η n x₁ p₀ T ω` and for all `x ∈ X`. -/
@[nolint defsWithUnderscore]
def HasFiniteGradVariance (X : Set E) (lam : ℝ) (D : E → Measure Z) (A : E →L[ℝ] Z)
    (ℓ : E → Z → ℝ) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ (T : ℕ) (ω : foHistSpace Z T) (x : E), x ∈ X →
    ∫ z, ‖foGradEst lam (n (T + 1)) A ℓ x z -
      foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω) x‖ ^ 2
      ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω) ≤ σ ^ 2

/-- Definitional unfolding of `HasFiniteGradVariance`. -/
theorem hasFiniteGradVariance_def (X : Set E) (lam : ℝ) (D : E → Measure Z) (A : E →L[ℝ] Z)
    (ℓ : E → Z → ℝ) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) (p₀ : Measure Z) (σ : ℝ) :
    HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ σ ↔
      0 < σ ∧ ∀ (T : ℕ) (ω : foHistSpace Z T) (x : E), x ∈ X →
        ∫ z, ‖foGradEst lam (n (T + 1)) A ℓ x z -
          foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω) x‖ ^ 2
          ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω) ≤ σ ^ 2 := Iff.rfl

/-- Equivalence characterization of `HasFiniteGradVariance`. -/
theorem hasFiniteGradVariance_iff {X : Set E} {lam : ℝ} {D : E → Measure Z} {A : E →L[ℝ] Z}
    {ℓ : E → Z → ℝ} {η : ℕ → ℝ} {n : ℕ → ℕ} {x₁ : E} {p₀ : Measure Z} {σ : ℝ} :
    HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ σ ↔
      0 < σ ∧ ∀ (T : ℕ) (ω : foHistSpace Z T) (x : E), x ∈ X →
        ∫ z, ‖foGradEst lam (n (T + 1)) A ℓ x z -
          foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω) x‖ ^ 2
          ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω) ≤ σ ^ 2 := Iff.rfl

/-- Positivity extractor for `HasFiniteGradVariance`. -/
theorem HasFiniteGradVariance.sigma_pos {X : Set E} {lam : ℝ} {D : E → Measure Z}
    {A : E →L[ℝ] Z} {ℓ : E → Z → ℝ} {η : ℕ → ℝ} {n : ℕ → ℕ} {x₁ : E} {p₀ : Measure Z}
    {σ : ℝ} (h : HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ σ) : 0 < σ := h.1

/-- Variance bound extractor for `HasFiniteGradVariance`. -/
theorem HasFiniteGradVariance.variance_le {X : Set E} {lam : ℝ} {D : E → Measure Z}
    {A : E →L[ℝ] Z} {ℓ : E → Z → ℝ} {η : ℕ → ℝ} {n : ℕ → ℕ} {x₁ : E} {p₀ : Measure Z}
    {σ : ℝ} (h : HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ σ)
    (T : ℕ) (ω : foHistSpace Z T) {x : E} (hx : x ∈ X) :
    ∫ z, ‖foGradEst lam (n (T + 1)) A ℓ x z -
      foExpectedGrad lam (n (T + 1)) A ℓ (foNextDist X lam D A ℓ η n x₁ p₀ T ω) x‖ ^ 2
      ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω) ≤ σ ^ 2 :=
  h.2 T ω x hx

/-- Uniform variance bounds over all finite-first-moment measures imply trajectory-wise
`HasFiniteGradVariance`. -/
theorem hasFiniteGradVariance_of_uniform [OpensMeasurableSpace Z]
    {X : Set E} {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {D : E → Measure Z} (hD : ∀ x : E, IsFiniteFirstMomentProb (D x))
    {A : E →L[ℝ] Z} {ℓ : E → Z → ℝ} (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀) {σ : ℝ} (hσ : 0 < σ)
    (hunif : ∀ p : Measure Z, IsFiniteFirstMomentProb p → ∀ m : ℕ, ∀ x ∈ X,
      ∫ z, ‖foGradEst lam m A ℓ x z - foExpectedGrad lam m A ℓ p x‖ ^ 2 ∂p ≤ σ ^ 2) :
    HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ σ :=
  ⟨hσ, fun T ω x hx ↦
    hunif _ (isFiniteFirstMomentProb_foNextDist hlam₀ hlam₁ hD A ℓ X η n x₁ hp₀ T ω)
      (n (T + 1)) x hx⟩

/-- **Lemma 4 (`lem:sufficient_variance`)**: if the partial gradient variances under `p` are
bounded by `s₁^2` and `s₂^2` (`0 ≤ s₁, s₂`), then the variance of `foGradEst` under `p` is bounded
by `2 * (s₁^2 + ‖A‖^2 * s₂^2)`. -/
theorem sufficient_variance_foGradEst [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (n : ℕ) (A : E →L[ℝ] Z) {p : Measure Z} (hp : IsFiniteFirstMomentProb p) (x : E)
    {s₁ s₂ : ℝ} (_hs₁ : 0 ≤ s₁) (_hs₂ : 0 ≤ s₂)
    (hvarX : ∫ z, ‖gradX ℓ x z - ∫ z', gradX ℓ x z' ∂p‖ ^ 2 ∂p ≤ s₁ ^ 2)
    (hvarZ : ∫ z, ‖gradZ ℓ x z - ∫ z', gradZ ℓ x z' ∂p‖ ^ 2 ∂p ≤ s₂ ^ 2) :
    ∫ z, ‖foGradEst lam n A ℓ x z - foExpectedGrad lam n A ℓ p x‖ ^ 2 ∂p ≤
      2 * (s₁ ^ 2 + ‖A‖ ^ 2 * s₂ ^ 2) := by
  have _ := hp.isProbabilityMeasure
  set mx := ∫ z', gradX ℓ x z' ∂p
  set mz := ∫ z', gradZ ℓ x z' ∂p
  have hwt₀ : 0 ≤ 1 - lam ^ n := sub_nonneg.mpr (pow_le_one₀ hlam₀ hlam₁)
  have hwt₁ : 1 - lam ^ n ≤ 1 := sub_le_self 1 (pow_nonneg hlam₀ n)
  have hgx_int := hStand.integrable_gradX x hp
  have hgz_int := hStand.integrable_gradZ x hp
  have hf_int : Integrable (fun z ↦ ‖gradX ℓ x z - mx‖ ^ 2) p := by
    refine Integrable.of_bound
      ((hgx_int.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
      ((2 * L) ^ 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hmx_norm : ‖mx‖ ≤ L := by
      calc ‖∫ z', gradX ℓ x z' ∂p‖ ≤ ∫ z', ‖gradX ℓ x z'‖ ∂p := norm_integral_le_integral_norm _
        _ ≤ ∫ _z', L ∂p := integral_mono hgx_int.norm (integrable_const L)
            (fun z' ↦ norm_gradX_le hStand.L_nonneg hStand.lip_jointLoss x z')
        _ = L := by rw [integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans
        (by linarith [norm_gradX_le hStand.L_nonneg hStand.lip_jointLoss x z])) 2
  have hz_int : Integrable (fun z ↦ ‖gradZ ℓ x z - mz‖ ^ 2) p := by
    refine Integrable.of_bound
      ((hgz_int.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
      ((2 * L) ^ 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hmz_norm : ‖mz‖ ≤ L := by
      calc ‖∫ z', gradZ ℓ x z' ∂p‖ ≤ ∫ z', ‖gradZ ℓ x z'‖ ∂p := norm_integral_le_integral_norm _
        _ ≤ ∫ _z', L ∂p := integral_mono hgz_int.norm (integrable_const L)
            (fun z' ↦ norm_gradZ_le hStand.L_nonneg hStand.lip_jointLoss x z')
        _ = L := by rw [integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans
        (by linarith [norm_gradZ_le hStand.L_nonneg hStand.lip_jointLoss x z])) 2
  have hfo_eq : ∀ z : Z, foGradEst lam n A ℓ x z - foExpectedGrad lam n A ℓ p x =
      (gradX ℓ x z - mx) + (1 - lam ^ n) • A.adjoint (gradZ ℓ x z - mz) := fun z ↦ by
    rw [foGradEst_def, foExpectedGrad_eq hStand lam n A hp x]
    simp only [map_sub, smul_sub]
    abel
  have hpt : ∀ z : Z, ‖foGradEst lam n A ℓ x z - foExpectedGrad lam n A ℓ p x‖ ^ 2 ≤
      2 * (‖gradX ℓ x z - mx‖ ^ 2 + ‖A‖ ^ 2 * ‖gradZ ℓ x z - mz‖ ^ 2) := fun z ↦ by
    rw [hfo_eq z]
    have hsum : ‖(gradX ℓ x z - mx) + (1 - lam ^ n) • A.adjoint (gradZ ℓ x z - mz)‖ ≤
        ‖gradX ℓ x z - mx‖ + ‖A‖ * ‖gradZ ℓ x z - mz‖ := by
      refine (norm_add_le _ _).trans ?_
      have hsm : ‖(1 - lam ^ n) • A.adjoint (gradZ ℓ x z - mz)‖ ≤ ‖A‖ * ‖gradZ ℓ x z - mz‖ := by
        rw [norm_smul, Real.norm_of_nonneg hwt₀]
        have hA : ‖A.adjoint (gradZ ℓ x z - mz)‖ ≤ ‖A‖ * ‖gradZ ℓ x z - mz‖ := by
          simpa [LinearIsometryEquiv.norm_map] using A.adjoint.le_opNorm (gradZ ℓ x z - mz)
        exact (mul_le_mul_of_nonneg_left hA hwt₀).trans (mul_le_of_le_one_left (by positivity) hwt₁)
      exact add_le_add le_rfl hsm
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    have hid : (‖gradX ℓ x z - mx‖ + ‖A‖ * ‖gradZ ℓ x z - mz‖) ^ 2 ≤
        2 * (‖gradX ℓ x z - mx‖ ^ 2 + ‖A‖ ^ 2 * ‖gradZ ℓ x z - mz‖ ^ 2) := by
      nlinarith [sq_nonneg (‖gradX ℓ x z - mx‖ - ‖A‖ * ‖gradZ ℓ x z - mz‖)]
    exact hsq1.trans hid
  have hint_lhs :
      Integrable (fun z ↦ ‖foGradEst lam n A ℓ x z - foExpectedGrad lam n A ℓ p x‖ ^ 2) p := by
    refine Integrable.of_bound
      ((((continuous_foGradEst_right hStand hlam₀ hlam₁ n A x).aestronglyMeasurable.sub
        aestronglyMeasurable_const).norm).pow 2)
      ((2 * (L * (1 + ‖A‖))) ^ 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hm_norm : ‖foExpectedGrad lam n A ℓ p x‖ ≤ L * (1 + ‖A‖) := by
      rw [foExpectedGrad_def]
      calc ‖∫ z', foGradEst lam n A ℓ x z' ∂p‖
          ≤ ∫ z', ‖foGradEst lam n A ℓ x z'‖ ∂p := norm_integral_le_integral_norm _
        _ ≤ ∫ _z', L * (1 + ‖A‖) ∂p := integral_mono
            (integrable_foGradEst hStand hlam₀ hlam₁ n A hp x).norm (integrable_const _)
            (fun z' ↦ norm_foGradEst_le hlam₀ hlam₁ n A hStand.L_nonneg hStand.lip_jointLoss x z')
        _ = L * (1 + ‖A‖) := by rw [integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by
        linarith [norm_foGradEst_le hlam₀ hlam₁ n A hStand.L_nonneg hStand.lip_jointLoss x z])) 2
  have hint_rhs : Integrable (fun z ↦ 2 * (‖gradX ℓ x z - mx‖ ^ 2 +
      ‖A‖ ^ 2 * ‖gradZ ℓ x z - mz‖ ^ 2)) p :=
    (hf_int.add (hz_int.const_mul (‖A‖ ^ 2))).const_mul 2
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_add hf_int (hz_int.const_mul _),
    integral_const_mul] at hint_mono
  exact hint_mono.trans (by nlinarith [sq_nonneg ‖A‖, _hs₁, _hs₂])

/-- Orthogonal variance identity: for any integrable Hilbert-space random variable `Y` with mean
`m = E[Y]` under a probability measure `p`, `E‖Y - m‖² = E‖Y‖² - ‖m‖² ≤ E‖Y‖²`. -/
private lemma integral_norm_sub_sq_le_integral_norm_sq {Z' F : Type*} [MeasurableSpace Z']
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {p : Measure Z'} [IsProbabilityMeasure p] {Y : Z' → F}
    (hY : Integrable Y p) (hY2 : Integrable (fun z ↦ ‖Y z‖ ^ 2) p) :
    ∫ z, ‖Y z - ∫ z', Y z' ∂p‖ ^ 2 ∂p ≤ ∫ z, ‖Y z‖ ^ 2 ∂p := by
  set m := ∫ z', Y z' ∂p
  have hint_inner : Integrable (fun z ↦ ⟪Y z, m⟫_ℝ) p := by
    have heq : (fun z ↦ ⟪Y z, m⟫_ℝ) = fun z ↦ (innerSL ℝ m) (Y z) := by
      ext z; simp [real_inner_comm]
    rw [heq]; exact (innerSL ℝ m).integrable_comp hY
  have hid : ∫ z, ‖Y z - m‖ ^ 2 ∂p = ∫ z, ‖Y z‖ ^ 2 ∂p - ‖m‖ ^ 2 := by
    have heq : (fun z ↦ ‖Y z - m‖ ^ 2) =
        fun z ↦ (‖Y z‖ ^ 2 - 2 * ⟪Y z, m⟫_ℝ) + ‖m‖ ^ 2 := by
      ext z; rw [norm_sub_sq_real]
    have hsub : ∫ z, ‖Y z - m‖ ^ 2 ∂p =
        ∫ z, (‖Y z‖ ^ 2 - 2 * ⟪Y z, m⟫_ℝ) ∂p + ∫ _z, ‖m‖ ^ 2 ∂p := by
      rw [heq]
      exact integral_add (f := fun z ↦ ‖Y z‖ ^ 2 - 2 * ⟪Y z, m⟫_ℝ) (g := fun _ ↦ ‖m‖ ^ 2)
        (hY2.sub (hint_inner.const_mul 2)) (integrable_const _)
    rw [hsub, integral_sub hY2 (hint_inner.const_mul 2), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have hinner_eq : ∫ z, ⟪Y z, m⟫_ℝ ∂p = ‖m‖ ^ 2 := by
      have heq' : (fun z ↦ ⟪Y z, m⟫_ℝ) = fun z ↦ (innerSL ℝ m) (Y z) := by
        ext z; simp [real_inner_comm]
      rw [heq', ContinuousLinearMap.integral_comp_comm _ hY, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
    rw [hinner_eq]; ring
  rw [hid]
  exact sub_le_self _ (sq_nonneg _)

/-- Trajectory-level **Lemma 4 (`lem:sufficient_variance`)**: if partial gradient variances along
every realized epoch distribution `p_t = foNextDist X lam D A ℓ η n x₁ p₀ T ω` are bounded by
`s₁^2` and `s₂^2` with `0 < 2 * (s₁^2 + ‖A‖^2 * s₂^2)`, then `HasFiniteGradVariance` holds with
`σ = √(2 * (s₁^2 + ‖A‖^2 * s₂^2))`. -/
theorem hasFiniteGradVariance_of_sufficient_variance [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (A : E →L[ℝ] Z) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E) {p₀ : Measure Z}
    (hp₀ : IsFiniteFirstMomentProb p₀) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hσ_pos : 0 < 2 * (s₁ ^ 2 + ‖A‖ ^ 2 * s₂ ^ 2))
    (hvarX : ∀ (T : ℕ) (ω : foHistSpace Z T) (x : E), x ∈ X →
      ∫ z, ‖gradX ℓ x z - ∫ z', gradX ℓ x z' ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω)‖ ^ 2
        ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω) ≤ s₁ ^ 2)
    (hvarZ : ∀ (T : ℕ) (ω : foHistSpace Z T) (x : E), x ∈ X →
      ∫ z, ‖gradZ ℓ x z - ∫ z', gradZ ℓ x z' ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω)‖ ^ 2
        ∂(foNextDist X lam D A ℓ η n x₁ p₀ T ω) ≤ s₂ ^ 2) :
    HasFiniteGradVariance X lam D A ℓ η n x₁ p₀
      (Real.sqrt (2 * (s₁ ^ 2 + ‖A‖ ^ 2 * s₂ ^ 2))) := by
  refine ⟨Real.sqrt_pos.mpr hσ_pos, fun T ω x hx ↦ ?_⟩
  rw [Real.sq_sqrt hσ_pos.le]
  exact sufficient_variance_foGradEst hStand hlam₀ hlam₁ (n (T + 1)) A
    (isFiniteFirstMomentProb_foNextDist hlam₀ hlam₁ hStand.prob_D A ℓ X η n x₁ hp₀ T ω)
    x hs₁ hs₂ (hvarX T ω x hx) (hvarZ T ω x hx)

/-- Every `StandingAssumptions` instance with `0 < L` automatically satisfies Assumption 6
(`HasFiniteGradVariance`) with `σ = √(2 * (L ^ 2 + ‖A‖ ^ 2 * L ^ 2))`. -/
theorem hasFiniteGradVariance_of_standingAssumptions [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (_hLpos : 0 < L) {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (A : E →L[ℝ] Z) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E)
    {p₀ : Measure Z} (hp₀ : IsFiniteFirstMomentProb p₀) :
    HasFiniteGradVariance X lam D A ℓ η n x₁ p₀ (Real.sqrt (2 * (L ^ 2 + ‖A‖ ^ 2 * L ^ 2))) := by
  have hσ2 : 0 < 2 * (L ^ 2 + ‖A‖ ^ 2 * L ^ 2) := by positivity
  refine ⟨Real.sqrt_pos.mpr hσ2, fun T ω x _ ↦ ?_⟩
  set p := foNextDist X lam D A ℓ η n x₁ p₀ T ω
  have hp : IsFiniteFirstMomentProb p :=
    isFiniteFirstMomentProb_foNextDist hlam₀ hlam₁ hStand.prob_D A ℓ X η n x₁ hp₀ T ω
  have _ := hp.isProbabilityMeasure
  rw [Real.sq_sqrt hσ2.le]
  have hvarX : ∫ z, ‖gradX ℓ x z - ∫ z', gradX ℓ x z' ∂p‖ ^ 2 ∂p ≤ L ^ 2 := by
    have hgx := hStand.integrable_gradX x hp
    have hgx2 : Integrable (fun z ↦ ‖gradX ℓ x z‖ ^ 2) p :=
      Integrable.of_bound (hgx.aestronglyMeasurable.norm.pow 2) (L ^ 2) (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_gradX_le hStand.L_nonneg hStand.lip_jointLoss x z) 2)
    refine (integral_norm_sub_sq_le_integral_norm_sq hgx hgx2).trans ?_
    calc ∫ z, ‖gradX ℓ x z‖ ^ 2 ∂p ≤ ∫ _z, L ^ 2 ∂p :=
          integral_mono hgx2 (integrable_const _) fun z ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_gradX_le hStand.L_nonneg hStand.lip_jointLoss x z) 2
      _ = L ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hvarZ : ∫ z, ‖gradZ ℓ x z - ∫ z', gradZ ℓ x z' ∂p‖ ^ 2 ∂p ≤ L ^ 2 := by
    have hgz := hStand.integrable_gradZ x hp
    have hgz2 : Integrable (fun z ↦ ‖gradZ ℓ x z‖ ^ 2) p :=
      Integrable.of_bound (hgz.aestronglyMeasurable.norm.pow 2) (L ^ 2) (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_gradZ_le hStand.L_nonneg hStand.lip_jointLoss x z) 2)
    refine (integral_norm_sub_sq_le_integral_norm_sq hgz hgz2).trans ?_
    calc ∫ z, ‖gradZ ℓ x z‖ ^ 2 ∂p ≤ ∫ _z, L ^ 2 ∂p :=
          integral_mono hgz2 (integrable_const _) fun z ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_gradZ_le hStand.L_nonneg hStand.lip_jointLoss x z) 2
      _ = L ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  exact sufficient_variance_foGradEst hStand hlam₀ hlam₁ (n (T + 1)) A hp x hStand.L_nonneg
    hStand.L_nonneg hvarX hvarZ

end FiniteVariance

end Papers.arxiv_2204_08281
