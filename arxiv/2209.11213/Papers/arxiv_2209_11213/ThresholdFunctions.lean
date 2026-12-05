module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11213.SpecialFunctions
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Threshold Functions $H(\tau)$, $F_k(\tau)$, and $G_{\boldsymbol{\theta},\boldsymbol{\sigma}}$

This module formalizes the threshold characterization functions in Section IV of Banawan, Arafa,
and Seddik, *"Timely Multi-Process Estimation with Erasures"* (`arXiv:2209.11213v1`):

1. **Epoch CDF and Expected Waiting Time $H(\tau)$ and Inverse $H^{-1}$**:
   `epochCDF` (bridged to `(epochServiceMeasure K μ ε).real (Set.Iic τ)`), `epochWaitH`
   (Eq. (30)), derivative $H'(\tau) = F_{\tilde{Y}}(\tau)$, strict monotonicity, coercivity, and
   `epochWaitHInv`.
2. **Laplace Epoch Functional $F_k(\tau)$** (Eq. (31)):
   `epochLaplaceF`, derivative $F_k'(\tau) = -2\theta_k e^{-2\theta_k \tau} F_{\tilde{Y}}(\tau)$,
   integral representation, and strict bounds $0 < F_k(\tau) < 1$.
3. **Marginal Sum-MSE Function $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau)$ and Inverse
   $G^{-1}$**: `marginalMSEG`, `totalStationaryVar`, strict monotonicity, asymptotics, and
   `marginalMSEGInv`.

## Main declarations

* `Papers.arxiv_2209_11213.epochCDF`, `Papers.arxiv_2209_11213.epochCDF_eq_measureReal_Iic`:
  CDF of the epoch service time $\tilde{Y}$ and its measure-theoretic identity.
* `Papers.arxiv_2209_11213.epochWaitH`, `Papers.arxiv_2209_11213.epochWaitHInv`:
  expected threshold waiting time $H(\tau)$ and its inverse $H^{-1}(y)$.
* `Papers.arxiv_2209_11213.epochLaplaceF`: Laplace epoch functional $F_k(\tau)$.
* `Papers.arxiv_2209_11213.marginalMSEG`, `Papers.arxiv_2209_11213.totalStationaryVar`,
  `Papers.arxiv_2209_11213.marginalMSEGInv`: marginal sum-MSE function and its inverse.

## Source correspondence

* Section IV, Eq. (30) (, line 234): `epochWaitH`, `epochWaitH_eq_tsum_rho`,
  `epochWaitHInv`, `hasDerivAt_epochWaitH`, `strictMonoOn_epochWaitH`.
* Section IV, Eq. (31) (, line 237): `epochLaplaceF`, `epochLaplaceF_eq_tsum_rho`,
  `hasDerivAt_epochLaplaceF`.
* Section IV, Theorem 1 & Eq. (33) (lines 217–219, 259–266): `marginalMSEG`, `totalStationaryVar`,
  `marginalMSEGInv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Epoch CDF and Expected Waiting Time $H(\tau)$ -/

/-- The expected epoch waiting time function Eq. (30):
$H(\tau) = \sum_{n=0}^\infty p_{K, \epsilon}(n + K)\, \mathrm{erlangWaitTerm}(\mu, \tau, n + K)$. -/
def epochWaitH (K : ℕ) (μ ε τ : ℝ) : ℝ :=
  ∑' n : ℕ, negBinomWeight K ε n * erlangWaitTerm μ τ (n + K)

/-- Unfolding lemma for `epochWaitH`. -/
theorem epochWaitH_def (K : ℕ) (μ ε τ : ℝ) :
    epochWaitH K μ ε τ = ∑' n : ℕ, negBinomWeight K ε n * erlangWaitTerm μ τ (n + K) := by rfl

/-- Series representation of $H(\tau)$ indexed by total trial count $\rho \ge K$. -/
theorem epochWaitH_eq_tsum_rho (K : ℕ) (μ ε τ : ℝ) :
    epochWaitH K μ ε τ = ∑' ρ : ℕ, negBinomWeightRho K ε ρ * erlangWaitTerm μ τ ρ :=
  (tsum_negBinomWeightRho_mul K ε (fun ρ ↦ erlangWaitTerm μ τ ρ)).symm

/-- Cumulative distribution function of the total epoch service time $\tilde{Y}$:
$F_{\tilde{Y}}(\tau) = \sum_{n=0}^\infty p_{K, \epsilon}(n + K)\, \gamma(\mu \tau, n + K)$. -/
def epochCDF (K : ℕ) (μ ε τ : ℝ) : ℝ :=
  ∑' n : ℕ, negBinomWeight K ε n * normIncompleteGamma (μ * τ) (n + K)

/-- Unfolding lemma for `epochCDF`. -/
theorem epochCDF_def (K : ℕ) (μ ε τ : ℝ) :
    epochCDF K μ ε τ = ∑' n : ℕ, negBinomWeight K ε n * normIncompleteGamma (μ * τ) (n + K) := by
  rfl

/-- The Laplace-weighted epoch service function Eq. (31):
$F_k(\tau) = \sum_{n=0}^\infty p_{K, \epsilon}(n + K)\,
\mathrm{erlangLaplaceTerm}(\mu, \theta_k, \tau, n + K)$. -/
def epochLaplaceF (K : ℕ) (μ ε θ_k τ : ℝ) : ℝ :=
  ∑' n : ℕ, negBinomWeight K ε n * erlangLaplaceTerm μ θ_k τ (n + K)

/-- Unfolding lemma for `epochLaplaceF`. -/
theorem epochLaplaceF_def (K : ℕ) (μ ε θ_k τ : ℝ) :
    epochLaplaceF K μ ε θ_k τ =
      ∑' n : ℕ, negBinomWeight K ε n * erlangLaplaceTerm μ θ_k τ (n + K) := by rfl

/-- Series representation of $F_k(\tau)$ indexed by total trial count $\rho \ge K$. -/
theorem epochLaplaceF_eq_tsum_rho (K : ℕ) (μ ε θ_k τ : ℝ) :
    epochLaplaceF K μ ε θ_k τ =
      ∑' ρ : ℕ, negBinomWeightRho K ε ρ * erlangLaplaceTerm μ θ_k τ ρ :=
  (tsum_negBinomWeightRho_mul K ε (fun ρ ↦ erlangLaplaceTerm μ θ_k τ ρ)).symm

/-- Summability of the series defining `epochCDF K μ ε τ`. -/
theorem summable_epochCDF_term {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (τ : ℝ) :
    Summable (fun n : ℕ ↦ negBinomWeight K ε n * normIncompleteGamma (μ * τ) (n + K)) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _))
    (fun n ↦ ?_) (summable_negBinomWeight hK hε₀ hε₁)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (normIncompleteGamma_le_one (μ * τ) (n + K))
      (negBinomWeight_nonneg hε₀ hε₁ n)

/-- Measure-theoretic identification: `epochCDF K μ ε τ` equals the cumulative probability
`(epochServiceMeasure K μ ε).real (Set.Iic τ)`. -/
theorem epochCDF_eq_measureReal_Iic {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (τ : ℝ) :
    epochCDF K μ ε τ = (epochServiceMeasure K μ ε).real (Set.Iic τ) := by
  rw [Measure.real, epochServiceMeasure_def, Measure.sum_apply _ measurableSet_Iic, epochCDF_def]
  have hterm : ∀ n : ℕ,
      (TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n •
        ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) (Set.Iic τ) =
      ENNReal.ofReal (negBinomWeight K ε n * normIncompleteGamma (μ * τ) (n + K)) := fun n ↦ by
    have hρ' : (0 : ℝ) < ((n + K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.le_add_left_of_le hK)
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) :=
      isProbabilityMeasure_gammaMeasure hρ' hμ
    have hmeas : (ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) (Set.Iic τ) =
        ENNReal.ofReal (normIncompleteGamma (μ * τ) (n + K)) := by
      have hreal := TauCeti.Probability.measureReal_Iic_gammaMeasure hρ' hμ τ
      rw [Measure.real] at hreal
      rw [normIncompleteGamma_def, ← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [smul_apply, smul_eq_mul, negativeBinomialWeight_eq_ofReal hK hε₀ hε₁ n, hmeas,
      ← ENNReal.ofReal_mul (negBinomWeight_nonneg hε₀ hε₁ n)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _))
    (summable_epochCDF_term hK hε₀ hε₁ τ),
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦
      mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _))]

/-- At $\tau = 0$, the epoch service CDF vanishes. -/
@[simp, grind =]
theorem epochCDF_zero (K : ℕ) (μ ε : ℝ) : epochCDF K μ ε 0 = 0 := by
  simp [epochCDF_def]

/-- Nonnegativity of `epochCDF K μ ε τ`. -/
theorem epochCDF_nonneg {K : ℕ} {μ ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (τ : ℝ) :
    0 ≤ epochCDF K μ ε τ := by
  rw [epochCDF_def]
  exact tsum_nonneg fun n ↦
    mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _)

/-- Strict positivity of `epochCDF K μ ε τ` for $\tau > 0$. -/
theorem epochCDF_pos {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 < τ) :
    0 < epochCDF K μ ε τ := by
  rw [epochCDF_def]
  have h0 : 0 < negBinomWeight K ε 0 * normIncompleteGamma (μ * τ) (0 + K) := by
    rw [zero_add]
    exact mul_pos (negBinomWeight_zero_pos hK hε₁) (normIncompleteGamma_pos hK (mul_pos hμ hτ))
  exact lt_of_lt_of_le h0 ((summable_epochCDF_term hK hε₀ hε₁ τ).le_tsum 0 fun n _ ↦
    mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _))

/-- Strict upper bound `epochCDF K μ ε τ < 1`. -/
theorem epochCDF_lt_one {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (τ : ℝ) :
    epochCDF K μ ε τ < 1 := by
  rw [epochCDF_def, ← tsum_negBinomWeight hK hε₀ hε₁]
  refine (summable_epochCDF_term hK hε₀ hε₁ τ).tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_
    (summable_negBinomWeight hK hε₀ hε₁)
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (normIncompleteGamma_le_one (μ * τ) (n + K))
        (negBinomWeight_nonneg hε₀ hε₁ n)
  · rw [zero_add]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (normIncompleteGamma_lt_one hK) (negBinomWeight_zero_pos hK hε₁)

/-- Global continuity of `epochCDF K μ ε`. -/
theorem continuous_epochCDF {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Continuous (epochCDF K μ ε) := by
  refine continuous_tsum
    (fun n ↦ continuous_const.mul
      ((continuous_normIncompleteGamma (Nat.le_add_left_of_le hK)).comp
        (continuous_const.mul continuous_id)))
    (summable_negBinomWeight hK hε₀ hε₁) fun n τ ↦ ?_
  rw [Real.norm_of_nonneg
    (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _))]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (normIncompleteGamma_le_one (μ * τ) (n + K))
      (negBinomWeight_nonneg hε₀ hε₁ n)

private theorem erlangWaitTerm_of_nonpos {μ τ : ℝ} (hμ : 0 < μ) (hτ : τ ≤ 0) (ρ : ℕ) :
    erlangWaitTerm μ τ ρ = 0 := by
  have hμτ : μ * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ.le hτ
  rw [erlangWaitTerm_def, normIncompleteGamma_of_nonpos hμτ, normIncompleteGamma_of_nonpos hμτ]
  ring

private theorem hasDerivAt_erlangWaitTerm_all {μ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (τ : ℝ) :
    HasDerivAt (fun u ↦ erlangWaitTerm μ u ρ) (normIncompleteGamma (μ * τ) ρ) τ := by
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · have hμτ : μ * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ.le hτ.le
    rw [normIncompleteGamma_of_nonpos hμτ]
    refine (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hτ] with u hu
    exact erlangWaitTerm_of_nonpos hμ hu.le ρ
  · rw [mul_zero, normIncompleteGamma_zero_left, hasDerivAt_iff_tendsto_slope_zero]
    have hlow : (fun _ : ℝ ↦ (0 : ℝ)) ≤
        fun t : ℝ ↦ t⁻¹ • (erlangWaitTerm μ (0 + t) ρ - erlangWaitTerm μ 0 ρ) := by
      intro t
      simp only [zero_add, erlangWaitTerm_zero, sub_zero, smul_eq_mul]
      rcases le_or_gt t 0 with ht | ht
      · rw [erlangWaitTerm_of_nonpos hμ ht ρ, mul_zero]
      · exact mul_nonneg (inv_nonneg.mpr ht.le) (erlangWaitTerm_nonneg hρ hμ ht.le)
    have hhigh :
        (fun t : ℝ ↦ t⁻¹ • (erlangWaitTerm μ (0 + t) ρ - erlangWaitTerm μ 0 ρ)) ≤
          fun t : ℝ ↦ normIncompleteGamma (μ * t) ρ := by
      intro t
      simp only [zero_add, erlangWaitTerm_zero, sub_zero, smul_eq_mul]
      rcases le_or_gt t 0 with ht | ht
      · rw [erlangWaitTerm_of_nonpos hμ ht ρ, mul_zero]
        exact normIncompleteGamma_nonneg _ _
      · have hle : erlangWaitTerm μ t ρ ≤ t * normIncompleteGamma (μ * t) ρ := by
          rw [erlangWaitTerm_def]
          have hsub : 0 ≤ (ρ : ℝ) / μ * normIncompleteGamma (μ * t) (ρ + 1) :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg ρ) hμ.le) (normIncompleteGamma_nonneg _ _)
          linarith
        calc t⁻¹ * erlangWaitTerm μ t ρ
            ≤ t⁻¹ * (t * normIncompleteGamma (μ * t) ρ) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)
          _ = normIncompleteGamma (μ * t) ρ := inv_mul_cancel_left₀ ht.ne' _
    have hlim : Tendsto (fun t : ℝ ↦ normIncompleteGamma (μ * t) ρ) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ normIncompleteGamma (μ * t) ρ) :=
        (continuous_normIncompleteGamma hρ).comp (continuous_const.mul continuous_id)
      have h0 : Tendsto (fun t : ℝ ↦ normIncompleteGamma (μ * t) ρ) (𝓝 0)
          (𝓝 (normIncompleteGamma (μ * 0) ρ)) := hc.continuousAt.tendsto
      rw [mul_zero, normIncompleteGamma_zero_left] at h0
      exact h0.mono_left inf_le_left
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hhigh
  · exact hasDerivAt_erlangWaitTerm hρ hμ hτ

/-- At threshold $\tau = 0$, $H(0) = 0$. -/
@[simp, grind =]
theorem epochWaitH_zero (K : ℕ) (μ ε : ℝ) : epochWaitH K μ ε 0 = 0 := by
  simp [epochWaitH_def]

/-- Summability of the series defining `epochWaitH K μ ε τ`. -/
theorem summable_epochWaitH_term {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    Summable (fun n : ℕ ↦ negBinomWeight K ε n * erlangWaitTerm μ τ (n + K)) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n)
      (erlangWaitTerm_nonneg (Nat.le_add_left_of_le hK) hμ hτ))
    (fun n ↦ mul_le_mul_of_nonneg_left (erlangWaitTerm_le hμ hτ)
      (negBinomWeight_nonneg hε₀ hε₁ n))
    ((summable_negBinomWeight hK hε₀ hε₁).mul_right τ)

/-- Derivative $H'(\tau) = F_{\tilde{Y}}(\tau)$ for $\tau \ge 0$. -/
theorem hasDerivAt_epochWaitH {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    HasDerivAt (epochWaitH K μ ε) (epochCDF K μ ε τ) τ := by
  have hd := hasDerivAt_tsum (u := negBinomWeight K ε)
    (g := fun n u ↦ negBinomWeight K ε n * erlangWaitTerm μ u (n + K))
    (g' := fun n u ↦ negBinomWeight K ε n * normIncompleteGamma (μ * u) (n + K))
    (y₀ := τ) (summable_negBinomWeight hK hε₀ hε₁)
    (fun n y ↦ (hasDerivAt_erlangWaitTerm_all (Nat.le_add_left_of_le hK) hμ y).const_mul
      (negBinomWeight K ε n))
    (fun n y ↦ by
      rw [Real.norm_of_nonneg
        (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _))]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (normIncompleteGamma_le_one (μ * y) (n + K))
          (negBinomWeight_nonneg hε₀ hε₁ n))
    (summable_epochWaitH_term hK hμ hε₀ hε₁ hτ) τ
  rw [funext (epochWaitH_def K μ ε), epochCDF_def]
  exact hd

/-- Continuity of `epochWaitH K μ ε` on $[0, \infty)$. -/
theorem continuousOn_epochWaitH {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ContinuousOn (epochWaitH K μ ε) (Set.Ici 0) := by
  intro _ hτ
  exact (hasDerivAt_epochWaitH hK hμ hε₀ hε₁ hτ).continuousAt.continuousWithinAt

/-- Integral representation $H(\tau) = \int_0^\tau F_{\tilde{Y}}(u)\,du$. -/
theorem epochWaitH_eq_integral_epochCDF {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    epochWaitH K μ ε τ = ∫ u in (0 : ℝ)..τ, epochCDF K μ ε u := by
  have hcont : ContinuousOn (epochWaitH K μ ε) (Set.Icc 0 τ) :=
    (continuousOn_epochWaitH hK hμ hε₀ hε₁).mono Set.Icc_subset_Ici_self
  have hderiv : ∀ u ∈ Set.Ioo 0 τ,
      HasDerivWithinAt (epochWaitH K μ ε) (epochCDF K μ ε u) (Set.Ioi u) u :=
    fun u hu ↦ (hasDerivAt_epochWaitH hK hμ hε₀ hε₁ hu.1.le).hasDerivWithinAt
  have hint : IntervalIntegrable (epochCDF K μ ε) volume 0 τ :=
    (continuous_epochCDF hK hε₀ hε₁).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hcont hderiv hint
  rw [hftc, epochWaitH_zero, sub_zero]

/-- Strict monotonicity of `epochWaitH K μ ε` on $[0, \infty)$. -/
theorem strictMonoOn_epochWaitH {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    StrictMonoOn (epochWaitH K μ ε) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_epochWaitH hK hμ hε₀ hε₁)
    fun u hu ↦ ?_
  rw [interior_Ici] at hu; rw [(hasDerivAt_epochWaitH hK hμ hε₀ hε₁ hu.le).deriv]
  exact epochCDF_pos hK hμ hε₀ hε₁ hu

/-- Nonnegativity of `epochWaitH K μ ε τ`. -/
theorem epochWaitH_nonneg {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    0 ≤ epochWaitH K μ ε τ := by
  rw [epochWaitH_eq_integral_epochCDF hK hμ hε₀ hε₁ hτ]
  exact intervalIntegral.integral_nonneg hτ fun u _ ↦ epochCDF_nonneg hε₀ hε₁ u

/-- Strict positivity of `epochWaitH K μ ε τ` for $\tau > 0$. -/
theorem epochWaitH_pos {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 < τ) :
    0 < epochWaitH K μ ε τ := by
  have h := strictMonoOn_epochWaitH hK hμ hε₀ hε₁ (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hτ.le) hτ
  simpa only [epochWaitH_zero] using h

/-- Upper bound $H(\tau) \le \tau$ for $\tau \ge 0$. -/
theorem epochWaitH_le_self {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    epochWaitH K μ ε τ ≤ τ := by
  rw [epochWaitH_def]
  have hle := Summable.tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (erlangWaitTerm_le (ρ := n + K) hμ hτ)
      (negBinomWeight_nonneg hε₀ hε₁ n))
    (summable_epochWaitH_term hK hμ hε₀ hε₁ hτ) ((summable_negBinomWeight hK hε₀ hε₁).mul_right τ)
  rwa [tsum_mul_right, tsum_negBinomWeight hK hε₀ hε₁, one_mul] at hle

/-- Lower bound $\tau - \frac{K}{\mu(1 - \epsilon)} \le H(\tau)$ for $\tau \ge 0$. -/
theorem sub_mean_le_epochWaitH {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    τ - (K : ℝ) / (μ * (1 - ε)) ≤ epochWaitH K μ ε τ := by
  have hsum1 := (summable_negBinomWeight hK hε₀ hε₁).mul_right τ
  have hsum2 := (summable_mul_negBinomWeight hK hε₀ hε₁).mul_left (1 / μ)
  have hsub := hsum1.sub hsum2
  have hle := Summable.tsum_le_tsum (fun n ↦ ?_) hsub
    (summable_epochWaitH_term hK hμ hε₀ hε₁ hτ)
  · rw [hsum1.tsum_sub hsum2, tsum_mul_right, tsum_mul_left,
      tsum_negBinomWeight hK hε₀ hε₁, tsum_mul_negBinomWeight hK hε₀ hε₁] at hle
    have hsimp : 1 * τ - 1 / μ * ((K : ℝ) / (1 - ε)) = τ - (K : ℝ) / (μ * (1 - ε)) := by
      rw [one_mul, div_mul_div_comm, one_mul]
    rwa [hsimp] at hle
  · have hge := erlangWaitTerm_ge (ρ := n + K) (Nat.le_add_left_of_le hK) hμ hτ
    have hmul := mul_le_mul_of_nonneg_left hge (negBinomWeight_nonneg (K := K) hε₀ hε₁ n)
    have hrew : negBinomWeight K ε n * (τ - ((n + K : ℕ) : ℝ) / μ) =
        negBinomWeight K ε n * τ - 1 / μ * (((n + K : ℕ) : ℝ) * negBinomWeight K ε n) := by ring
    rwa [hrew] at hmul

/-- Coercivity $\lim_{\tau \to \infty} H(\tau) = \infty$. -/
theorem tendsto_epochWaitH_atTop {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Filter.Tendsto (epochWaitH K μ ε) Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono' Filter.atTop ?_
    (tendsto_atTop_add_const_right Filter.atTop (-(K : ℝ) / (μ * (1 - ε))) tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  simpa only [id_eq, sub_eq_add_neg, neg_div] using sub_mean_le_epochWaitH hK hμ hε₀ hε₁ hτ

/-- Inverse $H^{-1}(y) = \inf \{\tau \ge 0 \mid y \le H(\tau)\}$ on $[0, \infty)$. -/
def epochWaitHInv (K : ℕ) (μ ε y : ℝ) : ℝ :=
  sInf {τ : ℝ | 0 ≤ τ ∧ y ≤ epochWaitH K μ ε τ}

/-- Unfolding lemma for `epochWaitHInv`. -/
theorem epochWaitHInv_def (K : ℕ) (μ ε y : ℝ) :
    epochWaitHInv K μ ε y = sInf {τ : ℝ | 0 ≤ τ ∧ y ≤ epochWaitH K μ ε τ} := by rfl

private theorem exists_epochWaitH_eq {K : ℕ} {μ ε y : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hy : 0 ≤ y) :
    ∃ τ₀ ≥ 0, epochWaitH K μ ε τ₀ = y := by
  let T := y + (K : ℝ) / (μ * (1 - ε))
  have h1 : 0 < 1 - ε := sub_pos.mpr hε₁
  have hT : 0 ≤ T := add_nonneg hy (div_nonneg (Nat.cast_nonneg K) (mul_nonneg hμ.le h1.le))
  have hHT : y ≤ epochWaitH K μ ε T := by
    have hge := sub_mean_le_epochWaitH hK hμ hε₀ hε₁ hT
    dsimp only [T] at hge ⊢; linarith
  have hmem : y ∈ Set.Icc (epochWaitH K μ ε 0) (epochWaitH K μ ε T) := by
    rw [epochWaitH_zero]; exact ⟨hy, hHT⟩
  obtain ⟨τ₀, hτ₀, hEq⟩ := intermediate_value_Icc hT
    ((continuousOn_epochWaitH hK hμ hε₀ hε₁).mono Set.Icc_subset_Ici_self) hmem
  exact ⟨τ₀, hτ₀.1, hEq⟩

private theorem epochWaitHInv_eq_of_epochWaitH_eq {K : ℕ} {μ ε τ₀ y : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hτ₀ : 0 ≤ τ₀) (hEq : epochWaitH K μ ε τ₀ = y) :
    epochWaitHInv K μ ε y = τ₀ := by
  have hset : {τ : ℝ | 0 ≤ τ ∧ y ≤ epochWaitH K μ ε τ} = Set.Ici τ₀ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hτ, hyτ⟩ ↦ ?_, fun hle ↦ ⟨hτ₀.trans hle, ?_⟩⟩
    · rw [← hEq] at hyτ
      exact (strictMonoOn_epochWaitH hK hμ hε₀ hε₁).le_iff_le hτ₀ hτ |>.mp hyτ
    · rw [← hEq]
      exact (strictMonoOn_epochWaitH hK hμ hε₀ hε₁).monotoneOn hτ₀ (hτ₀.trans hle) hle
  rw [epochWaitHInv_def, hset, csInf_Ici]

/-- Left-inverse identity $H^{-1}(H(\tau)) = \tau$ for $\tau \ge 0$. -/
@[simp, grind =]
theorem epochWaitHInv_epochWaitH {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    epochWaitHInv K μ ε (epochWaitH K μ ε τ) = τ :=
  epochWaitHInv_eq_of_epochWaitH_eq hK hμ hε₀ hε₁ hτ rfl

/-- Right-inverse identity $H(H^{-1}(y)) = y$ for $y \ge 0$. -/
@[simp, grind =]
theorem epochWaitH_epochWaitHInv {K : ℕ} {μ ε y : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hy : 0 ≤ y) :
    epochWaitH K μ ε (epochWaitHInv K μ ε y) = y := by
  obtain ⟨τ₀, hτ₀, hEq⟩ := exists_epochWaitH_eq hK hμ hε₀ hε₁ hy
  rw [epochWaitHInv_eq_of_epochWaitH_eq hK hμ hε₀ hε₁ hτ₀ hEq, hEq]

/-- For $y \le 0$, $H^{-1}(y) = 0$. -/
theorem epochWaitHInv_of_nonpos {K : ℕ} {μ ε y : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hy : y ≤ 0) :
    epochWaitHInv K μ ε y = 0 := by
  have hset : {τ : ℝ | 0 ≤ τ ∧ y ≤ epochWaitH K μ ε τ} = Set.Ici 0 := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    exact fun hτ ↦ hy.trans (epochWaitH_nonneg hK hμ hε₀ hε₁ hτ)
  rw [epochWaitHInv_def, hset, csInf_Ici]

/-- At $y = 0$, $H^{-1}(0) = 0$. -/
@[simp, grind =]
theorem epochWaitHInv_zero {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    epochWaitHInv K μ ε 0 = 0 :=
  epochWaitHInv_of_nonpos hK hμ hε₀ hε₁ le_rfl

/-- Nonnegativity of $H^{-1}(y)$ for all $y \in \mathbb{R}$. -/
theorem epochWaitHInv_nonneg {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (y : ℝ) :
    0 ≤ epochWaitHInv K μ ε y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [epochWaitHInv_of_nonpos hK hμ hε₀ hε₁ hy]
  · obtain ⟨τ₀, hτ₀, hEq⟩ := exists_epochWaitH_eq hK hμ hε₀ hε₁ hy.le
    rwa [epochWaitHInv_eq_of_epochWaitH_eq hK hμ hε₀ hε₁ hτ₀ hEq]

/-- Galois equivalence $H^{-1}(y) \le \tau \iff y \le H(\tau)$ for $y \ge 0$ and $\tau \ge 0$. -/
theorem epochWaitHInv_le_iff {K : ℕ} {μ ε y τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hy : 0 ≤ y) (hτ : 0 ≤ τ) :
    epochWaitHInv K μ ε y ≤ τ ↔ y ≤ epochWaitH K μ ε τ := by
  rw [← (strictMonoOn_epochWaitH hK hμ hε₀ hε₁).le_iff_le
    (epochWaitHInv_nonneg hK hμ hε₀ hε₁ y) hτ, epochWaitH_epochWaitHInv hK hμ hε₀ hε₁ hy]

/-- Order equivalence $\tau \le H^{-1}(y) \iff H(\tau) \le y$ for $y \ge 0$ and $\tau \ge 0$. -/
theorem le_epochWaitHInv_iff {K : ℕ} {μ ε y τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hy : 0 ≤ y) (hτ : 0 ≤ τ) :
    τ ≤ epochWaitHInv K μ ε y ↔ epochWaitH K μ ε τ ≤ y := by
  rw [← (strictMonoOn_epochWaitH hK hμ hε₀ hε₁).le_iff_le hτ
    (epochWaitHInv_nonneg hK hμ hε₀ hε₁ y), epochWaitH_epochWaitHInv hK hμ hε₀ hε₁ hy]

/-- Strict monotonicity of $H^{-1}$ on $[0, \infty)$. -/
theorem strictMonoOn_epochWaitHInv {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    StrictMonoOn (epochWaitHInv K μ ε) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [← (strictMonoOn_epochWaitH hK hμ hε₀ hε₁).lt_iff_lt
    (epochWaitHInv_nonneg hK hμ hε₀ hε₁ y₁) (epochWaitHInv_nonneg hK hμ hε₀ hε₁ y₂),
    epochWaitH_epochWaitHInv hK hμ hε₀ hε₁ hy₁, epochWaitH_epochWaitHInv hK hμ hε₀ hε₁ hy₂]
  exact hlt

/-- Strict positivity of $H^{-1}(y)$ for $y > 0$. -/
theorem epochWaitHInv_pos {K : ℕ} {μ ε y : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hy : 0 < y) :
    0 < epochWaitHInv K μ ε y := by
  have h := strictMonoOn_epochWaitHInv hK hμ hε₀ hε₁
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
  simpa only [epochWaitHInv_zero hK hμ hε₀ hε₁] using h

/-! ### 2. Laplace Epoch Functional $F_k(\tau)$ -/

/-- Summability of the series defining `epochLaplaceF K μ ε θ_k τ`. -/
theorem summable_epochLaplaceF_term {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    Summable (fun n : ℕ ↦ negBinomWeight K ε n * erlangLaplaceTerm μ θ_k τ (n + K)) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n)
      (erlangLaplaceTerm_pos (Nat.le_add_left_of_le hK) hμ hθ).le)
    (fun n ↦ ?_) (summable_negBinomWeight hK hε₀ hε₁)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (erlangLaplaceTerm_le_one (Nat.le_add_left_of_le hK) hμ hθ hτ)
      (negBinomWeight_nonneg hε₀ hε₁ n)

/-- Continuity of `epochLaplaceF K μ ε θ_k` on $[0, \infty)$. -/
theorem continuousOn_epochLaplaceF {K : ℕ} {μ ε θ_k : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) :
    ContinuousOn (epochLaplaceF K μ ε θ_k) (Set.Ici 0) := by
  refine continuousOn_tsum
    (fun n ↦ (continuous_const.mul
      (continuous_erlangLaplaceTerm (Nat.le_add_left_of_le hK))).continuousOn)
    (summable_negBinomWeight hK hε₀ hε₁) fun n τ hτ ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n)
    (erlangLaplaceTerm_pos (Nat.le_add_left_of_le hK) hμ hθ).le)]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (erlangLaplaceTerm_le_one (Nat.le_add_left_of_le hK) hμ hθ hτ)
      (negBinomWeight_nonneg hε₀ hε₁ n)

/-- Derivative $F_k'(\tau) = -2\theta_k e^{-2\theta_k \tau} F_{\tilde{Y}}(\tau)$ for $\tau > 0$. -/
theorem hasDerivAt_epochLaplaceF {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 < τ) :
    HasDerivAt (epochLaplaceF K μ ε θ_k)
      (-2 * θ_k * Real.exp (-2 * θ_k * τ) * epochCDF K μ ε τ) τ := by
  have hd := hasDerivAt_tsum_of_isPreconnected
    (u := fun n ↦ (2 * θ_k) * negBinomWeight K ε n) (t := Set.Ioi (0 : ℝ))
    (g := fun n u ↦ negBinomWeight K ε n * erlangLaplaceTerm μ θ_k u (n + K))
    (g' := fun n u ↦ (-2 * θ_k * Real.exp (-2 * θ_k * u)) *
      (negBinomWeight K ε n * normIncompleteGamma (μ * u) (n + K)))
    (y₀ := (1 : ℝ)) ((summable_negBinomWeight hK hε₀ hε₁).mul_left (2 * θ_k))
    isOpen_Ioi isPreconnected_Ioi
    (fun n y hy ↦ by
      have h := (hasDerivAt_erlangLaplaceTerm (ρ := n + K)
        (Nat.le_add_left_of_le hK) hμ hθ hy).const_mul (negBinomWeight K ε n)
      exact h.congr_deriv (by ring))
    (fun n y hy ↦ by
      have hy0 : 0 < y := hy
      have hexp_le : Real.exp (-2 * θ_k * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hnonneg : 0 ≤ (2 * θ_k * Real.exp (-2 * θ_k * y)) *
          (negBinomWeight K ε n * normIncompleteGamma (μ * y) (n + K)) :=
        mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
          (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _))
      have heq : (-2 * θ_k * Real.exp (-2 * θ_k * y)) *
          (negBinomWeight K ε n * normIncompleteGamma (μ * y) (n + K)) =
        -((2 * θ_k * Real.exp (-2 * θ_k * y)) *
          (negBinomWeight K ε n * normIncompleteGamma (μ * y) (n + K))) := by ring
      rw [heq, norm_neg, Real.norm_of_nonneg hnonneg]
      calc (2 * θ_k * Real.exp (-2 * θ_k * y)) *
            (negBinomWeight K ε n * normIncompleteGamma (μ * y) (n + K))
          ≤ (2 * θ_k * 1) * (negBinomWeight K ε n * 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by linarith))
              (mul_le_mul_of_nonneg_left (normIncompleteGamma_le_one _ _)
                (negBinomWeight_nonneg hε₀ hε₁ n))
              (mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (normIncompleteGamma_nonneg _ _))
              (by linarith)
        _ = 2 * θ_k * negBinomWeight K ε n := by ring)
    (Set.mem_Ioi.mpr zero_lt_one)
    (summable_epochLaplaceF_term hK hμ hε₀ hε₁ hθ zero_le_one) hτ
  rw [tsum_mul_left, ← epochCDF_def, ← funext (epochLaplaceF_def K μ ε θ_k)] at hd
  exact hd

/-- Integral representation $F_k(\tau) = F_k(0) - 2\theta_k \int_0^\tau e^{-2\theta_k u}
F_{\tilde{Y}}(u)\,du$. -/
theorem epochLaplaceF_eq_sub_integral_epochCDF {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    epochLaplaceF K μ ε θ_k τ =
      epochLaplaceF K μ ε θ_k 0 -
        2 * θ_k * ∫ u in (0 : ℝ)..τ, Real.exp (-2 * θ_k * u) * epochCDF K μ ε u := by
  have hcont : ContinuousOn (epochLaplaceF K μ ε θ_k) (Set.Icc 0 τ) :=
    (continuousOn_epochLaplaceF hK hμ hε₀ hε₁ hθ).mono Set.Icc_subset_Ici_self
  have hderiv : ∀ u ∈ Set.Ioo 0 τ,
      HasDerivWithinAt (epochLaplaceF K μ ε θ_k)
        ((-2 * θ_k) * (Real.exp (-2 * θ_k * u) * epochCDF K μ ε u)) (Set.Ioi u) u := fun u hu ↦ by
    simpa only [mul_assoc] using (hasDerivAt_epochLaplaceF hK hμ hε₀ hε₁ hθ hu.1).hasDerivWithinAt
  have hint_inner :
      IntervalIntegrable (fun u ↦ Real.exp (-2 * θ_k * u) * epochCDF K μ ε u) volume 0 τ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_epochCDF hK hε₀ hε₁)).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hcont hderiv
    (hint_inner.const_mul (-2 * θ_k))
  rw [intervalIntegral.integral_const_mul] at hftc; linarith

/-- Monotonicity bound $F_k(\tau) \le F_k(0)$ for $\tau \ge 0$. -/
theorem epochLaplaceF_le_zero {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    epochLaplaceF K μ ε θ_k τ ≤ epochLaplaceF K μ ε θ_k 0 := by
  rw [epochLaplaceF_eq_sub_integral_epochCDF hK hμ hε₀ hε₁ hθ hτ]
  have hint_nonneg :
      0 ≤ 2 * θ_k * ∫ u in (0 : ℝ)..τ, Real.exp (-2 * θ_k * u) * epochCDF K μ ε u :=
    mul_nonneg (by linarith) (intervalIntegral.integral_nonneg hτ fun u _ ↦
      mul_nonneg (Real.exp_pos _).le (epochCDF_nonneg hε₀ hε₁ u))
  linarith

/-- Strict positivity of `epochLaplaceF K μ ε θ_k τ`. -/
theorem epochLaplaceF_pos {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    0 < epochLaplaceF K μ ε θ_k τ := by
  rw [epochLaplaceF_def]
  have h0 : 0 < negBinomWeight K ε 0 * erlangLaplaceTerm μ θ_k τ (0 + K) := by
    rw [zero_add]; exact mul_pos (negBinomWeight_zero_pos hK hε₁) (erlangLaplaceTerm_pos hK hμ hθ)
  exact lt_of_lt_of_le h0 ((summable_epochLaplaceF_term hK hμ hε₀ hε₁ hθ hτ).le_tsum 0 fun n _ ↦
    mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n)
      (erlangLaplaceTerm_pos (Nat.le_add_left_of_le hK) hμ hθ).le)

/-- Strict upper bound `epochLaplaceF K μ ε θ_k τ < 1`. -/
theorem epochLaplaceF_lt_one {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    epochLaplaceF K μ ε θ_k τ < 1 := by
  rw [epochLaplaceF_def, ← tsum_negBinomWeight hK hε₀ hε₁]
  refine (summable_epochLaplaceF_term hK hμ hε₀ hε₁ hθ hτ).tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_
    (summable_negBinomWeight hK hε₀ hε₁)
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (erlangLaplaceTerm_le_one (Nat.le_add_left_of_le hK) hμ hθ hτ)
        (negBinomWeight_nonneg hε₀ hε₁ n)
  · rw [zero_add]
    have hlt1 : erlangLaplaceTerm μ θ_k τ K < 1 := by
      rw [erlangLaplaceTerm_eq_integral_normIncompleteGamma hK hμ hθ hτ]
      have hint_nonneg : 0 ≤ 2 * θ_k *
          ∫ u in (0 : ℝ)..τ, Real.exp (-2 * θ_k * u) * normIncompleteGamma (μ * u) K :=
        mul_nonneg (by linarith) (intervalIntegral.integral_nonneg hτ fun u _ ↦
          mul_nonneg (Real.exp_pos _).le (normIncompleteGamma_nonneg _ _))
      have hpow_lt : (μ / (2 * θ_k + μ)) ^ K < 1 :=
        pow_lt_one₀ (div_nonneg hμ.le (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
          (Nat.pos_iff_ne_zero.mp hK)
      linarith
    simpa only [mul_one] using mul_lt_mul_of_pos_left hlt1 (negBinomWeight_zero_pos hK hε₁)

/-! ### 3. Marginal Sum-MSE Function $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau)$ -/

/-- Marginal sum-MSE threshold function
$G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) =
\sum_{k=1}^K \frac{\sigma_k^2}{2\theta_k}
\left(1 - \frac{\mu}{2\theta_k + \mu} e^{-2\theta_k \tau}\right)$. -/
def marginalMSEG {K : ℕ} (θ σ : Fin K → ℝ) (μ τ : ℝ) : ℝ :=
  ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) * (1 - (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ))

/-- Unfolding lemma for `marginalMSEG`. -/
theorem marginalMSEG_def {K : ℕ} (θ σ : Fin K → ℝ) (μ τ : ℝ) :
    marginalMSEG θ σ μ τ =
      ∑ k : Fin K,
        (σ k ^ 2 / (2 * θ k)) * (1 - (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ)) := by rfl

/-- Total stationary Ornstein-Uhlenbeck variance $\sum_{k=1}^K \frac{\sigma_k^2}{2\theta_k}$. -/
def totalStationaryVar {K : ℕ} (θ σ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, σ k ^ 2 / (2 * θ k)

/-- Unfolding lemma for `totalStationaryVar`. -/
theorem totalStationaryVar_def {K : ℕ} (θ σ : Fin K → ℝ) :
    totalStationaryVar θ σ = ∑ k : Fin K, σ k ^ 2 / (2 * θ k) := by rfl

/-- At $\tau = 0$, $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(0) =
\sum_{k=1}^K \frac{\sigma_k^2}{2\theta_k + \mu}$. -/
theorem marginalMSEG_zero {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hθ : ∀ k, 0 < θ k) (hμ : 0 < μ) :
    marginalMSEG θ σ μ 0 = ∑ k : Fin K, σ k ^ 2 / (2 * θ k + μ) := by
  rw [marginalMSEG_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hθk : 0 < θ k := hθ k
  have h2θ : 2 * θ k ≠ 0 := by linarith
  have h2θμ : 2 * θ k + μ ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero, mul_one]; field_simp [h2θ, h2θμ]; ring

/-- Strict positivity of $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(0)$. -/
theorem marginalMSEG_zero_pos {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ) :
    0 < marginalMSEG θ σ μ 0 := by
  rw [marginalMSEG_zero hθ hμ]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  have hθk := hθ k; exact div_pos (sq_pos_of_pos (hσ k)) (by linarith)

/-- Derivative of `marginalMSEG θ σ μ` at every $\tau \in \mathbb{R}$. -/
theorem hasDerivAt_marginalMSEG {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hθ : ∀ k, 0 < θ k) (τ : ℝ) :
    HasDerivAt (marginalMSEG θ σ μ)
      (∑ k : Fin K, σ k ^ 2 * (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ)) τ := by
  rw [funext (marginalMSEG_def θ σ μ)]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hθk : 0 < θ k := hθ k
  have h2θ : 2 * θ k ≠ 0 := by linarith
  have hlin : HasDerivAt (fun u : ℝ ↦ -2 * θ k * u) (-2 * θ k) τ := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id τ).const_mul (-2 * θ k)
  have hterm := ((hasDerivAt_const τ (1 : ℝ)).sub
    (hlin.exp.const_mul (μ / (2 * θ k + μ)))).const_mul (σ k ^ 2 / (2 * θ k))
  refine hterm.congr_deriv ?_; field_simp [h2θ]; ring

/-- Global continuity of `marginalMSEG θ σ μ`. -/
theorem continuous_marginalMSEG {K : ℕ} (θ σ : Fin K → ℝ) (μ : ℝ) :
    Continuous (marginalMSEG θ σ μ) := by
  rw [funext (marginalMSEG_def θ σ μ)]; fun_prop

/-- Strict monotonicity of `marginalMSEG θ σ μ` on $\mathbb{R}$. -/
theorem strictMono_marginalMSEG {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ) :
    StrictMono (marginalMSEG θ σ μ) := by
  refine strictMono_of_deriv_pos fun τ ↦ ?_
  rw [(hasDerivAt_marginalMSEG hθ τ).deriv]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  have hθk := hθ k
  exact mul_pos (mul_pos (sq_pos_of_pos (hσ k)) (div_pos hμ (by linarith))) (Real.exp_pos _)

/-- Strict upper bound $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) <
\mathrm{totalStationaryVar}\ \theta\ \sigma$. -/
theorem marginalMSEG_lt_totalStationaryVar {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ) (τ : ℝ) :
    marginalMSEG θ σ μ τ < totalStationaryVar θ σ := by
  rw [marginalMSEG_def, totalStationaryVar_def]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  have hθk := hθ k
  have hpos1 : 0 < σ k ^ 2 / (2 * θ k) := div_pos (sq_pos_of_pos (hσ k)) (by linarith)
  have hpos2 : 0 < (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ) :=
    mul_pos (div_pos hμ (by linarith)) (Real.exp_pos _)
  nlinarith

/-- As $\tau \to \infty$, $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) \to
\mathrm{totalStationaryVar}\ \theta\ \sigma$. -/
theorem tendsto_marginalMSEG_atTop {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ} (hθ : ∀ k, 0 < θ k) :
    Filter.Tendsto (marginalMSEG θ σ μ) Filter.atTop (nhds (totalStationaryVar θ σ)) := by
  rw [funext (marginalMSEG_def θ σ μ), totalStationaryVar_def]
  have hterm : ∀ k : Fin K,
      Tendsto (fun τ : ℝ ↦
        (σ k ^ 2 / (2 * θ k)) * (1 - (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ)))
      atTop (𝓝 (σ k ^ 2 / (2 * θ k))) := fun k ↦ by
    have hθk := hθ k
    have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-2 * θ k * τ)) atTop (𝓝 0) := by
      rw [Real.tendsto_exp_comp_nhds_zero]
      exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hinner := (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.const_mul (μ / (2 * θ k + μ)))
    simpa only [mul_zero, sub_zero, mul_one] using hinner.const_mul (σ k ^ 2 / (2 * θ k))
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih => simp_rw [Finset.sum_insert hks]; exact (hterm k).add ih

/-- As $\tau \to -\infty$, $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) \to -\infty$. -/
theorem tendsto_marginalMSEG_atBot {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ) :
    Filter.Tendsto (marginalMSEG θ σ μ) Filter.atBot Filter.atBot := by
  let k₀ : Fin K := ⟨0, hK⟩
  have hupper : ∀ τ : ℝ, marginalMSEG θ σ μ τ ≤ totalStationaryVar θ σ -
      (σ k₀ ^ 2 / (2 * θ k₀)) * (μ / (2 * θ k₀ + μ)) * Real.exp (-2 * θ k₀ * τ) := fun τ ↦ by
    rw [marginalMSEG_def, totalStationaryVar_def]
    have hdiff : (∑ k : Fin K, σ k ^ 2 / (2 * θ k)) -
        (∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) *
          (1 - (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ))) =
        ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) *
          (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm : (σ k₀ ^ 2 / (2 * θ k₀)) * (μ / (2 * θ k₀ + μ)) * Real.exp (-2 * θ k₀ * τ) ≤
        ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) *
          (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ) := by
      refine Finset.single_le_sum
        (f := fun k : Fin K ↦
          (σ k ^ 2 / (2 * θ k)) * (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * τ))
        (fun k _ ↦ ?_) (Finset.mem_univ k₀)
      have hθk := hθ k
      exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by linarith))
        (div_nonneg hμ.le (by linarith))) (Real.exp_pos _).le
    linarith
  have hθ0 := hθ k₀
  have hC : 0 < (σ k₀ ^ 2 / (2 * θ k₀)) * (μ / (2 * θ k₀ + μ)) :=
    mul_pos (div_pos (sq_pos_of_pos (hσ k₀)) (by linarith)) (div_pos hμ (by linarith))
  have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-2 * θ k₀ * τ)) atBot atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atBot_of_neg (by linarith) tendsto_id)
  have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC) hexp
  have hrhs : Tendsto (fun τ : ℝ ↦ totalStationaryVar θ σ -
      (σ k₀ ^ 2 / (2 * θ k₀)) * (μ / (2 * θ k₀ + μ)) * Real.exp (-2 * θ k₀ * τ)) atBot atBot := by
    simpa only [sub_eq_add_neg, neg_mul] using
      tendsto_atBot_add_const_left atBot (totalStationaryVar θ σ) hmul
  exact tendsto_atBot_mono hupper hrhs

/-- Inverse $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}^{-1}(\beta) =
\inf \{\tau \in \mathbb{R} \mid \beta \le G(\tau)\}$. -/
def marginalMSEGInv {K : ℕ} (θ σ : Fin K → ℝ) (μ β : ℝ) : ℝ :=
  sInf {τ : ℝ | β ≤ marginalMSEG θ σ μ τ}

/-- Unfolding lemma for `marginalMSEGInv`. -/
theorem marginalMSEGInv_def {K : ℕ} (θ σ : Fin K → ℝ) (μ β : ℝ) :
    marginalMSEGInv θ σ μ β = sInf {τ : ℝ | β ≤ marginalMSEG θ σ μ τ} := by rfl

private theorem exists_marginalMSEG_eq {K : ℕ} {θ σ : Fin K → ℝ} {μ β : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (hβ : β < totalStationaryVar θ σ) : ∃ τ₀ : ℝ, marginalMSEG θ σ μ τ₀ = β := by
  obtain ⟨a, ha⟩ := ((tendsto_marginalMSEG_atBot hK hθ hσ hμ).eventually_le_atBot β).exists
  have htop : ∀ᶠ b in atTop, β < marginalMSEG θ σ μ b :=
    (tendsto_marginalMSEG_atTop hθ).eventually (eventually_gt_nhds hβ)
  obtain ⟨b, hb1, hb2⟩ := (htop.and (eventually_ge_atTop a)).exists
  obtain ⟨τ₀, _, hEq⟩ := intermediate_value_Icc hb2
    (continuous_marginalMSEG θ σ μ).continuousOn ⟨ha, hb1.le⟩
  exact ⟨τ₀, hEq⟩

private theorem marginalMSEGInv_eq_of_marginalMSEG_eq {K : ℕ} {θ σ : Fin K → ℝ} {μ τ₀ β : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (hEq : marginalMSEG θ σ μ τ₀ = β) : marginalMSEGInv θ σ μ β = τ₀ := by
  have hset : {τ : ℝ | β ≤ marginalMSEG θ σ μ τ} = Set.Ici τ₀ := by
    ext τ; simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← hEq,
      (strictMono_marginalMSEG hK hθ hσ hμ).le_iff_le]
  rw [marginalMSEGInv_def, hset, csInf_Ici]

/-- Left-inverse identity $G^{-1}(G(\tau)) = \tau$. -/
@[simp, grind =]
theorem marginalMSEGInv_marginalMSEG {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ) (τ : ℝ) :
    marginalMSEGInv θ σ μ (marginalMSEG θ σ μ τ) = τ :=
  marginalMSEGInv_eq_of_marginalMSEG_eq hK hθ hσ hμ rfl

/-- Right-inverse identity $G(G^{-1}(\beta)) = \beta$. -/
@[simp, grind =]
theorem marginalMSEG_marginalMSEGInv {K : ℕ} {θ σ : Fin K → ℝ} {μ β : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (hβ : β < totalStationaryVar θ σ) :
    marginalMSEG θ σ μ (marginalMSEGInv θ σ μ β) = β := by
  obtain ⟨τ₀, hEq⟩ := exists_marginalMSEG_eq hK hθ hσ hμ hβ
  rw [marginalMSEGInv_eq_of_marginalMSEG_eq hK hθ hσ hμ hEq, hEq]

/-- Galois equivalence $G^{-1}(\beta) \le \tau \iff \beta \le G(\tau)$. -/
theorem marginalMSEGInv_le_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ β : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (hβ : β < totalStationaryVar θ σ) (τ : ℝ) :
    marginalMSEGInv θ σ μ β ≤ τ ↔ β ≤ marginalMSEG θ σ μ τ := by
  rw [← (strictMono_marginalMSEG hK hθ hσ hμ).le_iff_le,
    marginalMSEG_marginalMSEGInv hK hθ hσ hμ hβ]

/-- Order equivalence $\tau \le G^{-1}(\beta) \iff G(\tau) \le \beta$. -/
theorem le_marginalMSEGInv_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ β : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (hβ : β < totalStationaryVar θ σ) (τ : ℝ) :
    τ ≤ marginalMSEGInv θ σ μ β ↔ marginalMSEG θ σ μ τ ≤ β := by
  rw [← (strictMono_marginalMSEG hK hθ hσ hμ).le_iff_le,
    marginalMSEG_marginalMSEGInv hK hθ hσ hμ hβ]

/-- Nonnegativity of $G^{-1}(\beta)$ when $G(0) \le \beta < \mathrm{totalStationaryVar}$. -/
theorem marginalMSEGInv_nonneg {K : ℕ} {θ σ : Fin K → ℝ} {μ β : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (hβ₀ : marginalMSEG θ σ μ 0 ≤ β) (hβ₁ : β < totalStationaryVar θ σ) :
    0 ≤ marginalMSEGInv θ σ μ β := by
  rwa [le_marginalMSEGInv_iff hK hθ hσ hμ hβ₁ 0]

/-- Strict positivity of $G^{-1}(\beta)$ when $G(0) < \beta < \mathrm{totalStationaryVar}$. -/
theorem marginalMSEGInv_pos {K : ℕ} {θ σ : Fin K → ℝ} {μ β : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (hβ₀ : marginalMSEG θ σ μ 0 < β) (hβ₁ : β < totalStationaryVar θ σ) :
    0 < marginalMSEGInv θ σ μ β := by
  rw [← not_le, marginalMSEGInv_le_iff hK hθ hσ hμ hβ₁ 0, not_le]; exact hβ₀

/-- Strict monotonicity of $G^{-1}$ on $(-\infty, \mathrm{totalStationaryVar})$. -/
theorem strictMonoOn_marginalMSEGInv {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ) :
    StrictMonoOn (marginalMSEGInv θ σ μ) (Set.Iio (totalStationaryVar θ σ)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  rw [← (strictMono_marginalMSEG hK hθ hσ hμ).lt_iff_lt,
    marginalMSEG_marginalMSEGInv hK hθ hσ hμ hβ₁,
    marginalMSEG_marginalMSEGInv hK hθ hσ hμ hβ₂]
  exact hlt

end Papers.arxiv_2209_11213

end
