module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11213.StationaryReformulation
public import Papers.arxiv_2209_11213.ThresholdFunctions

/-!
# Threshold Waiting Policies and Canonical `epochServiceMeasure` Expectations

This module develops the threshold waiting policy functionals and canonical measure-theoretic
expectations over `epochServiceMeasure` for Section IV of Banawan, Arafa, and Seddik, *"Timely
Multi-Process Estimation with Erasures"* (`arXiv:2209.11213v1`):

1. **Threshold Waiting Policy and Closed-Form Epoch Functionals**:
   $w_\tau(z) = [\tau - z]^+$ (`thresholdWaitPolicy`), expected epoch duration $D(\tau)$
   (`thresholdEpochDuration`), cumulative sum-MSE numerator $N(\tau)$ (`thresholdProcessMSENum`,
   `thresholdSumMSENum`), derivative identity
   $N'(\tau) = G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) F_{\tilde{Y}}(\tau)$, and
   long-term average sum MSE $N(\tau) / D(\tau)$ (`thresholdSumMSE`).
2. **Cumulative Marginal MSE Potential and Strict Convexity**:
   `cumMarginalMSE` $\int_0^\Gamma G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(u)\,du$, its
   bridge to `expMeasure μ`, linear growth bounds, and the strict subgradient convexity inequality
   around $w_\tau(z) = [\tau - z]^+$.
3. **Canonical Policy Expectations over `epochServiceMeasure`**:
   `policyExpectedWait`, `policyExpectedDuration`, `policyExpectedMSENum`, and `policySumMSE`
   defined directly as Bochner integrals with respect to `epochServiceMeasure K μ ε`, automatic
   integrability of `cumMarginalMSE θ σ μ (z + w z)` from `Integrable w (epochServiceMeasure ...)`,
   and exact closed-form evaluation on `thresholdWaitPolicy τ`.

## Main declarations

* `Papers.arxiv_2209_11213.thresholdWaitPolicy`: threshold waiting policy $w_\tau(z) =
  [\tau - z]^+$.
* `Papers.arxiv_2209_11213.thresholdEpochDuration`,
  `Papers.arxiv_2209_11213.thresholdProcessMSENum`,
  `Papers.arxiv_2209_11213.thresholdSumMSENum`, `Papers.arxiv_2209_11213.thresholdSumMSE`:
  closed-form epoch duration, sum-MSE numerator, and long-term average sum MSE under threshold
  $\tau$.
* `Papers.arxiv_2209_11213.hasDerivAt_thresholdSumMSENum`: fundamental derivative identity
  $N'(\tau) = G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) F_{\tilde{Y}}(\tau)$.
* `Papers.arxiv_2209_11213.cumMarginalMSE`,
  `Papers.arxiv_2209_11213.cumMarginalMSE_eq_sum_integral_expMeasure`,
  `Papers.arxiv_2209_11213.cumMarginalMSE_sub_threshold_gt`,
  `Papers.arxiv_2209_11213.cumMarginalMSE_sub_threshold_ge`: cumulative marginal MSE potential
  and convexity subgradient bounds.
* `Papers.arxiv_2209_11213.epochServicePDF`,
  `Papers.arxiv_2209_11213.policyExpectedWait`,
  `Papers.arxiv_2209_11213.policyExpectedDuration`,
  `Papers.arxiv_2209_11213.policyExpectedMSENum`,
  `Papers.arxiv_2209_11213.policySumMSE`: canonical `epochServiceMeasure` policy expectations.
* `Papers.arxiv_2209_11213.integrable_cumMarginalMSE_of_integrable`: automatic integrability of
  cumulative MSE under any nonnegative `epochServiceMeasure`-integrable waiting policy.
* `Papers.arxiv_2209_11213.policyExpectedWait_thresholdWaitPolicy`,
  `Papers.arxiv_2209_11213.policyExpectedDuration_thresholdWaitPolicy`,
  `Papers.arxiv_2209_11213.policyExpectedMSENum_thresholdWaitPolicy`,
  `Papers.arxiv_2209_11213.policySumMSE_thresholdWaitPolicy`: exact closed-form evaluations for
  threshold policies.

## Source correspondence

* Section IV, Problem (24) (, lines 204–207): `policyExpectedWait`,
  `policyExpectedDuration`, `policyExpectedMSENum`, `policySumMSE`.
* Section IV, Theorem 1, Eqs. (25)–(28) (, lines 210–224):
  `thresholdWaitPolicy`, `thresholdEpochDuration`, `thresholdProcessMSENum`,
  `thresholdSumMSENum`, `thresholdSumMSE`, `policyExpectedWait_thresholdWaitPolicy`,
  `policyExpectedMSENum_thresholdWaitPolicy`, `policySumMSE_thresholdWaitPolicy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

/-! ### 1. Threshold Waiting Policy and Closed-Form Epoch Functionals -/

/-- The threshold waiting policy $w_\tau(z) = [\tau - z]^+ = \max(\tau - z, 0)$. -/
def thresholdWaitPolicy (τ z : ℝ) : ℝ := max (τ - z) 0

/-- Unfolding lemma for `thresholdWaitPolicy`. -/
theorem thresholdWaitPolicy_def (τ z : ℝ) : thresholdWaitPolicy τ z = max (τ - z) 0 := by rfl

/-- The threshold waiting policy is nonnegative for all $\tau, z \in \mathbb{R}$. -/
theorem thresholdWaitPolicy_nonneg (τ z : ℝ) : 0 ≤ thresholdWaitPolicy τ z :=
  le_max_right (τ - z) 0

/-- When $z \le \tau$, the threshold waiting policy waits for $\tau - z$. -/
theorem thresholdWaitPolicy_of_le {τ z : ℝ} (h : z ≤ τ) : thresholdWaitPolicy τ z = τ - z :=
  max_eq_left (sub_nonneg.mpr h)

/-- When $\tau \le z$, the threshold waiting policy does not wait. -/
theorem thresholdWaitPolicy_of_ge {τ z : ℝ} (h : τ ≤ z) : thresholdWaitPolicy τ z = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- Adding the previous epoch service time $z$ to $[\tau - z]^+$ yields $\max(\tau, z)$. -/
@[simp, grind =]
theorem add_thresholdWaitPolicy (τ z : ℝ) : z + thresholdWaitPolicy τ z = max τ z := by
  rw [thresholdWaitPolicy_def, add_comm, ← max_add_add_right, sub_add_cancel, zero_add]

/-- Adding $[\tau - z]^+$ to the service time $z$ yields $\max(\tau, z)$. -/
@[simp, grind =]
theorem thresholdWaitPolicy_add (τ z : ℝ) : thresholdWaitPolicy τ z + z = max τ z := by
  rw [add_comm, add_thresholdWaitPolicy]

/-- Continuity of the threshold waiting policy $z \mapsto [\tau - z]^+$. -/
theorem continuous_thresholdWaitPolicy (τ : ℝ) : Continuous (thresholdWaitPolicy τ) := by
  rw [funext (thresholdWaitPolicy_def τ)]
  exact (continuous_const.sub continuous_id).max continuous_const

/-- Measurability of the threshold waiting policy $z \mapsto [\tau - z]^+$. -/
theorem measurable_thresholdWaitPolicy (τ : ℝ) : Measurable (thresholdWaitPolicy τ) :=
  (continuous_thresholdWaitPolicy τ).measurable

/-- Expected epoch duration $D(\tau) = H(\tau) + \frac{K}{\mu(1 - \epsilon)}$ under threshold
$\tau$. -/
def thresholdEpochDuration (K : ℕ) (μ ε τ : ℝ) : ℝ :=
  epochWaitH K μ ε τ + (K : ℝ) / (μ * (1 - ε))

/-- Unfolding lemma for `thresholdEpochDuration`. -/
theorem thresholdEpochDuration_def (K : ℕ) (μ ε τ : ℝ) :
    thresholdEpochDuration K μ ε τ = epochWaitH K μ ε τ + (K : ℝ) / (μ * (1 - ε)) := by rfl

/-- At threshold $\tau = 0$, the expected epoch duration equals $\frac{K}{\mu(1 - \epsilon)}$. -/
@[simp, grind =]
theorem thresholdEpochDuration_zero (K : ℕ) (μ ε : ℝ) :
    thresholdEpochDuration K μ ε 0 = (K : ℝ) / (μ * (1 - ε)) := by
  rw [thresholdEpochDuration_def, epochWaitH_zero, zero_add]

/-- Strict positivity of `thresholdEpochDuration K μ ε τ`. -/
theorem thresholdEpochDuration_pos {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    0 < thresholdEpochDuration K μ ε τ := by
  rw [thresholdEpochDuration_def]
  have h1 := epochWaitH_nonneg hK hμ hε₀ hε₁ hτ
  have h2 : 0 < (K : ℝ) / (μ * (1 - ε)) :=
    div_pos (Nat.cast_pos.mpr hK) (mul_pos hμ (sub_pos.mpr hε₁))
  linarith

/-- Derivative of `thresholdEpochDuration K μ ε` at $\tau \ge 0$:
$D'(\tau) = H'(\tau) = F_{\tilde{Y}}(\tau)$. -/
theorem hasDerivAt_thresholdEpochDuration {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    HasDerivAt (thresholdEpochDuration K μ ε) (epochCDF K μ ε τ) τ := by
  rw [funext (thresholdEpochDuration_def K μ ε)]
  exact (hasDerivAt_epochWaitH hK hμ hε₀ hε₁ hτ).add_const ((K : ℝ) / (μ * (1 - ε)))

/-- Continuity of `thresholdEpochDuration K μ ε` on $[0, \infty)$. -/
theorem continuousOn_thresholdEpochDuration {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ContinuousOn (thresholdEpochDuration K μ ε) (Set.Ici 0) := by
  rw [funext (thresholdEpochDuration_def K μ ε)]
  exact (continuousOn_epochWaitH hK hμ hε₀ hε₁).add continuousOn_const

/-- Strict monotonicity of `thresholdEpochDuration K μ ε` on $[0, \infty)$. -/
theorem strictMonoOn_thresholdEpochDuration {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    StrictMonoOn (thresholdEpochDuration K μ ε) (Set.Ici 0) := fun _ hτ₁ _ hτ₂ hlt ↦ by
  rw [thresholdEpochDuration_def, thresholdEpochDuration_def]
  linarith [strictMonoOn_epochWaitH hK hμ hε₀ hε₁ hτ₁ hτ₂ hlt]

/-- Expected cumulative epoch MSE numerator for a single Ornstein-Uhlenbeck process $(\theta_k,
\sigma_k)$ under threshold $\tau$. -/
def thresholdProcessMSENum (K : ℕ) (μ ε θ_k σ_k τ : ℝ) : ℝ :=
  (σ_k ^ 2 / (2 * θ_k)) * (thresholdEpochDuration K μ ε τ -
    (1 / (2 * θ_k)) * (μ / (2 * θ_k + μ)) * (1 - epochLaplaceF K μ ε θ_k τ))

/-- Unfolding lemma for `thresholdProcessMSENum`. -/
theorem thresholdProcessMSENum_def (K : ℕ) (μ ε θ_k σ_k τ : ℝ) :
    thresholdProcessMSENum K μ ε θ_k σ_k τ =
      (σ_k ^ 2 / (2 * θ_k)) * (thresholdEpochDuration K μ ε τ -
        (1 / (2 * θ_k)) * (μ / (2 * θ_k + μ)) * (1 - epochLaplaceF K μ ε θ_k τ)) := by rfl

/-- Derivative of `thresholdProcessMSENum K μ ε θ_k σ_k` at $\tau > 0$. -/
theorem hasDerivAt_thresholdProcessMSENum {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (σ_k : ℝ) (hτ : 0 < τ) :
    HasDerivAt (thresholdProcessMSENum K μ ε θ_k σ_k)
      ((σ_k ^ 2 / (2 * θ_k)) * (1 - (μ / (2 * θ_k + μ)) * Real.exp (-2 * θ_k * τ)) *
        epochCDF K μ ε τ) τ := by
  rw [funext (thresholdProcessMSENum_def K μ ε θ_k σ_k)]
  have hD := hasDerivAt_thresholdEpochDuration hK hμ hε₀ hε₁ hτ.le
  have h1F := (hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_epochLaplaceF hK hμ hε₀ hε₁ hθ hτ)
  have hterm := (hD.sub (h1F.const_mul ((1 / (2 * θ_k)) * (μ / (2 * θ_k + μ))))).const_mul
    (σ_k ^ 2 / (2 * θ_k))
  refine hterm.congr_deriv ?_
  have h2θ : 2 * θ_k ≠ 0 := by linarith
  field_simp [h2θ]; ring

/-- Continuity of `thresholdProcessMSENum K μ ε θ_k σ_k` on $[0, \infty)$. -/
theorem continuousOn_thresholdProcessMSENum {K : ℕ} {μ ε θ_k : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (σ_k : ℝ) :
    ContinuousOn (thresholdProcessMSENum K μ ε θ_k σ_k) (Set.Ici 0) := by
  rw [funext (thresholdProcessMSENum_def K μ ε θ_k σ_k)]
  exact continuousOn_const.mul ((continuousOn_thresholdEpochDuration hK hμ hε₀ hε₁).sub
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_epochLaplaceF hK hμ hε₀ hε₁ hθ))))

/-- Expected cumulative sum-MSE numerator $N(\tau)$ across all $K$ processes under threshold
$\tau$. -/
def thresholdSumMSENum {K : ℕ} (θ σ : Fin K → ℝ) (μ ε τ : ℝ) : ℝ :=
  ∑ k : Fin K, thresholdProcessMSENum K μ ε (θ k) (σ k) τ

/-- Unfolding lemma for `thresholdSumMSENum`. -/
theorem thresholdSumMSENum_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε τ : ℝ) :
    thresholdSumMSENum θ σ μ ε τ =
      ∑ k : Fin K, thresholdProcessMSENum K μ ε (θ k) (σ k) τ := by rfl

/-- Fundamental derivative identity $N'(\tau) = G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau)
F_{\tilde{Y}}(\tau)$ for $\tau > 0$. -/
theorem hasDerivAt_thresholdSumMSENum {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k) (hτ : 0 < τ) :
    HasDerivAt (thresholdSumMSENum θ σ μ ε)
      (marginalMSEG θ σ μ τ * epochCDF K μ ε τ) τ := by
  rw [funext (thresholdSumMSENum_def θ σ μ ε), marginalMSEG_def, Finset.sum_mul]
  exact HasDerivAt.fun_sum fun k _ ↦
    hasDerivAt_thresholdProcessMSENum hK hμ hε₀ hε₁ (hθ k) (σ k) hτ

/-- Continuity of `thresholdSumMSENum θ σ μ ε` on $[0, \infty)$. -/
theorem continuousOn_thresholdSumMSENum {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k) :
    ContinuousOn (thresholdSumMSENum θ σ μ ε) (Set.Ici 0) := by
  rw [funext (thresholdSumMSENum_def θ σ μ ε)]
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (continuousOn_thresholdProcessMSENum hK hμ hε₀ hε₁ (hθ k) (σ k)).add ih

/-- Long-term average sum MSE $N(\tau) / D(\tau)$ under threshold $\tau$. -/
def thresholdSumMSE {K : ℕ} (θ σ : Fin K → ℝ) (μ ε τ : ℝ) : ℝ :=
  thresholdSumMSENum θ σ μ ε τ / thresholdEpochDuration K μ ε τ

/-- Unfolding lemma for `thresholdSumMSE`. -/
theorem thresholdSumMSE_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε τ : ℝ) :
    thresholdSumMSE θ σ μ ε τ =
      thresholdSumMSENum θ σ μ ε τ / thresholdEpochDuration K μ ε τ := by rfl

/-- Continuity of `thresholdSumMSE θ σ μ ε` on $[0, \infty)$. -/
theorem continuousOn_thresholdSumMSE {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k) :
    ContinuousOn (thresholdSumMSE θ σ μ ε) (Set.Ici 0) := by
  rw [funext (thresholdSumMSE_def θ σ μ ε)]
  exact (continuousOn_thresholdSumMSENum hK hμ hε₀ hε₁ hθ).div
    (continuousOn_thresholdEpochDuration hK hμ hε₀ hε₁)
    fun τ hτ ↦ (thresholdEpochDuration_pos hK hμ hε₀ hε₁ hτ).ne'

/-! ### 2. Cumulative Marginal MSE Potential and Strict Convexity -/

/-- Cumulative marginal MSE potential $\int_0^\Gamma G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(u)
\,du$ over an epoch of duration $\Gamma$. -/
def cumMarginalMSE {K : ℕ} (θ σ : Fin K → ℝ) (μ Γ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Γ, marginalMSEG θ σ μ u

/-- Unfolding lemma for `cumMarginalMSE`. -/
theorem cumMarginalMSE_def {K : ℕ} (θ σ : Fin K → ℝ) (μ Γ : ℝ) :
    cumMarginalMSE θ σ μ Γ = ∫ u in (0 : ℝ)..Γ, marginalMSEG θ σ μ u := by rfl

/-- At duration $\Gamma = 0$, `cumMarginalMSE` vanishes. -/
@[simp, grind =]
theorem cumMarginalMSE_zero {K : ℕ} (θ σ : Fin K → ℝ) (μ : ℝ) :
    cumMarginalMSE θ σ μ 0 = 0 := by
  simp [cumMarginalMSE_def]

/-- Closed-form evaluation of `cumMarginalMSE` for $\theta_k \ne 0$. -/
theorem cumMarginalMSE_eq_sum {K : ℕ} (θ σ : Fin K → ℝ) (μ Γ : ℝ) (hθ : ∀ k, θ k ≠ 0) :
    cumMarginalMSE θ σ μ Γ =
      ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) *
        (Γ - (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) * (1 - Real.exp (-2 * θ k * Γ))) := by
  rw [cumMarginalMSE_def]
  let F : ℝ → ℝ := fun u ↦ ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) *
    (u - (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) * (1 - Real.exp (-2 * θ k * u)))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) Γ, HasDerivAt F (marginalMSEG θ σ μ u) u := by
    intro u _; rw [marginalMSEG_def]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h2θ : 2 * θ k ≠ 0 := mul_ne_zero two_ne_zero (hθ k)
    have hlin : HasDerivAt (fun x : ℝ ↦ -2 * θ k * x) (-2 * θ k) u := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id u).const_mul (-2 * θ k)
    have h1 := (hasDerivAt_const u (1 : ℝ)).sub hlin.exp
    have h2 := ((hasDerivAt_id u).sub
      (h1.const_mul ((1 / (2 * θ k)) * (μ / (2 * θ k + μ))))).const_mul (σ k ^ 2 / (2 * θ k))
    refine h2.congr_deriv ?_
    have hcancel : (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) *
        (0 - Real.exp (-2 * θ k * u) * (-2 * θ k)) =
        (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * u) := by
      calc (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) * (0 - Real.exp (-2 * θ k * u) * (-2 * θ k))
          = ((2 * θ k) / (2 * θ k)) * ((μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * u)) := by ring
        _ = (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * u) := by rw [div_self h2θ, one_mul]
    rw [hcancel]
  have hint : IntervalIntegrable (marginalMSEG θ σ μ) volume 0 Γ :=
    (continuous_marginalMSEG θ σ μ).intervalIntegrable 0 Γ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := Finset.sum_eq_zero fun k _ ↦ by simp
  rw [hF0, sub_zero]

/-- For $\mu > 0$ and $\theta_k > 0$, `cumMarginalMSE` equals the sum over all $K$ processes of
the expected `epochMSEIntegral` under `expMeasure μ`. -/
theorem cumMarginalMSE_eq_sum_integral_expMeasure {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hθ : ∀ k, 0 < θ k) (Γ : ℝ) :
    cumMarginalMSE θ σ μ Γ =
      ∑ k : Fin K, ∫ y, epochMSEIntegral (θ k) (σ k) y Γ ∂(ProbabilityTheory.expMeasure μ) := by
  rw [cumMarginalMSE_eq_sum θ σ μ Γ (fun k ↦ (hθ k).ne')]
  exact Finset.sum_congr rfl fun k _ ↦ (integral_epochMSEIntegral_expMeasure hμ (hθ k) (σ k) Γ).symm

/-- Fundamental Theorem of Calculus for `cumMarginalMSE`. -/
theorem hasDerivAt_cumMarginalMSE {K : ℕ} (θ σ : Fin K → ℝ) (μ Γ : ℝ) :
    HasDerivAt (cumMarginalMSE θ σ μ) (marginalMSEG θ σ μ Γ) Γ := by
  rw [funext (cumMarginalMSE_def θ σ μ)]
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_marginalMSEG θ σ μ).intervalIntegrable 0 Γ)
    ((continuous_marginalMSEG θ σ μ).stronglyMeasurableAtFilter volume (𝓝 Γ))
    (continuous_marginalMSEG θ σ μ).continuousAt

/-- Global continuity of `cumMarginalMSE θ σ μ`. -/
theorem continuous_cumMarginalMSE {K : ℕ} (θ σ : Fin K → ℝ) (μ : ℝ) :
    Continuous (cumMarginalMSE θ σ μ) :=
  continuous_iff_continuousAt.mpr fun Γ ↦ (hasDerivAt_cumMarginalMSE θ σ μ Γ).continuousAt

/-- Nonnegativity of `marginalMSEG θ σ μ u` for $u \ge 0$, $\theta_k > 0$, $\mu > 0$. -/
private theorem marginalMSEG_nonneg_of_nonneg {K : ℕ} {θ σ : Fin K → ℝ} {μ u : ℝ}
    (hθ : ∀ k, 0 < θ k) (hμ : 0 < μ) (hu : 0 ≤ u) :
    0 ≤ marginalMSEG θ σ μ u := by
  rw [marginalMSEG_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hθk := hθ k
  have hvar : 0 ≤ σ k ^ 2 / (2 * θ k) := by positivity
  have hrat : μ / (2 * θ k + μ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hexp : Real.exp (-2 * θ k * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hprod : (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * u) ≤ 1 := by
    calc (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * u)
        ≤ 1 * 1 := mul_le_mul hrat hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  exact mul_nonneg hvar (sub_nonneg.mpr hprod)

/-- Nonnegativity of `cumMarginalMSE θ σ μ Γ` for $\Gamma \ge 0$. -/
theorem cumMarginalMSE_nonneg {K : ℕ} {θ σ : Fin K → ℝ} {μ Γ : ℝ}
    (hθ : ∀ k, 0 < θ k) (hμ : 0 < μ) (hΓ : 0 ≤ Γ) :
    0 ≤ cumMarginalMSE θ σ μ Γ := by
  rw [cumMarginalMSE_def]
  exact intervalIntegral.integral_nonneg hΓ fun u hu ↦
    marginalMSEG_nonneg_of_nonneg hθ hμ hu.1

/-- Linear upper bound `cumMarginalMSE θ σ μ Γ ≤ totalStationaryVar θ σ * Γ` for $\Gamma \ge 0$. -/
theorem cumMarginalMSE_le_mul {K : ℕ} {θ σ : Fin K → ℝ} {μ Γ : ℝ}
    (hθ : ∀ k, 0 < θ k) (hμ : 0 < μ) (hΓ : 0 ≤ Γ) :
    cumMarginalMSE θ σ μ Γ ≤ totalStationaryVar θ σ * Γ := by
  rw [cumMarginalMSE_def]
  have hle : (∫ u in (0 : ℝ)..Γ, marginalMSEG θ σ μ u) ≤
      ∫ _u in (0 : ℝ)..Γ, totalStationaryVar θ σ := by
    refine intervalIntegral.integral_mono_on hΓ
      ((continuous_marginalMSEG θ σ μ).intervalIntegrable 0 Γ)
      intervalIntegrable_const fun u _ ↦ ?_
    rw [marginalMSEG_def, totalStationaryVar_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hθk := hθ k
    have hvar : 0 ≤ σ k ^ 2 / (2 * θ k) := by positivity
    have hpos : 0 ≤ (μ / (2 * θ k + μ)) * Real.exp (-2 * θ k * u) :=
      mul_nonneg (div_nonneg hμ.le (by linarith)) (Real.exp_pos _).le
    nlinarith
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle

/-- Linear lower bound for `cumMarginalMSE θ σ μ Γ`: for all $\Gamma \in \mathbb{R}$,
`totalStationaryVar θ σ * Γ - C ≤ cumMarginalMSE θ σ μ Γ` where
`C = ∑ k, (σ k ^ 2 / (2 * θ k)) * ((1 / (2 * θ k)) * (μ / (2 * θ k + μ)))`. -/
theorem totalStationaryVar_mul_sub_le_cumMarginalMSE {K : ℕ} {θ σ : Fin K → ℝ} {μ Γ : ℝ}
    (hθ : ∀ k, 0 < θ k) (hμ : 0 < μ) :
    totalStationaryVar θ σ * Γ -
      ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) * ((1 / (2 * θ k)) * (μ / (2 * θ k + μ))) ≤
      cumMarginalMSE θ σ μ Γ := by
  rw [cumMarginalMSE_eq_sum θ σ μ Γ (fun k ↦ (hθ k).ne'), totalStationaryVar_def,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hθk := hθ k
  have hcoeff : 0 ≤ (σ k ^ 2 / (2 * θ k)) * ((1 / (2 * θ k)) * (μ / (2 * θ k + μ))) := by
    positivity
  have h1sub : 1 - Real.exp (-2 * θ k * Γ) ≤ 1 := by linarith [Real.exp_pos (-2 * θ k * Γ)]
  nlinarith

/-- Strict convexity subgradient inequality for `cumMarginalMSE` around $w^*(z) = [\tau - z]^+$
when $w_z \ge 0$ and $w_z \ne [\tau - z]^+$. -/
theorem cumMarginalMSE_sub_threshold_gt {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (τ z : ℝ) {w_z : ℝ} (hw : 0 ≤ w_z) (hne : w_z ≠ thresholdWaitPolicy τ z) :
    marginalMSEG θ σ μ τ * (w_z - thresholdWaitPolicy τ z) <
      cumMarginalMSE θ σ μ (z + w_z) - cumMarginalMSE θ σ μ (z + thresholdWaitPolicy τ z) := by
  set a := z + thresholdWaitPolicy τ z; set b := z + w_z
  have hba : b - a = w_z - thresholdWaitPolicy τ z := by dsimp [a, b]; ring
  have hab_ne : a ≠ b := fun h ↦ hne (by linarith)
  have ha_max : a = max τ z := add_thresholdWaitPolicy τ z
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cumMarginalMSE θ σ μ)
      (marginalMSEG θ σ μ) hlt (continuous_cumMarginalMSE θ σ μ).continuousOn
      (fun u _ ↦ hasDerivAt_cumMarginalMSE θ σ μ u)
    have hdiff_pos : 0 < b - a := sub_pos.mpr hlt
    have hEq : cumMarginalMSE θ σ μ b - cumMarginalMSE θ σ μ a =
        marginalMSEG θ σ μ c * (b - a) := (eq_div_iff hdiff_pos.ne').mp hslope |>.symm
    have hτc : τ < c := lt_of_le_of_lt (ha_max ▸ le_max_left τ z) hc.1
    rw [← hba, hEq]
    exact mul_lt_mul_of_pos_right (strictMono_marginalMSEG hK hθ hσ hμ hτc) hdiff_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cumMarginalMSE θ σ μ)
      (marginalMSEG θ σ μ) hgt (continuous_cumMarginalMSE θ σ μ).continuousOn
      (fun u _ ↦ hasDerivAt_cumMarginalMSE θ σ μ u)
    have hdiff_pos : 0 < a - b := sub_pos.mpr hgt
    have hEq1 : cumMarginalMSE θ σ μ a - cumMarginalMSE θ σ μ b =
        marginalMSEG θ σ μ c * (a - b) := (eq_div_iff hdiff_pos.ne').mp hslope |>.symm
    have hEq : cumMarginalMSE θ σ μ b - cumMarginalMSE θ σ μ a =
        marginalMSEG θ σ μ c * (b - a) := by linarith
    have hza : z < a := lt_of_le_of_lt (le_add_of_nonneg_right hw) hgt
    have ha_eq_τ : a = τ := by
      rcases max_choice τ z with hmax | hmax
      · exact ha_max.trans hmax
      · exfalso; linarith [ha_max.trans hmax]
    have hcτ : c < τ := ha_eq_τ ▸ hc.2
    rw [← hba, hEq]
    exact mul_lt_mul_of_neg_right (strictMono_marginalMSEG hK hθ hσ hμ hcτ) (sub_neg.mpr hgt)

/-- Convexity subgradient inequality for `cumMarginalMSE` around $w^*(z) = [\tau - z]^+$ for any
$w_z \ge 0$. -/
theorem cumMarginalMSE_sub_threshold_ge {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    (τ z : ℝ) {w_z : ℝ} (hw : 0 ≤ w_z) :
    marginalMSEG θ σ μ τ * (w_z - thresholdWaitPolicy τ z) ≤
      cumMarginalMSE θ σ μ (z + w_z) - cumMarginalMSE θ σ μ (z + thresholdWaitPolicy τ z) := by
  rcases eq_or_ne w_z (thresholdWaitPolicy τ z) with rfl | hne
  · simp
  · exact (cumMarginalMSE_sub_threshold_gt hK hθ hσ hμ τ z hw hne).le

/-! ### 3. Canonical Policy Expectations over `epochServiceMeasure` -/

/-- Probability density function $f_{\tilde{Y}}(z)$ of the total epoch service time $\tilde{Y}$. -/
def epochServicePDF (K : ℕ) (μ ε z : ℝ) : ℝ :=
  ∑' n : ℕ, negBinomWeight K ε n * ProbabilityTheory.gammaPDFReal ((n + K : ℕ) : ℝ) μ z

/-- Unfolding lemma for `epochServicePDF`. -/
theorem epochServicePDF_def (K : ℕ) (μ ε z : ℝ) :
    epochServicePDF K μ ε z =
      ∑' n : ℕ, negBinomWeight K ε n * ProbabilityTheory.gammaPDFReal ((n + K : ℕ) : ℝ) μ z := by
  rfl

/-- Nonnegativity of `epochServicePDF K μ ε z`. -/
theorem epochServicePDF_nonneg {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (z : ℝ) :
    0 ≤ epochServicePDF K μ ε z := by
  rw [epochServicePDF_def]
  refine tsum_nonneg fun n ↦ mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) ?_
  exact ProbabilityTheory.gammaPDFReal_nonneg (Nat.cast_pos.mpr (Nat.le_add_left_of_le hK)) hμ z

/-- Expected epoch waiting time $\mathbb{E}[w(\tilde{Y})]$ of a stationary deterministic waiting
policy $w$ with respect to the canonical negative-binomial–Erlang law `epochServiceMeasure`. -/
def policyExpectedWait (K : ℕ) (μ ε : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ z, w z ∂(epochServiceMeasure K μ ε)

/-- Unfolding lemma for `policyExpectedWait`. -/
theorem policyExpectedWait_def (K : ℕ) (μ ε : ℝ) (w : ℝ → ℝ) :
    policyExpectedWait K μ ε w = ∫ z, w z ∂(epochServiceMeasure K μ ε) := by rfl

/-- Expected epoch duration $\mathbb{E}[\Gamma] = \mathbb{E}[\tilde{Y} + w(\tilde{Y})]$ under
waiting policy $w$ with respect to `epochServiceMeasure`. -/
def policyExpectedDuration (K : ℕ) (μ ε : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ z, (z + w z) ∂(epochServiceMeasure K μ ε)

/-- Unfolding lemma for `policyExpectedDuration`. -/
theorem policyExpectedDuration_def (K : ℕ) (μ ε : ℝ) (w : ℝ → ℝ) :
    policyExpectedDuration K μ ε w = ∫ z, (z + w z) ∂(epochServiceMeasure K μ ε) := by rfl

/-- Expected cumulative sum-MSE numerator $\mathbb{E}[\mathrm{cumMarginalMSE}(\tilde{Y} +
w(\tilde{Y}))]$ under waiting policy $w$ with respect to `epochServiceMeasure`. -/
def policyExpectedMSENum {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ z, cumMarginalMSE θ σ μ (z + w z) ∂(epochServiceMeasure K μ ε)

/-- Unfolding lemma for `policyExpectedMSENum`. -/
theorem policyExpectedMSENum_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) (w : ℝ → ℝ) :
    policyExpectedMSENum θ σ μ ε w =
      ∫ z, cumMarginalMSE θ σ μ (z + w z) ∂(epochServiceMeasure K μ ε) := by rfl

/-- Long-term average sum MSE $\mathbb{E}[\mathrm{cumMarginalMSE}(\Gamma)] / \mathbb{E}[\Gamma]$
achieved by a deterministic waiting policy $w$. -/
def policySumMSE {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) (w : ℝ → ℝ) : ℝ :=
  policyExpectedMSENum θ σ μ ε w / policyExpectedDuration K μ ε w

/-- Unfolding lemma for `policySumMSE`. -/
theorem policySumMSE_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) (w : ℝ → ℝ) :
    policySumMSE θ σ μ ε w =
      policyExpectedMSENum θ σ μ ε w / policyExpectedDuration K μ ε w := by rfl

/-- Decomposition $\mathbb{E}[\tilde{Y} + w(\tilde{Y})] = \mathbb{E}[w(\tilde{Y})] +
\frac{K}{\mu(1 - \epsilon)}$ for any `epochServiceMeasure`-integrable waiting policy $w$. -/
theorem policyExpectedDuration_eq_add {K : ℕ} {μ ε : ℝ} {w : ℝ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hw : Integrable w (epochServiceMeasure K μ ε)) :
    policyExpectedDuration K μ ε w =
      policyExpectedWait K μ ε w + (K : ℝ) / (μ * (1 - ε)) := by
  rw [policyExpectedDuration_def, policyExpectedWait_def,
    integral_add (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁) hw,
    integral_id_epochServiceMeasure hK hμ hε₀ hε₁, add_comm]

/-- Nonnegativity of `policyExpectedWait` for a.e. nonnegative policies. -/
theorem policyExpectedWait_nonneg_of_ae_nonneg {K : ℕ} {μ ε : ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z) :
    0 ≤ policyExpectedWait K μ ε w :=
  integral_nonneg_of_ae hw_nonneg

/-- Strict positivity of `policyExpectedDuration` for a.e. nonnegative integrable policies. -/
theorem policyExpectedDuration_pos_of_ae_nonneg {K : ℕ} {μ ε : ℝ} {w : ℝ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    0 < policyExpectedDuration K μ ε w := by
  rw [policyExpectedDuration_eq_add hK hμ hε₀ hε₁ hw_int]
  have h1 := policyExpectedWait_nonneg_of_ae_nonneg hw_nonneg
  have h2 : 0 < (K : ℝ) / (μ * (1 - ε)) :=
    div_pos (Nat.cast_pos.mpr hK) (mul_pos hμ (sub_pos.mpr hε₁))
  linarith

/-- Automatic integrability of the cumulative epoch MSE `z ↦ cumMarginalMSE θ σ μ (z + w z)`
under `epochServiceMeasure K μ ε` for any a.e. nonnegative integrable waiting policy `w`. -/
theorem integrable_cumMarginalMSE_of_integrable {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ} {w : ℝ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    Integrable (fun z ↦ cumMarginalMSE θ σ μ (z + w z)) (epochServiceMeasure K μ ε) := by
  have hsum_int : Integrable (fun z ↦ z + w z) (epochServiceMeasure K μ ε) :=
    (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁).add hw_int
  refine Integrable.mono' (hsum_int.const_mul (totalStationaryVar θ σ))
    ((continuous_cumMarginalMSE θ σ μ).comp_aestronglyMeasurable hsum_int.aestronglyMeasurable) ?_
  filter_upwards [ae_pos_epochServiceMeasure K μ ε, hw_nonneg] with z hz hwz
  have hzw : 0 ≤ z + w z := add_nonneg hz.le hwz
  rw [Real.norm_of_nonneg (cumMarginalMSE_nonneg hθ hμ hzw)]
  exact cumMarginalMSE_le_mul hθ hμ hzw

/-- Integrability of `thresholdWaitPolicy τ` ($\tau \ge 0$) under `epochServiceMeasure K μ ε`. -/
theorem integrable_thresholdWaitPolicy_epochServiceMeasure {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    Integrable (thresholdWaitPolicy τ) (epochServiceMeasure K μ ε) := by
  have : IsProbabilityMeasure (epochServiceMeasure K μ ε) :=
    isProbabilityMeasure_epochServiceMeasure hK hμ hε₀ hε₁
  refine Integrable.mono' (integrable_const τ)
    (measurable_thresholdWaitPolicy τ).aestronglyMeasurable ?_
  filter_upwards [ae_pos_epochServiceMeasure K μ ε] with z hz
  rw [Real.norm_of_nonneg (thresholdWaitPolicy_nonneg τ z), thresholdWaitPolicy_def]
  exact max_le (by linarith) hτ

/-- Integral of `gammaPDFReal a r` over a measurable set $s$ equals `(gammaMeasure a r).real s`. -/
private theorem setIntegral_gammaPDFReal_eq_measureReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ z in s, ProbabilityTheory.gammaPDFReal a r z =
      (ProbabilityTheory.gammaMeasure a r).real s := by
  have h1 := TauCeti.Probability.integral_gammaMeasure_eq ha hr (s.indicator (1 : ℝ → ℝ))
  rw [integral_indicator_one hs] at h1; rw [h1, ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ s <;> simp [hz]

/-- Transfer of expectation against `gammaMeasure a r` to a density integral on $(0, \infty)$. -/
private theorem integral_gammaMeasure_eq_setIntegral_Ioi
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ z, f z ∂(ProbabilityTheory.gammaMeasure a r) =
      ∫ z in Set.Ioi (0 : ℝ), f z * ProbabilityTheory.gammaPDFReal a r z := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hz.le, smul_eq_mul, mul_comm]

/-- Integrability of `z ↦ thresholdWaitPolicy τ z * gammaPDFReal (ρ : ℝ) μ z` on $(0, \infty)$. -/
private theorem integrableOn_Ioi_thresholdWaitPolicy_mul_gammaPDFReal {μ τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    IntegrableOn (fun z ↦ thresholdWaitPolicy τ z * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z)
      (Set.Ioi (0 : ℝ)) := by
  have hρ' : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hint_pdf := TauCeti.Probability.integrable_gammaPDFReal hρ' hμ
  refine Integrable.mono' (hint_pdf.integrableOn.const_mul τ)
    (((measurable_thresholdWaitPolicy τ).mul
      (ProbabilityTheory.measurable_gammaPDFReal (ρ : ℝ) μ)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz0 : 0 < z := hz
  have hpdf_nonneg := ProbabilityTheory.gammaPDFReal_nonneg hρ' hμ z
  rw [Real.norm_of_nonneg (mul_nonneg (thresholdWaitPolicy_nonneg τ z) hpdf_nonneg)]
  refine mul_le_mul_of_nonneg_right ?_ hpdf_nonneg
  rw [thresholdWaitPolicy_def]; exact max_le (by linarith) hτ

/-- Under `gammaMeasure (ρ : ℝ) μ`, the expectation of `thresholdWaitPolicy τ` ($\tau \ge 0$)
equals `erlangWaitTerm μ τ ρ`. -/
theorem integral_thresholdWaitPolicy_gammaMeasure {μ τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    ∫ z, thresholdWaitPolicy τ z ∂(ProbabilityTheory.gammaMeasure (ρ : ℝ) μ) =
      erlangWaitTerm μ τ ρ := by
  have hρ' : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  rw [integral_gammaMeasure_eq_setIntegral_Ioi hρ' hμ]
  have hint_w := integrableOn_Ioi_thresholdWaitPolicy_mul_gammaPDFReal hρ hμ hτ
  rw [← Set.Ioc_union_Ioi_eq_Ioi hτ,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_w.mono_set Set.Ioc_subset_Ioi_self) (hint_w.mono_set (Set.Ioi_subset_Ioi hτ))]
  have h_tail : (∫ z in Set.Ioi τ,
      thresholdWaitPolicy τ z * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [thresholdWaitPolicy_of_ge (le_of_lt hz), zero_mul]]; simp
  have h_head : (∫ z in Set.Ioc (0 : ℝ) τ,
      thresholdWaitPolicy τ z * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z) =
      erlangWaitTerm μ τ ρ := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by rw [thresholdWaitPolicy_of_le hz.2],
      ← intervalIntegral.integral_of_le hτ, ← erlangWaitTerm_eq_integral_gammaPDFReal hρ hμ hτ]
  rw [h_head, h_tail, add_zero]

/-- Integrability of `z ↦ exp (-2 * θ_k * max τ z) * gammaPDFReal (ρ : ℝ) μ z` on $(0, \infty)$. -/
private theorem integrableOn_Ioi_exp_max_mul_gammaPDFReal {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    IntegrableOn
      (fun z ↦ Real.exp (-2 * θ_k * max τ z) * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z)
      (Set.Ioi (0 : ℝ)) := by
  have hρ' : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hint_pdf : IntegrableOn (ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ) (Set.Ioi (0 : ℝ)) :=
    (TauCeti.Probability.integrable_gammaPDFReal hρ' hμ).integrableOn
  have hmeas_exp : Measurable (fun z : ℝ ↦ Real.exp (-2 * θ_k * max τ z)) := by fun_prop
  refine Integrable.mono' hint_pdf
    ((hmeas_exp.mul (ProbabilityTheory.measurable_gammaPDFReal (ρ : ℝ) μ)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
  have hpdf_nonneg := ProbabilityTheory.gammaPDFReal_nonneg hρ' hμ z
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hpdf_nonneg)]
  have hexp_le : Real.exp (-2 * θ_k * max τ z) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hmax_nonneg : 0 ≤ max τ z := hτ.trans (le_max_left τ z)
    nlinarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le hpdf_nonneg

/-- Under `gammaMeasure (ρ : ℝ) μ`, the expectation of `z ↦ exp (-2 * θ_k * max τ z)` equals
`erlangLaplaceTerm μ θ_k τ ρ`. -/
theorem integral_exp_max_gammaMeasure {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    ∫ z, Real.exp (-2 * θ_k * max τ z) ∂(ProbabilityTheory.gammaMeasure (ρ : ℝ) μ) =
      erlangLaplaceTerm μ θ_k τ ρ := by
  have hρ' : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have h2θμ : 0 < 2 * θ_k + μ := by linarith
  rw [integral_gammaMeasure_eq_setIntegral_Ioi hρ' hμ]
  have hint := integrableOn_Ioi_exp_max_mul_gammaPDFReal hρ hμ hθ hτ
  rw [← Set.Ioc_union_Ioi_eq_Ioi hτ,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hτ))]
  have h_head : (∫ z in Set.Ioc (0 : ℝ) τ,
      Real.exp (-2 * θ_k * max τ z) * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z) =
      Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) ρ := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by rw [max_eq_left hz.2],
      integral_const_mul, setIntegral_gammaPDFReal_eq_measureReal hρ' hμ measurableSet_Ioc,
      TauCeti.Probability.measureReal_Ioc_gammaMeasure hρ' hμ hτ, mul_zero,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero, normIncompleteGamma_def]
  have h_tail : (∫ z in Set.Ioi τ,
      Real.exp (-2 * θ_k * max τ z) * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z) =
      (μ / (2 * θ_k + μ)) ^ ρ * (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) ρ) := by
    have hshift : ∀ z ∈ Set.Ioi τ,
        Real.exp (-2 * θ_k * max τ z) * ProbabilityTheory.gammaPDFReal (ρ : ℝ) μ z =
          (μ / (2 * θ_k + μ)) ^ ρ *
            ProbabilityTheory.gammaPDFReal (ρ : ℝ) (2 * θ_k + μ) z := by
      intro z hz; have hz0 : 0 ≤ z := hτ.trans (le_of_lt hz)
      rw [max_eq_right (le_of_lt hz), TauCeti.Probability.gammaPDFReal_nat_eq hρ hz0,
        TauCeti.Probability.gammaPDFReal_nat_eq hρ hz0]
      have hexp : Real.exp (-2 * θ_k * z) * Real.exp (-(μ * z)) =
          Real.exp (-((2 * θ_k + μ) * z)) := by rw [← Real.exp_add]; congr 1; ring
      have hpow : (μ / (2 * θ_k + μ)) ^ ρ * (2 * θ_k + μ) ^ ρ = μ ^ ρ :=
        div_pow μ (2 * θ_k + μ) ρ ▸ div_mul_cancel₀ (μ ^ ρ) (pow_ne_zero ρ h2θμ.ne')
      calc Real.exp (-2 * θ_k * z) *
            (μ ^ ρ / ((ρ - 1).factorial : ℝ) * z ^ (ρ - 1) * Real.exp (-(μ * z)))
          = μ ^ ρ / ((ρ - 1).factorial : ℝ) * z ^ (ρ - 1) *
              (Real.exp (-2 * θ_k * z) * Real.exp (-(μ * z))) := by ring
        _ = ((μ / (2 * θ_k + μ)) ^ ρ * (2 * θ_k + μ) ^ ρ) / ((ρ - 1).factorial : ℝ) *
              z ^ (ρ - 1) * Real.exp (-((2 * θ_k + μ) * z)) := by rw [hexp, hpow]
        _ = (μ / (2 * θ_k + μ)) ^ ρ *
              ((2 * θ_k + μ) ^ ρ / ((ρ - 1).factorial : ℝ) * z ^ (ρ - 1) *
                Real.exp (-((2 * θ_k + μ) * z))) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hshift, integral_const_mul,
      setIntegral_gammaPDFReal_eq_measureReal hρ' h2θμ measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gammaMeasure hρ' h2θμ, normIncompleteGamma_def]
  rw [h_head, h_tail, erlangLaplaceTerm_def]

/-- Expected waiting time of `thresholdWaitPolicy τ` ($\tau \ge 0$) under `epochServiceMeasure`
equals `epochWaitH K μ ε τ`. -/
theorem policyExpectedWait_thresholdWaitPolicy {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    policyExpectedWait K μ ε (thresholdWaitPolicy τ) = epochWaitH K μ ε τ := by
  rw [policyExpectedWait_def,
    integral_epochServiceMeasure_eq_tsum hK hε₀ hε₁
      (integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₀ hε₁ hτ),
    epochWaitH_def]
  exact tsum_congr fun n ↦ by
    rw [integral_thresholdWaitPolicy_gammaMeasure (Nat.le_add_left_of_le hK) hμ hτ]

/-- Expected epoch duration of `thresholdWaitPolicy τ` ($\tau \ge 0$) under `epochServiceMeasure`
equals `thresholdEpochDuration K μ ε τ`. -/
theorem policyExpectedDuration_thresholdWaitPolicy {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    policyExpectedDuration K μ ε (thresholdWaitPolicy τ) = thresholdEpochDuration K μ ε τ := by
  rw [policyExpectedDuration_eq_add hK hμ hε₀ hε₁
      (integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₀ hε₁ hτ),
    thresholdEpochDuration_def, policyExpectedWait_thresholdWaitPolicy hK hμ hε₀ hε₁ hτ]

/-- Integrability of `z ↦ exp (-2 * θ_k * max τ z)` under `epochServiceMeasure K μ ε`. -/
private theorem integrable_exp_max_epochServiceMeasure {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    Integrable (fun z ↦ Real.exp (-2 * θ_k * max τ z)) (epochServiceMeasure K μ ε) := by
  have : IsProbabilityMeasure (epochServiceMeasure K μ ε) :=
    isProbabilityMeasure_epochServiceMeasure hK hμ hε₀ hε₁
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (by fun_prop : Measurable (fun z : ℝ ↦ Real.exp (-2 * θ_k * max τ z))).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have hmax : 0 ≤ max τ z := hτ.trans (le_max_left τ z)
  nlinarith

/-- Expectation of `z ↦ exp (-2 * θ_k * max τ z)` under `epochServiceMeasure K μ ε` equals
`epochLaplaceF K μ ε θ_k τ`. -/
theorem integral_exp_max_epochServiceMeasure {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    ∫ z, Real.exp (-2 * θ_k * max τ z) ∂(epochServiceMeasure K μ ε) =
      epochLaplaceF K μ ε θ_k τ := by
  rw [integral_epochServiceMeasure_eq_tsum hK hε₀ hε₁
      (integrable_exp_max_epochServiceMeasure hK hμ hε₀ hε₁ hθ hτ),
    epochLaplaceF_def]
  exact tsum_congr fun n ↦ by
    rw [integral_exp_max_gammaMeasure (Nat.le_add_left_of_le hK) hμ hθ hτ]

/-- Expected cumulative sum-MSE numerator of `thresholdWaitPolicy τ` ($\tau \ge 0$) under
`epochServiceMeasure` equals `thresholdSumMSENum θ σ μ ε τ`. -/
theorem policyExpectedMSENum_thresholdWaitPolicy {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k) (hτ : 0 ≤ τ) :
    policyExpectedMSENum θ σ μ ε (thresholdWaitPolicy τ) = thresholdSumMSENum θ σ μ ε τ := by
  have : IsProbabilityMeasure (epochServiceMeasure K μ ε) :=
    isProbabilityMeasure_epochServiceMeasure hK hμ hε₀ hε₁
  have hdur_int : Integrable (fun z ↦ z + thresholdWaitPolicy τ z) (epochServiceMeasure K μ ε) :=
    (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁).add
      (integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₀ hε₁ hτ)
  rw [policyExpectedMSENum_def, thresholdSumMSENum_def]
  have hfun : (fun z ↦ cumMarginalMSE θ σ μ (z + thresholdWaitPolicy τ z)) =
      fun z ↦ ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) *
        ((z + thresholdWaitPolicy τ z) -
          (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) * (1 - Real.exp (-2 * θ k * max τ z))) := by
    ext z
    rw [cumMarginalMSE_eq_sum θ σ μ _ (fun k ↦ (hθ k).ne')]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_thresholdWaitPolicy]
  rw [hfun]
  have hterm_int : ∀ k : Fin K, Integrable (fun z ↦ (σ k ^ 2 / (2 * θ k)) *
      ((z + thresholdWaitPolicy τ z) -
        (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) * (1 - Real.exp (-2 * θ k * max τ z))))
      (epochServiceMeasure K μ ε) := fun k ↦ by
    have hexp_int := integrable_exp_max_epochServiceMeasure hK hμ hε₀ hε₁ (hθ k) hτ
    exact (hdur_int.sub (((integrable_const (1 : ℝ)).sub hexp_int).const_mul _)).const_mul _
  have hsum_int : ∀ s : Finset (Fin K),
      Integrable (fun z ↦ ∑ k ∈ s, (σ k ^ 2 / (2 * θ k)) *
        ((z + thresholdWaitPolicy τ z) -
          (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) * (1 - Real.exp (-2 * θ k * max τ z))))
        (epochServiceMeasure K μ ε) ∧
      ∫ z, (∑ k ∈ s, (σ k ^ 2 / (2 * θ k)) *
        ((z + thresholdWaitPolicy τ z) -
          (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) * (1 - Real.exp (-2 * θ k * max τ z))))
        ∂(epochServiceMeasure K μ ε) =
      ∑ k ∈ s, ∫ z, (σ k ^ 2 / (2 * θ k)) *
        ((z + thresholdWaitPolicy τ z) -
          (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) * (1 - Real.exp (-2 * θ k * max τ z)))
        ∂(epochServiceMeasure K μ ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact ⟨(hterm_int k).add ih.1, by rw [integral_add (hterm_int k) ih.1, ih.2]⟩
  rw [(hsum_int Finset.univ).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp_int := integrable_exp_max_epochServiceMeasure hK hμ hε₀ hε₁ (hθ k) hτ
  have hsub_int : Integrable (fun z ↦ 1 - Real.exp (-2 * θ k * max τ z))
      (epochServiceMeasure K μ ε) := (integrable_const (1 : ℝ)).sub hexp_int
  rw [integral_const_mul, integral_sub hdur_int (hsub_int.const_mul _), integral_const_mul,
    integral_sub (integrable_const (1 : ℝ)) hexp_int, integral_const, probReal_univ, one_smul,
    ← policyExpectedDuration_def, policyExpectedDuration_thresholdWaitPolicy hK hμ hε₀ hε₁ hτ,
    integral_exp_max_epochServiceMeasure hK hμ hε₀ hε₁ (hθ k) hτ, thresholdProcessMSENum_def]

/-- Long-term average sum MSE of `thresholdWaitPolicy τ` ($\tau \ge 0$) under `epochServiceMeasure`
equals `thresholdSumMSE θ σ μ ε τ`. -/
theorem policySumMSE_thresholdWaitPolicy {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k) (hτ : 0 ≤ τ) :
    policySumMSE θ σ μ ε (thresholdWaitPolicy τ) = thresholdSumMSE θ σ μ ε τ := by
  rw [policySumMSE_def, thresholdSumMSE_def,
    policyExpectedMSENum_thresholdWaitPolicy hK hμ hε₀ hε₁ hθ hτ,
    policyExpectedDuration_thresholdWaitPolicy hK hμ hε₀ hε₁ hτ]

end Papers.arxiv_2209_11213

end
