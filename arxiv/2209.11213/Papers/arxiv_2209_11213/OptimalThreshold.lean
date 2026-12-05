module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.Dinkelbach
public import Papers.arxiv_2209_11213.ThresholdPolicy

/-!
# Theorem 1: Optimal Threshold Waiting Policy and Minimum Sum MSE

This module formalizes Theorem 1 and its Dinkelbach / Lagrangian proof from Section IV of Banawan,
Arafa, and Seddik, *"Timely Multi-Process Estimation with Erasures"* (`arXiv:2209.11213v1`),
building on the threshold functionals and `epochServiceMeasure` expectations in
`Papers.arxiv_2209_11213.ThresholdPolicy` and the canonical fractional-programming framework in
`PaperLib.Optimization.NonlinearProgramming.Dinkelbach`:

1. **Unconstrained Dinkelbach Gap and Root**:
   $\psi(\tau) = G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) D(\tau) - N(\tau)$
   (`unconstrainedThresholdGap`), its derivative $\psi'(\tau) = G'(\tau) D(\tau) > 0$, strict
   monotonicity, sign change ($\psi(0) < 0 < \psi(T)$), and unique positive root $\tau_0 > 0$
   (`unconstrainedOptThreshold`).
2. **Optimal Threshold, Sum MSE, and Policy**:
   `constrainedThreshold`, `optimalThreshold`, `optimalSumMSE`, and `optimalWaitPolicy`.
3. **Characterization and Joint Uniqueness of $(\tau^*, \beta^*)$**:
   `thm1_beta_star_eq`, `thm1_beta_star_unique`, `thm1_optimalThreshold_eq_max`, and
   `thm1_threshold_and_beta_unique`.
4. **Lagrangian KKT Stationarity**:
   `optimalDualZeta`, `optimalDualEtaRatio`, and `thm1_lagrangian_stationarity`.
5. **Canonical Dinkelbach Auxiliary Problem and Global Optimality**:
   `feasibleWaitPolicies` on `epochServiceMeasure`, subgradient optimality under the single natural
   `Integrable w (epochServiceMeasure K μ ε)` hypothesis, vanishing and uniqueness of the canonical
   `Optimization.dinkelbachVal` root on $(-\infty, \sum_k \sigma_k^2 / (2\theta_k)]$, global
   optimality (`thm1_optimalWaitPolicy_minimizes_sumMSE`), and a.e. uniqueness of the optimal
   waiting policy (`thm1_optimalWaitPolicy_ae_unique`).

## Main declarations

* `Papers.arxiv_2209_11213.unconstrainedThresholdGap`,
  `Papers.arxiv_2209_11213.unconstrainedOptThreshold`: unconstrained Dinkelbach gap and unique
  positive root $\tau_0$.
* `Papers.arxiv_2209_11213.constrainedThreshold`, `Papers.arxiv_2209_11213.optimalThreshold`,
  `Papers.arxiv_2209_11213.optimalSumMSE`, `Papers.arxiv_2209_11213.optimalWaitPolicy`:
  Theorem 1 optimal threshold $\tau^*$, sum MSE $\beta^*$, and policy $w^*(z) = [\tau^* - z]^+$.
* `Papers.arxiv_2209_11213.thm1_beta_star_eq`,
  `Papers.arxiv_2209_11213.thm1_optimalThreshold_eq_max`,
  `Papers.arxiv_2209_11213.thm1_threshold_and_beta_unique`: characterization and joint
  uniqueness of $(\tau^*, \beta^*)$.
* `Papers.arxiv_2209_11213.thm1_lagrangian_stationarity`: KKT stationarity, dual feasibility,
  and complementary slackness (Eq. (33)).
* `Papers.arxiv_2209_11213.feasibleWaitPolicies`,
  `Papers.arxiv_2209_11213.thm1_dinkelbachVal_eq_zero`,
  `Papers.arxiv_2209_11213.thm1_dinkelbachVal_eq_zero_iff`,
  `Papers.arxiv_2209_11213.thm1_optimalWaitPolicy_minimizes_sumMSE`,
  `Papers.arxiv_2209_11213.thm1_optimalWaitPolicy_ae_unique`: canonical Dinkelbach auxiliary
  problem, global optimality, and a.e. uniqueness of $w^*$.

## Source correspondence

* Section IV, Theorem 1, Eqs. (25)–(28) (, ,
  , lines 210–224): `optimalThreshold`, `optimalSumMSE`, `optimalWaitPolicy`,
  `thm1_beta_star_eq`, `thm1_optimalThreshold_eq_max`, `thm1_threshold_and_beta_unique`,
  `thm1_optimalWaitPolicy_minimizes_sumMSE`, `thm1_optimalWaitPolicy_ae_unique`.
* Section IV, Theorem 1 proof sketch, Eqs. (32)–(33) (, lines 249–268):
  `feasibleWaitPolicies`, `optimalDualZeta`, `optimalDualEtaRatio`,
  `thm1_lagrangian_stationarity`, `thm1_dinkelbachVal_eq_zero`, `thm1_dinkelbachVal_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory Set Optimization
open scoped Topology

/-! ### 1. Unconstrained Dinkelbach Gap and Unique Positive Root -/

/-- Unconstrained Dinkelbach gap function
$\psi(\tau) = G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) D(\tau) - N(\tau)$. -/
def unconstrainedThresholdGap {K : ℕ} (θ σ : Fin K → ℝ) (μ ε τ : ℝ) : ℝ :=
  marginalMSEG θ σ μ τ * thresholdEpochDuration K μ ε τ - thresholdSumMSENum θ σ μ ε τ

/-- Unfolding lemma for `unconstrainedThresholdGap`. -/
theorem unconstrainedThresholdGap_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε τ : ℝ) :
    unconstrainedThresholdGap θ σ μ ε τ =
      marginalMSEG θ σ μ τ * thresholdEpochDuration K μ ε τ -
        thresholdSumMSENum θ σ μ ε τ := by rfl

/-- Explicit per-process sum decomposition of `unconstrainedThresholdGap`. -/
theorem unconstrainedThresholdGap_eq_sum {K : ℕ} (θ σ : Fin K → ℝ) (μ ε τ : ℝ) :
    unconstrainedThresholdGap θ σ μ ε τ =
      ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) * (μ / (2 * θ k + μ)) *
        ((1 / (2 * θ k)) * (1 - epochLaplaceF K μ ε (θ k) τ) -
          Real.exp (-2 * θ k * τ) * thresholdEpochDuration K μ ε τ) := by
  rw [unconstrainedThresholdGap_def, marginalMSEG_def, thresholdSumMSENum_def,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [thresholdProcessMSENum_def]; ring

/-- Derivative of `unconstrainedThresholdGap θ σ μ ε` at $\tau > 0$:
$\psi'(\tau) = G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}'(\tau) D(\tau)$. -/
theorem hasDerivAt_unconstrainedThresholdGap {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k) (hτ : 0 < τ) :
    HasDerivAt (unconstrainedThresholdGap θ σ μ ε)
      (deriv (marginalMSEG θ σ μ) τ * thresholdEpochDuration K μ ε τ) τ := by
  rw [funext (unconstrainedThresholdGap_def θ σ μ ε)]
  have hG : HasDerivAt (marginalMSEG θ σ μ) (deriv (marginalMSEG θ σ μ) τ) τ := by
    rw [(hasDerivAt_marginalMSEG (σ := σ) (μ := μ) hθ τ).deriv]
    exact hasDerivAt_marginalMSEG (σ := σ) (μ := μ) hθ τ
  have hD := hasDerivAt_thresholdEpochDuration hK hμ hε₀ hε₁ hτ.le
  have hN := hasDerivAt_thresholdSumMSENum (θ := θ) (σ := σ) hK hμ hε₀ hε₁ hθ hτ
  exact ((hG.mul hD).sub hN).congr_deriv (by ring)

/-- Continuity of `unconstrainedThresholdGap θ σ μ ε` on $[0, \infty)$. -/
theorem continuousOn_unconstrainedThresholdGap {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k) :
    ContinuousOn (unconstrainedThresholdGap θ σ μ ε) (Set.Ici 0) := by
  rw [funext (unconstrainedThresholdGap_def θ σ μ ε)]
  exact ((continuous_marginalMSEG θ σ μ).continuousOn.mul
    (continuousOn_thresholdEpochDuration hK hμ hε₀ hε₁)).sub
    (continuousOn_thresholdSumMSENum hK hμ hε₀ hε₁ hθ)

/-- Strict monotonicity of `unconstrainedThresholdGap θ σ μ ε` on $[0, \infty)$. -/
theorem strictMonoOn_unconstrainedThresholdGap {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    StrictMonoOn (unconstrainedThresholdGap θ σ μ ε) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_unconstrainedThresholdGap hK hμ hε₀ hε₁ hθ) fun τ hτ ↦ ?_
  rw [interior_Ici] at hτ
  rw [(hasDerivAt_unconstrainedThresholdGap hK hμ hε₀ hε₁ hθ hτ).deriv]
  have hG' : 0 < deriv (marginalMSEG θ σ μ) τ := by
    rw [(hasDerivAt_marginalMSEG (σ := σ) (μ := μ) hθ τ).deriv]
    have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
    have hθk := hθ k
    exact mul_pos (mul_pos (sq_pos_of_pos (hσ k)) (div_pos hμ (by linarith))) (Real.exp_pos _)
  exact mul_pos hG' (thresholdEpochDuration_pos hK hμ hε₀ hε₁ hτ.le)

/-- Elementary Bernoulli-type upper bound $1 - u^\rho \le \rho (1 - u)$ for $u \in [0, 1]$. -/
private theorem one_sub_pow_le_mul_one_sub {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (ρ : ℕ) :
    1 - u ^ ρ ≤ (ρ : ℝ) * (1 - u) := by
  induction ρ with
  | zero => simp
  | succ m ih =>
    have hpow : u ^ m ≤ 1 := pow_le_one₀ hu₀ hu₁
    have hstep : 1 - u ^ (m + 1) = (1 - u ^ m) + u ^ m * (1 - u) := by rw [pow_succ]; ring
    have hmul : u ^ m * (1 - u) ≤ 1 * (1 - u) :=
      mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hu₁)
    push_cast; linarith

/-- At $\tau = 0$, the unconstrained Dinkelbach gap is strictly negative: $\psi(0) < 0$. -/
theorem unconstrainedThresholdGap_zero_lt_zero {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    unconstrainedThresholdGap θ σ μ ε 0 < 0 := by
  rw [unconstrainedThresholdGap_eq_sum]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine Finset.sum_neg (fun k _ ↦ ?_) Finset.univ_nonempty
  have hθk := hθ k; have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have h2θμ : 0 < 2 * θ k + μ := by linarith
  have hpref : 0 < (σ k ^ 2 / (2 * θ k)) * (μ / (2 * θ k + μ)) :=
    mul_pos (div_pos (sq_pos_of_pos (hσ k)) (by linarith)) (div_pos hμ h2θμ)
  rw [mul_zero, Real.exp_zero, one_mul, thresholdEpochDuration_zero]
  refine mul_neg_of_pos_of_neg hpref (sub_neg.mpr ?_)
  set u := μ / (2 * θ k + μ)
  have hu₀ : 0 ≤ u := div_nonneg hμ.le h2θμ.le
  have hu₁ : u ≤ 1 := (div_le_one h2θμ).mpr (by linarith)
  have h1u : 1 - u = 2 * θ k / (2 * θ k + μ) := by dsimp [u]; field_simp [h2θμ.ne']; ring
  have hF0_ge : 1 - ((K : ℝ) / (1 - ε)) * (2 * θ k / (2 * θ k + μ)) ≤
      epochLaplaceF K μ ε (θ k) 0 := by
    have hsum_p := summable_negBinomWeight hK hε₀ hε₁
    have hsum_f := summable_epochLaplaceF_term hK hμ hε₀ hε₁ hθk le_rfl
    have hsum_m := (summable_mul_negBinomWeight hK hε₀ hε₁).mul_right (1 - u)
    have hsum_diff : Summable (fun n : ℕ ↦ negBinomWeight K ε n * (1 - u ^ (n + K))) := by
      refine (hsum_p.sub hsum_f).congr fun n ↦ ?_; rw [erlangLaplaceTerm_zero]; dsimp [u]; ring
    have hdiff : 1 - epochLaplaceF K μ ε (θ k) 0 =
        ∑' n : ℕ, negBinomWeight K ε n * (1 - u ^ (n + K)) := by
      nth_rw 1 [← tsum_negBinomWeight hK hε₀ hε₁]
      rw [epochLaplaceF_def, ← hsum_p.tsum_sub hsum_f]
      refine tsum_congr fun n ↦ ?_; rw [erlangLaplaceTerm_zero]; dsimp [u]; ring
    have hle := Summable.tsum_le_tsum
      (f := fun n : ℕ ↦ negBinomWeight K ε n * (1 - u ^ (n + K)))
      (g := fun n : ℕ ↦ (((n + K : ℕ) : ℝ) * negBinomWeight K ε n) * (1 - u))
      (fun n ↦ by
        have hb := one_sub_pow_le_mul_one_sub hu₀ hu₁ (n + K)
        have hm := mul_le_mul_of_nonneg_left hb (negBinomWeight_nonneg (K := K) hε₀ hε₁ n)
        linarith)
      hsum_diff hsum_m
    rw [tsum_mul_right, tsum_mul_negBinomWeight hK hε₀ hε₁, h1u, ← hdiff] at hle; linarith
  have hlt_D0 : (1 / (2 * θ k)) * (((K : ℝ) / (1 - ε)) * (2 * θ k / (2 * θ k + μ))) <
      (K : ℝ) / (μ * (1 - ε)) := by
    have h2θ : 2 * θ k ≠ 0 := by linarith
    have hsimp : (1 / (2 * θ k)) * (((K : ℝ) / (1 - ε)) * (2 * θ k / (2 * θ k + μ))) =
        (K : ℝ) / ((2 * θ k + μ) * (1 - ε)) := by field_simp [h2θ, h1ε.ne', h2θμ.ne']
    rw [hsimp]
    exact div_lt_div_of_pos_left (Nat.cast_pos.mpr hK)
      (mul_pos hμ h1ε) (mul_lt_mul_of_pos_right (by linarith) h1ε)
  have hle_left : (1 / (2 * θ k)) * (1 - epochLaplaceF K μ ε (θ k) 0) ≤
      (1 / (2 * θ k)) * (((K : ℝ) / (1 - ε)) * (2 * θ k / (2 * θ k + μ))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact lt_of_le_of_lt hle_left hlt_D0

/-- Existence of a positive threshold $T > 0$ at which $0 < \psi(T)$. -/
theorem exists_unconstrainedThresholdGap_gt_zero {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    ∃ T > 0, 0 < unconstrainedThresholdGap θ σ μ ε T := by
  set D₀ := (K : ℝ) / (μ * (1 - ε))
  let c : Fin K → ℝ := fun k ↦ (1 / (2 * θ k)) * (1 - epochLaplaceF K μ ε (θ k) 0)
  have hc_pos : ∀ k : Fin K, 0 < c k := fun k ↦
    mul_pos (one_div_pos.mpr (by linarith [hθ k]))
      (sub_pos.mpr (epochLaplaceF_lt_one hK hμ hε₀ hε₁ (hθ k) le_rfl))
  let T : ℝ := max 1 D₀ + ∑ k : Fin K, 2 / (θ k ^ 2 * c k)
  have hsum_nonneg : 0 ≤ ∑ k : Fin K, 2 / (θ k ^ 2 * c k) :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (hc_pos k).le)
  have hT_ge_one : 1 ≤ T := (le_max_left 1 D₀).trans (le_add_of_nonneg_right hsum_nonneg)
  have hT_ge_D0 : D₀ ≤ T := (le_max_right 1 D₀).trans (le_add_of_nonneg_right hsum_nonneg)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge_one
  refine ⟨T, hT_pos, ?_⟩
  rw [unconstrainedThresholdGap_eq_sum]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  have hθk := hθ k; have hck := hc_pos k
  have hpref : 0 < (σ k ^ 2 / (2 * θ k)) * (μ / (2 * θ k + μ)) :=
    mul_pos (div_pos (sq_pos_of_pos (hσ k)) (by linarith)) (div_pos hμ (by linarith))
  refine mul_pos hpref (sub_pos.mpr ?_)
  have hc_le : c k ≤ (1 / (2 * θ k)) * (1 - epochLaplaceF K μ ε (θ k) T) :=
    mul_le_mul_of_nonneg_left
      (sub_le_sub_left (epochLaplaceF_le_zero hK hμ hε₀ hε₁ hθk hT_pos.le) 1) (by positivity)
  have hD_le : thresholdEpochDuration K μ ε T ≤ 2 * T := by
    rw [thresholdEpochDuration_def]
    have hH := epochWaitH_le_self hK hμ hε₀ hε₁ hT_pos.le
    change epochWaitH K μ ε T + D₀ ≤ 2 * T; linarith
  have hexp_ge : θ k ^ 2 * T ^ 2 ≤ Real.exp (2 * θ k * T) := by
    have h2 : θ k * T ≤ Real.exp (θ k * T) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (θ k * T))
    have hsq := pow_le_pow_left₀ (mul_pos hθk hT_pos).le h2 2
    have hexp2 : (Real.exp (θ k * T)) ^ 2 = Real.exp (2 * θ k * T) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc θ k ^ 2 * T ^ 2 = (θ k * T) ^ 2 := by ring
      _ ≤ (Real.exp (θ k * T)) ^ 2 := hsq
      _ = Real.exp (2 * θ k * T) := hexp2
  have hexp_neg_le : Real.exp (-2 * θ k * T) ≤ 1 / (θ k ^ 2 * T ^ 2) := by
    have harg : -2 * θ k * T = -(2 * θ k * T) := by ring
    rw [harg, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hθk) (sq_pos_of_pos hT_pos)) hexp_ge
  have hprod_le : Real.exp (-2 * θ k * T) * thresholdEpochDuration K μ ε T ≤
      2 / (θ k ^ 2 * T) := by
    calc Real.exp (-2 * θ k * T) * thresholdEpochDuration K μ ε T
        ≤ (1 / (θ k ^ 2 * T ^ 2)) * (2 * T) :=
          mul_le_mul hexp_neg_le hD_le
            (thresholdEpochDuration_pos hK hμ hε₀ hε₁ hT_pos.le).le (by positivity)
      _ = 2 / (θ k ^ 2 * T) := by
          have hT0 : T ≠ 0 := hT_pos.ne'; have hθ0 : θ k ≠ 0 := hθk.ne'
          field_simp [hT0, hθ0]
  have hT_gt : 2 / (θ k ^ 2 * c k) < T := by
    have hsingle : 2 / (θ k ^ 2 * c k) ≤ ∑ j : Fin K, 2 / (θ j ^ 2 * c j) :=
      Finset.single_le_sum (f := fun j : Fin K ↦ 2 / (θ j ^ 2 * c j))
        (fun j _ ↦ div_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (hc_pos j).le))
        (Finset.mem_univ k)
    have hmax : 1 ≤ max 1 D₀ := le_max_left 1 D₀; dsimp [T]; linarith
  have hbound_lt : 2 / (θ k ^ 2 * T) < c k := by
    rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos hθk) hT_pos)]
    have hmul := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hθk) hck)).mp hT_gt; linarith
  exact lt_of_le_of_lt hprod_le (lt_of_lt_of_le hbound_lt hc_le)

/-- The unconstrained optimal threshold $\tau_0 = \inf \{\tau \ge 0 \mid 0 \le \psi(\tau)\}$. -/
def unconstrainedOptThreshold {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) : ℝ :=
  sInf {τ : ℝ | 0 ≤ τ ∧ 0 ≤ unconstrainedThresholdGap θ σ μ ε τ}

/-- Unfolding lemma for `unconstrainedOptThreshold`. -/
theorem unconstrainedOptThreshold_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) :
    unconstrainedOptThreshold θ σ μ ε =
      sInf {τ : ℝ | 0 ≤ τ ∧ 0 ≤ unconstrainedThresholdGap θ σ μ ε τ} := by rfl

/-- Existence of a positive root $\tau_0 > 0$ of `unconstrainedThresholdGap θ σ μ ε`. -/
private theorem exists_unconstrainedThresholdGap_eq_zero {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    ∃ τ₀ > 0, unconstrainedThresholdGap θ σ μ ε τ₀ = 0 := by
  obtain ⟨T, hT_pos, hT_gap⟩ := exists_unconstrainedThresholdGap_gt_zero hK hμ hε₀ hε₁ hθ hσ
  have h0_gap := unconstrainedThresholdGap_zero_lt_zero hK hμ hε₀ hε₁ hθ hσ
  obtain ⟨τ₀, hτ₀, hEq⟩ := intermediate_value_Icc hT_pos.le
    ((continuousOn_unconstrainedThresholdGap hK hμ hε₀ hε₁ hθ).mono Set.Icc_subset_Ici_self)
    ⟨h0_gap.le, hT_gap.le⟩
  have hne0 : τ₀ ≠ 0 := fun h ↦ by subst h; linarith
  exact ⟨τ₀, lt_of_le_of_ne hτ₀.1 hne0.symm, hEq⟩

/-- If $\tau_0 \ge 0$ satisfies $\psi(\tau_0) = 0$, then
`unconstrainedOptThreshold θ σ μ ε = τ₀`. -/
private theorem unconstrainedOptThreshold_eq_of_gap_eq_zero
    {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ₀ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k)
    (hτ₀ : 0 ≤ τ₀) (hEq : unconstrainedThresholdGap θ σ μ ε τ₀ = 0) :
    unconstrainedOptThreshold θ σ μ ε = τ₀ := by
  have hset : {τ : ℝ | 0 ≤ τ ∧ 0 ≤ unconstrainedThresholdGap θ σ μ ε τ} = Set.Ici τ₀ := by
    ext τ; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hτ, hgap⟩ ↦ ?_, fun hle ↦ ⟨hτ₀.trans hle, ?_⟩⟩
    · rw [← hEq] at hgap
      exact (strictMonoOn_unconstrainedThresholdGap hK hμ hε₀ hε₁ hθ hσ).le_iff_le hτ₀ hτ
        |>.mp hgap
    · rw [← hEq]
      exact (strictMonoOn_unconstrainedThresholdGap hK hμ hε₀ hε₁ hθ hσ).monotoneOn
        hτ₀ (hτ₀.trans hle) hle
  rw [unconstrainedOptThreshold_def, hset, csInf_Ici]

/-- Strict positivity of `unconstrainedOptThreshold θ σ μ ε`. -/
theorem unconstrainedOptThreshold_pos {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    0 < unconstrainedOptThreshold θ σ μ ε := by
  obtain ⟨τ₀, hτ₀, hEq⟩ := exists_unconstrainedThresholdGap_eq_zero hK hμ hε₀ hε₁ hθ hσ
  rwa [unconstrainedOptThreshold_eq_of_gap_eq_zero hK hμ hε₀ hε₁ hθ hσ hτ₀.le hEq]

/-- Nonnegativity of `unconstrainedOptThreshold θ σ μ ε`. -/
theorem unconstrainedOptThreshold_nonneg {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    0 ≤ unconstrainedOptThreshold θ σ μ ε :=
  (unconstrainedOptThreshold_pos hK hμ hε₀ hε₁ hθ hσ).le

/-- The unconstrained Dinkelbach gap vanishes at `unconstrainedOptThreshold θ σ μ ε`. -/
@[simp, grind =]
theorem unconstrainedThresholdGap_unconstrainedOptThreshold {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    unconstrainedThresholdGap θ σ μ ε (unconstrainedOptThreshold θ σ μ ε) = 0 := by
  obtain ⟨τ₀, hτ₀, hEq⟩ := exists_unconstrainedThresholdGap_eq_zero hK hμ hε₀ hε₁ hθ hσ
  rwa [unconstrainedOptThreshold_eq_of_gap_eq_zero hK hμ hε₀ hε₁ hθ hσ hτ₀.le hEq]

/-- On $[0, \infty)$, $\psi(\tau) = 0 \iff \tau = \mathrm{unconstrainedOptThreshold}\ \theta\
\sigma\ \mu\ \epsilon$. -/
theorem unconstrainedThresholdGap_eq_zero_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hτ : 0 ≤ τ) :
    unconstrainedThresholdGap θ σ μ ε τ = 0 ↔ τ = unconstrainedOptThreshold θ σ μ ε := by
  refine ⟨fun h ↦ (unconstrainedOptThreshold_eq_of_gap_eq_zero hK hμ hε₀ hε₁ hθ hσ hτ h).symm,
    fun h ↦ ?_⟩
  rw [h, unconstrainedThresholdGap_unconstrainedOptThreshold hK hμ hε₀ hε₁ hθ hσ]

/-- On $[0, \infty)$, $0 \le \psi(\tau) \iff \mathrm{unconstrainedOptThreshold}\ \theta\ \sigma\
\mu\ \epsilon \le \tau$. -/
theorem unconstrainedThresholdGap_nonneg_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hτ : 0 ≤ τ) :
    0 ≤ unconstrainedThresholdGap θ σ μ ε τ ↔ unconstrainedOptThreshold θ σ μ ε ≤ τ := by
  have hτ₀ := unconstrainedOptThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ
  rw [← unconstrainedThresholdGap_unconstrainedOptThreshold hK hμ hε₀ hε₁ hθ hσ,
    (strictMonoOn_unconstrainedThresholdGap hK hμ hε₀ hε₁ hθ hσ).le_iff_le hτ₀ hτ]

/-- On $[0, \infty)$, $\psi(\tau) < 0 \iff \tau < \mathrm{unconstrainedOptThreshold}\ \theta\
\sigma\ \mu\ \epsilon$. -/
theorem unconstrainedThresholdGap_neg_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hτ : 0 ≤ τ) :
    unconstrainedThresholdGap θ σ μ ε τ < 0 ↔ τ < unconstrainedOptThreshold θ σ μ ε := by
  rw [← not_le, ← not_le, unconstrainedThresholdGap_nonneg_iff hK hμ hε₀ hε₁ hθ hσ hτ]

/-- At the unconstrained optimal threshold $\tau_0$, $G(\tau_0) = N(\tau_0) / D(\tau_0)$. -/
theorem marginalMSEG_unconstrainedOptThreshold_eq {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    marginalMSEG θ σ μ (unconstrainedOptThreshold θ σ μ ε) =
      thresholdSumMSE θ σ μ ε (unconstrainedOptThreshold θ σ μ ε) := by
  have hgap := unconstrainedThresholdGap_unconstrainedOptThreshold hK hμ hε₀ hε₁ hθ hσ
  rw [unconstrainedThresholdGap_def] at hgap
  have hD := thresholdEpochDuration_pos hK hμ hε₀ hε₁
    (unconstrainedOptThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ)
  rw [thresholdSumMSE_def, eq_div_iff hD.ne']; linarith

/-- On $[0, \infty)$, `thresholdSumMSE θ σ μ ε τ ≤ marginalMSEG θ σ μ τ` iff
`unconstrainedOptThreshold θ σ μ ε ≤ τ`. -/
theorem thresholdSumMSE_le_marginalMSEG_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hτ : 0 ≤ τ) :
    thresholdSumMSE θ σ μ ε τ ≤ marginalMSEG θ σ μ τ ↔
      unconstrainedOptThreshold θ σ μ ε ≤ τ := by
  have hD := thresholdEpochDuration_pos hK hμ hε₀ hε₁ hτ
  rw [thresholdSumMSE_def, div_le_iff₀ hD, ← sub_nonneg, ← unconstrainedThresholdGap_def]
  exact unconstrainedThresholdGap_nonneg_iff hK hμ hε₀ hε₁ hθ hσ hτ

/-- On $[0, \infty)$, `thresholdSumMSE θ σ μ ε τ = marginalMSEG θ σ μ τ` iff
`τ = unconstrainedOptThreshold θ σ μ ε`. -/
theorem thresholdSumMSE_eq_marginalMSEG_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hτ : 0 ≤ τ) :
    thresholdSumMSE θ σ μ ε τ = marginalMSEG θ σ μ τ ↔
      τ = unconstrainedOptThreshold θ σ μ ε := by
  have hD := thresholdEpochDuration_pos hK hμ hε₀ hε₁ hτ
  rw [thresholdSumMSE_def, div_eq_iff hD.ne',
    ← unconstrainedThresholdGap_eq_zero_iff hK hμ hε₀ hε₁ hθ hσ hτ, unconstrainedThresholdGap_def]
  constructor <;> intro h <;> linarith

/-! ### 2. Constrained Threshold, Optimal Threshold, Sum MSE, and Policy -/

/-- The sampling-constraint threshold
$H^{-1}\!\left(\frac{1}{1 - \epsilon}\left[\frac{K}{f_{\max}} - \frac{K}{\mu}\right]^+\right)$. -/
def constrainedThreshold (K : ℕ) (μ ε fmax : ℝ) : ℝ :=
  epochWaitHInv K μ ε ((1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0)

/-- Unfolding lemma for `constrainedThreshold`. -/
theorem constrainedThreshold_def (K : ℕ) (μ ε fmax : ℝ) :
    constrainedThreshold K μ ε fmax =
      epochWaitHInv K μ ε ((1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0) := by rfl

/-- Nonnegativity of `constrainedThreshold K μ ε fmax`. -/
theorem constrainedThreshold_nonneg {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (fmax : ℝ) :
    0 ≤ constrainedThreshold K μ ε fmax := by
  rw [constrainedThreshold_def]; exact epochWaitHInv_nonneg hK hμ hε₀ hε₁ _

/-- Applying $H$ to `constrainedThreshold K μ ε fmax` recovers
$\frac{1}{1 - \epsilon}\left[\frac{K}{f_{\max}} - \frac{K}{\mu}\right]^+$. -/
@[simp, grind =]
theorem epochWaitH_constrainedThreshold {K : ℕ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (fmax : ℝ) :
    epochWaitH K μ ε (constrainedThreshold K μ ε fmax) =
      (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 := by
  rw [constrainedThreshold_def]
  have hy : 0 ≤ (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 :=
    mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hε₁).le) (le_max_right _ _)
  exact epochWaitH_epochWaitHInv hK hμ hε₀ hε₁ hy

/-- Optimal threshold $\tau^*(K, f_{\max}, \epsilon, \boldsymbol{\theta}, \boldsymbol{\sigma})$. -/
def optimalThreshold {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax : ℝ) : ℝ :=
  max (unconstrainedOptThreshold θ σ μ ε) (constrainedThreshold K μ ε fmax)

/-- Unfolding lemma for `optimalThreshold`. -/
theorem optimalThreshold_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax : ℝ) :
    optimalThreshold θ σ μ ε fmax =
      max (unconstrainedOptThreshold θ σ μ ε) (constrainedThreshold K μ ε fmax) := by rfl

/-- Strict positivity of `optimalThreshold θ σ μ ε fmax`. -/
theorem optimalThreshold_pos {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (fmax : ℝ) :
    0 < optimalThreshold θ σ μ ε fmax :=
  lt_of_lt_of_le (unconstrainedOptThreshold_pos hK hμ hε₀ hε₁ hθ hσ) (le_max_left _ _)

/-- Nonnegativity of `optimalThreshold θ σ μ ε fmax`. -/
theorem optimalThreshold_nonneg {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (fmax : ℝ) :
    0 ≤ optimalThreshold θ σ μ ε fmax :=
  (optimalThreshold_pos hK hμ hε₀ hε₁ hθ hσ fmax).le

/-- Optimal long-term average sum MSE $\beta^*$ achieved at the optimal threshold $\tau^*$. -/
def optimalSumMSE {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax : ℝ) : ℝ :=
  thresholdSumMSE θ σ μ ε (optimalThreshold θ σ μ ε fmax)

/-- Unfolding lemma for `optimalSumMSE`. -/
theorem optimalSumMSE_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax : ℝ) :
    optimalSumMSE θ σ μ ε fmax =
      thresholdSumMSE θ σ μ ε (optimalThreshold θ σ μ ε fmax) := by rfl

/-- The optimal threshold waiting policy $w^*(z) = [\tau^* - z]^+$ (Eq. (25)). -/
def optimalWaitPolicy {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax z : ℝ) : ℝ :=
  thresholdWaitPolicy (optimalThreshold θ σ μ ε fmax) z

/-- Unfolding lemma for `optimalWaitPolicy`. -/
theorem optimalWaitPolicy_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax z : ℝ) :
    optimalWaitPolicy θ σ μ ε fmax z =
      thresholdWaitPolicy (optimalThreshold θ σ μ ε fmax) z := by rfl

/-- Nonnegativity of `optimalWaitPolicy θ σ μ ε fmax z`. -/
theorem optimalWaitPolicy_nonneg {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax z : ℝ) :
    0 ≤ optimalWaitPolicy θ σ μ ε fmax z :=
  thresholdWaitPolicy_nonneg _ z

/-! ### 3. Characterization and Joint Uniqueness of $(\tau^*, \beta^*)$ -/

/-- Exact balance equation $N(\tau^*) - \beta^* D(\tau^*) = 0$ satisfied by $(\tau^*, \beta^*)$
(Eq. (27)). -/
theorem thm1_beta_star_eq {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (_hfmax : 0 < fmax) :
    thresholdSumMSENum θ σ μ ε (optimalThreshold θ σ μ ε fmax) -
      optimalSumMSE θ σ μ ε fmax *
        thresholdEpochDuration K μ ε (optimalThreshold θ σ μ ε fmax) = 0 := by
  have hD := thresholdEpochDuration_pos hK hμ hε₀ hε₁
    (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax)
  rw [optimalSumMSE_def, thresholdSumMSE_def, div_mul_cancel₀ _ hD.ne', sub_self]

/-- Uniqueness of $\beta^*$ solving the linear fractional balance equation for $\tau^*$. -/
theorem thm1_beta_star_unique {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax β : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (_hfmax : 0 < fmax) :
    thresholdSumMSENum θ σ μ ε (optimalThreshold θ σ μ ε fmax) -
        β * thresholdEpochDuration K μ ε (optimalThreshold θ σ μ ε fmax) = 0 ↔
      β = optimalSumMSE θ σ μ ε fmax := by
  have hD := thresholdEpochDuration_pos hK hμ hε₀ hε₁
    (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax)
  rw [optimalSumMSE_def, thresholdSumMSE_def, eq_div_iff hD.ne']
  constructor <;> intro h <;> linarith

/-- For every $\tau \ge 0$, `marginalMSEG θ σ μ 0 < thresholdSumMSE θ σ μ ε τ`. -/
theorem marginalMSEG_zero_lt_thresholdSumMSE {K : ℕ} {θ σ : Fin K → ℝ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hτ : 0 ≤ τ) :
    marginalMSEG θ σ μ 0 < thresholdSumMSE θ σ μ ε τ := by
  have hD := thresholdEpochDuration_pos hK hμ hε₀ hε₁ hτ
  rw [thresholdSumMSE_def, lt_div_iff₀ hD]
  have hcont : ContinuousOn
      (fun u ↦ thresholdSumMSENum θ σ μ ε u -
        marginalMSEG θ σ μ 0 * thresholdEpochDuration K μ ε u) (Set.Icc 0 τ) :=
    ((continuousOn_thresholdSumMSENum hK hμ hε₀ hε₁ hθ).sub
      (continuousOn_const.mul (continuousOn_thresholdEpochDuration hK hμ hε₀ hε₁))).mono
      Set.Icc_subset_Ici_self
  have hderiv : ∀ u ∈ Set.Ioo 0 τ,
      HasDerivWithinAt
        (fun v ↦ thresholdSumMSENum θ σ μ ε v -
          marginalMSEG θ σ μ 0 * thresholdEpochDuration K μ ε v)
        ((marginalMSEG θ σ μ u - marginalMSEG θ σ μ 0) * epochCDF K μ ε u)
        (Set.Ioi u) u := fun u hu ↦ by
    have h1 := hasDerivAt_thresholdSumMSENum (θ := θ) (σ := σ) hK hμ hε₀ hε₁ hθ hu.1
    have h2 := (hasDerivAt_thresholdEpochDuration hK hμ hε₀ hε₁ hu.1.le).const_mul
      (marginalMSEG θ σ μ 0)
    exact ((h1.sub h2).congr_deriv (by ring)).hasDerivWithinAt
  have hint : IntervalIntegrable
      (fun u ↦ (marginalMSEG θ σ μ u - marginalMSEG θ σ μ 0) * epochCDF K μ ε u) volume 0 τ :=
    (((continuous_marginalMSEG θ σ μ).sub continuous_const).mul
      (continuous_epochCDF hK hε₀ hε₁)).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hcont hderiv hint
  have hint_nonneg :
      0 ≤ ∫ u in (0 : ℝ)..τ,
        (marginalMSEG θ σ μ u - marginalMSEG θ σ μ 0) * epochCDF K μ ε u :=
    intervalIntegral.integral_nonneg hτ fun u hu ↦
      mul_nonneg (sub_nonneg.mpr ((strictMono_marginalMSEG hK hθ hσ hμ).monotone hu.1))
        (epochCDF_nonneg hε₀ hε₁ u)
  have h0 := unconstrainedThresholdGap_zero_lt_zero hK hμ hε₀ hε₁ hθ hσ
  rw [unconstrainedThresholdGap_def] at h0; linarith

/-- Lower bound $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(0) < \beta^*$. -/
theorem marginalMSEG_zero_lt_optimalSumMSE {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (fmax : ℝ) :
    marginalMSEG θ σ μ 0 < optimalSumMSE θ σ μ ε fmax :=
  marginalMSEG_zero_lt_thresholdSumMSE hK hμ hε₀ hε₁ hθ hσ
    (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax)

/-- Upper bound $\beta^* \le G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau^*)$. -/
theorem optimalSumMSE_le_marginalMSEG_optimalThreshold {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (fmax : ℝ) :
    optimalSumMSE θ σ μ ε fmax ≤ marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) := by
  rw [optimalSumMSE_def, thresholdSumMSE_le_marginalMSEG_iff hK hμ hε₀ hε₁ hθ hσ
    (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax), optimalThreshold_def]
  exact le_max_left _ _

/-- Strict upper bound $\beta^* < \sum_{k=1}^K \frac{\sigma_k^2}{2\theta_k}$. -/
theorem optimalSumMSE_lt_totalStationaryVar {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (fmax : ℝ) :
    optimalSumMSE θ σ μ ε fmax < totalStationaryVar θ σ :=
  lt_of_le_of_lt (optimalSumMSE_le_marginalMSEG_optimalThreshold hK hμ hε₀ hε₁ hθ hσ fmax)
    (marginalMSEG_lt_totalStationaryVar hK hθ hσ hμ _)

/-- Theorem 1, Eq. (26): characterization of the optimal threshold $\tau^*$ in terms of
$G^{-1}(\beta^*)$ and $H^{-1}$:
$\tau^* = \max\!\left(G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}^{-1}(\beta^*),\,
H^{-1}\!\left(\frac{1}{1-\epsilon}\left[\frac{K}{f_{\max}} -
\frac{K}{\mu}\right]^+\right)\right)$. -/
theorem thm1_optimalThreshold_eq_max {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (_hfmax : 0 < fmax) :
    optimalThreshold θ σ μ ε fmax =
      max (marginalMSEGInv θ σ μ (optimalSumMSE θ σ μ ε fmax))
        (epochWaitHInv K μ ε ((1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0)) := by
  rw [← constrainedThreshold_def]
  have hβ_lt := optimalSumMSE_lt_totalStationaryVar hK hμ hε₀ hε₁ hθ hσ fmax
  have hGInv_le : marginalMSEGInv θ σ μ (optimalSumMSE θ σ μ ε fmax) ≤
      optimalThreshold θ σ μ ε fmax := by
    rw [marginalMSEGInv_le_iff hK hθ hσ hμ hβ_lt]
    exact optimalSumMSE_le_marginalMSEG_optimalThreshold hK hμ hε₀ hε₁ hθ hσ fmax
  rcases le_total (constrainedThreshold K μ ε fmax) (unconstrainedOptThreshold θ σ μ ε) with
    hle | hle
  · have hτ_eq : optimalThreshold θ σ μ ε fmax = unconstrainedOptThreshold θ σ μ ε := by
      rw [optimalThreshold_def, max_eq_left hle]
    have hβ_eq : optimalSumMSE θ σ μ ε fmax =
        marginalMSEG θ σ μ (unconstrainedOptThreshold θ σ μ ε) := by
      rw [optimalSumMSE_def, hτ_eq,
        ← marginalMSEG_unconstrainedOptThreshold_eq hK hμ hε₀ hε₁ hθ hσ]
    have hGInv_eq : marginalMSEGInv θ σ μ (optimalSumMSE θ σ μ ε fmax) =
        unconstrainedOptThreshold θ σ μ ε := by
      rw [hβ_eq, marginalMSEGInv_marginalMSEG hK hθ hσ hμ]
    rw [hGInv_eq, ← optimalThreshold_def]
  · have hτ_eq : optimalThreshold θ σ μ ε fmax = constrainedThreshold K μ ε fmax := by
      rw [optimalThreshold_def, max_eq_right hle]
    rw [hτ_eq] at hGInv_le ⊢; exact (max_eq_right hGInv_le).symm

/-- Joint uniqueness of $(\tau^*, \beta^*)$ solving the Theorem 1 threshold and sum-MSE system
(Eqs. (26)–(27)). -/
theorem thm1_threshold_and_beta_unique {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax τ β : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (_hfmax : 0 < fmax)
    (hτ : 0 ≤ τ) (hβ : β < totalStationaryVar θ σ)
    (hτ_eq : τ = max (marginalMSEGInv θ σ μ β)
      (epochWaitHInv K μ ε ((1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0)))
    (hβ_eq : thresholdSumMSENum θ σ μ ε τ - β * thresholdEpochDuration K μ ε τ = 0) :
    τ = optimalThreshold θ σ μ ε fmax ∧ β = optimalSumMSE θ σ μ ε fmax := by
  rw [← constrainedThreshold_def] at hτ_eq
  have hD := thresholdEpochDuration_pos hK hμ hε₀ hε₁ hτ
  have hβ_val : β = thresholdSumMSE θ σ μ ε τ := by
    rw [thresholdSumMSE_def, eq_div_iff hD.ne']; linarith
  have hGInv_le : marginalMSEGInv θ σ μ β ≤ τ := hτ_eq ▸ le_max_left _ _
  have htc_le : constrainedThreshold K μ ε fmax ≤ τ := hτ_eq ▸ le_max_right _ _
  have hβ_le_G : β ≤ marginalMSEG θ σ μ τ :=
    (marginalMSEGInv_le_iff hK hθ hσ hμ hβ τ).mp hGInv_le
  have hτ0_le : unconstrainedOptThreshold θ σ μ ε ≤ τ :=
    (thresholdSumMSE_le_marginalMSEG_iff hK hμ hε₀ hε₁ hθ hσ hτ).mp (hβ_val ▸ hβ_le_G)
  have hopt_le : optimalThreshold θ σ μ ε fmax ≤ τ := by
    rw [optimalThreshold_def]; exact max_le hτ0_le htc_le
  have hle_opt : τ ≤ optimalThreshold θ σ μ ε fmax := by
    rw [optimalThreshold_def]
    rcases max_choice (marginalMSEGInv θ σ μ β) (constrainedThreshold K μ ε fmax) with hmax | hmax
    · have hτ_GInv : τ = marginalMSEGInv θ σ μ β := hτ_eq.trans hmax
      have hG_eq : thresholdSumMSE θ σ μ ε τ = marginalMSEG θ σ μ τ := by
        rw [← hβ_val, hτ_GInv, marginalMSEG_marginalMSEGInv hK hθ hσ hμ hβ]
      have hτ_eq_τ0 : τ = unconstrainedOptThreshold θ σ μ ε :=
        (thresholdSumMSE_eq_marginalMSEG_iff hK hμ hε₀ hε₁ hθ hσ hτ).mp hG_eq
      rw [hτ_eq_τ0]; exact le_max_left _ _
    · rw [hτ_eq.trans hmax]; exact le_max_right _ _
  have hτ_star : τ = optimalThreshold θ σ μ ε fmax := le_antisymm hle_opt hopt_le
  exact ⟨hτ_star, hβ_val.trans (by rw [hτ_star, optimalSumMSE_def])⟩

/-! ### 4. Lagrangian KKT Stationarity (Eq. (33)) -/

/-- Optimal Lagrange multiplier
$\zeta^* = \frac{G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau^*) - \beta^*}{1 - \epsilon}$
associated with the average sampling frequency constraint. -/
def optimalDualZeta {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax : ℝ) : ℝ :=
  (marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) - optimalSumMSE θ σ μ ε fmax) / (1 - ε)

/-- Unfolding lemma for `optimalDualZeta`. -/
theorem optimalDualZeta_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax : ℝ) :
    optimalDualZeta θ σ μ ε fmax =
      (marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) -
        optimalSumMSE θ σ μ ε fmax) / (1 - ε) := by rfl

/-- Density-normalized nonnegativity Lagrange multiplier
$\tilde{\eta}(z) = \frac{\eta(z)}{f_{\tilde{Y}}(z)} =
G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\max(\tau^*, z)) -
G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau^*)$ associated with $w(z) \ge 0$. -/
def optimalDualEtaRatio {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax z : ℝ) : ℝ :=
  marginalMSEG θ σ μ (max (optimalThreshold θ σ μ ε fmax) z) -
    marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax)

/-- Unfolding lemma for `optimalDualEtaRatio`. -/
theorem optimalDualEtaRatio_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax z : ℝ) :
    optimalDualEtaRatio θ σ μ ε fmax z =
      marginalMSEG θ σ μ (max (optimalThreshold θ σ μ ε fmax) z) -
        marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) := by rfl

/-- Lagrangian KKT stationarity, dual feasibility, and complementary slackness (Eq. (33)) for
$w^*(z) = [\tau^* - z]^+$. -/
theorem thm1_lagrangian_stationarity {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (_hfmax : 0 < fmax) :
    (∀ z : ℝ, marginalMSEG θ σ μ (optimalWaitPolicy θ σ μ ε fmax z + z) =
        optimalSumMSE θ σ μ ε fmax + optimalDualZeta θ σ μ ε fmax * (1 - ε) +
          optimalDualEtaRatio θ σ μ ε fmax z) ∧
    0 ≤ optimalDualZeta θ σ μ ε fmax ∧
    (∀ z : ℝ, 0 ≤ optimalDualEtaRatio θ σ μ ε fmax z) ∧
    (∀ z : ℝ, optimalDualEtaRatio θ σ μ ε fmax z * optimalWaitPolicy θ σ μ ε fmax z = 0) ∧
    optimalDualZeta θ σ μ ε fmax *
      (epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax) -
        (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0) = 0 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  refine ⟨fun z ↦ ?_, ?_, fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · rw [optimalWaitPolicy_def, thresholdWaitPolicy_add, optimalDualZeta_def,
      optimalDualEtaRatio_def, div_mul_cancel₀ _ h1ε.ne']; ring
  · rw [optimalDualZeta_def]
    exact div_nonneg (sub_nonneg.mpr
      (optimalSumMSE_le_marginalMSEG_optimalThreshold hK hμ hε₀ hε₁ hθ hσ fmax)) h1ε.le
  · rw [optimalDualEtaRatio_def, sub_nonneg]
    exact (strictMono_marginalMSEG hK hθ hσ hμ).monotone (le_max_left _ z)
  · rw [optimalDualEtaRatio_def, optimalWaitPolicy_def]
    rcases le_total z (optimalThreshold θ σ μ ε fmax) with hle | hle
    · rw [max_eq_left hle, sub_self, zero_mul]
    · rw [thresholdWaitPolicy_of_ge hle, mul_zero]
  · rcases le_total (constrainedThreshold K μ ε fmax) (unconstrainedOptThreshold θ σ μ ε) with
      hle | hle
    · have hτ_eq : optimalThreshold θ σ μ ε fmax = unconstrainedOptThreshold θ σ μ ε := by
        rw [optimalThreshold_def, max_eq_left hle]
      have hzeta0 : optimalDualZeta θ σ μ ε fmax = 0 := by
        rw [optimalDualZeta_def, optimalSumMSE_def, hτ_eq,
          marginalMSEG_unconstrainedOptThreshold_eq hK hμ hε₀ hε₁ hθ hσ, sub_self, zero_div]
      rw [hzeta0, zero_mul]
    · have hτ_eq : optimalThreshold θ σ μ ε fmax = constrainedThreshold K μ ε fmax := by
        rw [optimalThreshold_def, max_eq_right hle]
      rw [hτ_eq, epochWaitH_constrainedThreshold hK hμ hε₀ hε₁ fmax, sub_self, mul_zero]

/-- Summability of the density series defining `epochServicePDF K μ ε z` for $z > 0$. -/
theorem summable_epochServicePDF_term {K : ℕ} {μ ε z : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hz : 0 < z) :
    Summable (fun n : ℕ ↦
      negBinomWeight K ε n * ProbabilityTheory.gammaPDFReal ((n + K : ℕ) : ℝ) μ z) := by
  have hpdf_sum :
      Summable (fun n : ℕ ↦ ProbabilityTheory.gammaPDFReal ((n + K : ℕ) : ℝ) μ z) := by
    refine (((Real.summable_pow_div_factorial (μ * z)).comp_injective
      (add_left_injective (K - 1))).mul_left (μ * Real.exp (-(μ * z)))).congr fun n ↦ ?_
    have hk1 : n + (K - 1) = n + K - 1 := by omega
    have hpow : μ ^ (n + K) = μ * μ ^ (n + K - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.le_add_left_of_le hK)]
    rw [Function.comp_apply, hk1, TauCeti.Probability.gammaPDFReal_nat_eq
      (Nat.le_add_left_of_le hK) hz.le, hpow, mul_pow]; ring
  have hρpos : ∀ n : ℕ, (0 : ℝ) < ((n + K : ℕ) : ℝ) := fun _ ↦
    Nat.cast_pos.mpr (Nat.le_add_left_of_le hK)
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n)
      (ProbabilityTheory.gammaPDFReal_nonneg (hρpos n) hμ z)) (fun n ↦ ?_) hpdf_sum
  have hwt_le : negBinomWeight K ε n ≤ 1 := tsum_negBinomWeight hK hε₀ hε₁ ▸
    (summable_negBinomWeight hK hε₀ hε₁).le_tsum n fun m _ ↦ negBinomWeight_nonneg hε₀ hε₁ m
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hwt_le (ProbabilityTheory.gammaPDFReal_nonneg (hρpos n) hμ z)

/-- Strict positivity of `epochServicePDF K μ ε z` for $z > 0$. -/
theorem epochServicePDF_pos {K : ℕ} {μ ε z : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hz : 0 < z) :
    0 < epochServicePDF K μ ε z := by
  rw [epochServicePDF_def]
  have h0_pdf : 0 < ProbabilityTheory.gammaPDFReal ((0 + K : ℕ) : ℝ) μ z := by
    rw [zero_add, TauCeti.Probability.gammaPDFReal_nat_eq hK hz.le]; positivity
  exact lt_of_lt_of_le (mul_pos (negBinomWeight_zero_pos hK hε₁) h0_pdf)
    ((summable_epochServicePDF_term hK hμ hε₀ hε₁ hz).le_tsum 0 fun n _ ↦
      mul_nonneg (negBinomWeight_nonneg hε₀ hε₁ n) (ProbabilityTheory.gammaPDFReal_nonneg
        (Nat.cast_pos.mpr (Nat.le_add_left_of_le hK)) hμ z))

/-- Explicit nonnegativity multiplier $\eta(z) = f_{\tilde{Y}}(z)\tilde{\eta}(z)$ for Eq. (33). -/
def optimalDualEta {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax z : ℝ) : ℝ :=
  epochServicePDF K μ ε z * optimalDualEtaRatio θ σ μ ε fmax z

/-- Unfolding lemma for `optimalDualEta`. -/
theorem optimalDualEta_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax z : ℝ) :
    optimalDualEta θ σ μ ε fmax z =
      epochServicePDF K μ ε z * optimalDualEtaRatio θ σ μ ε fmax z := by rfl

/-- Explicit-multiplier Lagrangian KKT stationarity, dual feasibility, and complementary slackness
(Eq. (33)) for $w^*(z) = [\tau^* - z]^+$ with $\eta(z) = f_{\tilde{Y}}(z) \tilde{\eta}(z)$. -/
theorem thm1_lagrangian_stationarity_explicit_eta {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (_hfmax : 0 < fmax) :
    (∀ z : ℝ, 0 < z →
      marginalMSEG θ σ μ (optimalWaitPolicy θ σ μ ε fmax z + z) =
        optimalSumMSE θ σ μ ε fmax + optimalDualZeta θ σ μ ε fmax * (1 - ε) +
          optimalDualEta θ σ μ ε fmax z / epochServicePDF K μ ε z) ∧
    0 ≤ optimalDualZeta θ σ μ ε fmax ∧
    (∀ z : ℝ, 0 ≤ optimalDualEta θ σ μ ε fmax z) ∧
    (∀ z : ℝ, optimalDualEta θ σ μ ε fmax z * optimalWaitPolicy θ σ μ ε fmax z = 0) ∧
    optimalDualZeta θ σ μ ε fmax *
      (epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax) -
        (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0) = 0 := by
  obtain ⟨hstat, hzeta_nn, heta_nn, heta_cs, hzeta_cs⟩ :=
    thm1_lagrangian_stationarity hK hμ hε₀ hε₁ hθ hσ _hfmax
  refine ⟨fun z hz ↦ ?_, hzeta_nn, fun z ↦ ?_, fun z ↦ ?_, hzeta_cs⟩
  · rw [optimalDualEta_def, mul_div_cancel_left₀ _ (epochServicePDF_pos hK hμ hε₀ hε₁ hz).ne']
    exact hstat z
  · exact mul_nonneg (epochServicePDF_nonneg hK hμ hε₀ hε₁ z) (heta_nn z)
  · rw [optimalDualEta_def, mul_assoc, heta_cs z, mul_zero]

/-- The optimal threshold $\tau^*$ satisfies
$H(\tau^*) \ge \frac{1}{1-\epsilon}\left[\frac{K}{f_{\max}} - \frac{K}{\mu}\right]^+$. -/
theorem epochWaitH_optimalThreshold_ge {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (fmax : ℝ) :
    (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 ≤
      epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax) := by
  rw [← epochWaitH_constrainedThreshold hK hμ hε₀ hε₁ fmax]
  exact (strictMonoOn_epochWaitH hK hμ hε₀ hε₁).monotoneOn
    (constrainedThreshold_nonneg hK hμ hε₀ hε₁ fmax)
    (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax) (le_max_right _ _)

/-- The optimal waiting policy $w^*$ satisfies the sampling frequency constraint
$\mathbb{E}[w^*(\tilde{Y})] \ge \frac{1}{1-\epsilon}\left(\frac{K}{f_{\max}} -
\frac{K}{\mu}\right)$. -/
theorem policyExpectedWait_optimalWaitPolicy_ge {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (fmax : ℝ) :
    (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤
      policyExpectedWait K μ ε (optimalWaitPolicy θ σ μ ε fmax) := by
  rw [funext (optimalWaitPolicy_def θ σ μ ε fmax),
    policyExpectedWait_thresholdWaitPolicy hK hμ hε₀ hε₁
      (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax)]
  have h1 : (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤
      (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (one_div_nonneg.mpr (sub_pos.mpr hε₁).le)
  exact h1.trans (epochWaitH_optimalThreshold_ge hK hμ hε₀ hε₁ hθ hσ fmax)

/-! ### 5. Canonical Dinkelbach Auxiliary Problem and Global Optimality (Theorem 1) -/

/-- Feasible set of stationary deterministic waiting policies $w : \mathbb{R} \to \mathbb{R}$ for
Problem (24) under the canonical epoch service-time measure `epochServiceMeasure K μ ε`:
a.e. nonnegative, integrable, and satisfying the sampling frequency constraint Eq. (24). -/
def feasibleWaitPolicies (K : ℕ) (μ ε fmax : ℝ) : Set (ℝ → ℝ) :=
  {w | (∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z) ∧
    Integrable w (epochServiceMeasure K μ ε) ∧
    (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤ policyExpectedWait K μ ε w}

/-- Unfolding lemma for `feasibleWaitPolicies`. -/
theorem feasibleWaitPolicies_def (K : ℕ) (μ ε fmax : ℝ) :
    feasibleWaitPolicies K μ ε fmax =
      {w | (∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z) ∧
        Integrable w (epochServiceMeasure K μ ε) ∧
        (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤ policyExpectedWait K μ ε w} := by rfl

/-- Membership characterization for `feasibleWaitPolicies`. -/
@[simp]
theorem mem_feasibleWaitPolicies_iff {K : ℕ} {μ ε fmax : ℝ} {w : ℝ → ℝ} :
    w ∈ feasibleWaitPolicies K μ ε fmax ↔
      (∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z) ∧
      Integrable w (epochServiceMeasure K μ ε) ∧
      (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤ policyExpectedWait K μ ε w :=
  Iff.rfl

/-- `optimalWaitPolicy θ σ μ ε fmax` belongs to `feasibleWaitPolicies K μ ε fmax`. -/
theorem optimalWaitPolicy_mem_feasibleWaitPolicies {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (_hfmax : 0 < fmax) :
    optimalWaitPolicy θ σ μ ε fmax ∈ feasibleWaitPolicies K μ ε fmax := by
  refine ⟨ae_of_all _ (optimalWaitPolicy_nonneg θ σ μ ε fmax), ?_,
    policyExpectedWait_optimalWaitPolicy_ge hK hμ hε₀ hε₁ hθ hσ fmax⟩
  rw [funext (optimalWaitPolicy_def θ σ μ ε fmax)]
  exact integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₀ hε₁
    (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax)

/-- Evaluated at $\beta = \beta^*$ and $w = w^*$, the canonical `Optimization.dinkelbachObj`
vanishes: $J_{\beta^*}(w^*) = 0$. -/
theorem thm1_dinkelbachObj_optimalWaitPolicy_eq_zero {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax) :
    dinkelbachObj (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
      (optimalSumMSE θ σ μ ε fmax) (optimalWaitPolicy θ σ μ ε fmax) = 0 := by
  have hτ := optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax
  rw [dinkelbachObj_apply, funext (optimalWaitPolicy_def θ σ μ ε fmax),
    policyExpectedMSENum_thresholdWaitPolicy hK hμ hε₀ hε₁ hθ hτ,
    policyExpectedDuration_thresholdWaitPolicy hK hμ hε₀ hε₁ hτ]
  exact thm1_beta_star_eq hK hμ hε₀ hε₁ hθ hσ hfmax

/-- Exact subgradient decomposition of `Optimization.dinkelbachObj` at $\beta^*$ for any a.e.
nonnegative `epochServiceMeasure`-integrable waiting policy $w$. -/
private theorem dinkelbachObj_sub_subgradient_eq_integral {K : ℕ} {θ σ : Fin K → ℝ}
    {μ ε fmax : ℝ} {w : ℝ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    dinkelbachObj (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
        (optimalSumMSE θ σ μ ε fmax) w -
      (marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) - optimalSumMSE θ σ μ ε fmax) *
        (policyExpectedWait K μ ε w - epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax)) =
      ∫ z, ((cumMarginalMSE θ σ μ (z + w z) -
          cumMarginalMSE θ σ μ (z + optimalWaitPolicy θ σ μ ε fmax z)) -
        marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) *
          (w z - optimalWaitPolicy θ σ μ ε fmax z)) ∂(epochServiceMeasure K μ ε) := by
  set τ_star := optimalThreshold θ σ μ ε fmax
  set β_star := optimalSumMSE θ σ μ ε fmax
  have hτ_star : 0 ≤ τ_star := optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax
  have hwstar_eq : optimalWaitPolicy θ σ μ ε fmax = thresholdWaitPolicy τ_star :=
    funext (optimalWaitPolicy_def θ σ μ ε fmax)
  have hwstar_int : Integrable (optimalWaitPolicy θ σ μ ε fmax) (epochServiceMeasure K μ ε) := by
    rw [hwstar_eq]; exact integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₀ hε₁ hτ_star
  have hmse_int :=
    integrable_cumMarginalMSE_of_integrable (σ := σ) hK hμ hε₀ hε₁ hθ hw_nonneg hw_int
  have hmse_star_int := integrable_cumMarginalMSE_of_integrable (σ := σ) hK hμ hε₀ hε₁ hθ
    (ae_of_all _ (optimalWaitPolicy_nonneg θ σ μ ε fmax)) hwstar_int
  have hsub1 : Integrable (fun z ↦ cumMarginalMSE θ σ μ (z + w z) -
      cumMarginalMSE θ σ μ (z + optimalWaitPolicy θ σ μ ε fmax z)) (epochServiceMeasure K μ ε) :=
    hmse_int.sub hmse_star_int
  have hsub2 : Integrable (fun z ↦ marginalMSEG θ σ μ τ_star *
      (w z - optimalWaitPolicy θ σ μ ε fmax z)) (epochServiceMeasure K μ ε) :=
    (hw_int.sub hwstar_int).const_mul _
  rw [integral_sub hsub1 hsub2, integral_sub hmse_int hmse_star_int, integral_const_mul,
    integral_sub hw_int hwstar_int]
  rw [← policyExpectedMSENum_def, ← policyExpectedMSENum_def,
    ← policyExpectedWait_def, ← policyExpectedWait_def,
    hwstar_eq, policyExpectedMSENum_thresholdWaitPolicy hK hμ hε₀ hε₁ hθ hτ_star,
    policyExpectedWait_thresholdWaitPolicy hK hμ hε₀ hε₁ hτ_star,
    dinkelbachObj_apply, policyExpectedDuration_eq_add hK hμ hε₀ hε₁ hw_int]
  have hbal := thm1_beta_star_eq hK hμ hε₀ hε₁ hθ hσ hfmax
  change thresholdSumMSENum θ σ μ ε τ_star -
    β_star * thresholdEpochDuration K μ ε τ_star = 0 at hbal
  rw [thresholdEpochDuration_def] at hbal
  linarith

/-- Global subgradient lower bound for `Optimization.dinkelbachObj` at $\beta^*$ under the single
natural `Integrable w (epochServiceMeasure K μ ε)` hypothesis. -/
theorem dinkelbachObj_ge_subgradient {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ} {w : ℝ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    (marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) - optimalSumMSE θ σ μ ε fmax) *
        (policyExpectedWait K μ ε w - epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax)) ≤
      dinkelbachObj (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
        (optimalSumMSE θ σ μ ε fmax) w := by
  have heq := dinkelbachObj_sub_subgradient_eq_integral hK hμ hε₀ hε₁ hθ hσ hfmax hw_nonneg hw_int
  have hnonneg : 0 ≤ ∫ z, ((cumMarginalMSE θ σ μ (z + w z) -
        cumMarginalMSE θ σ μ (z + optimalWaitPolicy θ σ μ ε fmax z)) -
      marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) *
        (w z - optimalWaitPolicy θ σ μ ε fmax z)) ∂(epochServiceMeasure K μ ε) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw_nonneg] with z hwz
    change 0 ≤ _
    rw [sub_nonneg, optimalWaitPolicy_def]
    exact cumMarginalMSE_sub_threshold_ge hK hθ hσ hμ (optimalThreshold θ σ μ ε fmax) z hwz
  linarith

/-- Dinkelbach auxiliary problem optimality ($0 \le J_{\beta^*}(w)$) for every feasible policy
$w \in \mathrm{feasibleWaitPolicies}\ K\ \mu\ \epsilon\ f_{\max}$. -/
theorem thm1_dinkelbachObj_nonneg_of_feasible {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    {w : ℝ → ℝ} (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax)
    (hw : w ∈ feasibleWaitPolicies K μ ε fmax) :
    0 ≤ dinkelbachObj (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
      (optimalSumMSE θ σ μ ε fmax) w := by
  rcases hw with ⟨hw_nonneg, hw_int, hw_constr⟩
  have hsub := dinkelbachObj_ge_subgradient (fmax := fmax) hK hμ hε₀ hε₁ hθ hσ hfmax
    hw_nonneg hw_int
  have hwait_nonneg := policyExpectedWait_nonneg_of_ae_nonneg hw_nonneg
  have hwait_max : (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 ≤
      policyExpectedWait K μ ε w := by
    rcases max_choice ((K : ℝ) / fmax - (K : ℝ) / μ) 0 with hmax | hmax
    · rwa [hmax]
    · rw [hmax, mul_zero]; exact hwait_nonneg
  rcases le_total (constrainedThreshold K μ ε fmax) (unconstrainedOptThreshold θ σ μ ε) with
    hle | hle
  · have hτ_eq : optimalThreshold θ σ μ ε fmax = unconstrainedOptThreshold θ σ μ ε := by
      rw [optimalThreshold_def, max_eq_left hle]
    have hdiff0 : marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) -
        optimalSumMSE θ σ μ ε fmax = 0 := by
      rw [optimalSumMSE_def, hτ_eq,
        marginalMSEG_unconstrainedOptThreshold_eq hK hμ hε₀ hε₁ hθ hσ, sub_self]
    rw [hdiff0, zero_mul] at hsub; exact hsub
  · have hτ_eq : optimalThreshold θ σ μ ε fmax = constrainedThreshold K μ ε fmax := by
      rw [optimalThreshold_def, max_eq_right hle]
    have hH_eq : epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax) =
        (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 := by
      rw [hτ_eq, epochWaitH_constrainedThreshold hK hμ hε₀ hε₁ fmax]
    have h1 : 0 ≤ marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) -
        optimalSumMSE θ σ μ ε fmax :=
      sub_nonneg.mpr (optimalSumMSE_le_marginalMSEG_optimalThreshold hK hμ hε₀ hε₁ hθ hσ fmax)
    have h2 : 0 ≤ policyExpectedWait K μ ε w -
        epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax) := by
      rw [hH_eq]; exact sub_nonneg.mpr hwait_max
    exact (mul_nonneg h1 h2).trans hsub

/-- Canonical Dinkelbach master value vanishes at $\beta^*$ (Eq. (32)):
$p(\beta^*) = \mathrm{Optimization.dinkelbachVal} = 0$. -/
theorem thm1_dinkelbachVal_eq_zero {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax) :
    dinkelbachVal (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
      (feasibleWaitPolicies K μ ε fmax) (optimalSumMSE θ σ μ ε fmax) = 0 := by
  have hmem := optimalWaitPolicy_mem_feasibleWaitPolicies hK hμ hε₀ hε₁ hθ hσ hfmax
  have hzero := thm1_dinkelbachObj_optimalWaitPolicy_eq_zero hK hμ hε₀ hε₁ hθ hσ hfmax
  have hmin : IsMinOn
      (dinkelbachObj (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
        (optimalSumMSE θ σ μ ε fmax))
      (feasibleWaitPolicies K μ ε fmax) (optimalWaitPolicy θ σ μ ε fmax) := by
    intro w hw
    rw [hzero]
    exact thm1_dinkelbachObj_nonneg_of_feasible hK hμ hε₀ hε₁ hθ hσ hfmax hw
  rw [hmin.dinkelbachVal_eq hmem, hzero]

/-- For every $\beta \le \sum_{k=1}^K \frac{\sigma_k^2}{2\theta_k}$, the Dinkelbach image over
`feasibleWaitPolicies K μ ε fmax` is bounded below. -/
private theorem bddBelow_dinkelbachObj_feasibleWaitPolicies {K : ℕ} {θ σ : Fin K → ℝ}
    {μ ε fmax β : ℝ} (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hβ : β ≤ totalStationaryVar θ σ) :
    BddBelow
      (dinkelbachObj (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε) β ''
        feasibleWaitPolicies K μ ε fmax) := by
  have : IsProbabilityMeasure (epochServiceMeasure K μ ε) :=
    isProbabilityMeasure_epochServiceMeasure hK hμ hε₀ hε₁
  set C : ℝ :=
    ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) * ((1 / (2 * θ k)) * (μ / (2 * θ k + μ)))
  refine ⟨-C, ?_⟩
  rintro _ ⟨w, ⟨hw_nonneg, hw_int, _⟩, rfl⟩
  have hsum_int : Integrable (fun z ↦ z + w z) (epochServiceMeasure K μ ε) :=
    (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁).add hw_int
  have hmse_int :=
    integrable_cumMarginalMSE_of_integrable (σ := σ) hK hμ hε₀ hε₁ hθ hw_nonneg hw_int
  have hle_int :
      ∫ z, (totalStationaryVar θ σ * (z + w z) - C) ∂(epochServiceMeasure K μ ε) ≤
        ∫ z, cumMarginalMSE θ σ μ (z + w z) ∂(epochServiceMeasure K μ ε) := by
    refine integral_mono_ae ((hsum_int.const_mul _).sub (integrable_const C)) hmse_int ?_
    filter_upwards [ae_pos_epochServiceMeasure K μ ε, hw_nonneg] with z _ _
    exact totalStationaryVar_mul_sub_le_cumMarginalMSE hθ hμ
  rw [integral_sub (hsum_int.const_mul _) (integrable_const C), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hle_int
  have hD_pos := policyExpectedDuration_pos_of_ae_nonneg hK hμ hε₀ hε₁ hw_nonneg hw_int
  rw [policyExpectedDuration_def] at hD_pos
  rw [dinkelbachObj_apply, policyExpectedMSENum_def, policyExpectedDuration_def]
  have hβ_le : β * ∫ z, (z + w z) ∂(epochServiceMeasure K μ ε) ≤
      totalStationaryVar θ σ * ∫ z, (z + w z) ∂(epochServiceMeasure K μ ε) :=
    mul_le_mul_of_nonneg_right hβ hD_pos.le
  linarith

/-- Uniqueness of the Dinkelbach root $p(\beta) = 0$ on
$(-\infty, \sum_{k=1}^K \frac{\sigma_k^2}{2\theta_k}]$ (Eq. (32)). -/
theorem thm1_dinkelbachVal_eq_zero_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax β : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax)
    (hβ : β ≤ totalStationaryVar θ σ) :
    dinkelbachVal (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
        (feasibleWaitPolicies K μ ε fmax) β = 0 ↔
      β = optimalSumMSE θ σ μ ε fmax := by
  have hmem := optimalWaitPolicy_mem_feasibleWaitPolicies hK hμ hε₀ hε₁ hθ hσ hfmax
  have hne : (feasibleWaitPolicies K μ ε fmax).Nonempty := ⟨_, hmem⟩
  have hbdd := bddBelow_dinkelbachObj_feasibleWaitPolicies (fmax := fmax) hK hμ hε₀ hε₁ hθ hβ
  constructor
  · intro hval0
    rcases lt_trichotomy β (optimalSumMSE θ σ μ ε fmax) with hlt | heq | hgt
    · exfalso
      have hpos : 0 < (optimalSumMSE θ σ μ ε fmax - β) * ((K : ℝ) / (μ * (1 - ε))) :=
        mul_pos (sub_pos.mpr hlt) (div_pos (Nat.cast_pos.mpr hK) (mul_pos hμ (sub_pos.mpr hε₁)))
      have hlb : (optimalSumMSE θ σ μ ε fmax - β) * ((K : ℝ) / (μ * (1 - ε))) ≤
          dinkelbachVal (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
            (feasibleWaitPolicies K μ ε fmax) β := by
        rw [le_dinkelbachVal_iff hne hbdd]
        intro w hw
        have h0 := thm1_dinkelbachObj_nonneg_of_feasible hK hμ hε₀ hε₁ hθ hσ hfmax hw
        have hdiff := dinkelbachObj_sub_dinkelbachObj
          (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
          β (optimalSumMSE θ σ μ ε fmax) w
        have hD_ge : (K : ℝ) / (μ * (1 - ε)) ≤ policyExpectedDuration K μ ε w := by
          rw [policyExpectedDuration_eq_add hK hμ hε₀ hε₁ hw.2.1]
          linarith [policyExpectedWait_nonneg_of_ae_nonneg hw.1]
        have hmul := mul_le_mul_of_nonneg_left hD_ge (sub_nonneg.mpr hlt.le)
        linarith
      linarith
    · exact heq
    · exfalso
      have hle := dinkelbachVal_le_of_mem hbdd hmem
      have hdiff := dinkelbachObj_sub_dinkelbachObj
        (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
        β (optimalSumMSE θ σ μ ε fmax) (optimalWaitPolicy θ σ μ ε fmax)
      have h0 := thm1_dinkelbachObj_optimalWaitPolicy_eq_zero hK hμ hε₀ hε₁ hθ hσ hfmax
      have hD_pos := policyExpectedDuration_pos_of_ae_nonneg hK hμ hε₀ hε₁ hmem.1 hmem.2.1
      have hneg : (optimalSumMSE θ σ μ ε fmax - β) *
          policyExpectedDuration K μ ε (optimalWaitPolicy θ σ μ ε fmax) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hgt) hD_pos
      linarith
  · rintro rfl
    exact thm1_dinkelbachVal_eq_zero hK hμ hε₀ hε₁ hθ hσ hfmax

/-- Theorem 1: global optimality of the threshold waiting policy
$w^*(z) = [\tau^* - z]^+$ for Problem (24) over all stationary deterministic waiting policies
$w \in \mathrm{feasibleWaitPolicies}\ K\ \mu\ \epsilon\ f_{\max}$:
1. $w^*$ is feasible (`optimalWaitPolicy θ σ μ ε fmax ∈ feasibleWaitPolicies K μ ε fmax`),
2. $w^*$ achieves long-term average sum MSE $\beta^* = \mathrm{optimalSumMSE}\ \theta\ \sigma\
   \mu\ \epsilon\ f_{\max}$, and
3. every $w \in \mathrm{feasibleWaitPolicies}\ K\ \mu\ \epsilon\ f_{\max}$ satisfies
   $\beta^* \le \mathrm{policySumMSE}\ \theta\ \sigma\ \mu\ \epsilon\ w$. -/
theorem thm1_optimalWaitPolicy_minimizes_sumMSE {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax) :
    optimalWaitPolicy θ σ μ ε fmax ∈ feasibleWaitPolicies K μ ε fmax ∧
    policySumMSE θ σ μ ε (optimalWaitPolicy θ σ μ ε fmax) = optimalSumMSE θ σ μ ε fmax ∧
    IsMinOn (policySumMSE θ σ μ ε) (feasibleWaitPolicies K μ ε fmax)
      (optimalWaitPolicy θ σ μ ε fmax) := by
  have hmem := optimalWaitPolicy_mem_feasibleWaitPolicies hK hμ hε₀ hε₁ hθ hσ hfmax
  have hval : policySumMSE θ σ μ ε (optimalWaitPolicy θ σ μ ε fmax) =
      optimalSumMSE θ σ μ ε fmax := by
    rw [funext (optimalWaitPolicy_def θ σ μ ε fmax),
      policySumMSE_thresholdWaitPolicy hK hμ hε₀ hε₁ hθ
        (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax),
      optimalSumMSE_def]
  refine ⟨hmem, hval, ?_⟩
  have hmin_ratio : IsMinOn
      (fun w ↦ policyExpectedMSENum θ σ μ ε w / policyExpectedDuration K μ ε w)
      (feasibleWaitPolicies K μ ε fmax) (optimalWaitPolicy θ σ μ ε fmax) := by
    rw [isMinOn_div_iff_isMinOn_dinkelbachObj
      (fun w (hw : w ∈ feasibleWaitPolicies K μ ε fmax) ↦
        policyExpectedDuration_pos_of_ae_nonneg hK hμ hε₀ hε₁ hw.1 hw.2.1) hmem]
    intro w hw
    have hval_div : policyExpectedMSENum θ σ μ ε (optimalWaitPolicy θ σ μ ε fmax) /
        policyExpectedDuration K μ ε (optimalWaitPolicy θ σ μ ε fmax) =
        optimalSumMSE θ σ μ ε fmax := by
      rwa [← policySumMSE_def]
    rw [hval_div, thm1_dinkelbachObj_optimalWaitPolicy_eq_zero hK hμ hε₀ hε₁ hθ hσ hfmax]
    exact thm1_dinkelbachObj_nonneg_of_feasible hK hμ hε₀ hε₁ hθ hσ hfmax hw
  rw [funext (policySumMSE_def θ σ μ ε)]
  exact hmin_ratio

/-- Almost-everywhere uniqueness of the optimal waiting policy in Theorem 1: any feasible policy
$w \in \mathrm{feasibleWaitPolicies}\ K\ \mu\ \epsilon\ f_{\max}$ achieving $\beta^*$ coincides
with `optimalWaitPolicy θ σ μ ε fmax` almost everywhere under `epochServiceMeasure K μ ε`. -/
theorem thm1_optimalWaitPolicy_ae_unique {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ} {w : ℝ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax)
    (hw : w ∈ feasibleWaitPolicies K μ ε fmax)
    (hopt : policySumMSE θ σ μ ε w = optimalSumMSE θ σ μ ε fmax) :
    w =ᵐ[epochServiceMeasure K μ ε] optimalWaitPolicy θ σ μ ε fmax := by
  rcases hw with ⟨hw_nonneg, hw_int, hw_constr⟩
  have hD_pos := policyExpectedDuration_pos_of_ae_nonneg hK hμ hε₀ hε₁ hw_nonneg hw_int
  have hdink0 : dinkelbachObj (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε)
      (optimalSumMSE θ σ μ ε fmax) w = 0 := by
    rw [dinkelbachObj_eq_zero_iff hD_pos, ← policySumMSE_def]; exact hopt
  have hsub_nonneg :
      0 ≤ (marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) - optimalSumMSE θ σ μ ε fmax) *
        (policyExpectedWait K μ ε w - epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax)) := by
    have hwait_nonneg := policyExpectedWait_nonneg_of_ae_nonneg hw_nonneg
    have hwait_max : (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 ≤
        policyExpectedWait K μ ε w := by
      rcases max_choice ((K : ℝ) / fmax - (K : ℝ) / μ) 0 with hmax | hmax
      · rwa [hmax]
      · rw [hmax, mul_zero]; exact hwait_nonneg
    rcases le_total (constrainedThreshold K μ ε fmax) (unconstrainedOptThreshold θ σ μ ε) with
      hle | hle
    · have hτ_eq : optimalThreshold θ σ μ ε fmax = unconstrainedOptThreshold θ σ μ ε := by
        rw [optimalThreshold_def, max_eq_left hle]
      rw [optimalSumMSE_def, hτ_eq,
        marginalMSEG_unconstrainedOptThreshold_eq hK hμ hε₀ hε₁ hθ hσ, sub_self, zero_mul]
    · have hτ_eq : optimalThreshold θ σ μ ε fmax = constrainedThreshold K μ ε fmax := by
        rw [optimalThreshold_def, max_eq_right hle]
      have h1 : 0 ≤ marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) -
          optimalSumMSE θ σ μ ε fmax :=
        sub_nonneg.mpr (optimalSumMSE_le_marginalMSEG_optimalThreshold hK hμ hε₀ hε₁ hθ hσ fmax)
      have h2 : 0 ≤ policyExpectedWait K μ ε w -
          epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax) := by
        rw [hτ_eq, epochWaitH_constrainedThreshold hK hμ hε₀ hε₁ fmax]
        exact sub_nonneg.mpr hwait_max
      exact mul_nonneg h1 h2
  let f : ℝ → ℝ := fun z ↦
    (cumMarginalMSE θ σ μ (z + w z) -
        cumMarginalMSE θ σ μ (z + optimalWaitPolicy θ σ μ ε fmax z)) -
      marginalMSEG θ σ μ (optimalThreshold θ σ μ ε fmax) *
        (w z - optimalWaitPolicy θ σ μ ε fmax z)
  have hf_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ f z := by
    filter_upwards [hw_nonneg] with z hwz
    dsimp [f]
    rw [sub_nonneg, optimalWaitPolicy_def]
    exact cumMarginalMSE_sub_threshold_ge hK hθ hσ hμ (optimalThreshold θ σ μ ε fmax) z hwz
  have hf_int : Integrable f (epochServiceMeasure K μ ε) := by
    have hwstar_int : Integrable (optimalWaitPolicy θ σ μ ε fmax) (epochServiceMeasure K μ ε) := by
      rw [funext (optimalWaitPolicy_def θ σ μ ε fmax)]
      exact integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₀ hε₁
        (optimalThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ fmax)
    exact ((integrable_cumMarginalMSE_of_integrable (σ := σ) hK hμ hε₀ hε₁ hθ hw_nonneg hw_int).sub
      (integrable_cumMarginalMSE_of_integrable (σ := σ) hK hμ hε₀ hε₁ hθ
        (ae_of_all _ (optimalWaitPolicy_nonneg θ σ μ ε fmax)) hwstar_int)).sub
      ((hw_int.sub hwstar_int).const_mul _)
  have hf_int_eq :=
    dinkelbachObj_sub_subgradient_eq_integral hK hμ hε₀ hε₁ hθ hσ hfmax hw_nonneg hw_int
  have hf_int_zero : ∫ z, f z ∂(epochServiceMeasure K μ ε) = 0 := by
    have hge : 0 ≤ ∫ z, f z ∂(epochServiceMeasure K μ ε) := integral_nonneg_of_ae hf_nonneg
    change _ = ∫ z, f z ∂(epochServiceMeasure K μ ε) at hf_int_eq
    linarith
  have hf_ae_zero : f =ᵐ[epochServiceMeasure K μ ε] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hf_nonneg hf_int).mp hf_int_zero
  filter_upwards [hw_nonneg, hf_ae_zero] with z hwz hfz
  by_contra hne
  have hgt := cumMarginalMSE_sub_threshold_gt hK hθ hσ hμ
    (optimalThreshold θ σ μ ε fmax) z hwz (by rwa [← optimalWaitPolicy_def])
  have hfz' : f z = 0 := hfz
  dsimp [f] at hfz'
  rw [optimalWaitPolicy_def] at hfz'
  linarith

/-- Unconditional `IsGLB` Dinkelbach uniqueness (Eq. (32)): for all $\beta \in \mathbb{R}$,
$0$ is the greatest lower bound of $J_\beta$ over `feasibleWaitPolicies K μ ε fmax` iff
$\beta = \beta^*$. -/
theorem thm1_isGLB_dinkelbachObj_zero_iff {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax β : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax) :
    IsGLB (dinkelbachObj (policyExpectedMSENum θ σ μ ε) (policyExpectedDuration K μ ε) β ''
      feasibleWaitPolicies K μ ε fmax) 0 ↔ β = optimalSumMSE θ σ μ ε fmax := by
  set β_star := optimalSumMSE θ σ μ ε fmax
  have hmem := optimalWaitPolicy_mem_feasibleWaitPolicies hK hμ hε₀ hε₁ hθ hσ hfmax
  have h0_star := thm1_dinkelbachObj_optimalWaitPolicy_eq_zero hK hμ hε₀ hε₁ hθ hσ hfmax
  refine ⟨fun ⟨hlb, hglb⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸
      thm1_dinkelbachObj_nonneg_of_feasible hK hμ hε₀ hε₁ hθ hσ hfmax hw,
    fun c hc ↦ h0_star ▸ hc ⟨_, hmem, rfl⟩⟩⟩
  rcases lt_trichotomy β β_star with hlt | heq | hgt
  · have hle_lb : (β_star - β) * ((K : ℝ) / (μ * (1 - ε))) ≤ 0 := by
      refine hglb fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ ?_
      have h0 := thm1_dinkelbachObj_nonneg_of_feasible hK hμ hε₀ hε₁ hθ hσ hfmax hw
      have hdiff := dinkelbachObj_sub_dinkelbachObj (policyExpectedMSENum θ σ μ ε)
        (policyExpectedDuration K μ ε) β β_star w
      have hD_ge : (K : ℝ) / (μ * (1 - ε)) ≤ policyExpectedDuration K μ ε w :=
        policyExpectedDuration_eq_add hK hμ hε₀ hε₁ hw.2.1 ▸
          le_add_of_nonneg_left (policyExpectedWait_nonneg_of_ae_nonneg hw.1)
      nlinarith [mul_le_mul_of_nonneg_left hD_ge (sub_nonneg.mpr hlt.le)]
    linarith [mul_pos (sub_pos.mpr hlt)
      (div_pos (Nat.cast_pos.mpr hK) (mul_pos hμ (sub_pos.mpr hε₁)))]
  · exact heq
  · linarith [hlb ⟨_, hmem, rfl⟩,
      dinkelbachObj_sub_dinkelbachObj (policyExpectedMSENum θ σ μ ε)
        (policyExpectedDuration K μ ε) β β_star (optimalWaitPolicy θ σ μ ε fmax),
      mul_neg_of_neg_of_pos (sub_neg.mpr hgt)
        (policyExpectedDuration_pos_of_ae_nonneg hK hμ hε₀ hε₁ hmem.1 hmem.2.1)]

end Papers.arxiv_2209_11213

end
