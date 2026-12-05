module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2205_00336.ExtendedStein

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2205_00336.BiasedMinimizerExistence
import Papers.arxiv_2205_00336.OracleAndLowerBound
import Papers.arxiv_2205_00336.PwcEstimationBounds
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Convergence Rates for Biased Risk Minimization (`thrm-pwc-rate` & `corollary-pwc-rate`)

Formalizes the unconditional finite-sample and asymptotic (`Asymptotics.IsBigO` / `IsTheta`)
excess-risk bounds for biased KDE risk minimization over `classD0` (Theorem `\ref{thrm-pwc-rate}`)
and `classC0` (Corollary `\ref{corollary-pwc-rate}`) in `arXiv:2205.00336`, connects the
explicit isotonic PAVA estimator (`\eqref{eq-penaltyabsorption}`) to Theorem `\ref{thrm-pwc-rate}`
over almost-surely distinct Gaussian samples, and provides concrete non-degenerate joint
non-vacuity witnesses, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.pwc_d0_excess_risk_le`,
  `Papers.arxiv_2205_00336.pwc_d0_abs_excess_risk_le`,
  `Papers.arxiv_2205_00336.pwc_c0_excess_risk_le`,
  `Papers.arxiv_2205_00336.pwc_c0_abs_excess_risk_le`: unconditional finite-sample one-sided
  and two-sided regret bounds for exact `IsBiasedD0Minimizer` and `IsBiasedC0Minimizer`
  estimators (automatic measurability discharged via `BiasedMinimizerExistence.lean`).
- `Papers.arxiv_2205_00336.pwc_d0_excess_risk_isBigO`,
  `Papers.arxiv_2205_00336.pwc_c0_excess_risk_isBigO`: asymptotic `Asymptotics.IsBigO` forms of
  Theorem `\ref{thrm-pwc-rate}` and Corollary `\ref{corollary-pwc-rate}` under
  $h_n \asymp \sigma n^{-1/6}$ (`IsTheta`).
- `Papers.arxiv_2205_00336.ae_strictMono_sort_gaussian`,
  `Papers.arxiv_2205_00336.pavaBiasedD0Estimator`,
  `Papers.arxiv_2205_00336.pwc_pava_excess_risk_isBigO`: almost-sure distinctness of
  independent Gaussian observations, explicit PAVA estimator from `\eqref{eq-penaltyabsorption}`,
  and its $n^{-1/3}(C_n + \sqrt{\log n})^2$ regret rate.
- `Papers.arxiv_2205_00336.exists_pwc_d0_rate_joint_witness`,
  `Papers.arxiv_2205_00336.exists_pwc_c0_rate_joint_witness`: concrete non-degenerate joint
  non-vacuity witnesses for Theorem `\ref{thrm-pwc-rate}` and Corollary `\ref{corollary-pwc-rate}`.

## Source correspondence

Corresponds to Theorem `\ref{thrm-pwc-rate}`, Corollary `\ref{corollary-pwc-rate}`, and
`\eqref{eq-penaltyabsorption}` in `paper.tex` (lines 301–349) and
Appendix B of `supplement.tex` (lines 754–915).

## Formalization notes

None for the `classD0` / `classC0` upper and two-sided regret rates proved here; see
`Papers/arxiv_2205_00336/README.md#formalization-notes` and
`Papers/arxiv_2205_00336/Errata.lean` for the corrected `+ n \sigma^2 w_h` sign in Eq. (15)
(`eq-penaltyabsorption`) and the failure of Theorem 3 (`thrm-pwc-implementation`) on `classC0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

/-! ### 1. Unconditional Finite-Sample Excess-Risk Bounds -/

section UnconditionalFiniteSample

/-- Unconditional finite-sample excess-risk upper bound for any exact `IsBiasedD0Minimizer`
(`thrm-pwc-rate`): `AEStronglyMeasurable` regularity of `oracleLoss` is inferred automatically
from `aestronglyMeasurable_oracleLoss_of_isBiasedD0Minimizer`. -/
theorem pwc_d0_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    {C_n : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsBiasedD0Minimizer σ h (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω) (dhat ω)) :
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      47000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hc₁
  have hmeas := aestronglyMeasurable_oracleLoss_of_isBiasedD0Minimizer hh_pos (by omega : 0 < n)
    (Real.sqrt_nonneg _) θ (fun i ↦ (hlaw i).aemeasurable) hdhat
  simpa only [zero_add] using pwc_d0_excess_risk_le_of_h_bounds (ε := 0) hσ hc₁_pos hc₂_pos hn θ hθ
    hindep hlaw hc₁ hc₂ (fun ω ↦ (hdhat ω).1)
    (fun ω d hd ↦ by simpa only [add_zero] using (hdhat ω).2 d hd) hmeas

/-- Unconditional two-sided finite-sample excess-risk bound for any exact `IsBiasedD0Minimizer`
(`thrm-pwc-rate`). -/
theorem pwc_d0_abs_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    {C_n : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsBiasedD0Minimizer σ h (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω) (dhat ω)) :
    |seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ)| ≤
      180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hc₁
  have hmeas := aestronglyMeasurable_oracleLoss_of_isBiasedD0Minimizer hh_pos (by omega : 0 < n)
    (Real.sqrt_nonneg _) θ (fun i ↦ (hlaw i).aemeasurable) hdhat
  exact pwc_d0_abs_excess_risk_le_of_isBiasedD0Minimizer hσ hc₁_pos hc₂_pos hn θ hθ hindep hlaw
    hc₁ hc₂ hdhat hmeas

/-- Unconditional finite-sample excess-risk upper bound for any exact `IsBiasedC0Minimizer`
(`corollary-pwc-rate`). -/
theorem pwc_c0_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    {C_n : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsBiasedC0Minimizer σ h (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω) (dhat ω)) :
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      47000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hc₁
  have hmeas := aestronglyMeasurable_oracleLoss_of_isBiasedC0Minimizer hh_pos (by omega : 0 < n)
    (Real.sqrt_nonneg _) θ (fun i ↦ (hlaw i).aemeasurable) hdhat
  simpa only [zero_add] using pwc_c0_excess_risk_le_of_h_bounds (ε := 0) hσ hc₁_pos hc₂_pos hn θ hθ
    hindep hlaw hc₁ hc₂ (fun ω ↦ (hdhat ω).1)
    (fun ω d hd ↦ by simpa only [add_zero] using (hdhat ω).2 d hd) hmeas

/-- Unconditional two-sided finite-sample excess-risk bound for any exact `IsBiasedC0Minimizer`
(`corollary-pwc-rate`). -/
theorem pwc_c0_abs_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    {C_n : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsBiasedC0Minimizer σ h (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω) (dhat ω)) :
    |seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ)| ≤
      180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hc₁
  have hmeas := aestronglyMeasurable_oracleLoss_of_isBiasedC0Minimizer hh_pos (by omega : 0 < n)
    (Real.sqrt_nonneg _) θ (fun i ↦ (hlaw i).aemeasurable) hdhat
  exact pwc_c0_abs_excess_risk_le_of_isBiasedC0Minimizer hσ hc₁_pos hc₂_pos hn θ hθ hindep hlaw
    hc₁ hc₂ hdhat hmeas

end UnconditionalFiniteSample

/-! ### 2. Asymptotic `IsBigO` Theorems (`thrm-pwc-rate` & `corollary-pwc-rate`) -/

section AsymptoticPwcRates

private lemma extract_bandwidth_constants {σ : ℝ} (hσ : 0 < σ) (h : ℕ → ℝ)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_theta : h =Θ[atTop] (fun n : ℕ ↦ σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ n : ℕ in atTop, c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h n ∧
        h n ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
  obtain ⟨K_hi, hK_hi⟩ := Asymptotics.IsBigO.bound hh_theta.1
  obtain ⟨K_lo, hK_lo⟩ := Asymptotics.IsBigO.bound hh_theta.2
  let c₂ : ℝ := max K_hi 1
  let c₁ : ℝ := (max K_lo 1)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hh_pos, hK_hi, hK_lo] with n hn hh_p hhi hlo
  have hrate_pos : 0 < σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) :=
    mul_pos hσ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  rw [Real.norm_of_nonneg hh_p.le, Real.norm_of_nonneg hrate_pos.le] at hhi hlo
  have hlo' : σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ max K_lo 1 * h n :=
    hlo.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_p.le)
  have hc₁_le : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h n := by
    rw [mul_assoc]
    exact (inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right K_lo 1))).mpr hlo'
  have hc₂_le : h n ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) :=
    hhi.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hrate_pos.le)
  exact ⟨hc₁_le, hc₂_le⟩

/-- **Theorem `\ref{thrm-pwc-rate}` (`Asymptotics.IsBigO` form, exact ERM over `classD0`)**:
for independent $X_i \sim N(\theta_i, \sigma^2)$ with $|\theta_i| \le C_n$,
$b_n = \sqrt{(8/3)\sigma^2 \log n}$, and $h_n > 0$ satisfying $h_n \asymp \sigma n^{-1/6}$,
any exact biased-risk minimizer $\tilde{d}_{h_n} \in \mathcal{D}_{0,n}$ achieves
$$R(\tilde{d}_{h_n}; \theta) - R(d^*; \theta) =
  \mathcal{O}\left\{ n^{-1/3}\left(C_n + \log^{1/2} n\right)^2 \right\}.$$ -/
theorem pwc_d0_excess_risk_isBigO {σ : ℝ} (hσ : 0 < σ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ) (hθ : ∀ n i, |θ n i| ≤ C n)
    (X : ∀ n, Fin n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq σ)) (P n))
    (h : ℕ → ℝ) (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_theta : h =Θ[atTop] (fun n : ℕ ↦ σ * (n : ℝ) ^ (-(1 / 6 : ℝ))))
    (dhat : ∀ n, Ω n → ℝ → ℝ)
    (hdhat : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      IsBiasedD0Minimizer σ (h n) hn (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ)))
        (fun i ↦ X n i ω) (dhat n ω)) :
    (fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
        seqRiskFixed (P n) (θ n) (X n) (oracleEst σ (θ n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hbw⟩ := extract_bandwidth_constants hσ h hh_pos hh_theta
  refine IsBigO.of_bound (180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 3, hbw] with n hn ⟨hc₁, hc₂⟩
  have h0 : 0 < n := by omega
  have habs := pwc_d0_abs_excess_risk_le hσ hc₁_pos hc₂_pos hn (θ n) (hθ n)
    (hindep n) (hlaw n) hc₁ hc₂ (hdhat n h0)
  have hrate_nn : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrate_nn]
  simpa only [mul_assoc] using habs

/-- **Corollary `\ref{corollary-pwc-rate}` (`Asymptotics.IsBigO` form, exact ERM over `classC0`)**:
any exact biased-risk minimizer $\bar{d}_{h_n} \in \mathcal{C}_{0,n}$ achieves
$$R(\bar{d}_{h_n}; \theta) - R(d^*; \theta) =
  \mathcal{O}\left\{ n^{-1/3}\left(C_n + \log^{1/2} n\right)^2 \right\}.$$ -/
theorem pwc_c0_excess_risk_isBigO {σ : ℝ} (hσ : 0 < σ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ) (hθ : ∀ n i, |θ n i| ≤ C n)
    (X : ∀ n, Fin n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq σ)) (P n))
    (h : ℕ → ℝ) (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_theta : h =Θ[atTop] (fun n : ℕ ↦ σ * (n : ℝ) ^ (-(1 / 6 : ℝ))))
    (dhat : ∀ n, Ω n → ℝ → ℝ)
    (hdhat : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      IsBiasedC0Minimizer σ (h n) hn (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ)))
        (fun i ↦ X n i ω) (dhat n ω)) :
    (fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
        seqRiskFixed (P n) (θ n) (X n) (oracleEst σ (θ n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hbw⟩ := extract_bandwidth_constants hσ h hh_pos hh_theta
  refine IsBigO.of_bound (180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 3, hbw] with n hn ⟨hc₁, hc₂⟩
  have h0 : 0 < n := by omega
  have habs := pwc_c0_abs_excess_risk_le hσ hc₁_pos hc₂_pos hn (θ n) (hθ n)
    (hindep n) (hlaw n) hc₁ hc₂ (hdhat n h0)
  have hrate_nn : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrate_nn]
  simpa only [mul_assoc] using habs

/-- **Theorem `\ref{thrm-pwc-rate}` (approximate $\varepsilon_n$-ERM version over `classD0`)**:
extends `pwc_d0_excess_risk_isBigO` to measurable $\varepsilon_n$-minimizers whenever
$\varepsilon_n = \mathcal{O}(n^{-1/3}(C_n + \sqrt{\log n})^2)$. -/
theorem pwc_d0_excess_risk_isBigO_approx {σ : ℝ} (hσ : 0 < σ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ) (hθ : ∀ n i, |θ n i| ≤ C n)
    (X : ∀ n, Fin n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq σ)) (P n))
    (h : ℕ → ℝ) (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_theta : h =Θ[atTop] (fun n : ℕ ↦ σ * (n : ℝ) ^ (-(1 / 6 : ℝ))))
    (dhat : ∀ n, Ω n → ℝ → ℝ) (ε : ℕ → ℝ) (hε_nn : ∀ n, 0 ≤ ε n)
    (hε_bigO : ε =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2))
    (hdhat_mem : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      dhat n ω ∈ classD0 hn (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X n i ω))
    (hdhat_opt : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      ∀ d ∈ classD0 hn (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X n i ω),
        biasedRisk σ (h n) (dhat n ω) (fun i ↦ X n i ω) ≤
          biasedRisk σ (h n) d (fun i ↦ X n i ω) + ε n)
    (hdhat_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ oracleLoss (θ n) (dhat n ω)
      (fun i ↦ X n i ω)) (P n)) :
    (fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
        seqRiskFixed (P n) (θ n) (X n) (oracleEst σ (θ n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hbw⟩ := extract_bandwidth_constants hσ h hh_pos hh_theta
  obtain ⟨c_ε, hc_ε⟩ := Asymptotics.IsBigO.bound hε_bigO
  refine IsBigO.of_bound (c_ε + 180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 3, hbw, hc_ε] with n hn ⟨hc₁, hc₂⟩ hε_bd
  have h0 : 0 < n := by omega
  have habs := pwc_d0_abs_excess_risk_le_of_h_bounds hσ hc₁_pos hc₂_pos hn (θ n) (hθ n)
    (hindep n) (hlaw n) hc₁ hc₂ (hdhat_mem n h0) (hdhat_opt n h0) (hdhat_meas n)
  have hrate_nn : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2 := by positivity
  have hε_le : ε n ≤ c_ε * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
    rwa [Real.norm_of_nonneg (hε_nn n), Real.norm_of_nonneg hrate_nn] at hε_bd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrate_nn]
  nlinarith [habs, hε_le]

/-- **Corollary `\ref{corollary-pwc-rate}` (approximate $\varepsilon_n$-ERM version over
`classC0`)**. -/
theorem pwc_c0_excess_risk_isBigO_approx {σ : ℝ} (hσ : 0 < σ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ) (hθ : ∀ n i, |θ n i| ≤ C n)
    (X : ∀ n, Fin n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq σ)) (P n))
    (h : ℕ → ℝ) (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_theta : h =Θ[atTop] (fun n : ℕ ↦ σ * (n : ℝ) ^ (-(1 / 6 : ℝ))))
    (dhat : ∀ n, Ω n → ℝ → ℝ) (ε : ℕ → ℝ) (hε_nn : ∀ n, 0 ≤ ε n)
    (hε_bigO : ε =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2))
    (hdhat_mem : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      dhat n ω ∈ classC0 hn (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X n i ω))
    (hdhat_opt : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      ∀ d ∈ classC0 hn (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X n i ω),
        biasedRisk σ (h n) (dhat n ω) (fun i ↦ X n i ω) ≤
          biasedRisk σ (h n) d (fun i ↦ X n i ω) + ε n)
    (hdhat_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ oracleLoss (θ n) (dhat n ω)
      (fun i ↦ X n i ω)) (P n)) :
    (fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
        seqRiskFixed (P n) (θ n) (X n) (oracleEst σ (θ n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hbw⟩ := extract_bandwidth_constants hσ h hh_pos hh_theta
  obtain ⟨c_ε, hc_ε⟩ := Asymptotics.IsBigO.bound hε_bigO
  refine IsBigO.of_bound (c_ε + 180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 3, hbw, hc_ε] with n hn ⟨hc₁, hc₂⟩ hε_bd
  have h0 : 0 < n := by omega
  have habs := pwc_c0_abs_excess_risk_le_of_h_bounds hσ hc₁_pos hc₂_pos hn (θ n) (hθ n)
    (hindep n) (hlaw n) hc₁ hc₂ (hdhat_mem n h0) (hdhat_opt n h0) (hdhat_meas n)
  have hrate_nn : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2 := by positivity
  have hε_le : ε n ≤ c_ε * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
    rwa [Real.norm_of_nonneg (hε_nn n), Real.norm_of_nonneg hrate_nn] at hε_bd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrate_nn]
  nlinarith [habs, hε_le]

end AsymptoticPwcRates

/-! ### 3. Explicit PAVA Estimator Witness and Joint Non-Vacuity -/

section PavaWitnessAndNonVacuity

private lemma gaussianReal_singleton_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianReal μ (sigmaSq σ) {x} = 0 := by
  rw [gaussianReal_of_var_ne_zero μ (sigmaSq_ne_zero_iff.mpr hσ.ne')]
  exact (withDensity_absolutelyContinuous _ _) Real.volume_singleton

/-- Independent Gaussian observations with $\sigma > 0$ are almost surely pairwise distinct, so
their order statistics `x ∘ Tuple.sort x` are almost surely strictly increasing. -/
theorem ae_strictMono_sort_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∀ᵐ ω ∂P, StrictMono ((fun i ↦ X i ω) ∘ Tuple.sort (fun i ↦ X i ω)) := by
  have hpair_null : ∀ i j : Fin n, i ≠ j → P {ω | X i ω = X j ω} = 0 := fun i j hij ↦ by
    have : IsProbabilityMeasure P := (hlaw i).isProbabilityMeasure
    have hind : IndepFun (X i) (X j) P := hindep.indepFun hij
    have hmap : Measure.map (fun ω ↦ (X i ω, X j ω)) P =
        (gaussianReal (θ i) (sigmaSq σ)).prod (gaussianReal (θ j) (sigmaSq σ)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hlaw i).aemeasurable
          (hlaw j).aemeasurable).mp hind, (hlaw i).map_eq, (hlaw j).map_eq]
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_diagonal : IsClosed {p : ℝ × ℝ | p.1 = p.2}).measurableSet
    have hpre : (fun ω ↦ (X i ω, X j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {ω | X i ω = X j ω} := rfl
    rw [← hpre, ← Measure.map_apply_of_aemeasurable
      ((hlaw i).aemeasurable.prodMk (hlaw j).aemeasurable) hdiag, hmap,
      Measure.prod_apply hdiag]
    simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from fun x ↦ by
        ext y; simp [eq_comm],
      gaussianReal_singleton_zero (θ j) hσ, lintegral_zero]
  have hunion : P (⋃ (i : Fin n) (j : Fin n) (_ : i ≠ j), {ω | X i ω = X j ω}) = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦
      hpair_null i j hij
  filter_upwards [compl_mem_ae_iff.mpr hunion] with ω hω
  have hinj : Function.Injective (fun i ↦ X i ω) := fun i j heq ↦ by
    by_contra hij
    exact hω (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, heq⟩⟩⟩)
  exact (Tuple.monotone_sort (fun i ↦ X i ω)).strictMono_of_injective
    (hinj.comp (Tuple.sort (fun i ↦ X i ω)).injective)

private lemma sampleMin_comp_perm' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : sampleMin hn (x ∘ perm) = sampleMin hn x :=
  le_antisymm (Finset.le_inf' _ _ fun i _ ↦ by simpa using sampleMin_le hn (x ∘ perm) (perm.symm i))
    (Finset.le_inf' _ _ fun i _ ↦ sampleMin_le hn x (perm i))

private lemma sampleMax_comp_perm' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : sampleMax hn (x ∘ perm) = sampleMax hn x :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ le_sampleMax hn x (perm i))
    (Finset.sup'_le _ _ fun i _ ↦ by simpa using le_sampleMax hn (x ∘ perm) (perm.symm i))

private lemma classD0_comp_perm' {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : classD0 hn b (x ∘ perm) = classD0 hn b x := by
  ext d; simp only [mem_classD0_iff, sampleMin_comp_perm', sampleMax_comp_perm']

private lemma kdeEst_comp_perm' {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : kdeEst h (x ∘ perm) = kdeEst h x := by
  ext u; rw [kdeEst_eq_sum_phiSigma hh, kdeEst_eq_sum_phiSigma hh]
  congr 1; exact Fintype.sum_equiv perm _ (fun i ↦ phiSigma h (u - x i)) fun _ ↦ rfl

private lemma biasedRisk_comp_perm' {σ h : ℝ} (hh : 0 < h) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : biasedRisk σ h d (x ∘ perm) = biasedRisk σ h d x := by
  rw [biasedRisk_def, biasedRisk_def, kdeEst_comp_perm' hh x perm]
  congr 2; congr 1; exact Fintype.sum_equiv perm _ (fun i ↦ (x i - d (x i)) ^ 2) fun _ ↦ rfl

/-- Choice of a continuous-KDE minimizer on the `k`-th consecutive sorted order-statistic
interval `[y k, y (k + 1)]`, corresponding to the knot specification in Theorem
`\ref{thrm-pwc-implementation}`. -/
def pwcSortedKnot {n : ℕ} (h : ℝ) (x : Fin n → ℝ) (k : Fin (n - 1)) :
    {t : ℝ //
      t ∈ Set.Icc ((x ∘ Tuple.sort x) ⟨k.1, by omega⟩)
          ((x ∘ Tuple.sort x) ⟨k.1 + 1, by omega⟩) ∧
        IsMinOn (kdeEst h x)
          (Set.Icc ((x ∘ Tuple.sort x) ⟨k.1, by omega⟩)
            ((x ∘ Tuple.sort x) ⟨k.1 + 1, by omega⟩)) t} := by
  classical
  let y := x ∘ Tuple.sort x
  have hle : y ⟨k.1, by omega⟩ ≤ y ⟨k.1 + 1, by omega⟩ :=
    Tuple.monotone_sort x (Fin.mk_le_mk.mpr (Nat.le_succ k.1))
  have hne : (Set.Icc (y ⟨k.1, by omega⟩) (y ⟨k.1 + 1, by omega⟩)).Nonempty :=
    ⟨y ⟨k.1, by omega⟩, left_mem_Icc.mpr hle⟩
  have hex := isCompact_Icc.exists_isMinOn hne (continuous_kdeEst h x).continuousOn
  exact ⟨hex.choose, hex.choose_spec⟩

/-- Explicit PAVA-based biased-risk minimizer over `classD0` (`\eqref{eq-penaltyabsorption}`):
sorts the observations via `Tuple.sort x`, places knots at the minima of `kdeEst h x` between
consecutive order statistics, and applies `isotoneStandardPava` to `pavaAbsorbedTarget` when all
observations are distinct (falling back to `exists_isBiasedD0Minimizer` on tie sets of measure
zero). -/
def pavaBiasedD0Estimator (σ h : ℝ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) : ℝ → ℝ := by
  classical
  exact if Function.Injective x then
    let y := x ∘ Tuple.sort x
    let t : Fin (n - 1) → ℝ := fun k ↦ (pwcSortedKnot h x k).1
    pwcFromVec hn y t (isotoneStandardPava (fun _ ↦ (1 : ℝ)) (pavaAbsorbedTarget σ h y t))
  else (exists_isBiasedD0Minimizer σ hh hn hb x).choose

/-- `pavaBiasedD0Estimator` is an exact global `IsBiasedD0Minimizer` for every sample `x`. -/
theorem pavaBiasedD0Estimator_isBiasedD0Minimizer {σ h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) (x : Fin n → ℝ) :
    IsBiasedD0Minimizer σ h hn b x (pavaBiasedD0Estimator σ h hh hn hb x) := by
  classical
  dsimp only [pavaBiasedD0Estimator]
  split_ifs with hinj
  · let perm := Tuple.sort x
    let y := x ∘ perm
    have hy_strict : StrictMono y :=
      (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp perm.injective)
    let t : Fin (n - 1) → ℝ := fun k ↦ (pwcSortedKnot h x k).1
    have ht : ∀ k : Fin (n - 1),
        t k ∈ Set.Icc (y ⟨k.1, by omega⟩) (y ⟨k.1 + 1, by omega⟩) ∧
          IsMinOn (kdeEst h y) (Set.Icc (y ⟨k.1, by omega⟩) (y ⟨k.1 + 1, by omega⟩)) (t k) :=
      fun k ↦ by
        refine ⟨(pwcSortedKnot h x k).2.1, ?_⟩
        simpa [y, perm, kdeEst_comp_perm' hh x perm] using (pwcSortedKnot h x k).2.2
    have hmin_y := pwcFromVec_isotoneStandardPava_isBiasedD0Minimizer (σ := σ) (b := b)
      hh hb hn hy_strict ht
    refine ⟨(classD0_comp_perm' hn b x perm) ▸ hmin_y.1, fun d hd ↦ ?_⟩
    rw [← biasedRisk_comp_perm' hh _ x perm, ← biasedRisk_comp_perm' hh d x perm]
    exact hmin_y.2 d ((classD0_comp_perm' hn b x perm).symm ▸ hd)
  · exact (exists_isBiasedD0Minimizer σ hh hn hb x).choose_spec

/-- On an independent Gaussian sequence with $\sigma > 0$, `pavaBiasedD0Estimator` almost surely
coincides with the explicit sorted PAVA estimator `pwcFromVec` of `\eqref{eq-penaltyabsorption}`
and achieves the $n^{-1/3}(C_n + \sqrt{\log n})^2$ regret rate of Theorem `\ref{thrm-pwc-rate}`. -/
theorem pwc_pava_excess_risk_isBigO {σ : ℝ} (hσ : 0 < σ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ) (hθ : ∀ n i, |θ n i| ≤ C n)
    (X : ∀ n, Fin n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq σ)) (P n))
    (h : ℕ → ℝ) (hh_pos : ∀ n, 0 < h n)
    (hh_theta : h =Θ[atTop] (fun n : ℕ ↦ σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))) :
    let d_pava : ∀ n, Ω n → ℝ → ℝ := fun n ω ↦
      if hn : 0 < n then
        pavaBiasedD0Estimator σ (h n) (hh_pos n) hn
          (Real.sqrt_nonneg ((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X n i ω)
      else fun _ ↦ 0
    (∀ (n : ℕ) (hn : 0 < n), ∀ᵐ ω ∂(P n),
      let x := fun i ↦ X n i ω
      let y := x ∘ Tuple.sort x
      let t := fun k ↦ (pwcSortedKnot (h n) x k).1
      d_pava n ω = pwcFromVec hn y t
        (isotoneStandardPava (fun _ ↦ (1 : ℝ)) (pavaAbsorbedTarget σ (h n) y t))) ∧
    ((fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (d_pava n) -
        seqRiskFixed (P n) (θ n) (X n) (oracleEst σ (θ n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2)) := by
  classical
  intro d_pava
  refine ⟨fun n hn ↦ ?_, pwc_d0_excess_risk_isBigO hσ Ω P θ C hθ X hindep hlaw h
    (Eventually.of_forall hh_pos) hh_theta d_pava fun n hn ω ↦ ?_⟩
  · filter_upwards [ae_strictMono_sort_gaussian hσ (θ n) (hindep n) (hlaw n)] with ω hsm
    have hinj : Function.Injective (fun i ↦ X n i ω) := by
      have hc := (hsm.injective).comp (Tuple.sort (fun i ↦ X n i ω)).symm.injective
      simpa [Function.comp_def] using hc
    dsimp only [d_pava]
    simp only [hn, ↓reduceDIte]
    dsimp only [pavaBiasedD0Estimator]
    simp only [hinj, ↓reduceIte]
  · dsimp only [d_pava]
    simp only [hn, ↓reduceDIte]
    exact pavaBiasedD0Estimator_isBiasedD0Minimizer (hh_pos n) hn
      (Real.sqrt_nonneg ((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X n i ω)

/-- Concrete non-degenerate intended-domain joint non-vacuity witness for Theorem
`\ref{thrm-pwc-rate}` using `pavaBiasedD0Estimator`, non-constant means
$\theta_n(i) = (-1)^i$, $\sigma = 1$, and $h_n = n^{-1/6}$. -/
theorem exists_pwc_d0_rate_joint_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ)
      (X : ∀ n, Fin n → Ω n → ℝ) (h : ℕ → ℝ) (dhat : ∀ n, Ω n → ℝ → ℝ),
      (∀ n i, |θ n i| ≤ C n) ∧
      (∀ n, iIndepFun (X n) (P n)) ∧
      (∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq 1)) (P n)) ∧
      (∀ n, 0 < h n) ∧
      (h =Θ[atTop] (fun n : ℕ ↦ (1 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)))) ∧
      (∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
        IsBiasedD0Minimizer 1 (h n) hn (√((8 / 3 : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ)))
          (fun i ↦ X n i ω) (dhat n ω)) ∧
      (∃ i j : Fin 3, θ 3 i ≠ θ 3 j) ∧
      ((fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
          seqRiskFixed (P n) (θ n) (X n) (oracleEst 1 (θ n))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
  let Ω : ℕ → Type := fun n ↦ Fin n → ℝ
  let θ : ∀ n, Fin n → ℝ := fun _ i ↦ if i.1 % 2 = 0 then (1 : ℝ) else -1
  let C : ℕ → ℝ := fun _ ↦ 1
  let P : ∀ n, Measure (Ω n) := fun n ↦ Measure.pi fun i ↦ gaussianReal (θ n i) (sigmaSq 1)
  have hprob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ Measure.pi.instIsProbabilityMeasure _
  let X : ∀ n, Fin n → Ω n → ℝ := fun _ i ω ↦ ω i
  let h : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (n : ℝ) ^ (-(1 / 6 : ℝ))
  have hθ : ∀ n i, |θ n i| ≤ C n := fun n i ↦ by dsimp [θ, C]; split_ifs <;> norm_num
  have hindep : ∀ n, iIndepFun (X n) (P n) := fun n ↦ iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq 1)) (P n) := fun n i ↦
    (measurePreserving_eval (fun j ↦ gaussianReal (θ n j) (sigmaSq 1)) i).hasLaw
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n ↦ by
    dsimp [h]; split_ifs with hn0
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _
  have hh_theta : h =Θ[atTop] (fun n : ℕ ↦ (1 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) := by
    refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 1 ?_⟩ <;>
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      simp [h, show n ≠ 0 by omega]
  let dhat : ∀ n, Ω n → ℝ → ℝ := fun n ω ↦
    if hn : 0 < n then
      pavaBiasedD0Estimator 1 (h n) (hh_pos n) hn
        (Real.sqrt_nonneg ((8 / 3 : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ))) (fun i ↦ X n i ω)
    else fun _ ↦ 0
  have hd_erm : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      IsBiasedD0Minimizer 1 (h n) hn (√((8 / 3 : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ)))
        (fun i ↦ X n i ω) (dhat n ω) := fun n hn ω ↦ by
    dsimp only [dhat]; simp only [hn, ↓reduceDIte]
    exact pavaBiasedD0Estimator_isBiasedD0Minimizer (hh_pos n) hn
      (Real.sqrt_nonneg ((8 / 3 : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ))) (fun i ↦ X n i ω)
  exact ⟨Ω, inferInstance, P, hprob, θ, C, X, h, dhat, hθ, hindep, hlaw, hh_pos, hh_theta,
    hd_erm, ⟨0, 1, by norm_num [θ]⟩,
    pwc_d0_excess_risk_isBigO zero_lt_one Ω P θ C hθ X hindep hlaw h
      (Eventually.of_forall hh_pos) hh_theta dhat hd_erm⟩

/-- Concrete non-degenerate intended-domain joint non-vacuity witness for Corollary
`\ref{corollary-pwc-rate}` over `classC0`. -/
theorem exists_pwc_c0_rate_joint_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ)
      (X : ∀ n, Fin n → Ω n → ℝ) (h : ℕ → ℝ) (dhat : ∀ n, Ω n → ℝ → ℝ),
      (∀ n i, |θ n i| ≤ C n) ∧
      (∀ n, iIndepFun (X n) (P n)) ∧
      (∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq 1)) (P n)) ∧
      (∀ n, 0 < h n) ∧
      (h =Θ[atTop] (fun n : ℕ ↦ (1 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)))) ∧
      (∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
        IsBiasedC0Minimizer 1 (h n) hn (√((8 / 3 : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ)))
          (fun i ↦ X n i ω) (dhat n ω)) ∧
      (∃ i j : Fin 3, θ 3 i ≠ θ 3 j) ∧
      ((fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
          seqRiskFixed (P n) (θ n) (X n) (oracleEst 1 (θ n))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
  classical
  let Ω : ℕ → Type := fun n ↦ Fin n → ℝ
  let θ : ∀ n, Fin n → ℝ := fun _ i ↦ if i.1 % 2 = 0 then (1 : ℝ) else -1
  let C : ℕ → ℝ := fun _ ↦ 1
  let P : ∀ n, Measure (Ω n) := fun n ↦ Measure.pi fun i ↦ gaussianReal (θ n i) (sigmaSq 1)
  have hprob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ Measure.pi.instIsProbabilityMeasure _
  let X : ∀ n, Fin n → Ω n → ℝ := fun _ i ω ↦ ω i
  let h : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (n : ℝ) ^ (-(1 / 6 : ℝ))
  have hθ : ∀ n i, |θ n i| ≤ C n := fun n i ↦ by dsimp [θ, C]; split_ifs <;> norm_num
  have hindep : ∀ n, iIndepFun (X n) (P n) := fun n ↦ iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq 1)) (P n) := fun n i ↦
    (measurePreserving_eval (fun j ↦ gaussianReal (θ n j) (sigmaSq 1)) i).hasLaw
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n ↦ by
    dsimp [h]; split_ifs with hn0
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _
  have hh_theta : h =Θ[atTop] (fun n : ℕ ↦ (1 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) := by
    refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 1 ?_⟩ <;>
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      simp [h, show n ≠ 0 by omega]
  let dhat : ∀ n, Ω n → ℝ → ℝ := fun n ω ↦
    if hn : 0 < n then
      (exists_isBiasedC0Minimizer 1 (hh_pos n) hn
        (Real.sqrt_nonneg ((8 / 3 : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ)))
        (fun i ↦ X n i ω)).choose
    else fun _ ↦ 0
  have hd_erm : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      IsBiasedC0Minimizer 1 (h n) hn (√((8 / 3 : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ)))
        (fun i ↦ X n i ω) (dhat n ω) := fun n hn ω ↦ by
    dsimp only [dhat]; simp only [hn, ↓reduceDIte]
    exact (exists_isBiasedC0Minimizer 1 (hh_pos n) hn
      (Real.sqrt_nonneg ((8 / 3 : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ)))
      (fun i ↦ X n i ω)).choose_spec
  exact ⟨Ω, inferInstance, P, hprob, θ, C, X, h, dhat, hθ, hindep, hlaw, hh_pos, hh_theta,
    hd_erm, ⟨0, 1, by norm_num [θ]⟩,
    pwc_c0_excess_risk_isBigO zero_lt_one Ω P θ C hθ X hindep hlaw h
      (Eventually.of_forall hh_pos) hh_theta dhat hd_erm⟩

end PavaWitnessAndNonVacuity

end Papers.arxiv_2205_00336
