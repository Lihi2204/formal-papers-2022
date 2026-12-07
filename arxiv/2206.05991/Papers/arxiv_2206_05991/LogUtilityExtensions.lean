module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiguan Chen, Yulin Song, Zengwu Wang,
   Zengting Yuan, "The G-Martingale Approach for G-Utility Maximization", arXiv:2206.05991v1,
   https://arxiv.org/abs/2206.05991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05991.LogUtilityOptimal

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

/-!
# Economic Comparative Statics and Corollary 4.3 Generalizations

This module formalizes the economic comparative statics following Theorem 4.2 and the two
extensions in Corollary 4.3 of Chen–Song–Wang–Yuan (`arXiv:2206.05991`): time-varying
predictable market coefficients `(\mu_t, c_t, \sigma_t)` and dividend payouts at dates
`t_0, \dots, t_N` (both as bounded regularized impulse densities and as discrete point-mass
payouts, together with the point-mass Dirac obstruction explaining the dividend-date exposure
guard).

## Main declarations

* `Papers.«arxiv-2206.05991».optimalLogStrategy_mono_conjVariance`,
  `Papers.«arxiv-2206.05991».optimalLogStrategy_mono_c`,
  `Papers.«arxiv-2206.05991».optimalLogStrategy_anti_sigma`: monotonicity of `\pi_t^*` in
  `\rho_t` and `c`, and strict antitonicity in `\sigma`.
* `Papers.«arxiv-2206.05991».timeVaryingDiscountedWealth`,
  `Papers.«arxiv-2206.05991».timeVaryingOptimalLogStrategy`,
  `Papers.«arxiv-2206.05991».isAdmissibleStrategy_timeVaryingOptimalLogStrategy`,
  `Papers.«arxiv-2206.05991».isScenarioIntegrableBdd_log_timeVaryingDiscountedWealth`,
  `Papers.«arxiv-2206.05991».timeVaryingOptimalLogStrategy_is_optimal`: Corollary 4.3 (1).
* `Papers.«arxiv-2206.05991».dividendAdjustedDrift`,
  `Papers.«arxiv-2206.05991».dividendImpulseOptimalLogStrategy`,
  `Papers.«arxiv-2206.05991».isAdmissibleStrategy_dividendImpulseOptimalLogStrategy`,
  `Papers.«arxiv-2206.05991».dividendImpulseOptimalLogStrategy_is_optimal`: Corollary 4.3 (2) for
  bounded strongly predictable dividend impulse densities `\delta_i(t)` with no competitor
  restriction.
* `Papers.«arxiv-2206.05991».dividendDiscountedWealth`,
  `Papers.«arxiv-2206.05991».isScenarioIntegrableBdd_log_dividendDiscountedWealth`,
  `Papers.«arxiv-2206.05991».dividendOptimalLogStrategy_is_optimal`,
  `Papers.«arxiv-2206.05991».dividendDiscountedWealth_unbounded_of_nonzero_dividend`,
  `Papers.«arxiv-2206.05991».dividendDiscountedWealth_unbounded_of_injective_nonzero`:
  discrete-payout Corollary 4.3 (2) under the dividend-date exposure guard, and the Dirac
  point-mass obstruction showing why an unguarded discrete payout admits unbounded log-utility.
* `Papers.«arxiv-2206.05991».logUtility_hypotheses_nonvacuous`: joint non-vacuity witness
  instantiating Lemma 4.1, eq. (4.2), Theorem 4.2, and Corollary 4.3 on Wiener space.

## Source correspondence

* `main.tex`: Section 4 (economic discussion after Theorem 4.2
  and Corollary 4.3, lines 605–611).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_05991

/-! ### 1. Economic comparative statics and Corollary 4.3 generalizations -/

section ComparativeStaticsAndCorollaries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ x⁻¹ * (y - x) := by
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  have h1 : x * (Real.log y - Real.log x) ≤ y - x := by
    calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := hmul
      _ = y - x := by field_simp [hx.ne']
  calc Real.log y - Real.log x = x⁻¹ * (x * (Real.log y - Real.log x)) := by field_simp [hx.ne']
    _ ≤ x⁻¹ * (y - x) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hx.le)

/-- **Comparative statics in `\rho_t`** (Section 4, post-Theorem 4.2): when `\mu \ge r`,
`\pi_t^*` is monotone increasing in `\rho_t = \gamma_t^{-2}` (hence increasing in `\underline{\rho}`
and `\overline{\rho}`). -/
theorem optimalLogStrategy_mono_conjVariance {μ r σ c : ℝ} (hμr : r ≤ μ)
    {γ₁ γ₂ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hρ : conjVarianceProcess γ₁ t ω ≤ conjVarianceProcess γ₂ t ω) :
    optimalLogStrategy μ r σ c γ₁ t ω ≤ optimalLogStrategy μ r σ c γ₂ t ω := by
  simp only [optimalLogStrategy_apply]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
  exact add_le_add_left (mul_le_mul_of_nonneg_left hρ (sub_nonneg.mpr hμr)) c

/-- **Comparative statics in `c`**: `\pi_t^*` is monotone increasing in the quadratic-variation
drift parameter `c`. -/
theorem optimalLogStrategy_mono_c (μ r σ : ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    optimalLogStrategy μ r σ c₁ γ t ω ≤ optimalLogStrategy μ r σ c₂ γ t ω := by
  simp only [optimalLogStrategy_apply]
  exact div_le_div_of_nonneg_right (add_le_add_right hc _) (sq_nonneg σ)

/-- **Comparative statics in `\sigma`**: when `\mu \ge r` and `c > 0`, `\pi_t^*` is strictly
decreasing in the stock volatility `\sigma > 0`. -/
theorem optimalLogStrategy_anti_sigma {μ r c : ℝ} (hμr : r ≤ μ) (hc : 0 < c)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    optimalLogStrategy μ r σ₂ c γ t ω < optimalLogStrategy μ r σ₁ c γ t ω := by
  simp only [optimalLogStrategy_apply]
  have hρ : 0 ≤ conjVarianceProcess γ t ω := by
    rw [conjVarianceProcess_apply]
    exact inv_nonneg.mpr (sq_nonneg _)
  have hnum : 0 < (μ - r) * conjVarianceProcess γ t ω + c := by
    have : 0 ≤ (μ - r) * conjVarianceProcess γ t ω := mul_nonneg (sub_nonneg.mpr hμr) hρ
    linarith
  have hsq : σ₁ ^ 2 < σ₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hσ₁, abs_of_pos (lt_trans hσ₁ hσ₁₂)]; exact hσ₁₂)
  exact div_lt_div_of_pos_left hnum (sq_pos_of_pos hσ₁) hsq

/-- Discounted wealth process with time-varying market coefficients `(\mu_t, \sigma_t, c_t)`
(Corollary 4.3 (1) of `arXiv:2206.05991`). -/
def timeVaryingDiscountedWealth (hW : IsFilteredPreBrownianReal ℱ W P)
    (r : ℝ) (μ c σ : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ * Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ s ω - r) ∂nnvolume) +
    hW.localItoIntegral (fun s ω' ↦ π γ s ω' * σ s ω' * γ s ω') t ω +
    ∫ s in Set.Ioc 0 t,
      (π γ s ω * c s ω - (1 / 2) * (π γ s ω) ^ 2 * (σ s ω) ^ 2) * (γ s ω) ^ 2 ∂nnvolume)

/-- Pointwise evaluation of `timeVaryingDiscountedWealth`. -/
theorem timeVaryingDiscountedWealth_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (r : ℝ) (μ c σ : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    timeVaryingDiscountedWealth hW r μ c σ x₀ π γ t ω =
      x₀ * Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ s ω - r) ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ π γ s ω' * σ s ω' * γ s ω') t ω +
        ∫ s in Set.Ioc 0 t,
          (π γ s ω * c s ω - (1 / 2) * (π γ s ω) ^ 2 * (σ s ω) ^ 2) *
            (γ s ω) ^ 2 ∂nnvolume) := by rfl

/-- **Time-varying optimal log-utility strategy** (Corollary 4.3 (1) of `arXiv:2206.05991`):
`\pi_t^* = \frac{(\mu_t - r)\rho_t + c_t}{\sigma_t^2}`. -/
def timeVaryingOptimalLogStrategy (r : ℝ) (μ c σ : ℝ≥0 → Ω → ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((μ t ω - r) * conjVarianceProcess γ t ω + c t ω) / (σ t ω) ^ 2

/-- Pointwise evaluation of `timeVaryingOptimalLogStrategy`. -/
theorem timeVaryingOptimalLogStrategy_apply (r : ℝ) (μ c σ : ℝ≥0 → Ω → ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    timeVaryingOptimalLogStrategy r μ c σ γ t ω =
      ((μ t ω - r) * conjVarianceProcess γ t ω + c t ω) / (σ t ω) ^ 2 := by rfl

private lemma isAdmissibleStrategy_timeVaryingOptimalLogStrategy_abs [IsFiniteMeasure P]
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r : ℝ) {μ c σ : ℝ≥0 → Ω → ℝ}
    (hμ_pred : IsStronglyPredictable ℱ μ) (hc_pred : IsStronglyPredictable ℱ c)
    (hσ_pred : IsStronglyPredictable ℱ σ)
    {Mμ Mc ε : ℝ} (hε : 0 < ε)
    (hμ_bdd : ∀ t ω, |μ t ω| ≤ Mμ) (hc_bdd : ∀ t ω, |c t ω| ≤ Mc)
    (hσ_lo : ∀ t ω, ε ≤ |σ t ω|) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T
      (timeVaryingOptimalLogStrategy r μ c σ) := by
  let B : ℝ := max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹|
  refine isAdmissibleStrategy_of_bdd T (K := ((max Mμ 0 + |r|) * B + max Mc 0) / ε ^ 2)
    (fun γ hγ ↦ ?_) (fun γ hγ t ω ↦ ?_)
  · rw [mem_volatilityScenarioSet_iff] at hγ
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hμ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ μ p.1 p.2) := hμ_pred
    have hc' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ c p.1 p.2) := hc_pred
    have hσ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2) := hσ_pred
    have hρ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ conjVarianceProcess γ p.1 p.2) :=
      isStronglyPredictable_conjVarianceProcess hγ.isStronglyPredictable
    exact (((hμ'.sub stronglyMeasurable_const).mul hρ').add hc').div (hσ'.pow 2)
  · rw [mem_volatilityScenarioSet_iff] at hγ
    obtain ⟨hlo, hhi⟩ := conjVarianceProcess_mem_Icc hσ0 hγ t ω
    have hρb : |conjVarianceProcess γ t ω| ≤ B :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
        hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hσ_sq : ε ^ 2 ≤ (σ t ω) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hε]; exact hσ_lo t ω)
    rw [timeVaryingOptimalLogStrategy, abs_div, abs_sq]
    refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos hε) hσ_sq
    calc |(μ t ω - r) * conjVarianceProcess γ t ω + c t ω|
        ≤ |(μ t ω - r) * conjVarianceProcess γ t ω| + |c t ω| := abs_add_le _ _
      _ = |μ t ω - r| * |conjVarianceProcess γ t ω| + |c t ω| := by rw [abs_mul]
      _ ≤ (max Mμ 0 + |r|) * B + max Mc 0 := by
          refine add_le_add ?_ ((hc_bdd t ω).trans (le_max_left _ _))
          refine mul_le_mul ?_ hρb (abs_nonneg _) (by positivity)
          calc |μ t ω - r| ≤ |μ t ω| + |r| := abs_sub _ _
            _ ≤ max Mμ 0 + |r| :=
                add_le_add ((hμ_bdd t ω).trans (le_max_left _ _)) le_rfl

/-- Admissibility of `timeVaryingOptimalLogStrategy` when `\mu, c, \sigma` are uniformly bounded
and strongly predictable with `\sigma_t \ge \varepsilon > 0`. -/
theorem isAdmissibleStrategy_timeVaryingOptimalLogStrategy [IsFiniteMeasure P]
    {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    (r : ℝ) {μ c σ : ℝ≥0 → Ω → ℝ}
    (hμ_pred : IsStronglyPredictable ℱ μ) (hc_pred : IsStronglyPredictable ℱ c)
    (hσ_pred : IsStronglyPredictable ℱ σ)
    {Mμ Mc ε : ℝ} (hε : 0 < ε)
    (hμ_bdd : ∀ t ω, |μ t ω| ≤ Mμ) (hc_bdd : ∀ t ω, |c t ω| ≤ Mc)
    (hσ_lo : ∀ t ω, ε ≤ σ t ω) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T
      (timeVaryingOptimalLogStrategy r μ c σ) :=
  isAdmissibleStrategy_timeVaryingOptimalLogStrategy_abs hσ0 r hμ_pred hc_pred hσ_pred hε
    hμ_bdd hc_bdd (fun t ω ↦ (hσ_lo t ω).trans (le_abs_self _)) T

private lemma volatilityScenarioSet_bdd (σMin σMax : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M := by
  refine ⟨max |σMin| |σMax|, le_trans (abs_nonneg _) (le_max_left _ _), fun γ hγ ↦ ?_⟩
  rw [mem_volatilityScenarioSet_iff] at hγ
  refine ⟨hγ.isStronglyPredictable, fun t ω ↦ ?_⟩
  exact abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc t ω).1),
      (hγ.mem_Icc t ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma integral_log_timeVaryingDiscountedWealth_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {M : ℝ}
    (hΓ : ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r : ℝ) {μ c σ : ℝ≥0 → Ω → ℝ}
    (hμ_pred : IsStronglyPredictable ℱ μ) (hc_pred : IsStronglyPredictable ℱ c)
    (hσ_pred : IsStronglyPredictable ℱ σ)
    {Mμ Mc Mσ : ℝ}
    (hμ_bdd : ∀ t ω, |μ t ω| ≤ Mμ) (hc_bdd : ∀ t ω, |c t ω| ≤ Mc)
    (hσ_bdd : ∀ t ω, |σ t ω| ≤ Mσ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {γ : ℝ≥0 → Ω → ℝ} (hγΓ : γ ∈ Γ) (T : ℝ≥0)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ P Γ T π) :
    let b : ℝ≥0 → Ω → ℝ := fun s ω ↦
      π γ s ω * (μ s ω - r) +
        (π γ s ω * c s ω - (1 / 2) * (π γ s ω) ^ 2 * (σ s ω) ^ 2) * (γ s ω) ^ 2
    Integrable (fun ω ↦ Real.log (timeVaryingDiscountedWealth hW r μ c σ x₀ π γ T ω)) P ∧
      Integrable (Function.uncurry b) ((timeMeasure T).prod P) ∧
      ∫ ω, Real.log (timeVaryingDiscountedWealth hW r μ c σ x₀ π γ T ω) ∂P =
        Real.log x₀ + ∫ p, b p.1 p.2 ∂((timeMeasure T).prod P) := by
  let Mμ' : ℝ := max Mμ 0
  let Mc' : ℝ := max Mc 0
  let Mσ' : ℝ := max Mσ 0
  let b : ℝ≥0 → Ω → ℝ := fun s ω ↦
    π γ s ω * (μ s ω - r) +
      (π γ s ω * c s ω - (1 / 2) * (π γ s ω) ^ 2 * (σ s ω) ^ 2) * (γ s ω) ^ 2
  have hmem : MemLp (Function.uncurry (π γ)) 2 ((timeMeasure T).prod P) := by
    have h := ((isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ).memLp T
    rwa [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h
  have hint_pi : Integrable (Function.uncurry (π γ)) ((timeMeasure T).prod P) :=
    hmem.integrable one_le_two
  have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (π γ p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
    hmem.integrable_sq
  have hsm_b : StronglyMeasurable (Function.uncurry b) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hπ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ π γ p.1 p.2) :=
      ((isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ).isStronglyPredictable
    have hμ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ μ p.1 p.2) := hμ_pred
    have hc' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ c p.1 p.2) := hc_pred
    have hσ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2) := hσ_pred
    have hγ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) := (hΓ γ hγΓ).1
    have hp : StronglyMeasurable[ℱ.predictable] (Function.uncurry b) :=
      (hπ'.mul (hμ'.sub stronglyMeasurable_const)).add
        (((hπ'.mul hc').sub
          ((stronglyMeasurable_const.mul (hπ'.pow 2)).mul (hσ'.pow 2))).mul (hγ'.pow 2))
    exact hp.mono ℱ.predictable_le_prod
  have hb_int_prod : Integrable (Function.uncurry b) ((timeMeasure T).prod P) := by
    refine Integrable.mono'
      ((hint_pi.norm.const_mul ((Mμ' + |r|) + Mc' * M ^ 2)).add
        (hint_sq.norm.const_mul ((1 / 2) * Mσ' ^ 2 * M ^ 2)))
      hsm_b.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hγp : (γ p.1 p.2) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (γ p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγΓ).2 p.1 p.2) 2
    have hσp : (σ p.1 p.2) ^ 2 ≤ Mσ' ^ 2 := by
      rw [← sq_abs (σ p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hσ_bdd p.1 p.2).trans (le_max_left _ _)) 2
    have hμp : |μ p.1 p.2 - r| ≤ Mμ' + |r| :=
      (abs_sub _ _).trans (add_le_add ((hμ_bdd p.1 p.2).trans (le_max_left _ _)) le_rfl)
    have hcp : |c p.1 p.2| ≤ Mc' := (hc_bdd p.1 p.2).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
    dsimp only [b, Function.uncurry]
    have h1 : |π γ p.1 p.2 * (μ p.1 p.2 - r)| ≤ (Mμ' + |r|) * |π γ p.1 p.2| := by
      rw [abs_mul, mul_comm (Mμ' + |r|)]
      exact mul_le_mul_of_nonneg_left hμp (abs_nonneg _)
    have h2 : |(π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
          (γ p.1 p.2) ^ 2| ≤
        Mc' * M ^ 2 * |π γ p.1 p.2| + (1 / 2) * Mσ' ^ 2 * M ^ 2 * (π γ p.1 p.2) ^ 2 := by
      rw [abs_mul, abs_sq]
      refine (mul_le_mul (abs_sub (π γ p.1 p.2 * c p.1 p.2)
        ((1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2)) hγp (sq_nonneg _)
        (by positivity)).trans ?_
      simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hterm1 : |π γ p.1 p.2| * |c p.1 p.2| ≤ Mc' * |π γ p.1 p.2| := by
        rw [mul_comm Mc']
        exact mul_le_mul_of_nonneg_left hcp (abs_nonneg _)
      have hterm2 : (1 / 2 : ℝ) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2 ≤
          (1 / 2) * (π γ p.1 p.2) ^ 2 * Mσ' ^ 2 :=
        mul_le_mul_of_nonneg_left hσp (by positivity)
      calc (|π γ p.1 p.2| * |c p.1 p.2| + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) * M ^ 2
          ≤ (Mc' * |π γ p.1 p.2| + (1 / 2) * (π γ p.1 p.2) ^ 2 * Mσ' ^ 2) * M ^ 2 :=
            mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (sq_nonneg M)
        _ = Mc' * M ^ 2 * |π γ p.1 p.2| + (1 / 2) * Mσ' ^ 2 * M ^ 2 * (π γ p.1 p.2) ^ 2 := by
            ring
    calc |π γ p.1 p.2 * (μ p.1 p.2 - r) +
            (π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
              (γ p.1 p.2) ^ 2|
        ≤ |π γ p.1 p.2 * (μ p.1 p.2 - r)| +
            |(π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
              (γ p.1 p.2) ^ 2| := abs_add_le _ _
      _ ≤ (Mμ' + |r|) * |π γ p.1 p.2| +
            (Mc' * M ^ 2 * |π γ p.1 p.2| + (1 / 2) * Mσ' ^ 2 * M ^ 2 * (π γ p.1 p.2) ^ 2) :=
          add_le_add h1 h2
      _ = ((Mμ' + |r|) + Mc' * M ^ 2) * |π γ p.1 p.2| +
            (1 / 2) * Mσ' ^ 2 * M ^ 2 * (π γ p.1 p.2) ^ 2 := by ring
  let D : Ω → ℝ := fun ω ↦ Real.log x₀ + ∫ s in Set.Ioc 0 T, b s ω ∂nnvolume
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ s ω * γ s ω
  have hlog_ae :
      (fun ω ↦ Real.log (timeVaryingDiscountedWealth hW r μ c σ x₀ π γ T ω)) =ᵐ[P]
        fun ω ↦ D ω + hW.localItoIntegral H T ω := by
    filter_upwards [((isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ).locallyBrownianIntegrable.ae_memLp]
      with ω hmem_ω
    have hmem_T : MemLp (fun s ↦ π γ s ω) 2 (nnvolume.restrict (Set.Ioc 0 T)) := by
      have h := hmem_ω T
      rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at h
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) := ⟨by simp⟩
    have hint_p : IntegrableOn (fun s ↦ π γ s ω) (Set.Ioc 0 T) nnvolume :=
      hmem_T.integrable one_le_two
    have hint_psq : IntegrableOn (fun s ↦ (π γ s ω) ^ 2) (Set.Ioc 0 T) nnvolume :=
      hmem_T.integrable_sq
    have hsm_μ : StronglyMeasurable (fun s ↦ μ s ω) :=
      ((hμ_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have hsm_c : StronglyMeasurable (fun s ↦ c s ω) :=
      ((hc_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have hsm_σ : StronglyMeasurable (fun s ↦ σ s ω) :=
      ((hσ_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have hsm_γ : StronglyMeasurable (fun s ↦ γ s ω) :=
      (((hΓ γ hγΓ).1.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have h1 : IntegrableOn (fun s ↦ π γ s ω * (μ s ω - r)) (Set.Ioc 0 T) nnvolume := by
      refine Integrable.mono' (hint_p.norm.const_mul (Mμ' + |r|))
        (hint_p.aestronglyMeasurable.mul
          (hsm_μ.aestronglyMeasurable.sub aestronglyMeasurable_const)) (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (Mμ' + |r|)]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add ((hμ_bdd s ω).trans (le_max_left _ _)) le_rfl))
        (abs_nonneg _)
    have h2 : IntegrableOn
        (fun s ↦ (π γ s ω * c s ω - (1 / 2) * (π γ s ω) ^ 2 * (σ s ω) ^ 2) * (γ s ω) ^ 2)
        (Set.Ioc 0 T) nnvolume := by
      refine Integrable.mono'
        ((hint_p.norm.const_mul (Mc' * M ^ 2)).add
          (hint_psq.norm.const_mul ((1 / 2) * Mσ' ^ 2 * M ^ 2)))
        ((((hint_p.aestronglyMeasurable.mul hsm_c.aestronglyMeasurable).sub
          ((hint_psq.aestronglyMeasurable.const_mul (1 / 2)).mul
            (hsm_σ.aestronglyMeasurable.pow 2))).mul
          (hsm_γ.aestronglyMeasurable.pow 2))) (.of_forall fun s ↦ ?_)
      have hγs : (γ s ω) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (γ s ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγΓ).2 s ω) 2
      have hσs : (σ s ω) ^ 2 ≤ Mσ' ^ 2 := by
        rw [← sq_abs (σ s ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hσ_bdd s ω).trans (le_max_left _ _)) 2
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_pow, sq_abs]
      refine (mul_le_mul (abs_sub (π γ s ω * c s ω)
        ((1 / 2) * (π γ s ω) ^ 2 * (σ s ω) ^ 2)) hγs (sq_nonneg _) (by positivity)).trans ?_
      simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have ht1 : |π γ s ω| * |c s ω| ≤ Mc' * |π γ s ω| := by
        rw [mul_comm Mc']
        exact mul_le_mul_of_nonneg_left ((hc_bdd s ω).trans (le_max_left _ _)) (abs_nonneg _)
      have ht2 : (1 / 2 : ℝ) * (π γ s ω) ^ 2 * (σ s ω) ^ 2 ≤ (1 / 2) * (π γ s ω) ^ 2 * Mσ' ^ 2 :=
        mul_le_mul_of_nonneg_left hσs (by positivity)
      calc (|π γ s ω| * |c s ω| + (1 / 2) * (π γ s ω) ^ 2 * (σ s ω) ^ 2) * M ^ 2
          ≤ (Mc' * |π γ s ω| + (1 / 2) * (π γ s ω) ^ 2 * Mσ' ^ 2) * M ^ 2 :=
            mul_le_mul_of_nonneg_right (add_le_add ht1 ht2) (sq_nonneg M)
        _ = Mc' * M ^ 2 * |π γ s ω| + (1 / 2) * Mσ' ^ 2 * M ^ 2 * (π γ s ω) ^ 2 := by ring
    rw [timeVaryingDiscountedWealth, Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [D, H]
    have hsplit : (fun s ↦ b s ω) = fun s ↦
        π γ s ω * (μ s ω - r) +
          (π γ s ω * c s ω - (1 / 2) * (π γ s ω) ^ 2 * (σ s ω) ^ 2) * (γ s ω) ^ 2 := rfl
    rw [hsplit, integral_add h1 h2]
    ring
  have hD_int : Integrable D P := by
    have hfub : Integrable (fun ω ↦ ∫ s, b s ω ∂(timeMeasure T)) P :=
      hb_int_prod.integral_prod_right
    rw [timeMeasure_def, ← nnvolume_def] at hfub
    exact (integrable_const (Real.log x₀)).add hfub
  have hH_bi : BrownianIntegrable ℱ P H := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * σ s ω) :=
      ((isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ).mul_of_bound hσ_pred Mσ' fun s ω ↦ by
        rw [Real.norm_eq_abs]; exact (hσ_bdd s ω).trans (le_max_left _ _)
    exact h1.mul_of_bound (hΓ γ hγΓ).1 M fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact (hΓ γ hγΓ).2 s ω
  have hind := (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval T
  have hI_int : Integrable (hW.localItoIntegral H T) P :=
    ((hW.memLp_itoIntegral hc hH_bi T).integrable one_le_two).congr hind.symm
  have hI_zero : ∫ ω, hW.localItoIntegral H T ω ∂P = 0 := by
    rw [integral_congr_ae hind, hW.integral_itoIntegral_eq_zero hc hH_bi T]
  have hfub_eq : ∫ ω, (∫ s in Set.Ioc 0 T, b s ω ∂nnvolume) ∂P =
      ∫ p, b p.1 p.2 ∂((timeMeasure T).prod P) := by
    have h := (integral_prod_symm (fun p : ℝ≥0 × Ω ↦ b p.1 p.2) hb_int_prod).symm
    conv_lhs at h => rw [timeMeasure_def, ← nnvolume_def]
    exact h
  have hfub_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, b s ω ∂nnvolume) P := by
    have hfub := hb_int_prod.integral_prod_right
    rwa [timeMeasure_def, ← nnvolume_def] at hfub
  refine ⟨(hD_int.add hI_int).congr hlog_ae.symm, hb_int_prod, ?_⟩
  rw [integral_congr_ae hlog_ae, integral_add hD_int hI_int, hI_zero, add_zero]
  rw [show D = fun ω ↦ Real.log x₀ + ∫ s in Set.Ioc 0 T, b s ω ∂nnvolume from rfl,
    integral_add (integrable_const _) hfub_int, integral_const, probReal_univ, one_smul, hfub_eq]

/-- Log discounted wealth with time-varying coefficients satisfies `IsScenarioIntegrableBdd` for
every admissible strategy `\pi \in M_{\tilde{G}}^2(\Omega_T)` whenever `\mu, c, \sigma` and the
scenario set `\Gamma` are strongly predictable and uniformly bounded. -/
theorem isScenarioIntegrableBdd_log_timeVaryingDiscountedWealth
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)}
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r : ℝ) {μ c σ : ℝ≥0 → Ω → ℝ}
    (hμ_pred : IsStronglyPredictable ℱ μ) (hc_pred : IsStronglyPredictable ℱ c)
    (hσ_pred : IsStronglyPredictable ℱ σ)
    {Mμ Mc Mσ : ℝ}
    (hμ_bdd : ∀ t ω, |μ t ω| ≤ Mμ) (hc_bdd : ∀ t ω, |c t ω| ≤ Mc)
    (hσ_bdd : ∀ t ω, |σ t ω| ≤ Mσ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ P Γ T π) :
    IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ Real.log (timeVaryingDiscountedWealth hW r μ c σ x₀ π γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨M, hM0, hΓ⟩ := hΓ_bdd
  obtain ⟨C₂, hC₂⟩ := (isAdmissibleStrategy_iff.mp hπ).2
  let Mμ' : ℝ := max Mμ 0
  let Mc' : ℝ := max Mc 0
  let Mσ' : ℝ := max Mσ 0
  let A : ℝ := (Mμ' + |r|) + Mc' * M ^ 2
  let B : ℝ := (Mμ' + |r|) + (Mc' + (1 / 2) * Mσ' ^ 2) * M ^ 2
  let C : ℝ := |Real.log x₀| + A * (T : ℝ) + B * C₂
  have hmeas_vol : ((timeMeasure T).prod P).real Set.univ = (T : ℝ) := by
    rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ,
      mul_one, ENNReal.coe_toReal]
  have h_all : ∀ γ ∈ Γ,
      Integrable (fun ω ↦ Real.log (timeVaryingDiscountedWealth hW r μ c σ x₀ π γ T ω)) P ∧
        |∫ ω, Real.log (timeVaryingDiscountedWealth hW r μ c σ x₀ π γ T ω) ∂P| ≤ C := by
    intro γ hγ
    obtain ⟨hint_log, hb_int_prod, heq⟩ := integral_log_timeVaryingDiscountedWealth_eq hW hc hΓ r
      hμ_pred hc_pred hσ_pred hμ_bdd hc_bdd hσ_bdd hx₀ hγ T hπ
    refine ⟨hint_log, ?_⟩
    rw [heq]
    have hmem : MemLp (Function.uncurry (π γ)) 2 ((timeMeasure T).prod P) := by
      have h := ((isAdmissibleStrategy_iff.mp hπ).1 γ hγ).memLp T
      rwa [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h
    have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (π γ p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
      hmem.integrable_sq
    have hL2_le : ∫ p, (π γ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₂ := hC₂ ⟨γ, hγ, rfl⟩
    have hb_bound :
        |∫ p, (π γ p.1 p.2 * (μ p.1 p.2 - r) +
          (π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
            (γ p.1 p.2) ^ 2) ∂((timeMeasure T).prod P)| ≤ A * (T : ℝ) + B * C₂ := by
      have hnorm_le :
          ‖∫ p, (π γ p.1 p.2 * (μ p.1 p.2 - r) +
            (π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
              (γ p.1 p.2) ^ 2) ∂((timeMeasure T).prod P)‖ ≤
          ∫ p, (A + B * (π γ p.1 p.2) ^ 2) ∂((timeMeasure T).prod P) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono hb_int_prod.norm
          ((integrable_const A).add (hint_sq.const_mul B)) fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        have hlin : |π γ p.1 p.2| ≤ 1 + (π γ p.1 p.2) ^ 2 := by
          nlinarith [sq_nonneg (|π γ p.1 p.2| - 1), sq_abs (π γ p.1 p.2)]
        have hγp : (γ p.1 p.2) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (γ p.1 p.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγ).2 p.1 p.2) 2
        have hσp : (σ p.1 p.2) ^ 2 ≤ Mσ' ^ 2 := by
          rw [← sq_abs (σ p.1 p.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hσ_bdd p.1 p.2).trans (le_max_left _ _)) 2
        have hμp : |μ p.1 p.2 - r| ≤ Mμ' + |r| :=
          (abs_sub _ _).trans (add_le_add ((hμ_bdd p.1 p.2).trans (le_max_left _ _)) le_rfl)
        have hcp : |c p.1 p.2| ≤ Mc' := (hc_bdd p.1 p.2).trans (le_max_left _ _)
        have h1 : |π γ p.1 p.2 * (μ p.1 p.2 - r)| ≤ (1 + (π γ p.1 p.2) ^ 2) * (Mμ' + |r|) := by
          rw [abs_mul]; exact mul_le_mul hlin hμp (abs_nonneg _) (by positivity)
        have h2 : |(π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
              (γ p.1 p.2) ^ 2| ≤
            (Mc' * (1 + (π γ p.1 p.2) ^ 2) + (1 / 2) * Mσ' ^ 2 * (π γ p.1 p.2) ^ 2) * M ^ 2 := by
          rw [abs_mul, abs_sq]
          refine mul_le_mul ?_ hγp (sq_nonneg _) (by positivity)
          refine (abs_sub (π γ p.1 p.2 * c p.1 p.2)
            ((1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2)).trans ?_
          simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          refine add_le_add ?_ ?_
          · rw [mul_comm Mc']
            exact mul_le_mul hlin hcp (abs_nonneg _) (by positivity)
          · exact (mul_le_mul_of_nonneg_left hσp (by positivity)).trans_eq (by ring)
        calc |π γ p.1 p.2 * (μ p.1 p.2 - r) +
                (π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
                  (γ p.1 p.2) ^ 2|
            ≤ |π γ p.1 p.2 * (μ p.1 p.2 - r)| +
                |(π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
                  (γ p.1 p.2) ^ 2| := abs_add_le _ _
          _ ≤ (1 + (π γ p.1 p.2) ^ 2) * (Mμ' + |r|) +
                (Mc' * (1 + (π γ p.1 p.2) ^ 2) +
                  (1 / 2) * Mσ' ^ 2 * (π γ p.1 p.2) ^ 2) * M ^ 2 := add_le_add h1 h2
          _ = A + B * (π γ p.1 p.2) ^ 2 := by dsimp only [A, B]; ring
      rw [Real.norm_eq_abs] at hnorm_le
      refine hnorm_le.trans ?_
      rw [integral_add (integrable_const A) (hint_sq.const_mul B), integral_const,
        integral_const_mul, smul_eq_mul, hmeas_vol, mul_comm (T : ℝ) A]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL2_le (by positivity))
    exact (abs_add_le _ _).trans (by
      dsimp only [C]; rw [add_assoc]; exact add_le_add le_rfl hb_bound)
  rw [isScenarioIntegrableBdd_iff]
  refine ⟨fun γ hγ ↦ (h_all γ hγ).1, ⟨C, ?_⟩, ⟨-C, ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩; exact (abs_le.mp (h_all γ hγ).2).2
  · rintro _ ⟨γ, hγ, rfl⟩; exact (abs_le.mp (h_all γ hγ).2).1

private lemma timeVaryingOptimalLogStrategy_is_optimal_abs (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r : ℝ)
    {μ c σ : ℝ≥0 → Ω → ℝ}
    (hμ_pred : IsStronglyPredictable ℱ μ) (hc_pred : IsStronglyPredictable ℱ c)
    (hσ_pred : IsStronglyPredictable ℱ σ)
    {Mμ Mc Mσ ε : ℝ} (hε : 0 < ε)
    (hμ_bdd : ∀ t ω, |μ t ω| ≤ Mμ) (hc_bdd : ∀ t ω, |c t ω| ≤ Mc)
    (hσ_bdd : ∀ t ω, |σ t ω| ≤ Mσ) (hσ_lo : ∀ t ω, ε ≤ |σ t ω|)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (timeVaryingDiscountedWealth hW r μ c σ x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log
            (timeVaryingDiscountedWealth hW r μ c σ x₀
              (timeVaryingOptimalLogStrategy r μ c σ) γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let π_star := timeVaryingOptimalLogStrategy r μ c σ
  have hπ_star := isAdmissibleStrategy_timeVaryingOptimalLogStrategy_abs (ℱ := ℱ) (P := P)
    (σMax := σMax) hσ0 r hμ_pred hc_pred hσ_pred hε hμ_bdd hc_bdd hσ_lo T
  obtain ⟨M, _, hΓ⟩ := volatilityScenarioSet_bdd (ℱ := ℱ) σMin σMax
  intro π hπ
  refine extendedLowerExp_le_of_integral_le (nonempty_volatilityScenarioSet ℱ hσ)
    (isScenarioIntegrableBdd_log_timeVaryingDiscountedWealth hW hc
      (volatilityScenarioSet_bdd σMin σMax) r hμ_pred hc_pred hσ_pred hμ_bdd hc_bdd hσ_bdd
      hx₀ hπ)
    fun γ hγΓ ↦ ?_
  have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
  obtain ⟨_, hint₁, heq₁⟩ := integral_log_timeVaryingDiscountedWealth_eq hW hc hΓ r
    hμ_pred hc_pred hσ_pred hμ_bdd hc_bdd hσ_bdd hx₀ hγΓ T hπ
  obtain ⟨_, hint₂, heq₂⟩ := integral_log_timeVaryingDiscountedWealth_eq hW hc hΓ r
    hμ_pred hc_pred hσ_pred hμ_bdd hc_bdd hσ_bdd hx₀ hγΓ T hπ_star
  rw [heq₁, heq₂]
  refine add_le_add le_rfl (integral_mono hint₁ hint₂ fun p ↦ ?_)
  have hpos : 0 < γ p.1 p.2 := lt_of_lt_of_le hσ0 (hγ.mem_Icc p.1 p.2).1
  have hσ_ne : σ p.1 p.2 ≠ 0 := abs_pos.mp (lt_of_lt_of_le hε (hσ_lo p.1 p.2))
  have hdiff :
      (π_star γ p.1 p.2 * (μ p.1 p.2 - r) +
          (π_star γ p.1 p.2 * c p.1 p.2 -
            (1 / 2) * (π_star γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) * (γ p.1 p.2) ^ 2) -
        (π γ p.1 p.2 * (μ p.1 p.2 - r) +
          (π γ p.1 p.2 * c p.1 p.2 - (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2) *
            (γ p.1 p.2) ^ 2) =
      (1 / 2) * (π_star γ p.1 p.2 - π γ p.1 p.2) ^ 2 * (σ p.1 p.2) ^ 2 * (γ p.1 p.2) ^ 2 := by
    simp only [π_star, timeVaryingOptimalLogStrategy, conjVarianceProcess_apply]
    field_simp [hσ_ne, hpos.ne']
    ring
  linarith [show (0 : ℝ) ≤ (1 / 2) * (π_star γ p.1 p.2 - π γ p.1 p.2) ^ 2 *
    (σ p.1 p.2) ^ 2 * (γ p.1 p.2) ^ 2 by positivity]

/-- **Corollary 4.3 (1)**: for time-varying uniformly bounded strongly predictable coefficients
`(\mu_t, c_t, \sigma_t)` with `\sigma_t \ge \varepsilon > 0`,
`\pi_t^* = \frac{(\mu_t - r)\rho_t + c_t}{\sigma_t^2}` maximizes
`\mathcal{E}[\ln(\bar{X}_T^{x_0, \pi})]` over all `\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)`. -/
theorem timeVaryingOptimalLogStrategy_is_optimal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r : ℝ)
    {μ c σ : ℝ≥0 → Ω → ℝ}
    (hμ_pred : IsStronglyPredictable ℱ μ) (hc_pred : IsStronglyPredictable ℱ c)
    (hσ_pred : IsStronglyPredictable ℱ σ)
    {Mμ Mc Mσ ε : ℝ} (hε : 0 < ε)
    (hμ_bdd : ∀ t ω, |μ t ω| ≤ Mμ) (hc_bdd : ∀ t ω, |c t ω| ≤ Mc)
    (hσ_bdd : ∀ t ω, |σ t ω| ≤ Mσ) (hσ_lo : ∀ t ω, ε ≤ σ t ω)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (timeVaryingDiscountedWealth hW r μ c σ x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log
            (timeVaryingDiscountedWealth hW r μ c σ x₀
              (timeVaryingOptimalLogStrategy r μ c σ) γ T ω)) :=
  timeVaryingOptimalLogStrategy_is_optimal_abs hW hc hσ0 hσ r hμ_pred hc_pred hσ_pred hε
    hμ_bdd hc_bdd hσ_bdd (fun t ω ↦ (hσ_lo t ω).trans (le_abs_self _)) hx₀ T

/-- Dividend-adjusted drift rate `\mu + \sum_{i=0}^N d_i \delta_i(t)` for regularized
bounded dividend impulse densities `\delta_i` (Corollary 4.3 (2) of `arXiv:2206.05991`). -/
def dividendAdjustedDrift (μ : ℝ) {N : ℕ} (d : Fin (N + 1) → ℝ)
    (δ : Fin (N + 1) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ + ∑ i : Fin (N + 1), d i * δ i t ω

/-- Pointwise evaluation of `dividendAdjustedDrift`. -/
theorem dividendAdjustedDrift_apply (μ : ℝ) {N : ℕ} (d : Fin (N + 1) → ℝ)
    (δ : Fin (N + 1) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    dividendAdjustedDrift μ d δ t ω = μ + ∑ i : Fin (N + 1), d i * δ i t ω := by rfl

private lemma isStronglyPredictable_dividendAdjustedDrift (μ : ℝ) {N : ℕ}
    (d : Fin (N + 1) → ℝ) {δ : Fin (N + 1) → ℝ≥0 → Ω → ℝ}
    (hδ_pred : ∀ i, IsStronglyPredictable ℱ (δ i)) :
    IsStronglyPredictable ℱ (dividendAdjustedDrift μ d δ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hsum : ∀ s : Finset (Fin (N + 1)), StronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ ∑ i ∈ s, d i * δ i p.1 p.2) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty]
        exact stronglyMeasurable_const
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hδi : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ δ i p.1 p.2) := hδ_pred i
        exact (stronglyMeasurable_const.mul hδi).add ih
  exact stronglyMeasurable_const.add (hsum Finset.univ)

private lemma dividendAdjustedDrift_abs_le (μ : ℝ) {N : ℕ} (d : Fin (N + 1) → ℝ)
    {δ : Fin (N + 1) → ℝ≥0 → Ω → ℝ} {Mδ : Fin (N + 1) → ℝ}
    (hδ_bdd : ∀ i t ω, |δ i t ω| ≤ Mδ i) (t : ℝ≥0) (ω : Ω) :
    |dividendAdjustedDrift μ d δ t ω| ≤ |μ| + ∑ i : Fin (N + 1), |d i| * Mδ i := by
  rw [dividendAdjustedDrift]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hδ_bdd i t ω) (abs_nonneg _)

/-- **Regularized dividend optimal log-utility strategy** (Corollary 4.3 (2) of
`arXiv:2206.05991`):
`\pi_t^* = \frac{(\mu + \sum_{i=0}^N d_i \delta_i(t) - r)\rho_t + c}{\sigma^2}`. -/
def dividendImpulseOptimalLogStrategy (μ r σ c : ℝ) {N : ℕ} (d : Fin (N + 1) → ℝ)
    (δ : Fin (N + 1) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((dividendAdjustedDrift μ d δ t ω - r) * conjVarianceProcess γ t ω + c) / σ ^ 2

/-- Pointwise evaluation of `dividendImpulseOptimalLogStrategy`. -/
theorem dividendImpulseOptimalLogStrategy_apply (μ r σ c : ℝ) {N : ℕ} (d : Fin (N + 1) → ℝ)
    (δ : Fin (N + 1) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    dividendImpulseOptimalLogStrategy μ r σ c d δ γ t ω =
      ((dividendAdjustedDrift μ d δ t ω - r) * conjVarianceProcess γ t ω + c) / σ ^ 2 := by
  rfl

/-- Admissibility of `dividendImpulseOptimalLogStrategy` when each dividend impulse density
`\delta_i` is strongly predictable and uniformly bounded. -/
theorem isAdmissibleStrategy_dividendImpulseOptimalLogStrategy [IsFiniteMeasure P]
    {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    (μ r σ c : ℝ) {N : ℕ} (d : Fin (N + 1) → ℝ) {δ : Fin (N + 1) → ℝ≥0 → Ω → ℝ}
    (hδ_pred : ∀ i, IsStronglyPredictable ℱ (δ i))
    {Mδ : Fin (N + 1) → ℝ} (hδ_bdd : ∀ i t ω, |δ i t ω| ≤ Mδ i) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T
      (dividendImpulseOptimalLogStrategy μ r σ c d δ) := by
  by_cases hσ_zero : σ = 0
  · have hzero : dividendImpulseOptimalLogStrategy (Ω := Ω) μ r σ c d δ = fun _ _ _ ↦ 0 := by
      ext γ t ω
      simp [dividendImpulseOptimalLogStrategy, hσ_zero]
    rw [hzero]
    exact isAdmissibleStrategy_const ℱ P _ T 0
  · exact isAdmissibleStrategy_timeVaryingOptimalLogStrategy_abs hσ0 r
      (isStronglyPredictable_dividendAdjustedDrift μ d hδ_pred)
      (show IsStronglyPredictable ℱ (fun _ _ ↦ c) from stronglyMeasurable_const)
      (show IsStronglyPredictable ℱ (fun _ _ ↦ σ) from stronglyMeasurable_const)
      (abs_pos.mpr hσ_zero) (dividendAdjustedDrift_abs_le μ d hδ_bdd)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) T

/-- **Corollary 4.3 (2) (regularized bounded-impulse model)**: for any uniformly bounded
strongly predictable dividend impulse densities `\delta_i`,
`\pi_t^* = \frac{(\mu + \sum_{i=0}^N d_i \delta_i(t) - r)\rho_t + c}{\sigma^2}` maximizes
`\mathcal{E}[\ln(\bar{X}_T^{x_0, \pi})]` over all admissible strategies
`\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)`, with no competitor restriction. -/
theorem dividendImpulseOptimalLogStrategy_is_optimal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r μ : ℝ) {σ : ℝ} (hσ_ne : σ ≠ 0)
    (c : ℝ) {N : ℕ} (d : Fin (N + 1) → ℝ) {δ : Fin (N + 1) → ℝ≥0 → Ω → ℝ}
    (hδ_pred : ∀ i, IsStronglyPredictable ℱ (δ i))
    {Mδ : Fin (N + 1) → ℝ} (hδ_bdd : ∀ i t ω, |δ i t ω| ≤ Mδ i)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (timeVaryingDiscountedWealth hW r (dividendAdjustedDrift μ d δ)
            (fun _ _ ↦ c) (fun _ _ ↦ σ) x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (timeVaryingDiscountedWealth hW r (dividendAdjustedDrift μ d δ)
            (fun _ _ ↦ c) (fun _ _ ↦ σ) x₀
            (dividendImpulseOptimalLogStrategy μ r σ c d δ) γ T ω)) :=
  timeVaryingOptimalLogStrategy_is_optimal_abs hW hc hσ0 hσ r
    (isStronglyPredictable_dividendAdjustedDrift μ d hδ_pred)
    (show IsStronglyPredictable ℱ (fun _ _ ↦ c) from stronglyMeasurable_const)
    (show IsStronglyPredictable ℱ (fun _ _ ↦ σ) from stronglyMeasurable_const)
    (abs_pos.mpr hσ_ne) (dividendAdjustedDrift_abs_le μ d hδ_bdd)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hx₀ T

/-- Discounted wealth process with discrete dividend payouts `d_i` at times `t_i ∈ [0, T]`
(Corollary 4.3 (2) of `arXiv:2206.05991`). -/
def dividendDiscountedWealth {N : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (r μ σ c x₀ : ℝ) (d : Fin (N + 1) → ℝ) (td : Fin (N + 1) → ℝ≥0)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  discountedWealth hW r μ σ c x₀ π γ t ω *
    Real.exp (∑ i : Fin (N + 1), if td i ≤ t then π γ (td i) ω * d i else 0)

/-- Pointwise evaluation of `dividendDiscountedWealth`. -/
theorem dividendDiscountedWealth_apply {N : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (r μ σ c x₀ : ℝ) (d : Fin (N + 1) → ℝ) (td : Fin (N + 1) → ℝ≥0)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    dividendDiscountedWealth hW r μ σ c x₀ d td π γ t ω =
      discountedWealth hW r μ σ c x₀ π γ t ω *
        Real.exp (∑ i : Fin (N + 1), if td i ≤ t then π γ (td i) ω * d i else 0) := by rfl

private lemma isScenarioIntegrableBdd_congr_ae {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {X Y : (ℝ≥0 → Ω → ℝ) → Ω → ℝ}
    (hX : IsScenarioIntegrableBdd P Γ X) (hXY : ∀ γ ∈ Γ, X γ =ᵐ[P] Y γ) :
    IsScenarioIntegrableBdd P Γ Y := by
  rw [isScenarioIntegrableBdd_iff] at hX ⊢
  have himg : ((fun γ ↦ ∫ ω, Y γ ω ∂P) '' Γ) = (fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ := by
    ext x; simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ, hγ, integral_congr_ae (hXY γ hγ)⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ, hγ, (integral_congr_ae (hXY γ hγ)).symm⟩
  refine ⟨fun γ hγ ↦ (hX.1 γ hγ).congr (hXY γ hγ), ?_, ?_⟩
  · rw [himg]; exact hX.2.1
  · rw [himg]; exact hX.2.2

private lemma extendedLowerExp_congr_ae {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {X Y : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} (hXY : ∀ γ ∈ Γ, X γ =ᵐ[P] Y γ) :
    extendedLowerExp P Γ X = extendedLowerExp P Γ Y := by
  simp only [extendedLowerExp_apply, extendedUpperExp_apply]
  congr 2; ext x; simp only [mem_image, Pi.neg_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, integral_congr_ae ((hXY γ hγ).mono fun _ hω ↦ by simp [hω])⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, integral_congr_ae ((hXY γ hγ).mono fun _ hω ↦ by simp [hω])⟩

private lemma isScenarioIntegrableBdd_sum_ite_mul_of_bdd [IsProbabilityMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {N : ℕ}
    {p : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hp_pred : ∀ γ ∈ Γ, IsStronglyPredictable ℱ (p γ))
    (K : ℝ) (hKb : ∀ γ ∈ Γ, ∀ t ω, |p γ t ω| ≤ K)
    (Pcond : Fin (N + 1) → Prop) [DecidablePred Pcond]
    (d : Fin (N + 1) → ℝ) (td : Fin (N + 1) → ℝ≥0) :
    IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ ∑ i : Fin (N + 1), if Pcond i then p γ (td i) ω * d i else 0) := by
  let K' : ℝ := max K 0
  have hK0 : 0 ≤ K' := le_max_right _ _
  let Mdiv : ℝ := ∑ i : Fin (N + 1), K' * |d i|
  have hbound : ∀ γ ∈ Γ, ∀ ω,
      |∑ i : Fin (N + 1), if Pcond i then p γ (td i) ω * d i else 0| ≤ Mdiv := by
    intro γ hγ ω
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hKb γ hγ (td i) ω).trans (le_max_left _ _)) (abs_nonneg _)
    · rw [abs_zero]; exact mul_nonneg hK0 (abs_nonneg _)
  have hint : ∀ γ ∈ Γ, Integrable
      (fun ω ↦ ∑ i : Fin (N + 1), if Pcond i then p γ (td i) ω * d i else 0) P := by
    intro γ hγ
    have hp_s (i : Fin (N + 1)) : StronglyMeasurable (fun ω ↦ p γ (td i) ω) :=
      ((hp_pred γ hγ).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_const.prodMk measurable_id) |>.stronglyMeasurable
    have hsm : StronglyMeasurable
        (fun ω ↦ ∑ i : Fin (N + 1), if Pcond i then p γ (td i) ω * d i else 0) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      by_cases hcond : Pcond i
      · have heq : (fun ω ↦ if Pcond i then p γ (td i) ω * d i else 0) =
            fun ω ↦ p γ (td i) ω * d i := by ext ω; split_ifs; rfl
        rw [heq]; exact (hp_s i).mul stronglyMeasurable_const
      · have heq : (fun ω ↦ if Pcond i then p γ (td i) ω * d i else 0) = fun _ ↦ 0 := by
          ext ω; split_ifs; rfl
        rw [heq]; exact stronglyMeasurable_const
    exact Integrable.of_bound hsm.aestronglyMeasurable Mdiv
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hbound γ hγ ω)
  have hnorm (γ : ℝ≥0 → Ω → ℝ) (hγ : γ ∈ Γ) :
      |∫ ω, (∑ i : Fin (N + 1), if Pcond i then p γ (td i) ω * d i else 0) ∂P| ≤ Mdiv := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := Mdiv)
      (f := fun ω ↦ ∑ i : Fin (N + 1), if Pcond i then p γ (td i) ω * d i else 0)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbound γ hγ ω)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h
  rw [isScenarioIntegrableBdd_iff]
  refine ⟨hint, ⟨Mdiv, ?_⟩, ⟨-Mdiv, ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩; exact (abs_le.mp (hnorm γ hγ)).2
  · rintro _ ⟨γ, hγ, rfl⟩; exact (abs_le.mp (hnorm γ hγ)).1

private lemma optimalLogStrategy_abs_le {σMin σMax : ℝ} (hσ0 : 0 < σMin) (μ r σ c : ℝ) :
    ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∀ (t : ℝ≥0) (ω : Ω),
      |optimalLogStrategy μ r σ c γ t ω| ≤
        (|μ - r| * max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| + |c|) / σ ^ 2 := by
  intro γ hγ t ω
  obtain ⟨hlo, hhi⟩ := conjVarianceProcess_mem_Icc hσ0 (mem_volatilityScenarioSet_iff.mp hγ) t ω
  have hρb : |conjVarianceProcess γ t ω| ≤ max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
      hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  rw [optimalLogStrategy_apply, abs_div, abs_sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hρb (abs_nonneg _)

/-- Log discrete-dividend discounted wealth satisfies `IsScenarioIntegrableBdd` for every
admissible strategy `\pi \in M_{\tilde{G}}^2(\Omega_T)` whose point-mass dividend sum is
scenario-integrable and expectation-bounded, over any strongly predictable uniformly bounded
scenario set `Γ`. -/
theorem isScenarioIntegrableBdd_log_dividendDiscountedWealth
    {N : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)}
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (d : Fin (N + 1) → ℝ) (td : Fin (N + 1) → ℝ≥0)
    {T : ℝ≥0} {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P Γ T π)
    (hπ_div : IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ ∑ i : Fin (N + 1), if td i ≤ T then π γ (td i) ω * d i else 0)) :
    IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbase := isScenarioIntegrableBdd_log_discountedWealth hW hc hΓ_bdd r μ σ c hx₀ hπ
  have heq : (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω)) =
      (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) +
        (fun γ ω ↦ ∑ i : Fin (N + 1), if td i ≤ T then π γ (td i) ω * d i else 0) := by
    ext γ ω
    rw [Pi.add_apply, Pi.add_apply, dividendDiscountedWealth,
      Real.log_mul (discountedWealth_pos hW r μ σ c hx₀ π γ T ω).ne' (Real.exp_ne_zero _),
      Real.log_exp]
  rw [heq]
  exact hbase.add hπ_div

/-- **Corollary 4.3 (2) (discrete-payout model with dividend-date exposure guard)**: in the
discrete-payout model `dividendDiscountedWealth` with payouts `d_i` at times `t_i \in [0, T]`,
the continuous-trading strategy `\pi_t^* = \frac{(\mu - r)\rho_t + c}{\sigma^2}` achieves
log-utility optimality among admissible strategies `\pi \in M_{\tilde{G}}^2(\Omega_T)` whose
discrete dividend sum satisfies `IsScenarioIntegrableBdd` and the explicit dividend-date exposure
guard `\pi_\gamma(t_i, \omega) d_i \le \pi_\gamma^*(t_i, \omega) d_i` (see
`dividendDiscountedWealth_unbounded_of_nonzero_dividend` for why an unguarded discrete payout
with nonzero net dividend at a single point admits unbounded log-utility, and
`dividendImpulseOptimalLogStrategy_is_optimal` for the unrestricted regularized-impulse
version). -/
theorem dividendOptimalLogStrategy_is_optimal {N : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r μ : ℝ) {σ : ℝ} (hσ_ne : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (d : Fin (N + 1) → ℝ) (td : Fin (N + 1) → ℝ≥0)
    (T : ℝ≥0) :
    ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
        (fun γ ω ↦ ∑ i : Fin (N + 1), if td i ≤ T then π γ (td i) ω * d i else 0) →
      (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∀ ω i,
        td i ≤ T → π γ (td i) ω * d i ≤ optimalLogStrategy μ r σ c γ (td i) ω * d i) →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log
            (dividendDiscountedWealth hW r μ σ c x₀ d td
              (optimalLogStrategy μ r σ c) γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro π hπ hπ_div hdiv_le
  have hΓ := nonempty_volatilityScenarioSet ℱ hσ
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  have hπ_star_div : IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
      (fun γ ω ↦ ∑ i : Fin (N + 1),
        if td i ≤ T then optimalLogStrategy μ r σ c γ (td i) ω * d i else 0) :=
    isScenarioIntegrableBdd_sum_ite_mul_of_bdd
      (fun γ hγ ↦ ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγ).isStronglyPredictable)
      ((|μ - r| * max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| + |c|) / σ ^ 2)
      (optimalLogStrategy_abs_le hσ0 μ r σ c)
      (fun i ↦ td i ≤ T) d td
  have hBdd_pi := isScenarioIntegrableBdd_log_discountedWealth_of_volatilityScenarioSet
    hW hc r μ σ c hx₀ hπ
  have hBdd_star := isScenarioIntegrableBdd_log_discountedWealth_of_volatilityScenarioSet
    hW hc r μ σ c hx₀ hπ_star
  have hBddDiv_pi := isScenarioIntegrableBdd_log_dividendDiscountedWealth hW hc
    (volatilityScenarioSet_bdd σMin σMax) r μ σ c hx₀ d td hπ hπ_div
  refine extendedLowerExp_le_of_integral_le hΓ hBddDiv_pi fun γ hγΓ ↦ ?_
  have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
  obtain ⟨hint₁, heq₁⟩ := integral_log_discountedWealth_eq hW hc hγ hγΓ r μ σ c hx₀ T hπ
  obtain ⟨hint₂, heq₂⟩ := integral_log_discountedWealth_eq hW hc hγ hγΓ r μ σ c hx₀ T hπ_star
  have hlog_pi_int := (isScenarioIntegrableBdd_iff.mp hBdd_pi).1 γ hγΓ
  have hlog_star_int := (isScenarioIntegrableBdd_iff.mp hBdd_star).1 γ hγΓ
  have hdiv_pi_int := (isScenarioIntegrableBdd_iff.mp hπ_div).1 γ hγΓ
  have hdiv_star_int := (isScenarioIntegrableBdd_iff.mp hπ_star_div).1 γ hγΓ
  have hsplit_eq (p : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) :
      (fun ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td p γ T ω)) =
        (fun ω ↦ Real.log (discountedWealth hW r μ σ c x₀ p γ T ω) +
          ∑ i : Fin (N + 1), if td i ≤ T then p γ (td i) ω * d i else 0) := by
    ext ω
    rw [dividendDiscountedWealth,
      Real.log_mul (discountedWealth_pos hW r μ σ c hx₀ p γ T ω).ne' (Real.exp_ne_zero _),
      Real.log_exp]
  rw [hsplit_eq π, hsplit_eq (optimalLogStrategy μ r σ c),
    integral_add hlog_pi_int hdiv_pi_int, integral_add hlog_star_int hdiv_star_int]
  refine add_le_add ?_
    (integral_mono hdiv_pi_int hdiv_star_int fun ω ↦ Finset.sum_le_sum fun i _ ↦ ?_)
  · rw [heq₁, heq₂]
    refine add_le_add le_rfl (integral_mono hint₁ hint₂ fun p ↦ ?_)
    have hpos : 0 < γ p.1 p.2 := lt_of_lt_of_le hσ0 (hγ.mem_Icc p.1 p.2).1
    have hdiff :
        (optimalLogStrategy μ r σ c γ p.1 p.2 * (μ - r) +
            (optimalLogStrategy μ r σ c γ p.1 p.2 * c -
              (1 / 2) * (optimalLogStrategy μ r σ c γ p.1 p.2) ^ 2 * σ ^ 2) * (γ p.1 p.2) ^ 2) -
          (π γ p.1 p.2 * (μ - r) +
            (π γ p.1 p.2 * c - (1 / 2) * (π γ p.1 p.2) ^ 2 * σ ^ 2) * (γ p.1 p.2) ^ 2) =
        (1 / 2) * (optimalLogStrategy μ r σ c γ p.1 p.2 - π γ p.1 p.2) ^ 2 *
          σ ^ 2 * (γ p.1 p.2) ^ 2 := by
      simp only [optimalLogStrategy_apply, conjVarianceProcess_apply]
      field_simp [hσ_ne, hpos.ne']
      ring
    linarith [show (0 : ℝ) ≤ (1 / 2) * (optimalLogStrategy μ r σ c γ p.1 p.2 - π γ p.1 p.2) ^ 2 *
      σ ^ 2 * (γ p.1 p.2) ^ 2 by positivity]
  · split_ifs with htd
    · exact hdiv_le γ hγΓ ω i htd
    · exact le_rfl

private lemma extendedLowerExp_add_const [IsProbabilityMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} (hX : IsScenarioIntegrableBdd P Γ X) (c : ℝ) :
    extendedLowerExp P Γ (fun γ ω ↦ X γ ω + c) = extendedLowerExp P Γ X + c := by
  have h1 : extendedLowerExp P Γ (fun γ ω ↦ X γ ω + c) ≤ extendedLowerExp P Γ X + c := by
    have hsub := extendedLowerExp_sub_ge hΓ hX (isScenarioIntegrableBdd_const Γ (-c))
    have hconst := extendedLowerExp_const (P := P) hΓ (-c)
    have heq : extendedLowerExp P Γ (X - fun _ _ ↦ -c) =
        extendedLowerExp P Γ (fun γ ω ↦ X γ ω + c) :=
      extendedLowerExp_congr_ae fun γ _ ↦ .of_forall fun ω ↦ by
        change X γ ω - -c = X γ ω + c; ring
    rw [heq, hconst] at hsub
    linarith
  have h2 : extendedLowerExp P Γ X + c ≤ extendedLowerExp P Γ (fun γ ω ↦ X γ ω + c) := by
    have hsub := extendedLowerExp_sub_ge hΓ
      (hX.add (isScenarioIntegrableBdd_const Γ c)) (isScenarioIntegrableBdd_const Γ c)
    have hconst := extendedLowerExp_const (P := P) hΓ c
    have heq : extendedLowerExp P Γ ((X + fun _ _ ↦ c) - fun _ _ ↦ c) =
        extendedLowerExp P Γ X :=
      extendedLowerExp_congr_ae fun γ _ ↦ .of_forall fun ω ↦ by
        change X γ ω + c - c = X γ ω; ring
    have heq2 : extendedLowerExp P Γ (X + fun _ _ ↦ c) =
        extendedLowerExp P Γ (fun γ ω ↦ X γ ω + c) := rfl
    rw [heq, heq2, hconst] at hsub
    linarith
  exact le_antisymm h1 h2

private lemma dividendPointSummand_split {tdi td0 T : ℝ≥0} (htd0 : td0 ≤ T) (K p di : ℝ) :
    (if tdi ≤ T then (if tdi = td0 then K else p) * di else 0) =
      (if tdi ≤ T ∧ tdi ≠ td0 then p * di else 0) + K * (if tdi = td0 then di else 0) := by
  by_cases hteq : tdi = td0
  · have hle : tdi ≤ T := hteq ▸ htd0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hteq h),
      ite_eq_right_iff.mpr (fun h ↦ absurd hteq h.2),
      ite_eq_left_iff.mpr (fun h ↦ absurd hteq h), zero_add]
  · by_cases hle : tdi ≤ T
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hteq),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hle, hteq⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hteq), mul_zero, add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hle),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hteq), mul_zero, add_zero]

private lemma point_replace_pred_bdd [IsFiniteMeasure P] {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    (μ r σ c : ℝ) (t₀ : ℝ≥0) (K : ℝ) (T : ℝ≥0) :
    let Mstar : ℝ := (|μ - r| * max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| + |c|) / σ ^ 2
    let πK : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ :=
      fun γ t ω ↦ if t = t₀ then K else optimalLogStrategy μ r σ c γ t ω
    (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, IsStronglyPredictable ℱ (πK γ)) ∧
      (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∀ t ω, |πK γ t ω| ≤ max |K| Mstar) := by
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  refine ⟨fun γ hγ ↦ ?_, fun γ hγ t ω ↦ ?_⟩
  · change StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ if p.1 = t₀ then K else optimalLogStrategy μ r σ c γ p.1 p.2)
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hp : MeasurableSet {p : ℝ≥0 × Ω | p.1 = t₀} :=
      (measurableSet_singleton t₀).preimage ℱ.measurable_fst_predictable
    have hπ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ optimalLogStrategy μ r σ c γ p.1 p.2) :=
      ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγ).isStronglyPredictable
    exact StronglyMeasurable.ite hp stronglyMeasurable_const hπ_sm
  · dsimp only; split_ifs
    · exact le_max_left _ _
    · exact (optimalLogStrategy_abs_le hσ0 μ r σ c γ hγ t ω).trans (le_max_right _ _)

private lemma isAdmissibleStrategy_point_replace [IsFiniteMeasure P]
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (μ r σ c : ℝ) (t₀ : ℝ≥0) (K : ℝ) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T
      (fun γ t ω ↦ if t = t₀ then K else optimalLogStrategy μ r σ c γ t ω) := by
  obtain ⟨hpred, hbdd⟩ := point_replace_pred_bdd (ℱ := ℱ) (P := P) hσ0 μ r σ c t₀ K T
  exact isAdmissibleStrategy_of_bdd T hpred hbdd

private lemma discountedWealth_point_replace_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r μ σ c x₀ : ℝ) (t₀ T : ℝ≥0) (K : ℝ)
    {γ : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ volatilityScenarioSet ℱ σMin σMax) :
    (fun ω ↦ discountedWealth hW r μ σ c x₀
        (fun γ' t ω' ↦ if t = t₀ then K else optimalLogStrategy μ r σ c γ' t ω') γ T ω) =ᵐ[P]
      fun ω ↦ discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ T ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  let πK : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ :=
    fun γ' t ω' ↦ if t = t₀ then K else optimalLogStrategy μ r σ c γ' t ω'
  obtain ⟨hπK_pred, hπK_bdd⟩ := point_replace_pred_bdd (ℱ := ℱ) (P := P) hσ0 μ r σ c t₀ K T
  have hγ' := mem_volatilityScenarioSet_iff.mp hγ
  let Mstar : ℝ := (|μ - r| * max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| + |c|) / σ ^ 2
  let MK : ℝ := max |K| Mstar
  have hMK0 : 0 ≤ MK := le_trans (abs_nonneg K) (le_max_left _ _)
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ'.mem_Icc s ω).1),
      (hγ'.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let HK : ℝ≥0 → Ω → ℝ := fun s ω ↦ πK γ s ω * σ * γ s ω
  let Hstar : ℝ≥0 → Ω → ℝ := fun s ω ↦ optimalLogStrategy μ r σ c γ s ω * σ * γ s ω
  have hHK_pred : IsStronglyPredictable ℱ HK := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hπ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ πK γ p.1 p.2) := hπK_pred γ hγ
    have hγ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) := hγ'.isStronglyPredictable
    exact (hπ'.mul stronglyMeasurable_const).mul hγ_sm
  have hHstar_pred : IsStronglyPredictable ℱ Hstar := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hπ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ optimalLogStrategy μ r σ c γ p.1 p.2) :=
      ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγ).isStronglyPredictable
    have hγ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) := hγ'.isStronglyPredictable
    exact (hπ'.mul stronglyMeasurable_const).mul hγ_sm
  have hHK_bdd : ∀ s ω, |HK s ω| ≤ MK * |σ| * M := fun s ω ↦ by
    dsimp only [HK]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hπK_bdd γ hγ s ω) (abs_nonneg _)) (hγb s ω)
      (abs_nonneg _) (mul_nonneg hMK0 (abs_nonneg _))
  have h_ae_time : ∀ᵐ s ∂nnvolume, s ≠ t₀ := Measure.ae_ne nnvolume t₀
  have hI_ind := hW.localItoIntegral_congr_indist hc
    (locallyBrownianIntegrable_of_bdd hHK_pred hHK_bdd) hHstar_pred
    (fun S ↦ .of_forall fun ω ↦ ae_restrict_of_ae (h_ae_time.mono fun s hs ↦ by
      dsimp only [HK, Hstar, πK]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]))
  filter_upwards [hI_ind.ae_eq_eval T] with ω hIω
  have hint1 : (∫ s in Set.Ioc 0 T, πK γ s ω * (μ - r) ∂nnvolume) =
      ∫ s in Set.Ioc 0 T, optimalLogStrategy μ r σ c γ s ω * (μ - r) ∂nnvolume := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [h_ae_time] with s hs _
    dsimp only [πK]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
  have hint3 : (∫ s in Set.Ioc 0 T,
        (πK γ s ω * c - (1 / 2) * (πK γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume) =
      ∫ s in Set.Ioc 0 T,
        (optimalLogStrategy μ r σ c γ s ω * c -
          (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [h_ae_time] with s hs _
    dsimp only [πK]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
  rw [discountedWealth_apply, discountedWealth_apply, hint1, hint3]
  dsimp only [HK, Hstar] at hIω
  rw [hIω]

/-- **Point-mass Dirac obstruction**: in the unguarded discrete-payout model
`dividendDiscountedWealth`, whenever there exists a dividend date `t_{i_0} \le T` whose net
aggregated dividend payout `\sum_{t_i = t_{i_0}} d_i` is nonzero, the expected log-utility over
admissible strategies `\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)` is unbounded above (explaining why
an explicit dividend-date exposure guard or bounded impulse density is mathematically
necessary). -/
theorem dividendDiscountedWealth_unbounded_of_nonzero_dividend
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r μ σ c : ℝ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {N : ℕ} (d : Fin (N + 1) → ℝ)
    (td : Fin (N + 1) → ℝ≥0) (T : ℝ≥0)
    (hi₀ : ∃ i₀ : Fin (N + 1),
      td i₀ ≤ T ∧ (∑ i : Fin (N + 1), if td i = td i₀ then d i else 0) ≠ 0)
    (B : ℝ) :
    ∃ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π ∧
      IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
        (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω)) ∧
      B < extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
        (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΓ := nonempty_volatilityScenarioSet ℱ hσ
  obtain ⟨i₀, hi₀_le, hD₀_ne⟩ := hi₀
  let D₀ : ℝ := ∑ i : Fin (N + 1), if td i = td i₀ then d i else 0
  change D₀ ≠ 0 at hD₀_ne
  let π_star := optimalLogStrategy (Ω := Ω) μ r σ c
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  let πK (K : ℝ) : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ t ω ↦
    if t = td i₀ then K else π_star γ t ω
  let divTerm : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun γ ω ↦
    ∑ i : Fin (N + 1), if td i ≤ T ∧ td i ≠ td i₀ then π_star γ (td i) ω * d i else 0
  let base : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun γ ω ↦
    Real.log (discountedWealth hW r μ σ c x₀ π_star γ T ω) + divTerm γ ω
  have hdiv_bdd : IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax) divTerm :=
    isScenarioIntegrableBdd_sum_ite_mul_of_bdd
      (fun γ hγ ↦ ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγ).isStronglyPredictable)
      ((|μ - r| * max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| + |c|) / σ ^ 2)
      (optimalLogStrategy_abs_le hσ0 μ r σ c)
      (fun i ↦ td i ≤ T ∧ td i ≠ td i₀) d td
  have hbase_bdd : IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax) base :=
    (isScenarioIntegrableBdd_log_discountedWealth_of_volatilityScenarioSet hW hc r μ σ c hx₀
      hπ_star).add hdiv_bdd
  have hlog_πK_ae (K : ℝ) {γ : ℝ≥0 → Ω → ℝ}
      (hγ : γ ∈ volatilityScenarioSet ℱ σMin σMax) :
      (fun ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td (πK K) γ T ω)) =ᵐ[P]
        fun ω ↦ base γ ω + K * D₀ := by
    have hwealth := discountedWealth_point_replace_ae_eq hW hc hσ0 r μ σ c x₀ (td i₀) T K hγ
    filter_upwards [hwealth] with ω hω
    have hlog_exp :
        Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td (πK K) γ T ω) =
          Real.log (discountedWealth hW r μ σ c x₀ (πK K) γ T ω) +
            ∑ i : Fin (N + 1), if td i ≤ T then πK K γ (td i) ω * d i else 0 := by
      rw [dividendDiscountedWealth,
        Real.log_mul (discountedWealth_pos hW r μ σ c hx₀ (πK K) γ T ω).ne' (Real.exp_ne_zero _),
        Real.log_exp]
    have hsum_split :
        (∑ i : Fin (N + 1), if td i ≤ T then πK K γ (td i) ω * d i else 0) =
          divTerm γ ω + K * D₀ := by
      dsimp only [divTerm, D₀]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact dividendPointSummand_split hi₀_le K (π_star γ (td i) ω) (d i)
    rw [hlog_exp, hω, hsum_split]
    dsimp only [base]
    ring
  let baseExp : ℝ := extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax) base
  let K : ℝ := (B - baseExp + 1) / D₀
  refine ⟨πK K, isAdmissibleStrategy_point_replace hσ0 μ r σ c (td i₀) K T, ?_, ?_⟩
  · refine isScenarioIntegrableBdd_congr_ae
      (hbase_bdd.add (isScenarioIntegrableBdd_const (volatilityScenarioSet ℱ σMin σMax) (K * D₀)))
      fun γ hγ ↦ (hlog_πK_ae K hγ).symm
  · rw [extendedLowerExp_congr_ae (fun γ hγ ↦ hlog_πK_ae K hγ),
      extendedLowerExp_add_const hΓ hbase_bdd (K * D₀)]
    dsimp only [K, baseExp]
    rw [div_mul_cancel₀ _ hD₀_ne]
    linarith

/-- **Point-mass Dirac obstruction (injective payout dates)**: if the dividend dates
`t_0, \dots, t_N` are distinct (`Function.Injective td`) and some date `t_{i_0} \le T` carries a
nonzero dividend `d_{i_0} \ne 0`, then the unguarded discrete-payout log-utility is unbounded above
over `\Pi = M_{\tilde{G}}^2(\Omega_T)`. -/
theorem dividendDiscountedWealth_unbounded_of_injective_nonzero
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r μ σ c : ℝ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {N : ℕ} (d : Fin (N + 1) → ℝ)
    (td : Fin (N + 1) → ℝ≥0) (htd : Function.Injective td) (T : ℝ≥0)
    {i₀ : Fin (N + 1)} (hi₀_le : td i₀ ≤ T) (hd₀ : d i₀ ≠ 0) (B : ℝ) :
    ∃ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π ∧
      IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
        (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω)) ∧
      B < extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
        (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω)) := by
  refine dividendDiscountedWealth_unbounded_of_nonzero_dividend hW hc hσ0 hσ r μ σ c hx₀ d td T
    ⟨i₀, hi₀_le, ?_⟩ B
  have hsum : (∑ i : Fin (N + 1), if td i = td i₀ then d i else 0) = d i₀ := by
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
    · simp
    · intro i _ hi
      simp [htd.ne hi]
  rwa [hsum]

end ComparativeStaticsAndCorollaries

/-! ### 2. Joint non-vacuity witness for Section 4 hypotheses -/

section NonVacuity

/-- **Joint non-vacuity of Section 3–4 hypotheses**: there exist a nontrivial probability space
`(Ω, ℱ, P)` carrying a continuous filtered Brownian motion `W`, positive volatility bounds
`0 < σMin < σMax`, horizon `0 < T`, market parameters `0 < r < μ`, `c > 0`, `σ > 0`, `x₀ > 0`,
genuinely time-varying bounded strongly predictable coefficients `(μ_tv, c_tv, σ_tv)` with
`0 < ε ≤ σ_tv`, nonzero bounded strongly predictable impulse densities `δ`, and discrete dividend
`(d, td)` jointly instantiating Proposition 3.2 (`sufficient_optimality_condition` and
`log_utility_sufficient_condition_volatility` via symmetric `G`-supermartingales over full
`M_{\tilde{G}}^2(\Omega_T)`), Lemma 4.1 (`hCond`, `SolvesLogUtilityGFBSDE`, eq. `(4.2)`),
Theorem 4.2 (with distinct competitor `π = 0`), Corollary 4.3 (1), Corollary 4.3 (2) (regularized
impulse and discrete-payout models, with strict dividend-date exposure guard for `π = 0`), and
the Dirac point-mass obstruction. -/
theorem logUtility_hypotheses_nonvacuous :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (σMin σMax r μ σ c x₀ : ℝ) (T : ℝ≥0)
      (μ_tv c_tv σ_tv : ℝ≥0 → Ω → ℝ)
      (δ : Fin 1 → ℝ≥0 → Ω → ℝ) (d : Fin 1 → ℝ) (td : Fin 1 → ℝ≥0),
      Nontrivial Ω ∧
      0 < σMin ∧ σMin < σMax ∧ 0 < T ∧ 0 < r ∧ r < μ ∧ 0 < c ∧ 0 < σ ∧ 0 < x₀ ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
      IsStronglyPredictable ℱ μ_tv ∧
      IsStronglyPredictable ℱ c_tv ∧
      IsStronglyPredictable ℱ σ_tv ∧
      (∃ Mμ Mc Mσ ε : ℝ, 0 < ε ∧
        (∀ t ω, |μ_tv t ω| ≤ Mμ) ∧
        (∀ t ω, |c_tv t ω| ≤ Mc) ∧
        (∀ t ω, |σ_tv t ω| ≤ Mσ) ∧
        (∀ t ω, ε ≤ σ_tv t ω)) ∧
      (∀ ω, μ_tv 0 ω ≠ μ_tv T ω ∧ c_tv 0 ω ≠ c_tv T ω ∧ σ_tv 0 ω ≠ σ_tv T ω) ∧
      (∀ i, IsStronglyPredictable ℱ (δ i)) ∧
      (∃ Mδ : Fin 1 → ℝ, ∀ i t ω, |δ i t ω| ≤ Mδ i) ∧
      (∃ t₀ ∈ Set.Ioc (0 : ℝ≥0) T, ∀ ω, δ 0 t₀ ω ≠ 0) ∧
      (∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
        IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
          (fun γ t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
            discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω)) ∧
      (∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
        (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∃ K : ℝ, ∀ t ω, |π γ t ω| ≤ K) →
        IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
          (fun γ t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
            discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω)) ∧
      (let Z_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ :=
          fun γ t ω ↦ x₀ / discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω;
        SolvesLogUtilityGFBSDE hW (volatilityScenarioSet ℱ σMin σMax) r μ σ c x₀ T
          (optimalLogStrategy μ r σ c) Z_star ∧
        (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
          Z_star γ ≡ᵐ[P] girsanovStatePriceProcess hW r μ σ c γ) ∧
        (∀ t ≤ T, ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
          (fun ω ↦ Z_star γ t ω) =ᵐ[P] fun ω ↦
            P[fun ω' ↦ 1 / discountedWealth hW r μ σ c x₀
                (optimalLogStrategy μ r σ c) γ T ω' | ℱ t] ω /
              extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
                (fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀
                  (optimalLogStrategy μ r σ c) γ' T ω'))) ∧
      ((fun _ _ _ ↦ (0 : ℝ)) ≠ optimalLogStrategy (Ω := Ω) μ r σ c ∧
        (∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
          extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
              (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
            extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
              (fun γ ω ↦ Real.log
                (discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ T ω))) ∧
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ (fun _ _ _ ↦ 0) γ T ω)) ≤
          extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log
              (discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ T ω))) ∧
      (∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log
              (timeVaryingDiscountedWealth hW r μ_tv c_tv σ_tv x₀ π γ T ω)) ≤
          extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log
              (timeVaryingDiscountedWealth hW r μ_tv c_tv σ_tv x₀
                (timeVaryingOptimalLogStrategy r μ_tv c_tv σ_tv) γ T ω))) ∧
      (∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log (timeVaryingDiscountedWealth hW r (dividendAdjustedDrift μ d δ)
              (fun _ _ ↦ c) (fun _ _ ↦ σ) x₀ π γ T ω)) ≤
          extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log (timeVaryingDiscountedWealth hW r (dividendAdjustedDrift μ d δ)
              (fun _ _ ↦ c) (fun _ _ ↦ σ) x₀
              (dividendImpulseOptimalLogStrategy μ r σ c d δ) γ T ω))) ∧
      (td 0 ≤ T ∧ d 0 ≠ 0 ∧ Function.Injective td ∧
        (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∀ ω i,
          td i ≤ T → (fun _ _ _ ↦ (0 : ℝ)) γ (td i) ω * d i <
            optimalLogStrategy μ r σ c γ (td i) ω * d i) ∧
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log
              (dividendDiscountedWealth hW r μ σ c x₀ d td (fun _ _ _ ↦ 0) γ T ω)) ≤
          extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log
              (dividendDiscountedWealth hW r μ σ c x₀ d td
                (optimalLogStrategy μ r σ c) γ T ω))) ∧
      (∀ B : ℝ, ∃ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π ∧
        IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω)) ∧
        B < extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (dividendDiscountedWealth hW r μ σ c x₀ d td π γ T ω))) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hNontriv, hcW, _, _⟩ :=
    ProbabilityTheory.exists_locallyBrownianIntegrable_localItoIntegral_self
  have : IsProbabilityMeasure P := hP
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  let μ_tv : ℝ≥0 → Ω → ℝ := fun t _ ↦ if t ≤ 1 / 2 then 2 else 3
  let c_tv : ℝ≥0 → Ω → ℝ := fun t _ ↦ if t ≤ 1 / 2 then 1 else 2
  let σ_tv : ℝ≥0 → Ω → ℝ := fun t _ ↦ if t ≤ 1 / 2 then 1 else 2
  let δ : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ t _ ↦ if t ≤ 1 / 2 then 1 else 0
  let d : Fin 1 → ℝ := fun _ ↦ 1
  let td : Fin 1 → ℝ≥0 := fun _ ↦ 1 / 2
  have hhalf : @MeasurableSet (ℝ≥0 × Ω) ℱ.predictable {p : ℝ≥0 × Ω | p.1 ≤ (1 / 2 : ℝ≥0)} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (measurableSet_Iic (a := (1 / 2 : ℝ≥0))).preimage ℱ.measurable_fst_predictable
  have hμ_pred : IsStronglyPredictable ℱ μ_tv := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.ite hhalf stronglyMeasurable_const stronglyMeasurable_const
  have hc_pred : IsStronglyPredictable ℱ c_tv := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.ite hhalf stronglyMeasurable_const stronglyMeasurable_const
  have hσ_pred : IsStronglyPredictable ℱ σ_tv := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.ite hhalf stronglyMeasurable_const stronglyMeasurable_const
  have hδ_pred : ∀ i, IsStronglyPredictable ℱ (δ i) := fun _ ↦ by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.ite hhalf stronglyMeasurable_const stronglyMeasurable_const
  have hμ_bdd : ∀ t ω, |μ_tv t ω| ≤ (3 : ℝ) := fun t _ ↦ by
    dsimp only [μ_tv]; split_ifs <;> norm_num
  have hc_bdd : ∀ t ω, |c_tv t ω| ≤ (2 : ℝ) := fun t _ ↦ by
    dsimp only [c_tv]; split_ifs <;> norm_num
  have hσ_bdd : ∀ t ω, |σ_tv t ω| ≤ (2 : ℝ) := fun t _ ↦ by
    dsimp only [σ_tv]; split_ifs <;> norm_num
  have hσ_lo : ∀ t ω, (1 : ℝ) ≤ σ_tv t ω := fun t _ ↦ by
    dsimp only [σ_tv]; split_ifs <;> norm_num
  have htv_nonconst : ∀ ω, μ_tv 0 ω ≠ μ_tv (1 : ℝ≥0) ω ∧
      c_tv 0 ω ≠ c_tv (1 : ℝ≥0) ω ∧ σ_tv 0 ω ≠ σ_tv (1 : ℝ≥0) ω := fun _ ↦ by
    dsimp only [μ_tv, c_tv, σ_tv]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have hδ_bdd : ∀ i t ω, |δ i t ω| ≤ (1 : ℝ) := fun _ t _ ↦ by
    dsimp only [δ]; split_ifs <;> norm_num
  have hδ_nz : ∃ t₀ ∈ Set.Ioc (0 : ℝ≥0) (1 : ℝ≥0), ∀ ω, δ 0 t₀ ω ≠ 0 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ↦ by dsimp only [δ]; norm_num⟩
  have hπ_opt := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := 2)
    (by norm_num : (0 : ℝ) < 1) 2 1 1 1 (1 : ℝ≥0)
  have hRatioSuper : ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ 1 2) (1 : ℝ≥0) π →
      IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ 1 2) 1
        (fun γ t ω ↦ discountedWealth hW 1 2 1 1 1 π γ t ω /
          discountedWealth hW 1 2 1 1 1 (optimalLogStrategy 2 1 1 1) γ t ω) :=
    fun _ hπ ↦ discountedWealth_div_optimalLogStrategy_isSymmetricGSupermartingale hW hc
      (by norm_num : (0 : ℝ) < 1) 1 2 (by norm_num : (1 : ℝ) ≠ 0) 1
      (by norm_num : (0 : ℝ) < 1) hπ
  have hCond : ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ 1 2) (1 : ℝ≥0) π →
      (∀ γ ∈ volatilityScenarioSet ℱ 1 2, ∃ K : ℝ, ∀ t ω, |π γ t ω| ≤ K) →
      IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ 1 2) 1
        (fun γ t ω ↦ discountedWealth hW 1 2 1 1 1 π γ t ω /
          discountedWealth hW 1 2 1 1 1 (optimalLogStrategy 2 1 1 1) γ t ω) :=
    fun _ hπ hπ_bdd ↦ discountedWealth_div_optimalLogStrategy_isSymmetricGMartingale hW hc
      (by norm_num : (0 : ℝ) < 1) 1 2 (by norm_num : (1 : ℝ) ≠ 0) 1
      (by norm_num : (0 : ℝ) < 1) hπ hπ_bdd
  have hgfbsde := log_utility_gfbsde_of_symmetricGMartingale_ratio hW hc
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) 1 2
    (by norm_num : (1 : ℝ) ≠ 0) 1 (by norm_num : (0 : ℝ) < 1) (1 : ℝ≥0) hπ_opt hCond
  have hZ : ∀ t ≤ (1 : ℝ≥0), ∀ γ ∈ volatilityScenarioSet ℱ 1 2,
      (fun ω ↦ 1 / discountedWealth hW 1 2 1 1 1 (optimalLogStrategy 2 1 1 1) γ t ω) =ᵐ[P]
        fun ω ↦ P[fun ω' ↦ 1 / discountedWealth hW 1 2 1 1 1
            (optimalLogStrategy 2 1 1 1) γ 1 ω' | ℱ t] ω /
          extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
            (fun γ' ω' ↦ 1 / discountedWealth hW 1 2 1 1 1
              (optimalLogStrategy 2 1 1 1) γ' 1 ω') :=
    fun t ht γ hγ ↦ statePrice_eq_condExp_div_lowerExp hW hc
      (by norm_num : (1 : ℝ) ≤ 2) 1 2 1 1 (by norm_num : (0 : ℝ) < 1) ht hπ_opt hCond hγ
  have hopt_pos : ∀ γ ∈ volatilityScenarioSet ℱ 1 2, ∀ t ω,
      0 < optimalLogStrategy 2 1 1 1 γ t ω := by
    intro γ hγ t ω
    have hρ : 0 < conjVarianceProcess γ t ω :=
      conjVarianceProcess_pos (by norm_num : (0 : ℝ) < 1)
        (mem_volatilityScenarioSet_iff.mp hγ) t ω
    rw [optimalLogStrategy_apply]
    positivity
  have hne_zero : (fun _ _ _ ↦ (0 : ℝ)) ≠ optimalLogStrategy (Ω := Ω) 2 1 1 1 := by
    intro heq
    have hω₀ : Nonempty Ω := hNontriv.to_nonempty
    let ω₀ : Ω := Classical.arbitrary Ω
    have hγ₀ : (fun _ _ ↦ (1 : ℝ)) ∈ volatilityScenarioSet ℱ 1 2 :=
      mem_volatilityScenarioSet_iff.mpr
        (isVolatilityScenario_const ℱ ⟨le_rfl, by norm_num⟩)
    have hpos := hopt_pos (fun _ _ ↦ 1) hγ₀ 0 ω₀
    have h0 := congrFun (congrFun (congrFun heq (fun _ _ ↦ 1)) 0) ω₀
    linarith
  have hopt := log_utility_sufficient_condition_volatility hW hc (by norm_num : (1 : ℝ) ≤ 2)
    1 2 1 1 (by norm_num : (0 : ℝ) < 1) hπ_opt hRatioSuper
  have hdiv_lt : ∀ γ ∈ volatilityScenarioSet ℱ 1 2, ∀ ω (i : Fin 1),
      td i ≤ (1 : ℝ≥0) → (fun _ _ _ ↦ (0 : ℝ)) γ (td i) ω * d i <
        optimalLogStrategy 2 1 1 1 γ (td i) ω * d i :=
    fun γ hγ ω i _ ↦ by simpa [d] using hopt_pos γ hγ (td i) ω
  have hdiv_opt := dividendOptimalLogStrategy_is_optimal hW hc (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 2) 1 2 (by norm_num : (1 : ℝ) ≠ 0) 1 (by norm_num : (0 : ℝ) < 1)
    d td (1 : ℝ≥0)
  have h0_div : IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ 1 2)
      (fun γ ω ↦ ∑ i : Fin 1, if td i ≤ (1 : ℝ≥0) then (0 : ℝ) * d i else 0) :=
    isScenarioIntegrableBdd_sum_ite_mul_of_bdd (ℱ := ℱ) (P := P)
      (p := fun _ _ _ ↦ (0 : ℝ)) (fun _ _ ↦ stronglyMeasurable_const) 0
      (fun _ _ _ _ ↦ by simp) (fun i ↦ td i ≤ (1 : ℝ≥0)) d td
  have htd_inj : Function.Injective td := fun i j _ ↦ Subsingleton.elim i j
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, 1, 2, 1, 2, 1, 1, 1, 1, μ_tv, c_tv, σ_tv, δ, d, td,
    hNontriv, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hc,
    hμ_pred, hc_pred, hσ_pred, ⟨3, 2, 2, 1, by norm_num, hμ_bdd, hc_bdd, hσ_bdd, hσ_lo⟩,
    htv_nonconst, hδ_pred, ⟨fun _ ↦ 1, hδ_bdd⟩, hδ_nz,
    hRatioSuper, hCond,
    ⟨hgfbsde.1, hgfbsde.2.1, hZ⟩,
    ⟨hne_zero, hopt, hopt (fun _ _ _ ↦ 0) (isAdmissibleStrategy_const ℱ P _ (1 : ℝ≥0) 0)⟩,
    timeVaryingOptimalLogStrategy_is_optimal hW hc (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 2) 1 hμ_pred hc_pred hσ_pred (by norm_num : (0 : ℝ) < 1)
      hμ_bdd hc_bdd hσ_bdd hσ_lo (by norm_num : (0 : ℝ) < 1) (1 : ℝ≥0),
    dividendImpulseOptimalLogStrategy_is_optimal hW hc (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 2) 1 2 (by norm_num : (1 : ℝ) ≠ 0) 1 d hδ_pred hδ_bdd
      (by norm_num : (0 : ℝ) < 1) (1 : ℝ≥0),
    ⟨by norm_num [td], by norm_num [d], htd_inj, hdiv_lt,
      hdiv_opt (fun _ _ _ ↦ 0) (isAdmissibleStrategy_const ℱ P _ (1 : ℝ≥0) 0) h0_div
        (fun γ hγ ω i htd ↦ (hdiv_lt γ hγ ω i htd).le)⟩,
    fun B ↦ dividendDiscountedWealth_unbounded_of_injective_nonzero hW hc
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) 1 2 1 1
      (by norm_num : (0 : ℝ) < 1) d td htd_inj (1 : ℝ≥0) (i₀ := 0)
      (by norm_num [td]) (by norm_num [d]) B⟩

end NonVacuity

end Papers.arxiv_2206_05991
