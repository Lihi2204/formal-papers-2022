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

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE

/-!
# Stochastic Interest Rate Generalization (Dothan Bond Model)

This module formalizes Section 5 of Chen–Song–Wang–Yuan (`arXiv:2206.05991`): G-utility
maximization when both the bond `\tilde{R}_t = D_t` (Dothan model) and the stock `S_t` are
exposed to `G`-Brownian volatility uncertainty.

## Main declarations

* `Papers.«arxiv-2206.05991».stochasticBondPrice`,
  `Papers.«arxiv-2206.05991».stochasticInterestWealth`: Dothan stochastic bond price `D_t` and
  portfolio wealth process `\tilde{X}_t^{x_0, \pi}`.
* `Papers.«arxiv-2206.05991».isScenarioIntegrableBdd_log_stochasticInterestWealth`,
  `Papers.«arxiv-2206.05991».stochastic_interest_sufficient_condition`,
  `Papers.«arxiv-2206.05991».stochastic_interest_log_sufficient_condition`: scenario
  integrability and Proposition 5.1 sufficient condition for optimality in the stochastic
  interest rate market.
* `Papers.«arxiv-2206.05991».stochasticInterestStatePriceProcess`,
  `Papers.«arxiv-2206.05991».stochasticInterestStatePriceProcess_sde_indist`,
  `Papers.«arxiv-2206.05991».stochasticInterestAuxiliaryBSDE`: Step 1 `G`-FBSDE state-price
  density `\tilde{Z}_t^*` and Step 2 auxiliary BSDE process `N_t`.
* `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy`,
  `Papers.«arxiv-2206.05991».isAdmissibleStrategy_stochasticInterestOptimalStrategy`,
  `Papers.«arxiv-2206.05991».stochasticInterestWealth_div_optimal_indist`,
  `Papers.«arxiv-2206.05991».stochasticInterestWealth_div_optimal_isSymmetricGSupermartingale`,
  `Papers.«arxiv-2206.05991».stochasticInterestWealth_div_optimal_isSymmetricGMartingale`,
  `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy_is_optimal`: explicit optimal
  strategy `\pi_t^* = \big(\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} - \sigma_r\big) /
  (\sigma - \sigma_r)` and Theorem 5.2 of `arXiv:2206.05991`.
* `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy_zero_sigma_r`,
  `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy_short_iff`,
  `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy_long_iff`,
  `Papers.«arxiv-2206.05991».stochasticInterest_hypotheses_nonvacuous`: deterministic-rate
  degeneration, long/short position characterization, and joint non-vacuity witness.

## Source correspondence

* `main.tex`: Section 5 (eqs. (5.1)–(5.10), Proposition 5.1, Theorem 5.2, and scenario analysis
  (1)–(2)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_05991

/-! ### 1. Dothan stochastic bond, wealth process, and Proposition 5.1 sufficient condition -/

section StochasticInterestModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Dothan stochastic bond price process
`\tilde{R}_t = D_t = \exp(r t + \sigma_r B_t - \frac{1}{2}\sigma_r^2 \langle B \rangle_t)`
solving `d\tilde{R}_t = \tilde{R}_t (r dt + \sigma_r dB_t)` (Section 5 of `arXiv:2206.05991`). -/
def stochasticBondPrice (hW : IsFilteredPreBrownianReal ℱ W P) (r σr : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (r * (t : ℝ) + σr * gBrownian hW γ t ω -
    (1 / 2) * σr ^ 2 * gBrownianQuadVar γ t ω)

/-- Pointwise evaluation of `stochasticBondPrice`. -/
theorem stochasticBondPrice_apply (hW : IsFilteredPreBrownianReal ℱ W P) (r σr : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stochasticBondPrice hW r σr γ t ω =
      Real.exp (r * (t : ℝ) + σr * gBrownian hW γ t ω -
        (1 / 2) * σr ^ 2 * gBrownianQuadVar γ t ω) := by rfl

/-- Strict positivity `D_t > 0` of the stochastic bond price. -/
theorem stochasticBondPrice_pos (hW : IsFilteredPreBrownianReal ℱ W P) (r σr : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < stochasticBondPrice hW r σr γ t ω :=
  Real.exp_pos _

/-- Portfolio wealth process `\tilde{X}_t^{x_0, \pi}` in the stochastic interest rate market
(Section 5, eq. (5.1) of `arXiv:2206.05991v1`). -/
def stochasticInterestWealth (hW : IsFilteredPreBrownianReal ℱ W P) (r σr μ σ c x₀ : ℝ)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ * stochasticBondPrice hW r σr γ t ω *
    Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ π γ s ω' * (σ - σr) * γ s ω') t ω -
      ∫ s in Set.Ioc 0 t,
        ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) - c * π γ s ω) *
          (γ s ω) ^ 2 ∂nnvolume)

/-- Pointwise evaluation of `stochasticInterestWealth`. -/
theorem stochasticInterestWealth_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (r σr μ σ c x₀ : ℝ) (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω =
      x₀ * stochasticBondPrice hW r σr γ t ω *
        Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
          hW.localItoIntegral (fun s ω' ↦ π γ s ω' * (σ - σr) * γ s ω') t ω -
          ∫ s in Set.Ioc 0 t,
            ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
              c * π γ s ω) * (γ s ω) ^ 2 ∂nnvolume) := by rfl

/-- Strict positivity `\tilde{X}_t^{x_0, \pi} > 0` whenever `x_0 > 0`. -/
theorem stochasticInterestWealth_pos (hW : IsFilteredPreBrownianReal ℱ W P) (r σr μ σ c : ℝ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω :=
  mul_pos (mul_pos hx₀ (stochasticBondPrice_pos hW r σr γ t ω)) (Real.exp_pos _)

/-- **Sufficient optimality condition in the stochastic interest rate model**
(Proposition 5.1 of `arXiv:2206.05991v1`, sharpened to symmetric `G`-supermartingales). -/
theorem stochastic_interest_sufficient_condition (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {U U' : ℝ → ℝ} (hU : IsConcaveOnPos U U') (r σr μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {T : ℝ≥0} {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ P Γ T π_star) (m₀ : ℝ)
    (hMartStar : ∃ M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ,
      IsSymmetricGMartingaleFrom ℱ P Γ m₀ M ∧
      ∀ γ ∈ Γ, ∀ ω, M γ T ω =
        U' (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) *
          stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω)
    (hSuper : ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      ∃ M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ,
        IsSymmetricGSupermartingaleFrom ℱ P Γ m₀ M ∧
        ∀ γ ∈ Γ, ∀ ω, M γ T ω =
          U' (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) *
            stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)
    (hBdd : ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      IsScenarioIntegrableBdd P Γ
        (fun γ ω ↦ U (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω))) :
    ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      extendedLowerExp P Γ
          (fun γ ω ↦ U (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P Γ
          (fun γ ω ↦ U (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω)) := by
  intro π hπ
  obtain ⟨M_star, hM_star, hM_star_eq⟩ := hMartStar
  obtain ⟨M_pi, hM_pi, hM_pi_eq⟩ := hSuper π hπ
  refine extendedLowerExp_le_of_integral_le hΓ (hBdd π hπ) fun γ hγ ↦ ?_
  have hU_pi : Integrable (fun ω ↦ U (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) P :=
    (isScenarioIntegrableBdd_iff.mp (hBdd π hπ)).1 γ hγ
  have hU_star :
      Integrable (fun ω ↦ U (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω)) P :=
    (isScenarioIntegrableBdd_iff.mp (hBdd π_star hπ_star)).1 γ hγ
  obtain ⟨hInt_star, hEq_star⟩ := hM_star.integral_eq hγ T
  obtain ⟨hInt_pi, hLe_pi⟩ := hM_pi.integral_le hγ T
  have hpoint : ∀ ω,
      U (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω) -
          U (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) ≤
        M_pi γ T ω - M_star γ T ω := by
    intro ω
    have hx := stochasticInterestWealth_pos hW r σr μ σ c hx₀ π_star γ T ω
    have hy := stochasticInterestWealth_pos hW r σr μ σ c hx₀ π γ T ω
    have h := isConcaveOnPos_iff.mp hU hx hy
    rw [hM_pi_eq γ hγ ω, hM_star_eq γ hγ ω]
    linarith
  have hint := integral_mono (hU_pi.sub hU_star) (hInt_pi.sub hInt_star) hpoint
  dsimp only [Pi.sub_apply] at hint
  rw [integral_sub hU_pi hU_star, integral_sub hInt_pi hInt_star, hEq_star] at hint
  linarith

private lemma volatilityScenarioSet_bdd (σMin σMax : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M := by
  refine ⟨max |σMin| |σMax|, le_trans (abs_nonneg _) (le_max_left _ _), fun γ hγ ↦ ?_⟩
  rw [mem_volatilityScenarioSet_iff] at hγ
  refine ⟨hγ.isStronglyPredictable, fun t ω ↦ ?_⟩
  exact abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc t ω).1),
      (hγ.mem_Icc t ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma integral_log_stochasticInterestWealth_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {M : ℝ} (_hM0 : 0 ≤ M)
    (hΓ : ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r σr μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {γ : ℝ≥0 → Ω → ℝ} (hγΓ : γ ∈ Γ) (T : ℝ≥0)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ P Γ T π) :
    let b : ℝ≥0 → Ω → ℝ := fun s ω ↦
      π γ s ω * (μ - r) -
        ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 +
          π γ s ω * σr * (σ - σr) - c * π γ s ω) * (γ s ω) ^ 2
    Integrable (fun ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) P ∧
      Integrable (Function.uncurry b) ((timeMeasure T).prod P) ∧
      ∫ ω, Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω) ∂P =
        Real.log x₀ + r * (T : ℝ) + ∫ p, b p.1 p.2 ∂((timeMeasure T).prod P) := by
  let b : ℝ≥0 → Ω → ℝ := fun s ω ↦
    π γ s ω * (μ - r) -
      ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 +
        π γ s ω * σr * (σ - σr) - c * π γ s ω) * (γ s ω) ^ 2
  have hmem : MemLp (Function.uncurry (π γ)) 2 ((timeMeasure T).prod P) := by
    have h := ((isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ).memLp T
    rwa [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h
  have hint_pi : Integrable (Function.uncurry (π γ)) ((timeMeasure T).prod P) :=
    hmem.integrable one_le_two
  have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (π γ p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
    hmem.integrable_sq
  have hsm_b : StronglyMeasurable (Function.uncurry b) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hπ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ π γ p.1 p.2) :=
      ((isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ).isStronglyPredictable
    have hγ' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) := (hΓ γ hγΓ).1
    have hp : StronglyMeasurable[ℱ.predictable] (Function.uncurry b) :=
      (hπ'.mul stronglyMeasurable_const).sub
        (((((stronglyMeasurable_const.add
          ((stronglyMeasurable_const.mul (hπ'.pow 2)).mul stronglyMeasurable_const)).add
          ((hπ'.mul stronglyMeasurable_const).mul stronglyMeasurable_const)).sub
          (stronglyMeasurable_const.mul hπ'))).mul (hγ'.pow 2))
    exact hp.mono ℱ.predictable_le_prod
  let C₀ : ℝ := (1 / 2) * σr ^ 2 * M ^ 2
  let C₁ : ℝ := |μ - r| + (|σr| * |σ - σr| + |c|) * M ^ 2
  let C₂ : ℝ := (1 / 2) * (σ - σr) ^ 2 * M ^ 2
  have hb_int_prod : Integrable (Function.uncurry b) ((timeMeasure T).prod P) := by
    refine Integrable.mono'
      ((integrable_const C₀).add ((hint_pi.norm.const_mul C₁).add (hint_sq.norm.const_mul C₂)))
      hsm_b.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hγp : (γ p.1 p.2) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (γ p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγΓ).2 p.1 p.2) 2
    rw [Real.norm_eq_abs, Pi.add_apply, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_pow, sq_abs]
    dsimp only [b, Function.uncurry]
    have hsub :
        |((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
            π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2| ≤
          C₀ + (|σr| * |σ - σr| + |c|) * M ^ 2 * |π γ p.1 p.2| + C₂ * (π γ p.1 p.2) ^ 2 := by
      rw [abs_mul, abs_sq]
      refine (mul_le_mul (abs_sub
          ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
            π γ p.1 p.2 * σr * (σ - σr)) (c * π γ p.1 p.2))
        hγp (sq_nonneg _) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        (sq_nonneg M)).trans ?_
      simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      dsimp only [C₀, C₂]; ring_nf; exact le_rfl
    calc |π γ p.1 p.2 * (μ - r) -
            ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
              π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2|
        ≤ |π γ p.1 p.2 * (μ - r)| +
            |((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
              π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2| :=
          abs_sub _ _
      _ ≤ |μ - r| * |π γ p.1 p.2| +
            (C₀ + (|σr| * |σ - σr| + |c|) * M ^ 2 * |π γ p.1 p.2| + C₂ * (π γ p.1 p.2) ^ 2) := by
          rw [abs_mul, mul_comm |μ - r|]; exact add_le_add le_rfl hsub
      _ = C₀ + (C₁ * |π γ p.1 p.2| + C₂ * (π γ p.1 p.2) ^ 2) := by
          dsimp only [C₁]; ring
  let D : Ω → ℝ := fun ω ↦ Real.log x₀ + r * (T : ℝ) + ∫ s in Set.Ioc 0 T, b s ω ∂nnvolume
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * (σ - σr) * γ s ω
  have hlog_ae :
      (fun ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) =ᵐ[P]
        fun ω ↦ D ω + (σr * hW.localItoIntegral γ T ω + hW.localItoIntegral H₂ T ω) := by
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
    have hsm_γ : StronglyMeasurable (fun s ↦ γ s ω) :=
      (((hΓ γ hγΓ).1.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have hq_int : IntegrableOn (fun s ↦ (γ s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
      refine Integrable.mono' (integrable_const (M ^ 2))
        (hsm_γ.aestronglyMeasurable.pow 2) (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγΓ).2 s ω) 2
    have h1 : IntegrableOn (fun s ↦ π γ s ω * (μ - r)) (Set.Ioc 0 T) nnvolume :=
      hint_p.mul_const (μ - r)
    have h2 : IntegrableOn (fun s ↦
        ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
          c * π γ s ω) * (γ s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
      have hsm2 : AEStronglyMeasurable (fun s ↦
          ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
            c * π γ s ω) * (γ s ω) ^ 2) (nnvolume.restrict (Set.Ioc 0 T)) :=
        ((((hint_psq.aestronglyMeasurable.const_mul (1 / 2)).mul_const ((σ - σr) ^ 2)).add
          ((hint_p.aestronglyMeasurable.mul_const σr).mul_const (σ - σr))).sub
          (hint_p.aestronglyMeasurable.const_mul c)).mul
          (hsm_γ.aestronglyMeasurable.pow 2)
      refine Integrable.mono'
        ((hint_psq.norm.const_mul ((1 / 2) * (σ - σr) ^ 2 * M ^ 2)).add
          (hint_p.norm.const_mul ((|σr| * |σ - σr| + |c|) * M ^ 2)))
        hsm2 (.of_forall fun s ↦ ?_)
      have hγs : (γ s ω) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (γ s ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγΓ).2 s ω) 2
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq]
      refine (mul_le_mul (abs_sub
          ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr))
          (c * π γ s ω)) hγs (sq_nonneg _) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (add_le_add (abs_add_le _ _) le_rfl) (sq_nonneg M)).trans ?_
      simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring_nf; exact le_rfl
    have hq_scaled : IntegrableOn (fun s ↦ (1 / 2) * σr ^ 2 * (γ s ω) ^ 2)
        (Set.Ioc 0 T) nnvolume :=
      hq_int.const_mul _
    rw [stochasticInterestWealth, stochasticBondPrice,
      Real.log_mul (mul_pos hx₀ (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      gBrownian_apply, gBrownianQuadVar_apply]
    dsimp only [D, H₂]
    have hsplit : (fun s ↦ b s ω) = fun s ↦
        π γ s ω * (μ - r) -
          ((1 / 2) * σr ^ 2 * (γ s ω) ^ 2 +
            ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
              c * π γ s ω) * (γ s ω) ^ 2) := by
      ext s; dsimp only [b]; ring
    have hadd_i := integral_add hq_scaled h2
    have hsub_i := integral_sub h1 (hq_scaled.add h2)
    simp only [Pi.add_apply] at hadd_i hsub_i
    rw [hsplit, hsub_i, hadd_i, integral_const_mul]
    ring
  have hD_int : Integrable D P := by
    have hfub : Integrable (fun ω ↦ ∫ s, b s ω ∂(timeMeasure T)) P :=
      hb_int_prod.integral_prod_right
    rw [timeMeasure_def, ← nnvolume_def] at hfub
    exact (integrable_const (Real.log x₀ + r * (T : ℝ))).add hfub
  have hγ_bi : BrownianIntegrable ℱ P γ :=
    ⟨(hΓ γ hγΓ).1, fun _ ↦
      MemLp.of_bound ((hΓ γ hγΓ).1.mono ℱ.predictable_le_prod).aestronglyMeasurable M
        (.of_forall fun p ↦ by
          simpa [Real.norm_eq_abs, Function.uncurry] using (hΓ γ hγΓ).2 p.1 p.2)⟩
  have hH₂_bi : BrownianIntegrable ℱ P H₂ := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * (σ - σr)) := by
      simpa only [mul_comm (σ - σr)] using
        ((isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ).const_mul (σ - σr)
    exact h1.mul_of_bound (hΓ γ hγΓ).1 M fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact (hΓ γ hγΓ).2 s ω
  have hind₁ := (hW.localItoIntegral_eq_itoIntegral_indist hc hγ_bi).ae_eq_eval T
  have hind₂ := (hW.localItoIntegral_eq_itoIntegral_indist hc hH₂_bi).ae_eq_eval T
  have hI₁_int : Integrable (fun ω ↦ σr * hW.localItoIntegral γ T ω) P :=
    (((hW.memLp_itoIntegral hc hγ_bi T).integrable one_le_two).congr hind₁.symm).const_mul σr
  have hI₂_int : Integrable (hW.localItoIntegral H₂ T) P :=
    ((hW.memLp_itoIntegral hc hH₂_bi T).integrable one_le_two).congr hind₂.symm
  have hI₁_zero : ∫ ω, σr * hW.localItoIntegral γ T ω ∂P = 0 := by
    rw [integral_const_mul, integral_congr_ae hind₁, hW.integral_itoIntegral_eq_zero hc hγ_bi T,
      mul_zero]
  have hI₂_zero : ∫ ω, hW.localItoIntegral H₂ T ω ∂P = 0 := by
    rw [integral_congr_ae hind₂, hW.integral_itoIntegral_eq_zero hc hH₂_bi T]
  have hfub_eq : ∫ ω, (∫ s in Set.Ioc 0 T, b s ω ∂nnvolume) ∂P =
      ∫ p, b p.1 p.2 ∂((timeMeasure T).prod P) := by
    have h := (integral_prod_symm (fun p : ℝ≥0 × Ω ↦ b p.1 p.2) hb_int_prod).symm
    conv_lhs at h => rw [timeMeasure_def, ← nnvolume_def]
    exact h
  have hfub_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, b s ω ∂nnvolume) P := by
    have hfub := hb_int_prod.integral_prod_right
    rwa [timeMeasure_def, ← nnvolume_def] at hfub
  refine ⟨(hD_int.add (hI₁_int.add hI₂_int)).congr hlog_ae.symm, hb_int_prod, ?_⟩
  have hI_sum : Integrable (fun ω ↦ σr * hW.localItoIntegral γ T ω + hW.localItoIntegral H₂ T ω)
      P := hI₁_int.add hI₂_int
  have hI_add : ∫ ω, (σr * hW.localItoIntegral γ T ω + hW.localItoIntegral H₂ T ω) ∂P =
      (∫ ω, σr * hW.localItoIntegral γ T ω ∂P) + ∫ ω, hW.localItoIntegral H₂ T ω ∂P :=
    integral_add hI₁_int hI₂_int
  rw [integral_congr_ae hlog_ae, integral_add hD_int hI_sum, hI_add, hI₁_zero, hI₂_zero,
    add_zero, add_zero]
  rw [show D = fun ω ↦ Real.log x₀ + r * (T : ℝ) + ∫ s in Set.Ioc 0 T, b s ω ∂nnvolume from rfl,
    integral_add (integrable_const _) hfub_int, integral_const, probReal_univ, one_smul, hfub_eq]

/-- Log wealth `\ln \tilde{X}_T^{x_0, \pi}` in the stochastic interest rate model satisfies
`IsScenarioIntegrableBdd` for every admissible strategy `\pi \in M_{\tilde{G}}^2(\Omega_T)`
whenever the scenario set `\Gamma` is uniformly bounded and strongly predictable. -/
theorem isScenarioIntegrableBdd_log_stochasticInterestWealth
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)}
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r σr μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ P Γ T π) :
    IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) := by
  obtain ⟨M, hM0, hΓ⟩ := hΓ_bdd
  obtain ⟨C₂, hC₂⟩ := (isAdmissibleStrategy_iff.mp hπ).2
  let A : ℝ := |μ - r| + ((1 / 2) * σr ^ 2 + |σr| * |σ - σr| + |c|) * M ^ 2
  let B : ℝ := |μ - r| + ((1 / 2) * (σ - σr) ^ 2 + |σr| * |σ - σr| + |c|) * M ^ 2
  let C : ℝ := |Real.log x₀ + r * (T : ℝ)| + A * (T : ℝ) + B * C₂
  have hmeas_vol : ((timeMeasure T).prod P).real Set.univ = (T : ℝ) := by
    rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ,
      mul_one, ENNReal.coe_toReal]
  have h_all : ∀ γ ∈ Γ,
      Integrable (fun ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) P ∧
        |∫ ω, Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω) ∂P| ≤ C := by
    intro γ hγ
    obtain ⟨hint_log, hb_int_prod, heq⟩ :=
      integral_log_stochasticInterestWealth_eq hW hc hM0 hΓ r σr μ σ c hx₀ hγ T hπ
    refine ⟨hint_log, ?_⟩
    rw [heq]
    have hmem : MemLp (Function.uncurry (π γ)) 2 ((timeMeasure T).prod P) := by
      have h := ((isAdmissibleStrategy_iff.mp hπ).1 γ hγ).memLp T
      rwa [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h
    have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (π γ p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
      hmem.integrable_sq
    have hL2_le : ∫ p, (π γ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₂ := hC₂ ⟨γ, hγ, rfl⟩
    have hb_bound :
        |∫ p, (π γ p.1 p.2 * (μ - r) -
          ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
            π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2)
          ∂((timeMeasure T).prod P)| ≤ A * (T : ℝ) + B * C₂ := by
      have hnorm_le :
          ‖∫ p, (π γ p.1 p.2 * (μ - r) -
            ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
              π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2)
            ∂((timeMeasure T).prod P)‖ ≤
          ∫ p, (A + B * (π γ p.1 p.2) ^ 2) ∂((timeMeasure T).prod P) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono hb_int_prod.norm
          ((integrable_const A).add (hint_sq.const_mul B)) fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        have hlin : |π γ p.1 p.2| ≤ 1 + (π γ p.1 p.2) ^ 2 := by
          nlinarith [sq_nonneg (|π γ p.1 p.2| - 1), sq_abs (π γ p.1 p.2)]
        have hγp : (γ p.1 p.2) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (γ p.1 p.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγ).2 p.1 p.2) 2
        have hsub :
            |((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
                π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2| ≤
              ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
                (1 + (π γ p.1 p.2) ^ 2) * (|σr| * |σ - σr| + |c|)) * M ^ 2 := by
          rw [abs_mul, abs_sq]
          refine mul_le_mul ?_ hγp (sq_nonneg _) (by positivity)
          refine (abs_sub ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
            π γ p.1 p.2 * σr * (σ - σr)) (c * π γ p.1 p.2)).trans ?_
          refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
            le_rfl).trans ?_
          simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hlin_mul := mul_le_mul_of_nonneg_right hlin
            (by positivity : 0 ≤ |σr| * |σ - σr| + |c|)
          linarith
        calc |π γ p.1 p.2 * (μ - r) -
                ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
                  π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2|
            ≤ |π γ p.1 p.2 * (μ - r)| +
                |((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
                  π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2| :=
              abs_sub _ _
          _ ≤ (1 + (π γ p.1 p.2) ^ 2) * |μ - r| +
                ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
                  (1 + (π γ p.1 p.2) ^ 2) * (|σr| * |σ - σr| + |c|)) * M ^ 2 := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_right hlin (abs_nonneg _)) hsub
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

/-- Log-utility specialization of Proposition 5.1 (sharpened to symmetric `G`-supermartingales),
with scenario integrability and boundedness deduced from the uniform scenario bound `hΓ_bdd`
and strategy admissibility. -/
theorem stochastic_interest_log_sufficient_condition (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r σr μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ P Γ T π_star)
    (hRatioSuper : ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      IsSymmetricGSupermartingaleFrom ℱ P Γ 1 (fun γ t ω ↦
        stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
          stochasticInterestWealth hW r σr μ σ c x₀ π_star γ t ω)) :
    ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      extendedLowerExp P Γ
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P Γ
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω)) := by
  refine stochastic_interest_sufficient_condition hW hΓ real_log_isConcaveOnPos
    r σr μ σ c hx₀ hπ_star 1
    ⟨fun _ _ _ ↦ 1,
      isSymmetricGMartingaleFrom_iff.mpr
        ⟨isSymmetricGMartingale_iff.mpr fun _ _ ↦ martingale_const ℱ P (1 : ℝ),
          fun _ _ ↦ .of_forall fun _ ↦ rfl⟩,
      fun γ _ ω ↦ by
        simp [(stochasticInterestWealth_pos hW r σr μ σ c hx₀ π_star γ T ω).ne']⟩
    (fun π hπ ↦ ⟨_, hRatioSuper π hπ, fun γ _ ω ↦ by ring⟩)
    (fun _ hπ ↦ isScenarioIntegrableBdd_log_stochasticInterestWealth hW hc hΓ_bdd
      r σr μ σ c hx₀ hπ)

end StochasticInterestModel

/-! ### 2. G-FBSDE state-price density, auxiliary BSDE, and Theorem 5.2 -/

section StochasticInterestOptimal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- State-price density `\tilde{Z}_t^*` in the stochastic interest rate model (Step 1,
eq. (5.6) and the following G-FBSDE display of `arXiv:2206.05991v1`):
`d\tilde{Z}_t^* = -\frac{c + \sigma_r(\sigma_r - \sigma)}{\sigma - \sigma_r} \tilde{Z}_t^* dB_t
- \frac{\mu - r}{\sigma - \sigma_r} \tilde{Z}_t^* d\tilde{B}_t`. -/
def stochasticInterestStatePriceProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (r σr μ σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  hW.stochasticExp (fun s ω ↦
    -((c + σr * (σr - σ)) / (σ - σr)) * γ s ω - ((μ - r) / (σ - σr)) * (γ s ω)⁻¹)

/-- Pointwise evaluation of `stochasticInterestStatePriceProcess`. -/
theorem stochasticInterestStatePriceProcess_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (r σr μ σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stochasticInterestStatePriceProcess hW r σr μ σ c γ t ω =
      hW.stochasticExp (fun s ω' ↦
        -((c + σr * (σr - σ)) / (σ - σr)) * γ s ω' - ((μ - r) / (σ - σr)) * (γ s ω')⁻¹)
        t ω := by rfl

/-- Backward linear G-SDE (eq. (5.6)) satisfied by `\tilde{Z}_t^*`. -/
theorem stochasticInterestStatePriceProcess_sde_indist
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r σr μ σ c : ℝ) :
    stochasticInterestStatePriceProcess hW r σr μ σ c γ ≡ᵐ[P]
      fun t ω ↦ 1 + hW.localItoIntegral
        (fun s ω' ↦ stochasticInterestStatePriceProcess hW r σr μ σ c γ s ω' *
          (-((c + σr * (σr - σ)) / (σ - σr)) * γ s ω' -
            ((μ - r) / (σ - σr)) * (γ s ω')⁻¹)) t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ := -((c + σr * (σr - σ)) / (σ - σr))
  let b : ℝ := -((μ - r) / (σ - σr))
  have hinv : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω)⁻¹) := by
    change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
    exact (hγ.isStronglyPredictable.measurable.inv).stronglyMeasurable
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ a * γ s ω - (-b) * (γ s ω)⁻¹) :=
    (stronglyMeasurable_const.mul hγ.isStronglyPredictable).sub
      (stronglyMeasurable_const.mul hinv)
  have hbdd : ∀ t ω, |a * γ t ω - (-b) * (γ t ω)⁻¹| ≤
      |a| * max |σMin| |σMax| + |-b| * σMin⁻¹ := by
    intro t ω
    have hpos : 0 < γ t ω := lt_of_lt_of_le hσ0 (hγ.mem_Icc t ω).1
    have hγb : |γ t ω| ≤ max |σMin| |σMax| :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc t ω).1),
        (hγ.mem_Icc t ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hinvb : |(γ t ω)⁻¹| ≤ σMin⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hpos)]; exact inv_anti₀ hσ0 (hγ.mem_Icc t ω).1
    calc |a * γ t ω - (-b) * (γ t ω)⁻¹|
        ≤ |a * γ t ω| + |(-b) * (γ t ω)⁻¹| := abs_sub _ _
      _ = |a| * |γ t ω| + |-b| * |(γ t ω)⁻¹| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * max |σMin| |σMax| + |-b| * σMin⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left hγb (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hinvb (abs_nonneg _))
  simpa [stochasticInterestStatePriceProcess, a, b, sub_eq_add_neg] using
    hW.stochasticExp_eq_one_add_localItoIntegral_indist hc
      (locallyBrownianIntegrable_of_bdd hpred hbdd)

/-- **Explicit optimal strategy in the stochastic interest rate model**
(Theorem 5.2, eq. (5.10) of `arXiv:2206.05991v1`):
`\pi_t^* = \big(\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} - \sigma_r\big) /
(\sigma - \sigma_r)`. -/
def stochasticInterestOptimalStrategy (μ r σ σr c : ℝ) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (((μ - r) * conjVarianceProcess γ t ω + c) / (σ - σr) - σr) / (σ - σr)

/-- Pointwise evaluation of `stochasticInterestOptimalStrategy`. -/
theorem stochasticInterestOptimalStrategy_apply (μ r σ σr c : ℝ) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    stochasticInterestOptimalStrategy μ r σ σr c γ t ω =
      (((μ - r) * conjVarianceProcess γ t ω + c) / (σ - σr) - σr) / (σ - σr) := by rfl

/-- Admissibility of `stochasticInterestOptimalStrategy` whenever `0 < \sigma_{\min}`. -/
theorem isAdmissibleStrategy_stochasticInterestOptimalStrategy [IsFiniteMeasure P]
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (μ r σ σr c : ℝ) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T
      (stochasticInterestOptimalStrategy μ r σ σr c) := by
  let B : ℝ := max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹|
  refine isAdmissibleStrategy_of_bdd T
    (K := ((|μ - r| * B + |c|) / |σ - σr| + |σr|) / |σ - σr|)
    (fun γ hγ ↦ ?_) (fun γ hγ t ω ↦ ?_)
  · rw [mem_volatilityScenarioSet_iff] at hγ
    change StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (((μ - r) * conjVarianceProcess γ p.1 p.2 + c) * (σ - σr)⁻¹ - σr) *
        (σ - σr)⁻¹)
    exact (((((stronglyMeasurable_const.mul
      (isStronglyPredictable_conjVarianceProcess hγ.isStronglyPredictable)).add
      stronglyMeasurable_const).mul stronglyMeasurable_const).sub
      stronglyMeasurable_const).mul stronglyMeasurable_const)
  · rw [mem_volatilityScenarioSet_iff] at hγ
    obtain ⟨hlo, hhi⟩ := conjVarianceProcess_mem_Icc hσ0 hγ t ω
    have hρb : |conjVarianceProcess γ t ω| ≤ B :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
        hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    rw [stochasticInterestOptimalStrategy_apply, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg (σ - σr))
    calc |((μ - r) * conjVarianceProcess γ t ω + c) / (σ - σr) - σr|
        ≤ |((μ - r) * conjVarianceProcess γ t ω + c) / (σ - σr)| + |σr| := abs_sub _ _
      _ = |(μ - r) * conjVarianceProcess γ t ω + c| / |σ - σr| + |σr| := by rw [abs_div]
      _ ≤ (|μ - r| * B + |c|) / |σ - σr| + |σr| := by
          refine add_le_add (div_le_div_of_nonneg_right ?_ (abs_nonneg (σ - σr))) le_rfl
          calc |(μ - r) * conjVarianceProcess γ t ω + c|
              ≤ |(μ - r) * conjVarianceProcess γ t ω| + |c| := abs_add_le _ _
            _ = |μ - r| * |conjVarianceProcess γ t ω| + |c| := by rw [abs_mul]
            _ ≤ |μ - r| * B + |c| :=
                add_le_add (mul_le_mul_of_nonneg_left hρb (abs_nonneg _)) le_rfl

/-- **Auxiliary BSDE process `N_t`** (Step 2, eqs. (5.7) and (5.9) of
`arXiv:2206.05991v1`):
`N_t = \exp(-\int_t^T a_s ds - \int_t^T b_s d\langle B \rangle_s)` with `N_T = 1`, where
`a_s = \pi_s^*(\mu - r)` and
`b_s = -\pi_s^*[(\sigma_r + \pi_s^*(\sigma - \sigma_r))(\sigma - \sigma_r) - c]`. -/
def stochasticInterestAuxiliaryBSDE (μ r σ σr c : ℝ) (T : ℝ≥0) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  let πs := stochasticInterestOptimalStrategy μ r σ σr c γ
  Real.exp (-(∫ s in Set.Ioc t T, πs s ω * (μ - r) ∂nnvolume) -
    ∫ s in Set.Ioc t T,
      (-πs s ω * ((σr + πs s ω * (σ - σr)) * (σ - σr) - c)) * (γ s ω) ^ 2 ∂nnvolume)

/-- Pointwise evaluation of `stochasticInterestAuxiliaryBSDE`. -/
theorem stochasticInterestAuxiliaryBSDE_apply (μ r σ σr c : ℝ) (T : ℝ≥0) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    stochasticInterestAuxiliaryBSDE μ r σ σr c T γ t ω =
      let πs := stochasticInterestOptimalStrategy μ r σ σr c γ
      Real.exp (-(∫ s in Set.Ioc t T, πs s ω * (μ - r) ∂nnvolume) -
        ∫ s in Set.Ioc t T,
          (-πs s ω * ((σr + πs s ω * (σ - σr)) * (σ - σr) - c)) * (γ s ω) ^ 2 ∂nnvolume) := by
  rfl

/-- Terminal condition `N_T = 1` (eq. (5.7)). -/
@[simp]
theorem stochasticInterestAuxiliaryBSDE_terminal (μ r σ σr c : ℝ) (T : ℝ≥0)
    (γ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    stochasticInterestAuxiliaryBSDE μ r σ σr c T γ T ω = 1 := by
  simp [stochasticInterestAuxiliaryBSDE]

/-- **Exact Doléans–Dade ratio identity in the stochastic interest rate model**
(Step 3, display preceding Theorem 5.2 of `arXiv:2206.05991v1`):
for any admissible strategy `\pi \in M_{\tilde{G}}^2(\Omega_T)`,
`\tilde{X}_t^{x_0, \pi} / \tilde{X}_t^{x_0, \pi^*}` is `P`-indistinguishable from
`\mathcal{E}([\pi(\sigma - \sigma_r) - \frac{c}{\sigma - \sigma_r} + \sigma_r] \bullet B
- \frac{\mu - r}{\sigma - \sigma_r} \bullet \tilde{B})_t`. -/
theorem stochasticInterestWealth_div_optimal_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r σr μ : ℝ) {σ : ℝ} (hσr : σ ≠ σr)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π) :
    (fun t ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
        stochasticInterestWealth hW r σr μ σ c x₀
          (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) ≡ᵐ[P]
      hW.stochasticExp (fun s ω ↦
        (π γ s ω * (σ - σr) - c / (σ - σr) + σr) * γ s ω -
          ((μ - r) / (σ - σr)) * (γ s ω)⁻¹) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdiff_ne : σ - σr ≠ 0 := sub_ne_zero.mpr hσr
  have hπ_star := isAdmissibleStrategy_stochasticInterestOptimalStrategy
    (ℱ := ℱ) (P := P) (σMax := σMax) hσ0 μ r σ σr c T
  have hγΓ : γ ∈ volatilityScenarioSet ℱ σMin σMax := mem_volatilityScenarioSet_iff.mpr hγ
  have hπ_bi : BrownianIntegrable ℱ P (π γ) := (isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ
  have hπ_star_bi : BrownianIntegrable ℱ P (stochasticInterestOptimalStrategy μ r σ σr c γ) :=
    (isAdmissibleStrategy_iff.mp hπ_star).1 γ hγΓ
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
      (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * (σ - σr) * γ s ω
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (σ - σr) * γ s ω
  have hH₁_bi : BrownianIntegrable ℱ P H₁ := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * (σ - σr)) := by
      simpa only [mul_comm (σ - σr)] using hπ_bi.const_mul (σ - σr)
    exact h1.mul_of_bound hγ.isStronglyPredictable M fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact hγb s ω
  have hH₂_bi : BrownianIntegrable ℱ P H₂ := by
    have h1 : BrownianIntegrable ℱ P
        (fun s ω ↦ stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (σ - σr)) := by
      simpa only [mul_comm (σ - σr)] using hπ_star_bi.const_mul (σ - σr)
    exact h1.mul_of_bound hγ.isStronglyPredictable M fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact hγb s ω
  have hsub_I := hW.localItoIntegral_sub_indist hc
    hH₁_bi.locallyBrownianIntegrable hH₂_bi.locallyBrownianIntegrable
  filter_upwards [hsub_I, hπ_bi.locallyBrownianIntegrable.ae_memLp,
    hπ_star_bi.locallyBrownianIntegrable.ae_memLp,
    hH₁_bi.locallyBrownianIntegrable.ae_memLp,
    hH₂_bi.locallyBrownianIntegrable.ae_memLp] with ω hω hm₁ hm₂ hmQ₁ hmQ₂ t
  have hdiff_H : H₁ - H₂ = fun s ω' ↦
      (π γ s ω' * (σ - σr) - c / (σ - σr) + σr) * γ s ω' -
        ((μ - r) / (σ - σr)) * (γ s ω')⁻¹ := by
    ext s ω'
    have hpos : 0 < γ s ω' := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω').1
    simp only [Pi.sub_apply, H₁, H₂, stochasticInterestOptimalStrategy_apply,
      conjVarianceProcess_apply]
    field_simp [hdiff_ne, hpos.ne']
    ring
  have hD_pos : 0 < x₀ * stochasticBondPrice hW r σr γ t ω :=
    mul_pos hx₀ (stochasticBondPrice_pos hW r σr γ t ω)
  rw [stochasticInterestWealth, stochasticInterestWealth, hW.stochasticExp_apply,
    mul_div_mul_left _ _ hD_pos.ne', ← Real.exp_sub, ← hdiff_H]
  congr 1
  have hI_eq : hW.localItoIntegral H₁ t ω - hW.localItoIntegral H₂ t ω =
      hW.localItoIntegral (H₁ - H₂) t ω := (hω t).symm
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
  have hsm_γ : StronglyMeasurable (fun s ↦ γ s ω) :=
    ((hγ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hint_A (p : ℝ≥0 → Ω → ℝ)
      (hm : MemLp (fun s ↦ p s ω) 2 (nnvolume.restrict (Set.Ioc 0 t))) :
      IntegrableOn (fun s ↦ p s ω * (μ - r)) (Set.Ioc 0 t) nnvolume :=
    (hm.integrable one_le_two).mul_const (μ - r)
  have hint_B (p : ℝ≥0 → Ω → ℝ)
      (hm : MemLp (fun s ↦ p s ω) 2 (nnvolume.restrict (Set.Ioc 0 t))) :
      IntegrableOn (fun s ↦
        ((1 / 2) * (p s ω) ^ 2 * (σ - σr) ^ 2 + p s ω * σr * (σ - σr) - c * p s ω) *
          (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
    have hint_p := hm.integrable one_le_two
    have hint_psq := hm.integrable_sq
    have hsm : AEStronglyMeasurable (fun s ↦
        ((1 / 2) * (p s ω) ^ 2 * (σ - σr) ^ 2 + p s ω * σr * (σ - σr) - c * p s ω) *
          (γ s ω) ^ 2) (nnvolume.restrict (Set.Ioc 0 t)) :=
      ((((hint_psq.aestronglyMeasurable.const_mul (1 / 2)).mul_const ((σ - σr) ^ 2)).add
        ((hint_p.aestronglyMeasurable.mul_const σr).mul_const (σ - σr))).sub
        (hint_p.aestronglyMeasurable.const_mul c)).mul
        (hsm_γ.aestronglyMeasurable.pow 2)
    refine Integrable.mono'
      ((hint_psq.norm.const_mul ((1 / 2) * (σ - σr) ^ 2 * M ^ 2)).add
        (hint_p.norm.const_mul ((|σr| * |σ - σr| + |c|) * M ^ 2)))
      hsm (.of_forall fun s ↦ ?_)
    have hγs : (γ s ω) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (γ s ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hγb s ω) 2
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq]
    refine (mul_le_mul (abs_sub
        ((1 / 2) * (p s ω) ^ 2 * (σ - σr) ^ 2 + p s ω * σr * (σ - σr)) (c * p s ω))
      hγs (sq_nonneg _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (add_le_add (abs_add_le _ _) le_rfl) (sq_nonneg M)).trans ?_
    simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring_nf; exact le_rfl
  have hint_Q {F : ℝ≥0 → Ω → ℝ}
      (hm : MemLp (fun s ↦ F s ω) 2 (nnvolume.restrict (Set.Ioc 0 t))) :
      IntegrableOn (fun s ↦ (F s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
    hm.integrable_sq
  have hm₁_t : MemLp (fun s ↦ π γ s ω) 2 (nnvolume.restrict (Set.Ioc 0 t)) := by
    have h := hm₁ t; rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at h
  have hm₂_t : MemLp (fun s ↦ stochasticInterestOptimalStrategy μ r σ σr c γ s ω) 2
      (nnvolume.restrict (Set.Ioc 0 t)) := by
    have h := hm₂ t; rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at h
  have hmQ₁_t : MemLp (fun s ↦ H₁ s ω) 2 (nnvolume.restrict (Set.Ioc 0 t)) := by
    have h := hmQ₁ t; rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at h
  have hmQ₂_t : MemLp (fun s ↦ H₂ s ω) 2 (nnvolume.restrict (Set.Ioc 0 t)) := by
    have h := hmQ₂ t; rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at h
  have hA1 := hint_A (π γ) hm₁_t
  have hA2 := hint_A (stochasticInterestOptimalStrategy μ r σ σr c γ) hm₂_t
  have hB1 := hint_B (π γ) hm₁_t
  have hB2 := hint_B (stochasticInterestOptimalStrategy μ r σ σr c γ) hm₂_t
  have hQ1 := hint_Q hmQ₁_t
  have hQ2 := hint_Q hmQ₂_t
  have hAB1 : IntegrableOn (fun s ↦
      π γ s ω * (μ - r) -
        ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) - c * π γ s ω) *
          (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume := hA1.sub hB1
  have hAB2 : IntegrableOn (fun s ↦
      stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (μ - r) -
        ((1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ s ω) ^ 2 * (σ - σr) ^ 2 +
          stochasticInterestOptimalStrategy μ r σ σr c γ s ω * σr * (σ - σr) -
          c * stochasticInterestOptimalStrategy μ r σ σr c γ s ω) *
          (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume := hA2.sub hB2
  have hAB12 : IntegrableOn (fun s ↦
      (π γ s ω * (μ - r) -
        ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) - c * π γ s ω) *
          (γ s ω) ^ 2) -
      (stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (μ - r) -
        ((1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ s ω) ^ 2 * (σ - σr) ^ 2 +
          stochasticInterestOptimalStrategy μ r σ σr c γ s ω * σr * (σ - σr) -
          c * stochasticInterestOptimalStrategy μ r σ σr c γ s ω) *
          (γ s ω) ^ 2)) (Set.Ioc 0 t) nnvolume := hAB1.sub hAB2
  have hint_Q_diff : IntegrableOn (fun s ↦ (1 / 2) * ((H₁ - H₂) s ω) ^ 2)
      (Set.Ioc 0 t) nnvolume := by
    have hsm : StronglyMeasurable (fun s ↦ (1 / 2) * ((H₁ - H₂) s ω) ^ 2) :=
      ((stronglyMeasurable_const.mul ((hH₁_bi.isStronglyPredictable.sub
        hH₂_bi.isStronglyPredictable).pow 2)).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    refine Integrable.mono' ((hQ1.norm.add hQ2.norm)) hsm.aestronglyMeasurable
      (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_sq,
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.sub_apply]
    nlinarith [sq_nonneg (H₁ s ω + H₂ s ω)]
  have hcancel :
      ((∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) -
          ∫ s in Set.Ioc 0 t,
            ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) - c * π γ s ω) *
              (γ s ω) ^ 2 ∂nnvolume) -
        ((∫ s in Set.Ioc 0 t,
            stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (μ - r) ∂nnvolume) -
          ∫ s in Set.Ioc 0 t,
            ((1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ s ω) ^ 2 * (σ - σr) ^ 2 +
              stochasticInterestOptimalStrategy μ r σ σr c γ s ω * σr * (σ - σr) -
              c * stochasticInterestOptimalStrategy μ r σ σr c γ s ω) *
              (γ s ω) ^ 2 ∂nnvolume) +
        (1 / 2) * itoQuadVar (H₁ - H₂) t ω = 0 := by
    rw [itoQuadVar_apply, ← integral_const_mul, ← integral_sub hA1 hB1, ← integral_sub hA2 hB2,
      ← integral_sub hAB1 hAB2, ← integral_add hAB12 hint_Q_diff]
    have hfun : (fun s ↦
        ((π γ s ω * (μ - r) -
            ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) - c * π γ s ω) *
              (γ s ω) ^ 2) -
          (stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (μ - r) -
            ((1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ s ω) ^ 2 * (σ - σr) ^ 2 +
              stochasticInterestOptimalStrategy μ r σ σr c γ s ω * σr * (σ - σr) -
              c * stochasticInterestOptimalStrategy μ r σ σr c γ s ω) *
              (γ s ω) ^ 2)) +
          (1 / 2) * ((H₁ - H₂) s ω) ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext s
      have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω).1
      simp only [Pi.sub_apply, H₁, H₂, stochasticInterestOptimalStrategy_apply,
        conjVarianceProcess_apply]
      field_simp [hdiff_ne, hpos.ne']
      ring
    rw [hfun, integral_zero]
  linarith

/-- For every admissible strategy `\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)` (without any
boundedness restriction), the wealth ratio `\tilde{X}_t^{x_0, \pi} / \tilde{X}_t^{x_0, \pi^*}` is
a symmetric `G`-supermartingale starting at `1`. -/
theorem stochasticInterestWealth_div_optimal_isSymmetricGSupermartingale
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r σr μ : ℝ) {σ : ℝ} (hσr : σ ≠ σr)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π) :
    IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
        stochasticInterestWealth hW r σr μ σ c x₀
          (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_ratio : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦
    (π γ s ω * (σ - σr) - c / (σ - σr) + σr) * γ s ω - ((μ - r) / (σ - σr)) * (γ s ω)⁻¹
  have hSuper_exp : IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ ↦ hW.stochasticExp (H_ratio γ)) := by
    refine IsSymmetricGSupermartingaleFrom.stochasticExp hW hc _ _ fun γ hγ ↦ ?_
    have hγ' := mem_volatilityScenarioSet_iff.mp hγ
    have hπ_bi : BrownianIntegrable ℱ P (π γ) := (isAdmissibleStrategy_iff.mp hπ).1 γ hγ
    let M : ℝ := max |σMin| |σMax|
    have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ'.mem_Icc s ω).1),
        (hγ'.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have h1 : LocallyBrownianIntegrable ℱ P (fun s ω ↦ ((σ - σr) * π γ s ω) * γ s ω) :=
      ((hπ_bi.const_mul (σ - σr)).mul_of_bound hγ'.isStronglyPredictable M fun s ω ↦ by
        rw [Real.norm_eq_abs]; exact hγb s ω).locallyBrownianIntegrable
    have hinv : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω)⁻¹) := by
      change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
      exact (hγ'.isStronglyPredictable.measurable.inv).stronglyMeasurable
    have h2 : LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ (c / (σ - σr) - σr) * γ s ω + ((μ - r) / (σ - σr)) * (γ s ω)⁻¹) := by
      have h2_pred : IsStronglyPredictable ℱ
          (fun s ω ↦ (c / (σ - σr) - σr) * γ s ω + ((μ - r) / (σ - σr)) * (γ s ω)⁻¹) :=
        (stronglyMeasurable_const.mul hγ'.isStronglyPredictable).add
          (stronglyMeasurable_const.mul hinv)
      refine locallyBrownianIntegrable_of_bdd h2_pred
        (K := |c / (σ - σr) - σr| * M + |(μ - r) / (σ - σr)| * σMin⁻¹) fun s ω ↦ ?_
      have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ'.mem_Icc s ω).1
      have hinvb : |(γ s ω)⁻¹| ≤ σMin⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr hpos)]; exact inv_anti₀ hσ0 (hγ'.mem_Icc s ω).1
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hγb s ω) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hinvb (abs_nonneg _)
    have hEq : H_ratio γ =
        (fun s ω ↦ ((σ - σr) * π γ s ω) * γ s ω) -
          fun s ω ↦ (c / (σ - σr) - σr) * γ s ω + ((μ - r) / (σ - σr)) * (γ s ω)⁻¹ := by
      ext s ω; simp only [H_ratio, Pi.sub_apply]; ring
    rw [hEq]
    exact h1.sub h2
  have hadapt : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      StronglyAdapted ℱ (fun t ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
        stochasticInterestWealth hW r σr μ σ c x₀
          (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) := by
    intro γ hγ
    have hγ' := mem_volatilityScenarioSet_iff.mp hγ
    have hπ_star := isAdmissibleStrategy_stochasticInterestOptimalStrategy
      (ℱ := ℱ) (P := P) (σMax := σMax) hσ0 μ r σ σr c T
    have hadapt_exp (p : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (hp : IsStronglyPredictable ℱ (p γ)) :
        StronglyAdapted ℱ (fun t ω ↦
          Real.exp ((∫ s in Set.Ioc 0 t, p γ s ω * (μ - r) ∂nnvolume) +
            hW.localItoIntegral (fun s ω' ↦ p γ s ω' * (σ - σr) * γ s ω') t ω -
            ∫ s in Set.Ioc 0 t,
              ((1 / 2) * (p γ s ω) ^ 2 * (σ - σr) ^ 2 + p γ s ω * σr * (σ - σr) -
                c * p γ s ω) * (γ s ω) ^ 2 ∂nnvolume)) := by
      have ha1_pred : IsStronglyPredictable ℱ (fun s ω ↦ p γ s ω * (μ - r)) :=
        StronglyMeasurable.mul hp stronglyMeasurable_const
      have ha3_pred : IsStronglyPredictable ℱ (fun s ω ↦
          ((1 / 2) * (p γ s ω) ^ 2 * (σ - σr) ^ 2 + p γ s ω * σr * (σ - σr) -
            c * p γ s ω) * (γ s ω) ^ 2) :=
        ((((stronglyMeasurable_const.mul (hp.pow 2)).mul stronglyMeasurable_const).add
          ((StronglyMeasurable.mul hp stronglyMeasurable_const).mul stronglyMeasurable_const)).sub
          (stronglyMeasurable_const.mul hp)).mul (hγ'.isStronglyPredictable.pow 2)
      intro t
      have ha1 := stronglyAdapted_setIntegral_Ioc ha1_pred t
      have ha2 := (hW.isStronglyPredictable_localItoIntegral
        (fun s ω ↦ p γ s ω * (σ - σr) * γ s ω)).isStronglyProgressive.stronglyAdapted t
      have ha3 := stronglyAdapted_setIntegral_Ioc ha3_pred t
      exact Real.continuous_exp.comp_stronglyMeasurable ((ha1.add ha2).sub ha3)
    intro t
    have heq_fn :
        (fun ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
          stochasticInterestWealth hW r σr μ σ c x₀
            (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) =
        fun ω ↦
          Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
            hW.localItoIntegral (fun s ω' ↦ π γ s ω' * (σ - σr) * γ s ω') t ω -
            ∫ s in Set.Ioc 0 t,
              ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
                c * π γ s ω) * (γ s ω) ^ 2 ∂nnvolume) /
          Real.exp ((∫ s in Set.Ioc 0 t,
              stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (μ - r) ∂nnvolume) +
            hW.localItoIntegral (fun s ω' ↦
              stochasticInterestOptimalStrategy μ r σ σr c γ s ω' * (σ - σr) * γ s ω') t ω -
            ∫ s in Set.Ioc 0 t,
              ((1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ s ω) ^ 2 * (σ - σr) ^ 2 +
                stochasticInterestOptimalStrategy μ r σ σr c γ s ω * σr * (σ - σr) -
                c * stochasticInterestOptimalStrategy μ r σ σr c γ s ω) *
                (γ s ω) ^ 2 ∂nnvolume) := by
      ext ω
      have hD_pos : 0 < x₀ * stochasticBondPrice hW r σr γ t ω :=
        mul_pos hx₀ (stochasticBondPrice_pos hW r σr γ t ω)
      rw [stochasticInterestWealth, stochasticInterestWealth, mul_div_mul_left _ _ hD_pos.ne']
    dsimp only; rw [heq_fn]
    exact (hadapt_exp π ((isAdmissibleStrategy_iff.mp hπ).1 γ hγ).isStronglyPredictable t).div
      (hadapt_exp (stochasticInterestOptimalStrategy μ r σ σr c)
        ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγ).isStronglyPredictable t)
  exact hSuper_exp.congr_of_indist hadapt fun γ hγ ↦
    (stochasticInterestWealth_div_optimal_indist hW hc hσ0
      (mem_volatilityScenarioSet_iff.mp hγ) r σr μ hσr c hx₀ hπ).symm

/-- For every scenario-wise bounded admissible strategy `\pi \in \Pi`, the wealth ratio
`\tilde{X}_t^{x_0, \pi} / \tilde{X}_t^{x_0, \pi^*}` is a symmetric `G`-martingale starting at
`1`. -/
theorem stochasticInterestWealth_div_optimal_isSymmetricGMartingale
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r σr μ : ℝ) {σ : ℝ} (hσr : σ ≠ σr)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π)
    (hπ_bdd : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∃ K : ℝ, ∀ t ω, |π γ t ω| ≤ K) :
    IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
        stochasticInterestWealth hW r σr μ σ c x₀
          (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_ratio : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦
    (π γ s ω * (σ - σr) - c / (σ - σr) + σr) * γ s ω - ((μ - r) / (σ - σr)) * (γ s ω)⁻¹
  have hMart_exp : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ ↦ hW.stochasticExp (H_ratio γ)) := by
    refine IsSymmetricGMartingaleFrom.stochasticExp_of_bdd hW hc _ _ (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
    · have hγ' := mem_volatilityScenarioSet_iff.mp hγ
      have hinv : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω)⁻¹) := by
        change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
        exact (hγ'.isStronglyPredictable.measurable.inv).stronglyMeasurable
      exact ((((StronglyMeasurable.mul
        ((isAdmissibleStrategy_iff.mp hπ).1 γ hγ).isStronglyPredictable
        stronglyMeasurable_const).sub stronglyMeasurable_const).add
        stronglyMeasurable_const).mul hγ'.isStronglyPredictable).sub
        (stronglyMeasurable_const.mul hinv)
    · obtain ⟨K₀, hKb⟩ := hπ_bdd γ hγ
      let K : ℝ := max K₀ 0
      have hK0 : 0 ≤ K := le_max_right _ _
      have hγ' := mem_volatilityScenarioSet_iff.mp hγ
      let M : ℝ := max |σMin| |σMax|
      refine ⟨(K * |σ - σr| + |c / (σ - σr)| + |σr|) * M + |(μ - r) / (σ - σr)| * σMin⁻¹,
        by positivity, fun t ω ↦ ?_⟩
      have hpos : 0 < γ t ω := lt_of_lt_of_le hσ0 (hγ'.mem_Icc t ω).1
      have hγb : |γ t ω| ≤ M :=
        abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ'.mem_Icc t ω).1),
          (hγ'.mem_Icc t ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      have hinvb : |(γ t ω)⁻¹| ≤ σMin⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr hpos)]; exact inv_anti₀ hσ0 (hγ'.mem_Icc t ω).1
      dsimp only [H_ratio]
      calc |(π γ t ω * (σ - σr) - c / (σ - σr) + σr) * γ t ω -
              ((μ - r) / (σ - σr)) * (γ t ω)⁻¹|
          ≤ |(π γ t ω * (σ - σr) - c / (σ - σr) + σr) * γ t ω| +
              |((μ - r) / (σ - σr)) * (γ t ω)⁻¹| := abs_sub _ _
        _ = |π γ t ω * (σ - σr) - c / (σ - σr) + σr| * |γ t ω| +
              |(μ - r) / (σ - σr)| * |(γ t ω)⁻¹| := by rw [abs_mul, abs_mul]
        _ ≤ (K * |σ - σr| + |c / (σ - σr)| + |σr|) * M +
              |(μ - r) / (σ - σr)| * σMin⁻¹ := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hinvb (abs_nonneg _))
            refine mul_le_mul ?_ hγb (abs_nonneg _) (by positivity)
            calc |π γ t ω * (σ - σr) - c / (σ - σr) + σr|
                ≤ |π γ t ω * (σ - σr) - c / (σ - σr)| + |σr| := abs_add_le _ _
              _ ≤ |π γ t ω * (σ - σr)| + |c / (σ - σr)| + |σr| :=
                  add_le_add (abs_sub _ _) le_rfl
              _ = |π γ t ω| * |σ - σr| + |c / (σ - σr)| + |σr| := by rw [abs_mul]
              _ ≤ K * |σ - σr| + |c / (σ - σr)| + |σr| :=
                  add_le_add
                    (add_le_add (mul_le_mul_of_nonneg_right ((hKb t ω).trans (le_max_left _ _))
                      (abs_nonneg (σ - σr))) le_rfl) le_rfl
  have hadapt : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      StronglyAdapted ℱ (fun t ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
        stochasticInterestWealth hW r σr μ σ c x₀
          (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) := by
    intro γ hγ
    have hγ' := mem_volatilityScenarioSet_iff.mp hγ
    have hπ_star := isAdmissibleStrategy_stochasticInterestOptimalStrategy
      (ℱ := ℱ) (P := P) (σMax := σMax) hσ0 μ r σ σr c T
    have hadapt_exp (p : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (hp : IsStronglyPredictable ℱ (p γ)) :
        StronglyAdapted ℱ (fun t ω ↦
          Real.exp ((∫ s in Set.Ioc 0 t, p γ s ω * (μ - r) ∂nnvolume) +
            hW.localItoIntegral (fun s ω' ↦ p γ s ω' * (σ - σr) * γ s ω') t ω -
            ∫ s in Set.Ioc 0 t,
              ((1 / 2) * (p γ s ω) ^ 2 * (σ - σr) ^ 2 + p γ s ω * σr * (σ - σr) -
                c * p γ s ω) * (γ s ω) ^ 2 ∂nnvolume)) := by
      have ha1_pred : IsStronglyPredictable ℱ (fun s ω ↦ p γ s ω * (μ - r)) :=
        StronglyMeasurable.mul hp stronglyMeasurable_const
      have ha3_pred : IsStronglyPredictable ℱ (fun s ω ↦
          ((1 / 2) * (p γ s ω) ^ 2 * (σ - σr) ^ 2 + p γ s ω * σr * (σ - σr) -
            c * p γ s ω) * (γ s ω) ^ 2) :=
        ((((stronglyMeasurable_const.mul (hp.pow 2)).mul stronglyMeasurable_const).add
          ((StronglyMeasurable.mul hp stronglyMeasurable_const).mul stronglyMeasurable_const)).sub
          (stronglyMeasurable_const.mul hp)).mul (hγ'.isStronglyPredictable.pow 2)
      intro t
      have ha1 := stronglyAdapted_setIntegral_Ioc ha1_pred t
      have ha2 := (hW.isStronglyPredictable_localItoIntegral
        (fun s ω ↦ p γ s ω * (σ - σr) * γ s ω)).isStronglyProgressive.stronglyAdapted t
      have ha3 := stronglyAdapted_setIntegral_Ioc ha3_pred t
      exact Real.continuous_exp.comp_stronglyMeasurable ((ha1.add ha2).sub ha3)
    intro t
    have heq_fn :
        (fun ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
          stochasticInterestWealth hW r σr μ σ c x₀
            (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) =
        fun ω ↦
          Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
            hW.localItoIntegral (fun s ω' ↦ π γ s ω' * (σ - σr) * γ s ω') t ω -
            ∫ s in Set.Ioc 0 t,
              ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
                c * π γ s ω) * (γ s ω) ^ 2 ∂nnvolume) /
          Real.exp ((∫ s in Set.Ioc 0 t,
              stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (μ - r) ∂nnvolume) +
            hW.localItoIntegral (fun s ω' ↦
              stochasticInterestOptimalStrategy μ r σ σr c γ s ω' * (σ - σr) * γ s ω') t ω -
            ∫ s in Set.Ioc 0 t,
              ((1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ s ω) ^ 2 * (σ - σr) ^ 2 +
                stochasticInterestOptimalStrategy μ r σ σr c γ s ω * σr * (σ - σr) -
                c * stochasticInterestOptimalStrategy μ r σ σr c γ s ω) *
                (γ s ω) ^ 2 ∂nnvolume) := by
      ext ω
      have hD_pos : 0 < x₀ * stochasticBondPrice hW r σr γ t ω :=
        mul_pos hx₀ (stochasticBondPrice_pos hW r σr γ t ω)
      rw [stochasticInterestWealth, stochasticInterestWealth, mul_div_mul_left _ _ hD_pos.ne']
    dsimp only; rw [heq_fn]
    exact (hadapt_exp π ((isAdmissibleStrategy_iff.mp hπ).1 γ hγ).isStronglyPredictable t).div
      (hadapt_exp (stochasticInterestOptimalStrategy μ r σ σr c)
        ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγ).isStronglyPredictable t)
  exact hMart_exp.congr_of_indist hadapt fun γ hγ ↦
    (stochasticInterestWealth_div_optimal_indist hW hc hσ0
      (mem_volatilityScenarioSet_iff.mp hγ) r σr μ hσr c hx₀ hπ).symm

/-- **Theorem 5.2**: in the stochastic interest rate model (`\sigma \ne \sigma_r`) with
log-utility `U(x) = \ln x`, the strategy
`\pi_t^* = \big(\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} - \sigma_r\big) / (\sigma - \sigma_r)`
maximizes `\mathcal{E}[\ln(\tilde{X}_T^{x_0, \pi})]` over all admissible strategies
`\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)`. -/
theorem stochasticInterestOptimalStrategy_is_optimal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r σr μ : ℝ) {σ : ℝ} (hσr : σ ≠ σr)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀
            (stochasticInterestOptimalStrategy μ r σ σr c) γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro π hπ
  have hπ_star := isAdmissibleStrategy_stochasticInterestOptimalStrategy
    (ℱ := ℱ) (P := P) (σMax := σMax) hσ0 μ r σ σr c T
  obtain ⟨M, hM0, hΓ⟩ := volatilityScenarioSet_bdd (ℱ := ℱ) σMin σMax
  refine extendedLowerExp_le_of_integral_le (nonempty_volatilityScenarioSet ℱ hσ)
    (isScenarioIntegrableBdd_log_stochasticInterestWealth hW hc
      (volatilityScenarioSet_bdd σMin σMax) r σr μ σ c hx₀ hπ)
    fun γ hγΓ ↦ ?_
  have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
  obtain ⟨_, hint₁, heq₁⟩ := integral_log_stochasticInterestWealth_eq hW hc hM0 hΓ
    r σr μ σ c hx₀ hγΓ T hπ
  obtain ⟨_, hint₂, heq₂⟩ := integral_log_stochasticInterestWealth_eq hW hc hM0 hΓ
    r σr μ σ c hx₀ hγΓ T hπ_star
  rw [heq₁, heq₂]
  refine add_le_add le_rfl (integral_mono hint₁ hint₂ fun p ↦ ?_)
  have hpos : 0 < γ p.1 p.2 := lt_of_lt_of_le hσ0 (hγ.mem_Icc p.1 p.2).1
  have hdiff_ne : σ - σr ≠ 0 := sub_ne_zero.mpr hσr
  have hdiff :
      (stochasticInterestOptimalStrategy μ r σ σr c γ p.1 p.2 * (μ - r) -
          ((1 / 2) * σr ^ 2 +
            (1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ p.1 p.2) ^ 2 *
              (σ - σr) ^ 2 +
            stochasticInterestOptimalStrategy μ r σ σr c γ p.1 p.2 * σr * (σ - σr) -
            c * stochasticInterestOptimalStrategy μ r σ σr c γ p.1 p.2) * (γ p.1 p.2) ^ 2) -
        (π γ p.1 p.2 * (μ - r) -
          ((1 / 2) * σr ^ 2 + (1 / 2) * (π γ p.1 p.2) ^ 2 * (σ - σr) ^ 2 +
            π γ p.1 p.2 * σr * (σ - σr) - c * π γ p.1 p.2) * (γ p.1 p.2) ^ 2) =
      (1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ p.1 p.2 - π γ p.1 p.2) ^ 2 *
        (σ - σr) ^ 2 * (γ p.1 p.2) ^ 2 := by
    simp only [stochasticInterestOptimalStrategy_apply, conjVarianceProcess_apply]
    field_simp [hdiff_ne, hpos.ne']
    ring
  linarith [show (0 : ℝ) ≤
    (1 / 2) * (stochasticInterestOptimalStrategy μ r σ σr c γ p.1 p.2 - π γ p.1 p.2) ^ 2 *
      (σ - σr) ^ 2 * (γ p.1 p.2) ^ 2 by positivity]

end StochasticInterestOptimal

/-! ### 3. Scenario analysis: deterministic-rate limit and long/short position characterization -/

section ScenarioAnalysis

variable {Ω : Type*}

/-- **Deterministic interest rate limit** (Section 5, post-Theorem 5.2): when the bond
volatility vanishes (`\sigma_r = 0`), `stochasticInterestOptimalStrategy` degenerates to
`optimalLogStrategy`. -/
theorem stochasticInterestOptimalStrategy_zero_sigma_r {Ω : Type*} (μ r σ c : ℝ) :
    stochasticInterestOptimalStrategy (Ω := Ω) μ r σ 0 c = optimalLogStrategy μ r σ c := by
  ext γ t ω
  simp only [stochasticInterestOptimalStrategy_apply, optimalLogStrategy_apply, sub_zero,
    div_div, sq]

/-- **Short position criterion** (Section 5, item (1) post-Theorem 5.2): for `\sigma \ne \sigma_r`,
`\pi_t^* < 0` iff either `\sigma > \sigma_r` and
`\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} < \sigma_r`,
or `\sigma < \sigma_r` and `\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} > \sigma_r`. -/
theorem stochasticInterestOptimalStrategy_short_iff {μ r σ σr c : ℝ} (hσr : σ ≠ σr)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stochasticInterestOptimalStrategy μ r σ σr c γ t ω < 0 ↔
      (σr < σ ∧ ((μ - r) * conjVarianceProcess γ t ω + c) / (σ - σr) < σr) ∨
      (σ < σr ∧ σr < ((μ - r) * conjVarianceProcess γ t ω + c) / (σ - σr)) := by
  rw [stochasticInterestOptimalStrategy_apply, div_neg_iff]
  rcases lt_or_gt_of_ne hσr with hlt | hgt
  · have hd : σ - σr < 0 := sub_neg.mpr hlt
    constructor
    · rintro (⟨hpos, _⟩ | ⟨_, hpos⟩)
      · exact Or.inr ⟨hlt, sub_pos.mp hpos⟩
      · exact absurd hpos (not_lt_of_gt hd)
    · rintro (⟨hgt', _⟩ | ⟨_, hnum⟩)
      · exact absurd hgt' (not_lt_of_gt hlt)
      · exact Or.inl ⟨sub_pos.mpr hnum, hd⟩
  · have hd : 0 < σ - σr := sub_pos.mpr hgt
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
      · exact absurd hneg (not_lt_of_gt hd)
      · exact Or.inl ⟨hgt, sub_neg.mp hneg⟩
    · rintro (⟨_, hnum⟩ | ⟨hlt', _⟩)
      · exact Or.inr ⟨sub_neg.mpr hnum, hd⟩
      · exact absurd hlt' (not_lt_of_gt hgt)

/-- **Long position criterion** (Section 5, item (2) post-Theorem 5.2):
for `\sigma \ne \sigma_r`, `\pi_t^* > 0` iff either `\sigma > \sigma_r` and
`\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} > \sigma_r`, or `\sigma < \sigma_r` and
`\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} < \sigma_r`. -/
theorem stochasticInterestOptimalStrategy_long_iff {μ r σ σr c : ℝ} (hσr : σ ≠ σr)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < stochasticInterestOptimalStrategy μ r σ σr c γ t ω ↔
      (σr < σ ∧ σr < ((μ - r) * conjVarianceProcess γ t ω + c) / (σ - σr)) ∨
      (σ < σr ∧ ((μ - r) * conjVarianceProcess γ t ω + c) / (σ - σr) < σr) := by
  rw [stochasticInterestOptimalStrategy_apply, div_pos_iff]
  rcases lt_or_gt_of_ne hσr with hlt | hgt
  · have hd : σ - σr < 0 := sub_neg.mpr hlt
    constructor
    · rintro (⟨_, hpos⟩ | ⟨hneg, _⟩)
      · exact absurd hpos (not_lt_of_gt hd)
      · exact Or.inr ⟨hlt, sub_neg.mp hneg⟩
    · rintro (⟨hgt', _⟩ | ⟨_, hnum⟩)
      · exact absurd hgt' (not_lt_of_gt hlt)
      · exact Or.inr ⟨sub_neg.mpr hnum, hd⟩
  · have hd : 0 < σ - σr := sub_pos.mpr hgt
    constructor
    · rintro (⟨hpos, _⟩ | ⟨_, hneg⟩)
      · exact Or.inl ⟨hgt, sub_pos.mp hpos⟩
      · exact absurd hneg (not_lt_of_gt hd)
    · rintro (⟨_, hnum⟩ | ⟨hlt', _⟩)
      · exact Or.inl ⟨sub_pos.mpr hnum, hd⟩
      · exact absurd hlt' (not_lt_of_gt hgt)

/-- Unconditional non-degenerate joint-hypothesis witness for Section 5 of `arXiv:2206.05991`:
there exist a nontrivial probability space `(Ω, mΩ, P)` carrying a continuous filtered Brownian
motion `W`, non-degenerate market and uncertainty parameters `(σMin, σMax, r, σr, μ, σ, c, x₀, T)`,
a distinct admissible competitor strategy `π ≠ π*`, and admissible scenarios `γShort, γLong`
simultaneously instantiating Proposition 5.1 (`stochastic_interest_sufficient_condition` and
`stochastic_interest_log_sufficient_condition` via symmetric `G`-supermartingales over full
`M_{\tilde{G}}^2(\Omega_T)`), `stochasticInterestWealth_div_optimal_isSymmetricGMartingale`,
`stochasticInterestOptimalStrategy_is_optimal`, `stochasticInterestOptimalStrategy_short_iff`, and
`stochasticInterestOptimalStrategy_long_iff`. -/
theorem stochasticInterest_hypotheses_nonvacuous :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (σMin σMax r σr μ σ c x₀ : ℝ) (T : ℝ≥0)
      (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
      (γShort γLong : ℝ≥0 → Ω → ℝ) (ω₀ : Ω),
      Nontrivial Ω ∧ 0 < σMin ∧ σMin < σMax ∧ (0 : ℝ≥0) < T ∧
      0 < r ∧ r < μ ∧ 0 < c ∧ 0 < σ ∧ σ ≠ σr ∧ 0 < x₀ ∧
      IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π ∧
      π ≠ stochasticInterestOptimalStrategy μ r σ σr c ∧
      (∀ π', IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π' →
        IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1 (fun γ t ω ↦
          stochasticInterestWealth hW r σr μ σ c x₀ π' γ t ω /
            stochasticInterestWealth hW r σr μ σ c x₀
              (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω)) ∧
      (∀ π', IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π' →
        (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∃ K : ℝ, ∀ t ω, |π' γ t ω| ≤ K) →
        IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1 (fun γ t ω ↦
          stochasticInterestWealth hW r σr μ σ c x₀ π' γ t ω /
            stochasticInterestWealth hW r σr μ σ c x₀
              (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω)) ∧
      (∀ π', IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π' →
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π' γ T ω)) ≤
          extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
            (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀
              (stochasticInterestOptimalStrategy μ r σ σr c) γ T ω))) ∧
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀
            (stochasticInterestOptimalStrategy μ r σ σr c) γ T ω)) ∧
      γShort ∈ volatilityScenarioSet ℱ σMin σMax ∧
      γLong ∈ volatilityScenarioSet ℱ σMin σMax ∧
      stochasticInterestOptimalStrategy μ r σ σr c γShort T ω₀ < 0 ∧
      0 < stochasticInterestOptimalStrategy μ r σ σr c γLong T ω₀ := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hNontriv, hcW, _, _⟩ :=
    ProbabilityTheory.exists_locallyBrownianIntegrable_localItoIntegral_self
  have : IsProbabilityMeasure P := hP
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  obtain ⟨ω₀⟩ := hNontriv.to_nonempty
  let π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun _ _ _ ↦ 0
  let γShort : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 2
  let γLong : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  have hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ 1 2) 1 π :=
    isAdmissibleStrategy_const ℱ P (volatilityScenarioSet ℱ 1 2) 1 0
  have hπ_star := isAdmissibleStrategy_stochasticInterestOptimalStrategy
    (ℱ := ℱ) (P := P) (σMax := 2) (by norm_num : (0 : ℝ) < 1) 3 1 3 2 1 (1 : ℝ≥0)
  have hγShort : γShort ∈ volatilityScenarioSet ℱ 1 2 :=
    mem_volatilityScenarioSet_iff.mpr (isVolatilityScenario_const ℱ (by constructor <;> norm_num))
  have hγLong : γLong ∈ volatilityScenarioSet ℱ 1 2 :=
    mem_volatilityScenarioSet_iff.mpr (isVolatilityScenario_const ℱ (by constructor <;> norm_num))
  have hπ_ne : π ≠ stochasticInterestOptimalStrategy 3 1 3 2 1 := by
    intro heq
    have hval := congrFun (congrFun (congrFun heq γLong) 1) ω₀
    rw [stochasticInterestOptimalStrategy_apply, conjVarianceProcess_apply] at hval
    dsimp only [π, γLong] at hval
    norm_num at hval
  have hSuper : ∀ π', IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ 1 2) 1 π' →
      IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ 1 2) 1 (fun γ t ω ↦
        stochasticInterestWealth hW 1 2 3 3 1 1 π' γ t ω /
          stochasticInterestWealth hW 1 2 3 3 1 1
            (stochasticInterestOptimalStrategy 3 1 3 2 1) γ t ω) :=
    fun _ hπ' ↦ stochasticInterestWealth_div_optimal_isSymmetricGSupermartingale hW hc
      (by norm_num) 1 2 3 (by norm_num) 1 (by norm_num) hπ'
  have hMart : ∀ π', IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ 1 2) 1 π' →
      (∀ γ ∈ volatilityScenarioSet ℱ 1 2, ∃ K : ℝ, ∀ t ω, |π' γ t ω| ≤ K) →
      IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ 1 2) 1 (fun γ t ω ↦
        stochasticInterestWealth hW 1 2 3 3 1 1 π' γ t ω /
          stochasticInterestWealth hW 1 2 3 3 1 1
            (stochasticInterestOptimalStrategy 3 1 3 2 1) γ t ω) :=
    fun _ hπ' hπ'_bdd ↦ stochasticInterestWealth_div_optimal_isSymmetricGMartingale hW hc
      (by norm_num) 1 2 3 (by norm_num) 1 (by norm_num) hπ' hπ'_bdd
  have hopt_all : ∀ π', IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ 1 2) 1 π' →
      extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW 1 2 3 3 1 1 π' γ 1 ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW 1 2 3 3 1 1
            (stochasticInterestOptimalStrategy 3 1 3 2 1) γ 1 ω)) :=
    stochastic_interest_log_sufficient_condition hW hc
      (nonempty_volatilityScenarioSet ℱ (by norm_num))
      (volatilityScenarioSet_bdd 1 2) 1 2 3 3 1 (by norm_num) hπ_star hSuper
  have hopt_suff : extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
        (fun γ ω ↦ Real.log (stochasticInterestWealth hW 1 2 3 3 1 1 π γ 1 ω)) ≤
      extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
        (fun γ ω ↦ Real.log (stochasticInterestWealth hW 1 2 3 3 1 1
          (stochasticInterestOptimalStrategy 3 1 3 2 1) γ 1 ω)) :=
    hopt_all π hπ
  have hshort : stochasticInterestOptimalStrategy 3 1 3 2 1 γShort 1 ω₀ < 0 := by
    refine (stochasticInterestOptimalStrategy_short_iff (by norm_num : (3 : ℝ) ≠ 2)
      γShort 1 ω₀).mpr (Or.inl ⟨by norm_num, ?_⟩)
    rw [conjVarianceProcess_apply]
    dsimp only [γShort]
    norm_num
  have hlong : 0 < stochasticInterestOptimalStrategy 3 1 3 2 1 γLong 1 ω₀ := by
    refine (stochasticInterestOptimalStrategy_long_iff (by norm_num : (3 : ℝ) ≠ 2)
      γLong 1 ω₀).mpr (Or.inl ⟨by norm_num, ?_⟩)
    rw [conjVarianceProcess_apply]
    dsimp only [γLong]
    norm_num
  exact ⟨Ω, mΩ, P, hP, ℱ, W, hW, 1, 2, 1, 2, 3, 3, 1, 1, 1, π, γShort, γLong, ω₀,
    hNontriv, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hπ, hπ_ne, hSuper, hMart, hopt_all, hopt_suff,
    hγShort, hγLong, hshort, hlong⟩

end ScenarioAnalysis

end Papers.arxiv_2206_05991
