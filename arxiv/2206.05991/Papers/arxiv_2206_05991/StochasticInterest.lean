module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiguan Chen, Yulin Song, Zengwu Wang,
   Zengting Yuan, "The G-Martingale Approach for G-Utility Maximization", arXiv:2206.05991,
   https://arxiv.org/abs/2206.05991. Original paper copyright (c) 2022 the author(s), licensed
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
  `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy_is_optimal`: explicit optimal
  strategy `\pi_t^* = \big(\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} - \sigma_r\big) /
  (\sigma - \sigma_r)` and Theorem 5.2 of `arXiv:2206.05991`.
* `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy_zero_sigma_r`,
  `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy_short_iff`,
  `Papers.«arxiv-2206.05991».stochasticInterestOptimalStrategy_long_iff`,
  `Papers.«arxiv-2206.05991».stochasticInterest_hypotheses_nonvacuous`: deterministic-rate
  degeneration, long/short position characterization, and joint non-vacuity witness.

## Source correspondence

* `main.tex`: Section 5 (`\label{X_tilde}`, `\label{saim}`,
  `\label{sec}`, `\label{scondition}`, `\label{Z_tilde}`, `\label{zr_tilde}`,
  `\label{sG-fbsde}`, `\label{N1}`, `\label{Gsolve}`, `\label{G_a,b}`, `\label{sop}`,
  `\label{st_2}`, and scenario analysis (1)–(2)).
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

/-- Strict positivity `D_t > 0` of the stochastic bond price. -/
theorem stochasticBondPrice_pos (hW : IsFilteredPreBrownianReal ℱ W P) (r σr : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < stochasticBondPrice hW r σr γ t ω :=
  Real.exp_pos _

/-- Portfolio wealth process `\tilde{X}_t^{x_0, \pi}` in the stochastic interest rate market
(Section 5, eq. `\label{X_tilde}` of `arXiv:2206.05991`). -/
def stochasticInterestWealth (hW : IsFilteredPreBrownianReal ℱ W P) (r σr μ σ c x₀ : ℝ)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ * stochasticBondPrice hW r σr γ t ω *
    Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ π γ s ω' * (σ - σr) * γ s ω') t ω -
      ∫ s in Set.Ioc 0 t,
        ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) - c * π γ s ω) *
          (γ s ω) ^ 2 ∂nnvolume)

/-- Strict positivity `\tilde{X}_t^{x_0, \pi} > 0` whenever `x_0 > 0`. -/
theorem stochasticInterestWealth_pos (hW : IsFilteredPreBrownianReal ℱ W P) (r σr μ σ c : ℝ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω :=
  mul_pos (mul_pos hx₀ (stochasticBondPrice_pos hW r σr γ t ω)) (Real.exp_pos _)

/-- **Sufficient optimality condition in the stochastic interest rate model**
(Proposition 5.1, `\label{sec}` of `arXiv:2206.05991`). -/
theorem stochastic_interest_sufficient_condition (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {U U' : ℝ → ℝ} (hU : IsConcaveOnPos U U') (r σr μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ Γ π_star) (T : ℝ≥0) (m₀ : ℝ)
    (hMart : ∀ π, IsAdmissibleStrategy ℱ Γ π →
      ∃ M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ,
        IsSymmetricGMartingaleFrom ℱ P Γ m₀ M ∧
        ∀ γ ∈ Γ, ∀ ω, M γ T ω =
          U' (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) *
            stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)
    (hBdd : ∀ π, IsAdmissibleStrategy ℱ Γ π →
      IsScenarioIntegrableBdd P Γ
        (fun γ ω ↦ U (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω))) :
    ∀ π, IsAdmissibleStrategy ℱ Γ π →
      extendedLowerExp P Γ
          (fun γ ω ↦ U (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P Γ
          (fun γ ω ↦ U (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω)) := by
  intro π hπ
  obtain ⟨M_star, hM_star, hM_star_eq⟩ := hMart π_star hπ_star
  obtain ⟨M_pi, hM_pi, hM_pi_eq⟩ := hMart π hπ
  have hzero : extendedLowerExp P Γ
      (fun γ ω ↦ U' (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) *
        (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω -
          stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) = 0 := by
    have hdiff_eq :
        extendedLowerExp P Γ
            (fun γ ω ↦ U' (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) *
              (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω -
                stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) =
          extendedLowerExp P Γ (fun γ ω ↦ M_star γ T ω - M_pi γ T ω) := by
      simp only [extendedLowerExp_apply, extendedUpperExp_apply]
      congr 2; ext x; simp only [mem_image, Pi.neg_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        dsimp only; rw [hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        dsimp only; rw [hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
    rw [hdiff_eq]
    exact hM_star.sub_extendedLowerExp_eval_zero hΓ hM_pi T
  have hBddLin : IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ U' (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) *
        (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω -
          stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) := by
    have hsub_bdd :=
      (hM_star.isScenarioIntegrableBdd_eval T).add (hM_pi.isScenarioIntegrableBdd_eval T).neg
    rw [isScenarioIntegrableBdd_iff] at hsub_bdd ⊢
    refine ⟨fun γ hγ ↦ (hsub_bdd.1 γ hγ).congr (.of_forall fun ω ↦ ?_), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
    · convert hsub_bdd.2.1 using 1
      ext x; simp only [mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
    · convert hsub_bdd.2.2 using 1
      ext x; simp only [mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
  have hpoint : ∀ γ ∈ Γ, ∀ ω,
      U' (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) *
          (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω -
            stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω) ≤
        U (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω) -
          U (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω) := by
    intro γ _ ω
    have hx := stochasticInterestWealth_pos hW r σr μ σ c hx₀ π_star γ T ω
    have hy := stochasticInterestWealth_pos hW r σr μ σ c hx₀ π γ T ω
    have h := isConcaveOnPos_iff.mp hU hx hy
    linarith
  have hineq :=
    (extendedLowerExp_mono hΓ ((hBdd π_star hπ_star).add (hBdd π hπ).neg) hBddLin hpoint).trans
      (extendedLowerExp_sub_ge hΓ (hBdd π_star hπ_star) (hBdd π hπ))
  rw [hzero] at hineq
  linarith

private lemma isScenarioIntegrableBdd_congr_ae {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {X Y : (ℝ≥0 → Ω → ℝ) → Ω → ℝ}
    (hX : IsScenarioIntegrableBdd P Γ X) (hXY : ∀ γ ∈ Γ, X γ =ᵐ[P] Y γ) :
    IsScenarioIntegrableBdd P Γ Y := by
  rw [isScenarioIntegrableBdd_iff] at hX ⊢
  have himg : ((fun γ ↦ ∫ ω, Y γ ω ∂P) '' Γ) = (fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ := by
    ext x
    simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ, hγ, integral_congr_ae (hXY γ hγ)⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ, hγ, (integral_congr_ae (hXY γ hγ)).symm⟩
  refine ⟨fun γ hγ ↦ (hX.1 γ hγ).congr (hXY γ hγ), ?_, ?_⟩
  · rw [himg]; exact hX.2.1
  · rw [himg]; exact hX.2.2

private lemma volatilityScenarioSet_bdd (σMin σMax : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M := by
  refine ⟨max |σMin| |σMax|, le_trans (abs_nonneg _) (le_max_left _ _), fun γ hγ ↦ ?_⟩
  rw [mem_volatilityScenarioSet_iff] at hγ
  refine ⟨hγ.isStronglyPredictable, fun t ω ↦ ?_⟩
  exact abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc t ω).1),
      (hγ.mem_Icc t ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Log wealth `\ln \tilde{X}_T^{x_0, \pi}` in the stochastic interest rate model satisfies
`IsScenarioIntegrableBdd` for every admissible strategy `\pi` whenever the scenario set `\Gamma`
is uniformly bounded and strongly predictable. -/
theorem isScenarioIntegrableBdd_log_stochasticInterestWealth
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)}
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r σr μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ Γ π) (T : ℝ≥0) :
    IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) := by
  obtain ⟨M, _, hΓ⟩ := hΓ_bdd
  rw [isAdmissibleStrategy_iff] at hπ
  obtain ⟨K, hK0, hKb⟩ := hπ.2
  let D : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun γ ω ↦
    Real.log x₀ + r * (T : ℝ) - (1 / 2) * σr ^ 2 * gBrownianQuadVar γ T ω +
      (∫ s in Set.Ioc 0 T, π γ s ω * (μ - r) ∂nnvolume) -
      ∫ s in Set.Ioc 0 T,
        ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
          c * π γ s ω) * (γ s ω) ^ 2 ∂nnvolume
  let H : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦
    σr * γ s ω + π γ s ω * (σ - σr) * γ s ω
  have hD_sm : ∀ γ ∈ Γ, StronglyMeasurable (D γ) := by
    intro γ hγ
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hγ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) := (hΓ γ hγ).1
    have hπ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ π γ p.1 p.2) := hπ.1 γ hγ
    have hq_pred : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω) ^ 2) := hγ_sm.pow 2
    have h1_pred : IsStronglyPredictable ℱ (fun s ω ↦ π γ s ω * (μ - r)) :=
      hπ_sm.mul stronglyMeasurable_const
    have h2_pred : IsStronglyPredictable ℱ (fun s ω ↦
        ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
          c * π γ s ω) * (γ s ω) ^ 2) :=
      ((((stronglyMeasurable_const.mul (hπ_sm.pow 2)).mul stronglyMeasurable_const).add
        ((hπ_sm.mul stronglyMeasurable_const).mul stronglyMeasurable_const)).sub
        (stronglyMeasurable_const.mul hπ_sm)).mul (hγ_sm.pow 2)
    have hq_sm : StronglyMeasurable (fun ω ↦ gBrownianQuadVar γ T ω) := by
      have heq : (fun ω ↦ gBrownianQuadVar γ T ω) =
          fun ω ↦ ∫ s in Set.Ioc 0 T, (γ s ω) ^ 2 ∂nnvolume := by
        ext ω; rw [gBrownianQuadVar_apply]
      rw [heq]
      exact (stronglyAdapted_setIntegral_Ioc hq_pred T).mono (ℱ.le T)
    have h1_sm : StronglyMeasurable
        (fun ω ↦ ∫ s in Set.Ioc 0 T, π γ s ω * (μ - r) ∂nnvolume) :=
      (stronglyAdapted_setIntegral_Ioc h1_pred T).mono (ℱ.le T)
    have h2_sm : StronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T,
        ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
          c * π γ s ω) * (γ s ω) ^ 2 ∂nnvolume) :=
      (stronglyAdapted_setIntegral_Ioc h2_pred T).mono (ℱ.le T)
    exact ((stronglyMeasurable_const.sub (stronglyMeasurable_const.mul hq_sm)).add h1_sm).sub
      h2_sm
  let C : ℝ := |Real.log x₀ + r * (T : ℝ)| + (1 / 2) * σr ^ 2 * M ^ 2 * (T : ℝ) +
    K * |μ - r| * (T : ℝ) +
    ((1 / 2) * K ^ 2 * (σ - σr) ^ 2 + K * |σr| * |σ - σr| + |c| * K) * M ^ 2 * (T : ℝ)
  have hD_bdd : ∀ γ ∈ Γ, ∀ ω, |D γ ω| ≤ C := by
    intro γ hγ ω
    have hnnreal : nnvolume.real (Set.Ioc (0 : ℝ≥0) T) = (T : ℝ) := by
      rw [Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
    have hIq : |gBrownianQuadVar γ T ω| ≤ M ^ 2 * (T : ℝ) := by
      rw [gBrownianQuadVar_apply]
      have h := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Set.Ioc 0 T)
        (f := fun s ↦ (γ s ω) ^ 2) measure_Ioc_lt_top fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγ).2 s ω) 2
      simpa [Real.norm_eq_abs, hnnreal] using h
    have hI1 : |∫ s in Set.Ioc 0 T, π γ s ω * (μ - r) ∂nnvolume| ≤ K * |μ - r| * (T : ℝ) := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Set.Ioc 0 T)
        (f := fun s ↦ π γ s ω * (μ - r)) measure_Ioc_lt_top fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hKb γ hγ s ω) (abs_nonneg _)
      simpa [Real.norm_eq_abs, hnnreal] using h
    have hI2 : |∫ s in Set.Ioc 0 T,
          ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
            c * π γ s ω) * (γ s ω) ^ 2 ∂nnvolume| ≤
        ((1 / 2) * K ^ 2 * (σ - σr) ^ 2 + K * |σr| * |σ - σr| + |c| * K) * M ^ 2 * (T : ℝ) := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Set.Ioc 0 T)
        (f := fun s ↦ ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 +
          π γ s ω * σr * (σ - σr) - c * π γ s ω) * (γ s ω) ^ 2)
        measure_Ioc_lt_top fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hcoeff : |(1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 +
            π γ s ω * σr * (σ - σr) - c * π γ s ω| ≤
            (1 / 2) * K ^ 2 * (σ - σr) ^ 2 + K * |σr| * |σ - σr| + |c| * K := by
          refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow, abs_pow,
              sq_abs (σ - σr)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) (hKb γ hγ s ω) 2) (by norm_num))
              (sq_nonneg _)
          · rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hKb γ hγ s ω) (abs_nonneg _)) (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hKb γ hγ s ω) (abs_nonneg _)
        exact mul_le_mul hcoeff (pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγ).2 s ω) 2)
          (sq_nonneg _) (by positivity)
      simpa [Real.norm_eq_abs, hnnreal] using h
    have htri : |D γ ω| ≤ |Real.log x₀ + r * (T : ℝ)| +
        |(1 / 2) * σr ^ 2 * gBrownianQuadVar γ T ω| +
        |∫ s in Set.Ioc 0 T, π γ s ω * (μ - r) ∂nnvolume| +
        |∫ s in Set.Ioc 0 T,
          ((1 / 2) * (π γ s ω) ^ 2 * (σ - σr) ^ 2 + π γ s ω * σr * (σ - σr) -
            c * π γ s ω) * (γ s ω) ^ 2 ∂nnvolume| :=
      (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl))
        le_rfl)
    have hq_term : |(1 / 2) * σr ^ 2 * gBrownianQuadVar γ T ω| ≤
        (1 / 2) * σr ^ 2 * M ^ 2 * (T : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * σr ^ 2)]
      calc (1 / 2) * σr ^ 2 * |gBrownianQuadVar γ T ω|
          ≤ (1 / 2) * σr ^ 2 * (M ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hIq (by positivity)
        _ = (1 / 2) * σr ^ 2 * M ^ 2 * (T : ℝ) := by ring
    exact htri.trans (add_le_add (add_le_add (add_le_add le_rfl hq_term) hI1) hI2)
  have hH_pred : ∀ γ ∈ Γ, IsStronglyPredictable ℱ (H γ) := by
    intro γ hγ
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hγ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) := (hΓ γ hγ).1
    have hπ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ π γ p.1 p.2) := hπ.1 γ hγ
    exact (stronglyMeasurable_const.mul hγ_sm).add
      ((hπ_sm.mul stronglyMeasurable_const).mul hγ_sm)
  have hH_bdd : ∀ γ ∈ Γ, ∃ M' : ℝ, ∀ t ω, |H γ t ω| ≤ M' := by
    intro γ hγ
    refine ⟨(|σr| + K * |σ - σr|) * M, fun t ω ↦ ?_⟩
    dsimp only [H]
    calc |σr * γ t ω + π γ t ω * (σ - σr) * γ t ω|
        ≤ |σr * γ t ω| + |π γ t ω * (σ - σr) * γ t ω| := abs_add_le _ _
      _ = |σr| * |γ t ω| + |π γ t ω| * |σ - σr| * |γ t ω| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |σr| * M + K * |σ - σr| * M :=
          add_le_add (mul_le_mul_of_nonneg_left ((hΓ γ hγ).2 t ω) (abs_nonneg _))
            (mul_le_mul (mul_le_mul_of_nonneg_right (hKb γ hγ t ω) (abs_nonneg _))
              ((hΓ γ hγ).2 t ω) (abs_nonneg _) (mul_nonneg hK0 (abs_nonneg _)))
      _ = (|σr| + K * |σ - σr|) * M := by ring
  have hBdd_sum :=
    isScenarioIntegrableBdd_add_localItoIntegral_of_bdd hW hc hD_sm hD_bdd hH_pred hH_bdd T
  refine isScenarioIntegrableBdd_congr_ae hBdd_sum fun γ hγ ↦ ?_
  have hγ_loc : LocallyBrownianIntegrable ℱ P γ :=
    locallyBrownianIntegrable_of_bdd (hΓ γ hγ).1 (hΓ γ hγ).2
  have h1_pred : IsStronglyPredictable ℱ (fun s ω ↦ σr * γ s ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hγ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) := (hΓ γ hγ).1
    exact stronglyMeasurable_const.mul hγ_sm
  have h1_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ σr * γ s ω) :=
    locallyBrownianIntegrable_of_bdd h1_pred fun s ω ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hΓ γ hγ).2 s ω) (abs_nonneg _)
  have h2_pred : IsStronglyPredictable ℱ (fun s ω ↦ π γ s ω * (σ - σr) * γ s ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hγ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) := (hΓ γ hγ).1
    have hπ_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ π γ p.1 p.2) := hπ.1 γ hγ
    exact (hπ_sm.mul stronglyMeasurable_const).mul hγ_sm
  have h2_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * (σ - σr) * γ s ω) :=
    locallyBrownianIntegrable_of_bdd h2_pred fun s ω ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb γ hγ s ω) (abs_nonneg _))
        ((hΓ γ hγ).2 s ω) (abs_nonneg _) (mul_nonneg hK0 (abs_nonneg _))
  have hcmul := hW.localItoIntegral_const_mul_indist hc σr hγ_loc
  have hadd := hW.localItoIntegral_add_indist hc h1_loc h2_loc
  filter_upwards [hcmul.ae_eq_eval T, hadd.ae_eq_eval T] with ω hω1 hω2
  have hsum_fn : (fun s ω' ↦ σr * γ s ω') + (fun s ω' ↦ π γ s ω' * (σ - σr) * γ s ω') = H γ :=
    rfl
  rw [hsum_fn] at hω2
  rw [stochasticInterestWealth, stochasticBondPrice,
    Real.log_mul (mul_pos hx₀ (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, gBrownian_apply]
  dsimp only [D]
  dsimp only [Pi.add_apply] at hω2
  rw [hω2, hω1]
  ring

/-- Log-utility specialization of Proposition 5.1 (`\label{sec}`), with scenario integrability
and boundedness deduced from the uniform scenario bound `hΓ_bdd` and strategy admissibility. -/
theorem stochastic_interest_log_sufficient_condition (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r σr μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ Γ π_star) (T : ℝ≥0)
    (hRatioMart : ∀ π, IsAdmissibleStrategy ℱ Γ π →
      IsSymmetricGMartingaleFrom ℱ P Γ 1 (fun γ t ω ↦
        stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
          stochasticInterestWealth hW r σr μ σ c x₀ π_star γ t ω)) :
    ∀ π, IsAdmissibleStrategy ℱ Γ π →
      extendedLowerExp P Γ
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P Γ
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π_star γ T ω)) := by
  refine stochastic_interest_sufficient_condition hW hΓ real_log_isConcaveOnPos
    r σr μ σ c hx₀ hπ_star T 1 (fun π hπ ↦ ⟨_, hRatioMart π hπ, fun γ _ ω ↦ ?_⟩)
    (fun _ hπ ↦ isScenarioIntegrableBdd_log_stochasticInterestWealth hW hc hΓ_bdd
      r σr μ σ c hx₀ hπ T)
  ring

end StochasticInterestModel

/-! ### 2. G-FBSDE state-price density, auxiliary BSDE, and Theorem 5.2 -/

section StochasticInterestOptimal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- State-price density `\tilde{Z}_t^*` in the stochastic interest rate model (Step 1,
eqs. `\label{zr_tilde}` and `\label{sG-fbsde}` of `arXiv:2206.05991`):
`d\tilde{Z}_t^* = -\frac{c + \sigma_r(\sigma_r - \sigma)}{\sigma - \sigma_r} \tilde{Z}_t^* dB_t
- \frac{\mu - r}{\sigma - \sigma_r} \tilde{Z}_t^* d\tilde{B}_t`. -/
def stochasticInterestStatePriceProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (r σr μ σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  hW.stochasticExp (fun s ω ↦
    -((c + σr * (σr - σ)) / (σ - σr)) * γ s ω - ((μ - r) / (σ - σr)) * (γ s ω)⁻¹)

/-- Backward linear G-SDE (eq. `\label{zr_tilde}`) satisfied by `\tilde{Z}_t^*`. -/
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
(Theorem 5.2, eq. `\label{sop}` of `arXiv:2206.05991`):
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
theorem isAdmissibleStrategy_stochasticInterestOptimalStrategy {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    (μ r σ σr c : ℝ) :
    IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax)
      (stochasticInterestOptimalStrategy μ r σ σr c) := by
  rw [isAdmissibleStrategy_iff]
  let B : ℝ := max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹|
  refine ⟨fun γ hγ ↦ ?_,
    ⟨((|μ - r| * B + |c|) / |σ - σr| + |σr|) / |σ - σr|, by positivity, fun γ hγ t ω ↦ ?_⟩⟩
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

/-- **Auxiliary BSDE process `N_t`** (Step 2, eqs. `\label{N1}` and `\label{G_a,b}` of
`arXiv:2206.05991`):
`N_t = \exp(-\int_t^T a_s ds - \int_t^T b_s d\langle B \rangle_s)` with `N_T = 1`, where
`a_s = \pi_s^*(\mu - r)` and
`b_s = -\pi_s^*[(\sigma_r + \pi_s^*(\sigma - \sigma_r))(\sigma - \sigma_r) - c]`. -/
def stochasticInterestAuxiliaryBSDE (μ r σ σr c : ℝ) (T : ℝ≥0) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  let πs := stochasticInterestOptimalStrategy μ r σ σr c γ
  Real.exp (-(∫ s in Set.Ioc t T, πs s ω * (μ - r) ∂nnvolume) -
    ∫ s in Set.Ioc t T,
      (-πs s ω * ((σr + πs s ω * (σ - σr)) * (σ - σr) - c)) * (γ s ω) ^ 2 ∂nnvolume)

/-- Terminal condition `N_T = 1` (eq. `\label{N1}`). -/
@[simp]
theorem stochasticInterestAuxiliaryBSDE_terminal (μ r σ σr c : ℝ) (T : ℝ≥0)
    (γ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    stochasticInterestAuxiliaryBSDE μ r σ σr c T γ T ω = 1 := by
  simp [stochasticInterestAuxiliaryBSDE]

/-- **Exact Doléans–Dade ratio identity in the stochastic interest rate model**
(Step 3, display preceding `\label{st_2}` of `arXiv:2206.05991`):
`\tilde{X}_t^{x_0, \pi} / \tilde{X}_t^{x_0, \pi^*}` is `P`-indistinguishable from
`\mathcal{E}([\pi(\sigma - \sigma_r) - \frac{c}{\sigma - \sigma_r} + \sigma_r] \bullet B
- \frac{\mu - r}{\sigma - \sigma_r} \bullet \tilde{B})_t`. -/
theorem stochasticInterestWealth_div_optimal_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r σr μ : ℝ) {σ : ℝ} (hσr : σ ≠ σr)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π) :
    (fun t ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
        stochasticInterestWealth hW r σr μ σ c x₀
          (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) ≡ᵐ[P]
      hW.stochasticExp (fun s ω ↦
        (π γ s ω * (σ - σr) - c / (σ - σr) + σr) * γ s ω -
          ((μ - r) / (σ - σr)) * (γ s ω)⁻¹) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdiff_ne : σ - σr ≠ 0 := sub_ne_zero.mpr hσr
  have hπ_star := isAdmissibleStrategy_stochasticInterestOptimalStrategy
    (ℱ := ℱ) (σMax := σMax) hσ0 μ r σ σr c
  rw [isAdmissibleStrategy_iff] at hπ hπ_star
  have hγΓ : γ ∈ volatilityScenarioSet ℱ σMin σMax := mem_volatilityScenarioSet_iff.mpr hγ
  obtain ⟨K₁, hK₁, hKb₁⟩ := hπ.2
  obtain ⟨K₂, hK₂, hKb₂⟩ := hπ_star.2
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
      (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * (σ - σr) * γ s ω
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    stochasticInterestOptimalStrategy μ r σ σr c γ s ω * (σ - σr) * γ s ω
  have hH₁_pred : IsStronglyPredictable ℱ H₁ :=
    (StronglyMeasurable.mul (hπ.1 γ hγΓ) stronglyMeasurable_const).mul hγ.isStronglyPredictable
  have hH₂_pred : IsStronglyPredictable ℱ H₂ :=
    (StronglyMeasurable.mul (hπ_star.1 γ hγΓ) stronglyMeasurable_const).mul
      hγ.isStronglyPredictable
  have hH₁_bdd : ∀ s ω, |H₁ s ω| ≤ K₁ * |σ - σr| * M := fun s ω ↦ by
    dsimp only [H₁]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb₁ γ hγΓ s ω) (abs_nonneg _)) (hγb s ω)
      (abs_nonneg _) (mul_nonneg hK₁ (abs_nonneg _))
  have hH₂_bdd : ∀ s ω, |H₂ s ω| ≤ K₂ * |σ - σr| * M := fun s ω ↦ by
    dsimp only [H₂]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb₂ γ hγΓ s ω) (abs_nonneg _)) (hγb s ω)
      (abs_nonneg _) (mul_nonneg hK₂ (abs_nonneg _))
  have hsub_I := hW.localItoIntegral_sub_indist hc
    (locallyBrownianIntegrable_of_bdd hH₁_pred hH₁_bdd)
    (locallyBrownianIntegrable_of_bdd hH₂_pred hH₂_bdd)
  filter_upwards [hsub_I] with ω hω t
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
  have hint_A (p : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (hp : IsStronglyPredictable ℱ (p γ))
      {Kp : ℝ} (hKpb : ∀ s ω', |p γ s ω'| ≤ Kp) :
      IntegrableOn (fun s ↦ p γ s ω * (μ - r)) (Set.Ioc 0 t) nnvolume := by
    have hsm : StronglyMeasurable (fun s ↦ p γ s ω * (μ - r)) :=
      ((StronglyMeasurable.mul hp stronglyMeasurable_const).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    refine Integrable.mono'
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Kp * |μ - r|))
      hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hKpb s ω) (abs_nonneg _)
  have hint_B (p : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (hp : IsStronglyPredictable ℱ (p γ))
      {Kp : ℝ} (hKpb : ∀ s ω', |p γ s ω'| ≤ Kp) :
      IntegrableOn (fun s ↦
        ((1 / 2) * (p γ s ω) ^ 2 * (σ - σr) ^ 2 + p γ s ω * σr * (σ - σr) - c * p γ s ω) *
          (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
    have hsm : StronglyMeasurable (fun s ↦
        ((1 / 2) * (p γ s ω) ^ 2 * (σ - σr) ^ 2 + p γ s ω * σr * (σ - σr) - c * p γ s ω) *
          (γ s ω) ^ 2) :=
      ((((((stronglyMeasurable_const.mul (hp.pow 2)).mul stronglyMeasurable_const).add
        ((StronglyMeasurable.mul hp stronglyMeasurable_const).mul stronglyMeasurable_const)).sub
        (stronglyMeasurable_const.mul hp)).mul
        (hγ.isStronglyPredictable.pow 2)).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    have hKp : 0 ≤ Kp := (abs_nonneg (p γ 0 ω)).trans (hKpb 0 ω)
    refine Integrable.mono'
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := ((1 / 2) * Kp ^ 2 * (σ - σr) ^ 2 + Kp * |σr| * |σ - σr| + |c| * Kp) * M ^ 2))
      hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg (γ s ω)) (hγb s ω) 2)
      (sq_nonneg |γ s ω|)
      (by positivity : 0 ≤ (1 / 2) * Kp ^ 2 * (σ - σr) ^ 2 + Kp * |σr| * |σ - σr| + |c| * Kp)
    calc |(1 / 2) * p γ s ω ^ 2 * (σ - σr) ^ 2 + p γ s ω * σr * (σ - σr) - c * p γ s ω|
        ≤ |(1 / 2) * p γ s ω ^ 2 * (σ - σr) ^ 2 + p γ s ω * σr * (σ - σr)| +
            |c * p γ s ω| := abs_sub _ _
      _ ≤ |(1 / 2) * p γ s ω ^ 2 * (σ - σr) ^ 2| + |p γ s ω * σr * (σ - σr)| +
            |c * p γ s ω| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (1 / 2) * Kp ^ 2 * (σ - σr) ^ 2 + Kp * |σr| * |σ - σr| + |c| * Kp := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_pow, abs_sq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg (p γ s ω)) (hKpb s ω) 2)
                (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg (σ - σr))
          · rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hKpb s ω) (abs_nonneg σr)) (abs_nonneg (σ - σr))
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hKpb s ω) (abs_nonneg c)
  have hint_Q : IntegrableOn (fun s ↦ (1 / 2) * ((H₁ - H₂) s ω) ^ 2)
      (Set.Ioc 0 t) nnvolume := by
    have hsm : StronglyMeasurable (fun s ↦ (1 / 2) * ((H₁ - H₂) s ω) ^ 2) :=
      ((stronglyMeasurable_const.mul ((hH₁_pred.sub hH₂_pred).pow 2)).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    refine Integrable.mono'
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := (1 / 2) * (K₁ * |σ - σr| * M + K₂ * |σ - σr| * M) ^ 2))
      hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc |(H₁ - H₂) s ω| ≤ |H₁ s ω| + |H₂ s ω| := abs_sub _ _
      _ ≤ K₁ * |σ - σr| * M + K₂ * |σ - σr| * M := add_le_add (hH₁_bdd s ω) (hH₂_bdd s ω)
  have hA1 := hint_A π (hπ.1 γ hγΓ) (hKb₁ γ hγΓ)
  have hA2 := hint_A (stochasticInterestOptimalStrategy μ r σ σr c) (hπ_star.1 γ hγΓ) (hKb₂ γ hγΓ)
  have hB1 := hint_B π (hπ.1 γ hγΓ) (hKb₁ γ hγΓ)
  have hB2 := hint_B (stochasticInterestOptimalStrategy μ r σ σr c) (hπ_star.1 γ hγΓ) (hKb₂ γ hγΓ)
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
      ← integral_sub hAB1 hAB2, ← integral_add hAB12 hint_Q]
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

/-- For every admissible strategy `\pi \in \Pi`, the wealth ratio
`\tilde{X}_t^{x_0, \pi} / \tilde{X}_t^{x_0, \pi^*}` is a symmetric `G`-martingale starting at
`1`. -/
theorem stochasticInterestWealth_div_optimal_isSymmetricGMartingale
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r σr μ : ℝ) {σ : ℝ} (hσr : σ ≠ σr)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π) :
    IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
        stochasticInterestWealth hW r σr μ σ c x₀
          (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_unfold := isAdmissibleStrategy_iff.mp hπ
  let H_ratio : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦
    (π γ s ω * (σ - σr) - c / (σ - σr) + σr) * γ s ω - ((μ - r) / (σ - σr)) * (γ s ω)⁻¹
  have hMart_exp : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ ↦ hW.stochasticExp (H_ratio γ)) := by
    refine IsSymmetricGMartingaleFrom.stochasticExp_of_bdd hW hc _ _ (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
    · have hγ' := mem_volatilityScenarioSet_iff.mp hγ
      have hinv : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω)⁻¹) := by
        change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
        exact (hγ'.isStronglyPredictable.measurable.inv).stronglyMeasurable
      exact ((((StronglyMeasurable.mul (hπ_unfold.1 γ hγ) stronglyMeasurable_const).sub
        stronglyMeasurable_const).add
        stronglyMeasurable_const).mul hγ'.isStronglyPredictable).sub
        (stronglyMeasurable_const.mul hinv)
    · obtain ⟨K, _, hKb⟩ := hπ_unfold.2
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
                    (add_le_add (mul_le_mul_of_nonneg_right (hKb γ hγ t ω) (abs_nonneg (σ - σr)))
                      le_rfl) le_rfl
  have hadapt : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      StronglyAdapted ℱ (fun t ω ↦ stochasticInterestWealth hW r σr μ σ c x₀ π γ t ω /
        stochasticInterestWealth hW r σr μ σ c x₀
          (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω) := by
    intro γ hγ
    have hγ' := mem_volatilityScenarioSet_iff.mp hγ
    have hπ_star := isAdmissibleStrategy_iff.mp
      (isAdmissibleStrategy_stochasticInterestOptimalStrategy
        (ℱ := ℱ) (σMax := σMax) hσ0 μ r σ σr c)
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
    exact (hadapt_exp π (hπ_unfold.1 γ hγ) t).div
      (hadapt_exp (stochasticInterestOptimalStrategy μ r σ σr c) (hπ_star.1 γ hγ) t)
  exact hMart_exp.congr_of_indist hadapt fun γ hγ ↦
    (stochasticInterestWealth_div_optimal_indist hW hc hσ0
      (mem_volatilityScenarioSet_iff.mp hγ) r σr μ hσr c hx₀ hπ).symm

/-- **Theorem 5.2 (`\label{st_2}`)**: in the stochastic interest rate model (`\sigma \ne
\sigma_r`) with log-utility `U(x) = \ln x`, the strategy
`\pi_t^* = \big(\frac{(\mu - r)\rho_t + c}{\sigma - \sigma_r} - \sigma_r\big) / (\sigma - \sigma_r)`
maximizes `\mathcal{E}[\ln(\tilde{X}_T^{x_0, \pi})]` over all admissible strategies
`\pi \in \Pi`. -/
theorem stochasticInterestOptimalStrategy_is_optimal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r σr μ : ℝ) {σ : ℝ} (hσr : σ ≠ σr)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    ∀ π, IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW r σr μ σ c x₀
            (stochasticInterestOptimalStrategy μ r σ σr c) γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact stochastic_interest_log_sufficient_condition hW hc (nonempty_volatilityScenarioSet ℱ hσ)
    (volatilityScenarioSet_bdd σMin σMax) r σr μ σ c hx₀
    (isAdmissibleStrategy_stochasticInterestOptimalStrategy hσ0 μ r σ σr c) T
    (fun _ hπ ↦ stochasticInterestWealth_div_optimal_isSymmetricGMartingale hW hc hσ0
      r σr μ hσr c hx₀ hπ)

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
simultaneously instantiating `stochasticInterestOptimalStrategy_is_optimal`,
`stochastic_interest_log_sufficient_condition`, `stochasticInterestOptimalStrategy_short_iff`,
and `stochasticInterestOptimalStrategy_long_iff`. -/
theorem stochasticInterest_hypotheses_nonvacuous :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (σMin σMax r σr μ σ c x₀ : ℝ) (T : ℝ≥0)
      (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
      (γShort γLong : ℝ≥0 → Ω → ℝ) (ω₀ : Ω),
      Nontrivial Ω ∧ 0 < σMin ∧ σMin < σMax ∧ (0 : ℝ≥0) < T ∧
      0 < r ∧ r < μ ∧ 0 < c ∧ 0 < σ ∧ σ ≠ σr ∧ 0 < x₀ ∧
      IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π ∧
      π ≠ stochasticInterestOptimalStrategy μ r σ σr c ∧
      (∀ π', IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π' →
        IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1 (fun γ t ω ↦
          stochasticInterestWealth hW r σr μ σ c x₀ π' γ t ω /
            stochasticInterestWealth hW r σr μ σ c x₀
              (stochasticInterestOptimalStrategy μ r σ σr c) γ t ω)) ∧
      (∀ π', IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π' →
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
  have hπ : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ 1 2) π :=
    isAdmissibleStrategy_const ℱ (volatilityScenarioSet ℱ 1 2) 0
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
  have hMart : ∀ π', IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ 1 2) π' →
      IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ 1 2) 1 (fun γ t ω ↦
        stochasticInterestWealth hW 1 2 3 3 1 1 π' γ t ω /
          stochasticInterestWealth hW 1 2 3 3 1 1
            (stochasticInterestOptimalStrategy 3 1 3 2 1) γ t ω) :=
    fun _ hπ' ↦ stochasticInterestWealth_div_optimal_isSymmetricGMartingale hW hc
      (by norm_num) 1 2 3 (by norm_num) 1 (by norm_num) hπ'
  have hopt_all : ∀ π', IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ 1 2) π' →
      extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW 1 2 3 3 1 1 π' γ 1 ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
          (fun γ ω ↦ Real.log (stochasticInterestWealth hW 1 2 3 3 1 1
            (stochasticInterestOptimalStrategy 3 1 3 2 1) γ 1 ω)) :=
    stochasticInterestOptimalStrategy_is_optimal hW hc (by norm_num) (by norm_num)
      1 2 3 (by norm_num) 1 (by norm_num) 1
  have hopt_suff : extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
        (fun γ ω ↦ Real.log (stochasticInterestWealth hW 1 2 3 3 1 1 π γ 1 ω)) ≤
      extendedLowerExp P (volatilityScenarioSet ℱ 1 2)
        (fun γ ω ↦ Real.log (stochasticInterestWealth hW 1 2 3 3 1 1
          (stochasticInterestOptimalStrategy 3 1 3 2 1) γ 1 ω)) :=
    stochastic_interest_log_sufficient_condition hW hc
      (nonempty_volatilityScenarioSet ℱ (by norm_num : (1 : ℝ) ≤ 2))
      (volatilityScenarioSet_bdd 1 2) 1 2 3 3 1 (by norm_num)
      (isAdmissibleStrategy_stochasticInterestOptimalStrategy (by norm_num) 3 1 3 2 1) 1 hMart π hπ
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
    by norm_num, by norm_num, by norm_num, hπ, hπ_ne, hMart, hopt_all, hopt_suff,
    hγShort, hγLong, hshort, hlong⟩

end ScenarioAnalysis

end Papers.arxiv_2206_05991
