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

public import Papers.arxiv_2206_05991.SufficientCondition

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Uniqueness
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Explicit Optimal Strategy for Log-Utility via G-FBSDEs

This module formalizes the core Section 4 results of Chen–Song–Wang–Yuan (`arXiv:2206.05991`):
the coupled linear `G`-FBSDE system, the auxiliary backward process `M_t`, and the explicit
log-utility optimal portfolio strategy `\pi_t^* = \frac{(\mu - r)\rho_t + c}{\sigma^2}`
(economic comparative statics and Corollary 4.3 generalizations appear in
`Papers.«arxiv-2206.05991».LogUtilityExtensions`).

## Main declarations

* `Papers.«arxiv-2206.05991».girsanovStatePriceProcess`,
  `Papers.«arxiv-2206.05991».girsanovStatePriceProcess_is_symmetricGMartingale`,
  `Papers.«arxiv-2206.05991».girsanovStatePriceProcess_sde_indist`,
  `Papers.«arxiv-2206.05991».girsanov_drift_removal_product_indist`: `G`-Girsanov state-price
  density `Z_t^*` solving `dZ_t^* = -\frac{c}{\sigma} Z_t^* dB_t - \frac{\mu - r}{\sigma} Z_t^*
  d\tilde{B}_t` and removing market drift.
* `Papers.«arxiv-2206.05991».discountedWealth_sde_indist`,
  `Papers.«arxiv-2206.05991».SolvesLogUtilityGFBSDE`,
  `Papers.«arxiv-2206.05991».log_utility_gfbsde_of_symmetricGMartingale_ratio`,
  `Papers.«arxiv-2206.05991».statePrice_eq_condExp_div_lowerExp`,
  `Papers.«arxiv-2206.05991».log_utility_gfbsde_of_optimalLogStrategy`: forward wealth SDE and
  Lemma 4.1 (`G`-FBSDE characterization, uniqueness, and conditional-expectation representation).
* `Papers.«arxiv-2206.05991».auxiliaryBSDEProcess`,
  `Papers.«arxiv-2206.05991».auxiliaryBSDEProcess_div_wealth_indist`: auxiliary backward
  process `M_t` solving `dM_t = a_t M_t dt + b_t M_t d\langle B \rangle_t`, `M_T = 1`.
* `Papers.«arxiv-2206.05991».optimalLogStrategy`,
  `Papers.«arxiv-2206.05991».isAdmissibleStrategy_optimalLogStrategy`,
  `Papers.«arxiv-2206.05991».discountedWealth_div_optimalLogStrategy_indist`,
  `Papers.«arxiv-2206.05991».discountedWealth_div_optimalLogStrategy_isSymmetricGMartingale`,
  `Papers.«arxiv-2206.05991».optimalLogStrategy_is_optimal`: explicit optimal strategy and
  Theorem 4.2 of `arXiv:2206.05991`.

## Source correspondence

* `main.tex`: Section 4 (`\label{Z}`, `\label{G_SDE}`,
  `\label{fbsde}`, `\label{zr}`, `\label{t_1}`, `\label{A1}`, `\label{a,b}`, `\label{mx}`,
  `\label{ops}`, and Corollary 4.3).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_05991

/-! ### 1. G-Girsanov state-price process Z_t^* and coupled linear G-FBSDEs -/

section GFBSDEAndGirsanov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Girsanov state-price density process
`Z_t^* = \mathcal{E}(-\frac{c}{\sigma} \bullet B - \frac{\mu - r}{\sigma} \bullet \tilde{B})_t`
solving `dZ_t^* = -\frac{c}{\sigma} Z_t^* dB_t - \frac{\mu - r}{\sigma} Z_t^* d\tilde{B}_t`
(Section 4, eqs. `\label{fbsde}` and `\label{zr}` of `arXiv:2206.05991`). -/
def girsanovStatePriceProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (r μ σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  hW.stochasticExp (fun s ω ↦ -(c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹)

private lemma girsanovIntegrand_pred {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (a b : ℝ) :
    IsStronglyPredictable ℱ (fun s ω ↦ a * γ s ω + b * (γ s ω)⁻¹) := by
  have hinv : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω)⁻¹) := by
    change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
    exact (hγ.isStronglyPredictable.measurable.inv).stronglyMeasurable
  exact (stronglyMeasurable_const.mul hγ.isStronglyPredictable).add
    (stronglyMeasurable_const.mul hinv)

private lemma girsanovIntegrand_bdd {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (a b : ℝ) :
    ∀ s ω, |a * γ s ω + b * (γ s ω)⁻¹| ≤ |a| * max |σMin| |σMax| + |b| * σMin⁻¹ := by
  intro s ω
  have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω).1
  have hγb : |γ s ω| ≤ max |σMin| |σMax| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
      (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hinvb : |(γ s ω)⁻¹| ≤ σMin⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_anti₀ hσ0 (hγ.mem_Icc s ω).1
  calc |a * γ s ω + b * (γ s ω)⁻¹|
      ≤ |a * γ s ω| + |b * (γ s ω)⁻¹| := abs_add_le _ _
    _ = |a| * |γ s ω| + |b| * |(γ s ω)⁻¹| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * max |σMin| |σMax| + |b| * σMin⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left hγb (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hinvb (abs_nonneg _))

/-- `girsanovStatePriceProcess` is a symmetric `G`-martingale starting at `1`. -/
theorem girsanovStatePriceProcess_is_symmetricGMartingale
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r μ σ c : ℝ) :
    IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (girsanovStatePriceProcess hW r μ σ c) := by
  refine IsSymmetricGMartingaleFrom.stochasticExp_of_bdd hW hc _ _ (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
  · simpa [sub_eq_add_neg, neg_mul] using
      girsanovIntegrand_pred (mem_volatilityScenarioSet_iff.mp hγ) (-(c / σ)) (-((μ - r) / σ))
  · refine ⟨|-(c / σ)| * max |σMin| |σMax| + |-((μ - r) / σ)| * σMin⁻¹, by positivity,
      fun t ω ↦ ?_⟩
    simpa [sub_eq_add_neg, neg_mul] using
      girsanovIntegrand_bdd hσ0 (mem_volatilityScenarioSet_iff.mp hγ)
        (-(c / σ)) (-((μ - r) / σ)) t ω

/-- **Backward linear G-SDE** (eq. `\label{zr}` of `arXiv:2206.05991`):
`Z_t^* = 1 + \int_0^t Z_s^* (-\frac{c}{\sigma} dB_s - \frac{\mu - r}{\sigma} d\tilde{B}_s)`
up to `P`-indistinguishability. -/
theorem girsanovStatePriceProcess_sde_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r μ σ c : ℝ) :
    girsanovStatePriceProcess hW r μ σ c γ ≡ᵐ[P]
      fun t ω ↦ 1 + hW.localItoIntegral
        (fun s ω' ↦ girsanovStatePriceProcess hW r μ σ c γ s ω' *
          (-(c / σ) * γ s ω' - ((μ - r) / σ) * (γ s ω')⁻¹)) t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ -(c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹) := by
    simpa [sub_eq_add_neg, neg_mul] using girsanovIntegrand_pred hγ (-(c / σ)) (-((μ - r) / σ))
  have hbdd : ∀ t ω, |-(c / σ) * γ t ω - ((μ - r) / σ) * (γ t ω)⁻¹| ≤
      |-(c / σ)| * max |σMin| |σMax| + |-((μ - r) / σ)| * σMin⁻¹ := fun t ω ↦ by
    simpa [sub_eq_add_neg, neg_mul] using
      girsanovIntegrand_bdd hσ0 hγ (-(c / σ)) (-((μ - r) / σ)) t ω
  exact hW.stochasticExp_eq_one_add_localItoIntegral_indist hc
    (locallyBrownianIntegrable_of_bdd hpred hbdd)

private lemma abs_scenario_le_max {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (s : ℝ≥0) (ω : Ω) :
    |γ s ω| ≤ max |σMin| |σMax| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
    (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma integrableOn_section_of_isStronglyPredictable_bdd
    {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f)
    {C : ℝ} (hC : ∀ s ω, |f s ω| ≤ C) (t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s ↦ f s ω) (Set.Ioc 0 t) nnvolume := by
  have hsm : StronglyMeasurable (fun s ↦ f s ω) :=
    ((hf.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable
  refine Integrable.mono'
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C))
    hsm.aestronglyMeasurable (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs]; exact hC s ω)

/-- **G-Girsanov drift-removal identity** (Theorem 2.7 `\label{GT}` & Lemma 4.1 `\label{G_SDE}`):
for unit strategy `\pi \equiv 1`, the product `Z_t^* \bar{X}_t^{x_0, 1}` is `P`-indistinguishable
from the driftless symmetric `G`-martingale
`x_0 \mathcal{E}((\sigma - c/\sigma) \bullet B - \frac{\mu - r}{\sigma} \bullet \tilde{B})_t`. -/
theorem girsanov_drift_removal_product_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (c x₀ : ℝ) :
    (fun t ω ↦ girsanovStatePriceProcess hW r μ σ c γ t ω *
        discountedWealth hW r μ σ c x₀ (fun _ _ _ ↦ 1) γ t ω) ≡ᵐ[P]
      fun t ω ↦ x₀ * hW.stochasticExp
        (fun s ω' ↦ (σ - c / σ) * γ s ω' - ((μ - r) / σ) * (γ s ω')⁻¹) t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ -(c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ 1 * σ * γ s ω
  have hH₁_pred : IsStronglyPredictable ℱ H₁ := by
    simpa [H₁, sub_eq_add_neg, neg_mul] using girsanovIntegrand_pred hγ (-(c / σ)) (-((μ - r) / σ))
  have hH₂_pred : IsStronglyPredictable ℱ H₂ :=
    (stronglyMeasurable_const.mul stronglyMeasurable_const).mul hγ.isStronglyPredictable
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦ abs_scenario_le_max hγ s ω
  have hH₁_bdd : ∀ s ω, |H₁ s ω| ≤
      |-(c / σ)| * M + |-((μ - r) / σ)| * σMin⁻¹ := fun s ω ↦ by
    simpa [H₁, M, sub_eq_add_neg, neg_mul] using
      girsanovIntegrand_bdd hσ0 hγ (-(c / σ)) (-((μ - r) / σ)) s ω
  have hH₂_bdd : ∀ s ω, |H₂ s ω| ≤ (1 * |σ|) * M := fun s ω ↦ by
    dsimp only [H₂]; rw [abs_mul, abs_mul, abs_one]
    exact mul_le_mul_of_nonneg_left (hγb s ω) (by positivity)
  have hmul := hW.stochasticExp_mul_indist hc
    (locallyBrownianIntegrable_of_bdd hH₁_pred hH₁_bdd)
    (locallyBrownianIntegrable_of_bdd hH₂_pred hH₂_bdd)
  filter_upwards [hmul] with ω hω t
  have hW_eq := discountedWealth_eq_mul_stochasticExp hW hγ
    (mem_volatilityScenarioSet_iff.mpr hγ) (isAdmissibleStrategy_const ℱ _ 1) r μ σ c x₀ t ω
  rw [girsanovStatePriceProcess, hW_eq, ← mul_assoc, ← mul_assoc,
    mul_comm (hW.stochasticExp _ t ω) x₀, mul_assoc x₀, mul_assoc x₀]
  congr 1
  have hprod : hW.stochasticExp H₁ t ω * hW.stochasticExp H₂ t ω =
      hW.stochasticExp (H₁ + H₂) t ω * Real.exp (itoCovariation H₁ H₂ t ω) := hω t
  rw [mul_right_comm (hW.stochasticExp _ t ω), hprod]
  have hsum_eq : H₁ + H₂ = fun s ω' ↦ (σ - c / σ) * γ s ω' - ((μ - r) / σ) * (γ s ω')⁻¹ := by
    ext s ω'; simp only [Pi.add_apply, H₁, H₂]; ring
  have hcov : itoCovariation H₁ H₂ t ω =
      -(∫ s in Set.Ioc 0 t, 1 * ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) := by
    rw [itoCovariation_apply]
    have hmeas : IntegrableOn (fun s ↦ 1 * ((μ - r) + c * (γ s ω) ^ 2))
        (Set.Ioc 0 t) nnvolume :=
      integrableOn_section_of_isStronglyPredictable_bdd
        (show IsStronglyPredictable ℱ (fun s ω' ↦ 1 * ((μ - r) + c * (γ s ω') ^ 2)) from
          stronglyMeasurable_const.mul
            (stronglyMeasurable_const.add
              (stronglyMeasurable_const.mul (hγ.isStronglyPredictable.pow 2))))
        (C := |μ - r| + |c| * M ^ 2) (fun s ω' ↦ by
          rw [one_mul]
          calc |μ - r + c * γ s ω' ^ 2| ≤ |μ - r| + |c * γ s ω' ^ 2| := abs_add_le _ _
            _ = |μ - r| + |c| * |γ s ω'| ^ 2 := by rw [abs_mul, abs_pow]
            _ ≤ |μ - r| + |c| * M ^ 2 :=
                add_le_add_right (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (abs_nonneg _) (abs_scenario_le_max hγ s ω') 2)
                  (abs_nonneg _)) _) t ω
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω).1
    simp only [H₁, H₂]
    field_simp [hσ, hpos.ne']
    ring
  rw [hsum_eq, hcov, mul_assoc (hW.stochasticExp _ t ω), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

private lemma isStronglyPredictable_discountedWealth
    (hW : IsFilteredPreBrownianReal ℱ W P) {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r μ σ c x₀ : ℝ)
    {p : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hp : IsStronglyPredictable ℱ (p γ)) :
    IsStronglyPredictable ℱ (discountedWealth hW r μ σ c x₀ p γ) := by
  have hp1 : IsStronglyPredictable ℱ (fun s ω ↦ p γ s ω * (μ - r)) :=
    StronglyMeasurable.mul hp stronglyMeasurable_const
  have hp3 : IsStronglyPredictable ℱ
      (fun s ω ↦ (p γ s ω * c - (1 / 2) * (p γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2) :=
    ((StronglyMeasurable.mul hp stronglyMeasurable_const).sub
      ((stronglyMeasurable_const.mul (hp.pow 2)).mul stronglyMeasurable_const)).mul
      (hγ.isStronglyPredictable.pow 2)
  have heq : discountedWealth hW r μ σ c x₀ p γ =
      fun t ω ↦ x₀ * Real.exp ((∫ s in Set.Ioc 0 t, p γ s ω * (μ - r) ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ p γ s ω' * σ * γ s ω') t ω +
        ∫ s in Set.Ioc 0 t,
          (p γ s ω * c - (1 / 2) * (p γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume) := by
    ext t ω; exact discountedWealth_apply hW r μ σ c x₀ p γ t ω
  rw [heq]
  have ha1 := isStronglyPredictable_integral_Ioc hp1
  have ha2 := hW.isStronglyPredictable_localItoIntegral (fun s ω' ↦ p γ s ω' * σ * γ s ω')
  have ha3 := isStronglyPredictable_integral_Ioc hp3
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact stronglyMeasurable_const.mul
    (Real.continuous_exp.stronglyMeasurable.comp_measurable ((ha1.add ha2).add ha3).measurable)

private lemma discountedWealth_zero_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ)
    (r μ σ c x₀ : ℝ) :
    discountedWealth hW r μ σ c x₀ (fun _ _ _ ↦ 0) γ ≡ᵐ[P] fun _ _ ↦ x₀ := by
  have h0_it := hW.localItoIntegral_const_mul_indist hc (0 : ℝ)
    (locallyBrownianIntegrable_of_isVolatilityScenario hγ)
  filter_upwards [h0_it] with ω h0ω t
  have hfn : (fun s ω' ↦ (0 : ℝ) * σ * γ s ω') = fun s ω' ↦ (0 : ℝ) * γ s ω' := by
    ext s ω'; ring
  rw [discountedWealth_apply, hfn, h0ω t]
  simp

private lemma integrableOn_strategyLogDrift_parts {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (μ r σ c : ℝ)
    {p : ℝ≥0 → Ω → ℝ} (hp : IsStronglyPredictable ℱ p)
    {Kp : ℝ} (hKp : ∀ s ω, |p s ω| ≤ Kp) (t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s ↦ p s ω * (μ - r)) (Set.Ioc 0 t) nnvolume ∧
      IntegrableOn (fun s ↦ (p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2)
        (Set.Ioc 0 t) nnvolume := by
  have hKp0 : 0 ≤ Kp := (abs_nonneg _).trans (hKp 0 ω)
  refine ⟨integrableOn_section_of_isStronglyPredictable_bdd
      (show IsStronglyPredictable ℱ (fun s ω' ↦ p s ω' * (μ - r)) from
        StronglyMeasurable.mul hp stronglyMeasurable_const)
      (fun s ω' ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKp s ω') (abs_nonneg _)) t ω,
    integrableOn_section_of_isStronglyPredictable_bdd
      (show IsStronglyPredictable ℱ
          (fun s ω' ↦ (p s ω' * c - (1 / 2) * (p s ω') ^ 2 * σ ^ 2) * (γ s ω') ^ 2) from
        ((StronglyMeasurable.mul hp stronglyMeasurable_const).sub
          ((stronglyMeasurable_const.mul (hp.pow 2)).mul stronglyMeasurable_const)).mul
          (hγ.isStronglyPredictable.pow 2))
      (C := (Kp * |c| + (1 / 2) * Kp ^ 2 * σ ^ 2) * (max |σMin| |σMax|) ^ 2) fun s ω' ↦ by
        rw [abs_mul, abs_pow]
        refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) (abs_scenario_le_max hγ s ω') 2)
          (sq_nonneg _) (by positivity)
        calc |p s ω' * c - (1 / 2) * (p s ω') ^ 2 * σ ^ 2|
            ≤ |p s ω' * c| + |(1 / 2) * (p s ω') ^ 2 * σ ^ 2| := abs_sub _ _
          _ ≤ Kp * |c| + (1 / 2) * Kp ^ 2 * σ ^ 2 := by
              refine add_le_add ?_ ?_
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKp s ω') (abs_nonneg _)
              · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
                  abs_pow, abs_sq]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (abs_nonneg _) (hKp s ω') 2)
                    (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg σ)
      t ω⟩

/-- **Forward discounted wealth G-SDE** (`\label{bar_X}` / `\label{fbsde}` of
`arXiv:2206.05991`): for every admissible strategy `\pi \in \Pi` and volatility scenario
`\gamma \in \Gamma`, the discounted wealth `\bar{X}_t^{x_0, \pi}` is `P`-indistinguishable from
`x_0 + \int_0^t \pi_s \bar{X}_s ((\mu - r) ds + c d\langle B \rangle_s) +
\int_0^t \pi_s \bar{X}_s \sigma dB_s`. -/
theorem discountedWealth_sde_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ)
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hγΓ : γ ∈ Γ) {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ Γ π) (r μ σ c x₀ : ℝ) :
    discountedWealth hW r μ σ c x₀ π γ ≡ᵐ[P] fun t ω ↦
      x₀ + (∫ s in Set.Ioc 0 t,
          π γ s ω * discountedWealth hW r μ σ c x₀ π γ s ω *
            ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦
          π γ s ω' * discountedWealth hW r μ σ c x₀ π γ s ω' * σ * γ s ω') t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_u := isAdmissibleStrategy_iff.mp hπ
  obtain ⟨K, hK0, hKb⟩ := hπ_u.2
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ * γ s ω
  have hH_pred : IsStronglyPredictable ℱ H :=
    (StronglyMeasurable.mul (hπ_u.1 γ hγΓ) stronglyMeasurable_const).mul hγ.isStronglyPredictable
  have hH_bdd : ∀ s ω, |H s ω| ≤ K * |σ| * max |σMin| |σMax| := fun s ω ↦ by
    dsimp only [H]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb γ hγΓ s ω) (abs_nonneg _))
      (abs_scenario_le_max hγ s ω) (abs_nonneg _) (mul_nonneg hK0 (abs_nonneg _))
  have hH_loc : LocallyBrownianIntegrable ℱ P H := locallyBrownianIntegrable_of_bdd hH_pred hH_bdd
  let b₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * (μ - r)
  let b₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
  let b : ℝ≥0 → Ω → ℝ := fun s ω ↦ b₁ s ω + b₂ s ω
  have hb₁_pred : IsStronglyPredictable ℱ b₁ :=
    StronglyMeasurable.mul (hπ_u.1 γ hγΓ) stronglyMeasurable_const
  have hb₂_pred : IsStronglyPredictable ℱ b₂ :=
    ((StronglyMeasurable.mul (hπ_u.1 γ hγΓ) stronglyMeasurable_const).sub
      ((stronglyMeasurable_const.mul ((hπ_u.1 γ hγΓ).pow 2)).mul stronglyMeasurable_const)).mul
      (hγ.isStronglyPredictable.pow 2)
  have hparts (t : ℝ≥0) (ω : Ω) :=
    integrableOn_strategyLogDrift_parts hγ μ r σ c (hπ_u.1 γ hγΓ) (hKb γ hγΓ) t ω
  have hb_int : ∀ t ω, IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 t) nnvolume :=
    fun t ω ↦ (hparts t ω).1.add (hparts t ω).2
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦
    hW.localItoIntegral H t ω + ∫ s in Set.Ioc 0 t, b s ω ∂nnvolume
  have hW_eq : ∀ t ω, discountedWealth hW r μ σ c x₀ π γ t ω = x₀ * Real.exp (X t ω) := by
    intro t ω
    rw [discountedWealth_apply]
    dsimp only [X, b, b₁, b₂, H]
    rw [integral_add (hparts t ω).1 (hparts t ω).2]
    congr 2; ring
  have hX_pred : IsStronglyPredictable ℱ X :=
    (hW.isStronglyPredictable_localItoIntegral H).add
      (isStronglyPredictable_integral_Ioc (hb₁_pred.add hb₂_pred))
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    (hW.ae_continuous_localItoIntegral hc hH_loc).mono fun ω hcI ↦
      hcI.add (continuous_integral_Ioc_of_forall_integrable fun T ↦ hb_int T ω)
  have hIic : ∀ t : ℝ≥0, nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) :=
    fun t ↦ by rw [← Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
  let f : ℝ → ℝ := fun y ↦ x₀ * Real.exp y
  have hf : ContDiff ℝ 2 f := contDiff_const.mul Real.contDiff_exp
  have hdf : ∀ y, deriv f y = f y := fun y ↦ by
    simp [f, Real.differentiable_exp.differentiableAt]
  have hddf : ∀ y, deriv (deriv f) y = f y := fun y ↦ by
    have hdf_fun : deriv f = f := funext hdf
    rw [hdf_fun, hdf]
  have hito (N : ℕ) :=
    hW.ito_formula_contDiff_predictable hc hf (T := (N : ℝ≥0)) hX_pred hX_cont hH_loc
      (.of_forall fun ω ↦ by simpa only [IntegrableOn, hIic (N : ℝ≥0)] using hb_int N ω)
      ((hW.localItoIntegral_zero_time_ae_eq hc hH_loc).mono fun ω h0 t _ ↦ by
        dsimp only [X]; rw [h0, hIic t]; simp)
  filter_upwards [ae_all_iff.mpr hito, hW.localItoIntegral_zero_time_ae_eq hc hH_loc] with
    ω hN h0 t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  have hN_eq := hN N t (NNReal.coe_le_coe.mp hle)
  have hX0 : X 0 ω = 0 := by dsimp only [X]; rw [h0]; simp
  have hf0 : f (X 0 ω) = x₀ := by simp [f, hX0]
  have hI_fn : (fun s ω' ↦ deriv f (X s ω') * H s ω') =
      fun s ω' ↦ π γ s ω' * discountedWealth hW r μ σ c x₀ π γ s ω' * σ * γ s ω' := by
    ext s ω'; rw [hdf, hW_eq s ω']; dsimp only [f, H]; ring
  have hIic_eq :
      (∫ s in Set.Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (H s ω) ^ 2) ∂nnvolume) =
      ∫ s in Set.Ioc 0 t, π γ s ω * discountedWealth hW r μ σ c x₀ π γ s ω *
        ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume := by
    have hIic_t :
        (∫ s in Set.Iic t, (deriv f (X s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (X s ω) * (H s ω) ^ 2) ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, (deriv f (X s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (X s ω) * (H s ω) ^ 2) ∂nnvolume := by
      simp only [hIic t]
    rw [hIic_t]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [hdf, hddf, hW_eq s ω]; dsimp only [f, b, b₁, b₂, H]; ring
  rw [hI_fn, hIic_eq, hf0, show f (X t ω) = discountedWealth hW r μ σ c x₀ π γ t ω from
    (hW_eq t ω).symm] at hN_eq
  linarith

/-- **Coupled linear G-FBSDE system** (Section 4, eq. `\label{fbsde}` of `arXiv:2206.05991`):
a triplet `(\bar{X}, \pi^*, Z^*)` satisfies the initial condition `\bar{X}_0 = x_0`, the
forward wealth equation on `[0, T]`, the backward state-price SDE
`dZ_t^* = -\frac{c}{\sigma} Z_t^* dB_t - \frac{\mu - r}{\sigma} Z_t^* d\tilde{B}_t`, and
the terminal log-utility coupling
`Z_T^* = \frac{1}{\mathcal{E}[1/\bar{X}_T] \bar{X}_T}` `P`-almost surely. -/
def SolvesLogUtilityGFBSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (r μ σ c x₀ : ℝ) (T : ℝ≥0)
    (π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (Z_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  IsAdmissibleStrategy ℱ Γ π_star ∧
    (∀ γ ∈ Γ, discountedWealth hW r μ σ c x₀ π_star γ 0 =ᵐ[P] fun _ ↦ x₀) ∧
    (∀ γ ∈ Γ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      discountedWealth hW r μ σ c x₀ π_star γ t ω =
        x₀ + (∫ s in Set.Ioc 0 t,
            π_star γ s ω * discountedWealth hW r μ σ c x₀ π_star γ s ω *
              ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) +
          hW.localItoIntegral (fun s ω' ↦
            π_star γ s ω' * discountedWealth hW r μ σ c x₀ π_star γ s ω' * σ * γ s ω') t ω) ∧
    IsSymmetricGMartingaleFrom ℱ P Γ 1 Z_star ∧
    (∀ γ ∈ Γ, Z_star γ ≡ᵐ[P] fun t ω ↦ 1 + hW.localItoIntegral
      (fun s ω' ↦ Z_star γ s ω' * (-(c / σ) * γ s ω' - ((μ - r) / σ) * (γ s ω')⁻¹)) t ω) ∧
    (∀ γ ∈ Γ, (fun ω ↦ Z_star γ T ω) =ᵐ[P] fun ω ↦
      1 / (extendedLowerExp P Γ (fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ' T ω') *
        discountedWealth hW r μ σ c x₀ π_star γ T ω))

end GFBSDEAndGirsanov

/-! ### 2. Auxiliary BSDE process, explicit optimal log-utility strategy, and Theorem 4.2 -/

section OptimalLogStrategy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Explicit log-utility optimal strategy** (Theorem 4.2, eq. `\label{ops}` of
`arXiv:2206.05991`):
`\pi_t^* = \frac{(\mu - r)\rho_t + c}{\sigma^2}`. -/
def optimalLogStrategy (μ r σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((μ - r) * conjVarianceProcess γ t ω + c) / σ ^ 2

/-- Pointwise evaluation of `optimalLogStrategy`. -/
theorem optimalLogStrategy_apply (μ r σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    optimalLogStrategy μ r σ c γ t ω =
      ((μ - r) * conjVarianceProcess γ t ω + c) / σ ^ 2 := by rfl

/-- **Admissibility of `\pi^*`**: whenever `0 < \sigma_{\min}`, `optimalLogStrategy \mu r \sigma c`
is strongly predictable and uniformly bounded across `volatilityScenarioSet \mathcal{F}
\sigma_{\min} \sigma_{\max}`. -/
theorem isAdmissibleStrategy_optimalLogStrategy {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    (μ r σ c : ℝ) :
    IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax)
      (optimalLogStrategy μ r σ c) := by
  rw [isAdmissibleStrategy_iff]
  let B : ℝ := max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹|
  refine ⟨fun γ hγ ↦ ?_, ⟨(|μ - r| * B + |c|) / σ ^ 2, by positivity, fun γ hγ t ω ↦ ?_⟩⟩
  · rw [mem_volatilityScenarioSet_iff] at hγ
    change StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ ((μ - r) * conjVarianceProcess γ p.1 p.2 + c) * (σ ^ 2)⁻¹)
    exact ((stronglyMeasurable_const.mul
      (isStronglyPredictable_conjVarianceProcess hγ.isStronglyPredictable)).add
      stronglyMeasurable_const).mul stronglyMeasurable_const
  · rw [mem_volatilityScenarioSet_iff] at hγ
    obtain ⟨hlo, hhi⟩ := conjVarianceProcess_mem_Icc hσ0 hγ t ω
    have hρb : |conjVarianceProcess γ t ω| ≤ B :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
        hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    rw [optimalLogStrategy_apply, abs_div, abs_sq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
    calc |(μ - r) * conjVarianceProcess γ t ω + c|
        ≤ |(μ - r) * conjVarianceProcess γ t ω| + |c| := abs_add_le _ _
      _ = |μ - r| * |conjVarianceProcess γ t ω| + |c| := by rw [abs_mul]
      _ ≤ |μ - r| * B + |c| :=
          add_le_add_left (mul_le_mul_of_nonneg_left hρb (abs_nonneg _)) _

/-- **Auxiliary backward process `M_t`** (Section 4, eqs. `\label{A1}`–`\label{a,b}` of
`arXiv:2206.05991`):
`M_t = \exp(-\int_t^T a_s ds - \int_t^T b_s d\langle B \rangle_s)` with `M_T = 1`, where
`a_s = \pi_s^*(\mu - r)` and `b_s = -\pi_s^*(\pi_s^* \sigma^2 - c)`. -/
def auxiliaryBSDEProcess (μ r σ c : ℝ) (T : ℝ≥0) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(∫ s in Set.Ioc t T, optimalLogStrategy μ r σ c γ s ω * (μ - r) ∂nnvolume) -
    ∫ s in Set.Ioc t T,
      (-optimalLogStrategy μ r σ c γ s ω * (optimalLogStrategy μ r σ c γ s ω * σ ^ 2 - c)) *
        (γ s ω) ^ 2 ∂nnvolume)

/-- Terminal condition `M_T = 1` (eq. `\label{A1}`). -/
@[simp]
theorem auxiliaryBSDEProcess_terminal (μ r σ c : ℝ) (T : ℝ≥0)
    (γ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    auxiliaryBSDEProcess μ r σ c T γ T ω = 1 := by
  simp [auxiliaryBSDEProcess]

/-- **Auxiliary BSDE martingale identity** (eq. `\label{mx}` of `arXiv:2206.05991`):
for `t \le T`, `M_t / \bar{X}_t^{x_0, \pi^*}` is `P`-indistinguishable from
`\frac{M_0}{x_0} \mathcal{E}(-\pi^* \sigma \bullet B)_t`. -/
theorem auxiliaryBSDEProcess_div_wealth_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r μ σ c x₀ : ℝ) (T : ℝ≥0) :
    (fun t ω ↦ if t ≤ T then auxiliaryBSDEProcess μ r σ c T γ t ω /
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω else 0) ≡ᵐ[P]
      fun t ω ↦ if t ≤ T then (auxiliaryBSDEProcess μ r σ c T γ 0 ω / x₀) *
        hW.stochasticExp (fun s ω' ↦ -optimalLogStrategy μ r σ c γ s ω' * σ * γ s ω') t ω
      else 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (σMax := σMax) hσ0 μ r σ c
  rw [isAdmissibleStrategy_iff] at hπ_star
  have hγΓ : γ ∈ volatilityScenarioSet ℱ σMin σMax := mem_volatilityScenarioSet_iff.mpr hγ
  obtain ⟨K, hK0, hKb⟩ := hπ_star.2
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
      (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ optimalLogStrategy μ r σ c γ s ω * σ * γ s ω
  have hH_pred : IsStronglyPredictable ℱ H :=
    (StronglyMeasurable.mul (hπ_star.1 γ hγΓ) stronglyMeasurable_const).mul hγ.isStronglyPredictable
  have hH_bdd : ∀ s ω, |H s ω| ≤ K * |σ| * M := fun s ω ↦ by
    dsimp only [H]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb γ hγΓ s ω) (abs_nonneg _))
      (hγb s ω) (abs_nonneg _) (mul_nonneg hK0 (abs_nonneg _))
  have hneg_I := hW.localItoIntegral_const_mul_indist hc (-1 : ℝ)
    (locallyBrownianIntegrable_of_bdd hH_pred hH_bdd)
  filter_upwards [hneg_I] with ω hω t
  split_ifs with htT
  · let f₁ : ℝ≥0 → ℝ := fun s ↦ optimalLogStrategy μ r σ c γ s ω * (μ - r)
    let f₂ : ℝ≥0 → ℝ := fun s ↦
      (-optimalLogStrategy μ r σ c γ s ω *
        (optimalLogStrategy μ r σ c γ s ω * σ ^ 2 - c)) * (γ s ω) ^ 2
    have hsm1 : IntegrableOn f₁ (Set.Ioc 0 T) nnvolume := by
      have hsm : StronglyMeasurable f₁ :=
        ((StronglyMeasurable.mul (hπ_star.1 γ hγΓ) stronglyMeasurable_const).mono
          ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
      refine Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := K * |μ - r|))
        hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
      dsimp only [f₁]; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hKb γ hγΓ s ω) (abs_nonneg _)
    have hsm2 : IntegrableOn f₂ (Set.Ioc 0 T) nnvolume := by
      have hsm : StronglyMeasurable f₂ :=
        ((((hπ_star.1 γ hγΓ).neg.mul
          ((StronglyMeasurable.mul (hπ_star.1 γ hγΓ) stronglyMeasurable_const).sub
            stronglyMeasurable_const)).mul
          (hγ.isStronglyPredictable.pow 2)).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
      refine Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := K * (K * σ ^ 2 + |c|) * M ^ 2))
        hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
      dsimp only [f₂]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow]
      have h1 : |optimalLogStrategy μ r σ c γ s ω * σ ^ 2 - c| ≤ K * σ ^ 2 + |c| := by
        calc |optimalLogStrategy μ r σ c γ s ω * σ ^ 2 - c|
            ≤ |optimalLogStrategy μ r σ c γ s ω * σ ^ 2| + |c| := abs_sub _ _
          _ = |optimalLogStrategy μ r σ c γ s ω| * σ ^ 2 + |c| := by
              rw [abs_mul, abs_sq]
          _ ≤ K * σ ^ 2 + |c| :=
              add_le_add_left (mul_le_mul_of_nonneg_right (hKb γ hγΓ s ω) (sq_nonneg σ)) _
      exact mul_le_mul (mul_le_mul (hKb γ hγΓ s ω) h1 (abs_nonneg _) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) (hγb s ω) 2) (sq_nonneg _) (by positivity)
    have hdisj : Disjoint (Set.Ioc 0 t) (Set.Ioc t T) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    have hunion : Set.Ioc 0 t ∪ Set.Ioc t T = Set.Ioc 0 T :=
      Set.Ioc_union_Ioc_eq_Ioc bot_le htT
    have hsplit := setIntegral_union hdisj measurableSet_Ioc
      ((hsm1.add hsm2).mono_set (Set.Ioc_subset_Ioc_right htT))
      ((hsm1.add hsm2).mono_set (Set.Ioc_subset_Ioc_left bot_le))
    rw [hunion] at hsplit
    have hM_t : auxiliaryBSDEProcess μ r σ c T γ t ω =
        Real.exp (-(∫ s in Set.Ioc t T, (f₁ s + f₂ s) ∂nnvolume)) := by
      rw [auxiliaryBSDEProcess]
      change Real.exp (-(∫ s in Set.Ioc t T, f₁ s ∂nnvolume) -
          ∫ s in Set.Ioc t T, f₂ s ∂nnvolume) = _
      rw [sub_eq_add_neg, ← neg_add,
        ← integral_add (hsm1.mono_set (Set.Ioc_subset_Ioc_left bot_le))
          (hsm2.mono_set (Set.Ioc_subset_Ioc_left bot_le))]
    have hM_0 : auxiliaryBSDEProcess μ r σ c T γ 0 ω =
        Real.exp (-(∫ s in Set.Ioc 0 T, (f₁ s + f₂ s) ∂nnvolume)) := by
      rw [auxiliaryBSDEProcess]
      change Real.exp (-(∫ s in Set.Ioc 0 T, f₁ s ∂nnvolume) -
          ∫ s in Set.Ioc 0 T, f₂ s ∂nnvolume) = _
      rw [sub_eq_add_neg, ← neg_add, ← integral_add hsm1 hsm2]
    have hI_neg :
        hW.localItoIntegral (fun s ω' ↦ -optimalLogStrategy μ r σ c γ s ω' * σ * γ s ω') t ω =
          -hW.localItoIntegral H t ω := by
      have heq : (fun s ω' ↦ -optimalLogStrategy μ r σ c γ s ω' * σ * γ s ω') =
          fun s ω' ↦ (-1 : ℝ) * H s ω' := by ext s ω'; simp only [H]; ring
      rw [heq, hω t]; ring
    have hqv_neg :
        itoQuadVar (fun s ω' ↦ -optimalLogStrategy μ r σ c γ s ω' * σ * γ s ω') t ω =
          itoQuadVar H t ω := by
      simp only [itoQuadVar_apply, H]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; ring
    have hπ_s : StronglyMeasurable (fun s ↦ optimalLogStrategy μ r σ c γ s ω) :=
      ((hπ_star.1 γ hγΓ).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    have hγ_s : StronglyMeasurable (fun s ↦ γ s ω) :=
      (hγ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    have hH_s : StronglyMeasurable (fun s ↦ H s ω) :=
      (hH_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    have hint_mid : IntegrableOn (fun s ↦
        (optimalLogStrategy μ r σ c γ s ω * c -
          (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2) *
        (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
      have hcont : Continuous
          (fun p : ℝ × ℝ ↦ (p.1 * c - (1 / 2) * p.1 ^ 2 * σ ^ 2) * p.2 ^ 2) := by fun_prop
      have hsm_mid : StronglyMeasurable (fun s ↦
          (optimalLogStrategy μ r σ c γ s ω * c -
            (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2) *
          (γ s ω) ^ 2) :=
        hcont.comp_stronglyMeasurable (hπ_s.prodMk hγ_s)
      refine Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := (K * |c| + (1 / 2) * K ^ 2 * σ ^ 2) * M ^ 2))
        hsm_mid.aestronglyMeasurable (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have h1 : |optimalLogStrategy μ r σ c γ s ω * c -
          (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2| ≤
          K * |c| + (1 / 2) * K ^ 2 * σ ^ 2 := by
        calc |optimalLogStrategy μ r σ c γ s ω * c -
              (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2|
            ≤ |optimalLogStrategy μ r σ c γ s ω * c| +
                |(1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2| := abs_sub _ _
          _ ≤ K * |c| + (1 / 2) * K ^ 2 * σ ^ 2 := by
              refine add_le_add ?_ ?_
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKb γ hγΓ s ω) (abs_nonneg _)
              · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
                  abs_pow, abs_sq]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (abs_nonneg _) (hKb γ hγΓ s ω) 2)
                    (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg σ)
      exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg (γ s ω)) (hγb s ω) 2)
        (sq_nonneg |γ s ω|) (by positivity : 0 ≤ K * |c| + (1 / 2) * K ^ 2 * σ ^ 2)
    have hint_halfH : IntegrableOn (fun s ↦ (1 / 2) * (H s ω) ^ 2)
        (Set.Ioc 0 t) nnvolume := by
      have hcontH : Continuous (fun x : ℝ ↦ (1 / 2) * x ^ 2) := by fun_prop
      have hsmH : StronglyMeasurable (fun s ↦ (1 / 2) * (H s ω) ^ 2) :=
        hcontH.comp_stronglyMeasurable hH_s
      refine Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 / 2) * (K * |σ| * M) ^ 2))
        hsmH.aestronglyMeasurable (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hH_bdd s ω) 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hquad_id :
        (∫ s in Set.Ioc 0 t, f₁ s ∂nnvolume) +
          (∫ s in Set.Ioc 0 t,
            (optimalLogStrategy μ r σ c γ s ω * c -
              (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2) *
            (γ s ω) ^ 2 ∂nnvolume) =
        (∫ s in Set.Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume) + (1 / 2) * itoQuadVar H t ω := by
      rw [itoQuadVar_apply, ← integral_const_mul]
      have hsum12_rhs : IntegrableOn (fun s ↦ f₁ s + f₂ s) (Set.Ioc 0 t) nnvolume :=
        (hsm1.add hsm2).mono_set (Set.Ioc_subset_Ioc_right htT)
      rw [← integral_add (hsm1.mono_set (Set.Ioc_subset_Ioc_right htT)) hint_mid,
        ← integral_add hsum12_rhs hint_halfH]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [f₁, f₂, H]; ring
    have hW_eq := discountedWealth_eq_mul_stochasticExp hW hγ hγΓ
      (isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (σMax := σMax) hσ0 μ r σ c)
      r μ σ c x₀ t ω
    rw [hM_t, hM_0, hW_eq, hW.stochasticExp_apply, hW.stochasticExp_apply, hI_neg, hqv_neg]
    by_cases hx₀ : x₀ = 0
    · simp [hx₀]
    · have hexp_w :
          (∫ s in Set.Ioc 0 t, optimalLogStrategy μ r σ c γ s ω * (μ - r + c * (γ s ω) ^ 2)
            ∂nnvolume) =
          (∫ s in Set.Ioc 0 t, f₁ s ∂nnvolume) +
            (∫ s in Set.Ioc 0 t,
              (optimalLogStrategy μ r σ c γ s ω * c -
                (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2) *
              (γ s ω) ^ 2 ∂nnvolume) +
            (1 / 2) * itoQuadVar H t ω := by
        dsimp only [f₁]
        rw [itoQuadVar_apply, ← integral_const_mul,
          ← integral_add (hsm1.mono_set (Set.Ioc_subset_Ioc_right htT)) hint_mid]
        have hsum12 : IntegrableOn (fun s ↦
            optimalLogStrategy μ r σ c γ s ω * (μ - r) +
              (optimalLogStrategy μ r σ c γ s ω * c -
                (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2) *
              (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
          (hsm1.mono_set (Set.Ioc_subset_Ioc_right htT)).add hint_mid
        rw [← integral_add hsum12 hint_halfH]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        dsimp only [H]; ring
      rw [hexp_w, hquad_id]
      change Real.exp (-(∫ s in Set.Ioc t T, (f₁ s + f₂ s) ∂nnvolume)) /
          (x₀ * Real.exp ((∫ s in Set.Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume) +
            (1 / 2) * itoQuadVar H t ω + (1 / 2) * itoQuadVar H t ω) *
            Real.exp (hW.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω)) = _
      have hden :
          (∫ s in Set.Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume) + (1 / 2) * itoQuadVar H t ω +
            (1 / 2) * itoQuadVar H t ω +
            (hW.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω) =
          (∫ s in Set.Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume) +
            hW.localItoIntegral H t ω + (1 / 2) * itoQuadVar H t ω := by ring
      rw [mul_assoc x₀, div_mul_eq_div_div, div_right_comm, ← Real.exp_add, hden,
        ← Real.exp_sub, div_mul_eq_mul_div _ x₀, ← Real.exp_add]
      congr 2
      simp only [Pi.add_apply] at hsplit
      linarith
  · rfl

/-- **Exact Doléans–Dade ratio identity** (Section 4, display preceding `\label{t_1}`):
for any admissible strategy `\pi \in \Pi`, `\bar{X}_t^{x_0, \pi} / \bar{X}_t^{x_0, \pi^*}` is
`P`-indistinguishable from
`\mathcal{E}((\sigma \pi - c/\sigma) \bullet B - \frac{\mu - r}{\sigma} \bullet \tilde{B})_t`. -/
theorem discountedWealth_div_optimalLogStrategy_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π) :
    (fun t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω) ≡ᵐ[P]
      hW.stochasticExp (fun s ω ↦
        (σ * π γ s ω - c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (σMax := σMax) hσ0 μ r σ c
  have hπ_adm := hπ
  have hπ_star_adm := hπ_star
  rw [isAdmissibleStrategy_iff] at hπ hπ_star
  have hγΓ : γ ∈ volatilityScenarioSet ℱ σMin σMax := mem_volatilityScenarioSet_iff.mpr hγ
  obtain ⟨K₁, hK₁, hKb₁⟩ := hπ.2
  obtain ⟨K₂, hK₂, hKb₂⟩ := hπ_star.2
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
      (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ * γ s ω
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ optimalLogStrategy μ r σ c γ s ω * σ * γ s ω
  have hH₁_pred : IsStronglyPredictable ℱ H₁ :=
    (StronglyMeasurable.mul (hπ.1 γ hγΓ) stronglyMeasurable_const).mul hγ.isStronglyPredictable
  have hH₂_pred : IsStronglyPredictable ℱ H₂ :=
    (StronglyMeasurable.mul (hπ_star.1 γ hγΓ) stronglyMeasurable_const).mul hγ.isStronglyPredictable
  have hH₁_bdd : ∀ s ω, |H₁ s ω| ≤ K₁ * |σ| * M := fun s ω ↦ by
    dsimp only [H₁]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb₁ γ hγΓ s ω) (abs_nonneg _))
      (hγb s ω) (abs_nonneg _) (mul_nonneg hK₁ (abs_nonneg _))
  have hH₂_bdd : ∀ s ω, |H₂ s ω| ≤ K₂ * |σ| * M := fun s ω ↦ by
    dsimp only [H₂]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb₂ γ hγΓ s ω) (abs_nonneg _))
      (hγb s ω) (abs_nonneg _) (mul_nonneg hK₂ (abs_nonneg _))
  have hsub_I := hW.localItoIntegral_sub_indist hc
    (locallyBrownianIntegrable_of_bdd hH₁_pred hH₁_bdd)
    (locallyBrownianIntegrable_of_bdd hH₂_pred hH₂_bdd)
  filter_upwards [hsub_I] with ω hω t
  have hdiff_H : H₁ - H₂ =
      fun s ω' ↦ (σ * π γ s ω' - c / σ) * γ s ω' - ((μ - r) / σ) * (γ s ω')⁻¹ := by
    ext s ω'
    have hpos : 0 < γ s ω' := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω').1
    simp only [Pi.sub_apply, H₁, H₂, optimalLogStrategy_apply, conjVarianceProcess_apply]
    field_simp [hσ, hpos.ne']
    ring
  rw [discountedWealth_eq_mul_stochasticExp hW hγ hγΓ hπ_adm r μ σ c x₀ t ω,
    discountedWealth_eq_mul_stochasticExp hW hγ hγΓ hπ_star_adm r μ σ c x₀ t ω,
    mul_assoc x₀, mul_assoc x₀, mul_div_mul_left _ _ hx₀.ne',
    hW.stochasticExp_apply, hW.stochasticExp_apply,
    hW.stochasticExp_apply, mul_div_mul_comm, ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add,
    ← hdiff_H]
  congr 1
  have hI_eq : hW.localItoIntegral H₁ t ω - hW.localItoIntegral H₂ t ω =
      hW.localItoIntegral (H₁ - H₂) t ω := (hω t).symm
  have hdrift_quad :
      ((∫ s in Set.Ioc 0 t, π γ s ω * ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) -
          ∫ s in Set.Ioc 0 t,
            optimalLogStrategy μ r σ c γ s ω * ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) -
        ((1 / 2) * itoQuadVar H₁ t ω - (1 / 2) * itoQuadVar H₂ t ω) =
      -(1 / 2) * itoQuadVar (H₁ - H₂) t ω := by
    have hint_A (p : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (hp : IsStronglyPredictable ℱ (p γ))
        {Kp : ℝ} (hKpb : ∀ s ω', |p γ s ω'| ≤ Kp) :
        IntegrableOn (fun s ↦ p γ s ω * ((μ - r) + c * (γ s ω) ^ 2))
          (Set.Ioc 0 t) nnvolume :=
      integrableOn_section_of_isStronglyPredictable_bdd
        (show IsStronglyPredictable ℱ (fun s ω' ↦ p γ s ω' * ((μ - r) + c * (γ s ω') ^ 2)) from
          StronglyMeasurable.mul hp
            (stronglyMeasurable_const.add
              (stronglyMeasurable_const.mul (hγ.isStronglyPredictable.pow 2))))
        (C := Kp * (|μ - r| + |c| * M ^ 2)) (fun s ω' ↦ by
          rw [abs_mul]
          refine mul_le_mul (hKpb s ω') ?_ (abs_nonneg _) (le_trans (abs_nonneg _) (hKpb s ω'))
          calc |μ - r + c * γ s ω' ^ 2| ≤ |μ - r| + |c * γ s ω' ^ 2| := abs_add_le _ _
            _ = |μ - r| + |c| * |γ s ω'| ^ 2 := by rw [abs_mul, abs_pow]
            _ ≤ |μ - r| + |c| * M ^ 2 :=
                add_le_add_right (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (abs_nonneg _) (abs_scenario_le_max hγ s ω') 2)
                  (abs_nonneg _)) _) t ω
    have hint_Q (F : ℝ≥0 → Ω → ℝ) (hFp : IsStronglyPredictable ℱ F)
        {KF : ℝ} (hKFb : ∀ s ω', |F s ω'| ≤ KF) :
        IntegrableOn (fun s ↦ (F s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
      integrableOn_section_of_isStronglyPredictable_bdd
        (show IsStronglyPredictable ℱ (fun s ω' ↦ (F s ω') ^ 2) from hFp.pow 2) (C := KF ^ 2)
        (fun s ω' ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hKFb s ω') 2) t ω
    have hA1 := hint_A π (hπ.1 γ hγΓ) (hKb₁ γ hγΓ)
    have hA2 := hint_A (optimalLogStrategy μ r σ c) (hπ_star.1 γ hγΓ) (hKb₂ γ hγΓ)
    have hQ1 := hint_Q H₁ hH₁_pred hH₁_bdd
    have hQ2 := hint_Q H₂ hH₂_pred hH₂_bdd
    rw [itoQuadVar_apply, itoQuadVar_apply, itoQuadVar_apply, ← mul_sub, ← integral_sub hA1 hA2,
      ← integral_sub hQ1 hQ2, ← integral_const_mul, ← integral_const_mul]
    change (∫ s in Set.Ioc 0 t,
          ((fun s ↦ π γ s ω * ((μ - r) + c * (γ s ω) ^ 2)) -
            fun s ↦ optimalLogStrategy μ r σ c γ s ω * ((μ - r) + c * (γ s ω) ^ 2)) s ∂nnvolume) -
        ∫ s in Set.Ioc 0 t,
          (1 / 2) * ((fun s ↦ H₁ s ω ^ 2) - fun s ↦ H₂ s ω ^ 2) s ∂nnvolume = _
    rw [← integral_sub (hA1.sub hA2) ((hQ1.sub hQ2).const_mul (1 / 2))]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω).1
    simp only [Pi.sub_apply, H₁, H₂, optimalLogStrategy_apply, conjVarianceProcess_apply]
    field_simp [hσ, hpos.ne']
    ring
  linarith

/-- For every admissible strategy `\pi \in \Pi`, the wealth ratio
`\bar{X}_t^{x_0, \pi} / \bar{X}_t^{x_0, \pi^*}` is a symmetric `G`-martingale starting at `1`. -/
theorem discountedWealth_div_optimalLogStrategy_isSymmetricGMartingale
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π) :
    IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_unfold := isAdmissibleStrategy_iff.mp hπ
  let H_ratio : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦
    (σ * π γ s ω - c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹
  have hMart_exp : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ ↦ hW.stochasticExp (H_ratio γ)) := by
    refine IsSymmetricGMartingaleFrom.stochasticExp_of_bdd hW hc _ _ (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
    · have hγ' := mem_volatilityScenarioSet_iff.mp hγ
      have hinv : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω)⁻¹) := by
        change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
        exact (hγ'.isStronglyPredictable.measurable.inv).stronglyMeasurable
      exact (((stronglyMeasurable_const.mul (hπ_unfold.1 γ hγ)).sub stronglyMeasurable_const).mul
        hγ'.isStronglyPredictable).sub (stronglyMeasurable_const.mul hinv)
    · obtain ⟨K, hK0, hKb⟩ := hπ_unfold.2
      have hγ' := mem_volatilityScenarioSet_iff.mp hγ
      let M : ℝ := max |σMin| |σMax|
      refine ⟨(|σ| * K + |c / σ|) * M + |(μ - r) / σ| * σMin⁻¹, by positivity, fun t ω ↦ ?_⟩
      have hpos : 0 < γ t ω := lt_of_lt_of_le hσ0 (hγ'.mem_Icc t ω).1
      have hγb : |γ t ω| ≤ M :=
        abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ'.mem_Icc t ω).1),
          (hγ'.mem_Icc t ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      have hinvb : |(γ t ω)⁻¹| ≤ σMin⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr hpos)]; exact inv_anti₀ hσ0 (hγ'.mem_Icc t ω).1
      dsimp only [H_ratio]
      calc |(σ * π γ t ω - c / σ) * γ t ω - ((μ - r) / σ) * (γ t ω)⁻¹|
          ≤ |(σ * π γ t ω - c / σ) * γ t ω| + |((μ - r) / σ) * (γ t ω)⁻¹| := abs_sub _ _
        _ = |σ * π γ t ω - c / σ| * |γ t ω| + |(μ - r) / σ| * |(γ t ω)⁻¹| := by
            rw [abs_mul, abs_mul]
        _ ≤ (|σ| * K + |c / σ|) * M + |(μ - r) / σ| * σMin⁻¹ := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hinvb (abs_nonneg _))
            refine mul_le_mul ?_ hγb (abs_nonneg _) (by positivity)
            calc |σ * π γ t ω - c / σ| ≤ |σ * π γ t ω| + |c / σ| := abs_sub _ _
              _ = |σ| * |π γ t ω| + |c / σ| := by rw [abs_mul]
              _ ≤ |σ| * K + |c / σ| :=
                  add_le_add_left (mul_le_mul_of_nonneg_left (hKb γ hγ t ω) (abs_nonneg _)) _
  have hadapt : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      StronglyAdapted ℱ (fun t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω) := by
    intro γ hγ
    have hγ' := mem_volatilityScenarioSet_iff.mp hγ
    have hπ_star := isAdmissibleStrategy_iff.mp
      (isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (σMax := σMax) hσ0 μ r σ c)
    intro t
    exact ((isStronglyPredictable_discountedWealth hW hγ' r μ σ c x₀
        (hπ_unfold.1 γ hγ)).stronglyAdapted t).div
      ((isStronglyPredictable_discountedWealth hW hγ' r μ σ c x₀
        (hπ_star.1 γ hγ)).stronglyAdapted t)
  exact hMart_exp.congr_of_indist hadapt fun γ hγ ↦
    (discountedWealth_div_optimalLogStrategy_indist hW hc hσ0
      (mem_volatilityScenarioSet_iff.mp hγ) r μ hσ c hx₀ hπ).symm

private lemma continuous_and_locallyBV_integral_Ioc {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, IntegrableOn f (Set.Ioc 0 T) nnvolume) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, f s ∂nnvolume) ∧
      LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, f s ∂nnvolume) univ := by
  refine ⟨continuous_integral_Ioc_of_forall_integrable hf, fun a b _ _ ↦ ?_⟩
  rw [univ_inter]
  have hle : eVariationOn (fun u ↦ ∫ s in Set.Ioc 0 u, f s ∂nnvolume) (Icc a b) ≤
      ENNReal.ofReal (∫ r in Set.Ioc 0 (max a b), |f r| ∂nnvolume) :=
    calc eVariationOn (fun u ↦ ∫ s in Set.Ioc 0 u, f s ∂nnvolume) (Icc a b)
        ≤ eVariationOn (fun u ↦ ∫ s in Set.Ioc 0 u, f s ∂nnvolume) (Icc 0 (max a b)) :=
          eVariationOn.mono _ (Icc_subset_Icc zero_le (le_max_right a b))
      _ = ENNReal.ofReal (∫ r in Set.Ioc 0 (max a b), |f r| ∂nnvolume) :=
          eVariationOn_integral_Ioc_nnvolume zero_le (hf (max a b))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

private lemma ae_eq_zero_nnvolume_of_setIntegral_Ioc_eq_zero {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, IntegrableOn f (Set.Ioc 0 T) nnvolume)
    (hzero : ∀ t : ℝ≥0, ∫ s in Set.Ioc 0 t, f s ∂nnvolume = 0) :
    f =ᵐ[nnvolume] 0 := by
  have hIic : ∀ t : ℝ≥0, nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) :=
    fun t ↦ by rw [← Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
  refine TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
    (C := Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0))
    isPiSystem_Iic (fun n : ℕ ↦ Set.Iic (n : ℝ≥0)) (fun n ↦ ⟨n, rfl⟩) ?_ ?_ ?_
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact ⟨n, hn⟩
  · intro n
    simpa only [IntegrableOn, hIic (n : ℝ≥0)] using hf (n : ℝ≥0)
  · rintro _ ⟨t, rfl⟩
    simpa only [hIic t] using hzero t

private lemma isStronglyPredictable_strategyLogDrift {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (μ r σ c : ℝ)
    {p : ℝ≥0 → Ω → ℝ} (hp : IsStronglyPredictable ℱ p) :
    IsStronglyPredictable ℱ
      (fun s ω ↦ p s ω * (μ - r) + (p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2) :=
  (StronglyMeasurable.mul hp stronglyMeasurable_const).add
    (((StronglyMeasurable.mul hp stronglyMeasurable_const).sub
      ((stronglyMeasurable_const.mul (hp.pow 2)).mul stronglyMeasurable_const)).mul
      (hγ.isStronglyPredictable.pow 2))

private lemma abs_strategyLogDrift_le {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (μ r σ c : ℝ)
    {p : ℝ≥0 → Ω → ℝ} {Kp : ℝ} (hKp : ∀ s ω, |p s ω| ≤ Kp) (s : ℝ≥0) (ω : Ω) :
    |p s ω * (μ - r) + (p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2| ≤
      Kp * |μ - r| + (Kp * |c| + (1 / 2) * Kp ^ 2 * σ ^ 2) * (max |σMin| |σMax|) ^ 2 := by
  have hKp0 : 0 ≤ Kp := (abs_nonneg _).trans (hKp s ω)
  have h1 : |p s ω * (μ - r)| ≤ Kp * |μ - r| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKp s ω) (abs_nonneg _)
  have h2 : |p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2| ≤ Kp * |c| + (1 / 2) * Kp ^ 2 * σ ^ 2 := by
    calc |p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2|
        ≤ |p s ω * c| + |(1 / 2) * (p s ω) ^ 2 * σ ^ 2| := abs_sub _ _
      _ ≤ Kp * |c| + (1 / 2) * Kp ^ 2 * σ ^ 2 := by
          refine add_le_add ?_ ?_
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKp s ω) (abs_nonneg _)
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow, abs_sq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) (hKp s ω) 2)
                (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg σ)
  calc |p s ω * (μ - r) + (p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2|
      ≤ |p s ω * (μ - r)| +
          |(p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2| := abs_add_le _ _
    _ = |p s ω * (μ - r)| +
          |p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2| * |γ s ω| ^ 2 := by
        simp only [abs_mul, abs_pow]
    _ ≤ Kp * |μ - r| +
          (Kp * |c| + (1 / 2) * Kp ^ 2 * σ ^ 2) * (max |σMin| |σMax|) ^ 2 :=
        add_le_add h1 (mul_le_mul h2
          (pow_le_pow_left₀ (abs_nonneg _) (abs_scenario_le_max hγ s ω) 2)
          (sq_nonneg _) (by positivity))

private lemma admissible_ratio_martingale_drift_zero
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (hγΓ : γ ∈ volatilityScenarioSet ℱ σMin σMax)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π)
    (hπ_star : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π_star)
    (hRatio : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ' t ω ↦ discountedWealth hW r μ σ c x₀ π γ' t ω /
        discountedWealth hW r μ σ c x₀ π_star γ' t ω)) :
    ∀ᵐ ω ∂P, (fun s ↦ (π γ s ω - π_star γ s ω) *
      ((μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2)) =ᵐ[nnvolume] 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_u := isAdmissibleStrategy_iff.mp hπ
  have hπ_star_u := isAdmissibleStrategy_iff.mp hπ_star
  obtain ⟨K₁, hK₁, hKb₁⟩ := hπ_u.2
  obtain ⟨K₂, hK₂, hKb₂⟩ := hπ_star_u.2
  let M₀ : ℝ := max |σMin| |σMax|
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ * γ s ω
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π_star γ s ω * σ * γ s ω
  let HΔ : ℝ≥0 → Ω → ℝ := H₁ - H₂
  have hH₁_pred : IsStronglyPredictable ℱ H₁ :=
    (StronglyMeasurable.mul (hπ_u.1 γ hγΓ) stronglyMeasurable_const).mul hγ.isStronglyPredictable
  have hH₂_pred : IsStronglyPredictable ℱ H₂ :=
    (StronglyMeasurable.mul (hπ_star_u.1 γ hγΓ) stronglyMeasurable_const).mul
      hγ.isStronglyPredictable
  have hH₁_bdd : ∀ s ω, |H₁ s ω| ≤ K₁ * |σ| * M₀ := fun s ω ↦ by
    dsimp only [H₁]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb₁ γ hγΓ s ω) (abs_nonneg _))
      (abs_scenario_le_max hγ s ω) (abs_nonneg _) (mul_nonneg hK₁ (abs_nonneg _))
  have hH₂_bdd : ∀ s ω, |H₂ s ω| ≤ K₂ * |σ| * M₀ := fun s ω ↦ by
    dsimp only [H₂]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb₂ γ hγΓ s ω) (abs_nonneg _))
      (abs_scenario_le_max hγ s ω) (abs_nonneg _) (mul_nonneg hK₂ (abs_nonneg _))
  have hH₁_loc : LocallyBrownianIntegrable ℱ P H₁ :=
    locallyBrownianIntegrable_of_bdd hH₁_pred hH₁_bdd
  have hH₂_loc : LocallyBrownianIntegrable ℱ P H₂ :=
    locallyBrownianIntegrable_of_bdd hH₂_pred hH₂_bdd
  have hHΔ_loc : LocallyBrownianIntegrable ℱ P HΔ := hH₁_loc.sub hH₂_loc
  let C₁ : ℝ := K₁ * |μ - r| + (K₁ * |c| + (1 / 2) * K₁ ^ 2 * σ ^ 2) * M₀ ^ 2
  let C₂ : ℝ := K₂ * |μ - r| + (K₂ * |c| + (1 / 2) * K₂ ^ 2 * σ ^ 2) * M₀ ^ 2
  let b₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    π γ s ω * (μ - r) + (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
  let b₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    π_star γ s ω * (μ - r) +
      (π_star γ s ω * c - (1 / 2) * (π_star γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
  let bΔ : ℝ≥0 → Ω → ℝ := b₁ - b₂
  have hb₁_pred : IsStronglyPredictable ℱ b₁ :=
    isStronglyPredictable_strategyLogDrift hγ μ r σ c (hπ_u.1 γ hγΓ)
  have hb₂_pred : IsStronglyPredictable ℱ b₂ :=
    isStronglyPredictable_strategyLogDrift hγ μ r σ c (hπ_star_u.1 γ hγΓ)
  have hbΔ_pred : IsStronglyPredictable ℱ bΔ := hb₁_pred.sub hb₂_pred
  have hb₁_int : ∀ t ω, IntegrableOn (fun s ↦ b₁ s ω) (Set.Ioc 0 t) nnvolume := fun t ω ↦
    (integrableOn_strategyLogDrift_parts hγ μ r σ c (hπ_u.1 γ hγΓ) (hKb₁ γ hγΓ) t ω).1.add
      (integrableOn_strategyLogDrift_parts hγ μ r σ c (hπ_u.1 γ hγΓ) (hKb₁ γ hγΓ) t ω).2
  have hb₂_int : ∀ t ω, IntegrableOn (fun s ↦ b₂ s ω) (Set.Ioc 0 t) nnvolume := fun t ω ↦
    (integrableOn_strategyLogDrift_parts hγ μ r σ c
        (hπ_star_u.1 γ hγΓ) (hKb₂ γ hγΓ) t ω).1.add
      (integrableOn_strategyLogDrift_parts hγ μ r σ c (hπ_star_u.1 γ hγΓ) (hKb₂ γ hγΓ) t ω).2
  have hbΔ_int : ∀ t ω, IntegrableOn (fun s ↦ bΔ s ω) (Set.Ioc 0 t) nnvolume :=
    fun t ω ↦ (hb₁_int t ω).sub (hb₂_int t ω)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦
    hW.localItoIntegral HΔ t ω + ∫ s in Set.Ioc 0 t, bΔ s ω ∂nnvolume
  let E : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (Y t ω)
  have hE_indist :
      (fun t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ π_star γ t ω) ≡ᵐ[P] E := by
    filter_upwards [hW.localItoIntegral_sub_indist hc hH₁_loc hH₂_loc] with ω hω t
    rw [discountedWealth_apply, discountedWealth_apply, mul_div_mul_left _ _ hx₀.ne',
      ← Real.exp_sub]
    dsimp only [E, Y]
    congr 1
    have hp1 :=
      integrableOn_strategyLogDrift_parts hγ μ r σ c (hπ_u.1 γ hγΓ) (hKb₁ γ hγΓ) t ω
    have hp2 :=
      integrableOn_strategyLogDrift_parts hγ μ r σ c (hπ_star_u.1 γ hγΓ) (hKb₂ γ hγΓ) t ω
    have hi1 : ∫ s in Set.Ioc 0 t, b₁ s ω ∂nnvolume =
        (∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
          ∫ s in Set.Ioc 0 t,
            (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume :=
      integral_add hp1.1 hp1.2
    have hi2 : ∫ s in Set.Ioc 0 t, b₂ s ω ∂nnvolume =
        (∫ s in Set.Ioc 0 t, π_star γ s ω * (μ - r) ∂nnvolume) +
          ∫ s in Set.Ioc 0 t,
            (π_star γ s ω * c - (1 / 2) * (π_star γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume :=
      integral_add hp2.1 hp2.2
    have hI_sub : hW.localItoIntegral H₁ t ω - hW.localItoIntegral H₂ t ω =
        hW.localItoIntegral HΔ t ω := by
      have hsub := (hω t).symm
      dsimp only [Pi.sub_apply] at hsub
      exact hsub
    have hsub_b :
        (∫ s in Set.Ioc 0 t, b₁ s ω ∂nnvolume) - ∫ s in Set.Ioc 0 t, b₂ s ω ∂nnvolume =
          ∫ s in Set.Ioc 0 t, bΔ s ω ∂nnvolume :=
      (integral_sub (hb₁_int t ω) (hb₂_int t ω)).symm
    linarith
  have hY_pred : IsStronglyPredictable ℱ Y :=
    (hW.isStronglyPredictable_localItoIntegral HΔ).add (isStronglyPredictable_integral_Ioc hbΔ_pred)
  have hE_pred : IsStronglyPredictable ℱ E := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Real.continuous_exp.stronglyMeasurable.comp_measurable hY_pred.measurable
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) :=
    (hW.ae_continuous_localItoIntegral hc hHΔ_loc).mono fun ω hcI ↦
      hcI.add (continuous_integral_Ioc_of_forall_integrable fun T ↦ hbΔ_int T ω)
  have hE_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ E t ω) :=
    hY_cont.mono fun _ hcY ↦ Real.continuous_exp.comp hcY
  have hRatio_u := isSymmetricGMartingaleFrom_iff.mp hRatio
  have hE_mart : Martingale E ℱ P :=
    ((isSymmetricGMartingale_iff.mp hRatio_u.1) γ hγΓ).congr hE_pred.stronglyAdapted
      fun t ↦ hE_indist.ae_eq_eval t
  have hE0 : E 0 =ᵐ[P] 1 := (hE_indist.symm.ae_eq_eval 0).trans (hRatio_u.2 γ hγΓ)
  have hIic : ∀ t : ℝ≥0, nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) :=
    fun t ↦ by rw [← Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
  have hito (N : ℕ) :=
    hW.ito_formula_contDiff_predictable hc Real.contDiff_exp (T := (N : ℝ≥0)) hY_pred hY_cont
      hHΔ_loc (.of_forall fun ω ↦ by simpa only [IntegrableOn, hIic (N : ℝ≥0)] using hbΔ_int N ω)
      ((hW.localItoIntegral_zero_time_ae_eq hc hHΔ_loc).mono fun ω h0 t _ ↦ by
        dsimp only [Y]; rw [h0, hIic t]; simp)
  have hE_ito : (fun t ω ↦ E t ω - 1) ≡ᵐ[P]
      fun t ω ↦ hW.localItoIntegral (fun s ω' ↦ E s ω' * HΔ s ω') t ω +
        ∫ s in Set.Ioc 0 t, E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2) ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr hito, hE0] with ω hN h0ω t
    obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
    have hN_eq := hN N t (NNReal.coe_le_coe.mp hle)
    have he0 : E 0 ω = 1 := h0ω
    have hd1 : (fun s ω' ↦ deriv Real.exp (Y s ω') * HΔ s ω') =
        fun s ω' ↦ E s ω' * HΔ s ω' := by
      ext s ω'; rw [Real.deriv_exp]
    have hd2 :
        (∫ s in Set.Iic t, (deriv Real.exp (Y s ω) * bΔ s ω +
          (1 / 2) * deriv (deriv Real.exp) (Y s ω) * (HΔ s ω) ^ 2) ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2) ∂nnvolume := by
      have hIic_t :
          (∫ s in Set.Iic t, (deriv Real.exp (Y s ω) * bΔ s ω +
            (1 / 2) * deriv (deriv Real.exp) (Y s ω) * (HΔ s ω) ^ 2) ∂nnvolume) =
          ∫ s in Set.Ioc 0 t, (deriv Real.exp (Y s ω) * bΔ s ω +
            (1 / 2) * deriv (deriv Real.exp) (Y s ω) * (HΔ s ω) ^ 2) ∂nnvolume := by
        simp only [hIic t]
      rw [hIic_t]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [Real.deriv_exp, Real.deriv_exp]; dsimp only [E]; ring
    rw [hd1, hd2] at hN_eq
    change E t ω - 1 = _
    linarith
  have hEH_loc : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ E s ω' * HΔ s ω') :=
    hHΔ_loc.mul_continuous_predictable hE_pred hE_cont
  let CD : ℝ := (C₁ + C₂) + (1 / 2) * ((K₁ + K₂) * |σ| * M₀) ^ 2
  have hCD_bdd : ∀ s ω, |bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2| ≤ CD := fun s ω ↦ by
    have hbΔb : |bΔ s ω| ≤ C₁ + C₂ := by
      calc |b₁ s ω - b₂ s ω| ≤ |b₁ s ω| + |b₂ s ω| := abs_sub _ _
        _ ≤ C₁ + C₂ := add_le_add (abs_strategyLogDrift_le hγ μ r σ c (hKb₁ γ hγΓ) s ω)
            (abs_strategyLogDrift_le hγ μ r σ c (hKb₂ γ hγΓ) s ω)
    have hHΔb : |HΔ s ω| ≤ (K₁ + K₂) * |σ| * M₀ := by
      calc |H₁ s ω - H₂ s ω| ≤ |H₁ s ω| + |H₂ s ω| := abs_sub _ _
        _ ≤ K₁ * |σ| * M₀ + K₂ * |σ| * M₀ := add_le_add (hH₁_bdd s ω) (hH₂_bdd s ω)
        _ = (K₁ + K₂) * |σ| * M₀ := by ring
    calc |bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2|
        ≤ |bΔ s ω| + |(1 / 2) * (HΔ s ω) ^ 2| := abs_add_le _ _
      _ = |bΔ s ω| + (1 / 2) * |HΔ s ω| ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
      _ ≤ (C₁ + C₂) + (1 / 2) * ((K₁ + K₂) * |σ| * M₀) ^ 2 :=
          add_le_add hbΔb (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hHΔb 2) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hD_pred : IsStronglyPredictable ℱ (fun s ω ↦ E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2)) :=
    hE_pred.mul (hbΔ_pred.add (stronglyMeasurable_const.mul ((hH₁_pred.sub hH₂_pred).pow 2)))
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2))
        (Set.Ioc 0 T) nnvolume := by
    filter_upwards [hE_cont] with ω hcE T
    obtain ⟨CE, hCE⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image hcE.abs.continuousOn
    have hsm : StronglyMeasurable (fun s ↦ E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2)) :=
      ((hD_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    refine Integrable.mono'
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := CE * CD))
      hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ≥0) T := Ioc_subset_Icc_self hs
    have hEs : |E s ω| ≤ CE := hCE ⟨s, hs_Icc, rfl⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hEs (hCD_bdd s ω) (abs_nonneg _) (le_trans (abs_nonneg _) hEs)
  have hM : Locally (fun Z ↦ Martingale Z ℱ P) ℱ (fun t ω ↦ E t ω - 1) P :=
    Locally.of_prop (hE_mart.sub (martingale_const ℱ P 1))
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ E t ω - 1) :=
    hE_cont.mono fun _ hcE ↦ hcE.sub continuous_const
  have hN := hW.locally_martingale_localItoIntegral hc hEH_loc
  have hN_cont := hW.ae_continuous_localItoIntegral hc hEH_loc
  have hA0 : (0 : ℝ≥0 → Ω → ℝ) 0 =ᵐ[P] 0 := .of_forall fun _ ↦ rfl
  have hB0 : (fun t ω ↦ ∫ s in Set.Ioc 0 t,
      E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2) ∂nnvolume) 0 =ᵐ[P] 0 :=
    .of_forall fun _ ↦ by simp
  have hA_path : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ (0 : ℝ≥0 → Ω → ℝ) t ω) ∧
      LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ (0 : ℝ≥0 → Ω → ℝ) t ω) univ :=
    .of_forall fun _ ↦ ⟨continuous_const, monotoneOn_const.locallyBoundedVariationOn⟩
  have hB_path : ∀ᵐ ω ∂P, Continuous (fun t ↦ ∫ s in Set.Ioc 0 t,
        E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2) ∂nnvolume) ∧
      LocallyBoundedVariationOn (fun t ↦ ∫ s in Set.Ioc 0 t,
        E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2) ∂nnvolume) univ :=
    hdrift_int.mono fun _ hω ↦ continuous_and_locallyBV_integral_Ioc hω
  have hAB := (indist_of_locally_martingale_add_eq hM hN hM_cont hN_cont hA0 hB0 hA_path hB_path
    (hE_ito.mono fun ω h t ↦ by simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using h t)).1
  filter_upwards [hAB, hdrift_int] with ω h0B hω_int
  have hzero := ae_eq_zero_nnvolume_of_setIntegral_Ioc_eq_zero hω_int fun t ↦ (h0B t).symm
  refine hzero.mono fun s hs ↦ ?_
  have hE_ne : E s ω ≠ 0 := Real.exp_ne_zero _
  have hprod0 : E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2) = 0 := hs
  have hsum0 : bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2 = 0 := (mul_eq_zero.mp hprod0).resolve_left hE_ne
  have halg : bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2 =
      (π γ s ω - π_star γ s ω) *
        ((μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2) := by
    dsimp only [bΔ, b₁, b₂, HΔ, H₁, H₂, Pi.sub_apply]; ring
  change (π γ s ω - π_star γ s ω) *
      ((μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2) = 0
  linarith [hsum0, halg]

private lemma zStar_isSymmetricGMartingaleFrom
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (r μ σ c : ℝ) {x₀ : ℝ}
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π_star)
    (hZeroMart : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ discountedWealth hW r μ σ c x₀ (fun _ _ _ ↦ 0) γ t ω /
        discountedWealth hW r μ σ c x₀ π_star γ t ω)) :
    IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ t ω) := by
  have hπ_star_u := isAdmissibleStrategy_iff.mp hπ_star
  refine hZeroMart.congr_of_indist (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
  · intro t
    exact stronglyMeasurable_const.div
      ((isStronglyPredictable_discountedWealth hW (mem_volatilityScenarioSet_iff.mp hγ)
        r μ σ c x₀ (hπ_star_u.1 γ hγ)).stronglyAdapted t)
  · filter_upwards [discountedWealth_zero_indist hW hc
      (mem_volatilityScenarioSet_iff.mp hγ) r μ σ c x₀] with ω h0ω t
    rw [h0ω t]

private lemma extendedLowerExp_inv_wealth_eq
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {σMin σMax : ℝ} (hσ : σMin ≤ σMax)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0)
    (π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (hZ_mart : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ t ω)) :
    IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
        (fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ' T ω') ∧
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
        (fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ' T ω') = x₀⁻¹ := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΓ := nonempty_volatilityScenarioSet ℱ hσ
  have hm_bdd := hZ_mart.isScenarioIntegrableBdd_eval T
  have hsm_eq :
      (x₀ • fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ' T ω') =
        fun γ' ω' ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ' T ω' := by
    ext γ' ω'; simp [smul_eq_mul, div_eq_mul_inv]
  have hbdd_inv : IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
      (fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ' T ω') := by
    have h1 : IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
        (x₀ • fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ' T ω') := by
      simpa only [hsm_eq] using hm_bdd
    simpa [inv_smul_smul₀ hx₀.ne'] using h1.smul x₀⁻¹
  refine ⟨hbdd_inv, ?_⟩
  have h1 := hZ_mart.extendedLowerExp_eval hΓ T
  rw [← hsm_eq, extendedLowerExp_smul_of_nonneg hΓ hbdd_inv hx₀.le] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- **Lemma 4.1 (`\label{G_SDE}`, general necessary condition)**: if any admissible strategy
`\pi^* \in \Pi` satisfies the martingale ratio condition (`\label{ecmv}`), then the triplet
`(\bar{X}^{x_0, \pi^*}, \pi^*, Z^*)` with `Z_t^* = x_0 / \bar{X}_t^{x_0, \pi^*}` solves the
coupled linear `G`-FBSDE system (`\label{fbsde}`), `Z^*` coincides with `girsanovStatePriceProcess`,
and `\pi^*` equals `optimalLogStrategy` `(P \otimes dt)`-almost everywhere on `[0, T]`. -/
theorem log_utility_gfbsde_of_symmetricGMartingale_ratio
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax)
    (r μ : ℝ) {σ : ℝ} (hσ_ne : σ ≠ 0) (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π_star)
    (hCond : ∀ π, IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π →
      IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
        (fun γ t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
          discountedWealth hW r μ σ c x₀ π_star γ t ω)) :
    let Z_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ :=
      fun γ t ω ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ t ω
    SolvesLogUtilityGFBSDE hW (volatilityScenarioSet ℱ σMin σMax) r μ σ c x₀ T π_star Z_star ∧
      (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
        Z_star γ ≡ᵐ[P] girsanovStatePriceProcess hW r μ σ c γ) ∧
      (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∀ᵐ ω ∂P,
        ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)),
          π_star γ s ω = optimalLogStrategy μ r σ c γ s ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_star_u := isAdmissibleStrategy_iff.mp hπ_star
  let Z_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ :=
    fun γ t ω ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ t ω
  have hZ_mart : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1 Z_star :=
    zStar_isSymmetricGMartingaleFrom hW hc r μ σ c hπ_star
      (hCond _ (isAdmissibleStrategy_const ℱ _ 0))
  have hlow_eq := (extendedLowerExp_inv_wealth_eq hW hσ r μ σ c hx₀ T π_star hZ_mart).2
  have hpi_ae : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∀ᵐ ω ∂P,
      (fun s ↦ π_star γ s ω) =ᵐ[nnvolume] fun s ↦ optimalLogStrategy μ r σ c γ s ω := by
    intro γ hγΓ
    have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
    have h0 := admissible_ratio_martingale_drift_zero hW hc hγ hγΓ r μ σ c hx₀
      (isAdmissibleStrategy_const ℱ _ 0) hπ_star (hCond _ (isAdmissibleStrategy_const ℱ _ 0))
    have h1 := admissible_ratio_martingale_drift_zero hW hc hγ hγΓ r μ σ c hx₀
      (isAdmissibleStrategy_const ℱ _ 1) hπ_star (hCond _ (isAdmissibleStrategy_const ℱ _ 1))
    filter_upwards [h0, h1] with ω h0ω h1ω
    filter_upwards [h0ω, h1ω] with s hs0 hs1
    have hD : (μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2 = 0 := by
      have hid : (μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2 =
          (1 - π_star γ s ω) *
            ((μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2) -
          (0 - π_star γ s ω) *
            ((μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2) := by ring
      simp only [Pi.zero_apply] at hs0 hs1
      rw [hid, hs1, hs0, sub_zero]
    have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω).1
    simp only [optimalLogStrategy_apply, conjVarianceProcess_apply]
    field_simp [hσ_ne, hpos.ne']
    linarith [hD]
  have hZ_eq_girsanov : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      Z_star γ ≡ᵐ[P] girsanovStatePriceProcess hW r μ σ c γ := by
    intro γ hγΓ
    have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
    have hπ_opt := isAdmissibleStrategy_iff.mp
      (isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (σMax := σMax) hσ0 μ r σ c)
    obtain ⟨K₁, hK₁, hKb₁⟩ := hπ_star_u.2
    let M₀ : ℝ := max |σMin| |σMax|
    let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π_star γ s ω * σ * γ s ω
    let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ optimalLogStrategy μ r σ c γ s ω * σ * γ s ω
    have hH₁_pred : IsStronglyPredictable ℱ H₁ :=
      (StronglyMeasurable.mul (hπ_star_u.1 γ hγΓ) stronglyMeasurable_const).mul
        hγ.isStronglyPredictable
    have hH₂_pred : IsStronglyPredictable ℱ H₂ :=
      (StronglyMeasurable.mul (hπ_opt.1 γ hγΓ) stronglyMeasurable_const).mul
        hγ.isStronglyPredictable
    have hH₁_loc : LocallyBrownianIntegrable ℱ P H₁ :=
      locallyBrownianIntegrable_of_bdd hH₁_pred (K := K₁ * |σ| * M₀) fun s ω ↦ by
        dsimp only [H₁]; rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb₁ γ hγΓ s ω) (abs_nonneg _))
          (abs_scenario_le_max hγ s ω) (abs_nonneg _) (mul_nonneg hK₁ (abs_nonneg _))
    have hI_congr : hW.localItoIntegral H₁ ≡ᵐ[P] hW.localItoIntegral H₂ :=
      hW.localItoIntegral_congr_indist hc hH₁_loc hH₂_pred fun _ ↦ by
        filter_upwards [hpi_ae γ hγΓ] with ω hω
        exact (ae_restrict_of_ae hω).mono fun s hs ↦ by
          dsimp only [H₁, H₂]; dsimp only at hs; rw [hs]
    have h0_ratio := discountedWealth_div_optimalLogStrategy_indist hW hc hσ0 hγ r μ hσ_ne c hx₀
      (isAdmissibleStrategy_const ℱ _ 0)
    have h0_ind := discountedWealth_zero_indist hW hc hγ r μ σ c x₀
    filter_upwards [hpi_ae γ hγΓ, hI_congr, h0_ratio, h0_ind] with ω hpiω hIω hrω h0ω t
    have hw_eq : discountedWealth hW r μ σ c x₀ π_star γ t ω =
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω := by
      rw [discountedWealth_apply, discountedWealth_apply]
      have hi1 : ∫ s in Set.Ioc 0 t, π_star γ s ω * (μ - r) ∂nnvolume =
          ∫ s in Set.Ioc 0 t, optimalLogStrategy μ r σ c γ s ω * (μ - r) ∂nnvolume :=
        setIntegral_congr_ae measurableSet_Ioc (hpiω.mono fun s hs _ ↦ by dsimp only at hs; rw [hs])
      have hi2 : ∫ s in Set.Ioc 0 t,
            (π_star γ s ω * c - (1 / 2) * (π_star γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume =
          ∫ s in Set.Ioc 0 t,
            (optimalLogStrategy μ r σ c γ s ω * c -
              (1 / 2) * (optimalLogStrategy μ r σ c γ s ω) ^ 2 * σ ^ 2) *
              (γ s ω) ^ 2 ∂nnvolume :=
        setIntegral_congr_ae measurableSet_Ioc (hpiω.mono fun s hs _ ↦ by dsimp only at hs; rw [hs])
      rw [hi1, hi2, hIω t]
    calc Z_star γ t ω
        = x₀ / discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω := by
          dsimp only [Z_star]; rw [hw_eq]
      _ = discountedWealth hW r μ σ c x₀ (fun _ _ _ ↦ 0) γ t ω /
            discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω := by
          rw [h0ω t]
      _ = girsanovStatePriceProcess hW r μ σ c γ t ω := by
          simpa [girsanovStatePriceProcess] using hrω t
  have hZ_sde : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, Z_star γ ≡ᵐ[P] fun t ω ↦
      1 + hW.localItoIntegral
        (fun s ω' ↦ Z_star γ s ω' * (-(c / σ) * γ s ω' - ((μ - r) / σ) * (γ s ω')⁻¹)) t ω := by
    intro γ hγΓ
    have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
    let G_g : ℝ≥0 → Ω → ℝ := fun s ω ↦ -(c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹
    have hG_pred : IsStronglyPredictable ℱ G_g := by
      simpa [G_g, sub_eq_add_neg, neg_mul] using
        girsanovIntegrand_pred hγ (-(c / σ)) (-((μ - r) / σ))
    have hG_bdd : ∀ s ω, |G_g s ω| ≤ |-(c / σ)| * max |σMin| |σMax| + |-((μ - r) / σ)| * σMin⁻¹ :=
      fun s ω ↦ by
        simpa [G_g, sub_eq_add_neg, neg_mul] using
          girsanovIntegrand_bdd hσ0 hγ (-(c / σ)) (-((μ - r) / σ)) s ω
    have hK₁_loc : LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ girsanovStatePriceProcess hW r μ σ c γ s ω * G_g s ω) :=
      hW.locallyBrownianIntegrable_stochasticExp_mul hc
        (locallyBrownianIntegrable_of_bdd hG_pred hG_bdd)
    have hK₂_pred : IsStronglyPredictable ℱ (fun s ω ↦ Z_star γ s ω * G_g s ω) :=
      (StronglyMeasurable.div stronglyMeasurable_const
        (isStronglyPredictable_discountedWealth hW hγ r μ σ c x₀ (hπ_star_u.1 γ hγΓ))).mul hG_pred
    have hIK := hW.localItoIntegral_congr_indist hc hK₁_loc hK₂_pred fun _ ↦ by
      filter_upwards [hZ_eq_girsanov γ hγΓ] with ω hω
      exact .of_forall fun s ↦ by rw [hω s]
    filter_upwards [hZ_eq_girsanov γ hγΓ,
      girsanovStatePriceProcess_sde_indist hW hc hσ0 hγ r μ σ c, hIK] with ω hZω hSDE hIω t
    rw [hZω t, hSDE t, hIω t]
  refine ⟨⟨hπ_star,
      fun γ hγ ↦ discountedWealth_zero_ae_eq hW hc (mem_volatilityScenarioSet_iff.mp hγ) hγ
        hπ_star r μ σ c x₀,
      fun γ hγ ↦ (discountedWealth_sde_indist hW hc (mem_volatilityScenarioSet_iff.mp hγ) hγ
        hπ_star r μ σ c x₀).mono (fun _ hω t _ ↦ hω t),
      hZ_mart, hZ_sde, fun γ _ ↦ .of_forall fun ω ↦ by
        dsimp only [Z_star]; rw [hlow_eq]
        field_simp [hx₀.ne', (discountedWealth_pos hW r μ σ c hx₀ _ γ T ω).ne']⟩,
    hZ_eq_girsanov,
    fun γ hγΓ ↦ (hpi_ae γ hγΓ).mono fun _ hω ↦ ae_restrict_of_ae hω⟩

/-- **State-price conditional expectation identity** (eq. `\label{Z}` of `arXiv:2206.05991`):
under the martingale ratio condition (`\label{ecmv}`), for `t \le T`,
`Z_t^* = x_0 / \bar{X}_t^{x_0, \pi^*} = \mathcal{E}_t[1 / \bar{X}_T^{x_0, \pi^*}] /
\mathcal{E}[1 / \bar{X}_T^{x_0, \pi^*}]` `P`-almost surely. -/
theorem statePrice_eq_condExp_div_lowerExp
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ : σMin ≤ σMax)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {t T : ℝ≥0} (ht : t ≤ T)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π_star)
    (hCond : ∀ π, IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π →
      IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
        (fun γ t' ω ↦ discountedWealth hW r μ σ c x₀ π γ t' ω /
          discountedWealth hW r μ σ c x₀ π_star γ t' ω))
    {γ : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ volatilityScenarioSet ℱ σMin σMax) :
    (fun ω ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ t ω) =ᵐ[P] fun ω ↦
      P[fun ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ T ω' | ℱ t] ω /
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ' T ω') := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hZ_mart := zStar_isSymmetricGMartingaleFrom hW hc r μ σ c hπ_star
    (hCond _ (isAdmissibleStrategy_const ℱ _ 0))
  have hlow_eq := (extendedLowerExp_inv_wealth_eq hW hσ r μ σ c hx₀ T π_star hZ_mart).2
  have hce := ((isSymmetricGMartingale_iff.mp (isSymmetricGMartingaleFrom_iff.mp hZ_mart).1) γ
    hγ).condExp_ae_eq ht
  have hsmul_f :
      (fun ω' ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ T ω') =
        x₀ • (fun ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ T ω') := by
    ext ω'; simp [smul_eq_mul, div_eq_mul_inv]
  have hsmul := condExp_smul x₀ (fun ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ T ω')
    (ℱ t) (μ := P)
  rw [← hsmul_f] at hsmul
  filter_upwards [hce, hsmul] with ω hceω hsmω
  rw [hlow_eq, ← hceω, hsmω]
  simp [smul_eq_mul, div_eq_inv_mul]

/-- **Lemma 4.1 (`\label{G_SDE}`)**: the optimal log-utility strategy
`\pi_t^* = \frac{(\mu - r)\rho_t + c}{\sigma^2}` together with `Z_t^*` solves the coupled
linear `G`-FBSDE system (`\label{fbsde}`). -/
theorem log_utility_gfbsde_of_optimalLogStrategy (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r μ : ℝ) {σ : ℝ} (hσ_ne : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    SolvesLogUtilityGFBSDE hW (volatilityScenarioSet ℱ σMin σMax) r μ σ c x₀ T
      (optimalLogStrategy μ r σ c) (girsanovStatePriceProcess hW r μ σ c) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_opt := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (σMax := σMax) hσ0 μ r σ c
  have hzero_mart := discountedWealth_div_optimalLogStrategy_isSymmetricGMartingale
    (σMax := σMax) hW hc hσ0 r μ hσ_ne c hx₀
    (isAdmissibleStrategy_const ℱ (volatilityScenarioSet ℱ σMin σMax) 0)
  have hZ_mart := zStar_isSymmetricGMartingaleFrom hW hc r μ σ c hπ_opt hzero_mart
  have hlow_eq := (extendedLowerExp_inv_wealth_eq hW hσ r μ σ c hx₀ T
    (optimalLogStrategy μ r σ c) hZ_mart).2
  refine ⟨hπ_opt,
    fun γ hγ ↦ discountedWealth_zero_ae_eq hW hc (mem_volatilityScenarioSet_iff.mp hγ) hγ
      hπ_opt r μ σ c x₀,
    fun γ hγ ↦ (discountedWealth_sde_indist hW hc (mem_volatilityScenarioSet_iff.mp hγ) hγ
      hπ_opt r μ σ c x₀).mono (fun _ hω t _ ↦ hω t),
    girsanovStatePriceProcess_is_symmetricGMartingale hW hc hσ0 r μ σ c,
    fun γ hγ ↦ girsanovStatePriceProcess_sde_indist hW hc hσ0
      (mem_volatilityScenarioSet_iff.mp hγ) r μ σ c,
    fun γ hγ ↦ ?_⟩
  have hzero_ratio := discountedWealth_div_optimalLogStrategy_indist hW hc hσ0
    (mem_volatilityScenarioSet_iff.mp hγ) r μ hσ_ne c hx₀
    (isAdmissibleStrategy_const ℱ (volatilityScenarioSet ℱ σMin σMax) 0)
  have h0_ind := discountedWealth_zero_indist hW hc (mem_volatilityScenarioSet_iff.mp hγ)
    r μ σ c x₀
  filter_upwards [hzero_ratio.ae_eq_eval T, h0_ind.ae_eq_eval T] with ω hω h0ω
  rw [hlow_eq]
  have hZ_eq : girsanovStatePriceProcess hW r μ σ c γ T ω =
      x₀ / discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ T ω := by
    have h1 : x₀ / discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ T ω =
        girsanovStatePriceProcess hW r μ σ c γ T ω := by
      simpa [h0ω, girsanovStatePriceProcess] using hω
    exact h1.symm
  rw [hZ_eq]
  field_simp [hx₀.ne', (discountedWealth_pos hW r μ σ c hx₀ _ γ T ω).ne']

/-- **Theorem 4.2 (`\label{t_1}`)**: for log-utility `U(x) = \ln x`, the explicit strategy
`\pi_t^* = \frac{(\mu - r)\rho_t + c}{\sigma^2}` maximizes `\mathcal{E}[\ln(\bar{X}_T^{x_0,
\pi})]` over all admissible strategies `\pi \in \Pi`. -/
theorem optimalLogStrategy_is_optimal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r μ : ℝ) {σ : ℝ} (hσ_ne : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    ∀ π, IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log
            (discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact log_utility_sufficient_condition_volatility hW hc hσ r μ σ c hx₀
    (isAdmissibleStrategy_optimalLogStrategy hσ0 μ r σ c) T
    (fun _ hπ ↦ discountedWealth_div_optimalLogStrategy_isSymmetricGMartingale hW hc hσ0
      r μ hσ_ne c hx₀ hπ)

end OptimalLogStrategy

end Papers.arxiv_2206_05991
