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
  `Papers.«arxiv-2206.05991».discountedWealth_div_optimalLogStrategy_isSymmetricGSupermartingale`,
  `Papers.«arxiv-2206.05991».discountedWealth_div_optimalLogStrategy_isSymmetricGMartingale`,
  `Papers.«arxiv-2206.05991».optimalLogStrategy_is_optimal`: explicit optimal strategy and
  Theorem 4.2 of `arXiv:2206.05991`.

## Source correspondence

* `main.tex`: Section 4 (Lemma 4.1, Theorem 4.2, eqs. (4.2)–(4.9), and Corollary 4.3).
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
(Section 4, eqs. (4.3) and (4.4) of `arXiv:2206.05991v1`). -/
def girsanovStatePriceProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (r μ σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  hW.stochasticExp (fun s ω ↦ -(c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹)

/-- Pointwise evaluation of `girsanovStatePriceProcess`. -/
theorem girsanovStatePriceProcess_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (r μ σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    girsanovStatePriceProcess hW r μ σ c γ t ω =
      hW.stochasticExp (fun s ω' ↦ -(c / σ) * γ s ω' - ((μ - r) / σ) * (γ s ω')⁻¹) t ω := by rfl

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

/-- **Backward linear G-SDE** (eq. (4.4) of `arXiv:2206.05991v1`):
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

/-- **G-Girsanov drift-removal identity** (Theorem 2.8 & Lemma 4.1):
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
  have hW_ind := discountedWealth_eq_mul_stochasticExp hW hγ
    (mem_volatilityScenarioSet_iff.mpr hγ) (isAdmissibleStrategy_const ℱ P _ 0 1) r μ σ c x₀
  filter_upwards [hmul, hW_ind] with ω hω hW_ω t
  have hW_eq := hW_ω t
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

private lemma integrableOn_strategyLogDrift_parts_ae [IsProbabilityMeasure P]
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ)
    (μ r σ c : ℝ) {p : ℝ≥0 → Ω → ℝ} (hp : BrownianIntegrable ℱ P p) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ p s ω * (μ - r)) (Set.Ioc 0 t) nnvolume ∧
        IntegrableOn (fun s ↦ (p s ω * c - (1 / 2) * (p s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2)
          (Set.Ioc 0 t) nnvolume := by
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦ abs_scenario_le_max hγ s ω
  have hsm_γ : ∀ ω, StronglyMeasurable (fun s ↦ γ s ω) := fun ω ↦
    ((hγ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable
  filter_upwards [hp.locallyBrownianIntegrable.ae_memLp] with ω hmem t
  have hmem_t : MemLp (fun s ↦ p s ω) 2 (nnvolume.restrict (Set.Ioc 0 t)) := by
    have hm := hmem t
    rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
  have hint_p : IntegrableOn (fun s ↦ p s ω) (Set.Ioc 0 t) nnvolume :=
    hmem_t.integrable one_le_two
  have hint_sq : IntegrableOn (fun s ↦ (p s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
    hmem_t.integrable_sq
  refine ⟨hint_p.mul_const _, ?_⟩
  refine Integrable.mono'
    ((hint_p.norm.const_mul (|c| * M ^ 2)).add
      (hint_sq.norm.const_mul ((1 / 2) * σ ^ 2 * M ^ 2)))
    ((((hint_p.aestronglyMeasurable.mul_const c).sub
      ((hint_sq.aestronglyMeasurable.const_mul (1 / 2)).mul_const (σ ^ 2))).mul
      ((hsm_γ ω).aestronglyMeasurable.pow 2))) (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
  have hγs : |γ s ω| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hγb s ω) 2
  refine (mul_le_mul (abs_sub (p s ω * c) ((1 / 2) * (p s ω) ^ 2 * σ ^ 2)) hγs
    (sq_nonneg _) (by positivity)).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_pow, abs_pow, sq_abs, sq_abs]
  ring_nf; rfl

/-- **Forward discounted wealth G-SDE** (Section 3 wealth SDE / eq. (4.3) of
`arXiv:2206.05991v1`): for every admissible strategy `\pi \in \Pi` and volatility scenario
`\gamma \in \Gamma`, the discounted wealth `\bar{X}_t^{x_0, \pi}` is `P`-indistinguishable from
`x_0 + \int_0^t \pi_s \bar{X}_s ((\mu - r) ds + c d\langle B \rangle_s) +
\int_0^t \pi_s \bar{X}_s \sigma dB_s`. -/
theorem discountedWealth_sde_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ)
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hγΓ : γ ∈ Γ) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ P Γ T π)
    (r μ σ c x₀ : ℝ) :
    discountedWealth hW r μ σ c x₀ π γ ≡ᵐ[P] fun t ω ↦
      x₀ + (∫ s in Set.Ioc 0 t,
          π γ s ω * discountedWealth hW r μ σ c x₀ π γ s ω *
            ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦
          π γ s ω' * discountedWealth hW r μ σ c x₀ π γ s ω' * σ * γ s ω') t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_bi : BrownianIntegrable ℱ P (π γ) := (isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ * γ s ω
  have hH_bi : BrownianIntegrable ℱ P H := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * σ) := by
      simpa only [mul_comm σ] using hπ_bi.const_mul σ
    exact h1.mul_of_bound hγ.isStronglyPredictable (max |σMin| |σMax|) fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_scenario_le_max hγ s ω
  have hH_loc : LocallyBrownianIntegrable ℱ P H := hH_bi.locallyBrownianIntegrable
  let b₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * (μ - r)
  let b₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
  let b : ℝ≥0 → Ω → ℝ := fun s ω ↦ b₁ s ω + b₂ s ω
  have hb₁_pred : IsStronglyPredictable ℱ b₁ :=
    StronglyMeasurable.mul hπ_bi.isStronglyPredictable stronglyMeasurable_const
  have hb₂_pred : IsStronglyPredictable ℱ b₂ :=
    ((StronglyMeasurable.mul hπ_bi.isStronglyPredictable stronglyMeasurable_const).sub
      ((stronglyMeasurable_const.mul (hπ_bi.isStronglyPredictable.pow 2)).mul
        stronglyMeasurable_const)).mul (hγ.isStronglyPredictable.pow 2)
  have hparts_ae := integrableOn_strategyLogDrift_parts_ae (P := P) hγ μ r σ c hπ_bi
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦
    hW.localItoIntegral H t ω + (∫ s in Set.Ioc 0 t, b₁ s ω ∂nnvolume) +
      ∫ s in Set.Ioc 0 t, b₂ s ω ∂nnvolume
  have hW_eq : ∀ t ω, discountedWealth hW r μ σ c x₀ π γ t ω = x₀ * Real.exp (X t ω) := by
    intro t ω
    rw [discountedWealth_apply]
    dsimp only [X, b₁, b₂, H]
    congr 2; ring
  have hX_pred : IsStronglyPredictable ℱ X :=
    ((hW.isStronglyPredictable_localItoIntegral H).add
      (isStronglyPredictable_integral_Ioc hb₁_pred)).add
      (isStronglyPredictable_integral_Ioc hb₂_pred)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hW.ae_continuous_localItoIntegral hc hH_loc, hparts_ae] with ω hcI hω
    exact (hcI.add (continuous_integral_Ioc_of_forall_integrable fun T' ↦ (hω T').1)).add
      (continuous_integral_Ioc_of_forall_integrable fun T' ↦ (hω T').2)
  have hIic : ∀ t : ℝ≥0, nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) :=
    fun t ↦ by rw [← Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
  let f : ℝ → ℝ := fun y ↦ x₀ * Real.exp y
  have hf : ContDiff ℝ 2 f := contDiff_const.mul Real.contDiff_exp
  have hdf : ∀ y, deriv f y = f y := fun y ↦ by simp [f, Real.differentiable_exp.differentiableAt]
  have hddf : ∀ y, deriv (deriv f) y = f y := fun y ↦ by rw [show deriv f = f from funext hdf, hdf]
  have hb_int_ae (N : ℕ) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Set.Iic (N : ℝ≥0)) nnvolume :=
    hparts_ae.mono fun ω hω ↦ by rw [IntegrableOn, hIic (N : ℝ≥0)]; exact (hω N).1.add (hω N).2
  have hX_repr (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0),
      X t ω = X 0 ω + hW.localItoIntegral H t ω + ∫ s in Set.Iic t, b s ω ∂nnvolume := by
    filter_upwards [hW.localItoIntegral_zero_time_ae_eq hc hH_loc, hparts_ae] with ω h0 hω t _
    have hX0 : X 0 ω = 0 := by dsimp only [X]; rw [show hW.localItoIntegral H 0 ω = 0 from h0]; simp
    have hint : ∫ s in Set.Ioc 0 t, b s ω ∂nnvolume =
        (∫ s in Set.Ioc 0 t, b₁ s ω ∂nnvolume) + ∫ s in Set.Ioc 0 t, b₂ s ω ∂nnvolume :=
      integral_add (hω t).1 (hω t).2
    rw [hX0, zero_add]; dsimp only [X]; rw [hIic t, hint]; ring
  have hito (N : ℕ) := hW.ito_formula_contDiff_predictable hc hf (T := (N : ℝ≥0)) hX_pred hX_cont
    hH_loc (hb_int_ae N) (hX_repr N)
  filter_upwards [ae_all_iff.mpr hito, hW.localItoIntegral_zero_time_ae_eq hc hH_loc] with
    ω hN h0 t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  have hN_eq := hN N t (NNReal.coe_le_coe.mp hle)
  have hf0 : f (X 0 ω) = x₀ := by simp [f, X, show hW.localItoIntegral H 0 ω = 0 from h0]
  have hI_fn : (fun s ω' ↦ deriv f (X s ω') * H s ω') =
      fun s ω' ↦ π γ s ω' * discountedWealth hW r μ σ c x₀ π γ s ω' * σ * γ s ω' := by
    ext s ω'; rw [hdf, hW_eq s ω']; dsimp only [f, H]; ring
  have hIic_eq :
      (∫ s in Set.Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (H s ω) ^ 2) ∂nnvolume) =
      ∫ s in Set.Ioc 0 t, π γ s ω * discountedWealth hW r μ σ c x₀ π γ s ω *
        ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume := by
    rw [show (∫ s in Set.Iic t, (deriv f (X s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (X s ω) * (H s ω) ^ 2) ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, (deriv f (X s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (X s ω) * (H s ω) ^ 2) ∂nnvolume from by simp only [hIic t]]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [hdf, hddf, hW_eq s ω]; dsimp only [f, b, b₁, b₂, H]; ring
  rw [hI_fn, hIic_eq, hf0, show f (X t ω) = discountedWealth hW r μ σ c x₀ π γ t ω from
    (hW_eq t ω).symm] at hN_eq
  linarith

/-- **Coupled linear G-FBSDE system** (Section 4, eq. (4.3) of `arXiv:2206.05991v1`):
a triplet `(\bar{X}, \pi^*, Z^*)` satisfies the initial condition `\bar{X}_0 = x_0`, the
forward wealth equation on `[0, T]`, the backward state-price SDE
`dZ_t^* = -\frac{c}{\sigma} Z_t^* dB_t - \frac{\mu - r}{\sigma} Z_t^* d\tilde{B}_t`, and
the terminal log-utility coupling
`Z_T^* = \frac{1}{\mathcal{E}[1/\bar{X}_T] \bar{X}_T}` `P`-almost surely. -/
def SolvesLogUtilityGFBSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (r μ σ c x₀ : ℝ) (T : ℝ≥0)
    (π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (Z_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  IsAdmissibleStrategy ℱ P Γ T π_star ∧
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

/-- Unfolding characterization of `SolvesLogUtilityGFBSDE`. -/
theorem solvesLogUtilityGFBSDE_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (r μ σ c x₀ : ℝ) (T : ℝ≥0)
    (π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (Z_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) :
    SolvesLogUtilityGFBSDE hW Γ r μ σ c x₀ T π_star Z_star ↔
      IsAdmissibleStrategy ℱ P Γ T π_star ∧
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
          1 / (extendedLowerExp P Γ
              (fun γ' ω' ↦ 1 / discountedWealth hW r μ σ c x₀ π_star γ' T ω') *
            discountedWealth hW r μ σ c x₀ π_star γ T ω)) := by rfl

end GFBSDEAndGirsanov

/-! ### 2. Auxiliary BSDE process, explicit optimal log-utility strategy, and Theorem 4.2 -/

section OptimalLogStrategy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Explicit log-utility optimal strategy** (Theorem 4.2, eq. (4.9) of `arXiv:2206.05991v1`):
`\pi_t^* = \frac{(\mu - r)\rho_t + c}{\sigma^2}`. -/
def optimalLogStrategy (μ r σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((μ - r) * conjVarianceProcess γ t ω + c) / σ ^ 2

/-- Pointwise evaluation of `optimalLogStrategy`. -/
theorem optimalLogStrategy_apply (μ r σ c : ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    optimalLogStrategy μ r σ c γ t ω =
      ((μ - r) * conjVarianceProcess γ t ω + c) / σ ^ 2 := by rfl

private lemma optimalLogStrategy_abs_le {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    (μ r σ c : ℝ) {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ)
    (t : ℝ≥0) (ω : Ω) :
    |optimalLogStrategy μ r σ c γ t ω| ≤
      (|μ - r| * max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| + |c|) / σ ^ 2 := by
  let B : ℝ := max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹|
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

/-- **Admissibility of `\pi^*`**: whenever `0 < \sigma_{\min}`, `optimalLogStrategy \mu r \sigma c`
is strongly predictable and uniformly bounded (hence in `M_{\tilde{G}}^2(\Omega_T)`) across
`volatilityScenarioSet \mathcal{F} \sigma_{\min} \sigma_{\max}`. -/
theorem isAdmissibleStrategy_optimalLogStrategy {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    [IsFiniteMeasure P] (μ r σ c : ℝ) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T
      (optimalLogStrategy μ r σ c) := by
  refine isAdmissibleStrategy_of_bdd T (fun γ hγ ↦ ?_)
    (K := (|μ - r| * max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| + |c|) / σ ^ 2) (fun γ hγ t ω ↦ ?_)
  · rw [mem_volatilityScenarioSet_iff] at hγ
    change StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ ((μ - r) * conjVarianceProcess γ p.1 p.2 + c) * (σ ^ 2)⁻¹)
    exact ((stronglyMeasurable_const.mul
      (isStronglyPredictable_conjVarianceProcess hγ.isStronglyPredictable)).add
      stronglyMeasurable_const).mul stronglyMeasurable_const
  · rw [mem_volatilityScenarioSet_iff] at hγ
    exact optimalLogStrategy_abs_le hσ0 μ r σ c hγ t ω

/-- **Auxiliary backward process `M_t`** (Section 4, eqs. (4.5)–(4.7) of
`arXiv:2206.05991v1`):
`M_t = \exp(-\int_t^T a_s ds - \int_t^T b_s d\langle B \rangle_s)` with `M_T = 1`, where
`a_s = \pi_s^*(\mu - r)` and `b_s = -\pi_s^*(\pi_s^* \sigma^2 - c)`. -/
def auxiliaryBSDEProcess (μ r σ c : ℝ) (T : ℝ≥0) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(∫ s in Set.Ioc t T, optimalLogStrategy μ r σ c γ s ω * (μ - r) ∂nnvolume) -
    ∫ s in Set.Ioc t T,
      (-optimalLogStrategy μ r σ c γ s ω * (optimalLogStrategy μ r σ c γ s ω * σ ^ 2 - c)) *
        (γ s ω) ^ 2 ∂nnvolume)

/-- Pointwise evaluation of `auxiliaryBSDEProcess`. -/
theorem auxiliaryBSDEProcess_apply (μ r σ c : ℝ) (T : ℝ≥0) (γ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    auxiliaryBSDEProcess μ r σ c T γ t ω =
      Real.exp (-(∫ s in Set.Ioc t T, optimalLogStrategy μ r σ c γ s ω * (μ - r) ∂nnvolume) -
        ∫ s in Set.Ioc t T,
          (-optimalLogStrategy μ r σ c γ s ω * (optimalLogStrategy μ r σ c γ s ω * σ ^ 2 - c)) *
            (γ s ω) ^ 2 ∂nnvolume) := by rfl

/-- Terminal condition `M_T = 1` (eq. (4.5)). -/
@[simp]
theorem auxiliaryBSDEProcess_terminal (μ r σ c : ℝ) (T : ℝ≥0)
    (γ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    auxiliaryBSDEProcess μ r σ c T γ T ω = 1 := by
  simp [auxiliaryBSDEProcess]

/-- **Auxiliary BSDE martingale identity** (eq. (4.8) of `arXiv:2206.05991v1`):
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
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  have hγΓ : γ ∈ volatilityScenarioSet ℱ σMin σMax := mem_volatilityScenarioSet_iff.mpr hγ
  have hπ_star_pred : IsStronglyPredictable ℱ (optimalLogStrategy μ r σ c γ) :=
    ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγΓ).isStronglyPredictable
  let K : ℝ := (|μ - r| * max |(σMax ^ 2)⁻¹| |(σMin ^ 2)⁻¹| + |c|) / σ ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hKb : ∀ s ω, |optimalLogStrategy μ r σ c γ s ω| ≤ K :=
    fun s ω ↦ optimalLogStrategy_abs_le hσ0 μ r σ c hγ s ω
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦ abs_scenario_le_max hγ s ω
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ optimalLogStrategy μ r σ c γ s ω * σ * γ s ω
  have hH_pred : IsStronglyPredictable ℱ H :=
    (StronglyMeasurable.mul hπ_star_pred stronglyMeasurable_const).mul hγ.isStronglyPredictable
  have hH_bdd : ∀ s ω, |H s ω| ≤ K * |σ| * M := fun s ω ↦ by
    dsimp only [H]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb s ω) (abs_nonneg _))
      (hγb s ω) (abs_nonneg _) (mul_nonneg hK0 (abs_nonneg _))
  have hneg_I := hW.localItoIntegral_const_mul_indist hc (-1 : ℝ)
    (locallyBrownianIntegrable_of_bdd hH_pred hH_bdd)
  have hW_ind := discountedWealth_eq_mul_stochasticExp hW hγ hγΓ hπ_star r μ σ c x₀
  filter_upwards [hneg_I, hW_ind] with ω hω hW_ω t
  split_ifs with htT
  · let f₁ : ℝ≥0 → ℝ := fun s ↦ optimalLogStrategy μ r σ c γ s ω * (μ - r)
    let f₂ : ℝ≥0 → ℝ := fun s ↦
      (-optimalLogStrategy μ r σ c γ s ω *
        (optimalLogStrategy μ r σ c γ s ω * σ ^ 2 - c)) * (γ s ω) ^ 2
    have hf₁_pred : IsStronglyPredictable ℱ
        (fun s ω' ↦ optimalLogStrategy μ r σ c γ s ω' * (μ - r)) :=
      StronglyMeasurable.mul hπ_star_pred stronglyMeasurable_const
    have hsm1 : IntegrableOn f₁ (Set.Ioc 0 T) nnvolume :=
      integrableOn_section_of_isStronglyPredictable_bdd hf₁_pred (C := K * |μ - r|)
        (fun s ω' ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKb s ω') (abs_nonneg _)) T ω
    have hsm2 : IntegrableOn f₂ (Set.Ioc 0 T) nnvolume := by
      have hsm_pred : IsStronglyPredictable ℱ (fun s ω' ↦
          (-optimalLogStrategy μ r σ c γ s ω' *
            (optimalLogStrategy μ r σ c γ s ω' * σ ^ 2 - c)) * (γ s ω') ^ 2) :=
        (hπ_star_pred.neg.mul
          ((hπ_star_pred.mul_const (σ ^ 2)).sub stronglyMeasurable_const)).mul
          (hγ.isStronglyPredictable.pow 2)
      refine integrableOn_section_of_isStronglyPredictable_bdd hsm_pred
        (C := K * (K * σ ^ 2 + |c|) * M ^ 2) (fun s ω' ↦ ?_) T ω
      rw [abs_mul, abs_mul, abs_neg, abs_pow]
      have h1 : |optimalLogStrategy μ r σ c γ s ω' * σ ^ 2 - c| ≤ K * σ ^ 2 + |c| :=
        (abs_sub _ _).trans (add_le_add
          (by rw [abs_mul, abs_sq]; exact mul_le_mul_of_nonneg_right (hKb s ω') (sq_nonneg σ))
          le_rfl)
      exact mul_le_mul (mul_le_mul (hKb s ω') h1 (abs_nonneg _) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) (hγb s ω') 2) (sq_nonneg _) (by positivity)
    have hdisj : Disjoint (Set.Ioc 0 t) (Set.Ioc t T) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    have hsplit := setIntegral_union hdisj measurableSet_Ioc
      ((hsm1.add hsm2).mono_set (Set.Ioc_subset_Ioc_right htT))
      ((hsm1.add hsm2).mono_set (Set.Ioc_subset_Ioc_left bot_le))
    rw [Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ t from bot_le) htT] at hsplit
    have hM_t : auxiliaryBSDEProcess μ r σ c T γ t ω =
        Real.exp (-(∫ s in Set.Ioc t T, (f₁ s + f₂ s) ∂nnvolume)) := by
      rw [auxiliaryBSDEProcess]; change Real.exp (-(∫ s in Set.Ioc t T, f₁ s ∂nnvolume) - _) = _
      rw [sub_eq_add_neg, ← neg_add, ← integral_add (hsm1.mono_set (Set.Ioc_subset_Ioc_left bot_le))
        (hsm2.mono_set (Set.Ioc_subset_Ioc_left bot_le))]
    have hM_0 : auxiliaryBSDEProcess μ r σ c T γ 0 ω =
        Real.exp (-(∫ s in Set.Ioc 0 T, (f₁ s + f₂ s) ∂nnvolume)) := by
      rw [auxiliaryBSDEProcess]; change Real.exp (-(∫ s in Set.Ioc 0 T, f₁ s ∂nnvolume) - _) = _
      rw [sub_eq_add_neg, ← neg_add, ← integral_add hsm1 hsm2]
    have hI_neg : hW.localItoIntegral
        (fun s ω' ↦ -optimalLogStrategy μ r σ c γ s ω' * σ * γ s ω') t ω =
        -hW.localItoIntegral H t ω := by
      rw [show (fun s ω' ↦ -optimalLogStrategy μ r σ c γ s ω' * σ * γ s ω') =
        fun s ω' ↦ (-1 : ℝ) * H s ω' from funext fun _ ↦ funext fun _ ↦ by simp [H], hω t]
      ring
    have hqv_neg : itoQuadVar
        (fun s ω' ↦ -optimalLogStrategy μ r σ c γ s ω' * σ * γ s ω') t ω = itoQuadVar H t ω := by
      simp only [itoQuadVar_apply, H]; refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      ring
    have hint_H : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
      have hp_H : IsStronglyPredictable ℱ (fun s ω' ↦ (H s ω') ^ 2) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact (hH_pred : StronglyMeasurable _).pow 2
      refine integrableOn_section_of_isStronglyPredictable_bdd hp_H
        (C := (K * |σ| * M) ^ 2) (fun s ω' ↦ ?_) t ω
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd s ω') 2
    have hW_eq := hW_ω t
    rw [hM_t, hM_0, hW_eq, hW.stochasticExp_apply, hW.stochasticExp_apply, hI_neg, hqv_neg]
    by_cases hx₀ : x₀ = 0
    · simp [hx₀]
    · have hexp_w :
          (∫ s in Set.Ioc 0 t, optimalLogStrategy μ r σ c γ s ω * (μ - r + c * (γ s ω) ^ 2)
            ∂nnvolume) =
          (∫ s in Set.Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume) + itoQuadVar H t ω := by
        have h1 := integral_add ((hsm1.add hsm2).mono_set (Set.Ioc_subset_Ioc_right htT)) hint_H
        simp only [Pi.add_apply] at h1
        rw [itoQuadVar_apply, ← h1]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        dsimp only [f₁, f₂, H]; ring
      rw [hexp_w]
      change Real.exp (-(∫ s in Set.Ioc t T, (f₁ s + f₂ s) ∂nnvolume)) /
          (x₀ * Real.exp ((∫ s in Set.Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume) + itoQuadVar H t ω) *
            Real.exp (hW.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω)) = _
      have hden :
          (∫ s in Set.Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume) + itoQuadVar H t ω +
            (hW.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω) =
          (∫ s in Set.Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume) +
            hW.localItoIntegral H t ω + (1 / 2) * itoQuadVar H t ω := by ring
      rw [mul_assoc x₀, div_mul_eq_div_div, div_right_comm, ← Real.exp_add, hden,
        ← Real.exp_sub, div_mul_eq_mul_div _ x₀, ← Real.exp_add]
      congr 2
      simp only [Pi.add_apply] at hsplit
      linarith
  · rfl

/-- **Exact Doléans–Dade ratio identity** (Section 4, display preceding Theorem 4.2):
for any admissible strategy `\pi \in \Pi`, `\bar{X}_t^{x_0, \pi} / \bar{X}_t^{x_0, \pi^*}` is
`P`-indistinguishable from
`\mathcal{E}((\sigma \pi - c/\sigma) \bullet B - \frac{\mu - r}{\sigma} \bullet \tilde{B})_t`. -/
theorem discountedWealth_div_optimalLogStrategy_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π) :
    (fun t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω) ≡ᵐ[P]
      hW.stochasticExp (fun s ω ↦
        (σ * π γ s ω - c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  have hγΓ : γ ∈ volatilityScenarioSet ℱ σMin σMax := mem_volatilityScenarioSet_iff.mpr hγ
  have hπ_bi : BrownianIntegrable ℱ P (π γ) := (isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ
  have hπ_star_bi : BrownianIntegrable ℱ P (optimalLogStrategy μ r σ c γ) :=
    (isAdmissibleStrategy_iff.mp hπ_star).1 γ hγΓ
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦ abs_scenario_le_max hγ s ω
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ * γ s ω
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ optimalLogStrategy μ r σ c γ s ω * σ * γ s ω
  have hH₁_bi : BrownianIntegrable ℱ P H₁ := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * σ) := by
      simpa only [mul_comm σ] using hπ_bi.const_mul σ
    exact h1.mul_of_bound hγ.isStronglyPredictable M fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact hγb s ω
  have hH₂_bi : BrownianIntegrable ℱ P H₂ := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ optimalLogStrategy μ r σ c γ s ω * σ) := by
      simpa only [mul_comm σ] using hπ_star_bi.const_mul σ
    exact h1.mul_of_bound hγ.isStronglyPredictable M fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact hγb s ω
  have hsub_I := hW.localItoIntegral_sub_indist hc
    hH₁_bi.locallyBrownianIntegrable hH₂_bi.locallyBrownianIntegrable
  have hw₁ := discountedWealth_eq_mul_stochasticExp hW hγ hγΓ hπ r μ σ c x₀
  have hw₂ := discountedWealth_eq_mul_stochasticExp hW hγ hγΓ hπ_star r μ σ c x₀
  filter_upwards [hsub_I, hw₁, hw₂, hπ_bi.locallyBrownianIntegrable.ae_memLp,
    hπ_star_bi.locallyBrownianIntegrable.ae_memLp,
    hH₁_bi.locallyBrownianIntegrable.ae_memLp,
    hH₂_bi.locallyBrownianIntegrable.ae_memLp] with ω hω hw₁ω hw₂ω hm₁ hm₂ hmQ₁ hmQ₂ t
  have hdiff_H : H₁ - H₂ =
      fun s ω' ↦ (σ * π γ s ω' - c / σ) * γ s ω' - ((μ - r) / σ) * (γ s ω')⁻¹ := by
    ext s ω'
    have hpos : 0 < γ s ω' := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω').1
    simp only [Pi.sub_apply, H₁, H₂, optimalLogStrategy_apply, conjVarianceProcess_apply]
    field_simp [hσ, hpos.ne']
    ring
  rw [hw₁ω t, hw₂ω t, mul_assoc x₀, mul_assoc x₀, mul_div_mul_left _ _ hx₀.ne',
    hW.stochasticExp_apply, hW.stochasticExp_apply,
    hW.stochasticExp_apply, mul_div_mul_comm, ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add,
    ← hdiff_H]
  congr 1
  have hI_eq : hW.localItoIntegral H₁ t ω - hW.localItoIntegral H₂ t ω =
      hW.localItoIntegral (H₁ - H₂) t ω := (hω t).symm
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
  have hsm_γ : StronglyMeasurable (fun s ↦ γ s ω) :=
    ((hγ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hint_A (p : ℝ≥0 → Ω → ℝ)
      (hm : MemLp (fun s ↦ p s ω) 2 (nnvolume.restrict (Set.Ioc 0 t))) :
      IntegrableOn (fun s ↦ p s ω * ((μ - r) + c * (γ s ω) ^ 2)) (Set.Ioc 0 t) nnvolume := by
    have hint_p := hm.integrable one_le_two
    refine Integrable.mono' (hint_p.norm.const_mul (|μ - r| + |c| * M ^ 2))
      (hint_p.aestronglyMeasurable.mul (aestronglyMeasurable_const.add
        (aestronglyMeasurable_const.mul (hsm_γ.aestronglyMeasurable.pow 2))))
      (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (|μ - r| + |c| * M ^ 2)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul, abs_pow]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hγb s ω) 2) (abs_nonneg _)) _
  have hmem (q : ℝ≥0 → Ω → ℝ) (hq : MemLp (fun s ↦ q s ω) 2
        (Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (t : ℝ))))) :
      MemLp (fun s ↦ q s ω) 2 (nnvolume.restrict (Set.Ioc 0 t)) := by
    rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hq
  have hA1 := hint_A (π γ) (hmem _ (hm₁ t))
  have hA2 := hint_A (optimalLogStrategy μ r σ c γ) (hmem _ (hm₂ t))
  have hQ1 : IntegrableOn (fun s ↦ (H₁ s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
    (hmem _ (hmQ₁ t)).integrable_sq
  have hQ2 : IntegrableOn (fun s ↦ (H₂ s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
    (hmem _ (hmQ₂ t)).integrable_sq
  have hdrift_quad :
      ((∫ s in Set.Ioc 0 t, π γ s ω * ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) -
          ∫ s in Set.Ioc 0 t,
            optimalLogStrategy μ r σ c γ s ω * ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) -
        ((1 / 2) * itoQuadVar H₁ t ω - (1 / 2) * itoQuadVar H₂ t ω) =
      -(1 / 2) * itoQuadVar (H₁ - H₂) t ω := by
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
  rw [show (fun s ω' ↦ π γ s ω' * σ * γ s ω') = H₁ from rfl,
    show (fun s ω' ↦ optimalLogStrategy μ r σ c γ s ω' * σ * γ s ω') = H₂ from rfl]
  linarith

private lemma stronglyAdapted_wealth_div_optimal
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsFiniteMeasure P]
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r μ σ c x₀ : ℝ) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π) :
    ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      StronglyAdapted ℱ (fun t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω) := by
  intro γ hγ t
  have hγ' := mem_volatilityScenarioSet_iff.mp hγ
  have hπ_star := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  exact ((isStronglyPredictable_discountedWealth hW hγ' r μ σ c x₀
      ((isAdmissibleStrategy_iff.mp hπ).1 γ hγ).isStronglyPredictable).stronglyAdapted t).div
    ((isStronglyPredictable_discountedWealth hW hγ' r μ σ c x₀
      ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγ).isStronglyPredictable).stronglyAdapted t)

/-- For every admissible strategy `\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)` (without any
boundedness restriction), the wealth ratio `\bar{X}_t^{x_0, \pi} / \bar{X}_t^{x_0, \pi^*}` is a
symmetric `G`-supermartingale starting at `1`. -/
theorem discountedWealth_div_optimalLogStrategy_isSymmetricGSupermartingale
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π) :
    IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_ratio : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦
    (σ * π γ s ω - c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹
  have hSuper_exp : IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ ↦ hW.stochasticExp (H_ratio γ)) := by
    refine IsSymmetricGSupermartingaleFrom.stochasticExp hW hc _ _ fun γ hγ ↦ ?_
    have hγ' := mem_volatilityScenarioSet_iff.mp hγ
    have hπ_bi : BrownianIntegrable ℱ P (π γ) := (isAdmissibleStrategy_iff.mp hπ).1 γ hγ
    let M : ℝ := max |σMin| |σMax|
    have h1 : LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ * π γ s ω) * γ s ω) :=
      ((hπ_bi.const_mul σ).mul_of_bound hγ'.isStronglyPredictable M fun s ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_scenario_le_max hγ' s ω).locallyBrownianIntegrable
    have hinv : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω)⁻¹) := by
      change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
      exact (hγ'.isStronglyPredictable.measurable.inv).stronglyMeasurable
    have h2 : LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ (c / σ) * γ s ω + ((μ - r) / σ) * (γ s ω)⁻¹) := by
      have h2_pred : IsStronglyPredictable ℱ
          (fun s ω ↦ (c / σ) * γ s ω + ((μ - r) / σ) * (γ s ω)⁻¹) :=
        (stronglyMeasurable_const.mul hγ'.isStronglyPredictable).add
          (stronglyMeasurable_const.mul hinv)
      refine locallyBrownianIntegrable_of_bdd h2_pred
        (K := |c / σ| * M + |(μ - r) / σ| * σMin⁻¹) fun s ω ↦ ?_
      have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ'.mem_Icc s ω).1
      have hinvb : |(γ s ω)⁻¹| ≤ σMin⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr hpos)]; exact inv_anti₀ hσ0 (hγ'.mem_Icc s ω).1
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_scenario_le_max hγ' s ω) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hinvb (abs_nonneg _)
    have hEq : H_ratio γ =
        (fun s ω ↦ (σ * π γ s ω) * γ s ω) -
          fun s ω ↦ (c / σ) * γ s ω + ((μ - r) / σ) * (γ s ω)⁻¹ := by
      ext s ω; simp only [H_ratio, Pi.sub_apply]; ring
    rw [hEq]
    exact h1.sub h2
  exact hSuper_exp.congr_of_indist (stronglyAdapted_wealth_div_optimal hW hσ0 r μ σ c x₀ hπ)
    fun γ hγ ↦ (discountedWealth_div_optimalLogStrategy_indist hW hc hσ0
      (mem_volatilityScenarioSet_iff.mp hγ) r μ hσ c hx₀ hπ).symm

/-- For every scenario-wise bounded admissible strategy `\pi \in \Pi`, the wealth ratio
`\bar{X}_t^{x_0, \pi} / \bar{X}_t^{x_0, \pi^*}` is a symmetric `G`-martingale starting at `1`. -/
theorem discountedWealth_div_optimalLogStrategy_isSymmetricGMartingale
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π)
    (hπ_bdd : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∃ K : ℝ, ∀ t ω, |π γ t ω| ≤ K) :
    IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_ratio : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦
    (σ * π γ s ω - c / σ) * γ s ω - ((μ - r) / σ) * (γ s ω)⁻¹
  have hMart_exp : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ ↦ hW.stochasticExp (H_ratio γ)) := by
    refine IsSymmetricGMartingaleFrom.stochasticExp_of_bdd hW hc _ _ (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
    · have hγ' := mem_volatilityScenarioSet_iff.mp hγ
      have hinv : IsStronglyPredictable ℱ (fun s ω ↦ (γ s ω)⁻¹) := by
        change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
        exact (hγ'.isStronglyPredictable.measurable.inv).stronglyMeasurable
      exact (((stronglyMeasurable_const.mul
        ((isAdmissibleStrategy_iff.mp hπ).1 γ hγ).isStronglyPredictable).sub
        stronglyMeasurable_const).mul hγ'.isStronglyPredictable).sub
        (stronglyMeasurable_const.mul hinv)
    · obtain ⟨K₀, hKb⟩ := hπ_bdd γ hγ
      let K : ℝ := max K₀ 0
      have hK0 : 0 ≤ K := le_max_right _ _
      have hγ' := mem_volatilityScenarioSet_iff.mp hγ
      let M : ℝ := max |σMin| |σMax|
      refine ⟨(|σ| * K + |c / σ|) * M + |(μ - r) / σ| * σMin⁻¹, by positivity, fun t ω ↦ ?_⟩
      have hpos : 0 < γ t ω := lt_of_lt_of_le hσ0 (hγ'.mem_Icc t ω).1
      have hinvb : |(γ t ω)⁻¹| ≤ σMin⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr hpos)]; exact inv_anti₀ hσ0 (hγ'.mem_Icc t ω).1
      dsimp only [H_ratio]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        refine mul_le_mul ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
          (abs_scenario_le_max hγ' t ω) (abs_nonneg _) (by positivity)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hKb t ω).trans (le_max_left _ _)) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hinvb (abs_nonneg _)
  exact hMart_exp.congr_of_indist (stronglyAdapted_wealth_div_optimal hW hσ0 r μ σ c x₀ hπ)
    fun γ hγ ↦ (discountedWealth_div_optimalLogStrategy_indist hW hc hσ0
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

/-- Exact Fubini-Itô decomposition for expected log discounted terminal wealth
`\mathbb{E}_P[\ln \bar{X}_T^{x_0, \pi}]` for any `\pi \in M_{\tilde{G}}^2(\Omega_T)`. -/
theorem integral_log_discountedWealth_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ)
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hγΓ : γ ∈ Γ) (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (T : ℝ≥0) {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ P Γ T π) :
    let b : ℝ≥0 → Ω → ℝ := fun s ω ↦
      π γ s ω * (μ - r) + (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
    Integrable (Function.uncurry b) ((timeMeasure T).prod P) ∧
      ∫ ω, Real.log (discountedWealth hW r μ σ c x₀ π γ T ω) ∂P =
        Real.log x₀ + ∫ p, b p.1 p.2 ∂((timeMeasure T).prod P) := by
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦ abs_scenario_le_max hγ s ω
  let b : ℝ≥0 → Ω → ℝ := fun s ω ↦
    π γ s ω * (μ - r) + (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
  have hπ_bi : BrownianIntegrable ℱ P (π γ) := (isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ
  have hmem : MemLp (Function.uncurry (π γ)) 2 ((timeMeasure T).prod P) := by
    have h := hπ_bi.memLp T
    rwa [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h
  have hint_pi : Integrable (Function.uncurry (π γ)) ((timeMeasure T).prod P) :=
    hmem.integrable one_le_two
  have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (π γ p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
    hmem.integrable_sq
  have hsm_b : StronglyMeasurable (Function.uncurry b) :=
    (isStronglyPredictable_strategyLogDrift hγ μ r σ c hπ_bi.isStronglyPredictable).mono
      ℱ.predictable_le_prod
  have hb_int_prod : Integrable (Function.uncurry b) ((timeMeasure T).prod P) := by
    refine Integrable.mono'
      ((hint_pi.norm.const_mul (|μ - r| + |c| * M ^ 2)).add
        (hint_sq.norm.const_mul ((1 / 2) * σ ^ 2 * M ^ 2)))
      hsm_b.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hγp : (γ p.1 p.2) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (γ p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hγb p.1 p.2) 2
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
    dsimp only [b, Function.uncurry]
    have hsub : |(π γ p.1 p.2 * c - (1 / 2) * (π γ p.1 p.2) ^ 2 * σ ^ 2) * (γ p.1 p.2) ^ 2| ≤
        |π γ p.1 p.2| * |c| * M ^ 2 + (1 / 2) * σ ^ 2 * M ^ 2 * (π γ p.1 p.2) ^ 2 := by
      rw [abs_mul, abs_sq]
      refine (mul_le_mul (abs_sub (π γ p.1 p.2 * c) ((1 / 2) * (π γ p.1 p.2) ^ 2 * σ ^ 2)) hγp
        (sq_nonneg _) (by positivity)).trans ?_
      simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring_nf; rfl
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) hsub |>.trans ?_)
    ring_nf; exact le_rfl
  let D : Ω → ℝ := fun ω ↦ Real.log x₀ + ∫ s in Set.Ioc 0 T, b s ω ∂nnvolume
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ * γ s ω
  have hlog_ae :
      (fun ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) =ᵐ[P]
        fun ω ↦ D ω + hW.localItoIntegral H T ω := by
    filter_upwards [integrableOn_strategyLogDrift_parts_ae (P := P) hγ μ r σ c hπ_bi]
      with ω hparts
    have hp := hparts T
    rw [discountedWealth_apply, Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [D, H]
    have hsplit : (fun s ↦ b s ω) = fun s ↦
        π γ s ω * (μ - r) +
          (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 := rfl
    rw [hsplit, integral_add hp.1 hp.2]
    ring
  have hD_int : Integrable D P := by
    have hfub : Integrable (fun ω ↦ ∫ s, b s ω ∂(timeMeasure T)) P :=
      hb_int_prod.integral_prod_right
    rw [timeMeasure_def, ← nnvolume_def] at hfub
    exact (integrable_const (Real.log x₀)).add hfub
  have hH_bi : BrownianIntegrable ℱ P H := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * σ) := by
      simpa only [mul_comm σ] using hπ_bi.const_mul σ
    exact h1.mul_of_bound hγ.isStronglyPredictable M fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact hγb s ω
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
  refine ⟨hb_int_prod, ?_⟩
  rw [integral_congr_ae hlog_ae, integral_add hD_int hI_int, hI_zero, add_zero]
  rw [show D = fun ω ↦ Real.log x₀ + ∫ s in Set.Ioc 0 T, b s ω ∂nnvolume from rfl,
    integral_add (integrable_const _) hfub_int, integral_const, probReal_univ, one_smul, hfub_eq]

private lemma admissible_ratio_martingale_drift_zero
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) (hγΓ : γ ∈ volatilityScenarioSet ℱ σMin σMax)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π)
    (hπ_star : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π_star)
    (hRatio : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ' t ω ↦ discountedWealth hW r μ σ c x₀ π γ' t ω /
        discountedWealth hW r μ σ c x₀ π_star γ' t ω)) :
    ∀ᵐ ω ∂P, (fun s ↦ (π γ s ω - π_star γ s ω) *
      ((μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2)) =ᵐ[nnvolume] 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M₀ : ℝ := max |σMin| |σMax|
  have hπ_bi : BrownianIntegrable ℱ P (π γ) := (isAdmissibleStrategy_iff.mp hπ).1 γ hγΓ
  have hπ_star_bi : BrownianIntegrable ℱ P (π_star γ) :=
    (isAdmissibleStrategy_iff.mp hπ_star).1 γ hγΓ
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ * γ s ω
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π_star γ s ω * σ * γ s ω
  let HΔ : ℝ≥0 → Ω → ℝ := H₁ - H₂
  have hH₁_bi : BrownianIntegrable ℱ P H₁ := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * σ) := by
      simpa only [mul_comm σ] using hπ_bi.const_mul σ
    exact h1.mul_of_bound hγ.isStronglyPredictable M₀ fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_scenario_le_max hγ s ω
  have hH₂_bi : BrownianIntegrable ℱ P H₂ := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π_star γ s ω * σ) := by
      simpa only [mul_comm σ] using hπ_star_bi.const_mul σ
    exact h1.mul_of_bound hγ.isStronglyPredictable M₀ fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_scenario_le_max hγ s ω
  have hH₁_loc : LocallyBrownianIntegrable ℱ P H₁ := hH₁_bi.locallyBrownianIntegrable
  have hH₂_loc : LocallyBrownianIntegrable ℱ P H₂ := hH₂_bi.locallyBrownianIntegrable
  have hHΔ_loc : LocallyBrownianIntegrable ℱ P HΔ := hH₁_loc.sub hH₂_loc
  let b₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    π γ s ω * (μ - r) + (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
  let b₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    π_star γ s ω * (μ - r) +
      (π_star γ s ω * c - (1 / 2) * (π_star γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
  let bΔ : ℝ≥0 → Ω → ℝ := b₁ - b₂
  have hbΔ_pred : IsStronglyPredictable ℱ bΔ :=
    (isStronglyPredictable_strategyLogDrift hγ μ r σ c hπ_bi.isStronglyPredictable).sub
      (isStronglyPredictable_strategyLogDrift hγ μ r σ c hπ_star_bi.isStronglyPredictable)
  have hp₁ := integrableOn_strategyLogDrift_parts_ae (P := P) hγ μ r σ c hπ_bi
  have hp₂ := integrableOn_strategyLogDrift_parts_ae (P := P) hγ μ r σ c hπ_star_bi
  have hbΔ_int_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ bΔ s ω) (Set.Ioc 0 t) nnvolume := by
    filter_upwards [hp₁, hp₂] with ω h1ω h2ω t
    exact ((h1ω t).1.add (h1ω t).2).sub ((h2ω t).1.add (h2ω t).2)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦
    hW.localItoIntegral HΔ t ω + ∫ s in Set.Ioc 0 t, bΔ s ω ∂nnvolume
  let E : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (Y t ω)
  have hE_indist :
      (fun t ω ↦ discountedWealth hW r μ σ c x₀ π γ t ω /
        discountedWealth hW r μ σ c x₀ π_star γ t ω) ≡ᵐ[P] E := by
    filter_upwards [hW.localItoIntegral_sub_indist hc hH₁_loc hH₂_loc, hp₁, hp₂]
      with ω hω hp1ω hp2ω t
    rw [discountedWealth_apply, discountedWealth_apply, mul_div_mul_left _ _ hx₀.ne',
      ← Real.exp_sub]
    dsimp only [E, Y]
    congr 1
    have hp1 := hp1ω t; have hp2 := hp2ω t
    have hi1 : ∫ s in Set.Ioc 0 t, b₁ s ω ∂nnvolume =
        (∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
          ∫ s in Set.Ioc 0 t, (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
            ∂nnvolume := integral_add hp1.1 hp1.2
    have hi2 : ∫ s in Set.Ioc 0 t, b₂ s ω ∂nnvolume =
        (∫ s in Set.Ioc 0 t, π_star γ s ω * (μ - r) ∂nnvolume) +
          ∫ s in Set.Ioc 0 t,
            (π_star γ s ω * c - (1 / 2) * (π_star γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume :=
      integral_add hp2.1 hp2.2
    have hI_sub : hW.localItoIntegral H₁ t ω - hW.localItoIntegral H₂ t ω =
        hW.localItoIntegral HΔ t ω := (hω t).symm
    have hsub_b : (∫ s in Set.Ioc 0 t, b₁ s ω ∂nnvolume) - ∫ s in Set.Ioc 0 t, b₂ s ω ∂nnvolume =
        ∫ s in Set.Ioc 0 t, bΔ s ω ∂nnvolume :=
      (integral_sub (hp1.1.add hp1.2) (hp2.1.add hp2.2)).symm
    linarith
  have hY_pred : IsStronglyPredictable ℱ Y :=
    (hW.isStronglyPredictable_localItoIntegral HΔ).add (isStronglyPredictable_integral_Ioc hbΔ_pred)
  have hE_pred : IsStronglyPredictable ℱ E := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Real.continuous_exp.stronglyMeasurable.comp_measurable hY_pred.measurable
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := by
    filter_upwards [hW.ae_continuous_localItoIntegral hc hHΔ_loc, hbΔ_int_ae] with ω hcI hbω
    exact hcI.add (continuous_integral_Ioc_of_forall_integrable fun T' ↦ hbω T')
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
      hHΔ_loc (hbΔ_int_ae.mono fun ω hω ↦ by
        simpa only [IntegrableOn, hIic (N : ℝ≥0)] using hω (N : ℝ≥0))
      ((hW.localItoIntegral_zero_time_ae_eq hc hHΔ_loc).mono fun ω h0 t _ ↦ by
        dsimp only [Y]; rw [h0, hIic t]; simp)
  have hE_ito : (fun t ω ↦ E t ω - 1) ≡ᵐ[P]
      fun t ω ↦ hW.localItoIntegral (fun s ω' ↦ E s ω' * HΔ s ω') t ω +
        ∫ s in Set.Ioc 0 t, E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2) ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr hito, hE0] with ω hN h0ω t
    obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
    have hN_eq := hN N t (NNReal.coe_le_coe.mp hle)
    have hd1 : (fun s ω' ↦ deriv Real.exp (Y s ω') * HΔ s ω') =
        fun s ω' ↦ E s ω' * HΔ s ω' := by ext s ω'; rw [Real.deriv_exp]
    have hd2 : (∫ s in Set.Iic t, (deriv Real.exp (Y s ω) * bΔ s ω +
          (1 / 2) * deriv (deriv Real.exp) (Y s ω) * (HΔ s ω) ^ 2) ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2) ∂nnvolume := by
      simp only [hIic t]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [Real.deriv_exp, Real.deriv_exp]; dsimp only [E]; ring
    rw [hd1, hd2] at hN_eq
    change E t ω - 1 = _; linarith [show E 0 ω = 1 from h0ω]
  have hEH_loc : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ E s ω' * HΔ s ω') :=
    hHΔ_loc.mul_continuous_predictable hE_pred hE_cont
  have hD_pred : IsStronglyPredictable ℱ (fun s ω ↦ E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2)) :=
    hE_pred.mul (hbΔ_pred.add (stronglyMeasurable_const.mul
      ((hH₁_bi.isStronglyPredictable.sub hH₂_bi.isStronglyPredictable).pow 2)))
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T' : ℝ≥0,
      IntegrableOn (fun s ↦ E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2))
        (Set.Ioc 0 T') nnvolume := by
    filter_upwards [hE_cont, hbΔ_int_ae, hHΔ_loc.ae_memLp] with ω hcE hbω hmΔ T'
    obtain ⟨CE, hCE⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := T')).bddAbove_image hcE.abs.continuousOn
    have hmem_HΔ : MemLp (fun s ↦ HΔ s ω) 2 (nnvolume.restrict (Set.Ioc 0 T')) := by
      have h := hmΔ T'; rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at h
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T')) := ⟨by simp⟩
    have hsum_int : IntegrableOn (fun s ↦ bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2)
        (Set.Ioc 0 T') nnvolume := (hbω T').add (hmem_HΔ.integrable_sq.const_mul (1 / 2))
    have hsm : StronglyMeasurable (fun s ↦ E s ω * (bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2)) :=
      ((hD_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    refine Integrable.mono' (hsum_int.norm.const_mul CE) hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hEs : |E s ω| ≤ CE := hCE ⟨s, Ioc_subset_Icc_self hs, rfl⟩
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hEs (abs_nonneg _)
  have hAB := (indist_of_locally_martingale_add_eq
    (Locally.of_prop ((hE_mart.sub (martingale_const ℱ P 1))))
    (hW.locally_martingale_localItoIntegral hc hEH_loc)
    (hE_cont.mono fun _ hcE ↦ hcE.sub continuous_const)
    (hW.ae_continuous_localItoIntegral hc hEH_loc)
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (.of_forall fun _ ↦ ⟨continuous_const, monotoneOn_const.locallyBoundedVariationOn⟩)
    (hdrift_int.mono fun _ hω ↦ continuous_and_locallyBV_integral_Ioc hω)
    (hE_ito.mono fun ω h t ↦ by
      change (E t ω - 1) + (0 : ℝ) = _; rw [add_zero]; exact h t)).1
  filter_upwards [hAB, hdrift_int] with ω h0B hω_int
  refine (ae_eq_zero_nnvolume_of_setIntegral_Ioc_eq_zero hω_int fun t ↦ (h0B t).symm).mono
    fun s hs ↦ ?_
  have hsum0 : bΔ s ω + (1 / 2) * (HΔ s ω) ^ 2 = 0 :=
    (mul_eq_zero.mp hs).resolve_left (Real.exp_ne_zero _)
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
    {σMin σMax : ℝ} (r μ σ c : ℝ) {x₀ : ℝ} {T : ℝ≥0}
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π_star)
    (hZeroMart : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ discountedWealth hW r μ σ c x₀ (fun _ _ _ ↦ 0) γ t ω /
        discountedWealth hW r μ σ c x₀ π_star γ t ω)) :
    IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1
      (fun γ t ω ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ t ω) := by
  refine hZeroMart.congr_of_indist (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
  · intro t
    exact stronglyMeasurable_const.div
      ((isStronglyPredictable_discountedWealth hW (mem_volatilityScenarioSet_iff.mp hγ)
        r μ σ c x₀
        ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγ).isStronglyPredictable).stronglyAdapted t)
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

/-- **Lemma 4.1 (general necessary condition)**: if any admissible strategy
`\pi^* \in \Pi` satisfies the martingale ratio condition (eq. (4.1)) for all bounded
admissible strategies `\pi \in \Pi`, then the triplet `(\bar{X}^{x_0, \pi^*}, \pi^*, Z^*)` with
`Z_t^* = x_0 / \bar{X}_t^{x_0, \pi^*}` solves the coupled linear `G`-FBSDE system (eq. (4.3)),
`Z^*` coincides with `girsanovStatePriceProcess`, and `\pi^*` equals `optimalLogStrategy`
`(P \otimes dt)`-almost everywhere on `[0, T]`. -/
theorem log_utility_gfbsde_of_symmetricGMartingale_ratio
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax)
    (r μ : ℝ) {σ : ℝ} (hσ_ne : σ ≠ 0) (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π_star)
    (hCond : ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∃ K : ℝ, ∀ t ω, |π γ t ω| ≤ K) →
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
  let Z_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ :=
    fun γ t ω ↦ x₀ / discountedWealth hW r μ σ c x₀ π_star γ t ω
  have h0_bdd : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      ∃ K : ℝ, ∀ (t : ℝ≥0) (_ : Ω), |(0 : ℝ)| ≤ K := fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩
  have h1_bdd : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      ∃ K : ℝ, ∀ (t : ℝ≥0) (_ : Ω), |(1 : ℝ)| ≤ K := fun _ _ ↦ ⟨1, fun _ _ ↦ by simp⟩
  have hZ_mart : IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1 Z_star :=
    zStar_isSymmetricGMartingaleFrom hW hc r μ σ c hπ_star
      (hCond _ (isAdmissibleStrategy_const ℱ P _ T 0) h0_bdd)
  have hlow_eq := (extendedLowerExp_inv_wealth_eq hW hσ r μ σ c hx₀ T π_star hZ_mart).2
  have hpi_ae : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∀ᵐ ω ∂P,
      (fun s ↦ π_star γ s ω) =ᵐ[nnvolume] fun s ↦ optimalLogStrategy μ r σ c γ s ω := by
    intro γ hγΓ
    have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
    have h0 := admissible_ratio_martingale_drift_zero hW hc hγ hγΓ r μ σ c hx₀
      (isAdmissibleStrategy_const ℱ P _ T 0) hπ_star
      (hCond _ (isAdmissibleStrategy_const ℱ P _ T 0) h0_bdd)
    have h1 := admissible_ratio_martingale_drift_zero hW hc hγ hγΓ r μ σ c hx₀
      (isAdmissibleStrategy_const ℱ P _ T 1) hπ_star
      (hCond _ (isAdmissibleStrategy_const ℱ P _ T 1) h1_bdd)
    filter_upwards [h0, h1] with ω h0ω h1ω
    filter_upwards [h0ω, h1ω] with s hs0 hs1
    simp only [Pi.zero_apply] at hs0 hs1
    have hD : (μ - r) + c * (γ s ω) ^ 2 - π_star γ s ω * σ ^ 2 * (γ s ω) ^ 2 = 0 := by linarith
    have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.mem_Icc s ω).1
    simp only [optimalLogStrategy_apply, conjVarianceProcess_apply]
    field_simp [hσ_ne, hpos.ne']; linarith [hD]
  have hZ_eq_girsanov : ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      Z_star γ ≡ᵐ[P] girsanovStatePriceProcess hW r μ σ c γ := by
    intro γ hγΓ
    have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
    let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ π_star γ s ω * σ * γ s ω
    let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ optimalLogStrategy μ r σ c γ s ω * σ * γ s ω
    have hH₁_loc : LocallyBrownianIntegrable ℱ P H₁ := by
      have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π_star γ s ω * σ) := by
        simpa only [mul_comm σ] using ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγΓ).const_mul σ
      exact (h1.mul_of_bound hγ.isStronglyPredictable (max |σMin| |σMax|) fun s ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_scenario_le_max hγ s ω).locallyBrownianIntegrable
    have hH₂_pred : IsStronglyPredictable ℱ H₂ := by
      have hπ_opt := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
        hσ0 μ r σ c T
      exact (((isAdmissibleStrategy_iff.mp hπ_opt).1 γ
        hγΓ).isStronglyPredictable.mul_const σ).mul hγ.isStronglyPredictable
    have hI_congr : hW.localItoIntegral H₁ ≡ᵐ[P] hW.localItoIntegral H₂ :=
      hW.localItoIntegral_congr_indist hc hH₁_loc hH₂_pred fun _ ↦ by
        filter_upwards [hpi_ae γ hγΓ] with ω hω
        exact (ae_restrict_of_ae hω).mono fun s hs ↦ by
          dsimp only [H₁, H₂]; dsimp only at hs; rw [hs]
    have h0_ratio := discountedWealth_div_optimalLogStrategy_indist hW hc hσ0 hγ r μ hσ_ne c hx₀
      (isAdmissibleStrategy_const ℱ P _ T 0)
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
    dsimp only [Z_star]
    rw [hw_eq]
    nth_rw 1 [← h0ω t]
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
        (isStronglyPredictable_discountedWealth hW hγ r μ σ c x₀
          ((isAdmissibleStrategy_iff.mp hπ_star).1 γ hγΓ).isStronglyPredictable)).mul hG_pred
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

/-- **State-price conditional expectation identity** (eq. (4.2) of `arXiv:2206.05991v1`):
under the martingale ratio condition (eq. (4.1)) for bounded admissible strategies, for
`t \le T`, `Z_t^* = x_0 / \bar{X}_t^{x_0, \pi^*} = \mathcal{E}_t[1 / \bar{X}_T^{x_0, \pi^*}] /
\mathcal{E}[1 / \bar{X}_T^{x_0, \pi^*}]` `P`-almost surely. -/
theorem statePrice_eq_condExp_div_lowerExp
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ : σMin ≤ σMax)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {t T : ℝ≥0} (ht : t ≤ T)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π_star)
    (hCond : ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      (∀ γ ∈ volatilityScenarioSet ℱ σMin σMax, ∃ K : ℝ, ∀ t' ω, |π γ t' ω| ≤ K) →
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
    (hCond _ (isAdmissibleStrategy_const ℱ P _ T 0) fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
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

/-- **Lemma 4.1**: the optimal log-utility strategy
`\pi_t^* = \frac{(\mu - r)\rho_t + c}{\sigma^2}` together with `Z_t^*` solves the coupled
linear `G`-FBSDE system (eq. (4.3)). -/
theorem log_utility_gfbsde_of_optimalLogStrategy (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r μ : ℝ) {σ : ℝ} (hσ_ne : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    SolvesLogUtilityGFBSDE hW (volatilityScenarioSet ℱ σMin σMax) r μ σ c x₀ T
      (optimalLogStrategy μ r σ c) (girsanovStatePriceProcess hW r μ σ c) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hπ_opt := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  have hzero_mart := discountedWealth_div_optimalLogStrategy_isSymmetricGMartingale
    (σMax := σMax) hW hc hσ0 r μ hσ_ne c hx₀
    (isAdmissibleStrategy_const ℱ P (volatilityScenarioSet ℱ σMin σMax) T 0)
    fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩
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
    (isAdmissibleStrategy_const ℱ P (volatilityScenarioSet ℱ σMin σMax) T 0)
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

/-- **Theorem 4.2**: for log-utility `U(x) = \ln x`, the explicit strategy
`\pi_t^* = \frac{(\mu - r)\rho_t + c}{\sigma^2}` maximizes `\mathcal{E}[\ln(\bar{X}_T^{x_0,
\pi})]` over all admissible strategies `\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)`. -/
theorem optimalLogStrategy_is_optimal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) (hσ : σMin ≤ σMax) (r μ : ℝ) {σ : ℝ} (hσ_ne : σ ≠ 0)
    (c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) :
    ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log
            (discountedWealth hW r μ σ c x₀ (optimalLogStrategy μ r σ c) γ T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro π hπ
  have hπ_opt := isAdmissibleStrategy_optimalLogStrategy (ℱ := ℱ) (P := P) (σMax := σMax)
    hσ0 μ r σ c T
  refine extendedLowerExp_le_of_integral_le (nonempty_volatilityScenarioSet ℱ hσ)
    (isScenarioIntegrableBdd_log_discountedWealth_of_volatilityScenarioSet hW hc r μ σ c hx₀ hπ)
    fun γ hγΓ ↦ ?_
  have hγ := mem_volatilityScenarioSet_iff.mp hγΓ
  obtain ⟨hint₁, heq₁⟩ := integral_log_discountedWealth_eq hW hc hγ hγΓ r μ σ c hx₀ T hπ
  obtain ⟨hint₂, heq₂⟩ := integral_log_discountedWealth_eq hW hc hγ hγΓ r μ σ c hx₀ T hπ_opt
  rw [heq₁, heq₂]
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

end OptimalLogStrategy

end Papers.arxiv_2206_05991
