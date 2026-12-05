module

public import Papers.arxiv_2211_12685.EntropyLearning

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, Yusen He, Yaohua Wang, "Mutual Information Learned Regressor: an
   Information-theoretic Viewpoint of Training Regression Systems", arXiv:2211.12685 (v1),
   https://arxiv.org/abs/2211.12685. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Mutual Information Learning Loss and MILR Training/Inference Pipeline

Formalization of Section 3 (`\section{Mutual Information Learning Loss for Regression}`) and
Section 6 (`\section{Training and Inference Pipeline of Mutual Information Learned Regressor}`,
Figures 1 and 2) of Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, Wei Shao, Yusen He, and
Yaohua Wang, *Mutual Information Learned Regressor: an Information-theoretic Viewpoint of Training
Regression Systems* (`arXiv:2211.12685v1`), building on
`Papers/arxiv_2211_12685/EntropyLearning.lean` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12685.mutualInfoDensity`,
  `Papers.arxiv_2211_12685.mutualInfoDensity_eq_diffEntropy_sub_condDiffEntropy`:
  mutual information `I(X; Y)` of joint and marginal densities and its decomposition `h(Y) - h(Y|X)`
  (`\label{Eq:DifferentialEntropies}`).
- `Papers.arxiv_2211_12685.parametricDistributionalMI`,
  `Papers.arxiv_2211_12685.regularizedParametricLossTwoNet`,
  `Papers.arxiv_2211_12685.popWeightSharedMarginalDensity`,
  `Papers.arxiv_2211_12685.regularizedParametricLossShared`:
  parametric variational bounds (`\label{Eq:ParametricForm}`), parametric distributional MI
  (`\label{Defn:MIParametricDistributional}`), and two-network / single-network regularized
  distributional objectives (`\label{Defn:MIasRegularization_ParametricDistributionalTwo}`,
  `\label{Defn:MIasRegularization_ParametricDistributionalSingle}`).
- `Papers.arxiv_2211_12685.empiricalCondCrossEntropy`,
  `Papers.arxiv_2211_12685.empiricalCondDiffEntropyEst`,
  `Papers.arxiv_2211_12685.empiricalMarginalDiffEntropyEst`,
  `Papers.arxiv_2211_12685.weightSharedMarginalDensity`,
  `Papers.arxiv_2211_12685.integral_weightSharedMarginalDensity_eq_one`,
  `Papers.arxiv_2211_12685.empiricalSharedMarginalCrossEntropy`,
  `Papers.arxiv_2211_12685.empiricalSharedMarginalDiffEntropyEst`,
  `Papers.arxiv_2211_12685.empiricalMILoss`,
  `Papers.arxiv_2211_12685.empiricalRegularizedMILoss`,
  `Papers.arxiv_2211_12685.empiricalRegularizedMILObj_gaussian_eq`:
  empirical MILR objectives (`\label{Eq:LrndCdtnDfrtEtrp}`, `\label{Eq:LrndMrgnlLblDstrbt}`,
  `\label{Eq:LrndLblDfrtlEtrp}`, `\label{Eq:MutuInfoEmprcFrm}`,
  `\label{Eq:MutuInfoEmprcFrm_rglrzd}`, `\label{Eq:milLoss_MIForm}`,
  `\label{Eq:milLoss_MIForm_WoParamShr}`) and exact affine equivalence with empirical MSE plus
  marginal cross-entropy under unit-variance Gaussian conditionals.
- `Papers.arxiv_2211_12685.gaussianHeteroDensity`,
  `Papers.arxiv_2211_12685.neg_log_gaussianHeteroDensity`,
  `Papers.arxiv_2211_12685.integral_gaussianHeteroDensity`,
  `Papers.arxiv_2211_12685.integral_weightSharedMarginalDensity_gaussianHetero_eq_one`,
  `Papers.arxiv_2211_12685.isMaxOn_gaussianHeteroDensity_iff`:
  heteroscedastic Gaussian reparameterization (`\label{Fig:MILR_Training}`) and modal maximum
  likelihood prediction `\hat{y}_i = \mu_i` (`\label{Fig:MILR_Inference}`).

## Source correspondence

- `\label{Eq:DifferentialEntropies}`: `mutualInfoDensity`, `mutualInfoDensity_eq_klDiv`,
  `mutualInfoDensity_nonneg`, `mutualInfoDensity_eq_zero_iff`,
  `mutualInfoDensity_eq_diffEntropy_sub_condDiffEntropy`.
- `\label{Eq:ParametricForm}`, `\label{Defn:MIParametricDistributional}`:
  `diffEntropy_le_iInf_parametricCrossDiffEntropy`,
  `condDiffEntropy_le_iInf_parametricCondCrossDiffEntropy`, `parametricDistributionalMI`,
  `parametricDistributionalMI_eq_mutualInfoDensity_of_realizable`.
- `\label{Defn:MIasRegularization_ParametricDistributionalTwo}`,
  `\label{Defn:MIasRegularization_ParametricDistributionalSingle}`:
  `regularizedParametricLossTwoNet`, `regularizedParametricLossTwoNet_eq_add`,
  `popWeightSharedMarginalDensity`, `integral_popWeightSharedMarginalDensity_eq_one`,
  `regularizedParametricLossShared`.
- `\label{Eq:LrndCdtnDfrtEtrp}`, `\label{Eq:LrndMrgnlLblDstrbt}`, `\label{Eq:LrndLblDfrtlEtrp}`,
  `\label{Eq:MutuInfoEmprcFrm}`, `\label{Eq:MutuInfoEmprcFrm_rglrzd}`, `\label{Eq:milLoss_MIForm}`,
  `\label{Eq:milLoss_MIForm_WoParamShr}`: `empiricalCondCrossEntropy`,
  `empiricalCondDiffEntropyEst`, `empiricalMarginalCrossEntropy`,
  `empiricalMarginalDiffEntropyEst`, `weightSharedMarginalDensity`,
  `integral_weightSharedMarginalDensity_eq_one`, `empiricalSharedMarginalCrossEntropy`,
  `empiricalSharedMarginalDiffEntropyEst`, `empiricalSharedMarginalCrossEntropy_eq_neg_avg_log`,
  `empiricalMILoss`, `empiricalMILoss_eq_sub`, `empiricalMILossTwoNet`,
  `empiricalMILossTwoNet_eq_sub`, `empiricalRegularizedMILObj`, `empiricalRegularizedMILoss`,
  `empiricalCondCrossEntropy_gaussian_eq`, `empiricalRegularizedMILObj_gaussian_eq`,
  `empiricalRegularizedMILObj_gaussian_le_iff`.
- `\label{Fig:MILR_Training}`, `\label{Fig:MILR_Inference}`: `gaussianHeteroDensity`,
  `gaussianHeteroDensity_one_eq`, `gaussianHeteroDensity_pos`, `neg_log_gaussianHeteroDensity`,
  `empiricalCondCrossEntropy_gaussianHetero_eq`, `integral_gaussianHeteroDensity`,
  `integral_weightSharedMarginalDensity_gaussianHetero_eq_one`,
  `gaussianHeteroDensity_le_at_mean`, `isMaxOn_gaussianHeteroDensity_iff`,
  `milrModalPrediction`, `milrModalPrediction_isMaxOn`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2211_12685

/-! ### 1. Mutual Information of Densities (`\label{Eq:DifferentialEntropies}`) -/

section MutualInformation

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Mutual information `I(X; Y) = ∫ p_{X,Y}(x,y) log(p_{X,Y}(x,y) / (p_X(x) p_Y(y))) d(μ_X × μ_Y)`
of joint density `p_{X,Y}` and marginal densities `p_X, p_Y`. -/
def mutualInfoDensity (μX : Measure α) (μY : Measure β)
    (pX : α → ℝ) (pY : β → ℝ) (pXY : α × β → ℝ) : ℝ :=
  ∫ z, pXY z * Real.log (pXY z / (pX z.1 * pY z.2)) ∂(μX.prod μY)

lemma mutualInfoDensity_def (μX : Measure α) (μY : Measure β)
    (pX : α → ℝ) (pY : β → ℝ) (pXY : α × β → ℝ) :
    mutualInfoDensity μX μY pX pY pXY =
      ∫ z, pXY z * Real.log (pXY z / (pX z.1 * pY z.2)) ∂(μX.prod μY) := by
  unfold mutualInfoDensity; rfl

/-- Mutual information equals the Kullback–Leibler divergence `D_{KL}(p_{X,Y} ‖ p_X ⊗ p_Y)`. -/
theorem mutualInfoDensity_eq_klDiv (μX : Measure α) (μY : Measure β)
    (pX : α → ℝ) (pY : β → ℝ) (pXY : α × β → ℝ) :
    mutualInfoDensity μX μY pX pY pXY =
      klDivDensity (μX.prod μY) pXY (fun z ↦ pX z.1 * pY z.2) := by
  rw [mutualInfoDensity_def, klDivDensity_def]

/-- Nonnegativity `0 ≤ I(X; Y)` of mutual information for normalized densities. -/
theorem mutualInfoDensity_nonneg {μX : Measure α} {μY : Measure β}
    {pX : α → ℝ} {pY : β → ℝ} {pXY : α × β → ℝ}
    (hpXY_nonneg : ∀ᵐ z ∂(μX.prod μY), 0 ≤ pXY z)
    (hprod_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pX z.1 * pY z.2)
    (hpXY_int : Integrable pXY (μX.prod μY))
    (hprod_int : Integrable (fun z : α × β ↦ pX z.1 * pY z.2) (μX.prod μY))
    (hpXY_one : ∫ z, pXY z ∂(μX.prod μY) = 1)
    (hprod_one : ∫ z : α × β, pX z.1 * pY z.2 ∂(μX.prod μY) = 1)
    (hmi_int : Integrable (fun z ↦ pXY z * Real.log (pXY z / (pX z.1 * pY z.2))) (μX.prod μY)) :
    0 ≤ mutualInfoDensity μX μY pX pY pXY := by
  rw [mutualInfoDensity_eq_klDiv]
  exact klDivDensity_nonneg hpXY_nonneg hprod_pos hpXY_int hprod_int hpXY_one hprod_one hmi_int

/-- Equality `I(X; Y) = 0` holds iff `p_{X,Y}(x,y) = p_X(x) p_Y(y)` almost everywhere. -/
theorem mutualInfoDensity_eq_zero_iff {μX : Measure α} {μY : Measure β}
    {pX : α → ℝ} {pY : β → ℝ} {pXY : α × β → ℝ}
    (hpXY_nonneg : ∀ᵐ z ∂(μX.prod μY), 0 ≤ pXY z)
    (hprod_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pX z.1 * pY z.2)
    (hpXY_int : Integrable pXY (μX.prod μY))
    (hprod_int : Integrable (fun z : α × β ↦ pX z.1 * pY z.2) (μX.prod μY))
    (hpXY_one : ∫ z, pXY z ∂(μX.prod μY) = 1)
    (hprod_one : ∫ z : α × β, pX z.1 * pY z.2 ∂(μX.prod μY) = 1)
    (hmi_int : Integrable (fun z ↦ pXY z * Real.log (pXY z / (pX z.1 * pY z.2))) (μX.prod μY)) :
    mutualInfoDensity μX μY pX pY pXY = 0 ↔
      ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pY z.2 := by
  rw [mutualInfoDensity_eq_klDiv]
  exact klDivDensity_eq_zero_iff hpXY_nonneg hprod_pos hpXY_int hprod_int hpXY_one hprod_one hmi_int

/-- Fundamental identity `I(X; Y) = h(Y) - h(Y | X)` (`\label{Eq:DifferentialEntropies}`) when
`p_{X,Y}(x,y) = p_X(x) p_{Y|X}(y|x)` and `p_Y(y) = ∫ p_{X,Y}(x,y) dμ_X(x)`. -/
theorem mutualInfoDensity_eq_diffEntropy_sub_condDiffEntropy
    {μX : Measure α} {μY : Measure β} [SFinite μX] [SFinite μY]
    {pX : α → ℝ} {pY : β → ℝ} {pXY : α × β → ℝ} {pYGivenX : α → β → ℝ}
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_pos : ∀ᵐ x ∂μX, 0 < pX x)
    (hpY_pos : ∀ᵐ y ∂μY, 0 < pY y)
    (hpYGivenX_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hpY_marg : ∀ᵐ y ∂μY, ∫ x, pXY (x, y) ∂μX = pY y)
    (h_marg_int : Integrable (fun z : α × β ↦ pXY z * Real.log (pY z.2)) (μX.prod μY))
    (h_cond_int : Integrable (fun z : α × β ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2))
      (μX.prod μY)) :
    mutualInfoDensity μX μY pX pY pXY =
      diffEntropyDensity μY pY - condDiffEntropyDensity μX μY pXY pYGivenX := by
  have hpX_prod : ∀ᵐ z ∂(μX.prod μY), 0 < pX z.1 :=
    (Measure.quasiMeasurePreserving_fst).ae hpX_pos
  have hpY_prod : ∀ᵐ z ∂(μX.prod μY), 0 < pY z.2 :=
    (Measure.quasiMeasurePreserving_snd).ae hpY_pos
  have hae_split :
      (fun z : α × β ↦ pXY z * Real.log (pXY z / (pX z.1 * pY z.2))) =ᵐ[μX.prod μY]
        fun z ↦ -(pXY z * Real.log (pY z.2)) - pXY z * Real.log (1 / pYGivenX z.1 z.2) := by
    filter_upwards [hfac, hpX_prod, hpY_prod, hpYGivenX_pos] with z hfz hx hy hp
    rw [hfz, mul_div_mul_left _ _ hx.ne', Real.log_div hp.ne' hy.ne', one_div, Real.log_inv]
    ring
  have h_prod_marg :
      ∫ z : α × β, pXY z * Real.log (pY z.2) ∂(μX.prod μY) =
        ∫ y, pY y * Real.log (pY y) ∂μY := by
    rw [integral_prod_symm _ h_marg_int]
    refine integral_congr_ae ?_
    filter_upwards [hpY_marg] with y hy
    rw [integral_mul_const, hy]
  have h_marg_neg : Integrable (fun z : α × β ↦ -(pXY z * Real.log (pY z.2))) (μX.prod μY) :=
    h_marg_int.neg
  rw [mutualInfoDensity_def, diffEntropyDensity_def, condDiffEntropyDensity_def,
    integral_congr_ae hae_split, integral_sub h_marg_neg h_cond_int,
    integral_neg, h_prod_marg]

end MutualInformation

/-! ### 2. Parametric Variational Bounds and Distributional MILR Objectives -/

section ParametricDistributional

variable {α β ParamY ParamYX : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Parametric cross-entropy upper bound
`h(Y) ≤ \inf_{\theta_Y \in \Gamma} H(p_Y, q_Y(\cdot;\theta_Y))`
(`\label{Eq:ParametricForm}`, first inequality). -/
theorem diffEntropy_le_iInf_parametricCrossDiffEntropy
    {μY : Measure β} {pY : β → ℝ} {Γ : Set ParamY} {qY : ParamY → β → ℝ}
    (hΓ : Γ.Nonempty)
    (hpY_pos : ∀ᵐ y ∂μY, 0 < pY y) (hpY_int : Integrable pY μY) (hpY_one : ∫ y, pY y ∂μY = 1)
    (hh_int : Integrable (fun y ↦ pY y * Real.log (pY y)) μY)
    (hΓ_valid : ∀ θ ∈ Γ, (∀ᵐ y ∂μY, 0 < qY θ y) ∧ Integrable (qY θ) μY ∧
      (∫ y, qY θ y ∂μY = 1) ∧ Integrable (fun y ↦ pY y * Real.log (pY y / qY θ y)) μY) :
    diffEntropyDensity μY pY ≤ ⨅ θ : Γ, crossDiffEntropyDensity μY pY (qY θ) := by
  have : Nonempty Γ := hΓ.to_subtype
  refine le_ciInf fun ⟨θ, hθ⟩ ↦ ?_
  obtain ⟨hq_pos, hq_int, hq_one, hkl_int⟩ := hΓ_valid θ hθ
  exact diffEntropy_le_crossDiffEntropy hpY_pos hq_pos hpY_int hq_int hpY_one hq_one hh_int hkl_int

/-- Parametric conditional cross-entropy upper bound
`h(Y | X) ≤ \inf_{\theta_{Y|X} \in \Theta} H(p_{Y|X}, q_{Y|X}(\cdot|\cdot;\theta_{Y|X}))`
(`\label{Eq:ParametricForm}`, second inequality). -/
theorem condDiffEntropy_le_iInf_parametricCondCrossDiffEntropy
    {μX : Measure α} {μY : Measure β} [SFinite μX] [SFinite μY]
    {pX : α → ℝ} {pXY : α × β → ℝ} {pYGivenX : α → β → ℝ}
    {Θ : Set ParamYX} {qYGivenX : ParamYX → α → β → ℝ}
    (hΘ : Θ.Nonempty)
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_nonneg : ∀ᵐ x ∂μX, 0 ≤ pX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hh_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hΘ_valid : ∀ θ ∈ Θ, (∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX θ z.1 z.2) ∧
      Integrable (fun z : α × β ↦ pX z.1 * qYGivenX θ z.1 z.2) (μX.prod μY) ∧
      (∀ x, ∫ y, qYGivenX θ x y ∂μY = 1) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX θ z.1 z.2))
        (μX.prod μY)) :
    condDiffEntropyDensity μX μY pXY pYGivenX ≤
      ⨅ θ : Θ, condCrossDiffEntropyDensity μX μY pXY (qYGivenX θ) := by
  have : Nonempty Θ := hΘ.to_subtype
  refine le_ciInf fun ⟨θ, hθ⟩ ↦ ?_
  obtain ⟨hq_pos, hq_int, hq_cond_one, hkl_int⟩ := hΘ_valid θ hθ
  exact condDiffEntropy_le_condCrossDiffEntropy hfac hpX_nonneg hp_pos hq_pos
    hp_int hq_int hp_cond_one hq_cond_one hh_int hkl_int

/-- Parametric distributional mutual information `I_{\Theta, \Gamma}`
(`\label{Defn:MIParametricDistributional}`). -/
def parametricDistributionalMI (μX : Measure α) (μY : Measure β)
    (pY : β → ℝ) (pXY : α × β → ℝ)
    (Γ : Set ParamY) (Θ : Set ParamYX)
    (qY : ParamY → β → ℝ) (qYGivenX : ParamYX → α → β → ℝ) : ℝ :=
  (⨅ θY : Γ, crossDiffEntropyDensity μY pY (qY θY)) -
    (⨅ θYX : Θ, condCrossDiffEntropyDensity μX μY pXY (qYGivenX θYX))

lemma parametricDistributionalMI_def (μX : Measure α) (μY : Measure β)
    (pY : β → ℝ) (pXY : α × β → ℝ)
    (Γ : Set ParamY) (Θ : Set ParamYX)
    (qY : ParamY → β → ℝ) (qYGivenX : ParamYX → α → β → ℝ) :
    parametricDistributionalMI μX μY pY pXY Γ Θ qY qYGivenX =
      (⨅ θY : Γ, crossDiffEntropyDensity μY pY (qY θY)) -
        (⨅ θYX : Θ, condCrossDiffEntropyDensity μX μY pXY (qYGivenX θYX)) := by
  unfold parametricDistributionalMI; rfl

/-- When the parametric families realize `p_Y` and `p_{Y|X}` almost everywhere,
`I_{\Theta, \Gamma}` equals the ground-truth mutual information `I(X; Y)`. -/
theorem parametricDistributionalMI_eq_mutualInfoDensity_of_realizable
    {μX : Measure α} {μY : Measure β} [SFinite μX] [SFinite μY]
    {pX : α → ℝ} {pY : β → ℝ} {pXY : α × β → ℝ} {pYGivenX : α → β → ℝ}
    {Γ : Set ParamY} {Θ : Set ParamYX}
    {qY : ParamY → β → ℝ} {qYGivenX : ParamYX → α → β → ℝ}
    (hΓ : Γ.Nonempty) (hΘ : Θ.Nonempty)
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_pos : ∀ᵐ x ∂μX, 0 < pX x)
    (hpY_pos : ∀ᵐ y ∂μY, 0 < pY y) (hpY_int : Integrable pY μY) (hpY_one : ∫ y, pY y ∂μY = 1)
    (hpYGivenX_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hpY_marg : ∀ᵐ y ∂μY, ∫ x, pXY (x, y) ∂μX = pY y)
    (hp_prod_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hhY_int : Integrable (fun y ↦ pY y * Real.log (pY y)) μY)
    (h_marg_int : Integrable (fun z : α × β ↦ pXY z * Real.log (pY z.2)) (μX.prod μY))
    (hhYX_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hΓ_valid : ∀ θ ∈ Γ, (∀ᵐ y ∂μY, 0 < qY θ y) ∧ Integrable (qY θ) μY ∧
      (∫ y, qY θ y ∂μY = 1) ∧ Integrable (fun y ↦ pY y * Real.log (pY y / qY θ y)) μY)
    (hΘ_valid : ∀ θ ∈ Θ, (∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX θ z.1 z.2) ∧
      Integrable (fun z : α × β ↦ pX z.1 * qYGivenX θ z.1 z.2) (μX.prod μY) ∧
      (∀ x, ∫ y, qYGivenX θ x y ∂μY = 1) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX θ z.1 z.2))
        (μX.prod μY))
    (hΓ_real : ∃ θY ∈ Γ, pY =ᵐ[μY] qY θY)
    (hΘ_real : ∃ θYX ∈ Θ, ∀ᵐ z ∂(μX.prod μY), pYGivenX z.1 z.2 = qYGivenX θYX z.1 z.2) :
    parametricDistributionalMI μX μY pY pXY Γ Θ qY qYGivenX =
      mutualInfoDensity μX μY pX pY pXY := by
  have : Nonempty Γ := hΓ.to_subtype
  have : Nonempty Θ := hΘ.to_subtype
  have hY_le := diffEntropy_le_iInf_parametricCrossDiffEntropy hΓ hpY_pos hpY_int hpY_one
    hhY_int hΓ_valid
  obtain ⟨θY, hθY, hqY_eq⟩ := hΓ_real
  obtain ⟨hqY_pos, hqY_int, hqY_one, hklY_int⟩ := hΓ_valid θY hθY
  have hbddY : BddBelow (Set.range fun θ : Γ ↦ crossDiffEntropyDensity μY pY (qY θ)) := by
    refine ⟨diffEntropyDensity μY pY, ?_⟩
    rintro _ ⟨⟨θ, hθ⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hΓ_valid θ hθ
    exact diffEntropy_le_crossDiffEntropy hpY_pos h1 hpY_int h2 hpY_one h3 hhY_int h4
  have hY_ge : ⨅ θ : Γ, crossDiffEntropyDensity μY pY (qY θ) ≤ diffEntropyDensity μY pY := by
    calc ⨅ θ : Γ, crossDiffEntropyDensity μY pY (qY θ)
        ≤ crossDiffEntropyDensity μY pY (qY θY) := ciInf_le hbddY ⟨θY, hθY⟩
      _ = diffEntropyDensity μY pY :=
          ((diffEntropy_eq_crossDiffEntropy_iff hpY_pos hqY_pos hpY_int hqY_int hpY_one hqY_one
            hhY_int hklY_int).mpr hqY_eq).symm
  have hYX_le := condDiffEntropy_le_iInf_parametricCondCrossDiffEntropy hΘ hfac
    (hpX_pos.mono fun _ h ↦ h.le) hpYGivenX_pos hp_prod_int hp_cond_one hhYX_int hΘ_valid
  obtain ⟨θYX, hθYX, hqYX_eq⟩ := hΘ_real
  obtain ⟨hqYX_pos, hqYX_int, hqYX_cond_one, hklYX_int⟩ := hΘ_valid θYX hθYX
  have hbddYX : BddBelow (Set.range fun θ : Θ ↦
      condCrossDiffEntropyDensity μX μY pXY (qYGivenX θ)) := by
    refine ⟨condDiffEntropyDensity μX μY pXY pYGivenX, ?_⟩
    rintro _ ⟨⟨θ, hθ⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hΘ_valid θ hθ
    exact condDiffEntropy_le_condCrossDiffEntropy hfac (hpX_pos.mono fun _ hx ↦ hx.le)
      hpYGivenX_pos h1 hp_prod_int h2 hp_cond_one h3 hhYX_int h4
  have hYX_ge :
      ⨅ θ : Θ, condCrossDiffEntropyDensity μX μY pXY (qYGivenX θ) ≤
        condDiffEntropyDensity μX μY pXY pYGivenX := by
    calc ⨅ θ : Θ, condCrossDiffEntropyDensity μX μY pXY (qYGivenX θ)
        ≤ condCrossDiffEntropyDensity μX μY pXY (qYGivenX θYX) := ciInf_le hbddYX ⟨θYX, hθYX⟩
      _ = condDiffEntropyDensity μX μY pXY pYGivenX :=
          ((condDiffEntropy_eq_condCrossDiffEntropy_iff hfac hpX_pos hpYGivenX_pos hqYX_pos
            hp_prod_int hqYX_int hp_cond_one hqYX_cond_one hhYX_int hklYX_int).mpr hqYX_eq).symm
  rw [parametricDistributionalMI_def,
    mutualInfoDensity_eq_diffEntropy_sub_condDiffEntropy hfac hpX_pos hpY_pos hpYGivenX_pos
      hpY_marg h_marg_int hhYX_int,
    le_antisymm hY_ge hY_le, le_antisymm hYX_ge hYX_le]

/-- Two-network regularized parametric distributional objective
`\inf_{\theta_Y \in \Gamma, \theta_{Y|X} \in \Theta} \lambda_{ent} H(p_Y, q_Y(\cdot;\theta_Y)) +
H(p_{Y|X}, q_{Y|X}(\cdot|\cdot;\theta_{Y|X}))`
(`\label{Defn:MIasRegularization_ParametricDistributionalTwo}`). -/
def regularizedParametricLossTwoNet (μX : Measure α) (μY : Measure β)
    (pY : β → ℝ) (pXY : α × β → ℝ)
    (Γ : Set ParamY) (Θ : Set ParamYX)
    (qY : ParamY → β → ℝ) (qYGivenX : ParamYX → α → β → ℝ) (lam : ℝ) : ℝ :=
  ⨅ p : Γ ×ˢ Θ,
    lam * crossDiffEntropyDensity μY pY (qY p.1.1) +
      condCrossDiffEntropyDensity μX μY pXY (qYGivenX p.1.2)

lemma regularizedParametricLossTwoNet_def (μX : Measure α) (μY : Measure β)
    (pY : β → ℝ) (pXY : α × β → ℝ)
    (Γ : Set ParamY) (Θ : Set ParamYX)
    (qY : ParamY → β → ℝ) (qYGivenX : ParamYX → α → β → ℝ) (lam : ℝ) :
    regularizedParametricLossTwoNet μX μY pY pXY Γ Θ qY qYGivenX lam =
      ⨅ p : Γ ×ˢ Θ,
        lam * crossDiffEntropyDensity μY pY (qY p.1.1) +
          condCrossDiffEntropyDensity μX μY pXY (qYGivenX p.1.2) := by
  unfold regularizedParametricLossTwoNet; rfl

/-- Separability of the two-network regularized parametric objective: for `0 ≤ lam` and nonempty
parameter sets with bounded-below cross-entropies, the joint infimum splits into the sum of the
marginal and conditional infima. -/
theorem regularizedParametricLossTwoNet_eq_add {μX : Measure α} {μY : Measure β}
    {pY : β → ℝ} {pXY : α × β → ℝ} {Γ : Set ParamY} {Θ : Set ParamYX}
    {qY : ParamY → β → ℝ} {qYGivenX : ParamYX → α → β → ℝ} {lam : ℝ}
    (hΓ : Γ.Nonempty) (hΘ : Θ.Nonempty) (hlam : 0 ≤ lam)
    (hbddY : BddBelow (Set.range fun θY : Γ ↦ crossDiffEntropyDensity μY pY (qY θY)))
    (hbddYX : BddBelow (Set.range fun θYX : Θ ↦
      condCrossDiffEntropyDensity μX μY pXY (qYGivenX θYX))) :
    regularizedParametricLossTwoNet μX μY pY pXY Γ Θ qY qYGivenX lam =
      lam * (⨅ θY : Γ, crossDiffEntropyDensity μY pY (qY θY)) +
        (⨅ θYX : Θ, condCrossDiffEntropyDensity μX μY pXY (qYGivenX θYX)) := by
  have hΓ_ne : Nonempty Γ := hΓ.to_subtype
  have hΘ_ne : Nonempty Θ := hΘ.to_subtype
  have hprod_ne : Nonempty (Γ ×ˢ Θ) := (hΓ.prod hΘ).to_subtype
  rw [regularizedParametricLossTwoNet_def]
  apply le_antisymm
  · obtain ⟨bY, hbY⟩ := hbddY
    obtain ⟨bYX, hbYX⟩ := hbddYX
    have hbdd_prod : BddBelow (Set.range fun p : Γ ×ˢ Θ ↦
        lam * crossDiffEntropyDensity μY pY (qY p.1.1) +
          condCrossDiffEntropyDensity μX μY pXY (qYGivenX p.1.2)) := by
      refine ⟨lam * bY + bYX, ?_⟩
      rintro _ ⟨⟨⟨θY, θYX⟩, hmem⟩, rfl⟩
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hbY ⟨⟨θY, hmem.1⟩, rfl⟩) hlam)
        (hbYX ⟨⟨θYX, hmem.2⟩, rfl⟩)
    have hpair : ∀ (θY : Γ) (θYX : Θ),
        (⨅ p : Γ ×ˢ Θ, lam * crossDiffEntropyDensity μY pY (qY p.1.1) +
          condCrossDiffEntropyDensity μX μY pXY (qYGivenX p.1.2)) ≤
          lam * crossDiffEntropyDensity μY pY (qY θY) +
            condCrossDiffEntropyDensity μX μY pXY (qYGivenX θYX) := fun θY θYX ↦
      ciInf_le hbdd_prod ⟨(θY.1, θYX.1), ⟨θY.2, θYX.2⟩⟩
    have hfixY : ∀ θY : Γ,
        (⨅ p : Γ ×ˢ Θ, lam * crossDiffEntropyDensity μY pY (qY p.1.1) +
          condCrossDiffEntropyDensity μX μY pXY (qYGivenX p.1.2)) -
          lam * crossDiffEntropyDensity μY pY (qY θY) ≤
          ⨅ θYX : Θ, condCrossDiffEntropyDensity μX μY pXY (qYGivenX θYX) := fun θY ↦
      le_ciInf fun θYX ↦ sub_le_iff_le_add'.mpr (hpair θY θYX)
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · obtain ⟨θY0⟩ := hΓ_ne
      have h0 := hfixY θY0
      simp only [zero_mul, sub_zero, zero_add] at h0 ⊢
      exact h0
    · have hdiv :
          ((⨅ p : Γ ×ˢ Θ, lam * crossDiffEntropyDensity μY pY (qY p.1.1) +
            condCrossDiffEntropyDensity μX μY pXY (qYGivenX p.1.2)) -
            ⨅ θYX : Θ, condCrossDiffEntropyDensity μX μY pXY (qYGivenX θYX)) / lam ≤
            ⨅ θY : Γ, crossDiffEntropyDensity μY pY (qY θY) :=
        le_ciInf fun θY ↦ (div_le_iff₀' hlam_pos).mpr (by linarith [hfixY θY])
      have hmul := (div_le_iff₀' hlam_pos).mp hdiv
      linarith
  · exact le_ciInf fun ⟨⟨θY, θYX⟩, hmem⟩ ↦
      add_le_add
        (mul_le_mul_of_nonneg_left (ciInf_le hbddY ⟨θY, hmem.1⟩) hlam)
        (ciInf_le hbddYX ⟨θYX, hmem.2⟩)

/-- Population weight-shared marginal density
`q_Y(y; \theta_{Y|X}) := \int p_X(x) q_{Y|X}(y|x) dμ_X`. -/
def popWeightSharedMarginalDensity (μX : Measure α) (pX : α → ℝ)
    (qYGivenX : α → β → ℝ) (y : β) : ℝ :=
  ∫ x, pX x * qYGivenX x y ∂μX

omit [MeasurableSpace β] in
lemma popWeightSharedMarginalDensity_def (μX : Measure α) (pX : α → ℝ)
    (qYGivenX : α → β → ℝ) (y : β) :
    popWeightSharedMarginalDensity μX pX qYGivenX y =
      ∫ x, pX x * qYGivenX x y ∂μX := by
  unfold popWeightSharedMarginalDensity; rfl

/-- The population weight-shared marginal density integrates to `1`. -/
theorem integral_popWeightSharedMarginalDensity_eq_one
    {μX : Measure α} {μY : Measure β} [SFinite μX] [SFinite μY]
    {pX : α → ℝ} {qYGivenX : α → β → ℝ}
    (hpX_one : ∫ x, pX x ∂μX = 1)
    (hq_cond_one : ∀ x, ∫ y, qYGivenX x y ∂μY = 1)
    (h_int : Integrable (fun z : α × β ↦ pX z.1 * qYGivenX z.1 z.2) (μX.prod μY)) :
    ∫ y, popWeightSharedMarginalDensity μX pX qYGivenX y ∂μY = 1 := by
  simp_rw [popWeightSharedMarginalDensity_def]
  rw [← integral_prod_symm _ h_int, integral_prod _ h_int]
  simp_rw [integral_const_mul, hq_cond_one, mul_one]
  exact hpX_one

/-- Single-network weight-shared regularized parametric distributional objective
(`\label{Defn:MIasRegularization_ParametricDistributionalSingle}`). -/
def regularizedParametricLossShared (μX : Measure α) (μY : Measure β)
    (pX : α → ℝ) (pY : β → ℝ) (pXY : α × β → ℝ)
    (Θ : Set ParamYX) (qYGivenX : ParamYX → α → β → ℝ) (lam : ℝ) : ℝ :=
  ⨅ θ : Θ,
    lam * crossDiffEntropyDensity μY pY (popWeightSharedMarginalDensity μX pX (qYGivenX θ)) +
      condCrossDiffEntropyDensity μX μY pXY (qYGivenX θ)

lemma regularizedParametricLossShared_def (μX : Measure α) (μY : Measure β)
    (pX : α → ℝ) (pY : β → ℝ) (pXY : α × β → ℝ)
    (Θ : Set ParamYX) (qYGivenX : ParamYX → α → β → ℝ) (lam : ℝ) :
    regularizedParametricLossShared μX μY pX pY pXY Θ qYGivenX lam =
      ⨅ θ : Θ,
        lam * crossDiffEntropyDensity μY pY (popWeightSharedMarginalDensity μX pX (qYGivenX θ)) +
          condCrossDiffEntropyDensity μX μY pXY (qYGivenX θ) := by
  unfold regularizedParametricLossShared; rfl

end ParametricDistributional

/-! ### 3. Empirical MILR Objectives and Gaussian MSE Equivalence -/

section EmpiricalMILR

variable {α β ParamY ParamYX : Type*}

/-- Empirical conditional cross-entropy `(1 / N) ∑_{i=1}^N log(1 / q_{Y|X}(y_i | x_i))`
(`\label{Eq:LrndCdtnDfrtEtrp}`). -/
def empiricalCondCrossEntropy {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : Fin N → β) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (1 / qYGivenX (x i) (y i))

lemma empiricalCondCrossEntropy_def {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : Fin N → β) :
    empiricalCondCrossEntropy qYGivenX x y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (1 / qYGivenX (x i) (y i)) := by
  unfold empiricalCondCrossEntropy; rfl

/-- Empirical marginal cross-entropy `(1 / N) ∑_{j=1}^N log(1 / q_Y(y_j))`. -/
def empiricalMarginalCrossEntropy {N : ℕ}
    (qY : β → ℝ) (y : Fin N → β) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, Real.log (1 / qY (y j))

lemma empiricalMarginalCrossEntropy_def {N : ℕ}
    (qY : β → ℝ) (y : Fin N → β) :
    empiricalMarginalCrossEntropy qY y =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.log (1 / qY (y j)) := by
  unfold empiricalMarginalCrossEntropy; rfl

/-- Empirical weight-shared marginal label density
`q_Y(y; \theta_{Y|X}) := (1 / N) ∑_{i=1}^N q_{Y|X}(y | x_i)` (`\label{Eq:LrndMrgnlLblDstrbt}`). -/
def weightSharedMarginalDensity {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : β) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, qYGivenX (x i) y

lemma weightSharedMarginalDensity_def {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : β) :
    weightSharedMarginalDensity qYGivenX x y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, qYGivenX (x i) y := by
  unfold weightSharedMarginalDensity; rfl

/-- Positivity of the empirical weight-shared marginal density for `0 < N`. -/
lemma weightSharedMarginalDensity_pos {N : ℕ} (hN : 0 < N)
    {qYGivenX : α → β → ℝ} {x : Fin N → α} {y : β}
    (hq_pos : ∀ i : Fin N, 0 < qYGivenX (x i) y) :
    0 < weightSharedMarginalDensity qYGivenX x y := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [weightSharedMarginalDensity_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (Finset.sum_pos (fun i _ ↦ hq_pos i) Finset.univ_nonempty)

private lemma integrable_finset_sum_real {ι : Type*} [MeasurableSpace β] {μ : Measure β}
    (s : Finset ι) {f : ι → β → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (ae_of_all _ fun y ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_real {ι : Type*} [MeasurableSpace β] {μ : Measure β}
    (s : Finset ι) {f : ι → β → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ y, (∑ i ∈ s, f i y) ∂μ = ∑ i ∈ s, ∫ y, f i y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_real s h2), ih h2]

/-- Integrability of the empirical weight-shared marginal density. -/
lemma integrable_weightSharedMarginalDensity [MeasurableSpace β] {μY : Measure β} {N : ℕ}
    {qYGivenX : α → β → ℝ} {x : Fin N → α}
    (hq_int : ∀ i : Fin N, Integrable (qYGivenX (x i)) μY) :
    Integrable (weightSharedMarginalDensity qYGivenX x) μY := by
  have heq : weightSharedMarginalDensity qYGivenX x =
      fun y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, qYGivenX (x i) y := by
    ext y; exact weightSharedMarginalDensity_def qYGivenX x y
  rw [heq]
  exact (integrable_finset_sum_real _ fun i _ ↦ hq_int i).const_mul _

/-- For `0 < N`, the empirical weight-shared marginal density integrates to `1`. -/
theorem integral_weightSharedMarginalDensity_eq_one [MeasurableSpace β]
    {μY : Measure β} {N : ℕ} (hN : 0 < N)
    {qYGivenX : α → β → ℝ} {x : Fin N → α}
    (hq_int : ∀ i : Fin N, Integrable (qYGivenX (x i)) μY)
    (hq_one : ∀ i : Fin N, ∫ y, qYGivenX (x i) y ∂μY = 1) :
    ∫ y, weightSharedMarginalDensity qYGivenX x y ∂μY = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [weightSharedMarginalDensity_def]
  rw [integral_const_mul, integral_finset_sum_real _ fun i _ ↦ hq_int i]
  simp_rw [hq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hN0

/-- Empirical weight-shared marginal cross-entropy (`\label{Eq:LrndLblDfrtlEtrp}`). -/
def empiricalSharedMarginalCrossEntropy {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : Fin N → β) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, Real.log (1 / weightSharedMarginalDensity qYGivenX x (y j))

lemma empiricalSharedMarginalCrossEntropy_def {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : Fin N → β) :
    empiricalSharedMarginalCrossEntropy qYGivenX x y =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.log (1 / weightSharedMarginalDensity qYGivenX x (y j)) := by
  unfold empiricalSharedMarginalCrossEntropy; rfl

/-- Expanded log-mixture identity for `empiricalSharedMarginalCrossEntropy`
(`\label{Eq:LrndLblDfrtlEtrp}`, second line). -/
theorem empiricalSharedMarginalCrossEntropy_eq_neg_avg_log {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : Fin N → β) :
    empiricalSharedMarginalCrossEntropy qYGivenX x y =
      -(N : ℝ)⁻¹ * ∑ j : Fin N, Real.log ((N : ℝ)⁻¹ * ∑ i : Fin N, qYGivenX (x i) (y j)) := by
  rw [empiricalSharedMarginalCrossEntropy_def]
  simp_rw [weightSharedMarginalDensity_def, one_div, Real.log_inv]
  rw [Finset.sum_neg_distrib]
  ring

/-- Empirical estimate `\hat{h}(Y | X) := \inf_{\theta_{Y|X} \in \Theta} (1 / N) ∑_{i=1}^N
\log(1 / q_{Y|X}(y_i | x_i; \theta_{Y|X}))` (`\label{Eq:LrndCdtnDfrtEtrp}`). -/
def empiricalCondDiffEntropyEst {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) : ℝ :=
  ⨅ θ : Θ, empiricalCondCrossEntropy (qYGivenX θ) x y

lemma empiricalCondDiffEntropyEst_def {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) :
    empiricalCondDiffEntropyEst Θ qYGivenX x y =
      ⨅ θ : Θ, empiricalCondCrossEntropy (qYGivenX θ) x y := by
  unfold empiricalCondDiffEntropyEst; rfl

/-- Empirical marginal differential entropy estimate
`\hat{h}(Y) := \inf_{\theta_Y \in \Gamma} (1 / N) ∑_{j=1}^N \log(1 / q_Y(y_j; \theta_Y))`
(`00AISTAT_main.tex` L260). -/
def empiricalMarginalDiffEntropyEst {N : ℕ} (Γ : Set ParamY)
    (qY : ParamY → β → ℝ) (y : Fin N → β) : ℝ :=
  ⨅ θ : Γ, empiricalMarginalCrossEntropy (qY θ) y

lemma empiricalMarginalDiffEntropyEst_def {N : ℕ} (Γ : Set ParamY)
    (qY : ParamY → β → ℝ) (y : Fin N → β) :
    empiricalMarginalDiffEntropyEst Γ qY y =
      ⨅ θ : Γ, empiricalMarginalCrossEntropy (qY θ) y := by
  unfold empiricalMarginalDiffEntropyEst; rfl

/-- Empirical weight-shared marginal differential entropy estimate
`\hat{h}(Y) := \inf_{\theta_{Y|X} \in \Theta} (1 / N) ∑_{j=1}^N \log(1 / q_Y(y_j; \theta_{Y|X}))`
(`\label{Eq:LrndLblDfrtlEtrp}`). -/
def empiricalSharedMarginalDiffEntropyEst {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) : ℝ :=
  ⨅ θ : Θ, empiricalSharedMarginalCrossEntropy (qYGivenX θ) x y

lemma empiricalSharedMarginalDiffEntropyEst_def {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) :
    empiricalSharedMarginalDiffEntropyEst Θ qYGivenX x y =
      ⨅ θ : Θ, empiricalSharedMarginalCrossEntropy (qYGivenX θ) x y := by
  unfold empiricalSharedMarginalDiffEntropyEst; rfl

/-- Empirical mutual information learning objective with weight sharing
(`\label{Eq:MutuInfoEmprcFrm}`, `\label{Eq:milLoss_MIForm}`). -/
def empiricalMILoss {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) : ℝ :=
  (⨅ θ : Θ, empiricalSharedMarginalCrossEntropy (qYGivenX θ) x y) -
    (⨅ θ : Θ, empiricalCondCrossEntropy (qYGivenX θ) x y)

lemma empiricalMILoss_def {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) :
    empiricalMILoss Θ qYGivenX x y =
      (⨅ θ : Θ, empiricalSharedMarginalCrossEntropy (qYGivenX θ) x y) -
        (⨅ θ : Θ, empiricalCondCrossEntropy (qYGivenX θ) x y) := by
  unfold empiricalMILoss; rfl

/-- Decomposition `\hat{I}^{(N)}(X; Y) = \hat{h}(Y) - \hat{h}(Y | X)` for the weight-shared
empirical MIL objective (`\label{Eq:MutuInfoEmprcFrm}`, `\label{Eq:milLoss_MIForm}`). -/
theorem empiricalMILoss_eq_sub {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) :
    empiricalMILoss Θ qYGivenX x y =
      empiricalSharedMarginalDiffEntropyEst Θ qYGivenX x y -
        empiricalCondDiffEntropyEst Θ qYGivenX x y := by
  rw [empiricalMILoss_def, empiricalSharedMarginalDiffEntropyEst_def,
    empiricalCondDiffEntropyEst_def]

/-- Empirical mutual information learning objective without parameter sharing
(`\label{Eq:milLoss_MIForm_WoParamShr}`). -/
def empiricalMILossTwoNet {N : ℕ} (Γ : Set ParamY) (Θ : Set ParamYX)
    (qY : ParamY → β → ℝ) (qYGivenX : ParamYX → α → β → ℝ)
    (x : Fin N → α) (y : Fin N → β) : ℝ :=
  (⨅ θY : Γ, empiricalMarginalCrossEntropy (qY θY) y) -
    (⨅ θYX : Θ, empiricalCondCrossEntropy (qYGivenX θYX) x y)

lemma empiricalMILossTwoNet_def {N : ℕ} (Γ : Set ParamY) (Θ : Set ParamYX)
    (qY : ParamY → β → ℝ) (qYGivenX : ParamYX → α → β → ℝ)
    (x : Fin N → α) (y : Fin N → β) :
    empiricalMILossTwoNet Γ Θ qY qYGivenX x y =
      (⨅ θY : Γ, empiricalMarginalCrossEntropy (qY θY) y) -
        (⨅ θYX : Θ, empiricalCondCrossEntropy (qYGivenX θYX) x y) := by
  unfold empiricalMILossTwoNet; rfl

/-- Decomposition `\hat{I}(X; Y) = \hat{h}(Y) - \hat{h}(Y | X)` for the two-network empirical
MIL objective without weight sharing (`\label{Eq:milLoss_MIForm_WoParamShr}`). -/
theorem empiricalMILossTwoNet_eq_sub {N : ℕ} (Γ : Set ParamY) (Θ : Set ParamYX)
    (qY : ParamY → β → ℝ) (qYGivenX : ParamYX → α → β → ℝ)
    (x : Fin N → α) (y : Fin N → β) :
    empiricalMILossTwoNet Γ Θ qY qYGivenX x y =
      empiricalMarginalDiffEntropyEst Γ qY y -
        empiricalCondDiffEntropyEst Θ qYGivenX x y := by
  rw [empiricalMILossTwoNet_def, empiricalMarginalDiffEntropyEst_def,
    empiricalCondDiffEntropyEst_def]

/-- Pointwise regularized empirical MIL objective for a conditional model `q_{Y|X}`
(`\label{Eq:MutuInfoEmprcFrm_rglrzd}`, integrand inside `\inf_{\theta_{Y|X}}`). -/
def empiricalRegularizedMILObj {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : Fin N → β) (lam : ℝ) : ℝ :=
  empiricalCondCrossEntropy qYGivenX x y +
    lam * empiricalSharedMarginalCrossEntropy qYGivenX x y

lemma empiricalRegularizedMILObj_def {N : ℕ}
    (qYGivenX : α → β → ℝ) (x : Fin N → α) (y : Fin N → β) (lam : ℝ) :
    empiricalRegularizedMILObj qYGivenX x y lam =
      empiricalCondCrossEntropy qYGivenX x y +
        lam * empiricalSharedMarginalCrossEntropy qYGivenX x y := by
  unfold empiricalRegularizedMILObj; rfl

/-- Regularized empirical mutual information learning loss
(`\label{Eq:MutuInfoEmprcFrm_rglrzd}`). -/
def empiricalRegularizedMILoss {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) (lam : ℝ) : ℝ :=
  ⨅ θ : Θ, empiricalRegularizedMILObj (qYGivenX θ) x y lam

lemma empiricalRegularizedMILoss_def {N : ℕ} (Θ : Set ParamYX)
    (qYGivenX : ParamYX → α → β → ℝ) (x : Fin N → α) (y : Fin N → β) (lam : ℝ) :
    empiricalRegularizedMILoss Θ qYGivenX x y lam =
      ⨅ θ : Θ, empiricalRegularizedMILObj (qYGivenX θ) x y lam := by
  unfold empiricalRegularizedMILoss; rfl

/-- Under `q_{Y|X}(y|x) = gaussianCondDensity (f x) y`, the empirical conditional cross-entropy
equals `(1/2) log(2π) + (1/2) empiricalMSE f x y` (`0 < N`). -/
theorem empiricalCondCrossEntropy_gaussian_eq {N : ℕ} (hN : 0 < N)
    (f : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) :
    empiricalCondCrossEntropy (fun u v ↦ gaussianCondDensity (f u) v) x y =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * empiricalMSE f x y := by
  have heq : empiricalCondCrossEntropy (fun u v ↦ gaussianCondDensity (f u) v) x y =
      empiricalGaussianNLL f x y := by
    rw [empiricalCondCrossEntropy_def, empiricalGaussianNLL_def]
    simp_rw [one_div, Real.log_inv]
    rw [Finset.sum_neg_distrib]
    ring
  rw [heq, empiricalGaussianNLL_eq_const_add_half_mse hN]

/-- Exact affine equivalence between the regularized empirical MIL objective with unit-variance
Gaussian conditionals and empirical MSE plus marginal cross-entropy (`0 < N`). -/
theorem empiricalRegularizedMILObj_gaussian_eq {N : ℕ} (hN : 0 < N)
    (f : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) (lam : ℝ) :
    empiricalRegularizedMILObj (fun u v ↦ gaussianCondDensity (f u) v) x y lam =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * empiricalMSE f x y +
        lam * empiricalSharedMarginalCrossEntropy (fun u v ↦ gaussianCondDensity (f u) v) x y := by
  rw [empiricalRegularizedMILObj_def, empiricalCondCrossEntropy_gaussian_eq hN]

/-- Order equivalence of the regularized empirical MIL objective and MSE plus marginal
cross-entropy under unit-variance Gaussian conditionals (`0 < N`). -/
theorem empiricalRegularizedMILObj_gaussian_le_iff {N : ℕ} (hN : 0 < N)
    (f₁ f₂ : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) (lam : ℝ) :
    empiricalRegularizedMILObj (fun u v ↦ gaussianCondDensity (f₁ u) v) x y lam ≤
      empiricalRegularizedMILObj (fun u v ↦ gaussianCondDensity (f₂ u) v) x y lam ↔
      (1 / 2 : ℝ) * empiricalMSE f₁ x y +
          lam * empiricalSharedMarginalCrossEntropy (fun u v ↦ gaussianCondDensity (f₁ u) v) x y ≤
        (1 / 2 : ℝ) * empiricalMSE f₂ x y +
          lam * empiricalSharedMarginalCrossEntropy
            (fun u v ↦ gaussianCondDensity (f₂ u) v) x y := by
  rw [empiricalRegularizedMILObj_gaussian_eq hN, empiricalRegularizedMILObj_gaussian_eq hN]
  constructor <;> intro h <;> linarith

end EmpiricalMILR

/-! ### 4. Heteroscedastic Gaussian Reparameterization and Modal Inference (`Fig:MILR_Training`,
`Fig:MILR_Inference`) -/

section HeteroscedasticModalInference

/-- Heteroscedastic univariate Gaussian density `(√(2π) σ)⁻¹ exp(-(y - μ)^2 / (2 σ^2))`
parameterized by mean `μ` and standard deviation `σ` (`\label{Fig:MILR_Training}`). -/
def gaussianHeteroDensity (μ σ y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2))

lemma gaussianHeteroDensity_def (μ σ y : ℝ) :
    gaussianHeteroDensity μ σ y =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussianHeteroDensity; rfl

/-- When `σ = 1`, `gaussianHeteroDensity` reduces to `gaussianCondDensity`. -/
theorem gaussianHeteroDensity_one_eq (μ y : ℝ) :
    gaussianHeteroDensity μ 1 y = gaussianCondDensity μ y := by
  rw [gaussianHeteroDensity_def, gaussianCondDensity_def]
  ring_nf

/-- Positivity of `gaussianHeteroDensity μ σ y` for `0 < σ`. -/
lemma gaussianHeteroDensity_pos {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    0 < gaussianHeteroDensity μ σ y := by
  rw [gaussianHeteroDensity_def]
  exact mul_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)) (Real.exp_pos _)

/-- Negative log-density `-log q_{Y|X}(y | x)` for `N(μ, σ^2)` with `0 < σ`. -/
theorem neg_log_gaussianHeteroDensity {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    -Real.log (gaussianHeteroDensity μ σ y) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) + Real.log σ + (y - μ) ^ 2 / (2 * σ ^ 2) := by
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussianHeteroDensity_def,
    Real.log_mul (inv_ne_zero (mul_pos hsqrt hσ).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_mul hsqrt.ne' hσ.ne', Real.log_sqrt (by positivity), Real.log_exp]
  ring

/-- Empirical conditional cross-entropy for a heteroscedastic Gaussian predictor outputting
`(μ_i, σ_i)` with `0 < σ_i` (`\label{Fig:MILR_Training}`). -/
theorem empiricalCondCrossEntropy_gaussianHetero_eq {α : Type*} {N : ℕ} (hN : 0 < N)
    (fμ fσ : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ)
    (hfσ : ∀ i : Fin N, 0 < fσ (x i)) :
    empiricalCondCrossEntropy (fun u v ↦ gaussianHeteroDensity (fμ u) (fσ u) v) x y =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (Real.log (fσ (x i)) + (y i - fμ (x i)) ^ 2 / (2 * fσ (x i) ^ 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalCondCrossEntropy_def]
  simp_rw [one_div, Real.log_inv]
  have hsum : ∑ i : Fin N, -Real.log (gaussianHeteroDensity (fμ (x i)) (fσ (x i)) (y i)) =
      (N : ℝ) * ((1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
        ∑ i : Fin N, (Real.log (fσ (x i)) + (y i - fμ (x i)) ^ 2 / (2 * fσ (x i) ^ 2)) := by
    have hpt : ∀ i : Fin N,
        -Real.log (gaussianHeteroDensity (fμ (x i)) (fσ (x i)) (y i)) =
          (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
            (Real.log (fσ (x i)) + (y i - fμ (x i)) ^ 2 / (2 * fσ (x i) ^ 2)) := fun i ↦ by
      rw [neg_log_gaussianHeteroDensity (hfσ i) (y i), add_assoc]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum, mul_add]
  congr 1
  field_simp [hN0]

/-- For `0 < σ`, `gaussianHeteroDensity μ σ` coincides with Mathlib's `gaussianPDFReal`. -/
theorem gaussianHeteroDensity_eq_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianHeteroDensity μ σ y =
      ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change gaussianHeteroDensity μ σ y = ProbabilityTheory.gaussianPDFReal μ v y
  rw [gaussianHeteroDensity_def, ProbabilityTheory.gaussianPDFReal_def]
  have hv : (v : ℝ) = σ ^ 2 := rfl
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * σ := by
    rw [hv, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsqrt, hv]

/-- Integrability of `gaussianHeteroDensity μ σ` for `0 < σ`. -/
lemma integrable_gaussianHeteroDensity {μ σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussianHeteroDensity μ σ) := by
  have heq : gaussianHeteroDensity μ σ =
      ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
    ext y; exact gaussianHeteroDensity_eq_gaussianPDFReal hσ y
  rw [heq]
  exact ProbabilityTheory.integrable_gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩

/-- Normalization `∫ y, gaussianHeteroDensity μ σ y = 1` for `0 < σ`. -/
theorem integral_gaussianHeteroDensity {μ σ : ℝ} (hσ : 0 < σ) :
    ∫ y : ℝ, gaussianHeteroDensity μ σ y = 1 := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 hσ.ne') this
  simp_rw [gaussianHeteroDensity_eq_gaussianPDFReal hσ]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv

/-- For `0 < N` and positive heteroscedastic standard deviations `0 < fσ (x i)`, the empirical
weight-shared marginal label density in Figure 1 (`\label{Fig:MILR_Training}`) integrates to `1`. -/
theorem integral_weightSharedMarginalDensity_gaussianHetero_eq_one {α : Type*} {N : ℕ}
    (hN : 0 < N) (fμ fσ : α → ℝ) (x : Fin N → α) (hfσ : ∀ i : Fin N, 0 < fσ (x i)) :
    ∫ y : ℝ, weightSharedMarginalDensity (fun u v ↦ gaussianHeteroDensity (fμ u) (fσ u) v) x y =
      1 :=
  integral_weightSharedMarginalDensity_eq_one hN
    (fun i ↦ integrable_gaussianHeteroDensity (hfσ i))
    (fun i ↦ integral_gaussianHeteroDensity (hfσ i))

/-- Upper bound `gaussianHeteroDensity μ σ y ≤ gaussianHeteroDensity μ σ μ` (`0 < σ`). -/
theorem gaussianHeteroDensity_le_at_mean {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianHeteroDensity μ σ y ≤ gaussianHeteroDensity μ σ μ := by
  have hc : 0 < (Real.sqrt (2 * Real.pi) * σ)⁻¹ :=
    inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)
  rw [gaussianHeteroDensity_def, gaussianHeteroDensity_def, sub_self,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Strict inequality `gaussianHeteroDensity μ σ y < gaussianHeteroDensity μ σ μ` whenever `y ≠ μ`
and `0 < σ`. -/
theorem gaussianHeteroDensity_lt_at_mean {μ σ y : ℝ} (hσ : 0 < σ) (hy : y ≠ μ) :
    gaussianHeteroDensity μ σ y < gaussianHeteroDensity μ σ μ := by
  have hc : 0 < (Real.sqrt (2 * Real.pi) * σ)⁻¹ :=
    inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)
  rw [gaussianHeteroDensity_def, gaussianHeteroDensity_def, sub_self,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  refine mul_lt_of_lt_one_right hc (Real.exp_lt_one_iff.mpr ?_)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)))
    (by positivity)

/-- Modal inference characterization (`\label{Fig:MILR_Inference}`): for `0 < σ`, a point `y`
maximizes the Gaussian conditional density `gaussianHeteroDensity μ σ` on `Set.univ` if and only if
`y = μ`. -/
theorem isMaxOn_gaussianHeteroDensity_iff {μ σ y : ℝ} (hσ : 0 < σ) :
    IsMaxOn (gaussianHeteroDensity μ σ) Set.univ y ↔ y = μ := by
  refine ⟨fun hmax ↦ ?_, fun hy ↦ hy ▸ fun z _ ↦ gaussianHeteroDensity_le_at_mean hσ z⟩
  by_contra hne
  exact not_lt_of_ge (hmax (Set.mem_univ μ)) (gaussianHeteroDensity_lt_at_mean hσ hne)

/-- Modal inference prediction `\hat{y}_i := \mu_i(x_i; \theta^*_{Y|X})`
(`\label{Fig:MILR_Inference}`). -/
def milrModalPrediction {α : Type*} {N : ℕ} (fμ : α → ℝ) (x : Fin N → α) : Fin N → ℝ :=
  fun i ↦ fμ (x i)

lemma milrModalPrediction_def {α : Type*} {N : ℕ} (fμ : α → ℝ) (x : Fin N → α) :
    milrModalPrediction fμ x = fun i ↦ fμ (x i) := by
  unfold milrModalPrediction; rfl

/-- Each modal prediction `\hat{y}_i = \mu_i(x_i)` globally maximizes the learned conditional
Gaussian density `N(\mu_i(x_i), \sigma_i(x_i)^2)` (`\label{Fig:MILR_Inference}`). -/
theorem milrModalPrediction_isMaxOn {α : Type*} {N : ℕ}
    (fμ fσ : α → ℝ) (x : Fin N → α) (hfσ : ∀ i : Fin N, 0 < fσ (x i)) (i : Fin N) :
    IsMaxOn (gaussianHeteroDensity (fμ (x i)) (fσ (x i))) Set.univ
      (milrModalPrediction fμ x i) := by
  rw [milrModalPrediction_def, isMaxOn_gaussianHeteroDensity_iff (hfσ i)]

end HeteroscedasticModalInference

end Papers.arxiv_2211_12685
