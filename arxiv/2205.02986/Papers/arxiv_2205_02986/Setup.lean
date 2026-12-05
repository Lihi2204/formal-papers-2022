module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.WeightedKernelRidge
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.ProductMeasure

/-!
# Problem Formulation for RKHS Nonparametric Regression under Covariate Shift

This module formalizes the statistical model, likelihood-ratio families, sub-Gaussian observation
distributions, and reproducing kernel Hilbert space estimators for nonparametric regression under
covariate shift under standard Lean axioms:

1. **Squared $L^2$ prediction error** (`l2ErrorSq`) under source and target covariate laws.
2. **Source-target likelihood ratios** (`HasLikelihoodRatio`), uniformly bounded families
   (`IsBoundedLR`), second-moment / $\chi^2$-bounded families (`IsMomentBoundedLR`), and
   truncated likelihood ratios (`truncatedLR`).
3. **Sub-Gaussian observation model** (`obsResponse`, `noiseSampleKernel`, `sampleMeasure`,
   `IsSubgaussianNoiseKernel`) allowing heteroscedastic conditional noise given covariates.
4. **RKHS estimators and boundedness conditions** (`unweightedKRR`, `untruncatedReweightedKRR`,
   `reweightedKRR`, `ermObjective`, `IsConstrainedERM`, `IsKappaBoundedKernel`,
   `IsEigenfunBounded`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Squared $L^2(\mu)$ Prediction Error -/

/-- Squared $L^2(\mu)$ prediction error $\int (f(x) - g(x))^2 \, d\mu(x)$. -/
def l2ErrorSq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ) : ℝ :=
  ∫ x, (f x - g x) ^ 2 ∂μ

/-- Definitional formula for `l2ErrorSq`. -/
theorem l2ErrorSq_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ) :
    l2ErrorSq μ f g = ∫ x, (f x - g x) ^ 2 ∂μ := by rfl

/-- The squared $L^2(\mu)$ error between a function and itself vanishes. -/
@[simp]
theorem l2ErrorSq_self {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    l2ErrorSq μ f f = 0 := by
  simp [l2ErrorSq_def]

/-- Squared $L^2(\mu)$ error against the zero function is $\int f(x)^2 \, d\mu(x)$. -/
@[simp]
theorem l2ErrorSq_zero_right {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    l2ErrorSq μ f 0 = ∫ x, (f x) ^ 2 ∂μ := by
  simp [l2ErrorSq_def]

/-- Translation invariance reducing `l2ErrorSq μ f g` to `l2ErrorSq μ (f - g) 0`. -/
theorem l2ErrorSq_eq_zero_right_sub {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) :
    l2ErrorSq μ f g = l2ErrorSq μ (f - g) 0 := by
  simp [l2ErrorSq_def]

/-- Symmetry of squared $L^2(\mu)$ error. -/
theorem l2ErrorSq_comm {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ) :
    l2ErrorSq μ f g = l2ErrorSq μ g f := by
  simp only [l2ErrorSq_def]
  congr with x
  ring

/-- Nonnegativity of squared $L^2(\mu)$ error. -/
theorem l2ErrorSq_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ) :
    0 ≤ l2ErrorSq μ f g :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-! ### 2. Source-Target Likelihood Ratios and Covariate-Shift Families -/

/-- The target covariate measure `Q` admits the measurable nonnegative Radon-Nikodym density
`ρ : X → ℝ` with respect to the source covariate measure `P`. -/
structure HasLikelihoodRatio {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (ρ : X → ℝ) : Prop where
  measurable_lr : Measurable ρ
  nonneg_lr : ∀ x : X, 0 ≤ ρ x
  target_eq_withDensity : Q = P.withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- Characterization of `HasLikelihoodRatio`. -/
theorem hasLikelihoodRatio_iff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (ρ : X → ℝ) :
    HasLikelihoodRatio P Q ρ ↔
      Measurable ρ ∧ (∀ x : X, 0 ≤ ρ x) ∧ Q = P.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Existence of a likelihood ratio implies absolute continuity `Q ≪ P`. -/
theorem HasLikelihoodRatio.absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} (h : HasLikelihoodRatio P Q ρ) :
    Q ≪ P := by
  rw [h.target_eq_withDensity]
  exact withDensity_absolutelyContinuous P _

private theorem HasLikelihoodRatio.target_eq_withDensity_toNNReal {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} (h : HasLikelihoodRatio P Q ρ) :
    Q = P.withDensity (fun x ↦ ((Real.toNNReal (ρ x) : ℝ≥0) : ℝ≥0∞)) := by
  rw [h.target_eq_withDensity]
  rfl

/-- Change of measure for Bochner integrals from target `Q` to source `P` via `ρ`. -/
theorem HasLikelihoodRatio.integral_eq_mul {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} (h : HasLikelihoodRatio P Q ρ) (g : X → ℝ) :
    ∫ x, g x ∂Q = ∫ x, ρ x * g x ∂P := by
  rw [h.target_eq_withDensity_toNNReal,
    integral_withDensity_eq_integral_smul h.measurable_lr.real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal (ρ x) (h.nonneg_lr x)]

/-- Integrability transfer between target `Q` and weighted source `P`. -/
theorem HasLikelihoodRatio.integrable_iff {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} (h : HasLikelihoodRatio P Q ρ) {g : X → ℝ} :
    Integrable g Q ↔ Integrable (fun x ↦ ρ x * g x) P := by
  rw [h.target_eq_withDensity_toNNReal,
    integrable_withDensity_iff_integrable_smul h.measurable_lr.real_toNNReal]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal (ρ x) (h.nonneg_lr x)]

/-- Change of measure for `ℝ≥0∞` Lebesgue integrals from target `Q` to source `P`. -/
theorem HasLikelihoodRatio.lintegral_eq_mul {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} (h : HasLikelihoodRatio P Q ρ)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂Q = ∫⁻ x, ENNReal.ofReal (ρ x) * g x ∂P := by
  rw [h.target_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ h.measurable_lr.ennreal_ofReal hg]
  rfl

/-- When `Q` is a probability measure, the likelihood ratio `ρ` is `P`-integrable. -/
theorem HasLikelihoodRatio.integrable_lr {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} [IsProbabilityMeasure Q] (h : HasLikelihoodRatio P Q ρ) :
    Integrable ρ P := by
  have h1 : Integrable (fun _ : X ↦ (1 : ℝ)) Q := integrable_const 1
  simpa using h.integrable_iff.mp h1

/-- When `Q` is a probability measure, $\int \rho(x) \, dP(x) = 1$. -/
theorem HasLikelihoodRatio.integral_lr_eq_one {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} [IsProbabilityMeasure Q] (h : HasLikelihoodRatio P Q ρ) :
    ∫ x, ρ x ∂P = 1 := by
  have h1 := h.integral_eq_mul (fun _ : X ↦ (1 : ℝ))
  simpa using h1.symm

/-- Target squared $L^2(Q)$ error expressed as a likelihood-weighted $L^2(P)$ integral. -/
theorem HasLikelihoodRatio.l2ErrorSq_eq {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} (h : HasLikelihoodRatio P Q ρ) (f g : X → ℝ) :
    l2ErrorSq Q f g = ∫ x, ρ x * (f x - g x) ^ 2 ∂P := by
  rw [l2ErrorSq_def, h.integral_eq_mul]

private lemma integral_lr_sub_one_sq {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : HasLikelihoodRatio P Q ρ) (hsq : Integrable (fun x ↦ ρ x ^ 2) P) :
    Integrable (fun x ↦ (ρ x - 1) ^ 2) P ∧
      ∫ x, (ρ x - 1) ^ 2 ∂P = (∫ x, ρ x ^ 2 ∂P) - 1 := by
  have h2ρ : Integrable (fun x ↦ 2 * ρ x) P := h.integrable_lr.const_mul 2
  have hdiff : Integrable (fun x ↦ ρ x ^ 2 - 2 * ρ x) P := hsq.sub h2ρ
  have hlin : ∀ x : X, (ρ x - 1) ^ 2 = (ρ x ^ 2 - 2 * ρ x) + 1 := fun x ↦ by ring
  have hint : Integrable (fun x ↦ (ρ x - 1) ^ 2) P := by
    simp_rw [hlin]
    exact hdiff.add (integrable_const 1)
  refine ⟨hint, ?_⟩
  simp_rw [hlin]
  rw [integral_add hdiff (integrable_const 1), integral_sub hsq h2ρ,
    integral_const_mul, h.integral_lr_eq_one, integral_const, probReal_univ, smul_eq_mul]
  ring

/-- Exact Pearson $\chi^2(Q \,\|\, P)$ identity $\chi^2(Q \,\|\, P) = \mathbb{E}_P[\rho(X)^2] - 1$
in `ℝ≥0∞` when $\rho \in L^2(P)$. -/
theorem HasLikelihoodRatio.chiSqDiv_eq {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : HasLikelihoodRatio P Q ρ) (hsq : Integrable (fun x ↦ ρ x ^ 2) P) :
    InformationTheory.chiSqDiv Q P = ENNReal.ofReal ((∫ x, ρ x ^ 2 ∂P) - 1) := by
  rw [InformationTheory.chiSqDiv_of_ac h.absolutelyContinuous]
  have hrn : Q.rnDeriv P =ᵐ[P] fun x ↦ ENNReal.ofReal (ρ x) := by
    rw [h.target_eq_withDensity]
    exact P.rnDeriv_withDensity h.measurable_lr.ennreal_ofReal
  have hae : (fun x ↦ ENNReal.ofReal (((Q.rnDeriv P x).toReal - 1) ^ 2)) =ᵐ[P]
      fun x ↦ ENNReal.ofReal ((ρ x - 1) ^ 2) := by
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (h.nonneg_lr x)]
  rw [lintegral_congr_ae hae]
  obtain ⟨hint_sub, heq_sub⟩ := integral_lr_sub_one_sq h hsq
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), heq_sub]

/-- Real-valued Pearson $\chi^2(Q \,\|\, P)$ identity
$(\chi^2(Q \,\|\, P)).\mathrm{toReal} = \mathbb{E}_P[\rho(X)^2] - 1$. -/
theorem HasLikelihoodRatio.toReal_chiSqDiv_eq {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : HasLikelihoodRatio P Q ρ) (hsq : Integrable (fun x ↦ ρ x ^ 2) P) :
    (InformationTheory.chiSqDiv Q P).toReal = (∫ x, ρ x ^ 2 ∂P) - 1 := by
  rw [h.chiSqDiv_eq hsq, ENNReal.toReal_ofReal]
  have hnonneg : 0 ≤ ∫ x, (ρ x - 1) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  linarith [(integral_lr_sub_one_sq h hsq).2]

/-- Uniformly `B`-bounded source-target likelihood ratio: `1 ≤ B` and `ρ x ≤ B` for all `x`. -/
structure IsBoundedLR {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (ρ : X → ℝ) (B : ℝ) : Prop where
  hasLR : HasLikelihoodRatio P Q ρ
  one_le_bound : 1 ≤ B
  lr_le : ∀ x : X, ρ x ≤ B

/-- Characterization of `IsBoundedLR`. -/
theorem isBoundedLR_iff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (ρ : X → ℝ) (B : ℝ) :
    IsBoundedLR P Q ρ B ↔ HasLikelihoodRatio P Q ρ ∧ 1 ≤ B ∧ ∀ x : X, ρ x ≤ B := by
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- When `B = 1`, a `1`-bounded likelihood ratio between probability measures forces `P = Q`
(the regime without covariate shift). -/
theorem IsBoundedLR.eq_of_bound_eq_one {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsBoundedLR P Q ρ 1) :
    P = Q := by
  have hint : Integrable (fun x ↦ 1 - ρ x) P := (integrable_const 1).sub h.hasLR.integrable_lr
  have hnn : 0 ≤ᵐ[P] fun x ↦ 1 - ρ x :=
    Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (h.lr_le x)
  have hint_zero : ∫ x, (1 - ρ x) ∂P = 0 := by
    rw [integral_sub (integrable_const 1) h.hasLR.integrable_lr, integral_const, probReal_univ,
      smul_eq_mul, mul_one, h.hasLR.integral_lr_eq_one, sub_self]
  have hae_zero : (fun x ↦ 1 - ρ x) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint_zero
  have hae_one : (fun x ↦ ENNReal.ofReal (ρ x)) =ᵐ[P] 1 := by
    filter_upwards [hae_zero] with x hx
    have hρ1 : ρ x = 1 := by dsimp at hx; linarith
    simp [hρ1]
  rw [h.hasLR.target_eq_withDensity, withDensity_congr_ae hae_one, withDensity_one]

/-- Under a `B`-bounded likelihood ratio, target $L^2(Q)$ error is at most $B$ times source
$L^2(P)$ error whenever $(f - g)^2$ is $P$-integrable. -/
theorem IsBoundedLR.l2ErrorSq_le_mul {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} {B : ℝ} (h : IsBoundedLR P Q ρ B)
    {f g : X → ℝ} (hint : Integrable (fun x ↦ (f x - g x) ^ 2) P) :
    l2ErrorSq Q f g ≤ B * l2ErrorSq P f g := by
  rw [h.hasLR.l2ErrorSq_eq, l2ErrorSq_def, ← integral_const_mul]
  have hint_lhs : Integrable (fun x ↦ ρ x * (f x - g x) ^ 2) P := by
    refine (hint.const_mul B).mono'
      (h.hasLR.measurable_lr.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.hasLR.nonneg_lr x),
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (h.lr_le x) (sq_nonneg _)
  exact integral_mono hint_lhs (hint.const_mul B) fun x ↦
    mul_le_mul_of_nonneg_right (h.lr_le x) (sq_nonneg _)

/-- Second-moment ($\chi^2$) bounded source-target likelihood ratio: `1 ≤ V_sq` and
$\mathbb{E}_P[\rho(X)^2] \le V^2$. -/
structure IsMomentBoundedLR {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (ρ : X → ℝ) (V_sq : ℝ) : Prop where
  hasLR : HasLikelihoodRatio P Q ρ
  one_le_moment : 1 ≤ V_sq
  integrable_sq : Integrable (fun x ↦ ρ x ^ 2) P
  integral_sq_le : (∫ x, ρ x ^ 2 ∂P) ≤ V_sq

/-- Characterization of `IsMomentBoundedLR`. -/
theorem isMomentBoundedLR_iff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (ρ : X → ℝ) (V_sq : ℝ) :
    IsMomentBoundedLR P Q ρ V_sq ↔
      HasLikelihoodRatio P Q ρ ∧ 1 ≤ V_sq ∧
        Integrable (fun x ↦ ρ x ^ 2) P ∧ (∫ x, ρ x ^ 2 ∂P) ≤ V_sq := by
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every `B`-bounded likelihood ratio is `B`-moment bounded because
$\mathbb{E}_P[\rho(X)^2] = \mathbb{E}_Q[\rho(X)] \le B$. -/
theorem IsBoundedLR.isMomentBoundedLR {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} {B : ℝ} [IsProbabilityMeasure Q]
    (h : IsBoundedLR P Q ρ B) :
    IsMomentBoundedLR P Q ρ B := by
  have hint_sq : Integrable (fun x ↦ ρ x ^ 2) P := by
    refine (h.hasLR.integrable_lr.const_mul B).mono'
      (h.hasLR.measurable_lr.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (h.lr_le x) (h.hasLR.nonneg_lr x)
  refine ⟨h.hasLR, h.one_le_bound, hint_sq, ?_⟩
  calc ∫ x, ρ x ^ 2 ∂P
      ≤ ∫ x, B * ρ x ∂P :=
        integral_mono hint_sq (h.hasLR.integrable_lr.const_mul B) fun x ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (h.lr_le x) (h.hasLR.nonneg_lr x)
    _ = B := by rw [integral_const_mul, h.hasLR.integral_lr_eq_one, mul_one]

/-- Under `IsMomentBoundedLR P Q ρ V_sq`, the Pearson divergence satisfies
$(\chi^2(Q \,\|\, P)).\mathrm{toReal} \le V^2 - 1$. -/
theorem IsMomentBoundedLR.toReal_chiSqDiv_le {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} {V_sq : ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsMomentBoundedLR P Q ρ V_sq) :
    (InformationTheory.chiSqDiv Q P).toReal ≤ V_sq - 1 := by
  rw [h.hasLR.toReal_chiSqDiv_eq h.integrable_sq]
  linarith [h.integral_sq_le]

/-- Likelihood ratio truncated at threshold level `τ`: `ρ_τ(x) = ρ(x)` if `ρ(x) ≤ τ`, else `τ`. -/
def truncatedLR {X : Type*} (ρ : X → ℝ) (τ : ℝ) (x : X) : ℝ :=
  if ρ x ≤ τ then ρ x else τ

/-- Unapplied definitional formula for `truncatedLR`. -/
theorem truncatedLR_def {X : Type*} (ρ : X → ℝ) (τ : ℝ) :
    truncatedLR ρ τ = fun x ↦ if ρ x ≤ τ then ρ x else τ := by rfl

/-- Pointwise `if`-`then`-`else` formula for `truncatedLR`. -/
theorem truncatedLR_apply {X : Type*} (ρ : X → ℝ) (τ : ℝ) (x : X) :
    truncatedLR ρ τ x = if ρ x ≤ τ then ρ x else τ := by rfl

/-- `truncatedLR ρ τ x` equals `min (ρ x) τ`. -/
@[simp]
theorem truncatedLR_apply_eq_min {X : Type*} (ρ : X → ℝ) (τ : ℝ) (x : X) :
    truncatedLR ρ τ x = min (ρ x) τ := by
  rw [truncatedLR_apply, min_def]

/-- Nonnegativity of `truncatedLR` when `0 ≤ ρ x` and `0 ≤ τ`. -/
theorem truncatedLR_nonneg {X : Type*} {ρ : X → ℝ} {τ : ℝ} {x : X}
    (hρ : 0 ≤ ρ x) (hτ : 0 ≤ τ) :
    0 ≤ truncatedLR ρ τ x := by
  rw [truncatedLR_apply_eq_min]
  exact le_min hρ hτ

/-- `truncatedLR ρ τ x` never exceeds the truncation level `τ`. -/
theorem truncatedLR_le_level {X : Type*} (ρ : X → ℝ) (τ : ℝ) (x : X) :
    truncatedLR ρ τ x ≤ τ := by
  rw [truncatedLR_apply_eq_min]
  exact min_le_right _ _

/-- `truncatedLR ρ τ x` never exceeds the untruncated ratio `ρ x`. -/
theorem truncatedLR_le_self {X : Type*} (ρ : X → ℝ) (τ : ℝ) (x : X) :
    truncatedLR ρ τ x ≤ ρ x := by
  rw [truncatedLR_apply_eq_min]
  exact min_le_left _ _

/-- Measurability of `truncatedLR ρ τ` from measurability of `ρ`. -/
theorem measurable_truncatedLR {X : Type*} [MeasurableSpace X] {ρ : X → ℝ}
    (hρ : Measurable ρ) (τ : ℝ) :
    Measurable (truncatedLR ρ τ) := by
  have h : truncatedLR ρ τ = fun x ↦ min (ρ x) τ := by ext x; simp
  rw [h]
  exact hρ.min measurable_const

/-- Square-integrability of `truncatedLR ρ τ` under `IsMomentBoundedLR` for `0 ≤ τ`. -/
theorem IsMomentBoundedLR.integrable_truncatedLR_sq {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} {V_sq τ : ℝ} (h : IsMomentBoundedLR P Q ρ V_sq)
    (hτ : 0 ≤ τ) :
    Integrable (fun x ↦ (truncatedLR ρ τ x) ^ 2) P := by
  refine h.integrable_sq.mono'
    (((measurable_truncatedLR h.hasLR.measurable_lr τ).pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (truncatedLR_nonneg (h.hasLR.nonneg_lr x) hτ) (truncatedLR_le_self ρ τ x) 2

/-- Under `IsMomentBoundedLR P Q ρ V_sq` and `0 ≤ τ`, the second moment of `truncatedLR ρ τ`
is at most `V_sq`. -/
theorem IsMomentBoundedLR.integral_truncatedLR_sq_le {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {ρ : X → ℝ} {V_sq τ : ℝ} (h : IsMomentBoundedLR P Q ρ V_sq)
    (hτ : 0 ≤ τ) :
    (∫ x, (truncatedLR ρ τ x) ^ 2 ∂P) ≤ V_sq := by
  refine (integral_mono (h.integrable_truncatedLR_sq hτ) h.integrable_sq fun x ↦ ?_).trans
    h.integral_sq_le
  exact pow_le_pow_left₀ (truncatedLR_nonneg (h.hasLR.nonneg_lr x) hτ) (truncatedLR_le_self ρ τ x) 2

/-! ### 3. Sub-Gaussian Regression Observation Model -/

/-- Sample response vector $y_i = f^*(x_i) + w_i$ for $i \in \{0, \dots, n - 1\}$. -/
def obsResponse {X : Type*} {n : ℕ} (f_star : X → ℝ) (x : Fin n → X) (w : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ f_star (x i) + w i

/-- Unapplied definitional formula for `obsResponse`. -/
theorem obsResponse_def {X : Type*} {n : ℕ} (f_star : X → ℝ) :
    obsResponse (n := n) f_star = fun x w i ↦ f_star (x i) + w i := by rfl

/-- Coordinatewise formula for `obsResponse`. -/
@[simp]
theorem obsResponse_apply {X : Type*} {n : ℕ} (f_star : X → ℝ)
    (x : Fin n → X) (w : Fin n → ℝ) (i : Fin n) :
    obsResponse f_star x w i = f_star (x i) + w i := by rfl

/-- Joint measurability of `(x, w) ↦ obsResponse f_star x w` when `f_star` is measurable. -/
theorem measurable_obsResponse {X : Type*} [MeasurableSpace X] {n : ℕ} {f_star : X → ℝ}
    (hf : Measurable f_star) :
    Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ obsResponse f_star xw.1 xw.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h1 : Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ f_star (xw.1 i)) :=
    hf.comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ xw.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact measurable_add.comp (h1.prodMk h2)

/-- Conditional Markov kernel generating independent noise coordinates $w_i \sim \kappa_w(x_i)$
given a covariate sample $x = (x_0, \dots, x_{n-1}) \in X^n$. -/
def noiseSampleKernel {X : Type*} [MeasurableSpace X]
    (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] :
    ∀ n : ℕ, Kernel (Fin n → X) (Fin n → ℝ)
  | 0 => Kernel.const (Fin 0 → X) (Measure.pi fun _ : Fin 0 ↦ Measure.dirac (0 : ℝ))
  | n + 1 =>
    ((κ_w.comap (fun x : Fin (n + 1) → X ↦ x 0) (measurable_pi_apply 0)) ×ₖ
      ((noiseSampleKernel κ_w n).comap (fun x : Fin (n + 1) → X ↦ Fin.tail x)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm

/-- `noiseSampleKernel κ_w n` is a Markov kernel for every sample size `n`. -/
instance instIsMarkovKernelNoiseSampleKernel {X : Type*} [MeasurableSpace X]
    (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (n : ℕ) :
    IsMarkovKernel (noiseSampleKernel κ_w n) := by
  induction n with
  | zero =>
    dsimp [noiseSampleKernel]
    infer_instance
  | succ n ih =>
    dsimp [noiseSampleKernel]
    exact Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurable

/-- Pointwise evaluation of `noiseSampleKernel κ_w n` at `x : Fin n → X` is the product measure
`Measure.pi (fun i ↦ κ_w (x i))`. -/
@[simp]
theorem noiseSampleKernel_apply {X : Type*} [MeasurableSpace X]
    (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] {n : ℕ} (x : Fin n → X) :
    noiseSampleKernel κ_w n x = Measure.pi (fun i : Fin n ↦ κ_w (x i)) := by
  induction n with
  | zero =>
    change Kernel.const (Fin 0 → X) (Measure.pi fun _ : Fin 0 ↦ Measure.dirac (0 : ℝ)) x = _
    rw [Kernel.const_apply]
    ext s _hs
    by_cases h0 : (default : Fin 0 → ℝ) ∈ s
    · have huniv : s = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ Subsingleton.elim default z ▸ h0
      rw [huniv, measure_univ, measure_univ]
    · have hemp : s = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz ↦ h0 (Subsingleton.elim z default ▸ hz)
      rw [hemp, measure_empty, measure_empty]
  | succ n ih =>
    have hmk : IsMarkovKernel (noiseSampleKernel κ_w n) :=
      instIsMarkovKernelNoiseSampleKernel κ_w n
    dsimp [noiseSampleKernel]
    rw [Kernel.map_apply _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurable,
      Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply, ih (Fin.tail x)]
    have hmp := (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ κ_w (x i)) 0).symm
    simpa [Fin.tail] using hmp.map_eq

/-- Joint sample distribution of `(x, w) ∈ (Fin n → X) × (Fin n → ℝ)` where `x_i ~ P` i.i.d. and
conditionally on `x`, `w_i ~ κ_w (x_i)` independently across `i`. -/
def sampleMeasure {X : Type*} [MeasurableSpace X]
    (P : Measure X) (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (n : ℕ) :
    Measure ((Fin n → X) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ noiseSampleKernel κ_w n

/-- Definitional formula for `sampleMeasure`. -/
theorem sampleMeasure_def {X : Type*} [MeasurableSpace X]
    (P : Measure X) (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (n : ℕ) :
    sampleMeasure P κ_w n = (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ noiseSampleKernel κ_w n := by rfl

/-- When `P` is a probability measure, `sampleMeasure P κ_w n` is a probability measure. -/
instance instIsProbabilityMeasureSampleMeasure {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure P κ_w n) := by
  rw [sampleMeasure_def]
  infer_instance

/-- First marginal of `sampleMeasure P κ_w n` is the i.i.d. covariate product measure `P^n`. -/
@[simp]
theorem sampleMeasure_fst {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (n : ℕ) :
    (sampleMeasure P κ_w n).fst = Measure.pi fun _ : Fin n ↦ P := by
  rw [sampleMeasure_def, Measure.fst_compProd]

/-- Disintegration of `sampleMeasure` on measurable events as an iterated Lebesgue integral. -/
theorem sampleMeasure_apply_eq_lintegral {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (n : ℕ)
    {E : Set ((Fin n → X) × (Fin n → ℝ))} (hE : MeasurableSet E) :
    sampleMeasure P κ_w n E =
      ∫⁻ x, (Measure.pi fun i : Fin n ↦ κ_w (x i)) (Prod.mk x ⁻¹' E)
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
  rw [sampleMeasure_def, Measure.compProd_apply hE]
  refine lintegral_congr fun x ↦ ?_
  rw [noiseSampleKernel_apply]

/-- Bochner Fubini disintegration for `sampleMeasure P κ_w n`. -/
theorem integral_sampleMeasure {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → X) × (Fin n → ℝ) → E} (hg : Integrable g (sampleMeasure P κ_w n)) :
    ∫ xw, g xw ∂(sampleMeasure P κ_w n) =
      ∫ x, ∫ w, g (x, w) ∂(Measure.pi fun i : Fin n ↦ κ_w (x i))
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
  rw [sampleMeasure_def, Measure.integral_compProd hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [noiseSampleKernel_apply]

/-- Conditional good-event union bound for `sampleMeasure`: if `E_x` fails on covariates with
probability at most `δ₁`, and for every `x ∈ E_x` the joint event `E` fails conditionally on `x`
with probability at most `δ₂`, then `E` fails with probability at most `δ₁ + δ₂` and holds with
probability at least `1 - δ₁ - δ₂`. -/
theorem measureReal_sampleMeasure_le_of_cond_and_event {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (n : ℕ)
    {E_x : Set (Fin n → X)} (hEx : MeasurableSet E_x)
    {E : Set ((Fin n → X) × (Fin n → ℝ))} (hE : MeasurableSet E)
    {δ₁ δ₂ : ℝ} (_hδ₁_nn : 0 ≤ δ₁) (hδ₂_nn : 0 ≤ δ₂)
    (hcov : (Measure.pi fun _ : Fin n ↦ P).real E_xᶜ ≤ δ₁)
    (hcond : ∀ x ∈ E_x, (Measure.pi fun i : Fin n ↦ κ_w (x i)).real (Prod.mk x ⁻¹' Eᶜ) ≤ δ₂) :
    (sampleMeasure P κ_w n).real Eᶜ ≤ δ₁ + δ₂ ∧
      1 - δ₁ - δ₂ ≤ (sampleMeasure P κ_w n).real E := by
  have hprob_sm : IsProbabilityMeasure (sampleMeasure P κ_w n) :=
    instIsProbabilityMeasureSampleMeasure P κ_w n
  set Pn := Measure.pi fun _ : Fin n ↦ P
  have h1 : ∫⁻ x in E_xᶜ, (Measure.pi fun i : Fin n ↦ κ_w (x i)) (Prod.mk x ⁻¹' Eᶜ) ∂Pn ≤
      Pn E_xᶜ := by
    calc ∫⁻ x in E_xᶜ, (Measure.pi fun i : Fin n ↦ κ_w (x i)) (Prod.mk x ⁻¹' Eᶜ) ∂Pn
        ≤ ∫⁻ _ in E_xᶜ, (1 : ℝ≥0∞) ∂Pn := lintegral_mono fun _ ↦ prob_le_one
      _ = Pn E_xᶜ := by simp
  have h2 : ∫⁻ x in E_x, (Measure.pi fun i : Fin n ↦ κ_w (x i)) (Prod.mk x ⁻¹' Eᶜ) ∂Pn ≤
      ENNReal.ofReal δ₂ := by
    calc ∫⁻ x in E_x, (Measure.pi fun i : Fin n ↦ κ_w (x i)) (Prod.mk x ⁻¹' Eᶜ) ∂Pn
        ≤ ∫⁻ _ in E_x, ENNReal.ofReal δ₂ ∂Pn := by
          refine setLIntegral_mono' hEx fun x hx ↦ ?_
          have hc := hcond x hx
          rw [Measure.real] at hc
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ₂_nn).mpr hc
      _ ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal δ₂ ∂Pn := lintegral_mono_set (Set.subset_univ _)
      _ = ENNReal.ofReal δ₂ := by simp
  have hcomp : sampleMeasure P κ_w n Eᶜ ≤ Pn E_xᶜ + ENNReal.ofReal δ₂ := by
    rw [sampleMeasure_apply_eq_lintegral P κ_w n hE.compl, ← lintegral_add_compl _ hEx, add_comm]
    exact add_le_add h1 h2
  have hcompl_le : (sampleMeasure P κ_w n).real Eᶜ ≤ δ₁ + δ₂ := by
    rw [Measure.real]
    have hfin : Pn E_xᶜ + ENNReal.ofReal δ₂ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    calc (sampleMeasure P κ_w n Eᶜ).toReal
        ≤ (Pn E_xᶜ + ENNReal.ofReal δ₂).toReal := ENNReal.toReal_mono hfin hcomp
      _ = Pn.real E_xᶜ + δ₂ := by
          rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, Measure.real,
            ENNReal.toReal_ofReal hδ₂_nn]
      _ ≤ δ₁ + δ₂ := by linarith
  refine ⟨hcompl_le, ?_⟩
  have hprob := probReal_compl_eq_one_sub (μ := sampleMeasure P κ_w n) hE
  linarith

/-- Conditional observation noise kernel with sub-Gaussian variance proxy $\sigma^2$:
$\sigma \ge 0$ and for every covariate $x \in X$, $\kappa_w(x)$ has $\sigma^2$-sub-Gaussian MGF. -/
structure IsSubgaussianNoiseKernel {X : Type*} [MeasurableSpace X]
    (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (σ : ℝ) : Prop where
  sigma_nonneg : 0 ≤ σ
  subgaussian : ∀ x : X, HasSubgaussianMGF id (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (κ_w x)

/-- Characterization of `IsSubgaussianNoiseKernel`. -/
theorem isSubgaussianNoiseKernel_iff {X : Type*} [MeasurableSpace X]
    (κ_w : Kernel X ℝ) [IsMarkovKernel κ_w] (σ : ℝ) :
    IsSubgaussianNoiseKernel κ_w σ ↔
      0 ≤ σ ∧ ∀ x : X, HasSubgaussianMGF id (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (κ_w x) := by
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every $L^p$ moment of `κ_w x` is finite under `IsSubgaussianNoiseKernel`. -/
theorem IsSubgaussianNoiseKernel.memLp_id {X : Type*} [MeasurableSpace X]
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ}
    (h : IsSubgaussianNoiseKernel κ_w σ) (x : X) (p : ℝ≥0) :
    MemLp id p (κ_w x) :=
  (h.subgaussian x).memLp p

private lemma integral_nonpos_of_hasSubgaussianMGF {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℝ → ℝ} {c : ℝ≥0} (hsub : HasSubgaussianMGF X c μ) :
    ∫ w, X w ∂μ ≤ 0 := by
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    simp [hsub.integrableExpSet_eq_univ]
  have hd : HasDerivAt (cgf X μ) (∫ w, X w ∂μ) 0 := by
    have hd0 := (analyticAt_cgf h0_mem).differentiableAt.hasDerivAt
    rwa [deriv_cgf_zero h0_mem, probReal_univ, div_one] at hd0
  have hc0 : cgf X μ 0 = 0 := by simp
  set s : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hs0 : Filter.Tendsto s Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hs_tendsto : Filter.Tendsto s Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs0
      (Filter.Eventually.of_forall fun n ↦ ne_of_gt (by dsimp [s]; positivity))
  have htend_lhs : Filter.Tendsto
      (fun n : ℕ ↦ (s n)⁻¹ • (cgf X μ (0 + s n) - cgf X μ 0))
      Filter.atTop (𝓝 (∫ w, X w ∂μ)) :=
    hd.tendsto_slope_zero.comp hs_tendsto
  have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ (c : ℝ) * s n / 2) Filter.atTop (𝓝 0) := by
    simpa using (hs0.const_mul (c : ℝ)).div_const 2
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have ht : 0 < s n := by dsimp [s]; positivity
  rw [zero_add, hc0, sub_zero, smul_eq_mul, inv_mul_le_iff₀ ht]
  have hle := hsub.cgf_le (s n)
  linarith [show s n * ((c : ℝ) * s n / 2) = (c : ℝ) * (s n) ^ 2 / 2 by ring]

/-- A sub-Gaussian noise kernel has conditional mean zero at every covariate `x : X`. -/
theorem IsSubgaussianNoiseKernel.integral_eq_zero {X : Type*} [MeasurableSpace X]
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ}
    (h : IsSubgaussianNoiseKernel κ_w σ) (x : X) :
    ∫ w, w ∂(κ_w x) = 0 := by
  have h1 : ∫ w, w ∂(κ_w x) ≤ 0 := integral_nonpos_of_hasSubgaussianMGF (h.subgaussian x)
  have h2 : ∫ w, (-w) ∂(κ_w x) ≤ 0 := integral_nonpos_of_hasSubgaussianMGF (h.subgaussian x).neg
  rw [integral_neg] at h2
  linarith

/-- A sub-Gaussian noise kernel has conditional second moment at most $\sigma^2$ at every
`x : X`. -/
theorem IsSubgaussianNoiseKernel.integral_sq_le {X : Type*} [MeasurableSpace X]
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ}
    (h : IsSubgaussianNoiseKernel κ_w σ) (x : X) :
    ∫ w, w ^ 2 ∂(κ_w x) ≤ σ ^ 2 := by
  have hsub := h.subgaussian x
  have huniv : interior (integrableExpSet id (κ_w x)) = Set.univ := by
    simp [hsub.integrableExpSet_eq_univ]
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id (κ_w x)) := by simp [huniv]
  have hmean : (κ_w x)[id] = 0 := h.integral_eq_zero x
  have h2_zero : iteratedDeriv 2 (cgf id (κ_w x)) 0 = ∫ w, w ^ 2 ∂(κ_w x) := by
    rw [iteratedDeriv_two_cgf h0_mem, deriv_cgf_zero h0_mem, hmean, zero_div]
    have hmgf0 : mgf id (κ_w x) 0 = 1 := by simp
    rw [hmgf0, div_one]
    simp
  rw [← h2_zero]
  have hcont : ContinuousAt (iteratedDeriv 2 (cgf id (κ_w x))) 0 := by
    have heq : iteratedDeriv 2 (cgf id (κ_w x)) = fun v ↦
        iteratedDeriv 2 (mgf id (κ_w x)) v / mgf id (κ_w x) v -
          (iteratedDeriv 1 (mgf id (κ_w x)) v / mgf id (κ_w x) v) ^ 2 := by
      ext v
      have hv : v ∈ interior (integrableExpSet id (κ_w x)) := by simp [huniv]
      rw [iteratedDeriv_two_cgf hv, deriv_cgf hv, iteratedDeriv_mgf hv 2, iteratedDeriv_mgf hv 1]
      simp only [pow_one, id_eq]
    rw [heq]
    have hc2 : ContinuousAt (iteratedDeriv 2 (mgf id (κ_w x))) 0 :=
      (analyticAt_iteratedDeriv_mgf h0_mem 2).continuousAt
    have hc1 : ContinuousAt (iteratedDeriv 1 (mgf id (κ_w x))) 0 :=
      (analyticAt_iteratedDeriv_mgf h0_mem 1).continuousAt
    have hc0 : ContinuousAt (mgf id (κ_w x)) 0 := (analyticAt_mgf h0_mem).continuousAt
    have hmgf0_ne : mgf id (κ_w x) 0 ≠ 0 := by
      rw [mgf_zero]
      exact one_ne_zero
    exact (hc2.div hc0 hmgf0_ne).sub ((hc1.div hc0 hmgf0_ne).pow 2)
  have hex (n : ℕ) : ∃ u ∈ Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ)),
      iteratedDeriv 2 (cgf id (κ_w x)) u ≤ σ ^ 2 := by
    set t : ℝ := 1 / (n + 1 : ℝ)
    have ht : 0 < t := by positivity
    obtain ⟨u, hu, heq⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht hmean (by simp [huniv])
    refine ⟨u, hu, ?_⟩
    have hle := hsub.cgf_le t
    rw [NNReal.coe_mk] at hle
    rw [heq] at hle
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    nlinarith
  choose u hu_mem hu_le using hex
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun n ↦ (hu_mem n).1.le) (fun n ↦ (hu_mem n).2.le)
  exact le_of_tendsto_of_tendsto (hcont.tendsto.comp hu_tendsto) tendsto_const_nhds
    (Filter.Eventually.of_forall hu_le)

/-- Fourth-moment bound $\mathbb{E}[w^4 \mid X = x] \le 48 \sigma^4$ for a sub-Gaussian noise
kernel. -/
theorem IsSubgaussianNoiseKernel.integral_pow_four_le {X : Type*} [MeasurableSpace X]
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ}
    (h : IsSubgaussianNoiseKernel κ_w σ) (x : X) :
    ∫ w, w ^ 4 ∂(κ_w x) ≤ 48 * σ ^ 4 := by
  have hsub := h.subgaussian x
  rcases h.sigma_nonneg.eq_or_lt with rfl | hσ
  · have h0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by ext; simp
    rw [h0] at hsub
    have hae : (id : ℝ → ℝ) =ᵐ[κ_w x] 0 := hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae4 : (fun w : ℝ ↦ w ^ 4) =ᵐ[κ_w x] 0 := by
      filter_upwards [hae] with w hw
      change w = 0 at hw
      simp [hw]
    simp [integral_congr_ae hae4]
  · set t : ℝ := 2 / σ
    have ht : 0 < t := by positivity
    have hpt (w : ℝ) : (t * w) ^ 4 / 24 ≤ Real.exp (t * w) + Real.exp ((-t) * w) := by
      have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg (t * w)) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        zero_add] at hsum
      have habs4 : |t * w| ^ 4 / 24 ≤ Real.exp |t * w| := by
        have hpos1 : 0 ≤ |t * w| := abs_nonneg _
        have hpos2 : 0 ≤ |t * w| ^ 2 / 2 := by positivity
        have hpos3 : 0 ≤ |t * w| ^ 3 / 6 := by positivity
        have hfac : (Nat.succ 3 * (Nat.succ 2 * (Nat.succ 1 * 1)) : ℕ) = 24 := rfl
        push_cast [hfac] at hsum
        linarith
      have hexp_le : Real.exp |t * w| ≤ Real.exp (t * w) + Real.exp ((-t) * w) := by
        rcases le_total 0 (t * w) with htw | htw
        · rw [abs_of_nonneg htw]; linarith [Real.exp_pos ((-t) * w)]
        · rw [abs_of_nonpos htw, show -(t * w) = (-t) * w by ring]
          linarith [Real.exp_pos (t * w)]
      have hsq4 : |t * w| ^ 4 = (t * w) ^ 4 := by
        calc |t * w| ^ 4 = (|t * w| ^ 2) ^ 2 := by ring
          _ = ((t * w) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (t * w) ^ 4 := by ring
      linarith
    have hint_pos : Integrable (fun w : ℝ ↦ Real.exp (t * w)) (κ_w x) :=
      hsub.integrable_exp_mul t
    have hint_neg : Integrable (fun w : ℝ ↦ Real.exp ((-t) * w)) (κ_w x) :=
      hsub.integrable_exp_mul (-t)
    have hint_lhs : Integrable (fun w : ℝ ↦ (t * w) ^ 4 / 24) (κ_w x) := by
      refine (hint_pos.add hint_neg).mono' (by fun_prop) ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt w
    have hmono : ∫ w, (t * w) ^ 4 / 24 ∂(κ_w x) ≤
        (∫ w, Real.exp (t * w) ∂(κ_w x)) + ∫ w, Real.exp ((-t) * w) ∂(κ_w x) := by
      rw [← integral_add hint_pos hint_neg]
      exact integral_mono hint_lhs (hint_pos.add hint_neg) hpt
    rw [show (fun w : ℝ ↦ (t * w) ^ 4 / 24) = fun w ↦ (t ^ 4 / 24) * w ^ 4 by ext w; ring,
      integral_const_mul] at hmono
    have hmgf_pos : ∫ w, Real.exp (t * w) ∂(κ_w x) ≤ Real.exp 2 := by
      have h1 := hsub.mgf_le t
      rw [mgf, NNReal.coe_mk] at h1
      simpa only [id_eq] using h1.trans_eq (by congr 1; dsimp [t]; field_simp)
    have hmgf_neg : ∫ w, Real.exp ((-t) * w) ∂(κ_w x) ≤ Real.exp 2 := by
      have h1 := hsub.mgf_le (-t)
      rw [mgf, NNReal.coe_mk] at h1
      simpa only [id_eq] using h1.trans_eq (by congr 1; dsimp [t]; field_simp)
    have he2 : Real.exp 2 ≤ 16 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have he_half : Real.exp (1 / 2) ≤ 2 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc Real.exp 2 = (Real.exp (1 / 2)) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le he_half 4
        _ = 16 := by norm_num
    have ht4 : t ^ 4 / 24 = 2 / (3 * σ ^ 4) := by
      dsimp [t]; field_simp; ring
    rw [ht4] at hmono
    have hbound : 2 / (3 * σ ^ 4) * ∫ w, w ^ 4 ∂(κ_w x) ≤ 32 := by linarith
    have hσ4 : 0 < σ ^ 4 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hbound
    linarith

/-- Conditional on any covariate sample `x : Fin n → X`, the coordinate projections
`w ↦ w i` are mutually independent under `Measure.pi (fun j ↦ κ_w (x j))`. -/
theorem IsSubgaussianNoiseKernel.iIndepFun_coord {X : Type*} [MeasurableSpace X]
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ}
    (_h : IsSubgaussianNoiseKernel κ_w σ) {n : ℕ} (x : Fin n → X) :
    iIndepFun (fun (i : Fin n) (w : Fin n → ℝ) ↦ w i)
      (Measure.pi fun j : Fin n ↦ κ_w (x j)) :=
  iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Conditional on any covariate sample `x : Fin n → X`, each noise coordinate `w ↦ w i` has
`σ ^ 2`-sub-Gaussian MGF under `Measure.pi (fun j ↦ κ_w (x j))`. -/
theorem IsSubgaussianNoiseKernel.hasSubgaussianMGF_coord {X : Type*} [MeasurableSpace X]
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ}
    (h : IsSubgaussianNoiseKernel κ_w σ) {n : ℕ} (x : Fin n → X) (i : Fin n) :
    HasSubgaussianMGF (fun w : Fin n → ℝ ↦ w i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
      (Measure.pi fun j : Fin n ↦ κ_w (x j)) := by
  have hmp := measurePreserving_eval (fun j : Fin n ↦ κ_w (x j)) i
  have hid := h.subgaussian (x i)
  rw [← hmp.map_eq] at hid
  exact HasSubgaussianMGF.of_map (μ := Measure.pi fun j : Fin n ↦ κ_w (x j))
    (Y := Function.eval i) (X := id) (measurable_pi_apply i).aemeasurable hid

/-- Homoscedastic Gaussian noise `Kernel.const X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)` satisfies
`IsSubgaussianNoiseKernel` with parameter `σ`. -/
theorem isSubgaussianNoiseKernel_const_gaussianReal {X : Type*} [MeasurableSpace X]
    {σ : ℝ} (hσ : 0 ≤ σ) :
    IsSubgaussianNoiseKernel
      (Kernel.const X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) σ := by
  refine ⟨hσ, fun x ↦ ?_⟩
  rw [Kernel.const_apply]
  exact ⟨fun t ↦ by
      simpa using integrable_exp_mul_gaussianReal (μ := 0)
        (v := NNReal.mk (σ ^ 2) (sq_nonneg σ)) t,
    fun t ↦ by simp [mgf_id_gaussianReal]⟩

/-! ### 4. RKHS Estimators and Kernel Boundedness Conditions -/

/-- Unweighted kernel ridge regression estimator minimizing
$\frac{1}{n} \sum_{i=1}^n (f(x_i) - y_i)^2 + \lambda \|f\|_{\mathcal{H}}^2$. -/
def unweightedKRR (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) : H :=
  RKHS.krrEstimator H x y hlam

/-- `unweightedKRR` coincides with `RKHS.krrEstimator`. -/
@[simp]
theorem unweightedKRR_eq_krrEstimator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    unweightedKRR H x y hlam = RKHS.krrEstimator H x y hlam := by rfl

/-- `unweightedKRR` minimizes `RKHS.krrObjective H x y lam` over `H`. -/
theorem isLeast_unweightedKRR (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (RKHS.krrObjective H x y lam))
      (RKHS.krrObjective H x y lam (unweightedKRR H x y hlam)) :=
  RKHS.isLeast_krrObjective H x y hlam

/-- Untruncated likelihood-reweighted kernel ridge regression estimator minimizing
$\frac{1}{n} \sum_{i=1}^n \rho(x_i) (f(x_i) - y_i)^2 + \lambda \|f\|_{\mathcal{H}}^2$. -/
def untruncatedReweightedKRR (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) : H :=
  RKHS.weightedKrrEstimator H (fun i ↦ ρ (x i)) (fun i ↦ hρ (x i)) x y hlam

/-- Definitional formula for `untruncatedReweightedKRR`. -/
theorem untruncatedReweightedKRR_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    untruncatedReweightedKRR H ρ hρ x y hlam =
      RKHS.weightedKrrEstimator H (fun i ↦ ρ (x i)) (fun i ↦ hρ (x i)) x y hlam := by rfl

/-- `untruncatedReweightedKRR` minimizes `RKHS.weightedKrrObjective` with weights `i ↦ ρ (x i)`. -/
theorem isLeast_untruncatedReweightedKRR (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (RKHS.weightedKrrObjective H (fun i ↦ ρ (x i)) x y lam))
      (RKHS.weightedKrrObjective H (fun i ↦ ρ (x i)) x y lam
        (untruncatedReweightedKRR H ρ hρ x y hlam)) :=
  RKHS.isLeast_weightedKrrObjective H (fun i ↦ ρ (x i)) (fun i ↦ hρ (x i)) x y hlam

/-- Truncated importance-reweighted kernel ridge regression estimator minimizing
$\frac{1}{n} \sum_{i=1}^n \rho_\tau(x_i) (f(x_i) - y_i)^2 + \lambda \|f\|_{\mathcal{H}}^2$. -/
def reweightedKRR (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) : H :=
  RKHS.weightedKrrEstimator H (fun i ↦ truncatedLR ρ τ (x i))
    (fun i ↦ truncatedLR_nonneg (hρ (x i)) hτ) x y hlam

/-- Definitional formula for `reweightedKRR`. -/
theorem reweightedKRR_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    reweightedKRR H ρ hρ hτ x y hlam =
      RKHS.weightedKrrEstimator H (fun i ↦ truncatedLR ρ τ (x i))
        (fun i ↦ truncatedLR_nonneg (hρ (x i)) hτ) x y hlam := by rfl

/-- `reweightedKRR` minimizes `RKHS.weightedKrrObjective` with truncated weights
`i ↦ truncatedLR ρ τ (x i)`. -/
theorem isLeast_reweightedKRR (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (RKHS.weightedKrrObjective H (fun i ↦ truncatedLR ρ τ (x i)) x y lam))
      (RKHS.weightedKrrObjective H (fun i ↦ truncatedLR ρ τ (x i)) x y lam
        (reweightedKRR H ρ hρ hτ x y hlam)) :=
  RKHS.isLeast_weightedKrrObjective H (fun i ↦ truncatedLR ρ τ (x i))
    (fun i ↦ truncatedLR_nonneg (hρ (x i)) hτ) x y hlam

/-- Unregularized empirical squared-loss objective $\frac{1}{n} \sum_{i=1}^n (f(x_i) - y_i)^2$. -/
def ermObjective (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (f : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i) - y i) ^ 2

/-- Unapplied definitional formula for `ermObjective`. -/
theorem ermObjective_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) :
    ermObjective H x y = fun f : H ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i) - y i) ^ 2 := by rfl

/-- Pointwise formula for `ermObjective`. -/
@[simp]
theorem ermObjective_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (f : H) :
    ermObjective H x y f = (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i) - y i) ^ 2 := by rfl

/-- `ermObjective H x y f` agrees with `RKHS.krrObjective H x y 0 f`. -/
theorem ermObjective_eq_krrObjective_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ}
    (x : Fin n → X) (y : Fin n → ℝ) (f : H) :
    ermObjective H x y f = RKHS.krrObjective H x y 0 f := by
  rw [ermObjective_apply, RKHS.krrObjective_def, zero_mul, add_zero]
  simp [Real.norm_eq_abs, sq_abs]

/-- Predicate that `f_hat` minimizes `ermObjective H x y` over the closed RKHS ball of
radius `R`. -/
def IsConstrainedERM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] (R : ℝ) {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (f_hat : H) : Prop :=
  f_hat ∈ Metric.closedBall (0 : H) R ∧
    IsMinOn (ermObjective H x y) (Metric.closedBall (0 : H) R) f_hat

/-- Characterization of `IsConstrainedERM`. -/
theorem isConstrainedERM_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] (R : ℝ) {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (f_hat : H) :
    IsConstrainedERM H R x y f_hat ↔
      ‖f_hat‖ ≤ R ∧
        ∀ f : H, ‖f‖ ≤ R → ermObjective H x y f_hat ≤ ermObjective H x y f := by
  simp [IsConstrainedERM, IsMinOn, IsMinFilter, Metric.mem_closedBall, dist_zero_right]

/-- Existence of a constrained empirical risk minimizer in `Metric.closedBall (0 : H) R` for any
complete RKHS `H` and radius `0 ≤ R`, proved via finite-dimensional compactness of the sample
span `RKHS.sampleSubspace H x` and orthogonal projection `RKHS.sampleProj H x`. -/
theorem exists_isConstrainedERM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (x : Fin n → X) (y : Fin n → ℝ) :
    ∃ f_hat : H, IsConstrainedERM H R x y f_hat := by
  let S := RKHS.sampleSubspace H x
  let B_S : Set S := Metric.closedBall (0 : S) R
  have hcomp : IsCompact B_S := isCompact_closedBall (0 : S) R
  have hne : B_S.Nonempty := ⟨0, Metric.mem_closedBall_self hR⟩
  have hcont_sum : ∀ s : Finset (Fin n),
      Continuous (fun g : S ↦ ∑ i ∈ s, ((g : H) (x i) - y i) ^ 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      have hi : Continuous (fun g : S ↦ ((g : H) (x i) - y i) ^ 2) :=
        ((continuous_pow 2).comp (continuous_sub_right (y i))).comp
          ((RKHS.continuous_eval_const (x i)).comp continuous_subtype_val)
      have hadd : Continuous (fun g : S ↦
          ((g : H) (x i) - y i) ^ 2 + ∑ j ∈ s, ((g : H) (x j) - y j) ^ 2) :=
        continuous_add.comp (hi.prodMk ih)
      exact hadd
  have hcont : ContinuousOn (fun g : S ↦ ermObjective H x y (g : H)) B_S :=
    (continuous_mul.comp (continuous_const.prodMk (hcont_sum Finset.univ))).continuousOn
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨(g₀ : H), (isConstrainedERM_iff H R x y (g₀ : H)).mpr ⟨?_, fun f hf ↦ ?_⟩⟩
  · simpa [B_S, Metric.mem_closedBall, dist_zero_right] using hg₀_mem
  · let p : S := ⟨RKHS.sampleProj H x f, RKHS.sampleProj_mem x f⟩
    have hp_mem : p ∈ B_S := by
      simp only [B_S, Metric.mem_closedBall, dist_zero_right, p]
      exact (RKHS.norm_sampleProj_le x f).trans hf
    have hp_obj : ermObjective H x y (p : H) = ermObjective H x y f := by
      simp [ermObjective_apply, p, RKHS.sampleProj_apply_sample]
    exact (hg₀_min hp_mem).trans_eq hp_obj

/-- Uniform $\kappa$-boundedness of the reproducing kernel diagonal:
$\kappa > 0$ and $\sup_{x \in X} K(x, x) \le \kappa^2$. -/
structure IsKappaBoundedKernel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] (κ : ℝ) : Prop where
  kappa_pos : 0 < κ
  kernel_diag_le : ∀ x : X, RKHS.kernel H x x 1 ≤ κ ^ 2

/-- Characterization of `IsKappaBoundedKernel`. -/
theorem isKappaBoundedKernel_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] (κ : ℝ) :
    IsKappaBoundedKernel H κ ↔ 0 < κ ∧ ∀ x : X, RKHS.kernel H x x 1 ≤ κ ^ 2 := by
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Under `IsKappaBoundedKernel H κ`, every kernel section satisfies `‖kerFun H x 1‖ ≤ κ`. -/
theorem IsKappaBoundedKernel.norm_kerFun_one_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {κ : ℝ}
    (h : IsKappaBoundedKernel H κ) (x : X) :
    ‖RKHS.kerFun H x 1‖ ≤ κ := by
  have hsq : ‖RKHS.kerFun H x 1‖ ^ 2 ≤ κ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← RKHS.kernel_inner, RCLike.inner_apply, conj_trivial,
      one_mul]
    exact h.kernel_diag_le x
  nlinarith [norm_nonneg (RKHS.kerFun H x 1), h.kappa_pos]

/-- Under `IsKappaBoundedKernel H κ`, the evaluation functional satisfies `‖kerFun H x‖ ≤ κ`. -/
theorem IsKappaBoundedKernel.norm_kerFun_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {κ : ℝ}
    (h : IsKappaBoundedKernel H κ) (x : X) :
    ‖RKHS.kerFun H x‖ ≤ κ := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.kappa_pos.le fun v ↦ ?_
  have hv : v = v • (1 : ℝ) := by simp
  conv_lhs => rw [hv]
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.norm_kerFun_one_le x) (abs_nonneg v)

/-- Reproducing Cauchy-Schwarz bound `|f x| ≤ κ * ‖f‖` under `IsKappaBoundedKernel H κ`. -/
theorem IsKappaBoundedKernel.abs_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {κ : ℝ}
    (h : IsKappaBoundedKernel H κ) (f : H) (x : X) :
    |f x| ≤ κ * ‖f‖ := by
  have hrepr : f x = ⟪RKHS.kerFun H x 1, f⟫_ℝ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [hrepr]
  have h1 := abs_real_inner_le_norm (RKHS.kerFun H x 1) f
  have h2 := mul_le_mul_of_nonneg_right (h.norm_kerFun_one_le x) (norm_nonneg f)
  exact h1.trans h2

/-- Uniform `1`-boundedness in sup-norm of an eigenfunction family:
$\sup_{x \in X} |\phi_j(x)| \le 1$ for every $j \in \mathbb{N}$. -/
def IsEigenfunBounded {X : Type*} (φ : ℕ → X → ℝ) : Prop :=
  ∀ (j : ℕ) (x : X), |φ j x| ≤ 1

/-- Characterization of `IsEigenfunBounded`. -/
@[simp]
theorem isEigenfunBounded_iff {X : Type*} (φ : ℕ → X → ℝ) :
    IsEigenfunBounded φ ↔ ∀ (j : ℕ) (x : X), |φ j x| ≤ 1 := by rfl

end

end Papers.arxiv_2205_02986
