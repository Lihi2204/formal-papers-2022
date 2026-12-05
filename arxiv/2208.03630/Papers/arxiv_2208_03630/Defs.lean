module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance

/-!
# Core Definitions for Generalized Estimators

Core structures, definitions, projections, and `@[simp]`/`_def`/`_apply`/`_iff` API lemmas for
Sections 2–3 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency, and Fisher Information
Bounds*.
-/

public section

namespace Papers.arxiv_2208_03630

open MeasureTheory ProbabilityTheory

/-- Global one-dimensional coordinate chart on a parametric family of probability measures
`model : M → Measure 𝒴` over an open interval `paramSet ⊆ ℝ`. -/
@[ext]
structure StatModelChart (M 𝒴 : Type*) [MeasurableSpace 𝒴] where
  /-- Parametric map assigning a probability measure on `𝒴` to each model point `m : M`. -/
  model : M → Measure 𝒴
  /-- Each model point specifies a probability measure on `𝒴`. -/
  isProbability : ∀ m, IsProbabilityMeasure (model m)
  /-- Global coordinate chart $\theta : M \to \Theta$. -/
  coord : M → ℝ
  /-- Open interval parameter space $\Theta \subseteq \mathbb{R}$. -/
  paramSet : Set ℝ
  /-- Openness of the parameter interval $\Theta$. -/
  isOpen_paramSet : IsOpen paramSet
  /-- Interval connectedness of the parameter space $\Theta$. -/
  ordConnected_paramSet : paramSet.OrdConnected
  /-- Inverse coordinate map $\Theta \to M$. -/
  coordInv : ℝ → M
  /-- Left inverse property on $M$. -/
  left_inv : ∀ m, coordInv (coord m) = m
  /-- Right inverse property on $\Theta$. -/
  right_inv : ∀ θ ∈ paramSet, coord (coordInv θ) = θ
  /-- Every model point maps into $\Theta$. -/
  mem_paramSet : ∀ m, coord m ∈ paramSet

/-- Parameterized family $P_\theta = \mathrm{model}(\theta^{-1}(\theta))$ of a chart. -/
noncomputable def StatModelChart.paramMeasure {M 𝒴 : Type*} [MeasurableSpace 𝒴]
    (C : StatModelChart M 𝒴) (θ : ℝ) : Measure 𝒴 := C.model (C.coordInv θ)

/-- Definitional unfolding of `StatModelChart.paramMeasure`. -/
lemma StatModelChart.paramMeasure_def {M 𝒴 : Type*} [MeasurableSpace 𝒴] (C : StatModelChart M 𝒴) :
    C.paramMeasure = fun θ ↦ C.model (C.coordInv θ) := by rfl

/-- Pointwise evaluation of `StatModelChart.paramMeasure`. -/
@[simp, grind =] theorem StatModelChart.paramMeasure_apply {M 𝒴 : Type*} [MeasurableSpace 𝒴]
    (C : StatModelChart M 𝒴) (θ : ℝ) : C.paramMeasure θ = C.model (C.coordInv θ) := by rfl

/-- Evaluating `StatModelChart.paramMeasure` at `C.coord m` recovers `C.model m`. -/
theorem StatModelChart.paramMeasure_coord {M 𝒴 : Type*} [MeasurableSpace 𝒴]
    (C : StatModelChart M 𝒴) (m : M) :
    C.paramMeasure (C.coord m) = C.model m := by rw [StatModelChart.paramMeasure_apply, C.left_inv]

/-- Every measure in `C.paramMeasure` is a probability measure. -/
instance StatModelChart.instIsProbabilityMeasureParamMeasure {M 𝒴 : Type*} [MeasurableSpace 𝒴]
    (C : StatModelChart M 𝒴) (θ : ℝ) :
    IsProbabilityMeasure (C.paramMeasure θ) := C.isProbability (C.coordInv θ)

/-- Preorder on sample space `𝒴` induced by a test statistic `T : 𝒴 → ℝ`. -/
@[instance_reducible]
def testPreorder {𝒴 : Type*} (T : 𝒴 → ℝ) : Preorder 𝒴 where
  le y₁ y₂ := T y₁ ≤ T y₂
  lt y₁ y₂ := T y₁ < T y₂
  le_refl y := le_refl (T y)
  le_trans _ _ _ h₁₂ h₂₃ := le_trans h₁₂ h₂₃
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

/-- Characterization of `(testPreorder T).le` as pointwise inequality of `T`. -/
@[simp] theorem testPreorder_le_iff {𝒴 : Type*} (T : 𝒴 → ℝ) (y₁ y₂ : 𝒴) :
    (testPreorder T).le y₁ y₂ ↔ T y₁ ≤ T y₂ := by rfl

/-- Characterization of `(testPreorder T).lt` as strict pointwise inequality of `T`. -/
@[simp] theorem testPreorder_lt_iff {𝒴 : Type*} (T : 𝒴 → ℝ) (y₁ y₂ : 𝒴) :
    (testPreorder T).lt y₁ y₂ ↔ T y₁ < T y₂ := by rfl

/-- Totality of the preorder `testPreorder T` on `𝒴`. -/
theorem testPreorder_total {𝒴 : Type*} (T : 𝒴 → ℝ) (y₁ y₂ : 𝒴) :
    (testPreorder T).le y₁ y₂ ∨ (testPreorder T).le y₂ y₁ := by
  simpa only [testPreorder_le_iff] using le_total (T y₁) (T y₂)

/-- Positive affine transformations $y \mapsto a T(y) + b$ with $a > 0$ preserve `testPreorder`. -/
theorem testPreorder_affine_iff {𝒴 : Type*} (T : 𝒴 → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (y₁ y₂ : 𝒴) : (testPreorder (fun y ↦ a * T y + b)).le y₁ y₂ ↔ (testPreorder T).le y₁ y₂ := by
  simp only [testPreorder_le_iff, add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- Equality of preorders induced by `a * T + b` ($a > 0$) and `T`. -/
theorem testPreorder_affine_eq {𝒴 : Type*} (T : 𝒴 → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    testPreorder (fun y ↦ a * T y + b) = testPreorder T :=
  Preorder.ext fun y₁ y₂ ↦ testPreorder_affine_iff T ha b y₁ y₂

/-- Mean-zero, unit-variance standardization of a test statistic `T` under `μ`. -/
noncomputable def stdStat {𝒴 : Type*} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (T : 𝒴 → ℝ) (y : 𝒴) : ℝ := (T y - ∫ z, T z ∂μ) / √(variance T μ)

/-- Definitional unfolding of `stdStat`. -/
lemma stdStat_def {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴) (T : 𝒴 → ℝ) :
    stdStat μ T = fun y ↦ (T y - ∫ z, T z ∂μ) / √(variance T μ) := by rfl

/-- Pointwise evaluation of `stdStat`. -/
@[simp, grind =] theorem stdStat_apply {𝒴 : Type*} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (T : 𝒴 → ℝ) (y : 𝒴) :
    stdStat μ T y = (T y - ∫ z, T z ∂μ) / √(variance T μ) := by rfl

/-- Membership in the space $\mathcal{G}$ of generalized estimators on $\Theta$. -/
def IsGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (Θ : Set ℝ) (score : ℝ → 𝒴 → ℝ) (g : ℝ → 𝒴 → ℝ) : Prop :=
  (∀ θ ∈ Θ, Measurable (g θ)) ∧ (∀ θ ∈ Θ, ∫ y, g θ y ∂(P θ) = 0) ∧
  (∀ θ ∈ Θ, MemLp (g θ) 2 (P θ)) ∧ (∀ y, DifferentiableOn ℝ (fun θ ↦ g θ y) Θ) ∧
  (∀ θ ∈ Θ, -∫ y, deriv (fun s ↦ g s y) θ ∂(P θ) = ∫ y, g θ y * score θ y ∂(P θ)) ∧
  (∀ θ ∈ Θ, 0 ≤ ∫ y, g θ y * score θ y ∂(P θ))

/-- Definitional unfolding of `IsGenEstimator`. -/
lemma isGenEstimator_def {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (Θ : Set ℝ) (score : ℝ → 𝒴 → ℝ) (g : ℝ → 𝒴 → ℝ) :
    IsGenEstimator P Θ score g =
      ((∀ θ ∈ Θ, Measurable (g θ)) ∧ (∀ θ ∈ Θ, ∫ y, g θ y ∂(P θ) = 0) ∧
      (∀ θ ∈ Θ, MemLp (g θ) 2 (P θ)) ∧ (∀ y, DifferentiableOn ℝ (fun θ ↦ g θ y) Θ) ∧
      (∀ θ ∈ Θ, -∫ y, deriv (fun s ↦ g s y) θ ∂(P θ) = ∫ y, g θ y * score θ y ∂(P θ)) ∧
      (∀ θ ∈ Θ, 0 ≤ ∫ y, g θ y * score θ y ∂(P θ))) := by rfl

/-- Characterization of `IsGenEstimator` by its six defining conditions. -/
@[simp, grind =] theorem isGenEstimator_iff {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (Θ : Set ℝ) (score : ℝ → 𝒴 → ℝ) (g : ℝ → 𝒴 → ℝ) :
    IsGenEstimator P Θ score g ↔
      (∀ θ ∈ Θ, Measurable (g θ)) ∧ (∀ θ ∈ Θ, ∫ y, g θ y ∂(P θ) = 0) ∧
      (∀ θ ∈ Θ, MemLp (g θ) 2 (P θ)) ∧ (∀ y, DifferentiableOn ℝ (fun θ ↦ g θ y) Θ) ∧
      (∀ θ ∈ Θ, -∫ y, deriv (fun s ↦ g s y) θ ∂(P θ) = ∫ y, g θ y * score θ y ∂(P θ)) ∧
      (∀ θ ∈ Θ, 0 ≤ ∫ y, g θ y * score θ y ∂(P θ)) := by rfl

/-- Measurability projection for `IsGenEstimator`. -/
theorem IsGenEstimator.measurable {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴}
    {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} (hg : IsGenEstimator P Θ score g) {θ : ℝ}
    (hθ : θ ∈ Θ) : Measurable (g θ) := by rw [isGenEstimator_iff] at hg; exact hg.1 θ hθ

/-- Zero-expectation projection for `IsGenEstimator`. -/
theorem IsGenEstimator.integral_eq_zero {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴}
    {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} (hg : IsGenEstimator P Θ score g) {θ : ℝ}
    (hθ : θ ∈ Θ) : ∫ y, g θ y ∂(P θ) = 0 := by rw [isGenEstimator_iff] at hg; exact hg.2.1 θ hθ

/-- Square-integrability projection for `IsGenEstimator`. -/
theorem IsGenEstimator.memLp {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴}
    {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} (hg : IsGenEstimator P Θ score g) {θ : ℝ}
    (hθ : θ ∈ Θ) : MemLp (g θ) 2 (P θ) := by rw [isGenEstimator_iff] at hg; exact hg.2.2.1 θ hθ

/-- Parameter differentiability projection for `IsGenEstimator`. -/
theorem IsGenEstimator.differentiableOn {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴}
    {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} (hg : IsGenEstimator P Θ score g) (y : 𝒴) :
    DifferentiableOn ℝ (fun θ ↦ g θ y) Θ := by rw [isGenEstimator_iff] at hg; exact hg.2.2.2.1 y

/-- Fundamental estimating identity projection for `IsGenEstimator`. -/
theorem IsGenEstimator.fundamental_eq {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴}
    {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} (hg : IsGenEstimator P Θ score g) {θ : ℝ}
    (hθ : θ ∈ Θ) : -∫ y, deriv (fun s ↦ g s y) θ ∂(P θ) = ∫ y, g θ y * score θ y ∂(P θ) := by
  rw [isGenEstimator_iff] at hg; exact hg.2.2.2.2.1 θ hθ

/-- Nonnegativity of score inner product for `IsGenEstimator`. -/
theorem IsGenEstimator.integral_mul_score_nonneg {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} (hg : IsGenEstimator P Θ score g)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    0 ≤ ∫ y, g θ y * score θ y ∂(P θ) := by rw [isGenEstimator_iff] at hg; exact hg.2.2.2.2.2 θ hθ

/-- Coordinate representation $g_\Theta(\theta, y) = g_M(\theta^{-1}(\theta), y)$ in a chart. -/
def coordRep {M 𝒴 : Type*} [MeasurableSpace 𝒴]
    (C : StatModelChart M 𝒴) (gM : M → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) : ℝ := gM (C.coordInv θ) y

/-- Definitional unfolding of `coordRep`. -/
lemma coordRep_def {M 𝒴 : Type*} [MeasurableSpace 𝒴] (C : StatModelChart M 𝒴) (gM : M → 𝒴 → ℝ) :
    coordRep C gM = fun θ y ↦ gM (C.coordInv θ) y := by rfl

/-- Pointwise evaluation of `coordRep`. -/
@[simp, grind =] theorem coordRep_apply {M 𝒴 : Type*} [MeasurableSpace 𝒴] (C : StatModelChart M 𝒴)
    (gM : M → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) : coordRep C gM θ y = gM (C.coordInv θ) y := by rfl

/-- Evaluating a chart representation at `C.coord m₀` recovers `gM m₀ y`. -/
theorem coordRep_eq_at_point {M 𝒴 : Type*} [MeasurableSpace 𝒴] (C : StatModelChart M 𝒴)
    (gM : M → 𝒴 → ℝ) (m₀ : M) (y : 𝒴) :
    coordRep C gM (C.coord m₀) y = gM m₀ y := by rw [coordRep_apply, C.left_inv]

/-- Equivalence $g_1 \sim g_2$ of generalized estimators via positive continuous multipliers. -/
def GenEquiv {𝒴 : Type*} (Θ : Set ℝ) (g₁ g₂ : ℝ → 𝒴 → ℝ) : Prop :=
  ∃ k : ℝ → ℝ, ContinuousOn k Θ ∧ (∀ θ ∈ Θ, 0 < k θ) ∧ ∀ θ ∈ Θ, ∀ y, g₁ θ y = k θ * g₂ θ y

/-- Definitional unfolding of `GenEquiv`. -/
lemma genEquiv_def {𝒴 : Type*} (Θ : Set ℝ) (g₁ g₂ : ℝ → 𝒴 → ℝ) : GenEquiv Θ g₁ g₂ =
    (∃ k : ℝ → ℝ, ContinuousOn k Θ ∧ (∀ θ ∈ Θ, 0 < k θ) ∧ ∀ θ ∈ Θ, ∀ y, g₁ θ y = k θ * g₂ θ y) :=
  by rfl

/-- Characterization of `GenEquiv`. -/
@[simp, grind =] theorem genEquiv_iff {𝒴 : Type*} (Θ : Set ℝ) (g₁ g₂ : ℝ → 𝒴 → ℝ) :
    GenEquiv Θ g₁ g₂ ↔ ∃ k : ℝ → ℝ, ContinuousOn k Θ ∧ (∀ θ ∈ Θ, 0 < k θ) ∧
      ∀ θ ∈ Θ, ∀ y, g₁ θ y = k θ * g₂ θ y := by rfl

/-- Standardized generalized estimator $\bar{g}(\theta, y) = g(\theta, y) /
\sqrt{\mathrm{Var}_{P_\theta}(g(\theta))}$. -/
noncomputable def stdGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴] (P : ℝ → Measure 𝒴)
    (g : ℝ → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) : ℝ := g θ y / √(variance (g θ) (P θ))

/-- Definitional unfolding of `stdGenEstimator`. -/
lemma stdGenEstimator_def {𝒴 : Type*} [MeasurableSpace 𝒴] (P : ℝ → Measure 𝒴) (g : ℝ → 𝒴 → ℝ) :
    stdGenEstimator P g = fun θ y ↦ g θ y / √(variance (g θ) (P θ)) := by rfl

/-- Pointwise evaluation of `stdGenEstimator`. -/
@[simp, grind =] theorem stdGenEstimator_apply {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (g : ℝ → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) :
    stdGenEstimator P g θ y = g θ y / √(variance (g θ) (P θ)) := by rfl

/-- Relation stating that $\theta \in \Theta$ is an induced point estimate for sample $y$. -/
def IsInducedPointEstimate {𝒴 : Type*}
    (Θ : Set ℝ) (g : ℝ → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) : Prop := θ ∈ Θ ∧ g θ y = 0

/-- Definitional unfolding of `IsInducedPointEstimate`. -/
lemma isInducedPointEstimate_def {𝒴 : Type*} (Θ : Set ℝ) (g : ℝ → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) :
    IsInducedPointEstimate Θ g θ y = (θ ∈ Θ ∧ g θ y = 0) := by rfl

/-- Characterization of `IsInducedPointEstimate`. -/
@[simp, grind =] theorem isInducedPointEstimate_iff {𝒴 : Type*} (Θ : Set ℝ)
    (g : ℝ → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) :
    IsInducedPointEstimate Θ g θ y ↔ θ ∈ Θ ∧ g θ y = 0 := by rfl

/-- Expectation function $\upsilon(\theta) = \mathbb{E}_{P_\theta}[u]$ of a point estimator. -/
noncomputable def meanFunc {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) (θ : ℝ) : ℝ := ∫ y, u y ∂(P θ)

/-- Definitional unfolding of `meanFunc`. -/
lemma meanFunc_def {𝒴 : Type*} [MeasurableSpace 𝒴] (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) :
    meanFunc P u = fun θ ↦ ∫ y, u y ∂(P θ) := by rfl

/-- Pointwise evaluation of `meanFunc`. -/
@[simp, grind =] theorem meanFunc_apply {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) (θ : ℝ) : meanFunc P u θ = ∫ y, u y ∂(P θ) := by rfl

/-- Generalized estimator $h(\theta, y) = u(y) - \mathbb{E}_{P_\theta}[u]$ of a point estimator. -/
noncomputable def pointToGen {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) : ℝ := u y - meanFunc P u θ

/-- Definitional unfolding of `pointToGen`. -/
lemma pointToGen_def {𝒴 : Type*} [MeasurableSpace 𝒴] (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) :
    pointToGen P u = fun θ y ↦ u y - meanFunc P u θ := by rfl

/-- Pointwise evaluation of `pointToGen`. -/
@[simp, grind =] theorem pointToGen_apply {𝒴 : Type*} [MeasurableSpace 𝒴] (P : ℝ → Measure 𝒴)
    (u : 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) : pointToGen P u θ y = u y - meanFunc P u θ := by rfl

end Papers.arxiv_2208_03630
