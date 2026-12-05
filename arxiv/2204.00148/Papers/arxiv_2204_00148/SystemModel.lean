module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhang, Marcos M. Vasconcelos, "Robust
   remote estimation over the collision channel in the presence of an intelligent jammer",
   arXiv:2204.00148 (v1), https://arxiv.org/abs/2204.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Variance

/-!
# System Model for Remote Estimation over a Collision Channel (`arXiv:2204.00148v1`)

Formalization of Section II (System model) of Xu Zhang and Marcos M. Vasconcelos, *"Robust remote
estimation over the collision channel in the presence of an intelligent jammer"*
(`arXiv:2204.00148v1`).

## Main declarations

- `Papers.arxiv_2204_00148.IsSupportedContinuousPdf`: continuous strictly positive probability
  density function on `ℝ` with finite second moment.
- `Papers.arxiv_2204_00148.IsSymmetricUnimodal`: symmetry and unimodality of a density around
  a center `μ : ℝ`.
- `Papers.arxiv_2204_00148.sourceMeasure`: probability measure `volume.withDensity (ofReal ∘ f)`
  induced by a PDF `f`.
- `Papers.arxiv_2204_00148.ChannelOutput`: channel output space `ℝ ⊔ {∅, B}`.
- `Papers.arxiv_2204_00148.SensorPolicy`, `Papers.arxiv_2204_00148.JammerPolicy`,
  `Papers.arxiv_2204_00148.GeneralEstimator`,
  `Papers.arxiv_2204_00148.EstimatorPolicy`: admissible sensor, jammer, and estimator policies.
- `Papers.arxiv_2204_00148.jointLaw`, `Papers.arxiv_2204_00148.objective`: Markov-kernel
  joint distribution of `(X, U, J)` and total expected quadratic distortion plus communication and
  jamming costs.

## Source correspondence

- Section II (`main.tex:217-291`): source PDF, mixed sensor policy `γ`, mixed jammer policy `φ`,
  channel output `Y` (`eq: Y`), estimation policy `η` (`eq: estimator`), and zero-sum objective
  `J((γ, η), φ)` (`eq:objective`).

## Formalization Notes

None in Section II.
-/

public section

namespace Papers.arxiv_2204_00148

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

/-! ### Source Probability Density Functions and Measure -/

/-- A continuous strictly positive probability density function `f : ℝ → ℝ` supported on all of
`ℝ` with finite second moment. -/
structure IsSupportedContinuousPdf (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  pos : ∀ x : ℝ, 0 < f x
  integrable : Integrable f volume
  integral_eq_one : ∫ x : ℝ, f x = 1
  integrable_sq : Integrable (fun x : ℝ ↦ x ^ 2 * f x) volume

/-- A density `f : ℝ → ℝ` is symmetric and unimodal around `μ : ℝ` if `f (μ - x) = f (μ + x)`
for all `x` and `f` is nonincreasing on `[μ, ∞)`. -/
structure IsSymmetricUnimodal (f : ℝ → ℝ) (μ : ℝ) : Prop where
  symm : ∀ x : ℝ, f (μ - x) = f (μ + x)
  antitone_right : ∀ x y : ℝ, 0 ≤ x → x ≤ y → f (μ + y) ≤ f (μ + x)

lemma IsSymmetricUnimodal.symm_center {f : ℝ → ℝ} {μ : ℝ}
    (hf : IsSymmetricUnimodal f μ) (x : ℝ) : f (2 * μ - x) = f x := by
  have h := hf.symm (x - μ)
  have h1 : μ - (x - μ) = 2 * μ - x := by ring
  have h2 : μ + (x - μ) = x := by ring
  rw [h1, h2] at h
  exact h

lemma IsSymmetricUnimodal.symm_zero {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f 0) (x : ℝ) :
    f (-x) = f x := by
  have h := hf.symm_center x
  simpa using h

lemma IsSymmetricUnimodal.antitone_abs {f : ℝ → ℝ} {μ : ℝ}
    (hf : IsSymmetricUnimodal f μ) {x y : ℝ} (hxy : |x - μ| ≤ |y - μ|) : f y ≤ f x := by
  have hval : ∀ z : ℝ, f z = f (μ + |z - μ|) := by
    intro z
    rcases le_total μ z with hz | hz
    · rw [abs_of_nonneg (sub_nonneg.mpr hz)]; ring_nf
    · rw [abs_of_nonpos (sub_nonpos.mpr hz)]
      have h := hf.symm (μ - z)
      have h1 : μ - (μ - z) = z := by ring
      have h2 : μ + (μ - z) = μ + -(z - μ) := by ring
      rw [h1, h2] at h
      exact h
  rw [hval x, hval y]
  exact hf.antitone_right |x - μ| |y - μ| (abs_nonneg _) hxy

lemma IsSymmetricUnimodal.antitone_abs_zero {f : ℝ → ℝ}
    (hf : IsSymmetricUnimodal f 0) {x y : ℝ} (hxy : |x| ≤ |y|) : f y ≤ f x :=
  hf.antitone_abs (by simpa using hxy)

lemma IsSupportedContinuousPdf.nonneg {f : ℝ → ℝ}
    (hf : IsSupportedContinuousPdf f) (x : ℝ) : 0 ≤ f x :=
  (hf.pos x).le

lemma IsSupportedContinuousPdf.measurable {f : ℝ → ℝ}
    (hf : IsSupportedContinuousPdf f) : Measurable f :=
  hf.continuous.measurable

lemma IsSupportedContinuousPdf.integrable_id {f : ℝ → ℝ}
    (hf : IsSupportedContinuousPdf f) : Integrable (fun x : ℝ ↦ x * f x) volume := by
  have hdom : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * f x) volume :=
    (hf.integrable.add hf.integrable_sq).congr (.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; ring)
  refine hdom.mono' ((measurable_id.mul hf.measurable).aestronglyMeasurable) ?_
  filter_upwards with x
  have hnn : 0 ≤ f x := hf.nonneg x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  have habs : |x| ≤ 1 + x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  exact mul_le_mul_of_nonneg_right habs hnn

lemma integral_mul_eq_zero_of_symm_zero {f : ℝ → ℝ}
    (hsu : IsSymmetricUnimodal f 0) :
    ∫ x : ℝ, x * f x = 0 := by
  have hneg : (∫ x : ℝ, (-x) * f (-x)) = ∫ x : ℝ, x * f x :=
    MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x * f x) volume
  have hodd : (fun x : ℝ ↦ (-x) * f (-x)) = fun x : ℝ ↦ -(x * f x) := by
    ext x
    rw [hsu.symm_zero x, neg_mul]
  rw [hodd, integral_neg] at hneg
  linarith

lemma gaussian_isSupportedContinuousPdf (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) : IsSupportedContinuousPdf (gaussianPDFReal μ v) where
  continuous := by
    rw [gaussianPDFReal_def]
    fun_prop
  pos x := gaussianPDFReal_pos μ v x hv
  integrable := integrable_gaussianPDFReal μ v
  integral_eq_one := integral_gaussianPDFReal_eq_one μ hv
  integrable_sq := by
    have hmem : MemLp id (2 : ℝ≥0∞) (gaussianReal μ v) :=
      memLp_id_gaussianReal' 2 (by norm_num)
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) := by
      simpa [id] using hmem.integrable_sq
    rw [gaussianReal_of_var_ne_zero μ hv, integrable_withDensity_iff
      (measurable_gaussianPDF μ v) (.of_forall fun _ ↦ gaussianPDF_lt_top)] at hsq
    refine hsq.congr (.of_forall fun x ↦ ?_)
    simp [toReal_gaussianPDF]

lemma gaussianPDFReal_isSymmetricUnimodal (μ : ℝ) (v : ℝ≥0) :
    IsSymmetricUnimodal (gaussianPDFReal μ v) μ where
  symm x := by
    simp only [gaussianPDFReal_def]
    congr 1
    ring_nf
  antitone_right x y hx hxy := by
    simp only [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    have hsub1 : (μ + y - μ) ^ 2 = y ^ 2 := by ring
    have hsub2 : (μ + x - μ) ^ 2 = x ^ 2 := by ring
    rw [hsub1, hsub2]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)

/-- The probability measure on `ℝ` induced by a density `f : ℝ → ℝ`. -/
noncomputable def sourceMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (ENNReal.ofReal ∘ f)

theorem sourceMeasure_def (f : ℝ → ℝ) :
    sourceMeasure f = volume.withDensity (ENNReal.ofReal ∘ f) := by
  unfold sourceMeasure
  rfl

lemma isProbabilityMeasure_sourceMeasure {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) :
    IsProbabilityMeasure (sourceMeasure f) := by
  refine ⟨?_⟩
  rw [sourceMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h1 : (∫⁻ x, (ENNReal.ofReal ∘ f) x) = ENNReal.ofReal (∫ x, f x) :=
    (ofReal_integral_eq_lintegral_ofReal hf.integrable (.of_forall hf.nonneg)).symm
  rw [h1, hf.integral_eq_one, ENNReal.ofReal_one]

lemma nullSingletonClass_sourceMeasure (f : ℝ → ℝ) :
    NullSingletonClass (sourceMeasure f) := by
  refine ⟨fun x ↦ ?_⟩
  rw [sourceMeasure_def, withDensity_apply _ (measurableSet_singleton x)]
  have hzero : volume.restrict ({x} : Set ℝ) = 0 := by
    rw [Measure.restrict_eq_zero, measure_singleton]
  rw [hzero, lintegral_zero_measure]

lemma integral_sourceMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) {g : ℝ → E} :
    ∫ x, g x ∂(sourceMeasure f) = ∫ x, f x • g x := by
  rw [sourceMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hf.measurable) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hf.nonneg x)]

lemma integral_sourceMeasure_real {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) (g : ℝ → ℝ) :
    ∫ x, g x ∂(sourceMeasure f) = ∫ x, g x * f x := by
  rw [integral_sourceMeasure hf]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

lemma integrable_sourceMeasure_iff {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) {g : ℝ → ℝ} :
    Integrable g (sourceMeasure f) ↔ Integrable (fun x ↦ f x * g x) volume := by
  rw [sourceMeasure_def, integrable_withDensity_iff
    (ENNReal.measurable_ofReal.comp hf.measurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hf.nonneg x), mul_comm]

lemma integrable_sq_sourceMeasure {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) :
    Integrable (fun x : ℝ ↦ x ^ 2) (sourceMeasure f) := by
  rw [integrable_sourceMeasure_iff hf]
  refine hf.integrable_sq.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_comm]

lemma integrable_id_sourceMeasure {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) :
    Integrable (fun x : ℝ ↦ x) (sourceMeasure f) := by
  rw [integrable_sourceMeasure_iff hf]
  have hdom : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * f x) volume :=
    (hf.integrable.add hf.integrable_sq).congr (.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; ring)
  refine hdom.mono' ((hf.measurable.mul measurable_id).aestronglyMeasurable) ?_
  filter_upwards with x
  have hnn : 0 ≤ f x := hf.nonneg x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  have habs : |x| ≤ 1 + x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right habs hnn

lemma integrable_sub_sq_sourceMeasure {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) (a : ℝ) :
    Integrable (fun x : ℝ ↦ (x - a) ^ 2) (sourceMeasure f) := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (sourceMeasure f) := integrable_sq_sourceMeasure hf
  have h2 : Integrable (fun x : ℝ ↦ (-2 * a) * x) (sourceMeasure f) :=
    (integrable_id_sourceMeasure hf).const_mul (-2 * a)
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have h3 : Integrable (fun _ : ℝ ↦ a ^ 2) (sourceMeasure f) := integrable_const (a ^ 2)
  have hsum := (h1.add h2).add h3
  refine hsum.congr (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

lemma sourceMeasure_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    sourceMeasure (gaussianPDFReal μ v) = gaussianReal μ v := by
  rw [sourceMeasure_def, gaussianReal_of_var_ne_zero μ hv]
  rfl

/-! ### Channel Output and Admissible Policies -/

/-- The output of the collision channel `Y ∈ ℝ ∪ {∅, B}`, where `val x` is successful reception
of `x`, `idle` denotes an unblocked idle slot `∅`, and `blocked` denotes a jammed slot `B`. -/
inductive ChannelOutput : Type
  | val (x : ℝ)
  | idle
  | blocked

/-- Channel transition function mapping `(x, u, j)` with `u = true` (transmit) and
`j = true` (jam) to `ChannelOutput`. -/
def channelOutput (x : ℝ) (u j : Bool) : ChannelOutput :=
  if j then .blocked else if u then .val x else .idle

@[simp]
lemma channelOutput_true (x : ℝ) (u : Bool) : channelOutput x u true = .blocked := by
  unfold channelOutput
  simp

@[simp]
lemma channelOutput_false_true (x : ℝ) : channelOutput x true false = .val x := by
  unfold channelOutput
  simp

@[simp]
lemma channelOutput_false_false (x : ℝ) : channelOutput x false false = .idle := by
  unfold channelOutput
  simp

/-- An admissible mixed transmission policy `γ : ℝ → [0, 1]`, where `γ x` is the probability
`P(U = 1 | X = x)`. -/
structure SensorPolicy : Type where
  /-- Transmission probability map `x ↦ P(U = 1 | X = x)`. -/
  toFun : ℝ → ℝ
  measurable_toFun : Measurable toFun
  mem_Icc : ∀ x : ℝ, toFun x ∈ Set.Icc (0 : ℝ) 1

instance instCoeFunSensorPolicy : CoeFun SensorPolicy (fun _ ↦ ℝ → ℝ) where
  coe γ := γ.toFun

@[ext]
lemma SensorPolicy.ext {γ₁ γ₂ : SensorPolicy} (h : ∀ x, γ₁ x = γ₂ x) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr; exact funext h

lemma SensorPolicy.nonneg (γ : SensorPolicy) (x : ℝ) : 0 ≤ γ x := (γ.mem_Icc x).1

lemma SensorPolicy.le_one (γ : SensorPolicy) (x : ℝ) : γ x ≤ 1 := (γ.mem_Icc x).2

lemma SensorPolicy.measurable (γ : SensorPolicy) : Measurable (fun x ↦ γ x) := γ.measurable_toFun

/-- An admissible estimation policy `η : ℝ ∪ {∅, B} → ℝ` allowing general measurable maps on the
value branch `ℝ` as well as representation symbols `(x̂₀, x̂₁)` on `{∅, B}`. -/
@[ext]
structure GeneralEstimator : Type where
  /-- Estimate returned on successful packet reception `val x`. -/
  onVal : ℝ → ℝ
  measurable_onVal : Measurable onVal
  /-- Representation symbol `x̂₀` returned on an idle channel `∅`. -/
  xHat₀ : ℝ
  /-- Representation symbol `x̂₁` returned on a blocked channel `B`. -/
  xHat₁ : ℝ

/-- Evaluation of a general estimator on `ChannelOutput`. -/
def GeneralEstimator.eval (η : GeneralEstimator) : ChannelOutput → ℝ
  | .val x => η.onVal x
  | .idle => η.xHat₀
  | .blocked => η.xHat₁

@[simp]
lemma GeneralEstimator.eval_val (η : GeneralEstimator) (x : ℝ) :
    η.eval (.val x) = η.onVal x := by
  unfold GeneralEstimator.eval
  rfl

@[simp]
lemma GeneralEstimator.eval_idle (η : GeneralEstimator) :
    η.eval .idle = η.xHat₀ := by
  unfold GeneralEstimator.eval
  rfl

@[simp]
lemma GeneralEstimator.eval_blocked (η : GeneralEstimator) :
    η.eval .blocked = η.xHat₁ := by
  unfold GeneralEstimator.eval
  rfl

/-- Canonical paper estimator parameterized by representation symbols `x̂ = (x̂₀, x̂₁) ∈ ℝ²`,
returning `x` on `val x`, `x̂₀` on `idle`, and `x̂₁` on `blocked` (`eq: estimator`). -/
def EstimatorPolicy (xHat : ℝ × ℝ) : GeneralEstimator where
  onVal := id
  measurable_onVal := measurable_id
  xHat₀ := xHat.1
  xHat₁ := xHat.2

@[simp]
lemma EstimatorPolicy_onVal (xHat : ℝ × ℝ) (x : ℝ) :
    (EstimatorPolicy xHat).onVal x = x := by
  unfold EstimatorPolicy
  rfl

@[simp]
lemma EstimatorPolicy_xHat₀ (xHat : ℝ × ℝ) :
    (EstimatorPolicy xHat).xHat₀ = xHat.1 := by
  unfold EstimatorPolicy
  rfl

@[simp]
lemma EstimatorPolicy_xHat₁ (xHat : ℝ × ℝ) :
    (EstimatorPolicy xHat).xHat₁ = xHat.2 := by
  unfold EstimatorPolicy
  rfl

/-- An admissible reactive jamming policy `φ : {0, 1} → [0, 1]`, parameterized by
`α = φ(0) = P(J = 1 | U = 0)` and `β = φ(1) = P(J = 1 | U = 1)`. -/
@[ext]
structure JammerPolicy : Type where
  /-- Jamming probability `α = φ(0)` when the channel is idle (`U = 0`). -/
  α : ℝ
  /-- Jamming probability `β = φ(1)` when the sensor transmits (`U = 1`). -/
  β : ℝ
  α_mem : α ∈ Set.Icc (0 : ℝ) 1
  β_mem : β ∈ Set.Icc (0 : ℝ) 1

/-- Evaluation of `JammerPolicy` at `u : Bool` (`false` = 0, `true` = 1). -/
def JammerPolicy.prob (φ : JammerPolicy) (u : Bool) : ℝ :=
  if u then φ.β else φ.α

@[simp]
lemma JammerPolicy.prob_false (φ : JammerPolicy) : φ.prob false = φ.α := by
  unfold JammerPolicy.prob
  rfl

@[simp]
lemma JammerPolicy.prob_true (φ : JammerPolicy) : φ.prob true = φ.β := by
  unfold JammerPolicy.prob
  rfl

lemma JammerPolicy.prob_mem (φ : JammerPolicy) (u : Bool) : φ.prob u ∈ Set.Icc (0 : ℝ) 1 := by
  cases u
  · simpa using φ.α_mem
  · simpa using φ.β_mem

/-- Jamming policy without channel sensing, blocking with fixed probability `φ₀ ∈ [0, 1]`
independently of `U`. -/
def agnosticJammer (φ₀ : ℝ) (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1) : JammerPolicy where
  α := φ₀
  β := φ₀
  α_mem := hφ
  β_mem := hφ

@[simp]
lemma agnosticJammer_α (φ₀ : ℝ) (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1) :
    (agnosticJammer φ₀ hφ).α = φ₀ := by
  unfold agnosticJammer
  rfl

@[simp]
lemma agnosticJammer_β (φ₀ : ℝ) (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1) :
    (agnosticJammer φ₀ hφ).β = φ₀ := by
  unfold agnosticJammer
  rfl

@[simp]
lemma agnosticJammer_prob (φ₀ : ℝ) (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1) (u : Bool) :
    (agnosticJammer φ₀ hφ).prob u = φ₀ := by
  cases u <;> simp [JammerPolicy.prob]

/-- Reactive jamming policy constructed from a pair `θ = (α, β) ∈ [0, 1]²`. -/
def reactiveJammer (θ : ℝ × ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    JammerPolicy where
  α := θ.1
  β := θ.2
  α_mem := hθ.1
  β_mem := hθ.2

@[simp]
lemma reactiveJammer_α (θ : ℝ × ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    (reactiveJammer θ hθ).α = θ.1 := by
  unfold reactiveJammer
  rfl

@[simp]
lemma reactiveJammer_β (θ : ℝ × ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    (reactiveJammer θ hθ).β = θ.2 := by
  unfold reactiveJammer
  rfl

/-! ### Markov Kernels and Joint Distribution of `(X, U, J)` -/

private noncomputable def bernoulliKernel {α : Type*} [MeasurableSpace α]
    (p : α → ℝ) (hp_meas : Measurable p) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) :
    Kernel α Bool where
  toFun a := bernoulliMeasure true false ⟨p a, hp a⟩
  measurable' := by
    classical
    rw [Measure.measurable_measure]
    intro s hs
    have hfun : (fun a ↦ bernoulliMeasure true false ⟨p a, hp a⟩ s) =
        fun a ↦ if true ∈ s then if false ∈ s then (1 : ℝ≥0∞)
          else ENNReal.ofReal (p a) else if false ∈ s then ENNReal.ofReal (1 - p a) else 0 := by
      ext a
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · simp only [ht, hf, ↓reduceIte]
        exact bernoulliMeasure_apply_of_mem_of_mem ⟨p a, hp a⟩ hs ht hf
      · simp only [ht, hf, ↓reduceIte]
        rw [bernoulliMeasure_apply_of_mem_of_notMem ⟨p a, hp a⟩ hs ht hf,
          ENNReal.ofReal_eq_coe_nnreal (hp a).1]
        rfl
      · simp only [ht, hf, ↓reduceIte]
        rw [bernoulliMeasure_apply_of_notMem_of_mem ⟨p a, hp a⟩ hs ht hf,
          ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (hp a).2)]
        rfl
      · simp only [ht, hf, ↓reduceIte]
        exact bernoulliMeasure_apply_of_notMem_of_notMem ⟨p a, hp a⟩ hs ht hf
    rw [hfun]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · simp only [ht, hf, ↓reduceIte]; exact measurable_const
    · simp only [ht, hf, ↓reduceIte]
      exact ENNReal.measurable_ofReal.comp hp_meas
    · simp only [ht, hf, ↓reduceIte]
      exact ENNReal.measurable_ofReal.comp (measurable_const.sub hp_meas)
    · simp only [ht, hf, ↓reduceIte]; exact measurable_const

private lemma isMarkovKernel_bernoulliKernel {α : Type*} [MeasurableSpace α]
    (p : α → ℝ) (hp_meas : Measurable p) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (bernoulliKernel p hp_meas hp) :=
  ⟨fun a ↦ by dsimp [bernoulliKernel]; infer_instance⟩

/-- Conditional Markov kernel `P(U | X)` induced by a sensor policy `γ`. -/
noncomputable def sensorKernel (γ : SensorPolicy) : Kernel ℝ Bool :=
  bernoulliKernel (fun x ↦ γ x) γ.measurable γ.mem_Icc

instance instIsMarkovKernelSensorKernel (γ : SensorPolicy) : IsMarkovKernel (sensorKernel γ) :=
  isMarkovKernel_bernoulliKernel _ _ _

/-- Conditional Markov kernel `P(J | X, U)` induced by a jammer policy `φ`, depending only on
`U` (representing the Markov chain `X → U → J`). -/
noncomputable def jammerKernel (φ : JammerPolicy) : Kernel (ℝ × Bool) Bool :=
  bernoulliKernel (fun p ↦ φ.prob p.2) ((measurable_of_finite φ.prob).comp measurable_snd)
    (fun p ↦ φ.prob_mem p.2)

instance instIsMarkovKernelJammerKernel (φ : JammerPolicy) : IsMarkovKernel (jammerKernel φ) :=
  isMarkovKernel_bernoulliKernel _ _ _

/-- Combined conditional channel Markov kernel `P(U, J | X)`. -/
noncomputable def channelKernel (γ : SensorPolicy) (φ : JammerPolicy) :
    Kernel ℝ (Bool × Bool) :=
  sensorKernel γ ⊗ₖ jammerKernel φ

instance instIsMarkovKernelChannelKernel (γ : SensorPolicy) (φ : JammerPolicy) :
    IsMarkovKernel (channelKernel γ φ) :=
  Kernel.IsMarkovKernel.compProd (sensorKernel γ) (jammerKernel φ)

/-- Joint probability distribution of `(X, U, J)` on `ℝ × Bool × Bool` induced by a source
distribution `μX`, sensor policy `γ`, and jammer policy `φ`. -/
noncomputable def jointLaw (μX : Measure ℝ) (γ : SensorPolicy) (φ : JammerPolicy) :
    Measure (ℝ × Bool × Bool) :=
  μX ⊗ₘ channelKernel γ φ

instance instIsProbabilityMeasureJointLaw (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (γ : SensorPolicy) (φ : JammerPolicy) :
    IsProbabilityMeasure (jointLaw μX γ φ) := by
  dsimp [jointLaw]
  infer_instance

lemma integral_channelKernel {γ : SensorPolicy} {φ : JammerPolicy}
    (x : ℝ) (g : Bool × Bool → ℝ) :
    ∫ uj : Bool × Bool, g uj ∂(channelKernel γ φ x) =
      γ x * (φ.β * g (true, true) + (1 - φ.β) * g (true, false)) +
        (1 - γ x) * (φ.α * g (false, true) + (1 - φ.α) * g (false, false)) := by
  have hint : Integrable g (channelKernel γ φ x) := by
    have : IsFiniteMeasure (channelKernel γ φ x) := inferInstance
    exact Integrable.of_finite
  rw [channelKernel, ProbabilityTheory.integral_compProd hint]
  have h1 : ∀ u : Bool, ∫ j : Bool, g (u, j) ∂(jammerKernel φ (x, u)) =
      φ.prob u * g (u, true) + (1 - φ.prob u) * g (u, false) := by
    intro u
    dsimp [jammerKernel, bernoulliKernel]
    rw [integral_bernoulliMeasure]
    simp [smul_eq_mul]
  simp_rw [h1]
  dsimp [sensorKernel, bernoulliKernel]
  rw [integral_bernoulliMeasure]
  simp [smul_eq_mul]

lemma jointLaw_real_U_eq_true (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (γ : SensorPolicy) (φ : JammerPolicy) :
    (jointLaw μX γ φ).real {p : ℝ × Bool × Bool | p.2.1 = true} = ∫ x : ℝ, γ x ∂μX := by
  let ind : ℝ × Bool × Bool → ℝ := {p : ℝ × Bool × Bool | p.2.1 = true}.indicator 1
  have hmeas_set : MeasurableSet {p : ℝ × Bool × Bool | p.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)
  have hint : Integrable ind (jointLaw μX γ φ) :=
    Integrable.indicator (integrable_const 1) hmeas_set
  have hind : (jointLaw μX γ φ).real {p : ℝ × Bool × Bool | p.2.1 = true} =
      ∫ p, ind p ∂(jointLaw μX γ φ) := by
    simp [ind, integral_indicator_one hmeas_set]
  rw [hind, jointLaw, Measure.integral_compProd hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_channelKernel]
  simp [ind]

lemma jointLaw_real_J_eq_true (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (γ : SensorPolicy) (φ : JammerPolicy) :
    (jointLaw μX γ φ).real {p : ℝ × Bool × Bool | p.2.2 = true} =
      ∫ x : ℝ, (γ x * φ.β + (1 - γ x) * φ.α) ∂μX := by
  let ind : ℝ × Bool × Bool → ℝ := {p : ℝ × Bool × Bool | p.2.2 = true}.indicator 1
  have hmeas_set : MeasurableSet {p : ℝ × Bool × Bool | p.2.2 = true} :=
    (measurable_snd.comp measurable_snd) (MeasurableSet.singleton true)
  have hint : Integrable ind (jointLaw μX γ φ) :=
    Integrable.indicator (integrable_const 1) hmeas_set
  have hind : (jointLaw μX γ φ).real {p : ℝ × Bool × Bool | p.2.2 = true} =
      ∫ p, ind p ∂(jointLaw μX γ φ) := by
    simp [ind, integral_indicator_one hmeas_set]
  rw [hind, jointLaw, Measure.integral_compProd hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_channelKernel]
  simp [ind]

/-! ### Game Objective Functional and Law of Total Expectation -/

/-- The zero-sum game objective functional (`eq:objective`):
`J((γ, η), φ) = E[(X - η(Y))²] + c · P(U = 1) - d · P(J = 1)`. -/
noncomputable def objective (μX : Measure ℝ) (c d : ℝ)
    (γ : SensorPolicy) (η : GeneralEstimator) (φ : JammerPolicy) : ℝ :=
  ∫ p : ℝ × Bool × Bool, (p.1 - η.eval (channelOutput p.1 p.2.1 p.2.2)) ^ 2
      ∂(jointLaw μX γ φ) +
    c * (jointLaw μX γ φ).real {p : ℝ × Bool × Bool | p.2.1 = true} -
    d * (jointLaw μX γ φ).real {p : ℝ × Bool × Bool | p.2.2 = true}

theorem objective_def (μX : Measure ℝ) (c d : ℝ)
    (γ : SensorPolicy) (η : GeneralEstimator) (φ : JammerPolicy) :
    objective μX c d γ η φ =
      ∫ p : ℝ × Bool × Bool, (p.1 - η.eval (channelOutput p.1 p.2.1 p.2.2)) ^ 2
          ∂(jointLaw μX γ φ) +
        c * (jointLaw μX γ φ).real {p : ℝ × Bool × Bool | p.2.1 = true} -
        d * (jointLaw μX γ φ).real {p : ℝ × Bool × Bool | p.2.2 = true} := by
  unfold objective
  rfl

private lemma measurable_sq_err (η : GeneralEstimator) :
    Measurable (fun p : ℝ × Bool × Bool ↦ (p.1 - η.eval (channelOutput p.1 p.2.1 p.2.2)) ^ 2) := by
  have hsplit : (fun p : ℝ × Bool × Bool ↦ η.eval (channelOutput p.1 p.2.1 p.2.2)) =
      fun p ↦ if p.2.2 then η.xHat₁ else if p.2.1 then η.onVal p.1 else η.xHat₀ := by
    ext p; cases p.2.2 <;> cases p.2.1 <;> simp [channelOutput]
  have h1 : Measurable (fun p : ℝ × Bool × Bool ↦ η.eval (channelOutput p.1 p.2.1 p.2.2)) := by
    rw [hsplit]
    refine Measurable.ite ((measurable_snd.comp measurable_snd) (MeasurableSet.singleton true))
      measurable_const ?_
    exact Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
      (η.measurable_onVal.comp measurable_fst) measurable_const
  exact (measurable_fst.sub h1).pow_const 2

/-- Universal probability-space bridge: for any probability space `(Ω, P)` carrying `(X, U, J)`
whose joint law equals `jointLaw μX γ φ`, the expectation and probabilities on `Ω` coincide with
`objective μX c d γ η φ`. -/
theorem objective_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX : Measure ℝ} {c d : ℝ}
    {γ : SensorPolicy} {η : GeneralEstimator} {φ : JammerPolicy}
    {X : Ω → ℝ} {U J : Ω → Bool}
    (hX : Measurable X) (hU : Measurable U) (hJ : Measurable J)
    (hlaw : P.map (fun ω ↦ (X ω, U ω, J ω)) = jointLaw μX γ φ) :
    objective μX c d γ η φ =
      ∫ ω : Ω, (X ω - η.eval (channelOutput (X ω) (U ω) (J ω))) ^ 2 ∂P +
        c * P.real {ω : Ω | U ω = true} -
        d * P.real {ω : Ω | J ω = true} := by
  have hmeas_map : Measurable (fun ω ↦ (X ω, U ω, J ω)) := hX.prodMk (hU.prodMk hJ)
  have hmeas_out := measurable_sq_err η
  have hmeas_U : MeasurableSet {p : ℝ × Bool × Bool | p.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)
  have hmeas_J : MeasurableSet {p : ℝ × Bool × Bool | p.2.2 = true} :=
    (measurable_snd.comp measurable_snd) (MeasurableSet.singleton true)
  rw [objective_def, ← hlaw,
    integral_map hmeas_map.aemeasurable hmeas_out.aestronglyMeasurable,
    Measure.real_def, Measure.map_apply hmeas_map hmeas_U,
    Measure.real_def, Measure.map_apply hmeas_map hmeas_J]
  rfl

/-- Integrability of the squared estimation error on `(ℝ × Bool × Bool, jointLaw μX γ φ)` when
`X` and `η.onVal ∘ X` are square-integrable under `μX`. -/
lemma integrable_sq_err_jointLaw {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (γ : SensorPolicy) (η : GeneralEstimator) (φ : JammerPolicy)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX)
    (hη2 : Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) μX) :
    Integrable (fun p : ℝ × Bool × Bool ↦
      (p.1 - η.eval (channelOutput p.1 p.2.1 p.2.2)) ^ 2) (jointLaw μX γ φ) := by
  let g : ℝ × Bool × Bool → ℝ := fun p ↦ (p.1 - η.eval (channelOutput p.1 p.2.1 p.2.2)) ^ 2
  have hX1 : Integrable (fun x : ℝ ↦ x) μX := by
    have hdom : Integrable (fun x : ℝ ↦ 1 + x ^ 2) μX :=
      ((integrable_const (1 : ℝ)).add hX2).congr (.of_forall fun _ ↦ by dsimp only [Pi.add_apply])
    refine hdom.mono' measurable_id.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg x, sq_abs x]
  have hsub_sq : ∀ a : ℝ, Integrable (fun x : ℝ ↦ (x - a) ^ 2) μX := fun a ↦ by
    have ha := ((hX2.add (hX1.const_mul (-2 * a))).add (integrable_const (a ^ 2)))
    refine ha.congr (.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  let B : ℝ × Bool × Bool → ℝ := fun p ↦
    (p.1 - η.onVal p.1) ^ 2 + (p.1 - η.xHat₀) ^ 2 + (p.1 - η.xHat₁) ^ 2
  have hB_meas : Measurable B := by
    have hηm := η.measurable_onVal
    fun_prop
  have hg_meas : Measurable g := measurable_sq_err η
  have hB_int : Integrable B (jointLaw μX γ φ) := by
    rw [jointLaw, Measure.integrable_compProd_iff hB_meas.aestronglyMeasurable]
    refine ⟨.of_forall fun _ ↦ Integrable.of_finite, ?_⟩
    have hsum_int : Integrable (fun x : ℝ ↦
        (x - η.onVal x) ^ 2 + (x - η.xHat₀) ^ 2 + (x - η.xHat₁) ^ 2) μX :=
      (hη2.add (hsub_sq η.xHat₀)).add (hsub_sq η.xHat₁)
    refine hsum_int.congr (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ (x - η.onVal x) ^ 2 + (x - η.xHat₀) ^ 2 + (x - η.xHat₁) ^ 2 := by positivity
    dsimp only
    rw [integral_channelKernel]
    have h1 : ∀ u j : Bool, ‖B (x, u, j)‖ =
        (x - η.onVal x) ^ 2 + (x - η.xHat₀) ^ 2 + (x - η.xHat₁) ^ 2 := fun _ _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [h1]
    ring
  refine hB_int.mono' hg_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rcases p with ⟨x, u, j⟩
  dsimp only [g, B]
  cases j <;> cases u <;> simp only [channelOutput_true, channelOutput_false_true,
    channelOutput_false_false, GeneralEstimator.eval_blocked, GeneralEstimator.eval_val,
    GeneralEstimator.eval_idle] <;> nlinarith [sq_nonneg (x - η.onVal x), sq_nonneg (x - η.xHat₀),
      sq_nonneg (x - η.xHat₁)]

private lemma integrable_mul_of_mem_Icc {μX : Measure ℝ}
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ01 : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : Integrable g μX) :
    Integrable (fun x ↦ ψ x * g x) μX := by
  refine hg.norm.mono' (hψm.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hψ01 x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hψ01 x).2

/-- Law-of-total-expectation expansion of `objective` in integral form over `μX` (`eq:cost_reactive`
and Section III). -/
theorem objective_eq_integral_general {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {c d : ℝ} (γ : SensorPolicy) (η : GeneralEstimator) (φ : JammerPolicy)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX)
    (hη2 : Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) μX) :
    objective μX c d γ η φ =
      ∫ x : ℝ, (γ x * ((1 - φ.β) * (x - η.onVal x) ^ 2 + φ.β * (x - η.xHat₁) ^ 2 +
          c - d * φ.β) +
        (1 - γ x) * ((1 - φ.α) * (x - η.xHat₀) ^ 2 + φ.α * (x - η.xHat₁) ^ 2 -
          d * φ.α)) ∂μX := by
  have hint_err := integrable_sq_err_jointLaw γ η φ hX2 hη2
  rw [objective_def, jointLaw, Measure.integral_compProd hint_err,
    ← jointLaw, jointLaw_real_U_eq_true, jointLaw_real_J_eq_true]
  have hγ_int : Integrable (fun x : ℝ ↦ γ x) μX :=
    (integrable_mul_of_mem_Icc γ.measurable γ.mem_Icc (integrable_const (1 : ℝ))).congr
      (.of_forall fun x ↦ by simp)
  have hinner : Integrable (fun x : ℝ ↦
      ∫ uj : Bool × Bool, (x - η.eval (channelOutput x uj.1 uj.2)) ^ 2 ∂(channelKernel γ φ x))
      μX :=
    hint_err.integral_compProd
  have hconst_c : c * ∫ x : ℝ, γ x ∂μX = ∫ x : ℝ, c * γ x ∂μX := by
    rw [integral_const_mul]
  have hconst_d : d * ∫ x : ℝ, (γ x * φ.β + (1 - γ x) * φ.α) ∂μX =
      ∫ x : ℝ, d * (γ x * φ.β + (1 - γ x) * φ.α) ∂μX := by
    rw [integral_const_mul]
  have hcomb1 : Integrable (fun x : ℝ ↦ c * γ x) μX := hγ_int.const_mul c
  have hcomb2 : Integrable (fun x : ℝ ↦ d * (γ x * φ.β + (1 - γ x) * φ.α)) μX := by
    have ha : Integrable (fun x : ℝ ↦ γ x * φ.β) μX := hγ_int.mul_const φ.β
    have hb : Integrable (fun x : ℝ ↦ (1 - γ x) * φ.α) μX :=
      (((integrable_const (1 : ℝ)).sub hγ_int).mul_const φ.α).congr
        (.of_forall fun x ↦ by dsimp only [Pi.sub_apply])
    exact (ha.add hb).const_mul d
  rw [hconst_c, hconst_d]
  have hadd1 := integral_add hinner hcomb1
  have hsub1 := integral_sub (hinner.add hcomb1) hcomb2
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hsub1
  rw [← hadd1, ← hsub1]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_channelKernel]
  simp only [channelOutput_true, channelOutput_false_true, channelOutput_false_false,
    GeneralEstimator.eval_blocked, GeneralEstimator.eval_val, GeneralEstimator.eval_idle]
  ring

/-- Specializing `objective_eq_integral_general` to the paper's estimator class
`EstimatorPolicy xHat` (`eq:cost_reactive`). -/
theorem objective_eq_integral_reactive {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {c d : ℝ} (γ : SensorPolicy) (xHat : ℝ × ℝ) (θ : ℝ × ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) :
    objective μX c d γ (EstimatorPolicy xHat) (reactiveJammer θ hθ) =
      ∫ x : ℝ, (γ x * (θ.2 * (x - xHat.2) ^ 2 + c - d * θ.2) +
        (1 - γ x) * (θ.1 * (x - xHat.2) ^ 2 + (1 - θ.1) * (x - xHat.1) ^ 2 -
          d * θ.1)) ∂μX := by
  have hη2 : Integrable (fun x : ℝ ↦ (x - (EstimatorPolicy xHat).onVal x) ^ 2) μX := by
    simp
  rw [objective_eq_integral_general γ (EstimatorPolicy xHat) (reactiveJammer θ hθ) hX2 hη2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [EstimatorPolicy_onVal, EstimatorPolicy_xHat₀, EstimatorPolicy_xHat₁,
    reactiveJammer_α, reactiveJammer_β, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add]
  ring

/-- Specializing `objective_eq_integral_general` to an agnostic jammer `φ₀ ∈ [0, 1]`
(Section III proof of `prop:threshold`). -/
theorem objective_eq_integral_agnostic {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {c d : ℝ} (γ : SensorPolicy) (xHat : ℝ × ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) :
    objective μX c d γ (EstimatorPolicy xHat) (agnosticJammer φ₀ hφ) =
      ∫ x : ℝ, ((1 - φ₀) * (x - xHat.1) ^ 2 * (1 - γ x) + c * γ x) ∂μX +
        φ₀ * (∫ x : ℝ, (x - xHat.2) ^ 2 ∂μX - d) := by
  have hη2 : Integrable (fun x : ℝ ↦ (x - (EstimatorPolicy xHat).onVal x) ^ 2) μX := by
    simp
  rw [objective_eq_integral_general γ (EstimatorPolicy xHat) (agnosticJammer φ₀ hφ) hX2 hη2]
  have hX1 : Integrable (fun x : ℝ ↦ x) μX := by
    have hdom : Integrable (fun x : ℝ ↦ 1 + x ^ 2) μX := (integrable_const (1 : ℝ)).add hX2
    refine hdom.mono' measurable_id.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg x, sq_abs x]
  have hsub : ∀ a : ℝ, Integrable (fun x : ℝ ↦ (x - a) ^ 2) μX := fun a ↦
    ((hX2.add (hX1.const_mul (-2 * a))).add (integrable_const (a ^ 2))).congr
      (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have h1 : Integrable (fun x : ℝ ↦ (1 - φ₀) * (x - xHat.1) ^ 2 * (1 - γ x) + c * γ x) μX := by
    have hb1 : Integrable (fun x : ℝ ↦ (1 - φ₀) * (x - xHat.1) ^ 2 * (1 - γ x)) μX :=
      (integrable_mul_of_mem_Icc (measurable_const.sub γ.measurable)
        (fun x ↦ ⟨sub_nonneg.mpr (γ.le_one x), sub_le_self 1 (γ.nonneg x)⟩)
        ((hsub xHat.1).const_mul (1 - φ₀))).congr (.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply]; ring)
    have hb2 : Integrable (fun x : ℝ ↦ c * γ x) μX :=
      (integrable_mul_of_mem_Icc γ.measurable γ.mem_Icc (integrable_const c)).congr
        (.of_forall fun x ↦ by dsimp only; ring)
    exact hb1.add hb2
  have h2 : Integrable (fun x : ℝ ↦ φ₀ * ((x - xHat.2) ^ 2 - d)) μX :=
    ((hsub xHat.2).sub (integrable_const d)).const_mul φ₀
  have hrhs : ∫ x : ℝ, (φ₀ * ((x - xHat.2) ^ 2 - d)) ∂μX =
      φ₀ * (∫ x : ℝ, (x - xHat.2) ^ 2 ∂μX - d) := by
    rw [integral_const_mul]
    have hs := integral_sub (hsub xHat.2) (integrable_const d)
    rw [hs, integral_const]
    simp
  have hadd := integral_add h1 h2
  rw [← hrhs, ← hadd]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [EstimatorPolicy_onVal, EstimatorPolicy_xHat₀, EstimatorPolicy_xHat₁,
    agnosticJammer_α, agnosticJammer_β, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add]
  ring

/-- Reducing any general estimator `η` to `EstimatorPolicy (η.xHat₀, η.xHat₁)` never increases
the objective `objective` (since `0 ≤ (X - η.onVal X)²`). -/
theorem objective_estimatorPolicy_le_general {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {c d : ℝ} (γ : SensorPolicy) (η : GeneralEstimator) (φ : JammerPolicy)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX)
    (hη2 : Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) μX) :
    objective μX c d γ (EstimatorPolicy (η.xHat₀, η.xHat₁)) φ ≤
      objective μX c d γ η φ := by
  have hη0 : Integrable (fun x : ℝ ↦ (x - (EstimatorPolicy (η.xHat₀, η.xHat₁)).onVal x) ^ 2) μX :=
    by simp
  rw [objective_eq_integral_general γ (EstimatorPolicy (η.xHat₀, η.xHat₁)) φ hX2 hη0,
    objective_eq_integral_general γ η φ hX2 hη2]
  have hX1 : Integrable (fun x : ℝ ↦ x) μX := by
    have hdom : Integrable (fun x : ℝ ↦ 1 + x ^ 2) μX := (integrable_const (1 : ℝ)).add hX2
    refine hdom.mono' measurable_id.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg x, sq_abs x]
  have hsub : ∀ a : ℝ, Integrable (fun x : ℝ ↦ (x - a) ^ 2) μX := fun a ↦
    ((hX2.add (hX1.const_mul (-2 * a))).add (integrable_const (a ^ 2))).congr
      (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have hL : Integrable (fun x ↦
      γ x * ((1 - φ.β) * (x - id x) ^ 2 + φ.β * (x - η.xHat₁) ^ 2 + c - d * φ.β) +
      (1 - γ x) * ((1 - φ.α) * (x - η.xHat₀) ^ 2 + φ.α * (x - η.xHat₁) ^ 2 - d * φ.α)) μX := by
    have hA : Integrable (fun x ↦
        (1 - φ.β) * (x - id x) ^ 2 + φ.β * (x - η.xHat₁) ^ 2 + c - d * φ.β) μX :=
      (((hη0.const_mul (1 - φ.β)).add ((hsub η.xHat₁).const_mul φ.β)).add
        (integrable_const c)).sub (integrable_const (d * φ.β))
    have hB : Integrable (fun x ↦
        (1 - φ.α) * (x - η.xHat₀) ^ 2 + φ.α * (x - η.xHat₁) ^ 2 - d * φ.α) μX :=
      (((hsub η.xHat₀).const_mul (1 - φ.α)).add ((hsub η.xHat₁).const_mul φ.α)).sub
        (integrable_const (d * φ.α))
    exact (integrable_mul_of_mem_Icc γ.measurable γ.mem_Icc hA).add
      (integrable_mul_of_mem_Icc (measurable_const.sub γ.measurable)
        (fun x ↦ ⟨sub_nonneg.mpr (γ.le_one x), sub_le_self 1 (γ.nonneg x)⟩) hB)
  have hR : Integrable (fun x ↦
      γ x * ((1 - φ.β) * (x - η.onVal x) ^ 2 + φ.β * (x - η.xHat₁) ^ 2 + c - d * φ.β) +
      (1 - γ x) * ((1 - φ.α) * (x - η.xHat₀) ^ 2 + φ.α * (x - η.xHat₁) ^ 2 - d * φ.α)) μX := by
    have hA : Integrable (fun x ↦
        (1 - φ.β) * (x - η.onVal x) ^ 2 + φ.β * (x - η.xHat₁) ^ 2 + c - d * φ.β) μX :=
      (((hη2.const_mul (1 - φ.β)).add ((hsub η.xHat₁).const_mul φ.β)).add
        (integrable_const c)).sub (integrable_const (d * φ.β))
    have hB : Integrable (fun x ↦
        (1 - φ.α) * (x - η.xHat₀) ^ 2 + φ.α * (x - η.xHat₁) ^ 2 - d * φ.α) μX :=
      (((hsub η.xHat₀).const_mul (1 - φ.α)).add ((hsub η.xHat₁).const_mul φ.α)).sub
        (integrable_const (d * φ.α))
    exact (integrable_mul_of_mem_Icc γ.measurable γ.mem_Icc hA).add
      (integrable_mul_of_mem_Icc (measurable_const.sub γ.measurable)
        (fun x ↦ ⟨sub_nonneg.mpr (γ.le_one x), sub_le_self 1 (γ.nonneg x)⟩) hB)
  refine integral_mono hL hR fun x ↦ ?_
  simp only [EstimatorPolicy_onVal, EstimatorPolicy_xHat₀, EstimatorPolicy_xHat₁, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  have h1 : 0 ≤ γ x * ((1 - φ.β) * (x - η.onVal x) ^ 2) :=
    mul_nonneg (γ.nonneg x) (mul_nonneg (sub_nonneg.mpr φ.β_mem.2) (sq_nonneg _))
  linarith

end Papers.arxiv_2204_00148
