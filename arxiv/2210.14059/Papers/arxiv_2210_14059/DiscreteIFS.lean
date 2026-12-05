module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bezuglyi, Palle E. T. Jorgensen,
   "IFS measures on generalized Bratteli diagrams", arXiv:2210.14059,
   https://arxiv.org/abs/2210.14059. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_14059.Measures

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# IFS Measures on Discrete Generalized Bratteli Diagrams

Global and symbolic IFS measures, uniform-contraction coding maps, sharp topological support
criteria with a `[0, 1]` counterexample, the 0-1 edge-diagram representation, discrete Bratteli
IFS measures, eigenrelation and cylinder-product characterizations, non-tail-invariance and
shift-invariance criteria, and infinite stationary witnesses from Section 3 of `arXiv:2210.14059`,
formalized under standard Lean axioms.

## Main declarations

- `IsGlobalIFSMeasure`, `isGlobalIFSMeasure_iff_lintegral`, `IsGlobalIFSMeasure.hasSum_integral`,
  `IsGlobalIFSMeasure.integral_eq_tsum`, `IsGlobalIFSMeasure.map`.
- `symbolicShift`, `symbolicBranch`, `wordIter`, `contractionCoding`, `discreteWeightMeasure`,
  `symbolicProdMeasure`, `isGlobalIFSMeasure_symbolicProdMeasure`, `isGlobalIFSMeasure_map_coding`,
  `map_symbolicProdMeasure_open_ne_zero_iff`,
  `forall_open_map_symbolicProdMeasure_ne_zero_iff_denseRange`, `unitQuarterIFS`,
  `unitQuarterIFSMeasure`, `unitQuarterIFSMeasure_upper_open_eq_zero`.
- `StationaryGenBratteli.edgeZeroOneDiagram`, `StationaryGenBratteli.edgeZeroOneDiagram_isZeroOne`,
  `StationaryGenBratteli.edgeZeroOnePathHomeomorph`.
- `StationaryGenBratteli.IsIFSMeasure`, `StationaryGenBratteli.ifsMeasure`,
  `StationaryGenBratteli.existsUnique_isIFSMeasure_iff`,
  `StationaryGenBratteli.isIFSMeasure_iff_cylinder`,
  `StationaryGenBratteli.not_isIFSMeasure_of_prob_weights_of_prob_measure`,
  `not_isIFSMeasure_biasedWalkPerturbedMeasure`.
- `StationaryGenBratteli.not_isTailInvariant_of_isIFSMeasure_of_summable`,
  `StationaryGenBratteli.isIFSMeasure_map_shift_eq_self_iff`, `biasedWalkColStochIFSMeasure`,
  `biasedWalkProbEdgeIFSMeasure`, `biasedWalkProbEdgeIFSMeasure_map_shift_ne`.

## Source correspondence

Corresponds to `IFS.tex` Section 3 (`\label{s:discrete GBD}`,
lines 1036–1350): `\label{def_IFS measure}`, `\label{eq IFS measure def}`, `\label{eq singleton}`,
`\label{eq P is IFS}`, Proposition 3.2, Remark 3.3, `\label{thm IFS stat BD}`, `\label{eq_meas nu}`,
`\label{eq: q =qP}`, `\label{eq:nu([f])}`, and `\label{thm-IFS-inv}`.
-/

@[expose] public section
open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped Topology BigOperators ENNReal NNReal unitInterval
universe u v
namespace Papers.arxiv_2210_14059

/-! ### 1. Global Iterated Function Systems and Symbolic Coding Measures -/
section GlobalIFS

/-- A Borel measure `μ` on `X` is a global IFS measure for maps `τ : Λ → X → X` and non-negative
weights `p : Λ → ℝ≥0` if `μ = ∑_{i ∈ Λ} p_i (μ ∘ τ_i⁻¹)`. -/
def IsGlobalIFSMeasure {X Λ : Type*} [MeasurableSpace X] (μ : Measure X) (τ : Λ → X → X)
    (p : Λ → ℝ≥0) : Prop := μ = Measure.sum fun i : Λ ↦ (p i : ℝ≥0∞) • μ.map (τ i)
theorem isGlobalIFSMeasure_def {X Λ : Type*} [MeasurableSpace X] (μ : Measure X) (τ : Λ → X → X)
    (p : Λ → ℝ≥0) :
    IsGlobalIFSMeasure μ τ p = (μ = Measure.sum fun i : Λ ↦ (p i : ℝ≥0∞) • μ.map (τ i)) := rfl
@[simp, grind =] theorem isGlobalIFSMeasure_iff {X Λ : Type*} [MeasurableSpace X] {μ : Measure X}
    {τ : Λ → X → X} {p : Λ → ℝ≥0} :
    IsGlobalIFSMeasure μ τ p ↔ μ = Measure.sum fun i : Λ ↦ (p i : ℝ≥0∞) • μ.map (τ i) := Iff.rfl
/-- Setwise characterization of `IsGlobalIFSMeasure` on measurable sets. -/
theorem isGlobalIFSMeasure_iff_apply {X Λ : Type*} [MeasurableSpace X] {μ : Measure X}
    {τ : Λ → X → X} {p : Λ → ℝ≥0} (hτ : ∀ i : Λ, Measurable (τ i)) :
    IsGlobalIFSMeasure μ τ p ↔
      ∀ A : Set X, MeasurableSet A → μ A = ∑' i : Λ, (p i : ℝ≥0∞) * μ (τ i ⁻¹' A) := by
  rw [isGlobalIFSMeasure_iff, Measure.ext_iff]; refine forall₂_congr fun A hA ↦ ?_
  rw [Measure.sum_apply _ hA, tsum_congr fun i ↦ by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (hτ i) hA]]
/-- Non-negative Lebesgue integral characterization of `IsGlobalIFSMeasure`. -/
theorem isGlobalIFSMeasure_iff_lintegral {X Λ : Type*} [MeasurableSpace X] {μ : Measure X}
    {τ : Λ → X → X} {p : Λ → ℝ≥0} (hτ : ∀ i : Λ, Measurable (τ i)) :
    IsGlobalIFSMeasure μ τ p ↔ ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μ = ∑' i : Λ, (p i : ℝ≥0∞) * ∫⁻ x, f (τ i x) ∂μ := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ (isGlobalIFSMeasure_iff_apply hτ).2 fun A hA ↦ ?_⟩
  · conv_lhs => rw [h]
    rw [lintegral_sum_measure]
    exact tsum_congr fun i ↦ by rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (hτ i)]
  · have heq := h (A.indicator 1) (measurable_const.indicator hA)
    rw [lintegral_indicator_one hA] at heq
    exact heq.trans (tsum_congr fun i ↦ congrArg ((p i : ℝ≥0∞) * ·)
      (lintegral_indicator_one (hA.preimage (hτ i))))
/-- `HasSum` Bochner integral identity for Banach-space-valued `L¹(μ)` functions. -/
theorem IsGlobalIFSMeasure.hasSum_integral {X Λ E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {τ : Λ → X → X} {p : Λ → ℝ≥0}
    (hμ : IsGlobalIFSMeasure μ τ p) (hτ : ∀ i : Λ, Measurable (τ i)) {f : X → E}
    (hf : Integrable f μ) :
    HasSum (fun i : Λ ↦ (p i : ℝ) • ∫ x, f (τ i x) ∂μ) (∫ x, f x ∂μ) := by
  let ν : Λ → Measure X := fun i ↦ (p i : ℝ≥0∞) • μ.map (τ i)
  have hf_sum : Integrable f (Measure.sum ν) := hμ ▸ hf
  refine (hμ ▸ hasSum_integral_measure hf_sum).congr_fun fun i ↦ ?_
  by_cases hp0 : p i = 0
  · simp [ν, hp0]
  · have hf_map : Integrable f (μ.map (τ i)) :=
      (integrable_smul_measure (ENNReal.coe_ne_zero.2 hp0) ENNReal.coe_ne_top).1
        (hf_sum.mono_measure (Measure.le_sum ν i))
    rw [show ν i = (p i : ℝ≥0) • μ.map (τ i) from rfl, integral_smul_nnreal_measure,
      NNReal.smul_def, integral_map (hτ i).aemeasurable hf_map.aestronglyMeasurable]
/-- Real-valued Bochner `L¹(μ)` integral identity `∫ f dμ = ∑' i, p_i ∫ f(τ_i x) dμ`. -/
theorem IsGlobalIFSMeasure.integral_eq_tsum {X Λ : Type*} [MeasurableSpace X] {μ : Measure X}
    {τ : Λ → X → X} {p : Λ → ℝ≥0} (hμ : IsGlobalIFSMeasure μ τ p) (hτ : ∀ i : Λ, Measurable (τ i))
    {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∑' i : Λ, (p i : ℝ) * ∫ x, f (τ i x) ∂μ := by
  simpa [smul_eq_mul] using (hμ.hasSum_integral hτ hf).tsum_eq.symm
/-- Pushing forward a global IFS measure along a measurable intertwining map is an IFS measure. -/
theorem IsGlobalIFSMeasure.map {Ω X Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure Ω} {s : Λ → Ω → Ω} {τ : Λ → X → X} {p : Λ → ℝ≥0}
    (hν : IsGlobalIFSMeasure ν s p) (hs : ∀ i : Λ, Measurable (s i))
    (hτ : ∀ i : Λ, Measurable (τ i)) {F : Ω → X} (hF : Measurable F)
    (hconj : ∀ (i : Λ) (ω : Ω), F (s i ω) = τ i (F ω)) : IsGlobalIFSMeasure (ν.map F) τ p := by
  rw [isGlobalIFSMeasure_iff_apply hτ]; intro A hA
  rw [Measure.map_apply hF hA, (isGlobalIFSMeasure_iff_apply hs).1 hν (F ⁻¹' A) (hA.preimage hF)]
  exact tsum_congr fun i ↦ congrArg ((p i : ℝ≥0∞) * ·)
    (by rw [Measure.map_apply hF (hA.preimage (hτ i))]; congr 1; ext ω; simp [hconj i ω])

/-! ### 2. Symbolic Encoding Space, Contraction Coding Map, and Support Criterion -/

/-- One-sided left shift `S(ω_0, ω_1, …) = (ω_1, ω_2, …)` on `ℕ → Λ`. -/
def symbolicShift {Λ : Type*} (ω : ℕ → Λ) : ℕ → Λ := fun n ↦ ω (n + 1)
theorem symbolicShift_def {Λ : Type*} (ω : ℕ → Λ) : symbolicShift ω = fun n ↦ ω (n + 1) := rfl
@[simp, grind =] theorem symbolicShift_apply {Λ : Type*} (ω : ℕ → Λ) (n : ℕ) :
    symbolicShift ω n = ω (n + 1) := rfl
/-- Inverse branch `s_i(ω_0, ω_1, …) = (i, ω_0, ω_1, …)` prepending symbol `i`. -/
def symbolicBranch {Λ : Type*} (i : Λ) (ω : ℕ → Λ) : ℕ → Λ | 0 => i | n + 1 => ω n
@[simp, grind =] theorem symbolicBranch_zero {Λ : Type*} (i : Λ) (ω : ℕ → Λ) :
    symbolicBranch i ω 0 = i := rfl
@[simp, grind =] theorem symbolicBranch_succ {Λ : Type*} (i : Λ) (ω : ℕ → Λ) (n : ℕ) :
    symbolicBranch i ω (n + 1) = ω n := rfl
@[simp, grind =] theorem symbolicShift_symbolicBranch {Λ : Type*} (i : Λ) (ω : ℕ → Λ) :
    symbolicShift (symbolicBranch i ω) = ω := rfl
@[simp, grind =] theorem symbolicBranch_zero_symbolicShift {Λ : Type*} (ω : ℕ → Λ) :
    symbolicBranch (ω 0) (symbolicShift ω) = ω := by ext n; cases n <;> rfl
theorem injective_symbolicBranch {Λ : Type*} (i : Λ) : Injective (symbolicBranch i) :=
  fun _ _ h ↦ by simpa using congrArg symbolicShift h
theorem range_symbolicBranch {Λ : Type*} (i : Λ) :
    range (symbolicBranch i) = {ω : ℕ → Λ | ω 0 = i} := by
  ext ω; simp only [mem_range, mem_ofPred_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨symbolicShift ω, by rw [← h]; simp⟩⟩
theorem pairwise_disjoint_range_symbolicBranch {Λ : Type*} :
    Pairwise (Disjoint on (fun i : Λ ↦ range (symbolicBranch i))) := fun _ _ hne ↦ by
  rw [Function.onFun, range_symbolicBranch, range_symbolicBranch, disjoint_left]
  exact fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
theorem iUnion_range_symbolicBranch {Λ : Type*} :
    (⋃ i : Λ, range (symbolicBranch i)) = (univ : Set (ℕ → Λ)) :=
  eq_univ_of_forall fun ω ↦ mem_iUnion.2 ⟨ω 0, symbolicShift ω, symbolicBranch_zero_symbolicShift ω⟩
@[fun_prop] theorem measurable_symbolicShift {Λ : Type*} [MeasurableSpace Λ] :
    Measurable (symbolicShift (Λ := Λ)) := measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)
@[fun_prop] theorem measurable_symbolicBranch {Λ : Type*} [MeasurableSpace Λ] (i : Λ) :
    Measurable (symbolicBranch i) :=
  measurable_pi_iff.2 fun | 0 => measurable_const | n + 1 => measurable_pi_apply n
@[fun_prop] theorem continuous_symbolicShift {Λ : Type*} [TopologicalSpace Λ] :
    Continuous (symbolicShift (Λ := Λ)) := continuous_pi fun n ↦ continuous_apply (n + 1)
@[fun_prop] theorem continuous_symbolicBranch {Λ : Type*} [TopologicalSpace Λ] (i : Λ) :
    Continuous (symbolicBranch i) :=
  continuous_pi fun | 0 => continuous_const | n + 1 => continuous_apply n

/-- Finite-word composition `τ_{ω_0} ∘ ⋯ ∘ τ_{ω_{n-1}}` along `ω : ℕ → Λ`. -/
def wordIter {Λ X : Type*} (τ : Λ → X → X) (ω : ℕ → Λ) : ℕ → X → X
  | 0, x => x | n + 1, x => τ (ω 0) (wordIter τ (symbolicShift ω) n x)
@[simp, grind =] theorem wordIter_zero {Λ X : Type*} (τ : Λ → X → X) (ω : ℕ → Λ) (x : X) :
    wordIter τ ω 0 x = x := rfl
@[simp, grind =] theorem wordIter_succ {Λ X : Type*} (τ : Λ → X → X) (ω : ℕ → Λ) (n : ℕ) (x : X) :
    wordIter τ ω (n + 1) x = τ (ω 0) (wordIter τ (symbolicShift ω) n x) := rfl
@[simp, grind =] theorem wordIter_symbolicBranch_succ {Λ X : Type*} (τ : Λ → X → X) (i : Λ)
    (ω : ℕ → Λ) (n : ℕ) (x : X) :
    wordIter τ (symbolicBranch i ω) (n + 1) x = τ i (wordIter τ ω n x) := rfl
theorem wordIter_succ_right {Λ X : Type*} (τ : Λ → X → X) :
    ∀ (ω : ℕ → Λ) (n : ℕ) (x : X), wordIter τ ω (n + 1) x = wordIter τ ω n (τ (ω n) x)
  | _, 0, _ => rfl
  | ω, n + 1, x => by rw [wordIter_succ, wordIter_succ_right τ _ n x]; rfl
private lemma wordIter_congr_of_lt {Λ X : Type*} (τ : Λ → X → X) :
    ∀ {n : ℕ} {ω₁ ω₂ : ℕ → Λ}, (∀ k < n, ω₁ k = ω₂ k) →
      ∀ x : X, wordIter τ ω₁ n x = wordIter τ ω₂ n x
  | 0, _, _, _, _ => rfl
  | n + 1, _, _, h, x => by
    rw [wordIter_succ, wordIter_succ, h 0 (Nat.zero_lt_succ n)]
    exact congrArg _ (wordIter_congr_of_lt τ (fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)) x)
private lemma lipschitzWith_wordIter {Λ X : Type*} [MetricSpace X] {τ : Λ → X → X} {K : ℝ≥0}
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) :
    ∀ (n : ℕ) (ω : ℕ → Λ), LipschitzWith (K ^ n) (wordIter τ ω n)
  | 0, _ => by rw [pow_zero]; exact LipschitzWith.id
  | n + 1, ω => by rw [pow_succ']; exact (hτ (ω 0)).comp (lipschitzWith_wordIter hτ n _)

section ContractionCoding
variable {Λ X : Type*} [MetricSpace X]
private lemma bounded_dist_wordIter {τ : Λ → X → X} {K : ℝ≥0}
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) (n : ℕ) (ω : ℕ → Λ) (x y : X)
    {C : ℝ} (hC : ∀ a b : X, dist a b ≤ C) :
    dist (wordIter τ ω n x) (wordIter τ ω n y) ≤ (K : ℝ) ^ n * C := by
  have hlip := (lipschitzWith_wordIter hτ n ω).dist_le_mul x y; rw [NNReal.coe_pow] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left (hC x y) (pow_nonneg (NNReal.coe_nonneg K) n))
variable [BoundedSpace X]
/-- Uniform contraction iterates `n ↦ wordIter τ ω n x₀` are Cauchy in a bounded metric space. -/
theorem cauchySeq_wordIter {τ : Λ → X → X} {K : ℝ≥0} (hK : K < 1)
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) (ω : ℕ → Λ) (x₀ : X) :
    CauchySeq (fun n ↦ wordIter τ ω n x₀) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (BoundedSpace.bounded_univ (α := X))
  refine cauchySeq_of_le_geometric (K : ℝ) C hK fun n ↦ ?_
  rw [wordIter_succ_right, mul_comm]
  exact bounded_dist_wordIter hτ n ω x₀ (τ (ω n) x₀) fun a b ↦ hC (mem_univ a) (mem_univ b)
variable [CompleteSpace X] [Nonempty X]
/-- Canonical coding map `F : (ℕ → Λ) → X` for uniform contractions on a complete bounded space. -/
noncomputable def contractionCoding (τ : Λ → X → X) {K : ℝ≥0} (hK : K < 1)
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) (ω : ℕ → Λ) : X :=
  (cauchySeq_tendsto_of_complete (cauchySeq_wordIter hK hτ ω (Classical.arbitrary X))).choose
/-- `wordIter τ ω n x` converges to `contractionCoding τ hK hτ ω` for every `x : X`. -/
theorem tendsto_wordIter_contractionCoding (τ : Λ → X → X) {K : ℝ≥0} (hK : K < 1)
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) (ω : ℕ → Λ) (x : X) :
    Tendsto (fun n ↦ wordIter τ ω n x) atTop (𝓝 (contractionCoding τ hK hτ ω)) := by
  let x₀ : X := Classical.arbitrary X
  have hx₀ : Tendsto (fun n ↦ wordIter τ ω n x₀) atTop (𝓝 (contractionCoding τ hK hτ ω)) :=
    (cauchySeq_tendsto_of_complete (cauchySeq_wordIter hK hτ ω x₀)).choose_spec
  rw [Metric.tendsto_nhds] at hx₀ ⊢; intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n * dist x x₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg K) hK).mul_const _
  filter_upwards [hx₀ (ε / 2) (half_pos hε), (Metric.tendsto_nhds.1 hpow) (ε / 2) (half_pos hε)]
    with n hn₁ hn₂
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (NNReal.coe_nonneg K) n)
    dist_nonneg)] at hn₂
  have hlip := (lipschitzWith_wordIter hτ n ω).dist_le_mul x x₀; rw [NNReal.coe_pow] at hlip
  linarith [dist_triangle (wordIter τ ω n x) (wordIter τ ω n x₀) (contractionCoding τ hK hτ ω)]
/-- `contractionCoding` intertwines `symbolicBranch i` with `τ i`. -/
@[simp, grind =] theorem contractionCoding_symbolicBranch (τ : Λ → X → X) {K : ℝ≥0} (hK : K < 1)
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) (i : Λ) (ω : ℕ → Λ) :
    contractionCoding τ hK hτ (symbolicBranch i ω) = τ i (contractionCoding τ hK hτ ω) :=
  tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2
      (tendsto_wordIter_contractionCoding τ hK hτ (symbolicBranch i ω) (Classical.arbitrary X)))
    ((hτ i).continuous.continuousAt.tendsto.comp
      (tendsto_wordIter_contractionCoding τ hK hτ ω (Classical.arbitrary X)))
private lemma contractionCoding_eq_wordIter (τ : Λ → X → X) {K : ℝ≥0} (hK : K < 1)
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) :
    ∀ (n : ℕ) (ω : ℕ → Λ),
      contractionCoding τ hK hτ ω = wordIter τ ω n (contractionCoding τ hK hτ (fun k ↦ ω (n + k)))
  | 0, _ => by simp
  | n + 1, ω => by
    conv_lhs => rw [← symbolicBranch_zero_symbolicShift ω]
    rw [contractionCoding_symbolicBranch, wordIter_succ,
      contractionCoding_eq_wordIter τ hK hτ n (symbolicShift ω),
      show (fun k ↦ symbolicShift ω (n + k)) = fun k ↦ ω (n + 1 + k) from
        funext fun k ↦ by simp [symbolicShift, Nat.add_right_comm n 1 k]]
/-- `⋂ n, closure (range (wordIter τ ω n)) = {contractionCoding τ hK hτ ω}`. -/
theorem iInter_closure_range_wordIter (τ : Λ → X → X) {K : ℝ≥0} (hK : K < 1)
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) (ω : ℕ → Λ) :
    (⋂ n : ℕ, closure (range (wordIter τ ω n))) = {contractionCoding τ hK hτ ω} := by
  ext y; simp only [mem_iInter, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy n ↦ subset_closure ?_⟩
  · obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (BoundedSpace.bounded_univ (α := X))
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have hpow : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n * C) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg K) hK).mul_const C
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 hpow) (ε / 2) (half_pos hε)).exists
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (NNReal.coe_nonneg K) n)
      (dist_nonneg.trans (hC (mem_univ y) (mem_univ y))))] at hn
    obtain ⟨_, ⟨x, rfl⟩, hzy⟩ := Metric.mem_closure_iff.1 (hy n) (ε / 2) (half_pos hε)
    rw [contractionCoding_eq_wordIter τ hK hτ n ω]
    have hb := bounded_dist_wordIter hτ n ω x (contractionCoding τ hK hτ (fun k ↦ ω (n + k)))
      fun a b ↦ hC (mem_univ a) (mem_univ b)
    linarith [dist_triangle y (wordIter τ ω n x)
      (wordIter τ ω n (contractionCoding τ hK hτ (fun k ↦ ω (n + k))))]
  · rw [hy, contractionCoding_eq_wordIter τ hK hτ n ω]; exact mem_range_self _
/-- Continuity of `contractionCoding τ hK hτ` when `Λ` carries the discrete topology. -/
@[fun_prop] theorem continuous_contractionCoding [TopologicalSpace Λ] [DiscreteTopology Λ]
    (τ : Λ → X → X) {K : ℝ≥0} (hK : K < 1) (hτ : ∀ i : Λ, LipschitzWith K (τ i)) :
    Continuous (contractionCoding τ hK hτ) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (BoundedSpace.bounded_univ (α := X))
  let x₀ : X := Classical.arbitrary X
  have hC0 : 0 ≤ C := (dist_nonneg (x := x₀) (y := x₀)).trans (hC (mem_univ x₀) (mem_univ x₀))
  rw [continuous_iff_continuousAt]; intro ω; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg K) hK).mul_const C
  obtain ⟨N, hN⟩ := ((Metric.tendsto_nhds.1 hpow) ε hε).exists
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (NNReal.coe_nonneg K) N) hC0)] at hN
  have hUo : IsOpen (⋂ k : Fin N, (fun ω' : ℕ → Λ ↦ ω' k.1) ⁻¹' {ω k.1}) :=
    isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.1)
  refine Filter.eventually_of_mem (hUo.mem_nhds (mem_iInter.2 fun _ ↦ rfl)) fun ω' hω' ↦ ?_
  rw [contractionCoding_eq_wordIter τ hK hτ N ω', contractionCoding_eq_wordIter τ hK hτ N ω,
    wordIter_congr_of_lt τ fun k hk ↦ by simpa using mem_iInter.1 hω' ⟨k, hk⟩]
  exact (bounded_dist_wordIter hτ N ω _ _ fun a b ↦ hC (mem_univ a) (mem_univ b)).trans_lt hN
end ContractionCoding

/-- On a compact nonempty metric space, `⋂ n, range (wordIter τ ω (n + 1))` is the singleton
`{contractionCoding τ hK hτ ω}`. -/
theorem iInter_range_wordIter_of_compactSpace {Λ X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (τ : Λ → X → X) {K : ℝ≥0} (hK : K < 1)
    (hτ : ∀ i : Λ, LipschitzWith K (τ i)) (ω : ℕ → Λ) :
    (⋂ n : ℕ, range (wordIter τ ω (n + 1))) = {contractionCoding τ hK hτ ω} := by
  ext y; simp only [mem_iInter, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy n ↦ ?_⟩
  · have hmem : y ∈ ⋂ n : ℕ, closure (range (wordIter τ ω n)) := mem_iInter.2 fun
      | 0 => subset_closure ⟨y, rfl⟩ | n + 1 => subset_closure (hy n)
    rwa [iInter_closure_range_wordIter τ hK hτ ω, mem_singleton_iff] at hmem
  · rw [hy, contractionCoding_eq_wordIter τ hK hτ (n + 1) ω]; exact mem_range_self _

/-- Discrete weighted measure `∑_{i ∈ Λ} p_i δ_i` on `Λ`. -/
noncomputable def discreteWeightMeasure {Λ : Type*} [MeasurableSpace Λ] (p : Λ → ℝ≥0) :
    Measure Λ := Measure.sum fun i : Λ ↦ (p i : ℝ≥0∞) • Measure.dirac i
theorem discreteWeightMeasure_def {Λ : Type*} [MeasurableSpace Λ] (p : Λ → ℝ≥0) :
    discreteWeightMeasure p = Measure.sum fun i : Λ ↦ (p i : ℝ≥0∞) • Measure.dirac i := rfl
@[simp, grind =] theorem discreteWeightMeasure_singleton {Λ : Type*} [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] (p : Λ → ℝ≥0) (i : Λ) : discreteWeightMeasure p {i} = p i := by
  classical
  rw [discreteWeightMeasure_def, Measure.sum_apply _ (measurableSet_singleton i)]
  have hterm : ∀ j : Λ, ((p j : ℝ≥0∞) • Measure.dirac j) {i} =
      if j = i then (p i : ℝ≥0∞) else 0 := fun j ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton i)]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp_rw [hterm, tsum_ite_eq]
theorem discreteWeightMeasure_univ {Λ : Type*} [MeasurableSpace Λ] (p : Λ → ℝ≥0) :
    discreteWeightMeasure p univ = ∑' i : Λ, (p i : ℝ≥0∞) := by
  rw [discreteWeightMeasure_def, Measure.sum_apply _ MeasurableSet.univ]; simp
theorem isProbabilityMeasure_discreteWeightMeasure {Λ : Type*} [MeasurableSpace Λ] {p : Λ → ℝ≥0}
    (hp : ∑' i : Λ, (p i : ℝ≥0∞) = 1) : IsProbabilityMeasure (discreteWeightMeasure p) :=
  ⟨(discreteWeightMeasure_univ p).trans hp⟩
/-- Infinite i.i.d. product measure `ℙ = p × p × ⋯` on `ℕ → Λ`. -/
noncomputable def symbolicProdMeasure {Λ : Type*} [MeasurableSpace Λ] (p : Λ → ℝ≥0) :
    Measure (ℕ → Λ) := Measure.infinitePi fun _ : ℕ ↦ discreteWeightMeasure p
theorem symbolicProdMeasure_def {Λ : Type*} [MeasurableSpace Λ] (p : Λ → ℝ≥0) :
    symbolicProdMeasure p = Measure.infinitePi fun _ : ℕ ↦ discreteWeightMeasure p := rfl
theorem isProbabilityMeasure_symbolicProdMeasure {Λ : Type*} [MeasurableSpace Λ] {p : Λ → ℝ≥0}
    (hp : ∑' i : Λ, (p i : ℝ≥0∞) = 1) : IsProbabilityMeasure (symbolicProdMeasure p) := by
  have _ : ∀ _ : ℕ, IsProbabilityMeasure (discreteWeightMeasure p) := fun _ ↦
    isProbabilityMeasure_discreteWeightMeasure hp
  rw [symbolicProdMeasure_def]; infer_instance
private lemma prod_preimage_succ {M : Type*} [CommMonoid M] (u : Finset ℕ) (hu : (0 : ℕ) ∉ u)
    (f : ℕ → M) :
    ∏ k ∈ u.preimage Nat.succ Nat.succ_injective.injOn, f (k + 1) = ∏ n ∈ u, f n :=
  Finset.prod_nbij Nat.succ (fun _ hk ↦ Finset.mem_preimage.1 hk) (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun _ hn ↦ let ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hu (h ▸ hn))
      ⟨k, Finset.mem_preimage.2 (hk ▸ hn), hk.symm⟩) (fun _ _ ↦ rfl)
/-- The infinite product measure `ℙ = p × p × ⋯` on `ℕ → Λ` is a global IFS measure for
`symbolicBranch` with weights `p`. -/
theorem isGlobalIFSMeasure_symbolicProdMeasure {Λ : Type*} [MeasurableSpace Λ]
    {p : Λ → ℝ≥0} (hp : ∑' i : Λ, (p i : ℝ≥0∞) = 1) :
    IsGlobalIFSMeasure (symbolicProdMeasure p) symbolicBranch p := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (discreteWeightMeasure p) := fun _ ↦
    isProbabilityMeasure_discreteWeightMeasure hp
  rw [isGlobalIFSMeasure_iff]; symm; rw [symbolicProdMeasure_def]
  refine Measure.eq_infinitePi (hμ := hprob) (fun _ : ℕ ↦ discreteWeightMeasure p) fun s t ht ↦ ?_
  have hpi : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦ ht i
  rw [Measure.sum_apply _ hpi]; classical
  let s' : Finset ℕ := (s.erase 0).preimage Nat.succ Nat.succ_injective.injOn
  have hpre : ∀ i : Λ, symbolicBranch i ⁻¹' ((s : Set ℕ).pi t) =
      if (0 : ℕ) ∈ s → i ∈ t 0 then (s' : Set ℕ).pi (fun k ↦ t (k + 1)) else ∅ := fun i ↦ by
    split_ifs with hi
    · ext ω; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_preimage,
        Finset.mem_erase]
      exact ⟨fun h k hk ↦ h (k + 1) hk.2, fun h n hn ↦ match n with
        | 0 => by simpa using hi hn | k + 1 => h k ⟨Nat.succ_ne_zero k, hn⟩⟩
    · push Not at hi; ext ω
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_empty_iff_false, iff_false]
      exact fun h ↦ hi.2 (h 0 hi.1)
  have hterm : ∀ i : Λ, ((p i : ℝ≥0∞) •
      (Measure.infinitePi fun _ : ℕ ↦ discreteWeightMeasure p).map (symbolicBranch i))
      ((s : Set ℕ).pi t) = (if (0 : ℕ) ∈ s → i ∈ t 0 then (p i : ℝ≥0∞) else 0) *
        ∏ k ∈ s', discreteWeightMeasure p (t (k + 1)) := fun i ↦ by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_symbolicBranch i) hpi, hpre i]
    split_ifs <;> [rw [Measure.infinitePi_pi (hμ := hprob) _ fun k _ ↦ ht (k + 1)]; simp]
  have hps' : ∏ k ∈ s', discreteWeightMeasure p (t (k + 1)) =
      ∏ n ∈ s.erase 0, discreteWeightMeasure p (t n) :=
    prod_preimage_succ (s.erase 0) (Finset.notMem_erase 0 s) fun n ↦ discreteWeightMeasure p (t n)
  rw [tsum_congr hterm, ENNReal.tsum_mul_right, hps']
  by_cases h0 : (0 : ℕ) ∈ s
  · have ht0 : (∑' i : Λ, if (0 : ℕ) ∈ s → i ∈ t 0 then (p i : ℝ≥0∞) else 0) =
        discreteWeightMeasure p (t 0) := by
      rw [discreteWeightMeasure_def, Measure.sum_apply _ (ht 0)]
      exact tsum_congr fun i ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (ht 0)]
        by_cases hi : i ∈ t 0 <;> simp [h0, hi]
    rw [ht0, Finset.mul_prod_erase s (fun n ↦ discreteWeightMeasure p (t n)) h0]
  · simp [h0, hp]
/-- Pushforward of `symbolicProdMeasure p` along a measurable intertwining coding map `F` is a
probability global IFS measure on any countable alphabet `Λ`. -/
theorem isGlobalIFSMeasure_map_coding {Λ X : Type*} [MeasurableSpace Λ] [MeasurableSpace X]
    {τ : Λ → X → X} (hτ : ∀ i : Λ, Measurable (τ i)) {F : (ℕ → Λ) → X} (hF : Measurable F)
    (hconj : ∀ (i : Λ) (ω : ℕ → Λ), F (symbolicBranch i ω) = τ i (F ω)) {p : Λ → ℝ≥0}
    (hp : ∑' i : Λ, (p i : ℝ≥0∞) = 1) :
    IsProbabilityMeasure ((symbolicProdMeasure p).map F) ∧
      IsGlobalIFSMeasure ((symbolicProdMeasure p).map F) τ p := by
  have _ : IsProbabilityMeasure (symbolicProdMeasure p) :=
    isProbabilityMeasure_symbolicProdMeasure hp
  exact ⟨(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance,
    (isGlobalIFSMeasure_symbolicProdMeasure hp).map measurable_symbolicBranch hτ hF hconj⟩
/-- Open-set positivity criterion for `(symbolicProdMeasure p).map F` when `p > 0` and `F` is
continuous: an open set `U` has positive measure iff `U` meets `range F`. -/
theorem map_symbolicProdMeasure_open_ne_zero_iff {Λ X : Type*} [TopologicalSpace Λ]
    [MeasurableSpace Λ] [MeasurableSingletonClass Λ] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {p : Λ → ℝ≥0} (hp_pos : ∀ i : Λ, 0 < p i)
    (hp : ∑' i : Λ, (p i : ℝ≥0∞) = 1) {F : (ℕ → Λ) → X} (hF : Continuous F)
    (hF_meas : Measurable F) {U : Set X} (hU : IsOpen U) :
    ((symbolicProdMeasure p).map F) U ≠ 0 ↔ (U ∩ range F).Nonempty := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (discreteWeightMeasure p) := fun _ ↦
    isProbabilityMeasure_discreteWeightMeasure hp
  rw [Measure.map_apply hF_meas hU.measurableSet]
  refine ⟨fun hne ↦ ?_, fun ⟨_, hxU, ⟨ω, hωeq⟩⟩ ↦ ?_⟩
  · by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpre : F ⁻¹' U = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
      have hm : F ω ∈ U ∩ range F := ⟨hω, mem_range_self ω⟩; rw [hemp] at hm; exact hm
    exact hne (by rw [hpre, measure_empty])
  · subst hωeq; obtain ⟨s, t, ht, hsub⟩ := isOpen_pi_iff.1 (hU.preimage hF) ω hxU
    have hsub_sing : (s : Set ℕ).pi (fun n ↦ ({ω n} : Set Λ)) ⊆ F ⁻¹' U := fun ω' hω' ↦
      hsub fun n hn ↦ (hω' n hn : ω' n = ω n).symm ▸ (ht n hn).2
    have hpos : 0 < symbolicProdMeasure p ((s : Set ℕ).pi fun n ↦ ({ω n} : Set Λ)) := by
      rw [symbolicProdMeasure_def,
        Measure.infinitePi_pi (hμ := hprob) _ fun n _ ↦ measurableSet_singleton (ω n)]
      exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun n _ ↦ by
        rw [discreteWeightMeasure_singleton]; exact (ENNReal.coe_pos.2 (hp_pos (ω n))).ne')
    exact (hpos.trans_le (measure_mono hsub_sing)).ne'
/-- Sharp full-support criterion: every nonempty open set has positive mass iff `DenseRange F`. -/
theorem forall_open_map_symbolicProdMeasure_ne_zero_iff_denseRange {Λ X : Type*}
    [TopologicalSpace Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {p : Λ → ℝ≥0} (hp_pos : ∀ i : Λ, 0 < p i)
    (hp : ∑' i : Λ, (p i : ℝ≥0∞) = 1) {F : (ℕ → Λ) → X} (hF : Continuous F)
    (hF_meas : Measurable F) :
    (∀ U : Set X, IsOpen U → U.Nonempty → ((symbolicProdMeasure p).map F) U ≠ 0) ↔
      DenseRange F := by
  rw [DenseRange, dense_iff_inter_open]
  exact forall₃_congr fun U hU _ ↦ map_symbolicProdMeasure_open_ne_zero_iff hp_pos hp hF hF_meas hU

/-! #### Counterexample on `[0, 1]` to Unconditional Full Support -/

/-- Two injective `1/4`-contractions on `unitInterval` mapping `[0, 1]` into `[0, 1/2]`. -/
noncomputable def unitQuarterIFS (b : Bool) (x : I) : I :=
  ⟨if b then x.1 / 4 + 1 / 4 else x.1 / 4, by
    rcases x with ⟨_, _, _⟩; cases b <;> simp <;> constructor <;> linarith⟩
theorem lipschitzWith_unitQuarterIFS (b : Bool) :
    LipschitzWith (1 / 4 : ℝ≥0) (unitQuarterIFS b) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change |((unitQuarterIFS b x : ℝ) - (unitQuarterIFS b y : ℝ))| ≤
      (1 / 4 : ℝ≥0) * |((x : ℝ) - (y : ℝ))|
    cases b <;> simp only [unitQuarterIFS, Bool.false_eq_true, ↓reduceIte]
    · rw [show (x : ℝ) / 4 - (y : ℝ) / 4 = (1 / 4 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
    · rw [show (x : ℝ) / 4 + 1 / 4 - ((y : ℝ) / 4 + 1 / 4) =
        (1 / 4 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
theorem injective_unitQuarterIFS (b : Bool) : Injective (unitQuarterIFS b) := fun x y h ↦ by
  have hv := congrArg Subtype.val h
  cases b <;> simp only [unitQuarterIFS, Bool.false_eq_true, ↓reduceIte] at hv <;>
    exact Subtype.ext (by linarith)
/-- Uniform weights `(1/2, 1/2)` on `Bool`. -/
noncomputable def halfBoolWeights : Bool → ℝ≥0 := fun _ ↦ 1 / 2
theorem halfBoolWeights_tsum : ∑' b : Bool, (halfBoolWeights b : ℝ≥0∞) = 1 := by
  rw [tsum_fintype, Fintype.sum_bool]; dsimp only [halfBoolWeights]
  rw [← ENNReal.coe_add, ← ENNReal.coe_one]; congr 1; norm_num
/-- Continuous coding map `F : (ℕ → Bool) → I` associated with `unitQuarterIFS`. -/
noncomputable def unitQuarterCoding : (ℕ → Bool) → I :=
  contractionCoding unitQuarterIFS (K := (1 / 4 : ℝ≥0)) (by norm_num) lipschitzWith_unitQuarterIFS
theorem continuous_unitQuarterCoding : Continuous unitQuarterCoding :=
  continuous_contractionCoding unitQuarterIFS (by norm_num) lipschitzWith_unitQuarterIFS
/-- Pushforward probability IFS measure on `unitInterval` generated by `unitQuarterIFS`. -/
noncomputable def unitQuarterIFSMeasure : Measure I :=
  (symbolicProdMeasure halfBoolWeights).map unitQuarterCoding
theorem isGlobalIFSMeasure_unitQuarterIFSMeasure :
    IsProbabilityMeasure unitQuarterIFSMeasure ∧
      IsGlobalIFSMeasure unitQuarterIFSMeasure unitQuarterIFS halfBoolWeights :=
  isGlobalIFSMeasure_map_coding (fun b ↦ (lipschitzWith_unitQuarterIFS b).continuous.measurable)
    continuous_unitQuarterCoding.measurable
    (fun b ω ↦ contractionCoding_symbolicBranch unitQuarterIFS (by norm_num)
      lipschitzWith_unitQuarterIFS b ω) halfBoolWeights_tsum
/-- Counterexample on `[0, 1]`: `unitQuarterIFSMeasure` gives mass `0` to `(3/4, 1]`. -/
theorem unitQuarterIFSMeasure_upper_open_eq_zero :
    IsOpen ({x : I | (3 / 4 : ℝ) < (x : ℝ)}) ∧ ({x : I | (3 / 4 : ℝ) < (x : ℝ)}).Nonempty ∧
      unitQuarterIFSMeasure {x : I | (3 / 4 : ℝ) < (x : ℝ)} = 0 := by
  have hopen : IsOpen ({x : I | (3 / 4 : ℝ) < (x : ℝ)}) :=
    isOpen_lt continuous_const continuous_subtype_val
  refine ⟨hopen, ⟨1, by norm_num⟩, ?_⟩; by_contra hnz
  obtain ⟨_, hxU, ω, rfl⟩ := (map_symbolicProdMeasure_open_ne_zero_iff
    (fun _ ↦ by dsimp only [halfBoolWeights]; norm_num) halfBoolWeights_tsum
    continuous_unitQuarterCoding continuous_unitQuarterCoding.measurable hopen).1 hnz
  have hle : (unitQuarterCoding ω : ℝ) ≤ 1 / 2 := by
    have h := iInter_range_wordIter_of_compactSpace unitQuarterIFS (K := (1 / 4 : ℝ≥0))
      (by norm_num) lipschitzWith_unitQuarterIFS ω
    obtain ⟨⟨_, _, _⟩, hy⟩ := mem_iInter.1 (by rw [h]; rfl : unitQuarterCoding ω ∈ _) 0
    rw [← hy, wordIter_succ, wordIter_zero]
    cases ω 0 <;> simp only [unitQuarterIFS, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hgt : (3 / 4 : ℝ) < (unitQuarterCoding ω : ℝ) := hxU; linarith
end GlobalIFS

/-! ### 3. Canonical 0-1 Edge-Diagram Representation of Any Stationary GBD -/

namespace StationaryGenBratteli
section EdgeZeroOne
variable (B : StationaryGenBratteli.{u, v})
/-- Canonical stationary 0-1 edge-diagram `B̃` with vertex type `B.E` and edge type
`{(e, f) : B.E × B.E // B.r e = B.s f}`. -/
def edgeZeroOneDiagram : StationaryGenBratteli.{v, v} where
  V := B.E; E := {ef : B.E × B.E // B.r ef.1 = B.s ef.2}
  countable_V := B.countable_E; nonempty_V := B.toGenBratteliDiagram.instNonemptyE 0
  countable_E := inferInstance; s ef := ef.1.1; r ef := ef.1.2
  finite_inEdges f := by
    have _ : Finite {e : B.E // B.r e = B.s f} := B.finite_inEdges (B.s f)
    refine Finite.of_injective
      (f := fun x : {ef : {ef : B.E × B.E // B.r ef.1 = B.s ef.2} // ef.1.2 = f} ↦
        (⟨x.1.1.1, x.1.2.trans (congrArg B.s x.2)⟩ : {e : B.E // B.r e = B.s f})) ?_
    rintro ⟨⟨⟨e₁, f₁⟩, _⟩, hf₁⟩ ⟨⟨⟨e₂, f₂⟩, _⟩, hf₂⟩ h
    obtain rfl : e₁ = e₂ := congrArg Subtype.val h; obtain rfl : f₁ = f₂ := hf₁.trans hf₂.symm; rfl
  surjective_s e := let ⟨f, hf⟩ := B.surjective_s (B.r e); ⟨⟨(e, f), hf.symm⟩, rfl⟩
  surjective_r f := let ⟨e, he⟩ := B.surjective_r (B.s f); ⟨⟨(e, f), he⟩, rfl⟩
theorem edgeZeroOneDiagram_isZeroOne : B.edgeZeroOneDiagram.toGenBratteliDiagram.IsZeroOne := by
  rw [GenBratteliDiagram.isZeroOne_iff_injective]
  intro _ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rfl
/-- Canonical forward bijection `X_{B̃} → X_B`. -/
def edgeZeroOnePathToPath (x : B.edgeZeroOneDiagram.toGenBratteliDiagram.PathSpace) :
    B.toGenBratteliDiagram.PathSpace where
  edge n := (x.edge n : {ef : B.E × B.E // B.r ef.1 = B.s ef.2}).1.1
  tgt_eq_src n :=
    (x.edge n : {ef : B.E × B.E // B.r ef.1 = B.s ef.2}).2.trans (congrArg B.s (x.tgt_eq_src n))
/-- Inverse bijection `X_B → X_{B̃}` pairing consecutive edges `(x_n, x_{n+1})`. -/
def pathToEdgeZeroOnePath (x : B.toGenBratteliDiagram.PathSpace) :
    B.edgeZeroOneDiagram.toGenBratteliDiagram.PathSpace where
  edge n := ⟨(x.edge n, x.edge (n + 1)), x.tgt_eq_src n⟩; tgt_eq_src _ := rfl
theorem edgeZeroOnePath_left_inv (x : B.edgeZeroOneDiagram.toGenBratteliDiagram.PathSpace) :
    B.pathToEdgeZeroOnePath (B.edgeZeroOnePathToPath x) = x :=
  GenBratteliDiagram.PathSpace.ext_edge fun n ↦ Subtype.ext (Prod.ext rfl (x.tgt_eq_src n).symm)
theorem edgeZeroOnePath_right_inv (x : B.toGenBratteliDiagram.PathSpace) :
    B.edgeZeroOnePathToPath (B.pathToEdgeZeroOnePath x) = x :=
  GenBratteliDiagram.PathSpace.ext_edge fun _ ↦ rfl
private lemma dist_edgeZeroOnePathToPath_le
    (x y : B.edgeZeroOneDiagram.toGenBratteliDiagram.PathSpace) :
    dist (B.edgeZeroOnePathToPath x) (B.edgeZeroOnePathToPath y) ≤ dist x y := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  have hfxy : B.edgeZeroOnePathToPath x ≠ B.edgeZeroOnePathToPath y := fun h ↦
    hxy (by simpa [B.edgeZeroOnePath_left_inv] using congrArg B.pathToEdgeZeroOnePath h)
  rw [B.edgeZeroOneDiagram.toGenBratteliDiagram.dist_eq_of_ne hxy,
    B.toGenBratteliDiagram.dist_eq_of_ne hfxy]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (by_contra fun hlt ↦ ?_)
  exact PiNat.apply_firstDiff_ne (GenBratteliDiagram.PathSpace.edge_injective.ne hfxy)
    (congrArg (fun ef : B.edgeZeroOneDiagram.E ↦ ef.1.1)
      (PiNat.apply_eq_of_lt_firstDiff (not_le.1 hlt)))
private lemma dist_pathToEdgeZeroOnePath_le (x y : B.toGenBratteliDiagram.PathSpace) :
    dist (B.pathToEdgeZeroOnePath x) (B.pathToEdgeZeroOnePath y) ≤ 2 * dist x y := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  have hfxy : B.pathToEdgeZeroOnePath x ≠ B.pathToEdgeZeroOnePath y := fun h ↦
    hxy (by simpa [B.edgeZeroOnePath_right_inv] using congrArg B.edgeZeroOnePathToPath h)
  rw [B.edgeZeroOneDiagram.toGenBratteliDiagram.dist_eq_of_ne hfxy,
    B.toGenBratteliDiagram.dist_eq_of_ne hxy]
  have hle : PiNat.firstDiff x.edge y.edge ≤
      PiNat.firstDiff (B.pathToEdgeZeroOnePath x).edge (B.pathToEdgeZeroOnePath y).edge + 1 := by
    by_contra! hlt
    exact PiNat.apply_firstDiff_ne (GenBratteliDiagram.PathSpace.edge_injective.ne hfxy)
      (Subtype.ext (Prod.ext (PiNat.apply_eq_of_lt_firstDiff (Nat.lt_of_succ_lt hlt))
        (PiNat.apply_eq_of_lt_firstDiff hlt)))
  let d := PiNat.firstDiff (B.pathToEdgeZeroOnePath x).edge (B.pathToEdgeZeroOnePath y).edge
  rw [show (1 / 2 : ℝ) ^ d = 2 * (1 / 2 : ℝ) ^ (d + 1) by rw [pow_succ']; ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) (by norm_num)
/-- Shift-commuting bi-Lipschitz homeomorphism `X_{B̃} ≃ₜ X_B`. -/
def edgeZeroOnePathHomeomorph :
    B.edgeZeroOneDiagram.toGenBratteliDiagram.PathSpace ≃ₜ B.toGenBratteliDiagram.PathSpace where
  toFun := B.edgeZeroOnePathToPath; invFun := B.pathToEdgeZeroOnePath
  left_inv := B.edgeZeroOnePath_left_inv; right_inv := B.edgeZeroOnePath_right_inv
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa using B.dist_edgeZeroOnePathToPath_le x y).continuous
  continuous_invFun := (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
    simpa using B.dist_pathToEdgeZeroOnePath_le x y).continuous
theorem edgeZeroOnePathHomeomorph_shift (x : B.edgeZeroOneDiagram.toGenBratteliDiagram.PathSpace) :
    B.edgeZeroOnePathHomeomorph (B.edgeZeroOneDiagram.shift x) =
      B.shift (B.edgeZeroOnePathHomeomorph x) := GenBratteliDiagram.PathSpace.ext_edge fun _ ↦ rfl
end EdgeZeroOne

/-! ### 4. Discrete Bratteli IFS Measures, Characterization, and Counterexamples -/

section DiscreteBratteliIFS
variable (B : StationaryGenBratteli.{u, v})
/-- A Borel measure `ν` on `X_B` is a discrete Bratteli IFS measure for `p : B.E → ℝ≥0` if
`ν = ∑_{e ∈ E} p_e (ν|_{D_e} ∘ τ_e⁻¹)`. -/
def IsIFSMeasure (ν : Measure B.toGenBratteliDiagram.PathSpace) (p : B.E → ℝ≥0) : Prop :=
  ν = Measure.sum fun e : B.E ↦ (p e : ℝ≥0∞) • (ν.restrict (B.domEdge e)).map (B.tau e)
theorem isIFSMeasure_def (ν : Measure B.toGenBratteliDiagram.PathSpace) (p : B.E → ℝ≥0) :
    B.IsIFSMeasure ν p =
      (ν = Measure.sum fun e : B.E ↦ (p e : ℝ≥0∞) • (ν.restrict (B.domEdge e)).map (B.tau e)) := rfl
@[simp, grind =] theorem isIFSMeasure_iff {ν : Measure B.toGenBratteliDiagram.PathSpace}
    {p : B.E → ℝ≥0} :
    B.IsIFSMeasure ν p ↔
      ν = Measure.sum fun e : B.E ↦ (p e : ℝ≥0∞) • (ν.restrict (B.domEdge e)).map (B.tau e) :=
  Iff.rfl
/-- Setwise characterization of `StationaryGenBratteli.IsIFSMeasure`. -/
theorem isIFSMeasure_iff_apply (ν : Measure B.toGenBratteliDiagram.PathSpace) (p : B.E → ℝ≥0) :
    B.IsIFSMeasure ν p ↔ ∀ A : Set B.toGenBratteliDiagram.PathSpace, MeasurableSet A →
      ν A = ∑' e : B.E, (p e : ℝ≥0∞) * ν (B.domEdge e ∩ B.tau e ⁻¹' A) := by
  rw [isIFSMeasure_iff, Measure.ext_iff]; refine forall₂_congr fun A hA ↦ ?_
  rw [Measure.sum_apply _ hA, tsum_congr fun e ↦ by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (B.measurable_tau e) hA,
      Measure.restrict_apply (hA.preimage (B.measurable_tau e)), inter_comm]]
/-- Lebesgue integral characterization of `StationaryGenBratteli.IsIFSMeasure`. -/
theorem isIFSMeasure_iff_lintegral (ν : Measure B.toGenBratteliDiagram.PathSpace) (p : B.E → ℝ≥0) :
    B.IsIFSMeasure ν p ↔ ∀ f : B.toGenBratteliDiagram.PathSpace → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂ν = ∑' e : B.E, (p e : ℝ≥0∞) * ∫⁻ x in B.domEdge e, f (B.tau e x) ∂ν := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ (B.isIFSMeasure_iff_apply ν p).2 fun A hA ↦ ?_⟩
  · conv_lhs => rw [h]
    rw [lintegral_sum_measure]
    exact tsum_congr fun e ↦ by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (B.measurable_tau e)]
  · have heq := h (A.indicator 1) (measurable_const.indicator hA)
    rw [lintegral_indicator_one hA] at heq
    refine heq.trans (tsum_congr fun e ↦ congrArg ((p e : ℝ≥0∞) * ·) ?_)
    rw [show (fun x ↦ A.indicator (1 : B.toGenBratteliDiagram.PathSpace → ℝ≥0∞) (B.tau e x)) =
        (B.tau e ⁻¹' A).indicator 1 from rfl,
      lintegral_indicator_one (hA.preimage (B.measurable_tau e)),
      Measure.restrict_apply (hA.preimage (B.measurable_tau e)), inter_comm]
private lemma tsum_ite_src_eq (w : B.toGenBratteliDiagram.V) (f : B.E → ℝ≥0∞) :
    (∑' e : B.E, by classical exact if B.s e = w then f e else 0) =
      ∑' e : B.toGenBratteliDiagram.outEdges 0 w, f e.1 := by
  classical
  exact (tsum_congr fun e ↦ by simp [Set.indicator]).trans
    (tsum_subtype (s := {e : B.E | B.s e = w}) f).symm
private lemma tsum_ifs_cylinder_zero (ν : Measure B.toGenBratteliDiagram.PathSpace) (p : B.E → ℝ≥0)
    (r : B.toGenBratteliDiagram.RootPath 0) :
    (∑' e : B.E, (p e : ℝ≥0∞) * ν (B.domEdge e ∩ B.tau e ⁻¹' B.toGenBratteliDiagram.cylinder r)) =
      ∑' e : B.toGenBratteliDiagram.outEdges 0 r.start,
        (p e.1 : ℝ≥0∞) * ν (B.toGenBratteliDiagram.vertCylinder 0 (B.r e.1)) := by
  classical
  let w : B.V := r.start
  have hnil : r = GenBratteliDiagram.RootPath.nil _ w :=
    GenBratteliDiagram.RootPath.ext_edge rfl fun k ↦ Fin.elim0 k
  rw [← B.tsum_ite_src_eq w (fun e ↦
    (p e : ℝ≥0∞) * ν (B.toGenBratteliDiagram.vertCylinder 0 (B.r e)))]
  refine tsum_congr fun e ↦ ?_
  rw [hnil]; by_cases hs : B.s e = w
  · rw [ite_eq_left hs, B.tau_preimage_cylinder_nil_of_eq e hs, B.domEdge_eq_vertCylinder_zero]
  · rw [ite_eq_right hs, B.tau_preimage_cylinder_nil_of_ne e hs, measure_empty, mul_zero]
private lemma tsum_ifs_cylinder_succ (ν : Measure B.toGenBratteliDiagram.PathSpace) (p : B.E → ℝ≥0)
    {n : ℕ} (r : B.toGenBratteliDiagram.RootPath (n + 1)) :
    (∑' e : B.E, (p e : ℝ≥0∞) * ν (B.domEdge e ∩ B.tau e ⁻¹' B.toGenBratteliDiagram.cylinder r)) =
      (p (r.edge 0) : ℝ≥0∞) * ν (B.toGenBratteliDiagram.cylinder (B.tail r)) := by
  classical
  let e₀ : B.E := r.edge 0
  have hstep : ∀ e : B.E,
      (p e : ℝ≥0∞) * ν (B.domEdge e ∩ B.tau e ⁻¹' B.toGenBratteliDiagram.cylinder r) =
        if e = e₀ then (p e₀ : ℝ≥0∞) * ν (B.toGenBratteliDiagram.cylinder (B.tail r)) else 0 :=
    fun e ↦ by
      by_cases he : e = e₀
      · subst he; rw [ite_eq_left rfl, B.tau_preimage_cylinder_of_eq e₀ r rfl]
      · rw [ite_eq_right he, B.tau_preimage_cylinder_of_ne e r (Ne.symm he), measure_empty,
          mul_zero]
  rw [tsum_congr hstep, tsum_ite_eq e₀]
/-- Outgoing-edge eigenrelation `q_w = ∑_{s(e) = w} p_e q_{r(e)}` for any Bratteli IFS measure. -/
theorem IsIFSMeasure.tsum_outEdges_eq {B : StationaryGenBratteli.{u, v}}
    {ν : Measure B.toGenBratteliDiagram.PathSpace} {p : B.E → ℝ≥0} (hν : B.IsIFSMeasure ν p)
    (w : B.toGenBratteliDiagram.V) :
    ∑' e : B.toGenBratteliDiagram.outEdges 0 w,
      (p e.1 : ℝ≥0∞) * ν (B.toGenBratteliDiagram.vertCylinder 0 (B.r e.1)) =
      ν (B.toGenBratteliDiagram.vertCylinder 0 w) := by
  have hnil := (B.isIFSMeasure_iff_apply ν p).1 hν
    (B.toGenBratteliDiagram.cylinder (GenBratteliDiagram.RootPath.nil _ w))
    (B.toGenBratteliDiagram.measurableSet_cylinder _)
  rw [B.tsum_ifs_cylinder_zero ν p (GenBratteliDiagram.RootPath.nil _ w),
    B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero w] at hnil
  exact hnil.symm
/-- Cylinder-product law `ν([r]) = (∏_k p_{r_k}) ν([r.target])` for any Bratteli IFS measure. -/
theorem IsIFSMeasure.measure_cylinder {B : StationaryGenBratteli.{u, v}}
    {ν : Measure B.toGenBratteliDiagram.PathSpace} {p : B.E → ℝ≥0} (hν : B.IsIFSMeasure ν p) :
    ∀ {n : ℕ} (r : B.toGenBratteliDiagram.RootPath n),
      ν (B.toGenBratteliDiagram.cylinder r) =
        (∏ k : Fin n, (p (r.edge k) : ℝ≥0∞)) *
          ν (B.toGenBratteliDiagram.vertCylinder 0 r.target)
  | 0, r => by
    have hnil : r = GenBratteliDiagram.RootPath.nil _ r.start :=
      GenBratteliDiagram.RootPath.ext_edge rfl fun k ↦ Fin.elim0 k
    rw [hnil, B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero]; simp
  | n + 1, r => by
    have heval := (B.isIFSMeasure_iff_apply ν p).1 hν (B.toGenBratteliDiagram.cylinder r)
      (B.toGenBratteliDiagram.measurableSet_cylinder r)
    rw [heval, B.tsum_ifs_cylinder_succ ν p r, hν.measure_cylinder (B.tail r),
      show (B.tail r).target = r.target by cases n <;> rfl, ← mul_assoc, Fin.prod_univ_succ]; rfl
/-- Vertex-indexed eigenrelation `(Pq)_w = ∑_v p_{w,v} q_v` on a 0-1 stationary diagram. -/
theorem tsum_outEdges_eq_tsum_vertex_of_isZeroOne (h01 : B.toGenBratteliDiagram.IsZeroOne)
    (p : B.E → ℝ≥0) (q : B.V → ℝ≥0∞) (w : B.V) :
    ∑' e : B.toGenBratteliDiagram.outEdges 0 w, (p e.1 : ℝ≥0∞) * q (B.r e.1) =
      ∑' v : B.V, (∑' e : {e : B.E // B.s e = w ∧ B.r e = v}, (p e.1 : ℝ≥0∞)) * q v := by
  let eqv : (Σ v : B.V, {e : B.E // B.s e = w ∧ B.r e = v}) ≃
      B.toGenBratteliDiagram.outEdges 0 w :=
    { toFun := fun x ↦ ⟨x.2.1, x.2.2.1⟩, invFun := fun e ↦ ⟨B.r e.1, ⟨e.1, e.2, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, hr⟩⟩ ↦ by subst hr; rfl, right_inv := fun _ ↦ rfl }
  have _ : ∀ v : B.V, Finite {e : B.E // B.s e = w ∧ B.r e = v} := fun v ↦
    B.toGenBratteliDiagram.instFiniteParallelEdges 0 v w
  have _ : ∀ v : B.V, Subsingleton {e : B.E // B.s e = w ∧ B.r e = v} := fun v ↦
    Finite.card_le_one_iff_subsingleton.1 (h01 0 w v)
  rw [← Equiv.tsum_eq eqv]
  have hcong : (∑' x : Σ v : B.V, {e : B.E // B.s e = w ∧ B.r e = v},
      (p (eqv x).1 : ℝ≥0∞) * q (B.r (eqv x).1)) =
      ∑' x : Σ v : B.V, {e : B.E // B.s e = w ∧ B.r e = v}, (p x.2.1 : ℝ≥0∞) * q x.1 :=
    tsum_congr fun ⟨_, ⟨e, _, hr⟩⟩ ↦ congrArg ((p e : ℝ≥0∞) * ·) (congrArg q hr)
  rw [hcong, tsum_sigma (f := fun v (e : {e : B.E // B.s e = w ∧ B.r e = v}) ↦
    (p e.1 : ℝ≥0∞) * q v)]
  exact tsum_congr fun _ ↦ ENNReal.tsum_mul_right
/-- Normalization obstruction: whenever `|V| ≥ 2`, no strictly positive probability vector `p` and
strictly positive probability vector `q` satisfy `q_w = ∑_{s(e)=w} p_e q_{r(e)}`. -/
theorem not_tsum_outEdges_eq_of_prob_weights [Nontrivial B.V] {p : B.E → ℝ≥0}
    (hp_pos : ∀ e : B.E, 0 < p e) (hp_sum : ∑' e : B.E, (p e : ℝ≥0∞) = 1) {q : B.V → ℝ≥0∞}
    (hq_pos : ∀ w : B.V, 0 < q w) (hq_sum : ∑' w : B.V, q w = 1) :
    ¬ ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.outEdges 0 w,
      (p e.1 : ℝ≥0∞) * q (B.r e.1) = q w := by
  classical
  intro hPq
  have hlt1 : ∀ v : B.V, q v < 1 := fun v ↦ by
    obtain ⟨u, huv⟩ := exists_ne v
    have hle : q v + q u ≤ 1 := by
      rw [← hq_sum, ← Finset.sum_pair huv.symm]; exact sum_le_tsum {v, u}
    by_contra! hge
    exact (ENNReal.lt_add_right ENNReal.one_ne_top (hq_pos u).ne').not_ge
      ((add_le_add_left hge (q u)).trans hle)
  let eqv : (Σ w : B.V, B.toGenBratteliDiagram.outEdges 0 w) ≃ B.E :=
    { toFun := fun x ↦ x.2.1, invFun := fun e ↦ ⟨B.s e, ⟨e, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hs⟩⟩ ↦ by subst hs; rfl, right_inv := fun _ ↦ rfl }
  have hsum_eq : ∑' e : B.E, (p e : ℝ≥0∞) * q (B.r e) = 1 := by
    rw [← Equiv.tsum_eq eqv]
    exact (tsum_sigma (f := fun (w : B.V) (e : B.toGenBratteliDiagram.outEdges 0 w) ↦
      (p e.1 : ℝ≥0∞) * q (B.r e.1))).trans (by simpa only [hPq] using hq_sum)
  let e₀ : B.E := Classical.choice (B.toGenBratteliDiagram.instNonemptyE 0)
  have hstrict : (p e₀ : ℝ≥0∞) * q (B.r e₀) < (p e₀ : ℝ≥0∞) := by
    simpa using ENNReal.mul_lt_mul_right (ENNReal.coe_pos.2 (hp_pos e₀)).ne' ENNReal.coe_ne_top
      (hlt1 (B.r e₀))
  have hrest_le : (∑' e : B.E, if e = e₀ then 0 else (p e : ℝ≥0∞) * q (B.r e)) ≤
      ∑' e : B.E, if e = e₀ then 0 else (p e : ℝ≥0∞) := tsum_le_tsum fun e ↦ by
    split_ifs; · exact le_rfl
    · simpa using mul_le_mul_right (hlt1 (B.r e)).le (p e : ℝ≥0∞)
  have hrest_ne_top : (∑' e : B.E, if e = e₀ then 0 else (p e : ℝ≥0∞) * q (B.r e)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hp_sum ▸ ENNReal.one_ne_top)
      (hrest_le.trans (tsum_le_tsum fun e ↦ by split_ifs <;> simp))
  have hlt : ∑' e : B.E, (p e : ℝ≥0∞) * q (B.r e) < ∑' e : B.E, (p e : ℝ≥0∞) := by
    rw [tsum_eq_add_tsum_ite (f := fun e : B.E ↦ (p e : ℝ≥0∞) * q (B.r e)) e₀,
      tsum_eq_add_tsum_ite (f := fun e : B.E ↦ (p e : ℝ≥0∞)) e₀]
    exact ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hstrict hrest_le
  rw [hsum_eq, hp_sum] at hlt; exact lt_irrefl 1 hlt
/-- Normalization obstruction on measures: for `[Nontrivial B.V]`, no probability measure with
`ν([w]) > 0` for all `w` is an IFS measure for strictly positive edge weights summing to `1`. -/
theorem not_isIFSMeasure_of_prob_weights_of_prob_measure [Nontrivial B.V] {p : B.E → ℝ≥0}
    (hp_pos : ∀ e : B.E, 0 < p e) (hp_sum : ∑' e : B.E, (p e : ℝ≥0∞) = 1)
    {ν : Measure B.toGenBratteliDiagram.PathSpace} [IsProbabilityMeasure ν]
    (hν_pos : ∀ w : B.V, 0 < ν (B.toGenBratteliDiagram.vertCylinder 0 w)) :
    ¬ B.IsIFSMeasure ν p := fun hifs ↦ by
  have hq_sum :
      ∑' w : B.toGenBratteliDiagram.V, ν (B.toGenBratteliDiagram.vertCylinder 0 w) = 1 := by
    rw [← measure_iUnion (B.toGenBratteliDiagram.pairwise_disjoint_vertCylinder 0)
        (B.toGenBratteliDiagram.measurableSet_vertCylinder 0),
      B.toGenBratteliDiagram.iUnion_vertCylinder_eq_univ 0, measure_univ]
  exact B.not_tsum_outEdges_eq_of_prob_weights hp_pos hp_sum hν_pos hq_sum hifs.tsum_outEdges_eq

section ConstructedIFS
variable (p : B.E → ℝ≥0) (q : B.V → ℝ≥0)
  (hpq : ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.outEdges 0 w,
    (p e.1 : ℝ≥0∞) * (q (B.r e.1) : ℝ≥0∞) = q w)
/-- Relaxed Markov transition sequence realizing `B.ifsMeasure p q hpq`. -/
noncomputable def ifsRelaxedMarkov : RelaxedMarkovMatrixSeq B.toGenBratteliDiagram where
  q := q
  prob _ w e := by
    classical
    let w' : B.V := w; let e' : B.E := e
    exact if B.s e' = w' then if 0 < q w' then p e' * q (B.r e') / q w'
      else if e' = (Classical.choice (B.toGenBratteliDiagram.instNonemptyOutEdges 0 w')).1
        then 1 else 0 else 0
  prob_eq_zero_of_ne _ w e hne := by
    classical
    have hne' : B.s e ≠ w := hne; simp [hne']
  tsum_prob_eq_one n w := by
    classical
    let w' : B.V := w
    by_cases hqw : 0 < q w'
    · refine (tsum_congr fun e : B.toGenBratteliDiagram.outEdges n w ↦ by
        have hs : B.s e.1 = w' := e.2
        rw [ite_eq_left hs, ite_eq_left hqw, ENNReal.coe_div hqw.ne', ENNReal.coe_mul,
          div_eq_mul_inv]).trans ?_
      rw [ENNReal.tsum_mul_right, show (∑' e : B.toGenBratteliDiagram.outEdges n w,
        (p e.1 : ℝ≥0∞) * (q (B.r e.1) : ℝ≥0∞)) = q w' from hpq w',
        ENNReal.mul_inv_cancel (ENNReal.coe_pos.2 hqw).ne' ENNReal.coe_ne_top]
    · let e₀ : B.toGenBratteliDiagram.outEdges n w :=
        Classical.choice (B.toGenBratteliDiagram.instNonemptyOutEdges 0 w')
      have hterm : ∀ e : B.toGenBratteliDiagram.outEdges n w,
          ((if B.s e.1 = w' then if 0 < q w' then p e.1 * q (B.r e.1) / q w'
            else if e.1 = e₀.1 then 1 else 0 else 0 : ℝ≥0) : ℝ≥0∞) =
          if e = e₀ then 1 else 0 := fun e ↦ by
        have hs : B.s e.1 = w' := e.2; rw [ite_eq_left hs, ite_eq_right hqw]
        by_cases he : e = e₀
        · subst he; simp
        · have hne : (e.1 : B.E) ≠ e₀.1 := fun h ↦ he (Subtype.ext h)
          rw [ite_eq_right hne, ite_eq_right he, ENNReal.coe_zero]
      exact (tsum_congr hterm).trans (tsum_ite_eq e₀ 1)
/-- Canonical discrete Bratteli IFS measure `B.ifsMeasure p q hpq` on `X_B`. -/
noncomputable def ifsMeasure : Measure B.toGenBratteliDiagram.PathSpace :=
  B.toGenBratteliDiagram.relaxedMarkovMeasure (B.ifsRelaxedMarkov p q hpq)
instance instSigmaFiniteIfsMeasure : SigmaFinite (B.ifsMeasure p q hpq) :=
  B.toGenBratteliDiagram.instSigmaFiniteRelaxedMarkovMeasure (B.ifsRelaxedMarkov p q hpq)
@[simp, grind =] theorem ifsMeasure_vertCylinder_zero (w : B.toGenBratteliDiagram.V) :
    B.ifsMeasure p q hpq (B.toGenBratteliDiagram.vertCylinder 0 w) = q w :=
  B.toGenBratteliDiagram.relaxedMarkovMeasure_vertCylinder_zero (B.ifsRelaxedMarkov p q hpq) w
theorem ifsMeasure_univ : B.ifsMeasure p q hpq univ = ∑' w : B.V, (q w : ℝ≥0∞) :=
  B.toGenBratteliDiagram.relaxedMarkovMeasure_univ (B.ifsRelaxedMarkov p q hpq)
theorem isProbabilityMeasure_ifsMeasure_iff :
    IsProbabilityMeasure (B.ifsMeasure p q hpq) ↔ ∑' w : B.V, (q w : ℝ≥0∞) = 1 :=
  B.toGenBratteliDiagram.isProbabilityMeasure_relaxedMarkovMeasure_iff (B.ifsRelaxedMarkov p q hpq)
/-- Exact cylinder-product formula `ν([r]) = (∏_k p_{r_k}) q_{r.target}` for `B.ifsMeasure`. -/
@[simp, grind =] theorem ifsMeasure_cylinder {n : ℕ} (r : B.toGenBratteliDiagram.RootPath n) :
    B.ifsMeasure p q hpq (B.toGenBratteliDiagram.cylinder r) =
      (∏ k : Fin n, (p (r.edge k) : ℝ≥0∞)) * (q r.target : ℝ≥0∞) := by
  classical
  rw [ifsMeasure, B.toGenBratteliDiagram.relaxedMarkovMeasure_cylinder]
  induction n with
  | zero => simp [ifsRelaxedMarkov]
  | succ m ih =>
    let e : B.E := r.edge (Fin.last m)
    have hprod : (∏ k : Fin (m + 1),
        ((B.ifsRelaxedMarkov p q hpq).prob k.1 (B.toGenBratteliDiagram.s k.1 (r.edge k))
          (r.edge k) : ℝ≥0∞)) =
        (∏ k : Fin m, ((B.ifsRelaxedMarkov p q hpq).prob k.1
          (B.toGenBratteliDiagram.s k.1 (r.init.edge k)) (r.init.edge k) : ℝ≥0∞)) *
          ((B.ifsRelaxedMarkov p q hpq).prob m (B.s e) e : ℝ≥0∞) := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hfin : (∏ k : Fin (m + 1), (p (r.edge k) : ℝ≥0∞)) =
        (∏ k : Fin m, (p (r.init.edge k) : ℝ≥0∞)) * (p e : ℝ≥0∞) := by
      rw [Fin.prod_univ_castSucc]; rfl
    rw [hprod, hfin, ← mul_assoc, ← r.init_start, ih r.init, r.init_target, r.target_succ]
    change (∏ k : Fin m, (p (r.init.edge k) : ℝ≥0∞)) * (q (B.s e) : ℝ≥0∞) *
        ((B.ifsRelaxedMarkov p q hpq).prob m (B.s e) e : ℝ≥0∞) =
      (∏ k : Fin m, (p (r.init.edge k) : ℝ≥0∞)) * (p e : ℝ≥0∞) * (q (B.r e) : ℝ≥0∞)
    by_cases hqs : 0 < q (B.s e)
    · have hprob : ((B.ifsRelaxedMarkov p q hpq).prob m (B.s e) e : ℝ≥0∞) =
          (p e : ℝ≥0∞) * (q (B.r e) : ℝ≥0∞) / (q (B.s e) : ℝ≥0∞) := by
        dsimp only [ifsRelaxedMarkov]
        rw [ite_eq_left rfl, ite_eq_left hqs, ENNReal.coe_div hqs.ne', ENNReal.coe_mul]
      rw [hprob, mul_assoc, ENNReal.mul_div_cancel (ENNReal.coe_pos.2 hqs).ne' ENNReal.coe_ne_top]
      ring
    · have hq0 : q (B.s e) = 0 := nonpos_iff_eq_zero.1 (le_of_not_gt hqs)
      have hpqe : (p e : ℝ≥0∞) * (q (B.r e) : ℝ≥0∞) = 0 := le_antisymm
        (by simpa [hpq (B.s e), hq0] using le_tsum (fun f : B.toGenBratteliDiagram.outEdges 0
          (B.s e) ↦ (p f.1 : ℝ≥0∞) * (q (B.r f.1) : ℝ≥0∞)) ⟨e, rfl⟩) bot_le
      rw [hq0, ENNReal.coe_zero, mul_zero, zero_mul, mul_assoc, hpqe, mul_zero]
/-- `B.ifsMeasure p q hpq` satisfies the discrete Bratteli IFS equation. -/
theorem isIFSMeasure_ifsMeasure : B.IsIFSMeasure (B.ifsMeasure p q hpq) p := by
  refine B.toGenBratteliDiagram.measure_ext_of_cylinder
    (fun w ↦ by rw [B.ifsMeasure_vertCylinder_zero]; exact ENNReal.coe_lt_top) fun n r ↦ ?_
  rw [Measure.sum_apply _ (B.toGenBratteliDiagram.measurableSet_cylinder r), tsum_congr fun e ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (B.measurable_tau e) (B.toGenBratteliDiagram.measurableSet_cylinder r),
      Measure.restrict_apply
        ((B.toGenBratteliDiagram.measurableSet_cylinder r).preimage (B.measurable_tau e)),
      inter_comm]]
  cases n with
  | zero =>
    rw [B.tsum_ifs_cylinder_zero (B.ifsMeasure p q hpq) p r, B.ifsMeasure_cylinder,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, GenBratteliDiagram.RootPath.target_zero]
    exact (hpq r.start).symm.trans (tsum_congr fun e ↦ congrArg ((p e.1 : ℝ≥0∞) * ·)
      (B.ifsMeasure_vertCylinder_zero p q hpq (B.r e.1)).symm)
  | succ m =>
    rw [B.tsum_ifs_cylinder_succ (B.ifsMeasure p q hpq) p r, B.ifsMeasure_cylinder,
      B.ifsMeasure_cylinder, show (B.tail r).target = r.target by cases m <;> rfl,
      ← mul_assoc, Fin.prod_univ_succ]; rfl
/-- Stationary Markov matrix associated with strictly positive `p > 0` and `q > 0` with `Pq = q`. -/
noncomputable def ifsMarkovMatrix (hp : ∀ e : B.E, 0 < p e) (hq : ∀ w : B.V, 0 < q w) :
    StationaryMarkovMatrix B where
  q := q; q_pos := hq
  prob w e := by classical exact if B.s e = w then p e * q (B.r e) / q w else 0
  prob_pos_iff w e := by
    classical split_ifs with hs
    · simp [hs, div_pos (mul_pos (hp e) (hq (B.r e))) (hq w)]
    · simp [hs]
  tsum_prob_eq_one w := by
    classical
    refine (tsum_congr fun e : B.toGenBratteliDiagram.outEdges 0 w ↦ by
      have hs : B.s e.1 = w := e.2
      rw [ite_eq_left hs, ENNReal.coe_div (hq w).ne', ENNReal.coe_mul, div_eq_mul_inv]).trans ?_
    rw [ENNReal.tsum_mul_right, hpq w,
      ENNReal.mul_inv_cancel (ENNReal.coe_pos.2 (hq w)).ne' ENNReal.coe_ne_top]
/-- When `p > 0` and `q > 0`, `B.ifsMeasure` equals the stationary Markov measure of
`B.ifsMarkovMatrix`. -/
theorem ifsMeasure_eq_stationaryMarkovMeasure (hp : ∀ e : B.E, 0 < p e) (hq : ∀ w : B.V, 0 < q w) :
    B.ifsMeasure p q hpq = B.stationaryMarkovMeasure (B.ifsMarkovMatrix p q hpq hp hq) := by
  classical
  refine B.toGenBratteliDiagram.measure_ext_of_cylinder
    (fun w ↦ by rw [B.ifsMeasure_vertCylinder_zero]; exact ENNReal.coe_lt_top) fun n r ↦ ?_
  rw [ifsMeasure, B.toGenBratteliDiagram.relaxedMarkovMeasure_cylinder,
    B.stationaryMarkovMeasure_cylinder]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : B.E := r.edge k
  change ((B.ifsRelaxedMarkov p q hpq).prob k.1 (B.s e) e : ℝ≥0∞) =
    ((B.ifsMarkovMatrix p q hpq hp hq).prob (B.s e) e : ℝ≥0∞)
  dsimp only [ifsRelaxedMarkov, ifsMarkovMatrix]
  rw [ite_eq_left rfl, ite_eq_left (hq (B.s e)), ite_eq_left rfl]
end ConstructedIFS
/-- Sharp existence and uniqueness theorem for discrete Bratteli IFS measures with prescribed
level-`0` vertex masses `q : B.V → ℝ≥0`. -/
theorem existsUnique_isIFSMeasure_iff (p : B.E → ℝ≥0) (q : B.V → ℝ≥0) :
    (∃! ν : Measure B.toGenBratteliDiagram.PathSpace,
      B.IsIFSMeasure ν p ∧ ∀ w : B.V, ν (B.toGenBratteliDiagram.vertCylinder 0 w) = q w) ↔
      ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.outEdges 0 w,
        (p e.1 : ℝ≥0∞) * (q (B.r e.1) : ℝ≥0∞) = q w := by
  refine ⟨fun ⟨ν, ⟨hifs, hq⟩, _⟩ w ↦ by simpa only [hq] using hifs.tsum_outEdges_eq w, fun hpq ↦ ?_⟩
  refine ⟨B.ifsMeasure p q hpq, ⟨B.isIFSMeasure_ifsMeasure p q hpq,
      fun w ↦ B.ifsMeasure_vertCylinder_zero p q hpq w⟩, fun ν ⟨hifs, hq⟩ ↦ ?_⟩
  exact B.toGenBratteliDiagram.measure_ext_of_cylinder
    (fun w ↦ by rw [hq w]; exact ENNReal.coe_lt_top) fun _ r ↦ by
      rw [hifs.measure_cylinder r, hq r.target, B.ifsMeasure_cylinder p q hpq r]
theorem exists_isIFSMeasure_iff (p : B.E → ℝ≥0) (q : B.V → ℝ≥0) :
    (∃ ν : Measure B.toGenBratteliDiagram.PathSpace,
      B.IsIFSMeasure ν p ∧ ∀ w : B.V, ν (B.toGenBratteliDiagram.vertCylinder 0 w) = q w) ↔
      ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.outEdges 0 w,
        (p e.1 : ℝ≥0∞) * (q (B.r e.1) : ℝ≥0∞) = q w :=
  ⟨fun ⟨_, hifs, hq⟩ w ↦ by simpa only [hq] using hifs.tsum_outEdges_eq w,
    fun hpq ↦ let ⟨ν, hν, _⟩ := (B.existsUnique_isIFSMeasure_iff p q).2 hpq; ⟨ν, hν⟩⟩
/-- Exact characterization of when a given Borel measure `ν` with finite vertex cylinders is an IFS
measure for `p`: `Pq = q` together with the cylinder-product law. -/
theorem isIFSMeasure_iff_cylinder {ν : Measure B.toGenBratteliDiagram.PathSpace} (p : B.E → ℝ≥0)
    (hfin : ∀ w : B.V, ν (B.toGenBratteliDiagram.vertCylinder 0 w) < ⊤) :
    B.IsIFSMeasure ν p ↔
      (∀ w : B.V, ∑' e : B.toGenBratteliDiagram.outEdges 0 w,
          (p e.1 : ℝ≥0∞) * ν (B.toGenBratteliDiagram.vertCylinder 0 (B.r e.1)) =
            ν (B.toGenBratteliDiagram.vertCylinder 0 w)) ∧
        ∀ (n : ℕ) (r : B.toGenBratteliDiagram.RootPath n),
          ν (B.toGenBratteliDiagram.cylinder r) =
            (∏ k : Fin n, (p (r.edge k) : ℝ≥0∞)) *
              ν (B.toGenBratteliDiagram.vertCylinder 0 r.target) := by
  refine ⟨fun hifs ↦ ⟨hifs.tsum_outEdges_eq, fun _ r ↦ hifs.measure_cylinder r⟩,
    fun ⟨hpq, hcyl⟩ ↦ ?_⟩
  let q : B.V → ℝ≥0 := fun w ↦ (ν (B.toGenBratteliDiagram.vertCylinder 0 w)).toNNReal
  have hq : ∀ w : B.V, (q w : ℝ≥0∞) = ν (B.toGenBratteliDiagram.vertCylinder 0 w) := fun w ↦
    ENNReal.coe_toNNReal (hfin w).ne
  have hpq' : ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.outEdges 0 w,
      (p e.1 : ℝ≥0∞) * (q (B.r e.1) : ℝ≥0∞) = q w := fun w ↦ by simpa only [hq] using hpq w
  rw [B.toGenBratteliDiagram.measure_ext_of_cylinder (μ₁ := ν) (μ₂ := B.ifsMeasure p q hpq') hfin
    fun n r ↦ by rw [hcyl n r, ← hq r.target, B.ifsMeasure_cylinder]]
  exact B.isIFSMeasure_ifsMeasure p q hpq'
end DiscreteBratteliIFS

/-! ### 5. Non-Tail-Invariance and Shift-Invariance (Theorem 3.5) -/

section TailAndShiftInvariance
variable (B : StationaryGenBratteli.{u, v})
private lemma reaches_tail_mul_le {ν : Measure B.toGenBratteliDiagram.PathSpace} {p : B.E → ℝ≥0}
    (hifs : B.IsIFSMeasure ν p) (hp_pos : ∀ e : B.E, 0 < p e) {m n : ℕ}
    {w v : B.toGenBratteliDiagram.V} (hreach : B.toGenBratteliDiagram.Reaches m n w v)
    (hv : 0 < ν (B.toGenBratteliDiagram.vertCylinder 0 v)) :
    0 < ν (B.toGenBratteliDiagram.vertCylinder 0 w) := by
  induction hreach with
  | refl => exact hv
  | @step _ _ u _ e he ih =>
    apply ih
    have hle := le_tsum (fun f : B.toGenBratteliDiagram.outEdges 0 u ↦
        (p f.1 : ℝ≥0∞) * ν (B.toGenBratteliDiagram.vertCylinder 0 (B.r f.1))) ⟨e, he⟩
    rw [hifs.tsum_outEdges_eq u] at hle
    exact (ENNReal.mul_pos (ENNReal.coe_pos.2 (hp_pos e)).ne' hv.ne').trans_le hle
private def appendRootPathAux (B : StationaryGenBratteli.{u, v}) {m : ℕ}
    (p₁ : B.toGenBratteliDiagram.RootPath m) :
    ∀ {n : ℕ} (p₂ : B.toGenBratteliDiagram.RootPath n), p₁.target = p₂.start →
      {r : B.toGenBratteliDiagram.RootPath (m + n) // r.target = p₂.target}
  | 0, _, h => ⟨p₁, h⟩
  | k + 1, p₂, h =>
    let q := appendRootPathAux B p₁ p₂.init (h.trans p₂.init_start.symm)
    ⟨q.1.snoc (p₂.edge (Fin.last k)) (q.2.trans p₂.init_target),
      GenBratteliDiagram.RootPath.snoc_target _ _ _⟩
private lemma prod_appendRootPathAux (B : StationaryGenBratteli.{u, v}) (p : B.E → ℝ≥0) {m : ℕ}
    (p₁ : B.toGenBratteliDiagram.RootPath m) :
    ∀ {n : ℕ} (p₂ : B.toGenBratteliDiagram.RootPath n) (h : p₁.target = p₂.start),
      (∏ k : Fin (m + n), (p ((appendRootPathAux B p₁ p₂ h).1.edge k) : ℝ)) =
        (∏ k : Fin m, (p (p₁.edge k) : ℝ)) * ∏ k : Fin n, (p (p₂.edge k) : ℝ)
  | 0, _, _ => by simp [appendRootPathAux]
  | k + 1, p₂, h => by
    dsimp only [appendRootPathAux]
    let h' : p₁.target = p₂.init.start := h.trans p₂.init_start.symm
    let q := appendRootPathAux B p₁ p₂.init h'
    let he : q.1.target = B.toGenBratteliDiagram.s (m + k) (p₂.edge (Fin.last k)) :=
      q.2.trans p₂.init_target
    have hcast : ∀ j : Fin (m + k),
        (q.1.snoc (p₂.edge (Fin.last k)) he).edge j.castSucc = q.1.edge j := fun j ↦
      GenBratteliDiagram.RootPath.snoc_edge_castSucc q.1 (p₂.edge (Fin.last k)) he j
    have hlast : (q.1.snoc (p₂.edge (Fin.last k)) he).edge (Fin.last (m + k)) =
        p₂.edge (Fin.last k) :=
      GenBratteliDiagram.RootPath.snoc_edge_last q.1 (p₂.edge (Fin.last k)) he
    have hlhs : (∏ j : Fin (m + k + 1),
        (p ((q.1.snoc (p₂.edge (Fin.last k)) he).edge j) : ℝ)) =
        (∏ j : Fin (m + k), (p (q.1.edge j) : ℝ)) * (p (p₂.edge (Fin.last k)) : ℝ) := by
      rw [Fin.prod_univ_castSucc]; simp_rw [hcast, hlast]
    refine hlhs.trans ?_
    rw [show (∏ j : Fin (k + 1), (p (p₂.edge j) : ℝ)) =
        (∏ j : Fin k, (p (p₂.init.edge j) : ℝ)) * (p (p₂.edge (Fin.last k)) : ℝ) from
        by rw [Fin.prod_univ_castSucc]; rfl, prod_appendRootPathAux B p p₁ p₂.init h', mul_assoc]
private lemma exists_rootPath_of_reaches_zero {n : ℕ} {w v : B.toGenBratteliDiagram.V}
    (h : B.toGenBratteliDiagram.Reaches 0 n w v) :
    ∃ r : B.toGenBratteliDiagram.RootPath n, r.start = w ∧ r.target = v := by
  have hgen : ∀ {m k : ℕ} {u z : B.toGenBratteliDiagram.V},
      B.toGenBratteliDiagram.Reaches m k u z → m = 0 →
        ∃ r : B.toGenBratteliDiagram.RootPath k, r.start = u ∧ r.target = z := fun hr ↦ by
    induction hr with
    | refl x => rintro rfl; exact ⟨GenBratteliDiagram.RootPath.nil _ x, rfl, rfl⟩
    | step _ e he ih =>
      intro hm; obtain ⟨r, hrs, hrt⟩ := ih hm
      exact ⟨r.snoc e (hrt.trans he.symm), hrs, GenBratteliDiagram.RootPath.snoc_target r e _⟩
  exact hgen h rfl
private lemma castRootPath_prop {a b : ℕ} (hab : a = b) (r : B.toGenBratteliDiagram.RootPath a)
    (p : B.E → ℝ≥0) :
    (hab ▸ r : B.toGenBratteliDiagram.RootPath b).target = r.target ∧
      (∏ k : Fin b, (p ((hab ▸ r : B.toGenBratteliDiagram.RootPath b).edge k) : ℝ≥0∞)) =
        ∏ k : Fin a, (p (r.edge k) : ℝ≥0∞) := by subst hab; exact ⟨rfl, rfl⟩
/-- On any infinite irreducible stationary generalized Bratteli diagram, no nontrivial Borel IFS
measure with finite level-`0` vertex masses and strictly positive summable edge weights is
tail-invariant. -/
theorem not_isTailInvariant_of_isIFSMeasure_of_summable [Infinite B.V]
    (hirr : B.toGenBratteliDiagram.IsIrreducible) {p : B.E → ℝ≥0}
    (hp_pos : ∀ e : B.E, 0 < p e) (hp_sum : Summable fun e : B.E ↦ (p e : ℝ))
    {ν : Measure B.toGenBratteliDiagram.PathSpace} (hifs : B.IsIFSMeasure ν p)
    (hpos : ∃ w₀ : B.V, 0 < ν (B.toGenBratteliDiagram.vertCylinder 0 w₀))
    (hfin : ∀ w : B.V, ν (B.toGenBratteliDiagram.vertCylinder 0 w) < ⊤) :
    ¬ B.toGenBratteliDiagram.IsTailInvariant ν := by
  intro htail; obtain ⟨w₀, hw₀⟩ := hpos
  have hq_pos : ∀ v : B.V, 0 < ν (B.toGenBratteliDiagram.vertCylinder 0 v) := fun v ↦
    let ⟨_, _, hr⟩ := (B.isIrreducible_iff_stationary.1 hirr) v w₀
    B.reaches_tail_mul_le hifs hp_pos hr hw₀
  obtain ⟨L, hLpos, hcycle⟩ := (B.isIrreducible_iff_stationary.1 hirr) w₀ w₀
  obtain ⟨γ, hγs, hγt⟩ := B.exists_rootPath_of_reaches_zero hcycle
  let α : ℝ := ∏ k : Fin L, (p (γ.edge k) : ℝ)
  have hα_pos : 0 < α := Finset.prod_pos fun k _ ↦ NNReal.coe_pos.2 (hp_pos (γ.edge k))
  let C : ℝ := ∑' e : B.E, (p e : ℝ)
  have hp_le_C : ∀ e : B.E, (p e : ℝ) ≤ C := fun e ↦ hp_sum.le_tsum e fun _ _ ↦ NNReal.coe_nonneg _
  have hC_pos : 0 < C :=
    (NNReal.coe_pos.2 (hp_pos (Classical.choice (B.toGenBratteliDiagram.instNonemptyE 0)))).trans_le
      (hp_le_C _)
  have hprod_eq : ∀ (v : B.V) (β : B.toGenBratteliDiagram.FinPath L v),
      (∏ k : Fin L, (p (β.1.edge k) : ℝ)) = α := fun v β ↦ by
    obtain ⟨M, _, hreach⟩ := (B.isIrreducible_iff_stationary.1 hirr) v w₀
    obtain ⟨η, hηs, hηt⟩ := B.exists_rootPath_of_reaches_zero hreach
    let r₁ := appendRootPathAux B η γ (hηt.trans hγs.symm)
    let r₂ := appendRootPathAux B β.1 η (β.2.trans hηs.symm)
    let r₂' : B.toGenBratteliDiagram.RootPath (M + L) := (Nat.add_comm L M) ▸ r₂.1
    obtain ⟨hcast_tgt, hcast_prod⟩ := B.castRootPath_prop (Nat.add_comm L M) r₂.1 p
    have ht1 : r₁.1.target = w₀ := r₁.2.trans hγt
    have ht2 : r₂'.target = w₀ := hcast_tgt.trans (r₂.2.trans hηt)
    have hmeas_eq := htail (M + L) r₁.1 r₂' (ht1.trans ht2.symm)
    rw [hifs.measure_cylinder r₁.1, hifs.measure_cylinder r₂', ht1, ht2] at hmeas_eq
    have hprod_real : (∏ k : Fin (M + L), (p (r₁.1.edge k) : ℝ)) =
        ∏ k : Fin (L + M), (p (r₂.1.edge k) : ℝ) := by
      simpa [ENNReal.toReal_prod] using congrArg ENNReal.toReal
        (((ENNReal.mul_left_inj (hq_pos w₀).ne' (hfin w₀).ne).1 hmeas_eq).trans hcast_prod)
    rw [prod_appendRootPathAux B p η γ _, prod_appendRootPathAux B p β.1 η _] at hprod_real
    exact (mul_left_cancel₀ (Finset.prod_pos fun k _ ↦ NNReal.coe_pos.2 (hp_pos (η.edge k))).ne'
      (by linarith : (∏ k : Fin M, (p (η.edge k) : ℝ)) * α =
        (∏ k : Fin M, (p (η.edge k) : ℝ)) * (∏ k : Fin L, (p (β.1.edge k) : ℝ)))).symm
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLpos.ne'
  let edgeOf : B.V → B.E := fun v ↦
    (Classical.choice (B.toGenBratteliDiagram.instNonemptyFinPath (L' + 1) v)).1.edge (Fin.last L')
  have hinj : Injective edgeOf := fun v₁ v₂ h ↦ by
    have h1 := (Classical.choice (B.toGenBratteliDiagram.instNonemptyFinPath (L' + 1) v₁)).2
    have h2 := (Classical.choice (B.toGenBratteliDiagram.instNonemptyFinPath (L' + 1) v₂)).2
    rw [← h1, ← h2]; exact congrArg B.r h
  have hlower : ∀ v : B.V, α / C ^ L' ≤ (p (edgeOf v) : ℝ) := fun v ↦ by
    let β := Classical.choice (B.toGenBratteliDiagram.instNonemptyFinPath (L' + 1) v)
    have hprefix_le : (∏ k : Fin L', (p (β.1.edge k.castSucc) : ℝ)) ≤ C ^ L' := by
      have hnn : (∏ k : Fin L', p (β.1.edge k.castSucc)) ≤ C.toNNReal ^ L' :=
        (Finset.prod_le_prod fun k _ ↦ by
          exact_mod_cast (hp_le_C _).trans_eq (Real.coe_toNNReal C hC_pos.le).symm).trans_eq
          (by simp)
      simpa [Real.coe_toNNReal C hC_pos.le] using NNReal.coe_le_coe.2 hnn
    rw [div_le_iff₀ (pow_pos hC_pos L'), ← hprod_eq v β, Fin.prod_univ_castSucc,
      mul_comm (p (edgeOf v) : ℝ)]
    exact mul_le_mul_of_nonneg_right hprefix_le (NNReal.coe_nonneg _)
  have hfin_set : {e : B.E | α / C ^ L' ≤ (p e : ℝ)}.Finite := by
    have hev : ∀ᶠ e : B.E in cofinite, (p e : ℝ) ∈ Metric.ball (0 : ℝ) (α / C ^ L') :=
      hp_sum.tendsto_cofinite_zero (Metric.ball_mem_nhds 0 (div_pos hα_pos (pow_pos hC_pos L')))
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun e he hmem ↦ ?_
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] at hmem
    exact not_lt_of_ge he hmem
  exact (Set.infinite_range_of_injective hinj) (hfin_set.subset fun _ ⟨v, hv⟩ ↦ hv ▸ hlower v)
/-- Non-tail-invariance of discrete Bratteli IFS measures for `∑' e, p e = 1` on infinite GBDs. -/
theorem not_isTailInvariant_of_isIFSMeasure_of_tsum_eq_one [Infinite B.V]
    (hirr : B.toGenBratteliDiagram.IsIrreducible) {p : B.E → ℝ≥0}
    (hp_pos : ∀ e : B.E, 0 < p e) (hp_sum : ∑' e : B.E, (p e : ℝ≥0∞) = 1)
    {ν : Measure B.toGenBratteliDiagram.PathSpace} (hifs : B.IsIFSMeasure ν p)
    (hpos : ∃ w₀ : B.V, 0 < ν (B.toGenBratteliDiagram.vertCylinder 0 w₀))
    (hfin : ∀ w : B.V, ν (B.toGenBratteliDiagram.vertCylinder 0 w) < ⊤) :
    ¬ B.toGenBratteliDiagram.IsTailInvariant ν :=
  B.not_isTailInvariant_of_isIFSMeasure_of_summable hirr hp_pos
    (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1
      (hp_sum ▸ ENNReal.one_ne_top))) hifs hpos hfin
/-- Sharp shift-invariance characterization: a discrete Bratteli IFS measure `ν` with finite
vertex cylinders is `σ`-invariant iff `∑_{r(e) = v} p_e = 1` whenever `ν([v]) ≠ 0`. -/
theorem isIFSMeasure_map_shift_eq_self_iff {ν : Measure B.toGenBratteliDiagram.PathSpace}
    {p : B.E → ℝ≥0} (hifs : B.IsIFSMeasure ν p)
    (hfin : ∀ v : B.V, ν (B.toGenBratteliDiagram.vertCylinder 0 v) < ⊤) :
    ν.map B.shift = ν ↔
      ∀ v : B.V, ν (B.toGenBratteliDiagram.vertCylinder 0 v) ≠ 0 →
        ∑' e : B.toGenBratteliDiagram.inEdges 0 v, (p e.1 : ℝ≥0∞) = 1 := by
  have hshift_cyl : ∀ {n : ℕ} (r : B.toGenBratteliDiagram.RootPath n),
      (ν.map B.shift) (B.toGenBratteliDiagram.cylinder r) =
        (∑' e : B.toGenBratteliDiagram.inEdges 0 r.start, (p e.1 : ℝ≥0∞)) *
          ν (B.toGenBratteliDiagram.cylinder r) := fun {n} r ↦ by
    rw [Measure.map_apply B.measurable_shift (B.toGenBratteliDiagram.measurableSet_cylinder r),
      B.shift_preimage_cylinder r, measure_iUnion (fun _ _ hne ↦
        B.toGenBratteliDiagram.cylinder_disjoint_of_ne fun heq ↦ hne <| Subtype.ext <|
          congrArg (fun q : B.toGenBratteliDiagram.RootPath (n + 1) ↦ q.edge 0) heq)
      fun _ ↦ B.toGenBratteliDiagram.measurableSet_cylinder _]
    have hterm : ∀ e : B.toGenBratteliDiagram.inEdges 0 r.start,
        ν (B.toGenBratteliDiagram.cylinder (B.cons e.1 r e.2.symm)) =
          (p e.1 : ℝ≥0∞) * ν (B.toGenBratteliDiagram.cylinder r) := fun e ↦ by
      have htgt : (B.cons e.1 r e.2.symm).target = r.target := by
        cases n with | zero => exact e.2 | succ _ => rfl
      rw [hifs.measure_cylinder (B.cons e.1 r e.2.symm), hifs.measure_cylinder r,
        Fin.prod_univ_succ, mul_assoc, htgt]; rfl
    rw [tsum_congr hterm, ENNReal.tsum_mul_right]
  refine ⟨fun hmap v hv ↦ ?_, fun hcol ↦ ?_⟩
  · have heq := congrArg (fun μ : Measure B.toGenBratteliDiagram.PathSpace ↦
        μ (B.toGenBratteliDiagram.cylinder (GenBratteliDiagram.RootPath.nil _ v))) hmap
    rw [hshift_cyl, B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero v] at heq
    exact (ENNReal.mul_left_inj hv (hfin v).ne).1 (by rwa [one_mul])
  · symm; refine B.toGenBratteliDiagram.measure_ext_of_cylinder hfin fun n r ↦ ?_
    rw [hshift_cyl r]
    by_cases hvs : ν (B.toGenBratteliDiagram.vertCylinder 0 r.start) = 0
    · have hsub : B.toGenBratteliDiagram.cylinder r ⊆
          B.toGenBratteliDiagram.vertCylinder 0 r.start := by
        rw [← B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero r.start, ← r.take_zero]
        exact B.toGenBratteliDiagram.cylinder_subset_cylinder_take (Nat.zero_le n) r
      rw [le_antisymm ((measure_mono hsub).trans hvs.le) bot_le, mul_zero]
    · rw [hcol r.start hvs, one_mul]
end TailAndShiftInvariance
end StationaryGenBratteli

/-! ### 6. Explicit Infinite Witnesses and Counterexamples on `biasedWalkDiagram` -/
section BiasedWalkWitnesses
instance instInfiniteBiasedWalkV : Infinite biasedWalkDiagram.V := inferInstanceAs (Infinite ℕ)
private def walkOutEquiv (w : ℕ) : biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w ≃ Bool where
  toFun e := e.1.outTag
  invFun b := match w, b with
    | 0, false => ⟨.loopZero, rfl⟩ | 0, true => ⟨.up 0, rfl⟩
    | m + 1, false => ⟨.down m, rfl⟩ | m + 1, true => ⟨.up (m + 1), rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
    change WalkEdge.src e = w at he; cases e with
    | up m => subst he; cases m <;> rfl | down _ => subst he; rfl | loopZero => subst he; rfl
  right_inv b := by cases w <;> cases b <;> rfl
private def walkInEquiv (v : ℕ) : biasedWalkDiagram.toGenBratteliDiagram.inEdges 0 v ≃ Bool where
  toFun e := e.1.inTag
  invFun b := match v, b with
    | 0, false => ⟨.loopZero, rfl⟩ | 0, true => ⟨.down 0, rfl⟩
    | m + 1, false => ⟨.up m, rfl⟩ | m + 1, true => ⟨.down (m + 1), rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
    change WalkEdge.tgt e = v at he; cases e with
    | up _ => subst he; rfl | down m => subst he; cases m <;> rfl | loopZero => subst he; rfl
  right_inv b := by cases v <;> cases b <;> rfl
private def walkEdgeEquiv : WalkEdge ≃ Unit ⊕ (ℕ ⊕ ℕ) where
  toFun | .loopZero => .inl () | .up n => .inr (.inl n) | .down n => .inr (.inr n)
  invFun | .inl () => .loopZero | .inr (.inl n) => .up n | .inr (.inr n) => .down n
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (n | n) <;> rfl
private lemma tsum_walkOut_nnreal (w : ℕ) (f : WalkEdge → ℝ≥0) :
    ∑' e : biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w, (f e.1 : ℝ≥0∞) =
      match w with
      | 0 => ((f (.up 0) + f .loopZero : ℝ≥0) : ℝ≥0∞)
      | m + 1 => ((f (.up (m + 1)) + f (.down m) : ℝ≥0) : ℝ≥0∞) := by
  rw [← Equiv.tsum_eq (walkOutEquiv w).symm, tsum_fintype, Fintype.sum_bool]
  cases w <;> simp [walkOutEquiv]
private lemma tsum_walkIn_nnreal (v : ℕ) (f : WalkEdge → ℝ≥0) :
    ∑' e : biasedWalkDiagram.toGenBratteliDiagram.inEdges 0 v, (f e.1 : ℝ≥0∞) =
      match v with
      | 0 => ((f (.down 0) + f .loopZero : ℝ≥0) : ℝ≥0∞)
      | m + 1 => ((f (.down (m + 1)) + f (.up m) : ℝ≥0) : ℝ≥0∞) := by
  rw [← Equiv.tsum_eq (walkInEquiv v).symm, tsum_fintype, Fintype.sum_bool]
  cases v <;> simp [walkInEquiv]

/-! #### Witness B (Column-Stochastic Probability IFS Measure) and Counterexample 3B -/

/-- Column-stochastic positive edge weights on `biasedWalkDiagram`: `2/3` on `loopZero`, `up n` and
`1/3` on `down n`. -/
noncomputable def biasedWalkColStochWeights : biasedWalkDiagram.E → ℝ≥0
  | .loopZero => 2 / 3 | .up _ => 2 / 3 | .down _ => 1 / 3
/-- Geometric probability vertex vector `q_w = (1/2)^{w + 1}` on `ℕ`. -/
noncomputable def geomHalfVertWeights : biasedWalkDiagram.V → ℝ≥0 :=
  fun (w : ℕ) ↦ (1 / 2 : ℝ≥0) ^ (w + 1)
theorem biasedWalkColStochWeights_pos (e : biasedWalkDiagram.E) :
    0 < biasedWalkColStochWeights e := by
  cases e <;> dsimp only [biasedWalkColStochWeights] <;> norm_num
theorem geomHalfVertWeights_pos (w : biasedWalkDiagram.V) : 0 < geomHalfVertWeights w := by
  let w' : ℕ := w; change 0 < (1 / 2 : ℝ≥0) ^ (w' + 1); positivity
theorem geomHalfVertWeights_tsum_eq_one :
    ∑' w : biasedWalkDiagram.V, (geomHalfVertWeights w : ℝ≥0∞) = 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at h
  exact (ENNReal.tsum_coe_eq (NNReal.hasSum_coe.1 (h.congr_fun fun _ ↦ by
    dsimp only [geomHalfVertWeights]; push_cast; ring))).trans ENNReal.coe_one
theorem biasedWalkColStochWeights_inEdges (v : biasedWalkDiagram.V) :
    ∑' e : biasedWalkDiagram.toGenBratteliDiagram.inEdges 0 v,
      (biasedWalkColStochWeights e.1 : ℝ≥0∞) = 1 := by
  refine (tsum_walkIn_nnreal v biasedWalkColStochWeights).trans ?_
  cases (v : ℕ) <;> dsimp only <;> rw [← ENNReal.coe_one] <;> congr 1 <;>
    dsimp only [biasedWalkColStochWeights] <;> norm_num
private lemma walkEdge_src_eq (e : WalkEdge) : WalkEdge.src e = match e with
    | .up n => n | .down n => n + 1 | .loopZero => 0 := by cases e <;> rfl
private lemma biasedWalk_r_eq (e : WalkEdge) : biasedWalkDiagram.r e = match e with
    | .up n => ((n + 1 : ℕ) : biasedWalkDiagram.V)
    | .down n => ((n : ℕ) : biasedWalkDiagram.V)
    | .loopZero => ((0 : ℕ) : biasedWalkDiagram.V) := by cases e <;> rfl

theorem biasedWalkColStoch_eigen (w : biasedWalkDiagram.V) :
    ∑' e : biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w,
      (biasedWalkColStochWeights e.1 : ℝ≥0∞) *
        (geomHalfVertWeights (biasedWalkDiagram.r e.1) : ℝ≥0∞) =
      (geomHalfVertWeights w : ℝ≥0∞) := by
  have h := tsum_walkOut_nnreal w fun e ↦ biasedWalkColStochWeights e *
    geomHalfVertWeights (biasedWalkDiagram.r e)
  simp only [ENNReal.coe_mul] at h; refine h.trans ?_; cases (w : ℕ) with
  | zero =>
    dsimp only; congr 1; apply NNReal.coe_inj.1; rw [biasedWalk_r_eq, biasedWalk_r_eq]
    dsimp only [biasedWalkColStochWeights, geomHalfVertWeights]; push_cast; norm_num
  | succ m =>
    dsimp only; congr 1; apply NNReal.coe_inj.1; rw [biasedWalk_r_eq, biasedWalk_r_eq]
    dsimp only [biasedWalkColStochWeights, geomHalfVertWeights]
    push_cast; rw [Nat.succ_eq_add_one]; ring

/-- Shift-invariant non-atomic Borel probability IFS measure on `biasedWalkDiagram`. -/
noncomputable def biasedWalkColStochIFSMeasure :
    Measure biasedWalkDiagram.toGenBratteliDiagram.PathSpace :=
  biasedWalkDiagram.ifsMeasure biasedWalkColStochWeights geomHalfVertWeights
    biasedWalkColStoch_eigen
instance instIsProbabilityMeasureBiasedWalkColStochIFSMeasure :
    IsProbabilityMeasure biasedWalkColStochIFSMeasure :=
  (biasedWalkDiagram.isProbabilityMeasure_ifsMeasure_iff _ _ _).2 geomHalfVertWeights_tsum_eq_one
theorem isIFSMeasure_biasedWalkColStochIFSMeasure :
    biasedWalkDiagram.IsIFSMeasure biasedWalkColStochIFSMeasure biasedWalkColStochWeights :=
  biasedWalkDiagram.isIFSMeasure_ifsMeasure _ _ _
instance instNullSingletonClassBiasedWalkColStochIFSMeasure :
    NullSingletonClass biasedWalkColStochIFSMeasure := by
  refine biasedWalkDiagram.toGenBratteliDiagram.nullSingletonClass_of_tendsto_cylinder fun x ↦ ?_
  have hc : ((2 / 3 : ℝ≥0) : ℝ≥0∞) < 1 := ENNReal.coe_lt_one_iff.2 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) (fun _ ↦ bot_le) fun n ↦ ?_
  rw [biasedWalkColStochIFSMeasure, biasedWalkDiagram.ifsMeasure_cylinder]
  calc (∏ k : Fin n, (biasedWalkColStochWeights ((x.prefixPath n).edge k) : ℝ≥0∞)) *
        (geomHalfVertWeights (x.prefixPath n).target : ℝ≥0∞)
      ≤ (∏ _ : Fin n, ((2 / 3 : ℝ≥0) : ℝ≥0∞)) * 1 := mul_le_mul'
        (Finset.prod_le_prod fun k _ ↦ ENNReal.coe_le_coe.2 <| by
          cases (x.prefixPath n).edge k <;> dsimp only [biasedWalkColStochWeights]
          · exact le_rfl
          · change (1 / 3 : ℝ) ≤ 2 / 3; norm_num
          · exact le_rfl)
        (ENNReal.coe_le_one_iff.2 (pow_le_one₀ (by positivity) (by norm_num)))
    _ = ((2 / 3 : ℝ≥0) : ℝ≥0∞) ^ n := by simp
theorem map_shift_biasedWalkColStochIFSMeasure :
    biasedWalkColStochIFSMeasure.map biasedWalkDiagram.shift = biasedWalkColStochIFSMeasure :=
  (biasedWalkDiagram.isIFSMeasure_map_shift_eq_self_iff isIFSMeasure_biasedWalkColStochIFSMeasure
    fun _ ↦ measure_lt_top _ _).2 fun v _ ↦ biasedWalkColStochWeights_inEdges v
theorem not_isTailInvariant_biasedWalkColStochIFSMeasure :
    ¬ biasedWalkDiagram.toGenBratteliDiagram.IsTailInvariant biasedWalkColStochIFSMeasure := by
  intro htail
  let r₁ := biasedWalkDiagram.cons .loopZero (GenBratteliDiagram.RootPath.nil _ (0 : ℕ)) rfl
  let r₂ := biasedWalkDiagram.cons (.down 0) (GenBratteliDiagram.RootPath.nil _ (0 : ℕ)) rfl
  have heq := htail 1 r₁ r₂ rfl
  rw [biasedWalkColStochIFSMeasure, biasedWalkDiagram.ifsMeasure_cylinder,
    biasedWalkDiagram.ifsMeasure_cylinder, Fin.prod_univ_one, Fin.prod_univ_one,
    show r₁.edge 0 = .loopZero from rfl, show r₂.edge 0 = .down 0 from rfl,
    show r₁.target = (0 : ℕ) from rfl, show r₂.target = (0 : ℕ) from rfl] at heq
  have h1 := (ENNReal.mul_left_inj (ENNReal.coe_pos.2 (geomHalfVertWeights_pos (0 : ℕ))).ne'
    ENNReal.coe_ne_top).1 heq
  have h3 : (2 / 3 : ℝ) = 1 / 3 := by
    simpa [biasedWalkColStochWeights] using congrArg NNReal.toReal (ENNReal.coe_inj.1 h1)
  norm_num at h3
/-- Perturbed edge-transition probabilities on `biasedWalkDiagram` putting `(1/2, 1/2)` at `0`. -/
noncomputable def biasedWalkPerturbedProb : ℕ → WalkEdge → ℝ≥0
  | 0, .loopZero => 1 / 2 | 0, .up 0 => 1 / 2
  | m + 1, .up k => if k = m + 1 then 1 / 3 else 0
  | m + 1, .down k => if k = m then 2 / 3 else 0 | _, _ => 0
/-- Perturbed stationary Markov matrix sharing `geomHalfVertWeights` while failing the IFS law. -/
noncomputable def biasedWalkPerturbedMarkov : StationaryMarkovMatrix biasedWalkDiagram where
  q := geomHalfVertWeights; q_pos := geomHalfVertWeights_pos
  prob w e := biasedWalkPerturbedProb w e
  prob_pos_iff w e := by
    let w' : ℕ := w; let e' : WalkEdge := e
    change 0 < biasedWalkPerturbedProb w' e' ↔ WalkEdge.src e' = w'
    rw [walkEdge_src_eq]
    match w', e' with
    | 0, .loopZero | 0, .up 0 | 0, .up (_ + 1) | 0, .down _ | _ + 1, .loopZero =>
      simp [biasedWalkPerturbedProb]
    | _ + 1, .up _ => dsimp only [biasedWalkPerturbedProb]; split_ifs with hk <;> simp [hk]
    | _ + 1, .down _ =>
      dsimp only [biasedWalkPerturbedProb]; split_ifs with hk
      · subst hk; simp
      · simp [hk]
  tsum_prob_eq_one w := by
    refine (tsum_walkOut_nnreal w (biasedWalkPerturbedProb w)).trans ?_
    cases (w : ℕ) <;> dsimp only <;> rw [← ENNReal.coe_one] <;> congr 1 <;>
      dsimp only [biasedWalkPerturbedProb] <;> simp only [↓reduceIte] <;> norm_num
/-- Perturbed full-support non-atomic probability measure on `biasedWalkDiagram`. -/
noncomputable def biasedWalkPerturbedMeasure :
    Measure biasedWalkDiagram.toGenBratteliDiagram.PathSpace :=
  biasedWalkDiagram.stationaryMarkovMeasure biasedWalkPerturbedMarkov
/-- Counterexample 3B: `biasedWalkPerturbedMeasure` is a full-support non-atomic probability
measure whose vertex vector satisfies `Pq = q` for `biasedWalkColStochWeights`, yet it is not an
IFS measure for `biasedWalkColStochWeights`. -/
theorem not_isIFSMeasure_biasedWalkPerturbedMeasure :
    IsProbabilityMeasure biasedWalkPerturbedMeasure ∧
      NullSingletonClass biasedWalkPerturbedMeasure ∧
      (∀ U : Set biasedWalkDiagram.toGenBratteliDiagram.PathSpace,
        IsOpen U → U.Nonempty → biasedWalkPerturbedMeasure U ≠ 0) ∧
      (∀ w : biasedWalkDiagram.V,
        ∑' e : biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w,
          (biasedWalkColStochWeights e.1 : ℝ≥0∞) *
            biasedWalkPerturbedMeasure
              (biasedWalkDiagram.toGenBratteliDiagram.vertCylinder 0 (biasedWalkDiagram.r e.1)) =
          biasedWalkPerturbedMeasure (biasedWalkDiagram.toGenBratteliDiagram.vertCylinder 0 w)) ∧
      ¬ biasedWalkDiagram.IsIFSMeasure biasedWalkPerturbedMeasure biasedWalkColStochWeights := by
  refine ⟨(biasedWalkDiagram.toGenBratteliDiagram.isProbabilityMeasure_markovMeasure_iff _).2
    geomHalfVertWeights_tsum_eq_one,
    biasedWalkDiagram.toGenBratteliDiagram.nullSingletonClass_markovMeasure_of_le _
      (c := ((2 / 3 : ℝ≥0) : ℝ≥0∞)) (ENNReal.coe_lt_one_iff.2 (by norm_num)) fun _ v e ↦ by
        rw [ENNReal.coe_le_coe]; let v' : ℕ := v
        change (biasedWalkPerturbedProb v' e : ℝ) ≤ (2 / 3 : ℝ)
        match v', e with
        | 0, .loopZero | 0, .up 0 | 0, .up (_ + 1) | 0, .down _ | _ + 1, .loopZero =>
          dsimp only [biasedWalkPerturbedProb]; push_cast; norm_num
        | _ + 1, .up _ | _ + 1, .down _ =>
          dsimp only [biasedWalkPerturbedProb]; split_ifs <;> push_cast <;> norm_num,
    fun U hU hne ↦ biasedWalkDiagram.toGenBratteliDiagram.dense_support_markovMeasure _ hU hne,
    fun w ↦ by
      have hvc : ∀ u : biasedWalkDiagram.V, biasedWalkPerturbedMeasure
          (biasedWalkDiagram.toGenBratteliDiagram.vertCylinder 0 u) = geomHalfVertWeights u :=
        fun u ↦ biasedWalkDiagram.toGenBratteliDiagram.markovMeasure_vertCylinder_zero _ u
      simpa only [hvc] using biasedWalkColStoch_eigen w, fun hifs ↦ ?_⟩
  let r₀ := biasedWalkDiagram.cons .loopZero (GenBratteliDiagram.RootPath.nil _ (0 : ℕ)) rfl
  have hcyl := hifs.measure_cylinder r₀
  rw [biasedWalkPerturbedMeasure, biasedWalkDiagram.stationaryMarkovMeasure_cylinder,
    show biasedWalkDiagram.stationaryMarkovMeasure biasedWalkPerturbedMarkov
      (biasedWalkDiagram.toGenBratteliDiagram.vertCylinder 0 r₀.target) =
      geomHalfVertWeights (0 : ℕ) from
      biasedWalkDiagram.toGenBratteliDiagram.markovMeasure_vertCylinder_zero _ (0 : ℕ),
    Fin.prod_univ_one, Fin.prod_univ_one, show r₀.start = (0 : ℕ) from rfl,
    show r₀.edge 0 = .loopZero from rfl,
    show biasedWalkDiagram.s .loopZero = (0 : ℕ) from rfl] at hcyl
  have h1 : ((geomHalfVertWeights (0 : ℕ) * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      (((2 / 3 : ℝ≥0) * geomHalfVertWeights (0 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_mul]; exact hcyl
  have h2 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (2 / 3 : ℝ) * (1 / 2 : ℝ) := by
    simpa [geomHalfVertWeights] using congrArg NNReal.toReal (ENNReal.coe_inj.1 h1)
  norm_num at h2

/-! #### Witness A (`∑' e, p e = 1`, `σ`-Finite Non-Shift-Invariant IFS Measure) -/

/-- Recursive integer eigenvector `q_0 = 1`, `q_1 = 6`, `q_{m+2} = 16·2^m q_{m+1} - 4 q_m` for the
probability edge weights `biasedWalkProbEdgeWeights` on `biasedWalkDiagram`. -/
def walkProbEdgeVertNat : ℕ → ℕ
  | 0 => 1 | 1 => 6 | m + 2 => 16 * 2 ^ m * walkProbEdgeVertNat (m + 1) - 4 * walkProbEdgeVertNat m
private lemma walkProbEdgeVertNat_lt_succ : ∀ m : ℕ,
    walkProbEdgeVertNat m < walkProbEdgeVertNat (m + 1)
  | 0 => by decide
  | m + 1 => by
    have ih := walkProbEdgeVertNat_lt_succ m
    have h16 : 16 * walkProbEdgeVertNat (m + 1) ≤ 16 * 2 ^ m * walkProbEdgeVertNat (m + 1) :=
      Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left 16 (Nat.one_le_two_pow (n := m)))
    change walkProbEdgeVertNat (m + 1) <
      16 * 2 ^ m * walkProbEdgeVertNat (m + 1) - 4 * walkProbEdgeVertNat m; omega
private lemma walkProbEdgeVertNat_pos : ∀ w : ℕ, 0 < walkProbEdgeVertNat w
  | 0 => by decide | m + 1 => (walkProbEdgeVertNat_pos m).trans (walkProbEdgeVertNat_lt_succ m)
private lemma four_mul_walkProbEdgeVertNat_le (m : ℕ) :
    4 * walkProbEdgeVertNat m ≤ 16 * 2 ^ m * walkProbEdgeVertNat (m + 1) := by
  have ih := walkProbEdgeVertNat_lt_succ m
  have h16 : 16 * walkProbEdgeVertNat (m + 1) ≤ 16 * 2 ^ m * walkProbEdgeVertNat (m + 1) :=
    Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left 16 (Nat.one_le_two_pow (n := m)))
  omega
/-- Strictly positive `ℝ≥0` vertex vector `q_w = walkProbEdgeVertNat w` on `biasedWalkDiagram`. -/
def walkProbEdgeVertWeights : biasedWalkDiagram.V → ℝ≥0 := fun (w : ℕ) ↦ walkProbEdgeVertNat w
private lemma walkProbEdgeVertWeights_pos (w : biasedWalkDiagram.V) :
    0 < walkProbEdgeVertWeights w := by
  let w' : ℕ := w; change (0 : ℝ≥0) < (walkProbEdgeVertNat w' : ℝ≥0)
  exact_mod_cast walkProbEdgeVertNat_pos w'
/-- Strictly positive probability edge weights (`∑_e p_e = 1`) on `biasedWalkDiagram`:
`p(loopZero) = 1/4`, `p(up n) = (1/4)(1/2)^{n+1}`, `p(down m) = (1/2)(1/2)^{m+1}`. -/
noncomputable def biasedWalkProbEdgeWeights : biasedWalkDiagram.E → ℝ≥0
  | .loopZero => 1 / 4 | .up n => (1 / 4 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ (n + 1)
  | .down m => (1 / 2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ (m + 1)
theorem biasedWalkProbEdgeWeights_pos (e : biasedWalkDiagram.E) :
    0 < biasedWalkProbEdgeWeights e := by
  cases e <;> dsimp only [biasedWalkProbEdgeWeights] <;> positivity
theorem biasedWalkProbEdgeWeights_tsum_eq_one :
    ∑' e : biasedWalkDiagram.E, (biasedWalkProbEdgeWeights e : ℝ≥0∞) = 1 := by
  have hgeom : ∑' n : ℕ, (((1 / 2 : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) = 1 :=
    geomHalfVertWeights_tsum_eq_one
  change ∑' e : WalkEdge, (biasedWalkProbEdgeWeights e : ℝ≥0∞) = 1
  rw [← Equiv.tsum_eq walkEdgeEquiv.symm,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    tsum_fintype, Fintype.sum_unique]
  change ((1 / 4 : ℝ≥0) : ℝ≥0∞) +
      ((∑' n : ℕ, ((1 / 4 : ℝ≥0) : ℝ≥0∞) * (((1 / 2 : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞)) +
        ∑' m : ℕ, ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (((1 / 2 : ℝ≥0) ^ (m + 1) : ℝ≥0) : ℝ≥0∞)) = 1
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hgeom, mul_one, mul_one,
    ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
  congr 1; apply NNReal.coe_inj.1; push_cast; norm_num
theorem biasedWalkProbEdge_eigen (w : biasedWalkDiagram.V) :
    ∑' e : biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w,
      (biasedWalkProbEdgeWeights e.1 : ℝ≥0∞) *
        (walkProbEdgeVertWeights (biasedWalkDiagram.r e.1) : ℝ≥0∞) =
      (walkProbEdgeVertWeights w : ℝ≥0∞) := by
  have h := tsum_walkOut_nnreal w fun e ↦ biasedWalkProbEdgeWeights e *
    walkProbEdgeVertWeights (biasedWalkDiagram.r e)
  simp only [ENNReal.coe_mul] at h; refine h.trans ?_; cases (w : ℕ) with
  | zero =>
    dsimp only; congr 1; apply NNReal.coe_inj.1; rw [biasedWalk_r_eq, biasedWalk_r_eq]
    dsimp only [biasedWalkProbEdgeWeights, walkProbEdgeVertWeights]
    push_cast; simp [walkProbEdgeVertNat]; norm_num
  | succ m =>
    dsimp only; congr 1; apply NNReal.coe_inj.1; rw [biasedWalk_r_eq, biasedWalk_r_eq]
    dsimp only [biasedWalkProbEdgeWeights, walkProbEdgeVertWeights]
    have hrec : (walkProbEdgeVertNat (m + 2) : ℝ) + 4 * (walkProbEdgeVertNat m : ℝ) =
        16 * (2 : ℝ) ^ m * (walkProbEdgeVertNat (m + 1) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (four_mul_walkProbEdgeVertNat_le m)
    push_cast; rw [Nat.succ_eq_add_one]
    have h2m : ((1 / 2 : ℝ) ^ m) * ((2 : ℝ) ^ m) = 1 := by rw [← mul_pow]; norm_num
    refine mul_right_cancel₀ (show (16 * (2 : ℝ) ^ m) ≠ 0 by positivity) ?_
    calc _ = ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) * ((walkProbEdgeVertNat (m + 2) : ℝ) +
            4 * (walkProbEdgeVertNat m : ℝ)) := by ring
      _ = _ := by rw [h2m, one_mul, hrec]; ring
/-- Explicit `σ`-finite full-support Borel IFS measure on `biasedWalkDiagram` for the probability
edge vector `biasedWalkProbEdgeWeights` (`∑' e, p e = 1`). -/
noncomputable def biasedWalkProbEdgeIFSMeasure :
    Measure biasedWalkDiagram.toGenBratteliDiagram.PathSpace :=
  biasedWalkDiagram.ifsMeasure biasedWalkProbEdgeWeights walkProbEdgeVertWeights
    biasedWalkProbEdge_eigen
instance instSigmaFiniteBiasedWalkProbEdgeIFSMeasure : SigmaFinite biasedWalkProbEdgeIFSMeasure :=
  biasedWalkDiagram.instSigmaFiniteIfsMeasure _ _ _
theorem isIFSMeasure_biasedWalkProbEdgeIFSMeasure :
    biasedWalkDiagram.IsIFSMeasure biasedWalkProbEdgeIFSMeasure biasedWalkProbEdgeWeights :=
  biasedWalkDiagram.isIFSMeasure_ifsMeasure _ _ _
theorem dense_support_biasedWalkProbEdgeIFSMeasure
    {U : Set biasedWalkDiagram.toGenBratteliDiagram.PathSpace} (hU : IsOpen U) (hne : U.Nonempty) :
    biasedWalkProbEdgeIFSMeasure U ≠ 0 := by
  rw [biasedWalkProbEdgeIFSMeasure,
    biasedWalkDiagram.ifsMeasure_eq_stationaryMarkovMeasure _ _ biasedWalkProbEdge_eigen
      biasedWalkProbEdgeWeights_pos walkProbEdgeVertWeights_pos]
  exact biasedWalkDiagram.toGenBratteliDiagram.dense_support_markovMeasure _ hU hne
private lemma biasedWalkProbEdgeIFSMeasure_vc0 (w : biasedWalkDiagram.V) :
    biasedWalkProbEdgeIFSMeasure (biasedWalkDiagram.toGenBratteliDiagram.vertCylinder 0 w) =
      walkProbEdgeVertWeights w := biasedWalkDiagram.ifsMeasure_vertCylinder_zero _ _ _ w
theorem not_isTailInvariant_biasedWalkProbEdgeIFSMeasure :
    ¬ biasedWalkDiagram.toGenBratteliDiagram.IsTailInvariant biasedWalkProbEdgeIFSMeasure :=
  biasedWalkDiagram.not_isTailInvariant_of_isIFSMeasure_of_tsum_eq_one
    biasedWalkDiagram_isIrreducible biasedWalkProbEdgeWeights_pos
    biasedWalkProbEdgeWeights_tsum_eq_one isIFSMeasure_biasedWalkProbEdgeIFSMeasure
    ⟨((0 : ℕ) : biasedWalkDiagram.V), by
      rw [biasedWalkProbEdgeIFSMeasure_vc0 ((0 : ℕ) : biasedWalkDiagram.V)]
      exact ENNReal.coe_pos.2 (walkProbEdgeVertWeights_pos (0 : ℕ))⟩
    fun w ↦ by rw [biasedWalkProbEdgeIFSMeasure_vc0 w]; exact ENNReal.coe_lt_top
/-- Under `∑' e, p e = 1`, `biasedWalkProbEdgeIFSMeasure` is a full-support `σ`-finite discrete
Bratteli IFS measure on `biasedWalkDiagram` that is not shift-invariant. -/
theorem biasedWalkProbEdgeIFSMeasure_map_shift_ne :
    biasedWalkProbEdgeIFSMeasure.map biasedWalkDiagram.shift ≠ biasedWalkProbEdgeIFSMeasure := by
  intro hmap
  have hcol := (biasedWalkDiagram.isIFSMeasure_map_shift_eq_self_iff
    isIFSMeasure_biasedWalkProbEdgeIFSMeasure fun w ↦ by
      rw [biasedWalkProbEdgeIFSMeasure_vc0 w]; exact ENNReal.coe_lt_top).1 hmap
    ((1 : ℕ) : biasedWalkDiagram.V) (by
      rw [biasedWalkProbEdgeIFSMeasure_vc0 ((1 : ℕ) : biasedWalkDiagram.V)]
      exact (ENNReal.coe_pos.2 (walkProbEdgeVertWeights_pos (1 : ℕ))).ne')
  have hcol' := (tsum_walkIn_nnreal 1 biasedWalkProbEdgeWeights).symm.trans hcol
  rw [← ENNReal.coe_one] at hcol'
  have hreal : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 1 = 1 := by
    have h0 := congrArg NNReal.toReal (ENNReal.coe_inj.1 hcol')
    dsimp only [biasedWalkProbEdgeWeights] at h0; push_cast at h0; exact h0
  norm_num at hreal
end BiasedWalkWitnesses
end Papers.arxiv_2210_14059
