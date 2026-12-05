module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Convergence in Probability and Conditional Variance Criteria

This module formalizes convergence in probability along sequences of probability spaces and
Lemmas 2.4 and 2.5 of Pritchard and Wilson (`arXiv:2205.15418v1`, Section 2.2), together with
fiberwise conditional expectation/variance tools on finite probability spaces.

## Main declarations

- `Papers.arxiv_2205_15418.TendstoInProb`:
  Convergence in probability to a constant along varying probability spaces.
- `Papers.arxiv_2205_15418.TendstoInProb.tendsto_integral_of_bounded`:
  Bounded convergence of expectations from convergence in probability.
- `Papers.arxiv_2205_15418.lem_C`, `Papers.arxiv_2205_15418.lem_CC`:
  Convergence in probability from variance-to-mean and conditional variance-to-mean bounds.
- `Papers.arxiv_2205_15418.condMean`, `Papers.arxiv_2205_15418.condVar`,
  `Papers.arxiv_2205_15418.lem_CC_of_fiber`:
  Fiberwise conditioning on finite probability spaces.

## Source correspondence

- `arxiv.tex`, Section 2.2:
  - Unconditional and conditional variance criteria: ,

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-- Convergence in probability of a sequence of real random variables `X n : Ω n → ℝ` under
measures `P n` to a real constant `c`. -/
def TendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun n ↦ (P n).real {ω | ε < |X n ω - c|}) Filter.atTop (nhds 0)

/-- Unfolding lemma for `TendstoInProb`. -/
theorem tendstoInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) :
    TendstoInProb P X c ↔
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun n ↦ (P n).real {ω | ε < |X n ω - c|}) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Equivalence between strict and non-strict tail thresholds in the definition of
`TendstoInProb`. -/
theorem tendstoInProb_iff_ge {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)] (X : ∀ n, Ω n → ℝ) (c : ℝ) :
    TendstoInProb P X c ↔
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - c|}) Filter.atTop (nhds 0) := by
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω (hω : ε ≤ |X n ω - c|) ↦ ?_)
    change ε / 2 < |X n ω - c|; linarith
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω (hω : ε < |X n ω - c|) ↦ ?_)
    change ε ≤ |X n ω - c|; exact le_of_lt hω

/-- A deterministic constant sequence converges in probability to that constant. -/
theorem tendstoInProb_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (c : ℝ) :
    TendstoInProb P (fun _ _ ↦ c) c := by
  intro ε hε
  have h_empty : ∀ n, {ω : Ω n | ε < |(c : ℝ) - c|} = ∅ := fun n ↦ by
    ext ω; simp [not_lt.mpr hε.le]
  simp_rw [h_empty, measureReal_empty]; exact tendsto_const_nhds

/-- A deterministic real sequence converging to `c` also converges in probability to `c`. -/
theorem tendstoInProb_of_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) {a : ℕ → ℝ} {c : ℝ} (ha : Filter.Tendsto a Filter.atTop (nhds c)) :
    TendstoInProb P (fun n _ ↦ a n) c := by
  intro ε hε
  rw [Metric.tendsto_atTop] at ha
  rcases ha ε hε with ⟨N, hN⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h_le : |a n - c| ≤ ε := le_of_lt (by simpa [Real.dist_eq] using hN n hn)
  have h_empty : {ω : Ω n | ε < |a n - c|} = ∅ := by ext ω; simp [not_lt.mpr h_le]
  rw [h_empty, measureReal_empty]

/-- Continuous mapping theorem for convergence in probability to a constant (one variable). -/
theorem TendstoInProb.comp_continuousAt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProb P X c) {f : ℝ → ℝ} (hf : ContinuousAt f c) :
    TendstoInProb P (fun n ω ↦ f (X n ω)) (f c) := by
  intro ε hε
  rw [Metric.continuousAt_iff] at hf
  rcases hf ε hε with ⟨δ, hδ, hfδ⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX (δ / 2) (half_pos hδ))
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω (hω : ε < |f (X n ω) - f c|) ↦ ?_)
  change δ / 2 < |X n ω - c|
  by_contra h_not; push Not at h_not
  have h_flt := hfδ (show dist (X n ω) c < δ by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at h_flt; linarith

/-- Continuous mapping theorem for convergence in probability to constants (two variables). -/
theorem TendstoInProb.comp_continuousAt₂ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProb P X c₁) (hY : TendstoInProb P Y c₂)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousAt (Function.uncurry f) (c₁, c₂)) :
    TendstoInProb P (fun n ω ↦ f (X n ω) (Y n ω)) (f c₁ c₂) := by
  intro ε hε
  rw [Metric.continuousAt_iff] at hf
  rcases hf ε hε with ⟨δ, hδ, hfδ⟩
  have h_sum : Filter.Tendsto
      (fun n ↦ (P n).real {ω | δ / 2 < |X n ω - c₁|} + (P n).real {ω | δ / 2 < |Y n ω - c₂|})
      Filter.atTop (nhds 0) := by
    simpa using (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum
    (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono ?_).trans (measureReal_union_le _ _))
  intro ω (hω : ε < |f (X n ω) (Y n ω) - f c₁ c₂|)
  change δ / 2 < |X n ω - c₁| ∨ δ / 2 < |Y n ω - c₂|
  by_contra h_not; push Not at h_not
  have h_dist : dist (X n ω, Y n ω) (c₁, c₂) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨by linarith [h_not.1], by linarith [h_not.2]⟩
  have h_flt := hfδ h_dist
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at h_flt; linarith

/-- Sum of two sequences converging in probability to constants. -/
theorem TendstoInProb.add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProb P X c₁) (hY : TendstoInProb P Y c₂) :
    TendstoInProb P (fun n ω ↦ X n ω + Y n ω) (c₁ + c₂) :=
  hX.comp_continuousAt₂ hY continuous_add.continuousAt

/-- Difference of two sequences converging in probability to constants. -/
theorem TendstoInProb.sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProb P X c₁) (hY : TendstoInProb P Y c₂) :
    TendstoInProb P (fun n ω ↦ X n ω - Y n ω) (c₁ - c₂) :=
  hX.comp_continuousAt₂ hY continuous_sub.continuousAt

/-- Product of two sequences converging in probability to constants. -/
theorem TendstoInProb.mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProb P X c₁) (hY : TendstoInProb P Y c₂) :
    TendstoInProb P (fun n ω ↦ X n ω * Y n ω) (c₁ * c₂) :=
  hX.comp_continuousAt₂ hY continuous_mul.continuousAt

/-- Quotient of two sequences converging in probability to constants with nonzero denominator
limit. -/
theorem TendstoInProb.div {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProb P X c₁) (hY : TendstoInProb P Y c₂) (hc₂ : c₂ ≠ 0) :
    TendstoInProb P (fun n ω ↦ X n ω / Y n ω) (c₁ / c₂) :=
  hX.comp_continuousAt₂ hY (continuousAt_fst.div continuousAt_snd hc₂)

/-- Negation of a sequence converging in probability to a constant. -/
theorem TendstoInProb.neg {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProb P X c) :
    TendstoInProb P (fun n ω ↦ -X n ω) (-c) :=
  hX.comp_continuousAt continuous_neg.continuousAt

/-- Absolute value of a sequence converging in probability to a constant. -/
theorem TendstoInProb.abs {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProb P X c) :
    TendstoInProb P (fun n ω ↦ |X n ω|) |c| :=
  hX.comp_continuousAt continuous_abs.continuousAt

/-- Scalar multiplication of a sequence converging in probability to a constant. -/
theorem TendstoInProb.const_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (a : ℝ) (hX : TendstoInProb P X c) :
    TendstoInProb P (fun n ω ↦ a * X n ω) (a * c) :=
  (tendstoInProb_const P a).mul hX

/-- Finite sum of sequences converging in probability to constants. -/
theorem TendstoInProb.sum_finset {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] (s : Finset ι)
    {X : ι → ∀ n, Ω n → ℝ} {c : ι → ℝ}
    (hX : ∀ i ∈ s, TendstoInProb P (X i) (c i)) :
    TendstoInProb P (fun n ω ↦ ∑ i ∈ s, X i n ω) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInProb_const P 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hX b (Finset.mem_insert_of_mem hb))

/-- Congruence of `TendstoInProb` for eventually equal sequences of random variables. -/
theorem TendstoInProb.congr_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProb P X c) (hXY : ∀ᶠ n in Filter.atTop, ∀ ω, X n ω = Y n ω) :
    TendstoInProb P Y c := by
  intro ε hε
  refine (hX ε hε).congr' ?_
  filter_upwards [hXY] with n hn; congr 1; ext ω; simp [hn ω]

/-- Sandwich theorem for convergence in probability when `L n ≤ X n ≤ U n` eventually and both
`L n` and `U n` converge in probability to `c`. -/
theorem TendstoInProb.of_le_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {L X U : ∀ n, Ω n → ℝ} {c : ℝ}
    (hL : TendstoInProb P L c) (hU : TendstoInProb P U c)
    (hleL : ∀ᶠ n in Filter.atTop, ∀ ω, L n ω ≤ X n ω)
    (hleU : ∀ᶠ n in Filter.atTop, ∀ ω, X n ω ≤ U n ω) :
    TendstoInProb P X c := by
  intro ε hε
  have h_sum : Filter.Tendsto
      (fun n ↦ (P n).real {ω | ε < |L n ω - c|} + (P n).real {ω | ε < |U n ω - c|})
      Filter.atTop (nhds 0) := by
    simpa using (hL ε hε).add (hU ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hleL, hleU] with n hnL hnU
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω (hω : ε < |X n ω - c|)
  change ε < |L n ω - c| ∨ ε < |U n ω - c|
  rw [lt_abs] at hω
  rcases hω with h_gt | h_lt
  · right; exact lt_of_lt_of_le (by linarith [hnU ω]) (le_abs_self _)
  · left; exact lt_of_lt_of_le (by linarith [hnL ω]) (neg_le_abs _)

/-- If `X n` converges in probability to `c` and the probability that `X n ≠ Y n` tends to `0`,
then `Y n` also converges in probability to `c`. -/
theorem TendstoInProb.of_tendsto_measure_ne {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProb P X c)
    (hXY : Filter.Tendsto (fun n ↦ (P n).real {ω | X n ω ≠ Y n ω}) Filter.atTop (nhds 0)) :
    TendstoInProb P Y c := by
  intro ε hε
  have h_sum : Filter.Tendsto
      (fun n ↦ (P n).real {ω | ε < |X n ω - c|} + (P n).real {ω | X n ω ≠ Y n ω})
      Filter.atTop (nhds 0) := by simpa using (hX ε hε).add hXY
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum
    (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono ?_).trans (measureReal_union_le _ _))
  intro ω (hω : ε < |Y n ω - c|)
  change ε < |X n ω - c| ∨ X n ω ≠ Y n ω
  by_cases h_eq : X n ω = Y n ω
  · left; rwa [h_eq]
  · right; exact h_eq

/-- Bounded convergence in `L¹` from convergence in probability to a constant. -/
theorem TendstoInProb.tendsto_integral_abs_sub_of_bounded {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {c M : ℝ} (hX_int : ∀ n, Integrable (X n) (P n))
    (hX_bdd : ∀ᶠ n in Filter.atTop, ∀ ω, |X n ω| ≤ M) (hX : TendstoInProb P X c) :
    Filter.Tendsto (fun n ↦ ∫ ω, |X n ω - c| ∂(P n)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_nonneg : ∀ n, 0 ≤ ∫ ω, |X n ω - c| ∂(P n) :=
    fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _
  let K : ℝ := max M 0 + |c| + 1
  have hK_pos : 0 < K := by positivity
  have h_prob := hX (ε / 2) (half_pos hε)
  rw [Metric.tendsto_nhds] at h_prob
  filter_upwards [hX_bdd, h_prob (ε / (2 * K)) (div_pos hε (mul_pos two_pos hK_pos))] with n hn hpn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_nonneg n)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hpn
  have h_aem : AEMeasurable (X n) (P n) := (hX_int n).aemeasurable
  let Y : Ω n → ℝ := h_aem.mk (X n)
  have hY_meas : Measurable Y := h_aem.measurable_mk
  have hXY : X n =ᵐ[P n] Y := h_aem.ae_eq_mk
  let E : Set (Ω n) := {ω | ε / 2 < |Y ω - c|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const ((hY_meas.sub measurable_const).norm)
  have hE_prob : (P n).real E = (P n).real {ω | ε / 2 < |X n ω - c|} := by
    dsimp [Measure.real, E]; congr 1
    refine measure_congr ?_; filter_upwards [hXY] with ω hω; simp [hω]
  have h_int_eq : ∫ ω, |X n ω - c| ∂(P n) = ∫ ω, |Y ω - c| ∂(P n) := by
    refine integral_congr_ae ?_; filter_upwards [hXY] with ω hω; simp [hω]
  rw [h_int_eq]
  have h_pt : ∀ᵐ ω ∂(P n), |Y ω - c| ≤ ε / 2 + E.indicator (fun _ ↦ K) ω := by
    filter_upwards [hXY] with ω hω
    rw [← hω]
    by_cases h_mem : ω ∈ E
    · rw [Set.indicator_of_mem h_mem]
      have h1 : |X n ω - c| ≤ |X n ω| + |c| := abs_sub _ _
      have h2 : |X n ω| ≤ max M 0 := (hn ω).trans (le_max_left M 0)
      dsimp [K]; linarith
    · rw [Set.indicator_of_notMem h_mem, add_zero]
      change ¬(ε / 2 < |Y ω - c|) at h_mem
      rw [← hω, not_lt] at h_mem; exact h_mem
  have h_ind_int : Integrable (E.indicator (fun _ ↦ K)) (P n) :=
    (integrable_const K).indicator hE_meas
  have h_Y_int : Integrable (fun ω ↦ |Y ω - c|) (P n) :=
    (((hX_int n).congr hXY).sub (integrable_const c)).abs
  have h_le : ∫ ω, |Y ω - c| ∂(P n) ≤ ∫ ω, (ε / 2 + E.indicator (fun _ ↦ K) ω) ∂(P n) :=
    integral_mono_ae h_Y_int ((integrable_const (ε / 2)).add h_ind_int) h_pt
  rw [integral_add (integrable_const (ε / 2)) h_ind_int, integral_const, probReal_univ, one_smul,
    integral_indicator hE_meas, setIntegral_const, smul_eq_mul, hE_prob] at h_le
  have h_mul : (P n).real {ω | ε / 2 < |X n ω - c|} * K < (ε / (2 * K)) * K :=
    mul_lt_mul_of_pos_right hpn hK_pos
  have h_cancel : (ε / (2 * K)) * K = ε / 2 := by field_simp [hK_pos.ne']
  linarith

/-- Bounded convergence of expectations from convergence in probability to a constant. -/
theorem TendstoInProb.tendsto_integral_of_bounded {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {c M : ℝ} (hX_int : ∀ n, Integrable (X n) (P n))
    (hX_bdd : ∀ᶠ n in Filter.atTop, ∀ ω, |X n ω| ≤ M) (hX : TendstoInProb P X c) :
    Filter.Tendsto (fun n ↦ ∫ ω, X n ω ∂(P n)) Filter.atTop (nhds c) := by
  have h_abs := hX.tendsto_integral_abs_sub_of_bounded hX_int hX_bdd
  rw [Metric.tendsto_nhds] at h_abs ⊢
  intro ε hε
  filter_upwards [h_abs ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hn
  rw [Real.dist_eq]
  have h_sub : ∫ ω, X n ω ∂(P n) - c = ∫ ω, (X n ω - c) ∂(P n) := by
    rw [integral_sub (hX_int n) (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [h_sub]
  exact (abs_integral_le_integral_abs).trans_lt hn

/-- If `(X n)` has variance bounded by its expectation and `(1 / n) * E[X n] → c`, then
`(1 / n) * X n` converges in probability to `c`. -/
theorem lem_C {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → ℝ) {c : ℝ} (hX : ∀ n, MemLp (X n) 2 (P n))
    (hvar : ∀ n, ProbabilityTheory.variance (X n) (P n) ≤ ∫ ω, X n ω ∂(P n))
    (hmean : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ ω, X n ω ∂(P n))
      Filter.atTop (nhds c)) :
    TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * X n ω) c := by
  let μ : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) * ∫ ω, X n ω ∂(P n)
  suffices h_centered : TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * X n ω - μ n) 0 by
    have h_add := h_centered.add (tendstoInProb_of_tendsto P hmean)
    rw [zero_add] at h_add
    exact h_add.congr_eventually (Eventually.of_forall fun n ω ↦ sub_add_cancel _ _)
  intro ε hε
  have h_inv : Filter.Tendsto
      (fun n : ℕ ↦ (1 / ε ^ 2) * (1 / (n : ℝ))) Filter.atTop (nhds ((1 / ε ^ 2) * 0)) :=
    (tendsto_const_nhds (x := 1 / ε ^ 2)).mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h_inv
  have h_bound_lim : Filter.Tendsto
      (fun n : ℕ ↦ μ n * ((1 / ε ^ 2) * (1 / (n : ℝ)))) Filter.atTop (nhds (c * 0)) :=
    hmean.mul h_inv
  rw [mul_zero] at h_bound_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_bound_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn_pos ↦ ?_⟩
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h_sub : {ω : Ω n | ε < |(1 / (n : ℝ)) * X n ω - μ n - 0|} ⊆
      {ω : Ω n | ε * (n : ℝ) ≤ |X n ω - ∫ ω', X n ω' ∂(P n)|} := by
    intro ω (hω : ε < |(1 / (n : ℝ)) * X n ω - μ n - 0|)
    change ε * (n : ℝ) ≤ |X n ω - ∫ ω', X n ω' ∂(P n)|
    have h_eq : (1 / (n : ℝ)) * X n ω - μ n - 0 =
        (1 / (n : ℝ)) * (X n ω - ∫ ω', X n ω' ∂(P n)) := by dsimp [μ]; ring
    rw [h_eq, abs_mul, abs_of_pos (one_div_pos.mpr hn_real), one_div_mul_eq_div,
      lt_div_iff₀ hn_real] at hω
    exact le_of_lt hω
  have h_cheb := ProbabilityTheory.meas_ge_le_variance_div_sq (hX n)
    (mul_pos hε hn_real : 0 < ε * (n : ℝ))
  have h_toReal : (P n).real {ω | ε * (n : ℝ) ≤ |X n ω - ∫ ω', X n ω' ∂(P n)|} ≤
      ProbabilityTheory.variance (X n) (P n) / (ε * (n : ℝ)) ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_cheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)))
  calc
    (P n).real {ω | ε < |(1 / (n : ℝ)) * X n ω - μ n - 0|}
      ≤ (P n).real {ω | ε * (n : ℝ) ≤ |X n ω - ∫ ω', X n ω' ∂(P n)|} := measureReal_mono h_sub
    _ ≤ ProbabilityTheory.variance (X n) (P n) / (ε * (n : ℝ)) ^ 2 := h_toReal
    _ ≤ (∫ ω, X n ω ∂(P n)) / (ε * (n : ℝ)) ^ 2 := by gcongr; exact hvar n
    _ = μ n * ((1 / ε ^ 2) * (1 / (n : ℝ))) := by dsimp [μ]; field_simp

private lemma tendstoInProb_of_sub_sq_setIntegral_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X Y : ∀ n, Ω n → ℝ) {c : ℝ}
    (hB_m : ∀ n, MeasurableSet {ω | Y n ω ≤ (|c| + 1) * (n : ℝ)})
    (hZ_int : ∀ n, Integrable (fun ω ↦ (X n ω - Y n ω) ^ 2) (P n))
    (h_int_le : ∀ n,
      ∫ ω in {ω | Y n ω ≤ (|c| + 1) * (n : ℝ)}, (X n ω - Y n ω) ^ 2 ∂(P n) ≤
        (|c| + 1) * (n : ℝ))
    (hmean : TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * Y n ω) c) :
    TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * X n ω) c := by
  classical
  suffices h_diff : TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * X n ω - (1 / (n : ℝ)) * Y n ω) 0 by
    have h_add := h_diff.add hmean
    rw [zero_add] at h_add
    exact h_add.congr_eventually (Eventually.of_forall fun n ω ↦ sub_add_cancel _ _)
  intro ε hε
  let B : ∀ n, Set (Ω n) := fun n ↦ {ω | Y n ω ≤ (|c| + 1) * (n : ℝ)}
  have h_compl_lim := hmean 1 zero_lt_one
  have h_main_lim : Filter.Tendsto
      (fun n : ℕ ↦ ((|c| + 1) / ε ^ 2) * (1 / (n : ℝ)))
      Filter.atTop (nhds (((|c| + 1) / ε ^ 2) * 0)) :=
    (tendsto_const_nhds (x := (|c| + 1) / ε ^ 2)).mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h_main_lim
  have h_sum_lim := h_main_lim.add h_compl_lim
  rw [add_zero] at h_sum_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A : Set (Ω n) := {ω | ε < |(1 / (n : ℝ)) * X n ω - (1 / (n : ℝ)) * Y n ω - 0|}
  have h_cover : A ⊆ (A ∩ B n) ∪ (B n)ᶜ := fun ω hω ↦
    if hB : ω ∈ B n then Or.inl ⟨hω, hB⟩ else Or.inr hB
  have h_union : (P n).real A ≤ (P n).real (A ∩ B n) + (P n).real (B n)ᶜ :=
    (measureReal_mono h_cover).trans (measureReal_union_le _ _)
  have h_compl_le : (P n).real (B n)ᶜ ≤
      (P n).real {ω | 1 < |(1 / (n : ℝ)) * Y n ω - c|} := by
    refine measureReal_mono fun ω (hω : ω ∉ B n) ↦ ?_
    change ¬(Y n ω ≤ (|c| + 1) * (n : ℝ)) at hω; rw [not_le] at hω
    change 1 < |(1 / (n : ℝ)) * Y n ω - c|
    have h_div : |c| + 1 < (1 / (n : ℝ)) * Y n ω := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hn_pos]; exact hω
    have h_sub : 1 < (1 / (n : ℝ)) * Y n ω - c := by linarith [le_abs_self c]
    exact h_sub.trans_le (le_abs_self _)
  have h_AB_le : (P n).real (A ∩ B n) ≤ ((|c| + 1) / ε ^ 2) * (1 / (n : ℝ)) := by
    let S : Set (Ω n) := {ω | (ε * (n : ℝ)) ^ 2 ≤ (X n ω - Y n ω) ^ 2} ∩ B n
    have h_AB_sub_S : A ∩ B n ⊆ S := by
      rintro ω ⟨hωA, hωB⟩
      refine ⟨?_, hωB⟩
      change ε < |(1 / (n : ℝ)) * X n ω - (1 / (n : ℝ)) * Y n ω - 0| at hωA
      change (ε * (n : ℝ)) ^ 2 ≤ (X n ω - Y n ω) ^ 2
      have h_eq : (1 / (n : ℝ)) * X n ω - (1 / (n : ℝ)) * Y n ω - 0 =
          (1 / (n : ℝ)) * (X n ω - Y n ω) := by ring
      rw [h_eq, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div_mul_eq_div,
        lt_div_iff₀ hn_pos] at hωA
      have h_nonneg : 0 ≤ ε * (n : ℝ) := by positivity
      nlinarith [sq_abs (X n ω - Y n ω)]
    have h_markov : (ε * (n : ℝ)) ^ 2 * (P n).real (A ∩ B n) ≤
        ∫ ω in B n, (X n ω - Y n ω) ^ 2 ∂(P n) := by
      have h_aem : AEMeasurable (fun ω ↦ (X n ω - Y n ω) ^ 2) (P n) := (hZ_int n).aemeasurable
      let Z : Ω n → ℝ := h_aem.mk (fun ω ↦ (X n ω - Y n ω) ^ 2)
      have hZ_meas : Measurable Z := h_aem.measurable_mk
      have hZ_ae : (fun ω ↦ (X n ω - Y n ω) ^ 2) =ᵐ[P n] Z := h_aem.ae_eq_mk
      let S' : Set (Ω n) := {ω | (ε * (n : ℝ)) ^ 2 ≤ Z ω} ∩ B n
      have hS'_meas : MeasurableSet S' :=
        (measurableSet_le measurable_const hZ_meas).inter (hB_m n)
      have hS_eq : (P n).real S = (P n).real S' := by
        dsimp [Measure.real, S, S']; congr 1
        refine measure_congr ?_; filter_upwards [hZ_ae] with ω hω; simp [hω]
      have h_le1 : (P n).real (A ∩ B n) ≤ (P n).real S' :=
        hS_eq ▸ measureReal_mono h_AB_sub_S
      have h_ind_le : ∀ᵐ ω ∂((P n).restrict (B n)),
          S'.indicator (fun _ ↦ (ε * (n : ℝ)) ^ 2) ω ≤ (X n ω - Y n ω) ^ 2 := by
        refine ae_restrict_of_ae ?_
        filter_upwards [hZ_ae] with ω hω
        by_cases hωS : ω ∈ S'
        · rw [Set.indicator_of_mem hωS, hω]; exact hωS.1
        · rw [Set.indicator_of_notMem hωS]; exact sq_nonneg _
      have h_int_ind : ∫ ω in B n, S'.indicator (fun _ ↦ (ε * (n : ℝ)) ^ 2) ω ∂(P n) =
          (ε * (n : ℝ)) ^ 2 * (P n).real S' := by
        rw [setIntegral_indicator hS'_meas, setIntegral_const, smul_eq_mul, mul_comm,
          Set.inter_eq_right.mpr Set.inter_subset_right]
      calc
        (ε * (n : ℝ)) ^ 2 * (P n).real (A ∩ B n)
          ≤ (ε * (n : ℝ)) ^ 2 * (P n).real S' := by gcongr
        _ = ∫ ω in B n, S'.indicator (fun _ ↦ (ε * (n : ℝ)) ^ 2) ω ∂(P n) := h_int_ind.symm
        _ ≤ ∫ ω in B n, (X n ω - Y n ω) ^ 2 ∂(P n) :=
          integral_mono_ae ((integrable_const _).indicator hS'_meas).integrableOn
            (hZ_int n).integrableOn h_ind_le
    have h_comb : (ε * (n : ℝ)) ^ 2 * (P n).real (A ∩ B n) ≤ (|c| + 1) * (n : ℝ) :=
      h_markov.trans (h_int_le n)
    have h_pos : 0 < (ε * (n : ℝ)) ^ 2 := by positivity
    rw [← le_div_iff₀' h_pos] at h_comb
    exact h_comb.trans_eq (by field_simp)
  linarith

/-- Conditional-variance criterion for convergence in probability: if the conditional variance
given a sub-sigma-field `F n` is bounded a.e. by the conditional expectation and
`(1 / n) * E[X n | F n]` converges in probability to `c`, then `(1 / n) * X n` converges in
probability to `c`. -/
theorem lem_CC {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, MeasurableSpace (Ω n)} (hF : ∀ n, F n ≤ mΩ n)
    (X : ∀ n, Ω n → ℝ) {c : ℝ} (hX : ∀ n, MemLp (X n) 2 (P n))
    (hvar : ∀ n,
      (P n)[(fun ω ↦ (X n ω - ((P n)[X n | F n]) ω) ^ 2) | F n] ≤ᵐ[P n] (P n)[X n | F n])
    (hmean : @TendstoInProb Ω mΩ P (fun n ω ↦ (1 / (n : ℝ)) * ((P n)[X n | F n]) ω) c) :
    @TendstoInProb Ω mΩ P (fun n ω ↦ (1 / (n : ℝ)) * X n ω) c := by
  let Y : ∀ n, Ω n → ℝ := fun n ↦ (P n)[X n | F n]
  let B : ∀ n, Set (Ω n) := fun n ↦ {ω | Y n ω ≤ (|c| + 1) * (n : ℝ)}
  have hB_F : ∀ n, MeasurableSet[F n] (B n) := fun n ↦
    measurableSet_le (stronglyMeasurable_condExp (m := F n)).measurable measurable_const
  have hB_m : ∀ n, @MeasurableSet (Ω n) (mΩ n) (B n) := fun n ↦ hF n _ (hB_F n)
  have hZ_int : ∀ n, Integrable (fun ω ↦ (X n ω - Y n ω) ^ 2) (P n) := fun n ↦
    ((hX n).sub ((hX n).condExp one_le_two)).integrable_sq
  refine @tendstoInProb_of_sub_sq_setIntegral_le Ω mΩ P _ X Y c hB_m hZ_int (fun n ↦ ?_) hmean
  have : SigmaFinite ((P n).trim (hF n)) := isFiniteMeasure_trim (hF n) |>.toSigmaFinite
  rw [← setIntegral_condExp (hF n) (hZ_int n) (hB_F n)]
  have h_var_int : ∫ ω in B n, ((P n)[(fun ω ↦ (X n ω - Y n ω) ^ 2) | F n]) ω ∂(P n) ≤
      ∫ ω in B n, Y n ω ∂(P n) :=
    integral_mono_ae integrable_condExp.integrableOn integrable_condExp.integrableOn
      (ae_restrict_of_ae (hvar n))
  refine h_var_int.trans ?_
  have h_le_const : ∫ ω in B n, Y n ω ∂(P n) ≤ ∫ _ω in B n, (|c| + 1) * (n : ℝ) ∂(P n) :=
    setIntegral_mono_on integrable_condExp.integrableOn
      (integrableOn_const (measure_ne_top _ _)) (hB_m n) fun ω hω ↦ hω
  rw [setIntegral_const, smul_eq_mul] at h_le_const
  have h_prob_le : (P n).real (B n) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h_nonneg : 0 ≤ (|c| + 1) * (n : ℝ) := by positivity
  nlinarith

/-- Fiberwise conditional expectation of `X` given a history map `hist : Ω → α` on a finite
probability space, evaluated at `ω` by conditioning `P` on the fiber `hist ⁻¹' {hist ω}`. -/
noncomputable def condMean {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (hist : Ω → α)
    (X : Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ ω', X ω' ∂(ProbabilityTheory.cond P (hist ⁻¹' {hist ω}))

/-- Fiberwise conditional variance of `X` given a history map `hist : Ω → α` on a finite
probability space, evaluated at `ω` by taking the variance under `P` conditioned on
`hist ⁻¹' {hist ω}`. -/
noncomputable def condVar {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (hist : Ω → α)
    (X : Ω → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.variance X (ProbabilityTheory.cond P (hist ⁻¹' {hist ω}))

/-- Law of total expectation for `condMean` on an indicator of a `hist`-measurable set `hist ⁻¹' S`
over a finite space. -/
theorem integral_indicator_condMean {Ω α : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (hist : Ω → α)
    (S : Set α) (X : Ω → ℝ) :
    ∫ ω, (hist ⁻¹' S).indicator (condMean P hist X) ω ∂P =
      ∫ ω, (hist ⁻¹' S).indicator X ω ∂P := by
  classical
  cases nonempty_fintype Ω
  rw [integral_fintype (Integrable.of_finite), integral_fintype (Integrable.of_finite)]
  simp_rw [smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := hist) (t := Finset.univ.image hist)
    (fun x _ ↦ Finset.mem_image_of_mem hist (Finset.mem_univ x))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := hist) (t := Finset.univ.image hist)
    (fun x _ ↦ Finset.mem_image_of_mem hist (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ S
  · have h_lhs : ∑ ω ∈ Finset.univ.filter (fun ω ↦ hist ω = y),
        P.real {ω} * (hist ⁻¹' S).indicator (condMean P hist X) ω =
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ hist ω = y), P.real {ω} * condMean P hist X ω :=
      Finset.sum_congr rfl fun ω hω ↦ by
        rw [Set.indicator_of_mem (by simp [(Finset.mem_filter.mp hω).2, hy])]
    have h_rhs : ∑ ω ∈ Finset.univ.filter (fun ω ↦ hist ω = y),
        P.real {ω} * (hist ⁻¹' S).indicator X ω =
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ hist ω = y), P.real {ω} * X ω :=
      Finset.sum_congr rfl fun ω hω ↦ by
        rw [Set.indicator_of_mem (by simp [(Finset.mem_filter.mp hω).2, hy])]
    rw [h_lhs, h_rhs]
    let F : Finset Ω := Finset.univ.filter (fun ω ↦ hist ω = y)
    have h_const : ∀ ω ∈ F, condMean P hist X ω =
        ∫ ω', X ω' ∂(ProbabilityTheory.cond P (hist ⁻¹' {y})) := fun ω hω ↦ by
      dsimp [condMean]; rw [(Finset.mem_filter.mp hω).2]
    have h_sum_const : ∑ ω ∈ F, P.real {ω} * condMean P hist X ω =
        (∑ ω ∈ F, P.real {ω}) * ∫ ω', X ω' ∂(ProbabilityTheory.cond P (hist ⁻¹' {y})) := by
      trans ∑ ω ∈ F, P.real {ω} * ∫ ω', X ω' ∂(ProbabilityTheory.cond P (hist ⁻¹' {y}))
      · exact Finset.sum_congr rfl fun ω hω ↦ by rw [h_const ω hω]
      · rw [← Finset.sum_mul]
    rw [h_sum_const]
    have h_meas_F : ∑ ω ∈ F, P.real {ω} = P.real (hist ⁻¹' {y}) := by
      have h_ind : ∫ ω, (hist ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
          P.real (hist ⁻¹' {y}) := by
        rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul,
          mul_one]
      rw [← h_ind, integral_fintype (Integrable.of_finite)]
      simp_rw [smul_eq_mul]
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      · refine Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [Set.indicator_of_mem (by simp [(Finset.mem_filter.mp hω).2]), mul_one]
      · intro ω _ hω
        have hy_ne : hist ω ≠ y := by simpa [F] using hω
        rw [Set.indicator_of_notMem (by simp [hy_ne]), mul_zero]
    rw [h_meas_F]
    dsimp [ProbabilityTheory.cond]
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← Measure.real,
      integral_fintype (Integrable.of_finite)]
    simp_rw [smul_eq_mul, measureReal_restrict_apply (MeasurableSet.singleton _)]
    have h_restrict_sum : ∑ x : Ω, P.real ({x} ∩ hist ⁻¹' {y}) * X x =
        ∑ ω ∈ F, P.real {ω} * X ω := by
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      · refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hy_eq : hist ω = y := (Finset.mem_filter.mp hω).2
        have h_inter : ({ω} : Set Ω) ∩ hist ⁻¹' {y} = {ω} := by ext z; simp +contextual [hy_eq]
        rw [h_inter]
      · intro ω _ hω
        have hy_ne : hist ω ≠ y := by simpa [F] using hω
        have h_inter : ({ω} : Set Ω) ∩ hist ⁻¹' {y} = ∅ := by ext z; simp +contextual [hy_ne]
        simp [h_inter]
    rw [h_restrict_sum]
    by_cases h0 : P.real (hist ⁻¹' {y}) = 0
    · rw [h0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have h_sub : ({ω} : Set Ω) ⊆ hist ⁻¹' {y} := fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact (Finset.mem_filter.mp hω).2
      have h_eq0 : P.real {ω} = 0 :=
        le_antisymm ((measureReal_mono h_sub).trans h0.le) measureReal_nonneg
      rw [h_eq0, zero_mul]
    · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  · have h_lhs : ∑ ω ∈ Finset.univ.filter (fun ω ↦ hist ω = y),
        P.real {ω} * (hist ⁻¹' S).indicator (condMean P hist X) ω = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by
        rw [Set.indicator_of_notMem (by simp [(Finset.mem_filter.mp hω).2, hy]), mul_zero]
    have h_rhs : ∑ ω ∈ Finset.univ.filter (fun ω ↦ hist ω = y),
        P.real {ω} * (hist ⁻¹' S).indicator X ω = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by
        rw [Set.indicator_of_notMem (by simp [(Finset.mem_filter.mp hω).2, hy]), mul_zero]
    rw [h_lhs, h_rhs]

/-- Law of total expectation (`E[E[X | hist]] = E[X]`) for `condMean` on a finite space. -/
theorem integral_condMean {Ω α : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (hist : Ω → α)
    (X : Ω → ℝ) :
    ∫ ω, condMean P hist X ω ∂P = ∫ ω, X ω ∂P := by
  simpa using integral_indicator_condMean P hist Set.univ X

private lemma condVar_eq_condMean_sq {Ω α : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) (hist : Ω → α) (X : Ω → ℝ) (ω : Ω) :
    condVar P hist X ω =
      condMean P hist (fun ω' ↦ (X ω' - condMean P hist X ω') ^ 2) ω := by
  dsimp [condVar]
  rw [ProbabilityTheory.variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  dsimp [condMean]
  refine integral_congr_ae ?_
  filter_upwards [ae_cond_mem (@MeasurableSet.of_discrete Ω _ _ _)] with ω' hω'
  have h_eq : hist ω' = hist ω := hω'
  rw [h_eq]

/-- Fiberwise conditional-variance criterion for convergence in probability on finite probability
spaces: if `condVar (P n) (hist n) (X n) ≤ condMean (P n) (hist n) (X n)` and
`(1 / n) * condMean (P n) (hist n) (X n)` converges in probability to `c`, then
`(1 / n) * X n` converges in probability to `c`. -/
theorem lem_CC_of_fiber {Ω α : ℕ → Type*} [∀ n, Finite (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, DiscreteMeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (hist : ∀ n, Ω n → α n) (X : ∀ n, Ω n → ℝ) {c : ℝ}
    (hvar : ∀ n ω, condVar (P n) (hist n) (X n) ω ≤ condMean (P n) (hist n) (X n) ω)
    (hmean : TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * condMean (P n) (hist n) (X n) ω) c) :
    TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * X n ω) c := by
  classical
  let Y : ∀ n, Ω n → ℝ := fun n ↦ condMean (P n) (hist n) (X n)
  let S : ∀ n, Set (α n) := fun n ↦
    {y | ∫ ω', X n ω' ∂(ProbabilityTheory.cond (P n) (hist n ⁻¹' {y})) ≤ (|c| + 1) * (n : ℝ)}
  let B : ∀ n, Set (Ω n) := fun n ↦ hist n ⁻¹' S n
  refine tendstoInProb_of_sub_sq_setIntegral_le P X Y
    (fun n ↦ @MeasurableSet.of_discrete (Ω n) _ _ _) (fun _ ↦ Integrable.of_finite) (fun n ↦ ?_)
    hmean
  change ∫ ω in B n, (X n ω - Y n ω) ^ 2 ∂(P n) ≤ (|c| + 1) * (n : ℝ)
  rw [← integral_indicator (@MeasurableSet.of_discrete (Ω n) _ _ _),
    ← integral_indicator_condMean (P n) (hist n) (S n)]
  have h_le : ∫ ω, (B n).indicator (condMean (P n) (hist n) (fun ω' ↦ (X n ω' - Y n ω') ^ 2)) ω
      ∂(P n) ≤ ∫ _ω, (|c| + 1) * (n : ℝ) ∂(P n) := by
    refine integral_mono (μ := P n) (Integrable.of_finite) (Integrable.of_finite) fun ω ↦ ?_
    by_cases hω : ω ∈ B n
    · rw [Set.indicator_of_mem hω, ← condVar_eq_condMean_sq]
      exact (hvar n ω).trans hω
    · rw [Set.indicator_of_notMem hω]; positivity
  rwa [integral_const, probReal_univ, one_smul] at h_le

end Papers.arxiv_2205_15418
