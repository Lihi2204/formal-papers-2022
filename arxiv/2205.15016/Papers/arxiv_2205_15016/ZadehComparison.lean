module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15016.Foundations
public import Papers.arxiv_2205_15016.DiscretePFL
public import Papers.arxiv_2205_15016.MeasurePFL
public import Papers.arxiv_2205_15016.ContinuousPFL
import TauCeti.Probability.Density
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison with Zadeh's PFL and Concrete Continuous Realizations (Sections 10–11)

This module continues `Papers.«arxiv-2205.15016».ContinuousPFL` and formalizes Section 11 of Amir
Saki and Usef Faghihi, *"A Fundamental Probabilistic Fuzzy Logic Framework Suitable for Causal
Reasoning"* (`arXiv:2205.15016v1`), together with concrete continuous probability-space
realizations for Section 10 and Section 11:

1. **Relationship Between Zadeh's PFL and Our Theory (Section 11)**:
   Zadeh's probability `zadehProb` and mean `zadehMean` of a fuzzy attribute, and exact identities
   relating them to $\mathbb{P}(\Omega \text{ is } A)$ and
   $\mathbb{E}(\xi_{X,A}) / \mathbb{P}(\Omega \text{ is } A)$ at base point $x_A = 0$ in the Simple
   Fuzzy Model (both measure-theoretic and discrete).
2. **Concrete Continuous Realizations (Sections 10–11)**:
   The continuous `Uniform(0, 10)` measure `uniform10Measure`, the benchmark realization
   `exists_continuous_experiment_star_witness` with `attrHigh10`, and the two-attribute
   Markov-kernel realization `exists_two_attribute_cond_xi_witness` on
   `uniform10Measure ⊗ₘ Kernel.const ℝ uniform10Measure` simultaneously instantiating Corollaries
   10.4 and 10.5 on non-trivially correlated continuous selection families.

## Main declarations

* `Papers.«arxiv-2205.15016».zadehProb`, `Papers.«arxiv-2205.15016».zadehMean`,
  `Papers.«arxiv-2205.15016».zadehProb_eq_contExpMeasure_real_omegaIsA`,
  `Papers.«arxiv-2205.15016».zadehProb_eq_probReal_omegaIsA`,
  `Papers.«arxiv-2205.15016».zadehMean_eq_integral_xiRV_div_probReal_omegaIsA`,
  `Papers.«arxiv-2205.15016».zadehMean_eq_integral_contXi_div_contExpMeasure`,
  `Papers.«arxiv-2205.15016».zadehProb_eq_probReal_omegaIsA_discrete`,
  `Papers.«arxiv-2205.15016».zadehMean_eq_integral_xiRV_div_discrete`:
  Zadeh PFL probability and mean comparisons.
* `Papers.«arxiv-2205.15016».uniform10Measure`,
  `Papers.«arxiv-2205.15016».exists_continuous_experiment_star_witness`,
  `Papers.«arxiv-2205.15016».exists_two_attribute_cond_xi_witness`:
  Concrete continuous probability-space realizations.

## Source correspondence

From `arXiv:2205.15016`
(`A_FUNDAMENTAL_PROBABILISTIC_FUZZY_LOGIC_FRAMEWORK_SUITABLE_FOR_CAUSAL_REASONING.tex`,
`arXiv:2205.15016v1`, lines 1263–1280 and 1313–1322):

* Section 11 `\label{Relationship Between Zadeh's PFL and our Theory}` (lines 1313–1321):
  `zadehProb`, `zadehMean`, `zadehProb_eq_*`, `zadehMean_eq_*`.
* Concrete realizations of Section 10 (`\label{theoremcont}`, `\label{cond}`, Corollaries
  10.4–10.5) and Section 11: `uniform10Measure`, `exists_continuous_experiment_star_witness`,
  `exists_two_attribute_cond_xi_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_15016

section Helpers

private lemma integral_indicator_fun_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ : α ↦ (1 : ℝ)) x ∂μ = μ.real s := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma integrable_mul_of_bdd_zero_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p g : α → ℝ} (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∀ x, p x ≤ 1)
    (hg : Integrable g μ) : Integrable (fun x ↦ p x * g x) μ := by
  refine hg.mono (hp.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_; filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₀ x)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hp₁ x)

private lemma setIntegral_withDensity_ofReal {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {E : Set ℝ} (hE : MeasurableSet E) :
    ∫ x in E, g x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) = ∫ x in E, f x * g x ∂μ := by
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g hE]
  exact setIntegral_congr_ae hE (ae_of_all _ fun x _ ↦ by
    rw [ENNReal.toReal_ofReal (hf₀ x), smul_eq_mul])

private lemma integrable_pA_of_bdd {μX : Measure ℝ} [IsFiniteMeasure μX]
    {pA : ℝ → ℝ} (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) :
    Integrable pA μX :=
  Integrable.of_bound hpA.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hpA₀ x)]; exact hpA₁ x)

end Helpers

/-! ### Relationship Between Zadeh's PFL and Our Theory -/

section ZadehComparison

/-- Zadeh's probability of a fuzzy attribute `A : FuzzyAttribute ℝ` with respect to `μX`. -/
def zadehProb (μX : Measure ℝ) (A : FuzzyAttribute ℝ) : ℝ := ∫ x, (A x : ℝ) ∂μX
/-- Definitional unfolding of `zadehProb`. -/
lemma zadehProb_def (μX : Measure ℝ) (A : FuzzyAttribute ℝ) : zadehProb μX A = ∫ x, (A x : ℝ) ∂μX :=
  rfl
/-- `zadehProb μX A` is nonnegative. -/
lemma zadehProb_nonneg (μX : Measure ℝ) (A : FuzzyAttribute ℝ) : 0 ≤ zadehProb μX A :=
  integral_nonneg fun x ↦ unitInterval.nonneg (A x)

/-- For a probability measure `μX` and measurable `A`, `zadehProb μX A ≤ 1`. -/
lemma zadehProb_le_one (μX : Measure ℝ) [IsProbabilityMeasure μX] (A : FuzzyAttribute ℝ)
    (hA : Measurable (fun x ↦ (A x : ℝ))) : zadehProb μX A ≤ 1 := by
  calc zadehProb μX A ≤ ∫ _, (1 : ℝ) ∂μX :=
        integral_mono (integrable_pA_of_bdd hA (fun x ↦ unitInterval.nonneg (A x))
          (fun x ↦ unitInterval.le_one (A x))) (integrable_const 1)
          fun x ↦ unitInterval.le_one (A x)
    _ = 1 := by simp

/-- Zadeh's mean of a fuzzy attribute `A : FuzzyAttribute ℝ` with respect to `μX`. -/
def zadehMean (μX : Measure ℝ) (A : FuzzyAttribute ℝ) : ℝ :=
  (zadehProb μX A)⁻¹ * ∫ x, x * (A x : ℝ) ∂μX
/-- Definitional unfolding of `zadehMean`. -/
lemma zadehMean_def (μX : Measure ℝ) (A : FuzzyAttribute ℝ) :
    zadehMean μX A = (zadehProb μX A)⁻¹ * ∫ x, x * (A x : ℝ) ∂μX := rfl

/-- Canonical Simple Fuzzy Model comparison for `zadehProb`. -/
theorem zadehProb_eq_contExpMeasure_real_omegaIsA (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (A : FuzzyAttribute ℝ) (hA : Measurable (fun x ↦ (A x : ℝ))) {xA : ℝ}
    (hbase : (A xA : ℝ) = 0) :
    zadehProb μX A = (contExpMeasure μX (fun x ↦ (A x : ℝ))).real (omegaIsA contX (contE xA)) := by
  rw [zadehProb_def, contExpMeasure_real_omegaIsA μX hA (fun x ↦ unitInterval.nonneg (A x))
    (fun x ↦ unitInterval.le_one (A x)) hbase]

/-- General Simple Fuzzy Model comparison for `zadehProb`. -/
theorem zadehProb_eq_probReal_omegaIsA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (A : FuzzyAttribute ℝ)
    (hA : Measurable (fun x ↦ (A x : ℝ))) {xA : ℝ} (hbase : (A xA : ℝ) = 0)
    {E_sel : ℝ → Set Ω} (hE_base : P (E_sel xA) = 0)
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (xiRV X xA E_sel ⁻¹' E) =
        ∫ x, experimentFiberProb (fun y ↦ (A y : ℝ)) xA E x ∂(Measure.map X P)) :
    zadehProb (Measure.map X P) A = P.real (omegaIsA X E_sel) := by
  rw [zadehProb_def, probReal_omegaIsA_eq_integral hA (fun x ↦ unitInterval.nonneg (A x))
    (fun x ↦ unitInterval.le_one (A x)) hbase hE_base hξ_law]

/-- When `xA = 0` (`A 0 = 0`, `P (E_sel 0) = 0`), Zadeh's mean equals
`(∫ ω, xiRV X 0 E_sel ω ∂P) / P.real (omegaIsA X E_sel)`. -/
theorem zadehMean_eq_integral_xiRV_div_probReal_omegaIsA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (A : FuzzyAttribute ℝ)
    (hA : Measurable (fun x ↦ (A x : ℝ))) (hbase : (A 0 : ℝ) = 0) {E_sel : ℝ → Set Ω}
    (hE_base : P (E_sel 0) = 0) (hξ : Measurable (xiRV X 0 E_sel))
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (xiRV X 0 E_sel ⁻¹' E) =
        ∫ x, experimentFiberProb (fun y ↦ (A y : ℝ)) 0 E x ∂(Measure.map X P))
    (hX_int : Integrable (fun x : ℝ ↦ x) (Measure.map X P)) :
    zadehMean (Measure.map X P) A = (∫ ω, xiRV X 0 E_sel ω ∂P) / P.real (omegaIsA X E_sel) := by
  have hint := integral_xi_eq_add_integral (P := P) (X := X) (xA := 0)
    hA (fun x ↦ unitInterval.nonneg (A x)) (fun x ↦ unitInterval.le_one (A x)) hξ hξ_law hX_int
  simp only [zero_add, sub_zero] at hint
  rw [zadehMean_def, hint, ← zadehProb_eq_probReal_omegaIsA A hA hbase hE_base hξ_law,
    div_eq_inv_mul]

/-- Canonical `contExpMeasure` version of the Zadeh mean comparison at `xA = 0`. -/
theorem zadehMean_eq_integral_contXi_div_contExpMeasure (μX : Measure ℝ)
    [IsProbabilityMeasure μX] (A : FuzzyAttribute ℝ) (hA : Measurable (fun x ↦ (A x : ℝ)))
    (hbase : (A 0 : ℝ) = 0) (hX_int : Integrable (fun x : ℝ ↦ x) μX) :
    zadehMean μX A =
      (∫ ω, contXi 0 ω ∂(contExpMeasure μX (fun x ↦ (A x : ℝ)))) /
        (contExpMeasure μX (fun x ↦ (A x : ℝ))).real (omegaIsA contX (contE 0)) := by
  have hint := integral_contXi_contExpMeasure μX hA (fun x ↦ unitInterval.nonneg (A x))
    (fun x ↦ unitInterval.le_one (A x)) 0 hX_int
  simp only [zero_add, sub_zero] at hint
  rw [zadehMean_def, hint, ← zadehProb_eq_contExpMeasure_real_omegaIsA μX A hA hbase,
    div_eq_inv_mul]

section ZadehDiscreteLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {S : Finset ℝ} (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S)
include hX hX_mem

private lemma integral_comp_discrete_eq_sum (g : ℝ → ℝ) :
    ∫ x, g x ∂(Measure.map X P) = ∑ x ∈ S, g x * P.real (X ⁻¹' {x}) := by
  have hint_mem : Integrable g (Measure.map X P) := by
    rw [map_eq_sum_dirac_of_mem_finset P hX hX_mem]
    exact integrable_finsetSum_measure.mpr fun x _ ↦
      (integrable_dirac (eNorm_lt_top (x := g x))).smul_measure ENNReal.ofReal_ne_top
  rw [integral_map hX.aemeasurable hint_mem.aestronglyMeasurable]
  have hfun : (fun ω ↦ g (X ω)) =
      fun ω ↦ ∑ x ∈ S, g x * (X ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro x _ hne; have hnot : ω ∉ X ⁻¹' {x} := fun h ↦ hne h.symm; simp [hnot]
    · intro hnot; exact absurd (hX_mem ω) hnot
  conv_lhs => rw [hfun]
  rw [integral_finsetSum S fun x _ ↦
    ((integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton x))).const_mul _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_const_mul, integral_indicator (hX (measurableSet_singleton x)),
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

/-- Discrete-case comparison of `zadehProb` with `prob_omegaIsA_eq_sum`. -/
theorem zadehProb_eq_probReal_omegaIsA_discrete (A : FuzzyAttribute ℝ) {E : ℝ → Set Ω}
    (hE : ∀ x, MeasurableSet (E x))
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x}))
    (hsimple : ∀ x ∈ S, P.real (E x) = (A x : ℝ)) :
    zadehProb (Measure.map X P) A = P.real (omegaIsA X E) := by
  rw [zadehProb_def, integral_comp_discrete_eq_sum hX hX_mem (fun x ↦ (A x : ℝ)),
    prob_omegaIsA_eq_sum hX hX_mem hE hind]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [hsimple x hx]

/-- Discrete-case comparison of `zadehMean` with `integral_xiRV` at `xA = 0`. -/
theorem zadehMean_eq_integral_xiRV_div_discrete (A : FuzzyAttribute ℝ) {E : ℝ → Set Ω}
    (hE : ∀ x, MeasurableSet (E x))
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x}))
    (hsimple : ∀ x ∈ S, P.real (E x) = (A x : ℝ)) :
    zadehMean (Measure.map X P) A = (∫ ω, xiRV X 0 E ω ∂P) / P.real (omegaIsA X E) := by
  have hxi := integral_xiRV (P := P) hX hX_mem 0 hE hind; simp only [zero_add, sub_zero] at hxi
  have hnum : ∫ x, x * (A x : ℝ) ∂(Measure.map X P) = ∫ ω, xiRV X 0 E ω ∂P := by
    rw [integral_comp_discrete_eq_sum hX hX_mem (fun x ↦ x * (A x : ℝ)), hxi]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hsimple x hx, mul_assoc]
  rw [zadehMean_def, hnum, ← zadehProb_eq_probReal_omegaIsA_discrete hX hX_mem A hE hind hsimple,
    div_eq_inv_mul]

end ZadehDiscreteLaws

end ZadehComparison

/-! ### Concrete Continuous Non-Vacuity & Benchmark Instantiations -/

section ConcreteWitness

/-- Continuous `Uniform(0, 10)` probability measure on `ℝ` with density `(1/10) • 𝟙_{[0, 10]}`. -/
noncomputable def uniform10Measure : Measure ℝ :=
  volume.withDensity
    (fun x ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 / 10 : ℝ)) x))
/-- Definitional unfolding of `uniform10Measure`. -/
lemma uniform10Measure_def : uniform10Measure =
    volume.withDensity
      (fun x ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 / 10 : ℝ)) x)) := rfl

/-- `uniform10Measure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniform10Measure : IsProbabilityMeasure uniform10Measure where
  measure_univ := by
    have hint : Integrable ((Set.Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 / 10 : ℝ))) volume :=
      (continuousOn_const (c := (1 / 10 : ℝ))).integrableOn_Icc.integrable_indicator
        measurableSet_Icc
    rw [uniform10Measure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x),
      integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; norm_num

private lemma uniform10_attrHigh10_prod (x : ℝ) :
    (Set.Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 / 10 : ℝ)) x • (attrHigh10 x : ℝ) =
      (Set.Icc (5 : ℝ) 10).indicator (fun t : ℝ ↦ (t - 5) / 50) x := by
  by_cases h010 : x ∈ Set.Icc (0 : ℝ) 10
  · by_cases h5 : x ≤ 5
    · by_cases hxeq : x = 5
      · subst hxeq; rw [Set.indicator_of_mem h010,
          Set.indicator_of_mem (⟨le_rfl, by norm_num⟩ : (5 : ℝ) ∈ Set.Icc 5 10),
          coe_attrHigh10_of_le_five le_rfl]; norm_num
      · rw [Set.indicator_of_mem h010, Set.indicator_of_notMem (s := Set.Icc (5 : ℝ) 10)
          (fun h ↦ hxeq (le_antisymm h5 h.1)), coe_attrHigh10_of_le_five h5]; simp
    · have h510 : x ∈ Set.Icc (5 : ℝ) 10 := ⟨le_of_not_ge h5, h010.2⟩
      rw [Set.indicator_of_mem h010, Set.indicator_of_mem h510, coe_attrHigh10_of_mem_Icc h510,
        smul_eq_mul]; ring
  · rw [Set.indicator_of_notMem h010, Set.indicator_of_notMem (s := Set.Icc (5 : ℝ) 10)
      (fun h ↦ h010 ⟨by linarith [h.1], h.2⟩), zero_smul]

private lemma integral_indicator_Icc_5_10 {F g : ℝ → ℝ}
    (hprim : ∀ x ∈ Set.uIcc (5 : ℝ) 10, HasDerivAt F (g x) x)
    (hg : ContinuousOn g (Set.uIcc 5 10)) :
    ∫ x, (Set.Icc (5 : ℝ) 10).indicator g x = F 10 - F 5 := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hg.intervalIntegrable

private lemma hasDerivAt_sub_sq_div (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - 5) * (t - 5) / 100) ((x - 5) / 50) x := by
  have hd1 := (hasDerivAt_id' x).sub (hasDerivAt_const x (5 : ℝ))
  have hd2 := (hd1.mul hd1).div_const (100 : ℝ)
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hd2
  convert hd2 using 1
  ring

private lemma hasDerivAt_cubic_sub_sq_div (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (t * t) / 150 - t * t / 20) (x * (x - 5) / 50) x := by
  have hi := hasDerivAt_id' x; have hsq := hi.mul hi
  have hd := ((hi.mul hsq).div_const (150 : ℝ)).sub (hsq.div_const (20 : ℝ))
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hd
  convert hd using 1
  ring

/-- Non-vacuity and benchmark witness instantiating `contExpMeasure`, `contXi`, `zadehProb`,
`zadehMean`, and `hasDerivAt_cdf_map_xi_of_ne_base` on `Uniform(0, 10)` with `attrHigh10` at
base point `xA = 0`. -/
theorem exists_continuous_experiment_star_witness :
    let pA : ℝ → ℝ := fun x ↦ (attrHigh10 x : ℝ)
    let P := contExpMeasure uniform10Measure pA
    IsProbabilityMeasure P ∧ zadehProb uniform10Measure attrHigh10 = 1 / 4 ∧
      P.real (omegaIsA contX (contE 0)) = 1 / 4 ∧ ∫ ω, contXi 0 ω ∂P = 25 / 12 ∧
      zadehMean uniform10Measure attrHigh10 = 25 / 3 ∧
      HasDerivAt (cdf (Measure.map (contXi 0) P)) (1 / 25) 7 := by
  let fX : ℝ → ℝ := (Set.Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 / 10 : ℝ))
  let pA : ℝ → ℝ := fun x ↦ (attrHigh10 x : ℝ); let P := contExpMeasure uniform10Measure pA
  have hfX : Measurable fX := measurable_const.indicator measurableSet_Icc
  have hfX₀ : ∀ x, 0 ≤ fX x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hpA : Measurable pA := (continuous_subtype_val.comp continuous_attrHigh10).measurable
  have hpA₀ : ∀ x, 0 ≤ pA x := fun x ↦ unitInterval.nonneg (attrHigh10 x)
  have hpA₁ : ∀ x, pA x ≤ 1 := fun x ↦ unitInterval.le_one (attrHigh10 x)
  have hbase : pA 0 = 0 := coe_attrHigh10_of_le_five (by norm_num)
  have hP_prob := isProbabilityMeasure_contExpMeasure uniform10Measure hpA hpA₀ hpA₁
  have hX_int : Integrable (fun x : ℝ ↦ x) uniform10Measure := by
    rw [uniform10Measure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hfX.aemeasurable (ae_of_all _ hfX₀), (by ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 10 <;>
        simp [fX, hx, div_eq_inv_mul] :
        (fun x : ℝ ↦ fX x • x) = (Set.Icc (0 : ℝ) 10).indicator (fun x : ℝ ↦ x / 10))]
    exact (continuousOn_id.div_const 10).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hz_prob : zadehProb uniform10Measure attrHigh10 = 1 / 4 := by
    rw [zadehProb_def, uniform10Measure_def,
      TauCeti.Probability.integral_withDensity_ofReal hfX.aemeasurable (ae_of_all _ hfX₀)]
    dsimp only [fX]; simp_rw [uniform10_attrHigh10_prod]
    rw [integral_indicator_Icc_5_10 (fun x _ ↦ hasDerivAt_sub_sq_div x)
      ((continuous_id.sub continuous_const).div_const 50).continuousOn]; norm_num
  have homega : P.real (omegaIsA contX (contE 0)) = 1 / 4 := by
    rw [← zadehProb_eq_contExpMeasure_real_omegaIsA uniform10Measure attrHigh10 hpA hbase]
    exact hz_prob
  have hint_xi : ∫ ω, contXi 0 ω ∂P = 25 / 12 := by
    rw [integral_contXi_contExpMeasure uniform10Measure hpA hpA₀ hpA₁ 0 hX_int,
      uniform10Measure_def,
      TauCeti.Probability.integral_withDensity_ofReal hfX.aemeasurable (ae_of_all _ hfX₀)]
    have hfun : (fun x : ℝ ↦ fX x • ((x - 0) * pA x)) =
        (Set.Icc (5 : ℝ) 10).indicator (fun x : ℝ ↦ x * (x - 5) / 50) := by
      ext x; rw [(by rw [smul_eq_mul, smul_eq_mul]; ring :
        fX x • ((x - 0) * pA x) = x * (fX x • pA x))]
      dsimp only [fX, pA]; rw [uniform10_attrHigh10_prod]
      by_cases hx : x ∈ Set.Icc (5 : ℝ) 10
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [hfun, integral_indicator_Icc_5_10 (fun x _ ↦ hasDerivAt_cubic_sub_sq_div x)
      ((continuous_id.mul (continuous_id.sub continuous_const)).div_const 50).continuousOn]
    norm_num
  have hz_mean : zadehMean uniform10Measure attrHigh10 = 25 / 3 := by
    rw [zadehMean_eq_integral_contXi_div_contExpMeasure uniform10Measure attrHigh10 hpA hbase
      hX_int, hint_xi, homega]; norm_num
  have hderiv : HasDerivAt (cdf (Measure.map (contXi 0) P)) (1 / 25) 7 := by
    have hmapX : Measure.map contX P = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)) :=
      map_contX_contExpMeasure uniform10Measure hpA hpA₀ hpA₁
    have hd := hasDerivAt_cdf_map_xi_of_ne_base (P := P) (X := contX) (xA := 0) hfX hfX₀ hmapX
      hpA hpA₀ hpA₁ (measurable_contXi 0) (fun hE ↦ by
        rw [hmapX]; exact contExpMeasure_contXi_kernel_law uniform10Measure hpA hpA₀ hpA₁ 0 hE)
      (t := 7) (by norm_num) (continuous_subtype_val.comp continuous_attrHigh10).continuousAt
      ((continuousAt_const (y := (1 / 10 : ℝ))).congr (by
        filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) < 10)]
          with s hs; simp [fX, hs]))
    have hval : pA 7 * fX 7 = 1 / 25 := by
      have h7_510 : (7 : ℝ) ∈ Set.Icc 5 10 := ⟨by norm_num, by norm_num⟩
      have h7_010 : (7 : ℝ) ∈ Set.Icc 0 10 := ⟨by norm_num, by norm_num⟩
      simp only [pA, fX, coe_attrHigh10_of_mem_Icc h7_510, Set.indicator_of_mem h7_010]
      norm_num
    rwa [hval] at hd
  exact ⟨hP_prob, hz_prob, homega, hint_xi, hz_mean, hderiv⟩

private lemma uniform10Measure_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 10) :
    uniform10Measure.real (Set.Ioc a b) = max 0 (b - a) / 10 := by
  let fX : ℝ → ℝ := (Set.Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 / 10 : ℝ))
  have hfX : Measurable fX := measurable_const.indicator measurableSet_Icc
  have hfX₀ : ∀ x, 0 ≤ fX x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  by_cases hab : a ≤ b
  · rw [uniform10Measure_def, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hfX₀)
      measurableSet_Ioc hfX.aemeasurable]
    have hcongr : ∫ x in Set.Ioc a b, fX x = ∫ _ in Set.Ioc a b, (1 / 10 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        have hx' : x ∈ Set.Icc (0 : ℝ) 10 := ⟨ha.trans hx.1.le, hx.2.trans hb⟩
        exact Set.indicator_of_mem hx' _
    rw [hcongr, setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, max_eq_right (sub_nonneg.mpr hab)]
    ring
  · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hab)), measureReal_empty,
      max_eq_left (by linarith)]; norm_num

private lemma compProd_const_uniform10_real_eq_integral {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (uniform10Measure ⊗ₘ Kernel.const ℝ uniform10Measure).real S =
      ∫ u, uniform10Measure.real (Prod.mk u ⁻¹' S) ∂uniform10Measure := by
  let P₂ := uniform10Measure ⊗ₘ Kernel.const ℝ uniform10Measure
  have hP₂_eq : P₂ = uniform10Measure.prod uniform10Measure := Measure.compProd_const
  have : IsProbabilityMeasure P₂ := by rw [hP₂_eq]; infer_instance
  rw [← integral_indicator_fun_one hS]
  change ∫ ω, S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ω
    ∂(uniform10Measure ⊗ₘ Kernel.const ℝ uniform10Measure) = _
  rw [Measure.integral_compProd ((integrable_const (1 : ℝ)).indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [Kernel.const_apply]
  have hfib : (fun y : ℝ ↦ S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (u, y)) =
      (Prod.mk u ⁻¹' S).indicator (fun _ : ℝ ↦ (1 : ℝ)) := rfl
  rw [hfib, integral_indicator_fun_one (hS.preimage measurable_prodMk_left)]

private lemma measureReal_ite_mem_eq_experimentFiberProb {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Au E' : Set ℝ} (hAu : MeasurableSet Au) (p u a : ℝ) (hp : μ.real Au = p) :
    μ.real {y : ℝ | (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} =
      @ite ℝ (u ∈ E') (Classical.propDecidable _) p 0 +
        @ite ℝ (a ∈ E') (Classical.propDecidable _) (1 - p) 0 := by
  by_cases hu : u ∈ E' <;> by_cases ha : a ∈ E'
  · have hset : {y : ℝ | (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} = Set.univ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      split_ifs <;> assumption
    rw [hset, probReal_univ, ite_eq_left hu, ite_eq_left ha]; ring
  · have hset : {y : ℝ | (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} = Au := by
      ext y; simp only [Set.mem_ofPred_eq]; split_ifs with hy
      · exact ⟨fun _ ↦ hy, fun _ ↦ hu⟩
      · exact ⟨fun h ↦ absurd h ha, fun h ↦ absurd h hy⟩
    rw [hset, hp, ite_eq_left hu, ite_eq_right ha, add_zero]
  · have hset : {y : ℝ | (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} = Auᶜ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; split_ifs with hy
      · exact ⟨fun h ↦ absurd h hu, fun h ↦ absurd hy h⟩
      · exact ⟨fun _ ↦ hy, fun _ ↦ ha⟩
    rw [hset, probReal_compl_eq_one_sub hAu, hp, ite_eq_right hu, ite_eq_left ha, zero_add]
  · have hset : {y : ℝ | (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs
      · exact hu
      · exact ha
    rw [hset, measureReal_empty, ite_eq_right hu, ite_eq_right ha, add_zero]

private lemma measureReal_compl_inter_ite_mem_eq {μ : Measure ℝ} {Au Bu E' : Set ℝ}
    {p q u a : ℝ} (hc : μ.real Buᶜ = q) (hi : μ.real (Buᶜ ∩ Au) = p * q)
    (hd : μ.real (Buᶜ ∩ Auᶜ) = (1 - p) * q) :
    μ.real {y : ℝ | y ∈ Buᶜ ∧ (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} =
      (@ite ℝ (u ∈ E') (Classical.propDecidable _) p 0 +
        @ite ℝ (a ∈ E') (Classical.propDecidable _) (1 - p) 0) * q := by
  by_cases hu : u ∈ E' <;> by_cases ha : a ∈ E'
  · have hset : {y : ℝ | y ∈ Buᶜ ∧ (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} =
        Buᶜ := by
      ext y; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _; split_ifs <;> assumption
    rw [hset, hc, ite_eq_left hu, ite_eq_left ha]; ring
  · have hset : {y : ℝ | y ∈ Buᶜ ∧ (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} =
        Buᶜ ∩ Au := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; split_ifs with hy
      · exact ⟨fun h ↦ ⟨h.1, hy⟩, fun h ↦ ⟨h.1, hu⟩⟩
      · exact ⟨fun h ↦ absurd h.2 ha, fun h ↦ absurd h.2 hy⟩
    rw [hset, hi, ite_eq_left hu, ite_eq_right ha, add_zero]
  · have hset : {y : ℝ | y ∈ Buᶜ ∧ (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} =
        Buᶜ ∩ Auᶜ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      split_ifs with hy
      · exact ⟨fun h ↦ absurd h.2 hu, fun h ↦ absurd hy h.2⟩
      · exact ⟨fun h ↦ ⟨h.1, hy⟩, fun h ↦ ⟨h.1, ha⟩⟩
    rw [hset, hd, ite_eq_right hu, ite_eq_left ha, zero_add]
  · have hset : {y : ℝ | y ∈ Buᶜ ∧ (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u a) ∈ E'} =
        ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; split_ifs
      · exact hu
      · exact ha
    rw [hset, measureReal_empty, ite_eq_right hu, ite_eq_right ha, add_zero, zero_mul]

/-- Concrete two-attribute Markov-kernel witness on
`P₂ = uniform10Measure ⊗ₘ Kernel.const ℝ uniform10Measure` instantiating both Corollary 10.4
(`map_xi_cond_genPdf_of_indep`) and Corollary 10.5 (`map_xi_cond_xi_base_eq_withDensity`) on
genuine `xiRV` variables with continuous fuzzy selection families `E_A` (`xA = 0`) and `E_B`
(`xB = 10`) that are non-trivially correlated (`(P₂[|(E_B 8)ᶜ]).real (E_A 8) = 1 / 2 ≠
3 / 5 = P₂.real (E_A 8)`). -/
theorem exists_two_attribute_cond_xi_witness :
    let P₂ : Measure (ℝ × ℝ) := uniform10Measure ⊗ₘ Kernel.const ℝ uniform10Measure
    let fX : ℝ → ℝ := (Set.Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 / 10 : ℝ))
    let E_A : ℝ → Set (ℝ × ℝ) := fun t ↦ {ω | ω.2 ∈ Set.Ioc 0 (10 * (attrHigh10 t : ℝ))}
    let E_B : ℝ → Set (ℝ × ℝ) := fun t ↦ {ω | ω.2 ∈ Set.Ioc 0 (5 * (1 - (attrHigh10 t : ℝ)))}
    let ξA : ℝ × ℝ → ℝ := xiRV Prod.fst 0 E_A
    let ξB : ℝ × ℝ → ℝ := xiRV Prod.fst 10 E_B
    IsProbabilityMeasure P₂ ∧
      P₂.real (ξB ⁻¹' {10}) = 5 / 8 ∧
      P₂.real (E_A 8) = 3 / 5 ∧
      (P₂[|(E_B 8)ᶜ]).real (E_A 8) = 1 / 2 ∧
      Measure.map ξA (P₂[|Set.univ]) = (volume + Measure.dirac (0 : ℝ)).withDensity
        (fun t ↦ ENNReal.ofReal (genPdfXi fX (fun s ↦ (P₂[|Set.univ]).real (E_A s)) 0
          (1 - ∫ x, (P₂[|Set.univ]).real (E_A x) * fX x) t)) ∧
      Measure.map ξA (P₂[|ξB ⁻¹' {10}]) = (volume + Measure.dirac (0 : ℝ)).withDensity
        (fun t ↦ ENNReal.ofReal
          (genPdfXi (condDensityGivenNotB fX (fun u ↦ P₂.real (E_B u)))
            (fun u ↦ (P₂[|(E_B u)ᶜ]).real (E_A u)) 0
            (1 - ∫ x, (P₂[|(E_B x)ᶜ]).real (E_A x) *
              condDensityGivenNotB fX (fun u ↦ P₂.real (E_B u)) x) t)) := by
  let P₂ : Measure (ℝ × ℝ) := uniform10Measure ⊗ₘ Kernel.const ℝ uniform10Measure
  let fX : ℝ → ℝ := (Set.Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 / 10 : ℝ))
  let E_A : ℝ → Set (ℝ × ℝ) := fun t ↦ {ω | ω.2 ∈ Set.Ioc 0 (10 * (attrHigh10 t : ℝ))}
  let E_B : ℝ → Set (ℝ × ℝ) := fun t ↦ {ω | ω.2 ∈ Set.Ioc 0 (5 * (1 - (attrHigh10 t : ℝ)))}
  let ξA : ℝ × ℝ → ℝ := xiRV Prod.fst 0 E_A
  let ξB : ℝ × ℝ → ℝ := xiRV Prod.fst 10 E_B
  have hP₂_prod : P₂ = uniform10Measure.prod uniform10Measure := Measure.compProd_const
  have hP₂_prob : IsProbabilityMeasure P₂ := by rw [hP₂_prod]; infer_instance
  have hfX : Measurable fX := measurable_const.indicator measurableSet_Icc
  have hfX₀ : ∀ x, 0 ≤ fX x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hfX_int : Integrable fX volume :=
    (continuousOn_const (c := (1 / 10 : ℝ))).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hmapX : Measure.map Prod.fst P₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)) := by
    rw [hP₂_prod, Measure.map_fst_prod, measure_univ, one_smul, uniform10Measure_def]
  have hpHigh_cont : Continuous (fun t ↦ (attrHigh10 t : ℝ)) :=
    continuous_subtype_val.comp continuous_attrHigh10
  have hEA_prob : ∀ t, P₂.real (E_A t) = (attrHigh10 t : ℝ) := fun t ↦ by
    have hprod : E_A t = Set.univ ×ˢ Set.Ioc 0 (10 * (attrHigh10 t : ℝ)) := by ext ω; simp [E_A]
    have hb0 : 0 ≤ (attrHigh10 t : ℝ) := unitInterval.nonneg (attrHigh10 t)
    have hb1 : (attrHigh10 t : ℝ) ≤ 1 := unitInterval.le_one (attrHigh10 t)
    rw [hP₂_prod, hprod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, probReal_univ, one_mul,
      uniform10Measure_real_Ioc le_rfl (by linarith), sub_zero, max_eq_right (by linarith)]
    ring
  have hEB_prob : ∀ t, P₂.real (E_B t) = (1 - (attrHigh10 t : ℝ)) / 2 := fun t ↦ by
    have hprod : E_B t = Set.univ ×ˢ Set.Ioc 0 (5 * (1 - (attrHigh10 t : ℝ))) := by
      ext ω; simp [E_B]
    have hb0 : 0 ≤ (attrHigh10 t : ℝ) := unitInterval.nonneg (attrHigh10 t)
    have hb1 : (attrHigh10 t : ℝ) ≤ 1 := unitInterval.le_one (attrHigh10 t)
    rw [hP₂_prod, hprod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, probReal_univ, one_mul,
      uniform10Measure_real_Ioc le_rfl (by linarith), sub_zero, max_eq_right (by linarith)]
    ring
  have hEB_compl_prob : ∀ t, P₂.real (E_B t)ᶜ = 1 - (1 - (attrHigh10 t : ℝ)) / 2 := fun t ↦ by
    have hm : MeasurableSet (E_B t) := measurable_snd measurableSet_Ioc
    rw [probReal_compl_eq_one_sub hm, hEB_prob t]
  have hEA_notEB_prob : ∀ t, P₂.real ((E_B t)ᶜ ∩ E_A t) =
      max 0 (10 * (attrHigh10 t : ℝ) - 5 * (1 - (attrHigh10 t : ℝ))) / 10 := fun t ↦ by
    have hb1 : (attrHigh10 t : ℝ) ≤ 1 := unitInterval.le_one (attrHigh10 t)
    have hb0 : 0 ≤ (attrHigh10 t : ℝ) := unitInterval.nonneg (attrHigh10 t)
    have hset : (E_B t)ᶜ ∩ E_A t =
        Set.univ ×ˢ Set.Ioc (5 * (1 - (attrHigh10 t : ℝ))) (10 * (attrHigh10 t : ℝ)) := by
      ext ⟨u, y⟩; simp only [E_A, E_B, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioc]
      constructor
      · rintro ⟨hnot, hy0, hy1⟩
        exact ⟨lt_of_not_ge fun hle ↦ hnot ⟨hy0, hle⟩, hy1⟩
      · rintro ⟨hgt, hy1⟩
        exact ⟨fun h ↦ not_lt_of_ge h.2 hgt, lt_of_le_of_lt (by linarith) hgt, hy1⟩
    rw [hP₂_prod, hset, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, probReal_univ, one_mul,
      uniform10Measure_real_Ioc (by linarith) (by linarith)]
  have hcond_AB : ∀ t, (P₂[|(E_B t)ᶜ]).real (E_A t) =
      (max 0 (10 * (attrHigh10 t : ℝ) - 5 * (1 - (attrHigh10 t : ℝ))) / 10) /
        (1 - (1 - (attrHigh10 t : ℝ)) / 2) := fun t ↦ by
    have hm : MeasurableSet (E_B t)ᶜ := (measurable_snd measurableSet_Ioc).compl
    rw [measureReal_def, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← measureReal_def, hEA_notEB_prob t, hEB_compl_prob t, inv_mul_eq_div]
  have hpB_meas : Measurable (fun t ↦ P₂.real (E_B t)) := by
    rw [funext hEB_prob]; exact ((continuous_const.sub hpHigh_cont).div_const 2).measurable
  have hpA_meas : Measurable (fun t ↦ (P₂[|(E_B t)ᶜ]).real (E_A t)) := by
    rw [funext hcond_AB]
    refine (Continuous.div (f := fun t ↦ max 0 (10 * (attrHigh10 t : ℝ) -
        5 * (1 - (attrHigh10 t : ℝ))) / 10)
      (g := fun t ↦ 1 - (1 - (attrHigh10 t : ℝ)) / 2) ?_ ?_ ?_).measurable
    · exact ((continuous_const.max ((continuous_const.mul hpHigh_cont).sub
        (continuous_const.mul (continuous_const.sub hpHigh_cont)))).div_const 10)
    · exact continuous_const.sub ((continuous_const.sub hpHigh_cont).div_const 2)
    · intro t
      have hb0 : 0 ≤ (attrHigh10 t : ℝ) := unitInterval.nonneg (attrHigh10 t)
      linarith
  have hξA_meas : Measurable ξA := by
    have hset : MeasurableSet {ω : ℝ × ℝ | ω ∈ E_A ω.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.mul (hpHigh_cont.measurable.comp
          measurable_fst)))
    exact measurable_fst.ite hset measurable_const
  have hξB_meas : Measurable ξB := by
    have hset : MeasurableSet {ω : ℝ × ℝ | ω ∈ E_B ω.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.mul
          ((measurable_const.sub hpHigh_cont.measurable).comp measurable_fst)))
    exact measurable_fst.ite hset measurable_const
  have hunif_singleton : ∀ a : ℝ, uniform10Measure {a} = 0 := fun a ↦ by
    rw [uniform10Measure_def]
    exact withDensity_absolutelyContinuous volume _ (Real.volume_singleton (a := a))
  have hae_ne10 : ∀ᵐ u ∂uniform10Measure, u ≠ 10 := by
    rw [ae_iff]; simp only [not_ne_iff, Set.ofPred_eq_eq_singleton]; exact hunif_singleton 10
  have hjoint : ∀ {S' : Set ℝ}, MeasurableSet S' →
      P₂.real (ξB ⁻¹' {10} ∩ Prod.fst ⁻¹' S') = ∫ u in S', (1 - P₂.real (E_B u)) * fX u := by
    intro S' hS'
    have hmeas : MeasurableSet (ξB ⁻¹' {10} ∩ Prod.fst ⁻¹' S') :=
      (hξB_meas (measurableSet_singleton 10)).inter (measurable_fst hS')
    rw [compProd_const_uniform10_real_eq_integral hmeas]
    have hae : (fun u ↦ uniform10Measure.real (Prod.mk u ⁻¹' (ξB ⁻¹' {10} ∩ Prod.fst ⁻¹' S'))) =ᵐ[
        uniform10Measure] S'.indicator (fun u ↦ 1 - P₂.real (E_B u)) := by
      filter_upwards [hae_ne10] with u hu10
      by_cases huS : u ∈ S'
      · have hpre : Prod.mk u ⁻¹' (ξB ⁻¹' {10} ∩ Prod.fst ⁻¹' S') =
            (Set.Ioc 0 (5 * (1 - (attrHigh10 u : ℝ))))ᶜ := by
          ext y; simp [ξB, xiRV_apply, E_B, hu10, huS]
        have hb0 : 0 ≤ (attrHigh10 u : ℝ) := unitInterval.nonneg (attrHigh10 u)
        have hb1 : (attrHigh10 u : ℝ) ≤ 1 := unitInterval.le_one (attrHigh10 u)
        rw [hpre, Set.indicator_of_mem huS, probReal_compl_eq_one_sub measurableSet_Ioc,
          uniform10Measure_real_Ioc le_rfl (by linarith), sub_zero, max_eq_right (by linarith),
          hEB_prob u]; ring
      · have hpre : Prod.mk u ⁻¹' (ξB ⁻¹' {10} ∩ Prod.fst ⁻¹' S') = ∅ := by
          ext y; simp [huS]
        rw [hpre, measureReal_empty, Set.indicator_of_notMem huS]
    rw [integral_congr_ae hae, integral_indicator hS', uniform10Measure_def,
      setIntegral_withDensity_ofReal hfX hfX₀ hS']
    exact setIntegral_congr_ae hS' (ae_of_all _ fun u _ ↦ mul_comm _ _)
  have hint_EB : ∫ u, P₂.real (E_B u) * fX u = 3 / 8 := by
    have hfun : (fun u ↦ P₂.real (E_B u) * fX u) =
        fun u ↦ (1 / 2 : ℝ) * fX u - (1 / 2 : ℝ) * (fX u • (attrHigh10 u : ℝ)) := by
      ext u; rw [hEB_prob u, smul_eq_mul]; ring
    have hfX_one : ∫ u, fX u = 1 := by
      have h1 : (Measure.map Prod.fst P₂).real Set.univ = 1 := by
        rw [map_measureReal_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
          probReal_univ]
      rwa [hmapX, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hfX₀)
        MeasurableSet.univ hfX.aemeasurable, setIntegral_univ] at h1
    have hhigh_int : Integrable (fun u ↦ fX u • (attrHigh10 u : ℝ)) volume := by
      dsimp only [fX]; simp_rw [uniform10_attrHigh10_prod]
      exact ((continuousOn_id.sub continuousOn_const).div_const 50).integrableOn_Icc
        |>.integrable_indicator measurableSet_Icc
    have hhigh_val : ∫ u, fX u • (attrHigh10 u : ℝ) = 1 / 4 := by
      dsimp only [fX]; simp_rw [uniform10_attrHigh10_prod]
      rw [integral_indicator_Icc_5_10 (fun x _ ↦ hasDerivAt_sub_sq_div x)
        ((continuous_id.sub continuous_const).div_const 50).continuousOn]; norm_num
    rw [hfun, integral_sub (hfX_int.const_mul _) (hhigh_int.const_mul _),
      integral_const_mul, integral_const_mul, hfX_one, hhigh_val]; norm_num
  have hE_prob_val : P₂.real (ξB ⁻¹' {10}) = 5 / 8 := by
    have hu := hjoint MeasurableSet.univ
    rw [Set.preimage_univ, Set.inter_univ, setIntegral_univ] at hu
    have hfX_one : ∫ u, fX u = 1 := by
      have h1 : (Measure.map Prod.fst P₂).real Set.univ = 1 := by
        rw [map_measureReal_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
          probReal_univ]
      rwa [hmapX, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hfX₀)
        MeasurableSet.univ hfX.aemeasurable, setIntegral_univ] at h1
    have hsub : (fun u ↦ (1 - P₂.real (E_B u)) * fX u) =
        fun u ↦ fX u - P₂.real (E_B u) * fX u := by ext u; ring
    rw [hu, hsub, integral_sub hfX_int (integrable_mul_of_bdd_zero_one hpB_meas
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one) hfX_int), hfX_one, hint_EB]
    norm_num
  have hE_pos : 0 < P₂.real (ξB ⁻¹' {10}) := by rw [hE_prob_val]; norm_num
  have hEA8 : P₂.real (E_A 8) = 3 / 5 := by
    rw [hEA_prob 8, coe_attrHigh10_of_mem_Icc ⟨by norm_num, by norm_num⟩]; norm_num
  have hcond8 : (P₂[|(E_B 8)ᶜ]).real (E_A 8) = 1 / 2 := by
    rw [hcond_AB 8, coe_attrHigh10_of_mem_Icc ⟨by norm_num, by norm_num⟩]; norm_num
  -- Instantiate Corollary 10.4 on E = Set.univ:
  have hcor10_4 : Measure.map ξA (P₂[|Set.univ]) = (volume + Measure.dirac (0 : ℝ)).withDensity
      (fun t ↦ ENNReal.ofReal (genPdfXi fX (fun s ↦ (P₂[|Set.univ]).real (E_A s)) 0
        (1 - ∫ x, (P₂[|Set.univ]).real (E_A x) * fX x) t)) := by
    have hcond_univ : P₂[|Set.univ] = P₂ := @cond_univ _ _ P₂ hP₂_prob
    have hfX_cont_ae : ∀ᵐ t ∂(volume : Measure ℝ), ContinuousAt fX t := by
      have hnull : volume ({0, 10} : Set ℝ) = 0 := by
        rw [Set.insert_eq, measure_union_null Real.volume_singleton Real.volume_singleton]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      by_cases hmem : t ∈ Set.Icc (0 : ℝ) 10
      · have hlt0 : 0 < t := lt_of_le_of_ne hmem.1 (Ne.symm ht.1)
        have hlt10 : t < 10 := lt_of_le_of_ne hmem.2 ht.2
        exact (continuousAt_const (y := (1 / 10 : ℝ))).congr (by
          filter_upwards [Icc_mem_nhds hlt0 hlt10] with s hs; simp [fX, hs])
      · have hopen : IsOpen (Set.Icc (0 : ℝ) 10)ᶜ := isClosed_Icc.isOpen_compl
        exact (continuousAt_const (y := (0 : ℝ))).congr (by
          filter_upwards [hopen.mem_nhds hmem] with s hs; simp [fX, Set.notMem_of_mem_compl hs])
    let κ_sel : ℝ → ℝ → ℝ := fun t _ ↦ (attrHigh10 t : ℝ)
    have hκ_meas : Measurable (Function.uncurry κ_sel) :=
      hpHigh_cont.measurable.comp measurable_fst
    have hrcp : ∀ t ≠ (0 : ℝ), ∀ {B : Set ℝ}, MeasurableSet B →
        (P₂[|Set.univ]).real (E_A t ∩ Prod.fst ⁻¹' B) =
          ∫ x in B, κ_sel t x ∂(Measure.map Prod.fst (P₂[|Set.univ])) := by
      intro t _ B hB
      rw [hcond_univ]
      have hinter : E_A t ∩ Prod.fst ⁻¹' B = B ×ˢ Set.Ioc 0 (10 * (attrHigh10 t : ℝ)) := by
        ext ⟨u, y⟩; simp [E_A, and_comm]
      have hb0 : 0 ≤ (attrHigh10 t : ℝ) := unitInterval.nonneg (attrHigh10 t)
      have hb1 : (attrHigh10 t : ℝ) ≤ 1 := unitInterval.le_one (attrHigh10 t)
      rw [hP₂_prod, hinter, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, Measure.map_fst_prod, measure_univ, one_smul,
        uniform10Measure_real_Ioc le_rfl (by linarith), sub_zero, max_eq_right (by linarith),
        setIntegral_const, smul_eq_mul, mul_comm]; ring
    have hindep : ∀ t, IndepFun (xiElem t 0 (E_A t)) Prod.fst (P₂[|Set.univ]) := fun t ↦ by
      rw [hcond_univ, hP₂_prod]
      let g : ℝ → ℝ := fun y ↦
        @ite ℝ (y ∈ Set.Ioc 0 (10 * (attrHigh10 t : ℝ))) (Classical.propDecidable _) t 0
      have hg : Measurable g := measurable_const.ite measurableSet_Ioc measurable_const
      have hxi_eq : xiElem t 0 (E_A t) = fun ω : ℝ × ℝ ↦ g ω.2 := rfl
      rw [hxi_eq]
      exact (indepFun_prod (μ := uniform10Measure) (ν := uniform10Measure) measurable_id hg).symm
    have hξA_univ_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
        (P₂[|Set.univ]).real (ξA ⁻¹' E') =
          ∫ x, experimentFiberProb (fun t ↦ κ_sel t t) 0 E' x
            ∂(Measure.map Prod.fst (P₂[|Set.univ])) := by
      intro E' hE'
      rw [hcond_univ, compProd_const_uniform10_real_eq_integral (hξA_meas hE'),
        (by rw [hP₂_prod, Measure.map_fst_prod, measure_univ, one_smul] :
          Measure.map Prod.fst P₂ = uniform10Measure)]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hb0 : 0 ≤ (attrHigh10 u : ℝ) := unitInterval.nonneg (attrHigh10 u)
      have hb1 : (attrHigh10 u : ℝ) ≤ 1 := unitInterval.le_one (attrHigh10 u)
      have hprob_Ioc : uniform10Measure.real (Set.Ioc 0 (10 * (attrHigh10 u : ℝ))) =
          (attrHigh10 u : ℝ) := by
        rw [uniform10Measure_real_Ioc le_rfl (by linarith), sub_zero, max_eq_right (by linarith)]
        ring
      exact measureReal_ite_mem_eq_experimentFiberProb measurableSet_Ioc (attrHigh10 u : ℝ) u 0
        hprob_Ioc
    exact map_xi_cond_genPdf_of_indep measurable_fst (by rw [probReal_univ]; exact zero_lt_one)
      hfX hfX₀ hfX_cont_ae (by rwa [hcond_univ]) hκ_meas
      (fun t _ ↦ unitInterval.nonneg (attrHigh10 t))
      (fun t _ ↦ unitInterval.le_one (attrHigh10 t))
      (ae_of_all _ fun _ ↦ continuousAt_const) hrcp hindep hξA_meas hξA_univ_law
  -- Instantiate Corollary 10.5 on E = ξB ⁻¹' {10}:
  have hξA_cond_law : ∀ {E' : Set ℝ}, MeasurableSet E' →
      (P₂[|ξB ⁻¹' {10}]).real (ξA ⁻¹' E') =
        ∫ x, experimentFiberProb (fun t ↦ (P₂[|(E_B t)ᶜ]).real (E_A t)) 0 E' x
          ∂(Measure.map Prod.fst (P₂[|ξB ⁻¹' {10}])) := by
    intro E' hE'
    have hB_meas : MeasurableSet (ξB ⁻¹' {10}) := hξB_meas (measurableSet_singleton 10)
    have hmap_cond := map_X_cond_xi_base_eq_withDensity measurable_fst hfX hfX₀ hmapX hpB_meas
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one) hE_pos hjoint
    have hinter_prob : P₂.real (ξB ⁻¹' {10} ∩ ξA ⁻¹' E') =
        ∫ u, experimentFiberProb (fun t ↦ (P₂[|(E_B t)ᶜ]).real (E_A t)) 0 E' u *
          ((1 - P₂.real (E_B u)) * fX u) := by
      rw [compProd_const_uniform10_real_eq_integral (hB_meas.inter (hξA_meas hE'))]
      have hae : (fun u ↦ uniform10Measure.real (Prod.mk u ⁻¹' (ξB ⁻¹' {10} ∩ ξA ⁻¹' E'))) =ᵐ[
          uniform10Measure] fun u ↦
          experimentFiberProb (fun t ↦ (P₂[|(E_B t)ᶜ]).real (E_A t)) 0 E' u *
            (1 - P₂.real (E_B u)) := by
        filter_upwards [hae_ne10] with u hu10
        let Au : Set ℝ := Set.Ioc 0 (10 * (attrHigh10 u : ℝ))
        let Bu : Set ℝ := Set.Ioc 0 (5 * (1 - (attrHigh10 u : ℝ)))
        have hb0 : 0 ≤ (attrHigh10 u : ℝ) := unitInterval.nonneg (attrHigh10 u)
        have hb1 : (attrHigh10 u : ℝ) ≤ 1 := unitInterval.le_one (attrHigh10 u)
        have hBu_compl : uniform10Measure.real Buᶜ = 1 - P₂.real (E_B u) := by
          rw [probReal_compl_eq_one_sub measurableSet_Ioc,
            uniform10Measure_real_Ioc le_rfl (by linarith), sub_zero, max_eq_right (by linarith),
            hEB_prob u]; ring
        have hBu_inter_Au : uniform10Measure.real (Buᶜ ∩ Au) =
            (P₂[|(E_B u)ᶜ]).real (E_A u) * (1 - P₂.real (E_B u)) := by
          have hset : Buᶜ ∩ Au =
              Set.Ioc (5 * (1 - (attrHigh10 u : ℝ))) (10 * (attrHigh10 u : ℝ)) := by
            ext y; simp only [Au, Bu, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioc]
            exact ⟨fun ⟨hn, hy0, hy1⟩ ↦ ⟨lt_of_not_ge fun hle ↦ hn ⟨hy0, hle⟩, hy1⟩,
              fun ⟨hgt, hy1⟩ ↦ ⟨fun h ↦ not_lt_of_ge h.2 hgt, lt_of_le_of_lt (by linarith) hgt,
                hy1⟩⟩
          rw [hset, uniform10Measure_real_Ioc (by linarith) (by linarith), hcond_AB u, hEB_prob u,
            div_mul_cancel₀ _ (by linarith)]
        have hBu_diff_Au : uniform10Measure.real (Buᶜ ∩ Auᶜ) =
            (1 - (P₂[|(E_B u)ᶜ]).real (E_A u)) * (1 - P₂.real (E_B u)) := by
          have hpart : uniform10Measure.real Buᶜ =
              uniform10Measure.real (Buᶜ ∩ Au) + uniform10Measure.real (Buᶜ ∩ Auᶜ) := by
            have hunion : Buᶜ = (Buᶜ ∩ Au) ∪ (Buᶜ ∩ Auᶜ) := by
              rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
            have hdisj : Disjoint (Buᶜ ∩ Au) (Buᶜ ∩ Auᶜ) :=
              Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
            have hm2 : MeasurableSet (Buᶜ ∩ Auᶜ) :=
              measurableSet_Ioc.compl.inter measurableSet_Ioc.compl
            conv_lhs => rw [hunion]
            exact measureReal_union hdisj hm2
          linarith
        have hpre : Prod.mk u ⁻¹' (ξB ⁻¹' {10} ∩ ξA ⁻¹' E') =
            {y : ℝ | y ∈ Buᶜ ∧ (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u 0) ∈ E'} := by
          ext y
          change ((@ite ℝ (y ∈ Bu) (Classical.propDecidable _) u 10 = 10) ∧
            (@ite ℝ (y ∈ Au) (Classical.propDecidable _) u 0) ∈ E') ↔ _
          refine and_congr_left' ?_
          rw [Set.mem_compl_iff]; split_ifs with hy
          · exact ⟨fun h ↦ absurd h hu10, fun h ↦ absurd hy h⟩
          · exact ⟨fun _ ↦ hy, fun _ ↦ rfl⟩
        rw [hpre, measureReal_compl_inter_ite_mem_eq hBu_compl hBu_inter_Au hBu_diff_Au]; rfl
      rw [integral_congr_ae hae, uniform10Measure_def,
        TauCeti.Probability.integral_withDensity_ofReal hfX.aemeasurable (ae_of_all _ hfX₀)]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [smul_eq_mul]; ring)
    have hcond_nonneg : ∀ u, 0 ≤ condDensityGivenNotB fX (fun s ↦ P₂.real (E_B s)) u :=
      condDensityGivenNotB_nonneg hfX₀ (fun _ ↦ measureReal_le_one) (by linarith)
    rw [measureReal_def, cond_apply hB_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, hinter_prob, hE_prob_val, hmap_cond,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_condDensityGivenNotB hfX hpB_meas).aemeasurable (ae_of_all _ hcond_nonneg),
      inv_mul_eq_div, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [condDensityGivenNotB_def, hint_EB, smul_eq_mul]; ring
  have hcor10_5 := map_xi_cond_xi_base_eq_withDensity measurable_fst hfX hfX₀ hmapX hpB_meas
    hpA_meas hξA_meas hE_pos hjoint hξA_cond_law
  exact ⟨hP₂_prob, hE_prob_val, hEA8, hcond8, hcor10_4, hcor10_5⟩

end ConcreteWitness

end Papers.arxiv_2205_15016
