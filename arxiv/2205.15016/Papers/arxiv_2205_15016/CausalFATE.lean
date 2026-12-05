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
public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fuzzy Average Treatment Effect and Causal Identification (Section 9)

Formalization of Section 9 (`\label{FATE}`, lines 1073–1151) of Amir Saki and Usef Faghihi,
*"A Fundamental Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning"*
(`arXiv:2205.15016v1`):

1. **Fuzzy Potential Outcomes and FATE**: `fuzzyPotentialOutcome`, measurability, integrability,
   expectation identities, `fateEffect`, `fateLowHigh`, `fateLowMed`, `fateMedHigh`, additivity
   $\mathrm{FATE}_l^h = \mathrm{FATE}_l^m + \mathrm{FATE}_m^h$, and reduction to
   `ProbabilityTheory.avgTreatmentEffect`.
2. **Fuzzy Ignorability and Statistical Identification**: `IsFuzzyIgnorable`, the 8-step Bernoulli
   identification chain (`fuzzyPotentialOutcome_step1`–`step8`), the general Bochner-integrable
   identification theorem (`integral_fuzzyPotentialOutcome_eq_condExp`), and FATE identification.
3. **Sequential Three-Level Treatment Assignment**: total probability partition of unity across
   `low`, `medium`, `high`, stage-wise remaining proportions, and the exact remainder identity on
   $S \setminus \{t_{high}\}$.
4. **Linguistic Attributes and Joint Realization**: Example `\label{lmh}` piecewise-linear
   attributes on `[0, 9]` and the 810-point concrete joint realization are formalized in
   `Papers.«arxiv-2205.15016».LinguisticFATE`.

## Source correspondence (`arXiv:2205.15016v1`, lines 1073–1151)

* Fuzzy Potential Outcomes & FATE (lines 1075–1087): `fuzzyPotentialOutcome`,
  `integral_fuzzyPotentialOutcome`, `fateEffect`, `fateLowHigh`, `fateLowMed`, `fateMedHigh`,
  `fateLowHigh_eq_fateLowMed_add_fateMedHigh`, `fateEffect_binary_crisp_eq_avgTreatmentEffect`.
* Fuzzy Ignorability & Identification (lines 1088–1108): `IsFuzzyIgnorable`,
  `fuzzyPotentialOutcome_step1`–`fuzzyPotentialOutcome_step8`,
  `integral_fuzzyPotentialOutcome_bernoulli_chain`,
  `integral_fuzzyPotentialOutcome_eq_condProb_and_condExp_bernoulli`,
  `integral_fuzzyPotentialOutcome_eq_condExp`, `fateEffect_eq_sub_condExp`,
  `fateLowHigh_eq_sub_condExp`, `fateLowMed_eq_sub_condExp`, `fateMedHigh_eq_sub_condExp`.
* Three-Level Treatment Fuzzification (lines 1109–1113): `prob_omegaIsA_three_sum_eq_one`,
  `one_sub_prob_omegaIsA_high_eq_low_add_med`, `one_sub_prob_omegaIsA_high_sub_med_eq_low`,
  `prob_omegaIsA_three_sum_eq_one_add`, `prob_omegaIsA_three_sum_eq_one_of_erase`,
  `counterexample_three_sum_erase_without_boundary`.
* Example (`\label{lmh}`, lines 1117–1150): `fateLow9`, `fateMedium9`, `fateHigh9`,
  `fatePartition9`, `fate9_sum_eq_one`, `isRuspiniPartition_fatePartition9`, `fateSupport9`,
  `exists_fate_joint_witness` (in `LinguisticFATE`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_15016

section Helpers

private lemma xiRV_preimage_compl_base_eq_biUnion {Ω : Type*} {T : Ω → ℝ} {S : Finset ℝ}
    (hT_mem : ∀ ω, T ω ∈ S) (tA : ℝ) (EA : ℝ → Set Ω) :
    xiRV T tA EA ⁻¹' {tA}ᶜ = ⋃ t ∈ S.erase tA, xiRV T tA EA ⁻¹' {t} := by
  ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_erase]
  constructor
  · intro hne; refine ⟨xiRV T tA EA ω, ⟨hne, ?_⟩, rfl⟩
    rw [xiRV_apply] at hne ⊢; split_ifs at hne ⊢
    · exact hT_mem ω
    · exact absurd rfl hne
  · rintro ⟨t, ⟨htne, _⟩, rfl⟩; exact htne

private lemma pairwiseDisjoint_xiRV_preimage {Ω : Type*} (T : Ω → ℝ) (tA : ℝ) (EA : ℝ → Set Ω)
    (s : Set ℝ) : s.PairwiseDisjoint (fun t ↦ xiRV T tA EA ⁻¹' {t}) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma cond_real_apply {P : Measure Ω} {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (P[|s]).real t = (P.real s)⁻¹ * P.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def]

private lemma probReal_inter_cond {P : Measure Ω} [IsFiniteMeasure P] {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) : (P[|s]).real t * P.real s = P.real (s ∩ t) := by
  by_cases h0 : P.real s = 0
  · rw [h0, le_antisymm ((measureReal_mono Set.inter_subset_left).trans h0.le) measureReal_nonneg,
      mul_zero]
  · rw [cond_real_apply hs t, mul_comm, mul_inv_cancel_left₀ h0]

private lemma bayes_real_mul {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (P[|A]).real B * P.real A = (P[|B]).real A * P.real B := by
  rw [probReal_inter_cond hA B, probReal_inter_cond hB A, Set.inter_comm]

private lemma setIntegral_eq_probReal_mul_condExp (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Set Ω) (f : Ω → ℝ) : ∫ ω in s, f ω ∂P = P.real s * ∫ ω, f ω ∂(P[|s]) := by
  have h := P.toNNReal_smul_integral_cond_eq_setIntegral s f (measure_ne_top P s)
  rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at h
  exact h.symm

private lemma setIntegral_biUnion_finset_real {P : Measure Ω} (t : Finset ℝ) {s : ℝ → Set Ω}
    (hdisj : (t : Set ℝ).PairwiseDisjoint s) (hmeas : ∀ i ∈ t, MeasurableSet (s i))
    {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω in ⋃ i ∈ t, s i, f ω ∂P = ∑ i ∈ t, ∫ ω in s i, f ω ∂P := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' ha ih =>
    have hdisj_a : Disjoint (s a) (⋃ i ∈ t', s i) :=
      Set.disjoint_iUnion_right.mpr fun i ↦ Set.disjoint_iUnion_right.mpr fun hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t'))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
    have hmeas' : ∀ i ∈ t', MeasurableSet (s i) := fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      setIntegral_union hdisj_a (Finset.measurableSet_biUnion t' hmeas') hf.integrableOn
        hf.integrableOn,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t'))) hmeas']

private lemma integrable_of_mem_finset {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ}
    {S : Finset ℝ} (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ S) : Integrable Z μ := by
  refine Integrable.of_bound hZ.aestronglyMeasurable (∑ z ∈ S, ‖z‖) ?_
  filter_upwards with ω
  exact Finset.single_le_sum (f := fun z : ℝ ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) (hZ_mem ω)

private lemma integral_bernoulli_eq_probReal {μ : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_bern : ∀ ω, Z ω ∈ ({0, 1} : Finset ℝ)) :
    ∫ ω, Z ω ∂μ = μ.real (Z ⁻¹' {1}) := by
  have hfun : Z = (Z ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; rcases Finset.mem_insert.mp (hZ_bern ω) with h0 | h1
    · rw [Set.indicator_of_notMem (by simp [h0]), h0]
    · have h1' : Z ω = 1 := Finset.mem_singleton.mp h1
      rw [Set.indicator_of_mem (h := h1'), h1']
  conv_lhs => rw [hfun]
  rw [integral_indicator (hZ (measurableSet_singleton 1)), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def]

private lemma ae_eq_xiRV_compl_base_omegaIsA {P : Measure Ω} (T : Ω → ℝ) (tA : ℝ)
    {EA : ℝ → Set Ω} (hEA_base : P (EA tA) = 0) :
    xiRV T tA EA ⁻¹' {tA}ᶜ =ᵐ[P] omegaIsA T EA := by
  simpa only [Set.preimage_compl, compl_compl] using (xiRV_preimage_base_ae_eq T tA hEA_base).compl

private lemma probReal_xiRV_compl_base_eq {P : Measure Ω} (T : Ω → ℝ) (tA : ℝ)
    {EA : ℝ → Set Ω} (hEA_base : P (EA tA) = 0) :
    P.real (xiRV T tA EA ⁻¹' {tA}ᶜ) = P.real (omegaIsA T EA) :=
  measureReal_congr (ae_eq_xiRV_compl_base_omegaIsA T tA hEA_base)

private lemma sum_probReal_fibers_eq_one {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    {S : Finset ℝ} (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) :
    ∑ t ∈ S, P.real (T ⁻¹' {t}) = 1 := by
  have huniv : (⋃ t ∈ S, T ⁻¹' {t}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]; exact ⟨T ω, hT_mem ω, rfl⟩
  have hdisj : (S : Set ℝ).PairwiseDisjoint (fun t ↦ T ⁻¹' {t}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [← probReal_univ (μ := P), ← huniv]
  simp_rw [measureReal_def]
  rw [measure_biUnion_finset hdisj (fun t _ ↦ hT (measurableSet_singleton t)),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]

private lemma sum_probReal_xiRV_erase {μ : Measure Ω} [IsFiniteMeasure μ] {S : Finset ℝ}
    {T : Ω → ℝ} (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) (tA : ℝ) {EA : ℝ → Set Ω}
    (hEA : ∀ x, MeasurableSet (EA x)) :
    ∑ t ∈ S.erase tA, μ.real (xiRV T tA EA ⁻¹' {t}) = μ.real (xiRV T tA EA ⁻¹' {tA}ᶜ) := by
  have hxi : Measurable (xiRV T tA EA) := measurable_xiRV hT hT_mem tA hEA
  have hdisj : ((S.erase tA : Finset ℝ) : Set ℝ).PairwiseDisjoint
      (fun t ↦ xiRV T tA EA ⁻¹' {t}) := pairwiseDisjoint_xiRV_preimage T tA EA _
  have hmeas : ∀ t ∈ S.erase tA, MeasurableSet (xiRV T tA EA ⁻¹' {t}) :=
    fun t _ ↦ hxi (measurableSet_singleton t)
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    ← measure_biUnion_finset hdisj hmeas, ← xiRV_preimage_compl_base_eq_biUnion hT_mem tA EA]

end Helpers

/-! ### Fuzzy Potential Outcomes and Fuzzy Average Treatment Effects -/

section FuzzyPotentialOutcomeAndFATE

variable {Ω : Type*} [MeasurableSpace Ω]

section FATEWithPST

variable (P : Measure Ω) (S : Finset ℝ) (T : Ω → ℝ)

/-- The fuzzy potential outcome random variable $Y(A)$ for a discrete treatment `T` supported on
`S`, base treatment element `tA`, attribute-selection events `EA`, and potential outcome family
`Y_pot`:
$$Y(A)(\omega) := \frac{1}{\mathbb{P}(T\text{ is }A)}
\sum_{t \in S \setminus \{t_A\}} Y(t)(\omega)\,\mathbb{P}(\xi_{T,A} = t).$$ -/
def fuzzyPotentialOutcome (tA : ℝ) (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  (P.real (omegaIsA T EA))⁻¹ * ∑ t ∈ S.erase tA, Y_pot t ω * P.real (xiRV T tA EA ⁻¹' {t})

/-- Definitional unfolding of `fuzzyPotentialOutcome` as a function on `Ω`. -/
theorem fuzzyPotentialOutcome_def (tA : ℝ) (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) :
    fuzzyPotentialOutcome P S T tA EA Y_pot = fun ω ↦
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA, Y_pot t ω * P.real (xiRV T tA EA ⁻¹' {t}) := rfl

/-- Pointwise evaluation of `fuzzyPotentialOutcome`. -/
@[simp, grind =]
theorem fuzzyPotentialOutcome_apply (tA : ℝ) (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) (ω : Ω) :
    fuzzyPotentialOutcome P S T tA EA Y_pot ω =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA, Y_pot t ω * P.real (xiRV T tA EA ⁻¹' {t}) := rfl

/-- Division form of `fuzzyPotentialOutcome` matching `(1 / P.real (omegaIsA T EA)) * ∑ ...`. -/
theorem fuzzyPotentialOutcome_eq_one_div (tA : ℝ) (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) (ω : Ω) :
    fuzzyPotentialOutcome P S T tA EA Y_pot ω =
      (1 / P.real (omegaIsA T EA)) *
        ∑ t ∈ S.erase tA, Y_pot t ω * P.real (xiRV T tA EA ⁻¹' {t}) := by
  rw [fuzzyPotentialOutcome_apply, one_div]

/-- Expansion of `fuzzyPotentialOutcome` under fiberwise independence of `EA t` and `T = t`. -/
theorem fuzzyPotentialOutcome_eq_of_indep (tA : ℝ) (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ)
    (hind : ∀ t ∈ S.erase tA, P.real (EA t ∩ T ⁻¹' {t}) = P.real (EA t) * P.real (T ⁻¹' {t}))
    (ω : Ω) :
    fuzzyPotentialOutcome P S T tA EA Y_pot ω =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA, Y_pot t ω * (P.real (EA t) * P.real (T ⁻¹' {t})) := by
  rw [fuzzyPotentialOutcome_apply]; congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [prob_xiRV_eq_of_ne_base P (Finset.ne_of_mem_erase ht) EA (hind t ht)]

/-- Measurability of `fuzzyPotentialOutcome` when each `Y_pot t` on `S.erase tA` is measurable. -/
theorem measurable_fuzzyPotentialOutcome (tA : ℝ) (EA : ℝ → Set Ω) {Y_pot : ℝ → Ω → ℝ}
    (hY_pot : ∀ t ∈ S.erase tA, Measurable (Y_pot t)) :
    Measurable (fuzzyPotentialOutcome P S T tA EA Y_pot) :=
  measurable_const.mul
    (Finset.measurable_fun_sum _ fun t ht ↦ (hY_pot t ht).mul measurable_const)

/-- Bochner integrability of `fuzzyPotentialOutcome` when each `Y_pot t` on `S.erase tA` is
Bochner integrable with respect to `P`. -/
theorem integrable_fuzzyPotentialOutcome (tA : ℝ) (EA : ℝ → Set Ω) {Y_pot : ℝ → Ω → ℝ}
    (hInt : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P) :
    Integrable (fuzzyPotentialOutcome P S T tA EA Y_pot) P :=
  (integrable_finsetSum (S.erase tA) fun t ht ↦ (hInt t ht).mul_const _).const_mul _

/-- Expectation of `fuzzyPotentialOutcome`:
$\mathbb{E}(Y(A)) = \frac{1}{\mathbb{P}(T\text{ is }A)}
\sum_{t \in S \setminus \{t_A\}} \mathbb{E}(Y(t))\,\mathbb{P}(\xi_{T,A} = t)$. -/
theorem integral_fuzzyPotentialOutcome (tA : ℝ) (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ)
    (hInt : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P) :
    ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA, (∫ ω, Y_pot t ω ∂P) * P.real (xiRV T tA EA ⁻¹' {t}) := by
  have hint_term : ∀ t ∈ S.erase tA,
      Integrable (fun ω ↦ Y_pot t ω * P.real (xiRV T tA EA ⁻¹' {t})) P :=
    fun t ht ↦ (hInt t ht).mul_const _
  simp only [fuzzyPotentialOutcome_apply]
  rw [integral_const_mul, integral_finsetSum (S.erase tA) hint_term]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [integral_mul_const]

/-- Expectation of `fuzzyPotentialOutcome` under fiberwise independence of `EA t` and `T = t`:
$\mathbb{E}(Y(A)) = \frac{1}{\mathbb{P}(T\text{ is }A)}
\sum_{t \in S \setminus \{t_A\}} \mathbb{E}(Y(t))\,\mathbb{P}(t\text{ is }A)\,
\mathbb{P}(T = t)$. -/
theorem integral_fuzzyPotentialOutcome_of_indep (tA : ℝ) (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ)
    (hInt : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P)
    (hind : ∀ t ∈ S.erase tA, P.real (EA t ∩ T ⁻¹' {t}) = P.real (EA t) * P.real (T ⁻¹' {t})) :
    ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA, (∫ ω, Y_pot t ω ∂P) * (P.real (EA t) * P.real (T ⁻¹' {t})) := by
  rw [integral_fuzzyPotentialOutcome P S T tA EA Y_pot hInt]; congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [prob_xiRV_eq_of_ne_base P (Finset.ne_of_mem_erase ht) EA (hind t ht)]

/-- Full-support expectation of `fuzzyPotentialOutcome` under fiberwise independence when
`tA ∈ S` and `P (EA tA) = 0`:
$\mathbb{E}(Y(A)) = \frac{1}{\mathbb{P}(T\text{ is }A)}
\sum_{t \in S} \mathbb{E}(Y(t))\,\mathbb{P}(t\text{ is }A)\,\mathbb{P}(T = t)$. -/
theorem integral_fuzzyPotentialOutcome_of_indep_sum {tA : ℝ} (htA : tA ∈ S) (EA : ℝ → Set Ω)
    (hEA_base : P (EA tA) = 0) (Y_pot : ℝ → Ω → ℝ)
    (hInt : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P)
    (hind : ∀ t ∈ S.erase tA, P.real (EA t ∩ T ⁻¹' {t}) = P.real (EA t) * P.real (T ⁻¹' {t})) :
    ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S, (∫ ω, Y_pot t ω ∂P) * (P.real (EA t) * P.real (T ⁻¹' {t})) := by
  rw [integral_fuzzyPotentialOutcome_of_indep P S T tA EA Y_pot hInt hind]; congr 1
  have hbase_real : P.real (EA tA) = 0 := by rw [measureReal_def, hEA_base, ENNReal.toReal_zero]
  have hsplit := Finset.add_sum_erase S
    (fun t ↦ (∫ ω, Y_pot t ω ∂P) * (P.real (EA t) * P.real (T ⁻¹' {t}))) htA
  rw [hbase_real, zero_mul, mul_zero, zero_add] at hsplit; exact hsplit

/-- The fuzzy average treatment effect $\mathrm{FATE}(A_1 \to A_2) := \mathbb{E}(Y(A_2)) -
\mathbb{E}(Y(A_1))$ comparing two fuzzy treatment attributes `(t₁, E₁)` and `(t₂, E₂)`. -/
def fateEffect (t₁ : ℝ) (E₁ : ℝ → Set Ω) (t₂ : ℝ) (E₂ : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) : ℝ :=
  (∫ ω, fuzzyPotentialOutcome P S T t₂ E₂ Y_pot ω ∂P) -
    (∫ ω, fuzzyPotentialOutcome P S T t₁ E₁ Y_pot ω ∂P)

/-- Definitional unfolding of `fateEffect`. -/
theorem fateEffect_def (t₁ : ℝ) (E₁ : ℝ → Set Ω) (t₂ : ℝ) (E₂ : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) :
    fateEffect P S T t₁ E₁ t₂ E₂ Y_pot =
      (∫ ω, fuzzyPotentialOutcome P S T t₂ E₂ Y_pot ω ∂P) -
        (∫ ω, fuzzyPotentialOutcome P S T t₁ E₁ Y_pot ω ∂P) := rfl

/-- Fuzzy average treatment effect $\mathrm{FATE}_l^h := \mathbb{E}(Y(high)) -
\mathbb{E}(Y(low))$ comparing `high` and `low` fuzzy treatment attributes. -/
def fateLowHigh (tLow : ℝ) (ELow : ℝ → Set Ω) (tHigh : ℝ) (EHigh : ℝ → Set Ω)
    (Y_pot : ℝ → Ω → ℝ) : ℝ := fateEffect P S T tLow ELow tHigh EHigh Y_pot

/-- Definitional unfolding of `fateLowHigh` in terms of `fateEffect`. -/
theorem fateLowHigh_def (tLow : ℝ) (ELow : ℝ → Set Ω) (tHigh : ℝ) (EHigh : ℝ → Set Ω)
    (Y_pot : ℝ → Ω → ℝ) :
    fateLowHigh P S T tLow ELow tHigh EHigh Y_pot = fateEffect P S T tLow ELow tHigh EHigh Y_pot :=
  rfl

/-- Fuzzy average treatment effect $\mathrm{FATE}_l^m := \mathbb{E}(Y(medium)) -
\mathbb{E}(Y(low))$ comparing `medium` and `low` fuzzy treatment attributes. -/
def fateLowMed (tLow : ℝ) (ELow : ℝ → Set Ω) (tMed : ℝ) (EMed : ℝ → Set Ω)
    (Y_pot : ℝ → Ω → ℝ) : ℝ := fateEffect P S T tLow ELow tMed EMed Y_pot

/-- Definitional unfolding of `fateLowMed` in terms of `fateEffect`. -/
theorem fateLowMed_def (tLow : ℝ) (ELow : ℝ → Set Ω) (tMed : ℝ) (EMed : ℝ → Set Ω)
    (Y_pot : ℝ → Ω → ℝ) :
    fateLowMed P S T tLow ELow tMed EMed Y_pot = fateEffect P S T tLow ELow tMed EMed Y_pot := rfl

/-- Fuzzy average treatment effect $\mathrm{FATE}_m^h := \mathbb{E}(Y(high)) -
\mathbb{E}(Y(medium))$ comparing `high` and `medium` fuzzy treatment attributes. -/
def fateMedHigh (tMed : ℝ) (EMed : ℝ → Set Ω) (tHigh : ℝ) (EHigh : ℝ → Set Ω)
    (Y_pot : ℝ → Ω → ℝ) : ℝ := fateEffect P S T tMed EMed tHigh EHigh Y_pot

/-- Definitional unfolding of `fateMedHigh` in terms of `fateEffect`. -/
theorem fateMedHigh_def (tMed : ℝ) (EMed : ℝ → Set Ω) (tHigh : ℝ) (EHigh : ℝ → Set Ω)
    (Y_pot : ℝ → Ω → ℝ) :
    fateMedHigh P S T tMed EMed tHigh EHigh Y_pot =
      fateEffect P S T tMed EMed tHigh EHigh Y_pot := rfl

/-- General telescoping additivity of `fateEffect` across three fuzzy treatment levels. -/
theorem fateEffect_trans (t₁ : ℝ) (E₁ : ℝ → Set Ω) (t₂ : ℝ) (E₂ : ℝ → Set Ω)
    (t₃ : ℝ) (E₃ : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) :
    fateEffect P S T t₁ E₁ t₃ E₃ Y_pot =
      fateEffect P S T t₁ E₁ t₂ E₂ Y_pot + fateEffect P S T t₂ E₂ t₃ E₃ Y_pot := by
  simp only [fateEffect_def]; ring

/-- Additivity of the three-level fuzzy average treatment effects:
$\mathrm{FATE}_l^h = \mathrm{FATE}_l^m + \mathrm{FATE}_m^h$. -/
theorem fateLowHigh_eq_fateLowMed_add_fateMedHigh (tLow : ℝ) (ELow : ℝ → Set Ω)
    (tMed : ℝ) (EMed : ℝ → Set Ω) (tHigh : ℝ) (EHigh : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) :
    fateLowHigh P S T tLow ELow tHigh EHigh Y_pot =
      fateLowMed P S T tLow ELow tMed EMed Y_pot +
        fateMedHigh P S T tMed EMed tHigh EHigh Y_pot :=
  fateEffect_trans P S T tLow ELow tMed EMed tHigh EHigh Y_pot

end FATEWithPST

/-- Specialization to crisp binary treatment `A : Ω → Bool`: encoding `T ω = if A ω then 1 else 0`
on `S = {0, 1}` with crisp active-treatment selector `E₁ t = if t = 1 then Set.univ else ∅` (base
`0`) and crisp control selector `E₀ t = if t = 0 then Set.univ else ∅` (base `1`), `fateEffect`
reduces to the classical potential-outcome `ProbabilityTheory.avgTreatmentEffect`. -/
theorem fateEffect_binary_crisp_eq_avgTreatmentEffect {P : Measure Ω} (A : Ω → Bool)
    {Y : Bool → Ω → ℝ} (hY₀ : Integrable (Y false) P) (hY₁ : Integrable (Y true) P)
    (hpos₁ : 0 < P.real {ω | A ω = true}) (hpos₀ : 0 < P.real {ω | A ω = false}) :
    let T : Ω → ℝ := fun ω ↦ if A ω then 1 else 0
    let E₁ : ℝ → Set Ω := fun t ↦ if t = 1 then Set.univ else ∅
    let E₀ : ℝ → Set Ω := fun t ↦ if t = 0 then Set.univ else ∅
    let Y_pot : ℝ → Ω → ℝ := fun t ω ↦ if t = 1 then Y true ω else Y false ω
    fateEffect P {0, 1} T 1 E₀ 0 E₁ Y_pot = avgTreatmentEffect Y P := by
  intro T E₁ E₀ Y_pot
  have h10 : (1 : ℝ) ≠ 0 := one_ne_zero; have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  have herase0 : ({0, 1} : Finset ℝ).erase 0 = {1} := by simp [h01]
  have herase1 : ({0, 1} : Finset ℝ).erase 1 = {0} := by
    rw [Finset.erase_insert_of_ne h01]; simp
  have homega1 : omegaIsA T E₁ = {ω | A ω = true} := by
    ext ω; simp only [mem_omegaIsA_iff, E₁, T, Set.mem_ofPred_eq]; cases A ω <;> simp
  have homega0 : omegaIsA T E₀ = {ω | A ω = false} := by
    ext ω; simp only [mem_omegaIsA_iff, E₀, T, Set.mem_ofPred_eq]; cases A ω <;> simp
  have hxi1 : xiRV T 0 E₁ ⁻¹' {1} = {ω | A ω = true} := by
    rw [xiRV_preimage_eq_of_ne_base T h10 E₁]; ext ω
    simp only [Set.mem_inter_iff, E₁, ite_true, Set.mem_univ, true_and, Set.mem_preimage,
      Set.mem_singleton_iff, T, Set.mem_ofPred_eq]; cases A ω <;> simp
  have hxi0 : xiRV T 1 E₀ ⁻¹' {0} = {ω | A ω = false} := by
    rw [xiRV_preimage_eq_of_ne_base T h01 E₀]; ext ω
    simp only [Set.mem_inter_iff, E₀, ite_true, Set.mem_univ, true_and, Set.mem_preimage,
      Set.mem_singleton_iff, T, Set.mem_ofPred_eq]; cases A ω <;> simp
  have hfpo1 : fuzzyPotentialOutcome P {0, 1} T 0 E₁ Y_pot = Y true := by
    ext ω; rw [fuzzyPotentialOutcome_apply, herase0, Finset.sum_singleton, homega1, hxi1]
    simp only [Y_pot, ite_true]; rw [mul_comm (Y true ω), inv_mul_cancel_left₀ hpos₁.ne']
  have hfpo0 : fuzzyPotentialOutcome P {0, 1} T 1 E₀ Y_pot = Y false := by
    ext ω; rw [fuzzyPotentialOutcome_apply, herase1, Finset.sum_singleton, homega0, hxi0]
    simp only [Y_pot, h01, ite_false]; rw [mul_comm (Y false ω), inv_mul_cancel_left₀ hpos₀.ne']
  rw [fateEffect_def, hfpo1, hfpo0, avgTreatmentEffect_eq_sub hY₀ hY₁]

end FuzzyPotentialOutcomeAndFATE

/-! ### Fuzzy Ignorability and Statistical Identification -/

section FuzzyIgnorabilityAndIdentification

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Fuzzy ignorability condition for a discrete treatment `T` supported on `S` with fuzzy
attribute `(tA, EA)` and potential outcomes `Y_pot`: each potential outcome `Y_pot t` (for
`t ∈ S.erase tA`) is independent of `xiRV T tA EA` under `P`. -/
def IsFuzzyIgnorable (P : Measure Ω) (S : Finset ℝ) (T : Ω → ℝ) (tA : ℝ)
    (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) : Prop :=
  ∀ t ∈ S.erase tA, IndepFun (Y_pot t) (xiRV T tA EA) P

/-- Definitional unfolding of `IsFuzzyIgnorable`. -/
theorem isFuzzyIgnorable_def (P : Measure Ω) (S : Finset ℝ) (T : Ω → ℝ) (tA : ℝ)
    (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) :
    IsFuzzyIgnorable P S T tA EA Y_pot =
      (∀ t ∈ S.erase tA, IndepFun (Y_pot t) (xiRV T tA EA) P) := rfl

/-- Characterization of `IsFuzzyIgnorable` via `IndepFun`. -/
@[simp, grind =]
theorem isFuzzyIgnorable_iff {P : Measure Ω} {S : Finset ℝ} {T : Ω → ℝ} {tA : ℝ}
    {EA : ℝ → Set Ω} {Y_pot : ℝ → Ω → ℝ} :
    IsFuzzyIgnorable P S T tA EA Y_pot ↔
      ∀ t ∈ S.erase tA, IndepFun (Y_pot t) (xiRV T tA EA) P := Iff.rfl

/-- `IsFuzzyIgnorable` follows immediately when `Y_pot t` is independent of `xiRV T tA EA` for
every `t ∈ S`. -/
theorem IsFuzzyIgnorable.of_forall_mem {P : Measure Ω} {S : Finset ℝ} {T : Ω → ℝ} {tA : ℝ}
    {EA : ℝ → Set Ω} {Y_pot : ℝ → Ω → ℝ}
    (h : ∀ t ∈ S, IndepFun (Y_pot t) (xiRV T tA EA) P) :
    IsFuzzyIgnorable P S T tA EA Y_pot :=
  fun t ht ↦ h t (Finset.mem_of_mem_erase ht)

/-- Under `P (EA tA) = 0`, the conditional probability measure given `xiRV T tA EA ≠ tA`
coincides with the conditional probability measure given `omegaIsA T EA`. -/
theorem cond_xiRV_compl_base_eq_cond_omegaIsA {P : Measure Ω} (T : Ω → ℝ) (tA : ℝ)
    {EA : ℝ → Set Ω} (hEA_base : P (EA tA) = 0) :
    P[|xiRV T tA EA ⁻¹' {tA}ᶜ] = P[|omegaIsA T EA] :=
  cond_congr_ae (ae_eq_xiRV_compl_base_omegaIsA T tA hEA_base)

/-- **Step 1 of the Bernoulli identification chain**: linearity of expectation expresses
$\mathbb{E}(Y(A))$ as a weighted sum of marginal expectations $\mathbb{E}(Y(t))$. -/
theorem fuzzyPotentialOutcome_step1 (P : Measure Ω) (S : Finset ℝ) (T : Ω → ℝ) (tA : ℝ)
    (EA : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) (hInt : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P) :
    ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA, (∫ ω, Y_pot t ω ∂P) * P.real (xiRV T tA EA ⁻¹' {t}) :=
  integral_fuzzyPotentialOutcome P S T tA EA Y_pot hInt

/-- **Step 2 of the Bernoulli identification chain**: under `IsFuzzyIgnorable`, each marginal
expectation $\mathbb{E}(Y(t))$ in the sum can be replaced by the conditional expectation
$\mathbb{E}(Y(t) \mid \xi_{T,A} = t)$. -/
theorem fuzzyPotentialOutcome_step2 {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset ℝ}
    {T : Ω → ℝ} (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) (tA : ℝ) {EA : ℝ → Set Ω}
    (hEA : ∀ x, MeasurableSet (EA x)) {Y_pot : ℝ → Ω → ℝ}
    (hInt : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P)
    (hind : IsFuzzyIgnorable P S T tA EA Y_pot) :
    (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA, (∫ ω, Y_pot t ω ∂P) * P.real (xiRV T tA EA ⁻¹' {t}) =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA,
          (∫ ω, Y_pot t ω ∂(P[|xiRV T tA EA ⁻¹' {t}])) * P.real (xiRV T tA EA ⁻¹' {t}) := by
  have hxi : Measurable (xiRV T tA EA) := measurable_xiRV hT hT_mem tA hEA
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  let s := xiRV T tA EA ⁻¹' {t}
  have hS : MeasurableSet[MeasurableSpace.comap (xiRV T tA EA) inferInstance] s :=
    ⟨{t}, measurableSet_singleton t, rfl⟩
  have hset := Indep.setIntegral_eq_smul (f := id) hxi.comap_le (hind t ht).symm
    (hInt t ht).aemeasurable hS (hInt t ht).aestronglyMeasurable.aestronglyMeasurable_id_map
  dsimp only [id_eq] at hset
  rw [smul_eq_mul, setIntegral_eq_probReal_mul_condExp P s (Y_pot t)] at hset
  rw [mul_comm _ (P.real s), mul_comm _ (P.real s)]; exact hset.symm

/-- **Step 3 of the Bernoulli identification chain**: when each $Y(t)$ takes values in `{0, 1}`,
$\mathbb{E}(Y(t) \mid \xi_{T,A} = t) = \mathbb{P}(Y(t) = 1 \mid \xi_{T,A} = t)$. -/
theorem fuzzyPotentialOutcome_step3 {P : Measure Ω} (S : Finset ℝ)
    (T : Ω → ℝ) (tA : ℝ) (EA : ℝ → Set Ω) {Y_pot : ℝ → Ω → ℝ}
    (hY_pot : ∀ t ∈ S.erase tA, Measurable (Y_pot t))
    (hY_pot_bern : ∀ t ∈ S.erase tA, ∀ ω, Y_pot t ω ∈ ({0, 1} : Finset ℝ)) :
    (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA,
          (∫ ω, Y_pot t ω ∂(P[|xiRV T tA EA ⁻¹' {t}])) * P.real (xiRV T tA EA ⁻¹' {t}) =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA,
          (P[|xiRV T tA EA ⁻¹' {t}]).real (Y_pot t ⁻¹' {1}) * P.real (xiRV T tA EA ⁻¹' {t}) := by
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [integral_bernoulli_eq_probReal (hY_pot t ht) (hY_pot_bern t ht)]

/-- **Step 4 of the Bernoulli identification chain**: by consistency $Y = Y(T)$ and $T = t$ on
$\{\xi_{T,A} = t\}$ for $t \neq t_A$, $\mathbb{P}(Y(t) = 1 \mid \xi_{T,A} = t) =
\mathbb{P}(Y = 1 \mid \xi_{T,A} = t)$. -/
theorem fuzzyPotentialOutcome_step4 (P : Measure Ω) {S : Finset ℝ} {T : Ω → ℝ}
    (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) (tA : ℝ) {EA : ℝ → Set Ω}
    (hEA : ∀ x, MeasurableSet (EA x)) {Y_pot : ℝ → Ω → ℝ} {Y : Ω → ℝ}
    (hcons : ∀ ω, Y ω = Y_pot (T ω) ω) :
    (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA,
          (P[|xiRV T tA EA ⁻¹' {t}]).real (Y_pot t ⁻¹' {1}) * P.real (xiRV T tA EA ⁻¹' {t}) =
      (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA,
          (P[|xiRV T tA EA ⁻¹' {t}]).real (Y ⁻¹' {1}) * P.real (xiRV T tA EA ⁻¹' {t}) := by
  have hxi : Measurable (xiRV T tA EA) := measurable_xiRV hT hT_mem tA hEA
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htne : t ≠ tA := Finset.ne_of_mem_erase ht
  have hinter : xiRV T tA EA ⁻¹' {t} ∩ Y_pot t ⁻¹' {1} = xiRV T tA EA ⁻¹' {t} ∩ Y ⁻¹' {1} := by
    rw [xiRV_preimage_eq_of_ne_base T htne EA]; ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hcons ω]
    exact ⟨fun ⟨⟨hE, hTω⟩, hY⟩ ↦ ⟨⟨hE, hTω⟩, hTω ▸ hY⟩,
      fun ⟨⟨hE, hTω⟩, hY⟩ ↦ ⟨⟨hE, hTω⟩, hTω ▸ hY⟩⟩
  rw [cond_real_apply (hxi (measurableSet_singleton t)), hinter,
    ← cond_real_apply (hxi (measurableSet_singleton t))]

section Step567

variable {P : Measure Ω} [IsFiniteMeasure P] {S : Finset ℝ} {T : Ω → ℝ}
  (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) (tA : ℝ) {EA : ℝ → Set Ω}
  (hEA : ∀ x, MeasurableSet (EA x))
include hT hT_mem hEA

/-- **Step 5 of the Bernoulli identification chain**: rewriting $\mathbb{P}(T \text{ is } A) =
\mathbb{P}(\xi_{T,A} \neq t_A)$ and applying Bayes' rule to each summand yields
$\sum_{t \neq t_A} \mathbb{P}(\xi_{T,A} = t \mid Y = 1)\,\mathbb{P}(Y = 1)$. -/
theorem fuzzyPotentialOutcome_step5 (hEA_base : P (EA tA) = 0) {Y : Ω → ℝ} (hY : Measurable Y) :
    (P.real (omegaIsA T EA))⁻¹ *
        ∑ t ∈ S.erase tA,
          (P[|xiRV T tA EA ⁻¹' {t}]).real (Y ⁻¹' {1}) * P.real (xiRV T tA EA ⁻¹' {t}) =
      (P.real (xiRV T tA EA ⁻¹' {tA}ᶜ))⁻¹ *
        ∑ t ∈ S.erase tA,
          (P[|Y ⁻¹' {1}]).real (xiRV T tA EA ⁻¹' {t}) * P.real (Y ⁻¹' {1}) := by
  have hxi : Measurable (xiRV T tA EA) := measurable_xiRV hT hT_mem tA hEA
  rw [probReal_xiRV_compl_base_eq T tA hEA_base]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact bayes_real_mul (hxi (measurableSet_singleton t)) (hY (measurableSet_singleton 1))

omit [IsFiniteMeasure P] in
/-- **Step 6 of the Bernoulli identification chain**: factoring out $\mathbb{P}(Y = 1)$ and
summing the pairwise disjoint events $\{\xi_{T,A} = t\}$ over $t \in S \setminus \{t_A\}$ yields
$\mathbb{P}(\xi_{T,A} \neq t_A \mid Y = 1)\,\mathbb{P}(Y = 1) / \mathbb{P}(\xi_{T,A} \neq t_A)$. -/
theorem fuzzyPotentialOutcome_step6 (Y : Ω → ℝ) :
    (P.real (xiRV T tA EA ⁻¹' {tA}ᶜ))⁻¹ *
        ∑ t ∈ S.erase tA,
          (P[|Y ⁻¹' {1}]).real (xiRV T tA EA ⁻¹' {t}) * P.real (Y ⁻¹' {1}) =
      ((P[|Y ⁻¹' {1}]).real (xiRV T tA EA ⁻¹' {tA}ᶜ) * P.real (Y ⁻¹' {1})) /
        P.real (xiRV T tA EA ⁻¹' {tA}ᶜ) := by
  rw [← Finset.sum_mul, sum_probReal_xiRV_erase hT hT_mem tA hEA, div_eq_inv_mul]

/-- **Step 7 of the Bernoulli identification chain**: applying Bayes' rule to
$\mathbb{P}(\xi_{T,A} \neq t_A \mid Y = 1)\,\mathbb{P}(Y = 1) / \mathbb{P}(\xi_{T,A} \neq t_A)$
gives $\mathbb{P}(Y = 1 \mid \xi_{T,A} \neq t_A)$. -/
theorem fuzzyPotentialOutcome_step7 (hEA_base : P (EA tA) = 0) {Y : Ω → ℝ} (hY : Measurable Y)
    (hpos : 0 < P.real (omegaIsA T EA)) :
    ((P[|Y ⁻¹' {1}]).real (xiRV T tA EA ⁻¹' {tA}ᶜ) * P.real (Y ⁻¹' {1})) /
        P.real (xiRV T tA EA ⁻¹' {tA}ᶜ) =
      (P[|xiRV T tA EA ⁻¹' {tA}ᶜ]).real (Y ⁻¹' {1}) := by
  have hxi : Measurable (xiRV T tA EA) := measurable_xiRV hT hT_mem tA hEA
  have hC : MeasurableSet (xiRV T tA EA ⁻¹' {tA}ᶜ) := hxi (measurableSet_singleton tA).compl
  have hC_pos : 0 < P.real (xiRV T tA EA ⁻¹' {tA}ᶜ) := by
    rwa [probReal_xiRV_compl_base_eq T tA hEA_base]
  rw [bayes_real_mul (hY (measurableSet_singleton 1)) hC, mul_div_cancel_right₀ _ hC_pos.ne']

end Step567

/-- **Step 8 of the Bernoulli identification chain**: for a `{0, 1}`-valued outcome $Y$,
$\mathbb{P}(Y = 1 \mid \xi_{T,A} \neq t_A) = \mathbb{E}(Y \mid \xi_{T,A} \neq t_A)$. -/
theorem fuzzyPotentialOutcome_step8 {P : Measure Ω} (T : Ω → ℝ) (tA : ℝ)
    (EA : ℝ → Set Ω) {Y : Ω → ℝ} (hY : Measurable Y)
    (hY_bern : ∀ ω, Y ω ∈ ({0, 1} : Finset ℝ)) :
    (P[|xiRV T tA EA ⁻¹' {tA}ᶜ]).real (Y ⁻¹' {1}) =
      ∫ ω, Y ω ∂(P[|xiRV T tA EA ⁻¹' {tA}ᶜ]) :=
  (integral_bernoulli_eq_probReal hY hY_bern).symm

section ProbIdentification

variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset ℝ} {T : Ω → ℝ}
  (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S)
include hT hT_mem

/-- **Full 8-step Bernoulli identification chain**: connects $\mathbb{E}(Y(A))$ step by step to
$\mathbb{P}(Y = 1 \mid \xi_{T,A} \neq t_A)$ and $\mathbb{E}(Y \mid \xi_{T,A} \neq t_A)$. -/
theorem integral_fuzzyPotentialOutcome_bernoulli_chain (tA : ℝ) {EA : ℝ → Set Ω}
    (hEA : ∀ x, MeasurableSet (EA x)) (hEA_base : P (EA tA) = 0) {Y_pot : ℝ → Ω → ℝ}
    (hY_pot : ∀ t ∈ S.erase tA, Measurable (Y_pot t))
    (hY_pot_bern : ∀ t ∈ S.erase tA, ∀ ω, Y_pot t ω ∈ ({0, 1} : Finset ℝ))
    {Y : Ω → ℝ} (hY : Measurable Y) (hY_bern : ∀ ω, Y ω ∈ ({0, 1} : Finset ℝ))
    (hcons : ∀ ω, Y ω = Y_pot (T ω) ω) (hpos : 0 < P.real (omegaIsA T EA))
    (hind : IsFuzzyIgnorable P S T tA EA Y_pot) :
    let e0 := ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P
    let e1 := (P.real (omegaIsA T EA))⁻¹ *
      ∑ t ∈ S.erase tA, (∫ ω, Y_pot t ω ∂P) * P.real (xiRV T tA EA ⁻¹' {t})
    let e2 := (P.real (omegaIsA T EA))⁻¹ * ∑ t ∈ S.erase tA,
      (∫ ω, Y_pot t ω ∂(P[|xiRV T tA EA ⁻¹' {t}])) * P.real (xiRV T tA EA ⁻¹' {t})
    let e3 := (P.real (omegaIsA T EA))⁻¹ * ∑ t ∈ S.erase tA,
      (P[|xiRV T tA EA ⁻¹' {t}]).real (Y_pot t ⁻¹' {1}) * P.real (xiRV T tA EA ⁻¹' {t})
    let e4 := (P.real (omegaIsA T EA))⁻¹ * ∑ t ∈ S.erase tA,
      (P[|xiRV T tA EA ⁻¹' {t}]).real (Y ⁻¹' {1}) * P.real (xiRV T tA EA ⁻¹' {t})
    let e5 := (P.real (xiRV T tA EA ⁻¹' {tA}ᶜ))⁻¹ * ∑ t ∈ S.erase tA,
      (P[|Y ⁻¹' {1}]).real (xiRV T tA EA ⁻¹' {t}) * P.real (Y ⁻¹' {1})
    let e6 := ((P[|Y ⁻¹' {1}]).real (xiRV T tA EA ⁻¹' {tA}ᶜ) * P.real (Y ⁻¹' {1})) /
      P.real (xiRV T tA EA ⁻¹' {tA}ᶜ)
    let e7 := (P[|xiRV T tA EA ⁻¹' {tA}ᶜ]).real (Y ⁻¹' {1})
    let e8 := ∫ ω, Y ω ∂(P[|xiRV T tA EA ⁻¹' {tA}ᶜ])
    e0 = e1 ∧ e1 = e2 ∧ e2 = e3 ∧ e3 = e4 ∧ e4 = e5 ∧ e5 = e6 ∧ e6 = e7 ∧ e7 = e8 := by
  have hInt : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P :=
    fun t ht ↦ integrable_of_mem_finset (hY_pot t ht) (hY_pot_bern t ht)
  exact ⟨fuzzyPotentialOutcome_step1 P S T tA EA Y_pot hInt,
    fuzzyPotentialOutcome_step2 hT hT_mem tA hEA hInt hind,
    fuzzyPotentialOutcome_step3 S T tA EA hY_pot hY_pot_bern,
    fuzzyPotentialOutcome_step4 P hT hT_mem tA hEA hcons,
    fuzzyPotentialOutcome_step5 hT hT_mem tA hEA hEA_base hY,
    fuzzyPotentialOutcome_step6 hT hT_mem tA hEA Y,
    fuzzyPotentialOutcome_step7 hT hT_mem tA hEA hEA_base hY hpos,
    fuzzyPotentialOutcome_step8 T tA EA hY hY_bern⟩

/-- Combined Bernoulli statistical identification theorem: under fuzzy ignorability, consistency,
and positive selection probability, $\mathbb{E}(Y(A))$ equals both
$\mathbb{P}(Y = 1 \mid \xi_{T,A} \neq t_A)$ and $\mathbb{E}(Y \mid \xi_{T,A} \neq t_A)$. -/
theorem integral_fuzzyPotentialOutcome_eq_condProb_and_condExp_bernoulli (tA : ℝ)
    {EA : ℝ → Set Ω} (hEA : ∀ x, MeasurableSet (EA x)) (hEA_base : P (EA tA) = 0)
    {Y_pot : ℝ → Ω → ℝ} (hY_pot : ∀ t ∈ S.erase tA, Measurable (Y_pot t))
    (hY_pot_bern : ∀ t ∈ S.erase tA, ∀ ω, Y_pot t ω ∈ ({0, 1} : Finset ℝ))
    {Y : Ω → ℝ} (hY : Measurable Y) (hY_bern : ∀ ω, Y ω ∈ ({0, 1} : Finset ℝ))
    (hcons : ∀ ω, Y ω = Y_pot (T ω) ω) (hpos : 0 < P.real (omegaIsA T EA))
    (hind : IsFuzzyIgnorable P S T tA EA Y_pot) :
    ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P =
        (P[|xiRV T tA EA ⁻¹' {tA}ᶜ]).real (Y ⁻¹' {1}) ∧
      ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P =
        ∫ ω, Y ω ∂(P[|xiRV T tA EA ⁻¹' {tA}ᶜ]) := by
  rcases integral_fuzzyPotentialOutcome_bernoulli_chain hT hT_mem tA hEA hEA_base hY_pot
    hY_pot_bern hY hY_bern hcons hpos hind with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hprob : ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P =
      (P[|xiRV T tA EA ⁻¹' {tA}ᶜ]).real (Y ⁻¹' {1}) :=
    h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
  exact ⟨hprob, hprob.trans h8⟩

/-- General Bochner-integrable statistical identification theorem (not requiring Bernoulli
`{0, 1}` outcomes): under fuzzy ignorability, consistency, and positive selection probability,
$$\mathbb{E}(Y(A)) = \mathbb{E}(Y \mid \xi_{T,A} \neq t_A).$$ -/
theorem integral_fuzzyPotentialOutcome_eq_condExp (tA : ℝ) {EA : ℝ → Set Ω}
    (hEA : ∀ x, MeasurableSet (EA x)) (hEA_base : P (EA tA) = 0) {Y_pot : ℝ → Ω → ℝ}
    (hY_pot_int : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P) {Y : Ω → ℝ} (hY_int : Integrable Y P)
    (hcons : ∀ ω, Y ω = Y_pot (T ω) ω) (hpos : 0 < P.real (omegaIsA T EA))
    (hind : IsFuzzyIgnorable P S T tA EA Y_pot) :
    ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P =
      ∫ ω, Y ω ∂(P[|xiRV T tA EA ⁻¹' {tA}ᶜ]) := by
  have hxi : Measurable (xiRV T tA EA) := measurable_xiRV hT hT_mem tA hEA
  have hdisj : ((S.erase tA : Finset ℝ) : Set ℝ).PairwiseDisjoint
      (fun t ↦ xiRV T tA EA ⁻¹' {t}) := pairwiseDisjoint_xiRV_preimage T tA EA _
  have hmeas : ∀ t ∈ S.erase tA, MeasurableSet (xiRV T tA EA ⁻¹' {t}) :=
    fun t _ ↦ hxi (measurableSet_singleton t)
  have hsum_eq :
      (∑ t ∈ S.erase tA,
        (∫ ω, Y_pot t ω ∂(P[|xiRV T tA EA ⁻¹' {t}])) * P.real (xiRV T tA EA ⁻¹' {t})) =
      ∫ ω in xiRV T tA EA ⁻¹' {tA}ᶜ, Y ω ∂P := by
    rw [xiRV_preimage_compl_base_eq_biUnion hT_mem tA EA,
      setIntegral_biUnion_finset_real (S.erase tA) hdisj hmeas hY_int]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [mul_comm, ← setIntegral_eq_probReal_mul_condExp P (xiRV T tA EA ⁻¹' {t}) (Y_pot t)]
    refine setIntegral_congr_fun (hmeas t ht) fun ω hω ↦ ?_
    have hTω : T ω = t := by
      have hmem : ω ∈ EA t ∩ T ⁻¹' {t} :=
        xiRV_preimage_eq_of_ne_base T (Finset.ne_of_mem_erase ht) EA ▸ hω
      exact hmem.2
    rw [hcons ω, hTω]
  rw [fuzzyPotentialOutcome_step1 P S T tA EA Y_pot hY_pot_int,
    fuzzyPotentialOutcome_step2 hT hT_mem tA hEA hY_pot_int hind,
    hsum_eq, setIntegral_eq_probReal_mul_condExp P (xiRV T tA EA ⁻¹' {tA}ᶜ) Y,
    probReal_xiRV_compl_base_eq T tA hEA_base, inv_mul_cancel_left₀ hpos.ne']

/-- Equivalent form of `integral_fuzzyPotentialOutcome_eq_condExp` conditioned directly on the
Experiment ($\star$) event `omegaIsA T EA`. -/
theorem integral_fuzzyPotentialOutcome_eq_condExp_omegaIsA (tA : ℝ) {EA : ℝ → Set Ω}
    (hEA : ∀ x, MeasurableSet (EA x)) (hEA_base : P (EA tA) = 0) {Y_pot : ℝ → Ω → ℝ}
    (hY_pot_int : ∀ t ∈ S.erase tA, Integrable (Y_pot t) P) {Y : Ω → ℝ} (hY_int : Integrable Y P)
    (hcons : ∀ ω, Y ω = Y_pot (T ω) ω) (hpos : 0 < P.real (omegaIsA T EA))
    (hind : IsFuzzyIgnorable P S T tA EA Y_pot) :
    ∫ ω, fuzzyPotentialOutcome P S T tA EA Y_pot ω ∂P = ∫ ω, Y ω ∂(P[|omegaIsA T EA]) := by
  rw [integral_fuzzyPotentialOutcome_eq_condExp hT hT_mem tA hEA hEA_base hY_pot_int hY_int
    hcons hpos hind, cond_xiRV_compl_base_eq_cond_omegaIsA T tA hEA_base]

/-- Bernoulli conditional-probability identification of `fateEffect`:
$\mathrm{FATE}(A_1 \to A_2) =
\mathbb{P}(Y = 1 \mid \xi_{T,A_2} \neq t_{A_2}) -
\mathbb{P}(Y = 1 \mid \xi_{T,A_1} \neq t_{A_1})$. -/
theorem fateEffect_eq_sub_condProb_bernoulli (t₁ : ℝ) {E₁ : ℝ → Set Ω}
    (hE₁ : ∀ x, MeasurableSet (E₁ x)) (hE₁_base : P (E₁ t₁) = 0) (t₂ : ℝ) {E₂ : ℝ → Set Ω}
    (hE₂ : ∀ x, MeasurableSet (E₂ x)) (hE₂_base : P (E₂ t₂) = 0) {Y_pot : ℝ → Ω → ℝ}
    (hY_pot₁ : ∀ t ∈ S.erase t₁, Measurable (Y_pot t))
    (hY_pot_bern₁ : ∀ t ∈ S.erase t₁, ∀ ω, Y_pot t ω ∈ ({0, 1} : Finset ℝ))
    (hY_pot₂ : ∀ t ∈ S.erase t₂, Measurable (Y_pot t))
    (hY_pot_bern₂ : ∀ t ∈ S.erase t₂, ∀ ω, Y_pot t ω ∈ ({0, 1} : Finset ℝ))
    {Y : Ω → ℝ} (hY : Measurable Y) (hY_bern : ∀ ω, Y ω ∈ ({0, 1} : Finset ℝ))
    (hcons : ∀ ω, Y ω = Y_pot (T ω) ω) (hpos₁ : 0 < P.real (omegaIsA T E₁))
    (hpos₂ : 0 < P.real (omegaIsA T E₂)) (hind₁ : IsFuzzyIgnorable P S T t₁ E₁ Y_pot)
    (hind₂ : IsFuzzyIgnorable P S T t₂ E₂ Y_pot) :
    fateEffect P S T t₁ E₁ t₂ E₂ Y_pot =
      (P[|xiRV T t₂ E₂ ⁻¹' {t₂}ᶜ]).real (Y ⁻¹' {1}) -
        (P[|xiRV T t₁ E₁ ⁻¹' {t₁}ᶜ]).real (Y ⁻¹' {1}) := by
  rw [fateEffect_def,
    (integral_fuzzyPotentialOutcome_eq_condProb_and_condExp_bernoulli hT hT_mem t₂ hE₂ hE₂_base
      hY_pot₂ hY_pot_bern₂ hY hY_bern hcons hpos₂ hind₂).1,
    (integral_fuzzyPotentialOutcome_eq_condProb_and_condExp_bernoulli hT hT_mem t₁ hE₁ hE₁_base
      hY_pot₁ hY_pot_bern₁ hY hY_bern hcons hpos₁ hind₁).1]

end ProbIdentification

section FATEIdentification

variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset ℝ} {T : Ω → ℝ}
  (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) {Y_pot : ℝ → Ω → ℝ} {Y : Ω → ℝ}
  (hY_int : Integrable Y P) (hcons : ∀ ω, Y ω = Y_pot (T ω) ω)
include hT hT_mem hY_int hcons

/-- Statistical identification of `fateEffect`:
$\mathrm{FATE}(A_1 \to A_2) = \mathbb{E}(Y \mid \xi_{T,A_2} \neq t_{A_2}) -
\mathbb{E}(Y \mid \xi_{T,A_1} \neq t_{A_1})$. -/
theorem fateEffect_eq_sub_condExp (t₁ : ℝ) {E₁ : ℝ → Set Ω} (hE₁ : ∀ x, MeasurableSet (E₁ x))
    (hE₁_base : P (E₁ t₁) = 0) (t₂ : ℝ) {E₂ : ℝ → Set Ω} (hE₂ : ∀ x, MeasurableSet (E₂ x))
    (hE₂_base : P (E₂ t₂) = 0) (hY_pot_int₁ : ∀ t ∈ S.erase t₁, Integrable (Y_pot t) P)
    (hY_pot_int₂ : ∀ t ∈ S.erase t₂, Integrable (Y_pot t) P) (hpos₁ : 0 < P.real (omegaIsA T E₁))
    (hpos₂ : 0 < P.real (omegaIsA T E₂)) (hind₁ : IsFuzzyIgnorable P S T t₁ E₁ Y_pot)
    (hind₂ : IsFuzzyIgnorable P S T t₂ E₂ Y_pot) :
    fateEffect P S T t₁ E₁ t₂ E₂ Y_pot =
      (∫ ω, Y ω ∂(P[|xiRV T t₂ E₂ ⁻¹' {t₂}ᶜ])) - (∫ ω, Y ω ∂(P[|xiRV T t₁ E₁ ⁻¹' {t₁}ᶜ])) := by
  rw [fateEffect_def,
    integral_fuzzyPotentialOutcome_eq_condExp hT hT_mem t₂ hE₂ hE₂_base hY_pot_int₂ hY_int
      hcons hpos₂ hind₂,
    integral_fuzzyPotentialOutcome_eq_condExp hT hT_mem t₁ hE₁ hE₁_base hY_pot_int₁ hY_int
      hcons hpos₁ hind₁]

/-- Statistical identification of $\mathrm{FATE}_l^h$:
$\mathrm{FATE}_l^h = \mathbb{E}(Y \mid \xi_{T,high} \neq t_{high}) -
\mathbb{E}(Y \mid \xi_{T,low} \neq t_{low})$. -/
theorem fateLowHigh_eq_sub_condExp (tLow : ℝ) {ELow : ℝ → Set Ω}
    (hELow : ∀ x, MeasurableSet (ELow x)) (hELow_base : P (ELow tLow) = 0) (tHigh : ℝ)
    {EHigh : ℝ → Set Ω} (hEHigh : ∀ x, MeasurableSet (EHigh x)) (hEHigh_base : P (EHigh tHigh) = 0)
    (hY_pot_int_low : ∀ t ∈ S.erase tLow, Integrable (Y_pot t) P)
    (hY_pot_int_high : ∀ t ∈ S.erase tHigh, Integrable (Y_pot t) P)
    (hpos_low : 0 < P.real (omegaIsA T ELow)) (hpos_high : 0 < P.real (omegaIsA T EHigh))
    (hind_low : IsFuzzyIgnorable P S T tLow ELow Y_pot)
    (hind_high : IsFuzzyIgnorable P S T tHigh EHigh Y_pot) :
    fateLowHigh P S T tLow ELow tHigh EHigh Y_pot =
      (∫ ω, Y ω ∂(P[|xiRV T tHigh EHigh ⁻¹' {tHigh}ᶜ])) -
        (∫ ω, Y ω ∂(P[|xiRV T tLow ELow ⁻¹' {tLow}ᶜ])) :=
  fateEffect_eq_sub_condExp hT hT_mem hY_int hcons tLow hELow hELow_base tHigh hEHigh hEHigh_base
    hY_pot_int_low hY_pot_int_high hpos_low hpos_high hind_low hind_high

/-- Statistical identification of $\mathrm{FATE}_l^m$:
$\mathrm{FATE}_l^m = \mathbb{E}(Y \mid \xi_{T,medium} \neq t_{medium}) -
\mathbb{E}(Y \mid \xi_{T,low} \neq t_{low})$. -/
theorem fateLowMed_eq_sub_condExp (tLow : ℝ) {ELow : ℝ → Set Ω}
    (hELow : ∀ x, MeasurableSet (ELow x)) (hELow_base : P (ELow tLow) = 0) (tMed : ℝ)
    {EMed : ℝ → Set Ω} (hEMed : ∀ x, MeasurableSet (EMed x)) (hEMed_base : P (EMed tMed) = 0)
    (hY_pot_int_low : ∀ t ∈ S.erase tLow, Integrable (Y_pot t) P)
    (hY_pot_int_med : ∀ t ∈ S.erase tMed, Integrable (Y_pot t) P)
    (hpos_low : 0 < P.real (omegaIsA T ELow)) (hpos_med : 0 < P.real (omegaIsA T EMed))
    (hind_low : IsFuzzyIgnorable P S T tLow ELow Y_pot)
    (hind_med : IsFuzzyIgnorable P S T tMed EMed Y_pot) :
    fateLowMed P S T tLow ELow tMed EMed Y_pot =
      (∫ ω, Y ω ∂(P[|xiRV T tMed EMed ⁻¹' {tMed}ᶜ])) -
        (∫ ω, Y ω ∂(P[|xiRV T tLow ELow ⁻¹' {tLow}ᶜ])) :=
  fateEffect_eq_sub_condExp hT hT_mem hY_int hcons tLow hELow hELow_base tMed hEMed hEMed_base
    hY_pot_int_low hY_pot_int_med hpos_low hpos_med hind_low hind_med

/-- Statistical identification of $\mathrm{FATE}_m^h$:
$\mathrm{FATE}_m^h = \mathbb{E}(Y \mid \xi_{T,high} \neq t_{high}) -
\mathbb{E}(Y \mid \xi_{T,medium} \neq t_{medium})$. -/
theorem fateMedHigh_eq_sub_condExp (tMed : ℝ) {EMed : ℝ → Set Ω}
    (hEMed : ∀ x, MeasurableSet (EMed x)) (hEMed_base : P (EMed tMed) = 0) (tHigh : ℝ)
    {EHigh : ℝ → Set Ω} (hEHigh : ∀ x, MeasurableSet (EHigh x)) (hEHigh_base : P (EHigh tHigh) = 0)
    (hY_pot_int_med : ∀ t ∈ S.erase tMed, Integrable (Y_pot t) P)
    (hY_pot_int_high : ∀ t ∈ S.erase tHigh, Integrable (Y_pot t) P)
    (hpos_med : 0 < P.real (omegaIsA T EMed)) (hpos_high : 0 < P.real (omegaIsA T EHigh))
    (hind_med : IsFuzzyIgnorable P S T tMed EMed Y_pot)
    (hind_high : IsFuzzyIgnorable P S T tHigh EHigh Y_pot) :
    fateMedHigh P S T tMed EMed tHigh EHigh Y_pot =
      (∫ ω, Y ω ∂(P[|xiRV T tHigh EHigh ⁻¹' {tHigh}ᶜ])) -
        (∫ ω, Y ω ∂(P[|xiRV T tMed EMed ⁻¹' {tMed}ᶜ])) :=
  fateEffect_eq_sub_condExp hT hT_mem hY_int hcons tMed hEMed hEMed_base tHigh hEHigh hEHigh_base
    hY_pot_int_med hY_pot_int_high hpos_med hpos_high hind_med hind_high

end FATEIdentification

end FuzzyIgnorabilityAndIdentification

/-! ### Sequential Three-Level Treatment Assignment Partition -/

section SequentialThreeLevelPartition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Decomposition of the sum $\mathbb{P}(T \text{ is } low) + \mathbb{P}(T \text{ is } medium) +
\mathbb{P}(T \text{ is } high)$ over the support $S$ under fiberwise independence. -/
theorem prob_omegaIsA_three_sum_eq_sum {P : Measure Ω} [IsFiniteMeasure P] {S : Finset ℝ}
    {T : Ω → ℝ} (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) {ELow EMed EHigh : ℝ → Set Ω}
    (hELow : ∀ x, MeasurableSet (ELow x)) (hEMed : ∀ x, MeasurableSet (EMed x))
    (hEHigh : ∀ x, MeasurableSet (EHigh x))
    (hindLow : ∀ t ∈ S, P.real (ELow t ∩ T ⁻¹' {t}) = P.real (ELow t) * P.real (T ⁻¹' {t}))
    (hindMed : ∀ t ∈ S, P.real (EMed t ∩ T ⁻¹' {t}) = P.real (EMed t) * P.real (T ⁻¹' {t}))
    (hindHigh : ∀ t ∈ S, P.real (EHigh t ∩ T ⁻¹' {t}) = P.real (EHigh t) * P.real (T ⁻¹' {t})) :
    P.real (omegaIsA T ELow) + P.real (omegaIsA T EMed) + P.real (omegaIsA T EHigh) =
      ∑ t ∈ S, (P.real (ELow t) + P.real (EMed t) + P.real (EHigh t)) * P.real (T ⁻¹' {t}) := by
  rw [prob_omegaIsA_eq_sum hT hT_mem hELow hindLow,
    prob_omegaIsA_eq_sum hT hT_mem hEMed hindMed,
    prob_omegaIsA_eq_sum hT hT_mem hEHigh hindHigh,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; ring

/-- Total non-base assignment probability: the sum of $\mathbb{P}(\xi_{T,A} = t)$ over all
$t \in S \setminus \{t_A\}$ equals $\mathbb{P}(T \text{ is } A)$ whenever
$\mathbb{P}(E_A(t_A)) = 0$. -/
theorem sum_prob_xiRV_ne_base_eq_prob_omegaIsA {P : Measure Ω} [IsFiniteMeasure P] {S : Finset ℝ}
    {T : Ω → ℝ} (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) (tA : ℝ) {EA : ℝ → Set Ω}
    (hEA : ∀ x, MeasurableSet (EA x)) (hEA_base : P (EA tA) = 0) :
    ∑ t ∈ S.erase tA, P.real (xiRV T tA EA ⁻¹' {t}) = P.real (omegaIsA T EA) := by
  rw [sum_probReal_xiRV_erase hT hT_mem tA hEA, probReal_xiRV_compl_base_eq T tA hEA_base]

section ThreeLevelProb

variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset ℝ} {T : Ω → ℝ}
  (hT : Measurable T) (hT_mem : ∀ ω, T ω ∈ S) {ELow EMed EHigh : ℝ → Set Ω}
  (hELow : ∀ x, MeasurableSet (ELow x)) (hEMed : ∀ x, MeasurableSet (EMed x))
  (hEHigh : ∀ x, MeasurableSet (EHigh x))
  (hindLow : ∀ t ∈ S, P.real (ELow t ∩ T ⁻¹' {t}) = P.real (ELow t) * P.real (T ⁻¹' {t}))
  (hindMed : ∀ t ∈ S, P.real (EMed t ∩ T ⁻¹' {t}) = P.real (EMed t) * P.real (T ⁻¹' {t}))
  (hindHigh : ∀ t ∈ S, P.real (EHigh t ∩ T ⁻¹' {t}) = P.real (EHigh t) * P.real (T ⁻¹' {t}))

section FullSupport

variable (hpart : ∀ t ∈ S, P.real (ELow t) + P.real (EMed t) + P.real (EHigh t) = 1)
include hT hT_mem hELow hEMed hEHigh hindLow hindMed hindHigh hpart

/-- Total probability partition identity for three fuzzy treatment levels: if
$\mathbb{P}(t \text{ is } low) + \mathbb{P}(t \text{ is } medium) + \mathbb{P}(t \text{ is } high)
= 1$ for all $t \in S$, then
$\mathbb{P}(T \text{ is } low) + \mathbb{P}(T \text{ is } medium) + \mathbb{P}(T \text{ is } high)
= 1$. -/
theorem prob_omegaIsA_three_sum_eq_one :
    P.real (omegaIsA T ELow) + P.real (omegaIsA T EMed) + P.real (omegaIsA T EHigh) = 1 := by
  rw [prob_omegaIsA_three_sum_eq_sum hT hT_mem hELow hEMed hEHigh hindLow hindMed hindHigh]
  have hsum : ∑ t ∈ S, (P.real (ELow t) + P.real (EMed t) + P.real (EHigh t)) *
      P.real (T ⁻¹' {t}) = ∑ t ∈ S, P.real (T ⁻¹' {t}) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [hpart t ht, one_mul]
  rw [hsum, sum_probReal_fibers_eq_one hT hT_mem]

/-- Stage-1 untreated proportion: after assigning `high` treatments (proportion
$\mathbb{P}(T \text{ is } high)$), the remaining untreated proportion of the sample equals
$1 - \mathbb{P}(T \text{ is } high) = \mathbb{P}(T \text{ is } low) +
\mathbb{P}(T \text{ is } medium)$. -/
theorem one_sub_prob_omegaIsA_high_eq_low_add_med :
    1 - P.real (omegaIsA T EHigh) = P.real (omegaIsA T ELow) + P.real (omegaIsA T EMed) := by
  have h := prob_omegaIsA_three_sum_eq_one hT hT_mem hELow hEMed hEHigh hindLow hindMed hindHigh
    hpart
  linarith

/-- Stage-2 untreated proportion: after assigning `high` (proportion
$\mathbb{P}(T \text{ is } high)$) and then `medium` (proportion $\mathbb{P}(T \text{ is } medium)$
among untreated units), the remaining untreated proportion of the sample equals
$(1 - \mathbb{P}(T \text{ is } high)) - \mathbb{P}(T \text{ is } medium) =
\mathbb{P}(T \text{ is } low)$. -/
theorem one_sub_prob_omegaIsA_high_sub_med_eq_low :
    (1 - P.real (omegaIsA T EHigh)) - P.real (omegaIsA T EMed) = P.real (omegaIsA T ELow) := by
  have h := prob_omegaIsA_three_sum_eq_one hT hT_mem hELow hEMed hEHigh hindLow hindMed hindHigh
    hpart
  linarith

end FullSupport

section EraseSupport

variable {tHigh : ℝ} (htHigh : tHigh ∈ S) (hEHigh_base : P (EHigh tHigh) = 0)
  (hpart_erase : ∀ t ∈ S.erase tHigh, P.real (ELow t) + P.real (EMed t) + P.real (EHigh t) = 1)
include hT hT_mem htHigh hELow hEMed hEHigh hEHigh_base hindLow hindMed hindHigh hpart_erase

/-- Exact remainder identity when the pointwise partition-of-unity hypothesis is assumed only on
$S \setminus \{t_{high}\}$:
$$\mathbb{P}(T \text{ is } low) + \mathbb{P}(T \text{ is } medium) + \mathbb{P}(T \text{ is } high)
= 1 + (\mathbb{P}(t_{high} \text{ is } low) + \mathbb{P}(t_{high} \text{ is } medium) - 1)\,
\mathbb{P}(T = t_{high}).$$ -/
theorem prob_omegaIsA_three_sum_eq_one_add :
    P.real (omegaIsA T ELow) + P.real (omegaIsA T EMed) + P.real (omegaIsA T EHigh) =
      1 + (P.real (ELow tHigh) + P.real (EMed tHigh) - 1) * P.real (T ⁻¹' {tHigh}) := by
  have hbase_real : P.real (EHigh tHigh) = 0 := by
    rw [measureReal_def, hEHigh_base, ENNReal.toReal_zero]
  have herase_fibers :
      ∑ t ∈ S.erase tHigh, P.real (T ⁻¹' {t}) = 1 - P.real (T ⁻¹' {tHigh}) := by
    have hsplit := Finset.add_sum_erase S (fun t ↦ P.real (T ⁻¹' {t})) htHigh
    rw [sum_probReal_fibers_eq_one hT hT_mem] at hsplit; linarith
  rw [prob_omegaIsA_three_sum_eq_sum hT hT_mem hELow hEMed hEHigh hindLow hindMed hindHigh,
    ← Finset.add_sum_erase S _ htHigh, hbase_real, add_zero]
  have hsum_erase :
      (∑ t ∈ S.erase tHigh,
        (P.real (ELow t) + P.real (EMed t) + P.real (EHigh t)) * P.real (T ⁻¹' {t})) =
      ∑ t ∈ S.erase tHigh, P.real (T ⁻¹' {t}) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [hpart_erase t ht, one_mul]
  rw [hsum_erase, herase_fibers]; ring

/-- Corollary of `prob_omegaIsA_three_sum_eq_one_add`: under the partition-of-unity condition on
$S \setminus \{t_{high}\}$, the total attribute probability equals `1` whenever either
$\mathbb{P}(T = t_{high}) = 0$ or $\mathbb{P}(t_{high} \text{ is } low) +
\mathbb{P}(t_{high} \text{ is } medium) = 1$. -/
theorem prob_omegaIsA_three_sum_eq_one_of_erase
    (hbd : P.real (T ⁻¹' {tHigh}) = 0 ∨ P.real (ELow tHigh) + P.real (EMed tHigh) = 1) :
    P.real (omegaIsA T ELow) + P.real (omegaIsA T EMed) + P.real (omegaIsA T EHigh) = 1 := by
  rw [prob_omegaIsA_three_sum_eq_one_add hT hT_mem hELow hEMed hEHigh hindLow hindMed hindHigh
    htHigh hEHigh_base hpart_erase]
  rcases hbd with h0 | h1
  · rw [h0, mul_zero, add_zero]
  · rw [h1, sub_self, zero_mul, add_zero]

end EraseSupport

end ThreeLevelProb

/-- **Counterexample (Section 9, lines 1110–1112)**: on a genuine Experiment ($\star$) space with
`S = {0, 1}`, `tHigh = 1`, uniform treatment `P(T = 0) = P(T = 1) = 1/2`, and proper attributes
satisfying $\mathbb{P}(t \text{ is } low) + \mathbb{P}(t \text{ is } medium) +
\mathbb{P}(t \text{ is } high) = 1$ for all $t \in S \setminus \{1\} = \{0\}$ (and
$\mathbb{P}(E_{high}(1)) = 0$), taking $\mathbb{P}(E_{low}(1)) = 1/2$ and
$\mathbb{P}(E_{med}(1)) = 0$ yields $\mathbb{P}(T \text{ is } low) +
\mathbb{P}(T \text{ is } medium) + \mathbb{P}(T \text{ is } high) = 3/4 \neq 1$. -/
theorem counterexample_three_sum_erase_without_boundary :
    let S : Finset ℝ := {0, 1}
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : Ω → ℝ) (ELow EMed EHigh : ℝ → Set Ω),
      Measurable T ∧ (∀ ω, T ω ∈ S) ∧
      (∀ x, MeasurableSet (ELow x)) ∧ P (ELow 0) = 0 ∧
      (∀ x, MeasurableSet (EMed x)) ∧ P (EMed 0) = 0 ∧
      (∀ x, MeasurableSet (EHigh x)) ∧ P (EHigh 1) = 0 ∧
      (∀ t ∈ S, P.real (ELow t ∩ T ⁻¹' {t}) = P.real (ELow t) * P.real (T ⁻¹' {t})) ∧
      (∀ t ∈ S, P.real (EMed t ∩ T ⁻¹' {t}) = P.real (EMed t) * P.real (T ⁻¹' {t})) ∧
      (∀ t ∈ S, P.real (EHigh t ∩ T ⁻¹' {t}) = P.real (EHigh t) * P.real (T ⁻¹' {t})) ∧
      (∀ t ∈ S.erase 1, P.real (ELow t) + P.real (EMed t) + P.real (EHigh t) = 1) ∧
      P.real (omegaIsA T ELow) + P.real (omegaIsA T EMed) + P.real (omegaIsA T EHigh) ≠ 1 := by
  intro S
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hμ0 : ∀ i : Fin 2, 0 ≤ μ i := fun _ ↦ by norm_num
  have hμ_sum : ∑ i : Fin 2, ENNReal.ofReal (μ i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hμ0 i), Fin.sum_univ_two]
    norm_num [μ]
  let mT : Measure (Fin 2) := (PMF.ofFintype (fun i ↦ ENNReal.ofReal (μ i)) hμ_sum).toMeasure
  have hmT_prob : IsProbabilityMeasure mT := PMF.toMeasure.isProbabilityMeasure _
  let Q : Measure (Fin 2 × Fin 2) := mT.prod mT
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let T : Fin 2 × Fin 2 → ℝ := fun ω ↦ (ω.1.val : ℝ)
  let ELow : ℝ → Set (Fin 2 × Fin 2) := fun t ↦ if t = 1 then {ω | ω.2 = 1} else ∅
  let EMed : ℝ → Set (Fin 2 × Fin 2) := fun _ ↦ ∅
  let EHigh : ℝ → Set (Fin 2 × Fin 2) := fun t ↦ if t = 0 then Set.univ else ∅
  have hmT_real : ∀ s : Set (Fin 2), mT.real s = ∑ i : Fin 2, s.indicator μ i := by
    intro s
    let p := PMF.ofFintype (fun i : Fin 2 ↦ ENNReal.ofReal (μ i)) hμ_sum
    have hs : MeasurableSet s := (Set.toFinite s).measurableSet
    have hne : ∀ a ∈ Finset.univ, s.indicator (⇑p) a ≠ ⊤ := fun a _ ↦ by
      by_cases ha : a ∈ s <;> simp [ha, PMF.apply_ne_top]
    dsimp only [mT]
    rw [measureReal_def, PMF.toMeasure_apply (p := p) hs, tsum_fintype,
      ENNReal.toReal_sum hne]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ s <;> simp [p, ha, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hμ0 a)]
  have hmT_0 : mT.real ({(0 : Fin 2)} : Set (Fin 2)) = 1 / 2 := by
    rw [hmT_real, Fin.sum_univ_two]; simp [μ]
  have hmT_1 : mT.real ({(1 : Fin 2)} : Set (Fin 2)) = 1 / 2 := by
    rw [hmT_real, Fin.sum_univ_two]; simp [μ]
  have hQ_prod : ∀ (A B : Set (Fin 2)), Q.real (A ×ˢ B) = mT.real A * mT.real B := by
    intro A B; rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hT_meas : Measurable T := measurable_of_finite T
  have hT_mem : ∀ ω, T ω ∈ S := fun ω ↦ by
    rcases ω with ⟨i, _⟩
    fin_cases i <;> simp [S, T]
  have hT0_eq : T ⁻¹' {0} = ({0} : Set (Fin 2)) ×ˢ Set.univ := by
    ext ⟨i, j⟩; fin_cases i <;> simp [T]
  have hT1_eq : T ⁻¹' {1} = ({1} : Set (Fin 2)) ×ˢ Set.univ := by
    ext ⟨i, j⟩; fin_cases i <;> simp [T]
  have hT0_prob : Q.real (T ⁻¹' {0}) = 1 / 2 := by
    rw [hT0_eq, hQ_prod, hmT_0, probReal_univ, mul_one]
  have hT1_prob : Q.real (T ⁻¹' {1}) = 1 / 2 := by
    rw [hT1_eq, hQ_prod, hmT_1, probReal_univ, mul_one]
  have hELow1_eq : ELow 1 = Set.univ ×ˢ ({1} : Set (Fin 2)) := by
    ext ⟨i, j⟩; simp [ELow]
  have hELow1_prob : Q.real (ELow 1) = 1 / 2 := by
    rw [hELow1_eq, hQ_prod, probReal_univ, one_mul, hmT_1]
  have hELow_zero : ∀ {t : ℝ}, t ≠ 1 → ELow t = ∅ := fun ht ↦ by simp [ELow, ht]
  have hEMed_zero : ∀ t : ℝ, EMed t = ∅ := fun _ ↦ rfl
  have hEHigh0_eq : EHigh 0 = Set.univ ×ˢ Set.univ := by ext ω; simp [EHigh]
  have hEHigh_zero : ∀ {t : ℝ}, t ≠ 0 → EHigh t = ∅ := fun ht ↦ by simp [EHigh, ht]
  have hindLow : ∀ t ∈ S, Q.real (ELow t ∩ T ⁻¹' {t}) = Q.real (ELow t) * Q.real (T ⁻¹' {t}) := by
    intro t ht; simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [hELow_zero zero_ne_one]; simp
    · have hinter : ELow 1 ∩ T ⁻¹' {1} = ({1} : Set (Fin 2)) ×ˢ ({1} : Set (Fin 2)) := by
        ext ⟨i, j⟩; fin_cases i <;> simp [ELow, T]
      rw [hinter, hQ_prod, hmT_1, hELow1_prob, hT1_prob]
  have hindMed : ∀ t ∈ S, Q.real (EMed t ∩ T ⁻¹' {t}) = Q.real (EMed t) * Q.real (T ⁻¹' {t}) :=
    fun t _ ↦ by simp [EMed]
  have hindHigh :
      ∀ t ∈ S, Q.real (EHigh t ∩ T ⁻¹' {t}) = Q.real (EHigh t) * Q.real (T ⁻¹' {t}) := by
    intro t ht; simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [hEHigh0_eq, Set.univ_prod_univ, Set.univ_inter, probReal_univ, one_mul]
    · rw [hEHigh_zero one_ne_zero]; simp
  have herase : ∀ t ∈ S.erase 1, Q.real (ELow t) + Q.real (EMed t) + Q.real (EHigh t) = 1 := by
    intro t ht
    have h0 : t = 0 := by
      simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    subst h0
    rw [hELow_zero zero_ne_one, hEMed_zero 0, hEHigh0_eq, Set.univ_prod_univ, measureReal_empty,
      probReal_univ]; norm_num
  refine ⟨Fin 2 × Fin 2, inferInstance, Q, hQ_prob, T, ELow, EMed, EHigh, hT_meas, hT_mem,
    fun _ ↦ (Set.toFinite _).measurableSet, by rw [hELow_zero zero_ne_one, measure_empty],
    fun _ ↦ (Set.toFinite _).measurableSet, by rw [hEMed_zero 0, measure_empty],
    fun _ ↦ (Set.toFinite _).measurableSet, by rw [hEHigh_zero one_ne_zero, measure_empty],
    hindLow, hindMed, hindHigh, herase, ?_⟩
  rw [prob_omegaIsA_three_sum_eq_one_add hT_meas hT_mem (fun _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) (fun _ ↦ (Set.toFinite _).measurableSet)
    hindLow hindMed hindHigh (by simp [S]) (by rw [hEHigh_zero one_ne_zero, measure_empty])
    herase, hELow1_prob, hEMed_zero 1, measureReal_empty, hT1_prob]
  norm_num

end SequentialThreeLevelPartition

end Papers.arxiv_2205_15016
