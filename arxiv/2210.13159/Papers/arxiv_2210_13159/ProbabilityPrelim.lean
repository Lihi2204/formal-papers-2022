module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.JohnsonSB
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.ConditionalProbability
public import Papers.arxiv_2210_13159.LogicDefs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Cdf.Density

/-!
# Probability Preliminaries: Conditional Random Variables, Total Laws, and Tail Distributions

Probability-theoretic preliminaries for the analysis of long-tailed SLS runtime distributions
under standard Lean axioms, bridging discrete conditional random variables, total probability and
expectation laws, the chain rule, distribution functionals, Johnson $S_B$ and shifted lognormal
laws, and the Strong and Weak runtime distribution conjectures to canonical `Mathlib`, `TauCeti`,
and `PaperLib` APIs.

## Main declarations

- `condProbRV`, `condExpRV`, `condExpENNRV`, `diceMeasure`, `two_dice_condExpRV_eq`,
  `expectedFlipsRV`, `expectedFlipsRealRV`: discrete conditional probability and expectation
  random variables, the two-dice conditional expectation example, and expected flips given a
  clause set.
- `law_of_total_probability`, `cond_law_of_total_probability`, `law_of_total_probability_ennreal`,
  `cond_law_of_total_probability_ennreal`, `law_of_total_probability_fintype`,
  `cond_law_of_total_probability_fintype`, `law_of_total_probability_ennreal_fintype`,
  `cond_law_of_total_probability_ennreal_fintype`, `law_of_total_expectation`,
  `cond_law_of_total_expectation`, `law_of_total_expectation_ennreal`,
  `cond_law_of_total_expectation_ennreal`, `law_of_total_expectation_fintype`,
  `cond_law_of_total_expectation_fintype`, `law_of_total_expectation_ennreal_fintype`,
  `cond_law_of_total_expectation_ennreal_fintype`, `prob_iInter_range_eq_prod`: countable,
  finite, and `ℝ≥0∞` forms of the laws of total probability and total expectation and the chain
  rule.
- `rvCdf`, `rvQuantile`, `rvSurvival`, `rvEmpiricalCdf`, `IsLongTailedRV`, `StrongConjecture`,
  `WeakConjecture`: distribution functionals, long-tailedness characterization, Johnson $S_B$ and
  lognormal bridges, and canonical conjecture predicates.

## Source correspondence

`main.tex`: `\label{def:KomplizierteWahrscheinlichkeit}`,
`\label{def:KomplizierterErwartungswert}`, `\label{ex:EFlipsFundLGegebenL}`,
`\label{thm:ChainRule}`, `\label{def:cdf_quantilemain}`, `\label{def:ecdf}`,
`\label{rem:SBParam}`, `\label{lem:MultiplicationOfSB}`, `\label{def:threeparameterLogN}`,
`\label{lem:LogNEmbeddedModelOfSB}`, `\label{def:long_tail}`, `\label{conj:strong}`,
`\label{conj:weak}`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_13159

section CondRandomVariables

section CoreCondRVs

variable {Ω β : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Conditional probability of event $A$ given discrete random variable $X$, viewed as a random
variable $\omega \mapsto \mathbb{P}[A \mid X = X(\omega)]$. -/
def condProbRV (A : Set Ω) (X : Ω → β) (ω : Ω) : ℝ := (P[|X ⁻¹' {X ω}]).real A
lemma condProbRV_def (A : Set Ω) (X : Ω → β) :
    condProbRV P A X = fun ω ↦ (P[|X ⁻¹' {X ω}]).real A := by ext ω; rw [condProbRV]
@[simp] lemma condProbRV_apply (A : Set Ω) (X : Ω → β) (ω : Ω) :
    condProbRV P A X ω = (P[|X ⁻¹' {X ω}]).real A := by rw [condProbRV_def]
lemma condProbRV_nonneg (A : Set Ω) (X : Ω → β) (ω : Ω) : 0 ≤ condProbRV P A X ω := by
  rw [condProbRV_apply]; exact measureReal_nonneg
lemma condProbRV_le_one (A : Set Ω) (X : Ω → β) (ω : Ω) : condProbRV P A X ω ≤ 1 := by
  rw [condProbRV_apply]; exact measureReal_le_one
lemma condProbRV_eq_of_eq (A : Set Ω) (X : Ω → β) {ω : Ω} {x : β} (hx : X ω = x) :
    condProbRV P A X ω = (P[|X ⁻¹' {x}]).real A := by rw [condProbRV_apply, hx]
lemma condProbRV_congr_val (A : Set Ω) (X : Ω → β) {ω₁ ω₂ : Ω} (h : X ω₁ = X ω₂) :
    condProbRV P A X ω₁ = condProbRV P A X ω₂ := by rw [condProbRV_apply, condProbRV_apply, h]
private lemma measurable_comp_of_countable {γ : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] {X : Ω → β} (hX : Measurable X)
    (g : β → γ) : Measurable (g ∘ X) := by
  refine Measurable.comp (fun s _ ↦ ?_) hX
  rw [← Set.biUnion_of_singleton (g ⁻¹' s)]
  exact MeasurableSet.biUnion (Set.to_countable _) fun b _ ↦ measurableSet_singleton b
lemma measurable_condProbRV [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (A : Set Ω) {X : Ω → β} (hX : Measurable X) : Measurable (condProbRV P A X) := by
  rw [condProbRV_def]
  exact measurable_comp_of_countable hX fun x ↦ (P[|X ⁻¹' {x}]).real A

/-- Conditional expectation of a real random variable $X$ given discrete random variable $Y$,
viewed as a random variable $\omega \mapsto \mathbb{E}[X \mid Y = Y(\omega)]$. -/
def condExpRV (X : Ω → ℝ) (Y : Ω → β) (ω : Ω) : ℝ := ∫ ω', X ω' ∂(P[|Y ⁻¹' {Y ω}])
lemma condExpRV_def (X : Ω → ℝ) (Y : Ω → β) :
    condExpRV P X Y = fun ω ↦ ∫ ω', X ω' ∂(P[|Y ⁻¹' {Y ω}]) := by ext ω; rw [condExpRV]
@[simp] lemma condExpRV_apply (X : Ω → ℝ) (Y : Ω → β) (ω : Ω) :
    condExpRV P X Y ω = ∫ ω', X ω' ∂(P[|Y ⁻¹' {Y ω}]) := by rw [condExpRV_def]
lemma condExpRV_eq_of_eq (X : Ω → ℝ) (Y : Ω → β) {ω : Ω} {y : β} (hy : Y ω = y) :
    condExpRV P X Y ω = ∫ ω', X ω' ∂(P[|Y ⁻¹' {y}]) := by rw [condExpRV_apply, hy]
lemma condExpRV_congr_val (X : Ω → ℝ) (Y : Ω → β) {ω₁ ω₂ : Ω} (h : Y ω₁ = Y ω₂) :
    condExpRV P X Y ω₁ = condExpRV P X Y ω₂ := by rw [condExpRV_apply, condExpRV_apply, h]
lemma measurable_condExpRV [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (X : Ω → ℝ) {Y : Ω → β} (hY : Measurable Y) : Measurable (condExpRV P X Y) := by
  rw [condExpRV_def]; exact measurable_comp_of_countable hY fun y ↦ ∫ ω', X ω' ∂(P[|Y ⁻¹' {y}])
lemma condExpRV_indicator_eq_condProbRV {A : Set Ω} (hA : MeasurableSet A) (Y : Ω → β) (ω : Ω) :
    condExpRV P (A.indicator 1) Y ω = condProbRV P A Y ω := by
  rw [condExpRV_apply, condProbRV_apply, integral_indicator_one hA]

/-- Extended nonnegative conditional expectation of $X : \Omega \to [0, \infty]$ given discrete
random variable $Y$, avoiding integrability restrictions for runtime expectations. -/
def condExpENNRV (X : Ω → ℝ≥0∞) (Y : Ω → β) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ ω', X ω' ∂(P[|Y ⁻¹' {Y ω}])
lemma condExpENNRV_def (X : Ω → ℝ≥0∞) (Y : Ω → β) :
    condExpENNRV P X Y = fun ω ↦ ∫⁻ ω', X ω' ∂(P[|Y ⁻¹' {Y ω}]) := by ext ω; rw [condExpENNRV]
@[simp] lemma condExpENNRV_apply (X : Ω → ℝ≥0∞) (Y : Ω → β) (ω : Ω) :
    condExpENNRV P X Y ω = ∫⁻ ω', X ω' ∂(P[|Y ⁻¹' {Y ω}]) := by rw [condExpENNRV_def]
lemma condExpENNRV_eq_of_eq (X : Ω → ℝ≥0∞) (Y : Ω → β) {ω : Ω} {y : β} (hy : Y ω = y) :
    condExpENNRV P X Y ω = ∫⁻ ω', X ω' ∂(P[|Y ⁻¹' {y}]) := by rw [condExpENNRV_apply, hy]
lemma measurable_condExpENNRV [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (X : Ω → ℝ≥0∞) {Y : Ω → β} (hY : Measurable Y) : Measurable (condExpENNRV P X Y) := by
  rw [condExpENNRV_def]
  exact measurable_comp_of_countable hY fun y ↦ ∫⁻ ω', X ω' ∂(P[|Y ⁻¹' {y}])

end CoreCondRVs

/-- Uniform probability measure on two independent standard six-sided dice. -/
def diceMeasure : Measure (Fin 6 × Fin 6) := ((36 : ℝ≥0∞)⁻¹) • Measure.count
lemma diceMeasure_def : diceMeasure = ((36 : ℝ≥0∞)⁻¹) • Measure.count := by rw [diceMeasure]
/-- Probability measure instance for the uniform two-dice space. -/
instance instIsProbabilityMeasureDiceMeasure : IsProbabilityMeasure diceMeasure := by
  constructor; rw [diceMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul,
    Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Two-dice conditional expectation example: given first-die outcome $x$, the conditional
expectation of the sum of both dice equals $(x + 1) + 7/2$. -/
theorem two_dice_condExpRV_eq (x y : Fin 6) :
    condExpRV diceMeasure (fun d ↦ (d.1.val + 1 : ℝ) + (d.2.val + 1 : ℝ))
      (fun d ↦ (d.1.val + 1 : ℕ)) (x, y) = (x.val + 1 : ℝ) + 7 / 2 := by
  classical
  let X₁ : Fin 6 × Fin 6 → ℕ := fun d ↦ d.1.val + 1
  let S : Fin 6 × Fin 6 → ℝ := fun d ↦ (d.1.val + 1 : ℝ) + (d.2.val + 1 : ℝ)
  let E : Set (Fin 6 × Fin 6) := X₁ ⁻¹' {X₁ (x, y)}
  have hE : E = {d : Fin 6 × Fin 6 | d.1 = x} := by ext d; simp [E, X₁, Fin.ext_iff]
  have hmE : MeasurableSet E := Set.Finite.measurableSet (Set.toFinite E)
  have hcount : (Measure.count : Measure (Fin 6 × Fin 6)) E = 6 := by
    rw [hE, Measure.count_apply (hE ▸ hmE)]
    have heq : {d : Fin 6 × Fin 6 | d.1 = x} = Set.range (fun j : Fin 6 ↦ (x, j)) := by
      ext d; exact ⟨fun hd ↦ ⟨d.2, Prod.ext hd.symm rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ rfl⟩
    rw [heq, Function.Injective.encard_range (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num
  have hmass : diceMeasure E = (6 : ℝ≥0∞)⁻¹ := by
    rw [diceMeasure_def, smul_apply, smul_eq_mul, hcount, show (36 : ℝ≥0∞) = 6 * 6 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hcond : diceMeasure[|E] = (6 : ℝ≥0∞)⁻¹ • Measure.count.restrict E := by
    rw [ProbabilityTheory.cond, hmass, diceMeasure_def, Measure.restrict_smul, smul_smul, inv_inv]
    congr 1; rw [show (36 : ℝ≥0∞) = 6 * 6 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [condExpRV_apply]; change ∫ d, S d ∂(diceMeasure[|E]) = (x.val + 1 : ℝ) + 7 / 2
  rw [hcond, integral_smul_measure, show ((6 : ℝ≥0∞)⁻¹).toReal = (6 : ℝ)⁻¹ by norm_num,
    ← integral_indicator hmE, integral_count]
  have hsum : (∑ d : Fin 6 × Fin 6, E.indicator S d) = ∑ j : Fin 6, S (x, j) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · exact Finset.sum_congr rfl fun j _ ↦ Set.indicator_of_mem (by simp [hE]) S
    · intro a _ hax
      exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (by simp [hE, hax]) S
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  have hfin6 : (∑ j : Fin 6, ((x.val + 1 : ℝ) + (j.val + 1 : ℝ))) =
      6 * (x.val + 1 : ℝ) + 21 := by simp [Finset.sum_add_distrib, Fin.sum_univ_six]; ring
  rw [hsum]; change (6 : ℝ)⁻¹ * (∑ j : Fin 6, ((x.val + 1 : ℝ) + (j.val + 1 : ℝ))) =
    (x.val + 1 : ℝ) + 7 / 2
  rw [hfin6]; ring

section ExpectedFlips

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
  (F : CNFFormula n) (L : Ω → CNFFormula n)

/-- Conditional expected runtime random variable $\mathrm{ER}_L = \mathbb{E}[\#\mathrm{Flips}(F
\cup L) \mid L]$ in $[0, \infty]$ given random clause extension $L$. -/
def expectedFlipsRV (W : CNFFormula n → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  condExpENNRV P (fun ω' ↦ W (F ∪ L ω') ω') L ω
lemma expectedFlipsRV_def (W : CNFFormula n → Ω → ℝ≥0∞) :
    expectedFlipsRV P F L W = condExpENNRV P (fun ω' ↦ W (F ∪ L ω') ω') L := by
  ext ω; rw [expectedFlipsRV]
@[simp] lemma expectedFlipsRV_apply (W : CNFFormula n → Ω → ℝ≥0∞) (ω : Ω) :
    expectedFlipsRV P F L W ω = condExpENNRV P (fun ω' ↦ W (F ∪ L ω') ω') L ω := by
  rw [expectedFlipsRV_def]
lemma expectedFlipsRV_eq_of_eq (W : CNFFormula n → Ω → ℝ≥0∞) {ω : Ω} {R : CNFFormula n}
    (hL : L ω = R) (hLR : MeasurableSet (L ⁻¹' {R})) :
    expectedFlipsRV P F L W ω = ∫⁻ ω', W (F ∪ R) ω' ∂(P[|L ⁻¹' {R}]) := by
  rw [expectedFlipsRV_apply, condExpENNRV_eq_of_eq _ _ L hL]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_cond_mem hLR] with ω' hω'
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hω'; rw [hω']
/-- Real-valued conditional expected runtime random variable given random clause extension $L$. -/
def expectedFlipsRealRV (W : CNFFormula n → Ω → ℝ) (ω : Ω) : ℝ :=
  condExpRV P (fun ω' ↦ W (F ∪ L ω') ω') L ω
lemma expectedFlipsRealRV_def (W : CNFFormula n → Ω → ℝ) :
    expectedFlipsRealRV P F L W = condExpRV P (fun ω' ↦ W (F ∪ L ω') ω') L := by
  ext ω; rw [expectedFlipsRealRV]
@[simp] lemma expectedFlipsRealRV_apply (W : CNFFormula n → Ω → ℝ) (ω : Ω) :
    expectedFlipsRealRV P F L W ω = condExpRV P (fun ω' ↦ W (F ∪ L ω') ω') L ω := by
  rw [expectedFlipsRealRV_def]
lemma expectedFlipsRealRV_eq_of_eq (W : CNFFormula n → Ω → ℝ) {ω : Ω} {R : CNFFormula n}
    (hL : L ω = R) (hLR : MeasurableSet (L ⁻¹' {R})) :
    expectedFlipsRealRV P F L W ω = ∫ ω', W (F ∪ R) ω' ∂(P[|L ⁻¹' {R}]) := by
  rw [expectedFlipsRealRV_apply, condExpRV_eq_of_eq _ _ L hL]
  refine integral_congr_ae ?_
  filter_upwards [ae_cond_mem hLR] with ω' hω'
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hω'; rw [hω']

end ExpectedFlips

end CondRandomVariables

section TotalProbabilityAndExpectation

section FiniteMeasureLaws

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {B : ι → Set Ω}

/-- Law of total probability (`ℝ≥0∞` measure form) over a countable measurable partition. -/
theorem law_of_total_probability_ennreal [Countable ι] {A : Set Ω} (hAm : MeasurableSet A)
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) : P A = ∑' i, P[A | B i] * P (B i) := by
  have hpart : A = ⋃ i, B i ∩ A := by rw [← Set.iUnion_inter, hBu, Set.univ_inter]
  have hdisj : Pairwise (Disjoint on fun i ↦ B i ∩ A) :=
    fun i j hij ↦ (hBd hij).mono Set.inter_subset_left Set.inter_subset_left
  conv_lhs => rw [hpart, measure_iUnion hdisj fun i ↦ (hBm i).inter hAm]
  exact tsum_congr fun i ↦ (cond_mul_eq_inter (hBm i) A P).symm
/-- Law of total probability (real probability form) over a countable measurable partition. -/
theorem law_of_total_probability [Countable ι] {A : Set Ω} (hAm : MeasurableSet A)
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) : P.real A = ∑' i, (P[|B i]).real A * P.real (B i) := by
  rw [measureReal_def, law_of_total_probability_ennreal hAm hBm hBd hBu, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun i ↦ by rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  · exact fun i ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
/-- Conditional law of total probability (`ℝ≥0∞` form) given a measurable event $C$. -/
theorem cond_law_of_total_probability_ennreal [Countable ι] {A C : Set Ω} (hAm : MeasurableSet A)
    (hCm : MeasurableSet C) (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) : P[A | C] = ∑' i, P[A | C ∩ B i] * P[B i | C] := by
  have h := law_of_total_probability_ennreal (P := P[|C]) hAm hBm hBd hBu
  exact h.trans (tsum_congr fun i ↦ by rw [cond_cond_eq_cond_inter hCm (hBm i) P])
/-- Conditional law of total probability (real form) given a measurable event $C$. -/
theorem cond_law_of_total_probability [Countable ι] {A C : Set Ω} (hAm : MeasurableSet A)
    (hCm : MeasurableSet C) (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) :
    (P[|C]).real A = ∑' i, (P[|C ∩ B i]).real A * (P[|C]).real (B i) := by
  have h := law_of_total_probability (P := P[|C]) hAm hBm hBd hBu
  exact h.trans (tsum_congr fun i ↦ by rw [cond_cond_eq_cond_inter hCm (hBm i) P])
/-- Finite-index (`Fintype`) law of total probability (`ℝ≥0∞` form). -/
theorem law_of_total_probability_ennreal_fintype [Fintype ι] {A : Set Ω} (hAm : MeasurableSet A)
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) : P A = ∑ i, P[A | B i] * P (B i) := by
  simpa using law_of_total_probability_ennreal hAm hBm hBd hBu
/-- Finite-index (`Fintype`) law of total probability (real form). -/
theorem law_of_total_probability_fintype [Fintype ι] {A : Set Ω} (hAm : MeasurableSet A)
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) : P.real A = ∑ i, (P[|B i]).real A * P.real (B i) := by
  simpa using law_of_total_probability hAm hBm hBd hBu
/-- Finite-index (`Fintype`) conditional law of total probability (`ℝ≥0∞` form). -/
theorem cond_law_of_total_probability_ennreal_fintype [Fintype ι] {A C : Set Ω}
    (hAm : MeasurableSet A) (hCm : MeasurableSet C) (hBm : ∀ i, MeasurableSet (B i))
    (hBd : Pairwise (Disjoint on B)) (hBu : ⋃ i, B i = Set.univ) :
    P[A | C] = ∑ i, P[A | C ∩ B i] * P[B i | C] := by
  simpa using cond_law_of_total_probability_ennreal hAm hCm hBm hBd hBu
/-- Finite-index (`Fintype`) conditional law of total probability (real form). -/
theorem cond_law_of_total_probability_fintype [Fintype ι] {A C : Set Ω} (hAm : MeasurableSet A)
    (hCm : MeasurableSet C) (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) :
    (P[|C]).real A = ∑ i, (P[|C ∩ B i]).real A * (P[|C]).real (B i) := by
  simpa using cond_law_of_total_probability hAm hCm hBm hBd hBu

private lemma lintegral_cond_mul_eq_setLIntegral (f : Ω → ℝ≥0∞) (s : Set Ω) :
    (∫⁻ ω, f ω ∂(P[|s])) * P s = ∫⁻ ω in s, f ω ∂P := by
  by_cases hs : P s = 0
  · simp [hs, Measure.restrict_eq_zero.mpr hs]
  · rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, mul_comm _ (P s),
      ← mul_assoc, ENNReal.mul_inv_cancel hs (measure_ne_top P s), one_mul]
/-- Law of total expectation (`ℝ≥0∞` `lintegral` form) without any integrability hypothesis. -/
theorem law_of_total_expectation_ennreal [Countable ι] (f : Ω → ℝ≥0∞)
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) :
    ∫⁻ ω, f ω ∂P = ∑' i, (∫⁻ ω, f ω ∂(P[|B i])) * P (B i) := by
  rw [← setLIntegral_univ, ← hBu, lintegral_iUnion hBm hBd]
  exact tsum_congr fun i ↦ (lintegral_cond_mul_eq_setLIntegral f (B i)).symm
/-- Conditional law of total expectation (`ℝ≥0∞` `lintegral` form) without integrability. -/
theorem cond_law_of_total_expectation_ennreal [Countable ι] (f : Ω → ℝ≥0∞) {C : Set Ω}
    (hCm : MeasurableSet C) (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) :
    ∫⁻ ω, f ω ∂(P[|C]) = ∑' i, (∫⁻ ω, f ω ∂(P[|C ∩ B i])) * P[B i | C] := by
  have h := law_of_total_expectation_ennreal (P := P[|C]) f hBm hBd hBu
  exact h.trans (tsum_congr fun i ↦ by rw [cond_cond_eq_cond_inter hCm (hBm i) P])
/-- Finite-index (`Fintype`) law of total expectation (`ℝ≥0∞` `lintegral` form). -/
theorem law_of_total_expectation_ennreal_fintype [Fintype ι] (f : Ω → ℝ≥0∞)
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) :
    ∫⁻ ω, f ω ∂P = ∑ i, (∫⁻ ω, f ω ∂(P[|B i])) * P (B i) := by
  simpa using law_of_total_expectation_ennreal f hBm hBd hBu
/-- Finite-index (`Fintype`) conditional law of total expectation (`ℝ≥0∞` `lintegral` form). -/
theorem cond_law_of_total_expectation_ennreal_fintype [Fintype ι] (f : Ω → ℝ≥0∞) {C : Set Ω}
    (hCm : MeasurableSet C) (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) :
    ∫⁻ ω, f ω ∂(P[|C]) = ∑ i, (∫⁻ ω, f ω ∂(P[|C ∩ B i])) * P[B i | C] := by
  simpa using cond_law_of_total_expectation_ennreal f hCm hBm hBd hBu

lemma integrable_cond_iff_integrableOn {X : Ω → ℝ} {C : Set Ω} :
    Integrable X (P[|C]) ↔ IntegrableOn X C P := by
  by_cases hC : P C = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hC, IntegrableOn,
      Measure.restrict_eq_zero.mpr hC]
  · rw [ProbabilityTheory.cond,
      integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top P C))
        (ENNReal.inv_ne_top.mpr hC), IntegrableOn]
/-- Law of total expectation (Bochner integral form) over a countable measurable partition. -/
theorem law_of_total_expectation [Countable ι] {X : Ω → ℝ} (hX : Integrable X P)
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) :
    ∫ ω, X ω ∂P = ∑' i, (∫ ω, X ω ∂(P[|B i])) * P.real (B i) := by
  rw [← setIntegral_univ, ← hBu, integral_iUnion hBm hBd (hBu ▸ integrableOn_univ.mpr hX)]
  refine tsum_congr fun i ↦ ?_
  have hseg := Measure.toNNReal_smul_integral_cond_eq_setIntegral P (B i) X
    (measure_ne_top P (B i))
  rw [← hseg, NNReal.smul_def, smul_eq_mul, measureReal_def, ENNReal.toReal, mul_comm]
/-- Conditional law of total expectation (Bochner integral form) given a measurable event $C$. -/
theorem cond_law_of_total_expectation [Countable ι] {X : Ω → ℝ} {C : Set Ω}
    (hCm : MeasurableSet C) (hXC : IntegrableOn X C P) (hBm : ∀ i, MeasurableSet (B i))
    (hBd : Pairwise (Disjoint on B)) (hBu : ⋃ i, B i = Set.univ) :
    ∫ ω, X ω ∂(P[|C]) = ∑' i, (∫ ω, X ω ∂(P[|C ∩ B i])) * (P[|C]).real (B i) := by
  have h := law_of_total_expectation (P := P[|C])
    (integrable_cond_iff_integrableOn.mpr hXC) hBm hBd hBu
  exact h.trans (tsum_congr fun i ↦ by rw [cond_cond_eq_cond_inter hCm (hBm i) P])
/-- Finite-index (`Fintype`) law of total expectation (Bochner integral form). -/
theorem law_of_total_expectation_fintype [Fintype ι] {X : Ω → ℝ} (hX : Integrable X P)
    (hBm : ∀ i, MeasurableSet (B i)) (hBd : Pairwise (Disjoint on B))
    (hBu : ⋃ i, B i = Set.univ) :
    ∫ ω, X ω ∂P = ∑ i, (∫ ω, X ω ∂(P[|B i])) * P.real (B i) := by
  simpa using law_of_total_expectation hX hBm hBd hBu
/-- Finite-index (`Fintype`) conditional law of total expectation (Bochner integral form). -/
theorem cond_law_of_total_expectation_fintype [Fintype ι] {X : Ω → ℝ} {C : Set Ω}
    (hCm : MeasurableSet C) (hXC : IntegrableOn X C P) (hBm : ∀ i, MeasurableSet (B i))
    (hBd : Pairwise (Disjoint on B)) (hBu : ⋃ i, B i = Set.univ) :
    ∫ ω, X ω ∂(P[|C]) = ∑ i, (∫ ω, X ω ∂(P[|C ∩ B i])) * (P[|C]).real (B i) := by
  simpa using cond_law_of_total_expectation hCm hXC hBm hBd hBu

end FiniteMeasureLaws

/-- Chain rule for probabilities (`ℝ≥0∞` measure form). -/
theorem measure_iInter_range_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hA : ∀ k, MeasurableSet (A k)) (m : ℕ) :
    P (⋂ k ∈ Finset.range m, A k) =
      ∏ k ∈ Finset.range m, P[A k | ⋂ j ∈ Finset.range k, A j] := by
  induction m with
  | zero => simp [measure_univ]
  | succ m ih =>
    have hm : MeasurableSet (⋂ j ∈ Finset.range m, A j) :=
      Finset.measurableSet_biInter _ fun j _ ↦ hA j
    have hinter : (⋂ k ∈ Finset.range (m + 1), A k) = (⋂ k ∈ Finset.range m, A k) ∩ A m := by
      ext ω; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩,
        fun ⟨h1, h2⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h1 i) (fun heq ↦ heq ▸ h2)⟩
    rw [hinter, Finset.prod_range_succ, ← ih, mul_comm, cond_mul_eq_inter hm (A m) P]
/-- Chain rule for probabilities (real probability form). -/
theorem prob_iInter_range_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hA : ∀ k, MeasurableSet (A k)) (m : ℕ) :
    P.real (⋂ k ∈ Finset.range m, A k) =
      ∏ k ∈ Finset.range m, (P[|⋂ j ∈ Finset.range k, A j]).real (A k) := by
  rw [measureReal_def, measure_iInter_range_eq_prod A hA m, ENNReal.toReal_prod]; rfl

end TotalProbabilityAndExpectation

section DistributionsAndLongTails

section RVFunctionals

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)

/-- Cumulative distribution function $F_X(t) = \mathbb{P}[X \le t]$ of a real random variable. -/
def rvCdf (t : ℝ) : ℝ := cdf (P.map X) t
lemma rvCdf_def : rvCdf P X = fun t ↦ cdf (P.map X) t := by ext t; rw [rvCdf]
@[simp] lemma rvCdf_apply (t : ℝ) : rvCdf P X t = cdf (P.map X) t := by rw [rvCdf_def]
lemma rvCdf_nonneg (t : ℝ) : 0 ≤ rvCdf P X t := by rw [rvCdf_apply]; exact cdf_nonneg _ t
lemma rvCdf_le_one (t : ℝ) : rvCdf P X t ≤ 1 := by rw [rvCdf_apply]; exact cdf_le_one _ t
lemma monotone_rvCdf : Monotone (rvCdf P X) := fun _ _ hab ↦ by
  rw [rvCdf_apply, rvCdf_apply]; exact monotone_cdf _ hab
lemma rvCdf_eq_probReal [IsProbabilityMeasure P] (hX : AEMeasurable X P) (t : ℝ) :
    rvCdf P X t = P.real (X ⁻¹' Set.Iic t) := by rw [rvCdf_apply, Measure.cdf_map P X hX t]
lemma rvCdf_eq_integral_pdf [IsProbabilityMeasure P] (hX : AEMeasurable X P) {f : ℝ → ℝ}
    (hmap : P.map X = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (t : ℝ) :
    rvCdf P X t = ∫ u in Set.Iic t, f u := by
  have hprob : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [rvCdf_apply, cdf_eq_real, hmap]
  exact TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hnn)
    measurableSet_Iic hfm.restrict

/-- Quantile function $Q_X(p) = \inf \{t \in \mathbb{R} \mid F_X(t) \ge p\}$ of a real random
variable. -/
def rvQuantile (p : ℝ) : ℝ := (P.map X).quantile p
lemma rvQuantile_def : rvQuantile P X = (P.map X).quantile := by ext p; rw [rvQuantile]
@[simp] lemma rvQuantile_apply (p : ℝ) : rvQuantile P X p = (P.map X).quantile p := by
  rw [rvQuantile_def]
lemma rvQuantile_eq_sInf (p : ℝ) : rvQuantile P X p = sInf {t : ℝ | p ≤ rvCdf P X t} := by
  rw [rvQuantile_apply, Measure.quantile_def]; simp_rw [rvCdf_apply]
lemma rvQuantile_le_iff {p t : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    rvQuantile P X p ≤ t ↔ p ≤ rvCdf P X t := by
  rw [rvQuantile_apply, rvCdf_apply]; exact Measure.quantile_le_iff (P.map X) h0 h1

/-- Survival function $S_X(t) = 1 - F_X(t)$ of a real random variable. -/
def rvSurvival (t : ℝ) : ℝ := survivalFun (P.map X) t
lemma rvSurvival_def : rvSurvival P X = fun t ↦ survivalFun (P.map X) t := by
  ext t; rw [rvSurvival]
@[simp] lemma rvSurvival_apply (t : ℝ) : rvSurvival P X t = survivalFun (P.map X) t := by
  rw [rvSurvival_def]
lemma rvSurvival_eq_one_sub_rvCdf (t : ℝ) : rvSurvival P X t = 1 - rvCdf P X t := by
  rw [rvSurvival_apply, survivalFun_def, rvCdf_apply]
lemma rvSurvival_eq_probReal_Ioi [IsProbabilityMeasure P] (hX : AEMeasurable X P) (t : ℝ) :
    rvSurvival P X t = P.real (X ⁻¹' Set.Ioi t) := by
  have hprob : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [rvSurvival_apply, survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]

/-- Long-tailedness of a real random variable $X$ under measure $P$. -/
def IsLongTailedRV : Prop := IsLongTailed (rvCdf P X)
lemma isLongTailedRV_def : IsLongTailedRV P X = IsLongTailed (rvCdf P X) := by rw [IsLongTailedRV]
@[simp] lemma isLongTailedRV_iff_isLongTailed :
    IsLongTailedRV P X ↔ IsLongTailed (rvCdf P X) := by rw [isLongTailedRV_def]

/-- Characterization of long-tailed random variables matching the positive-tail and ratio-limit
definition: $\forall x > 0,\, \mathbb{P}[X > x] > 0$ and $\forall y > 0,\,
\lim_{x \to \infty} \mathbb{P}[X > x + y] / \mathbb{P}[X > x] = 1$. -/
theorem isLongTailedRV_iff [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    IsLongTailedRV P X ↔ (∀ x > (0 : ℝ), 0 < P.real (X ⁻¹' Set.Ioi x)) ∧
      (∀ y > (0 : ℝ), Tendsto (fun x ↦ P.real (X ⁻¹' Set.Ioi (x + y)) /
        P.real (X ⁻¹' Set.Ioi x)) atTop (𝓝 1)) := by
  have hprob : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hsurv : ∀ u : ℝ, 1 - rvCdf P X u = P.real (X ⁻¹' Set.Ioi u) := fun u ↦ by
    rw [← rvSurvival_eq_one_sub_rvCdf, rvSurvival_eq_probReal_Ioi P X hX]
  rw [isLongTailedRV_iff_isLongTailed, isLongTailed_iff_pos_add, hasInfiniteRightEndpoint_iff]
  have hcdf : IsCdf (rvCdf P X) := by change IsCdf (cdf (P.map X)); exact isCdf_cdf (P.map X)
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hinf, hlim⟩
    exact ⟨fun x _ ↦ by rw [← hsurv x]; exact sub_pos.mpr (hinf x),
      fun y hy ↦ by simpa only [hsurv] using hlim y hy⟩
  · rintro ⟨hpos, hlim⟩
    refine ⟨hcdf, fun x ↦ ?_, fun y hy ↦ by simpa only [hsurv] using hlim y hy⟩
    rw [← sub_pos, hsurv x]
    rcases lt_or_ge 0 x with hx | hx
    · exact hpos x hx
    · exact (hpos 1 one_pos).trans_le
        (measureReal_mono (Set.preimage_mono (Set.Ioi_subset_Ioi (hx.trans zero_le_one))))

end RVFunctionals

/-- Empirical cumulative distribution function of a nonempty finite real sample. -/
def rvEmpiricalCdf {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (t : ℝ) : ℝ :=
  empiricalCdfOfFintype x t
lemma rvEmpiricalCdf_def {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    rvEmpiricalCdf x = fun t ↦ empiricalCdfOfFintype x t := by ext t; rw [rvEmpiricalCdf]
@[simp] lemma rvEmpiricalCdf_apply {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (t : ℝ) :
    rvEmpiricalCdf x t = empiricalCdfOfFintype x t := by rw [rvEmpiricalCdf_def]
lemma rvEmpiricalCdf_eq_sum {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (t : ℝ) :
    rvEmpiricalCdf x t =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := by
  rw [rvEmpiricalCdf_apply, empiricalCdfOfFintype_apply]

/-- Johnson $S_B$ density formula on $(a, b)$ with $a < b$ and $\delta > 0$. -/
theorem johnsonSBPDFReal_of_endpoints {a b γ δ x : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hx : x ∈ Set.Ioo a b) :
    johnsonSBPDFReal γ δ (b - a) a x =
      (Real.sqrt (2 * Real.pi))⁻¹ * (((b - a) * δ) / ((x - a) * (b - x))) *
        Real.exp (-(γ + δ * Real.log ((x - a) / (b - x))) ^ 2 / 2) := by
  have hlam : 0 < b - a := sub_pos.mpr hab
  have hx' : x ∈ Set.Ioo a (a + (b - a)) := by simpa [add_sub_cancel] using hx
  simpa [add_sub_cancel] using johnsonSBPDFReal_of_mem (γ := γ) hδ hlam hx'
/-- Positive multiplicative scaling of a Johnson $S_B$ law. -/
theorem johnsonSBMeasure_const_mul {g : ℝ} (hg : 0 < g) (γ δ lam ξ : ℝ) :
    (johnsonSBMeasure γ δ lam ξ).map (fun x ↦ g * x) = johnsonSBMeasure γ δ (g * lam) (g * ξ) :=
  johnsonSBMeasure_map_const_mul hg γ δ lam ξ
/-- Multiplicative scaling of a Johnson $S_B$ random variable parameterized by endpoints. -/
theorem hasLaw_const_mul_johnsonSB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b γ δ g : ℝ} (hg : 0 < g) (hX : HasLaw X (johnsonSBMeasure γ δ (b - a) a) P) :
    HasLaw (fun ω ↦ g * X ω) (johnsonSBMeasure γ δ (g * b - g * a) (g * a)) P := by
  have h := hX.const_mul_johnsonSBMeasure hg; rwa [mul_sub] at h
/-- Embedded-model convergence of Johnson $S_B$ densities to the shifted lognormal density. -/
theorem johnsonSB_tendsto_shiftedLogNormalPDFReal (a μ : ℝ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : a < x) :
    Tendsto (fun α : ℝ ↦ johnsonSBPDFReal (δ * (Real.log (α⁻¹ - a) - μ)) δ (α⁻¹ - a) a x)
      (𝓝[>] 0) (𝓝 (shiftedLogNormalPDFReal μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a x)) :=
  tendsto_johnsonSBPDFReal_shiftedLogNormalPDFReal a μ hδ hx
/-- Embedded-model CDF convergence of Johnson $S_B$ laws to the shifted lognormal CDF. -/
theorem johnsonSB_tendsto_cdf_shiftedLogNormalMeasure (a μ : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ cdf (johnsonSBMeasure (δ * (Real.log (α⁻¹ - a) - μ)) δ (α⁻¹ - a) a) x)
      (𝓝[>] 0) (𝓝 (cdf (shiftedLogNormalMeasure μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a) x)) :=
  tendsto_cdf_johnsonSBMeasure_shiftedLogNormalMeasure a μ hδ x
/-- Every nondegenerate two-parameter lognormal distribution is long-tailed. -/
theorem logNormal_isLongTailed (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsLongTailed (cdf (TauCeti.Probability.logNormalMeasure m v)) :=
  isLongTailed_cdf_logNormalMeasure m hv
/-- Every nondegenerate three-parameter shifted lognormal distribution is long-tailed. -/
theorem shiftedLogNormal_isLongTailed (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ξ : ℝ) :
    IsLongTailed (cdf (shiftedLogNormalMeasure m v ξ)) := by
  have hcdf_shift : ∀ x : ℝ, cdf (shiftedLogNormalMeasure m v ξ) x =
      cdf (TauCeti.Probability.logNormalMeasure m v) (x - ξ) := fun x ↦ by
    rw [shiftedLogNormalMeasure_def, cdf_eq_real, cdf_eq_real,
      map_measureReal_apply (measurable_const_add ξ) measurableSet_Iic]
    congr 1; ext u; simp [le_sub_iff_add_le']
  have hlt := logNormal_isLongTailed m hv
  rw [isLongTailed_iff_pos_add, hasInfiniteRightEndpoint_iff] at hlt ⊢
  refine ⟨isCdf_cdf _, fun x ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hcdf_shift x]; exact hlt.2.1 (x - ξ)
  · refine ((hlt.2.2 y hy).comp (tendsto_atTop_add_const_right atTop (-ξ) tendsto_id)).congr
      fun x ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [hcdf_shift (x + y), hcdf_shift x, ← sub_eq_add_neg, add_sub_right_comm]
/-- Wicksell–Johnson reciprocal bridge: `(c + Y)⁻¹` has a Johnson $S_B$ law when $Y$ is
lognormal. -/
theorem hasLaw_inv_add_logNormal_johnsonSB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hY : HasLaw Y (TauCeti.Probability.logNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    HasLaw (fun ω ↦ (c + Y ω)⁻¹) (johnsonSBMeasure ((μ - Real.log c) / σ) σ⁻¹ c⁻¹ 0) P :=
  hY.inv_add_logNormalMeasure hc hσ

/-- Strong Conjecture for a runtime distribution $\mu$: $\mu$ is an exact four-parameter Johnson
$S_B$ distribution with $\delta > 0$ and $\lambda > 0$. -/
def StrongConjecture (μ : Measure ℝ) : Prop :=
  ∃ γ ξ : ℝ, ∃ δ > 0, ∃ lam > 0, μ = johnsonSBMeasure γ δ lam ξ
lemma strongConjecture_def (μ : Measure ℝ) :
    StrongConjecture μ = ∃ γ ξ : ℝ, ∃ δ > 0, ∃ lam > 0, μ = johnsonSBMeasure γ δ lam ξ := by
  rw [StrongConjecture]
@[simp, grind =] lemma strongConjecture_iff (μ : Measure ℝ) :
    StrongConjecture μ ↔ ∃ γ ξ : ℝ, ∃ δ > 0, ∃ lam > 0, μ = johnsonSBMeasure γ δ lam ξ := by
  rw [strongConjecture_def]

/-- Weak Conjecture for a runtime distribution $\mu$: $\mu$ is long-tailed. -/
def WeakConjecture (μ : Measure ℝ) : Prop := IsLongTailed (cdf μ)
lemma weakConjecture_def (μ : Measure ℝ) : WeakConjecture μ = IsLongTailed (cdf μ) := by
  rw [WeakConjecture]
@[simp, grind =] lemma weakConjecture_iff (μ : Measure ℝ) :
    WeakConjecture μ ↔ IsLongTailed (cdf μ) := by rw [weakConjecture_def]
/-- Every nondegenerate two-parameter lognormal distribution satisfies `WeakConjecture`. -/
theorem weakConjecture_of_logNormal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    WeakConjecture (TauCeti.Probability.logNormalMeasure m v) :=
  (weakConjecture_iff _).mpr (logNormal_isLongTailed m hv)
/-- Every nondegenerate three-parameter shifted lognormal distribution satisfies
`WeakConjecture`. -/
theorem weakConjecture_of_shiftedLogNormal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ξ : ℝ) :
    WeakConjecture (shiftedLogNormalMeasure m v ξ) :=
  (weakConjecture_iff _).mpr (shiftedLogNormal_isLongTailed m hv ξ)

/-- Non-vacuity witness showing that the Strong and Weak Conjecture predicates and the two-dice
space are simultaneously inhabited by genuine probability measures. -/
theorem probabilityPrelim_nonvacuity :
    IsProbabilityMeasure diceMeasure ∧
      (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ StrongConjecture μ) ∧
      (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ WeakConjecture μ) := by
  refine ⟨inferInstance, ⟨johnsonSBMeasure 0 1 1 0,
    isProbabilityMeasure_johnsonSBMeasure one_pos one_pos,
    (strongConjecture_iff _).mpr ⟨0, 0, 1, one_pos, 1, one_pos, rfl⟩⟩,
    ⟨TauCeti.Probability.logNormalMeasure 0 1, inferInstance,
    weakConjecture_of_logNormal 0 one_ne_zero⟩⟩

end DistributionsAndLongTails

end Papers.arxiv_2210_13159
