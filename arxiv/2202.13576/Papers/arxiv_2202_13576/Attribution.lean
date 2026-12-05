module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Parikshit Gopalan, Nina Narodytska, Omer Reingold,
   Vatsal Sharan, and Udi Wieder, "KL Divergence Estimation with Multi-group
   Attribution", arXiv:2202.13576 (v1), https://arxiv.org/abs/2202.13576.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2202_13576.Defs

import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Multi-Group Attribution from Multicalibrated Partitions and Sandwiching Bounds

This module formalizes the core theoretical results of Sections 1.1, 1.2, 3, and 4 of Parikshit
Gopalan, Nina Narodytska, Omer Reingold, Vatsal Sharan, and Udi Wieder, *"KL Divergence Estimation
with Multi-group Attribution"* (`arXiv:2202.13576v1`):

1. **Chain rule for relative entropy on a measurable event** (`\label{lem:chain-rule}`):
   `Papers.arxiv_2202_13576.klDiv_eq_binaryKL_add_cond` (on general measurable spaces) and
   `Papers.arxiv_2202_13576.klDivReal_eq_binaryKLReal_add_cond` (real-valued version).
2. **Estimator equivalence and the Pythagorean property** (`\label{lem:eq-est}`,
   `\eqref{eq:est1}`, `\eqref{eq:est2}`, `\eqref{eq:est2.1}`):
   `Papers.arxiv_2202_13576.klEstimatorOne`, `Papers.arxiv_2202_13576.klEstimatorTwo`, and
   `Papers.arxiv_2202_13576.klEstimator_tfae`.
3. **Partition reweighting properties** (`\label{lem:partition}`):
   `Papers.arxiv_2202_13576.partitionReweighting_apply_cell_eq`,
   `Papers.arxiv_2202_13576.cond_partitionReweighting_eq_cond`, and
   `Papers.arxiv_2202_13576.partitionReweighting_real_inter_cell`.
4. **Multiaccuracy, conditional statistical closeness, and approximate Pythagorean theorem**
   (`\label{lem:exp-close}`, `\label{lem:stat}`, `\label{lem:pyth}`):
   `Papers.arxiv_2202_13576.isMultiaccurate_partitionReweighting`,
   `Papers.arxiv_2202_13576.sum_abs_cond_partitionReweighting_sub_le`,
   `Papers.arxiv_2202_13576.abs_sum_cond_partitionReweighting_sub_le`, and
   `Papers.arxiv_2202_13576.abs_cond_pythagorean_partitionReweighting_le`.
5. **Main theorem: multi-group attribution from approximate multicalibration**
   (`\label{thm:att-mcab}`): `isApproxMultiGroupAttribution_partitionReweighting`.
6. **Log-weight sandwiching bounds** (`\label{cor:sandwich}`, `\eqref{eq:our-sandwich}`):
   `Papers.arxiv_2202_13576.condLogWeightExpectation_le_of_isMultiaccurate`,
   `Papers.arxiv_2202_13576.le_condLogWeightExpectation_of_isApproxMultiGroupAttribution`,
   `Papers.arxiv_2202_13576.condLogWeightExpectation_sandwich`, and
   `Papers.arxiv_2202_13576.condLogWeightExpectation_exact_sandwich`.

## Main declarations

* `Papers.arxiv_2202_13576.klDiv_eq_binaryKL_add_cond`,
  `Papers.arxiv_2202_13576.klDivReal_eq_binaryKLReal_add_cond`
* `Papers.arxiv_2202_13576.condLogWeightExpectation`, `Papers.arxiv_2202_13576.klEstimatorOne`,
  `Papers.arxiv_2202_13576.klEstimatorTwo`, `Papers.arxiv_2202_13576.klEstimator_tfae`
* `Papers.arxiv_2202_13576.partitionReweighting_apply_cell_eq`,
  `Papers.arxiv_2202_13576.cond_partitionReweighting_eq_cond`
* `Papers.arxiv_2202_13576.isMultiaccurate_partitionReweighting`,
  `Papers.arxiv_2202_13576.sum_abs_cond_partitionReweighting_sub_le`,
  `Papers.arxiv_2202_13576.abs_sum_cond_partitionReweighting_sub_le`,
  `Papers.arxiv_2202_13576.abs_cond_pythagorean_partitionReweighting_le`
* `Papers.arxiv_2202_13576.isApproxMultiGroupAttribution_partitionReweighting`
* `Papers.arxiv_2202_13576.condLogWeightExpectation_sandwich`,
  `Papers.arxiv_2202_13576.condLogWeightExpectation_exact_sandwich`

## Source correspondence

* `new_introduction.tex`: `\label{lem:chain-rule}`,
  `\eqref{eq:est1}`, `\eqref{eq:est2}`, `\eqref{eq:est2.1}`, `\label{lem:eq-est}`.
* `overview.tex`: `\eqref{eq:our-sandwich}` (lines 20–26).
* `newdefs.tex`: `\label{lem:partition}` (lines 44–52).
* `multicalibration.tex`: `\label{thm:att-mcab}`,
  `\label{lem:stat}` (`\eqref{eq:sd}`), `\label{lem:pyth}`, `\label{cor:sandwich}`.
* `arxiv_app.tex`: proofs of `\label{lem:chain-rule}` and
  `\label{lem:exp-close}`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2202_13576

/-! ### Chain rule on a measurable event (`\label{lem:chain-rule}`) -/

section ChainRuleEvent

variable {α : Type*} [MeasurableSpace α]

private lemma measure_compl_eq_one_sub {μ : Measure α} [IsProbabilityMeasure μ]
    {C : Set α} (hC : MeasurableSet C) :
    μ Cᶜ = 1 - μ C := by
  have h := measure_add_measure_compl (μ := μ) hC
  rw [measure_univ] at h
  exact ENNReal.eq_sub_of_add_eq (measure_ne_top μ C) (by rw [add_comm, h])

private lemma measureReal_compl_eq_one_sub {μ : Measure α} [IsProbabilityMeasure μ]
    {C : Set α} (hC : MeasurableSet C) :
    μ.real Cᶜ = 1 - μ.real C := by
  have h := probReal_add_probReal_compl (μ := μ) hC
  linarith

private lemma ofReal_measureReal_eq_measure {μ : Measure α} [IsFiniteMeasure μ] (C : Set α) :
    ENNReal.ofReal (μ.real C) = μ C :=
  ENNReal.ofReal_toReal (measure_ne_top μ C)

private noncomputable def binaryCondKernel (μ : Measure α)
    {C : Set α} (_hC : MeasurableSet C) : Kernel Bool α :=
  Kernel.mk (fun b ↦ if b then (if μ C = 0 then μ[|Cᶜ] else μ[|C])
    else (if μ Cᶜ = 0 then μ[|C] else μ[|Cᶜ])) (measurable_of_countable _)

private lemma isMarkovKernel_binaryCondKernel (μ : Measure α) [IsProbabilityMeasure μ]
    {C : Set α} (hC : MeasurableSet C) :
    IsMarkovKernel (binaryCondKernel μ hC) where
  isProbabilityMeasure b := by
    cases b with
    | true =>
      simp only [binaryCondKernel, Kernel.coe_mk, ↓reduceIte]
      split_ifs with h0
      · have hc : μ Cᶜ ≠ 0 := by simp [measure_compl_eq_one_sub hC, h0]
        exact cond_isProbabilityMeasure hc
      · exact cond_isProbabilityMeasure h0
    | false =>
      simp only [binaryCondKernel, Kernel.coe_mk, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h0
      · have hc : μ C ≠ 0 := by
          intro hC0
          simp [measure_compl_eq_one_sub hC, hC0] at h0
        exact cond_isProbabilityMeasure hc
      · exact cond_isProbabilityMeasure h0

private lemma map_split_eq_compProd (μ : Measure α) [IsProbabilityMeasure μ]
    {C : Set α} [DecidablePred (· ∈ C)] (hC : MeasurableSet C) :
    μ.map (fun x ↦ (if x ∈ C then true else false, x)) =
      bernoulliMeasure true false ⟨μ.real C, measureReal_nonneg, measureReal_le_one⟩ ⊗ₘ
        binaryCondKernel μ hC := by
  classical
  let φ : α → Bool × α := fun x ↦ (if x ∈ C then true else false, x)
  have hφ : Measurable φ :=
    Measurable.prodMk (Measurable.ite (p := (· ∈ C)) hC measurable_const measurable_const)
      measurable_id
  let p : unitInterval := ⟨μ.real C, measureReal_nonneg, measureReal_le_one⟩
  have hmark : IsMarkovKernel (binaryCondKernel μ hC) := isMarkovKernel_binaryCondKernel μ hC
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hφ (hs.prod ht), Measure.compProd_apply_prod hs ht]
  have hlint : ∫⁻ b in s, binaryCondKernel μ hC b t ∂(bernoulliMeasure true false p) =
      ∑ b : Bool, (if b ∈ s then bernoulliMeasure true false p {b} * binaryCondKernel μ hC b t
        else 0) := by
    rw [← lintegral_indicator hs, lintegral_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hbs : b ∈ s <;> simp [hbs, mul_comm]
  rw [hlint, Fintype.sum_bool]
  have htrue_ber : bernoulliMeasure true false p {true} = μ C := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
    have heq : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (μ.real C) :=
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (max_eq_left p.2.1).symm)
    rw [heq, ofReal_measureReal_eq_measure C]
  have hfalse_ber : bernoulliMeasure true false p {false} = μ Cᶜ := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
    have heq : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) =
        ENNReal.ofReal (1 - μ.real C) :=
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (max_eq_left (unitInterval.symm p).2.1).symm)
    rw [heq, ← measureReal_compl_eq_one_sub hC, ofReal_measureReal_eq_measure]
  have htrue_term :
      (if true ∈ s then bernoulliMeasure true false p {true} * binaryCondKernel μ hC true t
        else 0) = if true ∈ s then μ (C ∩ t) else 0 := by
    by_cases hts : true ∈ s
    · simp only [hts, ↓reduceIte, htrue_ber, binaryCondKernel, Kernel.coe_mk]
      split_ifs with h0
      · simp [h0, measure_mono_null Set.inter_subset_left h0]
      · rw [cond_apply hC, ENNReal.mul_inv_cancel_left h0 (measure_ne_top μ C)]
    · simp [hts]
  have hfalse_term :
      (if false ∈ s then bernoulliMeasure true false p {false} * binaryCondKernel μ hC false t
        else 0) = if false ∈ s then μ (Cᶜ ∩ t) else 0 := by
    by_cases hfs : false ∈ s
    · simp only [hfs, ↓reduceIte, hfalse_ber, binaryCondKernel, Kernel.coe_mk, Bool.false_eq_true]
      split_ifs with h0
      · simp [h0, measure_mono_null Set.inter_subset_left h0]
      · rw [cond_apply hC.compl, ENNReal.mul_inv_cancel_left h0 (measure_ne_top μ Cᶜ)]
    · simp [hfs]
  rw [htrue_term, hfalse_term]
  have hpre : φ ⁻¹' (s ×ˢ t) =
      (if true ∈ s then C ∩ t else ∅) ∪ (if false ∈ s then Cᶜ ∩ t else ∅) := by
    ext x
    simp only [φ, mem_preimage, mem_prod, mem_union]
    by_cases hxC : x ∈ C <;> simp [hxC]
  have hdisj : Disjoint (if true ∈ s then C ∩ t else ∅) (if false ∈ s then Cᶜ ∩ t else ∅) := by
    split_ifs <;> simp [disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left]
  have hm2 : MeasurableSet (if false ∈ s then Cᶜ ∩ t else ∅) := by
    split_ifs
    · exact hC.compl.inter ht
    · exact MeasurableSet.empty
  rw [hpre, measure_union hdisj hm2]
  split_ifs <;> simp

/-- **Chain rule for KL divergence on a measurable event** (`\label{lem:chain-rule}`,
`new_introduction.tex`, lines 31–37): for probability measures `R, P` on a general measurable space
and any measurable set `C`,
`klDiv R P = binaryKL R(C) P(C) + R(C) * klDiv (R[|C]) (P[|C])`
`+ R(Cᶜ) * klDiv (R[|Cᶜ]) (P[|Cᶜ])`. -/
theorem klDiv_eq_binaryKL_add_cond (R P : Measure α) [IsProbabilityMeasure R]
    [IsProbabilityMeasure P] {C : Set α} (hC : MeasurableSet C) :
    klDiv R P =
      binaryKL ⟨R.real C, measureReal_nonneg, measureReal_le_one⟩
        ⟨P.real C, measureReal_nonneg, measureReal_le_one⟩ +
      ENNReal.ofReal (R.real C) * klDiv (R[|C]) (P[|C]) +
      ENNReal.ofReal (R.real Cᶜ) * klDiv (R[|Cᶜ]) (P[|Cᶜ]) := by
  classical
  let φ : α → Bool × α := fun x ↦ (if x ∈ C then true else false, x)
  have hφ : Measurable φ :=
    Measurable.prodMk (Measurable.ite (p := (· ∈ C)) hC measurable_const measurable_const)
      measurable_id
  have hkl_map : klDiv R P = klDiv (R.map φ) (P.map φ) := by
    refine le_antisymm ?_ (klDiv_map_le R P hφ)
    have hid : (Prod.snd ∘ φ : α → α) = id := by ext x; rfl
    have h1 := klDiv_map_le (R.map φ) (P.map φ) measurable_snd
    rwa [Measure.map_map measurable_snd hφ, Measure.map_map measurable_snd hφ, hid,
      Measure.map_id, Measure.map_id] at h1
  let pR : unitInterval := ⟨R.real C, measureReal_nonneg, measureReal_le_one⟩
  let pP : unitInterval := ⟨P.real C, measureReal_nonneg, measureReal_le_one⟩
  have hmarkR : IsMarkovKernel (binaryCondKernel R hC) := isMarkovKernel_binaryCondKernel R hC
  have hmarkP : IsMarkovKernel (binaryCondKernel P hC) := isMarkovKernel_binaryCondKernel P hC
  rw [hkl_map, map_split_eq_compProd R hC, map_split_eq_compProd P hC,
    TauCeti.klDiv_compProd_eq_add_lintegral, ← binaryKL_def, lintegral_fintype, Fintype.sum_bool]
  have htrue_ber : bernoulliMeasure true false pR {true} = ENNReal.ofReal (R.real C) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem pR (measurableSet_singleton true) rfl (by simp)]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (max_eq_left pR.2.1).symm)
  have hfalse_ber : bernoulliMeasure true false pR {false} = ENNReal.ofReal (R.real Cᶜ) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem pR (measurableSet_singleton false) (by simp) rfl]
    have heq : (unitInterval.toNNReal (unitInterval.symm pR) : ℝ≥0∞) =
        ENNReal.ofReal (1 - R.real C) :=
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (max_eq_left (unitInterval.symm pR).2.1).symm)
    rw [heq, measureReal_compl_eq_one_sub hC]
  rw [htrue_ber, hfalse_ber]
  change binaryKL pR pP +
      (klDiv (binaryCondKernel R hC true) (binaryCondKernel P hC true) *
          ENNReal.ofReal (R.real C) +
        klDiv (binaryCondKernel R hC false) (binaryCondKernel P hC false) *
          ENNReal.ofReal (R.real Cᶜ)) =
    binaryKL pR pP + ENNReal.ofReal (R.real C) * klDiv (R[|C]) (P[|C]) +
      ENNReal.ofReal (R.real Cᶜ) * klDiv (R[|Cᶜ]) (P[|Cᶜ])
  by_cases hPC : P C = 0
  · by_cases hRC : R C = 0
    · have hRCc : R Cᶜ ≠ 0 := by simp [measure_compl_eq_one_sub hC, hRC]
      have hPCc : P Cᶜ ≠ 0 := by simp [measure_compl_eq_one_sub hC, hPC]
      have hRreal0 : R.real C = 0 := by simp [Measure.real, hRC]
      simp [hRreal0, binaryCondKernel, hRCc, hPCc, mul_comm]
    · have hpP0 : pP = 0 := Subtype.ext (by simp [pP, Measure.real, hPC])
      have hpRne : pR ≠ 0 := fun h ↦ hRC (by
        have h0 : R.real C = 0 := congrArg Subtype.val h
        rw [← ofReal_measureReal_eq_measure C, h0, ENNReal.ofReal_zero])
      simp [hpP0, binaryKL_zero_right, ite_eq_right hpRne]
  · by_cases hPCc : P Cᶜ = 0
    · by_cases hRCc : R Cᶜ = 0
      · have hRC : R C ≠ 0 := by
          intro h0; simp [measure_compl_eq_one_sub hC, h0] at hRCc
        have hRrealc0 : R.real Cᶜ = 0 := by simp [Measure.real, hRCc]
        simp [hRrealc0, binaryCondKernel, hRC, hPC, mul_comm]
      · have hpP1 : pP = 1 := Subtype.ext (by
          change P.real C = 1
          have h1 := measureReal_compl_eq_one_sub (μ := P) hC
          have h0 : P.real Cᶜ = 0 := by simp [Measure.real, hPCc]
          linarith)
        have hpRne : pR ≠ 1 := fun h ↦ hRCc (by
          have h1 : R.real C = 1 := congrArg Subtype.val h
          rw [← ofReal_measureReal_eq_measure Cᶜ, measureReal_compl_eq_one_sub hC, h1, sub_self,
            ENNReal.ofReal_zero])
        simp [hpP1, binaryKL_one_right, ite_eq_right hpRne]
    · have ht_eq : klDiv (binaryCondKernel R hC true) (binaryCondKernel P hC true) *
          ENNReal.ofReal (R.real C) = ENNReal.ofReal (R.real C) * klDiv (R[|C]) (P[|C]) := by
        by_cases hRC : R C = 0
        · simp [Measure.real, hRC]
        · simp [binaryCondKernel, hRC, hPC, mul_comm]
      have hf_eq : klDiv (binaryCondKernel R hC false) (binaryCondKernel P hC false) *
          ENNReal.ofReal (R.real Cᶜ) = ENNReal.ofReal (R.real Cᶜ) * klDiv (R[|Cᶜ]) (P[|Cᶜ]) := by
        by_cases hRCc : R Cᶜ = 0
        · simp [Measure.real, hRCc]
        · simp [binaryCondKernel, hRCc, hPCc, mul_comm]
      rw [ht_eq, hf_eq, add_assoc]

/-- **Real-valued chain rule for KL divergence on a measurable event** (`\label{lem:chain-rule}`):
when `klDiv R P ≠ ∞`,
`klDivReal R P = binaryKLReal R(C) P(C) + R(C) * klDivReal (R[|C]) (P[|C])`
`+ R(Cᶜ) * klDivReal (R[|Cᶜ]) (P[|Cᶜ])`. -/
theorem klDivReal_eq_binaryKLReal_add_cond (R P : Measure α) [IsProbabilityMeasure R]
    [IsProbabilityMeasure P] {C : Set α} (hC : MeasurableSet C) (hfin : klDiv R P ≠ ∞) :
    klDivReal R P =
      binaryKLReal ⟨R.real C, measureReal_nonneg, measureReal_le_one⟩
        ⟨P.real C, measureReal_nonneg, measureReal_le_one⟩ +
      R.real C * klDivReal (R[|C]) (P[|C]) +
      R.real Cᶜ * klDivReal (R[|Cᶜ]) (P[|Cᶜ]) := by
  have hchain := klDiv_eq_binaryKL_add_cond R P hC
  have hfin' := hfin
  rw [hchain] at hfin'
  obtain ⟨h01, h2⟩ := ENNReal.add_ne_top.mp hfin'
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.mp h01
  rw [klDivReal_def, hchain, ENNReal.toReal_add h01 h2, ENNReal.toReal_add h0 h1,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg,
    ENNReal.toReal_ofReal measureReal_nonneg, ← binaryKLReal_def, ← klDivReal_def,
    ← klDivReal_def]

/-- Real-valued chain rule on a finite discrete space when `P` charges every singleton. -/
theorem klDivReal_eq_binaryKLReal_add_cond_of_finite [Finite α] [MeasurableSingletonClass α]
    (R P : Measure α) [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) (C : Set α) :
    klDivReal R P =
      binaryKLReal ⟨R.real C, measureReal_nonneg, measureReal_le_one⟩
        ⟨P.real C, measureReal_nonneg, measureReal_le_one⟩ +
      R.real C * klDivReal (R[|C]) (P[|C]) +
      R.real Cᶜ * klDivReal (R[|Cᶜ]) (P[|Cᶜ]) :=
  klDivReal_eq_binaryKLReal_add_cond R P C.toFinite.measurableSet
    (klDiv_ne_top_of_forall_singleton_ne_zero R P hP)

end ChainRuleEvent

/-! ### Conditional log-weight estimators and Pythagorean equivalence (`\label{lem:eq-est}`) -/

section Estimators

variable {α : Type*} [MeasurableSpace α]

/-- Conditional expectation `E_{R|_C}[log w(x)]` of the log importance weight `w(x) = Q(x)/P(x)`. -/
noncomputable def condLogWeightExpectation (Q P R : Measure α) (C : Set α) : ℝ :=
  ∫ x, Real.log (importanceWeight Q P x) ∂(R[|C])

/-- Definitional unfolding of `condLogWeightExpectation`. -/
theorem condLogWeightExpectation_def (Q P R : Measure α) (C : Set α) :
    condLogWeightExpectation Q P R C = ∫ x, Real.log (importanceWeight Q P x) ∂(R[|C]) := by rfl

/-- First conditional KL estimator `KL(Q|_C ‖ P|_C)` (`\eqref{eq:est1}`). -/
noncomputable def klEstimatorOne (Q P : Measure α) (C : Set α) : ℝ :=
  klDivReal (Q[|C]) (P[|C])

/-- Definitional unfolding of `klEstimatorOne`. -/
theorem klEstimatorOne_def (Q P : Measure α) (C : Set α) :
    klEstimatorOne Q P C = klDivReal (Q[|C]) (P[|C]) := by rfl

/-- Second conditional KL estimator `E_{R|_C}[log w(x)] + log (P(C) / Q(C))` (`\eqref{eq:est2}`). -/
noncomputable def klEstimatorTwo (Q P R : Measure α) (C : Set α) : ℝ :=
  condLogWeightExpectation Q P R C + Real.log (P.real C / Q.real C)

/-- Definitional unfolding of `klEstimatorTwo`. -/
theorem klEstimatorTwo_def (Q P R : Measure α) (C : Set α) :
    klEstimatorTwo Q P R C = condLogWeightExpectation Q P R C + Real.log (P.real C / Q.real C) := by
  rfl

private lemma cond_real_singleton_of_mem {μ : Measure α}
    {C : Set α} (hCm : MeasurableSet C) {x : α} (hx : x ∈ C) :
    (μ[|C]).real {x} = μ.real {x} / μ.real C := by
  rw [Measure.real, cond_apply hCm, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx),
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

private lemma cond_real_singleton_of_notMem {μ : Measure α}
    {C : Set α} (hCm : MeasurableSet C) {x : α} (hx : x ∉ C) :
    (μ[|C]).real {x} = 0 := by
  have hinter : C ∩ {x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
    rw [Set.mem_inter_iff, Set.mem_singleton_iff] at hy
    exact hx (hy.2 ▸ hy.1)
  simp [Measure.real, cond_apply hCm, hinter]

private lemma cond_singleton_ne_zero_of_mem {μ : Measure α} [IsFiniteMeasure μ]
    {C : Set α} (hCm : MeasurableSet C) {x : α} (hx : x ∈ C) (hμx : 0 < μ.real {x}) :
    (μ[|C]) {x} ≠ 0 := by
  rw [cond_apply hCm, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)]
  refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ C)) fun h0 ↦ ?_
  rw [Measure.real, h0, ENNReal.toReal_zero] at hμx
  exact lt_irrefl 0 hμx

private lemma pos_of_pos_of_forall_mem_pos [Finite α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure ν] {C : Set α}
    (hμC : 0 < μ.real C) (hν : ∀ x ∈ C, 0 < ν.real {x}) :
    0 < ν.real C := by
  cases nonempty_fintype α
  by_contra! hle
  have hC0 : ν C = 0 := by
    have h0 : ν.real C = 0 := le_antisymm hle measureReal_nonneg
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top ν C)
  have hμ0 : μ C = 0 := by
    rw [← Set.Finite.coe_toFinset C.toFinite, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxC : x ∈ C := C.toFinite.mem_toFinset.mp hx
    have hνx0 : ν.real {x} = 0 := by
      have h1 : ν {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hxC) hC0
      simp [Measure.real, h1]
    exact absurd hνx0 (hν x hxC).ne'
  rw [Measure.real, hμ0, ENNReal.toReal_zero] at hμC
  exact lt_irrefl 0 hμC

private lemma sum_cond_real_singleton [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ] {C : Set α} (hμC : 0 < μ.real C) :
    ∑ x : α, (μ[|C]).real {x} = 1 := by
  have hμC_ne : μ C ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hμC; exact lt_irrefl 0 hμC
  have : IsProbabilityMeasure (μ[|C]) := cond_isProbabilityMeasure hμC_ne
  rw [← measureReal_biUnion_finset (μ := μ[|C]) (s := (Finset.univ : Finset α))
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x)]
  simp [Set.iUnion_of_singleton, probReal_univ]

private lemma condLogWeightExpectation_eq_sum [Fintype α] [MeasurableSingletonClass α]
    (Q P R : Measure α) (C : Set α) :
    condLogWeightExpectation Q P R C =
      ∑ x : α, (R[|C]).real {x} * Real.log (importanceWeight Q P x) := by
  rw [condLogWeightExpectation_def,
    integral_fintype (f := fun x ↦ Real.log (importanceWeight Q P x)) (μ := R[|C])
      Integrable.of_finite]
  rfl

private lemma klDiv_cond_ne_top_and_real_eq_sum [Fintype α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : Set α)
    (hμC : 0 < μ.real C) (hν : ∀ x ∈ C, 0 < ν.real {x}) :
    klDiv (μ[|C]) (ν[|C]) ≠ ∞ ∧
      klDivReal (μ[|C]) (ν[|C]) =
        ∑ x : α, (μ[|C]).real {x} * Real.log ((μ[|C]).real {x} / (ν[|C]).real {x}) := by
  have hCm : MeasurableSet C := C.toFinite.measurableSet
  have hνC : 0 < ν.real C := pos_of_pos_of_forall_mem_pos hμC hν
  have hμC_ne : μ C ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hμC; exact lt_irrefl 0 hμC
  have hνC_ne : ν C ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hνC; exact lt_irrefl 0 hνC
  have : IsProbabilityMeasure (μ[|C]) := cond_isProbabilityMeasure hμC_ne
  have : IsProbabilityMeasure (ν[|C]) := cond_isProbabilityMeasure hνC_ne
  have hac : μ[|C] ≪ ν[|C] := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [cond_apply hCm, mul_eq_zero] at hs
    rcases hs with hinv | hνs
    · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top ν C))
    · have hCs : C ∩ s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have hνx : ν {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hνs
        have hνx_pos := hν x hx.1
        simp [Measure.real, hνx] at hνx_pos
      rw [cond_apply hCm, hCs, measure_empty, mul_zero]
  refine ⟨klDiv_ne_top hac Integrable.of_finite, ?_⟩
  rw [klDivReal_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr (μ[|C]) (ν[|C])) (μ := μ[|C]) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxC : x ∈ C
  · simp only [smul_eq_mul]
    rw [Measure.llr_eq_log_real_div_real_singleton (μ[|C]) (ν[|C]) x
      (cond_singleton_ne_zero_of_mem hCm hxC (hν x hxC)) (measure_ne_top _ _)]
  · simp [smul_eq_mul, cond_real_singleton_of_notMem hCm hxC]

/-- Expansion of the first estimator `klEstimatorOne Q P C` (`\eqref{eq:est1}`,
`new_introduction.tex`, lines 88–91). -/
theorem klEstimatorOne_eq_condLogWeightExpectation_add_log [Finite α] [MeasurableSingletonClass α]
    (Q P : Measure α) [IsFiniteMeasure Q] [IsFiniteMeasure P] (C : Set α)
    (hQC : 0 < Q.real C) (hP : ∀ x ∈ C, 0 < P.real {x}) :
    klEstimatorOne Q P C = condLogWeightExpectation Q P Q C + Real.log (P.real C / Q.real C) := by
  cases nonempty_fintype α
  have hCm : MeasurableSet C := C.toFinite.measurableSet
  have hPC : 0 < P.real C := pos_of_pos_of_forall_mem_pos hQC hP
  rw [klEstimatorOne_def, (klDiv_cond_ne_top_and_real_eq_sum Q P C hQC hP).2,
    condLogWeightExpectation_eq_sum]
  have hsum1 : ∑ x : α, (Q[|C]).real {x} * Real.log (P.real C / Q.real C) =
      Real.log (P.real C / Q.real C) := by
    rw [← Finset.sum_mul, sum_cond_real_singleton hQC, one_mul]
  rw [← hsum1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxC : x ∈ C
  · by_cases hQx : Q.real {x} = 0
    · have hQx0 : Q {x} = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hQx
        exact hQx.resolve_right (measure_ne_top Q {x})
      have hcond0 : (Q[|C]).real {x} = 0 := by
        simp [Measure.real, cond_apply hCm,
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxC), hQx0]
      simp [hcond0]
    · have hQx_pos : 0 < Q.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hQx)
      have hPx_pos : 0 < P.real {x} := hP x hxC
      rw [cond_real_singleton_of_mem hCm hxC, cond_real_singleton_of_mem hCm hxC,
        importanceWeight_def]
      have hrat : (Q.real {x} / Q.real C) / (P.real {x} / P.real C) =
          (Q.real {x} / P.real {x}) * (P.real C / Q.real C) := by
        field_simp [hQC.ne', hPC.ne', hPx_pos.ne']
      rw [hrat, Real.log_mul (div_pos hQx_pos hPx_pos).ne' (div_pos hPC hQC).ne']
      ring
  · simp [cond_real_singleton_of_notMem hCm hxC]

/-- Decomposition of the second estimator `klEstimatorTwo Q P R C` as
`klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) (Q[|C])` (`\eqref{eq:est2.1}`,
`new_introduction.tex`, lines 100–104). -/
theorem klEstimatorTwo_eq_klDivReal_sub [Finite α] [MeasurableSingletonClass α]
    (Q P R : Measure α) [IsFiniteMeasure Q] [IsFiniteMeasure P] [IsFiniteMeasure R]
    (C : Set α) (hRC : 0 < R.real C) (hP : ∀ x ∈ C, 0 < P.real {x})
    (hQ : ∀ x ∈ C, 0 < Q.real {x}) :
    klEstimatorTwo Q P R C = klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) (Q[|C]) := by
  cases nonempty_fintype α
  have hCm : MeasurableSet C := C.toFinite.measurableSet
  have hPC : 0 < P.real C := pos_of_pos_of_forall_mem_pos hRC hP
  have hQC : 0 < Q.real C := pos_of_pos_of_forall_mem_pos hRC hQ
  rw [klEstimatorTwo_def, condLogWeightExpectation_eq_sum,
    (klDiv_cond_ne_top_and_real_eq_sum R P C hRC hP).2,
    (klDiv_cond_ne_top_and_real_eq_sum R Q C hRC hQ).2]
  have hsum1 : ∑ x : α, (R[|C]).real {x} * Real.log (P.real C / Q.real C) =
      Real.log (P.real C / Q.real C) := by
    rw [← Finset.sum_mul, sum_cond_real_singleton hRC, one_mul]
  rw [← hsum1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxC : x ∈ C
  · by_cases hRx : R.real {x} = 0
    · have hRx0 : R {x} = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hRx
        exact hRx.resolve_right (measure_ne_top R {x})
      have hcond0 : (R[|C]).real {x} = 0 := by
        simp [Measure.real, cond_apply hCm,
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxC), hRx0]
      simp [hcond0]
    · have hRx_pos : 0 < R.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hRx)
      have hPx_pos : 0 < P.real {x} := hP x hxC
      have hQx_pos : 0 < Q.real {x} := hQ x hxC
      rw [cond_real_singleton_of_mem hCm hxC, cond_real_singleton_of_mem hCm hxC,
        cond_real_singleton_of_mem hCm hxC, importanceWeight_def]
      have hrat1 : (R.real {x} / R.real C) / (P.real {x} / P.real C) =
          (R.real {x} / P.real {x}) * (P.real C / R.real C) := by
        field_simp [hRC.ne', hPC.ne', hPx_pos.ne']
      have hrat2 : (R.real {x} / R.real C) / (Q.real {x} / Q.real C) =
          (R.real {x} / Q.real {x}) * (Q.real C / R.real C) := by
        field_simp [hRC.ne', hQC.ne', hQx_pos.ne']
      rw [hrat1, hrat2, Real.log_mul (div_pos hRx_pos hPx_pos).ne' (div_pos hPC hRC).ne',
        Real.log_mul (div_pos hRx_pos hQx_pos).ne' (div_pos hQC hRC).ne',
        Real.log_div hQx_pos.ne' hPx_pos.ne', Real.log_div hRx_pos.ne' hPx_pos.ne',
        Real.log_div hRx_pos.ne' hQx_pos.ne', Real.log_div hPC.ne' hQC.ne',
        Real.log_div hPC.ne' hRC.ne', Real.log_div hQC.ne' hRC.ne']
      ring
  · simp [cond_real_singleton_of_notMem hCm hxC]

/-- **Equivalence of conditional KL estimators and the Pythagorean property** (`\label{lem:eq-est}`,
`new_introduction.tex`, lines 109–117):
1. `klEstimatorOne Q P C = klEstimatorTwo Q P R C`
2. `klDivReal (Q[|C]) (P[|C]) = klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) (Q[|C])`
3. `condLogWeightExpectation Q P R C = condLogWeightExpectation Q P Q C`. -/
theorem klEstimator_tfae [Finite α] [MeasurableSingletonClass α]
    (Q P R : Measure α) [IsFiniteMeasure Q] [IsFiniteMeasure P] [IsFiniteMeasure R]
    (C : Set α) (hRC : 0 < R.real C) (hP : ∀ x ∈ C, 0 < P.real {x})
    (hQ : ∀ x ∈ C, 0 < Q.real {x}) :
    [ klEstimatorOne Q P C = klEstimatorTwo Q P R C,
      klDivReal (Q[|C]) (P[|C]) = klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) (Q[|C]),
      condLogWeightExpectation Q P R C = condLogWeightExpectation Q P Q C ].TFAE := by
  have hQC : 0 < Q.real C := pos_of_pos_of_forall_mem_pos hRC hQ
  have h1 := klEstimatorOne_eq_condLogWeightExpectation_add_log Q P C hQC hP
  have h2 := klEstimatorTwo_eq_klDivReal_sub Q P R C hRC hP hQ
  tfae_have 1 ↔ 2 := by rw [klEstimatorOne_def, h2]
  tfae_have 1 ↔ 3 := by
    rw [h1, klEstimatorTwo_def]
    exact ⟨fun h ↦ add_right_cancel h.symm, fun h ↦ by rw [h]⟩
  tfae_finish

end Estimators

/-! ### Partition reweighting properties (`\label{lem:partition}`) -/

section PartitionReweightingLemmas

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

/-- `(R, S)`-reweighting matches `R` on every partition cell `S i` (`\label{lem:partition}`,
`newdefs.tex`, line 46). -/
theorem partitionReweighting_apply_cell_eq [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (R P : Measure α) [IsFiniteMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) (i : ι) :
    partitionReweighting S R P (S i) = R (S i) := by
  by_cases hSi_empty : S i = ∅
  · rw [hSi_empty, measure_empty, measure_empty]
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hSi_empty
    rw [partitionReweighting_def]
    refine partitionRecoveryMeasure_apply_cell S (fun j ↦ (S j).toFinite.measurableSet)
      ((isPartition_iff S).mp hS).1 R P i ?_
    exact fun hPi ↦ hP x (measure_mono_null (Set.singleton_subset_iff.mpr hx) hPi)

/-- Real-valued cell mass equality `(partitionReweighting S R P).real (S i) = R.real (S i)`
(`\label{lem:partition}`). -/
theorem partitionReweighting_real_cell_eq [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (R P : Measure α) [IsFiniteMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) (i : ι) :
    (partitionReweighting S R P).real (S i) = R.real (S i) := by
  rw [Measure.real, partitionReweighting_apply_cell_eq S hS R P hP i, Measure.real]

/-- Conditional distribution identity `(partitionReweighting S R P)[|S i] = P[|S i]` for every
cell `S i` with `R (S i) ≠ 0` (`\label{lem:partition}`, `newdefs.tex`, line 46). -/
theorem cond_partitionReweighting_eq_cond [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (R P : Measure α) [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) {i : ι} (hRi : R (S i) ≠ 0) :
    (partitionReweighting S R P)[|S i] = P[|S i] := by
  classical
  have hS_disj := ((isPartition_iff S).mp hS).1
  have hSim : MeasurableSet (S i) := (S i).toFinite.measurableSet
  ext A hA
  rw [cond_apply hSim, cond_apply hSim, partitionReweighting_apply_cell_eq S hS R P hP i,
    partitionReweighting_def,
    partitionRecoveryMeasure_apply S (fun j ↦ (S j).toFinite.measurableSet) R P (hSim.inter hA),
    Finset.sum_eq_single i]
  · have hinter : (S i ∩ A) ∩ S i = S i ∩ A := Set.inter_eq_left.mpr Set.inter_subset_left
    rw [hinter, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel hRi (measure_ne_top R (S i)), one_mul]
  · intro j _ hji
    have hinter : (S i ∩ A) ∩ S j = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      (hS_disj hji).le_bot ⟨hx.2, hx.1.1⟩
    simp [hinter]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Intersection mass formula
`(partitionReweighting S R P).real (S i ∩ C) = R.real (S i) * (P[|S i]).real C`
(`multicalibration.tex`, line 25). -/
theorem partitionReweighting_real_inter_cell [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (R P : Measure α) [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) (i : ι) (C : Set α) :
    (partitionReweighting S R P).real (S i ∩ C) = R.real (S i) * (P[|S i]).real C := by
  by_cases hRi : R (S i) = 0
  · have hQ_zero : partitionReweighting S R P (S i ∩ C) = 0 :=
      measure_mono_null Set.inter_subset_left
        ((partitionReweighting_apply_cell_eq S hS R P hP i).trans hRi)
    simp [Measure.real, hQ_zero, hRi]
  · have hSim : MeasurableSet (S i) := (S i).toFinite.measurableSet
    have hQ_cond := cond_partitionReweighting_eq_cond S hS R P hP hRi
    have hQ_apply : (partitionReweighting S R P)[|S i] C =
        (partitionReweighting S R P (S i))⁻¹ * partitionReweighting S R P (S i ∩ C) :=
      cond_apply hSim _ C
    rw [hQ_cond, partitionReweighting_apply_cell_eq S hS R P hP i] at hQ_apply
    have hmul : R (S i) * (P[|S i]) C = partitionReweighting S R P (S i ∩ C) := by
      rw [hQ_apply, ← mul_assoc,
        ENNReal.mul_inv_cancel hRi (measure_ne_top R (S i)), one_mul]
    rw [Measure.real, ← hmul, ENNReal.toReal_mul]
    rfl

private lemma measureReal_inter_partition_sum [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (μ : Measure α) [IsFiniteMeasure μ] (C : Set α) :
    μ.real C = ∑ i : ι, μ.real (S i ∩ C) := by
  have hS_disj := ((isPartition_iff S).mp hS).1
  have hunion : (⋃ i ∈ (Finset.univ : Finset ι), S i ∩ C) = C := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, _, hxC⟩ ↦ hxC, fun hxC ↦ ⟨partitionCell S hS x, mem_partitionCell S hS x, hxC⟩⟩
  conv_lhs => rw [← hunion]
  exact measureReal_biUnion_finset
    (fun i _ j _ hij ↦ (hS_disj hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun i _ ↦ (S i ∩ C).toFinite.measurableSet)

private lemma measureReal_inter_cell_eq_cond [Finite α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (S C : Set α) :
    μ.real (S ∩ C) = μ.real S * (μ[|S]).real C := by
  by_cases hS : μ S = 0
  · have hSC : μ (S ∩ C) = 0 := measure_mono_null Set.inter_subset_left hS
    simp [Measure.real, hS, hSC]
  · have hSm : MeasurableSet S := S.toFinite.measurableSet
    have hcond : μ S * (μ[|S]) C = μ (S ∩ C) := by
      rw [cond_apply hSm μ C, ← mul_assoc, ENNReal.mul_inv_cancel hS (measure_ne_top μ S), one_mul]
    rw [Measure.real, ← hcond, ENNReal.toReal_mul]
    rfl

/-- **Multiaccuracy from approximate multicalibration** (`\label{lem:exp-close}`,
`arxiv_app.tex`, lines 40–53): if `S` is `a`-approximately multicalibrated for `(P, R, Cset)`,
then `partitionReweighting S R P` is `a`-multiaccurate for `(R, Cset)`. -/
theorem isMultiaccurate_partitionReweighting [Finite α] [MeasurableSingletonClass α]
    {a : ℝ} {P R : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) {S : ι → Set α} (hS : IsPartition S) {Cset : Set (Set α)}
    (hmcab : IsApproxMulticalibratedPartition a P R S Cset) :
    IsMultiaccurate a R (partitionReweighting S R P) Cset := by
  have : IsFiniteMeasure (partitionReweighting S R P) := by
    rw [partitionReweighting_def]
    exact isFiniteMeasure_partitionRecoveryMeasure S (fun i ↦ (S i).toFinite.measurableSet) R P
  rw [isMultiaccurate_iff]
  intro C hC
  have hQC : (partitionReweighting S R P).real C = ∑ i : ι, R.real (S i) * (P[|S i]).real C := by
    rw [measureReal_inter_partition_sum S hS (partitionReweighting S R P) C]
    exact Finset.sum_congr rfl fun i _ ↦ partitionReweighting_real_inter_cell S hS R P hP i C
  have hRC : R.real C = ∑ i : ι, R.real (S i) * (R[|S i]).real C := by
    rw [measureReal_inter_partition_sum S hS R C]
    exact Finset.sum_congr rfl fun i _ ↦ measureReal_inter_cell_eq_cond R (S i) C
  rw [hQC, hRC, ← Finset.sum_sub_distrib]
  calc |∑ i : ι, (R.real (S i) * (P[|S i]).real C - R.real (S i) * (R[|S i]).real C)|
      ≤ ∑ i : ι, |R.real (S i) * (P[|S i]).real C - R.real (S i) * (R[|S i]).real C| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, R.real (S i) * |(R[|S i]).real C - (P[|S i]).real C| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm]
    _ ≤ a := (isApproxMulticalibratedPartition_iff a P R S Cset).mp hmcab C hC

/-- **Conditional statistical closeness (total-variation sum)** (`\label{lem:stat}`, proof in
`multicalibration.tex`, lines 23–41): for every `C ∈ Cset` with `0 < R.real C`,
`∑ i, |(R[|C]).real (S i) - (Q[|C]).real (S i)| ≤ 2 * a / R.real C`. -/
theorem sum_abs_cond_partitionReweighting_sub_le [Finite α] [MeasurableSingletonClass α]
    {a : ℝ} {P R : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) {S : ι → Set α} (hS : IsPartition S) {Cset : Set (Set α)}
    (hmcab : IsApproxMulticalibratedPartition a P R S Cset) {C : Set α} (hC : C ∈ Cset)
    (hRC : 0 < R.real C) :
    ∑ i : ι, |(R[|C]).real (S i) - ((partitionReweighting S R P)[|C]).real (S i)| ≤
      2 * a / R.real C := by
  let Q := partitionReweighting S R P
  have hQ_fin : IsFiniteMeasure Q := by
    dsimp [Q]; rw [partitionReweighting_def]
    exact isFiniteMeasure_partitionRecoveryMeasure S (fun i ↦ (S i).toFinite.measurableSet) R P
  have hmacc : |Q.real C - R.real C| ≤ a :=
    (isMultiaccurate_iff a R Q Cset).mp (isMultiaccurate_partitionReweighting hP hS hmcab) C hC
  by_cases hQC0 : Q.real C = 0
  · have hQ_zero : Q C = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hQC0
      exact hQC0.resolve_right (measure_ne_top Q C)
    have hQC_cond : Q[|C] = 0 := by simp [ProbabilityTheory.cond, hQ_zero]
    have hRC_le : R.real C ≤ a := by
      have := (abs_le.mp hmacc).1
      linarith
    have hsum_R : ∑ i : ι, (R[|C]).real (S i) = 1 := by
      obtain ⟨hS_disj, hS_univ⟩ := (isPartition_iff S).mp hS
      have hRC_ne : R C ≠ 0 := fun h0 ↦ by
        rw [Measure.real, h0, ENNReal.toReal_zero] at hRC; exact lt_irrefl 0 hRC
      have : IsProbabilityMeasure (R[|C]) := cond_isProbabilityMeasure hRC_ne
      rw [← measureReal_biUnion_finset (μ := R[|C]) (s := (Finset.univ : Finset ι))
        (fun i _ j _ hij ↦ hS_disj hij) (fun i _ ↦ (S i).toFinite.measurableSet)]
      simp [hS_univ, probReal_univ]
    calc ∑ i : ι, |(R[|C]).real (S i) - (Q[|C]).real (S i)|
        = ∑ i : ι, (R[|C]).real (S i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [hQC_cond, abs_of_nonneg measureReal_nonneg]
      _ = 1 := hsum_R
      _ ≤ 2 * (a / R.real C) := by
          have h1_le : 1 ≤ a / R.real C := (one_le_div hRC).mpr hRC_le
          linarith [div_nonneg (hRC.le.trans hRC_le) hRC.le]
      _ = 2 * a / R.real C := by ring
  · have hQC : 0 < Q.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hQC0)
    have hCm : MeasurableSet C := C.toFinite.measurableSet
    have hQC_sum : Q.real C = ∑ i : ι, Q.real (S i ∩ C) :=
      measureReal_inter_partition_sum S hS Q C
    have hterm : ∀ i : ι,
        |(R[|C]).real (S i) - (Q[|C]).real (S i)| ≤
          (R.real (S i) / R.real C) * |(R[|S i]).real C - (P[|S i]).real C| +
            Q.real (S i ∩ C) * (a / (Q.real C * R.real C)) := fun i ↦ by
      have hRCi : (R[|C]).real (S i) = R.real (S i) * (R[|S i]).real C / R.real C := by
        rw [Measure.real, cond_apply hCm, Set.inter_comm C (S i), ENNReal.toReal_mul,
          ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
          measureReal_inter_cell_eq_cond R (S i) C]
        ring
      have hQCi : (Q[|C]).real (S i) = R.real (S i) * (P[|S i]).real C / Q.real C := by
        rw [Measure.real, cond_apply hCm, Set.inter_comm C (S i), ENNReal.toReal_mul,
          ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
          partitionReweighting_real_inter_cell S hS R P hP i C]
        ring
      have hdiff : (R[|C]).real (S i) - (Q[|C]).real (S i) =
          (R.real (S i) / R.real C) * ((R[|S i]).real C - (P[|S i]).real C) +
            (R.real (S i) * (P[|S i]).real C) * ((R.real C)⁻¹ - (Q.real C)⁻¹) := by
        rw [hRCi, hQCi]; ring
      have hinv_diff : |(R.real C)⁻¹ - (Q.real C)⁻¹| ≤ a / (Q.real C * R.real C) := by
        have heq : (R.real C)⁻¹ - (Q.real C)⁻¹ = (Q.real C - R.real C) / (Q.real C * R.real C) := by
          field_simp [hQC.ne', hRC.ne']
        rw [heq, abs_div, abs_of_pos (mul_pos hQC hRC)]
        exact div_le_div_of_nonneg_right hmacc (mul_pos hQC hRC).le
      rw [hdiff]
      calc |(R.real (S i) / R.real C) * ((R[|S i]).real C - (P[|S i]).real C) +
              (R.real (S i) * (P[|S i]).real C) * ((R.real C)⁻¹ - (Q.real C)⁻¹)|
          ≤ |(R.real (S i) / R.real C) * ((R[|S i]).real C - (P[|S i]).real C)| +
              |(R.real (S i) * (P[|S i]).real C) * ((R.real C)⁻¹ - (Q.real C)⁻¹)| := abs_add_le _ _
        _ = (R.real (S i) / R.real C) * |(R[|S i]).real C - (P[|S i]).real C| +
              (R.real (S i) * (P[|S i]).real C) * |(R.real C)⁻¹ - (Q.real C)⁻¹| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg measureReal_nonneg hRC.le),
              abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
        _ ≤ (R.real (S i) / R.real C) * |(R[|S i]).real C - (P[|S i]).real C| +
              Q.real (S i ∩ C) * (a / (Q.real C * R.real C)) := by
            have h1 : (R.real (S i) * (P[|S i]).real C) * |(R.real C)⁻¹ - (Q.real C)⁻¹| ≤
                Q.real (S i ∩ C) * (a / (Q.real C * R.real C)) := by
              have hcell : R.real (S i) * (P[|S i]).real C = Q.real (S i ∩ C) :=
                (partitionReweighting_real_inter_cell S hS R P hP i C).symm
              rw [hcell]
              exact mul_le_mul_of_nonneg_left hinv_diff measureReal_nonneg
            linarith
    calc ∑ i : ι, |(R[|C]).real (S i) - (Q[|C]).real (S i)|
        ≤ ∑ i : ι, ((R.real (S i) / R.real C) * |(R[|S i]).real C - (P[|S i]).real C| +
            Q.real (S i ∩ C) * (a / (Q.real C * R.real C))) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : ι, R.real (S i) * |(R[|S i]).real C - (P[|S i]).real C|) / R.real C +
            (∑ i : ι, Q.real (S i ∩ C)) * (a / (Q.real C * R.real C)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_div]
          refine congrArg₂ (· + ·) ?_ rfl
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ a / R.real C + Q.real C * (a / (Q.real C * R.real C)) := by
          have h1 : (∑ i : ι, R.real (S i) * |(R[|S i]).real C - (P[|S i]).real C|) / R.real C ≤
              a / R.real C :=
            div_le_div_of_nonneg_right
              ((isApproxMulticalibratedPartition_iff a P R S Cset).mp hmcab C hC) hRC.le
          have h2 : ∑ i : ι, Q.real (S i ∩ C) = Q.real C := hQC_sum.symm
          rw [h2]
          linarith
      _ = 2 * a / R.real C := by
          field_simp [hQC.ne', hRC.ne']; ring

/-- **Conditional statistical closeness (outer-absolute-value Eq. `(19)`)** (`\label{lem:stat}`,
`multicalibration.tex`, line 20):
`|\sum_{i \in [m]} (R|_C(S_i) - Q|_C(S_i))| \le 2\alpha / R(C)`. -/
theorem abs_sum_cond_partitionReweighting_sub_le [Finite α] [MeasurableSingletonClass α]
    {a : ℝ} {P R : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) {S : ι → Set α} (hS : IsPartition S) {Cset : Set (Set α)}
    (hmcab : IsApproxMulticalibratedPartition a P R S Cset) {C : Set α} (hC : C ∈ Cset)
    (hRC : 0 < R.real C) :
    |∑ i : ι, ((R[|C]).real (S i) - ((partitionReweighting S R P)[|C]).real (S i))| ≤
      2 * a / R.real C :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_abs_cond_partitionReweighting_sub_le hP hS hmcab hC hRC)

private lemma cond_partitionReweighting_pos_of_mem_pos [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (R P : Measure α) [IsFiniteMeasure P]
    (hP : ∀ x : α, 0 < P.real {x}) (hR : ∀ i : ι, (S i).Nonempty → 0 < R.real (S i)) (x : α) :
    0 < (partitionReweighting S R P).real {x} := by
  have hPne : ∀ y : α, P.real {y} ≠ 0 := fun y ↦ (hP y).ne'
  set i := partitionCell S hS x
  have hx : x ∈ S i := mem_partitionCell S hS x
  rw [partitionReweighting_real_singleton S hS R P hx]
  have hPSi : 0 < P.real (S i) :=
    lt_of_lt_of_le (hP x) (measureReal_mono (Set.singleton_subset_iff.mpr hx))
  exact mul_pos (div_pos (hR i ⟨x, hx⟩) hPSi) (hP x)

/-- **Approximate Pythagorean property for partition reweighting** (`\label{lem:pyth}`,
`multicalibration.tex`, lines 45–69): for every `C ∈ Cset` with `0 < R.real C`,
`|klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) (Q[|C]) - klDivReal (Q[|C]) (P[|C])| ≤
  (2 * a / R.real C) * Real.log (symmSupNormReal (importanceWeight Q P))`. -/
theorem abs_cond_pythagorean_partitionReweighting_le [Fintype α] [MeasurableSingletonClass α]
    {a : ℝ} {P R : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, 0 < P.real {x}) {S : ι → Set α} (hS : IsPartition S)
    (hR : ∀ i : ι, (S i).Nonempty → 0 < R.real (S i))
    {Cset : Set (Set α)} (hmcab : IsApproxMulticalibratedPartition a P R S Cset)
    {C : Set α} (hC : C ∈ Cset) (hRC : 0 < R.real C) :
    |klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) ((partitionReweighting S R P)[|C]) -
      klDivReal ((partitionReweighting S R P)[|C]) (P[|C])| ≤
      (2 * a / R.real C) *
        Real.log (symmSupNormReal (importanceWeight (partitionReweighting S R P) P)) := by
  classical
  let Q := partitionReweighting S R P
  have hS_disj := ((isPartition_iff S).mp hS).1
  have hPne : ∀ x : α, P.real {x} ≠ 0 := fun x ↦ (hP x).ne'
  have hPne' : ∀ x : α, P {x} ≠ 0 := fun x h0 ↦ by
    have := hP x; simp [Measure.real, h0] at this
  have hQ_fin : IsFiniteMeasure Q := by
    dsimp [Q]; rw [partitionReweighting_def]
    exact isFiniteMeasure_partitionRecoveryMeasure S (fun i ↦ (S i).toFinite.measurableSet) R P
  have hQ_pos : ∀ x : α, 0 < Q.real {x} :=
    cond_partitionReweighting_pos_of_mem_pos S hS R P hP hR
  have hQC : 0 < Q.real C := pos_of_pos_of_forall_mem_pos hRC fun x _ ↦ hQ_pos x
  have hest1 := klEstimatorOne_eq_condLogWeightExpectation_add_log Q P C hQC
    (fun x _ ↦ hP x)
  have hest2 := klEstimatorTwo_eq_klDivReal_sub Q P R C hRC
    (fun x _ ↦ hP x) (fun x _ ↦ hQ_pos x)
  have hdiff : klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) (Q[|C]) - klDivReal (Q[|C]) (P[|C]) =
      condLogWeightExpectation Q P R C - condLogWeightExpectation Q P Q C := by
    rw [← hest2, ← klEstimatorOne_def, hest1, klEstimatorTwo_def]
    ring
  rw [hdiff]
  let c : ι → ℝ := fun i ↦ Real.log (R.real (S i) / P.real (S i))
  have hcell_sum : ∀ μ : Measure α, [IsFiniteMeasure μ] →
      condLogWeightExpectation Q P μ C = ∑ i : ι, (μ[|C]).real (S i) * c i := fun μ _ ↦ by
    rw [condLogWeightExpectation_eq_sum]
    have hsplit : ∀ i : ι, (μ[|C]).real (S i) * c i =
        ∑ x ∈ (S i ∩ C).toFinite.toFinset,
          (μ[|C]).real {x} * Real.log (importanceWeight Q P x) := by
      intro i
      have hunion : (⋃ x ∈ (S i ∩ C).toFinite.toFinset, ({x} : Set α)) = S i ∩ C := by
        ext x; simp
      have hμ_Si : (μ[|C]).real (S i) = ∑ x ∈ (S i ∩ C).toFinite.toFinset, (μ[|C]).real {x} := by
        have hcond_eq : (μ[|C]) (S i) = (μ[|C]) (S i ∩ C) := by
          rw [cond_apply C.toFinite.measurableSet, cond_apply C.toFinite.measurableSet,
            Set.inter_comm C (S i), Set.inter_eq_right.mpr Set.inter_subset_right]
        rw [Measure.real, hcond_eq, ← Measure.real]
        conv_lhs => rw [← hunion]
        exact measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun x _ ↦ measurableSet_singleton x)
      rw [hμ_Si, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxSi : x ∈ S i := ((S i ∩ C).toFinite.mem_toFinset.mp hx).1
      rw [importanceWeight_partitionReweighting_of_mem S hS R P hPne hxSi]
    have hpart_sum :
        (∑ i : ι, ∑ x ∈ (S i ∩ C).toFinite.toFinset,
          (μ[|C]).real {x} * Real.log (importanceWeight Q P x)) =
          ∑ x : α, (μ[|C]).real {x} * Real.log (importanceWeight Q P x) := by
      have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
          (fun i ↦ (S i ∩ C).toFinite.toFinset) := fun i _ j _ hij ↦
        Finset.disjoint_left.mpr fun x hxi hxj ↦
          (hS_disj hij).le_bot ⟨((S i ∩ C).toFinite.mem_toFinset.mp hxi).1,
            ((S j ∩ C).toFinite.mem_toFinset.mp hxj).1⟩
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx_not ↦ ?_
      have hx_notC : x ∉ C := fun hxC ↦ hx_not (Finset.mem_biUnion.mpr
        ⟨partitionCell S hS x, Finset.mem_univ _,
          (S (partitionCell S hS x) ∩ C).toFinite.mem_toFinset.mpr
            ⟨mem_partitionCell S hS x, hxC⟩⟩)
      simp [cond_real_singleton_of_notMem C.toFinite.measurableSet hx_notC]
    simp_rw [hsplit]
    exact hpart_sum.symm
  rw [hcell_sum R, hcell_sum Q, ← Finset.sum_sub_distrib]
  have hc_le : ∀ i : ι, (R[|C]).real (S i) ≠ (Q[|C]).real (S i) →
      |c i| ≤ Real.log (symmSupNormReal (importanceWeight Q P)) := fun i hne ↦ by
    have hSi_ne : (S i).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hne
    obtain ⟨x, hx⟩ := hSi_ne
    have hw_eq : importanceWeight Q P x = R.real (S i) / P.real (S i) :=
      importanceWeight_partitionReweighting_of_mem S hS R P hPne hx
    have hlog_eq : c i = Real.log (importanceWeight Q P x) := by simp [c, hw_eq]
    rw [hlog_eq]
    exact abs_log_le_log_symmSupNormReal (importanceWeight_pos (hQ_pos x) (hP x))
  calc |∑ i : ι, ((R[|C]).real (S i) * c i - (Q[|C]).real (S i) * c i)|
      ≤ ∑ i : ι, |(R[|C]).real (S i) * c i - (Q[|C]).real (S i) * c i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |(R[|C]).real (S i) - (Q[|C]).real (S i)| * |c i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sub_mul, abs_mul]
    _ ≤ ∑ i : ι, |(R[|C]).real (S i) - (Q[|C]).real (S i)| *
          Real.log (symmSupNormReal (importanceWeight Q P)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases eq_or_ne ((R[|C]).real (S i)) ((Q[|C]).real (S i)) with heq | hne
        · simp [heq]
        · exact mul_le_mul_of_nonneg_left (hc_le i hne) (abs_nonneg _)
    _ = (∑ i : ι, |(R[|C]).real (S i) - (Q[|C]).real (S i)|) *
          Real.log (symmSupNormReal (importanceWeight Q P)) := by
        rw [← Finset.sum_mul]
    _ ≤ (2 * a / R.real C) * Real.log (symmSupNormReal (importanceWeight Q P)) := by
        obtain ⟨x₀⟩ : Nonempty α := by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          have hC0 : C = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ IsEmpty.false x
          subst hC0
          simp at hRC
        have hlog_nn : 0 ≤ Real.log (symmSupNormReal (importanceWeight Q P)) :=
          Real.log_nonneg
            (one_le_symmSupNormReal_of_pos (importanceWeight_pos (hQ_pos x₀) (hP x₀)))
        dsimp only [Q]
        exact mul_le_mul_of_nonneg_right
          (sum_abs_cond_partitionReweighting_sub_le hPne' hS hmcab hC hRC) hlog_nn

/-- **Main theorem: multi-group attribution from approximate multicalibration**
(`\label{thm:att-mcab}`, `multicalibration.tex`, lines 6–9):
if `S` is `a`-approximately multicalibrated for `(P, R, Cset)`, then
`Q = partitionReweighting S R P` satisfies `(a, 2 * a * log ‖w‖_∞)` multi-group attribution
for `(P, R, Cset)`. -/
theorem isApproxMultiGroupAttribution_partitionReweighting [Fintype α] [MeasurableSingletonClass α]
    {a : ℝ} {P R : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, 0 < P.real {x}) {S : ι → Set α} (hS : IsPartition S)
    (hR : ∀ i : ι, (S i).Nonempty → 0 < R.real (S i))
    {Cset : Set (Set α)} (hmcab : IsApproxMulticalibratedPartition a P R S Cset) :
    IsApproxMultiGroupAttribution a
      (2 * a * Real.log (symmSupNormReal (importanceWeight (partitionReweighting S R P) P)))
      P R (partitionReweighting S R P) Cset := by
  let Q := partitionReweighting S R P
  have hPne' : ∀ x : α, P {x} ≠ 0 := fun x h0 ↦ by
    have := hP x; simp [Measure.real, h0] at this
  have hQ_fin : IsFiniteMeasure Q := by
    dsimp [Q]; rw [partitionReweighting_def]
    exact isFiniteMeasure_partitionRecoveryMeasure S (fun i ↦ (S i).toFinite.measurableSet) R P
  have hQ_pos : ∀ x : α, 0 < Q.real {x} :=
    cond_partitionReweighting_pos_of_mem_pos S hS R P hP hR
  have hmacc := (isMultiaccurate_iff a R Q Cset).mp
    (isMultiaccurate_partitionReweighting hPne' hS hmcab)
  rw [isApproxMultiGroupAttribution_iff]
  intro C hC
  refine ⟨hmacc C hC, fun hRC ↦ ?_⟩
  have hQC : 0 < Q.real C := pos_of_pos_of_forall_mem_pos hRC fun x _ ↦ hQ_pos x
  have hRQ_fin : klDiv (R[|C]) (Q[|C]) ≠ ∞ :=
    (klDiv_cond_ne_top_and_real_eq_sum R Q C hRC fun x _ ↦ hQ_pos x).1
  refine ⟨hQC, hRQ_fin, ?_⟩
  have hpyth := abs_cond_pythagorean_partitionReweighting_le hP hS hR hmcab hC hRC
  have habs_comm :
      |klDivReal (R[|C]) (Q[|C]) + klDivReal (Q[|C]) (P[|C]) - klDivReal (R[|C]) (P[|C])| =
        |klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) (Q[|C]) - klDivReal (Q[|C]) (P[|C])| := by
    rw [abs_sub_comm]
    congr 1; ring
  rw [habs_comm, show 2 * a * Real.log (symmSupNormReal (importanceWeight Q P)) / R.real C =
      (2 * a / R.real C) * Real.log (symmSupNormReal (importanceWeight Q P)) by ring]
  exact hpyth

end PartitionReweightingLemmas

/-! ### Sandwiching bounds from multi-group attribution (`\label{cor:sandwich}`) -/

section SandwichBounds

variable {α : Type*} [MeasurableSpace α]

private lemma condLogWeightExpectation_eq_klDivReal_sub_add_log [Finite α]
    [MeasurableSingletonClass α] (Q P R : Measure α) [IsFiniteMeasure Q] [IsFiniteMeasure P]
    [IsFiniteMeasure R] (C : Set α) (hRC : 0 < R.real C) (hP : ∀ x ∈ C, 0 < P.real {x})
    (hQ : ∀ x ∈ C, 0 < Q.real {x}) :
    condLogWeightExpectation Q P R C =
      klDivReal (R[|C]) (P[|C]) - klDivReal (R[|C]) (Q[|C]) + Real.log (Q.real C / P.real C) := by
  have hPC : 0 < P.real C := pos_of_pos_of_forall_mem_pos hRC hP
  have hQC : 0 < Q.real C := pos_of_pos_of_forall_mem_pos hRC hQ
  have h2 := klEstimatorTwo_eq_klDivReal_sub Q P R C hRC hP hQ
  rw [klEstimatorTwo_def] at h2
  have hlog : Real.log (Q.real C / P.real C) = -Real.log (P.real C / Q.real C) := by
    rw [← Real.log_inv, inv_div]
  linarith

private lemma condLogWeightExpectation_self_eq [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure R]
    (C : Set α) (hRC : 0 < R.real C) (hP : ∀ x ∈ C, 0 < P.real {x}) :
    condLogWeightExpectation R P R C =
      klDivReal (R[|C]) (P[|C]) + Real.log (R.real C / P.real C) := by
  cases nonempty_fintype α
  have hCm : MeasurableSet C := C.toFinite.measurableSet
  have hPC : 0 < P.real C := pos_of_pos_of_forall_mem_pos hRC hP
  rw [condLogWeightExpectation_eq_sum,
    (klDiv_cond_ne_top_and_real_eq_sum R P C hRC hP).2]
  have hsum1 : ∑ x : α, (R[|C]).real {x} * Real.log (R.real C / P.real C) =
      Real.log (R.real C / P.real C) := by
    rw [← Finset.sum_mul, sum_cond_real_singleton hRC, one_mul]
  rw [← hsum1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxC : x ∈ C
  · by_cases hRx : R.real {x} = 0
    · have hRx0 : R {x} = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hRx
        exact hRx.resolve_right (measure_ne_top R {x})
      have hcond0 : (R[|C]).real {x} = 0 := by
        simp [Measure.real, cond_apply hCm,
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxC), hRx0]
      simp [hcond0]
    · have hRx_pos : 0 < R.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hRx)
      have hPx_pos : 0 < P.real {x} := hP x hxC
      rw [cond_real_singleton_of_mem hCm hxC, cond_real_singleton_of_mem hCm hxC,
        importanceWeight_def]
      have hrat : (R.real {x} / R.real C) / (P.real {x} / P.real C) =
          (R.real {x} / P.real {x}) / (R.real C / P.real C) := by
        field_simp [hRC.ne', hPC.ne', hPx_pos.ne']
      rw [hrat, Real.log_div (div_pos hRx_pos hPx_pos).ne' (div_pos hRC hPC).ne']
      ring
  · simp [cond_real_singleton_of_notMem hCm hxC]

/-- **Upper sandwiching bound from multiaccuracy alone** (`overview.tex`, line 26;
`multicalibration.tex`, lines 106–113): if `Q` is `a`-multiaccurate for `(R, Cset)`, then for every
`C ∈ Cset` with `0 < R.real C`,
`E_{R|_C}[log w(x)] ≤ E_{R|_C}[log w^*(x)] + a / R(C)`. -/
theorem condLogWeightExpectation_le_of_isMultiaccurate [Finite α] [MeasurableSingletonClass α]
    {a : ℝ} {P R Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure Q]
    {Cset : Set (Set α)} (hmacc : IsMultiaccurate a R Q Cset) {C : Set α} (hC : C ∈ Cset)
    (hRC : 0 < R.real C) (hP : ∀ x ∈ C, 0 < P.real {x}) (hQ : ∀ x ∈ C, 0 < Q.real {x}) :
    condLogWeightExpectation Q P R C ≤ condLogWeightExpectation R P R C + a / R.real C := by
  have hPC : 0 < P.real C := pos_of_pos_of_forall_mem_pos hRC hP
  have hQC : 0 < Q.real C := pos_of_pos_of_forall_mem_pos hRC hQ
  have hidQ := condLogWeightExpectation_eq_klDivReal_sub_add_log Q P R C hRC hP hQ
  have hidR := condLogWeightExpectation_self_eq P R C hRC hP
  have hRQ_nn : 0 ≤ klDivReal (R[|C]) (Q[|C]) := klDivReal_nonneg _ _
  have hlog_split : Real.log (Q.real C / P.real C) =
      Real.log (R.real C / P.real C) + Real.log (Q.real C / R.real C) := by
    rw [← Real.log_mul (div_pos hRC hPC).ne' (div_pos hQC hRC).ne']
    congr 1
    field_simp [hRC.ne', hPC.ne']
  have hlog_ub : Real.log (Q.real C / R.real C) ≤ a / R.real C := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hQC hRC)
    have h2 : Q.real C / R.real C - 1 = (Q.real C - R.real C) / R.real C := by
      field_simp [hRC.ne']
    have hacc := (isMultiaccurate_iff a R Q Cset).mp hmacc C hC
    have h3 : (Q.real C - R.real C) / R.real C ≤ a / R.real C :=
      div_le_div_of_nonneg_right (abs_le.mp hacc).2 hRC.le
    linarith
  linarith

/-- **Lower sandwiching bound from approximate multi-group attribution**
(`multicalibration.tex`, lines 115–134): if `Q` satisfies `(a, b)` multi-group attribution for
`(P, R, Cset)` with `0 ≤ a`, then for every `C ∈ Cset` with `a < R.real C`,
`log (R(C) / P(C)) - b / R(C) - a / (R(C) - a) ≤ E_{R|_C}[log w(x)]`. -/
theorem le_condLogWeightExpectation_of_isApproxMultiGroupAttribution [Finite α]
    [MeasurableSingletonClass α] {a b : ℝ} (ha : 0 ≤ a) {P R Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure Q]
    {Cset : Set (Set α)} (hattr : IsApproxMultiGroupAttribution a b P R Q Cset)
    {C : Set α} (hC : C ∈ Cset) (hRC : a < R.real C) (hP : ∀ x ∈ C, 0 < P.real {x})
    (hQ : ∀ x ∈ C, 0 < Q.real {x}) :
    Real.log (R.real C / P.real C) - b / R.real C - a / (R.real C - a) ≤
      condLogWeightExpectation Q P R C := by
  have hRC_pos : 0 < R.real C := ha.trans_lt hRC
  have hPC : 0 < P.real C := pos_of_pos_of_forall_mem_pos hRC_pos hP
  have hQC : 0 < Q.real C := pos_of_pos_of_forall_mem_pos hRC_pos hQ
  have hidQ := condLogWeightExpectation_eq_klDivReal_sub_add_log Q P R C hRC_pos hP hQ
  have h_imp := klDivReal_cond_target_le_of_isApproxMultiGroupAttribution hattr hC hRC_pos
  have hlog_split : Real.log (Q.real C / P.real C) =
      Real.log (R.real C / P.real C) + Real.log (Q.real C / R.real C) := by
    rw [← Real.log_mul (div_pos hRC_pos hPC).ne' (div_pos hQC hRC_pos).ne']
    congr 1
    field_simp [hRC_pos.ne', hPC.ne']
  have hQR_diff : R.real C - a ≤ Q.real C := by
    have := (abs_le.mp ((isApproxMultiGroupAttribution_iff a b P R Q Cset).mp hattr C hC).1).1
    linarith
  have hsub_pos : 0 < R.real C - a := sub_pos.mpr hRC
  have hlog_lb : -(a / (R.real C - a)) ≤ Real.log (Q.real C / R.real C) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hRC_pos hQC)
    have hlog_inv : Real.log (R.real C / Q.real C) = -Real.log (Q.real C / R.real C) := by
      rw [← Real.log_inv, inv_div]
    have h2 : R.real C / Q.real C - 1 = (R.real C - Q.real C) / Q.real C := by
      field_simp [hQC.ne']
    have h3 : (R.real C - Q.real C) / Q.real C ≤ a / (R.real C - a) := by
      calc (R.real C - Q.real C) / Q.real C
          ≤ a / Q.real C := div_le_div_of_nonneg_right (by linarith) hQC.le
        _ ≤ a / (R.real C - a) := div_le_div_of_nonneg_left ha hsub_pos hQR_diff
    linarith
  linarith

/-- **Sandwiching bounds from multi-group attribution** (`\label{cor:sandwich}`,
`multicalibration.tex`, lines 81–87): if `Q` satisfies `(a, b)` multi-group attribution for
`(P, R, Cset)` with `0 ≤ a`, then for every `C ∈ Cset` with `a < R.real C`,
`log (R(C) / P(C)) - b / R(C) - a / (R(C) - a) ≤ E_{R|_C}[log w(x)]` and
`E_{R|_C}[log w(x)] ≤ E_{R|_C}[log w^*(x)] + a / R(C)`. -/
theorem condLogWeightExpectation_sandwich [Finite α] [MeasurableSingletonClass α]
    {a b : ℝ} (ha : 0 ≤ a) {P R Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure Q]
    {Cset : Set (Set α)} (hattr : IsApproxMultiGroupAttribution a b P R Q Cset)
    {C : Set α} (hC : C ∈ Cset) (hRC : a < R.real C) (hP : ∀ x ∈ C, 0 < P.real {x})
    (hQ : ∀ x ∈ C, 0 < Q.real {x}) :
    Real.log (R.real C / P.real C) - b / R.real C - a / (R.real C - a) ≤
      condLogWeightExpectation Q P R C ∧
    condLogWeightExpectation Q P R C ≤
      condLogWeightExpectation R P R C + a / R.real C :=
  ⟨le_condLogWeightExpectation_of_isApproxMultiGroupAttribution ha hattr hC hRC hP hQ,
    condLogWeightExpectation_le_of_isMultiaccurate
      (isMultiaccurate_of_isApproxMultiGroupAttribution hattr) hC (ha.trans_lt hRC) hP hQ⟩

/-- **Exact sandwiching bounds** (`\eqref{eq:our-sandwich}`, `overview.tex`, lines 20–24):
if `Q` satisfies exact multi-group attribution for `(P, R, Cset)`, then for every `C ∈ Cset`
with `0 < R.real C`,
`log (R(C) / P(C)) ≤ E_{R|_C}[log w(x)] ≤ E_{R|_C}[log w^*(x)]`. -/
theorem condLogWeightExpectation_exact_sandwich [Finite α] [MeasurableSingletonClass α]
    {P R Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure Q]
    {Cset : Set (Set α)} (hattr : IsMultiGroupAttribution P R Q Cset)
    {C : Set α} (hC : C ∈ Cset) (hRC : 0 < R.real C) (hP : ∀ x ∈ C, 0 < P.real {x})
    (hQ : ∀ x ∈ C, 0 < Q.real {x}) :
    Real.log (R.real C / P.real C) ≤ condLogWeightExpectation Q P R C ∧
      condLogWeightExpectation Q P R C ≤ condLogWeightExpectation R P R C := by
  cases nonempty_fintype α
  have hPC : 0 < P.real C := pos_of_pos_of_forall_mem_pos hRC hP
  have hQC : 0 < Q.real C := pos_of_pos_of_forall_mem_pos hRC hQ
  have hQR : Q.real C = R.real C := ((isMultiGroupAttribution_iff P R Q Cset).mp hattr C hC).1
  have hidQ := condLogWeightExpectation_eq_klDivReal_sub_add_log Q P R C hRC hP hQ
  have hidR := condLogWeightExpectation_self_eq P R C hRC hP
  have hRP_fin : klDiv (R[|C]) (P[|C]) ≠ ∞ :=
    (klDiv_cond_ne_top_and_real_eq_sum R P C hRC hP).1
  have himp := klDivReal_cond_target_le_of_isMultiGroupAttribution hattr hC hRP_fin
  have hRQ_nn : 0 ≤ klDivReal (R[|C]) (Q[|C]) := klDivReal_nonneg _ _
  rw [hQR] at hidQ
  exact ⟨by linarith, by linarith⟩

end SandwichBounds

end Papers.arxiv_2202_13576
