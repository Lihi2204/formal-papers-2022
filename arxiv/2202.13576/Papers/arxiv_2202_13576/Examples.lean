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

import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Disjoint-Support Mixture Construction for Ground-Truth KL Benchmarks

This module formalizes the disjoint-support mixture construction used in the experimental
benchmark of Section 6 of Parikshit Gopalan, Nina Narodytska, Omer Reingold, Vatsal Sharan, and
Udi Wieder, *"KL Divergence Estimation with Multi-group Attribution"* (`arXiv:2202.13576v1`):

1. **Finite weighted measures**: `Papers.arxiv_2202_13576.weightedMeasure`, constructing a measure
   from a nonnegative weight function on a finite discrete space, together with its singleton
   evaluation and probability-measure API.
2. **Disjoint-support mixtures** (`experiments.tex`, line 124): `disjointMixtureP`
   (`P_δ = δ μ_even + (1 - δ) μ_odd`) and `Papers.arxiv_2202_13576.disjointMixtureR`
   (`R_δ = (1 - δ) μ_even + δ μ_odd`), together with their probability measure instances.
3. **Closed-form KL divergence identity** (`experiments.tex`, line 124): when `μ_even` and
   `μ_odd` are supported on disjoint sets `E` and `Eᶜ` and `0 < δ < 1`,
   `klDivReal (disjointMixtureR μ_even μ_odd δ) (disjointMixtureP μ_even μ_odd δ)` equals
   `binaryKLReal (unitInterval.symm δ) δ` (`Papers.arxiv_2202_13576.klDivReal_disjoint_mixture`),
   instantiated on even and odd digits in `Fin 10`
   (`Papers.arxiv_2202_13576.digitParityKL_eq_binaryKLReal`).

## Main declarations

* `Papers.arxiv_2202_13576.weightedMeasure`, `Papers.arxiv_2202_13576.weightedMeasure_singleton`,
  `Papers.arxiv_2202_13576.weightedMeasure_real_singleton`,
  `Papers.arxiv_2202_13576.isProbabilityMeasure_weightedMeasure`
* `Papers.arxiv_2202_13576.disjointMixtureP`, `Papers.arxiv_2202_13576.disjointMixtureR`
* `Papers.arxiv_2202_13576.klDivReal_disjoint_mixture`
* `Papers.arxiv_2202_13576.digitParityKL_eq_binaryKLReal`

## Source correspondence

* `experiments.tex`: disjoint-support MNIST parity mixture
  identity `KL(R_δ ‖ P_δ) = d(δ, 1 - δ)` (line 124).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2202_13576

section WeightedMeasures

/-- Measure on a discrete measurable space defined by a real-valued weight function `w` with
respect to counting measure. -/
noncomputable def weightedMeasure {α : Type*} [MeasurableSpace α] (w : α → ℝ) : Measure α :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (w x)

/-- Definitional unfolding of `weightedMeasure`. -/
theorem weightedMeasure_def {α : Type*} [MeasurableSpace α] (w : α → ℝ) :
    weightedMeasure w = Measure.count.withDensity fun x ↦ ENNReal.ofReal (w x) := by
  rfl

/-- Singleton measure under `weightedMeasure w`. -/
@[simp, grind =]
theorem weightedMeasure_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ) (x : α) :
    weightedMeasure w {x} = ENNReal.ofReal (w x) := by
  rw [weightedMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one]

/-- Real-valued singleton mass under `weightedMeasure w` when `0 ≤ w x`. -/
theorem weightedMeasure_real_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ) {x : α} (hw : 0 ≤ w x) :
    (weightedMeasure w).real {x} = w x := by
  simp [Measure.real, weightedMeasure_singleton, ENNReal.toReal_ofReal hw]

/-- `weightedMeasure w` is a probability measure on a finite discrete space when `w ≥ 0` and
`∑ x, w x = 1`. -/
theorem isProbabilityMeasure_weightedMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x : α, w x = 1) :
    IsProbabilityMeasure (weightedMeasure w) where
  measure_univ := by
    rw [weightedMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_fintype]
    simp only [Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw_nn x), hw_sum, ENNReal.ofReal_one]

end WeightedMeasures

section DisjointSupportMixtures

/-- Mixture distribution `P_δ = δ μ_even + (1 - δ) μ_odd` (`experiments.tex`, line 124). -/
noncomputable def disjointMixtureP {α : Type*} [MeasurableSpace α]
    (μ_even μ_odd : Measure α) (δ : unitInterval) : Measure α :=
  ENNReal.ofReal (δ : ℝ) • μ_even + ENNReal.ofReal (1 - (δ : ℝ)) • μ_odd

/-- Swapped mixture distribution `R_δ = (1 - δ) μ_even + δ μ_odd` (`experiments.tex`, line 124). -/
noncomputable def disjointMixtureR {α : Type*} [MeasurableSpace α]
    (μ_even μ_odd : Measure α) (δ : unitInterval) : Measure α :=
  ENNReal.ofReal (1 - (δ : ℝ)) • μ_even + ENNReal.ofReal (δ : ℝ) • μ_odd

/-- Definitional unfolding of `disjointMixtureP`. -/
theorem disjointMixtureP_def {α : Type*} [MeasurableSpace α]
    (μ_even μ_odd : Measure α) (δ : unitInterval) :
    disjointMixtureP μ_even μ_odd δ =
      ENNReal.ofReal (δ : ℝ) • μ_even + ENNReal.ofReal (1 - (δ : ℝ)) • μ_odd := by
  rfl

/-- Definitional unfolding of `disjointMixtureR`. -/
theorem disjointMixtureR_def {α : Type*} [MeasurableSpace α]
    (μ_even μ_odd : Measure α) (δ : unitInterval) :
    disjointMixtureR μ_even μ_odd δ =
      ENNReal.ofReal (1 - (δ : ℝ)) • μ_even + ENNReal.ofReal (δ : ℝ) • μ_odd := by
  rfl

/-- `disjointMixtureP μ_even μ_odd δ` is a probability measure. -/
instance isProbabilityMeasure_disjointMixtureP {α : Type*} [MeasurableSpace α]
    (μ_even μ_odd : Measure α) [IsProbabilityMeasure μ_even] [IsProbabilityMeasure μ_odd]
    (δ : unitInterval) :
    IsProbabilityMeasure (disjointMixtureP μ_even μ_odd δ) where
  measure_univ := by
    have h0 : 0 ≤ (δ : ℝ) := δ.2.1
    have h1 : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.2.2
    simp only [disjointMixtureP, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h0 h1, add_sub_cancel, ENNReal.ofReal_one]

/-- `disjointMixtureR μ_even μ_odd δ` is a probability measure. -/
instance isProbabilityMeasure_disjointMixtureR {α : Type*} [MeasurableSpace α]
    (μ_even μ_odd : Measure α) [IsProbabilityMeasure μ_even] [IsProbabilityMeasure μ_odd]
    (δ : unitInterval) :
    IsProbabilityMeasure (disjointMixtureR μ_even μ_odd δ) where
  measure_univ := by
    have h0 : 0 ≤ (δ : ℝ) := δ.2.1
    have h1 : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.2.2
    simp only [disjointMixtureR, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1 h0, sub_add_cancel, ENNReal.ofReal_one]

/-- **Disjoint-support mixture KL identity** (`experiments.tex`, line 124):
if `μ_even Eᶜ = 0` and `μ_odd E = 0`, then for any `δ ∈ (0, 1)`,
`klDivReal (disjointMixtureR μ_even μ_odd δ) (disjointMixtureP μ_even μ_odd δ)` equals
`binaryKLReal (unitInterval.symm δ) δ`. -/
theorem klDivReal_disjoint_mixture {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ_even μ_odd : Measure α)
    [IsProbabilityMeasure μ_even] [IsProbabilityMeasure μ_odd]
    {E : Set α} (h_even : μ_even Eᶜ = 0) (h_odd : μ_odd E = 0)
    {δ : unitInterval} (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) :
    klDivReal (disjointMixtureR μ_even μ_odd δ) (disjointMixtureP μ_even μ_odd δ) =
      binaryKLReal (unitInterval.symm δ) δ := by
  classical
  cases nonempty_fintype α
  let P := disjointMixtureP μ_even μ_odd δ
  let R := disjointMixtureR μ_even μ_odd δ
  have h1δ_pos : 0 < 1 - (δ : ℝ) := sub_pos.mpr hδ1
  have hP_real : ∀ x : α,
      P.real {x} = (δ : ℝ) * μ_even.real {x} + (1 - (δ : ℝ)) * μ_odd.real {x} := by
    intro x
    simp only [P, disjointMixtureP, Measure.real, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ0.le,
      ENNReal.toReal_ofReal h1δ_pos.le]
  have hR_real : ∀ x : α,
      R.real {x} = (1 - (δ : ℝ)) * μ_even.real {x} + (δ : ℝ) * μ_odd.real {x} := by
    intro x
    simp only [R, disjointMixtureR, Measure.real, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1δ_pos.le,
      ENNReal.toReal_ofReal hδ0.le]
  have hodd_in : ∀ x ∈ E, μ_odd.real {x} = 0 := by
    intro x hx
    have h0 : μ_odd {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) h_odd
    simp [Measure.real, h0]
  have heven_out : ∀ x ∉ E, μ_even.real {x} = 0 := by
    intro x hx
    have h0 : μ_even {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) h_even
    simp [Measure.real, h0]
  have hac : R ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    have hs_pts : ∀ x ∈ s, P.real {x} = 0 := by
      intro x hx
      have h0 : P {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hs
      simp [Measure.real, h0]
    have hunion : (⋃ x ∈ s.toFinite.toFinset, ({x} : Set α)) = s := by ext x; simp
    rw [← hunion, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxs : x ∈ s := s.toFinite.mem_toFinset.mp hx
    have hPx := hs_pts x hxs
    rw [hP_real x] at hPx
    have hRx0 : R.real {x} = 0 := by
      by_cases hxE : x ∈ E
      · rw [hodd_in x hxE, mul_zero, add_zero] at hPx
        have hev0 : μ_even.real {x} = 0 := (mul_eq_zero.mp hPx).resolve_left hδ0.ne'
        rw [hR_real x, hodd_in x hxE, hev0]
        ring
      · rw [heven_out x hxE, mul_zero, zero_add] at hPx
        have hod0 : μ_odd.real {x} = 0 := (mul_eq_zero.mp hPx).resolve_left h1δ_pos.ne'
        rw [hR_real x, heven_out x hxE, hod0]
        ring
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hRx0
    exact hRx0.resolve_right (measure_ne_top R {x})
  rw [klDivReal_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (μ := R) Integrable.of_finite]
  simp_rw [smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α ↦ x ∈ E)]
  have hsum_E :
      ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ E), R.real {x} * llr R P x =
        (1 - (δ : ℝ)) * Real.log ((1 - (δ : ℝ)) / (δ : ℝ)) := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ E),
        R.real {x} * llr R P x =
          μ_even.real {x} * ((1 - (δ : ℝ)) * Real.log ((1 - (δ : ℝ)) / (δ : ℝ))) := by
      intro x hx
      have hxE : x ∈ E := (Finset.mem_filter.mp hx).2
      by_cases hev : μ_even.real {x} = 0
      · have hRx : R.real {x} = 0 := by rw [hR_real x, hev, hodd_in x hxE]; ring
        simp [hRx, hev]
      · have hPne : P {x} ≠ 0 := by
          intro h0
          have hPr : P.real {x} = 0 := by simp [Measure.real, h0]
          rw [hP_real x, hodd_in x hxE, mul_zero, add_zero] at hPr
          exact hev ((mul_eq_zero.mp hPr).resolve_left hδ0.ne')
        rw [Measure.llr_eq_log_real_div_real_singleton R P x hPne (measure_ne_top P {x}),
          hR_real x, hP_real x, hodd_in x hxE, mul_zero, add_zero, mul_zero, add_zero]
        have hdiv : ((1 - (δ : ℝ)) * μ_even.real {x}) / ((δ : ℝ) * μ_even.real {x}) =
            (1 - (δ : ℝ)) / (δ : ℝ) := mul_div_mul_right _ _ hev
        rw [hdiv]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hev_sum : ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ E), μ_even.real {x} = 1 := by
      have hunion : (⋃ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ E), ({x} : Set α)) = E := by
        ext x; simp
      have hEE : μ_even.real E = 1 := by
        have hcompl : μ_even.real E + μ_even.real Eᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right E.toFinite.measurableSet.compl,
            Set.union_compl_self, probReal_univ]
        have hc0 : μ_even.real Eᶜ = 0 := by simp [Measure.real, h_even]
        linarith
      rw [← hEE]
      conv_rhs => rw [← hunion]
      exact (measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x) (fun x _ ↦ measure_ne_top _ _)).symm
    rw [hev_sum, one_mul]
  have hsum_Ec :
      ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∉ E), R.real {x} * llr R P x =
        (δ : ℝ) * Real.log ((δ : ℝ) / (1 - (δ : ℝ))) := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : α ↦ x ∉ E),
        R.real {x} * llr R P x =
          μ_odd.real {x} * ((δ : ℝ) * Real.log ((δ : ℝ) / (1 - (δ : ℝ)))) := by
      intro x hx
      have hxE : x ∉ E := (Finset.mem_filter.mp hx).2
      by_cases hod : μ_odd.real {x} = 0
      · have hRx : R.real {x} = 0 := by rw [hR_real x, hod, heven_out x hxE]; ring
        simp [hRx, hod]
      · have hPne : P {x} ≠ 0 := by
          intro h0
          have hPr : P.real {x} = 0 := by simp [Measure.real, h0]
          rw [hP_real x, heven_out x hxE, mul_zero, zero_add] at hPr
          exact hod ((mul_eq_zero.mp hPr).resolve_left h1δ_pos.ne')
        rw [Measure.llr_eq_log_real_div_real_singleton R P x hPne (measure_ne_top P {x}),
          hR_real x, hP_real x, heven_out x hxE, mul_zero, zero_add, mul_zero, zero_add]
        have hdiv : ((δ : ℝ) * μ_odd.real {x}) / ((1 - (δ : ℝ)) * μ_odd.real {x}) =
            (δ : ℝ) / (1 - (δ : ℝ)) := mul_div_mul_right _ _ hod
        rw [hdiv]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hod_sum : ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∉ E), μ_odd.real {x} = 1 := by
      have hunion : (⋃ x ∈ Finset.univ.filter (fun x : α ↦ x ∉ E), ({x} : Set α)) = Eᶜ := by
        ext x; simp
      have hEE : μ_odd.real Eᶜ = 1 := by
        have hcompl : μ_odd.real E + μ_odd.real Eᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right E.toFinite.measurableSet.compl,
            Set.union_compl_self, probReal_univ]
        have hc0 : μ_odd.real E = 0 := by simp [Measure.real, h_odd]
        linarith
      rw [← hEE]
      conv_rhs => rw [← hunion]
      exact (measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x) (fun x _ ↦ measure_ne_top _ _)).symm
    rw [hod_sum, one_mul]
  rw [hsum_E, hsum_Ec, binaryKLReal_of_pos_of_lt_one (unitInterval.symm δ) (q := δ) hδ0 hδ1]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel]

/-- Concrete `Fin 10` even/odd digit parity instantiation of `klDivReal_disjoint_mixture`
(`experiments.tex`, line 124). -/
theorem digitParityKL_eq_binaryKLReal {δ : unitInterval} (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) :
    let μ_even : Measure (Fin 10) := weightedMeasure fun d ↦ if d.1 % 2 = 0 then 1 / 5 else 0
    let μ_odd : Measure (Fin 10) := weightedMeasure fun d ↦ if d.1 % 2 = 1 then 1 / 5 else 0
    klDivReal (disjointMixtureR μ_even μ_odd δ) (disjointMixtureP μ_even μ_odd δ) =
      binaryKLReal (unitInterval.symm δ) δ := by
  intro μ_even μ_odd
  have hev_nn : ∀ d : Fin 10, 0 ≤ (if d.1 % 2 = 0 then (1 / 5 : ℝ) else 0) :=
    fun d ↦ by split_ifs <;> norm_num
  have hod_nn : ∀ d : Fin 10, 0 ≤ (if d.1 % 2 = 1 then (1 / 5 : ℝ) else 0) :=
    fun d ↦ by split_ifs <;> norm_num
  have : IsProbabilityMeasure μ_even := by
    dsimp only [μ_even]
    exact isProbabilityMeasure_weightedMeasure _ hev_nn (by
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
      norm_num)
  have : IsProbabilityMeasure μ_odd := by
    dsimp only [μ_odd]
    exact isProbabilityMeasure_weightedMeasure _ hod_nn (by
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
      norm_num)
  let E : Set (Fin 10) := {d | d.1 % 2 = 0}
  have hE_even : μ_even Eᶜ = 0 := by
    have hunion : (⋃ d ∈ Eᶜ.toFinite.toFinset, ({d} : Set (Fin 10))) = Eᶜ := by ext d; simp
    rw [← hunion, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hnot : d.1 % 2 ≠ 0 := by
      have : d ∈ Eᶜ := Eᶜ.toFinite.mem_toFinset.mp hd
      simpa [E] using this
    dsimp only [μ_even]
    rw [weightedMeasure_singleton]
    simp [hnot]
  have hE_odd : μ_odd E = 0 := by
    have hunion : (⋃ d ∈ E.toFinite.toFinset, ({d} : Set (Fin 10))) = E := by
      ext d; simp [E]
    rw [← hunion, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hev : d.1 % 2 = 0 := by
      have : d ∈ E := E.toFinite.mem_toFinset.mp hd
      simpa [E] using this
    have hnot1 : d.1 % 2 ≠ 1 := by omega
    dsimp only [μ_odd]
    rw [weightedMeasure_singleton]
    simp [hnot1]
  exact klDivReal_disjoint_mixture μ_even μ_odd hE_even hE_odd hδ0 hδ1

end DisjointSupportMixtures

end Papers.arxiv_2202_13576
