module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v1),
   https://arxiv.org/abs/2204.00875v1, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Normalized Total Variation Distance and Discrete `PMF` Identities

This module defines the paper's normalized total variation distance
$\Delta(\mu, \nu) = \frac{1}{2}\mathrm{tvDist}\,\mu\,\nu$ (Eq. (3)) and establishes its
countable/finite `PMF` series representations together with `PMF` absolute-continuity and
Radon–Nikodym formulas used throughout Domingos S. P. Salazar, *Lower bound for entropy
production rate in stochastic systems far from equilibrium* (`arXiv:2204.00875v1`).

## Main declarations

* `Papers.arxiv_2204_00875.tvDistHalf`: normalized total variation distance
  $\Delta(\mu, \nu) = \frac{1}{2} \mathrm{tvDist}\,\mu\,\nu \in [0, 1]$.
* `Papers.arxiv_2204_00875.pmf_map_involutive_apply`: `(P.map m) s = P (m s)` for involutions.
* `Papers.arxiv_2204_00875.tvDist_pmf_eq_tsum`,
  `Papers.arxiv_2204_00875.tvDistHalf_pmf_eq_half_tsum`,
  `Papers.arxiv_2204_00875.tvDistHalf_pmf_eq_half_sum`: discrete total-variation formulas.
* `Papers.arxiv_2204_00875.pmf_toMeasure_ac_iff`,
  `Papers.arxiv_2204_00875.toReal_rnDeriv_pmf`: discrete absolute continuity and
  Radon–Nikodym derivative.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v1`):
* Eqs. (3), (4), (7): `tvDistHalf`, `tvDistHalf_pmf_eq_half_tsum`,
  `tvDistHalf_pmf_eq_half_sum`, `pmf_toMeasure_ac_iff`, `toReal_rnDeriv_pmf`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00875

open MeasureTheory Real Set
open scoped ENNReal NNReal

/-- Half of Mathlib's total variation distance:
$\Delta(\mu, \nu) = \frac{1}{2}\mathrm{tvDist}\,\mu\,\nu$, taking values in `[0, 1]` for
probability measures. -/
noncomputable def tvDistHalf {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  MeasureTheory.tvDist μ ν / 2

/-- Definitional unfolding of `tvDistHalf`. -/
theorem tvDistHalf_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    tvDistHalf μ ν = MeasureTheory.tvDist μ ν / 2 := by rfl

/-- Nonnegativity of `tvDistHalf`. -/
@[simp]
theorem tvDistHalf_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ tvDistHalf μ ν := by
  rw [tvDistHalf_def]
  exact div_nonneg MeasureTheory.tvDist_nonneg (by norm_num)

/-- Self-distance vanishes: `tvDistHalf μ μ = 0`. -/
@[simp, grind =]
theorem tvDistHalf_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    tvDistHalf μ μ = 0 := by
  simp [tvDistHalf_def]

/-- Symmetry of `tvDistHalf`. -/
theorem tvDistHalf_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    tvDistHalf μ ν = tvDistHalf ν μ := by
  rw [tvDistHalf_def, tvDistHalf_def, MeasureTheory.tvDist_comm]

/-- `tvDistHalf μ ν ≤ 1` for probability measures `μ, ν`. -/
theorem tvDistHalf_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tvDistHalf μ ν ≤ 1 := by
  rw [tvDistHalf_def]
  have hle : MeasureTheory.tvDist μ ν ≤ 2 := by
    calc MeasureTheory.tvDist μ ν ≤ μ.real Set.univ + ν.real Set.univ :=
          MeasureTheory.tvDist_le_add
      _ = 2 := by rw [probReal_univ, probReal_univ]; norm_num
  linarith

/-- For a probability mass function `P` and involution `m`, `(P.map m) s = P (m s)`. -/
theorem pmf_map_involutive_apply {S : Type*} (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (s : S) : (P.map m) s = P (m s) := by
  classical
  rw [PMF.map_apply]
  have hm_eq : ∀ a : S, (s = m a ↔ a = m s) := fun a ↦
    ⟨fun h ↦ by rw [h, hm a], fun h ↦ by rw [h, hm s]⟩
  simp_rw [hm_eq]
  exact tsum_ite_eq (m s) (fun a ↦ P a)

/-- Measurability on a countable space with measurable singletons. -/
theorem measurable_of_countable_top {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.to_countable (f ⁻¹' s)).measurableSet

/-- On a countable measurable space, `tvDist` between `PMF` measures equals
`∑' s, |(P s).toReal - (Q s).toReal|`. -/
theorem tvDist_pmf_eq_tsum {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P Q : PMF S) :
    MeasureTheory.tvDist P.toMeasure Q.toMeasure = ∑' s : S, |(P s).toReal - (Q s).toReal| := by
  classical
  let s : Set S := {x | (P x).toReal ≤ (Q x).toReal}
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  have hle_on : P.toMeasure.restrict s ≤ Q.toMeasure.restrict s := by
    rw [Measure.le_iff]
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      P.toMeasure_apply (ht.inter hs), Q.toMeasure_apply (ht.inter hs)]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ t ∩ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact (ENNReal.toReal_le_toReal (P.apply_ne_top x) (Q.apply_ne_top x)).mp hx.2
    · simp [Set.indicator_of_notMem hx]
  have hge_on : Q.toMeasure.restrict sᶜ ≤ P.toMeasure.restrict sᶜ := by
    rw [Measure.le_iff]
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      P.toMeasure_apply (ht.inter hs.compl), Q.toMeasure_apply (ht.inter hs.compl)]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ t ∩ sᶜ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact (ENNReal.toReal_le_toReal (Q.apply_ne_top x) (P.apply_ne_top x)).mp
        (not_le.mp hx.2).le
    · simp [Set.indicator_of_notMem hx]
  have hsplit := MeasureTheory.tvDist_restrict_add_compl (μ := P.toMeasure) (ν := Q.toMeasure) hs
  rw [MeasureTheory.tvDist_of_le hle_on, MeasureTheory.tvDist_of_ge hge_on] at hsplit
  have hreal_univ (R : PMF S) (A : Set S) (hA : MeasurableSet A) :
      (R.toMeasure.restrict A).real Set.univ = ∑' x : S, A.indicator (fun y ↦ (R y).toReal) x := by
    rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, R.toMeasure_apply hA,
      ENNReal.tsum_toReal_eq (fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, R.apply_ne_top])]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have hsum_P : Summable (fun x : S ↦ (P x).toReal) := ENNReal.summable_toReal P.tsum_coe_ne_top
  have hsum_Q : Summable (fun x : S ↦ (Q x).toReal) := ENNReal.summable_toReal Q.tsum_coe_ne_top
  rw [hreal_univ Q s hs, hreal_univ P s hs, hreal_univ P sᶜ hs.compl, hreal_univ Q sᶜ hs.compl,
    ← Summable.tsum_sub (hsum_Q.indicator s) (hsum_P.indicator s),
    ← Summable.tsum_sub (hsum_P.indicator sᶜ) (hsum_Q.indicator sᶜ),
    ← Summable.tsum_add ((hsum_Q.indicator s).sub (hsum_P.indicator s))
      ((hsum_P.indicator sᶜ).sub (hsum_Q.indicator sᶜ))] at hsplit
  rw [← hsplit]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
      sub_zero, add_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx),
      sub_zero, zero_add]
    rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hx).le)]

/-- Normalized total variation formula on a countable space:
`tvDistHalf P.toMeasure Q.toMeasure = (1 / 2) * ∑' s, |(P s).toReal - (Q s).toReal|`. -/
theorem tvDistHalf_pmf_eq_half_tsum {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P Q : PMF S) :
    tvDistHalf P.toMeasure Q.toMeasure =
      (1 / 2 : ℝ) * ∑' s : S, |(P s).toReal - (Q s).toReal| := by
  rw [tvDistHalf_def, tvDist_pmf_eq_tsum]; ring

/-- Finite-type formula for `tvDistHalf`. -/
theorem tvDistHalf_pmf_eq_half_sum {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P Q : PMF S) :
    tvDistHalf P.toMeasure Q.toMeasure =
      (1 / 2 : ℝ) * ∑ s : S, |(P s).toReal - (Q s).toReal| := by
  rw [tvDistHalf_pmf_eq_half_tsum, tsum_fintype]

/-- For `PMF`s, `P.toMeasure ≪ Q.toMeasure` holds iff `Q s = 0 → P s = 0` for all `s`. -/
theorem pmf_toMeasure_ac_iff {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (P Q : PMF S) :
    P.toMeasure ≪ Q.toMeasure ↔ ∀ s : S, Q s = 0 → P s = 0 := by
  constructor
  · intro hac s hQs
    have hP0 := hac (by rw [Q.toMeasure_apply_singleton s (measurableSet_singleton s), hQs])
    rwa [P.toMeasure_apply_singleton s (measurableSet_singleton s)] at hP0
  · intro hsupp A hQA
    rw [P.toMeasure_apply_eq_tsum, tsum_eq_zero_iff]
    intro s
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs]
      apply hsupp s
      rw [← Q.toMeasure_apply_singleton s (measurableSet_singleton s)]
      exact measure_mono_null (Set.singleton_subset_iff.mpr hs) hQA
    · rw [Set.indicator_of_notMem hs]

/-- Radon–Nikodym derivative of `P.toMeasure` w.r.t. `Q.toMeasure` at a point `s` with `Q s ≠ 0`. -/
theorem toReal_rnDeriv_pmf {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P Q : PMF S) {s : S} (hQs : Q s ≠ 0) :
    (P.toMeasure.rnDeriv Q.toMeasure s).toReal = (P s).toReal / (Q s).toReal := by
  have hQsing : Q.toMeasure {s} ≠ 0 := by
    rwa [Q.toMeasure_apply_singleton s (measurableSet_singleton s)]
  rw [Measure.rnDeriv_eq_measure_singleton_div hQsing (measure_ne_top Q.toMeasure _),
    ENNReal.toReal_div, P.toMeasure_apply_singleton s (measurableSet_singleton s),
    Q.toMeasure_apply_singleton s (measurableSet_singleton s)]

end Papers.arxiv_2204_00875
