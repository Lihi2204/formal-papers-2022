module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Jurečková, Jan Kalina, and Jan Večeř,
   "Estimation of Expected Shortfall under Various Experimental Conditions", arXiv:2212.12419
   (v1), https://arxiv.org/abs/2212.12419. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_12419.ChoquetShortfall
public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.Statistics.Estimation.QuantileLoss
public import PaperLib.Statistics.Estimation.QuantileRegression.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Nonparametric Estimation of Expected Shortfall via Check Loss (Section 3)

This module formalizes Section 3 of Jurečková, Kalina, and Večeř (`arXiv:2212.12419v1`)
directly on canonical `PaperLib` and `TauCeti` carriers (`Statistics.quantileLoss`,
`Statistics.checkLoss`, `Statistics.sampleMean`, `Statistics.empiricalMeasure`, and
`TauCeti.Probability.empiricalMeasureOfFintype`):

* `quantileLoss_eq_paper_checkLoss`, `quantileLoss_eq_statistics_checkLoss`, and
  `inv_one_sub_mul_quantileLoss_add_eq`: equivalence of Koenker–Bassett check loss
  (equation (3.1) `\label{rho}`) with `Statistics.quantileLoss` / `Statistics.checkLoss` and the
  algebraic identity underlying equation (3.2) `\label{B4}`.
* `inv_one_sub_mul_integral_quantileLoss_add_integral_eq_rockafellarUryasevObj` and
  `isLeast_range_inv_one_sub_mul_quantileLoss_add_integral`: Bassett–Koenker–Kordas population
  variational representation (equation (3.2) `\label{B4}`).
* `empiricalMeasureOfFintype_eq_empiricalMeasure`: bridge identifying
  `(TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ)` with
  `Statistics.empiricalMeasure Finset.univ X`.
* **Theorem 3.1** (`\label{th:1}`, equation (3.3) `\label{B4a}`):
  - `sum_quantileLoss_orderStatistic_le`: sample quantile optimality over `[k / n, (k + 1) / n]`.
  - `isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss_of_mem_Ioo`: general-`α ∈ (0, 1)`
    variational minimum, weighted tail order-statistic identity, and bridge to
    `expectedShortfall (empiricalMeasure Finset.univ X) α`.
  - `exists_isLeast_sampleMean_add_inv_mul_sum_quantileLoss`: universal existence over `(0, 1)`.
  - `sampleMean_add_inv_mul_sum_quantileLoss_orderStatistic` and
    `isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss`: integer-tail specialization
    (`α = k / n`) recovering `ProbabilityTheory.discreteCVaR k X`.
  - `printed_eq_B4a_counterexample`, `printed_eq_B4a_nonint_counterexample`, and
    `section3_hypotheses_nonvacuous`: counterexamples on strictly increasing samples documenting the
    1-indexed lower summation bound typo and non-integer `n(1 - α)` discrepancy in printed (3.3),
    plus a Section 3 standing-hypothesis non-vacuity witness on `uniformMeasure 0 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Statistics PaperLib PaperLib.Statistics
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2212_12419

section Section3

/-- **Equation (3.1) (`\label{rho}`, Koenker–Bassett quantile check loss)**:
`Statistics.quantileLoss α x` equals `x * (α - if x < 0 then 1 else 0)`. -/
theorem quantileLoss_eq_paper_checkLoss (α x : ℝ) :
    quantileLoss α x = x * (α - if x < 0 then 1 else 0) := by
  rw [quantileLoss_def]
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le, ite_eq_left hlt]
  · simp
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_right (not_lt.mpr hgt.le)]

/-- Bridge identifying `Statistics.quantileLoss` with `Statistics.checkLoss`. -/
theorem quantileLoss_eq_statistics_checkLoss (α x : ℝ) :
    quantileLoss α x = Statistics.checkLoss α x := by
  rw [quantileLoss_eq_max, Statistics.checkLoss_def]

/-- Pointwise algebraic identity underlying Bassett, Koenker, and Kordas (2004) equation (3.2)
`\label{B4}`: for `α ≠ 1` and all `x, ξ : ℝ`,
`(1 - α)⁻¹ * quantileLoss α (x - ξ) + x = ξ + (1 - α)⁻¹ * max (x - ξ) 0`. -/
theorem inv_one_sub_mul_quantileLoss_add_eq {α : ℝ} (hα : α ≠ 1) (x ξ : ℝ) :
    (1 - α)⁻¹ * quantileLoss α (x - ξ) + x = ξ + (1 - α)⁻¹ * max (x - ξ) 0 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rcases le_or_gt (x - ξ) 0 with hle | hgt
  · rw [quantileLoss_of_nonpos α hle, max_eq_right hle]
    field_simp [h1α]
    ring
  · rw [quantileLoss_of_pos α hgt, max_eq_left hgt.le]
    field_simp [h1α]
    ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Population expectation form of equation (3.2) `\label{B4}`. -/
theorem inv_one_sub_mul_integral_quantileLoss_add_integral_eq_rockafellarUryasevObj
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    {α : ℝ} (hα : α ≠ 1) (ξ : ℝ) :
    (1 - α)⁻¹ * (∫ ω, quantileLoss α (X ω - ξ) ∂P) + (∫ ω, X ω ∂P) =
      rockafellarUryasevObj (P.map X) α ξ := by
  have hcheck_int : Integrable (fun ω ↦ quantileLoss α (X ω - ξ)) P :=
    integrable_quantileLoss_sub hX α ξ
  rw [← integral_const_mul, ← integral_add (hcheck_int.const_mul (1 - α)⁻¹) hX]
  simp_rw [inv_one_sub_mul_quantileLoss_add_eq hα]
  have hmax_int : Integrable (fun ω ↦ max (X ω - ξ) 0) P :=
    ((hX.sub (integrable_const ξ)).sup (integrable_zero _ _ _))
  rw [integral_add (integrable_const ξ) (hmax_int.const_mul (1 - α)⁻¹),
    integral_const, probReal_univ, one_smul, integral_const_mul, rockafellarUryasevObj_apply,
    integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

/-- **Equation (3.2)**: for any integrable random variable `X : Ω → ℝ` under a
probability measure `P` and any `α ∈ (0, 1)`, `rvExpectedShortfall P α X` is the minimum over
`ξ ∈ ℝ` of `(1 - α)⁻¹ * E[ρ_α(X - ξ)] + E[X]`, attained at `ξ = rvValueAtRisk P α X`. -/
theorem isLeast_range_inv_one_sub_mul_quantileLoss_add_integral {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast
      (Set.range fun ξ : ℝ ↦ (1 - α)⁻¹ * (∫ ω, quantileLoss α (X ω - ξ) ∂P) + ∫ ω, X ω ∂P)
      (rvExpectedShortfall P α X) := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hfun : (fun ξ : ℝ ↦ (1 - α)⁻¹ * (∫ ω, quantileLoss α (X ω - ξ) ∂P) + ∫ ω, X ω ∂P) =
      rockafellarUryasevObj (P.map X) α :=
    funext (inv_one_sub_mul_integral_quantileLoss_add_integral_eq_rockafellarUryasevObj hX hα.2.ne)
  rw [hfun, rvExpectedShortfall_apply]
  exact isLeast_range_rockafellarUryasevObj hid hα

/-- Attainment of equation (3.2) `\label{B4}` at `ξ = rvValueAtRisk P α X`. -/
theorem inv_one_sub_mul_integral_quantileLoss_valueAtRisk_add_integral {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - α)⁻¹ * (∫ ω, quantileLoss α (X ω - rvValueAtRisk P α X) ∂P) + (∫ ω, X ω ∂P) =
      rvExpectedShortfall P α X := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  rw [inv_one_sub_mul_integral_quantileLoss_add_integral_eq_rockafellarUryasevObj hX hα.2.ne,
    rvValueAtRisk_apply, rockafellarUryasevObj_valueAtRisk hid hα, rvExpectedShortfall_apply]

/-- Bridge identifying `TauCeti.Probability.empiricalMeasureOfFintype` on `Fin n` with
`Statistics.empiricalMeasure Finset.univ`. -/
theorem empiricalMeasureOfFintype_eq_empiricalMeasure {n : ℕ} [NeZero n] (X : Fin n → ℝ) :
    (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ) =
      empiricalMeasure Finset.univ X := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, empiricalMeasure_def,
    Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]

/-- Finite-sample check-loss identity for any sample `X : Fin n → ℝ` (`n ≠ 0`), level `α ≠ 1`, and
threshold `ξ : ℝ`. -/
theorem sampleMean_add_inv_mul_sum_quantileLoss_eq {n : ℕ} (hn : n ≠ 0) (X : Fin n → ℝ) {α : ℝ}
    (hα : α ≠ 1) (ξ : ℝ) :
    sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)) =
      ξ + ((n : ℝ) * (1 - α))⁻¹ * ∑ i : Fin n, max (X i - ξ) 0 := by
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsum : (1 - α)⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)) + (∑ i : Fin n, X i) =
      (n : ℝ) * ξ + (1 - α)⁻¹ * ∑ i : Fin n, max (X i - ξ) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [inv_one_sub_mul_quantileLoss_add_eq hα]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
  calc
    sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)) =
        (n : ℝ)⁻¹ * ((1 - α)⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)) + ∑ i : Fin n, X i) := by
      rw [sampleMean_def, Fintype.card_fin, div_eq_mul_inv, mul_inv_rev]; ring
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * ξ + (1 - α)⁻¹ * ∑ i : Fin n, max (X i - ξ) 0) := by rw [hsum]
    _ = ξ + ((n : ℝ) * (1 - α))⁻¹ * ∑ i : Fin n, max (X i - ξ) 0 := by
      rw [mul_add, inv_mul_cancel_left₀ hn_cast, mul_inv_rev]; ring

/-- Sample quantile optimality for the empirical check-loss sum across the full quantile interval
`α ∈ [k / n, (k + 1) / n]`: `ξ = TauCeti.orderStatistic k X` minimizes
`ξ ↦ ∑ i : Fin n, quantileLoss α (X i - ξ)` over all `ξ ∈ ℝ` (proof of Theorem 3.1). -/
theorem sum_quantileLoss_orderStatistic_le {n : ℕ} (k : Fin n) (X : Fin n → ℝ) {α : ℝ}
    (hα_lo : (k.1 : ℝ) / (n : ℝ) ≤ α) (hα_hi : α ≤ ((k.1 : ℝ) + 1) / (n : ℝ)) (ξ : ℝ) :
    (∑ i : Fin n, quantileLoss α (X i - TauCeti.orderStatistic k X)) ≤
      ∑ i : Fin n, quantileLoss α (X i - ξ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le k.1 |>.trans_lt k.2)
  set θ := TauCeti.orderStatistic k X
  have hsum_comp : ∀ f : ℝ → ℝ, (∑ i : Fin n, f (X i)) =
      ∑ j : Fin n, f (TauCeti.orderStatistic j X) := fun f ↦ by
    simp only [TauCeti.orderStatistic_def]
    exact (Equiv.sum_comp (Tuple.sort X) (fun i ↦ f (X i))).symm
  rw [hsum_comp (fun v ↦ quantileLoss α (v - θ)), hsum_comp (fun v ↦ quantileLoss α (v - ξ))]
  have hmono : Monotone (fun j : Fin n ↦ TauCeti.orderStatistic j X) := fun _ _ hij ↦ by
    simp only [TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort X hij
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  rcases le_or_gt θ ξ with hθξ | hξθ
  · have hpoint : ∀ j : Fin n,
        (ξ - θ) * ((if j ≤ k then (1 : ℝ) else 0) - α) ≤
          quantileLoss α (TauCeti.orderStatistic j X - ξ) -
            quantileLoss α (TauCeti.orderStatistic j X - θ) := fun j ↦ by
      rw [quantileLoss_sub_sub_quantileLoss_sub α (TauCeti.orderStatistic j X) θ ξ,
        Set.Ioc_eq_empty (not_lt.mpr hθξ), Set.indicator_empty, add_zero]
      by_cases hjk : j ≤ k
      · have hjθ : TauCeti.orderStatistic j X ≤ θ := hmono hjk
        rw [ite_eq_left hjk, Set.indicator_of_mem (s := Set.Iic θ) hjθ,
          Set.indicator_of_notMem (s := Set.Ioc θ ξ) (fun h ↦ h.1.not_ge hjθ), add_zero]
      · rw [ite_eq_right hjk]
        have hkj : k ≤ j := le_of_not_ge hjk
        have hθj : θ ≤ TauCeti.orderStatistic j X := hmono hkj
        rcases hθj.eq_or_lt with heq | hlt
        · rw [← heq, Set.indicator_of_mem (s := Set.Iic θ) le_rfl,
            Set.indicator_of_notMem (s := Set.Ioc θ ξ) (fun h ↦ h.1.ne rfl), add_zero]
          nlinarith [sub_nonneg.mpr hθξ]
        · rw [Set.indicator_of_notMem (s := Set.Iic θ) hlt.not_ge]
          have hind : 0 ≤ (Set.Ioc θ ξ).indicator (fun y ↦ ξ - y) (TauCeti.orderStatistic j X) :=
            Set.indicator_nonneg (fun _ (hy : _ ∈ Set.Ioc θ ξ) ↦ sub_nonneg.mpr hy.2) _
          linarith
    refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ hpoint j)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j ≤ k).card = k.1 + 1 := by
      rw [← Nat.card_Iic k.1]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Iic.mp hm).trans_lt k.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Finset.mem_Iic.mp hm)⟩, rfl⟩)
    rw [hcard, Nat.cast_add, Nat.cast_one]
    have hhi : (n : ℝ) * α ≤ (k.1 : ℝ) + 1 := by linarith [(le_div_iff₀ hn_pos).mp hα_hi]
    exact mul_nonneg (sub_nonneg.mpr hθξ) (sub_nonneg.mpr hhi)
  · have hpoint : ∀ j : Fin n,
        (ξ - θ) * ((if j < k then (1 : ℝ) else 0) - α) ≤
          quantileLoss α (TauCeti.orderStatistic j X - ξ) -
            quantileLoss α (TauCeti.orderStatistic j X - θ) := fun j ↦ by
      rw [quantileLoss_sub_sub_quantileLoss_sub α (TauCeti.orderStatistic j X) θ ξ,
        Set.Ioc_eq_empty (not_lt.mpr hξθ.le), Set.indicator_empty, add_zero]
      by_cases hjk : j < k
      · rw [ite_eq_left hjk]
        have hjθ : TauCeti.orderStatistic j X ≤ θ := hmono hjk.le
        rw [Set.indicator_of_mem (s := Set.Iic θ) hjθ]
        have hind : 0 ≤ (Set.Ioc ξ θ).indicator (fun y ↦ y - ξ) (TauCeti.orderStatistic j X) :=
          Set.indicator_nonneg (fun _ (hy : _ ∈ Set.Ioc ξ θ) ↦ sub_nonneg.mpr hy.1.le) _
        linarith
      · rw [ite_eq_right hjk]
        have hkj : k ≤ j := not_lt.mp hjk
        have hθj : θ ≤ TauCeti.orderStatistic j X := hmono hkj
        rcases hθj.eq_or_lt with heq | hlt
        · rw [← heq, Set.indicator_of_mem (s := Set.Iic θ) le_rfl,
            Set.indicator_of_mem (s := Set.Ioc ξ θ) ⟨hξθ, le_rfl⟩]
          ring_nf
          exact le_rfl
        · rw [Set.indicator_of_notMem (s := Set.Iic θ) hlt.not_ge,
            Set.indicator_of_notMem (s := Set.Ioc ξ θ) (fun h ↦ h.2.not_gt hlt), add_zero]
    refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ hpoint j)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j < k).card = k.1 := by
      rw [← Nat.card_Iio k.1]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Iio.mp hm).trans k.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Iio.mp hm)⟩, rfl⟩)
    rw [hcard]
    have hlo : (k.1 : ℝ) ≤ (n : ℝ) * α := by linarith [(div_le_iff₀ hn_pos).mp hα_lo]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hξθ.le) (sub_nonpos.mpr hlo)

/-- Algebraic bridge identifying the Rockafellar–Uryasev objective of
`empiricalMeasure Finset.univ X` with the empirical check-loss objective of Theorem 3.1. -/
theorem rockafellarUryasevObj_empiricalMeasure_eq {n : ℕ} (hn : n ≠ 0) (X : Fin n → ℝ)
    {α : ℝ} (hα : α ≠ 1) (ξ : ℝ) :
    rockafellarUryasevObj (empiricalMeasure Finset.univ X) α ξ =
      sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have _ : IsProbabilityMeasure (empiricalMeasure Finset.univ X) :=
    isProbabilityMeasure_empiricalMeasure Finset.univ_nonempty X
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hint_dirac : ∀ i : Fin n, Integrable (fun x : ℝ ↦ max (x - ξ) 0) (Measure.dirac (X i)) :=
    fun _ ↦ integrable_dirac eNorm_lt_top
  have hint_sum : Integrable (fun x : ℝ ↦ max (x - ξ) 0)
      (Measure.sum fun i : Fin n ↦ Measure.dirac (X i)) :=
    integrable_sum_measure hint_dirac (Summable.of_finite)
  rw [sampleMean_add_inv_mul_sum_quantileLoss_eq hn X hα ξ, rockafellarUryasevObj_apply,
    empiricalMeasure_def, Finset.card_univ, Fintype.card_fin, ← Measure.sum_fintype,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_sum_measure hint_sum, tsum_fintype]
  simp only [integral_dirac, smul_eq_mul, mul_inv_rev]
  ring

/-- **Theorem 3.1 (`\label{th:1}`, general `α ∈ (0, 1)`)**:
for any sample `X : Fin n → ℝ`, rank `k : Fin n`, and confidence level
`α ∈ [k / n, (k + 1) / n] ∩ (0, 1)`, the empirical check-loss objective achieves its minimum at
`ξ = TauCeti.orderStatistic k X`, and its minimum value equals both
`expectedShortfall (empiricalMeasure Finset.univ X) α` and the exact weighted upper-tail average
`((n : ℝ) * (1 - α))⁻¹ * (((k.1 : ℝ) + 1 - (n : ℝ) * α) * X_{(k)} + ∑_{j > k} X_{(j)})`. -/
theorem isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss_of_mem_Ioo {n : ℕ} (k : Fin n)
    (X : Fin n → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_lo : (k.1 : ℝ) / (n : ℝ) ≤ α) (hα_hi : α ≤ ((k.1 : ℝ) + 1) / (n : ℝ)) :
    let val := ((n : ℝ) * (1 - α))⁻¹ *
      (((k.1 : ℝ) + 1 - (n : ℝ) * α) * TauCeti.orderStatistic k X +
        ∑ j : Fin n, if k < j then TauCeti.orderStatistic j X else 0)
    IsLeast
        (Set.range fun ξ : ℝ ↦
          sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)))
        val ∧
      expectedShortfall (empiricalMeasure Finset.univ X) α = val := by
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_le k.1 |>.trans_lt k.2)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hn1α_pos : 0 < (n : ℝ) * (1 - α) := mul_pos hn_pos h1α
  set θ := TauCeti.orderStatistic k X
  have hval_eq :
      sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - θ)) =
        ((n : ℝ) * (1 - α))⁻¹ * (((k.1 : ℝ) + 1 - (n : ℝ) * α) * θ +
          ∑ j : Fin n, if k < j then TauCeti.orderStatistic j X else 0) := by
    rw [sampleMean_add_inv_mul_sum_quantileLoss_eq hn X hα.2.ne θ]
    have hsum_comp : (∑ i : Fin n, max (X i - θ) 0) =
        ∑ j : Fin n, max (TauCeti.orderStatistic j X - θ) 0 := by
      simp only [TauCeti.orderStatistic_def]
      exact (Equiv.sum_comp (Tuple.sort X) (fun i ↦ max (X i - θ) 0)).symm
    have hmono : Monotone (fun j : Fin n ↦ TauCeti.orderStatistic j X) := fun _ _ hij ↦ by
      simp only [TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort X hij
    have hterm : ∀ j : Fin n,
        max (TauCeti.orderStatistic j X - θ) 0 =
          if k < j then TauCeti.orderStatistic j X - θ else 0 := fun j ↦ by
      by_cases hkj : k < j
      · rw [ite_eq_left hkj, max_eq_left (sub_nonneg.mpr (hmono hkj.le))]
      · rw [ite_eq_right hkj, max_eq_right (sub_nonpos.mpr (hmono (not_lt.mp hkj)))]
    rw [hsum_comp]
    simp_rw [hterm]
    have hsplit :
        (∑ j : Fin n, if k < j then TauCeti.orderStatistic j X - θ else 0) =
          (∑ j : Fin n, if k < j then TauCeti.orderStatistic j X else 0) -
            ((n : ℝ) - (k.1 : ℝ) - 1) * θ := by
      have hsub : (∑ j : Fin n, if k < j then TauCeti.orderStatistic j X - θ else 0) =
          (∑ j : Fin n, if k < j then TauCeti.orderStatistic j X else 0) -
            ∑ j : Fin n, if k < j then θ else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      have hcard : (Finset.univ.filter fun j : Fin n ↦ k < j).card = n - (k.1 + 1) := by
        rw [← Nat.card_Ico (k.1 + 1) n]
        refine Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
      have hcnt : (∑ j : Fin n, if k < j then θ else 0) = ((n : ℝ) - (k.1 : ℝ) - 1) * θ := by
        rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul,
          Nat.cast_sub (Nat.succ_le_of_lt k.2), Nat.cast_succ]
        ring
      rw [hsub, hcnt]
    rw [hsplit]
    field_simp [hn1α_pos.ne']
    ring
  have hleast : IsLeast
      (Set.range fun ξ : ℝ ↦
        sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)))
      (((n : ℝ) * (1 - α))⁻¹ * (((k.1 : ℝ) + 1 - (n : ℝ) * α) * θ +
        ∑ j : Fin n, if k < j then TauCeti.orderStatistic j X else 0)) := by
    refine ⟨⟨θ, hval_eq⟩, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    rw [← hval_eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_quantileLoss_orderStatistic_le k X hα_lo hα_hi ξ) (inv_nonneg.mpr hn1α_pos.le)) _
  have _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have _ : IsProbabilityMeasure (empiricalMeasure Finset.univ X) :=
    isProbabilityMeasure_empiricalMeasure Finset.univ_nonempty X
  have hid : Integrable id (empiricalMeasure Finset.univ X) := by
    rw [empiricalMeasure_def, Finset.card_univ, Fintype.card_fin, ← Measure.sum_fintype]
    exact (integrable_sum_measure (fun _ ↦ integrable_dirac eNorm_lt_top)
      Summable.of_finite).smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn))
  have hleast_ru : IsLeast
      (Set.range fun ξ : ℝ ↦
        sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)))
      (expectedShortfall (empiricalMeasure Finset.univ X) α) := by
    have hfun : (fun ξ : ℝ ↦
        sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ))) =
        rockafellarUryasevObj (empiricalMeasure Finset.univ X) α :=
      funext fun ξ ↦ (rockafellarUryasevObj_empiricalMeasure_eq hn X hα.2.ne ξ).symm
    rw [hfun]
    exact isLeast_range_rockafellarUryasevObj hid hα
  exact ⟨hleast, hleast_ru.unique hleast⟩

/-- **Theorem 3.1 (`\label{th:1}`, universal coverage on `(0, 1)`)**: for every nonempty sample
`X : Fin n → ℝ` (`n ≠ 0`) and every confidence level `α ∈ (0, 1)`, there exists a sample quantile
rank `k : Fin n` with `k / n ≤ α ≤ (k + 1) / n` at which `ξ = TauCeti.orderStatistic k X` minimizes
the empirical check-loss objective, and the minimum equals
`expectedShortfall (empiricalMeasure Finset.univ X) α` as well as the exact weighted upper-tail
average. -/
theorem exists_isLeast_sampleMean_add_inv_mul_sum_quantileLoss {n : ℕ} (hn : n ≠ 0)
    (X : Fin n → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k : Fin n, (k.1 : ℝ) / (n : ℝ) ≤ α ∧ α ≤ ((k.1 : ℝ) + 1) / (n : ℝ) ∧
      let val := ((n : ℝ) * (1 - α))⁻¹ *
        (((k.1 : ℝ) + 1 - (n : ℝ) * α) * TauCeti.orderStatistic k X +
          ∑ j : Fin n, if k < j then TauCeti.orderStatistic j X else 0)
      IsLeast
          (Set.range fun ξ : ℝ ↦
            sampleMean X + ((n : ℝ) * (1 - α))⁻¹ * (∑ i : Fin n, quantileLoss α (X i - ξ)))
          val ∧
        expectedShortfall (empiricalMeasure Finset.univ X) α = val := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hna_nonneg : 0 ≤ (n : ℝ) * α := mul_nonneg hn_pos.le hα.1.le
  have hna_lt : (n : ℝ) * α < (n : ℝ) := by nlinarith [hα.2]
  have hm_lt : ⌊(n : ℝ) * α⌋₊ < n := (Nat.floor_lt hna_nonneg).mpr hna_lt
  let k : Fin n := ⟨⌊(n : ℝ) * α⌋₊, hm_lt⟩
  have hk_lo : (k.1 : ℝ) / (n : ℝ) ≤ α := by
    refine (div_le_iff₀ hn_pos).mpr ?_
    dsimp only [k]
    linarith [Nat.floor_le hna_nonneg]
  have hk_hi : α ≤ ((k.1 : ℝ) + 1) / (n : ℝ) := by
    refine (le_div_iff₀ hn_pos).mpr ?_
    dsimp only [k]
    linarith [Nat.lt_floor_add_one ((n : ℝ) * α)]
  exact ⟨k, hk_lo, hk_hi,
    isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss_of_mem_Ioo k X hα hk_lo hk_hi⟩

/-- When `α = (k.1 : ℝ) / n`, the empirical check-loss objective of Theorem 3.1 (`\label{th:1}`,
equation (3.3) `\label{B4a}`) coincides for every `ξ : ℝ` with `discreteRUObj k X ξ`. -/
theorem sampleMean_add_inv_mul_sum_quantileLoss_eq_discreteRUObj {n : ℕ} (k : Fin n)
    (X : Fin n → ℝ) (ξ : ℝ) :
    sampleMean X +
        ((n : ℝ) - (k.1 : ℝ))⁻¹ * (∑ i : Fin n, quantileLoss ((k.1 : ℝ) / (n : ℝ)) (X i - ξ)) =
      discreteRUObj k X ξ := by
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_le k.1 |>.trans_lt k.2)
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnk : (n : ℝ) * (1 - (k.1 : ℝ) / (n : ℝ)) = (n : ℝ) - (k.1 : ℝ) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hn_cast]
  have hα : (k.1 : ℝ) / (n : ℝ) ≠ 1 :=
    ((div_lt_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (Nat.cast_lt.mpr k.2)).ne
  rw [← hnk, sampleMean_add_inv_mul_sum_quantileLoss_eq hn X hα ξ, hnk, discreteRUObj_apply]

/-- **Theorem 3.1 (`\label{th:1}`, equation (3.3) `\label{B4a}`, integer-tail attainment)**:
for `k : Fin n` and `α = k / n`, evaluating the empirical check-loss estimator at
`ξ = TauCeti.orderStatistic k X` yields `ProbabilityTheory.discreteCVaR k X`. -/
theorem sampleMean_add_inv_mul_sum_quantileLoss_orderStatistic {n : ℕ} (k : Fin n)
    (X : Fin n → ℝ) :
    sampleMean X +
        ((n : ℝ) - (k.1 : ℝ))⁻¹ *
          (∑ i : Fin n, quantileLoss ((k.1 : ℝ) / (n : ℝ)) (X i - TauCeti.orderStatistic k X)) =
      discreteCVaR k X := by
  rw [sampleMean_add_inv_mul_sum_quantileLoss_eq_discreteRUObj,
    discreteRUObj_orderStatistic_eq_discreteCVaR]

/-- **Theorem 3.1 (`\label{th:1}`, equation (3.3) `\label{B4a}`, integer-tail minimum)**:
for `k : Fin n` and `α = k / n`, the minimum over `ξ ∈ ℝ` of the empirical check-loss objective
equals `discreteCVaR k X = (n - k)⁻¹ ∑_{j ≥ k} X_{(j)}`. -/
theorem isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss {n : ℕ} (k : Fin n)
    (X : Fin n → ℝ) :
    IsLeast
      (Set.range fun ξ : ℝ ↦
        sampleMean X +
          ((n : ℝ) - (k.1 : ℝ))⁻¹ * (∑ i : Fin n, quantileLoss ((k.1 : ℝ) / (n : ℝ)) (X i - ξ)))
      (discreteCVaR k X) := by
  have hfun :
      (fun ξ : ℝ ↦
        sampleMean X +
          ((n : ℝ) - (k.1 : ℝ))⁻¹ * (∑ i : Fin n, quantileLoss ((k.1 : ℝ) / (n : ℝ)) (X i - ξ))) =
      discreteRUObj k X :=
    funext (sampleMean_add_inv_mul_sum_quantileLoss_eq_discreteRUObj k X)
  rw [hfun]
  exact isLeast_range_discreteRUObj k X

/-- **Counterexample 1 to printed equation (3.3) `\label{B4a}`** (lower summation limit, see
`README.md#formalization-notes` Item 1):
For `n = 4`, `α = 3 / 4`, and the strictly increasing positive sample `X = (1, 2, 3, 4)`, the
minimized empirical check-loss objective, `discreteCVaR 3 X`, and
`expectedShortfall (empiricalMeasure Finset.univ X) (3 / 4)` all equal `4`, whereas summing from
the printed 1-indexed lower limit `i = ⌊n(1 - α)⌋ = 1` to `4` yields `1 + 2 + 3 + 4 = 10 ≠ 4`. -/
theorem printed_eq_B4a_counterexample :
    let X : Fin 4 → ℝ := fun i ↦ (i.1 : ℝ) + 1
    let k : Fin 4 := ⟨3, by decide⟩
    let α : ℝ := 3 / 4
    StrictMono X ∧
      (∀ i, 0 < X i) ∧
      sampleMean X +
          ((4 : ℝ) * (1 - α))⁻¹ *
            (∑ i : Fin 4, quantileLoss α (X i - TauCeti.orderStatistic k X)) = 4 ∧
      discreteCVaR k X = 4 ∧
      expectedShortfall (empiricalMeasure Finset.univ X) α = 4 ∧
      ((⌊(4 : ℝ) * (1 - α)⌋₊ : ℝ)⁻¹) * (∑ j : Fin 4, TauCeti.orderStatistic j X) = 10 ∧
      sampleMean X +
          ((4 : ℝ) * (1 - α))⁻¹ *
            (∑ i : Fin 4, quantileLoss α (X i - TauCeti.orderStatistic k X)) ≠
        ((⌊(4 : ℝ) * (1 - α)⌋₊ : ℝ)⁻¹) * (∑ j : Fin 4, TauCeti.orderStatistic j X) := by
  dsimp only
  set X : Fin 4 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hX_strict : StrictMono X := fun i j hij ↦ by
    dsimp [X]; exact add_lt_add_left (Nat.cast_lt.mpr hij) 1
  have hX_pos : ∀ i : Fin 4, 0 < X i := fun i ↦ by dsimp [X]; positivity
  have hord : ∀ j : Fin 4, TauCeti.orderStatistic j X = (j.1 : ℝ) + 1 := fun j ↦ by
    rw [TauCeti.orderStatistic_def]
    have hsort : Tuple.sort X = Equiv.refl (Fin 4) :=
      Tuple.sort_eq_refl_iff_monotone.mpr hX_strict.monotone
    simp [hsort, X]
  have hfloor : ⌊(4 : ℝ) * (1 - (3 / 4 : ℝ))⌋₊ = 1 := by
    rw [show (4 : ℝ) * (1 - (3 / 4 : ℝ)) = (1 : ℕ) by norm_num, Nat.floor_natCast]
  have hmean : sampleMean X = 5 / 2 := by
    rw [sampleMean_def, Fintype.card_fin, Fin.sum_univ_four]
    simp only [X, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num
  have hcheck : ∑ i : Fin 4, quantileLoss (3 / 4) (X i - TauCeti.orderStatistic ⟨3, by decide⟩ X) =
      3 / 2 := by
    rw [hord ⟨3, by decide⟩, Fin.sum_univ_four]
    simp only [X, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num [quantileLoss_def]
  have hcvar : discreteCVaR (⟨3, by decide⟩ : Fin 4) X = 4 := by
    rw [discreteCVaR_apply, Fin.sum_univ_four]
    simp only [hord]
    norm_num
  have hes := (isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss_of_mem_Ioo ⟨3, by decide⟩ X
    (α := (3 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)).2
  have hes_eq : expectedShortfall (empiricalMeasure Finset.univ X) (3 / 4) = 4 := by
    rw [hes, Fin.sum_univ_four]
    simp only [Fin.lt_def, hord]
    norm_num
  have hprinted :
      ((⌊(4 : ℝ) * (1 - (3 / 4 : ℝ))⌋₊ : ℝ)⁻¹) * (∑ j : Fin 4, TauCeti.orderStatistic j X) =
        10 := by
    rw [hfloor, Fin.sum_univ_four]
    simp only [hord]
    norm_num
  refine ⟨hX_strict, hX_pos, ?_, hcvar, hes_eq, hprinted, ?_⟩
  · rw [hmean, hcheck]; norm_num
  · rw [hmean, hcheck, hprinted]; norm_num

/-- **Counterexample 2 to printed equation (3.3) `\label{B4a}`** (non-integer `n(1 - α)`, see
`README.md#formalization-notes` Item 1):
For `n = 4`, `α = 5 / 8`, and the strictly increasing positive sample `X = (1, 2, 3, 4)`, the tail
count is `m = ⌊4(1 - 5/8)⌋ = 1`. The top-`1` order-statistic average is `X_{(3)} = 4`, using
`⌊4(1 - 5/8)⌋⁻¹ = 1` in front of the check-loss minimum gives `17 / 4`, and the literal printed
1-indexed sum from `i = 1` to `4` gives `10`, whereas the true empirical `CVaR` equals `11 / 3`. -/
theorem printed_eq_B4a_nonint_counterexample :
    let X : Fin 4 → ℝ := fun i ↦ (i.1 : ℝ) + 1
    let k : Fin 4 := ⟨2, by decide⟩
    let α : ℝ := 5 / 8
    StrictMono X ∧
      (∀ i, 0 < X i) ∧
      TauCeti.orderStatistic k X = 3 ∧
      TauCeti.orderStatistic ⟨3, by decide⟩ X = 4 ∧
      expectedShortfall (empiricalMeasure Finset.univ X) α = 11 / 3 ∧
      sampleMean X +
          ((4 : ℝ) * (1 - α))⁻¹ *
            (∑ i : Fin 4, quantileLoss α (X i - TauCeti.orderStatistic k X)) = 11 / 3 ∧
      sampleMean X +
          ((⌊(4 : ℝ) * (1 - α)⌋₊ : ℝ)⁻¹) *
            (∑ i : Fin 4, quantileLoss α (X i - TauCeti.orderStatistic k X)) = 17 / 4 ∧
      ((⌊(4 : ℝ) * (1 - α)⌋₊ : ℝ)⁻¹) * (∑ j : Fin 4, TauCeti.orderStatistic j X) = 10 ∧
      expectedShortfall (empiricalMeasure Finset.univ X) α ≠
        ((⌊(4 : ℝ) * (1 - α)⌋₊ : ℝ)⁻¹) * (∑ j : Fin 4, TauCeti.orderStatistic j X) ∧
      expectedShortfall (empiricalMeasure Finset.univ X) α ≠
        sampleMean X +
          ((⌊(4 : ℝ) * (1 - α)⌋₊ : ℝ)⁻¹) *
            (∑ i : Fin 4, quantileLoss α (X i - TauCeti.orderStatistic k X)) ∧
      expectedShortfall (empiricalMeasure Finset.univ X) α ≠
        TauCeti.orderStatistic ⟨3, by decide⟩ X := by
  dsimp only
  set X : Fin 4 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hX_strict : StrictMono X := fun i j hij ↦ by
    dsimp [X]; exact add_lt_add_left (Nat.cast_lt.mpr hij) 1
  have hX_pos : ∀ i : Fin 4, 0 < X i := fun i ↦ by dsimp [X]; positivity
  have hord : ∀ j : Fin 4, TauCeti.orderStatistic j X = (j.1 : ℝ) + 1 := fun j ↦ by
    rw [TauCeti.orderStatistic_def]
    have hsort : Tuple.sort X = Equiv.refl (Fin 4) :=
      Tuple.sort_eq_refl_iff_monotone.mpr hX_strict.monotone
    simp [hsort, X]
  have hfloor : ⌊(4 : ℝ) * (1 - (5 / 8 : ℝ))⌋₊ = 1 := by
    rw [show (4 : ℝ) * (1 - (5 / 8 : ℝ)) = 3 / 2 by norm_num]
    exact Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 3 / 2) |>.mpr ⟨by norm_num, by norm_num⟩
  have hord2 : TauCeti.orderStatistic ⟨2, by decide⟩ X = 3 := by rw [hord]; norm_num
  have hord3 : TauCeti.orderStatistic ⟨3, by decide⟩ X = 4 := by rw [hord]; norm_num
  have hmean : sampleMean X = 5 / 2 := by
    rw [sampleMean_def, Fintype.card_fin, Fin.sum_univ_four]
    simp only [X, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num
  have hsum_check :
      ∑ i : Fin 4,
          quantileLoss (5 / 8) (X i - TauCeti.orderStatistic ⟨2, by decide⟩ X) = 7 / 4 := by
    rw [hord2, Fin.sum_univ_four]
    simp only [X, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num [quantileLoss_def]
  have hres :=
    (isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss_of_mem_Ioo ⟨2, by decide⟩ X
      (α := (5 / 8 : ℝ)) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)).2
  have hes : expectedShortfall (empiricalMeasure Finset.univ X) (5 / 8) = 11 / 3 := by
    rw [hres, Fin.sum_univ_four]
    simp only [Fin.lt_def, hord2, hord]
    norm_num
  have htrue_obj :
      sampleMean X +
          ((4 : ℝ) * (1 - (5 / 8 : ℝ)))⁻¹ *
            (∑ i : Fin 4, quantileLoss (5 / 8) (X i - TauCeti.orderStatistic ⟨2, by decide⟩ X)) =
        11 / 3 := by
    rw [hmean, hsum_check]; norm_num
  have hfloor_obj :
      sampleMean X +
          ((⌊(4 : ℝ) * (1 - (5 / 8 : ℝ))⌋₊ : ℝ)⁻¹) *
            (∑ i : Fin 4, quantileLoss (5 / 8) (X i - TauCeti.orderStatistic ⟨2, by decide⟩ X)) =
        17 / 4 := by
    rw [hfloor, hmean, hsum_check]; norm_num
  have hprinted_sum :
      ((⌊(4 : ℝ) * (1 - (5 / 8 : ℝ))⌋₊ : ℝ)⁻¹) * (∑ j : Fin 4, TauCeti.orderStatistic j X) =
        10 := by
    rw [hfloor, Fin.sum_univ_four]
    simp only [hord]
    norm_num
  refine ⟨hX_strict, hX_pos, hord2, hord3, hes, htrue_obj, hfloor_obj, hprinted_sum, ?_, ?_, ?_⟩
  · rw [hes, hprinted_sum]; norm_num
  · rw [hes, hfloor_obj]; norm_num
  · rw [hes, hord3]; norm_num

/-- **Section 3 standing-hypothesis non-vacuity witness** (`main.tex:123, 173`):
the uniform distribution `P = uniformMeasure 0 1` is a non-atomic nonnegative continuous
probability law with integrable identity, and the strictly increasing sample `X = (1, 2, 3, 4)`
jointly satisfies equation (3.2) and Theorem 3.1. -/
theorem section3_hypotheses_nonvacuous :
    let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let X : Fin 4 → ℝ := fun i ↦ (i.1 : ℝ) + 1
    IsProbabilityMeasure P ∧
      NullSingletonClass P ∧
      Continuous (cdf P) ∧
      Integrable (id : ℝ → ℝ) P ∧
      (∀ᵐ x ∂P, 0 ≤ x) ∧
      StrictMono X ∧
      IsLeast
        (Set.range fun ξ : ℝ ↦
          (1 - (3 / 4 : ℝ))⁻¹ * (∫ ω, quantileLoss (3 / 4) (ω - ξ) ∂P) + ∫ ω, ω ∂P)
        (rvExpectedShortfall P (3 / 4) id) ∧
      ∃ k : Fin 4, (k.1 : ℝ) / 4 ≤ (5 / 8 : ℝ) ∧ (5 / 8 : ℝ) ≤ ((k.1 : ℝ) + 1) / 4 ∧
        expectedShortfall (empiricalMeasure Finset.univ X) (5 / 8) =
          ((4 : ℝ) * (1 - (5 / 8 : ℝ)))⁻¹ *
            (((k.1 : ℝ) + 1 - 4 * (5 / 8 : ℝ)) * TauCeti.orderStatistic k X +
              ∑ j : Fin 4, if k < j then TauCeti.orderStatistic j X else 0) := by
  dsimp only
  set P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  set X : Fin 4 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hnull : NullSingletonClass P := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    exact mul_eq_zero_of_right _
      (measure_mono_null Set.inter_subset_left (measure_singleton (μ := volume) x))⟩
  have hcont : Continuous (cdf P) := by
    have heq : (cdf P : ℝ → ℝ) = fun x ↦ if x ≤ 0 then 0 else if 1 ≤ x then 1 else x := by
      ext x; rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]; simp
    rw [heq]
    have hcont1 : Continuous (fun x : ℝ ↦ if 1 ≤ x then (1 : ℝ) else x) :=
      Continuous.if_le continuous_const continuous_id continuous_const continuous_id
        (fun x hx ↦ hx)
    refine Continuous.if_le continuous_const hcont1 continuous_id continuous_const
      (fun x hx ↦ ?_)
    have hle1 : ¬ 1 ≤ x := by linarith
    simp [hx]
  have hint : Integrable (id : ℝ → ℝ) P :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hnonneg : ∀ᵐ x ∂P, 0 ≤ x :=
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure).mono fun _ hx ↦ hx.1.le
  have hX_strict : StrictMono X := fun i j hij ↦ by
    dsimp [X]; exact add_lt_add_left (Nat.cast_lt.mpr hij) 1
  have h32 := isLeast_range_inv_one_sub_mul_quantileLoss_add_integral hint
    (α := (3 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩
  obtain ⟨k, hklo, hkhi, _, hes⟩ :=
    exists_isLeast_sampleMean_add_inv_mul_sum_quantileLoss (by decide : (4 : ℕ) ≠ 0) X
      (α := (5 / 8 : ℝ)) ⟨by norm_num, by norm_num⟩
  exact ⟨inferInstance, hnull, hcont, hint, hnonneg, hX_strict, h32, k, hklo, hkhi, hes⟩

end Section3

end Papers.arxiv_2212_12419
