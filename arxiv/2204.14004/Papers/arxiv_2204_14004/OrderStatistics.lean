module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Schnabel, Wolfhard Janke, "A simple
   algorithm for uniform sampling on the surface of a hypersphere", arXiv:2204.14004v1,
   https://arxiv.org/abs/2204.14004v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14004.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Data.Fin.Tuple.Spacing
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.Group.TupleSpacings
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Order Statistics, Rescaled Spacings, and Sorting-Permutation Invariance

This module proves the distributional lemmas on order statistics used in the proofs of
correctness for the Schnabel–Janke hypersphere and hyperball samplers (§2.2–§2.3 of
arXiv:2204.14004), under standard Lean axioms.

## Main declarations

- `map_max_pi_betaMeasure`, `map_max_pi_uniformMeasure`: distribution of the maximum of i.i.d.
  power-law `Beta(a, 1)` and `Uniform(0, 1)` random variables (§2.3, L205 & L262).
- `map_orderStatRatioMax_pi_betaMeasure`, `map_orderStatRatioMax_pi_uniformMeasure`: joint
  independence and `Beta((i + 1) * a, 1)` marginals of the order-statistic ratios and maximum
  (§2.3, L207 & L262).
- `prevOrderStat`, `rescaledSpacings`, `rescaledSpacings_apply_eq`: rescaled order-statistic
  spacings divided by the maximum (§2.2, L155).
- `map_rescaledOrderStats_prod_max_uniformMeasure`, `map_rescaledSpacings_prod_max_uniformMeasure`:
  independence of rescaled uniform order statistics / spacings (`Dirichlet(1, …, 1)`) from the
  maximum (`Beta(m + 1, 1)`) (§2.2, L155).
- `measurable_permuteBySort_prod`, `map_permuteBySort_prod`: sorting-permutation matching
  invariance for independent i.i.d. samples paired with an auxiliary real tuple (§2.2, L167 &
  §2.3, L255).
-/

namespace Papers.arxiv_2204_14004

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

public section

/-! ### Private auxiliary lemmas for `betaMeasure a 1` -/

private theorem nullSingletonClass_betaMeasure (a b : ℝ) :
    NullSingletonClass (betaMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [betaMeasure, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, measure_singleton]
  simp

private theorem cdf_betaMeasure_one_right_of_nonpos {a x : ℝ} (ha : 0 < a) (hx : x ≤ 0) :
    cdf (betaMeasure a 1) x = 0 := by
  have _ : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have hle : cdf (betaMeasure a 1) x ≤ cdf (betaMeasure a 1) 0 := monotone_cdf _ hx
  have h0 : cdf (betaMeasure a 1) 0 = 0 := by
    rw [TauCeti.Probability.cdf_betaMeasure_one_right ha ⟨le_rfl, zero_le_one⟩,
      Real.zero_rpow ha.ne']
  exact le_antisymm (by linarith) (cdf_nonneg _ _)

private theorem cdf_betaMeasure_one_right_of_one_le {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    cdf (betaMeasure a 1) x = 1 := by
  have _ : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have hge : cdf (betaMeasure a 1) 1 ≤ cdf (betaMeasure a 1) x := monotone_cdf _ hx
  have h1 : cdf (betaMeasure a 1) 1 = 1 := by
    rw [TauCeti.Probability.cdf_betaMeasure_one_right ha ⟨zero_le_one, le_rfl⟩, Real.one_rpow]
  exact le_antisymm (cdf_le_one _ _) (by linarith)

private theorem betaMeasure_one_right_Iio {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) :
    betaMeasure a 1 (Iio t) = ENNReal.ofReal (t ^ a) := by
  have _ : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have _ : NullSingletonClass (betaMeasure a 1) := nullSingletonClass_betaMeasure a 1
  have hIio : betaMeasure a 1 (Iio t) = betaMeasure a 1 (Iic t) := by
    rw [← Iic_sdiff_right, measure_sdiff_null (measure_singleton t)]
  rw [hIio, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    ← cdf_eq_real, TauCeti.Probability.cdf_betaMeasure_one_right ha ⟨ht.1.le, ht.2.le⟩]

private theorem betaMeasure_one_right_restrict_Iio {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (betaMeasure a 1).restrict (Iio t) =
      ENNReal.ofReal (t ^ a) • (betaMeasure a 1).map (fun w ↦ t * w) := by
  have _ : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have _ : NullSingletonClass (betaMeasure a 1) := nullSingletonClass_betaMeasure a 1
  have hta_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht.1 a
  have hta_ne : ENNReal.ofReal (t ^ a) ≠ 0 := by simp [hta_pos]
  let μ₁ : Measure ℝ := (ENNReal.ofReal (t ^ a))⁻¹ • (betaMeasure a 1).restrict (Iio t)
  let μ₂ : Measure ℝ := (betaMeasure a 1).map (fun w ↦ t * w)
  have hμ₁ : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      betaMeasure_one_right_Iio ha ht]
    exact ENNReal.inv_mul_cancel hta_ne ENNReal.ofReal_ne_top⟩
  have hμ₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul t).aemeasurable).mpr inferInstance
  have heq : μ₁ = μ₂ := by
    refine Measure.eq_of_cdf μ₁ μ₂ ?_
    ext x
    have h1 : cdf μ₁ x = (t ^ a)⁻¹ * (betaMeasure a 1).real (Iic x ∩ Iio t) := by
      rw [cdf_eq_real, measureReal_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Iic, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hta_pos.le, measureReal_def]
    have h2 : cdf μ₂ x = cdf (betaMeasure a 1) (x / t) := by
      rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
      dsimp only [μ₂]
      rw [Measure.map_apply (measurable_const_mul t) measurableSet_Iic,
        show (fun w : ℝ ↦ t * w) ⁻¹' Iic x = Iic (x / t) by
          ext w; exact ⟨fun h ↦ (le_div_iff₀' ht.1).mpr h, fun h ↦ (le_div_iff₀' ht.1).mp h⟩]
    rw [h1, h2]
    rcases le_or_gt x 0 with hx0 | hx0
    · have hz : (betaMeasure a 1).real (Iic x) = 0 := by
        rw [← cdf_eq_real, cdf_betaMeasure_one_right_of_nonpos ha hx0]
      have hzero : (betaMeasure a 1).real (Iic x ∩ Iio t) = 0 :=
        le_antisymm (hz ▸ measureReal_mono inter_subset_left) measureReal_nonneg
      rw [hzero, mul_zero,
        cdf_betaMeasure_one_right_of_nonpos ha (div_nonpos_of_nonpos_of_nonneg hx0 ht.1.le)]
    · rcases le_or_gt x t with hxt | htx
      · have hinter : betaMeasure a 1 (Iic x ∩ Iio t) = betaMeasure a 1 (Iic x) := by
          rcases eq_or_lt_of_le hxt with rfl | hxlt
          · rw [inter_eq_right.mpr Iio_subset_Iic_self, ← Iic_sdiff_right,
              measure_sdiff_null (measure_singleton x)]
          · rw [inter_eq_left.mpr (Iic_subset_Iio.mpr hxlt)]
        rw [measureReal_def, hinter, ← measureReal_def, ← cdf_eq_real,
          TauCeti.Probability.cdf_betaMeasure_one_right ha ⟨hx0.le, hxt.trans ht.2.le⟩,
          TauCeti.Probability.cdf_betaMeasure_one_right ha
            ⟨div_nonneg hx0.le ht.1.le, (div_le_one ht.1).mpr hxt⟩,
          Real.div_rpow hx0.le ht.1.le, div_eq_inv_mul]
      · have hinter : Iic x ∩ Iio t = Iio t :=
          inter_eq_right.mpr (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr htx.le))
        rw [hinter, measureReal_def, betaMeasure_one_right_Iio ha ht,
          ENNReal.toReal_ofReal hta_pos.le, inv_mul_cancel₀ hta_pos.ne',
          cdf_betaMeasure_one_right_of_one_le ha ((one_le_div ht.1).mpr htx.le)]
  calc
    (betaMeasure a 1).restrict (Iio t) = ENNReal.ofReal (t ^ a) • μ₁ := by
      rw [smul_smul, ENNReal.mul_inv_cancel hta_ne ENNReal.ofReal_ne_top, one_smul]
    _ = ENNReal.ofReal (t ^ a) • μ₂ := congrArg (ENNReal.ofReal (t ^ a) • ·) heq

private theorem beta_one_right {a : ℝ} (ha : 0 < a) : beta a 1 = 1 / a := by
  rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne', ha.ne']

private theorem betaPDFReal_one_right {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal a 1 x = a * x ^ (a - 1) := by
  simp [betaPDFReal, hx.1, hx.2, beta_one_right ha]

private theorem betaMeasure_withDensity_pow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (betaMeasure a 1).withDensity
        (fun t ↦ ENNReal.ofReal (((k : ℝ) + 1) * t ^ ((k : ℝ) * a))) =
      betaMeasure (((k : ℝ) + 1) * a) 1 := by
  have hkpos : 0 < ((k : ℝ) + 1) * a := mul_pos (by positivity) ha
  have hmeas2 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (((k : ℝ) + 1) * t ^ ((k : ℝ) * a))) :=
    (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (measurable_betaPDFReal a 1).ennreal_ofReal hmeas2]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with t _ _
  simp only [Pi.mul_apply]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [← ENNReal.ofReal_mul (TauCeti.Probability.betaPDFReal_nonneg ha zero_lt_one t),
      betaPDFReal_one_right ha ht, betaPDFReal_one_right hkpos ht]
    congr 1
    calc
      a * t ^ (a - 1) * (((k : ℝ) + 1) * t ^ ((k : ℝ) * a))
          = ((k : ℝ) + 1) * a * (t ^ (a - 1) * t ^ ((k : ℝ) * a)) := by ring
      _ = ((k : ℝ) + 1) * a * t ^ ((a - 1) + (k : ℝ) * a) := by rw [← Real.rpow_add ht.1]
      _ = ((k : ℝ) + 1) * a * t ^ (((k : ℝ) + 1) * a - 1) := by ring_nf
  · have hnot : ¬ (0 < t ∧ t < 1) := ht
    simp [betaPDFReal, hnot]

private theorem pi_smul_const {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measure.pi (fun i ↦ c • μ i) = c ^ n • Measure.pi μ := by
  have _ : ∀ i, IsFiniteMeasure (c • μ i) := fun i ↦
    ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top (μ i) Set.univ)]⟩
  refine Measure.pi_eq (μ := fun i ↦ c • μ i) fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-! ### Section 1: Maximum of i.i.d. power-law random variables -/

/-- The maximum of `m + 1` i.i.d. `Beta(a, 1)` random variables has law `Beta((m + 1) * a, 1)`. -/
theorem map_max_pi_betaMeasure (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin (m + 1) ↦ betaMeasure a 1).map
        (TauCeti.orderStatistic (Fin.last m)) =
      betaMeasure (((m : ℝ) + 1) * a) 1 := by
  have _ : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have hma : 0 < ((m : ℝ) + 1) * a := mul_pos (by positivity) ha
  have _ : IsProbabilityMeasure (betaMeasure (((m : ℝ) + 1) * a) 1) :=
    isProbabilityMeasureBeta hma zero_lt_one
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin (m + 1) ↦ betaMeasure a 1).map
        (TauCeti.orderStatistic (Fin.last m))) :=
    (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [TauCeti.Probability.cdf_map_orderStatistic_pi]
  simp only [Fin.val_last, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_self, pow_zero, mul_one]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [cdf_betaMeasure_one_right_of_nonpos ha ht0, cdf_betaMeasure_one_right_of_nonpos hma ht0,
      zero_pow (Nat.succ_ne_zero m)]
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [TauCeti.Probability.cdf_betaMeasure_one_right ha ⟨ht0.le, ht1⟩,
        TauCeti.Probability.cdf_betaMeasure_one_right hma ⟨ht0.le, ht1⟩,
        ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, mul_comm, Nat.cast_add, Nat.cast_one]
    · rw [cdf_betaMeasure_one_right_of_one_le ha ht1.le,
        cdf_betaMeasure_one_right_of_one_le hma ht1.le, one_pow]

/-- The maximum of `m + 1` i.i.d. `Uniform(0, 1)` random variables has law `Beta(m + 1, 1)`. -/
theorem map_max_pi_uniformMeasure (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (TauCeti.orderStatistic (Fin.last m)) =
      betaMeasure ((m : ℝ) + 1) 1 := by
  rw [← TauCeti.Probability.betaMeasure_one_one]
  simpa using map_max_pi_betaMeasure m zero_lt_one

/-! ### Section 2: Joint law of order-statistic ratios and maximum (§2.3, L207 & L262) -/

private theorem orderStatistic_of_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (k : Fin n) :
    TauCeti.orderStatistic k x = x k := by
  rw [TauCeti.orderStatistic_def]
  have hid : Monotone (x ∘ (Equiv.refl (Fin n))) := hx.monotone
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hid) k

private theorem orderStatRatioMax_comp_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    orderStatRatioMax (fun i ↦ TauCeti.orderStatistic i x) = orderStatRatioMax x := by
  funext i
  have hord : ∀ k : Fin n,
      TauCeti.orderStatistic k (fun j ↦ TauCeti.orderStatistic j x) =
        TauCeti.orderStatistic k x := fun k ↦ by
    have hcomp : (fun j ↦ TauCeti.orderStatistic j x) = x ∘ Tuple.sort x :=
      funext fun j ↦ TauCeti.orderStatistic_def j x
    rw [hcomp, TauCeti.orderStatistic_comp_perm]
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [orderStatRatioMax_last, orderStatRatioMax_last, hord]
    · rw [orderStatRatioMax_castSucc, orderStatRatioMax_castSucc, hord, hord]

private theorem strictMono_snoc_iff {m : ℕ} (y' : Fin (m + 1) → ℝ) (t : ℝ) :
    StrictMono (Fin.snoc y' t) ↔ StrictMono y' ∧ ∀ j : Fin (m + 1), y' j < t := by
  constructor
  · intro h
    refine ⟨fun a b hab ↦ ?_, fun j ↦ ?_⟩
    · simpa using h (Fin.castSucc_lt_castSucc_iff.mpr hab)
    · simpa using h (Fin.castSucc_lt_last j)
  · rintro ⟨hy, hlt⟩ a b
    refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · refine Fin.lastCases ?_ (fun a' hab ↦ ?_) a
      · intro hab; exact absurd hab (lt_irrefl _)
      · simpa using hlt a'
    · refine Fin.lastCases ?_ (fun a' hab ↦ ?_) a
      · intro hab; exact absurd hab (not_lt_of_ge (Fin.le_last _))
      · simpa using hy (Fin.castSucc_lt_castSucc_iff.mp hab)

private theorem orderStatRatioMax_snoc_smul {m : ℕ} {t : ℝ} (ht : 0 < t)
    {w : Fin (m + 1) → ℝ} (hw : StrictMono w) (hw1 : ∀ j, w j < 1) :
    orderStatRatioMax (Fin.snoc (t • w) t) = Fin.snoc (orderStatRatioMax w) t := by
  have htw : StrictMono (t • w) := fun a b hab ↦ mul_lt_mul_of_pos_left (hw hab) ht
  have hlt : ∀ j : Fin (m + 1), (t • w) j < t := fun j ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using mul_lt_mul_of_pos_left (hw1 j) ht
  have hsnoc : StrictMono (Fin.snoc (t • w) t) := (strictMono_snoc_iff (t • w) t).mpr ⟨htw, hlt⟩
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [orderStatRatioMax_last, orderStatistic_of_strictMono hsnoc, Fin.snoc_last, Fin.snoc_last]
  · rw [orderStatRatioMax_castSucc, orderStatistic_of_strictMono hsnoc,
      orderStatistic_of_strictMono hsnoc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hls : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [hls, Fin.snoc_last, orderStatRatioMax_last, orderStatistic_of_strictMono hw,
        Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ht.ne']
    · have hsc : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hsc, Fin.snoc_castSucc, orderStatRatioMax_castSucc, orderStatistic_of_strictMono hw,
        orderStatistic_of_strictMono hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_div_mul_left _ _ ht.ne']

private theorem map_orderStatRatioMax_strictMono_betaMeasure (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ((m + 1).factorial •
        (Measure.pi fun _ : Fin (m + 1) ↦ betaMeasure a 1).restrict {y | StrictMono y}).map
        orderStatRatioMax =
      Measure.pi (fun i : Fin (m + 1) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * a) 1) := by
  have _ : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  induction m with
  | zero =>
    have huniv : {y : Fin 1 → ℝ | StrictMono y} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
    have hid : orderStatRatioMax (m := 1) = id := by
      funext y i
      have hi : i = Fin.last 0 := Fin.eq_zero i
      subst hi
      rw [orderStatRatioMax_last, TauCeti.orderStatistic_def]
      exact congrArg y (Subsingleton.elim _ _)
    rw [huniv, Measure.restrict_univ, Nat.factorial_one, one_smul, hid, Measure.map_id]
    congr 1; funext i; cases Fin.eq_zero i; simp
  | succ m ih =>
    have _ : ∀ i : Fin (m + 2), IsProbabilityMeasure (betaMeasure (((i : ℕ) + 1 : ℝ) * a) 1) :=
      fun i ↦ isProbabilityMeasureBeta (mul_pos (by positivity) ha) zero_lt_one
    have _ : ∀ i : Fin (m + 1), IsProbabilityMeasure (betaMeasure (((i : ℕ) + 1 : ℝ) * a) 1) :=
      fun i ↦ isProbabilityMeasureBeta (mul_pos (by positivity) ha) zero_lt_one
    let ν := betaMeasure a 1
    let ρm := Measure.pi (fun _ : Fin (m + 1) ↦ ν)
    let ρm1 := Measure.pi (fun _ : Fin (m + 2) ↦ ν)
    let πm := Measure.pi (fun i : Fin (m + 1) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * a) 1)
    let πm1 := Measure.pi (fun i : Fin (m + 2) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * a) 1)
    let e : (Fin (m + 2) → ℝ) ≃ᵐ ℝ × (Fin (m + 1) → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
    have he_symm : ∀ (t : ℝ) (y' : Fin (m + 1) → ℝ), e.symm (t, y') = Fin.snoc y' t := fun t y' ↦ by
      funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmp_lhs : MeasurePreserving e.symm (ν.prod ρm) ρm1 :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ν) (Fin.last (m + 1))).symm
    have hmp_rhs :
        MeasurePreserving e.symm
          ((betaMeasure (((m + 1 : ℕ) + 1 : ℝ) * a) 1).prod πm) πm1 := by
      have h := (measurePreserving_piFinSuccAbove
        (fun i : Fin (m + 2) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * a) 1) (Fin.last (m + 1))).symm
      convert h using 2
      · simp [Fin.val_last]
      · dsimp only [πm]; congr 1; funext j; simp [Fin.succAbove_last]
    have hsm1 : MeasurableSet {y : Fin (m + 2) → ℝ | StrictMono y} :=
      TauCeti.measurableSet_setOf_strictMono
    have hsm0 : MeasurableSet {y : Fin (m + 1) → ℝ | StrictMono y} :=
      TauCeti.measurableSet_setOf_strictMono
    refine Measure.ext fun s hs ↦ ?_
    let f : (Fin (m + 2) → ℝ) → ℝ≥0∞ := s.indicator 1
    have hf : Measurable f := measurable_const.indicator hs
    have hg_meas : Measurable (fun y : Fin (m + 2) → ℝ ↦
        {y | StrictMono y}.indicator (fun y ↦ f (orderStatRatioMax y)) y) :=
      (hf.comp measurable_orderStatRatioMax).indicator hsm1
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
      lintegral_map hf measurable_orderStatRatioMax, lintegral_smul_measure,
      ← lintegral_indicator hsm1, ← hmp_lhs.lintegral_comp_emb e.symm.measurableEmbedding,
      lintegral_prod (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        {y | StrictMono y}.indicator (fun y ↦ f (orderStatRatioMax y)) (e.symm p))
        (hg_meas.comp e.symm.measurable).aemeasurable]
    have hinner : ∀ᵐ t ∂ν,
        ((m + 2).factorial : ℝ≥0∞) *
          ∫⁻ y', {y | StrictMono y}.indicator (fun y ↦ f (orderStatRatioMax y))
            (e.symm (t, y')) ∂ρm =
        ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) * t ^ (((m + 1 : ℕ) : ℝ) * a)) *
          ∫⁻ r, f (e.symm (t, r)) ∂πm := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a 1] with t ht
      have hscale :
          ρm.restrict {y' | StrictMono y' ∧ ∀ j, y' j < t} =
            ENNReal.ofReal (t ^ (((m + 1 : ℕ) : ℝ) * a)) •
              (ρm.restrict {w | StrictMono w}).map (fun w ↦ t • w) := by
        have hpre : (fun w : Fin (m + 1) → ℝ ↦ t • w) ⁻¹' {y' | StrictMono y'} =
            {w | StrictMono w} := by
          ext w
          exact ⟨fun h a b hab ↦ lt_of_mul_lt_mul_left (h hab) ht.1.le,
            fun h a b hab ↦ mul_lt_mul_of_pos_left (h hab) ht.1⟩
        have hpow : (ENNReal.ofReal (t ^ a)) ^ (m + 1) =
            ENNReal.ofReal (t ^ (((m + 1 : ℕ) : ℝ) * a)) := by
          rw [← ENNReal.ofReal_pow (Real.rpow_nonneg ht.1.le a), ← Real.rpow_natCast,
            ← Real.rpow_mul ht.1.le, mul_comm]
        have _ : ∀ _ : Fin (m + 1), IsProbabilityMeasure (ν.map (fun w ↦ t * w)) :=
          fun _ ↦ (Measure.isProbabilityMeasure_map_iff
            (measurable_const_mul t).aemeasurable).mpr inferInstance
        have hpi_map : Measure.pi (fun _ : Fin (m + 1) ↦ ν.map (fun w ↦ t * w)) =
            ρm.map (fun w ↦ t • w) :=
          (Measure.pi_map_pi (fun _ ↦ (measurable_const_mul t).aemeasurable)).symm
        have hν_res : ν.restrict (Iio t) = ENNReal.ofReal (t ^ a) • ν.map (fun w ↦ t * w) :=
          betaMeasure_one_right_restrict_Iio ha ht
        rw [show {y' : Fin (m + 1) → ℝ | StrictMono y' ∧ ∀ j, y' j < t} =
            {y' | StrictMono y'} ∩ Set.univ.pi (fun _ ↦ Iio t) by ext; simp,
          ← Measure.restrict_restrict hsm0, Measure.restrict_pi_pi]
        simp_rw [hν_res]
        rw [pi_smul_const _ ENNReal.ofReal_ne_top, hpow, hpi_map, Measure.restrict_smul,
          Measure.restrict_map (measurable_const_smul t) hsm0, hpre]
      have hind_eq : (fun y' : Fin (m + 1) → ℝ ↦
          {y | StrictMono y}.indicator (fun y ↦ f (orderStatRatioMax y)) (e.symm (t, y'))) =
          {y' | StrictMono y' ∧ ∀ j, y' j < t}.indicator
            (fun y' ↦ f (orderStatRatioMax (Fin.snoc y' t))) := by
        funext y'; rw [he_symm]
        by_cases h : StrictMono y' ∧ ∀ j, y' j < t
        · simp [h, (strictMono_snoc_iff y' t).mpr h]
        · have h' : ¬ StrictMono (Fin.snoc y' t) := fun hs' ↦ h ((strictMono_snoc_iff y' t).mp hs')
          simp [h, h']
      have hmeas_box : MeasurableSet {y' : Fin (m + 1) → ℝ | StrictMono y' ∧ ∀ j, y' j < t} := by
        rw [show {y' : Fin (m + 1) → ℝ | StrictMono y' ∧ ∀ j, y' j < t} =
            {y' | StrictMono y'} ∩ ⋂ j : Fin (m + 1), {y' | y' j < t} by ext; simp]
        exact hsm0.inter (MeasurableSet.iInter fun j ↦
          measurableSet_lt (measurable_pi_apply j) measurable_const)
      have hsnoc_meas : Measurable (fun y' : Fin (m + 1) → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) y' t) := by
        rw [show (fun y' : Fin (m + 1) → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) y' t) =
            fun y' ↦ e.symm (t, y') from funext fun y' ↦ (he_symm t y').symm]
        exact e.symm.measurable.comp (measurable_const.prodMk measurable_id)
      have hfsnoc_meas : Measurable (fun y' : Fin (m + 1) → ℝ ↦
          f (orderStatRatioMax (Fin.snoc (α := fun _ ↦ ℝ) y' t))) :=
        hf.comp (measurable_orderStatRatioMax.comp hsnoc_meas)
      rw [hind_eq, lintegral_indicator hmeas_box, hscale, lintegral_smul_measure, smul_eq_mul,
        lintegral_map hfsnoc_meas (measurable_const_smul t)]
      have hae_w : ∀ᵐ w ∂(ρm.restrict {w | StrictMono w}),
          f (orderStatRatioMax (Fin.snoc (t • w) t)) = f (e.symm (t, orderStatRatioMax w)) := by
        have hae_Ioo : ∀ᵐ w ∂ρm, ∀ j : Fin (m + 1), w j ∈ Ioo (0 : ℝ) 1 :=
          ae_all_iff.mpr fun j ↦
            (measurePreserving_eval (fun _ : Fin (m + 1) ↦ ν) j).quasiMeasurePreserving.ae
              (TauCeti.Probability.ae_mem_Ioo_betaMeasure a 1)
        filter_upwards [ae_restrict_mem hsm0, ae_restrict_of_ae hae_Ioo] with w hw hwIoo
        rw [orderStatRatioMax_snoc_smul ht.1 hw (fun j ↦ (hwIoo j).2), he_symm]
      rw [lintegral_congr_ae hae_w]
      have hfac : ((m + 2).factorial : ℝ≥0∞) =
          ENNReal.ofReal (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ≥0∞) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
          show ((m + 1 : ℕ) : ℝ) + 1 = (m + 2 : ℕ) by push_cast; ring, ENNReal.ofReal_natCast]
      have hft : Measurable (fun r : Fin (m + 1) → ℝ ↦ f (e.symm (t, r))) :=
        hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
      calc
        ((m + 2).factorial : ℝ≥0∞) * (ENNReal.ofReal (t ^ (((m + 1 : ℕ) : ℝ) * a)) *
              ∫⁻ w in {w | StrictMono w}, f (e.symm (t, orderStatRatioMax w)) ∂ρm)
            = ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) * t ^ (((m + 1 : ℕ) : ℝ) * a)) *
              (((m + 1).factorial : ℝ≥0∞) *
                ∫⁻ w in {w | StrictMono w}, f (e.symm (t, orderStatRatioMax w)) ∂ρm) := by
              rw [hfac, ENNReal.ofReal_mul (by positivity)]; ring
        _ = ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) * t ^ (((m + 1 : ℕ) : ℝ) * a)) *
              ∫⁻ r, f (e.symm (t, r)) ∂πm := by
              congr 1
              rw [← nsmul_eq_mul, ← lintegral_smul_measure,
                ← lintegral_map hft measurable_orderStatRatioMax, ih]
    have hprod_meas : Measurable (fun x : ℝ ↦
        ∫⁻ y : Fin (m + 1) → ℝ,
          {y | StrictMono y}.indicator (fun y ↦ f (orderStatRatioMax y)) (e.symm (x, y)) ∂ρm) :=
      (hg_meas.comp e.symm.measurable).lintegral_prod_right'
    rw [nsmul_eq_mul, ← lintegral_const_mul _ hprod_meas, lintegral_congr_ae hinner]
    have hd_meas : Measurable (fun t : ℝ ↦
        ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) * t ^ (((m + 1 : ℕ) : ℝ) * a))) :=
      (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
    have hint_meas : Measurable (fun t : ℝ ↦ ∫⁻ r, f (e.symm (t, r)) ∂πm) :=
      (hf.comp e.symm.measurable).lintegral_prod_right'
    have hwd : ∫⁻ t, ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) * t ^ (((m + 1 : ℕ) : ℝ) * a)) *
        ∫⁻ r, f (e.symm (t, r)) ∂πm ∂ν =
        ∫⁻ t, ∫⁻ r, f (e.symm (t, r)) ∂πm ∂(ν.withDensity (fun t ↦
          ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) * t ^ (((m + 1 : ℕ) : ℝ) * a)))) :=
      (lintegral_withDensity_eq_lintegral_mul ν hd_meas hint_meas).symm
    rw [hwd, betaMeasure_withDensity_pow ha (m + 1),
      ← lintegral_prod (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ f (e.symm p))
        (hf.comp e.symm.measurable).aemeasurable,
      hmp_rhs.lintegral_comp_emb e.symm.measurableEmbedding]

/-- Joint independence and `Beta((i + 1) * a, 1)` distributions of the order-statistic ratios
and maximum of `m + 1` i.i.d. `Beta(a, 1)` random variables. -/
theorem map_orderStatRatioMax_pi_betaMeasure (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin (m + 1) ↦ betaMeasure a 1).map orderStatRatioMax =
      Measure.pi (fun i : Fin (m + 1) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * a) 1) := by
  have _ : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have _ : NullSingletonClass (betaMeasure a 1) := nullSingletonClass_betaMeasure a 1
  have hcomp : orderStatRatioMax =
      orderStatRatioMax ∘ (fun (x : Fin (m + 1) → ℝ) i ↦ TauCeti.orderStatistic i x) :=
    funext fun x ↦ (orderStatRatioMax_comp_orderStatistic x).symm
  conv_lhs => rw [hcomp]
  rw [← Measure.map_map measurable_orderStatRatioMax
      (Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i),
    TauCeti.Probability.map_orderStatistics_pi,
    map_orderStatRatioMax_strictMono_betaMeasure m ha]

/-- Joint independence and `Beta(i + 1, 1)` distributions of the order-statistic ratios and
maximum of `m + 1` i.i.d. `Uniform(0, 1)` random variables. -/
theorem map_orderStatRatioMax_pi_uniformMeasure (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).map
        orderStatRatioMax =
      Measure.pi (fun i : Fin (m + 1) ↦ betaMeasure ((i : ℕ) + 1 : ℝ) 1) := by
  rw [← TauCeti.Probability.betaMeasure_one_one]
  simpa using map_orderStatRatioMax_pi_betaMeasure m zero_lt_one

/-! ### Section 3: Rescaled uniform order statistics and spacings -/

/-- Previous order statistic `x_(i-1)`, with `x_(-1) := 0`. -/
noncomputable def prevOrderStat {m : ℕ} (u : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : 0 < i.1 then TauCeti.orderStatistic ⟨i.1 - 1, by omega⟩ u else 0

theorem prevOrderStat_def {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    prevOrderStat u i =
      if h : 0 < i.1 then TauCeti.orderStatistic ⟨i.1 - 1, by omega⟩ u else 0 := by rfl

@[simp]
theorem prevOrderStat_zero {m : ℕ} (u : Fin (m + 1) → ℝ) :
    prevOrderStat u 0 = 0 := by simp [prevOrderStat]

@[simp]
theorem prevOrderStat_succ {m : ℕ} (u : Fin (m + 1) → ℝ) (i : Fin m) :
    prevOrderStat u i.succ = TauCeti.orderStatistic i.castSucc u := by
  simp only [prevOrderStat, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl

/-- Rescaled spacings of `m + 1` order statistics divided by their maximum. -/
noncomputable def rescaledSpacings {m : ℕ} (u : Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (TauCeti.tupleSpacings 0 1
    (fun i : Fin m ↦
      TauCeti.orderStatistic i.castSucc u / TauCeti.orderStatistic (Fin.last m) u))

theorem rescaledSpacings_def {m : ℕ} (u : Fin (m + 1) → ℝ) :
    rescaledSpacings u =
      WithLp.toLp 2 (TauCeti.tupleSpacings 0 1
        (fun i : Fin m ↦
          TauCeti.orderStatistic i.castSucc u / TauCeti.orderStatistic (Fin.last m) u)) := by rfl

theorem measurable_rescaledSpacings {m : ℕ} :
    Measurable (rescaledSpacings (m := m)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable.comp
    ((TauCeti.measurable_tupleSpacings 0 1).comp
      (Measurable.of_eval fun i : Fin m ↦
        (TauCeti.measurable_orderStatistic i.castSucc).div
          (TauCeti.measurable_orderStatistic (Fin.last m))))

/-- Explicit coordinate formula for `rescaledSpacings` whenever the maximum is nonzero. -/
theorem rescaledSpacings_apply_eq {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu : TauCeti.orderStatistic (Fin.last m) u ≠ 0) (i : Fin (m + 1)) :
    rescaledSpacings u i =
      (TauCeti.orderStatistic i u - prevOrderStat u i) /
        TauCeti.orderStatistic (Fin.last m) u := by
  cases m with
  | zero =>
    cases Fin.eq_zero i
    rw [rescaledSpacings_def]
    change TauCeti.tupleSpacings 0 1 _ 0 = _
    rw [TauCeti.tupleSpacings_empty, sub_zero, prevOrderStat_zero, sub_zero]
    exact (div_self hu).symm
  | succ m =>
    rw [rescaledSpacings_def]
    change TauCeti.tupleSpacings 0 1 _ i = _
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [TauCeti.tupleSpacings_zero, prevOrderStat_zero, sub_zero, sub_zero]; rfl
    · refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · have hls : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
        rw [hls, TauCeti.tupleSpacings_last, ← hls, prevOrderStat_succ, hls]
        field_simp [hu]
      · rw [TauCeti.tupleSpacings_castSucc_succ, prevOrderStat_succ, sub_div,
          show k.succ.castSucc = k.castSucc.succ by ext; simp]

private def ratioToOrderStats {m : ℕ} (r : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∏ j : Fin m with k.1 ≤ j.1, r j

private theorem measurable_ratioToOrderStats {m : ℕ} :
    Measurable (ratioToOrderStats (m := m)) :=
  Measurable.of_eval fun _ ↦ Finset.measurable_prod _ fun j _ ↦ measurable_pi_apply j

private theorem ratioToOrderStats_orderStatRatioMax {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv : ∀ k : Fin (m + 1), TauCeti.orderStatistic k v ≠ 0) :
    ratioToOrderStats (orderStatRatioMax v) = fun k ↦ TauCeti.orderStatistic k v := by
  funext k; unfold ratioToOrderStats
  rw [Finset.prod_filter, Fin.prod_univ_castSucc]
  have hk : k.1 ≤ (Fin.last m).1 := by simp [Fin.last]; omega
  simp only [hk, ↓reduceIte, Fin.val_castSucc]
  rw [← Finset.prod_filter, prod_orderStatRatioMax_eq_div_max hv k, orderStatRatioMax_last,
    div_mul_cancel₀ _ (hv (Fin.last m))]

private theorem ratioToOrderStats_init_orderStatRatioMax {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu : ∀ k : Fin (m + 1), TauCeti.orderStatistic k u ≠ 0) :
    ratioToOrderStats (Fin.init (orderStatRatioMax u)) =
      fun i : Fin m ↦
        TauCeti.orderStatistic i.castSucc u / TauCeti.orderStatistic (Fin.last m) u :=
  funext fun i ↦ prod_orderStatRatioMax_eq_div_max hu i.castSucc

/-- Rescaling the first `m` order statistics of `m + 1` i.i.d. `Uniform(0, 1)` variables by their
maximum yields the order statistics of `m` i.i.d. `Uniform(0, 1)` variables, independently of the
maximum `Beta(m + 1, 1)`. -/
theorem map_rescaledOrderStats_prod_max_uniformMeasure (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u ↦ (fun i : Fin m ↦
          TauCeti.orderStatistic i.castSucc u / TauCeti.orderStatistic (Fin.last m) u,
          TauCeti.orderStatistic (Fin.last m) u)) =
      ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun v i ↦ TauCeti.orderStatistic i v)).prod
        (betaMeasure ((m : ℝ) + 1) 1) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  have hU_eq : U = betaMeasure 1 1 := TauCeti.Probability.betaMeasure_one_one.symm
  have _ : IsProbabilityMeasure U := hU_eq ▸ isProbabilityMeasureBeta zero_lt_one zero_lt_one
  have _ : ∀ k : ℕ, IsProbabilityMeasure (betaMeasure ((k : ℝ) + 1) 1) :=
    fun k ↦ isProbabilityMeasureBeta (by positivity) zero_lt_one
  have hae_pos : ∀ {n : ℕ}, ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ U),
      ∀ k : Fin n, TauCeti.orderStatistic k u ≠ 0 := by
    intro n
    have hae_all : ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ U), ∀ j : Fin n, u j ∈ Ioo (0 : ℝ) 1 :=
      ae_all_iff.mpr fun j ↦ by
        have hmpj := measurePreserving_eval (fun _ : Fin n ↦ U) j
        rw [hU_eq] at hmpj ⊢
        exact hmpj.quasiMeasurePreserving.ae (TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 1)
    filter_upwards [hae_all] with u hu k
    rw [TauCeti.orderStatistic_def]
    exact (hu (Tuple.sort u k)).1.ne'
  let split : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ := fun r ↦ (Fin.init r, r (Fin.last m))
  have hsplit_meas : Measurable split :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last m))
  have hsplit_law :
      (Measure.pi fun i : Fin (m + 1) ↦ betaMeasure ((i : ℕ) + 1 : ℝ) 1).map split =
        (Measure.pi fun i : Fin m ↦ betaMeasure ((i : ℕ) + 1 : ℝ) 1).prod
          (betaMeasure ((m : ℝ) + 1) 1) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have hmp := measurePreserving_piFinSuccAbove
      (fun i : Fin (m + 1) ↦ betaMeasure ((i : ℕ) + 1 : ℝ) 1) (Fin.last m)
    rw [show split = Prod.swap ∘ e by funext r; ext <;> simp [split, e, Fin.init],
      ← Measure.map_map measurable_swap e.measurable, hmp.map_eq, Measure.prod_swap]
    congr 1; congr 1; funext i; simp [Fin.succAbove_last]
  have hae_eq :
      (fun u : Fin (m + 1) → ℝ ↦
          (fun i : Fin m ↦
            TauCeti.orderStatistic i.castSucc u / TauCeti.orderStatistic (Fin.last m) u,
            TauCeti.orderStatistic (Fin.last m) u)) =ᵐ[Measure.pi fun _ : Fin (m + 1) ↦ U]
        (Prod.map ratioToOrderStats id ∘ split) ∘ orderStatRatioMax := by
    filter_upwards [hae_pos (n := m + 1)] with u hu
    simp only [Function.comp_apply, Prod.map_apply, id_eq, split]
    rw [ratioToOrderStats_init_orderStatRatioMax hu, orderStatRatioMax_last]
  rw [Measure.map_congr hae_eq,
    ← Measure.map_map ((measurable_ratioToOrderStats.prodMap measurable_id).comp hsplit_meas)
      measurable_orderStatRatioMax,
    map_orderStatRatioMax_pi_uniformMeasure m,
    ← Measure.map_map (measurable_ratioToOrderStats.prodMap measurable_id) hsplit_meas,
    hsplit_law, ← Measure.map_prod_map _ _ measurable_ratioToOrderStats measurable_id,
    Measure.map_id]
  congr 1
  cases m with
  | zero =>
    have _ : IsProbabilityMeasure
        ((Measure.pi fun i : Fin 0 ↦ betaMeasure ((i : ℕ) + 1 : ℝ) 1).map ratioToOrderStats) :=
      (Measure.isProbabilityMeasure_map_iff measurable_ratioToOrderStats.aemeasurable).mpr
        inferInstance
    have _ : IsProbabilityMeasure
        ((Measure.pi fun _ : Fin 0 ↦ U).map (fun v i ↦ TauCeti.orderStatistic i v)) :=
      (Measure.isProbabilityMeasure_map_iff
        (Measurable.of_eval fun i ↦ Fin.elim0 i).aemeasurable).mpr inferInstance
    refine Measure.ext fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hs, measure_univ, measure_univ]
  | succ n =>
    have hae_v :
        (fun (v : Fin (n + 1) → ℝ) k ↦ TauCeti.orderStatistic k v) =ᵐ[Measure.pi fun _ ↦ U]
          ratioToOrderStats ∘ orderStatRatioMax := by
      filter_upwards [hae_pos (n := n + 1)] with v hv
      exact (ratioToOrderStats_orderStatRatioMax hv).symm
    rw [Measure.map_congr hae_v,
      ← Measure.map_map measurable_ratioToOrderStats measurable_orderStatRatioMax,
      map_orderStatRatioMax_pi_uniformMeasure n]

/-- Rescaled spacings of `m + 1` i.i.d. `Uniform(0, 1)` order statistics are `Dirichlet(1, …, 1)`
and independent of the maximum `Beta(m + 1, 1)`. -/
theorem map_rescaledSpacings_prod_max_uniformMeasure (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u ↦ (rescaledSpacings u, TauCeti.orderStatistic (Fin.last m) u)) =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ 1)).prod
        (betaMeasure ((m : ℝ) + 1) 1) := by
  let φ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ WithLp.toLp 2 (TauCeti.tupleSpacings 0 1 x)
  have hφ : Measurable φ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable.comp
      (TauCeti.measurable_tupleSpacings 0 1)
  have hbase_meas : Measurable (fun u : Fin (m + 1) → ℝ ↦
      (fun i : Fin m ↦
        TauCeti.orderStatistic i.castSucc u / TauCeti.orderStatistic (Fin.last m) u,
        TauCeti.orderStatistic (Fin.last m) u)) :=
    (Measurable.of_eval fun i : Fin m ↦
      (TauCeti.measurable_orderStatistic i.castSucc).div
        (TauCeti.measurable_orderStatistic (Fin.last m))).prodMk
      (TauCeti.measurable_orderStatistic (Fin.last m))
  have _ : IsProbabilityMeasure (betaMeasure ((m : ℝ) + 1) 1) :=
    isProbabilityMeasureBeta (by positivity) zero_lt_one
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.betaMeasure_one_one ▸ isProbabilityMeasureBeta zero_lt_one zero_lt_one
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun v i ↦ TauCeti.orderStatistic i v)) :=
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i).aemeasurable).mpr
        inferInstance
  change (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).map
      (Prod.map φ id ∘ fun u ↦
        (fun i : Fin m ↦
          TauCeti.orderStatistic i.castSucc u / TauCeti.orderStatistic (Fin.last m) u,
          TauCeti.orderStatistic (Fin.last m) u)) = _
  rw [← Measure.map_map (hφ.prodMap measurable_id) hbase_meas,
    map_rescaledOrderStats_prod_max_uniformMeasure m,
    ← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id,
    Measure.map_map hφ (Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i)]
  congr 1
  exact TauCeti.Probability.map_tupleSpacings_orderStatistics_pi_uniformMeasure m

/-! ### Section 4: Sorting-permutation matching invariance -/

/-- Measurability of permuting a tuple by the sorting permutation of an auxiliary real tuple. -/
theorem measurable_permuteBySort_prod {α : Type*} [MeasurableSpace α] {m : ℕ} :
    Measurable (fun q : (Fin m → α) × (Fin m → ℝ) ↦
      (fun i ↦ q.1 (Tuple.sort q.2 i), q.2)) := by
  classical
  have hpiece : ∀ σ : Equiv.Perm (Fin m), MeasurableSet {r : Fin m → ℝ | Tuple.sort r = σ} := by
    intro σ
    have heq : {r : Fin m → ℝ | Tuple.sort r = σ} =
        ⋂ a : Fin m, ⋂ b : Fin m,
          if a < b then
            if σ a < σ b then {r | r (σ a) ≤ r (σ b)} else {r | r (σ a) < r (σ b)}
          else Set.univ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [eq_comm, Tuple.eq_sort_iff, Tuple.isStable_iff]
      constructor
      · rintro ⟨hmono, hstab⟩ a b
        split_ifs with hab hσ
        · exact hmono hab.le
        · refine lt_of_le_of_ne (hmono hab.le) fun heq' ↦ hσ ?_
          exact lt_of_le_of_ne ((hstab heq').mpr (by simpa using hab.le))
            fun h ↦ hab.ne (σ.injective h)
        · trivial
      · intro h
        refine ⟨fun a b hab ↦ ?_, fun x y hxy ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩⟩
        · rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hab' := h a b; simp only [hlt, ↓reduceIte] at hab'
            by_cases hσ : σ a < σ b
            · simpa [hσ] using hab'
            · exact le_of_lt (by simpa [hσ] using hab')
        · by_contra hlt; push Not at hlt
          have hab' := h (σ⁻¹ y) (σ⁻¹ x)
          have hnot : ¬ σ (σ⁻¹ y) < σ (σ⁻¹ x) := by simpa using hle
          simp only [hlt, hnot, ↓reduceIte, Set.mem_ofPred_eq] at hab'
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hab'
          exact hab'.ne hxy.symm
        · by_contra hlt; push Not at hlt
          have hlt' : σ⁻¹ x < σ⁻¹ y :=
            lt_of_le_of_ne hle fun h ↦ hlt.ne' (σ⁻¹.injective h)
          have hab' := h (σ⁻¹ x) (σ⁻¹ y)
          have hnot : ¬ σ (σ⁻¹ x) < σ (σ⁻¹ y) := by simpa using hlt.le
          simp only [hlt', hnot, ↓reduceIte, Set.mem_ofPred_eq] at hab'
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hab'
          exact hab'.ne hxy
    rw [heq]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
    split_ifs
    · exact measurableSet_le (measurable_pi_apply (σ a)) (measurable_pi_apply (σ b))
    · exact measurableSet_lt (measurable_pi_apply (σ a)) (measurable_pi_apply (σ b))
    · exact MeasurableSet.univ
  refine (Measurable.of_eval fun i ↦ ?_).prodMk measurable_snd
  intro s hs
  rw [show (fun q : (Fin m → α) × (Fin m → ℝ) ↦ q.1 (Tuple.sort q.2 i)) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin m), {q | Tuple.sort q.2 = σ} ∩ {q | q.1 (σ i) ∈ s} by
    ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hq ↦ ⟨Tuple.sort q.2, rfl, hq⟩, fun ⟨σ, hσ, hq⟩ ↦ hσ ▸ hq⟩]
  exact MeasurableSet.iUnion fun σ ↦
    ((hpiece σ).preimage measurable_snd).inter
      (((measurable_pi_apply (σ i)).comp measurable_fst) hs)

/-- Permuting an i.i.d. tuple by the sorting permutation of an independent real tuple leaves the
joint product distribution invariant. -/
theorem map_permuteBySort_prod {α : Type*} [MeasurableSpace α] {m : ℕ}
    (ν : Measure α) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin m → ℝ)) [IsProbabilityMeasure ρ] :
    ((Measure.pi fun _ : Fin m ↦ ν).prod ρ).map
        (fun q ↦ (fun i ↦ q.1 (Tuple.sort q.2 i), q.2)) =
      (Measure.pi fun _ : Fin m ↦ ν).prod ρ := by
  let π := Measure.pi (fun _ : Fin m ↦ ν)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_permuteBySort_prod hs,
    Measure.prod_apply_symm (measurable_permuteBySort_prod hs),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun r ↦ ?_
  let σ : Equiv.Perm (Fin m) := Tuple.sort r
  let T : (Fin m → α) → (Fin m → α) := fun u i ↦ u (σ i)
  have hperm : MeasurePreserving T π π := by
    convert measurePreserving_piCongrLeft (fun _ : Fin m ↦ ν) σ.symm using 1
    funext u i; simp [T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hslice : MeasurableSet ((fun u : Fin m → α ↦ (u, r)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  exact hperm.measure_preimage hslice.nullMeasurableSet

end

end Papers.arxiv_2204_14004
