module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis, "A
   note on the multivariate generalization of a basic simple inequality", arXiv:2203.08313v2,
   https://arxiv.org/abs/2203.08313. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2203_08313.ODEFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Blow-Up Integrals and Strict Time Upper Bounds for the Multivariate Logistic ODE

This module formalizes the separated reciprocal integrands, exact improper-integral formulas for
finite blow-up times, asymptotic divergence at the blow-up endpoints, and strict rational upper
bounds on the blow-up times in all three escape regimes of the multivariate logistic Cauchy problem
$$
  y'(t) = (-1)^{n + 1} y(t) \prod_{i=1}^n \left(1 - \frac{y(t)}{k_i}\right), \qquad y(0) = y_0,
$$
building on `Papers.arxiv-2203.08313.ODEFlow`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_08313.negBlowupIntegrand`,
  `Papers.arxiv_2203_08313.posBlowupIntegrand`: separated reciprocal integrands on `(-∞, 0)`
  and `(k_{n-1}, +∞)` with `_def` and `@[simp, grind =] _apply` APIs.
* `Papers.arxiv_2203_08313.posMaxTime_eq_ofReal_integral_of_neg_odd`,
  `Papers.arxiv_2203_08313.toReal_posMaxTime_eq_integral_of_neg_odd`,
  `Papers.arxiv_2203_08313.tendsto_maximalSol_posMaxTime_atBot_of_neg_odd`,
  `Papers.arxiv_2203_08313.toReal_posMaxTime_lt_bound_of_neg_odd`: exact forward blow-up time,
  `atBot` blow-up limit, and strict upper bound $k_n^n / (n (-y_0)^n)$ for $y_0 < 0$ with $n$ odd.
* `Papers.arxiv_2203_08313.negMaxTime_eq_ofReal_integral_of_neg_even`,
  `Papers.arxiv_2203_08313.toReal_negMaxTime_eq_integral_of_neg_even`,
  `Papers.arxiv_2203_08313.tendsto_maximalSol_negMaxTime_atBot_of_neg_even`,
  `Papers.arxiv_2203_08313.toReal_negMaxTime_lt_bound_of_neg_even`: exact backward blow-up time,
  `atBot` blow-up limit, and strict upper bound $k_n^n / (n (-y_0)^n)$ for $y_0 < 0$ with $n$ even.
* `Papers.arxiv_2203_08313.negMaxTime_eq_ofReal_integral_of_gt_last`,
  `Papers.arxiv_2203_08313.toReal_negMaxTime_eq_integral_of_gt_last`,
  `Papers.arxiv_2203_08313.tendsto_maximalSol_negMaxTime_atTop_of_gt_last`,
  `Papers.arxiv_2203_08313.toReal_negMaxTime_lt_bound_of_gt_last`: exact backward blow-up time,
  `atTop` blow-up limit, and strict upper bound $k_n^n / (n (y_0 - k_n)^n)$ for $y_0 > k_n$.

## Source correspondence

* Source file: `BG2022_arXiv_v2.tex` (`arXiv:2203.08313v2`),
  Subsection 2.1.
* Blow-up Case 1a:
  `posMaxTime_eq_ofReal_integral_of_neg_odd`, `toReal_posMaxTime_eq_integral_of_neg_odd`,
  `tendsto_maximalSol_posMaxTime_atBot_of_neg_odd`, `toReal_posMaxTime_lt_bound_of_neg_odd`.
* Blow-up Case 1b:
  `negMaxTime_eq_ofReal_integral_of_neg_even`, `toReal_negMaxTime_eq_integral_of_neg_even`,
  `tendsto_maximalSol_negMaxTime_atBot_of_neg_even`, `toReal_negMaxTime_lt_bound_of_neg_even`.
* Blow-up Case 2:
  `negMaxTime_eq_ofReal_integral_of_gt_last`, `toReal_negMaxTime_eq_integral_of_gt_last`,
  `tendsto_maximalSol_negMaxTime_atTop_of_gt_last`, `toReal_negMaxTime_lt_bound_of_gt_last`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

namespace Papers.arxiv_2203_08313

/-! ### 1. Separated Reciprocal Integrands, Dominators, and Integrability -/

/-- Separated reciprocal integrand $(-y \prod_i (1 - y/k_i))^{-1} = -1 / f(y)$ used in both
negative-state escape regimes (`y < 0`). -/
noncomputable def negBlowupIntegrand {n : ℕ} (k : Fin n → ℝ) (y : ℝ) : ℝ :=
  ((-1 : ℝ) * y * ∏ i : Fin n, (1 - y / k i))⁻¹

/-- Unapplied defining equality for `negBlowupIntegrand`. -/
theorem negBlowupIntegrand_def {n : ℕ} (k : Fin n → ℝ) :
    negBlowupIntegrand k = fun y ↦ ((-1 : ℝ) * y * ∏ i : Fin n, (1 - y / k i))⁻¹ := rfl

/-- Pointwise evaluation formula for `negBlowupIntegrand`. -/
@[simp, grind =]
theorem negBlowupIntegrand_apply {n : ℕ} (k : Fin n → ℝ) (y : ℝ) :
    negBlowupIntegrand k y = ((-1 : ℝ) * y * ∏ i : Fin n, (1 - y / k i))⁻¹ := rfl

/-- Separated reciprocal integrand $(y \prod_i (y/k_i - 1))^{-1}$ used in the upper escape regime
(`y > k_{n-1}`). -/
noncomputable def posBlowupIntegrand {n : ℕ} (k : Fin n → ℝ) (y : ℝ) : ℝ :=
  (y * ∏ i : Fin n, (y / k i - 1))⁻¹

/-- Unapplied defining equality for `posBlowupIntegrand`. -/
theorem posBlowupIntegrand_def {n : ℕ} (k : Fin n → ℝ) :
    posBlowupIntegrand k = fun y ↦ (y * ∏ i : Fin n, (y / k i - 1))⁻¹ := rfl

/-- Pointwise evaluation formula for `posBlowupIntegrand`. -/
@[simp, grind =]
theorem posBlowupIntegrand_apply {n : ℕ} (k : Fin n → ℝ) (y : ℝ) :
    posBlowupIntegrand k y = (y * ∏ i : Fin n, (y / k i - 1))⁻¹ := rfl

private lemma continuousOn_negBlowupIntegrand {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i) :
    ContinuousOn (negBlowupIntegrand k) (Iio 0) := by
  refine ContinuousOn.inv₀ ?_ ?_
  · refine (continuous_const.mul continuous_id).continuousOn.mul ?_
    exact continuousOn_finsetProd _ fun i _ ↦
      continuousOn_const.sub (continuous_id.continuousOn.div_const (k i))
  · intro y hy
    have hy0 : y < 0 := mem_Iio.mp hy
    have hprod : 0 < ∏ i : Fin n, (1 - y / k i) := Finset.prod_pos fun i _ ↦ by
      have : y / k i < 0 := div_neg_of_neg_of_pos hy0 (hk_pos i)
      linarith
    have hy' : 0 < -1 * y := by linarith
    exact (mul_pos hy' hprod).ne'

private lemma negBlowupIntegrand_pos {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    {y : ℝ} (hy : y < 0) : 0 < negBlowupIntegrand k y := by
  have hprod : 0 < ∏ i : Fin n, (1 - y / k i) := Finset.prod_pos fun i _ ↦ by
    have : y / k i < 0 := div_neg_of_neg_of_pos hy (hk_pos i)
    linarith
  have hy' : 0 < -1 * y := by linarith
  exact inv_pos.mpr (mul_pos hy' hprod)

private lemma mul_div_pow_inv_eq {a b : ℝ} {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * (a / b) ^ n)⁻¹ = b ^ n * (a ^ (n + 1))⁻¹ := by
  rw [div_pow, ← mul_div_assoc, inv_div, ← pow_succ']
  field_simp [ha, hb]

private lemma negBlowupIntegrand_le_bound {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y : ℝ} (hy : y < 0) :
    negBlowupIntegrand k y ≤
      (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n * ((-y) ^ (n + 1))⁻¹ := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hneg_y : 0 < -y := neg_pos.mpr hy
  have hden1 : ∀ i : Fin n, (-y) / k ilast ≤ 1 - y / k i := fun i ↦ by
    have hki : k i ≤ k ilast := hk_mono.monotone (Nat.le_sub_one_of_lt i.2)
    have hdiv : (-y) / k ilast ≤ (-y) / k i := div_le_div_of_nonneg_left hneg_y.le (hk_pos i) hki
    have h1y : (-y) / k i ≤ 1 - y / k i := by ring_nf; linarith
    exact hdiv.trans h1y
  have hprod_lb : ((-y) / k ilast) ^ n ≤ ∏ i : Fin n, (1 - y / k i) := by
    have hpow : ((-y) / k ilast) ^ n = ∏ _ : Fin n, ((-y) / k ilast) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg hneg_y.le (hk_pos ilast).le)
      (fun i _ ↦ hden1 i)
  have hden_pos : 0 < (-y) * ((-y) / k ilast) ^ n :=
    mul_pos hneg_y (pow_pos (div_pos hneg_y (hk_pos ilast)) n)
  have hden_le : (-y) * ((-y) / k ilast) ^ n ≤ (-1) * y * ∏ i : Fin n, (1 - y / k i) := by
    calc (-y) * ((-y) / k ilast) ^ n ≤ (-y) * ∏ i : Fin n, (1 - y / k i) :=
          mul_le_mul_of_nonneg_left hprod_lb hneg_y.le
      _ = (-1) * y * ∏ i : Fin n, (1 - y / k i) := by ring
  have hinv := inv_anti₀ hden_pos hden_le
  rw [negBlowupIntegrand_apply, ← mul_div_pow_inv_eq hneg_y.ne' (hk_pos ilast).ne']
  exact hinv

private lemma negBlowupIntegrand_lt_bound {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y : ℝ} (hy : y < 0) :
    negBlowupIntegrand k y <
      (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n * ((-y) ^ (n + 1))⁻¹ := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hneg_y : 0 < -y := neg_pos.mpr hy
  have hden_lt : ∀ i : Fin n, (-y) / k ilast < 1 - y / k i := fun i ↦ by
    have hki : k i ≤ k ilast := hk_mono.monotone (Nat.le_sub_one_of_lt i.2)
    have hdiv : (-y) / k ilast ≤ (-y) / k i := div_le_div_of_nonneg_left hneg_y.le (hk_pos i) hki
    have h1y : (-y) / k i < 1 - y / k i := by ring_nf; linarith
    exact hdiv.trans_lt h1y
  have hprod_lt : ((-y) / k ilast) ^ n < ∏ i : Fin n, (1 - y / k i) := by
    let f : Fin n → ℝ := fun _ ↦ (-y) / k ilast
    let g : Fin n → ℝ := fun i ↦ 1 - y / k i
    have hpow : ((-y) / k ilast) ^ n = ∏ i : Fin n, f i := by
      simp only [f, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    have h0 : Fin n := ⟨0, hn⟩
    have h_split_f : ∏ i : Fin n, f i = f h0 * ∏ i ∈ Finset.univ.erase h0, f i :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ h0)).symm
    have h_split_g : ∏ i : Fin n, g i = g h0 * ∏ i ∈ Finset.univ.erase h0, g i :=
      (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ h0)).symm
    rw [h_split_f, h_split_g]
    have h_erase_le : ∏ i ∈ Finset.univ.erase h0, f i ≤ ∏ i ∈ Finset.univ.erase h0, g i :=
      Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg hneg_y.le (hk_pos ilast).le)
        fun i _ ↦ (hden_lt i).le
    have h_erase_pos : 0 < ∏ i ∈ Finset.univ.erase h0, f i :=
      Finset.prod_pos fun _ _ ↦ div_pos hneg_y (hk_pos ilast)
    have h_g0_pos : 0 < g h0 := (div_pos hneg_y (hk_pos ilast)).trans (hden_lt h0)
    exact (mul_lt_mul_of_pos_right (hden_lt h0) h_erase_pos).trans_le
      (mul_le_mul_of_nonneg_left h_erase_le h_g0_pos.le)
  have hden_pos : 0 < (-y) * ((-y) / k ilast) ^ n :=
    mul_pos hneg_y (pow_pos (div_pos hneg_y (hk_pos ilast)) n)
  have hden_strict : (-y) * ((-y) / k ilast) ^ n < (-1) * y * ∏ i : Fin n, (1 - y / k i) := by
    calc (-y) * ((-y) / k ilast) ^ n < (-y) * ∏ i : Fin n, (1 - y / k i) :=
          mul_lt_mul_of_pos_left hprod_lt hneg_y
      _ = (-1) * y * ∏ i : Fin n, (1 - y / k i) := by ring
  have hinv := inv_strictAnti₀ hden_pos hden_strict
  rw [negBlowupIntegrand_apply, ← mul_div_pow_inv_eq hneg_y.ne' (hk_pos ilast).ne']
  exact hinv

private lemma integrableOn_neg_pow_Iic {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    {y₀ : ℝ} (hy₀ : y₀ < 0) :
    IntegrableOn (fun y : ℝ ↦ (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n * ((-y) ^ (n + 1))⁻¹)
      (Iic y₀) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have h_rpow : IntegrableOn (fun x : ℝ ↦ (k ilast) ^ n * (x ^ (-(n + 1 : ℝ)))) (Ioi (-y₀)) := by
    have hlt : (-(n + 1 : ℝ)) < -1 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact (integrableOn_Ioi_rpow_of_lt hlt (neg_pos.mpr hy₀)).const_mul _
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ (k ilast) ^ n * (x ^ (-(n + 1 : ℝ))))
    (s := Ioi (-y₀))
  change IntegrableOn ((fun x : ℝ ↦ (k ilast) ^ n * x ^ (-(n + 1 : ℝ))) ∘ Neg.neg)
    (Neg.neg ⁻¹' Ioi (-y₀)) volume ↔ _ at hcomp
  have h_io : IntegrableOn (fun y : ℝ ↦ (k ilast) ^ n * ((-y) ^ (-(n + 1 : ℝ)))) (Iio y₀) := by
    have hpre' : Neg.neg ⁻¹' Ioi (-y₀) = Iio y₀ := by ext y; simp
    rw [hpre'] at hcomp
    exact hcomp.mpr h_rpow
  refine h_io.congr_fun (fun y hy ↦ ?_) measurableSet_Iio
  have hy_lt : y < 0 := (mem_Iio.mp hy).trans hy₀
  have hexp : ((-y) ^ (n + 1))⁻¹ = (-y) ^ (-(n + 1 : ℝ)) := by
    rw [← Real.rpow_natCast (-y) (n + 1), ← Real.rpow_neg (neg_nonneg.mpr hy_lt.le),
      Nat.cast_add, Nat.cast_one]
  rw [hexp]

private lemma integrableOn_negBlowupIntegrand_Iic {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    IntegrableOn (negBlowupIntegrand k) (Iic y₀) := by
  have h_ic := integrableOn_neg_pow_Iic hn (k := k) hy₀
  have hmeas : AEStronglyMeasurable (negBlowupIntegrand k) (volume.restrict (Iic y₀)) := by
    have hc : ContinuousOn (negBlowupIntegrand k) (Iic y₀) :=
      (continuousOn_negBlowupIntegrand hk_pos).mono (fun y hy ↦ (mem_Iic.mp hy).trans_lt hy₀)
    exact hc.aestronglyMeasurable measurableSet_Iic
  refine h_ic.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  have hy_lt : y < 0 := (mem_Iic.mp hy).trans_lt hy₀
  have hpos := negBlowupIntegrand_pos hk_pos hy_lt
  rw [Real.norm_of_nonneg hpos.le]
  exact negBlowupIntegrand_le_bound hn hk_pos hk_mono hy_lt

private lemma integral_neg_pow_Iic {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    {y₀ : ℝ} (hy₀ : y₀ < 0) :
    ∫ y in Iic y₀, (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n * ((-y) ^ (n + 1))⁻¹ =
      (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n / (n * (-y₀) ^ n) := by
  have hlt : (-(n + 1 : ℝ)) < -1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h_rpow :
      ∫ x in Ioi (-y₀), x ^ (-(n + 1 : ℝ)) = -((-y₀) ^ (-(n + 1 : ℝ) + 1)) / (-(n + 1 : ℝ) + 1) :=
    integral_Ioi_rpow_of_lt hlt (neg_pos.mpr hy₀)
  have h_comp :
      ∫ y in Iic y₀, (-y) ^ (-(n + 1 : ℝ)) = ∫ x in Ioi (-y₀), x ^ (-(n + 1 : ℝ)) :=
    integral_comp_neg_Iic y₀ (fun x : ℝ ↦ x ^ (-(n + 1 : ℝ)))
  have h_eq_on : Set.EqOn (fun y : ℝ ↦ ((-y) ^ (n + 1))⁻¹) (fun y : ℝ ↦ (-y) ^ (-(n + 1 : ℝ)))
      (Iic y₀) := fun y hy ↦ by
    have hy_lt : y < 0 := (mem_Iic.mp hy).trans_lt hy₀
    dsimp only
    rw [← Real.rpow_natCast (-y) (n + 1), ← Real.rpow_neg (neg_nonneg.mpr hy_lt.le),
      Nat.cast_add, Nat.cast_one]
  rw [integral_const_mul, setIntegral_congr_fun measurableSet_Iic h_eq_on, h_comp, h_rpow]
  have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy0_ne : -y₀ ≠ 0 := (neg_pos.mpr hy₀).ne'
  have hexp : -(n + 1 : ℝ) + 1 = -(n : ℝ) := by ring
  rw [hexp, Real.rpow_neg (neg_nonneg.mpr hy₀.le), Real.rpow_natCast]
  field_simp [hn_pos, hy0_ne]

private lemma continuousOn_posBlowupIntegrand {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) :
    ContinuousOn (posBlowupIntegrand k) (Ioi (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  refine ContinuousOn.inv₀ ?_ ?_
  · refine continuousOn_id.mul ?_
    exact continuousOn_finsetProd _ fun i _ ↦
      (continuousOn_id.div_const (k i)).sub continuousOn_const
  · intro y hy
    have hy_pos : 0 < y := (hk_pos ilast).trans hy
    have hprod : 0 < ∏ i : Fin n, (y / k i - 1) := Finset.prod_pos fun i _ ↦ by
      have hki : k i ≤ k ilast := hk_mono.monotone (Nat.le_sub_one_of_lt i.2)
      exact sub_pos.mpr ((one_lt_div (hk_pos i)).mpr (hki.trans_lt hy))
    exact (mul_pos hy_pos hprod).ne'

private lemma posBlowupIntegrand_pos {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hk_mono : StrictMono k) {y : ℝ} (hy : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y) :
    0 < posBlowupIntegrand k y := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hy_pos : 0 < y := (hk_pos ilast).trans hy
  have hprod : 0 < ∏ i : Fin n, (y / k i - 1) := Finset.prod_pos fun i _ ↦ by
    have hki : k i ≤ k ilast := hk_mono.monotone (Nat.le_sub_one_of_lt i.2)
    exact sub_pos.mpr ((one_lt_div (hk_pos i)).mpr (hki.trans_lt hy))
  exact inv_pos.mpr (mul_pos hy_pos hprod)

private lemma posBlowupIntegrand_lt_bound {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y : ℝ}
    (hy : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y) :
    posBlowupIntegrand k y <
      (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n *
        ((y - k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ (n + 1))⁻¹ := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hdy : 0 < y - k ilast := sub_pos.mpr hy
  have hden_le : ∀ i : Fin n, (y - k ilast) / k ilast ≤ y / k i - 1 := fun i ↦ by
    have hki : k i ≤ k ilast := hk_mono.monotone (Nat.le_sub_one_of_lt i.2)
    have h1 : y / k ilast ≤ y / k i := div_le_div_of_nonneg_left ((hk_pos ilast).trans hy).le
      (hk_pos i) hki
    have h2 : (y - k ilast) / k ilast = y / k ilast - 1 := by
      rw [sub_div, div_self (hk_pos ilast).ne']
    linarith
  have hprod_le : ((y - k ilast) / k ilast) ^ n ≤ ∏ i : Fin n, (y / k i - 1) := by
    have hpow : ((y - k ilast) / k ilast) ^ n = ∏ _ : Fin n, ((y - k ilast) / k ilast) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg hdy.le (hk_pos ilast).le) fun i _ ↦ hden_le i
  have hden_pos : 0 < (y - k ilast) * ((y - k ilast) / k ilast) ^ n :=
    mul_pos hdy (pow_pos (div_pos hdy (hk_pos ilast)) n)
  have hden_strict :
      (y - k ilast) * ((y - k ilast) / k ilast) ^ n < y * ∏ i : Fin n, (y / k i - 1) := by
    have h1 : (y - k ilast) * ((y - k ilast) / k ilast) ^ n <
        y * ((y - k ilast) / k ilast) ^ n :=
      mul_lt_mul_of_pos_right (by linarith [hk_pos ilast])
        (pow_pos (div_pos hdy (hk_pos ilast)) n)
    have h2 : y * ((y - k ilast) / k ilast) ^ n ≤ y * ∏ i : Fin n, (y / k i - 1) :=
      mul_le_mul_of_nonneg_left hprod_le ((hk_pos ilast).trans hy).le
    exact h1.trans_le h2
  have hinv := inv_strictAnti₀ hden_pos hden_strict
  rw [posBlowupIntegrand_apply, ← mul_div_pow_inv_eq hdy.ne' (hk_pos ilast).ne']
  exact hinv

private lemma integrableOn_pos_pow_Ioi {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    {y₀ : ℝ} (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    IntegrableOn (fun y : ℝ ↦ (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n *
        ((y - k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ (n + 1))⁻¹) (Ioi y₀) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have h_rpow : IntegrableOn (fun y : ℝ ↦ (k ilast) ^ n * ((y + (-k ilast)) ^ (-(n + 1 : ℝ))))
      (Ioi y₀) := by
    have hlt : (-(n + 1 : ℝ)) < -1 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hc : -(-k ilast) < y₀ := by simpa using hy₀
    exact (integrableOn_add_rpow_Ioi_of_lt hlt hc).const_mul _
  refine h_rpow.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  have hy_gt : k ilast < y := hy₀.trans (mem_Ioi.mp hy)
  have hexp : ((y - k ilast) ^ (n + 1))⁻¹ = (y + (-k ilast)) ^ (-(n + 1 : ℝ)) := by
    rw [← sub_eq_add_neg, ← Real.rpow_natCast (y - k ilast) (n + 1),
      ← Real.rpow_neg (sub_nonneg.mpr hy_gt.le), Nat.cast_add, Nat.cast_one]
  rw [hexp]

private lemma integrableOn_posBlowupIntegrand_Ioi {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    IntegrableOn (posBlowupIntegrand k) (Ioi y₀) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have h_rpow := integrableOn_pos_pow_Ioi hn (k := k) hy₀
  have hmeas : AEStronglyMeasurable (posBlowupIntegrand k) (volume.restrict (Ioi y₀)) := by
    have hc : ContinuousOn (posBlowupIntegrand k) (Ioi y₀) :=
      (continuousOn_posBlowupIntegrand hn hk_pos hk_mono).mono (Ioi_subset_Ioi hy₀.le)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  refine h_rpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy_gt : k ilast < y := hy₀.trans (mem_Ioi.mp hy)
  have hpos := posBlowupIntegrand_pos hn hk_pos hk_mono hy_gt
  rw [Real.norm_of_nonneg hpos.le]
  exact (posBlowupIntegrand_lt_bound hn hk_pos hk_mono hy_gt).le

private lemma integral_pos_pow_Ioi {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    {y₀ : ℝ} (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    ∫ y in Ioi y₀, (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n *
        ((y - k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ (n + 1))⁻¹ =
      (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n /
        (n * (y₀ - k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hdy₀ : 0 < y₀ - k ilast := sub_pos.mpr hy₀
  have hd : ∀ y ∈ Ici y₀,
      HasDerivAt (fun x : ℝ ↦ (x - k ilast) ^ (-(n : ℝ)) / (-(n : ℝ)))
        ((y - k ilast) ^ (-(n + 1 : ℝ))) y := by
    intro y hy
    have hdy : 0 < y - k ilast := hdy₀.trans_le (sub_le_sub_right (mem_Ici.mp hy) _)
    have h1 := ((hasDerivAt_id y).sub_const (k ilast)).rpow_const (p := -(n : ℝ)) (Or.inl hdy.ne')
    have h2 := h1.div_const (-(n : ℝ))
    have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hn_ne : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr hn_pos
    have hexp : -(n : ℝ) - 1 = -(n + 1 : ℝ) := by ring
    refine h2.congr_deriv ?_
    change 1 * -(n : ℝ) * (y - k ilast) ^ (-(n : ℝ) - 1) / -(n : ℝ) = (y - k ilast) ^ (-(n + 1 : ℝ))
    rw [hexp, one_mul, mul_div_cancel_left₀ _ hn_ne]
  have hint : IntegrableOn (fun y : ℝ ↦ (y - k ilast) ^ (-(n + 1 : ℝ))) (Ioi y₀) := by
    have hlt : (-(n + 1 : ℝ)) < -1 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hc : -(-k ilast) < y₀ := by simpa using hy₀
    simpa [sub_eq_add_neg] using integrableOn_add_rpow_Ioi_of_lt hlt hc
  have htend : Tendsto (fun x : ℝ ↦ (x - k ilast) ^ (-(n : ℝ)) / (-(n : ℝ))) atTop
      (𝓝 (0 / (-(n : ℝ)))) := by
    refine Tendsto.div_const ?_ _
    exact (tendsto_rpow_neg_atTop (by exact_mod_cast hn)).comp
      (tendsto_atTop_add_const_right _ (-k ilast) tendsto_id)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
  have h_eq_on : Set.EqOn (fun y : ℝ ↦ ((y - k ilast) ^ (n + 1))⁻¹)
      (fun y : ℝ ↦ (y - k ilast) ^ (-(n + 1 : ℝ))) (Ioi y₀) := fun y hy ↦ by
    have hy_gt : k ilast < y := hy₀.trans (mem_Ioi.mp hy)
    dsimp only
    rw [← Real.rpow_natCast (y - k ilast) (n + 1), ← Real.rpow_neg (sub_nonneg.mpr hy_gt.le),
      Nat.cast_add, Nat.cast_one]
  rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi h_eq_on, hI]
  have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdy0_ne : y₀ - k ilast ≠ 0 := hdy₀.ne'
  rw [zero_div, zero_sub, Real.rpow_neg hdy₀.le, Real.rpow_natCast]
  field_simp [hn_pos, hdy0_ne]
  rfl

/-! ### 2. Compact-Exit Bridge and Separation-of-Variables Identities -/

/-- If `v : ℝ → ℝ` is locally Lipschitz and the forward existence horizon
`sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀)` is finite, then the maximal forward
solution cannot remain inside any compact interval `[a, b]`. -/
private lemma not_mem_Icc_of_finite_forwardMaxHorizon {v : ℝ → ℝ} (hv : LocallyLipschitz v)
    {y₀ a b : ℝ}
    (hne_top : sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀) ≠ ⊤)
    (hval_in : ∀ s : ℝ, 0 ≤ s →
      ENNReal.ofReal s < sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀) →
        ∀ z : ℝ → ℝ, ODE.IsLocalForwardODESol v univ y₀ s z → z s ∈ Icc a b) :
    False := by
  have hv_on : LocallyLipschitzOn univ v := locallyLipschitzOn_univ.mpr hv
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_on (mem_univ y₀) with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, hS_eq, hx, _, hexit⟩
  · have h_top : sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀) = ⊤ := by
      refine eq_top_iff.mpr (le_sSup_iff.mpr fun c hc ↦ ?_)
      by_contra hlt_top
      have hc_ne_top : c ≠ ⊤ := fun htop ↦ hlt_top (by rw [htop])
      let r : ℝ := c.toReal + 1
      have hr0 : 0 ≤ r := by positivity
      have hlt : c < ENNReal.ofReal r := by
        have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc_ne_top
        rw [← hc_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      have hmem : r ∈ ODE.forwardExistenceSet v univ y₀ := ⟨x, hx.restrict_Icc hr0⟩
      exact (hlt.trans_le (hc ⟨r, hmem, rfl⟩)).false
    exact hne_top h_top
  · obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc a b) isCompact_Icc (subset_univ _)
    have ht₀_lt : ENNReal.ofReal t₀ <
        sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀) := by
      have ht₀_mem : t₀ ∈ ODE.forwardExistenceSet v univ y₀ := by rw [hS_eq]; exact ht₀
      obtain ⟨t₁, ht₁_gt, ht₁_mem⟩ :=
        ODE.exists_gt_mem_forwardExistenceSet isOpen_univ hv_on ht₀_mem
      exact ((ENNReal.ofReal_lt_ofReal_iff (ht₀.1.trans_lt ht₁_gt)).mpr ht₁_gt).trans_le
        (le_sSup ⟨t₁, ht₁_mem, rfl⟩)
    have h_in := hval_in t₀ ht₀.1 ht₀_lt x (hx.restrict_Icc ht₀.1 ht₀.2)
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ h_in

/-- Separation-of-variables identity on `[0, t]` for `y₀ < 0` with `Odd n`:
`∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y = t`. -/
private lemma intervalIntegral_negBlowupIntegrand_of_neg_odd {n : ℕ} {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hn_odd : Odd n) {y₀ : ℝ} (hy₀ : y₀ < 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ∈ maximalInterval k y₀) :
    ∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y = t := by
  have hsub : Icc 0 t ⊆ maximalInterval k y₀ :=
    (ordConnected_maximalInterval k y₀).out (zero_mem_maximalInterval k y₀) ht
  have hf_cont : ContinuousOn (maximalSol k y₀) [[0, t]] := by
    rw [uIcc_of_le ht0]
    exact (continuousOn_maximalSol k y₀).mono hsub
  have hf_deriv : ∀ s ∈ Ioo (min 0 t) (max 0 t),
      HasDerivAt (maximalSol k y₀) (odeField k (maximalSol k y₀ s)) s := fun s hs ↦ by
    rw [min_eq_left ht0, max_eq_right ht0] at hs
    exact hasDerivAt_maximalSol k y₀ (hsub ⟨hs.1.le, hs.2.le⟩)
  have hf_nonpos : ∀ s ∈ Ioo (min 0 t) (max 0 t), odeField k (maximalSol k y₀ s) ≤ 0 := by
    intro s hs
    rw [min_eq_left ht0, max_eq_right ht0] at hs
    exact (odeField_neg_of_neg_odd hk_pos hn_odd
      (maximalSol_mem_Iio_zero k hy₀ (hsub ⟨hs.1.le, hs.2.le⟩))).le
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := negBlowupIntegrand k) hf_cont hf_deriv hf_nonpos
  have h_eq_on : EqOn (fun s ↦ (negBlowupIntegrand k ∘ maximalSol k y₀) s *
      odeField k (maximalSol k y₀ s)) (fun _ ↦ (-1 : ℝ)) (Icc 0 t) := by
    intro s hs
    have hys : maximalSol k y₀ s < 0 := maximalSol_mem_Iio_zero k hy₀ (hsub hs)
    have hodd_pow : (-1 : ℝ) ^ (n + 1) = 1 := hn_odd.add_one.neg_one_pow
    have hprod_ne : (-1 : ℝ) * maximalSol k y₀ s * ∏ i : Fin n, (1 - maximalSol k y₀ s / k i) ≠ 0 :=
      (inv_pos.mp (negBlowupIntegrand_pos hk_pos hys)).ne'
    simp only [Function.comp_apply, negBlowupIntegrand_apply, odeField_apply]
    rw [hodd_pow, one_mul]
    calc (((-1 : ℝ) * maximalSol k y₀ s * ∏ i : Fin n, (1 - maximalSol k y₀ s / k i))⁻¹) *
          (maximalSol k y₀ s * ∏ i : Fin n, (1 - maximalSol k y₀ s / k i))
        = -(((((-1 : ℝ) * maximalSol k y₀ s * ∏ i : Fin n, (1 - maximalSol k y₀ s / k i))⁻¹) *
            ((-1 : ℝ) * maximalSol k y₀ s * ∏ i : Fin n, (1 - maximalSol k y₀ s / k i)))) := by
          ring
      _ = -1 := by rw [inv_mul_cancel₀ hprod_ne]
  have hint_const :
      ∫ s in (0 : ℝ)..t, (negBlowupIntegrand k ∘ maximalSol k y₀) s *
        odeField k (maximalSol k y₀ s) = -t := by
    rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le ht0] using h_eq_on)]
    simp
  rw [maximalSol_zero] at hcov
  rw [intervalIntegral.integral_symm, ← hcov, hint_const, neg_neg]

/-- Separation-of-variables identity on `[t, 0]` (`t ≤ 0`) for `y₀ < 0` with `Even n`:
`∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y = -t`. -/
private lemma intervalIntegral_negBlowupIntegrand_of_neg_even {n : ℕ} {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hn_even : Even n) {y₀ : ℝ} (hy₀ : y₀ < 0)
    {t : ℝ} (ht0 : t ≤ 0) (ht : t ∈ maximalInterval k y₀) :
    ∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y = -t := by
  have hsub : Icc t 0 ⊆ maximalInterval k y₀ :=
    (ordConnected_maximalInterval k y₀).out ht (zero_mem_maximalInterval k y₀)
  have hf_cont : ContinuousOn (maximalSol k y₀) [[t, 0]] := by
    rw [uIcc_of_le ht0]
    exact (continuousOn_maximalSol k y₀).mono hsub
  have hf_deriv : ∀ s ∈ Ioo (min t 0) (max t 0),
      HasDerivAt (maximalSol k y₀) (odeField k (maximalSol k y₀ s)) s := fun s hs ↦ by
    rw [min_eq_left ht0, max_eq_right ht0] at hs
    exact hasDerivAt_maximalSol k y₀ (hsub ⟨hs.1.le, hs.2.le⟩)
  have hf_nonneg : ∀ s ∈ Ioo (min t 0) (max t 0), 0 ≤ odeField k (maximalSol k y₀ s) := by
    intro s hs
    rw [min_eq_left ht0, max_eq_right ht0] at hs
    exact (odeField_pos_of_neg_even hk_pos hn_even
      (maximalSol_mem_Iio_zero k hy₀ (hsub ⟨hs.1.le, hs.2.le⟩))).le
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := negBlowupIntegrand k) hf_cont hf_deriv hf_nonneg
  have h_eq_on : EqOn (fun s ↦ (negBlowupIntegrand k ∘ maximalSol k y₀) s *
      odeField k (maximalSol k y₀ s)) (fun _ ↦ (1 : ℝ)) (Icc t 0) := by
    intro s hs
    have hys : maximalSol k y₀ s < 0 := maximalSol_mem_Iio_zero k hy₀ (hsub hs)
    have heven_pow : (-1 : ℝ) ^ (n + 1) = -1 := hn_even.add_one.neg_one_pow
    have hprod_ne : (-1 : ℝ) * maximalSol k y₀ s * ∏ i : Fin n, (1 - maximalSol k y₀ s / k i) ≠ 0 :=
      (inv_pos.mp (negBlowupIntegrand_pos hk_pos hys)).ne'
    simp only [Function.comp_apply, negBlowupIntegrand_apply, odeField_apply]
    rw [heven_pow]
    exact inv_mul_cancel₀ hprod_ne
  have hint_const :
      ∫ s in t..(0 : ℝ), (negBlowupIntegrand k ∘ maximalSol k y₀) s *
        odeField k (maximalSol k y₀ s) = -t := by
    rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le ht0] using h_eq_on)]
    simp
  rw [maximalSol_zero] at hcov
  rw [← hcov, hint_const]

/-- Separation-of-variables identity on `[t, 0]` (`t ≤ 0`) for `y₀ > k ⟨n - 1, _⟩`:
`∫ y in y₀..maximalSol k y₀ t, posBlowupIntegrand k y = -t`. -/
private lemma intervalIntegral_posBlowupIntegrand_of_gt_last {n : ℕ} (hn : 0 < n)
    {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) {t : ℝ} (ht0 : t ≤ 0)
    (ht : t ∈ maximalInterval k y₀) :
    ∫ y in y₀..maximalSol k y₀ t, posBlowupIntegrand k y = -t := by
  have hsub : Icc t 0 ⊆ maximalInterval k y₀ :=
    (ordConnected_maximalInterval k y₀).out ht (zero_mem_maximalInterval k y₀)
  have hf_cont : ContinuousOn (maximalSol k y₀) [[t, 0]] := by
    rw [uIcc_of_le ht0]
    exact (continuousOn_maximalSol k y₀).mono hsub
  have hf_deriv : ∀ s ∈ Ioo (min t 0) (max t 0),
      HasDerivAt (maximalSol k y₀) (odeField k (maximalSol k y₀ s)) s := fun s hs ↦ by
    rw [min_eq_left ht0, max_eq_right ht0] at hs
    exact hasDerivAt_maximalSol k y₀ (hsub ⟨hs.1.le, hs.2.le⟩)
  have hf_nonpos : ∀ s ∈ Ioo (min t 0) (max t 0), odeField k (maximalSol k y₀ s) ≤ 0 := by
    intro s hs
    rw [min_eq_left ht0, max_eq_right ht0] at hs
    exact (odeField_neg_of_gt_last hn hk_pos hk_mono
      (maximalSol_mem_Ioi_last hn hk_pos hy₀ (hsub ⟨hs.1.le, hs.2.le⟩))).le
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := posBlowupIntegrand k) hf_cont hf_deriv hf_nonpos
  have h_eq_on : EqOn (fun s ↦ (posBlowupIntegrand k ∘ maximalSol k y₀) s *
      odeField k (maximalSol k y₀ s)) (fun _ ↦ (-1 : ℝ)) (Icc t 0) := by
    intro s hs
    have hys : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < maximalSol k y₀ s :=
      maximalSol_mem_Ioi_last hn hk_pos hy₀ (hsub hs)
    have hprod_ne : maximalSol k y₀ s * ∏ i : Fin n, (maximalSol k y₀ s / k i - 1) ≠ 0 :=
      (inv_pos.mp (posBlowupIntegrand_pos hn hk_pos hk_mono hys)).ne'
    have hfac : ∀ i : Fin n,
        1 - maximalSol k y₀ s / k i = (-1 : ℝ) * (maximalSol k y₀ s / k i - 1) :=
      fun _ ↦ by ring
    have hprod_eq :
        ∏ i : Fin n, (1 - maximalSol k y₀ s / k i) =
          (-1 : ℝ) ^ n * ∏ i : Fin n, (maximalSol k y₀ s / k i - 1) := by
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
      rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
      norm_num
    simp only [Function.comp_apply, posBlowupIntegrand_apply, odeField_apply]
    rw [hprod_eq]
    calc (maximalSol k y₀ s * ∏ i : Fin n, (maximalSol k y₀ s / k i - 1))⁻¹ *
          ((-1 : ℝ) ^ (n + 1) * maximalSol k y₀ s *
            ((-1 : ℝ) ^ n * ∏ i : Fin n, (maximalSol k y₀ s / k i - 1)))
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n) *
            ((maximalSol k y₀ s * ∏ i : Fin n, (maximalSol k y₀ s / k i - 1))⁻¹ *
              (maximalSol k y₀ s * ∏ i : Fin n, (maximalSol k y₀ s / k i - 1))) := by ring
      _ = -1 := by rw [hsign, inv_mul_cancel₀ hprod_ne, mul_one]
  have hint_const :
      ∫ s in t..(0 : ℝ), (posBlowupIntegrand k ∘ maximalSol k y₀) s *
        odeField k (maximalSol k y₀ s) = t := by
    rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le ht0] using h_eq_on)]
    simp
  rw [maximalSol_zero] at hcov
  rw [intervalIntegral.integral_symm, ← hcov, hint_const]

/-- Helper for proving `ENNReal.ofReal I ≤ T` from a finite-horizon contradiction for
`tstar = T.toReal < I`. -/
private lemma ofReal_le_of_lt_contradiction {T : ENNReal} (hT_pos : 0 < T) {I : ℝ} (hI_pos : 0 < I)
    (h : ∀ tstar : ℝ, 0 < tstar → tstar < I → ENNReal.ofReal tstar = T → False) :
    ENNReal.ofReal I ≤ T := by
  refine le_of_forall_lt (fun c hc ↦ ?_)
  have hc_top : c < ⊤ := hc.trans_le le_top
  by_contra hnot
  have hle_c : T ≤ c := not_lt.mp hnot
  have hT_ne_top : T ≠ ⊤ := (hle_c.trans_lt hc_top).ne
  have htstar_pos : 0 < T.toReal := ENNReal.toReal_pos hT_pos.ne' hT_ne_top
  have h_eq : ENNReal.ofReal T.toReal = T := ENNReal.ofReal_toReal hT_ne_top
  have htstar_lt_I : T.toReal < I :=
    (ENNReal.ofReal_lt_ofReal_iff hI_pos).mp (h_eq.symm ▸ (hle_c.trans_lt hc))
  exact h T.toReal htstar_pos htstar_lt_I h_eq

/-! ### 3. Case 1a: `y₀ < 0`, `Odd n` — Forward Blow-Up Time, Limit, and Strict Bound -/

/-- **Blow-up time Case 1a** (`y₀ < 0`, `Odd n`): `posMaxTime k y₀` is finite and equals
`ENNReal.ofReal (∫ y in Iic y₀, negBlowupIntegrand k y)`. -/
theorem posMaxTime_eq_ofReal_integral_of_neg_odd {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_odd : Odd n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    posMaxTime k y₀ = ENNReal.ofReal (∫ y in Iic y₀, negBlowupIntegrand k y) := by
  let I : ℝ := ∫ y in Iic y₀, negBlowupIntegrand k y
  have hint : IntegrableOn (negBlowupIntegrand k) (Iic y₀) :=
    integrableOn_negBlowupIntegrand_Iic hn hk_pos hk_mono hy₀
  have ht_lt_I : ∀ t : ℝ, 0 ≤ t → t ∈ maximalInterval k y₀ → t < I := by
    intro t ht0 ht
    have h_eq := intervalIntegral_negBlowupIntegrand_of_neg_odd hk_pos hn_odd hy₀ ht0 ht
    have h_anti := antitoneOn_maximalSol_of_neg_odd hk_pos hn_odd hy₀
    have hyt : maximalSol k y₀ t ≤ y₀ := by
      rcases ht0.eq_or_lt with rfl | ht_pos
      · exact (maximalSol_zero k y₀).le
      · simpa using (h_anti (zero_mem_maximalInterval k y₀) ht ht_pos).le
    have hsub_int :
        I - t = ∫ y in Iic (maximalSol k y₀ t), negBlowupIntegrand k y := by
      have h_union : Iic (maximalSol k y₀ t) ∪ Ioc (maximalSol k y₀ t) y₀ = Iic y₀ :=
        Iic_union_Ioc_eq_Iic hyt
      have h_disj : Disjoint (Iic (maximalSol k y₀ t)) (Ioc (maximalSol k y₀ t) y₀) :=
        Iic_disjoint_Ioc le_rfl
      have h1 : IntegrableOn (negBlowupIntegrand k) (Iic (maximalSol k y₀ t)) :=
        hint.mono_set (Iic_subset_Iic.mpr hyt)
      have h2 : IntegrableOn (negBlowupIntegrand k) (Ioc (maximalSol k y₀ t) y₀) :=
        hint.mono_set Ioc_subset_Iic_self
      have hadd := setIntegral_union h_disj measurableSet_Ioc h1 h2
      rw [h_union] at hadd
      have h_ioc : ∫ y in Ioc (maximalSol k y₀ t) y₀, negBlowupIntegrand k y = t := by
        rwa [← intervalIntegral.integral_of_le hyt]
      linarith
    have hrem_pos : 0 < ∫ y in Iic (maximalSol k y₀ t), negBlowupIntegrand k y := by
      have h1 : IntegrableOn (negBlowupIntegrand k) (Iic (maximalSol k y₀ t)) :=
        hint.mono_set (Iic_subset_Iic.mpr hyt)
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦
          (negBlowupIntegrand_pos hk_pos
            ((mem_Iic.mp hy).trans_lt (maximalSol_mem_Iio_zero k hy₀ ht))).le) h1]
      have hsupp : Function.support (negBlowupIntegrand k) ∩ Iic (maximalSol k y₀ t) =
          Iic (maximalSol k y₀ t) := by
        ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hy
        exact (negBlowupIntegrand_pos hk_pos
          ((mem_Iic.mp hy).trans_lt (maximalSol_mem_Iio_zero k hy₀ ht))).ne'
      rw [hsupp, Real.volume_Iic]
      exact pos_iff_ne_zero.mpr (by simp)
    linarith
  have hle_I : posMaxTime k y₀ ≤ ENNReal.ofReal I := by
    rw [posMaxTime_def]
    refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ODE.nonneg_of_mem_forwardExistenceSet ht
    have htI : t ∈ maximalInterval k y₀ :=
      (mem_maximalInterval_iff_forwardExistenceSet ht0).mpr ht
    exact ENNReal.ofReal_le_ofReal (ht_lt_I t ht0 htI).le
  have hI_le : ENNReal.ofReal I ≤ posMaxTime k y₀ := by
    have hI_pos : 0 < I := by simpa using ht_lt_I 0 le_rfl (zero_mem_maximalInterval k y₀)
    refine ofReal_le_of_lt_contradiction (posMaxTime_pos k y₀) hI_pos
      fun tstar htstar_pos htstar_lt_I h_eq ↦ ?_
    have hpos_ne_top : posMaxTime k y₀ ≠ ⊤ := fun htop ↦ by simp [htop] at h_eq
    have h_tend_Iic : Tendsto (fun b : ℝ ↦ ∫ y in b..y₀, negBlowupIntegrand k y) atBot (𝓝 I) :=
      intervalIntegral_tendsto_integral_Iic y₀ hint tendsto_id
    obtain ⟨M, hM⟩ := eventually_atBot.mp (h_tend_Iic.eventually (Ioi_mem_nhds htstar_lt_I))
    let y_bot : ℝ := min M (y₀ - 1)
    have hy_bot_le : y_bot ≤ M := min_le_left _ _
    have hy_bot_lt : y_bot < y₀ := (min_le_right _ _).trans_lt (by linarith)
    have htstar_lt_int : tstar < ∫ y in y_bot..y₀, negBlowupIntegrand k y := hM y_bot hy_bot_le
    refine not_mem_Icc_of_finite_forwardMaxHorizon (locallyLipschitz_odeField k) (a := y_bot)
      (b := y₀) hpos_ne_top (fun s hs0 hs_lt z hz ↦ ?_)
    have hs_mem : s ∈ maximalInterval k y₀ := (mem_maximalInterval_of_nonneg hs0).mpr hs_lt
    have hs_lt_tstar : s < tstar := by
      rw [← posMaxTime_def, ← h_eq] at hs_lt
      exact (ENNReal.ofReal_lt_ofReal_iff htstar_pos).mp hs_lt
    have hzs_eq : z s = maximalSol k y₀ s := by
      have hsub := subset_maximalInterval_and_eqOn isPreconnected_Icc ⟨le_rfl, hs0⟩ hz.apply_zero
        (fun u hu ↦ hz.hasDerivWithinAt hu)
      exact hsub.2 ⟨hs0, le_rfl⟩
    rw [hzs_eq]
    have h_anti := antitoneOn_maximalSol_of_neg_odd hk_pos hn_odd hy₀
    have h_le : maximalSol k y₀ s ≤ y₀ := by
      rcases hs0.eq_or_lt with rfl | hs_pos
      · exact (maximalSol_zero k y₀).le
      · simpa using (h_anti (zero_mem_maximalInterval k y₀) hs_mem hs_pos).le
    have h_int_s : ∫ y in maximalSol k y₀ s..y₀, negBlowupIntegrand k y = s :=
      intervalIntegral_negBlowupIntegrand_of_neg_odd hk_pos hn_odd hy₀ hs0 hs_mem
    have h_ge : y_bot ≤ maximalSol k y₀ s := by
      by_contra hlt_bot
      have hlt_bot' : maximalSol k y₀ s < y_bot := not_le.mp hlt_bot
      have h_cont_int : ContinuousOn (negBlowupIntegrand k) (Icc (maximalSol k y₀ s) y₀) :=
        (continuousOn_negBlowupIntegrand hk_pos).mono fun y hy ↦ hy.2.trans_lt hy₀
      have h_int_split :
          ∫ y in maximalSol k y₀ s..y₀, negBlowupIntegrand k y =
            (∫ y in maximalSol k y₀ s..y_bot, negBlowupIntegrand k y) +
              ∫ y in y_bot..y₀, negBlowupIntegrand k y := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact (h_cont_int.mono (Icc_subset_Icc_right hy_bot_lt.le)).intervalIntegrable_of_Icc
            hlt_bot'.le
        · exact (h_cont_int.mono (Icc_subset_Icc_left hlt_bot'.le)).intervalIntegrable_of_Icc
            hy_bot_lt.le
      have h_nonneg_left : 0 ≤ ∫ y in maximalSol k y₀ s..y_bot, negBlowupIntegrand k y :=
        intervalIntegral.integral_nonneg hlt_bot'.le fun y hy ↦
          (negBlowupIntegrand_pos hk_pos (hy.2.trans_lt (hy_bot_lt.trans hy₀))).le
      linarith
    exact ⟨h_ge, h_le⟩
  exact le_antisymm hle_I hI_le

/-- Real-valued blow-up time formula for Case 1a (`y₀ < 0`, `Odd n`):
`(posMaxTime k y₀).toReal = ∫ y in Iic y₀, negBlowupIntegrand k y`. -/
theorem toReal_posMaxTime_eq_integral_of_neg_odd {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_odd : Odd n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (posMaxTime k y₀).toReal = ∫ y in Iic y₀, negBlowupIntegrand k y := by
  have hI_nonneg : 0 ≤ ∫ y in Iic y₀, negBlowupIntegrand k y :=
    setIntegral_nonneg measurableSet_Iic fun y hy ↦
      (negBlowupIntegrand_pos hk_pos ((mem_Iic.mp hy).trans_lt hy₀)).le
  rw [posMaxTime_eq_ofReal_integral_of_neg_odd hn hk_pos hk_mono hn_odd hy₀,
    ENNReal.toReal_ofReal hI_nonneg]

/-- Divergence at blow-up in Case 1a (`y₀ < 0`, `Odd n`): as `t → (posMaxTime k y₀).toReal`
from the left, `maximalSol k y₀ t → -∞`. -/
theorem tendsto_maximalSol_posMaxTime_atBot_of_neg_odd {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_odd : Odd n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    Tendsto (maximalSol k y₀) (𝓝[<] (posMaxTime k y₀).toReal) atBot := by
  let tstar : ℝ := (posMaxTime k y₀).toReal
  let I : ℝ := ∫ y in Iic y₀, negBlowupIntegrand k y
  have h_eq_tstar : tstar = I :=
    toReal_posMaxTime_eq_integral_of_neg_odd hn hk_pos hk_mono hn_odd hy₀
  have hint := integrableOn_negBlowupIntegrand_Iic hn hk_pos hk_mono hy₀
  have hpos_ne_top : posMaxTime k y₀ ≠ ⊤ := by
    rw [posMaxTime_eq_ofReal_integral_of_neg_odd hn hk_pos hk_mono hn_odd hy₀]
    exact ENNReal.ofReal_ne_top
  have htstar_pos : 0 < tstar := ENNReal.toReal_pos (posMaxTime_pos k y₀).ne' hpos_ne_top
  have heq_enn : ENNReal.ofReal tstar = posMaxTime k y₀ := ENNReal.ofReal_toReal hpos_ne_top
  rw [tendsto_atBot]
  intro B
  let M : ℝ := min B (y₀ - 1)
  have hM_le : M ≤ B := min_le_left _ _
  have hM_lt : M < y₀ := (min_le_right _ _).trans_lt (by linarith)
  have h_cont_Icc : ContinuousOn (negBlowupIntegrand k) (Icc M y₀) :=
    (continuousOn_negBlowupIntegrand hk_pos).mono fun y hy ↦ hy.2.trans_lt hy₀
  have h_int_M : ∫ y in M..y₀, negBlowupIntegrand k y < I := by
    have h_union : Iic M ∪ Ioc M y₀ = Iic y₀ := Iic_union_Ioc_eq_Iic hM_lt.le
    have h_disj : Disjoint (Iic M) (Ioc M y₀) := Iic_disjoint_Ioc le_rfl
    have h1 : IntegrableOn (negBlowupIntegrand k) (Iic M) :=
      hint.mono_set (Iic_subset_Iic.mpr hM_lt.le)
    have h2 : IntegrableOn (negBlowupIntegrand k) (Ioc M y₀) := hint.mono_set Ioc_subset_Iic_self
    have hadd := setIntegral_union h_disj measurableSet_Ioc h1 h2
    rw [h_union] at hadd
    have h1_pos : 0 < ∫ y in Iic M, negBlowupIntegrand k y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦
          (negBlowupIntegrand_pos hk_pos ((mem_Iic.mp hy).trans_lt (hM_lt.trans hy₀))).le) h1]
      have hsupp : Function.support (negBlowupIntegrand k) ∩ Iic M = Iic M := by
        ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hy
        exact (negBlowupIntegrand_pos hk_pos ((mem_Iic.mp hy).trans_lt (hM_lt.trans hy₀))).ne'
      rw [hsupp, Real.volume_Iic]
      exact pos_iff_ne_zero.mpr (by simp)
    rw [← intervalIntegral.integral_of_le hM_lt.le] at hadd
    linarith
  let t₀ : ℝ := max 0 (∫ y in M..y₀, negBlowupIntegrand k y)
  have ht₀_lt : t₀ < tstar := by
    rw [h_eq_tstar]
    exact max_lt (by rw [← h_eq_tstar]; exact htstar_pos) h_int_M
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioi_mem_nhds ht₀_lt] with t ht_gt ht_lt
  have ht0 : 0 ≤ t := (le_max_left 0 _).trans ht_gt.le
  have ht_mem : t ∈ maximalInterval k y₀ := by
    rw [mem_maximalInterval_of_nonneg ht0, ← heq_enn]
    exact (ENNReal.ofReal_lt_ofReal_iff htstar_pos).mpr ht_lt
  have h_eq_t : ∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y = t :=
    intervalIntegral_negBlowupIntegrand_of_neg_odd hk_pos hn_odd hy₀ ht0 ht_mem
  have h_anti := antitoneOn_maximalSol_of_neg_odd hk_pos hn_odd hy₀
  have h_yt_le : maximalSol k y₀ t ≤ y₀ := by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · exact (maximalSol_zero k y₀).le
    · simpa using (h_anti (zero_mem_maximalInterval k y₀) ht_mem ht_pos).le
  have h_yt_lt_M : maximalSol k y₀ t < M := by
    by_contra h_ge
    have hM_le_yt : M ≤ maximalSol k y₀ t := not_lt.mp h_ge
    have h_int_le :
        ∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y ≤
          ∫ y in M..y₀, negBlowupIntegrand k y := by
      have h_split :
          ∫ y in M..y₀, negBlowupIntegrand k y =
            (∫ y in M..maximalSol k y₀ t, negBlowupIntegrand k y) +
              ∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact (h_cont_Icc.mono (Icc_subset_Icc_right h_yt_le)).intervalIntegrable_of_Icc hM_le_yt
        · exact (h_cont_Icc.mono (Icc_subset_Icc_left hM_le_yt)).intervalIntegrable_of_Icc h_yt_le
      have h_nonneg : 0 ≤ ∫ y in M..maximalSol k y₀ t, negBlowupIntegrand k y :=
        intervalIntegral.integral_nonneg hM_le_yt fun y hy ↦
          (negBlowupIntegrand_pos hk_pos (hy.2.trans_lt (h_yt_le.trans_lt hy₀))).le
      linarith
    have ht_le_t0 : t ≤ t₀ := by
      rw [← h_eq_t]
      exact h_int_le.trans (le_max_right 0 _)
    exact absurd ht_gt (not_lt.mpr ht_le_t0)
  exact (h_yt_lt_M.le).trans hM_le

/-- **Strict upper bound in Case 1a** (`y₀ < 0`, `Odd n`):
`(posMaxTime k y₀).toReal < (k ⟨n - 1, _⟩) ^ n / (n * (-y₀) ^ n)`. -/
theorem toReal_posMaxTime_lt_bound_of_neg_odd {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_odd : Odd n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (posMaxTime k y₀).toReal <
      (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n / (n * (-y₀) ^ n) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [toReal_posMaxTime_eq_integral_of_neg_odd hn hk_pos hk_mono hn_odd hy₀,
    ← integral_neg_pow_Iic hn (k := k) hy₀]
  have hf_int : IntegrableOn (negBlowupIntegrand k) (Iic y₀) :=
    integrableOn_negBlowupIntegrand_Iic hn hk_pos hk_mono hy₀
  have hg_int : IntegrableOn (fun y : ℝ ↦ (k ilast) ^ n * ((-y) ^ (n + 1))⁻¹) (Iic y₀) :=
    integrableOn_neg_pow_Iic hn (k := k) hy₀
  have hdiff_int :
      IntegrableOn (fun y : ℝ ↦ (k ilast) ^ n * ((-y) ^ (n + 1))⁻¹ - negBlowupIntegrand k y)
        (Iic y₀) := hg_int.sub hf_int
  have hdiff_pos :
      0 < ∫ y in Iic y₀, (k ilast) ^ n * ((-y) ^ (n + 1))⁻¹ - negBlowupIntegrand k y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦
        sub_nonneg.mpr (negBlowupIntegrand_le_bound hn hk_pos hk_mono
          ((mem_Iic.mp hy).trans_lt hy₀))) hdiff_int]
    have hsupp :
        Function.support (fun y : ℝ ↦
            (k ilast) ^ n * ((-y) ^ (n + 1))⁻¹ - negBlowupIntegrand k y) ∩ Iic y₀ = Iic y₀ := by
      ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro hy
      exact (sub_pos.mpr (negBlowupIntegrand_lt_bound hn hk_pos hk_mono
        ((mem_Iic.mp hy).trans_lt hy₀))).ne'
    rw [hsupp, Real.volume_Iic]
    exact pos_iff_ne_zero.mpr (by simp)
  rw [integral_sub hg_int hf_int] at hdiff_pos
  linarith

/-! ### 4. Case 1b: `y₀ < 0`, `Even n` — Backward Blow-Up Time, Limit, and Strict Bound -/

/-- **Blow-up time Case 1b** (`y₀ < 0`, `Even n`): `negMaxTime k y₀` is finite and equals
`ENNReal.ofReal (∫ y in Iic y₀, negBlowupIntegrand k y)`. -/
theorem negMaxTime_eq_ofReal_integral_of_neg_even {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_even : Even n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    negMaxTime k y₀ = ENNReal.ofReal (∫ y in Iic y₀, negBlowupIntegrand k y) := by
  let I : ℝ := ∫ y in Iic y₀, negBlowupIntegrand k y
  have hint : IntegrableOn (negBlowupIntegrand k) (Iic y₀) :=
    integrableOn_negBlowupIntegrand_Iic hn hk_pos hk_mono hy₀
  have ht_lt_I : ∀ t : ℝ, t ≤ 0 → t ∈ maximalInterval k y₀ → -t < I := by
    intro t ht0 ht
    have h_eq := intervalIntegral_negBlowupIntegrand_of_neg_even hk_pos hn_even hy₀ ht0 ht
    have h_mono := strictMonoOn_maximalSol_of_neg_even hk_pos hn_even hy₀
    have hyt : maximalSol k y₀ t ≤ y₀ := by
      rcases ht0.eq_or_lt with rfl | ht_neg
      · exact (maximalSol_zero k y₀).le
      · simpa using (h_mono ht (zero_mem_maximalInterval k y₀) ht_neg).le
    have hsub_int :
        I - (-t) = ∫ y in Iic (maximalSol k y₀ t), negBlowupIntegrand k y := by
      have h_union : Iic (maximalSol k y₀ t) ∪ Ioc (maximalSol k y₀ t) y₀ = Iic y₀ :=
        Iic_union_Ioc_eq_Iic hyt
      have h_disj : Disjoint (Iic (maximalSol k y₀ t)) (Ioc (maximalSol k y₀ t) y₀) :=
        Iic_disjoint_Ioc le_rfl
      have h1 : IntegrableOn (negBlowupIntegrand k) (Iic (maximalSol k y₀ t)) :=
        hint.mono_set (Iic_subset_Iic.mpr hyt)
      have h2 : IntegrableOn (negBlowupIntegrand k) (Ioc (maximalSol k y₀ t) y₀) :=
        hint.mono_set Ioc_subset_Iic_self
      have hadd := setIntegral_union h_disj measurableSet_Ioc h1 h2
      rw [h_union] at hadd
      have h_ioc : ∫ y in Ioc (maximalSol k y₀ t) y₀, negBlowupIntegrand k y = -t := by
        rwa [← intervalIntegral.integral_of_le hyt]
      linarith
    have hrem_pos : 0 < ∫ y in Iic (maximalSol k y₀ t), negBlowupIntegrand k y := by
      have h1 : IntegrableOn (negBlowupIntegrand k) (Iic (maximalSol k y₀ t)) :=
        hint.mono_set (Iic_subset_Iic.mpr hyt)
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦
          (negBlowupIntegrand_pos hk_pos
            ((mem_Iic.mp hy).trans_lt (maximalSol_mem_Iio_zero k hy₀ ht))).le) h1]
      have hsupp : Function.support (negBlowupIntegrand k) ∩ Iic (maximalSol k y₀ t) =
          Iic (maximalSol k y₀ t) := by
        ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hy
        exact (negBlowupIntegrand_pos hk_pos
          ((mem_Iic.mp hy).trans_lt (maximalSol_mem_Iio_zero k hy₀ ht))).ne'
      rw [hsupp, Real.volume_Iic]
      exact pos_iff_ne_zero.mpr (by simp)
    linarith
  have hle_I : negMaxTime k y₀ ≤ ENNReal.ofReal I := by
    rw [negMaxTime_def]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := ODE.nonneg_of_mem_forwardExistenceSet hs
    have hneg_s_mem : -s ∈ maximalInterval k y₀ := by
      rw [mem_maximalInterval_iff_backwardExistenceSet (neg_nonpos.mpr hs0), neg_neg]
      exact hs
    have hlt := ht_lt_I (-s) (neg_nonpos.mpr hs0) hneg_s_mem
    rw [neg_neg] at hlt
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hI_le : ENNReal.ofReal I ≤ negMaxTime k y₀ := by
    have hI_pos : 0 < I := by simpa using ht_lt_I 0 le_rfl (zero_mem_maximalInterval k y₀)
    refine ofReal_le_of_lt_contradiction (negMaxTime_pos k y₀) hI_pos
      fun tstar htstar_pos htstar_lt_I h_eq ↦ ?_
    have hneg_ne_top : negMaxTime k y₀ ≠ ⊤ := fun htop ↦ by simp [htop] at h_eq
    have h_tend_Iic : Tendsto (fun b : ℝ ↦ ∫ y in b..y₀, negBlowupIntegrand k y) atBot (𝓝 I) :=
      intervalIntegral_tendsto_integral_Iic y₀ hint tendsto_id
    obtain ⟨M, hM⟩ := eventually_atBot.mp (h_tend_Iic.eventually (Ioi_mem_nhds htstar_lt_I))
    let y_bot : ℝ := min M (y₀ - 1)
    have hy_bot_le : y_bot ≤ M := min_le_left _ _
    have hy_bot_lt : y_bot < y₀ := (min_le_right _ _).trans_lt (by linarith)
    have htstar_lt_int : tstar < ∫ y in y_bot..y₀, negBlowupIntegrand k y := hM y_bot hy_bot_le
    refine not_mem_Icc_of_finite_forwardMaxHorizon (locallyLipschitz_odeField k).neg (a := y_bot)
      (b := y₀) hneg_ne_top (fun s hs0 hs_lt z hz ↦ ?_)
    have hs_mem : -s ∈ maximalInterval k y₀ := by
      rw [mem_maximalInterval_of_nonpos (neg_nonpos.mpr hs0), neg_neg]
      exact hs_lt
    have hs_lt_tstar : s < tstar := by
      rw [← negMaxTime_def, ← h_eq] at hs_lt
      exact (ENNReal.ofReal_lt_ofReal_iff htstar_pos).mp hs_lt
    have hzs_eq : z s = maximalSol k y₀ (-s) := by
      have hback : ∀ u ∈ Icc (-s) 0,
          HasDerivWithinAt (fun r ↦ z (-r)) (odeField k (z (-u))) (Icc (-s) 0) u := by
        intro u hu
        have hmaps : MapsTo (fun r : ℝ ↦ -r) (Icc (-s) 0) (Icc 0 s) :=
          fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have hd := (hz.hasDerivWithinAt (hmaps hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt
          hmaps
        simpa [Function.comp_def, Pi.neg_apply, smul_eq_mul] using hd
      have hsub := subset_maximalInterval_and_eqOn isPreconnected_Icc ⟨neg_nonpos.mpr hs0, le_rfl⟩
        (by simpa using hz.apply_zero) hback
      have h_eq := hsub.2 ⟨le_rfl, neg_nonpos.mpr hs0⟩
      simpa using h_eq
    rw [hzs_eq]
    have h_mono := strictMonoOn_maximalSol_of_neg_even hk_pos hn_even hy₀
    have h_le : maximalSol k y₀ (-s) ≤ y₀ := by
      rcases hs0.eq_or_lt with rfl | hs_pos
      · simp
      · simpa using (h_mono hs_mem (zero_mem_maximalInterval k y₀) (neg_lt_zero.mpr hs_pos)).le
    have h_int_s : ∫ y in maximalSol k y₀ (-s)..y₀, negBlowupIntegrand k y = s := by
      simpa using intervalIntegral_negBlowupIntegrand_of_neg_even hk_pos hn_even hy₀
        (neg_nonpos.mpr hs0) hs_mem
    have h_ge : y_bot ≤ maximalSol k y₀ (-s) := by
      by_contra hlt_bot
      have hlt_bot' : maximalSol k y₀ (-s) < y_bot := not_le.mp hlt_bot
      have h_cont_int : ContinuousOn (negBlowupIntegrand k) (Icc (maximalSol k y₀ (-s)) y₀) :=
        (continuousOn_negBlowupIntegrand hk_pos).mono fun y hy ↦ hy.2.trans_lt hy₀
      have h_int_split :
          ∫ y in maximalSol k y₀ (-s)..y₀, negBlowupIntegrand k y =
            (∫ y in maximalSol k y₀ (-s)..y_bot, negBlowupIntegrand k y) +
              ∫ y in y_bot..y₀, negBlowupIntegrand k y := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact (h_cont_int.mono (Icc_subset_Icc_right hy_bot_lt.le)).intervalIntegrable_of_Icc
            hlt_bot'.le
        · exact (h_cont_int.mono (Icc_subset_Icc_left hlt_bot'.le)).intervalIntegrable_of_Icc
            hy_bot_lt.le
      have h_nonneg_left : 0 ≤ ∫ y in maximalSol k y₀ (-s)..y_bot, negBlowupIntegrand k y :=
        intervalIntegral.integral_nonneg hlt_bot'.le fun y hy ↦
          (negBlowupIntegrand_pos hk_pos (hy.2.trans_lt (hy_bot_lt.trans hy₀))).le
      linarith
    exact ⟨h_ge, h_le⟩
  exact le_antisymm hle_I hI_le

/-- Real-valued blow-up time formula for Case 1b (`y₀ < 0`, `Even n`):
`(negMaxTime k y₀).toReal = ∫ y in Iic y₀, negBlowupIntegrand k y`. -/
theorem toReal_negMaxTime_eq_integral_of_neg_even {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_even : Even n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (negMaxTime k y₀).toReal = ∫ y in Iic y₀, negBlowupIntegrand k y := by
  have hI_nonneg : 0 ≤ ∫ y in Iic y₀, negBlowupIntegrand k y :=
    setIntegral_nonneg measurableSet_Iic fun y hy ↦
      (negBlowupIntegrand_pos hk_pos ((mem_Iic.mp hy).trans_lt hy₀)).le
  rw [negMaxTime_eq_ofReal_integral_of_neg_even hn hk_pos hk_mono hn_even hy₀,
    ENNReal.toReal_ofReal hI_nonneg]

/-- Divergence at blow-up in Case 1b (`y₀ < 0`, `Even n`): as `t → -(negMaxTime k y₀).toReal`
from the right, `maximalSol k y₀ t → -∞`. -/
theorem tendsto_maximalSol_negMaxTime_atBot_of_neg_even {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_even : Even n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    Tendsto (maximalSol k y₀) (𝓝[>] (-(negMaxTime k y₀).toReal)) atBot := by
  let tstar : ℝ := (negMaxTime k y₀).toReal
  let I : ℝ := ∫ y in Iic y₀, negBlowupIntegrand k y
  have h_eq_tstar : tstar = I :=
    toReal_negMaxTime_eq_integral_of_neg_even hn hk_pos hk_mono hn_even hy₀
  have hint := integrableOn_negBlowupIntegrand_Iic hn hk_pos hk_mono hy₀
  have hneg_ne_top : negMaxTime k y₀ ≠ ⊤ := by
    rw [negMaxTime_eq_ofReal_integral_of_neg_even hn hk_pos hk_mono hn_even hy₀]
    exact ENNReal.ofReal_ne_top
  have htstar_pos : 0 < tstar := ENNReal.toReal_pos (negMaxTime_pos k y₀).ne' hneg_ne_top
  have heq_enn : ENNReal.ofReal tstar = negMaxTime k y₀ := ENNReal.ofReal_toReal hneg_ne_top
  rw [tendsto_atBot]
  intro B
  let M : ℝ := min B (y₀ - 1)
  have hM_le : M ≤ B := min_le_left _ _
  have hM_lt : M < y₀ := (min_le_right _ _).trans_lt (by linarith)
  have h_cont_Icc : ContinuousOn (negBlowupIntegrand k) (Icc M y₀) :=
    (continuousOn_negBlowupIntegrand hk_pos).mono fun y hy ↦ hy.2.trans_lt hy₀
  have h_int_M : ∫ y in M..y₀, negBlowupIntegrand k y < I := by
    have h_union : Iic M ∪ Ioc M y₀ = Iic y₀ := Iic_union_Ioc_eq_Iic hM_lt.le
    have h_disj : Disjoint (Iic M) (Ioc M y₀) := Iic_disjoint_Ioc le_rfl
    have h1 : IntegrableOn (negBlowupIntegrand k) (Iic M) :=
      hint.mono_set (Iic_subset_Iic.mpr hM_lt.le)
    have h2 : IntegrableOn (negBlowupIntegrand k) (Ioc M y₀) := hint.mono_set Ioc_subset_Iic_self
    have hadd := setIntegral_union h_disj measurableSet_Ioc h1 h2
    rw [h_union] at hadd
    have h1_pos : 0 < ∫ y in Iic M, negBlowupIntegrand k y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦
          (negBlowupIntegrand_pos hk_pos ((mem_Iic.mp hy).trans_lt (hM_lt.trans hy₀))).le) h1]
      have hsupp : Function.support (negBlowupIntegrand k) ∩ Iic M = Iic M := by
        ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hy
        exact (negBlowupIntegrand_pos hk_pos ((mem_Iic.mp hy).trans_lt (hM_lt.trans hy₀))).ne'
      rw [hsupp, Real.volume_Iic]
      exact pos_iff_ne_zero.mpr (by simp)
    rw [← intervalIntegral.integral_of_le hM_lt.le] at hadd
    linarith
  let t₀ : ℝ := max 0 (∫ y in M..y₀, negBlowupIntegrand k y)
  have ht₀_lt : t₀ < tstar := by
    rw [h_eq_tstar]
    exact max_lt (by rw [← h_eq_tstar]; exact htstar_pos) h_int_M
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (show -tstar < -t₀ from neg_lt_neg ht₀_lt)] with t ht_lt ht_gt
  have ht0 : t ≤ 0 := ht_lt.le.trans (neg_nonpos.mpr (le_max_left 0 _))
  have ht_mem : t ∈ maximalInterval k y₀ := by
    rw [mem_maximalInterval_of_nonpos ht0, ← heq_enn]
    exact (ENNReal.ofReal_lt_ofReal_iff htstar_pos).mpr (by linarith [mem_Ioi.mp ht_gt])
  have h_eq_t : ∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y = -t :=
    intervalIntegral_negBlowupIntegrand_of_neg_even hk_pos hn_even hy₀ ht0 ht_mem
  have h_mono := strictMonoOn_maximalSol_of_neg_even hk_pos hn_even hy₀
  have h_yt_le : maximalSol k y₀ t ≤ y₀ := by
    rcases ht0.eq_or_lt with rfl | ht_neg
    · exact (maximalSol_zero k y₀).le
    · simpa using (h_mono ht_mem (zero_mem_maximalInterval k y₀) ht_neg).le
  have h_yt_lt_M : maximalSol k y₀ t < M := by
    by_contra h_ge
    have hM_le_yt : M ≤ maximalSol k y₀ t := not_lt.mp h_ge
    have h_int_le :
        ∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y ≤
          ∫ y in M..y₀, negBlowupIntegrand k y := by
      have h_split :
          ∫ y in M..y₀, negBlowupIntegrand k y =
            (∫ y in M..maximalSol k y₀ t, negBlowupIntegrand k y) +
              ∫ y in maximalSol k y₀ t..y₀, negBlowupIntegrand k y := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact (h_cont_Icc.mono (Icc_subset_Icc_right h_yt_le)).intervalIntegrable_of_Icc hM_le_yt
        · exact (h_cont_Icc.mono (Icc_subset_Icc_left hM_le_yt)).intervalIntegrable_of_Icc h_yt_le
      have h_nonneg : 0 ≤ ∫ y in M..maximalSol k y₀ t, negBlowupIntegrand k y :=
        intervalIntegral.integral_nonneg hM_le_yt fun y hy ↦
          (negBlowupIntegrand_pos hk_pos (hy.2.trans_lt (h_yt_le.trans_lt hy₀))).le
      linarith
    have h_neg_t_le : -t ≤ t₀ := by
      rw [← h_eq_t]
      exact h_int_le.trans (le_max_right 0 _)
    have ht_lt' : t < -t₀ := ht_lt
    linarith
  exact (h_yt_lt_M.le).trans hM_le

/-- **Strict upper bound in Case 1b** (`y₀ < 0`, `Even n`):
`(negMaxTime k y₀).toReal < (k ⟨n - 1, _⟩) ^ n / (n * (-y₀) ^ n)`. -/
theorem toReal_negMaxTime_lt_bound_of_neg_even {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_even : Even n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (negMaxTime k y₀).toReal <
      (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n / (n * (-y₀) ^ n) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [toReal_negMaxTime_eq_integral_of_neg_even hn hk_pos hk_mono hn_even hy₀,
    ← integral_neg_pow_Iic hn (k := k) hy₀]
  have hf_int : IntegrableOn (negBlowupIntegrand k) (Iic y₀) :=
    integrableOn_negBlowupIntegrand_Iic hn hk_pos hk_mono hy₀
  have hg_int : IntegrableOn (fun y : ℝ ↦ (k ilast) ^ n * ((-y) ^ (n + 1))⁻¹) (Iic y₀) :=
    integrableOn_neg_pow_Iic hn (k := k) hy₀
  have hdiff_int :
      IntegrableOn (fun y : ℝ ↦ (k ilast) ^ n * ((-y) ^ (n + 1))⁻¹ - negBlowupIntegrand k y)
        (Iic y₀) := hg_int.sub hf_int
  have hdiff_pos :
      0 < ∫ y in Iic y₀, (k ilast) ^ n * ((-y) ^ (n + 1))⁻¹ - negBlowupIntegrand k y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦
        sub_nonneg.mpr (negBlowupIntegrand_le_bound hn hk_pos hk_mono
          ((mem_Iic.mp hy).trans_lt hy₀))) hdiff_int]
    have hsupp :
        Function.support (fun y : ℝ ↦
            (k ilast) ^ n * ((-y) ^ (n + 1))⁻¹ - negBlowupIntegrand k y) ∩ Iic y₀ = Iic y₀ := by
      ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro hy
      exact (sub_pos.mpr (negBlowupIntegrand_lt_bound hn hk_pos hk_mono
        ((mem_Iic.mp hy).trans_lt hy₀))).ne'
    rw [hsupp, Real.volume_Iic]
    exact pos_iff_ne_zero.mpr (by simp)
  rw [integral_sub hg_int hf_int] at hdiff_pos
  linarith

/-! ### 5. Case 2: `y₀ > k ⟨n - 1, _⟩` — Backward Blow-Up Time, Limit, and Strict Bound -/

/-- **Blow-up time Case 2** (`y₀ > k ⟨n - 1, _⟩`): `negMaxTime k y₀` is finite and equals
`ENNReal.ofReal (∫ y in Ioi y₀, posBlowupIntegrand k y)`. -/
theorem negMaxTime_eq_ofReal_integral_of_gt_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    negMaxTime k y₀ = ENNReal.ofReal (∫ y in Ioi y₀, posBlowupIntegrand k y) := by
  let I : ℝ := ∫ y in Ioi y₀, posBlowupIntegrand k y
  have hint : IntegrableOn (posBlowupIntegrand k) (Ioi y₀) :=
    integrableOn_posBlowupIntegrand_Ioi hn hk_pos hk_mono hy₀
  have ht_lt_I : ∀ t : ℝ, t ≤ 0 → t ∈ maximalInterval k y₀ → -t < I := by
    intro t ht0 ht
    have h_eq := intervalIntegral_posBlowupIntegrand_of_gt_last hn hk_pos hk_mono hy₀ ht0 ht
    have h_anti := antitoneOn_maximalSol_of_gt_last hn hk_pos hk_mono hy₀
    have hyt : y₀ ≤ maximalSol k y₀ t := by
      rcases ht0.eq_or_lt with rfl | ht_neg
      · exact (maximalSol_zero k y₀).symm.le
      · simpa using (h_anti ht (zero_mem_maximalInterval k y₀) ht_neg).le
    have hsub_int :
        I - (-t) = ∫ y in Ioi (maximalSol k y₀ t), posBlowupIntegrand k y := by
      have h_union : Ioc y₀ (maximalSol k y₀ t) ∪ Ioi (maximalSol k y₀ t) = Ioi y₀ :=
        Ioc_union_Ioi_eq_Ioi hyt
      have h_disj : Disjoint (Ioc y₀ (maximalSol k y₀ t)) (Ioi (maximalSol k y₀ t)) :=
        Ioc_disjoint_Ioi_same
      have h1 : IntegrableOn (posBlowupIntegrand k) (Ioc y₀ (maximalSol k y₀ t)) :=
        hint.mono_set Ioc_subset_Ioi_self
      have h2 : IntegrableOn (posBlowupIntegrand k) (Ioi (maximalSol k y₀ t)) :=
        hint.mono_set (Ioi_subset_Ioi hyt)
      have hadd := setIntegral_union h_disj measurableSet_Ioi h1 h2
      rw [h_union] at hadd
      have h_ioc : ∫ y in Ioc y₀ (maximalSol k y₀ t), posBlowupIntegrand k y = -t := by
        rwa [← intervalIntegral.integral_of_le hyt]
      linarith
    have hrem_pos : 0 < ∫ y in Ioi (maximalSol k y₀ t), posBlowupIntegrand k y := by
      have h2 : IntegrableOn (posBlowupIntegrand k) (Ioi (maximalSol k y₀ t)) :=
        hint.mono_set (Ioi_subset_Ioi hyt)
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
          (posBlowupIntegrand_pos hn hk_pos hk_mono
            ((maximalSol_mem_Ioi_last hn hk_pos hy₀ ht).trans (mem_Ioi.mp hy))).le) h2]
      have hsupp :
          Function.support (posBlowupIntegrand k) ∩ Ioi (maximalSol k y₀ t) =
            Ioi (maximalSol k y₀ t) := by
        ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hy
        exact (posBlowupIntegrand_pos hn hk_pos hk_mono
          ((maximalSol_mem_Ioi_last hn hk_pos hy₀ ht).trans (mem_Ioi.mp hy))).ne'
      rw [hsupp, Real.volume_Ioi]
      exact pos_iff_ne_zero.mpr (by simp)
    linarith
  have hle_I : negMaxTime k y₀ ≤ ENNReal.ofReal I := by
    rw [negMaxTime_def]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := ODE.nonneg_of_mem_forwardExistenceSet hs
    have hneg_s_mem : -s ∈ maximalInterval k y₀ := by
      rw [mem_maximalInterval_iff_backwardExistenceSet (neg_nonpos.mpr hs0), neg_neg]
      exact hs
    have hlt := ht_lt_I (-s) (neg_nonpos.mpr hs0) hneg_s_mem
    rw [neg_neg] at hlt
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hI_le : ENNReal.ofReal I ≤ negMaxTime k y₀ := by
    have hI_pos : 0 < I := by simpa using ht_lt_I 0 le_rfl (zero_mem_maximalInterval k y₀)
    refine ofReal_le_of_lt_contradiction (negMaxTime_pos k y₀) hI_pos
      fun tstar htstar_pos htstar_lt_I h_eq ↦ ?_
    have hneg_ne_top : negMaxTime k y₀ ≠ ⊤ := fun htop ↦ by simp [htop] at h_eq
    have h_tend_Ioi : Tendsto (fun b : ℝ ↦ ∫ y in y₀..b, posBlowupIntegrand k y) atTop (𝓝 I) :=
      intervalIntegral_tendsto_integral_Ioi y₀ hint tendsto_id
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h_tend_Ioi.eventually (Ioi_mem_nhds htstar_lt_I))
    let y_top : ℝ := max M (y₀ + 1)
    have hy_top_ge : M ≤ y_top := le_max_left _ _
    have hy_top_gt : y₀ < y_top := (by linarith : y₀ < y₀ + 1).trans_le (le_max_right _ _)
    have htstar_lt_int : tstar < ∫ y in y₀..y_top, posBlowupIntegrand k y := hM y_top hy_top_ge
    refine not_mem_Icc_of_finite_forwardMaxHorizon (locallyLipschitz_odeField k).neg (a := y₀)
      (b := y_top) hneg_ne_top (fun s hs0 hs_lt z hz ↦ ?_)
    have hs_mem : -s ∈ maximalInterval k y₀ := by
      rw [mem_maximalInterval_of_nonpos (neg_nonpos.mpr hs0), neg_neg]
      exact hs_lt
    have hs_lt_tstar : s < tstar := by
      rw [← negMaxTime_def, ← h_eq] at hs_lt
      exact (ENNReal.ofReal_lt_ofReal_iff htstar_pos).mp hs_lt
    have hzs_eq : z s = maximalSol k y₀ (-s) := by
      have hback : ∀ u ∈ Icc (-s) 0,
          HasDerivWithinAt (fun r ↦ z (-r)) (odeField k (z (-u))) (Icc (-s) 0) u := by
        intro u hu
        have hmaps : MapsTo (fun r : ℝ ↦ -r) (Icc (-s) 0) (Icc 0 s) :=
          fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have hd := (hz.hasDerivWithinAt (hmaps hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt
          hmaps
        simpa [Function.comp_def, Pi.neg_apply, smul_eq_mul] using hd
      have hsub := subset_maximalInterval_and_eqOn isPreconnected_Icc ⟨neg_nonpos.mpr hs0, le_rfl⟩
        (by simpa using hz.apply_zero) hback
      have h_eq := hsub.2 ⟨le_rfl, neg_nonpos.mpr hs0⟩
      simpa using h_eq
    rw [hzs_eq]
    have h_anti := antitoneOn_maximalSol_of_gt_last hn hk_pos hk_mono hy₀
    have h_ge : y₀ ≤ maximalSol k y₀ (-s) := by
      rcases hs0.eq_or_lt with rfl | hs_pos
      · simp
      · simpa using (h_anti hs_mem (zero_mem_maximalInterval k y₀) (neg_lt_zero.mpr hs_pos)).le
    have h_int_s : ∫ y in y₀..maximalSol k y₀ (-s), posBlowupIntegrand k y = s := by
      simpa using intervalIntegral_posBlowupIntegrand_of_gt_last hn hk_pos hk_mono hy₀
        (neg_nonpos.mpr hs0) hs_mem
    have h_le : maximalSol k y₀ (-s) ≤ y_top := by
      by_contra hgt_top
      have hgt_top' : y_top < maximalSol k y₀ (-s) := not_le.mp hgt_top
      have h_cont_int : ContinuousOn (posBlowupIntegrand k) (Icc y₀ (maximalSol k y₀ (-s))) :=
        (continuousOn_posBlowupIntegrand hn hk_pos hk_mono).mono fun y hy ↦ hy₀.trans_le hy.1
      have h_int_split :
          ∫ y in y₀..maximalSol k y₀ (-s), posBlowupIntegrand k y =
            (∫ y in y₀..y_top, posBlowupIntegrand k y) +
              ∫ y in y_top..maximalSol k y₀ (-s), posBlowupIntegrand k y := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact (h_cont_int.mono (Icc_subset_Icc_right hgt_top'.le)).intervalIntegrable_of_Icc
            hy_top_gt.le
        · exact (h_cont_int.mono (Icc_subset_Icc_left hy_top_gt.le)).intervalIntegrable_of_Icc
            hgt_top'.le
      have h_nonneg_right : 0 ≤ ∫ y in y_top..maximalSol k y₀ (-s), posBlowupIntegrand k y :=
        intervalIntegral.integral_nonneg hgt_top'.le fun y hy ↦
          (posBlowupIntegrand_pos hn hk_pos hk_mono ((hy₀.trans hy_top_gt).trans_le hy.1)).le
      linarith
    exact ⟨h_ge, h_le⟩
  exact le_antisymm hle_I hI_le

/-- Real-valued blow-up time formula for Case 2 (`y₀ > k ⟨n - 1, _⟩`):
`(negMaxTime k y₀).toReal = ∫ y in Ioi y₀, posBlowupIntegrand k y`. -/
theorem toReal_negMaxTime_eq_integral_of_gt_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    (negMaxTime k y₀).toReal = ∫ y in Ioi y₀, posBlowupIntegrand k y := by
  have hI_nonneg : 0 ≤ ∫ y in Ioi y₀, posBlowupIntegrand k y :=
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      (posBlowupIntegrand_pos hn hk_pos hk_mono (hy₀.trans (mem_Ioi.mp hy))).le
  rw [negMaxTime_eq_ofReal_integral_of_gt_last hn hk_pos hk_mono hy₀,
    ENNReal.toReal_ofReal hI_nonneg]

/-- Divergence at blow-up in Case 2 (`y₀ > k ⟨n - 1, _⟩`): as `t → -(negMaxTime k y₀).toReal`
from the right, `maximalSol k y₀ t → +∞`. -/
theorem tendsto_maximalSol_negMaxTime_atTop_of_gt_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    Tendsto (maximalSol k y₀) (𝓝[>] (-(negMaxTime k y₀).toReal)) atTop := by
  let tstar : ℝ := (negMaxTime k y₀).toReal
  let I : ℝ := ∫ y in Ioi y₀, posBlowupIntegrand k y
  have h_eq_tstar : tstar = I :=
    toReal_negMaxTime_eq_integral_of_gt_last hn hk_pos hk_mono hy₀
  have hint := integrableOn_posBlowupIntegrand_Ioi hn hk_pos hk_mono hy₀
  have hneg_ne_top : negMaxTime k y₀ ≠ ⊤ := by
    rw [negMaxTime_eq_ofReal_integral_of_gt_last hn hk_pos hk_mono hy₀]
    exact ENNReal.ofReal_ne_top
  have htstar_pos : 0 < tstar := ENNReal.toReal_pos (negMaxTime_pos k y₀).ne' hneg_ne_top
  have heq_enn : ENNReal.ofReal tstar = negMaxTime k y₀ := ENNReal.ofReal_toReal hneg_ne_top
  rw [tendsto_atTop]
  intro B
  let M : ℝ := max B (y₀ + 1)
  have hM_ge : B ≤ M := le_max_left _ _
  have hM_gt : y₀ < M := (by linarith : y₀ < y₀ + 1).trans_le (le_max_right _ _)
  have h_cont_Icc : ContinuousOn (posBlowupIntegrand k) (Icc y₀ M) :=
    (continuousOn_posBlowupIntegrand hn hk_pos hk_mono).mono fun y hy ↦ hy₀.trans_le hy.1
  have h_int_M : ∫ y in y₀..M, posBlowupIntegrand k y < I := by
    have h_union : Ioc y₀ M ∪ Ioi M = Ioi y₀ := Ioc_union_Ioi_eq_Ioi hM_gt.le
    have h_disj : Disjoint (Ioc y₀ M) (Ioi M) := Ioc_disjoint_Ioi_same
    have h1 : IntegrableOn (posBlowupIntegrand k) (Ioc y₀ M) := hint.mono_set Ioc_subset_Ioi_self
    have h2 : IntegrableOn (posBlowupIntegrand k) (Ioi M) :=
      hint.mono_set (Ioi_subset_Ioi hM_gt.le)
    have hadd := setIntegral_union h_disj measurableSet_Ioi h1 h2
    rw [h_union] at hadd
    have h2_pos : 0 < ∫ y in Ioi M, posBlowupIntegrand k y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
          (posBlowupIntegrand_pos hn hk_pos hk_mono
            ((hy₀.trans hM_gt).trans (mem_Ioi.mp hy))).le) h2]
      have hsupp : Function.support (posBlowupIntegrand k) ∩ Ioi M = Ioi M := by
        ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hy
        exact (posBlowupIntegrand_pos hn hk_pos hk_mono
          ((hy₀.trans hM_gt).trans (mem_Ioi.mp hy))).ne'
      rw [hsupp, Real.volume_Ioi]
      exact pos_iff_ne_zero.mpr (by simp)
    rw [← intervalIntegral.integral_of_le hM_gt.le] at hadd
    linarith
  let t₀ : ℝ := max 0 (∫ y in y₀..M, posBlowupIntegrand k y)
  have ht₀_lt : t₀ < tstar := by
    rw [h_eq_tstar]
    exact max_lt (by rw [← h_eq_tstar]; exact htstar_pos) h_int_M
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (show -tstar < -t₀ from neg_lt_neg ht₀_lt)] with t ht_lt ht_gt
  have ht0 : t ≤ 0 := ht_lt.le.trans (neg_nonpos.mpr (le_max_left 0 _))
  have ht_mem : t ∈ maximalInterval k y₀ := by
    rw [mem_maximalInterval_of_nonpos ht0, ← heq_enn]
    exact (ENNReal.ofReal_lt_ofReal_iff htstar_pos).mpr (by linarith [mem_Ioi.mp ht_gt])
  have h_eq_t : ∫ y in y₀..maximalSol k y₀ t, posBlowupIntegrand k y = -t :=
    intervalIntegral_posBlowupIntegrand_of_gt_last hn hk_pos hk_mono hy₀ ht0 ht_mem
  have h_anti := antitoneOn_maximalSol_of_gt_last hn hk_pos hk_mono hy₀
  have h_yt_ge : y₀ ≤ maximalSol k y₀ t := by
    rcases ht0.eq_or_lt with rfl | ht_neg
    · exact (maximalSol_zero k y₀).symm.le
    · simpa using (h_anti ht_mem (zero_mem_maximalInterval k y₀) ht_neg).le
  have h_yt_gt_M : M < maximalSol k y₀ t := by
    by_contra h_le
    have h_yt_le_M : maximalSol k y₀ t ≤ M := not_lt.mp h_le
    have h_int_le :
        ∫ y in y₀..maximalSol k y₀ t, posBlowupIntegrand k y ≤
          ∫ y in y₀..M, posBlowupIntegrand k y := by
      have h_split :
          ∫ y in y₀..M, posBlowupIntegrand k y =
            (∫ y in y₀..maximalSol k y₀ t, posBlowupIntegrand k y) +
              ∫ y in maximalSol k y₀ t..M, posBlowupIntegrand k y := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact (h_cont_Icc.mono (Icc_subset_Icc_right h_yt_le_M)).intervalIntegrable_of_Icc h_yt_ge
        · exact (h_cont_Icc.mono (Icc_subset_Icc_left h_yt_ge)).intervalIntegrable_of_Icc h_yt_le_M
      have h_nonneg : 0 ≤ ∫ y in maximalSol k y₀ t..M, posBlowupIntegrand k y :=
        intervalIntegral.integral_nonneg h_yt_le_M fun y hy ↦
          (posBlowupIntegrand_pos hn hk_pos hk_mono ((hy₀.trans_le h_yt_ge).trans_le hy.1)).le
      linarith
    have h_neg_t_le : -t ≤ t₀ := by
      rw [← h_eq_t]
      exact h_int_le.trans (le_max_right 0 _)
    have ht_lt' : t < -t₀ := ht_lt
    linarith
  exact hM_ge.trans h_yt_gt_M.le

/-- **Strict upper bound in Case 2** (`y₀ > k ⟨n - 1, _⟩`):
`(negMaxTime k y₀).toReal < (k ⟨n - 1, _⟩) ^ n / (n * (y₀ - k ⟨n - 1, _⟩) ^ n)`. -/
theorem toReal_negMaxTime_lt_bound_of_gt_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    (negMaxTime k y₀).toReal <
      (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n /
        (n * (y₀ - k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ n) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [toReal_negMaxTime_eq_integral_of_gt_last hn hk_pos hk_mono hy₀,
    ← integral_pos_pow_Ioi hn (k := k) hy₀]
  have hf_int : IntegrableOn (posBlowupIntegrand k) (Ioi y₀) :=
    integrableOn_posBlowupIntegrand_Ioi hn hk_pos hk_mono hy₀
  have hg_int : IntegrableOn (fun y : ℝ ↦ (k ilast) ^ n * ((y - k ilast) ^ (n + 1))⁻¹) (Ioi y₀) :=
    integrableOn_pos_pow_Ioi hn (k := k) hy₀
  have hdiff_int :
      IntegrableOn (fun y : ℝ ↦ (k ilast) ^ n * ((y - k ilast) ^ (n + 1))⁻¹ -
        posBlowupIntegrand k y) (Ioi y₀) := hg_int.sub hf_int
  have hdiff_pos :
      0 < ∫ y in Ioi y₀, (k ilast) ^ n * ((y - k ilast) ^ (n + 1))⁻¹ - posBlowupIntegrand k y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        sub_nonneg.mpr (posBlowupIntegrand_lt_bound hn hk_pos hk_mono
          (hy₀.trans (mem_Ioi.mp hy))).le) hdiff_int]
    have hsupp :
        Function.support (fun y : ℝ ↦
            (k ilast) ^ n * ((y - k ilast) ^ (n + 1))⁻¹ - posBlowupIntegrand k y) ∩ Ioi y₀ =
          Ioi y₀ := by
      ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro hy
      exact (sub_pos.mpr (posBlowupIntegrand_lt_bound hn hk_pos hk_mono
        (hy₀.trans (mem_Ioi.mp hy)))).ne'
    rw [hsupp, Real.volume_Ioi]
    exact pos_iff_ne_zero.mpr (by simp)
  rw [integral_sub hg_int hf_int] at hdiff_pos
  linarith

end Papers.arxiv_2203_08313
