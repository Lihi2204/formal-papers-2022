module

/- Source paper attribution (adapted work):
   Title: A Geometric(1/2) Distribution Associated with Record Breaking
   Authors: Daniel Q. Naiman, Fred Torcaso
   Source: https://arxiv.org/abs/2210.08426 (arXiv:2210.08426, 2022-10-15)
   Copyright: Copyright (c) 2022 Daniel Q. Naiman and Fred Torcaso
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
     https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied. -/

public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Cell Integrals and Reciprocal Sums for Uniform Pareto Record Breaking

Formalization of the telescoping cubic reciprocal sums, harmonic sum bounds, and exact
`Uniform(0, 1)` cell integrals via `MeasureTheory.lmarginal` from Daniel Q. Naiman and Fred
Torcaso, *A Geometric(1/2) Distribution Associated with Record Breaking* (`arXiv:2210.08426`,
`Manuscript.tex`, lines 1–344).

## Main declarations

- **Telescoping cubic reciprocal sums and harmonic bounds**:
  `Papers.«arxiv-2210.08426».sum_Icc_one_cubicRecip`,
  `Papers.«arxiv-2210.08426».sum_Icc_cubicRecip`,
  `Papers.«arxiv-2210.08426».inv_mul_add_sum_range_cubicRecip`,
  `Papers.«arxiv-2210.08426».sum_Icc_inv_le_one_add_log`.
- **Exact `Uniform(0, 1)` cell integrals**:
  `Papers.«arxiv-2210.08426».measureReal_uniform_cellEvent`,
  `Papers.«arxiv-2210.08426».measureReal_uniform_cellEvent_one`,
  `Papers.«arxiv-2210.08426».measureReal_uniform_orderStat_top_two`.

## Source correspondence

Anchored to `Manuscript.tex` (lines 1–344):
- Line 111 (order-statistic event `{X_{(n-1)} = X_{n-1}, X_{(n)} = X_n}`):
  `Papers.«arxiv-2210.08426».measureReal_uniform_orderStat_top_two`.
- Lines 122–150 (`k = 1` cell probability integral):
  `Papers.«arxiv-2210.08426».measureReal_uniform_cellEvent_one`.
- Lines 153 and 157–163 (telescoping cubic reciprocal sum and `k = 1` algebraic sum):
  `Papers.«arxiv-2210.08426».sum_Icc_one_cubicRecip`,
  `Papers.«arxiv-2210.08426».inv_mul_add_sum_range_cubicRecip`.
- Lines 206–244 (general `k` cell probability integral `p(i₀, ..., i_k)`):
  `Papers.«arxiv-2210.08426».measureReal_uniform_cellEvent`.
- Lines 269–304 (`\label{sumexpression1}`, `\label{sumexpression2}`; general sub-interval cubic
  telescoping sum and harmonic bound): `Papers.«arxiv-2210.08426».sum_Icc_cubicRecip`,
  `Papers.«arxiv-2210.08426».sum_Icc_inv_le_one_add_log`.

## Formalization notes

See `README.md#formalization-notes` for full disproofs of the discrepancies in
`Manuscript.tex` (lines 1–344) repaired here: line 163
(`1/4 + 2/(n*(n+1))` vs. `1/4 + 1/(2*n*(n+1))`, `inv_mul_add_sum_range_cubicRecip`), line 304
(`i₀ - i_p` vs. `i₀ - i_{p-1}`, `sum_Icc_inv_le_one_add_log`), and line 336 (`+` vs. `-`
telescoping sign, `sum_Icc_one_cubicRecip`).
-/

namespace Papers.arxiv_2210_08426

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal Topology

public section

/-! ### Telescoping cubic reciprocal sums and harmonic bounds -/

/-- Exact telescoping identity for `∑ j ∈ Finset.Icc 1 m, (j * (j + 1) * (j + 2))⁻¹`. -/
theorem sum_Icc_one_cubicRecip (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) * (j + 1) * (j + 2))⁻¹ =
      1 / 4 - (2 * ((m : ℝ) + 1) * (m + 2))⁻¹ := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]; push_cast
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp; ring

/-- Exact telescoping identity over `Finset.Icc a b` for `1 ≤ a ≤ b + 1`. -/
theorem sum_Icc_cubicRecip {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, ((j : ℝ) * (j + 1) * (j + 2))⁻¹ =
      (2 * (a : ℝ) * (a + 1))⁻¹ - (2 * ((b : ℝ) + 1) * (b + 2))⁻¹ := by
  have hsplit : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum := Finset.sum_union hdisj (f := fun j : ℕ ↦ ((j : ℝ) * (j + 1) * (j + 2))⁻¹)
  rw [← hsplit, sum_Icc_one_cubicRecip b, sum_Icc_one_cubicRecip (a - 1),
    show ((a - 1 : ℕ) : ℝ) + 1 = a by rw [Nat.cast_sub ha, Nat.cast_one, sub_add_cancel],
    show ((a - 1 : ℕ) : ℝ) + 2 = a + 1 by rw [Nat.cast_sub ha, Nat.cast_one]; ring] at hsum
  linarith

/-- Exact `k = 1` finite sum identity, repairing the `2 / (n * (n + 1))` versus
`1 / (2 * n * (n + 1))` discrepancy in the source manuscript. -/
theorem inv_mul_add_sum_range_cubicRecip {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * (n + 1))⁻¹ +
        ∑ i ∈ Finset.range (n - 1), (((n - 1 - i : ℕ) : ℝ) * (n - i) * (n - i + 1))⁻¹ =
      1 / 4 + (2 * (n : ℝ) * (n + 1))⁻¹ := by
  have hsum : ∑ i ∈ Finset.range (n - 1), (((n - 1 - i : ℕ) : ℝ) * (n - i) * (n - i + 1))⁻¹ =
      ∑ j ∈ Finset.Icc 1 (n - 1), ((j : ℝ) * (j + 1) * (j + 2))⁻¹ := by
    refine Finset.sum_nbij' (fun i ↦ n - 1 - i) (fun j ↦ n - 1 - j)
      (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      (fun i hi ↦ by simp only [Finset.mem_range] at hi; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega) fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi
    have hsub : ((n - 1 - i : ℕ) : ℝ) + 1 = (n : ℝ) - i := by
      rw [show ((n - 1 - i : ℕ) : ℝ) = ((n - (i + 1) : ℕ) : ℝ) by congr 1; omega,
        Nat.cast_sub (by omega : i + 1 ≤ n), Nat.cast_add, Nat.cast_one]; ring
    rw [hsub, show ((n - 1 - i : ℕ) : ℝ) + 2 = (n : ℝ) - i + 1 by linarith]
  rw [hsum, sum_Icc_one_cubicRecip (n - 1),
    show ((n - 1 : ℕ) : ℝ) + 1 = n by rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel],
    show ((n - 1 : ℕ) : ℝ) + 2 = n + 1 by rw [Nat.cast_sub hn, Nat.cast_one]; ring]
  have hpos1 : (n : ℝ) ≠ 0 := by positivity
  have hpos2 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Upper bound for any sub-harmonic sum `∑ j ∈ Finset.Icc a b, (j : ℝ)⁻¹` when `1 ≤ a`. -/
theorem sum_Icc_inv_le_one_add_log {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc a b, (j : ℝ)⁻¹ ≤ 1 + Real.log b :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left ha) fun _ _ _ ↦ by
      positivity).trans
    (by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log b)

/-! ### Exact `Uniform(0, 1)` cell integrals -/

private lemma uniformMeasure_zero_one_Iio (z : ℝ) :
    uniformMeasure 0 1 (Set.Iio z) = ENNReal.ofReal (min z 1) := by
  rcases le_or_gt z 0 with hz0 | hz0
  · have hinter : Set.Iio z ∩ Set.Ioc 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false]; rintro ⟨hx, hx0, -⟩; linarith
    rw [uniformMeasure_apply, hinter, measure_empty, mul_zero, min_eq_left (hz0.trans zero_le_one),
      ENNReal.ofReal_eq_zero.mpr hz0]
  · rcases le_or_gt z 1 with hz1 | hz1
    · rw [uniformMeasure_Iio zero_lt_one hz1, sub_zero, sub_zero, div_one, min_eq_left hz1]
    · have hinter : Set.Iio z ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, and_iff_right_iff_imp]
        exact fun hx ↦ hx.2.trans_lt hz1
      rw [uniformMeasure_apply, hinter, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
        Real.volume_Ioc, sub_zero, min_eq_right hz1.le]

private lemma uniformMeasure_zero_one_Ioo (a b : ℝ) :
    uniformMeasure 0 1 (Set.Ioo a b) = ENNReal.ofReal (min b 1 - max a 0) := by
  rw [uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  rcases le_or_gt (min b 1) (max a 0) with hle | _
  · have hinter : Set.Ioo a b ∩ Set.Ioc 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false]; rintro ⟨⟨h1, h2⟩, h3, h4⟩; linarith [max_lt h1 h3, le_min h2.le h4]
    rw [hinter, measure_empty, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle)]
  · refine le_antisymm ((measure_mono ?_).trans_eq Real.volume_Ioc)
      (Real.volume_Ioo.symm.trans_le (measure_mono ?_))
    · rintro x ⟨⟨hx1, hx2⟩, hx3, hx4⟩; exact ⟨max_lt hx1 hx3, le_min hx2.le hx4⟩
    · rintro x ⟨hx1, hx2⟩; exact ⟨⟨(le_max_left a 0).trans_lt hx1, hx2.trans_le (min_le_left b 1)⟩,
        (le_max_right a 0).trans_lt hx1, hx2.le.trans (min_le_right b 1)⟩

private lemma uniformMeasure_zero_one_Ioi (a : ℝ) :
    uniformMeasure 0 1 (Set.Ioi a) = ENNReal.ofReal (1 - max a 0) := by
  rw [uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  rcases le_or_gt 1 (max a 0) with hle | _
  · have hinter : Set.Ioi a ∩ Set.Ioc 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false]; rintro ⟨ha, hx0, hx1⟩; linarith [max_lt ha hx0]
    rw [hinter, measure_empty, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle)]
  · refine le_antisymm ((measure_mono ?_).trans_eq Real.volume_Ioc)
      (Real.volume_Ioo.symm.trans_le (measure_mono ?_))
    · exact fun x ⟨ha, hx0, hx1⟩ ↦ ⟨max_lt ha hx0, hx1⟩
    · exact fun x ⟨hx1, hx2⟩ ↦
        ⟨(le_max_left a 0).trans_lt hx1, (le_max_right a 0).trans_lt hx1, hx2.le⟩

private lemma measurableSet_coord_lt {m : ℕ} (a b : Fin m) :
    MeasurableSet {x : Fin m → ℝ | x a < x b} :=
  measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)

private lemma measurableSet_coord_Ioc {m : ℕ} (a : Fin m) :
    MeasurableSet {x : Fin m → ℝ | x a ∈ Set.Ioc (0 : ℝ) 1} :=
  measurableSet_Ioc.preimage (measurable_pi_apply a)

private lemma measurable_indicator_lt_coord {m : ℕ} (a b : Fin m) :
    Measurable (fun z : Fin m → ℝ ↦ (Set.Iio (z b)).indicator (1 : ℝ → ℝ≥0∞) (z a)) := by
  have heq : (fun z : Fin m → ℝ ↦ (Set.Iio (z b)).indicator (1 : ℝ → ℝ≥0∞) (z a)) =
      ({z : Fin m → ℝ | z a < z b}).indicator 1 := by
    funext z; by_cases hz : z a < z b <;> simp [hz]
  rw [heq]; exact measurable_const.indicator (measurableSet_coord_lt a b)

private def orderedSimplex (k' : ℕ) : Set (Fin (k' + 1) → ℝ) :=
  {u | 0 < u 0 ∧ (∀ p : Fin k', u p.castSucc < u p.succ) ∧ u (Fin.last k') ≤ 1}

private lemma measurableSet_orderedSimplex (k' : ℕ) : MeasurableSet (orderedSimplex k') := by
  simp only [orderedSimplex, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt measurable_const (measurable_pi_apply (0 : Fin (k' + 1)))).inter
    ((MeasurableSet.iInter fun p : Fin k' ↦ measurableSet_coord_lt p.castSucc p.succ).inter
      (measurableSet_le (measurable_pi_apply (Fin.last k')) measurable_const))

private lemma mem_Ioc_of_mem_orderedSimplex {k' : ℕ} {u : Fin (k' + 1) → ℝ}
    (hu : u ∈ orderedSimplex k') (q : Fin (k' + 1)) : u q ∈ Set.Ioc 0 1 := by
  have hmono : StrictMono u := Fin.strictMono_iff_lt_succ.mpr hu.2.1
  exact ⟨hu.1.trans_le (hmono.monotone (Fin.zero_le q)),
    (hmono.monotone (Fin.le_last q)).trans hu.2.2⟩

private noncomputable def simplexMonomial (k' : ℕ) (e : Fin (k' + 1) → ℕ)
    (u : Fin (k' + 1) → ℝ) : ℝ :=
  (orderedSimplex k').indicator (fun v ↦ ∏ p : Fin (k' + 1), v p ^ e p) u

private lemma measurable_simplexMonomial (k' : ℕ) (e : Fin (k' + 1) → ℕ) :
    Measurable (simplexMonomial k' e) :=
  (Finset.measurable_prod _ fun p _ ↦ (measurable_pi_apply p).pow_const (e p)).indicator
    (measurableSet_orderedSimplex k')

private lemma abs_simplexMonomial_le_one (k' : ℕ) (e : Fin (k' + 1) → ℕ)
    (u : Fin (k' + 1) → ℝ) : |simplexMonomial k' e u| ≤ 1 := by
  by_cases hu : u ∈ orderedSimplex k'
  · simp only [simplexMonomial, Set.indicator_of_mem hu]
    rw [abs_of_nonneg (Finset.prod_nonneg fun p _ ↦
        pow_nonneg (mem_Ioc_of_mem_orderedSimplex hu p).1.le _)]
    exact Finset.prod_le_one₀ (fun p _ ↦ pow_nonneg (mem_Ioc_of_mem_orderedSimplex hu p).1.le _)
      fun p _ ↦ pow_le_one₀ (mem_Ioc_of_mem_orderedSimplex hu p).1.le
        (mem_Ioc_of_mem_orderedSimplex hu p).2
  · simp [simplexMonomial, hu]

private lemma integrable_simplexMonomial (k' : ℕ) (e : Fin (k' + 1) → ℕ) :
    Integrable (simplexMonomial k' e)
      (Measure.pi (fun _ : Fin (k' + 1) ↦ uniformMeasure 0 1)) :=
  Integrable.of_bound (measurable_simplexMonomial k' e).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ by simpa using abs_simplexMonomial_le_one k' e u)

private lemma integral_uniform_indicator_Ioo {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) :
    ∫ a : ℝ, (Set.Ioo 0 c).indicator (fun x ↦ x ^ m) a ∂uniformMeasure 0 1 =
      ((m : ℝ) + 1)⁻¹ * c ^ (m + 1) := by
  rw [integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioo]
  have hinter : Set.Ioc 0 1 ∩ Set.Ioo 0 c = Set.Ioo 0 c := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, and_iff_right_iff_imp]
    rintro ⟨hx1, hx2⟩; exact ⟨hx1, hx2.le.trans hc1⟩
  rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc0,
    integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, div_eq_inv_mul]

private lemma integral_simplexMonomial (k' : ℕ) (e : Fin (k' + 1) → ℕ) :
    ∫ u : Fin (k' + 1) → ℝ, simplexMonomial k' e u
        ∂Measure.pi (fun _ : Fin (k' + 1) ↦ uniformMeasure 0 1) =
      ∏ m : Fin (k' + 1), (∑ q ∈ Finset.Iic m, ((e q : ℝ) + 1))⁻¹ := by
  induction k' with
  | zero =>
    have heq :
        ∫ u : Fin 1 → ℝ, simplexMonomial 0 e u ∂Measure.pi (fun _ ↦ uniformMeasure 0 1) =
          ∫ a : ℝ, (Set.Ioc 0 1).indicator (fun x ↦ x ^ e 0) a ∂uniformMeasure 0 1 := by
      have hmp := (measurePreserving_funUnique (uniformMeasure 0 1) (Fin 1)).integral_comp'
        (g := (Set.Ioc (0 : ℝ) 1).indicator (fun x ↦ x ^ e 0))
      rw [← hmp]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hu : u ∈ orderedSimplex 0 ↔ u 0 ∈ Set.Ioc 0 1 := by
        simp [orderedSimplex, Set.mem_Ioc]
      by_cases h : u 0 ∈ Set.Ioc 0 1
      · simp [simplexMonomial, Set.indicator_of_mem (hu.mpr h), Set.indicator_of_mem h]
      · simp [simplexMonomial, Set.indicator_of_notMem (mt hu.mp h), Set.indicator_of_notMem h]
    rw [heq, integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
      Set.inter_self, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, one_div]
    have hIic0 : Finset.Iic (0 : Fin 1) = {0} := by ext q; simp [Fin.eq_zero q]
    rw [Fin.prod_univ_one, hIic0, Finset.sum_singleton]
  | succ k' ih =>
    have hint := Measure.integrable_comp_finCons_of_abs_le (uniformMeasure 0 1)
      (measurable_simplexMonomial (k' + 1) e) (abs_simplexMonomial_le_one (k' + 1) e)
    rw [Measure.integral_pi_fin_succ_eq_integral_integral_finCons _ _ hint]
    let e' : Fin (k' + 1) → ℕ := fun p ↦ (if p = 0 then e 0 + 1 else 0) + e p.succ
    have hinner : ∀ w : Fin (k' + 1) → ℝ,
        ∫ a : ℝ, simplexMonomial (k' + 1) e (Fin.cons a w) ∂uniformMeasure 0 1 =
          ((e 0 : ℝ) + 1)⁻¹ * simplexMonomial k' e' w := fun w ↦ by
      by_cases hw : w ∈ orderedSimplex k'
      · have hw0 : w 0 ∈ Set.Ioc 0 1 := mem_Ioc_of_mem_orderedSimplex hw 0
        have hcons_iff : ∀ a : ℝ, Fin.cons a w ∈ orderedSimplex (k' + 1) ↔ a ∈ Set.Ioo 0 (w 0) := by
          intro a; simp only [orderedSimplex, Set.mem_ofPred_eq, Fin.cons_zero, Fin.cons_succ,
            Set.mem_Ioo]
          constructor
          · rintro ⟨ha0, hc, _⟩; exact ⟨ha0, hc 0⟩
          · rintro ⟨ha0, haw0⟩; refine ⟨ha0, fun p ↦ ?_, ?_⟩
            · cases p using Fin.cases with | zero => exact haw0 | succ p => exact hw.2.1 p
            · simpa [Fin.succ_last] using hw.2.2
        have heq_fn : (fun a : ℝ ↦ simplexMonomial (k' + 1) e (Fin.cons a w)) = fun a : ℝ ↦
            (∏ p : Fin (k' + 1), w p ^ e p.succ) *
              (Set.Ioo 0 (w 0)).indicator (fun x ↦ x ^ e 0) a := by
          funext a; by_cases ha : a ∈ Set.Ioo 0 (w 0)
          · simp only [simplexMonomial, Set.indicator_of_mem ((hcons_iff a).mpr ha),
              Set.indicator_of_mem ha, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
          · simp [simplexMonomial, Set.indicator_of_notMem (mt (hcons_iff a).mp ha),
              Set.indicator_of_notMem ha]
        rw [heq_fn, integral_const_mul, integral_uniform_indicator_Ioo hw0.1.le hw0.2 (e 0)]
        have hpow : w 0 ^ (e 0 + 1) * ∏ p : Fin (k' + 1), w p ^ e p.succ =
            ∏ p : Fin (k' + 1), w p ^ e' p := by
          simp only [e']; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          simp only [↓reduceIte, Fin.succ_ne_zero, zero_add, pow_add]; ring
        rw [mul_left_comm, mul_comm (∏ p, _), hpow]; simp [simplexMonomial, Set.indicator_of_mem hw]
      · have hzero : ∀ a : ℝ, simplexMonomial (k' + 1) e (Fin.cons a w) = 0 := fun a ↦ by
          have hnot : Fin.cons a w ∉ orderedSimplex (k' + 1) := fun hc ↦ hw
            ⟨hc.1.trans (by simpa using hc.2.1 0), fun p ↦ by simpa using hc.2.1 p.succ,
              by simpa [Fin.succ_last] using hc.2.2⟩
          simp [simplexMonomial, Set.indicator_of_notMem hnot]
        simp_rw [hzero]; simp [simplexMonomial, Set.indicator_of_notMem hw]
    simp_rw [hinner, integral_const_mul, ih e']
    conv_rhs => rw [Fin.prod_univ_succ]
    congr 1
    · have hIic0 : Finset.Iic (0 : Fin (k' + 2)) = {0} := by ext q; simp
      rw [hIic0, Finset.sum_singleton]
    · refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hm0 : (0 : Fin (k' + 1)) ∈ Finset.Iic m := Finset.mem_Iic.mpr (Fin.zero_le m)
      have hr0 : (0 : Fin (k' + 2)) ∈ Finset.Iic m.succ := Finset.mem_Iic.mpr (Fin.zero_le _)
      have hsum_eq :
          ∑ q ∈ Finset.Iic m, ((e' q : ℝ) + 1) = ∑ r ∈ Finset.Iic m.succ, ((e r : ℝ) + 1) := by
        rw [← Finset.add_sum_erase _ _ hm0]
        have he0 : ((e' 0 : ℝ) + 1) = ((e 0 : ℝ) + 1) + ((e (Fin.succ 0) : ℝ) + 1) := by
          simp only [e', ↓reduceIte, Fin.succ_zero_eq_one, Nat.cast_add, Nat.cast_one]; ring
        have htail : ∑ q ∈ (Finset.Iic m).erase 0, ((e' q : ℝ) + 1) =
            ∑ q ∈ (Finset.Iic m).erase 0, ((e q.succ : ℝ) + 1) :=
          Finset.sum_congr rfl fun q hq ↦ by simp [e', (Finset.mem_erase.mp hq).1]
        have hIic :
            ∑ r ∈ Finset.Iic m.succ, ((e r : ℝ) + 1) =
              ((e 0 : ℝ) + 1) + ∑ q ∈ Finset.Iic m, ((e q.succ : ℝ) + 1) := by
          rw [← Finset.add_sum_erase _ _ hr0]; congr 1
          refine (Finset.sum_bij (fun q _ ↦ q.succ)
            (fun q hq ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero q,
              Finset.mem_Iic.mpr (Fin.succ_le_succ_iff.mpr (Finset.mem_Iic.mp hq))⟩)
            (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
            (fun r hr ↦ ⟨r.pred (Finset.mem_erase.mp hr).1, Finset.mem_Iic.mpr
              (Fin.succ_le_succ_iff.mp (by
                rw [Fin.succ_pred]; exact Finset.mem_Iic.mp (Finset.mem_erase.mp hr).2)),
              Fin.succ_pred _ _⟩)
            (fun _ _ ↦ rfl)).symm
        rw [he0, htail, hIic, ← Finset.add_sum_erase _ _ hm0]; ring
      rw [hsum_eq]

private lemma lmarginal_prod_lt_coord {m : ℕ} {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (s : Finset (Fin m)) (k₀ : Fin m) (hk₀ : k₀ ∉ s)
    (base : (Fin m → ℝ) → ℝ≥0∞) (hbase_meas : Measurable base)
    (hbase_indep : ∀ x i, i ∈ s → ∀ y, base (Function.update x i y) = base x) :
    ∫⋯∫⁻_s, (fun x ↦ base x * ∏ j ∈ s, (Set.Iio (x k₀)).indicator 1 (x j))
        ∂(fun _ : Fin m ↦ μ₀) =
      fun x ↦ base x * (μ₀ (Set.Iio (x k₀))) ^ s.card := by
  induction s using Finset.induction_on generalizing base with
  | empty => simp
  | @insert a s ha ih =>
    have hka : k₀ ≠ a := fun h ↦ hk₀ (h ▸ Finset.mem_insert_self a s)
    have hks : k₀ ∉ s := fun h ↦ hk₀ (Finset.mem_insert_of_mem h)
    let base' : (Fin m → ℝ) → ℝ≥0∞ := fun z ↦ base z * (Set.Iio (z k₀)).indicator 1 (z a)
    have hbase'_meas : Measurable base' := hbase_meas.mul (measurable_indicator_lt_coord a k₀)
    have hbase'_indep : ∀ x i, i ∈ s → ∀ y, base' (Function.update x i y) = base' x :=
      fun x i hi y ↦ by
        simp only [base', hbase_indep x i (Finset.mem_insert_of_mem hi) y]
        rw [Function.update_of_ne (fun h : k₀ = i ↦ hks (h.symm ▸ hi)),
          Function.update_of_ne (fun h : a = i ↦ ha (h.symm ▸ hi))]
    have hprod_meas : Measurable
        (fun x : Fin m → ℝ ↦ base x * ∏ j ∈ insert a s, (Set.Iio (x k₀)).indicator 1 (x j)) :=
      hbase_meas.mul (Finset.measurable_prod _ fun j _ ↦ measurable_indicator_lt_coord j k₀)
    funext x; rw [lmarginal_insert _ hprod_meas ha x]
    have hbody : (fun z : Fin m → ℝ ↦
        base z * ∏ j ∈ insert a s, (Set.Iio (z k₀)).indicator 1 (z j)) =
        (fun z : Fin m → ℝ ↦ base' z * ∏ j ∈ s, (Set.Iio (z k₀)).indicator 1 (z j)) := by
      funext z; rw [Finset.prod_insert ha]; simp only [base']; ring
    simp_rw [hbody, ih hks base' hbase'_meas hbase'_indep]
    have hupd : ∀ y : ℝ,
        base' (Function.update x a y) * (μ₀ (Set.Iio ((Function.update x a y) k₀))) ^ s.card =
          (base x * (μ₀ (Set.Iio (x k₀))) ^ s.card) * (Set.Iio (x k₀)).indicator 1 y := fun y ↦ by
      simp only [base', hbase_indep x a (Finset.mem_insert_self a s) y,
        Function.update_of_ne hka, Function.update_self]; ring
    simp_rw [hupd]
    rw [lintegral_const_mul (base x * (μ₀ (Set.Iio (x k₀))) ^ s.card)
        (f := fun y ↦ (Set.Iio (x k₀)).indicator 1 y)
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator measurableSet_Iio),
      lintegral_indicator_one measurableSet_Iio, Finset.card_insert_of_notMem ha, pow_succ]
    ring

private lemma lmarginal_biUnion_gapBlock {n k : ℕ}
    (idxFin : Fin (k + 1) → Fin (n + 1))
    (gapBlock : Fin k → Finset (Fin (n + 1)))
    (hdisj_block : Pairwise fun p q ↦ Disjoint (gapBlock p) (gapBlock q))
    (hdisj_K : ∀ p q, idxFin q ∉ gapBlock p)
    (S : Finset (Fin k))
    (base : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hbase_meas : Measurable base)
    (hbase_indep : ∀ p ∈ S, ∀ j ∈ gapBlock p, ∀ x y, base (Function.update x j y) = base x) :
    ∫⋯∫⁻_(S.biUnion gapBlock),
        (fun x ↦ base x * ∏ p ∈ S, ∏ j ∈ gapBlock p,
          (Set.Iio (x (idxFin p.castSucc))).indicator 1 (x j))
        ∂(fun _ : Fin (n + 1) ↦ uniformMeasure 0 1) =
      fun x ↦ base x *
        ∏ p ∈ S, (uniformMeasure 0 1 (Set.Iio (x (idxFin p.castSucc)))) ^ (gapBlock p).card := by
  induction S using Finset.induction_on generalizing base with
  | empty => simp
  | @insert p S hp ih =>
    have hdisj_pS : Disjoint (gapBlock p) (S.biUnion gapBlock) := by
      rw [Finset.disjoint_biUnion_right]; intro q hq; exact hdisj_block (fun h ↦ hp (h ▸ hq))
    let base' : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ base x *
      ∏ q ∈ S, (uniformMeasure 0 1 (Set.Iio (x (idxFin q.castSucc)))) ^ (gapBlock q).card
    have hbase'_meas : Measurable base' := hbase_meas.mul
      (Finset.measurable_prod _ fun q _ ↦ by simp_rw [uniformMeasure_zero_one_Iio]; fun_prop)
    have hbase'_indep : ∀ x j, j ∈ gapBlock p → ∀ y, base' (Function.update x j y) = base' x :=
      fun x j hj y ↦ by
        simp only [base', hbase_indep p (Finset.mem_insert_self p S) j hj x y]
        congr 1; refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [Function.update_of_ne (fun h : idxFin q.castSucc = j ↦ hdisj_K p q.castSucc (h ▸ hj))]
    let base_inner : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
      fun x ↦ base x * ∏ j ∈ gapBlock p, (Set.Iio (x (idxFin p.castSucc))).indicator 1 (x j)
    have hbase_inner_meas : Measurable base_inner := hbase_meas.mul
      (Finset.measurable_prod _ fun j _ ↦ measurable_indicator_lt_coord j (idxFin p.castSucc))
    have hbase_inner_indep :
        ∀ q ∈ S, ∀ j ∈ gapBlock q, ∀ x y, base_inner (Function.update x j y) = base_inner x := by
      intro q hqS j hj x y
      have hj_not_p : j ∉ gapBlock p :=
        Finset.disjoint_left.mp (hdisj_block (fun h : q = p ↦ hp (h ▸ hqS))) hj
      simp only [base_inner, hbase_indep q (Finset.mem_insert_of_mem hqS) j hj x y]
      congr 1; refine Finset.prod_congr rfl fun j' hj' ↦ ?_
      rw [Function.update_of_ne (fun h : idxFin p.castSucc = j ↦ hdisj_K q p.castSucc (h ▸ hj)),
        Function.update_of_ne (fun h : j' = j ↦ hj_not_p (h ▸ hj'))]
    have hprod_all_meas : Measurable (fun x : Fin (n + 1) → ℝ ↦
        base x * ∏ q ∈ insert p S, ∏ j ∈ gapBlock q,
          (Set.Iio (x (idxFin q.castSucc))).indicator 1 (x j)) :=
      hbase_meas.mul (Finset.measurable_prod _ fun q _ ↦
        Finset.measurable_prod _ fun j _ ↦ measurable_indicator_lt_coord j (idxFin q.castSucc))
    rw [Finset.biUnion_insert, lmarginal_union _ _ hprod_all_meas hdisj_pS,
      show (fun x : Fin (n + 1) → ℝ ↦ base x * ∏ q ∈ insert p S, ∏ j ∈ gapBlock q,
          (Set.Iio (x (idxFin q.castSucc))).indicator 1 (x j)) =
        (fun x : Fin (n + 1) → ℝ ↦ base_inner x * ∏ q ∈ S, ∏ j ∈ gapBlock q,
          (Set.Iio (x (idxFin q.castSucc))).indicator 1 (x j)) by
        funext x; rw [Finset.prod_insert hp]; simp only [base_inner]; ring,
      ih base_inner hbase_inner_meas hbase_inner_indep,
      show (fun x : Fin (n + 1) → ℝ ↦ base_inner x * ∏ q ∈ S,
          (uniformMeasure 0 1 (Set.Iio (x (idxFin q.castSucc)))) ^ (gapBlock q).card) =
        (fun x : Fin (n + 1) → ℝ ↦ base' x * ∏ j ∈ gapBlock p,
          (Set.Iio (x (idxFin p.castSucc))).indicator 1 (x j)) by
        funext x; simp only [base_inner, base']; ring,
      lmarginal_prod_lt_coord (gapBlock p) (idxFin p.castSucc) (hdisj_K p p.castSucc)
        base' hbase'_meas hbase'_indep]
    funext x; rw [Finset.prod_insert hp]; simp only [base']; ring

private lemma prod_Iic_gapExp_eq {k : ℕ} {idx : Fin (k + 1) → ℕ} (hanti : StrictAnti idx)
    (p : Fin k) :
    ∑ r ∈ Finset.Iic p, ((idx r.castSucc - idx r.succ - 1 : ℕ) + 1 : ℝ) =
      (idx 0 : ℝ) - idx p.succ := by
  have hk : 0 < k := Nat.zero_lt_of_lt p.2
  have hterm : ∀ r : Fin k, ((idx r.castSucc - idx r.succ - 1 : ℕ) + 1 : ℝ) =
      (idx r.castSucc : ℝ) - idx r.succ := fun r ↦ by
    have hlt : idx r.succ < idx r.castSucc := hanti (Fin.castSucc_lt_succ (i := r))
    rw [Nat.cast_sub (Nat.sub_pos_of_lt hlt), Nat.cast_one, sub_add_cancel, Nat.cast_sub hlt.le]
  simp_rw [hterm]
  let seq : ℕ → ℝ := fun i ↦ if hi : i ≤ k then (idx ⟨i, Nat.lt_succ_of_le hi⟩ : ℝ) else 0
  have hIic :
      ∑ r ∈ Finset.Iic p, ((idx r.castSucc : ℝ) - idx r.succ) =
        ∑ i ∈ Finset.range (p.1 + 1), (seq i - seq (i + 1)) := by
    refine Finset.sum_nbij' (fun r ↦ r.1)
      (fun i ↦ ⟨min i (k - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk Nat.zero_lt_one)⟩)
      (fun r hr ↦ by simp only [Finset.mem_Iic, Fin.le_def] at hr; simp [Finset.mem_range]; omega)
      (fun i hi ↦ by
        simp only [Finset.mem_range] at hi; simp only [Finset.mem_Iic, Fin.le_def]; omega)
      (fun r _ ↦ by ext; simp; omega)
      (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp; omega) fun r _ ↦ by
        have h1 : r.1 ≤ k := r.2.le
        have h2 : r.1 + 1 ≤ k := r.2
        simp only [seq, h1, ↓reduceDIte, h2]
        have hc : (⟨r.1, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) = r.castSucc := Fin.ext rfl
        have hs : (⟨r.1 + 1, Nat.lt_succ_of_le h2⟩ : Fin (k + 1)) = r.succ := Fin.ext rfl
        rw [hc, hs]
  rw [hIic, Finset.sum_range_sub' seq (p.1 + 1)]
  have h0 : seq 0 = idx 0 := by simp [seq]
  have hp : seq (p.1 + 1) = idx p.succ := by
    have hle : p.1 + 1 ≤ k := p.2
    simp only [seq, hle, ↓reduceDIte]
    exact congrArg (fun q ↦ (idx q : ℝ)) (Fin.ext rfl)
  rw [h0, hp]

private lemma cellMonomial_diff_eq {k : ℕ} (hk : 1 ≤ k) (gapExp : Fin k → ℕ)
    {u : Fin (k + 1) → ℝ} (hu : u ∈ orderedSimplex k) :
    let km1 : Fin (k + 1) := ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩
    let kPred : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    let e₁ : Fin (k + 1) → ℕ := Fin.snoc gapExp 1
    let e₂ : Fin (k + 1) → ℕ := Fin.snoc (Function.update gapExp kPred (gapExp kPred + 1)) 0
    simplexMonomial k e₁ u - simplexMonomial k e₂ u =
      (u (Fin.last k) - u km1) * ∏ p : Fin k, u p.castSucc ^ gapExp p := by
  intro km1 kPred e₁ e₂
  have he1 : ∏ q : Fin (k + 1), u q ^ e₁ q =
      u (Fin.last k) * ∏ p : Fin k, u p.castSucc ^ gapExp p := by
    rw [Fin.prod_univ_castSucc]; simp [e₁, Fin.snoc_castSucc, Fin.snoc_last]; ring
  have he2 : ∏ q : Fin (k + 1), u q ^ e₂ q =
      u km1 * ∏ p : Fin k, u p.castSucc ^ gapExp p := by
    rw [Fin.prod_univ_castSucc]
    simp only [e₂, Fin.snoc_castSucc, Fin.snoc_last, pow_zero, mul_one]
    have hkm1_eq : kPred.castSucc = km1 := Fin.ext rfl
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kPred)]
    have herase :
        ∏ p ∈ Finset.univ.erase kPred,
            u p.castSucc ^ Function.update gapExp kPred (gapExp kPred + 1) p =
          ∏ p ∈ Finset.univ.erase kPred, u p.castSucc ^ gapExp p :=
      Finset.prod_congr rfl fun p hp ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
    rw [herase, Function.update_self, pow_succ', hkm1_eq,
      ← Finset.mul_prod_erase Finset.univ (fun p : Fin k ↦ u p.castSucc ^ gapExp p)
        (Finset.mem_univ kPred), hkm1_eq]
    ring
  simp only [simplexMonomial, Set.indicator_of_mem hu, he1, he2]; ring

private lemma integral_cellIntegrand_eq {k : ℕ} (hk : 1 ≤ k) {idx : Fin (k + 1) → ℕ}
    (hanti : StrictAnti idx) (gapExp : Fin k → ℕ)
    (hgap : ∀ p : Fin k, gapExp p = idx p.castSucc - idx p.succ - 1) :
    let e₁ : Fin (k + 1) → ℕ := Fin.snoc gapExp 1
    let kPred : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    let e₂ : Fin (k + 1) → ℕ := Fin.snoc (Function.update gapExp kPred (gapExp kPred + 1)) 0
    (∫ u : Fin (k + 1) → ℝ, (simplexMonomial k e₁ u - simplexMonomial k e₂ u)
        ∂Measure.pi (fun _ : Fin (k + 1) ↦ uniformMeasure 0 1)) =
      (∏ p : Fin (k - 1), ((idx 0 : ℝ) - idx ⟨p.1 + 1, by omega⟩)⁻¹) *
        (((idx 0 : ℝ) - idx (Fin.last k)) *
          ((idx 0 : ℝ) - idx (Fin.last k) + 1) *
          ((idx 0 : ℝ) - idx (Fin.last k) + 2))⁻¹ := by
  intro e₁ kPred e₂
  rw [integral_sub (integrable_simplexMonomial k e₁) (integrable_simplexMonomial k e₂),
    integral_simplexMonomial k e₁, integral_simplexMonomial k e₂]
  have hIic_cast : ∀ (e : Fin (k + 1) → ℕ) (p : Fin k),
      ∑ q ∈ Finset.Iic p.castSucc, ((e q : ℝ) + 1) =
        ∑ r ∈ Finset.Iic p, ((e r.castSucc : ℝ) + 1) := fun e p ↦ by
    have hp : p.1 < k := p.2
    refine Finset.sum_nbij' (fun q ↦ ⟨min q.1 (k - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt hk Nat.zero_lt_one)⟩) Fin.castSucc
      (fun q hq ↦ by simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc] at hq ⊢; omega)
      (fun r hr ↦ by simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc] at hr ⊢; exact hr)
      (fun q hq ↦ by
        simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc] at hq; ext; simp; omega)
      (fun r hr ↦ by simp only [Finset.mem_Iic, Fin.le_def] at hr; ext; simp; omega)
      fun q hq ↦ by
        simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc] at hq
        rw [← show q = (⟨min q.1 (k - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
            (Nat.sub_lt hk Nat.zero_lt_one)⟩ : Fin k).castSucc by ext; simp; omega]
  have he1_sum_cast : ∀ p : Fin k,
      ∑ q ∈ Finset.Iic p.castSucc, ((e₁ q : ℝ) + 1) = (idx 0 : ℝ) - idx p.succ := fun p ↦ by
    rw [hIic_cast]; simp_rw [e₁, Fin.snoc_castSucc, hgap]; exact prod_Iic_gapExp_eq hanti p
  have he2_sum_cast : ∀ p : Fin k,
      ∑ q ∈ Finset.Iic p.castSucc, ((e₂ q : ℝ) + 1) =
        (idx 0 : ℝ) - idx p.succ + (if p = kPred then 1 else 0) := by
    intro p; rw [hIic_cast]
    have hterm : ∀ r : Fin k,
        ((e₂ r.castSucc : ℝ) + 1) = ((gapExp r : ℝ) + 1) + (if r = kPred then 1 else 0) := by
      intro r; simp only [e₂, Fin.snoc_castSucc]; by_cases hr : r = kPred <;> simp [hr]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib]
    simp_rw [hgap]
    rw [prod_Iic_gapExp_eq hanti p]; congr 1
    rw [Finset.sum_ite_eq' (Finset.Iic p) kPred (fun _ ↦ (1 : ℝ))]
    by_cases hp : p = kPred
    · subst hp; simp
    · have hp2 : p.1 < k := p.2
      have hne : p.1 ≠ k - 1 := fun h ↦ hp (Fin.ext h)
      simp only [hp, ↓reduceIte]
      simp [show kPred ∉ Finset.Iic p by simp [Fin.le_def, kPred]; omega]
  have hpart_univ : ∀ e : Fin (k + 1) → ℕ,
      ∑ q ∈ Finset.Iic (Fin.last k), ((e q : ℝ) + 1) =
        (∑ q ∈ Finset.Iic kPred.castSucc, ((e q : ℝ) + 1)) + ((e (Fin.last k) : ℝ) + 1) := by
    intro e
    rw [show Finset.Iic (Fin.last k) = Finset.univ from
        Finset.eq_univ_iff_forall.mpr fun q ↦ Finset.mem_Iic.mpr (Fin.le_last q),
      Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_nbij' Fin.castSucc
      (fun q ↦ ⟨min q.1 (k - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt hk Nat.zero_lt_one)⟩)
      (fun p _ ↦ by simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, kPred]; omega)
      (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ by ext; simp; omega)
      (fun q hq ↦ by
        simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, kPred] at hq; ext; simp; omega)
      (fun _ _ ↦ rfl)
  have hsucc : kPred.succ = Fin.last k := by ext; simp [kPred]; omega
  have he1_sum_last :
      ∑ q ∈ Finset.Iic (Fin.last k), ((e₁ q : ℝ) + 1) = (idx 0 : ℝ) - idx (Fin.last k) + 2 := by
    rw [hpart_univ, he1_sum_cast kPred, hsucc]; simp [e₁, Fin.snoc_last]; norm_num
  have he2_sum_last :
      ∑ q ∈ Finset.Iic (Fin.last k), ((e₂ q : ℝ) + 1) = (idx 0 : ℝ) - idx (Fin.last k) + 2 := by
    have hlast : e₂ (Fin.last k) = 0 := by dsimp only [e₂]; exact Fin.snoc_last _ _
    rw [hpart_univ, he2_sum_cast kPred, hsucc, hlast]; simp; ring
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp_rw [he1_sum_cast, he2_sum_cast]
  rw [he1_sum_last, he2_sum_last]
  have kEq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hprod1 :
      ∏ p : Fin k, ((idx 0 : ℝ) - idx p.succ)⁻¹ =
        (∏ p : Fin (k - 1), ((idx 0 : ℝ) - idx ⟨p.1 + 1, by omega⟩)⁻¹) *
          ((idx 0 : ℝ) - idx (Fin.last k))⁻¹ := by
    rw [← (finCongr kEq).prod_comp (fun p : Fin k ↦ ((idx 0 : ℝ) - idx p.succ)⁻¹),
      Fin.prod_univ_castSucc, show (finCongr kEq (Fin.last (k - 1))).succ = Fin.last k from
        Fin.ext (by simp [kEq])]
    congr 1
  have hprod2 :
      ∏ p : Fin k, ((idx 0 : ℝ) - idx p.succ + (if p = kPred then 1 else 0))⁻¹ =
        (∏ p : Fin (k - 1), ((idx 0 : ℝ) - idx ⟨p.1 + 1, by omega⟩)⁻¹) *
          ((idx 0 : ℝ) - idx (Fin.last k) + 1)⁻¹ := by
    rw [← (finCongr kEq).prod_comp (fun p : Fin k ↦
        ((idx 0 : ℝ) - idx p.succ + (if p = kPred then 1 else 0))⁻¹), Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hne : finCongr kEq p.castSucc ≠ kPred := Fin.ne_of_lt (by simp [Fin.lt_def, kPred])
      simp only [hne, ↓reduceIte, add_zero]; congr 3
    · have heq : finCongr kEq (Fin.last (k - 1)) = kPred := Fin.ext (by simp [kPred])
      simp only [heq, ↓reduceIte, hsucc]
  rw [hprod1, hprod2]
  have hd : 0 < (idx 0 : ℝ) - idx (Fin.last k) :=
    sub_pos.mpr (Nat.cast_lt.mpr (hanti (Fin.mk_lt_mk.mpr hk)))
  have hd0 : (idx 0 : ℝ) - idx (Fin.last k) ≠ 0 := hd.ne'
  have hd1 : (idx 0 : ℝ) - idx (Fin.last k) + 1 ≠ 0 := by linarith
  have hd2 : (idx 0 : ℝ) - idx (Fin.last k) + 2 ≠ 0 := by linarith
  set P := ∏ p : Fin (k - 1), ((idx 0 : ℝ) - idx ⟨p.1 + 1, by omega⟩)⁻¹
  rw [mul_assoc P, mul_assoc P, ← mul_sub]; congr 1; field_simp; ring

private lemma lmarginal_const_of_mem_compl {m : ℕ} {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (U : Finset (Fin m)) (f : (Fin m → ℝ) → ℝ≥0∞)
    (hf : ∀ x y : Fin m → ℝ, (∀ j, j ∉ U → y j = x j) → f y = f x) :
    ∫⋯∫⁻_U, f ∂(fun _ ↦ μ₀) = f := by
  funext x; simp_rw [lmarginal]
  have hconst : ∀ y : U → ℝ, f (Function.updateFinset x U y) = f x :=
    fun y ↦ hf x (Function.updateFinset x U y) fun j hj ↦ by simp [Function.updateFinset_def, hj]
  simp_rw [hconst, lintegral_const, measure_univ, mul_one]

private lemma lmarginal_singleton_last_mul {m : ℕ} {μ₀ : Measure ℝ}
    (i : Fin m) (base gapProd : (Fin m → ℝ) → ℝ≥0∞)
    (S : (Fin m → ℝ) → Set ℝ) (hS_meas : ∀ x, MeasurableSet (S x))
    (hbase : ∀ x y, base (Function.update x i y) = base x)
    (hgap : ∀ x y, gapProd (Function.update x i y) = gapProd x)
    (hS : ∀ x y, S (Function.update x i y) = S x) :
    ∫⋯∫⁻_{i}, (fun x ↦ base x * (S x).indicator 1 (x i) * gapProd x)
        ∂(fun _ : Fin m ↦ μ₀) =
      fun x ↦ (base x * μ₀ (S x)) * gapProd x := by
  rw [lmarginal_singleton]; funext x
  have hupd : ∀ y : ℝ, base (Function.update x i y) *
      (S (Function.update x i y)).indicator 1 (Function.update x i y i) *
      gapProd (Function.update x i y) = (base x * gapProd x) * (S x).indicator 1 y :=
    fun y ↦ by rw [hbase, hS, hgap, Function.update_self]; ring
  simp_rw [hupd]
  rw [lintegral_const_mul (base x * gapProd x) (f := fun y ↦ (S x).indicator 1 y)
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hS_meas x)),
    lintegral_indicator_one (hS_meas x)]; ring

private def cellEventSet {n k : ℕ} (hk : 1 ≤ k) {idx : Fin (k + 1) → ℕ}
    (hanti : StrictAnti idx) (hlt : idx 0 < n) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ p : Fin k, x ⟨idx p.castSucc,
        Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩ <
      x ⟨idx p.succ, Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩) ∧
    (∀ p : Fin k, ∀ j : Fin (n + 1), idx p.succ < j.1 → j.1 < idx p.castSucc →
      x j < x ⟨idx p.castSucc,
        Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩) ∧
    x ⟨idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩,
        Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩ < x (Fin.last n) ∧
    x (Fin.last n) < x ⟨idx (Fin.last k),
      Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩}

private def cellBaseSet {n k : ℕ} (idxFin : Fin (k + 1) → Fin (n + 1)) :
    Set (Fin (n + 1) → ℝ) :=
  {x | (∀ p : Fin k, x (idxFin p.castSucc) < x (idxFin p.succ)) ∧
    (∀ p : Fin (k + 1), x (idxFin p) ∈ Set.Ioc 0 1)}

private lemma cellIntegrand_comp_eq {n k : ℕ} (hk : 1 ≤ k) (idxFin : Fin (k + 1) → Fin (n + 1))
    (gapExp : Fin k → ℕ) (gapBlock : Fin k → Finset (Fin (n + 1)))
    (hcard_gapBlock : ∀ p, (gapBlock p).card = gapExp p) :
    let km1 : Fin (k + 1) := ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩
    let kPred : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    let e₁ : Fin (k + 1) → ℕ := Fin.snoc gapExp 1
    let e₂ : Fin (k + 1) → ℕ := Fin.snoc (Function.update gapExp kPred (gapExp kPred + 1)) 0
    (fun x : Fin (n + 1) → ℝ ↦
        ((cellBaseSet idxFin).indicator 1 x *
          uniformMeasure 0 1 (Set.Ioo (x (idxFin km1)) (x (idxFin (Fin.last k))))) *
        ∏ p : Fin k, (uniformMeasure 0 1 (Set.Iio (x (idxFin p.castSucc)))) ^ (gapBlock p).card) =
      (fun u : Fin (k + 1) → ℝ ↦
        ENNReal.ofReal (simplexMonomial k e₁ u - simplexMonomial k e₂ u)) ∘ (· ∘' idxFin) := by
  intro km1 kPred e₁ e₂
  funext x; let u : Fin (k + 1) → ℝ := x ∘' idxFin
  change ((cellBaseSet idxFin).indicator 1 x *
      uniformMeasure 0 1 (Set.Ioo (u km1) (u (Fin.last k)))) *
      ∏ p : Fin k, (uniformMeasure 0 1 (Set.Iio (u p.castSucc))) ^ (gapBlock p).card =
    ENNReal.ofReal (simplexMonomial k e₁ u - simplexMonomial k e₂ u)
  simp_rw [hcard_gapBlock]
  by_cases hu : u ∈ orderedSimplex k
  · have hu_ioc : ∀ p : Fin (k + 1), u p ∈ Set.Ioc 0 1 := mem_Ioc_of_mem_orderedSimplex hu
    have hkm1_lt : u km1 < u (Fin.last k) :=
      Fin.strictMono_iff_lt_succ.mpr hu.2.1 (by simp [km1, Fin.lt_def]; omega)
    rw [Set.indicator_of_mem (⟨hu.2.1, hu_ioc⟩ : x ∈ cellBaseSet idxFin), Pi.one_apply, one_mul,
      uniformMeasure_zero_one_Ioo, min_eq_left (hu_ioc (Fin.last k)).2,
      max_eq_left (hu_ioc km1).1.le]
    simp_rw [show ∀ p : Fin k, (uniformMeasure 0 1 (Set.Iio (u p.castSucc))) ^ gapExp p =
        ENNReal.ofReal (u p.castSucc ^ gapExp p) from fun p ↦ by
      rw [uniformMeasure_zero_one_Iio, min_eq_left (hu_ioc p.castSucc).2,
        ← ENNReal.ofReal_pow (hu_ioc p.castSucc).1.le]]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ ↦ pow_nonneg (hu_ioc p.castSucc).1.le _),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hkm1_lt.le), ← cellMonomial_diff_eq hk gapExp hu]
  · have hnot : x ∉ cellBaseSet idxFin := fun hx ↦ hu ⟨(hx.2 0).1, hx.1, (hx.2 (Fin.last k)).2⟩
    simp only [Set.indicator_of_notMem hnot, zero_mul, simplexMonomial,
      Set.indicator_of_notMem hu, sub_self, ENNReal.ofReal_zero]

private lemma cellBase_update_notMem {n k : ℕ} (idxFin : Fin (k + 1) → Fin (n + 1))
    {x : Fin (n + 1) → ℝ} {j : Fin (n + 1)} (hj : j ∉ Finset.univ.image idxFin) (y : ℝ) :
    (cellBaseSet idxFin).indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) (Function.update x j y) =
      (cellBaseSet idxFin).indicator 1 x := by
  have hj_ne : ∀ p, idxFin p ≠ j := fun p h ↦ hj (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, h⟩)
  have heq : (Function.update x j y ∈ cellBaseSet idxFin) ↔ (x ∈ cellBaseSet idxFin) := by
    simp [cellBaseSet, Function.update_of_ne (hj_ne _)]
  by_cases hx : x ∈ cellBaseSet idxFin <;> simp [hx, heq]

private lemma cellBase_congr_eq {n k : ℕ} (idxFin : Fin (k + 1) → Fin (n + 1))
    {x y : Fin (n + 1) → ℝ} (hK : ∀ p, y (idxFin p) = x (idxFin p)) :
    (cellBaseSet idxFin).indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) y =
      (cellBaseSet idxFin).indicator 1 x := by
  have heq : (y ∈ cellBaseSet idxFin) ↔ (x ∈ cellBaseSet idxFin) := by simp [cellBaseSet, hK]
  by_cases hx : x ∈ cellBaseSet idxFin <;> simp [hx, heq]

private lemma cellEvent_indicator_eq {n k : ℕ} (hk : 1 ≤ k) {idx : Fin (k + 1) → ℕ}
    (hanti : StrictAnti idx) (hlt : idx 0 < n) :
    let idxFin : Fin (k + 1) → Fin (n + 1) := fun p ↦
      ⟨idx p, Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le p)).trans_lt hlt)⟩
    let km1 : Fin (k + 1) := ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩
    let gapBlock : Fin k → Finset (Fin (n + 1)) :=
      fun p ↦ Finset.Ioo (idxFin p.succ) (idxFin p.castSucc)
    let E' : Set (Fin (n + 1) → ℝ) :=
      cellEventSet hk hanti hlt ∩ {x | ∀ p : Fin (k + 1), x (idxFin p) ∈ Set.Ioc 0 1}
    E'.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) = fun x ↦
      (cellBaseSet idxFin).indicator 1 x *
        (Set.Ioo (x (idxFin km1)) (x (idxFin (Fin.last k)))).indicator 1 (x (Fin.last n)) *
        ∏ p : Fin k, ∏ j ∈ gapBlock p, (Set.Iio (x (idxFin p.castSucc))).indicator 1 (x j) := by
  intro idxFin km1 gapBlock E'
  have hmem_gap : ∀ p j, j ∈ gapBlock p ↔ idx p.succ < j.1 ∧ j.1 < idx p.castSucc :=
    fun p j ↦ by simp [gapBlock, Finset.mem_Ioo, Fin.lt_def, idxFin]
  funext x
  let gp : ℝ≥0∞ :=
    ∏ p : Fin k, ∏ j ∈ gapBlock p, (Set.Iio (x (idxFin p.castSucc))).indicator 1 (x j)
  change E'.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) x =
    (cellBaseSet idxFin).indicator 1 x *
      (Set.Ioo (x (idxFin km1)) (x (idxFin (Fin.last k)))).indicator 1 (x (Fin.last n)) * gp
  by_cases h1 : x ∈ cellBaseSet idxFin
  · by_cases h2 : x (idxFin km1) < x (Fin.last n) ∧ x (Fin.last n) < x (idxFin (Fin.last k))
    · by_cases h3 : ∀ p : Fin k, ∀ j ∈ gapBlock p, x j < x (idxFin p.castSucc)
      · have hxE' : x ∈ E' :=
          ⟨⟨h1.1, fun p j hlo hhi ↦ h3 p j ((hmem_gap p j).mpr ⟨hlo, hhi⟩), h2⟩, h1.2⟩
        have hgp : gp = 1 := Finset.prod_eq_one fun p _ ↦ Finset.prod_eq_one fun j hj ↦
          Set.indicator_of_mem (h3 p j hj) _
        simp only [Set.indicator_of_mem hxE', Set.indicator_of_mem h1,
          Set.indicator_of_mem (Set.mem_Ioo.mpr h2), hgp, Pi.one_apply, mul_one]
      · have hxE' : x ∉ E' := fun ⟨⟨_, hgap, _⟩, _⟩ ↦ h3 fun p j hj ↦ hgap p j
            ((hmem_gap p j).mp hj).1 ((hmem_gap p j).mp hj).2
        push Not at h3; rcases h3 with ⟨p, j, hj, hnot⟩
        have hgp : gp = 0 := Finset.prod_eq_zero (Finset.mem_univ p) (Finset.prod_eq_zero hj
          (Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt_of_ge hnot)) _))
        rw [Set.indicator_of_notMem hxE', hgp, mul_zero]
    · simp [Set.indicator_of_notMem (fun hx : x ∈ E' ↦ h2 hx.1.2.2),
        Set.indicator_of_notMem (Set.mem_Ioo.not.mpr h2)]
  · simp [Set.indicator_of_notMem (fun hx : x ∈ E' ↦ h1 ⟨hx.1.1, hx.2⟩),
      Set.indicator_of_notMem h1]

private lemma lintegral_cellEvent_eq {n k : ℕ} (hk : 1 ≤ k) {idx : Fin (k + 1) → ℕ}
    (hanti : StrictAnti idx) (hlt : idx 0 < n) :
    let idxFin : Fin (k + 1) → Fin (n + 1) := fun p ↦
      ⟨idx p, Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le p)).trans_lt hlt)⟩
    let E' : Set (Fin (n + 1) → ℝ) :=
      cellEventSet hk hanti hlt ∩ {x | ∀ p : Fin (k + 1), x (idxFin p) ∈ Set.Ioc 0 1}
    let gapExp : Fin k → ℕ := fun p ↦ idx p.castSucc - idx p.succ - 1
    let kPred : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    let e₁ : Fin (k + 1) → ℕ := Fin.snoc gapExp 1
    let e₂ : Fin (k + 1) → ℕ := Fin.snoc (Function.update gapExp kPred (gapExp kPred + 1)) 0
    ∫⁻ x, E'.indicator 1 x ∂Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1) =
      ∫⁻ u : Fin (k + 1) → ℝ, ENNReal.ofReal (simplexMonomial k e₁ u - simplexMonomial k e₂ u)
        ∂Measure.pi (fun _ : Fin (k + 1) ↦ uniformMeasure 0 1) := by
  intro idxFin E' gapExp kPred e₁ e₂
  let μ₀ := uniformMeasure 0 1
  let μ : Fin (n + 1) → Measure ℝ := fun _ ↦ μ₀
  let km1 : Fin (k + 1) := ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩
  have hidxInj : Function.Injective idxFin := fun p q h ↦ hanti.injective (Fin.mk.inj h)
  let K : Finset (Fin (n + 1)) := Finset.univ.image idxFin
  let L : Finset (Fin (n + 1)) := {Fin.last n}
  let gapBlock : Fin k → Finset (Fin (n + 1)) :=
    fun p ↦ Finset.Ioo (idxFin p.succ) (idxFin p.castSucc)
  let G : Finset (Fin (n + 1)) := Finset.univ.biUnion gapBlock
  let U : Finset (Fin (n + 1)) := Finset.univ \ (K ∪ (G ∪ L))
  have hmem_gapBlock : ∀ p j, j ∈ gapBlock p ↔ idx p.succ < j.1 ∧ j.1 < idx p.castSucc :=
    fun p j ↦ by simp [gapBlock, Finset.mem_Ioo, Fin.lt_def, idxFin]
  have hdisj_block : Pairwise fun p q ↦ Disjoint (gapBlock p) (gapBlock q) := fun p q hpq ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro j hjp hjq; rw [hmem_gapBlock] at hjp hjq
    rcases lt_or_gt_of_ne hpq with h | h <;>
      [have := hanti.antitone (Fin.succ_le_castSucc_iff.mpr h);
       have := hanti.antitone (Fin.succ_le_castSucc_iff.mpr h)] <;> omega
  have hdisj_K : ∀ p q, idxFin q ∉ gapBlock p := fun p q hq ↦ by
    rw [hmem_gapBlock] at hq
    have h1 := hanti.lt_iff_gt.mp hq.2; have h2 := hanti.lt_iff_gt.mp hq.1
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  have hKL : Disjoint K L := Finset.disjoint_singleton_right.mpr fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨p, _, hp⟩
    have hlt_n := (hanti.antitone (Fin.zero_le p)).trans_lt hlt
    have hval := congrArg Fin.val hp; simp only [idxFin, Fin.val_last] at hval; omega
  have hGL : Disjoint G L := Finset.disjoint_singleton_right.mpr fun hm ↦ by
    rcases Finset.mem_biUnion.mp hm with ⟨p, -, hp⟩; rw [hmem_gapBlock] at hp
    have hlt_n := (hanti.antitone (Fin.zero_le p.castSucc)).trans_lt hlt
    simp only [Fin.val_last] at hp; omega
  have hKG : Disjoint K G := Finset.disjoint_left.mpr fun j hjK hjG ↦ by
    rcases Finset.mem_image.mp hjK with ⟨q, -, rfl⟩
    rcases Finset.mem_biUnion.mp hjG with ⟨p, -, hp⟩; exact hdisj_K p q hp
  have hU_disj : Disjoint (K ∪ (G ∪ L)) U := disjoint_sdiff_self_right
  have hU_union : K ∪ (G ∪ (L ∪ U)) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, U, Finset.mem_sdiff]; tauto
  let base : (Fin (n + 1) → ℝ) → ℝ≥0∞ := (cellBaseSet idxFin).indicator 1
  let lastInd : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦
    (Set.Ioo (x (idxFin km1)) (x (idxFin (Fin.last k)))).indicator 1 (x (Fin.last n))
  let gapProd : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦
    ∏ p : Fin k, ∏ j ∈ gapBlock p, (Set.Iio (x (idxFin p.castSucc))).indicator 1 (x j)
  have hbase_meas : Measurable base := by
    refine measurable_const.indicator ?_; simp only [cellBaseSet, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun p : Fin k ↦ measurableSet_coord_lt (idxFin p.castSucc)
        (idxFin p.succ)).inter
      (MeasurableSet.iInter fun p : Fin (k + 1) ↦ measurableSet_coord_Ioc (idxFin p))
  have hlast_meas : Measurable lastInd := by
    have heq : lastInd = ({x : Fin (n + 1) → ℝ | x (idxFin km1) < x (Fin.last n) ∧
        x (Fin.last n) < x (idxFin (Fin.last k))}).indicator 1 := by
      funext x; dsimp only [lastInd]
      by_cases hx : x (idxFin km1) < x (Fin.last n) ∧ x (Fin.last n) < x (idxFin (Fin.last k)) <;>
        simp [hx]
    rw [heq]; exact measurable_const.indicator ((measurableSet_coord_lt _ _).inter
      (measurableSet_coord_lt _ _))
  have hmeas_full : Measurable (fun x : Fin (n + 1) → ℝ ↦ base x * lastInd x * gapProd x) :=
    (hbase_meas.mul hlast_meas).mul (Finset.measurable_prod _ fun p _ ↦
      Finset.measurable_prod _ fun j _ ↦ measurable_indicator_lt_coord j (idxFin p.castSucc))
  have hstepU : ∫⋯∫⁻_U, (fun x ↦ base x * lastInd x * gapProd x) ∂μ =
      fun x ↦ base x * lastInd x * gapProd x :=
    lmarginal_const_of_mem_compl U _ fun x y hxy ↦ by
      have hK : ∀ p, y (idxFin p) = x (idxFin p) := fun p ↦ hxy _ (Finset.disjoint_left.mp hU_disj
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      have hL : y (Fin.last n) = x (Fin.last n) := hxy _ (Finset.disjoint_left.mp hU_disj
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
      have hG : ∀ p, ∀ j ∈ gapBlock p, y j = x j := fun p j hj ↦ hxy _ (Finset.disjoint_left.mp
        hU_disj (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hj⟩))))
      dsimp only [base]
      rw [cellBase_congr_eq idxFin hK, show lastInd y = lastInd x by simp [lastInd, hK, hL],
        show gapProd y = gapProd x from Finset.prod_congr rfl fun p _ ↦
          Finset.prod_congr rfl fun j hj ↦ by rw [hK, hG p j hj]]
  have hL_not_K : Fin.last n ∉ K := Finset.disjoint_right.mp hKL (Finset.mem_singleton_self _)
  have hL_not_G : Fin.last n ∉ G := Finset.disjoint_right.mp hGL (Finset.mem_singleton_self _)
  have hstepL : ∫⋯∫⁻_L, (fun x ↦ base x * lastInd x * gapProd x) ∂μ =
      fun x ↦ (base x * μ₀ (Set.Ioo (x (idxFin km1)) (x (idxFin (Fin.last k))))) * gapProd x :=
    lmarginal_singleton_last_mul (Fin.last n) base gapProd
      (fun x ↦ Set.Ioo (x (idxFin km1)) (x (idxFin (Fin.last k)))) (fun _ ↦ measurableSet_Ioo)
      (fun x y ↦ cellBase_update_notMem idxFin hL_not_K y)
      (fun x y ↦ Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (fun h : idxFin p.castSucc = Fin.last n ↦
            hL_not_K (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))),
          Function.update_of_ne (fun h : j = Fin.last n ↦
            hL_not_G (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h ▸ hj⟩))])
      fun x y ↦ by
        rw [Function.update_of_ne (fun h : idxFin km1 = Fin.last n ↦
            hL_not_K (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))),
          Function.update_of_ne (fun h : idxFin (Fin.last k) = Fin.last n ↦
            hL_not_K (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
  let base₂ : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun x ↦ base x * μ₀ (Set.Ioo (x (idxFin km1)) (x (idxFin (Fin.last k))))
  have hbase₂_meas : Measurable base₂ := by
    refine hbase_meas.mul ?_; simp_rw [μ₀, uniformMeasure_zero_one_Ioo]; fun_prop
  have hbase₂_indep : ∀ p ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ gapBlock p, ∀ x y,
      base₂ (Function.update x j y) = base₂ x := fun p _ j hj x y ↦ by
    have hj_not_K : j ∉ K :=
      Finset.disjoint_right.mp hKG (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hj⟩)
    dsimp only [base₂, base]
    rw [cellBase_update_notMem idxFin hj_not_K y,
      Function.update_of_ne (fun h : idxFin km1 = j ↦ hdisj_K p km1 (h ▸ hj)),
      Function.update_of_ne (fun h : idxFin (Fin.last k) = j ↦ hdisj_K p (Fin.last k) (h ▸ hj))]
  have hf_red_meas : Measurable (fun u : Fin (k + 1) → ℝ ↦
      ENNReal.ofReal (simplexMonomial k e₁ u - simplexMonomial k e₂ u)) :=
    ENNReal.measurable_ofReal.comp ((measurable_simplexMonomial k e₁).sub
      (measurable_simplexMonomial k e₂))
  have hK_GLU : Disjoint K (G ∪ (L ∪ U)) := Finset.disjoint_union_right.mpr
    ⟨hKG, Finset.disjoint_union_right.mpr ⟨hKL, Finset.disjoint_left.mpr fun j hjK hjU ↦
      Finset.disjoint_left.mp hU_disj (Finset.mem_union_left _ hjK) hjU⟩⟩
  have hG_LU : Disjoint G (L ∪ U) := Finset.disjoint_union_right.mpr
    ⟨hGL, Finset.disjoint_left.mpr fun j hjG hjU ↦ Finset.disjoint_left.mp hU_disj
      (Finset.mem_union_right _ (Finset.mem_union_left _ hjG)) hjU⟩
  have hL_U : Disjoint L U := Finset.disjoint_left.mpr fun j hjL hjU ↦
    Finset.disjoint_left.mp hU_disj (Finset.mem_union_right _ (Finset.mem_union_right _ hjL)) hjU
  rw [lintegral_eq_lmarginal_univ (fun _ ↦ 0), cellEvent_indicator_eq hk hanti hlt, ← hU_union,
    lmarginal_union _ _ hmeas_full hK_GLU, lmarginal_union _ _ hmeas_full hG_LU,
    lmarginal_union _ _ hmeas_full hL_U, hstepU, hstepL]
  change (∫⋯∫⁻_K, (∫⋯∫⁻_G, (fun x ↦ base₂ x * gapProd x) ∂μ) ∂μ) (fun _ ↦ 0) = _
  rw [lmarginal_biUnion_gapBlock idxFin gapBlock hdisj_block hdisj_K Finset.univ base₂
      hbase₂_meas hbase₂_indep,
    cellIntegrand_comp_eq hk idxFin gapExp gapBlock
      (fun p ↦ by simp [gapBlock, Fin.card_Ioo, idxFin, gapExp])]
  have hlm_img := lmarginal_image (μ := μ) hidxInj Finset.univ hf_red_meas (fun _ ↦ 0)
  rw [show (Finset.univ.image idxFin : Finset (Fin (n + 1))) = K from rfl] at hlm_img
  rw [hlm_img, lmarginal_univ]

/-- Exact probability of the `Uniform(0, 1)` record-breaking cell event for `k ≥ 1`. -/
theorem measureReal_uniform_cellEvent {n k : ℕ} (hk : 1 ≤ k) {idx : Fin (k + 1) → ℕ}
    (hanti : StrictAnti idx) (hlt : idx 0 < n) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)).real
        {x : Fin (n + 1) → ℝ |
          (∀ p : Fin k,
            x ⟨idx p.castSucc,
                Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩ <
              x ⟨idx p.succ,
                Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩) ∧
          (∀ p : Fin k, ∀ j : Fin (n + 1), idx p.succ < j.1 → j.1 < idx p.castSucc →
            x j < x ⟨idx p.castSucc,
              Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩) ∧
          x ⟨idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩,
              Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩ <
            x (Fin.last n) ∧
          x (Fin.last n) <
            x ⟨idx (Fin.last k),
              Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩} =
      (∏ p : Fin (k - 1), ((idx 0 : ℝ) - idx ⟨p.1 + 1, by omega⟩)⁻¹) *
        (((idx 0 : ℝ) - idx (Fin.last k)) *
          ((idx 0 : ℝ) - idx (Fin.last k) + 1) *
          ((idx 0 : ℝ) - idx (Fin.last k) + 2))⁻¹ := by
  let μ₀ := uniformMeasure 0 1
  let ρ : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ ↦ μ₀)
  let idxFin : Fin (k + 1) → Fin (n + 1) := fun p ↦
    ⟨idx p, Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le p)).trans_lt hlt)⟩
  let km1 : Fin (k + 1) := ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩
  let E' : Set (Fin (n + 1) → ℝ) :=
    cellEventSet hk hanti hlt ∩ {x | ∀ p : Fin (k + 1), x (idxFin p) ∈ Set.Ioc 0 1}
  have hE_ae : cellEventSet hk hanti hlt =ᵐ[ρ] E' := by
    have hae : ∀ᵐ x ∂ρ, ∀ p : Fin (k + 1), x (idxFin p) ∈ Set.Ioc 0 1 := Filter.eventually_all.mpr
      fun p ↦ (measurePreserving_eval (fun _ ↦ μ₀) (idxFin p)).quasiMeasurePreserving.ae
        ae_mem_Ioc_uniformMeasure
    filter_upwards [hae] with x hx; exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  have hE'_meas : MeasurableSet E' := by
    simp only [E', cellEventSet, Set.ofPred_and, Set.ofPred_forall]
    exact ((MeasurableSet.iInter fun p : Fin k ↦ measurableSet_coord_lt (idxFin p.castSucc)
        (idxFin p.succ)).inter
      ((MeasurableSet.iInter fun p : Fin k ↦ MeasurableSet.iInter fun j : Fin (n + 1) ↦
        MeasurableSet.iInter fun _ : idx p.succ < j.1 ↦ MeasurableSet.iInter fun _ :
          j.1 < idx p.castSucc ↦ measurableSet_coord_lt j (idxFin p.castSucc)).inter
      ((measurableSet_coord_lt (idxFin km1) (Fin.last n)).inter
        (measurableSet_coord_lt (Fin.last n) (idxFin (Fin.last k)))))).inter
      (MeasurableSet.iInter fun p : Fin (k + 1) ↦ measurableSet_coord_Ioc (idxFin p))
  let gapExp : Fin k → ℕ := fun p ↦ idx p.castSucc - idx p.succ - 1
  let kPred : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let e₁ : Fin (k + 1) → ℕ := Fin.snoc gapExp 1
  let e₂ : Fin (k + 1) → ℕ := Fin.snoc (Function.update gapExp kPred (gapExp kPred + 1)) 0
  have hdiff_nn : ∀ u : Fin (k + 1) → ℝ,
      0 ≤ simplexMonomial k e₁ u - simplexMonomial k e₂ u := fun u ↦ by
    by_cases hu : u ∈ orderedSimplex k
    · rw [cellMonomial_diff_eq hk gapExp hu]
      exact mul_nonneg (sub_nonneg.mpr (Fin.strictMono_iff_lt_succ.mpr hu.2.1
          (by simp [Fin.lt_def]; omega)).le)
        (Finset.prod_nonneg fun p _ ↦
          pow_nonneg (mem_Ioc_of_mem_orderedSimplex hu p.castSucc).1.le _)
    · simp [simplexMonomial, Set.indicator_of_notMem hu]
  let ν : Measure (Fin (k + 1) → ℝ) := Measure.pi (fun _ ↦ μ₀)
  have hofReal : ∫⁻ u : Fin (k + 1) → ℝ,
      ENNReal.ofReal (simplexMonomial k e₁ u - simplexMonomial k e₂ u) ∂ν =
      ENNReal.ofReal (∫ u, (simplexMonomial k e₁ u - simplexMonomial k e₂ u) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal ((integrable_simplexMonomial k e₁).sub
      (integrable_simplexMonomial k e₂)) (ae_of_all _ hdiff_nn)).symm
  change ρ.real (cellEventSet hk hanti hlt) = _
  rw [measureReal_def, measure_congr hE_ae, ← lintegral_indicator_one hE'_meas,
    lintegral_cellEvent_eq hk hanti hlt, hofReal, ENNReal.toReal_ofReal (integral_nonneg hdiff_nn)]
  exact integral_cellIntegrand_eq hk hanti gapExp fun _ ↦ rfl

/-- Explicit `k = 1` specialization of `measureReal_uniform_cellEvent`. -/
theorem measureReal_uniform_cellEvent_one {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n - 2) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)).real
        {x : Fin (n + 1) → ℝ |
          (∀ j : Fin (n + 1), i < j.1 → j.1 < n - 1 → x j < x ⟨n - 1, by omega⟩) ∧
          x ⟨n - 1, by omega⟩ < x (Fin.last n) ∧
          x (Fin.last n) < x ⟨i, by omega⟩} =
      (((n - 1 - i : ℕ) : ℝ) * (n - i) * (n - i + 1))⁻¹ := by
  let idx : Fin 2 → ℕ := ![n - 1, i]
  have hanti : StrictAnti idx := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [idx] at hab ⊢; omega
  have hlt : idx 0 < n := by simp [idx]; omega
  have hcell := measureReal_uniform_cellEvent (n := n) (k := 1) le_rfl hanti hlt
  have hset :
      {x : Fin (n + 1) → ℝ |
          (∀ j : Fin (n + 1), i < j.1 → j.1 < n - 1 → x j < x ⟨n - 1, by omega⟩) ∧
          x ⟨n - 1, by omega⟩ < x (Fin.last n) ∧
          x (Fin.last n) < x ⟨i, by omega⟩} = cellEventSet le_rfl hanti hlt := by
    ext x
    simp only [Set.mem_ofPred_eq, cellEventSet, Fin.forall_fin_one, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    rw [show (⟨idx 0, Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le 0)).trans_lt hlt)⟩ :
          Fin (n + 1)) = ⟨n - 1, by omega⟩ by ext; simp [idx],
      show (⟨idx 1, Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le 1)).trans_lt hlt)⟩ :
          Fin (n + 1)) = ⟨i, by omega⟩ by ext; simp [idx],
      show (⟨idx ⟨1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt (le_rfl : 1 ≤ 1) Nat.zero_lt_one)⟩,
          Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le _)).trans_lt hlt)⟩ : Fin (n + 1)) =
          ⟨n - 1, by omega⟩ by ext; simp [idx],
      show (⟨idx (Fin.last 1),
          Nat.lt_succ_of_lt ((hanti.antitone (Fin.zero_le (Fin.last 1))).trans_lt hlt)⟩ :
          Fin (n + 1)) = ⟨i, by omega⟩ by ext; simp [idx]]
    simp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨hg, h1, h2⟩ ↦ ⟨h1.trans h2, hg, h1, h2⟩, fun ⟨_, hg, h1, h2⟩ ↦ ⟨hg, h1, h2⟩⟩
  rw [hset]; change (Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)).real
    (cellEventSet le_rfl hanti hlt) = _
  rw [show (Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)).real
      (cellEventSet le_rfl hanti hlt) = _ from hcell,
    Finset.prod_eq_one fun p : Fin (1 - 1) ↦ fun _ ↦ absurd p.2 (by omega), one_mul]
  have hcast1 : (idx 0 : ℝ) - idx (Fin.last 1) = ((n - 1 - i : ℕ) : ℝ) := by
    rw [show Fin.last 1 = (1 : Fin 2) from rfl]; simp only [idx, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
  rw [hcast1, Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  congr 1; ring

/-- Probability that the last two observations of `n + 1` i.i.d. `Uniform(0, 1)` variables are the
second-largest and largest order statistics respectively. -/
theorem measureReal_uniform_orderStat_top_two {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)).real
        {x : Fin (n + 1) → ℝ |
          (∀ j : Fin (n + 1), j.1 < n - 1 → x j < x ⟨n - 1, by omega⟩) ∧
          x ⟨n - 1, by omega⟩ < x (Fin.last n)} =
      ((n : ℝ) * (n + 1))⁻¹ := by
  let μ₀ := uniformMeasure 0 1
  let μ : Fin (n + 1) → Measure ℝ := fun _ ↦ μ₀
  let ρ : Measure (Fin (n + 1) → ℝ) := Measure.pi μ
  let k₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
  let E : Set (Fin (n + 1) → ℝ) :=
    {x | (∀ j : Fin (n + 1), j.1 < n - 1 → x j < x k₀) ∧ x k₀ < x (Fin.last n)}
  let E' : Set (Fin (n + 1) → ℝ) := E ∩ {x | x k₀ ∈ Set.Ioc 0 1}
  have hE_ae : E =ᵐ[ρ] E' := by
    have hae : ∀ᵐ x ∂ρ, x k₀ ∈ Set.Ioc 0 1 :=
      (measurePreserving_eval μ k₀).quasiMeasurePreserving.ae ae_mem_Ioc_uniformMeasure
    filter_upwards [hae] with x hx; exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  have hE'_meas : MeasurableSet E' := by
    simp only [E', E, Set.ofPred_and, Set.ofPred_forall]
    exact ((MeasurableSet.iInter fun j : Fin (n + 1) ↦ MeasurableSet.iInter fun _ : j.1 < n - 1 ↦
        measurableSet_coord_lt j k₀).inter (measurableSet_coord_lt k₀ (Fin.last n))).inter
      (measurableSet_coord_Ioc k₀)
  let K : Finset (Fin (n + 1)) := {k₀}
  let L : Finset (Fin (n + 1)) := {Fin.last n}
  let G : Finset (Fin (n + 1)) := Finset.Iio k₀
  have hG_mem : ∀ j : Fin (n + 1), j ∈ G ↔ j.1 < n - 1 := fun j ↦ by
    simp [G, Finset.mem_Iio, Fin.lt_def, k₀]
  have hk0_not_G : k₀ ∉ G := by simp [G]
  have hk0_ne_last : k₀ ≠ Fin.last n := by
    intro h; have hval := congrArg Fin.val h; simp only [k₀, Fin.val_last] at hval; omega
  have hlast_not_G : Fin.last n ∉ G := by rw [hG_mem, Fin.val_last]; omega
  have hpart : K ∪ (G ∪ L) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_singleton, hG_mem, Finset.mem_univ, iff_true, K, L]
    rcases lt_trichotomy j.1 (n - 1) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl (Fin.ext heq)
    · have hj := Nat.lt_succ_iff.mp j.2
      exact Or.inr (Or.inr (Fin.ext (by simp only [Fin.val_last]; omega)))
  let base : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ (Set.Ioc (0 : ℝ) 1).indicator 1 (x k₀)
  let lastInd : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ (Set.Ioi (x k₀)).indicator 1 (x (Fin.last n))
  let gapProd : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ ∏ j ∈ G, (Set.Iio (x k₀)).indicator 1 (x j)
  have hbase_meas : Measurable base := measurable_const.indicator (measurableSet_coord_Ioc k₀)
  have hlast_meas : Measurable lastInd := by
    have heq : lastInd = ({x : Fin (n + 1) → ℝ | x k₀ < x (Fin.last n)}).indicator 1 := by
      funext x; by_cases hx : x k₀ < x (Fin.last n) <;> simp [lastInd, hx]
    rw [heq]; exact measurable_const.indicator (measurableSet_coord_lt k₀ (Fin.last n))
  have hmeas_full : Measurable (fun x : Fin (n + 1) → ℝ ↦ base x * lastInd x * gapProd x) :=
    (hbase_meas.mul hlast_meas).mul
      (Finset.measurable_prod _ fun j _ ↦ measurable_indicator_lt_coord j k₀)
  have hind_eq : E'.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) =
      fun x ↦ base x * lastInd x * gapProd x := by
    funext x; by_cases h1 : x k₀ ∈ Set.Ioc 0 1
    · by_cases h2 : x k₀ < x (Fin.last n)
      · by_cases h3 : ∀ j ∈ G, x j < x k₀
        · have hxE' : x ∈ E' := ⟨⟨fun j hj ↦ h3 j ((hG_mem j).mpr hj), h2⟩, h1⟩
          have hgap1 : gapProd x = 1 :=
            Finset.prod_eq_one fun j hj ↦ Set.indicator_of_mem (h3 j hj) _
          simp only [Set.indicator_of_mem hxE', base, Set.indicator_of_mem h1, lastInd,
            Set.indicator_of_mem (Set.mem_Ioi.mpr h2), hgap1, Pi.one_apply, mul_one]
        · have hxE' : x ∉ E' := fun ⟨⟨hgap, _⟩, _⟩ ↦ h3 fun j hj ↦ hgap j ((hG_mem j).mp hj)
          push Not at h3; rcases h3 with ⟨j, hj, hnot⟩
          have hgap0 : gapProd x = 0 := Finset.prod_eq_zero hj
            (Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt_of_ge hnot)) _)
          simp [Set.indicator_of_notMem hxE', hgap0]
      · simp [Set.indicator_of_notMem (fun hx : x ∈ E' ↦ h2 hx.1.2), lastInd,
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr h2)]
    · simp [Set.indicator_of_notMem (fun hx : x ∈ E' ↦ h1 hx.2), base, Set.indicator_of_notMem h1]
  have hstepL : ∫⋯∫⁻_L, (fun x ↦ base x * lastInd x * gapProd x) ∂μ =
      fun x ↦ (base x * μ₀ (Set.Ioi (x k₀))) * gapProd x :=
    lmarginal_singleton_last_mul (Fin.last n) base gapProd (fun x ↦ Set.Ioi (x k₀))
      (fun _ ↦ measurableSet_Ioi)
      (fun x y ↦ by simp only [base, Function.update_of_ne hk0_ne_last])
      (fun x y ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne hk0_ne_last,
          Function.update_of_ne (fun h : j = Fin.last n ↦ hlast_not_G (h ▸ hj))])
      fun x y ↦ by rw [Function.update_of_ne hk0_ne_last]
  let base₂ : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ base x * μ₀ (Set.Ioi (x k₀))
  have hbase₂_meas : Measurable base₂ := by
    refine hbase_meas.mul ?_; simp_rw [μ₀, uniformMeasure_zero_one_Ioi]; fun_prop
  have hbase₂_indep : ∀ x j, j ∈ G → ∀ y, base₂ (Function.update x j y) = base₂ x := fun x j hj y ↦
    by simp only [base₂, base, Function.update_of_ne (fun h : k₀ = j ↦ hk0_not_G (h ▸ hj))]
  have hlint_eq : ∫⁻ x, E'.indicator 1 x ∂ρ =
      ∫⁻ u : ℝ, (Set.Ioc 0 1).indicator (fun t ↦ ENNReal.ofReal ((1 - t) * t ^ (n - 1))) u ∂μ₀ := by
    rw [lintegral_eq_lmarginal_univ (fun _ ↦ 0), hind_eq, ← hpart,
      lmarginal_union _ _ hmeas_full (Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_singleton_left.mpr hk0_not_G, Finset.disjoint_singleton.mpr hk0_ne_last⟩),
      lmarginal_union _ _ hmeas_full (Finset.disjoint_singleton_right.mpr hlast_not_G), hstepL]
    change (∫⋯∫⁻_K, (∫⋯∫⁻_G, (fun x ↦ base₂ x * gapProd x) ∂μ) ∂μ) (fun _ ↦ 0) = _
    rw [lmarginal_prod_lt_coord G k₀ hk0_not_G base₂ hbase₂_meas hbase₂_indep]
    simp only [K]; rw [lmarginal_singleton]; refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioc 0 1
    · simp only [base₂, base, Function.update_self, Set.indicator_of_mem hu, Pi.one_apply, one_mul]
      rw [show μ₀ = uniformMeasure 0 1 from rfl, uniformMeasure_zero_one_Ioi,
        uniformMeasure_zero_one_Iio, max_eq_left hu.1.le, min_eq_left hu.2,
        ← ENNReal.ofReal_pow hu.1.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hu.2),
        show G.card = n - 1 by simp [G, Fin.card_Iio, k₀]]
    · simp [base₂, base, Set.indicator_of_notMem hu]
  let g : ℝ → ℝ := (Set.Ioc 0 1).indicator (fun t ↦ (1 - t) * t ^ (n - 1))
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
    by_cases ht : t ∈ Set.Ioc 0 1
    · simp only [g, Set.indicator_of_mem ht]
      exact mul_nonneg (sub_nonneg.mpr ht.2) (pow_nonneg ht.1.le _)
    · simp [g, Set.indicator_of_notMem ht]
  have hg_int : Integrable g μ₀ := Integrable.of_bound
    ((by fun_prop : Measurable fun t : ℝ ↦ (1 - t) * t ^ (n - 1)).indicator
      measurableSet_Ioc).aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
    by_cases ht : t ∈ Set.Ioc 0 1
    · simp only [g, Set.indicator_of_mem ht]
      have h1 : (1 - t) * t ^ (n - 1) ≤ 1 := by
        nlinarith [pow_le_one₀ (n := n - 1) ht.1.le ht.2, pow_nonneg ht.1.le (n - 1), ht.1, ht.2]
      rwa [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (pow_nonneg ht.1.le _))]
    · simp [g, Set.indicator_of_notMem ht])
  have hofReal : ∫⁻ u : ℝ, (Set.Ioc 0 1).indicator
      (fun t ↦ ENNReal.ofReal ((1 - t) * t ^ (n - 1))) u ∂μ₀ =
      ENNReal.ofReal (∫ u : ℝ, g u ∂μ₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ Set.Ioc 0 1 <;> simp [g, hu]
  rw [measureReal_def, measure_congr hE_ae, ← lintegral_indicator_one hE'_meas,
    hlint_eq, hofReal, ENNReal.toReal_ofReal (integral_nonneg hg_nn),
    integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one]
  have hset_int : ∫ u in Set.Ioc 0 1, g u = ∫ u in Set.Ioc 0 1, (u ^ (n - 1) - u ^ n) := by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_self]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    have hpow : u ^ n = u * u ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    linarith [hpow]
  rw [hset_int, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub ((continuous_pow (n - 1)).intervalIntegrable 0 1)
      ((continuous_pow n).intervalIntegrable 0 1),
    integral_pow, integral_pow, Nat.sub_add_cancel hn, one_pow, one_pow,
    zero_pow (by omega), zero_pow (Nat.succ_ne_zero n), sub_zero,
    show ((n - 1 : ℕ) : ℝ) + 1 = n by rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]]
  have hpos1 : (n : ℝ) ≠ 0 := by positivity
  have hpos2 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

end

end Papers.arxiv_2210_08426
