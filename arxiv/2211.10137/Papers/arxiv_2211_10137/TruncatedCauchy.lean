module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhao Gu, Hao Zhang, "Identifying
   Correlation in Stream of Samples", arXiv:2211.10137, https://arxiv.org/abs/2211.10137.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Section 2.2 (Part 1): $T$-Truncated Cauchy Distribution and Lemma 3

This module formalizes the $T$-truncated Cauchy distribution, Cauchy tail/moment bounds,
Cauchy $1$-stability, and Lemma 3 from Section 2.2 of Zhenhao Gu and
Hao Zhang, *"Identifying Correlation in Stream of Samples"* (`arXiv:2211.10137`).

## Main definitions

* `Papers.arxiv_2211_10137.truncatedCauchyMap`,
  `Papers.arxiv_2211_10137.truncatedCauchyMeasure`,
  `Papers.arxiv_2211_10137.cauchyVecMeasure`,
  `Papers.arxiv_2211_10137.truncatedCauchyVecMeasure`: $T$-truncated Cauchy clamping map,
  univariate law, and $n$-dimensional i.i.d. product laws.

## Main results

* `Papers.arxiv_2211_10137.integral_abs_truncatedCauchy`,
  `Papers.arxiv_2211_10137.integral_abs_truncatedCauchy_le`,
  `Papers.arxiv_2211_10137.integral_sum_abs_truncatedCauchy_le`: exact expectation and
  upper bound for $T$-truncated Cauchy variables.
* `Papers.arxiv_2211_10137.hasLaw_sum_mul_cauchyMeasure`: $1$-stability of weighted sums
  of independent standard Cauchy random variables.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2211_10137

/-! ### Definition 1: $T$-Truncated Cauchy Distribution -/

section TruncatedCauchyDef

/-- The $T$-truncation clamping map sending `x` to `-T` if `x ≤ -T`, `x` if `-T < x < T`, and
`T` if `x ≥ T`. -/
@[expose] def truncatedCauchyMap (T x : ℝ) : ℝ :=
  max (-T) (min T x)

theorem truncatedCauchyMap_eq_piecewise {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    truncatedCauchyMap T x = if x ≤ -T then -T else if x < T then x else T := by
  unfold truncatedCauchyMap
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left h1]
  · rw [min_eq_right h2.le, max_eq_right (by linarith)]
  · rw [min_eq_left (not_lt.mp h2), max_eq_right (by linarith)]

theorem abs_truncatedCauchyMap {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |truncatedCauchyMap T x| = min T |x| := by
  rw [truncatedCauchyMap_eq_piecewise hT]
  split_ifs with h1 h2
  · rw [abs_neg, abs_of_nonneg hT, abs_of_nonpos (by linarith), min_eq_left (by linarith)]
  · rw [min_eq_right (abs_le.mpr ⟨by linarith, h2.le⟩)]
  · rw [abs_of_nonneg hT, abs_of_nonneg (by linarith [not_lt.mp h2]),
      min_eq_left (not_lt.mp h2)]

theorem abs_truncatedCauchyMap_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |truncatedCauchyMap T x| ≤ T := by
  rw [abs_truncatedCauchyMap hT]
  exact min_le_left _ _

theorem abs_truncatedCauchyMap_le_abs {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |truncatedCauchyMap T x| ≤ |x| := by
  rw [abs_truncatedCauchyMap hT]
  exact min_le_right _ _

theorem truncatedCauchyMap_eq_self_of_abs_lt {T x : ℝ} (hx : |x| < T) :
    truncatedCauchyMap T x = x := by
  have hT : 0 ≤ T := (abs_nonneg x).trans hx.le
  rw [truncatedCauchyMap_eq_piecewise hT]
  have h1 : -T < x := (abs_lt.mp hx).1
  have h2 : x < T := (abs_lt.mp hx).2
  simp [not_le.mpr h1, h2]

@[fun_prop]
theorem measurable_truncatedCauchyMap (T : ℝ) : Measurable (truncatedCauchyMap T) := by
  unfold truncatedCauchyMap
  fun_prop

/-- The univariate $T$-truncated standard Cauchy distribution,
defined as the pushforward of `cauchyMeasure 0 1` by `truncatedCauchyMap T`. -/
@[expose] noncomputable def truncatedCauchyMeasure (T : ℝ) : Measure ℝ :=
  (cauchyMeasure 0 1).map (truncatedCauchyMap T)

instance instIsProbabilityMeasure_truncatedCauchyMeasure (T : ℝ) :
    IsProbabilityMeasure (truncatedCauchyMeasure T) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_truncatedCauchyMap T).aemeasurable).mpr inferInstance

/-- Product measure of `n` independent standard Cauchy random variables on `Fin n → ℝ`. -/
@[expose] noncomputable def cauchyVecMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ cauchyMeasure 0 1

/-- Product measure of `n` independent $T$-truncated Cauchy random variables on `Fin n → ℝ`. -/
@[expose] noncomputable def truncatedCauchyVecMeasure (n : ℕ) (T : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ truncatedCauchyMeasure T

instance instIsProbabilityMeasure_cauchyVecMeasure (n : ℕ) :
    IsProbabilityMeasure (cauchyVecMeasure n) := by
  unfold cauchyVecMeasure
  infer_instance

instance instIsProbabilityMeasure_truncatedCauchyVecMeasure (n : ℕ) (T : ℝ) :
    IsProbabilityMeasure (truncatedCauchyVecMeasure n T) := by
  unfold truncatedCauchyVecMeasure
  infer_instance

theorem truncatedCauchyVecMeasure_eq_map (n : ℕ) (T : ℝ) :
    truncatedCauchyVecMeasure n T =
      (cauchyVecMeasure n).map
        (fun (x : Fin n → ℝ) (i : Fin n) ↦ truncatedCauchyMap T (x i)) := by
  unfold truncatedCauchyVecMeasure cauchyVecMeasure truncatedCauchyMeasure
  exact (Measure.pi_map_pi fun _ ↦ (measurable_truncatedCauchyMap T).aemeasurable).symm

/-- Coordinate projection `Function.eval k` pushes `cauchyVecMeasure n` to `cauchyMeasure 0 1`. -/
theorem measurePreserving_eval_cauchyVecMeasure (n : ℕ) (k : Fin n) :
    MeasurePreserving (Function.eval k) (cauchyVecMeasure n) (cauchyMeasure 0 1) :=
  measurePreserving_eval (fun _ : Fin n ↦ cauchyMeasure 0 1) k

end TruncatedCauchyDef

/-! ### Elementary Cauchy Tail and Truncated Moment Bounds -/

section CauchyBounds

private theorem arctan_le_self {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x - Real.arctan x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · exact (differentiable_id.sub Real.differentiable_arctan).differentiableOn
    · intro x _
      have hd : HasDerivAt (fun y : ℝ ↦ y - Real.arctan y) (1 - 1 / (1 + x ^ 2)) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      rw [hd.deriv]
      have h1 : 1 / (1 + x ^ 2) ≤ (1 : ℝ) :=
        div_le_one_of_le₀ (by nlinarith) (by positivity)
      linarith
  have h0 := hmono (le_refl (0 : ℝ)) hu hu
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith

private theorem arctan_sub_le_inv_sub_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.arctan b - Real.arctan a ≤ 1 / a - 1 / b := by
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.arctan x + x⁻¹) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact Real.continuous_arctan.continuousOn.add
        (continuousOn_inv₀.mono fun x hx ↦ ne_of_gt hx)
    · exact Real.differentiable_arctan.differentiableOn.add
        (differentiableOn_inv.mono fun x hx ↦ ne_of_gt (interior_subset hx))
    · intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (interior_subset hx)
      have hd : HasDerivAt (fun y : ℝ ↦ Real.arctan y + y⁻¹)
          (1 / (1 + x ^ 2) + -(x ^ 2)⁻¹) x :=
        (Real.hasDerivAt_arctan x).add (hasDerivAt_inv hx0)
      rw [hd.deriv]
      have hle : 1 / (1 + x ^ 2) ≤ (x ^ 2)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (sq_pos_of_ne_zero hx0) (by linarith)
      linarith
  have h := hanti ha (ha.trans_le hab) hab
  simp only [one_div]
  linarith

private theorem cauchyMeasure_singleton_zero (x : ℝ) : cauchyMeasure 0 1 {x} = 0 := by
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton x)]
  simp

private theorem cauchyMeasure_real_Iic (x : ℝ) :
    (cauchyMeasure 0 1).real (Iic x) = 1 / 2 + Real.arctan x / Real.pi := by
  rw [← cdf_eq_real, TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  simp

private theorem cauchyMeasure_real_Ioc_symm {a : ℝ} (ha : 0 ≤ a) :
    (cauchyMeasure 0 1).real (Ioc (-a) a) = 2 * Real.arctan a / Real.pi := by
  have hsub : Iic (-a) ⊆ Iic a := Iic_subset_Iic.mpr (by linarith)
  have hdiff : Iic a \ Iic (-a) = Ioc (-a) a := by
    ext x; simp [Set.mem_Ioc]
  rw [← hdiff, measureReal_sdiff hsub measurableSet_Iic,
    cauchyMeasure_real_Iic, cauchyMeasure_real_Iic, Real.arctan_neg]
  ring

private theorem cauchyMeasure_real_abs_le {a : ℝ} (ha : 0 ≤ a) :
    (cauchyMeasure 0 1).real {x : ℝ | |x| ≤ a} = 2 * Real.arctan a / Real.pi := by
  have hset : {x : ℝ | |x| ≤ a} = Icc (-a) a := by
    ext x; simp [abs_le]
  have hunion : Icc (-a) a = {-a} ∪ Ioc (-a) a := by
    ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨h1.le, h2⟩
  have hdisj : Disjoint ({-a} : Set ℝ) (Ioc (-a) a) :=
    Set.disjoint_singleton_left.mpr (by simp)
  rw [hset, hunion, measureReal_union hdisj measurableSet_Ioc, measureReal_def,
    cauchyMeasure_singleton_zero, ENNReal.toReal_zero, zero_add, cauchyMeasure_real_Ioc_symm ha]

private theorem cauchyMeasure_real_abs_lt {a : ℝ} (ha : 0 ≤ a) :
    (cauchyMeasure 0 1).real {x : ℝ | |x| < a} = 2 * Real.arctan a / Real.pi := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · have hemp : {x : ℝ | |x| < 0} = ∅ := by ext x; simp [not_lt_of_ge (abs_nonneg x)]
    simp [hemp]
  · have hset : {x : ℝ | |x| < a} = Ioo (-a) a := by
      ext x; simp [abs_lt]
    have hunion : Ioc (-a) a = Ioo (-a) a ∪ {a} := by
      ext x; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨h1, hlt⟩
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, h2.le⟩
        · exact ⟨by linarith, le_rfl⟩
    have hdisj : Disjoint (Ioo (-a) a) ({a} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr (by simp)
    have h := cauchyMeasure_real_Ioc_symm ha
    rw [hunion, measureReal_union hdisj (measurableSet_singleton a)] at h
    have h0 : (cauchyMeasure 0 1).real {a} = 0 := by
      rw [measureReal_def, cauchyMeasure_singleton_zero, ENNReal.toReal_zero]
    rw [h0, add_zero] at h
    rw [hset]
    exact h

private theorem cauchyMeasure_real_abs_gt {a : ℝ} (ha : 0 ≤ a) :
    (cauchyMeasure 0 1).real {x : ℝ | a < |x|} = 1 - 2 * Real.arctan a / Real.pi := by
  have hcompl : {x : ℝ | a < |x|} = {x : ℝ | |x| ≤ a}ᶜ := by
    ext x; simp [not_le]
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ a} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hcompl, probReal_compl_eq_one_sub hmeas, cauchyMeasure_real_abs_le ha]

private theorem cauchyMeasure_real_abs_ge {a : ℝ} (ha : 0 ≤ a) :
    (cauchyMeasure 0 1).real {x : ℝ | a ≤ |x|} = 1 - 2 * Real.arctan a / Real.pi := by
  have hcompl : {x : ℝ | a ≤ |x|} = {x : ℝ | |x| < a}ᶜ := by
    ext x; simp [not_lt]
  have hmeas : MeasurableSet {x : ℝ | |x| < a} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  rw [hcompl, probReal_compl_eq_one_sub hmeas, cauchyMeasure_real_abs_lt ha]

/-- Small-ball upper bound for the standard Cauchy distribution:
$\Pr[|X| < a] \le 2 a / \pi$ for all $a \ge 0$. -/
theorem cauchyMeasure_real_abs_lt_le {a : ℝ} (ha : 0 ≤ a) :
    (cauchyMeasure 0 1).real {x : ℝ | |x| < a} ≤ 2 * a / Real.pi := by
  rw [cauchyMeasure_real_abs_lt ha]
  have h := arctan_le_self ha
  have hpi : 0 < Real.pi := Real.pi_pos
  gcongr

private theorem cauchyMeasure_real_abs_gt_eq_arctan_inv {a : ℝ} (ha : 0 < a) :
    (cauchyMeasure 0 1).real {x : ℝ | a < |x|} = 2 * Real.arctan a⁻¹ / Real.pi := by
  rw [cauchyMeasure_real_abs_gt ha.le, Real.arctan_inv_of_pos ha]
  field_simp [Real.pi_ne_zero]

/-- Upper-tail bound for the standard Cauchy distribution:
$\Pr[|X| > a] \le 2 / (\pi a)$ for all $a > 0$. -/
theorem cauchyMeasure_real_abs_gt_le {a : ℝ} (ha : 0 < a) :
    (cauchyMeasure 0 1).real {x : ℝ | a < |x|} ≤ 2 / (Real.pi * a) := by
  rw [cauchyMeasure_real_abs_gt_eq_arctan_inv ha]
  have h := arctan_le_self (inv_nonneg.mpr ha.le)
  calc 2 * Real.arctan a⁻¹ / Real.pi
      ≤ 2 * a⁻¹ / Real.pi := by gcongr
    _ = 2 / (Real.pi * a) := by field_simp [Real.pi_ne_zero, ha.ne']

/-- Non-strict upper-tail bound for the standard Cauchy distribution:
$\Pr[|X| \ge a] \le 2 / (\pi a)$ for all $a > 0$. -/
theorem cauchyMeasure_real_abs_ge_le {a : ℝ} (ha : 0 < a) :
    (cauchyMeasure 0 1).real {x : ℝ | a ≤ |x|} ≤ 2 / (Real.pi * a) := by
  rw [cauchyMeasure_real_abs_ge ha.le, ← cauchyMeasure_real_abs_gt ha.le]
  exact cauchyMeasure_real_abs_gt_le ha

/-- Shell tail bound for the standard Cauchy distribution:
$\Pr[a < |X| \le b] \le \frac{2}{\pi} (a^{-1} - b^{-1})$ for all $0 < a \le b$. -/
theorem cauchyMeasure_real_abs_Ioc_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (cauchyMeasure 0 1).real {x : ℝ | a < |x| ∧ |x| ≤ b} ≤ 2 / Real.pi * (1 / a - 1 / b) := by
  have hdiff : {x : ℝ | a < |x| ∧ |x| ≤ b} = {x : ℝ | |x| ≤ b} \ {x : ℝ | |x| ≤ a} := by
    ext x; simp [not_le, and_comm]
  have hsub : {x : ℝ | |x| ≤ a} ⊆ {x : ℝ | |x| ≤ b} := fun x hx ↦ le_trans hx hab
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ a} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hdiff, measureReal_sdiff hsub hmeas,
    cauchyMeasure_real_abs_le (ha.le.trans hab), cauchyMeasure_real_abs_le ha.le]
  have h := arctan_sub_le_inv_sub_inv ha hab
  have hpi : 0 < Real.pi := Real.pi_pos
  calc 2 * Real.arctan b / Real.pi - 2 * Real.arctan a / Real.pi
      = 2 / Real.pi * (Real.arctan b - Real.arctan a) := by ring
    _ ≤ 2 / Real.pi * (1 / a - 1 / b) := by gcongr

private theorem integral_Icc_abs_mul_cauchyPDF {M : ℝ} (hM : 0 ≤ M) :
    ∫ x in Icc (-M) M, cauchyPDFReal 0 1 x * |x| = Real.log (M ^ 2 + 1) / Real.pi := by
  have hcont : ContinuousOn (fun x : ℝ ↦ cauchyPDFReal 0 1 x * |x|) (Icc (-M) M) := by
    refine ((TauCeti.Probability.contDiff_cauchyPDFReal (n := 0) 0 1).continuous.mul
      continuous_abs).continuousOn
  have hint_pos : IntervalIntegrable (fun x : ℝ ↦ cauchyPDFReal 0 1 x * x) volume 0 M := by
    exact ((TauCeti.Probability.contDiff_cauchyPDFReal (n := 0) 0 1).continuous.mul
      continuous_id).intervalIntegrable 0 M
  have hftc : ∫ x in (0 : ℝ)..M, cauchyPDFReal 0 1 x * x =
      Real.log (M ^ 2 + 1) / (2 * Real.pi) := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) M,
        HasDerivAt (fun y : ℝ ↦ Real.log (y ^ 2 + 1) / (2 * Real.pi))
          (cauchyPDFReal 0 1 x * x) x := by
      intro x _
      have hpos : x ^ 2 + 1 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
      have h2 := (h1.log hpos).div_const (2 * Real.pi)
      convert h2 using 1
      rw [cauchyPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, one_pow, mul_one]
      field_simp [Real.pi_ne_zero, hpos]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_pos]
    simp
  have hIoc_pos : ∫ x in Ioc (0 : ℝ) M, cauchyPDFReal 0 1 x * |x| =
      Real.log (M ^ 2 + 1) / (2 * Real.pi) := by
    rw [← intervalIntegral.integral_of_le hM]
    have heq : EqOn (fun x : ℝ ↦ cauchyPDFReal 0 1 x * |x|)
        (fun x : ℝ ↦ cauchyPDFReal 0 1 x * x) (uIcc 0 M) := by
      intro x hx
      rw [uIcc_of_le hM] at hx
      simp [abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr heq]
    exact hftc
  have hIoc_neg : ∫ x in Ioc (-M) (0 : ℝ), cauchyPDFReal 0 1 x * |x| =
      Real.log (M ^ 2 + 1) / (2 * Real.pi) := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have heq : EqOn (fun x : ℝ ↦ cauchyPDFReal 0 1 x * |x|)
        (fun x : ℝ ↦ cauchyPDFReal 0 1 (-x) * |-x|) (uIcc (-M) 0) := by
      intro x _
      simp only [cauchyPDFReal_def, sub_zero, neg_sq, abs_neg]
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_comp_neg (f := fun x : ℝ ↦ cauchyPDFReal 0 1 x * |x|)]
    simp only [neg_zero, neg_neg]
    rw [intervalIntegral.integral_of_le hM]
    exact hIoc_pos
  have hunion : Ioc (-M) M = Ioc (-M) 0 ∪ Ioc 0 M := (Ioc_union_Ioc_eq_Ioc (by linarith) hM).symm
  have hdisj : Disjoint (Ioc (-M) (0 : ℝ)) (Ioc 0 M) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  have hint_full : IntegrableOn (fun x : ℝ ↦ cauchyPDFReal 0 1 x * |x|) (Icc (-M) M) :=
    hcont.integrableOn_Icc
  rw [integral_Icc_eq_integral_Ioc, hunion,
    setIntegral_union hdisj measurableSet_Ioc
      (hint_full.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hM)))
      (hint_full.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith)))),
    hIoc_neg, hIoc_pos]
  ring

/-- **Lemma 3 (, exact univariate expectation)**:
For any $T > 0$ and $Y \sim T$-truncated Cauchy,
$$\mathbb{E}[|Y|] = \frac{\ln(T^2 + 1)}{\pi} + \frac{2 T}{\pi}\arctan(T^{-1}).$$ -/
theorem integral_abs_truncatedCauchy {T : ℝ} (hT : 0 < T) :
    ∫ y, |y| ∂truncatedCauchyMeasure T =
      Real.log (T ^ 2 + 1) / Real.pi + 2 * T * Real.arctan T⁻¹ / Real.pi := by
  rw [truncatedCauchyMeasure,
    integral_map (measurable_truncatedCauchyMap T).aemeasurable
      continuous_abs.aestronglyMeasurable]
  simp_rw [abs_truncatedCauchyMap hT.le]
  rw [TauCeti.Probability.integral_cauchyMeasure_eq 0 one_ne_zero]
  simp only [smul_eq_mul]
  have hint : Integrable (fun x : ℝ ↦ cauchyPDFReal 0 1 x * min T |x|) := by
    have hbound : ∀ x : ℝ, ‖cauchyPDFReal 0 1 x * min T |x|‖ ≤ T * cauchyPDFReal 0 1 x := by
      intro x
      have hpdf : 0 ≤ cauchyPDFReal 0 1 x := (cauchyPDF_pos 0 one_ne_zero x).le
      have hmin0 : 0 ≤ min T |x| := le_min hT.le (abs_nonneg x)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpdf hmin0), mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left T |x|) hpdf
    exact ((integrable_cauchyPDFReal 0).const_mul T).mono'
      ((measurable_cauchyPDFReal 0 1).mul
        (measurable_const.min continuous_abs.measurable)).aestronglyMeasurable
      (ae_of_all _ hbound)
  rw [← integral_add_compl (s := Icc (-T) T) measurableSet_Icc hint]
  have h1 : ∫ x in Icc (-T) T, cauchyPDFReal 0 1 x * min T |x| =
      Real.log (T ^ 2 + 1) / Real.pi := by
    have heq : Set.EqOn (fun x : ℝ ↦ cauchyPDFReal 0 1 x * min T |x|)
        (fun x : ℝ ↦ cauchyPDFReal 0 1 x * |x|) (Icc (-T) T) := by
      intro x hx
      dsimp only
      rw [min_eq_right (abs_le.mpr hx)]
    rw [setIntegral_congr_fun measurableSet_Icc heq, integral_Icc_abs_mul_cauchyPDF hT.le]
  have h2 : ∫ x in (Icc (-T) T)ᶜ, cauchyPDFReal 0 1 x * min T |x| =
      2 * T * Real.arctan T⁻¹ / Real.pi := by
    have heq : Set.EqOn (fun x : ℝ ↦ cauchyPDFReal 0 1 x * min T |x|)
        (fun x : ℝ ↦ T * cauchyPDFReal 0 1 x) (Icc (-T) T)ᶜ := by
      intro x hx
      have hgt : T < |x| := by
        rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] at hx
        exact hx
      dsimp only
      rw [min_eq_left hgt.le, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Icc.compl heq, integral_const_mul]
    have htail : ∫ x in (Icc (-T) T)ᶜ, cauchyPDFReal 0 1 x =
        (cauchyMeasure 0 1).real {x : ℝ | T < |x|} := by
      have hset : (Icc (-T) T)ᶜ = {x : ℝ | T < |x|} := by
        ext x
        rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le, Set.mem_ofPred_eq]
      rw [hset, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, funext (cauchyPDF_def 0 1)]
      exact (TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun y ↦ (cauchyPDF_pos 0 one_ne_zero y).le)
        (measurableSet_lt measurable_const continuous_abs.measurable)
        (measurable_cauchyPDFReal 0 1).aemeasurable).symm
    rw [htail, cauchyMeasure_real_abs_gt_eq_arctan_inv hT]
    ring
  rw [h1, h2]

/-- **Lemma 3 (, univariate upper bound)**:
For any $T > 0$ and $Y \sim T$-truncated Cauchy,
$\mathbb{E}[|Y|] \le \frac{\ln(T^2 + 1)}{\pi} + \frac{2}{\pi}$. -/
theorem integral_abs_truncatedCauchy_le {T : ℝ} (hT : 0 < T) :
    ∫ y, |y| ∂truncatedCauchyMeasure T ≤ Real.log (T ^ 2 + 1) / Real.pi + 2 / Real.pi := by
  rw [integral_abs_truncatedCauchy hT]
  have h := arctan_le_self (inv_nonneg.mpr hT.le)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : 2 * T * Real.arctan T⁻¹ ≤ 2 * T * T⁻¹ := by gcongr
  rw [mul_assoc 2 T T⁻¹, mul_inv_cancel₀ hT.ne', mul_one] at hmul
  have hdiv : 2 * T * Real.arctan T⁻¹ / Real.pi ≤ 2 / Real.pi :=
    div_le_div_of_nonneg_right hmul hpi.le
  linarith

/-- **Lemma 3 (, multivariate sum bound)**:
For any $T > 0$ and $y \in \mathbb{R}^n$ with i.i.d. $T$-truncated Cauchy entries,
$$\mathbb{E}\left[\sum_{j=1}^n |y_j|\right]
  \le n \left(\frac{\ln(T^2 + 1)}{\pi} + \frac{2}{\pi}\right).$$ -/
theorem integral_sum_abs_truncatedCauchy_le (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ∫ y : Fin n → ℝ, (∑ j : Fin n, |y j|) ∂truncatedCauchyVecMeasure n T ≤
      (n : ℝ) * (Real.log (T ^ 2 + 1) / Real.pi + 2 / Real.pi) := by
  have hint_coord : ∀ j : Fin n,
      Integrable (fun y : Fin n → ℝ ↦ |y j|) (truncatedCauchyVecMeasure n T) := by
    intro j
    have hmap : Measure.map (Function.eval j) (truncatedCauchyVecMeasure n T) =
        truncatedCauchyMeasure T := by
      simpa [truncatedCauchyVecMeasure] using
        (measurePreserving_eval (fun _ : Fin n ↦ truncatedCauchyMeasure T) j).map_eq
    have hint1 : Integrable (fun z : ℝ ↦ |z|) (truncatedCauchyMeasure T) := by
      rw [truncatedCauchyMeasure]
      refine (integrable_map_measure continuous_abs.aestronglyMeasurable
        (measurable_truncatedCauchyMap T).aemeasurable).mpr ?_
      refine Integrable.mono' (integrable_const T)
        (continuous_abs.measurable.comp (measurable_truncatedCauchyMap T)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Function.comp_apply, abs_abs]
          exact abs_truncatedCauchyMap_le hT.le x)
    rw [← hmap] at hint1
    exact (integrable_map_measure continuous_abs.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp hint1
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_coord j]
  have heach : ∀ j : Fin n,
      ∫ y : Fin n → ℝ, |y j| ∂truncatedCauchyVecMeasure n T =
        ∫ z : ℝ, |z| ∂truncatedCauchyMeasure T := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ truncatedCauchyMeasure T) j
    calc ∫ y : Fin n → ℝ, |y j| ∂truncatedCauchyVecMeasure n T
        = ∫ z : ℝ, |z| ∂(truncatedCauchyVecMeasure n T).map (Function.eval j) :=
            (integral_map (μ := truncatedCauchyVecMeasure n T) (φ := Function.eval j)
              (f := fun z : ℝ ↦ |z|) (measurable_pi_apply j).aemeasurable
              continuous_abs.aestronglyMeasurable).symm
      _ = ∫ z : ℝ, |z| ∂truncatedCauchyMeasure T := by
            rw [truncatedCauchyVecMeasure, hmp.map_eq]
  simp_rw [heach, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact integral_abs_truncatedCauchy_le hT

/-- Exact first absolute moment of a standard Cauchy variable truncated to `[-M, M]` (zero outside):
$\mathbb{E}[|X| \mathbf{1}_{|X| \le M}] = \ln(M^2 + 1) / \pi$. -/
theorem integral_indicator_abs_cauchy {M : ℝ} (hM : 0 ≤ M) :
    ∫ x, (if |x| ≤ M then |x| else 0) ∂cauchyMeasure 0 1 = Real.log (M ^ 2 + 1) / Real.pi := by
  rw [TauCeti.Probability.integral_cauchyMeasure_eq 0 one_ne_zero]
  simp only [smul_eq_mul]
  have heq : (fun x : ℝ ↦ cauchyPDFReal 0 1 x * if |x| ≤ M then |x| else 0) =
      (Icc (-M) M).indicator (fun x : ℝ ↦ cauchyPDFReal 0 1 x * |x|) := by
    ext x
    by_cases hx : |x| ≤ M
    · have hmem : x ∈ Icc (-M) M := abs_le.mp hx
      simp [hx, hmem]
    · have hmem : x ∉ Icc (-M) M := fun h ↦ hx (abs_le.mpr h)
      simp [hx, hmem]
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_abs_mul_cauchyPDF hM]

/-- Second moment bound for a standard Cauchy variable truncated to `[-M, M]` (zero outside):
$\mathbb{E}[X^2 \mathbf{1}_{|X| \le M}] \le 2 M / \pi$. -/
theorem integral_indicator_sq_cauchy_le {M : ℝ} (hM : 0 ≤ M) :
    ∫ x, (if |x| ≤ M then x ^ 2 else 0) ∂cauchyMeasure 0 1 ≤ 2 * M / Real.pi := by
  rw [TauCeti.Probability.integral_cauchyMeasure_eq 0 one_ne_zero]
  simp only [smul_eq_mul]
  have heq : (fun x : ℝ ↦ cauchyPDFReal 0 1 x * if |x| ≤ M then x ^ 2 else 0) =
      (Icc (-M) M).indicator (fun x : ℝ ↦ cauchyPDFReal 0 1 x * x ^ 2) := by
    ext x
    by_cases hx : |x| ≤ M
    · simp [hx, abs_le.mp hx]
    · have hmem : x ∉ Icc (-M) M := fun h ↦ hx (abs_le.mpr h)
      simp [hx, hmem]
  rw [heq, integral_indicator measurableSet_Icc]
  have hle : ∀ x : ℝ, cauchyPDFReal 0 1 x * x ^ 2 ≤ Real.pi⁻¹ := by
    intro x
    rw [cauchyPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one]
    have h1 : x ^ 2 ≤ x ^ 2 + 1 := by linarith
    have hpos : 0 < x ^ 2 + 1 := by positivity
    calc Real.pi⁻¹ * (x ^ 2 + 1)⁻¹ * x ^ 2
        = Real.pi⁻¹ * (x ^ 2 / (x ^ 2 + 1)) := by ring
      _ ≤ Real.pi⁻¹ * 1 := by
          gcongr
          exact (div_le_one hpos).mpr h1
      _ = Real.pi⁻¹ := mul_one _
  have hint1 : IntegrableOn (fun x : ℝ ↦ cauchyPDFReal 0 1 x * x ^ 2) (Icc (-M) M) :=
    ((TauCeti.Probability.contDiff_cauchyPDFReal (n := 0) 0 1).continuous.mul
      (continuous_pow 2)).continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun _ : ℝ ↦ Real.pi⁻¹) (Icc (-M) M) :=
    continuousOn_const.integrableOn_Icc
  calc ∫ x in Icc (-M) M, cauchyPDFReal 0 1 x * x ^ 2
      ≤ ∫ _ in Icc (-M) M, Real.pi⁻¹ := setIntegral_mono_on hint1 hint2 measurableSet_Icc
        fun x _ ↦ hle x
    _ = (volume.real (Icc (-M) M)) * Real.pi⁻¹ := by
        rw [setIntegral_const, smul_eq_mul]
    _ = 2 * M / Real.pi := by
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring

/-- **1-stability of weighted sums of independent standard Cauchy random variables**:
for any coefficient vector `u : Fin n → ℝ`, $\sum_i u_i X_i$ has law
`cauchyMeasure 0 (∑ i, |u i|)`. -/
theorem hasLaw_sum_mul_cauchyMeasure {n : ℕ} (u : Fin n → ℝ) :
    HasLaw (fun x : Fin n → ℝ ↦ ∑ i : Fin n, u i * x i)
      (cauchyMeasure 0 (Real.toNNReal (∑ i : Fin n, |u i|)))
      (cauchyVecMeasure n) := by
  have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ u i * x i) (cauchyVecMeasure n) := by
    have hcoord : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) (cauchyVecMeasure n) :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hcoord.comp (fun i z ↦ u i * z) (fun i ↦ measurable_const.mul measurable_id)
  have hmeas_i : ∀ i : Fin n, AEMeasurable (fun x : Fin n → ℝ ↦ u i * x i) (cauchyVecMeasure n) :=
    fun i ↦ (measurable_const.mul (measurable_pi_apply i)).aemeasurable
  have hmeas : AEMeasurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, u i * x i) (cauchyVecMeasure n) :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas_i i
  have : IsProbabilityMeasure
      ((cauchyVecMeasure n).map (fun x : Fin n → ℝ ↦ ∑ i : Fin n, u i * x i)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).mpr inferInstance
  have : IsFiniteMeasure
      ((cauchyVecMeasure n).map (fun x : Fin n → ℝ ↦ ∑ i : Fin n, u i * x i)) :=
    IsZeroOrProbabilityMeasure.toIsFiniteMeasure _
  refine ⟨hmeas, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [hindep.charFun_map_fun_sum_eq_prod hmeas_i]
  have hfac : ∀ i : Fin n,
      charFun ((cauchyVecMeasure n).map (fun x : Fin n → ℝ ↦ u i * x i)) t =
        Complex.exp (-((|u i| : ℝ) : ℂ) * |t|) := by
    intro i
    have hmap : Measure.map (fun x : Fin n → ℝ ↦ u i * x i) (cauchyVecMeasure n) =
        (cauchyMeasure 0 1).map (u i * ·) := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ cauchyMeasure 0 1) i
      calc Measure.map (fun x : Fin n → ℝ ↦ u i * x i) (cauchyVecMeasure n)
          = Measure.map ((u i * ·) ∘ Function.eval i) (cauchyVecMeasure n) := rfl
        _ = Measure.map (u i * ·) ((cauchyVecMeasure n).map (Function.eval i)) :=
              (Measure.map_map (measurable_const.mul measurable_id) (measurable_pi_apply i)).symm
        _ = (cauchyMeasure 0 1).map (u i * ·) := by
              rw [cauchyVecMeasure, hmp.map_eq]
    rw [hmap, charFun_map_mul (u i) t, TauCeti.Probability.charFun_cauchyMeasure]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul, abs_mul, Complex.ofReal_mul]
    ring_nf
  simp only [Finset.prod_apply, hfac, ← Complex.exp_sum]
  rw [TauCeti.Probability.charFun_cauchyMeasure]
  congr 1
  rw [Real.coe_toNNReal _ (sum_nonneg fun _ _ ↦ abs_nonneg _)]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_sum, neg_mul]
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul]

end CauchyBounds

end Papers.arxiv_2211_10137
