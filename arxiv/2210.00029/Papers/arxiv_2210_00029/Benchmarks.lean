module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harlan Campbell, Paul Gustafson, "Defining
   a credible interval is not always possible with "point-null'' priors: A lesser-known
   correlate of the Jeffreys-Lindley paradox", arXiv:2210.00029 (v1),
   https://arxiv.org/abs/2210.00029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00029.StochasticCredible

import PaperLib.Probability.GaussianTail.TaylorBounds

/-!
# Numerical Benchmarks and Sample-Size Phase Transition

Formalizes the concrete numerical examples and sample-size phase transition reported in
Sections 2 and 3 (`main.tex`, lines 275, 337, 375, and 417) of Campbell and Gustafson
(`arXiv:2210.00029v1`).

## Main declarations

* `Papers.«arxiv-2210.00029».asymptotic_twoNormal_example_bounds`: quantitative bounds confirming
  `(1 + √50)⁻¹ ∈ (0.1235, 0.1245)` and `(1 + √0.02)⁻¹ ∈ (0.8755, 0.8765)` (`main.tex:275`).
* `Papers.«arxiv-2210.00029».existsUnique_upperCredible_n2_benchmark`: at `n = 2`, `z = 1.645`,
  `g₁ = 1`, `p₀ = p₁ = 1 / 2`, there exists a unique deterministic upper one-sided `95%`
  credible interval (`α = 0.05`, `main.tex:337`).
* `Papers.«arxiv-2210.00029».not_exists_upperCredible_ge3_benchmark`: for every `n ≥ 3` with
  `z = 1.645`, `g₁ = 1`, `p₀ = p₁ = 1 / 2`, no deterministic upper one-sided `95%` credible
  interval exists (`main.tex:337`).
* `Papers.«arxiv-2210.00029».not_exists_upperCredible_n100_z2054_benchmark`: at `n = 100`,
  `z = 2.054`, `g₁ = 1`, `p₀ = p₁ = 1 / 2`, `α = 0.05` lies strictly inside the incredibility
  interval `[L, U]` (`L < 0.011` and `0.560 < U`), no deterministic upper `95%` credible interval
  exists, and the stochastic lower weight `γ` lies in `(0.92, 0.935)` (`main.tex:417`).

## Source correspondence

* Lines 275, 337, 375, and 417 of `main.tex`.
-/

public section

open scoped ENNReal NNReal Real

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2210_00029

section AnalyticBounds

/-- For `0 ≤ c`, `cdf (gaussianReal 0 1) (-c)` equals
`1 / 2 - (√(2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..c, Real.exp (-u ^ 2 / 2)`. -/
private lemma cdf_gaussianReal_zero_one_neg_eq_half_sub {c : ℝ} (hc : 0 ≤ c) :
    cdf (gaussianReal 0 1) (-c) =
      1 / 2 - (√(2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..c, Real.exp (-u ^ 2 / 2) := by
  have hsym := cdf_gaussianReal_zero_one_neg c
  have hhalf : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have h0 := cdf_gaussianReal_zero_one_neg 0
    simp only [neg_zero] at h0
    linarith
  have hdiff :
      cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) 0 =
        (√(2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..c, Real.exp (-u ^ 2 / 2) := by
    have hset : Set.Iic c \ Set.Iic (0 : ℝ) = Set.Ioc 0 c := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Iic, not_le, Set.mem_Ioc]; exact and_comm
    rw [cdf_eq_real, cdf_eq_real,
      ← measureReal_sdiff (Set.Iic_subset_Iic.mpr hc) measurableSet_Iic, hset, measureReal_def,
      gaussianReal_apply_eq_integral _ one_ne_zero _,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
      ← intervalIntegral.integral_of_le hc]
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one,
      intervalIntegral.integral_const_mul]
  linarith

/-- Quantitative upper bound `cdf (gaussianReal 0 1) (-1424 / 1000) < 84 / 1000` (true value
`≈ 0.0772`). -/
private lemma cdf_neg_1424_lt : cdf (gaussianReal 0 1) (-(1424 / 1000 : ℝ)) < 84 / 1000 := by
  rw [cdf_gaussianReal_zero_one_neg_eq_half_sub (by norm_num)]
  have hpoly := Real.gaussianTailTaylorPoly_even_le_integral 6 (x := 1424 / 1000) (by norm_num)
  norm_num [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at hpoly
  have hinv := Real.inv_sqrt_two_pi_gt
  nlinarith

/-- Quantitative lower bound `853 / 10000 < cdf (gaussianReal 0 1) (-1344 / 1000)` (true value
`≈ 0.0895`). -/
private lemma cdf_neg_1344_gt : 853 / 10000 < cdf (gaussianReal 0 1) (-(1344 / 1000 : ℝ)) := by
  rw [cdf_gaussianReal_zero_one_neg_eq_half_sub (by norm_num)]
  have hpoly := Real.integral_le_gaussianTailTaylorPoly_odd 6 (x := 1344 / 1000) (by norm_num)
  norm_num [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at hpoly
  have hinv := Real.inv_sqrt_two_pi_lt
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(1344 / 1000 : ℝ), Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.exp_nonneg _
  nlinarith

/-- Quantitative upper bound `cdf (gaussianReal 0 1) (-2043 / 1000) < 215 / 10000` (true value
`≈ 0.0205`). -/
private lemma cdf_neg_2043_lt : cdf (gaussianReal 0 1) (-(2043 / 1000 : ℝ)) < 215 / 10000 := by
  rw [cdf_gaussianReal_zero_one_neg_eq_half_sub (by norm_num)]
  have hpoly := Real.gaussianTailTaylorPoly_even_le_integral 8 (x := 2043 / 1000) (by norm_num)
  norm_num [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at hpoly
  have hinv := Real.inv_sqrt_two_pi_gt
  nlinarith

/-- Quantitative lower bound `19 / 1000 < cdf (gaussianReal 0 1) (-2045 / 1000)` (true value
`≈ 0.0204`). -/
private lemma cdf_neg_2045_gt : 19 / 1000 < cdf (gaussianReal 0 1) (-(2045 / 1000 : ℝ)) := by
  rw [cdf_gaussianReal_zero_one_neg_eq_half_sub (by norm_num)]
  have hpoly := Real.integral_le_gaussianTailTaylorPoly_odd 8 (x := 2045 / 1000) (by norm_num)
  norm_num [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at hpoly
  have hinv := Real.inv_sqrt_two_pi_lt
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(2045 / 1000 : ℝ), Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.exp_nonneg _
  nlinarith

end AnalyticBounds

section ExactFormulas

/-- Standardized representation of `incredibilityLower` when `g₁ = 1`:
`incredibilityLower p₀ p₁ n z 1 =`
`pointNullPostModelProb₁ p₀ p₁ n z 1 * cdf (gaussianReal 0 1) (-z * √((n : ℝ) / (1 + n)))`. -/
private lemma incredibilityLower_g1_one_eq_cdf {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) :
    incredibilityLower p₀ p₁ n z 1 =
      pointNullPostModelProb₁ p₀ p₁ n z 1 *
        cdf (gaussianReal 0 1) (-z * √((n : ℝ) / (1 + n))) := by
  rw [incredibilityLower_eq hp₀ hp₁ n z zero_lt_one]
  congr 1
  set μ : ℝ := normalModelPostMean n z 1
  set v : ℝ≥0 := Real.toNNReal (normalModelPostVar n 1)
  have hv_pos : 0 < normalModelPostVar n 1 := normalModelPostVar_pos n zero_lt_one
  have hv_v_pos : 0 < v := Real.toNNReal_pos.mpr hv_pos
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hmap :
      (gaussianReal 0 1).map (fun x : ℝ ↦ √(v : ℝ) * x + μ) = gaussianReal μ v := by
    have h1 :
        (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ ↦ √(v : ℝ) * x) =
          gaussianReal 0 v := by
      have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) √(v : ℝ)
      have hv_sq : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
        ext
        simp only [NNReal.coe_mk, mul_one, Real.sq_sqrt (NNReal.coe_nonneg v)]
      simpa [hv_sq] using h
    have h2 :
        ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ ↦ √(v : ℝ) * x)).map
          (fun y : ℝ ↦ y + μ) = gaussianReal μ v := by
      rw [h1]
      simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := v) μ
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h2
    exact h2
  have hsqrt_v_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv_v_pos)
  have hpre :
      (fun x : ℝ ↦ √(v : ℝ) * x + μ) ⁻¹' Set.Iio 0 = Set.Iio (-μ / √(v : ℝ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [lt_div_iff₀ hsqrt_v_pos]
    constructor <;> intro h <;> linarith
  have hratio : -μ / √(v : ℝ) = -z * √((n : ℝ) / (1 + n)) := by
    have hv_coe : (v : ℝ) = 1 / (1 + (n : ℝ)) := by
      dsimp [v]
      rw [max_eq_left hv_pos.le, normalModelPostVar_def]
      ring
    have hμ_val : μ = z * √(n : ℝ) / (1 + (n : ℝ)) := by
      dsimp [μ]
      rw [normalModelPostMean_def]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have h1n : 1 + (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', h1n]
        rw [hsq]
    rw [hv_coe, hμ_val, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_div (Nat.cast_nonneg n)]
    have h1n_sqrt : 0 < √(1 + (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have h1n_sq : √(1 + (n : ℝ)) ^ 2 = 1 + (n : ℝ) := Real.sq_sqrt (by positivity)
    field_simp [h1n_sqrt.ne']
    rw [h1n_sq]
  rw [← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iio, hpre, hratio,
    measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton _)), ← cdf_eq_real]

/-- For `z = 1.645` and `g₁ = 1`, `pointNullBayesFactor n 1.645 1` is monotone increasing for all
real `n ≥ 3`. -/
private lemma pointNullBayesFactor_three_le_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    pointNullBayesFactor 3 (1645 / 1000) 1 ≤ pointNullBayesFactor n (1645 / 1000) 1 := by
  set z : ℝ := 1645 / 1000
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log (1 + x) - x * z ^ 2 / (2 * (1 + x))
  have hf_deriv :
      ∀ x ∈ Set.Ici (3 : ℝ),
        HasDerivAt f ((1 + x - z ^ 2) / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    have hx3 : (3 : ℝ) ≤ x := Set.mem_Ici.mp hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hlog :
        HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + t)) ((1 / 2 : ℝ) * (1 + x)⁻¹) x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log h1x |>.const_mul (1 / 2 : ℝ)
    have hrat :
        HasDerivAt (fun t : ℝ ↦ t * z ^ 2 / (2 * (1 + t)))
          ((1 * z ^ 2 * (2 * (1 + x)) - x * z ^ 2 * (2 * 1)) / (2 * (1 + x)) ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ ↦ t * z ^ 2) (1 * z ^ 2) x :=
        (hasDerivAt_id x).mul_const (z ^ 2)
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) (2 * 1) x :=
        ((hasDerivAt_id x).const_add (1 : ℝ)).const_mul (2 : ℝ)
      simpa only [Pi.div_def] using hnum.div hden (by linarith)
    convert hlog.sub hrat using 1
    field_simp [h1x]
    ring
  have hf_mono : MonotoneOn f (Set.Ici (3 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (3 : ℝ))
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx3 : (3 : ℝ) < x := Set.mem_Ioi.mp hx
    rw [(hf_deriv x hx3.le).deriv]
    have hnum : 0 ≤ 1 + x - z ^ 2 := by dsimp [z]; nlinarith
    exact div_nonneg hnum (by positivity)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfle : f 3 ≤ f (n : ℝ) :=
    hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn3) hn3
  have hexp_eq : ∀ x : ℝ, 0 ≤ x →
      Real.exp (f x) = √(1 + x) * Real.exp (-x * z ^ 2 / (2 * (1 + x))) := by
    intro x hx
    dsimp [f]
    rw [Real.exp_sub, mul_comm (1 / 2 : ℝ), Real.exp_mul, Real.exp_log (by linarith),
      Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [pointNullBayesFactor_def, pointNullBayesFactor_def]
  have h3_eq :
      √(1 + ((3 : ℕ) : ℝ) * 1) *
          Real.exp (-((3 : ℕ) : ℝ) * 1 * z ^ 2 / (2 * (1 + ((3 : ℕ) : ℝ) * 1))) =
        Real.exp (f 3) := by
    rw [hexp_eq 3 (by norm_num)]
    norm_num
  have hn_eq :
      √(1 + (n : ℝ) * 1) * Real.exp (-(n : ℝ) * 1 * z ^ 2 / (2 * (1 + (n : ℝ) * 1))) =
        Real.exp (f (n : ℝ)) := by
    rw [hexp_eq (n : ℝ) (Nat.cast_nonneg n)]
    congr 2 <;> ring
  rw [h3_eq, hn_eq]
  exact Real.exp_le_exp.mpr hfle

end ExactFormulas

section PaperBenchmarks

/-- Quantitative asymptotic model-probability bounds in Section 2 (`main.tex:275`): for
`g₀ = 0.02` and `g₁ = 1`, `(1 + √(g₁ / g₀))⁻¹ ≈ 0.124` and `(1 + √(g₀ / g₁))⁻¹ ≈ 0.876`. -/
theorem asymptotic_twoNormal_example_bounds :
    (1235 / 10000 : ℝ) < (1 + √(1 / (2 / 100 : ℝ)))⁻¹ ∧
      (1 + √(1 / (2 / 100 : ℝ)))⁻¹ < 1245 / 10000 ∧
      (8755 / 10000 : ℝ) < (1 + √(2 / 100 : ℝ))⁻¹ ∧
      (1 + √(2 / 100 : ℝ))⁻¹ < 8765 / 10000 := by
  have h50_lo : (7071 / 1000 : ℝ) < √(1 / (2 / 100 : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h50_hi : √(1 / (2 / 100 : ℝ)) < 7072 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : (1235 / 10000 : ℝ) < (1 + √(1 / (2 / 100 : ℝ)))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]; linarith
  have h2 : (1 + √(1 / (2 / 100 : ℝ)))⁻¹ < 1245 / 10000 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
  have h002_lo : (1414 / 10000 : ℝ) < √(2 / 100 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h002_hi : √(2 / 100 : ℝ) < 1415 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : (8755 / 10000 : ℝ) < (1 + √(2 / 100 : ℝ))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]; linarith
  have h4 : (1 + √(2 / 100 : ℝ))⁻¹ < 8765 / 10000 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Section 3 `n = 2` benchmark (`main.tex:337`): for `p₀ = p₁ = 1 / 2`, `g₁ = 1`, `z = 1.645`,
and `n = 2`, the incredibility lower bound satisfies `0.05 < incredibilityLower`, so there exists
a unique deterministic upper one-sided `95%` credible interval (`α = 0.05`). -/
theorem existsUnique_upperCredible_n2_benchmark :
    ∃! θ_star,
      IsUpperCredibleLevel (pointNullPosterior (1 / 2) (1 / 2) 2 (1645 / 1000) 1)
        (5 / 100) θ_star := by
  refine existsUnique_upperCredible_of_mem_Ioc_left (by norm_num) (by norm_num) 2 (1645 / 1000)
    zero_lt_one ⟨by norm_num, ?_⟩
  rw [incredibilityLower_g1_one_eq_cdf (by norm_num) (by norm_num) 2 (1645 / 1000)]
  have hbf_pos : 0 < pointNullBayesFactor 2 (1645 / 1000) 1 :=
    pointNullBayesFactor_pos 2 _ zero_lt_one
  have hbf_lt : pointNullBayesFactor 2 (1645 / 1000) 1 < 704 / 1000 := by
    rw [pointNullBayesFactor_def]
    have hsqrt3 : √(1 + ((2 : ℕ) : ℝ) * 1) < 17321 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp := Real.exp_neg_le_expNegTaylorPoly_odd 4
      (t := ((2 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((2 : ℕ) : ℝ) * 1))) (by norm_num)
    have hexp_eq :
        -((2 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((2 : ℕ) : ℝ) * 1)) =
          -(((2 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((2 : ℕ) : ℝ) * 1))) := by ring
    norm_num [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at hexp
    rw [hexp_eq]
    nlinarith [Real.sqrt_nonneg (1 + ((2 : ℕ) : ℝ) * 1),
      Real.exp_nonneg
        (-(((2 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((2 : ℕ) : ℝ) * 1))))]
  have hp1_gt :
      (5868 / 10000 : ℝ) < pointNullPostModelProb₁ (1 / 2) (1 / 2) 2 (1645 / 1000) 1 := by
    rw [pointNullPostModelProb₁_def, postModelProb₁_eq_div hbf_pos.ne' (by positivity)]
    have hden :
        (1 / 2 : ℝ) * pointNullBayesFactor 2 (1645 / 1000) 1 + 1 / 2 < 1704 / 2000 := by
      linarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have harg_le :
      -(1645 / 1000 : ℝ) * √(((2 : ℕ) : ℝ) / (1 + ((2 : ℕ) : ℝ))) ≥ -(1344 / 1000) := by
    have hsqrt23 : √(((2 : ℕ) : ℝ) / (1 + ((2 : ℕ) : ℝ))) < 817 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have hcdf_gt :
      (853 / 10000 : ℝ) <
        cdf (gaussianReal 0 1) (-(1645 / 1000 : ℝ) * √(((2 : ℕ) : ℝ) / (1 + ((2 : ℕ) : ℝ)))) :=
    cdf_neg_1344_gt.trans_le ((cdf (gaussianReal 0 1)).mono harg_le)
  have hp1_pos := (pointNullPostModelProb₁_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) 2 (1645 / 1000) zero_lt_one).1
  nlinarith

/-- Section 3 `n ≥ 3` phase-transition benchmark (`main.tex:337`): for `p₀ = p₁ = 1 / 2`, `g₁ = 1`,
`z = 1.645`, and every `n ≥ 3`, `α = 0.05` lies inside `(L, U]`, so no deterministic upper
one-sided `95%` credible interval exists. -/
theorem not_exists_upperCredible_ge3_benchmark {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ θ_star,
      IsUpperCredibleLevel (pointNullPosterior (1 / 2) (1 / 2) n (1645 / 1000) 1)
        (5 / 100) θ_star := by
  refine not_exists_upperCredible_of_mem_Ioc (by norm_num) (by norm_num) n (1645 / 1000)
    zero_lt_one ⟨?_, ?_⟩
  · have hbf3_gt : (72 / 100 : ℝ) < pointNullBayesFactor 3 (1645 / 1000) 1 := by
      rw [pointNullBayesFactor_def]
      have hsqrt4 : √(1 + ((3 : ℕ) : ℝ) * 1) = 2 := by
        rw [show (1 + ((3 : ℕ) : ℝ) * 1) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      have hexp := Real.expNegTaylorPoly_even_le_exp_neg 5
        (t := ((3 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((3 : ℕ) : ℝ) * 1))) (by norm_num)
      have hexp_eq :
          -((3 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((3 : ℕ) : ℝ) * 1)) =
            -(((3 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((3 : ℕ) : ℝ) * 1))) := by ring
      norm_num [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at hexp
      rw [hsqrt4, hexp_eq]
      linarith
    have hbf_gt : (72 / 100 : ℝ) < pointNullBayesFactor n (1645 / 1000) 1 :=
      hbf3_gt.trans_le (pointNullBayesFactor_three_le_of_ge_three hn)
    have hbf_pos := pointNullBayesFactor_pos n (1645 / 1000) zero_lt_one
    have hp1_lt : pointNullPostModelProb₁ (1 / 2) (1 / 2) n (1645 / 1000) 1 < 582 / 1000 := by
      rw [pointNullPostModelProb₁_def, postModelProb₁_eq_div hbf_pos.ne' (by positivity),
        div_lt_iff₀ (by positivity)]
      linarith
    have hp1_pos := (pointNullPostModelProb₁_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) n (1645 / 1000) zero_lt_one).1
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hratio : (3 / 4 : ℝ) ≤ (n : ℝ) / (1 + (n : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hsqrt_gt : (866 / 1000 : ℝ) < √((n : ℝ) / (1 + (n : ℝ))) := by
      have h866 : (866 / 1000 : ℝ) < √(3 / 4) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      exact h866.trans_le (Real.sqrt_le_sqrt hratio)
    have harg_le :
        -(1645 / 1000 : ℝ) * √((n : ℝ) / (1 + (n : ℝ))) ≤ -(1424 / 1000) := by nlinarith
    have hcdf_lt :
        cdf (gaussianReal 0 1) (-(1645 / 1000 : ℝ) * √((n : ℝ) / (1 + (n : ℝ)))) < 84 / 1000 :=
      ((cdf (gaussianReal 0 1)).mono harg_le).trans_lt cdf_neg_1424_lt
    have hcdf_nn :
        0 ≤ cdf (gaussianReal 0 1) (-(1645 / 1000 : ℝ) * √((n : ℝ) / (1 + (n : ℝ)))) :=
      cdf_nonneg _ _
    rw [incredibilityLower_g1_one_eq_cdf (by norm_num) (by norm_num) n (1645 / 1000)]
    nlinarith
  · have hbf3_gt : (72 / 100 : ℝ) < pointNullBayesFactor 3 (1645 / 1000) 1 := by
      rw [pointNullBayesFactor_def]
      have hsqrt4 : √(1 + ((3 : ℕ) : ℝ) * 1) = 2 := by
        rw [show (1 + ((3 : ℕ) : ℝ) * 1) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      have hexp := Real.expNegTaylorPoly_even_le_exp_neg 5
        (t := ((3 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((3 : ℕ) : ℝ) * 1))) (by norm_num)
      have hexp_eq :
          -((3 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((3 : ℕ) : ℝ) * 1)) =
            -(((3 : ℕ) : ℝ) * 1 * (1645 / 1000) ^ 2 / (2 * (1 + ((3 : ℕ) : ℝ) * 1))) := by ring
      norm_num [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at hexp
      rw [hsqrt4, hexp_eq]
      linarith
    have hbf_gt : (72 / 100 : ℝ) < pointNullBayesFactor n (1645 / 1000) 1 :=
      hbf3_gt.trans_le (pointNullBayesFactor_three_le_of_ge_three hn)
    have hbf_pos := pointNullBayesFactor_pos n (1645 / 1000) zero_lt_one
    have hp0_gt :
        (418 / 1000 : ℝ) < pointNullPostModelProb₀ (1 / 2) (1 / 2) n (1645 / 1000) 1 := by
      rw [pointNullPostModelProb₀_def, postModelProb₀_def, lt_div_iff₀ (by positivity)]
      have hdiv :
          (1 / 2 : ℝ) / pointNullBayesFactor n (1645 / 1000) 1 < (1 / 2 : ℝ) / (72 / 100) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hbf_gt
      linarith
    have hL_pos := incredibilityLower_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) n (1645 / 1000) zero_lt_one
    rw [incredibilityUpper_eq_add (by norm_num) (by norm_num) n (1645 / 1000) zero_lt_one]
    linarith

/-- Section 3 `n = 100, z = 2.054` benchmark (`main.tex:417`): the incredibility interval
`[L, U]` satisfies `L < 0.011` and `0.560 < U`, so no deterministic upper one-sided `95%`
credible interval exists, and the stochastic lower weight `γ` lies in `(0.92, 0.935)`
(paper reports `[0.009, 0.564]` and `γ = 0.926`). -/
theorem not_exists_upperCredible_n100_z2054_benchmark :
    let L := incredibilityLower (1 / 2) (1 / 2) 100 (2054 / 1000) 1
    let U := incredibilityUpper (1 / 2) (1 / 2) 100 (2054 / 1000) 1
    L < 11 / 1000 ∧
      560 / 1000 < U ∧
      (¬ ∃ θ_star,
        IsUpperCredibleLevel (pointNullPosterior (1 / 2) (1 / 2) 100 (2054 / 1000) 1)
          (5 / 100) θ_star) ∧
      stochasticLowerWeight (5 / 100) L U ∈ Set.Ioo (92 / 100) (935 / 1000) := by
  dsimp only
  set L := incredibilityLower (1 / 2) (1 / 2) 100 (2054 / 1000) 1
  set U := incredibilityUpper (1 / 2) (1 / 2) 100 (2054 / 1000) 1
  have hbf_pos := pointNullBayesFactor_pos 100 (2054 / 1000) zero_lt_one
  have hsqrt101_lo : (10049 / 1000 : ℝ) < √(1 + ((100 : ℕ) : ℝ) * 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt101_hi : √(1 + ((100 : ℕ) : ℝ) * 1) < 10050 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp_lo :
      (1237 / 10000 : ℝ) <
        Real.exp
          (-((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1))) := by
    have h := Real.expNegTaylorPoly_even_le_exp_neg 7
      (t := ((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1)))
      (by norm_num)
    have hexp_eq :
        -((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1)) =
          -(((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1))) := by
      ring
    norm_num [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at h
    rw [hexp_eq]; linarith
  have hexp_hi :
      Real.exp (-((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1))) <
        1240 / 10000 := by
    have h := Real.exp_neg_le_expNegTaylorPoly_odd 7
      (t := ((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1)))
      (by norm_num)
    have hexp_eq :
        -((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1)) =
          -(((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1))) := by
      ring
    norm_num [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Nat.factorial] at h
    rw [hexp_eq]; linarith
  have hbf_lo : (1243 / 1000 : ℝ) < pointNullBayesFactor 100 (2054 / 1000) 1 := by
    rw [pointNullBayesFactor_def]; nlinarith [Real.exp_nonneg
      (-((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1)))]
  have hbf_hi : pointNullBayesFactor 100 (2054 / 1000) 1 < 1247 / 1000 := by
    rw [pointNullBayesFactor_def]; nlinarith [Real.exp_nonneg
      (-((100 : ℕ) : ℝ) * 1 * (2054 / 1000) ^ 2 / (2 * (1 + ((100 : ℕ) : ℝ) * 1)))]
  have hp1_lo :
      (445 / 1000 : ℝ) < pointNullPostModelProb₁ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 := by
    rw [pointNullPostModelProb₁_def, postModelProb₁_eq_div hbf_pos.ne' (by positivity),
      lt_div_iff₀ (by positivity)]
    linarith
  have hp1_hi : pointNullPostModelProb₁ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 < 446 / 1000 := by
    rw [pointNullPostModelProb₁_def, postModelProb₁_eq_div hbf_pos.ne' (by positivity),
      div_lt_iff₀ (by positivity)]
    linarith
  have hp0_lo :
      (554 / 1000 : ℝ) < pointNullPostModelProb₀ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 := by
    have : pointNullPostModelProb₀ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 =
        1 - pointNullPostModelProb₁ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 := by
      rw [pointNullPostModelProb₀_def, pointNullPostModelProb₁_def, postModelProb₁_def]; ring
    linarith
  have hp0_hi : pointNullPostModelProb₀ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 < 555 / 1000 := by
    have : pointNullPostModelProb₀ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 =
        1 - pointNullPostModelProb₁ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 := by
      rw [pointNullPostModelProb₀_def, pointNullPostModelProb₁_def, postModelProb₁_def]; ring
    linarith
  have hsqrt_ratio_lo : (9950 / 10000 : ℝ) < √(((100 : ℕ) : ℝ) / (1 + ((100 : ℕ) : ℝ))) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_ratio_hi : √(((100 : ℕ) : ℝ) / (1 + ((100 : ℕ) : ℝ))) < 9951 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have harg_le :
      -(2054 / 1000 : ℝ) * √(((100 : ℕ) : ℝ) / (1 + ((100 : ℕ) : ℝ))) ≤ -(2043 / 1000) := by
    nlinarith
  have harg_ge :
      -(2045 / 1000 : ℝ) ≤ -(2054 / 1000 : ℝ) * √(((100 : ℕ) : ℝ) / (1 + ((100 : ℕ) : ℝ))) := by
    nlinarith
  have hcdf_lt :
      cdf (gaussianReal 0 1)
        (-(2054 / 1000 : ℝ) * √(((100 : ℕ) : ℝ) / (1 + ((100 : ℕ) : ℝ)))) < 215 / 10000 :=
    ((cdf (gaussianReal 0 1)).mono harg_le).trans_lt cdf_neg_2043_lt
  have hcdf_gt :
      (19 / 1000 : ℝ) <
        cdf (gaussianReal 0 1)
          (-(2054 / 1000 : ℝ) * √(((100 : ℕ) : ℝ) / (1 + ((100 : ℕ) : ℝ)))) :=
    cdf_neg_2045_gt.trans_le ((cdf (gaussianReal 0 1)).mono harg_ge)
  have hL_eq :
      L = pointNullPostModelProb₁ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 *
        cdf (gaussianReal 0 1)
          (-(2054 / 1000 : ℝ) * √(((100 : ℕ) : ℝ) / (1 + ((100 : ℕ) : ℝ)))) :=
    incredibilityLower_g1_one_eq_cdf (by norm_num) (by norm_num) 100 (2054 / 1000)
  have hU_eq : U = L + pointNullPostModelProb₀ (1 / 2) (1 / 2) 100 (2054 / 1000) 1 :=
    incredibilityUpper_eq_add (by norm_num) (by norm_num) 100 (2054 / 1000) zero_lt_one
  have hL_lo : (84 / 10000 : ℝ) < L := by nlinarith
  have hL_hi : L < 11 / 1000 := by nlinarith
  have hU_lo : (560 / 1000 : ℝ) < U := by linarith
  have hU_hi : U < 566 / 1000 := by linarith
  have hL_def_eq : incredibilityLower (1 / 2) (1 / 2) 100 (2054 / 1000) 1 = L := rfl
  have hU_def_eq : incredibilityUpper (1 / 2) (1 / 2) 100 (2054 / 1000) 1 = U := rfl
  refine ⟨hL_hi, hU_lo, ?_, ?_⟩
  · exact not_exists_upperCredible_of_mem_Ioc (by norm_num) (by norm_num) 100 (2054 / 1000)
      zero_lt_one ⟨by linarith, by linarith⟩
  · rw [stochasticLowerWeight_def]
    have hden_neg : L - U < 0 := by linarith
    constructor
    · rw [lt_div_iff_of_neg hden_neg]; linarith
    · rw [div_lt_iff_of_neg hden_neg]; linarith

end PaperBenchmarks

end Papers.arxiv_2210_00029
