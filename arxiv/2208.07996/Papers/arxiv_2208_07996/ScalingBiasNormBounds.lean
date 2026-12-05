module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ScalingBiasHelpers

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Norm-Moment $L^2$ Bounds and Derivative Growth Bounds for Scaling Bias

This module formalizes second-moment bounds for polynomially weighted empirical and bootstrap
centered norm moments, together with polynomial $\ell^1$ derivative growth bounds for the
gradient, Hessian, and third-order derivative tensor of $F$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.integral_empNormMom_sq_le`,
  `Papers.arxiv_2208_07996.integral_sampleAvg_pow_mul_empNormMom_sq_le`,
  `Papers.arxiv_2208_07996.integral_poly_mul_bsNormMom_sq_le`:
  $L^2$ integrability and asymptotic moment decay bounds for empirical and bootstrap norm moments.
- `Papers.arxiv_2208_07996.abs_inner_le_sum_abs_mul_norm`,
  `Papers.arxiv_2208_07996.sum_abs_gradVec_le`,
  `Papers.arxiv_2208_07996.sum_abs_hessianMatrix_le`,
  `Papers.arxiv_2208_07996.sum_abs_thirdDerivTensor_le`:
  polynomial $\ell^1$ growth bounds for derivatives up to order three around `x₀`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_cbar2}` (§7.2.5) and `\label{eqn:est_cbar_Fdiff}` (§7.2.7):
  norm-moment $L^2$ bounds and derivative growth inequalities.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Empirical and Bootstrap Norm-Moment $L^2$ Bounds -/

/-- Second-moment bound for `((1 + ‖sampleAvg x - xStar μ‖ ^ p) * empNormMom r x) ^ 2`. -/
lemma integral_empNormMom_sq_le {d p r : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * empNormMom r x) ^ 2) (sampleLaw μ n) ∧
      ∫ x, ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * empNormMom r x) ^ 2 ∂sampleLaw μ n ≤ C := by
  obtain ⟨Cavg, hCavg0, hCavg⟩ := integral_sampleAvg_sub_xStar_even_le (k := 2 * p) μ hμ
  obtain ⟨Cemp, hCemp0, hCemp⟩ := integral_empNormMom_four_le (r := r) μ hμ
  refine ⟨16 * (1 + Cavg) + Cemp, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * p) := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hint_avg := integrable_sampleAvg_sub_xStar_pow (n := n) hμ (4 * p)
  have hint_dom1 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (16 : ℝ) * (1 + ‖sampleAvg x - xStar μ‖ ^ (4 * p))) (sampleLaw μ n) :=
    (scaleBias_integrable_add_fn (integrable_const (1 : ℝ)) hint_avg).const_mul 16
  have hint_dom := scaleBias_integrable_add_fn hint_dom1 (hCemp n hn).1
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * empNormMom r x) ^ 2 ≤
        (16 : ℝ) * (1 + ‖sampleAvg x - xStar μ‖ ^ (4 * p)) + (empNormMom r x) ^ 4 := fun x ↦ by
    have hAB : ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * empNormMom r x) ^ 2 ≤
        (1 + ‖sampleAvg x - xStar μ‖ ^ p) ^ 4 + (empNormMom r x) ^ 4 := by
      nlinarith only [sq_nonneg ((1 + ‖sampleAvg x - xStar μ‖ ^ p) ^ 2 - (empNormMom r x) ^ 2)]
    have h4 := scaleBias_add_pow_le_two_pow_mul_add_pow zero_le_one
      (pow_nonneg (norm_nonneg (sampleAvg x - xStar μ)) p) 4
    rw [one_pow, ← pow_mul, mul_comm p 4] at h4
    linarith only [hAB, h4, show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * empNormMom r x) ^ 2) :=
    ((continuous_const.add ((continuous_sampleAvg.sub continuous_const).norm.pow p)).mul
      continuous_empNormMom).pow 2
  have hint_lhs : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * empNormMom r x) ^ 2) (sampleLaw μ n) := by
    refine hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨hint_lhs, (integral_mono hint_lhs hint_dom hpt).trans ?_⟩
  rw [integral_add hint_dom1 (hCemp n hn).1, integral_const_mul,
    integral_add (integrable_const (1 : ℝ)) hint_avg, integral_const, probReal_univ, one_smul]
  have havg_le : ∫ x, ‖sampleAvg x - xStar μ‖ ^ (4 * p) ∂sampleLaw μ n ≤ Cavg := by
    have h := hCavg n hn
    rw [show 2 * (2 * p) = 4 * p by ring] at h
    exact h.trans (div_le_self hCavg0 hn1)
  linarith [(hCemp n hn).2]

/-- Second-moment $O(n^{-k})$ bound for weighted products of `‖sampleAvg x - xStar μ‖ ^ k`
and `empNormMom r x`. -/
lemma integral_sampleAvg_pow_mul_empNormMom_sq_le {d k p r : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (‖sampleAvg x - xStar μ‖ ^ k * (1 + ‖sampleAvg x - xStar μ‖ ^ p) *
          empNormMom r x) ^ 2) (sampleLaw μ n) ∧
      ∫ x, (‖sampleAvg x - xStar μ‖ ^ k * (1 + ‖sampleAvg x - xStar μ‖ ^ p) *
          empNormMom r x) ^ 2 ∂sampleLaw μ n ≤ C / (n : ℝ) ^ k := by
  obtain ⟨C1, hC1_0, hC1⟩ := integral_sampleAvg_sub_xStar_even_le (k := 2 * k) μ hμ
  obtain ⟨C2, hC2_0, hC2⟩ := integral_sampleAvg_sub_xStar_even_le (k := 2 * k + 2 * p) μ hμ
  obtain ⟨Cemp, hCemp0, hCemp⟩ := integral_empNormMom_four_le (r := r) μ hμ
  let Cavg := 16 * (C1 + C2)
  refine ⟨Real.sqrt Cavg * Real.sqrt Cemp, by positivity, fun n hn ↦ ?_⟩
  let U : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ (‖sampleAvg x - xStar μ‖ ^ k * (1 + ‖sampleAvg x - xStar μ‖ ^ p)) ^ 2
  let V : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ (empNormMom r x) ^ 2
  have hU_cont : Continuous U :=
    (((continuous_sampleAvg.sub continuous_const).norm.pow k).mul
      (continuous_const.add ((continuous_sampleAvg.sub continuous_const).norm.pow p))).pow 2
  have hV_cont : Continuous V := continuous_empNormMom.pow 2
  have hint_4k := integrable_sampleAvg_sub_xStar_pow (n := n) hμ (4 * k)
  have hint_4kp := integrable_sampleAvg_sub_xStar_pow (n := n) hμ (4 * k + 4 * p)
  have hint_domU : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (16 : ℝ) * (‖sampleAvg x - xStar μ‖ ^ (4 * k) +
        ‖sampleAvg x - xStar μ‖ ^ (4 * k + 4 * p))) (sampleLaw μ n) :=
    (scaleBias_integrable_add_fn hint_4k hint_4kp).const_mul 16
  have hU_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (U x) ^ 2 ≤ (16 : ℝ) * (‖sampleAvg x - xStar μ‖ ^ (4 * k) +
        ‖sampleAvg x - xStar μ‖ ^ (4 * k + 4 * p)) := fun x ↦ by
    dsimp [U]
    have h4 := scaleBias_add_pow_le_two_pow_mul_add_pow zero_le_one
      (pow_nonneg (norm_nonneg (sampleAvg x - xStar μ)) p) 4
    rw [one_pow, ← pow_mul, mul_comm p 4] at h4
    have hmul : (‖sampleAvg x - xStar μ‖ ^ k * (1 + ‖sampleAvg x - xStar μ‖ ^ p)) ^ 4 =
        ‖sampleAvg x - xStar μ‖ ^ (4 * k) * (1 + ‖sampleAvg x - xStar μ‖ ^ p) ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm k 4]
    have hle := mul_le_mul_of_nonneg_left h4
      (pow_nonneg (norm_nonneg (sampleAvg x - xStar μ)) (4 * k))
    rw [← hmul, show (2 : ℝ) ^ 4 = 16 by norm_num] at hle
    calc ((‖sampleAvg x - xStar μ‖ ^ k * (1 + ‖sampleAvg x - xStar μ‖ ^ p)) ^ 2) ^ 2
        = (‖sampleAvg x - xStar μ‖ ^ k * (1 + ‖sampleAvg x - xStar μ‖ ^ p)) ^ (2 * 2) := by
            rw [← pow_mul]
      _ = (‖sampleAvg x - xStar μ‖ ^ k * (1 + ‖sampleAvg x - xStar μ‖ ^ p)) ^ 4 := rfl
      _ ≤ ‖sampleAvg x - xStar μ‖ ^ (4 * k) *
            (16 * (1 + ‖sampleAvg x - xStar μ‖ ^ (4 * p))) := hle
      _ = 16 * (‖sampleAvg x - xStar μ‖ ^ (4 * k) +
            ‖sampleAvg x - xStar μ‖ ^ (4 * k + 4 * p)) := by rw [pow_add]; ring
  have hU2_int : Integrable (fun x ↦ (U x) ^ 2) (sampleLaw μ n) := by
    refine hint_domU.mono' (hU_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hU_pt x
  have hV2_int : Integrable (fun x ↦ (V x) ^ 2) (sampleLaw μ n) := by
    simpa only [V, ← pow_mul] using (hCemp n hn).1
  have hUV_eq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (‖sampleAvg x - xStar μ‖ ^ k * (1 + ‖sampleAvg x - xStar μ‖ ^ p) *
        empNormMom r x) ^ 2) = fun x ↦ U x * V x := funext fun x ↦ by dsimp [U, V]; ring
  rw [hUV_eq]
  refine ⟨integrable_mul_of_integrable_sq hU_cont.aestronglyMeasurable
    hV_cont.aestronglyMeasurable hU2_int hV2_int, ?_⟩
  have hU2_le : ∫ x, (U x) ^ 2 ∂sampleLaw μ n ≤ Cavg / (n : ℝ) ^ (2 * k) := by
    have hle := integral_mono hU2_int hint_domU hU_pt
    rw [integral_const_mul, integral_add hint_4k hint_4kp] at hle
    have h1 := hC1 n hn; rw [show 2 * (2 * k) = 4 * k by ring] at h1
    have h2 := (hC2 n hn).trans (div_pow_le_div_pow hC2_0 hn (by omega : 2 * k ≤ 2 * k + 2 * p))
    rw [show 2 * (2 * k + 2 * p) = 4 * k + 4 * p by ring] at h2
    calc ∫ x, (U x) ^ 2 ∂sampleLaw μ n
        ≤ 16 * (C1 / (n : ℝ) ^ (2 * k) + C2 / (n : ℝ) ^ (2 * k)) := by linarith
      _ = Cavg / (n : ℝ) ^ (2 * k) := by dsimp [Cavg]; ring
  have hV2_le : ∫ x, (V x) ^ 2 ∂sampleLaw μ n ≤ Cemp := by
    simpa only [V, ← pow_mul] using (hCemp n hn).2
  have hcs := abs_integral_mul_le_sqrt hU_cont.aestronglyMeasurable
    hV_cont.aestronglyMeasurable hU2_int hV2_int
  have hU_sqrt : Real.sqrt (∫ x, (U x) ^ 2 ∂sampleLaw μ n) ≤ Real.sqrt Cavg / (n : ℝ) ^ k := by
    have h := Real.sqrt_le_sqrt hU2_le
    rwa [Real.sqrt_div (by positivity : 0 ≤ Cavg),
      show (n : ℝ) ^ (2 * k) = ((n : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)] at h
  rw [abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hcs
  exact hcs.trans ((mul_le_mul hU_sqrt (Real.sqrt_le_sqrt hV2_le)
    (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

/-- Second-moment $O(n^{-4})$ bound for `((1 + ‖sampleAvg x - xStar μ‖ ^ p) * bsNormMom r x) ^ 2`
when `4 ≤ r`. -/
lemma integral_poly_mul_bsNormMom_sq_le {d p r : ℕ} (hr : 4 ≤ r)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * bsNormMom r x) ^ 2) (sampleLaw μ n) ∧
      ∫ x, ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * bsNormMom r x) ^ 2 ∂sampleLaw μ n ≤
        C / (n : ℝ) ^ 4 := by
  obtain ⟨Cavg, hCavg0, hCavg⟩ := integral_sampleAvg_sub_xStar_even_le (k := 2 * p) μ hμ
  obtain ⟨Cbs, hCbs0, hCbs⟩ := bootstrap_diff_moments_bound_allOrders (k := 4 * r) (by omega) μ hμ
  let C1 := 16 * (1 + Cavg)
  refine ⟨Real.sqrt C1 * Real.sqrt Cbs, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * p) := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  let U : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ (1 + ‖sampleAvg x - xStar μ‖ ^ p) ^ 2
  let V : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ (bsNormMom r x) ^ 2
  have hU_cont : Continuous U :=
    (continuous_const.add ((continuous_sampleAvg.sub continuous_const).norm.pow p)).pow 2
  have hV_cont : Continuous V := continuous_bsNormMom.pow 2
  have hint_4p := integrable_sampleAvg_sub_xStar_pow (n := n) hμ (4 * p)
  have hint_domU : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (16 : ℝ) * (1 + ‖sampleAvg x - xStar μ‖ ^ (4 * p))) (sampleLaw μ n) :=
    (scaleBias_integrable_add_fn (integrable_const (1 : ℝ)) hint_4p).const_mul 16
  have hU_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (U x) ^ 2 ≤ (16 : ℝ) * (1 + ‖sampleAvg x - xStar μ‖ ^ (4 * p)) := fun x ↦ by
    dsimp [U]
    have h := scaleBias_add_pow_le_two_pow_mul_add_pow zero_le_one
      (pow_nonneg (norm_nonneg (sampleAvg x - xStar μ)) p) 4
    rw [one_pow, ← pow_mul, mul_comm p 4] at h
    simpa only [← pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num] using h
  have hU2_int : Integrable (fun x ↦ (U x) ^ 2) (sampleLaw μ n) := by
    refine hint_domU.mono' (hU_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hU_pt x
  have hint_bs4r : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ bsNormMom (4 * r) x) (sampleLaw μ n) := by
    rw [bsNormMom_def]
    exact integrable_bootstrapSingleExpect_norm_sub_pow (hμ.integrable_norm_sub_xStar_pow (4 * r))
      le_rfl
  have hV_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d), (V x) ^ 2 ≤ bsNormMom (4 * r) x := fun x ↦ by
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    have h := scaleBias_uniform_avg_pow_le
      (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ r)
      (fun _ ↦ pow_nonneg (norm_nonneg _) r) 4
    simp only [V, bsNormMom_apply, bootstrapSingleExpect_def, ← pow_mul, mul_comm r 4] at h ⊢
    exact h
  have hV2_int : Integrable (fun x ↦ (V x) ^ 2) (sampleLaw μ n) := by
    refine hint_bs4r.mono' (hV_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hV_pt x
  have hUV_eq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖sampleAvg x - xStar μ‖ ^ p) * bsNormMom r x) ^ 2) = fun x ↦ U x * V x :=
    funext fun x ↦ by dsimp [U, V]; ring
  rw [hUV_eq]
  refine ⟨integrable_mul_of_integrable_sq hU_cont.aestronglyMeasurable
    hV_cont.aestronglyMeasurable hU2_int hV2_int, ?_⟩
  have hU2_le : ∫ x, (U x) ^ 2 ∂sampleLaw μ n ≤ C1 := by
    have hle := integral_mono hU2_int hint_domU hU_pt
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_4p,
      integral_const, probReal_univ, one_smul] at hle
    have havg := hCavg n hn
    rw [show 2 * (2 * p) = 4 * p by ring] at havg
    have havg' := havg.trans (div_le_self hCavg0 hn1)
    dsimp [C1]; linarith
  have hV2_le : ∫ x, (V x) ^ 2 ∂sampleLaw μ n ≤ Cbs / (n : ℝ) ^ 8 := by
    have hmono := integral_mono hV2_int hint_bs4r hV_pt
    have hbs := hCbs n hn
    have hrpow : (n : ℝ) ^ (((4 * r : ℕ) : ℝ) / 2) = (n : ℝ) ^ (2 * r) := by
      rw [show (4 * r : ℕ) = 2 * (2 * r) by ring, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
    rw [hrpow] at hbs
    simp_rw [← bsNormMom_apply] at hbs
    exact hmono.trans (hbs.trans (div_pow_le_div_pow hCbs0 hn (by omega : 8 ≤ 2 * r)))
  have hcs := abs_integral_mul_le_sqrt hU_cont.aestronglyMeasurable
    hV_cont.aestronglyMeasurable hU2_int hV2_int
  have hV_sqrt : Real.sqrt (∫ x, (V x) ^ 2 ∂sampleLaw μ n) ≤ Real.sqrt Cbs / (n : ℝ) ^ 4 := by
    have h := Real.sqrt_le_sqrt hV2_le
    rwa [Real.sqrt_div hCbs0, show (n : ℝ) ^ 8 = ((n : ℝ) ^ 4) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h
  rw [abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hcs
  exact hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hU2_le) hV_sqrt
    (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

/-! ### Section 2: Derivative Growth Bounds -/

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |v a| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v a

/-- Bound `|⟪g, v⟫_ℝ| ≤ (∑ a, |g a|) * ‖v‖`. -/
lemma abs_inner_le_sum_abs_mul_norm {d : ℕ} (g v : EuclideanSpace ℝ (Fin d)) :
    |⟪g, v⟫_ℝ| ≤ (∑ a : Fin d, |g a|) * ‖v‖ := by
  rw [PiLp.inner_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, abs_mul]
  calc |v a| * |g a| = |g a| * |v a| := mul_comm _ _
    _ ≤ |g a| * ‖v‖ := mul_le_mul_of_nonneg_left (abs_coord_le_norm v a) (abs_nonneg _)

/-- Polynomial growth bound on the $\ell^1$ norm of `gradVec F y` around `x₀`. -/
lemma sum_abs_gradVec_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ a : Fin d, |gradVec F y a|) ≤ C * (1 + ‖y - x₀‖ ^ 3) := by
  obtain ⟨M, hM0, hM⟩ := taylor_grad_bound hF
  let C₀ := ∑ a : Fin d, |gradVec F x₀ a|
  let C₁ := ∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F x₀ a b|
  let C₂ := (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F x₀ a b c|
  refine ⟨C₀ + C₁ + C₂ + (d : ℝ) * M, by dsimp [C₀, C₁, C₂]; positivity, fun y ↦ ?_⟩
  have ha : ∀ a : Fin d, |gradVec F y a| ≤
      |gradVec F x₀ a| + (∑ b : Fin d, |hessianMatrix F x₀ a b|) * ‖y - x₀‖ +
        (1 / 2 : ℝ) * (∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F x₀ a b c|) * ‖y - x₀‖ ^ 2 +
        M * ‖y - x₀‖ ^ 3 := fun a ↦ by
    have htri := abs_sub_abs_le_abs_sub (gradVec F y a)
      (gradVec F x₀ a + ∑ b : Fin d, hessianMatrix F x₀ a b * (y b - x₀ b) +
        (1 / 2 : ℝ) * ∑ b : Fin d, ∑ c : Fin d,
          thirdDerivTensor F x₀ a b c * (y b - x₀ b) * (y c - x₀ c))
    have h1 : |∑ b : Fin d, hessianMatrix F x₀ a b * (y b - x₀ b)| ≤
        (∑ b : Fin d, |hessianMatrix F x₀ a b|) * ‖y - x₀‖ := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (y - x₀) b) (abs_nonneg _)
    have h2 : |(1 / 2 : ℝ) * ∑ b : Fin d, ∑ c : Fin d,
          thirdDerivTensor F x₀ a b c * (y b - x₀ b) * (y c - x₀ c)| ≤
        (1 / 2 : ℝ) * (∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F x₀ a b c|) *
          ‖y - x₀‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ ↦ ?_)) (by norm_num)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have hbc := mul_le_mul (abs_coord_le_norm (y - x₀) b) (abs_coord_le_norm (y - x₀) c)
        (abs_nonneg _) (norm_nonneg _)
      have hbc' := mul_le_mul_of_nonneg_left hbc (abs_nonneg (thirdDerivTensor F x₀ a b c))
      calc |thirdDerivTensor F x₀ a b c| * |y b - x₀ b| * |y c - x₀ c|
          = |thirdDerivTensor F x₀ a b c| * (|(y - x₀) b| * |(y - x₀) c|) := by
              change _ = |thirdDerivTensor F x₀ a b c| * (|y b - x₀ b| * |y c - x₀ c|); ring
        _ ≤ |thirdDerivTensor F x₀ a b c| * (‖y - x₀‖ * ‖y - x₀‖) := hbc'
        _ = |thirdDerivTensor F x₀ a b c| * ‖y - x₀‖ ^ 2 := by ring
    have h3 := abs_add_le
      (gradVec F x₀ a + ∑ b : Fin d, hessianMatrix F x₀ a b * (y b - x₀ b))
      ((1 / 2 : ℝ) * ∑ b : Fin d, ∑ c : Fin d,
        thirdDerivTensor F x₀ a b c * (y b - x₀ b) * (y c - x₀ c))
    have h4 := abs_add_le (gradVec F x₀ a) (∑ b : Fin d, hessianMatrix F x₀ a b * (y b - x₀ b))
    linarith [hM x₀ y a]
  have hsum : (∑ a : Fin d, |gradVec F y a|) ≤
      C₀ + C₁ * ‖y - x₀‖ + C₂ * ‖y - x₀‖ ^ 2 + (d : ℝ) * M * ‖y - x₀‖ ^ 3 := by
    refine (Finset.sum_le_sum fun a _ ↦ ha a).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C₀, C₁, C₂]
  have hp1 : ‖y - x₀‖ ≤ 1 + ‖y - x₀‖ ^ 3 := by
    simpa only [pow_one] using pow_le_one_add_pow_of_le (norm_nonneg _) (by omega : 1 ≤ 3)
  have hp2 := pow_le_one_add_pow_of_le (norm_nonneg (y - x₀)) (by omega : 2 ≤ 3)
  have hp3 : ‖y - x₀‖ ^ 3 ≤ 1 + ‖y - x₀‖ ^ 3 := le_add_of_nonneg_left zero_le_one
  have hC0 : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC1 : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
  linarith [mul_le_mul_of_nonneg_left hp1 hC1, mul_le_mul_of_nonneg_left hp2 hC2,
    mul_le_mul_of_nonneg_left hp3 (by positivity : 0 ≤ (d : ℝ) * M),
    le_mul_of_one_le_right hC0 (by linarith [pow_nonneg (norm_nonneg (y - x₀)) 3] :
      1 ≤ 1 + ‖y - x₀‖ ^ 3)]

/-- Polynomial growth bound on the $\ell^1$ norm of `hessianMatrix F y` around `x₀`. -/
lemma sum_abs_hessianMatrix_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F y a b|) ≤ C * (1 + ‖y - x₀‖ ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := taylor_hessian_bound hF
  let C₀ := ∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F x₀ a b|
  let C₁ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F x₀ a b c|
  refine ⟨C₀ + C₁ + (d : ℝ) ^ 2 * M, by dsimp [C₀, C₁]; positivity, fun y ↦ ?_⟩
  have hab : ∀ a b : Fin d, |hessianMatrix F y a b| ≤
      |hessianMatrix F x₀ a b| +
        (∑ c : Fin d, |thirdDerivTensor F x₀ a b c|) * ‖y - x₀‖ + M * ‖y - x₀‖ ^ 2 := fun a b ↦ by
    have htri := abs_sub_abs_le_abs_sub (hessianMatrix F y a b)
      (hessianMatrix F x₀ a b + ∑ c : Fin d, thirdDerivTensor F x₀ a b c * (y c - x₀ c))
    have h1 : |∑ c : Fin d, thirdDerivTensor F x₀ a b c * (y c - x₀ c)| ≤
        (∑ c : Fin d, |thirdDerivTensor F x₀ a b c|) * ‖y - x₀‖ := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (y - x₀) c) (abs_nonneg _)
    have h2 := abs_add_le (hessianMatrix F x₀ a b)
      (∑ c : Fin d, thirdDerivTensor F x₀ a b c * (y c - x₀ c))
    linarith [hM x₀ y a b]
  have hsum : (∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F y a b|) ≤
      C₀ + C₁ * ‖y - x₀‖ + (d : ℝ) ^ 2 * M * ‖y - x₀‖ ^ 2 := by
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hab a b).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C₀, C₁]
    ring
  have hp1 : ‖y - x₀‖ ≤ 1 + ‖y - x₀‖ ^ 2 := by
    simpa only [pow_one] using pow_le_one_add_pow_of_le (norm_nonneg _) (by omega : 1 ≤ 2)
  have hp2 : ‖y - x₀‖ ^ 2 ≤ 1 + ‖y - x₀‖ ^ 2 := le_add_of_nonneg_left zero_le_one
  have hC0 : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC1 : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith [mul_le_mul_of_nonneg_left hp1 hC1,
    mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ (d : ℝ) ^ 2 * M),
    le_mul_of_one_le_right hC0 (by linarith [sq_nonneg ‖y - x₀‖] : 1 ≤ 1 + ‖y - x₀‖ ^ 2)]

/-- Linear growth bound on the $\ell^1$ norm of `thirdDerivTensor F y` around `x₀`. -/
lemma sum_abs_thirdDerivTensor_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F y a b c|) ≤
        C * (1 + ‖y - x₀‖) := by
  obtain ⟨M, hM0, hM, _⟩ := taylor_thirdDeriv_bound hF
  let C₀ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F x₀ a b c|
  refine ⟨C₀ + (d : ℝ) ^ 3 * M, by dsimp [C₀]; positivity, fun y ↦ ?_⟩
  have habc : ∀ a b c : Fin d,
      |thirdDerivTensor F y a b c| ≤ |thirdDerivTensor F x₀ a b c| + M * ‖y - x₀‖ :=
    fun a b c ↦ by
      have htri := abs_sub_abs_le_abs_sub (thirdDerivTensor F y a b c) (thirdDerivTensor F x₀ a b c)
      linarith [hM x₀ y a b c]
  have hsum : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F y a b c|) ≤
      C₀ + (d : ℝ) ^ 3 * M * ‖y - x₀‖ := by
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      Finset.sum_le_sum fun c _ ↦ habc a b c).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, C₀]
    ring
  have hC0 : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdm : 0 ≤ (d : ℝ) ^ 3 * M := by positivity
  linarith [le_mul_of_one_le_right hC0 (by linarith [norm_nonneg (y - x₀)] : 1 ≤ 1 + ‖y - x₀‖),
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one : ‖y - x₀‖ ≤ 1 + ‖y - x₀‖) hdm]

end Papers.arxiv_2208_07996
