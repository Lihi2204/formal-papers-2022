module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2205_10573.AliasingParseval

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Chebyshev Series Expansion of ReLU and Spectral Composition Identities

Exact Chebyshev-`T` expansion of `NeuralNetwork.relu` on `[-1, 1]`, uniform pointwise convergence of
its cosine and Chebyshev series, and exact Chebyshev and Fourier mode extraction for rectified
modes `relu(T_N(x))` and `relu(cos(π N x))` from V. Fanaskov and I. Oseledets, *Spectral Neural
Operators* (`arXiv:2205.10573v2`):

1. **Chebyshev coefficients & series of `relu`**: `reluChebyshevCoeff` (`p_0 = 1 / π`,
   `p_1 = 1 / 2`, `p_i = (2 / π) cos(π i / 2) / (1 - i^2)` for `i ≥ 2`), vanishing of odd modes
   `i ≥ 3`, closed form `p_{2m} = (2 / π) (-1)^m / (1 - 4 m^2)`, exact match with
   `chebyshevModeCoeff relu i`, absolute and square summability, and uniform pointwise convergence
   `hasSum_reluChebyshevCoeff_mul_cos` and `tsum_reluChebyshevCoeff_mul_eval_T`.
2. **Rectified harmonic composition & mode extraction**: pointwise expansions
   `relu_eval_T_eq_tsum` and `relu_cos_pi_mul_eq_tsum`, and exact harmonic selection rules
   `chebyshevModeCoeff_relu_comp_eval_T` and `realFourierModeCoeff_relu_comp_cos` for `0 < N`.

## Main declarations

* `reluChebyshevCoeff`, `reluChebyshevCoeff_def`, `reluChebyshevCoeff_zero`,
  `reluChebyshevCoeff_one`, `reluChebyshevCoeff_of_two_le`, `reluChebyshevCoeff_odd_of_three_le`,
  `reluChebyshevCoeff_two_mul`.
* `chebyshevModeCoeff_relu`, `summable_abs_reluChebyshevCoeff`, `summable_reluChebyshevCoeff_sq`,
  `hasSum_reluChebyshevCoeff_mul_cos`, `hasSum_reluChebyshevCoeff_mul_eval_T`,
  `tsum_reluChebyshevCoeff_mul_eval_T`.
* `relu_eval_T_eq_tsum`, `relu_cos_pi_mul_eq_tsum`, `chebyshevModeCoeff_relu_comp_eval_T`,
  `realFourierModeCoeff_relu_comp_cos`.

## Source correspondence

* V. Fanaskov and I. Oseledets, *Spectral Neural Operators*, `arXiv:2205.10573v2`
  (`https://arxiv.org/abs/2205.10573`, CC0 1.0): Section 3.1 and
  Appendix A (Aliasing and ReLU, Eqs. (12)–(13)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10573

open NeuralNetwork MeasureTheory Set Complex intervalIntegral Polynomial.Chebyshev
open scoped Real Topology

/-! ### 1. Exact Chebyshev Series Expansion of `NeuralNetwork.relu` on `[-1, 1]` -/

section ReluChebyshevSeries

/-- Explicit Chebyshev-`T` coefficients `p_i` of `NeuralNetwork.relu` on `[-1, 1]`:
`p_0 = 1 / π`, `p_1 = 1 / 2`, and `p_i = (2 / π) cos(π i / 2) / (1 - i^2)` for `i ≥ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def reluChebyshevCoeff (i : ℕ) : ℝ :=
  if i = 0 then 1 / Real.pi
  else if i = 1 then 1 / 2
  else (2 / Real.pi) * Real.cos (Real.pi * (i : ℝ) / 2) / (1 - (i : ℝ) ^ 2)

/-- Definitional unfolding of `reluChebyshevCoeff`. -/
theorem reluChebyshevCoeff_def (i : ℕ) :
    reluChebyshevCoeff i =
      if i = 0 then 1 / Real.pi
      else if i = 1 then 1 / 2
      else (2 / Real.pi) * Real.cos (Real.pi * (i : ℝ) / 2) / (1 - (i : ℝ) ^ 2) := by rfl

/-- Zeroth Chebyshev coefficient `p_0 = 1 / π` of `relu`. -/
@[simp, grind =]
theorem reluChebyshevCoeff_zero : reluChebyshevCoeff 0 = 1 / Real.pi := by rfl

/-- First Chebyshev coefficient `p_1 = 1 / 2` of `relu`. -/
@[simp, grind =]
theorem reluChebyshevCoeff_one : reluChebyshevCoeff 1 = 1 / 2 := by rfl

/-- Closed-form expression for `reluChebyshevCoeff i` when `2 ≤ i`. -/
theorem reluChebyshevCoeff_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    reluChebyshevCoeff i =
      (2 / Real.pi) * Real.cos (Real.pi * (i : ℝ) / 2) / (1 - (i : ℝ) ^ 2) := by
  simp [reluChebyshevCoeff, show i ≠ 0 by omega, show i ≠ 1 by omega]

/-- Every odd Chebyshev coefficient of `relu` of degree `i ≥ 3` vanishes. -/
theorem reluChebyshevCoeff_odd_of_three_le {i : ℕ} (hi : 3 ≤ i) (hodd : Odd i) :
    reluChebyshevCoeff i = 0 := by
  rw [reluChebyshevCoeff_of_two_le (by omega)]
  rcases hodd with ⟨m, rfl⟩
  rw [Real.cos_eq_zero_iff.mpr ⟨m, by push_cast; ring⟩, mul_zero, zero_div]

/-- Closed-form formula `p_{2m} = (2 / π) (-1)^m / (1 - 4 m^2)` for positive even modes `m ≥ 1`. -/
theorem reluChebyshevCoeff_two_mul {m : ℕ} (hm : 1 ≤ m) :
    reluChebyshevCoeff (2 * m) = (2 / Real.pi) * (-1 : ℝ) ^ m / (1 - 4 * (m : ℝ) ^ 2) := by
  rw [reluChebyshevCoeff_of_two_le (by omega),
    show Real.pi * ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) * Real.pi by push_cast; ring,
    Real.cos_nat_mul_pi, show 1 - ((2 * m : ℕ) : ℝ) ^ 2 = 1 - 4 * (m : ℝ) ^ 2 by push_cast; ring]

private lemma integral_relu_cos_mul_cos_eq_half_pi (i : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, relu (Real.cos θ) * Real.cos ((i : ℝ) * θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.cos ((i : ℝ) * θ) := by
  have hcont : Continuous (fun θ : ℝ ↦ relu (Real.cos θ) * Real.cos ((i : ℝ) * θ)) :=
    (continuous_relu.comp Real.continuous_cos).mul (Real.continuous_cos.comp (by fun_prop))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 2)) (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hleft : ∫ θ in (0 : ℝ)..(Real.pi / 2), relu (Real.cos θ) * Real.cos ((i : ℝ) * θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.cos ((i : ℝ) * θ) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by positivity)] at hθ
      rw [relu_eq_self_of_nonneg
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
  have hright : ∫ θ in (Real.pi / 2)..Real.pi, relu (Real.cos θ) * Real.cos ((i : ℝ) * θ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hsub := Real.cos_nonneg_of_mem_Icc
        (x := Real.pi - θ) ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
      rw [Real.cos_pi_sub] at hsub
      dsimp only
      rw [relu_eq_zero_of_nonpos (by linarith), zero_mul], intervalIntegral.integral_zero]
  rw [hleft, hright, add_zero]

/-- **Exact Chebyshev mode coefficients of `NeuralNetwork.relu`.** For every `i : ℕ`, the `i`-th
Chebyshev-`T` coefficient of `relu` equals `reluChebyshevCoeff i`. -/
theorem chebyshevModeCoeff_relu (i : ℕ) : chebyshevModeCoeff relu i = reluChebyshevCoeff i := by
  rw [chebyshevModeCoeff_def, integral_measureT_eq_integral_cos,
    intervalIntegral.integral_congr fun θ _ ↦ by rw [T_real_cos, Int.cast_natCast],
    integral_relu_cos_mul_cos_eq_half_pi]
  rcases i with _ | _ | k
  · simp only [↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, reluChebyshevCoeff_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ Real.hasDerivAt_sin θ)
      (Real.continuous_cos.intervalIntegrable _ _), Real.sin_pi_div_two, Real.sin_zero]; ring
  · simp only [Nat.reduceAdd, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul,
      reluChebyshevCoeff_one]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (2 * t) / 4) (Real.cos θ * Real.cos θ) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ :=
          ((((hasDerivAt_id θ).const_mul (2 : ℝ)).sin).div_const 4).congr_deriv
            (by dsimp only [id]; ring)
        exact (h1.add h2).congr_deriv (by rw [Real.cos_two_mul]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _),
      show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, mul_zero, Real.sin_zero]
    field_simp [Real.pi_ne_zero]; ring
  · set i : ℕ := k + 2
    simp only [show i ≠ 0 by omega, ↓reduceIte]
    rw [reluChebyshevCoeff_of_two_le (by omega : 2 ≤ i)]
    have hp : (i : ℝ) + 1 ≠ 0 := by positivity
    have hm : (i : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 2 ≤ i)
      linarith
    let F : ℝ → ℝ := fun t ↦ Real.sin (((i : ℝ) + 1) * t) / (2 * ((i : ℝ) + 1)) +
      Real.sin (((i : ℝ) - 1) * t) / (2 * ((i : ℝ) - 1))
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt F (Real.cos θ * Real.cos ((i : ℝ) * θ)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (((i : ℝ) + 1) * t) / (2 * ((i : ℝ) + 1)))
          (Real.cos (((i : ℝ) + 1) * θ) / 2) θ :=
        ((((hasDerivAt_id θ).const_mul ((i : ℝ) + 1)).sin).div_const
          (2 * ((i : ℝ) + 1))).congr_deriv (by dsimp only [id]; field_simp [hp])
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (((i : ℝ) - 1) * t) / (2 * ((i : ℝ) - 1)))
          (Real.cos (((i : ℝ) - 1) * θ) / 2) θ :=
        ((((hasDerivAt_id θ).const_mul ((i : ℝ) - 1)).sin).div_const
          (2 * ((i : ℝ) - 1))).congr_deriv (by dsimp only [id]; field_simp [hm])
      refine (h1.add h2).congr_deriv ?_
      rw [show ((i : ℝ) + 1) * θ = (i : ℝ) * θ + θ by ring,
        show ((i : ℝ) - 1) * θ = (i : ℝ) * θ - θ by ring, Real.cos_add, Real.cos_sub]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _)]
    have hFp : F (Real.pi / 2) = Real.cos (Real.pi * (i : ℝ) / 2) / (1 - (i : ℝ) ^ 2) := by
      simp only [F, show ((i : ℝ) + 1) * (Real.pi / 2) = Real.pi * (i : ℝ) / 2 + Real.pi / 2 by
        ring, show ((i : ℝ) - 1) * (Real.pi / 2) = Real.pi * (i : ℝ) / 2 - Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two]
      have hsq : 1 - (i : ℝ) ^ 2 ≠ 0 := by
        have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 2 ≤ i)
        nlinarith
      field_simp [hp, hm, hsq]; ring
    rw [show F 0 = 0 by simp [F], sub_zero, hFp]; ring

/-- **Absolute summability of the Chebyshev coefficients of `relu`.** -/
theorem summable_abs_reluChebyshevCoeff : Summable (fun i : ℕ ↦ |reluChebyshevCoeff i|) := by
  rw [← summable_nat_add_iff 2]
  let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have htele : HasSum (fun n : ℕ ↦ u n - u (n + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp_rw [Finset.sum_range_sub' u, show u 0 = 1 by simp [u]]
      have htend : Filter.Tendsto (fun n : ℕ ↦ 1 - u n) Filter.atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at htend
    · intro n; simp only [u, Nat.cast_add, Nat.cast_one, sub_nonneg]; gcongr; linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (htele.summable.mul_left (2 / Real.pi))
  rw [reluChebyshevCoeff_of_two_le (by omega : 2 ≤ n + 2)]
  have hden_pos : 0 < ((n + 2 : ℕ) : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    nlinarith
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi),
    show |1 - ((n + 2 : ℕ) : ℝ) ^ 2| = ((n + 2 : ℕ) : ℝ) ^ 2 - 1 by
      rw [← abs_neg, neg_sub, abs_of_pos hden_pos], mul_div_assoc]
  gcongr
  rw [show u n - u (n + 1) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) by
    simp only [u, Nat.cast_add, Nat.cast_one]; field_simp; ring]
  exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le).trans
    (one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith))

/-- Square-summability of the Chebyshev coefficients of `relu`. -/
theorem summable_reluChebyshevCoeff_sq : Summable (fun i : ℕ ↦ reluChebyshevCoeff i ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    summable_abs_reluChebyshevCoeff
  have hle1 : |reluChebyshevCoeff i| ≤ 1 := by
    rcases i with _ | _ | k
    · rw [reluChebyshevCoeff_zero, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) Real.pi_pos.le
    · rw [reluChebyshevCoeff_one]; norm_num
    · rw [reluChebyshevCoeff_of_two_le (by omega : 2 ≤ k + 2), abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < 2 / Real.pi)]
      have hden : (3 : ℝ) ≤ |1 - ((k + 2 : ℕ) : ℝ) ^ 2| := by
        have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        rw [← abs_neg, neg_sub, abs_of_pos (by nlinarith)]; nlinarith
      have h2pi : 2 / Real.pi ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) Real.pi_pos.le
      have hnum : 2 / Real.pi * |Real.cos (Real.pi * ((k + 2 : ℕ) : ℝ) / 2)| ≤ 1 := by
        nlinarith [Real.abs_cos_le_one (Real.pi * ((k + 2 : ℕ) : ℝ) / 2),
          abs_nonneg (Real.cos (Real.pi * ((k + 2 : ℕ) : ℝ) / 2))]
      exact div_le_one_of_le₀ (by linarith) (abs_nonneg _)
  calc reluChebyshevCoeff i ^ 2 = |reluChebyshevCoeff i| * |reluChebyshevCoeff i| := by
        rw [← sq, sq_abs]
    _ ≤ 1 * |reluChebyshevCoeff i| := by gcongr
    _ = |reluChebyshevCoeff i| := one_mul _

private lemma tsum_reluChebyshevCoeff_mul_cos_eq_on_Icc {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    (∑' i : ℕ, reluChebyshevCoeff i * Real.cos ((i : ℝ) * θ)) = relu (Real.cos θ) := by
  let S : ℝ → ℝ := fun t ↦ ∑' i : ℕ, reluChebyshevCoeff i * Real.cos ((i : ℝ) * t)
  have hS_cont : Continuous S :=
    continuous_tsum (fun i ↦ continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))
      summable_abs_reluChebyshevCoeff fun i t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  let D : ℝ → ℝ := fun t ↦ S t - relu (Real.cos t)
  have hD_cont : Continuous D := hS_cont.sub (continuous_relu.comp Real.continuous_cos)
  have hD_L2 : MemLp D 2 (volume.restrict (Ioc 0 Real.pi)) :=
    (hD_cont.continuousOn (s := Icc 0 Real.pi)).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self 2
  have hortho : ∀ m : ℕ,
      ∫ t in (0 : ℝ)..Real.pi, D t * Real.cos ((m : ℝ) * Real.pi * (t - 0) / (Real.pi - 0)) = 0 :=
    fun m ↦ by
      have hcm_cont : Continuous (fun t : ℝ ↦ Real.cos ((m : ℝ) * t)) :=
        Real.continuous_cos.comp (by fun_prop)
      simp_rw [show ∀ t : ℝ, (m : ℝ) * Real.pi * (t - 0) / (Real.pi - 0) = (m : ℝ) * t from
        fun t ↦ by field_simp [Real.pi_ne_zero]; ring, D, sub_mul]
      have hi1 : IntervalIntegrable (fun t ↦ S t * Real.cos ((m : ℝ) * t)) volume 0 Real.pi :=
        (Continuous.mul hS_cont hcm_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t ↦ relu (Real.cos t) * Real.cos ((m : ℝ) * t))
          volume 0 Real.pi :=
        (Continuous.mul (continuous_relu.comp Real.continuous_cos) hcm_cont).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi1 hi2]
      have hS_int : ∫ t in (0 : ℝ)..Real.pi, S t * Real.cos ((m : ℝ) * t) =
          reluChebyshevCoeff m * (if m = 0 then Real.pi else Real.pi / 2) := by
        simp_rw [S, ← tsum_mul_right]
        rw [intervalIntegral_tsum_of_norm_le Real.pi_pos.le summable_abs_reluChebyshevCoeff
          (fun i t ↦ reluChebyshevCoeff i * Real.cos ((i : ℝ) * t) * Real.cos ((m : ℝ) * t))
          (fun i ↦ (continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).mul hcm_cont)
          (fun i t ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            calc |reluChebyshevCoeff i| * |Real.cos ((i : ℝ) * t)| * |Real.cos ((m : ℝ) * t)|
                ≤ |reluChebyshevCoeff i| * 1 * 1 := by gcongr <;> exact Real.abs_cos_le_one _
              _ = |reluChebyshevCoeff i| := by ring)]
        have hmode : ∀ i : ℕ, (∫ t in (0 : ℝ)..Real.pi,
            reluChebyshevCoeff i * Real.cos ((i : ℝ) * t) * Real.cos ((m : ℝ) * t)) =
            if i = m then reluChebyshevCoeff m * (if m = 0 then Real.pi else Real.pi / 2) else 0 :=
          fun i ↦ by
            simp_rw [mul_assoc, intervalIntegral.integral_const_mul, show ∀ t : ℝ,
              Real.cos ((i : ℝ) * t) * Real.cos ((m : ℝ) * t) =
                Real.cos ((i : ℝ) * Real.pi * (t - 0) / (Real.pi - 0)) *
                  Real.cos ((m : ℝ) * Real.pi * (t - 0) / (Real.pi - 0)) from fun t ↦ by
              rw [show (i : ℝ) * Real.pi * (t - 0) / (Real.pi - 0) = (i : ℝ) * t by
                field_simp [Real.pi_ne_zero]; ring,
                show (m : ℝ) * Real.pi * (t - 0) / (Real.pi - 0) = (m : ℝ) * t by
                field_simp [Real.pi_ne_zero]; ring]]
            by_cases him : i = m
            · subst him; simp_rw [← sq]; rw [TauCeti.integral_cos_sq]; simp [sub_zero]
            · rw [TauCeti.integral_cos_mul_cos_eq_zero him]; simp [him]
        simp_rw [hmode, tsum_ite_eq]
      have hrelu_int : ∫ t in (0 : ℝ)..Real.pi, relu (Real.cos t) * Real.cos ((m : ℝ) * t) =
          reluChebyshevCoeff m * (if m = 0 then Real.pi else Real.pi / 2) := by
        have hm_coeff := chebyshevModeCoeff_relu m
        rw [chebyshevModeCoeff_def, integral_measureT_eq_integral_cos,
          intervalIntegral.integral_congr fun t _ ↦ by rw [T_real_cos, Int.cast_natCast]]
          at hm_coeff
        rw [← hm_coeff]
        by_cases hm0 : m = 0 <;> simp only [hm0, ↓reduceIte] <;> field_simp [Real.pi_ne_zero]
      rw [hS_int, hrelu_int, sub_self]
  have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hD_L2 hortho
  have heq_Ioo : Set.EqOn D 0 (Ioo 0 Real.pi) := fun t₀ ht₀ ↦ by
    by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_Ioo.inter (isOpen_ne_fun hD_cont continuous_const)) t₀ ⟨ht₀, hne⟩
    have hsub : Ioc t₀ (t₀ + δ / 2) ⊆ {t : ℝ | t ∈ Ioc 0 Real.pi ∧ D t ≠ 0} := fun t ht ↦ by
      have hmem : t ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩
      exact ⟨Ioo_subset_Ioc_self (hball hmem).1, (hball hmem).2⟩
    have hnull : volume {t : ℝ | t ∈ Ioc 0 Real.pi ∧ D t ≠ 0} = 0 := by
      have hae' : ∀ᵐ t ∂volume, t ∈ Ioc 0 Real.pi → D t = 0 :=
        (ae_restrict_iff' measurableSet_Ioc).mp hae
      rw [ae_iff] at hae'; convert hae' using 2; ext t; simp [not_imp, and_assoc]
    have hvol_pos : volume (Ioc t₀ (t₀ + δ / 2)) ≠ 0 := by
      rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact hvol_pos (measure_mono_null hsub hnull)
  have heq_Icc : Set.EqOn D 0 (Icc 0 Real.pi) := by
    rw [← closure_Ioo Real.pi_ne_zero.symm]; exact heq_Ioo.closure hD_cont continuous_const
  exact sub_eq_zero.mp (heq_Icc hθ)

/-- **Uniform pointwise cosine series of `relu ∘ cos` on all of `ℝ`.** For every `θ : ℝ`, the
series `∑_{i=0}^∞ p_i cos(i θ)` converges unconditionally to `relu (cos θ)`. -/
theorem hasSum_reluChebyshevCoeff_mul_cos (θ : ℝ) :
    HasSum (fun i : ℕ ↦ reluChebyshevCoeff i * Real.cos ((i : ℝ) * θ)) (relu (Real.cos θ)) := by
  have hsumm : Summable (fun i : ℕ ↦ reluChebyshevCoeff i * Real.cos ((i : ℝ) * θ)) :=
    Summable.of_norm_bounded summable_abs_reluChebyshevCoeff fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  suffices htsum : (∑' i : ℕ, reluChebyshevCoeff i * Real.cos ((i : ℝ) * θ)) = relu (Real.cos θ) by
    exact htsum ▸ hsumm.hasSum
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let φ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hφ_lo : 0 ≤ φ := by
    have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi))); linarith
  have hφ_hi : φ ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); linarith
  have hper_cos : ∀ i : ℕ, Real.cos ((i : ℝ) * θ) = Real.cos ((i : ℝ) * φ) := fun i ↦ by
    rw [show (i : ℝ) * θ = (i : ℝ) * φ + ((i : ℤ) * k : ℤ) * (2 * Real.pi) by
      simp only [φ]; push_cast; ring, Real.cos_add_int_mul_two_pi]
  have hcos1 := hper_cos 1; simp only [Nat.cast_one, one_mul] at hcos1
  simp_rw [hper_cos, hcos1]
  by_cases hle : φ ≤ Real.pi
  · exact tsum_reluChebyshevCoeff_mul_cos_eq_on_Icc ⟨hφ_lo, hle⟩
  · have hrefl_cos : ∀ i : ℕ, Real.cos ((i : ℝ) * φ) = Real.cos ((i : ℝ) * (2 * Real.pi - φ)) :=
      fun i ↦ by
        rw [show (i : ℝ) * (2 * Real.pi - φ) = -((i : ℝ) * φ) + (i : ℤ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hrefl1 := hrefl_cos 1; simp only [Nat.cast_one, one_mul] at hrefl1
    simp_rw [hrefl_cos, hrefl1]
    exact tsum_reluChebyshevCoeff_mul_cos_eq_on_Icc ⟨by linarith, by linarith⟩

/-- **Pointwise Chebyshev series expansion of `relu` on `[-1, 1]` (`HasSum` form).** -/
theorem hasSum_reluChebyshevCoeff_mul_eval_T {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ reluChebyshevCoeff i * (T ℝ i).eval x) (relu x) := by
  have hcos := Real.cos_arccos hx.1 hx.2
  have h := hasSum_reluChebyshevCoeff_mul_cos (Real.arccos x)
  rw [hcos] at h
  exact h.congr_fun fun i ↦ by nth_rw 1 [← hcos]; rw [T_real_cos, Int.cast_natCast]

/-- **Pointwise Chebyshev series expansion of `relu` on `[-1, 1]` (`tsum` form).** -/
theorem tsum_reluChebyshevCoeff_mul_eval_T {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (∑' i : ℕ, reluChebyshevCoeff i * (T ℝ i).eval x) = relu x :=
  (hasSum_reluChebyshevCoeff_mul_eval_T hx).tsum_eq

end ReluChebyshevSeries

/-! ### 2. Composition Expansions and Spectral Mode Extraction -/

section CompositionAndHalfEnergy

/-- **Chebyshev composition series of `relu(T_N(x))` on `[-1, 1]`.** -/
theorem relu_eval_T_eq_tsum (N : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    relu ((T ℝ N).eval x) = ∑' i : ℕ, reluChebyshevCoeff i * (T ℝ (i * N)).eval x := by
  have hcos := Real.cos_arccos hx.1 hx.2
  rw [← tsum_reluChebyshevCoeff_mul_eval_T (by rw [← hcos, T_real_cos]; exact Real.cos_mem_Icc _)]
  refine tsum_congr fun i ↦ ?_
  congr 1
  have heval := congrArg (Polynomial.eval x) (T_mul ℝ i N)
  rw [Polynomial.eval_comp] at heval
  exact_mod_cast heval.symm

/-- **Fourier cosine composition series of `relu(cos(π N x))` on `ℝ`.** -/
theorem relu_cos_pi_mul_eq_tsum (N : ℕ) (x : ℝ) :
    relu (Real.cos (Real.pi * (N : ℝ) * x)) =
      ∑' i : ℕ, reluChebyshevCoeff i * Real.cos (Real.pi * ((i * N : ℕ) : ℝ) * x) := by
  rw [← (hasSum_reluChebyshevCoeff_mul_cos (Real.pi * (N : ℝ) * x)).tsum_eq]
  exact tsum_congr fun i ↦ by congr 2; push_cast; ring

/-- **Exact Chebyshev coefficients of `x ↦ relu(T_N(x))` for `0 < N`.** -/
theorem chebyshevModeCoeff_relu_comp_eval_T {N : ℕ} (hN : 0 < N) (m : ℕ) :
    chebyshevModeCoeff (fun x ↦ relu ((T ℝ N).eval x)) m =
      if N ∣ m then reluChebyshevCoeff (m / N) else 0 := by
  rw [chebyshevModeCoeff_def, integral_measureT_eq_integral_cos]
  have hpt : ∀ θ : ℝ, relu ((T ℝ N).eval (Real.cos θ)) * (T ℝ m).eval (Real.cos θ) =
      ∑' i : ℕ, reluChebyshevCoeff i * Real.cos (((i * N : ℕ) : ℝ) * θ) * Real.cos ((m : ℝ) * θ) :=
    fun θ ↦ by
      rw [T_real_cos, T_real_cos, Int.cast_natCast, Int.cast_natCast,
        ← (hasSum_reluChebyshevCoeff_mul_cos ((N : ℝ) * θ)).tsum_eq, ← tsum_mul_right]
      exact tsum_congr fun i ↦ by congr 2; congr 1; push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral_tsum_of_norm_le Real.pi_pos.le summable_abs_reluChebyshevCoeff
    (fun i θ ↦ reluChebyshevCoeff i * Real.cos (((i * N : ℕ) : ℝ) * θ) * Real.cos ((m : ℝ) * θ))
    (fun i ↦ (continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).mul
      (Real.continuous_cos.comp (by fun_prop)))
    (fun i θ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |reluChebyshevCoeff i| * |Real.cos (((i * N : ℕ) : ℝ) * θ)| * |Real.cos ((m : ℝ) * θ)|
          ≤ |reluChebyshevCoeff i| * 1 * 1 := by gcongr <;> exact Real.abs_cos_le_one _
        _ = |reluChebyshevCoeff i| := by ring)]
  have hterm : ∀ i : ℕ,
      (∫ θ in (0 : ℝ)..Real.pi,
          reluChebyshevCoeff i * Real.cos (((i * N : ℕ) : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
        if i * N = m then reluChebyshevCoeff i * (if m = 0 then Real.pi else Real.pi / 2) else 0 :=
    fun i ↦ by
      rw [show ∫ θ in (0 : ℝ)..Real.pi,
          reluChebyshevCoeff i * Real.cos (((i * N : ℕ) : ℝ) * θ) * Real.cos ((m : ℝ) * θ) =
          reluChebyshevCoeff i * ∫ x, (T ℝ (i * N : ℕ)).eval x * (T ℝ m).eval x ∂measureT by
        rw [integral_measureT_eq_integral_cos, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by
          rw [T_real_cos, T_real_cos, Int.cast_natCast, Int.cast_natCast]; ring]
      by_cases heq : i * N = m
      · subst heq; simp only [↓reduceIte]
        by_cases hm0 : i * N = 0
        · rw [hm0, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]; simp
        · rw [integral_T_real_mul_self_measureT_of_ne_zero hm0]; simp [hm0]
      · rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne heq]; simp [heq]
  simp_rw [hterm]
  by_cases hdvd : N ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    simp_rw [show ∀ i : ℕ, (i * N = N * q) ↔ i = q from fun i ↦ by
      rw [mul_comm N q]; exact mul_left_inj' hN.ne', tsum_ite_eq]
    simp only [dvd_mul_right N q, ↓reduceIte, Nat.mul_div_right q hN]
    by_cases h0 : N * q = 0 <;> simp only [h0, ↓reduceIte] <;> field_simp [Real.pi_ne_zero]
  · simp only [hdvd, ↓reduceIte]
    simp_rw [show ∀ i : ℕ, (if i * N = m then
      reluChebyshevCoeff i * (if m = 0 then Real.pi else Real.pi / 2) else 0) = 0 from fun i ↦ by
        simp [show i * N ≠ m from fun h ↦ hdvd ⟨i, by linarith⟩], tsum_zero, mul_zero]

/-- **Exact Fourier mode coefficients of `x ↦ relu(cos(π N x))` for `0 < N`.** -/
theorem realFourierModeCoeff_relu_comp_cos {N : ℕ} (hN : 0 < N) (m : ℤ) :
    realFourierModeCoeff (fun x ↦ relu (Real.cos (Real.pi * (N : ℝ) * x))) m =
      if N ∣ m.natAbs then
        if m = 0 then (reluChebyshevCoeff 0 : ℂ)
        else ((reluChebyshevCoeff (m.natAbs / N) / 2 : ℝ) : ℂ)
      else 0 := by
  let gT : ℝ → ℝ := fun y ↦ relu ((T ℝ N).eval y)
  have hcomp : (fun x : ℝ ↦ relu (Real.cos (Real.pi * (N : ℝ) * x))) =
      fun x : ℝ ↦ gT (Real.cos (Real.pi * x)) := by
    ext x; simp only [gT, T_real_cos, Int.cast_natCast]; congr 2; ring
  rw [hcomp, realFourierModeCoeff_comp_cos_pi gT
    (continuous_relu.comp (T ℝ N).continuous).continuousOn m]
  have hcos_abs : ∫ θ in (0 : ℝ)..Real.pi, gT (Real.cos θ) * Real.cos ((m : ℝ) * θ) =
      ∫ x, gT x * (T ℝ m.natAbs).eval x ∂measureT := by
    rw [integral_measureT_eq_integral_cos]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [T_real_cos, Int.cast_natCast]
    rcases Int.natAbs_eq m with hm | hm
    · congr 2; exact congrArg (fun z : ℤ ↦ (z : ℝ) * θ) hm
    · have hm' : (m : ℝ) = -(m.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) hm
      rw [hm', neg_mul, Real.cos_neg]
  have hcheb := chebyshevModeCoeff_relu_comp_eval_T hN m.natAbs
  rw [chebyshevModeCoeff_def] at hcheb; rw [hcos_abs]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Int.natAbs_zero, dvd_zero, ↓reduceIte, Nat.zero_div] at hcheb ⊢
    exact congrArg Complex.ofReal hcheb
  · simp only [Int.natAbs_ne_zero.mpr hm0, ↓reduceIte] at hcheb
    rw [show (1 / Real.pi) * ∫ x, gT x * (T ℝ m.natAbs).eval x ∂measureT =
      ((2 / Real.pi) * ∫ x, gT x * (T ℝ m.natAbs).eval x ∂measureT) / 2 by ring, hcheb]
    by_cases hdvd : N ∣ m.natAbs <;> simp [hdvd, hm0]

end CompositionAndHalfEnergy

end Papers.arxiv_2205_10573
