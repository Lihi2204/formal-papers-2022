module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12250.RoughLowerBoundMain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial Lower Bound for Antisymmetrized Rough Neural Networks

Formalizes the polynomial-decay lower bound (`thm:roughthm`) for explicitly antisymmetrized
two-layer neural networks with generalized rough or rough activation functions under Xavier and He
initializations in Lean with standard Lean axioms.

## Main declarations

* `singleNeuron_rough_poly_lower_bound_typical`: single-neuron `Ω̃(n^{-(1 + 2/d) K})` lower
  bound on the typical well-separated weight locus.
* `rough_activation_poly_lower_bound_typical`: uniform conditional expectation lower bound
  `𝔼_{a|W}[‖𝒜 f_{W,a}‖_𝒩^2] ≥ c_lb n^{-(1 + 2/d) K} (log n)^{-p_lb}` on typical well-separated
  weight matrices.
* `rough_activation_poly_lower_bound`: full high-probability lower bound under Xavier/He
  initialization for polynomially bounded widths.
* `rough_activation_poly_lower_bound_of_isRough`: specialization to rough activations with
  exponent `k > 1` (`K = 2 k - 1`).
* `IsRoughActivation.tailDecay_eq`: exact limsup tail decay exponent `2 * k - 1` for rough
  activations.
* `rough_activation_poly_lower_bound_of_strict`: specialization to strict (`θ ∈ ℝ \ [-1, 1]`)
  generalized rough activations (`def:generalrough`).
* `exists_rough_lower_bound_nonvacuous`: concrete non-vacuity witness using `ReLU` in `d = 1`
  under Xavier initialization (`ctilde = 1`) and width `m(n) = n + 1`.

## Source correspondence

* Section 4 (`thm:roughthm`, `main_jml.tex:490-495`) and Section 8 (`main_jml.tex:994-1045`) of
  `arXiv:2205.12250v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators

/-! ### 1. Threshold Schedule and Asymptotic Tail Helpers -/
section LowerBoundHelpers

private def roughThresholdSched (d n : ℕ) : ℝ :=
  4 * (n : ℝ) ^ (1 + 2 / (d : ℝ)) * Real.log (n : ℝ)

private lemma log_nat_ge_one {n : ℕ} (hn3 : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  rw [← Real.log_exp 1]
  refine Real.log_le_log (Real.exp_pos 1) ?_
  have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  exact le_trans Real.exp_one_lt_d9.le (by linarith)

private lemma weightSep_le_one_of_configNormSq_le_four {n d : ℕ} (hn18 : 18 ≤ n)
    {w : Config n d} (hw : configNormSq w ≤ 4) :
    weightSep w ≤ 1 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ‖w i‖ ^ 2 ≤ 1 / 4
  have hcompl_eq : sᶜ = Finset.univ.filter fun i : Fin n ↦ 1 / 4 < ‖w i‖ ^ 2 := by
    ext i
    simp [s, not_le]
  have hcompl_sum : (sᶜ.card : ℝ) * (1 / 4 : ℝ) ≤ configNormSq w := by
    calc (sᶜ.card : ℝ) * (1 / 4 : ℝ)
        = ∑ _i ∈ sᶜ, (1 / 4 : ℝ) := by simp
      _ ≤ ∑ i ∈ sᶜ, ‖w i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [hcompl_eq, Finset.mem_filter] at hi
          exact hi.2.le
      _ ≤ ∑ i : Fin n, ‖w i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ sᶜ) fun _ _ _ ↦ sq_nonneg _
      _ = configNormSq w := (configNormSq_def w).symm
  have hcompl_card : sᶜ.card ≤ 16 := by
    have h1 : (sᶜ.card : ℝ) ≤ 16 := by linarith
    exact_mod_cast h1
  have hs_gt1 : 1 < s.card := by
    have hadd : s.card + sᶜ.card = n := by simp [Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs_gt1
  have hi_sq : ‖w i‖ ^ 2 ≤ 1 / 4 := (Finset.mem_filter.mp hi).2
  have hj_sq : ‖w j‖ ^ 2 ≤ 1 / 4 := (Finset.mem_filter.mp hj).2
  have hi_norm : ‖w i‖ ≤ 1 / 2 := le_of_sq_le_sq (by linarith) (by norm_num)
  have hj_norm : ‖w j‖ ≤ 1 / 2 := le_of_sq_le_sq (by linarith) (by norm_num)
  calc weightSep w ≤ ‖w i - w j‖ := weightSep_le_norm_sub w hij
    _ ≤ ‖w i‖ + ‖w j‖ := norm_sub_le _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hi_norm hj_norm
    _ = 1 := by norm_num

private lemma threshold_bound_of_typicalSep {n d : ℕ} (hd : 0 < d) (hn18 : 18 ≤ n)
    {w : Config n d} (hw_hi : configNormSq w ≤ 4) (hsep : IsTypicalSep (concreteDelta d) w) :
    (2 / weightSep w) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤
      roughThresholdSched d n := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := log_nat_ge_one hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
  have hδ_pos : 0 < concreteDelta d n := concreteDelta_pos hn2
  have hw_ge : concreteDelta d n ≤ weightSep w := (isTypicalSep_def (concreteDelta d) w).mp hsep
  have hw_pos : 0 < weightSep w := lt_of_lt_of_le hδ_pos hw_ge
  have hw_le1 : weightSep w ≤ 1 := weightSep_le_one_of_configNormSq_le_four hn18 hw_hi
  have hinv_le : (weightSep w)⁻¹ ≤ (concreteDelta d n)⁻¹ := inv_anti₀ hδ_pos hw_ge
  have hinv_ge1 : 1 ≤ (weightSep w)⁻¹ := (one_le_inv₀ hw_pos).mpr hw_le1
  have hlog_inv_nn : 0 ≤ Real.log (weightSep w)⁻¹ := Real.log_nonneg hinv_ge1
  have hlog_inv_le : Real.log (weightSep w)⁻¹ ≤ Real.log (concreteDelta d n)⁻¹ :=
    Real.log_le_log (inv_pos.mpr hw_pos) hinv_le
  have hdiv_le : 2 / weightSep w ≤ 2 / concreteDelta d n :=
    div_le_div_of_nonneg_left zero_le_two hδ_pos hw_ge
  have hδ_inv_eq : (concreteDelta d n)⁻¹ =
      (n : ℝ) ^ (1 / 2 + 2 / (d : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by
    rw [concreteDelta_def]
    split_ifs
    rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg, mul_comm]
  have hlog_δ_inv : Real.log (concreteDelta d n)⁻¹ ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [hδ_inv_eq,
      Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne' (Real.sqrt_pos.mpr hlog_pos).ne',
      Real.log_rpow hn_pos, Real.sqrt_eq_rpow, Real.log_rpow hlog_pos]
    have hlog_log : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    have h2d_le : 2 / (d : ℝ) ≤ 2 := div_le_self zero_le_two hd_ge1
    have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    calc (1 / 2 + 2 / (d : ℝ)) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ))
        ≤ (1 / 2 + 2 / (d : ℝ)) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ) := by gcongr
      _ = (1 + 2 / (d : ℝ)) * Real.log (n : ℝ) := by ring
      _ ≤ 3 * Real.log (n : ℝ) := by gcongr; linarith
      _ ≤ (n : ℝ) * Real.log (n : ℝ) := by gcongr
  have harg_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹ := by
    have h1 : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hn_pos.le hlog_pos.le
    linarith
  have harg_le : (n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹ ≤
      4 * ((n : ℝ) * Real.log (n : ℝ)) := by
    linarith
  have hsqrt_le :
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤
        2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)
        ≤ Real.sqrt (4 * ((n : ℝ) * Real.log (n : ℝ))) := Real.sqrt_le_sqrt harg_le
      _ = Real.sqrt 4 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hn_pos.le]
      _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, Real.sqrt_eq_rpow]
          ring
  have hprod_eq : (2 / concreteDelta d n) *
      (2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ))) = roughThresholdSched d n := by
    rw [div_eq_mul_inv, hδ_inv_eq]
    calc (2 * ((n : ℝ) ^ (1 / 2 + 2 / (d : ℝ)) * Real.sqrt (Real.log (n : ℝ)))) *
          (2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ)))
        = 4 * ((n : ℝ) ^ (1 / 2 + 2 / (d : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) *
            (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by ring
      _ = 4 * (n : ℝ) ^ (1 / 2 + 2 / (d : ℝ) + 1 / 2) * Real.log (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, Real.mul_self_sqrt hlog_pos.le]
      _ = roughThresholdSched d n := by
          rw [roughThresholdSched]
          congr 2
          ring
  calc (2 / weightSep w) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)
      ≤ (2 / concreteDelta d n) *
          (2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul hdiv_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = roughThresholdSched d n := hprod_eq

private lemma tendsto_roughThresholdSched_atTop (d : ℕ) :
    Tendsto (roughThresholdSched d) atTop atTop := by
  have h4n : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h4n
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := log_nat_ge_one hn3
  have hrpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (1 + 2 / (d : ℝ)) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + 2 / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_add_of_nonneg_right (by positivity))
  calc 4 * (n : ℝ) = 4 * (n : ℝ) * 1 := by ring
    _ ≤ 4 * (n : ℝ) ^ (1 + 2 / (d : ℝ)) * Real.log (n : ℝ) := by
        gcongr
    _ = roughThresholdSched d n := rfl

private lemma roughThresholdSched_le_pow_six {d n : ℕ} (hd : 0 < d) (hn3 : 3 ≤ n) :
    roughThresholdSched d n ≤ (n : ℝ) ^ 6 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpow_le : (n : ℝ) ^ (1 + 2 / (d : ℝ)) ≤ (n : ℝ) ^ 3 := by
    have h2d : 2 / (d : ℝ) ≤ 2 := div_le_self zero_le_two hd_ge1
    calc (n : ℝ) ^ (1 + 2 / (d : ℝ)) ≤ (n : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = (n : ℝ) ^ 3 := by norm_cast
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (zero_le_one.trans (log_nat_ge_one hn3))
  calc roughThresholdSched d n
      = 4 * (n : ℝ) ^ (1 + 2 / (d : ℝ)) * Real.log (n : ℝ) := rfl
    _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 * (n : ℝ) := by gcongr
    _ = (n : ℝ) ^ 6 := by ring

private lemma freqTail_roughThresholdSched_ge {d : ℕ} (hd : 0 < d) {τhat : ℝ → ℂ} {K : ℝ}
    (hrough : IsGeneralizedRoughActivation τhat K) :
    ∃ c_tail_lb > (0 : ℝ), ∃ p_lb : ℕ, ∀ᶠ n : ℕ in atTop,
      c_tail_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
        freqTail τhat (roughThresholdSched d n) := by
  rcases (isGeneralizedRoughActivation_def τhat K).mp hrough with
    ⟨hK, _, ⟨c_tail, hc_tail, p_tail, t₀, ht₀, htail_lb⟩, _, _⟩
  let k_ceil : ℕ := Nat.ceil K
  let p_lb : ℕ := k_ceil + p_tail
  let c_tail_lb : ℝ := c_tail * (4 : ℝ) ^ (-K) * (6 : ℝ) ^ (-(p_tail : ℤ))
  have hc_tail_lb : 0 < c_tail_lb := by positivity
  refine ⟨c_tail_lb, hc_tail_lb, p_lb, ?_⟩
  have hT_ev := (tendsto_roughThresholdSched_atTop d).eventually_ge_atTop (max t₀ 3)
  filter_upwards [hT_ev, eventually_ge_atTop 3] with n hT_ge hn3
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := log_nat_ge_one hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
  have hT_ge_t₀ : t₀ ≤ roughThresholdSched d n := le_trans (le_max_left _ _) hT_ge
  have hT_ge3 : (3 : ℝ) ≤ roughThresholdSched d n := le_trans (le_max_right _ _) hT_ge
  have hT_pos : 0 < roughThresholdSched d n := by linarith
  have hlogT_ge1 : 1 ≤ Real.log (roughThresholdSched d n) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
  have hlogT_pos : 0 < Real.log (roughThresholdSched d n) := zero_lt_one.trans_le hlogT_ge1
  have hlogT_le : Real.log (roughThresholdSched d n) ≤ 6 * Real.log (n : ℝ) := by
    calc Real.log (roughThresholdSched d n)
        ≤ Real.log ((n : ℝ) ^ 6) :=
          Real.log_le_log hT_pos (roughThresholdSched_le_pow_six hd hn3)
      _ = 6 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hT_rpow : (roughThresholdSched d n) ^ (-K) =
      (4 : ℝ) ^ (-K) * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-K) := by
    rw [roughThresholdSched,
      Real.mul_rpow (by positivity) hlog_pos.le,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le]
    congr 2
    ring
  have hlog_rpow_ge : (Real.log (n : ℝ)) ^ (-(k_ceil : ℤ)) ≤ (Real.log (n : ℝ)) ^ (-K) := by
    have hk_le : K ≤ (k_ceil : ℝ) := Nat.le_ceil K
    calc (Real.log (n : ℝ)) ^ (-(k_ceil : ℤ))
        = (Real.log (n : ℝ)) ^ (-(k_ceil : ℝ)) := by norm_cast
      _ ≤ (Real.log (n : ℝ)) ^ (-K) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (neg_le_neg hk_le)
  have hlogT_zpow :
      (6 : ℝ) ^ (-(p_tail : ℤ)) * (Real.log (n : ℝ)) ^ (-(p_tail : ℤ)) ≤
        (Real.log (roughThresholdSched d n)) ^ (-(p_tail : ℤ)) := by
    rw [← mul_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hlogT_pos p_tail) (pow_le_pow_left₀ hlogT_pos.le hlogT_le p_tail)
  have hzpow_add :
      (Real.log (n : ℝ)) ^ (-(k_ceil : ℤ)) * (Real.log (n : ℝ)) ^ (-(p_tail : ℤ)) =
        (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) := by
    rw [← zpow_add₀ hlog_pos.ne']
    congr 1
    simp only [p_lb, Nat.cast_add]
    ring
  calc c_tail_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))
      = c_tail * ((4 : ℝ) ^ (-K) * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
          (Real.log (n : ℝ)) ^ (-(k_ceil : ℤ))) *
          ((6 : ℝ) ^ (-(p_tail : ℤ)) * (Real.log (n : ℝ)) ^ (-(p_tail : ℤ))) := by
        rw [← hzpow_add]
        dsimp only [c_tail_lb]
        ring
    _ ≤ c_tail * (roughThresholdSched d n) ^ (-K) *
          (Real.log (roughThresholdSched d n)) ^ (-(p_tail : ℤ)) := by
        rw [hT_rpow]
        have h1 : c_tail * ((4 : ℝ) ^ (-K) * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
            (Real.log (n : ℝ)) ^ (-(k_ceil : ℤ))) ≤
            c_tail * ((4 : ℝ) ^ (-K) * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
              (Real.log (n : ℝ)) ^ (-K)) := by gcongr
        exact mul_le_mul h1 hlogT_zpow (by positivity) (by positivity)
    _ ≤ freqTail τhat (roughThresholdSched d n) := htail_lb _ hT_ge_t₀

private lemma exp_neg_mul_log_le_poly {d : ℕ} {K C_err c_half : ℝ} {p_lb : ℕ}
    (hC_err : 0 < C_err) (hc_half : 0 < c_half) :
    ∀ᶠ n : ℕ in atTop,
      C_err * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) ≤
        c_half * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) := by
  let A : ℝ := (1 + 2 / (d : ℝ)) * K + (p_lb : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ C_err * (n : ℝ) ^ A * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    have h0 := (isLittleO_rpow_exp_pos_mul_atTop (s := A) zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ C_err * (((fun x : ℝ ↦ x ^ A / Real.exp (1 * x)) ∘
        Nat.cast) n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul C_err
    refine hmul.congr fun n ↦ ?_
    simp only [Function.comp_apply, one_mul, div_eq_mul_inv, ← Real.exp_neg]
    ring
  filter_upwards [hlim.eventually (gt_mem_nhds hc_half), eventually_ge_atTop 3] with n hn_lim hn3
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := log_nat_ge_one hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hexp_le : Real.exp (-((n : ℝ) * Real.log (n : ℝ))) ≤ Real.exp (-(n : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hn_pos, hlog_ge1]
  have hlog_zpow : (n : ℝ) ^ (-(p_lb : ℝ)) ≤ (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) := by
    rw [show (-(p_lb : ℝ)) = -((p_lb : ℕ) : ℝ) from rfl, Real.rpow_neg hn_pos.le,
      Real.rpow_natCast, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hlog_pos p_lb) (pow_le_pow_left₀ hlog_pos.le hlog_le p_lb)
  have hprod_le : C_err * Real.exp (-(n : ℝ)) ≤ c_half * (n : ℝ) ^ (-A) := by
    rw [Real.rpow_neg hn_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    linarith [hn_lim]
  have hpoly_le : (n : ℝ) ^ (-A) ≤
      (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) := by
    have hsplit :
        (n : ℝ) ^ (-A) = (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (n : ℝ) ^ (-(p_lb : ℝ)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp only [A]
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hlog_zpow (Real.rpow_nonneg hn_pos.le _)
  calc C_err * Real.exp (-((n : ℝ) * Real.log (n : ℝ)))
      ≤ C_err * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hC_err.le
    _ ≤ c_half * (n : ℝ) ^ (-A) := hprod_le
    _ ≤ c_half * ((n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))) :=
        mul_le_mul_of_nonneg_left hpoly_le hc_half.le
    _ = c_half * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) := by
        ring

end LowerBoundHelpers

/-! ### 2. Polynomial Lower Bound (`thm:roughthm`) and Non-Vacuity -/
section RoughLowerBoundMainResults

/-- Single-neuron lower bound for generalized rough activations on the typical well-separated
weight locus: for all sufficiently large `n`,
`‖𝒜(τ_{w,0})‖_𝒩^2 ≥ c_lb n^{-(1+2/d)K} (log n)^{-p_lb}` uniformly over weights `w` satisfying
`IsTypicalSingleWeight C ctilde w` and `IsTypicalSep (concreteDelta d) w` when
`1 / 2 ≤ ctilde ≤ 2`. -/
theorem singleNeuron_rough_poly_lower_bound_typical {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {K : ℝ} (hrough : IsGeneralizedRoughActivation τhat K)
    {C ctilde : ℝ} (hC : 0 < C) (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2) :
    ∃ c_lb > (0 : ℝ), ∃ p_lb : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ (w : Config n d),
        IsTypicalSingleWeight C ctilde w → IsTypicalSep (concreteDelta d) w →
        c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
          rhoNormSq (gaussEnv d) (antisym (singleNeuron τ w 0)) := by
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with ⟨_, hτhat, hint1, _⟩
  have hct_pos : 0 < ctilde := by linarith
  obtain ⟨c_diag, hc_diag, T₁, _, hquad⟩ :=
    rhoNormSq_singleNeuron_highPass_gaussEnv_ge (d := d) hτhat hint1 hrough
  obtain ⟨C_err, hC_err, hlower_all⟩ :=
    lowerlemma_bound hd hfi horig hrough.2.1 hrough.2.2.2.1 hC hct_pos
  have hlower := hlower_all (half_pos hc_diag)
  obtain ⟨c_tail_lb, hc_tail_lb, p_lb, htail_ev⟩ := freqTail_roughThresholdSched_ge hd hrough
  let c_main : ℝ := (c_diag / 2) * c_tail_lb
  let c_lb : ℝ := c_main / 2
  have hc_main : 0 < c_main := mul_pos (half_pos hc_diag) hc_tail_lb
  have hc_lb : 0 < c_lb := half_pos hc_main
  have herr_ev := exp_neg_mul_log_le_poly (d := d) (K := K) (p_lb := p_lb) hC_err hc_lb
  refine ⟨c_lb, hc_lb, p_lb, ?_⟩
  have hT_ev := (tendsto_roughThresholdSched_atTop d).eventually_ge_atTop T₁
  filter_upwards [hlower, htail_ev, herr_ev, hT_ev, eventually_ge_atTop 18] with
    n hlower_n htail_n herr_n hT_n hn18
  intro w hw_typ hw_sep
  have hw_lo : 1 / 4 ≤ configNormSq w := by linarith [hw_typ.1, hct_lo]
  have hw_hi : configNormSq w ≤ 4 := by linarith [hw_typ.2.1, hct_hi]
  have hw_sep_pos : 0 < weightSep w :=
    lt_of_lt_of_le (concreteDelta_pos (by omega : 2 ≤ n))
      ((isTypicalSep_def (concreteDelta d) w).mp hw_sep)
  have hthresh : (2 / weightSep w) *
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤
      roughThresholdSched d n :=
    threshold_bound_of_typicalSep hd hn18 hw_hi hw_sep
  have hlow_w := hlower_n w 0 hw_typ hw_sep_pos hthresh
  have hquad_w := hquad w hw_lo hw_hi (roughThresholdSched d n) hT_n
  have hfreq_lb :
      c_main * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
        (c_diag / 2) * freqTail τhat (roughThresholdSched d n) := by
    calc c_main * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))
        = (c_diag / 2) * (c_tail_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
            (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))) := by
          dsimp only [c_main]; ring
      _ ≤ (c_diag / 2) * freqTail τhat (roughThresholdSched d n) :=
          mul_le_mul_of_nonneg_left htail_n (by positivity)
  have hsplit : (c_diag / 2) * freqTail τhat (roughThresholdSched d n) ≤
      rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat (roughThresholdSched d n)) w 0) -
        (c_diag / 2) * freqTail τhat (roughThresholdSched d n) := by
    linarith
  calc c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))
      = c_main * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) -
          c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) := by
        dsimp only [c_lb]; ring
    _ ≤ (c_diag / 2) * freqTail τhat (roughThresholdSched d n) -
          C_err * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := sub_le_sub hfreq_lb herr_n
    _ ≤ rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat (roughThresholdSched d n)) w 0) -
          C_err * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) -
          (c_diag / 2) * freqTail τhat (roughThresholdSched d n) := by
        linarith
    _ ≤ rhoNormSq (gaussEnv d) (antisym (singleNeuron τ w 0)) := hlow_w

/-- Uniform conditional expectation lower bound on typical well-separated weight matrices:
for any generalized rough activation `τ` with decay exponent `K`,
`𝔼_{a|W}[‖𝒜 f_{W,a,0}‖_𝒩^2] ≥ c_lb n^{-(1+2/d)K} (log n)^{-p_lb}` uniformly over `m > 0` and
all `W` satisfying `IsTypicalWeightMat C ctilde (concreteDelta d) W`. -/
theorem rough_activation_poly_lower_bound_typical {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {K : ℝ} (hrough : IsGeneralizedRoughActivation τhat K)
    {C ctilde : ℝ} (hC : 0 < C) (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2) :
    ∃ c_lb > (0 : ℝ), ∃ p_lb : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ {m : ℕ}, 0 < m → ∀ (W : Fin m → Config n d),
        IsTypicalWeightMat C ctilde (concreteDelta d) W →
        c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
          ∫ a : Fin m → ℝ,
            rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
              ∂(xavierHeAMeasure m ctilde) := by
  obtain ⟨c₁, hc₁, p_lb, hsingle⟩ :=
    singleNeuron_rough_poly_lower_bound_typical hd hfi horig hrough hC hct_lo hct_hi
  have hct_pos : 0 < ctilde := by linarith
  refine ⟨(ctilde / 2) * c₁, mul_pos (half_pos hct_pos) hc₁, p_lb, ?_⟩
  filter_upwards [hsingle] with n hn m hm W hW
  have hmem : ∀ k : Fin m, MemLp (singleNeuron τ (W k) 0) 2 (prodMeasure (gaussEnv d)) :=
    fun k ↦ memLp_singleNeuron_of_hasFourierInversion_gaussEnv
      ((hasFourierInversion_iff_exists_deg τ τhat).mpr ⟨deg, hfi⟩) (W k) 0
  have hcond := le_condExp_antisym_twoLayerNN_of_forall hm (gaussEnv d) hct_pos.le hW hmem hn
  calc ((ctilde / 2) * c₁) * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
        (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))
      = (ctilde / 2) * (c₁ * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
          (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))) := by ring
    _ ≤ ∫ a : Fin m → ℝ,
          rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a (fun _ ↦ 0)))
            ∂(xavierHeAMeasure m ctilde) := hcond
    _ = ∫ a : Fin m → ℝ,
          rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
            ∂(xavierHeAMeasure m ctilde) := rfl

/-- High-probability polynomial lower bound for generalized rough activations under Xavier or He
initialization (`ctilde ∈ [1/2, 2]`) and polynomially bounded network width `m(n) ≤ C_m n^{C'}`:
with probability tending to `1` over `W`,
`𝔼_{a|W}[‖𝒜 f_{W,a,0}‖_𝒩^2] ≥ c_lb n^{-(1+2/d)K} (log n)^{-p_lb}`. -/
theorem rough_activation_poly_lower_bound {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {K : ℝ} (hrough : IsGeneralizedRoughActivation τhat K)
    {ctilde : ℝ} (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2)
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C') :
    ∃ (C_typ c_lb : ℝ) (p_lb : ℕ), 1 < C_typ ∧ 0 < c_lb ∧
      Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
        {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ W : Fin (m n) → Config n d,
          IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
          c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
            ∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                ∂(xavierHeAMeasure (m n) ctilde) := by
  have hct_pos : 0 < ctilde := by linarith
  obtain ⟨C_typ, hC_typ, htend⟩ :=
    exists_const_tendsto_measureReal_isTypicalWeightMat hd hct_pos C'
  obtain ⟨c_lb, hc_lb, p_lb, hbound⟩ :=
    rough_activation_poly_lower_bound_typical hd hfi horig hrough
      (zero_lt_one.trans hC_typ) hct_lo hct_hi
  refine ⟨C_typ, c_lb, p_lb, hC_typ, hc_lb, htend m hm_poly, ?_⟩
  filter_upwards [hbound] with n hn W hW
  exact hn (hm_pos n) W hW

/-- High-probability polynomial lower bound for rough activations `IsRoughActivation τhat k`
(`k > 1`), yielding tail decay exponent `K = 2 * k - 1`. -/
theorem rough_activation_poly_lower_bound_of_isRough {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {k : ℝ} (hrough : IsRoughActivation τhat k)
    (hint2 : ∀ t > 0, IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|})
    {ctilde : ℝ} (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2)
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C') :
    ∃ (C_typ c_lb : ℝ) (p_lb : ℕ), 1 < C_typ ∧ 0 < c_lb ∧
      Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
        {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ W : Fin (m n) → Config n d,
          IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
          c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * (2 * k - 1))) *
              (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
            ∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                ∂(xavierHeAMeasure (m n) ctilde) := by
  have hmeas : Measurable τhat := ((hasFourierInversionDeg_def τ τhat deg).mp hfi).2.1
  exact rough_activation_poly_lower_bound hd hfi horig
    (hrough.isGeneralizedRoughActivation hmeas hint2) hct_lo hct_hi hm_pos hm_poly

/-- Any rough activation `IsRoughActivation τhat k` (`k > 1`) with `L^2` integrable tails has
Fourier tail decay exponent `tailDecay τhat = 2 * k - 1` (`def:smoothrough`, `main_jml.tex:456`).
-/
theorem IsRoughActivation.tailDecay_eq {τhat : ℝ → ℂ} {k : ℝ}
    (hrough : IsRoughActivation τhat k) (hmeas : Measurable τhat)
    (hint : ∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|}) :
    tailDecay τhat = ((2 * k - 1 : ℝ) : EReal) :=
  (hrough.isGeneralizedRoughActivation hmeas hint).tailDecay_eq

/-- High-probability polynomial lower bound for literal-threshold generalized rough activations
`IsStrictGeneralizedRoughActivation τhat K` (`def:generalrough`, `θ ∈ ℝ \ [-1, 1]`). -/
theorem rough_activation_poly_lower_bound_of_strict {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {K : ℝ} (hrough : IsStrictGeneralizedRoughActivation τhat K)
    {ctilde : ℝ} (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2)
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C') :
    ∃ (C_typ c_lb : ℝ) (p_lb : ℕ), 1 < C_typ ∧ 0 < c_lb ∧
      Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
        {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ W : Fin (m n) → Config n d,
          IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
          c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
            ∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                ∂(xavierHeAMeasure (m n) ctilde) :=
  rough_activation_poly_lower_bound hd hfi horig hrough.isGeneralizedRoughActivation
    hct_lo hct_hi hm_pos hm_poly

/-- Non-vacuity witness for the rough polynomial lower bound using `reluAct` (`K = 3`) in
dimension `d = 1` under Xavier initialization (`ctilde = 1`) and width `m(n) = n + 1`:
asymptotically the typical well-separated locus has positive probability and is nonempty, and every
weight matrix on it satisfies a strictly positive `Ω̃(n^{-9})` lower bound. -/
theorem exists_rough_lower_bound_nonvacuous :
    ∃ (C_typ c_lb : ℝ) (p_lb : ℕ), 1 < C_typ ∧ 0 < c_lb ∧
      Tendsto (fun n ↦ (xavierHeWMeasure (n + 1) n 1 1).real
        {W | IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < (xavierHeWMeasure (n + 1) n 1 1).real
            {W | IsTypicalWeightMat C_typ 1 (concreteDelta 1) W} ∧
          {W : Fin (n + 1) → Config n 1 |
            IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}.Nonempty ∧
          ∀ W : Fin (n + 1) → Config n 1,
            IsTypicalWeightMat C_typ 1 (concreteDelta 1) W →
            0 < c_lb * (n : ℝ) ^ (-(9 : ℝ)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ∧
            c_lb * (n : ℝ) ^ (-(9 : ℝ)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
              ∫ a : Fin (n + 1) → ℝ,
                rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
                  ∂(xavierHeAMeasure (n + 1) 1) := by
  have hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, ((n + 1 : ℕ) : ℝ) ≤ C_m * (n : ℝ) ^ (1 : ℝ) := by
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Real.rpow_one]
    push_cast
    linarith
  obtain ⟨C_typ, c_lb, p_lb, hC_typ, hc_lb, htend, hbound⟩ :=
    rough_activation_poly_lower_bound (d := 1) (deg := 1) Nat.one_pos
      hasFourierInversionDeg_reluAct hasPolyOriginBound_reluHat
      isGeneralizedRoughActivation_reluHat (ctilde := 1) (by norm_num) (by norm_num)
      (m := fun n ↦ n + 1) (fun n ↦ Nat.succ_pos n) hm_poly
  refine ⟨C_typ, c_lb, p_lb, hC_typ, hc_lb, htend, ?_⟩
  have hexp_eq : -((1 + 2 / ((1 : ℕ) : ℝ)) * (3 : ℝ)) = -(9 : ℝ) := by norm_num
  filter_upwards [htend.eventually (lt_mem_nhds zero_lt_one), hbound, eventually_ge_atTop 2] with
    n hpos_prob hn_bound hn2
  have hne : {W : Fin (n + 1) → Config n 1 |
      IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measureReal_empty] at hpos_prob
    exact lt_irrefl 0 hpos_prob
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  refine ⟨hpos_prob, hne, fun W hW ↦ ⟨by positivity, ?_⟩⟩
  rw [← hexp_eq]
  exact hn_bound W hW

end RoughLowerBoundMainResults

end Papers.arxiv_2205_12250

end
