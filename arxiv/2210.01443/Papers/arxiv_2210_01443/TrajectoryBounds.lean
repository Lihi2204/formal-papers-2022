module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.GeneralConvergenceHelpers
public import Papers.arxiv_2210_01443.InteractionGradient
public import Papers.arxiv_2210_01443.OuterRidgeBridges

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gradient Descent Trajectory Bounds on the Good Event

Asymptotic local-ball gradient-descent trajectory invariants (`‖w^{(k)} - w^{(0)}‖ ≤ 0.72 log n`,
coordinate containment in `W_n`, `log n`-radius tracking of target slices, and one-step smooth
descent) for both parallel (`regEmpRisk`) and interaction (`interactionRegEmpRisk`) deep neural
networks under standard Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `abs_deriv_sigmoid_sub_le`
* `eventually_pl_contraction_le_inv`
* `gdIter_good_event_bounds_parallel`
* `gdIter_good_event_bounds_interaction`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}`
  (lines 1513–1550, 1749–2010) and `\label{se3sub3}` (lines 850–914).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter Metric Set Topology WithLp

section TrajectoryBounds

/-- Global `1`-Lipschitz continuity of `deriv Real.sigmoid`. -/
theorem abs_deriv_sigmoid_sub_le (s t : ℝ) :
    |deriv Real.sigmoid s - deriv Real.sigmoid t| ≤ 1 * |s - t| := by
  have hdiff : Differentiable ℝ (deriv Real.sigmoid) := by
    rw [show deriv Real.sigmoid = fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) from
      funext deriv_sigmoid_apply]
    exact (contDiff_sigmoid_top.differentiable (by simp)).mul
      ((differentiable_const 1).sub (contDiff_sigmoid_top.differentiable (by simp)))
  have hbd : ∀ x : ℝ, ‖deriv (deriv Real.sigmoid) x‖₊ ≤ (1 : NNReal) := fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      show deriv (deriv Real.sigmoid) x = iteratedDeriv 2 Real.sigmoid x by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact abs_iteratedDeriv_two_sigmoid_le_one x
  have hlip := (lipschitzWith_of_nnNorm_deriv_le hdiff hbd).dist_le_mul s t
  simpa [Real.dist_eq, NNReal.coe_one] using hlip

/-- Exponential PL contraction decay `(1 - 2 * c3 / L_n) ^ t_n ≤ 1 / n` for all sufficiently
large `n` when `0 < c3`, `0 < c6`, `1 ≤ 2 * c3 * c6`, `t_n = ⌈c6 * L_n * log n⌉₊`, and `L_n → ∞`.
-/
theorem eventually_pl_contraction_le_inv {c3 c6 : ℝ} (hc3 : 0 < c3) (hc6 : 0 < c6)
    (hc36 : 1 ≤ 2 * c3 * c6) {L_n : ℕ → ℝ} {t_n : ℕ → ℕ}
    (hL_pos : ∀ᶠ n : ℕ in atTop, 2 * c3 ≤ L_n n)
    (ht_eq : ∀ n, 1 ≤ n → t_n n = Nat.ceil (c6 * L_n n * Real.log n)) :
    ∀ᶠ n : ℕ in atTop, (1 - 2 * c3 / L_n n) ^ t_n n ≤ 1 / (n : ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 / c6 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / c6)
  filter_upwards [hL_pos, hlog, eventually_ge_atTop 2] with n hL hlog_n hn2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hL_pos_n : 0 < L_n n := lt_of_lt_of_le (by positivity) hL
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hq_nn : 0 ≤ 1 - 2 * c3 / L_n n := sub_nonneg.mpr ((div_le_one hL_pos_n).mpr hL)
  have ht_ge : c6 * L_n n * Real.log n ≤ (t_n n : ℝ) := by
    rw [ht_eq n hn1]; exact Nat.le_ceil _
  have hexp_le : Real.log n ≤ 2 * c3 / L_n n * (t_n n : ℝ) := by
    have h1 : (2 * c3 * c6) * Real.log n ≤ 2 * c3 / L_n n * (t_n n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left ht_ge (by positivity : 0 ≤ 2 * c3 / L_n n)
      refine le_trans (le_of_eq ?_) hmul
      field_simp [hL_pos_n.ne']
    exact (le_mul_of_one_le_left hlog_pos.le hc36).trans h1
  have hbase : 1 - 2 * c3 / L_n n ≤ Real.exp (-(2 * c3 / L_n n)) := by
    linarith [Real.add_one_le_exp (-(2 * c3 / L_n n))]
  calc (1 - 2 * c3 / L_n n) ^ t_n n
      ≤ (Real.exp (-(2 * c3 / L_n n))) ^ t_n n := pow_le_pow_left₀ hq_nn hbase (t_n n)
    _ = Real.exp (-(2 * c3 / L_n n * (t_n n : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log n) := Real.exp_le_exp.mpr (neg_le_neg hexp_le)
    _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]

private lemma eventually_log_ge_threshold (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M

private lemma real_sqrt_zero_five_one_le : Real.sqrt (0.51 : ℝ) ≤ 0.72 := by
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma gdIter_drift_of_local_ball {ι : Type*} [Fintype ι] {F : EuclideanSpace ℝ ι → ℝ}
    {L_n : ℝ} {t_n : ℕ} {w0 : EuclideanSpace ℝ ι} {R_log : ℝ}
    (hF_nonneg : ∀ a, 0 ≤ F a) (hF_diff : Differentiable ℝ F) (hL_pos : 0 < L_n)
    (hR1 : Real.sqrt (2 * (t_n : ℝ) * max (F w0) 1 / L_n) ≤ R_log)
    (hgrad_ball : ∀ a : EuclideanSpace ℝ ι,
      ‖a - w0‖ ≤ Real.sqrt (2 * (t_n : ℝ) * max (F w0) 1 / L_n) →
      ‖gradient F a‖ ≤ Real.sqrt (2 * (t_n : ℝ) * L_n * max (F w0) 1))
    (hlip_ball : ∀ a b : EuclideanSpace ℝ ι,
      ‖a - w0‖ ≤ Real.sqrt (8 * ((t_n : ℝ) / L_n) * max (F w0) 1) →
      ‖b - w0‖ ≤ Real.sqrt (8 * ((t_n : ℝ) / L_n) * max (F w0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L_n * ‖a - b‖) :
    (∀ k ≤ t_n, ‖gdIter F (1 / L_n) w0 k - w0‖ ≤ R_log) ∧
      (∀ s < t_n, F (gdIter F (1 / L_n) w0 (s + 1)) ≤
        F (gdIter F (1 / L_n) w0 s) -
          (1 / (2 * L_n)) * ‖gradient F (gdIter F (1 / L_n) w0 s)‖ ^ 2) := by
  obtain ⟨hdrift, _, hdesc⟩ := gdIter_local_ball_le1 hF_nonneg hF_diff hL_pos hgrad_ball hlip_ball
  refine ⟨fun k hk ↦ ?_, hdesc⟩
  have hk_le : (k : ℝ) ≤ (t_n : ℝ) := Nat.cast_le.mpr hk
  have hsub_le : F w0 - F (gdIter F (1 / L_n) w0 k) ≤ max (F w0) 1 :=
    (sub_le_self (F w0) (hF_nonneg _)).trans (le_max_left _ _)
  have hnn : 0 ≤ F w0 - F (gdIter F (1 / L_n) w0 k) := by
    by_contra! hneg
    by_cases hk0 : k = 0
    · subst hk0; simp at hneg
    · have h0 := hdrift k hk
      have harg_neg : 2 * (k : ℝ) / L_n * (F w0 - F (gdIter F (1 / L_n) w0 k)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      have hs0 : Real.sqrt (2 * (k : ℝ) / L_n * (F w0 - F (gdIter F (1 / L_n) w0 k))) = 0 :=
        Real.sqrt_eq_zero_of_nonpos harg_neg
      rw [hs0, norm_le_zero_iff, sub_eq_zero] at h0
      rw [h0, sub_self] at hneg
      exact (lt_irrefl (0 : ℝ)) hneg
  refine (hdrift k hk).trans ((Real.sqrt_le_sqrt ?_).trans hR1)
  have h1 : 2 * (k : ℝ) / L_n * (F w0 - F (gdIter F (1 / L_n) w0 k)) ≤
      2 * (t_n : ℝ) / L_n * max (F w0) 1 :=
    mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le zero_le_two) hL_pos.le)
      hsub_le hnn (by positivity)
  exact h1.trans_eq (by ring)

private lemma trajectory_threshold_props {L n K_n : ℕ} {c1 c4 c6 L_n C_2 C_3 : ℝ} {t_n : ℕ}
    (hc1 : 0 < c1) (hc4 : 0 < c4) (hc6 : 0 < c6) (hC2 : 0 < C_2) (hC3 : 0 < C_3)
    (hKn : 1 ≤ K_n)
    (hL_lb : Real.log n ^ (10 * L + 10) * (K_n : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n)
    (ht_eq : t_n = Nat.ceil (c6 * L_n * Real.log n))
    (hlog_M : max (max 3 (max (1 / c4) (1 / c6)))
      (max (max c4 (1.01 * c6))
        (max ((100 / c6) ^ ((1 : ℝ) / 11))
          (max ((C_2 / Real.sqrt 2) ^ ((1 : ℝ) / 8)) (C_3 ^ ((1 : ℝ) / 6))))) ≤ Real.log n) :
    3 ≤ Real.log n ∧ 0 < Real.log n ∧ 1 ≤ Real.log n ∧
      1 ≤ c4 * Real.log n ∧ c4 ≤ Real.log n ∧ 1.01 * c6 ≤ Real.log n ∧
      0 < L_n ∧ L_n ≤ (t_n : ℝ) ∧ 1 ≤ t_n ∧ (t_n : ℝ) ≤ 1.01 * c6 * L_n * Real.log n ∧
      1 ≤ (c1 + 1) * Real.log n ^ 2 ∧ C_2 ≤ Real.sqrt 2 * Real.log n ^ 8 ∧
      C_3 ≤ Real.log n ^ 6 ∧ 1.5 * Real.log n ≤ Real.log n ^ 2 ∧
      0.72 * Real.log n ≤ Real.log n ^ 2 := by
  have hK1 : (1 : ℝ) ≤ (K_n : ℝ) := Nat.one_le_cast.mpr hKn
  have hK32 : (1 : ℝ) ≤ (K_n : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hK1 (by norm_num)
  have hlog3 : 3 ≤ Real.log n := (le_max_left _ _).trans ((le_max_left _ _).trans hlog_M)
  have hlog1 : 1 ≤ Real.log n := by linarith only [hlog3]
  have hlog_pos : 0 < Real.log n := by linarith only [hlog3]
  have hlog_c4 : 1 ≤ c4 * Real.log n :=
    (div_le_iff₀' hc4).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hlog_M)))
  have hc4_log : c4 ≤ Real.log n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hlog_M))
  have hlog_c6 : 1 ≤ c6 * Real.log n :=
    (div_le_iff₀' hc6).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hlog_M)))
  have h101_c6 : 1.01 * c6 ≤ Real.log n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hlog_M))
  have hL_ge_log : Real.log n ^ (10 * L + 10) ≤ L_n :=
    (le_mul_of_one_le_right (pow_nonneg hlog_pos.le _) hK32).trans hL_lb
  have hL_pos : 0 < L_n := lt_of_lt_of_le (pow_pos hlog_pos _) hL_ge_log
  have h100_c6 : 100 / c6 ≤ Real.log n ^ 11 := by
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hlog_M))
    have hpow := pow_le_pow_left₀ (by positivity) h1 11
    rwa [← Real.rpow_natCast _ 11, ← Real.rpow_mul (by positivity),
      show (1 / 11 : ℝ) * ((11 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have ht_le_101 : (t_n : ℝ) ≤ 1.01 * c6 * L_n * Real.log n := by
    have hL_log_10 : Real.log n ^ 10 ≤ L_n :=
      (pow_le_pow_right₀ hlog1 (by omega : 10 ≤ 10 * L + 10)).trans hL_ge_log
    have h100_le : 100 ≤ c6 * L_n * Real.log n := by
      have hmul : (100 / c6) * c6 ≤ Real.log n ^ 11 * c6 :=
        mul_le_mul_of_nonneg_right h100_c6 hc6.le
      rw [div_mul_cancel₀ _ hc6.ne'] at hmul
      calc (100 : ℝ) ≤ Real.log n ^ 11 * c6 := hmul
        _ = c6 * Real.log n ^ 10 * Real.log n := by ring
        _ ≤ c6 * L_n * Real.log n := by gcongr
    have hceil_lt : (t_n : ℝ) < c6 * L_n * Real.log n + 1 := by
      rw [ht_eq]; exact Nat.ceil_lt_add_one (by positivity)
    linarith only [h100_le, hceil_lt]
  have hL_le_t : L_n ≤ (t_n : ℝ) := by
    rw [ht_eq]
    have h1 : L_n ≤ c6 * L_n * Real.log n :=
      (le_mul_of_one_le_right hL_pos.le hlog_c6).trans_eq (by ring)
    exact h1.trans (Nat.le_ceil _)
  have ht1 : 1 ≤ t_n := by
    have htR : (1 : ℝ) ≤ (t_n : ℝ) :=
      (pow_le_pow_right₀ hlog1 (by omega : 0 ≤ 10 * L + 10)).trans (hL_ge_log.trans hL_le_t)
    exact_mod_cast htR
  have hB1 : 1 ≤ (c1 + 1) * Real.log n ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hc1]) (one_le_pow₀ hlog1)
  have hC2_bd : C_2 ≤ Real.sqrt 2 * Real.log n ^ 8 := by
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_M)))
    have hpow := pow_le_pow_left₀ (by positivity) h1 8
    rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity),
      show (1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    exact (div_le_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mp hpow
  have hC3_bd : C_3 ≤ Real.log n ^ 6 := by
    have h1 := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_M)))
    have hpow := pow_le_pow_left₀ (by positivity) h1 6
    rwa [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity),
      show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have h15_log : 1.5 * Real.log n ≤ Real.log n ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hlog3]) hlog_pos.le).trans_eq (sq _).symm
  have h072_log : 0.72 * Real.log n ≤ Real.log n ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hlog3]) hlog_pos.le).trans_eq (sq _).symm
  exact ⟨hlog3, hlog_pos, hlog1, hlog_c4, hc4_log, h101_c6, hL_pos, hL_le_t, ht1, ht_le_101,
    hB1, hC2_bd, hC3_bd, h15_log, h072_log⟩

private lemma radii_bounds_of_fw0_le {c4 c6 L_n F0 : ℝ} {t_n n : ℕ}
    (hc6 : 0 ≤ c6) (hc46 : 4 * c4 * c6 ≤ 1) (hL_pos : 0 < L_n) (hlog_pos : 0 < Real.log n)
    (hlog_c4 : 1 ≤ c4 * Real.log n) (ht_le : (t_n : ℝ) ≤ 1.01 * c6 * L_n * Real.log n)
    (hF0 : F0 ≤ c4 * Real.log n) :
    Real.sqrt (2 * (t_n : ℝ) * max F0 1 / L_n) ≤ 0.72 * Real.log n ∧
      Real.sqrt (8 * ((t_n : ℝ) / L_n) * max F0 1) ≤ 1.5 * Real.log n := by
  have hmax_le : max F0 1 ≤ c4 * Real.log n := max_le hF0 hlog_c4
  have htdiv : (t_n : ℝ) / L_n ≤ 1.01 * c6 * Real.log n :=
    (div_le_iff₀ hL_pos).mpr (ht_le.trans_eq (by ring))
  have hR1_sq : 2 * (t_n : ℝ) * max F0 1 / L_n ≤ 0.51 * Real.log n ^ 2 := by
    calc 2 * (t_n : ℝ) * max F0 1 / L_n = 2 * ((t_n : ℝ) / L_n) * max F0 1 := by ring
      _ ≤ 2 * (1.01 * c6 * Real.log n) * (c4 * Real.log n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htdiv zero_le_two) hmax_le
            (le_trans zero_le_one (le_max_right _ _)) (by positivity)
      _ = (2.02 * (4 * c4 * c6) / 4) * Real.log n ^ 2 := by ring
      _ ≤ (2.02 * 1 / 4) * Real.log n ^ 2 := by gcongr
      _ ≤ 0.51 * Real.log n ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hR1 : Real.sqrt (2 * (t_n : ℝ) * max F0 1 / L_n) ≤ 0.72 * Real.log n := by
    calc Real.sqrt (2 * (t_n : ℝ) * max F0 1 / L_n)
        ≤ Real.sqrt (0.51 * Real.log n ^ 2) := Real.sqrt_le_sqrt hR1_sq
      _ = Real.sqrt 0.51 * Real.log n := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hlog_pos.le]
      _ ≤ 0.72 * Real.log n :=
          mul_le_mul_of_nonneg_right real_sqrt_zero_five_one_le hlog_pos.le
  have hR2 : Real.sqrt (8 * ((t_n : ℝ) / L_n) * max F0 1) ≤ 1.5 * Real.log n := by
    have h8 : 8 * ((t_n : ℝ) / L_n) * max F0 1 =
        2 ^ 2 * (2 * (t_n : ℝ) * max F0 1 / L_n) := by ring
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    linarith only [hR1, hlog_pos]
  exact ⟨hR1, hR2⟩

private lemma coef_grad_ball_le {c10 c1 : ℝ} {L K_n : ℕ} {L_n C_2 α_X : ℝ} {t_n n : ℕ}
    (hL_pos : 0 < L_n) (hlog1 : 1 ≤ Real.log n)
    (hC2_eq : C_2 = c10 * (c1 + 1) ^ (2 * L) * (1.5 : ℝ) ^ 2 * α_X ^ 2)
    (hC2_bd : C_2 ≤ Real.sqrt 2 * Real.log n ^ 8)
    (hL_lb : Real.log n ^ (10 * L + 10) * (K_n : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n) (F0 : ℝ) :
    c10 * (K_n : ℝ) ^ ((3 : ℝ) / 2) * ((c1 + 1) * Real.log n ^ 2) ^ (2 * L) *
        (1.5 * Real.log n) ^ 2 * α_X ^ 2 *
        Real.sqrt ((t_n : ℝ) / L_n * max F0 1) ≤
      Real.sqrt (2 * (t_n : ℝ) * L_n * max F0 1) := by
  have hlog_exp : Real.log n ^ 8 * Real.log n ^ (4 * L + 2) ≤ Real.log n ^ (10 * L + 10) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hlog1 (by omega)
  have hcoef_le : c10 * (K_n : ℝ) ^ ((3 : ℝ) / 2) * ((c1 + 1) * Real.log n ^ 2) ^ (2 * L) *
      (1.5 * Real.log n) ^ 2 * α_X ^ 2 ≤ Real.sqrt 2 * L_n := by
    calc c10 * (K_n : ℝ) ^ ((3 : ℝ) / 2) * ((c1 + 1) * Real.log n ^ 2) ^ (2 * L) *
          (1.5 * Real.log n) ^ 2 * α_X ^ 2
        = C_2 * Real.log n ^ (4 * L + 2) * (K_n : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [hC2_eq, mul_pow, mul_pow, ← pow_mul (Real.log n) 2 (2 * L)]; ring
      _ ≤ (Real.sqrt 2 * Real.log n ^ 8) * Real.log n ^ (4 * L + 2) *
            (K_n : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
      _ = Real.sqrt 2 * ((Real.log n ^ 8 * Real.log n ^ (4 * L + 2)) *
            (K_n : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ Real.sqrt 2 * (Real.log n ^ (10 * L + 10) * (K_n : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr
      _ ≤ Real.sqrt 2 * L_n := mul_le_mul_of_nonneg_left hL_lb (Real.sqrt_nonneg _)
  have hrhs_eq : Real.sqrt 2 * L_n * Real.sqrt ((t_n : ℝ) / L_n * max F0 1) =
      Real.sqrt (2 * (t_n : ℝ) * L_n * max F0 1) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hL_pos.ne']
  exact (mul_le_mul_of_nonneg_right hcoef_le (Real.sqrt_nonneg _)).trans_eq hrhs_eq

private lemma coef_lip_ball_le {c11 c1 c4 c6 : ℝ} {L K_n : ℕ} {L_n C_3 α_X : ℝ} {t_n n : ℕ}
    (hc1 : 0 ≤ c1) (hc11 : 0 ≤ c11) (hα : 0 ≤ α_X)
    (hc4_log : c4 ≤ Real.log n) (h101_c6 : 1.01 * c6 ≤ Real.log n)
    (hL_pos : 0 < L_n) (hlog1 : 1 ≤ Real.log n) (hlog_pos : 0 < Real.log n)
    (hB1 : 1 ≤ (c1 + 1) * Real.log n ^ 2)
    (ht_le : (t_n : ℝ) ≤ 1.01 * c6 * L_n * Real.log n)
    (hC3_eq : C_3 = c11 * (1.5 : ℝ) ^ 2 * (c1 + 1) ^ (3 * L) * α_X ^ 3)
    (hC3_bd : C_3 ≤ Real.log n ^ 6)
    (hL_lb : Real.log n ^ (10 * L + 10) * (K_n : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n)
    {F0 : ℝ} (hF0 : F0 ≤ c4 * Real.log n) :
    c11 * max (Real.sqrt F0) 1 * (1.5 * Real.log n) ^ 2 *
        ((c1 + 1) * Real.log n ^ 2) ^ (3 * L - 1) * α_X ^ 3 *
        (K_n : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ((t_n : ℝ) / L_n) ≤ L_n := by
  have hsqrt_F : max (Real.sqrt F0) 1 ≤ Real.log n := by
    refine max_le ?_ hlog1
    have h1 : F0 ≤ Real.log n ^ 2 :=
      hF0.trans ((mul_le_mul_of_nonneg_right hc4_log hlog_pos.le).trans_eq (sq _).symm)
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hlog_pos.le)
  have hsqrt_t : Real.sqrt ((t_n : ℝ) / L_n) ≤ Real.log n := by
    have htdiv : (t_n : ℝ) / L_n ≤ 1.01 * c6 * Real.log n :=
      (div_le_iff₀ hL_pos).mpr (ht_le.trans_eq (by ring))
    have h1 : (t_n : ℝ) / L_n ≤ Real.log n ^ 2 :=
      htdiv.trans ((mul_le_mul_of_nonneg_right h101_c6 hlog_pos.le).trans_eq (sq _).symm)
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hlog_pos.le)
  have hBn_pow : ((c1 + 1) * Real.log n ^ 2) ^ (3 * L - 1) ≤
      ((c1 + 1) * Real.log n ^ 2) ^ (3 * L) := pow_le_pow_right₀ hB1 (by omega)
  have hlog_exp : Real.log n ^ 6 * Real.log n ^ (6 * L + 4) ≤ Real.log n ^ (10 * L + 10) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hlog1 (by omega)
  calc c11 * max (Real.sqrt F0) 1 * (1.5 * Real.log n) ^ 2 *
        ((c1 + 1) * Real.log n ^ 2) ^ (3 * L - 1) * α_X ^ 3 *
        (K_n : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ((t_n : ℝ) / L_n)
      ≤ c11 * Real.log n * (1.5 * Real.log n) ^ 2 *
          ((c1 + 1) * Real.log n ^ 2) ^ (3 * L) * α_X ^ 3 *
          (K_n : ℝ) ^ ((3 : ℝ) / 2) * Real.log n := by gcongr
    _ = C_3 * Real.log n ^ (6 * L + 4) * (K_n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [hC3_eq, mul_pow, mul_pow, ← pow_mul (Real.log n) 2 (3 * L)]; ring
    _ ≤ Real.log n ^ 6 * Real.log n ^ (6 * L + 4) * (K_n : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
    _ ≤ Real.log n ^ (10 * L + 10) * (K_n : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
    _ ≤ L_n := hL_lb

/-- Good-event gradient-descent trajectory invariants for `regEmpRisk Real.sigmoid c3 X Y`:
for all sufficiently large `n`, whenever `w0` satisfies the initialization magnitude bounds,
`|X i j| ≤ α_X`, and `n⁻¹ ∑ Y_i^2 ≤ c4 * log n`, the GD trajectory stays within `0.72 log n`
of `w0` (so all weights lie in `W_n` and every good initial slice remains within `log n` of its
target) and satisfies one-step descent `F(w^{(s+1)}) ≤ F(w^{(s)}) - (2 L_n)⁻¹ ‖∇F(w^{(s)})‖^2`.
-/
theorem gdIter_good_event_bounds_parallel (d r L : ℕ) {c1 c2 c3 c4 c5 c6 tau α_X : ℝ}
    (hc1 : 0 < c1) (hc3 : 0 < c3) (hc4 : 0 < c4) (hc6 : 0 < c6)
    (htau : 0 ≤ tau) (hhyper : SatisfiesHyperparamCond c3 c4 c5 c6) (hα : 1 ≤ α_X)
    {K_n : ℕ → ℕ} {L_n : ℕ → ℝ} {t_n : ℕ → ℕ}
    (hK_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ K_n n)
    (hL_lb : ∀ n : ℕ, 1 ≤ n →
      Real.log n ^ (10 * L + 10) * (K_n n : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n n)
    (ht_eq : ∀ n, 1 ≤ n → t_n n = Nat.ceil (c6 * L_n n * Real.log n)) :
    ∀ᶠ n : ℕ in atTop,
      0 < L_n n ∧ L_n n ≤ (t_n n : ℝ) ∧ 1 ≤ t_n n ∧
      (∀ (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
        (w0 : ParallelDNNWeights (K_n n) d r L),
        (∀ i j, |X i j| ≤ α_X) →
        (∀ k, w0 (.outer k) = 0) →
        (∀ l k i j, |w0 (.hidden l k i j)| ≤ c1 * Real.log n ^ 2) →
        (∀ k i j, |w0 (.input k i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) →
        (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i) ^ 2 ≤ c4 * Real.log n →
        let F := regEmpRisk Real.sigmoid c3 X Y
        let w : ℕ → ParallelDNNWeights (K_n n) d r L := gdIter F (1 / L_n n) w0
        (∀ k ≤ t_n n, ‖w k - w0‖ ≤ 0.72 * Real.log n) ∧
        (∀ k ≤ t_n n,
          (∀ j : Fin (K_n n), |w k (.outer j)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
          (∀ (l : Fin (L - 1)) (j : Fin (K_n n)) (i : Fin r) (t : Fin (r + 1)),
            |w k (.hidden l j i t)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
          (∀ (j : Fin (K_n n)) (i : Fin r) (t : Fin (d + 1)),
            |w k (.input j i t)| ≤ (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)) ∧
        (∀ s < t_n n, F (w (s + 1)) ≤ F (w s) - (1 / (2 * L_n n)) * ‖gradient F (w s)‖ ^ 2)) := by
  have hM0 : ∀ t : ℝ, |Real.sigmoid t| ≤ 1 := abs_sigmoid_le_one
  have hdiff_sig : Differentiable ℝ Real.sigmoid := contDiff_sigmoid_top.differentiable (by simp)
  have hM1 : ∀ t : ℝ, |deriv Real.sigmoid t| ≤ 1 := abs_deriv_sigmoid_le_one
  obtain ⟨c10, hc10, hle2⟩ :=
    exists_const_norm_gradient_regEmpRisk_le_of_norm_sq ⟨1, hM0⟩ hdiff_sig ⟨1, hM1⟩ d r L hc3.le
  obtain ⟨c11, hc11, hle3⟩ :=
    exists_const_norm_gradient_regEmpRisk_sub_le ⟨1, hM0⟩ hdiff_sig ⟨1, hM1⟩
      ⟨1, abs_deriv_sigmoid_sub_le⟩ d r L hc3.le
  let C_2 : ℝ := c10 * (c1 + 1) ^ (2 * L) * (1.5 : ℝ) ^ 2 * α_X ^ 2
  let C_3 : ℝ := c11 * (1.5 : ℝ) ^ 2 * (c1 + 1) ^ (3 * L) * α_X ^ 3
  let M_log : ℝ := max (max 3 (max (1 / c4) (1 / c6)))
    (max (max c4 (1.01 * c6))
      (max ((100 / c6) ^ ((1 : ℝ) / 11))
        (max ((C_2 / Real.sqrt 2) ^ ((1 : ℝ) / 8)) (C_3 ^ ((1 : ℝ) / 6)))))
  have hlog_ev := eventually_log_ge_threshold M_log
  filter_upwards [hK_pos, hlog_ev, eventually_ge_atTop 2] with n hKn hlog_M hn2
  have hn1 : 1 ≤ n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  obtain ⟨_, hlog_pos, hlog1, hlog_c4, hc4_log, h101_c6, hL_pos, hL_le_t, ht1, ht_le_101,
    hB1, hC2_bd, hC3_bd, h15_log, h072_log2⟩ :=
    trajectory_threshold_props hc1 hc4 hc6 (by positivity) (by positivity) hKn
      (hL_lb n hn1) (ht_eq n hn1) hlog_M
  refine ⟨hL_pos, hL_le_t, ht1, fun X Y w0 hX hw0_out hw0_hid hw0_in hY_mean ↦ ?_⟩
  intro F w
  have hF_nonneg : ∀ a, 0 ≤ F a := fun a ↦ regEmpRisk_nonneg Real.sigmoid hc3.le X Y a
  have hF_diff : Differentiable ℝ F := differentiable_regEmpRisk hdiff_sig c3 X Y
  have hFw0 : F w0 ≤ c4 * Real.log n := by
    have hn0 : n ≠ 0 := by omega
    simpa only [F, regEmpRisk_zero_outer Real.sigmoid c3 X Y hw0_out, hn0, ↓reduceIte]
      using hY_mean
  have hc46 : 4 * c4 * c6 ≤ 1 := (satisfiesHyperparamCond_iff.mp hhyper).2.2
  obtain ⟨hR1_le, hR2_le⟩ :=
    radii_bounds_of_fw0_le hc6.le hc46 hL_pos hlog_pos hlog_c4 ht_le_101 hFw0
  let γStar : ℝ := 1.5 * Real.log n
  let Bn : ℝ := (c1 + 1) * Real.log n ^ 2
  have hγ1 : 1 ≤ γStar := by dsimp [γStar]; linarith only [hlog1]
  have hball_box : ∀ a : ParallelDNNWeights (K_n n) d r L,
      ‖a - w0‖ ≤ Real.sqrt (8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1) →
      (∀ k, |a (.outer k)| ≤ γStar) ∧
      (∀ l k i j, |a (.hidden l k i j)| ≤ Bn) := fun a ha ↦ by
    have hcoord : ∀ idx, |a idx - w0 idx| ≤ 1.5 * Real.log n := fun idx ↦ by
      have h1 : |a idx - w0 idx| ≤ ‖a - w0‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (a - w0) idx
      exact h1.trans (ha.trans hR2_le)
    refine ⟨fun k ↦ ?_, fun l k i j ↦ ?_⟩
    · have hc := hcoord (.outer k); rw [hw0_out k, sub_zero] at hc; exact hc
    · have hc := hcoord (.hidden l k i j)
      have htri : |a (.hidden l k i j)| ≤
          |a (.hidden l k i j) - w0 (.hidden l k i j)| + |w0 (.hidden l k i j)| := by
        have h := abs_add_le (a (.hidden l k i j) - w0 (.hidden l k i j)) (w0 (.hidden l k i j))
        rwa [sub_add_cancel] at h
      calc |a (.hidden l k i j)|
          ≤ 1.5 * Real.log n + c1 * Real.log n ^ 2 :=
            htri.trans (add_le_add hc (hw0_hid l k i j))
        _ ≤ Real.log n ^ 2 + c1 * Real.log n ^ 2 := add_le_add h15_log le_rfl
        _ = Bn := by dsimp [Bn]; ring
  have hgrad_ball : ∀ a : ParallelDNNWeights (K_n n) d r L,
      ‖a - w0‖ ≤ Real.sqrt (2 * (t_n n : ℝ) * max (F w0) 1 / L_n n) →
      ‖gradient F a‖ ≤ Real.sqrt (2 * (t_n n : ℝ) * L_n n * max (F w0) 1) := fun a ha ↦ by
    have ha2 : ‖a - w0‖ ≤ Real.sqrt (8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1) := by
      refine ha.trans (Real.sqrt_le_sqrt ?_)
      have h8 : 8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1 =
          4 * (2 * (t_n n : ℝ) * max (F w0) 1 / L_n n) := by ring
      rw [h8]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
    obtain ⟨ha_out, ha_hid⟩ := hball_box a ha2
    have hnorm_sq : ‖a - w0‖ ^ 2 ≤ (2 * (t_n n : ℝ) / L_n n) * max (F w0) 1 := by
      have hsq := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr ha
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact hsq.trans_eq (by ring)
    exact (hle2 hα hL_pos hL_le_t hγ1 hB1 hX Y ha_out ha_hid hnorm_sq).trans
      (coef_grad_ball_le hL_pos hlog1 rfl hC2_bd (hL_lb n hn1) (F w0))
  have hlip_ball : ∀ a b : ParallelDNNWeights (K_n n) d r L,
      ‖a - w0‖ ≤ Real.sqrt (8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1) →
      ‖b - w0‖ ≤ Real.sqrt (8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L_n n * ‖a - b‖ := fun a b ha hb ↦ by
    obtain ⟨ha_out, ha_hid⟩ := hball_box a ha
    obtain ⟨hb_out, hb_hid⟩ := hball_box b hb
    have hnorm_sq : ‖b - w0‖ ^ 2 ≤ 8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1 := by
      have hsq := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr hb
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hle3_ab := hle3 hα hL_pos hL_le_t hγ1 hB1 hX Y
      (fun k ↦ max_le (ha_out k) (hb_out k))
      (fun l k i j ↦ max_le (ha_hid l k i j) (hb_hid l k i j)) hnorm_sq
    have hcoef := coef_lip_ball_le hc1.le hc11.le (by positivity) hc4_log h101_c6 hL_pos hlog1
      hlog_pos hB1 ht_le_101 rfl hC3_bd (hL_lb n hn1) hFw0
    exact hle3_ab.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  obtain ⟨hdrift_072, hdesc⟩ :=
    gdIter_drift_of_local_ball hF_nonneg hF_diff hL_pos hR1_le hgrad_ball hlip_ball
  refine ⟨hdrift_072, fun k hk ↦ ?_, hdesc⟩
  have hcoord : ∀ idx, |w k idx - w0 idx| ≤ 0.72 * Real.log n := fun idx ↦ by
    have h1 : |w k idx - w0 idx| ≤ ‖w k - w0‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w k - w0) idx
    exact h1.trans (hdrift_072 k hk)
  have hntau : 1 ≤ (n : ℝ) ^ tau := Real.one_le_rpow hn_ge1 htau
  have h072_ntau : 0.72 * Real.log n ≤ Real.log n ^ 2 * (n : ℝ) ^ tau :=
    h072_log2.trans (le_mul_of_one_le_right (sq_nonneg _) hntau)
  refine ⟨fun j ↦ ?_, fun l j i t ↦ ?_, fun j i t ↦ ?_⟩
  · have hc := hcoord (.outer j); rw [hw0_out j, sub_zero] at hc
    exact hc.trans (h072_log2.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hc1])))
  · have hc := hcoord (.hidden l j i t)
    have htri : |w k (.hidden l j i t)| ≤
        |w k (.hidden l j i t) - w0 (.hidden l j i t)| + |w0 (.hidden l j i t)| := by
      have h := abs_add_le (w k (.hidden l j i t) - w0 (.hidden l j i t)) (w0 (.hidden l j i t))
      rwa [sub_add_cancel] at h
    calc |w k (.hidden l j i t)|
        ≤ 0.72 * Real.log n + c1 * Real.log n ^ 2 :=
          htri.trans (add_le_add hc (hw0_hid l j i t))
      _ ≤ Real.log n ^ 2 + c1 * Real.log n ^ 2 := add_le_add h072_log2 le_rfl
      _ = (c1 + 1) * Real.log n ^ 2 := by ring
  · have hc := hcoord (.input j i t)
    have htri : |w k (.input j i t)| ≤
        |w k (.input j i t) - w0 (.input j i t)| + |w0 (.input j i t)| := by
      have h := abs_add_le (w k (.input j i t) - w0 (.input j i t)) (w0 (.input j i t))
      rwa [sub_add_cancel] at h
    calc |w k (.input j i t)|
        ≤ 0.72 * Real.log n + c2 * Real.log n ^ 2 * (n : ℝ) ^ tau :=
          htri.trans (add_le_add hc (hw0_in j i t))
      _ ≤ Real.log n ^ 2 * (n : ℝ) ^ tau + c2 * Real.log n ^ 2 * (n : ℝ) ^ tau :=
          add_le_add h072_ntau le_rfl
      _ = (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau := by ring

/-- Good-event gradient-descent trajectory invariants for `interactionRegEmpRisk Real.sigmoid c3`
(Section 3.3 / `\label{se3sub3}`). -/
theorem gdIter_good_event_bounds_interaction (d dStar r L : ℕ)
    {c1 c2 c3 c4 c5 c6 tau α_X : ℝ}
    (hc1 : 0 < c1) (hc3 : 0 < c3) (hc4 : 0 < c4) (hc6 : 0 < c6)
    (htau : 0 ≤ tau) (hhyper : SatisfiesHyperparamCond c3 c4 c5 c6) (hα : 1 ≤ α_X)
    {K_n : ℕ → ℕ} {L_n : ℕ → ℝ} {t_n : ℕ → ℕ}
    (hK_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ K_n n)
    (hL_lb : ∀ n : ℕ, 1 ≤ n →
      Real.log n ^ (10 * L + 10) * (K_n n : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n n)
    (ht_eq : ∀ n, 1 ≤ n → t_n n = Nat.ceil (c6 * L_n n * Real.log n)) :
    ∀ᶠ n : ℕ in atTop,
      0 < L_n n ∧ L_n n ≤ (t_n n : ℝ) ∧ 1 ≤ t_n n ∧
      (∀ (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
        (w0 : InteractionDNNWeights (K_n n) d dStar r L),
        (∀ i j, |X i j| ≤ α_X) →
        (∀ I k, interactionSlice I w0 (.outer k) = 0) →
        (∀ I l k i j, |interactionSlice I w0 (.hidden l k i j)| ≤ c1 * Real.log n ^ 2) →
        (∀ I k i j,
          |interactionSlice I w0 (.input k i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) →
        (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i) ^ 2 ≤ c4 * Real.log n →
        let F := interactionRegEmpRisk Real.sigmoid c3 X Y
        let w : ℕ → InteractionDNNWeights (K_n n) d dStar r L := gdIter F (1 / L_n n) w0
        (∀ k ≤ t_n n, ‖w k - w0‖ ≤ 0.72 * Real.log n) ∧
        (∀ k ≤ t_n n,
          (∀ I (j : Fin (K_n n)),
            |interactionSlice I (w k) (.outer j)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
          (∀ I (l : Fin (L - 1)) (j : Fin (K_n n)) (i : Fin r) (t : Fin (r + 1)),
            |interactionSlice I (w k) (.hidden l j i t)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
          (∀ I (j : Fin (K_n n)) (i : Fin r) (t : Fin (dStar + 1)),
            |interactionSlice I (w k) (.input j i t)| ≤
              (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)) ∧
        (∀ s < t_n n, F (w (s + 1)) ≤ F (w s) - (1 / (2 * L_n n)) * ‖gradient F (w s)‖ ^ 2)) := by
  have hM0 : ∀ t : ℝ, |Real.sigmoid t| ≤ 1 := abs_sigmoid_le_one
  have hdiff_sig : Differentiable ℝ Real.sigmoid := contDiff_sigmoid_top.differentiable (by simp)
  have hM1 : ∀ t : ℝ, |deriv Real.sigmoid t| ≤ 1 := abs_deriv_sigmoid_le_one
  obtain ⟨c10, hc10, hle2⟩ :=
    exists_const_norm_gradient_interactionRegEmpRisk_le_of_norm_sq ⟨1, hM0⟩ hdiff_sig
      ⟨1, hM1⟩ d dStar r L hc3.le
  obtain ⟨c11, hc11, hle3⟩ :=
    exists_const_norm_gradient_interactionRegEmpRisk_sub_le ⟨1, hM0⟩ hdiff_sig ⟨1, hM1⟩
      ⟨1, abs_deriv_sigmoid_sub_le⟩ d dStar r L hc3.le
  let C_2 : ℝ := c10 * (c1 + 1) ^ (2 * L) * (1.5 : ℝ) ^ 2 * α_X ^ 2
  let C_3 : ℝ := c11 * (1.5 : ℝ) ^ 2 * (c1 + 1) ^ (3 * L) * α_X ^ 3
  let M_log : ℝ := max (max 3 (max (1 / c4) (1 / c6)))
    (max (max c4 (1.01 * c6))
      (max ((100 / c6) ^ ((1 : ℝ) / 11))
        (max ((C_2 / Real.sqrt 2) ^ ((1 : ℝ) / 8)) (C_3 ^ ((1 : ℝ) / 6)))))
  have hlog_ev := eventually_log_ge_threshold M_log
  filter_upwards [hK_pos, hlog_ev, eventually_ge_atTop 2] with n hKn hlog_M hn2
  have hn1 : 1 ≤ n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  obtain ⟨_, hlog_pos, hlog1, hlog_c4, hc4_log, h101_c6, hL_pos, hL_le_t, ht1, ht_le_101,
    hB1, hC2_bd, hC3_bd, h15_log, h072_log2⟩ :=
    trajectory_threshold_props hc1 hc4 hc6 (by positivity) (by positivity) hKn
      (hL_lb n hn1) (ht_eq n hn1) hlog_M
  refine ⟨hL_pos, hL_le_t, ht1, fun X Y w0 hX hw0_out hw0_hid hw0_in hY_mean ↦ ?_⟩
  intro F w
  have hF_nonneg : ∀ a, 0 ≤ F a := fun a ↦ interactionRegEmpRisk_nonneg Real.sigmoid hc3.le X Y a
  have hF_diff : Differentiable ℝ F := differentiable_interactionRegEmpRisk hdiff_sig c3 X Y
  have hFw0 : F w0 ≤ c4 * Real.log n := by
    have hn0 : n ≠ 0 := by omega
    simpa only [F, interactionRegEmpRisk_zero_outer Real.sigmoid c3 X Y hw0_out, hn0, ↓reduceIte]
      using hY_mean
  have hc46 : 4 * c4 * c6 ≤ 1 := (satisfiesHyperparamCond_iff.mp hhyper).2.2
  obtain ⟨hR1_le, hR2_le⟩ :=
    radii_bounds_of_fw0_le hc6.le hc46 hL_pos hlog_pos hlog_c4 ht_le_101 hFw0
  let γStar : ℝ := 1.5 * Real.log n
  let Bn : ℝ := (c1 + 1) * Real.log n ^ 2
  have hγ1 : 1 ≤ γStar := by dsimp [γStar]; linarith only [hlog1]
  have hball_box : ∀ a : InteractionDNNWeights (K_n n) d dStar r L,
      ‖a - w0‖ ≤ Real.sqrt (8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1) →
      (∀ I k, |interactionSlice I a (.outer k)| ≤ γStar) ∧
      (∀ I l k i j, |interactionSlice I a (.hidden l k i j)| ≤ Bn) := fun a ha ↦ by
    have hcoord : ∀ idx, |a idx - w0 idx| ≤ 1.5 * Real.log n := fun idx ↦ by
      have h1 : |a idx - w0 idx| ≤ ‖a - w0‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (a - w0) idx
      exact h1.trans (ha.trans hR2_le)
    refine ⟨fun I k ↦ ?_, fun I l k i j ↦ ?_⟩
    · have hc := hcoord (.mk I (.outer k))
      have hwz : w0 (.mk I (.outer k)) = 0 := hw0_out I k
      rw [hwz, sub_zero] at hc
      exact hc
    · have hc := hcoord (.mk I (.hidden l k i j))
      have htri : |interactionSlice I a (.hidden l k i j)| ≤
          |a (.mk I (.hidden l k i j)) - w0 (.mk I (.hidden l k i j))| +
          |interactionSlice I w0 (.hidden l k i j)| := by
        have h := abs_add_le (a (.mk I (.hidden l k i j)) - w0 (.mk I (.hidden l k i j)))
          (w0 (.mk I (.hidden l k i j)))
        simpa only [interactionSlice_apply, sub_add_cancel] using h
      calc |interactionSlice I a (.hidden l k i j)|
          ≤ 1.5 * Real.log n + c1 * Real.log n ^ 2 :=
            htri.trans (add_le_add hc (hw0_hid I l k i j))
        _ ≤ Real.log n ^ 2 + c1 * Real.log n ^ 2 := add_le_add h15_log le_rfl
        _ = Bn := by dsimp [Bn]; ring
  have hgrad_ball : ∀ a : InteractionDNNWeights (K_n n) d dStar r L,
      ‖a - w0‖ ≤ Real.sqrt (2 * (t_n n : ℝ) * max (F w0) 1 / L_n n) →
      ‖gradient F a‖ ≤ Real.sqrt (2 * (t_n n : ℝ) * L_n n * max (F w0) 1) := fun a ha ↦ by
    have ha2 : ‖a - w0‖ ≤ Real.sqrt (8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1) := by
      refine ha.trans (Real.sqrt_le_sqrt ?_)
      have h8 : 8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1 =
          4 * (2 * (t_n n : ℝ) * max (F w0) 1 / L_n n) := by ring
      rw [h8]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
    obtain ⟨ha_out, ha_hid⟩ := hball_box a ha2
    have hnorm_sq : ‖a - w0‖ ^ 2 ≤ (2 * (t_n n : ℝ) / L_n n) * max (F w0) 1 := by
      have hsq := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr ha
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact hsq.trans_eq (by ring)
    exact (hle2 hα hL_pos hL_le_t hγ1 hB1 hX Y ha_out ha_hid hnorm_sq).trans
      (coef_grad_ball_le hL_pos hlog1 rfl hC2_bd (hL_lb n hn1) (F w0))
  have hlip_ball : ∀ a b : InteractionDNNWeights (K_n n) d dStar r L,
      ‖a - w0‖ ≤ Real.sqrt (8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1) →
      ‖b - w0‖ ≤ Real.sqrt (8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L_n n * ‖a - b‖ := fun a b ha hb ↦ by
    obtain ⟨ha_out, ha_hid⟩ := hball_box a ha
    obtain ⟨hb_out, hb_hid⟩ := hball_box b hb
    have hnorm_sq : ‖b - w0‖ ^ 2 ≤ 8 * ((t_n n : ℝ) / L_n n) * max (F w0) 1 := by
      have hsq := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr hb
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hle3_ab := hle3 hα hL_pos hL_le_t hγ1 hB1 hX Y
      (fun I k ↦ max_le (ha_out I k) (hb_out I k))
      (fun I l k i j ↦ max_le (ha_hid I l k i j) (hb_hid I l k i j)) hnorm_sq
    have hcoef := coef_lip_ball_le hc1.le hc11.le (by positivity) hc4_log h101_c6 hL_pos hlog1
      hlog_pos hB1 ht_le_101 rfl hC3_bd (hL_lb n hn1) hFw0
    exact hle3_ab.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  obtain ⟨hdrift_072, hdesc⟩ :=
    gdIter_drift_of_local_ball hF_nonneg hF_diff hL_pos hR1_le hgrad_ball hlip_ball
  refine ⟨hdrift_072, fun k hk ↦ ?_, hdesc⟩
  have hcoord : ∀ idx, |w k idx - w0 idx| ≤ 0.72 * Real.log n := fun idx ↦ by
    have h1 : |w k idx - w0 idx| ≤ ‖w k - w0‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w k - w0) idx
    exact h1.trans (hdrift_072 k hk)
  have hntau : 1 ≤ (n : ℝ) ^ tau := Real.one_le_rpow hn_ge1 htau
  have h072_ntau : 0.72 * Real.log n ≤ Real.log n ^ 2 * (n : ℝ) ^ tau :=
    h072_log2.trans (le_mul_of_one_le_right (sq_nonneg _) hntau)
  refine ⟨fun I j ↦ ?_, fun I l j i t ↦ ?_, fun I j i t ↦ ?_⟩
  · have hc := hcoord (.mk I (.outer j))
    have hwz : w0 (.mk I (.outer j)) = 0 := hw0_out I j
    rw [hwz, sub_zero] at hc
    exact hc.trans (h072_log2.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hc1])))
  · have hc := hcoord (.mk I (.hidden l j i t))
    have htri : |interactionSlice I (w k) (.hidden l j i t)| ≤
        |w k (.mk I (.hidden l j i t)) - w0 (.mk I (.hidden l j i t))| +
        |interactionSlice I w0 (.hidden l j i t)| := by
      have h := abs_add_le (w k (.mk I (.hidden l j i t)) - w0 (.mk I (.hidden l j i t)))
        (w0 (.mk I (.hidden l j i t)))
      simpa only [interactionSlice_apply, sub_add_cancel] using h
    calc |interactionSlice I (w k) (.hidden l j i t)|
        ≤ 0.72 * Real.log n + c1 * Real.log n ^ 2 :=
          htri.trans (add_le_add hc (hw0_hid I l j i t))
      _ ≤ Real.log n ^ 2 + c1 * Real.log n ^ 2 := add_le_add h072_log2 le_rfl
      _ = (c1 + 1) * Real.log n ^ 2 := by ring
  · have hc := hcoord (.mk I (.input j i t))
    have htri : |interactionSlice I (w k) (.input j i t)| ≤
        |w k (.mk I (.input j i t)) - w0 (.mk I (.input j i t))| +
        |interactionSlice I w0 (.input j i t)| := by
      have h := abs_add_le (w k (.mk I (.input j i t)) - w0 (.mk I (.input j i t)))
        (w0 (.mk I (.input j i t)))
      simpa only [interactionSlice_apply, sub_add_cancel] using h
    calc |interactionSlice I (w k) (.input j i t)|
        ≤ 0.72 * Real.log n + c2 * Real.log n ^ 2 * (n : ℝ) ^ tau :=
          htri.trans (add_le_add hc (hw0_in I j i t))
      _ ≤ Real.log n ^ 2 * (n : ℝ) ^ tau + c2 * Real.log n ^ 2 * (n : ℝ) ^ tau :=
          add_le_add h072_ntau le_rfl
      _ = (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau := by ring

end TrajectoryBounds

end Papers.arxiv_2210_01443

end
