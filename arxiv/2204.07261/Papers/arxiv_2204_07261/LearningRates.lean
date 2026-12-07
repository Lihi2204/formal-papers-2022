module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v4), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07261.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Learning Rate Schedules and Non-Vacuity Witness (`rmk:learning-rates`)

Constant and `1 / (t + 1)` decaying learning-rate schedules from Remark `rmk:learning-rates`,
together with `ε`-convergence bounds under the sharp polynomial depth scaling
`L = Ω(ε^{-32 N d e^{2 c₀}})`, a disproof of the printed `L = Ω(1 / ε)` claim for the theorem's
upper bound, and a concrete joint non-vacuity witness on `Real.tanh`.

## Main declarations

- `Papers.arxiv_2204_07261.learning_rates_const`,
  `Papers.arxiv_2204_07261.learning_rates_const_lt_eps`,
  `Papers.arxiv_2204_07261.learning_rates_const_complexity`,
  `Papers.arxiv_2204_07261.learning_rates_decay`,
  `Papers.arxiv_2204_07261.learning_rates_decay_lt_eps`,
  `Papers.arxiv_2204_07261.learning_rates_decay_complexity`: constant and `1 / (t + 1)`
  learning-rate schedules and explicit depth/iteration complexity bounds from Remark
  `rmk:learning-rates`.
- `Papers.arxiv_2204_07261.theorem_rhs_gt_eps_of_le_div_eps`: proof that `L = O(1 / ε)` cannot
  make the upper bound of Theorem `thm:global-convergence` drop below `ε` as `ε → 0⁺`.
- `Papers.arxiv_2204_07261.convergence_witness_nonvacuous`: concrete joint witness (`N = 2`,
  `d = 2`, `σ = Real.tanh`, `c₀ = 1`, `0 < J₀`, `T ≥ 1`) satisfying all hypotheses of
  `global_convergence`.

## Source correspondence

Corresponds to `arXiv:2204.07261v4`:
- `sec/3_results.tex`: Remark `\ref{rmk:learning-rates}` and the discussion in
  `\ref{sec:results}`.

## Formalization Notes

- In `sec/3_results.tex`, Remark `\ref{rmk:learning-rates}` requires `η₀ ≤ (160 N d)⁻¹ e^{-10.5 c₀}`
  and claims `L = Ω(1 / ε)` suffices to reach loss `< ε`, whereas Theorem
  `\ref{thm:global-convergence}`'s bound decays only as `L^{-(32 N d e^{2 c₀})⁻¹}` and therefore
  requires `L = Ω(ε^{-32 N d e^{2 c₀}})`, with `32 N e^{2 c₀}` also entering the exponent of
  `T_L^decay`.
-/

public section

noncomputable section

open Matrix
open scoped Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_07261

/-! ### 1. Harmonic Sum and Depth-Decay Helpers -/

private lemma inv_le_log_succ_div {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog := Real.log_le_sub_one_of_pos (div_pos hkpos (by linarith : (0 : ℝ) < k + 1))
  rw [Real.log_div hkpos.ne' (by linarith)] at hlog
  have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k : ℝ) + 1)⁻¹ := by
    field_simp [(by linarith : (k : ℝ) + 1 ≠ 0)]
    ring
  linarith

private lemma log_succ_div_le_inv (k : ℕ) :
    Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos
    (div_pos (by linarith : (0 : ℝ) < k + 2) hk1)
  rw [Real.log_div (by linarith) hk1.ne'] at hlog
  have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = ((k : ℝ) + 1)⁻¹ := by
    field_simp [hk1.ne']
    ring
  linarith

private lemma harmonic_sum_le {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1)⁻¹ ≤ 1 + Real.log T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, inv_one]
  have hbound : ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) + 1)⁻¹ ≤
      ∑ k ∈ Finset.range m, (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun k _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using inv_le_log_succ_div (Nat.succ_pos k)
  have htele : ∑ k ∈ Finset.range m,
      (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ)) =
      Real.log ((m + 1 : ℕ) : ℝ) := by
    have hneg : ∑ k ∈ Finset.range m,
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (((k + 1 : ℕ) : ℝ) + 1)) =
        Real.log 1 - Real.log ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        Finset.sum_range_sub' (fun k ↦ Real.log ((k + 1 : ℕ) : ℝ)) m
    rw [Real.log_one, zero_sub] at hneg
    have hflip : ∑ k ∈ Finset.range m,
        (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ)) =
        -∑ k ∈ Finset.range m,
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hflip, hneg, neg_neg]
  linarith [hbound, htele]

private lemma harmonic_sum_ge (T : ℕ) :
    Real.log ((T : ℝ) + 1) ≤ ∑ t ∈ Finset.range T, ((t : ℝ) + 1)⁻¹ := by
  have hbound : ∑ t ∈ Finset.range T, (Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)) ≤
      ∑ t ∈ Finset.range T, ((t : ℝ) + 1)⁻¹ :=
    Finset.sum_le_sum fun t _ ↦ log_succ_div_le_inv t
  have htele : ∑ t ∈ Finset.range T, (Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)) =
      Real.log ((T : ℝ) + 1) := by
    have hneg : ∑ t ∈ Finset.range T, (Real.log ((t : ℝ) + 1) - Real.log ((t : ℝ) + 2)) =
        Real.log 1 - Real.log ((T : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        Finset.sum_range_sub' (fun t ↦ Real.log ((t : ℝ) + 1)) T
    rw [Real.log_one, zero_sub] at hneg
    have hflip : ∑ t ∈ Finset.range T, (Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)) =
        -∑ t ∈ Finset.range T, (Real.log ((t : ℝ) + 1) - Real.log ((t : ℝ) + 2)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hflip, hneg, neg_neg]
  exact htele ▸ hbound

private lemma log_le_six_rpow_sixth' {L : ℕ} (hL1 : 1 ≤ L) :
    Real.log L ≤ 6 * (L : ℝ) ^ (1 / 6 : ℝ) := by
  have hLpos : (0 : ℝ) < L := by positivity
  let u : ℝ := (L : ℝ) ^ (1 / 6 : ℝ)
  have hu_pos : 0 < u := by positivity
  have hlog_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_eq : Real.log u = (1 / 6 : ℝ) * Real.log L := by
    dsimp [u]
    rw [Real.log_rpow hLpos]
  linarith

private lemma one_le_log_of_three_le' {L : ℕ} (hL : 3 ≤ L) : 1 ≤ Real.log L := by
  have h3 : Real.exp 1 ≤ (L : ℝ) := by
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  exact (Real.le_log_iff_exp_le (by positivity)).mpr h3

private lemma initial_loss_le_cap {N L d : ℕ} {σ : ℝ → ℝ} {c₀ : ℝ}
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : ParamSpace L d}
    (hloss : HasSmallInitialLoss σ c₀ x y α₀) :
    mseLoss σ (deltaScale L) x y α₀ ≤
      (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
        (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀) :=
  (hasSmallInitialLoss_def _ _ _ _ _).mp hloss

private lemma loss_lt_eps_of_sum_lb {N L d : ℕ} {σ : ℝ → ℝ} (hN : 0 < N) (hd : 0 < d)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hL3 : 3 ≤ L)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : ParamSpace L d} {η : ℕ → ℝ} {T : ℕ}
    (hloss : HasSmallInitialLoss σ c₀ x y α₀)
    (hη_sum_ub : ∑ t ∈ Finset.range T, η t ≤ (d : ℝ)⁻¹ * Real.log L)
    {η₀ : ℝ} (hη₀_ub : η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀))
    (hη_sum_lb : (d : ℝ)⁻¹ * Real.log L - η₀ ≤ ∑ t ∈ Finset.range T, η t)
    (hconv : mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ T) ≤
      Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t' ∈ Finset.range T, η t') *
        mseLoss σ (deltaScale L) x y α₀ +
      34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
        (∑ t' ∈ Finset.range T, η t') * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀)
    {ε : ℝ}
    (hL_pow :
      let Jcap : ℝ := (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
        (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀)
      let K : ℝ := max (3 * Jcap) (204 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Jcap)
      let θ : ℝ := (32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))⁻¹
      (L : ℝ) ^ (-θ) < ε / (2 * K)) :
    mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ T) < ε := by
  let J₀ := mseLoss σ (deltaScale L) x y α₀
  let Jcap : ℝ := (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
    (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀)
  let K : ℝ := max (3 * Jcap) (204 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Jcap)
  let θ : ℝ := (32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))⁻¹
  have hJcap_pos : 0 < Jcap := by dsimp [Jcap]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hLpos : (0 : ℝ) < L := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hNd1 : (1 : ℝ) ≤ (N : ℝ) * d := by nlinarith
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_le : θ ≤ 1 / 32 := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (2 * c₀) := Real.one_le_exp (by positivity)
    have h1 : (1 : ℝ) ≤ (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀) := by nlinarith
    dsimp [θ]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hJ₀_le : J₀ ≤ Jcap := initial_loss_le_cap hloss
  have hJ₀_nn : 0 ≤ J₀ := mseLoss_nonneg _ _ _ _ _
  have hrpow_L : Real.exp (-θ * Real.log L) = (L : ℝ) ^ (-θ) := by
    rw [Real.rpow_def_of_pos hLpos, mul_comm]
  have hcη : (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * η₀ ≤ 1 := by
    have hNinv : (32 * (N : ℝ))⁻¹ ≤ (32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have hexp2 : Real.exp (-2 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hη_le1 : η₀ ≤ 1 := by
      have hNdi : (160 * (N : ℝ) * (d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have he10 : Real.exp (-10.5 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact hη₀_ub.trans
        ((mul_le_mul hNdi he10 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _))
    have hle1 : (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) ≤ (32 : ℝ)⁻¹ := by
      calc (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) ≤ (32 : ℝ)⁻¹ * 1 := by gcongr
        _ = (32 : ℝ)⁻¹ := mul_one _
    have hη_nn : 0 ≤ η₀ := by linarith [hη_sum_ub, hη_sum_lb]
    exact (mul_le_mul hle1 hη_le1 hη_nn (by norm_num)).trans (by norm_num)
  have hexp_1 : Real.exp ((32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * η₀) ≤ 3 :=
    (Real.exp_le_exp.mpr hcη).trans (by linarith [Real.exp_one_lt_d9])
  have hterm1 : Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t' ∈ Finset.range T, η t') *
      J₀ ≤ K * (L : ℝ) ^ (-θ) := by
    have hexp_split :
        -(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t' ∈ Finset.range T, η t' ≤
          (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * η₀ - θ * Real.log L := by
      have hnonneg : 0 ≤ (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hη_sum_lb hnonneg
      have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
      have heq : (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ((d : ℝ)⁻¹ * Real.log L - η₀) =
          θ * Real.log L - (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * η₀ := by
        dsimp [θ]
        rw [show -2 * c₀ = -(2 * c₀) by ring, Real.exp_neg]
        field_simp [hdne, (Nat.cast_pos.mpr hN).ne', (Real.exp_pos (2 * c₀)).ne']
      linarith
    have hexp_bd := (Real.exp_le_exp.mpr hexp_split).trans_eq
      (by rw [sub_eq_add_neg, Real.exp_add, ← neg_mul, hrpow_L])
    have hK1 : 3 * Jcap ≤ K := le_max_left _ _
    calc
      Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t' ∈ Finset.range T, η t') * J₀
          ≤ (3 * (L : ℝ) ^ (-θ)) * Jcap :=
            mul_le_mul (hexp_bd.trans (mul_le_mul_of_nonneg_right hexp_1 (by positivity)))
              hJ₀_le hJ₀_nn (by positivity)
      _ = (3 * Jcap) * (L : ℝ) ^ (-θ) := by ring
      _ ≤ K * (L : ℝ) ^ (-θ) := mul_le_mul_of_nonneg_right hK1 (by positivity)
  have hterm2 : 34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
      (∑ t' ∈ Finset.range T, η t') * (L : ℝ)⁻¹ * J₀ ≤ K * (L : ℝ) ^ (-θ) := by
    have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have hlog_bd : Real.log L * (L : ℝ)⁻¹ ≤ 6 * (L : ℝ) ^ (-θ) := by
      have h16 := log_le_six_rpow_sixth' (by omega : 1 ≤ L)
      have hprod : (L : ℝ) ^ (1 / 6 : ℝ) * (L : ℝ)⁻¹ = (L : ℝ) ^ (-(5 / 6 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hLpos]
        congr 1; norm_num
      have hrpow_le : (L : ℝ) ^ (-(5 / 6 : ℝ)) ≤ (L : ℝ) ^ (-θ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc
        Real.log L * (L : ℝ)⁻¹ ≤ (6 * (L : ℝ) ^ (1 / 6 : ℝ)) * (L : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = 6 * (L : ℝ) ^ (-(5 / 6 : ℝ)) := by rw [mul_assoc, hprod]
        _ ≤ 6 * (L : ℝ) ^ (-θ) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
    have hK2 : 204 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Jcap ≤ K := le_max_right _ _
    calc
      34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
          (∑ t' ∈ Finset.range T, η t') * (L : ℝ)⁻¹ * J₀
          ≤ 34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
              ((d : ℝ)⁻¹ * Real.log L) * (L : ℝ)⁻¹ * Jcap := by gcongr
      _ = 34 * ((d : ℝ) * (d : ℝ)⁻¹) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
            (Real.log L * (L : ℝ)⁻¹) * Jcap := by ring
      _ = 34 * c₀ ^ 4 * Real.exp (6.4 * c₀) * (Real.log L * (L : ℝ)⁻¹) * Jcap := by
            rw [mul_inv_cancel₀ hdne, mul_one]
      _ ≤ 34 * c₀ ^ 4 * Real.exp (6.4 * c₀) * (6 * (L : ℝ) ^ (-θ)) * Jcap := by gcongr
      _ = (204 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Jcap) * (L : ℝ) ^ (-θ) := by ring
      _ ≤ K * (L : ℝ) ^ (-θ) := mul_le_mul_of_nonneg_right hK2 (by positivity)
  have hsum_K : K * (L : ℝ) ^ (-θ) + K * (L : ℝ) ^ (-θ) < ε := by
    have hmul := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * K)).mp hL_pow
    linarith
  exact hconv.trans_lt ((add_le_add hterm1 hterm2).trans_lt hsum_K)


private lemma rpow_neg_inv_lt_of_ceil_lt {K ε Mexp : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hM : 0 < Mexp) {L : ℕ} (hL : Nat.ceil ((2 * K / ε + 1) ^ Mexp) + 1 ≤ L) :
    (L : ℝ) ^ (-Mexp⁻¹) < ε / (2 * K) := by
  let L₂ : ℕ := Nat.ceil ((2 * K / ε + 1) ^ Mexp)
  have hbase_pos : 0 < 2 * K / ε + 1 := by positivity
  have hL_gt : (2 * K / ε + 1) ^ Mexp < (L : ℝ) := by
    have hceil : (2 * K / ε + 1) ^ Mexp ≤ L₂ := Nat.le_ceil _
    have hlt : (L₂ : ℝ) < L := by exact_mod_cast (by omega : L₂ < L)
    linarith
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hpow_gt : 2 * K / ε < (L : ℝ) ^ Mexp⁻¹ := by
    have h1 : ((2 * K / ε + 1) ^ Mexp) ^ Mexp⁻¹ < (L : ℝ) ^ Mexp⁻¹ :=
      Real.rpow_lt_rpow (by positivity) hL_gt (inv_pos.mpr hM)
    rw [← Real.rpow_mul hbase_pos.le, mul_inv_cancel₀ hM.ne', Real.rpow_one] at h1
    linarith
  rw [Real.rpow_neg hLpos.le]
  exact (inv_lt_comm₀ (by positivity) (by positivity)).mpr
    (by simpa [div_eq_mul_inv] using hpow_gt)

private lemma decay_sum_bounds {d L : ℕ} (hd : 0 < d) (hL3 : 3 ≤ L) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    let T := Nat.floor (Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1))
    let η : ℕ → ℝ := fun t ↦ η₀ * ((t : ℝ) + 1)⁻¹
    (∑ t ∈ Finset.range T, η t ≤ (d : ℝ)⁻¹ * Real.log L) ∧
      ((d : ℝ)⁻¹ * Real.log L - η₀ ≤ ∑ t ∈ Finset.range T, η t) := by
  intro T η
  have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos T with hT0 | hT1
    · rw [hT0, Finset.range_zero, Finset.sum_empty]
      have := one_le_log_of_three_le' hL3
      positivity
    · have hh := harmonic_sum_le hT1
      have hfl : (T : ℝ) ≤ Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1) :=
        Nat.floor_le (Real.exp_pos _).le
      have hlogT : Real.log T ≤ ((d : ℝ) * η₀)⁻¹ * Real.log L - 1 :=
        (Real.log_le_log (Nat.cast_pos.mpr hT1) hfl).trans_eq (Real.log_exp _)
      have hsum_eq : ∑ t ∈ Finset.range T, η t = η₀ * ∑ t ∈ Finset.range T, ((t : ℝ) + 1)⁻¹ := by
        dsimp [η]; rw [← Finset.mul_sum]
      rw [hsum_eq]
      refine (mul_le_mul_of_nonneg_left
        (hh.trans (by linarith : 1 + Real.log T ≤ ((d : ℝ) * η₀)⁻¹ * Real.log L)) hη₀.le).trans_eq
        ?_
      field_simp [hdne, hη₀.ne']
  · have hlt : Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1) < (T : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlog : ((d : ℝ) * η₀)⁻¹ * Real.log L - 1 < Real.log ((T : ℝ) + 1) := by
      rw [← Real.log_exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1)]
      exact Real.log_lt_log (Real.exp_pos _) hlt
    have hge := (harmonic_sum_ge T).trans' hlog.le
    have hmul := mul_le_mul_of_nonneg_left hge hη₀.le
    have heq : η₀ * (((d : ℝ) * η₀)⁻¹ * Real.log L - 1) = (d : ℝ)⁻¹ * Real.log L - η₀ := by
      field_simp [hdne, hη₀.ne']
    rw [heq] at hmul
    have hsum_eq : ∑ t ∈ Finset.range T, η t = η₀ * ∑ t ∈ Finset.range T, ((t : ℝ) + 1)⁻¹ := by
      dsimp [η]; rw [← Finset.mul_sum]
    exact hsum_eq.symm ▸ hmul

private lemma decay_step_bounds {η₀ B : ℝ} (hη₀ : 0 < η₀) (hη₀_ub : η₀ ≤ B) (T : ℕ) :
    (∀ t < T, 0 ≤ η₀ * ((t : ℝ) + 1)⁻¹) ∧ (∀ t < T, η₀ * ((t : ℝ) + 1)⁻¹ ≤ B) := by
  refine ⟨fun t _ ↦ by positivity, fun t _ ↦ ?_⟩
  have ht1 : ((t : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) t])
  exact (mul_le_of_le_one_right hη₀.le ht1).trans hη₀_ub

/-! ### 2. Learning-Rate Schedules (`rmk:learning-rates`) -/

/-- Remark `rmk:learning-rates` (constant learning rate): for `0 < η₀ ≤ (160 N d)⁻¹ e^{-10.5 c₀}`
and `T_L^const = ⌊(d η₀)⁻¹ log L⌋`, condition `\eqref{eq:lr_bounds}` holds and `Theorem 3.5`
applies. -/
theorem learning_rates_const {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ {L : ℕ}, L₀ ≤ L →
      ∀ {α₀ : ParamSpace L d} {η₀ : ℝ},
        0 < η₀ → η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀) →
        HasSmallInitWeights N c₀ α₀ → HasSmallInitialLoss σ c₀ x y α₀ →
        let T := Nat.floor (((d : ℝ) * η₀)⁻¹ * Real.log L)
        let η : ℕ → ℝ := fun _ ↦ η₀
        mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ T) ≤
          Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ((T : ℝ) * η₀)) *
            mseLoss σ (deltaScale L) x y α₀ +
          34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * ((T : ℝ) * η₀) * (L : ℝ)⁻¹ *
            mseLoss σ (deltaScale L) x y α₀ := by
  obtain ⟨L₀, hL₀, hconv⟩ := global_convergence hN hd hσ hc₀ hdata
  refine ⟨max L₀ 3, by positivity, fun {L} hL {α₀ η₀} hη₀ hη₀_ub hinit hloss ↦ ?_⟩
  dsimp only
  let T := Nat.floor (((d : ℝ) * η₀)⁻¹ * Real.log L)
  let η : ℕ → ℝ := fun _ ↦ η₀
  have hL_L₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hL
  have hlog_nn : 0 ≤ Real.log L := (one_le_log_of_three_le' hL3).trans' zero_le_one
  have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hsum_eq : ∑ _t ∈ Finset.range T, η₀ = (T : ℝ) * η₀ := by simp
  have hsum_le : ∑ t ∈ Finset.range T, η t ≤ (d : ℝ)⁻¹ * Real.log L := by
    change ∑ _t ∈ Finset.range T, η₀ ≤ _
    rw [hsum_eq]
    have hfl : (T : ℝ) ≤ ((d : ℝ) * η₀)⁻¹ * Real.log L := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right hfl hη₀.le).trans_eq ?_
    field_simp [hdne, hη₀.ne']
  have hgoal := hconv hL_L₀ hinit hloss (fun _ _ ↦ hη₀.le) (fun _ _ ↦ hη₀_ub) hsum_le T le_rfl
  rw [hsum_eq] at hgoal
  exact hgoal

/-- Remark `rmk:learning-rates` (`ε`-convergence for constant learning rate): for `ε > 0`, depth
`L = Ω(ε^{-32 N d e^{2 c₀}})` and `T_L^const = ⌊(d η₀)⁻¹ log L⌋ = Θ(η₀⁻¹ log(1/ε))` iterations
yield `J_L(A(T_L^const)) < ε`. -/
theorem learning_rates_const_lt_eps {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    {η₀ ε : ℝ} (hη₀ : 0 < η₀)
    (hη₀_ub : η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀)) (hε : 0 < ε) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ {L : ℕ}, L₀ ≤ L →
      ∀ {α₀ : ParamSpace L d},
        HasSmallInitWeights N c₀ α₀ → HasSmallInitialLoss σ c₀ x y α₀ →
        let T := Nat.floor (((d : ℝ) * η₀)⁻¹ * Real.log L)
        mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y (fun _ ↦ η₀) α₀ T) < ε := by
  obtain ⟨L₁, hL₁, hgc⟩ := global_convergence hN hd hσ hc₀ hdata
  let Jcap : ℝ := (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
    (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀)
  let K : ℝ := max (3 * Jcap) (204 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Jcap)
  let Mexp : ℝ := 32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀)
  let L₂ : ℕ := Nat.ceil ((2 * K / ε + 1) ^ Mexp)
  refine ⟨max L₁ (max 3 (L₂ + 1)), by positivity, fun {L} hL {α₀} hinit hloss ↦ ?_⟩
  dsimp only
  let T := Nat.floor (((d : ℝ) * η₀)⁻¹ * Real.log L)
  have hL_L₁ : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL3 : 3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_L₂ : L₂ + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hM_pos : 0 < Mexp := by dsimp [Mexp]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le (by dsimp [Jcap]; positivity) (le_max_left _ _)
  have hL_pow := rpow_neg_inv_lt_of_ceil_lt hK_pos hε hM_pos hL_L₂
  have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hsum_eq : ∑ _t ∈ Finset.range T, η₀ = (T : ℝ) * η₀ := by simp
  have hsum_ub : ∑ _t ∈ Finset.range T, η₀ ≤ (d : ℝ)⁻¹ * Real.log L := by
    rw [hsum_eq]
    have hfl : (T : ℝ) ≤ ((d : ℝ) * η₀)⁻¹ * Real.log L := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right hfl hη₀.le).trans_eq ?_
    field_simp [hdne, hη₀.ne']
  have hsum_lb : (d : ℝ)⁻¹ * Real.log L - η₀ ≤ ∑ _t ∈ Finset.range T, η₀ := by
    rw [hsum_eq]
    have hlt : ((d : ℝ) * η₀)⁻¹ * Real.log L < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hlt hη₀
    have heq : (((d : ℝ) * η₀)⁻¹ * Real.log L) * η₀ = (d : ℝ)⁻¹ * Real.log L := by
      field_simp [hdne, hη₀.ne']
    linarith
  have hconv := hgc hL_L₁ hinit hloss (fun _ _ ↦ hη₀.le) (fun _ _ ↦ hη₀_ub) hsum_ub T le_rfl
  exact loss_lt_eps_of_sum_lb hN hd hc₀ hL3 hloss hsum_ub hη₀_ub hsum_lb hconv hL_pow

/-- Remark `rmk:learning-rates` (decaying learning rate): for `0 < η₀ ≤ (160 N d)⁻¹ e^{-10.5 c₀}`,
`η_L(t) = η₀ / (t + 1)`, and `T_L^decay = ⌊exp((d η₀)⁻¹ log L - 1)⌋`, condition
`\eqref{eq:lr_bounds}` holds and `Theorem 3.5` applies. -/
theorem learning_rates_decay {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ {L : ℕ}, L₀ ≤ L →
      ∀ {α₀ : ParamSpace L d} {η₀ : ℝ},
        0 < η₀ → η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀) →
        HasSmallInitWeights N c₀ α₀ → HasSmallInitialLoss σ c₀ x y α₀ →
        let T := Nat.floor (Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1))
        let η : ℕ → ℝ := fun t ↦ η₀ * ((t : ℝ) + 1)⁻¹
        mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ T) ≤
          Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) *
            (η₀ * Real.log ((T : ℝ) + 1))) * mseLoss σ (deltaScale L) x y α₀ +
          34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
            (∑ t' ∈ Finset.range T, η t') * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀ := by
  obtain ⟨L₀, hL₀, hconv⟩ := global_convergence hN hd hσ hc₀ hdata
  refine ⟨max L₀ 3, by positivity, fun {L} hL {α₀ η₀} hη₀ hη₀_ub hinit hloss ↦ ?_⟩
  dsimp only
  let T := Nat.floor (Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1))
  let η : ℕ → ℝ := fun t ↦ η₀ * ((t : ℝ) + 1)⁻¹
  have hL_L₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hη_nn, hη_ub⟩ := decay_step_bounds hη₀ hη₀_ub T
  have hsum_le := (decay_sum_bounds hd hL3 hη₀).1
  have htraj := hconv hL_L₀ hinit hloss hη_nn hη_ub hsum_le T le_rfl
  refine htraj.trans ?_
  have hge : η₀ * Real.log ((T : ℝ) + 1) ≤ ∑ t' ∈ Finset.range T, η t' := by
    dsimp [η]; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (harmonic_sum_ge T) hη₀.le
  have hJ₀ := mseLoss_nonneg σ (deltaScale L) x y α₀
  have hneg_c : -(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hexp_le : Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t' ∈ Finset.range T, η t') ≤
      Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * (η₀ * Real.log ((T : ℝ) + 1))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hge hneg_c)
  exact add_le_add (mul_le_mul_of_nonneg_right hexp_le hJ₀) le_rfl

/-- Remark `rmk:learning-rates` (`ε`-convergence for decaying `η₀ / (t + 1)` learning rate):
for `ε > 0`, depth `L = Ω(ε^{-32 N d e^{2 c₀}})` and
`T_L^decay = ⌊exp((d η₀)⁻¹ log L - 1)⌋ = Θ(exp(32 N e^{2 c₀} η₀⁻¹ log(1/ε)))` iterations reach
`J_L(A(T_L^decay)) < ε`. -/
theorem learning_rates_decay_lt_eps {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    {η₀ ε : ℝ} (hη₀ : 0 < η₀)
    (hη₀_ub : η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀)) (hε : 0 < ε) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ {L : ℕ}, L₀ ≤ L →
      ∀ {α₀ : ParamSpace L d},
        HasSmallInitWeights N c₀ α₀ → HasSmallInitialLoss σ c₀ x y α₀ →
        let T := Nat.floor (Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1))
        let η : ℕ → ℝ := fun t ↦ η₀ * ((t : ℝ) + 1)⁻¹
        mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ T) < ε := by
  obtain ⟨L₁, hL₁, hgc⟩ := global_convergence hN hd hσ hc₀ hdata
  let Jcap : ℝ := (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
    (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀)
  let K : ℝ := max (3 * Jcap) (204 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Jcap)
  let Mexp : ℝ := 32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀)
  let L₂ : ℕ := Nat.ceil ((2 * K / ε + 1) ^ Mexp)
  refine ⟨max L₁ (max 3 (L₂ + 1)), by positivity, fun {L} hL {α₀} hinit hloss ↦ ?_⟩
  dsimp only
  let T := Nat.floor (Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1))
  let η : ℕ → ℝ := fun t ↦ η₀ * ((t : ℝ) + 1)⁻¹
  have hL_L₁ : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL3 : 3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_L₂ : L₂ + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hM_pos : 0 < Mexp := by dsimp [Mexp]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le (by dsimp [Jcap]; positivity) (le_max_left _ _)
  have hL_pow := rpow_neg_inv_lt_of_ceil_lt hK_pos hε hM_pos hL_L₂
  obtain ⟨hη_nn, hη_ub⟩ := decay_step_bounds hη₀ hη₀_ub T
  obtain ⟨hsum_ub, hsum_lb⟩ := decay_sum_bounds hd hL3 hη₀
  have hconv := hgc hL_L₁ hinit hloss hη_nn hη_ub hsum_ub T le_rfl
  exact loss_lt_eps_of_sum_lb hN hd hc₀ hL3 hloss hsum_ub hη₀_ub hsum_lb hconv hL_pow

private lemma exists_complexity_depth {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (L₁ : ℕ) :
    ∃ C_L > 0, ∃ C_T > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∀ {η₀ : ℝ}, 0 < η₀ → η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀) →
      ∃ L : ℕ, L₁ ≤ L ∧ 3 ≤ L ∧
        ε ^ (-(32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))) ≤ (L : ℝ) ∧
        (L : ℝ) ≤ C_L * ε ^ (-(32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))) ∧
        32 * η₀⁻¹ * Real.log (1 / ε) ≤ ((d : ℝ) * η₀)⁻¹ * Real.log L ∧
        ((d : ℝ) * η₀)⁻¹ * Real.log L ≤ C_T * η₀⁻¹ * Real.log (1 / ε) ∧
        (let Jcap : ℝ := (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
          (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀)
        let K : ℝ := max (3 * Jcap) (204 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Jcap)
        let θ : ℝ := (32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))⁻¹
        (L : ℝ) ^ (-θ) < ε / (2 * K)) := by
  let Jcap : ℝ := (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
    (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀)
  let K : ℝ := max (3 * Jcap) (204 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Jcap)
  let K₁ : ℝ := max K (1 / 2 : ℝ)
  let Mexp : ℝ := 32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀)
  let C_L : ℝ := max (L₁ : ℝ) (max 3 ((2 * K₁ + 1) ^ Mexp + 2))
  let C_T : ℝ := 2 * Real.log C_L + Mexp
  have hJcap_pos : 0 < Jcap := by dsimp [Jcap]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hK1_pos : 0 < K₁ := lt_of_lt_of_le hK_pos (le_max_left _ _)
  have hK_le : K ≤ K₁ := le_max_left _ _
  have hK1_half : (1 / 2 : ℝ) ≤ K₁ := le_max_right _ _
  have hM_pos : 0 < Mexp := by dsimp [Mexp]; positivity
  have hCL_ge3 : 3 ≤ C_L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCL_pos : 0 < C_L := by linarith
  have hlogCL_ge1 : 1 ≤ Real.log C_L := by
    have h3 : Real.exp 1 ≤ C_L := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hCL_pos).mpr h3
  have hCT_pos : 0 < C_T := by dsimp [C_T]; linarith
  refine ⟨C_L, hCL_pos, C_T, hCT_pos, fun {ε} hε0 hε1 {η₀} hη₀ _ ↦ ?_⟩
  let L₂ : ℕ := Nat.ceil ((2 * K₁ / ε + 1) ^ Mexp)
  let L : ℕ := max L₁ (max 3 (L₂ + 1))
  have hL_L₁ : L₁ ≤ L := le_max_left _ _
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_L₂ : L₂ + 1 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hLpos : (0 : ℝ) < L := by positivity
  have hinv_ge2 : 2 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hinv_ge1 : 1 ≤ 1 / ε := by linarith
  have hrpow_eq : ε ^ (-Mexp) = (1 / ε) ^ Mexp := by
    rw [one_div, Real.inv_rpow hε0.le, Real.rpow_neg hε0.le]
  have hrpow_ge1 : 1 ≤ ε ^ (-Mexp) := by
    rw [hrpow_eq]
    exact Real.one_le_rpow hinv_ge1 hM_pos.le
  have hL_gt1 : (2 * K₁ / ε + 1) ^ Mexp < (L : ℝ) := by
    have hceil : (2 * K₁ / ε + 1) ^ Mexp ≤ L₂ := Nat.le_ceil _
    have hlt : (L₂ : ℝ) < L := by exact_mod_cast (by omega : L₂ < L)
    linarith
  have hL_lb : ε ^ (-Mexp) ≤ (L : ℝ) := by
    have h1 : 1 / ε ≤ 2 * K₁ / ε := div_le_div_of_nonneg_right (by linarith) hε0.le
    have h2 : (1 / ε) ^ Mexp ≤ (2 * K₁ / ε + 1) ^ Mexp :=
      Real.rpow_le_rpow (by positivity) (by linarith) hM_pos.le
    rw [hrpow_eq]
    exact h2.trans hL_gt1.le
  have hbase_le : 2 * K₁ / ε + 1 ≤ (2 * K₁ + 1) * (1 / ε) := by
    have h1 : 2 * K₁ / ε = (2 * K₁) * (1 / ε) := div_eq_mul_one_div _ _
    nlinarith
  have hpow_le : (2 * K₁ / ε + 1) ^ Mexp ≤ (2 * K₁ + 1) ^ Mexp * ε ^ (-Mexp) := by
    calc
      (2 * K₁ / ε + 1) ^ Mexp ≤ ((2 * K₁ + 1) * (1 / ε)) ^ Mexp :=
        Real.rpow_le_rpow (by positivity) hbase_le hM_pos.le
      _ = (2 * K₁ + 1) ^ Mexp * (1 / ε) ^ Mexp := Real.mul_rpow (by positivity) (by positivity)
      _ = (2 * K₁ + 1) ^ Mexp * ε ^ (-Mexp) := by rw [hrpow_eq]
  have hL2_le : (L₂ : ℝ) + 1 ≤ ((2 * K₁ + 1) ^ Mexp + 2) * ε ^ (-Mexp) := by
    have hceil : (L₂ : ℝ) < (2 * K₁ / ε + 1) ^ Mexp + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hL_cast : (L : ℝ) = max (L₁ : ℝ) (max (3 : ℝ) ((L₂ : ℝ) + 1)) := by
    dsimp [L]
    push_cast
    rfl
  have hL_ub : (L : ℝ) ≤ C_L * ε ^ (-Mexp) := by
    rw [hL_cast]
    refine max_le ?_ (max_le ?_ ?_)
    · exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hrpow_ge1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (le_mul_of_one_le_right (by norm_num) hrpow_ge1).trans
        (mul_le_mul_of_nonneg_right hCL_ge3 (by positivity))
    · exact hL2_le.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
  have hlog_inv : 1 ≤ 2 * Real.log (1 / ε) := by
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hhalf : (1 / 2 : ℝ) ≤ Real.log (1 / ε) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (hexp_half.trans hinv_ge2)
    linarith
  have hlog_L : Real.log L ≤ C_T * Real.log (1 / ε) := by
    have h1 : Real.log L ≤ Real.log (C_L * ε ^ (-Mexp)) := Real.log_le_log hLpos hL_ub
    rw [Real.log_mul hCL_pos.ne' (Real.rpow_pos_of_pos hε0 _).ne',
      Real.log_rpow hε0] at h1
    have hinv_eq : -Mexp * Real.log ε = Mexp * Real.log (1 / ε) := by
      rw [one_div, Real.log_inv]; ring
    have h2 : Real.log C_L ≤ (2 * Real.log C_L) * Real.log (1 / ε) := by nlinarith
    dsimp [C_T]
    linarith
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have hlog_lb : 32 * η₀⁻¹ * Real.log (1 / ε) ≤ ((d : ℝ) * η₀)⁻¹ * Real.log L := by
    have h1 : Mexp * Real.log (1 / ε) ≤ Real.log L := by
      have hr : Real.log (ε ^ (-Mexp)) = Mexp * Real.log (1 / ε) := by
        rw [Real.log_rpow hε0, one_div, Real.log_inv]; ring
      exact hr ▸ Real.log_le_log (Real.rpow_pos_of_pos hε0 _) hL_lb
    have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hexp1 : (1 : ℝ) ≤ Real.exp (2 * c₀) := Real.one_le_exp (by positivity)
    have hlog_nn : 0 ≤ Real.log (1 / ε) := by linarith
    calc
      32 * η₀⁻¹ * Real.log (1 / ε)
          = 32 * 1 * 1 * η₀⁻¹ * Real.log (1 / ε) := by ring
      _ ≤ 32 * (N : ℝ) * Real.exp (2 * c₀) * η₀⁻¹ * Real.log (1 / ε) := by gcongr
      _ = ((d : ℝ) * η₀)⁻¹ * (Mexp * Real.log (1 / ε)) := by
            dsimp [Mexp]; field_simp [hdne, hη₀.ne']
      _ ≤ ((d : ℝ) * η₀)⁻¹ * Real.log L := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlog_ub : ((d : ℝ) * η₀)⁻¹ * Real.log L ≤ C_T * η₀⁻¹ * Real.log (1 / ε) := by
    rw [mul_inv]
    have hlog_nn : 0 ≤ Real.log L := (one_le_log_of_three_le' hL3).trans' zero_le_one
    calc
      (d : ℝ)⁻¹ * η₀⁻¹ * Real.log L ≤ 1 * η₀⁻¹ * Real.log L := by gcongr
      _ = η₀⁻¹ * Real.log L := by rw [one_mul]
      _ ≤ η₀⁻¹ * (C_T * Real.log (1 / ε)) := mul_le_mul_of_nonneg_left hlog_L (by positivity)
      _ = C_T * η₀⁻¹ * Real.log (1 / ε) := by ring
  have hL_pow1 := rpow_neg_inv_lt_of_ceil_lt hK1_pos hε0 hM_pos hL_L₂
  have hL_pow : (L : ℝ) ^ (-Mexp⁻¹) < ε / (2 * K) :=
    hL_pow1.trans_le (div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith))
  exact ⟨L, hL_L₁, hL3, hL_lb, hL_ub, hlog_lb, hlog_ub, hL_pow⟩

private lemma prod_inv_eta_log_ge {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {c₀ ε η₀ : ℝ}
    (hc₀ : 0 < c₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hη₀_ub : η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀)) :
    (80 : ℝ) ≤ η₀⁻¹ * Real.log (1 / ε) := by
  have hη_inv : (160 : ℝ) ≤ η₀⁻¹ := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have he10 : Real.exp (-10.5 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h160 : (160 : ℝ) ≤ 160 * N * d := by nlinarith
    have hinv_le : (160 * (N : ℝ) * (d : ℝ))⁻¹ ≤ (160 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ) < 160) h160
    have hle : η₀ ≤ (160 : ℝ)⁻¹ := by
      calc
        η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀) := hη₀_ub
        _ ≤ (160 : ℝ)⁻¹ * 1 := by gcongr
        _ = (160 : ℝ)⁻¹ := mul_one _
    exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 160) hη₀).mpr hle
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / ε) := by
    have hinv2 : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (hexp.trans hinv2)
  nlinarith

/-- Remark `rmk:learning-rates` (explicit constant-rate depth and iteration complexity):
there exist constants `C_L, c_T, C_T > 0` independent of `ε ∈ (0, 1 / 2]` and `η₀` such that depth
`L ∈ [ε^{-32 N d e^{2 c₀}}, C_L ε^{-32 N d e^{2 c₀}}]` and
`T_L^const = ⌊(d η₀)⁻¹ log L⌋ ∈ [c_T η₀⁻¹ log(1 / ε), C_T η₀⁻¹ log(1 / ε)]` achieve
`J_L(A(T_L^const)) < ε`. -/
theorem learning_rates_const_complexity {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y) :
    ∃ C_L > 0, ∃ c_T > 0, ∃ C_T > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∀ {η₀ : ℝ}, 0 < η₀ → η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀) →
      ∃ L : ℕ, 0 < L ∧
        ε ^ (-(32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))) ≤ (L : ℝ) ∧
        (L : ℝ) ≤ C_L * ε ^ (-(32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))) ∧
        ∀ {α₀ : ParamSpace L d},
          HasSmallInitWeights N c₀ α₀ → HasSmallInitialLoss σ c₀ x y α₀ →
          let T := Nat.floor (((d : ℝ) * η₀)⁻¹ * Real.log L)
          c_T * η₀⁻¹ * Real.log (1 / ε) ≤ (T : ℝ) ∧
          (T : ℝ) ≤ C_T * η₀⁻¹ * Real.log (1 / ε) ∧
          mseLoss σ (deltaScale L) x y
            (gdTrajectory σ (deltaScale L) x y (fun _ ↦ η₀) α₀ T) < ε := by
  obtain ⟨L₁, _, hgc⟩ := global_convergence hN hd hσ hc₀ hdata
  obtain ⟨C_L, hCL, C_T, hCT, hex⟩ := exists_complexity_depth hN hd hc₀ L₁
  refine ⟨C_L, hCL, 16, by norm_num, C_T, hCT, fun {ε} hε0 hε1 {η₀} hη₀ hη₀_ub ↦ ?_⟩
  obtain ⟨L, hL_L₁, hL3, hL_lb, hL_ub, hlog_lb, hlog_ub, hL_pow⟩ :=
    hex hε0 hε1 hη₀ hη₀_ub
  refine ⟨L, by omega, hL_lb, hL_ub, fun {α₀} hinit hloss ↦ ?_⟩
  dsimp only
  let T := Nat.floor (((d : ℝ) * η₀)⁻¹ * Real.log L)
  have hprod_ge := prod_inv_eta_log_ge hN hd hc₀ hε0 hε1 hη₀ hη₀_ub
  have hT_lb : 16 * η₀⁻¹ * Real.log (1 / ε) ≤ (T : ℝ) := by
    have hlt : ((d : ℝ) * η₀)⁻¹ * Real.log L < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hT_ub : (T : ℝ) ≤ C_T * η₀⁻¹ * Real.log (1 / ε) :=
    (Nat.floor_le (by positivity)).trans hlog_ub
  have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hsum_eq : ∑ _t ∈ Finset.range T, η₀ = (T : ℝ) * η₀ := by simp
  have hsum_ub : ∑ _t ∈ Finset.range T, η₀ ≤ (d : ℝ)⁻¹ * Real.log L := by
    rw [hsum_eq]
    have hfl : (T : ℝ) ≤ ((d : ℝ) * η₀)⁻¹ * Real.log L := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right hfl hη₀.le).trans_eq ?_
    field_simp [hdne, hη₀.ne']
  have hsum_lb : (d : ℝ)⁻¹ * Real.log L - η₀ ≤ ∑ _t ∈ Finset.range T, η₀ := by
    rw [hsum_eq]
    have hlt : ((d : ℝ) * η₀)⁻¹ * Real.log L < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hlt hη₀
    have heq : (((d : ℝ) * η₀)⁻¹ * Real.log L) * η₀ = (d : ℝ)⁻¹ * Real.log L := by
      field_simp [hdne, hη₀.ne']
    linarith
  have hconv := hgc hL_L₁ hinit hloss (fun _ _ ↦ hη₀.le) (fun _ _ ↦ hη₀_ub) hsum_ub T le_rfl
  exact ⟨hT_lb, hT_ub,
    loss_lt_eps_of_sum_lb hN hd hc₀ hL3 hloss hsum_ub hη₀_ub hsum_lb hconv hL_pow⟩

/-- Remark `rmk:learning-rates` (explicit decaying-rate depth and iteration complexity):
there exist constants `C_L, c_T, C_T > 0` independent of `ε ∈ (0, 1 / 2]` and `η₀` such that depth
`L ∈ [ε^{-32 N d e^{2 c₀}}, C_L ε^{-32 N d e^{2 c₀}}]` and
`T_L^decay = ⌊exp((d η₀)⁻¹ log L - 1)⌋ ∈ [exp(c_T η₀⁻¹ log(1 / ε)), exp(C_T η₀⁻¹ log(1 / ε))]`
achieve `J_L(A(T_L^decay)) < ε`. -/
theorem learning_rates_decay_complexity {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y) :
    ∃ C_L > 0, ∃ c_T > 0, ∃ C_T > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∀ {η₀ : ℝ}, 0 < η₀ → η₀ ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀) →
      ∃ L : ℕ, 0 < L ∧
        ε ^ (-(32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))) ≤ (L : ℝ) ∧
        (L : ℝ) ≤ C_L * ε ^ (-(32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))) ∧
        ∀ {α₀ : ParamSpace L d},
          HasSmallInitWeights N c₀ α₀ → HasSmallInitialLoss σ c₀ x y α₀ →
          let T := Nat.floor (Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1))
          let η : ℕ → ℝ := fun t ↦ η₀ * ((t : ℝ) + 1)⁻¹
          Real.exp (c_T * η₀⁻¹ * Real.log (1 / ε)) ≤ (T : ℝ) ∧
          (T : ℝ) ≤ Real.exp (C_T * η₀⁻¹ * Real.log (1 / ε)) ∧
          mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ T) < ε := by
  obtain ⟨L₁, _, hgc⟩ := global_convergence hN hd hσ hc₀ hdata
  obtain ⟨C_L, hCL, C_T, hCT, hex⟩ := exists_complexity_depth hN hd hc₀ L₁
  refine ⟨C_L, hCL, 30, by norm_num, C_T, hCT, fun {ε} hε0 hε1 {η₀} hη₀ hη₀_ub ↦ ?_⟩
  obtain ⟨L, hL_L₁, hL3, hL_lb, hL_ub, hlog_lb, hlog_ub, hL_pow⟩ :=
    hex hε0 hε1 hη₀ hη₀_ub
  refine ⟨L, by omega, hL_lb, hL_ub, fun {α₀} hinit hloss ↦ ?_⟩
  dsimp only
  let T := Nat.floor (Real.exp (((d : ℝ) * η₀)⁻¹ * Real.log L - 1))
  let η : ℕ → ℝ := fun t ↦ η₀ * ((t : ℝ) + 1)⁻¹
  have hprod_ge := prod_inv_eta_log_ge hN hd hc₀ hε0 hε1 hη₀ hη₀_ub
  have hT_lb : Real.exp (30 * η₀⁻¹ * Real.log (1 / ε)) ≤ (T : ℝ) := by
    set u : ℝ := ((d : ℝ) * η₀)⁻¹ * Real.log L - 1
    have hu2 : 2 ≤ u := by linarith
    have hexp2 : (2 : ℝ) ≤ Real.exp u := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h2.trans (Real.exp_le_exp.mpr (by linarith))
    have hlt : Real.exp u < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhalf : (1 / 2 : ℝ) * Real.exp u ≤ (T : ℝ) := by linarith
    have hexp_m1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have h1 : Real.exp (30 * η₀⁻¹ * Real.log (1 / ε)) ≤ Real.exp (-1 + u) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hexp_m1 (Real.exp_pos u).le).trans hhalf)
  have hT_ub : (T : ℝ) ≤ Real.exp (C_T * η₀⁻¹ * Real.log (1 / ε)) :=
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨hη_nn, hη_ub⟩ := decay_step_bounds hη₀ hη₀_ub T
  obtain ⟨hsum_ub, hsum_lb⟩ := decay_sum_bounds hd hL3 hη₀
  have hconv := hgc hL_L₁ hinit hloss hη_nn hη_ub hsum_ub T le_rfl
  exact ⟨hT_lb, hT_ub,
    loss_lt_eps_of_sum_lb hN hd hc₀ hL3 hloss hsum_ub hη₀_ub hsum_lb hconv hL_pow⟩

/-- Erratum witness for Remark `rmk:learning-rates`: for any constant `C > 0` and initial loss
`J₀ > 0`, choosing depth `L ≤ C / ε` cannot make the upper bound of `Theorem 3.5` fall below `ε`
as `ε → 0⁺`, since condition `\eqref{eq:lr_bounds}` restricts the theorem's decay term to
`L^{-(32 N d e^{2 c₀})⁻¹} J₀`. -/
theorem theorem_rhs_gt_eps_of_le_div_eps {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {c₀ J₀ C : ℝ}
    (hc₀ : 0 < c₀) (hJ₀ : 0 < J₀) (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (L : ℕ) (η : ℕ → ℝ) (T : ℕ),
      1 ≤ L → (L : ℝ) ≤ C / ε →
      (∀ t < T, 0 ≤ η t) → ∑ t ∈ Finset.range T, η t ≤ (d : ℝ)⁻¹ * Real.log L →
      ε < Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t ∈ Finset.range T, η t) * J₀ +
        34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
          (∑ t ∈ Finset.range T, η t) * (L : ℝ)⁻¹ * J₀ := by
  let θ : ℝ := (32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀))⁻¹
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hNd1 : (1 : ℝ) ≤ (N : ℝ) * d := by nlinarith
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt1 : θ < 1 := by
    have hexp1 : 1 ≤ Real.exp (2 * c₀) := Real.one_le_exp (by positivity)
    have h1 : (1 : ℝ) ≤ (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀) := by nlinarith
    have hbig : 1 < 32 * (N : ℝ) * (d : ℝ) * Real.exp (2 * c₀) := by linarith
    exact inv_lt_one_of_one_lt₀ hbig
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  let B : ℝ := C ^ (-θ) * J₀
  have hB_pos : 0 < B := by positivity
  refine ⟨B ^ (1 - θ)⁻¹, by positivity, fun ε hε L η T hL1 hLC hη_nn hη_sum ↦ ?_⟩
  have hLpos : (0 : ℝ) < L := by positivity
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, η t :=
    Finset.sum_nonneg fun t ht ↦ hη_nn t (Finset.mem_range.mp ht)
  have hterm2_nn : 0 ≤ 34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
      (∑ t ∈ Finset.range T, η t) * (L : ℝ)⁻¹ * J₀ := by positivity
  have hexp_ge : (L : ℝ) ^ (-θ) * J₀ ≤
      Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t ∈ Finset.range T, η t) * J₀ := by
    have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have hmul := mul_le_mul_of_nonneg_left hη_sum (by positivity :
      0 ≤ (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀))
    have heq : (32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ((d : ℝ)⁻¹ * Real.log L) =
        θ * Real.log L := by
      dsimp [θ]
      rw [show -2 * c₀ = -(2 * c₀) by ring, Real.exp_neg]
      field_simp [hdne, (Nat.cast_pos.mpr hN).ne', (Real.exp_pos (2 * c₀)).ne']
    have h1 : -(θ * Real.log L) ≤
        -(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t ∈ Finset.range T, η t := by linarith
    have hexp := Real.exp_le_exp.mpr h1
    rw [show -(θ * Real.log L) = Real.log L * (-θ) by ring, ← Real.rpow_def_of_pos hLpos] at hexp
    exact mul_le_mul_of_nonneg_right hexp hJ₀.le
  have hrpow_L : (C / ε) ^ (-θ) ≤ (L : ℝ) ^ (-θ) := by
    rw [Real.rpow_neg (div_nonneg hC.le hε.1.le), Real.rpow_neg hLpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hLpos θ) (Real.rpow_le_rpow hLpos.le hLC hθ_pos.le)
  have hsplit_C : (C / ε) ^ (-θ) * J₀ = B * ε ^ θ := by
    rw [div_eq_mul_inv, Real.mul_rpow hC.le (inv_nonneg.mpr hε.1.le),
      Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le, neg_neg]
    dsimp [B]; ring
  have hε_pow : ε ^ (1 - θ) < B := by
    have h1 := Real.rpow_lt_rpow hε.1.le hε.2 h1θ_pos
    rw [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ h1θ_pos.ne', Real.rpow_one] at h1
    exact h1
  have hε_eq : ε = ε ^ (1 - θ) * ε ^ θ := by
    rw [← Real.rpow_add hε.1, sub_add_cancel, Real.rpow_one]
  have hε_lt : ε < B * ε ^ θ := by
    nth_rw 1 [hε_eq]
    exact mul_lt_mul_of_pos_right hε_pow (Real.rpow_pos_of_pos hε.1 θ)
  linarith [mul_le_mul_of_nonneg_right hrpow_L hJ₀.le]

/-! ### 3. Joint Non-Vacuity Witness on `Real.tanh` -/

private def convWitnessU : ℝ := 1 / 10000000

private def convWitnessX : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 (1 : ℝ)
  | 1 => EuclideanSpace.single 1 (1 : ℝ)

private def convWitnessY : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 (1 : ℝ)
  | 1 =>
      EuclideanSpace.single 0 ((2 * convWitnessU) / (1 + convWitnessU ^ 2)) +
        EuclideanSpace.single 1 ((1 - convWitnessU ^ 2) / (1 + convWitnessU ^ 2))

private lemma convWitness_separated : IsSeparatedUnitData 1 convWitnessX convWitnessY := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;>
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [EuclideanSpace.real_norm_sq_eq]; simp [convWitnessX, PiLp.single_apply])
  · fin_cases i
    · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [EuclideanSpace.real_norm_sq_eq]; simp [convWitnessY, PiLp.single_apply])
    · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        simp [convWitnessY, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.single_apply,
          convWitnessU]; norm_num)
  · have hin : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (convWitnessX i) (convWitnessX j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [convWitnessX, EuclideanSpace.inner_single_left]
    rw [hin, abs_zero]
    positivity

private lemma hiddenState_zero_param_eq {L d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : hiddenState Real.tanh δ (0 : ParamSpace L d) x k = x := by
  induction k with
  | zero => rw [hiddenState_zero]
  | succ k ih =>
    by_cases hk : k < L
    · rw [hiddenState_succ _ _ _ _ hk, ih, weightLayer_zero, Matrix.zero_mulVec]
      ext m; simp [Real.tanh_zero]
    · rw [hiddenState_succ_of_le _ _ _ _ (not_lt.mp hk), ih]

/-- Concrete joint non-vacuity witness for `global_convergence`: on `N = 2`, `d = 2`,
`σ = Real.tanh`, `c₀ = 1`, orthogonal inputs and slightly rotated unit target (`0 < J₀`), all
standing hypotheses, learning-rate bounds, and `0 < J₀` hold simultaneously for `L ≥ max L₀ 3`
and `T ≥ 1`. -/
theorem convergence_witness_nonvacuous :
    ∃ (N d L T : ℕ) (σ : ℝ → ℝ) (c₀ : ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d))
      (α₀ : ParamSpace L d) (η : ℕ → ℝ),
      0 < N ∧ 0 < d ∧ 0 < L ∧ 0 < T ∧ 0 < c₀ ∧
      IsSmoothActivation σ ∧ IsSeparatedUnitData c₀ x y ∧
      HasSmallInitWeights N c₀ α₀ ∧ HasSmallInitialLoss σ c₀ x y α₀ ∧
      (∀ t < T, 0 < η t ∧ η t ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀)) ∧
      ∑ t ∈ Finset.range T, η t ≤ (d : ℝ)⁻¹ * Real.log L ∧
      0 < mseLoss σ (deltaScale L) x y α₀ ∧
      ∀ t ≤ T,
        mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤
          Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t' ∈ Finset.range t, η t') *
            mseLoss σ (deltaScale L) x y α₀ +
          34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
            (∑ t' ∈ Finset.range t, η t') * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀ := by
  obtain ⟨L₀, _, hgc⟩ :=
    global_convergence (by decide : 0 < 2) (by decide : 0 < 2) tanh_isSmoothActivation zero_lt_one
      convWitness_separated
  let L : ℕ := max L₀ 3
  let η₀ : ℝ := (160 * 2 * 2 : ℝ)⁻¹ * Real.exp (-10.5 * 1)
  have hη₀_pos : 0 < η₀ := by positivity
  have hmse0 : mseLoss Real.tanh (deltaScale L) convWitnessX convWitnessY (0 : ParamSpace L 2) =
      convWitnessU ^ 2 / (1 + convWitnessU ^ 2) := by
    have h0 : resnetOutput Real.tanh (deltaScale L) (0 : ParamSpace L 2) (convWitnessX 0) =
        convWitnessX 0 := by
      rw [resnetOutput_def]; exact hiddenState_zero_param_eq (deltaScale L) _ L
    have h1 : resnetOutput Real.tanh (deltaScale L) (0 : ParamSpace L 2) (convWitnessX 1) =
        convWitnessX 1 := by
      rw [resnetOutput_def]; exact hiddenState_zero_param_eq (deltaScale L) _ L
    rw [mseLoss_def, Fin.sum_univ_two, sampleLoss_def, sampleLoss_def, h0, h1]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, convWitnessX,
      convWitnessY, PiLp.single_apply, Fin.isValue, PiLp.add_apply, convWitnessU]
    norm_num
  have hinit0 : HasSmallInitWeights 2 1 (0 : ParamSpace L 2) := by
    rw [hasSmallInitWeights_def]
    intro k m
    have h0 : WithLp.toLp 2 ((weightLayer (0 : ParamSpace L 2) k) m) = 0 := by
      ext n; simp
    rw [h0, norm_zero]
    positivity
  have hloss0 : HasSmallInitialLoss Real.tanh 1 convWitnessX convWitnessY (0 : ParamSpace L 2) := by
    rw [hasSmallInitialLoss_def, hmse0]
    have hexp_lb : ((4 : ℝ) ^ 11)⁻¹ ≤ Real.exp (-8.2 * 1) := by
      have h4 : Real.exp (8.2 * 1) ≤ (4 : ℝ) ^ 11 := by
        have h34 : Real.exp (3 / 4 : ℝ) ≤ 4 := by
          have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4)
            (by linarith [Real.add_one_le_exp (-(3 / 4 : ℝ))] :
              (1 / 4 : ℝ) ≤ Real.exp (-(3 / 4 : ℝ)))
          rw [Real.exp_neg, one_div, inv_inv] at hinv; linarith
        calc
          Real.exp (8.2 * 1) ≤ Real.exp ((11 : ℕ) * (3 / 4 : ℝ)) :=
            Real.exp_le_exp.mpr (by norm_num)
          _ = (Real.exp (3 / 4 : ℝ)) ^ 11 := by rw [Real.exp_nat_mul]
          _ ≤ 4 ^ 11 := pow_le_pow_left₀ (Real.exp_pos _).le h34 11
      rw [show (-8.2 : ℝ) * 1 = -(8.2 * 1) by norm_num, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h4
    have hnum : convWitnessU ^ 2 / (1 + convWitnessU ^ 2) ≤
        (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * ((2 : ℕ) : ℝ) ^ (-(2 : ℤ)) *
          ((2 : ℕ) : ℝ) ^ (-(1 : ℤ)) * (1 : ℝ) ^ 2 * ((4 : ℝ) ^ 11)⁻¹ := by
      norm_num [convWitnessU]
    exact hnum.trans (by gcongr)
  have hL3 : 3 ≤ L := le_max_right _ _
  have hsum_le : ∑ _t ∈ Finset.range 1, η₀ ≤ (2 : ℝ)⁻¹ * Real.log L := by
    rw [Finset.sum_range_one]
    have hlog1 : 1 ≤ Real.log L := one_le_log_of_three_le' hL3
    have hη_le : η₀ ≤ (2 : ℝ)⁻¹ := by
      have hexp1 : Real.exp (-10.5 * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      dsimp [η₀]; norm_num; linarith
    nlinarith
  have hconv := hgc (le_max_left _ _ : L₀ ≤ L) hinit0 hloss0 (fun _ _ ↦ hη₀_pos.le)
    (fun _ _ ↦ le_rfl) hsum_le
  refine ⟨2, 2, L, 1, Real.tanh, 1, convWitnessX, convWitnessY, 0, fun _ ↦ η₀,
    by decide, by decide, by omega, by decide, zero_lt_one, tanh_isSmoothActivation,
    convWitness_separated, hinit0, hloss0, fun _ _ ↦ ⟨hη₀_pos, le_rfl⟩, hsum_le, ?_, hconv⟩
  rw [hmse0]; norm_num [convWitnessU]

end Papers.arxiv_2204_07261
