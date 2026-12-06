module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2209_12845.LittlewoodAverage
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Littlewood's $\Omega_{\pm}$ Oscillation for $\psi_k(x)$ (`arXiv:2209.12845`)

This module formalizes Littlewood's $\Omega_{\pm}$ oscillation for $\psi_k(x) - x^{k+1}/(k+1)$
under the Riemann Hypothesis (`main.tex:267–272`) using `Lemma \ref{Lemma6}` (`LittlewoodAverage`)
and Dirichlet's simultaneous Diophantine approximation theorem (`TauCeti.simultaneous_dirichlet`).

## Main declarations

- `Papers.arxiv_2209_12845.littlewood_psiPow_sub` and
  `Papers.arxiv_2209_12845.littlewood_psiPow_sub_of_rh`: under the Riemann Hypothesis and
  $k \ge -1/2$, $\psi_k(x) - x^{k+1}/(k+1) = \Omega_{\pm}(x^{k+1/2} \log\log\log x)$.

## Source correspondence

- `main.tex` (lines 267–272, `Theorem 1` proof):
  `littlewood_psiPow_sub`, `littlewood_psiPow_sub_of_rh`.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2209_12845

public section

/-! ### 1. Trigonometric Zero-Sum Kernel and Tail Estimates -/

private noncomputable def zeroSinKernel (δ u : ℝ) : ℝ :=
  ∑' n : ℕ,
    (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
      (Real.sin (Complex.zetaZeroPosOrd n * u) / Complex.zetaZeroPosOrd n)

private lemma thirteen_le_zetaZeroPosOrd (n : ℕ) : 13 ≤ Complex.zetaZeroPosOrd n := by
  have h0 : 13 ≤ Complex.zetaZeroPosOrd 0 := by
    by_contra hlt; push Not at hlt
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip (Complex.upperHalfZetaZeroEquivNat 0).1
    have hξ := Complex.zetaEntireCompletion_zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1
    have hne0 := Complex.zetaZeroVal_ne_zero (Complex.upperHalfZetaZeroEquivNat 0).1
    have hne1 : Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1 ≠ 1 :=
      fun h ↦ by simp [h] at hstrip
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hne0 hne1] at hξ
    have hcomp0 : completedRiemannZeta
        (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1) = 0 :=
      (mul_eq_zero.mp hξ).resolve_left (mul_ne_zero hne0 (sub_ne_zero.mpr hne1))
    have hζ : riemannZeta (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1) = 0 := by
      rw [riemannZeta_def_of_ne_zero hne0, hcomp0, zero_div]
    have him0 : (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1).im =
        Complex.zetaZeroPosOrd 0 := rfl
    have habs : |(Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1).im| ≤ 9019 := by
      rw [him0, abs_of_pos (Complex.zetaZeroPosOrd_pos 0)]; linarith
    have h13 := (ExplicitPrimeAbundancy.riemannHypothesis_9019 hζ hstrip.1 habs).2
    rw [him0, abs_of_pos (Complex.zetaZeroPosOrd_pos 0)] at h13
    linarith
  exact h0.trans (Complex.zetaZeroPosOrd_mono (Nat.zero_le n))

private lemma summable_inv_zetaZeroPosOrd_sq :
    Summable (fun n : ℕ ↦ 1 / Complex.zetaZeroPosOrd n ^ 2) := by
  refine (Complex.summable_inv_quarter_add_zetaZeroPosOrd_sq.mul_left 2).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  have ht : 13 ≤ Complex.zetaZeroPosOrd n := thirteen_le_zetaZeroPosOrd n
  have hden : 1 / 4 + Complex.zetaZeroPosOrd n ^ 2 ≤ 2 * Complex.zetaZeroPosOrd n ^ 2 := by
    nlinarith
  have h1 := one_div_le_one_div_of_le (by positivity) hden
  linarith [show 2 * (1 / (2 * Complex.zetaZeroPosOrd n ^ 2)) =
    1 / Complex.zetaZeroPosOrd n ^ 2 by ring]

private lemma summable_zeroSinKernel_term {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    Summable (fun n : ℕ ↦
      (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
        (Real.sin (Complex.zetaZeroPosOrd n * u) / Complex.zetaZeroPosOrd n)) := by
  refine (summable_inv_zetaZeroPosOrd_sq.mul_left δ⁻¹).of_norm_bounded fun n ↦ ?_
  have ht : 13 ≤ Complex.zetaZeroPosOrd n := thirteen_le_zetaZeroPosOrd n
  have ht_pos : 0 < Complex.zetaZeroPosOrd n := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_of_pos (mul_pos ht_pos hδ),
    abs_of_pos ht_pos]
  have h1 : |Real.sin (Complex.zetaZeroPosOrd n * δ)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin (Complex.zetaZeroPosOrd n * u)| ≤ 1 := Real.abs_sin_le_one _
  calc |Real.sin (Complex.zetaZeroPosOrd n * δ)| / (Complex.zetaZeroPosOrd n * δ) *
          (|Real.sin (Complex.zetaZeroPosOrd n * u)| / Complex.zetaZeroPosOrd n)
      ≤ (1 / (Complex.zetaZeroPosOrd n * δ)) * (1 / Complex.zetaZeroPosOrd n) := by gcongr
    _ = δ⁻¹ * (1 / Complex.zetaZeroPosOrd n ^ 2) := by ring

private lemma tsum_upperHalf_eq_zeroSinKernel {x δ : ℝ} (_hx : 0 < x) :
    (∑' i : Complex.UpperHalfZetaZeroIdx,
      let γ := (Complex.zetaZeroVal i.1).im
      (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ)) =
    zeroSinKernel δ (Real.log x) := by
  rw [← Complex.upperHalfZetaZeroEquivNat.tsum_eq]
  rfl

private lemma zeroSinKernel_neg {δ : ℝ} (_hδ : 0 < δ) (u : ℝ) :
    zeroSinKernel δ (-u) = -zeroSinKernel δ u := by
  dsimp only [zeroSinKernel]
  have heq : (fun n : ℕ ↦
      (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
        (Real.sin (Complex.zetaZeroPosOrd n * (-u)) / Complex.zetaZeroPosOrd n)) =
      fun n : ℕ ↦
        -((Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
          (Real.sin (Complex.zetaZeroPosOrd n * u) / Complex.zetaZeroPosOrd n)) := by
    ext n; rw [mul_neg, Real.sin_neg, neg_div, mul_neg]
  rw [heq, tsum_neg]

private lemma abs_zeroSinKernel_sub_trunc_le (K : ℕ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    |zeroSinKernel δ u - ∑ n ∈ Finset.range K,
      (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
        (Real.sin (Complex.zetaZeroPosOrd n * u) / Complex.zetaZeroPosOrd n)| ≤
      Complex.zetaZeroTail K / δ := by
  dsimp only [zeroSinKernel]
  have hsum := summable_zeroSinKernel_term hδ u
  have hsplit := hsum.sum_add_tsum_nat_add K
  rw [← hsplit, add_sub_cancel_left]
  have htail_sum : Summable (fun n : ℕ ↦ 2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)) :=
    ((Complex.summable_inv_quarter_add_zetaZeroPosOrd_sq.comp_injective
      (add_left_injective K)).mul_left 2).congr fun n ↦ by simp [div_eq_mul_inv]
  have hpt : ∀ n : ℕ,
      ‖(Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) / (Complex.zetaZeroPosOrd (n + K) * δ)) *
          (Real.sin (Complex.zetaZeroPosOrd (n + K) * u) / Complex.zetaZeroPosOrd (n + K))‖ ≤
        δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)) := by
    intro n
    have ht : 13 ≤ Complex.zetaZeroPosOrd (n + K) := thirteen_le_zetaZeroPosOrd (n + K)
    have ht_pos : 0 < Complex.zetaZeroPosOrd (n + K) := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_of_pos (mul_pos ht_pos hδ),
      abs_of_pos ht_pos]
    have h1 : |Real.sin (Complex.zetaZeroPosOrd (n + K) * δ)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |Real.sin (Complex.zetaZeroPosOrd (n + K) * u)| ≤ 1 := Real.abs_sin_le_one _
    have hden : 1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2 ≤
        2 * Complex.zetaZeroPosOrd (n + K) ^ 2 := by nlinarith
    have hinv := one_div_le_one_div_of_le (by positivity) hden
    calc |Real.sin (Complex.zetaZeroPosOrd (n + K) * δ)| / (Complex.zetaZeroPosOrd (n + K) * δ) *
            (|Real.sin (Complex.zetaZeroPosOrd (n + K) * u)| / Complex.zetaZeroPosOrd (n + K))
        ≤ (1 / (Complex.zetaZeroPosOrd (n + K) * δ)) * (1 / Complex.zetaZeroPosOrd (n + K)) := by
          gcongr
      _ = δ⁻¹ * (2 * (1 / (2 * Complex.zetaZeroPosOrd (n + K) ^ 2))) := by ring
      _ ≤ δ⁻¹ * (2 * (1 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2))) := by gcongr
      _ = δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)) := by ring
  calc |∑' n : ℕ,
          (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) / (Complex.zetaZeroPosOrd (n + K) * δ)) *
            (Real.sin (Complex.zetaZeroPosOrd (n + K) * u) / Complex.zetaZeroPosOrd (n + K))|
      ≤ ∑' n : ℕ,
          ‖(Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) / (Complex.zetaZeroPosOrd (n + K) * δ)) *
            (Real.sin (Complex.zetaZeroPosOrd (n + K) * u) / Complex.zetaZeroPosOrd (n + K))‖ :=
        norm_tsum_le_tsum_norm ((htail_sum.mul_left δ⁻¹).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) hpt)
    _ ≤ ∑' n : ℕ, δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)) :=
        Summable.tsum_le_tsum hpt
          ((htail_sum.mul_left δ⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt)
          (htail_sum.mul_left δ⁻¹)
    _ = Complex.zetaZeroTail K / δ := by
        rw [tsum_mul_left, ← Complex.zetaZeroTail_def, div_eq_inv_mul]

private lemma sin_ge_half_mul_of_nonneg_of_le_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    θ / 2 ≤ Real.sin θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · simp
  · have hcube := Real.sin_gt_sub_cube hpos
    nlinarith [sq_nonneg θ]

/-! ### 2. Diophantine Approximation and Littlewood $\Omega_{\pm}$ for $\psi_k(x)$ -/

private lemma exists_T_delta_K_tail_bound (X₀ : ℝ) :
    ∃ (T δ : ℝ) (K₁ K : ℕ),
      100 ≤ T ∧ 2050 ≤ Real.log T ∧ δ = 1 / (2 * T) ∧
      Real.log (max X₀ 2 + 10) + 10 ≤ T ∧
      K₁ = Complex.zetaZeroCount T ∧
      K₁ ≤ K ∧
      (T / (4 * Real.pi)) * Real.log T ≤ (K₁ : ℝ) ∧
      (1 : ℝ) ≤ (K : ℝ) ∧
      Complex.zetaZeroTail K / δ ≤ (1 / (256 * Real.pi)) * Real.log T ∧
      (K : ℝ) ≤ T ^ 4 := by
  let M₀ : ℕ := 200000
  have hM₀_val : (M₀ : ℝ) = 200000 := by norm_num [M₀]
  have htail_ev : ∀ᶠ K : ℕ in atTop,
      Complex.zetaZeroTail K ≤ (Real.log (K : ℝ)) ^ 2 / (K : ℝ) := by
    have hlim := Complex.tendsto_zetaZeroTail_div
    have hlt : ∀ᶠ K : ℕ in atTop,
        Complex.zetaZeroTail K / ((Real.log (K : ℝ)) ^ 2 / (2 * Real.pi ^ 2 * (K : ℝ))) < 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hlt, eventually_ge_atTop 3] with K hK hK3
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    have hden_pos : 0 < (Real.log (K : ℝ)) ^ 2 / (2 * Real.pi ^ 2 * (K : ℝ)) := by positivity
    have h1 := (div_lt_iff₀ hden_pos).mp hK
    have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    calc Complex.zetaZeroTail K
        ≤ 2 * ((Real.log (K : ℝ)) ^ 2 / (2 * Real.pi ^ 2 * (K : ℝ))) := h1.le
      _ = (Real.log (K : ℝ)) ^ 2 / (Real.pi ^ 2 * (K : ℝ)) := by ring
      _ ≤ (Real.log (K : ℝ)) ^ 2 / (1 * (K : ℝ)) := by gcongr
      _ = (Real.log (K : ℝ)) ^ 2 / (K : ℝ) := by ring
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp htail_ev
  have hN_asymp : ∀ᶠ U : ℝ in atTop,
      (U / (4 * Real.pi)) * Real.log U ≤ (Complex.zetaZeroCount U : ℝ) ∧
        (Complex.zetaZeroCount U : ℝ) ≤ U * Real.log U := by
    filter_upwards [eventually_ge_atTop (Real.exp 20)] with U hU
    have hexp1_52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.quadratic_le_exp_of_nonneg zero_le_one
      linarith
    have hexp20 : (1000 : ℝ) < Real.exp 20 := by
      have h5 : (6 : ℝ) ≤ Real.exp 5 := by have := Real.add_one_le_exp 5; linarith
      have h10 : (36 : ℝ) ≤ Real.exp 5 * Real.exp 5 := by nlinarith
      have h20 : Real.exp 20 =
          (Real.exp 5 * Real.exp 5) * (Real.exp 5 * Real.exp 5) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    have hU10 : 10 ≤ U := by linarith
    have hU_pos : 0 < U := by linarith
    have hlogU : 20 ≤ Real.log U :=
      (Real.log_exp 20).symm.trans_le (Real.log_le_log (Real.exp_pos 20) hU)
    have hback := abs_le.mp (Complex.abs_zetaZeroCount_sub_main_le hU10)
    rw [Complex.riemannVonMangoldtMain_eq,
      Real.log_div hU_pos.ne' (by positivity)] at hback
    have he4_gt : (36 : ℝ) < Real.exp 4 := by
      have h2 : (25 / 4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      have h4 : Real.exp 4 =
          (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    have hlog_const_le : Real.log (2 * Real.pi * Real.exp 1) ≤ 4 := by
      have h1 : 2 * Real.pi * Real.exp 1 ≤ Real.exp 4 := by
        nlinarith [Real.pi_lt_four, Real.exp_one_lt_d9]
      exact (Real.log_le_log (by positivity) h1).trans_eq (Real.log_exp 4)
    have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hlo_step : (U / (4 * Real.pi)) * Real.log U ≤
        (U / (2 * Real.pi)) * (Real.log U - Real.log (2 * Real.pi * Real.exp 1)) +
          7 / 8 - (5 * Real.log U + 22) := by
      have h1 : (U / (2 * Real.pi)) * (Real.log U - Real.log (2 * Real.pi * Real.exp 1)) =
          (U / (4 * Real.pi)) * Real.log U +
            (U / (4 * Real.pi)) * (Real.log U - 2 * Real.log (2 * Real.pi * Real.exp 1)) := by ring
      have h2 : 12 ≤ Real.log U - 2 * Real.log (2 * Real.pi * Real.exp 1) := by linarith
      have h3 : (1000 : ℝ) / (4 * 4) ≤ U / (4 * Real.pi) := by
        have h1000U : (1000 : ℝ) ≤ U := by linarith
        calc (1000 : ℝ) / (4 * 4) ≤ U / (4 * 4) := by gcongr
          _ ≤ U / (4 * Real.pi) := by gcongr
      have h4 : 5 * Real.log U + 22 ≤ U := by
        have hlu : Real.log U ≤ U / 10 := by
          have h5 := Real.log_le_sub_one_of_pos (by positivity : 0 < U / 20)
          rw [Real.log_div hU_pos.ne' (by norm_num)] at h5
          have hlog20 : Real.log 20 ≤ 4 :=
            (Real.log_le_log (by positivity) (by linarith : (20 : ℝ) ≤ Real.exp 4)).trans_eq
              (Real.log_exp 4)
          linarith
        linarith
      nlinarith
    have hhi_step : (U / (2 * Real.pi)) * (Real.log U - Real.log (2 * Real.pi * Real.exp 1)) +
        7 / 8 + (5 * Real.log U + 22) ≤ U * Real.log U := by
      have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have h1 : U / (2 * Real.pi) ≤ U / 6 := div_le_div_of_nonneg_left hU_pos.le (by norm_num) h2pi
      have h2 : 0 ≤ Real.log (2 * Real.pi * Real.exp 1) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith [Real.pi_gt_three])
      have h3 : 5 * Real.log U + 22 ≤ (1 / 2) * (U * Real.log U) := by nlinarith
      nlinarith
    exact ⟨by linarith [hback.1], by linarith [hback.2]⟩
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp hN_asymp
  let T : ℝ := max (max (max 100 (Real.exp 2050)) (max U₀ (M₀ : ℝ)))
    (max (K₀ : ℝ) (Real.log (max X₀ 2 + 10) + 10))
  have hT_100 : 100 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT_exp : Real.exp 2050 ≤ T :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT_U₀ : U₀ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hT_M₀ : (M₀ : ℝ) ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hT_K₀ : (K₀ : ℝ) ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_X₀ : Real.log (max X₀ 2 + 10) + 10 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT_pos : 0 < T := by linarith
  have hlogT_ge2000 : 2050 ≤ Real.log T :=
    (Real.log_exp 2050).symm.trans_le (Real.log_le_log (Real.exp_pos 2050) hT_exp)
  have hlogT_pos : 0 < Real.log T := by linarith
  let δ : ℝ := 1 / (2 * T)
  have hδ_pos : 0 < δ := by positivity
  let K₁ : ℕ := Complex.zetaZeroCount T
  let K : ℕ := Complex.zetaZeroCount ((M₀ : ℝ) * T)
  have hK₁_le_K : K₁ ≤ K := Complex.zetaZeroCount_mono (by nlinarith)
  have hK₁_bounds := hU₀ T hT_U₀
  have hK_bounds := hU₀ ((M₀ : ℝ) * T) (by nlinarith)
  have hK_ge_T : T ≤ (K : ℝ) := by
    have hlogMT : 2050 ≤ Real.log ((M₀ : ℝ) * T) :=
      hlogT_ge2000.trans (Real.log_le_log hT_pos (by nlinarith))
    have h4pi : 4 * Real.pi ≤ 2050 := by linarith [Real.pi_lt_four]
    have h1 : (M₀ : ℝ) * T ≤ ((M₀ : ℝ) * T / (4 * Real.pi)) * Real.log ((M₀ : ℝ) * T) := by
      calc (M₀ : ℝ) * T = ((M₀ : ℝ) * T / 2050) * 2050 := by ring
        _ ≤ ((M₀ : ℝ) * T / (4 * Real.pi)) * Real.log ((M₀ : ℝ) * T) := by gcongr
    have h2 : T ≤ (M₀ : ℝ) * T := by nlinarith
    exact h2.trans (h1.trans hK_bounds.1)
  have hK_ge_K₀ : K₀ ≤ K := by exact_mod_cast hT_K₀.trans hK_ge_T
  have htail_bd : Complex.zetaZeroTail K / δ ≤ (1 / (256 * Real.pi)) * Real.log T := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hlogK_le : Real.log (K : ℝ) ≤ 2 * Real.log ((M₀ : ℝ) * T) := by
      have hK_le_sq : (K : ℝ) ≤ ((M₀ : ℝ) * T) ^ 2 := by
        have hlog_le : Real.log ((M₀ : ℝ) * T) ≤ (M₀ : ℝ) * T := Real.log_le_self (by positivity)
        calc (K : ℝ) ≤ ((M₀ : ℝ) * T) * Real.log ((M₀ : ℝ) * T) := hK_bounds.2
          _ ≤ ((M₀ : ℝ) * T) * ((M₀ : ℝ) * T) := by gcongr
          _ = ((M₀ : ℝ) * T) ^ 2 := by ring
      calc Real.log (K : ℝ) ≤ Real.log (((M₀ : ℝ) * T) ^ 2) := Real.log_le_log hK_pos hK_le_sq
        _ = 2 * Real.log ((M₀ : ℝ) * T) := by rw [Real.log_pow]; norm_num
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by linarith)
    have hlogMT_pos : 0 < Real.log ((M₀ : ℝ) * T) :=
      hlogT_pos.trans_le (Real.log_le_log hT_pos (by nlinarith))
    have htail1 : Complex.zetaZeroTail K ≤
        (16 * Real.pi * Real.log ((M₀ : ℝ) * T)) / ((M₀ : ℝ) * T) := by
      calc Complex.zetaZeroTail K ≤ (Real.log (K : ℝ)) ^ 2 / (K : ℝ) := hK₀ K hK_ge_K₀
        _ ≤ (2 * Real.log ((M₀ : ℝ) * T)) ^ 2 /
              (((M₀ : ℝ) * T / (4 * Real.pi)) * Real.log ((M₀ : ℝ) * T)) := by
            gcongr; exact hK_bounds.1
        _ = (16 * Real.pi * Real.log ((M₀ : ℝ) * T)) / ((M₀ : ℝ) * T) := by
            field_simp [hlogMT_pos.ne', hT_pos.ne', Real.pi_pos.ne']; ring
    have hlogMT_le_2T : Real.log ((M₀ : ℝ) * T) ≤ 2 * Real.log T := by
      calc Real.log ((M₀ : ℝ) * T) ≤ Real.log (T ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have hdiv_delta : Complex.zetaZeroTail K / δ = 2 * T * Complex.zetaZeroTail K := by
      dsimp only [δ]; field_simp [hT_pos.ne']
    rw [hdiv_delta]
    calc 2 * T * Complex.zetaZeroTail K
        ≤ 2 * T * ((16 * Real.pi * Real.log ((M₀ : ℝ) * T)) / ((M₀ : ℝ) * T)) := by
          gcongr
      _ = (32 * Real.pi / (M₀ : ℝ)) * Real.log ((M₀ : ℝ) * T) := by
          field_simp [hT_pos.ne']; ring
      _ ≤ (32 * Real.pi / (M₀ : ℝ)) * (2 * Real.log T) := by gcongr
      _ = (64 * Real.pi / (M₀ : ℝ)) * Real.log T := by ring
      _ ≤ (1 / (256 * Real.pi)) * Real.log T := by
          have hpi : Real.pi ≤ 3.2 := le_trans Real.pi_lt_d2.le (by norm_num)
          have hconst : (64 * Real.pi / (M₀ : ℝ)) ≤ 1 / (256 * Real.pi) := by
            calc 64 * Real.pi / (M₀ : ℝ) = 64 * Real.pi / 200000 := by rw [hM₀_val]
              _ ≤ 1 / (256 * 3.2) := by linarith [hpi]
              _ ≤ 1 / (256 * Real.pi) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hpi])
          exact mul_le_mul_of_nonneg_right hconst hlogT_pos.le
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) :=
    le_trans (by norm_num : (1 : ℝ) ≤ 100) (hT_100.trans hK_ge_T)
  have hK_le_T4 : (K : ℝ) ≤ T ^ 4 := by
    have hK_ub : (K : ℝ) ≤ (M₀ : ℝ) * T * Real.log ((M₀ : ℝ) * T) := hK_bounds.2
    have hlog_le : Real.log ((M₀ : ℝ) * T) ≤ (M₀ : ℝ) * T := Real.log_le_self (by positivity)
    have hT_200000 : (200000 : ℝ) ≤ T := by rw [← hM₀_val]; exact hT_M₀
    have hMT_nn : 0 ≤ (M₀ : ℝ) * T := by positivity
    have hMT_le : (M₀ : ℝ) * T ≤ T ^ 2 := by
      rw [hM₀_val]
      calc (200000 : ℝ) * T ≤ T * T := mul_le_mul_of_nonneg_right hT_200000 hT_pos.le
        _ = T ^ 2 := by ring
    calc (K : ℝ) ≤ ((M₀ : ℝ) * T) * Real.log ((M₀ : ℝ) * T) := hK_ub
      _ ≤ ((M₀ : ℝ) * T) * ((M₀ : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hlog_le hMT_nn
      _ ≤ T ^ 2 * T ^ 2 :=
          mul_le_mul hMT_le hMT_le hMT_nn (sq_nonneg T)
      _ = T ^ 4 := by ring
  exact ⟨T, δ, K₁, K, hT_100, hlogT_ge2000, rfl, hT_X₀, rfl, hK₁_le_K,
    hK₁_bounds.1, hK_ge1, htail_bd, hK_le_T4⟩

private lemma exists_y₁_zeroSinKernel_diff (X₀ : ℝ) :
    ∃ (T δ y₁ : ℝ) (K : ℕ),
      100 ≤ T ∧ 2050 ≤ Real.log T ∧ δ = 1 / (2 * T) ∧
      Real.log (max X₀ 2 + 10) + 10 ≤ T ∧
      (1 : ℝ) ≤ (K : ℝ) ∧
      Complex.zetaZeroTail K / δ ≤ (1 / (256 * Real.pi)) * Real.log T ∧
      (K : ℝ) ≤ T ^ 4 ∧
      1 ≤ y₁ ∧ y₁ ≤ (6 : ℝ) ^ K ∧
      (3 / (128 * Real.pi)) * Real.log T ≤
        zeroSinKernel δ (y₁ + δ) - zeroSinKernel δ (y₁ - δ) := by
  obtain ⟨T, δ, K₁, K, hT_100, hlogT_ge2000, hδ_eq, hT_X₀, hK₁_eq, hK₁_le_K,
    hK₁_lb, hK_ge1, htail_bd, hK_le_T4⟩ := exists_T_delta_K_tail_bound X₀
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := by linarith
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hK₁_bounds : (T / (4 * Real.pi)) * Real.log T ≤ (K₁ : ℝ) ∧ True := ⟨hK₁_lb, trivial⟩
  obtain ⟨m₁, y₁_int, hy₁_pos_int, hy₁_le_6K, hy₁_approx⟩ :=
    TauCeti.simultaneous_dirichlet
      (fun n : Fin K ↦ Complex.zetaZeroPosOrd n.1 / (2 * Real.pi))
      (Q := 6) (by norm_num)
  let y₁ : ℝ := (y₁_int : ℝ)
  have hy₁_ge1 : 1 ≤ y₁ := by
    dsimp only [y₁]; exact_mod_cast (show (1 : ℤ) ≤ y₁_int by omega)
  have hy₁_le : y₁ ≤ (6 : ℝ) ^ K := by
    simpa [y₁] using hy₁_le_6K
  have hcos_ge_half : ∀ n : Fin K, 1 / 2 ≤ Real.cos (Complex.zetaZeroPosOrd n.1 * y₁) := by
    intro n
    have happrox := hy₁_approx n
    set θ : ℝ := Complex.zetaZeroPosOrd n.1 * y₁ - 2 * Real.pi * (m₁ n : ℝ)
    have hθ_abs : |θ| ≤ Real.pi / 3 := by
      have h1 : Complex.zetaZeroPosOrd n.1 * y₁ - 2 * Real.pi * (m₁ n : ℝ) =
          -(2 * Real.pi * ((m₁ n : ℝ) - Complex.zetaZeroPosOrd n.1 / (2 * Real.pi) * y₁)) := by
        field_simp [Real.pi_pos.ne']; ring
      rw [show θ = Complex.zetaZeroPosOrd n.1 * y₁ - 2 * Real.pi * (m₁ n : ℝ) from rfl, h1,
        abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc 2 * Real.pi * |(m₁ n : ℝ) - Complex.zetaZeroPosOrd n.1 / (2 * Real.pi) * y₁|
          ≤ 2 * Real.pi * (6 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left happrox (by positivity)
        _ = Real.pi / 3 := by ring
    have hcos_eq : Real.cos (Complex.zetaZeroPosOrd n.1 * y₁) = Real.cos θ := by
      have harg : Complex.zetaZeroPosOrd n.1 * y₁ = θ + (m₁ n : ℤ) * (2 * Real.pi) := by
        dsimp only [θ]; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    rw [hcos_eq]
    have hcos_mono : Real.cos (Real.pi / 3) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
        (by linarith [Real.pi_pos]) hθ_abs
    rwa [Real.cos_pi_div_three] at hcos_mono
  have hdiff_lower : (3 / (128 * Real.pi)) * Real.log T ≤
      zeroSinKernel δ (y₁ + δ) - zeroSinKernel δ (y₁ - δ) := by
    have hsum_p := summable_zeroSinKernel_term hδ_pos (y₁ + δ)
    have hsum_m := summable_zeroSinKernel_term hδ_pos (y₁ - δ)
    rw [zeroSinKernel, zeroSinKernel, ← hsum_p.tsum_sub hsum_m]
    have hterm_eq : ∀ n : ℕ,
        (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
            (Real.sin (Complex.zetaZeroPosOrd n * (y₁ + δ)) / Complex.zetaZeroPosOrd n) -
          (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
            (Real.sin (Complex.zetaZeroPosOrd n * (y₁ - δ)) / Complex.zetaZeroPosOrd n) =
        2 * Real.cos (Complex.zetaZeroPosOrd n * y₁) *
          (Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
            (Complex.zetaZeroPosOrd n ^ 2 * δ)) := by
      intro n
      have hsin_diff : Real.sin (Complex.zetaZeroPosOrd n * (y₁ + δ)) -
          Real.sin (Complex.zetaZeroPosOrd n * (y₁ - δ)) =
          2 * Real.cos (Complex.zetaZeroPosOrd n * y₁) *
            Real.sin (Complex.zetaZeroPosOrd n * δ) := by
        have h1 : Complex.zetaZeroPosOrd n * (y₁ + δ) =
            Complex.zetaZeroPosOrd n * y₁ + Complex.zetaZeroPosOrd n * δ := by ring
        have h2 : Complex.zetaZeroPosOrd n * (y₁ - δ) =
            Complex.zetaZeroPosOrd n * y₁ - Complex.zetaZeroPosOrd n * δ := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      calc (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
              (Real.sin (Complex.zetaZeroPosOrd n * (y₁ + δ)) / Complex.zetaZeroPosOrd n) -
            (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
              (Real.sin (Complex.zetaZeroPosOrd n * (y₁ - δ)) / Complex.zetaZeroPosOrd n)
          = (Real.sin (Complex.zetaZeroPosOrd n * δ) /
              (Complex.zetaZeroPosOrd n ^ 2 * δ)) *
              (Real.sin (Complex.zetaZeroPosOrd n * (y₁ + δ)) -
                Real.sin (Complex.zetaZeroPosOrd n * (y₁ - δ))) := by ring
        _ = 2 * Real.cos (Complex.zetaZeroPosOrd n * y₁) *
              (Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
                (Complex.zetaZeroPosOrd n ^ 2 * δ)) := by rw [hsin_diff]; ring
    simp_rw [hterm_eq]
    have hsplit := ((hsum_p.sub hsum_m).congr (fun n ↦ hterm_eq n)).sum_add_tsum_nat_add K
    rw [← hsplit]
    have hhead_ge : (1 / (32 * Real.pi)) * Real.log T ≤
        ∑ n ∈ Finset.range K, 2 * Real.cos (Complex.zetaZeroPosOrd n * y₁) *
          (Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
            (Complex.zetaZeroPosOrd n ^ 2 * δ)) := by
      have hsub1 : ∑ n ∈ Finset.range K₁, (1 / (8 * T)) ≤
          ∑ n ∈ Finset.range K₁, 2 * Real.cos (Complex.zetaZeroPosOrd n * y₁) *
            (Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
              (Complex.zetaZeroPosOrd n ^ 2 * δ)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnK₁ : n < K₁ := Finset.mem_range.mp hn
        have hnK : n < K := lt_of_lt_of_le hnK₁ hK₁_le_K
        have hcos := hcos_ge_half ⟨n, hnK⟩
        have ht_le_T : Complex.zetaZeroPosOrd n ≤ T := by
          by_contra hgt; push Not at hgt
          have hcnt_le := Complex.zetaZeroCount_zetaZeroPosOrd_le n
          have hmono := Complex.zetaZeroCount_mono hgt.le
          rw [← hK₁_eq] at hmono
          omega
        have ht : 13 ≤ Complex.zetaZeroPosOrd n := thirteen_le_zetaZeroPosOrd n
        have ht_pos : 0 < Complex.zetaZeroPosOrd n := by linarith
        have htd_nn : 0 ≤ Complex.zetaZeroPosOrd n * δ := by positivity
        have htd_le : Complex.zetaZeroPosOrd n * δ ≤ 1 / 2 := by
          rw [hδ_eq]
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
        have hsin_ge := sin_ge_half_mul_of_nonneg_of_le_half htd_nn htd_le
        have hsin_sq : (Complex.zetaZeroPosOrd n * δ / 2) ^ 2 ≤
            Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsin_ge 2
        have hterm_ge : δ / 4 ≤ Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
            (Complex.zetaZeroPosOrd n ^ 2 * δ) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : (δ / 4) * (Complex.zetaZeroPosOrd n ^ 2 * δ) =
              (Complex.zetaZeroPosOrd n * δ / 2) ^ 2 := by ring
          linarith
        have h8T : 1 / (8 * T) = δ / 4 := by rw [hδ_eq]; ring
        rw [h8T]
        calc δ / 4 = 2 * (1 / 2) * (δ / 4) := by ring
          _ ≤ 2 * Real.cos (Complex.zetaZeroPosOrd n * y₁) *
                (Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
                  (Complex.zetaZeroPosOrd n ^ 2 * δ)) := by gcongr
      have hsub2 : ∑ n ∈ Finset.range K₁, 2 * Real.cos (Complex.zetaZeroPosOrd n * y₁) *
            (Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
              (Complex.zetaZeroPosOrd n ^ 2 * δ)) ≤
          ∑ n ∈ Finset.range K, 2 * Real.cos (Complex.zetaZeroPosOrd n * y₁) *
            (Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
              (Complex.zetaZeroPosOrd n ^ 2 * δ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK₁_le_K) fun n hn _ ↦ ?_
        have hnK : n < K := Finset.mem_range.mp hn
        have hcos := hcos_ge_half ⟨n, hnK⟩
        have hsq_nn : 0 ≤ Real.sin (Complex.zetaZeroPosOrd n * δ) ^ 2 /
            (Complex.zetaZeroPosOrd n ^ 2 * δ) := by positivity
        exact mul_nonneg (mul_nonneg zero_le_two (by linarith)) hsq_nn
      have hsub_le := hsub1.trans hsub2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsub_le
      have hK₁_mul : (1 / (32 * Real.pi)) * Real.log T ≤ (K₁ : ℝ) * (1 / (8 * T)) := by
        calc (1 / (32 * Real.pi)) * Real.log T =
              ((T / (4 * Real.pi)) * Real.log T) * (1 / (8 * T)) := by
                field_simp [hT_pos.ne', Real.pi_pos.ne']; ring
          _ ≤ (K₁ : ℝ) * (1 / (8 * T)) :=
              mul_le_mul_of_nonneg_right hK₁_bounds.1 (by positivity)
      linarith
    have htail_ge : -(2 / (256 * Real.pi)) * Real.log T ≤
        ∑' n : ℕ, 2 * Real.cos (Complex.zetaZeroPosOrd (n + K) * y₁) *
          (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
            (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ)) := by
      have htail_sum : Summable (fun n : ℕ ↦
          2 * δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2))) :=
        ((Complex.summable_inv_quarter_add_zetaZeroPosOrd_sq.comp_injective
          (add_left_injective K)).mul_left (2 * δ⁻¹ * 2)).congr fun n ↦ by
            simp only [Function.comp_def]; ring
      have hpt : ∀ n : ℕ,
          -(2 * δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2))) ≤
            2 * Real.cos (Complex.zetaZeroPosOrd (n + K) * y₁) *
              (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
                (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ)) := by
        intro n
        have ht : 13 ≤ Complex.zetaZeroPosOrd (n + K) := thirteen_le_zetaZeroPosOrd (n + K)
        have ht_pos : 0 < Complex.zetaZeroPosOrd (n + K) := by linarith
        have hden : 1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2 ≤
            2 * Complex.zetaZeroPosOrd (n + K) ^ 2 := by nlinarith
        have hinv := one_div_le_one_div_of_le (by positivity) hden
        have hsin1 : Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 ≤ 1 :=
          Real.sin_sq_le_one _
        have hfrac : Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
            (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ) ≤
            δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)) := by
          calc Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
                  (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ)
              ≤ 1 / (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ) := by gcongr
            _ = δ⁻¹ * (2 * (1 / (2 * Complex.zetaZeroPosOrd (n + K) ^ 2))) := by ring
            _ ≤ δ⁻¹ * (2 * (1 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2))) := by
                gcongr
            _ = δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)) := by ring
        have hcos_lo : -1 ≤ Real.cos (Complex.zetaZeroPosOrd (n + K) * y₁) :=
          Real.neg_one_le_cos _
        have hnn : 0 ≤ Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
            (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ) := by positivity
        calc -(2 * δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)))
            = 2 * (-1) * (δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2))) := by ring
          _ ≤ 2 * Real.cos (Complex.zetaZeroPosOrd (n + K) * y₁) *
                (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
                  (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ)) := by
              have h1 : 2 * (-1) * (δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2))) ≤
                  2 * (-1) * (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
                    (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ)) := by
                have hmul := mul_le_mul_of_nonneg_left hfrac zero_le_two
                calc 2 * (-1) * (δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)))
                    = -(2 * (δ⁻¹ * (2 / (1 / 4 + Complex.zetaZeroPosOrd (n + K) ^ 2)))) := by ring
                  _ ≤ -(2 * (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
                        (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ))) := neg_le_neg hmul
                  _ = 2 * (-1) * (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
                        (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ)) := by ring
              have h2 : 2 * (-1) * (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
                    (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ)) ≤
                  2 * Real.cos (Complex.zetaZeroPosOrd (n + K) * y₁) *
                    (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
                      (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_lo zero_le_two) hnn
              exact h1.trans h2
      have htail_rhs_sum : Summable (fun n : ℕ ↦
          2 * Real.cos (Complex.zetaZeroPosOrd (n + K) * y₁) *
            (Real.sin (Complex.zetaZeroPosOrd (n + K) * δ) ^ 2 /
              (Complex.zetaZeroPosOrd (n + K) ^ 2 * δ))) :=
        (((hsum_p.sub hsum_m).comp_injective (add_left_injective K)).congr
          fun n ↦ hterm_eq (n + K))
      have htsum_le := Summable.tsum_le_tsum hpt htail_sum.neg htail_rhs_sum
      rw [tsum_neg, tsum_mul_left, ← Complex.zetaZeroTail_def] at htsum_le
      have h2tail : 2 * δ⁻¹ * Complex.zetaZeroTail K = 2 * (Complex.zetaZeroTail K / δ) := by
        rw [div_eq_inv_mul]; ring
      rw [h2tail] at htsum_le
      have htail_neg :
          -(2 / (256 * Real.pi)) * Real.log T ≤ -(2 * (Complex.zetaZeroTail K / δ)) := by
        calc -(2 / (256 * Real.pi)) * Real.log T
            = -(2 * (1 / (256 * Real.pi) * Real.log T)) := by ring
          _ ≤ -(2 * (Complex.zetaZeroTail K / δ)) :=
              neg_le_neg (mul_le_mul_of_nonneg_left htail_bd zero_le_two)
      exact htail_neg.trans htsum_le
    have hcomb := add_le_add hhead_ge htail_ge
    calc (3 / (128 * Real.pi)) * Real.log T
        = (1 / (32 * Real.pi) - 2 / (256 * Real.pi)) * Real.log T := by ring
      _ = (1 / (32 * Real.pi)) * Real.log T + -(2 / (256 * Real.pi)) * Real.log T := by ring
      _ ≤ _ := hcomb
  exact ⟨T, δ, y₁, K, hT_100, hlogT_ge2000, hδ_eq, hT_X₀, hK_ge1, htail_bd,
    hK_le_T4, hy₁_ge1, hy₁_le, hdiff_lower⟩

private lemma exists_u₀_large_zeroSinKernel (X₀ : ℝ) :
    ∃ (T δ : ℝ) (K : ℕ) (u₀ : ℝ),
      100 ≤ T ∧ 2050 ≤ Real.log T ∧ δ = 1 / (2 * T) ∧
      Real.log (max X₀ 2 + 10) + 10 ≤ T ∧
      (1 : ℝ) ≤ (K : ℝ) ∧
      Complex.zetaZeroTail K / δ ≤ (1 / (256 * Real.pi)) * Real.log T ∧
      (K : ℝ) ≤ T ^ 4 ∧
      |u₀| ≤ (6 : ℝ) ^ K + 1 ∧
      (3 / (256 * Real.pi)) * Real.log T ≤ |zeroSinKernel δ u₀| := by
  obtain ⟨T, δ, y₁, K, hT_100, hlogT_ge2000, hδ_eq, hT_X₀, hK_ge1, htail_bd,
    hK_le_T4, hy₁_ge1, hy₁_le, hdiff_lower⟩ := exists_y₁_zeroSinKernel_diff X₀
  have hT_pos : 0 < T := by linarith
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le zero_lt_one hy₁_ge1
  have hδ_le1 : δ ≤ 1 := by
    rw [hδ_eq, div_le_one (by positivity)]
    calc (1 : ℝ) ≤ 2 * 100 := by norm_num
      _ ≤ 2 * T := mul_le_mul_of_nonneg_left hT_100 zero_le_two
  rcases le_or_gt ((3 / (256 * Real.pi)) * Real.log T) (zeroSinKernel δ (y₁ + δ)) with hp | hp
  · refine ⟨T, δ, K, y₁ + δ, hT_100, hlogT_ge2000, hδ_eq, hT_X₀, hK_ge1, htail_bd,
      hK_le_T4, ?_, hp.trans (le_abs_self _)⟩
    rw [abs_of_pos (add_pos hy₁_pos hδ_pos)]
    exact add_le_add hy₁_le hδ_le1
  · refine ⟨T, δ, K, y₁ - δ, hT_100, hlogT_ge2000, hδ_eq, hT_X₀, hK_ge1, htail_bd,
      hK_le_T4, ?_, ?_⟩
    · have hsub_nn : 0 ≤ y₁ - δ := sub_nonneg.mpr (hδ_le1.trans hy₁_ge1)
      rw [abs_of_nonneg hsub_nn]
      calc y₁ - δ ≤ y₁ := sub_le_self y₁ hδ_pos.le
        _ ≤ (6 : ℝ) ^ K := hy₁_le
        _ ≤ (6 : ℝ) ^ K + 1 := le_add_of_nonneg_right zero_le_one
    · have hneg : (3 / (256 * Real.pi)) * Real.log T ≤ -zeroSinKernel δ (y₁ - δ) := by
        have h1 : (3 / (256 * Real.pi)) * Real.log T + (3 / (256 * Real.pi)) * Real.log T =
            (3 / (128 * Real.pi)) * Real.log T := by ring
        have h2 : (3 / (256 * Real.pi)) * Real.log T + (3 / (256 * Real.pi)) * Real.log T ≤
            zeroSinKernel δ (y₁ + δ) - zeroSinKernel δ (y₁ - δ) := h1.symm ▸ hdiff_lower
        have h3 : zeroSinKernel δ (y₁ + δ) - zeroSinKernel δ (y₁ - δ) ≤
            (3 / (256 * Real.pi)) * Real.log T + (-zeroSinKernel δ (y₁ - δ)) := by
          rw [← sub_eq_add_neg]
          exact sub_le_sub_right hp.le _
        exact le_of_add_le_add_left (h2.trans h3)
      exact hneg.trans (neg_le_abs _)

private lemma log2_w_le_twelve_log_T {T X₀ B₀ : ℝ} {K Q₂ : ℕ}
    (hT_100 : 100 ≤ T) (hlogT_ge : 2050 ≤ Real.log T)
    (hT_X₀ : Real.log (max X₀ 2 + 10) + 10 ≤ T)
    (hB₀_eq : B₀ = max X₀ 2 + T + (6 : ℝ) ^ K + 4)
    (hK_ge1 : (1 : ℝ) ≤ (K : ℝ)) (hK_le_T4 : (K : ℝ) ≤ T ^ 4)
    (hQ₂_pos : (0 : ℝ) < (Q₂ : ℝ))
    (hQ₂_le_max : (Q₂ : ℝ) ≤ max ((1000 : ℝ) * (K : ℝ)) (4 * ((⌈B₀⌉₊ : ℝ) + 1))) :
    ∀ w : ℝ, 3 ≤ w → w ≤ (Q₂ : ℝ) ^ (K + 1) + (6 : ℝ) ^ K + 1 →
      Real.log (Real.log w) ≤ 12 * Real.log T := by
  intro w hw3 hw_le
  have hT_pos : 0 < T := by linarith
  have hT_ge2050 : 2050 ≤ T := hlogT_ge.trans (Real.log_le_self hT_pos.le)
  have hB₀_pos : 0 < B₀ := by rw [hB₀_eq]; positivity
  have hw_pos : 0 < w := by linarith
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hT2_ge : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have hT4_ge : (10000 : ℝ) ≤ T ^ 4 := by
    have : T ^ 4 = T ^ 2 * T ^ 2 := by ring
    nlinarith
  have hT4_ge_T : T ≤ T ^ 4 := by
    have : T ^ 4 = T ^ 2 * T * T := by ring
    nlinarith
  have hT5_ge : (1000000 : ℝ) ≤ T ^ 5 := by
    have : T ^ 5 = T ^ 4 * T := by ring
    nlinarith
  have hT5_ge_T : T ≤ T ^ 5 := by
    have : T ^ 5 = T ^ 4 * T := by ring
    nlinarith
  have h6K_le : (6 : ℝ) ^ K ≤ Real.exp (T ^ 5) := by
    rw [← Real.rpow_natCast]
    calc (6 : ℝ) ^ (K : ℝ) = Real.exp (Real.log 6 * (K : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
      _ ≤ Real.exp (T ^ 5) := Real.exp_le_exp.mpr (by
          have hlog6 : Real.log 6 ≤ 6 := (Real.log_le_self (by norm_num)).trans (by norm_num)
          calc Real.log 6 * (K : ℝ) ≤ 6 * T ^ 4 := by gcongr
            _ ≤ T * T ^ 4 := by gcongr; linarith
            _ = T ^ 5 := by ring)
  have hB₀_le : B₀ ≤ Real.exp (T ^ 5) + Real.exp T + T + 4 := by
    have hX_le : max X₀ 2 + 10 ≤ Real.exp T := by
      have h1 : Real.log (max X₀ 2 + 10) ≤ T := by linarith
      exact (Real.log_le_iff_le_exp (by positivity)).mp h1
    rw [hB₀_eq]; linarith
  have hQ₂_le : (Q₂ : ℝ) ≤ Real.exp (T ^ 6) := by
    have h1 : (Q₂ : ℝ) ≤ (1000 : ℝ) * (K : ℝ) + 4 * (B₀ + 2) := by
      have hceil : (⌈B₀⌉₊ : ℝ) ≤ B₀ + 1 := (Nat.ceil_lt_add_one hB₀_pos.le).le
      have hnn1 : 0 ≤ (1000 : ℝ) * (K : ℝ) := by positivity
      have hnn2 : 0 ≤ 4 * ((⌈B₀⌉₊ : ℝ) + 1) := by positivity
      linarith [max_le_add_of_nonneg hnn1 hnn2, hQ₂_le_max]
    have hexp_ge : (1000 : ℝ) * T ^ 4 + 4 * (Real.exp (T ^ 5) + Real.exp T + T + 6) ≤
        Real.exp (T ^ 6) := by
      have hT5_le : T ^ 5 + 10 ≤ T ^ 6 := by
        calc T ^ 5 + 10 ≤ T ^ 5 * 2 := by linarith
          _ ≤ T ^ 5 * T := by gcongr; linarith
          _ = T ^ 6 := by ring
      have hT_le : T + 10 ≤ T ^ 6 := by
        calc T + 10 ≤ T ^ 5 + 10 := by linarith [hT5_ge_T]
          _ ≤ T ^ 6 := hT5_le
      have h16 : (16 : ℝ) ≤ Real.exp 10 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
        linarith
      have h1 : Real.exp (T ^ 5) * 16 ≤ Real.exp (T ^ 6) := by
        calc Real.exp (T ^ 5) * 16 ≤ Real.exp (T ^ 5) * Real.exp 10 := by gcongr
          _ = Real.exp (T ^ 5 + 10) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (T ^ 6) := Real.exp_le_exp.mpr hT5_le
      have h2 : Real.exp T * 16 ≤ Real.exp (T ^ 6) := by
        calc Real.exp T * 16 ≤ Real.exp T * Real.exp 10 := by gcongr
          _ = Real.exp (T + 10) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (T ^ 6) := Real.exp_le_exp.mpr hT_le
      have h3 : (1000 : ℝ) * T ^ 4 + 4 * T + 24 ≤ Real.exp (T ^ 5) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ T ^ 5) 2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
        have ha : (1000 : ℝ) * T ^ 4 + 4 * T + 24 ≤ 1004 * T ^ 4 + 24 := by linarith [hT4_ge_T]
        have hb : (1004 : ℝ) * T ^ 4 + 24 ≤ 1005 * T ^ 4 := by linarith [hT4_ge]
        have hc : (1005 : ℝ) * T ^ 4 ≤ T * T ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc (1000 : ℝ) * T ^ 4 + 4 * T + 24 ≤ T * T ^ 4 := ha.trans (hb.trans hc)
          _ = T ^ 5 := by ring
          _ ≤ Real.exp (T ^ 5) := by linarith [hsum]
      linarith [Real.exp_pos (T ^ 5), Real.exp_pos T]
    have hK_ub : (1000 : ℝ) * (K : ℝ) ≤ (1000 : ℝ) * T ^ 4 := by gcongr
    linarith
  have hw_exp12 : w ≤ Real.exp (T ^ 12) := by
    have hpow_le : (Q₂ : ℝ) ^ (K + 1) ≤ Real.exp (((K : ℝ) + 1) * T ^ 6) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQ₂_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlogQ : Real.log (Q₂ : ℝ) ≤ T ^ 6 :=
        (Real.log_le_log hQ₂_pos hQ₂_le).trans_eq (Real.log_exp _)
      have hK1_nn : 0 ≤ (K : ℝ) + 1 := by positivity
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlogQ hK1_nn
    have hK1_le : (K : ℝ) + 1 ≤ T ^ 5 := by
      have ha : (K : ℝ) + 1 ≤ T ^ 4 + 1 := by gcongr
      have hb : T ^ 4 + 1 ≤ 2 * T ^ 4 := by linarith [hT4_ge]
      have hc : 2 * T ^ 4 ≤ T * T ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc (K : ℝ) + 1 ≤ T * T ^ 4 := ha.trans (hb.trans hc)
        _ = T ^ 5 := by ring
    have hT6_ge1 : (1 : ℝ) ≤ T ^ 6 := by
      have : T ^ 6 = T ^ 5 * T := by ring
      nlinarith
    have hT11_ge2 : (2 : ℝ) ≤ T ^ 5 * T ^ 6 := by nlinarith
    have hK_T12 : ((K : ℝ) + 1) * T ^ 6 + 2 ≤ T ^ 12 := by
      calc ((K : ℝ) + 1) * T ^ 6 + 2 ≤ T ^ 5 * T ^ 6 + 2 := by gcongr
        _ ≤ 2 * (T ^ 5 * T ^ 6) := by linarith
        _ ≤ T * (T ^ 5 * T ^ 6) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ 12 := by ring
    have hexp_sum : Real.exp (((K : ℝ) + 1) * T ^ 6) + Real.exp (T ^ 5) + 1 ≤
        Real.exp (T ^ 12) := by
      have h1 : Real.exp (((K : ℝ) + 1) * T ^ 6) * 2 ≤ Real.exp (T ^ 12) := by
        have h2 : (2 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp 2; linarith
        calc Real.exp (((K : ℝ) + 1) * T ^ 6) * 2
            ≤ Real.exp (((K : ℝ) + 1) * T ^ 6) * Real.exp 2 := by gcongr
          _ = Real.exp (((K : ℝ) + 1) * T ^ 6 + 2) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (T ^ 12) := Real.exp_le_exp.mpr hK_T12
      have h2 : Real.exp (T ^ 5) + 1 ≤ Real.exp (((K : ℝ) + 1) * T ^ 6) := by
        have h1_le_K1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
        have h56 : T ^ 5 + 1 ≤ ((K : ℝ) + 1) * T ^ 6 := by
          calc T ^ 5 + 1 ≤ 1 * T ^ 6 := by nlinarith
            _ ≤ ((K : ℝ) + 1) * T ^ 6 :=
                mul_le_mul_of_nonneg_right h1_le_K1 (by positivity)
        have h3 : Real.exp (T ^ 5) + 1 ≤ Real.exp (T ^ 5) * 2 := by
          have : (1 : ℝ) ≤ Real.exp (T ^ 5) := Real.one_le_exp (by positivity)
          linarith
        have h4 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
        calc Real.exp (T ^ 5) + 1 ≤ Real.exp (T ^ 5) * 2 := h3
          _ ≤ Real.exp (T ^ 5) * Real.exp 1 := by gcongr
          _ = Real.exp (T ^ 5 + 1) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (((K : ℝ) + 1) * T ^ 6) := Real.exp_le_exp.mpr h56
      linarith
    linarith
  have hlogw_le : Real.log w ≤ T ^ 12 :=
    (Real.log_le_log hw_pos hw_exp12).trans_eq (Real.log_exp _)
  calc Real.log (Real.log w) ≤ Real.log (T ^ 12) := Real.log_le_log hlogw_pos hlogw_le
    _ = 12 * Real.log T := by rw [Real.log_pow]; norm_num

private lemma exists_large_pos_and_neg_zeroSinKernel (X₀ : ℝ) :
    ∃ T δ w_pos w_neg : ℝ,
      100 ≤ T ∧ δ = 1 / (2 * T) ∧
      T < w_pos ∧ T < w_neg ∧
      X₀ < w_pos ∧ X₀ < w_neg ∧
      Real.log (Real.log w_pos) ≤ 12 * Real.log T ∧
      Real.log (Real.log w_neg) ≤ 12 * Real.log T ∧
      (1 / (512 * Real.pi)) * Real.log T ≤ zeroSinKernel δ w_pos ∧
      zeroSinKernel δ w_neg ≤ -(1 / (512 * Real.pi)) * Real.log T := by
  obtain ⟨T, δ, K, u₀, hT_100, hlogT_ge2000, hδ_eq, hT_X₀, hK_ge_T, htail_bd, hK_le_T4,
    hu₀_bd, hu₀_kern⟩ := exists_u₀_large_zeroSinKernel X₀
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := by linarith
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  -- Step 2: Second Dirichlet approximation with `√2` to shift both `±u₀` past `max X₀ T`.
  let B₀ : ℝ := max X₀ 2 + T + (6 : ℝ) ^ K + 4
  have hB₀_pos : 0 < B₀ := by positivity
  let Q₂ : ℕ := max (1000 * K) (4 * (⌈B₀⌉₊ + 1))
  have hQ₂_gt1 : (1 : ℝ) < (Q₂ : ℝ) := by
    have : 4 ≤ Q₂ := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast (by omega : 1 < Q₂)
  have hQ_pos : (0 : ℝ) < (Q₂ : ℝ) := by linarith
  let α₂ : Fin (K + 1) → ℝ := fun j ↦
    if h : j.1 < K then Complex.zetaZeroPosOrd j.1 / (2 * Real.pi) else Real.sqrt 2
  obtain ⟨m₂, q₂_int, hq₂_pos_int, hq₂_le_Q, hq₂_approx⟩ :=
    TauCeti.simultaneous_dirichlet α₂ (Q := (Q₂ : ℝ)) hQ₂_gt1
  let q₂ : ℝ := (q₂_int : ℝ)
  have hq₂_ge1 : 1 ≤ q₂ := by
    have h1 : (1 : ℤ) ≤ q₂_int := by omega
    dsimp only [q₂]
    exact_mod_cast h1
  have hq₂_ge_B₀ : B₀ ≤ q₂ := by
    have hsqrt_ap := hq₂_approx ⟨K, Nat.lt_succ_self K⟩
    simp only [α₂, lt_irrefl, ↓reduceDIte] at hsqrt_ap
    let mK : ℤ := m₂ ⟨K, Nat.lt_succ_self K⟩
    have hsqrt_ap' : |(mK : ℝ) - Real.sqrt 2 * q₂| ≤ ((Q₂ : ℝ))⁻¹ := hsqrt_ap
    have hirr : Irrational (Real.sqrt 2) := Nat.Prime.irrational_sqrt Nat.prime_two
    have hne0 : 2 * q₂_int ^ 2 - mK ^ 2 ≠ 0 := by
      intro heq
      have hreal : (mK : ℝ) ^ 2 = 2 * q₂ ^ 2 := by
        have : ((2 * q₂_int ^ 2 - mK ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast heq
        push_cast at this; dsimp only [q₂]; linarith
      have hsqrt_eq : Real.sqrt 2 = (mK : ℝ) / q₂ := by
        rw [eq_div_iff (by linarith)]
        have hsq : (Real.sqrt 2 * q₂) ^ 2 = (mK : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · exact h1
        · exfalso
          have hq_nn : 0 ≤ Real.sqrt 2 * q₂ := by positivity
          have hm_le : (mK : ℝ) ≤ 0 := by linarith
          have hdiff : 1 ≤ Real.sqrt 2 * q₂ - (mK : ℝ) := by
            have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
            dsimp only [mK, q₂] at hm_le ⊢
            nlinarith
          have habs := abs_le.mp hsqrt_ap'
          have hinv1 : ((Q₂ : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ₂_gt1
          dsimp only [mK, q₂] at hm_le hdiff habs
          linarith [habs.1, hinv1]
      exact hirr ⟨(mK : ℚ) / (q₂_int : ℚ), by push_cast; exact hsqrt_eq.symm⟩
    have hint_ge1 : (1 : ℝ) ≤ |(2 * q₂ ^ 2 - (mK : ℝ) ^ 2)| := by
      have h1 : (1 : ℤ) ≤ |2 * q₂_int ^ 2 - mK ^ 2| := Int.one_le_abs hne0
      have h1' : ((1 : ℤ) : ℝ) ≤ (|2 * q₂_int ^ 2 - mK ^ 2| : ℤ) := Int.cast_le.mpr h1
      push_cast at h1'
      exact h1'
    have hfac : |2 * q₂ ^ 2 - (mK : ℝ) ^ 2| =
        |(mK : ℝ) - Real.sqrt 2 * q₂| * |(mK : ℝ) + Real.sqrt 2 * q₂| := by
      rw [← abs_mul, ← abs_neg]
      congr 1
      calc -(2 * q₂ ^ 2 - (mK : ℝ) ^ 2)
          = (mK : ℝ) ^ 2 - (Real.sqrt 2) ^ 2 * q₂ ^ 2 := by
            rw [Real.sq_sqrt zero_le_two]; ring
        _ = ((mK : ℝ) - Real.sqrt 2 * q₂) * ((mK : ℝ) + Real.sqrt 2 * q₂) := by ring
    have hsum_le : |(mK : ℝ) + Real.sqrt 2 * q₂| ≤ 4 * q₂ := by
      have h1 := abs_le.mp hsqrt_ap'
      have hinv1 : ((Q₂ : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ₂_gt1.le
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hm_nn : 0 ≤ (mK : ℝ) := by
        linarith [show 1 ≤ Real.sqrt 2 * q₂ by nlinarith [Real.one_le_sqrt.mpr one_le_two]]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [h1.2, hq₂_ge1]
    have hprod_le : (1 : ℝ) ≤ ((Q₂ : ℝ))⁻¹ * (4 * q₂) := by
      calc (1 : ℝ) ≤ |2 * q₂ ^ 2 - (mK : ℝ) ^ 2| := hint_ge1
        _ = |(mK : ℝ) - Real.sqrt 2 * q₂| * |(mK : ℝ) + Real.sqrt 2 * q₂| := hfac
        _ ≤ ((Q₂ : ℝ))⁻¹ * (4 * q₂) :=
            mul_le_mul hsqrt_ap hsum_le (abs_nonneg _) (by positivity)
    have hQ_le_4q : (Q₂ : ℝ) ≤ 4 * q₂ := by
      rwa [inv_mul_eq_div, one_le_div hQ_pos] at hprod_le
    have h4B : 4 * B₀ ≤ (Q₂ : ℝ) := by
      have h1 : 4 * (⌈B₀⌉₊ + 1) ≤ Q₂ := le_max_right _ _
      have h2 : (4 : ℝ) * ((⌈B₀⌉₊ : ℝ) + 1) ≤ (Q₂ : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil B₀]
    linarith
  have hshift_err : ∀ v : ℝ, |zeroSinKernel δ (v + q₂) - zeroSinKernel δ v| ≤
      1 + (2 / (256 * Real.pi)) * Real.log T := by
    intro v
    have h1 := abs_zeroSinKernel_sub_trunc_le K hδ_pos (v + q₂)
    have h2 := abs_zeroSinKernel_sub_trunc_le K hδ_pos v
    have htrunc_diff :
        |(∑ n ∈ Finset.range K,
            (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
              (Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) / Complex.zetaZeroPosOrd n)) -
          (∑ n ∈ Finset.range K,
            (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
              (Real.sin (Complex.zetaZeroPosOrd n * v) / Complex.zetaZeroPosOrd n))| ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ n ∈ Finset.range K,
          |(Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
              (Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) / Complex.zetaZeroPosOrd n) -
            (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
              (Real.sin (Complex.zetaZeroPosOrd n * v) / Complex.zetaZeroPosOrd n)| ≤
            1 / (K : ℝ) := by
        intro n hn
        have hnK : n < K := Finset.mem_range.mp hn
        have ht : 13 ≤ Complex.zetaZeroPosOrd n := thirteen_le_zetaZeroPosOrd n
        have ht_pos : 0 < Complex.zetaZeroPosOrd n := by linarith
        have hap := hq₂_approx ⟨n, Nat.lt_succ_of_lt hnK⟩
        simp only [α₂, hnK, ↓reduceDIte] at hap
        set m : ℤ := m₂ ⟨n, Nat.lt_succ_of_lt hnK⟩
        have hsin_eq : Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) =
            Real.sin (Complex.zetaZeroPosOrd n * v +
              (Complex.zetaZeroPosOrd n * q₂ - 2 * Real.pi * (m : ℝ))) := by
          have harg : Complex.zetaZeroPosOrd n * (v + q₂) =
              (Complex.zetaZeroPosOrd n * v +
                (Complex.zetaZeroPosOrd n * q₂ - 2 * Real.pi * (m : ℝ))) +
              m * (2 * Real.pi) := by ring
          rw [harg, Real.sin_add_int_mul_two_pi]
        have hsin_lip : |Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) -
            Real.sin (Complex.zetaZeroPosOrd n * v)| ≤
            2 * Real.pi / (Q₂ : ℝ) := by
          rw [hsin_eq]
          refine (Real.abs_sin_sub_sin_le _ _).trans ?_
          have hdiff_arg : Complex.zetaZeroPosOrd n * v +
              (Complex.zetaZeroPosOrd n * q₂ - 2 * Real.pi * (m : ℝ)) -
              Complex.zetaZeroPosOrd n * v =
              -(2 * Real.pi * ((m : ℝ) - Complex.zetaZeroPosOrd n / (2 * Real.pi) * q₂)) := by
            field_simp [Real.pi_pos.ne']; ring
          rw [hdiff_arg, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
            div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hap (by positivity)
        have hfac1 : |Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)| ≤
            1 := by
          rw [abs_div, abs_of_pos (mul_pos ht_pos hδ_pos)]
          have hs : |Real.sin (Complex.zetaZeroPosOrd n * δ)| ≤ Complex.zetaZeroPosOrd n * δ := by
            have hle := (Real.abs_sin_le_abs :
              |Real.sin (Complex.zetaZeroPosOrd n * δ)| ≤ |Complex.zetaZeroPosOrd n * δ|)
            rwa [abs_of_pos (mul_pos ht_pos hδ_pos)] at hle
          exact (div_le_one (mul_pos ht_pos hδ_pos)).mpr hs
        have hQ_ge : (1000 : ℝ) * (K : ℝ) ≤ (Q₂ : ℝ) := by
          exact_mod_cast (le_max_left (1000 * K) (4 * (⌈B₀⌉₊ + 1)))
        have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
        calc |(Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                (Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) / Complex.zetaZeroPosOrd n) -
              (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                (Real.sin (Complex.zetaZeroPosOrd n * v) / Complex.zetaZeroPosOrd n)|
            = |Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)| *
                (|Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) -
                  Real.sin (Complex.zetaZeroPosOrd n * v)| / Complex.zetaZeroPosOrd n) := by
              rw [← mul_sub, ← sub_div, abs_mul]; congr 1; rw [abs_div, abs_of_pos ht_pos]
          _ ≤ 1 * ((2 * Real.pi / (Q₂ : ℝ)) / 13) := by gcongr
          _ ≤ 1 / (K : ℝ) := by
              have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
              rw [one_mul, div_div, div_le_div_iff₀ (by positivity) hK_pos]
              nlinarith
      calc ∑ n ∈ Finset.range K,
            |(Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                (Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) / Complex.zetaZeroPosOrd n) -
              (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                (Real.sin (Complex.zetaZeroPosOrd n * v) / Complex.zetaZeroPosOrd n)|
          ≤ ∑ _n ∈ Finset.range K, (1 / (K : ℝ)) := Finset.sum_le_sum hpt
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_one_div_cancel (by linarith : (K : ℝ) ≠ 0)]
    calc |zeroSinKernel δ (v + q₂) - zeroSinKernel δ v|
        ≤ |zeroSinKernel δ (v + q₂) - ∑ n ∈ Finset.range K,
            (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
              (Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) / Complex.zetaZeroPosOrd n)| +
          (|(∑ n ∈ Finset.range K,
              (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                (Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) / Complex.zetaZeroPosOrd n)) -
            (∑ n ∈ Finset.range K,
              (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                (Real.sin (Complex.zetaZeroPosOrd n * v) / Complex.zetaZeroPosOrd n))| +
          |(∑ n ∈ Finset.range K,
              (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                (Real.sin (Complex.zetaZeroPosOrd n * v) / Complex.zetaZeroPosOrd n)) -
            zeroSinKernel δ v|) := by
          linarith [abs_sub_le (zeroSinKernel δ (v + q₂))
              (∑ n ∈ Finset.range K,
                (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                  (Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) / Complex.zetaZeroPosOrd n))
              (zeroSinKernel δ v),
            abs_sub_le
              (∑ n ∈ Finset.range K,
                (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                  (Real.sin (Complex.zetaZeroPosOrd n * (v + q₂)) / Complex.zetaZeroPosOrd n))
              (∑ n ∈ Finset.range K,
                (Real.sin (Complex.zetaZeroPosOrd n * δ) / (Complex.zetaZeroPosOrd n * δ)) *
                  (Real.sin (Complex.zetaZeroPosOrd n * v) / Complex.zetaZeroPosOrd n))
              (zeroSinKernel δ v)]
      _ ≤ Complex.zetaZeroTail K / δ + (1 + Complex.zetaZeroTail K / δ) := by
          rw [abs_sub_comm (∑ n ∈ Finset.range K, _) (zeroSinKernel δ v)]
          exact add_le_add h1 (add_le_add htrunc_diff h2)
      _ = 1 + 2 * (Complex.zetaZeroTail K / δ) := by ring
      _ ≤ 1 + 2 * ((1 / (256 * Real.pi)) * Real.log T) := by gcongr
      _ = 1 + (2 / (256 * Real.pi)) * Real.log T := by ring
  have h1_lt_log : (1 : ℝ) ≤ (1 / (512 * Real.pi)) * Real.log T := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    calc (1 : ℝ) ≤ 2050 / 2048 := by norm_num
      _ ≤ Real.log T / (512 * Real.pi) := by gcongr; linarith
      _ = (1 / (512 * Real.pi)) * Real.log T := by ring
  have hQ₂_le_max : (Q₂ : ℝ) ≤ max ((1000 : ℝ) * (K : ℝ)) (4 * ((⌈B₀⌉₊ : ℝ) + 1)) := by
    dsimp only [Q₂]
    exact_mod_cast le_rfl (a := max (1000 * K) (4 * (⌈B₀⌉₊ + 1)))
  have hw_log_bd : ∀ w : ℝ, 3 ≤ w → w ≤ (Q₂ : ℝ) ^ (K + 1) + (6 : ℝ) ^ K + 1 →
      Real.log (Real.log w) ≤ 12 * Real.log T :=
    log2_w_le_twelve_log_T hT_100 hlogT_ge2000 hT_X₀ rfl hK_ge_T hK_le_T4 hQ_pos hQ₂_le_max
  have hu₀_abs := abs_le.mp hu₀_bd
  have hq₂_le_Qpow : q₂ ≤ (Q₂ : ℝ) ^ (K + 1) := by
    simpa [q₂] using hq₂_le_Q
  have hw1_gt_T : T + 2 < u₀ + q₂ := by
    dsimp only [B₀] at hq₂_ge_B₀; linarith [le_max_left X₀ 2, le_max_right X₀ 2]
  have hw2_gt_T : T + 2 < -u₀ + q₂ := by
    dsimp only [B₀] at hq₂_ge_B₀; linarith [le_max_left X₀ 2, le_max_right X₀ 2]
  have hw1_gt : X₀ + 2 < u₀ + q₂ := by
    dsimp only [B₀] at hq₂_ge_B₀; linarith [le_max_left X₀ 2, hT_100]
  have hw2_gt : X₀ + 2 < -u₀ + q₂ := by
    dsimp only [B₀] at hq₂_ge_B₀; linarith [le_max_left X₀ 2, hT_100]
  have hw1_ge3 : 3 ≤ u₀ + q₂ := by
    have : (2 : ℝ) ≤ max X₀ 2 := le_max_right _ _
    dsimp only [B₀] at hq₂_ge_B₀; linarith
  have hw2_ge3 : 3 ≤ -u₀ + q₂ := by
    have : (2 : ℝ) ≤ max X₀ 2 := le_max_right _ _
    dsimp only [B₀] at hq₂_ge_B₀; linarith
  have hw1_ub : u₀ + q₂ ≤ (Q₂ : ℝ) ^ (K + 1) + (6 : ℝ) ^ K + 1 := by linarith
  have hw2_ub : -u₀ + q₂ ≤ (Q₂ : ℝ) ^ (K + 1) + (6 : ℝ) ^ K + 1 := by linarith
  have hlog_eq : (3 / (256 * Real.pi)) * Real.log T - (1 + (2 / (256 * Real.pi)) * Real.log T) =
      2 * ((1 / (512 * Real.pi)) * Real.log T) - 1 := by ring
  rcases le_or_gt ((3 / (256 * Real.pi)) * Real.log T) (zeroSinKernel δ u₀) with hpos | hneg
  · refine ⟨T, δ, u₀ + q₂, -u₀ + q₂, hT_100, hδ_eq, by linarith, by linarith,
      by linarith, by linarith, hw_log_bd _ hw1_ge3 hw1_ub, hw_log_bd _ hw2_ge3 hw2_ub, ?_, ?_⟩
    · have hs := abs_le.mp (hshift_err u₀)
      linarith [hs.1, hpos, h1_lt_log, hlog_eq]
    · have hs := abs_le.mp (hshift_err (-u₀))
      rw [zeroSinKernel_neg hδ_pos u₀] at hs
      linarith [hs.2, hpos, h1_lt_log, hlog_eq]
  · have hu₀_lt0 : zeroSinKernel δ u₀ < 0 := by
      by_contra! hge
      rw [abs_of_nonneg hge] at hu₀_kern
      linarith
    have hu₀_neg : zeroSinKernel δ u₀ ≤ -(3 / (256 * Real.pi)) * Real.log T := by
      rw [abs_of_neg hu₀_lt0] at hu₀_kern; linarith
    refine ⟨T, δ, -u₀ + q₂, u₀ + q₂, hT_100, hδ_eq, by linarith, by linarith,
      by linarith, by linarith, hw_log_bd _ hw2_ge3 hw2_ub, hw_log_bd _ hw1_ge3 hw1_ub, ?_, ?_⟩
    · have hs := abs_le.mp (hshift_err (-u₀))
      rw [zeroSinKernel_neg hδ_pos u₀] at hs
      linarith [hs.1, hu₀_neg, h1_lt_log, hlog_eq]
    · have hs := abs_le.mp (hshift_err u₀)
      linarith [hs.2, hu₀_neg, h1_lt_log, hlog_eq]

private lemma exp_bounds_of_le_half {δ : ℝ} (hδ1 : δ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ Real.exp (-δ) ∧ Real.exp δ ≤ 2 := by
  have he1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  refine ⟨?_, (Real.exp_le_exp.mpr hδ1).trans he1.le⟩
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    simpa [one_div] using (inv_lt_inv₀ two_pos (Real.exp_pos (1 / 2 : ℝ))).mpr he1
  exact h1.le.trans (Real.exp_le_exp.mpr (by linarith))

private lemma exp_three_lt_thirty : Real.exp 3 < 30 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

private lemma rpow_div_rpow_bounds {k x δ : ℝ} (hx : 4 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ (|k + 1 / 2| + 1) * x ^ (k + 1 / 2 : ℝ) ≤
      (Real.exp (-δ) * x) ^ (k + 1 / 2 : ℝ) ∧
    (Real.exp δ * x) ^ (k + 1 / 2 : ℝ) ≤
      (2 : ℝ) ^ (|k + 1 / 2| + 1) * x ^ (k + 1 / 2 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_bounds_of_le_half hδ1
  constructor
  · rw [Real.mul_rpow (Real.exp_pos _).le hx_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
    rcases le_or_gt 0 (k + 1 / 2) with hk_nn | hk_neg
    · calc (1 / 2 : ℝ) ^ (|k + 1 / 2| + 1) ≤ (1 / 2 : ℝ) ^ (k + 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (by linarith [le_abs_self (k + 1 / 2)])
        _ ≤ Real.exp (-δ) ^ (k + 1 / 2) := Real.rpow_le_rpow (by norm_num) hexp_lo hk_nn
    · calc (1 / 2 : ℝ) ^ (|k + 1 / 2| + 1) ≤ 1 :=
            Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
        _ = (1 : ℝ) ^ (k + 1 / 2) := (Real.one_rpow _).symm
        _ ≤ Real.exp (-δ) ^ (k + 1 / 2) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos _)
              (Real.exp_le_one_iff.mpr (by linarith)) hk_neg.le
  · rw [Real.mul_rpow (Real.exp_pos _).le hx_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
    rcases le_or_gt 0 (k + 1 / 2) with hk_nn | hk_neg
    · calc Real.exp δ ^ (k + 1 / 2) ≤ (2 : ℝ) ^ (k + 1 / 2) :=
            Real.rpow_le_rpow (Real.exp_pos _).le hexp_hi hk_nn
        _ ≤ (2 : ℝ) ^ (|k + 1 / 2| + 1) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [le_abs_self (k + 1 / 2)])
    · calc Real.exp δ ^ (k + 1 / 2) ≤ (1 : ℝ) ^ (k + 1 / 2) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (Real.one_le_exp hδ0.le) hk_neg.le
        _ = 1 := Real.one_rpow _
        _ ≤ (2 : ℝ) ^ (|k + 1 / 2| + 1) :=
            Real.one_le_rpow one_le_two (by positivity)

private lemma log3_v_le_eight_log_T {T w v : ℝ} (hT100 : 100 ≤ T) (hw_gt_T : T < w)
    (hw_log : Real.log (Real.log w) ≤ 12 * Real.log T)
    (hv_lo : Real.exp w / 2 ≤ v) (hv_hi : v ≤ 2 * Real.exp w) :
    0 ≤ Real.log (Real.log (Real.log v)) ∧ Real.log (Real.log (Real.log v)) ≤ 13 * Real.log T := by
  have hx_pos : 0 < Real.exp w := Real.exp_pos w
  have hv_pos : 0 < v := by linarith
  have hlogv_le : Real.log v ≤ w + 1 := by
    have h1 : v ≤ Real.exp (w + 1) := by
      have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      calc v ≤ 2 * Real.exp w := hv_hi
        _ ≤ Real.exp 1 * Real.exp w := mul_le_mul_of_nonneg_right he1_ge2 hx_pos.le
        _ = Real.exp (w + 1) := by rw [Real.exp_add]; ring
    exact (Real.log_le_log hv_pos h1).trans_eq (Real.log_exp _)
  have hw_pos : 0 < w := by linarith
  have h2_le_w : (2 : ℝ) ≤ w := by linarith
  have hexpw_ge : (100 : ℝ) ≤ Real.exp w :=
    (by linarith : (100 : ℝ) ≤ w + 1).trans (Real.add_one_le_exp w)
  have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  have h2w : w + 1 ≤ 2 * w := by linarith
  have hlog_w1 : Real.log (w + 1) ≤ 2 * Real.log w := by
    have hlog2_w : Real.log 2 ≤ Real.log w := Real.log_le_log two_pos h2_le_w
    calc Real.log (w + 1) ≤ Real.log (2 * w) := Real.log_le_log (by linarith) h2w
      _ = Real.log 2 + Real.log w := Real.log_mul two_ne_zero hw_pos.ne'
      _ ≤ Real.log w + Real.log w := add_le_add_left hlog2_w _
      _ = 2 * Real.log w := by ring
  have hlog2v_gt1 : (1 : ℝ) < Real.log (Real.log v) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : Real.exp 3 < 30 := exp_three_lt_thirty
    have hv_gt_e3 : Real.exp 3 < v := by linarith
    have h3_lt_logv : (3 : ℝ) < Real.log v :=
      (Real.log_exp 3).symm.trans_lt (Real.log_lt_log (Real.exp_pos 3) hv_gt_e3)
    exact (Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1) (he1.trans h3_lt_logv))
  have hlog2v_pos : 0 < Real.log (Real.log v) := zero_lt_one.trans hlog2v_gt1
  have h2_le_T : (2 : ℝ) ≤ T := by linarith
  have hlog2_T : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos h2_le_T
  refine ⟨Real.log_nonneg hlog2v_gt1.le, ?_⟩
  calc Real.log (Real.log (Real.log v))
      ≤ Real.log (2 * Real.log w) :=
        Real.log_le_log hlog2v_pos ((Real.log_le_log hlogv_pos hlogv_le).trans hlog_w1)
    _ = Real.log 2 + Real.log (Real.log w) :=
        Real.log_mul two_ne_zero (Real.log_pos (by linarith)).ne'
    _ ≤ Real.log T + 12 * Real.log T := add_le_add hlog2_T hw_log
    _ = 13 * Real.log T := by ring

/-- **Littlewood's $\Omega_{\pm}$ oscillation for $\psi_k(x) - x^{k+1}/(k+1)$**
(`main.tex:267–272`): assuming the Riemann Hypothesis and $k \ge -1/2$,
$$\psi_k(x) - \frac{x^{k+1}}{k+1} = \Omega_{\pm}\!\left(x^{k + 1/2} \log\log\log x\right)$$
as $x \to \infty$. -/
theorem littlewood_psiPow_sub (hRH : RiemannHypothesis) {k : ℝ} (hk : -(1 / 2 : ℝ) ≤ k) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ psiPow k x - x ^ (k + 1) / (k + 1))
      (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x))) := by
  obtain ⟨C₆, hC₆_pos, hlem6⟩ := lemma6_smoothed_psiPow hRH hk
  let c : ℝ := 1 / (13312 * Real.pi * (2 : ℝ) ^ (|k + 1 / 2| + 1))
  have hc_pos : 0 < c := by positivity
  have hex_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ᶠ v : ℝ in atTop,
        c * (v ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log v))) <
          sgn * (psiPow k v - v ^ (k + 1) / (k + 1)) := by
    intro sgn hsgn
    rw [Filter.frequently_atTop]
    intro B
    let X₀ : ℝ := max (Real.log (2 * max B 4 + 2) + 2)
      (Real.exp (Real.exp (26000 * Real.pi * (C₆ + 1))))
    obtain ⟨T, δ, w_pos, w_neg, hT100, hδ_eq, hw_pos_T, hw_neg_T, hw_pos_gt, hw_neg_gt,
      hw_pos_log, hw_neg_log, hkern_pos, hkern_neg⟩ :=
      exists_large_pos_and_neg_zeroSinKernel X₀
    let w : ℝ := if sgn = 1 then w_neg else w_pos
    have hw_gt_T : T < w := by
      rcases hsgn with rfl | rfl <;> simp only [w, ↓reduceIte,
        show (-1 : ℝ) ≠ 1 by norm_num] <;> assumption
    have hw_gt_X₀ : X₀ < w := by
      rcases hsgn with rfl | rfl <;> simp only [w, ↓reduceIte,
        show (-1 : ℝ) ≠ 1 by norm_num] <;> assumption
    have hw_log : Real.log (Real.log w) ≤ 12 * Real.log T := by
      rcases hsgn with rfl | rfl <;> simp only [w, ↓reduceIte,
        show (-1 : ℝ) ≠ 1 by norm_num] <;> assumption
    have hkern_sgn : (1 / (512 * Real.pi)) * Real.log T ≤ -sgn * zeroSinKernel δ w := by
      rcases hsgn with rfl | rfl
      · simp only [w, ↓reduceIte]; linarith
      · simp only [w, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith
    have hT_pos : 0 < T := by linarith
    have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
    have hδ_le_half : δ ≤ 1 / 2 := by
      rw [hδ_eq, div_le_iff₀ (by positivity)]; linarith
    obtain ⟨hexp_lo, hexp_hi⟩ := exp_bounds_of_le_half hδ_le_half
    let x : ℝ := Real.exp w
    have hx_pos : 0 < x := Real.exp_pos w
    have hlogx : Real.log x = w := Real.log_exp w
    have hx_ge4 : 4 ≤ x := by
      have h1 : Real.log (2 * max B 4 + 2) ≤ w :=
        (le_add_of_nonneg_right zero_le_two).trans ((le_max_left _ _).trans hw_gt_X₀.le)
      have h2 : 2 * max B 4 + 2 ≤ x := (Real.log_le_iff_le_exp (by positivity)).mp h1
      linarith [le_max_right B 4]
    have hx_gt_T : T ≤ x := by
      have h1 : w + 1 ≤ x := Real.add_one_le_exp w
      linarith
    have hδ_lo : 1 / (2 * x) ≤ δ := by
      rw [hδ_eq]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have havg := abs_le.mp (hlem6 hx_ge4 hδ_lo hδ_le_half)
    rw [tsum_upperHalf_eq_zeroSinKernel hx_pos, hlogx] at havg
    have hlogT_ge : 2000 * Real.pi * (C₆ + 1) ≤ Real.log T := by
      have hconst_pos : 0 < 26000 * Real.pi * (C₆ + 1) := by
        have := Real.pi_pos; nlinarith
      have h1 : Real.exp (Real.exp (26000 * Real.pi * (C₆ + 1))) ≤ w :=
        (le_max_right _ _).trans hw_gt_X₀.le
      have hw_pos : 0 < w := lt_of_lt_of_le (Real.exp_pos _) h1
      have h2 : Real.exp (26000 * Real.pi * (C₆ + 1)) ≤ Real.log w :=
        (Real.le_log_iff_exp_le hw_pos).mpr h1
      have hlogw_pos : 0 < Real.log w := lt_of_lt_of_le (Real.exp_pos _) h2
      have h3 : 26000 * Real.pi * (C₆ + 1) ≤ Real.log (Real.log w) :=
        (Real.le_log_iff_exp_le hlogw_pos).mpr h2
      linarith
    have hlogT_pos : 0 < Real.log T := by
      have := Real.pi_pos; nlinarith
    have hC₆_lt : C₆ ≤ (1 / (512 * Real.pi)) * Real.log T := by
      have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hx_pow_pos : 0 < x ^ (k + 1 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have havg_sgn : (1 / (512 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) ≤
        sgn * (((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
            (psiPow k u - u ^ (k + 1) / (k + 1)))) := by
      have h2 : C₆ * x ^ (k + 1 / 2 : ℝ) ≤
          (1 / (512 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hC₆_lt hx_pow_pos.le
      rcases hsgn with rfl | rfl
      · simp only [one_mul, neg_mul] at hkern_sgn ⊢
        have hlow : -2 * x ^ (k + 1 / 2 : ℝ) * zeroSinKernel δ w - C₆ * x ^ (k + 1 / 2 : ℝ) ≤
            ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
              (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
                (psiPow k u - u ^ (k + 1) / (k + 1))) := by linarith [havg.1]
        calc (1 / (512 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ)
            = (2 * x ^ (k + 1 / 2 : ℝ)) * ((1 / (512 * Real.pi)) * Real.log T) -
                (1 / (512 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) := by ring
          _ ≤ (2 * x ^ (k + 1 / 2 : ℝ)) * (-zeroSinKernel δ w) - C₆ * x ^ (k + 1 / 2 : ℝ) :=
                sub_le_sub (mul_le_mul_of_nonneg_left hkern_sgn (by positivity)) h2
          _ = -2 * x ^ (k + 1 / 2 : ℝ) * zeroSinKernel δ w - C₆ * x ^ (k + 1 / 2 : ℝ) := by ring
          _ ≤ ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
                (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
                  (psiPow k u - u ^ (k + 1) / (k + 1))) := hlow
      · simp only [neg_neg, one_mul, neg_mul] at hkern_sgn ⊢
        have hhigh : ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
              (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
                (psiPow k u - u ^ (k + 1) / (k + 1))) ≤
            -2 * x ^ (k + 1 / 2 : ℝ) * zeroSinKernel δ w + C₆ * x ^ (k + 1 / 2 : ℝ) := by
          linarith [havg.2]
        calc (1 / (512 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ)
            = (2 * x ^ (k + 1 / 2 : ℝ)) * ((1 / (512 * Real.pi)) * Real.log T) -
                (1 / (512 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) := by ring
          _ ≤ (2 * x ^ (k + 1 / 2 : ℝ)) * zeroSinKernel δ w - C₆ * x ^ (k + 1 / 2 : ℝ) :=
                sub_le_sub (mul_le_mul_of_nonneg_left hkern_sgn (by positivity)) h2
          _ = -(-2 * x ^ (k + 1 / 2 : ℝ) * zeroSinKernel δ w + C₆ * x ^ (k + 1 / 2 : ℝ)) := by ring
          _ ≤ -(((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
                (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
                  (psiPow k u - u ^ (k + 1) / (k + 1)))) := neg_le_neg hhigh
    have hy₁_le_y₂ : Real.exp (-δ) * x ≤ Real.exp δ * x := by
      have : Real.exp (-δ) ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      nlinarith
    have hden_pos : 0 < (Real.exp δ - Real.exp (-δ)) * x := by
      have : Real.exp (-δ) < Real.exp δ := Real.exp_lt_exp.mpr (by linarith)
      nlinarith
    have hden1_ne : Real.exp δ - Real.exp (-δ) ≠ 0 := left_ne_zero_of_mul hden_pos.ne'
    have hex_v : ∃ v ∈ Set.Icc (Real.exp (-δ) * x) (Real.exp δ * x),
        (1 / (1024 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) <
          sgn * (psiPow k v - v ^ (k + 1) / (k + 1)) := by
      by_contra hno; push Not at hno
      have hi_f : IntervalIntegrable (fun u : ℝ ↦ sgn * (psiPow k u - u ^ (k + 1) / (k + 1)))
          volume (Real.exp (-δ) * x) (Real.exp δ * x) :=
        (((psiPow_mono_right k).intervalIntegrable).sub
          ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < k + 1)).div_const _)).const_mul sgn
      have hi_c : IntervalIntegrable
          (fun _ : ℝ ↦ (1 / (1024 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ))
          volume (Real.exp (-δ) * x) (Real.exp δ * x) :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on hy₁_le_y₂ hi_f hi_c fun u hu ↦ hno u hu
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul] at hmono
      have hlen : Real.exp δ * x - Real.exp (-δ) * x = (Real.exp δ - Real.exp (-δ)) * x := by ring
      rw [hlen] at hmono
      have hdiv_le : sgn * (((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
            (psiPow k u - u ^ (k + 1) / (k + 1)))) ≤
          (1 / (1024 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) := by
        have h1 : sgn * (((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
            (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
              (psiPow k u - u ^ (k + 1) / (k + 1)))) =
            ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
              (sgn * ∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
                (psiPow k u - u ^ (k + 1) / (k + 1))) := by ring
        rw [h1]
        calc ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
                (sgn * ∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
                  (psiPow k u - u ^ (k + 1) / (k + 1)))
            ≤ ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
                (((Real.exp δ - Real.exp (-δ)) * x) *
                  ((1 / (1024 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hden_pos.le)
          _ = (1 / (1024 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) := by
              field_simp [hden_pos.ne', hden1_ne]
      have hhalf_lt : (1 / (1024 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) <
          (1 / (512 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) := by
        have hscale_pos : 0 < Real.log T * x ^ (k + 1 / 2 : ℝ) := mul_pos hlogT_pos hx_pow_pos
        gcongr; linarith [Real.pi_pos]
      linarith
    obtain ⟨v, hv_mem, hv_gt⟩ := hex_v
    have hv_ge_half_x : x / 2 ≤ v := by
      calc x / 2 = (1 / 2 : ℝ) * x := by ring
        _ ≤ Real.exp (-δ) * x := mul_le_mul_of_nonneg_right hexp_lo hx_pos.le
        _ ≤ v := hv_mem.1
    have hv_ge2 : 2 ≤ v := by linarith
    have hv_ge_B : B ≤ v := by
      have h1 : Real.log (2 * max B 4 + 2) ≤ w :=
        (le_add_of_nonneg_right zero_le_two).trans ((le_max_left _ _).trans hw_gt_X₀.le)
      have h2 : 2 * max B 4 + 2 ≤ x := (Real.log_le_iff_le_exp (by positivity)).mp h1
      have hB_le : B ≤ max B 4 := le_max_left B 4
      linarith
    have hv_le_2x : v ≤ 2 * x := hv_mem.2.trans (mul_le_mul_of_nonneg_right hexp_hi hx_pos.le)
    obtain ⟨hlog3_nn, hlog3_le⟩ :=
      log3_v_le_eight_log_T hT100 hw_gt_T hw_log hv_ge_half_x hv_le_2x
    have hrpow_v := rpow_div_rpow_bounds (k := k) hx_ge4 hδ_pos hδ_le_half
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (|k + 1 / 2| + 1) := by positivity
    refine ⟨v, hv_ge_B, ?_⟩
    have hprod_le : c * (v ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log v))) ≤
        (1 / (1024 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) := by
      have hv_pow_hi : v ^ (k + 1 / 2 : ℝ) ≤
          (2 : ℝ) ^ (|k + 1 / 2| + 1) * x ^ (k + 1 / 2 : ℝ) := by
        rcases le_or_gt 0 (k + 1 / 2) with hk_nn | hk_neg
        · calc v ^ (k + 1 / 2 : ℝ)
              ≤ (Real.exp δ * x) ^ (k + 1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hv_mem.2 hk_nn
            _ ≤ (2 : ℝ) ^ (|k + 1 / 2| + 1) * x ^ (k + 1 / 2 : ℝ) := hrpow_v.2
        · calc v ^ (k + 1 / 2 : ℝ)
              ≤ (Real.exp (-δ) * x) ^ (k + 1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hv_mem.1 hk_neg.le
            _ = Real.exp (-δ) ^ (k + 1 / 2 : ℝ) * x ^ (k + 1 / 2 : ℝ) :=
                Real.mul_rpow (Real.exp_pos _).le hx_pos.le
            _ ≤ (1 / 2 : ℝ) ^ (k + 1 / 2 : ℝ) * x ^ (k + 1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos (by norm_num) hexp_lo hk_neg.le) (by positivity)
            _ = (2 : ℝ) ^ (-(k + 1 / 2 : ℝ)) * x ^ (k + 1 / 2 : ℝ) := by
                rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
                  ← Real.rpow_neg zero_le_two]
            _ ≤ (2 : ℝ) ^ (|k + 1 / 2| + 1) * x ^ (k + 1 / 2 : ℝ) := by
                gcongr
                · exact one_le_two
                · linarith [neg_le_abs (k + 1 / 2)]
      calc c * (v ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log v)))
          ≤ c * (((2 : ℝ) ^ (|k + 1 / 2| + 1) * x ^ (k + 1 / 2 : ℝ)) * (13 * Real.log T)) := by
            gcongr
        _ = (1 / (1024 * Real.pi)) * Real.log T * x ^ (k + 1 / 2 : ℝ) := by
            dsimp only [c]; field_simp [Real.pi_pos.ne', h2pow_pos.ne']; ring
    linarith
  have hg_nn : ∀ᶠ x : ℝ in atTop,
      0 ≤ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx
    have hx_pos : 0 < x := (Real.exp_pos _).trans hx
    have hlog1 : Real.exp (Real.exp 1) < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx
    have hlog1_pos : 0 < Real.log x := (Real.exp_pos _).trans hlog1
    have hlog2 : Real.exp 1 < Real.log (Real.log x) := (Real.lt_log_iff_exp_lt hlog1_pos).mpr hlog1
    have hlog2_pos : 0 < Real.log (Real.log x) := (Real.exp_pos _).trans hlog2
    have hlog3 : 1 < Real.log (Real.log (Real.log x)) :=
      (Real.lt_log_iff_exp_lt hlog2_pos).mpr hlog2
    exact mul_nonneg (Real.rpow_nonneg hx_pos.le _) (by linarith)
  rw [isOmegaPlusMinus_iff_of_nonneg hg_nn]
  refine ⟨c, hc_pos, ?_, ?_⟩
  · simpa using hex_side 1 (Or.inl rfl)
  · exact (hex_side (-1) (Or.inr rfl)).mono fun v hv ↦ by linarith

/-- Zero-axiom `_of_rh` companion alias of `littlewood_psiPow_sub` (`0`-axiom under an explicit
`RiemannHypothesis` binder). -/
theorem littlewood_psiPow_sub_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : -(1 / 2 : ℝ) ≤ k) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ psiPow k x - x ^ (k + 1) / (k + 1))
      (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x))) :=
  littlewood_psiPow_sub hRH hk

end

end Papers.arxiv_2209_12845

