module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07964.FrustumArea

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Worked Applications and Parameter / Sign Discrepancy Proofs

This module formalizes Problems 1 and 2 from Section 4 of `Frustum.tex`, proving
the exact closed-form surface area evaluations together with strict-inequality discrepancy theorems
documenting the height-to-radius mismatch in Problem 1 and the third-argument sign omission in
Eqs. (4.1) and (4.2) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_07964.problem_1_stated_heights`, `problem_1_beta_gamma_eq`,
  `problem_1_beta_gamma_mismatch`, `problem_1_sign_discrepancy`.
* `Papers.arxiv_2210_07964.problem_2_exact`, `problem_2_sign_discrepancy`.

## Source correspondence

* Section 4 of `Frustum.tex` (`arXiv:2210.07964v1`):
  - Problem 1 (Eq. (4.1), L528–553): `problem_1_stated_heights`, `problem_1_beta_gamma_eq`,
    `problem_1_beta_gamma_mismatch`, `problem_1_sign_discrepancy`.
  - Problem 2 (Eq. (4.2), L556–581): `problem_2_exact`, `problem_2_sign_discrepancy`.

## Formalization notes

1. **Height-to-radius mismatch in Problem 1 (L528–532)**: For `c = 1`, the stated heights
   `h = √0.2` and `H = √0.6` yield `β = √0.4` and `γ = √0.8`, whereas `β = 0.2` and `γ = 0.6`
   correspond to `h = 0.8` and `H = √0.96` (`problem_1_beta_gamma_mismatch`).
2. **Third-argument sign omission in Eqs. (4.1) and (4.2)**: Both equations print
   positive third arguments in $F^{(3)}$ instead of `-c^2 γ^2 / a^2` and `-c^2 β^2 / a^2`,
   yielding values strictly larger than the true curved surface areas (`problem_1_sign_discrepancy`,
   `problem_2_sign_discrepancy`).
-/

public section

namespace Papers.arxiv_2210_07964

open MeasureTheory Polynomial
open scoped Interval Nat Real Topology

private lemma intervalIntegrable_inner_theta {F : ℝ × ℝ → ℝ} {β γ : ℝ}
    (hbg : β ≤ γ) (hcont : ContinuousOn F (Set.Icc β γ ×ˢ Set.Icc (-Real.pi) Real.pi)) :
    IntervalIntegrable (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, F (r, θ)) volume β γ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : IntegrableOn F (Set.Ioc β γ ×ˢ Set.Ioc (-Real.pi) Real.pi) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  have hint_left := hint.integral_prod_left
  have hcongr : (fun r ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, F (r, θ)) =
      fun r ↦ ∫ θ in (-Real.pi)..Real.pi, F (r, θ) := by
    funext r
    exact (intervalIntegral.integral_of_le hpi).symm
  rw [hcongr] at hint_left
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hbg).mpr hint_left

/-! ### 1. Monotonicity and Sign-Flip Gap for the Frustum Srivastava `F^{(3)}` Series -/

private lemma ascPochhammer_eval_pos_of_pos {t : ℝ} (ht : 0 < t) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    have htk : 0 < t + (k : ℝ) := by positivity
    exact mul_pos ih htk

private lemma srivastavaLambda_frustum_pos (m n p : ℕ) :
    0 < Hypergeometric.srivastavaLambda (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
      ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] m n p := by
  rw [Hypergeometric.srivastavaLambda_def]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
  have h1 : 0 < (ascPochhammer ℝ (n + p)).eval 2 :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have h2 : 0 < (ascPochhammer ℝ (n + p)).eval 3 :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have h3 : 0 < (ascPochhammer ℝ (m + p)).eval 2 :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have h4 : 0 < (ascPochhammer ℝ m).eval (1 / 2) :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have h5 : 0 < (ascPochhammer ℝ n).eval 1 :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have h6 : 0 < (ascPochhammer ℝ p).eval (1 / 2) :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have d1 : 0 < (ascPochhammer ℝ (n + p)).eval 4 :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have d2 : 0 < (ascPochhammer ℝ m).eval 1 :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have d3 : 0 < (ascPochhammer ℝ n).eval 2 :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  have d4 : 0 < (ascPochhammer ℝ p).eval 2 :=
    ascPochhammer_eval_pos_of_pos (by norm_num) _
  positivity

private lemma pow_sub_neg_pow_nonneg_mono {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) (p : ℕ) :
    0 ≤ z₁ ^ p - (-z₁) ^ p ∧ z₁ ^ p - (-z₁) ^ p ≤ z₂ ^ p - (-z₂) ^ p := by
  have hp : p = 2 * (p / 2) ∨ p = 2 * (p / 2) + 1 := by omega
  rcases hp with h_even | h_odd
  · rw [h_even]
    have hev (z : ℝ) : (-z) ^ (2 * (p / 2)) = z ^ (2 * (p / 2)) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [hev, hev, sub_self, sub_self]
    exact ⟨le_rfl, le_rfl⟩
  · rw [h_odd]
    have hodd (z : ℝ) : z ^ (2 * (p / 2) + 1) - (-z) ^ (2 * (p / 2) + 1) =
        2 * z ^ (2 * (p / 2) + 1) := by
      rw [pow_succ (-z), pow_mul (-z), neg_sq, ← pow_mul, pow_succ z]
      ring
    rw [hodd, hodd]
    exact ⟨by positivity,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁ hz _) (by norm_num)⟩

private theorem srivastava_frustum_sign_gap {x yβ yγ zβ zγ Cβ Cγ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hyβ0 : 0 ≤ yβ) (hy : yβ ≤ yγ) (hyγ1 : yγ < 1)
    (hzβ0 : 0 < zβ) (hz : zβ ≤ zγ)
    (hCβ0 : 0 < Cβ) (hC : Cβ ≤ Cγ) (hCz : Cβ * zβ < Cγ * zγ)
    (hconv : zγ ≤ (1 - x) * (1 - yγ)) :
    Cγ * Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
          ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] x yγ (-zγ) -
      Cβ * Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
          ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] x yβ (-zβ) <
    Cγ * Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
          ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] x yγ zγ -
      Cβ * Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
          ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] x yβ zβ := by
  classical
  have hyγ0 : 0 ≤ yγ := hyβ0.trans hy
  have hyβ1 : yβ < 1 := hy.trans_lt hyγ1
  have hzγ0 : 0 < zγ := hzβ0.trans_le hz
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
  have hconv_β : zβ ≤ (1 - x) * (1 - yβ) := by
    have h1y : 1 - yγ ≤ 1 - yβ := by linarith
    exact hz.trans (hconv.trans (mul_le_mul_of_nonneg_left h1y h1x))
  let T : ℝ → ℝ → ℝ → (ℕ × ℕ × ℕ) → ℝ := fun u v w q ↦
    Hypergeometric.srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
      ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] u v w q
  have hS_γ_pos : Summable (T x yγ zγ) :=
    summable_srivastavaF3Term_frustum hx0 hx1 hyγ0 hyγ1 (by rwa [abs_of_pos hzγ0])
  have hS_γ_neg : Summable (T x yγ (-zγ)) :=
    summable_srivastavaF3Term_frustum hx0 hx1 hyγ0 hyγ1 (by rwa [abs_neg, abs_of_pos hzγ0])
  have hS_β_pos : Summable (T x yβ zβ) :=
    summable_srivastavaF3Term_frustum hx0 hx1 hyβ0 hyβ1 (by rwa [abs_of_pos hzβ0])
  have hS_β_neg : Summable (T x yβ (-zβ)) :=
    summable_srivastavaF3Term_frustum hx0 hx1 hyβ0 hyβ1 (by rwa [abs_neg, abs_of_pos hzβ0])
  let Dγ : (ℕ × ℕ × ℕ) → ℝ := fun q ↦ Cγ * (T x yγ zγ q - T x yγ (-zγ) q)
  let Dβ : (ℕ × ℕ × ℕ) → ℝ := fun q ↦ Cβ * (T x yβ zβ q - T x yβ (-zβ) q)
  have hDγ_sum : Summable Dγ := (hS_γ_pos.sub hS_γ_neg).mul_left Cγ
  have hDβ_sum : Summable Dβ := (hS_β_pos.sub hS_β_neg).mul_left Cβ
  let g : (ℕ × ℕ × ℕ) → ℝ := fun q ↦ Dγ q - Dβ q
  have hg_sum : Summable g := hDγ_sum.sub hDβ_sum
  have hterm_eq (C v w : ℝ) (m n p : ℕ) :
      C * (T x v w (m, n, p) - T x v (-w) (m, n, p)) =
        (Hypergeometric.srivastavaLambda (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
          ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] m n p /
          ((m ! : ℝ) * (n ! : ℝ) * (p ! : ℝ)) * x ^ m) *
        (C * v ^ n * (w ^ p - (-w) ^ p)) := by
    dsimp only [T]
    rw [Hypergeometric.srivastavaF3Term_def, Hypergeometric.srivastavaF3Term_def]
    ring
  have hg_nn : ∀ q : ℕ × ℕ × ℕ, 0 ≤ g q := by
    rintro ⟨m, n, p⟩
    dsimp only [g, Dγ, Dβ]
    rw [hterm_eq Cγ yγ zγ m n p, hterm_eq Cβ yβ zβ m n p, sub_nonneg]
    have hΛ_pos := srivastavaLambda_frustum_pos m n p
    have hfac_pos : 0 < (m ! : ℝ) * (n ! : ℝ) * (p ! : ℝ) := by
      have hm : 0 < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
      have hn : 0 < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
      have hp : 0 < (p ! : ℝ) := Nat.cast_pos.mpr p.factorial_pos
      positivity
    have hpre_nn : 0 ≤ Hypergeometric.srivastavaLambda (![] : Fin 0 → ℝ) ![] ![2, 3] ![2]
        ![1 / 2] ![1] ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] m n p /
        ((m ! : ℝ) * (n ! : ℝ) * (p ! : ℝ)) * x ^ m := by positivity
    obtain ⟨hz_nn, hz_le⟩ := pow_sub_neg_pow_nonneg_mono hzβ0.le hz p
    have hy_pow : yβ ^ n ≤ yγ ^ n := pow_le_pow_left₀ hyβ0 hy n
    have hCy : Cβ * yβ ^ n ≤ Cγ * yγ ^ n :=
      mul_le_mul hC hy_pow (by positivity) (hCβ0.le.trans hC)
    have hCyz : Cβ * yβ ^ n * (zβ ^ p - (-zβ) ^ p) ≤ Cγ * yγ ^ n * (zγ ^ p - (-zγ) ^ p) :=
      mul_le_mul hCy hz_le hz_nn (mul_nonneg (hCβ0.le.trans hC) (pow_nonneg hyγ0 n))
    exact mul_le_mul_of_nonneg_left hCyz hpre_nn
  have hg_pos_001 : 0 < g (0, 0, 1) := by
    dsimp only [g, Dγ, Dβ]
    rw [hterm_eq Cγ yγ zγ 0 0 1, hterm_eq Cβ yβ zβ 0 0 1]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one, pow_zero,
      pow_one, sub_neg_eq_add]
    have hΛ001 : 0 < Hypergeometric.srivastavaLambda (![] : Fin 0 → ℝ) ![] ![2, 3] ![2]
        ![1 / 2] ![1] ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] 0 0 1 :=
      srivastavaLambda_frustum_pos 0 0 1
    have hlin : Cβ * (zβ + zβ) < Cγ * (zγ + zγ) := by linarith
    have hmul := mul_lt_mul_of_pos_left hlin hΛ001
    linarith
  have hle_tsum : g (0, 0, 1) ≤ ∑' q, g q := by
    simpa using hg_sum.sum_le_tsum {(0, 0, 1)} (fun q _ ↦ hg_nn q)
  have htsum_pos : 0 < ∑' q, g q := hg_pos_001.trans_le hle_tsum
  have htsum_eq : (∑' q, g q) =
      (Cγ * Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] x yγ zγ -
        Cγ * Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] x yγ (-zγ)) -
      (Cβ * Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] x yβ zβ -
        Cβ * Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] x yβ (-zβ)) := by
    dsimp only [g, Dγ, Dβ]
    rw [hDγ_sum.tsum_sub hDβ_sum, tsum_mul_left, tsum_mul_left,
      hS_γ_pos.tsum_sub hS_γ_neg, hS_β_pos.tsum_sub hS_β_neg]
    simp only [T, ← Hypergeometric.srivastavaF3_def]
    ring
  linarith

/-! ### 2. Section 4, Problem 1: Stated Heights vs. Printed Radii and Sign Discrepancy -/

/-- Exact closed-form curved surface area for the hemiellipsoid `a = 3`, `b = 2`, `c = 1`
between the stated heights `h = √(1 / 5)` and `H = √(3 / 5)`, which lie directly on the closed
convergence boundary `c ^ 2 * γ ^ 2 = b ^ 2 * (1 - γ ^ 2)` with `β ^ 2 = 2 / 5` and
`γ ^ 2 = 4 / 5` (`Frustum.tex:528–553`). -/
theorem problem_1_stated_heights :
    frustumCurvedSurfaceArea 3 2 1 (Real.sqrt (1 / 5)) (Real.sqrt (3 / 5)) =
      (16 / 5 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (5 / 9) (-4 / 45) -
        (8 / 5 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (5 / 9) (-2 / 45) +
        (128 / 3375 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (5 / 9) (4 / 5) (-4 / 45) -
        (16 / 3375 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (5 / 9) (2 / 5) (-2 / 45) := by
  have hh : 0 < Real.sqrt (1 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hhH : Real.sqrt (1 / 5) < Real.sqrt (3 / 5) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hHc : Real.sqrt (3 / 5) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hγ2 : frustumGamma 1 (Real.sqrt (1 / 5)) ^ 2 = 4 / 5 := by
    rw [frustumGamma_sq (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hβ2 : frustumBeta 1 (Real.sqrt (3 / 5)) ^ 2 = 2 / 5 := by
    rw [frustumBeta_sq (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hγ6 : frustumGamma 1 (Real.sqrt (1 / 5)) ^ 6 = 64 / 125 := by
    calc frustumGamma 1 (Real.sqrt (1 / 5)) ^ 6
        = (frustumGamma 1 (Real.sqrt (1 / 5)) ^ 2) ^ 3 := by ring
      _ = (4 / 5) ^ 3 := by rw [hγ2]
      _ = 64 / 125 := by norm_num
  have hβ6 : frustumBeta 1 (Real.sqrt (3 / 5)) ^ 6 = 8 / 125 := by
    calc frustumBeta 1 (Real.sqrt (3 / 5)) ^ 6
        = (frustumBeta 1 (Real.sqrt (3 / 5)) ^ 2) ^ 3 := by ring
      _ = (2 / 5) ^ 3 := by rw [hβ2]
      _ = 8 / 125 := by norm_num
  have hconv : (1 : ℝ) ^ 2 * frustumGamma 1 (Real.sqrt (1 / 5)) ^ 2 ≤
      (2 : ℝ) ^ 2 * (1 - frustumGamma 1 (Real.sqrt (1 / 5)) ^ 2) := by
    rw [hγ2]
    norm_num
  have hthm := theorem_3_1 (a := 3) (b := 2) (c := 1)
    (h := Real.sqrt (1 / 5)) (H := Real.sqrt (3 / 5))
    (by norm_num) (by norm_num) (by norm_num) hh hhH hHc hconv
  dsimp only at hthm
  rw [hthm, hγ2, hβ2, hγ6, hβ6]
  norm_num
  ring

private lemma problem_1_repaired_radii :
    frustumBeta 1 (Real.sqrt (24 / 25)) = 1 / 5 ∧ frustumGamma 1 (4 / 5) = 3 / 5 := by
  constructor
  · rw [frustumBeta_apply, Real.sq_sqrt (by norm_num),
      show (1 : ℝ) - 24 / 25 / 1 ^ 2 = (1 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [frustumGamma_apply,
      show (1 : ℝ) - (4 / 5) ^ 2 / 1 ^ 2 = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- Exact closed-form curved surface area for `a = 3`, `b = 2`, `c = 1` at the heights `h = 4 / 5`
and `H = √(24 / 25)` corresponding to the radial parameters `β = 1 / 5` and `γ = 3 / 5`, with
negative third arguments `-1 / 25` and `-1 / 225` in Srivastava's $F^{(3)}$
(Eq. `P12.50` repaired, `Frustum.tex:534–550`). -/
theorem problem_1_beta_gamma_eq :
    frustumCurvedSurfaceArea 3 2 1 (4 / 5) (Real.sqrt (24 / 25)) =
      (36 / 25 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (5 / 9) (-1 / 25) -
        (4 / 25 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (5 / 9) (-1 / 225) +
        (216 / 62500 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (5 / 9) (9 / 25) (-1 / 25) -
        (16 / 3375000 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (5 / 9) (1 / 25) (-1 / 225) := by
  obtain ⟨hβ, hγ⟩ := problem_1_repaired_radii
  have hhH : (4 / 5 : ℝ) < Real.sqrt (24 / 25) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hHc : Real.sqrt (24 / 25) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hconv : (1 : ℝ) ^ 2 * frustumGamma 1 (4 / 5) ^ 2 ≤
      (2 : ℝ) ^ 2 * (1 - frustumGamma 1 (4 / 5) ^ 2) := by
    rw [hγ]
    norm_num
  have hthm := theorem_3_1 (a := 3) (b := 2) (c := 1)
    (h := 4 / 5) (H := Real.sqrt (24 / 25))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hhH hHc hconv
  dsimp only at hthm
  rw [hthm, hβ, hγ]
  norm_num
  ring

/-- The stated heights `h = √(1 / 5)` and `H = √(3 / 5)` on `c = 1` do not yield `β = 1 / 5` or
`γ = 3 / 5`, and produce a strictly larger curved surface area than the frustum with `β = 1 / 5`
and `γ = 3 / 5` (`h = 4 / 5`, `H = √(24 / 25)`). -/
theorem problem_1_beta_gamma_mismatch :
    frustumBeta 1 (Real.sqrt (3 / 5)) ≠ 1 / 5 ∧
      frustumGamma 1 (Real.sqrt (1 / 5)) ≠ 3 / 5 ∧
      frustumCurvedSurfaceArea 3 2 1 (4 / 5) (Real.sqrt (24 / 25)) <
        frustumCurvedSurfaceArea 3 2 1 (Real.sqrt (1 / 5)) (Real.sqrt (3 / 5)) := by
  have hβ_stated_sq : frustumBeta 1 (Real.sqrt (3 / 5)) ^ 2 = 2 / 5 := by
    rw [frustumBeta_sq (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hγ_stated_sq : frustumGamma 1 (Real.sqrt (1 / 5)) ^ 2 = 4 / 5 := by
    rw [frustumGamma_sq (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro h_eq
    rw [h_eq] at hβ_stated_sq
    norm_num at hβ_stated_sq
  · intro h_eq
    rw [h_eq] at hγ_stated_sq
    norm_num at hγ_stated_sq
  · obtain ⟨hβ1, hγ1⟩ := problem_1_repaired_radii
    have hhH1 : (4 / 5 : ℝ) < Real.sqrt (24 / 25) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hHc1 : Real.sqrt (24 / 25) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hh2 : 0 < Real.sqrt (1 / 5) := Real.sqrt_pos.mpr (by norm_num)
    have hhH2 : Real.sqrt (1 / 5) < Real.sqrt (3 / 5) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hHc2 : Real.sqrt (3 / 5) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have h_inner_int : ∀ r : ℝ,
        IntervalIntegrable (fun θ ↦ frustumIntegrand 3 2 1 r θ) volume (-Real.pi) Real.pi := by
      intro r
      have hcont : Continuous (fun θ : ℝ ↦ frustumIntegrand 3 2 1 r θ) := by
        simp_rw [frustumIntegrand_apply]
        fun_prop
      exact hcont.intervalIntegrable _ _
    have h_outer_int : ∀ {β γ : ℝ}, -1 < β → β ≤ γ → γ < 1 →
        IntervalIntegrable (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ)
          volume β γ := fun hβm hbg hγ1_lt ↦
      intervalIntegrable_inner_theta hbg
        ((continuousOn_frustumIntegrand 3 2 1 hβm hγ1_lt).mono
          (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
    have h_ub : frustumCurvedSurfaceArea 3 2 1 (4 / 5) (Real.sqrt (24 / 25)) ≤
        (54 / 25 : ℝ) * Real.pi := by
      rw [frustumCurvedSurfaceArea_eq_polar_integral_swap
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hhH1 hHc1, hβ1, hγ1]
      have h_in_ub : ∀ r ∈ Set.Icc (1 / 5 : ℝ) (3 / 5),
          (∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ) ≤
            (9 / 4 * Real.pi) * r := by
        intro r hr
        have hconst : (∫ _θ in (-Real.pi)..Real.pi, (9 / 8 : ℝ) * r) =
            (9 / 4 * Real.pi) * r := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hpi (h_inner_int r)
          intervalIntegrable_const fun θ _ ↦ ?_
        rw [frustumIntegrand_apply]
        have hr_nn : 0 ≤ r := by linarith [hr.1]
        have hr2 : r ^ 2 ≤ 9 / 25 := by nlinarith [hr.1, hr.2]
        have h1r : 16 / 25 ≤ 1 - r ^ 2 := by linarith
        have hrad_r : (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) ≤ 9 / 16 := by
          rw [one_pow, one_mul, div_le_iff₀ (by linarith)]
          linarith
        have htrig : Real.cos θ ^ 2 / 3 ^ 2 + Real.sin θ ^ 2 / 2 ^ 2 ≤ 1 / 4 := by
          have hcos : Real.cos θ ^ 2 / 9 ≤ Real.cos θ ^ 2 / 4 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)
          have h1 : Real.cos θ ^ 2 / 3 ^ 2 + Real.sin θ ^ 2 / 2 ^ 2 ≤
              (Real.cos θ ^ 2 + Real.sin θ ^ 2) / 4 := by linarith
          rwa [Real.cos_sq_add_sin_sq] at h1
        have hinside : 1 + (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) *
            (Real.cos θ ^ 2 / 3 ^ 2 + Real.sin θ ^ 2 / 2 ^ 2) ≤ (9 / 8) ^ 2 := by
          have hmul : (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) *
              (Real.cos θ ^ 2 / 3 ^ 2 + Real.sin θ ^ 2 / 2 ^ 2) ≤ (9 / 16) * (1 / 4) :=
            mul_le_mul hrad_r htrig (by positivity) (by norm_num)
          linarith
        have hsqrt : Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) *
            (Real.cos θ ^ 2 / 3 ^ 2 + Real.sin θ ^ 2 / 2 ^ 2)) ≤ 9 / 8 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, hinside⟩
        exact mul_le_mul_of_nonneg_right hsqrt hr_nn
      have h_out_ub : (∫ r in (1 / 5 : ℝ)..(3 / 5),
          ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ) ≤
          ∫ r in (1 / 5 : ℝ)..(3 / 5), (9 / 4 * Real.pi) * r :=
        intervalIntegral.integral_mono_on (by norm_num)
          (h_outer_int (by norm_num) (by norm_num) (by norm_num))
          ((continuous_const.mul continuous_id).intervalIntegrable _ _) h_in_ub
      have hid : (∫ r in (1 / 5 : ℝ)..(3 / 5), (9 / 4 * Real.pi) * r) =
          (9 / 25 : ℝ) * Real.pi := by
        rw [intervalIntegral.integral_const_mul]
        have hp1 : (∫ r in (1 / 5 : ℝ)..(3 / 5), r) =
            ((3 / 5 : ℝ) ^ 2 - (1 / 5 : ℝ) ^ 2) / 2 := by simp
        rw [hp1]
        ring
      rw [hid] at h_out_ub
      linarith
    have h_lb : (60 / 25 : ℝ) * Real.pi ≤
        frustumCurvedSurfaceArea 3 2 1 (Real.sqrt (1 / 5)) (Real.sqrt (3 / 5)) := by
      rw [frustumCurvedSurfaceArea_eq_polar_integral_swap
        (by norm_num) (by norm_num) (by norm_num) hh2 hhH2 hHc2]
      let β₂ := frustumBeta 1 (Real.sqrt (3 / 5))
      let γ₂ := frustumGamma 1 (Real.sqrt (1 / 5))
      have hβ₂_pos : 0 < β₂ := frustumBeta_pos (hh2.trans hhH2).le hHc2
      have hbg₂ : β₂ < γ₂ := frustumBeta_lt_frustumGamma hh2.le hhH2 hHc2.le
      have hγ₂_lt : γ₂ < 1 := frustumGamma_lt_one one_ne_zero hh2.ne'
      have h_in_lb : ∀ r ∈ Set.Icc β₂ γ₂,
          (2 * Real.pi) * r ≤ ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ := by
        intro r hr
        have hconst : (∫ _θ in (-Real.pi)..Real.pi, r) = (2 * Real.pi) * r := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hpi intervalIntegrable_const
          (h_inner_int r) fun θ _ ↦ ?_
        rw [frustumIntegrand_apply]
        have hr_nn : 0 ≤ r := hβ₂_pos.le.trans hr.1
        have h1r : 0 < 1 - r ^ 2 := by
          have hr1 : r < 1 := hr.2.trans_lt hγ₂_lt
          nlinarith
        have hsqrt : 1 ≤ Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) *
            (Real.cos θ ^ 2 / 3 ^ 2 + Real.sin θ ^ 2 / 2 ^ 2)) :=
          Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt hr_nn
      have h_out_lb : (∫ r in β₂..γ₂, (2 * Real.pi) * r) ≤
          ∫ r in β₂..γ₂, ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ :=
        intervalIntegral.integral_mono_on hbg₂.le
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)
          (h_outer_int (by linarith) hbg₂.le hγ₂_lt) h_in_lb
      have hid : (∫ r in β₂..γ₂, (2 * Real.pi) * r) = (2 / 5 : ℝ) * Real.pi := by
        rw [intervalIntegral.integral_const_mul]
        have hp1 : (∫ r in β₂..γ₂, r) = (γ₂ ^ 2 - β₂ ^ 2) / 2 := by simp
        rw [hp1, hγ_stated_sq, hβ_stated_sq]
        ring
      rw [hid] at h_out_lb
      linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hmid : (54 / 25 : ℝ) * Real.pi < (60 / 25 : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_right (by norm_num) hpi_pos
    exact (h_ub.trans_lt hmid).trans_le h_lb

/-- Replacing `-1 / 25` and `-1 / 225` with `+1 / 25` and `+1 / 225` in the third argument of
Srivastava's $F^{(3)}$ for `a = 3`, `b = 2`, `c = 1`, `h = 4 / 5`, `H = √(24 / 25)` yields a
value strictly greater than `frustumCurvedSurfaceArea 3 2 1 (4 / 5) (Real.sqrt (24 / 25))`. -/
theorem problem_1_sign_discrepancy :
    frustumCurvedSurfaceArea 3 2 1 (4 / 5) (Real.sqrt (24 / 25)) <
      (36 / 25 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (5 / 9) (-1 / 25) -
        (4 / 25 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (5 / 9) (-1 / 225) +
        (216 / 62500 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (5 / 9) (9 / 25) (1 / 25) -
        (16 / 3375000 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (5 / 9) (1 / 25) (1 / 225) := by
  rw [problem_1_beta_gamma_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgap := srivastava_frustum_sign_gap
    (x := 5 / 9) (yβ := 1 / 25) (yγ := 9 / 25) (zβ := 1 / 225) (zγ := 1 / 25)
    (Cβ := (16 / 3375000 : ℝ) * Real.pi) (Cγ := (216 / 62500 : ℝ) * Real.pi)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) hpi.le)
    (by
      have h1 : ((16 / 3375000 : ℝ) * Real.pi) * (1 / 225) =
          (16 / 759375000 : ℝ) * Real.pi := by ring
      have h2 : ((216 / 62500 : ℝ) * Real.pi) * (1 / 25) =
          (216 / 1562500 : ℝ) * Real.pi := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_right (by norm_num) hpi)
    (by norm_num)
  have hn1 : (-1 / 25 : ℝ) = -(1 / 25 : ℝ) := by norm_num
  have hn2 : (-1 / 225 : ℝ) = -(1 / 225 : ℝ) := by norm_num
  rw [hn1, hn2]
  linarith

/-! ### 3. Section 4, Problem 2: Exact Closed Form and Sign Discrepancy -/

private lemma problem_2_radii :
    frustumBeta 2 (Real.sqrt (91 / 25)) = 3 / 10 ∧ frustumGamma 2 (6 / 5) = 4 / 5 := by
  constructor
  · rw [frustumBeta_apply, Real.sq_sqrt (by norm_num),
      show (1 : ℝ) - 91 / 25 / 2 ^ 2 = (3 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [frustumGamma_apply,
      show (1 : ℝ) - (6 / 5) ^ 2 / 2 ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- Exact closed-form curved surface area for `a = 5`, `b = 3`, `c = 2`, `h = 6 / 5`, and
`H = √(91 / 25)` (`β = 3 / 10`, `γ = 4 / 5`), with negative third arguments `-64 / 625` and
`-9 / 625` in Srivastava's $F^{(3)}$ (Eq. `L12.50` repaired, `Frustum.tex:556–581`). -/
theorem problem_2_exact :
    frustumCurvedSurfaceArea 5 3 2 (6 / 5) (Real.sqrt (91 / 25)) =
      (144 / 25 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (16 / 25) (-64 / 625) -
        (81 / 100 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (16 / 25) (-9 / 625) +
        (6291456 / 100000000 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (16 / 25) (16 / 25) (-64 / 625) -
        (17496 / 100000000 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (16 / 25) (9 / 100) (-9 / 625) := by
  obtain ⟨hβ, hγ⟩ := problem_2_radii
  have hhH : (6 / 5 : ℝ) < Real.sqrt (91 / 25) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hHc : Real.sqrt (91 / 25) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hconv : (2 : ℝ) ^ 2 * frustumGamma 2 (6 / 5) ^ 2 ≤
      (3 : ℝ) ^ 2 * (1 - frustumGamma 2 (6 / 5) ^ 2) := by
    rw [hγ]
    norm_num
  have hthm := theorem_3_1 (a := 5) (b := 3) (c := 2)
    (h := 6 / 5) (H := Real.sqrt (91 / 25))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hhH hHc hconv
  dsimp only at hthm
  rw [hthm, hβ, hγ]
  norm_num
  ring

/-- Replacing `-64 / 625` and `-9 / 625` with `+64 / 625` and `+9 / 625` in the third argument
of Srivastava's $F^{(3)}$ for `a = 5`, `b = 3`, `c = 2`, `h = 6 / 5`, `H = √(91 / 25)` yields a
value strictly greater than `frustumCurvedSurfaceArea 5 3 2 (6 / 5) (Real.sqrt (91 / 25))`. -/
theorem problem_2_sign_discrepancy :
    frustumCurvedSurfaceArea 5 3 2 (6 / 5) (Real.sqrt (91 / 25)) <
      (144 / 25 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (16 / 25) (-64 / 625) -
        (81 / 100 : ℝ) * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 (16 / 25) (-9 / 625) +
        (6291456 / 100000000 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (16 / 25) (16 / 25) (64 / 625) -
        (17496 / 100000000 : ℝ) * Real.pi *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2] (16 / 25) (9 / 100) (9 / 625) := by
  rw [problem_2_exact]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgap := srivastava_frustum_sign_gap
    (x := 16 / 25) (yβ := 9 / 100) (yγ := 16 / 25) (zβ := 9 / 625) (zγ := 64 / 625)
    (Cβ := (17496 / 100000000 : ℝ) * Real.pi) (Cγ := (6291456 / 100000000 : ℝ) * Real.pi)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) hpi.le)
    (by
      have h1 : ((17496 / 100000000 : ℝ) * Real.pi) * (9 / 625) =
          (157464 / 62500000000 : ℝ) * Real.pi := by ring
      have h2 : ((6291456 / 100000000 : ℝ) * Real.pi) * (64 / 625) =
          (402653184 / 62500000000 : ℝ) * Real.pi := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_right (by norm_num) hpi)
    (by norm_num)
  have hn1 : (-64 / 625 : ℝ) = -(64 / 625 : ℝ) := by norm_num
  have hn2 : (-9 / 625 : ℝ) = -(9 / 625 : ℝ) := by norm_num
  rw [hn1, hn2]
  linarith

end Papers.arxiv_2210_07964
