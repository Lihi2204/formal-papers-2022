module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "Sums of Fibonacci
   numbers close to a power of 2", arXiv:2206.10356, https://arxiv.org/abs/2206.10356. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10356.Defs

import Papers.arxiv_2206_10356.LogBounds
import Papers.arxiv_2206_10356.MatveevBound
import PaperLib.NumberTheory.DiophantineApproximation.DujellaPetho
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Baker–Davenport and Legendre Reduction for `n > 250`

This module formalizes Section 3.2 of Hasanalizade (`arXiv:2206.10356`), reducing the large
Matveev upper bounds `a < 4.5e28` and `n < 6.6e28` to eliminate all candidate solutions with
`n > 250`. In particular:

1. Single-Fibonacci boundary cases `m = n` and `m = n - 1` (and `m = 1` reduced to `m = 2`) are
   eliminated internally via `single_fib_bound_of_gt_250`, `single_fib_close_approx`, and
   `single_fib_dp_bound`.
2. Step 1 (plus Step 1b correcting the Case 2 `n - a` bound) shows `n - m < 158` and
   `a < 1.3e16`.
3. Step 2 eliminates all `1 ≤ n - m < 158` with `n - m ∉ {2, 6}` via `step2_dp_bound`, and
   eliminates `n - m ∈ {2, 6}` via Legendre's criterion (`Real.legendre_bound_of_convDen_gt`)
   at `q_{36}` and `n_lt_187_of_legendre`.

## Main declarations

- `Papers.arxiv_2206_10356.no_single_fibCloseToPowTwo_of_gt_250`: no single Fibonacci number
  with `k > 250` is close to a positive power of `2`.
- `Papers.arxiv_2206_10356.n_sub_m_lt_158_of_gt_250`: Step 1 reduction yielding `n - m < 158`
  when `n > 250` and `m ≥ 2`.
- `Papers.arxiv_2206_10356.no_fibSumCloseToPowTwo_of_gt_250`: no solution `(n, m, a)` to
  `IsFibSumCloseToPowTwo` exists with `n > 250`.
- `Papers.arxiv_2206_10356.no_lucasCloseToPowTwo_of_gt_249`: no solution `(n, a)` to
  `IsLucasCloseToPowTwo` exists with `n > 249`.

## Source correspondence

Formalizes Section 3.2 (`\eqref{Eq15}`–`\eqref{Eq17}`) of Elchin Hasanalizade, *Sums of Fibonacci
numbers close to a power of 2*, `arXiv:2206.10356`.

## Formalization Notes

- Because the repaired Case 2 inequality (`n_sub_a_gt_repaired`) yields `n ≤ 516` rather than
  `n < 213` when `n - a < 158`, `n_sub_m_lt_158_of_gt_250` runs a second Dujella–Pethő iteration at
  `q_9 = 2761` (`step1b_dp_bound`) to rule out `n - a < 158` for `n > 250`.
- Step 2 gives `a < 141` (`step2_dp_bound`) rather than `a ≤ 67`, still contradicting `170 ≤ a`.
-/

public section

namespace Papers.arxiv_2206_10356

section PrivateHelpers

private lemma div_log2_038_gt : (-2 : ℝ) < Real.log 0.38 / Real.log 2 := by
  have h1 : Real.log ((2 : ℝ) ^ (-2 : ℤ)) < Real.log 0.38 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_zpow] at h1
  rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
  simpa using h1

private lemma log_div_fourth_bound_red {x X₀ : ℝ} (hX₀ : 0 < X₀) (hx : X₀ ≤ x) :
    let u := Real.sqrt (Real.sqrt (x / X₀)) - 1
    0 ≤ u ∧ x = X₀ * (u + 1) ^ 4 ∧ 1 + 4 * u ≤ (u + 1) ^ 4 ∧
      Real.log x ≤ Real.log X₀ + 4 * u := by
  set s := Real.sqrt (Real.sqrt (x / X₀))
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr ((one_le_div hX₀).mpr hx))
  have hs4 : s ^ 4 = x / X₀ := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (by linarith) hX₀.le)]
  have hx_eq : x = X₀ * s ^ 4 := by
    rw [hs4]
    field_simp [hX₀.ne']
  have hlog : Real.log x ≤ Real.log X₀ + 4 * (s - 1) := by
    rw [hx_eq, Real.log_mul hX₀.ne' (pow_ne_zero 4 (by linarith : s ≠ 0)), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    norm_num
    linarith
  have hpoly : 1 + 4 * (s - 1) ≤ ((s - 1) + 1) ^ 4 := by
    have : 0 ≤ 6 * (s - 1) ^ 2 + 4 * (s - 1) ^ 3 + (s - 1) ^ 4 := by
      positivity [sub_nonneg.mpr hs1]
    linarith [show ((s - 1) + 1) ^ 4 =
      1 + 4 * (s - 1) + 6 * (s - 1) ^ 2 + 4 * (s - 1) ^ 3 + (s - 1) ^ 4 by ring]
  exact ⟨by linarith, by rw [sub_add_cancel]; exact hx_eq, hpoly, hlog⟩

private lemma two_rpow_neg_half_eq (w : ℝ) :
    (Real.sqrt 2) ^ (-w) = (2 : ℝ) ^ (-(w / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma eq13_dp_ineq {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) (hκ : 4 ≤ min (n - m) (n - a)) :
    0 < |(a : ℝ) * gamma - (n : ℝ) + mu1| ∧
      |(a : ℝ) * gamma - (n : ℝ) + mu1| <
        (3 * Real.sqrt 5 / Real.log Real.goldenRatio) *
          Real.goldenRatio ^ (-((min (n - m) (n - a) : ℕ) : ℝ)) := by
  have hmn : m ≤ n := ((isFibSumCloseToPowTwo_iff n m a).mp hsol).2.1
  have han : a < n := a_lt_n_of_gt_250 hsol hn
  have hphi_pos := Real.goldenRatio_pos
  have hlogphi_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  set κ : ℕ := min (n - m) (n - a)
  set z₁ : ℝ :=
    (a : ℝ) * Real.log 2 - (n : ℝ) * Real.log Real.goldenRatio + Real.log (Real.sqrt 5)
  have hz_div :
      z₁ / Real.log Real.goldenRatio = (a : ℝ) * gamma - (n : ℝ) + mu1 := by
    dsimp [z₁]
    rw [gamma_def, mu1_eq_log_sqrt_five]
    field_simp [hlogphi_pos.ne']
  have hexp_eq :
      Real.exp z₁ = (2 : ℝ) ^ a * Real.goldenRatio ^ (-(n : ℤ)) * Real.sqrt 5 := by
    rw [show z₁ = Real.log 2 * (a : ℝ) + Real.log Real.goldenRatio * (-(n : ℝ)) +
        Real.log (Real.sqrt 5) by dsimp [z₁]; ring,
      Real.exp_add, Real.exp_add, Real.exp_mul, Real.exp_log (by norm_num),
      Real.exp_mul, Real.exp_log hphi_pos, Real.exp_log hsqrt_pos,
      Real.rpow_natCast, ← Int.cast_natCast n, ← Int.cast_neg, Real.rpow_intCast]
  have hne_exp : Real.exp z₁ - 1 ≠ 0 := by
    rw [hexp_eq]
    exact lambda2_ne_zero (by omega)
  have hz_ne : z₁ ≠ 0 := fun h0 ↦ hne_exp (by rw [h0, Real.exp_zero, sub_self])
  have hmax_le :
      max (Real.goldenRatio ^ ((m : ℤ) - n)) (Real.goldenRatio ^ ((a : ℤ) - n)) ≤
        Real.goldenRatio ^ (-(κ : ℤ)) := by
    refine max_le ?_ ?_
    · rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le ?_
      have hκ1 : κ ≤ n - m := min_le_left _ _
      exact_mod_cast (by omega : (m : ℤ) - n ≤ -(κ : ℤ))
    · rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le ?_
      have hκ2 : κ ≤ n - a := min_le_right _ _
      exact_mod_cast (by omega : (a : ℤ) - n ≤ -(κ : ℤ))
  have hmax_le' :
      max (Real.goldenRatio ^ ((m : ℤ) - n)) (Real.goldenRatio ^ ((a : ℤ) - n)) ≤
        Real.goldenRatio ^ (-(κ : ℝ)) := by
    simpa [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast] using hmax_le
  have h13 := eq13_bound hsol hn hm
  rw [← hexp_eq] at h13
  have hexp_lt :
      |Real.exp z₁ - 1| < (3 * Real.sqrt 5 / 2) * Real.goldenRatio ^ (-(κ : ℝ)) :=
    h13.trans_le (mul_le_mul_of_nonneg_left hmax_le' (by positivity))
  have hphi_neg4 : Real.goldenRatio ^ (-(κ : ℝ)) < 1 / 6.85 := by
    have hpow : Real.goldenRatio ^ (-(κ : ℝ)) ≤ Real.goldenRatio ^ (-4 : ℤ) := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le
        (by exact_mod_cast (by omega : -(κ : ℤ) ≤ -4))
    have h4 : (6.85 : ℝ) < Real.goldenRatio ^ 4 := by
      have h1 := pow_lt_pow_left₀ goldenRatio_gt (by norm_num) (by norm_num : 4 ≠ 0)
      linarith [show (6.85 : ℝ) < (1.618 : ℝ) ^ 4 by norm_num]
    have hinv4 : Real.goldenRatio ^ (-4 : ℤ) < 1 / 6.85 := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
      exact inv_strictAnti₀ (by norm_num) h4
    exact hpow.trans_lt hinv4
  have hhalf : |Real.exp z₁ - 1| < 1 / 2 := by
    have hs := sqrt_five_lt
    nlinarith [show (0 : ℝ) < 3 * Real.sqrt 5 / 2 by positivity]
  have hz_abs := abs_lt_two_mul_abs_exp_sub_one hz_ne hhalf
  have hpos_lhs : 0 < |(a : ℝ) * gamma - (n : ℝ) + mu1| := by
    rw [← hz_div, abs_pos]
    exact div_ne_zero hz_ne hlogphi_pos.ne'
  refine ⟨hpos_lhs, ?_⟩
  rw [← hz_div, abs_div, abs_of_pos hlogphi_pos, div_lt_iff₀ hlogphi_pos]
  calc |z₁|
    _ < 2 * |Real.exp z₁ - 1| := hz_abs
    _ < 2 * ((3 * Real.sqrt 5 / 2) * Real.goldenRatio ^ (-(κ : ℝ))) := by linarith
    _ = (3 * Real.sqrt 5 / Real.log Real.goldenRatio) * Real.goldenRatio ^ (-(κ : ℝ)) *
          Real.log Real.goldenRatio := by
      field_simp [hlogphi_pos.ne']

private lemma a_lt_13e15_of_gt_250 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) (hnm : n - m < 158) : (a : ℝ) < 1.3e16 := by
  by_contra! ha_ge
  have h12 := matveev_bound_eq12 hsol (by omega) hm
  have hmn : m ≤ n := ((isFibSumCloseToPowTwo_iff n m a).mp hsol).2.1
  have hnm_r : (n : ℝ) - (m : ℝ) ≤ 157 := by exact_mod_cast (by omega : n - m ≤ 157)
  have hnm_nn : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hmn)
  have hphi_lt := log_goldenRatio_lt
  have hphi_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrhs : ((a : ℝ) / 2 - 1) * Real.log 2 < 1.106e14 * Real.log n := by
    have : 3 + ((n : ℝ) - m) * Real.log Real.goldenRatio < 79 := by nlinarith
    have := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < 1.4e12 * Real.log n)
    linarith
  have hna : (n : ℝ) * 0.6942 - 3 < (a : ℝ) := by
    have := a_gt_eq7 hsol (by omega)
    have := div_log2_038_gt
    have := log_goldenRatio_div_log_two_gt
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hu0, ha_eq, hpoly, hlog_a⟩ :=
    log_div_fourth_bound_red (by norm_num : (0 : ℝ) < 1.3e16) ha_ge
  set u := Real.sqrt (Real.sqrt ((a : ℝ) / 1.3e16)) - 1
  have hlog_13e15 : Real.log (1.3e16 : ℝ) < 38.2 := by
    have h1 := Real.log_lt_log (by norm_num : (0 : ℝ) < 1.3e16)
      (by norm_num : (1.3e16 : ℝ) < (2 : ℝ) ^ 55)
    rw [Real.log_pow] at h1
    linarith [Real.log_two_lt_d9]
  have hlog_n : Real.log n < 39 + 4 * u := by
    have hn_lt : (n : ℝ) < 2 * (a : ℝ) := by linarith
    have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hn_lt
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith [Real.log_two_lt_d9]
  have ha_ge2 : 1.3e16 * (1 + 4 * u) ≤ (a : ℝ) := by
    rw [ha_eq]
    nlinarith
  have hlhs : (0.65e16 * (1 + 4 * u) - 1) * 0.6931471803 ≤ ((a : ℝ) / 2 - 1) * Real.log 2 :=
    mul_le_mul (by linarith) Real.log_two_gt_d9.le (by norm_num) (by nlinarith)
  nlinarith

private lemma eq9_dp_ineq {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) :
    0 < |(a : ℝ) * gamma - (n : ℝ) + muT (n - m)| ∧
      |(a : ℝ) * gamma - (n : ℝ) + muT (n - m)| <
        (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-((a : ℝ) / 2)) := by
  have ha170 := two_le_a_of_gt_250 hsol hn
  have hmn : m ≤ n := ((isFibSumCloseToPowTwo_iff n m a).mp hsol).2.1
  have hphi_pos := Real.goldenRatio_pos
  have hlogphi_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  set t : ℕ := n - m
  have hmt : ((m : ℤ) - n) = -(t : ℤ) := by dsimp [t]; omega
  set z₂ : ℝ := (a : ℝ) * Real.log 2 - (n : ℝ) * Real.log Real.goldenRatio + Real.log (phiT t)
  have hz_div : z₂ / Real.log Real.goldenRatio = (a : ℝ) * gamma - (n : ℝ) + muT t := by
    dsimp [z₂]
    rw [gamma_def, muT_apply]
    field_simp [hlogphi_pos.ne']
  have hphiT_pos : 0 < phiT t := by rw [phiT_apply]; positivity
  have hexp_eq :
      Real.exp (-z₂) =
        (Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ ((m : ℤ) - n))) /
          ((2 : ℝ) ^ a * Real.sqrt 5) := by
    rw [show -z₂ = Real.log 2 * (-(a : ℝ)) + Real.log Real.goldenRatio * (n : ℝ) +
          (-Real.log (phiT t)) by dsimp [z₂]; ring,
      Real.exp_add, Real.exp_add, Real.exp_mul, Real.exp_log (by norm_num),
      Real.exp_mul, Real.exp_log hphi_pos, Real.exp_neg, Real.exp_log hphiT_pos,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast,
      phiT_apply, hmt]
    have h1 : 1 + Real.goldenRatio ^ (-(t : ℤ)) ≠ 0 := by positivity
    field_simp [hsqrt_pos.ne', h1]
  have hne_exp : Real.exp (-z₂) - 1 ≠ 0 := by
    rw [hexp_eq, show (Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ ((m : ℤ) - n))) /
        ((2 : ℝ) ^ a * Real.sqrt 5) =
      (2 : ℝ) ^ (-(a : ℤ)) * Real.goldenRatio ^ n *
        ((1 + Real.goldenRatio ^ ((m : ℤ) - n)) / Real.sqrt 5) by
      rw [zpow_neg, zpow_natCast]; ring]
    exact lambda1_ne_zero (by omega)
  have hz_ne : -z₂ ≠ 0 := fun h0 ↦ hne_exp (by rw [h0, Real.exp_zero, sub_self])
  have h9 := eq9_bound hsol (by omega) hm
  rw [← hexp_eq] at h9
  have hexp_lt : |Real.exp (-z₂) - 1| < 2 * (2 : ℝ) ^ (-((a : ℝ) / 2)) := by
    simpa [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm] using h9
  have hhalf : |Real.exp (-z₂) - 1| < 1 / 2 := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith [show (6 : ℝ) ≤ a by exact_mod_cast (by omega : 6 ≤ a)] :
        -((a : ℝ) / 2) ≤ ((-3 : ℤ) : ℝ))
    rw [Real.rpow_intCast] at hp
    norm_num at hp
    linarith
  have hz_abs := abs_lt_two_mul_abs_exp_sub_one hz_ne hhalf
  rw [abs_neg] at hz_abs
  have hpos_lhs : 0 < |(a : ℝ) * gamma - (n : ℝ) + muT t| := by
    rw [← hz_div, abs_pos]
    exact div_ne_zero (neg_ne_zero.mp hz_ne) hlogphi_pos.ne'
  refine ⟨hpos_lhs, ?_⟩
  rw [← hz_div, abs_div, abs_of_pos hlogphi_pos, div_lt_iff₀ hlogphi_pos]
  calc |z₂|
    _ < 2 * |Real.exp (-z₂) - 1| := hz_abs
    _ < 2 * (2 * (2 : ℝ) ^ (-((a : ℝ) / 2))) := by linarith
    _ = (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-((a : ℝ) / 2)) *
          Real.log Real.goldenRatio := by
      field_simp [hlogphi_pos.ne']; ring

end PrivateHelpers

/-! ### Single-Fibonacci Elimination (`m = n`, `m = n - 1`) -/

/-- No single Fibonacci number `F_k` with `k > 250` is close to a positive power of `2`. -/
theorem no_single_fibCloseToPowTwo_of_gt_250 {k b : ℕ} (hk : 250 < k) (hb : 1 ≤ b)
    (hclose : IsCloseToPowTwo (Nat.fib k) b) : False := by
  obtain ⟨hb170, _, hb_lt, _⟩ := single_fib_bound_of_gt_250 hk hb hclose
  have happrox := single_fib_close_approx hk hb hclose
  rw [← mu1_def, ← two_rpow_neg_half_eq (b : ℝ)] at happrox
  have hdp := Real.dujella_petho_convergent (γ := gamma) (μ := mu1)
    (A := 4 / Real.log Real.goldenRatio) (B := Real.sqrt 2) (M := (3e14 : ℝ))
    (k := 41) (u := b) (v := (k : ℤ)) (w := (b : ℝ))
    (div_pos (by norm_num) (Real.log_pos Real.one_lt_goldenRatio))
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
    hb_lt.le single_fib_dp_bound.1 (by simpa using happrox)
  have hb_lt131 : (b : ℝ) < 131 := hdp.trans single_fib_dp_bound.2
  have hb170_r : (170 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb170
  linarith

/-! ### Step 1 and Step 2 Reductions -/

/-- Step 1 Baker–Davenport reduction (paired with Step 1b on `q_9`): any Fibonacci-sum solution
with `n > 250` and `m ≥ 2` satisfies `n - m < 158`. -/
theorem n_sub_m_lt_158_of_gt_250 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) : n - m < 158 := by
  have hlt := a_lt_45e28_and_n_lt_66e28 hsol hn hm
  have hκ158 : min (n - m) (n - a) < 158 := by
    by_contra! hge
    obtain ⟨_, happrox⟩ := eq13_dp_ineq hsol hn hm (by omega)
    have hdp := Real.dujella_petho_convergent (γ := gamma) (μ := mu1)
      (A := 3 * Real.sqrt 5 / Real.log Real.goldenRatio) (B := Real.goldenRatio)
      (M := (4.5e28 : ℝ)) (k := 67) (u := a) (v := (n : ℤ))
      (w := ((min (n - m) (n - a) : ℕ) : ℝ))
      (div_pos (by positivity) (Real.log_pos Real.one_lt_goldenRatio))
      Real.one_lt_goldenRatio hlt.1.le step1_dp_bound.1 (by simpa using happrox)
    have hlt_r : ((min (n - m) (n - a) : ℕ) : ℝ) < 158 := hdp.trans step1_dp_bound.2
    have hge_r : (158 : ℝ) ≤ ((min (n - m) (n - a) : ℕ) : ℝ) := by exact_mod_cast hge
    linarith
  by_cases hnm : n - m < 158
  · exact hnm
  · have hna_lt : n - a < 158 := by omega
    have ha170 := two_le_a_of_gt_250 hsol hn
    have han := a_lt_n_of_gt_250 hsol hn
    have hrep := n_sub_a_gt_repaired hsol (by omega) (by omega)
    have hdiff_gt : (0.3057 : ℝ) < (Real.log 2 - Real.log Real.goldenRatio) / Real.log 2 := by
      rw [sub_div, div_self (Real.log_pos (by norm_num)).ne']
      linarith [log_goldenRatio_div_log_two_lt]
    have hna_r : (n : ℝ) - (a : ℝ) ≤ 157 := by
      rw [← Nat.cast_sub han.le]
      exact_mod_cast (by omega : n - a ≤ 157)
    have hn517 : (n : ℝ) < 517 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have ha362 : (a : ℝ) ≤ 362 := by
      have ha7 := a_lt_eq7 hsol (by omega) (by omega)
      have hrat := log_goldenRatio_div_log_two_lt
      nlinarith
    have hκ27 : min (n - m) (n - a) < 27 := by
      by_contra! hge27
      obtain ⟨_, happrox⟩ := eq13_dp_ineq hsol hn hm (by omega)
      have hdp := Real.dujella_petho_convergent (γ := gamma) (μ := mu1)
        (A := 3 * Real.sqrt 5 / Real.log Real.goldenRatio) (B := Real.goldenRatio)
        (M := (362 : ℝ)) (k := 9) (u := a) (v := (n : ℤ))
        (w := ((min (n - m) (n - a) : ℕ) : ℝ))
        (div_pos (by positivity) (Real.log_pos Real.one_lt_goldenRatio))
        Real.one_lt_goldenRatio ha362 step1b_dp_bound.1 (by simpa using happrox)
      have hlt_r : ((min (n - m) (n - a) : ℕ) : ℝ) < 27 := hdp.trans step1b_dp_bound.2
      have hge_r : (27 : ℝ) ≤ ((min (n - m) (n - a) : ℕ) : ℝ) := by exact_mod_cast hge27
      linarith
    have hna26 : (n : ℝ) - (a : ℝ) ≤ 26 := by
      rw [← Nat.cast_sub han.le]
      exact_mod_cast (by omega : n - a ≤ 26)
    have hn_r : (251 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exfalso
    nlinarith

/-- Step 2 Baker–Davenport elimination for all differences `1 ≤ n - m < 158` with
`n - m ≠ 2` and `n - m ≠ 6`. -/
theorem not_t_ne_2_6_of_gt_250 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) (hmn : m + 1 ≤ n)
    (ht2 : n - m ≠ 2) (ht6 : n - m ≠ 6) : False := by
  have hnm := n_sub_m_lt_158_of_gt_250 hsol hn hm
  have ha_lt := a_lt_13e15_of_gt_250 hsol hn hm hnm
  have ha170 := two_le_a_of_gt_250 hsol hn
  obtain ⟨_, happrox⟩ := eq9_dp_ineq hsol hn hm
  rw [← two_rpow_neg_half_eq (a : ℝ)] at happrox
  have hstep := step2_dp_bound (t := n - m) (by omega) (by omega) ht2 ht6
  have hdp := Real.dujella_petho_convergent (γ := gamma) (μ := muT (n - m))
    (A := 4 / Real.log Real.goldenRatio) (B := Real.sqrt 2) (M := (1.3e16 : ℝ))
    (k := 41) (u := a) (v := (n : ℤ)) (w := (a : ℝ))
    (div_pos (by norm_num) (Real.log_pos Real.one_lt_goldenRatio))
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
    ha_lt.le hstep.1 (by simpa using happrox)
  have ha_lt141 : (a : ℝ) < 141 := hdp.trans hstep.2
  have ha170_r : (170 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha170
  linarith

/-- Legendre elimination for the special differences `n - m = 2` and `n - m = 6`. -/
theorem not_t_eq_2_or_6_of_gt_250 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) (hcase : n - m = 2 ∨ n - m = 6) : False := by
  have hnm := n_sub_m_lt_158_of_gt_250 hsol hn hm
  have ha_lt := a_lt_13e15_of_gt_250 hsol hn hm hnm
  have ha170 := two_le_a_of_gt_250 hsol hn
  obtain ⟨_, happrox⟩ := eq9_dp_ineq hsol hn hm
  have hq36 : (13 * 10 ^ 15 : ℕ) < Dynamics.convDen gamma 36 := by
    rw [convDen_gamma_36_eq]
    decide
  have h13_eq : ((13 * 10 ^ 15 : ℕ) : ℝ) = (1.3e16 : ℝ) := by norm_num
  have ha_nat_lt : a < 13 * 10 ^ 15 := by
    exact_mod_cast (show (a : ℝ) < ((13 * 10 ^ 15 : ℕ) : ℝ) from h13_eq.symm ▸ ha_lt)
  rcases hcase with ht2 | ht6
  · rw [ht2, muT_two] at happrox
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hleg := Real.legendre_bound_of_convDen_gt irrational_gamma (M := 13 * 10 ^ 15) (N := 36)
      (by decide) hq36 (r := (n - 1 : ℤ)) (s := a) (by omega) ha_nat_lt
    rw [sup_cfPartQuotNat_gamma_36_eq] at hleg
    have hdiff : |gamma - ((n - 1 : ℤ) : ℝ) / (a : ℝ)| =
        |(a : ℝ) * gamma - (n : ℝ) + 1| / (a : ℝ) := by
      rw [show gamma - ((n - 1 : ℤ) : ℝ) / (a : ℝ) =
          ((a : ℝ) * gamma - (n : ℝ) + 1) / (a : ℝ) by
        push_cast; field_simp [ha_pos.ne']; ring, abs_div, abs_of_pos ha_pos]
    rw [hdiff, lt_div_iff₀ ha_pos] at hleg
    have hcomb : 1 / (136 * (a : ℝ)) <
        (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-(a : ℝ) / 2) := by
      have h1 : 1 / ((134 + 2 : ℕ) * (a : ℝ) ^ 2) * (a : ℝ) = 1 / (136 * (a : ℝ)) := by
        push_cast
        field_simp [ha_pos.ne']
      rw [neg_div]
      linarith
    have hn187 := n_lt_187_of_legendre hsol (by omega) (by omega) ha_lt hcomb
    omega
  · rw [ht6, muT_six] at happrox
    set s : ℕ := a - 1
    have hs_pos : 0 < s := by dsimp [s]; omega
    have hs_lt : s < 13 * 10 ^ 15 := by dsimp [s]; omega
    have hs_lt_r : (s : ℝ) < 1.3e16 := by
      rw [← h13_eq]
      exact_mod_cast hs_lt
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by positivity
    have hleg := Real.legendre_bound_of_convDen_gt irrational_gamma (M := 13 * 10 ^ 15) (N := 36)
      (by decide) hq36 (r := (n - 3 : ℤ)) (s := s) hs_pos hs_lt
    rw [sup_cfPartQuotNat_gamma_36_eq] at hleg
    have hcast_s : (s : ℝ) = (a : ℝ) - 1 := by
      dsimp [s]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hdiff : |gamma - ((n - 3 : ℤ) : ℝ) / (s : ℝ)| =
        |(a : ℝ) * gamma - (n : ℝ) + (3 - gamma)| / (s : ℝ) := by
      rw [show gamma - ((n - 3 : ℤ) : ℝ) / (s : ℝ) =
          ((a : ℝ) * gamma - (n : ℝ) + (3 - gamma)) / (s : ℝ) by
        rw [hcast_s]; push_cast; field_simp [show (a : ℝ) - 1 ≠ 0 by linarith]; ring,
        abs_div, abs_of_pos hs_pos_r]
    rw [hdiff, lt_div_iff₀ hs_pos_r] at hleg
    have hcomb : 1 / (136 * (s : ℝ)) <
        (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-(a : ℝ) / 2) := by
      have h1 : 1 / ((134 + 2 : ℕ) * (s : ℝ) ^ 2) * (s : ℝ) = 1 / (136 * (s : ℝ)) := by
        push_cast
        field_simp [hs_pos_r.ne']
      rw [neg_div]
      linarith
    have hn187 := n_lt_187_of_legendre hsol (by omega) hs_pos hs_lt_r hcomb
    omega

/-! ### Nonexistence for `n > 250` -/

/-- No Fibonacci-sum solution `(n, m, a)` to `|F_n + F_m - 2^a| < 2^(a/2)` exists with `n > 250`.
-/
theorem no_fibSumCloseToPowTwo_of_gt_250 {n m a : ℕ}
    (hsol : IsFibSumCloseToPowTwo n m a) (hn : 250 < n) : False := by
  have hsol' := (isFibSumCloseToPowTwo_iff n m a).mp hsol
  obtain ⟨hm1, hmn, ha1, _⟩ := hsol'
  have ha170 := two_le_a_of_gt_250 hsol hn
  have hred : ∀ {m' : ℕ}, 2 ≤ m' → m' ≤ n → IsFibSumCloseToPowTwo n m' a → False := by
    intro m' hm'2 hm'n hsol''
    have hclose'' := ((isFibSumCloseToPowTwo_iff n m' a).mp hsol'').2.2.2
    by_cases hm'_eq_n : m' = n
    · subst m'
      have hhalf_sq : IsCloseToPowTwo (Nat.fib n) (a - 1) := by
        rw [isCloseToPowTwo_iff] at hclose'' ⊢
        have h2a : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha1]
        have h1 : |(Nat.fib n + Nat.fib n : ℝ) - (2 : ℝ) ^ a| =
            2 * |(Nat.fib n : ℝ) - (2 : ℝ) ^ (a - 1)| := by
          rw [show (Nat.fib n + Nat.fib n : ℝ) - (2 : ℝ) ^ a =
              2 * ((Nat.fib n : ℝ) - (2 : ℝ) ^ (a - 1)) by linarith [h2a],
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hdiv : |(Nat.fib n : ℝ) - (2 : ℝ) ^ (a - 1)| <
            (2 : ℝ) ^ ((a : ℝ) / 2) / 2 := by
          push_cast at hclose''
          linarith
        have hexp : (2 : ℝ) ^ ((a : ℝ) / 2) / 2 ≤ (2 : ℝ) ^ (((a - 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_sub_one (by norm_num), Nat.cast_sub ha1, Nat.cast_one]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact hdiv.trans_le hexp
      exact no_single_fibCloseToPowTwo_of_gt_250 hn (by omega) hhalf_sq
    · by_cases hm'_eq : m' + 1 = n
      · have hfib : Nat.fib n + Nat.fib m' = Nat.fib (n + 1) := by
          rw [← hm'_eq, add_comm (Nat.fib (m' + 1)), ← Nat.fib_add_two]
        rw [isCloseToPowTwo_iff] at hclose''
        have hclose' : IsCloseToPowTwo (Nat.fib (n + 1)) a := by
          rw [isCloseToPowTwo_iff, ← hfib]
          exact_mod_cast hclose''
        exact no_single_fibCloseToPowTwo_of_gt_250 (by omega) ha1 hclose'
      · by_cases h26 : n - m' = 2 ∨ n - m' = 6
        · exact not_t_eq_2_or_6_of_gt_250 hsol'' hn hm'2 h26
        · push Not at h26
          exact not_t_ne_2_6_of_gt_250 hsol'' hn hm'2 (by omega) h26.1 h26.2
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · exact hred (by norm_num) (by omega) (isFibSumCloseToPowTwo_of_m_eq_one hsol (by omega))
  · exact hred hm2 hmn hsol

/-- No Lucas-number solution `(n, a)` to `|L_n - 2^a| < 2^(a/2)` exists with `n > 249`. -/
theorem no_lucasCloseToPowTwo_of_gt_249 {n a : ℕ}
    (hsol : IsLucasCloseToPowTwo n a) (hn : 249 < n) : False := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hne : n = n - 1 + 1 := by omega
  rw [hne] at hsol
  exact no_fibSumCloseToPowTwo_of_gt_250 ((isLucasCloseToPowTwo_succ_iff_fibSum hn1).mp hsol)
    (by omega)

end Papers.arxiv_2206_10356
