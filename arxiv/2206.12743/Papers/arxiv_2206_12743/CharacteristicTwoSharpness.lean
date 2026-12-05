module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12743.EulerCofactor
public import Papers.arxiv_2206_12743.RootFreeEstimates

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2206_12743.CharacteristicTwoApprox
import Papers.arxiv_2206_12743.SelbergDelange

/-!
# Characteristic-Two Hypothesis-Sharpness Counterexamples (`arxiv-2206.12743`)

Genuine-carrier counterexamples over `ZMod 2` ($q = 2$), proved under standard Lean axioms,
demonstrating that the standalone auxiliary statements of Lemmas `\label{l11}`, and
`\label{l13}` in Section 4 of Arghya Datta's
*On the distribution of polynomials having a given number of irreducible factors over finite fields*
(`arXiv:2206.12743`, `main-6.tex`) require the standing hypothesis
$q > 2$ stated in `\label{l10}` and Remark `\label{Y}`: when $q = 2$, $h(z)$ has a simple pole at
$z = q^2 = 4$, whereas both the Cauchy derivative radius $2.9 q = 5.8$ and the saddle-point cutoff
$e q = 2 e \approx 5.436$ exceed $4$.

## Main declarations

* `not_exists_norm_iteratedDeriv_rootFreeEulerH_le_zmod_two`:
  $\|h^{(m)}(0) / m!\| \le C (2.9 q)^{-m}$ fails over `ZMod 2`.
* `not_exists_abs_polyQ_le_zmod_two`, `not_exists_abs_deriv_polyQ_le_zmod_two`: the uniform
  monomial bounds $Q_j(X) \ll X^{j - 1} / (j - 1)!$ and $Q_j'(X) \ll X^{j - 2} / (j - 2)!$ across
  $1 \le j \le e q X$ fail over `ZMod 2`.
* `not_exists_rootFreeMonicOmegaCount_sub_polyQ_le_zmod_two`: the uniform saddle-point estimate for
  `rootFreeMonicOmegaCount` across $j \le e q \log n$ fails over `ZMod 2`.
* `not_exists_rootFreeMonicOmegaCount_shift_sub_le_zmod_two`: the shifted `polyQ` estimate for
  `rootFreeMonicOmegaCount (ZMod 2) (n + j - k) j` across $j \le e q \log(n - k)$ fails over
  `ZMod 2`.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`): `\label{l12}` (lines 507–512 &
  758–777), `\label{l11}` (lines 503–506 & 730–756), `\label{l13}` (lines 496–501 & 780–832), and
  Remark `\label{Y}` (lines 574–576).

## Formalization Notes

* **`\label{l11}`, and `\label{l13}` (`arXiv:2206.12743`)**: The standalone
  restatable statements omit the condition $q > 2$ from `\label{l10}` and Remark `\label{Y}` (used
  explicitly in `\label{X}` line 739 and `\label{lk}` line 761). The five theorems in this module
  establish that each statement is false at $q = 2$ (`F = ZMod 2`), as documented in
  `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_12743

open Polynomial

/-! ### 1. Failure of the Radius-$2.9 q$ Derivative Bound for $h(z)$ at $q = 2$ -/

private lemma abs_re_div_factorial_le (z : ℂ) (m : ℕ) :
    |z.re / (m.factorial : ℝ)| ≤ ‖z / (m.factorial : ℂ)‖ := by
  rw [abs_div, show |(m.factorial : ℝ)| = (m.factorial : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
    norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm z) (Nat.cast_nonneg _)

private lemma realRootFreeEulerH_zmod_two_eq_of_lt_four {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r < 4) :
    realRootFreeEulerH (ZMod 2) r = (1 - r / 4)⁻¹ * realDegGeEulerH (ZMod 2) 3 r := by
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  have habs4 : |r| < (Nat.card (ZMod 2) : ℝ) ^ 2 := by rw [abs_of_nonneg hr0, hcard]; linarith
  have habs8 : |r| < (Nat.card (ZMod 2) : ℝ) ^ 3 := by rw [abs_of_nonneg hr0, hcard]; linarith
  have hnorm4 : ‖(r : ℂ)‖ < 4 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
  apply Complex.ofReal_injective
  rw [ofReal_rootFreeEulerH habs4, rootFreeEulerH_zmod_two_eq hnorm4, Complex.ofReal_mul,
    ofReal_degGeEulerH (by decide : 1 ≤ 3) habs8]
  push_cast; rfl

/-- Over `ZMod 2`, the Maclaurin coefficients of `rootFreeEulerH (ZMod 2)` are not bounded by
`C * (1 / (2.9 * q)) ^ m`, because `2.9 * 2 = 5.8 > 4` whereas `rootFreeEulerH (ZMod 2)` has a
simple pole at `z = 4`. -/
theorem not_exists_norm_iteratedDeriv_rootFreeEulerH_le_zmod_two :
    ¬ ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ‖iteratedDeriv m (rootFreeEulerH (ZMod 2)) 0 / (m.factorial : ℂ)‖ ≤
        C * (1 / ((2.9 : ℝ) * (Nat.card (ZMod 2) : ℝ))) ^ m := by
  rintro ⟨C, _, hC⟩
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  set K : ℝ := max C 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let a : ℕ → ℝ := fun m ↦ (iteratedDeriv m (rootFreeEulerH (ZMod 2)) 0).re / (m.factorial : ℝ)
  have ha_le : ∀ m : ℕ, |a m| ≤ K * (1 / (5.8 : ℝ)) ^ m := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [a, rootFreeEulerH_zero, K]
    · have h1 := hC m hm
      rw [hcard, show (2.9 : ℝ) * 2 = 5.8 by norm_num] at h1
      have hre := abs_re_div_factorial_le (iteratedDeriv m (rootFreeEulerH (ZMod 2)) 0) m
      exact hre.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)))
  set θ : ℝ := 4 / 5.8
  set U : ℝ := K * (1 - θ)⁻¹
  have hU_pos : 0 < U := mul_pos hK_pos (inv_pos.mpr (by norm_num [θ]))
  have hH_le : ∀ r : ℝ, 0 ≤ r → r < 4 → realRootFreeEulerH (ZMod 2) r ≤ U := fun r hr0 hr4 ↦ by
    have habs : |r| < (Nat.card (ZMod 2) : ℝ) ^ 2 := by rw [abs_of_nonneg hr0, hcard]; linarith
    have hts := hasSum_re_taylorSeries_rootFreeEulerH (F := ZMod 2) habs
    have hmaj : Summable (fun m : ℕ ↦ K * θ ^ m) :=
      (summable_geometric_of_lt_one (by norm_num [θ]) (by norm_num [θ])).mul_left K
    have hterm : ∀ m : ℕ, a m * r ^ m ≤ K * θ ^ m := fun m ↦
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hr0 m)).trans
        ((mul_le_mul (ha_le m) (pow_le_pow_left₀ hr0 hr4.le m) (pow_nonneg hr0 m)
          (by positivity)).trans_eq (by rw [mul_assoc, ← mul_pow]; congr 2; norm_num [θ]))
    rw [← hts.tsum_eq]
    exact (hts.summable.tsum_le_tsum hterm hmaj).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num [θ]) (by norm_num [θ])])
  have h4_lt8 : |(4 : ℝ)| < (Nat.card (ZMod 2) : ℝ) ^ 3 := by rw [hcard]; norm_num
  set L : ℝ := realDegGeEulerH (ZMod 2) 3 4
  have hL_pos : 0 < L := realDegGeEulerH_pos (by decide : 1 ≤ 3) (by norm_num) h4_lt8
  have hball4 : ((4 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ((Nat.card (ZMod 2) : ℝ) ^ 3) := by
    rw [Metric.mem_ball, dist_zero_right, hcard]; norm_num
  have hcont_r : ContinuousAt (fun r : ℝ ↦ (degGeEulerH (ZMod 2) 3 (r : ℂ)).re) 4 :=
    Complex.continuous_re.continuousAt.comp
      (((differentiableOn_degGeEulerH (ZMod 2) (by decide : 1 ≤ 3)).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hball4)).comp (Complex.continuous_ofReal.continuousAt))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_r (L / 2) (half_pos hL_pos)
  set M₀ : ℝ := U + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  set η : ℝ := min (min (δ / 2) 2) (L / M₀)
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hδ_pos) two_pos) (div_pos hL_pos hM₀_pos)
  set r : ℝ := 4 - η
  have hr0 : 0 ≤ r := by
    have : η ≤ 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [r]; linarith
  have hr4 : r < 4 := by dsimp [r]; linarith
  have hr8 : |r| < (Nat.card (ZMod 2) : ℝ) ^ 3 := by rw [abs_of_nonneg hr0, hcard]; linarith
  have hclose := hδ (x := r) (by
    rw [Real.dist_eq, show r - 4 = -η by dsimp [r]; ring, abs_neg, abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos)))
  have hval4 : (degGeEulerH (ZMod 2) 3 ((4 : ℝ) : ℂ)).re = L := by
    simpa [L] using congrArg Complex.re
      (ofReal_degGeEulerH (F := ZMod 2) (by decide : 1 ≤ 3) h4_lt8).symm
  have hval_r : (degGeEulerH (ZMod 2) 3 (r : ℂ)).re = realDegGeEulerH (ZMod 2) 3 r := by
    simpa using congrArg Complex.re (ofReal_degGeEulerH (F := ZMod 2) (by decide : 1 ≤ 3) hr8).symm
  rw [Real.dist_eq, hval4, hval_r] at hclose
  have hH3_gt : L / 2 < realDegGeEulerH (ZMod 2) 3 r := by linarith [(abs_lt.mp hclose).1]
  have hinv_ge : 4 * M₀ / L ≤ (1 - r / 4)⁻¹ := by
    rw [show 1 - r / 4 = η / 4 by dsimp [r]; ring, inv_div, div_le_div_iff₀ hL_pos hη_pos]
    linarith [(le_div_iff₀ hM₀_pos).mp (min_le_right _ _ : η ≤ L / M₀)]
  have hlo : 2 * M₀ < realRootFreeEulerH (ZMod 2) r := by
    rw [realRootFreeEulerH_zmod_two_eq_of_lt_four hr0 hr4]
    exact (by field_simp [hL_pos.ne']; ring : 2 * M₀ = (4 * M₀ / L) * (L / 2)).trans_lt
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hinv_ge hH3_gt (by positivity)
        (by rw [show 1 - r / 4 = η / 4 by dsimp [r]; ring]; positivity))
  linarith [hH_le r hr0 hr4]

/-! ### 2. Failure of `polyQ` and `deriv polyQ` Monomial Bounds at $q = 2$ -/

private lemma pow_pred_div_factorial_le {Y : ℝ} (hY : 0 < Y) {r : ℕ} (hr : 1 ≤ r)
    {B : ℝ} (hrY : (r : ℝ) ≤ B * Y) :
    Y ^ (r - 1) / ((r - 1).factorial : ℝ) ≤ B * (Y ^ r / (r.factorial : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1_ne : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r - 1).factorial_ne_zero
  have hid : Y ^ (r - 1) / ((r - 1).factorial : ℝ) =
      ((r : ℝ) / Y) * (Y ^ r / (r.factorial : ℝ)) := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ', Nat.factorial_succ]
    push_cast; rw [Nat.cast_sub hr]; field_simp [hY.ne', hr_pos.ne', hr1_ne]
  rw [hid]; exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hY).mpr hrY) (by positivity)

private lemma rootFreeMonicOmegaCount_zmod_two_sub_eq {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) :
    (rootFreeMonicOmegaCount (ZMod 2) n j : ℝ) -
        (rootFreeMonicOmegaCount (ZMod 2) (n - 2) (j - 1) : ℝ) =
      (degGeMonicOmegaCount (ZMod 2) 3 n j : ℝ) := by
  have hnat : rootFreeMonicOmegaCount (ZMod 2) n j =
      rootFreeMonicOmegaCount (ZMod 2) (n - 2) (j - 1) + degGeMonicOmegaCount (ZMod 2) 3 n j := by
    rw [rootFreeMonicOmegaCount_zmod_two_eq_sum_degGe_three n j,
      rootFreeMonicOmegaCount_zmod_two_eq_sum_degGe_three (n - 2) (j - 1),
      Finset.sum_range_succ, Nat.sub_self]
    simp only [mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, show j - 1 + 1 = j by omega]
    congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ j - 1 := by have := Finset.mem_range.mp hr; omega
    have hcond : (2 * (j - r) ≤ n) ↔ (2 * (j - 1 - r) ≤ n - 2) := by omega
    by_cases hle : 2 * (j - 1 - r) ≤ n - 2
    · simp only [hle, hcond.mpr hle, ↓reduceIte,
        show n - 2 * (j - r) = n - 2 - 2 * (j - 1 - r) by omega]
    · simp only [hle, mt hcond.mp hle, ↓reduceIte]
  rw [hnat, Nat.cast_add]; ring

private lemma log_shift_pow_le {m j l : ℕ} (hm : 3 ≤ m) (hlj : l ≤ j)
    (hj : (j : ℝ) ≤ 6 * Real.log (m : ℝ)) {y : ℝ} (hy1 : 1 ≤ y) (hy : y ≤ (m : ℝ) + 1 + (j : ℝ)) :
    Real.log y ^ l ≤ Real.exp 42 * Real.log (m : ℝ) ^ l := by
  have hm3_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  set t : ℝ := (1 + (j : ℝ)) / (m : ℝ)
  have h1t_pos : 0 < 1 + t := by dsimp [t]; positivity
  have ht_le : t ≤ (7 * Real.log (m : ℝ)) / (m : ℝ) := by
    have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hlogy_le : Real.log y ≤ Real.log (m : ℝ) * (1 + 7 / (m : ℝ)) := by
    have hy_prod : y ≤ (m : ℝ) * (1 + t) := by
      have hid : (m : ℝ) * (1 + t) = (m : ℝ) + 1 + (j : ℝ) := by
        dsimp [t]; field_simp [hm_pos.ne']; ring
      linarith
    have hlog1t : Real.log (1 + t) ≤ t := by
      have h := Real.log_le_sub_one_of_pos h1t_pos; linarith
    calc Real.log y
        ≤ Real.log ((m : ℝ) * (1 + t)) := Real.log_le_log hy_pos hy_prod
      _ = Real.log (m : ℝ) + Real.log (1 + t) := Real.log_mul hm_pos.ne' h1t_pos.ne'
      _ ≤ Real.log (m : ℝ) + (7 * Real.log (m : ℝ)) / (m : ℝ) := add_le_add_right
          (hlog1t.trans ht_le) _
      _ = Real.log (m : ℝ) * (1 + 7 / (m : ℝ)) := by ring
  set s : ℝ := 7 / (m : ℝ)
  have hs_nn : 0 ≤ s := by dsimp [s]; positivity
  have hpow17 : (1 + 7 / (m : ℝ)) ^ l ≤ Real.exp 42 := by
    have h1s : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    calc (1 + s) ^ l
        ≤ (Real.exp s) ^ l := pow_le_pow_left₀ (by positivity) h1s l
      _ = Real.exp ((l : ℝ) * s) := (Real.exp_nat_mul s l).symm
      _ ≤ Real.exp 42 := Real.exp_le_exp.mpr <| by
          have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos hm_pos]
          have hl_le : (l : ℝ) ≤ 6 * (m : ℝ) :=
            ((Nat.cast_le.mpr hlj).trans hj).trans (by linarith)
          dsimp [s]
          rw [show (l : ℝ) * (7 / (m : ℝ)) = (7 * (l : ℝ)) / (m : ℝ) by ring, div_le_iff₀ hm_pos]
          linarith
  exact (pow_le_pow_left₀ (Real.log_nonneg hy1) hlogy_le l).trans
    ((by rw [mul_pow, mul_comm] : _ = (1 + 7 / (m : ℝ)) ^ l * Real.log (m : ℝ) ^ l).trans_le
      (mul_le_mul_of_nonneg_right hpow17 (by positivity)))

private lemma log_pow_div_factorial_floor_le {m : ℕ} (hm : 3 ≤ m) :
    Real.log (m : ℝ) ^ ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊ /
        ((⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊).factorial : ℝ) ≤
      Real.exp 1 * (1 / 2 : ℝ) ^ ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊ := by
  have hm3_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set j : ℕ := ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊
  have hj1 : 1 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hfac_lo : ((j : ℝ) / Real.exp 1) ^ j ≤ (j.factorial : ℝ) := by
    have h' := (div_le_iff₀ (Nat.cast_pos.mpr j.factorial_pos)).mp
      (Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j)
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc (j : ℝ) ^ j ≤ Real.exp (j : ℝ) * (j.factorial : ℝ) := h'
      _ = (j.factorial : ℝ) * (Real.exp 1) ^ j := by rw [← Real.exp_nat_mul, mul_one, mul_comm]
  have hratio : Real.exp 1 * Real.log (m : ℝ) / (j : ℝ) ≤ (1 / 2 : ℝ) * (1 + 1 / (j : ℝ)) := by
    rw [show (1 / 2 : ℝ) * (1 + 1 / (j : ℝ)) = ((j : ℝ) + 1) / (2 * (j : ℝ)) by
      field_simp [hj_pos.ne'], show Real.exp 1 * Real.log (m : ℝ) / (j : ℝ) =
      2 * Real.exp 1 * Real.log (m : ℝ) / (2 * (j : ℝ)) by field_simp [hj_pos.ne']]
    exact div_le_div_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
  set inv_j : ℝ := 1 / (j : ℝ)
  have h1j : (1 + 1 / (j : ℝ)) ^ j ≤ Real.exp 1 := by
    have h1 : 1 + inv_j ≤ Real.exp inv_j := by linarith [Real.add_one_le_exp inv_j]
    exact (pow_le_pow_left₀ (by dsimp [inv_j]; positivity) h1 j).trans_eq
      ((Real.exp_nat_mul inv_j j).symm.trans (by dsimp [inv_j]; rw [mul_one_div_cancel hj_pos.ne']))
  calc Real.log (m : ℝ) ^ j / (j.factorial : ℝ)
      ≤ Real.log (m : ℝ) ^ j / ((j : ℝ) / Real.exp 1) ^ j :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_lo
    _ = (Real.exp 1 * Real.log (m : ℝ) / (j : ℝ)) ^ j := by
        rw [← div_pow]; congr 1; field_simp [hj_pos.ne']
    _ ≤ ((1 / 2 : ℝ) * (1 + 1 / (j : ℝ))) ^ j := pow_le_pow_left₀ (by positivity) hratio j
    _ = (1 + 1 / (j : ℝ)) ^ j * (1 / 2 : ℝ) ^ j := by rw [mul_pow, mul_comm]
    _ ≤ Real.exp 1 * (1 / 2 : ℝ) ^ j := mul_le_mul_of_nonneg_right h1j (by positivity)

private lemma exists_gt_contradiction_floor {N₀ : ℕ} {c₁ K : ℝ} (hc₁ : 0 < c₁) (hK : 0 ≤ K) :
    ∃ m : ℕ, max N₀ 4 ≤ m ∧
      5 * Real.log ((m + 2 : ℕ) : ℝ) ≤ (⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊ - 1 : ℕ) ∧
      K * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊ / (m : ℝ) ^ 2 <
        c₁ * (1 / 4 : ℝ) ^ (⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊ - 1) *
          ((m : ℝ) ^ 2 / Real.sqrt (Real.log (m : ℝ))) := by
  set U₀ : ℝ := max 20 (750 * K / (4 * c₁) + 1)
  set m : ℕ := max (max N₀ 4) (⌈Real.exp U₀⌉₊ + 1)
  refine ⟨m, le_max_left _ _, ?_, ?_⟩
  · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_max_right N₀ 4).trans (le_max_left _ _ : max N₀ 4 ≤ m)
    have hu_gt : U₀ < Real.log (m : ℝ) := by
      rw [← Real.log_exp U₀]; refine Real.log_lt_log (Real.exp_pos _) ?_
      have h1 : ⌈Real.exp U₀⌉₊ + 1 ≤ m := le_max_right _ _
      exact (Nat.le_ceil _).trans_lt ((by push_cast; linarith :
        (⌈Real.exp U₀⌉₊ : ℝ) < ((⌈Real.exp U₀⌉₊ + 1 : ℕ) : ℝ)).trans_le (by exact_mod_cast h1))
    have hu20 : 20 < Real.log (m : ℝ) := (le_max_left _ _).trans_lt hu_gt
    set j : ℕ := ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊
    have hj1 : 1 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
    have hj_gt : 2 * Real.exp 1 * Real.log (m : ℝ) - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
    have hlog_m2 : Real.log ((m + 2 : ℕ) : ℝ) ≤ Real.log (m : ℝ) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) two_ne_zero]
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    rw [Nat.cast_sub hj1, Nat.cast_one]
    nlinarith [Real.exp_one_gt_d9, Real.log_two_lt_d9]
  · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_max_right N₀ 4).trans (le_max_left _ _ : max N₀ 4 ≤ m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    set u : ℝ := Real.log (m : ℝ)
    have hu_gt : U₀ < u := by
      dsimp [u]; rw [← Real.log_exp U₀]; refine Real.log_lt_log (Real.exp_pos _) ?_
      have h1 : ⌈Real.exp U₀⌉₊ + 1 ≤ m := le_max_right _ _
      exact (Nat.le_ceil _).trans_lt ((by push_cast; linarith :
        (⌈Real.exp U₀⌉₊ : ℝ) < ((⌈Real.exp U₀⌉₊ + 1 : ℕ) : ℝ)).trans_le (by exact_mod_cast h1))
    have hu20 : 20 < u := (le_max_left _ _).trans_lt hu_gt
    have hu_pos : 0 < u := by linarith
    set j : ℕ := ⌊2 * Real.exp 1 * u⌋₊
    have hj1 : 1 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
    have hj_le : (j : ℝ) ≤ 2 * Real.exp 1 * u := Nat.floor_le (by positivity)
    have h2j : (2 : ℝ) ^ j ≤ Real.exp (19 / 5 * u) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
      exact Real.exp_le_exp.mpr
        (by nlinarith [Real.exp_one_lt_d9, Real.log_two_lt_d9, Real.exp_pos 1,
          Real.log_pos one_lt_two])
    have hexp_u5 : u ^ 3 / 750 ≤ Real.exp (u / 5) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u / 5) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith [pow_nonneg hu_pos.le 2]
    have hsqrt_le_u : Real.sqrt u ≤ u := by
      nlinarith [Real.mul_self_sqrt hu_pos.le, Real.sqrt_nonneg u]
    have hm4_exp : (m : ℝ) ^ 4 = Real.exp (19 / 5 * u) * Real.exp (u / 5) := by
      rw [← Real.exp_add, show (19 / 5 : ℝ) * u + u / 5 = u * 4 by ring, ← Real.rpow_def_of_pos
        hm_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hcore : K * u ^ 2 * (2 : ℝ) ^ j < 4 * c₁ * (m : ℝ) ^ 4 := by
      have hK_lt : K * u ^ 2 < 4 * c₁ * (u ^ 3 / 750) := by
        have h1 : 750 * K / (4 * c₁) < u := by
          have : 750 * K / (4 * c₁) + 1 < u := (le_max_right _ _).trans_lt hu_gt
          linarith
        have h2 : 750 * K < 4 * c₁ * u := by
          linarith [(div_lt_iff₀ (by positivity : 0 < 4 * c₁)).mp h1]
        have h2u := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hu_pos)
        linarith
      calc K * u ^ 2 * (2 : ℝ) ^ j
          ≤ K * u ^ 2 * Real.exp (19 / 5 * u) := mul_le_mul_of_nonneg_left h2j (by positivity)
        _ < 4 * c₁ * (u ^ 3 / 750) * Real.exp (19 / 5 * u) :=
            mul_lt_mul_of_pos_right hK_lt (Real.exp_pos _)
        _ ≤ 4 * c₁ * Real.exp (u / 5) * Real.exp (19 / 5 * u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_u5 (by positivity))
              (by positivity)
        _ = 4 * c₁ * (m : ℝ) ^ 4 := by rw [hm4_exp]; ring
    have hpow_id : (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ j * (1 / 4 : ℝ) ^ j := by rw [← mul_pow]; norm_num
    have hq_j1 : (1 / 4 : ℝ) ^ (j - 1) = 4 * (1 / 4 : ℝ) ^ j := by
      conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      ring
    have hstep1 : K * u * (2 : ℝ) ^ j < 4 * c₁ * ((m : ℝ) ^ 4 / Real.sqrt u) := by
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      rw [← mul_div_assoc, lt_div_iff₀ hsqrt_pos]
      calc K * u * (2 : ℝ) ^ j * Real.sqrt u
          ≤ K * u * (2 : ℝ) ^ j * u := mul_le_mul_of_nonneg_left hsqrt_le_u (by positivity)
        _ = K * u ^ 2 * (2 : ℝ) ^ j := by ring
        _ < 4 * c₁ * (m : ℝ) ^ 4 := hcore
    rw [hpow_id, hq_j1, div_lt_iff₀ (sq_pos_of_pos hm_pos)]
    calc K * u * ((2 : ℝ) ^ j * (1 / 4 : ℝ) ^ j)
        = (1 / 4 : ℝ) ^ j * (K * u * (2 : ℝ) ^ j) := by ring
      _ < (1 / 4 : ℝ) ^ j * (4 * c₁ * ((m : ℝ) ^ 4 / Real.sqrt u)) :=
          mul_lt_mul_of_pos_left hstep1 (by positivity)
      _ = c₁ * (4 * (1 / 4 : ℝ) ^ j) * ((m : ℝ) ^ 2 / Real.sqrt u) * (m : ℝ) ^ 2 := by ring

private lemma not_polyQ_pred_floor_bound_zmod_two {C : ℝ} (hC_pos : 0 < C)
    (hbound : ∀ X : ℝ, 1 ≤ X →
      let j := ⌊2 * Real.exp 1 * X⌋₊
      |polyQ (ZMod 2) (j - 1) X| ≤ C * (X ^ (j - 2) / ((j - 2).factorial : ℝ))) : False := by
  obtain ⟨Y₀, _, c₀, hc₀_pos, hlo3⟩ := exists_three_polyQ_sub_four_degGeThreePolyQ_ge
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_abs_degGeThreePolyQ_le
  set K : ℝ := 36 * (3 * C + 4 * C₃) * Real.exp 1
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨m, hm_ge, hk5, hcontra⟩ :=
    exists_gt_contradiction_floor (N₀ := ⌈Real.exp Y₀⌉₊ + 1) hc₀_pos hK_nn
  have hm4 : 4 ≤ m := (le_max_right _ _).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set Y : ℝ := Real.log (m : ℝ)
  have hY_gt1 : 1 < Y := by
    dsimp [Y]; rw [← Real.log_exp 1]
    have hm4_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hY_ge : Y₀ ≤ Y := by
    dsimp [Y]; rw [← Real.log_exp Y₀]; refine Real.log_le_log (Real.exp_pos _) ?_
    have h1 : ⌈Real.exp Y₀⌉₊ + 1 ≤ m := (le_max_left _ 4).trans hm_ge
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans h1)
  set j : ℕ := ⌊2 * Real.exp 1 * Y⌋₊
  have hj2 : 2 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
  have hj_le : (j : ℝ) ≤ 2 * Real.exp 1 * Y := Nat.floor_le (by positivity)
  have hj_le_6 : (j : ℝ) ≤ 6 * Y := hj_le.trans (by nlinarith [Real.exp_one_lt_d9])
  have hk5_Y : 5 * Y ≤ ((j - 1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos
      (by exact_mod_cast (by omega : m ≤ m + 2))) (by norm_num)).trans hk5
  have hk_le : ((j - 1 : ℕ) : ℝ) ≤ 2 * Real.exp 1 * Y :=
    (Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_le
  have h3Q := hlo3 Y hY_ge (j - 1) hk5_Y hk_le
  have hbQ : |polyQ (ZMod 2) (j - 1) Y| ≤ C * (Y ^ (j - 2) / ((j - 2).factorial : ℝ)) :=
    hbound Y hY_gt1.le
  have hbQ3 : |degGeThreePolyQ (j - 1) Y| ≤ C₃ * (Y ^ (j - 2) / ((j - 2).factorial : ℝ)) := by
    have h := hC₃ Y (zero_lt_one.trans hY_gt1).le (j - 1) (by omega) hk_le
    rwa [show j - 1 - 1 = j - 2 by omega] at h
  have hYj2 : Y ^ (j - 2) / ((j - 2).factorial : ℝ) ≤ 36 * Real.exp 1 * (1 / 2 : ℝ) ^ j := by
    have h1 := pow_pred_div_factorial_le (zero_lt_one.trans hY_gt1) (by omega : 1 ≤ j - 1)
      ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_le_6)
    have h2 := pow_pred_div_factorial_le (zero_lt_one.trans hY_gt1) (by omega : 1 ≤ j) hj_le_6
    have hfac := log_pow_div_factorial_floor_le (m := m) (by omega)
    change Y ^ j / (j.factorial : ℝ) ≤ Real.exp 1 * (1 / 2 : ℝ) ^ j at hfac
    rw [show j - 1 - 1 = j - 2 by omega] at h1
    calc Y ^ (j - 2) / ((j - 2).factorial : ℝ)
        ≤ 6 * (Y ^ (j - 1) / ((j - 1).factorial : ℝ)) := h1
      _ ≤ 6 * (6 * (Y ^ j / (j.factorial : ℝ))) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 6 * (6 * (Real.exp 1 * (1 / 2 : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by norm_num)) (by norm_num)
      _ = 36 * Real.exp 1 * (1 / 2 : ℝ) ^ j := by ring
  have hup_3Q : 3 * polyQ (ZMod 2) (j - 1) Y - 4 * degGeThreePolyQ (j - 1) Y ≤
      K * Y * (1 / 2 : ℝ) ^ j := by
    have h1 := le_abs_self (polyQ (ZMod 2) (j - 1) Y)
    have h2 := neg_le_abs (degGeThreePolyQ (j - 1) Y)
    have hsum : 3 * polyQ (ZMod 2) (j - 1) Y - 4 * degGeThreePolyQ (j - 1) Y ≤
        (3 * C + 4 * C₃) * (Y ^ (j - 2) / ((j - 2).factorial : ℝ)) := by linarith
    calc 3 * polyQ (ZMod 2) (j - 1) Y - 4 * degGeThreePolyQ (j - 1) Y
        ≤ (3 * C + 4 * C₃) * (36 * Real.exp 1 * (1 / 2 : ℝ) ^ j) :=
          hsum.trans (mul_le_mul_of_nonneg_left hYj2 (by positivity))
      _ = K * 1 * (1 / 2 : ℝ) ^ j := by dsimp [K]; ring
      _ ≤ K * Y * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_gt1.le hK_nn) (by positivity)
  have hexp4Y : Real.exp (4 * Y) = (m : ℝ) ^ 4 := by
    dsimp [Y]; rw [mul_comm, ← Real.rpow_def_of_pos hm_pos,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hexp4Y] at h3Q
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hcontra' := (div_lt_iff₀ hm2_pos).mp hcontra
  have hlo' : c₀ * (1 / 4 : ℝ) ^ (j - 1) * ((m : ℝ) ^ 2 / Real.sqrt Y) * (m : ℝ) ^ 2 =
      c₀ * (1 / 4 : ℝ) ^ (j - 1) * ((m : ℝ) ^ 4 / Real.sqrt Y) := by ring
  linarith

/-- Over `ZMod 2`, `|polyQ (ZMod 2) j X|` is not uniformly bounded by
`C * (X ^ (j - 1) / (j - 1)!)` across `1 ≤ j ≤ e * q * X`. -/
theorem not_exists_abs_polyQ_le_zmod_two :
    ¬ ∃ C > 0, ∀ X : ℝ, 0 ≤ X →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ Real.exp 1 * (Nat.card (ZMod 2) : ℝ) * X →
        |polyQ (ZMod 2) j X| ≤ C * (X ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
  rintro ⟨C, hC_pos, hC⟩
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  refine not_polyQ_pred_floor_bound_zmod_two hC_pos fun X hX1 ↦ ?_
  intro j
  have hj2 : 2 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
  have hk_le : ((j - 1 : ℕ) : ℝ) ≤ Real.exp 1 * (Nat.card (ZMod 2) : ℝ) * X := by
    rw [hcard, mul_comm (Real.exp 1) 2]
    exact (Nat.cast_le.mpr (Nat.sub_le j 1)).trans (Nat.floor_le (by positivity))
  have h := hC X (zero_le_one.trans hX1) (j - 1) (by omega) hk_le
  rwa [show j - 1 - 1 = j - 2 by omega] at h

/-- Over `ZMod 2`, `|deriv (polyQ (ZMod 2) j) X|` is not uniformly bounded by
`C * (X ^ (j - 2) / (j - 2)!)` across `2 ≤ j ≤ e * q * X`. -/
theorem not_exists_abs_deriv_polyQ_le_zmod_two :
    ¬ ∃ C > 0, ∀ X : ℝ, 0 ≤ X →
      ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ Real.exp 1 * (Nat.card (ZMod 2) : ℝ) * X →
        |deriv (polyQ (ZMod 2) j) X| ≤ C * (X ^ (j - 2) / ((j - 2).factorial : ℝ)) := by
  rintro ⟨C, hC_pos, hC⟩
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  refine not_polyQ_pred_floor_bound_zmod_two hC_pos fun X hX1 ↦ ?_
  intro j
  have hj2 : 2 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
  have hj_le : (j : ℝ) ≤ Real.exp 1 * (Nat.card (ZMod 2) : ℝ) * X := by
    rw [hcard, mul_comm (Real.exp 1) 2]; exact Nat.floor_le (by positivity)
  have hd : deriv (polyQ (ZMod 2) j) X = polyQ (ZMod 2) (j - 1) X := by
    rw [deriv_polyQ, polyQ_def]; simp only [Nat.sub_sub]
  exact hd ▸ hC X (zero_le_one.trans hX1) j hj2 hj_le

/-! ### 3. Failure of Unshifted and Shifted `polyQ` Count Approximations at $q = 2$ -/

private lemma exists_degGeThreePolyQ_div_shift_le :
    ∃ D₃ > 0, ∀ m : ℕ, 4 ≤ m →
      let j := ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊
      |degGeThreePolyQ j (Real.log ((m + 1 + j : ℕ) : ℝ)) / ((m + 1 + j : ℕ) : ℝ) -
          degGeThreePolyQ j (Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)| ≤
        D₃ * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j / (m : ℝ) ^ 2 := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_abs_degGeThreePolyQ_le
  set D₃ : ℝ := 252 * C₃ * Real.exp 43
  refine ⟨D₃, by dsimp [D₃]; positivity, fun m hm ↦ ?_⟩
  intro j
  have hm3 : 3 ≤ m := by omega
  have hm4_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hj2 : 2 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
  have hj_le_2e : (j : ℝ) ≤ 2 * Real.exp 1 * Real.log (m : ℝ) := Nat.floor_le (by positivity)
  have hj_le_6 : (j : ℝ) ≤ 6 * Real.log (m : ℝ) :=
    hj_le_2e.trans (by nlinarith [Real.exp_one_lt_d9])
  let f : ℝ → ℝ := fun t ↦ degGeThreePolyQ j (Real.log t) / t
  let f' : ℝ → ℝ := fun t ↦
    (degGeThreePolyQ (j - 1) (Real.log t) - degGeThreePolyQ j (Real.log t)) / t ^ 2
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := fun x hx ↦
    (((hasDerivAt_degGeThreePolyQ_of_two_le hj2 (Real.log x)).comp x
      (Real.hasDerivAt_log hx.ne')).div
      (hasDerivAt_id' x) hx.ne').congr_deriv (by dsimp [f']; field_simp [hx.ne'])
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlt_mj : ((m + 1 : ℕ) : ℝ) < ((m + 1 + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 1 < m + 1 + j)
  obtain ⟨y, hy_mem, hy_slope⟩ := exists_hasDerivAt_eq_slope f f' hlt_mj
    (fun x hx ↦ (hf_deriv x (hm1_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf_deriv x (hm1_pos.trans hx.1))
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hdiff : f ((m + 1 + j : ℕ) : ℝ) - f ((m + 1 : ℕ) : ℝ) = (j : ℝ) * f' y := by
    rw [show ((m + 1 + j : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = (j : ℝ) by push_cast; ring] at hy_slope
    exact ((eq_div_iff hj_pos.ne').mp hy_slope).symm.trans (mul_comm _ _)
  have hy_gt_m : (m : ℝ) < y :=
    (by exact_mod_cast (Nat.lt_succ_self m) : (m : ℝ) < ((m + 1 : ℕ) : ℝ)).trans hy_mem.1
  set Y : ℝ := Real.log y
  have hlogm_lt_Y : Real.log (m : ℝ) < Y := Real.log_lt_log hm_pos hy_gt_m
  have hY_pos : 0 < Y := (by positivity : (0 : ℝ) < 1).trans (hlogm_gt1.trans hlogm_lt_Y)
  have hj_le_2eY : (j : ℝ) ≤ 2 * Real.exp 1 * Y :=
    hj_le_2e.trans (mul_le_mul_of_nonneg_left hlogm_lt_Y.le (by positivity))
  have hj_le_6Y : (j : ℝ) ≤ 6 * Y := hj_le_6.trans (by linarith)
  have hYj1 := pow_pred_div_factorial_le hY_pos (by omega : 1 ≤ j) hj_le_6Y
  have hYj2 : Y ^ (j - 2) / ((j - 2).factorial : ℝ) ≤ 36 * (Y ^ j / (j.factorial : ℝ)) := by
    have h := pow_pred_div_factorial_le hY_pos (by omega : 1 ≤ j - 1)
      ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_le_6Y)
    rw [show j - 1 - 1 = j - 2 by omega] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hYj1 (by norm_num)).trans_eq (by ring))
  have hb_sum : |degGeThreePolyQ (j - 1) Y - degGeThreePolyQ j Y| ≤
      42 * C₃ * (Y ^ j / (j.factorial : ℝ)) := by
    have h1 := (hC₃ Y hY_pos.le j (by omega) hj_le_2eY).trans
      (mul_le_mul_of_nonneg_left hYj1 hC₃_pos.le)
    have h2 := hC₃ Y hY_pos.le (j - 1) (by omega)
      ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_le_2eY)
    rw [show j - 1 - 1 = j - 2 by omega] at h2
    have h2' := h2.trans (mul_le_mul_of_nonneg_left hYj2 hC₃_pos.le)
    exact (abs_sub _ _).trans (by linarith)
  have hYj : Y ^ j / (j.factorial : ℝ) ≤ Real.exp 43 * (1 / 2 : ℝ) ^ j := by
    have h1 := log_shift_pow_le hm3 le_rfl hj_le_6 (by linarith)
      (hy_mem.2.le.trans_eq (by push_cast; ring))
    have hfac := log_pow_div_factorial_floor_le hm3
    change Real.log (m : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp 1 * (1 / 2 : ℝ) ^ j at hfac
    exact ((div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq
      (mul_div_assoc _ _ _)).trans ((mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add]; norm_num))
  change |f ((m + 1 + j : ℕ) : ℝ) - f ((m + 1 : ℕ) : ℝ)| ≤ _
  rw [hdiff, abs_mul, abs_of_pos hj_pos]; dsimp only [f']
  rw [abs_div, abs_of_pos (sq_pos_of_pos (hm_pos.trans hy_gt_m))]
  have hnum : (j : ℝ) * |degGeThreePolyQ (j - 1) Y - degGeThreePolyQ j Y| ≤
      D₃ * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j := by
    calc (j : ℝ) * |degGeThreePolyQ (j - 1) Y - degGeThreePolyQ j Y|
        ≤ (6 * Real.log (m : ℝ)) * (42 * C₃ * (Real.exp 43 * (1 / 2 : ℝ) ^ j)) :=
          mul_le_mul hj_le_6 (hb_sum.trans (mul_le_mul_of_nonneg_left hYj (by positivity)))
            (abs_nonneg _) (by positivity)
      _ = D₃ * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j := by dsimp [D₃]; ring
  rw [show (j : ℝ) * (|degGeThreePolyQ (j - 1) (Real.log y) -
    degGeThreePolyQ j (Real.log y)| / y ^ 2) =
    (j : ℝ) * |degGeThreePolyQ (j - 1) Y - degGeThreePolyQ j Y| / y ^ 2 by ring]
  exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hm_pos)
    (pow_le_pow_left₀ hm_pos.le hy_gt_m.le 2)

private lemma shift_factorial_err_bound {m s r : ℕ} (hm : 4 ≤ m)
    (hs1 : 1 ≤ s) (hs_le : s ≤ m + 1 + ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊) (hms : m ≤ s)
    (b : Bool) :
    let j := ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊
    ((2 : ℝ) ^ (r + 2) / (s : ℝ)) *
        (Real.log (s : ℝ) ^ (j + if b then 1 else 0) / ((j.factorial : ℝ) * (s : ℝ))) ≤
      4 * Real.exp (if b then 85 else 43) * (2 : ℝ) ^ r *
        (Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j / (m : ℝ) ^ 2) := by
  intro j
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hj2 : 2 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
  have hj_le_6 : (j : ℝ) ≤ 6 * Real.log (m : ℝ) :=
    (Nat.floor_le (by positivity)).trans (by nlinarith [Real.exp_one_lt_d9])
  have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hs_le_r : (s : ℝ) ≤ (m : ℝ) + 1 + (j : ℝ) := by exact_mod_cast hs_le
  have hlog_j := log_shift_pow_le (by omega) le_rfl hj_le_6 hs1_r hs_le_r
  have hfac := log_pow_div_factorial_floor_le (m := m) (by omega)
  change Real.log (m : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp 1 * (1 / 2 : ℝ) ^ j at hfac
  have hbase : Real.log (s : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp 43 * (1 / 2 : ℝ) ^ j :=
    ((div_le_div_of_nonneg_right hlog_j (Nat.cast_nonneg _)).trans_eq
      (mul_div_assoc _ _ _)).trans ((mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add]; norm_num))
  have hnum : Real.log (s : ℝ) ^ (j + if b then 1 else 0) / (j.factorial : ℝ) ≤
      Real.exp (if b then 85 else 43) * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hbase.trans ((le_mul_of_one_le_right (by positivity) hlogm_gt1.le).trans_eq (by ring))
    · have hlog_1 := log_shift_pow_le (by omega) (by omega : 1 ≤ j) hj_le_6 hs1_r hs_le_r
      simp only [ite_true, pow_one] at hlog_1 ⊢
      rw [pow_succ, mul_comm _ (Real.log (s : ℝ)), mul_div_assoc]
      calc Real.log (s : ℝ) * (Real.log (s : ℝ) ^ j / (j.factorial : ℝ))
          ≤ (Real.exp 42 * Real.log (m : ℝ)) * (Real.exp 43 * (1 / 2 : ℝ) ^ j) :=
            mul_le_mul hlog_1 hbase (by positivity) (by positivity)
        _ = (Real.exp 42 * Real.exp 43) * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j := by ring
        _ = Real.exp 85 * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j := by rw [← Real.exp_add]; norm_num
  have hden : (m : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 :=
    pow_le_pow_left₀ hm_pos.le (by exact_mod_cast hms) 2
  rw [show ((2 : ℝ) ^ (r + 2) / (s : ℝ)) *
    (Real.log (s : ℝ) ^ (j + if b then 1 else 0) / ((j.factorial : ℝ) * (s : ℝ))) =
    4 * (2 : ℝ) ^ r *
      ((Real.log (s : ℝ) ^ (j + if b then 1 else 0) / (j.factorial : ℝ)) / (s : ℝ) ^ 2) by
      rw [pow_add]; ring]
  exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hm_pos) hden)
    (by positivity)).trans_eq (by ring)

/-- Over `ZMod 2`, the uniform `polyQ` saddle-point approximation to `rootFreeMonicOmegaCount`
on `j ≤ e * q * log n` does not hold, because `e * 2 > 4` crosses the pole of
`rootFreeEulerH (ZMod 2)` at `z = 4`. -/
theorem not_exists_rootFreeMonicOmegaCount_sub_polyQ_le_zmod_two :
    ¬ ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ j : ℕ, (j : ℝ) ≤ Real.exp 1 * (Nat.card (ZMod 2) : ℝ) * Real.log (n : ℝ) →
        |(rootFreeMonicOmegaCount (ZMod 2) n j : ℝ) -
            (Nat.card (ZMod 2) : ℝ) ^ n / (n : ℝ) *
              polyQ (ZMod 2) j (Real.log (n : ℝ))| ≤
          C * ((Nat.card (ZMod 2) : ℝ) ^ n / (n : ℝ)) *
            (Real.log (n : ℝ) ^ j / ((j.factorial : ℝ) * (n : ℝ))) := by
  rintro ⟨C, hC_pos, hC_ev⟩
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  obtain ⟨N_ev, hC⟩ := Filter.eventually_atTop.mp hC_ev
  obtain ⟨C_sd3, hCsd3_pos, hsd3⟩ := exists_degGeMonicOmegaCount_three_zmod_two_sub_le
  obtain ⟨M₀, _, c₁, hc₁_pos, hmvt⟩ := exists_polyQ_zmod_two_div_sub_ge
  set K : ℝ := 4 * (C + C_sd3) * Real.exp 43 + 6 * C * Real.exp 1
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨m, hm_ge, hk5, hcontra⟩ :=
    exists_gt_contradiction_floor (N₀ := max N_ev M₀) hc₁_pos hK_nn
  have hm_Nev : N_ev ≤ m := ((le_max_left _ M₀).trans (le_max_left _ 4)).trans hm_ge
  have hm_M₀ : M₀ ≤ m := ((le_max_right N_ev _).trans (le_max_left _ 4)).trans hm_ge
  have hm4 : 4 ≤ m := (le_max_right _ _).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set j : ℕ := ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊
  have hj2 : 2 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
  have hj_le : (j : ℝ) ≤ 2 * Real.exp 1 * Real.log (m : ℝ) := Nat.floor_le (by positivity)
  have hj_le_m2 : (j : ℝ) ≤ 2 * Real.exp 1 * Real.log ((m + 2 : ℕ) : ℝ) :=
    hj_le.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ m + 2))) (by positivity))
  have hb_n := hC (m + 2) (by omega) j (by rwa [hcard, mul_comm (Real.exp 1) 2])
  have hb_m := hC m hm_Nev (j - 1) (by
    rw [hcard, mul_comm (Real.exp 1) 2]; exact (Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_le)
  have hb_3 := hsd3 (m + 2) (by omega) j hj_le_m2
  rw [hcard] at hb_n hb_m
  have hrec_count := rootFreeMonicOmegaCount_zmod_two_sub_eq (n := m + 2) (j := j)
    (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hrec_count
  have hrec_Q :=
    polyQ_zmod_two_sub_quarter_eq_degGeThreePolyQ (by omega : 1 ≤ j) (Real.log ((m + 2 : ℕ) : ℝ))
  have h2m2 : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by rw [pow_add]; ring
  have hid :
      (2 : ℝ) ^ m * (polyQ (ZMod 2) (j - 1) (Real.log ((m + 2 : ℕ) : ℝ)) / ((m + 2 : ℕ) : ℝ) -
        polyQ (ZMod 2) (j - 1) (Real.log (m : ℝ)) / (m : ℝ)) =
      -(rootFreeMonicOmegaCount (ZMod 2) (m + 2) j : ℝ) +
        (2 : ℝ) ^ (m + 2) / ((m + 2 : ℕ) : ℝ) * polyQ (ZMod 2) j (Real.log ((m + 2 : ℕ) : ℝ)) +
      ((rootFreeMonicOmegaCount (ZMod 2) m (j - 1) : ℝ) -
        (2 : ℝ) ^ m / (m : ℝ) * polyQ (ZMod 2) (j - 1) (Real.log (m : ℝ))) +
      ((degGeMonicOmegaCount (ZMod 2) 3 (m + 2) j : ℝ) -
        (2 : ℝ) ^ (m + 2) / ((m + 2 : ℕ) : ℝ) *
          degGeThreePolyQ j (Real.log ((m + 2 : ℕ) : ℝ))) := by
    have hrec_c' : (degGeMonicOmegaCount (ZMod 2) 3 (m + 2) j : ℝ) =
        (rootFreeMonicOmegaCount (ZMod 2) (m + 2) j : ℝ) -
          (rootFreeMonicOmegaCount (ZMod 2) m (j - 1) : ℝ) := hrec_count.symm
    rw [hrec_c', h2m2]
    linear_combination -(4 * (2 : ℝ) ^ m / ((m + 2 : ℕ) : ℝ)) * hrec_Q
  have hlo := hmvt m 2 (j - 1) hm_M₀ (by decide) (by decide) (by omega) hk5
    ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_le)
  set U_unit : ℝ := (2 : ℝ) ^ m * (Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j / (m : ℝ) ^ 2)
  have herr_n : ((2 : ℝ) ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) *
      (Real.log ((m + 2 : ℕ) : ℝ) ^ j / ((j.factorial : ℝ) * ((m + 2 : ℕ) : ℝ))) ≤
      4 * Real.exp 43 * U_unit := by
    have h := shift_factorial_err_bound (m := m) (s := m + 2) (r := m) hm4
      (by omega) (by omega) (by omega) false
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    exact h.trans_eq (by dsimp [U_unit]; ring)
  have herr_m : ((2 : ℝ) ^ m / (m : ℝ)) *
      (Real.log (m : ℝ) ^ (j - 1) / (((j - 1).factorial : ℝ) * (m : ℝ))) ≤
      6 * Real.exp 1 * U_unit := by
    have hp := (pow_pred_div_factorial_le (by positivity) (by omega : 1 ≤ j)
      (hj_le.trans (by nlinarith [Real.exp_one_lt_d9]) : (j : ℝ) ≤ 6 * Real.log (m : ℝ))).trans
      (mul_le_mul_of_nonneg_left (log_pow_div_factorial_floor_le (m := m) (by omega)) (by norm_num))
    rw [show ((2 : ℝ) ^ m / (m : ℝ)) *
      (Real.log (m : ℝ) ^ (j - 1) / (((j - 1).factorial : ℝ) * (m : ℝ))) =
      (2 : ℝ) ^ m * ((Real.log (m : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) / (m : ℝ) ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hp.trans (le_mul_of_one_le_left (by positivity) hlogm_gt1.le)) (sq_nonneg _))
      (by positivity)).trans_eq (by dsimp [U_unit]; ring)
  have hup : (2 : ℝ) ^ m *
      (polyQ (ZMod 2) (j - 1) (Real.log ((m + 2 : ℕ) : ℝ)) / ((m + 2 : ℕ) : ℝ) -
        polyQ (ZMod 2) (j - 1) (Real.log (m : ℝ)) / (m : ℝ)) ≤
      (2 : ℝ) ^ m * (K * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j / (m : ℝ) ^ 2) := by
    rw [mul_assoc] at hb_n hb_m hb_3
    have h2 := (neg_le_abs _).trans
      (hb_n.trans (mul_le_mul_of_nonneg_left herr_n hC_pos.le))
    have h3 := (le_abs_self _).trans
      (hb_m.trans (mul_le_mul_of_nonneg_left herr_m hC_pos.le))
    have h4 := (le_abs_self _).trans
      (hb_3.trans (mul_le_mul_of_nonneg_left herr_n hCsd3_pos.le))
    rw [hid]
    have hK_rew : (2 : ℝ) ^ m * (K * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j / (m : ℝ) ^ 2) =
        C * (4 * Real.exp 43 * U_unit) + C * (6 * Real.exp 1 * U_unit) +
          C_sd3 * (4 * Real.exp 43 * U_unit) := by
      dsimp only [K, U_unit]; ring
    rw [hK_rew]; linarith
  have hlo' := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
  have hlt' := mul_lt_mul_of_pos_left hcontra (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
  linarith

/-- Over `ZMod 2`, the shifted `polyQ` saddle-point approximation to
`rootFreeMonicOmegaCount (ZMod 2) (n + j - k) j` on `j ≤ e * q * log (n - k)` does not hold. -/
theorem not_exists_rootFreeMonicOmegaCount_shift_sub_le_zmod_two :
    ¬ ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) / 2 →
      ∀ j : ℕ,
        (j : ℝ) ≤ Real.exp 1 * (Nat.card (ZMod 2) : ℝ) * Real.log ((n - k : ℕ) : ℝ) →
        |(rootFreeMonicOmegaCount (ZMod 2) (n + j - k) j : ℝ) -
            (Nat.card (ZMod 2) : ℝ) ^ (n + j - k) / ((n - k : ℕ) : ℝ) *
              polyQ (ZMod 2) j (Real.log ((n - k : ℕ) : ℝ))| ≤
          C * ((Nat.card (ZMod 2) : ℝ) ^ (n + j - k) / ((n - k : ℕ) : ℝ)) *
            (Real.log ((n - k : ℕ) : ℝ) ^ (j + 1) /
              ((j.factorial : ℝ) * ((n - k : ℕ) : ℝ))) := by
  rintro ⟨C, hC_pos, hC_ev⟩
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  obtain ⟨N_ev, hC⟩ := Filter.eventually_atTop.mp hC_ev
  obtain ⟨C_sd3, hCsd3_pos, hsd3⟩ := exists_degGeMonicOmegaCount_three_zmod_two_sub_le
  obtain ⟨D₃, _, hsh3⟩ := exists_degGeThreePolyQ_div_shift_le
  obtain ⟨M₀, _, c₁, hc₁_pos, hmvt⟩ := exists_polyQ_zmod_two_div_sub_ge
  set K : ℝ := 4 * C * Real.exp 85 + 6 * C * Real.exp 1 + 4 * C_sd3 * Real.exp 43 + 4 * D₃
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨m, hm_ge, hk5, hcontra⟩ :=
    exists_gt_contradiction_floor (N₀ := max N_ev M₀) hc₁_pos hK_nn
  have hm_Nev : N_ev ≤ m := ((le_max_left _ M₀).trans (le_max_left _ 4)).trans hm_ge
  have hm_M₀ : M₀ ≤ m := ((le_max_right N_ev _).trans (le_max_left _ 4)).trans hm_ge
  have hm4 : 4 ≤ m := (le_max_right _ _).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set j : ℕ := ⌊2 * Real.exp 1 * Real.log (m : ℝ)⌋₊
  have hj2 : 2 ≤ j := Nat.le_floor (by push_cast; nlinarith [Real.exp_one_gt_d9])
  have hj_le : (j : ℝ) ≤ 2 * Real.exp 1 * Real.log (m : ℝ) := Nat.floor_le (by positivity)
  have hj_le_6 : (j : ℝ) ≤ 6 * Real.log (m : ℝ) := hj_le.trans (by nlinarith [Real.exp_one_lt_d9])
  set M : ℕ := m + 1 + j
  have hj_le_m1 : (j : ℝ) ≤ 2 * Real.exp 1 * Real.log ((m + 1 : ℕ) : ℝ) :=
    hj_le.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ m + 1))) (by positivity))
  have hj_le_M : (j : ℝ) ≤ 2 * Real.exp 1 * Real.log (M : ℝ) :=
    hj_le.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ M))) (by positivity))
  have hb1 := hC (m + 2) (by omega) 1 le_rfl (by push_cast; linarith) j
    (by rw [hcard, mul_comm (Real.exp 1) 2, show m + 2 - 1 = m + 1 by omega]; exact hj_le_m1)
  have hb2 := hC (m + 1) (by omega) 1 le_rfl (by push_cast; linarith) (j - 1)
    (by rw [hcard, mul_comm (Real.exp 1) 2, Nat.add_sub_cancel]
        exact (Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_le)
  rw [hcard, show m + 2 + j - 1 = M by omega, show m + 2 - 1 = m + 1 by omega] at hb1
  rw [hcard, show m + 1 + (j - 1) - 1 = M - 2 by omega, Nat.add_sub_cancel,
    show j - 1 + 1 = j by omega] at hb2
  have hb3 := hsd3 M (by omega) j hj_le_M
  have hb4 := hsh3 m hm4
  change |degGeThreePolyQ j (Real.log (M : ℝ)) / (M : ℝ) -
    degGeThreePolyQ j (Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)| ≤ _ at hb4
  have hrec_count := rootFreeMonicOmegaCount_zmod_two_sub_eq (n := M) (j := j) (by omega) (by omega)
  have hrec_Q :=
    polyQ_zmod_two_sub_quarter_eq_degGeThreePolyQ (by omega : 1 ≤ j) (Real.log ((m + 1 : ℕ) : ℝ))
  have h2M : (2 : ℝ) ^ M = 4 * (2 : ℝ) ^ (M - 2) := by
    conv_lhs => rw [show M = (M - 2) + 2 by omega, pow_add]
    ring
  have hid : (2 : ℝ) ^ (M - 2) *
      (polyQ (ZMod 2) (j - 1) (Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) -
        polyQ (ZMod 2) (j - 1) (Real.log (m : ℝ)) / (m : ℝ)) =
      -(rootFreeMonicOmegaCount (ZMod 2) M j : ℝ) +
        (2 : ℝ) ^ M / ((m + 1 : ℕ) : ℝ) * polyQ (ZMod 2) j (Real.log ((m + 1 : ℕ) : ℝ)) +
      ((rootFreeMonicOmegaCount (ZMod 2) (M - 2) (j - 1) : ℝ) -
        (2 : ℝ) ^ (M - 2) / (m : ℝ) * polyQ (ZMod 2) (j - 1) (Real.log (m : ℝ))) +
      ((degGeMonicOmegaCount (ZMod 2) 3 M j : ℝ) -
        (2 : ℝ) ^ M / (M : ℝ) * degGeThreePolyQ j (Real.log (M : ℝ))) +
      (2 : ℝ) ^ M * (degGeThreePolyQ j (Real.log (M : ℝ)) / (M : ℝ) -
        degGeThreePolyQ j (Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) := by
    have hrec_c' : (degGeMonicOmegaCount (ZMod 2) 3 M j : ℝ) =
        (rootFreeMonicOmegaCount (ZMod 2) M j : ℝ) -
          (rootFreeMonicOmegaCount (ZMod 2) (M - 2) (j - 1) : ℝ) := hrec_count.symm
    rw [hrec_c', h2M]
    linear_combination -(4 * (2 : ℝ) ^ (M - 2) / ((m + 1 : ℕ) : ℝ)) * hrec_Q
  have hk5_m1 : 5 * Real.log ((m + 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast (by omega : m + 1 ≤ m + 2))) (by norm_num)).trans hk5
  have hlo := hmvt m 1 (j - 1) hm_M₀ le_rfl (by decide) (by omega) hk5_m1
    ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_le)
  set V_unit : ℝ := (2 : ℝ) ^ (M - 2) * (Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j / (m : ℝ) ^ 2)
  have herr1 : ((2 : ℝ) ^ M / ((m + 1 : ℕ) : ℝ)) *
      (Real.log ((m + 1 : ℕ) : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) ≤
      4 * Real.exp 85 * V_unit := by
    have h := shift_factorial_err_bound (m := m) (s := m + 1) (r := M - 2) hm4
      (by omega) (by omega) (by omega) true
    simp only [show M - 2 + 2 = M by omega, ite_true] at h
    exact h.trans_eq (by dsimp [V_unit]; ring)
  have herr2 : ((2 : ℝ) ^ (M - 2) / (m : ℝ)) *
      (Real.log (m : ℝ) ^ j / (((j - 1).factorial : ℝ) * (m : ℝ))) ≤
      6 * Real.exp 1 * V_unit := by
    have hfac := log_pow_div_factorial_floor_le (m := m) (by omega)
    have h1 : Real.log (m : ℝ) ^ j / ((j - 1).factorial : ℝ) =
        Real.log (m : ℝ) * (Real.log (m : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      exact mul_div_assoc _ _ _
    have hp := (pow_pred_div_factorial_le (by positivity) (by omega : 1 ≤ j) hj_le_6).trans
      (mul_le_mul_of_nonneg_left hfac (by norm_num))
    rw [show ((2 : ℝ) ^ (M - 2) / (m : ℝ)) *
      (Real.log (m : ℝ) ^ j / (((j - 1).factorial : ℝ) * (m : ℝ))) =
      (2 : ℝ) ^ (M - 2) * ((Real.log (m : ℝ) ^ j / ((j - 1).factorial : ℝ)) / (m : ℝ) ^ 2) by ring,
      h1]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hlogm_gt1.le)) (sq_nonneg _))
      (by positivity)).trans_eq (by dsimp [V_unit]; ring)
  have herr3 : ((2 : ℝ) ^ M / (M : ℝ)) * (Real.log (M : ℝ) ^ j / ((j.factorial : ℝ) * (M : ℝ))) ≤
      4 * Real.exp 43 * V_unit := by
    have h := shift_factorial_err_bound (m := m) (s := M) (r := M - 2) hm4
      (by omega) (by omega) (by omega) false
    simp only [show M - 2 + 2 = M by omega, Bool.false_eq_true, ↓reduceIte, add_zero] at h
    exact h.trans_eq (by dsimp [V_unit]; ring)
  have hup : (2 : ℝ) ^ (M - 2) *
      (polyQ (ZMod 2) (j - 1) (Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) -
        polyQ (ZMod 2) (j - 1) (Real.log (m : ℝ)) / (m : ℝ)) ≤
      (2 : ℝ) ^ (M - 2) * (K * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j / (m : ℝ) ^ 2) := by
    rw [mul_assoc] at hb1 hb2 hb3
    have u1 := (neg_le_abs _).trans (hb1.trans (mul_le_mul_of_nonneg_left herr1 hC_pos.le))
    have u2 := (le_abs_self _).trans (hb2.trans (mul_le_mul_of_nonneg_left herr2 hC_pos.le))
    have u3 := (le_abs_self _).trans (hb3.trans (mul_le_mul_of_nonneg_left herr3 hCsd3_pos.le))
    have u4 : (2 : ℝ) ^ M * (degGeThreePolyQ j (Real.log (M : ℝ)) / (M : ℝ) -
        degGeThreePolyQ j (Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) ≤
        4 * D₃ * V_unit := by
      rw [h2M]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb4) (by positivity)).trans_eq
        (by dsimp [V_unit]; ring)
    rw [hid]
    have hK_rew : (2 : ℝ) ^ (M - 2) * (K * Real.log (m : ℝ) * (1 / 2 : ℝ) ^ j / (m : ℝ) ^ 2) =
        C * (4 * Real.exp 85 * V_unit) + C * (6 * Real.exp 1 * V_unit) +
          C_sd3 * (4 * Real.exp 43 * V_unit) + 4 * D₃ * V_unit := by
      dsimp only [K, V_unit]; ring
    rw [hK_rew]; linarith
  have hlo' := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 2))
  have hlt' := mul_lt_mul_of_pos_left hcontra (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M - 2))
  linarith

end Papers.arxiv_2206_12743
