module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cardone, Alex Dytso, Cynthia Rush,
   "Entropic CLT for Order Statistics", arXiv:2205.04621 (v1), https://arxiv.org/abs/2205.04621.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04621.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Beta Ratio Bounds and Pointwise Beta-Density Tail Estimates

Formalizes the Stirling Beta-ratio analysis and Pinsker pointwise Beta-density tail bounds from
`arXiv:2205.04621v1` (Cardone--Dytso--Rush):
- Counterexample and sharp Stirling repair of `eq:ConstIntermStep`:
  `beta_rpow_div_beta_eq_gamma_ratio`, `not_constIntermStep_paper`, `beta_rpow_ratio_le_repaired`.
- Bernoulli Pinsker inequality and pointwise Beta-density tail bounds:
  `kl_bernoulli_ge_two_mul_sq`, `rpow_one_sub_rpow_le_mode_mul_exp`,
  `betaPDFReal_le_mode_mul_exp`, `betaPDFReal_mode_le`, `betaPDFReal_compl_Icc_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_04621

/-! ### 1. Counterexample and Sharp Repair of `eq:ConstIntermStep` -/

private theorem log_Gamma_add_one_eq_binetMu {w : ℝ} (hw : 0 < w) :
    Real.log (Real.Gamma (w + 1)) =
      (w + 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 + Real.binetMu w := by
  rw [Real.Gamma_add_one hw.ne', Real.log_mul hw.ne' (Real.Gamma_pos_of_pos hw).ne',
    Real.log_Gamma_eq_binetMu hw]; ring

private theorem log_beta_eq_log_Gamma {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (beta x y) =
      Real.log (Real.Gamma x) + Real.log (Real.Gamma y) - Real.log (Real.Gamma (x + y)) := by
  have hp : ∀ {z : ℝ}, 0 < z → Real.Gamma z ≠ 0 := fun hz ↦ (Real.Gamma_pos_of_pos hz).ne'
  rw [beta, Real.log_div (mul_ne_zero (hp hx) (hp hy)) (hp (add_pos hx hy)),
    Real.log_mul (hp hx) (hp hy)]

private theorem neg_mul_log_sub_one_le {x s : ℝ} (hx : 2 ≤ x) (hs : 0 ≤ s) :
    -s * Real.log (x - 1) ≤ -s * Real.log x + s * Real.log 2 := by
  have h := Real.log_le_log (by positivity : 0 < x / 2) (by linarith : x / 2 ≤ x - 1)
  rw [Real.log_div (by linarith : 0 < x).ne' two_ne_zero] at h; nlinarith only [h, hs]

private theorem betaPDFReal_of_notMem {α β u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    betaPDFReal α β u = 0 := by rw [betaPDFReal]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu

private theorem sub_abs_le_abs_sub_of_notMem_Icc {p ε u₀ u : ℝ}
    (hu : u ∉ Icc (p - ε) (p + ε)) : ε - |p - u₀| ≤ |u - u₀| := by
  simp only [mem_Icc, not_and_or, not_le] at hu
  have hup : ε < |u - p| := by
    rcases hu with h | h
    · exact (by linarith : ε < p - u).trans_le
        (by rw [abs_sub_comm]; exact le_abs_self (p - u))
    · exact (by linarith : ε < u - p).trans_le (le_abs_self (u - p))
  have ht := abs_add_le (u - u₀) (u₀ - p)
  rw [show u - u₀ + (u₀ - p) = u - p by ring, abs_sub_comm u₀ p] at ht; linarith

/-- Gamma-ratio identity for `(beta αStar βStar) ^ (1 / q) / beta α β`. -/
theorem beta_rpow_div_beta_eq_gamma_ratio {q α β αStar βStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαs : 0 < αStar) (hβs : 0 < βStar) :
    (beta αStar βStar) ^ (1 / q) / beta α β =
      Real.Gamma αStar ^ (1 / q) * Real.Gamma βStar ^ (1 / q) * Real.Gamma (α + β) /
        (Real.Gamma (αStar + βStar) ^ (1 / q) * Real.Gamma α * Real.Gamma β) := by
  have hp : ∀ {x : ℝ}, 0 < x → 0 < Real.Gamma x := fun hx ↦ Real.Gamma_pos_of_pos hx
  rw [beta, beta, Real.div_rpow (mul_pos (hp hαs) (hp hβs)).le (hp (add_pos hαs hβs)).le,
    Real.mul_rpow (hp hαs).le (hp hβs).le]
  field_simp [(hp hα).ne', (hp hβ).ne', (hp (add_pos hα hβ)).ne',
    (Real.rpow_pos_of_pos (hp (add_pos hαs hβs)) (1 / q)).ne']

/-- Counterexample refuting `eq:ConstIntermStep` (`ISIT_2021_Extended_v4.tex:1484,1393`) at
`n = 10000`, `p = 1 / 5000`, `q = 2`. -/
theorem not_constIntermStep_paper :
    let n : ℕ := 10000
    let p : ℝ := 1 / 5000
    let q : ℝ := 2
    let α : ℝ := (n : ℝ) * p
    let β : ℝ := (n : ℝ) + 1 - (n : ℝ) * p
    let αStar : ℝ := q * (α - 1) + 1
    let βStar : ℝ := q * (β - 1) + 1
    ¬ (Real.Gamma αStar ^ (1 / q) * Real.Gamma βStar ^ (1 / q) * Real.Gamma (α + β) /
          (Real.Gamma (αStar + βStar) ^ (1 / q) * Real.Gamma α * Real.Gamma β) ≤
        logTermUnivConst q * (n : ℝ) ^ ((1 / 2 : ℝ) * (1 - 1 / q))) := by
  intro n p q α β αStar βStar hle
  have hα : α = 2 := by dsimp [α, n, p]; norm_num
  have hβ : β = 9999 := by dsimp [β, n, p]; norm_num
  have hαs : αStar = 3 := by dsimp [αStar, q]; rw [hα]; norm_num
  have hβs : βStar = 19997 := by dsimp [βStar, q]; rw [hβ]; norm_num
  rw [hα, hβ, hαs, hβs] at hle; dsimp only [n, q] at hle
  rw [show (2 : ℝ) + 9999 = 10001 by norm_num, show (3 : ℝ) + 19997 = 20000 by norm_num,
    show ((10000 : ℕ) : ℝ) = (10000 : ℝ) by norm_num,
    show (1 / 2 : ℝ) * (1 - 1 / (2 : ℝ)) = 1 / 4 by norm_num] at hle
  have hg1 : Real.Gamma 10001 = 10000 * 9999 * Real.Gamma 9999 := by
    rw [show (10001 : ℝ) = 10000 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (10000 : ℝ) = 9999 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
  have hg2 : Real.Gamma 20000 = 19999 * 19998 * 19997 * Real.Gamma 19997 := by
    rw [show (20000 : ℝ) = 19999 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (19999 : ℝ) = 19998 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (19998 : ℝ) = 19997 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
  have hg9 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 9999)
  have hg19 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 19997)
  have hsq_half : ∀ {x : ℝ}, 0 ≤ x → (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one]
  have hlhs : (50 : ℝ) < Real.Gamma 3 ^ (1 / 2 : ℝ) * Real.Gamma 19997 ^ (1 / 2 : ℝ) *
      Real.Gamma 10001 / (Real.Gamma 20000 ^ (1 / 2 : ℝ) * Real.Gamma 2 * Real.Gamma 9999) := by
    rw [show Real.Gamma 2 = 1 by simp, show Real.Gamma 3 = 2 by simp, hg1, hg2,
      Real.mul_rpow (by norm_num) hg19.le]
    have hsimp : (2 : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma 19997 ^ (1 / 2 : ℝ) *
          (10000 * 9999 * Real.Gamma 9999) /
        ((19999 * 19998 * 19997 : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma 19997 ^ (1 / 2 : ℝ) *
          1 * Real.Gamma 9999) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * (10000 * 9999) / (19999 * 19998 * 19997 : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp [hg9.ne', (Real.rpow_pos_of_pos hg19 (1 / 2 : ℝ)).ne']
    rw [hsimp]; refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [div_pow, mul_pow, hsq_half (by norm_num), hsq_half (by norm_num),
      lt_div_iff₀ (by norm_num)]
    norm_num
  have hrhs : logTermUnivConst 2 * (10000 : ℝ) ^ (1 / 4 : ℝ) < 50 := by
    rw [logTermUnivConst_def]
    have h10 : (10000 : ℝ) ^ (1 / 4 : ℝ) = 10 := by
      rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hexp2 : Real.exp (1 + 2 / (2 : ℝ)) < 7.4 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (1 + 2 / (2 : ℝ)) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [h1, (Real.exp_pos 1).le]
    have hpi4 : Real.sqrt (2 * Real.pi) ^ (1 / (2 : ℝ) - 1) *
        (2 : ℝ) ^ (-(1 / (2 * (2 : ℝ)))) < 10 / 17 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (1 / 2 - 1) = -(1 / 4 : ℝ) by norm_num,
        show -(1 / (2 * (2 : ℝ))) = -(1 / 4 : ℝ) by norm_num,
        ← Real.mul_rpow (by positivity) (by positivity),
        show 2 * Real.pi * 2 = 4 * Real.pi by ring]
      have h := Real.rpow_lt_rpow (by positivity)
        (by linarith [Real.pi_gt_three] : (17 / 10 : ℝ) ^ (4 : ℕ) < 4 * Real.pi)
        (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      rw [Real.rpow_neg (by positivity), ← one_div]
      exact (one_div_lt_one_div_of_lt (by norm_num) h).trans_eq (by norm_num)
    rw [h10, mul_assoc (Real.exp _) _ _]
    have hm := mul_lt_mul' hexp2.le hpi4 (by positivity) (by norm_num)
    linarith only [hm]
  linarith only [hle, hlhs, hrhs]

/-- Sharp repaired Stirling upper bound for the Beta ratio in `eq:ConstIntermStep`. -/
theorem beta_rpow_ratio_le_repaired {q α β : ℝ} (hq : 1 < q) (hα : 2 ≤ α) (hβ : 2 ≤ β) :
    let n : ℝ := α + β - 1
    let αStar : ℝ := q * (α - 1) + 1
    let βStar : ℝ := q * (β - 1) + 1
    (beta αStar βStar) ^ (1 / q) / beta α β ≤
      4 * logTermUnivConst q * ((α / n) * (β / n)) ^ (-(1 - 1 / q) / 2) *
        n ^ ((1 - 1 / q) / 2) := by
  intro n αStar βStar
  set a : ℝ := α - 1; set b : ℝ := β - 1; set c : ℝ := a + b; set s : ℝ := (1 - 1 / q) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hc_pos : 0 < c := add_pos ha_pos hb_pos
  have hq_pos : 0 < q := by linarith
  have hn_eq : n = c + 1 := by dsimp [n, c, a, b]; ring
  have hn_pos : 0 < n := by linarith
  have hs_pos : 0 < s := by have := (div_lt_one hq_pos).mpr hq; dsimp [s]; linarith
  have hbm : ∀ x : ℝ, 1 ≤ x → Real.binetMu x ≤ 1 / 12 := fun x hx ↦
    (Real.binetMu_lt_inv_twelve_mul (by linarith)).le.trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hmu_bound : (1 / q) * (Real.binetMu (q * a) + Real.binetMu (q * b) -
      Real.binetMu (q * c)) + (Real.binetMu c - Real.binetMu a - Real.binetMu b) ≤ 1 + 2 / q := by
    have h1 := hbm (q * a) (one_le_mul_of_one_le_of_one_le hq.le (by dsimp [a]; linarith))
    have h2 := hbm (q * b) (one_le_mul_of_one_le_of_one_le hq.le (by dsimp [b]; linarith))
    have h3 := hbm c (by linarith)
    have hqinv : 1 / q ≤ 1 := (div_le_one hq_pos).mpr hq.le
    have hsum : Real.binetMu (q * a) + Real.binetMu (q * b) - Real.binetMu (q * c) ≤ 1 / 6 := by
      linarith only [h1, h2, (Real.binetMu_pos (mul_pos hq_pos hc_pos)).le]
    have hmq : (1 / q) * (Real.binetMu (q * a) + Real.binetMu (q * b) -
        Real.binetMu (q * c)) ≤ 1 / 6 := by
      rcases le_total 0 (Real.binetMu (q * a) + Real.binetMu (q * b) - Real.binetMu (q * c)) with
        hnn | hnp
      · exact (mul_le_mul hqinv hsum hnn zero_le_one).trans_eq (one_mul _)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp).trans (by norm_num)
    linarith only [hmq, h3, (Real.binetMu_pos ha_pos).le, (Real.binetMu_pos hb_pos).le,
      (by positivity : 0 ≤ 2 / q)]
  have hex : Real.log ((beta αStar βStar) ^ (1 / q) / beta α β) =
      (1 / q - 1) / 2 * Real.log (2 * Real.pi) + (1 / (2 * q)) * Real.log q - s * Real.log a -
        s * Real.log b + s * Real.log c + Real.log n - (1 / q) * Real.log (q * c + 1) +
        (1 / q) * (Real.binetMu (q * a) + Real.binetMu (q * b) - Real.binetMu (q * c)) +
        (Real.binetMu c - Real.binetMu a - Real.binetMu b) := by
    have hαs_pos : 0 < αStar := by dsimp [αStar]; positivity
    have hβs_pos : 0 < βStar := by dsimp [βStar]; positivity
    rw [Real.log_div (Real.rpow_pos_of_pos (beta_pos hαs_pos hβs_pos) _).ne'
        (beta_pos (by linarith) (by linarith)).ne',
      Real.log_rpow (beta_pos hαs_pos hβs_pos), log_beta_eq_log_Gamma hαs_pos hβs_pos,
      log_beta_eq_log_Gamma (by linarith : 0 < α) (by linarith : 0 < β),
      show αStar = q * a + 1 from rfl, show βStar = q * b + 1 from rfl,
      show α = a + 1 by dsimp [a]; ring, show β = b + 1 by dsimp [b]; ring,
      show (q * a + 1) + (q * b + 1) = (q * c + 1) + 1 by dsimp [c]; ring,
      show (a + 1) + (b + 1) = n + 1 by dsimp [a, b, n]; ring, hn_eq,
      Real.Gamma_add_one (by positivity : q * c + 1 ≠ 0),
      Real.log_mul (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne',
      Real.Gamma_add_one (by positivity : c + 1 ≠ 0),
      Real.log_mul (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne',
      log_Gamma_add_one_eq_binetMu (mul_pos hq_pos ha_pos),
      log_Gamma_add_one_eq_binetMu (mul_pos hq_pos hb_pos),
      log_Gamma_add_one_eq_binetMu (mul_pos hq_pos hc_pos),
      log_Gamma_add_one_eq_binetMu ha_pos, log_Gamma_add_one_eq_binetMu hb_pos,
      log_Gamma_add_one_eq_binetMu hc_pos, Real.log_mul hq_pos.ne' ha_pos.ne',
      Real.log_mul hq_pos.ne' hb_pos.ne', Real.log_mul hq_pos.ne' hc_pos.ne']
    dsimp [s]; field_simp [hq_pos.ne']; ring
  have hlog_qc1 : (1 / q) * -Real.log (q * c + 1) ≤ (1 / q) * (-Real.log q - Real.log c) := by
    have h := Real.log_le_log (mul_pos hq_pos hc_pos) (by linarith : q * c ≤ q * c + 1)
    rw [Real.log_mul hq_pos.ne' hc_pos.ne'] at h
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
  have hlog_c : (s - 1 / q) * Real.log c ≤ (s - 1 / q) * Real.log n + (1 / q) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hc_pos (by linarith : c ≤ n)) hs_pos.le
    have h2 := Real.log_le_log (by positivity) (by linarith : n / 2 ≤ c)
    rw [Real.log_div hn_pos.ne' two_ne_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / q)
    linarith only [h1, h3]
  have hlog_rhs : Real.log (4 * logTermUnivConst q * ((α / n) * (β / n)) ^ (-s) * n ^ s) =
      Real.log 4 + (1 + 2 / q) + (1 / q - 1) / 2 * Real.log (2 * Real.pi) -
        (1 / (2 * q)) * Real.log q - s * Real.log α - s * Real.log β +
        (2 * s + s) * Real.log n := by
    have hp_pos : 0 < (α / n) * (β / n) := by positivity
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) (logTermUnivConst_pos hq_pos).ne')
        (Real.rpow_pos_of_pos hp_pos _).ne') (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_mul (mul_ne_zero (by norm_num) (logTermUnivConst_pos hq_pos).ne')
        (Real.rpow_pos_of_pos hp_pos _).ne',
      Real.log_mul (by norm_num) (logTermUnivConst_pos hq_pos).ne', logTermUnivConst_def,
      Real.log_mul (mul_ne_zero (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _).ne')
        (Real.rpow_pos_of_pos hq_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _).ne', Real.log_exp,
      Real.log_rpow (Real.sqrt_pos.mpr (by positivity)), Real.sqrt_eq_rpow,
      Real.log_rpow (by positivity), Real.log_rpow hq_pos, Real.log_rpow hp_pos,
      Real.log_rpow hn_pos,
      Real.log_mul (div_pos (by linarith) hn_pos).ne' (div_pos (by linarith) hn_pos).ne',
      Real.log_div (by linarith) hn_pos.ne', Real.log_div (by linarith) hn_pos.ne']; ring
  have hlog_le : Real.log ((beta αStar βStar) ^ (1 / q) / beta α β) ≤
      Real.log (4 * logTermUnivConst q * ((α / n) * (β / n)) ^ (-s) * n ^ s) := by
    rw [hex, hlog_rhs]
    have ha' : -s * Real.log a ≤ -s * Real.log α + s * Real.log 2 :=
      neg_mul_log_sub_one_le hα hs_pos.le
    have hb' : -s * Real.log b ≤ -s * Real.log β + s * Real.log 2 :=
      neg_mul_log_sub_one_le hβ hs_pos.le
    have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log two_pos (by norm_num)
    have hids1 : s * Real.log 2 + s * Real.log 2 + (1 / q) * Real.log 2 = Real.log 2 := by
      dsimp [s]; ring
    have hids2 : (s - 1 / q) * Real.log n + Real.log n = (2 * s + s) * Real.log n := by
      dsimp [s]; ring
    have hids3 :
        (1 / (2 * q)) * Real.log q - (1 / q) * Real.log q = -(1 / (2 * q)) * Real.log q := by
      ring
    linarith only [hmu_bound, hlog_qc1, hlog_c, ha', hb', h24, hids1, hids2, hids3]
  have hexp := Real.exp_le_exp.mpr hlog_le
  have hrhs_pos : 0 < 4 * logTermUnivConst q * ((α / n) * (β / n)) ^ (-s) * n ^ s :=
    mul_pos (mul_pos (mul_pos (by norm_num) (logTermUnivConst_pos hq_pos))
      (Real.rpow_pos_of_pos (by positivity) _)) (Real.rpow_pos_of_pos hn_pos _)
  rw [Real.exp_log (div_pos (Real.rpow_pos_of_pos (beta_pos (by dsimp [αStar]; positivity)
    (by dsimp [βStar]; positivity)) _) (beta_pos (by linarith) (by linarith))),
    Real.exp_log hrhs_pos] at hexp
  dsimp [s] at hexp; rwa [show -((1 - 1 / q) / 2) = -(1 - 1 / q) / 2 by ring] at hexp

/-! ### 2. Bernoulli KL / Pinsker Inequality and Pointwise Beta-Density Tail Bounds -/

/-- Elementary Pinsker inequality for Bernoulli relative entropy on `(0, 1)`. -/
theorem kl_bernoulli_ge_two_mul_sq {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  rw [Real.log_div ha0.ne' hb0.ne', Real.log_div (sub_pos.mpr ha1).ne' (sub_pos.mpr hb1).ne']
  let g : ℝ → ℝ := fun t ↦ a * (Real.log a - Real.log t) +
    (1 - a) * (Real.log (1 - a) - Real.log (1 - t)) - 2 * (a - t) ^ 2
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g ((t - a) * (1 / (t * (1 - t)) - 4)) t := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hd1 : HasDerivAt (fun x ↦ a * (Real.log a - Real.log x)) (-a / t) t :=
      (((hasDerivAt_log ht0.ne').const_sub (Real.log a)).const_mul a).congr_deriv
        (by ring : a * -t⁻¹ = -a / t)
    have hd2 : HasDerivAt (fun x ↦ (1 - a) * (Real.log (1 - a) - Real.log (1 - x)))
        ((1 - a) / (1 - t)) t :=
      (((((hasDerivAt_id t).const_sub 1).log h1t.ne').congr_deriv
        (by ring : -(1 : ℝ) * (1 - t)⁻¹ = -(1 - t)⁻¹)).const_sub
        (Real.log (1 - a))).const_mul (1 - a) |>.congr_deriv
        (by ring : (1 - a) * -(-(1 - t)⁻¹) = (1 - a) / (1 - t))
    have hd3 : HasDerivAt (fun x ↦ 2 * (a - x) ^ 2) (-4 * (a - t)) t :=
      ((((hasDerivAt_id t).const_sub a).pow 2).const_mul 2).congr_deriv
        (by simp only [id_eq]; ring)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_; field_simp [ht0.ne', h1t.ne']; ring
  have hfac : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ 1 / (t * (1 - t)) - 4 := fun t ⟨ht0, ht1⟩ ↦ by
    rw [sub_nonneg, le_one_div (by norm_num) (mul_pos ht0 (sub_pos.mpr ht1))]
    nlinarith only [sq_nonneg (1 - 2 * t)]
  have hc : ContinuousOn g (Ioo (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦ (hderiv t ht).continuousAt
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g t :=
    fun t ht ↦ (hderiv t ht).differentiableAt
  have hga : g a = 0 := by dsimp [g]; ring
  have hgb : 0 ≤ g b := by
    rcases le_or_gt a b with hab | hba
    · have hs : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) (hc.mono hs)
        (fun t ht ↦ (hd t (hs (interior_subset ht))).differentiableWithinAt) fun t ht ↦ by
          rw [(hderiv t (hs (interior_subset ht))).deriv]
          exact mul_nonneg (sub_nonneg.mpr (interior_subset ht).1)
            (hfac t (hs (interior_subset ht)))
      linarith only [hga, hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]
    · have hs : Icc b a ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨hb0.trans_le ht.1, ht.2.trans_lt ha1⟩
      have ha' := antitoneOn_of_deriv_nonpos (convex_Icc b a) (hc.mono hs)
        (fun t ht ↦ (hd t (hs (interior_subset ht))).differentiableWithinAt) fun t ht ↦ by
          rw [(hderiv t (hs (interior_subset ht))).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset ht).2)
            (hfac t (hs (interior_subset ht)))
      linarith only [hga, ha' ⟨le_rfl, hba.le⟩ ⟨hba.le, le_rfl⟩ hba.le]
  dsimp [g] at hgb; linarith only [hgb]

/-- Pointwise Gaussian-tail upper bound on `u ^ a * (1 - u) ^ b` for `0 < a, 0 < b`. -/
theorem rpow_one_sub_rpow_le_mode_mul_exp {a b u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu0 : 0 < u) (hu1 : u < 1) :
    let u₀ : ℝ := a / (a + b)
    u ^ a * (1 - u) ^ b ≤ u₀ ^ a * (1 - u₀) ^ b * Real.exp (-2 * (a + b) * (u - u₀) ^ 2) := by
  intro u₀
  have hs : 0 < a + b := add_pos ha hb
  have hu₀0 : 0 < u₀ := div_pos ha hs
  have hu₀1 : u₀ < 1 := (div_lt_one hs).mpr (by linarith)
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1u₀ : 0 < 1 - u₀ := sub_pos.mpr hu₀1
  have hkl := mul_le_mul_of_nonneg_left (kl_bernoulli_ge_two_mul_sq hu₀0 hu₀1 hu0 hu1) hs.le
  rw [Real.log_div hu₀0.ne' hu0.ne', Real.log_div h1u₀.ne' h1u.ne'] at hkl
  have hdiff : a * Real.log u + b * Real.log (1 - u) - (a * Real.log u₀ + b * Real.log (1 - u₀)) =
      -((a + b) * (u₀ * (Real.log u₀ - Real.log u) +
        (1 - u₀) * (Real.log (1 - u₀) - Real.log (1 - u)))) := by
    dsimp [u₀]; field_simp [hs.ne']; ring
  have hlog : Real.log (u ^ a * (1 - u) ^ b) ≤
      Real.log (u₀ ^ a * (1 - u₀) ^ b * Real.exp (-2 * (a + b) * (u - u₀) ^ 2)) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hu0 a).ne' (Real.rpow_pos_of_pos h1u b).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hu₀0 a).ne' (Real.rpow_pos_of_pos h1u₀ b).ne',
      Real.log_exp, Real.log_rpow hu0, Real.log_rpow h1u, Real.log_rpow hu₀0, Real.log_rpow h1u₀]
    linarith only [hkl, hdiff, show (u₀ - u) ^ 2 = (u - u₀) ^ 2 by ring]
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (mul_pos (Real.rpow_pos_of_pos hu0 a) (Real.rpow_pos_of_pos h1u b)),
    Real.exp_log (by positivity)] at hexp

/-- Pointwise Beta-density ratio bound relative to its mode `u₀ = (α - 1) / (α + β - 2)`. -/
theorem betaPDFReal_le_mode_mul_exp {α β u : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    let u₀ : ℝ := (α - 1) / (α + β - 2)
    betaPDFReal α β u ≤ betaPDFReal α β u₀ * Real.exp (-2 * (α + β - 2) * (u - u₀) ^ 2) := by
  intro u₀
  have ha : 0 < α - 1 := sub_pos.mpr hα; have hb : 0 < β - 1 := sub_pos.mpr hβ
  have hs : α - 1 + (β - 1) = α + β - 2 := by ring
  have hu₀0 : 0 < u₀ := by dsimp [u₀]; rw [← hs]; exact div_pos ha (add_pos ha hb)
  have hu₀1 : u₀ < 1 := by dsimp [u₀]; rw [← hs, div_lt_one (add_pos ha hb)]; linarith
  by_cases hu : 0 < u ∧ u < 1
  · rw [betaPDFReal, ite_eq_left hu, betaPDFReal, ite_eq_left ⟨hu₀0, hu₀1⟩]
    have hker := rpow_one_sub_rpow_le_mode_mul_exp ha hb hu.1 hu.2
    dsimp only at hker; rw [show (α - 1) / (α - 1 + (β - 1)) = u₀ by rw [hs], hs] at hker
    have hm := mul_le_mul_of_nonneg_left hker
      (one_div_nonneg.mpr (beta_pos (α := α) (β := β) (by linarith) (by linarith)).le)
    simpa only [mul_assoc] using hm
  · rw [betaPDFReal_of_notMem hu]
    exact mul_nonneg (betaPDFReal_nonneg (by linarith) (by linarith) u₀) (Real.exp_nonneg _)

/-- Stirling upper bound on the peak value `betaPDFReal α β u₀` for `2 ≤ α`, `2 ≤ β`. -/
theorem betaPDFReal_mode_le {α β : ℝ} (hα : 2 ≤ α) (hβ : 2 ≤ β) :
    let n : ℝ := α + β - 1
    let u₀ : ℝ := (α - 1) / (α + β - 2)
    betaPDFReal α β u₀ ≤ 2 * ((α / n) * (β / n)) ^ (-(1 / 2 : ℝ)) * Real.sqrt n := by
  intro n u₀
  set a : ℝ := α - 1; set b : ℝ := β - 1; set c : ℝ := a + b
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hc_pos : 0 < c := add_pos ha_pos hb_pos
  have hn_eq : n = c + 1 := by dsimp [n, c, a, b]; ring
  have hn_pos : 0 < n := by linarith
  have hc_eq : α + β - 2 = c := by dsimp [c, a, b]; ring
  have hu₀0 : 0 < u₀ := by dsimp [u₀]; rw [hc_eq]; exact div_pos ha_pos hc_pos
  have hu₀1 : u₀ < 1 := by dsimp [u₀]; rw [hc_eq, div_lt_one hc_pos]; linarith
  have h1u₀_pos : 0 < 1 - u₀ := sub_pos.mpr hu₀1
  have hu₀_eq : u₀ = a / c := by dsimp [u₀]; rw [hc_eq]
  have h1u₀ : 1 - u₀ = b / c := by rw [hu₀_eq]; field_simp [hc_pos.ne']; ring
  have hlog_pdf : Real.log (betaPDFReal α β u₀) =
      Real.log n + 1 / 2 * Real.log c - 1 / 2 * Real.log a - 1 / 2 * Real.log b -
        Real.log (2 * Real.pi) / 2 + (Real.binetMu c - Real.binetMu a - Real.binetMu b) := by
    have hbp : 0 < beta α β := beta_pos (by linarith) (by linarith)
    rw [betaPDFReal, ite_eq_left ⟨hu₀0, hu₀1⟩,
      Real.log_mul (mul_ne_zero (one_div_ne_zero hbp.ne')
        (Real.rpow_pos_of_pos hu₀0 _).ne') (Real.rpow_pos_of_pos h1u₀_pos _).ne',
      Real.log_mul (one_div_ne_zero hbp.ne') (Real.rpow_pos_of_pos hu₀0 _).ne',
      Real.log_div one_ne_zero hbp.ne', Real.log_one, zero_sub,
      log_beta_eq_log_Gamma (by linarith : 0 < α) (by linarith : 0 < β),
      show α + β = n + 1 by linarith [hn_eq], Real.Gamma_add_one hn_pos.ne',
      Real.log_mul hn_pos.ne' (Real.Gamma_pos_of_pos hn_pos).ne', hn_eq,
      show α = a + 1 by dsimp [a]; ring, show β = b + 1 by dsimp [b]; ring,
      log_Gamma_add_one_eq_binetMu hc_pos, log_Gamma_add_one_eq_binetMu ha_pos,
      log_Gamma_add_one_eq_binetMu hb_pos, Real.log_rpow hu₀0, Real.log_rpow h1u₀_pos,
      h1u₀, hu₀_eq, Real.log_div ha_pos.ne' hc_pos.ne', Real.log_div hb_pos.ne' hc_pos.ne',
      show a + 1 - 1 = a by ring, show b + 1 - 1 = b by ring]
    dsimp [c]; ring
  have hpi_exp :
      Real.binetMu c - Real.binetMu a - Real.binetMu b - Real.log (2 * Real.pi) / 2 ≤ 0 := by
    have hmu1 := (Real.binetMu_lt_inv_twelve_mul hc_pos).le.trans
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 24) (by linarith : 24 ≤ 12 * c))
    have hexp_lt : Real.exp (1 / 24) < Real.sqrt (2 * Real.pi) := by
      refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
      rw [← Real.exp_nat_mul, Real.sq_sqrt (by positivity)]
      have h1 : Real.exp ((2 : ℕ) * (1 / 24 : ℝ)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by norm_num)
      linarith [h1, lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3),
        Real.pi_gt_three]
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp, Real.sqrt_eq_rpow, Real.log_rpow (by positivity)] at hlog
    linarith only [hmu1, hlog, (Real.binetMu_pos ha_pos).le, (Real.binetMu_pos hb_pos).le]
  have hlog_le : Real.log (betaPDFReal α β u₀) ≤
      Real.log (2 * ((α / n) * (β / n)) ^ (-(1 / 2 : ℝ)) * Real.sqrt n) := by
    have hp_pos : 0 < (α / n) * (β / n) := by positivity
    rw [hlog_pdf, Real.log_mul (mul_ne_zero (by norm_num)
        (Real.rpow_pos_of_pos hp_pos _).ne') (Real.sqrt_pos.mpr hn_pos).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hp_pos _).ne',
      Real.log_rpow hp_pos, Real.log_mul (div_pos (by linarith) hn_pos).ne'
        (div_pos (by linarith) hn_pos).ne',
      Real.log_div (by linarith) hn_pos.ne', Real.log_div (by linarith) hn_pos.ne',
      Real.sqrt_eq_rpow, Real.log_rpow hn_pos]
    have h1 : -(1 / 2 : ℝ) * Real.log a ≤ -(1 / 2 : ℝ) * Real.log α + 1 / 2 * Real.log 2 :=
      neg_mul_log_sub_one_le hα (by norm_num)
    have h2 : -(1 / 2 : ℝ) * Real.log b ≤ -(1 / 2 : ℝ) * Real.log β + 1 / 2 * Real.log 2 :=
      neg_mul_log_sub_one_le hβ (by norm_num)
    have h3 : Real.log c ≤ Real.log n := Real.log_le_log hc_pos (by linarith)
    linarith only [hpi_exp, h1, h2, h3]
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (betaPDFReal_pos hu₀0 hu₀1 (by linarith) (by linarith)),
    Real.exp_log (by positivity)] at hexp

/-- Pointwise Beta-density tail bound outside `[p - ε, p + ε]` for `2 ≤ α`, `2 ≤ β`. -/
theorem betaPDFReal_compl_Icc_le {α β p ε u : ℝ} (hα : 2 ≤ α) (hβ : 2 ≤ β)
    (hpε : |p - (α - 1) / (α + β - 2)| ≤ ε) (hu : u ∉ Icc (p - ε) (p + ε)) :
    let n : ℝ := α + β - 1
    betaPDFReal α β u ≤
      2 * ((α / n) * (β / n)) ^ (-(1 / 2 : ℝ)) * Real.sqrt n *
        Real.exp (-2 * (α + β - 2) * (ε - |p - (α - 1) / (α + β - 2)|) ^ 2) := by
  intro n; set u₀ : ℝ := (α - 1) / (α + β - 2)
  have hε : 0 ≤ ε := (abs_nonneg _).trans hpε
  have hn_pos : 0 < n := by dsimp [n]; linarith
  have hsq : (ε - |p - u₀|) ^ 2 ≤ (u - u₀) ^ 2 := sq_abs (u - u₀) ▸
    pow_le_pow_left₀ (sub_nonneg.mpr hpε) (sub_abs_le_abs_sub_of_notMem_Icc (u₀ := u₀) hu) 2
  have hexp : Real.exp (-2 * (α + β - 2) * (u - u₀) ^ 2) ≤
      Real.exp (-2 * (α + β - 2) * (ε - |p - u₀|) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith only [hsq, show 0 ≤ α + β - 2 by linarith])
  exact (betaPDFReal_le_mode_mul_exp (by linarith) (by linarith) (u := u)).trans
    (mul_le_mul (betaPDFReal_mode_le hα hβ) hexp (Real.exp_nonneg _) (by positivity))

end Papers.arxiv_2205_04621
