module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01283.JacobiFourierBridge

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Low- and High-Frequency Sobolev Truncation Error Estimates

Provides the frequency-splitting bounds at cutoff `M = 2 ⌊N / (2 e π)⌋` used in Theorem 4 of
BenSaber, Dabo-Niang, and Karoui (`arXiv:2202.01283v1`, Section 3).

## Main declarations

* `low_freq_eval_sub_proj_le`: uniform bound on `|u_low(x) - π_N u_low(x)|` over `[0, 1]^d`
  under `(s + d + 1/2) / log 2 ≤ N / log N`.
* `high_freq_eval_le`: uniform bound on `|u_high(x)|` over `ℝ^d` for `u ∈ H^{s + d / 2}([0, 1]^d)`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* `\eqref{Eq4.7}`–`\eqref{Eq4.11}`: `low_freq_eval_sub_proj_le`, `high_freq_eval_le`.

## Formalization notes

See `Papers/arxiv_2202_01283/SobolevApprox.lean` and `Papers/arxiv_2202_01283/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set

namespace Papers.arxiv_2202_01283

/-! ### 1. Low-Frequency Exponential-to-Polynomial Decay -/

private lemma two_mul_s_le_N_of_log_ineq {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {s : ℝ}
    (hs : 0 < s) (hlog : (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N) :
    2 * s ≤ (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [Nat.cast_ofNat, div_le_div_iff_of_pos_right hlog2] at hlog
    push_cast; linarith
  · have hN3' : 3 ≤ N := by omega
    rcases eq_or_lt_of_le hN3' with rfl | hN4
    · have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h89 : 3 * Real.log 2 < 2 * Real.log 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ← Real.log_pow, ← Real.log_pow]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      have hdiv : (3 : ℝ) / Real.log 3 < 2 / Real.log 2 := by
        rw [div_lt_div_iff₀ hlog3 hlog2]; linarith
      have hle : (s + (d : ℝ) + 1 / 2) / Real.log 2 < 2 / Real.log 2 := by
        calc (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ ((3 : ℕ) : ℝ) / Real.log 3 := by simpa using hlog
          _ = (3 : ℝ) / Real.log 3 := by norm_num
          _ < 2 / Real.log 2 := hdiv
      rw [div_lt_div_iff_of_pos_right hlog2] at hle
      push_cast; linarith
    · have h4N : 4 ≤ N := by omega
      have hlog4 : Real.log 4 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast h4N)
      have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlogN : 0 < Real.log (N : ℝ) := by linarith [hlog4_eq ▸ hlog4]
      have hdiv : (N : ℝ) / Real.log (N : ℝ) ≤ (N : ℝ) / (2 * Real.log 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) (hlog4_eq ▸ hlog4)
      have hle := hlog.trans hdiv
      rw [show (N : ℝ) / (2 * Real.log 2) = ((N : ℝ) / 2) / Real.log 2 by ring,
        div_le_div_iff_of_pos_right hlog2] at hle
      linarith

private lemma low_freq_decay_le {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s)
    (hlog : (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N) :
    ((N : ℝ) + 1) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ)) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hN0 : (0 : ℝ) < N := by positivity
  have h2N : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
  have hN_pow : ((N : ℝ) + 1) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (N : ℝ) ^ ((d : ℝ) / 2) :=
    (Real.rpow_le_rpow (by positivity) h2N (by positivity)).trans_eq
      (Real.mul_rpow zero_le_two hN0.le)
  have h2_le : (2 : ℝ) ^ (-(N : ℝ)) ≤ (N : ℝ) ^ (-(s + (d : ℝ) + 1 / 2)) := by
    have hmul := mul_le_mul_of_nonneg_right hlog (mul_pos hlog2 hlogN).le
    have h1 : (s + (d : ℝ) + 1 / 2) * Real.log (N : ℝ) ≤ (N : ℝ) * Real.log 2 := by
      calc (s + (d : ℝ) + 1 / 2) * Real.log (N : ℝ)
          = (s + (d : ℝ) + 1 / 2) / Real.log 2 * (Real.log 2 * Real.log (N : ℝ)) := by
            field_simp [hlog2.ne']
        _ ≤ (N : ℝ) / Real.log (N : ℝ) * (Real.log 2 * Real.log (N : ℝ)) := hmul
        _ = (N : ℝ) * Real.log 2 := by field_simp [hlogN.ne']
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hN0]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2sN : 2 * s ≤ (d : ℝ) * (N : ℝ) :=
    (two_mul_s_le_N_of_log_ineq hd hN hs hlog).trans
      (le_mul_of_one_le_left hN0.le (by exact_mod_cast hd))
  have hsqrt : (N : ℝ) ^ (-1 / 2 : ℝ) ≤ Real.sqrt ((d : ℝ) / (2 * s)) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div, div_le_div_iff₀ hN0 (by positivity)]; linarith
  calc ((N : ℝ) + 1) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ))
      ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (N : ℝ) ^ ((d : ℝ) / 2)) *
          (N : ℝ) ^ (-(s + (d : ℝ) + 1 / 2)) :=
        mul_le_mul hN_pow h2_le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * (N : ℝ) ^ (-s - (d : ℝ) / 2 - 1 / 2) := by
        rw [mul_assoc, ← Real.rpow_add hN0]; congr 2; ring
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (N : ℝ) ^ (-s - 1 / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith))
          (by positivity)
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * ((N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (-s)) := by
        rw [← Real.rpow_add hN0]; congr 2; ring
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) := by ring

/-! ### 2. High-Frequency Shell Summation and Uniform Tail Bound -/

private lemma nat_pow_sub_pow_le (a b d : ℕ) (hba : b ≤ a) :
    a ^ d - b ^ d ≤ d * (a - b) * a ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : b ^ d ≤ a ^ d := Nat.pow_le_pow_left hba d
    have hpow1 : b ^ (d + 1) ≤ a ^ (d + 1) := Nat.pow_le_pow_left hba (d + 1)
    have h1 : a ^ (d + 1) - b ^ (d + 1) = (a - b) * a ^ d + b * (a ^ d - b ^ d) := by
      zify [hba, hpow, hpow1]; ring
    have h2 : b * (a ^ d - b ^ d) ≤ a * (d * (a - b) * a ^ (d - 1)) :=
      Nat.mul_le_mul hba ih
    have h3 : a * (d * (a - b) * a ^ (d - 1)) ≤ d * (a - b) * a ^ d := by
      cases d with
      | zero => simp
      | succ d' =>
        simp only [Nat.add_sub_cancel]
        exact le_of_eq (calc a * ((d' + 1) * (a - b) * a ^ d')
            = (d' + 1) * (a - b) * (a ^ d' * a) := by ring
          _ = (d' + 1) * (a - b) * a ^ (d' + 1) := by rw [pow_succ])
    rw [h1, Nat.add_sub_cancel]
    calc (a - b) * a ^ d + b * (a ^ d - b ^ d)
        ≤ (a - b) * a ^ d + d * (a - b) * a ^ d := Nat.add_le_add_left (h2.trans h3) _
      _ = (d + 1) * (a - b) * a ^ d := by ring

private lemma card_modeBox_sdiff_le {d n : ℕ} (hn : 1 ≤ n) :
    ((PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1)))).card ≤
      2 * d * 3 ^ (d - 1) * n ^ (d - 1) := by
  have hsub := PeriodicBox.modeBox_mono (d := d) (by omega : 2 * (n - 1) ≤ 2 * n)
  rw [Finset.card_sdiff_of_subset hsub, PeriodicBox.card_modeBox, PeriodicBox.card_modeBox,
    Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
  have hle : 2 * (n - 1) + 1 ≤ 2 * n + 1 := by omega
  have hdiff : (2 * n + 1) - (2 * (n - 1) + 1) = 2 := by omega
  have h3n : (2 * n + 1) ^ (d - 1) ≤ (3 * n) ^ (d - 1) :=
    Nat.pow_le_pow_left (by omega) (d - 1)
  calc (2 * n + 1) ^ d - (2 * (n - 1) + 1) ^ d
      ≤ d * ((2 * n + 1) - (2 * (n - 1) + 1)) * (2 * n + 1) ^ (d - 1) :=
        nat_pow_sub_pow_le _ _ d hle
    _ = 2 * d * (2 * n + 1) ^ (d - 1) := by rw [hdiff]; ring
    _ ≤ 2 * d * (3 * n) ^ (d - 1) := Nat.mul_le_mul_left _ h3n
    _ = 2 * d * 3 ^ (d - 1) * n ^ (d - 1) := by rw [mul_pow]; ring

private lemma tail_one_dim_sum_le {k₀ N_top : ℕ} {N : ℕ} (hN : 2 ≤ N)
    {s : ℝ} (hs : 0 < s) (h2sN : 2 * s ≤ (N : ℝ))
    (hk₀ : (N : ℝ) / (2 * Real.exp 1 * Real.pi) < ((k₀ + 1 : ℕ) : ℝ)) :
    ∑ n ∈ Finset.Icc (k₀ + 1) N_top, (n : ℝ) ^ (-(2 * s + 1)) ≤
      (2 * Real.exp 1 * Real.pi + 1) / (2 * s) *
        (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hk1_pos : (0 : ℝ) < ((k₀ + 1 : ℕ) : ℝ) := by positivity
  have hinv_le : ((k₀ + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * Real.exp 1 * Real.pi / (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk₀.le (by positivity : 0 ≤ 2 * Real.exp 1 * Real.pi)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    rw [inv_eq_one_div, div_le_div_iff₀ hk1_pos hN_pos, one_mul]
    exact hmul
  have hk_rpow : ((k₀ + 1 : ℕ) : ℝ) ^ (-2 * s) ≤
      (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s) := by
    rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg hk1_pos.le, ← Real.inv_rpow hk1_pos.le]
    exact Real.rpow_le_rpow (by positivity) hinv_le (by positivity)
  have hfirst : ((k₀ + 1 : ℕ) : ℝ) ^ (-(2 * s + 1)) ≤
      (2 * Real.exp 1 * Real.pi) / (2 * s) * (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s) := by
    rw [show -(2 * s + 1) = (-2 * s) + (-1 : ℝ) by ring, Real.rpow_add hk1_pos, Real.rpow_neg_one]
    have h2 : ((k₀ + 1 : ℕ) : ℝ)⁻¹ ≤ (2 * Real.exp 1 * Real.pi) / (2 * s) :=
      hinv_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2sN)
    calc ((k₀ + 1 : ℕ) : ℝ) ^ (-2 * s) * ((k₀ + 1 : ℕ) : ℝ)⁻¹
        ≤ (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s) *
            ((2 * Real.exp 1 * Real.pi) / (2 * s)) :=
          mul_le_mul hk_rpow h2 (by positivity) (by positivity)
      _ = (2 * Real.exp 1 * Real.pi) / (2 * s) *
            (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s) := by ring
  by_cases hle : N_top < k₀ + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hsplit : Finset.Icc (k₀ + 1) N_top = insert (k₀ + 1) (Finset.Icc (k₀ + 2) N_top) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hrest : ∑ n ∈ Finset.Icc (k₀ + 2) N_top, (n : ℝ) ^ (-(2 * s + 1)) ≤
        (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s) / (2 * s) := by
      by_cases hle2 : N_top < k₀ + 2
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      · have hNtop : k₀ + 2 ≤ N_top := by omega
        set m := N_top - (k₀ + 1)
        have hIcc : Finset.Icc (k₀ + 2) N_top =
            (Finset.range m).image (fun j ↦ j + (k₀ + 2)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
          · intro ⟨h1, h2⟩; exact ⟨n - (k₀ + 2), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
        have hterm (j : ℕ) :
            (((j + (k₀ + 2) : ℕ) : ℝ) ^ (-(2 * s + 1))) ≤
              ∫ x in ((j + (k₀ + 1) : ℕ) : ℝ)..(((j + 1) + (k₀ + 1) : ℕ) : ℝ),
                x ^ (-(2 * s + 1)) := by
          have ha_pos : (0 : ℝ) < ((j + (k₀ + 1) : ℕ) : ℝ) := by positivity
          have hab : ((j + (k₀ + 1) : ℕ) : ℝ) ≤ (((j + 1) + (k₀ + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j + (k₀ + 1) ≤ (j + 1) + (k₀ + 1))
          have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(2 * s + 1))) volume
              ((j + (k₀ + 1) : ℕ) : ℝ) (((j + 1) + (k₀ + 1) : ℕ) : ℝ) :=
            intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 ↦ by
              rw [Set.uIcc_of_le hab] at h0; linarith [h0.1])
          have hconst : (((j + (k₀ + 2) : ℕ) : ℝ) ^ (-(2 * s + 1))) =
              ∫ _ in ((j + (k₀ + 1) : ℕ) : ℝ)..(((j + 1) + (k₀ + 1) : ℕ) : ℝ),
                (((j + (k₀ + 2) : ℕ) : ℝ) ^ (-(2 * s + 1))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hdiff : (((j + 1) + (k₀ + 1) : ℕ) : ℝ) - ((j + (k₀ + 1) : ℕ) : ℝ) = 1 := by
              push_cast; ring
            rw [hdiff, one_mul]
          rw [hconst]
          refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hi fun x hx ↦ ?_
          have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
          have hx_le : x ≤ ((j + (k₀ + 2) : ℕ) : ℝ) := hx.2.trans_eq (by push_cast; ring)
          exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith)
        have hsum_int : ∑ j ∈ Finset.range m,
            ∫ x in ((j + (k₀ + 1) : ℕ) : ℝ)..(((j + 1) + (k₀ + 1) : ℕ) : ℝ),
              x ^ (-(2 * s + 1)) =
            ∫ x in ((0 + (k₀ + 1) : ℕ) : ℝ)..((m + (k₀ + 1) : ℕ) : ℝ),
              x ^ (-(2 * s + 1)) :=
          intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
            intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 ↦ by
              have hab : ((j + (k₀ + 1) : ℕ) : ℝ) ≤ (((j + 1) + (k₀ + 1) : ℕ) : ℝ) := by
                exact_mod_cast (by omega : j + (k₀ + 1) ≤ (j + 1) + (k₀ + 1))
              rw [Set.uIcc_of_le hab] at h0
              linarith [(by positivity : (0 : ℝ) < ((j + (k₀ + 1) : ℕ) : ℝ)), h0.1])
        have heval : ∫ x in ((0 + (k₀ + 1) : ℕ) : ℝ)..((m + (k₀ + 1) : ℕ) : ℝ),
            x ^ (-(2 * s + 1)) =
            (((m + (k₀ + 1) : ℕ) : ℝ) ^ (-2 * s) - ((k₀ + 1 : ℕ) : ℝ) ^ (-2 * s)) / (-2 * s) := by
          rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
            have hab : ((0 + (k₀ + 1) : ℕ) : ℝ) ≤ ((m + (k₀ + 1) : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 + (k₀ + 1) ≤ m + (k₀ + 1))
            rw [Set.uIcc_of_le hab] at h0
            linarith [(by positivity : (0 : ℝ) < ((0 + (k₀ + 1) : ℕ) : ℝ)), h0.1]⟩)]
          rw [show -(2 * s + 1) + 1 = -2 * s by ring, Nat.zero_add]
        calc ∑ j ∈ Finset.range m, (((j + (k₀ + 2) : ℕ) : ℝ) ^ (-(2 * s + 1)))
            ≤ ∑ j ∈ Finset.range m,
                ∫ x in ((j + (k₀ + 1) : ℕ) : ℝ)..(((j + 1) + (k₀ + 1) : ℕ) : ℝ),
                  x ^ (-(2 * s + 1)) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (((m + (k₀ + 1) : ℕ) : ℝ) ^ (-2 * s) - ((k₀ + 1 : ℕ) : ℝ) ^ (-2 * s)) / (-2 * s) :=
              hsum_int.trans heval
          _ ≤ ((k₀ + 1 : ℕ) : ℝ) ^ (-2 * s) / (2 * s) := by
              rw [show ((((m + (k₀ + 1) : ℕ) : ℝ) ^ (-2 * s) - ((k₀ + 1 : ℕ) : ℝ) ^ (-2 * s)) /
                  (-2 * s)) = (((k₀ + 1 : ℕ) : ℝ) ^ (-2 * s) -
                    ((m + (k₀ + 1) : ℕ) : ℝ) ^ (-2 * s)) / (2 * s) by ring]
              exact div_le_div_of_nonneg_right
                (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) (by positivity)
          _ ≤ (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s) / (2 * s) :=
              div_le_div_of_nonneg_right hk_rpow (by positivity)
    rw [hsplit, Finset.sum_insert (by simp)]
    exact (add_le_add hfirst hrest).trans_eq (by ring)

private lemma high_freq_tail_tsum_le {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s)
    (hlog : (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N) :
    let M := 2 * Nat.floor ((N : ℝ) / (2 * Real.exp 1 * Real.pi))
    ∑' k : Fin d → ℤ, (if k ∈ PeriodicBox.modeBox d M then (0 : ℝ)
        else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2))) ≤
      (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(d : ℝ)) *
        (2 * Real.exp 1 * Real.pi + 1)) * (Real.exp s) ^ 2 * ((d : ℝ) / (2 * s)) *
        (N : ℝ) ^ (-2 * s) := by
  intro M
  set k₀ := Nat.floor ((N : ℝ) / (2 * Real.exp 1 * Real.pi))
  have hk₀_lt : (N : ℝ) / (2 * Real.exp 1 * Real.pi) < ((k₀ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have h2sN := two_mul_s_le_N_of_log_ineq hd hN hs hlog
  have hN_pos : (0 : ℝ) < N := by positivity
  set C_sh : ℝ := 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(d : ℝ)) *
    (2 * Real.exp 1 * Real.pi + 1)
  have hbound : ∀ F : Finset (Fin d → ℤ),
      ∑ k ∈ F, (if k ∈ PeriodicBox.modeBox d M then (0 : ℝ)
        else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2))) ≤
      C_sh * (Real.exp s) ^ 2 * ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-2 * s) := fun F ↦ by
    set N_top := max (k₀ + 1) (F.sup fun k ↦ Finset.univ.sup fun j : Fin d ↦ (k j).natAbs)
    have hF_sub : F.filter (fun k ↦ k ∉ PeriodicBox.modeBox d M) ⊆
        (PeriodicBox.modeBox d (2 * N_top)) \ (PeriodicBox.modeBox d (2 * k₀)) := fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      refine Finset.mem_sdiff.mpr ⟨PeriodicBox.mem_modeBox.mpr fun j ↦ ?_, hk.2⟩
      rw [Nat.mul_div_cancel_left _ two_pos]
      have h1 : (k j).natAbs ≤ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs :=
        Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ j)
      have h2 : (Finset.univ.sup fun i : Fin d ↦ (k i).natAbs) ≤ N_top :=
        (Finset.le_sup (f := fun k' : Fin d → ℤ ↦ Finset.univ.sup fun i : Fin d ↦ (k' i).natAbs)
          hk.1).trans (le_max_right _ _)
      rw [← Int.natCast_natAbs]; exact_mod_cast h1.trans h2
    have hsum_le1 : ∑ k ∈ F, (if k ∈ PeriodicBox.modeBox d M then (0 : ℝ)
        else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2))) ≤
        ∑ k ∈ (PeriodicBox.modeBox d (2 * N_top)) \ (PeriodicBox.modeBox d (2 * k₀)),
          (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)) := by
      have hite : (fun k : Fin d → ℤ ↦ if k ∈ PeriodicBox.modeBox d M then (0 : ℝ)
          else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2))) =
          fun k ↦ if k ∉ PeriodicBox.modeBox d M then
            (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)) else 0 :=
        funext fun k ↦ by split_ifs <;> simp_all
      rw [hite, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun k _ _ ↦
        Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]) _
    have hsdiff_eq : (PeriodicBox.modeBox d (2 * N_top)) \ (PeriodicBox.modeBox d (2 * k₀)) =
        (Finset.Icc (k₀ + 1) N_top).biUnion
          (fun n ↦ (PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1)))) := by
      ext k; simp only [Finset.mem_sdiff, PeriodicBox.mem_modeBox, Finset.mem_biUnion,
        Finset.mem_Icc, Nat.mul_div_cancel_left _ two_pos, not_forall, not_le]
      constructor
      · rintro ⟨hk_top, j₀, hj₀⟩
        set m := Finset.univ.sup fun j : Fin d ↦ (k j).natAbs
        have hlt_j₀ : (k₀ : ℤ) < ((k j₀).natAbs : ℤ) := by
          rw [Int.natCast_natAbs]; exact hj₀
        have hm_ge : k₀ + 1 ≤ m := by
          have : (k j₀).natAbs ≤ m := Finset.le_sup (f := fun j ↦ (k j).natAbs) (Finset.mem_univ _)
          omega
        have hm_le : m ≤ N_top := Finset.sup_le fun j _ ↦ by
          have h := hk_top j; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
        refine ⟨m, ⟨hm_ge, hm_le⟩, fun j ↦ ?_, ?_⟩
        · rw [← Int.natCast_natAbs]
          exact_mod_cast Finset.le_sup (f := fun i ↦ (k i).natAbs) (Finset.mem_univ j)
        · obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup Finset.univ
            ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ (k j).natAbs)
          refine ⟨j₁, ?_⟩
          have habs : |k j₁| = (m : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hj₁.symm
          omega
      · rintro ⟨n, ⟨hn1, hn2⟩, hle_n, j₀, hj₀⟩
        exact ⟨fun j ↦ (hle_n j).trans (by exact_mod_cast hn2), j₀, by omega⟩
    have hdisj : ((Finset.Icc (k₀ + 1) N_top) : Set ℕ).PairwiseDisjoint
        (fun n ↦ (PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1)))) := by
      intro n₁ _ n₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_sdiff, PeriodicBox.mem_modeBox, Nat.mul_div_cancel_left _ two_pos,
        not_forall, not_le] at hk₁ hk₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨j, hj⟩ := hk₂.2; have := hk₁.1 j; omega
      · obtain ⟨j, hj⟩ := hk₁.2; have := hk₂.1 j; omega
    have hshell (n : ℕ) (hn : n ∈ Finset.Icc (k₀ + 1) N_top) :
        ∑ k ∈ (PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1))),
          (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)) ≤
        (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(2 * s + (d : ℝ)))) *
          (n : ℝ) ^ (-(2 * s + 1)) := by
      have hn1 : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
      have hn_pos : (0 : ℝ) < n := by positivity
      have hterm : ∀ k ∈ (PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1))),
          (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)) ≤
          (2 * Real.pi * (n : ℝ)) ^ (-(2 * s + (d : ℝ))) := fun k hk ↦ by
        rw [Finset.mem_sdiff, PeriodicBox.mem_modeBox, PeriodicBox.mem_modeBox,
          Nat.mul_div_cancel_left _ two_pos] at hk
        push Not at hk; obtain ⟨j, hj⟩ := hk.2
        have hnj : (n : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast (by omega : (n : ℤ) ≤ |k j|)
        have hfr : (2 * Real.pi * (n : ℝ)) ^ 2 ≤ PeriodicBox.freqSq (unitLen d) k := by
          have h1 : 2 * Real.pi * (n : ℝ) ≤ |PeriodicBox.freq (unitLen d) k j| := by
            rw [PeriodicBox.freq_of_pos (by simp : (0 : ℝ) < unitLen d j), unitLen_apply, div_one,
              abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
            exact mul_le_mul_of_nonneg_left hnj (by positivity)
          calc (2 * Real.pi * (n : ℝ)) ^ 2 ≤ PeriodicBox.freq (unitLen d) k j ^ 2 := by
                rw [← sq_abs (PeriodicBox.freq (unitLen d) k j)]
                exact pow_le_pow_left₀ (by positivity) h1 2
            _ ≤ PeriodicBox.freqSq (unitLen d) k := by
                rw [PeriodicBox.freqSq_def]
                exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        have hbase : 0 < (2 * Real.pi * (n : ℝ)) ^ 2 := by positivity
        refine (Real.rpow_le_rpow_of_nonpos hbase (by linarith)
          (neg_nonpos.mpr (by positivity))).trans_eq ?_
        rw [← Real.rpow_natCast (2 * Real.pi * (n : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have hcard := card_modeBox_sdiff_le (d := d) hn1
      calc ∑ k ∈ (PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1))),
            (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2))
          ≤ ∑ _k ∈ (PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1))),
              (2 * Real.pi * (n : ℝ)) ^ (-(2 * s + (d : ℝ))) := Finset.sum_le_sum hterm
        _ = (((PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1)))).card : ℝ) *
              (2 * Real.pi * (n : ℝ)) ^ (-(2 * s + (d : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * d * 3 ^ (d - 1) * n ^ (d - 1) : ℕ) : ℝ) *
              ((2 * Real.pi) ^ (-(2 * s + (d : ℝ))) * (n : ℝ) ^ (-(2 * s + (d : ℝ)))) := by
            rw [← Real.mul_rpow (by positivity) hn_pos.le]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(2 * s + (d : ℝ)))) *
              ((n : ℝ) ^ ((d - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(2 * s + (d : ℝ)))) := by
            push_cast; rw [← Real.rpow_natCast (n : ℝ) (d - 1)]; ring
        _ = (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(2 * s + (d : ℝ)))) *
              (n : ℝ) ^ (-(2 * s + 1)) := by
            rw [← Real.rpow_add hn_pos, Nat.cast_sub hd, Nat.cast_one]
            congr 2; ring
    have hsum_eq : ∑ k ∈ (PeriodicBox.modeBox d (2 * N_top)) \ (PeriodicBox.modeBox d (2 * k₀)),
          (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)) =
        ∑ n ∈ Finset.Icc (k₀ + 1) N_top,
          ∑ k ∈ (PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1))),
            (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)) := by
      rw [hsdiff_eq, Finset.sum_biUnion hdisj]
    have h1d := tail_one_dim_sum_le (N_top := N_top) hN hs h2sN hk₀_lt
    have h1d' := mul_le_mul_of_nonneg_left h1d
      (by positivity : 0 ≤ 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(2 * s + (d : ℝ))))
    have hexp_eq : (2 * Real.pi) ^ (-(2 * s + (d : ℝ))) *
        (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s) =
        (2 * Real.pi) ^ (-(d : ℝ)) * (Real.exp s) ^ 2 * (N : ℝ) ^ (-2 * s) := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hexp_sq : (Real.exp 1) ^ (2 * s) = (Real.exp s) ^ 2 := by
        calc (Real.exp 1) ^ (2 * s) = Real.exp (2 * s) := Real.exp_one_rpow (2 * s)
          _ = Real.exp (s + s) := by ring_nf
          _ = (Real.exp s) ^ 2 := by rw [Real.exp_add, ← sq]
      have hexp2s : (2 * Real.exp 1 * Real.pi) ^ (2 * s) =
          (2 * Real.pi) ^ (2 * s) * (Real.exp s) ^ 2 := by
        rw [show 2 * Real.exp 1 * Real.pi = (2 * Real.pi) * Real.exp 1 by ring,
          Real.mul_rpow (by positivity) (Real.exp_pos 1).le, hexp_sq]
      rw [show -(2 * s + (d : ℝ)) = -(d : ℝ) + (-(2 * s)) by ring, Real.rpow_add h2pi,
        Real.div_rpow (by positivity) hN_pos.le, hexp2s]
      calc (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(2 * s)) *
            ((2 * Real.pi) ^ (2 * s) * (Real.exp s) ^ 2 / (N : ℝ) ^ (2 * s))
          = (2 * Real.pi) ^ (-(d : ℝ)) *
              ((2 * Real.pi) ^ (-(2 * s)) * (2 * Real.pi) ^ (2 * s)) *
              (Real.exp s) ^ 2 * ((N : ℝ) ^ (2 * s))⁻¹ := by ring
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * (Real.exp s) ^ 2 * (N : ℝ) ^ (-2 * s) := by
            rw [← Real.rpow_add h2pi, neg_add_cancel, Real.rpow_zero, mul_one,
              ← Real.rpow_neg hN_pos.le, show -(2 * s) = -2 * s by ring]
    have h1_le_d : (1 : ℝ) / (2 * s) ≤ (d : ℝ) / (2 * s) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    calc ∑ k ∈ F, (if k ∈ PeriodicBox.modeBox d M then (0 : ℝ)
            else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)))
        ≤ ∑ k ∈ (PeriodicBox.modeBox d (2 * N_top)) \ (PeriodicBox.modeBox d (2 * k₀)),
            (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)) := hsum_le1
      _ = ∑ n ∈ Finset.Icc (k₀ + 1) N_top,
            ∑ k ∈ (PeriodicBox.modeBox d (2 * n)) \ (PeriodicBox.modeBox d (2 * (n - 1))),
              (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)) := hsum_eq
      _ ≤ ∑ n ∈ Finset.Icc (k₀ + 1) N_top,
            (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(2 * s + (d : ℝ)))) *
              (n : ℝ) ^ (-(2 * s + 1)) := Finset.sum_le_sum hshell
      _ = (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(2 * s + (d : ℝ)))) *
            ∑ n ∈ Finset.Icc (k₀ + 1) N_top, (n : ℝ) ^ (-(2 * s + 1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(2 * s + (d : ℝ)))) *
            ((2 * Real.exp 1 * Real.pi + 1) / (2 * s) *
              (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s)) := h1d'
      _ = (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(d : ℝ)) *
            (2 * Real.exp 1 * Real.pi + 1)) * (Real.exp s) ^ 2 * (1 / (2 * s)) *
            (N : ℝ) ^ (-2 * s) := by
          rw [show (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(2 * s + (d : ℝ)))) *
              ((2 * Real.exp 1 * Real.pi + 1) / (2 * s) *
                (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s)) =
              (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.exp 1 * Real.pi + 1)) * (1 / (2 * s)) *
              ((2 * Real.pi) ^ (-(2 * s + (d : ℝ))) *
                (2 * Real.exp 1 * Real.pi / (N : ℝ)) ^ (2 * s)) by ring, hexp_eq]
          ring
      _ ≤ C_sh * (Real.exp s) ^ 2 * ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-2 * s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_d (by positivity))
            (by positivity)
  exact Real.tsum_le_of_sum_le
    (f := fun k : Fin d → ℤ ↦ if k ∈ PeriodicBox.modeBox d M then (0 : ℝ)
      else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-(s + (d : ℝ) / 2)))
    (fun k ↦ by
      dsimp only; split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]) _)
    hbound

/-- Unit volume of `[0, 1]^d` via `PeriodicBox.boxVol`. -/
lemma boxVol_unitLen (d : ℕ) : PeriodicBox.boxVol (unitLen d) = 1 := by
  rw [PeriodicBox.boxVol_eq_prod (L := unitLen d) fun _ ↦ by simp]
  exact Finset.prod_eq_one fun _ _ ↦ unitLen_apply d _

/-- Uniform bound on the high-frequency Sobolev tail `u_high = u - PeriodicBox.proj ... M u`
over `ℝ^d` (`d ≥ 1`, `N ≥ 2`). -/
lemma high_freq_eval_le {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s)
    (hlog : (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N)
    (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2)) (x : Fin d → ℝ) :
    let M := 2 * Nat.floor ((N : ℝ) / (2 * Real.exp 1 * Real.pi))
    let u_high := u - PeriodicBox.proj (unitLen d) (s + (d : ℝ) / 2) M u
    |realBoxEval u_high x| ≤
      Real.sqrt (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(d : ℝ)) *
          (2 * Real.exp 1 * Real.pi + 1)) *
        Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by
  intro M u_high
  let r : ℝ := s + (d : ℝ) / 2
  have hr : (d : ℝ) / 2 < r := by dsimp [r]; linarith
  have heval : |realBoxEval u_high x| ≤ ∑' k : Fin d → ℤ, ‖u_high.coeff k‖ := by
    rw [realBoxEval_def]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hhas := PeriodicBox.hasSum_eval (zeroVec d) (unitLen d) hr (toUnitBox u_high) x
    have hsum : Summable fun k : Fin d → ℤ ↦ ‖u_high.coeff k‖ := by
      simpa using PeriodicBox.summable_norm_coeff hr (toUnitBox u_high)
    rw [← hhas.tsum_eq]
    refine (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ by rw [norm_mul, toUnitBox_coeff, PeriodicBox.norm_boxChar, mul_one])).trans_eq ?_
    congr 1; ext k; rw [norm_mul, toUnitBox_coeff, PeriodicBox.norm_boxChar, mul_one]
  let a : (Fin d → ℤ) → ℝ := fun k ↦ if k ∈ PeriodicBox.modeBox d M then 0
    else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-r / 2)
  let b : (Fin d → ℤ) → ℝ := fun k ↦
    (1 + PeriodicBox.freqSq (unitLen d) k) ^ (r / 2) * ‖u_high.coeff k‖
  have ha_sq : (fun k ↦ a k ^ 2) = fun k ↦ if k ∈ PeriodicBox.modeBox d M then 0
      else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-r) := by
    ext k; dsimp [a]; split_ifs
    · simp
    · rw [← Real.rpow_natCast (_ ^ (-r / 2)) 2, ← Real.rpow_mul
        (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k])]
      congr 1; push_cast; ring
  have ha_summ : Summable fun k ↦ a k ^ 2 := by
    rw [ha_sq]
    refine (PeriodicBox.summable_inv_one_add_freqSq_rpow (unitLen d) hr).of_nonneg_of_le
      (fun k ↦ by
        by_cases hk : k ∈ PeriodicBox.modeBox d M
        · simp only [hk, ↓reduceIte, le_rfl]
        · simp only [hk, ↓reduceIte]
          exact Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]) _)
      (fun k ↦ by
        by_cases hk : k ∈ PeriodicBox.modeBox d M
        · simp only [hk, ↓reduceIte]
          exact Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]) _
        · simp only [hk, ↓reduceIte, le_rfl])
  have hb_sq : (fun k ↦ b k ^ 2) = fun k ↦
      (1 + PeriodicBox.freqSq (unitLen d) k) ^ (s + (d : ℝ) / 2) * ‖u_high.coeff k‖ ^ 2 := by
    ext k; dsimp only [b, r]
    rw [mul_pow, ← Real.rpow_natCast ((1 + PeriodicBox.freqSq (unitLen d) k) ^ _) 2,
      ← Real.rpow_mul (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k])]
    congr 2; push_cast; ring
  have hb_summ : Summable fun k ↦ b k ^ 2 := by
    have hnorm_u := (PeriodicBox.hasSum_norm_sq u_high).summable
    rw [boxVol_unitLen] at hnorm_u
    rw [hb_sq]; simpa only [one_mul] using hnorm_u
  have htsum_b : ∑' k, b k ^ 2 ≤ ‖u‖ ^ 2 := by
    calc (∑' k, b k ^ 2)
        = ∑' k, (1 + PeriodicBox.freqSq (unitLen d) k) ^ (s + (d : ℝ) / 2) *
            ‖u_high.coeff k‖ ^ 2 := by rw [hb_sq]
      _ = ‖u_high‖ ^ 2 := by
          rw [PeriodicBox.norm_sq_eq_tsum u_high, boxVol_unitLen, one_mul]
      _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PeriodicBox.norm_sub_proj_le _ _ _ _) 2
  have hcs : ∑' k : Fin d → ℤ, ‖u_high.coeff k‖ ≤
      Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := by
    have hcoeff_eq : (fun k : Fin d → ℤ ↦ ‖u_high.coeff k‖) = fun k ↦ a k * b k := by
      ext k; dsimp [a, b, u_high]
      rw [PeriodicBox.sub_coeff, PeriodicBox.proj_coeff]
      split_ifs
      · simp
      · have hpos : 0 < 1 + PeriodicBox.freqSq (unitLen d) k := by
          linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]
        rw [← mul_assoc, ← Real.rpow_add hpos, show -r / 2 + r / 2 = 0 by ring, Real.rpow_zero,
          one_mul]
    rw [hcoeff_eq]
    refine Real.tsum_le_of_sum_le (f := fun k : Fin d → ℤ ↦ a k * b k) ?_ ?_
    · intro k
      refine mul_nonneg ?_ (mul_nonneg
        (Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]) _)
        (norm_nonneg _))
      dsimp [a]; split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]) _
    · intro F
      have hfin := Finset.sum_mul_sq_le_sq_mul_sq F a b
      have hFa : ∑ k ∈ F, a k ^ 2 ≤ ∑' k, a k ^ 2 :=
        ha_summ.sum_le_tsum F fun k _ ↦ sq_nonneg _
      have hFb : ∑ k ∈ F, b k ^ 2 ≤ ∑' k, b k ^ 2 :=
        hb_summ.sum_le_tsum F fun k _ ↦ sq_nonneg _
      have hsq : (∑ k ∈ F, a k * b k) ^ 2 ≤
          (Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
        exact hfin.trans (mul_le_mul hFa hFb (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (tsum_nonneg fun _ ↦ sq_nonneg _))
      exact le_of_sq_le_sq hsq (by positivity)
  have htail := high_freq_tail_tsum_le hd hN hs hlog
  change (∑' k : Fin d → ℤ, if k ∈ PeriodicBox.modeBox d M then (0 : ℝ)
      else (1 + PeriodicBox.freqSq (unitLen d) k) ^ (-r)) ≤ _ at htail
  rw [← ha_sq] at htail
  have hsq_tail := Real.sqrt_le_sqrt htail
  have hsq_b : Real.sqrt (∑' k, b k ^ 2) ≤ ‖u‖ :=
    (Real.sqrt_le_sqrt htsum_b).trans_eq (Real.sqrt_sq (norm_nonneg u))
  have hrhs_eq : Real.sqrt ((2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(d : ℝ)) *
      (2 * Real.exp 1 * Real.pi + 1)) * (Real.exp s) ^ 2 * ((d : ℝ) / (2 * s)) *
      (N : ℝ) ^ (-2 * s)) =
      Real.sqrt (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(d : ℝ)) *
        (2 * Real.exp 1 * Real.pi + 1)) * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
        (N : ℝ) ^ (-s) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos s).le,
      show -2 * s = (-s) * 2 by ring, Real.rpow_mul (by positivity),
      show ((N : ℝ) ^ (-s)) ^ (2 : ℝ) = ((N : ℝ) ^ (-s)) ^ (2 : ℕ) by norm_cast,
      Real.sqrt_sq (by positivity)]
  calc |realBoxEval u_high x|
      ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := heval.trans hcs
    _ ≤ (Real.sqrt (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi) ^ (-(d : ℝ)) *
            (2 * Real.exp 1 * Real.pi + 1)) * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
          (N : ℝ) ^ (-s)) * ‖u‖ :=
        mul_le_mul (hsq_tail.trans_eq hrhs_eq) hsq_b (Real.sqrt_nonneg _) (by positivity)

/-- Uniform Jacobi projection error bound on `[0, 1]^d` for the low-frequency projection
`u_low = PeriodicBox.proj ... M u` (`d ≥ 1`, `N ≥ 2`). -/
lemma low_freq_eval_sub_proj_le {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {α : ℝ}
    (hα : -1 / 2 ≤ α) {s : ℝ} (hs : 0 < s)
    (hlog : (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N)
    (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2))
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    let M := 2 * Nat.floor ((N : ℝ) / (2 * Real.exp 1 * Real.pi))
    let u_low := PeriodicBox.proj (unitLen d) (s + (d : ℝ) / 2) M u
    |realBoxEval u_low x - jacobiProj d α N (realBoxEval u_low) x| ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) * (1 + lowFreqTailConst α) ^ d *
        lowFreqTailConst α) * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by
  intro M u_low
  have hα_gt : -1 < α := by linarith
  set k₀ := Nat.floor ((N : ℝ) / (2 * Real.exp 1 * Real.pi))
  have hM_div : M / 2 = k₀ := Nat.mul_div_cancel_left _ two_pos
  have hk_bound : ∀ k ∈ PeriodicBox.modeBox d M, ∀ j : Fin d,
      |(k j : ℝ)| ≤ (N : ℝ) / (2 * Real.exp 1 * Real.pi) := fun k hk j ↦ by
    have hmem := PeriodicBox.mem_modeBox.mp hk j
    rw [hM_div] at hmem
    have hk₀_le : (k₀ : ℝ) ≤ (N : ℝ) / (2 * Real.exp 1 * Real.pi) :=
      Nat.floor_le (by positivity)
    exact (by exact_mod_cast hmem : |(k j : ℝ)| ≤ (k₀ : ℝ)).trans hk₀_le
  have heval_sum : realBoxEval u_low = fun y ↦ ∑ k ∈ PeriodicBox.modeBox d M,
      (u.coeff k * PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re := by
    ext y
    have hto : toUnitBox u_low = PeriodicBox.projLift (fun j ↦ unitLen d j - zeroVec d j)
        (s + (d : ℝ) / 2) (s + (d : ℝ) / 2) M (toUnitBox u) := by
      rw [PeriodicBox.projLift_same]
      ext k
      simp [toUnitBox_coeff, u_low, PeriodicBox.proj_coeff]
    rw [realBoxEval_def, hto, PeriodicBox.eval_projLift, Complex.re_sum]
    simp_rw [toUnitBox_coeff]
  have hcont : ∀ k ∈ PeriodicBox.modeBox d M, ContinuousOn
      (fun y ↦ (u.coeff k * PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) (unitCube d) :=
    fun k _ ↦ (Complex.continuous_re.comp (continuous_const.mul
      (PeriodicBox.continuous_boxChar (zeroVec d) (unitLen d) k))).continuousOn
  rw [heval_sum, jacobiProj_finset_sum hα_gt N (PeriodicBox.modeBox d M) _ hcont x,
    ← Finset.sum_sub_distrib]
  have htri : |∑ k ∈ PeriodicBox.modeBox d M,
      ((u.coeff k * PeriodicBox.boxChar (zeroVec d) (unitLen d) k x).re -
        jacobiProj d α N
          (fun y ↦ (u.coeff k * PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) x)| ≤
      ∑ k ∈ PeriodicBox.modeBox d M, ‖u.coeff k‖ *
        ((d : ℝ) * (1 + lowFreqTailConst α) ^ d * lowFreqTailConst α * (2 : ℝ) ^ (-(N : ℝ))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦
      abs_boxChar_mul_sub_jacobiProj_le hα (by omega : 1 ≤ N) (u.coeff k) (hk_bound k hk) hx)
  rw [← Finset.sum_mul] at htri
  have hcs_sq : (∑ k ∈ PeriodicBox.modeBox d M, ‖u.coeff k‖) ^ 2 ≤
      ((PeriodicBox.modeBox d M).card : ℝ) * ∑ k ∈ PeriodicBox.modeBox d M, ‖u.coeff k‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (PeriodicBox.modeBox d M) (fun _ ↦ (1 : ℝ))
      (fun k ↦ ‖u.coeff k‖)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hcard_le : ((PeriodicBox.modeBox d M).card : ℝ) ≤ ((N : ℝ) + 1) ^ d := by
    rw [PeriodicBox.card_modeBox, hM_div]
    have h2k : (2 * k₀ : ℝ) ≤ (N : ℝ) := by
      have hk₀_le : (k₀ : ℝ) ≤ (N : ℝ) / (2 * Real.exp 1 * Real.pi) :=
        Nat.floor_le (by positivity)
      have h1 : 1 ≤ Real.exp 1 * Real.pi := by
        nlinarith [Real.add_one_le_exp (1 : ℝ), Real.pi_gt_d2]
      calc (2 : ℝ) * (k₀ : ℝ) ≤ 2 * ((N : ℝ) / (2 * Real.exp 1 * Real.pi)) := by linarith
        _ = (N : ℝ) / (Real.exp 1 * Real.pi) := by ring
        _ ≤ (N : ℝ) := div_le_self (by positivity) h1
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hnorm_sum_le : ∑ k ∈ PeriodicBox.modeBox d M, ‖u.coeff k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hpos_r : (0 : ℝ) ≤ s + (d : ℝ) / 2 := by positivity
    have hterm : ∀ k : Fin d → ℤ,
        ‖u.coeff k‖ ^ 2 ≤ (1 + PeriodicBox.freqSq (unitLen d) k) ^ (s + (d : ℝ) / 2) *
          ‖u.coeff k‖ ^ 2 := fun k ↦
      le_mul_of_one_le_left (sq_nonneg _)
        (Real.one_le_rpow (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]) hpos_r)
    have hsumm : Summable fun k : Fin d → ℤ ↦
        (1 + PeriodicBox.freqSq (unitLen d) k) ^ (s + (d : ℝ) / 2) * ‖u.coeff k‖ ^ 2 := by
      simpa [boxVol_unitLen] using (PeriodicBox.hasSum_norm_sq u).summable
    calc ∑ k ∈ PeriodicBox.modeBox d M, ‖u.coeff k‖ ^ 2
        ≤ ∑ k ∈ PeriodicBox.modeBox d M,
            (1 + PeriodicBox.freqSq (unitLen d) k) ^ (s + (d : ℝ) / 2) * ‖u.coeff k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ ≤ ∑' k, (1 + PeriodicBox.freqSq (unitLen d) k) ^ (s + (d : ℝ) / 2) * ‖u.coeff k‖ ^ 2 :=
          hsumm.sum_le_tsum _ fun k _ ↦ mul_nonneg (Real.rpow_nonneg
            (by linarith [PeriodicBox.freqSq_nonneg (unitLen d) k]) _) (sq_nonneg _)
      _ = ‖u‖ ^ 2 := by rw [PeriodicBox.norm_sq_eq_tsum u, boxVol_unitLen, one_mul]
  have hsum_le : ∑ k ∈ PeriodicBox.modeBox d M, ‖u.coeff k‖ ≤
      ((N : ℝ) + 1) ^ ((d : ℝ) / 2) * ‖u‖ := by
    have hsq : (∑ k ∈ PeriodicBox.modeBox d M, ‖u.coeff k‖) ^ 2 ≤
        (((N : ℝ) + 1) ^ ((d : ℝ) / 2) * ‖u‖) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (((N : ℝ) + 1) ^ ((d : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity), show ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact hcs_sq.trans (mul_le_mul hcard_le hnorm_sum_le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    exact le_of_sq_le_sq hsq (by positivity)
  have hdec := low_freq_decay_le hd hN hs hlog
  calc _ ≤ (((N : ℝ) + 1) ^ ((d : ℝ) / 2) * ‖u‖) *
          ((d : ℝ) * (1 + lowFreqTailConst α) ^ d * lowFreqTailConst α * (2 : ℝ) ^ (-(N : ℝ))) :=
        htri.trans (mul_le_mul_of_nonneg_right hsum_le (by positivity [lowFreqTailConst_nonneg α]))
    _ = (((N : ℝ) + 1) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ))) *
          ((d : ℝ) * (1 + lowFreqTailConst α) ^ d * lowFreqTailConst α) * ‖u‖ := by ring
    _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s)) *
          ((d : ℝ) * (1 + lowFreqTailConst α) ^ d * lowFreqTailConst α) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdec
          (by positivity [lowFreqTailConst_nonneg α])) (norm_nonneg u)
    _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) * (1 + lowFreqTailConst α) ^ d *
          lowFreqTailConst α) * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by ring

end Papers.arxiv_2202_01283
