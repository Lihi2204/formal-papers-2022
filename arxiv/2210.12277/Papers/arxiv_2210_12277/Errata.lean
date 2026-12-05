module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Jiang, Jason Xu, "The Stochastic
   Proximal Distance Algorithm", arXiv:2210.12277 (v1), https://arxiv.org/abs/2210.12277.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12277.Recurrence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexample to `main.tex` Lemma `\label{lemma_toulis}` (`arXiv:2210.12277v1`)

This module constructs a concrete counterexample disproving Lemma `\label{lemma_toulis}` as stated
in `main.tex` (lines 755–768).

## Mathematical context

In `main.tex` lines 755–768, Lemma `\label{lemma_toulis}` claims that for `a_n = a_1 n^{-\alpha}`,
`b_n = b_1 n^{-\beta}` with `\alpha > \beta`, `a_1, b_1, \beta > 0`, and `1 < \alpha < 1 + \beta`,
any positive sequence `y_n > 0` satisfying `y_n \le (1 + b_n)^{-1} y_{n-1} + a_n` obeys
`y_n \le 2 \frac{a_1 (1 + b_1)}{b_1} n^{-(\alpha - \beta)} + \exp(-\log(1 + b_1)\phi_\beta(n))
(y_0 + (1 + b_1)^{n_0} A)` for any positive integer `n_0` with `\delta_{n_0} < 1`.

In the harmonic regime `\beta = 1` with `0 < b_1 < \alpha - 1`, the true asymptotic leading term
of the recurrence is `\frac{a_1}{b_1 - (\alpha - 1)} n^{-(\alpha - 1)}`, whose coefficient blows up
as `b_1 \downarrow \alpha - 1` and strictly exceeds `2 \frac{a_1 (1 + b_1)}{b_1}` whenever
`b_1 < \frac{2(\alpha - 1)}{1 + 2(\alpha - 1)}`. Taking `\alpha = 6/5`, `\beta = 1`, `a_1 = 1`,
`b_1 = 1/4`, `n_0 = 10`, and `y_0 = 1` satisfies `\delta_{10} < 1` while yielding asymptotic
coefficient `20 > 10`. See `Papers.«arxiv-2210.12277».toulis_rec_bound_subharmonic` and
`Papers.«arxiv-2210.12277».toulis_rec_bound_harmonic` in `Recurrence.lean` for the sharp repairs.

## Main declarations

* `Papers.«arxiv-2210.12277».exists_counterexample_lemma_toulis`: existence of parameters and a
  strictly positive sequence satisfying all hypotheses of `main.tex` Lemma `\label{lemma_toulis}`
  for which the claimed upper bound fails strictly at some `k ≥ 1`.
-/

public section

open Filter Real
open scoped Topology

namespace Papers.arxiv_2210_12277

section CounterexampleLemmaToulis

/-- Exact equality realization of the polynomial-stepsize recurrence at
`α = 6 / 5`, `β = 1`, `a₁ = 1`, `b₁ = 1 / 4`, and `y 0 = 1`. -/
private noncomputable def counterexampleSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      (1 + (1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ))⁻¹ * counterexampleSeq k +
        1 * ((k + 1 : ℕ) : ℝ) ^ (-(6 / 5 : ℝ))

private lemma counterexampleSeq_pos (k : ℕ) : 0 < counterexampleSeq k := by
  induction k with
  | zero =>
    rw [counterexampleSeq]
    exact zero_lt_one
  | succ k ih =>
    rw [counterexampleSeq]
    positivity

private lemma counterexample_toulisDelta_lt_one :
    toulisDelta (6 / 5) 1 (1 / 4) 10 < 1 := by
  rw [toulisDelta_def]
  have hsub : ((10 - 1 : ℕ) : ℝ) = 9 := by norm_num
  have hexp : -(6 / 5 - (1 : ℝ)) = -(1 / 5 : ℝ) := by norm_num
  rw [hsub, hexp]
  have h44 : (44 / 45 : ℝ) ≤ (9 / 10 : ℝ) ^ (1 / 5 : ℝ) := by
    have hpow : ((44 / 45 : ℝ) ^ (5 : ℝ)) ≤ 9 / 10 := by norm_num
    calc (44 / 45 : ℝ) = ((44 / 45 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (9 / 10 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hfac : (10 : ℝ) ^ (-(1 / 5 : ℝ)) =
      (9 : ℝ) ^ (-(1 / 5 : ℝ)) * (9 / 10 : ℝ) ^ (1 / 5 : ℝ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num)]
    have h9ne : (9 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [h9ne]
  have hdiff : (9 : ℝ) ^ (-(1 / 5 : ℝ)) - (10 : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (9 : ℝ) ^ (-(1 / 5 : ℝ)) * (1 / 45) := by
    rw [hfac]
    have h9nn : 0 ≤ (9 : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    nlinarith
  have hprod : (10 : ℝ) ^ (6 / 5 : ℝ) / (1 / 4) *
      ((9 : ℝ) ^ (-(1 / 5 : ℝ)) - (10 : ℝ) ^ (-(1 / 5 : ℝ))) ≤
      (4 / 5 : ℝ) * (10 / 9 : ℝ) ^ (6 / 5 : ℝ) := by
    calc (10 : ℝ) ^ (6 / 5 : ℝ) / (1 / 4) *
          ((9 : ℝ) ^ (-(1 / 5 : ℝ)) - (10 : ℝ) ^ (-(1 / 5 : ℝ)))
        ≤ (10 : ℝ) ^ (6 / 5 : ℝ) / (1 / 4) * ((9 : ℝ) ^ (-(1 / 5 : ℝ)) * (1 / 45)) := by
          gcongr
      _ = (4 / 5 : ℝ) * ((10 : ℝ) ^ (6 / 5 : ℝ) * ((9 : ℝ) ^ (-(1 / 5 : ℝ)) * (9 : ℝ)⁻¹)) := by
          ring
      _ = (4 / 5 : ℝ) * ((10 : ℝ) ^ (6 / 5 : ℝ) * (9 : ℝ) ^ (-(6 / 5 : ℝ))) := by
          congr 2
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]
          norm_num
      _ = (4 / 5 : ℝ) * (10 / 9 : ℝ) ^ (6 / 5 : ℝ) := by
          rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num)]
          ring
  have hrpow_lt : (10 / 9 : ℝ) ^ (6 / 5 : ℝ) < (10 / 9 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hnum : (4 / 5 : ℝ) * (10 / 9 : ℝ) ^ (2 : ℝ) < 1 := by norm_num
  linarith

private noncomputable def lowerEnvelope (k : ℕ) : ℝ :=
  13 * (k : ℝ) ^ (-(1 / 5 : ℝ)) - 26 * (k : ℝ) ^ (-(2 / 9 : ℝ))

private lemma lowerEnvelope_nonpos_of_le_24 {k : ℕ} (hk1 : 1 ≤ k) (hk24 : k ≤ 24) :
    lowerEnvelope k ≤ 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (45 : ℝ) := by
    have hk24' : (k : ℝ) ≤ 24 := Nat.cast_le.mpr hk24
    have h24 : (24 : ℝ) ≤ (2 : ℝ) ^ (45 : ℝ) := by norm_num
    exact hk24'.trans h24
  have hrpow_le : (k : ℝ) ^ (1 / 45 : ℝ) ≤ 2 := by
    calc (k : ℝ) ^ (1 / 45 : ℝ) ≤ ((2 : ℝ) ^ (45 : ℝ)) ^ (1 / 45 : ℝ) :=
          Real.rpow_le_rpow hk_pos.le hk_le (by norm_num)
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
  have hmul : (k : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 2 * (k : ℝ) ^ (-(2 / 9 : ℝ)) := by
    calc (k : ℝ) ^ (-(1 / 5 : ℝ))
        = (k : ℝ) ^ (1 / 45 : ℝ) * (k : ℝ) ^ (-(2 / 9 : ℝ)) := by
          rw [← Real.rpow_add hk_pos]
          norm_num
      _ ≤ 2 * (k : ℝ) ^ (-(2 / 9 : ℝ)) := by
          gcongr
  rw [lowerEnvelope]
  linarith

private lemma lowerEnvelope_step {m : ℕ} (hm : 24 ≤ m) :
    lowerEnvelope (m + 1) ≤
      (1 + (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ))⁻¹ * lowerEnvelope m +
        ((m + 1 : ℕ) : ℝ) ^ (-(6 / 5 : ℝ)) := by
  let n : ℕ := m + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_eq : (n : ℝ) = (m : ℝ) + 1 := by simp [n]
  have hm24 : (24 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hc_pos : 0 < 1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ hc_pos]
  have hc_cancel : (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) *
      ((1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ))⁻¹ * lowerEnvelope m + (n : ℝ) ^ (-(6 / 5 : ℝ))) =
      lowerEnvelope m + (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
    have hne : 1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ) ≠ 0 := hc_pos.ne'
    calc (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) *
          ((1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ))⁻¹ * lowerEnvelope m + (n : ℝ) ^ (-(6 / 5 : ℝ)))
        = ((1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) *
            (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ))⁻¹) * lowerEnvelope m +
            (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by ring
      _ = lowerEnvelope m + (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
          rw [mul_inv_cancel₀ hne, one_mul]
  rw [hc_cancel]
  have hmain1 : (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (13 * (n : ℝ) ^ (-(1 / 5 : ℝ))) ≤
      13 * (m : ℝ) ^ (-(1 / 5 : ℝ)) + (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
    have hr_prod : (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) = (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hlhs : (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (13 * (n : ℝ) ^ (-(1 / 5 : ℝ))) =
        13 * (n : ℝ) ^ (-(1 / 5 : ℝ)) + (13 / 4) * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
      calc (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (13 * (n : ℝ) ^ (-(1 / 5 : ℝ)))
          = 13 * (n : ℝ) ^ (-(1 / 5 : ℝ)) +
              (13 / 4) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by ring
        _ = 13 * (n : ℝ) ^ (-(1 / 5 : ℝ)) + (13 / 4) * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
            rw [hr_prod]
    rw [hlhs]
    let x : ℝ := 9 / (52 * (n : ℝ))
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 140 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hx5 : (1 + x) ^ 5 ≤ (n : ℝ) / (m : ℝ) := by
      have hpoly : (1 + x) ^ 5 ≤ 1 + (47 / 9 : ℝ) * x := by
        have hrem : (1 + (47 / 9 : ℝ) * x) - (1 + x) ^ 5 =
            x * ((2 / 9 : ℝ) - 10 * x - 10 * x ^ 2 - 5 * x ^ 3 - x ^ 4) := by ring
        have hinner : 0 ≤ (2 / 9 : ℝ) - 10 * x - 10 * x ^ 2 - 5 * x ^ 3 - x ^ 4 := by
          have hx2 : x ^ 2 ≤ x := by nlinarith
          have hx3 : x ^ 3 ≤ x := by nlinarith
          have hx4 : x ^ 4 ≤ x := by nlinarith
          linarith
        nlinarith
      have h47 : (47 / 9 : ℝ) * x ≤ 1 / (m : ℝ) := by
        have h47eq : (47 / 9 : ℝ) * x = 47 / (52 * (n : ℝ)) := by simp [x]; ring
        rw [h47eq, div_le_div_iff₀ (by positivity) hm_pos]
        linarith
      have hdiv : 1 + 1 / (m : ℝ) = (n : ℝ) / (m : ℝ) := by
        field_simp [hm_pos.ne']
        linarith
      linarith
    have hratio : 1 + x ≤ ((n : ℝ) / (m : ℝ)) ^ (1 / 5 : ℝ) := by
      calc 1 + x = ((1 + x) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_mul (by linarith)]
            norm_num
        _ ≤ ((n : ℝ) / (m : ℝ)) ^ (1 / 5 : ℝ) := by
            exact_mod_cast Real.rpow_le_rpow (by positivity) hx5 (by norm_num)
    have hfac_m : (m : ℝ) ^ (-(1 / 5 : ℝ)) =
        (n : ℝ) ^ (-(1 / 5 : ℝ)) * ((n : ℝ) / (m : ℝ)) ^ (1 / 5 : ℝ) := by
      rw [Real.div_rpow hn_pos.le hm_pos.le, Real.rpow_neg hm_pos.le, Real.rpow_neg hn_pos.le]
      have hne : (n : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hne]
    have hfac_65 : (n : ℝ) ^ (-(6 / 5 : ℝ)) = (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      norm_num
    rw [hfac_m, hfac_65]
    have hn_rpow_pos : 0 < (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    have hcoeff : 13 + (9 / 4 : ℝ) * (n : ℝ)⁻¹ ≤ 13 * ((n : ℝ) / (m : ℝ)) ^ (1 / 5 : ℝ) := by
      have hx_eq : 13 * x = (9 / 4 : ℝ) * (n : ℝ)⁻¹ := by simp [x]; ring
      linarith
    nlinarith
  have hmain2 : 26 * (m : ℝ) ^ (-(2 / 9 : ℝ)) ≤
      (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (26 * (n : ℝ) ^ (-(2 / 9 : ℝ))) := by
    have hbern : 1 + (9 / 4 : ℝ) * (n : ℝ)⁻¹ ≤ (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) ^ 9 := by
      rw [Real.rpow_neg_one]
      have h0 : 0 ≤ (1 / 4 : ℝ) * (n : ℝ)⁻¹ := by positivity
      have h1 : (-2 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ)⁻¹ := by linarith
      have h2 := one_add_mul_le_pow h1 9
      push_cast at h2
      linarith
    have hsq : ((n : ℝ) / (m : ℝ)) ^ 2 ≤ 1 + (9 / 4 : ℝ) * (n : ℝ)⁻¹ := by
      have hdiv : (n : ℝ) / (m : ℝ) = 1 + (m : ℝ)⁻¹ := by
        field_simp [hm_pos.ne']
        linarith
      rw [hdiv]
      have hminv2 : ((m : ℝ)⁻¹) ^ 2 ≤ (1 / 24 : ℝ) * (m : ℝ)⁻¹ := by
        have hminv : (m : ℝ)⁻¹ ≤ 1 / 24 := by
          rw [inv_eq_one_div, div_le_div_iff₀ hm_pos (by norm_num)]
          linarith
        nlinarith [inv_nonneg.mpr hm_pos.le]
      have hcmp : (49 / 24 : ℝ) * (m : ℝ)⁻¹ ≤ (9 / 4 : ℝ) * (n : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, mul_one_div,
          div_le_div_iff₀ hm_pos hn_pos]
        linarith
      linarith [show (1 + (m : ℝ)⁻¹) ^ 2 = 1 + 2 * (m : ℝ)⁻¹ + ((m : ℝ)⁻¹) ^ 2 by ring]
    have hpow_le : ((n : ℝ) / (m : ℝ)) ^ (2 / 9 : ℝ) ≤ 1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by
      have h9 : (((n : ℝ) / (m : ℝ)) ^ 2) ^ (1 / 9 : ℝ) ≤
          ((1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) ^ 9) ^ (1 / 9 : ℝ) := by
        exact_mod_cast Real.rpow_le_rpow (by positivity) (hsq.trans hbern) (by norm_num)
      rw [← Real.rpow_natCast ((n : ℝ) / (m : ℝ)) 2,
        ← Real.rpow_natCast (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) 9,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h9
      norm_num at h9
      exact h9
    have hfac_m2 : (m : ℝ) ^ (-(2 / 9 : ℝ)) =
        (n : ℝ) ^ (-(2 / 9 : ℝ)) * ((n : ℝ) / (m : ℝ)) ^ (2 / 9 : ℝ) := by
      rw [Real.div_rpow hn_pos.le hm_pos.le, Real.rpow_neg hm_pos.le, Real.rpow_neg hn_pos.le]
      have hne : (n : ℝ) ^ (2 / 9 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hne]
    rw [hfac_m2]
    have hn2_pos : 0 < (n : ℝ) ^ (-(2 / 9 : ℝ)) := by positivity
    nlinarith
  have hnonneg_tail : 0 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
    positivity
  change (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * lowerEnvelope n ≤
    lowerEnvelope m + (1 + (1 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) * (n : ℝ) ^ (-(6 / 5 : ℝ))
  simp only [lowerEnvelope]
  linarith

private lemma lowerEnvelope_le_counterexampleSeq {k : ℕ} (hk : 24 ≤ k) :
    lowerEnvelope k ≤ counterexampleSeq k := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact (lowerEnvelope_nonpos_of_le_24 (by omega) le_rfl).trans (counterexampleSeq_pos 24).le
  | succ m hm ih =>
    have hstep := lowerEnvelope_step hm
    have hc_nn : 0 ≤ (1 + (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ))⁻¹ := by positivity
    rw [counterexampleSeq, one_mul]
    calc lowerEnvelope (m + 1)
        ≤ (1 + (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ))⁻¹ * lowerEnvelope m +
            ((m + 1 : ℕ) : ℝ) ^ (-(6 / 5 : ℝ)) := hstep
      _ ≤ (1 + (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ))⁻¹ * counterexampleSeq m +
            ((m + 1 : ℕ) : ℝ) ^ (-(6 / 5 : ℝ)) := by gcongr

/-- **Counterexample to `main.tex` Lemma `\label{lemma_toulis}` (lines 755–768)**:
for `α = 6/5`, `β = 1`, `a₁ = 1`, `b₁ = 1/4`, `n₀ = 10`, and `y₀ = 1`, all standing and local
hypotheses of Lemma `\label{lemma_toulis}` hold (including `toulisDelta α β b₁ n₀ < 1`), yet
the claimed upper bound fails strictly for sufficiently large `k`. -/
theorem exists_counterexample_lemma_toulis :
    ∃ (y : ℕ → ℝ) (α β a₁ b₁ : ℝ) (n₀ : ℕ),
      0 < a₁ ∧ 0 < b₁ ∧ 0 < β ∧ β < α ∧ 1 < α ∧ α < 1 + β ∧
      0 < n₀ ∧ toulisDelta α β b₁ n₀ < 1 ∧
      (∀ k : ℕ, 0 < y k) ∧
      (∀ k : ℕ, 1 ≤ k →
        y k ≤ (1 + b₁ * (k : ℝ) ^ (-β))⁻¹ * y (k - 1) + a₁ * (k : ℝ) ^ (-α)) ∧
      ∃ k : ℕ, 1 ≤ k ∧
        2 * (a₁ * (1 + b₁) / b₁) * (k : ℝ) ^ (-(α - β)) +
          Real.exp (-Real.log (1 + b₁) * phiRate β k) *
            (y 0 + (1 + b₁) ^ n₀ * (a₁ * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-α))) < y k := by
  refine ⟨counterexampleSeq, 6 / 5, 1, 1, 1 / 4, 10,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, counterexample_toulisDelta_lt_one, counterexampleSeq_pos, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, counterexampleSeq]
      exact le_rfl
  · let C₀ : ℝ :=
      1 + (1 + (1 / 4 : ℝ)) ^ (10 : ℕ) * (1 * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-(6 / 5 : ℝ)))
    have hC₀_pos : 0 < C₀ := by
      have htsum_nn : 0 ≤ ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-(6 / 5 : ℝ)) :=
        tsum_nonneg fun i ↦ by positivity
      dsimp [C₀]
      positivity
    have hlog_gt : (1 / 5 : ℝ) < Real.log (1 + 1 / 4) := by
      have hexp1 : Real.exp 1 < (1 + (1 / 4 : ℝ)) ^ 5 :=
        lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlog5 : 1 < 5 * Real.log (1 + 1 / 4) := by
        rw [show (5 : ℝ) * Real.log (1 + 1 / 4) = ((5 : ℕ) : ℝ) * Real.log (1 + 1 / 4) by norm_num,
          ← Real.log_pow, Real.lt_log_iff_exp_lt (by norm_num)]
        exact hexp1
      linarith
    let p_ex : ℝ := Real.log (1 + 1 / 4) - 1 / 5
    have hp_pos : 0 < p_ex := sub_pos.mpr hlog_gt
    have htend1 : Tendsto (fun k : ℕ ↦ 26 * (k : ℝ) ^ (-(1 / 45 : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 45)).comp
        tendsto_natCast_atTop_atTop
      simpa using h1.const_mul (26 : ℝ)
    have htend2 : Tendsto (fun k : ℕ ↦ C₀ * (k : ℝ) ^ (-p_ex)) atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop
      simpa using h2.const_mul C₀
    have hev1 : ∀ᶠ k : ℕ in atTop, 26 * (k : ℝ) ^ (-(1 / 45 : ℝ)) < 1 :=
      htend1.eventually (Iio_mem_nhds zero_lt_one)
    have hev2 : ∀ᶠ k : ℕ in atTop, C₀ * (k : ℝ) ^ (-p_ex) < 1 :=
      htend2.eventually (Iio_mem_nhds zero_lt_one)
    have hev3 : ∀ᶠ k : ℕ in atTop, 24 ≤ k := eventually_ge_atTop 24
    obtain ⟨k, hk1, hk2, hk24⟩ := (hev1.and (hev2.and hev3)).exists
    refine ⟨k, by omega, ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow := lowerEnvelope_le_counterexampleSeq hk24
    have hcoeff : 2 * ((1 : ℝ) * (1 + 1 / 4) / (1 / 4)) = 10 := by norm_num
    have hexp_sub : -((6 / 5 : ℝ) - 1) = -(1 / 5 : ℝ) := by norm_num
    have hy0 : counterexampleSeq 0 = 1 := rfl
    rw [hcoeff, hexp_sub, phiRate_one, hy0]
    have hexp_eq : Real.exp (-Real.log (1 + 1 / 4) * Real.log (k : ℝ)) =
        (k : ℝ) ^ (-Real.log (1 + 1 / 4)) := by
      rw [Real.rpow_def_of_pos hk_pos]
      congr 1
      ring
    rw [hexp_eq]
    have hfac1 : (k : ℝ) ^ (-(2 / 9 : ℝ)) =
        (k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (-(1 / 45 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]
      norm_num
    have hfac2 : (k : ℝ) ^ (-Real.log (1 + 1 / 4)) =
        (k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (-p_ex) := by
      rw [← Real.rpow_add hk_pos]
      congr 1
      simp only [p_ex]
      ring
    have hk_rpow_pos : 0 < (k : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    have hstrict : 10 * (k : ℝ) ^ (-(1 / 5 : ℝ)) + C₀ * (k : ℝ) ^ (-Real.log (1 + 1 / 4)) <
        lowerEnvelope k := by
      rw [lowerEnvelope, hfac1, hfac2]
      have h1 : 26 * ((k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (-(1 / 45 : ℝ))) =
          (k : ℝ) ^ (-(1 / 5 : ℝ)) * (26 * (k : ℝ) ^ (-(1 / 45 : ℝ))) := by ring
      have h2 : C₀ * ((k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (-p_ex)) =
          (k : ℝ) ^ (-(1 / 5 : ℝ)) * (C₀ * (k : ℝ) ^ (-p_ex)) := by ring
      rw [h1, h2]
      nlinarith
    have hcomm : (k : ℝ) ^ (-Real.log (1 + 1 / 4)) * C₀ =
        C₀ * (k : ℝ) ^ (-Real.log (1 + 1 / 4)) := mul_comm _ _
    dsimp [C₀] at hstrict hcomm
    linarith [hlow, hstrict, hcomm]

end CounterexampleLemmaToulis

end Papers.arxiv_2210_12277
