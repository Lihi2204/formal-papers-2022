module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2210_09681.ThresholdSteadyState

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Intersection Thresholds, Optimal Threshold Policies, and Algorithm 1

Formalizes Section 3.3 (Theorems 5–6, Remark 2, Algorithm 1) and Appendices D–E (Lemmas 10–15,
Eq. (86)) of Kriouile and Assaad, *"Minimizing the Age of Incorrect Information for Unknown
Markovian Source"* (`arXiv:2210.09681v1`):

## Main declarations

- **Section 3 (Intersection thresholds, Lemmas 10–15, Theorems 5–6, Eq. (86))**:
  `lambdaThreshCase1`, `lambdaLimit`, `lambdaThreshCase1_closed`, `lambdaThreshCase1_succ_sub`,
  `lambdaThreshCase1_strictMono`, `tendsto_lambdaThreshCase1`, `lambdaThreshCase1_lt_limit`,
  `optimal_threshold_case1_zero`, `optimal_threshold_case1_succ`, `tendsto_case1_cost`,
  `optimal_threshold_case1_inf`, `optimal_threshold_case1`, `lambdaThreshCase2Even`,
  `lambdaThreshCase2Even_succ_sub`, `lambdaThreshCase2Even_strictAnti`,
  `erratum3_case2_counterexample`, `optimal_evenThreshold_dichotomy_strict`,
  `optimal_evenThreshold_dichotomy`.
- **Section 4 (Algorithm 1 & Remark 2 step-size condition)**:
  `repairedThresholdStep`, `paperThresholdStep`, `repairedThresholdAlg_terminates`,
  `erratum5_remark2_counterexample`, `benchmark_case1_steady_state`, `benchmark_case2_steady_state`.

## Formalization Notes

- **Erratum 2 (Appendix D, Eq. (86))**: Eq. (86) propagates the denominator error of Eq. (20)
  (`1 - (1 - ρ)(1 - r)` instead of `1 - (1 - ρ)(1 - N r)` and numerator
  `1 - (1 - ρ)(1 + (N - 1) r)` instead of `ρ`), repaired in `lambdaThreshCase1_closed`.
- **Erratum 3 (Theorem 6 & Appendix E, Lemma 15)**: In the oscillating volatile regime
  (`1 - r < |p - r|`, `4 * p ≤ r`), the even-threshold intersection sequence `λ(a_{2n})` is
  strictly *decreasing* rather than increasing (`lambdaThreshCase2Even_strictAnti`,
  `erratum3_case2_counterexample` at `p = 1 / 10, r = 9 / 10, ρ = 1 / 2`), making
  `(λ(a_{2n}), λ(a_{2n+2})]` empty and collapsing the optimal even threshold over `{2n} ∪ {∞}`
  to a dichotomy between `0` and `∞` comparing `a^0 + λ` against `1 / (2 r)`
  (`optimal_evenThreshold_dichotomy`, `optimal_evenThreshold_dichotomy_strict`).
- **Erratum 5 (Remark 2 & Algorithm 1)**: Remark 2's condition
  `α < 1 / ((1 - r) ^ 2 - (p - r) ^ 2)` does not imply `α * (λ(a_{n+1}) - λ(a_n)) < 1`, and
  Algorithm 1's unguarded floor update `n + ⌊α (λ - λ(a_n))⌋` can overshoot `n^*` or stall at
  increment `0` (`erratum5_remark2_counterexample`), repaired by `repairedThresholdStep` under
  `0 < α` and `∀ m, α * (λ(a_{m+1}) - λ(a_m)) < 1` (`repairedThresholdAlg_terminates`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2210_09681

/-! ### Section 3: Intersection Thresholds, Monotonicity, Optimal Policies, and Erratum 3 -/

section IntersectionAndOptimality

/-- Intersection threshold `λ(a_n)` between policies `n` and `n + 1` in the monotone regime
(Definition 2). -/
def lambdaThreshCase1 (N : ℕ) (p r ρ : ℝ) (n : ℕ) : ℝ :=
  (avgMaoiiCase1 N p r ρ (n + 1) - avgMaoiiCase1 N p r ρ n) /
    (1 / ((n : ℝ) * ρ + 1) - 1 / (((n + 1 : ℕ) : ℝ) * ρ + 1))

theorem lambdaThreshCase1_def (N : ℕ) (p r ρ : ℝ) (n : ℕ) :
    lambdaThreshCase1 N p r ρ n =
      (avgMaoiiCase1 N p r ρ (n + 1) - avgMaoiiCase1 N p r ρ n) /
        (1 / ((n : ℝ) * ρ + 1) - 1 / (((n + 1 : ℕ) : ℝ) * ρ + 1)) := rfl

/-- Asymptotic intersection threshold limit `λ_l = (N - 1)(N + 1 - N r) ρ / (N^2 r^2)`. -/
def lambdaLimit (N : ℕ) (r ρ : ℝ) : ℝ :=
  (N - 1 : ℝ) * ((N : ℝ) + 1 - (N : ℝ) * r) * ρ / ((N : ℝ) ^ 2 * r ^ 2)

theorem lambdaLimit_def (N : ℕ) (r ρ : ℝ) :
    lambdaLimit N r ρ =
      (N - 1 : ℝ) * ((N : ℝ) + 1 - (N : ℝ) * r) * ρ / ((N : ℝ) ^ 2 * r ^ 2) := rfl

theorem lambdaThreshCase1_closed (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    lambdaThreshCase1 N p r ρ n =
      lambdaLimit N r ρ
      + (1 - (N : ℝ) * r) ^ (n + 2) * ((n : ℝ) * ρ + 1 + ρ / ((N : ℝ) * r)) *
          (ρ / ((N : ℝ) * r * (1 - (1 - ρ) * (1 - (N : ℝ) * r))))
      - (1 - r) ^ (n + 2) * ((n : ℝ) * ρ + 1 + ρ / r) *
          (ρ / (r * (1 - (1 - ρ) * (1 - r)))) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hNr_ne : (N : ℝ) * r ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := hr.ne'
  have hρ_ne : ρ ≠ 0 := hρ₀.ne'
  have hden0 : (n : ℝ) * ρ + 1 ≠ 0 := by positivity
  have hden1 : (((n + 1 : ℕ) : ℝ) * ρ + 1) ≠ 0 := by positivity
  obtain ⟨hq1, hq2⟩ := case1_den_ne N hN hp hr hr1 hpr hρ₀ hρ₁
  have hden_sub : 1 / ((n : ℝ) * ρ + 1) - 1 / (((n + 1 : ℕ) : ℝ) * ρ + 1) =
      ρ / (((n : ℝ) * ρ + 1) * (((n + 1 : ℕ) : ℝ) * ρ + 1)) := by
    push_cast
    field_simp [hden0, hden1]
    ring
  rw [lambdaThreshCase1_def, lambdaLimit_def, hden_sub,
    avgMaoiiCase1_eq_simplified N hN hp hr hr1 hpr hρ₀ hρ₁ (n + 1),
    avgMaoiiCase1_eq_simplified N hN hp hr hr1 hpr hρ₀ hρ₁ n,
    show n + 1 + 2 = (n + 2) + 1 by ring, pow_succ (1 - (N : ℝ) * r) (n + 2),
    pow_succ (1 - r) (n + 2)]
  push_cast
  field_simp [hNr_ne, hr_ne, hρ_ne, hden0, hden1, hq1, hq2]
  ring

theorem lambdaThreshCase1_succ_sub (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    lambdaThreshCase1 N p r ρ (n + 1) - lambdaThreshCase1 N p r ρ n =
      ρ * (((n + 1 : ℕ) : ℝ) * ρ + 1) * (
        (1 - r) ^ (n + 2) / (1 - (1 - ρ) * (1 - r)) -
        (p - r) ^ (n + 2) / (1 - (1 - ρ) * (p - r))) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hNr_ne : (N : ℝ) * r ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := hr.ne'
  obtain ⟨hq1, hq2⟩ := case1_den_ne N hN hp hr hr1 hpr hρ₀ hρ₁
  rw [lambdaThreshCase1_closed N hN hp hr hr1 hpr hρ₀ hρ₁ (n + 1),
    lambdaThreshCase1_closed N hN hp hr hr1 hpr hρ₀ hρ₁ n,
    show n + 1 + 2 = (n + 2) + 1 by ring, pow_succ (1 - (N : ℝ) * r) (n + 2),
    pow_succ (1 - r) (n + 2), show (p - r : ℝ) = 1 - (N : ℝ) * r by linarith]
  push_cast
  field_simp [hNr_ne, hr_ne, hq1, hq2]
  ring

/-- **Lemma 10**: In the monotone regime (`|p - r| ≤ 1 - r`) with `0 < ρ < 1`, `λ(a_n)` is
strictly increasing in `n`. -/
theorem lambdaThreshCase1_strictMono (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : |p - r| ≤ 1 - r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    StrictMono (lambdaThreshCase1 N p r ρ) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [← sub_pos, lambdaThreshCase1_succ_sub N hN hp hr hr1 hpr hρ₀ hρ₁.le n]
  have hpre : 0 < ρ * (((n + 1 : ℕ) : ℝ) * ρ + 1) := by positivity
  have h1r_pow : 0 < (1 - r) ^ (n + 2) := pow_pos (sub_pos.mpr hr1) (n + 2)
  have hd2_pos : 0 < 1 - (1 - ρ) * (1 - r) := by nlinarith
  have hpr_lt : p - r < 1 - r := by nlinarith
  have hd1_gt : 1 - (1 - ρ) * (1 - r) < 1 - (1 - ρ) * (p - r) := by nlinarith
  have hd1_pos : 0 < 1 - (1 - ρ) * (p - r) := hd2_pos.trans hd1_gt
  have hbrack : (p - r) ^ (n + 2) / (1 - (1 - ρ) * (p - r)) <
      (1 - r) ^ (n + 2) / (1 - (1 - ρ) * (1 - r)) := by
    rcases le_or_gt ((p - r) ^ (n + 2)) 0 with hle | _
    · exact (div_nonpos_of_nonpos_of_nonneg hle hd1_pos.le).trans_lt (div_pos h1r_pow hd2_pos)
    · have hnum : (p - r) ^ (n + 2) ≤ (1 - r) ^ (n + 2) :=
        (le_trans (le_abs_self _) (abs_pow (p - r) (n + 2)).le).trans
          (pow_le_pow_left₀ (abs_nonneg _) habs (n + 2))
      exact (div_le_div_of_nonneg_right hnum hd1_pos.le).trans_lt
        (div_lt_div_of_pos_left h1r_pow hd2_pos hd1_gt)
  exact mul_pos hpre (sub_pos.mpr hbrack)

private theorem tendsto_linear_mul_pow_add_two {x : ℝ} (hx : |x| < 1) (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ x ^ (n + 2) * ((n : ℝ) * a + b)) atTop (nhds 0) := by
  have h1 := (tendsto_self_mul_const_pow_of_abs_lt_one hx).mul_const (a * x ^ 2)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx).mul_const (b * x ^ 2)
  refine (by simpa using h1.add h2 :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * x ^ n) * (a * x ^ 2) + x ^ n * (b * x ^ 2))
      atTop (nhds 0)).congr fun n ↦ by rw [pow_add x n 2]; ring

theorem tendsto_lambdaThreshCase1 (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    Tendsto (lambdaThreshCase1 N p r ρ) atTop (nhds (lambdaLimit N r ρ)) := by
  have habs1 : |1 - (N : ℝ) * r| < 1 :=
    (show p - r = 1 - (N : ℝ) * r by linarith) ▸ abs_p_sub_r_lt_one N hN hp hr hr1 hpr
  have habs2 : |1 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hfun : lambdaThreshCase1 N p r ρ = fun n : ℕ ↦
      lambdaLimit N r ρ
      + (1 - (N : ℝ) * r) ^ (n + 2) * ((n : ℝ) * ρ + (1 + ρ / ((N : ℝ) * r))) *
          (ρ / ((N : ℝ) * r * (1 - (1 - ρ) * (1 - (N : ℝ) * r))))
      - (1 - r) ^ (n + 2) * ((n : ℝ) * ρ + (1 + ρ / r)) *
          (ρ / (r * (1 - (1 - ρ) * (1 - r)))) := by
    ext n
    rw [lambdaThreshCase1_closed N hN hp hr hr1 hpr hρ₀ hρ₁ n]
    ring
  rw [hfun]
  have ht1 := (tendsto_linear_mul_pow_add_two habs1 ρ (1 + ρ / ((N : ℝ) * r))).mul_const
    (ρ / ((N : ℝ) * r * (1 - (1 - ρ) * (1 - (N : ℝ) * r))))
  have ht2 := (tendsto_linear_mul_pow_add_two habs2 ρ (1 + ρ / r)).mul_const
    (ρ / (r * (1 - (1 - ρ) * (1 - r))))
  simpa using ((tendsto_const_nhds (x := lambdaLimit N r ρ)).add ht1).sub ht2

theorem lambdaThreshCase1_lt_limit (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : |p - r| ≤ 1 - r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    lambdaThreshCase1 N p r ρ n < lambdaLimit N r ρ :=
  (lambdaThreshCase1_strictMono N hN hp hr hr1 hpr habs hρ₀ hρ₁ (Nat.lt_succ_self n)).trans_le
    ((lambdaThreshCase1_strictMono N hN hp hr hr1 hpr habs hρ₀ hρ₁).monotone.ge_of_tendsto
      (tendsto_lambdaThreshCase1 N hN hp hr hr1 hpr hρ₀ hρ₁.le) (n + 1))

private theorem case1_cost_succ_sub (N : ℕ) (p r ρ lam : ℝ) (hρ₀ : 0 < ρ) (k : ℕ) :
    (avgMaoiiCase1 N p r ρ (k + 1) + lam / (((k + 1 : ℕ) : ℝ) * ρ + 1)) -
      (avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1)) =
      (1 / ((k : ℝ) * ρ + 1) - 1 / (((k + 1 : ℕ) : ℝ) * ρ + 1)) *
        (lambdaThreshCase1 N p r ρ k - lam) := by
  have hden0 : (k : ℝ) * ρ + 1 ≠ 0 := by positivity
  have hden1 : (((k + 1 : ℕ) : ℝ) * ρ + 1) ≠ 0 := by positivity
  have hdiff : 1 / ((k : ℝ) * ρ + 1) - 1 / (((k + 1 : ℕ) : ℝ) * ρ + 1) ≠ 0 := by
    rw [show 1 / ((k : ℝ) * ρ + 1) - 1 / (((k + 1 : ℕ) : ℝ) * ρ + 1) =
      ρ / (((k : ℝ) * ρ + 1) * (((k + 1 : ℕ) : ℝ) * ρ + 1)) by
      push_cast; field_simp [hden0, hden1]; ring]
    exact div_ne_zero hρ₀.ne' (mul_ne_zero hden0 hden1)
  rw [lambdaThreshCase1_def, mul_sub, mul_div_cancel₀ _ hdiff]
  ring

private theorem case1_d_diff_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (k : ℕ) :
    0 < 1 / ((k : ℝ) * ρ + 1) - 1 / (((k + 1 : ℕ) : ℝ) * ρ + 1) := by
  have hden0 : 0 < (k : ℝ) * ρ + 1 := by positivity
  have hden1 : 0 < (((k + 1 : ℕ) : ℝ) * ρ + 1) := by positivity
  rw [show 1 / ((k : ℝ) * ρ + 1) - 1 / (((k + 1 : ℕ) : ℝ) * ρ + 1) =
    ρ / (((k : ℝ) * ρ + 1) * (((k + 1 : ℕ) : ℝ) * ρ + 1)) by
    push_cast; field_simp [hden0.ne', hden1.ne']; ring]
  exact div_pos hρ₀ (mul_pos hden0 hden1)

theorem optimal_threshold_case1_zero (N : ℕ) (hN : 2 ≤ N) {p r ρ lam : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : |p - r| ≤ 1 - r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlam : lam ≤ lambdaThreshCase1 N p r ρ 0) (k : ℕ) :
    avgMaoiiCase1 N p r ρ 0 + lam / ((0 : ℝ) * ρ + 1) ≤
      avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1) := by
  have hmono := lambdaThreshCase1_strictMono N hN hp hr hr1 hpr habs hρ₀ hρ₁
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ih ?_
    rw [← sub_nonneg, case1_cost_succ_sub N p r ρ lam hρ₀ k]
    exact mul_nonneg (case1_d_diff_pos hρ₀ k).le
      (sub_nonneg.mpr (hlam.trans (hmono.monotone (Nat.zero_le k))))

theorem optimal_threshold_case1_succ (N : ℕ) (hN : 2 ≤ N) {p r ρ lam : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : |p - r| ≤ 1 - r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ)
    (hlam1 : lambdaThreshCase1 N p r ρ n < lam)
    (hlam2 : lam ≤ lambdaThreshCase1 N p r ρ (n + 1)) (k : ℕ) :
    avgMaoiiCase1 N p r ρ (n + 1) + lam / (((n + 1 : ℕ) : ℝ) * ρ + 1) ≤
      avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1) := by
  have hmono := lambdaThreshCase1_strictMono N hN hp hr hr1 hpr habs hρ₀ hρ₁
  rcases le_total k (n + 1) with hle | hge
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    induction d generalizing k with
    | zero => rw [add_zero] at hd; subst hd; exact le_rfl
    | succ d ih =>
      have hstep : avgMaoiiCase1 N p r ρ (k + 1) + lam / (((k + 1 : ℕ) : ℝ) * ρ + 1) ≤
          avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1) := by
        rw [← sub_nonpos, case1_cost_succ_sub N p r ρ lam hρ₀ k]
        exact mul_nonpos_of_nonneg_of_nonpos (case1_d_diff_pos hρ₀ k).le
          (sub_nonpos.mpr ((hmono.monotone (by omega : k ≤ n)).trans_lt hlam1).le)
      exact le_trans (ih (k + 1) (by omega) (by omega)) hstep
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    clear hge
    induction d with
    | zero => rw [add_zero]
    | succ d ih =>
      refine le_trans ih ?_
      rw [← add_assoc, ← sub_nonneg, case1_cost_succ_sub N p r ρ lam hρ₀ (n + 1 + d)]
      exact mul_nonneg (case1_d_diff_pos hρ₀ _).le
        (sub_nonneg.mpr (hlam2.trans (hmono.monotone (by omega))))

theorem tendsto_case1_cost (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (lam : ℝ) :
    Tendsto (fun k : ℕ ↦ avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1))
      atTop (nhds ((N - 1 : ℝ) / ((N : ℝ) * r))) := by
  have habs1 : |1 - (N : ℝ) * r| < 1 :=
    (show p - r = 1 - (N : ℝ) * r by linarith) ▸ abs_p_sub_r_lt_one N hN hp hr hr1 hpr
  have habs2 : |1 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hden_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) * ρ + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const hρ₀)
  have hinv_tend := tendsto_const_nhds (x := ρ).div_atTop hden_tend
  have hlam_tend := tendsto_const_nhds (x := lam).div_atTop hden_tend
  have ha_tend : Tendsto (fun k : ℕ ↦ avgMaoiiCase1 N p r ρ k) atTop
      (nhds ((N - 1 : ℝ) / ((N : ℝ) * r))) := by
    have ha_eq : (fun k : ℕ ↦ avgMaoiiCase1 N p r ρ k) = _ :=
      funext (avgMaoiiCase1_eq_simplified N hN hp hr hr1 hpr hρ₀ hρ₁)
    rw [ha_eq]
    have hp1 : Tendsto (fun k : ℕ ↦ (1 - (N : ℝ) * r) ^ (k + 2)) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 2).mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs1)
    have hp2 : Tendsto (fun k : ℕ ↦ (1 - r) ^ (k + 2)) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 2).mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs2)
    have ht1 : Tendsto (fun k : ℕ ↦ ρ * (1 - (N : ℝ) * r) ^ (k + 2) /
        (((N : ℝ) * r) ^ 2 * (1 - (1 - ρ) * (1 - (N : ℝ) * r)))) atTop (nhds 0) := by
      simpa using (hp1.const_mul ρ).div_const
        (((N : ℝ) * r) ^ 2 * (1 - (1 - ρ) * (1 - (N : ℝ) * r)))
    have ht2 : Tendsto (fun k : ℕ ↦ ρ * (1 - r) ^ (k + 2) /
        (r ^ 2 * (1 - (1 - ρ) * (1 - r)))) atTop (nhds 0) := by
      simpa using (hp2.const_mul ρ).div_const (r ^ 2 * (1 - (1 - ρ) * (1 - r)))
    have hbrack := (((tendsto_const_nhds (x := (1 - (N : ℝ) * r) / ((N : ℝ) * r) ^ 2)).sub ht1).sub
      (tendsto_const_nhds (x := (1 - r) / r ^ 2))).add ht2
    simpa using tendsto_const_nhds.add (hinv_tend.mul hbrack)
  simpa using ha_tend.add hlam_tend

theorem optimal_threshold_case1_inf (N : ℕ) (hN : 2 ≤ N) {p r ρ lam : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : |p - r| ≤ 1 - r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlam : lambdaLimit N r ρ ≤ lam) :
    StrictAnti (fun k : ℕ ↦ avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1)) ∧
    Tendsto (fun k : ℕ ↦ avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1))
      atTop (nhds ((N - 1 : ℝ) / ((N : ℝ) * r))) ∧
    ∀ k : ℕ, (N - 1 : ℝ) / ((N : ℝ) * r) <
      avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1) := by
  have hanti : StrictAnti (fun k : ℕ ↦ avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1)) := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    rw [← sub_neg, case1_cost_succ_sub N p r ρ lam hρ₀ k]
    exact mul_neg_of_pos_of_neg (case1_d_diff_pos hρ₀ k)
      (sub_neg.mpr ((lambdaThreshCase1_lt_limit N hN hp hr hr1 hpr habs hρ₀ hρ₁ k).trans_le hlam))
  have htend := tendsto_case1_cost N hN hp hr hr1 hpr hρ₀ hρ₁.le lam
  exact ⟨hanti, htend, fun k ↦
    (hanti.antitone.le_of_tendsto htend (k + 1)).trans_lt (hanti (Nat.lt_succ_self k))⟩

/-- **Theorem 5**: Characterization of the optimal threshold policy in the monotone regime
`1 - r ≥ |p - r|` as a function of the transmission penalty `λ`. -/
theorem optimal_threshold_case1 (N : ℕ) (hN : 2 ≤ N) {p r ρ lam : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : |p - r| ≤ 1 - r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (lam ≤ lambdaThreshCase1 N p r ρ 0 → ∀ k : ℕ,
      avgMaoiiCase1 N p r ρ 0 + lam / ((0 : ℝ) * ρ + 1) ≤
        avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1)) ∧
    (∀ n : ℕ, lambdaThreshCase1 N p r ρ n < lam → lam ≤ lambdaThreshCase1 N p r ρ (n + 1) →
      ∀ k : ℕ, avgMaoiiCase1 N p r ρ (n + 1) + lam / (((n + 1 : ℕ) : ℝ) * ρ + 1) ≤
        avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1)) ∧
    (lambdaLimit N r ρ ≤ lam →
      StrictAnti (fun k : ℕ ↦ avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1)) ∧
      Tendsto (fun k : ℕ ↦ avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1))
        atTop (nhds ((N - 1 : ℝ) / ((N : ℝ) * r))) ∧
      ∀ k : ℕ, (N - 1 : ℝ) / ((N : ℝ) * r) <
        avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1)) :=
  ⟨optimal_threshold_case1_zero N hN hp hr hr1 hpr habs hρ₀ hρ₁,
   optimal_threshold_case1_succ N hN hp hr hr1 hpr habs hρ₀ hρ₁,
   optimal_threshold_case1_inf N hN hp hr hr1 hpr habs hρ₀ hρ₁⟩

/-- Intersection threshold `λ(a_{2n})` between even threshold policies `2n` and `2(n + 1)`
in the oscillating volatile regime (Definition 3). -/
def lambdaThreshCase2Even (p r ρ : ℝ) (n : ℕ) : ℝ :=
  (avgMaoiiCase2EvenClosed p r ρ (n + 1) - avgMaoiiCase2EvenClosed p r ρ n) /
    (1 / (2 - (1 - ρ) ^ n) - 1 / (2 - (1 - ρ) ^ (n + 1)))

theorem lambdaThreshCase2Even_def (p r ρ : ℝ) (n : ℕ) :
    lambdaThreshCase2Even p r ρ n =
      (avgMaoiiCase2EvenClosed p r ρ (n + 1) - avgMaoiiCase2EvenClosed p r ρ n) /
        (1 / (2 - (1 - ρ) ^ n) - 1 / (2 - (1 - ρ) ^ (n + 1))) := rfl

private theorem case2_param_bounds {p r : ℝ} (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (hvol : IsVolatileSource 2 p r) :
    0 < p ∧ p ≤ 1 / 5 ∧ r = 1 - p := by
  have hpr2 : p + r = 1 := by norm_num at hpr; exact hpr
  exact ⟨by linarith, le_one_fifth_of_isVolatileSource hpr hvol, by linarith⟩

private theorem case2_diff_div_helper (r qk ρ C Y0 Y1 : ℝ)
    (hd0 : 2 - qk ≠ 0) (hd1 : 2 - qk * (1 - ρ) ≠ 0) (hqk : qk ≠ 0) (hρ : ρ ≠ 0) :
    ((1 / (2 * r) + (C - qk * (1 - ρ) * Y1) / (2 - qk * (1 - ρ))) -
      (1 / (2 * r) + (C - qk * Y0) / (2 - qk))) /
      (ρ * qk / ((2 - qk) * (2 - qk * (1 - ρ)))) =
      -C + ((2 - qk * (1 - ρ)) * Y0 - (1 - ρ) * (2 - qk) * Y1) / ρ := by
  field_simp [hd0, hd1, hqk, hρ]
  ring

private theorem case2_branch_single_alg (s ρ qk a ak da1 da2 : ℝ)
    (hs : s ≠ 0) (hρ : ρ ≠ 0) (hda1 : da1 ≠ 0) (hda2 : da2 ≠ 0)
    (eq2 : da2 = 1 - (1 - ρ) * a ^ 2) :
    ((2 - qk * (1 - ρ)) * (ρ ^ 2 * a ^ 2 * ak / (da2 * da1) / s) -
      (1 - ρ) * (2 - qk) * (ρ ^ 2 * a ^ 2 * (ak * a ^ 2) / (da2 * da1) / s)) / ρ =
      (ρ / (s * da1)) * (ak * a ^ 2) * (2 - qk * (1 - ρ) * (1 - a ^ 2) / da2) := by
  field_simp [hs, hρ, hda1, hda2]
  rw [eq2]
  ring

private theorem case2_branch_succ_alg (s ρ q1 a an da1 da2 : ℝ)
    (hs : s ≠ 0) (hda1 : da1 ≠ 0) (hda2 : da2 ≠ 0)
    (eq2 : da2 = 1 - (1 - ρ) * a ^ 2) :
    (ρ / (s * da1)) * (an * a ^ 2) * (2 - (q1 * (1 - ρ)) * (1 - a ^ 2) / da2) -
      (ρ / (s * da1)) * an * (2 - q1 * (1 - a ^ 2) / da2) =
      -(ρ * (2 - q1) * (an * (1 - a ^ 2) / (s * da1))) := by
  field_simp [hs, hda1, hda2]
  rw [eq2]
  ring

private theorem lambdaThreshCase2Even_single {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    lambdaThreshCase2Even p r ρ k =
      -((ρ * (p - r) * (1 + (p - r)) / (1 - (1 - ρ) * (p - r) ^ 2)) / (2 * r) -
        (ρ * (1 - r) * (1 + (1 - r)) / (1 - (1 - ρ) * (1 - r) ^ 2)) / r) +
      (ρ / (2 * r * (1 - (1 - ρ) * (p - r)))) * (p - r) ^ (2 * k + 2) *
        (2 - (1 - ρ) ^ (k + 1) * (1 - (p - r) ^ 2) / (1 - (1 - ρ) * (p - r) ^ 2)) -
      (ρ / (r * (1 - (1 - ρ) * (1 - r)))) * (1 - r) ^ (2 * k + 2) *
        (2 - (1 - ρ) ^ (k + 1) * (1 - (1 - r) ^ 2) / (1 - (1 - ρ) * (1 - r) ^ 2)) := by
  have hden0 : 2 - (1 - ρ) ^ k ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k).ne'
  have hden1 : 2 - (1 - ρ) ^ (k + 1) ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le (k + 1)).ne'
  have h1ρ_ne : (1 - ρ) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hρ₁.ne')
  obtain ⟨hq1, hq1_sq, hq2, hq2_sq⟩ := case2_den_ne hp hr hr1 hpr hρ₀ hρ₁
  have hden_sub : 1 / (2 - (1 - ρ) ^ k) - 1 / (2 - (1 - ρ) ^ (k + 1)) =
      ρ * (1 - ρ) ^ k / ((2 - (1 - ρ) ^ k) * (2 - (1 - ρ) ^ (k + 1))) := by
    rw [one_div, one_div, inv_sub_inv hden0 hden1,
      show 2 - (1 - ρ) ^ (k + 1) - (2 - (1 - ρ) ^ k) = ρ * (1 - ρ) ^ k by rw [pow_succ]; ring]
  have hp1k : ((1 - ρ) * (p - r) ^ 2) ^ k = (1 - ρ) ^ k * (p - r) ^ (2 * k) := by
    rw [mul_pow, ← pow_mul]
  have hp2k : ((1 - ρ) * (1 - r) ^ 2) ^ k = (1 - ρ) ^ k * (1 - r) ^ (2 * k) := by
    rw [mul_pow, ← pow_mul]
  have hp1s : ((1 - ρ) * (p - r) ^ 2) ^ (k + 1) =
      (1 - ρ) ^ (k + 1) * (p - r) ^ (2 * (k + 1)) := by rw [mul_pow, ← pow_mul]
  have hp2s : ((1 - ρ) * (1 - r) ^ 2) ^ (k + 1) =
      (1 - ρ) ^ (k + 1) * (1 - r) ^ (2 * (k + 1)) := by rw [mul_pow, ← pow_mul]
  rw [lambdaThreshCase2Even_def, hden_sub,
    ← avgMaoiiCase2Even_eq_closed hp hr hr1 hpr hρ₀ hρ₁ (k + 1),
    ← avgMaoiiCase2Even_eq_closed hp hr hr1 hpr hρ₀ hρ₁ k,
    avgMaoiiCase2Even_eq_simplified hp hr hr1 hpr hρ₀ hρ₁ (k + 1),
    avgMaoiiCase2Even_eq_simplified hp hr hr1 hpr hρ₀ hρ₁ k,
    hp1s, hp2s, hp1k, hp2k, pow_succ (1 - ρ) k, show 2 * (k + 1) = 2 * k + 2 by ring,
    pow_add (p - r) (2 * k) 2, pow_add (1 - r) (2 * k) 2]
  simp_rw [sub_div]
  have h1 : ∀ x y z w : ℝ, (x - y) - (z - w) = (x - z) - (y - w) := fun _ _ _ _ ↦ by ring
  simp_rw [h1]
  have hhelper := case2_diff_div_helper r ((1 - ρ) ^ k) ρ
    ((ρ * (p - r) * (1 + (p - r)) / (1 - (1 - ρ) * (p - r) ^ 2)) / (2 * r) -
      (ρ * (1 - r) * (1 + (1 - r)) / (1 - (1 - ρ) * (1 - r) ^ 2)) / r)
    (ρ ^ 2 * (p - r) ^ 2 * (p - r) ^ (2 * k) /
        ((1 - (1 - ρ) * (p - r) ^ 2) * (1 - (1 - ρ) * (p - r))) / (2 * r) -
      ρ ^ 2 * (1 - r) ^ 2 * (1 - r) ^ (2 * k) /
        ((1 - (1 - ρ) * (1 - r) ^ 2) * (1 - (1 - ρ) * (1 - r))) / r)
    (ρ ^ 2 * (p - r) ^ 2 * ((p - r) ^ (2 * k) * (p - r) ^ 2) /
        ((1 - (1 - ρ) * (p - r) ^ 2) * (1 - (1 - ρ) * (p - r))) / (2 * r) -
      ρ ^ 2 * (1 - r) ^ 2 * ((1 - r) ^ (2 * k) * (1 - r) ^ 2) /
        ((1 - (1 - ρ) * (1 - r) ^ 2) * (1 - (1 - ρ) * (1 - r))) / r)
    hden0 (by rw [← pow_succ (1 - ρ) k]; exact hden1) h1ρ_ne hρ₀.ne'
  have hnorm2 : ∀ d0 d1 a0 a1 b0 b1 : ℝ,
      (d1 * (a0 - b0) - d0 * (a1 - b1)) / ρ =
        (d1 * a0 - d0 * a1) / ρ - (d1 * b0 - d0 * b1) / ρ := fun _ _ _ _ _ _ ↦ by ring
  have ha := case2_branch_single_alg (2 * r) ρ ((1 - ρ) ^ k) (p - r) ((p - r) ^ (2 * k))
    (1 - (1 - ρ) * (p - r)) (1 - (1 - ρ) * (p - r) ^ 2) (by positivity) hρ₀.ne' hq1 hq1_sq rfl
  have hb := case2_branch_single_alg r ρ ((1 - ρ) ^ k) (1 - r) ((1 - r) ^ (2 * k))
    (1 - (1 - ρ) * (1 - r)) (1 - (1 - ρ) * (1 - r) ^ 2) hr.ne' hρ₀.ne' hq2 hq2_sq rfl
  exact (Eq.trans (by ring_nf) hhelper).trans (by rw [hnorm2, ha, hb]; ring)

theorem lambdaThreshCase2Even_succ_sub {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    lambdaThreshCase2Even p r ρ (n + 1) - lambdaThreshCase2Even p r ρ n =
      ρ * (2 - (1 - ρ) ^ (n + 1)) / r * (
        (1 - r) ^ (2 * n + 2) * (1 - (1 - r) ^ 2) / (1 - (1 - ρ) * (1 - r)) -
        (p - r) ^ (2 * n + 2) * (1 - (p - r) ^ 2) / (2 * (1 - (1 - ρ) * (p - r)))) := by
  obtain ⟨hq1, hq1_sq, hq2, hq2_sq⟩ := case2_den_ne hp hr hr1 hpr hρ₀ hρ₁
  rw [lambdaThreshCase2Even_single hp hr hr1 hpr hρ₀ hρ₁ (n + 1),
    lambdaThreshCase2Even_single hp hr hr1 hpr hρ₀ hρ₁ n,
    pow_succ (1 - ρ) (n + 1), show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring,
    pow_add (p - r) (2 * n + 2) 2, pow_add (1 - r) (2 * n + 2) 2]
  have ha := case2_branch_succ_alg (2 * r) ρ ((1 - ρ) ^ (n + 1)) (p - r) ((p - r) ^ (2 * n + 2))
    (1 - (1 - ρ) * (p - r)) (1 - (1 - ρ) * (p - r) ^ 2) (by positivity) hq1 hq1_sq rfl
  have hb := case2_branch_succ_alg r ρ ((1 - ρ) ^ (n + 1)) (1 - r) ((1 - r) ^ (2 * n + 2))
    (1 - (1 - ρ) * (1 - r)) (1 - (1 - ρ) * (1 - r) ^ 2) hr.ne' hq2 hq2_sq rfl
  have hsplit : ∀ c a1 b1 a0 b0 : ℝ,
      (c + a1 - b1) - (c + a0 - b0) = (a1 - a0) - (b1 - b0) := fun _ _ _ _ _ ↦ by ring
  rw [hsplit, ha, hb]
  field_simp [hr.ne', hq1, hq2]
  ring

/-- **Erratum 3**: In the oscillating volatile regime (`1 - r < |p - r|`, `4 * p ≤ r`), the
even-threshold intersection sequence `λ(a_{2n})` is strictly *decreasing* (`StrictAnti`) in `n`,
contradicting Theorem 5's claim that `λ(a_{2n})` is increasing. -/
theorem lambdaThreshCase2Even_strictAnti {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (_habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource 2 p r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    StrictAnti (lambdaThreshCase2Even p r ρ) := by
  obtain ⟨hp_pos, hp5, rfl⟩ := case2_param_bounds hr1 hpr hvol
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [← sub_neg, lambdaThreshCase2Even_succ_sub hp hr hr1 hpr hρ₀ hρ₁ n]
  have hpre : 0 < ρ * (2 - (1 - ρ) ^ (n + 1)) / (1 - p) :=
    div_pos (mul_pos hρ₀ (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le (n + 1))) hr
  rw [show 1 - (1 - p) = p by ring, show p - (1 - p) = -(1 - 2 * p) by ring,
    neg_sq, Even.neg_pow ⟨n + 1, by ring⟩,
    show 1 - (1 - ρ) * -(1 - 2 * p) = 1 + (1 - ρ) * (1 - 2 * p) by ring]
  set q := 1 - ρ
  have hq0 : 0 < q := sub_pos.mpr hρ₁
  have hq1 : q < 1 := sub_lt_self 1 hρ₀
  have hd2 : 0 < 2 * (1 + q * (1 - 2 * p)) := by nlinarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have hpow : p ^ (2 * n + 1) ≤ (1 - 2 * p) ^ (2 * n + 1) / 3 := by
    have hpow1 := pow_le_pow_left₀ hp (by linarith : p ≤ 1 - 2 * p) (2 * n)
    rw [pow_succ' p (2 * n), pow_succ' (1 - 2 * p) (2 * n)]
    calc p * p ^ (2 * n) ≤ ((1 - 2 * p) / 3) * (1 - 2 * p) ^ (2 * n) :=
          mul_le_mul (by linarith) hpow1 (pow_nonneg hp _) (by positivity)
      _ = (1 - 2 * p) * (1 - 2 * p) ^ (2 * n) / 3 := by ring
  have hfactor1 : p ^ (2 * n + 1) * (1 + p) / (1 - q * p) ≤
      (1 / 2) * (1 - 2 * p) ^ (2 * n + 1) := by
    have hnum : p ^ (2 * n + 1) * (1 + p) ≤ ((1 - 2 * p) ^ (2 * n + 1) / 3) * (6 / 5) :=
      mul_le_mul hpow (by linarith) (by positivity) (by positivity)
    calc p ^ (2 * n + 1) * (1 + p) / (1 - q * p)
        ≤ (((1 - 2 * p) ^ (2 * n + 1) / 3) * (6 / 5)) / (4 / 5) :=
          div_le_div₀ (by positivity) hnum (by norm_num) (by nlinarith)
      _ = (1 / 2) * (1 - 2 * p) ^ (2 * n + 1) := by ring
  have hfactor2 : (3 / 5 : ℝ) * (1 - 2 * p) ^ (2 * n + 1) ≤
      4 * (1 - 2 * p) ^ (2 * n + 2) / (2 * (1 + q * (1 - 2 * p))) := by
    have hnum2 : (3 / 5 : ℝ) * (1 - 2 * p) ^ (2 * n + 1) ≤
        (1 - 2 * p) * (1 - 2 * p) ^ (2 * n + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h12p.le (2 * n + 1))
    rw [pow_succ' (1 - 2 * p) (2 * n + 1)]
    calc (3 / 5 : ℝ) * (1 - 2 * p) ^ (2 * n + 1)
        ≤ (1 - 2 * p) * (1 - 2 * p) ^ (2 * n + 1) := hnum2
      _ = (4 * ((1 - 2 * p) * (1 - 2 * p) ^ (2 * n + 1))) / 4 := by ring
      _ ≤ (4 * ((1 - 2 * p) * (1 - 2 * p) ^ (2 * n + 1))) / (2 * (1 + q * (1 - 2 * p))) :=
          div_le_div_of_nonneg_left (by positivity) hd2 (by nlinarith)
  have hlt_core : p ^ (2 * n + 1) * (1 + p) / (1 - q * p) <
      4 * (1 - 2 * p) ^ (2 * n + 2) / (2 * (1 + q * (1 - 2 * p))) :=
    hfactor1.trans_lt ((mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 3 / 5)
      (pow_pos h12p _)).trans_le hfactor2)
  have hlt_full : p ^ (2 * n + 2) * (1 - p ^ 2) / (1 - q * p) <
      (1 - 2 * p) ^ (2 * n + 2) * (1 - (1 - 2 * p) ^ 2) / (2 * (1 + q * (1 - 2 * p))) := by
    rw [show p ^ (2 * n + 2) * (1 - p ^ 2) / (1 - q * p) =
        (p * (1 - p)) * (p ^ (2 * n + 1) * (1 + p) / (1 - q * p)) by
        rw [pow_succ p (2 * n + 1)]; ring,
      show (1 - 2 * p) ^ (2 * n + 2) * (1 - (1 - 2 * p) ^ 2) / (2 * (1 + q * (1 - 2 * p))) =
        (p * (1 - p)) * (4 * (1 - 2 * p) ^ (2 * n + 2) / (2 * (1 + q * (1 - 2 * p)))) by ring]
    exact mul_lt_mul_of_pos_left hlt_core (mul_pos hp_pos hr)
  exact mul_neg_of_pos_of_neg hpre (sub_neg.mpr hlt_full)

theorem erratum3_case2_counterexample :
    1 - (9 / 10 : ℝ) < |(1 / 10 : ℝ) - 9 / 10| ∧ IsVolatileSource 2 (1 / 10 : ℝ) (9 / 10) ∧
    lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 0 = 45 / 133 ∧
    lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 1 = 7407 / 26600 ∧
    lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 1 <
      lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 0 ∧
    ∀ lam : ℝ, ¬(lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 0 < lam ∧
      lam ≤ lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 1) := by
  have h0 : lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 0 = 45 / 133 := by
    rw [lambdaThreshCase2Even_def, avgMaoiiCase2EvenClosed_def, avgMaoiiCase2EvenClosed_def]
    norm_num
  have h1 : lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 1 = 7407 / 26600 := by
    rw [lambdaThreshCase2Even_def, avgMaoiiCase2EvenClosed_def, avgMaoiiCase2EvenClosed_def]
    norm_num
  have hlt : lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 1 <
      lambdaThreshCase2Even (1 / 10) (9 / 10) (1 / 2) 0 := by rw [h0, h1]; norm_num
  refine ⟨by norm_num, by rw [isVolatileSource_iff]; norm_num, h0, h1, hlt, fun lam ⟨hla, hlb⟩ ↦ ?_⟩
  linarith

private theorem case2_even_cost_succ_sub (p r ρ lam : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    (avgMaoiiCase2EvenClosed p r ρ (k + 1) + lam / (2 - (1 - ρ) ^ (k + 1))) -
      (avgMaoiiCase2EvenClosed p r ρ k + lam / (2 - (1 - ρ) ^ k)) =
      (1 / (2 - (1 - ρ) ^ k) - 1 / (2 - (1 - ρ) ^ (k + 1))) *
        (lambdaThreshCase2Even p r ρ k - lam) := by
  have hdiff : 1 / (2 - (1 - ρ) ^ k) - 1 / (2 - (1 - ρ) ^ (k + 1)) ≠ 0 := by
    have hden0 : 2 - (1 - ρ) ^ k ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k).ne'
    have hden1 : 2 - (1 - ρ) ^ (k + 1) ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le (k + 1)).ne'
    have h1ρ : (1 - ρ) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hρ₁.ne')
    rw [one_div, one_div, inv_sub_inv hden0 hden1,
      show 2 - (1 - ρ) ^ (k + 1) - (2 - (1 - ρ) ^ k) = ρ * (1 - ρ) ^ k by rw [pow_succ]; ring]
    exact div_ne_zero (mul_ne_zero hρ₀.ne' h1ρ) (mul_ne_zero hden0 hden1)
  rw [lambdaThreshCase2Even_def, mul_sub, mul_div_cancel₀ _ hdiff]
  ring

private theorem case2_even_d_diff_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    0 < 1 / (2 - (1 - ρ) ^ k) - 1 / (2 - (1 - ρ) ^ (k + 1)) := by
  have hden0 := two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k
  have hden1 := two_sub_one_sub_pow_pos hρ₀.le hρ₁.le (k + 1)
  have h1ρ : 0 < (1 - ρ) ^ k := pow_pos (sub_pos.mpr hρ₁) k
  rw [one_div, one_div, inv_sub_inv hden0.ne' hden1.ne',
    show 2 - (1 - ρ) ^ (k + 1) - (2 - (1 - ρ) ^ k) = ρ * (1 - ρ) ^ k by rw [pow_succ]; ring]
  exact div_pos (mul_pos hρ₀ h1ρ) (mul_pos hden0 hden1)

private theorem tendsto_case2_even_cost {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (lam : ℝ) :
    let aInf : ℝ := 1 / (2 * r) + (1 / 2) * (
      (ρ * (p - r) * (1 + (p - r)) / (1 - (1 - ρ) * (p - r) ^ 2)) / (2 * r) -
      (ρ * (1 - r) * (1 + (1 - r)) / (1 - (1 - ρ) * (1 - r) ^ 2)) / r)
    Tendsto (fun k : ℕ ↦ avgMaoiiCase2EvenClosed p r ρ k + lam / (2 - (1 - ρ) ^ k))
      atTop (nhds (aInf + lam / 2)) := by
  intro aInf
  have habs1 : |p - r| < 1 := abs_p_sub_r_lt_one 2 le_rfl hp hr hr1 hpr
  have habs2 : |1 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hq : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁.le
  have hq1 : |(1 - ρ) * (p - r) ^ 2| < 1 := by
    rw [abs_mul, abs_of_nonneg h1ρ_nn, abs_of_nonneg (sq_nonneg _)]
    have : (p - r) ^ 2 < 1 := by nlinarith [abs_nonneg (p - r), abs_lt.mp habs1]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans_lt this
  have hq2 : |(1 - ρ) * (1 - r) ^ 2| < 1 := by
    rw [abs_mul, abs_of_nonneg h1ρ_nn, abs_of_nonneg (sq_nonneg _)]
    have : (1 - r) ^ 2 < 1 := by nlinarith [abs_nonneg (1 - r), abs_lt.mp habs2]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans_lt this
  have hden_tend : Tendsto (fun k : ℕ ↦ 2 - (1 - ρ) ^ k) atTop (nhds 2) := by
    simpa using
      (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq)
  have hinv_tend := tendsto_const_nhds (x := (1 : ℝ)).div hden_tend (by norm_num)
  have hlam_tend := tendsto_const_nhds (x := lam).div hden_tend (by norm_num)
  have ha_tend : Tendsto (fun k : ℕ ↦ avgMaoiiCase2EvenClosed p r ρ k) atTop (nhds aInf) := by
    simp_rw [← avgMaoiiCase2Even_eq_closed hp hr hr1 hpr hρ₀ hρ₁,
      avgMaoiiCase2Even_eq_simplified hp hr hr1 hpr hρ₀ hρ₁]
    set c1 := ρ * (p - r) * (1 + (p - r)) / (1 - (1 - ρ) * (p - r) ^ 2)
    set c2 := ρ * (1 - r) * (1 + (1 - r)) / (1 - (1 - ρ) * (1 - r) ^ 2)
    have ht1 := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq1).const_mul
      (ρ ^ 2 * (p - r) ^ 2)).div_const ((1 - (1 - ρ) * (p - r) ^ 2) * (1 - (1 - ρ) * (p - r)))
    have ht2 := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq2).const_mul
      (ρ ^ 2 * (1 - r) ^ 2)).div_const ((1 - (1 - ρ) * (1 - r) ^ 2) * (1 - (1 - ρ) * (1 - r)))
    have hb1 : Tendsto (fun k : ℕ ↦ (c1 - ρ ^ 2 * (p - r) ^ 2 * ((1 - ρ) * (p - r) ^ 2) ^ k /
        ((1 - (1 - ρ) * (p - r) ^ 2) * (1 - (1 - ρ) * (p - r)))) / (2 * r))
        atTop (nhds (c1 / (2 * r))) := by
      simpa using ((tendsto_const_nhds (x := c1)).sub ht1).div_const (2 * r)
    have hb2 : Tendsto (fun k : ℕ ↦ (c2 - ρ ^ 2 * (1 - r) ^ 2 * ((1 - ρ) * (1 - r) ^ 2) ^ k /
        ((1 - (1 - ρ) * (1 - r) ^ 2) * (1 - (1 - ρ) * (1 - r)))) / r)
        atTop (nhds (c2 / r)) := by
      simpa using ((tendsto_const_nhds (x := c2)).sub ht2).div_const r
    simpa [aInf, c1, c2] using tendsto_const_nhds.add (hinv_tend.mul (hb1.sub hb2))
  exact ha_tend.add hlam_tend

private theorem case2_two_mul_inf_sub_zero_gt {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (_habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource 2 p r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    let aInf : ℝ := 1 / (2 * r) + (1 / 2) * (
      (ρ * (p - r) * (1 + (p - r)) / (1 - (1 - ρ) * (p - r) ^ 2)) / (2 * r) -
      (ρ * (1 - r) * (1 + (1 - r)) / (1 - (1 - ρ) * (1 - r) ^ 2)) / r)
    1 / (2 * r) < 2 * aInf - avgMaoiiCase2EvenClosed p r ρ 0 := by
  intro aInf
  obtain ⟨hp_pos, hp5, rfl⟩ := case2_param_bounds hr1 hpr hvol
  have h12p : 0 < 1 - 2 * p := by linarith
  have hd1_sq : 0 < 1 - (1 - ρ) * (1 - 2 * p) ^ 2 := by nlinarith [sq_nonneg (1 - 2 * p)]
  have hd1 : 0 < 1 + (1 - ρ) * (1 - 2 * p) := by nlinarith
  have hd2_sq : 0 < 1 - (1 - ρ) * p ^ 2 := by nlinarith [sq_nonneg p]
  have hd2 : 0 < 1 - (1 - ρ) * p := by nlinarith
  have hr_ne : (1 - p) ≠ 0 := hr.ne'
  have hdiff_eq : 2 * aInf - avgMaoiiCase2EvenClosed p (1 - p) ρ 0 - 1 / (2 * (1 - p)) =
      (ρ ^ 2 / (1 - p)) * (
        (1 - 2 * p) ^ 2 / (2 * (1 - (1 - ρ) * (1 - 2 * p) ^ 2) * (1 + (1 - ρ) * (1 - 2 * p))) -
        p ^ 2 / ((1 - (1 - ρ) * p ^ 2) * (1 - (1 - ρ) * p))) := by
    rw [← avgMaoiiCase2Even_eq_closed hp hr hr1 hpr hρ₀ hρ₁ 0,
      avgMaoiiCase2Even_eq_simplified hp hr hr1 hpr hρ₀ hρ₁ 0]
    dsimp only [aInf]
    rw [pow_zero, pow_zero, pow_zero, mul_one, mul_one,
      show p - (1 - p) = -(1 - 2 * p) by ring, show 1 - (1 - p) = p by ring, neg_sq,
      show 1 - (1 - ρ) * -(1 - 2 * p) = 1 + (1 - ρ) * (1 - 2 * p) by ring]
    set d1 := 1 - (1 - ρ) * (1 - 2 * p) ^ 2
    set d2 := 1 + (1 - ρ) * (1 - 2 * p)
    set d3 := 1 - (1 - ρ) * p ^ 2
    set d4 := 1 - (1 - ρ) * p
    have hd1' : d1 ≠ 0 := hd1_sq.ne'
    have hd2' : d2 ≠ 0 := hd1.ne'
    have hd3' : d3 ≠ 0 := hd2_sq.ne'
    have hd4' : d4 ≠ 0 := hd2.ne'
    field_simp [hr_ne, hd1', hd2', hd3', hd4']
    dsimp only [d1, d2, d3, d4]
    ring
  rw [← sub_pos, hdiff_eq]
  have hpre : 0 < ρ ^ 2 / (1 - p) := div_pos (sq_pos_of_pos hρ₀) hr
  have hnum : 9 * p ^ 2 ≤ (1 - 2 * p) ^ 2 := by
    calc 9 * p ^ 2 = (3 * p) ^ 2 := by ring
      _ ≤ (1 - 2 * p) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hden_ub : 2 * (1 - (1 - ρ) * (1 - 2 * p) ^ 2) * (1 + (1 - ρ) * (1 - 2 * p)) < 4 := by
    have h1 : 1 - (1 - ρ) * (1 - 2 * p) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * p)]
    have h2 : 1 + (1 - ρ) * (1 - 2 * p) < 2 := by nlinarith
    nlinarith
  have hden_lb : (1 / 2 : ℝ) ≤ (1 - (1 - ρ) * p ^ 2) * (1 - (1 - ρ) * p) := by
    have h1 : (24 / 25 : ℝ) ≤ 1 - (1 - ρ) * p ^ 2 := by nlinarith [sq_nonneg p]
    have h2 : (4 / 5 : ℝ) ≤ 1 - (1 - ρ) * p := by nlinarith
    nlinarith
  have hterm1 : (9 / 4 : ℝ) * p ^ 2 <
      (1 - 2 * p) ^ 2 / (2 * (1 - (1 - ρ) * (1 - 2 * p) ^ 2) * (1 + (1 - ρ) * (1 - 2 * p))) :=
    calc (9 / 4 : ℝ) * p ^ 2 = (9 * p ^ 2) / 4 := by ring
      _ ≤ (1 - 2 * p) ^ 2 / 4 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ < _ := div_lt_div_of_pos_left (sq_pos_of_pos h12p) (by positivity) hden_ub
  have hterm2 : p ^ 2 / ((1 - (1 - ρ) * p ^ 2) * (1 - (1 - ρ) * p)) ≤ 2 * p ^ 2 :=
    calc p ^ 2 / ((1 - (1 - ρ) * p ^ 2) * (1 - (1 - ρ) * p))
        ≤ p ^ 2 / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (sq_nonneg p) (by norm_num) hden_lb
      _ = 2 * p ^ 2 := by ring
  have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp_pos
  exact mul_pos hpre (sub_pos.mpr (hterm2.trans_lt (by linarith)))

/-- Strict optimality dichotomy for positive even thresholds `2n` (`1 ≤ n`) in the oscillating
volatile regime: either `0` or `∞` strictly beats every `2n` (`1 ≤ n`). -/
theorem optimal_evenThreshold_dichotomy_strict {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource 2 p r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (lam : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (avgMaoiiCase2EvenClosed p r ρ 0 + lam ≤ 1 / (2 * r) →
      avgMaoiiCase2EvenClosed p r ρ 0 + lam <
        avgMaoiiCase2EvenClosed p r ρ n + lam / (2 - (1 - ρ) ^ n)) ∧
    (1 / (2 * r) ≤ avgMaoiiCase2EvenClosed p r ρ 0 + lam →
      1 / (2 * r) < avgMaoiiCase2EvenClosed p r ρ n + lam / (2 - (1 - ρ) ^ n)) := by
  have hanti := lambdaThreshCase2Even_strictAnti hp hr hr1 hpr habs hvol hρ₀ hρ₁
  let cost : ℕ → ℝ := fun k ↦ avgMaoiiCase2EvenClosed p r ρ k + lam / (2 - (1 - ρ) ^ k)
  have hcost0 : cost 0 = avgMaoiiCase2EvenClosed p r ρ 0 + lam := by simp [cost]; norm_num
  set aInf : ℝ := 1 / (2 * r) + (1 / 2) * (
    (ρ * (p - r) * (1 + (p - r)) / (1 - (1 - ρ) * (p - r) ^ 2)) / (2 * r) -
    (ρ * (1 - r) * (1 + (1 - r)) / (1 - (1 - ρ) * (1 - r) ^ 2)) / r)
  have htend := tendsto_case2_even_cost hp hr hr1 hpr hρ₀ hρ₁ lam
  have h2inf := case2_two_mul_inf_sub_zero_gt hp hr hr1 hpr habs hvol hρ₀ hρ₁
  rcases le_or_gt lam (lambdaThreshCase2Even p r ρ n) with hle | hgt
  · have hstrict : cost 0 < cost n := by
      have h01 : cost 0 < cost 1 := by
        rw [← sub_pos, case2_even_cost_succ_sub p r ρ lam hρ₀ hρ₁ 0]
        exact mul_pos (case2_even_d_diff_pos hρ₀ hρ₁ 0) (sub_pos.mpr (hle.trans_lt (hanti hn)))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
      have h1n : cost 1 ≤ cost n := by
        clear hn
        subst hd
        induction d with
        | zero => rw [add_zero]
        | succ d ih =>
          refine le_trans (ih (hle.trans (hanti.antitone (by omega)))) ?_
          rw [← add_assoc, ← sub_nonneg, case2_even_cost_succ_sub p r ρ lam hρ₀ hρ₁ (1 + d)]
          exact mul_nonneg (case2_even_d_diff_pos hρ₀ hρ₁ _).le
            (sub_nonneg.mpr (hle.trans (hanti.antitone (by omega))))
      exact h01.trans_le h1n
    rw [hcost0] at hstrict
    exact ⟨fun _ ↦ hstrict, fun h2 ↦ h2.trans_lt hstrict⟩
  · have htail_anti : StrictAnti (fun m : ℕ ↦ cost (n + m)) := by
      refine strictAnti_nat_of_succ_lt fun m ↦ ?_
      rw [← add_assoc, ← sub_neg, case2_even_cost_succ_sub p r ρ lam hρ₀ hρ₁ (n + m)]
      exact mul_neg_of_pos_of_neg (case2_even_d_diff_pos hρ₀ hρ₁ _)
        (sub_neg.mpr ((hanti.antitone (Nat.le_add_right n m)).trans_lt hgt))
    have htend_shift : Tendsto (fun m : ℕ ↦ cost (n + m)) atTop (nhds (aInf + lam / 2)) :=
      htend.comp ((tendsto_add_atTop_nat n).congr fun m ↦ add_comm m n)
    have hlt_inf : aInf + lam / 2 < cost n :=
      (htail_anti.antitone.le_of_tendsto htend_shift 1).trans_lt
        (by simpa using htail_anti Nat.zero_lt_one)
    exact ⟨fun h1 ↦ (by dsimp only [aInf] at h2inf ⊢; linarith :
        avgMaoiiCase2EvenClosed p r ρ 0 + lam < aInf + lam / 2).trans hlt_inf,
      fun h2 ↦ (by dsimp only [aInf] at h2inf ⊢; linarith :
        1 / (2 * r) < aInf + lam / 2).trans hlt_inf⟩

/-- **Erratum 3 / Theorem 6 repair**: Over `{2n : n ∈ ℕ} ∪ {∞}`, no positive even threshold
`2n` (`1 ≤ n`) can beat `min (a^0 + λ d^0) (1 / (2r))`; the optimal policy is always either `0`
or the infinite threshold (`1 / (2r)`). -/
theorem optimal_evenThreshold_dichotomy {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource 2 p r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (lam : ℝ) (n : ℕ) :
    min (avgMaoiiCase2EvenClosed p r ρ 0 + lam) ((1 : ℝ) / (2 * r)) ≤
      avgMaoiiCase2EvenClosed p r ρ n + lam / (2 - (1 - ρ) ^ n) := by
  cases n with
  | zero => norm_num
  | succ m =>
    have hdich := optimal_evenThreshold_dichotomy_strict hp hr hr1 hpr habs hvol hρ₀ hρ₁ lam
      (Nat.succ_pos m)
    rcases le_total (avgMaoiiCase2EvenClosed p r ρ 0 + lam) (1 / (2 * r)) with h1 | h2
    · exact (min_le_left _ _).trans (hdich.1 h1).le
    · exact (min_le_right _ _).trans (hdich.2 h2).le

end IntersectionAndOptimality

/-! ### Section 4: Algorithm 1 Convergence, Remark 2 Step-Size Condition, and Erratum 5 -/

section AlgorithmAndStepSize

/-- Repaired step operator for Algorithm 1, guarding the floor increment with `max 1 ...` so each
iteration strictly advances toward `n^*`. -/
def repairedThresholdStep (N : ℕ) (p r ρ lam α : ℝ) (n : ℕ) : ℕ :=
  n + max 1 (Int.toNat ⌊α * (lam - lambdaThreshCase1 N p r ρ n)⌋)

theorem repairedThresholdStep_def (N : ℕ) (p r ρ lam α : ℝ) (n : ℕ) :
    repairedThresholdStep N p r ρ lam α n =
      n + max 1 (Int.toNat ⌊α * (lam - lambdaThreshCase1 N p r ρ n)⌋) := rfl

/-- Unguarded step operator from Algorithm 1 of `arXiv:2210.09681v1`. -/
def paperThresholdStep (N : ℕ) (p r ρ lam α : ℝ) (n : ℕ) : ℕ :=
  n + Int.toNat ⌊α * (lam - lambdaThreshCase1 N p r ρ n)⌋

theorem paperThresholdStep_def (N : ℕ) (p r ρ lam α : ℝ) (n : ℕ) :
    paperThresholdStep N p r ρ lam α n =
      n + Int.toNat ⌊α * (lam - lambdaThreshCase1 N p r ρ n)⌋ := rfl

private theorem exists_unique_opt_thresh_idx (N : ℕ) (hN : 2 ≤ N) {p r ρ lam : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : |p - r| ≤ 1 - r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlam₀ : lambdaThreshCase1 N p r ρ 0 < lam)
    (hlam_lim : lam < lambdaLimit N r ρ) :
    ∃ nStar : ℕ,
      lambdaThreshCase1 N p r ρ nStar < lam ∧ lam ≤ lambdaThreshCase1 N p r ρ (nStar + 1) ∧
      ∀ m : ℕ, lambdaThreshCase1 N p r ρ m < lam ∧
        lam ≤ lambdaThreshCase1 N p r ρ (m + 1) → m = nStar := by
  classical
  have htend := tendsto_lambdaThreshCase1 N hN hp hr hr1 hpr hρ₀ hρ₁.le
  have hex : ∃ k : ℕ, lam ≤ lambdaThreshCase1 N p r ρ k := by
    obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds hlam_lim)).exists
    exact ⟨k, hk.le⟩
  set k₀ := Nat.find hex
  have hk₀_spec : lam ≤ lambdaThreshCase1 N p r ρ k₀ := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0] at hk₀_spec
    linarith
  obtain ⟨nStar, hnStar⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
  have h1 : lambdaThreshCase1 N p r ρ nStar < lam :=
    lt_of_not_ge (Nat.find_min hex (by omega))
  have h2 : lam ≤ lambdaThreshCase1 N p r ρ (nStar + 1) := by
    rw [← Nat.succ_eq_add_one, ← hnStar]
    exact hk₀_spec
  have hmono := lambdaThreshCase1_strictMono N hN hp hr hr1 hpr habs hρ₀ hρ₁
  refine ⟨nStar, h1, h2, fun m ⟨hm1, hm2⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hm2.trans (hmono.monotone (Nat.succ_le_of_lt hlt))) (not_le_of_gt h1)
  · exact absurd (h2.trans (hmono.monotone (Nat.succ_le_of_lt hgt))) (not_le_of_gt hm1)

private theorem sum_ico_succ_sub {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    (∑ m ∈ Finset.Ico a b, (f (m + 1) - f m)) = f b - f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]; ring

/-- **Algorithm 1 convergence**: Under the repaired step condition
`∀ m, α * (λ(a_{m+1}) - λ(a_m)) < 1` (`0 < α`), iterating `repairedThresholdStep` from `0`
stays strictly below `n^* + 1` and reaches the unique optimal threshold index `n^*` in at most
`n^*` steps (`< n^* + 1`). -/
theorem repairedThresholdAlg_terminates (N : ℕ) (hN : 2 ≤ N) {p r ρ lam α : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : |p - r| ≤ 1 - r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlam₀ : lambdaThreshCase1 N p r ρ 0 < lam)
    (hlam_lim : lam < lambdaLimit N r ρ) (hα₀ : 0 < α)
    (hα_step : ∀ m : ℕ, α * (lambdaThreshCase1 N p r ρ (m + 1) -
      lambdaThreshCase1 N p r ρ m) < 1) :
    ∃ nStar : ℕ,
      lambdaThreshCase1 N p r ρ nStar < lam ∧ lam ≤ lambdaThreshCase1 N p r ρ (nStar + 1) ∧
      (∀ m : ℕ, lambdaThreshCase1 N p r ρ m < lam ∧
        lam ≤ lambdaThreshCase1 N p r ρ (m + 1) → m = nStar) ∧
      ∃ t ≤ nStar,
        (repairedThresholdStep N p r ρ lam α)^[t] 0 = nStar ∧
        ∀ s ≤ t, (repairedThresholdStep N p r ρ lam α)^[s] 0 < nStar + 1 ∧
          lambdaThreshCase1 N p r ρ ((repairedThresholdStep N p r ρ lam α)^[s] 0) < lam := by
  classical
  obtain ⟨nStar, hlt_lam, hle_lam, huniq⟩ :=
    exists_unique_opt_thresh_idx N hN hp hr hr1 hpr habs hρ₀ hρ₁ hlam₀ hlam_lim
  have hmono := lambdaThreshCase1_strictMono N hN hp hr hr1 hpr habs hρ₀ hρ₁
  set step := repairedThresholdStep N p r ρ lam α
  have hstep_ge : ∀ m : ℕ, m + 1 ≤ step m := fun m ↦ by
    dsimp only [step]
    rw [repairedThresholdStep_def]
    omega
  have hstep_le : ∀ n : ℕ, n < nStar → step n ≤ nStar := by
    intro n hn
    have hfl_lt : ⌊α * (lam - lambdaThreshCase1 N p r ρ n)⌋ < ((nStar + 1 - n : ℕ) : ℤ) := by
      rw [Int.floor_lt]
      have hne : (Finset.Ico n (nStar + 1)).Nonempty := ⟨n, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have hsum_lt : (∑ m ∈ Finset.Ico n (nStar + 1),
          α * (lambdaThreshCase1 N p r ρ (m + 1) - lambdaThreshCase1 N p r ρ m)) <
          ∑ _m ∈ Finset.Ico n (nStar + 1), (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne fun m _ ↦ hα_step m
      rw [← Finset.mul_sum, sum_ico_succ_sub (by omega : n ≤ nStar + 1),
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hsum_lt
      have hdiff_le : α * (lam - lambdaThreshCase1 N p r ρ n) ≤
          α * (lambdaThreshCase1 N p r ρ (nStar + 1) - lambdaThreshCase1 N p r ρ n) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hle_lam _) hα₀.le
      exact_mod_cast (hdiff_le.trans_lt hsum_lt)
    have htoNat_le : Int.toNat ⌊α * (lam - lambdaThreshCase1 N p r ρ n)⌋ ≤ nStar - n := by omega
    dsimp only [step]
    rw [repairedThresholdStep_def]
    omega
  have hiter_ge : ∀ s : ℕ, s ≤ step^[s] 0 := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [Function.iterate_succ_apply']; have := hstep_ge (step^[s] 0); omega
  have hex_ge : ∃ s : ℕ, nStar ≤ step^[s] 0 := ⟨nStar, hiter_ge nStar⟩
  set t := Nat.find hex_ge
  have ht_le : t ≤ nStar := Nat.find_min' hex_ge (hiter_ge nStar)
  have ht_ge : nStar ≤ step^[t] 0 := Nat.find_spec hex_ge
  have hs_lt : ∀ s < t, step^[s] 0 < nStar := fun s hst ↦ lt_of_not_ge (Nat.find_min hex_ge hst)
  have ht_eq : step^[t] 0 = nStar := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0] at ht_ge ⊢; simp at ht_ge ⊢; omega
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
      rw [hs] at ht_ge ⊢
      rw [Function.iterate_succ_apply'] at ht_ge ⊢
      exact le_antisymm (hstep_le _ (hs_lt s (by omega))) ht_ge
  refine ⟨nStar, hlt_lam, hle_lam, huniq, t, ht_le, ht_eq, fun s hst ↦ ?_⟩
  have hs_le : step^[s] 0 ≤ nStar := by
    rcases lt_or_eq_of_le hst with hlt | rfl
    · exact (hs_lt s hlt).le
    · exact ht_eq.le
  refine ⟨Nat.lt_succ_of_le hs_le, ?_⟩
  rcases lt_or_eq_of_le hs_le with hlt | heq
  · exact (hmono hlt).trans hlt_lam
  · rwa [heq]

/-- **Erratum 5**: At `N = 5, p = 3 / 25, r = 11 / 50, ρ = 1 / 2, α = 3 / 2`, Remark 2's
condition `α < 1 / ((1 - r) ^ 2 - (p - r) ^ 2)` holds (`3 / 2 < 625 / 374`), yet:
1. `1 < α * (λ(a_1) - λ(a_0))`, refuting Remark 2's claim that `α < k / (λ(a_{n+k}) - λ(a_n))`;
2. At `λ = 21 / 10` (`n^* = 1`, since `λ(a_1) < 21 / 10 ≤ λ(a_2)`), the unguarded step
   `paperThresholdStep` from `0` jumps over `1` to `2` (`21 / 10 < λ(a_2)`);
3. At `λ' = λ(a_0) + 1 / 10`, the unguarded increment `Int.toNat ⌊α * (λ' - λ(a_0))⌋ = 0` stalls
   at `0`, and at `α' = 1 / 2 < 625 / 374` and `λ'' = 3 / 2` (`n^* = 1`), `paperThresholdStep`
   from `0` remains fixed at `0` forever. -/
theorem erratum5_remark2_counterexample :
    IsVolatileSource 5 (3 / 25 : ℝ) (11 / 50) ∧ |(3 / 25 : ℝ) - 11 / 50| ≤ 1 - 11 / 50 ∧
    (3 / 2 : ℝ) < 1 / ((1 - (11 / 50 : ℝ)) ^ 2 - ((3 / 25 : ℝ) - 11 / 50) ^ 2) ∧
    1 < (3 / 2 : ℝ) * (lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 1 -
      lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 0) ∧
    (lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 1 < (21 / 10 : ℝ) ∧
      (21 / 10 : ℝ) ≤ lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 2 ∧
      paperThresholdStep 5 (3 / 25) (11 / 50) (1 / 2) (21 / 10) (3 / 2) 0 = 2 ∧
      (21 / 10 : ℝ) < lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 2) ∧
    (let lam' := lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 0 + 1 / 10;
      Int.toNat ⌊(3 / 2 : ℝ) * (lam' - lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 0)⌋ = 0 ∧
      paperThresholdStep 5 (3 / 25) (11 / 50) (1 / 2) lam' (3 / 2) 0 = 0 ∧
      repairedThresholdStep 5 (3 / 25) (11 / 50) (1 / 2) lam' (3 / 2) 0 = 1) ∧
    ((1 / 2 : ℝ) < 1 / ((1 - (11 / 50 : ℝ)) ^ 2 - ((3 / 25 : ℝ) - 11 / 50) ^ 2) ∧
      lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 1 < (3 / 2 : ℝ) ∧
      (3 / 2 : ℝ) ≤ lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 2 ∧
      paperThresholdStep 5 (3 / 25) (11 / 50) (1 / 2) (3 / 2) (1 / 2) 0 = 0) := by
  have hl0 : lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 0 = 880 / 1281 := by
    rw [lambdaThreshCase1_closed 5 (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 0, lambdaLimit_def]
    norm_num
  have hl1 : lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 1 = 45727 / 32025 := by
    rw [lambdaThreshCase1_closed 5 (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 1, lambdaLimit_def]
    norm_num
  have hl2 : lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 2 = 71260409 / 32291875 := by
    rw [lambdaThreshCase1_closed 5 (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 2, lambdaLimit_def]
    norm_num
  have hfl1 : ⌊(3 / 2 : ℝ) * ((21 / 10 : ℝ) - lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 0)⌋ =
      (2 : ℤ) := by rw [hl0, Int.floor_eq_iff]; norm_num
  have hfl2 : ⌊(3 / 2 : ℝ) * ((lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 0 + 1 / 10) -
      lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 0)⌋ = (0 : ℤ) := by
    rw [Int.floor_eq_iff]; norm_num
  have hfl3 : ⌊(1 / 2 : ℝ) * ((3 / 2 : ℝ) - lambdaThreshCase1 5 (3 / 25) (11 / 50) (1 / 2) 0)⌋ =
      (0 : ℤ) := by rw [hl0, Int.floor_eq_iff]; norm_num
  refine ⟨by rw [isVolatileSource_iff]; norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hl0, hl1]; norm_num
  · refine ⟨by rw [hl1]; norm_num, by rw [hl2]; norm_num, ?_, by rw [hl2]; norm_num⟩
    rw [paperThresholdStep_def, hfl1]; decide
  · dsimp only
    refine ⟨by rw [hfl2]; decide, ?_, ?_⟩
    · rw [paperThresholdStep_def, hfl2]; decide
    · rw [repairedThresholdStep_def, hfl2]; decide
  · refine ⟨by norm_num, by rw [hl1]; norm_num, by rw [hl2]; norm_num, ?_⟩
    rw [paperThresholdStep_def, hfl3]; decide

/-! ### Benchmark Sanity Checks -/

theorem benchmark_case1_steady_state :
    ∑' i, stationaryDistCase1 (1 / 2) 1 i *
      dtmcStepProb (fun k ↦ decide (1 ≤ k)) (1 / 2) i 0 = 1 / 3 ∧
    avgActiveCase1 (1 / 2) 1 = 2 / 3 := by
  refine ⟨?_, ?_⟩
  · rw [stationaryDistCase1_balance (by norm_num) (by norm_num) 1 0, stationaryDistCase1_apply]
    norm_num
  · rw [avgActiveCase1_eq (by norm_num) (by norm_num) 1]; norm_num

theorem benchmark_case2_steady_state :
    ∑' i, stationaryDistCase2Even (1 / 2) 1 i *
      dtmcStepProb (fun m ↦ decide (2 ≤ m ∨ m % 2 = 1)) (1 / 2) i 0 = 1 / 3 ∧
    avgActiveCase2Even (1 / 2) 1 = 2 / 3 := by
  refine ⟨?_, ?_⟩
  · rw [stationaryDistCase2Even_balance (ρ := 1 / 2) (by norm_num) (by norm_num) 1 0,
      stationaryDistCase2Even_apply]
    norm_num
  · rw [avgActiveCase2Even_eq (by norm_num) (by norm_num) 1]; norm_num

end AlgorithmAndStepSize

end Papers.arxiv_2210_09681

end
