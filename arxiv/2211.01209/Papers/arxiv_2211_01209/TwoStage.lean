module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason R. Calbert, Ryan E. Dougherty, "Upper
   Bounds for Covering Arrays of Higher Index", arXiv:2211.01209 (v2),
   https://arxiv.org/abs/2211.01209v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2211_01209.Basic
public import Papers.arxiv_2211_01209.LambertWBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two-Stage Alteration Bounds for Index-Two Covering Arrays

This module formalizes under standard Lean axioms the two-stage alteration upper bounds on
index-two covering array numbers $\mathsf{CAN}_2(t, k, v)$ from Mason R. Calbert and Ryan E.
Dougherty, *Upper Bounds for Covering Arrays of Higher Index* (`arXiv:2211.01209v2`), together with
the exact derivative and global minimization analysis on $[0, \infty)$, the sharp $t < k$ domain
characterization for the $W_{-1}$ branch, and a compiling counterexample for the boundary case
$k = t$.

## Main declarations

- `Papers.arxiv_2211_01209.twoStageLambdaTwoArg`,
  `Papers.arxiv_2211_01209.twoStageLambdaTwoRows`,
  `Papers.arxiv_2211_01209.twoStageLambdaTwoMinRows`,
  `Papers.arxiv_2211_01209.twoStageLambdaTwoRows_natCast`.
- `Papers.arxiv_2211_01209.twoStageLambdaTwoArg_self_lt_neg_exp_neg_one`,
  `Papers.arxiv_2211_01209.not_exists_mul_exp_eq_twoStageLambdaTwoArg_self`,
  `Papers.arxiv_2211_01209.twoStageLambdaTwoArg_two_two_two_counterexample`,
  `Papers.arxiv_2211_01209.twoStageLambdaTwoArg_lt_zero`,
  `Papers.arxiv_2211_01209.neg_exp_neg_one_lt_twoStageLambdaTwoArg`,
  `Papers.arxiv_2211_01209.neg_exp_neg_one_lt_twoStageLambdaTwoArg_iff`.
- `Papers.arxiv_2211_01209.hasDerivAt_twoStageLambdaTwoRows`,
  `Papers.arxiv_2211_01209.deriv_twoStageLambdaTwoRows_eq_zero`,
  `Papers.arxiv_2211_01209.twoStageLambdaTwoRows_monoOn_Ici`,
  `Papers.arxiv_2211_01209.twoStageLambdaTwoRows_min_le`,
  `Papers.arxiv_2211_01209.twoStageLambdaTwoRows_neg_pow_lt_zero`.
- `Papers.arxiv_2211_01209.coveringArrayNumber_two_le_twoStage_lambertWNeg`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_two_le_twoStage_lambertWNeg_expanded`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_two_le_twoStage_log`,
  `Papers.arxiv_2211_01209.intended_domain_twoStageLambdaTwo_witness`.

## Source correspondence

Source: `ex_article.tex` (`arXiv:2211.01209v2`), Section 6:
- Theorem 6.1 (lines 514–547): `twoStageLambdaTwoArg`,
  `twoStageLambdaTwoRows`, `twoStageLambdaTwoMinRows`, `hasDerivAt_twoStageLambdaTwoRows`,
  `deriv_twoStageLambdaTwoRows_eq_zero`, `twoStageLambdaTwoRows_monoOn_Ici`,
  `twoStageLambdaTwoRows_min_le`, `coveringArrayNumber_two_le_twoStage_lambertWNeg`,
  `coveringArrayNumber_two_le_twoStage_lambertWNeg_expanded`.
- Corollary 6.2 (lines 571–585):
  `coveringArrayNumber_two_le_twoStage_log`.

## Formalization Notes

- **Boundary $k = t$ in Theorem 6.1 (lines 515, 522, 536)**:
  Under $k \ge t \ge 2$ and $v \ge 2$, line 536 asserts that
  $x = -e(1 - p)^{v^t} / (2\binom{k}{t})$ always lies strictly between $-1 / e$ and $0$. When
  $k = t$, $(1 - 1 / v^t)^{v^t} \ge 81 / 256 > 2 / e^2$ for every $t, v \ge 2$, so $x < -e^{-1}$
  lies outside the real domain of $W_{-1}$ (`twoStageLambdaTwoArg_self_lt_neg_exp_neg_one`,
  `not_exists_mul_exp_eq_twoStageLambdaTwoArg_self`,
  `twoStageLambdaTwoArg_two_two_two_counterexample`). Requiring $t < k$ makes $-e^{-1} < x < 0$
  exact (`neg_exp_neg_one_lt_twoStageLambdaTwoArg_iff`) and yields the sharp repaired bound
  `coveringArrayNumber_two_le_twoStage_lambertWNeg`, while the $W_{-1}$-free bound of Corollary
  6.2 (`coveringArrayNumber_two_le_twoStage_log`) holds for all $2 \le t \le k$ and $v \ge 2$
  (including $k = t$).
- **Standing alphabet hypothesis $2 \le v$ (lines 163, 515, 572)**: Theorem 6.1 and Corollary 6.2
  inherit their parameters from Theorem 4.1 (which omitted repeating $2 \le v$ from Lemma 3.1,
  line 163). At $v = 1$, $p = 1$, so $\log(1 - p) = \log 0$ and $\log(1 / (1 - p))$ are undefined
  in $\mathbb{R}$; hence `hv : 2 ≤ v` is retained explicitly.
-/

public section

namespace Papers.arxiv_2211_01209

/-! ### 1. Two-Stage Alteration Objective and Parameters for $\lambda = 2$ -/

section LambdaTwo

/-- The $W_{-1}$ argument $-e (1 - p)^{v^t} / (2 \binom{k}{t})$ for $\lambda = 2$ alteration. -/
noncomputable def twoStageLambdaTwoArg (t k v : ℕ) : ℝ :=
  (-Real.exp 1 * (1 - interactionProb t v) ^ (v ^ t)) / (2 * (k.choose t : ℝ))

/-- Definitional unfolding of `twoStageLambdaTwoArg`. -/
theorem twoStageLambdaTwoArg_def (t k v : ℕ) :
    twoStageLambdaTwoArg t k v =
      (-Real.exp 1 * (1 - interactionProb t v) ^ (v ^ t)) / (2 * (k.choose t : ℝ)) := by rfl

/-- Continuous two-stage row objective
$m + 2 \binom{k}{t} v^t ((1 - p)^m + m p (1 - p)^{m - 1})$ for $\lambda = 2$. -/
noncomputable def twoStageLambdaTwoRows (t k v : ℕ) (m : ℝ) : ℝ :=
  m + 2 * (k.choose t : ℝ) * (v : ℝ) ^ t *
    ((1 - interactionProb t v) ^ m +
      m * interactionProb t v * (1 - interactionProb t v) ^ (m - 1))

/-- Definitional unfolding of `twoStageLambdaTwoRows`. -/
theorem twoStageLambdaTwoRows_def (t k v : ℕ) (m : ℝ) :
    twoStageLambdaTwoRows t k v m =
      m + 2 * (k.choose t : ℝ) * (v : ℝ) ^ t *
        ((1 - interactionProb t v) ^ m +
          m * interactionProb t v * (1 - interactionProb t v) ^ (m - 1)) := by rfl

/-- Stationary first-stage row parameter
$m = \frac{1}{\log(1 - p)} (W_{-1}(x) - (v^t - 1)\log(1 - p) - 1)$ for $\lambda = 2$. -/
noncomputable def twoStageLambdaTwoMinRows (t k v : ℕ) : ℝ :=
  (1 / Real.log (1 - interactionProb t v)) *
    (Real.lambertWNeg (twoStageLambdaTwoArg t k v) -
      ((v : ℝ) ^ t - 1) * Real.log (1 - interactionProb t v) - 1)

/-- Definitional unfolding of `twoStageLambdaTwoMinRows`. -/
theorem twoStageLambdaTwoMinRows_def (t k v : ℕ) :
    twoStageLambdaTwoMinRows t k v =
      (1 / Real.log (1 - interactionProb t v)) *
        (Real.lambertWNeg (twoStageLambdaTwoArg t k v) -
          ((v : ℝ) ^ t - 1) * Real.log (1 - interactionProb t v) - 1) := by rfl

private lemma four_le_nat_pow {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) : 4 ≤ v ^ t :=
  (show 4 = 2 ^ 2 by norm_num) ▸ (Nat.pow_le_pow_right (by norm_num) ht).trans
    (Nat.pow_le_pow_left hv t)

private lemma four_le_real_pow {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) : (4 : ℝ) ≤ (v : ℝ) ^ t := by
  exact_mod_cast four_le_nat_pow ht hv

private lemma pow_mul_interactionProb {t v : ℕ} (hv : 1 ≤ v) :
    (v : ℝ) ^ t * interactionProb t v = 1 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  rw [interactionProb_def]; field_simp [(pow_pos hv_pos t).ne']

/-- Agreement of `twoStageLambdaTwoRows` at positive integers $N \ge 1$ with natural powers. -/
theorem twoStageLambdaTwoRows_natCast {t k v N : ℕ} (hN : 1 ≤ N) :
    twoStageLambdaTwoRows t k v (N : ℝ) =
      (N : ℝ) + 2 * (k.choose t : ℝ) * (v : ℝ) ^ t *
        ((1 - interactionProb t v) ^ N +
          (N : ℝ) * interactionProb t v * (1 - interactionProb t v) ^ (N - 1)) := by
  rw [twoStageLambdaTwoRows_def, Real.rpow_natCast,
    show (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) by rw [← Nat.cast_one, ← Nat.cast_sub hN],
    Real.rpow_natCast]

private lemma one_add_mul_le_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    have hx2 : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    linarith [show (1 + (m : ℝ) * x) * (1 + x) =
      1 + ((m : ℝ) + 1) * x + (m : ℝ) * x ^ 2 by ring]

private lemma one_sub_inv_pow_succ_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hbase_pos : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr ((div_lt_one hn_pos).mpr (by linarith))
    have hratio : 1 - 1 / ((n + 1 : ℕ) : ℝ) =
        (1 - 1 / (n : ℝ)) * (1 + 1 / ((n : ℝ) ^ 2 - 1)) := by
      push_cast; rw [show (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) by ring]
      field_simp [hn_pos.ne', hn1_pos.ne', hnm1_pos.ne']; ring
    have hbern := one_add_mul_le_pow_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) ^ 2 - 1)) n
    have hstep : 1 ≤ (1 - 1 / ((n + 1 : ℕ) : ℝ)) * (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n := by
      have h1 : 1 - 1 / ((n + 1 : ℕ) : ℝ) = (n : ℝ) / ((n : ℝ) + 1) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      have hfr : ((n : ℝ) / ((n : ℝ) + 1)) * (1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) =
          ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (n : ℝ)) / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 1)) := by
        field_simp [hn1_pos.ne', hsq_pos.ne']; ring
      have hprod_gt : 1 ≤ ((n : ℝ) / ((n : ℝ) + 1)) *
          (1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) := by
        rw [hfr, one_le_div (mul_pos hn1_pos hsq_pos)]
        linarith [show ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 1) =
          (n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (n : ℝ) - 1 by ring]
      rw [h1]; exact hprod_gt.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
    exact ((mul_one _).symm.trans_le
      (mul_le_mul_of_nonneg_left hstep (pow_nonneg hbase_pos.le n))).trans_eq
      (by rw [show (1 - 1 / (n : ℝ)) ^ n *
            ((1 - 1 / ((n + 1 : ℕ) : ℝ)) * (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n) =
            ((1 - 1 / (n : ℝ)) ^ n * (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n) *
              (1 - 1 / ((n + 1 : ℕ) : ℝ)) by ring, ← mul_pow, ← hratio, pow_succ])

private lemma three_fourths_pow_four_le_aux :
    ∀ d : ℕ, (3 / 4 : ℝ) ^ 4 ≤ (1 - 1 / ((d + 4 : ℕ) : ℝ)) ^ (d + 4)
  | 0 => by norm_num
  | d + 1 => (three_fourths_pow_four_le_aux d).trans (one_sub_inv_pow_succ_ge (by omega))

private lemma eighty_one_div_256_le_one_sub_pow {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    (81 / 256 : ℝ) ≤ (1 - interactionProb t v) ^ (v ^ t) := by
  have haux := three_fourths_pow_four_le_aux (v ^ t - 4)
  rw [Nat.sub_add_cancel (four_le_nat_pow ht hv)] at haux
  rw [interactionProb_def, show (81 / 256 : ℝ) = (3 / 4 : ℝ) ^ 4 by norm_num]; simpa using haux

private lemma one_sub_interactionProb_pow_lt_exp_neg_one {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    (1 - interactionProb t v) ^ (v ^ t) < Real.exp (-1) := by
  let p := interactionProb t v
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hlt_exp : 1 - p < Real.exp (-p) := by
    rw [← Real.exp_log h1p_pos]
    exact Real.exp_lt_exp.mpr (by linarith [interactionProb_lt_neg_log_one_sub ht hv])
  have hvt_pos : 0 < v ^ t := lt_of_lt_of_le (by norm_num) (four_le_nat_pow ht hv)
  refine (pow_lt_pow_left₀ hlt_exp h1p_pos.le hvt_pos.ne').trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; push_cast
  linarith [pow_mul_interactionProb (t := t) (by omega : 1 ≤ v)]

/-- When $k = t$, for every $t \ge 2$ and $v \ge 2$, `twoStageLambdaTwoArg t t v < -Real.exp (-1)`,
falling strictly below the branch point $-e^{-1}$ of $W_{-1}$. -/
theorem twoStageLambdaTwoArg_self_lt_neg_exp_neg_one {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    twoStageLambdaTwoArg t t v < -Real.exp (-1) := by
  rw [twoStageLambdaTwoArg_def, Nat.choose_self, Nat.cast_one, mul_one,
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), Real.exp_neg]
  have hpow := eighty_one_div_256_le_one_sub_pow ht hv
  have he1 : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hprod_gt : 2 < (Real.exp 1) ^ 2 * (81 / 256 : ℝ) := by nlinarith
  have hprod_ge := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (Real.exp 1) ^ 2)
  have hinv_lt : (Real.exp 1)⁻¹ * 2 < Real.exp 1 * (1 - interactionProb t v) ^ (v ^ t) := by
    refine lt_of_mul_lt_mul_left ?_ (Real.exp_pos 1).le
    rw [show Real.exp 1 * ((Real.exp 1)⁻¹ * 2) = 2 by field_simp [(Real.exp_pos 1).ne'],
      show Real.exp 1 * (Real.exp 1 * (1 - interactionProb t v) ^ (v ^ t)) =
        (Real.exp 1) ^ 2 * (1 - interactionProb t v) ^ (v ^ t) by ring]
    exact hprod_gt.trans_le hprod_ge
  linarith

/-- When $k = t$, $t \ge 2$, and $v \ge 2$, $w e^w = \mathrm{twoStageLambdaTwoArg}\;t\;t\;v$ has no
real root $w \in \mathbb{R}$. -/
theorem not_exists_mul_exp_eq_twoStageLambdaTwoArg_self {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    ¬ ∃ w : ℝ, w * Real.exp w = twoStageLambdaTwoArg t t v :=
  Real.not_exists_mul_exp_eq_of_lt (twoStageLambdaTwoArg_self_lt_neg_exp_neg_one ht hv)

/-- Concrete specialization at $(t, k, v) = (2, 2, 2)$ showing that the $W_{-1}$ argument lies
strictly below $-e^{-1}$ and admits no real root of $w e^w = x$. -/
theorem twoStageLambdaTwoArg_two_two_two_counterexample :
    twoStageLambdaTwoArg 2 2 2 < -Real.exp (-1) ∧
      ¬ ∃ w : ℝ, w * Real.exp w = twoStageLambdaTwoArg 2 2 2 :=
  ⟨twoStageLambdaTwoArg_self_lt_neg_exp_neg_one le_rfl le_rfl,
   not_exists_mul_exp_eq_twoStageLambdaTwoArg_self le_rfl le_rfl⟩

/-- For $2 \le t \le k$ and $v \ge 2$, `twoStageLambdaTwoArg t k v < 0`. -/
theorem twoStageLambdaTwoArg_lt_zero {t k v : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v) :
    twoStageLambdaTwoArg t k v < 0 := by
  rw [twoStageLambdaTwoArg_def]
  have h1p : 0 < 1 - interactionProb t v := one_sub_interactionProb_pos ht hv
  have hchoose : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos 1)) (pow_pos h1p _)) (by positivity)

/-- For $2 \le t < k$ and $v \ge 2$, `-Real.exp (-1) < twoStageLambdaTwoArg t k v`. -/
theorem neg_exp_neg_one_lt_twoStageLambdaTwoArg {t k v : ℕ} (ht : 2 ≤ t) (htk : t < k)
    (hv : 2 ≤ v) :
    -Real.exp (-1) < twoStageLambdaTwoArg t k v := by
  rw [twoStageLambdaTwoArg_def]
  have hchoose_ge : (3 : ℝ) ≤ (k.choose t : ℝ) := by
    exact_mod_cast (show 3 ≤ t + 1 by omega).trans
      ((Nat.choose_succ_self_right t).symm ▸ Nat.choose_le_choose t htk)
  have hnum_lt : Real.exp 1 * (1 - interactionProb t v) ^ (v ^ t) < 1 :=
    (mul_lt_mul_of_pos_left (one_sub_interactionProb_pow_lt_exp_neg_one ht hv)
      (Real.exp_pos 1)).trans_eq (by rw [← Real.exp_add]; simp)
  have hdiv_lt : (Real.exp 1 * (1 - interactionProb t v) ^ (v ^ t)) / (2 * (k.choose t : ℝ)) <
      1 / 6 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hexp_gt : (1 / 6 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_lt_inv₀ (by norm_num) (Real.exp_pos 1) |>.mpr (by linarith [Real.exp_one_lt_d9])
  linarith [show (-Real.exp 1 * (1 - interactionProb t v) ^ (v ^ t)) / (2 * (k.choose t : ℝ)) =
    -((Real.exp 1 * (1 - interactionProb t v) ^ (v ^ t)) / (2 * (k.choose t : ℝ))) by ring]

/-- Sharp characterization of the $W_{-1}$ domain condition for $\lambda = 2$: under $2 \le t \le k$
and $v \ge 2$, `-Real.exp (-1) < twoStageLambdaTwoArg t k v` holds iff $t < k$. -/
theorem neg_exp_neg_one_lt_twoStageLambdaTwoArg_iff {t k v : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) :
    -Real.exp (-1) < twoStageLambdaTwoArg t k v ↔ t < k := by
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ neg_exp_neg_one_lt_twoStageLambdaTwoArg ht hlt hv⟩
  rcases eq_or_lt_of_le htk with rfl | hlt
  · exact absurd hgt (not_lt_of_gt (twoStageLambdaTwoArg_self_lt_neg_exp_neg_one ht hv))
  · exact hlt

private lemma hasDerivAt_const_rpow_sub_const {b : ℝ} (hb : 0 < b) (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ b ^ (y - c)) (b ^ (x - c) * Real.log b) x := by
  rw [funext fun y ↦ Real.rpow_def_of_pos hb (y - c)]
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.log b * (y - c)) (Real.log b) x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul (Real.log b)
  convert hlin.exp using 1; rw [Real.rpow_def_of_pos hb (x - c)]

private lemma twoStageLambdaTwoRows_eq_factored {t k v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) (x : ℝ) :
    twoStageLambdaTwoRows t k v x =
      x + 2 * (k.choose t : ℝ) * (1 - interactionProb t v) ^ (x - 1) *
        (x + (v : ℝ) ^ t - 1) := by
  rw [twoStageLambdaTwoRows_def]
  let p := interactionProb t v
  have hrpow_split : (1 - p) ^ x = (1 - p) ^ (x - 1) * (1 - p) := by
    conv_lhs => rw [show x = (x - 1) + 1 by ring]
    rw [Real.rpow_add (one_sub_interactionProb_pos ht hv), Real.rpow_one]
  have hp_mul : (v : ℝ) ^ t * p = 1 := pow_mul_interactionProb (by omega)
  change x + 2 * (k.choose t : ℝ) * (v : ℝ) ^ t *
    ((1 - p) ^ x + x * p * (1 - p) ^ (x - 1)) = _
  rw [hrpow_split]
  linear_combination 2 * (k.choose t : ℝ) * (1 - p) ^ (x - 1) * (x - 1) * hp_mul

/-- Exact derivative of `twoStageLambdaTwoRows t k v` at any $x \in \mathbb{R}$ ($2 \le t, v$). -/
theorem hasDerivAt_twoStageLambdaTwoRows {t k v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) (x : ℝ) :
    HasDerivAt (twoStageLambdaTwoRows t k v)
      (1 + 2 * (k.choose t : ℝ) * (1 - interactionProb t v) ^ (x - 1) *
        (((x + (v : ℝ) ^ t - 1) * Real.log (1 - interactionProb t v)) + 1)) x := by
  have hfun : twoStageLambdaTwoRows t k v =
      fun y ↦ y + 2 * (k.choose t : ℝ) * (1 - interactionProb t v) ^ (y - 1) *
        (y + (v : ℝ) ^ t - 1) :=
    funext (twoStageLambdaTwoRows_eq_factored ht hv)
  rw [hfun]
  have hd1 := (hasDerivAt_const_rpow_sub_const (one_sub_interactionProb_pos ht hv) 1 x).const_mul
    (2 * (k.choose t : ℝ))
  have hd2 : HasDerivAt (fun y : ℝ ↦ y + (v : ℝ) ^ t - 1) 1 x := by
    simpa using ((hasDerivAt_id x).add_const ((v : ℝ) ^ t)).sub_const 1
  exact ((hasDerivAt_id x).add (hd1.mul hd2)).congr_deriv (by ring)

private lemma deriv_term_eq_div_twoStageLambdaTwoArg {t k v : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (x : ℝ) :
    let w := (x + (v : ℝ) ^ t - 1) * Real.log (1 - interactionProb t v) + 1
    2 * (k.choose t : ℝ) * (1 - interactionProb t v) ^ (x - 1) * w =
      -(w * Real.exp w) / twoStageLambdaTwoArg t k v := by
  intro w; let p := interactionProb t v
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  rw [eq_div_iff (twoStageLambdaTwoArg_lt_zero ht htk hv).ne, twoStageLambdaTwoArg_def]
  have hrpow : (1 - p) ^ (x - 1) * (1 - p) ^ (v ^ t) * Real.exp 1 = Real.exp w := by
    rw [Real.rpow_def_of_pos h1p_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos h1p_pos,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; dsimp [w, p]; ring
  change 2 * (k.choose t : ℝ) * (1 - p) ^ (x - 1) * w *
    ((-Real.exp 1 * (1 - p) ^ (v ^ t)) / (2 * (k.choose t : ℝ))) = -(w * Real.exp w)
  rw [← hrpow]; field_simp [hchoose_pos.ne']

private lemma minRows_affine_eq_lambertWNeg {t k v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    (twoStageLambdaTwoMinRows t k v + (v : ℝ) ^ t - 1) *
        Real.log (1 - interactionProb t v) + 1 =
      Real.lambertWNeg (twoStageLambdaTwoArg t k v) := by
  have hlog_neg : Real.log (1 - interactionProb t v) < 0 := log_one_sub_interactionProb_neg ht hv
  rw [twoStageLambdaTwoMinRows_def]; field_simp [hlog_neg.ne]; ring

private lemma choose_mul_rpow_minRows_eq {t k v : ℕ} (ht : 2 ≤ t) (htk : t < k) (hv : 2 ≤ v) :
    2 * (k.choose t : ℝ) * (1 - interactionProb t v) ^ (twoStageLambdaTwoMinRows t k v - 1) =
      1 / (-Real.lambertWNeg (twoStageLambdaTwoArg t k v)) := by
  let z := twoStageLambdaTwoArg t k v
  have hz_gt : -Real.exp (-1) < z := neg_exp_neg_one_lt_twoStageLambdaTwoArg ht htk hv
  have hz_lt : z < 0 := twoStageLambdaTwoArg_lt_zero ht htk.le hv
  have hw_lt : Real.lambertWNeg z < -1 := Real.lambertWNeg_lt_neg_one hz_gt hz_lt
  have hid := deriv_term_eq_div_twoStageLambdaTwoArg ht htk.le hv (twoStageLambdaTwoMinRows t k v)
  dsimp only at hid
  rw [minRows_affine_eq_lambertWNeg ht hv, Real.lambertWNeg_mul_exp hz_gt.le hz_lt,
    neg_div_self hz_lt.ne] at hid
  rw [eq_div_iff (by linarith : -Real.lambertWNeg z ≠ 0)]; linarith

/-- Stationary-point vanishing derivative of `twoStageLambdaTwoRows t k v` at
`twoStageLambdaTwoMinRows t k v` for $2 \le t < k$ and $v \ge 2$. -/
theorem deriv_twoStageLambdaTwoRows_eq_zero {t k v : ℕ} (ht : 2 ≤ t) (htk : t < k) (hv : 2 ≤ v) :
    deriv (twoStageLambdaTwoRows t k v) (twoStageLambdaTwoMinRows t k v) = 0 := by
  let z := twoStageLambdaTwoArg t k v
  have hz_gt : -Real.exp (-1) < z := neg_exp_neg_one_lt_twoStageLambdaTwoArg ht htk hv
  have hz_lt : z < 0 := twoStageLambdaTwoArg_lt_zero ht htk.le hv
  rw [(hasDerivAt_twoStageLambdaTwoRows ht hv (twoStageLambdaTwoMinRows t k v)).deriv]
  have hid := deriv_term_eq_div_twoStageLambdaTwoArg ht htk.le hv (twoStageLambdaTwoMinRows t k v)
  dsimp only at hid; rw [hid, minRows_affine_eq_lambertWNeg ht hv]
  change 1 + -(Real.lambertWNeg z * Real.exp (Real.lambertWNeg z)) / z = 0
  rw [Real.lambertWNeg_mul_exp hz_gt.le hz_lt, neg_div_self hz_lt.ne]; ring

private lemma hasDerivAt_mul_exp (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp t) (Real.exp w * (w + 1)) w :=
  ((hasDerivAt_id w).mul (Real.hasDerivAt_exp w)).congr_deriv (by dsimp; ring)

private lemma mul_exp_antiOn_Iic : AntitoneOn (fun w : ℝ ↦ w * Real.exp w) (Set.Iic (-1)) := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ t * Real.exp t) :=
    fun w ↦ (hasDerivAt_mul_exp w).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Iic (-1)) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun w hw ↦ ?_
  rw [interior_Iic] at hw; rw [(hasDerivAt_mul_exp w).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos w).le (by linarith [Set.mem_Iio.mp hw])

private lemma mul_exp_monoOn_Ici : MonotoneOn (fun w : ℝ ↦ w * Real.exp w) (Set.Ici (-1)) := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ t * Real.exp t) :=
    fun w ↦ (hasDerivAt_mul_exp w).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici (-1)) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun w hw ↦ ?_
  rw [interior_Ici] at hw; rw [(hasDerivAt_mul_exp w).deriv]
  exact mul_nonneg (Real.exp_pos w).le (by linarith [Set.mem_Ioi.mp hw])

private lemma differentiable_twoStageLambdaTwoRows {t k v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    Differentiable ℝ (twoStageLambdaTwoRows t k v) :=
  fun x ↦ (hasDerivAt_twoStageLambdaTwoRows ht hv x).differentiableAt

/-- Monotonicity of `twoStageLambdaTwoRows t k v` on $[m, \infty)$ above its stationary point
$m = \mathrm{twoStageLambdaTwoMinRows}\;t\;k\;v$ ($2 \le t < k$, $v \ge 2$). -/
theorem twoStageLambdaTwoRows_monoOn_Ici {t k v : ℕ} (ht : 2 ≤ t) (htk : t < k) (hv : 2 ≤ v) :
    MonotoneOn (twoStageLambdaTwoRows t k v) (Set.Ici (twoStageLambdaTwoMinRows t k v)) := by
  let p := interactionProb t v; let z := twoStageLambdaTwoArg t k v
  let m := twoStageLambdaTwoMinRows t k v
  have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
  have hz_gt : -Real.exp (-1) < z := neg_exp_neg_one_lt_twoStageLambdaTwoArg ht htk hv
  have hz_lt : z < 0 := twoStageLambdaTwoArg_lt_zero ht htk.le hv
  have hdiff := differentiable_twoStageLambdaTwoRows (k := k) ht hv
  refine monotoneOn_of_deriv_nonneg (convex_Ici m) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx; rw [(hasDerivAt_twoStageLambdaTwoRows ht hv x).deriv]
  have hid := deriv_term_eq_div_twoStageLambdaTwoArg ht htk.le hv x
  dsimp only at hid; rw [hid]
  let wx := (x + (v : ℝ) ^ t - 1) * Real.log (1 - p) + 1
  have hwx_lt : wx < Real.lambertWNeg z := by
    rw [← minRows_affine_eq_lambertWNeg (k := k) ht hv]; dsimp [wx, m, p]; nlinarith
  have hw_le : Real.lambertWNeg z ≤ -1 := (Real.lambertWNeg_lt_neg_one hz_gt hz_lt).le
  have hexp_ge : z ≤ wx * Real.exp wx := by
    rw [← Real.lambertWNeg_mul_exp hz_gt.le hz_lt]
    exact mul_exp_antiOn_Iic (hwx_lt.le.trans hw_le) hw_le hwx_lt.le
  have hdiv_le : (wx * Real.exp wx) / z ≤ 1 := (div_le_one_of_neg hz_lt).mpr hexp_ge
  change 0 ≤ 1 + -(wx * Real.exp wx) / z; rw [neg_div]; linarith

private lemma twoStageLambdaTwoRows_min_le_at_zero {t k v : ℕ} (ht : 2 ≤ t) (htk : t < k)
    (hv : 2 ≤ v) :
    twoStageLambdaTwoRows t k v (twoStageLambdaTwoMinRows t k v) ≤
      twoStageLambdaTwoRows t k v 0 := by
  let p := interactionProb t v; let z := twoStageLambdaTwoArg t k v
  let m := twoStageLambdaTwoMinRows t k v; let u := -Real.lambertWNeg z
  have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
  have hL_pos : 0 < -Real.log (1 - p) := neg_pos.mpr hlog_neg
  have hz_gt : -Real.exp (-1) < z := neg_exp_neg_one_lt_twoStageLambdaTwoArg ht htk hv
  have hz_lt : z < 0 := twoStageLambdaTwoArg_lt_zero ht htk.le hv
  have hu_gt : 1 < u := by linarith [Real.lambertWNeg_lt_neg_one hz_gt hz_lt]
  have hg0 : twoStageLambdaTwoRows t k v 0 = 2 * (k.choose t : ℝ) * (v : ℝ) ^ t := by
    rw [twoStageLambdaTwoRows_def]; simp
  have hm_shift : m + (v : ℝ) ^ t - 1 = (u + 1) / (-Real.log (1 - p)) := by
    rw [eq_div_iff hL_pos.ne']; linarith [minRows_affine_eq_lambertWNeg (k := k) ht hv]
  have hgm : twoStageLambdaTwoRows t k v m =
      (u + 2 + 1 / u) / (-Real.log (1 - p)) - ((v : ℝ) ^ t - 1) := by
    rw [twoStageLambdaTwoRows_eq_factored ht hv m, choose_mul_rpow_minRows_eq ht htk hv]
    change m + (1 / u) * (m + (v : ℝ) ^ t - 1) = _
    have hm_only : m = (u + 1) / (-Real.log (1 - p)) - ((v : ℝ) ^ t - 1) := by linarith
    rw [hm_shift, hm_only]; field_simp [hL_pos.ne', (by linarith : u ≠ 0)]; ring
  have hvt_ge4 : (4 : ℝ) ≤ (v : ℝ) ^ t := four_le_real_pow ht hv
  have hinv_L_lt : 1 / (-Real.log (1 - p)) < (v : ℝ) ^ t :=
    (one_div_lt_one_div_of_lt (interactionProb_pos (by omega))
      (interactionProb_lt_neg_log_one_sub ht hv)).trans_eq
      (by rw [interactionProb_def, one_div_one_div])
  have hgm_lt : twoStageLambdaTwoRows t k v m < (u + 5 / 4 + 1 / u) * (v : ℝ) ^ t := by
    rw [hgm, div_eq_mul_one_div]
    nlinarith [mul_lt_mul_of_pos_left hinv_L_lt (by positivity : 0 < u + 2 + 1 / u)]
  suffices hcoeff : u + 5 / 4 + 1 / u ≤ 2 * (k.choose t : ℝ) by
    rw [hg0]; exact hgm_lt.le.trans (mul_le_mul_of_nonneg_right hcoeff (by linarith))
  rcases le_or_gt u (9 / 2) with hu_le | hu_gt45
  · have hchoose_ge : (3 : ℝ) ≤ (k.choose t : ℝ) := by
      exact_mod_cast (show 3 ≤ t + 1 by omega).trans
        ((Nat.choose_succ_self_right t).symm ▸ Nat.choose_le_choose t htk)
    have hquad : u + 1 / u ≤ 85 / 18 := by
      rw [← sub_nonneg, show 85 / 18 - (u + 1 / u) = ((9 / 2 - u) * (u - 2 / 9)) / u by
        field_simp [(by linarith : u ≠ 0)]; ring]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · have hu_exp : u * Real.exp (-u) = -z := by
      have hw := Real.lambertWNeg_mul_exp hz_gt.le hz_lt; dsimp [u]; rw [neg_neg]; linarith
    have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk.le
    have h2C_eq : 2 * (k.choose t : ℝ) * u = (Real.exp 1 * (1 - p) ^ (v ^ t)) * Real.exp u := by
      have h1 : -z * (2 * (k.choose t : ℝ)) = Real.exp 1 * (1 - p) ^ (v ^ t) := by
        dsimp [z, p]; rw [twoStageLambdaTwoArg_def]; field_simp [hchoose_pos.ne']
      have hexp_cancel : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      calc 2 * (k.choose t : ℝ) * u
          = ((u * Real.exp (-u)) * (2 * (k.choose t : ℝ))) * Real.exp u := by
            conv_lhs => rw [← mul_one (2 * (k.choose t : ℝ) * u), ← hexp_cancel]
            ring
        _ = (Real.exp 1 * (1 - p) ^ (v ^ t)) * Real.exp u := by rw [hu_exp, h1]
    have hc_ge : (17 / 20 : ℝ) ≤ Real.exp 1 * (1 - p) ^ (v ^ t) := by
      have he1 : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [eighty_one_div_256_le_one_sub_pow ht hv]
    let d := u - 9 / 2; have hd_pos : 0 < d := sub_pos.mpr hu_gt45
    have hexp92 : (88 : ℝ) ≤ Real.exp (9 / 2) := by
      by_contra hlt; push Not at hlt
      have hsq := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 2 ≠ 0)
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (9 / 2) = ((9 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul] at hsq
      have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow9 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : 9 ≠ 0)
      norm_num at hsq hpow9; linarith
    have hexpd : 1 + d + d ^ 2 / 4 ≤ Real.exp d :=
      (show 1 + d + d ^ 2 / 4 = (d / 2 + 1) ^ 2 by ring).trans_le
        ((pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) 2).trans_eq
          (by rw [sq, ← Real.exp_add]; ring_nf))
    have hexpu_ge : 88 * (1 + d + d ^ 2 / 4) ≤ Real.exp u := by
      rw [show u = 9 / 2 + d by dsimp [d]; ring, Real.exp_add]
      exact mul_le_mul hexp92 hexpd (by positivity) (Real.exp_pos _).le
    have hprod_ge : (17 / 20 : ℝ) * (88 * (1 + d + d ^ 2 / 4)) ≤ 2 * (k.choose t : ℝ) * u := by
      rw [h2C_eq]; exact mul_le_mul hc_ge hexpu_ge (by positivity) (by positivity)
    have hquad_le : (u + 5 / 4 + 1 / u) * u ≤ (17 / 20 : ℝ) * (88 * (1 + d + d ^ 2 / 4)) := by
      rw [show (u + 5 / 4 + 1 / u) * u = (9 / 2 + d) ^ 2 + (5 / 4) * (9 / 2 + d) + 1 by
        field_simp [(by linarith : u ≠ 0)]; dsimp [d]; ring]
      nlinarith
    exact le_of_mul_le_mul_right (hquad_le.trans hprod_ge) (by linarith : 0 < u)

/-- Minimality of `twoStageLambdaTwoRows t k v` at $m = \mathrm{twoStageLambdaTwoMinRows}\;t\;k\;v$
over all nonnegative row parameters $x \ge 0$ ($2 \le t < k$, $v \ge 2$). -/
theorem twoStageLambdaTwoRows_min_le {t k v : ℕ} (ht : 2 ≤ t) (htk : t < k) (hv : 2 ≤ v)
    {x : ℝ} (hx : 0 ≤ x) :
    twoStageLambdaTwoRows t k v (twoStageLambdaTwoMinRows t k v) ≤
      twoStageLambdaTwoRows t k v x := by
  let p := interactionProb t v; let z := twoStageLambdaTwoArg t k v
  let m := twoStageLambdaTwoMinRows t k v
  rcases le_or_gt m x with hmx | hxm
  · exact twoStageLambdaTwoRows_monoOn_Ici ht htk hv Set.self_mem_Ici hmx hmx
  · have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
    have hz_gt : -Real.exp (-1) < z := neg_exp_neg_one_lt_twoStageLambdaTwoArg ht htk hv
    have hz_lt : z < 0 := twoStageLambdaTwoArg_lt_zero ht htk.le hv
    let x₀ := (1 / Real.log (1 - p)) * (Real.lambertW z - ((v : ℝ) ^ t - 1) * Real.log (1 - p) - 1)
    have hwx₀_eq : (x₀ + (v : ℝ) ^ t - 1) * Real.log (1 - p) + 1 = Real.lambertW z := by
      dsimp [x₀]; field_simp [hlog_neg.ne]; ring
    have hwm_eq := minRows_affine_eq_lambertWNeg (k := k) ht hv
    have hdiff := differentiable_twoStageLambdaTwoRows (k := k) ht hv
    rcases le_or_gt x₀ x with hx₀x | hxx₀
    · have hanti : AntitoneOn (twoStageLambdaTwoRows t k v) (Set.Icc x₀ m) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ m) hdiff.continuous.continuousOn
          hdiff.differentiableOn fun y hy ↦ ?_
        rw [interior_Icc, Set.mem_Ioo] at hy; rw [(hasDerivAt_twoStageLambdaTwoRows ht hv y).deriv]
        have hid := deriv_term_eq_div_twoStageLambdaTwoArg ht htk.le hv y
        dsimp only at hid; rw [hid]
        let wy := (y + (v : ℝ) ^ t - 1) * Real.log (1 - p) + 1
        have hwy_gt : Real.lambertWNeg z < wy := by rw [← hwm_eq]; dsimp [wy, m, p]; nlinarith
        have hwy_lt : wy < Real.lambertW z := by rw [← hwx₀_eq]; dsimp [wy]; nlinarith
        have hexp_le : wy * Real.exp wy ≤ z := by
          rcases le_total wy (-1) with hle1 | hge1
          · rw [← Real.lambertWNeg_mul_exp hz_gt.le hz_lt]
            exact mul_exp_antiOn_Iic (Real.lambertWNeg_le_neg_one hz_gt.le hz_lt) hle1 hwy_gt.le
          · rw [← Real.lambertW_mul_exp hz_gt.le]
            exact mul_exp_monoOn_Ici hge1 (Real.lambertW_ge_neg_one hz_gt.le) hwy_lt.le
        have hdiv_ge : 1 ≤ (wy * Real.exp wy) / z := (one_le_div_of_neg hz_lt).mpr hexp_le
        change 1 + -(wy * Real.exp wy) / z ≤ 0; rw [neg_div]; linarith
      exact hanti ⟨hx₀x, hxm.le⟩ ⟨hx₀x.trans hxm.le, le_rfl⟩ hxm.le
    · have hmono₀ : MonotoneOn (twoStageLambdaTwoRows t k v) (Set.Icc 0 x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hdiff.continuous.continuousOn
          hdiff.differentiableOn fun y hy ↦ ?_
        rw [interior_Icc, Set.mem_Ioo] at hy; rw [(hasDerivAt_twoStageLambdaTwoRows ht hv y).deriv]
        have hid := deriv_term_eq_div_twoStageLambdaTwoArg ht htk.le hv y
        dsimp only at hid; rw [hid]
        let wy := (y + (v : ℝ) ^ t - 1) * Real.log (1 - p) + 1
        have hwy_gt : Real.lambertW z < wy := by rw [← hwx₀_eq]; dsimp [wy]; nlinarith
        have hw0_ge : (-1 : ℝ) ≤ Real.lambertW z := Real.lambertW_ge_neg_one hz_gt.le
        have hexp_ge : z ≤ wy * Real.exp wy := by
          rw [← Real.lambertW_mul_exp hz_gt.le]
          exact mul_exp_monoOn_Ici hw0_ge (hw0_ge.trans hwy_gt.le) hwy_gt.le
        have hdiv_le : (wy * Real.exp wy) / z ≤ 1 := (div_le_one_of_neg hz_lt).mpr hexp_ge
        change 0 ≤ 1 + -(wy * Real.exp wy) / z; rw [neg_div]; linarith
      exact (twoStageLambdaTwoRows_min_le_at_zero ht htk hv).trans
        (hmono₀ ⟨le_rfl, hx.trans hxx₀.le⟩ ⟨hx, hxx₀.le⟩ hx)

/-- At $x = -v^t < 0$, `twoStageLambdaTwoRows t k v (-v^t) < 0`, showing nonnegativity sharpness. -/
theorem twoStageLambdaTwoRows_neg_pow_lt_zero {t k v : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v) :
    twoStageLambdaTwoRows t k v (-(v : ℝ) ^ t) < 0 := by
  rw [twoStageLambdaTwoRows_eq_factored ht hv]
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  have hpow_pos : (0 : ℝ) < (v : ℝ) ^ t := by linarith [four_le_real_pow ht hv]
  have hrpow_pos := Real.rpow_pos_of_pos (one_sub_interactionProb_pos ht hv) (-(v : ℝ) ^ t - 1)
  rw [show -(v : ℝ) ^ t + (v : ℝ) ^ t - 1 = -1 by ring]; nlinarith

private lemma deficit_tail_antiOn {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    let p := interactionProb t v
    AntitoneOn (fun x : ℝ ↦ (1 - p) ^ (x - 1) * (2 - 2 * p + x * p))
      (Set.Ici ((v : ℝ) ^ t - 1)) := by
  intro p; have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hp_pos : 0 < p := interactionProb_pos (by omega)
  have hp_le : p ≤ 1 / 4 := interactionProb_le_one_fourth ht hv
  have hlog_lt : Real.log (1 - p) < -p := by linarith [interactionProb_lt_neg_log_one_sub ht hv]
  have hp_vt : ((v : ℝ) ^ t - 1) * p = 1 - p := by
    linarith [pow_mul_interactionProb (t := t) (by omega : 1 ≤ v)]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (1 - p) ^ (y - 1) * (2 - 2 * p + y * p))
      ((1 - p) ^ (x - 1) * (Real.log (1 - p) * (2 - 2 * p + x * p) + p)) x := fun x ↦
    ((hasDerivAt_const_rpow_sub_const h1p_pos 1 x).mul
      (by simpa using ((hasDerivAt_id x).mul_const p).const_add (2 - 2 * p))).congr_deriv (by ring)
  have hdiff : Differentiable ℝ (fun y : ℝ ↦ (1 - p) ^ (y - 1) * (2 - 2 * p + y * p)) :=
    fun x ↦ (hderiv x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx; rw [(hderiv x).deriv]
  have hxp_gt : 1 - p < x * p := hp_vt ▸ mul_lt_mul_of_pos_right hx hp_pos
  have hlog_mul : Real.log (1 - p) * (2 - 2 * p + x * p) < -p * (3 - 3 * p) :=
    (mul_lt_mul_of_neg_left (by linarith) (log_one_sub_interactionProb_neg ht hv)).trans
      (mul_lt_mul_of_pos_right hlog_lt (by linarith))
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos h1p_pos _).le (by nlinarith)

/-- **Two-stage alteration upper bound for $\lambda = 2$**: for $2 \le t < k$ and $v \ge 2$,
$\mathsf{CAN}_2(t, k, v) \le m + 2\binom{k}{t} v^t ((1 - p)^m + m p (1 - p)^{m - 1})$ at
$m = \mathrm{twoStageLambdaTwoMinRows}\;t\;k\;v$. -/
theorem coveringArrayNumber_two_le_twoStage_lambertWNeg {t k v : ℕ} (ht : 2 ≤ t) (htk : t < k)
    (hv : 2 ≤ v) :
    (coveringArrayNumber 2 t k v : ℝ) ≤
      twoStageLambdaTwoRows t k v (twoStageLambdaTwoMinRows t k v) := by
  let p := interactionProb t v; let z := twoStageLambdaTwoArg t k v
  let m := twoStageLambdaTwoMinRows t k v; let w := Real.lambertWNeg z
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
  have hL_pos : 0 < -Real.log (1 - p) := neg_pos.mpr hlog_neg
  have hz_gt : -Real.exp (-1) < z := neg_exp_neg_one_lt_twoStageLambdaTwoArg ht htk hv
  have hz_lt : z < 0 := twoStageLambdaTwoArg_lt_zero ht htk.le hv
  have hw_lt : w < -1 := Real.lambertWNeg_lt_neg_one hz_gt hz_lt
  have hvt_ge4 : (4 : ℝ) ≤ (v : ℝ) ^ t := four_le_real_pow ht hv
  have hvt_log_lt : ((v : ℝ) ^ t - 1) * (-Real.log (1 - p)) < 1 := by
    have hdiv := neg_log_one_sub_interactionProb_lt_div ht hv
    have hp_div : p / (1 - p) = 1 / ((v : ℝ) ^ t - 1) := by
      dsimp [p]; rw [interactionProb_def]
      field_simp [(by linarith : (v : ℝ) ^ t ≠ 0), (by linarith : (v : ℝ) ^ t - 1 ≠ 0)]
    linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < (v : ℝ) ^ t - 1)).mp (hp_div ▸ hdiv)]
  have hm_eq : m = (-w + 1 - ((v : ℝ) ^ t - 1) * (-Real.log (1 - p))) / (-Real.log (1 - p)) := by
    rw [eq_div_iff hL_pos.ne']; linarith [minRows_affine_eq_lambertWNeg (k := k) ht hv]
  have hm_gt_vt : (v : ℝ) ^ t - 1 < m := by rw [hm_eq, lt_div_iff₀ hL_pos]; linarith
  have hm_gt_div : (-w) / (-Real.log (1 - p)) < m := by
    rw [hm_eq]; exact div_lt_div_of_pos_right (by linarith) hL_pos
  let N : ℕ := ⌈m⌉₊; have hm_pos : 0 < m := by linarith
  have hN_ge1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hm_pos).ne'
  have hm_le_N : m ≤ (N : ℝ) := Nat.le_ceil m
  have hN_lt_m1 : (N : ℝ) < m + 1 := Nat.ceil_lt_add_one hm_pos.le
  have hdef := coveringArrayNumber_le_add_expected_deficit N 2 (t := t) (k := k) (v := v)
    htk.le (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hdef
  have hdef_simp : (N : ℝ) + (k.choose t : ℝ) * (v : ℝ) ^ t *
      ((((2 - 0 : ℕ) : ℝ) * (N.choose 0 : ℝ) * (1 / (v : ℝ) ^ t) ^ 0 *
          (1 - 1 / (v : ℝ) ^ t) ^ (N - 0)) +
        (((2 - 1 : ℕ) : ℝ) * (N.choose 1 : ℝ) * (1 / (v : ℝ) ^ t) ^ 1 *
          (1 - 1 / (v : ℝ) ^ t) ^ (N - 1))) =
      (N : ℝ) + (k.choose t : ℝ) * (v : ℝ) ^ t *
        ((1 - p) ^ ((N : ℝ) - 1) * (2 - 2 * p + (N : ℝ) * p)) := by
    have hN_sub : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by rw [← Nat.cast_one, ← Nat.cast_sub hN_ge1]
    have hpow_N : (1 - p) ^ N = (1 - p) ^ (N - 1) * (1 - p) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right, pow_one, ← interactionProb_def t v]
    change _ = (N : ℝ) + (k.choose t : ℝ) * (v : ℝ) ^ t *
      ((1 - interactionProb t v) ^ ((N : ℝ) - 1) *
        (2 - 2 * interactionProb t v + (N : ℝ) * interactionProb t v))
    push_cast; rw [hN_sub, Real.rpow_natCast]; dsimp [p] at hpow_N; rw [hpow_N]; ring
  rw [hdef_simp] at hdef
  have hq_le := deficit_tail_antiOn ht hv hm_gt_vt.le (hm_gt_vt.le.trans hm_le_N) hm_le_N
  have hqm_eq : (k.choose t : ℝ) * (v : ℝ) ^ t * ((1 - p) ^ (m - 1) * (2 - 2 * p + m * p)) =
      (twoStageLambdaTwoRows t k v m - m) - (k.choose t : ℝ) * m * (1 - p) ^ (m - 1) := by
    rw [twoStageLambdaTwoRows_def]
    have hrpow_m : (1 - p) ^ m = (1 - p) ^ (m - 1) * (1 - p) := by
      conv_lhs => rw [show m = (m - 1) + 1 by ring]
      rw [Real.rpow_add h1p_pos, Real.rpow_one]
    have hp_vt : (v : ℝ) ^ t * p = 1 := pow_mul_interactionProb (by omega)
    change _ = (m + 2 * (k.choose t : ℝ) * (v : ℝ) ^ t *
      ((1 - p) ^ m + m * p * (1 - p) ^ (m - 1)) - m) - (k.choose t : ℝ) * m * (1 - p) ^ (m - 1)
    rw [hrpow_m]; linear_combination -(k.choose t : ℝ) * m * (1 - p) ^ (m - 1) * hp_vt
  have hbonus_gt : 1 < (k.choose t : ℝ) * m * (1 - p) ^ (m - 1) := by
    have h2C := choose_mul_rpow_minRows_eq ht htk hv
    have hC : (k.choose t : ℝ) * (1 - p) ^ (m - 1) = 1 / (2 * (-w)) := by
      dsimp [m, p, w, z] at h2C ⊢
      field_simp [(by linarith : -Real.lambertWNeg (twoStageLambdaTwoArg t k v) ≠ 0)] at h2C ⊢
      linarith
    have hC_pos : 0 < (k.choose t : ℝ) * (1 - p) ^ (m - 1) := by
      rw [hC]; exact div_pos zero_lt_one (by linarith)
    have hmul := (mul_lt_mul_of_pos_left hm_gt_div hC_pos).trans_eq (by ring :
      ((k.choose t : ℝ) * (1 - p) ^ (m - 1)) * m = (k.choose t : ℝ) * m * (1 - p) ^ (m - 1))
    have hlhs : ((k.choose t : ℝ) * (1 - p) ^ (m - 1)) * ((-w) / (-Real.log (1 - p))) =
        1 / (2 * (-Real.log (1 - p))) := by rw [hC]; field_simp [(by linarith : w ≠ 0), hL_pos.ne']
    have h32 : (3 / 2 : ℝ) < 1 / (2 * (-Real.log (1 - p))) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [neg_log_one_sub_interactionProb_lt_one_third ht hv]
    linarith
  linarith [(mul_le_mul_of_nonneg_left hq_le
    (by positivity : 0 ≤ (k.choose t : ℝ) * (v : ℝ) ^ t)).trans_eq hqm_eq]

/-- Expanded formula version of the $\lambda = 2$ two-stage alteration bound
($2 \le t < k$, $v \ge 2$). -/
theorem coveringArrayNumber_two_le_twoStage_lambertWNeg_expanded {t k v : ℕ} (ht : 2 ≤ t)
    (htk : t < k) (hv : 2 ≤ v) :
    let p := interactionProb t v
    let m := (1 / Real.log (1 - p)) *
      (Real.lambertWNeg ((-Real.exp 1 * (1 - p) ^ (v ^ t)) / (2 * (k.choose t : ℝ))) -
        ((v : ℝ) ^ t - 1) * Real.log (1 - p) - 1)
    (coveringArrayNumber 2 t k v : ℝ) ≤
      m + 2 * (k.choose t : ℝ) * (v : ℝ) ^ t * ((1 - p) ^ m + m * p * (1 - p) ^ (m - 1)) := by
  simpa [twoStageLambdaTwoRows_def, twoStageLambdaTwoMinRows_def, twoStageLambdaTwoArg_def] using
    coveringArrayNumber_two_le_twoStage_lambertWNeg ht htk hv

/-- **Logarithmic two-stage alteration bound for $\lambda = 2$**: valid for all $2 \le t \le k$ and
$v \ge 2$ (including $k = t$). -/
theorem coveringArrayNumber_two_le_twoStage_log {t k v : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) :
    let m := (Real.exp 1 / (Real.exp 1 - 1)) *
      ((Real.log (k.choose t : ℝ) + (v : ℝ) ^ t * Real.log (1 / (1 - interactionProb t v)) +
        Real.log 2) / Real.log (1 / (1 - interactionProb t v))) + 1 - (v : ℝ) ^ t
    (coveringArrayNumber 2 t k v : ℝ) ≤ twoStageLambdaTwoRows t k v m := by
  intro m; let p := interactionProb t v
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
  let L := Real.log (1 / (1 - p))
  have hL_eq : L = -Real.log (1 - p) := by dsimp [L]; rw [one_div, Real.log_inv]
  have hL_pos : 0 < L := hL_eq ▸ neg_pos.mpr hlog_neg
  have he_gt : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have he_sub : 0 < Real.exp 1 - 1 := by linarith
  rcases eq_or_lt_of_le htk with rfl | hlt
  · rw [coveringArrayNumber_self 2 t (by omega)]; push_cast
    let n : ℝ := (v : ℝ) ^ t; have hn4 : (4 : ℝ) ≤ n := four_le_real_pow ht hv
    have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hL_lt_inv : L < 1 / (n - 1) := by
      rw [hL_eq]; refine (neg_log_one_sub_interactionProb_lt_div ht hv).trans_eq ?_
      dsimp [n]; rw [interactionProb_def]
      field_simp [(by linarith : (v : ℝ) ^ t ≠ 0), (by linarith : (v : ℝ) ^ t - 1 ≠ 0)]
    have hinv_L_gt : n - 1 < 1 / L := (lt_one_div (by linarith : 0 < n - 1) hL_pos).mpr hL_lt_inv
    have hm_simp : m = (1 / (Real.exp 1 - 1)) * n + 1 +
        (Real.exp 1 / (Real.exp 1 - 1)) * (Real.log 2 * (1 / L)) := by
      dsimp [m]; rw [Nat.choose_self, Nat.cast_one, Real.log_one, zero_add]
      change (Real.exp 1 / (Real.exp 1 - 1)) * ((n * L + Real.log 2) / L) + 1 - n = _
      field_simp [he_sub.ne', hL_pos.ne']; ring
    have hm_gt : (33 / 20 : ℝ) * n < m := by
      have h1 : (25 / 43 : ℝ) < 1 / (Real.exp 1 - 1) := by
        rw [div_lt_div_iff₀ (by norm_num) he_sub]; linarith
      have h2 : (68 / 43 : ℝ) < Real.exp 1 / (Real.exp 1 - 1) := by
        linarith [show Real.exp 1 / (Real.exp 1 - 1) = 1 + 1 / (Real.exp 1 - 1) by
          field_simp [he_sub.ne']; ring]
      have h3 := mul_lt_mul'' hlog2_gt hinv_L_gt (by norm_num) (by linarith)
      have h4 := mul_lt_mul'' h2 h3 (by norm_num) (by linarith)
      rw [hm_simp]; nlinarith [mul_lt_mul_of_pos_right h1 (by linarith : 0 < n)]
    rw [twoStageLambdaTwoRows_def, Nat.choose_self, Nat.cast_one]
    change 2 * n ≤ m + 2 * 1 * n * ((1 - p) ^ m + m * p * (1 - p) ^ (m - 1))
    rcases le_or_gt (2 * n) m with hge2 | hlt2
    · have hr_nonneg : 0 ≤ (1 - p) ^ m + m * p * (1 - p) ^ (m - 1) :=
        add_nonneg (Real.rpow_pos_of_pos h1p_pos m).le
          (mul_nonneg (mul_nonneg (by linarith) (interactionProb_pos (by omega)).le)
            (Real.rpow_pos_of_pos h1p_pos (m - 1)).le)
      exact hge2.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) hr_nonneg))
    · have hexp_bound : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (68 / 25 : ℝ) ^ a < (b : ℝ) ^ 3 →
          (1 / (b : ℝ)) < Real.exp (-(a : ℝ) / 3) := by
        intro a b ha hb hab; have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
        have hlt_b : Real.exp ((a : ℝ) / 3) < (b : ℝ) := by
          by_contra hge; push Not at hge
          have hcube := pow_le_pow_left₀ hb_pos.le hge 3
          rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * ((a : ℝ) / 3) = (a : ℝ) * 1 by ring,
            Real.exp_nat_mul] at hcube
          linarith [pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by omega : a ≠ 0)]
        have hmul := mul_lt_mul_of_pos_right hlt_b (Real.exp_pos (-(a : ℝ) / 3))
        rw [← Real.exp_add, show (a : ℝ) / 3 + -(a : ℝ) / 3 = 0 by ring, Real.exp_zero] at hmul
        exact (div_lt_iff₀ hb_pos).mpr (by linarith)
      have harg1 : -((7 : ℕ) : ℝ) / 3 < Real.log (1 - p) * (m - 1) := by
        have hsub_lt := mul_lt_mul'' (by linarith : m - 1 < 2 * n - 1) hL_lt_inv
          (by linarith) hL_pos.le
        have hfrac_le : (2 * n - 1) * (1 / (n - 1)) ≤ 7 / 3 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
        push_cast; rw [hL_eq] at hsub_lt; linarith
      have harg0 : -((8 : ℕ) : ℝ) / 3 < Real.log (1 - p) * m := by
        have hm_lt := mul_lt_mul'' hlt2 hL_lt_inv (by linarith) hL_pos.le
        have hfrac_le : (2 * n) * (1 / (n - 1)) ≤ 8 / 3 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
        push_cast; rw [hL_eq] at hm_lt; linarith
      have hrpow1 : (1 / 11 : ℝ) < (1 - p) ^ (m - 1) := (Real.rpow_def_of_pos h1p_pos _).symm ▸
        (hexp_bound (by norm_num) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr harg1)
      have hrpow0 : (1 / 15 : ℝ) < (1 - p) ^ m := (Real.rpow_def_of_pos h1p_pos _).symm ▸
        (hexp_bound (by norm_num) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr harg0)
      rw [show 2 * 1 * n * ((1 - p) ^ m + m * p * (1 - p) ^ (m - 1)) =
        2 * n * (1 - p) ^ m + 2 * m * (n * p) * (1 - p) ^ (m - 1) by ring,
        pow_mul_interactionProb (by omega), mul_one]
      nlinarith
  · let z := twoStageLambdaTwoArg t k v
    have hz_gt : -Real.exp (-1) < z := neg_exp_neg_one_lt_twoStageLambdaTwoArg ht hlt hv
    let S := Real.log (k.choose t : ℝ) + (v : ℝ) ^ t * L + Real.log 2
    have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos hlt.le
    have hexp_S : -z = Real.exp (-(S - 2) - 1) := by
      have hexp_pos_S : Real.exp (S - 1) =
          (2 * (k.choose t : ℝ)) / (Real.exp 1 * (1 - p) ^ (v ^ t)) := by
        dsimp [S]
        rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hchoose_pos,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), hL_eq,
          show (v : ℝ) ^ t * -Real.log (1 - p) =
            -(Real.log (1 - p) * ((v ^ t : ℕ) : ℝ)) by push_cast; ring,
          Real.exp_neg, ← Real.rpow_def_of_pos h1p_pos, Real.rpow_natCast]
        field_simp [(Real.exp_pos 1).ne', (pow_pos h1p_pos (v ^ t)).ne']
      rw [show -(S - 2) - 1 = -(S - 1) by ring, Real.exp_neg, hexp_pos_S]
      dsimp [z, p]; rw [twoStageLambdaTwoArg_def]; field_simp [hchoose_pos.ne']
    have hS2_pos : 0 < S - 2 := by
      have := Real.exp_lt_exp.mp (by linarith : Real.exp (-(S - 2) - 1) < Real.exp (-1)); linarith
    have halz : -(Real.exp 1 / (Real.exp 1 - 1)) * (S - 1) ≤ Real.lambertWNeg z := by
      rw [show z = -Real.exp (-(S - 2) - 1) by linarith]
      simpa [show S - 2 + 1 = S - 1 by ring] using neg_div_exp_sub_one_mul_le_lambertWNeg hS2_pos.le
    have hm_ge : twoStageLambdaTwoMinRows t k v ≤ m := by
      rw [twoStageLambdaTwoMinRows_def]
      have hmW_eq : (1 / Real.log (1 - p)) *
          (Real.lambertWNeg z - ((v : ℝ) ^ t - 1) * Real.log (1 - p) - 1) =
          (-Real.lambertWNeg z + 1) / L + 1 - (v : ℝ) ^ t := by
        rw [hL_eq]; field_simp [hlog_neg.ne]; ring
      change (1 / Real.log (1 - p)) *
          (Real.lambertWNeg z - ((v : ℝ) ^ t - 1) * Real.log (1 - p) - 1) ≤
        (Real.exp 1 / (Real.exp 1 - 1)) * (S / L) + 1 - (v : ℝ) ^ t
      rw [hmW_eq]
      have hnum_le : -Real.lambertWNeg z + 1 ≤ (Real.exp 1 / (Real.exp 1 - 1)) * S := by
        have hinv_pos : 0 < 1 / (Real.exp 1 - 1) := div_pos zero_lt_one he_sub
        have hstep2 : (Real.exp 1 / (Real.exp 1 - 1)) * (S - 1) + 1 =
            (Real.exp 1 / (Real.exp 1 - 1)) * S - 1 / (Real.exp 1 - 1) := by
          field_simp [he_sub.ne']; ring
        linarith
      have hdiv_le := div_le_div_of_nonneg_right hnum_le hL_pos.le
      rw [mul_div_assoc] at hdiv_le; linarith
    exact (coveringArrayNumber_two_le_twoStage_lambertWNeg ht hlt hv).trans
      (twoStageLambdaTwoRows_monoOn_Ici ht hlt hv Set.self_mem_Ici hm_ge hm_ge)

/-- Concrete intended-domain witness at $(t, k, v) = (3, 10, 3)$ verifying joint satisfiability of
the $\lambda = 2$ two-stage alteration hypotheses and upper bound alongside the $\lambda v^t = 54$
counting lower bound. -/
theorem intended_domain_twoStageLambdaTwo_witness :
    -Real.exp (-1) < twoStageLambdaTwoArg 3 10 3 ∧
      twoStageLambdaTwoArg 3 10 3 < 0 ∧
      deriv (twoStageLambdaTwoRows 3 10 3) (twoStageLambdaTwoMinRows 3 10 3) = 0 ∧
      2 * 3 ^ 3 ≤ coveringArrayNumber 2 3 10 3 ∧
      (coveringArrayNumber 2 3 10 3 : ℝ) ≤
        twoStageLambdaTwoRows 3 10 3 (twoStageLambdaTwoMinRows 3 10 3) :=
  ⟨neg_exp_neg_one_lt_twoStageLambdaTwoArg (by norm_num) (by norm_num) (by norm_num),
   twoStageLambdaTwoArg_lt_zero (by norm_num) (by norm_num) (by norm_num),
   deriv_twoStageLambdaTwoRows_eq_zero (by norm_num) (by norm_num) (by norm_num),
   mul_pow_le_coveringArrayNumber 2 (by norm_num) (by norm_num),
   coveringArrayNumber_two_le_twoStage_lambertWNeg (by norm_num) (by norm_num) (by norm_num)⟩

end LambdaTwo

end Papers.arxiv_2211_01209
