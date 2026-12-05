module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason R. Calbert, Ryan E. Dougherty, "Upper
   Bounds for Covering Arrays of Higher Index", arXiv:2211.01209 (v1),
   https://arxiv.org/abs/2211.01209v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Lambert $W$ Branch Bounds and Binomial Tail Inequalities for Covering Arrays

This module formalizes under standard Lean axioms the analytic machinery on the Lambert $W$
branches $W_0$ (`Real.lambertW`) and $W_{-1}$ (`Real.lambertWNeg`), the Alzahrani--Salem lower
bound on $W_{-1}$, and the Cauchy--Schwarz and binomial-tail inequalities used in Mason R. Calbert
and Ryan E. Dougherty, *Upper Bounds for Covering Arrays of Higher Index* (`arXiv:2211.01209v1`).

## Main declarations

* `Papers.arxiv_2211_01209.interactionProb`, `Papers.arxiv_2211_01209.sljFactor`,
  `Papers.arxiv_2211_01209.sljLambertArg`: single-row coverage probability $p = 1 / v^t$,
  Cauchy--Schwarz factor $a = \sqrt{((1 - p)^{2\lambda} - p^{2\lambda}) / (1 - 2p)}$, and Lambert
  $W$ argument $x = \log(1 - p) / \bigl(e (\binom{k}{t} v^t a (1 - p))^{1/\lambda}\bigr)$.
* `Papers.arxiv_2211_01209.neg_exp_neg_one_lt_sljLambertArg`,
  `Papers.arxiv_2211_01209.sljLambertArg_lt_zero`,
  `Papers.arxiv_2211_01209.sljLambertArg_mem_Ioo`,
  `Papers.arxiv_2211_01209.div_log_mul_lambertW_sljLambertArg_lt_pow`: enclosure
  $-e^{-1} < x < 0$ and principal-branch exclusion $(1 / \log(1 - p)) W_0(x) < v^t$.
* `Papers.arxiv_2211_01209.eq_lambertW_or_lambertWNeg_of_mul_rpow_eq`,
  `Papers.arxiv_2211_01209.lambertWNeg_root_pos`,
  `Papers.arxiv_2211_01209.mul_rpow_eq_of_eq_lambertWNeg`,
  `Papers.arxiv_2211_01209.mul_rpow_le_of_lambertWNeg_le`,
  `Papers.arxiv_2211_01209.mul_rpow_lt_of_lambertWNeg_lt`: real branch characterization and
  monotonicity bounds for $a b^n n^c = d$.
* `Papers.arxiv_2211_01209.neg_div_exp_sub_one_mul_le_lambertWNeg`,
  `Papers.arxiv_2211_01209.lambertWNeg_div_neg_log_le_alzahrani`,
  `Papers.arxiv_2211_01209.mul_alzahrani_exp_le`,
  `Papers.arxiv_2211_01209.nat_mul_eight_ninths_pow_le`: Alzahrani--Salem lower bound on $W_{-1}$
  and derived logarithmic and two-stage exponential bounds.
* `Papers.arxiv_2211_01209.binomialFailureSum`,
  `Papers.arxiv_2211_01209.binomialFailureSum_le_sljFactor_mul_sqrt`,
  `Papers.arxiv_2211_01209.sqrt_sum_choose_sq_le_sum_choose`,
  `Papers.arxiv_2211_01209.sum_choose_le_pow_div`,
  `Papers.arxiv_2211_01209.sum_choose_le_div_mul_pow_div`: binomial failure tail sum and its
  Cauchy--Schwarz and $(e N / \lambda)^\lambda$ upper bounds.

## Source correspondence

* `ex_article.tex` (`arXiv:2211.01209v1`):
  - Section 3, Lemma 3.1:
    `neg_exp_neg_one_lt_sljLambertArg`, `sljLambertArg_lt_zero`, `sljLambertArg_mem_Ioo`.
  - Section 3, Lemma 3.2:
    `div_log_mul_lambertW_sljLambertArg_lt_pow`.
  - Section 3, Lemma 3.3:
    `eq_lambertW_or_lambertWNeg_of_mul_rpow_eq`, `div_neg_log_lt_lambertWNeg_root`,
    `lambertWNeg_root_pos`, `mul_rpow_eq_of_eq_lambertWNeg`, `mul_rpow_le_of_lambertWNeg_le`,
    `mul_rpow_lt_of_lambertWNeg_lt`.
  - Section 4, proof of Theorem 4.1 (`\label{eqn:binom_inequality}`, Footnote 2):
    `binomialFailureSum`, `binomialFailureSum_le_sljFactor_mul_sqrt`,
    `sqrt_sum_choose_sq_le_sum_choose`, `sum_choose_le_pow_div`, `sum_choose_le_div_mul_pow_div`.
  - Section 4, proof of Corollary 4.2 and
    Section 6, proof of Theorem 6.3:
    `neg_div_exp_sub_one_mul_le_lambertWNeg`, `neg_div_exp_sub_one_mul_lt_lambertWNeg`,
    `lambertWNeg_div_neg_log_lt_alzahrani`, `lambertWNeg_div_neg_log_le_alzahrani`,
    `mul_alzahrani_exp_le`, `nat_mul_eight_ninths_pow_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_01209

/-! ### Elementary exponential and algebraic helpers -/

/-- Strict inequality $x + 1 < e^x$ for every nonzero real number $x$. -/
private lemma add_one_lt_exp_of_ne_zero {x : ℝ} (hx : x ≠ 0) : x + 1 < Real.exp x := by
  rcases le_or_gt (x + 1) 0 with hle | hgt
  · exact hle.trans_lt (Real.exp_pos x)
  · have hhalf : 0 ≤ x / 2 + 1 := by linarith
    have hsq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hlt_sq : x + 1 < (x / 2 + 1) ^ 2 := by nlinarith
    have hle_exp : (x / 2 + 1) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
      pow_le_pow_left₀ hhalf (Real.add_one_le_exp (x / 2)) 2
    have hexp_sq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]
      ring_nf
    exact hlt_sq.trans_le (hle_exp.trans_eq hexp_sq)

/-- Global upper bound $x e^{-x} \le e^{-1}$ for all $x \in \mathbb{R}$. -/
private lemma mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have hle : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have hmul : x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
    mul_le_mul_of_nonneg_right hle (Real.exp_pos (-x)).le
  rw [← Real.exp_add] at hmul
  convert hmul using 2
  ring

/-- Strict decrease of $u \mapsto u e^{-u}$ on $[1, \infty)$. -/
private lemma mul_exp_neg_lt_of_lt {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) (hlt : u₁ < u₂) :
    u₂ * Real.exp (-u₂) < u₁ * Real.exp (-u₁) := by
  have hδ : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hexp : (u₂ - u₁) + 1 < Real.exp (u₂ - u₁) := add_one_lt_exp_of_ne_zero hδ
  have hu₁_pos : 0 < u₁ := zero_lt_one.trans_le hu₁
  have hprod : u₂ < u₁ * Real.exp (u₂ - u₁) := by
    calc u₂ = u₁ + 1 * (u₂ - u₁) := by ring
      _ ≤ u₁ + u₁ * (u₂ - u₁) := by nlinarith
      _ = u₁ * ((u₂ - u₁) + 1) := by ring
      _ < u₁ * Real.exp (u₂ - u₁) := mul_lt_mul_of_pos_left hexp hu₁_pos
  have hmul := mul_lt_mul_of_pos_right hprod (Real.exp_pos (-u₂))
  have hexp_eq : u₂ - u₁ + -u₂ = -u₁ := by ring
  rwa [mul_assoc, ← Real.exp_add, hexp_eq] at hmul

/-! ### Paper parameters: `interactionProb`, `sljFactor`, and `sljLambertArg` -/

/-- Single-row coverage probability $p = 1 / v^t$ that a uniformly random row over a $v$-ary
alphabet covers a fixed $t$-way interaction. -/
noncomputable def interactionProb (t v : ℕ) : ℝ :=
  1 / (v : ℝ) ^ t

/-- Definitional unfolding of `interactionProb`. -/
theorem interactionProb_def (t v : ℕ) : interactionProb t v = 1 / (v : ℝ) ^ t := by
  rfl

/-- For $v \ge 1$, the single-row coverage probability $p = 1 / v^t$ is strictly positive. -/
theorem interactionProb_pos {t v : ℕ} (hv : 1 ≤ v) : 0 < interactionProb t v := by
  rw [interactionProb_def]
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hv
  exact div_pos zero_lt_one (pow_pos hv_pos t)

/-- For $t \ge 2$ and $v \ge 2$, the single-row coverage probability satisfies $p \le 1 / 4$. -/
theorem interactionProb_le_one_fourth {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    interactionProb t v ≤ 1 / 4 := by
  rw [interactionProb_def]
  have hv_ge : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hpow : (4 : ℝ) ≤ (v : ℝ) ^ t := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
      _ ≤ (v : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) hv_ge t
  exact one_div_le_one_div_of_le (by norm_num) hpow

/-- For $t \ge 2$ and $v \ge 2$, the single-row coverage probability satisfies $p < 1$. -/
theorem interactionProb_lt_one {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    interactionProb t v < 1 :=
  (interactionProb_le_one_fourth ht hv).trans_lt (by norm_num)

/-- For $t \ge 2$ and $v \ge 2$, $1 - p > 0$. -/
theorem one_sub_interactionProb_pos {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    0 < 1 - interactionProb t v := by
  linarith [interactionProb_lt_one ht hv]

/-- For $t \ge 2$ and $v \ge 2$, $1 - 2p > 0$. -/
theorem one_sub_two_mul_interactionProb_pos {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    0 < 1 - 2 * interactionProb t v := by
  linarith [interactionProb_le_one_fourth ht hv]

/-- For $t \ge 2$ and $v \ge 2$, $\log(1 - p) < 0$. -/
theorem log_one_sub_interactionProb_neg {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    Real.log (1 - interactionProb t v) < 0 := by
  have hp_pos : 0 < interactionProb t v := interactionProb_pos (by omega)
  exact Real.log_neg (one_sub_interactionProb_pos ht hv) (by linarith)

/-- For $t \ge 2$ and $v \ge 2$, $p < -\log(1 - p)$. -/
theorem interactionProb_lt_neg_log_one_sub {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    interactionProb t v < -Real.log (1 - interactionProb t v) := by
  set p := interactionProb t v
  have hp_pos : 0 < p := interactionProb_pos (by omega)
  have hexp : 1 - p < Real.exp (-p) := by
    simpa [sub_eq_add_neg, add_comm] using add_one_lt_exp_of_ne_zero (neg_ne_zero.mpr hp_pos.ne')
  have hlog := Real.log_lt_log (one_sub_interactionProb_pos ht hv) hexp
  rw [Real.log_exp] at hlog
  linarith

/-- For $t \ge 2$ and $v \ge 2$, $-\log(1 - p) < p / (1 - p)$. -/
theorem neg_log_one_sub_interactionProb_lt_div {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    -Real.log (1 - interactionProb t v) < interactionProb t v / (1 - interactionProb t v) := by
  set p := interactionProb t v
  have hp_pos : 0 < p := interactionProb_pos (by omega)
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hid : p / (1 - p) + 1 = (1 - p)⁻¹ := by
    field_simp [h1p_pos.ne']
    ring
  have hexp : (1 - p)⁻¹ < Real.exp (p / (1 - p)) :=
    hid ▸ add_one_lt_exp_of_ne_zero (div_pos hp_pos h1p_pos).ne'
  have hlog := Real.log_lt_log (inv_pos.mpr h1p_pos) hexp
  rwa [Real.log_inv, Real.log_exp] at hlog

/-- For $t \ge 2$ and $v \ge 2$, $-\log(1 - p) < 1 / 3$. -/
theorem neg_log_one_sub_interactionProb_lt_one_third {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    -Real.log (1 - interactionProb t v) < 1 / 3 := by
  have hp_le : interactionProb t v ≤ 1 / 4 := interactionProb_le_one_fourth ht hv
  have h1p_pos : 0 < 1 - interactionProb t v := one_sub_interactionProb_pos ht hv
  have hdiv_le : interactionProb t v / (1 - interactionProb t v) ≤ 1 / 3 := by
    rw [div_le_iff₀ h1p_pos]
    linarith
  exact (neg_log_one_sub_interactionProb_lt_div ht hv).trans_le hdiv_le

/-- Geometric-sum Cauchy--Schwarz factor
$a = \sqrt{((1 - p)^{2\lambda} - p^{2\lambda}) / (1 - 2p)}$ in the Stein--Lovász--Johnson analysis
for index-$\lambda$ covering arrays. -/
noncomputable def sljFactor (t v lam : ℕ) : ℝ :=
  Real.sqrt (((1 - interactionProb t v) ^ (2 * lam) - (interactionProb t v) ^ (2 * lam)) /
    (1 - 2 * interactionProb t v))

/-- Definitional unfolding of `sljFactor`. -/
theorem sljFactor_def (t v lam : ℕ) :
    sljFactor t v lam =
      Real.sqrt (((1 - interactionProb t v) ^ (2 * lam) - (interactionProb t v) ^ (2 * lam)) /
        (1 - 2 * interactionProb t v)) := by
  rfl

/-- At $\lambda = 1$, the Cauchy--Schwarz factor `sljFactor t v 1` equals $1$. -/
@[simp]
theorem sljFactor_one {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) : sljFactor t v 1 = 1 := by
  rw [sljFactor_def]
  set p := interactionProb t v
  have hden : 1 - 2 * p ≠ 0 := (one_sub_two_mul_interactionProb_pos ht hv).ne'
  have hnum : (1 - p) ^ (2 * 1) - p ^ (2 * 1) = 1 - 2 * p := by ring
  rw [hnum, div_self hden, Real.sqrt_one]

/-- Telescoping geometric sum identity:
$(1 - 2p) \sum_{i=0}^{\lambda - 1} p^{2i} (1 - p)^{2(\lambda - 1 - i)} =
(1 - p)^{2\lambda} - p^{2\lambda}$. -/
private lemma geom_sum_sq_interactionProb (p : ℝ) (lam : ℕ) :
    (1 - 2 * p) * (∑ i ∈ Finset.range lam, (p ^ 2) ^ i * ((1 - p) ^ 2) ^ (lam - 1 - i)) =
      (1 - p) ^ (2 * lam) - p ^ (2 * lam) := by
  induction lam with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hsum_eq :
        (∑ i ∈ Finset.range m, (p ^ 2) ^ i * ((1 - p) ^ 2) ^ (m + 1 - 1 - i)) =
          ((1 - p) ^ 2) * ∑ i ∈ Finset.range m, (p ^ 2) ^ i * ((1 - p) ^ 2) ^ (m - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsub : m + 1 - 1 - i = (m - 1 - i) + 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [hsub, pow_succ]
      ring
    have hlhs :
        (1 - 2 * p) * (((1 - p) ^ 2) *
            ∑ i ∈ Finset.range m, (p ^ 2) ^ i * ((1 - p) ^ 2) ^ (m - 1 - i)) =
          ((1 - p) ^ 2) * ((1 - p) ^ (2 * m) - p ^ (2 * m)) := by
      rw [← mul_left_comm ((1 - p) ^ 2), ih]
    rw [hsum_eq, hlhs, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_add]
    ring

/-- Quotient form of the geometric sum for `sljFactor`. -/
private lemma sum_sq_eq_sljFactor_radicand {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) (lam : ℕ) :
    (∑ i ∈ Finset.range lam,
        (interactionProb t v ^ 2) ^ i * ((1 - interactionProb t v) ^ 2) ^ (lam - 1 - i)) =
      ((1 - interactionProb t v) ^ (2 * lam) - (interactionProb t v) ^ (2 * lam)) /
        (1 - 2 * interactionProb t v) := by
  rw [eq_div_iff (one_sub_two_mul_interactionProb_pos ht hv).ne', mul_comm]
  exact geom_sum_sq_interactionProb (interactionProb t v) lam

/-- Lower bound $(1 - p)^{\lambda - 1} \le a$ on the Cauchy--Schwarz factor `sljFactor`. -/
theorem one_sub_pow_pred_le_sljFactor {t v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (1 - interactionProb t v) ^ (lam - 1) ≤ sljFactor t v lam := by
  rw [sljFactor_def, ← sum_sq_eq_sljFactor_radicand ht hv lam]
  set p := interactionProb t v
  have h1p_nonneg : 0 ≤ (1 - p) ^ (lam - 1) :=
    pow_nonneg (one_sub_interactionProb_pos ht hv).le _
  have hle_sum : ((1 - p) ^ (lam - 1)) ^ 2 ≤
      ∑ i ∈ Finset.range lam, (p ^ 2) ^ i * ((1 - p) ^ 2) ^ (lam - 1 - i) := by
    have hterm0 : ((1 - p) ^ (lam - 1)) ^ 2 = (p ^ 2) ^ 0 * ((1 - p) ^ 2) ^ (lam - 1 - 0) := by
      simp [← pow_mul, mul_comm]
    rw [hterm0]
    exact Finset.single_le_sum (f := fun i ↦ (p ^ 2) ^ i * ((1 - p) ^ 2) ^ (lam - 1 - i))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  rw [← Real.sqrt_sq h1p_nonneg]
  exact Real.sqrt_le_sqrt hle_sum

/-- For $t \ge 2$, $v \ge 2$, and $\lambda \ge 1$, the Cauchy--Schwarz factor `sljFactor` is
strictly positive. -/
theorem sljFactor_pos {t v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    0 < sljFactor t v lam :=
  (pow_pos (one_sub_interactionProb_pos ht hv) (lam - 1)).trans_le
    (one_sub_pow_pred_le_sljFactor ht hv hlam)

/-- Strict upper bound $a < (1 - p)^\lambda / \sqrt{1 - 2p}$ on `sljFactor` for $\lambda \ge 1$. -/
theorem sljFactor_lt_one_sub_pow_div_sqrt {t v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    sljFactor t v lam <
      (1 - interactionProb t v) ^ lam / Real.sqrt (1 - 2 * interactionProb t v) := by
  rw [sljFactor_def]
  set p := interactionProb t v
  have hp_pow_pos : 0 < p ^ (2 * lam) := pow_pos (interactionProb_pos (by omega)) (2 * lam)
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hrad_pos : 0 < ((1 - p) ^ (2 * lam) - p ^ (2 * lam)) / (1 - 2 * p) := by
    rw [← sum_sq_eq_sljFactor_radicand ht hv lam]
    change 0 < ∑ i ∈ Finset.range lam, (p ^ 2) ^ i * ((1 - p) ^ 2) ^ (lam - 1 - i)
    have h0_pos : 0 < (p ^ 2) ^ 0 * ((1 - p) ^ 2) ^ (lam - 1 - 0) := by positivity
    exact h0_pos.trans_le
      (Finset.single_le_sum (f := fun i ↦ (p ^ 2) ^ i * ((1 - p) ^ 2) ^ (lam - 1 - i))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega)))
  have hdiv_lt : ((1 - p) ^ (2 * lam) - p ^ (2 * lam)) / (1 - 2 * p) <
      (1 - p) ^ (2 * lam) / (1 - 2 * p) :=
    div_lt_div_of_pos_right (by linarith) (one_sub_two_mul_interactionProb_pos ht hv)
  refine (Real.sqrt_lt_sqrt hrad_pos.le hdiv_lt).trans_eq ?_
  rw [Real.sqrt_div (pow_nonneg h1p_pos.le _), pow_mul', Real.sqrt_sq (pow_nonneg h1p_pos.le _)]

/-- Non-strict upper bound $a \le (1 - p)^\lambda / \sqrt{1 - 2p}$ on `sljFactor`. -/
theorem sljFactor_le_one_sub_pow_div_sqrt {t v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    sljFactor t v lam ≤
      (1 - interactionProb t v) ^ lam / Real.sqrt (1 - 2 * interactionProb t v) :=
  (sljFactor_lt_one_sub_pow_div_sqrt ht hv hlam).le

/-- Lambert $W$ argument
$x = \log(1 - p) / \bigl(e (\binom{k}{t} v^t a (1 - p))^{1/\lambda}\bigr)$ in the
Stein--Lovász--Johnson upper bound on covering array numbers. -/
noncomputable def sljLambertArg (t k v lam : ℕ) : ℝ :=
  Real.log (1 - interactionProb t v) /
    (Real.exp 1 * (((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
      (1 - interactionProb t v)) ^ (1 / (lam : ℝ))))

/-- Definitional unfolding of `sljLambertArg`. -/
theorem sljLambertArg_def (t k v lam : ℕ) :
    sljLambertArg t k v lam =
      Real.log (1 - interactionProb t v) /
        (Real.exp 1 * (((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
          (1 - interactionProb t v)) ^ (1 / (lam : ℝ)))) := by
  rfl

/-! ### Branch enclosure and principal-branch exclusion -/

/-- Lower bound $-\log(1 - p) < (\binom{k}{t} v^t a (1 - p))^{1/\lambda}$ comparing the negative
logarithm of $1 - p$ against the denominator factor of `sljLambertArg`. -/
theorem neg_log_lt_sljBase_rpow {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    -Real.log (1 - interactionProb t v) <
      ((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
        (1 - interactionProb t v)) ^ (1 / (lam : ℝ)) := by
  set p := interactionProb t v
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hchoose : (1 : ℝ) ≤ (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  have hv_ge : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hprod_ge : 1 ≤ (k.choose t : ℝ) * (v : ℝ) ^ t :=
    one_le_mul_of_one_le_of_one_le hchoose (one_le_pow₀ (by linarith))
  have hpow_lam : (1 - p) ^ lam ≤
      (k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p) := by
    conv_lhs => rw [show lam = (lam - 1) + 1 by omega, pow_succ]
    calc (1 - p) ^ (lam - 1) * (1 - p) = 1 * (1 - p) ^ (lam - 1) * (1 - p) := by ring
      _ ≤ ((k.choose t : ℝ) * (v : ℝ) ^ t) * sljFactor t v lam * (1 - p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hprod_ge (one_sub_pow_pred_le_sljFactor ht hv hlam)
            (pow_nonneg h1p_pos.le _) (by positivity)) h1p_pos.le
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hrpow_ge : 1 - p ≤
      ((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p)) ^ (1 / (lam : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg h1p_pos.le _) hpow_lam (one_div_nonneg.mpr hlam_pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h1p_pos.le, mul_one_div_cancel hlam_pos.ne',
      Real.rpow_one] at h1
  have hlog_lt : -Real.log (1 - p) < 1 - p := by
    linarith [interactionProb_le_one_fourth ht hv,
      neg_log_one_sub_interactionProb_lt_one_third ht hv]
  exact hlog_lt.trans_le hrpow_ge

/-- For $2 \le t \le k$, $v \ge 2$, and $\lambda \ge 1$, $-e^{-1} < x$. -/
theorem neg_exp_neg_one_lt_sljLambertArg {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    -Real.exp (-1) < sljLambertArg t k v lam := by
  rw [sljLambertArg_def]
  set R := ((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
    (1 - interactionProb t v)) ^ (1 / (lam : ℝ))
  have hlog_lt : -Real.log (1 - interactionProb t v) < R :=
    neg_log_lt_sljBase_rpow ht htk hv hlam
  have hR_pos : 0 < R := (neg_pos.mpr (log_one_sub_interactionProb_neg ht hv)).trans hlog_lt
  rw [lt_div_iff₀ (mul_pos (Real.exp_pos 1) hR_pos)]
  have hexp_mul : -Real.exp (-1) * (Real.exp 1 * R) = -R := by
    rw [← mul_assoc, neg_mul, ← Real.exp_add]
    simp
  linarith

/-- For $2 \le t \le k$, $v \ge 2$, and $\lambda \ge 1$, $x < 0$. -/
theorem sljLambertArg_lt_zero {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    sljLambertArg t k v lam < 0 := by
  rw [sljLambertArg_def]
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hslj_pos : 0 < sljFactor t v lam := sljFactor_pos ht hv hlam
  have h1p_pos : 0 < 1 - interactionProb t v := one_sub_interactionProb_pos ht hv
  have hbase_pos :
      0 < (k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - interactionProb t v) := by
    positivity
  exact div_neg_of_neg_of_pos (log_one_sub_interactionProb_neg ht hv)
    (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hbase_pos _))

/-- Combined open-interval membership `sljLambertArg t k v lam ∈ Set.Ioo (-Real.exp (-1)) 0`. -/
theorem sljLambertArg_mem_Ioo {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    sljLambertArg t k v lam ∈ Set.Ioo (-Real.exp (-1)) 0 :=
  ⟨neg_exp_neg_one_lt_sljLambertArg ht htk hv hlam, sljLambertArg_lt_zero ht htk hv hlam⟩

/-- Principal-branch upper bound $(1 / \log(1 - p)) W_0(x) < v^t$ showing that choosing $W_0$
violates the covering-array lower bound $\lambda v^t$. -/
theorem div_log_mul_lambertW_sljLambertArg_lt_pow {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (1 / Real.log (1 - interactionProb t v)) *
      Real.lambertW (sljLambertArg t k v lam) < (v : ℝ) ^ t := by
  set p := interactionProb t v
  have hW_gt : -1 < Real.lambertW (sljLambertArg t k v lam) :=
    Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_sljLambertArg ht htk hv hlam)
  have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
  have hmul_lt : (1 / Real.log (1 - p)) * Real.lambertW (sljLambertArg t k v lam) <
      1 / (-Real.log (1 - p)) :=
    (mul_lt_mul_of_neg_left hW_gt (one_div_neg.mpr hlog_neg)).trans_eq (by ring)
  have hinv_lt : 1 / (-Real.log (1 - p)) < (v : ℝ) ^ t :=
    (one_div_lt_one_div_of_lt (interactionProb_pos (by omega))
      (interactionProb_lt_neg_log_one_sub ht hv)).trans_eq
      (by rw [interactionProb_def, one_div_one_div])
  exact hmul_lt.trans hinv_lt

/-! ### Real branch characterization and monotonicity of `a * b ^ n * n ^ c = d` -/

/-- Helper lemma: for $b > 0$ with $b \ne 1$, $\log b \ne 0$. -/
private lemma log_ne_zero_of_pos_ne_one {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    Real.log b ≠ 0 := by
  rcases lt_or_gt_of_ne hb1 with hlt | hgt
  · exact (Real.log_neg hb hlt).ne
  · exact (Real.log_pos hgt).ne'

/-- Complete real branch classification for $a b^n n^c = d$ with $a, b, d, n > 0$, $b \ne 1$, and
$c \ne 0$: setting $z = \frac{1}{c} (d / a)^{1/c} \log b$, we have $z \ge -e^{-1}$ and either
$n = \frac{c}{\log b} W_0(z)$ or both $z < 0$ and $n = \frac{c}{\log b} W_{-1}(z)$. -/
theorem eq_lambertW_or_lambertWNeg_of_mul_rpow_eq {a b c d n : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hb1 : b ≠ 1) (hc : c ≠ 0) (hd : 0 < d) (hn : 0 < n) (heq : a * b ^ n * n ^ c = d) :
    let z := (1 / c) * (d / a) ^ (1 / c) * Real.log b;
    -Real.exp (-1) ≤ z ∧
      (n = (c / Real.log b) * Real.lambertW z ∨
        (z < 0 ∧ n = (c / Real.log b) * Real.lambertWNeg z)) := by
  intro z
  have hlog_ne : Real.log b ≠ 0 := log_ne_zero_of_pos_ne_one hb hb1
  have hda_pos : 0 < d / a := div_pos hd ha
  have hbn_eq : b ^ n * n ^ c = d / a := (eq_div_iff ha.ne').mpr (by linarith)
  have hlog_eq : n * Real.log b + c * Real.log n = Real.log (d / a) := by
    have h := congrArg Real.log hbn_eq
    rwa [Real.log_mul (Real.rpow_pos_of_pos hb n).ne' (Real.rpow_pos_of_pos hn c).ne',
      Real.log_rpow hb, Real.log_rpow hn] at h
  set w : ℝ := (n * Real.log b) / c
  have hw_log : w + Real.log n = Real.log ((d / a) ^ (1 / c)) := by
    rw [Real.log_rpow hda_pos]
    dsimp [w]
    field_simp [hc]
    linarith
  have hrpow : Real.exp w * n = (d / a) ^ (1 / c) := by
    have h := congrArg Real.exp hw_log
    rwa [Real.exp_add, Real.exp_log hn, Real.exp_log (Real.rpow_pos_of_pos hda_pos _)] at h
  have hw_exp : w * Real.exp w = z := by
    calc w * Real.exp w = ((Real.log b) / c) * (Real.exp w * n) := by ring
      _ = ((Real.log b) / c) * (d / a) ^ (1 / c) := by rw [hrpow]
      _ = z := by ring
  have hn_eq_w : n = (c / Real.log b) * w := by
    dsimp [w]
    field_simp [hc, hlog_ne]
  have hz_ge : -Real.exp (-1) ≤ z := hw_exp ▸ Real.neg_exp_neg_one_le_mul_exp w
  refine ⟨hz_ge, ?_⟩
  rcases le_or_gt 0 z with hz_nonneg | hz_neg
  · exact Or.inl (by rw [hn_eq_w, (Real.mul_exp_eq_iff_of_nonneg hz_nonneg w).mp hw_exp])
  · rcases eq_or_lt_of_le hz_ge with hz_eq | hz_gt
    · have hw_eq : w = -1 :=
        (Real.mul_exp_eq_neg_exp_neg_one_iff w).mp (hw_exp.trans hz_eq.symm)
      exact Or.inl (by rw [hn_eq_w, hw_eq, ← hz_eq, Real.lambertW_neg_exp_neg_one])
    · rcases (Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hz_gt hz_neg w).mp hw_exp with
          hw_W | hw_WNeg
      · exact Or.inl (by rw [hn_eq_w, hw_W])
      · exact Or.inr ⟨hz_neg, by rw [hn_eq_w, hw_WNeg]⟩

/-- When $a, c, d > 0$, $0 < b < 1$, and $z = \frac{1}{c}(d / a)^{1/c}\log b > -e^{-1}$, the
$W_{-1}$-branch root satisfies $\frac{c}{-\log b} < \frac{c}{\log b} W_{-1}(z)$. -/
theorem div_neg_log_lt_lambertWNeg_root {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hd : 0 < d)
    (hz : -Real.exp (-1) < (1 / c) * (d / a) ^ (1 / c) * Real.log b) :
    c / (-Real.log b) <
      (c / Real.log b) * Real.lambertWNeg ((1 / c) * (d / a) ^ (1 / c) * Real.log b) := by
  set z := (1 / c) * (d / a) ^ (1 / c) * Real.log b
  have hlog_neg : Real.log b < 0 := Real.log_neg hb hb1
  have hz_neg : z < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (one_div_pos.mpr hc) (Real.rpow_pos_of_pos (div_pos hd ha) _))
      hlog_neg
  have hmul := mul_lt_mul_of_neg_left (Real.lambertWNeg_lt_neg_one hz hz_neg)
    (div_neg_of_pos_of_neg hc hlog_neg)
  exact (show (c / Real.log b) * (-1) = c / (-Real.log b) by ring) ▸ hmul

/-- Strict positivity of the $W_{-1}$-branch root $\frac{c}{\log b} W_{-1}(z) > 0$ when
$a, c, d > 0$, $0 < b < 1$, and $z = \frac{1}{c}(d / a)^{1/c}\log b > -e^{-1}$. -/
theorem lambertWNeg_root_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hd : 0 < d)
    (hz : -Real.exp (-1) < (1 / c) * (d / a) ^ (1 / c) * Real.log b) :
    0 < (c / Real.log b) * Real.lambertWNeg ((1 / c) * (d / a) ^ (1 / c) * Real.log b) :=
  (div_pos hc (neg_pos.mpr (Real.log_neg hb hb1))).trans
    (div_neg_log_lt_lambertWNeg_root ha hb hb1 hc hd hz)

/-- Exact root evaluation: at $n = \frac{c}{\log b} W_{-1}(z)$ with
$z = \frac{1}{c}(d / a)^{1/c}\log b > -e^{-1}$ and $0 < b < 1$, we have $a b^n n^c = d$. -/
theorem mul_rpow_eq_of_eq_lambertWNeg {a b c d n : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hd : 0 < d)
    (hz : -Real.exp (-1) < (1 / c) * (d / a) ^ (1 / c) * Real.log b)
    (hn : n = (c / Real.log b) * Real.lambertWNeg ((1 / c) * (d / a) ^ (1 / c) * Real.log b)) :
    a * b ^ n * n ^ c = d := by
  set z := (1 / c) * (d / a) ^ (1 / c) * Real.log b
  have hlog_neg : Real.log b < 0 := Real.log_neg hb hb1
  have hz_neg : z < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (one_div_pos.mpr hc) (Real.rpow_pos_of_pos (div_pos hd ha) _))
      hlog_neg
  have hn_pos : 0 < n := hn ▸ lambertWNeg_root_pos ha hb hb1 hc hd hz
  set w := Real.lambertWNeg z
  have hw_eq : w = (n * Real.log b) / c := by
    rw [hn]
    field_simp [hc.ne', hlog_neg.ne]
  have hn_exp : n * Real.exp w = (d / a) ^ (1 / c) := by
    refine mul_left_cancel₀ (div_ne_zero hlog_neg.ne hc.ne') ?_
    calc ((Real.log b) / c) * (n * Real.exp w) = ((n * Real.log b) / c) * Real.exp w := by ring
      _ = w * Real.exp w := by rw [← hw_eq]
      _ = z := Real.lambertWNeg_mul_exp hz.le hz_neg
      _ = ((Real.log b) / c) * (d / a) ^ (1 / c) := by ring
  have hrpow_c : (n * Real.exp w) ^ c = ((d / a) ^ (1 / c)) ^ c := by rw [hn_exp]
  rw [Real.mul_rpow hn_pos.le (Real.exp_pos w).le, ← Real.rpow_mul (div_pos hd ha).le,
    one_div_mul_cancel hc.ne', Real.rpow_one, Real.rpow_def_of_pos (Real.exp_pos w),
    Real.log_exp, hw_eq, div_mul_cancel₀ _ hc.ne', ← mul_comm (Real.log b),
    ← Real.rpow_def_of_pos hb] at hrpow_c
  calc a * b ^ n * n ^ c = a * (n ^ c * b ^ n) := by ring
    _ = a * (d / a) := by rw [hrpow_c]
    _ = d := mul_div_cancel₀ d ha.ne'

/-- Strict decay past the $W_{-1}$-branch root: if $\frac{c}{\log b} W_{-1}(z) < n$ with
$a, c, d > 0$, $0 < b < 1$, and $z = \frac{1}{c}(d / a)^{1/c}\log b > -e^{-1}$, then
$a b^n n^c < d$. -/
theorem mul_rpow_lt_of_lambertWNeg_lt {a b c d n : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hd : 0 < d)
    (hz : -Real.exp (-1) < (1 / c) * (d / a) ^ (1 / c) * Real.log b)
    (hn : (c / Real.log b) * Real.lambertWNeg ((1 / c) * (d / a) ^ (1 / c) * Real.log b) < n) :
    a * b ^ n * n ^ c < d := by
  set z := (1 / c) * (d / a) ^ (1 / c) * Real.log b
  have hlog_neg : Real.log b < 0 := Real.log_neg hb hb1
  have hL_pos : 0 < -Real.log b := neg_pos.mpr hlog_neg
  have hz_neg : z < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (one_div_pos.mpr hc) (Real.rpow_pos_of_pos (div_pos hd ha) _))
      hlog_neg
  have hn_pos : 0 < n := (lambertWNeg_root_pos ha hb hb1 hc hd hz).trans hn
  set u₀ := -Real.lambertWNeg z
  set u := (n * (-Real.log b)) / c
  have hu₀_gt : 1 < u₀ := by linarith [Real.lambertWNeg_lt_neg_one hz hz_neg]
  have hu₀_eq : u₀ = (((c / Real.log b) * Real.lambertWNeg z) * (-Real.log b)) / c := by
    dsimp [u₀]
    field_simp [hc.ne', hlog_neg.ne]
  have hu_gt : u₀ < u :=
    hu₀_eq ▸ div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hn hL_pos) hc
  have hu₀_exp : u₀ * Real.exp (-u₀) = -z := by
    have hw := Real.lambertWNeg_mul_exp hz.le hz_neg
    have hneg : -u₀ = Real.lambertWNeg z := neg_neg _
    rw [hneg]
    linarith
  have hlt_neg_z : u * Real.exp (-u) < -z :=
    (mul_exp_neg_lt_of_lt hu₀_gt.le hu_gt).trans_eq hu₀_exp
  have hn_exp_lt : n * Real.exp (-u) < (d / a) ^ (1 / c) := by
    refine lt_of_mul_lt_mul_left ?_ (div_pos hL_pos hc).le
    have hlhs : ((-Real.log b) / c) * (n * Real.exp (-u)) = u * Real.exp (-u) := by ring
    have hrhs : ((-Real.log b) / c) * (d / a) ^ (1 / c) = -z := by ring
    rwa [hlhs, hrhs]
  have hrpow_lt : (n * Real.exp (-u)) ^ c < ((d / a) ^ (1 / c)) ^ c :=
    Real.rpow_lt_rpow (mul_pos hn_pos (Real.exp_pos _)).le hn_exp_lt hc
  have harg : -u * c = Real.log b * n := by
    dsimp [u]
    field_simp [hc.ne']
  rw [Real.mul_rpow hn_pos.le (Real.exp_pos (-u)).le, ← Real.rpow_mul (div_pos hd ha).le,
    one_div_mul_cancel hc.ne', Real.rpow_one, Real.rpow_def_of_pos (Real.exp_pos (-u)),
    Real.log_exp, harg, ← Real.rpow_def_of_pos hb] at hrpow_lt
  calc a * b ^ n * n ^ c = a * (n ^ c * b ^ n) := by ring
    _ < a * (d / a) := mul_lt_mul_of_pos_left hrpow_lt ha
    _ = d := mul_div_cancel₀ d ha.ne'

/-- Non-strict decay past the $W_{-1}$-branch root: if $\frac{c}{\log b} W_{-1}(z) \le n$ with
$a, c, d > 0$, $0 < b < 1$, and $z = \frac{1}{c}(d / a)^{1/c}\log b > -e^{-1}$, then
$a b^n n^c \le d$. -/
theorem mul_rpow_le_of_lambertWNeg_le {a b c d n : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hd : 0 < d)
    (hz : -Real.exp (-1) < (1 / c) * (d / a) ^ (1 / c) * Real.log b)
    (hn : (c / Real.log b) * Real.lambertWNeg ((1 / c) * (d / a) ^ (1 / c) * Real.log b) ≤ n) :
    a * b ^ n * n ^ c ≤ d := by
  rcases eq_or_lt_of_le hn with heq | hlt
  · exact (mul_rpow_eq_of_eq_lambertWNeg ha hb hb1 hc hd hz heq.symm).le
  · exact (mul_rpow_lt_of_lambertWNeg_lt ha hb hb1 hc hd hz hlt).le

/-! ### Alzahrani--Salem $W_{-1}$ lower bound and two-stage exponential bounds -/

/-- Strict Alzahrani--Salem lower bound on $W_{-1}$ away from the tangency point $z = e - 2$:
for $z \ge 0$ with $z \ne e - 2$, $-\frac{e}{e - 1}(z + 1) < W_{-1}(-e^{-z - 1})$. -/
theorem neg_div_exp_sub_one_mul_lt_lambertWNeg {z : ℝ} (hz : 0 ≤ z) (hne : z ≠ Real.exp 1 - 2) :
    -(Real.exp 1 / (Real.exp 1 - 1)) * (z + 1) < Real.lambertWNeg (-Real.exp (-z - 1)) := by
  have he_sub : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  set u : ℝ := (Real.exp 1 / (Real.exp 1 - 1)) * (z + 1)
  have hu_gt : 1 < u := by
    calc (1 : ℝ) < Real.exp 1 / (Real.exp 1 - 1) := (one_lt_div he_sub).mpr (by linarith)
      _ ≤ (Real.exp 1 / (Real.exp 1 - 1)) * (z + 1) :=
          le_mul_of_one_le_right (div_pos (Real.exp_pos 1) he_sub).le (by linarith)
  have hu_ne : u / Real.exp 1 - 1 ≠ 0 := by
    intro hzero
    have hdiv : u / Real.exp 1 = (z + 1) / (Real.exp 1 - 1) := by
      dsimp [u]
      field_simp [he_sub.ne', (Real.exp_pos 1).ne']
    have h2 : z + 1 = Real.exp 1 - 1 := (div_eq_one_iff_eq he_sub.ne').mp (by linarith)
    exact hne (by linarith)
  have hu_div_lt : u / Real.exp 1 < Real.exp (u / Real.exp 1 - 1) := by
    linarith [add_one_lt_exp_of_ne_zero hu_ne]
  have hexp_ident : (u / Real.exp 1 - 1) + (1 + (-u)) = -z - 1 := by
    dsimp [u]
    field_simp [he_sub.ne', (Real.exp_pos 1).ne']
    ring
  have hu_exp_lt : u * Real.exp (-u) < Real.exp (-z - 1) := by
    calc u * Real.exp (-u)
        = (u / Real.exp 1) * (Real.exp 1 * Real.exp (-u)) := by field_simp [(Real.exp_pos 1).ne']
      _ < Real.exp (u / Real.exp 1 - 1) * (Real.exp 1 * Real.exp (-u)) :=
          mul_lt_mul_of_pos_right hu_div_lt (by positivity)
      _ = Real.exp (-z - 1) := by rw [← Real.exp_add, ← Real.exp_add, hexp_ident]
  have hx_ge : -Real.exp (-1) ≤ -Real.exp (-z - 1) :=
    neg_le_neg (Real.exp_le_exp.mpr (by linarith))
  have hxy : -Real.exp (-z - 1) < (-u) * Real.exp (-u) := by linarith
  have hanti := Real.lambertWNeg_strictAntiOn ⟨hx_ge, neg_lt_zero.mpr (Real.exp_pos _)⟩
    ⟨hx_ge.trans hxy.le, mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)⟩ hxy
  rw [Real.lambertWNeg_mul_exp_self (by linarith)] at hanti
  exact (show -(Real.exp 1 / (Real.exp 1 - 1)) * (z + 1) = -u by ring) ▸ hanti

/-- Alzahrani--Salem lower bound on the lower Lambert $W$ branch: for every $z \ge 0$,
$-\frac{e}{e - 1}(z + 1) \le W_{-1}(-e^{-z - 1})$. -/
theorem neg_div_exp_sub_one_mul_le_lambertWNeg {z : ℝ} (hz : 0 ≤ z) :
    -(Real.exp 1 / (Real.exp 1 - 1)) * (z + 1) ≤ Real.lambertWNeg (-Real.exp (-z - 1)) := by
  rcases eq_or_ne z (Real.exp 1 - 2) with rfl | hne
  · have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have he_sub : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr he1).ne'
    have hlhs : -(Real.exp 1 / (Real.exp 1 - 1)) * (Real.exp 1 - 2 + 1) = -Real.exp 1 := by
      field_simp [he_sub]
      ring
    have hrhs : -Real.exp (-(Real.exp 1 - 2) - 1) = (-Real.exp 1) * Real.exp (-Real.exp 1) := by
      rw [show -(Real.exp 1 - 2) - 1 = 1 + (-Real.exp 1) by ring, Real.exp_add]
      ring
    rw [hlhs, hrhs, Real.lambertWNeg_mul_exp_self (by linarith)]
  · exact (neg_div_exp_sub_one_mul_lt_lambertWNeg hz hne).le

/-- Strict logarithmic upper bound eliminating $W_{-1}$ via the Alzahrani--Salem inequality:
for $0 < L < B$,
$-W_{-1}(-L / (e B)) / L < \frac{e}{(e - 1) L} \bigl(1 + \log(1 + B / L)\bigr)$. -/
theorem lambertWNeg_div_neg_log_lt_alzahrani {B L : ℝ} (hL : 0 < L) (hBL : L < B) :
    -(Real.lambertWNeg (-L / (Real.exp 1 * B))) / L <
      (Real.exp 1 / ((Real.exp 1 - 1) * L)) * (1 + Real.log (1 + B / L)) := by
  have hB : 0 < B := hL.trans hBL
  set z : ℝ := Real.log (B / L)
  have hz_pos : 0 < z := Real.log_pos ((one_lt_div hL).mpr hBL)
  have hexp_eq : -L / (Real.exp 1 * B) = -Real.exp (-z - 1) := by
    rw [neg_div, show -z - 1 = -(z + 1) by ring, Real.exp_neg, Real.exp_add,
      Real.exp_log (div_pos hB hL)]
    field_simp [hL.ne', hB.ne', (Real.exp_pos 1).ne']
  have halz := hexp_eq.symm ▸ neg_div_exp_sub_one_mul_le_lambertWNeg hz_pos.le
  have he_sub : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hlog_lt : z < Real.log (1 + B / L) := Real.log_lt_log (div_pos hB hL) (by linarith)
  have hstep1 : -Real.lambertWNeg (-L / (Real.exp 1 * B)) / L ≤
      ((Real.exp 1 / (Real.exp 1 - 1)) * (1 + z)) / L :=
    div_le_div_of_nonneg_right (by linarith) hL.le
  have hrewrite : ((Real.exp 1 / (Real.exp 1 - 1)) * (1 + z)) / L =
      (Real.exp 1 / ((Real.exp 1 - 1) * L)) * (1 + z) := by field_simp [he_sub.ne', hL.ne']
  exact hstep1.trans_lt (hrewrite ▸ mul_lt_mul_of_pos_left (by linarith)
    (div_pos (Real.exp_pos 1) (mul_pos he_sub hL)))

/-- Non-strict logarithmic upper bound eliminating $W_{-1}$ via the Alzahrani--Salem inequality:
for $0 < L < B$,
$-W_{-1}(-L / (e B)) / L \le \frac{e}{(e - 1) L} \bigl(1 + \log(1 + B / L)\bigr)$. -/
theorem lambertWNeg_div_neg_log_le_alzahrani {B L : ℝ} (hL : 0 < L) (hBL : L < B) :
    -(Real.lambertWNeg (-L / (Real.exp 1 * B))) / L ≤
      (Real.exp 1 / ((Real.exp 1 - 1) * L)) * (1 + Real.log (1 + B / L)) :=
  (lambertWNeg_div_neg_log_lt_alzahrani hL hBL).le

/-- Uniform contraction bound for the general two-stage alteration parameter: for every $u \ge 0$,
setting $c = \frac{e}{e - 1}(1 + \log(1 + u))$, we have $u c e^{1 - c} \le 8 / 9$. -/
theorem mul_alzahrani_exp_le {u : ℝ} (hu : 0 ≤ u) :
    let c := (Real.exp 1 / (Real.exp 1 - 1)) * (1 + Real.log (1 + u));
    u * c * Real.exp (1 - c) ≤ 8 / 9 := by
  intro c
  set e : ℝ := Real.exp 1
  have he_gt : 2.71 < e := by linarith [Real.exp_one_gt_d9]
  have he_lt : e < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he_sub : 0 < e - 1 := by linarith
  set t : ℝ := (1 + Real.log (1 + u)) / (e - 1)
  have hlog_nonneg : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have het_eq : (e - 1) * t = 1 + Real.log (1 + u) := mul_div_cancel₀ _ he_sub.ne'
  have hc_eq : c = e * t := by ring
  have hu_eq : u = Real.exp ((e - 1) * t - 1) - 1 := by
    rw [show (e - 1) * t - 1 = Real.log (1 + u) by linarith, Real.exp_log (by linarith)]
    ring
  have hprod_eq : u * c * Real.exp (1 - c) =
      (e * t * Real.exp (-t)) * (1 - Real.exp (1 - (e - 1) * t)) := by
    rw [hu_eq, hc_eq]
    have hsub_mul : (Real.exp ((e - 1) * t - 1) - 1) * (e * t) * Real.exp (1 - e * t) =
        (e * t) * (Real.exp (((e - 1) * t - 1) + (1 - e * t)) - Real.exp (1 - e * t)) := by
      rw [Real.exp_add]
      ring
    rw [hsub_mul, show (e - 1) * t - 1 + (1 - e * t) = -t by ring,
      show 1 - e * t = -t + (1 - (e - 1) * t) by ring, Real.exp_add]
    ring
  rw [hprod_eq]
  have hfac1_le_one : e * t * Real.exp (-t) ≤ 1 := by
    calc e * t * Real.exp (-t) = e * (t * Real.exp (-t)) := by ring
      _ ≤ e * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one t) (by positivity)
      _ = Real.exp (1 + (-1)) := (Real.exp_add 1 (-1)).symm
      _ = 1 := by simp
  have hfac2_nonneg : 0 ≤ 1 - Real.exp (1 - (e - 1) * t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : 1 - (e - 1) * t ≤ 0)]
  have hfac2_le_one : 1 - Real.exp (1 - (e - 1) * t) ≤ 1 := by
    linarith [Real.exp_pos (1 - (e - 1) * t)]
  rcases le_or_gt t (5 / 3) with ht_le | ht_gt
  · have ht_pos : 0 < t := div_pos (by linarith) he_sub
    have hexp_neg2_gt : (1 / 9 : ℝ) < Real.exp (-2) := by
      have hexp2 : Real.exp 2 = e ^ 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
      rw [Real.exp_neg, hexp2, one_div]
      exact inv_lt_inv₀ (by norm_num) (by positivity) |>.mpr (by nlinarith)
    have hexp_gt : (1 / 9 : ℝ) < Real.exp (1 - (e - 1) * t) :=
      hexp_neg2_gt.trans (Real.exp_lt_exp.mpr (by nlinarith))
    exact (mul_le_mul hfac1_le_one (by linarith) hfac2_nonneg zero_le_one).trans_eq (one_mul _)
  · have ht_decay : t * Real.exp (-t) < (5 / 3 : ℝ) * Real.exp (-(5 / 3 : ℝ)) :=
      mul_exp_neg_lt_of_lt (by norm_num) ht_gt
    have he_mul : e * t * Real.exp (-t) < (5 / 3) * Real.exp (-2 / 3) := by
      calc e * t * Real.exp (-t) = e * (t * Real.exp (-t)) := by ring
        _ < e * ((5 / 3 : ℝ) * Real.exp (-(5 / 3 : ℝ))) :=
            mul_lt_mul_of_pos_left ht_decay (Real.exp_pos 1)
        _ = (5 / 3) * (Real.exp 1 * Real.exp (-(5 / 3 : ℝ))) := by ring
        _ = (5 / 3) * Real.exp (-2 / 3) := by
            rw [← Real.exp_add, show (1 : ℝ) + -(5 / 3 : ℝ) = -2 / 3 by norm_num]
    have hexp_twothirds : (15 / 8 : ℝ) < Real.exp (2 / 3) := by
      by_contra hle
      push Not at hle
      have hcube : (Real.exp (2 / 3)) ^ 3 ≤ (15 / 8 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 3
      have hexp_cube : (Real.exp (2 / 3)) ^ 3 = e ^ 2 := by
        rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (2 / 3) = 1 + 1 by norm_num,
          Real.exp_add, sq]
      rw [hexp_cube] at hcube
      nlinarith
    have h53_le : (5 / 3 : ℝ) * Real.exp (-2 / 3) ≤ 8 / 9 := by
      have hmul := mul_lt_mul_of_pos_right hexp_twothirds (Real.exp_pos (-2 / 3))
      rw [← Real.exp_add] at hmul
      norm_num at hmul
      linarith
    exact (mul_le_mul (he_mul.le.trans h53_le) hfac2_le_one hfac2_nonneg (by norm_num)).trans_eq
      (mul_one _)

/-- Uniform bound $\lambda (8 / 9)^\lambda \le 4$ for every $\lambda \in \mathbb{N}$. -/
theorem nat_mul_eight_ninths_pow_le (lam : ℕ) :
    (lam : ℝ) * (8 / 9 : ℝ) ^ lam ≤ 4 := by
  have hbase : (8 / 9 : ℝ) ≤ Real.exp (-1 / 9) := by linarith [Real.add_one_le_exp (-1 / 9 : ℝ)]
  have hpow : (8 / 9 : ℝ) ^ lam ≤ Real.exp (-(lam : ℝ) / 9) := by
    calc (8 / 9 : ℝ) ^ lam ≤ (Real.exp (-1 / 9)) ^ lam := pow_le_pow_left₀ (by norm_num) hbase lam
      _ = Real.exp ((lam : ℝ) * (-1 / 9)) := (Real.exp_nat_mul (-1 / 9) lam).symm
      _ = Real.exp (-(lam : ℝ) / 9) := by ring_nf
  have hmul_le : (lam : ℝ) * (8 / 9 : ℝ) ^ lam ≤ 9 * Real.exp (-1) := by
    calc (lam : ℝ) * (8 / 9 : ℝ) ^ lam
        ≤ (lam : ℝ) * Real.exp (-(lam : ℝ) / 9) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg lam)
      _ = 9 * (((lam : ℝ) / 9) * Real.exp (-((lam : ℝ) / 9))) := by ring_nf
      _ ≤ 9 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one ((lam : ℝ) / 9)) (by norm_num)
  have hexp_lt : 9 * Real.exp (-1) < 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  exact hmul_le.trans hexp_lt.le

/-! ### Binomial failure tail sum and Cauchy--Schwarz / binomial sum bounds -/

/-- Binomial lower-tail probability $\sum_{i = 0}^{\lambda - 1} \binom{N}{i} p^i (1 - p)^{N - i}$
that a fixed $t$-way interaction appears fewer than $\lambda$ times across $N$ independent rows. -/
noncomputable def binomialFailureSum (N lam : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range lam, (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i)

/-- Definitional unfolding of `binomialFailureSum`. -/
theorem binomialFailureSum_def (N lam : ℕ) (p : ℝ) :
    binomialFailureSum N lam p =
      ∑ i ∈ Finset.range lam, (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) := by
  rfl

/-- At $\lambda = 0$, the binomial failure tail sum is $0$. -/
@[simp, grind =]
theorem binomialFailureSum_zero (N : ℕ) (p : ℝ) : binomialFailureSum N 0 p = 0 := by
  simp [binomialFailureSum_def]

/-- At $\lambda = 1$, the binomial failure tail sum equals $(1 - p)^N$. -/
theorem binomialFailureSum_one (N : ℕ) (p : ℝ) : binomialFailureSum N 1 p = (1 - p) ^ N := by
  simp [binomialFailureSum_def]

/-- At $\lambda = 2$, the binomial failure tail sum equals $(1 - p)^N + N p (1 - p)^{N - 1}$. -/
theorem binomialFailureSum_two (N : ℕ) (p : ℝ) :
    binomialFailureSum N 2 p = (1 - p) ^ N + (N : ℝ) * p * (1 - p) ^ (N - 1) := by
  rw [binomialFailureSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- For $0 \le p \le 1$, the binomial failure tail sum is nonnegative. -/
theorem binomialFailureSum_nonneg (N lam : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ binomialFailureSum N lam p := by
  rw [binomialFailureSum_def]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Cauchy--Schwarz upper bound on `binomialFailureSum`: for $t, v \ge 2$ and $1 \le \lambda \le N$,
$\sum_{i=0}^{\lambda-1} \binom{N}{i} p^i (1 - p)^{N - i} \le
(1 - p)^{N - \lambda + 1} a \sqrt{\sum_{i=0}^{\lambda-1} \binom{N}{i}^2}$. -/
theorem binomialFailureSum_le_sljFactor_mul_sqrt {N t v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) (hN : lam ≤ N) :
    binomialFailureSum N lam (interactionProb t v) ≤
      (1 - interactionProb t v) ^ (N - lam + 1) * sljFactor t v lam *
        Real.sqrt (∑ i ∈ Finset.range lam, ((N.choose i : ℝ)) ^ 2) := by
  set p := interactionProb t v
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range lam)
    (fun i ↦ p ^ i * (1 - p) ^ (N - i)) (fun i ↦ (N.choose i : ℝ))
  have hlhs : binomialFailureSum N lam p =
      ∑ i ∈ Finset.range lam, (p ^ i * (1 - p) ^ (N - i)) * (N.choose i : ℝ) := by
    rw [binomialFailureSum_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hN_split : N = (N - lam + 1) + (lam - 1) := by omega
  have hgeom_sum :
      (∑ i ∈ Finset.range lam, (p ^ i * (1 - p) ^ (N - i)) ^ 2) =
        ((1 - p) ^ (N - lam + 1)) ^ 2 *
          (((1 - p) ^ (2 * lam) - p ^ (2 * lam)) / (1 - 2 * p)) := by
    rw [← sum_sq_eq_sljFactor_radicand ht hv lam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change (p ^ i * (1 - p) ^ (N - i)) ^ 2 =
      ((1 - p) ^ (N - lam + 1)) ^ 2 * ((p ^ 2) ^ i * ((1 - p) ^ 2) ^ (lam - 1 - i))
    have hi_le : i ≤ lam - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    have hexp_split : N - i = (N - lam + 1) + (lam - 1 - i) := by omega
    rw [hexp_split, pow_add, mul_pow, mul_pow,
      pow_right_comm p i 2, pow_right_comm (1 - p) (lam - 1 - i) 2]
    ring
  have h1p_nonneg : 0 ≤ (1 - p) ^ (N - lam + 1) :=
    pow_nonneg (one_sub_interactionProb_pos ht hv).le _
  rw [hlhs]
  refine hcs.trans_eq ?_
  rw [hgeom_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1p_nonneg, ← sljFactor_def]

/-- Subadditivity of the Euclidean norm for nonnegative summands. -/
private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith

/-- Upper bound $\sqrt{\sum_{i=0}^{\lambda - 1} \binom{N}{i}^2} \le
\sum_{i=0}^{\lambda - 1} \binom{N}{i}$ on squared binomial coefficients. -/
theorem sqrt_sum_choose_sq_le_sum_choose (N lam : ℕ) :
    Real.sqrt (∑ i ∈ Finset.range lam, ((N.choose i : ℝ)) ^ 2) ≤
      ∑ i ∈ Finset.range lam, (N.choose i : ℝ) := by
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt
    (sum_sq_le_sq_sum_of_nonneg (Finset.range lam) _ fun _ _ ↦ Nat.cast_nonneg _)

/-- Standard inclusive binomial partial-sum bound: for $1 \le m \le N$,
$\sum_{i=0}^m \binom{N}{i} \le (e N / m)^m$. -/
private lemma sum_choose_range_succ_le {N m : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) :
    (∑ i ∈ Finset.range (m + 1), (N.choose i : ℝ)) ≤
      (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hm.trans hN)
  set x : ℝ := (m : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hm_pos hN_pos
  have hx_le_one : x ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hN)
  have hsum_mul :
      (∑ i ∈ Finset.range (m + 1), (N.choose i : ℝ)) * x ^ m ≤
        ∑ i ∈ Finset.range (m + 1), x ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [one_pow, mul_one, mul_comm (x ^ i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx_pos.le hx_le_one hi_le)
      (Nat.cast_nonneg _)
  have hsub_full :
      (∑ i ∈ Finset.range (m + 1), x ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ)) ≤
        ∑ i ∈ Finset.range (N + 1), x ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hN 1)) fun _ _ _ ↦ by positivity
  have hexp_bound : (x + 1) ^ N ≤ (Real.exp 1) ^ m := by
    calc (x + 1) ^ N ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
      _ = Real.exp ((N : ℝ) * x) := (Real.exp_nat_mul x N).symm
      _ = Real.exp ((m : ℝ) * 1) := by
          congr 1
          dsimp [x]
          field_simp [hN_pos.ne']
      _ = (Real.exp 1) ^ m := Real.exp_nat_mul 1 m
  have hprod_le : (∑ i ∈ Finset.range (m + 1), (N.choose i : ℝ)) * x ^ m ≤ (Real.exp 1) ^ m :=
    (hsum_mul.trans hsub_full).trans ((add_pow x 1 N).symm.trans_le hexp_bound)
  rw [← le_div_iff₀ (pow_pos hx_pos m)] at hprod_le
  refine hprod_le.trans_eq ?_
  rw [← div_pow]
  congr 1
  dsimp [x]
  field_simp [hm_pos.ne', hN_pos.ne']

/-- Sharpened strict-prefix binomial partial-sum bound: for $1 \le \lambda \le N$,
$\sum_{i=0}^{\lambda - 1} \binom{N}{i} \le
\frac{\lambda}{N} \bigl(\frac{e N}{\lambda}\bigr)^\lambda$. -/
theorem sum_choose_le_div_mul_pow_div {N lam : ℕ} (hlam : 1 ≤ lam) (hN : lam ≤ N) :
    (∑ i ∈ Finset.range lam, (N.choose i : ℝ)) ≤
      ((lam : ℝ) / (N : ℝ)) * (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hlam.trans hN)
  rcases eq_or_lt_of_le hlam with rfl | hlam_gt
  · rw [Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_one]
    have hrhs : (1 / (N : ℝ)) * (Real.exp 1 * (N : ℝ) / 1) = Real.exp 1 := by
      field_simp [hN_pos.ne']
    rw [hrhs]
    exact Real.one_le_exp zero_le_one
  · obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep1 := sum_choose_range_succ_le hm (by omega : m ≤ N)
    have hratio : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 := by
        push_cast
        field_simp [hm_pos.ne']
        ring
      calc (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m = (1 / (m : ℝ) + 1) ^ m := by rw [h1]
        _ ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']
    have hlhs : (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m =
        (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m *
          (Real.exp 1 * (N : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by
      rw [← mul_pow]
      congr 1
      field_simp [hm_pos.ne', hm1_pos.ne']
    have hrhs : (((m + 1 : ℕ) : ℝ) / (N : ℝ)) *
          (Real.exp 1 * (N : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) =
        Real.exp 1 * (Real.exp 1 * (N : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by
      rw [pow_succ']
      field_simp [hN_pos.ne', hm1_pos.ne']
    refine hstep1.trans ?_
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)

/-- Binomial partial-sum upper bound
$\sum_{i=0}^{\lambda - 1} \binom{N}{i} \le (e N / \lambda)^\lambda$ for $1 \le \lambda \le N$. -/
theorem sum_choose_le_pow_div {N lam : ℕ} (hlam : 1 ≤ lam) (hN : lam ≤ N) :
    (∑ i ∈ Finset.range lam, (N.choose i : ℝ)) ≤
      (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hlam.trans hN)
  have hdiv_le_one : (lam : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hN)
  exact (sum_choose_le_div_mul_pow_div hlam hN).trans
    ((mul_le_mul_of_nonneg_right hdiv_le_one (pow_nonneg (by positivity) lam)).trans_eq (one_mul _))

end Papers.arxiv_2211_01209
