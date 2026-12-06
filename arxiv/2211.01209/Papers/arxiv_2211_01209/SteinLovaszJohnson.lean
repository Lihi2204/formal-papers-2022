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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2211_01209.Basic
public import Papers.arxiv_2211_01209.LambertWBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Stein--Lovász--Johnson Upper Bounds, Asymptotic Optimality, and Density Derandomization

This module formalizes under standard Lean axioms the Stein--Lovász--Johnson probabilistic upper
bounds on higher-index covering array numbers $\mathsf{CAN}_\lambda(t, k, v)$, their elementary
logarithmic relaxation via the Alzahrani--Salem inequality on $W_{-1}$, the matching lower bounds
and uniform two-parameter asymptotic characterization $\mathsf{CAN}_\lambda(t, k, v) =
\Theta_{v, t}(\log k + \lambda)$, explicit all-parameter constant bounds, and the conditional
expectation invariant underlying the deterministic density-based greedy construction in Mason R.
Calbert and Ryan E. Dougherty, *Upper Bounds for Covering Arrays of Higher Index*
(`arXiv:2211.01209v1`).

## Main declarations

- **Named bound functions**: `sljLambertBound`, `sljLambertBound_def`, `sljLogBound`,
  `sljLogBound_def`.
- **Probabilistic Stein--Lovász--Johnson bounds**: `binomialFailureSum_le_sljFactor_mul_pow_div`,
  `coveringArrayNumber_le_slj_lambertWNeg`, `coveringArrayNumber_le_sljLambertBound`,
  `sljLambertBound_lt_sljLogBound`, `sljLambertBound_le_sljLogBound`,
  `coveringArrayNumber_le_slj_log`, `coveringArrayNumber_le_sljLogBound`.
- **Constant analysis and $\Theta_{v, t}(\log k + \lambda)$ asymptotics**:
  `one_div_log_inv_one_sub_interactionProb_le_pow`, `log_cols_add_index_lower_bound`,
  `div_two_mul_log_mul_add_le_coveringArrayNumber`,
  `coveringArrayNumber_le_nine_mul_pow_log_choose_add`,
  `coveringArrayNumber_le_const_mul_pow_log_choose_add`,
  `coveringArrayNumber_theta_log_add_index`, `isTheta_coveringArrayNumber_atTop`.
- **Conditional-expectation density derandomization**: `compatibleArrays`,
  `condExpectedUncovered`, `condExpectedUncovered_empty`, `condExpectedUncovered_univ`,
  `condExpectedUncovered_eq_sum_div`, `exists_symbol_condExpectedUncovered_le`,
  `exists_greedy_isCoveringArray_of_condExpectedUncovered_lt_one`,
  `exists_greedy_isCoveringArray_slj`.

## Source correspondence

Source file: `ex_article.tex` (`arXiv:2211.01209v1`):
- Section 4, Theorem 4.1 (lines 241–290):
  `sljLambertBound`, `binomialFailureSum_le_sljFactor_mul_pow_div`,
  `coveringArrayNumber_le_slj_lambertWNeg`, `coveringArrayNumber_le_sljLambertBound`.
- Section 4, Corollary 4.2 (lines 313–328):
  `sljLogBound`, `sljLambertBound_lt_sljLogBound`, `sljLambertBound_le_sljLogBound`,
  `coveringArrayNumber_le_slj_log`, `coveringArrayNumber_le_sljLogBound`.
- Section 4, Corollary 4.3 (lines 360–380):
  `one_div_log_inv_one_sub_interactionProb_le_pow`, `log_cols_add_index_lower_bound`,
  `div_two_mul_log_mul_add_le_coveringArrayNumber`,
  `coveringArrayNumber_le_nine_mul_pow_log_choose_add`,
  `coveringArrayNumber_le_const_mul_pow_log_choose_add`,
  `coveringArrayNumber_theta_log_add_index`, `isTheta_coveringArrayNumber_atTop`.
- Section 4, Algorithmic density construction (lines 383–392):
  `compatibleArrays`, `condExpectedUncovered`, `condExpectedUncovered_empty`,
  `condExpectedUncovered_univ`, `condExpectedUncovered_eq_sum_div`,
  `exists_symbol_condExpectedUncovered_le`,
  `exists_greedy_isCoveringArray_of_condExpectedUncovered_lt_one`,
  `exists_greedy_isCoveringArray_slj`.

## Formalization Notes

- **Standing alphabet hypothesis $2 \le v$ in Theorem 4.1 and Corollary 4.2 (`ex_article.tex`,
  lines 242, 314)**: Lemma 3.1 (line 163) and Corollary 4.3 (line 366) explicitly assume
  $2 \le v$, whereas Theorem 4.1 omits repeating $2 \le v$ and Corollary 4.2 inherits its
  hypotheses from Theorem 4.1. At $v = 1$, $p = 1$, making $\log(1 - p) = \log 0$ undefined in
  $\mathbb{R}$ and collapsing the totalized Lean bounds `sljLambertBound` and `sljLogBound` to
  $1 < \lambda \le \mathsf{CAN}_\lambda(t, k, 1)$ for all $\lambda \ge 2$ and $t \le k$
  (`slj_bound_eq_one_at_alphabet_one`, `slj_bounds_lt_coveringArrayNumber_at_alphabet_one`).
  Accordingly, all SLJ bounds in this module retain the explicit hypothesis `(hv : 2 ≤ v)`.
-/

public section

namespace Papers.arxiv_2211_01209

/-! ### 1. Named Stein--Lovász--Johnson Bound Functions -/

section BoundDefinitions

/-- Stein--Lovász--Johnson upper bound on $\mathsf{CAN}_\lambda(t, k, v)$ expressed via the lower
real branch $W_{-1}$ of the Lambert $W$ function:
$1 + \frac{\lambda}{\log(1 - p)} W_{-1}(\mathrm{sljLambertArg}\;t\;k\;v\;\lambda)$ with
$p = 1 / v^t$. -/
noncomputable def sljLambertBound (t k v lam : ℕ) : ℝ :=
  1 + ((lam : ℝ) / Real.log (1 - interactionProb t v)) *
    Real.lambertWNeg (sljLambertArg t k v lam)

/-- Definitional unfolding of `sljLambertBound`. -/
theorem sljLambertBound_def (t k v lam : ℕ) :
    sljLambertBound t k v lam =
      1 + ((lam : ℝ) / Real.log (1 - interactionProb t v)) *
        Real.lambertWNeg (sljLambertArg t k v lam) := by rfl

/-- Elementary logarithmic Stein--Lovász--Johnson upper bound on $\mathsf{CAN}_\lambda(t, k, v)$
obtained by bounding $W_{-1}$ from below via the Alzahrani--Salem inequality:
$1 + \frac{\lambda e}{(e - 1) \log(1 / (1 - p))} \left(1 + \log\!\left(1 +
\frac{(\binom{k}{t} v^t a (1 - p))^{1/\lambda}}{\log(1 / (1 - p))}\right)\right)$. -/
noncomputable def sljLogBound (t k v lam : ℕ) : ℝ :=
  1 + ((lam : ℝ) * Real.exp 1 /
      ((Real.exp 1 - 1) * Real.log (1 / (1 - interactionProb t v)))) *
    (1 + Real.log (1 + (((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
      (1 - interactionProb t v)) ^ (1 / (lam : ℝ))) /
        Real.log (1 / (1 - interactionProb t v))))

/-- Definitional unfolding of `sljLogBound`. -/
theorem sljLogBound_def (t k v lam : ℕ) :
    sljLogBound t k v lam =
      1 + ((lam : ℝ) * Real.exp 1 /
          ((Real.exp 1 - 1) * Real.log (1 / (1 - interactionProb t v)))) *
        (1 + Real.log (1 + (((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
          (1 - interactionProb t v)) ^ (1 / (lam : ℝ))) /
            Real.log (1 / (1 - interactionProb t v)))) := by rfl

end BoundDefinitions

/-! ### 2. Stein--Lovász--Johnson Lambert $W_{-1}$ Upper Bound -/

section LambertBound

/-- Combined Cauchy--Schwarz and $(e N / \lambda)^\lambda$ upper bound on the binomial failure tail
sum: for $2 \le t$, $2 \le v$, and $1 \le \lambda \le N$,
$\sum_{i=0}^{\lambda - 1} \binom{N}{i} p^i (1 - p)^{N - i} \le
(1 - p)^{N - \lambda + 1} a (e N / \lambda)^\lambda$. -/
theorem binomialFailureSum_le_sljFactor_mul_pow_div {N t v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) (hN : lam ≤ N) :
    binomialFailureSum N lam (interactionProb t v) ≤
      (1 - interactionProb t v) ^ (N - lam + 1) * sljFactor t v lam *
        (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam := by
  have h1p_nonneg : 0 ≤ (1 - interactionProb t v) ^ (N - lam + 1) * sljFactor t v lam :=
    mul_nonneg (pow_nonneg (one_sub_interactionProb_pos ht hv).le _) (sljFactor_pos ht hv hlam).le
  exact (binomialFailureSum_le_sljFactor_mul_sqrt ht hv hlam hN).trans
    (mul_le_mul_of_nonneg_left
      ((sqrt_sum_choose_sq_le_sum_choose N lam).trans (sum_choose_le_pow_div hlam hN)) h1p_nonneg)

private lemma binomialFailureSum_le_sljFactor_mul_pow_succ {N t v lam : ℕ} (ht : 2 ≤ t)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) (hN : lam ≤ N) :
    binomialFailureSum N lam (interactionProb t v) ≤
      sljFactor t v lam * (1 - interactionProb t v) ^ (N + 1) *
        (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam := by
  set p := interactionProb t v
  have hp_pos : 0 < p := interactionProb_pos (by omega)
  have hp_le : p ≤ 1 / 4 := interactionProb_le_one_fourth ht hv
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hlam.trans hN)
  let q : ℝ := (lam : ℝ) / (N : ℝ)
  have hq_pos : 0 < q := div_pos hlam_pos hN_pos
  have hq_le : q ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hN)
  let r : ℝ := q * (p / (1 - p))
  have hr_pos : 0 < r := mul_pos hq_pos (div_pos hp_pos h1p_pos)
  have hsum_mul : binomialFailureSum N lam p * q ^ lam ≤
      (1 - p) ^ N * ∑ i ∈ Finset.range lam, r ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ) := by
    rw [binomialFailureSum_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ lam := (Finset.mem_range.mp hi).le
    have h1p_split : (1 - p) ^ N = (1 - p) ^ i * (1 - p) ^ (N - i) := by
      rw [← pow_add, Nat.add_sub_of_le (hi_le.trans hN)]
    have hterm_eq : (1 - p) ^ N * (r ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ)) =
        ((N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i)) * q ^ i := by
      simp only [r, one_pow, mul_one, h1p_split, mul_pow, div_pow]
      field_simp [pow_ne_zero i h1p_pos.ne']
    rw [hterm_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_pos.le hq_le hi_le) (by positivity)
  have hsub_full : (∑ i ∈ Finset.range lam, r ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ)) ≤
      (r + 1) ^ N := by
    rw [add_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : lam ≤ N + 1)) fun _ _ _ ↦ by positivity
  have hexp_N : (r + 1) ^ N ≤ (Real.exp (p / (1 - p))) ^ lam := by
    calc (r + 1) ^ N ≤ (Real.exp r) ^ N :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) N
      _ = Real.exp ((N : ℝ) * r) := (Real.exp_nat_mul r N).symm
      _ = Real.exp ((lam : ℝ) * (p / (1 - p))) := by
          congr 1; simp only [r, q]; field_simp [hN_pos.ne']
      _ = (Real.exp (p / (1 - p))) ^ lam := Real.exp_nat_mul (p / (1 - p)) lam
  have hexp_base : Real.exp (p / (1 - p)) ≤ Real.exp 1 * (1 - p) := by
    have hexp_third_le : Real.exp (1 / 3) ≤ 3 / 2 := by
      have hprod := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / 3 : ℝ))
        (Real.exp_pos (1 / 3)).le
      rw [← Real.exp_add] at hprod; norm_num at hprod; linarith
    have he_gt : 2.71 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.exp_le_exp.mpr ((div_le_iff₀ h1p_pos).mpr (by linarith))).trans
      (hexp_third_le.trans (by nlinarith))
  have hprod_le : binomialFailureSum N lam p * q ^ lam ≤
      (1 - p) ^ N * (Real.exp 1 * (1 - p)) ^ lam :=
    (hsum_mul.trans (mul_le_mul_of_nonneg_left (hsub_full.trans hexp_N)
      (pow_nonneg h1p_pos.le N))).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp_base lam) (pow_nonneg h1p_pos.le N))
  rw [← le_div_iff₀ (pow_pos hq_pos lam)] at hprod_le
  have hrew : (1 - p) ^ N * (Real.exp 1 * (1 - p)) ^ lam / q ^ lam =
      (1 - p) ^ (lam - 1) * (1 - p) ^ (N + 1) * (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam := by
    have hpow_comb : (1 - p) ^ N * (1 - p) ^ lam = (1 - p) ^ (lam - 1) * (1 - p) ^ (N + 1) := by
      rw [← pow_add, ← pow_add, show N + lam = lam - 1 + (N + 1) by omega]
    rw [mul_pow, ← mul_assoc, mul_comm ((1 - p) ^ N) (Real.exp 1 ^ lam), mul_assoc, hpow_comb]
    simp only [q, div_pow, mul_pow]
    field_simp [pow_ne_zero lam hlam_pos.ne', pow_ne_zero lam hN_pos.ne']
  rw [hrew] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (one_sub_pow_pred_le_sljFactor ht hv hlam)
      (pow_nonneg h1p_pos.le _)) (pow_nonneg (by positivity) lam))

private lemma three_mul_lt_sljLambertRoot {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    3 * (lam : ℝ) <
      ((lam : ℝ) / Real.log (1 - interactionProb t v)) *
        Real.lambertWNeg (sljLambertArg t k v lam) := by
  set p := interactionProb t v
  obtain ⟨hx_gt, hx_lt⟩ := sljLambertArg_mem_Ioo ht htk hv hlam
  have hW_lt := Real.lambertWNeg_lt_neg_one hx_gt hx_lt
  have hlog_neg := log_one_sub_interactionProb_neg ht hv
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hmul : (lam : ℝ) / (-Real.log (1 - p)) <
      ((lam : ℝ) / Real.log (1 - p)) * Real.lambertWNeg (sljLambertArg t k v lam) := by
    have h := mul_lt_mul_of_neg_left hW_lt (div_neg_of_pos_of_neg hlam_pos hlog_neg)
    rwa [show ((lam : ℝ) / Real.log (1 - p)) * (-1) = (lam : ℝ) / (-Real.log (1 - p)) by ring] at h
  have h3_lt : 3 * (lam : ℝ) < (lam : ℝ) / (-Real.log (1 - p)) := by
    rw [lt_div_iff₀ (neg_pos.mpr hlog_neg)]
    nlinarith [neg_log_one_sub_interactionProb_lt_one_third ht hv]
  exact h3_lt.trans hmul

private lemma exists_nat_le_slj_mul_binomialFailureSum_lt_one {t k v lam : ℕ} (ht : 2 ≤ t)
    (htk : t ≤ k) (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    ∃ N : ℕ, (N : ℝ) ≤ 1 + ((lam : ℝ) / Real.log (1 - interactionProb t v)) *
        Real.lambertWNeg (sljLambertArg t k v lam) ∧
      (k.choose t : ℝ) * (v : ℝ) ^ t * binomialFailureSum N lam (interactionProb t v) < 1 := by
  set p := interactionProb t v
  set R : ℝ := ((lam : ℝ) / Real.log (1 - p)) * Real.lambertWNeg (sljLambertArg t k v lam)
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have h3_lt_R : 3 * (lam : ℝ) < R := three_mul_lt_sljLambertRoot ht htk hv hlam
  let N : ℕ := Nat.floor R + 1
  have hN_gt : R < (N : ℝ) := by
    change R < ((Nat.floor R + 1 : ℕ) : ℝ); rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one R
  have hN_le : (N : ℝ) ≤ 1 + R := by
    change ((Nat.floor R + 1 : ℕ) : ℝ) ≤ 1 + R; rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le ((by positivity : (0 : ℝ) < 3 * (lam : ℝ)).trans h3_lt_R).le]
  have hN : lam ≤ N := by exact_mod_cast (show (lam : ℝ) ≤ (N : ℝ) by linarith)
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hslj_pos := sljFactor_pos ht hv hlam
  have h1p_pos := one_sub_interactionProb_pos ht hv
  have h1p_lt : 1 - p < 1 := by linarith [interactionProb_pos (t := t) (by omega : 1 ≤ v)]
  let B₀ : ℝ := (k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p)
  have hB₀_pos : 0 < B₀ := by positivity
  let A : ℝ := B₀ * (Real.exp 1 / (lam : ℝ)) ^ lam
  have hA_pos : 0 < A := by positivity
  have hz_eq : (1 / (lam : ℝ)) * (1 / A) ^ (1 / (lam : ℝ)) * Real.log (1 - p) =
      sljLambertArg t k v lam := by
    have hinv_A : 1 / A = B₀⁻¹ * ((lam : ℝ) / Real.exp 1) ^ lam := by
      simp only [A, one_div, mul_inv, ← inv_pow, inv_div]
    have hrpow_lam : (((lam : ℝ) / Real.exp 1) ^ lam) ^ (1 / (lam : ℝ)) =
        (lam : ℝ) / Real.exp 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hlam_pos.ne', Real.rpow_one]
    have harg : sljLambertArg t k v lam = Real.log (1 - p) / (Real.exp 1 * B₀ ^ (1 / (lam : ℝ))) :=
      sljLambertArg_def t k v lam
    rw [hinv_A, Real.mul_rpow (inv_nonneg.mpr hB₀_pos.le) (by positivity),
      Real.inv_rpow hB₀_pos.le, hrpow_lam, harg]
    field_simp [hlam_pos.ne', (Real.exp_pos 1).ne', (Real.rpow_pos_of_pos hB₀_pos (1 / ↑lam)).ne']
  have hz_gt : -Real.exp (-1) <
      (1 / (lam : ℝ)) * (1 / A) ^ (1 / (lam : ℝ)) * Real.log (1 - p) :=
    hz_eq.symm ▸ neg_exp_neg_one_lt_sljLambertArg ht htk hv hlam
  have hn_gt : ((lam : ℝ) / Real.log (1 - p)) *
      Real.lambertWNeg ((1 / (lam : ℝ)) * (1 / A) ^ (1 / (lam : ℝ)) * Real.log (1 - p)) <
        (N : ℝ) := by rwa [hz_eq]
  have hrpow_lt := mul_rpow_lt_of_lambertWNeg_lt hA_pos h1p_pos h1p_lt hlam_pos zero_lt_one
    hz_gt hn_gt
  rw [Real.rpow_natCast, Real.rpow_natCast] at hrpow_lt
  have hprod_eq : (k.choose t : ℝ) * (v : ℝ) ^ t *
        (sljFactor t v lam * (1 - p) ^ (N + 1) * (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam) =
      A * (1 - p) ^ N * (N : ℝ) ^ lam := by
    simp only [A, B₀, pow_succ]
    rw [show Real.exp 1 * (N : ℝ) / (lam : ℝ) = (Real.exp 1 / (lam : ℝ)) * (N : ℝ) by ring, mul_pow]
    ring
  exact ⟨N, hN_le, (mul_le_mul_of_nonneg_left
    (binomialFailureSum_le_sljFactor_mul_pow_succ ht hv hlam hN)
    (by positivity)).trans_lt (hprod_eq.trans_lt hrpow_lt)⟩

/-- **Stein--Lovász--Johnson Lambert $W_{-1}$ upper bound**: for positive integers $t, k, v,
\lambda$ with $2 \le t \le k$, $2 \le v$, and $1 \le \lambda$,
$\mathsf{CAN}_\lambda(t, k, v) \le 1 + \frac{\lambda}{\log(1 - p)}
W_{-1}\!\left(\frac{\log(1 - p)}{e (\binom{k}{t} v^t a (1 - p))^{1/\lambda}}\right)$. -/
theorem coveringArrayNumber_le_slj_lambertWNeg {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (coveringArrayNumber lam t k v : ℝ) ≤
      1 + ((lam : ℝ) / Real.log (1 - interactionProb t v)) *
        Real.lambertWNeg (sljLambertArg t k v lam) := by
  obtain ⟨N, hN_le, hlt⟩ := exists_nat_le_slj_mul_binomialFailureSum_lt_one ht htk hv hlam
  rw [binomialFailureSum_def, interactionProb_def] at hlt
  have hcan_le : coveringArrayNumber lam t k v ≤ N :=
    coveringArrayNumber_le_of_binomialSum_lt_one htk (by omega) hlt
  exact (by exact_mod_cast hcan_le : (coveringArrayNumber lam t k v : ℝ) ≤ (N : ℝ)).trans hN_le

/-- Named-bound form of the Stein--Lovász--Johnson Lambert $W_{-1}$ upper bound:
$\mathsf{CAN}_\lambda(t, k, v) \le \mathrm{sljLambertBound}\;t\;k\;v\;\lambda$. -/
theorem coveringArrayNumber_le_sljLambertBound {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (coveringArrayNumber lam t k v : ℝ) ≤ sljLambertBound t k v lam := by
  rw [sljLambertBound_def]
  exact coveringArrayNumber_le_slj_lambertWNeg ht htk hv hlam

end LambertBound

/-! ### 3. Elementary Logarithmic Stein--Lovász--Johnson Upper Bound -/

section LogarithmicBound

private lemma log_one_div_one_sub_interactionProb_eq {t v : ℕ} :
    Real.log (1 / (1 - interactionProb t v)) = -Real.log (1 - interactionProb t v) := by
  rw [one_div, Real.log_inv]

/-- Strict relaxation from `sljLambertBound` to `sljLogBound` via the Alzahrani--Salem lower bound
on $W_{-1}$ for $2 \le t \le k$, $2 \le v$, and $1 \le \lambda$. -/
theorem sljLambertBound_lt_sljLogBound {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    sljLambertBound t k v lam < sljLogBound t k v lam := by
  rw [sljLambertBound_def, sljLogBound_def, log_one_div_one_sub_interactionProb_eq]
  set p := interactionProb t v
  set L : ℝ := -Real.log (1 - p)
  set B : ℝ := ((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p)) ^ (1 / (lam : ℝ))
  have hL_pos : 0 < L := neg_pos.mpr (log_one_sub_interactionProb_neg ht hv)
  have hBL : L < B := neg_log_lt_sljBase_rpow ht htk hv hlam
  have harg_eq : sljLambertArg t k v lam = -L / (Real.exp 1 * B) := by
    rw [sljLambertArg_def]; dsimp [L, B]; ring
  have hlhs_eq : ((lam : ℝ) / Real.log (1 - p)) * Real.lambertWNeg (sljLambertArg t k v lam) =
      (lam : ℝ) * (-(Real.lambertWNeg (-L / (Real.exp 1 * B))) / L) := by
    rw [harg_eq, show Real.log (1 - p) = -L by dsimp [L]; ring]; ring
  have hrhs_eq : ((lam : ℝ) * Real.exp 1 / ((Real.exp 1 - 1) * L)) * (1 + Real.log (1 + B / L)) =
      (lam : ℝ) * ((Real.exp 1 / ((Real.exp 1 - 1) * L)) * (1 + Real.log (1 + B / L))) := by ring
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  rw [hlhs_eq, hrhs_eq]
  linarith [mul_lt_mul_of_pos_left (lambertWNeg_div_neg_log_lt_alzahrani hL_pos hBL) hlam_pos]

/-- Non-strict comparison `sljLambertBound t k v lam ≤ sljLogBound t k v lam` for
$2 \le t \le k$, $2 \le v$, and $1 \le \lambda$. -/
theorem sljLambertBound_le_sljLogBound {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    sljLambertBound t k v lam ≤ sljLogBound t k v lam :=
  (sljLambertBound_lt_sljLogBound ht htk hv hlam).le

/-- Named-bound form of the elementary logarithmic Stein--Lovász--Johnson upper bound:
$\mathsf{CAN}_\lambda(t, k, v) \le \mathrm{sljLogBound}\;t\;k\;v\;\lambda$. -/
theorem coveringArrayNumber_le_sljLogBound {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (coveringArrayNumber lam t k v : ℝ) ≤ sljLogBound t k v lam :=
  (coveringArrayNumber_le_sljLambertBound ht htk hv hlam).trans
    (sljLambertBound_le_sljLogBound ht htk hv hlam)

/-- **Elementary logarithmic Stein--Lovász--Johnson upper bound**: for $2 \le t \le k$, $2 \le v$,
and $1 \le \lambda$,
$\mathsf{CAN}_\lambda(t, k, v) \le 1 + \frac{\lambda e}{(e - 1) \log(1 / (1 - p))}
\left(1 + \log\!\left(1 + \frac{(\binom{k}{t} v^t a (1 - p))^{1/\lambda}}
{\log(1 / (1 - p))}\right)\right)$. -/
theorem coveringArrayNumber_le_slj_log {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    (coveringArrayNumber lam t k v : ℝ) ≤
      1 + ((lam : ℝ) * Real.exp 1 /
          ((Real.exp 1 - 1) * Real.log (1 / (1 - interactionProb t v)))) *
        (1 + Real.log (1 + (((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
          (1 - interactionProb t v)) ^ (1 / (lam : ℝ))) /
            Real.log (1 / (1 - interactionProb t v)))) := by
  rw [← sljLogBound_def]
  exact coveringArrayNumber_le_sljLogBound ht htk hv hlam

/-- At alphabet size $v = 1$, $p = 1$, so $\log(1 - p) = \log 0$ is undefined on $\mathbb{R}$ and
both totalized Stein--Lovász--Johnson bounds collapse identically to $1$. -/
theorem slj_bound_eq_one_at_alphabet_one (t k lam : ℕ) :
    1 - interactionProb t 1 = 0 ∧
      Real.log (1 - interactionProb t 1) = 0 ∧
      sljLambertBound t k 1 lam = 1 ∧
      sljLogBound t k 1 lam = 1 := by
  have hp : interactionProb t 1 = 1 := by simp [interactionProb_def]
  refine ⟨by linarith, by simp [hp], ?_, ?_⟩
  · simp [sljLambertBound_def, hp]
  · simp [sljLogBound_def, hp]

/-- For every $t \le k$ and $\lambda \ge 2$, the totalized Stein--Lovász--Johnson bounds at $v = 1$
evaluate to $1 < \lambda \le \mathsf{CAN}_\lambda(t, k, 1)$, demonstrating that `2 ≤ v` (from
Lemma 3.1) is mathematically required in Theorem 4.1 and Corollary 4.2. -/
theorem slj_bounds_lt_coveringArrayNumber_at_alphabet_one {t k lam : ℕ}
    (htk : t ≤ k) (hlam : 2 ≤ lam) :
    sljLambertBound t k 1 lam < (coveringArrayNumber lam t k 1 : ℝ) ∧
      sljLogBound t k 1 lam < (coveringArrayNumber lam t k 1 : ℝ) := by
  obtain ⟨_, _, h1, h2⟩ := slj_bound_eq_one_at_alphabet_one t k lam
  have hcan : (2 : ℝ) ≤ (coveringArrayNumber lam t k 1 : ℝ) := by
    have hmul := mul_pow_le_coveringArrayNumber lam htk (by norm_num : 1 ≤ 1)
    rw [one_pow, mul_one] at hmul
    exact_mod_cast hlam.trans hmul
  constructor <;> linarith

end LogarithmicBound

/-! ### 4. Explicit Constant Analysis and Asymptotic Optimality $\Theta_{v, t}(\log k + \lambda)$ -/

section AsymptoticsAndConstants

private lemma four_le_pow_alphabet {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) : (4 : ℝ) ≤ (v : ℝ) ^ t :=
  calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
    _ ≤ (v : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hv) t

/-- Sarkar--Colbourn strict logarithmic inequality: for $2 \le t$ and $2 \le v$,
$1 / \log(1 / (1 - p)) < v^t$ where $p = 1 / v^t$. -/
theorem one_div_log_inv_one_sub_interactionProb_lt_pow {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    1 / Real.log (1 / (1 - interactionProb t v)) < (v : ℝ) ^ t := by
  rw [log_one_div_one_sub_interactionProb_eq]
  refine (one_div_lt_one_div_of_lt (interactionProb_pos (t := t) (by omega : 1 ≤ v))
    (interactionProb_lt_neg_log_one_sub ht hv)).trans_eq ?_
  rw [interactionProb_def, one_div_one_div]

/-- Sarkar--Colbourn logarithmic inequality: for $2 \le t$ and $2 \le v$,
$1 / \log(1 / (1 - p)) \le v^t$ where $p = 1 / v^t$. -/
theorem one_div_log_inv_one_sub_interactionProb_le_pow {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    1 / Real.log (1 / (1 - interactionProb t v)) ≤ (v : ℝ) ^ t :=
  (one_div_log_inv_one_sub_interactionProb_lt_pow ht hv).le

/-- Explicit two-variable lower bounds on $\mathsf{CAN}_\lambda(t, k, v)$ combining column
uniqueness at index $1$ with $(\lambda - 1)$-row deletion:
$\mathsf{CAN}_1(t, k, v) + \lambda - 1 \le \mathsf{CAN}_\lambda(t, k, v)$ and
$\frac{\log k}{\log v} + (\lambda - 1) \le \mathsf{CAN}_\lambda(t, k, v)$. -/
theorem log_cols_add_index_lower_bound {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    (coveringArrayNumber 1 t k v : ℝ) + (lam : ℝ) - 1 ≤ (coveringArrayNumber lam t k v : ℝ) ∧
      Real.log (k : ℝ) / Real.log (v : ℝ) + ((lam : ℝ) - 1) ≤
        (coveringArrayNumber lam t k v : ℝ) := by
  have hnat := coveringArrayNumber_one_add_pred_le (v := v) hlam htk (by omega)
  have hge1 : 1 ≤ coveringArrayNumber 1 t k v + lam := by omega
  have hreal1 : (coveringArrayNumber 1 t k v : ℝ) + (lam : ℝ) - 1 ≤
      (coveringArrayNumber lam t k v : ℝ) := by
    have hcast : ((coveringArrayNumber 1 t k v + lam - 1 : ℕ) : ℝ) ≤
        (coveringArrayNumber lam t k v : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one] at hcast
  have hlog1 := log_cols_div_log_alphabet_le_coveringArrayNumber le_rfl ht htk hv
  exact ⟨hreal1, by linarith⟩

/-- Clean uniform positive-constant lower bound
$\frac{1}{2 \log v} (\log k + \lambda) \le \mathsf{CAN}_\lambda(t, k, v)$ valid for all
$2 \le t \le k$, $2 \le v$, and $1 \le \lambda$. -/
theorem div_two_mul_log_mul_add_le_coveringArrayNumber {t k v lam : ℕ} (ht : 2 ≤ t)
    (htk : t ≤ k) (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (1 / (2 * Real.log (v : ℝ))) * (Real.log (k : ℝ) + (lam : ℝ)) ≤
      (coveringArrayNumber lam t k v : ℝ) := by
  have hv_gt1 : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
  have hv_ge2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hlogv_pos : 0 < Real.log (v : ℝ) := Real.log_pos hv_gt1
  have hlogv_gt_half : 1 / 2 < Real.log (v : ℝ) := by
    have hexp_half_lt : Real.exp (1 / 2) < 2 := by
      by_contra hle; push Not at hle
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hle 2
      have hexp_sq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      rw [hexp_sq] at hsq; linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp (1 / 2)]
    exact (Real.log_lt_log (Real.exp_pos _) hexp_half_lt).trans_le
      (Real.log_le_log (by norm_num) hv_ge2)
  have hvt_ge4 := four_le_pow_alphabet ht hv
  have hlam_div_le : (lam : ℝ) / Real.log (v : ℝ) ≤ (coveringArrayNumber lam t k v : ℝ) := by
    have hdiv_vt : (lam : ℝ) / Real.log (v : ℝ) ≤ (lam : ℝ) * (v : ℝ) ^ t := by
      rw [div_le_iff₀ hlogv_pos]
      have hprod_ge1 : 1 ≤ Real.log (v : ℝ) * (v : ℝ) ^ t := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) lam]
    exact hdiv_vt.trans (by exact_mod_cast mul_pow_le_coveringArrayNumber lam htk (by omega))
  have hlogk_le := log_cols_div_log_alphabet_le_coveringArrayNumber hlam ht htk hv
  have havg_eq : (1 / (2 * Real.log (v : ℝ))) * (Real.log (k : ℝ) + (lam : ℝ)) =
      (Real.log (k : ℝ) / Real.log (v : ℝ) + (lam : ℝ) / Real.log (v : ℝ)) / 2 := by
    field_simp [hlogv_pos.ne']
  rw [havg_eq]; linarith

private lemma choose_le_pow (k t : ℕ) : k.choose t ≤ k ^ t := by
  induction k generalizing t with
  | zero => cases t <;> simp
  | succ m ih =>
    cases t with
    | zero => simp
    | succ t =>
      cases m with
      | zero =>
        cases t with
        | zero => simp
        | succ n => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      | succ n =>
        rw [Nat.choose_succ_succ]
        calc (n + 1).choose t + (n + 1).choose (t + 1)
            ≤ (n + 1) ^ t + (n + 1) ^ (t + 1) := Nat.add_le_add (ih t) (ih (t + 1))
          _ = (n + 1) ^ t * (n + 2) := by rw [pow_succ]; ring
          _ ≤ (n + 2) ^ t * (n + 2) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) t)
          _ = (n + 2) ^ (t + 1) := (pow_succ (n + 2) t).symm

/-- Explicit constant upper bound on `sljLogBound`: for all $2 \le t \le k$, $2 \le v$, and
$1 \le \lambda$,
$\mathrm{sljLogBound}\;t\;k\;v\;\lambda \le 9 \bigl(v^t \log \binom{k}{t} +
\lambda v^t \log(v^t)\bigr)$. -/
theorem sljLogBound_le_nine_mul_pow_log_choose_add {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    sljLogBound t k v lam ≤
      9 * ((v : ℝ) ^ t * Real.log (k.choose t : ℝ) +
        (lam : ℝ) * (v : ℝ) ^ t * Real.log ((v : ℝ) ^ t)) := by
  rw [sljLogBound_def]
  set p := interactionProb t v
  set L : ℝ := Real.log (1 / (1 - p))
  have hL_eq : L = -Real.log (1 - p) := log_one_div_one_sub_interactionProb_eq
  have hL_pos : 0 < L := hL_eq ▸ neg_pos.mpr (log_one_sub_interactionProb_neg ht hv)
  have hvt_ge4 := four_le_pow_alphabet ht hv
  have hlog_vt_gt1 : 1 < Real.log ((v : ℝ) ^ t) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have he_gt : 2.71 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_ratio : Real.exp 1 / (Real.exp 1 - 1) ≤ 8 / 5 := by
    rw [div_le_iff₀ (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hinv_L_le : 1 / L ≤ (v : ℝ) ^ t := one_div_log_inv_one_sub_interactionProb_le_pow ht hv
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hlam_ge1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hpref_le : (lam : ℝ) * Real.exp 1 / ((Real.exp 1 - 1) * L) ≤
      (8 / 5) * (lam : ℝ) * (v : ℝ) ^ t := by
    have he_sub_ne : Real.exp 1 - 1 ≠ 0 := by linarith
    have hrew : (lam : ℝ) * Real.exp 1 / ((Real.exp 1 - 1) * L) =
        ((lam : ℝ) * (Real.exp 1 / (Real.exp 1 - 1))) * (1 / L) := by
      field_simp [he_sub_ne, hL_pos.ne']
    rw [hrew]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left he_ratio hlam_pos.le) hinv_L_le
      (by positivity) (by positivity)]
  set B : ℝ := ((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p)) ^ (1 / (lam : ℝ))
  have hchoose_ge1 : (1 : ℝ) ≤ (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  have hlog_choose_nonneg : 0 ≤ Real.log (k.choose t : ℝ) := Real.log_nonneg hchoose_ge1
  have hslj_mul_le : sljFactor t v lam * (1 - p) ≤ (v : ℝ) ^ t := by
    have hp_le : p ≤ 1 / 4 := interactionProb_le_one_fourth ht hv
    have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
    have h1p_le1 : 1 - p ≤ 1 := by linarith [interactionProb_pos (t := t) (by omega : 1 ≤ v)]
    have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 2 * p) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hpow_le1 : (1 - p) ^ lam * (1 - p) ≤ 1 :=
      (pow_succ (1 - p) lam).symm.trans_le (pow_le_one₀ h1p_pos.le h1p_le1)
    calc sljFactor t v lam * (1 - p)
        ≤ ((1 - p) ^ lam / Real.sqrt (1 - 2 * p)) * (1 - p) :=
          mul_le_mul_of_nonneg_right (sljFactor_le_one_sub_pow_div_sqrt ht hv hlam) h1p_pos.le
      _ = ((1 - p) ^ lam * (1 - p)) / Real.sqrt (1 - 2 * p) := by ring
      _ ≤ 1 / (1 / 2) := div_le_div₀ zero_le_one hpow_le1 (by norm_num) hsqrt_ge
      _ ≤ (v : ℝ) ^ t := by linarith
  have hbase_pos : 0 < (k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p) := by
    have hslj_pos := sljFactor_pos ht hv hlam
    have h1p_pos := one_sub_interactionProb_pos ht hv
    positivity
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hbase_pos _
  have hlog_B_le : Real.log B ≤
      (1 / (lam : ℝ)) * Real.log (k.choose t : ℝ) + 2 * Real.log ((v : ℝ) ^ t) := by
    rw [Real.log_rpow hbase_pos]
    have hbase_le : (k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p) ≤
        (k.choose t : ℝ) * ((v : ℝ) ^ t) ^ 2 := by
      calc (k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p)
          = (k.choose t : ℝ) * (v : ℝ) ^ t * (sljFactor t v lam * (1 - p)) := by ring
        _ ≤ (k.choose t : ℝ) * (v : ℝ) ^ t * (v : ℝ) ^ t :=
            mul_le_mul_of_nonneg_left hslj_mul_le (by positivity)
        _ = (k.choose t : ℝ) * ((v : ℝ) ^ t) ^ 2 := by ring
    have hlog_le := Real.log_le_log hbase_pos hbase_le
    have hlog_rhs : Real.log ((k.choose t : ℝ) * ((v : ℝ) ^ t) ^ 2) =
        Real.log (k.choose t : ℝ) + 2 * Real.log ((v : ℝ) ^ t) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
    rw [hlog_rhs] at hlog_le
    have hmul_le := mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hlam_pos.le)
    have h1_div_le1 : 1 / (lam : ℝ) ≤ 1 := (div_le_one hlam_pos).mpr hlam_ge1
    nlinarith
  have hBL : L < B := hL_eq ▸ neg_log_lt_sljBase_rpow ht htk hv hlam
  have h1_add_BL : 1 + B / L < 2 * B * (1 / L) := by
    linarith [(one_lt_div hL_pos).mpr hBL, show 2 * (B / L) = 2 * B * (1 / L) by ring]
  have hlog_term_le : 1 + Real.log (1 + B / L) ≤
      (1 / (lam : ℝ)) * Real.log (k.choose t : ℝ) + 5 * Real.log ((v : ℝ) ^ t) := by
    have hlog_prod := Real.log_le_log (by positivity) h1_add_BL.le
    rw [Real.log_mul (by positivity) (one_div_pos.mpr hL_pos).ne',
      Real.log_mul (by norm_num) hB_pos.ne'] at hlog_prod
    linarith [Real.log_le_log (one_div_pos.mpr hL_pos) hinv_L_le]
  have hprod_bound :
      ((lam : ℝ) * Real.exp 1 / ((Real.exp 1 - 1) * L)) * (1 + Real.log (1 + B / L)) ≤
        (8 / 5) * (v : ℝ) ^ t * Real.log (k.choose t : ℝ) +
          8 * (lam : ℝ) * (v : ℝ) ^ t * Real.log ((v : ℝ) ^ t) := by
    have hmul := mul_le_mul hpref_le hlog_term_le
      (add_nonneg zero_le_one (Real.log_nonneg (by linarith [div_pos hB_pos hL_pos])))
      (by positivity)
    have hexpand : ((8 / 5) * (lam : ℝ) * (v : ℝ) ^ t) *
          ((1 / (lam : ℝ)) * Real.log (k.choose t : ℝ) + 5 * Real.log ((v : ℝ) ^ t)) =
        (8 / 5) * (v : ℝ) ^ t * Real.log (k.choose t : ℝ) +
          8 * (lam : ℝ) * (v : ℝ) ^ t * Real.log ((v : ℝ) ^ t) := by field_simp [hlam_pos.ne']
    exact hmul.trans_eq hexpand
  have hlam_vt : 4 ≤ (lam : ℝ) * (v : ℝ) ^ t := by nlinarith
  have hone_le : 1 ≤ ((lam : ℝ) * (v : ℝ) ^ t) * Real.log ((v : ℝ) ^ t) := by nlinarith
  linarith [show 0 ≤ (v : ℝ) ^ t * Real.log (k.choose t : ℝ) by positivity]

/-- Explicit constant all-parameter upper bound on $\mathsf{CAN}_\lambda(t, k, v)$: for all
$2 \le t \le k$, $2 \le v$, and $1 \le \lambda$,
$\mathsf{CAN}_\lambda(t, k, v) \le 9 \bigl(v^t \log \binom{k}{t} + \lambda v^t \log(v^t)\bigr)$. -/
theorem coveringArrayNumber_le_nine_mul_pow_log_choose_add {t k v lam : ℕ} (ht : 2 ≤ t)
    (htk : t ≤ k) (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (coveringArrayNumber lam t k v : ℝ) ≤
      9 * ((v : ℝ) ^ t * Real.log (k.choose t : ℝ) +
        (lam : ℝ) * (v : ℝ) ^ t * Real.log ((v : ℝ) ^ t)) :=
  (coveringArrayNumber_le_sljLogBound ht htk hv hlam).trans
    (sljLogBound_le_nine_mul_pow_log_choose_add ht htk hv hlam)

/-- All-parameter $O\bigl(v^t \log \binom{k}{t} + \lambda v^t \log(v^t)\bigr)$ upper bound on
$\mathsf{CAN}_\lambda(t, k, v)$ with an absolute positive constant independent of
$t, k, v, \lambda$. -/
theorem coveringArrayNumber_le_const_mul_pow_log_choose_add :
    ∃ C > 0, ∀ ⦃t k v lam : ℕ⦄, 2 ≤ t → t ≤ k → 2 ≤ v → 1 ≤ lam →
      (coveringArrayNumber lam t k v : ℝ) ≤
        C * ((v : ℝ) ^ t * Real.log (k.choose t : ℝ) +
          (lam : ℝ) * (v : ℝ) ^ t * Real.log ((v : ℝ) ^ t)) :=
  ⟨9, by norm_num, fun _ _ _ _ ht htk hv hlam ↦
    coveringArrayNumber_le_nine_mul_pow_log_choose_add ht htk hv hlam⟩

/-- **Uniform two-parameter $\Theta_{v, t}(\log k + \lambda)$ characterization**: for any fixed
$t \ge 2$ and $v \ge 2$, there exist constants $c_1, c_2 > 0$ depending only on $t$ and $v$ such
that $c_1 (\log k + \lambda) \le \mathsf{CAN}_\lambda(t, k, v) \le c_2 (\log k + \lambda)$ for all
$k \ge t$ and $\lambda \ge 1$. -/
theorem coveringArrayNumber_theta_log_add_index {t v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ⦃k lam : ℕ⦄, t ≤ k → 1 ≤ lam →
      c₁ * (Real.log (k : ℝ) + (lam : ℝ)) ≤ (coveringArrayNumber lam t k v : ℝ) ∧
        (coveringArrayNumber lam t k v : ℝ) ≤ c₂ * (Real.log (k : ℝ) + (lam : ℝ)) := by
  have hv_gt1 : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
  have hlogv_pos : 0 < Real.log (v : ℝ) := Real.log_pos hv_gt1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hvt_pos : (0 : ℝ) < (v : ℝ) ^ t := pow_pos (zero_lt_one.trans hv_gt1) t
  have hlog_vt_pos : 0 < Real.log ((v : ℝ) ^ t) := Real.log_pos (one_lt_pow₀ hv_gt1 (by omega))
  let c₁ : ℝ := 1 / (2 * Real.log (v : ℝ))
  let c₂ : ℝ := 9 * (v : ℝ) ^ t * ((t : ℝ) + Real.log ((v : ℝ) ^ t))
  refine ⟨c₁, by positivity, c₂, by positivity, fun k lam htk hlam ↦
    ⟨div_two_mul_log_mul_add_le_coveringArrayNumber ht htk hv hlam, ?_⟩⟩
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hlam_nonneg : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  have hchoose_le : (k.choose t : ℝ) ≤ (k : ℝ) ^ t := by exact_mod_cast choose_le_pow k t
  have hlog_choose_le : Real.log (k.choose t : ℝ) ≤ (t : ℝ) * Real.log (k : ℝ) :=
    (Real.log_le_log hchoose_pos hchoose_le).trans_eq (Real.log_pow (k : ℝ) t)
  have hinner : Real.log (k.choose t : ℝ) + (lam : ℝ) * Real.log ((v : ℝ) ^ t) ≤
      ((t : ℝ) + Real.log ((v : ℝ) ^ t)) * (Real.log (k : ℝ) + (lam : ℝ)) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 9 * (v : ℝ) ^ t)
  exact (coveringArrayNumber_le_nine_mul_pow_log_choose_add ht htk hv hlam).trans
    ((by ring : 9 * ((v : ℝ) ^ t * Real.log (k.choose t : ℝ) +
        (lam : ℝ) * (v : ℝ) ^ t * Real.log ((v : ℝ) ^ t)) =
      9 * (v : ℝ) ^ t * (Real.log (k.choose t : ℝ) +
        (lam : ℝ) * Real.log ((v : ℝ) ^ t))).trans_le
      (hmul.trans_eq (by simp only [c₂]; ring)))

/-- Filter `Asymptotics.IsTheta` specialization of $\mathsf{CAN}_\lambda(t, k, v) =
\Theta_{v, t}(\log k + \lambda)$ as $k \to \infty$ for fixed $t \ge 2$, $v \ge 2$, and
$\lambda \ge 1$. -/
theorem isTheta_coveringArrayNumber_atTop {t v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    Asymptotics.IsTheta Filter.atTop (fun k : ℕ ↦ (coveringArrayNumber lam t k v : ℝ))
      (fun k : ℕ ↦ Real.log (k : ℝ) + (lam : ℝ)) := by
  obtain ⟨c₁, hc₁, c₂, _, hbounds⟩ := coveringArrayNumber_theta_log_add_index ht hv
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound c₂ (Filter.eventually_atTop.mpr ⟨t, fun k htk ↦ ?_⟩)
    have hg_nonneg : 0 ≤ Real.log (k : ℝ) + (lam : ℝ) :=
      add_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))) (Nat.cast_nonneg lam)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_nonneg]
    exact (hbounds htk hlam).2
  · refine Asymptotics.IsBigO.of_bound (1 / c₁) (Filter.eventually_atTop.mpr ⟨t, fun k htk ↦ ?_⟩)
    have hg_nonneg : 0 ≤ Real.log (k : ℝ) + (lam : ℝ) :=
      add_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))) (Nat.cast_nonneg lam)
    rw [Real.norm_of_nonneg hg_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_div,
      le_inv_mul_iff₀ hc₁]
    exact (hbounds htk hlam).1

end AsymptoticsAndConstants

/-! ### 5. Conditional-Expectation Density Method Derandomization -/

section DensityMethod

/-- Finite set of $N \times k$ arrays over `Fin v` agreeing with the partial assignment `f` on every
already-fixed cell `p ∈ F`. -/
def compatibleArrays {N k v : ℕ} (F : Finset (Fin N × Fin k))
    (f : Fin N → Fin k → Fin v) : Finset (Fin N → Fin k → Fin v) :=
  Finset.univ.filter fun A : Fin N → Fin k → Fin v ↦ ∀ p ∈ F, A p.1 p.2 = f p.1 p.2

/-- Definitional unfolding of `compatibleArrays`. -/
theorem compatibleArrays_def {N k v : ℕ} (F : Finset (Fin N × Fin k))
    (f : Fin N → Fin k → Fin v) :
    compatibleArrays F f =
      Finset.univ.filter fun A : Fin N → Fin k → Fin v ↦ ∀ p ∈ F, A p.1 p.2 = f p.1 p.2 := by rfl

@[grind =]
theorem mem_compatibleArrays_iff {N k v : ℕ} {F : Finset (Fin N × Fin k)}
    {f A : Fin N → Fin k → Fin v} :
    A ∈ compatibleArrays F f ↔ ∀ p ∈ F, A p.1 p.2 = f p.1 p.2 := by
  simp [compatibleArrays_def]

/-- Every assignment `f` belongs to its own compatible fiber `compatibleArrays F f`. -/
theorem self_mem_compatibleArrays {N k v : ℕ} (F : Finset (Fin N × Fin k))
    (f : Fin N → Fin k → Fin v) :
    f ∈ compatibleArrays F f :=
  mem_compatibleArrays_iff.mpr fun _ _ ↦ rfl

/-- Conditional expected number of non-$\lambda$-covered $t$-way interactions over a uniform choice
of all unfixed entries outside `F`, defined as the exact average of uncovered interaction counts
across `compatibleArrays F f`. -/
noncomputable def condExpectedUncovered {N k v : ℕ} (lam t : ℕ)
    (F : Finset (Fin N × Fin k)) (f : Fin N → Fin k → Fin v) : ℝ :=
  (∑ A ∈ compatibleArrays F f,
    ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ)) /
    ((compatibleArrays F f).card : ℝ)

/-- Definitional unfolding of `condExpectedUncovered`. -/
theorem condExpectedUncovered_def {N k v : ℕ} (lam t : ℕ)
    (F : Finset (Fin N × Fin k)) (f : Fin N → Fin k → Fin v) :
    condExpectedUncovered lam t F f =
      (∑ A ∈ compatibleArrays F f,
        ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ)) /
        ((compatibleArrays F f).card : ℝ) := by rfl

/-- `condExpectedUncovered` depends on `f` only through its values on the fixed-position set `F`. -/
theorem condExpectedUncovered_congr {N k v : ℕ} (lam t : ℕ) (F : Finset (Fin N × Fin k))
    {f₁ f₂ : Fin N → Fin k → Fin v} (h : ∀ p ∈ F, f₁ p.1 p.2 = f₂ p.1 p.2) :
    condExpectedUncovered lam t F f₁ = condExpectedUncovered lam t F f₂ := by
  have hcomp : compatibleArrays F f₁ = compatibleArrays F f₂ := by
    ext A; simp only [mem_compatibleArrays_iff]
    exact ⟨fun hA p hp ↦ (hA p hp).trans (h p hp), fun hA p hp ↦ (hA p hp).trans (h p hp).symm⟩
  rw [condExpectedUncovered_def, condExpectedUncovered_def, hcomp]

/-- When no entries are fixed (`F = ∅`), `condExpectedUncovered` equals the initial expected number
$\binom{k}{t} v^t \cdot \mathrm{binomialFailureSum}\;N\;\lambda\;(1 / v^t)$ of non-$\lambda$-covered
interactions in a uniform random $N \times k$ array. -/
theorem condExpectedUncovered_empty {N k v : ℕ} (lam : ℕ) {t : ℕ} (htk : t ≤ k) (hv : 1 ≤ v)
    (f : Fin N → Fin k → Fin v) :
    condExpectedUncovered lam t (∅ : Finset (Fin N × Fin k)) f =
      (k.choose t : ℝ) * (v : ℝ) ^ t * binomialFailureSum N lam (interactionProb t v) := by
  have hcomp : compatibleArrays (∅ : Finset (Fin N × Fin k)) f = Finset.univ := by
    ext A; simp [mem_compatibleArrays_iff]
  have hcard : ((Finset.univ : Finset (Fin N → Fin k → Fin v)).card : ℝ) = (v : ℝ) ^ (N * k) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm k N]
    norm_cast
  have hint := integral_uniformArrayMeasure hv (fun A : Fin N → Fin k → Fin v ↦
    ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ))
  rw [integral_card_uncovered_uniformArrayMeasure htk hv] at hint
  rw [condExpectedUncovered_def, hcomp, hcard, div_eq_inv_mul, ← hint, binomialFailureSum_def,
    interactionProb_def]

/-- When all $N k$ entries are fixed (`F = Finset.univ`), `condExpectedUncovered` equals the exact
number of non-$\lambda$-covered interactions in the completed array `f`. -/
@[simp]
theorem condExpectedUncovered_univ {N k v : ℕ} (lam t : ℕ) (f : Fin N → Fin k → Fin v) :
    condExpectedUncovered lam t (Finset.univ : Finset (Fin N × Fin k)) f =
      ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam f I).card : ℝ) := by
  have hcomp : compatibleArrays (Finset.univ : Finset (Fin N × Fin k)) f = {f} := by
    ext A
    simp only [mem_compatibleArrays_iff, Finset.mem_univ, forall_const, Finset.mem_singleton,
      Prod.forall]
    exact ⟨fun h ↦ funext fun r ↦ funext fun c ↦ h r c, fun h r c ↦ by rw [h]⟩
  rw [condExpectedUncovered_def, hcomp, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
    div_one]

private lemma update_cell_self {N k v : ℕ} (A : Fin N → Fin k → Fin v) (pos : Fin N × Fin k)
    (x : Fin v) :
    Function.update A pos.1 (Function.update (A pos.1) pos.2 x) pos.1 pos.2 = x := by simp

private lemma update_cell_of_ne {N k v : ℕ} (A : Fin N → Fin k → Fin v) {pos p : Fin N × Fin k}
    (hne : p ≠ pos) (x : Fin v) :
    Function.update A pos.1 (Function.update (A pos.1) pos.2 x) p.1 p.2 = A p.1 p.2 := by
  by_cases hr : p.1 = pos.1
  · rw [hr, Function.update_self, Function.update_of_ne fun hc ↦ hne (Prod.ext hr hc)]
  · rw [Function.update_of_ne hr]

private lemma compatibleArrays_insert_eq_filter {N k v : ℕ} {F : Finset (Fin N × Fin k)}
    {pos : Fin N × Fin k} (hpos : pos ∉ F) (f : Fin N → Fin k → Fin v) (x : Fin v) :
    compatibleArrays (insert pos F)
        (Function.update f pos.1 (Function.update (f pos.1) pos.2 x)) =
      (compatibleArrays F f).filter (fun A ↦ A pos.1 pos.2 = x) := by
  ext A
  simp only [mem_compatibleArrays_iff, Finset.mem_insert, Finset.mem_filter, forall_eq_or_imp,
    update_cell_self]
  exact ⟨fun ⟨hx, hF⟩ ↦ ⟨fun p hp ↦ (hF p hp).trans
      (update_cell_of_ne f (fun heq : p = pos ↦ hpos (heq ▸ hp)) x), hx⟩,
    fun ⟨hF, hx⟩ ↦ ⟨hx, fun p hp ↦ (hF p hp).trans
      (update_cell_of_ne f (fun heq : p = pos ↦ hpos (heq ▸ hp)) x).symm⟩⟩

private lemma card_compatibleArrays_insert_eq {N k v : ℕ} {F : Finset (Fin N × Fin k)}
    {pos : Fin N × Fin k} (hpos : pos ∉ F) (f : Fin N → Fin k → Fin v) (x y : Fin v) :
    (compatibleArrays (insert pos F)
        (Function.update f pos.1 (Function.update (f pos.1) pos.2 x))).card =
      (compatibleArrays (insert pos F)
        (Function.update f pos.1 (Function.update (f pos.1) pos.2 y))).card := by
  rw [compatibleArrays_insert_eq_filter hpos f x, compatibleArrays_insert_eq_filter hpos f y]
  refine Finset.card_bij
    (fun A _ ↦ Function.update A pos.1 (Function.update (A pos.1) pos.2 y))
    (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_) (fun B hB ↦ ?_)
  · obtain ⟨hAF, _⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨mem_compatibleArrays_iff.mpr fun p hp ↦ ?_,
      update_cell_self A pos y⟩
    exact (update_cell_of_ne A (fun heq : p = pos ↦ hpos (heq ▸ hp)) y).trans
      (mem_compatibleArrays_iff.mp hAF p hp)
  · obtain ⟨_, hAx₁⟩ := Finset.mem_filter.mp hA₁
    obtain ⟨_, hAx₂⟩ := Finset.mem_filter.mp hA₂
    funext r; funext c
    by_cases hrc : (r, c) = pos
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc; exact hAx₁.trans hAx₂.symm
    · exact (update_cell_of_ne A₁ (p := (r, c)) hrc y).symm.trans
        ((congrFun (congrFun heq r) c).trans (update_cell_of_ne A₂ (p := (r, c)) hrc y))
  · obtain ⟨hBF, hBy⟩ := Finset.mem_filter.mp hB
    let A := Function.update B pos.1 (Function.update (B pos.1) pos.2 x)
    refine ⟨A, Finset.mem_filter.mpr ⟨mem_compatibleArrays_iff.mpr fun p hp ↦ ?_,
      update_cell_self B pos x⟩, ?_⟩
    · exact (update_cell_of_ne B (fun heq : p = pos ↦ hpos (heq ▸ hp)) x).trans
        (mem_compatibleArrays_iff.mp hBF p hp)
    · funext r; funext c
      by_cases hrc : (r, c) = pos
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc; exact (update_cell_self A pos y).trans hBy.symm
      · exact (update_cell_of_ne A (p := (r, c)) hrc y).trans
          (update_cell_of_ne B (p := (r, c)) hrc x)

/-- Exact conditional-expectation tower identity: for any unfixed cell `pos ∉ F` and $1 \le v$,
`condExpectedUncovered lam t F f` equals the uniform average of
`condExpectedUncovered lam t (insert pos F)` across all $v$ symbol assignments to `pos`. -/
theorem condExpectedUncovered_eq_sum_div {N k v : ℕ} (lam t : ℕ) {F : Finset (Fin N × Fin k)}
    {pos : Fin N × Fin k} (hpos : pos ∉ F) (hv : 1 ≤ v) (f : Fin N → Fin k → Fin v) :
    condExpectedUncovered lam t F f =
      (∑ x : Fin v, condExpectedUncovered lam t (insert pos F)
        (Function.update f pos.1 (Function.update (f pos.1) pos.2 x))) / (v : ℝ) := by
  let x₀ : Fin v := ⟨0, by omega⟩
  set c : ℕ := (compatibleArrays (insert pos F)
    (Function.update f pos.1 (Function.update (f pos.1) pos.2 x₀))).card
  have hc_all (x : Fin v) :
      (compatibleArrays (insert pos F)
        (Function.update f pos.1 (Function.update (f pos.1) pos.2 x))).card = c :=
    card_compatibleArrays_insert_eq hpos f x x₀
  have hmaps : Set.MapsTo (fun A : Fin N → Fin k → Fin v ↦ A pos.1 pos.2)
      (compatibleArrays F f) (Finset.univ : Finset (Fin v)) := fun _ _ ↦ Finset.mem_univ _
  have hcard_total : (compatibleArrays F f).card = v * c := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib (x : Fin v) : ((compatibleArrays F f).filter (fun A ↦ A pos.1 pos.2 = x)).card = c :=
      (compatibleArrays_insert_eq_filter hpos f x).symm ▸ hc_all x
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htotal_pos : 0 < (compatibleArrays F f).card :=
    Finset.card_pos.mpr ⟨f, self_mem_compatibleArrays F f⟩
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    rw [hcard_total] at htotal_pos; exact_mod_cast Nat.pos_of_mul_pos_left htotal_pos
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  let unc (A : Fin N → Fin k → Fin v) : ℝ :=
    ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ)
  have hsum_total : ∑ A ∈ compatibleArrays F f, unc A =
      ∑ x : Fin v, ∑ A ∈ compatibleArrays (insert pos F)
        (Function.update f pos.1 (Function.update (f pos.1) pos.2 x)), unc A := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [compatibleArrays_insert_eq_filter hpos f x]
  rw [condExpectedUncovered_def]
  change (∑ A ∈ compatibleArrays F f, unc A) / ((compatibleArrays F f).card : ℝ) = _
  simp_rw [condExpectedUncovered_def, hc_all]
  change _ = (∑ x : Fin v,
    (∑ A ∈ compatibleArrays (insert pos F)
      (Function.update f pos.1 (Function.update (f pos.1) pos.2 x)), unc A) / (c : ℝ)) / (v : ℝ)
  rw [← Finset.sum_div, hsum_total, hcard_total, Nat.cast_mul]
  field_simp [hc_pos.ne', hv_pos.ne']

/-- **Greedy single-cell density step**: for any unfixed position `pos ∉ F` and $1 \le v$, there
exists a symbol `x : Fin v` whose assignment at `pos` does not increase `condExpectedUncovered`. -/
theorem exists_symbol_condExpectedUncovered_le {N k v : ℕ} (lam t : ℕ)
    {F : Finset (Fin N × Fin k)} {pos : Fin N × Fin k} (hpos : pos ∉ F) (hv : 1 ≤ v)
    (f : Fin N → Fin k → Fin v) :
    ∃ x : Fin v,
      condExpectedUncovered lam t (insert pos F)
        (Function.update f pos.1 (Function.update (f pos.1) pos.2 x)) ≤
        condExpectedUncovered lam t F f := by
  let g (x : Fin v) : ℝ :=
    condExpectedUncovered lam t (insert pos F)
      (Function.update f pos.1 (Function.update (f pos.1) pos.2 x))
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin v)) g
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨x, ?_⟩
  rw [condExpectedUncovered_eq_sum_div lam t hpos hv f,
    le_div_iff₀ (by exact_mod_cast (by omega : 0 < v))]
  calc g x * (v : ℝ) = ∑ _y : Fin v, g x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y : Fin v, g y := Finset.sum_le_sum fun y hy ↦ hmin y hy

/-- Iterating `exists_symbol_condExpectedUncovered_le` across all remaining cells extends any
partial assignment `(F, f)` to a full array `A` agreeing with `f` on `F` whose uncovered interaction
count is at most `condExpectedUncovered lam t F f`. -/
theorem exists_greedy_extension_uncovered_le {N k v : ℕ} (lam t : ℕ) (hv : 1 ≤ v)
    (F : Finset (Fin N × Fin k)) (f : Fin N → Fin k → Fin v) :
    ∃ A : Fin N → Fin k → Fin v, (∀ p ∈ F, A p.1 p.2 = f p.1 p.2) ∧
      ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ) ≤
        condExpectedUncovered lam t F f := by
  suffices h : ∀ m : ℕ, ∀ (F : Finset (Fin N × Fin k)) (f : Fin N → Fin k → Fin v),
      (Finset.univ \ F).card = m →
      ∃ A : Fin N → Fin k → Fin v, (∀ p ∈ F, A p.1 p.2 = f p.1 p.2) ∧
        ((Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card : ℝ) ≤
          condExpectedUncovered lam t F f from
    h (Finset.univ \ F).card F f rfl
  intro m
  induction m with
  | zero =>
    intro F f hcard
    have hF_univ : F = Finset.univ := le_antisymm (Finset.subset_univ F)
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    subst hF_univ
    exact ⟨f, fun _ _ ↦ rfl, (condExpectedUncovered_univ lam t f).symm.le⟩
  | succ m ih =>
    intro F f hcard
    obtain ⟨pos, hpos_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ F).card)
    have hpos_notMem : pos ∉ F := (Finset.mem_sdiff.mp hpos_sdiff).2
    obtain ⟨x, hx_le⟩ := exists_symbol_condExpectedUncovered_le lam t hpos_notMem hv f
    let f' := Function.update f pos.1 (Function.update (f pos.1) pos.2 x)
    have hsdiff_eq : (Finset.univ \ insert pos F) = (Finset.univ \ F).erase pos := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
        Finset.mem_erase]
    have hcard' : (Finset.univ \ insert pos F).card = m := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hpos_sdiff, hcard]; rfl
    obtain ⟨A, hA_mem, hA_le⟩ := ih (insert pos F) f' hcard'
    refine ⟨A, fun p hp ↦ ?_, hA_le.trans hx_le⟩
    exact (hA_mem p (Finset.mem_insert_of_mem hp)).trans
      (update_cell_of_ne f (fun heq : p = pos ↦ hpos_notMem (heq ▸ hp)) x)

/-- **Density-method covering array construction**: whenever the initial conditional expectation
`condExpectedUncovered lam t ∅ f` is strictly less than $1$ (with $1 \le v$), greedy cell-by-cell
minimization constructs a covering array `A : Fin N → Fin k → Fin v` satisfying
`IsCoveringArray lam t A`. -/
theorem exists_greedy_isCoveringArray_of_condExpectedUncovered_lt_one {N k v : ℕ} (lam t : ℕ)
    (hv : 1 ≤ v) (f : Fin N → Fin k → Fin v)
    (hlt : condExpectedUncovered lam t (∅ : Finset (Fin N × Fin k)) f < 1) :
    ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A := by
  obtain ⟨A, _, hA_le⟩ :=
    exists_greedy_extension_uncovered_le lam t hv (∅ : Finset (Fin N × Fin k)) f
  have hcard_lt_nat :
      (Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card < 1 := by
    exact_mod_cast hA_le.trans_lt hlt
  have hemp := Finset.card_eq_zero.mp (by omega :
    (Finset.univ.filter fun I : Interaction t k v ↦ ¬ IsCovered lam A I).card = 0)
  refine ⟨A, isCoveringArray_iff_forall_interaction.mpr fun I ↦ ?_⟩
  by_contra hnot
  exact Finset.notMem_empty I (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ I, hnot⟩)

/-- End-to-end deterministic density construction at the Stein--Lovász--Johnson row count: for
$2 \le t \le k$, $2 \le v$, and $1 \le \lambda$, greedy cell-by-cell conditional-expectation
minimization constructs a covering array `A : Fin N → Fin k → Fin v` with
$N \le \mathrm{sljLambertBound}\;t\;k\;v\;\lambda$. -/
theorem exists_greedy_isCoveringArray_slj {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    ∃ N : ℕ, (N : ℝ) ≤ sljLambertBound t k v lam ∧
      ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A := by
  obtain ⟨N, hN_le, hlt⟩ := exists_nat_le_slj_mul_binomialFailureSum_lt_one ht htk hv hlam
  let f₀ : Fin N → Fin k → Fin v := fun _ _ ↦ ⟨0, by omega⟩
  have hcond_lt : condExpectedUncovered lam t (∅ : Finset (Fin N × Fin k)) f₀ < 1 := by
    rwa [condExpectedUncovered_empty lam htk (by omega) f₀]
  exact ⟨N, by rwa [sljLambertBound_def],
    exists_greedy_isCoveringArray_of_condExpectedUncovered_lt_one lam t (by omega) f₀ hcond_lt⟩

end DensityMethod

end Papers.arxiv_2211_01209
