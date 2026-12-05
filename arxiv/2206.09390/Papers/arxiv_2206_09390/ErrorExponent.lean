module

public import Papers.arxiv_2206_09390.Defs
public import Papers.arxiv_2206_09390.RunsExcursion
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Error Exponent and Sample Complexity for `RUNS`

Base-2 binary entropy $H_b(p)$, the `RUNS(N, p, q)` error exponent $r(p, q)$, sample complexity
$N(\varepsilon, p, K)$, repaired close-hypothesis exponent and exit-probability bounds (Lemma 6 /
`lem:close_hyp`), and the `RUNS` finite-state sample-complexity bound (Lemma 3 / `lem:N_eps`). Block
parameter monotonicity and the total state count bound continue in
`Papers.arxiv_2206_09390.BlockParams`.

## Main declarations

* `Papers.arxiv_2206_09390.binEntropy2`: base-2 binary entropy $H_b(p)$.
* `Papers.arxiv_2206_09390.pMin`: $\min\{p(1-p), q(1-q)\}$.
* `Papers.arxiv_2206_09390.errorExponent`: error exponent $r(p, q)$ of `RUNS(N, p, q)`.
* `Papers.arxiv_2206_09390.minStatesForEps`: state budget $N(\varepsilon, p, K)$.
* `Papers.arxiv_2206_09390.blockStates`, `Papers.arxiv_2206_09390.blockStart`: $N_k$ and $s_k$.
* `Papers.arxiv_2206_09390.closeHypRepairedExponent`,
  `Papers.arxiv_2206_09390.errorExponent_ge`,
  `Papers.arxiv_2206_09390.errorExponent_div_log_two_ge`,
  `Papers.arxiv_2206_09390.six_mul_K_mul_errorExponent_ge_one_all`, and
  `Papers.arxiv_2206_09390.runs_close_hyp_bound`: repaired Lemma 6 (`lem:close_hyp`) bounds.
* `Papers.arxiv_2206_09390.runs_error_bound_of_N_ge`: algebraic error bound for `RUNS(N, p, q)`
  (Lemma 3 / `lem:N_eps`).

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 2 (`eq:start_state`, `eq:NepK`, lines 269–271, 333–349):
  `minStatesForEps`, `blockStates`, `blockStart`.
* Appendix A (Lemma 6 / `lem:close_hyp` and Lemma 3 / `lem:N_eps`, lines 557–646):
  `errorExponent`, `closeHypRepairedExponent`, `errorExponent_ge`, `errorExponent_div_log_two_ge`,
  `six_mul_K_mul_errorExponent_ge_one_all`, `runs_close_hyp_bound`, `runs_error_bound_of_N_ge`.
-/

public section

open scoped BigOperators
open Finset Real

namespace Papers.arxiv_2206_09390

/-! ### 1. Base-2 Binary Entropy, Error Exponent, and Sample Size Definitions -/

/-- Base-2 binary entropy $H_b(p) = \mathrm{binEntropy}(p) / \ln 2$. -/
@[expose] noncomputable def binEntropy2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

lemma binEntropy2_def (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := rfl

lemma binEntropy2_eq (p : ℝ) :
    binEntropy2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, Real.logb]; ring

lemma binEntropy2_one_sub (p : ℝ) : binEntropy2 (1 - p) = binEntropy2 p := by
  rw [binEntropy2_def, binEntropy2_def, Real.binEntropy_one_sub]

lemma binEntropy2_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : 0 < binEntropy2 p :=
  div_pos (Real.binEntropy_pos hp₀ hp₁) (Real.log_pos one_lt_two)

lemma binEntropy2_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ binEntropy2 p :=
  div_nonneg (Real.binEntropy_nonneg hp₀ hp₁) (Real.log_nonneg one_le_two)

/-- Minimum variance proxy $p_{\min}(p, q) = \min\{p(1-p), q(1-q)\}$. -/
@[expose] def pMin (p q : ℝ) : ℝ := min (p * (1 - p)) (q * (1 - q))

lemma pMin_def (p q : ℝ) : pMin p q = min (p * (1 - p)) (q * (1 - q)) := rfl

lemma pMin_symm (p q : ℝ) : pMin p q = pMin (1 - q) (1 - p) := by
  rw [pMin_def, pMin_def, min_comm]; congr 1 <;> ring

lemma pMin_pos {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < pMin p q :=
  lt_min (mul_pos hp₀ (sub_pos.mpr hp₁)) (mul_pos hq₀ (sub_pos.mpr hq₁))

lemma mul_one_sub_le_pMin {p q : ℝ} (hq₀ : 0 ≤ q) (hqp : q ≤ p) (hp₁ : p ≤ 1) :
    q * (1 - p) ≤ pMin p q := by
  rw [pMin_def]
  exact le_min (mul_le_mul_of_nonneg_right hqp (sub_nonneg.mpr hp₁))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hqp 1) hq₀)

/-- Error exponent $r(p, q)$ of the `RUNS(N, p, q)` hypothesis test (`eq:588`). -/
@[expose] noncomputable def errorExponent (p q : ℝ) : ℝ :=
  (Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p)) /
    (Real.log (p * (1 - p)) + Real.log (q * (1 - q)))

lemma errorExponent_def (p q : ℝ) :
    errorExponent p q =
      (Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p)) /
        (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) := rfl

lemma errorExponent_symm (p q : ℝ) : errorExponent p q = errorExponent (1 - q) (1 - p) := by
  rw [errorExponent_def, errorExponent_def,
    show 1 - (1 - p) = p by ring, show 1 - (1 - q) = q by ring]
  congr 1; · ring
  · rw [add_comm]; congr 1 <;> congr 1 <;> ring

/-- Sufficient state count $N(\varepsilon, p, K)$ for `RUNS(N, p, p - 1/K)` (`eq:NepK`). -/
@[expose] noncomputable def minStatesForEps (ε p : ℝ) (K : ℕ) : ℕ :=
  3 + Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / (ε * (p - 1 / (K : ℝ)) * (1 - p))))

lemma minStatesForEps_def (ε p : ℝ) (K : ℕ) :
    minStatesForEps ε p K =
      3 + Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / (ε * (p - 1 / (K : ℝ)) * (1 - p)))) := rfl

/-- Number of states $N_k = N(\varepsilon, \frac{k+1}{K+2}, K+2)$ in the $k$-th mini-chain. -/
@[expose] noncomputable def blockStates (K : ℕ) (ε : ℝ) (k : ℕ) : ℕ :=
  minStatesForEps ε ((k + 1 : ℝ) / (K + 2 : ℝ)) (K + 2)

lemma blockStates_def (K : ℕ) (ε : ℝ) (k : ℕ) :
    blockStates K ε k = minStatesForEps ε ((k + 1 : ℝ) / (K + 2 : ℝ)) (K + 2) := rfl

/-- Initial state $s_k$ of the $k$-th mini-chain `RUNS(N_k, (k+1)/(K+2), k/(K+2))`. -/
@[expose] noncomputable def blockStart (K : ℕ) (ε : ℝ) (k : ℕ) : ℕ :=
  2 + Int.toNat (round
    (runsStartRatio ((k + 1 : ℝ) / (K + 2 : ℝ)) ((k : ℝ) / (K + 2 : ℝ)) *
      ((blockStates K ε k : ℝ) - 3)))

lemma blockStart_def (K : ℕ) (ε : ℝ) (k : ℕ) :
    blockStart K ε k = 2 + Int.toNat (round
      (runsStartRatio ((k + 1 : ℝ) / (K + 2 : ℝ)) ((k : ℝ) / (K + 2 : ℝ)) *
        ((blockStates K ε k : ℝ) - 3))) := rfl

/-! ### 2. Repaired Close-Hypothesis Exponent Bound (Lemma 6 / `lem:close_hyp`) -/

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma log_two_lt_one : Real.log 2 < 1 := by
  linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have h := Real.lt_log_one_add_of_pos zero_lt_one; norm_num at h; exact h

private lemma log_one_sub_div_le {p δ : ℝ} (hδ : 0 < δ) (hq : 0 < p - δ) :
    Real.log (1 - δ / p) ≤ -δ / p := by
  have hp : 0 < p := by linarith
  have hpos : 0 < 1 - δ / p := by rw [sub_pos, div_lt_one hp]; linarith
  linarith [Real.log_le_sub_one_of_pos hpos, show 1 - δ / p - 1 = -δ / p by ring]

private lemma div_le_log_one_add {p δ : ℝ} (hδ : 0 ≤ δ) (hp1 : p < 1) :
    δ / (1 - p + δ) ≤ Real.log (1 + δ / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1pd : 0 < 1 - p + δ := by linarith
  linarith [Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + δ / (1 - p)),
    show 1 - (1 + δ / (1 - p))⁻¹ = δ / (1 - p + δ) by field_simp [h1p.ne', h1pd.ne']; ring]

private lemma neg_log_prod_lt_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Real.log (p * (1 - p)) < 0 := by
  apply Real.log_neg (mul_pos hp₀ (sub_pos.mpr hp₁)); nlinarith [sq_nonneg (p - 1 / 2)]

private lemma close_hyp_pos {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ)) :
    0 < (K : ℝ) ∧ 0 < p ∧ p < 1 ∧ 0 < 1 - p ∧ 0 < q ∧ q < 1 ∧ 0 < 1 - q := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hp₁ : p < 1 := by linarith only [hp_hi, one_div_pos.mpr hKpos]
  have hq₀ : 0 < q := by
    linarith only [hq, hp_lo, show 2 / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) by ring,
      one_div_pos.mpr hKpos]
  have hq₁ : q < 1 := by linarith only [hq, hp₁, one_div_pos.mpr hKpos]
  exact ⟨hKpos, hp₀, hp₁, sub_pos.mpr hp₁, hq₀, hq₁, sub_pos.mpr hq₁⟩

private lemma close_hyp_grid {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 / 2 + 1 / (2 * (K : ℝ)))
    (hq : q = p - 1 / (K : ℝ)) :
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < 1 - 2 * q ∧ p ≤ 2 / 3 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h1_2K : 1 / (2 * (K : ℝ)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hK3]
  have hp_23 : p ≤ 2 / 3 := by linarith only [hp_hi, h1_2K]
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hp₁ : p < 1 := by linarith only [hp_23]
  have hq₀ : 0 < q := by
    linarith only [hq, hp_lo, show 2 / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) by ring,
      show (0 : ℝ) < 1 / (K : ℝ) by positivity]
  have hq₁ : q < 1 := by rw [hq]; linarith only [hp₁, show (0 : ℝ) < 1 / (K : ℝ) by positivity]
  have h2p : 2 * p ≤ 1 + 1 / (K : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hp_hi zero_le_two
    have h2 : 2 * (1 / 2 + 1 / (2 * (K : ℝ))) = 1 + 1 / (K : ℝ) := by field_simp [hKpos.ne']
    linarith only [h1, h2]
  have h1_2q : 0 < 1 - 2 * q := by
    rw [hq]; linarith only [h2p, show (0 : ℝ) < 1 / (K : ℝ) by positivity,
      show 2 * (p - 1 / (K : ℝ)) = 2 * p - 2 * (1 / (K : ℝ)) by ring]
  exact ⟨hp₀, hp₁, hq₀, hq₁, h1_2q, hp_23⟩

/-- Repaired base-2 close-hypothesis exponent lower bound (`lem:close_hyp`, lines 558–563 & 613),
tracking both the $-\frac{1}{K^2} \log_2(1 - p)$ numerator term and the $1/\ln 2$ base-conversion
factors in the numerator and the linear $\frac{1}{K}(1 - 2(p - \frac{1}{K}))$ denominator term. -/
@[expose] noncomputable def closeHypRepairedExponent (K : ℕ) (p : ℝ) : ℝ :=
  ((1 - 1 / ((K : ℝ) * p)) / Real.log 2) *
    ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
    (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
      2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p)))

lemma closeHypRepairedExponent_def (K : ℕ) (p : ℝ) :
    closeHypRepairedExponent K p =
      ((1 - 1 / ((K : ℝ) * p)) / Real.log 2) *
        ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
        (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
          2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p))) :=
  rfl

lemma closeHypRepairedExponent_eq_ln_den (K : ℕ) (p : ℝ) :
    closeHypRepairedExponent K p =
      (1 - 1 / ((K : ℝ) * p)) *
        ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
        ((1 / (K : ℝ)) * (1 - 2 * (p - 1 / (K : ℝ))) -
          2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.log (p * (1 - p))) := by
  rw [closeHypRepairedExponent_def,
    show Real.logb 2 (p * (1 - p)) = Real.log (p * (1 - p)) / Real.log 2 from rfl]
  have hlog2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  field_simp [hlog2]

/-- **Repaired lower bound on the natural-log exponent (`lem:close_hyp`, lines 558–563 & 613)**:
for all $K \ge 3$, $\frac{2}{K} \le p \le 1 - \frac{1}{K}$, and $q = p - \frac{1}{K}$,
$$r_{\mathrm{nat}}(p, q) \ge \frac{(1 - \frac{1}{Kp})
  \left(\frac{1}{K} H_2(p) - \frac{1}{K^2} \log_2(1 - p)\right)}
  {\frac{1/K}{\ln 2}(1 - 2q) - 2q(1 - q) \log_2(p(1 - p))}.$$ -/
theorem errorExponent_ge {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ))
    (hq : q = p - 1 / (K : ℝ)) :
    errorExponent p q ≥
      (1 - 1 / ((K : ℝ) * p)) *
        ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
        (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
          2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p))) := by
  obtain ⟨hKpos, hp₀, hp₁, h1p, hq₀, hq₁, h1q⟩ := close_hyp_pos hK hp_lo hp_hi hq
  set δ : ℝ := 1 / (K : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr hKpos
  have h1q_eq : 1 - q = 1 - p + δ := by rw [hq]; ring
  have hlogp_neg : Real.log p < 0 := Real.log_neg hp₀ hp₁
  have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg h1p (by linarith only [hp₀])
  have h1q_fac : 1 - q = (1 - p) * (1 + δ / (1 - p)) := by rw [h1q_eq]; field_simp [h1p.ne']
  have hq_fac : q = p * (1 - δ / p) := by rw [hq]; field_simp [hp₀.ne']
  have hnum_eq : Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p) =
      Real.log p * Real.log (1 + δ / (1 - p)) - Real.log (1 - p) * Real.log (1 - δ / p) := by
    rw [h1q_fac, hq_fac, Real.log_mul h1p.ne' (by positivity),
      Real.log_mul hp₀.ne' (by
        have : 0 < 1 - δ / p := by rw [sub_pos, div_lt_one hp₀]; linarith only [hq, hq₀]
        exact this.ne')]
    ring
  have hnum_ub : Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p) ≤
      (δ / (1 - q)) * Real.log p + (δ / p) * Real.log (1 - p) := by
    rw [hnum_eq, h1q_eq]
    have h1 := mul_le_mul_of_nonpos_left (div_le_log_one_add hδ.le hp₁) hlogp_neg.le
    have h2 := mul_le_mul_of_nonpos_left (log_one_sub_div_le hδ (by rwa [← hq])) hlog1p_neg.le
    linarith only [h1, h2, show -Real.log (1 - p) * (-δ / p) = (δ / p) * Real.log (1 - p) by ring]
  have hprod_id : q * (1 - q) = p * (1 - p) - δ * (1 - 2 * p + δ) := by rw [hq]; ring
  have hlog_ratio := Real.one_sub_inv_le_log_of_pos
    (div_pos (mul_pos hq₀ h1q) (mul_pos hp₀ h1p))
  have hlog_ratio_eq : Real.log ((q * (1 - q)) / (p * (1 - p))) =
      Real.log (q * (1 - q)) - Real.log (p * (1 - p)) :=
    Real.log_div (mul_pos hq₀ h1q).ne' (mul_pos hp₀ h1p).ne'
  have hinv_eq : 1 - ((q * (1 - q)) / (p * (1 - p)))⁻¹ =
      -(δ * (1 - 2 * p + δ)) / (q * (1 - q)) := by
    rw [inv_div]; field_simp [(mul_pos hq₀ h1q).ne']; rw [hprod_id]; ring
  have hden_lb : 2 * Real.log (p * (1 - p)) - δ * (1 - 2 * q) / (q * (1 - q)) ≤
      Real.log (p * (1 - p)) + Real.log (q * (1 - q)) := by
    have hle1 : -(δ * (1 - 2 * p + δ)) / (q * (1 - q)) ≤
        Real.log (q * (1 - q)) - Real.log (p * (1 - p)) := by
      linarith only [hlog_ratio, hlog_ratio_eq, hinv_eq]
    have hle2 : δ * (1 - 2 * p + δ) ≤ δ * (1 - 2 * q) := by rw [hq]; nlinarith only [hδ]
    have hle3 : -(δ * (1 - 2 * q)) / (q * (1 - q)) ≤
        -(δ * (1 - 2 * p + δ)) / (q * (1 - q)) :=
      div_le_div_of_nonneg_right (by linarith only [hle2]) (mul_pos hq₀ h1q).le
    have hsub_eq : 2 * Real.log (p * (1 - p)) - δ * (1 - 2 * q) / (q * (1 - q)) =
        Real.log (p * (1 - p)) + Real.log (p * (1 - p)) +
          (-(δ * (1 - 2 * q)) / (q * (1 - q))) := by ring
    linarith only [hle1, hle3, hsub_eq]
  set A : ℝ := -(Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p))
  set B : ℝ := -(Real.log (p * (1 - p)) + Real.log (q * (1 - q)))
  set A₀ : ℝ := (1 / (q * (1 - q))) * (1 - δ / p) *
    (δ * Real.binEntropy p - δ ^ 2 * Real.log (1 - p))
  set B₀ : ℝ := (1 / (q * (1 - q))) *
    (δ * (1 - 2 * q) - 2 * (q * (1 - q)) * Real.log (p * (1 - p)))
  have hBpos : 0 < B := neg_pos.mpr
    (add_neg (neg_log_prod_lt_zero hp₀ hp₁) (neg_log_prod_lt_zero hq₀ hq₁))
  have hA₀_eq : A₀ = -((δ / (1 - q)) * Real.log p + (δ / p) * Real.log (1 - p)) := by
    dsimp [A₀]; rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]; field_simp [hq₀.ne', h1q.ne', hp₀.ne']; rw [hq]; ring
  have hB₀_eq : B₀ = -(2 * Real.log (p * (1 - p)) - δ * (1 - 2 * q) / (q * (1 - q))) := by
    dsimp [B₀]; field_simp [(mul_pos hq₀ h1q).ne']; ring
  have hA_ge : A₀ ≤ A := by dsimp [A]; linarith only [hnum_ub, hA₀_eq]
  have hB_le : B ≤ B₀ := by dsimp [B]; rw [hB₀_eq]; exact neg_le_neg hden_lb
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    have h1 : 0 < 1 - δ / p := by rw [sub_pos, div_lt_one hp₀]; linarith only [hq, hq₀]
    have h2 : 0 < δ * Real.binEntropy p - δ ^ 2 * Real.log (1 - p) := by
      have hbe := Real.binEntropy_pos hp₀ hp₁
      have h3 : 0 ≤ -δ ^ 2 * Real.log (1 - p) := mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (sq_nonneg δ)) hlog1p_neg.le
      nlinarith only [hδ, hbe, h3]
    positivity
  have hfrac1 : A₀ / B₀ ≤ errorExponent p q := by
    rw [errorExponent_def,
      show (Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p)) /
        (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) = A / B by
        dsimp [A, B]; rw [← neg_div_neg_eq]]
    rw [div_le_div_iff₀ (lt_of_lt_of_le hBpos hB_le) hBpos]
    nlinarith only [hA_ge, hB_le, hA₀_pos, hBpos]
  have hrhs_eq : (1 - 1 / ((K : ℝ) * p)) *
      ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
      (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
        2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p))) =
      A₀ / B₀ := by
    dsimp [A₀, B₀, δ]; rw [binEntropy2_def, Real.logb, Real.logb, ← hq, ← h1q_eq]
    field_simp [log_two_pos.ne', (mul_pos hq₀ h1q).ne', hKpos.ne', hp₀.ne']
  linarith only [hfrac1, hrhs_eq]

/-- **Lower bound on error exponent (`lem:close_hyp`, lines 558–563 & 613)** specialized to
$p \le \frac{1}{2} + \frac{1}{2K}$. -/
theorem errorExponent_ge_of_le_half {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 / 2 + 1 / (2 * (K : ℝ)))
    (hq : q = p - 1 / (K : ℝ)) :
    errorExponent p q ≥
      (1 - 1 / ((K : ℝ) * p)) *
        ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
        (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
          2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hp_hi' : p ≤ 1 - 1 / (K : ℝ) := by
    have h13 : 3 / (2 * (K : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hK3]
    have h2 : 1 / (2 * (K : ℝ)) + 1 / (K : ℝ) = 3 / (2 * (K : ℝ)) := by
      field_simp [hKpos.ne']; ring
    linarith only [hp_hi, h13, h2]
  exact errorExponent_ge hK hp_lo hp_hi' hq

/-- **Repaired base-2 exponent lower bound (`lem:close_hyp`, lines 558–563 & 613)**:
for all $K \ge 3$, $\frac{2}{K} \le p \le 1 - \frac{1}{K}$, and $q = p - \frac{1}{K}$,
`closeHypRepairedExponent K p ≤ errorExponent p q / Real.log 2`. -/
theorem errorExponent_div_log_two_ge {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ))
    (hq : q = p - 1 / (K : ℝ)) :
    closeHypRepairedExponent K p ≤ errorExponent p q / Real.log 2 := by
  have hge := errorExponent_ge hK hp_lo hp_hi hq
  have hdiv := div_le_div_of_nonneg_right hge log_two_pos.le
  rw [closeHypRepairedExponent_def]
  have heq : ((1 - 1 / ((K : ℝ) * p)) *
      ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
      (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
        2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p)))) /
      Real.log 2 =
      ((1 - 1 / ((K : ℝ) * p)) / Real.log 2) *
        ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
        (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
          2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p))) := by
    ring
  linarith only [hdiv, heq]

/-- Unscaled-numerator variant of `errorExponent_div_log_two_ge` (`errorExponent_ge`'s RHS
$\le r_2(p, q)$). -/
theorem errorExponent_div_log_two_ge_unscaled {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ))
    (hq : q = p - 1 / (K : ℝ)) :
    (1 - 1 / ((K : ℝ) * p)) *
      ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
      (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
        2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p))) ≤
      errorExponent p q / Real.log 2 := by
  have hge := errorExponent_ge hK hp_lo hp_hi hq
  have h0 : 0 ≤ errorExponent p q := by
    obtain ⟨hKpos, hp₀, hp₁, h1p, _, _, _⟩ := close_hyp_pos hK hp_lo hp_hi hq
    have hlogp : Real.log p < 0 := Real.log_neg hp₀ hp₁
    have hlog1p : Real.log (1 - p) < 0 := Real.log_neg h1p (by linarith only [hp₀])
    rw [errorExponent_def]
    have hden_neg : Real.log (p * (1 - p)) + Real.log (q * (1 - q)) < 0 := by
      obtain ⟨_, _, _, _, hq₀, hq₁, _⟩ := close_hyp_pos hK hp_lo hp_hi hq
      exact add_neg (neg_log_prod_lt_zero hp₀ hp₁) (neg_log_prod_lt_zero hq₀ hq₁)
    have hnum_nonpos : Real.log p * Real.log (1 - q) - Real.log q * Real.log (1 - p) ≤ 0 := by
      obtain ⟨_, _, _, _, hq₀, hq₁, _⟩ := close_hyp_pos hK hp_lo hp_hi hq
      have hqlt : q < p := by rw [hq]; linarith only [one_div_pos.mpr hKpos]
      have hl1 : Real.log q < Real.log p := Real.log_lt_log hq₀ hqlt
      have hl2 : Real.log (1 - p) < Real.log (1 - q) :=
        Real.log_lt_log h1p (by linarith only [hqlt])
      have h_ord1 : Real.log p * Real.log (1 - q) ≤ Real.log q * Real.log (1 - p) := by
        have h_a : 0 ≤ (Real.log q - Real.log p) * Real.log (1 - p) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith only [hl1]) hlog1p.le
        have h_b : 0 ≤ -Real.log p * (Real.log (1 - q) - Real.log (1 - p)) := by
          nlinarith only [hlogp, hl2]
        linarith only [h_a, h_b]
      linarith only [h_ord1]
    exact div_nonneg_of_nonpos hnum_nonpos hden_neg.le
  have h1 : errorExponent p q ≤ errorExponent p q / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos]
    nlinarith only [h0, log_two_lt_one]
  exact hge.trans h1

private lemma one_lt_six_mul_K_mul_errorExponent_of_le_half {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 / 2 + 1 / (2 * (K : ℝ)))
    (hq : q = p - 1 / (K : ℝ)) :
    1 < 6 * (K : ℝ) * errorExponent p q := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hp₀, hp₁, hq₀, hq₁, h1_2q, hp_le_two_thirds⟩ := close_hyp_grid hK hp_lo hp_hi hq
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have h1q_eq : 1 - q = 1 - p + 1 / (K : ℝ) := by rw [hq]; ring
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hlogb_p_neg : Real.logb 2 p < 0 := Real.logb_neg one_lt_two hp₀ hp₁
  have hlogb_1p_neg : Real.logb 2 (1 - p) < 0 :=
    Real.logb_neg one_lt_two h1p (by linarith only [hp₀])
  set H : ℝ := binEntropy2 p - (1 / (K : ℝ)) * Real.logb 2 (1 - p)
  set B : ℝ := ((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * q) -
    2 * q * (1 - q) * Real.logb 2 (p * (1 - p))
  have hlogb_half : Real.logb 2 (1 / 2) = -1 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    exact Real.logb_rpow zero_lt_two (by norm_num)
  have hKp_ge2 : 2 ≤ (K : ℝ) * p := by linarith only [(div_le_iff₀ hKpos).mp hp_lo]
  have hKH_ge : 3 / 2 ≤ (K : ℝ) * H := by
    have hKH_eq : (K : ℝ) * H =
        ((K : ℝ) * p) * (-Real.logb 2 p) + ((K : ℝ) * (1 - p) + 1) * (-Real.logb 2 (1 - p)) := by
      dsimp [H]; rw [binEntropy2_eq]; field_simp [hKpos.ne']; ring
    have hterm2_nonneg : 0 ≤ ((K : ℝ) * (1 - p) + 1) * (-Real.logb 2 (1 - p)) :=
      mul_nonneg (by positivity) (by linarith only [hlogb_1p_neg])
    by_cases hp_quarter : p ≤ 1 / 4
    · have hlogb_p : Real.logb 2 p ≤ Real.logb 2 (1 / 4) :=
        Real.logb_le_logb_of_le one_lt_two hp₀ hp_quarter
      have h14 : Real.logb 2 (1 / 4) = -2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
        exact Real.logb_rpow zero_lt_two (by norm_num)
      have hterm1 : 4 ≤ ((K : ℝ) * p) * (-Real.logb 2 p) := by
        nlinarith only [hKp_ge2, hlogb_p, h14]
      linarith only [hKH_eq, hterm1, hterm2_nonneg]
    · push Not at hp_quarter
      by_cases hp_half : p ≤ 1 / 2
      · have hlogb_p : Real.logb 2 p ≤ -1 := by
          have := Real.logb_le_logb_of_le one_lt_two hp₀ hp_half; linarith only [this, hlogb_half]
        have hterm1 : (K : ℝ) * p ≤ ((K : ℝ) * p) * (-Real.logb 2 p) := by
          nlinarith only [hKp_ge2, hlogb_p]
        linarith only [hKH_eq, hterm1, hterm2_nonneg, hKp_ge2]
      · push Not at hp_half
        have hlogb_p_le := Real.logb_le_logb_of_le one_lt_two hp₀ hp_le_two_thirds
        have h2log : 1 / 2 ≤ -Real.logb 2 (2 / 3) := by
          rw [Real.logb]; field_simp [hlog2.ne']
          have h94 : Real.log 2 < Real.log (9 / 4) := Real.log_lt_log zero_lt_two (by norm_num)
          have heq : 2 * (-Real.log (2 / 3)) = Real.log (9 / 4) := by
            rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow,
              show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]; push_cast; ring
          linarith only [h94, heq]
        have hlogb_1p : Real.logb 2 (1 - p) ≤ -1 := by
          have := Real.logb_le_logb_of_le one_lt_two h1p
            (by linarith only [hp_half] : 1 - p ≤ 1 / 2)
          linarith only [this, hlogb_half]
        have hterm1 : (1 / 2) * ((K : ℝ) * p) ≤ ((K : ℝ) * p) * (-Real.logb 2 p) := by
          nlinarith only [hKp_ge2, hlogb_p_le, h2log]
        have hterm2 : (K : ℝ) * (1 - p) + 1 ≤
            ((K : ℝ) * (1 - p) + 1) * (-Real.logb 2 (1 - p)) := by
          nlinarith only [show (0 : ℝ) ≤ (K : ℝ) * (1 - p) + 1 by positivity, hlogb_1p]
        have hbound : 3 ≤ (K : ℝ) * (1 - p / 2) + 1 := by nlinarith only [hK3, hp_le_two_thirds]
        linarith only [hKH_eq, hterm1, hterm2, hbound,
          show (1 / 2) * ((K : ℝ) * p) + ((K : ℝ) * (1 - p) + 1) =
            (K : ℝ) * (1 - p / 2) + 1 by ring]
  have hHpos : 0 < H := pos_of_mul_pos_right (by linarith only [hKH_ge] : 0 < (K : ℝ) * H) hKpos.le
  have hH_ge : -q * (1 - q) * Real.logb 2 (p * (1 - p)) ≤ H := by
    have hH_decomp : H = p * (-Real.logb 2 p) + (1 - q) * (-Real.logb 2 (1 - p)) := by
      dsimp [H]; rw [binEntropy2_eq, h1q_eq]; ring
    have hqp : q * (1 - q) ≤ p := by
      have : q * (1 - q) ≤ q * 1 := mul_le_mul_of_nonneg_left (by linarith only [hq₀]) hq₀.le
      rw [hq] at this ⊢; linarith only [this, show (0 : ℝ) < 1 / (K : ℝ) by positivity]
    have hq1q : q * (1 - q) ≤ 1 - q :=
      mul_le_of_le_one_left (by linarith only [hq₁]) (by linarith only [hq₁])
    rw [hH_decomp, Real.logb_mul hp₀.ne' h1p.ne']
    nlinarith only [hqp, hq1q, hlogb_p_neg, hlogb_1p_neg]
  have hB_lt : B < 3 * H := by
    have hB_le1 : B ≤ (1 / (K : ℝ)) / Real.log 2 + 2 * H := by
      dsimp [B]
      have : ((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * q) ≤ (1 / (K : ℝ)) / Real.log 2 :=
        mul_le_of_le_one_right (by positivity) (by linarith only [hq₀])
      linarith only [this, hH_ge]
    have h1K_lt : (1 / (K : ℝ)) / Real.log 2 < H := by
      rw [div_lt_iff₀ hlog2, div_lt_iff₀ hKpos]
      have h23 := two_thirds_lt_log_two; nlinarith only [hKH_ge, h23, hHpos]
    linarith only [hB_le1, h1K_lt]
  have hBpos : 0 < B := by
    dsimp [B]
    have hlogb_prod_neg : Real.logb 2 (p * (1 - p)) < 0 := by
      rw [Real.logb_mul hp₀.ne' h1p.ne']; linarith only [hlogb_p_neg, hlogb_1p_neg]
    have h1 : 0 < ((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * q) := mul_pos (by positivity) h1_2q
    have h2 : 0 ≤ -2 * q * (1 - q) * Real.logb 2 (p * (1 - p)) := by
      nlinarith only [mul_pos hq₀ h1q, hlogb_prod_neg]
    linarith only [h1, h2]
  have hfac : 1 / 2 ≤ 1 - 1 / ((K : ℝ) * p) := by
    have : 1 / ((K : ℝ) * p) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hKp_ge2]
    linarith only [this]
  have hexp_ge := errorExponent_ge_of_le_half hK hp_lo hp_hi hq
  have hrhs_eq : (1 - 1 / ((K : ℝ) * p)) *
      ((1 / (K : ℝ)) * binEntropy2 p - (1 / (K : ℝ) ^ 2) * Real.logb 2 (1 - p)) /
      (((1 / (K : ℝ)) / Real.log 2) * (1 - 2 * (p - 1 / (K : ℝ))) -
        2 * (p - 1 / (K : ℝ)) * (1 - p + 1 / (K : ℝ)) * Real.logb 2 (p * (1 - p))) =
      (1 - 1 / ((K : ℝ) * p)) * ((1 / (K : ℝ)) * H) / B := by
    dsimp [H, B]; rw [← hq, ← h1q_eq]; ring
  rw [hrhs_eq] at hexp_ge
  have hstep : 1 / (6 * (K : ℝ)) < (1 - 1 / ((K : ℝ) * p)) * ((1 / (K : ℝ)) * H) / B := by
    rw [div_lt_div_iff₀ (by positivity) hBpos]
    have h2 : 3 * H ≤ 6 * (1 - 1 / ((K : ℝ) * p)) * H := by nlinarith only [hfac, hHpos]
    calc 1 * B = B := one_mul B
      _ < 3 * H := hB_lt
      _ ≤ 6 * (1 - 1 / ((K : ℝ) * p)) * H := h2
      _ = (1 - 1 / ((K : ℝ) * p)) * ((1 / (K : ℝ)) * H) * (6 * (K : ℝ)) := by field_simp [hKpos.ne']
  have hexp_gt : 1 / (6 * (K : ℝ)) < errorExponent p q := lt_of_lt_of_le hstep hexp_ge
  rw [div_lt_iff₀ (by positivity), mul_comm] at hexp_gt; exact hexp_gt

/-- **Repaired Lemma 6 (`lem:close_hyp`, simplified lower-half bound)**:
$6 K \cdot r(p, p - 1/K) \ge 1$ for $K \ge 3$ and
$\frac{2}{K} \le p \le \frac{1}{2} + \frac{1}{2K}$. -/
theorem six_mul_K_mul_errorExponent_ge_one {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 / 2 + 1 / (2 * (K : ℝ)))
    (hq : q = p - 1 / (K : ℝ)) :
    1 ≤ 6 * (K : ℝ) * errorExponent p q :=
  (one_lt_six_mul_K_mul_errorExponent_of_le_half hK hp_lo hp_hi hq).le

private lemma one_lt_six_mul_K_mul_errorExponent_all {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ))
    (hq : q = p - 1 / (K : ℝ)) :
    1 < 6 * (K : ℝ) * errorExponent p q := by
  by_cases hmid : p ≤ 1 / 2 + 1 / (2 * (K : ℝ))
  · exact one_lt_six_mul_K_mul_errorExponent_of_le_half hK hp_lo hmid hq
  · push Not at hmid
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [errorExponent_symm p q]
    refine one_lt_six_mul_K_mul_errorExponent_of_le_half hK ?_ ?_ ?_
    · rw [hq]
      linarith [show 1 - (p - 1 / (K : ℝ)) = 1 - p + 1 / (K : ℝ) by ring,
        show 2 / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) by ring]
    · rw [hq]
      have : 2 * (1 / (2 * (K : ℝ))) = 1 / (K : ℝ) := by field_simp [hKpos.ne']
      linarith
    · rw [hq]; ring

/-- **Repaired Lemma 6 (`lem:close_hyp`, full range)**:
by symmetry $r(p, q) = r(1-q, 1-p)$, $6 K \cdot r(p, p - 1/K) \ge 1$ holds for ALL
$\frac{2}{K} \le p \le 1 - \frac{1}{K}$. -/
theorem six_mul_K_mul_errorExponent_ge_one_all {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ))
    (hq : q = p - 1 / (K : ℝ)) :
    1 ≤ 6 * (K : ℝ) * errorExponent p q :=
  (one_lt_six_mul_K_mul_errorExponent_all hK hp_lo hp_hi hq).le

/-! ### 3. Sample Complexity and Error Probability Bound for `RUNS` (Lemma 3 / `lem:N_eps`) -/

private lemma log_two_lt_four_fifths : Real.log 2 < 4 / 5 := by
  have h1 : Real.log (5 / 4) ≤ 1 / 4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have h2 : Real.log (4 / 3) ≤ 1 / 3 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have h3 : Real.log (6 / 5) ≤ 1 / 5 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  have hlog : Real.log 2 = Real.log (5 / 4) + Real.log (4 / 3) + Real.log (6 / 5) := by
    conv_lhs => rw [show (2 : ℝ) = (5 / 4) * (4 / 3) * (6 / 5) by norm_num]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h1, h2, h3, hlog]

lemma runsStartRatio_symm {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    1 - runsStartRatio p q = runsStartRatio (1 - q) (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hden_neg : Real.log (p * (1 - p)) + Real.log (q * (1 - q)) < 0 :=
    add_neg (neg_log_prod_lt_zero hp₀ hp₁) (neg_log_prod_lt_zero hq₀ hq₁)
  have hden_symm : Real.log ((1 - q) * (1 - (1 - q))) + Real.log ((1 - p) * (1 - (1 - p))) =
      Real.log (p * (1 - p)) + Real.log (q * (1 - q)) := by
    rw [add_comm]; congr 1 <;> congr 1 <;> ring
  have hnum_sum : Real.log (p * q) + Real.log ((1 - q) * (1 - p)) =
      Real.log (p * (1 - p)) + Real.log (q * (1 - q)) := by
    rw [Real.log_mul hp₀.ne' hq₀.ne', Real.log_mul h1q.ne' h1p.ne',
      Real.log_mul hp₀.ne' h1p.ne', Real.log_mul hq₀.ne' h1q.ne']
    ring
  rw [runsStartRatio_def, runsStartRatio_def, hden_symm,
    show 1 - Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) =
      ((Real.log (p * (1 - p)) + Real.log (q * (1 - q))) - Real.log (p * q)) /
        (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) by
      rw [sub_div, div_self hden_neg.ne]]
  congr 1; linarith only [hnum_sum]

private lemma sub_mul_one_sub_bounds {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ)) :
    1 / (3 * (K : ℝ)) ≤ q * (1 - p) ∧ q * (1 - p) ≤ 1 / 4 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨?_, ?_⟩
  · have hfac : q * (1 - p) - (1 / (K : ℝ)) * (1 - 2 / (K : ℝ)) =
        (p - 2 / (K : ℝ)) * (1 - 1 / (K : ℝ) - p) := by rw [hq]; ring
    have hnonneg : 0 ≤ (p - 2 / (K : ℝ)) * (1 - 1 / (K : ℝ) - p) :=
      mul_nonneg (sub_nonneg.mpr hp_lo) (sub_nonneg.mpr hp_hi)
    have h13 : 1 / (3 * (K : ℝ)) ≤ (1 / (K : ℝ)) * (1 - 2 / (K : ℝ)) := by
      have hsub : 1 / 3 ≤ 1 - 2 / (K : ℝ) := by
        have : 2 / (K : ℝ) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ hKpos (by positivity)]; linarith only [hK3]
        linarith only [this]
      calc 1 / (3 * (K : ℝ)) = (1 / (K : ℝ)) * (1 / 3) := by ring
        _ ≤ (1 / (K : ℝ)) * (1 - 2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub (one_div_nonneg.mpr hKpos.le)
    linarith only [hfac, hnonneg, h13]
  · have hqp : q ≤ p := by rw [hq]; linarith only [one_div_pos.mpr hKpos]
    have h1p : 0 ≤ 1 - p := by linarith only [hp_hi, one_div_pos.mpr hKpos]
    have h1 : q * (1 - p) ≤ p * (1 - p) := mul_le_mul_of_nonneg_right hqp h1p
    have h2 : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
    linarith only [h1, h2]

private lemma neg_log_den_le_two_log_inv {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ)) :
    0 < -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) ∧
      -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) ≤ 2 * Real.log (1 / (q * (1 - p))) := by
  obtain ⟨hKpos, hp₀, hp₁, h1p, hq₀, hq₁, _⟩ := close_hyp_pos hK hp_lo hp_hi hq
  refine ⟨neg_pos.mpr (add_neg (neg_log_prod_lt_zero hp₀ hp₁) (neg_log_prod_lt_zero hq₀ hq₁)), ?_⟩
  have hmin := mul_one_sub_le_pMin hq₀.le (by rw [hq]; linarith only [one_div_pos.mpr hKpos]) hp₁.le
  rw [pMin_def] at hmin
  have h1 := Real.log_le_log (mul_pos hq₀ h1p) (le_trans hmin (min_le_left _ _))
  have h2 := Real.log_le_log (mul_pos hq₀ h1p) (le_trans hmin (min_le_right _ _))
  have hinv : Real.log (1 / (q * (1 - p))) = -Real.log (q * (1 - p)) := by
    rw [one_div, Real.log_inv]
  linarith only [h1, h2, hinv]

private lemma minStates_sub_three_gt {K : ℕ} (hK : 3 ≤ K) {p q ε : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ))
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {N : ℕ} (hN : minStatesForEps ε p K ≤ N) :
    (6 * (K : ℝ) / Real.log 2) * Real.log (1 / (q * (1 - p))) < (N : ℝ) - 3 ∧
      (1 / (K : ℝ)) / (2 * Real.log (1 / (q * (1 - p)))) < runsStartRatio p q := by
  obtain ⟨hKpos, hp₀, hp₁, h1p, hq₀, hq₁, _⟩ := close_hyp_pos hK hp_lo hp_hi hq
  obtain ⟨_, hqp_hi⟩ := sub_mul_one_sub_bounds hK hp_lo hp_hi hq
  have hinv_ge4 : 4 ≤ 1 / (q * (1 - p)) := by
    rw [le_div_iff₀ (mul_pos hq₀ h1p)]; linarith only [hqp_hi]
  have hlog_inv_pos : 0 < Real.log (1 / (q * (1 - p))) :=
    Real.log_pos (by linarith only [hinv_ge4])
  refine ⟨?_, ?_⟩
  · have hN3_ge : (K : ℝ) * 6 * Real.logb 2 (2 / (ε * q * (1 - p))) ≤ (N : ℝ) - 3 := by
      have hN_cast : (minStatesForEps ε p K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      rw [minStatesForEps_def, Nat.cast_add, Nat.cast_ofNat, ← hq] at hN_cast
      linarith only [hN_cast, Nat.le_ceil ((K : ℝ) * 6 * Real.logb 2 (2 / (ε * q * (1 - p))))]
    have hlog_ge : Real.log (1 / (q * (1 - p))) < Real.log (2 / (ε * q * (1 - p))) := by
      apply Real.log_lt_log (by positivity)
      have h2e : 4 < 2 / ε := by rw [lt_div_iff₀ hε₀]; linarith only [hε₁]
      rw [show 2 / (ε * q * (1 - p)) = (2 / ε) * (1 / (q * (1 - p))) by
        field_simp [hε₀.ne', hq₀.ne', h1p.ne']]
      nlinarith only [h2e, hinv_ge4]
    have h1 : (6 * (K : ℝ) / Real.log 2) * Real.log (1 / (q * (1 - p))) <
        (K : ℝ) * 6 * Real.logb 2 (2 / (ε * q * (1 - p))) := by
      rw [Real.logb, show (K : ℝ) * 6 * (Real.log (2 / (ε * q * (1 - p))) / Real.log 2) =
        (6 * (K : ℝ) / Real.log 2) * Real.log (2 / (ε * q * (1 - p))) by ring]
      exact mul_lt_mul_of_pos_left hlog_ge (by positivity)
    linarith only [h1, hN3_ge]
  · have hnum_gt : 1 / (K : ℝ) < -Real.log (p * q) := by
      rw [Real.log_mul hp₀.ne' hq₀.ne']
      linarith only [hp_hi, Real.log_le_sub_one_of_pos hp₀, Real.log_neg hq₀ hq₁]
    obtain ⟨hden_pos, hden_le⟩ := neg_log_den_le_two_log_inv hK hp_lo hp_hi hq
    rw [runsStartRatio_def,
      show Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) =
        (-Real.log (p * q)) / (-(Real.log (p * (1 - p)) + Real.log (q * (1 - q)))) by
        rw [← neg_div_neg_eq], div_lt_div_iff₀ (by positivity) hden_pos]
    nlinarith only [hnum_gt, hden_le, hden_pos, one_div_pos.mpr hKpos]

private lemma runsStartRatio_mul_sub_three_gt {K : ℕ} (hK : 3 ≤ K) {p q ε : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ))
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {N : ℕ} (hN : minStatesForEps ε p K ≤ N) :
    3 / Real.log 2 < runsStartRatio p q * ((N : ℝ) - 3) := by
  obtain ⟨hKpos, _, _, h1p, hq₀, _, _⟩ := close_hyp_pos hK hp_lo hp_hi hq
  obtain ⟨_, hqp_hi⟩ := sub_mul_one_sub_bounds hK hp_lo hp_hi hq
  have hlog_inv_pos : 0 < Real.log (1 / (q * (1 - p))) := by
    apply Real.log_pos; rw [lt_div_iff₀ (mul_pos hq₀ h1p)]; linarith only [hqp_hi]
  obtain ⟨hN3_gt, hα_gt⟩ := minStates_sub_three_gt hK hp_lo hp_hi hq hε₀ hε₁ hN
  calc 3 / Real.log 2 =
      ((1 / (K : ℝ)) / (2 * Real.log (1 / (q * (1 - p))))) *
        ((6 * (K : ℝ) / Real.log 2) * Real.log (1 / (q * (1 - p)))) := by
        field_simp [hKpos.ne', hlog_inv_pos.ne', log_two_pos.ne']; ring
    _ < runsStartRatio p q * ((N : ℝ) - 3) :=
      mul_lt_mul'' hα_gt hN3_gt (by positivity) (by positivity)

private lemma one_sub_pow_le_half_of_ge {K : ℕ} (hK : 3 ≤ K) {p q ε : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ))
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {N m : ℕ} (hN : minStatesForEps ε p K ≤ N)
    (hm₁ : 1 ≤ m) (hm_ge : runsStartRatio p q * ((N : ℝ) - 3) - 1 / 2 ≤ (m : ℝ)) :
    (1 - p) ^ m ≤ 1 / 2 := by
  obtain ⟨hKpos, hp₀, hp₁, h1p, hq₀, hq₁, _⟩ := close_hyp_pos hK hp_lo hp_hi hq
  by_cases h1p_le : 1 - p ≤ 1 / 2
  · calc (1 - p) ^ m ≤ (1 - p) ^ 1 :=
        pow_le_pow_of_le_one h1p.le (by linarith only [h1p_le]) hm₁
      _ = 1 - p := pow_one _
      _ ≤ 1 / 2 := h1p_le
  · push Not at h1p_le
    obtain ⟨hqp_lo, hqp_hi⟩ := sub_mul_one_sub_bounds hK hp_lo hp_hi hq
    obtain ⟨hN3_gt, _⟩ := minStates_sub_three_gt hK hp_lo hp_hi hq hε₀ hε₁ hN
    have hlog_inv_pos : 0 < Real.log (1 / (q * (1 - p))) := by
      apply Real.log_pos; rw [lt_div_iff₀ (mul_pos hq₀ h1p)]; linarith only [hqp_hi]
    have hnum_prod : 1 / (3 * (K : ℝ)) ≤ (-Real.log (p * q)) * (-Real.log (1 - p)) := by
      have h1 : 1 - p ≤ -Real.log (p * q) := by
        rw [Real.log_mul hp₀.ne' hq₀.ne']
        linarith only [Real.log_le_sub_one_of_pos hp₀, Real.log_neg hq₀ hq₁]
      have h2 : p ≤ -Real.log (1 - p) := by linarith only [Real.log_le_sub_one_of_pos h1p]
      have h3 : q * (1 - p) ≤ (1 - p) * p := by
        have : q ≤ p := by rw [hq]; linarith only [one_div_pos.mpr hKpos]
        nlinarith only [this, h1p]
      nlinarith only [hqp_lo, h1, h2, h3, h1p, hp₀]
    obtain ⟨hden_pos, hden_le⟩ := neg_log_den_le_two_log_inv hK hp_lo hp_hi hq
    have hlog1p_pos : 0 < -Real.log (1 - p) :=
      neg_pos.mpr (Real.log_neg h1p (by linarith only [hp₀]))
    have hprod_gt : 1 / Real.log 2 <
        runsStartRatio p q * ((N : ℝ) - 3) * (-Real.log (1 - p)) := by
      have h1 : (1 / (3 * (K : ℝ))) / (2 * Real.log (1 / (q * (1 - p)))) ≤
          runsStartRatio p q * (-Real.log (1 - p)) := by
        rw [runsStartRatio_def,
          show Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) =
            (-Real.log (p * q)) / (-(Real.log (p * (1 - p)) + Real.log (q * (1 - q)))) by
            rw [← neg_div_neg_eq], div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith only [hnum_prod, hden_le, hden_pos,
          show (0 : ℝ) < 1 / (3 * (K : ℝ)) by positivity]
      calc 1 / Real.log 2 =
          ((1 / (3 * (K : ℝ))) / (2 * Real.log (1 / (q * (1 - p))))) *
            ((6 * (K : ℝ) / Real.log 2) * Real.log (1 / (q * (1 - p)))) := by
            field_simp [hKpos.ne', hlog_inv_pos.ne', log_two_pos.ne']; ring
        _ < (runsStartRatio p q * (-Real.log (1 - p))) * ((N : ℝ) - 3) :=
          mul_lt_mul' h1 hN3_gt (by positivity) (lt_of_lt_of_le (by positivity) h1)
        _ = runsStartRatio p q * ((N : ℝ) - 3) * (-Real.log (1 - p)) := by ring
    have hlog1p_lt : -Real.log (1 - p) < Real.log 2 := by
      have : Real.log (1 / 2) < Real.log (1 - p) := Real.log_lt_log (by norm_num) h1p_le
      rw [one_div, Real.log_inv] at this; linarith only [this]
    have hlog2_lt45 := log_two_lt_four_fifths
    have h1_div_gt : 5 / 4 < 1 / Real.log 2 := by
      rw [lt_div_iff₀ log_two_pos]; linarith only [hlog2_lt45]
    have hexp_ge : Real.log 2 ≤ (m : ℝ) * (-Real.log (1 - p)) := by
      nlinarith only [hm_ge, hprod_gt, hlog1p_lt, hlog1p_pos, hlog2_lt45, h1_div_gt]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1p]
    have h2 : Real.exp (Real.log (1 - p) * (m : ℝ)) ≤ Real.exp (-Real.log 2) := by
      apply Real.exp_le_exp.mpr
      linarith only [hexp_ge,
        show Real.log (1 - p) * (m : ℝ) = -((m : ℝ) * (-Real.log (1 - p))) by ring]
    have hexp2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    linarith only [h2, hexp2]

private lemma one_sub_div_le_inv {num sub a : ℝ} (hnum : num ≤ 1) (hsub : sub < 1) (ha : 0 < a) :
    num / (1 + a - sub) ≤ 1 / a := by
  rw [div_le_div_iff₀ (by linarith only [hsub, ha]) ha]; nlinarith only [hnum, hsub, ha]

/-- **Lemma 3 (`lem:N_eps`)**: for $K \ge 3$, $\frac{2}{K} \le p \le 1 - \frac{1}{K}$,
$q = p - \frac{1}{K}$, $0 < \varepsilon < 1/2$, and $N \ge N(\varepsilon, p, K)$, the
initial state $s$ of `RUNS(N, p, q)` satisfies $4 \le s \le N - 2$, $(1 - p)^{s-2} \le 1/2$,
$q^{N-s-1} \le 1/2$, $\frac{2}{p_{\min}(p, q)} 2^{-r(p, q)(N - 3)} < \varepsilon$, and both
`RUNS` boundary absorption error expressions are strictly bounded by $\varepsilon$. -/
theorem runs_error_bound_of_N_ge {K : ℕ} (hK : 3 ≤ K) {p q ε : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ))
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {N : ℕ} (hN : minStatesForEps ε p K ≤ N) :
    let s := 2 + Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3)))
    (4 ≤ s ∧ s ≤ N - 2) ∧
      ((1 - p) ^ (s - 2) ≤ 1 / 2 ∧ q ^ (N - s - 1) ≤ 1 / 2) ∧
      (2 / pMin p q) * (2 : ℝ) ^ (-errorExponent p q * ((N : ℝ) - 3)) < ε ∧
      (1 - p ^ (N - s)) / (1 + p ^ (N - s - 1) / (1 - p) ^ (s - 2) - p ^ (N - s - 1)) < ε ∧
      (1 - (1 - q) ^ (s - 1)) /
        (1 + (1 - q) ^ (s - 2) / q ^ (N - s - 1) - (1 - q) ^ (s - 2)) < ε := by
  intro s
  obtain ⟨hKpos, hp₀, hp₁, h1p, hq₀, hq₁, h1q⟩ := close_hyp_pos hK hp_lo hp_hi hq
  have h3_lt_of_gt : ∀ x : ℝ, 3 / Real.log 2 < x → 3 < x := fun x hx ↦ by
    have : 3 < 3 / Real.log 2 := by rw [lt_div_iff₀ log_two_pos]; linarith only [log_two_lt_one]
    linarith only [this, hx]
  have h3_lt := h3_lt_of_gt _ (runsStartRatio_mul_sub_three_gt hK hp_lo hp_hi hq hε₀ hε₁ hN)
  have hN_symm : minStatesForEps ε (1 - q) K ≤ N := by
    have heq : minStatesForEps ε (1 - q) K = minStatesForEps ε p K := by
      rw [minStatesForEps_def, minStatesForEps_def]; congr 4; rw [hq]; ring
    rw [heq]; exact hN
  have hp_lo_symm : 2 / (K : ℝ) ≤ 1 - q := by
    rw [hq]; linarith only [hp_hi, show 2 / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) by ring]
  have hp_hi_symm : 1 - q ≤ 1 - 1 / (K : ℝ) := by
    rw [hq]; linarith only [hp_lo, show 2 / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) by ring]
  have hq_symm : 1 - p = (1 - q) - 1 / (K : ℝ) := by rw [hq]; ring
  have hαN_symm := runsStartRatio_mul_sub_three_gt hK hp_lo_symm hp_hi_symm hq_symm hε₀ hε₁ hN_symm
  have h3_lt_symm : 3 < (1 - runsStartRatio p q) * ((N : ℝ) - 3) := by
    rw [runsStartRatio_symm hp₀ hp₁ hq₀ hq₁]; exact h3_lt_of_gt _ hαN_symm
  have hrnd_ge3 : (3 : ℤ) ≤ round (runsStartRatio p q * ((N : ℝ) - 3)) := by
    rw [round_eq, Int.le_floor]; push_cast; linarith only [h3_lt]
  have hpart : runsStartRatio p q * ((N : ℝ) - 3) + (1 - runsStartRatio p q) * ((N : ℝ) - 3) =
      (N : ℝ) - 3 := by ring
  have hN_ge9 : 9 ≤ N := by
    exact_mod_cast (show (9 : ℝ) ≤ (N : ℝ) by linarith only [h3_lt, h3_lt_symm, hpart])
  have hrnd_lt : (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) < (N : ℝ) - 5 := by
    rw [round_eq]
    linarith only [Int.floor_le (runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2), h3_lt_symm, hpart]
  have hs_bounds : 4 ≤ s ∧ s ≤ N - 2 := by
    have hrnd_le_int : round (runsStartRatio p q * ((N : ℝ) - 3)) ≤ (N : ℤ) - 6 := by
      have h5 : (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) < ((N - 5 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; exact hrnd_lt
      have h5' : round (runsStartRatio p q * ((N : ℝ) - 3)) < ((N - 5 : ℕ) : ℤ) := by
        exact_mod_cast h5
      omega
    dsimp [s]; omega
  have hs2_real : ((s - 2 : ℕ) : ℝ) = (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) := by
    dsimp [s]
    have hsub : 2 + Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) - 2 =
        Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) := by omega
    rw [hsub]
    have h_int : ((Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) : ℕ) : ℤ) =
        round (runsStartRatio p q * ((N : ℝ) - 3)) := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h_int
  have hs2_ge : runsStartRatio p q * ((N : ℝ) - 3) - 1 / 2 ≤ ((s - 2 : ℕ) : ℝ) := by
    rw [hs2_real, round_eq]
    linarith only [Int.sub_one_lt_floor (runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2)]
  have hpow1 : (1 - p) ^ (s - 2) ≤ 1 / 2 :=
    one_sub_pow_le_half_of_ge hK hp_lo hp_hi hq hε₀ hε₁ hN (by omega) hs2_ge
  have hpow2 : q ^ (N - s - 1) ≤ 1 / 2 := by
    have hns1_ge : runsStartRatio (1 - q) (1 - p) * ((N : ℝ) - 3) - 1 / 2 ≤
        ((N - s - 1 : ℕ) : ℝ) := by
      rw [← runsStartRatio_symm hp₀ hp₁ hq₀ hq₁]
      have hcast : ((N - s - 1 : ℕ) : ℝ) = ((N : ℝ) - 3) - ((s - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      have hs2_le : ((s - 2 : ℕ) : ℝ) ≤ runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2 := by
        rw [hs2_real, round_eq]; exact Int.floor_le _
      linarith only [hcast, hs2_le, hpart]
    have hres := one_sub_pow_le_half_of_ge hK hp_lo_symm hp_hi_symm hq_symm hε₀ hε₁ hN_symm
      (by omega) hns1_ge
    rwa [show 1 - (1 - q) = q by ring] at hres
  have hpmin_pos : 0 < pMin p q := pMin_pos hp₀ hp₁ hq₀ hq₁
  have hN3_pos : 0 < (N : ℝ) - 3 := by
    have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge9
    linarith only [h9]
  have hr_gt : 1 / (6 * (K : ℝ)) < errorExponent p q := by
    have := one_lt_six_mul_K_mul_errorExponent_all hK hp_lo hp_hi hq
    rw [div_lt_iff₀ (by positivity), mul_comm]; exact this
  have hN3_ge : (K : ℝ) * 6 * Real.logb 2 (2 / (ε * q * (1 - p))) ≤ (N : ℝ) - 3 := by
    have hN_cast : (minStatesForEps ε p K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    rw [minStatesForEps_def, Nat.cast_add, Nat.cast_ofNat, ← hq] at hN_cast
    linarith only [hN_cast, Nat.le_ceil ((K : ℝ) * 6 * Real.logb 2 (2 / (ε * q * (1 - p))))]
  have hlogb_pmin_le : Real.logb 2 (2 / (ε * pMin p q)) ≤
      Real.logb 2 (2 / (ε * q * (1 - p))) := by
    apply Real.logb_le_logb_of_le one_lt_two (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmin :=
      mul_one_sub_le_pMin hq₀.le (by rw [hq]; linarith only [one_div_pos.mpr hKpos]) hp₁.le
    nlinarith only [hmin, hε₀]
  have hexp_lt_rN : Real.logb 2 (2 / (ε * pMin p q)) < errorExponent p q * ((N : ℝ) - 3) := by
    have h2 : Real.logb 2 (2 / (ε * q * (1 - p))) ≤ (1 / (6 * (K : ℝ))) * ((N : ℝ) - 3) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]; linarith only [hN3_ge]
    linarith only [hlogb_pmin_le, h2, mul_lt_mul_of_pos_right hr_gt hN3_pos]
  have hmain_bound : (2 / pMin p q) * (2 : ℝ) ^ (-errorExponent p q * ((N : ℝ) - 3)) < ε := by
    have hrpow_lt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt_rN
    rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
      div_lt_iff₀ (by positivity)] at hrpow_lt
    rw [neg_mul, Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_div, div_lt_iff₀ (by positivity)]
    linarith only [hrpow_lt,
      mul_comm ((2 : ℝ) ^ (errorExponent p q * ((N : ℝ) - 3))) (ε * pMin p q)]
  have hden_ne : Real.log p + Real.log (1 - p) + (Real.log q + Real.log (1 - q)) ≠ 0 := by
    have h := (add_neg (neg_log_prod_lt_zero hp₀ hp₁) (neg_log_prod_lt_zero hq₀ hq₁)).ne
    rwa [Real.log_mul hp₀.ne' h1p.ne', Real.log_mul hq₀.ne' h1q.ne'] at h
  have hα_id1 : runsStartRatio p q * Real.log (1 - p) -
      (1 - runsStartRatio p q) * Real.log p = -errorExponent p q := by
    rw [runsStartRatio_def, errorExponent_def,
      Real.log_mul hp₀.ne' hq₀.ne', Real.log_mul hp₀.ne' h1p.ne', Real.log_mul hq₀.ne' h1q.ne']
    field_simp [hden_ne]; ring
  have hα_id2 : (1 - runsStartRatio p q) * Real.log q -
      runsStartRatio p q * Real.log (1 - q) = -errorExponent p q := by
    rw [runsStartRatio_def, errorExponent_def,
      Real.log_mul hp₀.ne' hq₀.ne', Real.log_mul hp₀.ne' h1p.ne', Real.log_mul hq₀.ne' h1q.ne']
    field_simp [hden_ne]; ring
  set Δ : ℝ := ((s - 2 : ℕ) : ℝ) - runsStartRatio p q * ((N : ℝ) - 3)
  have hs2_cast : ((s - 2 : ℕ) : ℝ) = (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) := by
    dsimp [s]
    have hsub : 2 + Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) - 2 =
        Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) := by omega
    rw [hsub]; exact_mod_cast Int.toNat_of_nonneg
      (by omega : (0 : ℤ) ≤ round (runsStartRatio p q * ((N : ℝ) - 3)))
  have hΔ_ge : -1 ≤ Δ := by
    dsimp [Δ]; rw [hs2_cast, round_eq]
    linarith only [Int.sub_one_lt_floor (runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2)]
  have hΔ_le : Δ ≤ 1 := by
    dsimp [Δ]; rw [hs2_cast, round_eq]
    linarith only [Int.floor_le (runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2)]
  have hN_sub_cast : ((N - s - 1 : ℕ) : ℝ) = (1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ := by
    have h1 : ((N - s - 1 : ℕ) : ℝ) = (N : ℝ) - (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hs_bounds.2; omega),
        Nat.cast_sub (by have := hs_bounds.2; omega), Nat.cast_one]
    have h2 : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
      rw [Nat.cast_sub (by have := hs_bounds.1; omega), Nat.cast_ofNat]
    dsimp [Δ]; linarith only [h1, h2]
  have hs_sub_cast : ((s - 2 : ℕ) : ℝ) = runsStartRatio p q * ((N : ℝ) - 3) + Δ := by
    dsimp [Δ]; ring
  have hexp_le_two : Real.exp (-errorExponent p q * ((N : ℝ) - 3)) ≤
      (2 : ℝ) ^ (-errorExponent p q * ((N : ℝ) - 3)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; apply Real.exp_le_exp.mpr
    have hprod_pos : 0 < errorExponent p q * ((N : ℝ) - 3) :=
      mul_pos (lt_trans (by positivity) hr_gt) hN3_pos
    nlinarith only [hprod_pos, log_two_lt_one]
  have hratio1_le : (1 - p) ^ (s - 2) / p ^ (N - s - 1) ≤
      (1 / pMin p q) * (2 : ℝ) ^ (-errorExponent p q * ((N : ℝ) - 3)) := by
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp₀ h1p
    have hp1p_lt1 : p * (1 - p) < 1 := by nlinarith only [sq_nonneg (p - 1 / 2)]
    have hlog_eq : Real.log ((1 - p) ^ (s - 2) / p ^ (N - s - 1)) =
        Real.log (Real.exp (-errorExponent p q * ((N : ℝ) - 3)) * (p * (1 - p)) ^ Δ) := by
      rw [Real.log_div (pow_ne_zero _ h1p.ne') (pow_ne_zero _ hp₀.ne'),
        Real.log_pow, Real.log_pow, hs_sub_cast, hN_sub_cast,
        Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hp1p_pos _).ne',
        Real.log_exp, Real.log_rpow hp1p_pos, Real.log_mul hp₀.ne' h1p.ne']
      calc (runsStartRatio p q * ((N : ℝ) - 3) + Δ) * Real.log (1 - p) -
            ((1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ) * Real.log p
          = (runsStartRatio p q * Real.log (1 - p) -
              (1 - runsStartRatio p q) * Real.log p) * ((N : ℝ) - 3) +
            Δ * (Real.log p + Real.log (1 - p)) := by ring
        _ = -errorExponent p q * ((N : ℝ) - 3) +
            Δ * (Real.log p + Real.log (1 - p)) := by rw [hα_id1]
    have hexact := Real.log_injOn_pos (div_pos (pow_pos h1p _) (pow_pos hp₀ _))
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hp1p_pos _)) hlog_eq
    have hrpow_le : (p * (1 - p)) ^ Δ ≤ 1 / pMin p q := by
      calc (p * (1 - p)) ^ Δ ≤ (p * (1 - p)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hp1p_pos hp1p_lt1.le hΔ_ge
        _ = 1 / (p * (1 - p)) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / pMin p q :=
          one_div_le_one_div_of_le hpmin_pos (by rw [pMin_def]; exact min_le_left _ _)
    rw [hexact, mul_comm]; exact mul_le_mul hrpow_le hexp_le_two (Real.exp_nonneg _) (by positivity)
  have hratio2_le : q ^ (N - s - 1) / (1 - q) ^ (s - 2) ≤
      (1 / pMin p q) * (2 : ℝ) ^ (-errorExponent p q * ((N : ℝ) - 3)) := by
    have hq1q_pos : 0 < q * (1 - q) := mul_pos hq₀ h1q
    have hq1q_lt1 : q * (1 - q) < 1 := by nlinarith only [sq_nonneg (q - 1 / 2)]
    have hlog_eq : Real.log (q ^ (N - s - 1) / (1 - q) ^ (s - 2)) =
        Real.log (Real.exp (-errorExponent p q * ((N : ℝ) - 3)) * (q * (1 - q)) ^ (-Δ)) := by
      rw [Real.log_div (pow_ne_zero _ hq₀.ne') (pow_ne_zero _ h1q.ne'),
        Real.log_pow, Real.log_pow, hs_sub_cast, hN_sub_cast,
        Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hq1q_pos _).ne',
        Real.log_exp, Real.log_rpow hq1q_pos, Real.log_mul hq₀.ne' h1q.ne']
      calc ((1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ) * Real.log q -
            (runsStartRatio p q * ((N : ℝ) - 3) + Δ) * Real.log (1 - q)
          = ((1 - runsStartRatio p q) * Real.log q -
              runsStartRatio p q * Real.log (1 - q)) * ((N : ℝ) - 3) +
            -Δ * (Real.log q + Real.log (1 - q)) := by ring
        _ = -errorExponent p q * ((N : ℝ) - 3) +
            -Δ * (Real.log q + Real.log (1 - q)) := by rw [hα_id2]
    have hexact := Real.log_injOn_pos (div_pos (pow_pos hq₀ _) (pow_pos h1q _))
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hq1q_pos _)) hlog_eq
    have hrpow_le : (q * (1 - q)) ^ (-Δ) ≤ 1 / pMin p q := by
      calc (q * (1 - q)) ^ (-Δ) ≤ (q * (1 - q)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hq1q_pos hq1q_lt1.le (by linarith only [hΔ_le])
        _ = 1 / (q * (1 - q)) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / pMin p q :=
          one_div_le_one_div_of_le hpmin_pos (by rw [pMin_def]; exact min_le_right _ _)
    rw [hexact, mul_comm]; exact mul_le_mul hrpow_le hexp_le_two (Real.exp_nonneg _) (by positivity)
  have hhalf_le_two : (1 / pMin p q) * (2 : ℝ) ^ (-errorExponent p q * ((N : ℝ) - 3)) ≤
      (2 / pMin p q) * (2 : ℝ) ^ (-errorExponent p q * ((N : ℝ) - 3)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right one_le_two hpmin_pos.le)
      (Real.rpow_nonneg zero_le_two _)
  have hs_lo : 4 ≤ s := hs_bounds.1
  have hs_hi : s ≤ N - 2 := hs_bounds.2
  have hNs_pos : 1 ≤ N - s := by omega
  have hNs1_pos : 1 ≤ N - s - 1 := by omega
  have hs1_pos : 1 ≤ s - 1 := by omega
  have hs2_pos : 1 ≤ s - 2 := by omega
  have herr1 :
      (1 - p ^ (N - s)) / (1 + p ^ (N - s - 1) / (1 - p) ^ (s - 2) - p ^ (N - s - 1)) < ε := by
    have h1 := one_sub_div_le_inv
      (by linarith only [pow_nonneg hp₀.le (N - s)] : 1 - p ^ (N - s) ≤ 1)
      (pow_lt_one₀ hp₀.le hp₁ (Nat.ne_of_gt hNs1_pos))
      (div_pos (pow_pos hp₀ (N - s - 1)) (pow_pos h1p (s - 2)))
    rw [one_div_div] at h1; linarith only [h1, hratio1_le, hhalf_le_two, hmain_bound]
  have herr2 :
      (1 - (1 - q) ^ (s - 1)) /
        (1 + (1 - q) ^ (s - 2) / q ^ (N - s - 1) - (1 - q) ^ (s - 2)) < ε := by
    have h1 := one_sub_div_le_inv
      (by linarith only [pow_nonneg h1q.le (s - 1)] : 1 - (1 - q) ^ (s - 1) ≤ 1)
      (pow_lt_one₀ h1q.le (by linarith only [hq₀] : 1 - q < 1) (Nat.ne_of_gt hs2_pos))
      (div_pos (pow_pos h1q (s - 2)) (pow_pos hq₀ (N - s - 1)))
    rw [one_div_div] at h1; linarith only [h1, hratio2_le, hhalf_le_two, hmain_bound]
  exact ⟨hs_bounds, ⟨hpow1, hpow2⟩, hmain_bound, herr1, herr2⟩

private lemma runs_ratio_exp_bounds {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ))
    {N : ℕ} (hN_ge9 : 9 ≤ N)
    (h3_lt : 3 < runsStartRatio p q * ((N : ℝ) - 3))
    (h3_lt_symm : 3 < (1 - runsStartRatio p q) * ((N : ℝ) - 3)) :
    let s := runsStartState N p q
    (4 ≤ s ∧ s ≤ N - 2) ∧
      (1 - p) ^ (s - 2) / p ^ (N - s - 1) ≤
        (1 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ∧
      q ^ (N - s - 1) / (1 - q) ^ (s - 2) ≤
        (1 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
  intro s
  obtain ⟨_, hp₀, hp₁, h1p, hq₀, hq₁, h1q⟩ := close_hyp_pos hK hp_lo hp_hi hq
  have hpmin_pos : 0 < pMin p q := pMin_pos hp₀ hp₁ hq₀ hq₁
  have hpart : runsStartRatio p q * ((N : ℝ) - 3) + (1 - runsStartRatio p q) * ((N : ℝ) - 3) =
      (N : ℝ) - 3 := by ring
  have hrnd_ge3 : (3 : ℤ) ≤ round (runsStartRatio p q * ((N : ℝ) - 3)) := by
    rw [round_eq, Int.le_floor]; push_cast; linarith only [h3_lt]
  have hrnd_lt : (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) < (N : ℝ) - 5 := by
    rw [round_eq]
    linarith only [Int.floor_le (runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2), h3_lt_symm, hpart]
  have hs_bounds : 4 ≤ s ∧ s ≤ N - 2 := by
    have hrnd_le_int : round (runsStartRatio p q * ((N : ℝ) - 3)) ≤ (N : ℤ) - 6 := by
      have h5 : (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) < ((N - 5 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; exact hrnd_lt
      have h5' : round (runsStartRatio p q * ((N : ℝ) - 3)) < ((N - 5 : ℕ) : ℤ) := by
        exact_mod_cast h5
      omega
    dsimp [s]; rw [runsStartState_def]; omega
  have hden_ne : Real.log p + Real.log (1 - p) + (Real.log q + Real.log (1 - q)) ≠ 0 := by
    have h := (add_neg (neg_log_prod_lt_zero hp₀ hp₁) (neg_log_prod_lt_zero hq₀ hq₁)).ne
    rwa [Real.log_mul hp₀.ne' h1p.ne', Real.log_mul hq₀.ne' h1q.ne'] at h
  have hα_id1 : runsStartRatio p q * Real.log (1 - p) -
      (1 - runsStartRatio p q) * Real.log p = -errorExponent p q := by
    rw [runsStartRatio_def, errorExponent_def,
      Real.log_mul hp₀.ne' hq₀.ne', Real.log_mul hp₀.ne' h1p.ne', Real.log_mul hq₀.ne' h1q.ne']
    field_simp [hden_ne]; ring
  have hα_id2 : (1 - runsStartRatio p q) * Real.log q -
      runsStartRatio p q * Real.log (1 - q) = -errorExponent p q := by
    rw [runsStartRatio_def, errorExponent_def,
      Real.log_mul hp₀.ne' hq₀.ne', Real.log_mul hp₀.ne' h1p.ne', Real.log_mul hq₀.ne' h1q.ne']
    field_simp [hden_ne]; ring
  set Δ : ℝ := ((s - 2 : ℕ) : ℝ) - runsStartRatio p q * ((N : ℝ) - 3)
  have hs2_cast : ((s - 2 : ℕ) : ℝ) = (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) := by
    dsimp [s]; rw [runsStartState_def]
    have hsub : 2 + Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) - 2 =
        Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) := by omega
    rw [hsub]; exact_mod_cast Int.toNat_of_nonneg
      (by omega : (0 : ℤ) ≤ round (runsStartRatio p q * ((N : ℝ) - 3)))
  have hΔ_ge : -1 ≤ Δ := by
    dsimp [Δ]; rw [hs2_cast, round_eq]
    linarith only [Int.sub_one_lt_floor (runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2)]
  have hΔ_le : Δ ≤ 1 := by
    dsimp [Δ]; rw [hs2_cast, round_eq]
    linarith only [Int.floor_le (runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2)]
  have hN_sub_cast : ((N - s - 1 : ℕ) : ℝ) = (1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ := by
    have h1 : ((N - s - 1 : ℕ) : ℝ) = (N : ℝ) - (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hs_bounds.2; omega),
        Nat.cast_sub (by have := hs_bounds.2; omega), Nat.cast_one]
    have h2 : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
      rw [Nat.cast_sub (by have := hs_bounds.1; omega), Nat.cast_ofNat]
    dsimp [Δ]; linarith only [h1, h2]
  have hs_sub_cast : ((s - 2 : ℕ) : ℝ) = runsStartRatio p q * ((N : ℝ) - 3) + Δ := by
    dsimp [Δ]; ring
  have hexp_eq : Real.exp (-errorExponent p q * ((N : ℝ) - 3)) =
      (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1
    field_simp [log_two_pos.ne']
  have hratio1_le : (1 - p) ^ (s - 2) / p ^ (N - s - 1) ≤
      (1 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp₀ h1p
    have hp1p_lt1 : p * (1 - p) < 1 := by nlinarith only [sq_nonneg (p - 1 / 2)]
    have hlog_eq : Real.log ((1 - p) ^ (s - 2) / p ^ (N - s - 1)) =
        Real.log (Real.exp (-errorExponent p q * ((N : ℝ) - 3)) * (p * (1 - p)) ^ Δ) := by
      rw [Real.log_div (pow_ne_zero _ h1p.ne') (pow_ne_zero _ hp₀.ne'),
        Real.log_pow, Real.log_pow, hs_sub_cast, hN_sub_cast,
        Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hp1p_pos _).ne',
        Real.log_exp, Real.log_rpow hp1p_pos, Real.log_mul hp₀.ne' h1p.ne']
      calc (runsStartRatio p q * ((N : ℝ) - 3) + Δ) * Real.log (1 - p) -
            ((1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ) * Real.log p
          = (runsStartRatio p q * Real.log (1 - p) -
              (1 - runsStartRatio p q) * Real.log p) * ((N : ℝ) - 3) +
            Δ * (Real.log p + Real.log (1 - p)) := by ring
        _ = -errorExponent p q * ((N : ℝ) - 3) +
            Δ * (Real.log p + Real.log (1 - p)) := by rw [hα_id1]
    have hexact := Real.log_injOn_pos (div_pos (pow_pos h1p _) (pow_pos hp₀ _))
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hp1p_pos _)) hlog_eq
    have hrpow_le : (p * (1 - p)) ^ Δ ≤ 1 / pMin p q := by
      calc (p * (1 - p)) ^ Δ ≤ (p * (1 - p)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hp1p_pos hp1p_lt1.le hΔ_ge
        _ = 1 / (p * (1 - p)) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / pMin p q :=
          one_div_le_one_div_of_le hpmin_pos (by rw [pMin_def]; exact min_le_left _ _)
    rw [hexact, mul_comm, hexp_eq]
    exact mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg zero_le_two _)
  have hratio2_le : q ^ (N - s - 1) / (1 - q) ^ (s - 2) ≤
      (1 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
    have hq1q_pos : 0 < q * (1 - q) := mul_pos hq₀ h1q
    have hq1q_lt1 : q * (1 - q) < 1 := by nlinarith only [sq_nonneg (q - 1 / 2)]
    have hlog_eq : Real.log (q ^ (N - s - 1) / (1 - q) ^ (s - 2)) =
        Real.log (Real.exp (-errorExponent p q * ((N : ℝ) - 3)) * (q * (1 - q)) ^ (-Δ)) := by
      rw [Real.log_div (pow_ne_zero _ hq₀.ne') (pow_ne_zero _ h1q.ne'),
        Real.log_pow, Real.log_pow, hs_sub_cast, hN_sub_cast,
        Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hq1q_pos _).ne',
        Real.log_exp, Real.log_rpow hq1q_pos, Real.log_mul hq₀.ne' h1q.ne']
      calc ((1 - runsStartRatio p q) * ((N : ℝ) - 3) - Δ) * Real.log q -
            (runsStartRatio p q * ((N : ℝ) - 3) + Δ) * Real.log (1 - q)
          = ((1 - runsStartRatio p q) * Real.log q -
              runsStartRatio p q * Real.log (1 - q)) * ((N : ℝ) - 3) +
            -Δ * (Real.log q + Real.log (1 - q)) := by ring
        _ = -errorExponent p q * ((N : ℝ) - 3) +
            -Δ * (Real.log q + Real.log (1 - q)) := by rw [hα_id2]
    have hexact := Real.log_injOn_pos (div_pos (pow_pos hq₀ _) (pow_pos h1q _))
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hq1q_pos _)) hlog_eq
    have hrpow_le : (q * (1 - q)) ^ (-Δ) ≤ 1 / pMin p q := by
      calc (q * (1 - q)) ^ (-Δ) ≤ (q * (1 - q)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hq1q_pos hq1q_lt1.le (by linarith only [hΔ_le])
        _ = 1 / (q * (1 - q)) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / pMin p q :=
          one_div_le_one_div_of_le hpmin_pos (by rw [pMin_def]; exact min_le_right _ _)
    rw [hexact, mul_comm, hexp_eq]
    exact mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg zero_le_two _)
  exact ⟨hs_bounds, hratio1_le, hratio2_le⟩

private lemma runsStartRatio_mul_sub_three_gt_of_pmin {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ))
    {N : ℕ} (hN : 3 + Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin p q)) ≤ N) :
    3 / Real.log 2 < runsStartRatio p q * ((N : ℝ) - 3) := by
  obtain ⟨hKpos, hp₀, hp₁, h1p, hq₀, hq₁, _⟩ := close_hyp_pos hK hp_lo hp_hi hq
  have hpmin_pos : 0 < pMin p q := pMin_pos hp₀ hp₁ hq₀ hq₁
  have hpmin_le : pMin p q ≤ 1 / 4 := by
    have h1 : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
    exact le_trans (by rw [pMin_def]; exact min_le_left _ _) h1
  have hlog_inv_pos : 0 < Real.log (1 / pMin p q) := by
    apply Real.log_pos; rw [lt_div_iff₀ hpmin_pos]; linarith only [hpmin_le]
  have hN3_gt : (6 * (K : ℝ) / Real.log 2) * Real.log (1 / pMin p q) < (N : ℝ) - 3 := by
    have hN_cast : (3 : ℝ) + ((Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin p q)) : ℕ) : ℝ) ≤
        (N : ℝ) := by exact_mod_cast hN
    have hceil := Nat.le_ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin p q))
    have hN3_ge : (K : ℝ) * 6 * Real.logb 2 (2 / pMin p q) ≤ (N : ℝ) - 3 := by
      linarith only [hN_cast, hceil]
    have hlog_lt : Real.log (1 / pMin p q) < Real.log (2 / pMin p q) := by
      apply Real.log_lt_log (one_div_pos.mpr hpmin_pos)
      exact div_lt_div_of_pos_right one_lt_two hpmin_pos
    have h1 : (6 * (K : ℝ) / Real.log 2) * Real.log (1 / pMin p q) <
        (K : ℝ) * 6 * Real.logb 2 (2 / pMin p q) := by
      rw [Real.logb, show (K : ℝ) * 6 * (Real.log (2 / pMin p q) / Real.log 2) =
        (6 * (K : ℝ) / Real.log 2) * Real.log (2 / pMin p q) by ring]
      exact mul_lt_mul_of_pos_left hlog_lt (by positivity)
    linarith only [h1, hN3_ge]
  have hα_gt : (1 / (K : ℝ)) / (2 * Real.log (1 / pMin p q)) < runsStartRatio p q := by
    have hnum_gt : 1 / (K : ℝ) < -Real.log (p * q) := by
      rw [Real.log_mul hp₀.ne' hq₀.ne']
      linarith only [hp_hi, Real.log_le_sub_one_of_pos hp₀, Real.log_neg hq₀ hq₁]
    have hden_pos : 0 < -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) :=
      neg_pos.mpr (add_neg (neg_log_prod_lt_zero hp₀ hp₁) (neg_log_prod_lt_zero hq₀ hq₁))
    have hden_le : -(Real.log (p * (1 - p)) + Real.log (q * (1 - q))) ≤
        2 * Real.log (1 / pMin p q) := by
      have h1 : Real.log (pMin p q) ≤ Real.log (p * (1 - p)) :=
        Real.log_le_log hpmin_pos (by rw [pMin_def]; exact min_le_left _ _)
      have h2 : Real.log (pMin p q) ≤ Real.log (q * (1 - q)) :=
        Real.log_le_log hpmin_pos (by rw [pMin_def]; exact min_le_right _ _)
      have hinv : Real.log (1 / pMin p q) = -Real.log (pMin p q) := by rw [one_div, Real.log_inv]
      linarith only [h1, h2, hinv]
    rw [runsStartRatio_def,
      show Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) =
        (-Real.log (p * q)) / (-(Real.log (p * (1 - p)) + Real.log (q * (1 - q)))) by
        rw [← neg_div_neg_eq], div_lt_div_iff₀ (by positivity) hden_pos]
    nlinarith only [hnum_gt, hden_le, hden_pos, one_div_pos.mpr hKpos]
  calc 3 / Real.log 2 =
      ((1 / (K : ℝ)) / (2 * Real.log (1 / pMin p q))) *
        ((6 * (K : ℝ) / Real.log 2) * Real.log (1 / pMin p q)) := by
        field_simp [hKpos.ne', hlog_inv_pos.ne', log_two_pos.ne']; ring
    _ < runsStartRatio p q * ((N : ℝ) - 3) :=
      mul_lt_mul'' hα_gt hN3_gt (by positivity) (by positivity)

/-- **Repaired Lemma 6 (`lem:close_hyp`, `estimation_colt.tex:557–563`)**: under the exact
hypotheses $K \ge 3$, $\frac{2}{K} \le p \le 1 - \frac{1}{K}$, $q = p - \frac{1}{K}$, and
$N \ge 3 + \lceil 6 K \log_2(2 / p_{\min}(p, q)) \rceil$, the initial state
$s = \mathrm{runsStartState}(N, p, q)$ satisfies $4 \le N$, $4 \le s \le N - 2$, and both
`RUNS(N, p, q)` error probabilities satisfy the exact exponential bound
$\frac{2}{p_{\min}} 2^{-(r(p, q) / \ln 2)(N - 3)}$ as well as the repaired lower-bound form
$\frac{2}{p_{\min}} 2^{-r_{\mathrm{rep}}(K, p)(N - 3)}$ across all composite hypotheses
$\theta \in [p, 1)$ and $\theta \in (0, q]$. -/
theorem runs_close_hyp_bound {K : ℕ} (hK : 3 ≤ K) {p q : ℝ}
    (hp_lo : 2 / (K : ℝ) ≤ p) (hp_hi : p ≤ 1 - 1 / (K : ℝ)) (hq : q = p - 1 / (K : ℝ))
    {N : ℕ} (hN : 3 + Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin p q)) ≤ N) :
    let s := runsStartState N p q
    (4 ≤ N ∧ 4 ≤ s ∧ s ≤ N - 2) ∧
      (runsExitLeftProb N s p ≤
          (2 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ∧
        runsExitRightProb N s q ≤
          (2 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3))) ∧
      (runsExitLeftProb N s p ≤
          (2 / pMin p q) * (2 : ℝ) ^ (-closeHypRepairedExponent K p * ((N : ℝ) - 3)) ∧
        runsExitRightProb N s q ≤
          (2 / pMin p q) * (2 : ℝ) ^ (-closeHypRepairedExponent K p * ((N : ℝ) - 3))) ∧
      (∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        (p ≤ θ →
          runsExitLeftProb N s θ ≤
            (2 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ∧
          runsExitLeftProb N s θ ≤
            (2 / pMin p q) * (2 : ℝ) ^ (-closeHypRepairedExponent K p * ((N : ℝ) - 3))) ∧
        (θ ≤ q →
          runsExitRightProb N s θ ≤
            (2 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ∧
          runsExitRightProb N s θ ≤
            (2 / pMin p q) * (2 : ℝ) ^ (-closeHypRepairedExponent K p * ((N : ℝ) - 3)))) := by
  intro s
  obtain ⟨hKpos, hp₀, hp₁, h1p, hq₀, hq₁, h1q⟩ := close_hyp_pos hK hp_lo hp_hi hq
  have hpmin_pos : 0 < pMin p q := pMin_pos hp₀ hp₁ hq₀ hq₁
  have h3_lt_of_gt : ∀ x : ℝ, 3 / Real.log 2 < x → 3 < x := fun x hx ↦ by
    have : 3 < 3 / Real.log 2 := by rw [lt_div_iff₀ log_two_pos]; linarith only [log_two_lt_one]
    linarith only [this, hx]
  have h3_lt := h3_lt_of_gt _ (runsStartRatio_mul_sub_three_gt_of_pmin hK hp_lo hp_hi hq hN)
  have hN_symm : 3 + Nat.ceil ((K : ℝ) * 6 * Real.logb 2 (2 / pMin (1 - q) (1 - p))) ≤ N := by
    rwa [← pMin_symm p q]
  have hp_lo_symm : 2 / (K : ℝ) ≤ 1 - q := by
    rw [hq]; linarith only [hp_hi, show 2 / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) by ring]
  have hp_hi_symm : 1 - q ≤ 1 - 1 / (K : ℝ) := by
    rw [hq]; linarith only [hp_lo, show 2 / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) by ring]
  have hq_symm : 1 - p = (1 - q) - 1 / (K : ℝ) := by rw [hq]; ring
  have h3_lt_symm : 3 < (1 - runsStartRatio p q) * ((N : ℝ) - 3) := by
    rw [runsStartRatio_symm hp₀ hp₁ hq₀ hq₁]
    exact h3_lt_of_gt _
      (runsStartRatio_mul_sub_three_gt_of_pmin hK hp_lo_symm hp_hi_symm hq_symm hN_symm)
  have hpart : runsStartRatio p q * ((N : ℝ) - 3) + (1 - runsStartRatio p q) * ((N : ℝ) - 3) =
      (N : ℝ) - 3 := by ring
  have hN_ge9 : 9 ≤ N := by
    exact_mod_cast (show (9 : ℝ) ≤ (N : ℝ) by linarith only [h3_lt, h3_lt_symm, hpart])
  have hN4 : 4 ≤ N := by omega
  obtain ⟨⟨hs_lo, hs_hi⟩, hratio1_le, hratio2_le⟩ :=
    runs_ratio_exp_bounds hK hp_lo hp_hi hq hN_ge9 h3_lt h3_lt_symm
  have hs_lo' : 2 ≤ s := by omega
  have hs_hi' : s ≤ N - 1 := by omega
  have hNs1_pos : 1 ≤ N - s - 1 := by omega
  have hs2_pos : 1 ≤ s - 2 := by omega
  have hhalf_le_two :
      (1 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ≤
      (2 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right one_le_two hpmin_pos.le)
      (Real.rpow_nonneg zero_le_two _)
  have hL_p : runsExitLeftProb N s p ≤
      (2 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
    rw [runsExitLeftProb_def]
    have h1 := one_sub_div_le_inv
      (by linarith only [pow_nonneg hp₀.le (N - s)] : 1 - p ^ (N - s) ≤ 1)
      (pow_lt_one₀ hp₀.le hp₁ (Nat.ne_of_gt hNs1_pos))
      (div_pos (pow_pos hp₀ (N - s - 1)) (pow_pos h1p (s - 2)))
    rw [one_div_div] at h1
    exact h1.trans (hratio1_le.trans hhalf_le_two)
  have hR_q : runsExitRightProb N s q ≤
      (2 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) := by
    rw [runsExitRightProb_def]
    have h1 := one_sub_div_le_inv
      (by linarith only [pow_nonneg h1q.le (s - 1)] : 1 - (1 - q) ^ (s - 1) ≤ 1)
      (pow_lt_one₀ h1q.le (by linarith only [hq₀] : 1 - q < 1) (Nat.ne_of_gt hs2_pos))
      (div_pos (pow_pos h1q (s - 2)) (pow_pos hq₀ (N - s - 1)))
    rw [one_div_div] at h1
    exact h1.trans (hratio2_le.trans hhalf_le_two)
  have hrpow_rep :
      (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ≤
      (2 : ℝ) ^ (-closeHypRepairedExponent K p * ((N : ℝ) - 3)) := by
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have hr := errorExponent_div_log_two_ge hK hp_lo hp_hi hq
    have hN3_nn : (0 : ℝ) ≤ (N : ℝ) - 3 := by
      have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge9
      linarith only [h9]
    nlinarith only [hr, hN3_nn]
  have hrep_le :
      (2 / pMin p q) * (2 : ℝ) ^ (-(errorExponent p q / Real.log 2) * ((N : ℝ) - 3)) ≤
      (2 / pMin p q) * (2 : ℝ) ^ (-closeHypRepairedExponent K p * ((N : ℝ) - 3)) :=
    mul_le_mul_of_nonneg_left hrpow_rep (by positivity)
  have hL_p_rep : runsExitLeftProb N s p ≤
      (2 / pMin p q) * (2 : ℝ) ^ (-closeHypRepairedExponent K p * ((N : ℝ) - 3)) :=
    hL_p.trans hrep_le
  have hR_q_rep : runsExitRightProb N s q ≤
      (2 / pMin p q) * (2 : ℝ) ^ (-closeHypRepairedExponent K p * ((N : ℝ) - 3)) :=
    hR_q.trans hrep_le
  refine ⟨⟨hN4, hs_lo, hs_hi⟩, ⟨hL_p, hR_q⟩, ⟨hL_p_rep, hR_q_rep⟩, fun θ hθ ↦ ?_⟩
  refine ⟨fun hpθ ↦ ?_, fun hθq ↦ ?_⟩
  · have hmono := runsExitLeftProb_antitone hN4 hs_lo' hs_hi' hp₀ hpθ hθ.2
    exact ⟨hmono.trans hL_p, hmono.trans hL_p_rep⟩
  · have hmono := runsExitRightProb_monotone hN4 hs_lo' hs_hi' hθ.1 hθq hq₁
    exact ⟨hmono.trans hR_q, hmono.trans hR_q_rep⟩

end Papers.arxiv_2206_09390
