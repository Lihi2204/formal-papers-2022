module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiumin Ren, Wei Zhang, "Averages of
   exponential twists of the von Mangoldt function", arXiv:2203.12168,
   https://arxiv.org/abs/2203.12168, DOI: https://doi.org/10.1017/S0004972722000430. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.ZeroDensity
public import Papers.arxiv_2203_12168.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Papers.arxiv_2203_12168.ExplicitDecomposition
import Papers.arxiv_2203_12168.ZeroDensitySums

/-!
# Sub-Exponential Cancellation in Vinogradov's Exponential Twist Sum

This module assembles the explicit-formula oscillatory decomposition (`ExplicitDecomposition`) and
the zero-density / Korobov–Vinogradov saving bounds (`ZeroDensitySums`) to establish the main
results of Ren and Zhang (`arXiv:2203.12168v1`). All declarations in this module—including
Theorem 1.1, Theorem 1.2 under the explicit logarithmic Density Hypothesis
(`exists_vinogradovTwistSum_le_of_logDensityHypothesis`), the conditional `RiemannHypothesis`
corollary (`exists_vinogradovTwistSum_le_lt_half_of_rh`), and the non-vacuity and sharpness
theorems—are proved under standard Lean axioms only:

- **Unified zero-density twist bound** (`exists_vinogradovTwistSum_le_of_hasZeroDensityBound`):
  for any $2 \le A \le 12 / 5$ and $B > 0$ satisfying `RiemannZeta.HasZeroDensityBound A B`, there
  exists an absolute constant $c_0 > 0$ such that for all $\alpha \neq 0$, $0 < \theta < 1 / A$,
  and $\varepsilon > 0$,
  $$\|S(k, x, \theta)\| \ll_{\alpha, \theta, \varepsilon}
    k^{-1/2} x^{1 - \theta/2} \exp\bigl(-c_0 (\log x)^{1/3 - \varepsilon}\bigr)$$
  across all $x \ge 2$ and $1 \le k < x^{1/A - \theta - \varepsilon}$.
- **Sharper Korobov–Vinogradov saving** (`exists_vinogradovTwistSum_le_korobov`): unconditional
  refinement with $\exp\bigl(-c_0 (\log x)^{1/3} (\log \log x)^{-1/3}\bigr)$ decay for $x \ge 3$
  and $0 < \theta < 5 / 12$.
- **Unconditional main theorem** (`exists_vinogradovTwistSum_le`): specialization to Huxley's
  unconditional $A = 12 / 5$ zero-density estimate (`0 < θ < 5 / 12`,
  `1 ≤ k < x ^ (5 / 12 - θ - ε)`).
- **Conditional Density-Hypothesis and Riemann-Hypothesis bounds**
  (`exists_vinogradovTwistSum_le_of_logDensityHypothesis`,
  `exists_vinogradovTwistSum_le_lt_half_of_rh`): extension to `0 < θ < 1 / 2` and
  `1 ≤ k < x ^ (1 / 2 - θ - ε)` under explicit `RiemannZeta.LogDensityHypothesis` (Theorem 1.2)
  and under explicit `(hRH : RiemannHypothesis)`.
- **Intended-domain joint non-vacuity and parameter sharpness**
  (`admissible_params_witness`, `not_exists_vinogradovTwistSum_zero_alpha_le`,
  `not_exists_vinogradovTwistSum_zero_theta_le`): simultaneous inhabitation of all hypotheses on
  genuine dyadic sums (including the extended $\theta \in [5 / 12, 1 / 2)$ regime) and refutations
  at $\alpha = 0$ and $\theta = 0$ via the Prime Number Theorem for `Chebyshev.psi`.

## Main declarations

- `Papers.arxiv_2203_12168.exists_vinogradovTwistSum_le_of_hasZeroDensityBound`: unified
  sub-exponential twist bound under `RiemannZeta.HasZeroDensityBound A B` ($2 \le A \le 12 / 5$).
- `Papers.arxiv_2203_12168.exists_vinogradovTwistSum_le_korobov`: unconditional
  $(\log x)^{1/3} (\log \log x)^{-1/3}$ saving for $x \ge 3$ and $0 < \theta < 5 / 12$.
- `Papers.arxiv_2203_12168.exists_vinogradovTwistSum_le`: unconditional sub-exponential bound for
  $0 < \theta < 5 / 12$ and $1 \le k < x^{5/12 - \theta - \varepsilon}$ (Theorem 1.1).
- `Papers.arxiv_2203_12168.exists_vinogradovTwistSum_le_of_logDensityHypothesis`: conditional
  sub-exponential bound under `RiemannZeta.LogDensityHypothesis` for $0 < \theta < 1 / 2$ and
  $1 \le k < x^{1/2 - \theta - \varepsilon}$ (Theorem 1.2).
- `Papers.arxiv_2203_12168.exists_vinogradovTwistSum_le_lt_half_of_rh`: conditional companion
  under `(hRH : RiemannHypothesis)`.
- `Papers.arxiv_2203_12168.admissible_params_witness`,
  `Papers.arxiv_2203_12168.not_exists_vinogradovTwistSum_zero_alpha_le`,
  `Papers.arxiv_2203_12168.not_exists_vinogradovTwistSum_zero_theta_le`: joint non-vacuity and
  sharpness of $\alpha \neq 0$ and $\theta > 0$.

## Source correspondence

- `main.tex` (lines 105--111 and 296--304, Theorem 1.1):
  `exists_vinogradovTwistSum_le`, `exists_vinogradovTwistSum_le_korobov`.
- `main.tex` (lines 113--133, Eq. (1.3) and Theorem 1.2):
  `exists_vinogradovTwistSum_le_of_hasZeroDensityBound`,
  `exists_vinogradovTwistSum_le_of_logDensityHypothesis`,
  `exists_vinogradovTwistSum_le_lt_half_of_rh`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_2203_12168/ZeroDensitySums.lean`.
-/

public section

namespace Papers.arxiv_2203_12168

open Filter CircleMethod
open scoped Topology ArithmeticFunction

/-! ### Private assembly helpers for the main oscillatory, remainder, and compact terms -/

private lemma main_and_err_le_target_of_lt_rpow
    {A α θ x : ℝ} {k : ℕ} (hA_lo : 2 ≤ A)
    (hx : 2 ≤ x) (hk : 1 ≤ k) (hk_lt : (k : ℝ) < x ^ (1 / A - θ)) :
    (k : ℝ)⁻¹ * x ^ (1 - θ) ≤
      (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-(θ / 2)) ∧
    (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2 ≤
      (1 + |α|) * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2)) *
        (x ^ (-(1 / 4 : ℝ)) * (Real.log x) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1A_le : 1 / A ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hA_lo
  constructor
  · have hkr : (k : ℝ)⁻¹ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hk_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    have hxr : x ^ (1 - θ) = x ^ (1 - θ / 2) * x ^ (-(θ / 2)) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hk_half_le : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq
        (Real.rpow_zero _)
    calc (k : ℝ)⁻¹ * x ^ (1 - θ)
        = (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
            ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-(θ / 2))) := by rw [hkr, hxr]; ring
      _ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * (1 * x ^ (-(θ / 2))) := by
          gcongr
      _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-(θ / 2)) := by ring
  · have hk_xθ : (k : ℝ) * x ^ θ ≤ x ^ (1 / 2 : ℝ) := by
      calc (k : ℝ) * x ^ θ ≤ x ^ (1 / A - θ) * x ^ θ :=
            mul_le_mul_of_nonneg_right hk_lt.le (by positivity)
        _ = x ^ (1 / A) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 h1A_le
    have h1_le : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hlin : 1 + (k : ℝ) * |α| * x ^ θ ≤ (1 + |α|) * x ^ (1 / 2 : ℝ) := by
      have hmid : (k : ℝ) * |α| * x ^ θ = |α| * ((k : ℝ) * x ^ θ) := by ring
      rw [hmid]
      nlinarith [abs_nonneg α, mul_le_mul_of_nonneg_left hk_xθ (abs_nonneg α)]
    have hk_half : (k : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 4 - θ / 2) := by
      have h0 : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (x ^ (1 / A - θ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hk_pos.le hk_lt.le (by norm_num)
      rw [← Real.rpow_mul hx_pos.le] at h0
      exact h0.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hk_inv_one : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hx_half : x ^ (1 / 2 : ℝ) ≤
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-(1 / 4 : ℝ)) := by
      calc x ^ (1 / 2 : ℝ)
          = ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) := by
            rw [hk_inv_one, one_mul]
        _ ≤ ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 4 - θ / 2)) * x ^ (1 / 2 : ℝ) := by gcongr
        _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-(1 / 4 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hx_pos, mul_assoc, ← Real.rpow_add hx_pos]
            congr 2; ring
    calc (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2
        ≤ ((1 + |α|) * x ^ (1 / 2 : ℝ)) * (Real.log x) ^ 2 := by gcongr
      _ ≤ ((1 + |α|) * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-(1 / 4 : ℝ)))) *
            (Real.log x) ^ 2 := by gcongr
      _ = (1 + |α|) * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2)) *
            (x ^ (-(1 / 4 : ℝ)) * (Real.log x) ^ 2) := by ring

private lemma compact_two_three_bound (α θ ε c₀ : ℝ) (hc₀ : 0 ≤ c₀) (hθ1 : θ ≤ 1) :
    ∃ C_cmp : ℝ, 0 < C_cmp ∧ ∀ (x : ℝ) (k : ℕ),
      2 ≤ x → x ≤ 3 → 1 ≤ k → (k : ℝ) ≤ 3 →
      ‖vinogradovTwistSum α k x θ‖ ≤
        C_cmp * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
          Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  set M_psi : ℝ := (Real.log 4 + 4) * 6 + 1
  have hM_pos : 0 < M_psi := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp only [M_psi]; positivity
  set L_max : ℝ := max ((Real.log 2) ^ (1 / 3 - ε)) ((Real.log 3) ^ (1 / 3 - ε))
  set m_den : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-c₀ * L_max)
  have hm_pos : 0 < m_den := by positivity
  refine ⟨M_psi / m_den, div_pos hM_pos hm_pos, fun x k hx2 hx3 hk1 hk3 ↦ ?_⟩
  have hx_nn : 0 ≤ x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpsi_le : ‖vinogradovTwistSum α k x θ‖ ≤ M_psi := by
    have h1 := norm_vinogradovTwistSum_le_psi_two_mul α k hx_nn θ
    have h2 : Chebyshev.psi (2 * x) ≤ Chebyshev.psi 6 := Chebyshev.psi_mono (by linarith)
    have h3 : Chebyshev.psi 6 ≤ (Real.log 4 + 4) * 6 :=
      Chebyshev.psi_le_const_mul_self (by norm_num)
    dsimp only [M_psi]; linarith
  have hk_ge : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hk_pos hk3 (by norm_num)
  have hx_ge : (1 : ℝ) ≤ x ^ (1 - θ / 2) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := hlog2_pos.trans_le (Real.log_le_log (by norm_num) hx2)
  have hL_le : (Real.log x) ^ (1 / 3 - ε) ≤ L_max := by
    rcases le_total 0 (1 / 3 - ε) with hexp | hexp
    · exact (Real.rpow_le_rpow hlogx_pos.le
        (Real.log_le_log (by linarith) hx3) hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hlog2_pos
        (Real.log_le_log (by norm_num) hx2) hexp).trans (le_max_left _ _)
  have hexp_ge : Real.exp (-c₀ * L_max) ≤ Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hden_ge : m_den ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
      Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
    calc m_den = (3 : ℝ) ^ (-(1 / 2 : ℝ)) * 1 * Real.exp (-c₀ * L_max) := by
          dsimp only [m_den]; ring
      _ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
            Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
          gcongr
  calc ‖vinogradovTwistSum α k x θ‖
      ≤ M_psi := hpsi_le
    _ = (M_psi / m_den) * m_den := (div_mul_cancel₀ M_psi hm_pos.ne').symm
    _ ≤ (M_psi / m_den) * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
          Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε))) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
    _ = (M_psi / m_den) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
          Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by ring

private lemma exists_rpow_neg_mul_log_rpow_le_exp_korobov
    {δ M c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x →
      x ^ (-δ) * (Real.log x) ^ M ≤
        K * Real.exp (-c₀ * (Real.log x) ^ (1 / 3 : ℝ) /
          (Real.log (Real.log x)) ^ (1 / 3 : ℝ)) := by
  have hlog3_gt1 : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) hexp
  have hll3_pos : 0 < (Real.log (Real.log 3)) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos hlog3_gt1) _
  set c_lin : ℝ := c₀ / (Real.log (Real.log 3)) ^ (1 / 3 : ℝ)
  have hc_lin_pos : 0 < c_lin := div_pos hc₀ hll3_pos
  obtain ⟨K₀, hK₀, hb0⟩ := exists_rpow_neg_mul_log_rpow_le_exp_neg
    (δ := δ / 2) (M := M) (c₀ := 0) (ε := 1) (by positivity) zero_lt_one
  set U_max : ℝ := 2 * c_lin / δ + 1
  refine ⟨K₀ * Real.exp (c_lin * U_max), by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := ( zero_lt_one.trans hlog3_gt1 ).trans_le
    (Real.log_le_log (by norm_num) hx)
  set u : ℝ := (Real.log x) ^ (1 / 3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hL_pos _
  have hu_cube : u ^ (3 : ℕ) = Real.log x := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    norm_num
  have hcub_ineq : -(δ / 2) * Real.log x ≤ c_lin * U_max - c_lin * u := by
    rw [← hu_cube]
    rcases le_or_gt u U_max with hu_le | hu_gt
    · have hu3_nn : 0 ≤ u ^ (3 : ℕ) := by positivity
      nlinarith
    · have hu_ge1 : 1 ≤ u := by
        have : 0 ≤ 2 * c_lin / δ := by positivity
        dsimp only [U_max] at hu_gt; linarith
      have hdu : c_lin ≤ (δ / 2) * u := by
        have h1 : 2 * c_lin / δ < u := by dsimp only [U_max] at hu_gt; linarith
        rw [div_lt_iff₀ hδ] at h1
        linarith
      have hu2_ge1 : 1 ≤ u ^ (2 : ℕ) := by nlinarith
      have hdom : c_lin * u ≤ (δ / 2) * u ^ (3 : ℕ) := by
        calc c_lin * u ≤ ((δ / 2) * u) * u := mul_le_mul_of_nonneg_right hdu hu_pos.le
          _ = (δ / 2) * u * (u * 1) := by ring
          _ ≤ (δ / 2) * u * u ^ (2 : ℕ) := by
                have : u * 1 ≤ u ^ (2 : ℕ) := by nlinarith
                exact mul_le_mul_of_nonneg_left this (by positivity)
          _ = (δ / 2) * u ^ (3 : ℕ) := by ring
      have hU_nn : 0 ≤ c_lin * U_max := by dsimp only [U_max]; positivity
      linarith
  have hx_half : x ^ (-(δ / 2)) ≤ Real.exp (c_lin * U_max) * Real.exp (-c_lin * u) := by
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_kv : Real.exp (-c_lin * u) ≤
      Real.exp (-c₀ * (Real.log x) ^ (1 / 3 : ℝ) / (Real.log (Real.log x)) ^ (1 / 3 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hlog3_le : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hll_le : (Real.log (Real.log 3)) ^ (1 / 3 : ℝ) ≤
        (Real.log (Real.log x)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (Real.log_pos hlog3_gt1).le
        (Real.log_le_log (by linarith) hlog3_le) (by norm_num)
    have hdiv : c₀ * u / (Real.log (Real.log x)) ^ (1 / 3 : ℝ) ≤ c_lin * u :=
      (div_le_div_of_nonneg_left (mul_nonneg hc₀.le hu_pos.le) hll3_pos hll_le).trans_eq
        (by dsimp only [c_lin]; ring)
    have hrew : -c₀ * u / (Real.log (Real.log x)) ^ (1 / 3 : ℝ) =
        -(c₀ * u / (Real.log (Real.log x)) ^ (1 / 3 : ℝ)) := by ring
    dsimp only [u] at hrew hdiv
    linarith
  have hb0' := hb0 x (by linarith)
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hb0'
  have hsplit : x ^ (-δ) = x ^ (-(δ / 2)) * x ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  calc x ^ (-δ) * (Real.log x) ^ M
      = x ^ (-(δ / 2)) * (x ^ (-(δ / 2)) * (Real.log x) ^ M) := by rw [hsplit]; ring
    _ ≤ (Real.exp (c_lin * U_max) * Real.exp (-c_lin * u)) * K₀ :=
        mul_le_mul hx_half hb0'
          (mul_nonneg (by positivity) (Real.rpow_nonneg hL_pos.le _)) (by positivity)
    _ ≤ (Real.exp (c_lin * U_max) *
          Real.exp (-c₀ * (Real.log x) ^ (1 / 3 : ℝ) /
            (Real.log (Real.log x)) ^ (1 / 3 : ℝ))) * K₀ := by gcongr
    _ = K₀ * Real.exp (c_lin * U_max) *
          Real.exp (-c₀ * (Real.log x) ^ (1 / 3 : ℝ) /
            (Real.log (Real.log x)) ^ (1 / 3 : ℝ)) := by ring

/-! ### Main theorems: unified zero-density bound, Theorem 1.1, and Theorem 1.2 -/

/-- Unified sub-exponential bound for Vinogradov's exponential twist sum under a two-parameter
zero-density estimate `RiemannZeta.HasZeroDensityBound A B` with $2 \le A \le 12 / 5$ and $B > 0$:
there exists an absolute constant $c_0 > 0$ such that for all $\alpha \neq 0$, $0 < \theta < 1 / A$,
and $\varepsilon > 0$, there exists $C > 0$ such that for all $x \ge 2$ and
$1 \le k < x^{1/A - \theta - \varepsilon}$,
$$\|S(k, x, \theta)\| \le C\,k^{-1/2} x^{1 - \theta/2}
  \exp\bigl(-c_0 (\log x)^{1/3 - \varepsilon}\bigr).$$
Proved under standard Lean axioms. -/
theorem exists_vinogradovTwistSum_le_of_hasZeroDensityBound
    {A B : ℝ} (hA_lo : 2 ≤ A) (hA_hi : A ≤ 12 / 5)
    (hB : 0 < B) (hZD : RiemannZeta.HasZeroDensityBound A B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (α θ ε : ℝ),
      α ≠ 0 → 0 < θ → θ < 1 / A → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
        2 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (1 / A - θ - ε) →
        ‖vinogradovTwistSum α k x θ‖ ≤
          C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
            Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  refine ⟨1, zero_lt_one, fun α θ ε hα hθ0 hθA hε ↦ ?_⟩
  have h1A_half : 1 / A ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hA_lo
  have hθ1 : θ < 1 := by linarith
  obtain ⟨C_dec, hC_dec, hdec⟩ := exists_norm_vinogradovTwistSum_le_main_add_zeroSums hα hθ0 hθ1
  obtain ⟨C_z, hC_z, hz⟩ :=
    exists_zeroSums_le_subexp_of_hasZeroDensityBound hA_lo hA_hi hB hZD hα hθ0 hε 1
  obtain ⟨K₁, hK₁, hdom₁⟩ :=
    exists_rpow_neg_mul_log_rpow_le_exp_neg (δ := θ / 2) (M := 0) (c₀ := 1) (by positivity) hε
  obtain ⟨K₂, hK₂, hdom₂⟩ :=
    exists_rpow_neg_mul_log_rpow_le_exp_neg (δ := 1 / 4) (M := 2) (c₀ := 1) (by norm_num) hε
  obtain ⟨C_cmp, hC_cmp, hcmp⟩ := compact_two_three_bound α θ ε 1 zero_le_one hθ1.le
  set C_big : ℝ := C_dec * (K₁ + (1 + |α|) * K₂ + C_z)
  refine ⟨max C_cmp C_big, lt_max_of_lt_left hC_cmp, fun x k hx2 hk1 hk_lt ↦ ?_⟩
  rcases lt_or_ge x 3 with hxlt3 | hxge3
  · have hk3 : (k : ℝ) ≤ 3 := by
      have hx1 : 1 ≤ x := by linarith
      have h1 : x ^ (1 / A - θ - ε) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      rw [Real.rpow_one] at h1
      linarith
    exact (hcmp x k hx2 hxlt3.le hk1 hk3).trans (by
      have hle : C_cmp ≤ max C_cmp C_big := le_max_left _ _
      gcongr)
  · have hk_lt' : (k : ℝ) < x ^ (1 / A - θ) :=
      hk_lt.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    obtain ⟨hm, he⟩ := main_and_err_le_target_of_lt_rpow hA_lo hx2 hk1 hk_lt'
    set P : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2)
    set E : ℝ := Real.exp (-1 * (Real.log x) ^ (1 / 3 - ε))
    have hP_nn : 0 ≤ P := by positivity
    have hm' : (k : ℝ)⁻¹ * x ^ (1 - θ) ≤ K₁ * P * E := by
      have hd := hdom₁ x hx2
      rw [Real.rpow_zero, mul_one] at hd
      calc (k : ℝ)⁻¹ * x ^ (1 - θ) ≤ P * x ^ (-(θ / 2)) := hm
        _ ≤ P * (K₁ * E) := mul_le_mul_of_nonneg_left hd hP_nn
        _ = K₁ * P * E := by ring
    have he' : (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2 ≤ (1 + |α|) * K₂ * P * E := by
      have hd := hdom₂ x hx2
      rw [Real.rpow_two] at hd
      calc (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2
          ≤ (1 + |α|) * P * (x ^ (-(1 / 4 : ℝ)) * (Real.log x) ^ 2) := he
        _ ≤ (1 + |α|) * P * (K₂ * E) :=
            mul_le_mul_of_nonneg_left hd (mul_nonneg (by positivity) hP_nn)
        _ = (1 + |α|) * K₂ * P * E := by ring
    have hz' := hz x k hxge3 hk1 hk_lt
    have hdec' := hdec x k hx2 hk1
    simp only [zeroCutoff_apply] at hdec'
    have htot : (k : ℝ)⁻¹ * x ^ (1 - θ) +
        (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2 +
        (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
          (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
              (fun ρ ↦ |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im|),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
        (K₁ + (1 + |α|) * K₂ + C_z) * P * E := by
      have hz'' : (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
          (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
              (fun ρ ↦ |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im|),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤ C_z * P * E := by
        simpa only [P, E, mul_assoc] using hz'
      linarith
    calc ‖vinogradovTwistSum α k x θ‖
        ≤ C_dec * ((K₁ + (1 + |α|) * K₂ + C_z) * P * E) :=
          hdec'.trans (mul_le_mul_of_nonneg_left htot hC_dec.le)
      _ = C_big * P * E := by dsimp only [C_big]; ring
      _ ≤ max C_cmp C_big * P * E := by
          have hE_nn : 0 ≤ E := (Real.exp_pos _).le
          have hle : C_big ≤ max C_cmp C_big := le_max_right _ _
          gcongr
      _ = max C_cmp C_big * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * E := by
          dsimp only [P]; ring

/-- Sharper Korobov–Vinogradov sub-exponential saving for Vinogradov's exponential twist sum: for
$\alpha \neq 0$, $0 < \theta < 5 / 12$, and $\varepsilon > 0$, there exist $c_0 > 0$ and $C > 0$
such that for all $x \ge 3$ and $1 \le k < x^{5/12 - \theta - \varepsilon}$,
$$\|S(k, x, \theta)\| \le C\,k^{-1/2} x^{1 - \theta/2}
  \exp\Bigl(-c_0 (\log x)^{1/3} (\log \log x)^{-1/3}\Bigr).$$
Proved under standard Lean axioms. -/
theorem exists_vinogradovTwistSum_le_korobov
    {α θ ε : ℝ} (hα : α ≠ 0) (hθ0 : 0 < θ) (hθ : θ < 5 / 12) (hε : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
      3 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (5 / 12 - θ - ε) →
      ‖vinogradovTwistSum α k x θ‖ ≤
        C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
          Real.exp (-c₀ * (Real.log x) ^ (1 / 3 : ℝ) /
            (Real.log (Real.log x)) ^ (1 / 3 : ℝ)) := by
  obtain ⟨B, hB, hZD⟩ := RiemannZeta.exists_hasZeroDensityBound_twelve_fifths
  have hθ1 : θ < 1 := by linarith
  obtain ⟨C_dec, hC_dec, hdec⟩ := exists_norm_vinogradovTwistSum_le_main_add_zeroSums hα hθ0 hθ1
  obtain ⟨c₀, hc₀, C_z, hC_z, hz⟩ := exists_zeroSums_le_korobov_of_hasZeroDensityBound
    (by norm_num : (2 : ℝ) ≤ 12 / 5) le_rfl hB hZD hα hθ0 hε
  obtain ⟨K₁, hK₁, hdom₁⟩ :=
    exists_rpow_neg_mul_log_rpow_le_exp_korobov (δ := θ / 2) (M := 0) (by positivity) hc₀
  obtain ⟨K₂, hK₂, hdom₂⟩ :=
    exists_rpow_neg_mul_log_rpow_le_exp_korobov (δ := 1 / 4) (M := 2) (by norm_num) hc₀
  refine ⟨c₀, hc₀, C_dec * (K₁ + (1 + |α|) * K₂ + C_z), by positivity,
    fun x k hx3 hk1 hk_lt ↦ ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have hk_ltA : (k : ℝ) < x ^ (1 / (12 / 5 : ℝ) - θ - ε) := by
    simpa only [show 1 / (12 / 5 : ℝ) = 5 / 12 by norm_num] using hk_lt
  have hk_lt' : (k : ℝ) < x ^ (1 / (12 / 5 : ℝ) - θ) :=
    hk_ltA.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  obtain ⟨hm, he⟩ :=
    main_and_err_le_target_of_lt_rpow (by norm_num : (2 : ℝ) ≤ 12 / 5) hx2 hk1 hk_lt'
  set P : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2)
  set E_kv : ℝ :=
    Real.exp (-c₀ * (Real.log x) ^ (1 / 3 : ℝ) / (Real.log (Real.log x)) ^ (1 / 3 : ℝ))
  have hP_nn : 0 ≤ P := by positivity
  have hm' : (k : ℝ)⁻¹ * x ^ (1 - θ) ≤ K₁ * P * E_kv := by
    have hd := hdom₁ x hx3
    rw [Real.rpow_zero, mul_one] at hd
    calc (k : ℝ)⁻¹ * x ^ (1 - θ) ≤ P * x ^ (-(θ / 2)) := hm
      _ ≤ P * (K₁ * E_kv) := mul_le_mul_of_nonneg_left hd hP_nn
      _ = K₁ * P * E_kv := by ring
  have he' : (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2 ≤ (1 + |α|) * K₂ * P * E_kv := by
    have hd := hdom₂ x hx3
    rw [Real.rpow_two] at hd
    calc (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2
        ≤ (1 + |α|) * P * (x ^ (-(1 / 4 : ℝ)) * (Real.log x) ^ 2) := he
      _ ≤ (1 + |α|) * P * (K₂ * E_kv) :=
          mul_le_mul_of_nonneg_left hd (mul_nonneg (by positivity) hP_nn)
      _ = (1 + |α|) * K₂ * P * E_kv := by ring
  have hz' := hz x k hx3 hk1 hk_ltA
  have hdec' := hdec x k hx2 hk1
  simp only [zeroCutoff_apply] at hdec'
  have htot : (k : ℝ)⁻¹ * x ^ (1 - θ) +
      (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2 +
      (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
          (fun ρ ↦ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im|),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
      (K₁ + (1 + |α|) * K₂ + C_z) * P * E_kv := by
    have hz'' : (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
          (fun ρ ↦ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im|),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤ C_z * P * E_kv := by
      simpa only [P, E_kv, mul_assoc] using hz'
    linarith
  calc ‖vinogradovTwistSum α k x θ‖
      ≤ C_dec * ((K₁ + (1 + |α|) * K₂ + C_z) * P * E_kv) :=
        hdec'.trans (mul_le_mul_of_nonneg_left htot hC_dec.le)
    _ = C_dec * (K₁ + (1 + |α|) * K₂ + C_z) *
          (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * E_kv := by
        dsimp only [P]; ring

/-- Unconditional sub-exponential bound for Vinogradov's exponential twist sum: there exists an
absolute constant $c_0 > 0$ such that for all $\alpha \neq 0$, $0 < \theta < 5 / 12$, and
$\varepsilon > 0$, there exists $C > 0$ such that for all $x \ge 2$ and
$1 \le k < x^{5/12 - \theta - \varepsilon}$,
$$\|S(k, x, \theta)\| \le C\,k^{-1/2} x^{1 - \theta/2}
  \exp\bigl(-c_0 (\log x)^{1/3 - \varepsilon}\bigr).$$
Proved unconditionally under standard Lean axioms. -/
theorem exists_vinogradovTwistSum_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (α θ ε : ℝ),
      α ≠ 0 → 0 < θ → θ < 5 / 12 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
        2 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (5 / 12 - θ - ε) →
        ‖vinogradovTwistSum α k x θ‖ ≤
          C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
            Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  obtain ⟨B, hB, hZD⟩ := RiemannZeta.exists_hasZeroDensityBound_twelve_fifths
  obtain ⟨c₀, hc₀, hmain⟩ := exists_vinogradovTwistSum_le_of_hasZeroDensityBound
    (by norm_num : (2 : ℝ) ≤ 12 / 5) le_rfl hB hZD
  refine ⟨c₀, hc₀, fun α θ ε hα hθ0 hθ hε ↦ ?_⟩
  have h512 : 1 / (12 / 5 : ℝ) = 5 / 12 := by norm_num
  simpa only [h512] using hmain α θ ε hα hθ0 (by linarith) hε

/-- Conditional sub-exponential bound for Vinogradov's exponential twist sum under the logarithmic
Density Hypothesis `RiemannZeta.LogDensityHypothesis`: there exists an absolute constant $c_0 > 0$
such that for all $\alpha \neq 0$, $0 < \theta < 1 / 2$, and $\varepsilon > 0$, there exists
$C > 0$ such that for all $x \ge 2$ and $1 \le k < x^{1/2 - \theta - \varepsilon}$,
$$\|S(k, x, \theta)\| \le C\,k^{-1/2} x^{1 - \theta/2}
  \exp\bigl(-c_0 (\log x)^{1/3 - \varepsilon}\bigr).$$
Proved under standard Lean axioms. -/
theorem exists_vinogradovTwistSum_le_of_logDensityHypothesis
    (hZD : RiemannZeta.LogDensityHypothesis) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (α θ ε : ℝ),
      α ≠ 0 → 0 < θ → θ < 1 / 2 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
        2 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (1 / 2 - θ - ε) →
        ‖vinogradovTwistSum α k x θ‖ ≤
          C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
            Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  obtain ⟨B, hB, hZD₂⟩ := hZD
  exact exists_vinogradovTwistSum_le_of_hasZeroDensityBound le_rfl (by norm_num) hB hZD₂

/-- Conditional companion under `RiemannHypothesis`: the extended sub-exponential twist bound on
$0 < \theta < 1 / 2$ and $1 \le k < x^{1/2 - \theta - \varepsilon}$ holds whenever
`RiemannHypothesis` holds. Proved under standard Lean axioms. -/
theorem exists_vinogradovTwistSum_le_lt_half_of_rh
    (hRH : RiemannHypothesis) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (α θ ε : ℝ),
      α ≠ 0 → 0 < θ → θ < 1 / 2 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
        2 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (1 / 2 - θ - ε) →
        ‖vinogradovTwistSum α k x θ‖ ≤
          C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
            Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) :=
  exists_vinogradovTwistSum_le_of_logDensityHypothesis
    (RiemannZeta.logDensityHypothesis_of_riemannHypothesis hRH)

/-! ### Joint non-vacuity and parameter sharpness -/

/-- Joint intended-domain non-vacuity witness:
1. At $\alpha = 1$, $\theta = 1 / 4 \in (0, 5 / 12)$, $\varepsilon = 1 / 12 > 0$, $(x, k) = (2, 1)$
   satisfies all hypotheses of `exists_vinogradovTwistSum_le` with nonvanishing twist sum
   `vinogradovTwistSum 1 1 2 (1 / 4) ≠ 0`, and every $x \ge 2^{24}$ satisfies all hypotheses with
   nontrivial integer multiple $k = 2$.
2. At $\theta = 5 / 12 \in [5 / 12, 1 / 2)$ (strictly beyond the unconditional $\theta < 5 / 12$
   threshold) and $\varepsilon = 1 / 24 > 0$, every $x \ge 2^{48}$ satisfies the extended
   parameter hypotheses of `exists_vinogradovTwistSum_le_of_logDensityHypothesis` with $k = 2$. -/
theorem admissible_params_witness :
    ((1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 5 / 12 ∧ (0 : ℝ) < 1 / 12 ∧
      ((1 : ℝ) < (2 : ℝ) ^ ((5 / 12 : ℝ) - 1 / 4 - 1 / 12) ∧
        vinogradovTwistSum 1 1 2 (1 / 4) ≠ 0) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (24 : ℕ) ≤ x →
        2 ≤ x ∧ (2 : ℝ) < x ^ ((5 / 12 : ℝ) - 1 / 4 - 1 / 12)) ∧
    ((5 / 12 : ℝ) ≤ 5 / 12 ∧ (5 / 12 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 24 ∧
      ∀ x : ℝ, (2 : ℝ) ^ (48 : ℕ) ≤ x →
        2 ≤ x ∧ (2 : ℝ) < x ^ ((1 / 2 : ℝ) - 5 / 12 - 1 / 24)) := by
  refine ⟨⟨one_ne_zero, by norm_num, by norm_num, by norm_num, ⟨?_,
    vinogradovTwistSum_two_ne_zero 1 1 (1 / 4)⟩, fun x hx ↦ ?_⟩,
    ⟨le_rfl, by norm_num, by norm_num, fun x hx ↦ ?_⟩⟩
  · exact Real.one_lt_rpow one_lt_two (by norm_num)
  · refine ⟨by norm_num at hx; linarith, ?_⟩
    have hpow : ((2 : ℝ) ^ (24 : ℕ)) ^ ((5 / 12 : ℝ) - 1 / 4 - 1 / 12) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    have hle : ((2 : ℝ) ^ (24 : ℕ)) ^ ((5 / 12 : ℝ) - 1 / 4 - 1 / 12) ≤
        x ^ ((5 / 12 : ℝ) - 1 / 4 - 1 / 12) :=
      Real.rpow_le_rpow (by positivity) hx (by norm_num)
    linarith
  · refine ⟨by norm_num at hx; linarith, ?_⟩
    have hpow : ((2 : ℝ) ^ (48 : ℕ)) ^ ((1 / 2 : ℝ) - 5 / 12 - 1 / 24) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    have hle : ((2 : ℝ) ^ (48 : ℕ)) ^ ((1 / 2 : ℝ) - 5 / 12 - 1 / 24) ≤
        x ^ ((1 / 2 : ℝ) - 5 / 12 - 1 / 24) :=
      Real.rpow_le_rpow (by positivity) hx (by norm_num)
    linarith

private lemma eventually_half_mul_le_psi_two_mul_sub_psi :
    ∀ᶠ x : ℝ in atTop, x / 2 ≤ Chebyshev.psi (2 * x) - Chebyshev.psi x := by
  have h1 : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) :=
    Chebyshev.tendsto_psi_div_self_atTop
  have h2 : Tendsto (fun x : ℝ ↦ Chebyshev.psi (2 * x) / (2 * x)) atTop (𝓝 1) :=
    h1.comp (tendsto_id.const_mul_atTop zero_lt_two)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 5 / 4)),
    h2.eventually (lt_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))] with x hx hlo hhi
  have hpsi1 : Chebyshev.psi x < 5 / 4 * x := (div_lt_iff₀ hx).mp hlo
  have hpsi2 : 7 / 4 * x < Chebyshev.psi (2 * x) := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * x)).mp hhi
    linarith
  linarith

/-- Sharpness of the standing assumption $\alpha \neq 0$: at $\alpha = 0$, for every $c_0 \ge 0$,
$0 < \theta < 5 / 12$, and $0 < \varepsilon < 5 / 12 - \theta$, the sub-exponential bound fails
because $S(1, x, \theta) = \psi(2x) - \psi(x) \sim x$ grows linearly by the Prime Number Theorem.
Proved under standard Lean axioms. -/
theorem not_exists_vinogradovTwistSum_zero_alpha_le
    {c₀ θ ε : ℝ} (hc₀ : 0 ≤ c₀) (hθ0 : 0 < θ) (hε_hi : θ + ε < 5 / 12) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
        2 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (5 / 12 - θ - ε) →
        ‖vinogradovTwistSum 0 k x θ‖ ≤
          C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
            Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  rintro ⟨C, hC, hbd⟩
  have hpow_top : Tendsto (fun x : ℝ ↦ x ^ (θ / 2)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hev : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ 2 * C + 1 ≤ x ^ (θ / 2) ∧ x / 2 ≤ Chebyshev.psi (2 * x) - Chebyshev.psi x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hpow_top.eventually_ge_atTop (2 * C + 1),
      eventually_half_mul_le_psi_two_mul_sub_psi] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨x, hx2, hx_pow, hpsi⟩ := hev.exists
  have hx_pos : 0 < x := by linarith
  have hk_lt : ((1 : ℕ) : ℝ) < x ^ (5 / 12 - θ - ε) := by
    rw [Nat.cast_one]
    exact Real.one_lt_rpow (by linarith) (by linarith)
  have hub := hbd x 1 hx2 le_rfl hk_lt
  rw [vinogradovTwistSum_zero_alpha 1 hx_pos.le θ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), Nat.cast_one, Real.one_rpow, mul_one] at hub
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hexp_le1 : Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ c₀ * (Real.log x) ^ (1 / 3 - ε) :=
      mul_nonneg hc₀ (Real.rpow_nonneg hlog_pos.le _)
    linarith
  have hub' : Chebyshev.psi (2 * x) - Chebyshev.psi x ≤ C * x ^ (1 - θ / 2) :=
    hub.trans ((mul_le_mul_of_nonneg_left hexp_le1 (by positivity)).trans_eq (mul_one _))
  have hx_split : x = x ^ (1 - θ / 2) * x ^ (θ / 2) := by
    rw [← Real.rpow_add hx_pos]; norm_num
  have hcontra : (2 * C + 1) * x ^ (1 - θ / 2) ≤ 2 * C * x ^ (1 - θ / 2) := by
    have hpos : 0 < x ^ (1 - θ / 2) := Real.rpow_pos_of_pos hx_pos _
    have hmul := mul_le_mul_of_nonneg_right hx_pow hpos.le
    nlinarith [hpsi, hub', hx_split]
  have hpos : 0 < x ^ (1 - θ / 2) := Real.rpow_pos_of_pos hx_pos _
  nlinarith

/-- Sharpness of the positivity assumption $\theta > 0$: at $\theta = 0$ and $\alpha = 1$, for
every $c_0 > 0$ and $0 < \varepsilon < 1 / 3$, no constant $C > 0$ satisfies the sub-exponential
saving bound because $e(n^0) = e(1) = 1$ forces $S(1, x, 0) = \psi(2x) - \psi(x) \sim x$. Proved
under standard Lean axioms. -/
theorem not_exists_vinogradovTwistSum_zero_theta_le
    {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε0 : 0 < ε) (hε_hi : ε < 1 / 3) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
        2 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (5 / 12 - ε) →
        ‖vinogradovTwistSum 1 k x 0‖ ≤
          C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x *
            Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  rintro ⟨C, hC, hbd⟩
  have hexp_pos : 0 < 1 / 3 - ε := by linarith
  have hlog_rpow_top : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / 3 - ε)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp Real.tendsto_log_atTop
  set M_target : ℝ := (Real.log (2 * C + 1) + 1) / c₀
  have hev : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ M_target ≤ (Real.log x) ^ (1 / 3 - ε) ∧
      x / 2 ≤ Chebyshev.psi (2 * x) - Chebyshev.psi x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hlog_rpow_top.eventually_ge_atTop M_target,
      eventually_half_mul_le_psi_two_mul_sub_psi] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨x, hx2, hL_big, hpsi⟩ := hev.exists
  have hx_pos : 0 < x := by linarith
  have hk_lt : ((1 : ℕ) : ℝ) < x ^ (5 / 12 - ε) := by
    rw [Nat.cast_one]
    exact Real.one_lt_rpow (by linarith) (by linarith)
  have hub := hbd x 1 hx2 le_rfl hk_lt
  have heval :
      vinogradovTwistSum 1 1 x 0 = ((Chebyshev.psi (2 * x) - Chebyshev.psi x : ℝ) : ℂ) := by
    rw [← vinogradovTwistSum_zero_alpha 1 hx_pos.le 0]
    simp only [vinogradovTwistSum_def, Nat.cast_one, one_mul, Real.rpow_zero, zero_mul,
      stdExp_zero, stdExp_one]
  rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    Nat.cast_one, Real.one_rpow, mul_one] at hub
  have hcL : Real.log (2 * C + 1) + 1 ≤ c₀ * (Real.log x) ^ (1 / 3 - ε) := by
    have := mul_le_mul_of_nonneg_left hL_big hc₀.le
    dsimp only [M_target] at this
    rwa [mul_div_cancel₀ _ hc₀.ne'] at this
  have hexp_small : Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) < 1 / (2 * C + 1) := by
    have hlt : -c₀ * (Real.log x) ^ (1 / 3 - ε) < -Real.log (2 * C + 1) := by linarith
    calc Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε))
        < Real.exp (-Real.log (2 * C + 1)) := Real.exp_lt_exp.mpr hlt
      _ = (Real.exp (Real.log (2 * C + 1)))⁻¹ := Real.exp_neg _
      _ = 1 / (2 * C + 1) := by rw [Real.exp_log (by positivity), one_div]
  have hub' : x / 2 < C * x * (1 / (2 * C + 1)) :=
    lt_of_le_of_lt (hpsi.trans hub) (mul_lt_mul_of_pos_left hexp_small (by positivity))
  have hdiv : C * x * (1 / (2 * C + 1)) < x / 2 := by
    rw [show C * x * (1 / (2 * C + 1)) = (C / (2 * C + 1)) * x by ring,
      show x / 2 = (1 / 2 : ℝ) * x by ring]
    refine mul_lt_mul_of_pos_right ?_ hx_pos
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  linarith

end Papers.arxiv_2203_12168
