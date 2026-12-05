module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwei Liu, Yuxuan Zhang, "The E-Bayesian
   Estimation and its E-MSE of Lomax distribution under different loss functions",
   arXiv:2209.05356 (v1), https://arxiv.org/abs/2209.05356. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05356.EBayesianEstimation

/-!
# Ordering Theorems, Hyperparameter Monotonicity, and Real-Data Analysis

This module formalizes Sections 5, 6, and 7 of Kaiwei Liu and Yuxuan Zhang,
*The E-Bayesian Estimation and its E-MSE of Lomax distribution under different loss functions*
(`arXiv:2209.05356v1`). It proves the universal strict orderings
$\hat{\alpha}_{EB3} < \hat{\alpha}_{EB2} < \hat{\alpha}_{EB1}$ and
$\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB1}) < \mathrm{E\text{-}MSE}(\hat{\alpha}_{EB2}) <
\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB3})$ for all $n \ge 1$, $T > 0$, and $c > 0$, proves strict
antitonicity in $c > 0$ (Figures 3 and 4), and analyzes the 21-observation semiconductor minority
electron mobility dataset (`realData21`), including both the verified ordering for $c \ge 1/2$ and
a counterexample at $c = 3/10 > 1/4$ to the paper's stated $c > 0.25$ bound in Equation (6.5).

## Main declarations

* `Papers.arxiv_2209_05356.eBayesEstEL_lt_eBayesEstKL`, `eBayesEstKL_lt_eBayesEstSEL`: universal
  strict ordering $\hat{\alpha}_{EB3} < \hat{\alpha}_{EB2} < \hat{\alpha}_{EB1}$ (Eq. 6.6).
* `Papers.arxiv_2209_05356.eMSE_SEL_lt_eMSE_KL`, `eMSE_KL_lt_eMSE_EL`: universal strict
  ordering $\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB1}) < \mathrm{E\text{-}MSE}(\hat{\alpha}_{EB2}) <
  \mathrm{E\text{-}MSE}(\hat{\alpha}_{EB3})$ (Eqs. 5.2, 6.1–6.2, 7.1).
* `Papers.arxiv_2209_05356.strictAntiOn_eBayesEstSEL`, `strictAntiOn_eMSE_SEL`: strict decreasing
  dependence on $c \in (0, \infty)$ (Figures 3 and 4).
* `Papers.arxiv_2209_05356.realData21`, `realData21_stat_bounds`,
  `realData21_mle_gt_eBayesEstSEL`, `realData21_eBayesEstSEL_gt_mle_at_three_tenths`: real-data
  verification and boundary analysis (Section 6.1–6.2, Eqs. 6.4–6.6).

## Source correspondence

* `EBLS.tex`: Equations (5.2), (6.1)–(6.6), (7.1), and Figures 3–4.
-/

public section

noncomputable section

open MeasureTheory Real Set intervalIntegral
open scoped BigOperators

namespace Papers.arxiv_2209_05356

private theorem integral_add_const_zero_one (k : ℝ) :
    ∫ a in (0 : ℝ)..1, (a + k) = k + 1 / 2 := by
  have hderiv : ∀ a ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + k * t) (a + k) a := by
    intro a _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * a ^ 1) / 2) a :=
      ((hasDerivAt_pow 2 a).div_const 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ k * t) (k * 1) a := (hasDerivAt_id a).const_mul k
    convert h1.add h2 using 1
    ring
  have hint : IntervalIntegrable (fun a : ℝ ↦ a + k) volume 0 1 :=
    (continuous_id.add continuous_const).intervalIntegrable 0 1
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Universal strict ordering $\hat{\alpha}_{EB3} < \hat{\alpha}_{EB2}$ for all
$n \ge 1$, $T > 0$, and $c > 0$ (Eq. 6.6). -/
theorem eBayesEstEL_lt_eBayesEstKL {n : ℕ} (hn : 1 ≤ n) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eBayesEstEL n T c < eBayesEstKL n T c := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog : 0 < Real.log ((T + c) / T) := Real.log_pos ((one_lt_div hT).mpr (by linarith))
  have hpref : 0 < (1 / c) * Real.log ((T + c) / T) := mul_pos (one_div_pos.mpr hc) hlog
  have hrewrite : eBayesEstEL n T c =
      (1 / c) * Real.log ((T + c) / T) * ∫ a in (0 : ℝ)..1, (a + ((n : ℝ) - 1)) := by
    rw [eBayesEstEL_def, integral_add_const_zero_one ((n : ℝ) - 1)]
    field_simp [hc.ne']
    ring
  rw [hrewrite, eBayesEstKL_def]
  refine mul_lt_mul_of_pos_left ?_ hpref
  have hf : IntervalIntegrable (fun a : ℝ ↦ a + ((n : ℝ) - 1)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hg : IntervalIntegrable (fun a : ℝ ↦ Real.sqrt ((a + n) * (a + n - 1))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [← sub_pos, ← intervalIntegral.integral_sub hg hf]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.sub hf) (fun a ha ↦ ?_) zero_lt_one
  have hu1 : 0 < a + n - 1 := by linarith [ha.1]
  have hu : a + n - 1 < a + n := by linarith
  have hlt : a + ((n : ℝ) - 1) < Real.sqrt ((a + n) * (a + n - 1)) := by
    calc
      a + ((n : ℝ) - 1) = Real.sqrt ((a + n - 1) ^ 2) := by
            rw [Real.sqrt_sq hu1.le]
            ring
      _ < Real.sqrt ((a + n) * (a + n - 1)) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  linarith

/-- Universal strict ordering $\hat{\alpha}_{EB2} < \hat{\alpha}_{EB1}$ for all
$n \ge 1$, $T > 0$, and $c > 0$ (Eq. 6.6). -/
theorem eBayesEstKL_lt_eBayesEstSEL {n : ℕ} (hn : 1 ≤ n) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eBayesEstKL n T c < eBayesEstSEL n T c := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog : 0 < Real.log ((T + c) / T) := Real.log_pos ((one_lt_div hT).mpr (by linarith))
  have hpref : 0 < (1 / c) * Real.log ((T + c) / T) := mul_pos (one_div_pos.mpr hc) hlog
  have hrewrite : eBayesEstSEL n T c =
      (1 / c) * Real.log ((T + c) / T) * ∫ a in (0 : ℝ)..1, (a + (n : ℝ)) := by
    rw [eBayesEstSEL_def, integral_add_const_zero_one (n : ℝ)]
    field_simp [hc.ne']
  rw [eBayesEstKL_def, hrewrite]
  refine mul_lt_mul_of_pos_left ?_ hpref
  have hf : IntervalIntegrable (fun a : ℝ ↦ Real.sqrt ((a + n) * (a + n - 1))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hg : IntervalIntegrable (fun a : ℝ ↦ a + (n : ℝ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [← sub_pos, ← intervalIntegral.integral_sub hg hf]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.sub hf) (fun a ha ↦ ?_) zero_lt_one
  have hu0 : 0 < a + n := by linarith [ha.1]
  have hu1 : 0 < a + n - 1 := by linarith [ha.1]
  have hlt : Real.sqrt ((a + n) * (a + n - 1)) < a + n := by
    calc
      Real.sqrt ((a + n) * (a + n - 1))
          < Real.sqrt ((a + n) ^ 2) :=
            Real.sqrt_lt_sqrt (mul_nonneg hu0.le hu1.le) (by nlinarith)
      _ = a + n := Real.sqrt_sq hu0.le
  linarith

/-- Universal strict E-MSE ordering $\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB1}) <
\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB2})$ for all $n \ge 1$, $T > 0$, and $c > 0$
(Eqs. 5.2, 6.1–6.2, 7.1). -/
theorem eMSE_SEL_lt_eMSE_KL {n : ℕ} (hn : 1 ≤ n) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eMSE_SEL n T c < eMSE_KL n T c := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hpref : 0 < 2 / (T * (T + c)) := div_pos zero_lt_two (mul_pos hT (add_pos hT hc))
  have hrewrite : eMSE_SEL n T c =
      (2 / (T * (T + c))) * ∫ a in (0 : ℝ)..1, ((1 / 2 : ℝ) * (a + (n : ℝ))) := by
    rw [eMSE_SEL_def, intervalIntegral.integral_const_mul, integral_add_const_zero_one (n : ℝ)]
    field_simp [hT.ne', (add_pos hT hc).ne']
  rw [hrewrite, eMSE_KL_def]
  refine mul_lt_mul_of_pos_left ?_ hpref
  have hf : IntervalIntegrable (fun a : ℝ ↦ (1 / 2 : ℝ) * (a + (n : ℝ))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hg : IntervalIntegrable (fun a : ℝ ↦
      ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1)))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [← sub_pos, ← intervalIntegral.integral_sub hg hf]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.sub hf) (fun a ha ↦ ?_) zero_lt_one
  set u : ℝ := a + (n : ℝ)
  have hu : 1 < u := by dsimp [u]; linarith [ha.1]
  have hu1 : 0 < u - 1 := sub_pos.mpr hu
  have hsqrt_lt : 2 * Real.sqrt (u * (u - 1)) < 2 * u - 1 := by
    have hrhs : 0 < 2 * u - 1 := by linarith
    have h2sq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    calc
      2 * Real.sqrt (u * (u - 1))
          = Real.sqrt (4 * (u * (u - 1))) := by
              rw [h2sq, ← Real.sqrt_mul (by norm_num)]
      _ < Real.sqrt ((2 * u - 1) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      _ = 2 * u - 1 := Real.sqrt_sq hrhs.le
  have hkey : (1 / 2 : ℝ) * u < u * (u - Real.sqrt (u * (u - 1))) := by
    nlinarith
  dsimp [u] at hkey
  linarith

/-- Universal strict E-MSE ordering $\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB2}) <
\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB3})$ for all $n \ge 1$, $T > 0$, and $c > 0$
(Eqs. 5.2, 6.1–6.2, 7.1). -/
theorem eMSE_KL_lt_eMSE_EL {n : ℕ} (hn : 1 ≤ n) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    eMSE_KL n T c < eMSE_EL n T c := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hpref : 0 < 2 / (T * (T + c)) := div_pos zero_lt_two (mul_pos hT (add_pos hT hc))
  have hrewrite : eMSE_EL n T c =
      (2 / (T * (T + c))) * ∫ a in (0 : ℝ)..1, ((1 / 2 : ℝ) * (a + ((n : ℝ) + 1))) := by
    rw [eMSE_EL_def, intervalIntegral.integral_const_mul,
      integral_add_const_zero_one ((n : ℝ) + 1)]
    field_simp [hT.ne', (add_pos hT hc).ne']
    ring
  rw [eMSE_KL_def, hrewrite]
  refine mul_lt_mul_of_pos_left ?_ hpref
  have hf : IntervalIntegrable (fun a : ℝ ↦
      ((n : ℝ) + a) * (((n : ℝ) + a) - Real.sqrt ((a + n) * (a + n - 1)))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hg : IntervalIntegrable (fun a : ℝ ↦ (1 / 2 : ℝ) * (a + ((n : ℝ) + 1))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [← sub_pos, ← intervalIntegral.integral_sub hg hf]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.sub hf) (fun a ha ↦ ?_) zero_lt_one
  set u : ℝ := a + (n : ℝ)
  have hu : 1 < u := by dsimp [u]; linarith [ha.1]
  have hu1 : 0 < u - 1 := sub_pos.mpr hu
  have hsqrt_gt : (2 * u + 1) * (u - 1) < 2 * u * Real.sqrt (u * (u - 1)) := by
    have h2u : 0 < 2 * u := by linarith
    have hlhs : 0 < (2 * u + 1) * (u - 1) := by nlinarith
    calc
      (2 * u + 1) * (u - 1)
          = Real.sqrt (((2 * u + 1) * (u - 1)) ^ 2) := (Real.sqrt_sq hlhs.le).symm
      _ < Real.sqrt ((2 * u) ^ 2 * (u * (u - 1))) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      _ = 2 * u * Real.sqrt (u * (u - 1)) := by
            rw [Real.sqrt_mul (sq_nonneg (2 * u)), Real.sqrt_sq h2u.le]
  have hkey : u * (u - Real.sqrt (u * (u - 1))) < (1 / 2 : ℝ) * (u + 1) := by
    nlinarith
  dsimp [u] at hkey
  linarith

private theorem strictAntiOn_inv_mul_log {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun s : ℝ ↦ s⁻¹ * Real.log ((T + s) / T)) (Ioi 0) := by
  intro a ha b hb hab
  refine strictAntiOn_of_deriv_neg (f := fun s : ℝ ↦ s⁻¹ * Real.log ((T + s) / T))
    (convex_Ioi 0) ?_ ?_ ha hb hab
  · refine ContinuousOn.mul (continuousOn_inv₀.mono fun s hs ↦ ne_of_gt hs) ?_
    refine Real.continuousOn_log.comp
      ((continuous_const.add continuous_id).div_const T).continuousOn fun s hs ↦ ?_
    rw [mem_Ioi] at hs
    have hTs : 0 < T + s := by linarith
    exact (div_pos hTs hT).ne'
  · intro s hs
    rw [interior_Ioi, mem_Ioi] at hs
    have hTs : T + s ≠ 0 := by linarith
    have hdiv : (T + s) / T ≠ 0 := div_ne_zero hTs hT.ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(s ^ 2)⁻¹) s := by
      refine ((hasDerivAt_id s).inv hs.ne').congr_deriv ?_
      dsimp
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log ((T + t) / T)) (((T + s) / T)⁻¹ * (1 / T)) s := by
      have hq : HasDerivAt (fun t : ℝ ↦ (T + t) / T) (1 / T) s := by
        refine (((hasDerivAt_const s T).add (hasDerivAt_id s)).div_const T).congr_deriv ?_
        ring
      refine (hq.log hdiv).congr_deriv ?_
      field_simp [hTs, hT.ne']
    change deriv ((fun t : ℝ ↦ t⁻¹) * fun t : ℝ ↦ Real.log ((T + t) / T)) s < 0
    rw [(hd1.mul hd2).deriv]
    have hnum : s / (T + s) - Real.log ((T + s) / T) < 0 := by
      have h1 : Real.log (T / (T + s)) < T / (T + s) - 1 := by
        refine Real.log_lt_sub_one_of_pos (div_pos hT (add_pos hT hs)) ?_
        by_contra h1
        rw [div_eq_one_iff_eq hTs] at h1
        linarith
      rw [Real.log_div hT.ne' hTs] at h1
      rw [Real.log_div hTs hT.ne']
      have hsub : -(T / (T + s) - 1) = s / (T + s) := by
        field_simp [hTs]
        ring
      linarith
    have heq : -(s ^ 2)⁻¹ * Real.log ((T + s) / T) + s⁻¹ * (((T + s) / T)⁻¹ * (1 / T)) =
        (s / (T + s) - Real.log ((T + s) / T)) / s ^ 2 := by
      field_simp [hs.ne', hT.ne', hTs]
      ring
    rw [heq]
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hs)

/-- Strict decreasing monotonicity of $\hat{\alpha}_{EB1}$ in $c > 0$ for $T > 0$ (Figure 3). -/
theorem strictAntiOn_eBayesEstSEL (n : ℕ) {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (eBayesEstSEL n T) (Ioi 0) := by
  intro c1 hc1 c2 hc2 hlt
  have hdec := strictAntiOn_inv_mul_log hT hc1 hc2 hlt
  have hpos : (0 : ℝ) < (2 * (n : ℝ) + 1) / 2 := by positivity
  have h1 : eBayesEstSEL n T c1 = ((2 * (n : ℝ) + 1) / 2) * (c1⁻¹ * Real.log ((T + c1) / T)) := by
    rw [eBayesEstSEL_def]
    ring
  have h2 : eBayesEstSEL n T c2 = ((2 * (n : ℝ) + 1) / 2) * (c2⁻¹ * Real.log ((T + c2) / T)) := by
    rw [eBayesEstSEL_def]
    ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left hdec hpos

/-- Strict decreasing monotonicity of $\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB1})$ in $c > 0$ for
$T > 0$ (Figure 4). -/
theorem strictAntiOn_eMSE_SEL (n : ℕ) {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (eMSE_SEL n T) (Ioi 0) := by
  intro c1 hc1 c2 hc2 hlt
  rw [mem_Ioi] at hc1 hc2
  rw [eMSE_SEL_def, eMSE_SEL_def]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)

/-- Rational Padé (2,2) / (1,1) two-sided bounds on $\ln(1 + u)$ for $u \ge 0$:
$\frac{u(6 + 3u)}{6 + 6u + u^2} \le \ln(1 + u) \le \frac{u(6 + u)}{6 + 4u}$. -/
theorem log_one_add_pade_bounds {u : ℝ} (hu : 0 ≤ u) :
    u * (6 + 3 * u) / (6 + 6 * u + u ^ 2) ≤ Real.log (1 + u) ∧
      Real.log (1 + u) ≤ u * (6 + u) / (6 + 4 * u) := by
  constructor
  · let f1 : ℝ → ℝ := fun t ↦ Real.log (1 + t)
    let f2 : ℝ → ℝ := fun t ↦ t * (6 + 3 * t) / (6 + 6 * t + t ^ 2)
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (f1 - f2)
        ((1 + t)⁻¹ - ((6 + 6 * t) * (6 + 6 * t + t ^ 2) -
          t * (6 + 3 * t) * (6 + 2 * t)) / (6 + 6 * t + t ^ 2) ^ 2) t := by
      intro t ht
      rw [mem_Ioi] at ht
      have ht1 : 1 + t ≠ 0 := by linarith
      have ht2 : 6 + 6 * t + t ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt f1 (1 + t)⁻¹ t := by
        simpa [f1] using ((hasDerivAt_id t).const_add (1 : ℝ)).log ht1
      have hnum : HasDerivAt (fun s : ℝ ↦ s * (6 + 3 * s)) (6 + 6 * t) t := by
        refine ((hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul 3).const_add 6)).congr_deriv ?_
        simp
        ring
      have hden : HasDerivAt (fun s : ℝ ↦ 6 + 6 * s + s ^ 2) (6 + 2 * t) t := by
        refine ((((hasDerivAt_id t).const_mul 6).const_add 6).add
          (hasDerivAt_pow 2 t)).congr_deriv ?_
        simp
      exact hd1.sub (hnum.div hden ht2)
    have hmono : MonotoneOn (f1 - f2) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · refine Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_
          intro t ht
          rw [mem_Ici] at ht
          have : 0 < 1 + t := by linarith
          exact this.ne'
        · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
          rw [mem_Ici] at ht
          positivity
      · intro t ht
        rw [interior_Ici] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv t ht).deriv]
        rw [mem_Ioi] at ht
        have h1t : 0 < 1 + t := by linarith
        have ht2 : 0 < 6 + 6 * t + t ^ 2 := by positivity
        have heq : (1 + t)⁻¹ - ((6 + 6 * t) * (6 + 6 * t + t ^ 2) -
            t * (6 + 3 * t) * (6 + 2 * t)) / (6 + 6 * t + t ^ 2) ^ 2 =
            t ^ 4 / ((1 + t) * (6 + 6 * t + t ^ 2) ^ 2) := by
          field_simp [h1t.ne', ht2.ne']
          ring
        rw [heq]
        positivity
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
    simp [f1, f2] at h0
    linarith
  · let f1 : ℝ → ℝ := fun t ↦ Real.log (1 + t)
    let f2 : ℝ → ℝ := fun t ↦ t * (6 + t) / (6 + 4 * t)
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (f1 - f2)
        ((1 + t)⁻¹ - ((6 + 2 * t) * (6 + 4 * t) - t * (6 + t) * 4) / (6 + 4 * t) ^ 2) t := by
      intro t ht
      rw [mem_Ioi] at ht
      have ht1 : 1 + t ≠ 0 := by linarith
      have ht2 : 6 + 4 * t ≠ 0 := by positivity
      have hd1 : HasDerivAt f1 (1 + t)⁻¹ t := by
        simpa [f1] using ((hasDerivAt_id t).const_add (1 : ℝ)).log ht1
      have hnum : HasDerivAt (fun s : ℝ ↦ s * (6 + s)) (6 + 2 * t) t := by
        refine ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 6)).congr_deriv ?_
        simp
        ring
      have hden : HasDerivAt (fun s : ℝ ↦ 6 + 4 * s) 4 t := by
        simpa using ((hasDerivAt_id t).const_mul 4).const_add 6
      exact hd1.sub (hnum.div hden ht2)
    have hanti : AntitoneOn (f1 - f2) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · refine Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_
          intro t ht
          rw [mem_Ici] at ht
          have : 0 < 1 + t := by linarith
          exact this.ne'
        · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
          rw [mem_Ici] at ht
          positivity
      · intro t ht
        rw [interior_Ici] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv t ht).deriv]
        rw [mem_Ioi] at ht
        have h1t : 0 < 1 + t := by linarith
        have ht2 : 0 < 6 + 4 * t := by positivity
        have heq : (1 + t)⁻¹ - ((6 + 2 * t) * (6 + 4 * t) - t * (6 + t) * 4) / (6 + 4 * t) ^ 2 =
            -(4 * t ^ 3 / ((1 + t) * (6 + 4 * t) ^ 2)) := by
          field_simp [h1t.ne', ht2.ne']
          ring
        rw [heq, Left.neg_nonpos_iff]
        positivity
    have h0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
    simp [f1, f2] at h0
    linarith

private theorem log_one_add_pade_upper_32 {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (30 + 21 * u + u ^ 2) / (30 + 36 * u + 9 * u ^ 2) := by
  let f1 : ℝ → ℝ := fun t ↦ Real.log (1 + t)
  let f2 : ℝ → ℝ := fun t ↦ t * (30 + 21 * t + t ^ 2) / (30 + 36 * t + 9 * t ^ 2)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (f1 - f2)
      ((1 + t)⁻¹ - ((30 + 42 * t + 3 * t ^ 2) * (30 + 36 * t + 9 * t ^ 2) -
        t * (30 + 21 * t + t ^ 2) * (36 + 18 * t)) / (30 + 36 * t + 9 * t ^ 2) ^ 2) t := by
    intro t ht
    rw [mem_Ioi] at ht
    have ht1 : 1 + t ≠ 0 := by linarith
    have ht2 : 30 + 36 * t + 9 * t ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt f1 (1 + t)⁻¹ t := by
      simpa [f1] using ((hasDerivAt_id t).const_add (1 : ℝ)).log ht1
    have hnum : HasDerivAt (fun s : ℝ ↦ s * (30 + 21 * s + s ^ 2)) (30 + 42 * t + 3 * t ^ 2) t := by
      have hquad : HasDerivAt (fun s : ℝ ↦ 30 + 21 * s + s ^ 2) (21 + 2 * t) t := by
        refine ((((hasDerivAt_id t).const_mul 21).const_add 30).add
          (hasDerivAt_pow 2 t)).congr_deriv ?_
        simp
      refine ((hasDerivAt_id t).mul hquad).congr_deriv ?_
      simp
      ring
    have hden : HasDerivAt (fun s : ℝ ↦ 30 + 36 * s + 9 * s ^ 2) (36 + 18 * t) t := by
      refine ((((hasDerivAt_id t).const_mul 36).const_add 30).add
        ((hasDerivAt_pow 2 t).const_mul 9)).congr_deriv ?_
      simp
      ring
    exact hd1.sub (hnum.div hden ht2)
  have hanti : AntitoneOn (f1 - f2) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · refine Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_
        intro t ht
        rw [mem_Ici] at ht
        have : 0 < 1 + t := by linarith
        exact this.ne'
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
        rw [mem_Ici] at ht
        positivity
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t ht).deriv]
      rw [mem_Ioi] at ht
      have h1t : 0 < 1 + t := by linarith
      have ht2 : 0 < 30 + 36 * t + 9 * t ^ 2 := by positivity
      have heq : (1 + t)⁻¹ - ((30 + 42 * t + 3 * t ^ 2) * (30 + 36 * t + 9 * t ^ 2) -
          t * (30 + 21 * t + t ^ 2) * (36 + 18 * t)) / (30 + 36 * t + 9 * t ^ 2) ^ 2 =
          -(9 * t ^ 5 / ((1 + t) * (30 + 36 * t + 9 * t ^ 2) ^ 2)) := by
        field_simp [h1t.ne', ht2.ne']
        ring
      rw [heq, Left.neg_nonpos_iff]
      positivity
  have h0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp [f1, f2] at h0
  linarith

/-- The 21 semiconductor minority electron mobility observations (mole fraction 0.25) from
Section 6.1 (`EBLS.tex:601`). -/
@[expose] def realData21 : Fin 21 → ℝ :=
  ![3.051, 2.779, 2.604, 2.371, 2.214, 2.045, 1.715, 1.525, 1.296, 1.154, 1.016,
    0.7948, 0.7007, 0.6292, 0.6175, 0.6449, 0.8881, 1.115, 1.397, 1.506, 1.528]

theorem realData21_pos (i : Fin 21) : 0 < realData21 i := by
  fin_cases i <;> norm_num [realData21]

/-- Tight rational enclosure $8.26 < T < 8.28$ for the sufficient statistic
$T = \sum_{i=1}^{21} \ln(1 + x_i / 3)$ on `realData21` with $\lambda = 3$ (Eq. 6.4). -/
theorem realData21_stat_bounds :
    (8.26 : ℝ) < lomaxStat realData21 3 ∧ lomaxStat realData21 3 < (8.28 : ℝ) := by
  rw [lomaxStat_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, realData21, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  have hlo1 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 3.051 / 3)).1
  have hlo2 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 2.779 / 3)).1
  have hlo3 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 2.604 / 3)).1
  have hlo4 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 2.371 / 3)).1
  have hlo5 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 2.214 / 3)).1
  have hlo6 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 2.045 / 3)).1
  have hlo7 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.715 / 3)).1
  have hlo8 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.525 / 3)).1
  have hlo9 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.296 / 3)).1
  have hlo10 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.154 / 3)).1
  have hlo11 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.016 / 3)).1
  have hlo12 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 0.7948 / 3)).1
  have hlo13 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 0.7007 / 3)).1
  have hlo14 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 0.6292 / 3)).1
  have hlo15 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 0.6175 / 3)).1
  have hlo16 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 0.6449 / 3)).1
  have hlo17 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 0.8881 / 3)).1
  have hlo18 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.115 / 3)).1
  have hlo19 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.397 / 3)).1
  have hlo20 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.506 / 3)).1
  have hlo21 := (log_one_add_pade_bounds (by norm_num : (0 : ℝ) ≤ 1.528 / 3)).1
  have hhi1 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 3.051 / 3)
  have hhi2 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 2.779 / 3)
  have hhi3 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 2.604 / 3)
  have hhi4 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 2.371 / 3)
  have hhi5 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 2.214 / 3)
  have hhi6 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 2.045 / 3)
  have hhi7 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.715 / 3)
  have hhi8 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.525 / 3)
  have hhi9 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.296 / 3)
  have hhi10 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.154 / 3)
  have hhi11 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.016 / 3)
  have hhi12 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 0.7948 / 3)
  have hhi13 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 0.7007 / 3)
  have hhi14 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 0.6292 / 3)
  have hhi15 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 0.6175 / 3)
  have hhi16 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 0.6449 / 3)
  have hhi17 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 0.8881 / 3)
  have hhi18 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.115 / 3)
  have hhi19 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.397 / 3)
  have hhi20 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.506 / 3)
  have hhi21 := log_one_add_pade_upper_32 (by norm_num : (0 : ℝ) ≤ 1.528 / 3)
  norm_num at hlo1 hlo2 hlo3 hlo4 hlo5 hlo6 hlo7 hlo8 hlo9 hlo10 hlo11 hlo12 hlo13 hlo14 hlo15
  norm_num at hlo16 hlo17 hlo18 hlo19 hlo20 hlo21 hhi1 hhi2 hhi3 hhi4 hhi5 hhi6 hhi7 hhi8 hhi9
  norm_num at hhi10 hhi11 hhi12 hhi13 hhi14 hhi15 hhi16 hhi17 hhi18 hhi19 hhi20 hhi21 ⊢
  constructor <;> linarith

/-- Repaired real-data comparison (Eq. 6.5): on `realData21` ($n = 21$, $\lambda = 3$), for every
$c \ge 1/2$, $\hat{\alpha}_{ML} > \hat{\alpha}_{EB1} > \hat{\alpha}_{EB2} > \hat{\alpha}_{EB3}$. -/
theorem realData21_mle_gt_eBayesEstSEL {c : ℝ} (hc : (1 / 2 : ℝ) ≤ c) :
    eBayesEstSEL 21 (lomaxStat realData21 3) c < lomaxMLE realData21 3 := by
  obtain ⟨hT_lo, hT_hi⟩ := realData21_stat_bounds
  set T : ℝ := lomaxStat realData21 3
  have hT_pos : 0 < T := by linarith
  have hc_pos : 0 < c := by linarith
  have hdec := (strictAntiOn_inv_mul_log hT_pos).antitoneOn
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) hc_pos hc
  have hAtHalf : eBayesEstSEL 21 T (1 / 2) < lomaxMLE realData21 3 := by
    rw [eBayesEstSEL_def, lomaxMLE_def]
    have hsplit : (T + 1 / 2) / T = 1 + 1 / (2 * T) := by
      field_simp [hT_pos.ne']
    rw [hsplit]
    have hlog_ub := (log_one_add_pade_bounds (by positivity : (0 : ℝ) ≤ 1 / (2 * T))).2
    have hmono_rat : (1 / (2 * T)) * (6 + 1 / (2 * T)) / (6 + 4 * (1 / (2 * T))) ≤
        (1 / (2 * 8.26)) * (6 + 1 / (2 * 8.26)) / (6 + 4 * (1 / (2 * 8.26))) := by
      have h1 : 0 < 2 * T := by linarith
      have h2 : 0 < 6 + 4 * (1 / (2 * T)) := by positivity
      have h3 : 0 < 6 + 4 * (1 / (2 * (8.26 : ℝ))) := by norm_num
      rw [div_le_div_iff₀ h2 h3]
      nlinarith [one_div_mul_cancel h1.ne']
    have h1 : ((2 * (21 : ℝ) + 1) / (2 * (1 / 2 : ℝ))) * Real.log (1 + 1 / (2 * T)) ≤
        43 * ((1 / (2 * 8.26)) * (6 + 1 / (2 * 8.26)) / (6 + 4 * (1 / (2 * 8.26)))) := by
      nlinarith
    have h2 : (21 : ℝ) / 8.28 < (21 : ℝ) / T :=
      div_lt_div_of_pos_left (by norm_num) hT_pos hT_hi
    norm_num at h1 h2 ⊢
    linarith
  have hle : eBayesEstSEL 21 T c ≤ eBayesEstSEL 21 T (1 / 2) := by
    have h43 : (0 : ℝ) ≤ 43 / 2 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hdec h43
    have hc_eq : eBayesEstSEL 21 T c = (43 / 2) * (c⁻¹ * Real.log ((T + c) / T)) := by
      rw [eBayesEstSEL_def]
      ring
    have hh_eq : eBayesEstSEL 21 T (1 / 2) =
        (43 / 2) * ((1 / 2 : ℝ)⁻¹ * Real.log ((T + 1 / 2) / T)) := by
      rw [eBayesEstSEL_def]
      ring
    linarith
  exact hle.trans_lt hAtHalf

/-- Counterexample to Equation (6.5) (`EBLS.tex:670–673`): at $c = 3/10 > 1/4$ on `realData21`
with $\lambda = 3$, $\hat{\alpha}_{ML} < \hat{\alpha}_{EB1}$. -/
theorem realData21_eBayesEstSEL_gt_mle_at_three_tenths :
    lomaxMLE realData21 3 < eBayesEstSEL 21 (lomaxStat realData21 3) (3 / 10) := by
  obtain ⟨hT_lo, hT_hi⟩ := realData21_stat_bounds
  set T : ℝ := lomaxStat realData21 3
  have hT_pos : 0 < T := by linarith
  rw [eBayesEstSEL_def, lomaxMLE_def]
  have hsplit : (T + 3 / 10) / T = 1 + 3 / (10 * T) := by
    field_simp [hT_pos.ne']
  rw [hsplit]
  have hlog_lb := (log_one_add_pade_bounds (by positivity : (0 : ℝ) ≤ 3 / (10 * T))).1
  have hmono_rat : (3 / (10 * (8.28 : ℝ))) * (6 + 3 * (3 / (10 * 8.28))) /
      (6 + 6 * (3 / (10 * 8.28)) + (3 / (10 * 8.28)) ^ 2) ≤
      (3 / (10 * T)) * (6 + 3 * (3 / (10 * T))) /
      (6 + 6 * (3 / (10 * T)) + (3 / (10 * T)) ^ 2) := by
    have h1 : 0 < 10 * T := by linarith
    have h2 : 0 < 6 + 6 * (3 / (10 * (8.28 : ℝ))) + (3 / (10 * 8.28)) ^ 2 := by norm_num
    have h3 : 0 < 6 + 6 * (3 / (10 * T)) + (3 / (10 * T)) ^ 2 := by positivity
    rw [div_le_div_iff₀ h2 h3]
    have hu_le : 3 / (10 * (8.28 : ℝ)) ≤ 3 / (10 * T) :=
      div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
    nlinarith [sq_nonneg (3 / (10 * (8.28 : ℝ)) - 3 / (10 * T))]
  have h1 : (21 : ℝ) / T < (21 : ℝ) / 8.26 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hT_lo
  have h2 : (43 / (2 * (3 / 10 : ℝ))) *
      ((3 / (10 * (8.28 : ℝ))) * (6 + 3 * (3 / (10 * 8.28))) /
        (6 + 6 * (3 / (10 * 8.28)) + (3 / (10 * 8.28)) ^ 2)) ≤
      ((2 * (21 : ℝ) + 1) / (2 * (3 / 10 : ℝ))) * Real.log (1 + 3 / (10 * T)) := by
    nlinarith
  norm_num at h1 h2 ⊢
  linarith

end Papers.arxiv_2209_05356
