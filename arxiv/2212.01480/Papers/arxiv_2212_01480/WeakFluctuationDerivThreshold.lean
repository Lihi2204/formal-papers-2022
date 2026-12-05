module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Qi, "An efficient numerical algorithm
   for the moment neural activation", arXiv:2212.01480 (v1), https://arxiv.org/abs/2212.01480.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01480.DawsonIntegralBounds
public import Papers.arxiv_2212_01480.WeakFluctuation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Threshold Boundary Errata for Weak-Fluctuation Derivative Limits

Rigorous threshold-boundary ($\bar{\mu} = V_{\mathrm{th}} L$) asymptotics and counterexamples for
the weak-fluctuation ($\bar{\sigma} \to 0^+$) derivative formulas in
`algorithms/derivatives.tex` Eqs. (7), (9), (10), and (11):

- Eq. (7) ($\partial \mu / \partial \bar{\mu}$): diverges to $+\infty$ at
  $\bar{\mu} = V_{\mathrm{th}} L$ rather than converging to $0$.
- Eq. (9) ($\partial \sigma / \partial \bar{\sigma}$): the radicand
  $(V_{\mathrm{th}} L - \bar{\mu})^{-2} - \bar{\mu}^{-2}$ is strictly negative for
  $\bar{\mu} < \frac{1}{2} V_{\mathrm{th}} L$ ($\bar{\mu} \ne 0$) and diverges at threshold
  ($\partial \sigma / \partial \bar{\sigma} \to +\infty$).
- Eq. (10) ($\partial \chi / \partial \bar{\mu}$): diverges to $-\infty$ at
  $\bar{\mu} = V_{\mathrm{th}} L$ (using `dawsonIntH_zero_gt_pi_mul_log_two_div_sixteen` from
  `DawsonIntegralBounds`, $H(0) > \frac{\pi \log 2}{16}$) rather than converging to $0$.
- Eq. (11) ($\partial \chi / \partial \bar{\sigma}$): diverges to $+\infty$ at
  $\bar{\mu} = V_{\mathrm{th}} L$ rather than converging to $0$.

## Main declarations

- `Papers.«arxiv-2212.01480».tendsto_deriv_firingRate_mean_at_threshold_atTop`,
  `Papers.«arxiv-2212.01480».not_tendsto_deriv_firingRate_mean_at_threshold_zero_of_admissible`,
  `Papers.«arxiv-2212.01480».not_tendsto_deriv_firingRate_mean_at_threshold_zero`:
  threshold blow-up and counterexample for `derivatives.tex` Eq. (7).
- `Papers.«arxiv-2212.01480».firingStdStdLimit_radicand_neg`,
  `Papers.«arxiv-2212.01480».paperLIFNeuron_firingStdStdLimit_radicand_neg`,
  `Papers.«arxiv-2212.01480».tendsto_deriv_firingStd_std_at_threshold_atTop`,
  `Papers.«arxiv-2212.01480».not_tendsto_deriv_firingStd_std_at_threshold_of_admissible`,
  `Papers.«arxiv-2212.01480».not_tendsto_deriv_firingStd_std_at_threshold`:
  negative-radicand domain issue and threshold blow-up for `derivatives.tex` Eq. (9).
- `Papers.«arxiv-2212.01480».tendsto_deriv_linearResponse_mean_at_threshold_atBot`,
  `Papers.«arxiv-2212.01480».not_tendsto_deriv_linearResponse_mean_at_threshold_zero_of_admissible`,
  `Papers.«arxiv-2212.01480».not_tendsto_deriv_linearResponse_mean_at_threshold_zero`:
  negative divergence and counterexample for `derivatives.tex` Eq. (10).
- `Papers.«arxiv-2212.01480».tendsto_deriv_linearResponse_std_at_threshold_atTop`,
  `Papers.«arxiv-2212.01480».not_tendsto_deriv_linearResponse_std_at_threshold_zero_of_admissible`,
  `Papers.«arxiv-2212.01480».not_tendsto_deriv_linearResponse_std_at_threshold_zero`:
  threshold blow-up and counterexample for `derivatives.tex` Eq. (11).

## Source correspondence

- `algorithms/derivatives.tex` (`arXiv:2212.01480v1`):
  - Appendix Eq. (7) (line 44): `tendsto_deriv_firingRate_mean_at_threshold_atTop`,
    `not_tendsto_deriv_firingRate_mean_at_threshold_zero`.
  - Appendix Eq. (9) (line 59): `firingStdStdLimit_radicand_neg`,
    `tendsto_deriv_firingStd_std_at_threshold_atTop`,
    `not_tendsto_deriv_firingStd_std_at_threshold`.
  - Appendix Eq. (10) (lines 64–70): `tendsto_deriv_linearResponse_mean_at_threshold_atBot`,
    `not_tendsto_deriv_linearResponse_mean_at_threshold_zero`.
  - Appendix Eq. (11) (lines 71–74): `tendsto_deriv_linearResponse_std_at_threshold_atTop`,
    `not_tendsto_deriv_linearResponse_std_at_threshold_zero`.

## Formalization notes

All four threshold-boundary claims in `derivatives.tex` Eqs. (7), (9), (10), and (11) fail at
$\bar{\mu} = V_{\mathrm{th}} L$, and Eq. (9) also yields a negative radicand for
$\bar{\mu} < \frac{1}{2} V_{\mathrm{th}} L$, $\bar{\mu} \ne 0$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2212_01480

/-! ### Shared threshold asymptotic helpers at `m = p.Vth * p.L` -/

private theorem tendsto_congr_lim {α β : Type*} [TopologicalSpace β] {f : α → β} {l : Filter α}
    {a b : β} (h : Tendsto f l (𝓝 a)) (hab : a = b) : Tendsto f l (𝓝 b) := hab ▸ h

private theorem tendsto_sqrt_mul_nhdsGT_zero {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ Real.sqrt p.L * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul (Real.sqrt p.L)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact mul_pos (Real.sqrt_pos.mpr hp.1) hs

private theorem tendsto_neg_div_sqrtL_s_atBot {p : LIFNeuron} (hp : p.Admissible) {C : ℝ}
    (hC : 0 < C) : Tendsto (fun s : ℝ ↦ -C / (Real.sqrt p.L * s)) (𝓝[>] 0) atBot :=
  (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hC
    (tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_mul_nhdsGT_zero hp)))).congr fun s ↦ by
      dsimp; rw [div_eq_mul_inv]; ring

private theorem tendsto_lowerBound_at_threshold_atBot {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ lowerBound p (p.Vth * p.L) s) (𝓝[>] 0) atBot := by
  have hBL : 0 < (p.Vth - p.Vres) * p.L := mul_pos (sub_pos.mpr hp.2.1) hp.1
  exact (tendsto_neg_div_sqrtL_s_atBot hp hBL).congr fun s ↦ by
    rw [lowerBound_def]; ring

private theorem upperBound_at_threshold (p : LIFNeuron) (s : ℝ) :
    upperBound p (p.Vth * p.L) s = 0 := by
  simp [upperBound_def]

private theorem tendsto_dawsonG_atBot : Tendsto dawsonG atBot (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Tendsto.const_mul_atTop two_pos tendsto_neg_atBot_atTop))
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (dawsonG_pos x).le]
  convert (dawsonG_lt_inv_two_mul_neg hx).le using 2; ring

private theorem tendsto_neg_pow_mul_sub_of_isBigO_atBot {f P : ℝ → ℝ} {k m : ℕ} (hkm : k < m)
    (hO : (fun x ↦ f x - P x) =O[atBot] fun x ↦ 1 / (-x) ^ m) :
    Tendsto (fun x : ℝ ↦ (-x) ^ k * (f x - P x)) atBot (𝓝 0) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := max C 0)).div_atTop
    ((tendsto_pow_atTop (by omega : m - k ≠ 0)).comp tendsto_neg_atBot_atTop))
  filter_upwards [hC, eventually_lt_atBot (0 : ℝ)] with x hxC hx
  have hx' : 0 < -x := neg_pos.mpr hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hxC
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx']
  have h1 : |f x - P x| ≤ max C 0 * (1 / (-x) ^ m) :=
    hxC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow : (-x) ^ m = (-x) ^ k * (-x) ^ (m - k) := by rw [← pow_add]; congr 1; omega
  calc (-x) ^ k * |f x - P x|
      ≤ (-x) ^ k * (max C 0 * (1 / (-x) ^ m)) := by gcongr
    _ = max C 0 / (-x) ^ (m - k) := by rw [hpow]; field_simp [hx'.ne']

private theorem tendsto_of_eventually_eq_const_add {f E : ℝ → ℝ} (P : ℝ → ℝ) {L₀ : ℝ}
    (herr : Tendsto E atBot (𝓝 0)) (heq : ∀ x, f x = P x + E x)
    (hmain : ∀ᶠ x : ℝ in atBot, P x = L₀) : Tendsto f atBot (𝓝 L₀) := by
  rw [funext heq]
  simpa using Tendsto.add ((tendsto_const_nhds (x := L₀)).congr' (hmain.mono fun _ h ↦ h.symm)) herr

private theorem tendsto_neg_mul_dawsonG_atBot :
    Tendsto (fun x : ℝ ↦ (-x) * dawsonG x) atBot (𝓝 (1 / 2)) :=
  tendsto_of_eventually_eq_const_add (fun x ↦ (-x) * dawsonGAsympSum 1 x)
    (tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 1) (m := 3) (by omega)
      (isBigO_dawsonG_sub_asymp 1)) (fun _ ↦ by ring)
    (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
        simp only [dawsonGAsympSum_def, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
        norm_num; field_simp [hx.ne])

private theorem tendsto_cube_mul_dawsonH_atBot :
    Tendsto (fun x : ℝ ↦ (-x) ^ 3 * dawsonH x) atBot (𝓝 (1 / 8)) :=
  tendsto_of_eventually_eq_const_add (fun x ↦ (-x) ^ 3 * dawsonHAsympSum 1 x)
    (tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 3) (m := 5) (by omega)
      (isBigO_dawsonH_sub_asymp 1)) (fun _ ↦ by ring)
    (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
        simp only [dawsonHAsympSum_def, Finset.range_one, Finset.sum_singleton, dawsonHCoeff_zero]
        norm_num; field_simp [hx.ne])

private theorem tendsto_dawsonH_atBot : Tendsto dawsonH atBot (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_neg_atBot_atTop)))
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (dawsonH_pos x).le]
  exact dawsonH_le_of_neg hx

private theorem tendsto_delta_g_at_threshold {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto
      (fun s : ℝ ↦ dawsonG (upperBound p (p.Vth * p.L) s) -
        dawsonG (lowerBound p (p.Vth * p.L) s))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi / 2)) := by
  simp only [upperBound_at_threshold, dawsonG_zero]
  simpa using (tendsto_const_nhds (x := Real.sqrt Real.pi / 2)).sub
    (tendsto_dawsonG_atBot.comp (tendsto_lowerBound_at_threshold_atBot hp))

private theorem tendsto_delta_H_at_threshold {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto
      (fun s : ℝ ↦ dawsonIntH (upperBound p (p.Vth * p.L) s) -
        dawsonIntH (lowerBound p (p.Vth * p.L) s))
      (𝓝[>] 0) (𝓝 (dawsonIntH 0)) := by
  simp only [upperBound_at_threshold]
  simpa using (tendsto_const_nhds (x := dawsonIntH 0)).sub
    (tendsto_dawsonIntH_atBot.comp (tendsto_lowerBound_at_threshold_atBot hp))

private theorem tendsto_delta_h_at_threshold {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto
      (fun s : ℝ ↦ dawsonH (upperBound p (p.Vth * p.L) s) -
        dawsonH (lowerBound p (p.Vth * p.L) s))
      (𝓝[>] 0) (𝓝 (dawsonH 0)) := by
  simp only [upperBound_at_threshold]
  simpa using (tendsto_const_nhds (x := dawsonH 0)).sub
    (tendsto_dawsonH_atBot.comp (tendsto_lowerBound_at_threshold_atBot hp))

private theorem lowerBound_at_threshold_eq {p : LIFNeuron} (hp : p.Admissible) (s : ℝ) :
    lowerBound p (p.Vth * p.L) s = -((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ := by
  rw [lowerBound_def, show p.Vres * p.L - p.Vth * p.L = -((p.Vth - p.Vres) * Real.sqrt p.L ^ 2)
    by rw [Real.sq_sqrt hp.1.le]; ring]
  field_simp [(Real.sqrt_pos.mpr hp.1).ne']

private theorem eventually_firingRate_at_threshold_ge {p : LIFNeuron} (hp : p.Admissible) :
    ∃ C₁ > 0, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (1 / C₁) * s ^ (1 / 4 : ℝ) ≤ firingRate p (p.Vth * p.L) s := by
  have hL : 0 < p.L := hp.1
  have hlb_eq : ∀ s : ℝ, lowerBound p (p.Vth * p.L) s =
      -((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ := lowerBound_at_threshold_eq hp
  have hlb_bot := tendsto_lowerBound_at_threshold_atBot hp
  let γ₀ : ℝ := -(1 / 4) * Real.eulerMascheroniConstant
  let C₀ : ℝ := 2 * ((p.Vth - p.Vres) * Real.sqrt p.L)
  have hC₀_pos : 0 < C₀ := mul_pos two_pos (mul_pos (sub_pos.mpr hp.2.1) (Real.sqrt_pos.mpr hL))
  let C₁ : ℝ := p.Tref + (2 / p.L) * (|γ₀| + 1 + 2 * (C₀ ^ (1 / 4 : ℝ)))
  have hC₁_pos : 0 < C₁ := by
    have : 0 < (2 / p.L) * (|γ₀| + 1 + 2 * (C₀ ^ (1 / 4 : ℝ))) :=
      mul_pos (div_pos two_pos hL)
        (by linarith [abs_nonneg γ₀, Real.rpow_nonneg hC₀_pos.le (1 / 4 : ℝ)])
    dsimp [C₁]; linarith [hp.2.2]
  refine ⟨C₁, hC₁_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (eventually_lt_nhds zero_lt_one),
    (tendsto_dawsonIntG_add_half_log.comp hlb_bot).eventually
      (eventually_gt_nhds (by linarith : γ₀ - 1 < γ₀))] with s (hs : 0 < s) hs1 hG1
  have hub0 := upperBound_at_threshold p s
  have hneg_lb : -2 * lowerBound p (p.Vth * p.L) s = C₀ * s⁻¹ := by
    rw [hlb_eq]; dsimp [C₀]; ring
  have hpos_arg : 0 < -2 * lowerBound p (p.Vth * p.L) s := by rw [hneg_lb]; positivity
  have hlog_le : Real.log (-2 * lowerBound p (p.Vth * p.L) s) ≤
      4 * (C₀ ^ (1 / 4 : ℝ)) * (s ^ (-(1 / 4 : ℝ))) := by
    have harg_pow : (-2 * lowerBound p (p.Vth * p.L) s) ^ (1 / 4 : ℝ) =
        C₀ ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) := by
      rw [hneg_lb, Real.mul_rpow (by positivity) (inv_nonneg.mpr hs.le),
        Real.inv_rpow hs.le, Real.rpow_neg hs.le, inv_eq_one_div, one_div]
    have hlin := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos_arg (1 / 4 : ℝ))
    rw [harg_pow] at hlin
    rw [show Real.log (-2 * lowerBound p (p.Vth * p.L) s) =
      4 * Real.log ((-2 * lowerBound p (p.Vth * p.L) s) ^ (1 / 4 : ℝ)) by
      rw [Real.log_rpow hpos_arg]; ring, harg_pow]; linarith
  have hs_inv_ge1 : 1 ≤ s ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hs.le, one_le_inv₀ (Real.rpow_pos_of_pos hs _)]
    exact Real.rpow_le_one hs.le hs1.le (by norm_num)
  have hG_neg : -dawsonIntG (lowerBound p (p.Vth * p.L) s) ≤
      (|γ₀| + 1 + 2 * (C₀ ^ (1 / 4 : ℝ))) * s ^ (-(1 / 4 : ℝ)) := by
    dsimp only [Function.comp_def] at hG1
    have hγ_scale : |γ₀| + 1 ≤ (|γ₀| + 1) * s ^ (-(1 / 4 : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hs_inv_ge1
    linarith [neg_le_abs γ₀, neg_le_neg_iff.mpr hG1.le]
  have hden_le : p.Tref + meanISI p (p.Vth * p.L) s ≤ C₁ * s ^ (-(1 / 4 : ℝ)) := by
    rw [meanISI_def, hub0, dawsonIntG_zero, zero_sub]; dsimp [C₁]
    nlinarith [hp.2.2, show (0 : ℝ) < 2 / p.L by positivity]
  rw [firingRate_def]
  refine le_trans ?_ (one_div_le_one_div_of_le
    (add_pos_of_nonneg_of_pos hp.2.2 (meanISI_pos hp (p.Vth * p.L) hs)) hden_le)
  rw [Real.rpow_neg hs.le]
  field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos hs (1 / 4 : ℝ)).ne']; norm_num

private theorem tendsto_inv_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ s ^ (-a)) (𝓝[>] 0) atTop := by
  refine ((tendsto_rpow_atTop ha).comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp [Function.comp_def]; rw [Real.inv_rpow hs.le, Real.rpow_neg hs.le]

/-! ### Eq. (7) threshold erratum (`m = p.Vth * p.L`): blow-up of ∂μ/∂m -/

/-- **Erratum repair at threshold $\bar{\mu} = V_{\mathrm{th}} L$**: at the threshold boundary,
`algorithms/derivatives.tex` line 44 claims
$\lim_{\bar{\sigma} \to 0} \partial \mu / \partial \bar{\mu} = 0$
(under $\bar{\mu} \le V_{\mathrm{th}} L$). In fact, $I_{\mathrm{ub}} = 0$ and
$I_{\mathrm{lb}} \to -\infty$, so $g(I_{\mathrm{ub}}) - g(I_{\mathrm{lb}}) \to \sqrt{\pi}/2 > 0$
while $\mu \sim L / \log(1/\bar{\sigma})$, yielding
$\lim_{\bar{\sigma} \to 0^+} \partial \mu / \partial \bar{\mu} = +\infty$. -/
theorem tendsto_deriv_firingRate_mean_at_threshold_atTop {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ firingRate p x s) (p.Vth * p.L)) (𝓝[>] 0) atTop := by
  obtain ⟨C₁, hC₁_pos, hrate_ev⟩ := eventually_firingRate_at_threshold_ge hp
  have hL : 0 < p.L := hp.1
  have hdg_lim := tendsto_delta_g_at_threshold hp
  have hlb_bound : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (1 / (2 * C₁ ^ 2)) * (Real.sqrt Real.pi / 4) * (2 / (p.L * Real.sqrt p.L)) *
        (s ^ (-(1 / 2 : ℝ))) ≤ deriv (fun x ↦ firingRate p x s) (p.Vth * p.L) := by
    have hdg_lt : Real.sqrt Real.pi / 4 < Real.sqrt Real.pi / 2 := by
      linarith [Real.sqrt_pos.mpr Real.pi_pos]
    filter_upwards [self_mem_nhdsWithin, hrate_ev,
      hdg_lim.eventually (eventually_gt_nhds hdg_lt)] with s (hs : 0 < s) hrate_ge hdg1
    rw [deriv_firingRate_mean hp (p.Vth * p.L) hs]
    have hrate_sq : (1 / (2 * C₁ ^ 2)) * s ^ (1 / 2 : ℝ) ≤ (firingRate p (p.Vth * p.L) s) ^ 2 := by
      have hp2 : (s ^ (1 / 4 : ℝ)) ^ 2 = s ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
      have hhalf : (1 / (2 * C₁ ^ 2)) * s ^ (1 / 2 : ℝ) ≤ (1 / C₁ ^ 2) * s ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (sq_pos_of_pos hC₁_pos) (by nlinarith [sq_pos_of_pos hC₁_pos]))
          (Real.rpow_nonneg hs.le _)
      exact hhalf.trans ((by rw [mul_pow, hp2]; ring :
        (1 / C₁ ^ 2) * s ^ (1 / 2 : ℝ) = ((1 / C₁) * s ^ (1 / 4 : ℝ)) ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) hrate_ge 2))
    have hdiv_s : ((1 / (2 * C₁ ^ 2)) * s ^ (1 / 2 : ℝ)) / s =
        (1 / (2 * C₁ ^ 2)) * s ^ (-(1 / 2 : ℝ)) := by
      rw [mul_div_assoc]; congr 1
      rw [div_eq_mul_inv (s ^ (1 / 2 : ℝ)), ← Real.rpow_neg_one s, ← Real.rpow_add hs]; norm_num
    have h1 := (div_le_div_of_nonneg_right hrate_sq hs.le).trans_eq' hdiv_s
    have hpi4 : (0 : ℝ) ≤ Real.sqrt Real.pi / 4 := by positivity
    exact (by gcongr : (2 / (p.L * Real.sqrt p.L)) * ((1 / (2 * C₁ ^ 2)) * s ^ (-(1 / 2 : ℝ))) *
        (Real.sqrt Real.pi / 4) ≤
        (2 / (p.L * Real.sqrt p.L)) * ((firingRate p (p.Vth * p.L) s) ^ 2 / s) *
        (dawsonG (upperBound p (p.Vth * p.L) s) - dawsonG (lowerBound p (p.Vth * p.L) s))).trans_eq'
      (by ring)
  exact tendsto_atTop_mono' (𝓝[>] 0) hlb_bound
    (Tendsto.const_mul_atTop (by positivity) (tendsto_inv_rpow_nhdsGT_zero (by norm_num)))

/-- **Counterexample to `algorithms/derivatives.tex` line 44** for any admissible `LIFNeuron`:
at $\bar{\mu} = V_{\mathrm{th}} L$, $\partial \mu / \partial \bar{\mu}$ does not converge to $0$ as
$\bar{\sigma} \to 0^+$. -/
theorem not_tendsto_deriv_firingRate_mean_at_threshold_zero_of_admissible {p : LIFNeuron}
    (hp : p.Admissible) (L₀ : ℝ) :
    ¬ Tendsto (fun s : ℝ ↦ deriv (fun x ↦ firingRate p x s) (p.Vth * p.L)) (𝓝[>] 0) (𝓝 L₀) := by
  intro hL₀
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [(tendsto_deriv_firingRate_mean_at_threshold_atTop hp).eventually
      (eventually_ge_atTop (L₀ + 1)),
      hL₀.eventually (eventually_lt_nhds (by linarith : L₀ < L₀ + 1))] with s hge hlt
    linarith
  exact hev.exists.choose_spec

/-- **Counterexample to `algorithms/derivatives.tex` line 44**: for `paperLIFNeuron` at the
threshold boundary $\bar{\mu} = V_{\mathrm{th}} L = 1$, $\partial \mu / \partial \bar{\mu}$ does
NOT converge to $0$ as $\bar{\sigma} \to 0^+$ (it diverges to $+\infty$). -/
theorem not_tendsto_deriv_firingRate_mean_at_threshold_zero :
    ¬ Tendsto (fun s : ℝ ↦
        deriv (fun x ↦ firingRate paperLIFNeuron x s)
          (paperLIFNeuron.Vth * paperLIFNeuron.L)) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_deriv_firingRate_mean_at_threshold_zero_of_admissible paperLIFNeuron_admissible 0

/-! ### Eq. (9) domain and threshold errata (`m = p.Vth * p.L`): blow-up of ∂σ/∂s -/

/-- The radicand in `derivatives.tex` Eq. (9) is strictly negative for all nonzero
$\bar{\mu} < \frac{1}{2} V_{\mathrm{th}} L$ when $V_{\mathrm{th}} L > 0$. -/
theorem firingStdStdLimit_radicand_neg {p : LIFNeuron} (hVL : 0 < p.Vth * p.L) {m : ℝ}
    (hm0 : m ≠ 0) (hm : m < p.Vth * p.L / 2) :
    1 / (p.Vth * p.L - m) ^ 2 - 1 / m ^ 2 < 0 := by
  have hm_sq : 0 < m ^ 2 := sq_pos_of_ne_zero hm0
  have hdiff : 0 < (p.Vth * p.L - m) ^ 2 - m ^ 2 := by
    have : (p.Vth * p.L - m) ^ 2 - m ^ 2 = p.Vth * p.L * (p.Vth * p.L - 2 * m) := by ring
    nlinarith
  have hlt := one_div_lt_one_div_of_lt hm_sq (by linarith : m ^ 2 < (p.Vth * p.L - m) ^ 2)
  linarith

/-- Concrete witness for the negative radicand in `derivatives.tex` Eq. (9) on `paperLIFNeuron`
at $\bar{\mu} = 1/4 < V_{\mathrm{th}} L / 2 = 1/2$. -/
theorem paperLIFNeuron_firingStdStdLimit_radicand_neg :
    1 / (paperLIFNeuron.Vth * paperLIFNeuron.L - (1 / 4 : ℝ)) ^ 2 - 1 / (1 / 4 : ℝ) ^ 2 < 0 := by
  refine firingStdStdLimit_radicand_neg ?_ (by norm_num) ?_ <;>
    simp [paperLIFNeuron_def] <;> norm_num

/-- **Erratum repair at threshold $\bar{\mu} = V_{\mathrm{th}} L$** for `derivatives.tex` Eq. (9):
$\partial \sigma / \partial \bar{\sigma} \to +\infty$ as $\bar{\sigma} \to 0^+$. -/
theorem tendsto_deriv_firingStd_std_at_threshold_atTop {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ deriv (fun y ↦ firingStd p (p.Vth * p.L) y) s) (𝓝[>] 0) atTop := by
  obtain ⟨C₁, hC₁_pos, hrate_ev⟩ := eventually_firingRate_at_threshold_ge hp
  have hL : 0 < p.L := hp.1
  have hBL : 0 < (p.Vth - p.Vres) * Real.sqrt p.L :=
    mul_pos (sub_pos.mpr hp.2.1) (Real.sqrt_pos.mpr hL)
  have hlb_bot := tendsto_lowerBound_at_threshold_atBot hp
  have hdH_lim := tendsto_delta_H_at_threshold hp
  have hH0_pos : 0 < dawsonIntH 0 := dawsonIntH_pos 0
  let c_std : ℝ := Real.sqrt ((1 / C₁) ^ 3 * ((4 / p.L ^ 2) * dawsonIntH 0))
  let c_br : ℝ := 3 / (4 * p.L * C₁)
  have hc_std_pos : 0 < c_std := by dsimp [c_std]; positivity
  have hc_br_pos : 0 < c_br := by dsimp [c_br]; positivity
  let C_h : ℝ := (1 / 2) * (1 / ((p.Vth - p.Vres) * Real.sqrt p.L) ^ 2) / (dawsonIntH 0 / 2)
  have hC_h_pos : 0 < C_h := by dsimp [C_h]; positivity
  have hlb_bound : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (c_std * (c_br / 2)) * s ^ (-(3 / 8 : ℝ)) ≤
        deriv (fun y ↦ firingStd p (p.Vth * p.L) y) s := by
    filter_upwards [self_mem_nhdsWithin, hrate_ev,
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (eventually_lt_nhds zero_lt_one),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 4)).comp
        tendsto_inv_nhdsGT_zero).eventually (eventually_ge_atTop (2 * C_h / c_br)),
      (tendsto_neg_mul_dawsonG_atBot.comp hlb_bot).eventually
        (eventually_gt_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
      (tendsto_cube_mul_dawsonH_atBot.comp hlb_bot).eventually
        (eventually_lt_nhds (by norm_num : (1 / 8 : ℝ) < 1)),
      hdH_lim.eventually (eventually_gt_nhds (by linarith : dawsonIntH 0 / 2 < dawsonIntH 0))]
      with s (hs : 0 < s) hrate_ge _hs1 hsmall hneg_g hcube_h hdH_gt
    rw [deriv_firingStd_std hp (p.Vth * p.L) hs, upperBound_at_threshold]
    rw [upperBound_at_threshold] at hdH_gt
    set v := lowerBound p (p.Vth * p.L) s
    have hv_eq : v = -((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ :=
      lowerBound_at_threshold_eq hp s
    have hv_neg : v < 0 := by
      rw [hv_eq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hBL) (inv_pos.mpr hs)
    have hv_eq_inv : -v = ((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ := by rw [hv_eq]; ring
    have hneg_v_pos : 0 < -v := neg_pos.mpr hv_neg
    have hrate_nn : 0 ≤ firingRate p (p.Vth * p.L) s := (firingRate_pos hp _ hs).le
    have hdH_pos' : 0 < dawsonIntH 0 - dawsonIntH v := by
      have hlt := strictMono_dawsonIntH (lowerBound_lt_upperBound hp (p.Vth * p.L) hs)
      rw [upperBound_at_threshold] at hlt
      exact sub_pos.mpr hlt
    have hstd_ge : c_std * s ^ (3 / 8 : ℝ) ≤ firingStd p (p.Vth * p.L) s := by
      have hp3 : (s ^ (1 / 4 : ℝ)) ^ 3 = s ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
      have hsr_pow : Real.sqrt (s ^ (3 / 4 : ℝ)) = s ^ (3 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]; norm_num
      have hvar_ge : ((1 / C₁) ^ 3 * ((4 / p.L ^ 2) * dawsonIntH 0)) * s ^ (3 / 4 : ℝ) ≤
          firingVar p (p.Vth * p.L) s := by
        rw [firingVar_def, varISI_def, upperBound_at_threshold]
        have h3 := pow_le_pow_left₀ (by positivity) hrate_ge 3
        rw [mul_pow, hp3] at h3
        have hdH_ge : dawsonIntH 0 / 2 ≤ dawsonIntH 0 - dawsonIntH v := hdH_gt.le
        have hvar_prod : ((1 / C₁) ^ 3 * s ^ (3 / 4 : ℝ)) * ((8 / p.L ^ 2) * (dawsonIntH 0 / 2)) ≤
            firingRate p (p.Vth * p.L) s ^ 3 * ((8 / p.L ^ 2) * (dawsonIntH 0 - dawsonIntH v)) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_left hdH_ge (by positivity))
            (by positivity) (pow_nonneg hrate_nn 3)
        refine le_trans (le_of_eq ?_) hvar_prod
        ring
      rw [firingStd_def]
      calc c_std * s ^ (3 / 8 : ℝ)
          = Real.sqrt (((1 / C₁) ^ 3 * ((4 / p.L ^ 2) * dawsonIntH 0)) * s ^ (3 / 4 : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), hsr_pow]
        _ ≤ Real.sqrt (firingVar p (p.Vth * p.L) s) := Real.sqrt_le_sqrt hvar_ge
    have hh_le : (-v) * dawsonH v ≤ (1 / ((p.Vth - p.Vres) * Real.sqrt p.L) ^ 2) * s ^ 2 := by
      dsimp only [Function.comp_def] at hcube_h
      have h1 : (-v) ^ 3 * dawsonH v ≤ 1 := hcube_h.le
      have h2 : (-v) * dawsonH v ≤ 1 / (-v) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hneg_v_pos)]
        calc (-v) * dawsonH v * (-v) ^ 2 = (-v) ^ 3 * dawsonH v := by ring
          _ ≤ 1 := h1
      refine h2.trans_eq ?_
      rw [hv_eq_inv, mul_pow, inv_pow]
      field_simp [hBL.ne', hs.ne']
    have hbr2_le : (1 / 2) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v)) ≤ C_h * s ^ 2 := by
      have hden_ge : dawsonIntH 0 / 2 ≤ dawsonIntH 0 - dawsonIntH v := hdH_gt.le
      calc (1 / 2) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v))
          ≤ (1 / 2) * (((1 / ((p.Vth - p.Vres) * Real.sqrt p.L) ^ 2) * s ^ 2) /
              (dawsonIntH 0 / 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hh_le (by positivity) hden_ge)
              (by positivity)
        _ = C_h * s ^ 2 := by dsimp [C_h]; ring
    have hs74 : C_h * s ^ 2 ≤ (c_br / 2) * s ^ (1 / 4 : ℝ) := by
      dsimp only [Function.comp_def] at hsmall
      have hinv_le : s ^ (7 / 4 : ℝ) ≤ c_br / (2 * C_h) := by
        have hs74_pos : 0 < s ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hs _
        have h1 : (2 * C_h / c_br) ≤ (s ^ (7 / 4 : ℝ))⁻¹ := by
          simpa only [Real.inv_rpow hs.le] using hsmall
        have h2 := mul_le_mul_of_nonneg_right h1 hs74_pos.le
        rw [inv_mul_cancel₀ hs74_pos.ne', div_mul_eq_mul_div, div_le_one hc_br_pos] at h2
        exact (le_div_iff₀ (by positivity : 0 < 2 * C_h)).mpr (by linarith)
      have hpow_eq : s ^ 2 = s ^ (1 / 4 : ℝ) * s ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_add hs, show (1 / 4 : ℝ) + 7 / 4 = 2 by norm_num, Real.rpow_two]
      calc C_h * s ^ 2 = C_h * (s ^ (1 / 4 : ℝ) * s ^ (7 / 4 : ℝ)) := by rw [hpow_eq]
        _ ≤ C_h * (s ^ (1 / 4 : ℝ) * (c_br / (2 * C_h))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hs.le _)) hC_h_pos.le
        _ = (c_br / 2) * s ^ (1 / 4 : ℝ) := by field_simp [hC_h_pos.ne']
    have hbr_ge : (c_br / 2) * s ^ (1 / 4 : ℝ) ≤
        (3 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) -
          (1 / 2) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v)) := by
      dsimp only [Function.comp_def] at hneg_g
      have hmu3 : 0 ≤ (3 / p.L) * firingRate p (p.Vth * p.L) s :=
        mul_nonneg (by positivity) hrate_nn
      have h1 : c_br * s ^ (1 / 4 : ℝ) ≤
          (3 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) := by
        calc c_br * s ^ (1 / 4 : ℝ) = (3 / p.L) * ((1 / C₁) * s ^ (1 / 4 : ℝ)) * (1 / 4) := by
              dsimp [c_br]; ring
          _ ≤ (3 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrate_ge (by positivity)) hneg_g.le
                (by positivity) hmu3
      linarith
    have hrewrite :
        (3 / p.L) * (firingStd p (p.Vth * p.L) s / s) * firingRate p (p.Vth * p.L) s *
          (dawsonG 0 * 0 - dawsonG v * v) -
          (1 / 2) * (firingStd p (p.Vth * p.L) s / s) *
            ((dawsonH 0 * 0 - dawsonH v * v) / (dawsonIntH 0 - dawsonIntH v)) =
        (firingStd p (p.Vth * p.L) s / s) *
          ((3 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) -
            (1 / 2) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v))) := by ring
    rw [hrewrite]
    have hbr_nn : 0 ≤ (c_br / 2) * s ^ (1 / 4 : ℝ) := by positivity
    have hprod_ge : (c_std * s ^ (3 / 8 : ℝ) / s) * ((c_br / 2) * s ^ (1 / 4 : ℝ)) ≤
        (firingStd p (p.Vth * p.L) s / s) *
          ((3 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) -
            (1 / 2) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v))) :=
      mul_le_mul (div_le_div_of_nonneg_right hstd_ge hs.le) hbr_ge hbr_nn
        (div_nonneg (firingStd_pos hp _ hs).le hs.le)
    have hpow_comb : (c_std * s ^ (3 / 8 : ℝ) / s) * ((c_br / 2) * s ^ (1 / 4 : ℝ)) =
        (c_std * (c_br / 2)) * s ^ (-(3 / 8 : ℝ)) := by
      rw [mul_div_assoc, div_eq_mul_inv (s ^ (3 / 8 : ℝ)) s, ← Real.rpow_neg_one s]
      calc c_std * (s ^ (3 / 8 : ℝ) * s ^ (-1 : ℝ)) * (c_br / 2 * s ^ (1 / 4 : ℝ))
          = (c_std * (c_br / 2)) * ((s ^ (3 / 8 : ℝ) * s ^ (-1 : ℝ)) * s ^ (1 / 4 : ℝ)) := by ring
        _ = (c_std * (c_br / 2)) * s ^ (-(3 / 8 : ℝ)) := by
            rw [← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num
    exact hpow_comb.symm.le.trans hprod_ge
  exact tendsto_atTop_mono' (𝓝[>] 0) hlb_bound
    (Tendsto.const_mul_atTop (by positivity) (tendsto_inv_rpow_nhdsGT_zero (by norm_num)))

/-- **Counterexample to `algorithms/derivatives.tex` Eq. (9)** for any admissible `LIFNeuron`:
at $\bar{\mu} = V_{\mathrm{th}} L$, $\partial \sigma / \partial \bar{\sigma}$ does not converge
to any finite limit as $\bar{\sigma} \to 0^+$ (it diverges to $+\infty$). -/
theorem not_tendsto_deriv_firingStd_std_at_threshold_of_admissible {p : LIFNeuron}
    (hp : p.Admissible) (L₀ : ℝ) :
    ¬ Tendsto (fun s : ℝ ↦ deriv (fun y ↦ firingStd p (p.Vth * p.L) y) s) (𝓝[>] 0) (𝓝 L₀) := by
  intro hL₀
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [(tendsto_deriv_firingStd_std_at_threshold_atTop hp).eventually
      (eventually_ge_atTop (L₀ + 1)),
      hL₀.eventually (eventually_lt_nhds (by linarith : L₀ < L₀ + 1))] with s hge hlt
    linarith
  exact hev.exists.choose_spec

/-- **Counterexample to `algorithms/derivatives.tex` Eq. (9)**: for `paperLIFNeuron` at
$\bar{\mu} = V_{\mathrm{th}} L = 1$, $\partial \sigma / \partial \bar{\sigma}$ does NOT converge
to any finite limit $L_0$ (in particular not $0$) as $\bar{\sigma} \to 0^+$. -/
theorem not_tendsto_deriv_firingStd_std_at_threshold (L₀ : ℝ) :
    ¬ Tendsto (fun s : ℝ ↦
        deriv (fun y ↦ firingStd paperLIFNeuron (paperLIFNeuron.Vth * paperLIFNeuron.L) y) s)
      (𝓝[>] 0) (𝓝 L₀) :=
  not_tendsto_deriv_firingStd_std_at_threshold_of_admissible paperLIFNeuron_admissible L₀

/-! ### Eq. (10) threshold erratum (`m = p.Vth * p.L`): H(0) > π log 2 / 16 and ∂χ/∂m → -∞ -/

private theorem linearResponse_eq_factor {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    linearResponse p m s =
      (1 / Real.sqrt (2 * p.L)) * Real.sqrt (firingRate p m s) *
        ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) /
          Real.sqrt (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
  have hL : 0 < p.L := hp.1
  have hrate : 0 < firingRate p m s := firingRate_pos hp m hs
  have hdg : 0 < dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) :=
    sub_pos.mpr (strictMono_dawsonG (lowerBound_lt_upperBound hp m hs))
  have hdH : 0 < dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have hchi_sq : (linearResponse p m s) ^ 2 =
      (1 / (2 * p.L)) * firingRate p m s *
        ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) ^ 2 /
          (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
    rw [linearResponse_eq_closedForm hp m hs, mul_pow, div_pow s (firingStd p m s) 2,
      firingStd_sq hp m hs, firingVar_def, varISI_def]
    have hsqrt_sq : Real.sqrt p.L ^ 2 = p.L := Real.sq_sqrt hL.le
    field_simp [hs.ne', hL.ne', (Real.sqrt_pos.mpr hL).ne', hrate.ne', hdH.ne']
    rw [hsqrt_sq]; ring
  have hrhs_sq :
      ((1 / Real.sqrt (2 * p.L)) * Real.sqrt (firingRate p m s) *
        ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) /
          Real.sqrt (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)))) ^ 2 =
      (1 / (2 * p.L)) * firingRate p m s *
        ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) ^ 2 /
          (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
    rw [mul_pow, mul_pow, div_pow, div_pow, one_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * p.L),
      Real.sq_sqrt hrate.le, Real.sq_sqrt hdH.le]
  have hsq : (linearResponse p m s) ^ 2 =
      ((1 / Real.sqrt (2 * p.L)) * Real.sqrt (firingRate p m s) *
        ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) /
          Real.sqrt (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)))) ^ 2 := by
    rw [hchi_sq, hrhs_sq]
  nlinarith [linearResponse_pos hp m hs, show (0 : ℝ) <
    (1 / Real.sqrt (2 * p.L)) * Real.sqrt (firingRate p m s) *
      ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) /
        Real.sqrt (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) by positivity]

/-- **Erratum repair at threshold $\bar{\mu} = V_{\mathrm{th}} L$** for `derivatives.tex` Eq. (10):
using $H(0) > \frac{\pi \log 2}{16}$, $\partial \chi / \partial \bar{\mu} \to -\infty$ as
$\bar{\sigma} \to 0^+$. -/
theorem tendsto_deriv_linearResponse_mean_at_threshold_atBot {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ linearResponse p x s) (p.Vth * p.L)) (𝓝[>] 0) atBot := by
  obtain ⟨C₁, hC₁_pos, hrate_ev⟩ := eventually_firingRate_at_threshold_ge hp
  have hL : 0 < p.L := hp.1
  have hH0 : 0 < dawsonIntH 0 := dawsonIntH_pos 0
  let B_mean : ℝ → ℝ := fun s ↦
    (1 / (p.L ^ 2 * Real.sqrt 2)) * firingRate p (p.Vth * p.L) s *
      ((dawsonG 0 - dawsonG (lowerBound p (p.Vth * p.L) s)) ^ 2 /
        Real.sqrt (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s))) -
    (Real.sqrt 2 / p.L) *
      ((-lowerBound p (p.Vth * p.L) s) * dawsonG (lowerBound p (p.Vth * p.L) s) /
        Real.sqrt (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s))) +
    (1 / (2 * p.L * Real.sqrt 2)) *
      ((dawsonG 0 - dawsonG (lowerBound p (p.Vth * p.L) s)) *
        (dawsonH 0 - dawsonH (lowerBound p (p.Vth * p.L) s)) /
        ((dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s)) *
          Real.sqrt (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s))))
  let L_mean : ℝ :=
    (Real.pi * Real.log 2 / 16 - dawsonIntH 0) /
      (Real.sqrt 2 * p.L * (dawsonIntH 0 * Real.sqrt (dawsonIntH 0)))
  have hL_mean_neg : L_mean < 0 := by
    have hnum_neg : Real.pi * Real.log 2 / 16 - dawsonIntH 0 < 0 :=
      sub_neg.mpr dawsonIntH_zero_gt_pi_mul_log_two_div_sixteen
    have hden_pos : 0 < Real.sqrt 2 * p.L * (dawsonIntH 0 * Real.sqrt (dawsonIntH 0)) := by
      positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have hlb_bot := tendsto_lowerBound_at_threshold_atBot hp
  have hdg_lim := tendsto_delta_g_at_threshold hp
  have hdH_lim := tendsto_delta_H_at_threshold hp
  have hdh_lim := tendsto_delta_h_at_threshold hp
  have hB_lim : Tendsto B_mean (𝓝[>] 0) (𝓝 L_mean) := by
    have hdg0 : Tendsto (fun s : ℝ ↦ dawsonG 0 - dawsonG (lowerBound p (p.Vth * p.L) s))
        (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi / 2)) := by
      simpa only [upperBound_at_threshold] using hdg_lim
    have hdH0 : Tendsto (fun s : ℝ ↦ dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s))
        (𝓝[>] 0) (𝓝 (dawsonIntH 0)) := by
      simpa only [upperBound_at_threshold] using hdH_lim
    have hdh0 : Tendsto (fun s : ℝ ↦ dawsonH 0 - dawsonH (lowerBound p (p.Vth * p.L) s))
        (𝓝[>] 0) (𝓝 (dawsonH 0)) := by
      simpa only [upperBound_at_threshold] using hdh_lim
    have hsqrt_dH : Tendsto
        (fun s : ℝ ↦ Real.sqrt (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s)))
        (𝓝[>] 0) (𝓝 (Real.sqrt (dawsonIntH 0))) :=
      (Real.continuous_sqrt.tendsto (dawsonIntH 0)).comp hdH0
    have hT1 : Tendsto (fun s : ℝ ↦
        (1 / (p.L ^ 2 * Real.sqrt 2)) * firingRate p (p.Vth * p.L) s *
          ((dawsonG 0 - dawsonG (lowerBound p (p.Vth * p.L) s)) ^ 2 /
            Real.sqrt (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s))))
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := 1 / (p.L ^ 2 * Real.sqrt 2))).mul
        (tendsto_firingRate_weakFluct_at_threshold hp)).mul
        ((hdg0.pow 2).div hsqrt_dH (Real.sqrt_pos.mpr hH0).ne')
      simpa using h
    have hT2 : Tendsto (fun s : ℝ ↦
        (Real.sqrt 2 / p.L) *
          ((-lowerBound p (p.Vth * p.L) s) * dawsonG (lowerBound p (p.Vth * p.L) s) /
            Real.sqrt (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s))))
        (𝓝[>] 0) (𝓝 ((Real.sqrt 2 / p.L) * ((1 / 2) / Real.sqrt (dawsonIntH 0)))) :=
      (tendsto_const_nhds (x := Real.sqrt 2 / p.L)).mul
        ((tendsto_neg_mul_dawsonG_atBot.comp hlb_bot).div hsqrt_dH (Real.sqrt_pos.mpr hH0).ne')
    have hT3 : Tendsto (fun s : ℝ ↦
        (1 / (2 * p.L * Real.sqrt 2)) *
          ((dawsonG 0 - dawsonG (lowerBound p (p.Vth * p.L) s)) *
            (dawsonH 0 - dawsonH (lowerBound p (p.Vth * p.L) s)) /
            ((dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s)) *
              Real.sqrt (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s)))))
        (𝓝[>] 0) (𝓝 ((1 / (2 * p.L * Real.sqrt 2)) *
          ((Real.sqrt Real.pi / 2 * dawsonH 0) /
            (dawsonIntH 0 * Real.sqrt (dawsonIntH 0))))) :=
      (tendsto_const_nhds (x := 1 / (2 * p.L * Real.sqrt 2))).mul
        ((hdg0.mul hdh0).div (hdH0.mul hsqrt_dH)
          (mul_pos hH0 (Real.sqrt_pos.mpr hH0)).ne')
    refine tendsto_congr_lim ((hT1.sub hT2).add hT3) ?_
    dsimp [L_mean]
    rw [zero_sub, dawsonH_zero]
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hL.ne', hH0.ne', (Real.sqrt_pos.mpr hH0).ne',
      (Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [hsqrt2_sq, hpi_sq]; ring
  have heq_deriv : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      deriv (fun x ↦ linearResponse p x s) (p.Vth * p.L) =
        (Real.sqrt (firingRate p (p.Vth * p.L) s) / s) * B_mean s := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [deriv_linearResponse_mean hp (p.Vth * p.L) hs, linearResponse_eq_factor hp (p.Vth * p.L) hs,
      upperBound_at_threshold]
    have hdH_pos' : 0 < dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s) := by
      simpa only [upperBound_at_threshold] using
        sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp (p.Vth * p.L) hs))
    have hrate_pos' : 0 < firingRate p (p.Vth * p.L) s := firingRate_pos hp (p.Vth * p.L) hs
    have hsqrt_div : Real.sqrt (firingRate p (p.Vth * p.L) s /
        (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s))) =
        Real.sqrt (firingRate p (p.Vth * p.L) s) /
          Real.sqrt (dawsonIntH 0 - dawsonIntH (lowerBound p (p.Vth * p.L) s)) :=
      Real.sqrt_div hrate_pos'.le _
    have hsqrt_2L : Real.sqrt (2 * p.L) = Real.sqrt 2 * Real.sqrt p.L :=
      Real.sqrt_mul zero_le_two _
    rw [hsqrt_div, hsqrt_2L]
    have hsq_L : Real.sqrt p.L ^ 2 = p.L := Real.sq_sqrt hL.le
    dsimp [B_mean]
    field_simp [hs.ne', hL.ne', (Real.sqrt_pos.mpr hL).ne',
      (Real.sqrt_pos.mpr zero_lt_two).ne', hrate_pos'.ne', hdH_pos'.ne',
      (Real.sqrt_pos.mpr hdH_pos').ne']
    rw [hsq_L]; ring
  let c₀ : ℝ := (-L_mean / 2) * Real.sqrt (1 / C₁)
  have hnegL : 0 < -L_mean := neg_pos.mpr hL_mean_neg
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hub_bound : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      deriv (fun x ↦ linearResponse p x s) (p.Vth * p.L) ≤ -(c₀ * s ^ (-(7 / 8 : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin, hrate_ev, heq_deriv,
      hB_lim.eventually (eventually_le_nhds (by linarith : L_mean < L_mean / 2))] with
      s (hs : 0 < s) hrate_ge hder hBle
    have hsqrt_rate : Real.sqrt (1 / C₁) * s ^ (1 / 8 : ℝ) ≤
        Real.sqrt (firingRate p (p.Vth * p.L) s) := by
      have h1 := Real.sqrt_le_sqrt hrate_ge
      have hsr_pow : Real.sqrt (s ^ (1 / 4 : ℝ)) = s ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]; norm_num
      rwa [Real.sqrt_mul (by positivity), hsr_pow] at h1
    have hdiv_s : Real.sqrt (1 / C₁) * s ^ (-(7 / 8 : ℝ)) ≤
        Real.sqrt (firingRate p (p.Vth * p.L) s) / s := by
      have h1 := div_le_div_of_nonneg_right hsqrt_rate hs.le
      refine h1.trans_eq' ?_
      rw [mul_div_assoc, div_eq_mul_inv (s ^ (1 / 8 : ℝ)), ← Real.rpow_neg_one s,
        ← Real.rpow_add hs]
      norm_num
    have hB_neg : B_mean s ≤ L_mean / 2 := hBle
    have hneg_half : L_mean / 2 < 0 := by linarith
    have hmul_le : (Real.sqrt (firingRate p (p.Vth * p.L) s) / s) * B_mean s ≤
        (Real.sqrt (1 / C₁) * s ^ (-(7 / 8 : ℝ))) * (L_mean / 2) := by
      have h1 : (Real.sqrt (firingRate p (p.Vth * p.L) s) / s) * B_mean s ≤
          (Real.sqrt (firingRate p (p.Vth * p.L) s) / s) * (L_mean / 2) :=
        mul_le_mul_of_nonneg_left hB_neg (by positivity)
      have h2 : (Real.sqrt (firingRate p (p.Vth * p.L) s) / s) * (L_mean / 2) ≤
          (Real.sqrt (1 / C₁) * s ^ (-(7 / 8 : ℝ))) * (L_mean / 2) :=
        mul_le_mul_of_nonpos_right hdiv_s hneg_half.le
      linarith
    rw [hder]
    refine hmul_le.trans_eq ?_
    dsimp [c₀]; ring
  exact tendsto_atBot_mono' (𝓝[>] 0) hub_bound
    (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc₀_pos
      (tendsto_inv_rpow_nhdsGT_zero (by norm_num))))

/-- **Counterexample to `algorithms/derivatives.tex` Eq. (10)** for any admissible `LIFNeuron`:
at $\bar{\mu} = V_{\mathrm{th}} L$, $\partial \chi / \partial \bar{\mu}$ does not converge to
any finite limit (in particular not $0$) as $\bar{\sigma} \to 0^+$. -/
theorem not_tendsto_deriv_linearResponse_mean_at_threshold_zero_of_admissible {p : LIFNeuron}
    (hp : p.Admissible) (L₀ : ℝ) :
    ¬ Tendsto (fun s : ℝ ↦ deriv (fun x ↦ linearResponse p x s) (p.Vth * p.L))
      (𝓝[>] 0) (𝓝 L₀) := by
  intro hL₀
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [(tendsto_deriv_linearResponse_mean_at_threshold_atBot hp).eventually
      (eventually_le_atBot (L₀ - 1)),
      hL₀.eventually (eventually_gt_nhds (by linarith : L₀ - 1 < L₀))] with s hle hgt
    linarith
  exact hev.exists.choose_spec

/-- **Counterexample to `algorithms/derivatives.tex` Eq. (10)**: for `paperLIFNeuron` at
$\bar{\mu} = V_{\mathrm{th}} L = 1$, $\partial \chi / \partial \bar{\mu}$ does NOT converge to $0$
as $\bar{\sigma} \to 0^+$ (it diverges to $-\infty$). -/
theorem not_tendsto_deriv_linearResponse_mean_at_threshold_zero :
    ¬ Tendsto (fun s : ℝ ↦
        deriv (fun x ↦ linearResponse paperLIFNeuron x s)
          (paperLIFNeuron.Vth * paperLIFNeuron.L)) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_deriv_linearResponse_mean_at_threshold_zero_of_admissible
    paperLIFNeuron_admissible 0

/-! ### Eq. (11) threshold erratum (`m = p.Vth * p.L`): ∂χ/∂s → +∞ -/

/-- **Erratum repair at threshold $\bar{\mu} = V_{\mathrm{th}} L$** for `derivatives.tex` Eq. (11):
at the threshold boundary, `algorithms/derivatives.tex` line 73 claims
$\lim_{\bar{\sigma} \to 0} \partial \chi / \partial \bar{\sigma} = 0$. In fact,
$\lim_{\bar{\sigma} \to 0^+} \partial \chi / \partial \bar{\sigma} = +\infty$. -/
theorem tendsto_deriv_linearResponse_std_at_threshold_atTop {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ deriv (fun y ↦ linearResponse p (p.Vth * p.L) y) s) (𝓝[>] 0) atTop := by
  obtain ⟨C₁, hC₁_pos, hrate_ev⟩ := eventually_firingRate_at_threshold_ge hp
  have hL : 0 < p.L := hp.1
  have hBL : 0 < (p.Vth - p.Vres) * Real.sqrt p.L :=
    mul_pos (sub_pos.mpr hp.2.1) (Real.sqrt_pos.mpr hL)
  have hlb_eq : ∀ s : ℝ, lowerBound p (p.Vth * p.L) s =
      -((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ := lowerBound_at_threshold_eq hp
  have hlb_bot := tendsto_lowerBound_at_threshold_atBot hp
  have hdg_lim := tendsto_delta_g_at_threshold hp
  have hH0 : 0 < dawsonIntH 0 := dawsonIntH_pos 0
  let c_chi : ℝ :=
    (1 / Real.sqrt (2 * p.L)) * Real.sqrt (1 / C₁) *
      ((Real.sqrt Real.pi / 4) / Real.sqrt (dawsonIntH 0))
  let c_b1 : ℝ := 1 / (4 * p.L * C₁)
  let C_2 : ℝ := 1 / (2 * ((p.Vth - p.Vres) * Real.sqrt p.L) * (Real.sqrt Real.pi / 4))
  have hc_chi_pos : 0 < c_chi := by dsimp [c_chi]; positivity
  have hc_b1_pos : 0 < c_b1 := by dsimp [c_b1]; positivity
  have hC_2_pos : 0 < C_2 := by dsimp [C_2]; positivity
  have hlb_bound : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (c_chi * (c_b1 / 2)) * s ^ (-(5 / 8 : ℝ)) ≤
        deriv (fun y ↦ linearResponse p (p.Vth * p.L) y) s := by
    filter_upwards [self_mem_nhdsWithin, hrate_ev,
      hdg_lim.eventually (eventually_gt_nhds (by
        linarith [Real.sqrt_pos.mpr Real.pi_pos] : Real.sqrt Real.pi / 4 < Real.sqrt Real.pi / 2)),
      (tendsto_neg_mul_dawsonG_atBot.comp hlb_bot).eventually
        (eventually_gt_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_inv_nhdsGT_zero).eventually (eventually_ge_atTop (2 * C_2 / c_b1))] with
      s (hs : 0 < s) hrate_ge hdg_gt hneg_g hsmall
    rw [deriv_linearResponse_std hp (p.Vth * p.L) hs, upperBound_at_threshold]
    set v := lowerBound p (p.Vth * p.L) s
    have hv_eq : v = -((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ :=
      lowerBound_at_threshold_eq hp s
    have hv_neg : v < 0 := by
      rw [hv_eq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hBL) (inv_pos.mpr hs)
    have hneg_v_pos : 0 < -v := neg_pos.mpr hv_neg
    have hneg_v_eq : -v = ((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ := by rw [hv_eq]; ring
    have hdH_pos' : 0 < dawsonIntH 0 - dawsonIntH v := by
      simpa only [upperBound_at_threshold] using
        sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp (p.Vth * p.L) hs))
    have hdH_le : dawsonIntH 0 - dawsonIntH v ≤ dawsonIntH 0 := by
      linarith [dawsonIntH_pos v]
    have hsqrt_dH_le : Real.sqrt (dawsonIntH 0 - dawsonIntH v) ≤ Real.sqrt (dawsonIntH 0) :=
      Real.sqrt_le_sqrt hdH_le
    have hdg_ge : Real.sqrt Real.pi / 4 ≤ dawsonG 0 - dawsonG v := by
      simpa only [upperBound_at_threshold] using hdg_gt.le
    have hrate_nn : 0 ≤ firingRate p (p.Vth * p.L) s := (firingRate_pos hp _ hs).le
    have hg_nn : 0 ≤ dawsonG v := (dawsonG_pos v).le
    have hdg_nn : 0 ≤ dawsonG 0 - dawsonG v := by
      linarith [Real.sqrt_pos.mpr Real.pi_pos]
    have hH0_nn : 0 ≤ dawsonIntH 0 := hH0.le
    have hchi_ge : c_chi * s ^ (-(7 / 8 : ℝ)) ≤ linearResponse p (p.Vth * p.L) s / s := by
      rw [linearResponse_eq_factor hp (p.Vth * p.L) hs, upperBound_at_threshold]
      have hsqrt_rate : Real.sqrt (1 / C₁) * s ^ (1 / 8 : ℝ) ≤
          Real.sqrt (firingRate p (p.Vth * p.L) s) := by
        have h1 := Real.sqrt_le_sqrt hrate_ge
        have hsr_pow : Real.sqrt (s ^ (1 / 4 : ℝ)) = s ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]; norm_num
        rwa [Real.sqrt_mul (by positivity), hsr_pow] at h1
      have hdiv_s : Real.sqrt (1 / C₁) * s ^ (-(7 / 8 : ℝ)) ≤
          Real.sqrt (firingRate p (p.Vth * p.L) s) / s := by
        have h1 := div_le_div_of_nonneg_right hsqrt_rate hs.le
        refine h1.trans_eq' ?_
        rw [mul_div_assoc, div_eq_mul_inv (s ^ (1 / 8 : ℝ)), ← Real.rpow_neg_one s,
          ← Real.rpow_add hs]
        norm_num
      have hquot_ge : (Real.sqrt Real.pi / 4) / Real.sqrt (dawsonIntH 0) ≤
          (dawsonG 0 - dawsonG v) / Real.sqrt (dawsonIntH 0 - dawsonIntH v) :=
        div_le_div₀ (by positivity) hdg_ge (Real.sqrt_pos.mpr hdH_pos') hsqrt_dH_le
      calc c_chi * s ^ (-(7 / 8 : ℝ))
          = (1 / Real.sqrt (2 * p.L)) * (Real.sqrt (1 / C₁) * s ^ (-(7 / 8 : ℝ))) *
              ((Real.sqrt Real.pi / 4) / Real.sqrt (dawsonIntH 0)) := by dsimp [c_chi]; ring
        _ ≤ (1 / Real.sqrt (2 * p.L)) * (Real.sqrt (firingRate p (p.Vth * p.L) s) / s) *
              ((dawsonG 0 - dawsonG v) / Real.sqrt (dawsonIntH 0 - dawsonIntH v)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv_s (by positivity)) hquot_ge
              (by positivity) (by positivity)
        _ = ((1 / Real.sqrt (2 * p.L)) * Real.sqrt (firingRate p (p.Vth * p.L) s) *
              ((dawsonG 0 - dawsonG v) / Real.sqrt (dawsonIntH 0 - dawsonIntH v))) / s := by ring
    have hb1_ge : c_b1 * s ^ (1 / 4 : ℝ) ≤
        (1 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) := by
      dsimp only [Function.comp_def] at hneg_g
      have hmu1 : 0 ≤ (1 / p.L) * firingRate p (p.Vth * p.L) s :=
        mul_nonneg (by positivity) hrate_nn
      calc c_b1 * s ^ (1 / 4 : ℝ) = (1 / p.L) * ((1 / C₁) * s ^ (1 / 4 : ℝ)) * (1 / 4) := by
            dsimp [c_b1]; ring
        _ ≤ (1 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrate_ge (by positivity)) hneg_g.le
              (by positivity) hmu1
    have hasymp1 : |2 * v ^ 2 * dawsonG v + v| ≤ s / (2 * ((p.Vth - p.Vres) * Real.sqrt p.L)) := by
      have hlt := abs_dawsonG_sub_asymp_lt 1 hv_neg
      norm_num at hlt
      have hsum1 : dawsonGAsympSum 1 v = -1 / (2 * v) := by
        simp only [dawsonGAsympSum_def, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
        norm_num; ring
      have hcoeff1 : TauCeti.Real.erfcAsympCoeff 1 = 1 / 2 := by
        simp only [TauCeti.Real.erfcAsympCoeff_def]
        norm_num [Nat.doubleFactorial]
      rw [hsum1, hcoeff1] at hlt
      have heq_num : 2 * v ^ 2 * dawsonG v + v = 2 * v ^ 2 * (dawsonG v - -1 / (2 * v)) := by
        field_simp [hv_neg.ne]; ring
      rw [heq_num, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * v ^ 2)]
      have hmul_le := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ 2 * v ^ 2)
      refine hmul_le.trans_eq ?_
      have hneg_sq : v ^ 2 = (-v) ^ 2 := (neg_sq v).symm
      rw [hneg_sq, hneg_v_eq]
      field_simp [hBL.ne', hs.ne']
    have hb2_le : -(C_2 * s) ≤ (2 * v ^ 2 * dawsonG v + v) / (dawsonG 0 - dawsonG v) := by
      have habs_div : |(2 * v ^ 2 * dawsonG v + v) / (dawsonG 0 - dawsonG v)| ≤ C_2 * s := by
        rw [abs_div, abs_of_pos (by linarith [Real.sqrt_pos.mpr Real.pi_pos] :
          0 < dawsonG 0 - dawsonG v)]
        have h1 := div_le_div₀ (by positivity) hasymp1
          (by positivity : 0 < Real.sqrt Real.pi / 4) hdg_ge
        refine h1.trans_eq ?_
        dsimp [C_2]
        field_simp [hBL.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      exact neg_le_of_abs_le habs_div
    have hs34 : C_2 * s ≤ (c_b1 / 2) * s ^ (1 / 4 : ℝ) := by
      dsimp only [Function.comp_def] at hsmall
      have hinv_le : s ^ (3 / 4 : ℝ) ≤ c_b1 / (2 * C_2) := by
        have hs34_pos : 0 < s ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hs _
        have h1 : 2 * C_2 / c_b1 ≤ (s ^ (3 / 4 : ℝ))⁻¹ := by
          simpa only [Real.inv_rpow hs.le] using hsmall
        have h2 := mul_le_mul_of_nonneg_right h1 hs34_pos.le
        rw [inv_mul_cancel₀ hs34_pos.ne', div_mul_eq_mul_div, div_le_one hc_b1_pos] at h2
        exact (le_div_iff₀ (by positivity : 0 < 2 * C_2)).mpr (by linarith)
      have hpow_eq : s = s ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one s]
        rw [← Real.rpow_add hs]; norm_num
      calc C_2 * s = C_2 * (s ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ)) := by rw [← hpow_eq]
        _ ≤ C_2 * (s ^ (1 / 4 : ℝ) * (c_b1 / (2 * C_2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hs.le _)) hC_2_pos.le
        _ = (c_b1 / 2) * s ^ (1 / 4 : ℝ) := by field_simp [hC_2_pos.ne']
    have hb3_nn : 0 ≤ (1 / 2 : ℝ) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v)) := by
      have := dawsonH_pos v
      positivity
    have hbr_ge : (c_b1 / 2) * s ^ (1 / 4 : ℝ) ≤
        (1 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) +
          (2 * v ^ 2 * dawsonG v + v) / (dawsonG 0 - dawsonG v) +
          (1 / 2) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v)) := by
      linarith
    have hrewrite :
        (1 / 2) * (linearResponse p (p.Vth * p.L) s / firingRate p (p.Vth * p.L) s) *
            ((2 / p.L) * (firingRate p (p.Vth * p.L) s ^ 2 / s) *
              (dawsonG 0 * 0 - dawsonG v * v)) -
          (linearResponse p (p.Vth * p.L) s / s) *
            ((2 * 0 ^ 2 * dawsonG 0 - 2 * v ^ 2 * dawsonG v + 0 - v) / (dawsonG 0 - dawsonG v)) +
          (1 / 2) * (linearResponse p (p.Vth * p.L) s / s) *
            ((0 * dawsonH 0 - v * dawsonH v) / (dawsonIntH 0 - dawsonIntH v)) =
        (linearResponse p (p.Vth * p.L) s / s) *
          ((1 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) +
            (2 * v ^ 2 * dawsonG v + v) / (dawsonG 0 - dawsonG v) +
            (1 / 2) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v))) := by
      have hrate_ne : firingRate p (p.Vth * p.L) s ≠ 0 := (firingRate_pos hp (p.Vth * p.L) hs).ne'
      field_simp [hrate_ne]; ring
    rw [hrewrite]
    have hbr_nn : 0 ≤ (c_b1 / 2) * s ^ (1 / 4 : ℝ) := by positivity
    calc (c_chi * (c_b1 / 2)) * s ^ (-(5 / 8 : ℝ))
        = (c_chi * s ^ (-(7 / 8 : ℝ))) * ((c_b1 / 2) * s ^ (1 / 4 : ℝ)) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hs]; norm_num
      _ ≤ (linearResponse p (p.Vth * p.L) s / s) *
            ((1 / p.L) * firingRate p (p.Vth * p.L) s * ((-v) * dawsonG v) +
              (2 * v ^ 2 * dawsonG v + v) / (dawsonG 0 - dawsonG v) +
              (1 / 2) * ((-v) * dawsonH v / (dawsonIntH 0 - dawsonIntH v))) :=
          mul_le_mul hchi_ge hbr_ge hbr_nn (div_nonneg (linearResponse_pos hp _ hs).le hs.le)
  exact tendsto_atTop_mono' (𝓝[>] 0) hlb_bound
    (Tendsto.const_mul_atTop (by positivity) (tendsto_inv_rpow_nhdsGT_zero (by norm_num)))

/-- **Counterexample to `algorithms/derivatives.tex` Eq. (11)** for any admissible `LIFNeuron`:
at $\bar{\mu} = V_{\mathrm{th}} L$, $\partial \chi / \partial \bar{\sigma}$ does not converge to
any finite limit (in particular not $0$) as $\bar{\sigma} \to 0^+$. -/
theorem not_tendsto_deriv_linearResponse_std_at_threshold_zero_of_admissible {p : LIFNeuron}
    (hp : p.Admissible) (L₀ : ℝ) :
    ¬ Tendsto (fun s : ℝ ↦ deriv (fun y ↦ linearResponse p (p.Vth * p.L) y) s)
      (𝓝[>] 0) (𝓝 L₀) := by
  intro hL₀
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [(tendsto_deriv_linearResponse_std_at_threshold_atTop hp).eventually
      (eventually_ge_atTop (L₀ + 1)),
      hL₀.eventually (eventually_lt_nhds (by linarith : L₀ < L₀ + 1))] with s hge hlt
    linarith
  exact hev.exists.choose_spec

/-- **Counterexample to `algorithms/derivatives.tex` Eq. (11)**: for `paperLIFNeuron` at
$\bar{\mu} = V_{\mathrm{th}} L = 1$, $\partial \chi / \partial \bar{\sigma}$ does NOT converge to
$0$ as $\bar{\sigma} \to 0^+$ (it diverges to $+\infty$). -/
theorem not_tendsto_deriv_linearResponse_std_at_threshold_zero :
    ¬ Tendsto (fun s : ℝ ↦
        deriv (fun y ↦ linearResponse paperLIFNeuron (paperLIFNeuron.Vth * paperLIFNeuron.L) y) s)
      (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_deriv_linearResponse_std_at_threshold_zero_of_admissible
    paperLIFNeuron_admissible 0

end Papers.arxiv_2212_01480
