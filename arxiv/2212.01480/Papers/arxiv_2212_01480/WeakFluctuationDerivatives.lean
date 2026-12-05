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

public import Papers.arxiv_2212_01480.WeakFluctuationDerivSubthreshold

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weak-Fluctuation Derivative Limits of the Moment Neural Activation

Analytical weak-fluctuation limits ($\bar{\sigma} \to 0^+$) of all six first-order partial
derivatives $\partial \mu / \partial \bar{\mu}$, $\partial \mu / \partial \bar{\sigma}$,
$\partial \sigma / \partial \bar{\mu}$, $\partial \sigma / \partial \bar{\sigma}$,
$\partial \chi / \partial \bar{\mu}$, and $\partial \chi / \partial \bar{\sigma}$ of the moment
neural activation away from the threshold boundary $\bar{\mu} = V_{\mathrm{th}} L$
(`algorithms/derivatives.tex` Eqs. (7)–(11)). Subthreshold vanishing proofs are in
`WeakFluctuationDerivSubthreshold`, and threshold-boundary singularity counterexamples are in
`WeakFluctuationDerivThreshold`.

## Main declarations

- `Papers.«arxiv-2212.01480».weakFluctDerivFiringRateMeanLimit`,
  `Papers.«arxiv-2212.01480».weakFluctDerivFiringStdStdLimit`,
  `Papers.«arxiv-2212.01480».weakFluctDerivLinearResponseMeanLimit`: piecewise weak-fluctuation
  limit functions of $\partial \mu / \partial \bar{\mu}$,
  $\partial \sigma / \partial \bar{\sigma}$, and $\partial \chi / \partial \bar{\mu}$ as
  $\bar{\sigma} \to 0^+$, together with `_def` and $V_{\mathrm{res}} = 0$ specializations.
- `Papers.«arxiv-2212.01480».tendsto_deriv_firingRate_mean_weakFluct_of_gt`,
  `Papers.«arxiv-2212.01480».tendsto_deriv_firingRate_mean_weakFluct`,
  `Papers.«arxiv-2212.01480».tendsto_deriv_firingRate_std_weakFluct`,
  `Papers.«arxiv-2212.01480».tendsto_deriv_firingStd_mean_weakFluct`,
  `Papers.«arxiv-2212.01480».tendsto_deriv_firingStd_std_weakFluct`,
  `Papers.«arxiv-2212.01480».tendsto_deriv_linearResponse_mean_weakFluct`,
  `Papers.«arxiv-2212.01480».tendsto_deriv_linearResponse_std_weakFluct`:
  weak-fluctuation limits of all six partial derivatives away from threshold.

## Source correspondence

- `algorithms/derivatives.tex` (`arXiv:2212.01480v1`):
  - Appendix Eq. (7) (lines 42–47): `weakFluctDerivFiringRateMeanLimit`,
    `weakFluctDerivFiringRateMeanLimit_eq_of_vres_zero`,
    `tendsto_deriv_firingRate_mean_weakFluct_of_gt`,
    `tendsto_deriv_firingRate_mean_weakFluct`.
  - Appendix line 48: `tendsto_deriv_firingRate_std_weakFluct`.
  - Appendix Eq. (8) (lines 50–54): `tendsto_deriv_firingStd_mean_weakFluct`.
  - Appendix Eq. (9) (lines 55–60): `weakFluctDerivFiringStdStdLimit`,
    `weakFluctDerivFiringStdStdLimit_eq_of_vres_zero`,
    `tendsto_deriv_firingStd_std_weakFluct`.
  - Appendix Eq. (10) (lines 62–70): `weakFluctDerivLinearResponseMeanLimit`,
    `weakFluctDerivLinearResponseMeanLimit_eq_of_vres_zero`,
    `tendsto_deriv_linearResponse_mean_weakFluct`.
  - Appendix Eq. (11) (lines 71–74): `tendsto_deriv_linearResponse_std_weakFluct`.

## Formalization notes

See `WeakFluctuationDerivThreshold` and `README.md#formalization-notes` for threshold-boundary
singularities and
`derivatives.tex` line 45 (`V` typo for `V_{\rm th}`) and Eq. (9) radicand sign on
$(-\infty, \tfrac{1}{2}V_{\mathrm{th}} L) \setminus \{0\}$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2212_01480

/-! ### Weak-fluctuation derivative limit definitions (`derivatives.tex` Eqs. (7), (9), (10)) -/

/-- Analytical weak-fluctuation limit
$\lim_{\bar{\sigma} \to 0^+} \partial \mu / \partial \bar{\mu}$ (`derivatives.tex` lines 42–47,
generalized to arbitrary reset potential $V_{\mathrm{res}}$). -/
@[expose] def weakFluctDerivFiringRateMeanLimit (p : LIFNeuron) (m : ℝ) : ℝ :=
  if m ≤ p.Vth * p.L then 0
  else ((p.Vth - p.Vres) * (weakFluctFiringRateLimit p m) ^ 2) /
    ((m - p.Vth * p.L) * (m - p.Vres * p.L))

/-- Unfolding lemma for `weakFluctDerivFiringRateMeanLimit`. -/
theorem weakFluctDerivFiringRateMeanLimit_def (p : LIFNeuron) (m : ℝ) :
    weakFluctDerivFiringRateMeanLimit p m =
      if m ≤ p.Vth * p.L then 0
      else ((p.Vth - p.Vres) * (weakFluctFiringRateLimit p m) ^ 2) /
        ((m - p.Vth * p.L) * (m - p.Vres * p.L)) := rfl

/-- Specialization of `weakFluctDerivFiringRateMeanLimit` when `p.Vres = 0`, matching
`derivatives.tex` line 45. -/
theorem weakFluctDerivFiringRateMeanLimit_eq_of_vres_zero {p : LIFNeuron}
    {m : ℝ} (hv : p.Vres = 0) (hm : p.Vth * p.L < m) :
    weakFluctDerivFiringRateMeanLimit p m =
      (p.Vth * (weakFluctFiringRateLimit p m) ^ 2) / (m * (m - p.Vth * p.L)) := by
  rw [weakFluctDerivFiringRateMeanLimit_def]
  simp only [not_le.mpr hm, ↓reduceIte, hv, sub_zero, zero_mul]
  ring

/-- Analytical weak-fluctuation limit
$\lim_{\bar{\sigma} \to 0^+} \partial \sigma / \partial \bar{\sigma}$ (`derivatives.tex` lines
55–60, generalized to arbitrary reset potential $V_{\mathrm{res}}$). -/
@[expose] def weakFluctDerivFiringStdStdLimit (p : LIFNeuron) (m : ℝ) : ℝ :=
  if m ≤ p.Vth * p.L then 0
  else (1 / Real.sqrt (2 * p.L)) *
    (weakFluctFiringRateLimit p m * Real.sqrt (weakFluctFiringRateLimit p m)) *
    Real.sqrt (1 / (m - p.Vth * p.L) ^ 2 - 1 / (m - p.Vres * p.L) ^ 2)

/-- Unfolding lemma for `weakFluctDerivFiringStdStdLimit`. -/
theorem weakFluctDerivFiringStdStdLimit_def (p : LIFNeuron) (m : ℝ) :
    weakFluctDerivFiringStdStdLimit p m =
      if m ≤ p.Vth * p.L then 0
      else (1 / Real.sqrt (2 * p.L)) *
        (weakFluctFiringRateLimit p m * Real.sqrt (weakFluctFiringRateLimit p m)) *
        Real.sqrt (1 / (m - p.Vth * p.L) ^ 2 - 1 / (m - p.Vres * p.L) ^ 2) := rfl

/-- Specialization of `weakFluctDerivFiringStdStdLimit` when `p.Vres = 0`, matching
`derivatives.tex` line 59 verbatim. -/
theorem weakFluctDerivFiringStdStdLimit_eq_of_vres_zero {p : LIFNeuron}
    {m : ℝ} (hv : p.Vres = 0) (hm : p.Vth * p.L < m) :
    weakFluctDerivFiringStdStdLimit p m =
      (1 / Real.sqrt (2 * p.L)) *
        (weakFluctFiringRateLimit p m * Real.sqrt (weakFluctFiringRateLimit p m)) *
        Real.sqrt (1 / (p.Vth * p.L - m) ^ 2 - 1 / m ^ 2) := by
  rw [weakFluctDerivFiringStdStdLimit_def]
  simp only [not_le.mpr hm, ↓reduceIte, hv, zero_mul, sub_zero,
    show (m - p.Vth * p.L) ^ 2 = (p.Vth * p.L - m) ^ 2 by ring]

/-- Analytical weak-fluctuation limit
$\lim_{\bar{\sigma} \to 0^+} \partial \chi / \partial \bar{\mu}$ (`derivatives.tex` lines 62–70,
generalized to arbitrary reset potential $V_{\mathrm{res}}$). -/
@[expose] def weakFluctDerivLinearResponseMeanLimit (p : LIFNeuron) (m : ℝ) : ℝ :=
  if m ≤ p.Vth * p.L then 0
  else (1 / Real.sqrt (2 * p.L)) *
    (1 / Real.sqrt (weakFluctFiringRateLimit p m *
      ((2 * m - (p.Vth + p.Vres) * p.L) / ((p.Vth - p.Vres) * p.L)))) *
    weakFluctDerivFiringRateMeanLimit p m -
    Real.sqrt (2 / p.L) * (1 / ((p.Vth - p.Vres) * p.L)) *
      Real.sqrt (weakFluctFiringRateLimit p m) *
      (((2 * m - (p.Vth + p.Vres) * p.L) / ((p.Vth - p.Vres) * p.L)) ^ (-(3 / 2 : ℝ)))

/-- Unfolding lemma for `weakFluctDerivLinearResponseMeanLimit`. -/
theorem weakFluctDerivLinearResponseMeanLimit_def (p : LIFNeuron) (m : ℝ) :
    weakFluctDerivLinearResponseMeanLimit p m =
      if m ≤ p.Vth * p.L then 0
      else (1 / Real.sqrt (2 * p.L)) *
        (1 / Real.sqrt (weakFluctFiringRateLimit p m *
          ((2 * m - (p.Vth + p.Vres) * p.L) / ((p.Vth - p.Vres) * p.L)))) *
        weakFluctDerivFiringRateMeanLimit p m -
        Real.sqrt (2 / p.L) * (1 / ((p.Vth - p.Vres) * p.L)) *
          Real.sqrt (weakFluctFiringRateLimit p m) *
          (((2 * m - (p.Vth + p.Vres) * p.L) / ((p.Vth - p.Vres) * p.L)) ^ (-(3 / 2 : ℝ))) := rfl

/-- Specialization of `weakFluctDerivLinearResponseMeanLimit` when `p.Vres = 0`, matching
`derivatives.tex` lines 66–68 verbatim. -/
theorem weakFluctDerivLinearResponseMeanLimit_eq_of_vres_zero {p : LIFNeuron} (hp : p.Admissible)
    {m : ℝ} (hv : p.Vres = 0) (hm : p.Vth * p.L < m) :
    weakFluctDerivLinearResponseMeanLimit p m =
      (1 / Real.sqrt (2 * p.L)) *
        (1 / Real.sqrt (weakFluctFiringRateLimit p m * (2 / (p.Vth * p.L) * m - 1))) *
        weakFluctDerivFiringRateMeanLimit p m -
      Real.sqrt (2 / p.L) * (1 / (p.Vth * p.L)) *
        Real.sqrt (weakFluctFiringRateLimit p m) *
        ((2 / (p.Vth * p.L) * m - 1) ^ (-(3 / 2 : ℝ))) := by
  rw [weakFluctDerivLinearResponseMeanLimit_def]
  simp only [not_le.mpr hm, ↓reduceIte, hv, sub_zero, add_zero]
  have hVL_ne : (p.Vth * p.L) ≠ 0 := (mul_pos (by linarith [hp.2.1]) hp.1).ne'
  rw [show (2 * m - p.Vth * p.L) / (p.Vth * p.L) = 2 / (p.Vth * p.L) * m - 1 by
    rw [sub_div, div_self hVL_ne]; ring]

/-! ### Shared asymptotic helpers at `-∞` (`atBot`) -/

private theorem tendsto_congr_lim {α β : Type*} [TopologicalSpace β] {f : α → β} {l : Filter α}
    {a b : β} (h : Tendsto f l (𝓝 a)) (hab : a = b) : Tendsto f l (𝓝 b) := hab ▸ h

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

private theorem tendsto_sq_mul_add_half_dawsonG_atBot :
    Tendsto (fun x : ℝ ↦ x ^ 2 * (x * dawsonG x + 1 / 2)) atBot (𝓝 (1 / 4)) :=
  tendsto_of_eventually_eq_const_add (fun x ↦ x ^ 2 * (x * dawsonGAsympSum 2 x + 1 / 2))
    (by simpa using (tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 3) (m := 5) (by omega)
          (isBigO_dawsonG_sub_asymp 2)).neg)
    (fun _ ↦ by ring)
    (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
        simp only [dawsonGAsympSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add]
        norm_num [Nat.doubleFactorial]; field_simp [hx.ne]; ring)

private theorem tendsto_sq_mul_quad_dawsonG_atBot :
    Tendsto (fun x : ℝ ↦ (-x) ^ 2 * (2 * x ^ 2 * dawsonG x + x + dawsonG x)) atBot (𝓝 0) := by
  have hmain : Tendsto
      (fun x : ℝ ↦ (-x) ^ 2 * (2 * x ^ 2 * dawsonGAsympSum 2 x + x + dawsonGAsympSum 2 x))
      atBot (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1 / 4 : ℝ))).div_atBot tendsto_id).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simp only [dawsonGAsympSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]
    norm_num [Nat.doubleFactorial]; field_simp [hx.ne]; ring
  rw [show (fun x : ℝ ↦ (-x) ^ 2 * (2 * x ^ 2 * dawsonG x + x + dawsonG x)) =
      fun x ↦ (-x) ^ 2 * (2 * x ^ 2 * dawsonGAsympSum 2 x + x + dawsonGAsympSum 2 x) +
        2 * ((-x) ^ 4 * (dawsonG x - dawsonGAsympSum 2 x)) +
        (-x) ^ 2 * (dawsonG x - dawsonGAsympSum 2 x) by ext x; ring]
  simpa using (hmain.add ((tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 4) (m := 5) (by omega)
    (isBigO_dawsonG_sub_asymp 2)).const_mul 2)).add
    (tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 2) (m := 5) (by omega)
      (isBigO_dawsonG_sub_asymp 2))

private theorem tendsto_dawsonG_atBot : Tendsto dawsonG atBot (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Tendsto.const_mul_atTop two_pos tendsto_neg_atBot_atTop))
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (dawsonG_pos x).le]
  convert (dawsonG_lt_inv_two_mul_neg hx).le using 2; ring

private theorem tendsto_cube_mul_dawsonH_atBot :
    Tendsto (fun x : ℝ ↦ (-x) ^ 3 * dawsonH x) atBot (𝓝 (1 / 8)) :=
  tendsto_of_eventually_eq_const_add (fun x ↦ (-x) ^ 3 * dawsonHAsympSum 1 x)
    (tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 3) (m := 5) (by omega)
      (isBigO_dawsonH_sub_asymp 1)) (fun _ ↦ by ring)
    (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
        simp only [dawsonHAsympSum_def, Finset.range_one, Finset.sum_singleton, dawsonHCoeff_zero]
        norm_num; field_simp [hx.ne])

private theorem tendsto_sq_mul_dawsonIntH_atBot :
    Tendsto (fun x : ℝ ↦ x ^ 2 * dawsonIntH x) atBot (𝓝 (1 / 16)) :=
  tendsto_of_eventually_eq_const_add (fun x ↦ x ^ 2 * dawsonIntHAsympSum 1 x)
    (tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 2) (m := 4) (by omega)
      (isBigO_dawsonIntH_sub_asymp 1)) (fun _ ↦ by ring)
    (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
        simp only [dawsonIntHAsympSum_def, Finset.range_one, Finset.sum_singleton,
          dawsonHCoeff_zero]
        norm_num; field_simp [hx.ne])

private theorem tendsto_cube_mul_xh_plus_twoH_atBot :
    Tendsto (fun x : ℝ ↦ (-x) ^ 3 * (x * dawsonH x + 2 * dawsonIntH x)) atBot (𝓝 0) :=
  tendsto_of_eventually_eq_const_add
    (fun x ↦ (-x) ^ 3 * (x * dawsonHAsympSum 1 x + 2 * dawsonIntHAsympSum 1 x))
    (by simpa using (tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 4) (m := 5) (by omega)
          (isBigO_dawsonH_sub_asymp 1)).neg.add
          ((tendsto_neg_pow_mul_sub_of_isBigO_atBot (k := 3) (m := 4) (by omega)
            (isBigO_dawsonIntH_sub_asymp 1)).const_mul 2)) (fun _ ↦ by ring)
    (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
        simp only [dawsonHAsympSum_def, dawsonIntHAsympSum_def, Finset.range_one,
          Finset.sum_singleton, dawsonHCoeff_zero]
        norm_num; field_simp [hx.ne]; exact Or.inr (by norm_num))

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

private theorem tendsto_bound_div_pow_atBot {p : LIFNeuron} (hp : p.Admissible) {f : ℝ → ℝ}
    {k : ℕ} {L₀ C : ℝ} (hC : 0 < C)
    (hf : Tendsto (fun x : ℝ ↦ (-x) ^ k * f x) atBot (𝓝 L₀))
    {b : ℝ → ℝ} (hb : ∀ s : ℝ, b s = -C / (Real.sqrt p.L * s)) :
    Tendsto (fun s : ℝ ↦ f (b s) / s ^ k) (𝓝[>] 0) (𝓝 (L₀ * (Real.sqrt p.L / C) ^ k)) := by
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (Real.sqrt p.L / C) ^ k * ((-b s) ^ k * f (b s)) = f (b s) / s ^ k := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hcancel : (Real.sqrt p.L / C) * (-b s) = s⁻¹ := by
      rw [hb]; field_simp [(Real.sqrt_pos.mpr hp.1).ne', hC.ne', hs.ne']
    rw [← mul_assoc, ← mul_pow, hcancel, inv_pow, div_eq_mul_inv, mul_comm]
  exact Tendsto.congr' hev (tendsto_congr_lim
    ((hf.comp ((tendsto_neg_div_sqrtL_s_atBot hp hC).congr fun s ↦ (hb s).symm)).const_mul
      ((Real.sqrt p.L / C) ^ k)) (mul_comm _ _))

private theorem tendsto_sub_div_pow_atBot {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) {f : ℝ → ℝ} {k : ℕ} {L₀ : ℝ}
    (hf : Tendsto (fun x : ℝ ↦ (-x) ^ k * f x) atBot (𝓝 L₀)) :
    Tendsto (fun s : ℝ ↦ (f (upperBound p m s) - f (lowerBound p m s)) / s ^ k) (𝓝[>] 0)
      (𝓝 (L₀ * ((Real.sqrt p.L / (m - p.Vth * p.L)) ^ k -
        (Real.sqrt p.L / (m - p.Vres * p.L)) ^ k))) := by
  have hm_res : p.Vres * p.L < m := by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1]
  have h1 := tendsto_bound_div_pow_atBot hp (sub_pos.mpr hm) hf (b := upperBound p m)
    (fun _ ↦ by rw [upperBound_def]; ring)
  have h2 := tendsto_bound_div_pow_atBot hp (sub_pos.mpr hm_res) hf (b := lowerBound p m)
    (fun _ ↦ by rw [lowerBound_def]; ring)
  exact tendsto_congr_lim ((h1.sub h2).congr fun _ ↦ by ring) (by ring)

/-! ### Suprathreshold regime (`p.Vth * p.L < m`) and unified weak-fluctuation limits -/

private theorem suprathreshold_pos_aux {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    0 < p.L ∧ 0 < m - p.Vth * p.L ∧ 0 < m - p.Vres * p.L ∧
      0 < (p.Vth - p.Vres) * p.L ∧ 0 < 2 * m - (p.Vth + p.Vres) * p.L := by
  have hm_res : p.Vres * p.L < m := by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1]
  exact ⟨hp.1, sub_pos.mpr hm, sub_pos.mpr hm_res,
    mul_pos (sub_pos.mpr hp.2.1) hp.1, by linarith⟩

private theorem eq_of_sq_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private theorem weakFluctFiringRateLimit_pos_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) : 0 < weakFluctFiringRateLimit p m := by
  have hm_res : p.Vres * p.L < m := by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1]
  rw [weakFluctFiringRateLimit_def]; simp only [not_le.mpr hm, ↓reduceIte]
  have hlog_neg : Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)) < 0 :=
    Real.log_neg (div_pos (sub_pos.mpr hm) (sub_pos.mpr hm_res))
      ((div_lt_one (sub_pos.mpr hm_res)).mpr (by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1]))
  exact one_div_pos.mpr
    (by linarith [hp.2.2, mul_pos (one_div_pos.mpr hp.1) (neg_pos.mpr hlog_neg)])

private theorem tendsto_dg_div_s_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) / s)
      (𝓝[>] 0) (𝓝 ((Real.sqrt p.L / 2) *
        ((p.Vth - p.Vres) * p.L / ((m - p.Vth * p.L) * (m - p.Vres * p.L))))) := by
  have hA : m - p.Vth * p.L ≠ 0 := (sub_pos.mpr hm).ne'
  have hB : m - p.Vres * p.L ≠ 0 :=
    (sub_pos.mpr (by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1] : p.Vres * p.L < m)).ne'
  have h := tendsto_sub_div_pow_atBot hp hm (f := dawsonG) (k := 1)
    (tendsto_neg_mul_dawsonG_atBot.congr fun _ ↦ by ring)
  simp only [pow_one] at h
  refine tendsto_congr_lim h ?_
  rw [show (p.Vth - p.Vres) * p.L = (m - p.Vres * p.L) - (m - p.Vth * p.L) by ring]
  generalize m - p.Vth * p.L = A at hA ⊢; generalize m - p.Vres * p.L = B at hB ⊢
  field_simp [hA, hB]

private theorem tendsto_udg_div_s2_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ (upperBound p m s * dawsonG (upperBound p m s) -
        lowerBound p m s * dawsonG (lowerBound p m s)) / s ^ 2) (𝓝[>] 0)
      (𝓝 ((p.L / 4) * ((p.Vth - p.Vres) * p.L * (2 * m - (p.Vth + p.Vres) * p.L) /
          ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2)))) := by
  have hA : m - p.Vth * p.L ≠ 0 := (sub_pos.mpr hm).ne'
  have hB : m - p.Vres * p.L ≠ 0 :=
    (sub_pos.mpr (by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1] : p.Vres * p.L < m)).ne'
  have h := tendsto_sub_div_pow_atBot hp hm (f := fun x : ℝ ↦ x * dawsonG x + 1 / 2) (k := 2)
    (tendsto_sq_mul_add_half_dawsonG_atBot.congr fun _ ↦ by ring)
  refine tendsto_congr_lim (h.congr' (by filter_upwards with _; ring)) ?_
  rw [div_pow, div_pow, Real.sq_sqrt hp.1.le,
    show (p.Vth - p.Vres) * p.L = (m - p.Vres * p.L) - (m - p.Vth * p.L) by ring,
    show 2 * m - (p.Vth + p.Vres) * p.L = (m - p.Vres * p.L) + (m - p.Vth * p.L) by ring]
  generalize m - p.Vth * p.L = A at hA ⊢; generalize m - p.Vres * p.L = B at hB ⊢
  field_simp [hA, hB]; ring

private theorem tendsto_dH_div_s2_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2)
      (𝓝[>] 0) (𝓝 ((p.L / 16) * ((p.Vth - p.Vres) * p.L * (2 * m - (p.Vth + p.Vres) * p.L) /
        ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2)))) := by
  have hA : m - p.Vth * p.L ≠ 0 := (sub_pos.mpr hm).ne'
  have hB : m - p.Vres * p.L ≠ 0 :=
    (sub_pos.mpr (by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1] : p.Vres * p.L < m)).ne'
  have h := tendsto_sub_div_pow_atBot hp hm (f := dawsonIntH) (k := 2)
    (tendsto_sq_mul_dawsonIntH_atBot.congr fun _ ↦ by ring)
  refine tendsto_congr_lim h ?_
  rw [div_pow, div_pow, Real.sq_sqrt hp.1.le,
    show (p.Vth - p.Vres) * p.L = (m - p.Vres * p.L) - (m - p.Vth * p.L) by ring,
    show 2 * m - (p.Vth + p.Vres) * p.L = (m - p.Vres * p.L) + (m - p.Vth * p.L) by ring]
  generalize m - p.Vth * p.L = A at hA ⊢; generalize m - p.Vres * p.L = B at hB ⊢
  field_simp [hA, hB]; ring

private theorem tendsto_dh_div_s3_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) / s ^ 3)
      (𝓝[>] 0) (𝓝 ((1 / 8) * ((Real.sqrt p.L / (m - p.Vth * p.L)) ^ 3 -
        (Real.sqrt p.L / (m - p.Vres * p.L)) ^ 3))) :=
  tendsto_sub_div_pow_atBot hp hm (k := 3) tendsto_cube_mul_dawsonH_atBot

private theorem tendsto_udh_div_dH_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ (upperBound p m s * dawsonH (upperBound p m s) -
        lowerBound p m s * dawsonH (lowerBound p m s)) /
        (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) (𝓝[>] 0) (𝓝 (-2)) := by
  have hm_res : p.Vres * p.L < m := by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1]
  have hA : 0 < m - p.Vth * p.L := sub_pos.mpr hm
  have hB : 0 < m - p.Vres * p.L := sub_pos.mpr hm_res
  have hBA : 0 < (p.Vth - p.Vres) * p.L := mul_pos (sub_pos.mpr hp.2.1) hp.1
  have hBpA : 0 < 2 * m - (p.Vth + p.Vres) * p.L := by linarith
  have hL : 0 < p.L := hp.1
  have hbot : Tendsto (fun x : ℝ ↦ (-x) ^ 2 * (x * dawsonH x)) atBot (𝓝 (-(1 / 8))) := by
    rw [show (fun x : ℝ ↦ (-x) ^ 2 * (x * dawsonH x)) = fun x ↦ -((-x) ^ 3 * dawsonH x) by
      ext; ring]
    exact tendsto_cube_mul_dawsonH_atBot.neg
  have hnum := tendsto_sub_div_pow_atBot hp hm (f := fun x : ℝ ↦ x * dawsonH x) (k := 2) hbot
  have hQ_pos0 : 0 < (p.Vth - p.Vres) * p.L * (2 * m - (p.Vth + p.Vres) * p.L) /
      ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2) := by positivity
  generalize hQH_eq : (p.Vth - p.Vres) * p.L * (2 * m - (p.Vth + p.Vres) * p.L) /
      ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2) = Q_H at hQ_pos0 ⊢
  have hnum_s2 : Tendsto (fun s : ℝ ↦ (upperBound p m s * dawsonH (upperBound p m s) -
        lowerBound p m s * dawsonH (lowerBound p m s)) / s ^ 2)
      (𝓝[>] 0) (𝓝 (-(p.L / 8) * Q_H)) := by
    refine tendsto_congr_lim hnum ?_
    rw [← hQH_eq, div_pow, div_pow, Real.sq_sqrt hp.1.le,
      show (p.Vth - p.Vres) * p.L = (m - p.Vres * p.L) - (m - p.Vth * p.L) by ring,
      show 2 * m - (p.Vth + p.Vres) * p.L = (m - p.Vres * p.L) + (m - p.Vth * p.L) by ring]
    generalize m - p.Vth * p.L = A at hA ⊢; generalize m - p.Vres * p.L = B at hB ⊢
    field_simp [hA.ne', hB.ne']; ring
  have hD_pos : 0 < (p.L / 16) * Q_H := by positivity
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      ((upperBound p m s * dawsonH (upperBound p m s) -
        lowerBound p m s * dawsonH (lowerBound p m s)) / s ^ 2) /
        ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2) =
      (upperBound p m s * dawsonH (upperBound p m s) -
        lowerBound p m s * dawsonH (lowerBound p m s)) /
        (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp [hs.ne']
  refine Tendsto.congr' hev (tendsto_congr_lim
    (hnum_s2.div (by simpa [hQH_eq] using tendsto_dH_div_s2_of_gt hp hm) hD_pos.ne') ?_)
  field_simp [hL.ne', hQ_pos0.ne']; ring

private theorem tendsto_firingStd_div_s_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ firingStd p m s / s) (𝓝[>] 0)
      (𝓝 (weakFluctDerivFiringStdStdLimit p m)) := by
  have hm_res : p.Vres * p.L < m := by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1]
  have hA : 0 < m - p.Vth * p.L := sub_pos.mpr hm
  have hB : 0 < m - p.Vres * p.L := sub_pos.mpr hm_res
  have hBA : 0 < (p.Vth - p.Vres) * p.L := mul_pos (sub_pos.mpr hp.2.1) hp.1
  have hBpA : 0 < 2 * m - (p.Vth + p.Vres) * p.L := by linarith
  have hL : 0 < p.L := hp.1
  have hmu_pos := weakFluctFiringRateLimit_pos_of_gt hp hm
  have hlim_nonneg : 0 ≤ weakFluctDerivFiringStdStdLimit p m := by
    rw [weakFluctDerivFiringStdStdLimit_def]; simp only [not_le.mpr hm, ↓reduceIte]; positivity
  have hsq_lim : Tendsto (fun s : ℝ ↦ (firingStd p m s / s) ^ 2) (𝓝[>] 0)
      (𝓝 ((weakFluctDerivFiringStdStdLimit p m) ^ 2)) := by
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (8 / p.L ^ 2) * (firingRate p m s) ^ 3 *
          ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2) =
        (firingStd p m s / s) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [div_pow, firingStd_sq hp m hs, firingVar_def, varISI_def]; field_simp [hL.ne', hs.ne']
    refine Tendsto.congr' hev (tendsto_congr_lim (((tendsto_const_nhds (x := (8 / p.L ^ 2))).mul
        ((tendsto_firingRate_weakFluct_of_gt hp hm).pow 3)).mul (tendsto_dH_div_s2_of_gt hp hm)) ?_)
    rw [weakFluctDerivFiringStdStdLimit_def]; simp only [not_le.mpr hm, ↓reduceIte, mul_pow]
    have hdiff_nn : 0 ≤ 1 / (m - p.Vth * p.L) ^ 2 - 1 / (m - p.Vres * p.L) ^ 2 :=
      sub_nonneg.mpr
        (one_div_le_one_div_of_le (sq_pos_of_pos hA) (pow_le_pow_left₀ hA.le (by linarith) 2))
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hmu_pos.le,
      Real.sq_sqrt hdiff_nn,
      show (p.Vth - p.Vres) * p.L = (m - p.Vres * p.L) - (m - p.Vth * p.L) by ring,
      show 2 * m - (p.Vth + p.Vres) * p.L = (m - p.Vres * p.L) + (m - p.Vth * p.L) by ring]
    generalize m - p.Vth * p.L = A at hA ⊢; generalize m - p.Vres * p.L = B at hB ⊢
    field_simp [hL.ne', hA.ne', hB.ne']; ring
  have hsqrt :=
    (Real.continuous_sqrt.tendsto ((weakFluctDerivFiringStdStdLimit p m) ^ 2)).comp hsq_lim
  rw [Real.sqrt_sq hlim_nonneg] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp [Function.comp_def]; exact Real.sqrt_sq (div_nonneg (firingStd_pos hp m hs).le hs.le)

/-- For $\bar{\mu} > V_{\mathrm{th}} L$, $\partial \mu / \partial \bar{\mu} \to
\mathrm{weakFluctDerivFiringRateMeanLimit}\ p\ \bar{\mu}$ as $\bar{\sigma} \to 0^+$
(`derivatives.tex` line 45). -/
theorem tendsto_deriv_firingRate_mean_weakFluct_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ firingRate p x s) m) (𝓝[>] 0)
      (𝓝 (weakFluctDerivFiringRateMeanLimit p m)) := by
  have hm_res : p.Vres * p.L < m := by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1]
  have hL : 0 < p.L := hp.1
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (2 / (p.L * Real.sqrt p.L)) * (firingRate p m s) ^ 2 *
        ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) / s) =
      deriv (fun x ↦ firingRate p x s) m := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [deriv_firingRate_mean hp m hs]; ring
  refine Tendsto.congr' hev (tendsto_congr_lim
    (((tendsto_const_nhds (x := (2 / (p.L * Real.sqrt p.L)))).mul
      ((tendsto_firingRate_weakFluct_of_gt hp hm).pow 2)).mul (tendsto_dg_div_s_of_gt hp hm)) ?_)
  rw [weakFluctDerivFiringRateMeanLimit_def]; simp only [not_le.mpr hm, ↓reduceIte]
  have hsq : Real.sqrt p.L ^ 2 = p.L := Real.sq_sqrt hL.le
  field_simp [hL.ne', (Real.sqrt_pos.mpr hL).ne', (sub_pos.mpr hm).ne', (sub_pos.mpr hm_res).ne']

/-- Unified weak-fluctuation limit of $\partial \mu / \partial \bar{\mu}$ away from threshold
(`derivatives.tex` Eq. (7)). -/
theorem tendsto_deriv_firingRate_mean_weakFluct {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m ≠ p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ firingRate p x s) m) (𝓝[>] 0)
      (𝓝 (weakFluctDerivFiringRateMeanLimit p m)) := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · rw [weakFluctDerivFiringRateMeanLimit_def]; simp only [hlt.le, ↓reduceIte]
    exact tendsto_deriv_firingRate_mean_weakFluct_of_lt hp hlt
  · exact tendsto_deriv_firingRate_mean_weakFluct_of_gt hp hgt

/-- For $\bar{\mu} \ne V_{\mathrm{th}} L$, $\partial \mu / \partial \bar{\sigma} \to 0$ as
$\bar{\sigma} \to 0^+$ (`derivatives.tex` line 48). -/
theorem tendsto_deriv_firingRate_std_weakFluct {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m ≠ p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun y ↦ firingRate p m y) s) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact tendsto_deriv_firingRate_std_weakFluct_of_lt hp hlt
  · have hudg_s : Tendsto (fun s : ℝ ↦ (upperBound p m s * dawsonG (upperBound p m s) -
        lowerBound p m s * dawsonG (lowerBound p m s)) / s) (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s * ((upperBound p m s * dawsonG (upperBound p m s) -
            lowerBound p m s * dawsonG (lowerBound p m s)) / s ^ 2) =
          (upperBound p m s * dawsonG (upperBound p m s) -
            lowerBound p m s * dawsonG (lowerBound p m s)) / s := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp [hs.ne']
      refine Tendsto.congr' hev ?_
      simpa using
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (tendsto_udg_div_s2_of_gt hp hgt)
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (2 / p.L) * (firingRate p m s) ^ 2 *
          ((upperBound p m s * dawsonG (upperBound p m s) -
            lowerBound p m s * dawsonG (lowerBound p m s)) / s) =
          deriv (fun y ↦ firingRate p m y) s := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [deriv_firingRate_std hp m hs]; ring
    refine Tendsto.congr' hev ?_
    simpa using ((tendsto_const_nhds (x := (2 / p.L))).mul
      ((tendsto_firingRate_weakFluct_of_gt hp hgt).pow 2)).mul hudg_s

/-- For $\bar{\mu} \ne V_{\mathrm{th}} L$, $\partial \sigma / \partial \bar{\mu} \to 0$ as
$\bar{\sigma} \to 0^+$ (`derivatives.tex` Eq. (8)). -/
theorem tendsto_deriv_firingStd_mean_weakFluct {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m ≠ p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ firingStd p x s) m) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact tendsto_deriv_firingStd_mean_weakFluct_of_lt hp hlt
  · obtain ⟨hL, hA, hB, hD, hS⟩ := suprathreshold_pos_aux hp hgt
    have hstd_s := tendsto_firingStd_div_s_of_gt hp hgt
    have hub_bot : Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atBot :=
      (tendsto_neg_div_sqrtL_s_atBot hp hA).congr fun _ ↦ by rw [upperBound_def]; ring
    have hlb_bot : Tendsto (fun s : ℝ ↦ lowerBound p m s) (𝓝[>] 0) atBot :=
      (tendsto_neg_div_sqrtL_s_atBot hp hB).congr fun _ ↦ by rw [lowerBound_def]; ring
    have hdg : Tendsto
        (fun s : ℝ ↦ dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_dawsonG_atBot.comp hub_bot).sub (tendsto_dawsonG_atBot.comp hlb_bot)
    have hdh_s2 : Tendsto (fun s : ℝ ↦ (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
        s ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s * ((dawsonH (upperBound p m s) -
            dawsonH (lowerBound p m s)) / s ^ 3) =
          (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) / s ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp [hs.ne']
      refine Tendsto.congr' hev ?_
      simpa using
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (tendsto_dh_div_s3_of_gt hp hgt)
    have hdh_dH : Tendsto (fun s : ℝ ↦ (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
        (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) (𝓝[>] 0) (𝓝 0) := by
      have hDH_pos : 0 < (p.L / 16) * ((p.Vth - p.Vres) * p.L * (2 * m - (p.Vth + p.Vres) * p.L) /
          ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2)) := by positivity
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) / s ^ 2) /
            ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2) =
          (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp [hs.ne']
      exact Tendsto.congr' hev (tendsto_congr_lim
        (hdh_s2.div (tendsto_dH_div_s2_of_gt hp hgt) hDH_pos.ne') (by simp))
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (3 / (p.L * Real.sqrt p.L)) * (firingStd p m s / s) *
          firingRate p m s * (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) -
          (1 / (2 * Real.sqrt p.L)) * (firingStd p m s / s) *
            ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
              (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) =
        deriv (fun x ↦ firingStd p x s) m := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); rw [deriv_firingStd_mean hp m hs]
    refine Tendsto.congr' hev ?_
    simpa using ((((tendsto_const_nhds (x := (3 / (p.L * Real.sqrt p.L)))).mul hstd_s).mul
      (tendsto_firingRate_weakFluct_of_gt hp hgt)).mul hdg).sub
      (((tendsto_const_nhds (x := (1 / (2 * Real.sqrt p.L)))).mul hstd_s).mul hdh_dH)

/-- Unified weak-fluctuation limit of $\partial \sigma / \partial \bar{\sigma}$ away from
threshold (`derivatives.tex` Eq. (9)). -/
theorem tendsto_deriv_firingStd_std_weakFluct {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m ≠ p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun y ↦ firingStd p m y) s) (𝓝[>] 0)
      (𝓝 (weakFluctDerivFiringStdStdLimit p m)) := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · rw [weakFluctDerivFiringStdStdLimit_def]; simp only [hlt.le, ↓reduceIte]
    exact tendsto_deriv_firingStd_std_weakFluct_of_lt hp hlt
  · have hm_res : p.Vres * p.L < m := by linarith [mul_lt_mul_of_pos_right hp.2.1 hp.1]
    have hstd_s := tendsto_firingStd_div_s_of_gt hp hgt
    have hub_bot : Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atBot :=
      (tendsto_neg_div_sqrtL_s_atBot hp (sub_pos.mpr hgt)).congr fun _ ↦ by
        rw [upperBound_def]; ring
    have hlb_bot : Tendsto (fun s : ℝ ↦ lowerBound p m s) (𝓝[>] 0) atBot :=
      (tendsto_neg_div_sqrtL_s_atBot hp (sub_pos.mpr hm_res)).congr fun _ ↦ by
        rw [lowerBound_def]; ring
    have hxg_bot : Tendsto (fun x : ℝ ↦ dawsonG x * x) atBot (𝓝 (-(1 / 2))) := by
      rw [show (fun x : ℝ ↦ dawsonG x * x) = fun x ↦ -((-x) * dawsonG x) by ext; ring]
      exact tendsto_neg_mul_dawsonG_atBot.neg
    have hudg : Tendsto (fun s : ℝ ↦ dawsonG (upperBound p m s) * upperBound p m s -
        dawsonG (lowerBound p m s) * lowerBound p m s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hxg_bot.comp hub_bot).sub (hxg_bot.comp hlb_bot)
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (3 / p.L) * (firingStd p m s / s) * firingRate p m s *
          (dawsonG (upperBound p m s) * upperBound p m s -
            dawsonG (lowerBound p m s) * lowerBound p m s) - (1 / 2) * (firingStd p m s / s) *
          ((dawsonH (upperBound p m s) * upperBound p m s -
            dawsonH (lowerBound p m s) * lowerBound p m s) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) =
        deriv (fun y ↦ firingStd p m y) s := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); rw [deriv_firingStd_std hp m hs]
    refine Tendsto.congr' hev (tendsto_congr_lim
      (((((tendsto_const_nhds (x := (3 / p.L))).mul hstd_s).mul
        (tendsto_firingRate_weakFluct_of_gt hp hgt)).mul hudg).sub
        (((tendsto_const_nhds (x := (1 / 2))).mul hstd_s).mul
          ((tendsto_udh_div_dH_of_gt hp hgt).congr fun _ ↦ by ring))) (by ring))

private theorem weakFluctDerivLinearResponseMeanLimit_alg {L A B D S μ₀ μ'₀ : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hS : 0 < S) (hmu : 0 < μ₀)
    (hBA : B - A = D) (hBpA : B + A = S) :
    (1 / 2) * ((Real.sqrt (2 / L) * Real.sqrt (μ₀ * (D / S))) / μ₀) * μ'₀ -
      (Real.sqrt 2 / L) * Real.sqrt (μ₀ / ((L / 16) * (D * S / (A ^ 2 * B ^ 2)))) *
        ((L / 4) * (D * S / (A ^ 2 * B ^ 2))) +
      (1 / (2 * Real.sqrt L)) * (Real.sqrt (2 / L) * Real.sqrt (μ₀ * (D / S))) *
        (((1 / 8) * ((Real.sqrt L / A) ^ 3 - (Real.sqrt L / B) ^ 3)) /
          ((L / 16) * (D * S / (A ^ 2 * B ^ 2)))) =
    (1 / Real.sqrt (2 * L)) * (1 / Real.sqrt (μ₀ * (S / D))) * μ'₀ -
      Real.sqrt (2 / L) * (1 / D) * Real.sqrt μ₀ * ((S / D) ^ (-(3 / 2 : ℝ))) := by
  have hQ : 0 < S / D := div_pos hS hD
  have hDH : 0 < (L / 16) * (D * S / (A ^ 2 * B ^ 2)) := by positivity
  have hcoeff1 : (1 / 2) * ((Real.sqrt (2 / L) * Real.sqrt (μ₀ * (D / S))) / μ₀) =
      (1 / Real.sqrt (2 * L)) * (1 / Real.sqrt (μ₀ * (S / D))) := by
    refine eq_of_sq_eq_of_pos (by positivity) (by positivity) ?_
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / L),
      Real.sq_sqrt (by positivity : 0 ≤ μ₀ * (D / S)),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * L), Real.sq_sqrt (by positivity : 0 ≤ μ₀ * (S / D))]
    field_simp [hL.ne', hmu.ne', hD.ne', hS.ne']
  have hL2 : (Real.sqrt 2 / L) * Real.sqrt (μ₀ / ((L / 16) * (D * S / (A ^ 2 * B ^ 2)))) *
        ((L / 4) * (D * S / (A ^ 2 * B ^ 2))) =
      (Real.sqrt (2 / L) * Real.sqrt μ₀) * (Real.sqrt (D * S) / (A * B)) := by
    refine eq_of_sq_eq_of_pos (by positivity) (by positivity) ?_
    simp only [mul_pow, div_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (div_nonneg hmu.le hDH.le),
      Real.sq_sqrt (by positivity : 0 ≤ 2 / L), Real.sq_sqrt hmu.le,
      Real.sq_sqrt (by positivity : 0 ≤ D * S)]
    field_simp [hL.ne', hA.ne', hB.ne', hD.ne', hS.ne']; ring
  have hsqrt_DS : Real.sqrt (D / S) = Real.sqrt (D * S) / S :=
    eq_of_sq_eq_of_pos (Real.sqrt_pos.mpr (div_pos hD hS)) (by positivity) (by
      rw [div_pow, Real.sq_sqrt (div_nonneg hD.le hS.le), Real.sq_sqrt (mul_nonneg hD.le hS.le)]
      field_simp [hS.ne'])
  have hnum_id : (Real.sqrt L / A) ^ 3 - (Real.sqrt L / B) ^ 3 =
      (L * Real.sqrt L) * D * (B ^ 2 + A * B + A ^ 2) / (A ^ 3 * B ^ 3) := by
    calc (Real.sqrt L / A) ^ 3 - (Real.sqrt L / B) ^ 3
        = Real.sqrt L * Real.sqrt L ^ 2 * (B - A) * (B ^ 2 + A * B + A ^ 2) /
            (A ^ 3 * B ^ 3) := by field_simp [hA.ne', hB.ne']; ring
      _ = (L * Real.sqrt L) * D * (B ^ 2 + A * B + A ^ 2) / (A ^ 3 * B ^ 3) := by
          rw [Real.sq_sqrt hL.le, hBA]; ring
  have hL3 : (1 / (2 * Real.sqrt L)) * (Real.sqrt (2 / L) * Real.sqrt (μ₀ * (D / S))) *
        (((1 / 8) * ((Real.sqrt L / A) ^ 3 - (Real.sqrt L / B) ^ 3)) /
          ((L / 16) * (D * S / (A ^ 2 * B ^ 2)))) =
      (Real.sqrt (2 / L) * Real.sqrt μ₀) *
        (Real.sqrt (D * S) * (B ^ 2 + A * B + A ^ 2) / (A * B * S ^ 2)) := by
    rw [hnum_id, Real.sqrt_mul hmu.le, hsqrt_DS]
    field_simp [hL.ne', (Real.sqrt_pos.mpr hL).ne', hA.ne', hB.ne', hD.ne', hS.ne']; ring
  have hsqrtQ : Real.sqrt (S / D) = Real.sqrt (D * S) / D :=
    eq_of_sq_eq_of_pos (Real.sqrt_pos.mpr hQ) (by positivity) (by
      rw [div_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt (mul_nonneg hD.le hS.le)]
      field_simp [hD.ne', hS.ne'])
  have hR : Real.sqrt (2 / L) * (1 / D) * Real.sqrt μ₀ * ((S / D) ^ (-(3 / 2 : ℝ))) =
      (Real.sqrt (2 / L) * Real.sqrt μ₀) * (Real.sqrt (D * S) / S ^ 2) := by
    rw [show (S / D) ^ (-(3 / 2 : ℝ)) = (Real.sqrt (S / D))⁻¹ ^ 3 by
      rw [Real.rpow_neg hQ.le, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hQ.le]; norm_num, hsqrtQ]
    calc Real.sqrt (2 / L) * (1 / D) * Real.sqrt μ₀ * ((Real.sqrt (D * S) / D)⁻¹ ^ 3)
        = (Real.sqrt (2 / L) * Real.sqrt μ₀) *
            (D ^ 2 * Real.sqrt (D * S) / (Real.sqrt (D * S) ^ 2) ^ 2) := by
            field_simp [hD.ne', (Real.sqrt_pos.mpr (mul_pos hD hS)).ne']
      _ = (Real.sqrt (2 / L) * Real.sqrt μ₀) * (Real.sqrt (D * S) / S ^ 2) := by
            rw [Real.sq_sqrt (mul_nonneg hD.le hS.le)]; field_simp [hD.ne', hS.ne']
  rw [hcoeff1, hL2, hL3, hR]; field_simp [hA.ne', hB.ne', hS.ne']
  rw [show S ^ 2 = B ^ 2 + 2 * A * B + A ^ 2 by rw [← hBpA]; ring]; ring

/-- Unified weak-fluctuation limit of $\partial \chi / \partial \bar{\mu}$ away from threshold
(`derivatives.tex` Eq. (10)). -/
theorem tendsto_deriv_linearResponse_mean_weakFluct {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m ≠ p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ linearResponse p x s) m) (𝓝[>] 0)
      (𝓝 (weakFluctDerivLinearResponseMeanLimit p m)) := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · rw [weakFluctDerivLinearResponseMeanLimit_def]; simp only [hlt.le, ↓reduceIte]
    exact tendsto_deriv_linearResponse_mean_weakFluct_of_lt hp hlt
  · obtain ⟨hL, hA, hB, hD, hS⟩ := suprathreshold_pos_aux hp hgt
    have hmu_pos := weakFluctFiringRateLimit_pos_of_gt hp hgt
    have hrate := tendsto_firingRate_weakFluct_of_gt hp hgt
    have hchi := tendsto_linearResponse_weakFluct_of_gt hp hgt
    have hdH2 := tendsto_dH_div_s2_of_gt hp hgt
    set D_H : ℝ := (p.L / 16) * ((p.Vth - p.Vres) * p.L * (2 * m - (p.Vth + p.Vres) * p.L) /
        ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2))
    have hDH_pos : 0 < D_H := by dsimp [D_H]; positivity
    have hT1 := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hchi.div hrate hmu_pos.ne')).mul
      (tendsto_deriv_firingRate_mean_weakFluct_of_gt hp hgt))
    have hT2 := (((tendsto_const_nhds (x := Real.sqrt 2 / p.L)).mul
      ((Real.continuous_sqrt.tendsto (weakFluctFiringRateLimit p m / D_H)).comp
        (hrate.div hdH2 hDH_pos.ne'))).mul (tendsto_udg_div_s2_of_gt hp hgt))
    have hT3 := (((tendsto_const_nhds (x := 1 / (2 * Real.sqrt p.L))).mul hchi).mul
      ((tendsto_dh_div_s3_of_gt hp hgt).div hdH2 hDH_pos.ne'))
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (1 / 2) * (linearResponse p m s / firingRate p m s) * deriv (fun x ↦ firingRate p x s) m -
          (Real.sqrt 2 / p.L) * Real.sqrt (firingRate p m s /
              ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2)) *
            ((upperBound p m s * dawsonG (upperBound p m s) -
              lowerBound p m s * dawsonG (lowerBound p m s)) / s ^ 2) +
          (1 / (2 * Real.sqrt p.L)) * linearResponse p m s *
            (((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) / s ^ 3) /
              ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2)) =
        deriv (fun x ↦ linearResponse p x s) m := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [deriv_linearResponse_mean hp m hs, deriv_firingRate_mean hp m hs]
      have hdH_pos' : 0 < dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) :=
        sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
      have hsqrt_eq : Real.sqrt (firingRate p m s /
            ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2)) =
          Real.sqrt (firingRate p m s /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) * s := by
        rw [div_div_eq_mul_div, mul_comm _ (s ^ 2), mul_div_assoc,
          Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]; ring
      rw [hsqrt_eq]; field_simp [hs.ne', hdH_pos'.ne', (firingRate_pos hp m hs).ne']
    refine Tendsto.congr' hev (tendsto_congr_lim ((hT1.sub hT2).add hT3) ?_)
    rw [weakFluctDerivLinearResponseMeanLimit_def, weakFluctLinearResponseLimit_def]
    simp only [not_le.mpr hgt, ↓reduceIte]
    exact weakFluctDerivLinearResponseMeanLimit_alg hL hA hB hD hS hmu_pos (by ring) (by ring)

/-- Unified weak-fluctuation limit of $\partial \chi / \partial \bar{\sigma}$ away from threshold
(`derivatives.tex` line 73). -/
theorem tendsto_deriv_linearResponse_std_weakFluct {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m ≠ p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun y ↦ linearResponse p m y) s) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact tendsto_deriv_linearResponse_std_weakFluct_of_lt hp hlt
  · obtain ⟨hL, hA, hB, hD, hS⟩ := suprathreshold_pos_aux hp hgt
    have hmu_pos := weakFluctFiringRateLimit_pos_of_gt hp hgt
    have hrate := tendsto_firingRate_weakFluct_of_gt hp hgt
    have hchi := tendsto_linearResponse_weakFluct_of_gt hp hgt
    have hdg_s := tendsto_dg_div_s_of_gt hp hgt
    set cg : ℝ := (Real.sqrt p.L / 2) *
      ((p.Vth - p.Vres) * p.L / ((m - p.Vth * p.L) * (m - p.Vres * p.L)))
    set D_H : ℝ := (p.L / 16) * ((p.Vth - p.Vres) * p.L * (2 * m - (p.Vth + p.Vres) * p.L) /
        ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2))
    have hcg_pos : 0 < cg := by dsimp [cg]; positivity
    have hDH_pos : 0 < D_H := by dsimp [D_H]; positivity
    have hnumG : Tendsto (fun s : ℝ ↦ ((2 * (upperBound p m s) ^ 2 * dawsonG (upperBound p m s) +
          upperBound p m s + dawsonG (upperBound p m s)) -
          (2 * (lowerBound p m s) ^ 2 * dawsonG (lowerBound p m s) +
          lowerBound p m s + dawsonG (lowerBound p m s))) / s ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sub_div_pow_atBot hp hgt (k := 2) tendsto_sq_mul_quad_dawsonG_atBot
    have hnumH : Tendsto (fun s : ℝ ↦ ((upperBound p m s * dawsonH (upperBound p m s) +
          2 * dawsonIntH (upperBound p m s)) - (lowerBound p m s * dawsonH (lowerBound p m s) +
          2 * dawsonIntH (lowerBound p m s))) / s ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sub_div_pow_atBot hp hgt (k := 3) tendsto_cube_mul_xh_plus_twoH_atBot
    have hT1 := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (hchi.div hrate hmu_pos.ne')).mul (tendsto_deriv_firingRate_std_weakFluct hp hm))
    have hT2 := hchi.mul (hnumG.div hdg_s hcg_pos.ne')
    have hT3 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hchi).mul
      (hnumH.div (tendsto_dH_div_s2_of_gt hp hgt) hDH_pos.ne')
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (1 / 2) * (linearResponse p m s / firingRate p m s) * deriv (fun y ↦ firingRate p m y) s -
          linearResponse p m s * ((((2 * (upperBound p m s) ^ 2 * dawsonG (upperBound p m s) +
                upperBound p m s + dawsonG (upperBound p m s)) -
              (2 * (lowerBound p m s) ^ 2 * dawsonG (lowerBound p m s) +
                lowerBound p m s + dawsonG (lowerBound p m s))) / s ^ 2) /
              ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) / s)) +
          (1 / 2) * linearResponse p m s * ((((upperBound p m s * dawsonH (upperBound p m s) +
                2 * dawsonIntH (upperBound p m s)) -
              (lowerBound p m s * dawsonH (lowerBound p m s) +
                2 * dawsonIntH (lowerBound p m s))) / s ^ 3) /
              ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2)) =
        deriv (fun y ↦ linearResponse p m y) s := by
      filter_upwards [self_mem_nhdsWithin,
        hdg_s.eventually (eventually_gt_nhds (by linarith : 0 < cg))] with s (hs : 0 < s) hdg_s_pos
      rw [deriv_linearResponse_std hp m hs, deriv_firingRate_std hp m hs]
      have hdg0 : dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) ≠ 0 := by
        intro hzero; rw [hzero, zero_div] at hdg_s_pos; exact lt_irrefl _ hdg_s_pos
      have hdH0 : dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) ≠ 0 :=
        (sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))).ne'
      field_simp [hs.ne', hdg0, hdH0]; ring
    refine Tendsto.congr' hev ?_
    simpa using (hT1.sub hT2).add hT3

end Papers.arxiv_2212_01480
