module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.ErfcAsymp

/-!
# Vanishing-Viscosity Asymptotic Limits for the Complementary Error Function

Built on `Papers.arxiv_2209_07142.ErfcAsymp`, this module formalizes the elementary
Laplace/Gaussian vanishing-viscosity limits, ratio and weighted Gaussian/`paperErfc` limits for
`P_ε = |x - p| / √(2tε)` and `Q_ε = |x - q| / √(2tε)` as `ε → 0⁺`, and the explicit Case 1
(`u_a < 0`, `u_b > 0`, `x < a`) appendix limit evaluations in Abhishek Das's paper
`arXiv:2209.07142v1`.

## Main declarations

- `Papers.arxiv_2209_07142.tendsto_exp_neg_div_nhdsGT_zero`,
  `Papers.arxiv_2209_07142.tendsto_exp_div_nhdsGT_zero`,
  `Papers.arxiv_2209_07142.tendsto_div_sqrt_mul_exp_neg_div_nhdsGT_zero`,
  `Papers.arxiv_2209_07142.tendsto_inv_sqrt_mul_exp_neg_div_nhdsGT_zero`,
  `Papers.arxiv_2209_07142.tendsto_sqrt_mul_exp_div_nhdsGT_zero`,
  `Papers.arxiv_2209_07142.paperErfc_div_sqrt_eq`: elementary Laplace/Gaussian
  vanishing-viscosity limits and exact factorization of `paperErfc (|x - p| / √(2tε))`.
- `Papers.arxiv_2209_07142.tendsto_paperErfc_div_paperErfc_zero`,
  `Papers.arxiv_2209_07142.tendsto_paperErfc_div_paperErfc_atTop`,
  `Papers.arxiv_2209_07142.tendsto_exp_mul_paperErfc_zero`,
  `Papers.arxiv_2209_07142.tendsto_exp_mul_paperErfc_atTop`,
  `Papers.arxiv_2209_07142.tendsto_weighted_paperErfc_div_zero`,
  `Papers.arxiv_2209_07142.tendsto_gauss_div_paperErfc_self`,
  `Papers.arxiv_2209_07142.tendsto_weighted_gauss_div_paperErfc_zero`,
  `Papers.arxiv_2209_07142.tendsto_weighted_gauss_div_exp_zero`: ratio and weighted
  Gaussian/`paperErfc` limits as `ε → 0⁺`.
- `Papers.arxiv_2209_07142.tendsto_exp_neg_abs_div_nhdsGT_zero`,
  `Papers.arxiv_2209_07142.tendsto_scaled_exp_mul_paperErfc_exp_abs`,
  `Papers.arxiv_2209_07142.tendsto_scaled_exp_div_scaled_exp_zero`,
  `Papers.arxiv_2209_07142.tendsto_scaled_exp_mul_other_paperErfc_exp_abs_zero`,
  `Papers.arxiv_2209_07142.tendsto_scaled_exp_atTop_of_lt_sub_sqrt`,
  `Papers.arxiv_2209_07142.tendsto_scaled_exp_zero_of_sub_sqrt_lt`,
  `Papers.arxiv_2209_07142.tendsto_paperErfc_mul_exp_abs_zero_of_lt_sub_sqrt`,
  `Papers.arxiv_2209_07142.tendsto_paperErfc_mul_exp_abs_atTop_of_sub_sqrt_lt`: Appendix Item 2
  limit evaluations for Case 1 (`u_a < 0`, `u_b > 0`, `x < a`).

## Source correspondence

From `Interaction_between_two_delta_waves.tex`:

- Section 2 (`erfc(P_ε) / erfc(Q_ε)` ratio limits, lines 961–975):
  `tendsto_paperErfc_div_paperErfc_zero`, `tendsto_paperErfc_div_paperErfc_atTop`.
- Appendix, Item 2 (Case 1, `x < a`, lines 2919–2978): `tendsto_exp_neg_abs_div_nhdsGT_zero`,
  `tendsto_scaled_exp_mul_paperErfc_exp_abs`, `tendsto_scaled_exp_div_scaled_exp_zero`,
  `tendsto_scaled_exp_mul_other_paperErfc_exp_abs_zero`,
  `tendsto_scaled_exp_atTop_of_lt_sub_sqrt`, `tendsto_scaled_exp_zero_of_sub_sqrt_lt`,
  `tendsto_paperErfc_mul_exp_abs_zero_of_lt_sub_sqrt`,
  `tendsto_paperErfc_mul_exp_abs_atTop_of_sub_sqrt_lt`.

## Formalization Notes

In Appendix Item 2 (lines 2936 and 2942 of `arXiv:2209.07142v1`), the intermediate step for the
limits involving `C_ε` and `D_ε` writes `f(B_ε)` where `f(C_ε)` and `f(D_ε)` are intended; the
resulting limit values `0` are unaffected and proved directly for every `p` with
`|x - a| < |x - p|` in `tendsto_scaled_exp_mul_other_paperErfc_exp_abs_zero`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2209_07142

/-! ### Elementary Laplace and Gaussian limits as `ε → 0⁺` -/

private lemma tendsto_abs_sub_div_sqrt_nhdsGT_zero {t x p : ℝ} (ht : 0 < t) (hxp : x ≠ p) :
    Tendsto (fun ε : ℝ ↦ |x - p| / Real.sqrt (2 * t * ε)) (𝓝[>] 0) atTop := by
  have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * t * ε)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (2 * t * ε)) 0 := by fun_prop
      have ht0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * t * ε)) (𝓝 0) (𝓝 0) := by
        simpa using h0.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Real.sqrt_pos.mpr (by positivity)
  have hinv : Tendsto (fun ε : ℝ ↦ (Real.sqrt (2 * t * ε))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt
  have hpos : 0 < |x - p| := abs_pos.mpr (sub_ne_zero.mpr hxp)
  simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hpos

/-- Exponential decay `exp (-c / ε) → 0` as `ε → 0⁺` for `c > 0`. -/
theorem tendsto_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε ↦ Real.exp (-c / ε)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ c * ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have h2 : Tendsto (fun ε : ℝ ↦ Real.exp (-(c * ε⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  exact h2.congr fun ε ↦ by rw [neg_div, div_eq_mul_inv]

/-- Exponential blowup `exp (c / ε) → +∞` as `ε → 0⁺` for `c > 0`. -/
theorem tendsto_exp_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε ↦ Real.exp (c / ε)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ε : ℝ ↦ c * ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  exact (Real.tendsto_exp_atTop.comp h1).congr fun ε ↦ by
    simp only [Function.comp_apply, div_eq_mul_inv]

/-- Vanishing of `(ε / √(2tε)) * exp (-c / ε)` as `ε → 0⁺` for `t > 0` and `c > 0`. -/
theorem tendsto_div_sqrt_mul_exp_neg_div_nhdsGT_zero {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    Tendsto (fun ε ↦ (ε / Real.sqrt (2 * t * ε)) * Real.exp (-c / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hpre : Tendsto (fun ε : ℝ ↦ ε / Real.sqrt (2 * t * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ Real.sqrt ε / Real.sqrt (2 * t)) 0 := by fun_prop
    have h0 : Tendsto (fun ε : ℝ ↦ Real.sqrt ε / Real.sqrt (2 * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * t)]
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hst : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsε, hst]
    linarith [hsq]
  simpa only [mul_zero] using hpre.mul (tendsto_exp_neg_div_nhdsGT_zero hc)

/-- Vanishing of `(1 / √(2tε)) * exp (-c / ε)` as `ε → 0⁺` for `t > 0` and `c > 0`. -/
theorem tendsto_inv_sqrt_mul_exp_neg_div_nhdsGT_zero {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    Tendsto (fun ε ↦ (1 / Real.sqrt (2 * t * ε)) * Real.exp (-c / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun ε : ℝ ↦ Real.sqrt (ε / (2 * t)) / c) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (ε / (2 * t)) / c) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    positivity
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hexp_ge : c / ε ≤ Real.exp (c / ε) := by
      linarith [Real.add_one_le_exp (c / ε)]
    have hexp_le : Real.exp (-c / ε) ≤ ε / c := by
      rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      simpa [inv_div] using hexp_ge
    have h1 : (1 / Real.sqrt (2 * t * ε)) * Real.exp (-c / ε) ≤
        (1 / Real.sqrt (2 * t * ε)) * (ε / c) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    refine h1.trans_eq ?_
    have hsq : Real.sqrt (ε / (2 * t)) = Real.sqrt ε / Real.sqrt (2 * t) :=
      Real.sqrt_div hε.le (2 * t)
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * t), hsq]
    have hεsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hst : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsε, hst, hc.ne']
    linarith [hεsq]

/-- Blowup of `√(2tε) * exp (c / ε)` to `+∞` as `ε → 0⁺` for `t > 0` and `c > 0`. -/
theorem tendsto_sqrt_mul_exp_div_nhdsGT_zero {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    Tendsto (fun ε ↦ Real.sqrt (2 * t * ε) * Real.exp (c / ε)) (𝓝[>] 0) atTop := by
  have hzero : Tendsto (fun ε : ℝ ↦ (1 / Real.sqrt (2 * t * ε)) * Real.exp (-c / ε))
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_sqrt_mul_exp_neg_div_nhdsGT_zero ht hc) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  refine (tendsto_inv_nhdsGT_zero.comp hzero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_apply, mul_inv, one_div, inv_inv, neg_div, Real.exp_neg]

/-- Exact factorization of `paperErfc (|x - p| / √(2tε))` via `erfcFactor` for `t > 0`, `ε > 0`,
and `x ≠ p`. -/
theorem paperErfc_div_sqrt_eq {t ε x p : ℝ} (ht : 0 < t) (hε : 0 < ε) (hxp : x ≠ p) :
    paperErfc (|x - p| / Real.sqrt (2 * t * ε)) =
      (Real.sqrt (2 * t * ε) / |x - p|) * erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) *
        Real.exp (-((x - p) ^ 2 / (2 * t)) / ε) := by
  rw [erfcFactor_def]
  have habs : |x - p| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxp)
  have hsqrt : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : (|x - p| / Real.sqrt (2 * t * ε)) ^ 2 = ((x - p) ^ 2 / (2 * t)) / ε := by
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * t * ε)]
    field_simp [ht.ne', hε.ne']
  rw [hsq, neg_div, Real.exp_neg]
  field_simp [habs, hsqrt, (Real.exp_pos (((x - p) ^ 2 / (2 * t)) / ε)).ne']

/-! ### Ratio and weighted Gaussian/`paperErfc` limits as `ε → 0⁺` -/

/-- Ratio limit `paperErfc (|x - p| / √(2tε)) / paperErfc (|x - q| / √(2tε)) → 0` as `ε → 0⁺`
when `|x - q| < |x - p|` and `t > 0`. -/
theorem tendsto_paperErfc_div_paperErfc_zero {t x p q : ℝ} (ht : 0 < t)
    (h : |x - q| < |x - p|) :
    Tendsto (fun ε ↦ paperErfc (|x - p| / Real.sqrt (2 * t * ε)) /
        paperErfc (|x - q| / Real.sqrt (2 * t * ε))) (𝓝[>] 0) (𝓝 0) := by
  have hxp : x ≠ p := by
    intro heq
    rw [heq, sub_self, abs_zero] at h
    exact not_lt_of_ge (abs_nonneg (p - q)) h
  by_cases hxq : x = q
  · subst hxq
    have hnum : Tendsto (fun ε ↦ paperErfc (|x - p| / Real.sqrt (2 * t * ε))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_paperErfc_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxp)
    have h0 : Tendsto (fun ε ↦ paperErfc (|x - p| / Real.sqrt (2 * t * ε)) /
        (Real.sqrt Real.pi / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_div] using hnum.div_const (Real.sqrt Real.pi / 2)
    exact h0.congr fun ε ↦ by simp
  · have hfP : Tendsto (fun ε ↦ erfcFactor (|x - p| / Real.sqrt (2 * t * ε)))
        (𝓝[>] 0) (𝓝 (1 / 2)) :=
      tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxp)
    have hfQ : Tendsto (fun ε ↦ erfcFactor (|x - q| / Real.sqrt (2 * t * ε)))
        (𝓝[>] 0) (𝓝 (1 / 2)) :=
      tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxq)
    have hc : 0 < ((x - p) ^ 2 - (x - q) ^ 2) / (2 * t) := by
      have hsq : (x - q) ^ 2 < (x - p) ^ 2 := by
        simpa only [sq_abs] using sq_lt_sq.mpr (by simpa [abs_of_nonneg (abs_nonneg _)] using h)
      exact div_pos (sub_pos.mpr hsq) (by positivity)
    have hprod : Tendsto (fun ε ↦
        (|x - q| / |x - p|) *
          (erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) /
            erfcFactor (|x - q| / Real.sqrt (2 * t * ε))) *
          Real.exp (-(((x - p) ^ 2 - (x - q) ^ 2) / (2 * t)) / ε))
        (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun ε ↦
          erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) /
            erfcFactor (|x - q| / Real.sqrt (2 * t * ε)))
          (𝓝[>] 0) (𝓝 ((1 / 2) / (1 / 2))) :=
        Tendsto.div hfP hfQ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      have h1 := (tendsto_const_nhds (x := |x - q| / |x - p|)).mul hdiv
      simpa only [mul_zero] using h1.mul (tendsto_exp_neg_div_nhdsGT_zero hc)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [paperErfc_div_sqrt_eq ht hε hxp, paperErfc_div_sqrt_eq ht hε hxq]
    have hsqrt : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hxp' : |x - p| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxp)
    have hxq' : |x - q| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxq)
    have hfQ' : erfcFactor (|x - q| / Real.sqrt (2 * t * ε)) ≠ 0 :=
      (erfcFactor_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hxq))
        (Real.sqrt_pos.mpr (by positivity)))).ne'
    have hexp : Real.exp (-((x - p) ^ 2 / (2 * t)) / ε) /
        Real.exp (-((x - q) ^ 2 / (2 * t)) / ε) =
        Real.exp (-(((x - p) ^ 2 - (x - q) ^ 2) / (2 * t)) / ε) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    calc
      (|x - q| / |x - p|) *
          (erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) /
            erfcFactor (|x - q| / Real.sqrt (2 * t * ε))) *
          Real.exp (-(((x - p) ^ 2 - (x - q) ^ 2) / (2 * t)) / ε)
        = (|x - q| / |x - p|) *
          (erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) /
            erfcFactor (|x - q| / Real.sqrt (2 * t * ε))) *
          (Real.exp (-((x - p) ^ 2 / (2 * t)) / ε) /
            Real.exp (-((x - q) ^ 2 / (2 * t)) / ε)) := by rw [hexp]
      _ = (Real.sqrt (2 * t * ε) / |x - p| *
            erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) *
            Real.exp (-((x - p) ^ 2 / (2 * t)) / ε)) /
          (Real.sqrt (2 * t * ε) / |x - q| *
            erfcFactor (|x - q| / Real.sqrt (2 * t * ε)) *
            Real.exp (-((x - q) ^ 2 / (2 * t)) / ε)) := by
        field_simp [hsqrt, hxp', hxq', hfQ', (Real.exp_pos _).ne']

/-- Ratio limit `paperErfc (|x - p| / √(2tε)) / paperErfc (|x - q| / √(2tε)) → +∞` as `ε → 0⁺`
when `|x - p| < |x - q|` and `t > 0`. -/
theorem tendsto_paperErfc_div_paperErfc_atTop {t x p q : ℝ} (ht : 0 < t)
    (h : |x - p| < |x - q|) :
    Tendsto (fun ε ↦ paperErfc (|x - p| / Real.sqrt (2 * t * ε)) /
        paperErfc (|x - q| / Real.sqrt (2 * t * ε))) (𝓝[>] 0) atTop := by
  have hzero : Tendsto (fun ε ↦ paperErfc (|x - q| / Real.sqrt (2 * t * ε)) /
      paperErfc (|x - p| / Real.sqrt (2 * t * ε))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_paperErfc_div_paperErfc_zero ht h) ?_
    filter_upwards with ε
    exact div_pos (paperErfc_pos _) (paperErfc_pos _)
  exact (tendsto_inv_nhdsGT_zero.comp hzero).congr fun ε ↦ by
    simp only [Function.comp_apply, inv_div]

/-- Weighted decay `exp ((β - α) / ε) * paperErfc (|x - p| / √(2tε)) → 0` as `ε → 0⁺` when
`β < (x - p) ^ 2 / (2 * t) + α` and `t > 0`. -/
theorem tendsto_exp_mul_paperErfc_zero {t x p α β : ℝ} (ht : 0 < t)
    (h : β < (x - p) ^ 2 / (2 * t) + α) :
    Tendsto (fun ε ↦ Real.exp ((β - α) / ε) *
        paperErfc (|x - p| / Real.sqrt (2 * t * ε))) (𝓝[>] 0) (𝓝 0) := by
  by_cases hxp : x = p
  · subst hxp
    have hc : 0 < α - β := by
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        zero_add] at h
      linarith
    have hlim : Tendsto (fun ε ↦ Real.exp (-(α - β) / ε) * (Real.sqrt Real.pi / 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_exp_neg_div_nhdsGT_zero hc).mul_const _
    exact hlim.congr fun ε ↦ by
      simp only [sub_self, abs_zero, zero_div, paperErfc_zero]
      congr 2
      ring
  · have hc : 0 < (x - p) ^ 2 / (2 * t) + α - β := sub_pos.mpr h
    have hfP : Tendsto (fun ε ↦ erfcFactor (|x - p| / Real.sqrt (2 * t * ε)))
        (𝓝[>] 0) (𝓝 (1 / 2)) :=
      tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxp)
    have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * t * ε)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (2 * t * ε)) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun ε ↦
        (Real.sqrt (2 * t * ε) / |x - p|) *
          erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) *
          Real.exp (-((x - p) ^ 2 / (2 * t) + α - β) / ε))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := (hsqrt.div_const |x - p|).mul hfP
      simpa only [zero_div, zero_mul] using h1.mul (tendsto_exp_neg_div_nhdsGT_zero hc)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [paperErfc_div_sqrt_eq ht hε hxp]
    have hexp : Real.exp ((β - α) / ε) * Real.exp (-((x - p) ^ 2 / (2 * t)) / ε) =
        Real.exp (-((x - p) ^ 2 / (2 * t) + α - β) / ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hexp]
    ring

/-- Weighted blowup `exp ((β - α) / ε) * paperErfc (|x - p| / √(2tε)) → +∞` as `ε → 0⁺` when
`(x - p) ^ 2 / (2 * t) + α < β` and `t > 0`. -/
theorem tendsto_exp_mul_paperErfc_atTop {t x p α β : ℝ} (ht : 0 < t)
    (h : (x - p) ^ 2 / (2 * t) + α < β) :
    Tendsto (fun ε ↦ Real.exp ((β - α) / ε) *
        paperErfc (|x - p| / Real.sqrt (2 * t * ε))) (𝓝[>] 0) atTop := by
  by_cases hxp : x = p
  · subst hxp
    have hc : 0 < β - α := by
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        zero_add] at h
      linarith
    have hlim : Tendsto (fun ε ↦ Real.exp ((β - α) / ε) * (Real.sqrt Real.pi / 2))
        (𝓝[>] 0) atTop :=
      (tendsto_exp_div_nhdsGT_zero hc).atTop_mul_const (by positivity)
    exact hlim.congr fun ε ↦ by simp
  · have hc : 0 < β - ((x - p) ^ 2 / (2 * t) + α) := sub_pos.mpr h
    have hfP : Tendsto (fun ε ↦ erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) / |x - p|)
        (𝓝[>] 0) (𝓝 ((1 / 2) / |x - p|)) :=
      (tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxp)).div_const _
    have hpos : 0 < (1 / 2 : ℝ) / |x - p| :=
      div_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hxp))
    have hprod : Tendsto (fun ε ↦
        (erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) / |x - p|) *
          (Real.sqrt (2 * t * ε) * Real.exp ((β - ((x - p) ^ 2 / (2 * t) + α)) / ε)))
        (𝓝[>] 0) atTop :=
      hfP.pos_mul_atTop hpos (tendsto_sqrt_mul_exp_div_nhdsGT_zero ht hc)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [paperErfc_div_sqrt_eq ht hε hxp]
    have hexp : Real.exp ((β - α) / ε) * Real.exp (-((x - p) ^ 2 / (2 * t)) / ε) =
        Real.exp ((β - ((x - p) ^ 2 / (2 * t) + α)) / ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hexp]
    ring

/-- Weighted ratio decay
`(exp (-α / ε) * paperErfc (|x - p| / √(2tε))) /`
`(exp (-β / ε) * paperErfc (|x - q| / √(2tε))) → 0`
as `ε → 0⁺` when `t > 0`, `x ≠ q`, and `(x - q) ^ 2 / (2 * t) + β < (x - p) ^ 2 / (2 * t) + α`. -/
theorem tendsto_weighted_paperErfc_div_zero {t x p q α β : ℝ} (ht : 0 < t) (hxq : x ≠ q)
    (h : (x - q) ^ 2 / (2 * t) + β < (x - p) ^ 2 / (2 * t) + α) :
    Tendsto (fun ε ↦
        (Real.exp (-α / ε) * paperErfc (|x - p| / Real.sqrt (2 * t * ε))) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < ((x - p) ^ 2 / (2 * t) + α) - ((x - q) ^ 2 / (2 * t) + β) := sub_pos.mpr h
  have hfQ : Tendsto (fun ε ↦ erfcFactor (|x - q| / Real.sqrt (2 * t * ε)))
      (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxq)
  have hxq' : |x - q| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxq)
  by_cases hxp : x = p
  · subst hxp
    have hpre : Tendsto (fun ε ↦
        (|x - q| * (Real.sqrt Real.pi / 2)) /
          erfcFactor (|x - q| / Real.sqrt (2 * t * ε)))
        (𝓝[>] 0) (𝓝 ((|x - q| * (Real.sqrt Real.pi / 2)) / (1 / 2))) :=
      tendsto_const_nhds.div hfQ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hprod : Tendsto (fun ε ↦
        ((|x - q| * (Real.sqrt Real.pi / 2)) /
          erfcFactor (|x - q| / Real.sqrt (2 * t * ε))) *
          ((1 / Real.sqrt (2 * t * ε)) *
            Real.exp (-(((x - x) ^ 2 / (2 * t) + α) - ((x - q) ^ 2 / (2 * t) + β)) / ε)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        hpre.mul (tendsto_inv_sqrt_mul_exp_neg_div_nhdsGT_zero ht hc)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [paperErfc_div_sqrt_eq ht hε hxq]
    simp only [sub_self, abs_zero, zero_div, paperErfc_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    have hsqrt : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfQ' : erfcFactor (|x - q| / Real.sqrt (2 * t * ε)) ≠ 0 :=
      (erfcFactor_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hxq))
        (Real.sqrt_pos.mpr (by positivity)))).ne'
    have hexp : Real.exp (-α / ε) /
        (Real.exp (-β / ε) * Real.exp (-((x - q) ^ 2 / (2 * t)) / ε)) =
        Real.exp (-(α - ((x - q) ^ 2 / (2 * t) + β)) / ε) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    rw [← hexp]
    field_simp [hsqrt, hxq', hfQ', (Real.exp_pos _).ne']
  · have hfP : Tendsto (fun ε ↦ erfcFactor (|x - p| / Real.sqrt (2 * t * ε)))
        (𝓝[>] 0) (𝓝 (1 / 2)) :=
      tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxp)
    have hxp' : |x - p| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxp)
    have hprod : Tendsto (fun ε ↦
        (|x - q| / |x - p|) *
          (erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) /
            erfcFactor (|x - q| / Real.sqrt (2 * t * ε))) *
          Real.exp (-(((x - p) ^ 2 / (2 * t) + α) - ((x - q) ^ 2 / (2 * t) + β)) / ε))
        (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun ε ↦
          erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) /
            erfcFactor (|x - q| / Real.sqrt (2 * t * ε)))
          (𝓝[>] 0) (𝓝 ((1 / 2) / (1 / 2))) :=
        Tendsto.div hfP hfQ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      have h1 := (tendsto_const_nhds (x := |x - q| / |x - p|)).mul hdiv
      simpa only [mul_zero] using h1.mul (tendsto_exp_neg_div_nhdsGT_zero hc)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [paperErfc_div_sqrt_eq ht hε hxp, paperErfc_div_sqrt_eq ht hε hxq]
    have hsqrt : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfQ' : erfcFactor (|x - q| / Real.sqrt (2 * t * ε)) ≠ 0 :=
      (erfcFactor_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hxq))
        (Real.sqrt_pos.mpr (by positivity)))).ne'
    have hexp : (Real.exp (-α / ε) * Real.exp (-((x - p) ^ 2 / (2 * t)) / ε)) /
        (Real.exp (-β / ε) * Real.exp (-((x - q) ^ 2 / (2 * t)) / ε)) =
        Real.exp (-(((x - p) ^ 2 / (2 * t) + α) - ((x - q) ^ 2 / (2 * t) + β)) / ε) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    rw [← hexp]
    field_simp [hsqrt, hxp', hxq', hfQ', (Real.exp_pos _).ne']

/-- Self-ratio Gaussian-to-`paperErfc` limit:
`(ε / √(2tε)) * exp (-((x - p) ^ 2 / (2tε))) / paperErfc (|x - p| / √(2tε)) → |x - p| / t`
as `ε → 0⁺` for `t > 0` and `x ≠ p`. -/
theorem tendsto_gauss_div_paperErfc_self {t x p : ℝ} (ht : 0 < t) (hxp : x ≠ p) :
    Tendsto (fun ε ↦ (ε / Real.sqrt (2 * t * ε)) * Real.exp (-((x - p) ^ 2 / (2 * t * ε))) /
        paperErfc (|x - p| / Real.sqrt (2 * t * ε))) (𝓝[>] 0) (𝓝 (|x - p| / t)) := by
  have hfP : Tendsto (fun ε ↦ erfcFactor (|x - p| / Real.sqrt (2 * t * ε)))
      (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxp)
  have hlim : Tendsto (fun ε ↦
      (|x - p| / (2 * t)) / erfcFactor (|x - p| / Real.sqrt (2 * t * ε)))
      (𝓝[>] 0) (𝓝 (|x - p| / t)) := by
    have h := tendsto_const_nhds (x := |x - p| / (2 * t)).div hfP (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hval : |x - p| / (2 * t) / (1 / 2 : ℝ) = |x - p| / t := by
      field_simp [ht.ne']
    rwa [hval] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [paperErfc_div_sqrt_eq ht hε hxp]
  have hsqrt : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (2 * t * ε) ^ 2 = 2 * t * ε :=
    Real.sq_sqrt (by positivity)
  have hxp' : |x - p| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxp)
  have hfP' : erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) ≠ 0 :=
    (erfcFactor_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hxp))
      (Real.sqrt_pos.mpr (by positivity)))).ne'
  have hexp : Real.exp (-((x - p) ^ 2 / (2 * t * ε))) =
      Real.exp (-((x - p) ^ 2 / (2 * t)) / ε) := by
    congr 1
    ring
  rw [hexp]
  field_simp [ht.ne', hε.ne', hsqrt, hxp', hfP', (Real.exp_pos _).ne']
  rw [hsq]

/-- Weighted Gaussian-to-`paperErfc` decay as `ε → 0⁺` when `t > 0`, `x ≠ q`, and
`(x - q) ^ 2 / (2 * t) + β < (x - p) ^ 2 / (2 * t) + α`. -/
theorem tendsto_weighted_gauss_div_paperErfc_zero {t x p q α β : ℝ} (ht : 0 < t) (hxq : x ≠ q)
    (h : (x - q) ^ 2 / (2 * t) + β < (x - p) ^ 2 / (2 * t) + α) :
    Tendsto (fun ε ↦
        (ε / Real.sqrt (2 * t * ε)) * Real.exp (-((x - p) ^ 2 / (2 * t * ε)) - α / ε) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < ((x - p) ^ 2 / (2 * t) + α) - ((x - q) ^ 2 / (2 * t) + β) := sub_pos.mpr h
  have hfQ : Tendsto (fun ε ↦ erfcFactor (|x - q| / Real.sqrt (2 * t * ε)))
      (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxq)
  have hpre : Tendsto (fun ε ↦
      (|x - q| / (2 * t)) / erfcFactor (|x - q| / Real.sqrt (2 * t * ε)))
      (𝓝[>] 0) (𝓝 ((|x - q| / (2 * t)) / (1 / 2))) :=
    tendsto_const_nhds.div hfQ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hprod : Tendsto (fun ε ↦
      ((|x - q| / (2 * t)) / erfcFactor (|x - q| / Real.sqrt (2 * t * ε))) *
        Real.exp (-(((x - p) ^ 2 / (2 * t) + α) - ((x - q) ^ 2 / (2 * t) + β)) / ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hpre.mul (tendsto_exp_neg_div_nhdsGT_zero hc)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [paperErfc_div_sqrt_eq ht hε hxq]
  have hsqrt : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (2 * t * ε) ^ 2 = 2 * t * ε :=
    Real.sq_sqrt (by positivity)
  have hxq' : |x - q| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxq)
  have hfQ' : erfcFactor (|x - q| / Real.sqrt (2 * t * ε)) ≠ 0 :=
    (erfcFactor_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hxq))
      (Real.sqrt_pos.mpr (by positivity)))).ne'
  have hexp : Real.exp (-((x - p) ^ 2 / (2 * t * ε)) - α / ε) /
      (Real.exp (-β / ε) * Real.exp (-((x - q) ^ 2 / (2 * t)) / ε)) =
      Real.exp (-(((x - p) ^ 2 / (2 * t) + α) - ((x - q) ^ 2 / (2 * t) + β)) / ε) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    field_simp [ht.ne', hε.ne']
    ring
  rw [← hexp]
  field_simp [ht.ne', hε.ne', hsqrt, hxq', hfQ', (Real.exp_pos _).ne']
  rw [hsq]

/-- Weighted Gaussian decay
`(ε / √(2tε)) * exp (-((x - p) ^ 2 / (2tε)) + (β - α) / ε) → 0` as `ε → 0⁺` when `t > 0` and
`β < (x - p) ^ 2 / (2 * t) + α`. -/
theorem tendsto_weighted_gauss_div_exp_zero {t x p α β : ℝ} (ht : 0 < t)
    (h : β < (x - p) ^ 2 / (2 * t) + α) :
    Tendsto (fun ε ↦
        (ε / Real.sqrt (2 * t * ε)) * Real.exp (-((x - p) ^ 2 / (2 * t * ε)) + (β - α) / ε))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < (x - p) ^ 2 / (2 * t) + α - β := sub_pos.mpr h
  refine (tendsto_div_sqrt_mul_exp_neg_div_nhdsGT_zero ht hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  congr 2
  field_simp [ht.ne', hε.ne']
  ring

/-! ### Appendix Item 2 limit evaluations for Case 1 (`u_a < 0`, `u_b > 0`, `x < a`) -/

/-- Vanishing of `exp (-|u| / ε)` as `ε → 0⁺` for any nonzero `u : ℝ`. -/
theorem tendsto_exp_neg_abs_div_nhdsGT_zero {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun ε ↦ Real.exp (-|u| / ε)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_exp_neg_div_nhdsGT_zero (abs_pos.mpr hu)

/-- Appendix Case 1 product identity limit: for `t > 0`, `u_a ≤ 0`, and `x ≠ a`,
`(A_ε * exp (A_ε ^ 2 + u_a / ε)) * (paperErfc A_ε * exp (|u_a| / ε)) → 1 / 2` as `ε → 0⁺`,
where `A_ε = |x - a| / √(2tε)`. -/
theorem tendsto_scaled_exp_mul_paperErfc_exp_abs {t x a u_a : ℝ} (ht : 0 < t) (hua : u_a ≤ 0)
    (hxa : x ≠ a) :
    Tendsto (fun ε ↦
        (|x - a| / Real.sqrt (2 * t * ε) *
            Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε)) *
          (paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * Real.exp (|u_a| / ε)))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hfA : Tendsto (fun ε ↦ erfcFactor (|x - a| / Real.sqrt (2 * t * ε)))
      (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxa)
  refine hfA.congr fun ε ↦ ?_
  rw [erfcFactor_def, abs_of_nonpos hua]
  have hexp : Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε) *
      Real.exp (-u_a / ε) = Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |x - a| / Real.sqrt (2 * t * ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε)) *
        Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2)
      = |x - a| / Real.sqrt (2 * t * ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε)) *
        (Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε) *
          Real.exp (-u_a / ε)) := by rw [hexp]
    _ = (|x - a| / Real.sqrt (2 * t * ε) *
          Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε)) *
        (paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε)) := by ring

/-- Appendix Case 1 ratio limit: for `t > 0`, `|x - a| < |x - b|`, and any `u_a : ℝ`,
`(A_ε * exp (A_ε ^ 2 + u_a / ε)) / (B_ε * exp (B_ε ^ 2 + u_a / ε)) → 0` as `ε → 0⁺`,
where `A_ε = |x - a| / √(2tε)` and `B_ε = |x - b| / √(2tε)`. -/
theorem tendsto_scaled_exp_div_scaled_exp_zero {t x a b u_a : ℝ} (ht : 0 < t)
    (h : |x - a| < |x - b|) :
    Tendsto (fun ε ↦
        (|x - a| / Real.sqrt (2 * t * ε) *
            Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε)) /
          (|x - b| / Real.sqrt (2 * t * ε) *
            Real.exp ((|x - b| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε)))
      (𝓝[>] 0) (𝓝 0) := by
  have hxb : x ≠ b := by
    intro heq
    rw [heq, sub_self, abs_zero] at h
    exact not_lt_of_ge (abs_nonneg (b - a)) h
  have hsq : (x - a) ^ 2 < (x - b) ^ 2 := by
    simpa only [sq_abs] using sq_lt_sq.mpr (by simpa [abs_of_nonneg (abs_nonneg _)] using h)
  have hc : 0 < ((x - b) ^ 2 - (x - a) ^ 2) / (2 * t) :=
    div_pos (sub_pos.mpr hsq) (by positivity)
  have hlim : Tendsto (fun ε ↦
      (|x - a| / |x - b|) * Real.exp (-(((x - b) ^ 2 - (x - a) ^ 2) / (2 * t)) / ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_neg_div_nhdsGT_zero hc).const_mul (|x - a| / |x - b|)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsqrt : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hxb' : |x - b| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxb)
  have hA : (|x - a| / Real.sqrt (2 * t * ε)) ^ 2 = (x - a) ^ 2 / (2 * t * ε) := by
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * t * ε)]
  have hB : (|x - b| / Real.sqrt (2 * t * ε)) ^ 2 = (x - b) ^ 2 / (2 * t * ε) := by
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * t * ε)]
  have hexp : Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε) /
      Real.exp ((|x - b| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε) =
      Real.exp (-(((x - b) ^ 2 - (x - a) ^ 2) / (2 * t)) / ε) := by
    rw [hA, hB, ← Real.exp_sub]
    congr 1
    field_simp [ht.ne', hε.ne']
    ring
  rw [← hexp]
  field_simp [hsqrt, hxb', (Real.exp_pos _).ne']

/-- Appendix Case 1 cross-point decay: for `t > 0`, `u_a ≤ 0`, and `|x - a| < |x - p|`,
`(A_ε * exp (A_ε ^ 2 + u_a / ε)) * (paperErfc P_ε * exp (|u_a| / ε)) → 0` as `ε → 0⁺`,
where `A_ε = |x - a| / √(2tε)` and `P_ε = |x - p| / √(2tε)`. -/
theorem tendsto_scaled_exp_mul_other_paperErfc_exp_abs_zero {t x a p u_a : ℝ} (ht : 0 < t)
    (hua : u_a ≤ 0) (h : |x - a| < |x - p|) :
    Tendsto (fun ε ↦
        (|x - a| / Real.sqrt (2 * t * ε) *
            Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε)) *
          (paperErfc (|x - p| / Real.sqrt (2 * t * ε)) * Real.exp (|u_a| / ε)))
      (𝓝[>] 0) (𝓝 0) := by
  have hxp : x ≠ p := by
    intro heq
    rw [heq, sub_self, abs_zero] at h
    exact not_lt_of_ge (abs_nonneg (p - a)) h
  have hsq : (x - a) ^ 2 < (x - p) ^ 2 := by
    simpa only [sq_abs] using sq_lt_sq.mpr (by simpa [abs_of_nonneg (abs_nonneg _)] using h)
  have hc : 0 < ((x - p) ^ 2 - (x - a) ^ 2) / (2 * t) :=
    div_pos (sub_pos.mpr hsq) (by positivity)
  have hfP : Tendsto (fun ε ↦ erfcFactor (|x - p| / Real.sqrt (2 * t * ε)))
      (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_erfcFactor_atTop.comp (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxp)
  have hlim : Tendsto (fun ε ↦
      (|x - a| / |x - p|) * erfcFactor (|x - p| / Real.sqrt (2 * t * ε)) *
        Real.exp (-(((x - p) ^ 2 - (x - a) ^ 2) / (2 * t)) / ε))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := hfP.const_mul (|x - a| / |x - p|)
    simpa only [mul_zero] using h1.mul (tendsto_exp_neg_div_nhdsGT_zero hc)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [paperErfc_div_sqrt_eq ht hε hxp, abs_of_nonpos hua]
  have hsqrt : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hxp' : |x - p| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxp)
  have hA : (|x - a| / Real.sqrt (2 * t * ε)) ^ 2 = (x - a) ^ 2 / (2 * t * ε) := by
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * t * ε)]
  have hexp : Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε) *
      Real.exp (-((x - p) ^ 2 / (2 * t)) / ε) * Real.exp (-u_a / ε) =
      Real.exp (-(((x - p) ^ 2 - (x - a) ^ 2) / (2 * t)) / ε) := by
    rw [hA, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [ht.ne', hε.ne']
    ring
  rw [← hexp]
  field_simp [hsqrt, hxp']

/-- Appendix Case 1 blowup of `A_ε * exp (A_ε ^ 2 + u_a / ε)` as `ε → 0⁺` for `t > 0`, `u_a < 0`,
and `x < a - √(-2 * u_a * t)`, where `A_ε = |x - a| / √(2tε)`. -/
theorem tendsto_scaled_exp_atTop_of_lt_sub_sqrt {t x a u_a : ℝ} (ht : 0 < t) (hua : u_a < 0)
    (hx : x < a - Real.sqrt (-2 * u_a * t)) :
    Tendsto (fun ε ↦
        |x - a| / Real.sqrt (2 * t * ε) *
          Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε))
      (𝓝[>] 0) atTop := by
  have hspos : 0 < Real.sqrt (-2 * u_a * t) := Real.sqrt_pos.mpr (by nlinarith)
  have hxa : x ≠ a := by linarith
  have hsq : -2 * u_a * t < (x - a) ^ 2 := by
    have h1 : Real.sqrt (-2 * u_a * t) < a - x := by linarith
    have h2 : Real.sqrt (-2 * u_a * t) ^ 2 < (a - x) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ -2 * u_a * t)] at h2
    linarith [show (x - a) ^ 2 = (a - x) ^ 2 by ring]
  have hc : 0 < (x - a) ^ 2 / (2 * t) + u_a := by
    have hdiv : -u_a < (x - a) ^ 2 / (2 * t) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * t)]
      linarith
    linarith
  have hprod : Tendsto (fun ε ↦
      (|x - a| / Real.sqrt (2 * t * ε)) * Real.exp (((x - a) ^ 2 / (2 * t) + u_a) / ε))
      (𝓝[>] 0) atTop :=
    (tendsto_abs_sub_div_sqrt_nhdsGT_zero ht hxa).atTop_mul_atTop₀
      (tendsto_exp_div_nhdsGT_zero hc)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  congr 2
  rw [div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * t * ε)]
  field_simp [ht.ne', hε.ne']

/-- Appendix Case 1 vanishing of `A_ε * exp (A_ε ^ 2 + u_a / ε)` as `ε → 0⁺` for `t > 0`,
`u_a < 0`, `x < a`, and `a - √(-2 * u_a * t) < x`, where `A_ε = |x - a| / √(2tε)`. -/
theorem tendsto_scaled_exp_zero_of_sub_sqrt_lt {t x a u_a : ℝ} (ht : 0 < t) (hua : u_a < 0)
    (hxa : x < a) (hx : a - Real.sqrt (-2 * u_a * t) < x) :
    Tendsto (fun ε ↦
        |x - a| / Real.sqrt (2 * t * ε) *
          Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε))
      (𝓝[>] 0) (𝓝 0) := by
  have hsq : (x - a) ^ 2 < -2 * u_a * t := by
    have h1 : 0 < a - x := sub_pos.mpr hxa
    have h2 : a - x < Real.sqrt (-2 * u_a * t) := by linarith
    have h3 : (a - x) ^ 2 < Real.sqrt (-2 * u_a * t) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ -2 * u_a * t)] at h3
    linarith [show (x - a) ^ 2 = (a - x) ^ 2 by ring]
  have hc : 0 < -((x - a) ^ 2 / (2 * t) + u_a) := by
    have hdiv : (x - a) ^ 2 / (2 * t) < -u_a := by
      rw [div_lt_iff₀ (by positivity : 0 < 2 * t)]
      linarith
    linarith
  have hlim : Tendsto (fun ε ↦
      |x - a| * ((1 / Real.sqrt (2 * t * ε)) *
        Real.exp (-(-((x - a) ^ 2 / (2 * t) + u_a)) / ε)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_inv_sqrt_mul_exp_neg_div_nhdsGT_zero ht hc).const_mul |x - a|
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hexp : Real.exp (-(-((x - a) ^ 2 / (2 * t) + u_a)) / ε) =
      Real.exp ((|x - a| / Real.sqrt (2 * t * ε)) ^ 2 + u_a / ε) := by
    congr 1
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * t * ε)]
    field_simp [ht.ne', hε.ne']
  rw [hexp]
  ring

/-- Appendix Case 1 vanishing of `paperErfc A_ε * exp (|u_a| / ε)` as `ε → 0⁺` for `t > 0`,
`u_a < 0`, and `x < a - √(-2 * u_a * t)`, where `A_ε = |x - a| / √(2tε)`. -/
theorem tendsto_paperErfc_mul_exp_abs_zero_of_lt_sub_sqrt {t x a u_a : ℝ} (ht : 0 < t)
    (hua : u_a < 0) (hx : x < a - Real.sqrt (-2 * u_a * t)) :
    Tendsto (fun ε ↦
        paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * Real.exp (|u_a| / ε))
      (𝓝[>] 0) (𝓝 0) := by
  have hspos : 0 < Real.sqrt (-2 * u_a * t) := Real.sqrt_pos.mpr (by nlinarith)
  have hsq : -2 * u_a * t < (x - a) ^ 2 := by
    have h1 : Real.sqrt (-2 * u_a * t) < a - x := by linarith
    have h2 : Real.sqrt (-2 * u_a * t) ^ 2 < (a - x) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ -2 * u_a * t)] at h2
    linarith [show (x - a) ^ 2 = (a - x) ^ 2 by ring]
  have hlt : |u_a| < (x - a) ^ 2 / (2 * t) + 0 := by
    rw [add_zero, abs_of_neg hua, lt_div_iff₀ (by positivity : 0 < 2 * t)]
    linarith
  exact (tendsto_exp_mul_paperErfc_zero ht hlt).congr fun ε ↦ by
    rw [sub_zero, mul_comm]

/-- Appendix Case 1 blowup of `paperErfc A_ε * exp (|u_a| / ε)` as `ε → 0⁺` for `t > 0`,
`u_a < 0`, `x < a`, and `a - √(-2 * u_a * t) < x`, where `A_ε = |x - a| / √(2tε)`. -/
theorem tendsto_paperErfc_mul_exp_abs_atTop_of_sub_sqrt_lt {t x a u_a : ℝ} (ht : 0 < t)
    (hua : u_a < 0) (hxa : x < a) (hx : a - Real.sqrt (-2 * u_a * t) < x) :
    Tendsto (fun ε ↦
        paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * Real.exp (|u_a| / ε))
      (𝓝[>] 0) atTop := by
  have hsq : (x - a) ^ 2 < -2 * u_a * t := by
    have h1 : 0 < a - x := sub_pos.mpr hxa
    have h2 : a - x < Real.sqrt (-2 * u_a * t) := by linarith
    have h3 : (a - x) ^ 2 < Real.sqrt (-2 * u_a * t) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ -2 * u_a * t)] at h3
    linarith [show (x - a) ^ 2 = (a - x) ^ 2 by ring]
  have hlt : (x - a) ^ 2 / (2 * t) + 0 < |u_a| := by
    rw [add_zero, abs_of_neg hua, div_lt_iff₀ (by positivity : 0 < 2 * t)]
    linarith
  exact (tendsto_exp_mul_paperErfc_atTop ht hlt).congr fun ε ↦ by
    rw [sub_zero, mul_comm]

end Papers.arxiv_2209_07142
