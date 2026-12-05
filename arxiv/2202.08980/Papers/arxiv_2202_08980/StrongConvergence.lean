module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Szilárd Csaba, "On the strong
   convergence of the trajectories of a Tikhonov regularized second order dynamical system with
   asymptotically vanishing damping", arXiv:2202.08980 (v1), https://arxiv.org/abs/2202.08980, DOI:
   https://doi.org/10.1016/j.jde.2023.03.014. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2202_08980.TikhonovLyapunov
public import Papers.arxiv_2202_08980.WellPosedness

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Strong Convergence to the Minimum-Norm Minimizer and Asymptotic Decay Rates

This module formalizes Section 3 and Section 1 Item 1
of `arXiv:2202.08980v1`, proving strong convergence $\lim_{t \to \infty} \|x(t) - x^*\| = 0$ of the
trajectories of the Tikhonov-regularized damped second-order dynamical system toward the
minimum-norm global minimizer $x^* = \mathrm{proj}_{\mathrm{argmin}\, g}(0)$ across the entire
subcritical parameter regime $0 < q < 1$, $0 < p < q + 1$, together with sharp $O$-rates for the
tracking error $\|x(t) - x_t\|$, velocity $\|\dot{x}(t)\|$, regularized objective gap
$g_t(x(t)) - g_t(x_t)$, and objective gap $g(x(t)) - \min g$ in both parameter subregimes
$\frac{3q + 1}{2} \le p < q + 1$ and $0 < p < \frac{3q + 1}{2}$.

## Main declarations

* `Papers.arxiv_2202_08980.isBigO_sub_tikhonovApprox_case_one` and
  `Papers.arxiv_2202_08980.isBigO_tikhonovObj_sub_case_one`: Tikhonov tracking rate
  $\|x(t) - x_t\| = O(t^{-(q - p + 1)})$ and regularized objective-gap rate
  $g_t(x(t)) - g_t(x_t) = O(t^{-(4q - 2p + 2)})$ when $\frac{3q + 1}{2} \le p < q + 1$.
* `Papers.arxiv_2202_08980.strong_convergence_case_one`: strong convergence to $x^*$, velocity
  rate $\|\dot{x}(t)\| = O(t^{-(2q - p + 1)})$, and split objective-gap rates
  $O(t^{-p})$ vs. $O(t^{-(4q - 2p + 2)})$ around $p = \frac{4q + 2}{3}$.
* `Papers.arxiv_2202_08980.isBigO_sub_tikhonovApprox_case_two` and
  `Papers.arxiv_2202_08980.isBigO_tikhonovObj_sub_case_two`: Tikhonov tracking rate
  $\|x(t) - x_t\| = O(t^{-(1 - q)/2})$ and regularized objective-gap rate
  $g_t(x(t)) - g_t(x_t) = O(t^{-(p + 1 - \max(q, p - q))})$ when $0 < p < \frac{3q + 1}{2}$.
* `Papers.arxiv_2202_08980.strong_convergence_case_two`: strong convergence to $x^*$, velocity
  rate $\|\dot{x}(t)\| = O(t^{-(p + 1 - \max(q, p - q))/2})$, and objective-gap rate
  $g(x(t)) - \min g = O(t^{-p})$ when $0 < p < \frac{3q + 1}{2}$.
* `Papers.arxiv_2202_08980.tendsto_norm_sub_minNormMinimizer_zero` and
  `Papers.arxiv_2202_08980.tendsto_minNormMinimizer`: unconditional strong convergence
  $x(t) \to x^*$ for all $0 < q < 1$ and $0 < p < q + 1$.
* `Papers.arxiv_2202_08980.strong_convergence_and_rates` and
  `Papers.arxiv_2202_08980.tikhonovTrajectory_strong_convergence_and_rates`: combined strong
  convergence and asymptotic decay theorem along arbitrary classical solutions and along the
  canonical `tikhonovTrajectory`.

## Source correspondence

* Main strong convergence and rates theorem (`arXiv:2202.08980v1`, Section 1 Item 1,
  `strconv1.tex` L198–210, and Section 3 Theorem 8, ,
  `strconv1.tex` L662–676): `strong_convergence_and_rates`,
  `tikhonovTrajectory_strong_convergence_and_rates`, `tendsto_norm_sub_minNormMinimizer_zero`,
  `tendsto_minNormMinimizer`.
* Case (i) power-exponential Gronwall integration `\eqref{forgronwal11}`, `\eqref{forgronwal2}`,
  `\eqref{forgronwal3}`, `\eqref{afinal}`, tracking rate `\eqref{eq2}`, and objective-gap split
  (`strconv1.tex` L763–810): `isBigO_sub_tikhonovApprox_case_one`,
  `isBigO_tikhonovObj_sub_case_one`, `strong_convergence_case_one`.
* Case (ii) power-exponential Gronwall integration `\eqref{forgronwal111}`, `\eqref{afinal1}`, and
  tracking rate `\eqref{eq3}`–`\eqref{eq4}` across $p \ge 2q$ and $p < 2q$ (`strconv1.tex`
  L811–847): `isBigO_sub_tikhonovApprox_case_two`, `isBigO_tikhonovObj_sub_case_two`,
  `strong_convergence_case_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Asymptotics Filter InnerProductSpace MeasureTheory Set
open scoped NNReal Topology

/-! ### 1. Power-Exponential Gronwall Integration and Asymptotic Rate Helpers -/

section GronwallAndRateHelpers

private lemma ac_gronwall_rpow_lt_one {r K C m t₄ : ℝ} {E : ℝ → ℝ}
    (hr : r < 1) (hK : 0 < K) (ht₄ : 0 < t₄)
    (hE_ac : ∀ c d, t₄ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval E c d)
    (hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₄),
      deriv E t + (K / t ^ r) * E t ≤ C * t ^ m) :
    ∃ C₃ > 0, ∃ t₅ ≥ t₄, ∀ t ≥ t₅, E t ≤ C₃ * t ^ (m + r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr
  have htend_rm1 : Tendsto (fun t : ℝ ↦ (m + r) * t ^ (r - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t ^ (r - 1)) atTop (𝓝 0) := by
      rw [show r - 1 = -(1 - r) by ring]
      exact tendsto_rpow_neg_atTop h1mr
    simpa using h0.const_mul (m + r)
  obtain ⟨t_b, ht_b⟩ := eventually_atTop.mp
    (htend_rm1.eventually (Ioi_mem_nhds (show -(K / 2) < 0 by linarith)))
  let t_a : ℝ := max t₄ t_b
  have ht₄_le : t₄ ≤ t_a := le_max_left _ _
  have ht_a_pos : 0 < t_a := ht₄.trans_le ht₄_le
  have hK_half : ∀ t ≥ t_a, K / 2 ≤ K + (m + r) * t ^ (r - 1) := fun t ht ↦ by
    have hlt : -(K / 2) < (m + r) * t ^ (r - 1) := ht_b t ((le_max_right t₄ t_b).trans ht)
    linarith
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : C ≤ C' := le_max_left C 1
  let ψ : ℝ → ℝ := fun t ↦ K / (1 - r) * t ^ (1 - r)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (ψ t)
  let G : ℝ → ℝ := fun t ↦ t ^ (m + r) * φ t
  let H_fun : ℝ → ℝ := fun t ↦ (2 * C' / K) * G t - φ t * E t
  have hd_ψ : ∀ {t : ℝ}, 0 < t → HasDerivAt ψ (K / t ^ r) t := fun {t} ht ↦ by
    refine ((Real.hasDerivAt_rpow_const (x := t) (p := 1 - r) (Or.inl ht.ne')).const_mul
      (K / (1 - r))).congr_deriv ?_
    have h1mr_ne : 1 - r ≠ 0 := h1mr.ne'
    rw [show 1 - r - 1 = -r by ring, Real.rpow_neg ht.le]
    field_simp
  have hd_φ : ∀ {t : ℝ}, 0 < t → HasDerivAt φ (φ t * (K / t ^ r)) t := fun ht ↦ (hd_ψ ht).exp
  have hd_G : ∀ {t : ℝ}, 0 < t →
      HasDerivAt G (t ^ m * (K + (m + r) * t ^ (r - 1)) * φ t) t := fun {t} ht ↦ by
    have hr1 := Real.hasDerivAt_rpow_const (x := t) (p := m + r) (Or.inl ht.ne')
    refine (hr1.mul (hd_φ ht)).congr_deriv ?_
    have he1 : t ^ (m + r - 1) = t ^ m * t ^ (r - 1) := by
      rw [← Real.rpow_add ht, show m + (r - 1) = m + r - 1 by ring]
    have he2 : t ^ (m + r) * (φ t * (K / t ^ r)) = K * t ^ m * φ t := by
      have hsub : t ^ (m + r) / t ^ r = t ^ m := by
        rw [← Real.rpow_sub ht, add_sub_cancel_right]
      calc t ^ (m + r) * (φ t * (K / t ^ r))
          = K * (t ^ (m + r) / t ^ r) * φ t := by ring
        _ = K * t ^ m * φ t := by rw [hsub]
    rw [he1, he2]
    ring
  have hE_bound : ∀ T ≥ t_a,
      E T ≤ 2 * C' / K * T ^ (m + r) + (-H_fun t_a) * Real.exp (-ψ T) := by
    intro T hT
    have hrpow_ac : ∀ s_exp : ℝ, AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s ^ s_exp) t_a T :=
      fun s_exp ↦ by
        refine ContDiffOn.absolutelyContinuousOnInterval fun s hs ↦ ?_
        rw [Set.uIcc_of_le hT] at hs
        exact (Real.contDiffAt_rpow_const_of_ne (p := s_exp)
          (lt_of_lt_of_le ht_a_pos hs.1).ne').contDiffWithinAt
    have hψ_ac : AbsolutelyContinuousOnInterval ψ t_a T :=
      (hrpow_ac (1 - r)).const_mul (K / (1 - r))
    have hφ_ac : AbsolutelyContinuousOnInterval φ t_a T :=
      hψ_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
    have hG_ac : AbsolutelyContinuousOnInterval G t_a T := (hrpow_ac (m + r)).mul hφ_ac
    have hE_ac_T : AbsolutelyContinuousOnInterval E t_a T := hE_ac t_a T ht₄_le hT
    have hH_ac : AbsolutelyContinuousOnInterval H_fun t_a T :=
      (hG_ac.const_mul (2 * C' / K)).sub (hφ_ac.mul hE_ac_T)
    have hderiv_Ioc : ∀ᵐ t ∂volume.restrict (Set.Ioc t_a T),
        deriv E t + (K / t ^ r) * E t ≤ C * t ^ m :=
      ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht₄_le.trans ht.1.le) hderiv
    have hdE_Ioc : ∀ᵐ t ∂volume.restrict (Set.Ioc t_a T), DifferentiableAt ℝ E t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hE_ac_T.ae_differentiableAt] with t ht ht_mem
      exact ht (Set.uIcc_of_le hT ▸ Set.Ioc_subset_Icc_self ht_mem)
    have hae_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc t_a T), 0 ≤ deriv H_fun t := by
      filter_upwards [hderiv_Ioc, hdE_Ioc, ae_restrict_mem measurableSet_Ioc]
        with t hle hdE ht_mem
      have ht_pos : 0 < t := ht_a_pos.trans ht_mem.1
      have hφ_pos : 0 < φ t := Real.exp_pos _
      have htm_pos : 0 < t ^ m := Real.rpow_pos_of_pos ht_pos m
      have hdH : HasDerivAt H_fun
          ((2 * C' / K) * (t ^ m * (K + (m + r) * t ^ (r - 1)) * φ t) -
            (φ t * (K / t ^ r) * E t + φ t * deriv E t)) t :=
        (((hd_G ht_pos).const_mul (2 * C' / K)).sub ((hd_φ ht_pos).mul hdE.hasDerivAt))
      rw [hdH.deriv]
      have h1 : φ t * (K / t ^ r) * E t + φ t * deriv E t ≤ φ t * (C' * t ^ m) := by
        calc φ t * (K / t ^ r) * E t + φ t * deriv E t
            = φ t * (deriv E t + (K / t ^ r) * E t) := by ring
          _ ≤ φ t * (C * t ^ m) := mul_le_mul_of_nonneg_left hle hφ_pos.le
          _ ≤ φ t * (C' * t ^ m) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le htm_pos.le) hφ_pos.le
      have h2 : φ t * (C' * t ^ m) ≤
          (2 * C' / K) * (t ^ m * (K + (m + r) * t ^ (r - 1)) * φ t) := by
        have hKh := hK_half t ht_mem.1.le
        have hmul := mul_le_mul_of_nonneg_left hKh
          (show 0 ≤ (2 * C' / K) * t ^ m * φ t by positivity)
        have heq : (2 * C' / K) * t ^ m * φ t * (K / 2) = φ t * (C' * t ^ m) := by
          have hK_ne : K ≠ 0 := hK.ne'
          field_simp
        linarith
      linarith
    have hint_nn : 0 ≤ H_fun T - H_fun t_a := by
      rw [← hH_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hT]
      exact integral_nonneg_of_ae hae_nn
    have hφT_le : φ T * E T ≤ (2 * C' / K) * (T ^ (m + r) * φ T) + (-H_fun t_a) := by
      dsimp only [H_fun, G] at hint_nn
      linarith
    have hmul_exp := mul_le_mul_of_nonneg_left hφT_le (Real.exp_pos (-ψ T)).le
    have hexp_cancel : Real.exp (-ψ T) * φ T = 1 := by
      dsimp only [φ]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc E T = (Real.exp (-ψ T) * φ T) * E T := by rw [hexp_cancel, one_mul]
      _ = Real.exp (-ψ T) * (φ T * E T) := by ring
      _ ≤ Real.exp (-ψ T) * ((2 * C' / K) * (T ^ (m + r) * φ T) + (-H_fun t_a)) := hmul_exp
      _ = 2 * C' / K * T ^ (m + r) * (Real.exp (-ψ T) * φ T) +
            (-H_fun t_a) * Real.exp (-ψ T) := by ring
      _ = 2 * C' / K * T ^ (m + r) + (-H_fun t_a) * Real.exp (-ψ T) := by
          rw [hexp_cancel, mul_one]
  let s_exp : ℝ := -(m + r) / (1 - r)
  have htend_decay : Tendsto (fun T : ℝ ↦ (-H_fun t_a) * (T ^ (-(m + r)) * Real.exp (-ψ T)))
      atTop (𝓝 0) := by
    have hbase : Tendsto
        (fun y : ℝ ↦ y ^ s_exp * Real.exp (-(K / (1 - r)) * y)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s_exp (K / (1 - r)) (div_pos hK h1mr)
    have hcomp := hbase.comp (tendsto_rpow_atTop h1mr)
    have hev : (fun T : ℝ ↦ T ^ (-(m + r)) * Real.exp (-ψ T)) =ᶠ[atTop]
        fun T : ℝ ↦ (T ^ (1 - r)) ^ s_exp * Real.exp (-(K / (1 - r)) * T ^ (1 - r)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT_pos
      have hrp : (T ^ (1 - r)) ^ s_exp = T ^ (-(m + r)) := by
        rw [← Real.rpow_mul hT_pos.le, show (1 - r) * s_exp = -(m + r) by
          dsimp [s_exp]; have := h1mr.ne'; field_simp]
      have hexp_eq : -(K / (1 - r)) * T ^ (1 - r) = -ψ T := by dsimp [ψ]; ring
      rw [hrp, hexp_eq]
    simpa using (hcomp.congr' hev.symm).const_mul (-H_fun t_a)
  obtain ⟨t_c, ht_c⟩ := eventually_atTop.mp
    (htend_decay.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨2 * C' / K + 1, by positivity, max t_a t_c, ht₄_le.trans (le_max_left _ _), ?_⟩
  intro T hT
  have hTa : t_a ≤ T := (le_max_left t_a t_c).trans hT
  have hTc : t_c ≤ T := (le_max_right t_a t_c).trans hT
  have hT_pos : 0 < T := ht_a_pos.trans_le hTa
  have htail_lt : (-H_fun t_a) * (T ^ (-(m + r)) * Real.exp (-ψ T)) < 1 := ht_c T hTc
  have htail_le : (-H_fun t_a) * Real.exp (-ψ T) ≤ T ^ (m + r) := by
    have htmr_pos : 0 < T ^ (m + r) := Real.rpow_pos_of_pos hT_pos (m + r)
    have hmul := mul_le_mul_of_nonneg_right htail_lt.le htmr_pos.le
    have hcancel : T ^ (-(m + r)) * T ^ (m + r) = 1 := by
      rw [← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero]
    calc (-H_fun t_a) * Real.exp (-ψ T)
        = (-H_fun t_a) * Real.exp (-ψ T) * (T ^ (-(m + r)) * T ^ (m + r)) := by
          rw [hcancel, mul_one]
      _ = ((-H_fun t_a) * (T ^ (-(m + r)) * Real.exp (-ψ T))) * T ^ (m + r) := by ring
      _ ≤ 1 * T ^ (m + r) := hmul
      _ = T ^ (m + r) := one_mul _
  linarith [hE_bound T hTa]

private lemma isBigO_of_nonneg_le_rpow {f : ℝ → ℝ} {B s t₅ : ℝ}
    (ht₅ : 0 < t₅) (hnn : ∀ t ≥ t₅, 0 ≤ f t) (hle : ∀ t ≥ t₅, f t ≤ B * t ^ (-s)) :
    f =O[atTop] fun t ↦ 1 / t ^ s := by
  refine IsBigO.of_bound (max B 0) ?_
  refine eventually_atTop.mpr ⟨t₅, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₅.trans_le ht
  have hrp_pos : 0 < 1 / t ^ s := div_pos zero_lt_one (Real.rpow_pos_of_pos ht_pos s)
  rw [Real.norm_of_nonneg (hnn t ht), Real.norm_of_nonneg hrp_pos.le]
  calc f t ≤ B * t ^ (-s) := hle t ht
    _ = B * (1 / t ^ s) := by rw [Real.rpow_neg ht_pos.le, one_div]
    _ ≤ max B 0 * (1 / t ^ s) := mul_le_mul_of_nonneg_right (le_max_left B 0) hrp_pos.le

private lemma isBigO_of_nonneg_sq_le_rpow {f : ℝ → ℝ} {B s t₅ : ℝ}
    (hB : 0 ≤ B) (ht₅ : 0 < t₅) (hnn : ∀ t ≥ t₅, 0 ≤ f t)
    (hle : ∀ t ≥ t₅, (f t) ^ 2 ≤ B * t ^ (-2 * s)) :
    f =O[atTop] fun t ↦ 1 / t ^ s := by
  refine isBigO_of_nonneg_le_rpow (B := Real.sqrt B) ht₅ hnn fun t ht ↦ ?_
  have ht_pos : 0 < t := ht₅.trans_le ht
  have hrhs_nn : 0 ≤ Real.sqrt B * t ^ (-s) :=
    mul_nonneg (Real.sqrt_nonneg B) (Real.rpow_pos_of_pos ht_pos (-s)).le
  have hsq_eq : (Real.sqrt B * t ^ (-s)) ^ 2 = B * t ^ (-2 * s) := by
    rw [mul_pow, Real.sq_sqrt hB, ← Real.rpow_natCast (t ^ (-s)) 2, ← Real.rpow_mul ht_pos.le,
      Nat.cast_ofNat, show -s * 2 = -2 * s by ring]
  have hsq_le : (f t) ^ 2 ≤ (Real.sqrt B * t ^ (-s)) ^ 2 := hsq_eq ▸ hle t ht
  nlinarith [sq_nonneg (f t - Real.sqrt B * t ^ (-s))]

private lemma tendsto_zero_of_isBigO_one_div_rpow {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hO : f =O[atTop] fun t ↦ 1 / t ^ s) :
    Tendsto f atTop (𝓝 0) := by
  refine hO.trans_tendsto ?_
  have htend : Tendsto (fun t : ℝ ↦ t ^ (-s)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_neg ht.le, one_div]

end GronwallAndRateHelpers

/-! ### 2. Unified Asymptotic Energy Decay Bound on `(max t₀ 1, ∞)` -/

section AsymptoticEnergyBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_strongLyapunovEnergy_le_rpow {g : H → ℝ} {α q a p m t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hpq : p < q + 1)
    (hm1 : 2 * q - p - 1 ≤ m) (hm2 : p - q - 2 ≤ m) (hm3 : q - 2 ≤ m)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ∃ b C₃ t₅ : ℝ,
      0 < b ∧ b < α ∧ 0 < C₃ ∧ t₀ < t₅ ∧ 1 ≤ t₅ ∧
      (∀ t ≥ t₅, (α - b) / 2 ≤ α - b - q * t ^ (q - 1)) ∧
      (∀ t ≥ t₅, strongLyapunovEnergy g α q a p b x t ≤ C₃ * t ^ (m + max q (p - q))) := by
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  obtain ⟨b, K, β, γ, t₃, hb0, hbα, hK0, hβ0, hγ0, ht₃_gt, hcoef_t₃, hae_t₃⟩ :=
    ae_strongLyapunovEnergy_deriv_add_div_rpow_le
      hg_conv hg_diff hg_argmin ht₀ hα hq0 hq1 ha hp0 hpq hx
  let x_star := InnerProductSpace.minNormMinimizer g hg_conv hg_diff.continuous
    (argminSet_def g ▸ hg_argmin)
  let t₄ : ℝ := max t₃ 1
  have ht₃_le_t₄ : t₃ ≤ t₄ := le_max_left _ _
  have ht₀_lt_t₄ : t₀ < t₄ := ht₃_gt.trans_le ht₃_le_t₄
  have ht₄_pos : 0 < t₄ := ht₀.trans ht₀_lt_t₄
  have ht₄_ge_one : 1 ≤ t₄ := le_max_right _ _
  let C : ℝ := (a * p / 2 + β * p ^ 2 * b * α / 2 + b * p ^ 2 / (4 * γ)) * ‖x_star‖ ^ 2
  have hr_lt : max q (p - q) < 1 := max_lt hq1 (by linarith)
  have hE_ac : ∀ c d, t₄ ≤ c → c ≤ d →
      AbsolutelyContinuousOnInterval (strongLyapunovEnergy g α q a p b x) c d :=
    fun c d hc hcd ↦ absolutelyContinuousOnInterval_strongLyapunovEnergy b
      hg_conv hg_smooth hg_argmin ht₀ ha hp0 hx (ht₀_lt_t₄.trans_le hc) hcd
  have hae_t₄ : ∀ᵐ t ∂volume.restrict (Set.Ici t₄),
      deriv (strongLyapunovEnergy g α q a p b x) t +
        (K / t ^ max q (p - q)) * strongLyapunovEnergy g α q a p b x t ≤ C * t ^ m := by
    have hae_sub := ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ici.mpr ht₃_le_t₄) hae_t₃
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ici] with t hle ht_mem
    have ht_ge_one : 1 ≤ t := ht₄_ge_one.trans ht_mem
    have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge_one
    have hα_sub_le : α - q * t ^ (q - 1) ≤ α := by
      have hpos : 0 < q * t ^ (q - 1) := mul_pos hq0 (Real.rpow_pos_of_pos ht_pos (q - 1))
      linarith
    have hr1 : t ^ (2 * q - p - 1) ≤ t ^ m := Real.rpow_le_rpow_of_exponent_le ht_ge_one hm1
    have hr2 : t ^ (p - q - 2) ≤ t ^ m := Real.rpow_le_rpow_of_exponent_le ht_ge_one hm2
    have hr3 : t ^ (q - 2) ≤ t ^ m := Real.rpow_le_rpow_of_exponent_le ht_ge_one hm3
    have hb1 : a * p / 2 * t ^ (2 * q - p - 1) ≤ a * p / 2 * t ^ m :=
      mul_le_mul_of_nonneg_left hr1 (by positivity)
    have hb2 : β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 * t ^ (p - q - 2) ≤
        β * p ^ 2 * b * α / 2 * t ^ m := by
      have hcoef_le : β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 ≤ β * p ^ 2 * b * α / 2 := by
        gcongr
      exact mul_le_mul hcoef_le hr2 (Real.rpow_pos_of_pos ht_pos _).le (by positivity)
    have hb3 : b * p ^ 2 / (4 * γ) * t ^ (q - 2) ≤ b * p ^ 2 / (4 * γ) * t ^ m :=
      mul_le_mul_of_nonneg_left hr3 (by positivity)
    have hsum_le :
        (a * p / 2 * t ^ (2 * q - p - 1) +
          β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 * t ^ (p - q - 2) +
          b * p ^ 2 / (4 * γ) * t ^ (q - 2)) * ‖x_star‖ ^ 2 ≤ C * t ^ m := by
      calc (a * p / 2 * t ^ (2 * q - p - 1) +
              β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 * t ^ (p - q - 2) +
              b * p ^ 2 / (4 * γ) * t ^ (q - 2)) * ‖x_star‖ ^ 2
          ≤ (a * p / 2 * t ^ m + β * p ^ 2 * b * α / 2 * t ^ m +
              b * p ^ 2 / (4 * γ) * t ^ m) * ‖x_star‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = C * t ^ m := by dsimp [C]; ring
    exact hle.trans hsum_le
  obtain ⟨C₃, hC₃_pos, t₅, ht₅_ge, hE_le⟩ :=
    ac_gronwall_rpow_lt_one hr_lt hK0 ht₄_pos hE_ac hae_t₄
  refine ⟨b, C₃, t₅, hb0, hbα, hC₃_pos, ht₀_lt_t₄.trans_le ht₅_ge, ht₄_ge_one.trans ht₅_ge,
    fun t ht ↦ (hcoef_t₃ t ((ht₃_le_t₄.trans ht₅_ge).trans ht)).1, hE_le⟩

private lemma tendsto_norm_sub_minNormMinimizer_of_tracking {g : H → ℝ} {a p s : ℝ} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty) (ha : 0 < a) (hp0 : 0 < p) (hs : 0 < s)
    (htrack : (fun t ↦ ‖x t - tikhonovApprox g a p t‖) =O[atTop] fun t ↦ 1 / t ^ s) :
    Tendsto
      (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
        (argminSet_def g ▸ hg_argmin)‖)
      atTop (𝓝 0) := by
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  let x_star := InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
    (argminSet_def g ▸ hg_argmin)
  have ht1 : Tendsto (fun t ↦ ‖x t - tikhonovApprox g a p t‖) atTop (𝓝 0) :=
    tendsto_zero_of_isBigO_one_div_rpow hs htrack
  have ht2 : Tendsto (fun t ↦ ‖tikhonovApprox g a p t - x_star‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_tikhonovApprox_atTop hg_conv hg_diff hg_argmin ha hp0)
  have hsum : Tendsto
      (fun t ↦ ‖x t - tikhonovApprox g a p t‖ + ‖tikhonovApprox g a p t - x_star‖)
      atTop (𝓝 0) := by
    simpa using ht1.add ht2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ norm_nonneg _) (fun t ↦ norm_sub_le_norm_sub_add_norm_sub (x t) _ x_star)

end AsymptoticEnergyBound

/-! ### 3. Case (i): Large Regularization Power `(3 * q + 1) / 2 ≤ p < q + 1` -/

section CaseOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_strongLyapunovEnergy_le_case_one {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp_lo : (3 * q + 1) / 2 ≤ p) (hpq : p < q + 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ∃ b C₃ t₅ : ℝ,
      0 < b ∧ b < α ∧ 0 < C₃ ∧ t₀ < t₅ ∧ 1 ≤ t₅ ∧
      (∀ t ≥ t₅, (α - b) / 2 ≤ α - b - q * t ^ (q - 1)) ∧
      (∀ t ≥ t₅, strongLyapunovEnergy g α q a p b x t ≤ C₃ * t ^ (2 * p - 2 * q - 2)) := by
  have hp0 : 0 < p := by linarith
  have hmax : max q (p - q) = p - q := max_eq_right (by linarith)
  obtain ⟨b, C₃, t₅, hb0, hbα, hC₃, ht₀_t₅, h1_t₅, hcoef, hE⟩ :=
    exists_strongLyapunovEnergy_le_rpow (m := p - q - 2)
      hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp0 hpq
      (by linarith) le_rfl (by linarith) hx
  refine ⟨b, C₃, t₅, hb0, hbα, hC₃, ht₀_t₅, h1_t₅, hcoef, fun t ht ↦ ?_⟩
  simpa only [hmax, show p - q - 2 + (p - q) = 2 * p - 2 * q - 2 by ring] using hE t ht

/-- Tracking rate $\|x(t) - x_t\| = O(t^{-(q - p + 1)})$ relative to the Tikhonov approximation
curve $x_t$ in the regime $\frac{3q + 1}{2} \le p < q + 1$ with $0 < q < 1$. -/
theorem isBigO_sub_tikhonovApprox_case_one {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp_lo : (3 * q + 1) / 2 ≤ p) (hpq : p < q + 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    (fun t ↦ ‖x t - tikhonovApprox g a p t‖) =O[atTop] fun t ↦ 1 / t ^ (q - p + 1) := by
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  obtain ⟨b, C₃, t₅, hb0, hbα, hC₃, ht₀_t₅, _, hcoef, hE⟩ :=
    exists_strongLyapunovEnergy_le_case_one hg_conv hg_smooth hg_argmin
      ht₀ hα hq0 hq1 ha hp_lo hpq hx
  let c₀ : ℝ := b * ((α - b) / 2) / 2
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hb0 (by linarith)) zero_lt_two
  refine isBigO_of_nonneg_sq_le_rpow (B := C₃ / c₀) (by positivity) (ht₀.trans ht₀_t₅)
    (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
  have ht_pos : 0 < t := (ht₀.trans ht₀_t₅).trans_le ht
  have hdamp := norm_sub_tikhonovApprox_sq_le_of_strongLyapunovEnergy_damping (α := α) (q := q)
    (p := p) (b := b) hg_conv hg_diff ha ht_pos x
  have hc_le : c₀ * ‖x t - tikhonovApprox g a p t‖ ^ 2 ≤
      b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 := by
    dsimp only [c₀]
    have hc := hcoef t ht
    gcongr
  have hle_E := (hc_le.trans hdamp).trans (hE t ht)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos, mul_comm _ c₀,
    show -2 * (q - p + 1) = 2 * p - 2 * q - 2 by ring]
  exact hle_E

/-- Regularized objective-gap decay rate $g_t(x(t)) - g_t(x_t) = O(t^{-(4q - 2p + 2)})$ in the
regime $\frac{3q + 1}{2} \le p < q + 1$ with $0 < q < 1$. -/
theorem isBigO_tikhonovObj_sub_case_one {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp_lo : (3 * q + 1) / 2 ≤ p) (hpq : p < q + 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    (fun t ↦ tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) =O[atTop]
      fun t ↦ 1 / t ^ (4 * q - 2 * p + 2) := by
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  obtain ⟨b, C₃, t₅, hb0, hbα, _, ht₀_t₅, _, hcoef, hE⟩ :=
    exists_strongLyapunovEnergy_le_case_one hg_conv hg_smooth hg_argmin
      ht₀ hα hq0 hq1 ha hp_lo hpq hx
  refine isBigO_of_nonneg_le_rpow (B := C₃) (ht₀.trans ht₀_t₅)
    (fun t ht ↦ tikhonovObj_sub_tikhonovApprox_nonneg hg_conv hg_diff ha
      ((ht₀.trans ht₀_t₅).trans_le ht) (x t))
    fun t ht ↦ ?_
  have ht_pos : 0 < t := (ht₀.trans ht₀_t₅).trans_le ht
  have hcoef0 : 0 ≤ α - b - q * t ^ (q - 1) := (by linarith : 0 ≤ (α - b) / 2).trans (hcoef t ht)
  have h1 := (tikhonovObj_sub_le_of_strongLyapunovEnergy x hb0.le hcoef0).trans (hE t ht)
  have ht2q_pos : 0 < t ^ (2 * q) := Real.rpow_pos_of_pos ht_pos (2 * q)
  rw [← le_div_iff₀' ht2q_pos, mul_div_assoc, ← Real.rpow_sub ht_pos,
    show 2 * p - 2 * q - 2 - 2 * q = -(4 * q - 2 * p + 2) by ring] at h1
  exact h1

/-- Strong convergence to the minimum-norm minimizer together with velocity and objective-gap
rates in the parameter regime $\frac{3q + 1}{2} \le p < q + 1$ with $0 < q < 1$. -/
theorem strong_convergence_case_one {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp_lo : (3 * q + 1) / 2 ≤ p) (hpq : p < q + 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    Tendsto
        (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
          (argminSet_def g ▸ hg_argmin)‖)
        atTop (𝓝 0) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (2 * q - p + 1)) ∧
      (p ≤ (4 * q + 2) / 3 →
        ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p)) ∧
      ((4 * q + 2) / 3 < p →
        ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (4 * q - 2 * p + 2))) := by
  have hp0 : 0 < p := by linarith
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  let x_star := InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
    (argminSet_def g ▸ hg_argmin)
  have hmin_eq : minVal g = g x_star :=
    minVal_eq_g_minNormMinimizer hg_conv hg_smooth.continuous hg_argmin
  obtain ⟨b, C₃, t₅, hb0, hbα, hC₃, ht₀_t₅, h1_t₅, hcoef, hE⟩ :=
    exists_strongLyapunovEnergy_le_case_one hg_conv hg_smooth hg_argmin
      ht₀ hα hq0 hq1 ha hp_lo hpq hx
  have ht₅_pos : 0 < t₅ := ht₀.trans ht₀_t₅
  have hgap_bound : ∀ t ≥ t₅,
      g (x t) - minVal g ≤
        C₃ * t ^ (-(4 * q - 2 * p + 2)) + (a / 2 * ‖x_star‖ ^ 2) * t ^ (-p) := by
    intro t ht
    have ht_pos : 0 < t := ht₅_pos.trans_le ht
    have hcoef0 : 0 ≤ α - b - q * t ^ (q - 1) :=
      (by linarith : 0 ≤ (α - b) / 2).trans (hcoef t ht)
    have hreg := (tikhonovObj_sub_le_of_strongLyapunovEnergy x hb0.le hcoef0).trans (hE t ht)
    have ht2q_pos : 0 < t ^ (2 * q) := Real.rpow_pos_of_pos ht_pos (2 * q)
    rw [← le_div_iff₀' ht2q_pos, mul_div_assoc, ← Real.rpow_sub ht_pos,
      show 2 * p - 2 * q - 2 - 2 * q = -(4 * q - 2 * p + 2) by ring] at hreg
    have hsub := sub_le_tikhonovObj_sub_tikhonovApprox_add (p := p) hg_conv hg_diff ha ht_pos
      (x t) x_star
    have hpen : a / (2 * t ^ p) * ‖x_star‖ ^ 2 = (a / 2 * ‖x_star‖ ^ 2) * t ^ (-p) := by
      rw [Real.rpow_neg ht_pos.le]; ring
    rw [hmin_eq]
    linarith
  refine ⟨tendsto_norm_sub_minNormMinimizer_of_tracking hg_conv hg_smooth hg_argmin ha hp0
      (by linarith) (isBigO_sub_tikhonovApprox_case_one hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1
        ha hp_lo hpq hx), ?_, ?_, ?_⟩
  · let δ : ℝ := (α - b) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    refine isBigO_of_nonneg_sq_le_rpow (B := (4 + 4 * b / δ) * C₃) (by positivity) ht₅_pos
      (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₅_pos.trans_le ht
    have hvel := (norm_deriv_sq_le_of_strongLyapunovEnergy hg_conv hg_diff ha hb0 hδ_pos ht_pos
      (hcoef t ht) x).trans (mul_le_mul_of_nonneg_left (hE t ht) (by positivity))
    have ht2q_pos : 0 < t ^ (2 * q) := Real.rpow_pos_of_pos ht_pos (2 * q)
    rw [← le_div_iff₀' ht2q_pos, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub ht_pos,
      show 2 * p - 2 * q - 2 - 2 * q = -2 * (2 * q - p + 1) by ring] at hvel
    exact hvel
  · intro hp_mid
    refine isBigO_of_nonneg_le_rpow (B := C₃ + a / 2 * ‖x_star‖ ^ 2) ht₅_pos
      (fun t _ ↦ sub_minVal_nonneg hg_argmin (x t)) fun t ht ↦ ?_
    have ht_ge_one : 1 ≤ t := h1_t₅.trans ht
    have hrp : t ^ (-(4 * q - 2 * p + 2)) ≤ t ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hrp hC₃.le
    linarith [hgap_bound t ht]
  · intro hp_hi
    refine isBigO_of_nonneg_le_rpow (B := C₃ + a / 2 * ‖x_star‖ ^ 2) ht₅_pos
      (fun t _ ↦ sub_minVal_nonneg hg_argmin (x t)) fun t ht ↦ ?_
    have ht_ge_one : 1 ≤ t := h1_t₅.trans ht
    have hrp : t ^ (-p) ≤ t ^ (-(4 * q - 2 * p + 2)) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ a / 2 * ‖x_star‖ ^ 2)
    linarith [hgap_bound t ht]

end CaseOne

/-! ### 4. Case (ii): Small Regularization Power `0 < p < (3 * q + 1) / 2` -/

section CaseTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_strongLyapunovEnergy_le_case_two {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hp_hi : p < (3 * q + 1) / 2)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ∃ b C₄ t₅ : ℝ,
      0 < b ∧ b < α ∧ 0 < C₄ ∧ t₀ < t₅ ∧ 1 ≤ t₅ ∧
      (∀ t ≥ t₅, (α - b) / 2 ≤ α - b - q * t ^ (q - 1)) ∧
      (∀ t ≥ t₅,
        strongLyapunovEnergy g α q a p b x t ≤ C₄ * t ^ (2 * q - p - 1 + max q (p - q))) :=
  exists_strongLyapunovEnergy_le_rpow (m := 2 * q - p - 1)
    hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp0 (by linarith)
    le_rfl (by linarith) (by linarith) hx

/-- Tracking rate $\|x(t) - x_t\| = O(t^{-(1 - q)/2})$ relative to the Tikhonov approximation curve
$x_t$ in the regime $0 < p < \frac{3q + 1}{2}$ with $0 < q < 1$. -/
theorem isBigO_sub_tikhonovApprox_case_two {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hp_hi : p < (3 * q + 1) / 2)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    (fun t ↦ ‖x t - tikhonovApprox g a p t‖) =O[atTop] fun t ↦ 1 / t ^ ((1 - q) / 2) := by
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  obtain ⟨b, C₄, t₅, hb0, hbα, hC₄, ht₀_t₅, _, hcoef, hE⟩ :=
    exists_strongLyapunovEnergy_le_case_two hg_conv hg_smooth hg_argmin
      ht₀ hα hq0 hq1 ha hp0 hp_hi hx
  have ht₅_pos : 0 < t₅ := ht₀.trans ht₀_t₅
  rcases le_or_gt (2 * q) p with h2q | h2q
  · have hmax : max q (p - q) = p - q := max_eq_right (by linarith)
    let c₀ : ℝ := b * ((α - b) / 2) / 2
    have hc₀_pos : 0 < c₀ := div_pos (mul_pos hb0 (by linarith)) zero_lt_two
    refine isBigO_of_nonneg_sq_le_rpow (B := C₄ / c₀) (by positivity) ht₅_pos
      (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₅_pos.trans_le ht
    have hdamp := norm_sub_tikhonovApprox_sq_le_of_strongLyapunovEnergy_damping (α := α) (q := q)
      (p := p) (b := b) hg_conv hg_diff ha ht_pos x
    have hc_le : c₀ * ‖x t - tikhonovApprox g a p t‖ ^ 2 ≤
        b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 := by
      dsimp only [c₀]
      have hc := hcoef t ht
      gcongr
    have hEt := hE t ht
    rw [hmax, show 2 * q - p - 1 + (p - q) = -2 * ((1 - q) / 2) by ring] at hEt
    have hle_E := (hc_le.trans hdamp).trans hEt
    rwa [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos, mul_comm _ c₀]
  · have hmax : max q (p - q) = q := max_eq_left (by linarith)
    refine isBigO_of_nonneg_sq_le_rpow (B := 2 * C₄ / a) (by positivity) ht₅_pos
      (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₅_pos.trans_le ht
    have hcoef0 : 0 ≤ α - b - q * t ^ (q - 1) :=
      (by linarith : 0 ≤ (α - b) / 2).trans (hcoef t ht)
    have hreg := norm_sub_tikhonovApprox_sq_le_of_strongLyapunovEnergy_reg (α := α) (q := q)
      (p := p) (b := b) hg_conv hg_diff ha hb0.le ht_pos hcoef0 x
    have hEt := hE t ht
    rw [hmax] at hEt
    have hle_E := hreg.trans hEt
    have hden_pos : 0 < a / 2 * t ^ (2 * q - p) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos ht_pos _)
    rw [← le_div_iff₀' hden_pos] at hle_E
    refine hle_E.trans_eq ?_
    have hrp : t ^ (2 * q - p - 1 + q) / t ^ (2 * q - p) = t ^ (-2 * ((1 - q) / 2)) := by
      rw [← Real.rpow_sub ht_pos]
      congr 1
      ring
    calc C₄ * t ^ (2 * q - p - 1 + q) / (a / 2 * t ^ (2 * q - p))
        = (2 * C₄ / a) * (t ^ (2 * q - p - 1 + q) / t ^ (2 * q - p)) := by ring
      _ = 2 * C₄ / a * t ^ (-2 * ((1 - q) / 2)) := by rw [hrp]

/-- Regularized objective-gap decay rate $g_t(x(t)) - g_t(x_t) = O(t^{-(p + 1 - \max(q, p - q))})$
in the regime $0 < p < \frac{3q + 1}{2}$ with $0 < q < 1$. -/
theorem isBigO_tikhonovObj_sub_case_two {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hp_hi : p < (3 * q + 1) / 2)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    (fun t ↦ tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) =O[atTop]
      fun t ↦ 1 / t ^ (p + 1 - max q (p - q)) := by
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  obtain ⟨b, C₄, t₅, hb0, hbα, _, ht₀_t₅, _, hcoef, hE⟩ :=
    exists_strongLyapunovEnergy_le_case_two hg_conv hg_smooth hg_argmin
      ht₀ hα hq0 hq1 ha hp0 hp_hi hx
  refine isBigO_of_nonneg_le_rpow (B := C₄) (ht₀.trans ht₀_t₅)
    (fun t ht ↦ tikhonovObj_sub_tikhonovApprox_nonneg hg_conv hg_diff ha
      ((ht₀.trans ht₀_t₅).trans_le ht) (x t))
    fun t ht ↦ ?_
  have ht_pos : 0 < t := (ht₀.trans ht₀_t₅).trans_le ht
  have hcoef0 : 0 ≤ α - b - q * t ^ (q - 1) := (by linarith : 0 ≤ (α - b) / 2).trans (hcoef t ht)
  have h1 := (tikhonovObj_sub_le_of_strongLyapunovEnergy x hb0.le hcoef0).trans (hE t ht)
  have ht2q_pos : 0 < t ^ (2 * q) := Real.rpow_pos_of_pos ht_pos (2 * q)
  rw [← le_div_iff₀' ht2q_pos, mul_div_assoc, ← Real.rpow_sub ht_pos,
    show 2 * q - p - 1 + max q (p - q) - 2 * q = -(p + 1 - max q (p - q)) by ring] at h1
  exact h1

/-- Strong convergence to the minimum-norm minimizer together with velocity and objective-gap
rates in the parameter regime $0 < p < \frac{3q + 1}{2}$ with $0 < q < 1$. -/
theorem strong_convergence_case_two {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hp_hi : p < (3 * q + 1) / 2)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    Tendsto
        (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
          (argminSet_def g ▸ hg_argmin)‖)
        atTop (𝓝 0) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ ((p + 1 - max q (p - q)) / 2)) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p) := by
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  let x_star := InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
    (argminSet_def g ▸ hg_argmin)
  have hmin_eq : minVal g = g x_star :=
    minVal_eq_g_minNormMinimizer hg_conv hg_smooth.continuous hg_argmin
  obtain ⟨b, C₄, t₅, hb0, hbα, hC₄, ht₀_t₅, h1_t₅, hcoef, hE⟩ :=
    exists_strongLyapunovEnergy_le_case_two hg_conv hg_smooth hg_argmin
      ht₀ hα hq0 hq1 ha hp0 hp_hi hx
  have ht₅_pos : 0 < t₅ := ht₀.trans ht₀_t₅
  refine ⟨tendsto_norm_sub_minNormMinimizer_of_tracking hg_conv hg_smooth hg_argmin ha hp0
      (by linarith) (isBigO_sub_tikhonovApprox_case_two hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1
        ha hp0 hp_hi hx), ?_, ?_⟩
  · let δ : ℝ := (α - b) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    refine isBigO_of_nonneg_sq_le_rpow (B := (4 + 4 * b / δ) * C₄) (by positivity) ht₅_pos
      (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₅_pos.trans_le ht
    have hvel := (norm_deriv_sq_le_of_strongLyapunovEnergy hg_conv hg_diff ha hb0 hδ_pos ht_pos
      (hcoef t ht) x).trans (mul_le_mul_of_nonneg_left (hE t ht) (by positivity))
    have ht2q_pos : 0 < t ^ (2 * q) := Real.rpow_pos_of_pos ht_pos (2 * q)
    rw [← le_div_iff₀' ht2q_pos, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub ht_pos,
      show 2 * q - p - 1 + max q (p - q) - 2 * q =
        -2 * ((p + 1 - max q (p - q)) / 2) by ring] at hvel
    exact hvel
  · have hr_lt : max q (p - q) < 1 := max_lt hq1 (by linarith)
    refine isBigO_of_nonneg_le_rpow (B := C₄ + a / 2 * ‖x_star‖ ^ 2) ht₅_pos
      (fun t _ ↦ sub_minVal_nonneg hg_argmin (x t)) fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₅_pos.trans_le ht
    have ht_ge_one : 1 ≤ t := h1_t₅.trans ht
    have hcoef0 : 0 ≤ α - b - q * t ^ (q - 1) :=
      (by linarith : 0 ≤ (α - b) / 2).trans (hcoef t ht)
    have hreg := (tikhonovObj_sub_le_of_strongLyapunovEnergy x hb0.le hcoef0).trans (hE t ht)
    have ht2q_pos : 0 < t ^ (2 * q) := Real.rpow_pos_of_pos ht_pos (2 * q)
    rw [← le_div_iff₀' ht2q_pos, mul_div_assoc, ← Real.rpow_sub ht_pos,
      show 2 * q - p - 1 + max q (p - q) - 2 * q = -(p + 1 - max q (p - q)) by ring] at hreg
    have hrp : t ^ (-(p + 1 - max q (p - q))) ≤ t ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith)
    have hreg' : tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t) ≤
        C₄ * t ^ (-p) := hreg.trans (mul_le_mul_of_nonneg_left hrp hC₄.le)
    have hsub := sub_le_tikhonovObj_sub_tikhonovApprox_add (p := p) hg_conv hg_diff ha ht_pos
      (x t) x_star
    have hpen : a / (2 * t ^ p) * ‖x_star‖ ^ 2 = (a / 2 * ‖x_star‖ ^ 2) * t ^ (-p) := by
      rw [Real.rpow_neg ht_pos.le]; ring
    rw [hmin_eq]
    linarith

end CaseTwo

/-! ### 5. Combined Strong Convergence and Asymptotic Decay Theorem -/

section CombinedStrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Norm convergence $\lim_{t \to \infty} \|x(t) - x^*\| = 0$ of any classical solution toward the
minimum-norm global minimizer $x^*$ across the entire subcritical regime $0 < q < 1$,
$0 < p < q + 1$. -/
theorem tendsto_norm_sub_minNormMinimizer_zero {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hpq : p < q + 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    Tendsto
      (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
        (argminSet_def g ▸ hg_argmin)‖)
      atTop (𝓝 0) := by
  rcases le_or_gt ((3 * q + 1) / 2) p with hp_lo | hp_hi
  · exact (strong_convergence_case_one hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp_lo hpq
      hx).1
  · exact (strong_convergence_case_two hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp0 hp_hi
      hx).1

/-- Strong topological convergence $x(t) \to x^*$ in `H` as $t \to \infty$ toward the minimum-norm
global minimizer $x^*$ for all $0 < q < 1$ and $0 < p < q + 1$. -/
theorem tendsto_minNormMinimizer {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hpq : p < q + 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    Tendsto x atTop
      (𝓝 (InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
        (argminSet_def g ▸ hg_argmin))) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_norm_sub_minNormMinimizer_zero hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp0 hpq
      hx)

/-- **Strong convergence and asymptotic decay rates**: for $0 < q < 1$ and $0 < p < q + 1$, every
classical global solution $x$ of the Tikhonov-regularized damped second-order dynamical system
converges strongly to the minimum-norm global minimizer
$x^* = \mathrm{proj}_{\mathrm{argmin}\, g} 0$ and satisfies:
- if $\frac{3q + 1}{2} \le p < q + 1$, then $\|\dot{x}(t)\| = O(t^{-(2q - p + 1)})$, with
  $g(x(t)) - \min g = O(t^{-p})$ when $p \le \frac{4q + 2}{3}$ and
  $g(x(t)) - \min g = O(t^{-(4q - 2p + 2)})$ when $\frac{4q + 2}{3} < p$;
- if $0 < p < \frac{3q + 1}{2}$, then $\|\dot{x}(t)\| = O(t^{-(p + 1 - \max(q, p - q))/2})$ and
  $g(x(t)) - \min g = O(t^{-p})$. -/
theorem strong_convergence_and_rates {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hpq : p < q + 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    Tendsto
        (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
          (argminSet_def g ▸ hg_argmin)‖)
        atTop (𝓝 0) ∧
      ((3 * q + 1) / 2 ≤ p →
        ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (2 * q - p + 1)) ∧
        (p ≤ (4 * q + 2) / 3 →
          ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p)) ∧
        ((4 * q + 2) / 3 < p →
          ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (4 * q - 2 * p + 2)))) ∧
      (p < (3 * q + 1) / 2 →
        ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ ((p + 1 - max q (p - q)) / 2)) ∧
        ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p)) := by
  refine ⟨tendsto_norm_sub_minNormMinimizer_zero hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha
      hp0 hpq hx,
    fun hp_lo ↦ (strong_convergence_case_one hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp_lo
      hpq hx).2,
    fun hp_hi ↦ (strong_convergence_case_two hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp0
      hp_hi hx).2⟩

/-- Specialization of `strong_convergence_and_rates` to the canonical global solution
`tikhonovTrajectory g α q a p t₀ u₀ v₀` under the standing assumptions on `g`. -/
theorem tikhonovTrajectory_strong_convergence_and_rates {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hpq : p < q + 1) (u₀ v₀ : H) :
    let x := tikhonovTrajectory g α q a p t₀ u₀ v₀
    Tendsto
        (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
          (argminSet_def g ▸ hg_argmin)‖)
        atTop (𝓝 0) ∧
      ((3 * q + 1) / 2 ≤ p →
        ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (2 * q - p + 1)) ∧
        (p ≤ (4 * q + 2) / 3 →
          ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p)) ∧
        ((4 * q + 2) / 3 < p →
          ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (4 * q - 2 * p + 2)))) ∧
      (p < (3 * q + 1) / 2 →
        ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ ((p + 1 - max q (p - q)) / 2)) ∧
        ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p)) :=
  strong_convergence_and_rates hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp0 hpq
    (isTikhonovDynSysSolution_tikhonovTrajectory
      hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq0 ha hp0 u₀ v₀)

end CombinedStrongConvergence

end Papers.arxiv_2202_08980
