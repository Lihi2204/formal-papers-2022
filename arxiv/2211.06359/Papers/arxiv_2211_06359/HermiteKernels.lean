module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.HermiteBasic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Truncated Hermite Kernel Estimates

This file proves the local and far-field estimates for the truncated singular Hermite kernel
`hermiteTruncKernel` (`K(x, y) = ∫_0^A h_t(x, y) t^{-(1 + σ)} dt`, `A = (1 / 2) log 3`):

* the elementary Gaussian difference inequality `abs_exp_neg_norm_add_sq_sub_le`,
* the off-diagonal power decay `exists_hermiteTruncKernel_le` (`K(x, y) ≤ c / ‖x - y‖^{d + 2σ}`),
* the symmetric cancellation smoothness bound `exists_integral_abs_hermiteHeatKernel_sub_le`
  and its closed-ball radius corollary `exists_integral_abs_hermiteHeatKernel_sub_le_of_radius`,
* the strengthened far-field super-Gaussian decay `exists_hermiteTruncKernel_gaussian_decay`.

## Main declarations

* `Papers.«arxiv-2211.06359».abs_exp_neg_norm_add_sq_sub_le`: elementary Gaussian difference
  inequality.
* `Papers.«arxiv-2211.06359».exists_hermiteTruncKernel_le`: off-diagonal decay of
  `hermiteTruncKernel`.
* `Papers.«arxiv-2211.06359».exists_integral_abs_hermiteHeatKernel_sub_le`: symmetric cancellation
  smoothness bound for `hermiteHeatKernel` on the unit ball.
* `Papers.«arxiv-2211.06359».exists_integral_abs_hermiteHeatKernel_sub_le_of_radius`: symmetric
  cancellation smoothness bound on any closed ball `Metric.closedBall 0 δ`.
* `Papers.«arxiv-2211.06359».exists_hermiteTruncKernel_gaussian_decay`: strengthened far-field
  super-Gaussian decay of `hermiteTruncKernel`.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  * `\label{L_h1}` — `Papers.«arxiv-2211.06359».exists_hermiteTruncKernel_le`.
  * `\label{L_h2}` / `\eqref{dht}` —
    `Papers.«arxiv-2211.06359».exists_integral_abs_hermiteHeatKernel_sub_le`,
    `Papers.«arxiv-2211.06359».exists_integral_abs_hermiteHeatKernel_sub_le_of_radius`.
  * `\label{L_ab}` — `Papers.«arxiv-2211.06359».abs_exp_neg_norm_add_sq_sub_le`.
  * `\label{L_h3}` — `Papers.«arxiv-2211.06359».exists_hermiteTruncKernel_gaussian_decay`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set
open scoped RealInnerProductSpace

/-! ### Part 1: Gaussian difference inequality and off-diagonal truncated kernel decay -/

section TruncatedKernel

/-- Elementary Gaussian difference inequality:
`|exp(-‖x + y‖²) - exp(-‖x - y‖²)| ≤ 4 ‖x‖ ‖y‖ exp(-min ‖x + y‖² ‖x - y‖²)`. -/
theorem abs_exp_neg_norm_add_sq_sub_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    |Real.exp (-‖x + y‖ ^ 2) - Real.exp (-‖x - y‖ ^ 2)| ≤
      4 * ‖x‖ * ‖y‖ * Real.exp (-(min (‖x + y‖ ^ 2) (‖x - y‖ ^ 2))) := by
  have h1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_add_sq_real x y
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  set u : ℝ := 2 * ⟪x, y⟫
  have hdiff : Real.exp (-‖x + y‖ ^ 2) - Real.exp (-‖x - y‖ ^ 2) =
      Real.exp (-‖x‖ ^ 2 - ‖y‖ ^ 2) * (Real.exp (-u) - Real.exp u) := by
    rw [h1, h2]
    have ha : -(‖x‖ ^ 2 + u + ‖y‖ ^ 2) = (-‖x‖ ^ 2 - ‖y‖ ^ 2) + (-u) := by ring
    have hb : -(‖x‖ ^ 2 - u + ‖y‖ ^ 2) = (-‖x‖ ^ 2 - ‖y‖ ^ 2) + u := by ring
    rw [ha, hb, Real.exp_add, Real.exp_add]; ring
  have habs_sinh : |Real.exp (-u) - Real.exp u| ≤ 2 * |u| * Real.exp |u| := by
    have hsinh : ∀ w : ℝ, 0 ≤ w → Real.exp w - Real.exp (-w) ≤ 2 * w * Real.exp w := by
      intro w hw
      have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (-w) w)
        Real.continuous_exp.continuousOn
        (fun s _ ↦ (Real.hasDerivAt_exp s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(Real.hasDerivAt_exp s).deriv]; exact Real.exp_le_exp.mpr (interior_subset hs).2)
        (-w) (by simp [hw]) w (by simp [hw]) (by linarith)
      nlinarith
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
      exact hsinh u hu
    · rw [abs_of_nonpos hu, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
      simpa [neg_neg] using hsinh (-u) (neg_nonneg.mpr hu)
  have hu_le : |u| ≤ 2 * ‖x‖ * ‖y‖ := by
    rw [show u = 2 * ⟪x, y⟫ from rfl, abs_mul, abs_of_nonneg (by norm_num)]
    calc 2 * |⟪x, y⟫| ≤ 2 * (‖x‖ * ‖y‖) := by gcongr; exact abs_real_inner_le_norm x y
      _ = 2 * ‖x‖ * ‖y‖ := by ring
  have hmin : (-‖x‖ ^ 2 - ‖y‖ ^ 2) + |u| = -(min (‖x + y‖ ^ 2) (‖x - y‖ ^ 2)) := by
    rw [h1, h2]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, min_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hu, min_eq_left (by linarith)]; ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-‖x‖ ^ 2 - ‖y‖ ^ 2) * |Real.exp (-u) - Real.exp u|
      ≤ Real.exp (-‖x‖ ^ 2 - ‖y‖ ^ 2) * (2 * |u| * Real.exp |u|) := by gcongr
    _ = 2 * |u| * (Real.exp (-‖x‖ ^ 2 - ‖y‖ ^ 2) * Real.exp |u|) := by ring
    _ = 2 * |u| * Real.exp (-(min (‖x + y‖ ^ 2) (‖x - y‖ ^ 2))) := by rw [← Real.exp_add, hmin]
    _ ≤ 2 * (2 * ‖x‖ * ‖y‖) * Real.exp (-(min (‖x + y‖ ^ 2) (‖x - y‖ ^ 2))) := by gcongr
    _ = 4 * ‖x‖ * ‖y‖ * Real.exp (-(min (‖x + y‖ ^ 2) (‖x - y‖ ^ 2))) := by ring

private lemma half_mul_le_tanh_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc 0 hermiteCutoffA) :
    t / 2 ≤ Real.tanh t := by
  have ht0 : 0 ≤ t := ht.1.le
  have hsinh_ge : t ≤ Real.sinh t := by
    have hm : MonotoneOn (fun s ↦ Real.sinh s - s) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun s _ ↦ ((Real.hasDerivAt_sinh s).fun_sub
          (hasDerivAt_id s)).differentiableAt.differentiableWithinAt)
        fun s _ ↦ ?_
      have hd : HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh s - 1) s :=
        (Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id s)
      rw [hd.deriv]; linarith [Real.one_le_cosh s]
    have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0
    simp only [Real.sinh_zero, sub_zero] at this; linarith
  have hcosh_le : Real.cosh t ≤ 2 := by
    have hcA : Real.cosh hermiteCutoffA ≤ 2 := by
      rw [hermiteCutoffA_def, Real.cosh_eq]
      have h1 : Real.exp ((1 / 2 : ℝ) * Real.log 3) = Real.sqrt 3 := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.sqrt_eq_rpow]
      have h2 : Real.exp (-((1 / 2 : ℝ) * Real.log 3)) = (Real.sqrt 3)⁻¹ := by rw [Real.exp_neg, h1]
      rw [h1, h2]
      have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hinv : (Real.sqrt 3)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; exact Real.one_le_sqrt.mpr (by norm_num)
      linarith
    exact (Real.cosh_le_cosh.mpr
      (by rw [abs_of_nonneg ht0, abs_of_pos hermiteCutoffA_pos]; exact ht.2)).trans hcA
  rw [Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ (by norm_num) (Real.cosh_pos t)]; nlinarith

private lemma hermiteHeatKernel_pref_le {d : ℕ} {m t : ℝ} (hm : -(d : ℝ) ≤ m)
    (ht : t ∈ Set.Ioc (0 : ℝ) hermiteCutoffA) :
    (1 - Real.tanh t) ^ ((m + (d : ℝ)) / 2) / (1 + Real.tanh t) ^ ((m - (d : ℝ)) / 2) /
        (4 * Real.pi * Real.tanh t) ^ ((d : ℝ) / 2) ≤
      max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
  have ht0 : 0 < t := ht.1
  set s := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht0
  have hpref := hermitePrefactor_le (d := d) hm ht0
  have hs_ge : t / 2 ≤ s := half_mul_le_tanh_of_mem_Ioc ht
  have hs_pow : s ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hs0.le, Real.rpow_neg ht0.le, ← Real.inv_rpow hs0.le,
      ← Real.inv_rpow ht0.le]
    have hinv : s⁻¹ ≤ 2 * t⁻¹ := by
      rw [← div_eq_mul_inv]; exact (inv_anti₀ (by positivity) hs_ge).trans_eq (by rw [inv_div])
    calc (s⁻¹) ^ ((d : ℝ) / 2) ≤ (2 * t⁻¹) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hinv (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * (t⁻¹) ^ ((d : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
  calc (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)
      ≤ max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          s ^ (-(d : ℝ) / 2) := hpref
    _ ≤ max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by gcongr
    _ = max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by ring

private lemma hermiteHeatKernel_le_of_mem_Ioc {d : ℕ} {m : ℝ} (hm : -(d : ℝ) ≤ m) :
    ∃ C > 0, ∀ t ∈ Set.Ioc (0 : ℝ) hermiteCutoffA, ∀ x y : EuclideanSpace ℝ (Fin d),
      hermiteHeatKernel d m t x y ≤
        C * t ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2 / (4 * t))) := by
  set C : ℝ := max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      (2 : ℝ) ^ ((d : ℝ) / 2)
  refine ⟨C, by positivity, fun t ht x y ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  rw [hermiteHeatKernel_eq_tanh_form ht0 x y]
  set s := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht0
  have hpref := hermiteHeatKernel_pref_le (d := d) hm ht
  have hexp_le : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) ≤
      Real.exp (-(‖x - y‖ ^ 2 / (4 * t))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : ‖x - y‖ ^ 2 / t ≤ ‖x - y‖ ^ 2 / s :=
      div_le_div_of_nonneg_left (sq_nonneg _) hs0 (hermiteTanh_lt_self ht0).le
    have hadd : 0 ≤ s * ‖x + y‖ ^ 2 := by positivity
    linarith [show (1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t) = ‖x - y‖ ^ 2 / (4 * t) by ring]
  calc (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)
      = ((1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) := by ring
    _ ≤ (C * t ^ (-(d : ℝ) / 2)) * Real.exp (-(‖x - y‖ ^ 2 / (4 * t))) := by gcongr
    _ = C * t ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2 / (4 * t))) := by ring

/-- Off-diagonal decay of the truncated kernel: for `m ≥ -d` and `σ > 0`, there is `c > 0`
such that for all `x ≠ y`, the truncated kernel integrand is integrable on `(0, A)` and
`hermiteTruncKernel d m σ x y ≤ c / ‖x - y‖^(d + 2σ)`. -/
theorem exists_hermiteTruncKernel_le {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m) (hσ : 0 < σ) :
    ∃ c > 0, ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      IntegrableOn (fun t ↦ hermiteHeatKernel d m t x y / t ^ (1 + σ))
        (Set.Ioo 0 hermiteCutoffA) volume ∧
      hermiteTruncKernel d m σ x y ≤ c / ‖x - y‖ ^ ((d : ℝ) + 2 * σ) := by
  obtain ⟨C0, hC0, hK⟩ := hermiteHeatKernel_le_of_mem_Ioc (d := d) hm
  set p : ℝ := (d : ℝ) / 2 + σ
  have hp : 0 < p := by positivity
  set c : ℝ := C0 * 4 ^ p * Real.Gamma p
  have hc : 0 < c := by have : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp; positivity
  refine ⟨c, hc, fun x y hxy ↦ ?_⟩
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set a : ℝ := ‖x - y‖ ^ 2 / 4
  have ha : 0 < a := by positivity
  have hdom : IntegrableOn (fun t : ℝ ↦ C0 * (Real.exp (-(a / t)) * t ^ (-p - 1)))
      (Set.Ioo 0 hermiteCutoffA) volume :=
    ((integrableOn_Ioi_exp_neg_div_mul_rpow ha hp).mono_set Set.Ioo_subset_Ioi_self).const_mul C0
  have hmeas : AEStronglyMeasurable (fun t ↦ hermiteHeatKernel d m t x y / t ^ (1 + σ))
      (volume.restrict (Set.Ioo 0 hermiteCutoffA)) :=
    (((measurable_hermiteHeatKernel_uncurry d m x).comp
      (measurable_id.prodMk measurable_const)).div (measurable_id.pow_const _)).aestronglyMeasurable
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
      hermiteHeatKernel d m t x y / t ^ (1 + σ) ≤ C0 * (Real.exp (-(a / t)) * t ^ (-p - 1)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1 := hK t ⟨ht.1, ht.2.le⟩ x y
    have hpow_eq : t ^ (-(d : ℝ) / 2) / t ^ (1 + σ) = t ^ (-p - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; congr 1; simp only [p]; ring
    have ha_eq : ‖x - y‖ ^ 2 / (4 * t) = a / t := by simp only [a]; ring
    calc hermiteHeatKernel d m t x y / t ^ (1 + σ)
        ≤ (C0 * t ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2 / (4 * t)))) / t ^ (1 + σ) := by
          gcongr
      _ = C0 * (Real.exp (-(a / t)) * (t ^ (-(d : ℝ) / 2) / t ^ (1 + σ))) := by
          rw [ha_eq]; ring
      _ = C0 * (Real.exp (-(a / t)) * t ^ (-p - 1)) := by rw [hpow_eq]
  have hint : IntegrableOn (fun t ↦ hermiteHeatKernel d m t x y / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume := by
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun t ht ↦ ?_))
    rw [Real.norm_of_nonneg
      (div_nonneg (hermiteHeatKernel_nonneg ht.1 x y) (Real.rpow_nonneg ht.1.le _))]
    exact hbound t ht
  refine ⟨hint, ?_⟩
  rw [hermiteTruncKernel_def]
  have hint_le := setIntegral_mono_on hint hdom measurableSet_Ioo hbound
  rw [integral_const_mul] at hint_le
  have hgam := setIntegral_Ioo_exp_neg_div_mul_rpow_le (A := hermiteCutoffA) ha hp
  have ha_pow : a ^ (-p) = 4 ^ p / ‖x - y‖ ^ ((d : ℝ) + 2 * σ) := by
    rw [Real.rpow_neg ha.le, show a = ‖x - y‖ ^ 2 / 4 from rfl,
      Real.div_rpow (sq_nonneg _) (by norm_num), inv_div]
    have hsq : (‖x - y‖ ^ 2) ^ p = ‖x - y‖ ^ ((d : ℝ) + 2 * σ) := by
      rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hnorm_pos.le]
      congr 1; simp only [p]; push_cast; ring
    rw [hsq, div_eq_mul_inv, mul_comm]
  calc ∫ t in Set.Ioo (0 : ℝ) hermiteCutoffA, hermiteHeatKernel d m t x y / t ^ (1 + σ)
      ≤ C0 * ∫ t in Set.Ioo (0 : ℝ) hermiteCutoffA, Real.exp (-(a / t)) * t ^ (-p - 1) := hint_le
    _ ≤ C0 * (a ^ (-p) * Real.Gamma p) := by gcongr
    _ = c / ‖x - y‖ ^ ((d : ℝ) + 2 * σ) := by rw [ha_pow]; simp only [c]; ring

/-! ### Part 2: Symmetric cancellation smoothness bounds -/

private lemma exp_neg_le_sqrt_inv {r : ℝ} (hr : 0 < r) : Real.exp (-r) ≤ r ^ (-(1 / 2 : ℝ)) := by
  have h1 : r ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
  have h2 : r ^ (1 / 2 : ℝ) ≤ (Real.exp (2 * r)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hr.le h1 (by norm_num)
  have h3 : (Real.exp (2 * r)) ^ (1 / 2 : ℝ) = Real.exp r := by rw [← Real.exp_mul]; congr 1; ring
  rw [h3] at h2
  rw [Real.rpow_neg hr.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hr _),
    Real.exp_neg, ← div_eq_inv_mul, div_le_one (Real.exp_pos r)]
  exact h2

private lemma hermiteHeatKernel_sub_pt_le {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m) :
    ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA, ∀ x y : EuclideanSpace ℝ (Fin d),
      |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ) ≤
        2 * (max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          (2 : ℝ) ^ ((d : ℝ) / 2)) * ‖x‖ * ‖y‖ *
          (Real.exp (-(‖y‖ ^ 2 / (4 * t))) * t ^ (-((d : ℝ) / 2 + σ - 1) - 1)) := by
  intro t ht x y
  have ht0 : 0 < t := ht.1
  rw [hermiteHeatKernel_eq_tanh_form ht0 x (x + y), hermiteHeatKernel_eq_tanh_form ht0 x (x - y)]
  set s := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht0
  have hs_lt : s < t := hermiteTanh_lt_self ht0
  set pref : ℝ := (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) /
      (4 * Real.pi * s) ^ ((d : ℝ) / 2)
  have h1ps : 0 < 1 + s := by linarith [hermiteTanh_lt_one t]
  have h1ms : 0 < 1 - s := sub_pos.mpr (hermiteTanh_lt_one t)
  have hpref_nonneg : 0 ≤ pref :=
    div_nonneg (div_nonneg (Real.rpow_nonneg h1ms.le _) (Real.rpow_nonneg h1ps.le _))
      (Real.rpow_nonneg (by positivity) _)
  have hpref_le := hermiteHeatKernel_pref_le (d := d) hm ⟨ht0, ht.2.le⟩
  have hnorm_p : ‖x - (x + y)‖ ^ 2 = ‖y‖ ^ 2 := by rw [show x - (x + y) = -y by abel, norm_neg]
  have hnorm_m : ‖x - (x - y)‖ ^ 2 = ‖y‖ ^ 2 := by rw [show x - (x - y) = y by abel]
  have hadd_p : x + (x + y) = (2 : ℝ) • x + y := by module
  have hadd_m : x + (x - y) = (2 : ℝ) • x - y := by module
  have hexp_fact :
      (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) *
          Real.exp (-(1 / 4) * (‖x - (x + y)‖ ^ 2 / s + s * ‖x + (x + y)‖ ^ 2)) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2) -
      (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) *
          Real.exp (-(1 / 4) * (‖x - (x - y)‖ ^ 2 / s + s * ‖x + (x - y)‖ ^ 2)) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2) =
      pref * Real.exp (-(‖y‖ ^ 2 / (4 * s))) *
        (Real.exp (-(s / 4 * ‖(2 : ℝ) • x + y‖ ^ 2)) -
         Real.exp (-(s / 4 * ‖(2 : ℝ) • x - y‖ ^ 2))) := by
    rw [hnorm_p, hnorm_m, hadd_p, hadd_m]
    have ha1 : -(1 / 4) * (‖y‖ ^ 2 / s + s * ‖(2 : ℝ) • x + y‖ ^ 2) =
        -(‖y‖ ^ 2 / (4 * s)) + -(s / 4 * ‖(2 : ℝ) • x + y‖ ^ 2) := by ring
    have ha2 : -(1 / 4) * (‖y‖ ^ 2 / s + s * ‖(2 : ℝ) • x - y‖ ^ 2) =
        -(‖y‖ ^ 2 / (4 * s)) + -(s / 4 * ‖(2 : ℝ) • x - y‖ ^ 2) := by ring
    rw [ha1, ha2, Real.exp_add, Real.exp_add]; simp only [pref]; ring
  set u : EuclideanSpace ℝ (Fin d) := Real.sqrt s • x
  set v : EuclideanSpace ℝ (Fin d) := (Real.sqrt s / 2) • y
  have huv_p : ‖u + v‖ ^ 2 = s / 4 * ‖(2 : ℝ) • x + y‖ ^ 2 := by
    have hvec : u + v = (Real.sqrt s / 2) • ((2 : ℝ) • x + y) := by
      simp only [u, v]; rw [smul_add, smul_smul]; congr 2; ring
    rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
      Real.sq_sqrt hs0.le]; ring
  have huv_m : ‖u - v‖ ^ 2 = s / 4 * ‖(2 : ℝ) • x - y‖ ^ 2 := by
    have hvec : u - v = (Real.sqrt s / 2) • ((2 : ℝ) • x - y) := by
      simp only [u, v]; rw [smul_sub, smul_smul]; congr 2; ring
    rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
      Real.sq_sqrt hs0.le]; ring
  have habs_diff : |Real.exp (-(s / 4 * ‖(2 : ℝ) • x + y‖ ^ 2)) -
      Real.exp (-(s / 4 * ‖(2 : ℝ) • x - y‖ ^ 2))| ≤ 2 * t * ‖x‖ * ‖y‖ := by
    rw [← huv_p, ← huv_m]
    have hlab := abs_exp_neg_norm_add_sq_sub_le u v
    have hexp1 : Real.exp (-(min (‖u + v‖ ^ 2) (‖u - v‖ ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min (sq_nonneg _) (sq_nonneg _)))
    have hnu : ‖u‖ = Real.sqrt s * ‖x‖ := by
      simp [u, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
    have hnv : ‖v‖ = (Real.sqrt s / 2) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg s) (by norm_num))]
    calc |Real.exp (-‖u + v‖ ^ 2) - Real.exp (-‖u - v‖ ^ 2)|
        ≤ 4 * ‖u‖ * ‖v‖ * Real.exp (-(min (‖u + v‖ ^ 2) (‖u - v‖ ^ 2))) := hlab
      _ ≤ 4 * ‖u‖ * ‖v‖ * 1 := by gcongr
      _ = 2 * (Real.sqrt s * Real.sqrt s) * ‖x‖ * ‖y‖ := by rw [hnu, hnv]; ring
      _ = 2 * s * ‖x‖ * ‖y‖ := by rw [Real.mul_self_sqrt hs0.le]
      _ ≤ 2 * t * ‖x‖ * ‖y‖ := by gcongr
  have hexp_ys : Real.exp (-(‖y‖ ^ 2 / (4 * s))) ≤ Real.exp (-(‖y‖ ^ 2 / (4 * t))) := by
    refine Real.exp_le_exp.mpr ?_
    have : ‖y‖ ^ 2 / (4 * t) ≤ ‖y‖ ^ 2 / (4 * s) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith
  have hpow_eq : t ^ (-(d : ℝ) / 2) * t / t ^ (1 + σ) = t ^ (-((d : ℝ) / 2 + σ - 1) - 1) := by
    have ht1_eq : (t : ℝ) = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    calc t ^ (-(d : ℝ) / 2) * t / t ^ (1 + σ)
        = t ^ (-(d : ℝ) / 2) * t ^ (1 : ℝ) * (t ^ (1 + σ))⁻¹ := by rw [div_eq_mul_inv, ← ht1_eq]
      _ = t ^ (-(d : ℝ) / 2 + 1 + -(1 + σ)) := by
          rw [← Real.rpow_add ht0, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
      _ = t ^ (-((d : ℝ) / 2 + σ - 1) - 1) := by congr 1; ring
  rw [hexp_fact, abs_mul, abs_mul, abs_of_nonneg hpref_nonneg, abs_of_pos (Real.exp_pos _)]
  set C0 : ℝ := max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      (2 : ℝ) ^ ((d : ℝ) / 2)
  have h1 : pref * Real.exp (-(‖y‖ ^ 2 / (4 * s))) *
      |Real.exp (-(s / 4 * ‖(2 : ℝ) • x + y‖ ^ 2)) -
       Real.exp (-(s / 4 * ‖(2 : ℝ) • x - y‖ ^ 2))| ≤
      (C0 * t ^ (-(d : ℝ) / 2)) * Real.exp (-(‖y‖ ^ 2 / (4 * t))) * (2 * t * ‖x‖ * ‖y‖) := by gcongr
  refine (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg ht0.le (1 + σ))).trans_eq ?_
  rw [← hpow_eq]; ring

private lemma integral_rpow_Ioo_of_neg_one_lt {r A : ℝ} (hA : 0 < A) (hr : -1 < r) :
    ∫ t in Set.Ioo 0 A, t ^ r = A ^ (r + 1) / (r + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hA.le,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_abs_hermiteHeatKernel_sub_of_le {d : ℕ} {m σ : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) {g : ℝ → ℝ}
    (hdom : IntegrableOn g (Set.Ioo 0 hermiteCutoffA) volume)
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
      |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ) ≤
        g t) :
    IntegrableOn (fun t ↦ |hermiteHeatKernel d m t x (x + y) -
      hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ)) (Set.Ioo 0 hermiteCutoffA) volume := by
  have hm1 : Measurable (fun t : ℝ ↦ hermiteHeatKernel d m t x (x + y)) :=
    (measurable_hermiteHeatKernel_uncurry d m x).comp (measurable_id.prodMk measurable_const)
  have hm2 : Measurable (fun t : ℝ ↦ hermiteHeatKernel d m t x (x - y)) :=
    (measurable_hermiteHeatKernel_uncurry d m x).comp (measurable_id.prodMk measurable_const)
  refine hdom.mono' (((continuous_abs.measurable.comp (hm1.sub hm2)).div
    (measurable_id.pow_const _)).aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun t ht ↦ ?_))
  rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.1.le _))]
  exact hb t ht

/-- Symmetric cancellation smoothness bound on the unit ball: for `m ≥ -d` and `σ > 0`, there is
`c > 0` such that for all `x, y` with `y ≠ 0` and `‖y‖ ≤ 1`,
`∫_0^A |h_t(x, x + y) - h_t(x, x - y)| t^{-(1 + σ)} dt ≤ c ‖x‖ / ‖y‖^{max(d + 2σ - 3, 0)}`. -/
theorem exists_integral_abs_hermiteHeatKernel_sub_le {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ : 0 < σ) :
    ∃ c > 0, ∀ x y : EuclideanSpace ℝ (Fin d), y ≠ 0 → ‖y‖ ≤ 1 →
      IntegrableOn (fun t ↦ |hermiteHeatKernel d m t x (x + y) -
        hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ)) (Set.Ioo 0 hermiteCutoffA) volume ∧
      (∫ t in Set.Ioo 0 hermiteCutoffA,
        |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| /
          t ^ (1 + σ)) ≤ c * ‖x‖ / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0 := by
  set C0 : ℝ := max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      (2 : ℝ) ^ ((d : ℝ) / 2)
  set q : ℝ := (d : ℝ) / 2 + σ - 1
  have hpt := hermiteHeatKernel_sub_pt_le (d := d) (σ := σ) hm
  rcases lt_trichotomy q 0 with hq_neg | hq_zero | hq_pos
  · have hqp : 0 < -q := neg_pos.mpr hq_neg
    set c : ℝ := 2 * C0 * (hermiteCutoffA ^ (-q) / (-q))
    have hc : 0 < c := by
      have : 0 < hermiteCutoffA ^ (-q) := Real.rpow_pos_of_pos hermiteCutoffA_pos _; positivity
    refine ⟨c, hc, fun x y _ hy1 ↦ ?_⟩
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * C0 * ‖x‖ * ‖y‖ * t ^ (-q - 1))
        (Set.Ioo 0 hermiteCutoffA) volume :=
      (integrableOn_rpow_Ioo_of_neg_one_lt (by linarith)).const_mul _
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
        |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ) ≤
          2 * C0 * ‖x‖ * ‖y‖ * t ^ (-q - 1) := by
      intro t ht
      have hexp1 : Real.exp (-(‖y‖ ^ 2 / (4 * t))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by linarith [ht.1])))
      have h1 : 2 * C0 * ‖x‖ * ‖y‖ * (Real.exp (-(‖y‖ ^ 2 / (4 * t))) * t ^ (-q - 1)) ≤
          2 * C0 * ‖x‖ * ‖y‖ * (1 * t ^ (-q - 1)) := by
        have htnn : 0 ≤ t ^ (-q - 1) := Real.rpow_nonneg ht.1.le _; gcongr
      exact (hpt t ht x y).trans (h1.trans_eq (by ring))
    have hint := integrableOn_abs_hermiteHeatKernel_sub_of_le x y hdom hbound
    refine ⟨hint, ?_⟩
    have hint_le := setIntegral_mono_on hint hdom measurableSet_Ioo hbound
    have hval := integral_rpow_Ioo_of_neg_one_lt hermiteCutoffA_pos
      (by linarith : (-1 : ℝ) < -q - 1)
    rw [show -q - 1 + 1 = -q by ring] at hval
    rw [integral_const_mul, hval] at hint_le
    have hmax : max ((d : ℝ) + 2 * σ - 3) 0 = 0 := by
      rw [max_eq_right]; simp only [q] at hq_neg; linarith
    rw [hmax, Real.rpow_zero, div_one]
    have hpos_term : 0 ≤ hermiteCutoffA ^ (-q) / (-q) :=
      div_nonneg (Real.rpow_nonneg hermiteCutoffA_pos.le _) hqp.le
    calc ∫ t in Set.Ioo 0 hermiteCutoffA,
          |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ)
        ≤ 2 * C0 * ‖x‖ * ‖y‖ * (hermiteCutoffA ^ (-q) / (-q)) := hint_le
      _ ≤ 2 * C0 * ‖x‖ * 1 * (hermiteCutoffA ^ (-q) / (-q)) := by gcongr
      _ = c * ‖x‖ := by simp only [c]; ring
  · set c : ℝ := 4 * C0 * (2 * Real.sqrt hermiteCutoffA)
    have hc : 0 < c := by
      have : 0 < Real.sqrt hermiteCutoffA := Real.sqrt_pos.mpr hermiteCutoffA_pos; positivity
    refine ⟨c, hc, fun x y hy _ ↦ ?_⟩
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hdom : IntegrableOn (fun t : ℝ ↦ 4 * C0 * ‖x‖ * t ^ (-(1 / 2 : ℝ)))
        (Set.Ioo 0 hermiteCutoffA) volume :=
      (integrableOn_rpow_Ioo_of_neg_one_lt (by norm_num)).const_mul _
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
        |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ) ≤
          4 * C0 * ‖x‖ * t ^ (-(1 / 2 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hr : 0 < ‖y‖ ^ 2 / (4 * t) := by positivity
      have hexp := exp_neg_le_sqrt_inv hr
      have hsqrt_eq : (‖y‖ ^ 2 / (4 * t)) ^ (-(1 / 2 : ℝ)) = 2 * t ^ (1 / 2 : ℝ) / ‖y‖ := by
        rw [Real.rpow_neg hr.le, Real.div_rpow (sq_nonneg _) (by positivity), inv_div,
          Real.mul_rpow (by norm_num) ht0.le, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy0.le]
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
        have h21 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h4, h21, Real.rpow_one]
      have ht_pow : t ^ (1 / 2 : ℝ) * t ^ (-q - 1) = t ^ (-(1 / 2 : ℝ)) := by
        rw [hq_zero, neg_zero, zero_sub, ← Real.rpow_add ht0]; congr 1; norm_num
      have ht_nn : 0 ≤ t ^ (-q - 1) := Real.rpow_nonneg ht0.le _
      have h1 : 2 * C0 * ‖x‖ * ‖y‖ * (Real.exp (-(‖y‖ ^ 2 / (4 * t))) * t ^ (-q - 1)) ≤
          2 * C0 * ‖x‖ * ‖y‖ * ((2 * t ^ (1 / 2 : ℝ) / ‖y‖) * t ^ (-q - 1)) := by
        rw [← hsqrt_eq]; gcongr
      refine (hpt t ht x y).trans (h1.trans_eq ?_)
      have heq : 2 * C0 * ‖x‖ * ‖y‖ * ((2 * t ^ (1 / 2 : ℝ) / ‖y‖) * t ^ (-q - 1)) =
          4 * C0 * ‖x‖ * (t ^ (1 / 2 : ℝ) * t ^ (-q - 1)) := by field_simp; ring
      rw [heq, ht_pow]
    have hint := integrableOn_abs_hermiteHeatKernel_sub_of_le x y hdom hbound
    refine ⟨hint, ?_⟩
    have hint_le := setIntegral_mono_on hint hdom measurableSet_Ioo hbound
    have hval := integral_rpow_Ioo_of_neg_one_lt hermiteCutoffA_pos
      (by norm_num : (-1 : ℝ) < -(1 / 2))
    have hval' : ∫ t in Set.Ioo 0 hermiteCutoffA, t ^ (-(1 / 2 : ℝ)) =
        2 * Real.sqrt hermiteCutoffA := by
      rw [hval, Real.sqrt_eq_rpow, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, div_eq_mul_inv,
        show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, mul_comm]
    rw [integral_const_mul, hval'] at hint_le
    have hmax : max ((d : ℝ) + 2 * σ - 3) 0 = 0 := by
      rw [max_eq_right]; simp only [q] at hq_zero; linarith
    rw [hmax, Real.rpow_zero, div_one]
    exact hint_le.trans_eq (by simp only [c]; ring)
  · set c : ℝ := 2 * C0 * 4 ^ q * Real.Gamma q
    have hc : 0 < c := by have : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq_pos; positivity
    refine ⟨c, hc, fun x y hy hy1 ↦ ?_⟩
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set a : ℝ := ‖y‖ ^ 2 / 4
    have ha : 0 < a := by positivity
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * C0 * ‖x‖ * ‖y‖ * (Real.exp (-(a / t)) * t ^ (-q - 1)))
        (Set.Ioo 0 hermiteCutoffA) volume :=
      ((integrableOn_Ioi_exp_neg_div_mul_rpow ha hq_pos).mono_set
        Set.Ioo_subset_Ioi_self).const_mul _
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
        |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ) ≤
          2 * C0 * ‖x‖ * ‖y‖ * (Real.exp (-(a / t)) * t ^ (-q - 1)) := by
      intro t ht
      have h1 := hpt t ht x y
      rw [show ‖y‖ ^ 2 / (4 * t) = a / t by simp only [a]; ring] at h1
      exact h1
    have hint := integrableOn_abs_hermiteHeatKernel_sub_of_le x y hdom hbound
    refine ⟨hint, ?_⟩
    have hint_le := setIntegral_mono_on hint hdom measurableSet_Ioo hbound
    rw [integral_const_mul] at hint_le
    have hgam := setIntegral_Ioo_exp_neg_div_mul_rpow_le (A := hermiteCutoffA) ha hq_pos
    have ha_pow : ‖y‖ * a ^ (-q) = 4 ^ q * ‖y‖ ^ (-((d : ℝ) + 2 * σ - 3)) := by
      rw [Real.rpow_neg ha.le, show a = ‖y‖ ^ 2 / 4 from rfl,
        Real.div_rpow (sq_nonneg _) (by norm_num), inv_div]
      have hsq : (‖y‖ ^ 2) ^ q = ‖y‖ ^ ((d : ℝ) + 2 * σ - 2) := by
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy0.le]
        congr 1; simp only [q]; push_cast; ring
      rw [hsq, div_eq_mul_inv, ← Real.rpow_neg hy0.le]
      calc ‖y‖ * (4 ^ q * ‖y‖ ^ (-((d : ℝ) + 2 * σ - 2)))
          = 4 ^ q * (‖y‖ ^ (1 : ℝ) * ‖y‖ ^ (-((d : ℝ) + 2 * σ - 2))) := by simp; ring
        _ = 4 ^ q * ‖y‖ ^ (-((d : ℝ) + 2 * σ - 3)) := by
            rw [← Real.rpow_add hy0]; congr 2; ring
    have hmax_le : ‖y‖ ^ (-((d : ℝ) + 2 * σ - 3)) ≤ (‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0)⁻¹ := by
      rw [← Real.rpow_neg hy0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1
        (by linarith [le_max_left ((d : ℝ) + 2 * σ - 3) 0])
    calc ∫ t in Set.Ioo 0 hermiteCutoffA,
          |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ)
        ≤ 2 * C0 * ‖x‖ * ‖y‖ *
            ∫ t in Set.Ioo 0 hermiteCutoffA, Real.exp (-(a / t)) * t ^ (-q - 1) := hint_le
      _ ≤ 2 * C0 * ‖x‖ * ‖y‖ * (a ^ (-q) * Real.Gamma q) := by gcongr
      _ = c * ‖x‖ * ‖y‖ ^ (-((d : ℝ) + 2 * σ - 3)) := by
          rw [show 2 * C0 * ‖x‖ * ‖y‖ * (a ^ (-q) * Real.Gamma q) =
              2 * C0 * ‖x‖ * (‖y‖ * a ^ (-q)) * Real.Gamma q by ring, ha_pow]
          simp only [c]; ring
      _ ≤ c * ‖x‖ * (‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0)⁻¹ := by gcongr
      _ = c * ‖x‖ / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0 := by rw [div_eq_mul_inv]

/-- Symmetric cancellation smoothness bound on an arbitrary closed ball `Metric.closedBall 0 δ`:
for `m ≥ -d`, `σ > 0`, `δ > 0`, and `x ∈ ℝ^d`, there is `c > 0` such that for all
`y ∈ Metric.closedBall 0 δ` with `y ≠ 0`, the cancellation integrand is integrable on `(0, A)`
and bounded by `c / ‖y‖^{max(d + 2σ - 3, 0)}`. -/
theorem exists_integral_abs_hermiteHeatKernel_sub_le_of_radius {d : ℕ} {m σ δ : ℝ}
    (hm : -(d : ℝ) ≤ m) (hσ : 0 < σ) (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun t ↦ |hermiteHeatKernel d m t x (x + y) -
        hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ)) (Set.Ioo 0 hermiteCutoffA) volume ∧
      (∫ t in Set.Ioo 0 hermiteCutoffA,
        |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| /
          t ^ (1 + σ)) ≤ c / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0 := by
  obtain ⟨c₁, hc₁, hsmall⟩ := exists_integral_abs_hermiteHeatKernel_sub_le (d := d) hm hσ
  obtain ⟨c₂, hc₂, htrunc⟩ := exists_hermiteTruncKernel_le (d := d) hm hσ
  set β : ℝ := max ((d : ℝ) + 2 * σ - 3) 0
  have hβ : 0 ≤ β := le_max_right _ _
  set c : ℝ := max (c₁ * (‖x‖ + 1)) (2 * c₂ * δ ^ β)
  have hc : 0 < c := lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hδ β))
    (le_max_right _ _)
  refine ⟨c, hc, fun y hyδ hy0 ↦ ?_⟩
  by_cases hy1 : ‖y‖ ≤ 1
  · obtain ⟨hint, hle⟩ := hsmall x y hy0 hy1
    refine ⟨hint, hle.trans ?_⟩
    have hc_ge : c₁ * ‖x‖ ≤ c := by
      have h1 : c₁ * ‖x‖ ≤ c₁ * (‖x‖ + 1) := by gcongr; linarith
      exact h1.trans (le_max_left _ _)
    have hden_pos : 0 < ‖y‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) β
    exact div_le_div_of_nonneg_right hc_ge hden_pos.le
  · push Not at hy1
    have hxp : x ≠ x + y := fun h ↦ hy0 (by simpa using h.symm)
    have hxm : x ≠ x - y := fun h ↦ hy0 (by
      have : x - (x - y) = 0 := by rw [← h, sub_self]
      simpa using this)
    obtain ⟨hint_p, hle_p⟩ := htrunc x (x + y) hxp
    obtain ⟨hint_m, hle_m⟩ := htrunc x (x - y) hxm
    have hdom : IntegrableOn (fun t ↦ hermiteHeatKernel d m t x (x + y) / t ^ (1 + σ) +
        hermiteHeatKernel d m t x (x - y) / t ^ (1 + σ)) (Set.Ioo 0 hermiteCutoffA) volume :=
      hint_p.add hint_m
    have hpt_le : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
        |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| / t ^ (1 + σ) ≤
          hermiteHeatKernel d m t x (x + y) / t ^ (1 + σ) +
            hermiteHeatKernel d m t x (x - y) / t ^ (1 + σ) := by
      intro t ht
      have htp : 0 ≤ hermiteHeatKernel d m t x (x + y) := hermiteHeatKernel_nonneg ht.1 x (x + y)
      have htm : 0 ≤ hermiteHeatKernel d m t x (x - y) := hermiteHeatKernel_nonneg ht.1 x (x - y)
      have habs : |hermiteHeatKernel d m t x (x + y) - hermiteHeatKernel d m t x (x - y)| ≤
          hermiteHeatKernel d m t x (x + y) + hermiteHeatKernel d m t x (x - y) :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg htp, abs_of_nonneg htm])
      rw [← add_div]
      exact div_le_div_of_nonneg_right habs (Real.rpow_nonneg ht.1.le _)
    have hint := integrableOn_abs_hermiteHeatKernel_sub_of_le x y hdom hpt_le
    refine ⟨hint, ?_⟩
    have hint_le := setIntegral_mono_on hint hdom measurableSet_Ioo hpt_le
    rw [integral_add hint_p hint_m, ← hermiteTruncKernel_def, ← hermiteTruncKernel_def] at hint_le
    have hnp : ‖x - (x + y)‖ = ‖y‖ := by rw [show x - (x + y) = -y by abel, norm_neg]
    have hnm : ‖x - (x - y)‖ = ‖y‖ := by rw [show x - (x - y) = y by abel]
    rw [hnp] at hle_p; rw [hnm] at hle_m
    have hpow_ge1 : 1 ≤ ‖y‖ ^ ((d : ℝ) + 2 * σ) :=
      Real.one_le_rpow hy1.le (by positivity)
    have hsum_le : hermiteTruncKernel d m σ x (x + y) + hermiteTruncKernel d m σ x (x - y) ≤
        2 * c₂ := by
      have hp1 : c₂ / ‖y‖ ^ ((d : ℝ) + 2 * σ) ≤ c₂ := div_le_self hc₂.le hpow_ge1
      linarith
    have hy_le_δ : ‖y‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hyδ
    have hyβ_le : ‖y‖ ^ β ≤ δ ^ β := Real.rpow_le_rpow (norm_nonneg y) hy_le_δ hβ
    have hc_ge : 2 * c₂ * ‖y‖ ^ β ≤ c := by
      calc 2 * c₂ * ‖y‖ ^ β ≤ 2 * c₂ * δ ^ β := by gcongr
        _ ≤ c := le_max_right _ _
    have hden_pos : 0 < ‖y‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) β
    exact (hint_le.trans hsum_le).trans ((le_div_iff₀ hden_pos).mpr hc_ge)

/-! ### Part 3: Far-field super-Gaussian decay of the truncated kernel -/

private lemma hermite_far_field_quad_bound {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {s t : ℝ} (hs0 : 0 < s) (hsA : s < 1 / 2) (hs_lt : s < t)
    (hxy : 10 * max ‖x‖ 1 ≤ ‖y‖) :
    -(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2) ≤
      -(1 / 2 + (1 / 1000 : ℝ)) * ‖y‖ ^ 2 + -((1 / 100 : ℝ) * ‖x - y‖ ^ 2 / 4 / t) := by
  have hyx10 : 10 * ‖x‖ ≤ ‖y‖ := by linarith [le_max_left ‖x‖ 1]
  have hxy_lb : (9 / 10 : ℝ) * ‖y‖ ≤ ‖x - y‖ := by
    have h1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x; rw [norm_sub_rev] at h1; linarith
  have hxy_add_lb : (9 / 10 : ℝ) * ‖y‖ ≤ ‖x + y‖ := by
    have h1 : ‖y‖ - ‖-x‖ ≤ ‖y - -x‖ := norm_sub_norm_le y (-x)
    rw [norm_neg, sub_neg_eq_add, add_comm] at h1; linarith
  have ha_le : (1 / 100 : ℝ) * ‖x - y‖ ^ 2 / 4 / t ≤ (1 / 100 : ℝ) * ‖x - y‖ ^ 2 / (4 * s) := by
    rw [show (1 / 100 : ℝ) * ‖x - y‖ ^ 2 / 4 / t = (1 / 100 : ℝ) * ‖x - y‖ ^ 2 / (4 * t) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hs_52 : (5 / 2 : ℝ) ≤ s + s⁻¹ := by
    have h2s : 2 ≤ s⁻¹ := by
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ hs0 hsA.le
    have hmul : 0 ≤ (1 / 2 - s) * (s⁻¹ - 2) := mul_nonneg (by linarith) (by linarith)
    have hprod : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    linarith
  have h910_sub : (81 / 100 : ℝ) * ‖y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hxy_lb; linarith
  have h910_add : (81 / 100 : ℝ) * ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hxy_add_lb; linarith
  have h1 : (99 / 100 : ℝ) * ((81 / 100 : ℝ) * ‖y‖ ^ 2) * s⁻¹ ≤
      (99 / 100 : ℝ) * ‖x - y‖ ^ 2 / s := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h910_sub (by norm_num))
      (inv_nonneg.mpr hs0.le)
  have h2 : s * ((81 / 100 : ℝ) * ‖y‖ ^ 2) ≤ s * ‖x + y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h910_add hs0.le
  have h3 : (99 / 100 : ℝ) * ((81 / 100 : ℝ) * ‖y‖ ^ 2) * (5 / 2) ≤
      (99 / 100 : ℝ) * ((81 / 100 : ℝ) * ‖y‖ ^ 2) * (s + s⁻¹) :=
    mul_le_mul_of_nonneg_left hs_52 (by positivity)
  have h4 : (99 / 100 : ℝ) * ((81 / 100 : ℝ) * ‖y‖ ^ 2) * s ≤
      s * ((81 / 100 : ℝ) * ‖y‖ ^ 2) := by
    have hnn : 0 ≤ s * ((81 / 100 : ℝ) * ‖y‖ ^ 2) := by positivity
    linarith
  have h5 : (1 / 2 + (1 / 1000 : ℝ)) * ‖y‖ ^ 2 ≤
      (1 / 4 : ℝ) * ((99 / 100 : ℝ) * ((81 / 100 : ℝ) * ‖y‖ ^ 2) * (5 / 2)) := by
    have hnn : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    linarith
  have hsplit : -(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2) =
      -((1 / 4) * ((99 / 100 : ℝ) * ‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) +
        -((1 / 100 : ℝ) * ‖x - y‖ ^ 2 / (4 * s)) := by ring
  linarith

/-- Strengthened far-field super-Gaussian decay of the truncated kernel: for `m ≥ -d` and
`σ > 0`, there exist `c > 0` and `γ > 0` such that whenever `10 * max ‖x‖ 1 ≤ ‖y‖`,
the truncated kernel integrand is integrable on `(0, A)` and
`hermiteTruncKernel d m σ x y ≤ c * exp(-(1 / 2 + γ) * ‖y‖²)`. -/
theorem exists_hermiteTruncKernel_gaussian_decay {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ : 0 < σ) :
    ∃ c > 0, ∃ γ > 0, ∀ x y : EuclideanSpace ℝ (Fin d), 10 * max ‖x‖ 1 ≤ ‖y‖ →
      IntegrableOn (fun t ↦ hermiteHeatKernel d m t x y / t ^ (1 + σ))
        (Set.Ioo 0 hermiteCutoffA) volume ∧
      hermiteTruncKernel d m σ x y ≤ c * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) := by
  set C0 : ℝ := max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      (2 : ℝ) ^ ((d : ℝ) / 2)
  set η : ℝ := 1 / 100
  set γ : ℝ := 1 / 1000
  have hη : 0 < η := by norm_num
  have hγ : 0 < γ := by norm_num
  set p : ℝ := (d : ℝ) / 2 + σ
  have hp : 0 < p := by positivity
  set c : ℝ := C0 * (4 / η) ^ p * Real.Gamma p
  have hc : 0 < c := by have : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp; positivity
  refine ⟨c, hc, γ, hγ, fun x y hxy ↦ ?_⟩
  have hy10 : 10 ≤ ‖y‖ := by linarith [le_max_right ‖x‖ 1]
  have hyx10 : 10 * ‖x‖ ≤ ‖y‖ := by linarith [le_max_left ‖x‖ 1]
  have hxy_lb : (9 / 10 : ℝ) * ‖y‖ ≤ ‖x - y‖ := by
    have h1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x; rw [norm_sub_rev] at h1; linarith
  have hxy_ge1 : 1 ≤ ‖x - y‖ := by linarith
  have hne : x ≠ y := fun h ↦ by subst h; simp at hxy_ge1; linarith
  have hint := (exists_hermiteTruncKernel_le (d := d) hm hσ).choose_spec.2 x y hne
  refine ⟨hint.1, ?_⟩
  set a : ℝ := η * ‖x - y‖ ^ 2 / 4
  have ha : 0 < a := by positivity
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
      hermiteHeatKernel d m t x y / t ^ (1 + σ) ≤
        C0 * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) * (Real.exp (-(a / t)) * t ^ (-p - 1)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [hermiteHeatKernel_eq_tanh_form ht0 x y]
    set s := Real.tanh t
    have hs0 : 0 < s := hermiteTanh_pos ht0
    have hsA : s < 1 / 2 := by rw [← tanh_hermiteCutoffA]; exact hermiteTanh_strictMono ht.2
    have hpref := hermiteHeatKernel_pref_le (d := d) hm ⟨ht0, ht.2.le⟩
    have hexp_le : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) ≤
        Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) * Real.exp (-(a / t)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (hermite_far_field_quad_bound hs0 hsA (hermiteTanh_lt_self ht0) hxy)
    have h_num : (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) ≤
        (C0 * t ^ (-(d : ℝ) / 2)) *
          (Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) * Real.exp (-(a / t))) := by gcongr
    have h_div := div_le_div_of_nonneg_right h_num (Real.rpow_nonneg ht0.le (1 + σ))
    have hpow_eq : t ^ (-(d : ℝ) / 2) / t ^ (1 + σ) = t ^ (-p - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; congr 1; simp only [p]; ring
    refine le_trans (le_of_eq (by ring)) (h_div.trans_eq ?_)
    calc (C0 * t ^ (-(d : ℝ) / 2)) *
            (Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) * Real.exp (-(a / t))) / t ^ (1 + σ)
        = C0 * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) *
            (Real.exp (-(a / t)) * (t ^ (-(d : ℝ) / 2) / t ^ (1 + σ))) := by ring
      _ = C0 * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) * (Real.exp (-(a / t)) * t ^ (-p - 1)) := by
          rw [hpow_eq]
  have hdom : IntegrableOn (fun t : ℝ ↦
      C0 * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) * (Real.exp (-(a / t)) * t ^ (-p - 1)))
      (Set.Ioo 0 hermiteCutoffA) volume :=
    ((integrableOn_Ioi_exp_neg_div_mul_rpow ha hp).mono_set Set.Ioo_subset_Ioi_self).const_mul _
  rw [hermiteTruncKernel_def]
  have hint_le := setIntegral_mono_on hint.1 hdom measurableSet_Ioo hbound
  rw [integral_const_mul] at hint_le
  have hgam := setIntegral_Ioo_exp_neg_div_mul_rpow_le (A := hermiteCutoffA) ha hp
  have ha_le : a ^ (-p) ≤ (4 / η) ^ p := by
    rw [Real.rpow_neg ha.le, show a = η * ‖x - y‖ ^ 2 / 4 from rfl,
      Real.div_rpow (by positivity) (by norm_num), inv_div,
      Real.mul_rpow hη.le (sq_nonneg _), div_mul_eq_div_div, ← Real.div_rpow (by norm_num) hη.le]
    exact div_le_self (by positivity) (Real.one_le_rpow (by nlinarith) hp.le)
  calc ∫ t in Set.Ioo 0 hermiteCutoffA, hermiteHeatKernel d m t x y / t ^ (1 + σ)
      ≤ C0 * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) *
          ∫ t in Set.Ioo 0 hermiteCutoffA, Real.exp (-(a / t)) * t ^ (-p - 1) := hint_le
    _ ≤ C0 * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) * (a ^ (-p) * Real.Gamma p) := by gcongr
    _ ≤ C0 * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) * ((4 / η) ^ p * Real.Gamma p) := by gcongr
    _ = c * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) := by simp only [c]; ring

end TruncatedKernel

end Papers.arxiv_2211_06359

end
