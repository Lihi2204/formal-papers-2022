module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lévy–Khinchine Cosine and Khinchine Sinc Kernels

Analytic and Laplace-transform bounds for the nonnegative Lévy–Khinchine cosine kernel
$(1 - \cos(t x)) \frac{1 + x^2}{x^2}$ and Khinchine's averaged sinc kernel
$(1 - \frac{\sin(\delta x)}{\delta x}) \frac{1 + x^2}{x^2}$ in `arXiv:2204.13667v1` (Section 4).

## Main declarations

* `Papers.arxiv_2204_13667.cosineLevyKernel`, `Papers.arxiv_2204_13667.cosineLevyKernel_le`,
  `Papers.arxiv_2204_13667.integral_one_sub_cos_mul_exp_neg`,
  `Papers.arxiv_2204_13667.integral_cosineLevyKernel_mul_exp_neg`,
  `Papers.arxiv_2204_13667.integrableOn_sq_add_const_mul_exp_neg`,
  `Papers.arxiv_2204_13667.tendsto_setIntegral_Ioi_sq_add_const_mul_exp_neg`.
* `Papers.arxiv_2204_13667.khinchineSincKernel`,
  `Papers.arxiv_2204_13667.intervalIntegral_cosineLevyKernel_eq_khinchineSincKernel`,
  `Papers.arxiv_2204_13667.exists_pos_bounds_khinchineSincKernel`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 4 (`\label{ineq_cos}`, `main.tex` lines 604–615):
  `cosineLevyKernel`, `cosineLevyKernel_le`.
* `arXiv:2204.13667v1`, Section 4 (`\label{ineq_int_s2exp_e}`, `main.tex` lines 684–727):
  `integral_one_sub_cos_mul_exp_neg`, `integral_cosineLevyKernel_mul_exp_neg`,
  `integrableOn_sq_add_const_mul_exp_neg`, `tendsto_setIntegral_Ioi_sq_add_const_mul_exp_neg`.
* `arXiv:2204.13667v1`, Section 4 (`\label{conc_chideltfn}`, `main.tex` lines 791–807):
  `khinchineSincKernel`,
  `intervalIntegral_cosineLevyKernel_eq_khinchineSincKernel`,
  `exists_pos_bounds_khinchineSincKernel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter MeasureTheory Set
open scoped Topology

/-- The nonnegative Lévy–Khinchine cosine kernel `(1 - cos (t x)) * ((1 + x^2) / x^2)`, extended
continuously at `x = 0` by `t^2 / 2`. -/
noncomputable def cosineLevyKernel (t x : ℝ) : ℝ :=
  if x = 0 then t ^ 2 / 2 else (1 - Real.cos (t * x)) * ((1 + x ^ 2) / x ^ 2)

/-- Explicit `if`-formula for `cosineLevyKernel`. -/
theorem cosineLevyKernel_def (t x : ℝ) :
    cosineLevyKernel t x =
      if x = 0 then t ^ 2 / 2 else (1 - Real.cos (t * x)) * ((1 + x ^ 2) / x ^ 2) := by rfl

@[simp, grind =]
theorem cosineLevyKernel_zero (t : ℝ) : cosineLevyKernel t 0 = t ^ 2 / 2 := by
  simp [cosineLevyKernel]

@[grind =]
theorem cosineLevyKernel_of_ne_zero {t x : ℝ} (hx : x ≠ 0) :
    cosineLevyKernel t x = (1 - Real.cos (t * x)) * ((1 + x ^ 2) / x ^ 2) := by
  simp [cosineLevyKernel, hx]

private lemma cosineLevyKernel_eq_sinc (t x : ℝ) :
    cosineLevyKernel t x = t ^ 2 / 2 * Real.sinc (t * x / 2) ^ 2 * (1 + x ^ 2) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [cosineLevyKernel_of_ne_zero hx]
  by_cases ht : t = 0
  · simp [ht]
  have htx : t * x / 2 ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero htx, div_pow, Real.sin_sq_eq_half_sub,
    show 2 * (t * x / 2) = t * x by ring]
  field_simp

/-- Joint continuity of `(t, x) ↦ cosineLevyKernel t x` on `ℝ × ℝ`. -/
theorem continuous_cosineLevyKernel_uncurry :
    Continuous (Function.uncurry cosineLevyKernel) := by
  rw [show Function.uncurry cosineLevyKernel =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2 * Real.sinc (p.1 * p.2 / 2) ^ 2 * (1 + p.2 ^ 2) from
    funext fun ⟨t, x⟩ ↦ cosineLevyKernel_eq_sinc t x]
  fun_prop

/-- Continuity of `x ↦ cosineLevyKernel t x` for every `t : ℝ`. -/
@[fun_prop]
theorem continuous_cosineLevyKernel (t : ℝ) : Continuous (cosineLevyKernel t) :=
  continuous_cosineLevyKernel_uncurry.comp (Continuous.prodMk_right t)

/-- Nonnegativity of `cosineLevyKernel` on `ℝ × ℝ`. -/
theorem cosineLevyKernel_nonneg (t x : ℝ) : 0 ≤ cosineLevyKernel t x := by
  rw [cosineLevyKernel_eq_sinc]; positivity

/-- Global quadratic bound `cosineLevyKernel t x ≤ t^2 / 2 + 2` valid for all `t, x : ℝ`. -/
theorem cosineLevyKernel_le (t x : ℝ) : cosineLevyKernel t x ≤ t ^ 2 / 2 + 2 := by
  rcases le_or_gt (|t * x|) 2 with hle | hgt
  · rw [cosineLevyKernel_eq_sinc]
    have hsinc : Real.sinc (t * x / 2) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (Real.abs_sinc_le_one (t * x / 2))]
    have htx_sq : t ^ 2 * x ^ 2 ≤ 4 := by nlinarith [abs_le.mp hle]
    calc
      t ^ 2 / 2 * Real.sinc (t * x / 2) ^ 2 * (1 + x ^ 2)
        ≤ t ^ 2 / 2 * 1 * (1 + x ^ 2) := by gcongr
      _ = t ^ 2 / 2 + t ^ 2 * x ^ 2 / 2 := by ring
      _ ≤ t ^ 2 / 2 + 2 := by linarith
  · have hx : x ≠ 0 := by intro hx0; simp [hx0] at hgt; linarith
    rw [cosineLevyKernel_of_ne_zero hx]
    have hcos : 1 - Real.cos (t * x) ≤ 2 := by linarith [Real.neg_one_le_cos (t * x)]
    have hinv : (1 + x ^ 2) / x ^ 2 ≤ t ^ 2 / 4 + 1 := by
      have h1 : 2 ^ 2 < |t * x| ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
      rw [sq_abs] at h1; rw [div_le_iff₀ (sq_pos_of_ne_zero hx)]; nlinarith
    calc
      (1 - Real.cos (t * x)) * ((1 + x ^ 2) / x ^ 2)
        ≤ 2 * (t ^ 2 / 4 + 1) := mul_le_mul hcos hinv (by positivity) (by norm_num)
      _ = t ^ 2 / 2 + 2 := by ring

/-- Laplace integral `∫ s in (0, ∞), (1 - cos (s x)) exp (-s) = x^2 / (1 + x^2)` for all `x : ℝ`. -/
theorem integral_one_sub_cos_mul_exp_neg (x : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos (s * x)) * Real.exp (-s) = x ^ 2 / (1 + x ^ 2) := by
  have hx2_pos : 0 < 1 + x ^ 2 := by positivity
  let F : ℝ → ℝ := fun s ↦ (-1 - (x * Real.sin (s * x) - Real.cos (s * x)) / (1 + x ^ 2)) *
    Real.exp (-s)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F ((1 - Real.cos (s * x)) * Real.exp (-s)) s := by
    intro s _
    have hd_frac := (hasDerivAt_const s (-1 : ℝ)).fun_sub
      ((((((hasDerivAt_id' s).mul_const x).sin).const_mul x).fun_sub
        (((hasDerivAt_id' s).mul_const x).cos)).div_const (1 + x ^ 2))
    convert hd_frac.fun_mul (hasDerivAt_id' s).fun_neg.exp using 1
    field_simp [hx2_pos.ne']; ring
  have hnonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.cos (s * x)) * Real.exp (-s) := fun s _ ↦
    mul_nonneg (by linarith [Real.cos_le_one (s * x)]) (Real.exp_nonneg _)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hmaj : Tendsto (fun s : ℝ ↦ (1 + (|x| + 1) / (1 + x ^ 2)) * Real.exp (-s))
        atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 + (|x| + 1) / (1 + x ^ 2))
    refine squeeze_zero_norm (fun s ↦ ?_) hmaj
    have htrig : |x * Real.sin (s * x) - Real.cos (s * x)| ≤ |x| + 1 := by
      calc
        |x * Real.sin (s * x) - Real.cos (s * x)|
          ≤ |x * Real.sin (s * x)| + |Real.cos (s * x)| := abs_sub _ _
        _ ≤ |x| * 1 + 1 := by
            rw [abs_mul]; gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
        _ = |x| + 1 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |-1 - (x * Real.sin (s * x) - Real.cos (s * x)) / (1 + x ^ 2)| ≤
        |-1| + |(x * Real.sin (s * x) - Real.cos (s * x)) / (1 + x ^ 2)| := abs_sub _ _
    rw [abs_neg, abs_one, abs_div, abs_of_pos hx2_pos] at h1
    exact mul_le_mul_of_nonneg_right (h1.trans (by gcongr)) (Real.exp_nonneg _)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend) htend]
  simp only [F, zero_mul, Real.sin_zero, mul_zero, zero_sub, Real.cos_zero, neg_zero,
    Real.exp_zero, mul_one]
  field_simp [hx2_pos.ne']; ring

private lemma hasDerivAt_poly_exp_neg (C s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(u ^ 2 + 2 * u + 2 + C) * Real.exp (-u))
      ((s ^ 2 + C) * Real.exp (-s)) s := by
  have hd_poly := ((((hasDerivAt_pow 2 s).fun_add ((hasDerivAt_id' s).const_mul 2)).fun_add
    (hasDerivAt_const s 2)).fun_add (hasDerivAt_const s C)).fun_neg
  convert hd_poly.fun_mul (hasDerivAt_id' s).fun_neg.exp using 1
  norm_num; ring

private lemma tendsto_poly_exp_neg_atTop (C : ℝ) :
    Tendsto (fun u : ℝ ↦ -(u ^ 2 + 2 * u + 2 + C) * Real.exp (-u)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun u : ℝ ↦ -(u ^ 2 * Real.exp (-u) + 2 * (u ^ 1 * Real.exp (-u)) +
      (2 + C) * Real.exp (-u))) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 + C))).neg
  exact hsum.congr fun u ↦ by ring

private lemma integrableOn_sq_add_const_Ioi (C h : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (s ^ 2 + C) * Real.exp (-s)) (Ioi h) := by
  have hint_abs : IntegrableOn (fun s : ℝ ↦ (s ^ 2 + |C|) * Real.exp (-s)) (Ioi h) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hasDerivAt_poly_exp_neg |C| s)
      (fun s _ ↦ by positivity) (tendsto_poly_exp_neg_atTop |C|)
  refine (hint_abs.add ((integrableOn_exp_neg_Ioi h).const_mul (C - |C|))).congr_fun
    (fun s _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply]; ring

/-- Integrability of `s ↦ (s^2 + C) * exp (-s)` on `(0, ∞)` for every constant `C : ℝ`. -/
theorem integrableOn_sq_add_const_mul_exp_neg (C : ℝ) :
    MeasureTheory.IntegrableOn (fun s : ℝ ↦ (s ^ 2 + C) * Real.exp (-s)) (Set.Ioi 0)
      MeasureTheory.volume :=
  integrableOn_sq_add_const_Ioi C 0

/-- Tail decay `∫ s in (h, ∞), (s^2 + C) * exp (-s) → 0` as `h → +∞` for every `C : ℝ`. -/
theorem tendsto_setIntegral_Ioi_sq_add_const_mul_exp_neg (C : ℝ) :
    Filter.Tendsto (fun h : ℝ ↦ ∫ s in Set.Ioi h, (s ^ 2 + C) * Real.exp (-s))
      Filter.atTop (nhds 0) := by
  have heval : ∀ h : ℝ, ∫ s in Ioi h, (s ^ 2 + C) * Real.exp (-s) =
      (h ^ 2 + 2 * h + 2 + C) * Real.exp (-h) := fun h ↦ by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hasDerivAt_poly_exp_neg C s)
      (integrableOn_sq_add_const_Ioi C h) (tendsto_poly_exp_neg_atTop C)]; ring
  simp_rw [heval]
  have ht : Tendsto (fun u : ℝ ↦ -(-(u ^ 2 + 2 * u + 2 + C) * Real.exp (-u))) atTop (𝓝 0) := by
    simpa using (tendsto_poly_exp_neg_atTop C).neg
  exact ht.congr fun h ↦ by ring

/-- Laplace normalization `∫ s in (0, ∞), cosineLevyKernel s x * exp (-s) = 1` for all `x : ℝ`,
including `x = 0`. -/
theorem integral_cosineLevyKernel_mul_exp_neg (x : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), cosineLevyKernel s x * Real.exp (-s) = 1 := by
  by_cases hx : x = 0
  · subst hx; simp_rw [cosineLevyKernel_zero]
    rw [show (fun s : ℝ ↦ s ^ 2 / 2 * Real.exp (-s)) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * ((s ^ 2 + 0) * Real.exp (-s)) from funext fun s ↦ by ring,
      integral_const_mul, integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun s _ ↦ hasDerivAt_poly_exp_neg 0 s)
        (integrableOn_sq_add_const_mul_exp_neg 0) (tendsto_poly_exp_neg_atTop 0)]
    norm_num
  · simp_rw [cosineLevyKernel_of_ne_zero hx]
    rw [show (fun s : ℝ ↦ (1 - Real.cos (s * x)) * ((1 + x ^ 2) / x ^ 2) * Real.exp (-s)) =
        fun s : ℝ ↦ ((1 + x ^ 2) / x ^ 2) * ((1 - Real.cos (s * x)) * Real.exp (-s)) from
      funext fun s ↦ by ring, integral_const_mul, integral_one_sub_cos_mul_exp_neg]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hx1 : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp

/-- Khinchine's averaged sinc kernel `(1 - sin (δ x) / (δ x)) * ((1 + x^2) / x^2)`, extended
continuously at `x = 0` by `δ^2 / 6`. -/
noncomputable def khinchineSincKernel (δ x : ℝ) : ℝ :=
  if x = 0 then δ ^ 2 / 6 else (1 - Real.sin (δ * x) / (δ * x)) * ((1 + x ^ 2) / x ^ 2)

/-- Explicit `if`-formula for `khinchineSincKernel`. -/
theorem khinchineSincKernel_def (δ x : ℝ) :
    khinchineSincKernel δ x =
      if x = 0 then δ ^ 2 / 6 else (1 - Real.sin (δ * x) / (δ * x)) * ((1 + x ^ 2) / x ^ 2) := by
  rfl

@[simp, grind =]
theorem khinchineSincKernel_zero (δ : ℝ) : khinchineSincKernel δ 0 = δ ^ 2 / 6 := by
  simp [khinchineSincKernel]

@[grind =]
theorem khinchineSincKernel_of_ne_zero {δ x : ℝ} (hx : x ≠ 0) :
    khinchineSincKernel δ x = (1 - Real.sin (δ * x) / (δ * x)) * ((1 + x ^ 2) / x ^ 2) := by
  simp [khinchineSincKernel, hx]

/-- Averaging `s ↦ cosineLevyKernel s x` over `[0, δ]` (`0 < δ`) produces
`khinchineSincKernel δ x` for every `x : ℝ`. -/
theorem intervalIntegral_cosineLevyKernel_eq_khinchineSincKernel {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    δ⁻¹ * ∫ s in (0 : ℝ)..δ, cosineLevyKernel s x = khinchineSincKernel δ x := by
  by_cases hx : x = 0
  · subst hx
    rw [khinchineSincKernel_zero, show (fun s : ℝ ↦ cosineLevyKernel s 0) =
        fun s ↦ (1 / 2 : ℝ) * s ^ 2 from funext fun s ↦ by simp; ring,
      intervalIntegral.integral_const_mul, integral_pow]
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp; ring
  · simp_rw [cosineLevyKernel_of_ne_zero hx, khinchineSincKernel_of_ne_zero hx]
    rw [intervalIntegral.integral_mul_const]
    have hprim : ∀ s ∈ uIcc (0 : ℝ) δ,
        HasDerivAt (fun u : ℝ ↦ u - Real.sin (u * x) / x) (1 - Real.cos (s * x)) s := fun s _ ↦ by
      convert (hasDerivAt_id' s).fun_sub (((hasDerivAt_id' s).mul_const x).sin.div_const x) using 1
      rw [one_mul, mul_div_cancel_right₀ _ hx]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (Continuous.intervalIntegrable (by fun_prop) 0 δ)]
    simp only [zero_mul, Real.sin_zero, zero_div, sub_zero]
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp

/-- Continuity of `x ↦ khinchineSincKernel δ x` for `0 < δ`. -/
theorem continuous_khinchineSincKernel {δ : ℝ} (hδ : 0 < δ) :
    Continuous (khinchineSincKernel δ) := by
  rw [show khinchineSincKernel δ = fun x ↦ δ⁻¹ * ∫ s in (0 : ℝ)..δ, cosineLevyKernel s x from
    funext fun x ↦ (intervalIntegral_cosineLevyKernel_eq_khinchineSincKernel hδ x).symm]
  have hswap : Continuous (Function.uncurry fun x s ↦ cosineLevyKernel s x) :=
    continuous_cosineLevyKernel_uncurry.comp continuous_swap
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hswap 0 δ)

/-- Strict positivity of `khinchineSincKernel δ x` for `0 < δ` and all `x : ℝ`. -/
theorem khinchineSincKernel_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < khinchineSincKernel δ x := by
  by_cases hx : x = 0
  · subst hx; rw [khinchineSincKernel_zero]; positivity
  · rw [khinchineSincKernel_of_ne_zero hx]
    have hδx : δ * x ≠ 0 := mul_ne_zero hδ.ne' hx
    have habs : |Real.sin (δ * x) / (δ * x)| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr hδx)]; exact Real.abs_sin_lt_abs hδx
    exact mul_pos (sub_pos.mpr ((le_abs_self _).trans_lt habs)) (by positivity)

/-- Quadratic upper bound `khinchineSincKernel δ x ≤ δ^2 * (1 + x^2) / 6` for `0 < δ` and all
`x : ℝ`. -/
theorem khinchineSincKernel_le_sq_mul {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    khinchineSincKernel δ x ≤ δ ^ 2 * (1 + x ^ 2) / 6 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [khinchineSincKernel_of_ne_zero hx]
    set y : ℝ := δ * x
    have hy : y ≠ 0 := mul_ne_zero hδ.ne' hx
    have hsin : 1 - Real.sin y / y ≤ y ^ 2 / 6 := by
      rw [one_sub_div hy]
      calc
        (y - Real.sin y) / y ≤ |(y - Real.sin y) / y| := le_abs_self _
        _ = |y - Real.sin y| / |y| := abs_div _ _
        _ ≤ (|y| ^ 3 / 6) / |y| :=
            div_le_div_of_nonneg_right (Real.abs_sub_sin_le y) (abs_nonneg y)
        _ = |y| ^ 2 / 6 := by have hy_abs : |y| ≠ 0 := abs_ne_zero.mpr hy; field_simp
        _ = y ^ 2 / 6 := by rw [sq_abs]
    calc
      (1 - Real.sin y / y) * ((1 + x ^ 2) / x ^ 2)
        ≤ (y ^ 2 / 6) * ((1 + x ^ 2) / x ^ 2) := mul_le_mul_of_nonneg_right hsin (by positivity)
      _ = δ ^ 2 * (1 + x ^ 2) / 6 := by dsimp only [y]; field_simp

/-- Tail lower bound `1 / 2 ≤ khinchineSincKernel δ x` whenever `0 < δ`, `0 < R`, `2 ≤ δ * R`,
and `R ≤ |x|`. -/
theorem half_le_khinchineSincKernel_of_le_abs {δ R x : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hδR : 2 ≤ δ * R) (hx : R ≤ |x|) : (1 / 2 : ℝ) ≤ khinchineSincKernel δ x := by
  have hx_ne : x ≠ 0 := abs_pos.mp (hR.trans_le hx)
  rw [khinchineSincKernel_of_ne_zero hx_ne]
  have h2_le : 2 ≤ |δ * x| := by
    rw [abs_mul, abs_of_pos hδ]; exact hδR.trans (mul_le_mul_of_nonneg_left hx hδ.le)
  have hsin_le : Real.sin (δ * x) / (δ * x) ≤ 1 / 2 :=
    (Real.sin_div_le_inv_abs (δ * x)).trans ((inv_anti₀ (by norm_num) h2_le).trans_eq (by norm_num))
  have h2 : 1 ≤ (1 + x ^ 2) / x ^ 2 := (le_div_iff₀ (sq_pos_of_ne_zero hx_ne)).mpr (by linarith)
  nlinarith

private lemma one_sub_sin_div_le_two {y : ℝ} (hy : y ≠ 0) : 1 - Real.sin y / y ≤ 2 := by
  have hsinc : -1 ≤ Real.sin y / y := by
    rw [← Real.sinc_of_ne_zero hy]; exact Real.neg_one_le_sinc y
  linarith

/-- Existence of positive lower and upper constants bounding `khinchineSincKernel δ` uniformly
on `ℝ` for every `0 < δ`. -/
theorem exists_pos_bounds_khinchineSincKernel {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ x : ℝ, c ≤ khinchineSincKernel δ x ∧ khinchineSincKernel δ x ≤ C := by
  set R : ℝ := 2 / δ
  have hR : 0 < R := div_pos two_pos hδ
  have hδR : 2 ≤ δ * R := by dsimp only [R]; rw [mul_div_cancel₀ _ hδ.ne']
  obtain ⟨x₀, -, hx₀_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) (continuous_khinchineSincKernel hδ).continuousOn
  set c : ℝ := min (khinchineSincKernel δ x₀) (1 / 2)
  set C : ℝ := max (δ ^ 2 / 3) 4
  have hbounds : ∀ x : ℝ, c ≤ khinchineSincKernel δ x ∧ khinchineSincKernel δ x ≤ C := fun x ↦ by
    refine ⟨?_, ?_⟩
    · rcases le_or_gt (|x|) R with hxR | hxR
      · exact (min_le_left _ _).trans (hx₀_min (abs_le.mp hxR))
      · exact (min_le_right _ _).trans (half_le_khinchineSincKernel_of_le_abs hδ hR hδR hxR.le)
    · rcases le_or_gt (|x|) 1 with hx1 | hx1
      · have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1]
        calc
          khinchineSincKernel δ x ≤ δ ^ 2 * (1 + x ^ 2) / 6 := khinchineSincKernel_le_sq_mul hδ x
          _ ≤ δ ^ 2 * (1 + 1) / 6 := by gcongr
          _ = δ ^ 2 / 3 := by ring
          _ ≤ C := le_max_left _ _
      · have hx_ne : x ≠ 0 := abs_pos.mp (zero_lt_one.trans hx1)
        rw [khinchineSincKernel_of_ne_zero hx_ne]
        have hx2_gt : 1 < x ^ 2 := by
          have h1 := pow_lt_pow_left₀ hx1 zero_le_one two_ne_zero; rw [sq_abs] at h1; linarith
        have hfrac : (1 + x ^ 2) / x ^ 2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        exact (mul_le_mul (one_sub_sin_div_le_two (mul_ne_zero hδ.ne' hx_ne))
          hfrac (by positivity) (by norm_num)).trans ((by norm_num : (2 * 2 : ℝ) = 4).trans_le
          (le_max_right _ _))
  exact ⟨c, C, lt_min (khinchineSincKernel_pos hδ x₀) (by norm_num),
    (hbounds 0).1.trans (hbounds 0).2, hbounds⟩

/-- Uniform bound `khinchineSincKernel δ x ≤ 3` whenever `0 < δ ≤ 1` and `x : ℝ`. -/
theorem khinchineSincKernel_le_of_le_one {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (x : ℝ) :
    khinchineSincKernel δ x ≤ 3 := by
  rcases le_or_gt (|x|) 2 with hx2 | hx2
  · have hx_sq : x ^ 2 ≤ 4 := by nlinarith [abs_le.mp hx2]
    have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
    calc
      khinchineSincKernel δ x ≤ δ ^ 2 * (1 + x ^ 2) / 6 := khinchineSincKernel_le_sq_mul hδ₀ x
      _ ≤ 1 * (1 + 4) / 6 := by gcongr
      _ ≤ 3 := by norm_num
  · have hx_ne : x ≠ 0 := abs_pos.mp ((by norm_num : (0 : ℝ) < 2).trans hx2)
    rw [khinchineSincKernel_of_ne_zero hx_ne]
    have hx_sq : 4 < x ^ 2 := by
      have h1 := pow_lt_pow_left₀ hx2 (by norm_num) two_ne_zero; rw [sq_abs] at h1; linarith
    have hfrac : (1 + x ^ 2) / x ^ 2 ≤ 5 / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (mul_le_mul (one_sub_sin_div_le_two (mul_ne_zero hδ₀.ne' hx_ne))
      hfrac (by positivity) (by norm_num)).trans (by norm_num)

end Papers.arxiv_2204_13667
