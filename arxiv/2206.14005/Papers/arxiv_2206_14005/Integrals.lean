module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, Pinaki Roy, "Zero energy
   states of Dirac equation in $(2+1)$-dimensional curved spacetime", arXiv:2206.14005 (v1),
   https://arxiv.org/abs/2206.14005, DOI: https://doi.org/10.1142/S0217732322502340. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14005.Defs
import PaperLib.Analysis.SpecialFunctions.Gudermannian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Normalization Integrals for Curved-Spacetime Conformal Factor Families

This module proves positivity, differentiability, asymptotic divergence, integrability, and exact
closed-form improper integrals for the reciprocal polynomial and hyperbolic-cosine conformal
factor families `polyConformalFactor` and `coshConformalFactor` defined in
`Papers.arxiv_2206_14005.Defs`.

## Main declarations

* `Papers.arxiv_2206_14005.polyConformalFactor_pos`,
  `Papers.arxiv_2206_14005.differentiable_polyConformalFactor`,
  `Papers.arxiv_2206_14005.tendsto_polyConformalFactor_atTop`,
  `Papers.arxiv_2206_14005.tendsto_polyConformalFactor_atBot`: positivity, differentiability,
  and divergence at `±∞` for `Ω(x) = ω x^(2n) + c`.
* `Papers.arxiv_2206_14005.integrable_inv_polyConformalFactor`,
  `Papers.arxiv_2206_14005.integral_inv_polyConformalFactor_pos`: integrability and strict
  positivity of `∫ Ω(x)⁻¹ dx` for `ω, c > 0` and `n ≥ 1`.
* `Papers.arxiv_2206_14005.integral_inv_polyConformalFactor_one`,
  `Papers.arxiv_2206_14005.integral_inv_polyConformalFactor_two`,
  `Papers.arxiv_2206_14005.integral_inv_polyConformalFactor_three`: exact improper integrals
  for `Ω(x) = x^(2n) + 1` at `n = 1, 2, 3`, yielding `π`, `π / √2`, and `2π / 3`.
* `Papers.arxiv_2206_14005.integral_inv_polyConformalFactor_general_one`,
  `Papers.arxiv_2206_14005.integral_inv_polyConformalFactor_general_two`,
  `Papers.arxiv_2206_14005.integral_inv_polyConformalFactor_general_three`: general-parameter
  improper integrals for `Ω(x) = ω x^(2n) + c` with `ω, c > 0` at `n = 1, 2, 3`.
* `Papers.arxiv_2206_14005.coshConformalFactor_pos`,
  `Papers.arxiv_2206_14005.differentiable_coshConformalFactor`,
  `Papers.arxiv_2206_14005.tendsto_coshConformalFactor_atTop`,
  `Papers.arxiv_2206_14005.tendsto_coshConformalFactor_atBot`: positivity, differentiability,
  and divergence at `±∞` for `Ω(x) = cosh(α x)^n`.
* `Papers.arxiv_2206_14005.integrable_inv_coshConformalFactor`,
  `Papers.arxiv_2206_14005.integral_inv_coshConformalFactor_pos`: integrability and strict
  positivity of `∫ Ω(x)⁻¹ dx` for `α ≠ 0` and `n ≥ 1`.
* `Papers.arxiv_2206_14005.integral_inv_coshConformalFactor_one`,
  `Papers.arxiv_2206_14005.integral_inv_coshConformalFactor_two`,
  `Papers.arxiv_2206_14005.integral_inv_coshConformalFactor_three`: exact improper integrals
  for `Ω(x) = cosh(x)^n` at `n = 1, 2, 3`, yielding `π`, `2`, and `π / 2`.
* `Papers.arxiv_2206_14005.integral_inv_coshConformalFactor_general_one`,
  `Papers.arxiv_2206_14005.integral_inv_coshConformalFactor_general_two`,
  `Papers.arxiv_2206_14005.integral_inv_coshConformalFactor_general_three`: general-parameter
  improper integrals for `Ω(x) = cosh(α x)^n` with `α ≠ 0` at `n = 1, 2, 3`.

## Source correspondence

* `HR_DCST_6.28__arXiv.tex` (`arXiv:2206.14005v1`):
  - Section 3, Case 1 and Case 2, Eqs. (26)–(27): conformal factor admissibility (`Ω > 0`,
    `|Ω(x)| → ∞` as `|x| → ∞`), integrability of `Ω(x)⁻¹`, and exact normalization integrals
    underlying `N_1, N_2, N_3` for `Ω(x) = ω x^(2n) + c` and `Ω(x) = cosh(α x)^n` (`n = 1, 2, 3`).
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace Papers.arxiv_2206_14005

/-! ### 1. Auxiliary Analytic Lemmas -/

private theorem quad_pos_of_sq_lt_four {a : ℝ} (ha : a ^ 2 < 4) (x : ℝ) :
    0 < x ^ 2 + a * x + 1 := by
  nlinarith [sq_nonneg (2 * x + a)]

private theorem tendsto_log_quad_ratio_zero (a : ℝ) {l : Filter ℝ}
    (hinv : Tendsto (fun x : ℝ ↦ x⁻¹) l (nhds 0)) (hne : ∀ᶠ x in l, x ≠ 0) :
    Tendsto (fun x : ℝ ↦ Real.log ((x ^ 2 + a * x + 1) / (x ^ 2 - a * x + 1))) l (nhds 0) := by
  have hnum : Tendsto (fun x : ℝ ↦ 1 + a * x⁻¹ + x⁻¹ ^ 2) l (nhds 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul a)).add (hinv.pow 2)
    simpa using this
  have hden : Tendsto (fun x : ℝ ↦ 1 - a * x⁻¹ + x⁻¹ ^ 2) l (nhds 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul a)).add (hinv.pow 2)
    simpa using this
  have hq := hnum.div hden one_ne_zero
  have hr : Tendsto (fun x : ℝ ↦ (x ^ 2 + a * x + 1) / (x ^ 2 - a * x + 1)) l (nhds 1) := by
    rw [← div_one (1 : ℝ)]
    refine hq.congr' (hne.mono fun x hx ↦ ?_)
    simp only [Pi.div_apply]
    field_simp
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  simpa [Function.comp_def, Real.log_one] using hlog

private theorem integral_pos_of_continuous_pos {f : ℝ → ℝ}
    (hf_int : Integrable f) (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫ x : ℝ, f x :=
  MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int
    (fun x ↦ (hf_pos x).le) (hf_pos 0).ne'

/-! ### 2. Polynomial Conformal Factor Family -/

/-- For `ω > 0` and `c > 0`, the polynomial conformal factor `ω x^(2n) + c` is strictly positive
everywhere on `ℝ`. -/
theorem polyConformalFactor_pos {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) (n : ℕ) (x : ℝ) :
    0 < polyConformalFactor ω c n x := by
  rw [polyConformalFactor_apply]
  have hx : 0 ≤ x ^ (2 * n) := (even_two_mul n).pow_nonneg x
  exact add_pos_of_nonneg_of_pos (mul_nonneg hω.le hx) hc

/-- The polynomial conformal factor `ω x^(2n) + c` is differentiable everywhere on `ℝ`. -/
theorem differentiable_polyConformalFactor (ω c : ℝ) (n : ℕ) :
    Differentiable ℝ (polyConformalFactor ω c n) := by
  rw [show polyConformalFactor ω c n = fun x : ℝ ↦ ω * x ^ (2 * n) + c from
    funext (polyConformalFactor_apply ω c n)]
  fun_prop

/-- For `ω > 0` and `n ≥ 1`, `polyConformalFactor ω c n x → +∞` as `x → +∞`. -/
theorem tendsto_polyConformalFactor_atTop {ω c : ℝ} (hω : 0 < ω) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (polyConformalFactor ω c n) Filter.atTop Filter.atTop := by
  rw [show polyConformalFactor ω c n = fun x : ℝ ↦ ω * x ^ (2 * n) + c from
    funext (polyConformalFactor_apply ω c n)]
  exact ((tendsto_pow_atTop (by omega : 2 * n ≠ 0)).const_mul_atTop hω).atTop_add
    tendsto_const_nhds

/-- For `ω > 0` and `n ≥ 1`, `polyConformalFactor ω c n x → +∞` as `x → -∞`. -/
theorem tendsto_polyConformalFactor_atBot {ω c : ℝ} (hω : 0 < ω) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (polyConformalFactor ω c n) Filter.atBot Filter.atTop := by
  have heq : polyConformalFactor ω c n = fun x : ℝ ↦ polyConformalFactor ω c n (-x) := by
    ext x
    simp [polyConformalFactor_apply, (even_two_mul n).neg_pow]
  rw [heq]
  exact (tendsto_polyConformalFactor_atTop hω hn).comp Filter.tendsto_neg_atBot_atTop

/-- For `ω > 0`, `c > 0`, and `n ≥ 1`, the reciprocal conformal factor `(ω x^(2n) + c)⁻¹` is
integrable on `ℝ`. -/
theorem integrable_inv_polyConformalFactor {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ (polyConformalFactor ω c n x)⁻¹) := by
  let m : ℝ := min (c / 2) ω
  have hm : 0 < m := lt_min (half_pos hc) hω
  have hm_c : 2 * m ≤ c := by linarith [min_le_left (c / 2) ω]
  have hm_ω : m ≤ ω := min_le_right (c / 2) ω
  refine (integrable_inv_one_add_sq.const_mul m⁻¹).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact ((differentiable_polyConformalFactor ω c n).continuous.inv₀ fun x ↦
      (polyConformalFactor_pos hω hc n x).ne').aestronglyMeasurable
  · have hpos : 0 < polyConformalFactor ω c n x := polyConformalFactor_pos hω hc n x
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hpow : 1 + x ^ 2 ≤ 2 + x ^ (2 * n) := by
      rcases le_or_gt (x ^ 2) 1 with hx | hx
      · linarith [(even_two_mul n).pow_nonneg x]
      · have hle : x ^ 2 ≤ x ^ (2 * n) := by
          rw [pow_mul]
          exact le_self_pow₀ hx.le (by omega)
        linarith
    have hlow : m * (1 + x ^ 2) ≤ polyConformalFactor ω c n x := by
      rw [polyConformalFactor_apply]
      calc m * (1 + x ^ 2) ≤ m * (2 + x ^ (2 * n)) := mul_le_mul_of_nonneg_left hpow hm.le
        _ = 2 * m + m * x ^ (2 * n) := by ring
        _ ≤ c + ω * x ^ (2 * n) := by
          gcongr
          exact (even_two_mul n).pow_nonneg x
        _ = ω * x ^ (2 * n) + c := by ring
    calc (polyConformalFactor ω c n x)⁻¹ ≤ (m * (1 + x ^ 2))⁻¹ :=
        inv_anti₀ (mul_pos hm (by positivity)) hlow
      _ = m⁻¹ * (1 + x ^ 2)⁻¹ := by rw [mul_inv]

/-- For `ω > 0`, `c > 0`, and `n ≥ 1`, the normalization integral `∫ (ω x^(2n) + c)⁻¹ dx` is
strictly positive. -/
theorem integral_inv_polyConformalFactor_pos {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) :
    0 < ∫ x : ℝ, (polyConformalFactor ω c n x)⁻¹ :=
  integral_pos_of_continuous_pos
    (integrable_inv_polyConformalFactor hω hc hn)
    ((differentiable_polyConformalFactor ω c n).continuous.inv₀ fun x ↦
      (polyConformalFactor_pos hω hc n x).ne')
    (fun x ↦ inv_pos.mpr (polyConformalFactor_pos hω hc n x))

/-- Exact normalization integral for `Ω(x) = x^2 + 1`: `∫ (x^2 + 1)⁻¹ dx = π`. -/
theorem integral_inv_polyConformalFactor_one :
    ∫ x : ℝ, (polyConformalFactor 1 1 1 x)⁻¹ = Real.pi := by
  have heq : (fun x : ℝ ↦ (polyConformalFactor 1 1 1 x)⁻¹) = fun x : ℝ ↦ (1 + x ^ 2)⁻¹ := by
    ext x
    simp [polyConformalFactor_apply, add_comm]
  rw [heq, integral_univ_inv_one_add_sq]

/-- Exact normalization integral for `Ω(x) = x^4 + 1`: `∫ (x^4 + 1)⁻¹ dx = π / √2`. -/
theorem integral_inv_polyConformalFactor_two :
    ∫ x : ℝ, (polyConformalFactor 1 1 2 x)⁻¹ = Real.pi / Real.sqrt 2 := by
  let s : ℝ := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hA_pos : ∀ x : ℝ, 0 < x ^ 2 + s * x + 1 :=
    quad_pos_of_sq_lt_four (by rw [hs2]; norm_num)
  have hB_pos : ∀ x : ℝ, 0 < x ^ 2 - s * x + 1 := by
    intro x
    simpa [sub_eq_add_neg, neg_mul] using
      quad_pos_of_sq_lt_four (a := -s) (by rw [neg_sq, hs2]; norm_num) x
  let F : ℝ → ℝ := fun x ↦
    (4 * s)⁻¹ * Real.log ((x ^ 2 + s * x + 1) / (x ^ 2 - s * x + 1)) +
      (2 * s)⁻¹ * (Real.arctan (s * x + 1) + Real.arctan (s * x - 1))
  have hderiv : ∀ x : ℝ, HasDerivAt F ((polyConformalFactor 1 1 2 x)⁻¹) x := by
    intro x
    have hlog_eq :
        (fun y : ℝ ↦ Real.log ((y ^ 2 + s * y + 1) / (y ^ 2 - s * y + 1))) =
          fun y : ℝ ↦ Real.log (y ^ 2 + s * y + 1) - Real.log (y ^ 2 - s * y + 1) := by
      ext y
      exact Real.log_div (hA_pos y).ne' (hB_pos y).ne'
    have hA_d : HasDerivAt (fun y : ℝ ↦ y ^ 2 + s * y + 1) (2 * x + s) x := by
      simpa using (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul s)).add_const 1)
    have hB_d : HasDerivAt (fun y : ℝ ↦ y ^ 2 - s * y + 1) (2 * x - s) x := by
      simpa using (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul s)).add_const 1)
    have hlog_d :
        HasDerivAt (fun y : ℝ ↦ Real.log ((y ^ 2 + s * y + 1) / (y ^ 2 - s * y + 1)))
          ((2 * x + s) / (x ^ 2 + s * x + 1) - (2 * x - s) / (x ^ 2 - s * x + 1)) x := by
      rw [hlog_eq]
      exact (hA_d.log (hA_pos x).ne').sub (hB_d.log (hB_pos x).ne')
    have harctan1 : HasDerivAt (fun y : ℝ ↦ Real.arctan (s * y + 1))
        ((1 + (s * x + 1) ^ 2)⁻¹ * s) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ s * y + 1) s x := by
        simpa using ((hasDerivAt_id x).const_mul s).add_const 1
      simpa [Function.comp_def, one_div] using
        (Real.hasDerivAt_arctan (s * x + 1)).comp x hlin
    have harctan2 : HasDerivAt (fun y : ℝ ↦ Real.arctan (s * y - 1))
        ((1 + (s * x - 1) ^ 2)⁻¹ * s) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ s * y - 1) s x := by
        simpa using ((hasDerivAt_id x).const_mul s).sub_const 1
      simpa [Function.comp_def, one_div] using
        (Real.hasDerivAt_arctan (s * x - 1)).comp x hlin
    have hF_d := (hlog_d.const_mul (4 * s)⁻¹).add ((harctan1.add harctan2).const_mul (2 * s)⁻¹)
    convert hF_d using 1
    have h1p : 1 + (s * x + 1) ^ 2 = 2 * (x ^ 2 + s * x + 1) := by linear_combination x ^ 2 * hs2
    have h1m : 1 + (s * x - 1) ^ 2 = 2 * (x ^ 2 - s * x + 1) := by linear_combination x ^ 2 * hs2
    have hprod : (x ^ 2 + s * x + 1) * (x ^ 2 - s * x + 1) = x ^ 4 + 1 := by
      linear_combination -x ^ 2 * hs2
    have hpoly : polyConformalFactor 1 1 2 x =
        (x ^ 2 + s * x + 1) * (x ^ 2 - s * x + 1) := by
      rw [polyConformalFactor_apply, hprod]
      ring
    rw [hpoly, h1p, h1m]
    set A : ℝ := x ^ 2 + s * x + 1
    set B : ℝ := x ^ 2 - s * x + 1
    have hdenA : A ≠ 0 := (hA_pos x).ne'
    have hdenB : B ≠ 0 := (hB_pos x).ne'
    field_simp
    ring
  have hlog_top :
      Tendsto (fun x : ℝ ↦ Real.log ((x ^ 2 + s * x + 1) / (x ^ 2 - s * x + 1))) atTop (nhds 0) :=
    tendsto_log_quad_ratio_zero s tendsto_inv_atTop_zero (eventually_ne_atTop 0)
  have hlog_bot :
      Tendsto (fun x : ℝ ↦ Real.log ((x ^ 2 + s * x + 1) / (x ^ 2 - s * x + 1))) atBot (nhds 0) :=
    tendsto_log_quad_ratio_zero s tendsto_inv_atBot_zero (eventually_ne_atBot 0)
  have hlin_top1 : Tendsto (fun x : ℝ ↦ s * x + 1) atTop atTop :=
    (tendsto_id.const_mul_atTop hs_pos).atTop_add tendsto_const_nhds
  have hlin_top2 : Tendsto (fun x : ℝ ↦ s * x - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_id.const_mul_atTop hs_pos).atTop_add tendsto_const_nhds
  have hlin_bot1 : Tendsto (fun x : ℝ ↦ s * x + 1) atBot atBot :=
    (tendsto_id.const_mul_atBot hs_pos).atBot_add tendsto_const_nhds
  have hlin_bot2 : Tendsto (fun x : ℝ ↦ s * x - 1) atBot atBot := by
    simpa [sub_eq_add_neg] using
      (tendsto_id.const_mul_atBot hs_pos).atBot_add tendsto_const_nhds
  have harctan_top := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have harctan_bot := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have hF_top : Tendsto F atTop (nhds (Real.pi / (2 * s))) := by
    have ht := (hlog_top.const_mul (4 * s)⁻¹).add
      (((harctan_top.comp hlin_top1).add
        (harctan_top.comp hlin_top2)).const_mul (2 * s)⁻¹)
    rw [show (4 * s)⁻¹ * 0 + (2 * s)⁻¹ * (Real.pi / 2 + Real.pi / 2) =
      Real.pi / (2 * s) by ring] at ht
    exact ht
  have hF_bot : Tendsto F atBot (nhds (-(Real.pi / (2 * s)))) := by
    have ht := (hlog_bot.const_mul (4 * s)⁻¹).add
      (((harctan_bot.comp hlin_bot1).add
        (harctan_bot.comp hlin_bot2)).const_mul (2 * s)⁻¹)
    rw [show (4 * s)⁻¹ * 0 + (2 * s)⁻¹ * (-(Real.pi / 2) + -(Real.pi / 2)) =
      -(Real.pi / (2 * s)) by ring] at ht
    exact ht
  rw [integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_inv_polyConformalFactor one_pos one_pos (by omega)) hF_bot hF_top]
  ring

/-- Exact normalization integral for `Ω(x) = x^6 + 1`: `∫ (x^6 + 1)⁻¹ dx = 2π / 3`. -/
theorem integral_inv_polyConformalFactor_three :
    ∫ x : ℝ, (polyConformalFactor 1 1 3 x)⁻¹ = 2 * Real.pi / 3 := by
  let t : ℝ := Real.sqrt 3
  have ht2 : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hC_pos : ∀ x : ℝ, 0 < x ^ 2 + t * x + 1 :=
    quad_pos_of_sq_lt_four (by rw [ht2]; norm_num)
  have hD_pos : ∀ x : ℝ, 0 < x ^ 2 - t * x + 1 := by
    intro x
    simpa [sub_eq_add_neg, neg_mul] using
      quad_pos_of_sq_lt_four (a := -t) (by rw [neg_sq, ht2]; norm_num) x
  let G : ℝ → ℝ := fun x ↦
    (3 : ℝ)⁻¹ * Real.arctan x +
      (4 * t)⁻¹ * Real.log ((x ^ 2 + t * x + 1) / (x ^ 2 - t * x + 1)) +
      (6 : ℝ)⁻¹ * (Real.arctan (2 * x + t) + Real.arctan (2 * x - t))
  have hderiv : ∀ x : ℝ, HasDerivAt G ((polyConformalFactor 1 1 3 x)⁻¹) x := by
    intro x
    have harctan0 : HasDerivAt (fun y : ℝ ↦ (3 : ℝ)⁻¹ * Real.arctan y)
        ((3 : ℝ)⁻¹ * (1 + x ^ 2)⁻¹) x := by
      simpa [one_div] using (Real.hasDerivAt_arctan x).const_mul (3 : ℝ)⁻¹
    have hlog_eq :
        (fun y : ℝ ↦ Real.log ((y ^ 2 + t * y + 1) / (y ^ 2 - t * y + 1))) =
          fun y : ℝ ↦ Real.log (y ^ 2 + t * y + 1) - Real.log (y ^ 2 - t * y + 1) := by
      ext y
      exact Real.log_div (hC_pos y).ne' (hD_pos y).ne'
    have hC_d : HasDerivAt (fun y : ℝ ↦ y ^ 2 + t * y + 1) (2 * x + t) x := by
      simpa using (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul t)).add_const 1)
    have hD_d : HasDerivAt (fun y : ℝ ↦ y ^ 2 - t * y + 1) (2 * x - t) x := by
      simpa using (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul t)).add_const 1)
    have hlog_d :
        HasDerivAt (fun y : ℝ ↦ Real.log ((y ^ 2 + t * y + 1) / (y ^ 2 - t * y + 1)))
          ((2 * x + t) / (x ^ 2 + t * x + 1) - (2 * x - t) / (x ^ 2 - t * x + 1)) x := by
      rw [hlog_eq]
      exact (hC_d.log (hC_pos x).ne').sub (hD_d.log (hD_pos x).ne')
    have harctan1 : HasDerivAt (fun y : ℝ ↦ Real.arctan (2 * y + t))
        ((1 + (2 * x + t) ^ 2)⁻¹ * 2) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y + t) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).add_const t
      simpa [Function.comp_def, one_div] using
        (Real.hasDerivAt_arctan (2 * x + t)).comp x hlin
    have harctan2 : HasDerivAt (fun y : ℝ ↦ Real.arctan (2 * y - t))
        ((1 + (2 * x - t) ^ 2)⁻¹ * 2) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - t) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).sub_const t
      simpa [Function.comp_def, one_div] using
        (Real.hasDerivAt_arctan (2 * x - t)).comp x hlin
    have hG_d :=
      (harctan0.add (hlog_d.const_mul (4 * t)⁻¹)).add
        ((harctan1.add harctan2).const_mul (6 : ℝ)⁻¹)
    convert hG_d using 1
    have h1p : 1 + (2 * x + t) ^ 2 = 4 * (x ^ 2 + t * x + 1) := by linear_combination ht2
    have h1m : 1 + (2 * x - t) ^ 2 = 4 * (x ^ 2 - t * x + 1) := by linear_combination ht2
    have hprod : (x ^ 2 + t * x + 1) * (x ^ 2 - t * x + 1) = x ^ 4 - x ^ 2 + 1 := by
      linear_combination -x ^ 2 * ht2
    have hCD : x ^ 4 - x ^ 2 + 1 ≠ 0 := by
      rw [← hprod]
      exact mul_ne_zero (hC_pos x).ne' (hD_pos x).ne'
    have hmid :
        (4 * t)⁻¹ * ((2 * x + t) / (x ^ 2 + t * x + 1) - (2 * x - t) / (x ^ 2 - t * x + 1)) +
          (6 : ℝ)⁻¹ * ((1 + (2 * x + t) ^ 2)⁻¹ * 2 + (1 + (2 * x - t) ^ 2)⁻¹ * 2) =
          (2 - x ^ 2) / (3 * (x ^ 4 - x ^ 2 + 1)) := by
      rw [h1p, h1m, ← hprod]
      set C : ℝ := x ^ 2 + t * x + 1
      set D : ℝ := x ^ 2 - t * x + 1
      have hdenC : C ≠ 0 := (hC_pos x).ne'
      have hdenD : D ≠ 0 := (hD_pos x).ne'
      field_simp
      ring
    rw [add_assoc, hmid, polyConformalFactor_apply, one_mul, show (2 * 3 : ℕ) = 6 by norm_num]
    set P : ℝ := 1 + x ^ 2
    set Q : ℝ := x ^ 4 - x ^ 2 + 1
    set R : ℝ := x ^ 6 + 1
    have hdenP : P ≠ 0 := (by positivity : 0 < 1 + x ^ 2).ne'
    have hdenQ : Q ≠ 0 := hCD
    have hdenR : R ≠ 0 := (by positivity : 0 < x ^ 6 + 1).ne'
    field_simp
    ring
  have hlog_top :
      Tendsto (fun x : ℝ ↦ Real.log ((x ^ 2 + t * x + 1) / (x ^ 2 - t * x + 1))) atTop (nhds 0) :=
    tendsto_log_quad_ratio_zero t tendsto_inv_atTop_zero (eventually_ne_atTop 0)
  have hlog_bot :
      Tendsto (fun x : ℝ ↦ Real.log ((x ^ 2 + t * x + 1) / (x ^ 2 - t * x + 1))) atBot (nhds 0) :=
    tendsto_log_quad_ratio_zero t tendsto_inv_atBot_zero (eventually_ne_atBot 0)
  have hlin_top1 : Tendsto (fun x : ℝ ↦ 2 * x + t) atTop atTop :=
    (tendsto_id.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  have hlin_top2 : Tendsto (fun x : ℝ ↦ 2 * x - t) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_id.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  have hlin_bot1 : Tendsto (fun x : ℝ ↦ 2 * x + t) atBot atBot :=
    (tendsto_id.const_mul_atBot two_pos).atBot_add tendsto_const_nhds
  have hlin_bot2 : Tendsto (fun x : ℝ ↦ 2 * x - t) atBot atBot := by
    simpa [sub_eq_add_neg] using
      (tendsto_id.const_mul_atBot two_pos).atBot_add tendsto_const_nhds
  have harctan_top := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have harctan_bot := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have hG_top : Tendsto G atTop (nhds (Real.pi / 3)) := by
    have ht := ((harctan_top.const_mul (3 : ℝ)⁻¹).add (hlog_top.const_mul (4 * t)⁻¹)).add
      (((harctan_top.comp hlin_top1).add
        (harctan_top.comp hlin_top2)).const_mul (6 : ℝ)⁻¹)
    rw [show (3 : ℝ)⁻¹ * (Real.pi / 2) + (4 * t)⁻¹ * 0 +
      (6 : ℝ)⁻¹ * (Real.pi / 2 + Real.pi / 2) = Real.pi / 3 by ring] at ht
    exact ht
  have hG_bot : Tendsto G atBot (nhds (-(Real.pi / 3))) := by
    have ht := ((harctan_bot.const_mul (3 : ℝ)⁻¹).add (hlog_bot.const_mul (4 * t)⁻¹)).add
      (((harctan_bot.comp hlin_bot1).add
        (harctan_bot.comp hlin_bot2)).const_mul (6 : ℝ)⁻¹)
    rw [show (3 : ℝ)⁻¹ * -(Real.pi / 2) + (4 * t)⁻¹ * 0 +
      (6 : ℝ)⁻¹ * (-(Real.pi / 2) + -(Real.pi / 2)) = -(Real.pi / 3) by ring] at ht
    exact ht
  rw [integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_inv_polyConformalFactor one_pos one_pos (by omega)) hG_bot hG_top]
  ring

private theorem integral_inv_polyConformalFactor_scale {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c)
    {n : ℕ} (hn : n ≠ 0) :
    ∫ x : ℝ, (polyConformalFactor ω c n x)⁻¹ =
      (c * (ω / c) ^ ((1 : ℝ) / (2 * n : ℝ)))⁻¹ *
        ∫ y : ℝ, (polyConformalFactor 1 1 n y)⁻¹ := by
  let r : ℝ := (ω / c) ^ ((1 : ℝ) / (2 * n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hω hc) _
  have hr_pow : r ^ (2 * n) = ω / c := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hω hc).le]
    have hexp : ((1 : ℝ) / (2 * n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
      push_cast
      have hne : (2 * (n : ℝ)) ≠ 0 := by positivity
      exact one_div_mul_cancel hne
    rw [hexp, Real.rpow_one]
  have heq : (fun x : ℝ ↦ (polyConformalFactor ω c n x)⁻¹) =
      fun x : ℝ ↦ c⁻¹ * (polyConformalFactor 1 1 n (r * x))⁻¹ := by
    ext x
    simp only [polyConformalFactor_apply, one_mul]
    rw [mul_pow, hr_pow]
    have hc_ne : c ≠ 0 := hc.ne'
    have hpow_nonneg : 0 ≤ x ^ (2 * n) := (even_two_mul n).pow_nonneg x
    have hden1 : ω * x ^ (2 * n) + c ≠ 0 := by positivity
    have hden2 : ω / c * x ^ (2 * n) + 1 ≠ 0 := by positivity
    field_simp
  rw [heq, integral_const_mul,
    Measure.integral_comp_mul_left (fun y : ℝ ↦ (polyConformalFactor 1 1 n y)⁻¹) r,
    smul_eq_mul, abs_inv, abs_of_pos hr_pos]
  ring

/-- General-parameter normalization integral for `Ω(x) = ω x^2 + c` with `ω, c > 0`:
`∫ (ω x^2 + c)⁻¹ dx = π / √(ω c)`. -/
theorem integral_inv_polyConformalFactor_general_one {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) :
    ∫ x : ℝ, (polyConformalFactor ω c 1 x)⁻¹ = Real.pi / Real.sqrt (ω * c) := by
  rw [integral_inv_polyConformalFactor_scale hω hc (by omega),
    integral_inv_polyConformalFactor_one]
  simp only [Nat.cast_one, mul_one, ← Real.sqrt_eq_rpow]
  have hsq : c * Real.sqrt (ω / c) = Real.sqrt (ω * c) := by
    calc c * Real.sqrt (ω / c)
        = Real.sqrt (c ^ 2) * Real.sqrt (ω / c) := by rw [Real.sqrt_sq hc.le]
      _ = Real.sqrt (c ^ 2 * (ω / c)) := (Real.sqrt_mul (sq_nonneg c) _).symm
      _ = Real.sqrt (ω * c) := by
        congr 1
        field_simp [hc.ne']
  rw [hsq, inv_mul_eq_div]

/-- General-parameter normalization integral for `Ω(x) = ω x^4 + c` with `ω, c > 0`:
`∫ (ω x^4 + c)⁻¹ dx = π / (√2 c (ω / c)^(1/4))`. -/
theorem integral_inv_polyConformalFactor_general_two {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) :
    ∫ x : ℝ, (polyConformalFactor ω c 2 x)⁻¹ =
      Real.pi / (Real.sqrt 2 * c * (ω / c) ^ ((1 : ℝ) / 4)) := by
  rw [integral_inv_polyConformalFactor_scale hω hc (by omega),
    integral_inv_polyConformalFactor_two]
  norm_num
  ring

/-- General-parameter normalization integral for `Ω(x) = ω x^6 + c` with `ω, c > 0`:
`∫ (ω x^6 + c)⁻¹ dx = 2π / (3 c (ω / c)^(1/6))`. -/
theorem integral_inv_polyConformalFactor_general_three {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) :
    ∫ x : ℝ, (polyConformalFactor ω c 3 x)⁻¹ =
      2 * Real.pi / (3 * c * (ω / c) ^ ((1 : ℝ) / 6)) := by
  rw [integral_inv_polyConformalFactor_scale hω hc (by omega),
    integral_inv_polyConformalFactor_three]
  norm_num
  ring

/-! ### 3. Hyperbolic-Cosine Conformal Factor Family -/

/-- The hyperbolic-cosine conformal factor `cosh(α x)^n` is strictly positive everywhere on
`ℝ`. -/
theorem coshConformalFactor_pos (α : ℝ) (n : ℕ) (x : ℝ) :
    0 < coshConformalFactor α n x := by
  rw [coshConformalFactor_apply]
  exact pow_pos (Real.cosh_pos _) n

/-- The hyperbolic-cosine conformal factor `cosh(α x)^n` is differentiable everywhere on `ℝ`. -/
theorem differentiable_coshConformalFactor (α : ℝ) (n : ℕ) :
    Differentiable ℝ (coshConformalFactor α n) := by
  rw [show coshConformalFactor α n = fun x : ℝ ↦ Real.cosh (α * x) ^ n from
    funext (coshConformalFactor_apply α n)]
  exact (Real.differentiable_cosh.comp (differentiable_id.const_mul α)).pow n

/-- For `α ≠ 0` and `n ≥ 1`, `coshConformalFactor α n x → +∞` as `x → +∞`. -/
theorem tendsto_coshConformalFactor_atTop {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (coshConformalFactor α n) Filter.atTop Filter.atTop := by
  have hcosheq : (fun x : ℝ ↦ Real.cosh (α * x)) = fun x : ℝ ↦ Real.cosh (|α| * x) := by
    ext x
    rcases abs_choice α with h | h <;> simp [h, Real.cosh_neg]
  have hcosh_top : Tendsto (fun x : ℝ ↦ Real.cosh (α * x)) atTop atTop := by
    rw [hcosheq]
    exact Real.tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop (abs_pos.mpr hα))
  rw [show coshConformalFactor α n = fun x : ℝ ↦ Real.cosh (α * x) ^ n from
    funext (coshConformalFactor_apply α n)]
  exact (tendsto_pow_atTop (by omega : n ≠ 0)).comp hcosh_top

/-- For `α ≠ 0` and `n ≥ 1`, `coshConformalFactor α n x → +∞` as `x → -∞`. -/
theorem tendsto_coshConformalFactor_atBot {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (coshConformalFactor α n) Filter.atBot Filter.atTop := by
  have heq : coshConformalFactor α n = fun x : ℝ ↦ coshConformalFactor α n (-x) := by
    ext x
    simp [coshConformalFactor_apply, mul_neg, Real.cosh_neg]
  rw [heq]
  exact (tendsto_coshConformalFactor_atTop hα hn).comp Filter.tendsto_neg_atBot_atTop

/-- For `α ≠ 0` and `n ≥ 1`, the reciprocal conformal factor `cosh(α x)^(-n)` is integrable on
`ℝ`. -/
theorem integrable_inv_coshConformalFactor {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ (coshConformalFactor α n x)⁻¹) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (abs_pos.mpr hα)).const_mul 2).mono' ?_
    (Eventually.of_forall fun x ↦ ?_)
  · exact ((differentiable_coshConformalFactor α n).continuous.inv₀ fun x ↦
      (coshConformalFactor_pos α n x).ne').aestronglyMeasurable
  · have hpos : 0 < coshConformalFactor α n x := coshConformalFactor_pos α n x
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hcosh : Real.exp (|α| * |x|) / 2 ≤ Real.cosh (α * x) := by
      rw [← abs_mul, ← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.exp_pos (-|α * x|)]
    have hpow : Real.cosh (α * x) ≤ coshConformalFactor α n x := by
      rw [coshConformalFactor_apply]
      exact le_self_pow₀ (Real.one_le_cosh _) (by omega)
    calc (coshConformalFactor α n x)⁻¹ ≤ (Real.exp (|α| * |x|) / 2)⁻¹ :=
        inv_anti₀ (by positivity) (hcosh.trans hpow)
      _ = 2 * Real.exp (-(|α| * |x|)) := by
        rw [inv_div, div_eq_mul_inv, Real.exp_neg, mul_comm]

/-- For `α ≠ 0` and `n ≥ 1`, the normalization integral `∫ cosh(α x)^(-n) dx` is strictly
positive. -/
theorem integral_inv_coshConformalFactor_pos {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < ∫ x : ℝ, (coshConformalFactor α n x)⁻¹ :=
  integral_pos_of_continuous_pos
    (integrable_inv_coshConformalFactor hα hn)
    ((differentiable_coshConformalFactor α n).continuous.inv₀ fun x ↦
      (coshConformalFactor_pos α n x).ne')
    (fun x ↦ inv_pos.mpr (coshConformalFactor_pos α n x))

/-- Exact normalization integral for `Ω(x) = cosh(x)`: `∫ (cosh x)⁻¹ dx = π`. -/
theorem integral_inv_coshConformalFactor_one :
    ∫ x : ℝ, (coshConformalFactor 1 1 x)⁻¹ = Real.pi := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt Real.gudermannian ((coshConformalFactor 1 1 x)⁻¹) x := by
    intro x
    simpa [coshConformalFactor_apply] using Real.hasDerivAt_gudermannian x
  have htop : Tendsto Real.gudermannian atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds
  have hbot : Tendsto Real.gudermannian atBot (nhds (-(Real.pi / 2))) :=
    Real.tendsto_gudermannian_atBot.mono_right nhdsWithin_le_nhds
  rw [integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_inv_coshConformalFactor one_ne_zero (by omega)) hbot htop]
  ring

/-- Exact normalization integral for `Ω(x) = cosh(x)^2`: `∫ (cosh x ^ 2)⁻¹ dx = 2`. -/
theorem integral_inv_coshConformalFactor_two :
    ∫ x : ℝ, (coshConformalFactor 1 2 x)⁻¹ = 2 := by
  have heq : (fun x : ℝ ↦ (coshConformalFactor 1 2 x)⁻¹) = fun x : ℝ ↦ 1 / Real.cosh x ^ 2 := by
    ext x
    simp [coshConformalFactor_apply, one_div]
  rw [heq, TauCeti.integral_one_div_cosh_sq]

/-- Exact normalization integral for `Ω(x) = cosh(x)^3`: `∫ (cosh x ^ 3)⁻¹ dx = π / 2`. -/
theorem integral_inv_coshConformalFactor_three :
    ∫ x : ℝ, (coshConformalFactor 1 3 x)⁻¹ = Real.pi / 2 := by
  let g : ℝ → ℝ := fun x ↦ Real.sinh x / (2 * Real.cosh x ^ 2)
  let h : ℝ → ℝ := fun x ↦ g x + (2 : ℝ)⁻¹ * Real.gudermannian x
  have hderiv : ∀ x : ℝ, HasDerivAt h ((coshConformalFactor 1 3 x)⁻¹) x := by
    intro x
    have hnum : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
    have hden : HasDerivAt (fun y : ℝ ↦ 2 * Real.cosh y ^ 2)
        (4 * Real.cosh x * Real.sinh x) x := by
      convert ((Real.hasDerivAt_cosh x).pow 2).const_mul 2 using 1
      ring
    have hquot := hnum.div hden (by positivity : 2 * Real.cosh x ^ 2 ≠ 0)
    have hgd : HasDerivAt (fun y : ℝ ↦ (2 : ℝ)⁻¹ * Real.gudermannian y)
        ((2 : ℝ)⁻¹ * (Real.cosh x)⁻¹) x :=
      (Real.hasDerivAt_gudermannian x).const_mul (2 : ℝ)⁻¹
    convert hquot.add hgd using 1
    rw [coshConformalFactor_apply, one_mul]
    have hch : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    field_simp
    rw [hch]
    ring
  have hg_zero : ∀ {l : Filter ℝ}, Tendsto Real.cosh l atTop → Tendsto g l (nhds 0) := by
    intro l hl
    have hbound : ∀ x : ℝ, ‖g x‖ ≤ (2 * Real.cosh x)⁻¹ := by
      intro x
      have hden_pos : 0 < 2 * Real.cosh x ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      have hsinh : |Real.sinh x| ≤ Real.cosh x := by
        rw [Real.abs_sinh, ← Real.cosh_abs]
        exact (Real.sinh_lt_cosh _).le
      calc |Real.sinh x| / (2 * Real.cosh x ^ 2) ≤ Real.cosh x / (2 * Real.cosh x ^ 2) :=
          div_le_div_of_nonneg_right hsinh hden_pos.le
        _ = (2 * Real.cosh x)⁻¹ := by
          field_simp [(Real.cosh_pos x).ne']
    have hlim : Tendsto (fun x : ℝ ↦ (2 * Real.cosh x)⁻¹) l (nhds 0) :=
      tendsto_inv_atTop_zero.comp (hl.const_mul_atTop two_pos)
    exact squeeze_zero_norm hbound hlim
  have hgd_top : Tendsto (fun x : ℝ ↦ (2 : ℝ)⁻¹ * Real.gudermannian x) atTop
      (nhds (Real.pi / 4)) := by
    have ht := (Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds).const_mul (2 : ℝ)⁻¹
    rw [show (2 : ℝ)⁻¹ * (Real.pi / 2) = Real.pi / 4 by ring] at ht
    exact ht
  have hgd_bot : Tendsto (fun x : ℝ ↦ (2 : ℝ)⁻¹ * Real.gudermannian x) atBot
      (nhds (-(Real.pi / 4))) := by
    have ht := (Real.tendsto_gudermannian_atBot.mono_right nhdsWithin_le_nhds).const_mul (2 : ℝ)⁻¹
    rw [show (2 : ℝ)⁻¹ * -(Real.pi / 2) = -(Real.pi / 4) by ring] at ht
    exact ht
  have htop : Tendsto h atTop (nhds (Real.pi / 4)) := by
    simpa using (hg_zero Real.tendsto_cosh_atTop).add hgd_top
  have hbot : Tendsto h atBot (nhds (-(Real.pi / 4))) := by
    simpa using (hg_zero Real.tendsto_cosh_atBot).add hgd_bot
  rw [integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_inv_coshConformalFactor one_ne_zero (by omega)) hbot htop]
  ring

private theorem integral_inv_coshConformalFactor_scale (α : ℝ) (n : ℕ) :
    ∫ x : ℝ, (coshConformalFactor α n x)⁻¹ =
      |α|⁻¹ * ∫ y : ℝ, (coshConformalFactor 1 n y)⁻¹ := by
  have heq : (fun x : ℝ ↦ (coshConformalFactor α n x)⁻¹) =
      fun x : ℝ ↦ (coshConformalFactor 1 n (α * x))⁻¹ := by
    ext x
    simp [coshConformalFactor_apply]
  rw [heq, Measure.integral_comp_mul_left (fun y : ℝ ↦ (coshConformalFactor 1 n y)⁻¹) α,
    smul_eq_mul, abs_inv]

/-- General-parameter normalization integral for `Ω(x) = cosh(α x)` with `α ≠ 0`:
`∫ (cosh(α x))⁻¹ dx = π / |α|`. -/
theorem integral_inv_coshConformalFactor_general_one {α : ℝ} (hα : α ≠ 0) :
    ∫ x : ℝ, (coshConformalFactor α 1 x)⁻¹ = Real.pi / |α| := by
  rw [integral_inv_coshConformalFactor_scale α 1, integral_inv_coshConformalFactor_one]
  have hα_ne : |α| ≠ 0 := abs_ne_zero.mpr hα
  field_simp

/-- General-parameter normalization integral for `Ω(x) = cosh(α x)^2` with `α ≠ 0`:
`∫ (cosh(α x)^2)⁻¹ dx = 2 / |α|`. -/
theorem integral_inv_coshConformalFactor_general_two {α : ℝ} (hα : α ≠ 0) :
    ∫ x : ℝ, (coshConformalFactor α 2 x)⁻¹ = 2 / |α| := by
  rw [integral_inv_coshConformalFactor_scale α 2, integral_inv_coshConformalFactor_two]
  have hα_ne : |α| ≠ 0 := abs_ne_zero.mpr hα
  field_simp

/-- General-parameter normalization integral for `Ω(x) = cosh(α x)^3` with `α ≠ 0`:
`∫ (cosh(α x)^3)⁻¹ dx = π / (2 |α|)`. -/
theorem integral_inv_coshConformalFactor_general_three {α : ℝ} (hα : α ≠ 0) :
    ∫ x : ℝ, (coshConformalFactor α 3 x)⁻¹ = Real.pi / (2 * |α|) := by
  rw [integral_inv_coshConformalFactor_scale α 3, integral_inv_coshConformalFactor_three]
  have hα_ne : |α| ≠ 0 := abs_ne_zero.mpr hα
  field_simp

end Papers.arxiv_2206_14005

end
