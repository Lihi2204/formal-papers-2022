module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sinan Ozkan, İbrahim Adalar, "Inverse
   nodal problems for Sturm-Liouville equation with nonlocal boundary conditions",
   arXiv:2202.03336, https://arxiv.org/abs/2202.03336, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126904. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03336.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Shifted Cauchy Solution from `ξ₀`, Volterra Representation, and Grönwall Bounds

This module defines the shifted Cauchy solution `cauchyFrom q ξ₀ x lam` solving
`-y'' + q(x) y = lam y` with initial conditions `w(ξ₀) = 0`, `w'(ξ₀) = 1` at `ξ₀ ∈ [0, 1]`,
establishes its Volterra integral representation centered at `ξ₀`, and proves uniform Grönwall
bounds on `[0, 1]` for `1 ≤ ‖k‖`.

## Main declarations

* `Papers.arxiv_2202_03336.cauchyFrom`, `Papers.arxiv_2202_03336.cauchyFromDeriv`: shifted
  Cauchy solution from `ξ₀` and its spatial derivative.
* `Papers.arxiv_2202_03336.cauchyFrom_eq_volterra`,
  `Papers.arxiv_2202_03336.cauchyFromDeriv_eq_volterra`: shifted Volterra integral equations.
* `Papers.arxiv_2202_03336.norm_cauchyFrom_le`,
  `Papers.arxiv_2202_03336.norm_cauchyFrom_sub_sin_div_le`,
  `Papers.arxiv_2202_03336.norm_cauchyFromDeriv_sub_cos_le`: uniform bounds for `cauchyFrom`.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 2, Cauchy kernel
  estimates used in Eq. (7) and Lemma 1.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Trigonometric Exponential Bounds and Continuous Potential Bounds -/

section BasicBounds

private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]; exact Real.exp_le_exp.2 (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.2 (le_abs_self z.im)
  linarith [(norm_add_le _ _).trans (add_le_add h1 h2)]

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.2 (le_abs_self z.im)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]; exact Real.exp_le_exp.2 (neg_le_abs z.im)
  linarith [(norm_sub_le _ _).trans (add_le_add h1 h2)]

private lemma norm_cos_mul_real_le (k : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.cos (k * r)‖ ≤ Real.exp (|k.im| * r) :=
  (norm_cos_le_exp_abs_im (k * r)).trans_eq (by simp [abs_mul, abs_of_nonneg hr])

private lemma norm_sin_mul_real_le (k : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.sin (k * r)‖ ≤ Real.exp (|k.im| * r) :=
  (norm_sin_le_exp_abs_im (k * r)).trans_eq (by simp [abs_mul, abs_of_nonneg hr])

private lemma norm_sin_mul_abs_le (k : ℂ) (r : ℝ) :
    ‖Complex.sin (k * r)‖ ≤ Real.exp (|k.im| * |r|) := by
  have heq : ‖Complex.sin (k * r)‖ = ‖Complex.sin (k * |r|)‖ := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_nonpos hr, Complex.ofReal_neg, mul_neg, Complex.sin_neg, norm_neg]
  rw [heq]; exact norm_sin_mul_real_le k (abs_nonneg r)

private lemma norm_cos_mul_abs_le (k : ℂ) (r : ℝ) :
    ‖Complex.cos (k * r)‖ ≤ Real.exp (|k.im| * |r|) := by
  have heq : ‖Complex.cos (k * r)‖ = ‖Complex.cos (k * |r|)‖ := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_nonpos hr, Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  rw [heq]; exact norm_cos_mul_real_le k (abs_nonneg r)

private lemma exists_bound_Icc {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  exact ⟨M, (norm_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩),
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t ht⟩

private lemma hasDerivAt_cos_k_sub (k : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (k * ((x : ℂ) - s)))
      (k * Complex.sin (k * ((x : ℂ) - t))) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ k * ((x : ℂ) - z)) (-k) (t : ℂ) := by
    have hid := (hasDerivAt_id (t : ℂ)).const_sub (x : ℂ)
    simpa [mul_comm] using hid.const_mul k
  exact (hlin.ccos.comp_ofReal).congr_deriv (by ring)

private lemma hasDerivAt_sin_k_sub (k : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (k * ((x : ℂ) - s)))
      (-k * Complex.cos (k * ((x : ℂ) - t))) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ k * ((x : ℂ) - z)) (-k) (t : ℂ) := by
    have hid := (hasDerivAt_id (t : ℂ)).const_sub (x : ℂ)
    simpa [mul_comm] using hid.const_mul k
  exact (hlin.csin.comp_ofReal).congr_deriv (by ring)

end BasicBounds

/-! ### Shifted Cauchy Solution `cauchyFrom` from `ξ₀` -/

section CauchyFrom

/-- Shifted Cauchy solution `w(x, λ) = C(ξ₀, λ) S(x, λ) - S(ξ₀, λ) C(x, λ)` solving
`-y'' + q(x) y = λ y` with initial conditions `w(ξ₀) = 0`, `w'(ξ₀) = 1`. -/
def cauchyFrom (q : ℝ → ℝ) (ξ₀ x : ℝ) (lam : ℂ) : ℂ :=
  ODE.sturmCos q ξ₀ lam * ODE.sturmSin q x lam -
    ODE.sturmSin q ξ₀ lam * ODE.sturmCos q x lam

/-- Definitional unfolding of `cauchyFrom`. -/
theorem cauchyFrom_def (q : ℝ → ℝ) (ξ₀ x : ℝ) (lam : ℂ) :
    cauchyFrom q ξ₀ x lam =
      ODE.sturmCos q ξ₀ lam * ODE.sturmSin q x lam -
        ODE.sturmSin q ξ₀ lam * ODE.sturmCos q x lam := by
  rfl

/-- Spatial derivative `w'(x, λ) = C(ξ₀, λ) S'(x, λ) - S(ξ₀, λ) C'(x, λ)` of `cauchyFrom`. -/
def cauchyFromDeriv (q : ℝ → ℝ) (ξ₀ x : ℝ) (lam : ℂ) : ℂ :=
  ODE.sturmCos q ξ₀ lam * ODE.sturmSinDeriv q x lam -
    ODE.sturmSin q ξ₀ lam * ODE.sturmCosDeriv q x lam

/-- Definitional unfolding of `cauchyFromDeriv`. -/
theorem cauchyFromDeriv_def (q : ℝ → ℝ) (ξ₀ x : ℝ) (lam : ℂ) :
    cauchyFromDeriv q ξ₀ x lam =
      ODE.sturmCos q ξ₀ lam * ODE.sturmSinDeriv q x lam -
        ODE.sturmSin q ξ₀ lam * ODE.sturmCosDeriv q x lam := by
  rfl

/-- At `x = ξ₀`, `cauchyFrom q ξ₀ ξ₀ lam = 0`. -/
@[simp]
theorem cauchyFrom_self (q : ℝ → ℝ) (ξ₀ : ℝ) (lam : ℂ) :
    cauchyFrom q ξ₀ ξ₀ lam = 0 := by
  rw [cauchyFrom_def]; ring

/-- At `x = ξ₀`, `cauchyFromDeriv q ξ₀ ξ₀ lam = 1` by Wronskian identity. -/
theorem cauchyFromDeriv_self {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (ξ₀ : ℝ) (lam : ℂ) :
    cauchyFromDeriv q ξ₀ ξ₀ lam = 1 := by
  rw [cauchyFromDeriv_def, mul_comm (ODE.sturmSin q ξ₀ lam)]
  exact ODE.sturm_wronskian_eq_one hq ξ₀ lam

private lemma hasDerivAt_cauchyFrom {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (ξ₀ x : ℝ) (lam : ℂ) :
    HasDerivAt (fun t ↦ cauchyFrom q ξ₀ t lam) (cauchyFromDeriv q ξ₀ x lam) x := by
  have h1 := (ODE.hasDerivAt_sturmSin hq x lam).const_mul (ODE.sturmCos q ξ₀ lam)
  have h2 := (ODE.hasDerivAt_sturmCos hq x lam).const_mul (ODE.sturmSin q ξ₀ lam)
  exact h1.sub h2

private lemma hasDerivAt_cauchyFromDeriv_of_mem {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (ξ₀ : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (lam : ℂ) :
    HasDerivAt (fun t ↦ cauchyFromDeriv q ξ₀ t lam)
      (((q x : ℂ) - lam) * cauchyFrom q ξ₀ x lam) x := by
  have h1 := (ODE.hasDerivAt_sturmSinDeriv_of_mem hq hx lam).const_mul (ODE.sturmCos q ξ₀ lam)
  have h2 := (ODE.hasDerivAt_sturmCosDeriv_of_mem hq hx lam).const_mul (ODE.sturmSin q ξ₀ lam)
  refine (h1.sub h2).congr_deriv ?_
  rw [cauchyFrom_def]; ring

private lemma continuous_cauchyFrom {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (ξ₀ : ℝ) (lam : ℂ) : Continuous (fun t ↦ cauchyFrom q ξ₀ t lam) :=
  (continuous_const.mul (ODE.continuous_sturmSin hq lam)).sub
    (continuous_const.mul (ODE.continuous_sturmCos hq lam))

/-- Shifted Volterra integral equation for `cauchyFrom q ξ₀ x (k ^ 2)` centered at `ξ₀`. -/
theorem cauchyFrom_eq_volterra {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {k : ℂ} (hk : k ≠ 0) {ξ₀ x : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    cauchyFrom q ξ₀ x (k ^ 2) = Complex.sin (k * (x - ξ₀)) / k +
      ∫ t in ξ₀..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * cauchyFrom q ξ₀ t (k ^ 2) := by
  have hsub : uIcc ξ₀ x ⊆ Icc 0 1 := uIcc_subset_Icc hξ₀ hx
  let w : ℝ → ℂ := fun t ↦ cauchyFrom q ξ₀ t (k ^ 2)
  let w' : ℝ → ℂ := fun t ↦ cauchyFromDeriv q ξ₀ t (k ^ 2)
  have hderiv : ∀ t ∈ uIcc ξ₀ x,
      HasDerivAt (fun s : ℝ ↦ Complex.cos (k * ((x : ℂ) - s)) * w s +
          Complex.sin (k * ((x : ℂ) - s)) / k * w' s)
        (Complex.sin (k * (x - t)) / k * (q t : ℂ) * w t) t := fun t ht ↦ by
    have ht1 : t ∈ Icc 0 1 := hsub ht
    have h1 := (hasDerivAt_cos_k_sub k x t).mul (hasDerivAt_cauchyFrom hq ξ₀ t (k ^ 2))
    have h2 := ((hasDerivAt_sin_k_sub k x t).div_const k).mul
      (hasDerivAt_cauchyFromDeriv_of_mem hq ξ₀ ht1 (k ^ 2))
    refine (h1.add h2).congr_deriv ?_
    field_simp [hk]; ring
  have hsin_cont : Continuous fun t : ℝ ↦ Complex.sin (k * ((x : ℂ) - t)) / k :=
    (Complex.continuous_sin.comp (continuous_const.mul
      ((continuous_const : Continuous fun _ : ℝ ↦ (x : ℂ)).sub
        Complex.continuous_ofReal))).div_const k
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.sin (k * (x - t)) / k * (q t : ℂ) * w t) (uIcc ξ₀ x) :=
    (hsin_cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (hq.mono hsub))).mul
      (continuous_cauchyFrom hq ξ₀ (k ^ 2)).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable
  have hw0 : w ξ₀ = 0 := cauchyFrom_self q ξ₀ (k ^ 2)
  have hw'0 : w' ξ₀ = 1 := cauchyFromDeriv_self hq ξ₀ (k ^ 2)
  simp only [sub_self, mul_zero, Complex.cos_zero, Complex.sin_zero, zero_div, one_mul,
    zero_mul, add_zero] at hftc
  rw [hw0, hw'0, mul_zero, mul_one, zero_add] at hftc
  linear_combination -hftc

/-- Shifted Volterra integral equation for `cauchyFromDeriv q ξ₀ x (k ^ 2)` centered at `ξ₀`. -/
theorem cauchyFromDeriv_eq_volterra {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (k : ℂ) {ξ₀ x : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    cauchyFromDeriv q ξ₀ x (k ^ 2) = Complex.cos (k * (x - ξ₀)) +
      ∫ t in ξ₀..x, Complex.cos (k * (x - t)) * (q t : ℂ) * cauchyFrom q ξ₀ t (k ^ 2) := by
  have hsub : uIcc ξ₀ x ⊆ Icc 0 1 := uIcc_subset_Icc hξ₀ hx
  let w : ℝ → ℂ := fun t ↦ cauchyFrom q ξ₀ t (k ^ 2)
  let w' : ℝ → ℂ := fun t ↦ cauchyFromDeriv q ξ₀ t (k ^ 2)
  have hderiv : ∀ t ∈ uIcc ξ₀ x,
      HasDerivAt (fun s : ℝ ↦ -k * Complex.sin (k * ((x : ℂ) - s)) * w s +
          Complex.cos (k * ((x : ℂ) - s)) * w' s)
        (Complex.cos (k * (x - t)) * (q t : ℂ) * w t) t := fun t ht ↦ by
    have ht1 : t ∈ Icc 0 1 := hsub ht
    have h1 := ((hasDerivAt_sin_k_sub k x t).const_mul (-k)).mul
      (hasDerivAt_cauchyFrom hq ξ₀ t (k ^ 2))
    have h2 := (hasDerivAt_cos_k_sub k x t).mul
      (hasDerivAt_cauchyFromDeriv_of_mem hq ξ₀ ht1 (k ^ 2))
    refine (h1.add h2).congr_deriv ?_; ring
  have hcos_cont : Continuous fun t : ℝ ↦ Complex.cos (k * ((x : ℂ) - t)) :=
    Complex.continuous_cos.comp (continuous_const.mul
      ((continuous_const : Continuous fun _ : ℝ ↦ (x : ℂ)).sub Complex.continuous_ofReal))
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.cos (k * (x - t)) * (q t : ℂ) * w t) (uIcc ξ₀ x) :=
    (hcos_cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (hq.mono hsub))).mul
      (continuous_cauchyFrom hq ξ₀ (k ^ 2)).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable
  have hw0 : w ξ₀ = 0 := cauchyFrom_self q ξ₀ (k ^ 2)
  have hw'0 : w' ξ₀ = 1 := cauchyFromDeriv_self hq ξ₀ (k ^ 2)
  simp only [sub_self, mul_zero, Complex.sin_zero, Complex.cos_zero,
    zero_mul, one_mul, zero_add] at hftc
  rw [hw0, hw'0, mul_zero, mul_one, zero_add] at hftc
  linear_combination -hftc

private lemma norm_cauchyFrom_le_of_ge {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {M₀ : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {ξ₀ x : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hle : ξ₀ ≤ x) :
    ‖cauchyFrom q ξ₀ x (k ^ 2)‖ ≤ Real.exp (M₀ + |k.im| * (x - ξ₀)) / ‖k‖ := by
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk_pos
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let w : ℝ → ℂ := fun t ↦ cauchyFrom q ξ₀ t (k ^ 2)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-(|k.im| * (t - ξ₀))) * ‖w t‖
  have hwc := continuous_cauchyFrom hq ξ₀ (k ^ 2)
  have hφ_cont : ContinuousOn φ (Icc ξ₀ 1) :=
    ((Real.continuous_exp.comp ((continuous_const.mul
      (continuous_id.sub continuous_const)).neg)).mul hwc.norm).continuousOn
  have hgron : ∀ s ∈ Icc ξ₀ 1, φ s ≤ ‖k‖⁻¹ + (M₀ / ‖k‖) * ∫ t in ξ₀..s, φ t := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hξ₀.1.trans hs.1, hs.2⟩
    have hbd : ∀ t ∈ Icc ξ₀ s,
        ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * w t‖ ≤
          Real.exp (|k.im| * (s - ξ₀)) * (M₀ / ‖k‖) * φ t := by
      intro t ht
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨hξ₀.1.trans ht.1, ht.2.trans hs.2⟩
      have hsin : ‖Complex.sin (k * ((s : ℂ) - t))‖ ≤ Real.exp (|k.im| * (s - t)) := by
        rw [← Complex.ofReal_sub]; exact norm_sin_mul_real_le k (sub_nonneg.2 ht.2)
      have hqbd : ‖(q t : ℂ)‖ ≤ M₀ := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hM t ht1
      calc ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * w t‖
          = ‖Complex.sin (k * ((s : ℂ) - t))‖ / ‖k‖ * ‖(q t : ℂ)‖ * ‖w t‖ := by
              simp only [norm_mul, norm_div]
        _ ≤ Real.exp (|k.im| * (s - t)) / ‖k‖ * M₀ * ‖w t‖ := by gcongr
        _ = Real.exp (|k.im| * (s - ξ₀)) * (M₀ / ‖k‖) * φ t := by
              dsimp only [φ]
              rw [show |k.im| * (s - t) = |k.im| * (s - ξ₀) - |k.im| * (t - ξ₀) by ring,
                Real.exp_sub, Real.exp_neg]
              ring
    have hint1 : IntervalIntegrable
        (fun t ↦ ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * w t‖) MeasureTheory.volume ξ₀ s := by
      have hsub : uIcc ξ₀ s ⊆ Icc 0 1 := uIcc_subset_Icc hξ₀ hs1
      have hc1 : Continuous (fun t : ℝ ↦ Complex.sin (k * ((s : ℂ) - t)) / k) :=
        (Complex.continuous_sin.comp (continuous_const.mul
          ((continuous_const : Continuous fun _ : ℝ ↦ (s : ℂ)).sub
            Complex.continuous_ofReal))).div_const k
      exact (((hc1.continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn (hq.mono hsub))).mul
        hwc.continuousOn).norm).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun t ↦ Real.exp (|k.im| * (s - ξ₀)) * (M₀ / ‖k‖) * φ t) MeasureTheory.volume ξ₀ s :=
      ((hφ_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).const_mul
        _).intervalIntegrable
    have hint_le : ‖∫ t in ξ₀..s, Complex.sin (k * (s - t)) / k * (q t : ℂ) * w t‖ ≤
        Real.exp (|k.im| * (s - ξ₀)) * (M₀ / ‖k‖) * ∫ t in ξ₀..s, φ t := by
      calc ‖∫ t in ξ₀..s, Complex.sin (k * (s - t)) / k * (q t : ℂ) * w t‖
          ≤ ∫ t in ξ₀..s, ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * w t‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ t in ξ₀..s, Real.exp (|k.im| * (s - ξ₀)) * (M₀ / ‖k‖) * φ t :=
              intervalIntegral.integral_mono_on hs.1 hint1 hint2 hbd
        _ = Real.exp (|k.im| * (s - ξ₀)) * (M₀ / ‖k‖) * ∫ t in ξ₀..s, φ t :=
              intervalIntegral.integral_const_mul _ _
    have hnorm : ‖w s‖ ≤ ‖k‖⁻¹ * Real.exp (|k.im| * (s - ξ₀)) +
        Real.exp (|k.im| * (s - ξ₀)) * (M₀ / ‖k‖) * ∫ t in ξ₀..s, φ t := by
      dsimp only [w]
      rw [cauchyFrom_eq_volterra hq hk0 hξ₀ hs1]
      refine (norm_add_le _ _).trans (add_le_add ?_ hint_le)
      rw [norm_div, inv_mul_eq_div, ← Complex.ofReal_sub]
      exact div_le_div_of_nonneg_right (norm_sin_mul_real_le k (sub_nonneg.2 hs.1)) hk_pos.le
    calc φ s = Real.exp (-(|k.im| * (s - ξ₀))) * ‖w s‖ := rfl
      _ ≤ Real.exp (-(|k.im| * (s - ξ₀))) * (‖k‖⁻¹ * Real.exp (|k.im| * (s - ξ₀)) +
            Real.exp (|k.im| * (s - ξ₀)) * (M₀ / ‖k‖) * ∫ t in ξ₀..s, φ t) := by gcongr
      _ = ‖k‖⁻¹ + (M₀ / ‖k‖) * ∫ t in ξ₀..s, φ t := by
            rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-(|k.im| * (s - ξ₀)))) ‖k‖⁻¹,
              mul_assoc ‖k‖⁻¹, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
              ← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (div_nonneg hM₀ hk_pos.le) hgron
    x ⟨hle, hx.2⟩
  have hexp_le : Real.exp ((M₀ / ‖k‖) * (x - ξ₀)) ≤ Real.exp M₀ := by
    refine Real.exp_le_exp.2 ?_
    have h1 : M₀ / ‖k‖ ≤ M₀ := div_le_self hM₀ hk
    have h2 : x - ξ₀ ≤ 1 := by linarith [hξ₀.1, hx.2]
    calc (M₀ / ‖k‖) * (x - ξ₀) ≤ M₀ * (x - ξ₀) :=
          mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hle)
      _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left h2 hM₀
      _ = M₀ := mul_one M₀
  have hφ_le : φ x ≤ ‖k‖⁻¹ * Real.exp M₀ :=
    hres.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  calc ‖cauchyFrom q ξ₀ x (k ^ 2)‖ = Real.exp (|k.im| * (x - ξ₀)) * φ x := by
        dsimp only [φ, w]
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (|k.im| * (x - ξ₀)) * (‖k‖⁻¹ * Real.exp M₀) := by gcongr
    _ = Real.exp (M₀ + |k.im| * (x - ξ₀)) / ‖k‖ := by
        rw [Real.exp_add, inv_mul_eq_div]; ring

private lemma norm_cauchyFrom_le_of_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {M₀ : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {ξ₀ x : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hle : x ≤ ξ₀) :
    ‖cauchyFrom q ξ₀ x (k ^ 2)‖ ≤ Real.exp (M₀ + |k.im| * (ξ₀ - x)) / ‖k‖ := by
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk_pos
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let w : ℝ → ℂ := fun t ↦ cauchyFrom q ξ₀ t (k ^ 2)
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-(|k.im| * s)) * ‖w (ξ₀ - s)‖
  have hwc := continuous_cauchyFrom hq ξ₀ (k ^ 2)
  have hψ_cont : ContinuousOn ψ (Icc 0 ξ₀) :=
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).mul
      (hwc.comp (continuous_const.sub continuous_id)).norm).continuousOn
  have hgron : ∀ s ∈ Icc (0 : ℝ) ξ₀, ψ s ≤ ‖k‖⁻¹ + (M₀ / ‖k‖) * ∫ u in (0 : ℝ)..s, ψ u := by
    intro s hs
    have hxs : ξ₀ - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, hξ₀.2]⟩
    have hsub : uIcc 0 s ⊆ Icc 0 ξ₀ := uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2
    have hbd : ∀ u ∈ Icc (0 : ℝ) s,
        ‖Complex.sin (k * (-(s : ℂ) + u)) / k * (q (ξ₀ - u) : ℂ) * w (ξ₀ - u)‖ ≤
          Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ψ u := by
      intro u hu
      have hxu : ξ₀ - u ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hu.2, hs.2], by linarith [hu.1, hξ₀.2]⟩
      have hsin : ‖Complex.sin (k * (-(s : ℂ) + u))‖ ≤ Real.exp (|k.im| * (s - u)) := by
        have heq : (-(s : ℂ) + u) = ((- (s - u) : ℝ) : ℂ) := by push_cast; ring
        rw [heq]
        have hsin0 := norm_sin_mul_abs_le k (-(s - u))
        rw [abs_neg, abs_of_nonneg (sub_nonneg.2 hu.2), Complex.ofReal_neg,
          Complex.ofReal_sub] at hsin0
        exact hsin0.trans_eq' (by congr 2; push_cast; ring)
      have hqbd : ‖(q (ξ₀ - u) : ℂ)‖ ≤ M₀ := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hM (ξ₀ - u) hxu
      calc ‖Complex.sin (k * (-(s : ℂ) + u)) / k * (q (ξ₀ - u) : ℂ) * w (ξ₀ - u)‖
          = ‖Complex.sin (k * (-(s : ℂ) + u))‖ / ‖k‖ * ‖(q (ξ₀ - u) : ℂ)‖ * ‖w (ξ₀ - u)‖ := by
              simp only [norm_mul, norm_div]
        _ ≤ Real.exp (|k.im| * (s - u)) / ‖k‖ * M₀ * ‖w (ξ₀ - u)‖ := by gcongr
        _ = Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ψ u := by
              dsimp only [ψ]; rw [mul_sub, Real.exp_sub, Real.exp_neg]; ring
    have hmaps : MapsTo (fun u : ℝ ↦ ξ₀ - u) (uIcc 0 s) (Icc 0 1) := fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu
      exact ⟨by linarith [hu.2, hs.2], by linarith [hu.1, hξ₀.2]⟩
    have hc1 : Continuous (fun u : ℝ ↦ Complex.sin (k * (-(s : ℂ) + u)) / k) :=
      (Complex.continuous_sin.comp (continuous_const.mul
        ((continuous_const : Continuous fun _ : ℝ ↦ -(s : ℂ)).add
          Complex.continuous_ofReal))).div_const k
    have hint1 : IntervalIntegrable
        (fun u ↦ ‖Complex.sin (k * (-(s : ℂ) + u)) / k * (q (ξ₀ - u) : ℂ) * w (ξ₀ - u)‖)
        MeasureTheory.volume 0 s :=
      (((hc1.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
        (hq.comp (continuous_const.sub continuous_id).continuousOn hmaps))).mul
        (hwc.comp (continuous_const.sub continuous_id)).continuousOn).norm).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun u ↦ Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ψ u) MeasureTheory.volume 0 s :=
      ((hψ_cont.mono hsub).const_mul _).intervalIntegrable
    have hint_eq : ∫ t in ξ₀..(ξ₀ - s),
        Complex.sin (k * (((ξ₀ - s : ℝ) : ℂ) - t)) / k * (q t : ℂ) * w t =
        -(∫ u in (0 : ℝ)..s,
          Complex.sin (k * (-(s : ℂ) + u)) / k * (q (ξ₀ - u) : ℂ) * w (ξ₀ - u)) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun t ↦ Complex.sin (k * (((ξ₀ - s : ℝ) : ℂ) - t)) / k * (q t : ℂ) * w t) ξ₀
        (a := (0 : ℝ)) (b := s)
      simp only [sub_zero] at hc
      have hcongr : ∫ u in (0 : ℝ)..s,
          Complex.sin (k * (((ξ₀ - s : ℝ) : ℂ) - ((ξ₀ - u : ℝ) : ℂ))) / k *
            (q (ξ₀ - u) : ℂ) * w (ξ₀ - u) =
          ∫ u in (0 : ℝ)..s,
            Complex.sin (k * (-(s : ℂ) + u)) / k * (q (ξ₀ - u) : ℂ) * w (ξ₀ - u) :=
        intervalIntegral.integral_congr fun u _ ↦ by push_cast; ring_nf
      rw [intervalIntegral.integral_symm (ξ₀ - s) ξ₀, ← hc, hcongr]
    have hint_le : ‖∫ t in ξ₀..(ξ₀ - s),
        Complex.sin (k * (((ξ₀ - s : ℝ) : ℂ) - t)) / k * (q t : ℂ) * w t‖ ≤
        Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ∫ u in (0 : ℝ)..s, ψ u := by
      rw [hint_eq, norm_neg]
      calc ‖∫ u in (0 : ℝ)..s, Complex.sin (k * (-(s : ℂ) + u)) / k * (q (ξ₀ - u) : ℂ) *
              w (ξ₀ - u)‖
          ≤ ∫ u in (0 : ℝ)..s, ‖Complex.sin (k * (-(s : ℂ) + u)) / k * (q (ξ₀ - u) : ℂ) *
              w (ξ₀ - u)‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ u in (0 : ℝ)..s, Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ψ u :=
              intervalIntegral.integral_mono_on hs.1 hint1 hint2 hbd
        _ = Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ∫ u in (0 : ℝ)..s, ψ u :=
              intervalIntegral.integral_const_mul _ _
    have hnorm : ‖w (ξ₀ - s)‖ ≤ ‖k‖⁻¹ * Real.exp (|k.im| * s) +
        Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ∫ u in (0 : ℝ)..s, ψ u := by
      dsimp only [w]
      rw [cauchyFrom_eq_volterra hq hk0 hξ₀ hxs]
      refine (norm_add_le _ _).trans (add_le_add ?_ hint_le)
      rw [norm_div, inv_mul_eq_div]
      have heq_sin : ((ξ₀ - s : ℝ) : ℂ) - ξ₀ = ((-s : ℝ) : ℂ) := by push_cast; ring
      rw [heq_sin]
      simpa [abs_of_nonneg hs.1] using div_le_div_of_nonneg_right
        (norm_sin_mul_abs_le k (-s)) hk_pos.le
    calc ψ s = Real.exp (-(|k.im| * s)) * ‖w (ξ₀ - s)‖ := rfl
      _ ≤ Real.exp (-(|k.im| * s)) * (‖k‖⁻¹ * Real.exp (|k.im| * s) +
            Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ∫ u in (0 : ℝ)..s, ψ u) := by gcongr
      _ = ‖k‖⁻¹ + (M₀ / ‖k‖) * ∫ u in (0 : ℝ)..s, ψ u := by
            rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-(|k.im| * s))) ‖k‖⁻¹, mul_assoc ‖k‖⁻¹,
              ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← mul_assoc, ← mul_assoc,
              ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont (div_nonneg hM₀ hk_pos.le) hgron
    (ξ₀ - x) ⟨sub_nonneg.2 hle, by linarith [hx.1]⟩
  have hexp_le : Real.exp ((M₀ / ‖k‖) * (ξ₀ - x - 0)) ≤ Real.exp M₀ := by
    refine Real.exp_le_exp.2 ?_
    rw [sub_zero]
    have h1 : M₀ / ‖k‖ ≤ M₀ := div_le_self hM₀ hk
    have h2 : ξ₀ - x ≤ 1 := by linarith [hx.1, hξ₀.2]
    calc (M₀ / ‖k‖) * (ξ₀ - x) ≤ M₀ * (ξ₀ - x) :=
          mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hle)
      _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left h2 hM₀
      _ = M₀ := mul_one M₀
  have hψ_le : ψ (ξ₀ - x) ≤ ‖k‖⁻¹ * Real.exp M₀ :=
    hres.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hxw : w (ξ₀ - (ξ₀ - x)) = cauchyFrom q ξ₀ x (k ^ 2) := by
    dsimp only [w]; rw [sub_sub_cancel]
  calc ‖cauchyFrom q ξ₀ x (k ^ 2)‖ = Real.exp (|k.im| * (ξ₀ - x)) * ψ (ξ₀ - x) := by
        dsimp only [ψ]
        rw [hxw, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (|k.im| * (ξ₀ - x)) * (‖k‖⁻¹ * Real.exp M₀) := by gcongr
    _ = Real.exp (M₀ + |k.im| * (ξ₀ - x)) / ‖k‖ := by
        rw [Real.exp_add, inv_mul_eq_div]; ring

private lemma norm_cauchyFrom_le_of_bound {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {M₀ : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {ξ₀ x : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖cauchyFrom q ξ₀ x (k ^ 2)‖ ≤ Real.exp (M₀ + |k.im| * |x - ξ₀|) / ‖k‖ := by
  rcases le_total ξ₀ x with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]
    exact norm_cauchyFrom_le_of_ge hq hM hk hξ₀ hx hle
  · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
    exact norm_cauchyFrom_le_of_le hq hM hk hξ₀ hx hle

/-- Uniform Grönwall bound for `cauchyFrom`: for `q` continuous on `[0, 1]` and `ξ₀ ∈ [0, 1]`,
`‖cauchyFrom q ξ₀ x (k ^ 2)‖ ≤ K / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|)`. -/
theorem norm_cauchyFrom_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ ξ₀ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖cauchyFrom q ξ₀ x (k ^ 2)‖ ≤ K / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|) := by
  obtain ⟨M₀, _, hM⟩ := exists_bound_Icc hq
  refine ⟨Real.exp M₀, (Real.exp_pos M₀).le, fun k hk ξ₀ hξ₀ x hx ↦ ?_⟩
  refine (norm_cauchyFrom_le_of_bound hq hM hk hξ₀ hx).trans_eq ?_
  rw [Real.exp_add]; ring

private lemma norm_cauchyFrom_integral_kernel_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {M₀ C : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) (hC : 0 ≤ C) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {K : ℝ → ℂ} {ξ₀ x : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hK : ∀ t ∈ uIcc ξ₀ x, ‖K t‖ ≤ C * Real.exp (|k.im| * |x - t|)) :
    ‖∫ t in ξ₀..x, K t * (q t : ℂ) * cauchyFrom q ξ₀ t (k ^ 2)‖ ≤
      C * M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|) := by
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hsub : uIcc ξ₀ x ⊆ Icc 0 1 := uIcc_subset_Icc hξ₀ hx
  have hbd : ∀ t ∈ uIcc ξ₀ x,
      ‖K t * (q t : ℂ) * cauchyFrom q ξ₀ t (k ^ 2)‖ ≤
        C * M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|) := by
    intro t ht
    have ht1 : t ∈ Icc 0 1 := hsub ht
    have hqt : ‖(q t : ℂ)‖ ≤ M₀ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hM t ht1
    have hw := norm_cauchyFrom_le_of_bound hq hM hk hξ₀ ht1
    have hsplit : |x - t| + |t - ξ₀| = |x - ξ₀| := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 h1),
          abs_of_nonneg (sub_nonneg.2 (h1.trans h2))]; ring
      · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 h2),
          abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]; ring
    have hKt := hK t ht
    calc ‖K t * (q t : ℂ) * cauchyFrom q ξ₀ t (k ^ 2)‖
        = ‖K t‖ * ‖(q t : ℂ)‖ * ‖cauchyFrom q ξ₀ t (k ^ 2)‖ := by simp only [norm_mul]
      _ ≤ (C * Real.exp (|k.im| * |x - t|)) * M₀ *
            (Real.exp (M₀ + |k.im| * |t - ξ₀|) / ‖k‖) := by gcongr
      _ = C * M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * (|x - t| + |t - ξ₀|)) := by
            rw [Real.exp_add, mul_add, Real.exp_add]; ring
      _ = C * M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|) := by rw [hsplit]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ξ₀) (b := x)
    (C := C * M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|)) fun t ht ↦
    hbd t (Ioc_subset_Icc_self ht)
  have habs : |x - ξ₀| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hξ₀.2], by linarith [hx.2, hξ₀.1]⟩
  calc ‖∫ t in ξ₀..x, K t * (q t : ℂ) * cauchyFrom q ξ₀ t (k ^ 2)‖
      ≤ C * M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|) * |x - ξ₀| := h1
    _ ≤ C * M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|) * 1 := by gcongr
    _ = C * M₀ * Real.exp M₀ / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|) := mul_one _

/-- Second-order `O(‖k‖⁻²)` asymptotic bound for `cauchyFrom q ξ₀ x (k ^ 2)`. -/
theorem norm_cauchyFrom_sub_sin_div_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ ξ₀ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖cauchyFrom q ξ₀ x (k ^ 2) - Complex.sin (k * (x - ξ₀)) / k‖ ≤
        K / ‖k‖ ^ 2 * Real.exp (|k.im| * |x - ξ₀|) := by
  obtain ⟨M₀, hM₀_nn, hM⟩ := exists_bound_Icc hq
  refine ⟨M₀ * Real.exp M₀, by positivity, fun k hk ξ₀ hξ₀ x hx ↦ ?_⟩
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk_pos
  rw [cauchyFrom_eq_volterra hq hk0 hξ₀ hx, add_sub_cancel_left]
  refine (norm_cauchyFrom_integral_kernel_le hq hM (inv_nonneg.2 hk_pos.le) hk hξ₀ hx
    fun t _ ↦ ?_).trans_eq (by ring)
  rw [norm_div, div_eq_inv_mul, ← Complex.ofReal_sub]
  exact mul_le_mul_of_nonneg_left (norm_sin_mul_abs_le k (x - t)) (inv_nonneg.2 hk_pos.le)

/-- First-order `O(‖k‖⁻¹)` asymptotic bound for `cauchyFromDeriv q ξ₀ x (k ^ 2)`. -/
theorem norm_cauchyFromDeriv_sub_cos_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ → ∀ ξ₀ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖cauchyFromDeriv q ξ₀ x (k ^ 2) - Complex.cos (k * (x - ξ₀))‖ ≤
        K / ‖k‖ * Real.exp (|k.im| * |x - ξ₀|) := by
  obtain ⟨M₀, hM₀_nn, hM⟩ := exists_bound_Icc hq
  refine ⟨M₀ * Real.exp M₀, by positivity, fun k hk ξ₀ hξ₀ x hx ↦ ?_⟩
  rw [cauchyFromDeriv_eq_volterra hq k hξ₀ hx, add_sub_cancel_left]
  refine (norm_cauchyFrom_integral_kernel_le hq hM zero_le_one hk hξ₀ hx fun t _ ↦ ?_).trans_eq
    (by ring)
  rw [one_mul, ← Complex.ofReal_sub]
  exact norm_cos_mul_abs_le k (x - t)

end CauchyFrom

end Papers.arxiv_2202_03336
