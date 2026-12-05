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
public import Papers.arxiv_2202_03336.CauchyFrom
public import PaperLib.Analysis.ODE.SturmAsymptotics.FundSolAsymp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Rectangle

/-!
# Characteristic Asymptotics, Rouché Counting, and Root Localization (`arXiv:2202.03336`)

This module establishes the high-frequency asymptotic estimates for the characteristic function
`charFun` (Equation (7) and its counterparts for `h = ∞` and `H = ∞`) together with the Rouché
zero-counting and Schwarz-reflection simple-root localization theorems underlying Lemma 1 of
`arXiv:2202.03336`.

## Main declarations

* `Papers.arxiv_2202_03336.charFun_coe_coe_asymp`,
  `Papers.arxiv_2202_03336.charFun_coe_coe_sub_mul_sin_le`: Equation (7) characteristic
  asymptotic and coarse Rouché bound for Case (i) (`h, H ∈ ℝ`).
* `Papers.arxiv_2202_03336.charFun_top_coe_asymp`,
  `Papers.arxiv_2202_03336.charFun_top_coe_sub_cos_le`: characteristic asymptotic and coarse
  Rouché bound for Case (ii) (`h = ∞, H ∈ ℝ`).
* `Papers.arxiv_2202_03336.charFun_coe_top_asymp`,
  `Papers.arxiv_2202_03336.charFun_coe_top_add_cos_le`: characteristic asymptotic and coarse
  Rouché bound for Case (iii) (`h ∈ ℝ, H = ∞`).
* `Papers.arxiv_2202_03336.rouche_charFun_ball_count_mul_sin`,
  `Papers.arxiv_2202_03336.rouche_charFun_ball_count_cos`,
  `Papers.arxiv_2202_03336.rouche_charFun_ball_count_neg_cos`: Rouché ball zero counts.
* `Papers.arxiv_2202_03336.exists_unique_real_root_sq_near_sin`,
  `Papers.arxiv_2202_03336.exists_unique_real_root_sq_near_cos`,
  `Papers.arxiv_2202_03336.exists_unique_real_root_sq_near_neg_cos`: localization of unique
  simple positive real square-root zeros near `n * π` and `(n + 1 / 2) * π`.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 2 Eq. (7) and proof
  of Lemma 1.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Exponential Trigonometric Bounds -/

section TrigBounds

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

private lemma exists_bound_Icc {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  exact ⟨M, (norm_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩),
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t ht⟩

private lemma norm_exp_abs_im_mul_le {k : ℂ} {r : ℝ} (hr1 : r ≤ 1) :
    Real.exp (|k.im| * r) ≤ Real.exp |k.im| :=
  Real.exp_le_exp.2 (mul_le_of_le_one_right (abs_nonneg k.im) hr1)

private lemma norm_exp_abs_im_abs_sub_le {k : ℂ} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Real.exp (|k.im| * |a - b|) ≤ Real.exp |k.im| :=
  norm_exp_abs_im_mul_le (abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)

end TrigBounds

/-! ### Characteristic Function Asymptotics (Equation (7) and Cases (ii)–(iii)) -/

section CharFunAsymptotics

/-- **Characteristic function asymptotic (Case (i), Equation (7))**: for `q ∈ C¹([0, 1])`,
`h, H, γ₀, γ₁ : ℝ`, and `ξ₀, ξ₁ ∈ [0, 1]`, uniformly for `1 ≤ ‖k‖`,
`Δ(k ^ 2) = k * sin k + (h - H - Q(1)) * cos k + γ₁ * cos (k * ξ₁) - γ₀ * cos (k * (1 - ξ₀))`
up to `O(‖k‖⁻¹ * exp |k.im|)`. -/
theorem charFun_coe_coe_asymp {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ →
      ‖charFun q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
          (k * Complex.sin k +
            ((h - H - ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.cos k +
            (γ₁ : ℂ) * Complex.cos (k * ξ₁) -
            (γ₀ : ℂ) * Complex.cos (k * (1 - ξ₀)))‖ ≤
        K / ‖k‖ * Real.exp |k.im| := by
  have hqc := hq.continuousOn
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_Icc hqc
  obtain ⟨K₁, hK₁, hC'⟩ := ODE.norm_sturmCosDeriv_sub_le hq
  obtain ⟨K₂, hK₂, hS'⟩ := ODE.norm_sturmSinDeriv_sub_cos_le hq
  obtain ⟨K₃, hK₃, hC⟩ := ODE.norm_sturmCos_sub_cos_le hqc
  obtain ⟨K₄, hK₄, hW⟩ := norm_cauchyFrom_le hqc
  obtain ⟨K₅, hK₅, hW'⟩ := norm_cauchyFromDeriv_sub_cos_le hqc
  have h01 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let K : ℝ := K₁ + |h| * K₂ + |H| * K₃ + |γ₁| * K₃ + |γ₀| * K₅ +
    (|h * H| + |h * γ₁|) * Real.exp M₀ + (|γ₀ * H| + |γ₀ * γ₁|) * K₄
  refine ⟨K, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hid : charFun q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
      (k * Complex.sin k +
        ((h - H - ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.cos k +
        (γ₁ : ℂ) * Complex.cos (k * ξ₁) -
        (γ₀ : ℂ) * Complex.cos (k * (1 - ξ₀))) =
      -(ODE.sturmCosDeriv q 1 (k ^ 2) + k * Complex.sin k -
          Complex.cos k * (ODE.sturmHalfInt q 1 : ℂ)) +
        (h : ℂ) * (ODE.sturmSinDeriv q 1 (k ^ 2) - Complex.cos k) -
        (H : ℂ) * (ODE.sturmCos q 1 (k ^ 2) - Complex.cos k) +
        (γ₁ : ℂ) * (ODE.sturmCos q ξ₁ (k ^ 2) - Complex.cos (k * ξ₁)) -
        (γ₀ : ℂ) * (cauchyFromDeriv q ξ₀ 1 (k ^ 2) - Complex.cos (k * (1 - ξ₀))) +
        ((h * H : ℝ) : ℂ) * ODE.sturmSin q 1 (k ^ 2) -
        ((h * γ₁ : ℝ) : ℂ) * ODE.sturmSin q ξ₁ (k ^ 2) -
        ((γ₀ * H : ℝ) : ℂ) * cauchyFrom q ξ₀ 1 (k ^ 2) +
        ((γ₀ * γ₁ : ℝ) : ℂ) * cauchyFrom q ξ₀ ξ₁ (k ^ 2) := by
    simp only [charFun_coe_coe, cauchyFrom_def, cauchyFromDeriv_def]; push_cast; ring
  rw [hid]
  have e1 : ‖ODE.sturmCosDeriv q 1 (k ^ 2) + k * Complex.sin k -
      Complex.cos k * (ODE.sturmHalfInt q 1 : ℂ)‖ ≤ K₁ / ‖k‖ * Real.exp |k.im| := by
    simpa using hC' k hk 1 h01
  have e2 : ‖(h : ℂ) * (ODE.sturmSinDeriv q 1 (k ^ 2) - Complex.cos k)‖ ≤
      (|h| * K₂) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := hS' k hk 1 h01
    simp only [Complex.ofReal_one, mul_one] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg h)).trans_eq (by ring)
  have e3 : ‖(H : ℂ) * (ODE.sturmCos q 1 (k ^ 2) - Complex.cos k)‖ ≤
      (|H| * K₃) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := hC k hk 1 h01
    simp only [Complex.ofReal_one, mul_one] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg H)).trans_eq (by ring)
  have e4 : ‖(γ₁ : ℂ) * (ODE.sturmCos q ξ₁ (k ^ 2) - Complex.cos (k * ξ₁))‖ ≤
      (|γ₁| * K₃) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp := norm_exp_abs_im_mul_le (k := k) hξ₁.2
    have hbd := (hC k hk ξ₁ hξ₁).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg γ₁)).trans_eq (by ring)
  have e5 : ‖(γ₀ : ℂ) * (cauchyFromDeriv q ξ₀ 1 (k ^ 2) - Complex.cos (k * (1 - ξ₀)))‖ ≤
      (|γ₀| * K₅) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp := norm_exp_abs_im_abs_sub_le (k := k) h01 hξ₀
    have hbd := (hW' k hk ξ₀ hξ₀ 1 h01).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      (mul_le_mul_of_nonneg_left hbd (abs_nonneg γ₀)).trans_eq (by ring)
  have e6 : ‖((h * H : ℝ) : ℂ) * ODE.sturmSin q 1 (k ^ 2)‖ ≤
      (|h * H| * Real.exp M₀) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := ODE.norm_sturmSin_le hqc hM₀ hk h01
    rw [mul_one, Real.exp_add] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by ring)
  have e7 : ‖((h * γ₁ : ℝ) : ℂ) * ODE.sturmSin q ξ₁ (k ^ 2)‖ ≤
      (|h * γ₁| * Real.exp M₀) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := (ODE.norm_sturmSin_le hqc hM₀ hk hξ₁).trans
      (div_le_div_of_nonneg_right (Real.exp_le_exp.2
        (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg k.im) hξ₁.2))) hk_pos.le)
    rw [Real.exp_add] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by ring)
  have e8 : ‖((γ₀ * H : ℝ) : ℂ) * cauchyFrom q ξ₀ 1 (k ^ 2)‖ ≤
      (|γ₀ * H| * K₄) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp := norm_exp_abs_im_abs_sub_le (k := k) h01 hξ₀
    have hbd := (hW k hk ξ₀ hξ₀ 1 h01).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by ring)
  have e9 : ‖((γ₀ * γ₁ : ℝ) : ℂ) * cauchyFrom q ξ₀ ξ₁ (k ^ 2)‖ ≤
      (|γ₀ * γ₁| * K₄) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp := norm_exp_abs_im_abs_sub_le (k := k) hξ₁ hξ₀
    have hbd := (hW k hk ξ₀ hξ₀ ξ₁ hξ₁).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by ring)
  calc ‖_‖ ≤ ‖_‖ + ‖((γ₀ * γ₁ : ℝ) : ℂ) * cauchyFrom q ξ₀ ξ₁ (k ^ 2)‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖((γ₀ * H : ℝ) : ℂ) * cauchyFrom q ξ₀ 1 (k ^ 2)‖) + _ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (‖_‖ + ‖((h * γ₁ : ℝ) : ℂ) * ODE.sturmSin q ξ₁ (k ^ 2)‖) + _ + _ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (‖_‖ + ‖((h * H : ℝ) : ℂ) * ODE.sturmSin q 1 (k ^ 2)‖) + _ + _ + _ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (‖_‖ + ‖(γ₀ : ℂ) * (cauchyFromDeriv q ξ₀ 1 (k ^ 2) - Complex.cos (k * (1 - ξ₀)))‖) +
          _ + _ + _ + _ := by gcongr; exact norm_sub_le _ _
    _ ≤ (‖_‖ + ‖(γ₁ : ℂ) * (ODE.sturmCos q ξ₁ (k ^ 2) - Complex.cos (k * ξ₁))‖) +
          _ + _ + _ + _ + _ := by gcongr; exact norm_add_le _ _
    _ ≤ (‖_‖ + ‖(H : ℂ) * (ODE.sturmCos q 1 (k ^ 2) - Complex.cos k)‖) +
          _ + _ + _ + _ + _ + _ := by gcongr; exact norm_sub_le _ _
    _ ≤ (‖-(ODE.sturmCosDeriv q 1 (k ^ 2) + k * Complex.sin k -
            Complex.cos k * (ODE.sturmHalfInt q 1 : ℂ))‖ +
          ‖(h : ℂ) * (ODE.sturmSinDeriv q 1 (k ^ 2) - Complex.cos k)‖) +
          _ + _ + _ + _ + _ + _ + _ := by gcongr; exact norm_add_le _ _
    _ ≤ (K₁ / ‖k‖ * Real.exp |k.im| + (|h| * K₂) / ‖k‖ * Real.exp |k.im|) +
          (|H| * K₃) / ‖k‖ * Real.exp |k.im| + (|γ₁| * K₃) / ‖k‖ * Real.exp |k.im| +
          (|γ₀| * K₅) / ‖k‖ * Real.exp |k.im| +
          (|h * H| * Real.exp M₀) / ‖k‖ * Real.exp |k.im| +
          (|h * γ₁| * Real.exp M₀) / ‖k‖ * Real.exp |k.im| +
          (|γ₀ * H| * K₄) / ‖k‖ * Real.exp |k.im| +
          (|γ₀ * γ₁| * K₄) / ‖k‖ * Real.exp |k.im| := by
        rw [norm_neg]; gcongr
    _ = K / ‖k‖ * Real.exp |k.im| := by dsimp only [K]; ring

/-- Coarse `O(exp |k.im|)` bound on `Δ(k ^ 2) - k * sin k` in Case (i) for Rouché counting. -/
theorem charFun_coe_coe_sub_mul_sin_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ →
      ‖charFun q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) - k * Complex.sin k‖ ≤
        K * Real.exp |k.im| := by
  obtain ⟨K₀, hK₀, hbd⟩ := charFun_coe_coe_asymp hq h H γ₀ γ₁ hξ₀ hξ₁
  refine ⟨K₀ + |h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀|, by positivity, fun k hk ↦ ?_⟩
  have h1 : ‖((h - H - ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.cos k‖ ≤
      |h - H - ODE.sturmHalfInt q 1| * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_cos_le_exp_abs_im k) (abs_nonneg _)
  have h2 : ‖(γ₁ : ℂ) * Complex.cos (k * ξ₁)‖ ≤ |γ₁| * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_cos_mul_real_le k hξ₁.1).trans
      (norm_exp_abs_im_mul_le hξ₁.2)) (abs_nonneg _)
  have h3 : ‖(γ₀ : ℂ) * Complex.cos (k * (1 - ξ₀))‖ ≤ |γ₀| * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    have h1ξ₀ : 1 - ξ₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hξ₀.2], by linarith [hξ₀.1]⟩
    exact mul_le_mul_of_nonneg_left ((norm_cos_mul_real_le k h1ξ₀.1).trans
      (norm_exp_abs_im_mul_le h1ξ₀.2)) (abs_nonneg _)
  have hK₀_le : K₀ / ‖k‖ * Real.exp |k.im| ≤ K₀ * Real.exp |k.im| :=
    mul_le_mul_of_nonneg_right (div_le_self hK₀ hk) (Real.exp_pos _).le
  have hsplit : charFun q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) - k * Complex.sin k =
      (charFun q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
        (k * Complex.sin k + ((h - H - ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.cos k +
          (γ₁ : ℂ) * Complex.cos (k * ξ₁) - (γ₀ : ℂ) * Complex.cos (k * (1 - ξ₀)))) +
      (((h - H - ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.cos k +
        (γ₁ : ℂ) * Complex.cos (k * ξ₁) - (γ₀ : ℂ) * Complex.cos (k * (1 - ξ₀))) := by ring
  rw [hsplit]
  calc ‖_‖ ≤ ‖_‖ + ‖((h - H - ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.cos k +
          (γ₁ : ℂ) * Complex.cos (k * ξ₁) - (γ₀ : ℂ) * Complex.cos (k * (1 - ξ₀))‖ :=
        norm_add_le _ _
    _ ≤ K₀ * Real.exp |k.im| + (|h - H - ODE.sturmHalfInt q 1| * Real.exp |k.im| +
          |γ₁| * Real.exp |k.im| + |γ₀| * Real.exp |k.im|) := by
        gcongr
        · exact (hbd k hk).trans hK₀_le
        · exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = (K₀ + |h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀|) * Real.exp |k.im| := by ring

/-- **Characteristic function asymptotic (Case (ii), `h = ∞`, `H ∈ ℝ`)**: uniformly for
`1 ≤ ‖k‖`,
`Δ(k ^ 2) = cos k + ((H + Q(1)) * sin k - γ₁ * sin (k * ξ₁)) / k + O(‖k‖⁻² * exp |k.im|)`. -/
theorem charFun_top_coe_asymp {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (H γ₀ γ₁ ξ₀ : ℝ) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ →
      ‖charFun q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
          (Complex.cos k +
            (((H + ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.sin k -
              (γ₁ : ℂ) * Complex.sin (k * ξ₁)) / k)‖ ≤
        K / ‖k‖ ^ 2 * Real.exp |k.im| := by
  have hqc := hq.continuousOn
  obtain ⟨K₁, hK₁, hS'⟩ := ODE.norm_sturmSinDeriv_sub_le hq
  obtain ⟨K₂, hK₂, hS⟩ := ODE.norm_sturmSin_sub_sin_div_le hqc
  have h01 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let K : ℝ := K₁ + |H| * K₂ + |γ₁| * K₂
  refine ⟨K, by positivity, fun k hk ↦ ?_⟩
  have hid : charFun q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
      (Complex.cos k + (((H + ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.sin k -
        (γ₁ : ℂ) * Complex.sin (k * ξ₁)) / k) =
      (ODE.sturmSinDeriv q 1 (k ^ 2) - Complex.cos k -
          Complex.sin k / k * (ODE.sturmHalfInt q 1 : ℂ)) +
        (H : ℂ) * (ODE.sturmSin q 1 (k ^ 2) - Complex.sin k / k) -
        (γ₁ : ℂ) * (ODE.sturmSin q ξ₁ (k ^ 2) - Complex.sin (k * ξ₁) / k) := by
    rw [charFun_top_coe]; push_cast; ring
  rw [hid]
  have e1 : ‖ODE.sturmSinDeriv q 1 (k ^ 2) - Complex.cos k -
      Complex.sin k / k * (ODE.sturmHalfInt q 1 : ℂ)‖ ≤ K₁ / ‖k‖ ^ 2 * Real.exp |k.im| := by
    simpa using hS' k hk 1 h01
  have e2 : ‖(H : ℂ) * (ODE.sturmSin q 1 (k ^ 2) - Complex.sin k / k)‖ ≤
      (|H| * K₂) / ‖k‖ ^ 2 * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := hS k hk 1 h01
    simp only [Complex.ofReal_one, mul_one] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg H)).trans_eq (by ring)
  have e3 : ‖(γ₁ : ℂ) * (ODE.sturmSin q ξ₁ (k ^ 2) - Complex.sin (k * ξ₁) / k)‖ ≤
      (|γ₁| * K₂) / ‖k‖ ^ 2 * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp := norm_exp_abs_im_mul_le (k := k) hξ₁.2
    have hbd := (hS k hk ξ₁ hξ₁).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg γ₁)).trans_eq (by ring)
  calc ‖_‖ ≤ ‖_‖ + ‖(γ₁ : ℂ) * (ODE.sturmSin q ξ₁ (k ^ 2) - Complex.sin (k * ξ₁) / k)‖ :=
        norm_sub_le _ _
    _ ≤ (‖_‖ + ‖(H : ℂ) * (ODE.sturmSin q 1 (k ^ 2) - Complex.sin k / k)‖) + _ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (K₁ / ‖k‖ ^ 2 * Real.exp |k.im| + (|H| * K₂) / ‖k‖ ^ 2 * Real.exp |k.im|) +
          (|γ₁| * K₂) / ‖k‖ ^ 2 * Real.exp |k.im| := by gcongr
    _ = K / ‖k‖ ^ 2 * Real.exp |k.im| := by dsimp only [K]; ring

/-- Coarse `O(‖k‖⁻¹ * exp |k.im|)` bound on `Δ(k ^ 2) - cos k` in Case (ii). -/
theorem charFun_top_coe_sub_cos_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (H γ₀ γ₁ ξ₀ : ℝ) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ →
      ‖charFun q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) - Complex.cos k‖ ≤
        K / ‖k‖ * Real.exp |k.im| := by
  obtain ⟨K₀, hK₀, hbd⟩ := charFun_top_coe_asymp hq H γ₀ γ₁ ξ₀ hξ₁
  refine ⟨K₀ + |H + ODE.sturmHalfInt q 1| + |γ₁|, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have h1 : ‖(((H + ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.sin k -
      (γ₁ : ℂ) * Complex.sin (k * ξ₁)) / k‖ ≤
      (|H + ODE.sturmHalfInt q 1| + |γ₁|) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_div]
    have ha : ‖((H + ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.sin k‖ ≤
        |H + ODE.sturmHalfInt q 1| * Real.exp |k.im| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sin_le_exp_abs_im k) (abs_nonneg _)
    have hb : ‖(γ₁ : ℂ) * Complex.sin (k * ξ₁)‖ ≤ |γ₁| * Real.exp |k.im| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sin_mul_real_le k hξ₁.1).trans
        (norm_exp_abs_im_mul_le hξ₁.2)) (abs_nonneg _)
    have hnum := (norm_sub_le _ _).trans (add_le_add ha hb)
    exact (div_le_div_of_nonneg_right hnum hk_pos.le).trans_eq (by ring)
  have hK₀_le : K₀ / ‖k‖ ^ 2 * Real.exp |k.im| ≤ K₀ / ‖k‖ * Real.exp |k.im| := by
    gcongr; exact le_self_pow₀ hk (by norm_num)
  have hsplit : charFun q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) - Complex.cos k =
      (charFun q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
        (Complex.cos k + (((H + ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.sin k -
          (γ₁ : ℂ) * Complex.sin (k * ξ₁)) / k)) +
      (((H + ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.sin k -
        (γ₁ : ℂ) * Complex.sin (k * ξ₁)) / k := by ring
  rw [hsplit]
  calc ‖_‖ ≤ K₀ / ‖k‖ * Real.exp |k.im| +
          (|H + ODE.sturmHalfInt q 1| + |γ₁|) / ‖k‖ * Real.exp |k.im| :=
        (norm_add_le _ _).trans (add_le_add ((hbd k hk).trans hK₀_le) h1)
    _ = (K₀ + |H + ODE.sturmHalfInt q 1| + |γ₁|) / ‖k‖ * Real.exp |k.im| := by ring

/-- **Characteristic function asymptotic (Case (iii), `h ∈ ℝ`, `H = ∞`)**: uniformly for
`1 ≤ ‖k‖`,
`-Δ(k ^ 2) = cos k + ((Q(1) - h) * sin k + γ₀ * sin (k * (1 - ξ₀))) / k + O(‖k‖⁻² * exp |k.im|)`. -/
theorem charFun_coe_top_asymp {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (ξ₁ : ℝ) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ →
      ‖-charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
          (Complex.cos k +
            (((ODE.sturmHalfInt q 1 - h : ℝ) : ℂ) * Complex.sin k +
              (γ₀ : ℂ) * Complex.sin (k * (1 - ξ₀))) / k)‖ ≤
        K / ‖k‖ ^ 2 * Real.exp |k.im| := by
  have hqc := hq.continuousOn
  obtain ⟨K₁, hK₁, hC⟩ := ODE.norm_sturmCos_sub_le hq
  obtain ⟨K₂, hK₂, hS⟩ := ODE.norm_sturmSin_sub_sin_div_le hqc
  obtain ⟨K₃, hK₃, hW⟩ := norm_cauchyFrom_sub_sin_div_le hqc
  have h01 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let K : ℝ := K₁ + |h| * K₂ + |γ₀| * K₃
  refine ⟨K, by positivity, fun k hk ↦ ?_⟩
  have hid : -charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
      (Complex.cos k + (((ODE.sturmHalfInt q 1 - h : ℝ) : ℂ) * Complex.sin k +
        (γ₀ : ℂ) * Complex.sin (k * (1 - ξ₀))) / k) =
      (ODE.sturmCos q 1 (k ^ 2) - Complex.cos k -
          Complex.sin k / k * (ODE.sturmHalfInt q 1 : ℂ)) -
        (h : ℂ) * (ODE.sturmSin q 1 (k ^ 2) - Complex.sin k / k) +
        (γ₀ : ℂ) * (cauchyFrom q ξ₀ 1 (k ^ 2) - Complex.sin (k * (1 - ξ₀)) / k) := by
    rw [charFun_coe_top, cauchyFrom_def]
    push_cast; ring
  rw [hid]
  have e1 : ‖ODE.sturmCos q 1 (k ^ 2) - Complex.cos k -
      Complex.sin k / k * (ODE.sturmHalfInt q 1 : ℂ)‖ ≤ K₁ / ‖k‖ ^ 2 * Real.exp |k.im| := by
    simpa using hC k hk 1 h01
  have e2 : ‖(h : ℂ) * (ODE.sturmSin q 1 (k ^ 2) - Complex.sin k / k)‖ ≤
      (|h| * K₂) / ‖k‖ ^ 2 * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := hS k hk 1 h01
    simp only [Complex.ofReal_one, mul_one] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg h)).trans_eq (by ring)
  have e3 : ‖(γ₀ : ℂ) * (cauchyFrom q ξ₀ 1 (k ^ 2) - Complex.sin (k * (1 - ξ₀)) / k)‖ ≤
      (|γ₀| * K₃) / ‖k‖ ^ 2 * Real.exp |k.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp := norm_exp_abs_im_abs_sub_le (k := k) h01 hξ₀
    have hbd := (hW k hk ξ₀ hξ₀ 1 h01).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    simpa only [Complex.ofReal_one, Complex.ofReal_sub] using
      (mul_le_mul_of_nonneg_left hbd (abs_nonneg γ₀)).trans_eq (by ring)
  calc ‖_‖ ≤ ‖_‖ + ‖(γ₀ : ℂ) * (cauchyFrom q ξ₀ 1 (k ^ 2) - Complex.sin (k * (1 - ξ₀)) / k)‖ :=
        norm_add_le _ _
    _ ≤ (‖_‖ + ‖(h : ℂ) * (ODE.sturmSin q 1 (k ^ 2) - Complex.sin k / k)‖) + _ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (K₁ / ‖k‖ ^ 2 * Real.exp |k.im| + (|h| * K₂) / ‖k‖ ^ 2 * Real.exp |k.im|) +
          (|γ₀| * K₃) / ‖k‖ ^ 2 * Real.exp |k.im| := by gcongr
    _ = K / ‖k‖ ^ 2 * Real.exp |k.im| := by dsimp only [K]; ring

/-- Coarse `O(‖k‖⁻¹ * exp |k.im|)` bound on `-Δ(k ^ 2) - cos k` in Case (iii). -/
theorem charFun_coe_top_add_cos_le {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (ξ₁ : ℝ) :
    ∃ K ≥ 0, ∀ k : ℂ, 1 ≤ ‖k‖ →
      ‖-charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) - Complex.cos k‖ ≤
        K / ‖k‖ * Real.exp |k.im| := by
  obtain ⟨K₀, hK₀, hbd⟩ := charFun_coe_top_asymp hq h γ₀ γ₁ hξ₀ ξ₁
  refine ⟨K₀ + |ODE.sturmHalfInt q 1 - h| + |γ₀|, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have h1 : ‖(((ODE.sturmHalfInt q 1 - h : ℝ) : ℂ) * Complex.sin k +
      (γ₀ : ℂ) * Complex.sin (k * (1 - ξ₀))) / k‖ ≤
      (|ODE.sturmHalfInt q 1 - h| + |γ₀|) / ‖k‖ * Real.exp |k.im| := by
    rw [norm_div]
    have ha : ‖((ODE.sturmHalfInt q 1 - h : ℝ) : ℂ) * Complex.sin k‖ ≤
        |ODE.sturmHalfInt q 1 - h| * Real.exp |k.im| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sin_le_exp_abs_im k) (abs_nonneg _)
    have hb : ‖(γ₀ : ℂ) * Complex.sin (k * (1 - ξ₀))‖ ≤ |γ₀| * Real.exp |k.im| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      have h1ξ₀ : 1 - ξ₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hξ₀.2], by linarith [hξ₀.1]⟩
      exact mul_le_mul_of_nonneg_left ((norm_sin_mul_real_le k h1ξ₀.1).trans
        (norm_exp_abs_im_mul_le h1ξ₀.2)) (abs_nonneg _)
    have hnum := (norm_add_le _ _).trans (add_le_add ha hb)
    exact (div_le_div_of_nonneg_right hnum hk_pos.le).trans_eq (by ring)
  have hK₀_le : K₀ / ‖k‖ ^ 2 * Real.exp |k.im| ≤ K₀ / ‖k‖ * Real.exp |k.im| := by
    gcongr; exact le_self_pow₀ hk (by norm_num)
  have hsplit : -charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) - Complex.cos k =
      (-charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ (k ^ 2) -
        (Complex.cos k + (((ODE.sturmHalfInt q 1 - h : ℝ) : ℂ) * Complex.sin k +
          (γ₀ : ℂ) * Complex.sin (k * (1 - ξ₀))) / k)) +
      (((ODE.sturmHalfInt q 1 - h : ℝ) : ℂ) * Complex.sin k +
        (γ₀ : ℂ) * Complex.sin (k * (1 - ξ₀))) / k := by ring
  rw [hsplit]
  calc ‖_‖ ≤ K₀ / ‖k‖ * Real.exp |k.im| +
          (|ODE.sturmHalfInt q 1 - h| + |γ₀|) / ‖k‖ * Real.exp |k.im| :=
        (norm_add_le _ _).trans (add_le_add ((hbd k hk).trans hK₀_le) h1)
    _ = (K₀ + |ODE.sturmHalfInt q 1 - h| + |γ₀|) / ‖k‖ * Real.exp |k.im| := by ring

end CharFunAsymptotics

/-! ### Rouché Ball Zero Counting and Real Simple Root Localization -/

section RoucheAndSchwarz

private lemma analyticOrderNatAt_neg {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hne : ∃ z, f z ≠ 0) (w : ℂ) :
    analyticOrderNatAt (fun z ↦ -f z) w = analyticOrderNatAt f w := by
  obtain ⟨z₀, hz₀⟩ := hne
  have h1 : analyticOrderAt (fun _ : ℂ ↦ (-1 : ℂ)) w ≠ ⊤ := by
    rw [analyticAt_const.analyticOrderAt_eq_zero.mpr (by norm_num)]
    exact ENat.zero_ne_top
  have h2 : analyticOrderAt f w ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial
      (by rw [(hf z₀ trivial).analyticOrderAt_eq_zero.mpr hz₀]; exact ENat.zero_ne_top)
  have hord := analyticOrderNatAt_mul (𝕜 := ℂ)
    (analyticAt_const (v := (-1 : ℂ))) (hf w trivial) h1 h2
  have h0 : analyticOrderNatAt (fun _ : ℂ ↦ (-1 : ℂ)) w = 0 := by
    simp [analyticOrderNatAt,
      analyticAt_const.analyticOrderAt_eq_zero.mpr (by norm_num : (-1 : ℂ) ≠ 0)]
  have hfun : (fun z ↦ -f z) = (fun _ : ℂ ↦ (-1 : ℂ)) * f := funext fun _ ↦ (neg_one_mul _).symm
  rw [hfun, hord, h0, zero_add]

private lemma norm_ge_of_mem_frontier_square {R : ℝ} (hR : 0 ≤ R) {z : ℂ}
    (hz : z ∈ frontier (Complex.Rectangle (-R - R * Complex.I) (R + R * Complex.I))) :
    R ≤ ‖z‖ := by
  rw [Complex.frontier_rectangle] at hz
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.add_re,
    add_zero, Complex.sub_im, Complex.neg_im, neg_zero, Complex.mul_im, Complex.add_im,
    zero_add, mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
  · have : R = |z.im| := by rw [him, zero_sub, abs_neg, abs_of_nonneg hR]
    exact this.trans_le (Complex.abs_im_le_norm z)
  · have : R = |z.im| := by rw [him, abs_of_nonneg hR]
    exact this.trans_le (Complex.abs_im_le_norm z)
  · have : R = |z.re| := by rw [hre, abs_neg, abs_of_nonneg hR]
    exact this.trans_le (Complex.abs_re_le_norm z)
  · have : R = |z.re| := by rw [hre, abs_of_nonneg hR]
    exact this.trans_le (Complex.abs_re_le_norm z)

private lemma small_square_subset_ball {c ε : ℝ} {z : ℂ}
    (hz : z ∈ Ioo (c - ε / 2) (c + ε / 2) ×ℂ Ioo (-(ε / 2)) (ε / 2)) :
    z ∈ ball (c : ℂ) ε := by
  rw [mem_ball, Complex.dist_eq]
  have h1 : |z.re - c| < ε / 2 := abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have h2 : |z.im| < ε / 2 := abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  calc ‖z - (c : ℂ)‖ ≤ |(z - (c : ℂ)).re| + |(z - (c : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re - c| + |z.im| := by simp
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma dist_ge_of_mem_ball_not_square {c ε : ℝ} {z : ℂ}
    (hz_not : z ∉ Ioo (c - ε / 2) (c + ε / 2) ×ℂ Ioo (-(ε / 2)) (ε / 2)) :
    ε / 2 ≤ ‖z - (c : ℂ)‖ := by
  by_contra hlt; push Not at hlt
  apply hz_not
  have hre : |z.re - c| < ε / 2 := by
    have := (Complex.abs_re_le_norm (z - (c : ℂ))).trans_lt hlt
    simpa using this
  have him : |z.im| < ε / 2 := by
    have := (Complex.abs_im_le_norm (z - (c : ℂ))).trans_lt hlt
    simpa using this
  exact ⟨⟨by linarith [(abs_lt.1 hre).1], by linarith [(abs_lt.1 hre).2]⟩,
    ⟨by linarith [(abs_lt.1 him).1], by linarith [(abs_lt.1 him).2]⟩⟩

private lemma dist_frontier_small_square_bounds {c s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ frontier (Complex.Rectangle ((c - s : ℝ) - s * Complex.I)
      ((c + s : ℝ) + s * Complex.I))) :
    s ≤ ‖z - (c : ℂ)‖ ∧ ‖z - (c : ℂ)‖ ≤ 2 * s := by
  rw [Complex.frontier_rectangle] at hz
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_re,
    Complex.sub_im, Complex.mul_im, zero_add, Complex.add_im,
    mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hz
  have hre_le : |z.re - c| ≤ s := by
    rcases hz with ⟨hre, _⟩ | ⟨hre | hre, _⟩
    · rcases mem_uIcc.1 hre with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  have him_le : |z.im| ≤ s := by
    rcases hz with ⟨_, him | him⟩ | ⟨_, him⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · rcases mem_uIcc.1 him with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
  have hlb : s ≤ ‖z - (c : ℂ)‖ := by
    have h1 : |z.re - c| ≤ ‖z - (c : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z - (c : ℂ))
    have h2 : |z.im| ≤ ‖z - (c : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (z - (c : ℂ))
    rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
    · exact (by simp [him, abs_of_pos hs] : s = |z.im|).trans_le h2
    · exact (by simp [him, abs_of_pos hs] : s = |z.im|).trans_le h2
    · exact (by simp [hre, abs_of_pos hs] : s = |z.re - c|).trans_le h1
    · exact (by simp [hre, abs_of_pos hs] : s = |z.re - c|).trans_le h1
  refine ⟨hlb, ?_⟩
  calc ‖z - (c : ℂ)‖ ≤ |(z - (c : ℂ)).re| + |(z - (c : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re - c| + |z.im| := by simp
    _ ≤ s + s := add_le_add hre_le him_le
    _ = 2 * s := by ring

/-- Annular Rouché counting for Case (i) (`f z = z * sin z`, `r N = (N + 1 / 2) * π`, `c₀ = 1`):
whenever `‖Δ (z ^ 2) - z * sin z‖ ≤ K * exp |z.im|` for `1 ≤ ‖z‖`, for all sufficiently large
`N`, `Δ` has `N + 1` zeros (counted with multiplicity) in `Metric.ball 0 (r N ^ 2)`. -/
theorem rouche_charFun_ball_count_mul_sin {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖Δ (z ^ 2) - z * Complex.sin z‖ ≤ K * Real.exp |z.im|) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∑ᶠ w ∈ ball (0 : ℂ) ((((N : ℝ) + 1 / 2) * π) ^ 2), analyticOrderNatAt Δ w) = N + 1 := by
  obtain ⟨c, hc_pos, hsin_c⟩ :=
    Complex.exists_pos_mul_exp_le_norm_sin_of_dist (by norm_num : (0 : ℝ) < 1 / 4)
  let N₀ : ℕ := max (Nat.ceil ((4 * K + 1) / π) + 1) (Nat.ceil ((K / c + 1) / π) + 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let R : ℝ := ((N : ℝ) + 1 / 2) * π
  have hR_ge : (4 * K + 1) ≤ R := by
    have hle : Nat.ceil ((4 * K + 1) / π) + 1 ≤ N := (le_max_left _ _).trans hN
    have h1 : (4 * K + 1) / π ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hle)
    have h2 : (4 * K + 1) ≤ (N : ℝ) * π := (div_le_iff₀ Real.pi_pos).1 h1
    dsimp only [R]; nlinarith [Real.pi_pos]
  have hR_ge_c : K / c + 1 ≤ R := by
    have hle : Nat.ceil ((K / c + 1) / π) + 1 ≤ N := (le_max_right _ _).trans hN
    have h1 : (K / c + 1) / π ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hle)
    have h2 : K / c + 1 ≤ (N : ℝ) * π := (div_le_iff₀ Real.pi_pos).1 h1
    dsimp only [R]; nlinarith [Real.pi_pos]
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  let f : ℂ → ℂ := fun z ↦ z * Complex.sin z
  let g : ℂ → ℂ := fun z ↦ Δ (z ^ 2) - f z
  have hf : AnalyticOnNhd ℂ f univ := analyticOnNhd_id.mul Complex.analyticOnNhd_sin
  have hΔsq : AnalyticOnNhd ℂ (fun z ↦ Δ (z ^ 2)) univ :=
    hΔ.comp (analyticOnNhd_id.pow 2) (fun _ _ ↦ trivial)
  have hg : AnalyticOnNhd ℂ g univ := hΔsq.sub hf
  let a : ℂ := -R - R * Complex.I
  let b : ℂ := R + R * Complex.I
  have hare : a.re < b.re := by simp [a, b]; linarith
  have haim : a.im < b.im := by simp [a, b]; linarith
  have hfront : ∀ z ∈ frontier (Complex.Rectangle a b), ‖g z‖ < ‖f z‖ := by
    intro z hz
    have hR_norm : R ≤ ‖z‖ := norm_ge_of_mem_frontier_square hR_pos.le hz
    have hsin := Complex.quarter_exp_le_norm_sin_frontier_rect (N := N) (R := R) rfl hz
    have hf_lb : (R / 4) * Real.exp |z.im| ≤ ‖f z‖ := by
      rw [show f z = z * Complex.sin z from rfl, norm_mul]
      calc (R / 4) * Real.exp |z.im| = R * ((1 / 4 : ℝ) * Real.exp |z.im|) := by ring
        _ ≤ ‖z‖ * ‖Complex.sin z‖ := mul_le_mul hR_norm hsin (by positivity) (norm_nonneg z)
    have hg_ub : ‖g z‖ ≤ K * Real.exp |z.im| := hbd z (hR1.trans hR_norm)
    have hlt : K * Real.exp |z.im| < (R / 4) * Real.exp |z.im| := by gcongr; linarith
    exact hg_ub.trans_lt (hlt.trans_le hf_lb)
  have hrouche := Complex.rouche_add_rectangle hf hg hare haim hfront
  have hfg_eq : (fun w ↦ f w + g w) = fun w ↦ Δ (w ^ 2) := by
    ext w; dsimp only [g, f]; ring
  rw [hfg_eq] at hrouche
  have hsin_cnt := Complex.finsum_analyticOrderNatAt_mul_sin_rect (N := N) (R := R) rfl
  have hare_eq : a.re = -R := by simp [a]
  have hbre_eq : b.re = R := by simp [b]
  have haim_eq : a.im = -R := by simp [a]
  have hbim_eq : b.im = R := by simp [b]
  rw [hare_eq, hbre_eq, haim_eq, hbim_eq] at hrouche
  have hsub_ball : ∀ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, Δ (k ^ 2) = 0 → k ∈ ball (0 : ℂ) R := by
    intro k hk_rect hk0
    by_contra hk_not
    rw [mem_ball_zero_iff, not_lt] at hk_not
    have hk1 : 1 ≤ ‖k‖ := hR1.trans hk_not
    have hdist : ∀ m : ℤ, (1 / 4 : ℝ) ≤ ‖k - (m : ℂ) * π‖ := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Int.cast_zero, zero_mul, sub_zero]
        exact (by linarith : (1 / 4 : ℝ) ≤ R).trans hk_not
      · by_cases hbig : (N : ℤ) + 1 ≤ m ∨ m ≤ -(N : ℤ) - 1
        · have hm_big : ((N : ℝ) + 1) * π ≤ |(m : ℝ) * π| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
            refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
            rcases hbig with hm_ge | hm_le
            · have hm_cast : (N : ℝ) + 1 ≤ m := by exact_mod_cast hm_ge
              exact hm_cast.trans (le_abs_self _)
            · have hm_cast : (m : ℝ) ≤ -(N : ℝ) - 1 := by
                have h' : (m : ℝ) ≤ (-(N : ℤ) - 1 : ℤ) := Int.cast_le.2 hm_le
                simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at h'
                exact h'
              exact (by linarith : (N : ℝ) + 1 ≤ -(m : ℝ)).trans (neg_le_abs _)
          have hre_k : |k.re| < ((N : ℝ) + 1 / 2) * π := abs_lt.2 hk_rect.1
          have hre_m : ((m : ℂ) * π).re = (m : ℝ) * π := by
            rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
          have htri := abs_sub_abs_le_abs_sub ((m : ℝ) * π) k.re
          rw [abs_sub_comm] at htri
          have h1 : (π / 2 : ℝ) ≤ |k.re - (m : ℝ) * π| := by linarith [Real.pi_pos]
          calc (1 / 4 : ℝ) ≤ π / 2 := by linarith [Real.two_le_pi]
            _ ≤ |k.re - ((m : ℂ) * π).re| := by rw [hre_m]; exact h1
            _ = |(k - (m : ℂ) * π).re| := by simp
            _ ≤ ‖k - (m : ℂ) * π‖ := Complex.abs_re_le_norm _
        · push Not at hbig
          have hm_le_N : |(m : ℝ)| ≤ N := abs_le.2
            ⟨by exact_mod_cast (by omega : -(N : ℤ) ≤ m),
             by exact_mod_cast (by omega : m ≤ N)⟩
          have hnorm_m : ‖(m : ℂ) * π‖ ≤ R - π / 2 := by
            rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
            dsimp only [R]; nlinarith [Real.pi_pos]
          calc (1 / 4 : ℝ) ≤ π / 2 := by linarith [Real.two_le_pi]
            _ ≤ ‖k‖ - ‖(m : ℂ) * π‖ := by linarith
            _ ≤ ‖k - (m : ℂ) * π‖ := norm_sub_norm_le _ _
    have hf_lb : (R * c) * Real.exp |k.im| ≤ ‖f k‖ := by
      rw [show f k = k * Complex.sin k from rfl, norm_mul]
      calc (R * c) * Real.exp |k.im| = R * (c * Real.exp |k.im|) := by ring
        _ ≤ ‖k‖ * ‖Complex.sin k‖ :=
            mul_le_mul hk_not (hsin_c k hdist) (by positivity) (norm_nonneg k)
    have hg_ub : ‖g k‖ ≤ K * Real.exp |k.im| := hbd k hk1
    have hKc : K < R * c := by
      have hK_lt : K / c < R := by linarith
      exact (div_lt_iff₀ hc_pos).1 hK_lt
    have hne_z : ‖g k‖ < ‖f k‖ := hg_ub.trans_lt ((by gcongr : K * Real.exp |k.im| <
      (R * c) * Real.exp |k.im|).trans_le hf_lb)
    have hcontr : ‖g k‖ = ‖f k‖ := by
      dsimp only [g]; rw [hk0, zero_sub, norm_neg]
    exact hne_z.ne hcontr
  have hsq_ball :=
    Complex.finsum_analyticOrderNatAt_comp_sq_square_eq_two_mul_ball hΔ hR_pos.le hsub_ball
  rw [← hrouche, hsin_cnt] at hsq_ball
  change (∑ᶠ w ∈ ball (0 : ℂ) (R ^ 2), analyticOrderNatAt Δ w) = N + 1
  omega

/-- Annular Rouché counting for Case (ii) (`f z = cos z`, `r N = N * π`, `c₀ = 0`):
whenever `‖Δ (z ^ 2) - cos z‖ ≤ K / ‖z‖ * exp |z.im|` for `1 ≤ ‖z‖`, for all sufficiently large
`N`, `Δ` has `N` zeros (counted with multiplicity) in `Metric.ball 0 (r N ^ 2)`. -/
theorem rouche_charFun_ball_count_cos {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖Δ (z ^ 2) - Complex.cos z‖ ≤ K / ‖z‖ * Real.exp |z.im|) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      (∑ᶠ w ∈ ball (0 : ℂ) (((N : ℝ) * π) ^ 2), analyticOrderNatAt Δ w) = N := by
  obtain ⟨c, hc_pos, hcos_c⟩ :=
    Complex.exists_pos_mul_exp_le_norm_cos_of_dist (by norm_num : (0 : ℝ) < 1 / 4)
  let N₀ : ℕ := max 1 (max (Nat.ceil ((4 * K + 1) / π) + 1) (Nat.ceil ((K / c + 1) / π) + 1))
  refine ⟨N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  let R : ℝ := (N : ℝ) * π
  have hR_ge : 4 * K + 1 ≤ R := by
    have hle : Nat.ceil ((4 * K + 1) / π) + 1 ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have h1 : (4 * K + 1) / π ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hle)
    exact (div_le_iff₀ Real.pi_pos).1 h1
  have hR_ge_c : K / c + 1 ≤ R := by
    have hle : Nat.ceil ((K / c + 1) / π) + 1 ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have h1 : (K / c + 1) / π ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hle)
    exact (div_le_iff₀ Real.pi_pos).1 h1
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  let f : ℂ → ℂ := Complex.cos
  let g : ℂ → ℂ := fun z ↦ Δ (z ^ 2) - f z
  have hf : AnalyticOnNhd ℂ f univ := Complex.analyticOnNhd_cos
  have hΔsq : AnalyticOnNhd ℂ (fun z ↦ Δ (z ^ 2)) univ :=
    hΔ.comp (analyticOnNhd_id.pow 2) (fun _ _ ↦ trivial)
  have hg : AnalyticOnNhd ℂ g univ := hΔsq.sub hf
  let a : ℂ := -R - R * Complex.I
  let b : ℂ := R + R * Complex.I
  have hare : a.re < b.re := by simp [a, b]; linarith
  have haim : a.im < b.im := by simp [a, b]; linarith
  have hfront : ∀ z ∈ frontier (Complex.Rectangle a b), ‖g z‖ < ‖f z‖ := by
    intro z hz
    have hR_norm : R ≤ ‖z‖ := norm_ge_of_mem_frontier_square hR_pos.le hz
    have hcos := Complex.quarter_exp_le_norm_cos_frontier_rect (N := N) hN1 (R := R) rfl hz
    have hg_ub : ‖g z‖ ≤ K / R * Real.exp |z.im| :=
      (hbd z (hR1.trans hR_norm)).trans (by gcongr)
    have hKR : K / R < 1 / 4 := (div_lt_iff₀ hR_pos).2 (by linarith)
    exact hg_ub.trans_lt ((by gcongr : K / R * Real.exp |z.im| <
      (1 / 4 : ℝ) * Real.exp |z.im|).trans_le hcos)
  have hrouche := Complex.rouche_add_rectangle hf hg hare haim hfront
  have hfg_eq : (fun w ↦ f w + g w) = fun w ↦ Δ (w ^ 2) := by
    ext w; dsimp only [g, f]; ring
  rw [hfg_eq] at hrouche
  have hcos_cnt := Complex.finsum_analyticOrderNatAt_cos_rect (N := N) (R := R) rfl
  have hare_eq : a.re = -R := by simp [a]
  have hbre_eq : b.re = R := by simp [b]
  have haim_eq : a.im = -R := by simp [a]
  have hbim_eq : b.im = R := by simp [b]
  rw [hare_eq, hbre_eq, haim_eq, hbim_eq] at hrouche
  have hsub_ball : ∀ k ∈ Ioo (-R) R ×ℂ Ioo (-R) R, Δ (k ^ 2) = 0 → k ∈ ball (0 : ℂ) R := by
    intro k hk_rect hk0
    by_contra hk_not
    rw [mem_ball_zero_iff, not_lt] at hk_not
    have hk1 : 1 ≤ ‖k‖ := hR1.trans hk_not
    have hdist : ∀ m : ℤ, (1 / 4 : ℝ) ≤ ‖k - ((m : ℂ) + 1 / 2) * π‖ := fun m ↦ by
      by_cases hbig : (N : ℤ) ≤ m ∨ m ≤ -(N : ℤ) - 1
      · have hm_big : ((N : ℝ) + 1 / 2) * π ≤ |((m : ℝ) + 1 / 2) * π| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
          rcases hbig with hm_ge | hm_le
          · have hm_cast : (N : ℝ) ≤ m := by exact_mod_cast hm_ge
            exact (by linarith : (N : ℝ) + 1 / 2 ≤ m + 1 / 2).trans (le_abs_self _)
          · have hm_cast : (m : ℝ) ≤ -(N : ℝ) - 1 := by
              have h' : (m : ℝ) ≤ (-(N : ℤ) - 1 : ℤ) := Int.cast_le.2 hm_le
              simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at h'
              exact h'
            exact (by linarith : (N : ℝ) + 1 / 2 ≤ -((m : ℝ) + 1 / 2)).trans (neg_le_abs _)
        have hre_k : |k.re| < (N : ℝ) * π := abs_lt.2 hk_rect.1
        have hre_m : (((m : ℂ) + 1 / 2) * π).re = ((m : ℝ) + 1 / 2) * π := by
          have hc : (((m : ℂ) + 1 / 2) * π) = ((((m : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by
            push_cast; ring
          rw [hc, Complex.ofReal_re]
        have htri := abs_sub_abs_le_abs_sub (((m : ℝ) + 1 / 2) * π) k.re
        rw [abs_sub_comm] at htri
        have h1 : (π / 2 : ℝ) ≤ |k.re - ((m : ℝ) + 1 / 2) * π| := by linarith [Real.pi_pos]
        calc (1 / 4 : ℝ) ≤ π / 2 := by linarith [Real.two_le_pi]
          _ ≤ |k.re - (((m : ℂ) + 1 / 2) * π).re| := by rw [hre_m]; exact h1
          _ = |(k - ((m : ℂ) + 1 / 2) * π).re| := by simp
          _ ≤ ‖k - ((m : ℂ) + 1 / 2) * π‖ := Complex.abs_re_le_norm _
      · push Not at hbig
        have hm_loZ : -(N : ℤ) ≤ m := by omega
        have hm_hiZ : m ≤ (N : ℤ) - 1 := by omega
        have hm_lo : -(N : ℝ) ≤ m := by exact_mod_cast hm_loZ
        have hm_hi : (m : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast hm_hiZ
        have hm_abs : |((m : ℝ) + 1 / 2)| ≤ (N : ℝ) - 1 / 2 :=
          abs_le.2 ⟨by linarith, by linarith⟩
        have hnorm_m : ‖((m : ℂ) + 1 / 2) * π‖ ≤ R - π / 2 := by
          have hc : (((m : ℂ) + 1 / 2) * π) = ((((m : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by
            push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
          dsimp only [R]; nlinarith [Real.pi_pos]
        calc (1 / 4 : ℝ) ≤ π / 2 := by linarith [Real.two_le_pi]
          _ ≤ ‖k‖ - ‖((m : ℂ) + 1 / 2) * π‖ := by linarith
          _ ≤ ‖k - ((m : ℂ) + 1 / 2) * π‖ := norm_sub_norm_le _ _
    have hf_lb : c * Real.exp |k.im| ≤ ‖f k‖ := hcos_c k hdist
    have hg_ub : ‖g k‖ ≤ K / R * Real.exp |k.im| := (hbd k hk1).trans (by gcongr)
    have hK_lt : K / c < R := by linarith
    have hKRc : K < R * c := (div_lt_iff₀ hc_pos).1 hK_lt
    have hKR : K / R < c := (div_lt_iff₀ hR_pos).2 (by linarith)
    have hne_z : ‖g k‖ < ‖f k‖ := hg_ub.trans_lt ((by gcongr : K / R * Real.exp |k.im| <
      c * Real.exp |k.im|).trans_le hf_lb)
    have hcontr : ‖g k‖ = ‖f k‖ := by
      dsimp only [g]; rw [hk0, zero_sub, norm_neg]
    exact hne_z.ne hcontr
  have hsq_ball :=
    Complex.finsum_analyticOrderNatAt_comp_sq_square_eq_two_mul_ball hΔ hR_pos.le hsub_ball
  rw [← hrouche, hcos_cnt] at hsq_ball
  change (∑ᶠ w ∈ ball (0 : ℂ) (R ^ 2), analyticOrderNatAt Δ w) = N
  omega

/-- Annular Rouché counting for Case (iii) (`-Δ(z ^ 2) ≈ cos z`, `r N = N * π`, `c₀ = 0`). -/
theorem rouche_charFun_ball_count_neg_cos {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖-Δ (z ^ 2) - Complex.cos z‖ ≤ K / ‖z‖ * Real.exp |z.im|) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      (∑ᶠ w ∈ ball (0 : ℂ) (((N : ℝ) * π) ^ 2), analyticOrderNatAt Δ w) = N := by
  have hneg : AnalyticOnNhd ℂ (fun w ↦ -Δ w) univ := hΔ.neg
  obtain ⟨N₀, hN₀1, hcnt⟩ := rouche_charFun_ball_count_cos hneg hK hbd
  have hne : ∃ w : ℂ, Δ w ≠ 0 := by
    let M : ℕ := max 1 (Nat.ceil (K / π + 1) + 1)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) * π := by
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast le_max_left 1 _
      nlinarith [Real.two_le_pi]
    have hM_pos : 0 < (M : ℝ) * π := by linarith
    have hKM : K / ((M : ℝ) * π) < 1 := by
      have hM_ge : Nat.ceil (K / π + 1) + 1 ≤ M := le_max_right 1 _
      have hceil : K / π + 1 ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hM_ge)
      have hK_div : K / π < (M : ℝ) := by linarith
      have hK_lt : K < (M : ℝ) * π := (div_lt_iff₀ Real.pi_pos).1 hK_div
      exact (div_lt_one hM_pos).2 hK_lt
    let z : ℂ := ((M : ℝ) * π : ℝ)
    have hz1 : 1 ≤ ‖z‖ := by
      simpa only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos] using hM1
    have hbound := hbd z hz1
    have hcos_z : ‖Complex.cos z‖ = 1 := by
      have hc : Complex.cos z = ((Real.cos ((M : ℝ) * π) : ℝ) : ℂ) := by
        simp [z, Complex.ofReal_cos]
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
      simpa using Real.abs_cos_int_mul_pi (M : ℤ)
    have hnorm_z : ‖z‖ = (M : ℝ) * π := by
      simp [z, Complex.norm_real, Real.norm_eq_abs]
    have him_z : |z.im| = 0 := by simp [z]
    rw [hnorm_z, him_z, Real.exp_zero, mul_one] at hbound
    refine ⟨z ^ 2, fun h0 ↦ ?_⟩
    rw [h0, neg_zero, zero_sub, norm_neg, hcos_z] at hbound
    linarith
  refine ⟨N₀, hN₀1, fun N hN ↦ ?_⟩
  have hcongr : (∑ᶠ w ∈ ball (0 : ℂ) (((N : ℝ) * π) ^ 2), analyticOrderNatAt (fun z ↦ -Δ z) w) =
      ∑ᶠ w ∈ ball (0 : ℂ) (((N : ℝ) * π) ^ 2), analyticOrderNatAt Δ w :=
    finsum_mem_congr rfl fun w _ ↦ analyticOrderNatAt_neg hΔ hne w
  rw [← hcongr]
  exact hcnt N hN

/-- **Simple real eigenvalue localization (Case (i))**: under
`‖Δ(z ^ 2) - z * sin z‖ ≤ K * exp |z.im|` and conjugation symmetry `Δ (star z) = star (Δ z)`,
for all sufficiently large `n` there is a unique zero of `z ↦ Δ (z ^ 2)` in
`Metric.ball (n * π : ℂ) ε`, and it is real, simple, and in
`((n : ℝ) * π - ε, (n : ℝ) * π + ε)`. -/
theorem exists_unique_real_root_sq_near_sin {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    (hconj : ∀ z : ℂ, Δ (star z) = star (Δ z)) {K : ℝ}
    (hbd : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖Δ (z ^ 2) - z * Complex.sin z‖ ≤ K * Real.exp |z.im|)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      ∃ k : ℝ, k ∈ Ioo ((n : ℝ) * π - ε) ((n : ℝ) * π + ε) ∧
        Δ ((k : ℂ) ^ 2) = 0 ∧
        (∀ w ∈ ball (((n : ℝ) * π : ℝ) : ℂ) ε, Δ (w ^ 2) = 0 → w = (k : ℂ)) ∧
        analyticOrderNatAt Δ ((k : ℂ) ^ 2) = 1 := by
  let s : ℝ := ε / 2
  have hs_pos : 0 < s := half_pos hε
  obtain ⟨c₁, hc₁_pos, hsin_c⟩ := Complex.exists_pos_mul_exp_le_norm_sin_of_dist hs_pos
  let N₀ : ℕ := max 1 (Nat.ceil ((K / c₁ + 1) / π) + 1)
  refine ⟨N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  let c : ℝ := (n : ℝ) * π
  have hc_ge : 2 ≤ c := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    dsimp only [c]; nlinarith [Real.two_le_pi]
  have hc_big : K / c₁ + 1 ≤ c := by
    have hle : Nat.ceil ((K / c₁ + 1) / π) + 1 ≤ n := (le_max_right _ _).trans hn
    have h1 : (K / c₁ + 1) / π ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hle)
    exact (div_le_iff₀ Real.pi_pos).1 h1
  let F : ℂ → ℂ := fun w ↦ Δ (w ^ 2)
  let f : ℂ → ℂ := fun w ↦ w * Complex.sin w
  let g : ℂ → ℂ := fun w ↦ F w - f w
  have hF : AnalyticOnNhd ℂ F univ :=
    hΔ.comp (analyticOnNhd_id.pow 2) (fun _ _ ↦ trivial)
  have hf : AnalyticOnNhd ℂ f univ := analyticOnNhd_id.mul Complex.analyticOnNhd_sin
  have hg : AnalyticOnNhd ℂ g univ := hF.sub hf
  have hstrict : ∀ z : ℂ, s ≤ ‖z - (c : ℂ)‖ → ‖z - (c : ℂ)‖ ≤ 1 / 4 → ‖g z‖ < ‖f z‖ := by
    intro z hzs hz4
    have hz1 : 1 ≤ ‖z‖ := by
      have hc_norm : ‖(c : ℂ)‖ = c := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ c)]
      have hsub := norm_sub_norm_le (c : ℂ) z
      rw [norm_sub_rev, hc_norm] at hsub
      linarith
    have hnorm_ge_c : c - 1 / 4 ≤ ‖z‖ := by
      have hc_norm : ‖(c : ℂ)‖ = c := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ c)]
      have hsub := norm_sub_norm_le (c : ℂ) z
      rw [norm_sub_rev, hc_norm] at hsub
      linarith
    have hdist : ∀ m : ℤ, s ≤ ‖z - (m : ℂ) * π‖ := fun m ↦ by
      by_cases hmn : m = (n : ℤ)
      · subst hmn
        simpa [c, Complex.ofReal_mul] using hzs
      · have hdiff_re : |z.re - c| ≤ 1 / 4 :=
          le_trans (by simpa using Complex.abs_re_le_norm (z - (c : ℂ))) hz4
        have hmn_ge : (1 : ℝ) ≤ |(m : ℝ) - n| := by
          have hne : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.2 hmn
          exact_mod_cast Int.one_le_abs hne
        have hpi_gap : π ≤ |((m : ℝ) * π - c)| := by
          rw [show (m : ℝ) * π - c = ((m : ℝ) - n) * π by dsimp only [c]; ring,
            abs_mul, abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        have hre_m : ((m : ℂ) * π).re = (m : ℝ) * π := by
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hgap : π - 1 / 4 ≤ |z.re - (m : ℝ) * π| := by
          have htri := abs_sub_abs_le_abs_sub ((m : ℝ) * π - c) (z.re - c)
          have heq : (m : ℝ) * π - c - (z.re - c) = -(z.re - (m : ℝ) * π) := by ring
          rw [heq, abs_neg] at htri
          linarith
        calc s ≤ 1 / 4 := by dsimp only [s]; linarith
          _ ≤ π - 1 / 4 := by linarith [Real.two_le_pi]
          _ ≤ |z.re - ((m : ℂ) * π).re| := by rw [hre_m]; exact hgap
          _ = |(z - (m : ℂ) * π).re| := by simp
          _ ≤ ‖z - (m : ℂ) * π‖ := Complex.abs_re_le_norm _
    have hf_lb : ((c - 1 / 4) * c₁) * Real.exp |z.im| ≤ ‖f z‖ := by
      rw [show f z = z * Complex.sin z from rfl, norm_mul]
      calc ((c - 1 / 4) * c₁) * Real.exp |z.im| = (c - 1 / 4) * (c₁ * Real.exp |z.im|) := by ring
        _ ≤ ‖z‖ * ‖Complex.sin z‖ :=
            mul_le_mul hnorm_ge_c (hsin_c z hdist) (by positivity) (norm_nonneg z)
    have hg_ub : ‖g z‖ ≤ K * Real.exp |z.im| := hbd z hz1
    have hK_lt : K < (c - 1 / 4) * c₁ := (div_lt_iff₀ hc₁_pos).1 (by linarith)
    exact hg_ub.trans_lt ((by gcongr : K * Real.exp |z.im| <
      ((c - 1 / 4) * c₁) * Real.exp |z.im|).trans_le hf_lb)
  let a : ℂ := ((c - s : ℝ) - s * Complex.I)
  let b : ℂ := ((c + s : ℝ) + s * Complex.I)
  have hare : a.re < b.re := by simp [a, b]; linarith
  have haim : a.im < b.im := by simp [a, b]; linarith
  have hfront : ∀ z ∈ frontier (Complex.Rectangle a b), ‖g z‖ < ‖f z‖ := fun z hz ↦ by
    have hd := dist_frontier_small_square_bounds hs_pos hz
    exact hstrict z hd.1 (hd.2.trans (by dsimp only [s]; linarith))
  have hrouche := Complex.rouche_add_rectangle hf hg hare haim hfront
  have hfg_eq : (fun w ↦ f w + g w) = F := by ext w; dsimp only [g, f]; ring
  rw [hfg_eq] at hrouche
  have hare_eq : a.re = c - s := by simp [a]
  have hbre_eq : b.re = c + s := by simp [b]
  have haim_eq : a.im = -s := by simp [a]
  have hbim_eq : b.im = s := by simp [b]
  rw [hare_eq, hbre_eq, haim_eq, hbim_eq] at hrouche
  have hf_cnt : (∑ᶠ w ∈ Ioo (c - s) (c + s) ×ℂ Ioo (-s) s, analyticOrderNatAt f w) = 1 := by
    have hmem_c : (c : ℂ) ∈ Ioo (c - s) (c + s) ×ℂ Ioo (-s) s := by
      simp [Complex.mem_reProdIm, hs_pos]
    have hsup : ((Ioo (c - s) (c + s) ×ℂ Ioo (-s) s) ∩
        Function.support (analyticOrderNatAt f)) ⊆ ({(c : ℂ)} : Set ℂ) := by
      intro w ⟨hw_sq, hw_sup⟩
      have hfw : f w = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hw_sup
      have hw_ne : w ≠ 0 := by
        intro hw0
        have h0_mem : (0 : ℝ) ∈ Ioo (c - s) (c + s) := by simpa [hw0] using hw_sq.1
        have hcs : 0 < c - s := by dsimp only [s]; linarith
        linarith [h0_mem.1]
      have hsin0 : Complex.sin w = 0 := (mul_eq_zero.1 hfw).resolve_left hw_ne
      obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.1 hsin0
      have hm_eq : m = (n : ℤ) := by
        by_contra hne
        have hmn_ge : (1 : ℝ) ≤ |(m : ℝ) - n| :=
          by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
        have hre_m : w.re = (m : ℝ) * π := by
          rw [hm, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hre_w : |w.re - c| < s := abs_lt.2 ⟨by linarith [hw_sq.1.1], by linarith [hw_sq.1.2]⟩
        have hgap : π ≤ |w.re - c| := by
          rw [hre_m, show (m : ℝ) * π - c = ((m : ℝ) - n) * π by dsimp only [c]; ring,
            abs_mul, abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        have : s ≤ 1 / 8 := by dsimp only [s]; linarith
        linarith [Real.two_le_pi]
      rw [mem_singleton_iff, hm, hm_eq]
      simp [c, Complex.ofReal_mul]
    rw [finsum_mem_eq_sum_of_subset (analyticOrderNatAt f)
      (by simpa only [Finset.coe_singleton] using hsup :
        (Ioo (c - s) (c + s) ×ℂ Ioo (-s) s) ∩ Function.support (analyticOrderNatAt f) ⊆
          (({(c : ℂ)} : Finset ℂ) : Set ℂ))
      (by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hmem_c),
      Finset.sum_singleton]
    have hs0 : Complex.sin (c : ℂ) = 0 := by
      rw [show (c : ℂ) = (((n : ℝ) * π : ℝ) : ℂ) from rfl, ← Complex.ofReal_sin,
        Real.sin_nat_mul_pi, Complex.ofReal_zero]
    have hf0 : f (c : ℂ) = 0 := by dsimp only [f]; rw [hs0, mul_zero]
    have hderiv_f : deriv f (c : ℂ) ≠ 0 := by
      have hd : HasDerivAt f (Complex.sin (c : ℂ) + (c : ℂ) * Complex.cos (c : ℂ)) (c : ℂ) := by
        exact ((hasDerivAt_id (c : ℂ)).fun_mul (Complex.hasDerivAt_sin (c : ℂ))).congr_deriv
          (by dsimp only [id]; ring)
      rw [hd.deriv]
      have hc0 : Complex.cos (c : ℂ) ≠ 0 := by
        rw [show (c : ℂ) = (((n : ℝ) * π : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos,
          Real.cos_nat_mul_pi]
        norm_cast; exact pow_ne_zero n (by norm_num)
      rw [hs0, zero_add]
      exact mul_ne_zero (by exact_mod_cast (by linarith : c ≠ 0)) hc0
    have hord := (hf (c : ℂ) trivial).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf0 hderiv_f
    rw [analyticOrderNatAt, hord]; rfl
  have hball_eq_sq : (∑ᶠ k ∈ ball (c : ℂ) ε, analyticOrderNatAt F k) =
      ∑ᶠ k ∈ Ioo (c - s) (c + s) ×ℂ Ioo (-s) s, analyticOrderNatAt F k := by
    have heq : ball (c : ℂ) ε ∩ Function.support (analyticOrderNatAt F) =
        (Ioo (c - s) (c + s) ×ℂ Ioo (-s) s) ∩ Function.support (analyticOrderNatAt F) := by
      ext z
      simp only [mem_inter_iff, Function.mem_support, ne_eq, and_congr_left_iff]
      intro hz_sup
      have hFz : F z = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hz_sup
      refine ⟨fun hz_ball ↦ ?_, fun hz_sq ↦ small_square_subset_ball hz_sq⟩
      by_contra hz_not
      have hd1 : s ≤ ‖z - (c : ℂ)‖ := dist_ge_of_mem_ball_not_square hz_not
      have hd2 : ‖z - (c : ℂ)‖ ≤ 1 / 4 := (Complex.dist_eq z c ▸ mem_ball.1 hz_ball).le.trans hε1
      have hlt := hstrict z hd1 hd2
      have hcontr : ‖g z‖ = ‖f z‖ := by dsimp only [g]; rw [hFz, zero_sub, norm_neg]
      exact hlt.ne hcontr
    rw [← finsum_mem_inter_support, heq, finsum_mem_inter_support]
  have hball_cnt : (∑ᶠ k ∈ ball (c : ℂ) ε, analyticOrderNatAt F k) = 1 :=
    hball_eq_sq.trans (hrouche.symm.trans hf_cnt)
  have hF_conj : ∀ z : ℂ, F (star z) = star (F z) := fun z ↦ by
    dsimp only [F]
    rw [← star_pow, hconj]
  obtain ⟨k₀, hk₀_ball, hk₀_zero, hk₀_uniq, hk₀_im, hk₀_ord, _⟩ :=
    Complex.eq_ofReal_and_analyticOrderNatAt_eq_one_of_conj hF hF_conj c hε hball_cnt
  have hk₀_eq : ((k₀.re : ℝ) : ℂ) = k₀ := Complex.ext rfl hk₀_im.symm
  have hk_ioo : k₀.re ∈ Ioo (c - ε) (c + ε) := by
    have hdist : |k₀.re - c| < ε := by
      have := mem_ball.1 hk₀_ball
      rwa [Complex.dist_eq, ← hk₀_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at this
    exact (abs_lt.1 hdist).elim fun h1 h2 ↦ ⟨by linarith, by linarith⟩
  have hk_ne : ((k₀.re : ℝ) : ℂ) ≠ 0 := by
    have : 0 < k₀.re := by linarith [hk_ioo.1]
    exact Complex.ofReal_ne_zero.2 this.ne'
  refine ⟨k₀.re, hk_ioo, by rwa [hk₀_eq], fun w hw hΔw ↦ (hk₀_uniq w hw hΔw).trans hk₀_eq.symm, ?_⟩
  rw [← Complex.analyticOrderNatAt_comp_sq_of_ne_zero hk_ne, hk₀_eq]
  exact hk₀_ord

/-- **Simple real eigenvalue localization (Case (ii))**: under
`‖Δ(z ^ 2) - cos z‖ ≤ K / ‖z‖ * exp |z.im|` and conjugation symmetry `Δ (star z) = star (Δ z)`,
for all sufficiently large `n` there is a unique zero of `z ↦ Δ (z ^ 2)` in
`Metric.ball ((n + 1 / 2) * π : ℂ) ε`, and it is real, simple, and in
`(((n : ℝ) + 1 / 2) * π - ε, ((n : ℝ) + 1 / 2) * π + ε)`. -/
theorem exists_unique_real_root_sq_near_cos {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    (hconj : ∀ z : ℂ, Δ (star z) = star (Δ z))
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖Δ (z ^ 2) - Complex.cos z‖ ≤ K / ‖z‖ * Real.exp |z.im|)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      ∃ k : ℝ, k ∈ Ioo (((n : ℝ) + 1 / 2) * π - ε) (((n : ℝ) + 1 / 2) * π + ε) ∧
        Δ ((k : ℂ) ^ 2) = 0 ∧
        (∀ w ∈ ball ((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) ε, Δ (w ^ 2) = 0 → w = (k : ℂ)) ∧
        analyticOrderNatAt Δ ((k : ℂ) ^ 2) = 1 := by
  let s : ℝ := ε / 2
  have hs_pos : 0 < s := half_pos hε
  obtain ⟨c₁, hc₁_pos, hcos_c⟩ := Complex.exists_pos_mul_exp_le_norm_cos_of_dist hs_pos
  let N₀ : ℕ := max 1 (Nat.ceil ((K / c₁ + 1) / π) + 1)
  refine ⟨N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  let c : ℝ := ((n : ℝ) + 1 / 2) * π
  have hc_ge : 3 ≤ c := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    dsimp only [c]; nlinarith [Real.two_le_pi]
  have hc_big : K / c₁ + 1 ≤ c := by
    have hle : Nat.ceil ((K / c₁ + 1) / π) + 1 ≤ n := (le_max_right _ _).trans hn
    have h1 : (K / c₁ + 1) / π ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hle)
    have h2 : K / c₁ + 1 ≤ (n : ℝ) * π := (div_le_iff₀ Real.pi_pos).1 h1
    dsimp only [c]; nlinarith [Real.pi_pos]
  let F : ℂ → ℂ := fun w ↦ Δ (w ^ 2)
  let f : ℂ → ℂ := Complex.cos
  let g : ℂ → ℂ := fun w ↦ F w - f w
  have hF : AnalyticOnNhd ℂ F univ :=
    hΔ.comp (analyticOnNhd_id.pow 2) (fun _ _ ↦ trivial)
  have hf : AnalyticOnNhd ℂ f univ := Complex.analyticOnNhd_cos
  have hg : AnalyticOnNhd ℂ g univ := hF.sub hf
  have hstrict : ∀ z : ℂ, s ≤ ‖z - (c : ℂ)‖ → ‖z - (c : ℂ)‖ ≤ 1 / 4 → ‖g z‖ < ‖f z‖ := by
    intro z hzs hz4
    have hc_norm : ‖(c : ℂ)‖ = c := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ c)]
    have hnorm_ge_c : c - 1 / 4 ≤ ‖z‖ := by
      have hsub := norm_sub_norm_le (c : ℂ) z
      rw [norm_sub_rev, hc_norm] at hsub
      linarith
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hdist : ∀ m : ℤ, s ≤ ‖z - ((m : ℂ) + 1 / 2) * π‖ := fun m ↦ by
      by_cases hmn : m = (n : ℤ)
      · rw [hmn]
        have hc_eq : (c : ℂ) = (((n : ℤ) : ℂ) + 1 / 2) * π := by dsimp only [c]; push_cast; ring
        rwa [← hc_eq]
      · have hdiff_re : |z.re - c| ≤ 1 / 4 :=
          le_trans (by simpa using Complex.abs_re_le_norm (z - (c : ℂ))) hz4
        have hmn_ge : (1 : ℝ) ≤ |(m : ℝ) - n| :=
          by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn)
        have hpi_gap : π ≤ |(((m : ℝ) + 1 / 2) * π - c)| := by
          rw [show ((m : ℝ) + 1 / 2) * π - c = ((m : ℝ) - n) * π by dsimp only [c]; ring,
            abs_mul, abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        have hre_m : (((m : ℂ) + 1 / 2) * π).re = ((m : ℝ) + 1 / 2) * π := by
          have hc' : (((m : ℂ) + 1 / 2) * π) = ((((m : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by
            push_cast; ring
          rw [hc', Complex.ofReal_re]
        have hgap : π - 1 / 4 ≤ |z.re - ((m : ℝ) + 1 / 2) * π| := by
          have htri := abs_sub_abs_le_abs_sub (((m : ℝ) + 1 / 2) * π - c) (z.re - c)
          have heq : ((m : ℝ) + 1 / 2) * π - c - (z.re - c) =
              -(z.re - ((m : ℝ) + 1 / 2) * π) := by ring
          rw [heq, abs_neg] at htri
          linarith
        calc s ≤ 1 / 4 := by dsimp only [s]; linarith
          _ ≤ π - 1 / 4 := by linarith [Real.two_le_pi]
          _ ≤ |z.re - (((m : ℂ) + 1 / 2) * π).re| := by rw [hre_m]; exact hgap
          _ = |(z - ((m : ℂ) + 1 / 2) * π).re| := by simp
          _ ≤ ‖z - ((m : ℂ) + 1 / 2) * π‖ := Complex.abs_re_le_norm _
    have hf_lb : c₁ * Real.exp |z.im| ≤ ‖f z‖ := hcos_c z hdist
    have hg_ub : ‖g z‖ ≤ K / (c - 1 / 4) * Real.exp |z.im| :=
      (hbd z hz1).trans (by gcongr; linarith)
    have hK_lt : K / c₁ < c - 1 / 4 := by linarith
    have hKc1 : K < (c - 1 / 4) * c₁ := (div_lt_iff₀ hc₁_pos).1 hK_lt
    have hKc : K / (c - 1 / 4) < c₁ := (div_lt_iff₀ (by linarith)).2 (by linarith)
    exact hg_ub.trans_lt ((by gcongr : K / (c - 1 / 4) * Real.exp |z.im| <
      c₁ * Real.exp |z.im|).trans_le hf_lb)
  let a : ℂ := ((c - s : ℝ) - s * Complex.I)
  let b : ℂ := ((c + s : ℝ) + s * Complex.I)
  have hare : a.re < b.re := by simp [a, b]; linarith
  have haim : a.im < b.im := by simp [a, b]; linarith
  have hfront : ∀ z ∈ frontier (Complex.Rectangle a b), ‖g z‖ < ‖f z‖ := fun z hz ↦ by
    have hd := dist_frontier_small_square_bounds hs_pos hz
    exact hstrict z hd.1 (hd.2.trans (by dsimp only [s]; linarith))
  have hrouche := Complex.rouche_add_rectangle hf hg hare haim hfront
  have hfg_eq : (fun w ↦ f w + g w) = F := by ext w; dsimp only [g, f]; ring
  rw [hfg_eq] at hrouche
  have hare_eq : a.re = c - s := by simp [a]
  have hbre_eq : b.re = c + s := by simp [b]
  have haim_eq : a.im = -s := by simp [a]
  have hbim_eq : b.im = s := by simp [b]
  rw [hare_eq, hbre_eq, haim_eq, hbim_eq] at hrouche
  have hf_cnt : (∑ᶠ w ∈ Ioo (c - s) (c + s) ×ℂ Ioo (-s) s, analyticOrderNatAt f w) = 1 := by
    have hmem_c : (c : ℂ) ∈ Ioo (c - s) (c + s) ×ℂ Ioo (-s) s := by
      simp [Complex.mem_reProdIm, hs_pos]
    have hsup : ((Ioo (c - s) (c + s) ×ℂ Ioo (-s) s) ∩
        Function.support (analyticOrderNatAt f)) ⊆ ({(c : ℂ)} : Set ℂ) := by
      intro w ⟨hw_sq, hw_sup⟩
      have hcos0 : Complex.cos w = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hw_sup
      obtain ⟨m, hm⟩ := Complex.cos_eq_zero_iff.1 hcos0
      have hrew : (2 * (m : ℂ) + 1) * π / 2 = ((m : ℂ) + 1 / 2) * π := by ring
      rw [hrew] at hm
      have hm_eq : m = (n : ℤ) := by
        by_contra hne
        have hmn_ge : (1 : ℝ) ≤ |(m : ℝ) - n| :=
          by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
        have hre_m : w.re = ((m : ℝ) + 1 / 2) * π := by
          have hc' : (((m : ℂ) + 1 / 2) * π) = ((((m : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by
            push_cast; ring
          rw [hm, hc', Complex.ofReal_re]
        have hre_w : |w.re - c| < s := abs_lt.2 ⟨by linarith [hw_sq.1.1], by linarith [hw_sq.1.2]⟩
        have hgap : π ≤ |w.re - c| := by
          rw [hre_m, show ((m : ℝ) + 1 / 2) * π - c = ((m : ℝ) - n) * π by dsimp only [c]; ring,
            abs_mul, abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        have : s ≤ 1 / 8 := by dsimp only [s]; linarith
        linarith [Real.two_le_pi]
      rw [mem_singleton_iff, hm, hm_eq]
      simp [c]
    rw [finsum_mem_eq_sum_of_subset (analyticOrderNatAt f)
      (by simpa only [Finset.coe_singleton] using hsup :
        (Ioo (c - s) (c + s) ×ℂ Ioo (-s) s) ∩ Function.support (analyticOrderNatAt f) ⊆
          (({(c : ℂ)} : Finset ℂ) : Set ℂ))
      (by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hmem_c),
      Finset.sum_singleton]
    have hf0 : f (c : ℂ) = 0 := by
      have hrew : (c : ℂ) = ((n : ℂ) + 1 / 2) * π := by dsimp only [c]; push_cast; ring
      rw [show f (c : ℂ) = Complex.cos (c : ℂ) from rfl, hrew]
      exact Complex.cos_eq_zero_iff.2 ⟨(n : ℤ), by push_cast; ring⟩
    have hderiv_f : deriv f (c : ℂ) ≠ 0 := by
      rw [show f = Complex.cos from rfl, Complex.deriv_cos]
      have hc' : Complex.sin (c : ℂ) = ((Real.sin (((n : ℝ) + 1 / 2) * π) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sin]
      rw [hc', show ((n : ℝ) + 1 / 2) * π = π / 2 + (n : ℝ) * π by ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
      norm_cast; exact neg_ne_zero.2 (pow_ne_zero n (by norm_num))
    have hord := (hf (c : ℂ) trivial).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf0 hderiv_f
    rw [analyticOrderNatAt, hord]; rfl
  have hball_eq_sq : (∑ᶠ k ∈ ball (c : ℂ) ε, analyticOrderNatAt F k) =
      ∑ᶠ k ∈ Ioo (c - s) (c + s) ×ℂ Ioo (-s) s, analyticOrderNatAt F k := by
    have heq : ball (c : ℂ) ε ∩ Function.support (analyticOrderNatAt F) =
        (Ioo (c - s) (c + s) ×ℂ Ioo (-s) s) ∩ Function.support (analyticOrderNatAt F) := by
      ext z
      simp only [mem_inter_iff, Function.mem_support, ne_eq, and_congr_left_iff]
      intro hz_sup
      have hFz : F z = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hz_sup
      refine ⟨fun hz_ball ↦ ?_, fun hz_sq ↦ small_square_subset_ball hz_sq⟩
      by_contra hz_not
      have hd1 : s ≤ ‖z - (c : ℂ)‖ := dist_ge_of_mem_ball_not_square hz_not
      have hd2 : ‖z - (c : ℂ)‖ ≤ 1 / 4 := (Complex.dist_eq z c ▸ mem_ball.1 hz_ball).le.trans hε1
      have hlt := hstrict z hd1 hd2
      have hcontr : ‖g z‖ = ‖f z‖ := by dsimp only [g]; rw [hFz, zero_sub, norm_neg]
      exact hlt.ne hcontr
    rw [← finsum_mem_inter_support, heq, finsum_mem_inter_support]
  have hball_cnt : (∑ᶠ k ∈ ball (c : ℂ) ε, analyticOrderNatAt F k) = 1 :=
    hball_eq_sq.trans (hrouche.symm.trans hf_cnt)
  have hF_conj : ∀ z : ℂ, F (star z) = star (F z) := fun z ↦ by
    dsimp only [F]
    rw [← star_pow, hconj]
  obtain ⟨k₀, hk₀_ball, hk₀_zero, hk₀_uniq, hk₀_im, hk₀_ord, _⟩ :=
    Complex.eq_ofReal_and_analyticOrderNatAt_eq_one_of_conj hF hF_conj c hε hball_cnt
  have hk₀_eq : ((k₀.re : ℝ) : ℂ) = k₀ := Complex.ext rfl hk₀_im.symm
  have hk_ioo : k₀.re ∈ Ioo (c - ε) (c + ε) := by
    have hdist : |k₀.re - c| < ε := by
      have := mem_ball.1 hk₀_ball
      rwa [Complex.dist_eq, ← hk₀_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at this
    exact (abs_lt.1 hdist).elim fun h1 h2 ↦ ⟨by linarith, by linarith⟩
  have hk_ne : ((k₀.re : ℝ) : ℂ) ≠ 0 := by
    have : 0 < k₀.re := by linarith [hk_ioo.1]
    exact Complex.ofReal_ne_zero.2 this.ne'
  refine ⟨k₀.re, hk_ioo, by rwa [hk₀_eq], fun w hw hΔw ↦ (hk₀_uniq w hw hΔw).trans hk₀_eq.symm, ?_⟩
  rw [← Complex.analyticOrderNatAt_comp_sq_of_ne_zero hk_ne, hk₀_eq]
  exact hk₀_ord

/-- **Simple real eigenvalue localization (Case (iii))**: counterpart of
`exists_unique_real_root_sq_near_cos` for `-Δ(z ^ 2) ≈ cos z`. -/
theorem exists_unique_real_root_sq_near_neg_cos {Δ : ℂ → ℂ} (hΔ : AnalyticOnNhd ℂ Δ univ)
    (hconj : ∀ z : ℂ, Δ (star z) = star (Δ z))
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖-Δ (z ^ 2) - Complex.cos z‖ ≤ K / ‖z‖ * Real.exp |z.im|)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      ∃ k : ℝ, k ∈ Ioo (((n : ℝ) + 1 / 2) * π - ε) (((n : ℝ) + 1 / 2) * π + ε) ∧
        Δ ((k : ℂ) ^ 2) = 0 ∧
        (∀ w ∈ ball ((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) ε, Δ (w ^ 2) = 0 → w = (k : ℂ)) ∧
        analyticOrderNatAt Δ ((k : ℂ) ^ 2) = 1 := by
  have hneg : AnalyticOnNhd ℂ (fun w ↦ -Δ w) univ := hΔ.neg
  have hneg_conj : ∀ z : ℂ, (-Δ (star z)) = star (-Δ z) := fun z ↦ by rw [hconj, star_neg]
  obtain ⟨N₀, hN₀1, hres⟩ := exists_unique_real_root_sq_near_cos hneg hneg_conj hK hbd hε hε1
  have hne : ∃ w : ℂ, Δ w ≠ 0 := by
    let M : ℕ := max 1 (Nat.ceil (K / π + 1) + 1)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) * π := by
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast le_max_left 1 _
      nlinarith [Real.two_le_pi]
    have hM_pos : 0 < (M : ℝ) * π := by linarith
    have hKM : K / ((M : ℝ) * π) < 1 := by
      have hM_ge : Nat.ceil (K / π + 1) + 1 ≤ M := le_max_right 1 _
      have hceil : K / π + 1 ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hM_ge)
      have hK_div : K / π < (M : ℝ) := by linarith
      have hK_lt : K < (M : ℝ) * π := (div_lt_iff₀ Real.pi_pos).1 hK_div
      exact (div_lt_one hM_pos).2 hK_lt
    let z : ℂ := ((M : ℝ) * π : ℝ)
    have hz1 : 1 ≤ ‖z‖ := by
      simpa only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos] using hM1
    have hbound := hbd z hz1
    have hcos_z : ‖Complex.cos z‖ = 1 := by
      have hc : Complex.cos z = ((Real.cos ((M : ℝ) * π) : ℝ) : ℂ) := by
        simp [z, Complex.ofReal_cos]
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
      simpa using Real.abs_cos_int_mul_pi (M : ℤ)
    have hnorm_z : ‖z‖ = (M : ℝ) * π := by
      simp [z, Complex.norm_real, Real.norm_eq_abs]
    have him_z : |z.im| = 0 := by simp [z]
    rw [hnorm_z, him_z, Real.exp_zero, mul_one] at hbound
    refine ⟨z ^ 2, fun h0 ↦ ?_⟩
    rw [h0, neg_zero, zero_sub, norm_neg, hcos_z] at hbound
    linarith
  refine ⟨N₀, hN₀1, fun n hn ↦ ?_⟩
  obtain ⟨k, hk_ioo, hk0, huniq, hord⟩ := hres n hn
  refine ⟨k, hk_ioo, neg_eq_zero.1 hk0, fun w hw hΔw ↦ huniq w hw (by simp [hΔw]), ?_⟩
  rwa [← analyticOrderNatAt_neg hΔ hne ((k : ℂ) ^ 2)]

end RoucheAndSchwarz

end Papers.arxiv_2202_03336
