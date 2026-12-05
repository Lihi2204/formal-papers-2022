module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2206_03133.CharacteristicRoots
public import Papers.arxiv_2206_03133.LaplaceInversion
public import Papers.arxiv_2206_03133.Linearization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Characteristic Root Asymptotics, Modal Decay Estimates, and Uniform Exponential Decay

Formalization of Section 8 of Niko Sauer, *"Epidemics: towards
understanding undulation and decay"*, `arXiv:2206.03133v1`, under standard Lean axioms.

## Main declarations & source correspondence

* Initial-history sup norm, principal/remainder split, and auxiliary constants:
  `initSupNorm`, `principalCutoff`, `principalPart`, `remainderPart`,
  `linearDelaySol_eq_principalPart_add_remainderPart`, `auxParamE`, `angleParamEps`.
* `\eqref{H_less}`–`\eqref{case_ii}` (numerator, denominator, and modal amplitude bounds):
  `norm_laplaceInitTerm_charRoot_le`, `norm_laplaceInitTerm_charRoot_lt`,
  `norm_one_add_b_add_charRoot_gt_of_nonneg`, `norm_one_add_b_add_charRoot_gt_of_neg`,
  `half_charModeAmp_le_of_nonneg`, `half_charModeAmp_lt_of_nonneg`,
  `half_charModeAmp_le_of_neg`, `half_charModeAmp_lt_of_neg`.
* Theorem `\label{estimates_x}` (quadrant localization and asymptotic root bounds):
  `charRootIm_mem_quadrant`, `charRootRe_gt_log_of_add_neg`, `charRootRe_lt_log_of_pos`,
  `erratum_estimates_x_proof_band_counterexample`.
* `\eqref{est_3}`–`\eqref{est_4}`, Theorem `\label{est_f}`, and Corollary `\label{decay_1}`:
  `abs_charModeTerm_lt_of_add_nonneg`, `abs_charModeTerm_lt_of_gt_cutoff`,
  `abs_principalPart_lt`, `abs_remainderPart_lt`, `linearDelaySol_exp_decay_uniform`,
  `linearDelaySol_tendsto_zero`, `linearDelaySol_uniform_tendsto_zero`.

## Formalization Notes

* In Section 8 (`undulation.tex`, lines 1025–1060 and 1123–1143), `\eqref{H_less}`,
  `\eqref{case_i}`, `\eqref{case_ii}`, `\eqref{est_3}`, and `\eqref{est_4}` hold universally with
  `≤` and strictly with `<` when `0 < initSupNorm φ`; moreover, `\eqref{case_i}` applies for
  `n < principalCutoff b c` (`x_n + b ≥ 0`), whereas lines 1124 and 1129 write `n ≤ m`.
* In the proof of `\label{estimates_x}` (lines 1085–1092, 1116–1120), the claimed intervals for
  `y_n` fail (`y_n ∈ [2nπ + επ, (2n + 1/2)π)`); see `erratum_estimates_x_proof_band_counterexample`
  (`b = 1`, `c = 2`, `n = 1`), while Theorem `\label{estimates_x}` itself remains valid.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Initial History Sup Norm and Principal/Remainder Split -/

/-- Uniform supremum norm `\|\phi\| = \sup_{t \in [-1, 0]} |\phi(t)|` of an initial history. -/
@[expose] def initSupNorm (φ : ℝ → ℝ) : ℝ := sSup ((fun t : ℝ ↦ |φ t|) '' Icc (-1) 0)

/-- Definitional unfolding of `initSupNorm`. -/
theorem initSupNorm_def (φ : ℝ → ℝ) : initSupNorm φ = sSup ((fun t : ℝ ↦ |φ t|) '' Icc (-1) 0) :=
  rfl

/-- Pointwise formula for `initSupNorm`. -/
@[simp, grind =] theorem initSupNorm_apply (φ : ℝ → ℝ) :
    initSupNorm φ = sSup ((fun t : ℝ ↦ |φ t|) '' Icc (-1) 0) := rfl

/-- Nonnegativity of `initSupNorm φ` for any function `φ : ℝ → ℝ`. -/
theorem initSupNorm_nonneg (φ : ℝ → ℝ) : 0 ≤ initSupNorm φ :=
  Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg (φ t))

/-- Pointwise bound `|φ t| ≤ initSupNorm φ` on `[-1, 0]` for continuous `φ`. -/
theorem abs_le_initSupNorm {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) : |φ t| ≤ initSupNorm φ := by
  have hbdd : BddAbove ((fun u : ℝ ↦ |φ u|) '' Icc (-1) 0) :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hφ)).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Bound `|φ 0| ≤ initSupNorm φ` for continuous `φ` on `[-1, 0]`. -/
theorem abs_zero_le_initSupNorm {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) :
    |φ 0| ≤ initSupNorm φ := abs_le_initSupNorm hφ ⟨by norm_num, le_rfl⟩

/-- Positivity of `initSupNorm φ` iff `φ` is not identically zero on `[-1, 0]`. -/
theorem initSupNorm_pos_iff {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) :
    0 < initSupNorm φ ↔ ∃ t ∈ Icc (-1 : ℝ) 0, φ t ≠ 0 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨t, ht, hne⟩ ↦
    lt_of_lt_of_le (abs_pos.mpr hne) (abs_le_initSupNorm hφ ht)⟩
  by_contra! hzero
  have hle : initSupNorm φ ≤ 0 := csSup_le (Set.Nonempty.image _ ⟨0, by norm_num, le_rfl⟩)
    (by rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hzero t ht, abs_zero])
  linarith

/-- Cutoff index `m`: the smallest `n : ℕ` with `charRootRe b c n < -b`. -/
noncomputable def principalCutoff (b c : ℝ) : ℕ := by
  classical exact if h : ∃ n : ℕ, charRootRe b c n < -b then Nat.find h else 0

private lemma exists_charRootRe_lt_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) : ∃ n : ℕ, charRootRe b c n < -b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atBot.mp (tendsto_charRootRe_atBot hb hc hB) (-b - 1))
  exact ⟨N, lt_of_le_of_lt (hN N le_rfl) (by linarith)⟩

/-- At `m = principalCutoff b c`, `charRootRe b c m < -b`. -/
theorem charRootRe_principalCutoff_lt {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) : charRootRe b c (principalCutoff b c) < -b := by
  classical have hex := exists_charRootRe_lt_neg hb hc hB
  rw [principalCutoff, dite_eq_left hex]; exact Nat.find_spec hex

/-- For `n < principalCutoff b c`, `-b ≤ charRootRe b c n`. -/
theorem neg_le_charRootRe_of_lt_principalCutoff {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hn : n < principalCutoff b c) :
    -b ≤ charRootRe b c n := by
  classical have hex := exists_charRootRe_lt_neg hb hc hB
  rw [principalCutoff, dite_eq_left hex] at hn; exact not_lt.mp (Nat.find_min hex hn)

/-- Equivalence `charRootRe b c n + b < 0 ↔ principalCutoff b c ≤ n`. -/
theorem charRootRe_add_lt_zero_iff {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    charRootRe b c n + b < 0 ↔ principalCutoff b c ≤ n := by
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · by_contra! hn; linarith [neg_le_charRootRe_of_lt_principalCutoff hb hc hB hn]
  · linarith [charRootRe_principalCutoff_lt hb hc hB, (charRootRe_strictAnti hb hc hB).antitone hge]

/-- Equivalence `0 ≤ charRootRe b c n + b ↔ n < principalCutoff b c`. -/
theorem zero_le_charRootRe_add_iff {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    0 ≤ charRootRe b c n + b ↔ n < principalCutoff b c := by
  rw [← not_lt, charRootRe_add_lt_zero_iff hb hc hB, not_le]

/-- Principal part `f_{pr}(t) = \sum_{n=0}^{m} f_n(t)` of the homogeneous modal expansion. -/
@[expose] def principalPart (b c : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (principalCutoff b c + 1), charModeTerm b c φ n t

/-- Definitional unfolding of `principalPart`. -/
theorem principalPart_def (b c : ℝ) (φ : ℝ → ℝ) :
    principalPart b c φ = fun t ↦
      ∑ n ∈ Finset.range (principalCutoff b c + 1), charModeTerm b c φ n t := rfl

/-- Pointwise evaluation of `principalPart`. -/
@[simp, grind =] theorem principalPart_apply (b c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    principalPart b c φ t =
      ∑ n ∈ Finset.range (principalCutoff b c + 1), charModeTerm b c φ n t := rfl

/-- Remainder series `f_{rm}(t) = \sum_{n=m+1}^{\infty} f_n(t)` of the homogeneous modal
expansion. -/
@[expose] def remainderPart (b c : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, charModeTerm b c φ (principalCutoff b c + 1 + k) t

/-- Definitional unfolding of `remainderPart`. -/
theorem remainderPart_def (b c : ℝ) (φ : ℝ → ℝ) :
    remainderPart b c φ = fun t ↦
      ∑' k : ℕ, charModeTerm b c φ (principalCutoff b c + 1 + k) t := rfl

/-- Pointwise evaluation of `remainderPart`. -/
@[simp, grind =] theorem remainderPart_apply (b c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    remainderPart b c φ t =
      ∑' k : ℕ, charModeTerm b c φ (principalCutoff b c + 1 + k) t := rfl

/-- Modal decomposition `f(t) = f_{pr}(t) + f_{rm}(t)` for all `t > 1`. -/
theorem linearDelaySol_eq_principalPart_add_remainderPart {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    {t : ℝ} (ht : 1 < t) :
    linearDelaySol b c φ (fun _ ↦ 0) t = principalPart b c φ t + remainderPart b c φ t := by
  have hsplit :=
    (summable_charModeTerm hb hc hB hφ ht).sum_add_tsum_nat_add (principalCutoff b c + 1)
  rw [tsum_charModeTerm_linearDelaySol hb hc hB hφ ht, ← hsplit, principalPart_apply,
    remainderPart_apply]
  congr 1; exact tsum_congr fun k ↦ by rw [Nat.add_comm (principalCutoff b c + 1) k]

/-! ### Auxiliary Constants `E` and `ε` -/

/-- Auxiliary parameter `E = \sqrt{1 - B^{-2} e^{-1}}` appearing in `\eqref{denom_2}`. -/
@[expose] def auxParamE (b c : ℝ) : ℝ :=
  Real.sqrt (1 - (c * Real.exp b)⁻¹ ^ 2 * Real.exp (-1))

/-- Definitional unfolding of `auxParamE`. -/
theorem auxParamE_def (b c : ℝ) :
    auxParamE b c = Real.sqrt (1 - (c * Real.exp b)⁻¹ ^ 2 * Real.exp (-1)) := rfl

/-- Pointwise formula for `auxParamE`. -/
@[simp, grind =] theorem auxParamE_apply (b c : ℝ) :
    auxParamE b c = Real.sqrt (1 - (c * Real.exp b)⁻¹ ^ 2 * Real.exp (-1)) := rfl

/-- Positivity of `auxParamE b c` when `1 < c * exp b`. -/
theorem auxParamE_pos {b c : ℝ} (hB : 1 < c * Real.exp b) : 0 < auxParamE b c := by
  have hB_pos : 0 < c * Real.exp b := lt_trans zero_lt_one hB
  have hsq_lt : (c * Real.exp b)⁻¹ ^ 2 < 1 := by
    nlinarith [inv_lt_one_of_one_lt₀ hB, inv_pos.mpr hB_pos]
  have hprod_lt : (c * Real.exp b)⁻¹ ^ 2 * Real.exp (-1) < 1 := by
    nlinarith [sq_nonneg (c * Real.exp b)⁻¹, Real.exp_pos (-1 : ℝ),
      Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  rw [auxParamE_apply]; exact Real.sqrt_pos.mpr (sub_pos.mpr hprod_lt)

/-- Squared identity `auxParamE b c ^ 2 = 1 - (c * exp b)⁻¹ ^ 2 * exp(-1)` for `1 < c * exp b`. -/
theorem auxParamE_sq {b c : ℝ} (hB : 1 < c * Real.exp b) :
    auxParamE b c ^ 2 = 1 - (c * Real.exp b)⁻¹ ^ 2 * Real.exp (-1) := by
  have hpos := auxParamE_pos hB; rw [auxParamE_apply]
  exact Real.sq_sqrt (by
    by_contra! hneg
    have : auxParamE b c = 0 := by rw [auxParamE_apply, Real.sqrt_eq_zero_of_nonpos hneg.le]
    linarith)

/-- Auxiliary angle parameter `ε = \arccos(B^{-1} e^{-1}) / \pi` in Section 8. -/
@[expose] def angleParamEps (b c : ℝ) : ℝ :=
  Real.arccos ((c * Real.exp b)⁻¹ * Real.exp (-1)) / Real.pi

/-- Definitional unfolding of `angleParamEps`. -/
theorem angleParamEps_def (b c : ℝ) :
    angleParamEps b c = Real.arccos ((c * Real.exp b)⁻¹ * Real.exp (-1)) / Real.pi := rfl

/-- Pointwise formula for `angleParamEps`. -/
@[simp, grind =] theorem angleParamEps_apply (b c : ℝ) :
    angleParamEps b c = Real.arccos ((c * Real.exp b)⁻¹ * Real.exp (-1)) / Real.pi := rfl

private lemma B_inv_exp_neg_one_mem {b c : ℝ} (hB : 1 < c * Real.exp b) :
    0 < (c * Real.exp b)⁻¹ * Real.exp (-1) ∧ (c * Real.exp b)⁻¹ * Real.exp (-1) < 1 := by
  have hB_pos : 0 < c * Real.exp b := lt_trans zero_lt_one hB
  have hinv_pos : 0 < (c * Real.exp b)⁻¹ := inv_pos.mpr hB_pos
  have hinv_lt : (c * Real.exp b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨mul_pos hinv_pos hexp_pos, by nlinarith⟩

/-- Positivity `0 < angleParamEps b c` when `1 < c * exp b`. -/
theorem angleParamEps_pos {b c : ℝ} (hB : 1 < c * Real.exp b) : 0 < angleParamEps b c := by
  have hm := B_inv_exp_neg_one_mem hB
  rw [angleParamEps_apply]
  exact div_pos (Real.arccos_pos.mpr hm.2) Real.pi_pos

/-- Upper bound `angleParamEps b c < 1 / 2` when `1 < c * exp b`. -/
theorem angleParamEps_lt_half {b c : ℝ} (hB : 1 < c * Real.exp b) :
    angleParamEps b c < 1 / 2 := by
  have hm := B_inv_exp_neg_one_mem hB
  rw [angleParamEps_apply, div_lt_div_iff₀ Real.pi_pos zero_lt_two]
  have harc := Real.arccos_lt_pi_div_two.mpr hm.1
  linarith

/-- Cosine identity `cos(angleParamEps b c * π) = (c * exp b)⁻¹ * exp(-1)`. -/
theorem cos_angleParamEps_mul_pi {b c : ℝ} (hB : 1 < c * Real.exp b) :
    Real.cos (angleParamEps b c * Real.pi) = (c * Real.exp b)⁻¹ * Real.exp (-1) := by
  have hm := B_inv_exp_neg_one_mem hB
  rw [angleParamEps_apply, div_mul_cancel₀ _ Real.pi_ne_zero]
  exact Real.cos_arccos (by linarith) hm.2.le

/-! ### Numerator, Denominator, and Modal Amplitude Bounds (`\eqref{H_less}`–`\eqref{case_ii}`) -/

private lemma integral_exp_neg_mul_interval {x : ℝ} (hx : x < 0) :
    (∫ t in (-1 : ℝ)..0, Real.exp (-x * t)) = (1 - Real.exp x) / (-x) ∧
      (1 - Real.exp x) / (-x) < (-x)⁻¹ ∧ (1 - Real.exp x) / (-x) < 1 := by
  have hnegx_pos : 0 < -x := neg_pos.mpr hx
  have hd : ∀ u ∈ uIcc (-1 : ℝ) 0,
      HasDerivAt (fun y : ℝ ↦ Real.exp (-x * y) / (-x)) (Real.exp (-x * u)) u := by
    intro u _
    refine ((((hasDerivAt_id' u).const_mul (-x)).exp).div_const (-x)).congr_deriv ?_
    simp only [mul_one, mul_div_cancel_right₀ _ hnegx_pos.ne']
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-x * u)) volume (-1) 0 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have heq : (∫ t in (-1 : ℝ)..0, Real.exp (-x * t)) = (1 - Real.exp x) / (-x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [mul_zero, Real.exp_zero, mul_neg, mul_one, neg_neg]; ring
  have h1 : (1 - Real.exp x) / (-x) < (-x)⁻¹ := by
    rw [← one_div, div_lt_div_iff_of_pos_right hnegx_pos]; linarith [Real.exp_pos x]
  have h2 : (1 - Real.exp x) / (-x) < 1 := by
    rw [div_lt_one hnegx_pos]; linarith [Real.add_one_lt_exp hx.ne]
  exact ⟨heq, h1, h2⟩

private lemma norm_laplaceInitTerm_charRoot_aux {b c : ℝ} (hc : 0 ≤ c)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) {n : ℕ}
    (hx : charRootRe b c n < 0) :
    ‖laplaceInitTerm b c φ (charRoot b c n)‖ ≤
      |φ 0| + c * Real.exp |charRootRe b c n| *
        (initSupNorm φ * ((1 - Real.exp (charRootRe b c n)) / (-charRootRe b c n))) := by
  set x := charRootRe b c n
  have h_abs_x : |x| = -x := abs_of_neg hx
  obtain ⟨hint_eq, _, _⟩ := integral_exp_neg_mul_interval hx
  have hnorm_sub : ‖laplaceInitTerm b c φ (charRoot b c n)‖ ≤
      |φ 0| + c * Real.exp (-x) *
        ‖∫ t in (-1 : ℝ)..0, Complex.exp (-charRoot b c n * (t : ℂ)) * (φ t : ℂ)‖ := by
    rw [laplaceInitTerm_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc, Complex.norm_exp, Complex.neg_re, charRoot_re]
  have hint_abs :
      IntervalIntegrable (fun t : ℝ ↦ Real.exp (-x * t) * initSupNorm φ) volume (-1) 0 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hnorm_int :
      ‖∫ t in (-1 : ℝ)..0, Complex.exp (-charRoot b c n * (t : ℂ)) * (φ t : ℂ)‖ ≤
        initSupNorm φ * ((1 - Real.exp x) / (-x)) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := (-1 : ℝ))
      (b := (0 : ℝ)) (f := fun t ↦ Complex.exp (-charRoot b c n * (t : ℂ)) * (φ t : ℂ))
      (g := fun t ↦ Real.exp (-x * t) * initSupNorm φ) (by norm_num)
      (ae_of_all _ fun t ht ↦ ?_) hint_abs
    · have hp : (∫ t in (-1 : ℝ)..0, Real.exp (-x * t) * initSupNorm φ) =
          initSupNorm φ * ((1 - Real.exp x) / (-x)) := by
        rw [intervalIntegral.integral_mul_const, hint_eq, mul_comm]
      exact hle.trans_eq hp
    · rw [mem_Ioc] at ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        show (-charRoot b c n * (t : ℂ)).re = -x * t by simp [x]]
      exact mul_le_mul_of_nonneg_left (abs_le_initSupNorm hφ ⟨ht.1.le, ht.2⟩) (Real.exp_pos _).le
  rw [h_abs_x]
  calc ‖laplaceInitTerm b c φ (charRoot b c n)‖
      ≤ |φ 0| + c * Real.exp (-x) *
          ‖∫ t in (-1 : ℝ)..0, Complex.exp (-charRoot b c n * (t : ℂ)) * (φ t : ℂ)‖ := hnorm_sub
    _ ≤ |φ 0| + c * Real.exp (-x) * (initSupNorm φ * ((1 - Real.exp x) / (-x))) := by gcongr

/-- Numerator estimate `\eqref{H_less}` (non-strict universal form): for `c ≥ 0`, continuous `φ`
on `[-1, 0]`, and `x_n < 0`,
`|H(s_n)| ≤ |φ 0| + c * |x_n|⁻¹ * ‖φ‖ * exp(|x_n|)`. -/
theorem norm_laplaceInitTerm_charRoot_le {b c : ℝ} (hc : 0 ≤ c)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) {n : ℕ}
    (hx : charRootRe b c n < 0) :
    ‖laplaceInitTerm b c φ (charRoot b c n)‖ ≤
      |φ 0| + c * |charRootRe b c n|⁻¹ * initSupNorm φ * Real.exp |charRootRe b c n| := by
  set x := charRootRe b c n
  have h_abs_x : |x| = -x := abs_of_neg hx
  obtain ⟨_, hlt_inv, _⟩ := integral_exp_neg_mul_interval hx
  have haux := norm_laplaceInitTerm_charRoot_aux (b := b) (c := c) hc hφ hx
  have hnn : 0 ≤ initSupNorm φ := initSupNorm_nonneg φ
  calc ‖laplaceInitTerm b c φ (charRoot b c n)‖
      ≤ |φ 0| + c * Real.exp |x| * (initSupNorm φ * ((1 - Real.exp x) / (-x))) := haux
    _ ≤ |φ 0| + c * Real.exp |x| * (initSupNorm φ * (-x)⁻¹) := by gcongr
    _ = |φ 0| + c * |x|⁻¹ * initSupNorm φ * Real.exp |x| := by rw [h_abs_x]; ring

/-- Strict numerator estimate `\eqref{H_less}` when `0 < c` and `0 < initSupNorm φ`. -/
theorem norm_laplaceInitTerm_charRoot_lt {b c : ℝ} (hc : 0 < c)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) (hφ0 : 0 < initSupNorm φ) {n : ℕ}
    (hx : charRootRe b c n < 0) :
    ‖laplaceInitTerm b c φ (charRoot b c n)‖ <
      |φ 0| + c * |charRootRe b c n|⁻¹ * initSupNorm φ * Real.exp |charRootRe b c n| := by
  set x := charRootRe b c n
  have h_abs_x : |x| = -x := abs_of_neg hx
  obtain ⟨_, hlt_inv, _⟩ := integral_exp_neg_mul_interval hx
  have haux := norm_laplaceInitTerm_charRoot_aux (b := b) (c := c) hc.le hφ hx
  have hstrict :
      c * Real.exp |x| * (initSupNorm φ * ((1 - Real.exp x) / (-x))) <
        c * Real.exp |x| * (initSupNorm φ * (-x)⁻¹) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt_inv hφ0) (mul_pos hc (Real.exp_pos |x|))
  calc ‖laplaceInitTerm b c φ (charRoot b c n)‖
      ≤ |φ 0| + c * Real.exp |x| * (initSupNorm φ * ((1 - Real.exp x) / (-x))) := haux
    _ < |φ 0| + c * Real.exp |x| * (initSupNorm φ * (-x)⁻¹) := add_lt_add_right hstrict _
    _ = |φ 0| + c * |x|⁻¹ * initSupNorm φ * Real.exp |x| := by rw [h_abs_x]; ring

private lemma norm_sq_one_add_b_add_charRoot {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    ‖1 + (b : ℂ) + charRoot b c n‖ ^ 2 =
      c ^ 2 * Real.exp (-2 * charRootRe b c n) + 2 * (charRootRe b c n + b) + 1 := by
  have hnorm_sq : ‖1 + (b : ℂ) + charRoot b c n‖ ^ 2 =
      (1 + b + charRootRe b c n) ^ 2 + charRootIm b c n ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [charRoot_apply]; ring
  have hcurve := charQuasiPoly_curve_sq b c (charRootRe b c n) (charRootIm b c n) (by
    have h0 := charRoot_eq_zero hb hc hB n
    simpa only [charRoot_apply] using h0)
  rw [hnorm_sq, hcurve]; ring

/-- Denominator lower bound `\eqref{denom_1}`: if `x_n ≤ 0` and `x_n + b ≥ 0`, then
`c * exp |x_n| < ‖1 + b + s_n‖`. -/
theorem norm_one_add_b_add_charRoot_gt_of_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hx : charRootRe b c n ≤ 0)
    (hxb : 0 ≤ charRootRe b c n + b) :
    c * Real.exp |charRootRe b c n| < ‖1 + (b : ℂ) + charRoot b c n‖ := by
  set x := charRootRe b c n
  have h_abs_x : |x| = -x := abs_of_nonpos hx
  have hsq : (c * Real.exp |x|) ^ 2 < ‖1 + (b : ℂ) + charRoot b c n‖ ^ 2 := by
    rw [norm_sq_one_add_b_add_charRoot hb hc hB n, h_abs_x,
      show (c * Real.exp (-x)) ^ 2 = c ^ 2 * Real.exp (-2 * x) by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring]
    linarith
  nlinarith [norm_nonneg (1 + (b : ℂ) + charRoot b c n)]

/-- Denominator lower bound `\eqref{denom_2}`: if `x_n + b < 0` (and `b > 0`), then
`c * auxParamE b c * exp |x_n| < ‖1 + b + s_n‖`. -/
theorem norm_one_add_b_add_charRoot_gt_of_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hxb : charRootRe b c n + b < 0) :
    c * auxParamE b c * Real.exp |charRootRe b c n| < ‖1 + (b : ℂ) + charRoot b c n‖ := by
  set x := charRootRe b c n
  set B := c * Real.exp b
  set u := -(x + b)
  have hu_pos : 0 < u := neg_pos.mpr hxb
  have hx_neg : x < 0 := by linarith
  have h_abs_x : |x| = -x := abs_of_neg hx_neg
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  have h2u_exp : 2 * u * Real.exp (-2 * u) ≤ Real.exp (-1) := by
    have h1 : 2 * u ≤ Real.exp (2 * u - 1) := by linarith [Real.add_one_le_exp (2 * u - 1)]
    have h2 : Real.exp (2 * u - 1) = Real.exp (-1) * Real.exp (2 * u) := by
      rw [← Real.exp_add]; ring_nf
    calc 2 * u * Real.exp (-2 * u)
        ≤ (Real.exp (-1) * Real.exp (2 * u)) * Real.exp (-2 * u) :=
          mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Real.exp_pos _).le
      _ = Real.exp (-1) * (Real.exp (2 * u) * Real.exp (-2 * u)) := by ring
      _ = Real.exp (-1) := by rw [← Real.exp_add]; simp
  have hBexp_eq : c * Real.exp |x| = B * Real.exp u := by
    rw [h_abs_x]; dsimp only [B, u]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hB2_eq : c ^ 2 * Real.exp (-2 * x) = B ^ 2 * Real.exp (2 * u) := by
    have : -2 * x = 2 * |x| := by rw [h_abs_x]; ring
    calc c ^ 2 * Real.exp (-2 * x) = (c * Real.exp |x|) ^ 2 := by
          rw [this, mul_pow, ← Real.exp_nat_mul]; norm_num
      _ = (B * Real.exp u) ^ 2 := by rw [hBexp_eq]
      _ = B ^ 2 * Real.exp (2 * u) := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  have h_exp_prod :
      B ^ 2 * Real.exp (2 * u) * (B⁻¹ ^ 2 * Real.exp (-1)) = Real.exp (2 * u) * Real.exp (-1) := by
    field_simp [hB_pos.ne']
  have h_bound : (c * auxParamE b c * Real.exp |x|) ^ 2 ≤ B ^ 2 * Real.exp (2 * u) - 2 * u := by
    calc (c * auxParamE b c * Real.exp |x|) ^ 2
        = (c * Real.exp |x|) ^ 2 * auxParamE b c ^ 2 := by ring
      _ = B ^ 2 * Real.exp (2 * u) * (1 - B⁻¹ ^ 2 * Real.exp (-1)) := by
          rw [hBexp_eq, mul_pow, ← Real.exp_nat_mul, auxParamE_sq hB]
          dsimp only [B]; norm_num
      _ = B ^ 2 * Real.exp (2 * u) - Real.exp (2 * u) * Real.exp (-1) := by
          rw [mul_sub, mul_one, h_exp_prod]
      _ ≤ B ^ 2 * Real.exp (2 * u) - 2 * u := by
          have h2u_le : 2 * u ≤ Real.exp (2 * u) * Real.exp (-1) := by
            have h := mul_le_mul_of_nonneg_right h2u_exp (Real.exp_pos (2 * u)).le
            calc 2 * u = (2 * u * Real.exp (-2 * u)) * Real.exp (2 * u) := by
                  rw [mul_assoc, ← Real.exp_add]; simp
              _ ≤ Real.exp (-1) * Real.exp (2 * u) := h
              _ = Real.exp (2 * u) * Real.exp (-1) := mul_comm _ _
          linarith
  have hsq : (c * auxParamE b c * Real.exp |x|) ^ 2 < ‖1 + (b : ℂ) + charRoot b c n‖ ^ 2 := by
    rw [norm_sq_one_add_b_add_charRoot hb hc hB n, hB2_eq]
    have hxu : x + b = -u := by dsimp only [u]; ring
    linarith
  nlinarith [norm_nonneg (1 + (b : ℂ) + charRoot b c n)]

private lemma half_charModeAmp_eq {b c : ℝ} {φ : ℝ → ℝ} {n : ℕ} :
    charModeAmp b c φ n / 2 =
      ‖laplaceInitTerm b c φ (charRoot b c n)‖ / ‖1 + (b : ℂ) + charRoot b c n‖ := by
  rw [charModeAmp_apply]; ring

/-- Lower bound `π / 2 ≤ charRootIm b c n` whenever `0 ≤ charRootRe b c n + b`. -/
theorem charRootIm_ge_pi_div_two_of_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hxb : 0 ≤ charRootRe b c n + b) :
    Real.pi / 2 ≤ charRootIm b c n := by
  have hy_mem := charRootIm_mem_Ioo hb hc hB n
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain ⟨hre, _⟩ := (charQuasiPoly_eq_zero_iff b c (charRootRe b c 0) (charRootIm b c 0)).mp (by
      have h0 := charRoot_eq_zero hb hc hB 0
      simpa only [charRoot_apply] using h0)
    have hcos_nonpos : Real.cos (charRootIm b c 0) ≤ 0 := by
      have h1 : c * Real.exp (-charRootRe b c 0) * Real.cos (charRootIm b c 0) =
          -(charRootRe b c 0 + b) := by linarith
      have hpos : 0 < c * Real.exp (-charRootRe b c 0) := mul_pos hc (Real.exp_pos _)
      nlinarith
    by_contra! hlt
    have hy0 : 0 < charRootIm b c 0 := by simpa using hy_mem.1
    have hpos_cos : 0 < Real.cos (charRootIm b c 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    linarith
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
    nlinarith [hy_mem.1, Real.pi_pos]

private lemma one_lt_c_mul_exp_abs_of_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hx : charRootRe b c n ≤ 0)
    (hxb : 0 ≤ charRootRe b c n + b) :
    1 < c * Real.exp |charRootRe b c n| := by
  set x := charRootRe b c n
  set y := charRootIm b c n
  obtain ⟨_, him⟩ := (charQuasiPoly_eq_zero_iff b c x y).mp (by
    have h0 := charRoot_eq_zero hb hc hB n
    simpa only [charRoot_apply] using h0)
  have hpi2 := charRootIm_ge_pi_div_two_of_nonneg hb hc hB hxb
  have hsin1 : Real.sin y ≤ 1 := Real.sin_le_one y
  have hy_eq : y = c * Real.exp (-x) * Real.sin y := by linarith
  have h_abs_x : |x| = -x := abs_of_nonpos hx
  have hcexp_ge : y ≤ c * Real.exp |x| := by
    rw [h_abs_x, hy_eq]
    exact mul_le_of_le_one_right (mul_nonneg hc.le (Real.exp_pos _).le) hsin1
  linarith [Real.pi_gt_three]

private lemma half_charModeAmp_rhs_cmp_of_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) {n : ℕ}
    (hxb : 0 ≤ charRootRe b c n + b) :
    |φ 0| / (c * Real.exp |charRootRe b c n|) +
        initSupNorm φ * ((1 - Real.exp (charRootRe b c n)) / (-charRootRe b c n)) ≤
      (c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| + initSupNorm φ := by
  set x := charRootRe b c n
  set x₀ := charRootRe b c 0
  have hx_le_x0 : x ≤ x₀ := (charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)
  have hx_neg : x < 0 := lt_of_le_of_lt hx_le_x0 hx₀
  have h_abs_x : |x| = -x := abs_of_neg hx_neg
  have h_abs_x0 : |x₀| = -x₀ := abs_of_neg hx₀
  have hx_ge_x0_abs : |x₀| ≤ |x| := by rw [h_abs_x, h_abs_x0]; linarith
  obtain ⟨_, hlt_inv, hlt_one⟩ := integral_exp_neg_mul_interval hx_neg
  set Ix := (1 - Real.exp x) / (-x)
  have hinv_eq : (c * |x₀|)⁻¹ * Real.exp (-|x|) * |φ 0| =
      |φ 0| / (c * |x₀| * Real.exp |x|) := by
    rw [Real.exp_neg]; field_simp [hc.ne', abs_ne_zero.mpr hx₀.ne]
  rw [hinv_eq]
  rcases le_or_gt |x₀| 1 with hx0_le | hx0_gt
  · have h1 : |φ 0| / (c * Real.exp |x|) ≤ |φ 0| / (c * |x₀| * Real.exp |x|) := by
      refine div_le_div_of_nonneg_left (abs_nonneg _)
        (mul_pos (mul_pos hc (abs_pos.mpr hx₀.ne)) (Real.exp_pos _)) ?_
      have hmul := mul_le_mul_of_nonneg_left hx0_le hc.le
      rw [mul_one] at hmul
      exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    have h2 : initSupNorm φ * Ix ≤ initSupNorm φ :=
      mul_le_of_le_one_right (initSupNorm_nonneg φ) hlt_one.le
    linarith
  · have hφ0_le := abs_zero_le_initSupNorm hφ
    have hnnφ := initSupNorm_nonneg φ
    have hcexp_gt1 := one_lt_c_mul_exp_abs_of_nonneg hb hc hB hx_neg.le hxb
    have hcexp_inv_lt : (c * Real.exp |x|)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcexp_gt1
    have hIx_le : Ix ≤ |x₀|⁻¹ := by
      calc Ix ≤ (-x)⁻¹ := hlt_inv.le
        _ = |x|⁻¹ := by rw [h_abs_x]
        _ ≤ |x₀|⁻¹ := inv_anti₀ (abs_pos.mpr hx₀.ne) hx_ge_x0_abs
    have hdiff1 : |φ 0| / (c * Real.exp |x|) - |φ 0| / (c * |x₀| * Real.exp |x|) =
        (|φ 0| * (c * Real.exp |x|)⁻¹) * (1 - |x₀|⁻¹) := by
      field_simp [hc.ne', abs_ne_zero.mpr hx₀.ne]
    have h_one_sub : 0 ≤ 1 - |x₀|⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx0_gt.le)
    have hdiff_le : (|φ 0| * (c * Real.exp |x|)⁻¹) * (1 - |x₀|⁻¹) ≤
        initSupNorm φ * (1 - Ix) := by
      calc (|φ 0| * (c * Real.exp |x|)⁻¹) * (1 - |x₀|⁻¹)
          ≤ (initSupNorm φ * 1) * (1 - |x₀|⁻¹) := by gcongr
        _ = initSupNorm φ * (1 - |x₀|⁻¹) := by rw [mul_one]
        _ ≤ initSupNorm φ * (1 - Ix) := by gcongr
    linarith

/-- Modal amplitude bound `\eqref{case_i}` (non-strict universal form) for `x_n + b ≥ 0`. -/
theorem half_charModeAmp_le_of_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) {n : ℕ}
    (hxb : 0 ≤ charRootRe b c n + b) :
    charModeAmp b c φ n / 2 ≤
      (c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| + initSupNorm φ := by
  set x := charRootRe b c n
  have hx_le_x0 : x ≤ charRootRe b c 0 := (charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)
  have hx_neg : x < 0 := lt_of_le_of_lt hx_le_x0 hx₀
  have hcexp_pos : 0 < c * Real.exp |x| := mul_pos hc (Real.exp_pos _)
  have hden := norm_one_add_b_add_charRoot_gt_of_nonneg hb hc hB hx_neg.le hxb
  have hH_bd := norm_laplaceInitTerm_charRoot_aux (b := b) (c := c) hc.le hφ hx_neg
  have hnnφ := initSupNorm_nonneg φ
  have hIx_nn : 0 ≤ (1 - Real.exp x) / (-x) :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx_neg.le)) (neg_nonneg.mpr hx_neg.le)
  have hdiv :
      charModeAmp b c φ n / 2 ≤
        |φ 0| / (c * Real.exp |x|) + initSupNorm φ * ((1 - Real.exp x) / (-x)) := by
    rw [half_charModeAmp_eq]
    calc ‖laplaceInitTerm b c φ (charRoot b c n)‖ / ‖1 + (b : ℂ) + charRoot b c n‖
        ≤ (|φ 0| + c * Real.exp |x| * (initSupNorm φ * ((1 - Real.exp x) / (-x)))) /
            (c * Real.exp |x|) :=
          div_le_div₀ (by positivity) hH_bd hcexp_pos hden.le
      _ = |φ 0| / (c * Real.exp |x|) + initSupNorm φ * ((1 - Real.exp x) / (-x)) := by
          field_simp [hcexp_pos.ne']
  exact hdiv.trans (half_charModeAmp_rhs_cmp_of_nonneg hb hc hB hx₀ hφ hxb)

/-- Strict modal amplitude bound `\eqref{case_i}` when `0 < initSupNorm φ` and `x_n + b ≥ 0`. -/
theorem half_charModeAmp_lt_of_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) (hφ0 : 0 < initSupNorm φ) {n : ℕ}
    (hxb : 0 ≤ charRootRe b c n + b) :
    charModeAmp b c φ n / 2 <
      (c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| + initSupNorm φ := by
  set x := charRootRe b c n
  have hx_le_x0 : x ≤ charRootRe b c 0 := (charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)
  have hx_neg : x < 0 := lt_of_le_of_lt hx_le_x0 hx₀
  have hcexp_pos : 0 < c * Real.exp |x| := mul_pos hc (Real.exp_pos _)
  have hden := norm_one_add_b_add_charRoot_gt_of_nonneg hb hc hB hx_neg.le hxb
  have hpos_den : 0 < ‖1 + (b : ℂ) + charRoot b c n‖ := lt_trans hcexp_pos hden
  have hH_bd := norm_laplaceInitTerm_charRoot_aux (b := b) (c := c) hc.le hφ hx_neg
  have h_pos_num :
      0 < |φ 0| + c * Real.exp |x| * (initSupNorm φ * ((1 - Real.exp x) / (-x))) := by
    have h1 : 0 < (1 - Real.exp x) / (-x) :=
      div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hx_neg)) (neg_pos.mpr hx_neg)
    positivity
  have hdiv_lt :
      charModeAmp b c φ n / 2 <
        |φ 0| / (c * Real.exp |x|) + initSupNorm φ * ((1 - Real.exp x) / (-x)) := by
    rw [half_charModeAmp_eq]
    calc ‖laplaceInitTerm b c φ (charRoot b c n)‖ / ‖1 + (b : ℂ) + charRoot b c n‖
        ≤ (|φ 0| + c * Real.exp |x| * (initSupNorm φ * ((1 - Real.exp x) / (-x)))) /
            ‖1 + (b : ℂ) + charRoot b c n‖ :=
          div_le_div_of_nonneg_right hH_bd hpos_den.le
      _ < (|φ 0| + c * Real.exp |x| * (initSupNorm φ * ((1 - Real.exp x) / (-x)))) /
            (c * Real.exp |x|) :=
          div_lt_div_of_pos_left h_pos_num hcexp_pos hden
      _ = |φ 0| / (c * Real.exp |x|) + initSupNorm φ * ((1 - Real.exp x) / (-x)) := by
          field_simp [hcexp_pos.ne']
  exact lt_of_lt_of_le hdiv_lt (half_charModeAmp_rhs_cmp_of_nonneg hb hc hB hx₀ hφ hxb)

/-- Modal amplitude bound `\eqref{case_ii}` (non-strict universal form) for `x_n + b < 0`. -/
theorem half_charModeAmp_le_of_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) {n : ℕ}
    (hxb : charRootRe b c n + b < 0) :
    charModeAmp b c φ n / 2 ≤
      (auxParamE b c)⁻¹ *
        (c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n|) + b⁻¹ * initSupNorm φ) := by
  set x := charRootRe b c n
  have hx_neg : x < 0 := by linarith
  have h_abs_x : |x| = -x := abs_of_neg hx_neg
  have hb_lt_x : b < |x| := by rw [h_abs_x]; linarith
  have hH_le := norm_laplaceInitTerm_charRoot_le hc.le hφ hx_neg
  have hden := norm_one_add_b_add_charRoot_gt_of_neg hb hc hB hxb
  have hE_pos := auxParamE_pos hB
  have hden_lb_pos : 0 < c * auxParamE b c * Real.exp |x| :=
    mul_pos (mul_pos hc hE_pos) (Real.exp_pos _)
  have hinv_le : |x|⁻¹ ≤ b⁻¹ := inv_anti₀ hb hb_lt_x.le
  have hnnφ := initSupNorm_nonneg φ
  rw [half_charModeAmp_eq]
  calc ‖laplaceInitTerm b c φ (charRoot b c n)‖ / ‖1 + (b : ℂ) + charRoot b c n‖
      ≤ (|φ 0| + c * |x|⁻¹ * initSupNorm φ * Real.exp |x|) /
          (c * auxParamE b c * Real.exp |x|) :=
        div_le_div₀ (by positivity) hH_le hden_lb_pos hden.le
    _ = (auxParamE b c)⁻¹ * (c⁻¹ * |φ 0| * Real.exp (-|x|) + |x|⁻¹ * initSupNorm φ) := by
        rw [Real.exp_neg]; field_simp [hc.ne', hE_pos.ne']
    _ ≤ (auxParamE b c)⁻¹ * (c⁻¹ * |φ 0| * Real.exp (-|x|) + b⁻¹ * initSupNorm φ) := by gcongr

/-- Strict modal amplitude bound `\eqref{case_ii}` when `0 < initSupNorm φ` and `x_n + b < 0`. -/
theorem half_charModeAmp_lt_of_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    (hφ0 : 0 < initSupNorm φ) {n : ℕ} (hxb : charRootRe b c n + b < 0) :
    charModeAmp b c φ n / 2 <
      (auxParamE b c)⁻¹ *
        (c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n|) + b⁻¹ * initSupNorm φ) := by
  set x := charRootRe b c n
  have hx_neg : x < 0 := by linarith
  have h_abs_x : |x| = -x := abs_of_neg hx_neg
  have hb_lt_x : b < |x| := by rw [h_abs_x]; linarith
  have hH_lt := norm_laplaceInitTerm_charRoot_lt hc hφ hφ0 hx_neg
  have hden := norm_one_add_b_add_charRoot_gt_of_neg hb hc hB hxb
  have hE_pos := auxParamE_pos hB
  have hden_lb_pos : 0 < c * auxParamE b c * Real.exp |x| :=
    mul_pos (mul_pos hc hE_pos) (Real.exp_pos _)
  have hinv_le : |x|⁻¹ ≤ b⁻¹ := inv_anti₀ hb hb_lt_x.le
  have hden_pos : 0 < ‖1 + (b : ℂ) + charRoot b c n‖ := lt_trans hden_lb_pos hden
  rw [half_charModeAmp_eq]
  calc ‖laplaceInitTerm b c φ (charRoot b c n)‖ / ‖1 + (b : ℂ) + charRoot b c n‖
      < (|φ 0| + c * |x|⁻¹ * initSupNorm φ * Real.exp |x|) / ‖1 + (b : ℂ) + charRoot b c n‖ :=
        div_lt_div_of_pos_right hH_lt hden_pos
    _ ≤ (|φ 0| + c * |x|⁻¹ * initSupNorm φ * Real.exp |x|) /
          (c * auxParamE b c * Real.exp |x|) :=
        div_le_div_of_nonneg_left (by positivity) hden_lb_pos hden.le
    _ = (auxParamE b c)⁻¹ * (c⁻¹ * |φ 0| * Real.exp (-|x|) + |x|⁻¹ * initSupNorm φ) := by
        rw [Real.exp_neg]; field_simp [hc.ne', hE_pos.ne']
    _ ≤ (auxParamE b c)⁻¹ * (c⁻¹ * |φ 0| * Real.exp (-|x|) + b⁻¹ * initSupNorm φ) := by gcongr

/-! ### Quadrant Localization and Theorem `\label{estimates_x}` -/

/-- Exact cosine equation `\eqref{I}` for every characteristic root `s_n`:
`cos y_n = B⁻¹ u_n exp(-u_n)` with `u_n = -(x_n + b)`. -/
theorem cos_charRootIm_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    Real.cos (charRootIm b c n) =
      (c * Real.exp b)⁻¹ * (-(charRootRe b c n + b)) * Real.exp (charRootRe b c n + b) := by
  set x := charRootRe b c n
  set y := charRootIm b c n
  obtain ⟨hre, _⟩ := (charQuasiPoly_eq_zero_iff b c x y).mp (by
    have h0 := charRoot_eq_zero hb hc hB n
    simpa only [charRoot_apply] using h0)
  have hB_pos : 0 < c * Real.exp b := lt_trans zero_lt_one hB
  have hexp_mul : c * Real.exp (-x) = (c * Real.exp b) * Real.exp (-(x + b)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcos_mul : (c * Real.exp b) * Real.exp (-(x + b)) * Real.cos y = -(x + b) := by
    rw [← hexp_mul]; linarith
  have hexp_inv : (Real.exp (-(x + b)))⁻¹ = Real.exp (x + b) := by
    rw [Real.exp_neg, inv_inv]
  calc Real.cos y
      = ((c * Real.exp b) * Real.exp (-(x + b)) * Real.cos y) *
          (c * Real.exp b)⁻¹ * (Real.exp (-(x + b)))⁻¹ := by
        have hexp_ne : Real.exp (-(x + b)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hB_pos.ne', hexp_ne]
    _ = (c * Real.exp b)⁻¹ * (-(x + b)) * Real.exp (x + b) := by
        rw [hcos_mul, hexp_inv]; ring

/-- Quadrant localization for `x_n + b < 0`:
`y_n ∈ [2nπ + επ, (2n + 1/2)π)` for every `n : ℕ` with `x_n + b < 0`. -/
theorem charRootIm_mem_quadrant {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hxb : charRootRe b c n + b < 0) :
    charRootIm b c n ∈
      Ico (2 * (n : ℝ) * Real.pi + angleParamEps b c * Real.pi)
        ((2 * (n : ℝ) + 1 / 2) * Real.pi) := by
  set y := charRootIm b c n
  set u := -(charRootRe b c n + b)
  have hu_pos : 0 < u := neg_pos.mpr hxb
  have hB_pos : 0 < c * Real.exp b := lt_trans zero_lt_one hB
  have hy_mem := charRootIm_mem_Ioo hb hc hB n
  set y₀ := y - 2 * (n : ℝ) * Real.pi
  have hy₀_mem : y₀ ∈ Ioo 0 Real.pi := ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
  have hcos_eq : Real.cos y₀ = Real.cos y := by
    rw [show y = y₀ + n * (2 * Real.pi) by dsimp only [y₀]; ring, Real.cos_add_nat_mul_two_pi]
  have hcos_val : Real.cos y₀ = (c * Real.exp b)⁻¹ * u * Real.exp (-u) := by
    rw [hcos_eq, cos_charRootIm_eq hb hc hB n]
    have hu_eq : charRootRe b c n + b = -u := by dsimp only [u]; ring
    rw [hu_eq, neg_neg]
  have hcos_pos : 0 < Real.cos y₀ := by
    rw [hcos_val]
    exact mul_pos (mul_pos (inv_pos.mpr hB_pos) hu_pos) (Real.exp_pos _)
  have hy₀_lt_pi2 : y₀ < Real.pi / 2 := by
    by_contra! hge
    have hcos_nonpos : Real.cos y₀ ≤ 0 := by
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hy₀_mem.2.le⟩ hge
      rwa [Real.cos_pi_div_two] at hanti
    linarith
  have hu_exp : u * Real.exp (-u) ≤ Real.exp (-1) := by
    have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have h2 : Real.exp (u - 1) = Real.exp (-1) * Real.exp u := by
      rw [← Real.exp_add]; ring_nf
    calc u * Real.exp (-u)
        ≤ (Real.exp (-1) * Real.exp u) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Real.exp_pos _).le
      _ = Real.exp (-1) * (Real.exp u * Real.exp (-u)) := by ring
      _ = Real.exp (-1) := by rw [← Real.exp_add]; simp
  have hcos_le : Real.cos y₀ ≤ Real.cos (angleParamEps b c * Real.pi) := by
    rw [cos_angleParamEps_mul_pi hB, hcos_val, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu_exp (inv_pos.mpr hB_pos).le
  have heps_pos := angleParamEps_pos hB
  have heps_lt := angleParamEps_lt_half hB
  have hy₀_ge : angleParamEps b c * Real.pi ≤ y₀ := by
    by_contra! hlt
    have hcos_lt : Real.cos (angleParamEps b c * Real.pi) < Real.cos y₀ :=
      Real.strictAntiOn_cos ⟨hy₀_mem.1.le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩ hlt
    linarith
  refine ⟨by dsimp only [y₀] at hy₀_ge; linarith, by dsimp only [y₀] at hy₀_lt_pi2; linarith⟩

/-- **Theorem `\label{estimates_x}` (lower bound):**
If `b > 0`, `c > 0`, `c * exp b > 1`, and `x_n + b < 0`, then
`ln(exp(-(b + 1)) / ((n + 1) * π)) < x_n`. -/
theorem charRootRe_gt_log_of_add_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hxb : charRootRe b c n + b < 0) :
    Real.log (Real.exp (-(b + 1)) / (((n : ℝ) + 1) * Real.pi)) < charRootRe b c n := by
  set x := charRootRe b c n
  set y := charRootIm b c n
  set B := c * Real.exp b
  have hy_quad := charRootIm_mem_quadrant hb hc hB hxb
  set y₀ := y - 2 * (n : ℝ) * Real.pi
  have heps_pos := angleParamEps_pos hB
  have heps_lt := angleParamEps_lt_half hB
  have hy₀_mem : y₀ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [hy_quad.1, Real.pi_pos], by nlinarith [hy_quad.2, Real.pi_pos]⟩
  have heps_mem : angleParamEps b c * Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin_eq : Real.sin y = Real.sin y₀ := by
    rw [show y = y₀ + n * (2 * Real.pi) by dsimp only [y₀]; ring, Real.sin_add_nat_mul_two_pi]
  have hsin_ge : Real.sin (angleParamEps b c * Real.pi) ≤ Real.sin y := by
    rw [hsin_eq]
    exact Real.strictMonoOn_sin.monotoneOn heps_mem hy₀_mem
      (by dsimp only [y₀]; linarith [hy_quad.1])
  have hsin_eps : Real.sin (angleParamEps b c * Real.pi) =
      Real.sqrt (1 - (B⁻¹ * Real.exp (-1)) ^ 2) := by
    rw [angleParamEps_apply, div_mul_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos]
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  have h_num_gt : Real.exp (-(b + 1)) * Real.sqrt (Real.exp 2 - 1) < c * Real.sin y := by
    have hsqrt_gt : Real.exp (-1 : ℝ) * Real.sqrt (Real.exp 2 - 1) <
        B * Real.sqrt (1 - (B⁻¹ * Real.exp (-1)) ^ 2) := by
      have hexp1 : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
      have hsq : Real.exp (-1 : ℝ) ^ 2 = Real.exp (-2) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have h1 : Real.exp (-1 : ℝ) * Real.sqrt (Real.exp 2 - 1) =
          Real.sqrt (1 - Real.exp (-2)) := by
        rw [← Real.sqrt_sq hexp1.le, ← Real.sqrt_mul (by positivity)]
        congr 1
        have hmul : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
        rw [hsq, mul_sub, mul_one, hmul]
      have h2 : B * Real.sqrt (1 - (B⁻¹ * Real.exp (-1)) ^ 2) =
          Real.sqrt (B ^ 2 - Real.exp (-2)) := by
        nth_rw 1 [(Real.sqrt_sq hB_pos.le).symm]
        rw [← Real.sqrt_mul (sq_nonneg B)]
        congr 1
        calc B ^ 2 * (1 - (B⁻¹ * Real.exp (-1)) ^ 2)
            = B ^ 2 - (B * B⁻¹) ^ 2 * Real.exp (-1) ^ 2 := by ring
          _ = B ^ 2 - Real.exp (-2) := by rw [mul_inv_cancel₀ hB_pos.ne', one_pow, one_mul, hsq]
      rw [h1, h2]
      exact Real.sqrt_lt_sqrt (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)])
        (by nlinarith)
    have hmul_b : Real.exp (-b) * (Real.exp (-1) * Real.sqrt (Real.exp 2 - 1)) <
        Real.exp (-b) * (B * Real.sin (angleParamEps b c * Real.pi)) := by
      rw [hsin_eps]; exact mul_lt_mul_of_pos_left hsqrt_gt (Real.exp_pos (-b))
    have h_lhs_eq : Real.exp (-b) * (Real.exp (-1) * Real.sqrt (Real.exp 2 - 1)) =
        Real.exp (-(b + 1)) * Real.sqrt (Real.exp 2 - 1) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have h_rhs_eq : Real.exp (-b) * (B * Real.sin (angleParamEps b c * Real.pi)) =
        c * Real.sin (angleParamEps b c * Real.pi) := by
      dsimp only [B]; rw [← mul_assoc, mul_left_comm (Real.exp (-b)) c, ← Real.exp_add]; simp
    have h_le : c * Real.sin (angleParamEps b c * Real.pi) ≤ c * Real.sin y :=
      mul_le_mul_of_nonneg_left hsin_ge hc.le
    linarith
  have hsqrt_e2 : (5 / 2 : ℝ) < Real.sqrt (Real.exp 2 - 1) := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    exact Real.lt_sqrt_of_sq_lt (by rw [he2]; nlinarith)
  have hden_gt : ((2 * (n : ℝ) + 1 / 2) * Real.pi) <
      Real.sqrt (Real.exp 2 - 1) * (((n : ℝ) + 1) * Real.pi) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (2 * (n : ℝ) + 1 / 2) < (5 / 2 : ℝ) * ((n : ℝ) + 1) := by linarith
    have h2 : (5 / 2 : ℝ) * ((n : ℝ) + 1) < Real.sqrt (Real.exp 2 - 1) * ((n : ℝ) + 1) :=
      mul_lt_mul_of_pos_right hsqrt_e2 (by positivity)
    calc (2 * (n : ℝ) + 1 / 2) * Real.pi
        < (Real.sqrt (Real.exp 2 - 1) * ((n : ℝ) + 1)) * Real.pi :=
          mul_lt_mul_of_pos_right (h1.trans h2) Real.pi_pos
      _ = Real.sqrt (Real.exp 2 - 1) * (((n : ℝ) + 1) * Real.pi) := by ring
  have hy_pos : 0 < y := by nlinarith [hy_quad.1, Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hnum_pos : 0 < Real.exp (-(b + 1)) * Real.sqrt (Real.exp 2 - 1) := by positivity
  have harg_lt : Real.exp (-(b + 1)) / (((n : ℝ) + 1) * Real.pi) < c * Real.sin y / y := by
    have h1 : Real.exp (-(b + 1)) / (((n : ℝ) + 1) * Real.pi) =
        (Real.exp (-(b + 1)) * Real.sqrt (Real.exp 2 - 1)) /
          (Real.sqrt (Real.exp 2 - 1) * (((n : ℝ) + 1) * Real.pi)) := by
      have hs0 : Real.sqrt (Real.exp 2 - 1) ≠ 0 := by linarith
      field_simp [hs0]
    have h2 : (Real.exp (-(b + 1)) * Real.sqrt (Real.exp 2 - 1)) /
          (Real.sqrt (Real.exp 2 - 1) * (((n : ℝ) + 1) * Real.pi)) <
        (Real.exp (-(b + 1)) * Real.sqrt (Real.exp 2 - 1)) /
          ((2 * (n : ℝ) + 1 / 2) * Real.pi) :=
      div_lt_div_of_pos_left hnum_pos (by positivity) hden_gt
    have h3 : (Real.exp (-(b + 1)) * Real.sqrt (Real.exp 2 - 1)) /
          ((2 * (n : ℝ) + 1 / 2) * Real.pi) < (c * Real.sin y) / y :=
      div_lt_div₀ h_num_gt hy_quad.2.le (by linarith) hy_pos
    exact h1 ▸ h2.trans h3
  dsimp only [x]; rw [charRootRe_apply]
  exact Real.log_lt_log (by positivity) harg_lt

/-- Sharper upper bound `x_n < ln(c / (2 * n * π))` for `1 ≤ n` (from `2nπ < y_n`). -/
theorem charRootRe_lt_log_two_mul_pi {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hn : 1 ≤ n) :
    charRootRe b c n < Real.log (c / (2 * (n : ℝ) * Real.pi)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hy_mem := charRootIm_mem_Ioo hb hc hB n
  have hy_pos : 0 < charRootIm b c n := by nlinarith [hy_mem.1, Real.pi_pos]
  have hsin_pos : 0 < Real.sin (charRootIm b c n) := by
    have heq : charRootIm b c n =
        (charRootIm b c n - 2 * (n : ℝ) * Real.pi) + n * (2 * Real.pi) := by ring
    rw [heq, Real.sin_add_nat_mul_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hy_mem.1]) (by linarith [hy_mem.2])
  have harg_lt : c * Real.sin (charRootIm b c n) / charRootIm b c n <
      c / (2 * (n : ℝ) * Real.pi) := by
    calc c * Real.sin (charRootIm b c n) / charRootIm b c n
        ≤ c * 1 / charRootIm b c n := by gcongr; exact Real.sin_le_one _
      _ = c / charRootIm b c n := by rw [mul_one]
      _ < c / (2 * (n : ℝ) * Real.pi) := div_lt_div_of_pos_left hc (by positivity) hy_mem.1
  rw [charRootRe_apply]
  exact Real.log_lt_log (by positivity) harg_lt

/-- **Theorem `\label{estimates_x}` (upper bound):**
For `b > 0`, `c > 0`, `c * exp b > 1`, and every `n ≥ 1` (in particular for `n ≥ 1` with
`x_n + b < 0`), `x_n < ln(c / (n * π))`. -/
theorem charRootRe_lt_log_of_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hn : 1 ≤ n) :
    charRootRe b c n < Real.log (c / ((n : ℝ) * Real.pi)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_le : Real.log (c / (2 * (n : ℝ) * Real.pi)) ≤ Real.log (c / ((n : ℝ) * Real.pi)) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith [Real.pi_pos]))
  exact lt_of_lt_of_le (charRootRe_lt_log_two_mul_pi hb hc hB hn) hlog_le

/-- Counterexample witnessing the proof error in `\label{estimates_x}` (`undulation.tex` lines
1085–1092 and 1116–1120): at `(b, c) = (1, 2)` and `n = 1`, all standing assumptions and
`x_1 + b < 0` hold, yet `y_1` lies above `2π = (1 + 1)π` and outside `((3/2)π, (3/2 + ε)π]`. -/
theorem erratum_estimates_x_proof_band_counterexample :
    charRootRe 1 2 1 + 1 < 0 ∧
      ¬ (charRootIm 1 2 1 < ((1 : ℝ) + 1) * Real.pi) ∧
      charRootIm 1 2 1 ∉
        Ioc (((1 : ℝ) + 1 / 2) * Real.pi)
          (((1 : ℝ) + 1 / 2) * Real.pi + angleParamEps 1 2 * Real.pi) := by
  have hb : (0 : ℝ) < 1 := zero_lt_one
  have hc : (0 : ℝ) < 2 := two_pos
  have hB : 1 < (2 : ℝ) * Real.exp 1 := by linarith [Real.one_lt_exp_iff.mpr hb]
  have hy_mem := charRootIm_mem_Ioo hb hc hB 1
  have h2pi_lt : ((1 : ℝ) + 1) * Real.pi < charRootIm 1 2 1 := by
    have h1 := hy_mem.1; norm_num at h1; linarith
  have hnot_lt : ¬ (charRootIm 1 2 1 < ((1 : ℝ) + 1) * Real.pi) := not_lt.mpr h2pi_lt.le
  have heps_lt := angleParamEps_lt_half hB
  have hnot_mem :
      charRootIm 1 2 1 ∉
        Ioc (((1 : ℝ) + 1 / 2) * Real.pi)
          (((1 : ℝ) + 1 / 2) * Real.pi + angleParamEps 1 2 * Real.pi) := by
    intro hmem
    have hle : ((1 : ℝ) + 1 / 2) * Real.pi + angleParamEps 1 2 * Real.pi <
        ((1 : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
    linarith [hmem.2]
  have hx_lt : charRootRe 1 2 1 + 1 < 0 := by
    have hlog := charRootRe_lt_log_two_mul_pi hb hc hB (n := 1) le_rfl
    have he1 : Real.exp 1 < Real.pi := by linarith [Real.exp_one_lt_d9, Real.pi_gt_d2]
    have harg : (2 : ℝ) / (2 * ((1 : ℕ) : ℝ) * Real.pi) < Real.exp (-1) := by
      rw [Nat.cast_one, mul_one, show (2 : ℝ) / (2 * Real.pi) = Real.pi⁻¹ by ring,
        Real.exp_neg, inv_lt_inv₀ Real.pi_pos (Real.exp_pos 1)]
      exact he1
    have hlog_neg : Real.log ((2 : ℝ) / (2 * ((1 : ℕ) : ℝ) * Real.pi)) < -1 := by
      linarith [Real.log_lt_log (by positivity) harg, Real.log_exp (-1 : ℝ)]
    linarith
  exact ⟨hx_lt, hnot_lt, hnot_mem⟩

/-! ### Modal Term Bounds (`\eqref{est_3}`, `\eqref{est_4}`), Theorem `\label{est_f}`, and
Corollary `\label{decay_1}` -/

private lemma abs_charModeTerm_le_half_amp {b c : ℝ} {φ : ℝ → ℝ} (n : ℕ) (t : ℝ) :
    |charModeTerm b c φ n t| ≤ charModeAmp b c φ n * Real.exp (charRootRe b c n * t) := by
  rw [charModeTerm_eq_polar, abs_mul, abs_mul,
    abs_of_nonneg (charModeAmp_nonneg b c φ n), abs_of_pos (Real.exp_pos _)]
  calc charModeAmp b c φ n * Real.exp (charRootRe b c n * t) *
        |Real.cos (charRootIm b c n * t + charModePhase b c φ n)|
      ≤ charModeAmp b c φ n * Real.exp (charRootRe b c n * t) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
          (mul_nonneg (charModeAmp_nonneg b c φ n) (Real.exp_pos _).le)
    _ = charModeAmp b c φ n * Real.exp (charRootRe b c n * t) := mul_one _

/-- Modal term bound `\eqref{est_3}` (non-strict universal form) for `n < principalCutoff b c`
(i.e. `x_n + b ≥ 0`). -/
theorem abs_charModeTerm_le_of_add_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) {n : ℕ}
    (hxb : 0 ≤ charRootRe b c n + b) (t : ℝ) :
    |charModeTerm b c φ n t| ≤
      2 * ((c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| +
        initSupNorm φ) * Real.exp (-|charRootRe b c n| * t) := by
  have hx_neg : charRootRe b c n < 0 :=
    lt_of_le_of_lt ((charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)) hx₀
  have h2 : charModeAmp b c φ n ≤
      2 * ((c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| +
        initSupNorm φ) := by linarith [half_charModeAmp_le_of_nonneg hb hc hB hx₀ hφ hxb]
  have hexp : Real.exp (charRootRe b c n * t) = Real.exp (-|charRootRe b c n| * t) := by
    rw [abs_of_neg hx_neg, neg_neg]
  calc |charModeTerm b c φ n t|
      ≤ charModeAmp b c φ n * Real.exp (charRootRe b c n * t) := abs_charModeTerm_le_half_amp n t
    _ ≤ _ := by rw [hexp]; gcongr

/-- Strict modal term bound `\eqref{est_3}` when `0 < initSupNorm φ` and `x_n + b ≥ 0`. -/
theorem abs_charModeTerm_lt_of_add_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) (hφ0 : 0 < initSupNorm φ) {n : ℕ}
    (hxb : 0 ≤ charRootRe b c n + b) (t : ℝ) :
    |charModeTerm b c φ n t| <
      2 * ((c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| +
        initSupNorm φ) * Real.exp (-|charRootRe b c n| * t) := by
  have hx_neg : charRootRe b c n < 0 :=
    lt_of_le_of_lt ((charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)) hx₀
  have h2 : charModeAmp b c φ n <
      2 * ((c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| +
        initSupNorm φ) := by linarith [half_charModeAmp_lt_of_nonneg hb hc hB hx₀ hφ hφ0 hxb]
  have hexp : Real.exp (charRootRe b c n * t) = Real.exp (-|charRootRe b c n| * t) := by
    rw [abs_of_neg hx_neg, neg_neg]
  calc |charModeTerm b c φ n t|
      ≤ charModeAmp b c φ n * Real.exp (charRootRe b c n * t) := abs_charModeTerm_le_half_amp n t
    _ < _ := by rw [hexp]; exact mul_lt_mul_of_pos_right h2 (Real.exp_pos _)

private lemma exp_charRootRe_lt_div_pow {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hn : 1 ≤ n) (hx : charRootRe b c n < 0)
    {s : ℝ} (hs : 0 < s) :
    Real.exp (-|charRootRe b c n| * s) < (c / Real.pi) ^ s * (1 / (n : ℝ)) ^ s := by
  have h_abs : |charRootRe b c n| = -charRootRe b c n := abs_of_neg hx
  have hlog := charRootRe_lt_log_of_pos hb hc hB hn
  have hpi : (0 : ℝ) < (n : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos
  have hexp1 : Real.exp (charRootRe b c n) < c / ((n : ℝ) * Real.pi) := by
    calc Real.exp (charRootRe b c n)
        < Real.exp (Real.log (c / ((n : ℝ) * Real.pi))) := Real.exp_strictMono hlog
      _ = c / ((n : ℝ) * Real.pi) := Real.exp_log (div_pos hc hpi)
  have hexp_pow : (Real.exp (charRootRe b c n)) ^ s < (c / ((n : ℝ) * Real.pi)) ^ s :=
    Real.rpow_lt_rpow (Real.exp_pos _).le hexp1 hs
  have hlhs : Real.exp (-|charRootRe b c n| * s) = (Real.exp (charRootRe b c n)) ^ s := by
    rw [h_abs, neg_neg, ← Real.exp_mul]
  have hrhs : (c / ((n : ℝ) * Real.pi)) ^ s = (c / Real.pi) ^ s * (1 / (n : ℝ)) ^ s := by
    rw [show c / ((n : ℝ) * Real.pi) = (c / Real.pi) * (1 / (n : ℝ)) by ring]
    exact Real.mul_rpow (div_pos hc Real.pi_pos).le (one_div_nonneg.mpr (Nat.cast_nonneg n))
  linarith

private lemma abs_charModeTerm_gt_cutoff_aux {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} {n : ℕ}
    (hn : principalCutoff b c < n) {t : ℝ} (ht : 0 < t) :
    |charModeTerm b c φ n t| ≤
      charModeAmp b c φ n / 2 * (2 * Real.exp (-|charRootRe b c n| * t)) ∧
      Real.exp (-|charRootRe b c n| * t) < (c / Real.pi) ^ t * (1 / (n : ℝ)) ^ t ∧
      Real.exp (-|charRootRe b c n| * (t + 1)) <
        (c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1) := by
  have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hxb : charRootRe b c n + b < 0 := (charRootRe_add_lt_zero_iff hb hc hB n).mpr hn.le
  have hx_neg : charRootRe b c n < 0 := by linarith
  have h_abs_x : |charRootRe b c n| = -charRootRe b c n := abs_of_neg hx_neg
  have hbd := abs_charModeTerm_le_half_amp (b := b) (c := c) (φ := φ) n t
  refine ⟨?_, exp_charRootRe_lt_div_pow hb hc hB hn1 hx_neg ht,
    exp_charRootRe_lt_div_pow hb hc hB hn1 hx_neg (by linarith)⟩
  rw [h_abs_x, neg_neg]; linarith

/-- Modal term bound `\eqref{est_4}` (non-strict universal form) for `n > principalCutoff b c`
and `t > 0`. -/
theorem abs_charModeTerm_le_of_gt_cutoff {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) {n : ℕ}
    (hn : principalCutoff b c < n) {t : ℝ} (ht : 0 < t) :
    |charModeTerm b c φ n t| ≤
      2 * (auxParamE b c)⁻¹ *
        (c⁻¹ * |φ 0| * (c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1) +
          b⁻¹ * initSupNorm φ * (c / Real.pi) ^ t * (1 / (n : ℝ)) ^ t) := by
  have hxb : charRootRe b c n + b < 0 := (charRootRe_add_lt_zero_iff hb hc hB n).mpr hn.le
  have hamp := half_charModeAmp_le_of_neg hb hc hB hφ hxb
  have hE_pos := auxParamE_pos hB
  obtain ⟨hbd, hexp_t, hexp_t1⟩ := abs_charModeTerm_gt_cutoff_aux hb hc hB hn ht (φ := φ)
  have hmul : Real.exp (-|charRootRe b c n|) * Real.exp (-|charRootRe b c n| * t) =
      Real.exp (-|charRootRe b c n| * (t + 1)) := by rw [← Real.exp_add]; congr 1; ring
  have hnnφ := initSupNorm_nonneg φ
  calc |charModeTerm b c φ n t|
      ≤ charModeAmp b c φ n / 2 * (2 * Real.exp (-|charRootRe b c n| * t)) := hbd
    _ ≤ (auxParamE b c)⁻¹ * (c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n|) + b⁻¹ * initSupNorm φ) *
          (2 * Real.exp (-|charRootRe b c n| * t)) := by gcongr
    _ = 2 * (auxParamE b c)⁻¹ *
          (c⁻¹ * |φ 0| * (Real.exp (-|charRootRe b c n|) * Real.exp (-|charRootRe b c n| * t)) +
            b⁻¹ * initSupNorm φ * Real.exp (-|charRootRe b c n| * t)) := by ring
    _ = 2 * (auxParamE b c)⁻¹ *
          (c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n| * (t + 1)) +
            b⁻¹ * initSupNorm φ * Real.exp (-|charRootRe b c n| * t)) := by rw [hmul]
    _ ≤ 2 * (auxParamE b c)⁻¹ *
          (c⁻¹ * |φ 0| * ((c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1)) +
            b⁻¹ * initSupNorm φ * ((c / Real.pi) ^ t * (1 / (n : ℝ)) ^ t)) := by gcongr
    _ = _ := by ring

/-- Strict modal term bound `\eqref{est_4}` when `0 < initSupNorm φ`, `n > principalCutoff b c`,
and `t > 0`. -/
theorem abs_charModeTerm_lt_of_gt_cutoff {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    (hφ0 : 0 < initSupNorm φ) {n : ℕ} (hn : principalCutoff b c < n) {t : ℝ} (ht : 0 < t) :
    |charModeTerm b c φ n t| <
      2 * (auxParamE b c)⁻¹ *
        (c⁻¹ * |φ 0| * (c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1) +
          b⁻¹ * initSupNorm φ * (c / Real.pi) ^ t * (1 / (n : ℝ)) ^ t) := by
  have hxb : charRootRe b c n + b < 0 := (charRootRe_add_lt_zero_iff hb hc hB n).mpr hn.le
  have hamp := half_charModeAmp_lt_of_neg hb hc hB hφ hφ0 hxb
  have hE_pos := auxParamE_pos hB
  obtain ⟨hbd, hexp_t, hexp_t1⟩ := abs_charModeTerm_gt_cutoff_aux hb hc hB hn ht (φ := φ)
  have hmul : Real.exp (-|charRootRe b c n|) * Real.exp (-|charRootRe b c n| * t) =
      Real.exp (-|charRootRe b c n| * (t + 1)) := by rw [← Real.exp_add]; congr 1; ring
  calc |charModeTerm b c φ n t|
      ≤ charModeAmp b c φ n / 2 * (2 * Real.exp (-|charRootRe b c n| * t)) := hbd
    _ < (auxParamE b c)⁻¹ * (c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n|) + b⁻¹ * initSupNorm φ) *
          (2 * Real.exp (-|charRootRe b c n| * t)) := mul_lt_mul_of_pos_right hamp (by positivity)
    _ = 2 * (auxParamE b c)⁻¹ *
          (c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n| * (t + 1)) +
            b⁻¹ * initSupNorm φ * Real.exp (-|charRootRe b c n| * t)) := by rw [← hmul]; ring
    _ ≤ 2 * (auxParamE b c)⁻¹ *
          (c⁻¹ * |φ 0| * ((c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1)) +
            b⁻¹ * initSupNorm φ * ((c / Real.pi) ^ t * (1 / (n : ℝ)) ^ t)) := by gcongr
    _ = _ := by ring

private lemma riemannZeta_ofReal_re_eq_tsum {p : ℝ} (hp : 1 < p) :
    (riemannZeta (p : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ p := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hp)]
  have hterm : ∀ n : ℕ, (1 / (n : ℂ) ^ (p : ℂ)) = ((1 / (n : ℝ) ^ p : ℝ) : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | _
    · simp [(by linarith : p ≠ 0)]
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_div, Complex.ofReal_one]
  simp_rw [hterm]
  rw [Complex.re_tsum (Complex.summable_ofReal.mpr (Real.summable_one_div_nat_rpow.mpr hp))]
  exact tsum_congr fun n ↦ Complex.ofReal_re _

private lemma tsum_shift_one_div_rpow_le_riemannZeta {m : ℕ} {p : ℝ} (hp : 1 < p) :
    (∑' k : ℕ, (1 / ((m + 1 + k : ℕ) : ℝ)) ^ p) ≤ (riemannZeta (p : ℂ)).re := by
  rw [riemannZeta_ofReal_re_eq_tsum hp]
  have hs := Real.summable_one_div_nat_rpow.mpr hp
  have hsplit := hs.sum_add_tsum_nat_add (m + 1)
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range (m + 1), 1 / (n : ℝ) ^ p :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have htsum_eq :
      (∑' k : ℕ, (1 / ((m + 1 + k : ℕ) : ℝ)) ^ p) = ∑' k : ℕ, 1 / ((k + (m + 1) : ℕ) : ℝ) ^ p :=
    tsum_congr fun k ↦ by
      rw [one_div, Real.inv_rpow (Nat.cast_nonneg _), ← one_div, Nat.add_comm k (m + 1)]
  rw [htsum_eq]; linarith

/-- **Theorem `\label{est_f}` (a) (principal part bound):**
If `x_0 < 0` (and `b > 0`, `c > 0`, `c * exp b > 1`), then there exists `C_pr > 0` such that
for every `t ≥ 0` and continuous `φ` on `[-1, 0]`, `|f_pr(t)| < C_pr * exp(-|x_0| * t)`. -/
theorem abs_principalPart_lt {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) :
    ∃ C_pr : ℝ, 0 < C_pr ∧
      ∀ t ≥ 0, |principalPart b c φ t| < C_pr * Real.exp (-|charRootRe b c 0| * t) := by
  set m := principalCutoff b c; set x₀ := charRootRe b c 0
  let cTerm : ℕ → ℝ := fun n ↦
    if n < m then 2 * ((c * |x₀|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| + initSupNorm φ)
    else 2 * (auxParamE b c)⁻¹ *
      (c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n|) + b⁻¹ * initSupNorm φ)
  set C_pr := (∑ n ∈ Finset.range (m + 1), cTerm n) + 1
  have hcTerm_nn : ∀ n, 0 ≤ cTerm n := fun n ↦ by
    dsimp only [cTerm]; split_ifs
    · have := initSupNorm_nonneg φ; positivity
    · have := (auxParamE_pos hB).le; have := initSupNorm_nonneg φ; positivity
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range (m + 1), cTerm n :=
    Finset.sum_nonneg fun n _ ↦ hcTerm_nn n
  refine ⟨C_pr, by linarith, fun t ht ↦ ?_⟩
  have hterm_bd : ∀ n ∈ Finset.range (m + 1),
      |charModeTerm b c φ n t| ≤ cTerm n * Real.exp (-|x₀| * t) := fun n _ ↦ by
    have hx_neg : charRootRe b c n < 0 :=
      lt_of_le_of_lt ((charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)) hx₀
    have h_abs_n : |charRootRe b c n| = -charRootRe b c n := abs_of_neg hx_neg
    have h_abs_ge : |x₀| ≤ |charRootRe b c n| := by
      rw [abs_of_neg hx₀, h_abs_n]
      linarith [(charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)]
    have hexp_le : Real.exp (-|charRootRe b c n| * t) ≤ Real.exp (-|x₀| * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h_amp_t :
        |charModeTerm b c φ n t| ≤ charModeAmp b c φ n * Real.exp (-|charRootRe b c n| * t) := by
      have h0 := abs_charModeTerm_le_half_amp (b := b) (c := c) (φ := φ) n t
      rwa [show charRootRe b c n * t = -|charRootRe b c n| * t by rw [h_abs_n, neg_neg]] at h0
    have hamp_le : charModeAmp b c φ n ≤ cTerm n := by
      dsimp only [cTerm]; split_ifs with hnm
      · linarith [half_charModeAmp_le_of_nonneg hb hc hB hx₀ hφ
          ((zero_le_charRootRe_add_iff hb hc hB n).mpr hnm)]
      · linarith [half_charModeAmp_le_of_neg hb hc hB hφ
          ((charRootRe_add_lt_zero_iff hb hc hB n).mpr (not_lt.mp hnm))]
    calc |charModeTerm b c φ n t|
        ≤ charModeAmp b c φ n * Real.exp (-|charRootRe b c n| * t) := h_amp_t
      _ ≤ cTerm n * Real.exp (-|charRootRe b c n| * t) := by gcongr
      _ ≤ cTerm n * Real.exp (-|x₀| * t) := mul_le_mul_of_nonneg_left hexp_le (hcTerm_nn n)
  calc |principalPart b c φ t|
      ≤ ∑ n ∈ Finset.range (m + 1), |charModeTerm b c φ n t| := by
        rw [principalPart_apply]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (m + 1), cTerm n * Real.exp (-|x₀| * t) := Finset.sum_le_sum hterm_bd
    _ = (∑ n ∈ Finset.range (m + 1), cTerm n) * Real.exp (-|x₀| * t) := (Finset.sum_mul _ _ _).symm
    _ < C_pr * Real.exp (-|x₀| * t) := by dsimp only [C_pr]; nlinarith [Real.exp_pos (-|x₀| * t)]

private lemma summable_shift_one_div_rpow (m : ℕ) {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ (1 / ((m + 1 + k : ℕ) : ℝ)) ^ p) := by
  have hinj : Function.Injective (fun k : ℕ ↦ m + 1 + k) := fun _ _ h ↦ Nat.add_left_cancel h
  refine ((Real.summable_one_div_nat_rpow.mpr hp).comp_injective hinj).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [one_div, ← Real.inv_rpow (Nat.cast_nonneg _), ← one_div]

private lemma abs_tsum_le_tsum_abs_real {g : ℕ → ℝ} (hg : Summable g) :
    |∑' k : ℕ, g k| ≤ ∑' k : ℕ, |g k| := by
  have h1 : Tendsto (fun N : ℕ ↦ |∑ k ∈ Finset.range N, g k|) atTop (𝓝 |∑' k : ℕ, g k|) :=
    continuous_abs.continuousAt.tendsto.comp (hg.hasSum.tendsto_sum_nat)
  have h2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, |g k|) atTop (𝓝 (∑' k : ℕ, |g k|)) :=
    hg.abs.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall fun _ ↦ Finset.abs_sum_le_sum_abs _ _)

private lemma remainder_tsum_le_aux {m : ℕ} {f : ℕ → ℝ} {A B p q : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 1 < p) (hq : 1 < q)
    (hf : Summable (fun k : ℕ ↦ f (m + 1 + k)))
    (hterm : ∀ k : ℕ, |f (m + 1 + k)| ≤
      A * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ p + B * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ q) :
    |∑' k : ℕ, f (m + 1 + k)| ≤
      A * (riemannZeta (p : ℂ)).re + B * (riemannZeta (q : ℂ)).re := by
  have hs1 := summable_shift_one_div_rpow m hp
  have hs2 := summable_shift_one_div_rpow m hq
  have hs_rhs : Summable (fun k : ℕ ↦
      A * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ p + B * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ q) :=
    (hs1.mul_left A).add (hs2.mul_left B)
  have h_abs : |∑' k : ℕ, f (m + 1 + k)| ≤ ∑' k : ℕ, |f (m + 1 + k)| :=
    abs_tsum_le_tsum_abs_real hf
  have htsum_le : (∑' k : ℕ, |f (m + 1 + k)|) ≤
      A * (∑' k : ℕ, (1 / ((m + 1 + k : ℕ) : ℝ)) ^ p) +
        B * (∑' k : ℕ, (1 / ((m + 1 + k : ℕ) : ℝ)) ^ q) := by
    calc (∑' k : ℕ, |f (m + 1 + k)|)
        ≤ ∑' k : ℕ, (A * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ p +
            B * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ q) :=
          hf.abs.tsum_le_tsum hterm hs_rhs
      _ = _ := by rw [(hs1.mul_left A).tsum_add (hs2.mul_left B), tsum_mul_left, tsum_mul_left]
  have hz1 := tsum_shift_one_div_rpow_le_riemannZeta (m := m) hp
  have hz2 := tsum_shift_one_div_rpow_le_riemannZeta (m := m) hq
  exact h_abs.trans (htsum_le.trans
    (add_le_add (mul_le_mul_of_nonneg_left hz1 hA) (mul_le_mul_of_nonneg_left hz2 hB)))

private lemma remainderPart_abs_le_aux {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    {t : ℝ} (ht : 1 < t) :
    |remainderPart b c φ t| ≤
      2 * (auxParamE b c)⁻¹ * c⁻¹ * |φ 0| *
          (c / Real.pi) ^ (t + 1) * (riemannZeta ((t + 1 : ℝ) : ℂ)).re +
        2 * (auxParamE b c)⁻¹ * b⁻¹ * initSupNorm φ *
          (c / Real.pi) ^ t * (riemannZeta (t : ℂ)).re := by
  have hE_pos := auxParamE_pos hB
  have hnnφ := initSupNorm_nonneg φ
  have ht_pos : 0 < t := by linarith
  have hcp_pos : 0 < c / Real.pi := div_pos hc Real.pi_pos
  have hinj : Function.Injective (fun k : ℕ ↦ principalCutoff b c + 1 + k) :=
    fun _ _ h ↦ Nat.add_left_cancel h
  have hf : Summable (fun k : ℕ ↦ charModeTerm b c φ (principalCutoff b c + 1 + k) t) :=
    (summable_charModeTerm hb hc hB hφ ht).comp_injective hinj
  rw [remainderPart_apply]
  exact remainder_tsum_le_aux (f := fun n ↦ charModeTerm b c φ n t)
    (A := 2 * (auxParamE b c)⁻¹ * c⁻¹ * |φ 0| * (c / Real.pi) ^ (t + 1))
    (B := 2 * (auxParamE b c)⁻¹ * b⁻¹ * initSupNorm φ * (c / Real.pi) ^ t)
    (p := t + 1) (q := t)
    (by positivity) (by positivity) (by linarith) ht hf fun k ↦ by
      have hlt : principalCutoff b c < principalCutoff b c + 1 + k :=
        (Nat.lt_succ_self _).trans_le (Nat.le_add_right _ k)
      exact (abs_charModeTerm_le_of_gt_cutoff hb hc hB hφ hlt ht_pos).trans_eq (by ring)

/-- **Theorem `\label{est_f}` (b) (remainder series bound):**
For `b > 0`, `c > 0`, `c * exp b > 1`, `φ` continuous on `[-1, 0]`, there exist positive constants
`C_rm1, C_rm2 > 0` such that for all `t > 1`:
`|f_rm(t)| < C_rm1 * (riemannZeta (t + 1)).re * (c / π) ^ (t + 1) +
  C_rm2 * (riemannZeta t).re * (c / π) ^ t`.
-/
theorem abs_remainderPart_lt {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) :
    ∃ C_rm1 C_rm2 : ℝ, 0 < C_rm1 ∧ 0 < C_rm2 ∧
      ∀ t > 1, |remainderPart b c φ t| <
        C_rm1 * (riemannZeta ((t + 1 : ℝ) : ℂ)).re * (c / Real.pi) ^ (t + 1) +
          C_rm2 * (riemannZeta (t : ℂ)).re * (c / Real.pi) ^ t := by
  have hE_pos := auxParamE_pos hB
  set K1 := 2 * (auxParamE b c)⁻¹ * c⁻¹ * |φ 0|
  set K2 := 2 * (auxParamE b c)⁻¹ * b⁻¹ * initSupNorm φ
  have hK1_nn : 0 ≤ K1 := by positivity
  have hK2_nn : 0 ≤ K2 := mul_nonneg (by positivity) (initSupNorm_nonneg φ)
  refine ⟨K1 + 1, K2 + 1, by linarith, by linarith, fun t ht ↦ ?_⟩
  have hle := remainderPart_abs_le_aux hb hc hB hφ ht
  have hcp_pos : 0 < c / Real.pi := div_pos hc Real.pi_pos
  have hz1 : 0 < (riemannZeta ((t + 1 : ℝ) : ℂ)).re := by
    rw [riemannZeta_ofReal_re_eq_tsum (by linarith)]
    exact (Real.summable_one_div_nat_rpow.mpr (by linarith)).tsum_pos
      (fun _ ↦ by positivity) 1 (by simp)
  have hz2 : 0 < (riemannZeta (t : ℂ)).re := by
    rw [riemannZeta_ofReal_re_eq_tsum ht]
    exact (Real.summable_one_div_nat_rpow.mpr ht).tsum_pos
      (fun _ ↦ by positivity) 1 (by simp)
  have hpow1 : 0 < (c / Real.pi) ^ (t + 1) := Real.rpow_pos_of_pos hcp_pos _
  have hpow2 : 0 < (c / Real.pi) ^ t := Real.rpow_pos_of_pos hcp_pos _
  calc |remainderPart b c φ t|
      ≤ K1 * (c / Real.pi) ^ (t + 1) * (riemannZeta ((t + 1 : ℝ) : ℂ)).re +
          K2 * (c / Real.pi) ^ t * (riemannZeta (t : ℂ)).re := hle
    _ < (K1 + 1) * (riemannZeta ((t + 1 : ℝ) : ℂ)).re * (c / Real.pi) ^ (t + 1) +
          (K2 + 1) * (riemannZeta (t : ℂ)).re * (c / Real.pi) ^ t := by
        nlinarith [mul_pos hz1 hpow1, mul_pos hz2 hpow2]

private lemma riemannZeta_ofReal_re_antitone {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (riemannZeta (q : ℂ)).re ≤ (riemannZeta (p : ℂ)).re := by
  rw [riemannZeta_ofReal_re_eq_tsum hp, riemannZeta_ofReal_re_eq_tsum (lt_of_lt_of_le hp hpq)]
  refine (Real.summable_one_div_nat_rpow.mpr (lt_of_lt_of_le hp hpq)).tsum_le_tsum
    (fun n ↦ ?_) (Real.summable_one_div_nat_rpow.mpr hp)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [(by linarith : p ≠ 0), (by linarith : q ≠ 0)]
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hn1 hpq)

/-- **Corollary `\label{decay_1}` (uniform exponential decay bound):**
If `x_0 < 0` and `c < π` (with `b > 0`, `c > 0`, `c * exp b > 1`), then there exist constants
`C > 0` and `μ > 0` independent of `t` (with `C` proportional to `initSupNorm φ`) such that
for every `φ` continuous on `[-1, 0]` and every `t ≥ 0`:
`|linearDelaySol b c φ 0 t| ≤ C * initSupNorm φ * exp (-μ * t)` (in particular, exponential
decay holds uniformly across initial histories with bounded `initSupNorm φ`). -/
theorem linearDelaySol_exp_decay_uniform {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0) (hcpi : c < Real.pi) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧
      ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc (-1) 0) →
        ∀ t ≥ 0, |linearDelaySol b c φ (fun _ ↦ 0) t| ≤ C * initSupNorm φ * Real.exp (-μ * t) := by
  set m := principalCutoff b c
  set x₀ := charRootRe b c 0
  set μ := min |x₀| (Real.log (Real.pi / c))
  have hμ_pos : 0 < μ := lt_min (abs_pos.mpr hx₀.ne) (Real.log_pos ((one_lt_div hc).mpr hcpi))
  let wTerm : ℕ → ℝ := fun n ↦
    if n < m then 2 * ((c * |x₀|)⁻¹ + 1) else 2 * (auxParamE b c)⁻¹ * (c⁻¹ + b⁻¹)
  have hw_nn : ∀ n, 0 ≤ wTerm n := fun n ↦ by
    dsimp only [wTerm]; split_ifs
    · positivity
    · have := (auxParamE_pos hB).le; positivity
  set C_pr := ∑ n ∈ Finset.range (m + 1), wTerm n
  have hE_pos := auxParamE_pos hB
  set Z2 := (riemannZeta ((2 : ℝ) : ℂ)).re
  have hZ2_pos : 0 < Z2 := by
    dsimp only [Z2]; rw [riemannZeta_ofReal_re_eq_tsum (by norm_num)]
    exact (Real.summable_one_div_nat_rpow.mpr (by norm_num)).tsum_pos
      (fun _ ↦ by positivity) 1 (by simp)
  set C_rm := 2 * (auxParamE b c)⁻¹ * Z2 * (c⁻¹ * (c / Real.pi) + b⁻¹)
  set C₀ := linearDelayInitNorm b c (fun _ ↦ 1)
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]; rw [linearDelayInitNorm_def]
    have hint : 0 ≤ ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |(1 : ℝ)| :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
    positivity
  set C_init := C₀ * Real.exp (2 * max ((c * Real.exp b - b) + μ) 0)
  set C := max C_init (C_pr + C_rm) + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (le_trans (by positivity : 0 ≤ C_init) (le_max_left _ _)) zero_lt_one
  refine ⟨C, μ, hC_pos, hμ_pos, fun {φ} hφ t ht ↦ ?_⟩
  have hnnφ := initSupNorm_nonneg φ
  rcases le_or_gt t 2 with ht2 | ht2
  · have hsol := isNonHomLinearDelaySol_linearDelaySol (b := b) (c := c) hφ
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
    have hbd := homLinearDelay_bound hc.le hφ hsol ht
    have hinit_le : linearDelayInitNorm b c φ ≤ C₀ * initSupNorm φ := by
      dsimp only [C₀]; rw [linearDelayInitNorm_def, linearDelayInitNorm_def]
      have hφ0 := abs_zero_le_initSupNorm hφ
      have hint_le : (∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s|) ≤
          initSupNorm φ * ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |(1 : ℝ)| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((Continuous.continuousOn (by fun_prop)).mul
            (continuous_abs.comp_continuousOn hφ)).intervalIntegrable_of_Icc (by norm_num))
          ((Continuous.continuousOn (by fun_prop)).intervalIntegrable) fun s hs ↦ ?_
        calc Real.exp (b * s) * |φ s|
            ≤ Real.exp (b * s) * initSupNorm φ :=
              mul_le_mul_of_nonneg_left (abs_le_initSupNorm hφ hs) (Real.exp_pos _).le
          _ = initSupNorm φ * (Real.exp (b * s) * |(1 : ℝ)|) := by simp [mul_comm]
      calc |φ 0| + c * Real.exp b * ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s|
          ≤ initSupNorm φ * |(1 : ℝ)| + c * Real.exp b *
              (initSupNorm φ * ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |(1 : ℝ)|) := by
            gcongr; simpa using hφ0
        _ = (|(1 : ℝ)| + c * Real.exp b * ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |(1 : ℝ)|) *
              initSupNorm φ := by ring
    have hexp_shift : Real.exp ((c * Real.exp b - b) * t) ≤
        Real.exp (2 * max ((c * Real.exp b - b) + μ) 0) * Real.exp (-μ * t) := by
      have harg : (c * Real.exp b - b) * t + μ * t ≤ 2 * max ((c * Real.exp b - b) + μ) 0 := by
        calc (c * Real.exp b - b) * t + μ * t = ((c * Real.exp b - b) + μ) * t := by ring
          _ ≤ max ((c * Real.exp b - b) + μ) 0 * t :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) ht
          _ ≤ max ((c * Real.exp b - b) + μ) 0 * 2 :=
              mul_le_mul_of_nonneg_left ht2 (le_max_right _ _)
          _ = 2 * max ((c * Real.exp b - b) + μ) 0 := by ring
      calc Real.exp ((c * Real.exp b - b) * t)
          = Real.exp (((c * Real.exp b - b) * t + μ * t) + -(μ * t)) := by congr 1; ring
        _ = Real.exp ((c * Real.exp b - b) * t + μ * t) * Real.exp (-μ * t) := by
            rw [Real.exp_add, neg_mul]
        _ ≤ Real.exp (2 * max ((c * Real.exp b - b) + μ) 0) * Real.exp (-μ * t) := by gcongr
    calc |linearDelaySol b c φ (fun _ ↦ 0) t|
        ≤ linearDelayInitNorm b c φ * Real.exp ((c * Real.exp b - b) * t) := hbd
      _ ≤ (C₀ * initSupNorm φ) *
            (Real.exp (2 * max ((c * Real.exp b - b) + μ) 0) * Real.exp (-μ * t)) :=
          mul_le_mul hinit_le hexp_shift (Real.exp_pos _).le (mul_nonneg hC₀_pos.le hnnφ)
      _ = C_init * initSupNorm φ * Real.exp (-μ * t) := by dsimp only [C_init]; ring
      _ ≤ C * initSupNorm φ * Real.exp (-μ * t) := by
          gcongr; exact (le_max_left _ _).trans (by linarith)
  · have ht1 : 1 < t := by linarith
    rw [linearDelaySol_eq_principalPart_add_remainderPart hb hc hB hφ ht1]
    have hpr : |principalPart b c φ t| ≤ C_pr * initSupNorm φ * Real.exp (-μ * t) := by
      have hsum_bd :
          |principalPart b c φ t| ≤ ∑ n ∈ Finset.range (m + 1), |charModeTerm b c φ n t| := by
        rw [principalPart_apply]; exact Finset.abs_sum_le_sum_abs _ _
      have hterm_bd : ∀ n ∈ Finset.range (m + 1),
          |charModeTerm b c φ n t| ≤ wTerm n * initSupNorm φ * Real.exp (-μ * t) := by
        intro n _
        have hx_neg : charRootRe b c n < 0 :=
          lt_of_le_of_lt ((charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)) hx₀
        have h_abs_n : |charRootRe b c n| = -charRootRe b c n := abs_of_neg hx_neg
        have h_abs_ge : |x₀| ≤ |charRootRe b c n| := by
          rw [abs_of_neg hx₀, h_abs_n]
          linarith [(charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)]
        have hμ_le : μ ≤ |charRootRe b c n| := (min_le_left _ _).trans h_abs_ge
        have hexp_le : Real.exp (-|charRootRe b c n| * t) ≤ Real.exp (-μ * t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hamp_bd : charModeAmp b c φ n ≤ wTerm n * initSupNorm φ := by
          have hφ0 := abs_zero_le_initSupNorm hφ
          have hexp1 : Real.exp (-|charRootRe b c n|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
          dsimp only [wTerm]; split_ifs with hnm
          · have hle := half_charModeAmp_le_of_nonneg hb hc hB hx₀ hφ
              ((zero_le_charRootRe_add_iff hb hc hB n).mpr hnm)
            have h1 : (c * |x₀|)⁻¹ * Real.exp (-|charRootRe b c n|) * |φ 0| ≤
                (c * |x₀|)⁻¹ * 1 * initSupNorm φ := by gcongr
            linarith
          · have hle := half_charModeAmp_le_of_neg hb hc hB hφ
              ((charRootRe_add_lt_zero_iff hb hc hB n).mpr (not_lt.mp hnm))
            have h1 : c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n|) ≤ c⁻¹ * initSupNorm φ * 1 := by
              gcongr
            have hE : 0 ≤ (auxParamE b c)⁻¹ := (inv_pos.mpr hE_pos).le
            have h2 : (auxParamE b c)⁻¹ *
                  (c⁻¹ * |φ 0| * Real.exp (-|charRootRe b c n|) + b⁻¹ * initSupNorm φ) ≤
                (auxParamE b c)⁻¹ * (c⁻¹ * initSupNorm φ + b⁻¹ * initSupNorm φ) :=
              mul_le_mul_of_nonneg_left (by linarith) hE
            linarith
        calc |charModeTerm b c φ n t|
            ≤ charModeAmp b c φ n * Real.exp (charRootRe b c n * t) :=
              abs_charModeTerm_le_half_amp n t
          _ = charModeAmp b c φ n * Real.exp (-|charRootRe b c n| * t) := by rw [h_abs_n, neg_neg]
          _ ≤ (wTerm n * initSupNorm φ) * Real.exp (-|charRootRe b c n| * t) := by gcongr
          _ ≤ (wTerm n * initSupNorm φ) * Real.exp (-μ * t) :=
              mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (hw_nn n) hnnφ)
      calc |principalPart b c φ t|
          ≤ ∑ n ∈ Finset.range (m + 1), |charModeTerm b c φ n t| := hsum_bd
        _ ≤ ∑ n ∈ Finset.range (m + 1), wTerm n * initSupNorm φ * Real.exp (-μ * t) :=
            Finset.sum_le_sum hterm_bd
        _ = C_pr * initSupNorm φ * Real.exp (-μ * t) := by
            simp_rw [mul_assoc, ← Finset.sum_mul]; dsimp only [C_pr]
    have hrm : |remainderPart b c φ t| ≤ C_rm * initSupNorm φ * Real.exp (-μ * t) := by
      have hcp_pos : 0 < c / Real.pi := div_pos hc Real.pi_pos
      have hpow_eq : (c / Real.pi) ^ t = Real.exp (-Real.log (Real.pi / c) * t) := by
        rw [Real.rpow_def_of_pos hcp_pos, show c / Real.pi = (Real.pi / c)⁻¹ by rw [inv_div],
          Real.log_inv, neg_mul]
      have hpow_le : (c / Real.pi) ^ t ≤ Real.exp (-μ * t) := by
        rw [hpow_eq]
        exact Real.exp_le_exp.mpr (by nlinarith [min_le_right |x₀| (Real.log (Real.pi / c))])
      have hpow1_le : (c / Real.pi) ^ (t + 1) ≤ (c / Real.pi) * Real.exp (-μ * t) := by
        rw [Real.rpow_add hcp_pos, Real.rpow_one, mul_comm ((c / Real.pi) ^ t)]
        exact mul_le_mul_of_nonneg_left hpow_le hcp_pos.le
      have hZ_t := riemannZeta_ofReal_re_antitone (by norm_num : (1 : ℝ) < 2) ht2.le
      have hZ_t1 :=
        riemannZeta_ofReal_re_antitone (by norm_num : (1 : ℝ) < 2) (by linarith : 2 ≤ t + 1)
      have hZ_t_nn : 0 ≤ (riemannZeta (t : ℂ)).re := by
        rw [riemannZeta_ofReal_re_eq_tsum (by linarith)]; exact tsum_nonneg fun _ ↦ by positivity
      have hZ_t1_nn : 0 ≤ (riemannZeta ((t + 1 : ℝ) : ℂ)).re := by
        rw [riemannZeta_ofReal_re_eq_tsum (by linarith)]; exact tsum_nonneg fun _ ↦ by positivity
      have hφ0 := abs_zero_le_initSupNorm hφ
      have hrm_aux := remainderPart_abs_le_aux hb hc hB hφ ht1
      have h_b1 : 2 * (auxParamE b c)⁻¹ * c⁻¹ * |φ 0| *
            (c / Real.pi) ^ (t + 1) * (riemannZeta ((t + 1 : ℝ) : ℂ)).re ≤
          2 * (auxParamE b c)⁻¹ * Z2 * (c⁻¹ * (c / Real.pi)) *
            initSupNorm φ * Real.exp (-μ * t) := by
        calc 2 * (auxParamE b c)⁻¹ * c⁻¹ * |φ 0| *
              (c / Real.pi) ^ (t + 1) * (riemannZeta ((t + 1 : ℝ) : ℂ)).re
            ≤ 2 * (auxParamE b c)⁻¹ * c⁻¹ * initSupNorm φ *
                ((c / Real.pi) * Real.exp (-μ * t)) * Z2 := by gcongr
          _ = _ := by ring
      have h_b2 : 2 * (auxParamE b c)⁻¹ * b⁻¹ * initSupNorm φ *
            (c / Real.pi) ^ t * (riemannZeta (t : ℂ)).re ≤
          2 * (auxParamE b c)⁻¹ * Z2 * b⁻¹ * initSupNorm φ * Real.exp (-μ * t) := by
        calc 2 * (auxParamE b c)⁻¹ * b⁻¹ * initSupNorm φ *
              (c / Real.pi) ^ t * (riemannZeta (t : ℂ)).re
            ≤ 2 * (auxParamE b c)⁻¹ * b⁻¹ * initSupNorm φ * Real.exp (-μ * t) * Z2 := by gcongr
          _ = _ := by ring
      have h_sum := add_le_add h_b1 h_b2
      have h_eq : 2 * (auxParamE b c)⁻¹ * Z2 * (c⁻¹ * (c / Real.pi)) *
            initSupNorm φ * Real.exp (-μ * t) +
          2 * (auxParamE b c)⁻¹ * Z2 * b⁻¹ * initSupNorm φ * Real.exp (-μ * t) =
          C_rm * initSupNorm φ * Real.exp (-μ * t) := by dsimp only [C_rm]; ring
      exact hrm_aux.trans (h_sum.trans_eq h_eq)
    calc |principalPart b c φ t + remainderPart b c φ t|
        ≤ |principalPart b c φ t| + |remainderPart b c φ t| := abs_add_le _ _
      _ ≤ C_pr * initSupNorm φ * Real.exp (-μ * t) +
            C_rm * initSupNorm φ * Real.exp (-μ * t) := add_le_add hpr hrm
      _ = (C_pr + C_rm) * initSupNorm φ * Real.exp (-μ * t) := by ring
      _ ≤ C * initSupNorm φ * Real.exp (-μ * t) := by
          gcongr; exact (le_max_right _ _).trans (by linarith)

/-- **Corollary `\label{decay_1}` (pointwise exponential convergence to `0`):**
If `b > 0`, `c > 0`, `c * exp b > 1`, `x_0 < 0`, `c < π`, and `φ` is continuous on `[-1, 0]`,
then `linearDelaySol b c φ 0 t → 0` as `t → ∞`. -/
theorem linearDelaySol_tendsto_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0) (hcpi : c < Real.pi)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0)) :
    Tendsto (fun t ↦ linearDelaySol b c φ (fun _ ↦ 0) t) atTop (𝓝 0) := by
  obtain ⟨C, μ, _, hμ, hbd⟩ := linearDelaySol_exp_decay_uniform hb hc hB hx₀ hcpi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ ↦ C * initSupNorm φ * Real.exp (-μ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))).const_mul (C * initSupNorm φ)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by simpa [Real.norm_eq_abs] using hbd hφ t ht)
    hlim

/-- **Corollary `\label{decay_1}` (uniform exponential decay over bounded initial histories):**
For any bound `R ≥ 0`, `linearDelaySol b c φ 0 t → 0` uniformly across all `φ` continuous on
`[-1, 0]` with `initSupNorm φ ≤ R`. -/
theorem linearDelaySol_uniform_tendsto_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0) (hcpi : c < Real.pi) (R : ℝ) :
    ∀ ε > 0, ∃ T : ℝ, ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc (-1) 0) → initSupNorm φ ≤ R →
      ∀ t ≥ T, |linearDelaySol b c φ (fun _ ↦ 0) t| < ε := by
  obtain ⟨C, μ, hC, hμ, hbd⟩ := linearDelaySol_exp_decay_uniform hb hc hB hx₀ hcpi
  intro ε hε
  set K := C * max R 1
  have hK : 0 < K := by positivity
  have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (-μ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))).const_mul K
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨max T₀ 0, fun {φ} hφ hφR t ht ↦ ?_⟩
  have h1 := hbd hφ t (le_trans (le_max_right _ _) ht)
  have h2 : C * initSupNorm φ * Real.exp (-μ * t) ≤ K * Real.exp (-μ * t) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (hφR.trans (le_max_left _ _)) hC.le
  exact lt_of_le_of_lt (h1.trans h2) (hT₀ t (le_trans (le_max_left _ _) ht))

end Papers.arxiv_2206_03133

end
