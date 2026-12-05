module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.ExplicitFormulaBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Rectangle

/-!
# Unconditional Truncated Riesz-Smoothed Explicit Formula

This module proves `StandardLData.exists_rieszPsi1C_truncated_explicit_formula`, deriving an
unconditional truncated Riesz-smoothed explicit formula with explicit finite zero sum over
`|Im ρ| ≤ T`, `‖ρ‖ ≥ 1/2`, absorbing `logDeriv Λ₀ 0 * x` and `‖ρ‖ < 1/2` zeros (including the
dual of any Siegel zero) into `O(x^(3/2) * log(x + 2) * (log N + d))`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real
open scoped BigOperators Interval

namespace Papers.arxiv_2202_07961

namespace StandardLData

private lemma norm_residue_gammaPolarPart_rieszFactor_le {C_G : ℝ}
    (hCG : ∀ (L : StandardLData) (g : ℂ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ z ∈ Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I) ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I),
        z ≠ 0 → AnalyticAt ℂ g z) →
      MeromorphicAt g 0 →
      (∀ z ∈ frontier (Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I)
        ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I)), ‖g z‖ ≤ M) →
      ‖TauCeti.Contour.residue (fun z => gammaPolarPart L z * g z) 0‖ ≤
        C_G * M * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)))
    (L : StandardLData) {x : ℝ} (hx1 : 1 ≤ x) :
    ‖TauCeti.Contour.residue
        (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) 0‖ ≤
      C_G * (8 * x ^ (3 / 2 : ℝ)) * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h1r : (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I : ℂ).re = -(1 / 4 : ℝ) := by simp
  have h2r : ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I : ℂ).re = 1 / 4 := by simp
  have h1i : (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I : ℂ).im = -(1 / 4 : ℝ) := by simp
  have h2i : ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I : ℂ).im = 1 / 4 := by simp
  have hrect_info : ∀ z ∈ Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I)
      ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I), -(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 1 / 4 := by
    intro z hz
    rw [Complex.mem_rectangle_iff (by rw [h1r, h2r]; norm_num) (by rw [h1i, h2i]; norm_num),
      h1r, h2r] at hz
    exact hz.1
  refine hCG L (fun z => (x : ℂ) ^ (z + 1) / (z * (z + 1))) (8 * x ^ (3 / 2 : ℝ)) (by positivity)
    (fun z hz hz0 => ?_) (meromorphicAt_rieszFactor hx0 0) (fun z hz => ?_)
  · have hre := hrect_info z hz
    exact rieszFactor_analyticAt hx0 hz0 (fun h => by subst h; norm_num at hre)
  · have hre := hrect_info z ((Complex.isClosed_rectangle _ _).frontier_subset hz)
    have hnorm : (1 / 4 : ℝ) ≤ ‖z‖ := by
      rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
        Complex.mem_reProdIm] at hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h1r, h2r, h1i, h2i] at hz
      rcases hz with ⟨_, him⟩ | ⟨hre', _⟩
      · have : |z.im| = 1 / 4 := by rcases him with h | h <;> rw [h] <;> norm_num
        linarith [Complex.abs_im_le_norm z]
      · have : |z.re| = 1 / 4 := by rcases hre' with h | h <;> rw [h] <;> norm_num
        linarith [Complex.abs_re_le_norm z]
    have hnorm1 : (3 / 4 : ℝ) ≤ ‖z + 1‖ := by
      have := Complex.abs_re_le_norm (z + 1)
      have hre1 : (z + 1).re = z.re + 1 := by simp
      rw [hre1, abs_of_pos (by linarith [hre.1])] at this; linarith [hre.1]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hpow : x ^ (z + 1).re ≤ x ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by simp; linarith [hre.2])
    have hnn : 0 ≤ x ^ (3 / 2 : ℝ) := by positivity
    calc x ^ (z + 1).re / (‖z‖ * ‖z + 1‖) ≤ x ^ (3 / 2 : ℝ) / ((1 / 4 : ℝ) * (3 / 4 : ℝ)) :=
          div_le_div₀ (by positivity) hpow (by norm_num)
            (mul_le_mul hnorm hnorm1 (by norm_num) (norm_nonneg _))
      _ ≤ 8 * x ^ (3 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) * (3 / 4) = 3 / 16 by norm_num]; linarith

private lemma summable_logDeriv_zero_shift (L : StandardLData) {x : ℝ} (hx0 : 0 < x)
    (hsum_Z : Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      (L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) :
    Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      -((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ)) := by
  let f2 : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℂ := fun ρ =>
    -((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ))
  have hfin : ({ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support |
      ‖(ρ : ℂ)‖ < 1 / 2}).Finite :=
    (L.finite_zeros_im_le (1 / 2)).preimage Subtype.val_injective.injOn |>.subset fun ρ hρ => by
      refine ⟨(L.zeroOrder_ne_zero_iff ρ).mp ?_, (Complex.abs_im_le_norm (ρ : ℂ)).trans hρ.le⟩
      intro h0
      have hdiv_nn : 0 ≤ MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ :=
        L.divisor_nonneg ρ
      have hdiv0 : MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ = 0 := by
        rw [zeroOrder_eq_toNat] at h0; omega
      exact Function.mem_support.mp ρ.2 hdiv0
  have hsum_small : Summable fun ρ :
      (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      if ‖(ρ : ℂ)‖ < 1 / 2 then ‖f2 ρ‖ else 0 :=
    summable_of_ne_finset_zero (s := hfin.toFinset) fun ρ hρ => by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hρ
      simp only [hρ, ↓reduceIte]
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
    (hsum_small.add (hsum_Z.mul_left (8 * x))))
  by_cases hlt : ‖(ρ : ℂ)‖ < 1 / 2
  · simp only [hlt, ↓reduceIte]
    have : 0 ≤ 8 * x * ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by positivity
    linarith
  · simp only [hlt, ↓reduceIte, zero_add]
    push Not at hlt
    by_cases hord : L.zeroOrder ρ = 0
    · simp [hord]
    · have hstrip := L.re_mem_Ioo_of_zero ((L.zeroOrder_ne_zero_iff ρ).mp hord)
      have hne0 : (0 : ℂ) - ρ ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith [hstrip.1]
      have hne2 : (2 : ℂ) - ρ ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith [hstrip.2]
      have hfrac : 1 / ((0 : ℂ) - ρ) - 1 / ((2 : ℂ) - ρ) =
          (2 : ℂ) / (((0 : ℂ) - ρ) * ((2 : ℂ) - ρ)) := by
        field_simp [hne0, hne2]; ring
      rw [norm_neg, hfrac, norm_mul, norm_mul, Complex.norm_natCast, norm_div, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      have hprod : (1 + (0 - (ρ : ℂ).im) ^ 2) / 4 ≤ ‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖ := by
        have h1 : (1 / 2 : ℝ) ≤ ‖(0 : ℂ) - ρ‖ := by simpa using hlt
        have h2 : (1 : ℝ) ≤ ‖(2 : ℂ) - ρ‖ := by
          have := Complex.abs_re_le_norm ((2 : ℂ) - ρ)
          have hre : ((2 : ℂ) - ρ).re = 2 - (ρ : ℂ).re := by simp
          rw [hre, abs_of_pos (by linarith [hstrip.2])] at this; linarith [hstrip.2]
        have h3 : |(ρ : ℂ).im| ≤ ‖(0 : ℂ) - ρ‖ := by
          simpa using Complex.abs_im_le_norm ((0 : ℂ) - ρ)
        have h4 : |(ρ : ℂ).im| ≤ ‖(2 : ℂ) - ρ‖ := by
          simpa using Complex.abs_im_le_norm ((2 : ℂ) - ρ)
        have hsq : (ρ : ℂ).im ^ 2 ≤ ‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖ := by
          rw [← sq_abs, sq]; exact mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _)
        have hhalf : (1 / 2 : ℝ) ≤ ‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖ := by nlinarith
        nlinarith
      have hdiv : 2 / (‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖) ≤ 8 / (1 + (0 - (ρ : ℂ).im) ^ 2) := by
        rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hne0) (norm_pos_iff.mpr hne2))
          (by positivity)]
        linarith
      calc (L.zeroOrder ρ : ℝ) * (2 / (‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖)) * x
          ≤ (L.zeroOrder ρ : ℝ) * (8 / (1 + (0 - (ρ : ℂ).im) ^ 2)) * x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)) hx0.le
        _ = _ := by ring

private lemma norm_truncated_term_le (L : StandardLData) {x T : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support) :
    ‖(if (ρ : ℂ) ∈ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) then (0 : ℂ)
        else -((L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))) +
      (-((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ)))‖ ≤
      (if T < |(ρ : ℂ).im| then x ^ 2 * ((L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2) else 0) +
      20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
        ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x + 2) := by
    have : Real.exp 1 ≤ x + 2 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (x + 2) := Real.log_le_log (Real.exp_pos 1) this
  have hlogx_le : Real.log x ≤ Real.log (x + 2) := Real.log_le_log hx0 (by linarith)
  have hx32_ge_x : x ≤ x ^ (3 / 2 : ℝ) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  by_cases hord : L.zeroOrder ρ = 0
  · simp [hord]
  · have hρ0 := (L.zeroOrder_ne_zero_iff ρ).mp hord
    have hstrip := L.re_mem_Ioo_of_zero hρ0
    have hρ_ne0 : (ρ : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hstrip.1]
    have hρ_ne1 : (ρ : ℂ) + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hstrip.1]
    have hne2 : (2 : ℂ) - ρ ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hstrip.2]
    by_cases hsmall : ‖(ρ : ℂ)‖ < 1 / 2
    · have hnotZ : (ρ : ℂ) ∉ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) := by
        simp only [Finset.mem_filter]; intro h; linarith [h.2]
      have hnotT : ¬ T < |(ρ : ℂ).im| := by
        have := (Complex.abs_im_le_norm (ρ : ℂ)).trans hsmall.le; linarith
      simp only [hnotZ, hnotT, ↓reduceIte, zero_add]
      have hcomb :
          -((L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) +
          -((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ)) =
          (L.zeroOrder ρ : ℂ) * (x : ℂ) *
            (-(((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ)) + (x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) + 1) +
              1 / ((2 : ℂ) - ρ)) := by
        have hcp : (x : ℂ) ^ ((ρ : ℂ) + 1) = (x : ℂ) * (x : ℂ) ^ (ρ : ℂ) := by
          rw [cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne'), cpow_one, mul_comm]
        rw [hcp]
        field_simp [hρ_ne0, hρ_ne1, hne2]
        ring
      rw [hcomb, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0]
      have hre_le : (ρ : ℂ).re ≤ 1 / 2 :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm (ρ : ℂ)).trans hsmall.le)
      have h1 : ‖-(((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ))‖ ≤ Real.sqrt x * Real.log (x + 2) := by
        rw [norm_neg]
        have hA := norm_cpow_sub_one_div_le hx1 hρ_ne0 hstrip.1.le
        have hB : x ^ (ρ : ℂ).re ≤ Real.sqrt x := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 hre_le
        exact hA.trans (mul_le_mul hB hlogx_le (Real.log_nonneg hx1) (by positivity))
      have h2 : ‖(x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) + 1)‖ ≤ 2 * Real.sqrt x := by
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hnum : x ^ (ρ : ℂ).re ≤ Real.sqrt x := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 hre_le
        have hden : (1 / 2 : ℝ) ≤ ‖(ρ : ℂ) + 1‖ := by
          have := Complex.abs_re_le_norm ((ρ : ℂ) + 1)
          have hre1 : ((ρ : ℂ) + 1).re = (ρ : ℂ).re + 1 := by simp
          rw [hre1, abs_of_pos (by linarith [hstrip.1])] at this; linarith [hstrip.1]
        calc x ^ (ρ : ℂ).re / ‖(ρ : ℂ) + 1‖ ≤ Real.sqrt x / (1 / 2 : ℝ) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hden
          _ = 2 * Real.sqrt x := by ring
      have h3 : ‖(1 : ℂ) / ((2 : ℂ) - ρ)‖ ≤ Real.sqrt x := by
        rw [norm_div, norm_one]
        have hden : (1 : ℝ) ≤ ‖(2 : ℂ) - ρ‖ := by
          have := Complex.abs_re_le_norm ((2 : ℂ) - ρ)
          have hre2 : ((2 : ℂ) - ρ).re = 2 - (ρ : ℂ).re := by simp
          rw [hre2, abs_of_pos (by linarith [hstrip.2])] at this; linarith [hstrip.2]
        have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
        calc (1 : ℝ) / ‖(2 : ℂ) - ρ‖ ≤ 1 / 1 :=
              div_le_div_of_nonneg_left zero_le_one zero_lt_one hden
          _ ≤ Real.sqrt x := by linarith
      have hsum3 : ‖-(((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ)) + (x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) + 1) +
          1 / ((2 : ℂ) - ρ)‖ ≤ 4 * Real.sqrt x * Real.log (x + 2) := by
        have ht1 := norm_add_le
          (-(((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ)) + (x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) + 1))
          (1 / ((2 : ℂ) - ρ))
        have ht2 := norm_add_le (-(((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ)))
          ((x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) + 1))
        have h3sq : 3 * Real.sqrt x ≤ 3 * Real.sqrt x * Real.log (x + 2) := by
          have hnn : 0 ≤ 3 * Real.sqrt x := by positivity
          nlinarith
        linarith
      have hden_le : 1 + (0 - (ρ : ℂ).im) ^ 2 ≤ 2 := by
        have : |(ρ : ℂ).im| ≤ 1 / 2 := (Complex.abs_im_le_norm (ρ : ℂ)).trans hsmall.le
        have hsq : (ρ : ℂ).im ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (ρ : ℂ).im]
        linarith
      have hx32_eq : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0,
          Real.rpow_one]
      have h1_div : (1 : ℝ) ≤ 2 / (1 + (0 - (ρ : ℂ).im) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hord_mul : (L.zeroOrder ρ : ℝ) ≤
          (L.zeroOrder ρ : ℝ) * (2 / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
        have hnn : (0 : ℝ) ≤ L.zeroOrder ρ := Nat.cast_nonneg _
        nlinarith
      calc (L.zeroOrder ρ : ℝ) * x *
            ‖-(((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ)) + (x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) + 1) +
              1 / ((2 : ℂ) - ρ)‖
          ≤ (L.zeroOrder ρ : ℝ) * x * (4 * Real.sqrt x * Real.log (x + 2)) :=
            mul_le_mul_of_nonneg_left hsum3 (by positivity)
        _ = 4 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (L.zeroOrder ρ : ℝ) := by
            rw [← hx32_eq]; ring
        _ ≤ 4 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
              ((L.zeroOrder ρ : ℝ) * (2 / (1 + (0 - (ρ : ℂ).im) ^ 2))) :=
            mul_le_mul_of_nonneg_left hord_mul (by positivity)
        _ = 8 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
              ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by ring
        _ ≤ 20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
              ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
            have hnn : 0 ≤ x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
                ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by positivity
            nlinarith
    · push Not at hsmall
      have hf2_le : ‖-((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ))‖ ≤
          20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
            ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
        have hfrac : 1 / ((0 : ℂ) - ρ) - 1 / ((2 : ℂ) - ρ) =
            (2 : ℂ) / (((0 : ℂ) - ρ) * ((2 : ℂ) - ρ)) := by
          field_simp [show (0 : ℂ) - ρ ≠ 0 by simpa using hρ_ne0, hne2]; ring
        rw [norm_neg, hfrac, norm_mul, norm_mul, Complex.norm_natCast, norm_div, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        have hprod : (1 + (0 - (ρ : ℂ).im) ^ 2) / 4 ≤ ‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖ := by
          have h1 : (1 / 2 : ℝ) ≤ ‖(0 : ℂ) - ρ‖ := by simpa using hsmall
          have h2 : (1 : ℝ) ≤ ‖(2 : ℂ) - ρ‖ := by
            have := Complex.abs_re_le_norm ((2 : ℂ) - ρ)
            have hre : ((2 : ℂ) - ρ).re = 2 - (ρ : ℂ).re := by simp
            rw [hre, abs_of_pos (by linarith [hstrip.2])] at this; linarith [hstrip.2]
          have h3 : |(ρ : ℂ).im| ≤ ‖(0 : ℂ) - ρ‖ := by
            simpa using Complex.abs_im_le_norm ((0 : ℂ) - ρ)
          have h4 : |(ρ : ℂ).im| ≤ ‖(2 : ℂ) - ρ‖ := by
            simpa using Complex.abs_im_le_norm ((2 : ℂ) - ρ)
          have hsq : (ρ : ℂ).im ^ 2 ≤ ‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖ := by
            rw [← sq_abs, sq]; exact mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _)
          have hhalf : (1 / 2 : ℝ) ≤ ‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖ := by nlinarith
          nlinarith
        have hdiv : 2 / (‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖) ≤ 8 / (1 + (0 - (ρ : ℂ).im) ^ 2) := by
          rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr (by simpa using hρ_ne0))
            (norm_pos_iff.mpr hne2)) (by positivity)]
          linarith
        have hx_le : 8 * x ≤ 20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) := by nlinarith
        calc (L.zeroOrder ρ : ℝ) * (2 / (‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖)) * x
            ≤ (L.zeroOrder ρ : ℝ) * (8 / (1 + (0 - (ρ : ℂ).im) ^ 2)) * x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)) hx0.le
          _ = (8 * x) * ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by ring
          _ ≤ (20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2)) *
                ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) :=
              mul_le_mul_of_nonneg_right hx_le (by positivity)
      have hf1_le :
          ‖if (ρ : ℂ) ∈ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) then (0 : ℂ)
            else -((L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ≤
          if T < |(ρ : ℂ).im| then x ^ 2 * ((L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2) else 0 := by
        by_cases hgt : T < |(ρ : ℂ).im|
        · have hnotZ : (ρ : ℂ) ∉ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) := by
            simp only [Finset.mem_filter, mem_zeroFinset_iff]
            intro h; linarith [h.1.2]
          simp only [hnotZ, hgt, ↓reduceIte, norm_neg, norm_mul, Complex.norm_natCast, norm_div,
            Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have hpow : x ^ ((ρ : ℂ) + 1).re ≤ x ^ 2 := by
            rw [← Real.rpow_two]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by simp; linarith [hstrip.2])
          have hden : (ρ : ℂ).im ^ 2 ≤ ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ := by
            have h1 := Complex.abs_im_le_norm (ρ : ℂ)
            have h2 : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ) + 1‖ := by
              simpa using Complex.abs_im_le_norm ((ρ : ℂ) + 1)
            rw [← sq_abs, sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          have him_pos : 0 < (ρ : ℂ).im ^ 2 := by
            rw [← sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le (by linarith) hgt.le)
          have hfrac : x ^ ((ρ : ℂ) + 1).re / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) ≤
              x ^ 2 / (ρ : ℂ).im ^ 2 :=
            div_le_div₀ (by positivity) hpow him_pos hden
          calc (L.zeroOrder ρ : ℝ) * (x ^ ((ρ : ℂ) + 1).re / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖))
              ≤ (L.zeroOrder ρ : ℝ) * (x ^ 2 / (ρ : ℂ).im ^ 2) :=
                mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
            _ = _ := by ring
        · have hmemZ : (ρ : ℂ) ∈ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) := by
            simp only [Finset.mem_filter, mem_zeroFinset_iff]
            exact ⟨⟨hρ0, le_of_not_gt hgt⟩, hsmall⟩
          simp only [hmemZ, hgt, ↓reduceIte, norm_zero, le_rfl]
      exact (norm_add_le _ _).trans (add_le_add hf1_le hf2_le)

private lemma norm_tsum_truncated_terms_le (L : StandardLData) {x T C_Z C_B2 : ℝ}
    (hx : 2 ≤ x) (hT : 2 ≤ T) (hCZ_pos : 0 < C_Z)
    (hsum_Z : Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      (L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2))
    (htsum_Z : ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2) ≤
      C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|(0 : ℝ)| + 2)))
    (hCB2_T : (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        if T < |(ρ : ℂ).im| then (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0) ≤
      C_B2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)) / T) :
    ‖∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        ((if (ρ : ℂ) ∈ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) then (0 : ℂ)
          else -((L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))) +
        (-((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ))))‖ ≤
      C_B2 * (x ^ 2 * (Real.log (L.data.conductor : ℕ) +
          (L.data.degree : ℝ) * Real.log (T + 2)) / T) +
      20 * C_Z * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
          (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ))) := by
  let tailFn : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℝ := fun ρ =>
    if T < |(ρ : ℂ).im| then x ^ 2 * ((L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2) else 0
  let mainFn : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℝ := fun ρ =>
    20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
      ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2))
  have hsum_tail : Summable tailFn := by
    refine Summable.of_nonneg_of_le (fun _ => by dsimp only [tailFn]; split_ifs <;> positivity)
      (fun ρ => ?_) (hsum_Z.mul_left (2 * x ^ 2))
    dsimp only [tailFn]; split_ifs with h
    · have him_ge1 : (1 : ℝ) ≤ |(ρ : ℂ).im| := by linarith
      have him_sq_ge1 : (1 : ℝ) ≤ (ρ : ℂ).im ^ 2 := by rw [← sq_abs]; nlinarith
      have him_pos : 0 < (ρ : ℂ).im ^ 2 := by linarith
      have hsq : 1 + (0 - (ρ : ℂ).im) ^ 2 ≤ 2 * (ρ : ℂ).im ^ 2 := by linarith
      have hdiv : (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 ≤
          2 * ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
        rw [mul_div_assoc', div_le_div_iff₀ him_pos (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
      nlinarith [sq_nonneg x]
    · positivity
  have hsum_main : Summable mainFn := hsum_Z.mul_left _
  have hpt : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      ‖(if (ρ : ℂ) ∈ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) then (0 : ℂ)
        else -((L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))) +
      (-((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ)))‖ ≤
      tailFn ρ + mainFn ρ := fun ρ => norm_truncated_term_le L hx hT ρ
  have hsn' : Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      ‖(if (ρ : ℂ) ∈ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) then (0 : ℂ)
        else -((L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))) +
      (-((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ)))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hsum_tail.add hsum_main)
  have ht1 : ∑' ρ, tailFn ρ ≤ C_B2 * (x ^ 2 * (Real.log (L.data.conductor : ℕ) +
      (L.data.degree : ℝ) * Real.log (T + 2)) / T) := by
    have heq : ∑' ρ, tailFn ρ = x ^ 2 *
        ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          if T < |(ρ : ℂ).im| then (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0 := by
      rw [← tsum_mul_left]; congr 1; funext ρ; dsimp only [tailFn]; split_ifs <;> ring
    rw [heq]
    calc x ^ 2 * _ ≤ x ^ 2 * (C_B2 * (Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log (T + 2)) / T) :=
          mul_le_mul_of_nonneg_left hCB2_T (by positivity)
      _ = _ := by ring
  have hlog2_le : Real.log (|(0 : ℝ)| + 2) ≤ 1 := by
    simp only [abs_zero, zero_add]
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
      _ = 1 := Real.log_exp 1
  have ht2 : ∑' ρ, mainFn ρ ≤ 20 * C_Z * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
      (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ))) := by
    have heq : ∑' ρ, mainFn ρ = 20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
        ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2) := tsum_mul_left
    rw [heq]
    have hlogx_nn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
    have hdeg_nn : (0 : ℝ) ≤ L.data.degree := Nat.cast_nonneg _
    have hB_le : Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|(0 : ℝ)| + 2) ≤
        Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) := by nlinarith
    calc 20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
          ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)
        ≤ 20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
            (C_Z * (Real.log (L.data.conductor : ℕ) +
              (L.data.degree : ℝ) * Real.log (|(0 : ℝ)| + 2))) :=
          mul_le_mul_of_nonneg_left htsum_Z (by positivity)
      _ ≤ 20 * x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
            (C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_le hCZ_pos.le) (by positivity)
      _ = _ := by ring
  calc ‖∑' ρ, _‖ ≤ ∑' ρ, ‖_‖ := norm_tsum_le_tsum_norm hsn'
    _ ≤ ∑' ρ, (tailFn ρ + mainFn ρ) := Summable.tsum_le_tsum hpt hsn' (hsum_tail.add hsum_main)
    _ = (∑' ρ, tailFn ρ) + (∑' ρ, mainFn ρ) := hsum_tail.tsum_add hsum_main
    _ ≤ _ := add_le_add ht1 ht2

/-- **Unconditional truncated Riesz-smoothed explicit formula**: for any `StandardLData` record `L`,
`x ≥ 2`, and `T ≥ 2`, keeping all zeros with `|Im ρ| ≤ T` and `‖ρ‖ ≥ 1/2` explicit (and absorbing
`logDeriv Λ₀ 0 * x` together with `‖ρ‖ < 1/2` zeros into the `O(x^(3/2) log(x + 2))` error term)
yields a universal error bound uniform in conductor `N`, degree `d`, `x`, and `T`. -/
theorem exists_rieszPsi1C_truncated_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : StandardLData) {x T : ℝ}, 2 ≤ x → 2 ≤ T →
      ‖rieszPsi1C L.vonMangoldtCoeff x -
        ((L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
          ∑ ρ ∈ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
            (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))‖ ≤
        C * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
              (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) +
            x ^ 2 * (Real.log (L.data.conductor : ℕ) +
              (L.data.degree : ℝ) * Real.log (T + 2)) / T) := by
  obtain ⟨C_2, hC2_pos, hC2⟩ := exists_norm_logDeriv_entireCompletion_two_le
  obtain ⟨C_Z, hCZ_pos, hCZ_tsum⟩ := exists_tsum_zeroOrder_div_one_add_sq_le
  obtain ⟨C_G, hCG_pos, hCG⟩ := exists_norm_residue_gammaPolarPart_mul_zero_le
  obtain ⟨C_V, hCV_pos, hCV⟩ := exists_left_vertical_integrable_and_bound
  obtain ⟨C_B2, hCB2_pos, hCB2⟩ := exists_tsum_zeroOrder_div_im_sq_tail_le
  let C : ℝ := C_2 + 20 * C_Z + 8 * C_G + C_V + C_B2
  refine ⟨C, by positivity, fun L x T hx hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x + 2) := by
    have : Real.exp 1 ≤ x + 2 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (x + 2) := Real.log_le_log (Real.exp_pos 1) this
  have hlog2_le : Real.log (|(0 : ℝ)| + 2) ≤ 1 := by
    simp only [abs_zero, zero_add]
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
      _ = 1 := Real.log_exp 1
  set logN : ℝ := Real.log (L.data.conductor : ℕ)
  set deg : ℝ := (L.data.degree : ℝ)
  have hlogN_nn : 0 ≤ logN := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have hdeg_nn : 0 ≤ deg := Nat.cast_nonneg _
  have hND_nn : 0 ≤ logN + deg := by linarith
  have hx32_ge_x : x ≤ x ^ (3 / 2 : ℝ) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hx32_ge_sq : Real.sqrt x ≤ x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  let Z_main : Finset ℂ := (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖)
  let f1 : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℂ := fun ρ =>
    if (ρ : ℂ) ∈ Z_main then 0
    else -((L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))
  let f2 : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℂ := fun ρ =>
    -((L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) * (x : ℂ))
  have hsum_full := L.summable_zero_rieszTerm hx1
  have hsum_f1 : Summable f1 := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      hsum_full.norm)
    dsimp only [f1]; split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · rw [norm_neg]
  obtain ⟨hsum_Z, htsum_Z⟩ := hCZ_tsum L 0
  have hsum_f2 : Summable f2 := summable_logDeriv_zero_shift L hx0 hsum_Z
  have hsplit_z :
      -(∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) +
        (∑ ρ ∈ Z_main, (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) =
      ∑' ρ, f1 ρ := by
    let F_main : Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support :=
      Z_main.attach.image fun ⟨ρ, hρ⟩ =>
        ⟨ρ, by
          have hρ_zero := ((L.mem_zeroFinset_iff T ρ).mp (Finset.mem_filter.mp hρ).1).1
          have hord := (L.zeroOrder_ne_zero_iff ρ).mpr hρ_zero
          rw [Function.mem_support]; intro hd; simp [zeroOrder_eq_toNat, hd] at hord⟩
    have hsum_F : ∑ ρ ∈ Z_main, (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) =
        ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          if (ρ : ℂ) ∈ Z_main then
            (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))
          else 0 := by
      rw [tsum_eq_sum (s := F_main) (fun ρ hρ => by
        split_ifs with hmem
        · exfalso; apply hρ
          exact Finset.mem_image.mpr ⟨⟨ρ.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
        · rfl)]
      dsimp only [F_main]
      rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
      have h1 : ∑ ρ ∈ Z_main.attach,
            (if (ρ.1 : ℂ) ∈ Z_main then
              (L.zeroOrder ρ.1 : ℂ) * ((x : ℂ) ^ (ρ.1 + 1) / (ρ.1 * (ρ.1 + 1))) else 0) =
          ∑ ρ ∈ Z_main.attach,
            (L.zeroOrder ρ.1 : ℂ) * ((x : ℂ) ^ (ρ.1 + 1) / (ρ.1 * (ρ.1 + 1))) :=
        Finset.sum_congr rfl fun ⟨ρ, hρ⟩ _ => by simp [hρ]
      rw [h1, Finset.sum_attach Z_main
        (fun ρ => (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))]
    have hsum_in : Summable
        (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
          if (ρ : ℂ) ∈ Z_main then
            (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))
          else 0) :=
      summable_of_ne_finset_zero (s := F_main) fun ρ hρ => by
        split_ifs with hmem
        · exfalso
          exact hρ (Finset.mem_image.mpr ⟨⟨ρ.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        · rfl
    rw [hsum_F, ← tsum_neg, ← hsum_full.neg.tsum_add hsum_in]
    congr 1; funext ρ; dsimp only [f1]; split_ifs <;> ring
  have hlog0_eq : -logDeriv L.data.entireCompletion 0 * (x : ℂ) =
      -logDeriv L.data.entireCompletion 2 * (x : ℂ) + ∑' ρ, f2 ρ := by
    have hsub := L.logDeriv_entireCompletion_sub_eq_tsum L.entireCompletion_zero_ne_zero
      (L.nonvanishing_re_ge_one 2 (by simp))
    have h0 : logDeriv L.data.entireCompletion 0 = logDeriv L.data.entireCompletion 2 +
        ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ)) := by
      linear_combination hsub
    rw [h0, neg_add, add_mul, ← tsum_neg, ← tsum_mul_right]
    congr 1; congr 1; funext ρ; dsimp only [f2]; ring
  set Lx : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
    negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
      ((x : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
        (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1)))
  have hexact := L.rieszPsi1C_exact_explicit_formula hx1
  have halg :
      rieszPsi1C L.vonMangoldtCoeff x -
        ((L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
          ∑ ρ ∈ Z_main, (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) =
      (∑' ρ, (f1 ρ + f2 ρ)) - logDeriv L.data.entireCompletion 2 * (x : ℂ) +
      TauCeti.Contour.residue
        (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) 0 + Lx := by
    rw [hexact, hsum_f1.tsum_add hsum_f2]
    linear_combination hsplit_z + hlog0_eq
  rw [halg]
  have hbd_tsum : ‖∑' ρ, (f1 ρ + f2 ρ)‖ ≤
      C_B2 * (x ^ 2 * (logN + deg * Real.log (T + 2)) / T) +
      20 * C_Z * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (logN + deg)) :=
    norm_tsum_truncated_terms_le L hx hT hCZ_pos hsum_Z htsum_Z (hCB2 L (by linarith))
  have hx32_nn : 0 ≤ x ^ (3 / 2 : ℝ) := by positivity
  have hbd_log2 : ‖logDeriv L.data.entireCompletion 2 * (x : ℂ)‖ ≤
      C_2 * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (logN + deg)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have h1 := hC2 L 0
    simp only [ofReal_zero, zero_mul, add_zero] at h1
    have hB_le : logN + deg * Real.log (|(0 : ℝ)| + 2) ≤ logN + deg := by nlinarith
    have h2 : ‖logDeriv L.data.entireCompletion 2‖ * x ≤ C_2 * (logN + deg) * x :=
      mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hB_le hC2_pos.le)) hx0.le
    have hscale : x ≤ x ^ (3 / 2 : ℝ) * Real.log (x + 2) := by nlinarith
    calc ‖logDeriv L.data.entireCompletion 2‖ * x ≤ C_2 * (logN + deg) * x := h2
      _ ≤ C_2 * (logN + deg) * (x ^ (3 / 2 : ℝ) * Real.log (x + 2)) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = C_2 * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (logN + deg)) := by ring
  have hbd_res0 : ‖TauCeti.Contour.residue
        (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) 0‖ ≤
      8 * C_G * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (logN + deg)) := by
    have hres_le := norm_residue_gammaPolarPart_rieszFactor_le hCG L hx1
    have hscale : x ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) * Real.log (x + 2) := by nlinarith
    calc ‖TauCeti.Contour.residue _ 0‖ ≤ C_G * (8 * x ^ (3 / 2 : ℝ)) * (logN + deg) := hres_le
      _ ≤ C_G * (8 * (x ^ (3 / 2 : ℝ) * Real.log (x + 2))) * (logN + deg) := by gcongr
      _ = 8 * C_G * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (logN + deg)) := by ring
  have hbd_Lx : ‖Lx‖ ≤ C_V * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (logN + deg)) := by
    have h1 := (hCV L hx1).2
    have hscale : Real.sqrt x ≤ x ^ (3 / 2 : ℝ) * Real.log (x + 2) := by nlinarith
    calc ‖Lx‖ ≤ C_V * Real.sqrt x * (logN + deg) := h1
      _ ≤ C_V * (x ^ (3 / 2 : ℝ) * Real.log (x + 2)) * (logN + deg) := by gcongr
      _ = _ := by ring
  have htri1 := norm_add_le
    ((∑' ρ, (f1 ρ + f2 ρ)) - logDeriv L.data.entireCompletion 2 * (x : ℂ) +
      TauCeti.Contour.residue
        (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) 0) Lx
  have htri2 := norm_add_le
    ((∑' ρ, (f1 ρ + f2 ρ)) - logDeriv L.data.entireCompletion 2 * (x : ℂ))
    (TauCeti.Contour.residue
      (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) 0)
  have htri3 := norm_sub_le (∑' ρ, (f1 ρ + f2 ρ)) (logDeriv L.data.entireCompletion 2 * (x : ℂ))
  have hA_nn : 0 ≤ x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (logN + deg) := by positivity
  have hB_nn : 0 ≤ x ^ 2 * (logN + deg * Real.log (T + 2)) / T := by
    have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    positivity
  have hB_le : C_B2 * (x ^ 2 * (logN + deg * Real.log (T + 2)) / T) ≤
      C * (x ^ 2 * (logN + deg * Real.log (T + 2)) / T) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hB_nn
  have hA_le : (C_2 + 20 * C_Z + 8 * C_G + C_V) * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
      (logN + deg)) ≤ C * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (logN + deg)) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hA_nn
  linarith

end StandardLData

end Papers.arxiv_2202_07961

end
