module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ShiftingTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Bootstrap Fluctuation Variance Bound

This module formalizes elementary integrability, moment-decay, and Cauchy–Schwarz helpers for
shifting debiasing together with the asymptotic $O(n^{-2}) + O(n^{-5/2})$ upper bound for the
bootstrap fluctuation variance $\mathbb{E}[\delta^2]$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_shiftDelta_sq`:
  asymptotic $O(n^{-2}) + O(n^{-5/2})$ bound for $\mathbb{E}[\delta^2]$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:delta_est}` (§6.2.2): `est_shiftDelta_sq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Elementary Integrability, Moment Decay, and Variance Helpers -/

private lemma sq_le_of_forall_quad_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have hq := h (-(a + 1) / (2 * b))
      rw [hc0, mul_zero, add_zero] at hq
      have h2ne : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by
        field_simp [h2ne]
        ring
      linarith
    rw [hb0, hc0]
    norm_num
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hq := mul_nonneg (h (-b / c)) hc_pos.le
    have hsimp : (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) * c = a * c - b ^ 2 := by
      field_simp [hc0]
      ring
    linarith

/-- Cauchy–Schwarz inequality for Bochner integrals of square-integrable real functions. -/
lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hUV : Integrable (fun z ↦ U z * V z) ν)
    (hU2 : Integrable (fun z ↦ (U z) ^ 2) ν) (hV2 : Integrable (fun z ↦ (V z) ^ 2) ν) :
    (∫ z, U z * V z ∂ν) ^ 2 ≤ (∫ z, (U z) ^ 2 ∂ν) * ∫ z, (V z) ^ 2 ∂ν := by
  refine sq_le_of_forall_quad_nonneg (integral_nonneg fun z ↦ sq_nonneg (V z)) fun t ↦ ?_
  have h1 : Integrable (fun z ↦ 2 * t * (U z * V z)) ν := hUV.const_mul (2 * t)
  have h2 : Integrable (fun z ↦ t ^ 2 * (V z) ^ 2) ν := hV2.const_mul (t ^ 2)
  have h0 : 0 ≤ ∫ z, (U z + t * V z) ^ 2 ∂ν := integral_nonneg fun z ↦ sq_nonneg _
  have hexp : (fun z ↦ (U z + t * V z) ^ 2) =
      fun z ↦ ((U z) ^ 2 + 2 * t * (U z * V z)) + t ^ 2 * (V z) ^ 2 := by
    funext z
    ring
  rw [hexp, integral_add (integrable_add_fn hU2 h1) h2, integral_add hU2 h1,
    integral_const_mul, integral_const_mul] at h0
  exact h0

/-- The pointwise product of two square-integrable measurable functions is integrable. -/
lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) ν) (hg2 : Integrable (fun x ↦ (g x) ^ 2) ν) :
    Integrable (fun x ↦ f x * g x) ν := by
  refine (integrable_add_fn hf2 hg2).mono' (hf.mul hg) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private lemma abs_coord_le_norm_main {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |v a| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v a

private lemma sigma1_nonneg_of_upTo8 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ sigma1 F μ := by
  refine sigma1_nonneg F μ fun a b ↦ ?_
  have h2 := hμ.integrable_norm_sub_xStar_pow (by omega : 2 ≤ 8)
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (abs_coord_le_norm_main (z - xStar μ) a)
    (abs_coord_le_norm_main (z - xStar μ) b) (abs_nonneg _) (norm_nonneg _)

/-- Continuity of the conditional expected shift `x ↦ expectedShiftC F x`. -/
lemma continuous_expectedShiftC {d n : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ expectedShiftC F x) := by
  have hFcont : ContDiff ℝ 4 F := ((hasBoundedFourthDeriv_iff F).mp hF).1
  simp_rw [expectedShiftC_def]
  exact (hFcont.continuous.comp continuous_sampleAvg).sub
    (continuous_bootstrapSingleExpect fun k₀ ↦
      hFcont.continuous.comp (continuous_bootstrapMean k₀))

/-- Square-integrability of `⟪g₀, sampleAvg x - xStar μ⟫_ℝ` under `sampleLaw μ n`. -/
lemma integrable_inner_sampleAvg_sq {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ ^ 2) (sampleLaw μ n) := by
  have h2 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow (by omega : 2 ≤ 8)) le_rfl
  refine (h2.const_mul (‖g₀‖ ^ 2)).mono'
    (((continuous_const.inner (continuous_sampleAvg.sub continuous_const)).pow 2)
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g₀ _) 2

/-- Square-integrability of `(1 / 2) * quadForm H₀ (sampleAvg x - xStar μ)` under
`sampleLaw μ n`. -/
lemma integrable_half_quadForm_sampleAvg_sq {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (H₀ : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) ^ 2) (sampleLaw μ n) := by
  let CH₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |H₀ a b|
  have h4 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow (by omega : 4 ≤ 8)) le_rfl
  have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) ^ 2) :=
    (continuous_const.mul ((continuous_quadForm H₀).comp
      (continuous_sampleAvg.sub continuous_const))).pow 2
  refine (h4.const_mul (((1 / 2 : ℝ) * CH₀) ^ 2)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have hq : |(1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)| ≤
      (1 / 2 : ℝ) * CH₀ * ‖sampleAvg x - xStar μ‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left
      (abs_quadForm_le_sum_abs_mul_norm_sq H₀ (sampleAvg x - xStar μ)) (by norm_num)).trans_eq
      (by ring)
  exact (pow_le_pow_left₀ (abs_nonneg _) hq 2).trans_eq (by ring)

/-- Squaring identity `(r ^ (1 / 2)) ^ 2 = r` for nonnegative real `r`. -/
lemma rpow_one_half_sq {r : ℝ} (hr : 0 ≤ r) : (r ^ ((1 : ℝ) / 2)) ^ 2 = r := by
  rw [← Real.rpow_natCast (r ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hr]
  norm_num

private lemma rpow_neg_half_mul_inv {n : ℝ} (hn : 0 < n) :
    n ^ (-(1 : ℝ) / 2) * n⁻¹ = (n ^ ((3 : ℝ) / 2))⁻¹ := by
  have hneg : n ^ (-(1 : ℝ) / 2) = (n ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hn.le]
  have hr : n ^ ((3 : ℝ) / 2) = n ^ ((1 : ℝ) / 2) * n := by
    conv_rhs => rhs; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn]
    congr 1
    norm_num
  rw [hneg, hr]
  ring

private lemma rpow_half_div_sq {n : ℝ} (hn : 0 < n) :
    n ^ ((1 : ℝ) / 2) / n ^ 2 = (n ^ ((3 : ℝ) / 2))⁻¹ := by
  have h2 : n ^ 2 = n ^ ((1 : ℝ) / 2) * n ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast n 2, ← Real.rpow_add hn]
    congr 1
    norm_num
  have hpos1 : (0 : ℝ) < n ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn _
  rw [h2]
  field_simp [hpos1.ne']

/-- Integrability and integral upper bound for a sum of four integrable functions. -/
lemma integral_four_add_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν)
    (h₃ : Integrable f₃ ν) (h₄ : Integrable f₄ ν)
    {b₁ b₂ b₃ b₄ : ℝ} (hb₁ : ∫ x, f₁ x ∂ν ≤ b₁) (hb₂ : ∫ x, f₂ x ∂ν ≤ b₂)
    (hb₃ : ∫ x, f₃ x ∂ν ≤ b₃) (hb₄ : ∫ x, f₄ x ∂ν ≤ b₄) :
    Integrable (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) ν ∧
      ∫ x, f₁ x + f₂ x + f₃ x + f₄ x ∂ν ≤ b₁ + b₂ + b₃ + b₄ := by
  have hint := integrable_add_fn (integrable_add_fn (integrable_add_fn h₁ h₂) h₃) h₄
  refine ⟨hint, ?_⟩
  rw [integral_add_fn (integrable_add_fn (integrable_add_fn h₁ h₂) h₃) h₄,
    integral_add_fn (integrable_add_fn h₁ h₂) h₃, integral_add_fn h₁ h₂]
  linarith

/-- Integrability and integral upper bound for a sum of five integrable functions. -/
lemma integral_five_add_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ} (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν)
    (h₃ : Integrable f₃ ν) (h₄ : Integrable f₄ ν) (h₅ : Integrable f₅ ν)
    {b₁ b₂ b₃ b₄ b₅ : ℝ} (hb₁ : ∫ x, f₁ x ∂ν ≤ b₁) (hb₂ : ∫ x, f₂ x ∂ν ≤ b₂)
    (hb₃ : ∫ x, f₃ x ∂ν ≤ b₃) (hb₄ : ∫ x, f₄ x ∂ν ≤ b₄) (hb₅ : ∫ x, f₅ x ∂ν ≤ b₅) :
    Integrable (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) ν ∧
      ∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x ∂ν ≤ b₁ + b₂ + b₃ + b₄ + b₅ := by
  have hint := integrable_add_fn
    (integrable_add_fn (integrable_add_fn (integrable_add_fn h₁ h₂) h₃) h₄) h₅
  refine ⟨hint, ?_⟩
  rw [integral_add_fn (integrable_add_fn (integrable_add_fn (integrable_add_fn h₁ h₂) h₃) h₄) h₅,
    integral_add_fn (integrable_add_fn (integrable_add_fn h₁ h₂) h₃) h₄,
    integral_add_fn (integrable_add_fn h₁ h₂) h₃, integral_add_fn h₁ h₂]
  linarith

/-- Asymptotic $O(n^{-5/2})$ decay bound for empirical and sample-average moment products. -/
lemma exists_empirical_sampleAvg_decay {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (p a b : ℕ) (hab1 : 1 ≤ a + b) (hab8 : a + b ≤ 8)
    (hdeg : 5 ≤ 2 * p + b) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((n : ℝ) ^ p)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
          ‖sampleAvg x - xStar μ‖ ^ b)) (sampleLaw μ n) ∧
      ∫ x, ((n : ℝ) ^ p)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
          ‖sampleAvg x - xStar μ‖ ^ b) ∂sampleLaw μ n ≤
        C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C, hC0, h⟩ := integral_empirical_pow_mul_sampleAvg_pow_le μ hμ hab1 hab8
  refine ⟨C, hC0, fun n hn ↦ ⟨(h n hn).1.const_mul _, ?_⟩⟩
  rw [integral_const_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := (h n hn).2
  have hrpow_mul : (n : ℝ) ^ p * (n : ℝ) ^ ((b : ℝ) / 2) =
      (n : ℝ) ^ ((p : ℝ) + (b : ℝ) / 2) := by
    rw [← Real.rpow_natCast (n : ℝ) p, ← Real.rpow_add hn_pos]
  have hp_le : ((5 : ℝ) / 2) ≤ (p : ℝ) + (b : ℝ) / 2 := by
    have hdeg_r : (5 : ℝ) ≤ 2 * (p : ℝ) + (b : ℝ) := by exact_mod_cast hdeg
    linarith
  calc ((n : ℝ) ^ p)⁻¹ * ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
          ‖sampleAvg x - xStar μ‖ ^ b ∂sampleLaw μ n
      ≤ ((n : ℝ) ^ p)⁻¹ * (C / (n : ℝ) ^ ((b : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C / ((n : ℝ) ^ p * (n : ℝ) ^ ((b : ℝ) / 2)) := by
        rw [← div_eq_inv_mul, div_div, mul_comm]
    _ = C / (n : ℝ) ^ ((p : ℝ) + (b : ℝ) / 2) := by rw [hrpow_mul]
    _ ≤ C / (n : ℝ) ^ ((5 : ℝ) / 2) := div_rpow_le_div_rpow_of_le hC0 hn hp_le

private lemma exists_bootstrap_sampleAvg_decay {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (a b : ℕ) (hab4 : 4 ≤ a + b) (hab8 : a + b ≤ 8) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖sampleAvg x - xStar μ‖ ^ a *
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b))
        (sampleLaw μ n) ∧
      ∫ x, ‖sampleAvg x - xStar μ‖ ^ a *
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b)
          ∂sampleLaw μ n ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC0, h⟩ := integral_sampleAvg_pow_mul_bootstrap_pow_le μ hμ (by omega) hab8
  refine ⟨C, hC0, fun n hn ↦ ⟨(h n hn).1, ?_⟩⟩
  have hle : (2 : ℝ) ≤ ((a + b : ℕ) : ℝ) / 2 := by
    have h4 : (4 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hab4
    linarith
  exact (h n hn).2.trans (by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact div_rpow_le_div_rpow_of_le hC0 hn hle)

/-! ### Section 2: Bootstrap Fluctuation Variance Bound (`est_shiftDelta_sq`) -/

private lemma taylor_F_diff_linear_rem_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ K_R ≥ (0 : ℝ), ∀ xbar y : EuclideanSpace ℝ (Fin d),
      |F y - F xbar - ⟪gradVec F (xStar μ), y - xbar⟫_ℝ| ≤
        K_R * (‖xbar - xStar μ‖ * ‖y - xbar‖ + ‖y - xbar‖ ^ 2 +
          ‖xbar - xStar μ‖ ^ 2 * ‖y - xbar‖ ^ 2 +
          ‖xbar - xStar μ‖ ^ 3 * ‖y - xbar‖ + ‖y - xbar‖ ^ 4) := by
  obtain ⟨MF, hMF0, hMF⟩ := taylor_F_bound hF
  obtain ⟨MG, hMG0, hMG⟩ := taylor_inner_grad_bound hF
  obtain ⟨MH, hMH0, hMH⟩ := taylor_quadForm_hessian_bound hF
  obtain ⟨MT, hMT0, _, hMT⟩ := taylor_thirdDeriv_bound hF
  let x₀ := xStar μ
  let H₀ := hessianMatrix F x₀
  let T₀ := thirdDerivTensor F x₀
  let CH₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |H₀ a b|
  let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
  have hCH₀ : 0 ≤ CH₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCT₀ : 0 ≤ CT₀ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K_R : ℝ := MF + MG + (1 / 2 : ℝ) * MH + CH₀ + CT₀ + MT
  refine ⟨K_R, by dsimp [K_R]; positivity, fun xbar y ↦ ?_⟩
  let v := y - xbar
  let w := xbar - x₀
  let Hbar := hessianMatrix F xbar
  let Tbar := thirdDerivTensor F xbar
  let P₁ : ℝ := F y - (F xbar + ⟪gradVec F xbar, v⟫_ℝ +
    (1 / 2 : ℝ) * quadForm Hbar v + (1 / 6 : ℝ) * thirdForm Tbar v v v)
  let P₂ : ℝ := ⟪gradVec F xbar, v⟫_ℝ - ⟪gradVec F x₀, v⟫_ℝ
  let P₃ : ℝ := (1 / 2 : ℝ) * quadForm Hbar v
  let P₄ : ℝ := (1 / 6 : ℝ) * thirdForm Tbar v v v
  have hdecomp : F y - F xbar - ⟪gradVec F x₀, v⟫_ℝ = P₁ + P₂ + P₃ + P₄ := by
    dsimp [P₁, P₂, P₃, P₄]
    ring
  have hP₁ : |P₁| ≤ MF * ‖v‖ ^ 4 := hMF xbar y
  have hP₂ : |P₂| ≤ (CH₀ + (1 / 2 : ℝ) * CT₀) * (‖w‖ * ‖v‖) +
      ((1 / 2 : ℝ) * CT₀ + MG) * (‖w‖ ^ 3 * ‖v‖) := by
    let B₂ : ℝ := ∑ a : Fin d, ∑ b : Fin d, v a * H₀ a b * w b
    let C₂ : ℝ := (1 / 2 : ℝ) * thirdForm T₀ v w w
    have htri : |P₂| ≤ |P₂ - (B₂ + C₂)| + |B₂| + |C₂| := by
      have h1 := abs_add_le (P₂ - (B₂ + C₂)) (B₂ + C₂)
      have h2 := abs_add_le B₂ C₂
      rw [sub_add_cancel] at h1
      linarith
    have hG' : |P₂ - (B₂ + C₂)| ≤ MG * (‖w‖ ^ 3 * ‖v‖) := by
      have heq : P₂ - (B₂ + C₂) = ⟪gradVec F xbar, v⟫_ℝ - (⟪gradVec F x₀, v⟫_ℝ + B₂ + C₂) := by
        dsimp [P₂]
        ring
      rw [heq]
      exact (hMG x₀ xbar v).trans_eq (by ring)
    have hB₂ : |B₂| ≤ CH₀ * (‖w‖ * ‖v‖) := by
      have hsum : |B₂| ≤ ∑ a : Fin d, ∑ b : Fin d, |v a * H₀ a b * w b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
      have hterm : ∀ a b : Fin d, |v a * H₀ a b * w b| ≤ |H₀ a b| * (‖w‖ * ‖v‖) := fun a b ↦ by
        rw [abs_mul, abs_mul]
        have hvw : |v a| * |w b| ≤ ‖v‖ * ‖w‖ :=
          mul_le_mul (abs_coord_le_norm_main v a) (abs_coord_le_norm_main w b)
            (abs_nonneg _) (norm_nonneg _)
        calc |v a| * |H₀ a b| * |w b| = |H₀ a b| * (|v a| * |w b|) := by ring
          _ ≤ |H₀ a b| * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hvw (abs_nonneg _)
          _ = |H₀ a b| * (‖w‖ * ‖v‖) := by ring
      calc |B₂| ≤ ∑ a : Fin d, ∑ b : Fin d, |H₀ a b| * (‖w‖ * ‖v‖) :=
            hsum.trans (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b)
        _ = CH₀ * (‖w‖ * ‖v‖) := by
            dsimp [CH₀]
            simp_rw [← Finset.sum_mul]
    have hC₂ : |C₂| ≤ (1 / 2 : ℝ) * CT₀ * (‖w‖ * ‖v‖ + ‖w‖ ^ 3 * ‖v‖) := by
      have ht := abs_thirdForm_le_sum_abs_mul_norm T₀ v w w
      have hw2 : ‖w‖ ^ 2 ≤ ‖w‖ + ‖w‖ ^ 3 := by
        simpa only [pow_one] using
          pow_le_pow_add_pow (norm_nonneg w) (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      have hmul : ‖w‖ ^ 2 * ‖v‖ ≤ ‖w‖ * ‖v‖ + ‖w‖ ^ 3 * ‖v‖ := by
        nlinarith [norm_nonneg v]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |thirdForm T₀ v w w|
          ≤ (1 / 2 : ℝ) * (CT₀ * (‖w‖ ^ 2 * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (ht.trans_eq (by dsimp [CT₀]; ring)) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (CT₀ * (‖w‖ * ‖v‖ + ‖w‖ ^ 3 * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul hCT₀) (by norm_num)
        _ = (1 / 2 : ℝ) * CT₀ * (‖w‖ * ‖v‖ + ‖w‖ ^ 3 * ‖v‖) := by ring
    linarith
  have hP₃ : |P₃| ≤ ((1 / 2 : ℝ) * CH₀ + (1 / 2 : ℝ) * CT₀) * ‖v‖ ^ 2 +
      ((1 / 2 : ℝ) * CT₀ + (1 / 2 : ℝ) * MH) * (‖w‖ ^ 2 * ‖v‖ ^ 2) := by
    have htri : |quadForm Hbar v| ≤
        |quadForm Hbar v - quadForm H₀ v - thirdForm T₀ v v w| +
          |quadForm H₀ v| + |thirdForm T₀ v v w| := by
      have h1 := abs_add_le (quadForm Hbar v - quadForm H₀ v - thirdForm T₀ v v w)
        (quadForm H₀ v + thirdForm T₀ v v w)
      have h2 := abs_add_le (quadForm H₀ v) (thirdForm T₀ v v w)
      have heq : quadForm Hbar v - quadForm H₀ v - thirdForm T₀ v v w +
          (quadForm H₀ v + thirdForm T₀ v v w) = quadForm Hbar v := by ring
      rw [heq] at h1
      linarith
    have hQ0 : |quadForm H₀ v| ≤ CH₀ * ‖v‖ ^ 2 := abs_quadForm_le_sum_abs_mul_norm_sq H₀ v
    have hT0 : |thirdForm T₀ v v w| ≤ CT₀ * (‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2) := by
      have hw1 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by
        simpa only [pow_zero, pow_one] using
          pow_le_pow_add_pow (norm_nonneg w) (by omega : 0 ≤ 1) (by omega : 1 ≤ 2)
      have hmul : ‖v‖ * ‖v‖ * ‖w‖ ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
        nlinarith [sq_nonneg ‖v‖]
      exact ((abs_thirdForm_le_sum_abs_mul_norm T₀ v v w).trans_eq (by dsimp [CT₀]; ring)).trans
        (mul_le_mul_of_nonneg_left hmul hCT₀)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hH' : |quadForm Hbar v - quadForm H₀ v - thirdForm T₀ v v w| ≤
        MH * (‖w‖ ^ 2 * ‖v‖ ^ 2) := (hMH x₀ xbar v).trans_eq (by ring)
    linarith
  have hP₄ : |P₄| ≤ ((1 / 6 : ℝ) * CT₀) * ‖v‖ ^ 2 + ((1 / 6 : ℝ) * MT) * (‖w‖ ^ 2 * ‖v‖ ^ 2) +
      ((1 / 6 : ℝ) * CT₀ + (1 / 6 : ℝ) * MT) * ‖v‖ ^ 4 := by
    have htri : |thirdForm Tbar v v v| ≤
        |thirdForm Tbar v v v - thirdForm T₀ v v v| + |thirdForm T₀ v v v| := by
      have h1 := abs_add_le (thirdForm Tbar v v v - thirdForm T₀ v v v) (thirdForm T₀ v v v)
      rwa [sub_add_cancel] at h1
    have hv3 : ‖v‖ ^ 3 ≤ ‖v‖ ^ 2 + ‖v‖ ^ 4 :=
      pow_le_pow_add_pow (norm_nonneg v) (by omega : 2 ≤ 3) (by omega : 3 ≤ 4)
    have hwv3 : ‖w‖ * ‖v‖ ^ 3 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 + ‖v‖ ^ 4 := by
      nlinarith [sq_nonneg (‖v‖ ^ 2 - ‖w‖ * ‖v‖)]
    have hT0 : |thirdForm T₀ v v v| ≤ CT₀ * (‖v‖ ^ 2 + ‖v‖ ^ 4) :=
      ((abs_thirdForm_le_sum_abs_mul_norm T₀ v v v).trans_eq (by dsimp [CT₀]; ring)).trans
        (mul_le_mul_of_nonneg_left hv3 hCT₀)
    have hT1 : |thirdForm Tbar v v v - thirdForm T₀ v v v| ≤
        MT * (‖w‖ ^ 2 * ‖v‖ ^ 2 + ‖v‖ ^ 4) :=
      ((hMT x₀ xbar v v v).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hwv3 hMT0)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    linarith
  have htri_all : |P₁ + P₂ + P₃ + P₄| ≤ |P₁| + |P₂| + |P₃| + |P₄| := by
    have h1 := abs_add_le (P₁ + P₂ + P₃) P₄
    have h2 := abs_add_le (P₁ + P₂) P₃
    have h3 := abs_add_le P₁ P₂
    linarith
  have hT1_nn : 0 ≤ ‖w‖ * ‖v‖ := by positivity
  have hT2_nn : 0 ≤ ‖v‖ ^ 2 := by positivity
  have hT3_nn : 0 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by positivity
  have hT4_nn : 0 ≤ ‖w‖ ^ 3 * ‖v‖ := by positivity
  have hT5_nn : 0 ≤ ‖v‖ ^ 4 := by positivity
  rw [hdecomp]
  have hK1 : CH₀ + (1 / 2 : ℝ) * CT₀ ≤ K_R := by dsimp [K_R]; linarith
  have hK2 : (1 / 2 : ℝ) * CH₀ + (2 / 3 : ℝ) * CT₀ ≤ K_R := by dsimp [K_R]; linarith
  have hK3 : (1 / 2 : ℝ) * CT₀ + (1 / 2 : ℝ) * MH + (1 / 6 : ℝ) * MT ≤ K_R := by
    dsimp [K_R]; linarith
  have hK4 : (1 / 2 : ℝ) * CT₀ + MG ≤ K_R := by dsimp [K_R]; linarith
  have hK5 : MF + (1 / 6 : ℝ) * CT₀ + (1 / 6 : ℝ) * MT ≤ K_R := by dsimp [K_R]; linarith
  calc |P₁ + P₂ + P₃ + P₄| ≤ |P₁| + |P₂| + |P₃| + |P₄| := htri_all
    _ ≤ (CH₀ + (1 / 2 : ℝ) * CT₀) * (‖w‖ * ‖v‖) +
          ((1 / 2 : ℝ) * CH₀ + (2 / 3 : ℝ) * CT₀) * ‖v‖ ^ 2 +
          ((1 / 2 : ℝ) * CT₀ + (1 / 2 : ℝ) * MH + (1 / 6 : ℝ) * MT) * (‖w‖ ^ 2 * ‖v‖ ^ 2) +
          ((1 / 2 : ℝ) * CT₀ + MG) * (‖w‖ ^ 3 * ‖v‖) +
          (MF + (1 / 6 : ℝ) * CT₀ + (1 / 6 : ℝ) * MT) * ‖v‖ ^ 4 := by linarith
    _ ≤ K_R * (‖w‖ * ‖v‖) + K_R * ‖v‖ ^ 2 + K_R * (‖w‖ ^ 2 * ‖v‖ ^ 2) +
          K_R * (‖w‖ ^ 3 * ‖v‖) + K_R * ‖v‖ ^ 4 := by gcongr
    _ = K_R * (‖w‖ * ‖v‖ + ‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2 + ‖w‖ ^ 3 * ‖v‖ + ‖v‖ ^ 4) := by ring

private lemma bootstrapSingleExpect_F_diff_sq_le {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ) {K_R : ℝ}
    (hKR : ∀ xbar y : EuclideanSpace ℝ (Fin d),
      |F y - F xbar - ⟪gradVec F (xStar μ), y - xbar⟫_ℝ| ≤
        K_R * (‖xbar - xStar μ‖ * ‖y - xbar‖ + ‖y - xbar‖ ^ 2 +
          ‖xbar - xStar μ‖ ^ 2 * ‖y - xbar‖ ^ 2 +
          ‖xbar - xStar μ‖ ^ 3 * ‖y - xbar‖ + ‖y - xbar‖ ^ 4))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let w := sampleAvg x - xStar μ
    let g₀ := gradVec F (xStar μ)
    let bs : ℕ → ℕ → ℝ := fun a b ↦
      ‖w‖ ^ a * bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b)
    bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀) - F (sampleAvg x)) ^ 2) ≤
      (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ⟪g₀, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) +
        (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2) *
          (bs 2 2 + bs 0 4 + bs 4 4 + bs 6 2 + bs 0 8) := by
  intro w g₀ bs
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 < (n : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hε_inv : ((n : ℝ) ^ (-(1 : ℝ) / 2))⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hn_pos.le, inv_inv]
  have hpt : ∀ k₀ : Fin n → Fin n,
      (F (bootstrapMean x k₀) - F (sampleAvg x)) ^ 2 ≤
        (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * ⟪g₀, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2 +
          (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2) *
            (‖w‖ ^ 2 * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 2 +
              ‖w‖ ^ 0 * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4 +
              ‖w‖ ^ 4 * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4 +
              ‖w‖ ^ 6 * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 2 +
              ‖w‖ ^ 0 * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 8) := fun k₀ ↦ by
    let v := bootstrapMean x k₀ - sampleAvg x
    let R := F (bootstrapMean x k₀) - F (sampleAvg x) - ⟪g₀, v⟫_ℝ
    have hR := hKR (sampleAvg x) (bootstrapMean x k₀)
    change |R| ≤ K_R * (‖w‖ * ‖v‖ + ‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2 +
      ‖w‖ ^ 3 * ‖v‖ + ‖v‖ ^ 4) at hR
    have htri : |F (bootstrapMean x k₀) - F (sampleAvg x)| ≤ |⟪g₀, v⟫_ℝ| + |R| := by
      have h1 := abs_add_le (⟪g₀, v⟫_ℝ) R
      have heq : ⟪g₀, v⟫_ℝ + R = F (bootstrapMean x k₀) - F (sampleAvg x) := by
        dsimp [R]
        ring
      rwa [heq] at h1
    have hsq1 : (F (bootstrapMean x k₀) - F (sampleAvg x)) ^ 2 ≤
        (|⟪g₀, v⟫_ℝ| + K_R * (‖w‖ * ‖v‖ + ‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2 +
          ‖w‖ ^ 3 * ‖v‖ + ‖v‖ ^ 4)) ^ 2 := by
      rw [← sq_abs (F (bootstrapMean x k₀) - F (sampleAvg x))]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have hsq2 := (sq_add_le_weighted hε (a := |⟪g₀, v⟫_ℝ|)
      (b := K_R * (‖w‖ * ‖v‖ + ‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2 +
        ‖w‖ ^ 3 * ‖v‖ + ‖v‖ ^ 4))).trans_eq (by rw [hε_inv, sq_abs])
    have hsum5 := sum_five_sq_le (‖w‖ * ‖v‖) (‖v‖ ^ 2) (‖w‖ ^ 2 * ‖v‖ ^ 2)
      (‖w‖ ^ 3 * ‖v‖) (‖v‖ ^ 4)
    have hR2 : (K_R * (‖w‖ * ‖v‖ + ‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2 +
        ‖w‖ ^ 3 * ‖v‖ + ‖v‖ ^ 4)) ^ 2 ≤
        5 * K_R ^ 2 * (‖w‖ ^ 2 * ‖v‖ ^ 2 + ‖w‖ ^ 0 * ‖v‖ ^ 4 + ‖w‖ ^ 4 * ‖v‖ ^ 4 +
          ‖w‖ ^ 6 * ‖v‖ ^ 2 + ‖w‖ ^ 0 * ‖v‖ ^ 8) := by
      rw [mul_pow]
      calc K_R ^ 2 * (‖w‖ * ‖v‖ + ‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2 +
            ‖w‖ ^ 3 * ‖v‖ + ‖v‖ ^ 4) ^ 2
          ≤ K_R ^ 2 * (5 * ((‖w‖ * ‖v‖) ^ 2 + (‖v‖ ^ 2) ^ 2 + (‖w‖ ^ 2 * ‖v‖ ^ 2) ^ 2 +
              (‖w‖ ^ 3 * ‖v‖) ^ 2 + (‖v‖ ^ 4) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum5 (sq_nonneg K_R)
        _ = 5 * K_R ^ 2 * (‖w‖ ^ 2 * ‖v‖ ^ 2 + ‖w‖ ^ 0 * ‖v‖ ^ 4 + ‖w‖ ^ 4 * ‖v‖ ^ 4 +
              ‖w‖ ^ 6 * ‖v‖ ^ 2 + ‖w‖ ^ 0 * ‖v‖ ^ 8) := by
            simp only [pow_zero, one_mul]
            ring
    have hpos : 0 ≤ 1 + (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    calc (F (bootstrapMean x k₀) - F (sampleAvg x)) ^ 2
        ≤ (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * ⟪g₀, v⟫_ℝ ^ 2 +
            (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) *
              (K_R * (‖w‖ * ‖v‖ + ‖v‖ ^ 2 + ‖w‖ ^ 2 * ‖v‖ ^ 2 +
                ‖w‖ ^ 3 * ‖v‖ + ‖v‖ ^ 4)) ^ 2 := hsq1.trans hsq2
      _ ≤ (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * ⟪g₀, v⟫_ℝ ^ 2 +
            (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2 *
              (‖w‖ ^ 2 * ‖v‖ ^ 2 + ‖w‖ ^ 0 * ‖v‖ ^ 4 + ‖w‖ ^ 4 * ‖v‖ ^ 4 +
                ‖w‖ ^ 6 * ‖v‖ ^ 2 + ‖w‖ ^ 0 * ‖v‖ ^ 8)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hR2 hpos)
      _ = _ := by ring
  have hmono := bootstrapSingleExpect_mono hpt
  rw [bootstrapSingleExpect_add, bootstrapSingleExpect_const_mul,
    bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
    bootstrapSingleExpect_add, bootstrapSingleExpect_add] at hmono
  simp_rw [bootstrapSingleExpect_const_mul] at hmono
  exact hmono

/-- Asymptotic $O(n^{-2}) + O(n^{-5/2})$ upper bound on the $K$-resample bootstrap fluctuation
variance $\mathbb{E}[\delta^2]$ when $n \ge 1$ and $K \ge C_K n$ for $C_K > 0$:
$\mathbb{E}[\delta^2] \le \frac{\sigma_1}{C_K n^2} + C n^{-5/2}$. -/
theorem est_shiftDelta_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) {C_K : ℝ} (hCK : 0 < C_K) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (shiftDelta F x k) ^ 2) ≤
        sigma1 F μ / (C_K * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  let g₀ := gradVec F (xStar μ)
  let A_g : Matrix (Fin d) (Fin d) ℝ := fun a b ↦ g₀ a * g₀ b
  obtain ⟨K_R, _, hKR⟩ := taylor_F_diff_linear_rem_le μ hF
  obtain ⟨C_bs, hCbs0, hbs⟩ := bootstrap_inner_sq_expect_approx μ hμ g₀
  obtain ⟨C22, hC22_0, h22⟩ := exists_bootstrap_sampleAvg_decay μ hμ 2 2 (by omega) (by omega)
  obtain ⟨C04, hC04_0, h04⟩ := exists_bootstrap_sampleAvg_decay μ hμ 0 4 (by omega) (by omega)
  obtain ⟨C44, hC44_0, h44⟩ := exists_bootstrap_sampleAvg_decay μ hμ 4 4 (by omega) (by omega)
  obtain ⟨C62, hC62_0, h62⟩ := exists_bootstrap_sampleAvg_decay μ hμ 6 2 (by omega) (by omega)
  obtain ⟨C08, hC08_0, h08⟩ := exists_bootstrap_sampleAvg_decay μ hμ 0 8 (by omega) (by omega)
  have hσ1_0 : 0 ≤ sigma1 F μ := sigma1_nonneg_of_upTo8 μ hμ F
  let C_rem : ℝ := 2 * (5 * K_R ^ 2) * (C22 + C04 + C44 + C62 + C08)
  have hCrem0 : 0 ≤ C_rem := by dsimp [C_rem]; positivity
  let C : ℝ := (sigma1 F μ + 2 * C_bs + C_rem) / C_K
  refine ⟨C, by dsimp [C]; positivity, fun n K hn hCK_le ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hCKn_pos : 0 < C_K * (n : ℝ) := mul_pos hCK hn_pos
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le hCKn_pos hCK_le))
  have hKinv_le : (K : ℝ)⁻¹ ≤ (C_K * (n : ℝ))⁻¹ := inv_anti₀ hCKn_pos hCK_le
  have hquad_Ag : ∀ v : EuclideanSpace ℝ (Fin d), quadForm A_g v = ⟪g₀, v⟫_ℝ ^ 2 := fun v ↦ by
    rw [quadForm_def, PiLp.inner_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [A_g, RCLike.inner_apply, conj_trivial]
    ring
  have hint_lead : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ⟪g₀, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2)) (sampleLaw μ n) := by
    simp_rw [← hquad_Ag]
    exact integrable_bootstrap_quadForm_expect hn μ hμ A_g
  let bs : ℕ → ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun a b x ↦
    ‖sampleAvg x - xStar μ‖ ^ a *
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b)
  obtain ⟨hint_bs_sum, hsum_bs⟩ := integral_five_add_le
    (h22 n hn).1 (h04 n hn).1 (h44 n hn).1 (h62 n hn).1 (h08 n hn).1
    (h22 n hn).2 (h04 n hn).2 (h44 n hn).2 (h62 n hn).2 (h08 n hn).2
  have hint_rhs : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (K : ℝ)⁻¹ * ((1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
            ⟪g₀, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) +
        (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2) *
          (bs 2 2 x + bs 0 4 x + bs 4 4 x + bs 6 2 x + bs 0 8 x))) (sampleLaw μ n) :=
    ((hint_lead.const_mul _).add (hint_bs_sum.const_mul _)).const_mul _
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (shiftDelta F x k) ^ 2) ≤
        (K : ℝ)⁻¹ * ((1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
              ⟪g₀, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) +
          (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2) *
            (bs 2 2 x + bs 0 4 x + bs 4 4 x + bs 6 2 x + bs 0 8 x)) := fun x ↦
    (bootstrapMultiExpect_shiftDelta_sq_le hn hK F x).trans
      (mul_le_mul_of_nonneg_left (bootstrapSingleExpect_F_diff_sq_le hn μ F hKR x) (by positivity))
  have hmono := integral_mono (integrable_bootstrapMultiExpect_shiftDelta_sq hn hK μ hμ hF)
    hint_rhs hpt
  rw [← jointExpect_def, integral_const_mul,
    integral_add_fn (hint_lead.const_mul _) (hint_bs_sum.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hlead_int : ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
      ⟪g₀, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) ∂sampleLaw μ n ≤
      sigma1 F μ / (n : ℝ) + C_bs / (n : ℝ) ^ 2 := by
    have h1 := (abs_le.mp (hbs n hn)).2
    rw [← sigma1_eq_quadForm, inv_mul_eq_div] at h1
    linarith
  have hneg_le1 : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := by
    rw [neg_div, Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
  have hcbs_le : (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (C_bs / (n : ℝ) ^ 2) ≤
      (2 * C_bs) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (C_bs / (n : ℝ) ^ 2) ≤
        (2 * C_bs) / (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith : 1 + (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2)
        (by positivity)).trans_eq (by ring)
    exact h1.trans (div_pow_le_div_rpow_of_le (by positivity) hn (by norm_num))
  have hpart1 : (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * ∫ x, bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ⟪g₀, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) ∂sampleLaw μ n ≤
      sigma1 F μ / (n : ℝ) + (sigma1 F μ + 2 * C_bs) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * _
        ≤ (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (sigma1 F μ / (n : ℝ) + C_bs / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hlead_int (by positivity)
      _ = sigma1 F μ / (n : ℝ) + ((n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ)⁻¹ * sigma1 F μ +
            (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (C_bs / (n : ℝ) ^ 2)) := by ring
      _ ≤ sigma1 F μ / (n : ℝ) + (sigma1 F μ / (n : ℝ) ^ ((3 : ℝ) / 2) +
            (2 * C_bs) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [rpow_neg_half_mul_inv hn_pos]
          linarith [hcbs_le, show ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * sigma1 F μ =
            sigma1 F μ / (n : ℝ) ^ ((3 : ℝ) / 2) by ring]
      _ = sigma1 F μ / (n : ℝ) + (sigma1 F μ + 2 * C_bs) / (n : ℝ) ^ ((3 : ℝ) / 2) := by ring
  have hpart2 : (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2) *
      ∫ x, bs 2 2 x + bs 0 4 x + bs 4 4 x + bs 6 2 x + bs 0 8 x ∂sampleLaw μ n ≤
      C_rem / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1r : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hn1 (by norm_num)
    have hsum' : ∫ x, bs 2 2 x + bs 0 4 x + bs 4 4 x + bs 6 2 x + bs 0 8 x ∂sampleLaw μ n ≤
        (C22 + C04 + C44 + C62 + C08) / (n : ℝ) ^ 2 :=
      hsum_bs.trans_eq (by ring)
    have hint_nn : 0 ≤ ∫ x, bs 2 2 x + bs 0 4 x + bs 4 4 x + bs 6 2 x + bs 0 8 x
        ∂sampleLaw μ n := integral_nonneg fun x ↦ by
      have hn0 : ∀ a b, 0 ≤ bs a b x := fun a b ↦ mul_nonneg (pow_nonneg (norm_nonneg _) a)
        ((bootstrapSingleExpect_const hn 0).symm.le.trans
          (bootstrapSingleExpect_mono fun _ ↦ pow_nonneg (norm_nonneg _) b))
      change 0 ≤ _; linarith [hn0 2 2, hn0 0 4, hn0 4 4, hn0 6 2, hn0 0 8]
    calc (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2) * _
        ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2) *
            ((C22 + C04 + C44 + C62 + C08) / (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            hsum' hint_nn (by positivity)
      _ = C_rem * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2) := by dsimp [C_rem]; ring
      _ = C_rem / (n : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [rpow_half_div_sq hn_pos, ← div_eq_mul_inv]
  have hsum_inner : (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ⟪g₀, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) ∂sampleLaw μ n +
      (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_R ^ 2) *
        ∫ x, bs 2 2 x + bs 0 4 x + bs 4 4 x + bs 6 2 x + bs 0 8 x ∂sampleLaw μ n ≤
      sigma1 F μ / (n : ℝ) + (sigma1 F μ + 2 * C_bs + C_rem) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    linarith [hpart1, hpart2,
      show (sigma1 F μ + 2 * C_bs) / (n : ℝ) ^ ((3 : ℝ) / 2) +
          C_rem / (n : ℝ) ^ ((3 : ℝ) / 2) =
        (sigma1 F μ + 2 * C_bs + C_rem) / (n : ℝ) ^ ((3 : ℝ) / 2) by ring]
  have hrpow52 : (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  calc jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (shiftDelta F x k) ^ 2)
      ≤ (K : ℝ)⁻¹ * (sigma1 F μ / (n : ℝ) +
          (sigma1 F μ + 2 * C_bs + C_rem) / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
        hmono.trans (mul_le_mul_of_nonneg_left hsum_inner (by positivity))
    _ ≤ (C_K * (n : ℝ))⁻¹ * (sigma1 F μ / (n : ℝ) +
          (sigma1 F μ + 2 * C_bs + C_rem) / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hKinv_le (by positivity)
    _ = sigma1 F μ / (C_K * (n : ℝ) ^ 2) +
          ((sigma1 F μ + 2 * C_bs + C_rem) / C_K) / ((n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
        ring
    _ = sigma1 F μ / (C_K * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by rw [hrpow52]

end Papers.arxiv_2208_07996
