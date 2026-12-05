module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import Papers.arxiv_2208_02891.JacobiEstimates

import PaperLib.Analysis.SpecialFunctions.BesselUniform
import PaperLib.Analysis.SpecialFunctions.GammaBatir
import PaperLib.Analysis.SpecialFunctions.SchlaefliIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.PSeries

/-!
# Univariate Fourier–Jacobi Transform and Bessel–Sobolev Decay (`arXiv:2208.02891`)

This module defines the univariate Fourier–Jacobi transform `jacobiFourier1D` and proves the 1D
Bessel–Sobolev decay inequality `tsum_sobolev_norm_sq_jacobiFourier1D_le` for all `α ≥ -1/2` and
`r > 1/2` under standard Lean axioms, via `GammaBatir`, `SchlaefliIntegral`, and `BesselUniform`
by splitting frequencies into four regimes (`x ≤ ν/2`, `ν/2 < x ≤ ν`, `ν < x ≤ 2ν`, `2ν < x`).

## Main declarations

* `Papers.arxiv_2208_02891.jacobiFourier1D`, `jacobiFourier1D_def`, `jacobiFourier1D_neg`,
  `jacobiFourier1D_zero_right`, `norm_jacobiFourier1D_le`: univariate Fourier–Jacobi transform.
* `Papers.arxiv_2208_02891.summable_sobolev_norm_sq_jacobiFourier1D`,
  `tsum_sobolev_norm_sq_jacobiFourier1D_le`: 1D Bessel–Sobolev inequality.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 1154–1286):
  univariate Fourier–Jacobi coefficients `d_{l, r}` used in `\label{lm:boundC}`.
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators Nat Real
open MeasureTheory Polynomial

noncomputable section

/-! ### 1. Univariate Fourier–Jacobi Integral `jacobiFourier1D` -/

/-- Univariate Fourier–Jacobi integral
`d_{l, k} = ∫_{-1}^1 e^{2π i l y} \widetilde{P}_k^{(α)}(y) w_α(y) dy`. -/
def jacobiFourier1D (α : ℝ) (k : ℕ) (l : ℤ) : ℂ :=
  ∫ y in (-1 : ℝ)..1,
    Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
      (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)

/-- Unfolding equation for `jacobiFourier1D`. -/
theorem jacobiFourier1D_def (α : ℝ) (k : ℕ) (l : ℤ) :
    jacobiFourier1D α k l =
      ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ) := by
  unfold jacobiFourier1D; rfl

/-- Frequency reflection symmetry `d_{-l, k} = (-1)^k d_{l, k}`. -/
theorem jacobiFourier1D_neg (α : ℝ) (k : ℕ) (l : ℤ) :
    jacobiFourier1D α k (-l) = (-1 : ℂ) ^ k * jacobiFourier1D α k l := by
  rw [jacobiFourier1D_def, jacobiFourier1D_def, ← intervalIntegral.integral_const_mul]
  have hcomp := (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun y : ℝ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * ((-l : ℤ) : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
        (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ))).symm
  rw [neg_neg] at hcomp
  rw [hcomp]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hp : (pTilde α k).eval (-y) = (-1 : ℝ) ^ k * (pTilde α k).eval y := by
    simp only [pTilde_eval, Polynomial.jacobiPoly_eval_neg]; ring
  have hw : wAlpha α (-y) = wAlpha α y := by simp only [wAlpha_def, neg_sq]
  have hexp : Complex.I * ((2 * Real.pi * ((-l : ℤ) : ℝ) : ℝ) : ℂ) * ((-y : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ) := by push_cast; ring
  rw [hexp, hp, hw]; push_cast; ring

/-- Zero-frequency evaluation `d_{0, k} = if k = 0 then √(h_0^{(α)}) else 0` for `-1 < α`. -/
theorem jacobiFourier1D_zero_right {α : ℝ} (hα : -1 < α) (k : ℕ) :
    jacobiFourier1D α k 0 = if k = 0 then (Real.sqrt (hAlpha α 0) : ℂ) else 0 := by
  rw [jacobiFourier1D_def]
  have hrew : (fun y : ℝ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
        (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)) =
      fun y : ℝ ↦ (((pTilde α k).eval y * wAlpha α y : ℝ) : ℂ) := by
    ext y; simp [Complex.exp_zero, Complex.ofReal_mul]
  rw [hrew, intervalIntegral.integral_ofReal, integral_pTilde_mul_wAlpha hα k]
  split_ifs <;> simp

/-- Uniform Cauchy–Schwarz bound `‖jacobiFourier1D α k l‖ ≤ √(h_0^{(α)})` for `α ≥ -1/2`. -/
theorem norm_jacobiFourier1D_le {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (k : ℕ) (l : ℤ) :
    ‖jacobiFourier1D α k l‖ ≤ Real.sqrt (hAlpha α 0) := by
  have hα' : -1 < α := by linarith
  have hh0_pos : 0 < hAlpha α 0 := hAlpha_pos hα' 0
  let A : ℝ := Real.sqrt (hAlpha α 0)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hh0_pos
  have hnorm_le : ‖jacobiFourier1D α k l‖ ≤
      ∫ y in (-1 : ℝ)..1,
        ‖Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ := by
    rw [jacobiFourier1D_def]; exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have hint_eq :
      (∫ y in (-1 : ℝ)..1,
        ‖Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖) =
      ∫ y, |(pTilde α k).eval y| ∂(Polynomial.jacobiMeasure α α) := by
    rw [Polynomial.integral_jacobiMeasure_eq_intervalIntegral,
      intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hexp_norm :
        ‖Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ))‖ = 1 := by
      rw [show Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ) =
          ((2 * Real.pi * (l : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hw_nn : 0 ≤ wAlpha α y := by
      rw [wAlpha_eq_jacobiWeight hy]
      exact Polynomial.jacobiWeight_nonneg α α (Set.Ioo_subset_Icc_self hy)
    rw [norm_mul, norm_mul, hexp_norm, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw_nn, ← wAlpha_eq_jacobiWeight hy]
    ring
  let μ := Polynomial.jacobiMeasure α α
  have hint1 : Integrable (fun y : ℝ ↦ |(pTilde α k).eval y|) μ :=
    Polynomial.integrable_of_continuousOn_jacobiMeasure hα' hα' (by fun_prop)
  have hint2 : Integrable
      (fun y : ℝ ↦ (A / 2) * ((pTilde α k).eval y) ^ 2 + (2 * A)⁻¹) μ :=
    Polynomial.integrable_of_continuousOn_jacobiMeasure hα' hα' (by fun_prop)
  have hmono : (∫ y, |(pTilde α k).eval y| ∂μ) ≤
      ∫ y, ((A / 2) * ((pTilde α k).eval y) ^ 2 + (2 * A)⁻¹) ∂μ := by
    refine MeasureTheory.integral_mono hint1 hint2 fun y ↦ ?_
    have hdiv : 0 ≤ (A * |(pTilde α k).eval y| - 1) ^ 2 / (2 * A) := by positivity
    have halg : (A * |(pTilde α k).eval y| - 1) ^ 2 / (2 * A) =
        (A / 2) * ((pTilde α k).eval y) ^ 2 + (2 * A)⁻¹ - |(pTilde α k).eval y| := by
      rw [← sq_abs ((pTilde α k).eval y)]; field_simp [hA_pos.ne']; ring
    linarith
  let _ : IsFiniteMeasure μ := Polynomial.isFiniteMeasure_jacobiMeasure hα' hα'
  have hint_sq : Integrable (fun y : ℝ ↦ ((pTilde α k).eval y) ^ 2) μ :=
    Polynomial.integrable_of_continuousOn_jacobiMeasure hα' hα' (by fun_prop)
  have hadd : ∫ y, ((A / 2) * ((pTilde α k).eval y) ^ 2 + (2 * A)⁻¹) ∂μ =
      (A / 2) * (∫ y, ((pTilde α k).eval y) ^ 2 ∂μ) + (2 * A)⁻¹ * (∫ _ : ℝ, (1 : ℝ) ∂μ) := by
    rw [MeasureTheory.integral_add (hint_sq.const_mul _) (integrable_const _),
      MeasureTheory.integral_const_mul]
    congr 1; simp [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
  have heval_sq : ∫ y, ((pTilde α k).eval y) ^ 2 ∂μ = 1 := by
    have h := Polynomial.integral_orthonormalJacobiPoly_mul_jacobiMeasure hα' hα' k k
    simp only [↓reduceIte] at h
    simpa only [pTilde_def, sq] using h
  have heval_one : ∫ _ : ℝ, (1 : ℝ) ∂μ = A ^ 2 := by
    rw [Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
    have h0 : hAlpha α 0 = ∫ x in (-1 : ℝ)..1, Polynomial.jacobiWeight α α x * 1 := by
      rw [hAlpha_def, Polynomial.jacobiNormSq_def]; simp [Polynomial.jacobiWeight_def]
    rw [← h0]; exact (Real.sq_sqrt hh0_pos.le).symm
  have hfin : (A / 2) * 1 + (2 * A)⁻¹ * A ^ 2 = A := by field_simp [hA_pos.ne']; ring
  exact hnorm_le.trans (hint_eq ▸ hmono.trans (by rw [hadd, heval_sq, heval_one, hfin]))

/-- Weighted frequency-square summability of `jacobiFourier1D α k` for `α ≥ -1/2` and `r > 1/2`.
-/
theorem summable_sobolev_norm_sq_jacobiFourier1D {α r : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (hr : 1 / 2 < r) (k : ℕ) :
    Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ (-2 * r) * ‖jacobiFourier1D α k l‖ ^ 2) := by
  have hsum : Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ (-2 * r)) :=
    TauCeti.summable_one_add_abs_int_rpow (by linarith)
  refine (hsum.mul_left (hAlpha α 0)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) fun l ↦ ?_
  have hsq : ‖jacobiFourier1D α k l‖ ^ 2 ≤ hAlpha α 0 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_jacobiFourier1D_le hα k l) 2).trans_eq
      (Real.sq_sqrt (hAlpha_pos (by linarith) 0).le)
  rw [mul_comm (hAlpha α 0)]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ### 2. 1D Bessel–Sobolev Inequality (`tsum_sobolev_norm_sq_jacobiFourier1D_le`) -/

section BesselSobolev1D

private lemma tsum_int_eq_two_mul_tsum_nat_succ {f : ℤ → ℝ} (hf : Summable f) (hf0 : f 0 = 0)
    (hfneg : ∀ l : ℤ, f (-l) = f l) :
    ∑' l : ℤ, f l = 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  let e : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ :=
    { toFun := fun
        | Sum.inl () => 0
        | Sum.inr (Sum.inl n) => (n + 1 : ℕ)
        | Sum.inr (Sum.inr n) => Int.negSucc n
      invFun := fun
        | Int.ofNat 0 => Sum.inl ()
        | Int.ofNat (n + 1) => Sum.inr (Sum.inl n)
        | Int.negSucc n => Sum.inr (Sum.inr n)
      left_inv := fun x ↦ by rcases x with ⟨⟩ | n | n <;> rfl
      right_inv := fun z ↦ by cases z with | ofNat m => cases m <;> rfl | negSucc n => rfl }
  let g : Unit ⊕ (ℕ ⊕ ℕ) → ℝ := fun x ↦ f (e x)
  have hg : Summable g := e.summable_iff.mpr hf
  have h1 : Summable (g ∘ Sum.inl) := hg.comp_injective Sum.inl_injective
  have h2 : Summable (g ∘ Sum.inr) := hg.comp_injective Sum.inr_injective
  have h2_sum : (∑' x : ℕ ⊕ ℕ, g (Sum.inr x)) =
      (∑' n : ℕ, g (Sum.inr (Sum.inl n))) + ∑' n : ℕ, g (Sum.inr (Sum.inr n)) := by
    have hs := (h2.comp_injective Sum.inl_injective).tsum_sum
      (h2.comp_injective Sum.inr_injective)
    simpa only [Function.comp_apply] using hs
  have hneg_tsum : ∑' n : ℕ, f (Int.negSucc n) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) :=
    tsum_congr fun n ↦ by
      rw [Int.negSucc_eq, show -(↑n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, hfneg]
  rw [← e.tsum_eq, Summable.tsum_sum h1 h2]
  change (∑' x : Unit, g (Sum.inl x)) + (∑' x : ℕ ⊕ ℕ, g (Sum.inr x)) = _
  rw [h2_sum, tsum_fintype]
  simp only [g, e, Finset.univ_unique, Finset.sum_singleton, Equiv.coe_fn_mk, hf0, zero_add]
  rw [hneg_tsum]; ring

private lemma norm_jacobiFourier1D_sq_le_bessel_prefactor {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) :
    ∃ C_A > 0, ∀ (k : ℕ), 1 ≤ k → ∀ (l : ℕ), 1 ≤ l →
      ‖jacobiFourier1D α k l‖ ^ 2 ≤
        C_A * (((k : ℝ) + α + 1 / 2) / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ((k : ℝ) + α + 1 / 2) (2 * Real.pi * (l : ℝ)) ^ 2 := by
  let M_α : ℝ := max ((1 + max α 0) ^ (2 * max α 0)) (2 ^ (-2 * min α 0))
  let C_A : ℝ := 2 * Real.pi * Real.sqrt (Real.pi / Real.exp 1) * M_α
  have hM_pos : 0 < M_α :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos (by linarith [le_max_right α 0]) _)
  refine ⟨C_A, by positivity, fun k hk l hl ↦ ?_⟩
  let ν : ℝ := (k : ℝ) + α + 1 / 2
  let x : ℝ := 2 * Real.pi * (l : ℝ)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hν_pos : 0 < ν := by dsimp [ν]; linarith
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hid : jacobiFourier1D α k (l : ℤ) =
      Complex.I ^ k * (Real.sqrt Real.pi : ℂ) * (Real.sqrt (2 * (k : ℝ) + 2 * α + 1) : ℂ) *
        (Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) : ℂ) *
        ((Real.besselJ ((k : ℝ) + α + 1 / 2) x / x ^ (α + 1 / 2) : ℝ) : ℂ) := by
    rw [jacobiFourier1D_def]
    simpa [x] using integral_exp_mul_pTilde_mul_wAlpha hα k (Or.inl hk) hx_pos
  have h2nu : 2 * (k : ℝ) + 2 * α + 1 = 2 * ν := by dsimp [ν]; ring
  have hGk2a : 0 < Real.Gamma ((k : ℝ) + 2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGk1 : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hnorm_sq : ‖jacobiFourier1D α k l‖ ^ 2 =
      2 * Real.pi * ν * (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) /
        x ^ (2 * α + 1) * Real.besselJ ν x ^ 2 := by
    rw [hid]
    simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs, div_pow,
      Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by rw [h2nu]; positivity),
      Real.sq_sqrt (div_pos hGk2a hGk1).le, ← Real.rpow_natCast (x ^ (α + 1 / 2)) 2,
      ← Real.rpow_mul hx_pos.le,
      show (α + 1 / 2) * ((2 : ℕ) : ℝ) = 2 * α + 1 by push_cast; ring, h2nu]; ring
  let u : ℝ := (k : ℝ) + 1 / 2
  let v : ℝ := (k : ℝ) + 2 * α + 1 / 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hv_pos : 0 < v := by dsimp [v]; linarith
  have hG_num : Real.Gamma ((k : ℝ) + 2 * α + 1) ≤
      Real.sqrt (2 * Real.pi) * (v / Real.exp 1) ^ (u + 2 * α) := by
    have h := Real.Gamma_le_batir (x := (k : ℝ) + 2 * α) (by linarith)
    rw [show (k : ℝ) + 2 * α + 1 / 2 = v by dsimp [v]] at h
    nth_rw 2 [show v = u + 2 * α by dsimp [u, v]; ring] at h
    exact h
  have hG_den : Real.sqrt (2 * Real.exp 1) * (u / Real.exp 1) ^ u ≤ Real.Gamma ((k : ℝ) + 1) := by
    simpa [u] using Real.batir_le_Gamma (x := (k : ℝ)) (by linarith)
  have hratio_exp : (v / u) ^ u ≤ Real.exp (2 * α) := by
    have h1 : v / u = (2 * α) / u + 1 := by dsimp [u, v]; field_simp [hu_pos.ne']; ring
    have h3 := Real.rpow_le_rpow (div_pos hv_pos hu_pos).le (h1 ▸ Real.add_one_le_exp _) hu_pos.le
    rwa [← Real.exp_mul, div_mul_cancel₀ _ hu_pos.ne'] at h3
  have hG_ratio : Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1) ≤
      Real.sqrt (Real.pi / Real.exp 1) * v ^ (2 * α) := by
    have hdiv := div_le_div₀ (by positivity) hG_num (by positivity) hG_den
    have he1 : Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.exp 1) =
        Real.sqrt (Real.pi / Real.exp 1) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    have hrew : Real.sqrt (2 * Real.pi) * (v / Real.exp 1) ^ (u + 2 * α) /
          (Real.sqrt (2 * Real.exp 1) * (u / Real.exp 1) ^ u) =
        Real.sqrt (Real.pi / Real.exp 1) * ((v / u) ^ u * Real.exp (-2 * α)) * v ^ (2 * α) := by
      rw [Real.div_rpow hv_pos.le (Real.exp_pos 1).le, Real.div_rpow hu_pos.le (Real.exp_pos 1).le,
        Real.div_rpow hv_pos.le hu_pos.le, Real.rpow_add hv_pos, Real.rpow_add (Real.exp_pos 1),
        show (-2 * α : ℝ) = -(2 * α) by ring, Real.exp_neg, ← Real.exp_one_rpow (2 * α), ← he1]
      have h2e : Real.sqrt (2 * Real.exp 1) ≠ 0 := by positivity
      have heu : Real.exp 1 ^ u ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos 1) u).ne'
      have he2a : Real.exp 1 ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos 1) _).ne'
      have huu : u ^ u ≠ 0 := (Real.rpow_pos_of_pos hu_pos u).ne'
      field_simp [h2e, heu, he2a, huu]
    have hcancel : (v / u) ^ u * Real.exp (-2 * α) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hratio_exp (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; simp)
    refine hdiv.trans (hrew ▸ ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcancel (by positivity)) (Real.rpow_nonneg hv_pos.le _)
  have hνv : ν ^ (-2 * α) * v ^ (2 * α) ≤ M_α := by
    rw [show ν ^ (-2 * α) * v ^ (2 * α) = (v / ν) ^ (2 * α) by
      rw [Real.div_rpow hv_pos.le hν_pos.le, show -2 * α = -(2 * α) by ring,
        Real.rpow_neg hν_pos.le, div_eq_mul_inv, mul_comm]]
    rcases le_or_gt 0 α with hpos | hneg
    · have hle : (v / ν) ^ (2 * α) ≤ (1 + α) ^ (2 * α) := Real.rpow_le_rpow
        (div_pos hv_pos hν_pos).le ((div_le_iff₀ hν_pos).mpr (by dsimp [ν, v]; nlinarith))
        (by linarith)
      refine hle.trans ?_
      dsimp [M_α]; rw [max_eq_left hpos]; exact le_max_left _ _
    · have h2e : (1 / 2 : ℝ) ^ (2 * α) = (2 : ℝ) ^ (-2 * α) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
      have hle : (v / ν) ^ (2 * α) ≤ (2 : ℝ) ^ (-2 * α) :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num)
          (by rw [div_le_div_iff₀ zero_lt_two hν_pos]; dsimp [ν, v]; linarith)
          (by linarith)).trans_eq h2e
      refine hle.trans ?_
      dsimp [M_α]; rw [min_eq_left hneg.le]; exact le_max_right _ _
  have halg : 2 * Real.pi * ν * (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) /
        x ^ (2 * α + 1) =
      (2 * Real.pi * (ν ^ (-2 * α) *
        (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)))) *
        (ν / x) ^ (2 * α + 1) := by
    have h1 : ν ^ (-2 * α) * ν ^ (2 * α + 1) = ν := by
      rw [← Real.rpow_add hν_pos, show -2 * α + (2 * α + 1) = 1 by ring, Real.rpow_one]
    rw [Real.div_rpow hν_pos.le hx_pos.le]; nth_rw 1 [← h1]; ring
  have hpre : 2 * Real.pi * (ν ^ (-2 * α) *
      (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1))) ≤ C_A := by
    calc 2 * Real.pi * (ν ^ (-2 * α) *
          (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)))
        ≤ 2 * Real.pi * (ν ^ (-2 * α) * (Real.sqrt (Real.pi / Real.exp 1) * v ^ (2 * α))) := by
          gcongr
      _ = 2 * Real.pi * Real.sqrt (Real.pi / Real.exp 1) * (ν ^ (-2 * α) * v ^ (2 * α)) := by
          ring
      _ ≤ C_A := mul_le_mul_of_nonneg_left hνv (by positivity)
  change ‖jacobiFourier1D α k l‖ ^ 2 ≤ C_A * (ν / x) ^ (2 * α + 1) * Real.besselJ ν x ^ 2
  rw [hnorm_sq, halg]; gcongr

private lemma rpow_mul_exp_neg_le_const {q c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ ν : ℝ, 1 ≤ ν → ν ^ q * Real.exp (-c * ν) ≤ C := by
  let n : ℕ := ⌈q⌉₊
  refine ⟨max 1 ((n ! : ℝ) / c ^ n), by positivity, fun ν hν ↦ ?_⟩
  have hpow_le : ν ^ q ≤ ν ^ n := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hν (Nat.le_ceil q)
  have hexp := Real.pow_div_factorial_le_exp (c * ν) (by positivity) n
  rw [div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos), mul_pow] at hexp
  have hν_exp : ν ^ n * Real.exp (-c * ν) ≤ (n ! : ℝ) / c ^ n := by
    rw [show -c * ν = -(c * ν) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc n)]
    linarith
  exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans
    (hν_exp.trans (le_max_right _ _))

private lemma inv_one_add_rpow_le {c ν r : ℝ} (hc : 0 < c) (hν : 0 < ν) (hr : 0 < r)
    {l : ℕ} (hl : ν < c * (l : ℝ)) :
    (1 + (l : ℝ)) ^ (-2 * r) ≤ c ^ (2 * r) * ν ^ (-2 * r) := by
  have h1 : ν / c < 1 + (l : ℝ) := by
    have hdiv : ν / c < (l : ℝ) := (div_lt_iff₀ hc).mpr (by linarith)
    linarith
  have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hν hc) h1.le (by linarith : -2 * r ≤ 0)
  rwa [Real.div_rpow hν.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le,
    show -(-2 * r) = 2 * r by ring, mul_comm (ν ^ (-2 * r))] at h2

private lemma besselJ_sq_le_rpow_neg_two_thirds {C_B ν x : ℝ}
    (hB : ∀ ν x : ℝ, 1 ≤ ν → 0 < x → |Real.besselJ ν x| ≤ C_B * ν ^ (-(1 / 3 : ℝ)))
    (hν : 1 ≤ ν) (hx : 0 < x) :
    Real.besselJ ν x ^ 2 ≤ C_B ^ 2 * ν ^ (-(2 / 3 : ℝ)) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hB ν x hν hx) 2
  rw [sq_abs, mul_pow, ← Real.rpow_natCast (ν ^ (-(1 / 3 : ℝ))) 2,
    ← Real.rpow_mul (by linarith)] at h1
  simpa only [show -(1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = -(2 / 3 : ℝ) by push_cast; ring] using h1

private lemma besselJ_sq_turning_le {C_T ν x : ℝ}
    (hT : ∀ ν x : ℝ, 1 ≤ ν → ν < x → |Real.besselJ ν x| ≤ C_T * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)))
    (hν : 1 ≤ ν) (hx : ν < x) :
    Real.besselJ ν x ^ 2 ≤ C_T ^ 2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hx2 : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hT ν x hν hx) 2
  rw [sq_abs, mul_pow, ← Real.rpow_natCast ((x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ))) 2,
    ← Real.rpow_mul hx2.le] at h1
  simpa only [show -(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by push_cast; ring] using h1

private lemma sum_Ico_sub_le (g : ℕ → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ Finset.Ico a b, (g (j - 1) - g j) ≤ g (a - 1) := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    have hid : ∑ j ∈ Finset.Ico a (a + d), (g (j - 1) - g j) = g (a - 1) - g (a + d - 1) := by
      induction d with
      | zero => simp
      | succ d ih =>
          rw [show a + (d + 1) = (a + d) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega : a ≤ a + d), ih, show a + d + 1 - 1 = a + d by omega]
          ring
    rw [hid]; linarith [hg (a + d - 1)]
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hab), Finset.sum_empty]; exact hg (a - 1)

private lemma sum_Ico_succ_sub (g : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Ico (1 : ℕ) (N + 1), (g j - g (j - 1)) = g N - g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show N + 1 + 1 = (N + 1) + 1 by rfl,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1), ih, Nat.add_sub_cancel]; ring

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ s.biUnion f, g a ≤ ∑ i ∈ s, ∑ a ∈ f i, g a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have h := Finset.sum_union_inter (f := g) (s₁ := f i) (s₂ := s.biUnion f)
      linarith [(Finset.sum_nonneg fun a _ ↦ hg a : 0 ≤ ∑ a ∈ f i ∩ s.biUnion f, g a)]

private lemma sum_range_pow_le_two {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (M : ℕ) :
    ∑ q ∈ Finset.range M, a ^ q ≤ 2 := by
  have h1 : ∀ n : ℕ, ∑ q ∈ Finset.range n, (1 / 2 : ℝ) ^ q = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc ∑ q ∈ Finset.range M, a ^ q
      ≤ ∑ q ∈ Finset.range M, (1 / 2 : ℝ) ^ q :=
        Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ ha0 ha1 q
    _ = 2 - 2 * (1 / 2 : ℝ) ^ M := h1 M
    _ ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]

private lemma sum_region1_le {α r C_A C_B : ℝ} (hC_A : 0 < C_A) (hC_B : 0 < C_B)
    (hB : ∀ ν x : ℝ, 1 ≤ ν → 0 < x → |Real.besselJ ν x| ≤ C_B * ν ^ (-(1 / 3 : ℝ)))
    (hα : -(1 / 2 : ℝ) ≤ α) (hr : 1 / 2 < r) :
    ∃ C₁ > 0, ∀ (ν : ℝ), 1 ≤ ν → ∀ (M : ℕ),
      ∑ l ∈ (Finset.Ico (1 : ℕ) (M + 1)).filter (fun l : ℕ ↦ 2 * Real.pi * (l : ℝ) ≤ ν / 2),
        C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤ C₁ * ν ^ (-2 * r) := by
  obtain ⟨K_exp, hK_pos, hK⟩ := rpow_mul_exp_neg_le_const (q := 2 * α + 2 + 2 * r)
    (by norm_num : (0 : ℝ) < 2 / 5)
  refine ⟨C_A * C_B ^ 2 * K_exp, by positivity, fun ν hν M ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  let S₁ := (Finset.Ico (1 : ℕ) (M + 1)).filter (fun l : ℕ ↦ 2 * Real.pi * (l : ℝ) ≤ ν / 2)
  have hp : 0 ≤ 2 * α + 1 := by linarith
  have hterm : ∀ l ∈ S₁,
      C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
        Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
      C_A * C_B ^ 2 * ν ^ (2 * α + 1) * Real.exp (-(2 / 5 : ℝ) * ν) := fun l hl ↦ by
    have hl_mem := (Finset.mem_filter.mp hl).1
    have hl_x : 2 * Real.pi * (l : ℝ) ≤ ν / 2 := (Finset.mem_filter.mp hl).2
    have hl_r : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Ico.mp hl_mem).1
    let x : ℝ := 2 * Real.pi * (l : ℝ)
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_ge1 : 1 ≤ x := by have := Real.pi_gt_three; dsimp [x]; nlinarith
    have hx_le_ν : x ≤ ν := by linarith
    have h1l : (1 + (l : ℝ)) ^ (-2 * r) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hνx : (ν / x) ^ (2 * α + 1) ≤ ν ^ (2 * α + 1) :=
      Real.rpow_le_rpow (div_nonneg hν_pos.le hx_pos.le) (div_le_self hν_pos.le hx_ge1) hp
    have hJ_pos := Real.besselJ_pos_on_Ioc hν_pos ⟨hx_pos, hx_le_ν⟩
    have hJ_self := Real.besselJ_le_besselJ_self hν ⟨hx_pos, hx_le_ν⟩
    have hJ_ν : Real.besselJ ν ν ≤ C_B :=
      (le_abs_self _).trans ((hB ν ν hν hν_pos).trans
        (mul_le_of_le_one_right hC_B.le (Real.rpow_le_one_of_one_le_of_nonpos hν (by norm_num))))
    have h32 : 3 * Real.sqrt 2 < 5 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
    have hdiv_pow : (ν / 2) ^ (3 / 2 : ℝ) / Real.sqrt ν = ν / (2 * Real.sqrt 2) := by
      rw [Real.div_rpow hν_pos.le zero_le_two, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hν_pos, Real.rpow_one, Real.rpow_add two_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hν_pos).ne']
    have hexp_arg : (1 / 5 : ℝ) * ν ≤ (2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / Real.sqrt ν := by
      have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ν / 2)
        (by linarith : ν / 2 ≤ ν - x) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hconst : (1 / 5 : ℝ) ≤ (2 / 3 : ℝ) / (2 * Real.sqrt 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      calc (1 / 5 : ℝ) * ν ≤ ((2 / 3 : ℝ) / (2 * Real.sqrt 2)) * ν := by gcongr
        _ = (2 / 3 : ℝ) * ((ν / 2) ^ (3 / 2 : ℝ) / Real.sqrt ν) := by rw [hdiv_pow]; ring
        _ ≤ (2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / Real.sqrt ν := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)) (by positivity)
    have hexp_le : Real.exp (-(2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / Real.sqrt ν) ≤
        Real.exp (-(1 / 5 : ℝ) * ν) :=
      Real.exp_le_exp.mpr (by rw [neg_mul, neg_div, neg_mul]; linarith [hexp_arg])
    have hJ_sq : Real.besselJ ν x ^ 2 ≤ C_B ^ 2 * Real.exp (-(2 / 5 : ℝ) * ν) := by
      have h1 := pow_le_pow_left₀ hJ_pos.le
        (hJ_self.trans (mul_le_mul hJ_ν hexp_le (Real.exp_pos _).le hC_B.le)) 2
      rw [mul_pow, ← Real.exp_nat_mul] at h1
      simpa only [show ((2 : ℕ) : ℝ) * (-(1 / 5 : ℝ) * ν) = -(2 / 5 : ℝ) * ν by
        push_cast; ring] using h1
    calc C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / x) ^ (2 * α + 1) * Real.besselJ ν x ^ 2
        ≤ C_A * 1 * ν ^ (2 * α + 1) * (C_B ^ 2 * Real.exp (-(2 / 5 : ℝ) * ν)) := by gcongr
      _ = C_A * C_B ^ 2 * ν ^ (2 * α + 1) * Real.exp (-(2 / 5 : ℝ) * ν) := by ring
  have hcard : (S₁.card : ℝ) ≤ ν := by
    have hsub : S₁ ⊆ Finset.Ico 1 (⌊ν⌋₊ + 1) := fun l hl ↦ by
      have hl_x := (Finset.mem_filter.mp hl).2; have := Real.pi_gt_three
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hl).1).1,
        Nat.lt_succ_of_le (Nat.le_floor (by nlinarith))⟩
    exact (Nat.cast_le.mpr (by simpa [Nat.card_Ico] using Finset.card_le_card hsub)).trans
      (Nat.floor_le hν_pos.le)
  have hpow_comb : ν * (C_A * C_B ^ 2 * ν ^ (2 * α + 1) * Real.exp (-(2 / 5 : ℝ) * ν)) =
      C_A * C_B ^ 2 * (ν ^ (2 * α + 2 + 2 * r) * Real.exp (-(2 / 5 : ℝ) * ν)) * ν ^ (-2 * r) := by
    have h1 : ν * ν ^ (2 * α + 1) = ν ^ (2 * α + 2 + 2 * r) * ν ^ (-2 * r) := by
      nth_rw 1 [← Real.rpow_one ν]
      rw [← Real.rpow_add hν_pos, ← Real.rpow_add hν_pos]
      congr 1; ring
    rw [show ν * (C_A * C_B ^ 2 * ν ^ (2 * α + 1) * Real.exp (-(2 / 5 : ℝ) * ν)) =
        C_A * C_B ^ 2 * (ν * ν ^ (2 * α + 1)) * Real.exp (-(2 / 5 : ℝ) * ν) by ring, h1]; ring
  have hsum : (∑ l ∈ S₁, C_A * (1 + (l : ℝ)) ^ (-2 * r) *
        (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) * Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2) ≤
      ν * (C_A * C_B ^ 2 * ν ^ (2 * α + 1) * Real.exp (-(2 / 5 : ℝ) * ν)) :=
    (Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity))
  exact hsum.trans (by
    rw [hpow_comb]; exact mul_le_mul_of_nonneg_right (by gcongr; exact hK ν hν) (by positivity))

private lemma sum_region2_le {α r C_A C_B : ℝ} (hC_A : 0 < C_A) (hC_B : 0 < C_B)
    (hB : ∀ ν x : ℝ, 1 ≤ ν → 0 < x → |Real.besselJ ν x| ≤ C_B * ν ^ (-(1 / 3 : ℝ)))
    (hα : -(1 / 2 : ℝ) ≤ α) (hr : 1 / 2 < r) :
    ∃ C₂ > 0, ∀ (ν : ℝ), 1 ≤ ν → ∀ (M : ℕ),
      ∑ l ∈ (Finset.Ico (1 : ℕ) (M + 1)).filter
          (fun l : ℕ ↦ ν / 2 < 2 * Real.pi * (l : ℝ) ∧ 2 * Real.pi * (l : ℝ) ≤ ν),
        C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤ C₂ * ν ^ (-2 * r) := by
  let C_J : ℝ := 2 * C_B ^ 2 + 9 * C_B ^ 2 / (32 * Real.pi ^ 3)
  let C₂ : ℝ := C_A * 2 ^ (2 * α + 1) * (4 * Real.pi) ^ (2 * r) * C_J
  refine ⟨C₂, by positivity, fun ν hν M ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  let S₂ := (Finset.Ico (1 : ℕ) (M + 1)).filter
    (fun l : ℕ ↦ ν / 2 < 2 * Real.pi * (l : ℝ) ∧ 2 * Real.pi * (l : ℝ) ≤ ν)
  have hp : 0 ≤ 2 * α + 1 := by linarith
  have hsplit : ∑ l ∈ S₂,
        C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
      C_A * 2 ^ (2 * α + 1) * (4 * Real.pi) ^ (2 * r) * ν ^ (-2 * r) *
        ∑ l ∈ S₂, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl_gt := (Finset.mem_filter.mp hl).2.1
    have hl_pos : (0 : ℝ) < l :=
      Nat.cast_pos.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hl).1).1
    have hx_pos : 0 < 2 * Real.pi * (l : ℝ) := by positivity
    have h1l := inv_one_add_rpow_le (c := 4 * Real.pi) (r := r) (by positivity) hν_pos
      (by linarith) (by linarith : ν < 4 * Real.pi * (l : ℝ))
    have hνx : (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) ≤ (2 : ℝ) ^ (2 * α + 1) :=
      Real.rpow_le_rpow (div_nonneg hν_pos.le hx_pos.le)
        ((div_le_iff₀ hx_pos).mpr (by linarith)) hp
    calc C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2
        ≤ C_A * ((4 * Real.pi) ^ (2 * r) * ν ^ (-2 * r)) * 2 ^ (2 * α + 1) *
            Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  let L₀ : ℕ := ⌊ν / (2 * Real.pi)⌋₊
  let K : ℕ := ⌊ν ^ (1 / 3 : ℝ)⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hν (by norm_num))
  have hS₂_le_L₀ : ∀ l ∈ S₂, l ≤ L₀ := fun l hl ↦
    Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by linarith [(Finset.mem_filter.mp hl).2.2]))
  let S₂a := S₂.filter (fun l ↦ L₀ - l ≤ K)
  let S₂b := S₂.filter (fun l ↦ K < L₀ - l)
  have hS₂_part : ∑ l ∈ S₂, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 =
      ∑ l ∈ S₂a, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 +
        ∑ l ∈ S₂b, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S₂ (fun l ↦ L₀ - l ≤ K),
      Finset.filter_congr fun l _ ↦ not_le]
  have ha_le : ∑ l ∈ S₂a, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤ 2 * C_B ^ 2 := by
    have hinj_a : Set.InjOn (fun l ↦ L₀ - l) S₂a := fun l₁ hl₁ l₂ hl₂ heq ↦ by
      have h1 := hS₂_le_L₀ l₁ (Finset.mem_filter.mp hl₁).1
      have h2 := hS₂_le_L₀ l₂ (Finset.mem_filter.mp hl₂).1
      dsimp only at heq; omega
    have hsub_a : S₂a.image (fun l ↦ L₀ - l) ⊆ Finset.range (K + 1) := by
      rintro j hj; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hl).2)
    have hc : S₂a.card ≤ K + 1 :=
      (Finset.card_image_of_injOn hinj_a).symm ▸
        (Finset.card_le_card hsub_a).trans_eq (Finset.card_range (K + 1))
    have hcard_a : (S₂a.card : ℝ) ≤ 2 * ν ^ (1 / 3 : ℝ) := by
      have hK_le : (K : ℝ) ≤ ν ^ (1 / 3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hν_pos.le _)
      have h1_le : (1 : ℝ) ≤ ν ^ (1 / 3 : ℝ) := Real.one_le_rpow hν (by norm_num)
      linarith [show (S₂a.card : ℝ) ≤ (K : ℝ) + 1 by exact_mod_cast hc]
    have hterm_a : ∀ l ∈ S₂a,
        Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤ C_B ^ 2 * ν ^ (-(2 / 3 : ℝ)) := fun l hl ↦
      besselJ_sq_le_rpow_neg_two_thirds hB hν (mul_pos (by positivity)
        (Nat.cast_pos.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hl).1).1).1))
    have hsum_a : ∑ l ∈ S₂a, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
        2 * ν ^ (1 / 3 : ℝ) * (C_B ^ 2 * ν ^ (-(2 / 3 : ℝ))) :=
      (Finset.sum_le_sum hterm_a).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_a (by positivity))
    have hcomb_a : 2 * ν ^ (1 / 3 : ℝ) * (C_B ^ 2 * ν ^ (-(2 / 3 : ℝ))) =
        2 * C_B ^ 2 * ν ^ (-(1 / 3 : ℝ)) := by
      have h1 : ν ^ (1 / 3 : ℝ) * ν ^ (-(2 / 3 : ℝ)) = ν ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hν_pos]; congr 1; norm_num
      linear_combination 2 * C_B ^ 2 * h1
    exact hsum_a.trans (hcomb_a ▸ mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hν (by norm_num)))
  have hb_le : ∑ l ∈ S₂b, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
      9 * C_B ^ 2 / (32 * Real.pi ^ 3) := by
    have hL₀_le : 2 * Real.pi * (L₀ : ℝ) ≤ ν := by
      have h := Nat.floor_le (div_nonneg hν_pos.le (by positivity) : 0 ≤ ν / (2 * Real.pi))
      rw [le_div_iff₀ (by positivity)] at h; linarith
    have hterm_b : ∀ l ∈ S₂b,
        Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
          (9 * C_B ^ 2 / (32 * Real.pi ^ 3)) *
            (1 / (((L₀ - l : ℕ) : ℝ) - 1) - 1 / ((L₀ - l : ℕ) : ℝ)) := fun l hl ↦ by
      have hl_S₂ := (Finset.mem_filter.mp hl).1
      have hj_gt : K < L₀ - l := (Finset.mem_filter.mp hl).2
      have hl_le_L₀ : l ≤ L₀ := hS₂_le_L₀ l hl_S₂
      have hl_le_ν : 2 * Real.pi * (l : ℝ) ≤ ν := (Finset.mem_filter.mp hl_S₂).2.2
      have hl1 : (0 : ℝ) < l := Nat.cast_pos.mpr
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hl_S₂).1).1
      let x : ℝ := 2 * Real.pi * (l : ℝ)
      let j : ℕ := L₀ - l
      have hj2 : 2 ≤ j := by dsimp [j]; omega
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hνx_ge : 2 * Real.pi * (j : ℝ) ≤ ν - x := by
        dsimp [x, j]; rw [Nat.cast_sub hl_le_L₀]; linarith
      have hx_pos : 0 < x := by dsimp [x]; positivity
      have hJ_pos := Real.besselJ_pos_on_Ioc hν_pos ⟨hx_pos, hl_le_ν⟩
      have hJ_self := Real.besselJ_le_besselJ_self hν ⟨hx_pos, hl_le_ν⟩
      have hJ_ν : Real.besselJ ν ν ≤ C_B * ν ^ (-(1 / 3 : ℝ)) :=
        (le_abs_self _).trans (hB ν ν hν hν_pos)
      let t : ℝ := (2 / 3 : ℝ) * (2 * Real.pi * (j : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt ν
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have ht_le : t ≤ (2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / Real.sqrt ν := by
        have hpow := Real.rpow_le_rpow (by positivity) hνx_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
        dsimp [t]; gcongr
      have hexp_inv : Real.exp (-(2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / Real.sqrt ν) ≤ t⁻¹ := by
        have hexp1 : Real.exp (-(2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / Real.sqrt ν) ≤
            Real.exp (-t) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_mul, neg_div]; linarith [ht_le]
        have hexp2 : Real.exp (-t) ≤ t⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ ht_pos (by linarith [Real.add_one_le_exp t])
        exact hexp1.trans hexp2
      have hJ_sq : Real.besselJ ν x ^ 2 ≤
          (9 * C_B ^ 2 / (32 * Real.pi ^ 3)) * (ν ^ (1 / 3 : ℝ) / (j : ℝ) ^ 3) := by
        have hsq := pow_le_pow_left₀ hJ_pos.le
          (hJ_self.trans (mul_le_mul hJ_ν hexp_inv (Real.exp_pos _).le (by positivity))) 2
        rw [mul_pow, mul_pow, inv_pow] at hsq
        have ht_sq : t ^ 2 = (32 * Real.pi ^ 3 / 9) * (j : ℝ) ^ 3 / ν := by
          dsimp [t]
          rw [div_pow, mul_pow, Real.sq_sqrt hν_pos.le,
            ← Real.rpow_natCast ((2 * Real.pi * (j : ℝ)) ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by positivity),
            show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by push_cast; norm_num,
            Real.rpow_natCast]; ring
        have hν_comb : (ν ^ (-(1 / 3 : ℝ))) ^ 2 * ν = ν ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (ν ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hν_pos.le]
          nth_rw 2 [← Real.rpow_one ν]; rw [← Real.rpow_add hν_pos]; congr 1; norm_num
        refine hsq.trans_eq ?_
        rw [ht_sq, ← hν_comb]; field_simp [Real.pi_ne_zero, hj_pos.ne', hν_pos.ne']
      have hν13_le_j : ν ^ (1 / 3 : ℝ) ≤ (j : ℝ) :=
        (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hj_gt)
      have hj_tele : (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) := by
        have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
          have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
          linarith
        rw [show 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) by
          field_simp [hj1_pos.ne', hj_pos.ne']; ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hfrac_le : ν ^ (1 / 3 : ℝ) / (j : ℝ) ^ 3 ≤ 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) :=
        ((div_le_div_of_nonneg_right hν13_le_j (by positivity)).trans_eq
          (by field_simp [hj_pos.ne'])).trans hj_tele
      change Real.besselJ ν x ^ 2 ≤
        (9 * C_B ^ 2 / (32 * Real.pi ^ 3)) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ))
      exact hJ_sq.trans (mul_le_mul_of_nonneg_left hfrac_le (by positivity))
    have hinj_b : Set.InjOn (fun l ↦ L₀ - l) S₂b := fun l₁ hl₁ l₂ hl₂ heq ↦ by
      have h1 := hS₂_le_L₀ l₁ (Finset.mem_filter.mp hl₁).1
      have h2 := hS₂_le_L₀ l₂ (Finset.mem_filter.mp hl₂).1
      dsimp only at heq; omega
    have hsub_b : S₂b.image (fun l ↦ L₀ - l) ⊆ Finset.Ico (K + 1) (L₀ + 1) := by
      rintro j hj; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).2, Nat.lt_succ_of_le (Nat.sub_le L₀ l)⟩
    have himg : ∑ l ∈ S₂b, (1 / (((L₀ - l : ℕ) : ℝ) - 1) - 1 / ((L₀ - l : ℕ) : ℝ)) =
        ∑ j ∈ S₂b.image (fun l ↦ L₀ - l), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) :=
      (Finset.sum_image (f := fun j : ℕ ↦ 1 / ((j : ℝ) - 1) - 1 / (j : ℝ))
        fun l₁ hl₁ l₂ hl₂ heq ↦ hinj_b hl₁ hl₂ heq).symm
    have hle_ico := Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun j hj _ ↦ by
      have hj2 : 2 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      have hj2_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (by linarith : (0 : ℝ) < (j : ℝ) - 1) (by linarith : (j : ℝ) - 1 ≤ (j : ℝ)))
    have hrew_ico : ∑ j ∈ Finset.Ico (K + 1) (L₀ + 1), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
        ∑ j ∈ Finset.Ico (K + 1) (L₀ + 1), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.cast_sub (by have := (Finset.mem_Ico.mp hj).1; omega : 1 ≤ j), Nat.cast_one]
    have htele := sum_Ico_sub_le (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) (K + 1) (L₀ + 1)
      (by omega) (fun _ ↦ by positivity)
    have hK_inv : (1 : ℝ) / ((K + 1 - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [Nat.add_sub_cancel, one_div_le (by exact_mod_cast (by omega : 0 < K)) zero_lt_one]
      simpa using (show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK1)
    have hsum1 := Finset.sum_le_sum hterm_b
    rw [← Finset.mul_sum] at hsum1
    exact hsum1.trans (mul_le_of_le_one_right (by positivity)
      ((himg ▸ hle_ico).trans (hrew_ico ▸ htele.trans hK_inv)))
  calc ∑ l ∈ S₂, C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2
      ≤ C_A * 2 ^ (2 * α + 1) * (4 * Real.pi) ^ (2 * r) * ν ^ (-2 * r) * C_J := by
        refine (hS₂_part ▸ hsplit).trans ?_; gcongr; dsimp [C_J]; linarith [ha_le, hb_le]
    _ = C₂ * ν ^ (-2 * r) := by dsimp [C₂]; ring

private lemma sum_region3_le {α r C_A C_B C_T : ℝ} (hC_A : 0 < C_A) (hC_B : 0 < C_B)
    (hC_T : 0 < C_T)
    (hB : ∀ ν x : ℝ, 1 ≤ ν → 0 < x → |Real.besselJ ν x| ≤ C_B * ν ^ (-(1 / 3 : ℝ)))
    (hT : ∀ ν x : ℝ, 1 ≤ ν → ν < x → |Real.besselJ ν x| ≤ C_T * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)))
    (hα : -(1 / 2 : ℝ) ≤ α) (hr : 1 / 2 < r) :
    ∃ C₃ > 0, ∀ (ν : ℝ), 1 ≤ ν → ∀ (M : ℕ),
      ∑ l ∈ (Finset.Ico (1 : ℕ) (M + 1)).filter
          (fun l : ℕ ↦ ν < 2 * Real.pi * (l : ℝ) ∧ 2 * Real.pi * (l : ℝ) ≤ 2 * ν),
        C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤ C₃ * ν ^ (-2 * r) := by
  let C_J : ℝ := C_B ^ 2 + 2 * C_T ^ 2 * (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  let C₃ : ℝ := C_A * (2 * Real.pi) ^ (2 * r) * C_J
  refine ⟨C₃, by positivity, fun ν hν M ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  let S₃ := (Finset.Ico (1 : ℕ) (M + 1)).filter
    (fun l : ℕ ↦ ν < 2 * Real.pi * (l : ℝ) ∧ 2 * Real.pi * (l : ℝ) ≤ 2 * ν)
  have hp : 0 ≤ 2 * α + 1 := by linarith
  have hsplit : ∑ l ∈ S₃,
        C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
      C_A * (2 * Real.pi) ^ (2 * r) * ν ^ (-2 * r) *
        ∑ l ∈ S₃, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl_gt := (Finset.mem_filter.mp hl).2.1
    have hl_pos : (0 : ℝ) < l :=
      Nat.cast_pos.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hl).1).1
    have hx_pos : 0 < 2 * Real.pi * (l : ℝ) := by positivity
    have h1l := inv_one_add_rpow_le (c := 2 * Real.pi) (r := r) (by positivity) hν_pos
      (by linarith) hl_gt
    have hνx := Real.rpow_le_one (div_nonneg hν_pos.le hx_pos.le)
      ((div_le_one hx_pos).mpr hl_gt.le) hp
    calc C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2
        ≤ C_A * ((2 * Real.pi) ^ (2 * r) * ν ^ (-2 * r)) * 1 *
            Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  let L₁ : ℕ := ⌊ν / (2 * Real.pi)⌋₊ + 1
  have hL₁_le : ∀ l ∈ S₃, L₁ ≤ l := fun l hl ↦ by
    have hl_gt := (Finset.mem_filter.mp hl).2.1
    by_contra! hlt
    have hle : (l : ℝ) ≤ (⌊ν / (2 * Real.pi)⌋₊ : ℝ) := by
      exact_mod_cast (by omega : l ≤ ⌊ν / (2 * Real.pi)⌋₊)
    have hfl := hle.trans (Nat.floor_le (div_nonneg hν_pos.le (by positivity)))
    rw [le_div_iff₀ (by positivity)] at hfl; linarith
  let S₃a := S₃.filter (fun l ↦ l = L₁)
  let S₃b := S₃.filter (fun l ↦ L₁ < l)
  have hS₃_part : ∑ l ∈ S₃, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 =
      ∑ l ∈ S₃a, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 +
        ∑ l ∈ S₃b, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S₃ (fun l ↦ l = L₁)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp only [Finset.mem_filter, S₃b]
    exact ⟨fun ⟨hl, hne⟩ ↦ ⟨hl, lt_of_le_of_ne (hL₁_le l hl) (Ne.symm hne)⟩,
      fun ⟨hl, hlt⟩ ↦ ⟨hl, hlt.ne'⟩⟩
  have ha_le : ∑ l ∈ S₃a, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤ C_B ^ 2 := by
    have hterm : ∀ l ∈ S₃a, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤ C_B ^ 2 := fun l hl ↦ by
      have hl1 : (0 : ℝ) < l := Nat.cast_pos.mpr
        (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).1
      exact (besselJ_sq_le_rpow_neg_two_thirds hB hν (by positivity)).trans
        (mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hν (by norm_num)))
    have hc : (S₃a.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card fun l hl ↦
        Finset.mem_singleton.mpr (Finset.mem_filter.mp hl).2).trans_eq (Finset.card_singleton L₁)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_of_le_one_left (by positivity) hc
  have hb_le : ∑ l ∈ S₃b, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
      2 * C_T ^ 2 * (4 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
    have hL₁_gt : ν < 2 * Real.pi * (L₁ : ℝ) := by
      have hlt : ν / (2 * Real.pi) < (L₁ : ℝ) := by
        simpa [L₁, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (ν / (2 * Real.pi))
      rw [div_lt_iff₀ (by positivity)] at hlt; linarith
    have hterm : ∀ l ∈ S₃b,
        Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
          C_T ^ 2 * (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) *
            (2 * (Real.sqrt ((l - L₁ : ℕ) : ℝ) -
              Real.sqrt ((l - L₁ - 1 : ℕ) : ℝ))) := fun l hl ↦ by
      have hl_S₃ := (Finset.mem_filter.mp hl).1
      have hlt : L₁ < l := (Finset.mem_filter.mp hl).2
      let x : ℝ := 2 * Real.pi * (l : ℝ)
      let j : ℕ := l - L₁
      have hj1 : 1 ≤ j := by dsimp [j]; omega
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      have hl_eq : (l : ℝ) = (L₁ : ℝ) + (j : ℝ) := by dsimp [j]; rw [Nat.cast_sub hlt.le]; ring
      have hdiff_lb : 2 * Real.pi * (j : ℝ) ≤ x - ν := by dsimp [x]; rw [hl_eq]; linarith
      have hx_gt : ν < x := (Finset.mem_filter.mp hl_S₃).2.1
      have hprod_lb : 4 * Real.pi * ν * (j : ℝ) ≤ x ^ 2 - ν ^ 2 := by
        have hmul := mul_le_mul (by linarith : 2 * ν ≤ x + ν) hdiff_lb
          (by positivity) (by positivity)
        nlinarith
      have hrpow_le : (x ^ 2 - ν ^ 2) ^ (-(1 / 2 : ℝ)) ≤
          (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4 * Real.pi * ν * (j : ℝ))
          hprod_lb (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rwa [Real.mul_rpow (by positivity) hj_pos.le,
          Real.mul_rpow (by positivity) hν_pos.le] at h1
      have hsqrt_le : Real.sqrt ((j - 1 : ℕ) : ℝ) ≤ Real.sqrt (j : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le j 1))
      have hdiff_sq : (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) *
          (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ)) = 1 := by
        have hsq1 : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt (Nat.cast_nonneg j)
        have hsq2 : Real.sqrt ((j - 1 : ℕ) : ℝ) ^ 2 = ((j - 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have hsub : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hj1]; norm_num
        nlinarith
      have hj_rpow : (j : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) := by
        have h1_le : 1 ≤ (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) *
            (2 * Real.sqrt (j : ℝ)) :=
          hdiff_sq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsqrt_le))
        rw [Real.rpow_neg (Nat.cast_nonneg j), ← Real.sqrt_eq_rpow, inv_eq_one_div,
          div_le_iff₀ (Real.sqrt_pos.mpr hj_pos)]
        linarith
      calc Real.besselJ ν x ^ 2
          ≤ C_T ^ 2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 2 : ℝ)) := besselJ_sq_turning_le hT hν hx_gt
        _ ≤ C_T ^ 2 * ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) *
              (2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)))) := by
            gcongr; exact hrpow_le.trans (mul_le_mul_of_nonneg_left hj_rpow (by positivity))
        _ = _ := by dsimp [j]; ring
    have hinj : Set.InjOn (fun l ↦ l - L₁) S₃b := fun l₁ hl₁ l₂ hl₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hl₁).2; have h2 := (Finset.mem_filter.mp hl₂).2
      dsimp only at heq; omega
    have hsub : S₃b.image (fun l ↦ l - L₁) ⊆ Finset.Ico (1 : ℕ) (⌊ν⌋₊ + 1) := by
      rintro j hj; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      have hlt : L₁ < l := (Finset.mem_filter.mp hl).2
      have hl_2ν := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2.2
      have := Real.pi_gt_three
      exact Finset.mem_Ico.mpr ⟨by omega,
        Nat.lt_succ_of_le (le_trans (Nat.sub_le l L₁) (Nat.le_floor (by nlinarith)))⟩
    have himg : ∑ l ∈ S₃b, (Real.sqrt ((l - L₁ : ℕ) : ℝ) -
          Real.sqrt ((l - L₁ - 1 : ℕ) : ℝ)) =
        ∑ j ∈ S₃b.image (fun l ↦ l - L₁),
          (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) :=
      (Finset.sum_image (f := fun j : ℕ ↦ Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ))
        fun l₁ hl₁ l₂ hl₂ heq ↦ hinj hl₁ hl₂ heq).symm
    have hico := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by
      exact sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le j 1)))
    have htele := sum_Ico_succ_sub (fun j : ℕ ↦ Real.sqrt (j : ℝ)) ⌊ν⌋₊
    simp only [Nat.cast_zero, Real.sqrt_zero, sub_zero] at htele
    have hsum_bd : ∑ l ∈ S₃b, (Real.sqrt ((l - L₁ : ℕ) : ℝ) -
        Real.sqrt ((l - L₁ - 1 : ℕ) : ℝ)) ≤ Real.sqrt ν :=
      (himg ▸ hico).trans (htele ▸ Real.sqrt_le_sqrt (Nat.floor_le hν_pos.le))
    have hν_cancel : ν ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt ν) = 2 := by
      rw [Real.rpow_neg hν_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hν_pos).ne']
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    calc ∑ l ∈ S₃b, Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2
        ≤ C_T ^ 2 * (4 * Real.pi) ^ (-(1 / 2 : ℝ)) *
            (ν ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt ν)) := by
          refine hsum1.trans ?_; rw [mul_assoc _ (ν ^ (-(1 / 2 : ℝ)))]; gcongr
      _ = 2 * C_T ^ 2 * (4 * Real.pi) ^ (-(1 / 2 : ℝ)) := by rw [hν_cancel]; ring
  calc ∑ l ∈ S₃, C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2
      ≤ C_A * (2 * Real.pi) ^ (2 * r) * ν ^ (-2 * r) * C_J := by
        refine (hS₃_part ▸ hsplit).trans ?_; gcongr; dsimp [C_J]; linarith [ha_le, hb_le]
    _ = C₃ * ν ^ (-2 * r) := by dsimp [C₃]; ring

private lemma sum_region4_le {α r C_A C_T : ℝ} (hC_A : 0 < C_A) (hC_T : 0 < C_T)
    (hT : ∀ ν x : ℝ, 1 ≤ ν → ν < x → |Real.besselJ ν x| ≤ C_T * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)))
    (hα : -(1 / 2 : ℝ) ≤ α) (hr : 1 / 2 < r) :
    ∃ C₄ > 0, ∀ (ν : ℝ), 1 ≤ ν → ∀ (M : ℕ),
      ∑ l ∈ (Finset.Ico (1 : ℕ) (M + 1)).filter (fun l : ℕ ↦ 2 * ν < 2 * Real.pi * (l : ℝ)),
        C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤ C₄ * ν ^ (-2 * r) := by
  let C_pre : ℝ := C_A * C_T ^ 2 / (Real.sqrt 3 * Real.pi)
  let C₄ : ℝ := 2 * C_pre * Real.pi ^ (2 * r)
  have hCpre_pos : 0 < C_pre := by positivity
  refine ⟨C₄, by positivity, fun ν hν M ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  let S₄ := (Finset.Ico (1 : ℕ) (M + 1)).filter (fun l : ℕ ↦ 2 * ν < 2 * Real.pi * (l : ℝ))
  have hp : 0 ≤ 2 * α + 1 := by linarith
  have hterm : ∀ l ∈ S₄,
      C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
        Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 ≤
      C_pre * (l : ℝ) ^ (-(2 * r + 1)) := fun l hl ↦ by
    have hl_mem := (Finset.mem_filter.mp hl).1
    have hl_gt := (Finset.mem_filter.mp hl).2
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (Finset.mem_Ico.mp hl_mem).1
    let x : ℝ := 2 * Real.pi * (l : ℝ)
    have hx_gt : ν < x := by dsimp [x]; linarith
    have hνx_le : (ν / x) ^ (2 * α + 1) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hν_pos.le (by dsimp [x]; positivity))
        ((div_le_one (by dsimp [x]; positivity)).mpr hx_gt.le) hp
    have h1l_le : (1 + (l : ℝ)) ^ (-2 * r) ≤ (l : ℝ) ^ (-2 * r) :=
      Real.rpow_le_rpow_of_nonpos hl_pos (by linarith) (by linarith : -2 * r ≤ 0)
    have hdiff_lb : 3 * Real.pi ^ 2 * (l : ℝ) ^ 2 ≤ x ^ 2 - ν ^ 2 := by
      have h4 : 4 * ν ^ 2 ≤ x ^ 2 := by nlinarith
      have hx2 : x ^ 2 = 4 * Real.pi ^ 2 * (l : ℝ) ^ 2 := by dsimp [x]; ring
      linarith
    have hrpow_le : (x ^ 2 - ν ^ 2) ^ (-(1 / 2 : ℝ)) ≤
        (Real.sqrt 3 * Real.pi)⁻¹ * (l : ℝ) ^ (-1 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 3 * Real.pi ^ 2 * (l : ℝ) ^ 2)
        hdiff_lb (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hsqrt_eq : Real.sqrt (3 * Real.pi ^ 2 * (l : ℝ) ^ 2) =
          Real.sqrt 3 * Real.pi * (l : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hl_pos.le]
      refine h1.trans_eq ?_
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, hsqrt_eq,
        mul_inv, Real.rpow_neg_one]
    have hl_comb : (l : ℝ) ^ (-2 * r) * (l : ℝ) ^ (-1 : ℝ) = (l : ℝ) ^ (-(2 * r + 1)) := by
      rw [← Real.rpow_add hl_pos]; congr 1; ring
    have hJ_bd : Real.besselJ ν x ^ 2 ≤
        C_T ^ 2 * ((Real.sqrt 3 * Real.pi)⁻¹ * (l : ℝ) ^ (-1 : ℝ)) :=
      (besselJ_sq_turning_le hT hν hx_gt).trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    calc C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / x) ^ (2 * α + 1) * Real.besselJ ν x ^ 2
        ≤ C_A * (l : ℝ) ^ (-2 * r) * 1 *
            (C_T ^ 2 * ((Real.sqrt 3 * Real.pi)⁻¹ * (l : ℝ) ^ (-1 : ℝ))) := by gcongr
      _ = C_pre * ((l : ℝ) ^ (-2 * r) * (l : ℝ) ^ (-1 : ℝ)) := by dsimp [C_pre]; ring
      _ = C_pre * (l : ℝ) ^ (-(2 * r + 1)) := by rw [hl_comb]
  let L₂ : ℕ := ⌊ν / Real.pi⌋₊ + 1
  have hL₂_pos : 1 ≤ L₂ := Nat.succ_le_succ (Nat.zero_le _)
  have hL₂_gt : ν / Real.pi < (L₂ : ℝ) := by simpa [L₂] using Nat.lt_floor_add_one (ν / Real.pi)
  have hS₄_sub : S₄ ⊆ Finset.Ico L₂ (2 ^ M * L₂) := fun l hl ↦ by
    have hl_mem := (Finset.mem_filter.mp hl).1; have hl_gt := (Finset.mem_filter.mp hl).2
    have hl_le_M : l ≤ M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hl_mem).2
    have hL₂_le_l : L₂ ≤ l := by
      by_contra! hlt
      have h1 : (l : ℝ) ≤ (⌊ν / Real.pi⌋₊ : ℝ) := by exact_mod_cast (by omega : l ≤ ⌊ν / Real.pi⌋₊)
      have h2 := h1.trans (Nat.floor_le (div_nonneg hν_pos.le Real.pi_pos.le))
      rw [le_div_iff₀ Real.pi_pos] at h2; linarith
    have hM := Nat.lt_two_pow_self (n := M); have hpow := Nat.le_mul_of_pos_right (2 ^ M) hL₂_pos
    exact Finset.mem_Ico.mpr ⟨hL₂_le_l, by omega⟩
  have hIco_sub : ∀ n : ℕ, Finset.Ico L₂ (2 ^ n * L₂) ⊆
      (Finset.range n).biUnion (fun q ↦ Finset.Ico (2 ^ q * L₂) (2 ^ (q + 1) * L₂)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        intro l hl; rw [Finset.mem_Ico] at hl; rw [Finset.mem_biUnion]
        rcases lt_or_ge l (2 ^ n * L₂) with hlt | hge
        · obtain ⟨q, hq, hql⟩ := Finset.mem_biUnion.mp (ih (Finset.mem_Ico.mpr ⟨hl.1, hlt⟩))
          exact ⟨q, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hq)), hql⟩
        · exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), Finset.mem_Ico.mpr ⟨hge, hl.2⟩⟩
  have hshell : ∀ q : ℕ,
      ∑ l ∈ Finset.Ico (2 ^ q * L₂) (2 ^ (q + 1) * L₂), (l : ℝ) ^ (-(2 * r + 1)) ≤
        (L₂ : ℝ) ^ (-2 * r) * ((2 : ℝ) ^ (-2 * r)) ^ q := fun q ↦ by
    let b : ℕ := 2 ^ q * L₂
    have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (mul_pos (pow_pos zero_lt_two q) hL₂_pos)
    have hterm_q : ∀ l ∈ Finset.Ico (2 ^ q * L₂) (2 ^ (q + 1) * L₂),
        (l : ℝ) ^ (-(2 * r + 1)) ≤ (b : ℝ) ^ (-(2 * r + 1)) := fun l hl ↦
      Real.rpow_le_rpow_of_nonpos hb_rpos (by exact_mod_cast (Finset.mem_Ico.mp hl).1) (by linarith)
    have hcard_q : (Finset.Ico (2 ^ q * L₂) (2 ^ (q + 1) * L₂)).card = b := by
      rw [Nat.card_Ico, show 2 ^ (q + 1) * L₂ = 2 * (2 ^ q * L₂) by rw [pow_succ]; ring]
      dsimp [b]; omega
    refine (Finset.sum_le_sum hterm_q).trans_eq ?_
    rw [Finset.sum_const, hcard_q, nsmul_eq_mul]
    have hcomb : (b : ℝ) * (b : ℝ) ^ (-(2 * r + 1)) = (b : ℝ) ^ (-2 * r) := by
      nth_rw 1 [← Real.rpow_one (b : ℝ)]; rw [← Real.rpow_add hb_rpos]; congr 1; ring
    have hb_cast : (b : ℝ) = (2 : ℝ) ^ q * (L₂ : ℝ) := by dsimp [b]; push_cast; ring
    rw [hcomb, hb_cast, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_mul zero_le_two, mul_comm (q : ℝ) (-2 * r),
      Real.rpow_mul zero_le_two, Real.rpow_natCast, mul_comm]
  have hgeom : ∑ q ∈ Finset.range M, (L₂ : ℝ) ^ (-2 * r) * ((2 : ℝ) ^ (-2 * r)) ^ q ≤
      2 * (L₂ : ℝ) ^ (-2 * r) := by
    rw [← Finset.mul_sum]
    have ha1 : (2 : ℝ) ^ (-2 * r) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    linarith [mul_le_mul_of_nonneg_left (sum_range_pow_le_two (by positivity) ha1 M)
      (Real.rpow_nonneg (Nat.cast_nonneg L₂) (-2 * r))]
  have hL₂_rpow : (L₂ : ℝ) ^ (-2 * r) ≤ Real.pi ^ (2 * r) * ν ^ (-2 * r) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hν_pos Real.pi_pos)
      hL₂_gt.le (by linarith : -2 * r ≤ 0)
    rwa [Real.div_rpow hν_pos.le Real.pi_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg Real.pi_pos.le, show -(-2 * r) = 2 * r by ring,
      mul_comm (ν ^ (-2 * r))] at h1
  calc ∑ l ∈ S₄, C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
          Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2
      ≤ C_pre * ∑ l ∈ S₄, (l : ℝ) ^ (-(2 * r + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ C_pre * ∑ l ∈ (Finset.range M).biUnion
          (fun q ↦ Finset.Ico (2 ^ q * L₂) (2 ^ (q + 1) * L₂)), (l : ℝ) ^ (-(2 * r + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (hS₄_sub.trans (hIco_sub M)) fun _ _ _ ↦ by positivity) hCpre_pos.le
    _ ≤ C_pre * ∑ q ∈ Finset.range M,
          ∑ l ∈ Finset.Ico (2 ^ q * L₂) (2 ^ (q + 1) * L₂), (l : ℝ) ^ (-(2 * r + 1)) :=
        mul_le_mul_of_nonneg_left (sum_biUnion_le_of_nonneg _ _ _ fun _ ↦ by positivity)
          hCpre_pos.le
    _ ≤ C_pre * ∑ q ∈ Finset.range M, (L₂ : ℝ) ^ (-2 * r) * ((2 : ℝ) ^ (-2 * r)) ^ q :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hshell q) hCpre_pos.le
    _ ≤ C_pre * (2 * (L₂ : ℝ) ^ (-2 * r)) := mul_le_mul_of_nonneg_left hgeom hCpre_pos.le
    _ ≤ C_pre * (2 * (Real.pi ^ (2 * r) * ν ^ (-2 * r))) := by gcongr
    _ = C₄ * ν ^ (-2 * r) := by dsimp [C₄]; ring

end BesselSobolev1D

/-- 1D Bessel–Sobolev inequality: for all `α ≥ -1/2` and `r > 1/2`, there exists `C > 0`
(depending only on `α` and `r`) such that for every `k : ℕ`,
`∑' l : ℤ, (1 + |l|) ^ (-2 * r) * ‖jacobiFourier1D α k l‖ ^ 2 ≤ C * (1 + k) ^ (-2 * r)`. -/
theorem tsum_sobolev_norm_sq_jacobiFourier1D_le {α r : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (hr : 1 / 2 < r) :
    ∃ C > 0, ∀ k : ℕ,
      ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (-2 * r) * ‖jacobiFourier1D α k l‖ ^ 2 ≤
        C * (1 + (k : ℝ)) ^ (-2 * r) := by
  have hα' : -1 < α := by linarith
  have hsum_p : Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ (-2 * r)) :=
    TauCeti.summable_one_add_abs_int_rpow (by linarith)
  let C₀ : ℝ := hAlpha α 0 * ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (-2 * r)
  have hC₀_pos : 0 < C₀ := by
    have h1 : (1 : ℝ) ≤ ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (-2 * r) := by
      simpa using hsum_p.le_tsum (0 : ℤ) fun _ _ ↦ by positivity
    exact mul_pos (hAlpha_pos hα' 0) (by linarith)
  obtain ⟨C_A, hCA_pos, hCA⟩ := norm_jacobiFourier1D_sq_le_bessel_prefactor hα
  obtain ⟨C_B, hCB_pos, hCB⟩ := Real.abs_besselJ_le_rpow_neg_third
  obtain ⟨C_T, hCT_pos, hCT⟩ := Real.abs_besselJ_le_turning
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_region1_le hCA_pos hCB_pos hCB hα hr
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := sum_region2_le hCA_pos hCB_pos hCB hα hr
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := sum_region3_le hCA_pos hCB_pos hCT_pos hCB hCT hα hr
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := sum_region4_le hCA_pos hCT_pos hCT hα hr
  let C_pos : ℝ := 2 * (C₁ + C₂ + C₃ + C₄) * 2 ^ (2 * r)
  refine ⟨max C₀ C_pos, lt_max_of_lt_left hC₀_pos, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsum_0 := summable_sobolev_norm_sq_jacobiFourier1D hα hr 0
    have hterm0 : ∀ l : ℤ,
        (1 + |(l : ℝ)|) ^ (-2 * r) * ‖jacobiFourier1D α 0 l‖ ^ 2 ≤
          hAlpha α 0 * (1 + |(l : ℝ)|) ^ (-2 * r) := fun l ↦ by
      have hsq : ‖jacobiFourier1D α 0 l‖ ^ 2 ≤ hAlpha α 0 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_jacobiFourier1D_le hα 0 l) 2).trans_eq
          (Real.sq_sqrt (hAlpha_pos hα' 0).le)
      rw [mul_comm (hAlpha α 0)]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hle_C₀ : (∑' l : ℤ, (1 + |(l : ℝ)|) ^ (-2 * r) * ‖jacobiFourier1D α 0 l‖ ^ 2) ≤ C₀ :=
      (hsum_0.tsum_le_tsum hterm0 (hsum_p.mul_left _)).trans_eq tsum_mul_left
    simpa only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one] using
      hle_C₀.trans (le_max_left C₀ C_pos)
  · have hsum_k := summable_sobolev_norm_sq_jacobiFourier1D hα hr k
    have hf0 : (1 + |((0 : ℤ) : ℝ)|) ^ (-2 * r) * ‖jacobiFourier1D α k 0‖ ^ 2 = 0 := by
      rw [jacobiFourier1D_zero_right hα' k, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne']; simp
    have hfneg : ∀ l : ℤ,
        (1 + |((-l : ℤ) : ℝ)|) ^ (-2 * r) * ‖jacobiFourier1D α k (-l)‖ ^ 2 =
          (1 + |(l : ℝ)|) ^ (-2 * r) * ‖jacobiFourier1D α k l‖ ^ 2 := fun l ↦ by
      rw [jacobiFourier1D_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Int.cast_neg, abs_neg]
    rw [tsum_int_eq_two_mul_tsum_nat_succ hsum_k hf0 hfneg]
    let g : ℕ → ℝ := fun l ↦ (1 + (l : ℝ)) ^ (-2 * r) * ‖jacobiFourier1D α k (l : ℤ)‖ ^ 2
    let ν : ℝ := (k : ℝ) + α + 1 / 2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hν : 1 ≤ ν := by dsimp [ν]; linarith
    have hpart_le : ∀ M : ℕ, ∑ l ∈ Finset.Ico (1 : ℕ) (M + 1), g l ≤
        (C₁ + C₂ + C₃ + C₄) * ν ^ (-2 * r) := fun M ↦ by
      let S := Finset.Ico (1 : ℕ) (M + 1)
      let S₁ := S.filter (fun l : ℕ ↦ 2 * Real.pi * (l : ℝ) ≤ ν / 2)
      let S₂ := S.filter (fun l : ℕ ↦ ν / 2 < 2 * Real.pi * (l : ℝ) ∧ 2 * Real.pi * (l : ℝ) ≤ ν)
      let S₃ := S.filter (fun l : ℕ ↦ ν < 2 * Real.pi * (l : ℝ) ∧ 2 * Real.pi * (l : ℝ) ≤ 2 * ν)
      let S₄ := S.filter (fun l : ℕ ↦ 2 * ν < 2 * Real.pi * (l : ℝ))
      have hS_sub : S ⊆ ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := fun l hl ↦ by
        rcases le_or_gt (2 * Real.pi * (l : ℝ)) (ν / 2) with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, h1⟩)))
        · rcases le_or_gt (2 * Real.pi * (l : ℝ)) ν with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, h1, h2⟩)))
          · rcases le_or_gt (2 * Real.pi * (l : ℝ)) (2 * ν) with h3 | h3
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hl, h2, h3⟩))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, h3⟩)
      have hg_nn : ∀ l : ℕ, 0 ≤ g l := fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
      have hunion : ∀ A B : Finset ℕ, ∑ l ∈ A ∪ B, g l ≤ ∑ l ∈ A, g l + ∑ l ∈ B, g l := fun A B ↦
        by linarith [Finset.sum_union_inter (f := g) (s₁ := A) (s₂ := B),
          Finset.sum_nonneg fun l (_ : l ∈ A ∩ B) ↦ hg_nn l]
      have hle_sum : ∑ l ∈ S, g l ≤
          (∑ l ∈ S₁, g l) + (∑ l ∈ S₂, g l) + (∑ l ∈ S₃, g l) + (∑ l ∈ S₄, g l) := by
        have h0 := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun l _ _ ↦ hg_nn l
        linarith [hunion ((S₁ ∪ S₂) ∪ S₃) S₄, hunion (S₁ ∪ S₂) S₃, hunion S₁ S₂]
      have hg_le : ∀ l ∈ S, g l ≤
          C_A * (1 + (l : ℝ)) ^ (-2 * r) * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
            Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2 := fun l hl ↦ by
        have hbd := hCA k hk l (Finset.mem_Ico.mp hl).1
        calc g l = (1 + (l : ℝ)) ^ (-2 * r) * ‖jacobiFourier1D α k (l : ℤ)‖ ^ 2 := rfl
          _ ≤ (1 + (l : ℝ)) ^ (-2 * r) * (C_A * (ν / (2 * Real.pi * (l : ℝ))) ^ (2 * α + 1) *
                Real.besselJ ν (2 * Real.pi * (l : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = _ := by ring
      have hbd := fun (T : Finset ℕ) (hTS : T ⊆ S) ↦
        Finset.sum_le_sum fun l hl ↦ hg_le l (hTS hl)
      linarith [hbd S₁ (Finset.filter_subset _ _), hC₁ ν hν M,
        hbd S₂ (Finset.filter_subset _ _), hC₂ ν hν M,
        hbd S₃ (Finset.filter_subset _ _), hC₃ ν hν M,
        hbd S₄ (Finset.filter_subset _ _), hC₄ ν hν M]
    have hsum_pos : Summable (fun n : ℕ ↦ g (n + 1)) :=
      (hsum_k.comp_injective (fun a b h ↦ by injection h with h; omega :
        Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)))).congr fun n ↦ by
        dsimp [g, Function.comp_def]; push_cast; rw [abs_of_nonneg (by positivity)]
    have htsum_bd : (∑' n : ℕ, g (n + 1)) ≤ (C₁ + C₂ + C₃ + C₄) * ν ^ (-2 * r) := by
      refine hsum_pos.tsum_le_of_sum_le fun s ↦ ?_
      let M : ℕ := s.sup id + 1
      have hsub : s.image (· + 1) ⊆ Finset.Ico (1 : ℕ) (M + 1) := by
        rintro l hl; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
        have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
        exact Finset.mem_Ico.mpr ⟨by omega, by dsimp [M]; omega⟩
      have himg : ∑ n ∈ s, g (n + 1) = ∑ l ∈ s.image (· + 1), g l :=
        (Finset.sum_image fun a _ b _ h ↦ by omega).symm
      exact (himg ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ by
        dsimp [g]; positivity).trans (hpart_le M)
    have htsum_eq :
        (∑' n : ℕ, (1 + |(((n + 1 : ℕ) : ℤ) : ℝ)|) ^ (-2 * r) *
          ‖jacobiFourier1D α k ((n + 1 : ℕ) : ℤ)‖ ^ 2) = ∑' n : ℕ, g (n + 1) :=
      tsum_congr fun n ↦ by dsimp [g]; push_cast; rw [abs_of_nonneg (by positivity)]
    have hν_rpow : ν ^ (-2 * r) ≤ 2 ^ (2 * r) * (1 + (k : ℝ)) ^ (-2 * r) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + (k : ℝ)) / 2)
        (by dsimp [ν]; linarith : (1 + (k : ℝ)) / 2 ≤ ν) (by linarith : -2 * r ≤ 0)
      rwa [Real.div_rpow (by positivity) zero_le_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two, show -(-2 * r) = 2 * r by ring,
        mul_comm ((1 + (k : ℝ)) ^ (-2 * r))] at h1
    calc 2 * ∑' n : ℕ, (1 + |(((n + 1 : ℕ) : ℤ) : ℝ)|) ^ (-2 * r) *
            ‖jacobiFourier1D α k ((n + 1 : ℕ) : ℤ)‖ ^ 2
        = 2 * ∑' n : ℕ, g (n + 1) := by rw [htsum_eq]
      _ ≤ 2 * ((C₁ + C₂ + C₃ + C₄) * (2 ^ (2 * r) * (1 + (k : ℝ)) ^ (-2 * r))) := by
          gcongr; exact htsum_bd.trans (by gcongr)
      _ ≤ max C₀ C_pos * (1 + (k : ℝ)) ^ (-2 * r) := by
          rw [show 2 * ((C₁ + C₂ + C₃ + C₄) * (2 ^ (2 * r) * (1 + (k : ℝ)) ^ (-2 * r))) =
            C_pos * (1 + (k : ℝ)) ^ (-2 * r) by dsimp [C_pos]; ring]
          exact mul_le_mul_of_nonneg_right (le_max_right C₀ C_pos) (by positivity)

end

end Papers.arxiv_2208_02891
