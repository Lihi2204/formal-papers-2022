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

public import Papers.arxiv_2208_02891.BesselSobolev1D
public import Papers.arxiv_2208_02891.Defs
public import Papers.arxiv_2208_02891.WeightedSobolev

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.PSeries

/-!
# Jacobi–Sobolev Coefficient Decay and Multivariate Factorization (`arXiv:2208.02891`)

This module formalizes the multivariate Fourier–Jacobi factorization and Jacobi–Sobolev decay
bounds for periodic ANOVA terms (Lemma 5) of `arXiv:2208.02891` under
standard Lean axioms, building on the 1D Bessel–Sobolev inequality in `BesselSobolev1D`:

1. Multivariate Fourier–Jacobi factorization `jacobiCoeff_eq_tsum_prod_jacobiFourier1D`, ANOVA
   support orthogonality `jacobiCoeff_torusAnovaTermFun_eq_zero_of_not_subset` and
   `jacobiCoeff_torusAnovaTruncFun_eq_zero`.
2. Product-Sobolev decay bound `norm_jacobiCoeff_le_prod_rpow`, the `ℓ^∞` multi-index norm
   `kInfNorm`, the repaired exponential-vs-polynomial threshold lemma
   `rpow_mul_rpow_le_rpow_of_div_log_ge`, and Lemma 5 (`norm_jacobiCoeff_torusAnovaTermFun_le`).

## Main declarations

* `Papers.arxiv_2208_02891.summable_norm_torusFourierCoeff_of_memWeightedSobolev_gt_half`,
  `jacobiCoeff_eq_tsum_prod_jacobiFourier1D`,
  `jacobiCoeff_torusAnovaTermFun_eq_zero_of_not_subset`, `jacobiCoeff_torusAnovaTruncFun_eq_zero`,
  `norm_jacobiCoeff_le_prod_rpow`, `kInfNorm`, `rpow_mul_rpow_le_rpow_of_div_log_ge`,
  `norm_jacobiCoeff_torusAnovaTermFun_le`: multivariate factorization and Lemma 5.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 1075–1286):
  `\label{lm:boundC}`.
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators Nat Real
open MeasureTheory Polynomial

noncomputable section

/-! ### 1. Multivariate Factorization, Orthogonality, and Decay (Lemma 5) -/

section MultivariateDecay

private lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha2 : Summable (fun i ↦ a i ^ 2)) (hb2 : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ a i * b i) ∧
      ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hsum : Summable (fun i ↦ a i * b i) :=
    ((ha2.add hb2).div_const 2).of_nonneg_of_le (fun i ↦ mul_nonneg (ha_nn i) (hb_nn i))
      fun i ↦ by nlinarith [sq_nonneg (a i - b i)]
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun s ↦ ?_⟩
  have hmul : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans (mul_le_mul
      (ha2.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (hb2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hnn : 0 ≤ ∑ i ∈ s, a i * b i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (hb_nn i)
  exact ((Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hmul)).trans_eq
    (Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _)

private lemma summable_pi_prod_fin_int :
    ∀ {d : ℕ} (g : Fin d → ℤ → ℝ), (∀ j n, 0 ≤ g j n) → (∀ j, Summable (g j)) →
      Summable (fun p : Fin d → ℤ ↦ ∏ j : Fin d, g j (p j)) ∧
        ∑' p : Fin d → ℤ, ∏ j : Fin d, g j (p j) = ∏ j : Fin d, ∑' n : ℤ, g j n
  | 0, _, _, _ => ⟨Summable.of_finite, by simp⟩
  | n + 1, g, hg_nn, hg_sum => by
      obtain ⟨ih_sum, ih_eq⟩ := summable_pi_prod_fin_int (fun i : Fin n ↦ g i.succ)
        (fun i z ↦ hg_nn i.succ z) (fun i ↦ hg_sum i.succ)
      let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
      have hpair : Summable (fun q : ℤ × (Fin n → ℤ) ↦ g 0 q.1 * ∏ i : Fin n, g i.succ (q.2 i)) :=
        (hg_sum 0).mul_of_nonneg ih_sum (hg_nn 0)
          (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i.succ _)
      have hcomp : ((fun p : Fin (n + 1) → ℤ ↦ ∏ j, g j (p j)) ∘ ⇑e) =
          fun q : ℤ × (Fin n → ℤ) ↦ g 0 q.1 * ∏ i : Fin n, g i.succ (q.2 i) := by
        ext q; rw [Function.comp_apply, Fin.prod_univ_succ]; simp [e, Fin.consEquiv_apply]
      have hsum_pi : Summable (fun p : Fin (n + 1) → ℤ ↦ ∏ j, g j (p j)) := by
        rw [← e.summable_iff, hcomp]; exact hpair
      refine ⟨hsum_pi, ?_⟩
      rw [← e.tsum_eq, show (fun q ↦ ∏ j, g j (e q j)) = _ from hcomp,
        ← (hg_sum 0).tsum_mul_tsum ih_sum hpair, ih_eq, Fin.prod_univ_succ]

private lemma norm_fourier_coe (n : ℤ) (y : ℝ) : ‖fourier n (y : UnitAddCircle)‖ = 1 := by
  rw [fourier_coe_apply, show (2 * ↑Real.pi * Complex.I * ↑n * ↑y / ↑(1 : ℝ) : ℂ) =
    ((2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_fourier_mul_pTilde_jacobiMeasure {α : ℝ} (hα : -1 < α)
    (m : ℕ) (n : ℤ) :
    Integrable (fun y : ℝ ↦
      fourier n (y : UnitAddCircle) * (((pTilde α m).eval y : ℝ) : ℂ))
      (Polynomial.jacobiMeasure α α) := by
  have hbd : Integrable (fun y : ℝ ↦ |(pTilde α m).eval y|) (Polynomial.jacobiMeasure α α) :=
    Polynomial.integrable_of_continuousOn_jacobiMeasure hα hα
      (Continuous.continuousOn (by fun_prop))
  have hcont : Continuous (fun y : ℝ ↦
      fourier n (y : UnitAddCircle) * (((pTilde α m).eval y : ℝ) : ℂ)) :=
    ((fourier n).continuous.comp (by fun_prop)).mul (by fun_prop)
  refine hbd.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_fourier_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma integral_fourier_mul_pTilde_jacobiMeasure {α : ℝ} (hα : -1 < α)
    (m : ℕ) (n : ℤ) :
    ∫ y : ℝ, (fourier n (y : UnitAddCircle)) * (((pTilde α m).eval y : ℝ) : ℂ)
        ∂(Polynomial.jacobiMeasure α α) =
      jacobiFourier1D α m n := by
  let μ := Polynomial.jacobiMeasure α α
  let f₁ : ℝ → ℂ := fun y ↦ fourier n (y : UnitAddCircle) * (((pTilde α m).eval y : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun y ↦
    Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
      (((pTilde α m).eval y : ℝ) : ℂ) * (((1 - y) ^ α * (1 + y) ^ α : ℝ) : ℂ)
  have hf₁_int : Integrable f₁ μ := integrable_fourier_mul_pTilde_jacobiMeasure hα m n
  have hf₂_int : IntervalIntegrable f₂ volume (-1) 1 := by
    have hg := Polynomial.intervalIntegrable_jacobiWeight_mul hα hα
      (Continuous.continuousOn (by fun_prop : Continuous fun y : ℝ ↦ |(pTilde α m).eval y|))
    refine hg.mono_fun' (by measurability : Measurable f₂).aestronglyMeasurable ?_
    dsimp only [Filter.EventuallyLE]
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    have hexp_norm : ‖Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (y : ℂ))‖ =
        1 := by
      rw [show Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (y : ℂ) =
          ((2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hw_nn : 0 ≤ (1 - y) ^ α * (1 + y) ^ α :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hy.2]) _)
        (Real.rpow_nonneg (by linarith [hy.1.le]) _)
    dsimp [f₂]; rw [norm_mul, norm_mul, hexp_norm, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw_nn, mul_comm]
  have hf_rel : ∀ y : ℝ, f₂ y = Polynomial.jacobiWeight α α y • f₁ y := fun y ↦ by
    have hfou : fourier n (y : UnitAddCircle) =
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (y : ℂ)) := by
      rw [fourier_coe_apply]; congr 1; push_cast; ring
    dsimp only [f₁, f₂]
    rw [hfou, Complex.real_smul, Polynomial.jacobiWeight_def]
    ring
  have hint_eq : (∫ y : ℝ, f₁ y ∂μ) = ∫ y in (-1 : ℝ)..1, f₂ y := by
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf₁_int,
        ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hf₂_int,
        Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
      exact intervalIntegral.integral_congr fun y _ ↦ by rw [hf_rel y, map_smul, smul_eq_mul]
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hf₁_int,
        ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hf₂_int,
        Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
      exact intervalIntegral.integral_congr fun y _ ↦ by rw [hf_rel y, map_smul, smul_eq_mul]
  rw [hint_eq, jacobiFourier1D_def, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  dsimp [f₂]; rw [wAlpha_eq_jacobiWeight hy, Polynomial.jacobiWeight_def]

end MultivariateDecay

/-- Absolute summability of torus Fourier coefficients for `g ∈ H^r(I^d)` whenever `r > 1/2`
(valid for every dimension `d : ℕ`). -/
theorem summable_norm_torusFourierCoeff_of_memWeightedSobolev_gt_half {d : ℕ} {r : ℝ}
    (hr : 1 / 2 < r) {g : UnitAddTorus (Fin d) → ℂ} (hg : MemWeightedSobolev d r g) :
    Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff g p‖) := by
  have hw_inv : Summable (fun p : Fin d → ℤ ↦ (sobolevWeight d r p)⁻¹ ^ 2) := by
    have h := summable_inv_sobolevWeight_sq (d := d) (a := 2 * r) (by linarith)
    rwa [show 2 * r / 2 = r by ring] at h
  rw [memWeightedSobolev_iff] at hg
  have hprod := (tsum_mul_le_sqrt_mul_sqrt
    (fun p ↦ inv_nonneg.mpr (sobolevWeight_pos d r p).le)
    (fun p ↦ mul_nonneg (sobolevWeight_pos d r p).le (norm_nonneg _))
    hw_inv (hg.congr fun p ↦ by ring)).1
  refine hprod.congr fun p ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ (sobolevWeight_pos d r p).ne', one_mul]

/-- Factorization of the multivariate Jacobi coefficient of a continuous function with
absolutely summable torus Fourier series into products of `jacobiFourier1D`. -/
theorem jacobiCoeff_eq_tsum_prod_jacobiFourier1D {d : ℕ} {α : ℝ} (hα : -1 < α)
    {g : UnitAddTorus (Fin d) → ℂ} (hg_cont : Continuous g)
    (hg_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff g p‖)) (k : Fin d → ℕ) :
    jacobiCoeff α (fun x ↦ g (torusEmbed d x)) k =
      ∑' p : Fin d → ℤ, torusFourierCoeff g p * ∏ j : Fin d, jacobiFourier1D α (k j) (p j) := by
  let μ := Polynomial.jacobiMeasure α α
  let _ : IsFiniteMeasure μ := Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  let fc : C(UnitAddTorus (Fin d), ℂ) := ⟨g, hg_cont⟩
  have hg_sum' : Summable (UnitAddTorus.mFourierCoeff ⇑fc) :=
    hg_sum.of_norm.congr fun p ↦ torusFourierCoeff_def g p
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun p x ↦
    torusFourierCoeff g p * UnitAddTorus.mFourier p (torusEmbed d x) *
      ((anovaProdPoly d α k x : ℝ) : ℂ)
  have hF_sum_x : ∀ x : Fin d → ℝ,
      ∑' p : Fin d → ℤ, F p x =
        g (torusEmbed d x) * ((anovaProdPoly d α k x : ℝ) : ℂ) := fun x ↦ by
    have hs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := fc) hg_sum'
      (torusEmbed d x)
    have hs' : HasSum (fun p : Fin d → ℤ ↦ torusFourierCoeff g p *
        UnitAddTorus.mFourier p (torusEmbed d x)) (g (torusEmbed d x)) :=
      hs.congr_fun fun p ↦ by rw [torusFourierCoeff_def, smul_eq_mul]; rfl
    exact (hs'.mul_right ((anovaProdPoly d α k x : ℝ) : ℂ)).tsum_eq
  have hF_fact : ∀ p : Fin d → ℤ, ∀ x : Fin d → ℝ,
      F p x = torusFourierCoeff g p * ∏ j : Fin d,
        (fourier (p j) (x j : UnitAddCircle) * (((pTilde α (k j)).eval (x j) : ℝ) : ℂ)) := by
    intro p x
    have hm : UnitAddTorus.mFourier p (torusEmbed d x) =
        ∏ j : Fin d, fourier (p j) (x j : UnitAddCircle) := by
      rw [UnitAddTorus.mFourier]
      change (∏ j : Fin d, fourier (p j) (torusEmbed d x j)) = _
      exact Finset.prod_congr rfl fun j _ ↦ by rw [torusEmbed_apply]
    have ha : ((anovaProdPoly d α k x : ℝ) : ℂ) =
        ∏ j : Fin d, (((pTilde α (k j)).eval (x j) : ℝ) : ℂ) := by
      rw [anovaProdPoly_def, Complex.ofReal_prod]
    dsimp only [F]; rw [hm, ha, mul_assoc, ← Finset.prod_mul_distrib]
  have hF_int : ∀ p : Fin d → ℤ, Integrable (F p) (prodJacobiMeasure d α) := fun p ↦ by
    rw [show F p = fun x ↦ torusFourierCoeff g p * ∏ j : Fin d,
        (fourier (p j) (x j : UnitAddCircle) * (((pTilde α (k j)).eval (x j) : ℝ) : ℂ)) from
      funext (hF_fact p), prodJacobiMeasure_def]
    exact (Integrable.fintype_prod fun j ↦
      integrable_fourier_mul_pTilde_jacobiMeasure hα (k j) (p j)).const_mul _
  have hnorm_eq : ∀ p : Fin d → ℤ,
      ∫ x : Fin d → ℝ, ‖F p x‖ ∂(prodJacobiMeasure d α) =
        ‖torusFourierCoeff g p‖ *
          ∏ j : Fin d, ∫ y : ℝ, |(pTilde α (k j)).eval y| ∂μ := fun p ↦ by
    have hfn_eq : (fun x : Fin d → ℝ ↦ ‖F p x‖) = fun x ↦
        ‖torusFourierCoeff g p‖ * ∏ j : Fin d, |(pTilde α (k j)).eval (x j)| := by
      ext x; rw [hF_fact p x, norm_mul, norm_prod]; congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_mul, norm_fourier_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hfn_eq, prodJacobiMeasure_def, integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun j y ↦ |(pTilde α (k j)).eval y|)]
  have hF_sum : Summable (fun p : Fin d → ℤ ↦
      ∫ x : Fin d → ℝ, ‖F p x‖ ∂(prodJacobiMeasure d α)) := by
    simp_rw [hnorm_eq]; exact hg_sum.mul_right _
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [jacobiCoeff_def, show (fun x ↦ g (torusEmbed d x) * ((anovaProdPoly d α k x : ℝ) : ℂ)) =
      fun x ↦ ∑' p : Fin d → ℤ, F p x from funext fun x ↦ (hF_sum_x x).symm, ← hint_tsum]
  refine tsum_congr fun p ↦ ?_
  rw [show F p = fun x ↦ torusFourierCoeff g p * ∏ j : Fin d,
      (fourier (p j) (x j : UnitAddCircle) * (((pTilde α (k j)).eval (x j) : ℝ) : ℂ)) from
    funext (hF_fact p), prodJacobiMeasure_def, integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (y : ℝ) ↦
      fourier (p j) (y : UnitAddCircle) * (((pTilde α (k j)).eval y : ℝ) : ℂ))]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ integral_fourier_mul_pTilde_jacobiMeasure hα (k j) (p j)

/-- Orthogonality of Jacobi coefficients for ANOVA terms: `C_{k, v}(f_u) = 0` whenever
`supp k ⊈ u`. -/
theorem jacobiCoeff_torusAnovaTermFun_eq_zero_of_not_subset {d : ℕ} {α : ℝ} (hα : -1 < α)
    (u : Finset (Fin d)) {f : UnitAddTorus (Fin d) → ℂ}
    (hf_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    {k : Fin d → ℕ} (hk : ¬ Function.coeffSupp k ⊆ u) :
    jacobiCoeff α (fun x ↦ torusAnovaTermFun d u f (torusEmbed d x)) k = 0 := by
  have hg_cont : Continuous (torusAnovaTermFun d u f) := continuous_torusAnovaTermFun u hf_sum
  have hg_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff (torusAnovaTermFun d u f) p‖) :=
    hf_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      rw [torusFourierCoeff_torusAnovaTermFun u hf_sum p]; split_ifs <;> simp
  rw [jacobiCoeff_eq_tsum_prod_jacobiFourier1D hα hg_cont hg_sum k]
  obtain ⟨j₀, hj₀_k, hj₀_u⟩ := Finset.not_subset.mp hk
  have hk0 : k j₀ ≠ 0 := (Function.mem_coeffSupp_iff k j₀).mp hj₀_k
  have hzero : ∀ p : Fin d → ℤ,
      torusFourierCoeff (torusAnovaTermFun d u f) p *
        ∏ j : Fin d, jacobiFourier1D α (k j) (p j) = 0 := fun p ↦ by
    rw [torusFourierCoeff_torusAnovaTermFun u hf_sum p]
    by_cases hp : Function.coeffSupp p = u
    · have hp0 : p j₀ = 0 := by
        by_contra hne; exact hj₀_u (hp ▸ (Function.mem_coeffSupp_iff p j₀).mpr hne)
      have hj0_zero : jacobiFourier1D α (k j₀) (p j₀) = 0 := by
        rw [hp0, jacobiFourier1D_zero_right hα (k j₀), ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj0_zero, mul_zero]
    · simp [hp]
  simp_rw [hzero, tsum_zero]

/-- Truncated ANOVA expansion has zero Jacobi coefficients whenever `m < |supp k|`. -/
theorem jacobiCoeff_torusAnovaTruncFun_eq_zero {d m : ℕ} {α : ℝ} (hα : -1 < α)
    {f : UnitAddTorus (Fin d) → ℂ}
    (hf_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff f p‖))
    {k : Fin d → ℕ} (hk : m < (Function.coeffSupp k).card) :
    jacobiCoeff α (fun x ↦ torusAnovaTruncFun d m f (torusEmbed d x)) k = 0 := by
  have hg_cont : Continuous (torusAnovaTruncFun d m f) := continuous_torusAnovaTruncFun hf_sum
  have hg_sum : Summable (fun p : Fin d → ℤ ↦ ‖torusFourierCoeff (torusAnovaTruncFun d m f) p‖) :=
    hf_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      rw [torusFourierCoeff_torusAnovaTruncFun hf_sum p]; split_ifs <;> simp
  rw [jacobiCoeff_eq_tsum_prod_jacobiFourier1D hα hg_cont hg_sum k]
  have hzero : ∀ p : Fin d → ℤ,
      torusFourierCoeff (torusAnovaTruncFun d m f) p *
        ∏ j : Fin d, jacobiFourier1D α (k j) (p j) = 0 := fun p ↦ by
    rw [torusFourierCoeff_torusAnovaTruncFun hf_sum p]
    by_cases hp : (Function.coeffSupp p).card ≤ m
    · have hnsub : ¬ Function.coeffSupp k ⊆ Function.coeffSupp p := fun hsub ↦ by
        have := (Finset.card_le_card hsub).trans hp; omega
      obtain ⟨j₀, hj₀_k, hj₀_p⟩ := Finset.not_subset.mp hnsub
      have hk0 : k j₀ ≠ 0 := (Function.mem_coeffSupp_iff k j₀).mp hj₀_k
      have hp0 : p j₀ = 0 := by
        by_contra hne; exact hj₀_p ((Function.mem_coeffSupp_iff p j₀).mpr hne)
      have hj0_zero : jacobiFourier1D α (k j₀) (p j₀) = 0 := by
        rw [hp0, jacobiFourier1D_zero_right hα (k j₀), ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj0_zero, mul_zero]
    · simp [hp]
  simp_rw [hzero, tsum_zero]

/-- Product-Sobolev decay estimate for multivariate Jacobi coefficients of continuous functions
in `H^r(I^d)` for `α ≥ -1/2` and `r > 1/2`. -/
theorem norm_jacobiCoeff_le_prod_rpow (d : ℕ) {α r : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (hr : 1 / 2 < r) :
    ∃ C > 0, ∀ (g : UnitAddTorus (Fin d) → ℂ), Continuous g → MemWeightedSobolev d r g →
      ∀ k : Fin d → ℕ,
        ‖jacobiCoeff α (fun x ↦ g (torusEmbed d x)) k‖ ≤
          C * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r g := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := tsum_sobolev_norm_sq_jacobiFourier1D_le hα hr
  let C : ℝ := Real.sqrt (C₁ ^ d)
  refine ⟨C, Real.sqrt_pos.mpr (pow_pos hC₁_pos d), fun g hg_cont hg_sob k ↦ ?_⟩
  have hg_sum := summable_norm_torusFourierCoeff_of_memWeightedSobolev_gt_half hr hg_sob
  rw [jacobiCoeff_eq_tsum_prod_jacobiFourier1D (by linarith) hg_cont hg_sum k]
  let a : (Fin d → ℤ) → ℝ := fun p ↦ sobolevWeight d r p * ‖torusFourierCoeff g p‖
  let b : (Fin d → ℤ) → ℝ := fun p ↦
    (sobolevWeight d r p)⁻¹ * ∏ j : Fin d, ‖jacobiFourier1D α (k j) (p j)‖
  have ha_nn : ∀ p, 0 ≤ a p := fun p ↦ mul_nonneg (sobolevWeight_pos d r p).le (norm_nonneg _)
  have hb_nn : ∀ p, 0 ≤ b p := fun p ↦
    mul_nonneg (inv_nonneg.mpr (sobolevWeight_pos d r p).le)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have ha2 : Summable (fun p ↦ a p ^ 2) :=
    ((memWeightedSobolev_iff d r g).mp hg_sob).congr fun p ↦ by dsimp [a]; ring
  let g_prod : Fin d → ℤ → ℝ := fun j l ↦
    (1 + |(l : ℝ)|) ^ (-2 * r) * ‖jacobiFourier1D α (k j) l‖ ^ 2
  have hpi := summable_pi_prod_fin_int g_prod
    (fun j l ↦ by dsimp [g_prod]; positivity)
    (fun j ↦ summable_sobolev_norm_sq_jacobiFourier1D hα hr (k j))
  have hb_sq_eq : (fun p : Fin d → ℤ ↦ b p ^ 2) = fun p ↦ ∏ j : Fin d, g_prod j (p j) := by
    ext p; dsimp [b, g_prod]
    rw [mul_pow, inv_pow, sobolevWeight_def, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hbpos : 0 < 1 + |(p j : ℝ)| := by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbpos.le, ← Real.rpow_neg hbpos.le]
    congr 2; push_cast; ring
  have hb2 : Summable (fun p ↦ b p ^ 2) := hb_sq_eq ▸ hpi.1
  have hcs := tsum_mul_le_sqrt_mul_sqrt ha_nn hb_nn ha2 hb2
  have hterm_norm : ∀ p : Fin d → ℤ,
      ‖torusFourierCoeff g p * ∏ j : Fin d, jacobiFourier1D α (k j) (p j)‖ = a p * b p := by
    intro p
    dsimp only [a, b]
    rw [norm_mul, norm_prod]
    have hw_ne := (sobolevWeight_pos d r p).ne'
    field_simp [hw_ne]
  have hsum_norm : Summable (fun p : Fin d → ℤ ↦
      ‖torusFourierCoeff g p * ∏ j : Fin d, jacobiFourier1D α (k j) (p j)‖) := by
    exact hcs.1.congr fun p ↦ (hterm_norm p).symm
  have hnorm_tsum : ‖∑' p : Fin d → ℤ,
        torusFourierCoeff g p * ∏ j : Fin d, jacobiFourier1D α (k j) (p j)‖ ≤
      ∑' p : Fin d → ℤ, a p * b p := by
    exact (norm_tsum_le_tsum_norm hsum_norm).trans_eq (tsum_congr hterm_norm)
  have ha_norm : Real.sqrt (∑' p : Fin d → ℤ, a p ^ 2) = sobolevNorm d r g := by
    rw [sobolevNorm_def, sobolevNormSq_def]; congr 1; exact tsum_congr fun p ↦ by dsimp [a]; ring
  have hb_prod_le : (∑' p : Fin d → ℤ, b p ^ 2) ≤
      C₁ ^ d * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) ^ 2 := by
    rw [hb_sq_eq, hpi.2]
    have hprod_le : (∏ j : Fin d, ∑' l : ℤ, g_prod j l) ≤
        ∏ j : Fin d, (C₁ * (1 + (k j : ℝ)) ^ (-2 * r)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ tsum_nonneg fun _ ↦ by dsimp [g_prod]; positivity)
        fun j _ ↦ hC₁ (k j)
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hb_sqrt_le : Real.sqrt (∑' p : Fin d → ℤ, b p ^ 2) ≤
      C * ∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r) := by
    calc Real.sqrt (∑' p : Fin d → ℤ, b p ^ 2)
        ≤ Real.sqrt (C₁ ^ d * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) ^ 2) :=
          Real.sqrt_le_sqrt hb_prod_le
      _ = C * ∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r) := by
          dsimp [C]
          rw [Real.sqrt_mul (pow_nonneg hC₁_pos.le d),
            Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ by positivity)]
  calc ‖∑' p : Fin d → ℤ, torusFourierCoeff g p * ∏ j : Fin d, jacobiFourier1D α (k j) (p j)‖
      ≤ ∑' p : Fin d → ℤ, a p * b p := hnorm_tsum
    _ ≤ Real.sqrt (∑' p : Fin d → ℤ, a p ^ 2) * Real.sqrt (∑' p : Fin d → ℤ, b p ^ 2) := hcs.2
    _ ≤ sobolevNorm d r g * (C * ∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) := by
        rw [ha_norm]; exact mul_le_mul_of_nonneg_left hb_sqrt_le (sobolevNorm_nonneg d r g)
    _ = C * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) * sobolevNorm d r g := by ring

/-- `ℓ^∞` norm `‖k‖_∞ = sup_j k_j` on multi-indices `k : Fin d → ℕ`. -/
def kInfNorm {d : ℕ} (k : Fin d → ℕ) : ℕ :=
  Finset.univ.sup k

/-- Unfolding equation for `kInfNorm`. -/
theorem kInfNorm_def {d : ℕ} (k : Fin d → ℕ) :
    kInfNorm k = Finset.univ.sup k := by
  unfold kInfNorm; rfl

/-- Coordinatewise bound `k j ≤ kInfNorm k`. -/
theorem apply_le_kInfNorm {d : ℕ} (k : Fin d → ℕ) (j : Fin d) :
    k j ≤ kInfNorm k := by
  rw [kInfNorm_def]; exact Finset.le_sup (Finset.mem_univ j)

/-- For `1 ≤ d`, the `ℓ^∞` norm `kInfNorm k` is attained at some coordinate `j : Fin d`. -/
theorem exists_eq_kInfNorm {d : ℕ} (hd : 1 ≤ d) (k : Fin d → ℕ) :
    ∃ j : Fin d, k j = kInfNorm k := by
  rw [kInfNorm_def]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne k
  exact ⟨j, hj.symm⟩

/-- Repaired exponential-vs-polynomial threshold inequality: if `0 < ξ < 1`, `0 ≤ b + c`,
`e ≤ x ≤ y`, and `(b + c) / (-log ξ) ≤ x / log x`, then `y ^ b * ξ ^ y ≤ y ^ (-c)`. -/
theorem rpow_mul_rpow_le_rpow_of_div_log_ge {ξ b c x y : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (_hbc : 0 ≤ b + c) (hx_exp : Real.exp 1 ≤ x) (hxy : x ≤ y)
    (hthr : (b + c) / (-Real.log ξ) ≤ x / Real.log x) :
    y ^ b * ξ ^ y ≤ y ^ (-c) := by
  let f : ℝ → ℝ := fun t ↦ t / Real.log t
  have hlog_ge : ∀ t ∈ Set.Ici (Real.exp 1), 1 ≤ Real.log t := fun t ht ↦ by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht
  have ht_pos : ∀ t ∈ Set.Ici (Real.exp 1), 0 < t := fun t ht ↦
    lt_of_lt_of_le (Real.exp_pos 1) ht
  have hcont : ContinuousOn f (Set.Ici (Real.exp 1)) :=
    continuousOn_id.div (Real.continuousOn_log.mono fun t ht ↦ (ht_pos t ht).ne')
      fun t ht ↦ (by linarith [hlog_ge t ht] : Real.log t ≠ 0)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (Real.exp 1))) := fun t ht ↦ by
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht.le
    have hlog0 : Real.log t ≠ 0 := by linarith [hlog_ge t ht.le]
    exact ((hasDerivAt_id t).div
      (Real.hasDerivAt_log ht0.ne') hlog0).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Ici (Real.exp 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht.le
    have hlog1 : 1 ≤ Real.log t := hlog_ge t ht.le
    have hd : HasDerivAt f ((1 * Real.log t - t * t⁻¹) / Real.log t ^ 2) t :=
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht0.ne') (by linarith)
    rw [hd.deriv, mul_inv_cancel₀ ht0.ne', one_mul]
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hy_mem : y ∈ Set.Ici (Real.exp 1) := hx_exp.trans hxy
  have hlog_y_pos : 0 < Real.log y := by linarith [hlog_ge y hy_mem]
  have hneg_log_pos : 0 < -Real.log ξ := by linarith [Real.log_neg hξ0 hξ1]
  have hcross : (b + c) * Real.log y ≤ y * (-Real.log ξ) :=
    (div_le_div_iff₀ hneg_log_pos hlog_y_pos).mp (hthr.trans (hmono hx_exp hy_mem hxy))
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy_mem
  have hprod_le : y ^ (b + c) * ξ ^ y ≤ 1 := by
    rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hξ0, ← Real.exp_add,
      mul_comm (Real.log y) (b + c), mul_comm (Real.log ξ) y]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hb_eq : y ^ b = y ^ (-c) * y ^ (b + c) := by rw [← Real.rpow_add hy_pos]; congr 1; ring
  calc y ^ b * ξ ^ y = y ^ (-c) * (y ^ (b + c) * ξ ^ y) := by rw [hb_eq]; ring
    _ ≤ y ^ (-c) * 1 := mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hy_pos.le _)
    _ = y ^ (-c) := mul_one _

/-- Lemma 5: for `1 ≤ d`, `α ≥ -1/2`, `s > 0`, and `k ≠ 0`, the Jacobi
expansion coefficients of the ANOVA term `torusAnovaTermFun d u f` satisfy
`‖jacobiCoeff α (fun x ↦ torusAnovaTermFun d u f (torusEmbed d x)) k‖ ≤`
`C * (kInfNorm k) ^ (-(s + d/2)) * (‖f_u‖_{L^2} + ‖f_u‖_{H^{s + d/2}})`. -/
theorem norm_jacobiCoeff_torusAnovaTermFun_le {d : ℕ} (hd : 1 ≤ d) {α s : ℝ}
    (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) :
    ∃ C > 0, ∀ (u : Finset (Fin d)) (f : UnitAddTorus (Fin d) → ℂ), Continuous f →
      MemWeightedSobolev d (s + (d : ℝ) / 2) f → ∀ k : Fin d → ℕ, k ≠ 0 →
        ‖jacobiCoeff α (fun x ↦ torusAnovaTermFun d u f (torusEmbed d x)) k‖ ≤
          C * (kInfNorm k : ℝ) ^ (-(s + (d : ℝ) / 2)) *
            (torusL2Norm d (torusAnovaTermFun d u f) +
              sobolevNorm d (s + (d : ℝ) / 2) (torusAnovaTermFun d u f)) := by
  let r : ℝ := s + (d : ℝ) / 2
  have hr : 1 / 2 < r := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [r]; linarith
  obtain ⟨C, hC_pos, hC⟩ := norm_jacobiCoeff_le_prod_rpow d hα hr
  refine ⟨C, hC_pos, fun u f _hf_cont hf_sob k hk_ne ↦ ?_⟩
  have hf_sum := summable_norm_torusFourierCoeff_of_memWeightedSobolev hd hs hf_sob
  have hmain := hC (torusAnovaTermFun d u f) (continuous_torusAnovaTermFun u hf_sum)
    (memWeightedSobolev_torusAnovaTermFun u hf_sum hf_sob) k
  obtain ⟨j₀, hj₀⟩ := exists_eq_kInfNorm hd k
  have hk_pos : 0 < kInfNorm k := by
    have hex : ∃ j : Fin d, k j ≠ 0 := by
      by_contra h; push Not at h; exact hk_ne (funext h)
    obtain ⟨j₁, hj₁⟩ := hex
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj₁) (apply_le_kInfNorm k j₁)
  have hk_rpos : (0 : ℝ) < (kInfNorm k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hprod_le : (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) ≤ (kInfNorm k : ℝ) ^ (-r) := by
    have hj0_le : (1 + (k j₀ : ℝ)) ^ (-r) ≤ (kInfNorm k : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos hk_rpos (by rw [hj₀]; linarith) (by linarith : -r ≤ 0)
    have herase : ∏ j ∈ Finset.univ.erase j₀, (1 + (k j : ℝ)) ^ (-r) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun j _ ↦
        Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [(Nat.cast_nonneg (k j) : (0 : ℝ) ≤ k j)]) (by linarith : -r ≤ 0)
    calc ∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)
        = (1 + (k j₀ : ℝ)) ^ (-r) * ∏ j ∈ Finset.univ.erase j₀, (1 + (k j : ℝ)) ^ (-r) :=
          (Finset.mul_prod_erase Finset.univ (fun j ↦ (1 + (k j : ℝ)) ^ (-r))
            (Finset.mem_univ j₀)).symm
      _ ≤ (kInfNorm k : ℝ) ^ (-r) * 1 :=
          mul_le_mul hj0_le herase (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (kInfNorm k : ℝ) ^ (-r) := mul_one _
  have hnorm_sum : sobolevNorm d r (torusAnovaTermFun d u f) ≤
      torusL2Norm d (torusAnovaTermFun d u f) + sobolevNorm d r (torusAnovaTermFun d u f) :=
    le_add_of_nonneg_left (torusL2Norm_nonneg d _)
  calc ‖jacobiCoeff α (fun x ↦ torusAnovaTermFun d u f (torusEmbed d x)) k‖
      ≤ C * (∏ j : Fin d, (1 + (k j : ℝ)) ^ (-r)) *
          sobolevNorm d r (torusAnovaTermFun d u f) := hmain
    _ ≤ C * (kInfNorm k : ℝ) ^ (-r) *
          (torusL2Norm d (torusAnovaTermFun d u f) +
            sobolevNorm d r (torusAnovaTermFun d u f)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_le hC_pos.le) hnorm_sum
          (sobolevNorm_nonneg _ _ _) (by positivity)

end

end Papers.arxiv_2208_02891
