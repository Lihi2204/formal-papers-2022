module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Mordant, "About limiting spectral
   distributions of block-rescaled empirical covariance matrices", arXiv:2201.07621,
   https://arxiv.org/abs/2201.07621. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2201_07621.FisherContour

import PaperLib.Probability.Distributions.EquilibriumArcsine
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exact Fisher Moments at `s = 1`, Central-Binomial Limit, and Shifted Arcsine Convolution

This module formalizes the exact `s = 1` finite-`t` multinomial sum for the Fisher LSD moments
`I_k(1, t)`, its `t → 1⁻` central-binomial limit, and the binomial convolution identity yielding
the shifted arcsine moments in Mordant's paper `arXiv:2201.07621v1` (*About limiting spectral
distributions of block-rescaled empirical covariance matrices*).

## Main declarations

* `fisherLSDMoment_one_eq_sum`: exact finite-`t` four-index multinomial formula for `I_k(1, t)`.
* `tendsto_fisherLSDMoment_one`: left-hand limit `I_k(1, t) → (2k).choose k / 2 ^ (2k)` as
  `t → 1⁻`.
* `sum_choose_two_mul_centralBinom`: binomial-central-binomial convolution identity yielding the
  shifted arcsine moments `(2k).choose k / 2 ^ k`.

## Source correspondence

* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), §1.3 lines 318–385.

## Source Notes

None in this module; the two finite-sample/parameter discrepancies elsewhere in the source are
recorded in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Exact `s = 1` finite-`t` closed-form multinomial formula -/

section ExactOneSum

private theorem fisherLSDMoment_one_zero {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    (fisherLSDMoment 1 t 0 : ℂ) =
      -(1 - t) / (4 * Real.pi * Complex.I * t) *
        ∮ z in C(0, 1), (1 - z) ^ 2 / (z * (z + 1 / t) * (z + t)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  set b := fisherLSDB 1 t
  let f : ℝ → ℝ := fun θ ↦ (2 + 2 * Real.cos θ) / (1 - t) ^ 2
  let f' : ℝ → ℝ := fun θ ↦ -(2 * Real.sin θ / (1 - t) ^ 2)
  let g : ℝ → ℝ := fun x ↦ (1 - t) / (2 * Real.pi * x * (1 + t * x)) * Real.sqrt ((b - x) * x)
  have hf0 : f 0 = b := by simp [f, b, fisherLSDB_def]; ring
  have hfpi : f Real.pi = 0 := by simp [f]
  have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) := by fun_prop
  have hff' : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivAt f (f' θ) θ := fun θ _ ↦ by
    have hd := (((Real.hasDerivAt_cos θ).const_mul 2).const_add 2).div_const ((1 - t) ^ 2)
    exact hd.congr_deriv (by simp [f']; ring)
  have hf'_le : ∀ θ ∈ Set.Ioo 0 Real.pi, f' θ ≤ 0 := fun θ hθ ↦ by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    dsimp only [f']; linarith [show 0 < 2 * Real.sin θ / (1 - t) ^ 2 by positivity]
  have hjac := MeasureTheory.integral_Icc_deriv_smul_of_deriv_nonpos (g := g)
    hf_cont hff' hf'_le Real.pi_pos.le
  rw [hfpi, hf0] at hjac
  have hmom : fisherLSDMoment 1 t 0 = ∫ u in Set.Icc 0 b, g u := by
    rw [fisherLSDMoment_eq_setIntegral_Ioo zero_lt_one ht₀ ht₁ 0, fisherLSDA_one_left,
      ← integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by simp [g, b]
  let Ψ : ℝ → ℝ := fun θ ↦
    (1 - t) * (1 - Real.cos θ) / (Real.pi * (1 + t ^ 2 + 2 * t * Real.cos θ))
  have hmom_Ψ : fisherLSDMoment 1 t 0 = ∫ θ in (0 : ℝ)..Real.pi, Ψ θ := by
    rw [hmom]
    have hjac' : ∫ u in Set.Icc 0 b, g u = ∫ θ in Set.Icc 0 Real.pi, -(f' θ • g (f θ)) := by
      rw [integral_neg, hjac, neg_neg]
    rw [hjac', integral_Icc_eq_integral_Ioo, intervalIntegral.integral_of_le Real.pi_pos.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    have hcos_gt : -1 < Real.cos θ := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self hθ)
        (Set.right_mem_Icc.mpr Real.pi_pos.le) hθ.2
    have h1cos : 0 < 1 + Real.cos θ := by linarith
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [hcs]
    have hrad : (b - f θ) * f θ = (2 * Real.sin θ / (1 - t) ^ 2) ^ 2 := by
      dsimp only [f, b]; rw [fisherLSDB_def, fisherLSDH_one_left]
      field_simp [h1t.ne']; rw [hsin2]; ring
    have hsqrt : Real.sqrt ((b - f θ) * f θ) = 2 * Real.sin θ / (1 - t) ^ 2 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hden_pos : 0 < 1 + t ^ 2 + 2 * t * Real.cos θ := by
      have : 0 < (1 - t) ^ 2 := sq_pos_of_pos h1t; nlinarith
    dsimp only [g, f', Ψ]; rw [smul_eq_mul, hsqrt]; dsimp only [f]
    field_simp [Real.pi_pos.ne', h1t.ne', h1cos.ne', hden_pos.ne']
    rw [hsin2]; ring
  have hΨ_cont : Continuous Ψ := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_
    have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have : 0 < (1 - t) ^ 2 := sq_pos_of_pos h1t
    exact (mul_pos Real.pi_pos (by nlinarith)).ne'
  have hΨ_symm : ∀ θ : ℝ, Ψ (2 * Real.pi - θ) = Ψ θ := fun θ ↦ by
    dsimp only [Ψ]; rw [Real.cos_two_pi_sub]
  have hfold : ∫ θ in (0 : ℝ)..Real.pi, Ψ θ = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ :=
    by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hΨ_cont.intervalIntegrable (μ := volume) 0 Real.pi)
      (hΨ_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
    have hsub := intervalIntegral.integral_comp_sub_left Ψ (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    simp_rw [hΨ_symm] at hsub
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_self] at hsub
    linarith
  rw [hmom_Ψ, hfold, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, circleIntegral,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  set z : ℂ := circleMap 0 1 θ
  have hz : z ≠ 0 := by simp [z, circleMap]
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hzt1 : z + 1 / (t : ℂ) ≠ 0 := fun heq ↦ by
    have h1 : ‖1 / (t : ℂ)‖ = ‖-z‖ := congrArg (‖·‖) (eq_neg_of_add_eq_zero_right heq)
    rw [norm_neg, hz_norm, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht₀] at h1
    linarith [(one_lt_div ht₀).mpr ht₁]
  have hzt2 : z + (t : ℂ) ≠ 0 := fun heq ↦ by
    have h1 : ‖(t : ℂ)‖ = ‖-z‖ := congrArg (‖·‖) (eq_neg_of_add_eq_zero_right heq)
    rw [norm_neg, hz_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀] at h1
    linarith
  have hcos_z : (Real.cos θ : ℂ) = (z + z⁻¹) / 2 := by
    have h2 := two_mul_cos_circleMap θ
    change 2 * (Real.cos θ : ℂ) = z + z⁻¹ at h2
    linear_combination (1 / 2 : ℂ) * h2
  have hderiv : deriv (circleMap 0 1) θ = z * Complex.I := by simp [z]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hden_eq : 1 + (t : ℂ) ^ 2 + 2 * (t : ℂ) * ((z + z⁻¹) / 2) =
      (t : ℂ) * (z + 1 / (t : ℂ)) * (z + (t : ℂ)) / z := by
    field_simp [hz, htC]; ring
  rw [hderiv]; simp only [Ψ, smul_eq_mul]; push_cast
  rw [← Complex.ofReal_cos, hcos_z, hden_eq]
  field_simp [hz, htC, hpiC, hI, hzt1, hzt2]; ring

private theorem fisherLSDMoment_one_eq_circleIntegral_all {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (k : ℕ) :
    (fisherLSDMoment 1 t k : ℂ) =
      -(1 - t) / (4 * Real.pi * Complex.I * t) *
        ∮ z in C(0, 1),
          ((1 + z) ^ (2 * k) * (1 - z) ^ 2) /
            (z * (z + 1 / t) ^ (k + 1) * (z + t) ^ (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using fisherLSDMoment_one_zero ht₀ ht₁
  · rw [fisherLSDMoment_eq_circleIntegral zero_lt_one ht₀ ht₁ hk, fisherLSDH_one_left]
    simp only [Complex.ofReal_one, one_pow, mul_one, one_mul, div_one]
    congr 1
    refine circleIntegral.integral_congr zero_le_one fun z _ ↦ ?_
    congr 1
    have h2k : 2 * k = (k - 1) + (k - 1) + 2 := by omega
    rw [h2k, pow_add, pow_add]
    ring

private def normIterDeriv (j : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j f z

private theorem normIterDeriv_mul {n : ℕ} {u v : ℂ → ℂ} {z₀ : ℂ}
    (hu : ContDiffAt ℂ n u z₀) (hv : ContDiffAt ℂ n v z₀) :
    normIterDeriv n (fun z ↦ u z * v z) z₀ =
      ∑ i ∈ Finset.range (n + 1), normIterDeriv i u z₀ * normIterDeriv (n - i) v z₀ := by
  simp only [normIterDeriv]
  rw [iteratedDeriv_fun_mul hu hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hf1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hf2 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hf3 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hf1, hf2, hf3]
  linear_combination iteratedDeriv i u z₀ * iteratedDeriv (n - i) v z₀ * hch

private theorem normIterDeriv_mul_four {k : ℕ} {f₁ f₂ f₃ f₄ : ℂ → ℂ} {z₀ : ℂ}
    (h₁ : ContDiffAt ℂ k f₁ z₀) (h₂ : ContDiffAt ℂ k f₂ z₀)
    (h₃ : ContDiffAt ℂ k f₃ z₀) (h₄ : ContDiffAt ℂ k f₄ z₀) :
    normIterDeriv k (fun z ↦ f₁ z * f₂ z * f₃ z * f₄ z) z₀ =
      ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ
          Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = k),
        normIterDeriv p.1 f₁ z₀ * normIterDeriv p.2.1 f₂ z₀ *
          normIterDeriv p.2.2.1 f₃ z₀ * normIterDeriv p.2.2.2 f₄ z₀ := by
  have hassoc : (fun z ↦ f₁ z * f₂ z * f₃ z * f₄ z) =
      fun z ↦ f₁ z * (f₂ z * (f₃ z * f₄ z)) := by ext z; ring
  rw [hassoc, normIterDeriv_mul h₁ (h₂.mul (h₃.mul h₄)), Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  have hj₁k : j₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  rw [normIterDeriv_mul (h₂.of_le (by norm_cast; omega))
    ((h₃.mul h₄).of_le (by norm_cast; omega)), Finset.mul_sum, Finset.sum_product]
  have hsub₂ : Finset.range (k - j₁ + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub₂]
  · refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj₂k : j₂ ≤ k - j₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    rw [← mul_assoc, normIterDeriv_mul (h₃.of_le (by norm_cast; omega))
      (h₄.of_le (by norm_cast; omega)), Finset.mul_sum, Finset.sum_product]
    have hsub₃ : Finset.range (k - j₁ - j₂ + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub₃]
    · refine Finset.sum_congr rfl fun j₃ hj₃ ↦ ?_
      have hj₃k : j₃ ≤ k - j₁ - j₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₃)
      have heq₄ : ∀ j₄ : ℕ, (j₁ + j₂ + j₃ + j₄ = k) ↔ j₄ = k - j₁ - j₂ - j₃ := fun _ ↦ by omega
      simp_rw [heq₄]
      rw [Finset.sum_ite_eq' (Finset.range (k + 1)) (k - j₁ - j₂ - j₃)]
      simp only [Finset.mem_range.mpr (by omega : k - j₁ - j₂ - j₃ < k + 1), ↓reduceIte]
      ring
    · intro j₃ _ hj₃n
      have : k - j₁ - j₂ < j₃ := by simp only [Finset.mem_range, not_lt] at hj₃n; omega
      exact Finset.sum_eq_zero fun j₄ _ ↦ by simp [show j₁ + j₂ + j₃ + j₄ ≠ k by omega]
  · intro j₂ _ hj₂n
    have : k - j₁ < j₂ := by simp only [Finset.mem_range, not_lt] at hj₂n; omega
    rw [Finset.sum_product]
    exact Finset.sum_eq_zero fun j₃ _ ↦ Finset.sum_eq_zero fun j₄ _ ↦ by
      simp [show j₁ + j₂ + j₃ + j₄ ≠ k by omega]

private theorem normIterDeriv_add_inv_pow (k : ℕ) (a : ℂ) :
    ∀ (j : ℕ) {z : ℂ}, z + a ≠ 0 →
      normIterDeriv j (fun w : ℂ ↦ ((w + a)⁻¹) ^ (k + 1)) z =
        (-1 : ℂ) ^ j * ((k + j).choose k : ℂ) * ((z + a)⁻¹) ^ (k + 1 + j)
  | 0, z, _ => by simp [normIterDeriv]
  | j + 1, z, hza => by
    have hU : IsOpen {w : ℂ | w + a ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_id.add continuous_const)
    have hev : iteratedDeriv j (fun w : ℂ ↦ ((w + a)⁻¹) ^ (k + 1)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ((j.factorial : ℂ) * (-1 : ℂ) ^ j * ((k + j).choose k : ℂ)) *
          ((w + a)⁻¹) ^ (k + 1 + j) := by
      filter_upwards [hU.mem_nhds hza] with w hw
      have ih := normIterDeriv_add_inv_pow k a j hw
      dsimp only [normIterDeriv] at ih
      have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      calc iteratedDeriv j (fun w : ℂ ↦ ((w + a)⁻¹) ^ (k + 1)) w
          = (j.factorial : ℂ) * ((j.factorial : ℂ)⁻¹ *
              iteratedDeriv j (fun w : ℂ ↦ ((w + a)⁻¹) ^ (k + 1)) w) := by field_simp [hf]
        _ = _ := by rw [ih]; ring
    have hd : HasDerivAt (fun w : ℂ ↦ ((w + a)⁻¹) ^ (k + 1 + j))
        (-((k + 1 + j : ℕ) : ℂ) * ((z + a)⁻¹) ^ (k + 1 + (j + 1))) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (w + a)⁻¹) (-((z + a) ^ 2)⁻¹) z :=
        (((hasDerivAt_id z).add_const a).inv hza).congr_deriv (by simp [div_eq_mul_inv])
      refine (h1.pow (k + 1 + j)).congr_deriv ?_
      have hpow : ((z + a)⁻¹) ^ (k + 1 + j - 1) * (-((z + a) ^ 2)⁻¹) =
          -((z + a)⁻¹) ^ (k + 1 + (j + 1)) := by
        rw [show k + 1 + (j + 1) = (k + 1 + j - 1) + 2 by omega, pow_add]; field_simp [hza]
      push_cast at hpow ⊢; linear_combination ((k : ℂ) + 1 + (j : ℂ)) * hpow
    have hch : ((k + j).choose k : ℂ) * ((k + 1 + j : ℕ) : ℂ) =
        ((k + (j + 1)).choose k : ℂ) * ((j + 1 : ℕ) : ℂ) := by
      have hN : (k + j).choose j * (k + j + 1) = (k + j + 1).choose (j + 1) * (j + 1) := by
        linarith [Nat.add_one_mul_choose_eq (k + j) j]
      have h1 : (k + j).choose k = (k + j).choose j := Nat.choose_symm_add
      have h2 : (k + (j + 1)).choose k = (k + j + 1).choose (j + 1) := by
        rw [Nat.choose_symm_add, ← Nat.add_assoc]
      rw [h1, h2]
      exact_mod_cast (by rw [show k + 1 + j = k + j + 1 by omega]; exact hN)
    dsimp only [normIterDeriv]
    rw [iteratedDeriv_succ, hev.deriv_eq,
      (hd.const_mul ((j.factorial : ℂ) * (-1 : ℂ) ^ j * ((k + j).choose k : ℂ))).deriv,
      Nat.factorial_succ]
    have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    push_cast; field_simp [hfj, hfj1]
    rw [pow_succ (-1 : ℂ) j]
    have hch' : ((k + j).choose k : ℂ) * ((k : ℂ) + 1 + (j : ℂ)) =
        ((k + (j + 1)).choose k : ℂ) * ((j : ℂ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hch
    linear_combination -(-1 : ℂ) ^ j * hch'

/-- **Exact `s = 1` finite-`t` closed form** (`LSD_blockCov.tex` lines 318–360, with parity-exact
sign `(-1) ^ (j₄ + j₂ + 1)`): for `0 < t < 1` and every `k : ℕ`, `I_k(1, t)` equals the explicit
four-index multinomial sum. -/
theorem fisherLSDMoment_one_eq_sum {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    fisherLSDMoment 1 t k =
      -(1 - t) / (2 * t) -
        (1 / (2 * t)) *
          ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ
              Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
                (fun p ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = k),
            (-1 : ℝ) ^ (p.2.2.2 + p.2.1 + 1) *
              ((2 * k).choose p.1 : ℝ) *
              ((2 : ℕ).choose p.2.1 : ℝ) *
              ((k + p.2.2.2).choose k : ℝ) *
              (1 - t) ^ ((k : ℤ) - p.1 - p.2.2.2) *
              (t + 1) ^ ((1 : ℤ) - p.2.1 - k - p.2.2.2) *
              t ^ (-(p.2.2.1 : ℤ) + k + p.2.2.2) := by
  apply Complex.ofReal_injective
  rw [fisherLSDMoment_one_eq_circleIntegral_all ht₀ ht₁ k]
  let R : ℝ := (1 + 1 / t) / 2
  have hR : 1 < R := by dsimp [R]; linarith [(one_lt_div ht₀).mpr ht₁]
  let a : ℂ := 1 / (t : ℂ)
  let w : ℂ := -(t : ℂ)
  let f₁ : ℂ → ℂ := fun z ↦ (1 + z) ^ (2 * k)
  let f₂ : ℂ → ℂ := fun z ↦ (z - 1) ^ 2
  let f₃ : ℂ → ℂ := fun z ↦ z⁻¹
  let f₄ : ℂ → ℂ := fun z ↦ ((z + a)⁻¹) ^ (k + 1)
  let g : ℂ → ℂ := fun z ↦ f₁ z * f₂ z * f₄ z
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by simp [w, Complex.norm_real, abs_of_pos ht₀, ht₁]
  have hw0 : w ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht₀.ne')
  have hza_ne : ∀ z ∈ Metric.ball (0 : ℂ) R, z + a ≠ 0 := fun z hz heq ↦ by
    have hzR : ‖z‖ < R := by simpa using hz
    have hnorm : ‖a‖ = ‖-z‖ := congrArg (‖·‖) (eq_neg_of_add_eq_zero_right heq)
    rw [norm_neg, show ‖a‖ = 1 / t by simp [a, Complex.norm_real, abs_of_pos ht₀]] at hnorm
    dsimp [R] at hzR; linarith [(one_lt_div ht₀).mpr ht₁]
  have hg : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    dsimp [g, f₁, f₂, f₄]
    refine (((differentiableOn_id.const_add 1).pow (2 * k)).mul
      ((differentiableOn_id.sub (differentiableOn_const 1)).pow 2)).mul ?_
    exact ((differentiableOn_id.add (differentiableOn_const a)).inv hza_ne).pow (k + 1)
  have hint_eq : (∮ z in C(0, 1),
      ((1 + z) ^ (2 * k) * (1 - z) ^ 2) /
        (z * (z + 1 / (t : ℂ)) ^ (k + 1) * (z + (t : ℂ)) ^ (k + 1))) =
      ∮ z in C(0, 1), g z / (z * (z - w) ^ (k + 1)) := by
    refine circleIntegral.integral_congr zero_le_one fun z _ ↦ ?_
    dsimp only [g, f₁, f₂, f₄, a, w]
    rw [inv_pow, ← div_eq_mul_inv, div_div]; congr 1 <;> ring
  rw [hint_eq, circleIntegral_div_mul_sub_pow hR hg hw hw0 k]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
  have hg0 : g 0 / (-w) ^ (k + 1) = 1 := by
    dsimp [g, f₁, f₂, f₄, a, w]; field_simp [htC]; ring
  have hgz_eq : (fun z ↦ g z / z) = fun z ↦ f₁ z * f₂ z * f₃ z * f₄ z := by
    ext z; dsimp [g, f₃]; ring
  have hwa : w + a ≠ 0 := hza_ne w (Metric.ball_subset_ball hR.le hw)
  have hcd₁ : ContDiffAt ℂ k f₁ w := by dsimp [f₁]; fun_prop
  have hcd₂ : ContDiffAt ℂ k f₂ w := by dsimp [f₂]; fun_prop
  have hcd₃ : ContDiffAt ℂ k f₃ w :=
    (differentiableOn_inv.contDiffOn isOpen_compl_singleton).contDiffAt
      (isOpen_compl_singleton.mem_nhds hw0)
  have hcd₄ : ContDiffAt ℂ k f₄ w := by
    have hU : IsOpen {z : ℂ | z + a ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_id.add continuous_const)
    have hd : DifferentiableOn ℂ f₄ {z : ℂ | z + a ≠ 0} :=
      ((differentiableOn_id.add (differentiableOn_const a)).inv fun _ hz ↦ hz).pow (k + 1)
    exact (hd.contDiffOn hU).contDiffAt (hU.mem_nhds hwa)
  rw [hg0, hgz_eq, one_div]
  change -(1 - (t : ℂ)) / (4 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I *
        (1 + normIterDeriv k (fun z ↦ f₁ z * f₂ z * f₃ z * f₄ z) w)) = _
  rw [normIterDeriv_mul_four hcd₁ hcd₂ hcd₃ hcd₄]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpre : -(1 - (t : ℂ)) / (4 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I *
        (1 + ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ
            Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
              (fun p ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = k),
          normIterDeriv p.1 f₁ w * normIterDeriv p.2.1 f₂ w *
            normIterDeriv p.2.2.1 f₃ w * normIterDeriv p.2.2.2 f₄ w)) =
      -(1 - (t : ℂ)) / (2 * (t : ℂ)) -
        (1 / (2 * (t : ℂ))) *
          ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ
              Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
                (fun p ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = k),
            (1 - (t : ℂ)) * (normIterDeriv p.1 f₁ w * normIterDeriv p.2.1 f₂ w *
              normIterDeriv p.2.2.1 f₃ w * normIterDeriv p.2.2.2 f₄ w) := by
    rw [← Finset.mul_sum]; field_simp [htC, hpiC, hI]; ring
  rw [hpre]; push_cast; congr 1; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = k := (Finset.mem_filter.mp hp).2
  set j₁ := p.1; set j₂ := p.2.1; set j₃ := p.2.2.1; set j₄ := p.2.2.2
  have hj₁ : normIterDeriv j₁ f₁ w = ((2 * k).choose j₁ : ℂ) * (1 - (t : ℂ)) ^ (2 * k - j₁) := by
    dsimp [normIterDeriv, f₁, w]
    have hsh := congrFun (iteratedDeriv_comp_const_add j₁ (fun z : ℂ ↦ z ^ (2 * k)) 1) (-(t : ℂ))
    rw [hsh, iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose]
    have hf : (j₁.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j₁)
    push_cast; field_simp [hf]; rw [sub_eq_add_neg]
  have hj₂ : normIterDeriv j₂ f₂ w =
      (-1 : ℂ) ^ j₂ * ((2 : ℕ).choose j₂ : ℂ) * ((t : ℂ) + 1) ^ ((2 : ℤ) - j₂) := by
    by_cases hle : j₂ ≤ 2
    · dsimp [normIterDeriv, f₂, w]
      have hsh := congrFun (iteratedDeriv_comp_sub_const j₂ (fun z : ℂ ↦ z ^ 2) 1) (-(t : ℂ))
      rw [hsh, iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose]
      rcases (by omega : j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2) with h2 | h2 | h2
      · rw [h2]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Nat.choose_zero_right,
          Nat.sub_zero, pow_zero, Nat.cast_zero, sub_zero, zpow_ofNat]
        ring
      · rw [h2]
        simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Nat.choose_one_right,
          Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
        rw [show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
        ring
      · rw [h2]
        simp only [show Nat.factorial 2 = 2 from rfl, Nat.choose_self, Nat.cast_one,
          mul_one, Nat.sub_self, pow_zero, Nat.cast_ofNat, sub_self, zpow_zero]
        have h2ne : (2 : ℂ) ≠ 0 := by norm_num
        field_simp [h2ne]
    · have hgt : 2 < j₂ := not_le.mp hle
      dsimp [normIterDeriv, f₂, w]
      have hsh := congrFun (iteratedDeriv_comp_sub_const j₂ (fun z : ℂ ↦ z ^ 2) 1) (-(t : ℂ))
      rw [hsh, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hgt,
        Nat.choose_eq_zero_of_lt hgt]; simp
  have hj₃ : normIterDeriv j₃ f₃ w = -((t : ℂ) ^ (-(j₃ : ℤ) - 1)) := by
    have h0 := normIterDeriv_add_inv_pow 0 0 j₃ (z := w) (by simp [hw0])
    simp only [zero_add, add_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
    change normIterDeriv j₃ f₃ w = (-1 : ℂ) ^ j₃ * (w⁻¹) ^ (1 + j₃) at h0
    rw [h0]
    have hinv : w⁻¹ = -((t : ℂ)⁻¹) := by rw [← neg_inv]
    have hsign : (-1 : ℂ) ^ j₃ * (-((t : ℂ)⁻¹)) ^ (1 + j₃) = -(((t : ℂ)⁻¹) ^ (1 + j₃)) := by
      rw [show (-((t : ℂ)⁻¹)) ^ (1 + j₃) = (-1 : ℂ) ^ (1 + j₃) * ((t : ℂ)⁻¹) ^ (1 + j₃) by ring,
        ← mul_assoc, ← pow_add, show j₃ + (1 + j₃) = 2 * j₃ + 1 by omega, pow_add, pow_mul,
        show (-1 : ℂ) ^ 2 = 1 by ring, one_pow, one_mul, pow_one, neg_one_mul]
    rw [hinv, hsign, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 2; omega
  have hj₄ : normIterDeriv j₄ f₄ w =
      (-1 : ℂ) ^ j₄ * ((k + j₄).choose k : ℂ) *
        (t : ℂ) ^ ((k + 1 + j₄ : ℕ) : ℤ) *
        (1 - (t : ℂ)) ^ (-((k + 1 + j₄ : ℕ) : ℤ)) *
        ((t : ℂ) + 1) ^ (-((k + 1 + j₄ : ℕ) : ℤ)) := by
    rw [normIterDeriv_add_inv_pow k a j₄ hwa]
    have h1tC : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht₁).ne'
    have ht1C : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : 0 < t + 1).ne'
    have hw_inv : (w + a)⁻¹ = (t : ℂ) * (1 - (t : ℂ))⁻¹ * ((t : ℂ) + 1)⁻¹ :=
      inv_eq_of_mul_eq_one_right (by dsimp [w, a]; field_simp [htC, h1tC, ht1C]; ring)
    rw [hw_inv, mul_pow, mul_pow, inv_pow, inv_pow, ← zpow_natCast (t : ℂ),
      ← zpow_natCast (1 - (t : ℂ)), ← zpow_natCast ((t : ℂ) + 1), ← zpow_neg, ← zpow_neg]; ring
  rw [hj₁, hj₂, hj₃, hj₄]
  have h1tC : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht₁).ne'
  have ht1C : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : 0 < t + 1).ne'
  have h1t_pow : (1 - (t : ℂ)) * (1 - (t : ℂ)) ^ (2 * k - j₁) *
      (1 - (t : ℂ)) ^ (-((k + 1 + j₄ : ℕ) : ℤ)) =
      (1 - (t : ℂ)) ^ ((k : ℤ) - j₁ - j₄) := by
    rw [← pow_succ', ← zpow_natCast, ← zpow_add₀ h1tC]; congr 1; omega
  have ht1_pow : ((t : ℂ) + 1) ^ ((2 : ℤ) - j₂) * ((t : ℂ) + 1) ^ (-((k + 1 + j₄ : ℕ) : ℤ)) =
      ((t : ℂ) + 1) ^ ((1 : ℤ) - j₂ - k - j₄) := by
    rw [← zpow_add₀ ht1C]; congr 1; omega
  have ht_pow : (t : ℂ) ^ (-(j₃ : ℤ) - 1) * (t : ℂ) ^ ((k + 1 + j₄ : ℕ) : ℤ) =
      (t : ℂ) ^ (-(j₃ : ℤ) + k + j₄) := by
    rw [← zpow_add₀ htC]; congr 1; omega
  have hsign : (-1 : ℂ) ^ j₂ * (-1 : ℂ) * (-1 : ℂ) ^ j₄ = (-1 : ℂ) ^ (j₄ + j₂ + 1) := by
    rw [pow_add, pow_add, pow_one]; ring
  calc
    (1 - (t : ℂ)) * ((((2 * k).choose j₁ : ℂ) * (1 - (t : ℂ)) ^ (2 * k - j₁)) *
        ((-1 : ℂ) ^ j₂ * ((2 : ℕ).choose j₂ : ℂ) * ((t : ℂ) + 1) ^ ((2 : ℤ) - j₂)) *
        -((t : ℂ) ^ (-(j₃ : ℤ) - 1)) *
        ((-1 : ℂ) ^ j₄ * ((k + j₄).choose k : ℂ) * (t : ℂ) ^ ((k + 1 + j₄ : ℕ) : ℤ) *
          (1 - (t : ℂ)) ^ (-((k + 1 + j₄ : ℕ) : ℤ)) *
          ((t : ℂ) + 1) ^ (-((k + 1 + j₄ : ℕ) : ℤ))))
        = ((-1 : ℂ) ^ j₂ * (-1 : ℂ) * (-1 : ℂ) ^ j₄) *
            ((2 * k).choose j₁ : ℂ) * ((2 : ℕ).choose j₂ : ℂ) * ((k + j₄).choose k : ℂ) *
            ((1 - (t : ℂ)) * (1 - (t : ℂ)) ^ (2 * k - j₁) *
              (1 - (t : ℂ)) ^ (-((k + 1 + j₄ : ℕ) : ℤ))) *
            (((t : ℂ) + 1) ^ ((2 : ℤ) - j₂) * ((t : ℂ) + 1) ^ (-((k + 1 + j₄ : ℕ) : ℤ))) *
            ((t : ℂ) ^ (-(j₃ : ℤ) - 1) * (t : ℂ) ^ ((k + 1 + j₄ : ℕ) : ℤ)) := by ring
    _ = _ := by rw [hsign, h1t_pow, ht1_pow, ht_pow]

end ExactOneSum

/-! ### Part 2: Limit as `t → 1⁻` and binomial convolution identity -/

section LimitAndBinomial

private theorem alternating_choose_sum_eq_centralBinom (k : ℕ) :
    -(1 / 2 : ℝ) * ∑ j₁ ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j₁ + 1) * ((2 * k).choose j₁ : ℝ) * ((2 * k - j₁).choose k : ℝ) *
          (2 : ℝ) ^ ((1 : ℤ) - k - (k - j₁ : ℕ)) =
      ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  have hterm : ∀ j₁ ∈ Finset.range (k + 1),
      -(1 / 2 : ℝ) * ((-1 : ℝ) ^ (k - j₁ + 1) * ((2 * k).choose j₁ : ℝ) *
          ((2 * k - j₁).choose k : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - k - (k - j₁ : ℕ))) =
        (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) *
          ((k.choose j₁ : ℝ) * (2 : ℝ) ^ j₁ * (-1 : ℝ) ^ (k - j₁)) := by
    intro j₁ hj₁
    have hj₁k : j₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have hch_nat : (2 * k).choose j₁ * (2 * k - j₁).choose k =
        (2 * k).choose k * k.choose j₁ := by
      have hmul := Nat.choose_mul (n := 2 * k) (k := k) (s := j₁) (by omega)
      have hsymm : (2 * k - j₁).choose (k - j₁) = (2 * k - j₁).choose k := by
        rw [← Nat.choose_symm (by omega : k - j₁ ≤ 2 * k - j₁),
          show 2 * k - j₁ - (k - j₁) = k by omega]
      rw [hsymm] at hmul; exact hmul.symm
    have hch : ((2 * k).choose j₁ : ℝ) * ((2 * k - j₁).choose k : ℝ) =
        ((2 * k).choose k : ℝ) * (k.choose j₁ : ℝ) := by exact_mod_cast hch_nat
    have h2pow : (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - k - (k - j₁ : ℕ)) =
        (2 : ℝ) ^ j₁ / (2 : ℝ) ^ (2 * k) := by
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ h2ne,
        div_eq_mul_inv, ← zpow_natCast (2 : ℝ) j₁, ← zpow_natCast (2 : ℝ) (2 * k),
        ← zpow_neg, ← zpow_add₀ h2ne]
      congr 1; omega
    rw [pow_succ (-1 : ℝ) (k - j₁)]
    calc -(1 / 2 : ℝ) * ((-1 : ℝ) ^ (k - j₁) * (-1 : ℝ) * ((2 * k).choose j₁ : ℝ) *
            ((2 * k - j₁).choose k : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - k - (k - j₁ : ℕ)))
        = (((2 * k).choose j₁ : ℝ) * ((2 * k - j₁).choose k : ℝ)) *
            ((1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - k - (k - j₁ : ℕ))) *
            (-1 : ℝ) ^ (k - j₁) := by ring
      _ = _ := by rw [hch, h2pow]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ j₁ ∈ Finset.range (k + 1),
      (k.choose j₁ : ℝ) * (2 : ℝ) ^ j₁ * (-1 : ℝ) ^ (k - j₁) = 1 := by
    have h := add_pow (2 : ℝ) (-1 : ℝ) k
    rw [show (2 : ℝ) + (-1 : ℝ) = 1 by norm_num, one_pow] at h
    exact (Finset.sum_congr rfl fun j₁ _ ↦ by ring).trans h.symm
  rw [hbin, mul_one]

/-- **`t → 1⁻` limit of the `s = 1` Fisher LSD moments** (`LSD_blockCov.tex` lines 366–374):
as `t → 1⁻`, `fisherLSDMoment 1 t k` converges to `(2 * k).choose k / 2 ^ (2 * k)`. -/
theorem tendsto_fisherLSDMoment_one (k : ℕ) :
    Tendsto (fun t ↦ fisherLSDMoment 1 t k) (𝓝[<] 1)
      (𝓝 (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k))) := by
  let S := (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ
    Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
      (fun p ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = k)
  let term (p : ℕ × ℕ × ℕ × ℕ) (t : ℝ) : ℝ :=
    (-1 : ℝ) ^ (p.2.2.2 + p.2.1 + 1) *
      ((2 * k).choose p.1 : ℝ) * ((2 : ℕ).choose p.2.1 : ℝ) * ((k + p.2.2.2).choose k : ℝ) *
      (1 - t) ^ (k - (p.1 + p.2.2.2)) *
      (t + 1) ^ ((1 : ℤ) - p.2.1 - k - p.2.2.2) *
      t ^ (-(p.2.2.1 : ℤ) + k + p.2.2.2)
  let rhs (t : ℝ) : ℝ := -(1 - t) / (2 * t) - (1 / (2 * t)) * ∑ p ∈ S, term p t
  have hev : (fun t ↦ fisherLSDMoment 1 t k) =ᶠ[𝓝[<] (1 : ℝ)] rhs := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [fisherLSDMoment_one_eq_sum ht.1 ht.2 k]; dsimp only [rhs, S, term]; congr 2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hsum : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = k := (Finset.mem_filter.mp hp).2
    rw [show ((k : ℤ) - p.1 - p.2.2.2) = ((k - (p.1 + p.2.2.2) : ℕ) : ℤ) by omega, zpow_natCast]
  refine Tendsto.congr' hev.symm ?_
  have hcont : ContinuousAt rhs 1 := by
    dsimp only [rhs]
    refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ ?_)
    · exact (continuousAt_const.sub continuousAt_id).neg.div
        (continuousAt_const.mul continuousAt_id) (by norm_num)
    · exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by norm_num)
    · have hterm_cont : ∀ p : ℕ × ℕ × ℕ × ℕ, ContinuousAt (term p) 1 := fun p ↦
        ((((((continuousAt_const.mul continuousAt_const).mul continuousAt_const).mul
          continuousAt_const).mul ((continuousAt_const.sub continuousAt_id).pow _)).mul
          ((continuousAt_id.add continuousAt_const).zpow₀ _ (Or.inl (by norm_num)))).mul
          (continuousAt_id.zpow₀ _ (Or.inl one_ne_zero)))
      exact tendsto_finsetSum S fun p _ ↦ hterm_cont p
  have hrhs1 : rhs 1 = ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
    dsimp only [rhs]
    rw [sub_self, neg_zero, zero_div, zero_sub, mul_one, ← neg_mul]
    have hsum_collapse : ∑ p ∈ S, term p 1 =
        ∑ j₁ ∈ Finset.range (k + 1), term (j₁, 0, 0, k - j₁) 1 := by
      let emb : ℕ → ℕ × ℕ × ℕ × ℕ := fun j₁ ↦ (j₁, 0, 0, k - j₁)
      rw [← Finset.sum_image (f := fun p ↦ term p 1) (g := emb)
        (fun a _ b _ hab ↦ congrArg Prod.fst hab)]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨j₁, hj₁, rfl⟩
        have hj₁k : j₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
        simp only [S, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      · intro p hp hnot
        have hsum : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = k := (Finset.mem_filter.mp hp).2
        have hlt : p.1 + p.2.2.2 < k := by
          by_contra hge; apply hnot
          refine Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
          rcases p with ⟨j₁, j₂, j₃, j₄⟩
          dsimp only [emb] at hsum hge ⊢; ext <;> dsimp only <;> omega
        dsimp only [term]; rw [sub_self, zero_pow (by omega)]; ring
    rw [hsum_collapse, ← alternating_choose_sum_eq_centralBinom k]; congr 1
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    have hj₁k : j₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    dsimp only [term]
    rw [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      show j₁ + (k - j₁) = k by omega, Nat.sub_self, pow_zero, mul_one,
      show k + (k - j₁) = 2 * k - j₁ by omega, show (1 : ℝ) + 1 = 2 by norm_num, one_zpow,
      mul_one, show (1 : ℤ) - (0 : ℕ) - k - (k - j₁ : ℕ) = (1 : ℤ) - k - (k - j₁ : ℕ) by omega]
  rw [← hrhs1]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Binomial-central-binomial convolution identity** (`LSD_blockCov.tex` lines 380–385):
`∑ η ≤ k / 2, k.choose (2 * η) * ((2 * η).choose η / 2 ^ (2 * η)) = (2 * k).choose k / 2 ^ k`. -/
theorem sum_choose_two_mul_centralBinom (k : ℕ) :
    ∑ η ∈ Finset.range (k / 2 + 1),
      (k.choose (2 * η) : ℝ) * (((2 * η).choose η : ℝ) / (2 : ℝ) ^ (2 * η)) =
      ((2 * k).choose k : ℝ) / (2 : ℝ) ^ k := by
  rw [← ProbabilityTheory.integral_one_add_pow_equilibriumArcsineMeasure k]
  have hexp : (fun x : ℝ ↦ (1 + x) ^ k) =
      fun x : ℝ ↦ ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * x ^ m := by
    ext x; rw [add_comm 1 x, add_pow]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun m _ ↦
    (ProbabilityTheory.integrable_pow_equilibriumArcsineMeasure m).const_mul _]
  simp_rw [integral_const_mul]
  let g : ℕ → ℝ := fun m ↦ (k.choose m : ℝ) * ∫ x, x ^ m ∂equilibriumArcsineMeasure
  change ∑ η ∈ Finset.range (k / 2 + 1), _ = ∑ m ∈ Finset.range (k + 1), g m
  have himg : ∑ η ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * η) : ℝ) * (((2 * η).choose η : ℝ) / (2 : ℝ) ^ (2 * η)) =
      ∑ m ∈ (Finset.range (k / 2 + 1)).image (2 * ·), g m := by
    rw [Finset.sum_image fun a _ b _ hab ↦ by omega]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp only [g]; rw [ProbabilityTheory.integral_pow_two_mul_equilibriumArcsineMeasure η]
  rw [himg]
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rcases Finset.mem_image.mp hm with ⟨η, hη, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hη; omega)
  · rcases m.even_or_odd' with ⟨η, rfl | rfl⟩
    · exfalso; apply hnot
      refine Finset.mem_image.mpr ⟨η, Finset.mem_range.mpr ?_, rfl⟩
      have := Finset.mem_range.mp hm; omega
    · dsimp only [g]
      rw [ProbabilityTheory.integral_pow_two_mul_add_one_equilibriumArcsineMeasure η, mul_zero]

end LimitAndBinomial

end Papers.arxiv_2201_07621
