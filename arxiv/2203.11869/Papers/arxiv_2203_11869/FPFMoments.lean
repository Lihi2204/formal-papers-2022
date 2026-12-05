/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CubicTaylor
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_11869.Defs
public import Papers.arxiv_2203_11869.FPFConjugate
public import Papers.arxiv_2203_11869.FPFTaylor

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Moments and Weight-4 Polynomial Reduction for the FPF Asymptotic Expansion

This module extracts the exact weight-`≤ 4` Taylor polynomial `fpfConjugateWeight4` of the FPF
partial conjugate and proves uniform bounds and Gaussian-averaged `O(Δt^3)` remainder estimates
for all higher-weight terms in `fpfConjugatePoly4 + fpfConjugateOdd5` (`prop:FPF`,
`main.tex` lines 585–600, `arXiv:2203.11869v2`).

## Main declarations

* `fpfConjugateWeight4`: weight-`≤ 4` asymptotic expansion of `(f^*(x, y)).toReal`.
* `gaussianReal_zero_moments`: moments up to order `6` of `gaussianReal 0 ⟨dt, hdt.le⟩`.
* `poly4_add_odd5_remainder_bounds`: pointwise growth of `fpfConjugateWeight4 - ‖x‖^2 / 2` and
  uniform `O(Δt^3)` bound on the Gaussian-averaged excess over `fpfConjugateWeight4`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Gradient Nat

namespace Papers.arxiv_2203_11869

/-! ### 1. Weight-4 FPF Conjugate Polynomial and Gaussian Moments -/

section Weight4AndMoments

/-- Weight-`≤ 4` polynomial approximation of `(realPartialFenchelConjugate (fpfPotential ϕ ψ dt)
x y).toReal`, collecting all monomials `y^a Δt^b` with `a + 2 b ≤ 4` (`prop:FPF`). -/
def fpfConjugateWeight4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 - ϕ x * y - ψ x * dt +
    (1 / 2 : ℝ) * ‖gradient ϕ x‖ ^ 2 * y ^ 2 +
    ⟪gradient ϕ x, gradient ψ x⟫ * (y * dt) +
    (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 * dt ^ 2 -
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) * y ^ 3 -
    (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
      (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) * (y ^ 2 * dt) +
    (1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 * y ^ 4 +
    (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
      (gradient ϕ x) (gradient ϕ x) (gradient ϕ x) * y ^ 4

/-- Definitional unfolding of `fpfConjugateWeight4`. -/
theorem fpfConjugateWeight4_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) :
    fpfConjugateWeight4 ϕ ψ x y dt =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 - ϕ x * y - ψ x * dt +
        (1 / 2 : ℝ) * ‖gradient ϕ x‖ ^ 2 * y ^ 2 +
        ⟪gradient ϕ x, gradient ψ x⟫ * (y * dt) +
        (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 * dt ^ 2 -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) * y ^ 3 -
        (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
          (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) * (y ^ 2 * dt) +
        (1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 * y ^ 4 +
        (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
          (gradient ϕ x) (gradient ϕ x) (gradient ϕ x) * y ^ 4 := by
  rw [fpfConjugateWeight4]

/-- Exact integrability and moments up to order `6` for `gaussianReal 0 ⟨dt, hdt.le⟩`. -/
theorem gaussianReal_zero_moments {dt : ℝ} (hdt : 0 < dt) :
    let ν := gaussianReal 0 (⟨dt, hdt.le⟩ : ℝ≥0)
    (∀ k ≤ 6, Integrable (fun w : ℝ ↦ w ^ k) ν) ∧
      (∫ _ : ℝ, (1 : ℝ) ∂ν) = 1 ∧
      (∫ w : ℝ, w ∂ν) = 0 ∧
      (∫ w : ℝ, w ^ 2 ∂ν) = dt ∧
      (∫ w : ℝ, w ^ 3 ∂ν) = 0 ∧
      (∫ w : ℝ, w ^ 4 ∂ν) = 3 * dt ^ 2 ∧
      (∫ w : ℝ, w ^ 5 ∂ν) = 0 ∧
      (∫ w : ℝ, w ^ 6 ∂ν) = 15 * dt ^ 3 := by
  let v : ℝ≥0 := ⟨dt, hdt.le⟩
  let ν := gaussianReal 0 v
  change (∀ k ≤ 6, Integrable (fun w : ℝ ↦ w ^ k) ν) ∧
    (∫ _ : ℝ, (1 : ℝ) ∂ν) = 1 ∧
    (∫ w : ℝ, w ∂ν) = 0 ∧
    (∫ w : ℝ, w ^ 2 ∂ν) = dt ∧
    (∫ w : ℝ, w ^ 3 ∂ν) = 0 ∧
    (∫ w : ℝ, w ^ 4 ∂ν) = 3 * dt ^ 2 ∧
    (∫ w : ℝ, w ^ 5 ∂ν) = 0 ∧
    (∫ w : ℝ, w ^ 6 ∂ν) = 15 * dt ^ 3
  have hint : ∀ k ≤ 6, Integrable (fun w : ℝ ↦ w ^ k) ν := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa only [pow_zero] using (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν)
    · have hmem : MemLp (id : ℝ → ℝ) k ν :=
        (memLp_id_gaussianReal' (μ := 0) (v := v) 6 ENNReal.ofNat_ne_top).mono_exponent
          (by exact_mod_cast hk)
      exact (hmem.integrable_norm_pow hk0.ne').mono'
        (hmem.aestronglyMeasurable.pow k) (Filter.Eventually.of_forall fun w ↦ by simp)
  have hm0 : (∫ _ : ℝ, (1 : ℝ) ∂ν) = 1 := by
    simp [ν]
  have hm1 : (∫ w : ℝ, w ∂ν) = 0 :=
    integral_id_gaussianReal (μ := 0) (v := v)
  have hv : (v : ℝ) = dt := rfl
  have hm2 : (∫ w : ℝ, w ^ 2 ∂ν) = dt := by
    simpa [ν, hv] using TauCeti.Probability.integral_sq_gaussianReal 0 v
  have hm3 : (∫ w : ℝ, w ^ 3 ∂ν) = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
    rw [centralMoment] at h
    simpa only [Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal, sub_zero,
      Nat.reduceMul, Nat.reduceAdd] using h
  have hm4 : (∫ w : ℝ, w ^ 4 ∂ν) = 3 * dt ^ 2 := by
    simpa [ν, hv] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  have hm5 : (∫ w : ℝ, w ^ 5 ∂ν) = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 2
    rw [centralMoment] at h
    simpa only [Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal, sub_zero,
      Nat.reduceMul, Nat.reduceAdd] using h
  have hm6 : (∫ w : ℝ, w ^ 6 ∂ν) = 15 * dt ^ 3 := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v 3
    have hf : ((2 * 3 - 1 : ℕ)‼ : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
    simpa [ν, hv, hf, mul_comm] using h
  exact ⟨hint, hm0, hm1, hm2, hm3, hm4, hm5, hm6⟩

private lemma pow_le_one_add_pow_six {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (hj : j ≤ 6) :
    u ^ j ≤ 1 + u ^ 6 := by
  rcases le_total u 1 with h1 | h1
  · exact (pow_le_one₀ hu h1).trans (le_add_of_nonneg_right (pow_nonneg hu 6))
  · exact (pow_le_pow_right₀ h1 hj).trans (le_add_of_nonneg_left zero_le_one)

private lemma abs_sum_le_of_forall {n : ℕ} (f : Fin n → ℝ) {B : ℝ}
    (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ n * B := by
  calc |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, B := Finset.sum_le_sum fun i _ ↦ hf i
    _ = n * B := by simp

private lemma abs_integral_monomial_gaussian_le {a b : ℕ} (ha : a ≤ 6) (hw : 5 ≤ a + 2 * b)
    {dt : ℝ} (hdt : 0 < dt) (hdt1 : dt ≤ 1) (hx σw : ℝ) :
    |∫ w : ℝ, (hx * dt + σw * w) ^ a * dt ^ b ∂gaussianReal 0 (⟨dt, hdt.le⟩ : ℝ≥0)| ≤
      960 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3 := by
  set v : ℝ≥0 := ⟨dt, hdt.le⟩
  set ν := gaussianReal 0 v
  obtain ⟨hint, hm0, hm1, hm2, hm3, hm4, hm5, hm6⟩ := gaussianReal_zero_moments hdt
  have hm0' : (∫ _ : ℝ, (1 : ℝ) ∂ν) = 1 := hm0
  have hm1' : (∫ w : ℝ, w ∂ν) = 0 := hm1
  have hm2' : (∫ w : ℝ, w ^ 2 ∂ν) = dt := hm2
  have hm3' : (∫ w : ℝ, w ^ 3 ∂ν) = 0 := hm3
  have hm4' : (∫ w : ℝ, w ^ 4 ∂ν) = 3 * dt ^ 2 := hm4
  have hm5' : (∫ w : ℝ, w ^ 5 ∂ν) = 0 := hm5
  have hm6' : (∫ w : ℝ, w ^ 6 ∂ν) = 15 * dt ^ 3 := hm6
  have hsum_fn : (fun w : ℝ ↦ (hx * dt + σw * w) ^ a * dt ^ b) =
      fun w : ℝ ↦ ∑ k ∈ Finset.range (a + 1),
        ((a.choose k : ℝ) * hx ^ k * σw ^ (a - k) * dt ^ (k + b)) * w ^ (a - k) := by
    ext w
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, pow_add]; ring
  rw [hsum_fn, MeasureTheory.integral_finsetSum _ fun k hk ↦
    (hint (a - k) (by have := Finset.mem_range.mp hk; omega)).const_mul _]
  simp_rw [integral_const_mul]
  have hterm : ∀ k ∈ Finset.range (a + 1),
      |((a.choose k : ℝ) * hx ^ k * σw ^ (a - k) * dt ^ (k + b)) * (∫ w : ℝ, w ^ (a - k) ∂ν)| ≤
        (a.choose k : ℝ) * (15 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3) := by
    intro k hk
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set d := a - k
    have hd6 : d ≤ 6 := by omega
    have h1 := pow_le_one_add_pow_six (abs_nonneg hx) (by omega : k ≤ 6)
    have h2 := pow_le_one_add_pow_six (abs_nonneg σw) hd6
    have heven : ∀ (m : ℕ) (c : ℝ), 0 ≤ c → c ≤ 15 → 3 ≤ k + m + b →
        (∫ w : ℝ, w ^ d ∂ν) = c * dt ^ m →
        |((a.choose k : ℝ) * hx ^ k * σw ^ d * dt ^ (k + b)) * (∫ w : ℝ, w ^ d ∂ν)| ≤
          (a.choose k : ℝ) * (15 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3) := by
      intro m c hc0 hc15 hdeg hmom
      rw [hmom]
      have hch_nn : (0 : ℝ) ≤ (a.choose k : ℝ) := Nat.cast_nonneg (a.choose k)
      simp only [abs_mul, abs_pow, abs_of_nonneg hch_nn,
        abs_of_nonneg hdt.le, abs_of_nonneg hc0]
      have hpow : dt ^ (k + b) * (c * dt ^ m) ≤ 15 * dt ^ 3 := by
        calc dt ^ (k + b) * (c * dt ^ m)
            = c * (dt ^ (k + b) * dt ^ m) := by ring
          _ = c * dt ^ (k + m + b) := by rw [← pow_add]; congr 2; omega
          _ ≤ 15 * dt ^ 3 := mul_le_mul hc15
              (pow_le_pow_of_le_one hdt.le hdt1 hdeg) (by positivity) (by norm_num)
      calc (a.choose k : ℝ) * |hx| ^ k * |σw| ^ d * dt ^ (k + b) * (c * dt ^ m)
          = (a.choose k : ℝ) * ((dt ^ (k + b) * (c * dt ^ m)) * |σw| ^ d * |hx| ^ k) := by ring
        _ ≤ (a.choose k : ℝ) * ((15 * dt ^ 3) * (1 + |σw| ^ 6) * (1 + |hx| ^ 6)) := by gcongr
        _ = (a.choose k : ℝ) * (15 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3) := by ring
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases hd_cases with hd | hd | hd | hd | hd | hd | hd
    · exact heven 0 1 zero_le_one (by norm_num) (by omega)
        (by rw [hd]; simp only [pow_zero, mul_one]; exact hm0')
    · have hz : (∫ w : ℝ, w ^ d ∂ν) = 0 := by rw [hd]; simpa only [pow_one] using hm1'
      rw [hz]; simp only [mul_zero, abs_zero]; positivity
    · exact heven 1 1 zero_le_one (by norm_num) (by omega)
        (by rw [hd]; simp only [pow_one, one_mul]; exact hm2')
    · have hz : (∫ w : ℝ, w ^ d ∂ν) = 0 := by rw [hd]; exact hm3'
      rw [hz]; simp only [mul_zero, abs_zero]; positivity
    · exact heven 2 3 (by norm_num) (by norm_num) (by omega) (by rw [hd]; exact hm4')
    · have hz : (∫ w : ℝ, w ^ d ∂ν) = 0 := by rw [hd]; exact hm5'
      rw [hz]; simp only [mul_zero, abs_zero]; positivity
    · exact heven 3 15 (by norm_num) (by norm_num) (by omega) (by rw [hd]; exact hm6')
  calc |∑ k ∈ Finset.range (a + 1),
          ((a.choose k : ℝ) * hx ^ k * σw ^ (a - k) * dt ^ (k + b)) * (∫ w : ℝ, w ^ (a - k) ∂ν)|
      ≤ ∑ k ∈ Finset.range (a + 1),
          |((a.choose k : ℝ) * hx ^ k * σw ^ (a - k) * dt ^ (k + b)) *
            (∫ w : ℝ, w ^ (a - k) ∂ν)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (a + 1),
          (a.choose k : ℝ) * (15 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3) :=
        Finset.sum_le_sum hterm
    _ = ((∑ k ∈ Finset.range (a + 1), a.choose k : ℕ) : ℝ) *
          (15 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3) := by rw [← Finset.sum_mul, Nat.cast_sum]
    _ = (2 ^ a : ℝ) * (15 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3) := by
        rw [Nat.sum_range_choose, Nat.cast_pow]; norm_num
    _ ≤ (2 ^ 6 : ℝ) * (15 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (by positivity)
    _ = 960 * (1 + |σw| ^ 6) * (1 + |hx| ^ 6) * dt ^ 3 := by ring

end Weight4AndMoments

/-! ### 2. Higher-Derivative Norm Helpers and Monomial Expansion -/

section PolynomialReduction

private lemma norm_blm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] F) (u v : E) :
    ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
  ((B u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v))

private lemma contDiff_gradient_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {η : E → ℝ} (hη : ContDiff ℝ 5 η) :
    ContDiff ℝ 4 (gradient η) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hη.fderiv_right (m := 4) (by norm_num))

private lemma norm_fderiv_grad_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {η : E → ℝ} (hη : ContDiff.IsContDiffBoundedVal 5 η) (z : E) :
    ‖fderiv ℝ η z‖ ≤ ContDiff.contDiffBoundedNorm 5 η ∧
      ‖fderiv ℝ (fderiv ℝ η) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η ∧
      (∀ a b c : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ η)) z a b c| ≤
        ContDiff.contDiffBoundedNorm 5 η * ‖a‖ * ‖b‖ * ‖c‖) ∧
      (∀ a b c d : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) z a b c d| ≤
        ContDiff.contDiffBoundedNorm 5 η * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) ∧
      ‖fderiv ℝ (gradient η) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η ∧
      ‖fderiv ℝ (fderiv ℝ (gradient η)) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η := by
  let e : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he_op : ‖e‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    rw [one_mul]; exact ((InnerProductSpace.toDual ℝ E).symm.norm_map L).le
  obtain ⟨hg1, hg2⟩ := norm_fderiv12_comp_le e he_op hη z
  exact ⟨norm_fderiv1_le hη z, norm_fderiv2_le hη z,
    norm_fderiv3_apply_le hη z, norm_fderiv4_apply_le hη z, hg1, hg2⟩

private lemma pointwiseDerivNorms_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ) (x : E) :
    let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
    |ϕ x| ≤ M ∧ |ψ x| ≤ M ∧ ‖gradient ϕ x‖ ≤ M ∧ ‖gradient ψ x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ ϕ) x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ M ∧
      ‖fderiv ℝ (gradient ϕ) x‖ ≤ M ∧ ‖fderiv ℝ (gradient ψ) x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (gradient ϕ)) x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (gradient ψ)) x‖ ≤ M ∧
      (∀ a b c : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x a b c| ≤ M * ‖a‖ * ‖b‖ * ‖c‖) ∧
      (∀ a b c : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x a b c| ≤ M * ‖a‖ * ‖b‖ * ‖c‖) ∧
      (∀ a b c d : E,
        |fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) x a b c d| ≤ M * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) ∧
      (∀ a b c d : E,
        |fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) x a b c d| ≤
          M * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) := by
  intro M
  have hϕM : ContDiff.contDiffBoundedNorm 5 ϕ ≤ M := by
    have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  have hψM : ContDiff.contDiffBoundedNorm 5 ψ ≤ M := by
    have hm := le_max_right (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  have h0ϕ : |ϕ x| ≤ M :=
    (by simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hϕ x :
      |ϕ x| ≤ ContDiff.contDiffBoundedNorm 5 ϕ).trans hϕM
  have h0ψ : |ψ x| ≤ M :=
    (by simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hψ x :
      |ψ x| ≤ ContDiff.contDiffBoundedNorm 5 ψ).trans hψM
  obtain ⟨hd1ϕ, hd2ϕ, hd3ϕ, hd4ϕ, hg1ϕ, hg2ϕ⟩ := norm_fderiv_grad_bounds hϕ x
  obtain ⟨hd1ψ, hd2ψ, hd3ψ, hd4ψ, hg1ψ, hg2ψ⟩ := norm_fderiv_grad_bounds hψ x
  refine ⟨h0ϕ, h0ψ,
    by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hd1ϕ.trans hϕM,
    by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hd1ψ.trans hψM,
    hd2ϕ.trans hϕM, hd2ψ.trans hψM, hg1ϕ.trans hϕM, hg1ψ.trans hψM,
    hg2ϕ.trans hϕM, hg2ψ.trans hψM,
    fun a b c ↦ (hd3ϕ a b c).trans (by gcongr),
    fun a b c ↦ (hd3ψ a b c).trans (by gcongr),
    fun a b c d ↦ (hd4ϕ a b c d).trans (by gcongr),
    fun a b c d ↦ (hd4ψ a b c d).trans (by gcongr)⟩

private lemma gradient_linear_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ϕ ψ : E → ℝ} (hϕ : Differentiable ℝ ϕ) (hψ : Differentiable ℝ ψ)
    (y dt : ℝ) :
    gradient (fun z ↦ y • ϕ z + dt • ψ z) = fun z ↦ y • gradient ϕ z + dt • gradient ψ z := by
  ext z
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact ((hϕ z).hasGradientAt.hasFDerivAt.const_smul y).add
    ((hψ z).hasGradientAt.hasFDerivAt.const_smul dt)

private lemma fpfPerturb_derivs_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ϕ ψ : E → ℝ} (hϕ : ContDiff ℝ 5 ϕ) (hψ : ContDiff ℝ 5 ψ) (y dt : ℝ) :
    (gradient (fpfPerturb ϕ ψ y dt) = fun z ↦ y • gradient ϕ z + dt • gradient ψ z) ∧
      (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) =
        fun z ↦ y • fderiv ℝ (fderiv ℝ ϕ) z + dt • fderiv ℝ (fderiv ℝ ψ) z) ∧
      (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) =
        fun z ↦ y • fderiv ℝ (gradient ϕ) z + dt • fderiv ℝ (gradient ψ) z) ∧
      (fderiv ℝ (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt))) = fun z ↦
        y • fderiv ℝ (fderiv ℝ (gradient ϕ)) z + dt • fderiv ℝ (fderiv ℝ (gradient ψ)) z) ∧
      (∀ z a b c : E, fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt))) z a b c =
        y * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) z a b c +
          dt * fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) z a b c) ∧
      (∀ z a b c d : E,
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)))) z a b c d =
          y * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) z a b c d +
            dt * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) z a b c d) := by
  have hd0ϕ : Differentiable ℝ ϕ := hϕ.differentiable (by norm_num)
  have hd0ψ : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hc1ϕ : ContDiff ℝ 4 (fderiv ℝ ϕ) := hϕ.fderiv_right (m := 4) (by norm_num)
  have hc1ψ : ContDiff ℝ 4 (fderiv ℝ ψ) := hψ.fderiv_right (m := 4) (by norm_num)
  have hcgϕ : ContDiff ℝ 4 (gradient ϕ) := contDiff_gradient_four hϕ
  have hcgψ : ContDiff ℝ 4 (gradient ψ) := contDiff_gradient_four hψ
  have hcg1ϕ : ContDiff ℝ 3 (fderiv ℝ (gradient ϕ)) := hcgϕ.fderiv_right (m := 3) (by norm_num)
  have hcg1ψ : ContDiff ℝ 3 (fderiv ℝ (gradient ψ)) := hcgψ.fderiv_right (m := 3) (by norm_num)
  have hη_eq : fpfPerturb ϕ ψ y dt = fun z ↦ y • ϕ z + dt • ψ z :=
    fpfPerturb_eq_smul_add_smul ϕ ψ y dt
  have hgrad : gradient (fpfPerturb ϕ ψ y dt) =
      fun z ↦ y • gradient ϕ z + dt • gradient ψ z := by
    rw [hη_eq]; exact gradient_linear_comb hd0ϕ hd0ψ y dt
  have hfd1 : fderiv ℝ (fpfPerturb ϕ ψ y dt) =
      fun z ↦ y • fderiv ℝ ϕ z + dt • fderiv ℝ ψ z := by
    rw [hη_eq]; exact fderiv_smul_add_smul_vec hd0ϕ hd0ψ y dt
  have hfd2 : fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) =
      fun z ↦ y • fderiv ℝ (fderiv ℝ ϕ) z + dt • fderiv ℝ (fderiv ℝ ψ) z := by
    rw [hfd1]; exact fderiv_smul_add_smul_vec (hc1ϕ.differentiable (by norm_num))
      (hc1ψ.differentiable (by norm_num)) y dt
  have hgd1 : fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) =
      fun z ↦ y • fderiv ℝ (gradient ϕ) z + dt • fderiv ℝ (gradient ψ) z := by
    rw [hgrad]; exact fderiv_smul_add_smul_vec (hcgϕ.differentiable (by norm_num))
      (hcgψ.differentiable (by norm_num)) y dt
  have hgd2 : fderiv ℝ (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt))) = fun z ↦
      y • fderiv ℝ (fderiv ℝ (gradient ϕ)) z + dt • fderiv ℝ (fderiv ℝ (gradient ψ)) z := by
    rw [hgd1]; exact fderiv_smul_add_smul_vec (hcg1ϕ.differentiable (by norm_num))
      (hcg1ψ.differentiable (by norm_num)) y dt
  have hfd3 : ∀ z a b c : E, fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt))) z a b c =
      y * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) z a b c +
        dt * fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) z a b c := by
    intro z a b c
    rw [hη_eq]
    exact fderiv_smul_add_smul_scalar3_apply hϕ hψ y dt z a b c
  have hfd4 : ∀ z a b c d : E,
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)))) z a b c d =
        y * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) z a b c d +
          dt * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) z a b c d := by
    intro z a b c d
    rw [hη_eq]
    exact fderiv_smul_add_smul_scalar4_apply hϕ hψ y dt z a b c d
  exact ⟨hgrad, hfd2, hgd1, hgd2, hfd3, hfd4⟩

private def monA : Fin 12 → ℕ := ![5, 3, 1, 4, 2, 0, 3, 1, 2, 0, 1, 0]

private def monB : Fin 12 → ℕ := ![0, 1, 2, 1, 2, 3, 2, 3, 3, 4, 4, 5]

private lemma monA_le_six (i : Fin 12) : monA i ≤ 6 := by
  fin_cases i <;> decide

private lemma five_le_monA_add_two_monB (i : Fin 12) : 5 ≤ monA i + 2 * monB i := by
  fin_cases i <;> decide

private lemma abs_add2 {a₁ a₂ K : ℝ} (h₁ : |a₁| ≤ K) (h₂ : |a₂| ≤ K) :
    |a₁ + a₂| ≤ 2 * K := by
  linarith [abs_add_le a₁ a₂]

private lemma abs_add3 {a₁ a₂ a₃ K : ℝ} (h₁ : |a₁| ≤ K) (h₂ : |a₂| ≤ K) (h₃ : |a₃| ≤ K) :
    |a₁ + a₂ + a₃| ≤ 3 * K := by
  linarith [abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]

private lemma abs_add4 {a₁ a₂ a₃ a₄ K : ℝ} (h₁ : |a₁| ≤ K) (h₂ : |a₂| ≤ K)
    (h₃ : |a₃| ≤ K) (h₄ : |a₄| ≤ K) :
    |a₁ + a₂ + a₃ + a₄| ≤ 4 * K := by
  linarith [abs_add_le (a₁ + a₂ + a₃) a₄, abs_add3 h₁ h₂ h₃]

private lemma abs_add5 {a₁ a₂ a₃ a₄ a₅ K : ℝ} (h₁ : |a₁| ≤ K) (h₂ : |a₂| ≤ K)
    (h₃ : |a₃| ≤ K) (h₄ : |a₄| ≤ K) (h₅ : |a₅| ≤ K) :
    |a₁ + a₂ + a₃ + a₄ + a₅| ≤ 5 * K := by
  linarith [abs_add_le (a₁ + a₂ + a₃ + a₄) a₅, abs_add4 h₁ h₂ h₃ h₄]

private lemma abs_add6 {a₁ a₂ a₃ a₄ a₅ a₆ K : ℝ} (h₁ : |a₁| ≤ K) (h₂ : |a₂| ≤ K)
    (h₃ : |a₃| ≤ K) (h₄ : |a₄| ≤ K) (h₅ : |a₅| ≤ K) (h₆ : |a₆| ≤ K) :
    |a₁ + a₂ + a₃ + a₄ + a₅ + a₆| ≤ 6 * K := by
  linarith [abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆, abs_add5 h₁ h₂ h₃ h₄ h₅]

private lemma abs_add7 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ K : ℝ} (h₁ : |a₁| ≤ K) (h₂ : |a₂| ≤ K)
    (h₃ : |a₃| ≤ K) (h₄ : |a₄| ≤ K) (h₅ : |a₅| ≤ K) (h₆ : |a₆| ≤ K) (h₇ : |a₇| ≤ K) :
    |a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇| ≤ 7 * K := by
  linarith [abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) a₇,
    abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆, abs_add5 h₁ h₂ h₃ h₄ h₅]

private lemma abs_add10 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ K : ℝ}
    (h₁ : |a₁| ≤ K) (h₂ : |a₂| ≤ K) (h₃ : |a₃| ≤ K) (h₄ : |a₄| ≤ K) (h₅ : |a₅| ≤ K)
    (h₆ : |a₆| ≤ K) (h₇ : |a₇| ≤ K) (h₈ : |a₈| ≤ K) (h₉ : |a₉| ≤ K) (h₁₀ : |a₁₀| ≤ K) :
    |a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀| ≤ 10 * K := by
  linarith [abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉) a₁₀,
    abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) a₉,
    abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) a₈, abs_add7 h₁ h₂ h₃ h₄ h₅ h₆ h₇]

private lemma h5blocks_bound {b₁ b₂ b₃ b₄ b₅ C : ℝ} (hC : 0 ≤ C)
    (hb₁ : |b₁| ≤ 30 * C) (hb₂ : |b₂| ≤ 40 * C) (hb₃ : |b₃| ≤ 50 * C)
    (hb₄ : |b₄| ≤ 70 * C) (hb₅ : |b₅| ≤ 100 * C) :
    |b₁ + b₂ - b₃ - b₄ - b₅| ≤ 300 * C := by
  have hs := abs_sub (b₁ + b₂ - b₃ - b₄) b₅
  have hs1 := abs_sub (b₁ + b₂ - b₃) b₄
  have hs2 := abs_sub (b₁ + b₂) b₃
  have hs3 := abs_add_le b₁ b₂
  linarith

private structure IsTrilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E → E → ℝ) : Prop where
  add1 : ∀ u₁ u₂ v w, T (u₁ + u₂) v w = T u₁ v w + T u₂ v w
  smul1 : ∀ (c : ℝ) u v w, T (c • u) v w = c * T u v w
  add2 : ∀ u v₁ v₂ w, T u (v₁ + v₂) w = T u v₁ w + T u v₂ w
  smul2 : ∀ u (c : ℝ) v w, T u (c • v) w = c * T u v w
  add3 : ∀ u v w₁ w₂, T u v (w₁ + w₂) = T u v w₁ + T u v w₂
  smul3 : ∀ u v (c : ℝ) w, T u v (c • w) = c * T u v w

private structure IsQuadlin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → E → E → E → ℝ) : Prop where
  add1 : ∀ a₁ a₂ b c d, Q (a₁ + a₂) b c d = Q a₁ b c d + Q a₂ b c d
  smul1 : ∀ (s : ℝ) a b c d, Q (s • a) b c d = s * Q a b c d
  add2 : ∀ a b₁ b₂ c d, Q a (b₁ + b₂) c d = Q a b₁ c d + Q a b₂ c d
  smul2 : ∀ a (s : ℝ) b c d, Q a (s • b) c d = s * Q a b c d
  add3 : ∀ a b c₁ c₂ d, Q a b (c₁ + c₂) d = Q a b c₁ d + Q a b c₂ d
  smul3 : ∀ a b (s : ℝ) c d, Q a b (s • c) d = s * Q a b c d
  add4 : ∀ a b c d₁ d₂, Q a b c (d₁ + d₂) = Q a b c d₁ + Q a b c d₂
  smul4 : ∀ a b c (s : ℝ) d, Q a b c (s • d) = s * Q a b c d

private lemma fderiv3_isTrilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z : E) :
    IsTrilin (fun u v w ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w) := by
  let M := iteratedFDeriv ℝ 3 f z
  have hval : ∀ u v w : E, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w = M ![u, v, w] := fun u v w ↦ by
    change fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w = iteratedFDeriv ℝ 3 f z ![u, v, w]
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ v w; simp_rw [hval]
    have h := M.map_update_add ![u₁, v, w] 0 u₁ u₂
    rwa [show Function.update ![u₁, v, w] 0 (u₁ + u₂) = ![u₁ + u₂, v, w] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![u₁, v, w] 0 u₁ = ![u₁, v, w] from by ext i; fin_cases i <;> rfl,
      show Function.update ![u₁, v, w] 0 u₂ = ![u₂, v, w] from by ext i; fin_cases i <;> rfl] at h
  · intro c u v w; simp_rw [hval]
    have h := M.map_update_smul ![u, v, w] 0 c u
    rw [smul_eq_mul] at h
    rwa [show Function.update ![u, v, w] 0 (c • u) = ![c • u, v, w] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![u, v, w] 0 u = ![u, v, w] from by ext i; fin_cases i <;> rfl] at h
  · intro u v₁ v₂ w; simp_rw [hval]
    have h := M.map_update_add ![u, v₁, w] 1 v₁ v₂
    rwa [show Function.update ![u, v₁, w] 1 (v₁ + v₂) = ![u, v₁ + v₂, w] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![u, v₁, w] 1 v₁ = ![u, v₁, w] from by ext i; fin_cases i <;> rfl,
      show Function.update ![u, v₁, w] 1 v₂ = ![u, v₂, w] from by ext i; fin_cases i <;> rfl] at h
  · intro u c v w; simp_rw [hval]
    have h := M.map_update_smul ![u, v, w] 1 c v
    rw [smul_eq_mul] at h
    rwa [show Function.update ![u, v, w] 1 (c • v) = ![u, c • v, w] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![u, v, w] 1 v = ![u, v, w] from by ext i; fin_cases i <;> rfl] at h
  · intro u v w₁ w₂; simp_rw [hval]
    have h := M.map_update_add ![u, v, w₁] 2 w₁ w₂
    rwa [show Function.update ![u, v, w₁] 2 (w₁ + w₂) = ![u, v, w₁ + w₂] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![u, v, w₁] 2 w₁ = ![u, v, w₁] from by ext i; fin_cases i <;> rfl,
      show Function.update ![u, v, w₁] 2 w₂ = ![u, v, w₂] from by ext i; fin_cases i <;> rfl] at h
  · intro u v c w; simp_rw [hval]
    have h := M.map_update_smul ![u, v, w] 2 c w
    rw [smul_eq_mul] at h
    rwa [show Function.update ![u, v, w] 2 (c • w) = ![u, v, c • w] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![u, v, w] 2 w = ![u, v, w] from by ext i; fin_cases i <;> rfl] at h

private lemma fderiv4_isQuadlin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z : E) :
    IsQuadlin (fun a b c d ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c d) := by
  let M := iteratedFDeriv ℝ 4 f z
  have hval : ∀ a b c d : E,
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c d = M ![a, b, c, d] :=
    fun a b c d ↦ by
      change fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c d =
        iteratedFDeriv ℝ 4 f z ![a, b, c, d]
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
        iteratedFDeriv_two_apply]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ b c d; simp_rw [hval]
    have h := M.map_update_add ![a₁, b, c, d] 0 a₁ a₂
    rwa [show Function.update ![a₁, b, c, d] 0 (a₁ + a₂) = ![a₁ + a₂, b, c, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a₁, b, c, d] 0 a₁ = ![a₁, b, c, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a₁, b, c, d] 0 a₂ = ![a₂, b, c, d] from by
        ext i; fin_cases i <;> rfl] at h
  · intro s a b c d; simp_rw [hval]
    have h := M.map_update_smul ![a, b, c, d] 0 s a
    rw [smul_eq_mul] at h
    rwa [show Function.update ![a, b, c, d] 0 (s • a) = ![s • a, b, c, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b, c, d] 0 a = ![a, b, c, d] from by
        ext i; fin_cases i <;> rfl] at h
  · intro a b₁ b₂ c d; simp_rw [hval]
    have h := M.map_update_add ![a, b₁, c, d] 1 b₁ b₂
    rwa [show Function.update ![a, b₁, c, d] 1 (b₁ + b₂) = ![a, b₁ + b₂, c, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b₁, c, d] 1 b₁ = ![a, b₁, c, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b₁, c, d] 1 b₂ = ![a, b₂, c, d] from by
        ext i; fin_cases i <;> rfl] at h
  · intro a s b c d; simp_rw [hval]
    have h := M.map_update_smul ![a, b, c, d] 1 s b
    rw [smul_eq_mul] at h
    rwa [show Function.update ![a, b, c, d] 1 (s • b) = ![a, s • b, c, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b, c, d] 1 b = ![a, b, c, d] from by
        ext i; fin_cases i <;> rfl] at h
  · intro a b c₁ c₂ d; simp_rw [hval]
    have h := M.map_update_add ![a, b, c₁, d] 2 c₁ c₂
    rwa [show Function.update ![a, b, c₁, d] 2 (c₁ + c₂) = ![a, b, c₁ + c₂, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b, c₁, d] 2 c₁ = ![a, b, c₁, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b, c₁, d] 2 c₂ = ![a, b, c₂, d] from by
        ext i; fin_cases i <;> rfl] at h
  · intro a b s c d; simp_rw [hval]
    have h := M.map_update_smul ![a, b, c, d] 2 s c
    rw [smul_eq_mul] at h
    rwa [show Function.update ![a, b, c, d] 2 (s • c) = ![a, b, s • c, d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b, c, d] 2 c = ![a, b, c, d] from by
        ext i; fin_cases i <;> rfl] at h
  · intro a b c d₁ d₂; simp_rw [hval]
    have h := M.map_update_add ![a, b, c, d₁] 3 d₁ d₂
    rwa [show Function.update ![a, b, c, d₁] 3 (d₁ + d₂) = ![a, b, c, d₁ + d₂] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b, c, d₁] 3 d₁ = ![a, b, c, d₁] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b, c, d₁] 3 d₂ = ![a, b, c, d₂] from by
        ext i; fin_cases i <;> rfl] at h
  · intro a b c s d; simp_rw [hval]
    have h := M.map_update_smul ![a, b, c, d] 3 s d
    rw [smul_eq_mul] at h
    rwa [show Function.update ![a, b, c, d] 3 (s • d) = ![a, b, c, s • d] from by
        ext i; fin_cases i <;> rfl,
      show Function.update ![a, b, c, d] 3 d = ![a, b, c, d] from by
        ext i; fin_cases i <;> rfl] at h

private lemma trilin_expand_22 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E → E → ℝ} (hT : IsTrilin T) (y dt : ℝ) (a b v : E) :
    T (y • a + dt • b) (y • a + dt • b) v =
      y ^ 2 * T a a v + (y * dt) * (T a b v + T b a v) + dt ^ 2 * T b b v := by
  rw [hT.add1, hT.smul1, hT.smul1, hT.add2, hT.add2, hT.smul2, hT.smul2, hT.smul2, hT.smul2]
  ring

private lemma quadlin_expand_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → E → E → E → ℝ} (hQ : IsQuadlin Q) (y dt : ℝ) (a b : E) :
    Q (y • a + dt • b) (y • a + dt • b) (y • a + dt • b) (y • a + dt • b) =
      y ^ 4 * Q a a a a +
        y ^ 3 * dt * (Q a a a b + Q a a b a + Q a b a a + Q b a a a) +
        y ^ 2 * dt ^ 2 * (Q a a b b + Q a b a b + Q a b b a +
          Q b a a b + Q b a b a + Q b b a a) +
        y * dt ^ 3 * (Q a b b b + Q b a b b + Q b b a b + Q b b b a) +
        dt ^ 4 * Q b b b b := by
  simp_rw [hQ.add1, hQ.smul1, hQ.add2, hQ.smul2, hQ.add3, hQ.smul3, hQ.add4, hQ.smul4]
  ring

private def fpfOdd5Coeffs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gϕ gψ : E) (B₂ϕ B₂ψ : E →L[ℝ] E →L[ℝ] ℝ) (H₁ϕ H₁ψ : E →L[ℝ] E)
    (H₂ϕ H₂ψ : E →L[ℝ] E →L[ℝ] E) (B₃ϕ B₃ψ : E → E → E → ℝ)
    (B₄ϕ B₄ψ : E → E → E → E → ℝ) : Fin 12 → ℝ :=
  let u₂ := H₁ϕ gϕ
  let u₁ := H₁ϕ gψ + H₁ψ gϕ
  let u₀ := H₁ψ gψ
  let w₃ := -H₁ϕ u₂ - (1 / 2 : ℝ) • H₂ϕ gϕ gϕ
  let w₂ := -(H₁ϕ u₁ + H₁ψ u₂) - (1 / 2 : ℝ) • (H₂ϕ gϕ gψ + H₂ϕ gψ gϕ + H₂ψ gϕ gϕ)
  let w₁ := -(H₁ϕ u₀ + H₁ψ u₁) - (1 / 2 : ℝ) • (H₂ϕ gψ gψ + H₂ψ gϕ gψ + H₂ψ gψ gϕ)
  let w₀ := -H₁ψ u₀ - (1 / 2 : ℝ) • H₂ψ gψ gψ
  let c50 : ℝ := -⟪u₂, w₃⟫ + B₂ϕ gϕ w₃ - (1 / 2 : ℝ) * B₂ϕ u₂ u₂ -
    (1 / 2 : ℝ) * B₃ϕ gϕ gϕ u₂ - (1 / 24 : ℝ) * B₄ϕ gϕ gϕ gϕ gϕ
  let c31 : ℝ := ⟪u₂, u₁⟫ +
    (1 / 6 : ℝ) * (B₃ϕ gϕ gϕ gψ + B₃ϕ gϕ gψ gϕ + B₃ϕ gψ gϕ gϕ + B₃ψ gϕ gϕ gϕ)
  let c12 : ℝ := -(1 / 2 : ℝ) * (B₂ϕ gψ gψ + B₂ψ gϕ gψ + B₂ψ gψ gϕ)
  let c41 : ℝ := -(⟪u₂, w₂⟫ + ⟪u₁, w₃⟫) + (B₂ϕ gϕ w₂ + B₂ϕ gψ w₃ + B₂ψ gϕ w₃) -
    (1 / 2 : ℝ) * (B₂ϕ u₂ u₁ + B₂ϕ u₁ u₂ + B₂ψ u₂ u₂) -
    (1 / 2 : ℝ) * (B₃ϕ gϕ gϕ u₁ + B₃ϕ gϕ gψ u₂ + B₃ϕ gψ gϕ u₂ + B₃ψ gϕ gϕ u₂) -
    (1 / 24 : ℝ) * (B₄ϕ gϕ gϕ gϕ gψ + B₄ϕ gϕ gϕ gψ gϕ + B₄ϕ gϕ gψ gϕ gϕ +
      B₄ϕ gψ gϕ gϕ gϕ + B₄ψ gϕ gϕ gϕ gϕ)
  let c22 : ℝ := ⟪u₂, u₀⟫ + (1 / 2 : ℝ) * ‖u₁‖ ^ 2 +
    (1 / 6 : ℝ) * (B₃ϕ gϕ gψ gψ + B₃ϕ gψ gϕ gψ + B₃ϕ gψ gψ gϕ +
      B₃ψ gϕ gϕ gψ + B₃ψ gϕ gψ gϕ + B₃ψ gψ gϕ gϕ)
  let c03 : ℝ := -(1 / 2 : ℝ) * B₂ψ gψ gψ
  let c32 : ℝ := -(⟪u₂, w₁⟫ + ⟪u₁, w₂⟫ + ⟪u₀, w₃⟫) +
    (B₂ϕ gϕ w₁ + B₂ϕ gψ w₂ + B₂ψ gϕ w₂ + B₂ψ gψ w₃) -
    (1 / 2 : ℝ) * (B₂ϕ u₂ u₀ + B₂ϕ u₁ u₁ + B₂ϕ u₀ u₂ + B₂ψ u₂ u₁ + B₂ψ u₁ u₂) -
    (1 / 2 : ℝ) * (B₃ϕ gϕ gϕ u₀ + B₃ϕ gϕ gψ u₁ + B₃ϕ gψ gϕ u₁ + B₃ϕ gψ gψ u₂ +
      B₃ψ gϕ gϕ u₁ + B₃ψ gϕ gψ u₂ + B₃ψ gψ gϕ u₂) -
    (1 / 24 : ℝ) * (B₄ϕ gϕ gϕ gψ gψ + B₄ϕ gϕ gψ gϕ gψ + B₄ϕ gϕ gψ gψ gϕ +
      B₄ϕ gψ gϕ gϕ gψ + B₄ϕ gψ gϕ gψ gϕ + B₄ϕ gψ gψ gϕ gϕ +
      B₄ψ gϕ gϕ gϕ gψ + B₄ψ gϕ gϕ gψ gϕ + B₄ψ gϕ gψ gϕ gϕ + B₄ψ gψ gϕ gϕ gϕ)
  let c13 : ℝ := ⟪u₁, u₀⟫ +
    (1 / 6 : ℝ) * (B₃ϕ gψ gψ gψ + B₃ψ gϕ gψ gψ + B₃ψ gψ gϕ gψ + B₃ψ gψ gψ gϕ)
  let c23 : ℝ := -(⟪u₂, w₀⟫ + ⟪u₁, w₁⟫ + ⟪u₀, w₂⟫) +
    (B₂ϕ gϕ w₀ + B₂ϕ gψ w₁ + B₂ψ gϕ w₁ + B₂ψ gψ w₂) -
    (1 / 2 : ℝ) * (B₂ϕ u₁ u₀ + B₂ϕ u₀ u₁ + B₂ψ u₂ u₀ + B₂ψ u₁ u₁ + B₂ψ u₀ u₂) -
    (1 / 2 : ℝ) * (B₃ϕ gϕ gψ u₀ + B₃ϕ gψ gϕ u₀ + B₃ϕ gψ gψ u₁ +
      B₃ψ gϕ gϕ u₀ + B₃ψ gϕ gψ u₁ + B₃ψ gψ gϕ u₁ + B₃ψ gψ gψ u₂) -
    (1 / 24 : ℝ) * (B₄ϕ gϕ gψ gψ gψ + B₄ϕ gψ gϕ gψ gψ + B₄ϕ gψ gψ gϕ gψ + B₄ϕ gψ gψ gψ gϕ +
      B₄ψ gϕ gϕ gψ gψ + B₄ψ gϕ gψ gϕ gψ + B₄ψ gϕ gψ gψ gϕ +
      B₄ψ gψ gϕ gϕ gψ + B₄ψ gψ gϕ gψ gϕ + B₄ψ gψ gψ gϕ gϕ)
  let c04 : ℝ := (1 / 2 : ℝ) * ‖u₀‖ ^ 2 + (1 / 6 : ℝ) * B₃ψ gψ gψ gψ
  let c14 : ℝ := -(⟪u₁, w₀⟫ + ⟪u₀, w₁⟫) + (B₂ϕ gψ w₀ + B₂ψ gϕ w₀ + B₂ψ gψ w₁) -
    (1 / 2 : ℝ) * (B₂ϕ u₀ u₀ + B₂ψ u₁ u₀ + B₂ψ u₀ u₁) -
    (1 / 2 : ℝ) * (B₃ϕ gψ gψ u₀ + B₃ψ gϕ gψ u₀ + B₃ψ gψ gϕ u₀ + B₃ψ gψ gψ u₁) -
    (1 / 24 : ℝ) * (B₄ϕ gψ gψ gψ gψ + B₄ψ gϕ gψ gψ gψ + B₄ψ gψ gϕ gψ gψ +
      B₄ψ gψ gψ gϕ gψ + B₄ψ gψ gψ gψ gϕ)
  let c05 : ℝ := -⟪u₀, w₀⟫ + B₂ψ gψ w₀ - (1 / 2 : ℝ) * B₂ψ u₀ u₀ -
    (1 / 2 : ℝ) * B₃ψ gψ gψ u₀ - (1 / 24 : ℝ) * B₄ψ gψ gψ gψ gψ
  ![c50, c31, c12, c41, c22, c03, c32, c13, c23, c04, c14, c05]

private lemma forall_vecCons {n : ℕ} {α : Type*} (a : α) (v : Fin n → α) (P : α → Prop)
    (ha : P a) (hv : ∀ j : Fin n, P (v j)) : ∀ i : Fin (n + 1), P (Matrix.vecCons a v i) := by
  refine Fin.cases ?_ ?_
  · simpa using ha
  · intro j; simpa using hv j

private lemma forall_vecCons12 {α : Type*} (P : α → Prop)
    (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : α)
    (h₀ : P x₀) (h₁ : P x₁) (h₂ : P x₂) (h₃ : P x₃) (h₄ : P x₄) (h₅ : P x₅)
    (h₆ : P x₆) (h₇ : P x₇) (h₈ : P x₈) (h₉ : P x₉) (h₁₀ : P x₁₀) (h₁₁ : P x₁₁) :
    ∀ i : Fin 12, P (![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, x₁₁] i) :=
  forall_vecCons x₀ _ P h₀ (forall_vecCons x₁ _ P h₁ (forall_vecCons x₂ _ P h₂
    (forall_vecCons x₃ _ P h₃ (forall_vecCons x₄ _ P h₄ (forall_vecCons x₅ _ P h₅
    (forall_vecCons x₆ _ P h₆ (forall_vecCons x₇ _ P h₇ (forall_vecCons x₈ _ P h₈
    (forall_vecCons x₉ _ P h₉ (forall_vecCons x₁₀ _ P h₁₀
    (forall_vecCons x₁₁ _ P h₁₁ fun j ↦ Fin.elim0 j)))))))))))

private lemma fpfOdd5Coeffs_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ} (hM1 : 1 ≤ M)
    (gϕ gψ : E) (B₂ϕ B₂ψ : E →L[ℝ] E →L[ℝ] ℝ) (H₁ϕ H₁ψ : E →L[ℝ] E)
    (H₂ϕ H₂ψ : E →L[ℝ] E →L[ℝ] E) (B₃ϕ B₃ψ : E → E → E → ℝ)
    (B₄ϕ B₄ψ : E → E → E → E → ℝ)
    (hgϕ_le : ‖gϕ‖ ≤ M) (hgψ_le : ‖gψ‖ ≤ M) (hB2ϕ_le : ‖B₂ϕ‖ ≤ M) (hB2ψ_le : ‖B₂ψ‖ ≤ M)
    (hH1ϕ_le : ‖H₁ϕ‖ ≤ M) (hH1ψ_le : ‖H₁ψ‖ ≤ M) (hH2ϕ_le : ‖H₂ϕ‖ ≤ M) (hH2ψ_le : ‖H₂ψ‖ ≤ M)
    (hB3ϕ_le : ∀ a b c : E, |B₃ϕ a b c| ≤ M * ‖a‖ * ‖b‖ * ‖c‖)
    (hB3ψ_le : ∀ a b c : E, |B₃ψ a b c| ≤ M * ‖a‖ * ‖b‖ * ‖c‖)
    (hB4ϕ_le : ∀ a b c d : E, |B₄ϕ a b c d| ≤ M * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖)
    (hB4ψ_le : ∀ a b c d : E, |B₄ψ a b c d| ≤ M * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) :
    ∀ i, |fpfOdd5Coeffs gϕ gψ B₂ϕ B₂ψ H₁ϕ H₁ψ H₂ϕ H₂ψ B₃ϕ B₃ψ B₄ϕ B₄ψ i| ≤ 300 * M ^ 5 := by
  have hM0 : 0 ≤ M := by linarith
  have hpowM : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun hab ↦ pow_le_pow_right₀ hM1 hab
  have hM5nn : 0 ≤ M ^ 5 := by positivity
  have hH1g : ∀ {H : E →L[ℝ] E} {a : E}, ‖H‖ ≤ M → ‖a‖ ≤ M → ‖H a‖ ≤ M ^ 2 :=
    fun {H} {a} hH ha ↦
      (H.le_opNorm a).trans ((mul_le_mul hH ha (norm_nonneg _) hM0).trans_eq (by ring))
  set u₂ := H₁ϕ gϕ
  set u₁ := H₁ϕ gψ + H₁ψ gϕ
  set u₀ := H₁ψ gψ
  have hu₂_t : ‖u₂‖ ≤ M ^ 2 := hH1g hH1ϕ_le hgϕ_le
  have hu₀_t : ‖u₀‖ ≤ M ^ 2 := hH1g hH1ψ_le hgψ_le
  have hu₂ : ‖u₂‖ ≤ 2 * M ^ 2 := hu₂_t.trans (by nlinarith)
  have hu₁ : ‖u₁‖ ≤ 2 * M ^ 2 := by
    have h1 := hH1g hH1ϕ_le hgψ_le; have h2 := hH1g hH1ψ_le hgϕ_le
    linarith [norm_add_le (H₁ϕ gψ) (H₁ψ gϕ)]
  have hu₀ : ‖u₀‖ ≤ 2 * M ^ 2 := hu₀_t.trans (by nlinarith)
  have hH1u : ∀ {H : E →L[ℝ] E} {u : E}, ‖H‖ ≤ M → ‖u‖ ≤ 2 * M ^ 2 → ‖H u‖ ≤ 2 * M ^ 3 :=
    fun {H} {u} hH hu ↦
      (H.le_opNorm u).trans ((mul_le_mul hH hu (norm_nonneg _) hM0).trans_eq (by ring))
  have hH1u_t : ∀ {H : E →L[ℝ] E} {u : E}, ‖H‖ ≤ M → ‖u‖ ≤ M ^ 2 → ‖H u‖ ≤ M ^ 3 :=
    fun {H} {u} hH hu ↦
      (H.le_opNorm u).trans ((mul_le_mul hH hu (norm_nonneg _) hM0).trans_eq (by ring))
  have hH2gg : ∀ {H : E →L[ℝ] E →L[ℝ] E} {a b : E},
      ‖H‖ ≤ M → ‖a‖ ≤ M → ‖b‖ ≤ M → ‖H a b‖ ≤ M ^ 3 := fun {H} {a} {b} hH ha hb ↦
    (norm_blm_le H a b).trans ((mul_le_mul (mul_le_mul hH ha (norm_nonneg _) hM0) hb
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hw_single : ∀ {a b : E},
      ‖a‖ ≤ 2 * M ^ 3 → ‖b‖ ≤ M ^ 3 → ‖-a - (1 / 2 : ℝ) • b‖ ≤ 5 * M ^ 3 :=
    fun {a} {b} ha hb ↦ by
      have hs : ‖(1 / 2 : ℝ) • b‖ ≤ (1 / 2 : ℝ) * M ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; gcongr
      linarith [norm_sub_le (-a) ((1 / 2 : ℝ) • b), norm_neg a, show 0 ≤ M ^ 3 by positivity]
  have hw_pair : ∀ {a₁ a₂ b₁ b₂ b₃ : E}, ‖a₁‖ + ‖a₂‖ ≤ 3 * M ^ 3 →
      ‖b₁‖ ≤ M ^ 3 → ‖b₂‖ ≤ M ^ 3 → ‖b₃‖ ≤ M ^ 3 →
      ‖-(a₁ + a₂) - (1 / 2 : ℝ) • (b₁ + b₂ + b₃)‖ ≤ 5 * M ^ 3 := by
    intro a₁ a₂ b₁ b₂ b₃ ha12 hb₁ hb₂ hb₃
    have hnb : ‖(1 / 2 : ℝ) • (b₁ + b₂ + b₃)‖ ≤ (3 / 2 : ℝ) * M ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have htri : ‖b₁ + b₂ + b₃‖ ≤ 3 * M ^ 3 := by
        linarith [norm_add_le (b₁ + b₂) b₃, norm_add_le b₁ b₂]
      linarith [show 0 ≤ M ^ 3 by positivity]
    have hna : ‖-(a₁ + a₂)‖ ≤ 3 * M ^ 3 := by
      rw [norm_neg]; linarith [norm_add_le a₁ a₂]
    linarith [norm_sub_le (-(a₁ + a₂)) ((1 / 2 : ℝ) • (b₁ + b₂ + b₃)),
      show 0 ≤ M ^ 3 by positivity]
  set w₃ := -H₁ϕ u₂ - (1 / 2 : ℝ) • H₂ϕ gϕ gϕ
  set w₂ := -(H₁ϕ u₁ + H₁ψ u₂) - (1 / 2 : ℝ) • (H₂ϕ gϕ gψ + H₂ϕ gψ gϕ + H₂ψ gϕ gϕ)
  set w₁ := -(H₁ϕ u₀ + H₁ψ u₁) - (1 / 2 : ℝ) • (H₂ϕ gψ gψ + H₂ψ gϕ gψ + H₂ψ gψ gϕ)
  set w₀ := -H₁ψ u₀ - (1 / 2 : ℝ) • H₂ψ gψ gψ
  have hw₃ : ‖w₃‖ ≤ 5 * M ^ 3 :=
    hw_single ((hH1u hH1ϕ_le hu₂).trans (by nlinarith [show 0 ≤ M ^ 3 by positivity]))
      (hH2gg hH2ϕ_le hgϕ_le hgϕ_le)
  have hw₂ : ‖w₂‖ ≤ 5 * M ^ 3 :=
    hw_pair (add_le_add (hH1u hH1ϕ_le hu₁) (hH1u_t hH1ψ_le hu₂_t) |>.trans_eq (by ring))
      (hH2gg hH2ϕ_le hgϕ_le hgψ_le) (hH2gg hH2ϕ_le hgψ_le hgϕ_le) (hH2gg hH2ψ_le hgϕ_le hgϕ_le)
  have hw₁ : ‖w₁‖ ≤ 5 * M ^ 3 :=
    hw_pair (add_le_add (hH1u_t hH1ϕ_le hu₀_t) (hH1u hH1ψ_le hu₁) |>.trans_eq (by ring))
      (hH2gg hH2ϕ_le hgψ_le hgψ_le) (hH2gg hH2ψ_le hgϕ_le hgψ_le) (hH2gg hH2ψ_le hgψ_le hgϕ_le)
  have hw₀ : ‖w₀‖ ≤ 5 * M ^ 3 :=
    hw_single ((hH1u hH1ψ_le hu₀).trans (by nlinarith [show 0 ≤ M ^ 3 by positivity]))
      (hH2gg hH2ψ_le hgψ_le hgψ_le)
  have huw : ∀ {u w : E}, ‖u‖ ≤ 2 * M ^ 2 → ‖w‖ ≤ 5 * M ^ 3 → |⟪u, w⟫| ≤ 10 * M ^ 5 :=
    fun {u} {w} hu hw ↦ (abs_real_inner_le_norm u w).trans
      ((mul_le_mul hu hw (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have huu : ∀ {u v : E}, ‖u‖ ≤ 2 * M ^ 2 → ‖v‖ ≤ 2 * M ^ 2 → |⟪u, v⟫| ≤ 10 * M ^ 5 :=
    fun {u} {v} hu hv ↦ (abs_real_inner_le_norm u v).trans
      (((mul_le_mul hu hv (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
        ((mul_le_mul (by norm_num : (4 : ℝ) ≤ 10) (hpowM (by norm_num : 4 ≤ 5))
          (by positivity) (by norm_num))))
  have hb2_gg : ∀ {B : E →L[ℝ] E →L[ℝ] ℝ} {a b : E},
      ‖B‖ ≤ M → ‖a‖ ≤ M → ‖b‖ ≤ M → |B a b| ≤ 10 * M ^ 5 := fun {B} {a} {b} hB ha hb ↦
    (norm_blm_le B a b).trans
      (((mul_le_mul (mul_le_mul hB ha (norm_nonneg _) hM0) hb (norm_nonneg _)
        (by positivity)).trans_eq (by ring)).trans
        ((hpowM (by norm_num : 3 ≤ 5)).trans (by linarith)))
  have hb2_gw : ∀ {B : E →L[ℝ] E →L[ℝ] ℝ} {a w : E},
      ‖B‖ ≤ M → ‖a‖ ≤ M → ‖w‖ ≤ 5 * M ^ 3 → |B a w| ≤ 10 * M ^ 5 := fun {B} {a} {w} hB ha hw ↦
    (norm_blm_le B a w).trans
      (((mul_le_mul (mul_le_mul hB ha (norm_nonneg _) hM0) hw (norm_nonneg _)
        (by positivity)).trans_eq (by ring : M * M * (5 * M ^ 3) = 5 * M ^ 5)).trans
        (by linarith))
  have hb2_uu : ∀ {B : E →L[ℝ] E →L[ℝ] ℝ} {u v : E},
      ‖B‖ ≤ M → ‖u‖ ≤ 2 * M ^ 2 → ‖v‖ ≤ 2 * M ^ 2 → |B u v| ≤ 10 * M ^ 5 :=
    fun {B} {u} {v} hB hu hv ↦
      (norm_blm_le B u v).trans
        (((mul_le_mul (mul_le_mul hB hu (norm_nonneg _) hM0) hv (norm_nonneg _)
          (by positivity)).trans_eq (by ring : M * (2 * M ^ 2) * (2 * M ^ 2) = 4 * M ^ 5)).trans
          (by linarith))
  have hb3_ggg : ∀ {T : E → E → E → ℝ} {a b c : E},
      (∀ u v w, |T u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖) →
      ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M → |T a b c| ≤ 10 * M ^ 5 := fun hT ha hb hc ↦
    (hT _ _ _).trans
      (((mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hM0) hb
        (norm_nonneg _) (by positivity)) hc (norm_nonneg _) (by positivity)).trans_eq
        (by ring : M * M * M * M = M ^ 4)).trans ((hpowM (by norm_num : 4 ≤ 5)).trans
        (by linarith)))
  have hb3_ggu : ∀ {T : E → E → E → ℝ} {a b u : E},
      (∀ v w z, |T v w z| ≤ M * ‖v‖ * ‖w‖ * ‖z‖) →
      ‖a‖ ≤ M → ‖b‖ ≤ M → ‖u‖ ≤ 2 * M ^ 2 → |T a b u| ≤ 10 * M ^ 5 :=
    fun hT ha hb hu ↦ (hT _ _ _).trans
      (((mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hM0) hb
        (norm_nonneg _) (by positivity)) hu (norm_nonneg _) (by positivity)).trans_eq
        (by ring : M * M * M * (2 * M ^ 2) = 2 * M ^ 5)).trans (by linarith))
  have hb4 : ∀ {Q : E → E → E → E → ℝ} {a b c d : E},
      (∀ x y z w, |Q x y z w| ≤ M * ‖x‖ * ‖y‖ * ‖z‖ * ‖w‖) →
      ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M → ‖d‖ ≤ M → |Q a b c d| ≤ 10 * M ^ 5 :=
    fun hQ ha hb hc hd ↦ (hQ _ _ _ _).trans
      (((mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hM0) hb
        (norm_nonneg _) (by positivity)) hc (norm_nonneg _) (by positivity)) hd
        (norm_nonneg _) (by positivity)).trans_eq
        (by ring : M * M * M * M * M = M ^ 5)).trans (by linarith))
  have hsc : ∀ {c₀ x : ℝ}, |c₀| ≤ 1 → |x| ≤ 10 * M ^ 5 → |c₀ * x| ≤ 10 * M ^ 5 := by
    intro c₀ x hc₀ hx; rw [abs_mul]
    exact (mul_le_mul hc₀ hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have husq : ∀ {u : E}, ‖u‖ ≤ 2 * M ^ 2 → |(1 / 2 : ℝ) * ‖u‖ ^ 2| ≤ 10 * M ^ 5 := by
    intro u hu; rw [abs_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * (2 * M ^ 2) ^ 2 := by gcongr
      _ = 2 * M ^ 4 := by ring
      _ ≤ 10 * M ^ 5 := mul_le_mul (by norm_num) (hpowM (by norm_num)) (by positivity) (by norm_num)
  dsimp only [fpfOdd5Coeffs]
  refine forall_vecCons12 (fun r ↦ |r| ≤ 300 * M ^ 5) _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine h5blocks_bound hM5nn ?_ ?_ ?_ ?_ ?_
    · rw [abs_neg]; exact (huw hu₂ hw₃).trans (by linarith)
    · exact (hb2_gw hB2ϕ_le hgϕ_le hw₃).trans (by linarith)
    · exact (hsc (by norm_num) (hb2_uu hB2ϕ_le hu₂ hu₂)).trans (by linarith)
    · exact (hsc (by norm_num) (hb3_ggu hB3ϕ_le hgϕ_le hgϕ_le hu₂)).trans (by linarith)
    · exact (hsc (by norm_num) (hb4 hB4ϕ_le hgϕ_le hgϕ_le hgϕ_le hgϕ_le)).trans (by linarith)
  · have hb := abs_add4 (hb3_ggg hB3ϕ_le hgϕ_le hgϕ_le hgψ_le)
      (hb3_ggg hB3ϕ_le hgϕ_le hgψ_le hgϕ_le) (hb3_ggg hB3ϕ_le hgψ_le hgϕ_le hgϕ_le)
      (hb3_ggg hB3ψ_le hgϕ_le hgϕ_le hgϕ_le)
    have h1 := huu hu₂ hu₁
    have h2 : |(1 / 6 : ℝ) * (B₃ϕ gϕ gϕ gψ + B₃ϕ gϕ gψ gϕ + B₃ϕ gψ gϕ gϕ + B₃ψ gϕ gϕ gϕ)| ≤
        40 * M ^ 5 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
    exact (abs_add_le _ _).trans (by linarith)
  · have hb := abs_add3 (hb2_gg hB2ϕ_le hgψ_le hgψ_le) (hb2_gg hB2ψ_le hgϕ_le hgψ_le)
      (hb2_gg hB2ψ_le hgψ_le hgϕ_le)
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith
  · refine h5blocks_bound hM5nn ?_ ?_ ?_ ?_ ?_
    · rw [abs_neg]; exact (abs_add2 (huw hu₂ hw₂) (huw hu₁ hw₃)).trans (by linarith)
    · exact (abs_add3 (hb2_gw hB2ϕ_le hgϕ_le hw₂) (hb2_gw hB2ϕ_le hgψ_le hw₃)
        (hb2_gw hB2ψ_le hgϕ_le hw₃)).trans (by linarith)
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add3 (hb2_uu hB2ϕ_le hu₂ hu₁) (hb2_uu hB2ϕ_le hu₁ hu₂)
        (hb2_uu hB2ψ_le hu₂ hu₂)
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add4 (hb3_ggu hB3ϕ_le hgϕ_le hgϕ_le hu₁) (hb3_ggu hB3ϕ_le hgϕ_le hgψ_le hu₂)
        (hb3_ggu hB3ϕ_le hgψ_le hgϕ_le hu₂) (hb3_ggu hB3ψ_le hgϕ_le hgϕ_le hu₂)
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add5 (hb4 hB4ϕ_le hgϕ_le hgϕ_le hgϕ_le hgψ_le)
        (hb4 hB4ϕ_le hgϕ_le hgϕ_le hgψ_le hgϕ_le) (hb4 hB4ϕ_le hgϕ_le hgψ_le hgϕ_le hgϕ_le)
        (hb4 hB4ϕ_le hgψ_le hgϕ_le hgϕ_le hgϕ_le) (hb4 hB4ψ_le hgϕ_le hgϕ_le hgϕ_le hgϕ_le)
      linarith
  · have ha := abs_add2 (huu hu₂ hu₀) (husq hu₁)
    have ht := abs_add6 (hb3_ggg hB3ϕ_le hgϕ_le hgψ_le hgψ_le)
      (hb3_ggg hB3ϕ_le hgψ_le hgϕ_le hgψ_le) (hb3_ggg hB3ϕ_le hgψ_le hgψ_le hgϕ_le)
      (hb3_ggg hB3ψ_le hgϕ_le hgϕ_le hgψ_le) (hb3_ggg hB3ψ_le hgϕ_le hgψ_le hgϕ_le)
      (hb3_ggg hB3ψ_le hgψ_le hgϕ_le hgϕ_le)
    have hb : |(1 / 6 : ℝ) * (B₃ϕ gϕ gψ gψ + B₃ϕ gψ gϕ gψ + B₃ϕ gψ gψ gϕ +
        B₃ψ gϕ gϕ gψ + B₃ψ gϕ gψ gϕ + B₃ψ gψ gϕ gϕ)| ≤ 60 * M ^ 5 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
    exact (abs_add_le _ _).trans (by linarith)
  · have h1 := hsc (c₀ := -(1 / 2 : ℝ)) (by norm_num) (hb2_gg hB2ψ_le hgψ_le hgψ_le)
    linarith
  · refine h5blocks_bound hM5nn ?_ ?_ ?_ ?_ ?_
    · rw [abs_neg]; exact (abs_add3 (huw hu₂ hw₁) (huw hu₁ hw₂) (huw hu₀ hw₃)).trans (by linarith)
    · exact (abs_add4 (hb2_gw hB2ϕ_le hgϕ_le hw₁) (hb2_gw hB2ϕ_le hgψ_le hw₂)
        (hb2_gw hB2ψ_le hgϕ_le hw₂) (hb2_gw hB2ψ_le hgψ_le hw₃)).trans (by linarith)
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add5 (hb2_uu hB2ϕ_le hu₂ hu₀) (hb2_uu hB2ϕ_le hu₁ hu₁)
        (hb2_uu hB2ϕ_le hu₀ hu₂) (hb2_uu hB2ψ_le hu₂ hu₁) (hb2_uu hB2ψ_le hu₁ hu₂)
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add7 (hb3_ggu hB3ϕ_le hgϕ_le hgϕ_le hu₀) (hb3_ggu hB3ϕ_le hgϕ_le hgψ_le hu₁)
        (hb3_ggu hB3ϕ_le hgψ_le hgϕ_le hu₁) (hb3_ggu hB3ϕ_le hgψ_le hgψ_le hu₂)
        (hb3_ggu hB3ψ_le hgϕ_le hgϕ_le hu₁) (hb3_ggu hB3ψ_le hgϕ_le hgψ_le hu₂)
        (hb3_ggu hB3ψ_le hgψ_le hgϕ_le hu₂)
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add10 (hb4 hB4ϕ_le hgϕ_le hgϕ_le hgψ_le hgψ_le)
        (hb4 hB4ϕ_le hgϕ_le hgψ_le hgϕ_le hgψ_le) (hb4 hB4ϕ_le hgϕ_le hgψ_le hgψ_le hgϕ_le)
        (hb4 hB4ϕ_le hgψ_le hgϕ_le hgϕ_le hgψ_le) (hb4 hB4ϕ_le hgψ_le hgϕ_le hgψ_le hgϕ_le)
        (hb4 hB4ϕ_le hgψ_le hgψ_le hgϕ_le hgϕ_le) (hb4 hB4ψ_le hgϕ_le hgϕ_le hgϕ_le hgψ_le)
        (hb4 hB4ψ_le hgϕ_le hgϕ_le hgψ_le hgϕ_le) (hb4 hB4ψ_le hgϕ_le hgψ_le hgϕ_le hgϕ_le)
        (hb4 hB4ψ_le hgψ_le hgϕ_le hgϕ_le hgϕ_le)
      linarith
  · have hb := abs_add4 (hb3_ggg hB3ϕ_le hgψ_le hgψ_le hgψ_le)
      (hb3_ggg hB3ψ_le hgϕ_le hgψ_le hgψ_le) (hb3_ggg hB3ψ_le hgψ_le hgϕ_le hgψ_le)
      (hb3_ggg hB3ψ_le hgψ_le hgψ_le hgϕ_le)
    have h1 := huu hu₁ hu₀
    have h2 : |(1 / 6 : ℝ) * (B₃ϕ gψ gψ gψ + B₃ψ gϕ gψ gψ + B₃ψ gψ gϕ gψ + B₃ψ gψ gψ gϕ)| ≤
        40 * M ^ 5 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
    exact (abs_add_le _ _).trans (by linarith)
  · refine h5blocks_bound hM5nn ?_ ?_ ?_ ?_ ?_
    · rw [abs_neg]; exact (abs_add3 (huw hu₂ hw₀) (huw hu₁ hw₁) (huw hu₀ hw₂)).trans (by linarith)
    · exact (abs_add4 (hb2_gw hB2ϕ_le hgϕ_le hw₀) (hb2_gw hB2ϕ_le hgψ_le hw₁)
        (hb2_gw hB2ψ_le hgϕ_le hw₁) (hb2_gw hB2ψ_le hgψ_le hw₂)).trans (by linarith)
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add5 (hb2_uu hB2ϕ_le hu₁ hu₀) (hb2_uu hB2ϕ_le hu₀ hu₁)
        (hb2_uu hB2ψ_le hu₂ hu₀) (hb2_uu hB2ψ_le hu₁ hu₁) (hb2_uu hB2ψ_le hu₀ hu₂)
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add7 (hb3_ggu hB3ϕ_le hgϕ_le hgψ_le hu₀) (hb3_ggu hB3ϕ_le hgψ_le hgϕ_le hu₀)
        (hb3_ggu hB3ϕ_le hgψ_le hgψ_le hu₁) (hb3_ggu hB3ψ_le hgϕ_le hgϕ_le hu₀)
        (hb3_ggu hB3ψ_le hgϕ_le hgψ_le hu₁) (hb3_ggu hB3ψ_le hgψ_le hgϕ_le hu₁)
        (hb3_ggu hB3ψ_le hgψ_le hgψ_le hu₂)
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add10 (hb4 hB4ϕ_le hgϕ_le hgψ_le hgψ_le hgψ_le)
        (hb4 hB4ϕ_le hgψ_le hgϕ_le hgψ_le hgψ_le) (hb4 hB4ϕ_le hgψ_le hgψ_le hgϕ_le hgψ_le)
        (hb4 hB4ϕ_le hgψ_le hgψ_le hgψ_le hgϕ_le) (hb4 hB4ψ_le hgϕ_le hgϕ_le hgψ_le hgψ_le)
        (hb4 hB4ψ_le hgϕ_le hgψ_le hgϕ_le hgψ_le) (hb4 hB4ψ_le hgϕ_le hgψ_le hgψ_le hgϕ_le)
        (hb4 hB4ψ_le hgψ_le hgϕ_le hgϕ_le hgψ_le) (hb4 hB4ψ_le hgψ_le hgϕ_le hgψ_le hgϕ_le)
        (hb4 hB4ψ_le hgψ_le hgψ_le hgϕ_le hgϕ_le)
      linarith
  · have ha := husq hu₀
    have hb := hsc (c₀ := (1 / 6 : ℝ)) (by norm_num) (hb3_ggg hB3ψ_le hgψ_le hgψ_le hgψ_le)
    exact (abs_add_le _ _).trans (by linarith)
  · refine h5blocks_bound hM5nn ?_ ?_ ?_ ?_ ?_
    · rw [abs_neg]; exact (abs_add2 (huw hu₁ hw₀) (huw hu₀ hw₁)).trans (by linarith)
    · exact (abs_add3 (hb2_gw hB2ϕ_le hgψ_le hw₀) (hb2_gw hB2ψ_le hgϕ_le hw₀)
        (hb2_gw hB2ψ_le hgψ_le hw₁)).trans (by linarith)
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add3 (hb2_uu hB2ϕ_le hu₀ hu₀) (hb2_uu hB2ψ_le hu₁ hu₀)
        (hb2_uu hB2ψ_le hu₀ hu₁)
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add4 (hb3_ggu hB3ϕ_le hgψ_le hgψ_le hu₀) (hb3_ggu hB3ψ_le hgϕ_le hgψ_le hu₀)
        (hb3_ggu hB3ψ_le hgψ_le hgϕ_le hu₀) (hb3_ggu hB3ψ_le hgψ_le hgψ_le hu₁)
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      have ht := abs_add5 (hb4 hB4ϕ_le hgψ_le hgψ_le hgψ_le hgψ_le)
        (hb4 hB4ψ_le hgϕ_le hgψ_le hgψ_le hgψ_le) (hb4 hB4ψ_le hgψ_le hgϕ_le hgψ_le hgψ_le)
        (hb4 hB4ψ_le hgψ_le hgψ_le hgϕ_le hgψ_le) (hb4 hB4ψ_le hgψ_le hgψ_le hgψ_le hgϕ_le)
      linarith
  · refine h5blocks_bound hM5nn ?_ ?_ ?_ ?_ ?_
    · rw [abs_neg]; exact (huw hu₀ hw₀).trans (by linarith)
    · exact (hb2_gw hB2ψ_le hgψ_le hw₀).trans (by linarith)
    · exact (hsc (by norm_num) (hb2_uu hB2ψ_le hu₀ hu₀)).trans (by linarith)
    · exact (hsc (by norm_num) (hb3_ggu hB3ψ_le hgψ_le hgψ_le hu₀)).trans (by linarith)
    · exact (hsc (by norm_num) (hb4 hB4ψ_le hgψ_le hgψ_le hgψ_le hgψ_le)).trans (by linarith)

private lemma poly4_odd5_ring_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x gϕ gψ : E) (ϕx ψx y dt : ℝ)
    (B₂ϕ B₂ψ : E →L[ℝ] E →L[ℝ] ℝ) (H₁ϕ H₁ψ : E →L[ℝ] E)
    (H₂ϕ H₂ψ : E →L[ℝ] E →L[ℝ] E) (B₃ϕ B₃ψ : E → E → E → ℝ)
    (B₄ϕ B₄ψ : E → E → E → E → ℝ)
    (hT3ϕ : IsTrilin B₃ϕ) (hT3ψ : IsTrilin B₃ψ)
    (hQ4ϕ : IsQuadlin B₄ϕ) (hQ4ψ : IsQuadlin B₄ψ)
    (hsym2 : B₂ϕ gψ gϕ = B₂ϕ gϕ gψ)
    (hB2_1 : ⟪H₁ϕ gϕ, gψ⟫ = B₂ϕ gϕ gψ) (hB2_2 : ⟪H₁ψ gϕ, gϕ⟫ = B₂ψ gϕ gϕ) :
    let g := y • gϕ + dt • gψ
    let B₂ := y • B₂ϕ + dt • B₂ψ
    let H₁ := y • H₁ϕ + dt • H₁ψ
    let H₂ := y • H₂ϕ + dt • H₂ψ
    let B₃ : E → E → E → ℝ := fun a b c ↦ y * B₃ϕ a b c + dt * B₃ψ a b c
    let B₄ : E → E → E → E → ℝ := fun a b c d ↦ y * B₄ϕ a b c d + dt * B₄ψ a b c d
    let e₃₀ := -H₁ (H₁ g) - (1 / 2 : ℝ) • H₂ g g
    (((1 / 2 : ℝ) * ‖x‖ ^ 2 - (ϕx * y + ψx * dt) + (1 / 2 : ℝ) * ‖g‖ ^ 2 -
        (1 / 2 : ℝ) * B₂ g g + (1 / 2 : ℝ) * ‖H₁ g‖ ^ 2 + (1 / 6 : ℝ) * B₃ g g g) +
      (-⟪H₁ g, e₃₀⟫ + B₂ g e₃₀ - (1 / 2 : ℝ) * B₂ (H₁ g) (H₁ g) -
        (1 / 2 : ℝ) * B₃ g g (H₁ g) - (1 / 24 : ℝ) * B₄ g g g g)) -
      ((1 / 2 : ℝ) * ‖x‖ ^ 2 - ϕx * y - ψx * dt +
        (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2 + ⟪gϕ, gψ⟫ * (y * dt) +
        (1 / 2 : ℝ) * ‖gψ‖ ^ 2 * dt ^ 2 - (1 / 2 : ℝ) * B₂ϕ gϕ gϕ * y ^ 3 -
        (⟪H₁ϕ gϕ, gψ⟫ + (1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫) * (y ^ 2 * dt) +
        (1 / 2 : ℝ) * ‖H₁ϕ gϕ‖ ^ 2 * y ^ 4 + (1 / 6 : ℝ) * B₃ϕ gϕ gϕ gϕ * y ^ 4) =
      ∑ i : Fin 12,
        fpfOdd5Coeffs gϕ gψ B₂ϕ B₂ψ H₁ϕ H₁ψ H₂ϕ H₂ψ B₃ϕ B₃ψ B₄ϕ B₄ψ i *
          (y ^ monA i * dt ^ monB i) := by
  intro g B₂ H₁ H₂ B₃ B₄ e₃₀
  set u₂ := H₁ϕ gϕ
  set u₁ := H₁ϕ gψ + H₁ψ gϕ
  set u₀ := H₁ψ gψ
  set w₃ := -H₁ϕ u₂ - (1 / 2 : ℝ) • H₂ϕ gϕ gϕ
  set w₂ := -(H₁ϕ u₁ + H₁ψ u₂) - (1 / 2 : ℝ) • (H₂ϕ gϕ gψ + H₂ϕ gψ gϕ + H₂ψ gϕ gϕ)
  set w₁ := -(H₁ϕ u₀ + H₁ψ u₁) - (1 / 2 : ℝ) • (H₂ϕ gψ gψ + H₂ψ gϕ gψ + H₂ψ gψ gϕ)
  set w₀ := -H₁ψ u₀ - (1 / 2 : ℝ) • H₂ψ gψ gψ
  have hH1g : H₁ g = (y ^ 2) • u₂ + (y * dt) • u₁ + (dt ^ 2) • u₀ := by
    simp only [H₁, g, add_apply, smul_apply, map_add, map_smul, u₂, u₁, u₀]
    module
  have he30 : e₃₀ = (y ^ 3) • w₃ + (y ^ 2 * dt) • w₂ + (y * dt ^ 2) • w₁ + (dt ^ 3) • w₀ := by
    simp only [e₃₀, hH1g, H₁, H₂, g, add_apply, smul_apply, map_add, map_smul, w₃, w₂, w₁, w₀]
    module
  have hnorm_g : ‖g‖ ^ 2 = y ^ 2 * ‖gϕ‖ ^ 2 + 2 * (y * dt) * ⟪gϕ, gψ⟫ + dt ^ 2 * ‖gψ‖ ^ 2 := by
    simp only [g, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hnorm_H1g : ‖H₁ g‖ ^ 2 = y ^ 4 * ‖u₂‖ ^ 2 + 2 * y ^ 3 * dt * ⟪u₂, u₁⟫ +
      y ^ 2 * dt ^ 2 * (2 * ⟪u₂, u₀⟫ + ‖u₁‖ ^ 2) + 2 * y * dt ^ 3 * ⟪u₁, u₀⟫ +
      dt ^ 4 * ‖u₀‖ ^ 2 := by
    rw [hH1g, norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hinner_H1g_e30 : ⟪H₁ g, e₃₀⟫ =
      y ^ 5 * ⟪u₂, w₃⟫ + y ^ 4 * dt * (⟪u₂, w₂⟫ + ⟪u₁, w₃⟫) +
      y ^ 3 * dt ^ 2 * (⟪u₂, w₁⟫ + ⟪u₁, w₂⟫ + ⟪u₀, w₃⟫) +
      y ^ 2 * dt ^ 3 * (⟪u₂, w₀⟫ + ⟪u₁, w₁⟫ + ⟪u₀, w₂⟫) +
      y * dt ^ 4 * (⟪u₁, w₀⟫ + ⟪u₀, w₁⟫) + dt ^ 5 * ⟪u₀, w₀⟫ := by
    rw [hH1g, he30]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  have hB2_gg : B₂ g g = y ^ 3 * B₂ϕ gϕ gϕ + y ^ 2 * dt * (2 * B₂ϕ gϕ gψ + B₂ψ gϕ gϕ) +
      y * dt ^ 2 * (B₂ϕ gψ gψ + B₂ψ gϕ gψ + B₂ψ gψ gϕ) + dt ^ 3 * B₂ψ gψ gψ := by
    simp only [B₂, g, add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    rw [hsym2]
    ring
  have hB2_ge30 : B₂ g e₃₀ =
      y ^ 5 * B₂ϕ gϕ w₃ + y ^ 4 * dt * (B₂ϕ gϕ w₂ + B₂ϕ gψ w₃ + B₂ψ gϕ w₃) +
      y ^ 3 * dt ^ 2 * (B₂ϕ gϕ w₁ + B₂ϕ gψ w₂ + B₂ψ gϕ w₂ + B₂ψ gψ w₃) +
      y ^ 2 * dt ^ 3 * (B₂ϕ gϕ w₀ + B₂ϕ gψ w₁ + B₂ψ gϕ w₁ + B₂ψ gψ w₂) +
      y * dt ^ 4 * (B₂ϕ gψ w₀ + B₂ψ gϕ w₀ + B₂ψ gψ w₁) + dt ^ 5 * B₂ψ gψ w₀ := by
    rw [he30]
    simp only [B₂, g, add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    ring
  have hB2_uu : B₂ (H₁ g) (H₁ g) =
      y ^ 5 * B₂ϕ u₂ u₂ + y ^ 4 * dt * (B₂ϕ u₂ u₁ + B₂ϕ u₁ u₂ + B₂ψ u₂ u₂) +
      y ^ 3 * dt ^ 2 * (B₂ϕ u₂ u₀ + B₂ϕ u₁ u₁ + B₂ϕ u₀ u₂ + B₂ψ u₂ u₁ + B₂ψ u₁ u₂) +
      y ^ 2 * dt ^ 3 * (B₂ϕ u₁ u₀ + B₂ϕ u₀ u₁ + B₂ψ u₂ u₀ + B₂ψ u₁ u₁ + B₂ψ u₀ u₂) +
      y * dt ^ 4 * (B₂ϕ u₀ u₀ + B₂ψ u₁ u₀ + B₂ψ u₀ u₁) + dt ^ 5 * B₂ψ u₀ u₀ := by
    rw [hH1g]
    simp only [B₂, add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    ring
  have hB3_ggg : B₃ g g g =
      y ^ 4 * B₃ϕ gϕ gϕ gϕ +
      y ^ 3 * dt * (B₃ϕ gϕ gϕ gψ + B₃ϕ gϕ gψ gϕ + B₃ϕ gψ gϕ gϕ + B₃ψ gϕ gϕ gϕ) +
      y ^ 2 * dt ^ 2 * (B₃ϕ gϕ gψ gψ + B₃ϕ gψ gϕ gψ + B₃ϕ gψ gψ gϕ +
        B₃ψ gϕ gϕ gψ + B₃ψ gϕ gψ gϕ + B₃ψ gψ gϕ gϕ) +
      y * dt ^ 3 * (B₃ϕ gψ gψ gψ + B₃ψ gϕ gψ gψ + B₃ψ gψ gϕ gψ + B₃ψ gψ gψ gϕ) +
      dt ^ 4 * B₃ψ gψ gψ gψ := by
    simp only [B₃, g, trilin_expand_22 hT3ϕ, trilin_expand_22 hT3ψ]
    simp_rw [hT3ϕ.add3, hT3ϕ.smul3, hT3ψ.add3, hT3ψ.smul3]
    ring
  have hB3_ggu : B₃ g g (H₁ g) =
      y ^ 5 * B₃ϕ gϕ gϕ u₂ +
      y ^ 4 * dt * (B₃ϕ gϕ gϕ u₁ + B₃ϕ gϕ gψ u₂ + B₃ϕ gψ gϕ u₂ + B₃ψ gϕ gϕ u₂) +
      y ^ 3 * dt ^ 2 * (B₃ϕ gϕ gϕ u₀ + B₃ϕ gϕ gψ u₁ + B₃ϕ gψ gϕ u₁ + B₃ϕ gψ gψ u₂ +
        B₃ψ gϕ gϕ u₁ + B₃ψ gϕ gψ u₂ + B₃ψ gψ gϕ u₂) +
      y ^ 2 * dt ^ 3 * (B₃ϕ gϕ gψ u₀ + B₃ϕ gψ gϕ u₀ + B₃ϕ gψ gψ u₁ +
        B₃ψ gϕ gϕ u₀ + B₃ψ gϕ gψ u₁ + B₃ψ gψ gϕ u₁ + B₃ψ gψ gψ u₂) +
      y * dt ^ 4 * (B₃ϕ gψ gψ u₀ + B₃ψ gϕ gψ u₀ + B₃ψ gψ gϕ u₀ + B₃ψ gψ gψ u₁) +
      dt ^ 5 * B₃ψ gψ gψ u₀ := by
    simp only [B₃, g, hH1g, trilin_expand_22 hT3ϕ, trilin_expand_22 hT3ψ]
    simp_rw [hT3ϕ.add3, hT3ϕ.smul3, hT3ψ.add3, hT3ψ.smul3]
    ring
  have hB4_gggg : B₄ g g g g =
      y ^ 5 * B₄ϕ gϕ gϕ gϕ gϕ +
      y ^ 4 * dt * (B₄ϕ gϕ gϕ gϕ gψ + B₄ϕ gϕ gϕ gψ gϕ + B₄ϕ gϕ gψ gϕ gϕ +
        B₄ϕ gψ gϕ gϕ gϕ + B₄ψ gϕ gϕ gϕ gϕ) +
      y ^ 3 * dt ^ 2 * (B₄ϕ gϕ gϕ gψ gψ + B₄ϕ gϕ gψ gϕ gψ + B₄ϕ gϕ gψ gψ gϕ +
        B₄ϕ gψ gϕ gϕ gψ + B₄ϕ gψ gϕ gψ gϕ + B₄ϕ gψ gψ gϕ gϕ +
        B₄ψ gϕ gϕ gϕ gψ + B₄ψ gϕ gϕ gψ gϕ + B₄ψ gϕ gψ gϕ gϕ + B₄ψ gψ gϕ gϕ gϕ) +
      y ^ 2 * dt ^ 3 * (B₄ϕ gϕ gψ gψ gψ + B₄ϕ gψ gϕ gψ gψ + B₄ϕ gψ gψ gϕ gψ + B₄ϕ gψ gψ gψ gϕ +
        B₄ψ gϕ gϕ gψ gψ + B₄ψ gϕ gψ gϕ gψ + B₄ψ gϕ gψ gψ gϕ +
        B₄ψ gψ gϕ gϕ gψ + B₄ψ gψ gϕ gψ gϕ + B₄ψ gψ gψ gϕ gϕ) +
      y * dt ^ 4 * (B₄ϕ gψ gψ gψ gψ + B₄ψ gϕ gψ gψ gψ + B₄ψ gψ gϕ gψ gψ +
        B₄ψ gψ gψ gϕ gψ + B₄ψ gψ gψ gψ gϕ) +
      dt ^ 5 * B₄ψ gψ gψ gψ gψ := by
    simp only [B₄, g, quadlin_expand_4 hQ4ϕ, quadlin_expand_4 hQ4ψ]
    ring
  rw [hnorm_g, hnorm_H1g, hinner_H1g_e30, hB2_gg, hB2_ge30, hB2_uu, hB3_ggg, hB3_ggu, hB4_gggg]
  simp only [fpfOdd5Coeffs, Fin.sum_univ_succ, Fin.sum_univ_zero, monA, monB,
    Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, pow_one]
  change _ = _
  rw [hB2_1, hB2_2]
  ring

private lemma fpfConjugateWeight4_sub_half_sq_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℝ} (hM1 : 1 ≤ M) (gϕ gψ : E) (ϕx ψx y dt : ℝ)
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1)
    (B₂ϕ : E →L[ℝ] E →L[ℝ] ℝ) (H₁ϕ H₁ψ : E →L[ℝ] E) (B₃ϕ : E → E → E → ℝ)
    (hϕx : |ϕx| ≤ M) (hψx : |ψx| ≤ M) (hgϕ : ‖gϕ‖ ≤ M) (hgψ : ‖gψ‖ ≤ M)
    (hB2ϕ : ‖B₂ϕ‖ ≤ M) (hH1ϕ : ‖H₁ϕ‖ ≤ M) (hH1ψ : ‖H₁ψ‖ ≤ M)
    (hB3ϕ : ∀ a b c : E, |B₃ϕ a b c| ≤ M * ‖a‖ * ‖b‖ * ‖c‖) :
    |-ϕx * y - ψx * dt + (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2 + ⟪gϕ, gψ⟫ * (y * dt) +
      (1 / 2 : ℝ) * ‖gψ‖ ^ 2 * dt ^ 2 - (1 / 2 : ℝ) * B₂ϕ gϕ gϕ * y ^ 3 -
      (⟪H₁ϕ gϕ, gψ⟫ + (1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫) * (y ^ 2 * dt) +
      (1 / 2 : ℝ) * ‖H₁ϕ gϕ‖ ^ 2 * y ^ 4 + (1 / 6 : ℝ) * B₃ϕ gϕ gϕ gϕ * y ^ 4| ≤
      10 * M ^ 4 * (1 + |y| ^ 5) := by
  have hM0 : 0 ≤ M := by linarith
  have hpowM4 : ∀ {a : ℕ}, a ≤ 4 → M ^ a ≤ M ^ 4 := fun ha ↦ pow_le_pow_right₀ hM1 ha
  have hMM4 : M ≤ M ^ 4 := by simpa using hpowM4 (a := 1) (by norm_num)
  have hM2M4 : M ^ 2 ≤ M ^ 4 := hpowM4 (by norm_num)
  have hM3M4 : M ^ 3 ≤ M ^ 4 := hpowM4 (by norm_num)
  have hy_le : ∀ {k : ℕ}, k ≤ 4 → |y| ^ k ≤ 1 + |y| ^ 5 := by
    intro k hk
    rcases le_total |y| 1 with h1 | h1
    · exact (pow_le_one₀ (abs_nonneg y) h1).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h1 (by omega : k ≤ 5)).trans (le_add_of_nonneg_left zero_le_one)
  have hdt_le : ∀ {k : ℕ}, dt ^ k ≤ 1 := fun {_} ↦ pow_le_one₀ hdt0 hdt1
  let B := M ^ 4 * (1 + |y| ^ 5)
  have hbox : ∀ {a b : ℝ}, 0 ≤ a → a ≤ M ^ 4 → 0 ≤ b → b ≤ 1 + |y| ^ 5 → a * b ≤ B :=
    fun ha0 ha hb0 hb ↦ mul_le_mul ha hb hb0 (by positivity)
  have ht1 : |-ϕx * y| ≤ B := by
    rw [abs_mul, abs_neg]
    exact hbox (abs_nonneg _) (hϕx.trans hMM4) (abs_nonneg _)
      (by simpa using hy_le (k := 1) (by norm_num))
  have ht2 : |ψx * dt| ≤ B := by
    rw [abs_mul, abs_of_nonneg hdt0]
    exact hbox (abs_nonneg _) (hψx.trans hMM4) hdt0
      (hdt1.trans (le_add_of_nonneg_right (by positivity)))
  have ht3 : |(1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2| ≤ B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _), abs_pow]
    have hc : (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 ≤ M ^ 4 := by
      calc (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 ≤ (1 / 2 : ℝ) * M ^ 2 := by gcongr
        _ ≤ 1 * M ^ 4 := mul_le_mul (by norm_num) hM2M4 (by positivity) zero_le_one
        _ = M ^ 4 := one_mul _
    exact hbox (by positivity) hc (by positivity) (hy_le (k := 2) (by norm_num))
  have ht4 : |⟪gϕ, gψ⟫ * (y * dt)| ≤ B := by
    rw [abs_mul, abs_mul, abs_of_nonneg hdt0]
    have hc : |⟪gϕ, gψ⟫| ≤ M ^ 4 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul hgϕ hgψ (norm_nonneg _) hM0).trans
        ((by ring : M * M = M ^ 2).le.trans hM2M4))
    have hy1 : |y| ≤ 1 + |y| ^ 5 := by simpa using hy_le (k := 1) (by norm_num)
    have hb : |y| * dt ≤ 1 + |y| ^ 5 :=
      (mul_le_mul hy1 hdt1 hdt0 (by positivity)).trans_eq (mul_one _)
    exact hbox (abs_nonneg _) hc (by positivity) hb
  have ht5 : |(1 / 2 : ℝ) * ‖gψ‖ ^ 2 * dt ^ 2| ≤ B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    have hc : (1 / 2 : ℝ) * ‖gψ‖ ^ 2 ≤ M ^ 4 := by
      calc (1 / 2 : ℝ) * ‖gψ‖ ^ 2 ≤ (1 / 2 : ℝ) * M ^ 2 := by gcongr
        _ ≤ 1 * M ^ 4 := mul_le_mul (by norm_num) hM2M4 (by positivity) zero_le_one
        _ = M ^ 4 := one_mul _
    exact hbox (by positivity) hc (sq_nonneg _)
      ((hdt_le (k := 2)).trans (le_add_of_nonneg_right (by positivity)))
  have ht6' : |(1 / 2 : ℝ) * B₂ϕ gϕ gϕ * y ^ 3| ≤ B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
    have hc : (1 / 2 : ℝ) * |B₂ϕ gϕ gϕ| ≤ M ^ 4 := by
      calc (1 / 2 : ℝ) * |B₂ϕ gϕ gϕ| ≤ (1 / 2 : ℝ) * (‖B₂ϕ‖ * ‖gϕ‖ * ‖gϕ‖) := by
            gcongr; exact norm_blm_le B₂ϕ gϕ gϕ
        _ ≤ (1 / 2 : ℝ) * (M * M * M) := by gcongr
        _ = (1 / 2 : ℝ) * M ^ 3 := by ring
        _ ≤ 1 * M ^ 4 := mul_le_mul (by norm_num) hM3M4 (by positivity) zero_le_one
        _ = M ^ 4 := one_mul _
    exact hbox (by positivity) hc (by positivity) (hy_le (k := 3) (by norm_num))
  have ht7' : |(⟪H₁ϕ gϕ, gψ⟫ + (1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫) * (y ^ 2 * dt)| ≤ 2 * B := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hdt0]
    have ha1 : |⟪H₁ϕ gϕ, gψ⟫| ≤ M ^ 3 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((H₁ϕ.le_opNorm gϕ).trans
        ((mul_le_mul hH1ϕ hgϕ (norm_nonneg _) hM0).trans_eq (by ring : M * M = M ^ 2)))
        hgψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ha2 : |⟪H₁ψ gϕ, gϕ⟫| ≤ M ^ 3 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((H₁ψ.le_opNorm gϕ).trans
        ((mul_le_mul hH1ψ hgϕ (norm_nonneg _) hM0).trans_eq (by ring : M * M = M ^ 2)))
        hgϕ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hhalf : |(1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫| ≤ (1 / 2 : ℝ) * M ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left ha2 (by norm_num)
    have hc : |⟪H₁ϕ gϕ, gψ⟫ + (1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫| ≤ 2 * M ^ 4 := by
      have htri := abs_add_le ⟪H₁ϕ gϕ, gψ⟫ ((1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫)
      have h34 : M ^ 3 ≤ M ^ 4 := hM3M4
      linarith [show (0 : ℝ) ≤ M ^ 3 by positivity]
    have hb : |y| ^ 2 * dt ≤ 1 + |y| ^ 5 :=
      (mul_le_mul (hy_le (k := 2) (by norm_num)) hdt1 hdt0 (by positivity)).trans_eq (mul_one _)
    calc |⟪H₁ϕ gϕ, gψ⟫ + (1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫| * (|y| ^ 2 * dt)
        ≤ (2 * M ^ 4) * (1 + |y| ^ 5) :=
          mul_le_mul hc hb (by positivity) (by positivity)
      _ = 2 * B := by dsimp [B]; ring
  have ht8 : |(1 / 2 : ℝ) * ‖H₁ϕ gϕ‖ ^ 2 * y ^ 4| ≤ B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _), abs_pow]
    have hH : ‖H₁ϕ gϕ‖ ≤ M ^ 2 :=
      (H₁ϕ.le_opNorm gϕ).trans ((mul_le_mul hH1ϕ hgϕ (norm_nonneg _) hM0).trans_eq (by ring))
    have hc : (1 / 2 : ℝ) * ‖H₁ϕ gϕ‖ ^ 2 ≤ M ^ 4 := by
      calc (1 / 2 : ℝ) * ‖H₁ϕ gϕ‖ ^ 2 ≤ (1 / 2 : ℝ) * (M ^ 2) ^ 2 := by gcongr
        _ = (1 / 2 : ℝ) * M ^ 4 := by ring
        _ ≤ 1 * M ^ 4 := by gcongr; norm_num
        _ = M ^ 4 := one_mul _
    exact hbox (by positivity) hc (by positivity) (hy_le (k := 4) le_rfl)
  have ht9 : |(1 / 6 : ℝ) * B₃ϕ gϕ gϕ gϕ * y ^ 4| ≤ B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
    have hc : (1 / 6 : ℝ) * |B₃ϕ gϕ gϕ gϕ| ≤ M ^ 4 := by
      calc (1 / 6 : ℝ) * |B₃ϕ gϕ gϕ gϕ|
          ≤ (1 / 6 : ℝ) * (M * ‖gϕ‖ * ‖gϕ‖ * ‖gϕ‖) := by gcongr; exact hB3ϕ gϕ gϕ gϕ
        _ ≤ (1 / 6 : ℝ) * (M * M * M * M) := by gcongr
        _ = (1 / 6 : ℝ) * M ^ 4 := by ring
        _ ≤ 1 * M ^ 4 := by gcongr; norm_num
        _ = M ^ 4 := one_mul _
    exact hbox (by positivity) hc (by positivity) (hy_le (k := 4) le_rfl)
  have h12 : |-ϕx * y - ψx * dt| ≤ 2 * B :=
    (abs_sub (-ϕx * y) (ψx * dt)).trans ((add_le_add ht1 ht2).trans_eq (two_mul B).symm)
  have h14 := abs_add_le (-ϕx * y - ψx * dt + (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2)
    (⟪gϕ, gψ⟫ * (y * dt))
  have h13 := abs_add_le (-ϕx * y - ψx * dt) ((1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2)
  have h15 := abs_add_le (-ϕx * y - ψx * dt + (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2 +
    ⟪gϕ, gψ⟫ * (y * dt)) ((1 / 2 : ℝ) * ‖gψ‖ ^ 2 * dt ^ 2)
  have h16 := abs_sub (-ϕx * y - ψx * dt + (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2 +
    ⟪gϕ, gψ⟫ * (y * dt) + (1 / 2 : ℝ) * ‖gψ‖ ^ 2 * dt ^ 2) ((1 / 2 : ℝ) * B₂ϕ gϕ gϕ * y ^ 3)
  have h17 := abs_sub (-ϕx * y - ψx * dt + (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2 +
    ⟪gϕ, gψ⟫ * (y * dt) + (1 / 2 : ℝ) * ‖gψ‖ ^ 2 * dt ^ 2 - (1 / 2 : ℝ) * B₂ϕ gϕ gϕ * y ^ 3)
    ((⟪H₁ϕ gϕ, gψ⟫ + (1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫) * (y ^ 2 * dt))
  have h18 := abs_add_le (-ϕx * y - ψx * dt + (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2 +
    ⟪gϕ, gψ⟫ * (y * dt) + (1 / 2 : ℝ) * ‖gψ‖ ^ 2 * dt ^ 2 - (1 / 2 : ℝ) * B₂ϕ gϕ gϕ * y ^ 3 -
    (⟪H₁ϕ gϕ, gψ⟫ + (1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫) * (y ^ 2 * dt))
    ((1 / 2 : ℝ) * ‖H₁ϕ gϕ‖ ^ 2 * y ^ 4)
  have h19 := abs_add_le (-ϕx * y - ψx * dt + (1 / 2 : ℝ) * ‖gϕ‖ ^ 2 * y ^ 2 +
    ⟪gϕ, gψ⟫ * (y * dt) + (1 / 2 : ℝ) * ‖gψ‖ ^ 2 * dt ^ 2 - (1 / 2 : ℝ) * B₂ϕ gϕ gϕ * y ^ 3 -
    (⟪H₁ϕ gϕ, gψ⟫ + (1 / 2 : ℝ) * ⟪H₁ψ gϕ, gϕ⟫) * (y ^ 2 * dt) +
    (1 / 2 : ℝ) * ‖H₁ϕ gϕ‖ ^ 2 * y ^ 4) ((1 / 6 : ℝ) * B₃ϕ gϕ gϕ gϕ * y ^ 4)
  dsimp [B] at ht3 ht4 ht5 ht6' ht7' ht8 ht9 h12
  linarith

/-- Uniform pointwise and Gaussian-averaged remainder bounds comparing `fpfConjugatePoly4 +
fpfConjugateOdd5` to the weight-`≤ 4` polynomial `fpfConjugateWeight4`. -/
theorem poly4_add_odd5_remainder_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ) :
    let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
    (∀ (x : E) (y dt : ℝ), 0 ≤ dt → dt ≤ 1 →
      |(fpfConjugatePoly4 ϕ ψ x y dt + fpfConjugateOdd5 ϕ ψ x y dt) -
        fpfConjugateWeight4 ϕ ψ x y dt| ≤ 3600 * M ^ 5 * (1 + |y| ^ 5)) ∧
    (∀ (x : E) (y dt : ℝ), 0 ≤ dt → dt ≤ 1 →
      |fpfConjugateWeight4 ϕ ψ x y dt - (1 / 2 : ℝ) * ‖x‖ ^ 2| ≤
        10 * M ^ 4 * (1 + |y| ^ 5)) ∧
    (∀ (h : E → ℝ) (x : E) {dt : ℝ} (hdt : 0 < dt), dt ≤ 1 → ∀ σw : ℝ,
      |∫ w : ℝ, ((fpfConjugatePoly4 ϕ ψ x (h x * dt + σw * w) dt +
          fpfConjugateOdd5 ϕ ψ x (h x * dt + σw * w) dt) -
        fpfConjugateWeight4 ϕ ψ x (h x * dt + σw * w) dt)
        ∂gaussianReal 0 (⟨dt, hdt.le⟩ : ℝ≥0)| ≤
        3600 * 960 * M ^ 5 * (1 + |σw| ^ 6) * (1 + |h x| ^ 6) * dt ^ 3) := by
  intro M
  have hM1 : 1 ≤ M := by
    have h0 := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
    have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    linarith
  have hϕM : ContDiff.contDiffBoundedNorm 5 ϕ ≤ M := by
    have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  have hψM : ContDiff.contDiffBoundedNorm 5 ψ ≤ M := by
    have hm := le_max_right (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  have hexp : ∀ x : E, ∃ c : Fin 12 → ℝ, (∀ i, |c i| ≤ 300 * M ^ 5) ∧
      ∀ y dt : ℝ,
        (fpfConjugatePoly4 ϕ ψ x y dt + fpfConjugateOdd5 ϕ ψ x y dt) -
          fpfConjugateWeight4 ϕ ψ x y dt =
          ∑ i : Fin 12, c i * (y ^ monA i * dt ^ monB i) := by
    intro x
    obtain ⟨_, hd2ϕ, hd3ϕ, hd4ϕ, hg1ϕ, hg2ϕ⟩ := norm_fderiv_grad_bounds hϕ x
    obtain ⟨_, hd2ψ, hd3ψ, hd4ψ, hg1ψ, hg2ψ⟩ := norm_fderiv_grad_bounds hψ x
    obtain ⟨_, _, hgϕ_le, hgψ_le, _, _, _, _, _, _, _, _, _, _⟩ :=
      pointwiseDerivNorms_le hϕ hψ x
    have hB3ϕ : ∀ a b c : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x a b c| ≤
        M * ‖a‖ * ‖b‖ * ‖c‖ := fun a b c ↦ (hd3ϕ a b c).trans (by gcongr)
    have hB3ψ : ∀ a b c : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x a b c| ≤
        M * ‖a‖ * ‖b‖ * ‖c‖ := fun a b c ↦ (hd3ψ a b c).trans (by gcongr)
    have hB4ϕ : ∀ a b c d : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) x a b c d| ≤
        M * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := fun a b c d ↦ (hd4ϕ a b c d).trans (by gcongr)
    have hB4ψ : ∀ a b c d : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) x a b c d| ≤
        M * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := fun a b c d ↦ (hd4ψ a b c d).trans (by gcongr)
    refine ⟨_, fpfOdd5Coeffs_bounds hM1 (gradient ϕ x) (gradient ψ x)
      (fderiv ℝ (fderiv ℝ ϕ) x) (fderiv ℝ (fderiv ℝ ψ) x)
      (fderiv ℝ (gradient ϕ) x) (fderiv ℝ (gradient ψ) x)
      (fderiv ℝ (fderiv ℝ (gradient ϕ)) x) (fderiv ℝ (fderiv ℝ (gradient ψ)) x)
      (fun a b c ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x a b c)
      (fun a b c ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x a b c)
      (fun a b c d ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) x a b c d)
      (fun a b c d ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) x a b c d)
      hgϕ_le hgψ_le (hd2ϕ.trans hϕM) (hd2ψ.trans hψM)
      (hg1ϕ.trans hϕM) (hg1ψ.trans hψM) (hg2ϕ.trans hϕM) (hg2ψ.trans hψM)
      hB3ϕ hB3ψ hB4ϕ hB4ψ, fun y dt ↦ ?_⟩
    obtain ⟨hdg, hd2, hgd1, hgd2, hd3, hd4⟩ :=
      fpfPerturb_derivs_linear hϕ.contDiff hψ.contDiff y dt
    have hsym2 : fderiv ℝ (fderiv ℝ ϕ) x (gradient ψ x) (gradient ϕ x) =
        fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ψ x) :=
      fderiv_two_symm (hϕ.contDiff.of_le (by norm_num)) x (gradient ψ x) (gradient ϕ x)
    have hB2_1 : ⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ =
        fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ψ x) :=
      inner_fderiv_gradient_eq_fderiv_two
        ((hϕ.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (gradient ϕ x) (gradient ψ x)
    have hB2_2 : ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫ =
        fderiv ℝ (fderiv ℝ ψ) x (gradient ϕ x) (gradient ϕ x) :=
      inner_fderiv_gradient_eq_fderiv_two
        ((hψ.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (gradient ϕ x) (gradient ϕ x)
    have hring := poly4_odd5_ring_id x (gradient ϕ x) (gradient ψ x) (ϕ x) (ψ x) y dt
      (fderiv ℝ (fderiv ℝ ϕ) x) (fderiv ℝ (fderiv ℝ ψ) x)
      (fderiv ℝ (gradient ϕ) x) (fderiv ℝ (gradient ψ) x)
      (fderiv ℝ (fderiv ℝ (gradient ϕ)) x) (fderiv ℝ (fderiv ℝ (gradient ψ)) x)
      (fun a b c ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x a b c)
      (fun a b c ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x a b c)
      (fun a b c d ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) x a b c d)
      (fun a b c d ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) x a b c d)
      (fderiv3_isTrilin ϕ x) (fderiv3_isTrilin ψ x)
      (fderiv4_isQuadlin ϕ x) (fderiv4_isQuadlin ψ x)
      hsym2 hB2_1 hB2_2
    rw [fpfConjugatePoly4_def, fpfConjugateOdd5_def, fpfShiftCorrection3_def,
      fpfConjugateWeight4_def]
    simp_rw [hd4, hd3, hgd2, hgd1, hd2, hdg, fpfPerturb_apply]
    exact hring
  refine ⟨?_, ?_, ?_⟩
  · intro x y dt hdt0 hdt1
    obtain ⟨c, hc, heq⟩ := hexp x
    rw [heq]
    refine (abs_sum_le_of_forall _ (B := 300 * M ^ 5 * (1 + |y| ^ 5)) fun i ↦ ?_).trans
      (le_of_eq (by ring))
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hdt0]
    have ha5 : |y| ^ monA i ≤ 1 + |y| ^ 5 := by
      have hm5 : monA i ≤ 5 := by fin_cases i <;> decide
      rcases le_total |y| 1 with h1 | h1
      · exact (pow_le_one₀ (abs_nonneg y) h1).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h1 hm5).trans (le_add_of_nonneg_left zero_le_one)
    have hb1 : dt ^ monB i ≤ 1 := pow_le_one₀ hdt0 hdt1
    calc |c i| * (|y| ^ monA i * dt ^ monB i)
        ≤ (300 * M ^ 5) * ((1 + |y| ^ 5) * 1) := by gcongr; exact hc i
      _ = 300 * M ^ 5 * (1 + |y| ^ 5) := by ring
  · intro x y dt hdt0 hdt1
    obtain ⟨hϕx, hψx, hgϕ, hgψ, hB2ϕ, _, hH1ϕ, hH1ψ, _, _, hB3ϕ, _, _, _⟩ :=
      pointwiseDerivNorms_le hϕ hψ x
    have hsub : fpfConjugateWeight4 ϕ ψ x y dt - (1 / 2 : ℝ) * ‖x‖ ^ 2 =
        -ϕ x * y - ψ x * dt + (1 / 2 : ℝ) * ‖gradient ϕ x‖ ^ 2 * y ^ 2 +
          ⟪gradient ϕ x, gradient ψ x⟫ * (y * dt) +
          (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 * dt ^ 2 -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) * y ^ 3 -
          (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
            (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) *
            (y ^ 2 * dt) +
          (1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 * y ^ 4 +
          (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
            (gradient ϕ x) (gradient ϕ x) (gradient ϕ x) * y ^ 4 := by
      rw [fpfConjugateWeight4_def]; ring
    rw [hsub]
    exact fpfConjugateWeight4_sub_half_sq_bound hM1 (gradient ϕ x) (gradient ψ x) (ϕ x) (ψ x)
      y dt hdt0 hdt1 (fderiv ℝ (fderiv ℝ ϕ) x) (fderiv ℝ (gradient ϕ) x)
      (fderiv ℝ (gradient ψ) x) (fun a b c ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x a b c)
      hϕx hψx hgϕ hgψ hB2ϕ hH1ϕ hH1ψ (fun a b c ↦ (hB3ϕ a b c).trans (by gcongr))
  · intro h x dt hdt hdt1 σw
    obtain ⟨c, hc, heq⟩ := hexp x
    obtain ⟨hint, _, _, _, _, _, _, _⟩ := gaussianReal_zero_moments hdt
    set v : ℝ≥0 := ⟨dt, hdt.le⟩
    set ν := gaussianReal 0 v
    have hint_mon : ∀ i : Fin 12,
        Integrable (fun w : ℝ ↦ c i * ((h x * dt + σw * w) ^ monA i * dt ^ monB i)) ν := by
      intro i
      have hsum_fn : (fun w : ℝ ↦ (h x * dt + σw * w) ^ monA i * dt ^ monB i) =
          fun w : ℝ ↦ ∑ k ∈ Finset.range (monA i + 1),
            (((monA i).choose k : ℝ) * h x ^ k * σw ^ (monA i - k) * dt ^ (k + monB i)) *
              w ^ (monA i - k) := by
        ext w; rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, mul_pow, pow_add]; ring
      have hi : Integrable (fun w : ℝ ↦ (h x * dt + σw * w) ^ monA i * dt ^ monB i) ν := by
        rw [hsum_fn]
        refine MeasureTheory.integrable_finsetSum _ fun k hk ↦ ?_
        have hlt := Finset.mem_range.mp hk
        have h6 := monA_le_six i
        exact (hint (monA i - k) (by omega)).const_mul _
      exact hi.const_mul (c i)
    simp_rw [heq]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_mon i]
    simp_rw [integral_const_mul]
    calc |∑ i : Fin 12, c i * ∫ w : ℝ, (h x * dt + σw * w) ^ monA i * dt ^ monB i ∂ν|
        ≤ (12 : ℝ) * (300 * M ^ 5 * (960 * (1 + |σw| ^ 6) * (1 + |h x| ^ 6) * dt ^ 3)) := by
          refine abs_sum_le_of_forall _ fun i ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hc i)
            (abs_integral_monomial_gaussian_le (monA_le_six i) (five_le_monA_add_two_monB i)
              hdt hdt1 (h x) σw) (abs_nonneg _) (by positivity)
      _ = 3600 * 960 * M ^ 5 * (1 + |σw| ^ 6) * (1 + |h x| ^ 6) * dt ^ 3 := by ring

end PolynomialReduction

end Papers.arxiv_2203_11869
