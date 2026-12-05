module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_14344.Means
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative

/-!
# Discrete and Integral Cauchy–Bunyakovskii Inequalities via Abstract Means

This module formalizes Sections 3 and 4 of S. M. Sitnik's paper `arXiv:2203.14344v1` under
standard Lean axioms: the Carlitz–Daykin–Eliezer (CDE) characterization of discrete
Cauchy–Bunyakovskii refinements, Milne's and Callebaut's inequalities in abstract-mean form,
the measure-theoretic and interval-integral CDE refinements, the arithmetic–geometric mean /
Legendre complete elliptic integral refinement, the max/min refinement together with its exact
algebraic difference identity, the envelope ("конвертик") strict-separation example, and
Artyushin's sign-relaxation criterion.

## Main declarations

* `Papers.arxiv_2203_14344.discrete_cauchy_bunyakovskii`: discrete Cauchy–Bunyakovskii
  inequality over finite index sets.
* `Papers.arxiv_2203_14344.IsPosAbstractMean.two_point_cde`,
  `Papers.arxiv_2203_14344.IsAbstractMean.two_point_cde`: two-point pointwise CDE inequality
  for abstract binary means.
* `Papers.arxiv_2203_14344.cde_discrete_iff`: full necessity and sufficiency characterization
  of discrete Cauchy–Bunyakovskii refinements (Carlitz–Daykin–Eliezer theorem).
* `Papers.arxiv_2203_14344.discrete_cde_of_isAbstractMean`,
  `Papers.arxiv_2203_14344.discrete_cde_of_isPosAbstractMean`,
  `Papers.arxiv_2203_14344.exists_isPosAbstractMean_of_cde`: abstract-mean formulation and
  converse of the discrete CDE theorem.
* `Papers.arxiv_2203_14344.milne_inequality`, `Papers.arxiv_2203_14344.milne_mean_form`,
  `Papers.arxiv_2203_14344.callebaut_inequality`,
  `Papers.arxiv_2203_14344.callebaut_mean_form`: Milne's and Callebaut's refinements.
* `Papers.arxiv_2203_14344.integral_cde_measure`,
  `Papers.arxiv_2203_14344.integral_cde_measure_pos`,
  `Papers.arxiv_2203_14344.intervalIntegral_cde`,
  `Papers.arxiv_2203_14344.intervalIntegral_cde_pos`: integral CDE refinements.
* `Papers.arxiv_2203_14344.intervalIntegral_cauchy_bunyakovskii_legendreK`: AGM / Legendre
  complete elliptic integral refinement.
* `Papers.arxiv_2203_14344.integral_max_min_diff_eq`,
  `Papers.arxiv_2203_14344.intervalIntegral_max_min_diff_eq`,
  `Papers.arxiv_2203_14344.intervalIntegral_max_min`,
  `Papers.arxiv_2203_14344.envelope_example`,
  `Papers.arxiv_2203_14344.intervalIntegral_max_min_of_add_nonneg`,
  `Papers.arxiv_2203_14344.intervalIntegral_max_min_of_add_nonpos`,
  `Papers.arxiv_2203_14344.intervalIntegral_max_min_add_nonpos_counterexample`: max/min
  refinement, exact difference identity, envelope example, Artyushin's criterion, and the
  nonpositive-sum correction and counterexample.

## Source correspondence

* `arxivKB.tex` (`arXiv:2203.14344v1`):
  * Section 3, eq.  (lines 744–746): `discrete_cauchy_bunyakovskii`
  * Section 3, eqs. – (lines 749–772, 803–824): `milne_inequality`,
    `milne_mean_form`, `callebaut_inequality`, `callebaut_mean_form`
  * Section 3, Theorem 7, eqs. – (lines 776–795): `cde_discrete_iff`
  * Section 3, Theorem 8, eqs. – (lines 828–842):
    `discrete_cde_of_isAbstractMean`, `discrete_cde_of_isPosAbstractMean`,
    `exists_isPosAbstractMean_of_cde`
  * Section 4.1, Theorem 9, eqs. , ,  (lines 863–875):
    `integral_cde_measure`, `integral_cde_measure_pos`, `intervalIntegral_cde`,
    `intervalIntegral_cde_pos`
  * Section 4.1, Corollary 1 (lines 903–915): `intervalIntegral_cauchy_bunyakovskii_legendreK`
  * Section 4.2, Theorem 10, eqs. ,  (lines 926–936):
    `intervalIntegral_max_min`
  * Section 4.2, envelope example (lines 940–947): `envelope_example`
  * Section 4.2, Corollary 2, eqs. ,  (lines 1027–1040):
    `integral_max_min_diff_eq`, `intervalIntegral_max_min_diff_eq`
  * Section 4.2, Corollary 3 (lines 1046–1047): `intervalIntegral_max_min_of_add_nonneg`
  * Section 4.2, remark after Corollary 3 (lines 1049–1050):
    `intervalIntegral_max_min_of_add_nonpos`, `intervalIntegral_max_min_add_nonpos_counterexample`

## Formalization notes

* In Section 4.2 (lines 1049–1050 of `arXiv:2203.14344v1`), immediately after Corollary 3, the
  paper asserts that under the opposite sign condition $f(x) + g(x) \le 0$ the max/min chain of
  inequalities reverses direction. In fact both inequalities preserve the same direction
  (`intervalIntegral_max_min_of_add_nonpos`), because the two factors on the right-hand side of
  the exact difference identity are both nonpositive (hence their product is nonnegative) and
  replacing $(f, g)$ by $(-f, -g)$ leaves the entire chain invariant. The functions $f(x) = -x$,
  $g(x) = -(1 - x)$ on $[0, 1]$ satisfy $f + g = -1 \le 0$ while giving strict inequalities
  $1/36 < 7/144 < 1/9$ (`intervalIntegral_max_min_add_nonpos_counterexample`).
-/

public section

open Filter Real Set MeasureTheory
open scoped Topology Interval NNReal

namespace Papers.arxiv_2203_14344

/-! ### 1. Discrete Cauchy–Bunyakovskii, Two-Point CDE, and CDE Theorems -/

section DiscreteCDE

/-- Discrete Cauchy–Bunyakovskii inequality for real-valued sequences on a finite index set. -/
theorem discrete_cauchy_bunyakovskii {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ k ∈ s, x k * y k) ^ 2 ≤ (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s x y

/-- Pointwise two-point CDE inequality for a positive abstract mean on the positive quadrant. -/
theorem IsPosAbstractMean.two_point_cde {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    M x₁ y₁ ^ 2 * complementaryMean M x₂ y₂ ^ 2 +
        M x₂ y₂ ^ 2 * complementaryMean M x₁ y₁ ^ 2 ≤
      x₁ ^ 2 * y₂ ^ 2 + x₂ ^ 2 * y₁ ^ 2 := by
  have hM1_pos : 0 < M x₁ y₁ := hM.pos hx₁ hy₁
  have hM2_pos : 0 < M x₂ y₂ := hM.pos hx₂ hy₂
  have hprod1 : M x₁ y₁ * complementaryMean M x₁ y₁ = x₁ * y₁ := hM.mul_complementaryMean hx₁ hy₁
  have hprod2 : M x₂ y₂ * complementaryMean M x₂ y₂ = x₂ * y₂ := hM.mul_complementaryMean hx₂ hy₂
  have hcore : ∀ {u₁ v₁ u₂ v₂ : ℝ}, 0 < u₁ → 0 < v₁ → 0 < u₂ → 0 < v₂ →
      u₁ * v₂ ≤ u₂ * v₁ →
      M u₁ v₁ ^ 2 * complementaryMean M u₂ v₂ ^ 2 +
          M u₂ v₂ ^ 2 * complementaryMean M u₁ v₁ ^ 2 ≤
        u₁ ^ 2 * v₂ ^ 2 + u₂ ^ 2 * v₁ ^ 2 := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hle
    have hmu₁ : 0 < M u₁ v₁ := hM.pos hu₁ hv₁
    have hmu₂ : 0 < M u₂ v₂ := hM.pos hu₂ hv₂
    have ht₁ : 0 < u₁ / v₁ := div_pos hu₁ hv₁
    have ht₂ : 0 < u₂ / v₂ := div_pos hu₂ hv₂
    have ht_le : u₁ / v₁ ≤ u₂ / v₂ := by
      rw [div_le_div_iff₀ hv₁ hv₂]; exact hle
    have hscale1 : M u₁ v₁ = v₁ * M (u₁ / v₁) 1 := by
      rw [← hM.homogeneous hv₁ ht₁ zero_lt_one, mul_one, mul_div_cancel₀ _ hv₁.ne']
    have hscale2 : M u₂ v₂ = v₂ * M (u₂ / v₂) 1 := by
      rw [← hM.homogeneous hv₂ ht₂ zero_lt_one, mul_one, mul_div_cancel₀ _ hv₂.ne']
    have hmt₁ : 0 < M (u₁ / v₁) 1 := hM.pos ht₁ zero_lt_one
    have hmt₂ : 0 < M (u₂ / v₂) 1 := hM.pos ht₂ zero_lt_one
    set r : ℝ := M (u₁ / v₁) 1 / M (u₂ / v₂) 1
    have hr_pos : 0 < r := div_pos hmt₁ hmt₂
    have hr_le_one : r ≤ 1 :=
      (div_le_one hmt₂).mpr (hM.mono_left ht₁ ht_le zero_lt_one)
    have hratio_le_r : u₁ * v₂ / (u₂ * v₁) ≤ r := by
      have hdiv_ge : 1 ≤ (u₂ / v₂) / (u₁ / v₁) := (one_le_div ht₁).mpr ht_le
      have hhom : M (u₁ / v₁) 1 =
          ((u₁ / v₁) / (u₂ / v₂)) * M (u₂ / v₂) ((u₂ / v₂) / (u₁ / v₁)) := by
        rw [← hM.homogeneous (div_pos ht₁ ht₂) ht₂ (div_pos ht₂ ht₁)]
        congr 1 <;> field_simp [ht₁.ne', ht₂.ne']
      have hge : ((u₁ / v₁) / (u₂ / v₂)) * M (u₂ / v₂) 1 ≤ M (u₁ / v₁) 1 := by
        rw [hhom]
        exact mul_le_mul_of_nonneg_left
          (hM.mono_right ht₂ zero_lt_one hdiv_ge) (div_pos ht₁ ht₂).le
      have hquot : u₁ * v₂ / (u₂ * v₁) = (u₁ / v₁) / (u₂ / v₂) := by
        field_simp [hu₁.ne', hv₁.ne', hu₂.ne', hv₂.ne']
      rw [hquot, le_div_iff₀ hmt₂]
      exact hge
    have hmul1 : M u₁ v₁ * complementaryMean M u₂ v₂ = u₂ * v₁ * r := by
      rw [complementaryMean_def, hscale1, hscale2]
      dsimp only [r]
      field_simp [hv₁.ne', hv₂.ne', hmt₁.ne', hmt₂.ne']
    have hmul2 : M u₂ v₂ * complementaryMean M u₁ v₁ = u₁ * v₂ / r := by
      rw [complementaryMean_def, hscale1, hscale2]
      dsimp only [r]
      field_simp [hv₁.ne', hv₂.ne', hmt₁.ne', hmt₂.ne']
    have h1 : M u₁ v₁ ^ 2 * complementaryMean M u₂ v₂ ^ 2 = (u₂ * v₁) ^ 2 * r ^ 2 := by
      rw [← mul_pow, hmul1, mul_pow]
    have h2 : M u₂ v₂ ^ 2 * complementaryMean M u₁ v₁ ^ 2 = (u₁ * v₂) ^ 2 / r ^ 2 := by
      rw [← mul_pow, hmul2, div_pow]
    rw [h1, h2]
    have ha_le : u₁ * v₂ ≤ u₂ * v₁ * r := by
      rw [div_le_iff₀ (mul_pos hu₂ hv₁)] at hratio_le_r
      linarith
    have hfac : 0 ≤ (1 - r ^ 2) * ((u₂ * v₁) ^ 2 * r ^ 2 - (u₁ * v₂) ^ 2) := by
      have h1_nonneg : 0 ≤ 1 - r ^ 2 := by nlinarith
      have h2_nonneg : 0 ≤ (u₂ * v₁) ^ 2 * r ^ 2 - (u₁ * v₂) ^ 2 := by
        have hsq : (u₁ * v₂) ^ 2 ≤ (u₂ * v₁ * r) ^ 2 := by
          nlinarith [mul_pos hu₁ hv₂, mul_pos hu₂ hv₁]
        nlinarith [mul_pow (u₂ * v₁) r 2]
      exact mul_nonneg h1_nonneg h2_nonneg
    have hclear : ((u₂ * v₁) ^ 2 * r ^ 2 + (u₁ * v₂) ^ 2 / r ^ 2) * r ^ 2 ≤
        (u₁ ^ 2 * v₂ ^ 2 + u₂ ^ 2 * v₁ ^ 2) * r ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ (sq_pos_of_pos hr_pos).ne']
      linarith
    exact le_of_mul_le_mul_right hclear (sq_pos_of_pos hr_pos)
  rcases le_total (x₁ * y₂) (x₂ * y₁) with h | h
  · exact hcore hx₁ hy₁ hx₂ hy₂ h
  · have := hcore hx₂ hy₂ hx₁ hy₁ h
    linarith

private lemma zero_left_mul_complementaryMean_le {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {y₁ x₂ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    M 0 y₁ * complementaryMean M x₂ y₂ ≤ x₂ * y₁ := by
  by_cases hM2 : M x₂ y₂ = 0
  · rw [complementaryMean_def, hM2, div_zero, mul_zero]
    exact mul_nonneg hx₂ hy₁
  · have hM2_pos : 0 < M x₂ y₂ := lt_of_le_of_ne (hM.nonneg hx₂ hy₂) (Ne.symm hM2)
    rw [complementaryMean_def, mul_div_assoc', div_le_iff₀ hM2_pos]
    have hstep : y₂ * M 0 y₁ ≤ y₁ * M x₂ y₂ := by
      calc y₂ * M 0 y₁ = M (y₂ * 0) (y₂ * y₁) := (hM.homogeneous hy₂ le_rfl hy₁).symm
        _ = M 0 (y₁ * y₂) := by ring_nf
        _ ≤ M (y₁ * x₂) (y₁ * y₂) :=
            hM.mono_left le_rfl (mul_nonneg hy₁ hx₂) (mul_nonneg hy₁ hy₂)
        _ = y₁ * M x₂ y₂ := hM.homogeneous hy₁ hx₂ hy₂
    calc M 0 y₁ * (x₂ * y₂) = x₂ * (y₂ * M 0 y₁) := by ring
      _ ≤ x₂ * (y₁ * M x₂ y₂) := mul_le_mul_of_nonneg_left hstep hx₂
      _ = x₂ * y₁ * M x₂ y₂ := by ring

private lemma zero_right_mul_complementaryMean_le {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {x₁ x₂ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    M x₁ 0 * complementaryMean M x₂ y₂ ≤ x₁ * y₂ := by
  by_cases hM2 : M x₂ y₂ = 0
  · rw [complementaryMean_def, hM2, div_zero, mul_zero]
    exact mul_nonneg hx₁ hy₂
  · have hM2_pos : 0 < M x₂ y₂ := lt_of_le_of_ne (hM.nonneg hx₂ hy₂) (Ne.symm hM2)
    rw [complementaryMean_def, mul_div_assoc', div_le_iff₀ hM2_pos]
    have hstep : x₂ * M x₁ 0 ≤ x₁ * M x₂ y₂ := by
      calc x₂ * M x₁ 0 = M (x₂ * x₁) (x₂ * 0) := (hM.homogeneous hx₂ hx₁ le_rfl).symm
        _ = M (x₁ * x₂) 0 := by ring_nf
        _ ≤ M (x₁ * x₂) (x₁ * y₂) :=
            hM.mono_right (mul_nonneg hx₁ hx₂) le_rfl (mul_nonneg hx₁ hy₂)
        _ = x₁ * M x₂ y₂ := hM.homogeneous hx₁ hx₂ hy₂
    calc M x₁ 0 * (x₂ * y₂) = y₂ * (x₂ * M x₁ 0) := by ring
      _ ≤ y₂ * (x₁ * M x₂ y₂) := mul_le_mul_of_nonneg_left hstep hy₂
      _ = x₁ * y₂ * M x₂ y₂ := by ring

/-- Pointwise two-point CDE inequality for an abstract mean on the entire nonnegative quadrant
$[0, \infty)^2$. -/
theorem IsAbstractMean.two_point_cde {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    M x₁ y₁ ^ 2 * complementaryMean M x₂ y₂ ^ 2 +
        M x₂ y₂ ^ 2 * complementaryMean M x₁ y₁ ^ 2 ≤
      x₁ ^ 2 * y₂ ^ 2 + x₂ ^ 2 * y₁ ^ 2 := by
  by_cases h1 : x₁ = 0
  · subst h1
    have hle := zero_left_mul_complementaryMean_le hM hy₁ hx₂ hy₂
    have hnn : 0 ≤ M 0 y₁ * complementaryMean M x₂ y₂ :=
      mul_nonneg (hM.nonneg le_rfl hy₁) (hM.complementaryMean_nonneg hx₂ hy₂)
    have hsq : (M 0 y₁ * complementaryMean M x₂ y₂) ^ 2 ≤ (x₂ * y₁) ^ 2 := by nlinarith
    simp only [complementaryMean_def, zero_mul, zero_div, zero_pow two_ne_zero, mul_zero,
      add_zero, zero_add] at hsq ⊢
    simpa [mul_pow, complementaryMean_def] using hsq
  by_cases h2 : y₁ = 0
  · subst h2
    have hle := zero_right_mul_complementaryMean_le hM hx₁ hx₂ hy₂
    have hnn : 0 ≤ M x₁ 0 * complementaryMean M x₂ y₂ :=
      mul_nonneg (hM.nonneg hx₁ le_rfl) (hM.complementaryMean_nonneg hx₂ hy₂)
    have hsq : (M x₁ 0 * complementaryMean M x₂ y₂) ^ 2 ≤ (x₁ * y₂) ^ 2 := by nlinarith
    simp only [complementaryMean_def, mul_zero, zero_div, zero_pow two_ne_zero, add_zero] at hsq ⊢
    simpa [mul_pow, complementaryMean_def] using hsq
  by_cases h3 : x₂ = 0
  · subst h3
    have hle := zero_left_mul_complementaryMean_le hM hy₂ hx₁ hy₁
    have hnn : 0 ≤ M 0 y₂ * complementaryMean M x₁ y₁ :=
      mul_nonneg (hM.nonneg le_rfl hy₂) (hM.complementaryMean_nonneg hx₁ hy₁)
    have hsq : (M 0 y₂ * complementaryMean M x₁ y₁) ^ 2 ≤ (x₁ * y₂) ^ 2 := by nlinarith
    simp only [complementaryMean_def, zero_mul, zero_div, zero_pow two_ne_zero, mul_zero,
      add_zero, zero_add] at hsq ⊢
    simpa [mul_pow, complementaryMean_def] using hsq
  by_cases h4 : y₂ = 0
  · subst h4
    have hle := zero_right_mul_complementaryMean_le hM hx₂ hx₁ hy₁
    have hnn : 0 ≤ M x₂ 0 * complementaryMean M x₁ y₁ :=
      mul_nonneg (hM.nonneg hx₂ le_rfl) (hM.complementaryMean_nonneg hx₁ hy₁)
    have hsq : (M x₂ 0 * complementaryMean M x₁ y₁) ^ 2 ≤ (x₂ * y₁) ^ 2 := by nlinarith
    simp only [complementaryMean_def, mul_zero, zero_div, zero_pow two_ne_zero, zero_add] at hsq ⊢
    simpa [mul_pow, complementaryMean_def] using hsq
  exact hM.toPosAbstractMean.two_point_cde
    (lt_of_le_of_ne hx₁ (Ne.symm h1)) (lt_of_le_of_ne hy₁ (Ne.symm h2))
    (lt_of_le_of_ne hx₂ (Ne.symm h3)) (lt_of_le_of_ne hy₂ (Ne.symm h4))

private lemma two_mul_sum_mul_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    2 * ((∑ i ∈ s, a i) * (∑ j ∈ s, b j)) = ∑ i ∈ s, ∑ j ∈ s, (a i * b j + a j * b i) := by
  symm
  calc ∑ i ∈ s, ∑ j ∈ s, (a i * b j + a j * b i)
      = (∑ i ∈ s, ∑ j ∈ s, a i * b j) + ∑ i ∈ s, ∑ j ∈ s, a j * b i := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ s, a i) * (∑ j ∈ s, b j) + ∑ j ∈ s, ∑ i ∈ s, a j * b i := by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
    _ = (∑ i ∈ s, a i) * (∑ j ∈ s, b j) + (∑ j ∈ s, a j) * (∑ i ∈ s, b i) := by
        rw [Finset.sum_mul_sum]
    _ = 2 * ((∑ i ∈ s, a i) * (∑ j ∈ s, b j)) := by ring

/-- Carlitz–Daykin–Eliezer (CDE) characterization of discrete Cauchy–Bunyakovskii refinements
for nonnegative binary functions on $(0, \infty)^2$. -/
theorem cde_discrete_iff {f g : ℝ → ℝ → ℝ}
    (hf_nn : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 ≤ f x y)
    (hg_nn : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 ≤ g x y) :
    (∀ (n : ℕ) (x y : Fin n → ℝ), (∀ k, 0 < x k) → (∀ k, 0 < y k) →
      (∑ k, x k * y k) ^ 2 ≤ (∑ k, f (x k) (y k)) * (∑ k, g (x k) (y k)) ∧
      (∑ k, f (x k) (y k)) * (∑ k, g (x k) (y k)) ≤
        (∑ k, x k ^ 2) * (∑ k, y k ^ 2)) ↔
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f x y * g x y = x ^ 2 * y ^ 2) ∧
    (∀ ⦃l x y : ℝ⦄, 0 < l → 0 < x → 0 < y → f (l * x) (l * y) = l ^ 2 * f x y) ∧
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      y * f x 1 / (x * f y 1) + x * f y 1 / (y * f x 1) ≤ x / y + y / x) := by
  have pos_of_mul_eq :
      (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f x y * g x y = x ^ 2 * y ^ 2) →
      (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 < f x y) ∧
      (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 < g x y) := by
    intro h1
    refine ⟨fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
    · have hmul : 0 < f x y * g x y := by
        rw [h1 hx hy]
        exact mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hy)
      exact pos_of_mul_pos_left hmul (hg_nn hx hy)
    · have hmul : 0 < f x y * g x y := by
        rw [h1 hx hy]
        exact mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hy)
      exact pos_of_mul_pos_right hmul (hf_nn hx hy)
  constructor
  · intro h
    have h1 : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f x y * g x y = x ^ 2 * y ^ 2 := by
      intro x y hx hy
      have hspec := h 1 (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ hx) (fun _ ↦ hy)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hspec
      have hsq : (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow x y 2
      exact le_antisymm hspec.2 (hsq ▸ hspec.1)
    have hf_pos : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 < f x y := (pos_of_mul_eq h1).1
    have h2 : ∀ ⦃l x y : ℝ⦄, 0 < l → 0 < x → 0 < y → f (l * x) (l * y) = l ^ 2 * f x y := by
      intro l x y hl hx hy
      have hspec := h 2 ![l * x, x] ![l * y, y]
        (fun k ↦ by fin_cases k <;> [exact mul_pos hl hx; exact hx])
        (fun k ↦ by fin_cases k <;> [exact mul_pos hl hy; exact hy])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hspec
      have heq_end : (l * x * (l * y) + x * y) ^ 2 =
          ((l * x) ^ 2 + x ^ 2) * ((l * y) ^ 2 + y ^ 2) := by ring
      have heq_mid : (f (l * x) (l * y) + f x y) * (g (l * x) (l * y) + g x y) =
          ((l * x) ^ 2 + x ^ 2) * ((l * y) ^ 2 + y ^ 2) :=
        le_antisymm hspec.2 (heq_end ▸ hspec.1)
      have hf1 := hf_pos hx hy
      have hf2 := hf_pos (mul_pos hl hx) (mul_pos hl hy)
      have hg1 : g x y = x ^ 2 * y ^ 2 / f x y := by
        rw [eq_div_iff hf1.ne', mul_comm]; exact h1 hx hy
      have hg2 : g (l * x) (l * y) = (l * x) ^ 2 * (l * y) ^ 2 / f (l * x) (l * y) := by
        rw [eq_div_iff hf2.ne', mul_comm]; exact h1 (mul_pos hl hx) (mul_pos hl hy)
      rw [hg1, hg2] at heq_mid
      have hxy : x ^ 2 * y ^ 2 ≠ 0 := (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hy)).ne'
      have hsq0 : (f (l * x) (l * y) - l ^ 2 * f x y) ^ 2 = 0 := by
        have hclear : (f (l * x) (l * y) + f x y) *
            ((l * x) ^ 2 * (l * y) ^ 2 * f x y + x ^ 2 * y ^ 2 * f (l * x) (l * y)) =
            ((l * x) ^ 2 + x ^ 2) * ((l * y) ^ 2 + y ^ 2) * (f (l * x) (l * y) * f x y) := by
          have := congrArg (· * (f (l * x) (l * y) * f x y)) heq_mid
          convert this using 1
          field_simp [hf1.ne', hf2.ne']
        have hfac : x ^ 2 * y ^ 2 * (f (l * x) (l * y) - l ^ 2 * f x y) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp hfac).resolve_left hxy
      linarith [sq_eq_zero_iff.mp hsq0]
    have h3 : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
        y * f x 1 / (x * f y 1) + x * f y 1 / (y * f x 1) ≤ x / y + y / x := by
      intro x y hx hy
      have hspec := (h 2 ![x, y] ![1, 1]
        (fun k ↦ by fin_cases k <;> [exact hx; exact hy])
        (fun k ↦ by fin_cases k <;> exact zero_lt_one)).2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow] at hspec
      have hfx := hf_pos hx zero_lt_one
      have hfy := hf_pos hy zero_lt_one
      have hgx : g x 1 = x ^ 2 / f x 1 := by
        rw [eq_div_iff hfx.ne', mul_comm]; simpa using h1 hx zero_lt_one
      have hgy : g y 1 = y ^ 2 / f y 1 := by
        rw [eq_div_iff hfy.ne', mul_comm]; simpa using h1 hy zero_lt_one
      rw [hgx, hgy] at hspec
      have hdiff : f x 1 * (y ^ 2 / f y 1) + f y 1 * (x ^ 2 / f x 1) ≤ x ^ 2 + y ^ 2 := by
        have h1x : f x 1 * (x ^ 2 / f x 1) = x ^ 2 := mul_div_cancel₀ _ hfx.ne'
        have h1y : f y 1 * (y ^ 2 / f y 1) = y ^ 2 := mul_div_cancel₀ _ hfy.ne'
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hdiff (mul_pos hx hy).le
      have hlhs : (f x 1 * (y ^ 2 / f y 1) + f y 1 * (x ^ 2 / f x 1)) / (x * y) =
          y * f x 1 / (x * f y 1) + x * f y 1 / (y * f x 1) := by
        field_simp [hx.ne', hy.ne', hfx.ne', hfy.ne']
      have hrhs : (x ^ 2 + y ^ 2) / (x * y) = x / y + y / x := by
        field_simp [hx.ne', hy.ne']
      rwa [hlhs, hrhs] at hdiv
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩ n x y hx hy
    obtain ⟨hf_pos, hg_pos⟩ := pos_of_mul_eq h1
    constructor
    · have hcs := discrete_cauchy_bunyakovskii Finset.univ
        (fun k ↦ Real.sqrt (f (x k) (y k))) (fun k ↦ Real.sqrt (g (x k) (y k)))
      have hmul : ∑ k : Fin n, Real.sqrt (f (x k) (y k)) * Real.sqrt (g (x k) (y k)) =
          ∑ k : Fin n, x k * y k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Real.sqrt_mul (hf_pos (hx k) (hy k)).le, h1 (hx k) (hy k), ← mul_pow,
          Real.sqrt_sq (mul_pos (hx k) (hy k)).le]
      have hf_sq : ∑ k : Fin n, Real.sqrt (f (x k) (y k)) ^ 2 = ∑ k : Fin n, f (x k) (y k) :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hf_pos (hx k) (hy k)).le
      have hg_sq : ∑ k : Fin n, Real.sqrt (g (x k) (y k)) ^ 2 = ∑ k : Fin n, g (x k) (y k) :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hg_pos (hx k) (hy k)).le
      rwa [hmul, hf_sq, hg_sq] at hcs
    · have hpair : ∀ i j : Fin n,
          f (x i) (y i) * g (x j) (y j) + f (x j) (y j) * g (x i) (y i) ≤
            x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2 := by
        intro i j
        have hxi := hx i; have hyi := hy i; have hxj := hx j; have hyj := hy j
        set u := x i / y i
        set v := x j / y j
        have hu : 0 < u := div_pos hxi hyi
        have hv : 0 < v := div_pos hxj hyj
        have hfu : 0 < f u 1 := hf_pos hu zero_lt_one
        have hfv : 0 < f v 1 := hf_pos hv zero_lt_one
        have hfi : f (x i) (y i) = y i ^ 2 * f u 1 := by
          rw [← h2 hyi hu zero_lt_one, mul_one, mul_div_cancel₀ _ hyi.ne']
        have hfj : f (x j) (y j) = y j ^ 2 * f v 1 := by
          rw [← h2 hyj hv zero_lt_one, mul_one, mul_div_cancel₀ _ hyj.ne']
        have hgi : g (x i) (y i) = x i ^ 2 / f u 1 := by
          have hfg := h1 hxi hyi
          rw [hfi] at hfg
          rw [eq_div_iff hfu.ne']
          have hyi2 : y i ^ 2 ≠ 0 := (sq_pos_of_pos hyi).ne'
          apply mul_left_cancel₀ hyi2
          linarith
        have hgj : g (x j) (y j) = x j ^ 2 / f v 1 := by
          have hfg := h1 hxj hyj
          rw [hfj] at hfg
          rw [eq_div_iff hfv.ne']
          have hyj2 : y j ^ 2 ≠ 0 := (sq_pos_of_pos hyj).ne'
          apply mul_left_cancel₀ hyj2
          linarith
        have h3uv := h3 hu hv
        have hmul := mul_le_mul_of_nonneg_right h3uv
          (mul_pos (mul_pos hxi hxj) (mul_pos hyi hyj)).le
        have hlhs : (v * f u 1 / (u * f v 1) + u * f v 1 / (v * f u 1)) *
            (x i * x j * (y i * y j)) =
            f (x i) (y i) * g (x j) (y j) + f (x j) (y j) * g (x i) (y i) := by
          rw [hfi, hfj, hgi, hgj]
          dsimp only [u, v]
          field_simp [hxi.ne', hyi.ne', hxj.ne', hyj.ne', hfu.ne', hfv.ne']
        have hrhs : (u / v + v / u) * (x i * x j * (y i * y j)) =
            x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2 := by
          dsimp only [u, v]
          field_simp [hxi.ne', hyi.ne', hxj.ne', hyj.ne']
        rwa [hlhs, hrhs] at hmul
      have hsum : ∑ i : Fin n, ∑ j : Fin n,
            (f (x i) (y i) * g (x j) (y j) + f (x j) (y j) * g (x i) (y i)) ≤
          ∑ i : Fin n, ∑ j : Fin n, (x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      rw [← two_mul_sum_mul_sum Finset.univ (fun i ↦ f (x i) (y i)) (fun j ↦ g (x j) (y j)),
        ← two_mul_sum_mul_sum Finset.univ (fun i ↦ x i ^ 2) (fun j ↦ y j ^ 2)] at hsum
      linarith

/-- Forward discrete CDE refinement for an abstract mean on $[0, \infty)^2$. -/
theorem discrete_cde_of_isAbstractMean {ι : Type*} (s : Finset ι) {M : ℝ → ℝ → ℝ}
    (hM : IsAbstractMean M) {x y : ι → ℝ} (hx : ∀ k ∈ s, 0 ≤ x k) (hy : ∀ k ∈ s, 0 ≤ y k) :
    (∑ k ∈ s, x k * y k) ^ 2 ≤
      (∑ k ∈ s, M (x k) (y k) ^ 2) * (∑ k ∈ s, complementaryMean M (x k) (y k) ^ 2) ∧
    (∑ k ∈ s, M (x k) (y k) ^ 2) * (∑ k ∈ s, complementaryMean M (x k) (y k) ^ 2) ≤
      (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2) := by
  constructor
  · have hcs := discrete_cauchy_bunyakovskii s
      (fun k ↦ M (x k) (y k)) (fun k ↦ complementaryMean M (x k) (y k))
    have hmul : ∑ k ∈ s, M (x k) (y k) * complementaryMean M (x k) (y k) =
        ∑ k ∈ s, x k * y k :=
      Finset.sum_congr rfl fun k hk ↦ hM.mul_complementaryMean (hx k hk) (hy k hk)
    rwa [hmul] at hcs
  · have hsum : ∑ i ∈ s, ∑ j ∈ s,
          (M (x i) (y i) ^ 2 * complementaryMean M (x j) (y j) ^ 2 +
            M (x j) (y j) ^ 2 * complementaryMean M (x i) (y i) ^ 2) ≤
        ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
        hM.two_point_cde (hx i hi) (hy i hi) (hx j hj) (hy j hj)
    rw [← two_mul_sum_mul_sum s (fun i ↦ M (x i) (y i) ^ 2)
        (fun j ↦ complementaryMean M (x j) (y j) ^ 2),
      ← two_mul_sum_mul_sum s (fun i ↦ x i ^ 2) (fun j ↦ y j ^ 2)] at hsum
    linarith

/-- Forward discrete CDE refinement for a positive abstract mean on $(0, \infty)^2$. -/
theorem discrete_cde_of_isPosAbstractMean {ι : Type*} (s : Finset ι) {M : ℝ → ℝ → ℝ}
    (hM : IsPosAbstractMean M) {x y : ι → ℝ} (hx : ∀ k ∈ s, 0 < x k) (hy : ∀ k ∈ s, 0 < y k) :
    (∑ k ∈ s, x k * y k) ^ 2 ≤
      (∑ k ∈ s, M (x k) (y k) ^ 2) * (∑ k ∈ s, complementaryMean M (x k) (y k) ^ 2) ∧
    (∑ k ∈ s, M (x k) (y k) ^ 2) * (∑ k ∈ s, complementaryMean M (x k) (y k) ^ 2) ≤
      (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2) := by
  constructor
  · have hcs := discrete_cauchy_bunyakovskii s
      (fun k ↦ M (x k) (y k)) (fun k ↦ complementaryMean M (x k) (y k))
    have hmul : ∑ k ∈ s, M (x k) (y k) * complementaryMean M (x k) (y k) =
        ∑ k ∈ s, x k * y k :=
      Finset.sum_congr rfl fun k hk ↦ hM.mul_complementaryMean (hx k hk) (hy k hk)
    rwa [hmul] at hcs
  · have hsum : ∑ i ∈ s, ∑ j ∈ s,
          (M (x i) (y i) ^ 2 * complementaryMean M (x j) (y j) ^ 2 +
            M (x j) (y j) ^ 2 * complementaryMean M (x i) (y i) ^ 2) ≤
        ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
        hM.two_point_cde (hx i hi) (hy i hi) (hx j hj) (hy j hj)
    rw [← two_mul_sum_mul_sum s (fun i ↦ M (x i) (y i) ^ 2)
        (fun j ↦ complementaryMean M (x j) (y j) ^ 2),
      ← two_mul_sum_mul_sum s (fun i ↦ x i ^ 2) (fun j ↦ y j ^ 2)] at hsum
    linarith

/-- Converse of the abstract-mean CDE theorem: every pair of positive functions satisfying the
universal discrete CDE inequality can be represented via a positive abstract mean $M$ and its
complementary mean $M^*$. -/
theorem exists_isPosAbstractMean_of_cde.{u} {f g : ℝ → ℝ → ℝ}
    (hf_pos : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 < f x y)
    (hg_pos : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 < g x y)
    (hcde : ∀ (n : ℕ) (x y : Fin n → ℝ), (∀ k, 0 < x k) → (∀ k, 0 < y k) →
      (∑ k, x k * y k) ^ 2 ≤ (∑ k, f (x k) (y k)) * (∑ k, g (x k) (y k)) ∧
      (∑ k, f (x k) (y k)) * (∑ k, g (x k) (y k)) ≤
        (∑ k, x k ^ 2) * (∑ k, y k ^ 2)) :
    ∃ M : ℝ → ℝ → ℝ, IsPosAbstractMean M ∧
      ∀ {ι : Type u} (s : Finset ι) (x y : ι → ℝ),
        (∀ k ∈ s, 0 < x k) → (∀ k ∈ s, 0 < y k) →
        (∑ k ∈ s, f (x k) (y k)) * (∑ k ∈ s, g (x k) (y k)) =
          (∑ k ∈ s, M (x k) (y k) ^ 2) * (∑ k ∈ s, complementaryMean M (x k) (y k) ^ 2) := by
  obtain ⟨h1, h2, h3⟩ :=
    (cde_discrete_iff (fun _ _ hx hy ↦ (hf_pos hx hy).le)
      (fun _ _ hx hy ↦ (hg_pos hx hy).le)).mp hcde
  have hf11 : 0 < f 1 1 := hf_pos zero_lt_one zero_lt_one
  let M : ℝ → ℝ → ℝ := fun x y ↦ Real.sqrt (f x y / f 1 1)
  have hbound : ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v →
      (u / v) ^ 2 ≤ f u 1 / f v 1 ∧ f u 1 / f v 1 ≤ 1 := by
    intro u v hu huv
    have hv : 0 < v := lt_of_lt_of_le hu huv
    have hfu : 0 < f u 1 := hf_pos hu zero_lt_one
    have hfv : 0 < f v 1 := hf_pos hv zero_lt_one
    set r : ℝ := f u 1 / f v 1
    set t : ℝ := u / v
    have hr_pos : 0 < r := div_pos hfu hfv
    have ht_pos : 0 < t := div_pos hu hv
    have ht_le : t ≤ 1 := (div_le_one hv).mpr huv
    have h3uv := h3 hu hv
    have hrew : v * f u 1 / (u * f v 1) + u * f v 1 / (v * f u 1) = r / t + t / r := by
      dsimp only [r, t]; field_simp [hu.ne', hv.ne', hfu.ne', hfv.ne']
    have hrew2 : u / v + v / u = t + 1 / t := by
      dsimp only [t]; field_simp [hu.ne', hv.ne']
    rw [hrew, hrew2] at h3uv
    have hprod : (r - 1) * (r - t ^ 2) ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_right h3uv (mul_pos hr_pos ht_pos).le
      have hL : (r / t + t / r) * (r * t) = r ^ 2 + t ^ 2 := by
        field_simp [hr_pos.ne', ht_pos.ne']
      have hR : (t + 1 / t) * (r * t) = t ^ 2 * r + r := by
        field_simp [hr_pos.ne', ht_pos.ne']
      rw [hL, hR] at hmul
      linarith
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith
    constructor
    · by_contra hlt
      push Not at hlt
      have : 0 < (r - 1) * (r - t ^ 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · by_contra hgt
      push Not at hgt
      have : 0 < (r - 1) * (r - t ^ 2) := mul_pos (by linarith) (by linarith)
      linarith
  have hM : IsPosAbstractMean M := by
    refine IsPosAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
    · intro x hx
      dsimp only [M]
      have hxx : f x x = x ^ 2 * f 1 1 := by simpa using h2 hx zero_lt_one zero_lt_one
      rw [hxx, mul_div_cancel_right₀ _ hf11.ne', Real.sqrt_sq hx.le]
    · intro a x y ha hx hy
      dsimp only [M]
      rw [h2 ha hx hy, mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    · intro x₁ x₂ y hx₁ hle hy
      dsimp only [M]
      have hscale1 : f x₁ y = y ^ 2 * f (x₁ / y) 1 := by
        rw [← h2 hy (div_pos hx₁ hy) zero_lt_one, mul_one, mul_div_cancel₀ _ hy.ne']
      have hscale2 : f x₂ y = y ^ 2 * f (x₂ / y) 1 := by
        rw [← h2 hy (div_pos (lt_of_lt_of_le hx₁ hle) hy) zero_lt_one, mul_one,
          mul_div_cancel₀ _ hy.ne']
      have hf_le : f (x₁ / y) 1 ≤ f (x₂ / y) 1 := by
        have h := (hbound (div_pos hx₁ hy) (div_le_div_of_nonneg_right hle hy.le)).2
        exact (div_le_one (hf_pos (div_pos (lt_of_lt_of_le hx₁ hle) hy) zero_lt_one)).mp h
      apply Real.sqrt_le_sqrt
      rw [hscale1, hscale2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf_le (sq_nonneg y)) hf11.le
    · intro x y₁ y₂ hx hy₁ hle
      dsimp only [M]
      have hy₂ : 0 < y₂ := lt_of_lt_of_le hy₁ hle
      set u := x / y₂
      set v := x / y₁
      have hu : 0 < u := div_pos hx hy₂
      have hv : 0 < v := div_pos hx hy₁
      have huv : u ≤ v := div_le_div_of_nonneg_left hx.le hy₁ hle
      have hfv : 0 < f v 1 := hf_pos hv zero_lt_one
      have hlow := (hbound hu huv).1
      have hscale1 : f x y₁ = y₁ ^ 2 * f v 1 := by
        rw [← h2 hy₁ hv zero_lt_one, mul_one, mul_div_cancel₀ _ hy₁.ne']
      have hscale2 : f x y₂ = y₂ ^ 2 * f u 1 := by
        rw [← h2 hy₂ hu zero_lt_one, mul_one, mul_div_cancel₀ _ hy₂.ne']
      have hfy_le : y₁ ^ 2 * f v 1 ≤ y₂ ^ 2 * f u 1 := by
        have h1' : (u / v) ^ 2 * f v 1 ≤ f u 1 := (le_div_iff₀ hfv).mp hlow
        have hmul := mul_le_mul_of_nonneg_left h1' (sq_nonneg y₂)
        have hsimp : y₂ ^ 2 * ((u / v) ^ 2 * f v 1) = y₁ ^ 2 * f v 1 := by
          dsimp only [u, v]
          field_simp [hx.ne', hy₁.ne', hy₂.ne']
        rwa [hsimp] at hmul
      apply Real.sqrt_le_sqrt
      rw [hscale1, hscale2]
      exact div_le_div_of_nonneg_right hfy_le hf11.le
  refine ⟨M, hM, fun {ι} s x y hx hy ↦ ?_⟩
  have hMsq : ∑ k ∈ s, M (x k) (y k) ^ 2 = (f 1 1)⁻¹ * ∑ k ∈ s, f (x k) (y k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [M]
    rw [Real.sq_sqrt (div_pos (hf_pos (hx k hk) (hy k hk)) hf11).le, div_eq_inv_mul]
  have hCsq : ∑ k ∈ s, complementaryMean M (x k) (y k) ^ 2 = f 1 1 * ∑ k ∈ s, g (x k) (y k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfk := hf_pos (hx k hk) (hy k hk)
    rw [complementaryMean_def, div_pow, mul_pow]
    dsimp only [M]
    rw [Real.sq_sqrt (div_pos hfk hf11).le, ← h1 (hx k hk) (hy k hk)]
    field_simp [hfk.ne', hf11.ne']
  rw [hMsq, hCsq]
  have hcancel : (f 1 1)⁻¹ * f 1 1 = 1 := inv_mul_cancel₀ hf11.ne'
  calc (∑ k ∈ s, f (x k) (y k)) * (∑ k ∈ s, g (x k) (y k))
      = ((f 1 1)⁻¹ * f 1 1) * ((∑ k ∈ s, f (x k) (y k)) * (∑ k ∈ s, g (x k) (y k))) := by
        rw [hcancel, one_mul]
    _ = ((f 1 1)⁻¹ * ∑ k ∈ s, f (x k) (y k)) * (f 1 1 * ∑ k ∈ s, g (x k) (y k)) := by ring

/-! ### 2. Milne's and Callebaut's Inequalities -/

/-- Milne's refinement of the discrete Cauchy–Bunyakovskii inequality expressed via the quadratic
power mean $M_2$ and its complementary mean $M_2^*$. -/
theorem milne_mean_form {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ k ∈ s, 0 ≤ x k) (hy : ∀ k ∈ s, 0 ≤ y k) :
    (∑ k ∈ s, x k * y k) ^ 2 ≤
      (∑ k ∈ s, powerMean (2 : ℝ) (x k) (y k) ^ 2) *
        (∑ k ∈ s, complementaryMean (powerMean (2 : ℝ)) (x k) (y k) ^ 2) ∧
    (∑ k ∈ s, powerMean (2 : ℝ) (x k) (y k) ^ 2) *
      (∑ k ∈ s, complementaryMean (powerMean (2 : ℝ)) (x k) (y k) ^ 2) ≤
      (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2) := by
  have heq : powerMean (2 : ℝ) = quadMean := funext fun u ↦ funext fun v ↦ powerMean_two u v
  rw [heq]
  exact discrete_cde_of_isAbstractMean s isAbstractMean_quadMean hx hy

/-- Milne's inequality refining the discrete Cauchy–Bunyakovskii inequality. -/
theorem milne_inequality {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ k ∈ s, 0 ≤ x k) (hy : ∀ k ∈ s, 0 ≤ y k) :
    (∑ k ∈ s, x k * y k) ^ 2 ≤
      (∑ k ∈ s, (x k ^ 2 + y k ^ 2)) *
        (∑ k ∈ s, x k ^ 2 * y k ^ 2 / (x k ^ 2 + y k ^ 2)) ∧
    (∑ k ∈ s, (x k ^ 2 + y k ^ 2)) *
      (∑ k ∈ s, x k ^ 2 * y k ^ 2 / (x k ^ 2 + y k ^ 2)) ≤
      (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2) := by
  have hmid : (∑ k ∈ s, (x k ^ 2 + y k ^ 2)) *
        (∑ k ∈ s, x k ^ 2 * y k ^ 2 / (x k ^ 2 + y k ^ 2)) =
      (∑ k ∈ s, powerMean (2 : ℝ) (x k) (y k) ^ 2) *
        (∑ k ∈ s, complementaryMean (powerMean (2 : ℝ)) (x k) (y k) ^ 2) := by
    have h1 : ∑ k ∈ s, powerMean (2 : ℝ) (x k) (y k) ^ 2 =
        (1 / 2 : ℝ) * ∑ k ∈ s, (x k ^ 2 + y k ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [powerMean_two, quadMean_def, Real.sq_sqrt (by positivity)]
      ring
    have h2 : ∑ k ∈ s, complementaryMean (powerMean (2 : ℝ)) (x k) (y k) ^ 2 =
        2 * ∑ k ∈ s, x k ^ 2 * y k ^ 2 / (x k ^ 2 + y k ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hk0 : x k ^ 2 + y k ^ 2 = 0
      · have hxk : x k = 0 := by nlinarith [hx k hk, hy k hk]
        have hyk : y k = 0 := by nlinarith [hx k hk, hy k hk]
        simp [hxk, hyk, complementaryMean_def, powerMean_two, quadMean_def]
      · rw [complementaryMean_def, powerMean_two, quadMean_def, div_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        field_simp [hk0]
    rw [h1, h2]
    ring
  rw [hmid]
  exact milne_mean_form s hx hy

/-- Callebaut's refinement of the discrete Cauchy–Bunyakovskii inequality expressed via the
weighted geometric mean $G_{(1+\alpha)/2, (1-\alpha)/2}$ and its complementary mean. -/
theorem callebaut_mean_form {ι : Type*} (s : Finset ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {x y : ι → ℝ} (hx : ∀ k ∈ s, 0 < x k) (hy : ∀ k ∈ s, 0 < y k) :
    (∑ k ∈ s, x k * y k) ^ 2 ≤
      (∑ k ∈ s, weightedGeomMean ((1 + α) / 2) ((1 - α) / 2) (x k) (y k) ^ 2) *
        (∑ k ∈ s,
          complementaryMean (weightedGeomMean ((1 + α) / 2) ((1 - α) / 2)) (x k) (y k) ^ 2) ∧
    (∑ k ∈ s, weightedGeomMean ((1 + α) / 2) ((1 - α) / 2) (x k) (y k) ^ 2) *
      (∑ k ∈ s,
        complementaryMean (weightedGeomMean ((1 + α) / 2) ((1 - α) / 2)) (x k) (y k) ^ 2) ≤
      (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2) :=
  discrete_cde_of_isPosAbstractMean s
    (weightedGeomMean_isPosAbstractMean (by linarith) (by linarith) (by ring)) hx hy

/-- Callebaut's inequality refining the discrete Cauchy–Bunyakovskii inequality for
$\alpha \in [0, 1]$. -/
theorem callebaut_inequality {ι : Type*} (s : Finset ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {x y : ι → ℝ} (hx : ∀ k ∈ s, 0 < x k) (hy : ∀ k ∈ s, 0 < y k) :
    (∑ k ∈ s, x k * y k) ^ 2 ≤
      (∑ k ∈ s, x k ^ (1 + α) * y k ^ (1 - α)) *
        (∑ k ∈ s, x k ^ (1 - α) * y k ^ (1 + α)) ∧
    (∑ k ∈ s, x k ^ (1 + α) * y k ^ (1 - α)) *
      (∑ k ∈ s, x k ^ (1 - α) * y k ^ (1 + α)) ≤
      (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2) := by
  have h1 : ∑ k ∈ s, weightedGeomMean ((1 + α) / 2) ((1 - α) / 2) (x k) (y k) ^ 2 =
      ∑ k ∈ s, x k ^ (1 + α) * y k ^ (1 - α) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [weightedGeomMean_def, mul_pow, ← Real.rpow_natCast (x k ^ _),
      ← Real.rpow_natCast (y k ^ _), ← Real.rpow_mul (hx k hk).le, ← Real.rpow_mul (hy k hk).le]
    norm_num
  have h2 : ∑ k ∈ s,
        complementaryMean (weightedGeomMean ((1 + α) / 2) ((1 - α) / 2)) (x k) (y k) ^ 2 =
      ∑ k ∈ s, x k ^ (1 - α) * y k ^ (1 + α) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [complementaryMean_weightedGeomMean (by ring) (hx k hk) (hy k hk), weightedGeomMean_def,
      mul_pow, ← Real.rpow_natCast (x k ^ _), ← Real.rpow_natCast (y k ^ _),
      ← Real.rpow_mul (hx k hk).le, ← Real.rpow_mul (hy k hk).le]
    norm_num
  simpa [h1, h2] using callebaut_mean_form s hα₀ hα₁ hx hy

end DiscreteCDE

/-! ### 3. Integral CDE Analog and AGM / Elliptic Integral Corollary -/

section IntegralCDE

private lemma integral_cauchy_bunyakovskii_measure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {u v : α → ℝ}
    (hu_sq : Integrable (fun x ↦ u x ^ 2) μ)
    (hv_sq : Integrable (fun x ↦ v x ^ 2) μ)
    (huv : Integrable (fun x ↦ u x * v x) μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  have hle : ∀ p : α × α,
      2 * ((u p.1 * v p.1) * (u p.2 * v p.2)) ≤
        u p.1 ^ 2 * v p.2 ^ 2 + v p.1 ^ 2 * u p.2 ^ 2 := fun p ↦ by
    nlinarith [sq_nonneg (u p.1 * v p.2 - u p.2 * v p.1)]
  have hL : Integrable (fun p : α × α ↦ 2 * ((u p.1 * v p.1) * (u p.2 * v p.2))) (μ.prod μ) :=
    (huv.mul_prod huv).const_mul 2
  have hR : Integrable (fun p : α × α ↦ u p.1 ^ 2 * v p.2 ^ 2 + v p.1 ^ 2 * u p.2 ^ 2)
      (μ.prod μ) := (hu_sq.mul_prod hv_sq).add (hv_sq.mul_prod hu_sq)
  have hint := integral_mono hL hR hle
  rw [integral_const_mul, integral_add (hu_sq.mul_prod hv_sq) (hv_sq.mul_prod hu_sq),
    integral_prod_mul (fun x ↦ u x * v x) (fun y ↦ u y * v y),
    integral_prod_mul (fun x ↦ u x ^ 2) (fun y ↦ v y ^ 2),
    integral_prod_mul (fun x ↦ v x ^ 2) (fun y ↦ u y ^ 2)] at hint
  nlinarith

private lemma IsAbstractMean.complementaryMean_le_max {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : complementaryMean M x y ≤ max x y := by
  by_cases hx0 : x = 0
  · subst hx0; simp [complementaryMean_def, le_max_of_le_right hy]
  by_cases hy0 : y = 0
  · subst hy0; simp [complementaryMean_def, le_max_of_le_left hx]
  exact (hM.toPosAbstractMean.complementary.internality
    (lt_of_le_of_ne hx (Ne.symm hx0)) (lt_of_le_of_ne hy (Ne.symm hy0))).2

private lemma integral_cde_measure_core {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {M : ℝ → ℝ → ℝ} {f g : α → ℝ}
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) (hg_sq : Integrable (fun x ↦ g x ^ 2) μ)
    (hM_meas : AEStronglyMeasurable (fun x ↦ M (f x) (g x)) μ)
    (hM_bound : ∀ᵐ x ∂μ, 0 ≤ M (f x) (g x) ∧ M (f x) (g x) ≤ max (f x) (g x))
    (hC_bound : ∀ᵐ x ∂μ, 0 ≤ complementaryMean M (f x) (g x) ∧
      complementaryMean M (f x) (g x) ≤ max (f x) (g x))
    (hMC_eq : (fun x ↦ M (f x) (g x) * complementaryMean M (f x) (g x)) =ᵐ[μ]
      (fun x ↦ f x * g x))
    (h2 : ∀ᵐ p : α × α ∂μ.prod μ,
      M (f p.1) (g p.1) ^ 2 * complementaryMean M (f p.2) (g p.2) ^ 2 +
          complementaryMean M (f p.1) (g p.1) ^ 2 * M (f p.2) (g p.2) ^ 2 ≤
        f p.1 ^ 2 * g p.2 ^ 2 + g p.1 ^ 2 * f p.2 ^ 2) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤
      (∫ x, M (f x) (g x) ^ 2 ∂μ) * (∫ x, complementaryMean M (f x) (g x) ^ 2 ∂μ) ∧
    (∫ x, M (f x) (g x) ^ 2 ∂μ) * (∫ x, complementaryMean M (f x) (g x) ^ 2 ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hsum_sq : Integrable (fun x ↦ f x ^ 2 + g x ^ 2) μ := hf_sq.add hg_sq
  have hf_meas : AEStronglyMeasurable f μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf_sq.aestronglyMeasurable).congr
      (hf_nn.mono fun x hx ↦ Real.sqrt_sq hx)
  have hg_meas : AEStronglyMeasurable g μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hg_sq.aestronglyMeasurable).congr
      (hg_nn.mono fun x hx ↦ Real.sqrt_sq hx)
  have hfg_int : Integrable (fun x ↦ f x * g x) μ := by
    refine hsum_sq.mono' (hf_meas.mul hg_meas) ?_
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hfx hgx)]
    nlinarith [sq_nonneg (f x - g x)]
  have hM_sq : Integrable (fun x ↦ M (f x) (g x) ^ 2) μ := by
    refine hsum_sq.mono' (hM_meas.pow 2) ?_
    filter_upwards [hM_bound] with x ⟨hnn, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : M (f x) (g x) ^ 2 ≤ max (f x) (g x) ^ 2 := by nlinarith
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h] at hsq; nlinarith [sq_nonneg (f x)]
    · rw [max_eq_left h] at hsq; nlinarith [sq_nonneg (g x)]
  have hC_meas : AEStronglyMeasurable (fun x ↦ complementaryMean M (f x) (g x)) μ := by
    have hfun : (fun x ↦ complementaryMean M (f x) (g x)) =
        fun x ↦ f x * g x / M (f x) (g x) := funext fun x ↦ complementaryMean_def M (f x) (g x)
    rw [hfun]
    exact (hf_meas.mul hg_meas).div₀ hM_meas
  have hC_sq : Integrable (fun x ↦ complementaryMean M (f x) (g x) ^ 2) μ := by
    refine hsum_sq.mono' (hC_meas.pow 2) ?_
    filter_upwards [hC_bound] with x ⟨hnn, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : complementaryMean M (f x) (g x) ^ 2 ≤ max (f x) (g x) ^ 2 := by nlinarith
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h] at hsq; nlinarith [sq_nonneg (f x)]
    · rw [max_eq_left h] at hsq; nlinarith [sq_nonneg (g x)]
  constructor
  · have hMC_int : Integrable (fun x ↦ M (f x) (g x) * complementaryMean M (f x) (g x)) μ :=
      hfg_int.congr hMC_eq.symm
    have hcs := integral_cauchy_bunyakovskii_measure hM_sq hC_sq hMC_int
    rwa [integral_congr_ae hMC_eq] at hcs
  · have hL : Integrable (fun p : α × α ↦
        M (f p.1) (g p.1) ^ 2 * complementaryMean M (f p.2) (g p.2) ^ 2 +
          complementaryMean M (f p.1) (g p.1) ^ 2 * M (f p.2) (g p.2) ^ 2) (μ.prod μ) :=
      (hM_sq.mul_prod hC_sq).add (hC_sq.mul_prod hM_sq)
    have hR : Integrable (fun p : α × α ↦
        f p.1 ^ 2 * g p.2 ^ 2 + g p.1 ^ 2 * f p.2 ^ 2) (μ.prod μ) :=
      (hf_sq.mul_prod hg_sq).add (hg_sq.mul_prod hf_sq)
    have hint := integral_mono_ae hL hR h2
    rw [integral_add (hM_sq.mul_prod hC_sq) (hC_sq.mul_prod hM_sq),
      integral_add (hf_sq.mul_prod hg_sq) (hg_sq.mul_prod hf_sq),
      integral_prod_mul (fun x ↦ M (f x) (g x) ^ 2) (fun y ↦ complementaryMean M (f y) (g y) ^ 2),
      integral_prod_mul (fun x ↦ complementaryMean M (f x) (g x) ^ 2) (fun y ↦ M (f y) (g y) ^ 2),
      integral_prod_mul (fun x ↦ f x ^ 2) (fun y ↦ g y ^ 2),
      integral_prod_mul (fun x ↦ g x ^ 2) (fun y ↦ f y ^ 2)] at hint
    linarith

private lemma aestronglyMeasurable_of_sq_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) :
    AEStronglyMeasurable f μ := by
  have hsqrt : AEStronglyMeasurable (fun x ↦ Real.sqrt (f x ^ 2)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf_sq.aestronglyMeasurable
  exact hsqrt.congr (hf_nn.mono fun x hx ↦ Real.sqrt_sq hx)

private lemma IsPosAbstractMean.continuousOn_one_right {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) :
    ContinuousOn (fun t : ℝ ↦ M 1 t) (Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  have hs_pos : 0 < s := hs
  have hM_bound : ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → M 1 v - M 1 u ≤ (M 1 u / u) * (v - u) := by
    intro u v hu huv
    have hv : 0 < v := lt_of_lt_of_le hu huv
    have hdiv : 1 ≤ v / u := (one_le_div hu).mpr huv
    have hhom : (v / u) * M 1 u = M (v / u) v := by
      rw [← hM.homogeneous (div_pos hv hu) zero_lt_one hu, mul_one, div_mul_cancel₀ _ hu.ne']
    have hle : M 1 v ≤ (v / u) * M 1 u := by
      rw [hhom]; exact hM.mono_left zero_lt_one hdiv hv
    have hrew : (v / u) * M 1 u - M 1 u = (M 1 u / u) * (v - u) := by field_simp [hu.ne']
    linarith
  let L : ℝ := M 1 (2 * s) / (s / 2)
  have hL_pos : 0 < L := div_pos (hM.pos zero_lt_one (by linarith)) (by linarith)
  refine ⟨min (s / 2) (ε / L), lt_min (by linarith) (div_pos hε hL_pos), fun t ht hdist ↦ ?_⟩
  have ht_pos : 0 < t := ht
  rw [Real.dist_eq] at hdist ⊢
  have hts : |t - s| < s / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hte : |t - s| < ε / L := lt_of_lt_of_le hdist (min_le_right _ _)
  have ht_lo : s / 2 < t := by linarith [(abs_lt.mp hts).1]
  have ht_hi : t < 2 * s := by linarith [(abs_lt.mp hts).2]
  rcases le_total s t with hst | hts'
  · have hnn : 0 ≤ M 1 t - M 1 s := sub_nonneg.mpr (hM.mono_right zero_lt_one hs_pos hst)
    have h1 := hM_bound hs_pos hst
    have h2 : M 1 s / s ≤ L :=
      div_le_div₀ (hM.pos zero_lt_one (by linarith)).le
        (hM.mono_right zero_lt_one hs_pos (by linarith)) (by linarith) (by linarith)
    rw [abs_of_nonneg hnn]
    calc M 1 t - M 1 s ≤ (M 1 s / s) * (t - s) := h1
      _ ≤ L * (t - s) := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hst)
      _ ≤ L * |t - s| := mul_le_mul_of_nonneg_left (le_abs_self _) hL_pos.le
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hte hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  · have hnn : 0 ≤ M 1 s - M 1 t := sub_nonneg.mpr (hM.mono_right zero_lt_one ht_pos hts')
    have h1 := hM_bound ht_pos hts'
    have h2 : M 1 t / t ≤ L :=
      div_le_div₀ (hM.pos zero_lt_one (by linarith)).le
        (hM.mono_right zero_lt_one ht_pos ht_hi.le) (by linarith) ht_lo.le
    rw [← abs_neg, neg_sub, abs_of_nonneg hnn]
    calc M 1 s - M 1 t ≤ (M 1 t / t) * (s - t) := h1
      _ ≤ L * (s - t) := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hts')
      _ ≤ L * |t - s| := by
        rw [← abs_neg, neg_sub]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hL_pos.le
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hte hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'

private lemma IsPosAbstractMean.continuous_exp_comp {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) :
    Continuous (fun p : ℝ × ℝ ↦ M (Real.exp p.1) (Real.exp p.2)) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.exp p.1 * M 1 (Real.exp (p.2 - p.1))) := by
    refine (Real.continuous_exp.comp continuous_fst).mul ?_
    exact hM.continuousOn_one_right.comp_continuous
      (Real.continuous_exp.comp (continuous_snd.sub continuous_fst))
      fun p ↦ Real.exp_pos _
  refine h1.congr fun p ↦ ?_
  rw [← hM.homogeneous (Real.exp_pos p.1) zero_lt_one (Real.exp_pos (p.2 - p.1)),
    mul_one, ← Real.exp_add, add_sub_cancel]

private lemma IsPosAbstractMean.aestronglyMeasurable_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) {f g : α → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) (hg_sq : Integrable (fun x ↦ g x ^ 2) μ) :
    AEStronglyMeasurable (fun x ↦ M (f x) (g x)) μ := by
  have hfm := aestronglyMeasurable_of_sq_nonneg (hf_pos.mono fun _ h ↦ h.le) hf_sq
  have hgm := aestronglyMeasurable_of_sq_nonneg (hg_pos.mono fun _ h ↦ h.le) hg_sq
  have hlog_m :
      Measurable (fun p : ℝ × ℝ ↦ M (Real.exp (Real.log p.1)) (Real.exp (Real.log p.2))) :=
    hM.continuous_exp_comp.measurable.comp
      ((Real.measurable_log.comp measurable_fst).prodMk (Real.measurable_log.comp measurable_snd))
  have hcomp : AEStronglyMeasurable
      (fun x ↦ M (Real.exp (Real.log (f x))) (Real.exp (Real.log (g x)))) μ :=
    (hlog_m.comp_aemeasurable (hfm.aemeasurable.prodMk hgm.aemeasurable)).aestronglyMeasurable
  exact hcomp.congr (by
    filter_upwards [hf_pos, hg_pos] with x hfx hgx
    rw [Real.exp_log hfx, Real.exp_log hgx])

private lemma IsAbstractMean.aestronglyMeasurable_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M) {f g : α → ℝ}
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) (hg_sq : Integrable (fun x ↦ g x ^ 2) μ) :
    AEStronglyMeasurable (fun x ↦ M (f x) (g x)) μ := by
  have hfm := aestronglyMeasurable_of_sq_nonneg hf_nn hf_sq
  have hgm := aestronglyMeasurable_of_sq_nonneg hg_nn hg_sq
  let M' : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.1 ∧ 0 < p.2 then M (Real.exp (Real.log p.1)) (Real.exp (Real.log p.2))
    else if 0 < p.1 then p.1 * M 1 0
    else if 0 < p.2 then p.2 * M 0 1
    else 0
  have hM'_meas : Measurable M' := by
    have hpos : Measurable (fun p : ℝ × ℝ ↦
        M (Real.exp (Real.log p.1)) (Real.exp (Real.log p.2))) :=
      hM.toPosAbstractMean.continuous_exp_comp.measurable.comp
        ((Real.measurable_log.comp measurable_fst).prodMk
          (Real.measurable_log.comp measurable_snd))
    refine Measurable.ite ((measurableSet_Ioi.preimage measurable_fst).inter
        (measurableSet_Ioi.preimage measurable_snd)) hpos ?_
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst)
      (measurable_fst.mul measurable_const) ?_
    exact Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
      (measurable_snd.mul measurable_const) measurable_const
  have hcomp : AEStronglyMeasurable (fun x ↦ M' (f x, g x)) μ :=
    (hM'_meas.comp_aemeasurable (hfm.aemeasurable.prodMk hgm.aemeasurable)).aestronglyMeasurable
  refine hcomp.congr ?_
  filter_upwards [hf_nn, hg_nn] with x hfx hgx
  dsimp only [M']
  rcases eq_or_lt_of_le hfx with hfx0 | hfxp
  · rcases eq_or_lt_of_le hgx with hgx0 | hgxp
    · rw [← hfx0, ← hgx0]
      simp [hM.unbiased le_rfl]
    · rw [← hfx0]
      have h0 : ¬ (0 < (0 : ℝ)) := lt_irrefl 0
      simp only [h0, false_and, ↓reduceIte, hgxp]
      rw [← hM.homogeneous hgxp.le le_rfl zero_le_one, mul_zero, mul_one]
  · rcases eq_or_lt_of_le hgx with hgx0 | hgxp
    · rw [← hgx0]
      have h0 : ¬ (0 < (0 : ℝ)) := lt_irrefl 0
      simp only [h0, and_false, ↓reduceIte, hfxp]
      rw [← hM.homogeneous hfxp.le zero_le_one le_rfl, mul_one, mul_zero]
    · simp only [hfxp, hgxp, and_self, ↓reduceIte, Real.exp_log hfxp, Real.exp_log hgxp]

/-- General-measure integral CDE refinement for an abstract mean on $[0, \infty)^2$. -/
theorem integral_cde_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M) {f g : α → ℝ}
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) (hg_sq : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤
      (∫ x, M (f x) (g x) ^ 2 ∂μ) * (∫ x, complementaryMean M (f x) (g x) ^ 2 ∂μ) ∧
    (∫ x, M (f x) (g x) ^ 2 ∂μ) * (∫ x, complementaryMean M (f x) (g x) ^ 2 ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) :=
  integral_cde_measure_core hf_nn hg_nn hf_sq hg_sq
    (hM.aestronglyMeasurable_comp hf_nn hg_nn hf_sq hg_sq)
    (by filter_upwards [hf_nn, hg_nn] with x hfx hgx
        exact ⟨hM.nonneg hfx hgx, (hM.internality hfx hgx).2⟩)
    (by filter_upwards [hf_nn, hg_nn] with x hfx hgx
        exact ⟨hM.complementaryMean_nonneg hfx hgx, hM.complementaryMean_le_max hfx hgx⟩)
    (by filter_upwards [hf_nn, hg_nn] with x hfx hgx
        exact hM.mul_complementaryMean hfx hgx)
    (by filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_nn,
          Measure.quasiMeasurePreserving_fst.ae hg_nn,
          Measure.quasiMeasurePreserving_snd.ae hf_nn,
          Measure.quasiMeasurePreserving_snd.ae hg_nn] with p hfx1 hgx1 hfx2 hgx2
        linarith [hM.two_point_cde hfx1 hgx1 hfx2 hgx2])

/-- General-measure integral CDE refinement for a positive abstract mean on $(0, \infty)^2$. -/
theorem integral_cde_measure_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) {f g : α → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) (hg_sq : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤
      (∫ x, M (f x) (g x) ^ 2 ∂μ) * (∫ x, complementaryMean M (f x) (g x) ^ 2 ∂μ) ∧
    (∫ x, M (f x) (g x) ^ 2 ∂μ) * (∫ x, complementaryMean M (f x) (g x) ^ 2 ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) :=
  integral_cde_measure_core (hf_pos.mono fun _ h ↦ h.le) (hg_pos.mono fun _ h ↦ h.le)
    hf_sq hg_sq (hM.aestronglyMeasurable_comp hf_pos hg_pos hf_sq hg_sq)
    (by filter_upwards [hf_pos, hg_pos] with x hfx hgx
        exact ⟨(hM.pos hfx hgx).le, (hM.internality hfx hgx).2⟩)
    (by filter_upwards [hf_pos, hg_pos] with x hfx hgx
        exact ⟨(hM.complementary.pos hfx hgx).le, (hM.complementary.internality hfx hgx).2⟩)
    (by filter_upwards [hf_pos, hg_pos] with x hfx hgx
        exact hM.mul_complementaryMean hfx hgx)
    (by filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_pos,
          Measure.quasiMeasurePreserving_fst.ae hg_pos,
          Measure.quasiMeasurePreserving_snd.ae hf_pos,
          Measure.quasiMeasurePreserving_snd.ae hg_pos] with p hfx1 hgx1 hfx2 hgx2
        linarith [hM.two_point_cde hfx1 hgx1 hfx2 hgx2])

/-- Interval-integral CDE refinement for continuous nonnegative functions and an abstract mean
on $[0, \infty)^2$. -/
theorem intervalIntegral_cde {a b : ℝ} (hab : a ≤ b) {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, M (f x) (g x) ^ 2) * (∫ x in a..b, complementaryMean M (f x) (g x) ^ 2) ∧
    (∫ x in a..b, M (f x) (g x) ^ 2) * (∫ x in a..b, complementaryMean M (f x) (g x) ^ 2) ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_cde_measure hM
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hf_nn x (Ioc_subset_Icc_self hx))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg_nn x (Ioc_subset_Icc_self hx))
    ((hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

/-- Interval-integral CDE refinement for continuous strictly positive functions and a positive
abstract mean on $(0, \infty)^2$. -/
theorem intervalIntegral_cde_pos {a b : ℝ} (hab : a ≤ b) {M : ℝ → ℝ → ℝ}
    (hM : IsPosAbstractMean M) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_pos : ∀ x ∈ Icc a b, 0 < f x) (hg_pos : ∀ x ∈ Icc a b, 0 < g x) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, M (f x) (g x) ^ 2) * (∫ x in a..b, complementaryMean M (f x) (g x) ^ 2) ∧
    (∫ x in a..b, M (f x) (g x) ^ 2) * (∫ x in a..b, complementaryMean M (f x) (g x) ^ 2) ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_cde_measure_pos hM
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hf_pos x (Ioc_subset_Icc_self hx))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg_pos x (Ioc_subset_Icc_self hx))
    ((hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private lemma agm_eq_legendreK_max_min {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    iterativeMean arithMean geomMean u v =
      (Real.pi / 2) * max u v /
        TauCeti.Real.legendreK (Real.sqrt (1 - (min u v / max u v) ^ 2)) := by
  have hcomm : iterativeMean arithMean geomMean u v =
      iterativeMean arithMean geomMean (max u v) (min u v) := by
    rw [(hasIterativeMean_agm hu.le hv.le).iterativeMean_eq,
      (hasIterativeMean_agm (le_trans hu.le (le_max_left u v))
        (le_min hu.le hv.le)).iterativeMean_eq]
    rcases le_total u v with h | h
    · rw [max_eq_right h, min_eq_left h, NNReal.agm_comm]
    · rw [max_eq_left h, min_eq_right h]
  rw [hcomm]
  exact agm_eq_legendreK (lt_min hu hv) (min_le_max)

/-- Refinement of the integral Cauchy–Bunyakovskii inequality via Gauss's arithmetic–geometric
mean and the complete elliptic integral of the first kind `TauCeti.Real.legendreK`. -/
theorem intervalIntegral_cauchy_bunyakovskii_legendreK {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_pos : ∀ x ∈ Icc a b, 0 < f x) (hg_pos : ∀ x ∈ Icc a b, 0 < g x) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, (max (f x) (g x) /
        TauCeti.Real.legendreK
          (Real.sqrt (1 - (min (f x) (g x) / max (f x) (g x)) ^ 2))) ^ 2) *
      (∫ x in a..b, (min (f x) (g x)) ^ 2 *
        (TauCeti.Real.legendreK
          (Real.sqrt (1 - (min (f x) (g x) / max (f x) (g x)) ^ 2))) ^ 2) ∧
    (∫ x in a..b, (max (f x) (g x) /
        TauCeti.Real.legendreK
          (Real.sqrt (1 - (min (f x) (g x) / max (f x) (g x)) ^ 2))) ^ 2) *
      (∫ x in a..b, (min (f x) (g x)) ^ 2 *
        (TauCeti.Real.legendreK
          (Real.sqrt (1 - (min (f x) (g x) / max (f x) (g x)) ^ 2))) ^ 2) ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  let k : ℝ → ℝ := fun x ↦ Real.sqrt (1 - (min (f x) (g x) / max (f x) (g x)) ^ 2)
  have hk_lt : ∀ x ∈ Icc a b, (k x) ^ 2 < 1 := by
    intro x hx
    have hmin_pos : 0 < min (f x) (g x) := lt_min (hf_pos x hx) (hg_pos x hx)
    have hmax_pos : 0 < max (f x) (g x) := lt_of_lt_of_le (hf_pos x hx) (le_max_left _ _)
    have hrat_pos : 0 < min (f x) (g x) / max (f x) (g x) := div_pos hmin_pos hmax_pos
    have hrat_le : min (f x) (g x) / max (f x) (g x) ≤ 1 := (div_le_one hmax_pos).mpr min_le_max
    have hsub : 0 ≤ 1 - (min (f x) (g x) / max (f x) (g x)) ^ 2 := by nlinarith
    dsimp only [k]
    rw [Real.sq_sqrt hsub]
    nlinarith
  have hcde := intervalIntegral_cde_pos hab isPosAbstractMean_agm hf hg hf_pos hg_pos
  have h1 : ∫ x in a..b, iterativeMean arithMean geomMean (f x) (g x) ^ 2 =
      (Real.pi / 2) ^ 2 *
        ∫ x in a..b, (max (f x) (g x) / TauCeti.Real.legendreK (k x)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    rw [agm_eq_legendreK_max_min (hf_pos x hx) (hg_pos x hx), mul_div_assoc, mul_pow]
  have h2 : ∫ x in a..b, complementaryMean (iterativeMean arithMean geomMean) (f x) (g x) ^ 2 =
      ((Real.pi / 2) ^ 2)⁻¹ *
        ∫ x in a..b, min (f x) (g x) ^ 2 * (TauCeti.Real.legendreK (k x)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hfx := hf_pos x hx
    have hgx := hg_pos x hx
    have hmax_pos : 0 < max (f x) (g x) := lt_of_lt_of_le hfx (le_max_left _ _)
    have hfg_eq : f x * g x = min (f x) (g x) * max (f x) (g x) := by
      rcases le_total (f x) (g x) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, mul_comm]
    rw [complementaryMean_def, agm_eq_legendreK_max_min hfx hgx, hfg_eq]
    have hK_pos : 0 < TauCeti.Real.legendreK (k x) := TauCeti.Real.legendreK_pos (hk_lt x hx)
    change (min (f x) (g x) * max (f x) (g x) /
        ((Real.pi / 2) * max (f x) (g x) / TauCeti.Real.legendreK (k x))) ^ 2 =
      ((Real.pi / 2) ^ 2)⁻¹ * (min (f x) (g x) ^ 2 * TauCeti.Real.legendreK (k x) ^ 2)
    generalize TauCeti.Real.legendreK (k x) = K at hK_pos ⊢
    field_simp [hmax_pos.ne', hK_pos.ne', Real.pi_pos.ne']
  have hprod : (∫ x in a..b, iterativeMean arithMean geomMean (f x) (g x) ^ 2) *
        (∫ x in a..b, complementaryMean (iterativeMean arithMean geomMean) (f x) (g x) ^ 2) =
      (∫ x in a..b, (max (f x) (g x) / TauCeti.Real.legendreK (k x)) ^ 2) *
        (∫ x in a..b, min (f x) (g x) ^ 2 * (TauCeti.Real.legendreK (k x)) ^ 2) := by
    rw [h1, h2]
    have hpi : (Real.pi / 2) ^ 2 ≠ 0 := (sq_pos_of_pos (div_pos Real.pi_pos two_pos)).ne'
    calc (Real.pi / 2) ^ 2 *
          (∫ x in a..b, (max (f x) (g x) / TauCeti.Real.legendreK (k x)) ^ 2) *
          (((Real.pi / 2) ^ 2)⁻¹ *
            ∫ x in a..b, min (f x) (g x) ^ 2 * (TauCeti.Real.legendreK (k x)) ^ 2)
        = ((Real.pi / 2) ^ 2 * ((Real.pi / 2) ^ 2)⁻¹) *
            ((∫ x in a..b, (max (f x) (g x) / TauCeti.Real.legendreK (k x)) ^ 2) *
              (∫ x in a..b, min (f x) (g x) ^ 2 * (TauCeti.Real.legendreK (k x)) ^ 2)) := by
          ring
      _ = _ := by rw [mul_inv_cancel₀ hpi, one_mul]
  simpa only [k, hprod] using hcde

end IntegralCDE

/-! ### 4. Max/Min Refinement, Exact Difference Identity, Envelope Example, and Sign Relaxation -/

section MaxMinRefinement

private lemma max_sq_eq (u v : ℝ) :
    max u v ^ 2 = (u ^ 2 + v ^ 2 + (u + v) * |u - v|) / 2 := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma min_sq_eq (u v : ℝ) :
    min u v ^ 2 = (u ^ 2 + v ^ 2 - (u + v) * |u - v|) / 2 := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma indicator_ge_sq_sub (u v : ℝ) :
    (if v ≤ u then u ^ 2 - v ^ 2 else 0) = ((u + v) * |u - v| + (u ^ 2 - v ^ 2)) / 2 := by
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring

private lemma indicator_le_sq_sub (u v : ℝ) :
    (if u ≤ v then v ^ 2 - u ^ 2 else 0) = ((u + v) * |u - v| - (u ^ 2 - v ^ 2)) / 2 := by
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]; ring

private lemma measurableSet_Ioc_inter_le {a b : ℝ} {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    MeasurableSet (Ioc a b ∩ {x | u x ≤ v x}) := by
  have hclosed : IsClosed {x ∈ Icc a b | u x ≤ v x} := by
    have hsub : {x ∈ Icc a b | u x ≤ v x} = Icc a b ∩ (fun x ↦ u x - v x) ⁻¹' Iic 0 := by
      ext x; simp
    rw [hsub]
    exact (hu.sub hv).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have heq : Ioc a b ∩ {x | u x ≤ v x} = Ioc a b ∩ {x ∈ Icc a b | u x ≤ v x} := by
    ext x
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Ioc_subset_Icc_self h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact measurableSet_Ioc.inter hclosed.measurableSet

private lemma integral_max_min_diff_eq_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) (hg_sq : Integrable (fun x ↦ g x ^ 2) μ)
    (hD_meas : AEStronglyMeasurable (fun x ↦ (f x + g x) * |f x - g x|) μ)
    {s₁ s₂ : Set α} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (h₁ : ∀ᵐ x ∂μ, s₁.indicator (fun x ↦ f x ^ 2 - g x ^ 2) x =
      ((f x + g x) * |f x - g x| + (f x ^ 2 - g x ^ 2)) / 2)
    (h₂ : ∀ᵐ x ∂μ, s₂.indicator (fun x ↦ g x ^ 2 - f x ^ 2) x =
      ((f x + g x) * |f x - g x| - (f x ^ 2 - g x ^ 2)) / 2) :
    (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) -
      (∫ x, max (f x) (g x) ^ 2 ∂μ) * (∫ x, min (f x) (g x) ^ 2 ∂μ) =
      (∫ x in s₁, (f x ^ 2 - g x ^ 2) ∂μ) * (∫ x in s₂, (g x ^ 2 - f x ^ 2) ∂μ) := by
  have hsum_sq : Integrable (fun x ↦ f x ^ 2 + g x ^ 2) μ := hf_sq.add hg_sq
  have hsub_sq : Integrable (fun x ↦ f x ^ 2 - g x ^ 2) μ := hf_sq.sub hg_sq
  have hD_int : Integrable (fun x ↦ (f x + g x) * |f x - g x|) μ := by
    refine hsum_sq.mono' hD_meas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, ← abs_mul,
      show (f x + g x) * (f x - g x) = f x ^ 2 - g x ^ 2 by ring]
    exact abs_sub_le_iff.mpr ⟨by linarith [sq_nonneg (g x)], by linarith [sq_nonneg (f x)]⟩
  have hmax_eq : ∫ x, max (f x) (g x) ^ 2 ∂μ =
      ((∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) + ∫ x, (f x + g x) * |f x - g x| ∂μ) / 2 := by
    have hfun : (fun x ↦ max (f x) (g x) ^ 2) =
        fun x ↦ (f x ^ 2 + g x ^ 2 + (f x + g x) * |f x - g x|) / 2 :=
      funext fun x ↦ max_sq_eq (f x) (g x)
    rw [hfun, integral_div, integral_add hsum_sq hD_int, integral_add hf_sq hg_sq]
  have hmin_eq : ∫ x, min (f x) (g x) ^ 2 ∂μ =
      ((∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) - ∫ x, (f x + g x) * |f x - g x| ∂μ) / 2 := by
    have hfun : (fun x ↦ min (f x) (g x) ^ 2) =
        fun x ↦ (f x ^ 2 + g x ^ 2 - (f x + g x) * |f x - g x|) / 2 :=
      funext fun x ↦ min_sq_eq (f x) (g x)
    rw [hfun, integral_div, integral_sub hsum_sq hD_int, integral_add hf_sq hg_sq]
  have hs₁_eq : ∫ x in s₁, (f x ^ 2 - g x ^ 2) ∂μ =
      ((∫ x, (f x + g x) * |f x - g x| ∂μ) + ((∫ x, f x ^ 2 ∂μ) - ∫ x, g x ^ 2 ∂μ)) / 2 := by
    rw [← integral_indicator hs₁, integral_congr_ae h₁, integral_div,
      integral_add hD_int hsub_sq, integral_sub hf_sq hg_sq]
  have hs₂_eq : ∫ x in s₂, (g x ^ 2 - f x ^ 2) ∂μ =
      ((∫ x, (f x + g x) * |f x - g x| ∂μ) - ((∫ x, f x ^ 2 ∂μ) - ∫ x, g x ^ 2 ∂μ)) / 2 := by
    rw [← integral_indicator hs₂, integral_congr_ae h₂, integral_div,
      integral_sub hD_int hsub_sq, integral_sub hf_sq hg_sq]
  rw [hmax_eq, hmin_eq, hs₁_eq, hs₂_eq]
  ring

/-- Exact algebraic difference identity for the max/min Cauchy–Bunyakovskii refinement on a
general measure space without sign restrictions. -/
theorem integral_max_min_diff_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) (hg_sq : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) -
      (∫ x, max (f x) (g x) ^ 2 ∂μ) * (∫ x, min (f x) (g x) ^ 2 ∂μ) =
      (∫ x in {x | g x ≤ f x}, (f x ^ 2 - g x ^ 2) ∂μ) *
      (∫ x in {x | f x ≤ g x}, (g x ^ 2 - f x ^ 2) ∂μ) := by
  have hD_meas : AEStronglyMeasurable (fun x ↦ (f x + g x) * |f x - g x|) μ :=
    ((hf_meas.add hg_meas).mul
      (continuous_abs.measurable.comp (hf_meas.sub hg_meas))).aestronglyMeasurable
  exact integral_max_min_diff_eq_aux hf_sq hg_sq hD_meas
    (measurableSet_le hg_meas hf_meas) (measurableSet_le hf_meas hg_meas)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, indicator_ge_sq_sub])
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, indicator_le_sq_sub])

/-- Exact algebraic difference identity for the interval-integral max/min Cauchy–Bunyakovskii
refinement for arbitrary continuous functions of any sign. -/
theorem intervalIntegral_max_min_diff_eq {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) -
      (∫ x in a..b, max (f x) (g x) ^ 2) * (∫ x in a..b, min (f x) (g x) ^ 2) =
      (∫ x in Ioc a b ∩ {x | g x ≤ f x}, (f x ^ 2 - g x ^ 2)) *
      (∫ x in Ioc a b ∩ {x | f x ≤ g x}, (g x ^ 2 - f x ^ 2)) := by
  simp only [intervalIntegral.integral_of_le hab]
  set s₁ : Set ℝ := Ioc a b ∩ {x | g x ≤ f x}
  set s₂ : Set ℝ := Ioc a b ∩ {x | f x ≤ g x}
  have hs₁ : MeasurableSet s₁ := measurableSet_Ioc_inter_le hg hf
  have hs₂ : MeasurableSet s₂ := measurableSet_Ioc_inter_le hf hg
  have hD_cont : ContinuousOn (fun x ↦ (f x + g x) * |f x - g x|) (Icc a b) :=
    (hf.add hg).mul (hf.sub hg).abs
  have haux := integral_max_min_diff_eq_aux (μ := volume.restrict (Ioc a b))
    ((hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hD_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    hs₁ hs₂
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
      simp only [Set.indicator_apply, s₁, Set.mem_inter_iff, Set.mem_ofPred_eq, hx, true_and,
        indicator_ge_sq_sub])
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
      simp only [Set.indicator_apply, s₂, Set.mem_inter_iff, Set.mem_ofPred_eq, hx, true_and,
        indicator_le_sq_sub])
  have hr₁ : (volume.restrict (Ioc a b)).restrict s₁ = volume.restrict s₁ := by
    rw [Measure.restrict_restrict hs₁, Set.inter_eq_left.mpr Set.inter_subset_left]
  have hr₂ : (volume.restrict (Ioc a b)).restrict s₂ = volume.restrict s₂ := by
    rw [Measure.restrict_restrict hs₂, Set.inter_eq_left.mpr Set.inter_subset_left]
  simpa only [hr₁, hr₂] using haux

private lemma intervalIntegral_sq_le_max_min {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, max (f x) (g x) ^ 2) * (∫ x in a..b, min (f x) (g x) ^ 2) := by
  simp only [intervalIntegral.integral_of_le hab]
  have hmul : (fun x ↦ max (f x) (g x) * min (f x) (g x)) = fun x ↦ f x * g x := by
    ext x
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · rw [max_eq_left h, min_eq_right h]
  have hmax : ContinuousOn (fun x ↦ max (f x) (g x)) (Icc a b) := hf.sup hg
  have hmin : ContinuousOn (fun x ↦ min (f x) (g x)) (Icc a b) := hf.inf hg
  have hcs := integral_cauchy_bunyakovskii_measure
    (μ := volume.restrict (Ioc a b))
    ((hmax.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hmin.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hmax.mul hmin).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rwa [hmul] at hcs

/-- Artyushin's sign-relaxation criterion for the max/min Cauchy–Bunyakovskii refinement: it
suffices that $f(x) + g(x) \ge 0$ on $[a, b]$. -/
theorem intervalIntegral_max_min_of_add_nonneg {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hadd : ∀ x ∈ Icc a b, 0 ≤ f x + g x) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, max (f x) (g x) ^ 2) * (∫ x in a..b, min (f x) (g x) ^ 2) ∧
    (∫ x in a..b, max (f x) (g x) ^ 2) * (∫ x in a..b, min (f x) (g x) ^ 2) ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  refine ⟨intervalIntegral_sq_le_max_min hab hf hg, ?_⟩
  have hdiff := intervalIntegral_max_min_diff_eq hab hf hg
  have h1 : 0 ≤ ∫ x in Ioc a b ∩ {x | g x ≤ f x}, (f x ^ 2 - g x ^ 2) := by
    refine setIntegral_nonneg (measurableSet_Ioc_inter_le hg hf) fun x hx ↦ ?_
    have hsum : 0 ≤ f x + g x := hadd x (Ioc_subset_Icc_self hx.1)
    have hsub : 0 ≤ f x - g x := sub_nonneg.mpr hx.2
    nlinarith
  have h2 : 0 ≤ ∫ x in Ioc a b ∩ {x | f x ≤ g x}, (g x ^ 2 - f x ^ 2) := by
    refine setIntegral_nonneg (measurableSet_Ioc_inter_le hf hg) fun x hx ↦ ?_
    have hsum : 0 ≤ f x + g x := hadd x (Ioc_subset_Icc_self hx.1)
    have hsub : 0 ≤ g x - f x := sub_nonneg.mpr hx.2
    nlinarith
  linarith [mul_nonneg h1 h2]

/-- Max/min refinement of the integral Cauchy–Bunyakovskii inequality for continuous nonnegative
functions on $[a, b]$. -/
theorem intervalIntegral_max_min {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, max (f x) (g x) ^ 2) * (∫ x in a..b, min (f x) (g x) ^ 2) ∧
    (∫ x in a..b, max (f x) (g x) ^ 2) * (∫ x in a..b, min (f x) (g x) ^ 2) ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) :=
  intervalIntegral_max_min_of_add_nonneg hab hf hg fun x hx ↦ add_nonneg (hf_nn x hx) (hg_nn x hx)

/-- Under the opposite sign condition $f(x) + g(x) \le 0$ on $[a, b]$, the max/min
Cauchy–Bunyakovskii chain still holds in the same direction (it does not reverse). -/
theorem intervalIntegral_max_min_of_add_nonpos {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hadd : ∀ x ∈ Icc a b, f x + g x ≤ 0) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, max (f x) (g x) ^ 2) * (∫ x in a..b, min (f x) (g x) ^ 2) ∧
    (∫ x in a..b, max (f x) (g x) ^ 2) * (∫ x in a..b, min (f x) (g x) ^ 2) ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have hneg := intervalIntegral_max_min_of_add_nonneg hab (f := fun x ↦ -f x) (g := fun x ↦ -g x)
    hf.neg hg.neg fun x hx ↦ by linarith [hadd x hx]
  have h1 : (fun x ↦ (-f x) * (-g x)) = fun x ↦ f x * g x := funext fun x ↦ by ring
  have h2 : (fun x ↦ max (-f x) (-g x) ^ 2) = fun x ↦ min (f x) (g x) ^ 2 := by
    ext x; rw [max_neg_neg, neg_sq]
  have h3 : (fun x ↦ min (-f x) (-g x) ^ 2) = fun x ↦ max (f x) (g x) ^ 2 := by
    ext x; rw [min_neg_neg, neg_sq]
  have h4 : (fun x ↦ (-f x) ^ 2) = fun x ↦ f x ^ 2 := funext fun x ↦ neg_sq (f x)
  have h5 : (fun x ↦ (-g x) ^ 2) = fun x ↦ g x ^ 2 := funext fun x ↦ neg_sq (g x)
  simp only [h1, h2, h3, h4, h5] at hneg
  exact ⟨by linarith [hneg.1], by linarith [hneg.2]⟩

private lemma integral_sq_eq (c d : ℝ) :
    ∫ x in c..d, x ^ 2 = (d ^ 3 - c ^ 3) / 3 := by
  have hd : ∀ x ∈ uIcc c d, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
    have h0 := (hasDerivAt_pow 3 x).div_const 3
    convert h0 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_pow 2).intervalIntegrable c d)]
  ring

private lemma integral_one_sub_sq_eq (c d : ℝ) :
    ∫ x in c..d, (1 - x) ^ 2 = ((1 - c) ^ 3 - (1 - d) ^ 3) / 3 := by
  have hd : ∀ x ∈ uIcc c d, HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ 3 / 3)) ((1 - x) ^ 2) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have h2 := ((h1.pow 3).div_const 3).neg
      convert h2 using 1; ring
  have hcont : Continuous (fun x : ℝ ↦ (1 - x) ^ 2) :=
    (continuous_const.sub continuous_id).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable c d)]
  ring

/-- The envelope ("конвертик") example $f(x) = x$, $g(x) = 1 - x$ on $[0, 1]$, showing that all
three quantities in the max/min Cauchy–Bunyakovskii refinement are strictly separated:
$1/36 < 7/144 < 1/9$. -/
theorem envelope_example :
    (∫ x in (0 : ℝ)..1, x * (1 - x)) ^ 2 = 1 / 36 ∧
    (∫ x in (0 : ℝ)..1, max x (1 - x) ^ 2) * (∫ x in (0 : ℝ)..1, min x (1 - x) ^ 2) = 7 / 144 ∧
    (∫ x in (0 : ℝ)..1, x ^ 2) * (∫ x in (0 : ℝ)..1, (1 - x) ^ 2) = 1 / 9 ∧
    (1 / 36 : ℝ) < 7 / 144 ∧ (7 / 144 : ℝ) < 1 / 9 := by
  have hfg : ∫ x in (0 : ℝ)..1, x * (1 - x) = 1 / 6 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3) (x * (1 - x)) x := fun x _ ↦ by
      have h0 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)
      convert h0 using 1; ring
    have hcont : Continuous (fun x : ℝ ↦ x * (1 - x)) :=
      continuous_id.mul (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    norm_num
  have hmax : ∫ x in (0 : ℝ)..1, max x (1 - x) ^ 2 = 7 / 12 := by
    have hcont : Continuous (fun x : ℝ ↦ max x (1 - x) ^ 2) :=
      (continuous_id.max (continuous_const.sub continuous_id)).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
    have hleft :
        ∫ x in (0 : ℝ)..(1 / 2), max x (1 - x) ^ 2 = ∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
        rw [max_eq_right (by linarith [hx.2])]
    have hright : ∫ x in (1 / 2 : ℝ)..1, max x (1 - x) ^ 2 = ∫ x in (1 / 2 : ℝ)..1, x ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
        rw [max_eq_left (by linarith [hx.1])]
    rw [hleft, hright, integral_one_sub_sq_eq, integral_sq_eq]
    norm_num
  have hmin : ∫ x in (0 : ℝ)..1, min x (1 - x) ^ 2 = 1 / 12 := by
    have hcont : Continuous (fun x : ℝ ↦ min x (1 - x) ^ 2) :=
      (continuous_id.min (continuous_const.sub continuous_id)).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
    have hleft : ∫ x in (0 : ℝ)..(1 / 2), min x (1 - x) ^ 2 = ∫ x in (0 : ℝ)..(1 / 2), x ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
        rw [min_eq_left (by linarith [hx.2])]
    have hright : ∫ x in (1 / 2 : ℝ)..1, min x (1 - x) ^ 2 = ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
        rw [min_eq_right (by linarith [hx.1])]
    rw [hleft, hright, integral_sq_eq, integral_one_sub_sq_eq]
    norm_num
  have hf2 : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by rw [integral_sq_eq]; norm_num
  have hg2 : ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 = 1 / 3 := by rw [integral_one_sub_sq_eq]; norm_num
  refine ⟨by rw [hfg]; norm_num, by rw [hmax, hmin]; norm_num, by rw [hf2, hg2]; norm_num,
    by norm_num, by norm_num⟩

/-- Counterexample refuting the reversal remark for $f + g \le 0$: the continuous functions
$f(x) = -x$ and $g(x) = -(1 - x)$ on $[0, 1]$ satisfy $f(x) + g(x) = -1 \le 0$, yet yield the
strict forward inequalities $1/36 < 7/144 < 1/9$. -/
theorem intervalIntegral_max_min_add_nonpos_counterexample :
    ContinuousOn (fun x : ℝ ↦ -x) (Icc 0 1) ∧
    ContinuousOn (fun x : ℝ ↦ -(1 - x)) (Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (-x) + -(1 - x) ≤ 0) ∧
    (∫ x in (0 : ℝ)..1, (-x) * -(1 - x)) ^ 2 = 1 / 36 ∧
    (∫ x in (0 : ℝ)..1, max (-x) (-(1 - x)) ^ 2) *
      (∫ x in (0 : ℝ)..1, min (-x) (-(1 - x)) ^ 2) = 7 / 144 ∧
    (∫ x in (0 : ℝ)..1, (-x) ^ 2) * (∫ x in (0 : ℝ)..1, (-(1 - x)) ^ 2) = 1 / 9 ∧
    (∫ x in (0 : ℝ)..1, (-x) * -(1 - x)) ^ 2 <
      (∫ x in (0 : ℝ)..1, max (-x) (-(1 - x)) ^ 2) *
        (∫ x in (0 : ℝ)..1, min (-x) (-(1 - x)) ^ 2) ∧
    (∫ x in (0 : ℝ)..1, max (-x) (-(1 - x)) ^ 2) *
      (∫ x in (0 : ℝ)..1, min (-x) (-(1 - x)) ^ 2) <
      (∫ x in (0 : ℝ)..1, (-x) ^ 2) * (∫ x in (0 : ℝ)..1, (-(1 - x)) ^ 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := envelope_example
  have heq1 : (fun x : ℝ ↦ (-x) * -(1 - x)) = fun x : ℝ ↦ x * (1 - x) := funext fun x ↦ by ring
  have heq2 : (fun x : ℝ ↦ max (-x) (-(1 - x)) ^ 2) = fun x : ℝ ↦ min x (1 - x) ^ 2 := by
    ext x; rw [max_neg_neg, neg_sq]
  have heq3 : (fun x : ℝ ↦ min (-x) (-(1 - x)) ^ 2) = fun x : ℝ ↦ max x (1 - x) ^ 2 := by
    ext x; rw [min_neg_neg, neg_sq]
  have heq4 : (fun x : ℝ ↦ (-x) ^ 2) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦ neg_sq x
  have heq5 : (fun x : ℝ ↦ (-(1 - x)) ^ 2) = fun x : ℝ ↦ (1 - x) ^ 2 :=
    funext fun x ↦ neg_sq (1 - x)
  have hmid : (∫ x in (0 : ℝ)..1, max (-x) (-(1 - x)) ^ 2) *
      (∫ x in (0 : ℝ)..1, min (-x) (-(1 - x)) ^ 2) = 7 / 144 := by
    rw [heq2, heq3, mul_comm, h2]
  have hleft : (∫ x in (0 : ℝ)..1, (-x) * -(1 - x)) ^ 2 = 1 / 36 := by rw [heq1, h1]
  have hright : (∫ x in (0 : ℝ)..1, (-x) ^ 2) * (∫ x in (0 : ℝ)..1, (-(1 - x)) ^ 2) = 1 / 9 := by
    rw [heq4, heq5, h3]
  exact ⟨continuous_neg.continuousOn, (continuous_const.sub continuous_id).neg.continuousOn,
    fun x _ ↦ by linarith, hleft, hmid, hright, by rw [hleft, hmid]; exact h4,
    by rw [hmid, hright]; exact h5⟩

end MaxMinRefinement

end Papers.arxiv_2203_14344
