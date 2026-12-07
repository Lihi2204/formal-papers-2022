module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary M. Pisano, "Conjugate Bayesian
   analysis of compound-symmetric Gaussian models", arXiv:2212.13612 (v2),
   https://arxiv.org/abs/2212.13612. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13612.Defs

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Known-Mean Gaussian Likelihood Factorizations for Compound-Symmetric Models

Formalizes the known-mean Gaussian likelihood factorizations for compound-symmetric precision and
variance-covariance matrices from `arXiv:2212.13612v2` (Section 2), proved under standard Lean
axioms. The conjugate prior theorems themselves are formalized in `KnownMeanPriors.lean`.

## Main declarations

* `csPrecLikelihood_eq_prod_multivariateGaussianPDFReal`: product of centered multivariate Gaussian
  densities with precision parameterization equals `csPrecLikelihood`.
* `csCovLikelihood_eq_prod_multivariateGaussianPDFReal`: product of centered multivariate Gaussian
  densities with covariance parameterization equals `csCovLikelihood`.
* `csPrecLikelihood_eq_csCovLikelihood`: equivalence of `csPrecLikelihood` and `csCovLikelihood`
  under `csHalfPrecToCov`.

## Source correspondence

* `main.tex` (`arXiv:2212.13612v2`):
  * Section 2.1 (Theorem 2.1): `csPrecLikelihood_eq_prod_multivariateGaussianPDFReal`.
  * Section 2.2 (Theorem 2.2): `csCovLikelihood_eq_prod_multivariateGaussianPDFReal`,
    `csPrecLikelihood_eq_csCovLikelihood`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2212_13612

/-! ### 1. Gaussian Likelihood Factorizations -/

section LikelihoodIdentities

private lemma two_le_cast_real {d : ℕ} (hd : 2 ≤ d) : (2 : ℝ) ≤ (d : ℝ) :=
  Nat.ofNat_le_cast.mpr hd

private lemma d_pos_real {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) := by
  have := two_le_cast_real hd
  linarith

private lemma d_sub_one_pos_real {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have := two_le_cast_real hd
  linarith

private lemma sum_inner_toEuclideanLin_compoundSymmetric {n d : ℕ} (a b : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, ⟪x i, (Matrix.compoundSymmetric a b).toEuclideanLin (x i)⟫ =
      a * (sampleScatter x).trace +
        b * (onesDotMulVecOne (sampleScatter x) - (sampleScatter x).trace) := by
  have hterm : ∀ i : Fin n,
      ⟪x i, (Matrix.compoundSymmetric a b).toEuclideanLin (x i)⟫ =
        (a - b) * (∑ j : Fin d, x i j ^ 2) + b * (∑ j : Fin d, x i j) ^ 2 := by
    intro i
    have hinner :
        ⟪x i, (Matrix.compoundSymmetric a b).toEuclideanLin (x i)⟫ =
          (x i).ofLp ⬝ᵥ (Matrix.compoundSymmetric a b *ᵥ (x i).ofLp) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner, Matrix.dotProduct_mulVec_compoundSymmetric_self]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr : (sampleScatter x).trace = ∑ i : Fin n, ∑ j : Fin d, x i j ^ 2 := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, sampleScatter_apply, sq]
    rw [Finset.sum_comm]
  have hones : onesDotMulVecOne (sampleScatter x) = ∑ i : Fin n, (∑ j : Fin d, x i j) ^ 2 := by
    rw [onesDotMulVecOne_apply]
    simp_rw [sampleScatter_apply, sq, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ (α := Fin d)) (t := Finset.univ (α := Fin n))]
  rw [← htr, ← hones]
  ring

private lemma csHalfPrecToCov_sub {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∈ csCone d) :
    (csHalfPrecToCov d η₁ η₂).1 - (csHalfPrecToCov d η₁ η₂).2 = (2 * (η₁ - η₂))⁻¹ := by
  obtain ⟨_, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsum
  rw [csHalfPrecToCov_apply]
  have hnum : (η₁ + ((d : ℝ) - 2) * η₂) - (-η₂) = 1 * (η₁ + ((d : ℝ) - 1) * η₂) := by ring
  rw [← sub_div, hnum, mul_div_mul_right _ _ hsum.ne', one_div]

private lemma csHalfPrecToCov_add_mul {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∈ csCone d) :
    (csHalfPrecToCov d η₁ η₂).1 + ((d : ℝ) - 1) * (csHalfPrecToCov d η₁ η₂).2 =
      (2 * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹ := by
  obtain ⟨hsub, _⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub
  rw [csHalfPrecToCov_apply]
  have hnum :
      (η₁ + ((d : ℝ) - 2) * η₂) + ((d : ℝ) - 1) * (-η₂) = 1 * (η₁ - η₂) := by ring
  have hden :
      2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂) =
        (2 * (η₁ + ((d : ℝ) - 1) * η₂)) * (η₁ - η₂) := by ring
  rw [mul_div_assoc', ← add_div, hnum, hden, mul_div_mul_right _ _ hsub.ne', one_div]

private lemma csHalfPrecToCov_mem_csCone {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∈ csCone d) :
    csHalfPrecToCov d η₁ η₂ ∈ csCone d := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  rw [mem_csCone_iff_sub_pos hd, csHalfPrecToCov_sub hd hη, csHalfPrecToCov_add_mul hd hη]
  exact ⟨inv_pos.mpr (by positivity), inv_pos.mpr (by positivity)⟩

/-- Product of `n` centered multivariate Gaussian densities with covariance
$\frac{1}{2}\boldsymbol{\mathcal{H}}^{-1}$ equals `csPrecLikelihood`. -/
theorem csPrecLikelihood_eq_prod_multivariateGaussianPDFReal {n d : ℕ} (hd : 2 ≤ d)
    {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∏ i : Fin n,
        TauCeti.Probability.multivariateGaussianPDFReal 0
          ((2 : ℝ)⁻¹ • (csMatrix d η₁ η₂)⁻¹) (x i) =
      csPrecLikelihood n d (sampleScatter x) η₁ η₂ := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have hcard_sub : Fintype.card (Fin d) - 1 = d - 1 := by simp [hcard]
  have hunit : IsUnit (csMatrix d η₁ η₂) := by
    rw [csMatrix_def]
    exact Matrix.isUnit_compoundSymmetric hsub.ne' (by simpa [hcard] using hsum.ne')
  let Scov : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ)⁻¹ • (csMatrix d η₁ η₂)⁻¹
  have hScov_inv : Scov⁻¹ = Matrix.compoundSymmetric (2 * η₁) (2 * η₂) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [Scov]
    rw [← Matrix.compoundSymmetric_smul, ← csMatrix_def, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  have hdet_H :
      (csMatrix d η₁ η₂).det =
        (η₁ - η₂) ^ (d - 1) * (η₁ + ((d : ℝ) - 1) * η₂) := by
    rw [csMatrix_def, Matrix.det_compoundSymmetric, hcard_sub, hcard]
  have hdet_Scov :
      Scov.det =
        (2 : ℝ) ^ (-(d : ℝ)) *
          ((η₁ - η₂) ^ (d - 1) * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹ := by
    dsimp only [Scov]
    rw [Matrix.det_smul, hcard, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hdet_H]
    have h2 : ((2 : ℝ)⁻¹) ^ d = (2 : ℝ) ^ (-(d : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    rw [h2]
  have hpre_i :
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Scov.det ^ (-(1 : ℝ) / 2) =
        Real.pi ^ (-(d : ℝ) / 2) *
          (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) := by
    rw [hcard, hdet_Scov]
    have h2pi : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
        (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) Real.pi_pos.le
    have hdet_rpow :
        ((2 : ℝ) ^ (-(d : ℝ)) *
          ((η₁ - η₂) ^ (d - 1) * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹) ^ (-(1 : ℝ) / 2) =
          (2 : ℝ) ^ ((d : ℝ) / 2) *
            (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (η₁ - η₂),
        ← Real.rpow_mul hsub.le,
        mul_inv,
        ← Real.rpow_neg hsub.le,
        ← Real.rpow_neg hsum.le]
      have ha1 : -(d : ℝ) * (-(1 : ℝ) / 2) = (d : ℝ) / 2 := by ring
      have ha2 : -(((d - 1 : ℕ) : ℝ) * (-(1 : ℝ) / 2)) = ((d - 1 : ℕ) : ℝ) / 2 := by ring
      have ha3 : -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 := by ring
      rw [ha1, ha2, ha3, mul_assoc]
    rw [h2pi, hdet_rpow]
    have h2cancel : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      have hexp0 : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
      rw [hexp0, Real.rpow_zero]
    calc
      (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) *
            (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2))
        = ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) *
            Real.pi ^ (-(d : ℝ) / 2) *
            (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) := by ring
      _ = Real.pi ^ (-(d : ℝ) / 2) *
            (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2) := by rw [h2cancel, one_mul]
  have hterm : ∀ i : Fin n,
      TauCeti.Probability.multivariateGaussianPDFReal 0 Scov (x i) =
        (Real.pi ^ (-(d : ℝ) / 2) *
          (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2)) *
          Real.exp (-⟪x i, Scov⁻¹.toEuclideanLin (x i)⟫ / 2) := by
    intro i
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hpre_i]
  change ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDFReal 0 Scov (x i) = _
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have hpow_pre :
      (Real.pi ^ (-(d : ℝ) / 2) *
        (η₁ - η₂) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((1 : ℝ) / 2)) ^ n =
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
        (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_natCast ((η₁ - η₂) ^ _), ← Real.rpow_mul hsub.le,
      ← Real.rpow_natCast ((η₁ + ((d : ℝ) - 1) * η₂) ^ _), ← Real.rpow_mul hsum.le]
    simp only [Nat.cast_mul]
    congr 1
    · congr 1 <;> congr 1 <;> ring
    · congr 1; ring
  have hexp_sum :
      ∑ i : Fin n, -⟪x i, Scov⁻¹.toEuclideanLin (x i)⟫ / 2 =
        -η₁ * (sampleScatter x).trace -
          η₂ * (onesDotMulVecOne (sampleScatter x) - (sampleScatter x).trace) := by
    simp_rw [div_eq_mul_inv, neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hScov_inv,
      sum_inner_toEuclideanLin_compoundSymmetric]
    ring
  rw [hpow_pre, hexp_sum, csPrecLikelihood_apply]

/-- Product of `n` centered multivariate Gaussian densities with compound-symmetric covariance
$\boldsymbol{\Sigma}$ equals `csCovLikelihood`. -/
theorem csCovLikelihood_eq_prod_multivariateGaussianPDFReal {n d : ℕ} (hd : 2 ≤ d)
    {σ₁ σ₂ : ℝ} (hσ : (σ₁, σ₂) ∈ csCone d) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∏ i : Fin n,
        TauCeti.Probability.multivariateGaussianPDFReal 0 (csMatrix d σ₁ σ₂) (x i) =
      csCovLikelihood n d (sampleScatter x) σ₁ σ₂ := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (σ₁, σ₂)).mp hσ
  dsimp only at hsub hsum
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have hcard_sub : Fintype.card (Fin d) - 1 = d - 1 := by simp [hcard]
  let Scov : Matrix (Fin d) (Fin d) ℝ := csMatrix d σ₁ σ₂
  have hScov_inv :
      Scov⁻¹ =
        Matrix.compoundSymmetric
          ((σ₁ + ((d : ℝ) - 2) * σ₂) / ((σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂)))
          (-σ₂ / ((σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂))) := by
    dsimp only [Scov]
    rw [csMatrix_def,
      Matrix.inv_compoundSymmetric hsub.ne' (by simpa [hcard] using hsum.ne'), hcard]
  have hdet_Scov :
      Scov.det = (σ₁ - σ₂) ^ (d - 1) * (σ₁ + ((d : ℝ) - 1) * σ₂) := by
    dsimp only [Scov]
    rw [csMatrix_def, Matrix.det_compoundSymmetric, hcard_sub, hcard]
  have hpre_i :
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Scov.det ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (σ₁ - σ₂) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
          (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-((1 : ℝ) / 2)) := by
    rw [hcard, hdet_Scov, Real.mul_rpow (by positivity) hsum.le,
      ← Real.rpow_natCast (σ₁ - σ₂), ← Real.rpow_mul hsub.le]
    have ha1 : ((d - 1 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(((d - 1 : ℕ) : ℝ) / 2) := by ring
    have ha2 : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
    rw [ha1, ha2, mul_assoc]
  have hterm : ∀ i : Fin n,
      TauCeti.Probability.multivariateGaussianPDFReal 0 Scov (x i) =
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (σ₁ - σ₂) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
          (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-((1 : ℝ) / 2))) *
          Real.exp (-⟪x i, Scov⁻¹.toEuclideanLin (x i)⟫ / 2) := by
    intro i
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hpre_i]
  change ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDFReal 0 Scov (x i) = _
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have hpow_pre :
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (σ₁ - σ₂) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
        (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-((1 : ℝ) / 2))) ^ n =
      (2 * Real.pi) ^ (-((n * d : ℕ) : ℝ) / 2) *
        (σ₁ - σ₂) ^ (-(((n * (d - 1) : ℕ) : ℝ) / 2)) *
        (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-((n : ℝ) / 2)) := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((σ₁ - σ₂) ^ _), ← Real.rpow_mul hsub.le,
      ← Real.rpow_natCast ((σ₁ + ((d : ℝ) - 1) * σ₂) ^ _), ← Real.rpow_mul hsum.le]
    simp only [Nat.cast_mul]
    congr 1
    · congr 1 <;> congr 1 <;> ring
    · congr 1; ring
  have hexp_sum :
      ∑ i : Fin n, -⟪x i, Scov⁻¹.toEuclideanLin (x i)⟫ / 2 =
        -(1 / 2 : ℝ) *
          (((sampleScatter x).trace - onesDotMulVecOne (sampleScatter x) / (d : ℝ)) /
              (σ₁ - σ₂) +
            (onesDotMulVecOne (sampleScatter x) / (d : ℝ)) /
              (σ₁ + ((d : ℝ) - 1) * σ₂)) := by
    simp_rw [div_eq_mul_inv, neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hScov_inv,
      sum_inner_toEuclideanLin_compoundSymmetric]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hsub_ne : σ₁ - σ₂ ≠ 0 := hsub.ne'
    have hsum_ne : (d : ℝ) * σ₂ + σ₁ - σ₂ ≠ 0 := by linarith
    field_simp
    have hinv : ((d : ℝ) * σ₂ + σ₁ - σ₂) * ((d : ℝ) * σ₂ + σ₁ - σ₂)⁻¹ = 1 :=
      mul_inv_cancel₀ hsum_ne
    linear_combination
      (onesDotMulVecOne (sampleScatter x) - (d : ℝ) * (sampleScatter x).trace) * hinv
  rw [hpow_pre, hexp_sum, csCovLikelihood_apply]

/-- Equality of the precision-parameterized and covariance-parameterized compound-symmetric
Gaussian likelihoods under $(\sigma_1, \sigma_2) = \mathrm{csHalfPrecToCov}_d(\eta_1, \eta_2)$. -/
theorem csPrecLikelihood_eq_csCovLikelihood {n d : ℕ} (hd : 2 ≤ d)
    (S : Matrix (Fin d) (Fin d) ℝ) {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    csPrecLikelihood n d S η₁ η₂ =
      csCovLikelihood n d S (csHalfPrecToCov d η₁ η₂).1 (csHalfPrecToCov d η₁ η₂).2 := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  have hd_pos : (0 : ℝ) < (d : ℝ) := d_pos_real hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [csPrecLikelihood_apply, csCovLikelihood_apply,
    csHalfPrecToCov_sub hd hη, csHalfPrecToCov_add_mul hd hη]
  have h2pi :
      (2 * Real.pi) ^ (-((n * d : ℕ) : ℝ) / 2) =
        (2 : ℝ) ^ (-((n * d : ℕ) : ℝ) / 2) * Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) Real.pi_pos.le
  have hp1 :
      ((2 * (η₁ - η₂))⁻¹) ^ (-(((n * (d - 1) : ℕ) : ℝ) / 2)) =
        (2 : ℝ) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
          (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.mul_rpow (by norm_num) hsub.le]
  have hp2 :
      ((2 * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹) ^ (-((n : ℝ) / 2)) =
        (2 : ℝ) ^ ((n : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.mul_rpow (by norm_num) hsum.le]
  have hpow2 :
      (2 : ℝ) ^ (-((n * d : ℕ) : ℝ) / 2) *
        (2 : ℝ) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (2 : ℝ) ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    have hd1 : 1 ≤ d := by omega
    have hexp :
        -((n * d : ℕ) : ℝ) / 2 + ((n * (d - 1) : ℕ) : ℝ) / 2 + (n : ℝ) / 2 = 0 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one]
      ring
    rw [hexp, Real.rpow_zero]
  have hexp_eq :
      -(1 / 2 : ℝ) *
          ((S.trace - onesDotMulVecOne S / (d : ℝ)) / (2 * (η₁ - η₂))⁻¹ +
            (onesDotMulVecOne S / (d : ℝ)) / (2 * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹) =
        -η₁ * S.trace - η₂ * (onesDotMulVecOne S - S.trace) := by
    rw [div_inv_eq_mul, div_inv_eq_mul]
    field_simp
    ring
  rw [h2pi, hp1, hp2, hexp_eq]
  congr 1
  calc
    Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
        (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2)
      = 1 * Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
          (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) := by ring
    _ = ((2 : ℝ) ^ (-((n * d : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ ((n : ℝ) / 2)) *
          Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
          (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) := by rw [hpow2]
    _ = (2 : ℝ) ^ (-((n * d : ℕ) : ℝ) / 2) * Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
          ((2 : ℝ) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
            (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2)) *
          ((2 : ℝ) ^ ((n : ℝ) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2)) := by ring

end LikelihoodIdentities

end Papers.arxiv_2212_13612
