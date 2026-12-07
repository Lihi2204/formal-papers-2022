module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Cole Thierrin, Fady Alajaji, Tamás
   Linder, "R\'{e}nyi Cross-Entropy Measures for Common Distributions and Processes with
   Memory", arXiv:2208.06983 (v2), https://arxiv.org/abs/2208.06983v2, DOI:
   https://doi.org/10.3390/e24101417. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06983.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Rényi and Natural Rényi Differential Cross-Entropies for Gaussian Families

Closed-form expressions for the Shannon differential cross-entropy `h(f₁; f₂)`, the Rényi
differential cross-entropy `h_α(f₁; f₂)`, and the Natural Rényi differential cross-entropy
`h̃_α(f₁; f₂)` for univariate and multivariate Gaussian distributions from Section 3 (Tables 1
and 2) of Thierrin, Alajaji, and Linder (`arXiv:2208.06983v2`).

## Main declarations

- `gaussianReal_diffShannonCrossEntropy`, `gaussianReal_stdDev_diffShannonCrossEntropy`:
  univariate Gaussian Shannon differential cross-entropy.
- `gaussianReal_diffRenyiCrossEntropy`, `gaussianReal_stdDev_diffRenyiCrossEntropy`:
  univariate Gaussian Rényi differential cross-entropy (`\label{RenDivTable}`, Row 7).
- `gaussianReal_diffNaturalRenyiCrossEntropy`, `gaussianReal_stdDev_diffNaturalRenyiCrossEntropy`:
  univariate Gaussian Natural Rényi differential cross-entropy (`\label{RenNatTable}`, Row 7).
- `multivariateGaussian_diffShannonCrossEntropy`,
  `multivariateGaussian_diffShannonCrossEntropy_centered`: multivariate Gaussian Shannon
  differential cross-entropy on `EuclideanSpace ℝ ι`.
- `integral_multivariateGaussianPDFReal_rpow_mul_of_posDef`: generalized power-product integral of
  two nondegenerate multivariate Gaussian densities for arbitrary exponents `p, q : ℝ` with
  `(p • S₁⁻¹ + q • S₂⁻¹).PosDef`.
- `multivariateGaussian_diffRenyiCrossEntropy`,
  `multivariateGaussian_diffRenyiCrossEntropy_centered`: multivariate Gaussian Rényi differential
  cross-entropy (`\label{RenDivTable}`, Row 8) and its centered specialization in terms of
  `S₂ + (α - 1) • S₁`.
- `multivariateGaussian_diffNaturalRenyiCrossEntropy_precision`,
  `multivariateGaussian_diffNaturalRenyiCrossEntropy`,
  `multivariateGaussian_diffNaturalRenyiCrossEntropy_centered`: multivariate Gaussian Natural Rényi
  differential cross-entropy (`\label{RenNatTable}`, Row 8) in precision form, in terms of
  `Sα := α • S₂ + (1 - α) • S₁`, and in the centered specialization.

## Source correspondence

- `conference_101719.tex`, Section 3, Table 1
  (`\label{RenDivTable}`, Rows 7–8), Table 2 (`\label{RenNatTable}`, Rows 7–8), and Appendix A.

## Formalization Notes

- **Univariate Gaussian (Table 2)**: prints `(μ₁ - μ₂)^2 / (σ^2)_α`
  without the factor `α`, and `(1 - α)⁻¹ ln(α σ₂^2 / (σ^2)_α)` with the ratio inverted; the
  exact formula uses `α (μ₁ - μ₂)^2 / (σ^2)_α` and `(1 - α)⁻¹ ln((σ^2)_α / (α σ₂^2))`.
- **Multivariate Gaussian (Table 2)**: prints `-ln|α|` instead of
  `-n ln α`, `+(1/2) ln((2π)^n |Σ₁|^2 / |Σ₂|)` instead of `+(1/2) ln((2π)^n |Σ₂|)`, and
  `d = (μ₁ - μ₂)^T Σ₁ A Σ₂ (μ₁ - μ₂)` without the matrix inverse instead of
  `α (1 - α) (μ₁ - μ₂)^T (Σ₁ A Σ₂)⁻¹ (μ₁ - μ₂)`; Appendix A also prints `Σ^2 ≻ 0` instead of
  `Σ ≻ 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2208_06983

section Helpers

private lemma diffNaturalRenyiCrossEntropy_eq_of_ne_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {α : ℝ} (hα : α ≠ 1) (f₁ f₂ : E → ℝ) :
    diffNaturalRenyiCrossEntropy α f₁ f₂ =
      (1 - α)⁻¹ * (Real.log (∫ x : E, (f₁ x) ^ α) -
        Real.log (∫ x : E, (f₁ x) ^ α * (f₂ x) ^ (1 - α))) := by
  rw [diffNaturalRenyiCrossEntropy_def, diffRenyiDiv_of_ne_one hα,
    InformationTheory.renyiDiffEntropy_of_ne_one hα]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  field_simp [h1α, hα1]
  ring

private lemma log_mul₃ {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a * b * c) = Real.log a + Real.log b + Real.log c := by
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne']

private lemma log_mul₅ {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    Real.log (a * b * c * d * e) =
      Real.log a + Real.log b + Real.log c + Real.log d + Real.log e := by
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos ha hb) hc) hd).ne' he.ne',
    Real.log_mul (mul_pos (mul_pos ha hb) hc).ne' hd.ne', log_mul₃ ha hb hc]

private lemma toNNReal_sq_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) := by
  rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  exact sq_pos_of_pos hσ

end Helpers

/-! ### Univariate Gaussian cross-entropies -/

section UnivariateGaussian

private lemma integral_gaussianPDFReal_rpow_mul (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : 0 < (v₁ : ℝ)) (hv₂ : 0 < (v₂ : ℝ)) {p q : ℝ}
    (hS : 0 < p * (v₂ : ℝ) + q * (v₁ : ℝ)) :
    ∫ x : ℝ, gaussianPDFReal μ₁ v₁ x ^ p * gaussianPDFReal μ₂ v₂ x ^ q =
      (2 * π) ^ ((1 - p - q) / 2) * (v₁ : ℝ) ^ ((1 - p) / 2) * (v₂ : ℝ) ^ ((1 - q) / 2) *
        (p * (v₂ : ℝ) + q * (v₁ : ℝ)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-p * q * (μ₁ - μ₂) ^ 2 / (2 * (p * (v₂ : ℝ) + q * (v₁ : ℝ)))) := by
  set S := p * (v₂ : ℝ) + q * (v₁ : ℝ)
  set b := S / (2 * (v₁ : ℝ) * (v₂ : ℝ))
  set m := (p * (v₂ : ℝ) * μ₁ + q * (v₁ : ℝ) * μ₂) / S
  set c := (2 * π) ^ (-(p + q) / 2) * (v₁ : ℝ) ^ (-p / 2) * (v₂ : ℝ) ^ (-q / 2) *
    Real.exp (-p * q * (μ₁ - μ₂) ^ 2 / (2 * S))
  have hb : 0 < b := by positivity
  have h2pi : 0 < 2 * π := by positivity
  have hc₁ : ((Real.sqrt (2 * π * (v₁ : ℝ)))⁻¹) ^ p =
      (2 * π) ^ (-p / 2) * (v₁ : ℝ) ^ (-p / 2) := by
    rw [Real.sqrt_mul h2pi.le, mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
      Real.sqrt_eq_rpow (2 * π), Real.sqrt_eq_rpow (v₁ : ℝ),
      ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hv₁.le,
      ← Real.rpow_neg h2pi.le, ← Real.rpow_neg hv₁.le]
    congr 1 <;> congr 1 <;> ring
  have hc₂ : ((Real.sqrt (2 * π * (v₂ : ℝ)))⁻¹) ^ q =
      (2 * π) ^ (-q / 2) * (v₂ : ℝ) ^ (-q / 2) := by
    rw [Real.sqrt_mul h2pi.le, mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
      Real.sqrt_eq_rpow (2 * π), Real.sqrt_eq_rpow (v₂ : ℝ),
      ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hv₂.le,
      ← Real.rpow_neg h2pi.le, ← Real.rpow_neg hv₂.le]
    congr 1 <;> congr 1 <;> ring
  have hpi : (2 * π) ^ (-p / 2) * (2 * π) ^ (-q / 2) = (2 * π) ^ (-(p + q) / 2) := by
    rw [← Real.rpow_add h2pi]
    congr 1
    ring
  have hpt : ∀ x : ℝ,
      gaussianPDFReal μ₁ v₁ x ^ p * gaussianPDFReal μ₂ v₂ x ^ q =
        c * Real.exp (-b * (x - m) ^ 2) := fun x ↦ by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, hc₁, hc₂]
    have hq : -(x - μ₁) ^ 2 / (2 * (v₁ : ℝ)) * p + -(x - μ₂) ^ 2 / (2 * (v₂ : ℝ)) * q =
        -p * q * (μ₁ - μ₂) ^ 2 / (2 * S) + -b * (x - m) ^ 2 := by
      dsimp only [b, m]
      have hS_eq : p * (v₂ : ℝ) + q * (v₁ : ℝ) = S := rfl
      field_simp [hv₁.ne', hv₂.ne', hS.ne']
      linear_combination -(x ^ 2 * S + (-2 * p * (v₂ : ℝ) * μ₁ - 2 * q * (v₁ : ℝ) * μ₂) * x +
        (p * (v₂ : ℝ) * μ₁ ^ 2 + q * (v₁ : ℝ) * μ₂ ^ 2)) * hS_eq
    have hexp : Real.exp (-(x - μ₁) ^ 2 / (2 * (v₁ : ℝ)) * p) *
          Real.exp (-(x - μ₂) ^ 2 / (2 * (v₂ : ℝ)) * q) =
        Real.exp (-p * q * (μ₁ - μ₂) ^ 2 / (2 * S)) * Real.exp (-b * (x - m) ^ 2) := by
      rw [← Real.exp_add, hq, Real.exp_add]
    calc (2 * π) ^ (-p / 2) * (v₁ : ℝ) ^ (-p / 2) *
          Real.exp (-(x - μ₁) ^ 2 / (2 * (v₁ : ℝ)) * p) *
          ((2 * π) ^ (-q / 2) * (v₂ : ℝ) ^ (-q / 2) *
            Real.exp (-(x - μ₂) ^ 2 / (2 * (v₂ : ℝ)) * q))
        = ((2 * π) ^ (-p / 2) * (2 * π) ^ (-q / 2)) * (v₁ : ℝ) ^ (-p / 2) *
            (v₂ : ℝ) ^ (-q / 2) *
            (Real.exp (-(x - μ₁) ^ 2 / (2 * (v₁ : ℝ)) * p) *
              Real.exp (-(x - μ₂) ^ 2 / (2 * (v₂ : ℝ)) * q)) := by ring
      _ = c * Real.exp (-b * (x - m) ^ 2) := by rw [hpi, hexp]; dsimp only [c]; ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ Real.exp (-b * u ^ 2)) m,
    integral_gaussian b]
  have hsqrt : Real.sqrt (π / b) =
      (2 * π) ^ (1 / 2 : ℝ) * (v₁ : ℝ) ^ (1 / 2 : ℝ) * (v₂ : ℝ) ^ (1 / 2 : ℝ) *
        S ^ (-(1 : ℝ) / 2) := by
    have hrad : π / b = 2 * π * (v₁ : ℝ) * (v₂ : ℝ) / S := by
      dsimp only [b]
      field_simp [hv₁.ne', hv₂.ne', hS.ne']
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (2 * π), Real.sqrt_eq_rpow (v₁ : ℝ),
      Real.sqrt_eq_rpow (v₂ : ℝ), Real.sqrt_eq_rpow S, div_eq_mul_inv, ← Real.rpow_neg hS.le,
      show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]
  rw [hsqrt]
  have h2pi_pow : (2 * π) ^ (-(p + q) / 2) * (2 * π) ^ (1 / 2 : ℝ) =
      (2 * π) ^ ((1 - p - q) / 2) := by
    rw [← Real.rpow_add h2pi]
    congr 1
    ring
  have hv₁_pow : (v₁ : ℝ) ^ (-p / 2) * (v₁ : ℝ) ^ (1 / 2 : ℝ) = (v₁ : ℝ) ^ ((1 - p) / 2) := by
    rw [← Real.rpow_add hv₁]
    congr 1
    ring
  have hv₂_pow : (v₂ : ℝ) ^ (-q / 2) * (v₂ : ℝ) ^ (1 / 2 : ℝ) = (v₂ : ℝ) ^ ((1 - q) / 2) := by
    rw [← Real.rpow_add hv₂]
    congr 1
    ring
  dsimp only [c]
  calc (2 * π) ^ (-(p + q) / 2) * (v₁ : ℝ) ^ (-p / 2) * (v₂ : ℝ) ^ (-q / 2) *
          Real.exp (-p * q * (μ₁ - μ₂) ^ 2 / (2 * S)) *
          ((2 * π) ^ (1 / 2 : ℝ) * (v₁ : ℝ) ^ (1 / 2 : ℝ) * (v₂ : ℝ) ^ (1 / 2 : ℝ) *
            S ^ (-(1 : ℝ) / 2))
      = ((2 * π) ^ (-(p + q) / 2) * (2 * π) ^ (1 / 2 : ℝ)) *
          ((v₁ : ℝ) ^ (-p / 2) * (v₁ : ℝ) ^ (1 / 2 : ℝ)) *
          ((v₂ : ℝ) ^ (-q / 2) * (v₂ : ℝ) ^ (1 / 2 : ℝ)) *
          S ^ (-(1 : ℝ) / 2) * Real.exp (-p * q * (μ₁ - μ₂) ^ 2 / (2 * S)) := by ring
    _ = _ := by rw [h2pi_pow, hv₁_pow, hv₂_pow]

/-- Shannon differential cross-entropy `h(f₁; f₂)` between two univariate Gaussians
`gaussianPDFReal μ₁ v₁` and `gaussianPDFReal μ₂ v₂` (`0 < v₁, v₂`). -/
theorem gaussianReal_diffShannonCrossEntropy (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : 0 < (v₁ : ℝ)) (hv₂ : 0 < (v₂ : ℝ)) :
    diffShannonCrossEntropy (gaussianPDFReal μ₁ v₁) (gaussianPDFReal μ₂ v₂) =
      (Real.log (2 * π * v₂) + ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2) / v₂) / 2 := by
  have hv₁' : v₁ ≠ 0 := NNReal.coe_pos.mp hv₁ |>.ne'
  have h2pi_v₂ : 0 < 2 * π * (v₂ : ℝ) := by positivity
  have hlog : ∀ x : ℝ,
      Real.log (gaussianPDFReal μ₂ v₂ x) =
        -2⁻¹ * Real.log (2 * π * v₂) - (x - μ₂) ^ 2 / (2 * v₂) := fun x ↦ by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt h2pi_v₂.le, Real.log_exp]
    ring
  rw [diffShannonCrossEntropy_def]
  simp_rw [hlog, ← smul_eq_mul (a := gaussianPDFReal μ₁ v₁ _),
    ← integral_gaussianReal_eq_integral_smul hv₁']
  have hsq : Integrable (fun x : ℝ ↦ (x - μ₂) ^ 2) (gaussianReal μ₁ v₁) :=
    InformationTheory.integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) μ₂
  rw [integral_sub (integrable_const _) (hsq.div_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_div,
    InformationTheory.integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) μ₂,
    variance_id_gaussianReal, integral_id_gaussianReal]
  ring

/-- Standard-deviation wrapper for `gaussianReal_diffShannonCrossEntropy`. -/
theorem gaussianReal_stdDev_diffShannonCrossEntropy (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    diffShannonCrossEntropy
        (gaussianPDFReal μ₁ (Real.toNNReal (σ₁ ^ 2)))
        (gaussianPDFReal μ₂ (Real.toNNReal (σ₂ ^ 2))) =
      (Real.log (2 * π * σ₂ ^ 2) + (σ₁ ^ 2 + (μ₁ - μ₂) ^ 2) / σ₂ ^ 2) / 2 := by
  simpa [Real.coe_toNNReal _ (sq_nonneg _)] using
    gaussianReal_diffShannonCrossEntropy μ₁ μ₂ (toNNReal_sq_pos hσ₁) (toNNReal_sq_pos hσ₂)

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two univariate Gaussians
`gaussianPDFReal μ₁ v₁` and `gaussianPDFReal μ₂ v₂` (`\label{RenDivTable}`, Row 7). -/
theorem gaussianReal_diffRenyiCrossEntropy {α : ℝ} (hα : α ≠ 1) (μ₁ μ₂ : ℝ)
    {v₁ v₂ : ℝ≥0} (hv₁ : 0 < (v₁ : ℝ)) (hv₂ : 0 < (v₂ : ℝ))
    (hvh : 0 < (v₂ : ℝ) + (α - 1) * v₁) :
    diffRenyiCrossEntropy α (gaussianPDFReal μ₁ v₁) (gaussianPDFReal μ₂ v₂) =
      (Real.log (2 * π * v₂) +
        (1 - α)⁻¹ * Real.log ((v₂ : ℝ) / ((v₂ : ℝ) + (α - 1) * v₁)) +
        (μ₁ - μ₂) ^ 2 / ((v₂ : ℝ) + (α - 1) * v₁)) / 2 := by
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  set vh := (v₂ : ℝ) + (α - 1) * v₁
  have hS : 1 * (v₂ : ℝ) + (α - 1) * v₁ = vh := by dsimp only [vh]; ring
  have hint :
      (∫ x : ℝ, gaussianPDFReal μ₁ v₁ x * gaussianPDFReal μ₂ v₂ x ^ (α - 1)) =
        (2 * π) ^ ((1 - α) / 2) * (v₂ : ℝ) ^ ((2 - α) / 2) * vh ^ (-(1 : ℝ) / 2) *
          Real.exp (-(α - 1) * (μ₁ - μ₂) ^ 2 / (2 * vh)) := by
    have h := integral_gaussianPDFReal_rpow_mul μ₁ μ₂ hv₁ hv₂ (p := 1) (q := α - 1) (hS.symm ▸ hvh)
    have he₁ : (1 - 1 - (α - 1)) / 2 = (1 - α) / 2 := by ring
    have he₂ : (1 - (1 : ℝ)) / 2 = 0 := by ring
    have he₃ : (1 - (α - 1)) / 2 = (2 - α) / 2 := by ring
    have he₄ : -(1 : ℝ) * (α - 1) * (μ₁ - μ₂) ^ 2 / (2 * vh) =
        -(α - 1) * (μ₁ - μ₂) ^ 2 / (2 * vh) := by ring
    simp only [Real.rpow_one, hS] at h
    rwa [he₁, he₂, Real.rpow_zero, mul_one, he₃, he₄] at h
  have h2pi : 0 < 2 * π := by positivity
  rw [hint,
    Real.log_mul (mul_pos (mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hv₂ _))
      (Real.rpow_pos_of_pos hvh _)).ne' (Real.exp_pos _).ne',
    log_mul₃ (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hv₂ _)
      (Real.rpow_pos_of_pos hvh _),
    Real.log_rpow h2pi, Real.log_rpow hv₂, Real.log_rpow hvh, Real.log_exp,
    Real.log_mul h2pi.ne' hv₂.ne', Real.log_div hv₂.ne' hvh.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Standard-deviation wrapper for `gaussianReal_diffRenyiCrossEntropy`. -/
theorem gaussianReal_stdDev_diffRenyiCrossEntropy {α : ℝ} (hα : α ≠ 1) (μ₁ μ₂ : ℝ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσh : 0 < σ₂ ^ 2 + (α - 1) * σ₁ ^ 2) :
    diffRenyiCrossEntropy α
        (gaussianPDFReal μ₁ (Real.toNNReal (σ₁ ^ 2)))
        (gaussianPDFReal μ₂ (Real.toNNReal (σ₂ ^ 2))) =
      (Real.log (2 * π * σ₂ ^ 2) +
        (1 - α)⁻¹ * Real.log (σ₂ ^ 2 / (σ₂ ^ 2 + (α - 1) * σ₁ ^ 2)) +
        (μ₁ - μ₂) ^ 2 / (σ₂ ^ 2 + (α - 1) * σ₁ ^ 2)) / 2 := by
  have hc₁ : ((Real.toNNReal (σ₁ ^ 2) : ℝ≥0) : ℝ) = σ₁ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hc₂ : ((Real.toNNReal (σ₂ ^ 2) : ℝ≥0) : ℝ) = σ₂ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  simpa [hc₁, hc₂] using gaussianReal_diffRenyiCrossEntropy hα μ₁ μ₂ (toNNReal_sq_pos hσ₁)
    (toNNReal_sq_pos hσ₂) (by rwa [hc₁, hc₂])

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two univariate Gaussians
`gaussianPDFReal μ₁ v₁` and `gaussianPDFReal μ₂ v₂` (`\label{RenNatTable}`, Row 7). -/
theorem gaussianReal_diffNaturalRenyiCrossEntropy {α : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : 0 < (v₁ : ℝ)) (hv₂ : 0 < (v₂ : ℝ))
    (hvα : 0 < α * (v₂ : ℝ) + (1 - α) * v₁) :
    diffNaturalRenyiCrossEntropy α (gaussianPDFReal μ₁ v₁) (gaussianPDFReal μ₂ v₂) =
      (Real.log (2 * π * v₂) +
        α * (μ₁ - μ₂) ^ 2 / (α * (v₂ : ℝ) + (1 - α) * v₁) +
        (1 - α)⁻¹ * Real.log ((α * (v₂ : ℝ) + (1 - α) * v₁) / (α * v₂))) / 2 := by
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  set vα := α * (v₂ : ℝ) + (1 - α) * v₁
  have hint1 :
      (∫ x : ℝ, gaussianPDFReal μ₁ v₁ x ^ α * gaussianPDFReal μ₂ v₂ x ^ (1 - α)) =
        (v₁ : ℝ) ^ ((1 - α) / 2) * (v₂ : ℝ) ^ (α / 2) * vα ^ (-(1 : ℝ) / 2) *
          Real.exp (-α * (1 - α) * (μ₁ - μ₂) ^ 2 / (2 * vα)) := by
    have h := integral_gaussianPDFReal_rpow_mul μ₁ μ₂ hv₁ hv₂ (p := α) (q := 1 - α) hvα
    simpa [show (1 - α - (1 - α)) / 2 = 0 by ring, show (1 - (1 - α)) / 2 = α / 2 by ring] using h
  have hint2 :
      (∫ x : ℝ, gaussianPDFReal μ₁ v₁ x ^ α) =
        (2 * π) ^ ((1 - α) / 2) * (v₁ : ℝ) ^ ((1 - α) / 2) * (v₂ : ℝ) ^ (1 / 2 : ℝ) *
          (α * (v₂ : ℝ)) ^ (-(1 : ℝ) / 2) := by
    have h0 : 0 < α * (v₂ : ℝ) + 0 * (v₁ : ℝ) := by simpa using mul_pos hα0 hv₂
    have h := integral_gaussianPDFReal_rpow_mul μ₁ μ₂ hv₁ hv₂ (p := α) (q := 0) h0
    simpa using h
  have h2pi : 0 < 2 * π := by positivity
  have hαv₂ : 0 < α * (v₂ : ℝ) := mul_pos hα0 hv₂
  rw [hint1, hint2,
    Real.log_mul (mul_pos (mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hv₁ _))
      (Real.rpow_pos_of_pos hv₂ _)).ne' (Real.rpow_pos_of_pos hαv₂ _).ne',
    log_mul₃ (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hv₁ _)
      (Real.rpow_pos_of_pos hv₂ _),
    Real.log_mul (mul_pos (mul_pos (Real.rpow_pos_of_pos hv₁ _) (Real.rpow_pos_of_pos hv₂ _))
      (Real.rpow_pos_of_pos hvα _)).ne' (Real.exp_pos _).ne',
    log_mul₃ (Real.rpow_pos_of_pos hv₁ _) (Real.rpow_pos_of_pos hv₂ _)
      (Real.rpow_pos_of_pos hvα _)]
  simp only [Real.log_rpow h2pi, Real.log_rpow hv₁, Real.log_rpow hv₂, Real.log_rpow hαv₂,
    Real.log_rpow hvα, Real.log_exp]
  rw [Real.log_mul h2pi.ne' hv₂.ne', Real.log_div hvα.ne' hαv₂.ne', Real.log_mul hα0.ne' hv₂.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Standard-deviation wrapper for `gaussianReal_diffNaturalRenyiCrossEntropy`. -/
theorem gaussianReal_stdDev_diffNaturalRenyiCrossEntropy {α : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hσα : 0 < α * σ₂ ^ 2 + (1 - α) * σ₁ ^ 2) :
    diffNaturalRenyiCrossEntropy α
        (gaussianPDFReal μ₁ (Real.toNNReal (σ₁ ^ 2)))
        (gaussianPDFReal μ₂ (Real.toNNReal (σ₂ ^ 2))) =
      (Real.log (2 * π * σ₂ ^ 2) +
        α * (μ₁ - μ₂) ^ 2 / (α * σ₂ ^ 2 + (1 - α) * σ₁ ^ 2) +
        (1 - α)⁻¹ * Real.log ((α * σ₂ ^ 2 + (1 - α) * σ₁ ^ 2) / (α * σ₂ ^ 2))) / 2 := by
  have hc₁ : ((Real.toNNReal (σ₁ ^ 2) : ℝ≥0) : ℝ) = σ₁ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hc₂ : ((Real.toNNReal (σ₂ ^ 2) : ℝ≥0) : ℝ) = σ₂ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  simpa [hc₁, hc₂] using gaussianReal_diffNaturalRenyiCrossEntropy hα0 hα μ₁ μ₂
    (toNNReal_sq_pos hσ₁) (toNNReal_sq_pos hσ₂) (by rwa [hc₁, hc₂])

end UnivariateGaussian

/-! ### Multivariate Gaussian cross-entropies -/

section MultivariateGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma inner_toEuclideanLin_mul3 {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (B C : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin u, B.toEuclideanLin (C.toEuclideanLin v)⟫ =
      ⟪u, (A * B * C).toEuclideanLin v⟫ := by
  rw [real_inner_comm, inner_toEuclideanLin_symm hA]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inner_sub_toEuclideanLin_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u - v, A.toEuclideanLin (u - v)⟫ =
      ⟪u, A.toEuclideanLin u⟫ - 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_toEuclideanLin_symm hA v u]
  ring

/-- Shannon differential cross-entropy `h(f₁; f₂)` between two nondegenerate multivariate
Gaussians on `EuclideanSpace ℝ ι`. -/
theorem multivariateGaussian_diffShannonCrossEntropy
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    diffShannonCrossEntropy (multivariateGaussianPDFReal μ₁ S₁)
        (multivariateGaussianPDFReal μ₂ S₂) =
      ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S₂.det + (S₂⁻¹ * S₁).trace +
        ⟪μ₁ - μ₂, S₂⁻¹.toEuclideanLin (μ₁ - μ₂)⟫) / 2 := by
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  have hlog : ∀ x : EuclideanSpace ℝ ι,
      Real.log (multivariateGaussianPDFReal μ₂ S₂ x) =
        -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log S₂.det -
          2⁻¹ * ⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ := fun x ↦ by
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₂ _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet₂, Real.log_exp]
    ring
  rw [diffShannonCrossEntropy_def]
  simp_rw [hlog, ← smul_eq_mul (a := multivariateGaussianPDFReal μ₁ S₁ _),
    ← integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (measurable_multivariateGaussianPDFReal μ₁ S₁).aemeasurable
      (Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ₁ S₁))]
  have hlaw : ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
      fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ₁ S₁ x)) =
      multivariateGaussian μ₁ S₁ := by
    rw [multivariateGaussian_eq_withDensity hS₁ μ₁]
    simp_rw [multivariateGaussianPDF_def]
  rw [hlaw]
  have hquad : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫)
      (multivariateGaussian μ₁ S₁) :=
    InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      IsGaussian.memLp_two_id S₂⁻¹ μ₂
  rw [integral_sub (integrable_const _) (hquad.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul,
    InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id hS₂.inv.isHermitian μ₂,
    integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian μ₁
      hS₁.posSemidef]
  ring

/-- Centered multivariate Gaussian Shannon differential cross-entropy (`μ₁ = μ₂ = 0`). -/
theorem multivariateGaussian_diffShannonCrossEntropy_centered
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    diffShannonCrossEntropy (multivariateGaussianPDFReal 0 S₁)
        (multivariateGaussianPDFReal 0 S₂) =
      ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S₂.det + (S₂⁻¹ * S₁).trace) / 2 := by
  simpa using multivariateGaussian_diffShannonCrossEntropy 0 0 hS₁ hS₂

private lemma gaussian_exponent_complete_square_general
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {p q : ℝ}
    (hA : (p • S₁⁻¹ + q • S₂⁻¹).PosDef) (x : EuclideanSpace ℝ ι) :
    let A := p • S₁⁻¹ + q • S₂⁻¹
    let b := p • S₁⁻¹.toEuclideanLin μ₁ + q • S₂⁻¹.toEuclideanLin μ₂
    let m := A⁻¹.toEuclideanLin b
    let d := p * ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ + q * ⟪μ₂, S₂⁻¹.toEuclideanLin μ₂⟫ -
      ⟪b, A⁻¹.toEuclideanLin b⟫
    p * ⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ + q * ⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ =
      ⟪x - m, A.toEuclideanLin (x - m)⟫ + d := by
  intro A b m d
  have huA : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hAm : A.toEuclideanLin m = b := by
    change A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b
    have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = (A * A⁻¹).toEuclideanLin b := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, Matrix.mul_nonsing_inv A huA]
    simp
  have hAx : A.toEuclideanLin x = p • S₁⁻¹.toEuclideanLin x + q • S₂⁻¹.toEuclideanLin x := by
    simp [A]
  have hxx : ⟪x, A.toEuclideanLin x⟫ =
      p * ⟪x, S₁⁻¹.toEuclideanLin x⟫ + q * ⟪x, S₂⁻¹.toEuclideanLin x⟫ := by
    rw [hAx, inner_add_right, inner_smul_right, inner_smul_right]
  have hxm : ⟪x, A.toEuclideanLin m⟫ =
      p * ⟪x, S₁⁻¹.toEuclideanLin μ₁⟫ + q * ⟪x, S₂⁻¹.toEuclideanLin μ₂⟫ := by
    rw [hAm]
    simp [b, inner_add_right, inner_smul_right]
  have hmm : ⟪m, A.toEuclideanLin m⟫ = ⟪b, A⁻¹.toEuclideanLin b⟫ := by
    rw [hAm, real_inner_comm]
  rw [inner_sub_toEuclideanLin_sub hS₁.inv.isHermitian x μ₁,
    inner_sub_toEuclideanLin_sub hS₂.inv.isHermitian x μ₂,
    inner_sub_toEuclideanLin_sub hA.isHermitian x m, hxx, hxm, hmm]
  dsimp only [d]
  ring

/-- **Generalized multivariate Gaussian power-product integral**: for any positive-definite
covariances `S₁, S₂` and exponents `p, q : ℝ` such that `A := p • S₁⁻¹ + q • S₂⁻¹` is positive
definite, the integral `∫ x, (multivariateGaussianPDFReal μ₁ S₁ x)^p *
(multivariateGaussianPDFReal μ₂ S₂ x)^q` equals its closed-form normalization constant. -/
theorem integral_multivariateGaussianPDFReal_rpow_mul_of_posDef
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {p q : ℝ}
    (hA : (p • S₁⁻¹ + q • S₂⁻¹).PosDef) :
    let A := p • S₁⁻¹ + q • S₂⁻¹
    let b := p • S₁⁻¹.toEuclideanLin μ₁ + q • S₂⁻¹.toEuclideanLin μ₂
    let d := p * ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ + q * ⟪μ₂, S₂⁻¹.toEuclideanLin μ₂⟫ -
      ⟪b, A⁻¹.toEuclideanLin b⟫
    ∫ x : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal μ₁ S₁ x ^ p * multivariateGaussianPDFReal μ₂ S₂ x ^ q =
      (2 * π) ^ ((Fintype.card ι : ℝ) * (1 - p - q) / 2) *
        S₁.det ^ (-p / 2) * S₂.det ^ (-q / 2) * A.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-d / 2) := by
  intro A b d
  set m := A⁻¹.toEuclideanLin b
  set n : ℝ := (Fintype.card ι : ℝ)
  set c := (2 * π) ^ (n * (1 - p - q) / 2) * S₁.det ^ (-p / 2) * S₂.det ^ (-q / 2) *
    A.det ^ (-(1 : ℝ) / 2) * Real.exp (-d / 2)
  have hdet₁ : 0 < S₁.det := hS₁.det_pos
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  have hdetA : 0 < A.det := hA.det_pos
  have huA : IsUnit A.det := hdetA.ne'.isUnit
  have hAinv_inv : A⁻¹⁻¹ = A := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul A huA)
  have h2pi : 0 < 2 * π := by positivity
  have hdetAinv : (A⁻¹).det ^ (-(1 : ℝ) / 2) = A.det ^ (1 / 2 : ℝ) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← Real.rpow_neg_one,
      ← Real.rpow_mul hdetA.le]
    congr 1
    ring
  have h2pi_eq : ((2 * π) ^ (-n / 2)) ^ p * ((2 * π) ^ (-n / 2)) ^ q =
      (2 * π) ^ (n * (1 - p - q) / 2) * (2 * π) ^ (-n / 2) := by
    rw [← Real.rpow_mul h2pi.le, ← Real.rpow_mul h2pi.le, ← Real.rpow_add h2pi,
      ← Real.rpow_add h2pi]
    congr 1
    ring
  have hA_cancel : A.det ^ (-(1 : ℝ) / 2) * (A⁻¹).det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [hdetAinv, ← Real.rpow_add hdetA]
    norm_num
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal μ₁ S₁ x ^ p * multivariateGaussianPDFReal μ₂ S₂ x ^ q =
        c * multivariateGaussianPDFReal m A⁻¹ x := fun x ↦ by
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def]
    dsimp only
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet₁.le _),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet₂.le _),
      ← Real.rpow_mul hdet₁.le, ← Real.rpow_mul hdet₂.le, ← Real.exp_mul, ← Real.exp_mul]
    have hexp :
        Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2 * p) *
            Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2 * q) =
          Real.exp (-d / 2) *
            Real.exp (-⟪x - m, (A⁻¹)⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, hAinv_inv]
      congr 1
      have hsq := gaussian_exponent_complete_square_general μ₁ μ₂ hS₁ hS₂ hA x
      dsimp only [A, b, m, d] at hsq ⊢
      linear_combination -1 / 2 * hsq
    have hS₁_exp : -(1 : ℝ) / 2 * p = -p / 2 := by ring
    have hS₂_exp : -(1 : ℝ) / 2 * q = -q / 2 := by ring
    calc ((2 * π) ^ (-n / 2)) ^ p * S₁.det ^ (-(1 : ℝ) / 2 * p) *
            Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2 * p) *
          (((2 * π) ^ (-n / 2)) ^ q * S₂.det ^ (-(1 : ℝ) / 2 * q) *
            Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2 * q))
        = (((2 * π) ^ (-n / 2)) ^ p * ((2 * π) ^ (-n / 2)) ^ q) *
            S₁.det ^ (-p / 2) * S₂.det ^ (-q / 2) *
            (Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2 * p) *
              Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2 * q)) := by
          rw [hS₁_exp, hS₂_exp]; ring
      _ = (2 * π) ^ (n * (1 - p - q) / 2) * S₁.det ^ (-p / 2) * S₂.det ^ (-q / 2) *
            Real.exp (-d / 2) *
            ((2 * π) ^ (-n / 2) * Real.exp (-⟪x - m, (A⁻¹)⁻¹.toEuclideanLin (x - m)⟫ / 2)) := by
          rw [h2pi_eq, hexp]; ring
      _ = c * ((2 * π) ^ (-n / 2) * (A⁻¹).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x - m, (A⁻¹)⁻¹.toEuclideanLin (x - m)⟫ / 2)) := by
          dsimp only [c]
          calc (2 * π) ^ (n * (1 - p - q) / 2) * S₁.det ^ (-p / 2) * S₂.det ^ (-q / 2) *
                Real.exp (-d / 2) *
                ((2 * π) ^ (-n / 2) * Real.exp (-⟪x - m, (A⁻¹)⁻¹.toEuclideanLin (x - m)⟫ / 2))
              = (2 * π) ^ (n * (1 - p - q) / 2) * S₁.det ^ (-p / 2) * S₂.det ^ (-q / 2) *
                  (A.det ^ (-(1 : ℝ) / 2) * (A⁻¹).det ^ (-(1 : ℝ) / 2)) * Real.exp (-d / 2) *
                  ((2 * π) ^ (-n / 2) * Real.exp (-⟪x - m, (A⁻¹)⁻¹.toEuclideanLin (x - m)⟫ / 2)) :=
                by rw [hA_cancel, mul_one]
            _ = _ := by ring
  have hint_one : ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal m A⁻¹ x = 1 := by
    have hwd := integral_withDensity_ofReal
      (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (measurable_multivariateGaussianPDFReal m A⁻¹).aemeasurable
      (Eventually.of_forall (multivariateGaussianPDFReal_nonneg m A⁻¹))
      (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))
    have hlaw : ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
        fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m A⁻¹ x)) =
        multivariateGaussian m A⁻¹ := by
      have hdens := multivariateGaussian_eq_withDensity hA.inv m
      simp_rw [multivariateGaussianPDF_def] at hdens
      exact hdens.symm
    rw [hlaw, integral_const, probReal_univ, smul_eq_mul, mul_one] at hwd
    simpa using hwd.symm
  simp_rw [hpt]
  rw [integral_const_mul, hint_one, mul_one]

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two nondegenerate multivariate Gaussians
(`α ≠ 1`, `(S₁⁻¹ + (α - 1) • S₂⁻¹).PosDef`, Row 8). -/
theorem multivariateGaussian_diffRenyiCrossEntropy
    {α : ℝ} (hα : α ≠ 1) (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hA : (S₁⁻¹ + (α - 1) • S₂⁻¹).PosDef) :
    let A := S₁⁻¹ + (α - 1) • S₂⁻¹
    let b := S₁⁻¹.toEuclideanLin μ₁ + (α - 1) • S₂⁻¹.toEuclideanLin μ₂
    let d := ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ + (α - 1) * ⟪μ₂, S₂⁻¹.toEuclideanLin μ₂⟫ -
      ⟪b, A⁻¹.toEuclideanLin b⟫
    diffRenyiCrossEntropy α (multivariateGaussianPDFReal μ₁ S₁)
        (multivariateGaussianPDFReal μ₂ S₂) =
      ((1 - α) * Real.log ((2 * π) ^ Fintype.card ι * S₂.det) -
        Real.log (A.det * S₁.det) - d) / (2 - 2 * α) := by
  intro A b d
  have hA' : ((1 : ℝ) • S₁⁻¹ + (α - 1) • S₂⁻¹).PosDef := by simpa using hA
  have hint := integral_multivariateGaussianPDFReal_rpow_mul_of_posDef μ₁ μ₂ hS₁ hS₂ hA'
  simp only [one_smul, one_mul, Real.rpow_one] at hint
  rw [diffRenyiCrossEntropy_of_ne_one hα, hint]
  have h2pi : 0 < 2 * π := by positivity
  have hdet₁ : 0 < S₁.det := hS₁.det_pos
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  have hdetA : 0 < A.det := hA.det_pos
  rw [log_mul₅ (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hdet₁ _)
      (Real.rpow_pos_of_pos hdet₂ _) (Real.rpow_pos_of_pos hdetA _) (Real.exp_pos _),
    Real.log_rpow h2pi, Real.log_rpow hdet₁, Real.log_rpow hdet₂, Real.log_rpow hdetA,
    Real.log_exp, Real.log_mul (pow_ne_zero _ h2pi.ne') hdet₂.ne', Real.log_pow,
    Real.log_mul hdetA.ne' hdet₁.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

private lemma mul_precision_mul_cov_eq_renyi
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (c₁ c₂ : ℝ) :
    S₁ * (c₁ • S₁⁻¹ + c₂ • S₂⁻¹) * S₂ = c₁ • S₂ + c₂ • S₁ := by
  have hu₁ : IsUnit S₁.det := hS₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit S₂.det := hS₂.det_pos.ne'.isUnit
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv S₁ hu₁, Matrix.nonsing_inv_mul S₂ hu₂, Matrix.one_mul, Matrix.mul_one]

/-- Centered multivariate Gaussian Rényi differential cross-entropy (`μ₁ = μ₂ = 0`) expressed in
terms of `S₂ + (α - 1) • S₁`. -/
theorem multivariateGaussian_diffRenyiCrossEntropy_centered
    {α : ℝ} (hα : α ≠ 1) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hA : (S₁⁻¹ + (α - 1) • S₂⁻¹).PosDef) :
    diffRenyiCrossEntropy α (multivariateGaussianPDFReal 0 S₁)
        (multivariateGaussianPDFReal 0 S₂) =
      ((Fintype.card ι : ℝ) * Real.log (2 * π) +
        (1 - α)⁻¹ * ((2 - α) * Real.log S₂.det - Real.log (S₂ + (α - 1) • S₁).det)) / 2 := by
  set A := S₁⁻¹ + (α - 1) • S₂⁻¹
  have hfac : S₁ * A * S₂ = S₂ + (α - 1) • S₁ := by
    simpa [A] using mul_precision_mul_cov_eq_renyi hS₁ hS₂ 1 (α - 1)
  have hdet_eq : (S₂ + (α - 1) • S₁).det = S₁.det * A.det * S₂.det := by
    rw [← hfac, Matrix.det_mul, Matrix.det_mul]
  have hAS₁_det : A.det * S₁.det = (S₂ + (α - 1) • S₁).det / S₂.det := by
    have hdet₂ : S₂.det ≠ 0 := hS₂.det_pos.ne'
    field_simp [hdet₂]
    linarith [hdet_eq]
  have hdet_mix : 0 < (S₂ + (α - 1) • S₁).det := by
    rw [hdet_eq]
    exact mul_pos (mul_pos hS₁.det_pos hA.det_pos) hS₂.det_pos
  have h := multivariateGaussian_diffRenyiCrossEntropy hα 0 0 hS₁ hS₂ hA
  simp only [map_zero, inner_zero_left, mul_zero, add_zero, sub_self, smul_zero] at h
  rw [h, hAS₁_det, Real.log_div hdet_mix.ne' hS₂.det_pos.ne',
    Real.log_mul (pow_ne_zero _ (by positivity)) hS₂.det_pos.ne', Real.log_pow]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Precision-form Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two
nondegenerate multivariate Gaussians (`0 < α`, `α ≠ 1`, `(α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef`). -/
theorem multivariateGaussian_diffNaturalRenyiCrossEntropy_precision
    {α : ℝ} (hα0 : 0 < α) (hα : α ≠ 1) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hA : (α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef) :
    let A := α • S₁⁻¹ + (1 - α) • S₂⁻¹
    let b := α • S₁⁻¹.toEuclideanLin μ₁ + (1 - α) • S₂⁻¹.toEuclideanLin μ₂
    let d := α * ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ + (1 - α) * ⟪μ₂, S₂⁻¹.toEuclideanLin μ₂⟫ -
      ⟪b, A⁻¹.toEuclideanLin b⟫
    diffNaturalRenyiCrossEntropy α (multivariateGaussianPDFReal μ₁ S₁)
        (multivariateGaussianPDFReal μ₂ S₂) =
      Real.log ((2 * π) ^ Fintype.card ι * S₂.det) / 2 +
        (-(Fintype.card ι : ℝ) * Real.log α + Real.log (A.det * S₁.det) + d) / (2 - 2 * α) := by
  intro A b d
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  have hint1 :
      ∫ x : EuclideanSpace ℝ ι,
          multivariateGaussianPDFReal μ₁ S₁ x ^ α * multivariateGaussianPDFReal μ₂ S₂ x ^ (1 - α) =
        S₁.det ^ (-α / 2) * S₂.det ^ (-(1 - α) / 2) * A.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-d / 2) := by
    have h := integral_multivariateGaussianPDFReal_rpow_mul_of_posDef μ₁ μ₂ hS₁ hS₂ hA
    have h0 : (Fintype.card ι : ℝ) * (1 - α - (1 - α)) / 2 = 0 := by ring
    rwa [h0, Real.rpow_zero, one_mul] at h
  have hA₀ : (α • S₁⁻¹ + (0 : ℝ) • S₂⁻¹).PosDef := by
    simpa only [zero_smul, add_zero] using hS₁.inv.smul hα0
  have hint2 :
      ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal μ₁ S₁ x ^ α =
        (2 * π) ^ ((Fintype.card ι : ℝ) * (1 - α) / 2) * S₁.det ^ (-α / 2) *
          (α ^ Fintype.card ι * S₁.det⁻¹) ^ (-(1 : ℝ) / 2) := by
    have h := integral_multivariateGaussianPDFReal_rpow_mul_of_posDef μ₁ μ₂ hS₁ hS₂ hA₀
    have hd0 : α * ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ -
        ⟪α • S₁⁻¹.toEuclideanLin μ₁,
          (α • S₁⁻¹)⁻¹.toEuclideanLin (α • S₁⁻¹.toEuclideanLin μ₁)⟫ = 0 := by
      have hu₁ : IsUnit S₁.det := hS₁.det_pos.ne'.isUnit
      have hinv : (α • S₁⁻¹)⁻¹ = α⁻¹ • S₁ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hα0.ne', Matrix.nonsing_inv_mul S₁ hu₁, one_smul]
      simp only [hinv, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        conj_trivial]
      have hmul : S₁.toEuclideanLin (S₁⁻¹.toEuclideanLin μ₁) = μ₁ := by
        have h1 : S₁.toEuclideanLin (S₁⁻¹.toEuclideanLin μ₁) = (S₁ * S₁⁻¹).toEuclideanLin μ₁ := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        rw [h1, Matrix.mul_nonsing_inv S₁ hu₁]
        simp
      rw [hmul, real_inner_comm]
      field_simp [hα0.ne']
      ring
    have hdetA₀ : (α • S₁⁻¹).det = α ^ Fintype.card ι * S₁.det⁻¹ := by
      rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    have hS₂_zero : S₂.det ^ (-(0 : ℝ) / 2) = 1 := by simp
    simp only [Real.rpow_zero, mul_one, sub_zero, zero_smul, add_zero, zero_mul, hdetA₀,
      hS₂_zero] at h
    rw [hd0, neg_zero, zero_div, Real.exp_zero, mul_one] at h
    exact h
  have h2pi : 0 < 2 * π := by positivity
  have hdet₁ : 0 < S₁.det := hS₁.det_pos
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  have hdetA : 0 < A.det := hA.det_pos
  have hdet₀ : 0 < α ^ Fintype.card ι * S₁.det⁻¹ := mul_pos (pow_pos hα0 _) (inv_pos.mpr hdet₁)
  rw [hint1, hint2,
    log_mul₃ (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hdet₁ _)
      (Real.rpow_pos_of_pos hdet₀ _),
    Real.log_mul (mul_pos (mul_pos (Real.rpow_pos_of_pos hdet₁ _)
      (Real.rpow_pos_of_pos hdet₂ _)) (Real.rpow_pos_of_pos hdetA _)).ne' (Real.exp_pos _).ne',
    log_mul₃ (Real.rpow_pos_of_pos hdet₁ _) (Real.rpow_pos_of_pos hdet₂ _)
      (Real.rpow_pos_of_pos hdetA _)]
  simp only [Real.log_rpow h2pi, Real.log_rpow hdet₁, Real.log_rpow hdet₂, Real.log_rpow hdetA,
    Real.log_rpow hdet₀, Real.log_exp]
  rw [Real.log_mul (pow_pos hα0 _).ne' (inv_pos.mpr hdet₁).ne', Real.log_pow, Real.log_inv,
    Real.log_mul (pow_ne_zero _ h2pi.ne') hdet₂.ne', Real.log_pow,
    Real.log_mul hdetA.ne' hdet₁.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

private lemma gaussian_natural_quadratic_eq
    {α : ℝ} (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hA : (α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef) :
    let A := α • S₁⁻¹ + (1 - α) • S₂⁻¹
    let b := α • S₁⁻¹.toEuclideanLin μ₁ + (1 - α) • S₂⁻¹.toEuclideanLin μ₂
    let Sα := α • S₂ + (1 - α) • S₁
    α * ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ + (1 - α) * ⟪μ₂, S₂⁻¹.toEuclideanLin μ₂⟫ -
        ⟪b, A⁻¹.toEuclideanLin b⟫ =
      α * (1 - α) * ⟪μ₁ - μ₂, Sα⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ := by
  intro A b Sα
  have hu₁ : IsUnit S₁.det := hS₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit S₂.det := hS₂.det_pos.ne'.isUnit
  have huA : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hfac₁ : S₁ * A * S₂ = Sα := mul_precision_mul_cov_eq_renyi hS₁ hS₂ α (1 - α)
  have hfac₂ : S₂ * A * S₁ = Sα := by
    have h := mul_precision_mul_cov_eq_renyi hS₂ hS₁ (1 - α) α
    simpa [A, Sα, add_comm] using h
  have hdetSα : Sα.det = S₁.det * A.det * S₂.det := by
    rw [← hfac₁, Matrix.det_mul, Matrix.det_mul]
  have huSα : IsUnit Sα.det := by
    rw [hdetSα]
    exact (mul_pos (mul_pos hS₁.det_pos hA.det_pos) hS₂.det_pos).ne'.isUnit
  have hinv₁ : Sα⁻¹ = S₂⁻¹ * A⁻¹ * S₁⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc Sα * (S₂⁻¹ * A⁻¹ * S₁⁻¹)
        = S₁ * (A * ((S₂ * S₂⁻¹) * (A⁻¹ * S₁⁻¹))) := by
          rw [← hfac₁]; simp only [Matrix.mul_assoc]
      _ = S₁ * ((A * A⁻¹) * S₁⁻¹) := by
          rw [Matrix.mul_nonsing_inv S₂ hu₂, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv A huA, Matrix.one_mul, Matrix.mul_nonsing_inv S₁ hu₁]
  have hinv₂ : Sα⁻¹ = S₁⁻¹ * A⁻¹ * S₂⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc Sα * (S₁⁻¹ * A⁻¹ * S₂⁻¹)
        = S₂ * (A * ((S₁ * S₁⁻¹) * (A⁻¹ * S₂⁻¹))) := by
          rw [← hfac₂]; simp only [Matrix.mul_assoc]
      _ = S₂ * ((A * A⁻¹) * S₂⁻¹) := by
          rw [Matrix.mul_nonsing_inv S₁ hu₁, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv A huA, Matrix.one_mul, Matrix.mul_nonsing_inv S₂ hu₂]
  have hAinv₁ : A⁻¹ * S₁⁻¹ = S₂ * Sα⁻¹ := by
    calc A⁻¹ * S₁⁻¹ = (S₂ * S₂⁻¹) * A⁻¹ * S₁⁻¹ := by
          rw [Matrix.mul_nonsing_inv S₂ hu₂, Matrix.one_mul]
      _ = S₂ * (S₂⁻¹ * A⁻¹ * S₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S₂ * Sα⁻¹ := by rw [hinv₁]
  have hAinv₂ : A⁻¹ * S₂⁻¹ = S₁ * Sα⁻¹ := by
    calc A⁻¹ * S₂⁻¹ = (S₁ * S₁⁻¹) * A⁻¹ * S₂⁻¹ := by
          rw [Matrix.mul_nonsing_inv S₁ hu₁, Matrix.one_mul]
      _ = S₁ * (S₁⁻¹ * A⁻¹ * S₂⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S₁ * Sα⁻¹ := by rw [hinv₂]
  have hM₁ : S₁⁻¹ = α • (S₁⁻¹ * A⁻¹ * S₁⁻¹) + (1 - α) • Sα⁻¹ := by
    calc S₁⁻¹ = S₁⁻¹ * (Sα * Sα⁻¹) := by rw [Matrix.mul_nonsing_inv Sα huSα, Matrix.mul_one]
      _ = S₁⁻¹ * (α • S₂ + (1 - α) • S₁) * Sα⁻¹ := by simp only [Sα, Matrix.mul_assoc]
      _ = α • (S₁⁻¹ * (S₂ * Sα⁻¹)) + (1 - α) • ((S₁⁻¹ * S₁) * Sα⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = α • (S₁⁻¹ * A⁻¹ * S₁⁻¹) + (1 - α) • Sα⁻¹ := by
        rw [← hAinv₁, Matrix.nonsing_inv_mul S₁ hu₁, Matrix.one_mul, Matrix.mul_assoc]
  have hM₂ : S₂⁻¹ = (1 - α) • (S₂⁻¹ * A⁻¹ * S₂⁻¹) + α • Sα⁻¹ := by
    calc S₂⁻¹ = S₂⁻¹ * (Sα * Sα⁻¹) := by rw [Matrix.mul_nonsing_inv Sα huSα, Matrix.mul_one]
      _ = S₂⁻¹ * (α • S₂ + (1 - α) • S₁) * Sα⁻¹ := by simp only [Sα, Matrix.mul_assoc]
      _ = (1 - α) • (S₂⁻¹ * (S₁ * Sα⁻¹)) + α • ((S₂⁻¹ * S₂) * Sα⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, add_comm]
      _ = (1 - α) • (S₂⁻¹ * A⁻¹ * S₂⁻¹) + α • Sα⁻¹ := by
        rw [← hAinv₂, Matrix.nonsing_inv_mul S₂ hu₂, Matrix.one_mul, Matrix.mul_assoc]
  have hSα_herm : Sα.IsHermitian :=
    (hS₂.isHermitian.smul (IsSelfAdjoint.all α)).add
      (hS₁.isHermitian.smul (IsSelfAdjoint.all (1 - α)))
  have hb : ⟪b, A⁻¹.toEuclideanLin b⟫ =
      α * α * ⟪S₁⁻¹.toEuclideanLin μ₁, A⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin μ₁)⟫ +
        2 * α * (1 - α) * ⟪μ₁, Sα⁻¹.toEuclideanLin μ₂⟫ +
        (1 - α) * (1 - α) *
          ⟪S₂⁻¹.toEuclideanLin μ₂, A⁻¹.toEuclideanLin (S₂⁻¹.toEuclideanLin μ₂)⟫ := by
    dsimp [b]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [inner_toEuclideanLin_symm hA.inv.isHermitian (S₂⁻¹.toEuclideanLin μ₂),
      inner_toEuclideanLin_mul3 hS₁.inv.isHermitian A⁻¹ S₂⁻¹ μ₁ μ₂, ← hinv₂]
    ring
  have hq₁ : ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ =
      α * ⟪S₁⁻¹.toEuclideanLin μ₁, A⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin μ₁)⟫ +
        (1 - α) * ⟪μ₁, Sα⁻¹.toEuclideanLin μ₁⟫ := by
    conv_lhs => rw [hM₁]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
    rw [inner_toEuclideanLin_mul3 hS₁.inv.isHermitian A⁻¹ S₁⁻¹ μ₁ μ₁]
  have hq₂ : ⟪μ₂, S₂⁻¹.toEuclideanLin μ₂⟫ =
      (1 - α) * ⟪S₂⁻¹.toEuclideanLin μ₂, A⁻¹.toEuclideanLin (S₂⁻¹.toEuclideanLin μ₂)⟫ +
        α * ⟪μ₂, Sα⁻¹.toEuclideanLin μ₂⟫ := by
    conv_lhs => rw [hM₂]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
    rw [inner_toEuclideanLin_mul3 hS₂.inv.isHermitian A⁻¹ S₂⁻¹ μ₂ μ₂]
  rw [inner_sub_toEuclideanLin_sub hSα_herm.inv μ₁ μ₂, hb, hq₁, hq₂]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two nondegenerate multivariate
Gaussians expressed in terms of `A := α • S₁⁻¹ + (1 - α) • S₂⁻¹` and the weighted mixture
covariance `Sα := α • S₂ + (1 - α) • S₁ = S₁ * A * S₂` (`\label{RenNatTable}`, Row 8). -/
theorem multivariateGaussian_diffNaturalRenyiCrossEntropy
    {α : ℝ} (hα0 : 0 < α) (hα : α ≠ 1) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hA : (α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef) :
    let A := α • S₁⁻¹ + (1 - α) • S₂⁻¹
    let Sα := α • S₂ + (1 - α) • S₁
    diffNaturalRenyiCrossEntropy α (multivariateGaussianPDFReal μ₁ S₁)
        (multivariateGaussianPDFReal μ₂ S₂) =
      Real.log ((2 * π) ^ Fintype.card ι * S₂.det) / 2 +
        (-(Fintype.card ι : ℝ) * Real.log α + Real.log (A.det * S₁.det) +
          α * (1 - α) * ⟪μ₁ - μ₂, Sα⁻¹.toEuclideanLin (μ₁ - μ₂)⟫) / (2 - 2 * α) := by
  rw [multivariateGaussian_diffNaturalRenyiCrossEntropy_precision hα0 hα μ₁ μ₂ hS₁ hS₂ hA,
    gaussian_natural_quadratic_eq μ₁ μ₂ hS₁ hS₂ hA]

/-- Centered multivariate Gaussian Natural Rényi differential cross-entropy (`μ₁ = μ₂ = 0`)
expressed in terms of `(α • S₂ + (1 - α) • S₁).det`. -/
theorem multivariateGaussian_diffNaturalRenyiCrossEntropy_centered
    {α : ℝ} (hα0 : 0 < α) (hα : α ≠ 1) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hA : (α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef) :
    diffNaturalRenyiCrossEntropy α (multivariateGaussianPDFReal 0 S₁)
        (multivariateGaussianPDFReal 0 S₂) =
      ((Fintype.card ι : ℝ) * (Real.log (2 * π) + (α - 1)⁻¹ * Real.log α) +
        (1 - α)⁻¹ * (Real.log (α • S₂ + (1 - α) • S₁).det - α * Real.log S₂.det)) / 2 := by
  set A := α • S₁⁻¹ + (1 - α) • S₂⁻¹
  have hfac : S₁ * A * S₂ = α • S₂ + (1 - α) • S₁ :=
    mul_precision_mul_cov_eq_renyi hS₁ hS₂ α (1 - α)
  have hdet_eq : (α • S₂ + (1 - α) • S₁).det = S₁.det * A.det * S₂.det := by
    rw [← hfac, Matrix.det_mul, Matrix.det_mul]
  have hAS₁_det : A.det * S₁.det = (α • S₂ + (1 - α) • S₁).det / S₂.det := by
    have hdet₂ : S₂.det ≠ 0 := hS₂.det_pos.ne'
    field_simp [hdet₂]
    linarith [hdet_eq]
  have hdet_mix : 0 < (α • S₂ + (1 - α) • S₁).det := by
    rw [hdet_eq]
    exact mul_pos (mul_pos hS₁.det_pos hA.det_pos) hS₂.det_pos
  have h := multivariateGaussian_diffNaturalRenyiCrossEntropy hα0 hα 0 0 hS₁ hS₂ hA
  simp only [sub_self, map_zero, inner_zero_left, mul_zero, add_zero] at h
  rw [h, hAS₁_det, Real.log_div hdet_mix.ne' hS₂.det_pos.ne',
    Real.log_mul (pow_ne_zero _ (by positivity)) hS₂.det_pos.ne', Real.log_pow]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  field_simp [h1α, hα1]
  ring

end MultivariateGaussian

end Papers.arxiv_2208_06983
