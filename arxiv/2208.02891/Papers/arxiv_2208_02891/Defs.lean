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

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.ProductAnova.AnovaDecomposition
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Shared Definitions for Multivariate Jacobi–ANOVA Regression

This module defines the canonical univariate and multivariate Jacobi–ANOVA carriers, weighted
and probability Beta measures, design and Gram matrices, least-squares and truncated estimators,
and periodic weighted Sobolev and Wiener spaces used across the formalization of
`arXiv:2208.02891`.

## Main declarations

* `Papers.arxiv_2208_02891.wAlpha`, `hAlpha`, `pTilde`, `CAlpha`, `etaAlpha`, `DConst`:
  symmetric Jacobi weight `(1 - x^2)^α`, normalization constant `h_k^{(α)}`, orthonormal
  symmetric Jacobi polynomial `\widetilde P_k^{(α)}`, and envelope constants.
* `Papers.arxiv_2208_02891.symmJacobiProbMeasure`, `prodJacobiMeasure`,
  `prodJacobiProbMeasure`, `weightedL2Inner`, `weightedL2NormSq`, `weightedL2Norm`:
  normalized symmetric `Beta(α+1, α+1)` measure on `[-1, 1]` and its `d`-fold product measures.
* `Papers.arxiv_2208_02891.anovaProdPoly`, `anovaBasisVec`, `FSet`, `KNpFinset`, `KNmdFinset`,
  `MDim`, `anovaPolySpace`, `anovaPolyLpSpace`: ANOVA-type multivariate Jacobi basis
  `Φ_{u, k}^{(α)}`, index set `K_{N,m,d}`, dimension `M_{N,m,d}`, and subspace `𝒫_{N,m,d}`.
* `Papers.arxiv_2208_02891.basisEnum`, `designMatrix`, `gramMatrix`, `lsCoeffs`,
  `lsEstimator`, `truncSign`, `truncEstimator`: least-squares design/Gram matrices and
  estimators `\widehat{f}`, `\widehat{F}`.
* `Papers.arxiv_2208_02891.torusEmbed`, `sobolevWeight`, `torusFourierCoeff`,
  `sobolevNormSq`, `sobolevNorm`, `MemWeightedSobolev`, `wienerWeightNorm`, `MemWeightedWiener`,
  `torusAnovaTerm`, `torusAnovaTrunc`, `jacobiCoeff`, `jacobiProj`:
  weighted Sobolev/Wiener spaces on `𝕋^d`, Fourier ANOVA truncations, and `𝒫_{N,m,d}`
  orthogonal projection.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex`:
  `\label{JacobiP}`, `\label{weighted_Sobolev}`
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Polynomial

noncomputable section

/-! ### 1. Univariate Symmetric Jacobi Polynomials and Constants -/

/-- Symmetric Jacobi weight `w_α(x) = (1 - x ^ 2) ^ α`. -/
def wAlpha (α x : ℝ) : ℝ :=
  (1 - x ^ 2) ^ α

/-- Unfolding equation for `wAlpha`. -/
theorem wAlpha_def (α x : ℝ) : wAlpha α x = (1 - x ^ 2) ^ α := by
  unfold wAlpha; rfl

/-- On `(-1, 1)`, `wAlpha α x` coincides with `Polynomial.jacobiWeight α α x`. -/
theorem wAlpha_eq_jacobiWeight {α x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    wAlpha α x = Polynomial.jacobiWeight α α x := by
  rw [wAlpha_def, Polynomial.jacobiWeight_def]
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h2 : 0 ≤ 1 + x := by linarith [hx.1]
  rw [← Real.mul_rpow h1 h2]
  ring_nf

/-- Normalization squared norm `h_k^{(α)} = ∫_{-1}^1 (P_k^{(α,α)})^2 w_α`. -/
def hAlpha (α : ℝ) (k : ℕ) : ℝ :=
  Polynomial.jacobiNormSq α α k

/-- Unfolding equation for `hAlpha`. -/
theorem hAlpha_def (α : ℝ) (k : ℕ) : hAlpha α k = Polynomial.jacobiNormSq α α k := by
  unfold hAlpha; rfl

/-- Positivity of `hAlpha α k` for `α > -1`. -/
theorem hAlpha_pos {α : ℝ} (hα : -1 < α) (k : ℕ) : 0 < hAlpha α k :=
  Polynomial.jacobiNormSq_pos hα hα k

/-- Beta-function formula for `h_0^{(α)} = 2^(2α + 1) B(α + 1, α + 1)`. -/
theorem hAlpha_zero_eq {α : ℝ} (hα : -1 < α) :
    hAlpha α 0 = (2 : ℝ) ^ (2 * α + 1) * ProbabilityTheory.beta (α + 1) (α + 1) := by
  rw [hAlpha_def, Polynomial.jacobiNormSq_zero_eq hα hα, two_mul]

/-- Explicit Gamma-function formula for `h_k^{(α)}` when `k ≠ 0 ∨ 2 * α + 1 ≠ 0`. -/
theorem hAlpha_eq {α : ℝ} (hα : -1 < α) {k : ℕ} (hk : k ≠ 0 ∨ 2 * α + 1 ≠ 0) :
    hAlpha α k = (2 : ℝ) ^ (2 * α + 1) * (Real.Gamma (k + α + 1)) ^ 2 /
      ((k.factorial : ℝ) * (2 * (k : ℝ) + 2 * α + 1) * Real.Gamma (k + 2 * α + 1)) := by
  have hk' : k ≠ 0 ∨ α + α + 1 ≠ 0 := hk.imp_right fun h ↦ by
    intro h2; apply h; linarith
  rw [hAlpha_def, Polynomial.jacobiNormSq_eq hα hα k hk']
  have h1 : α + α + 1 = 2 * α + 1 := by ring
  have h2 : (k : ℝ) + α + α + 1 = (k : ℝ) + 2 * α + 1 := by ring
  have h3 : 2 * (k : ℝ) + α + α + 1 = 2 * (k : ℝ) + 2 * α + 1 := by ring
  rw [h1, h2, h3]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Orthonormal symmetric Jacobi polynomial `\widetilde{P}_k^{(α)}`. -/
def pTilde (α : ℝ) (k : ℕ) : ℝ[X] :=
  Polynomial.orthonormalJacobiPoly α α k

/-- Unfolding equation for `pTilde`. -/
theorem pTilde_def (α : ℝ) (k : ℕ) : pTilde α k = Polynomial.orthonormalJacobiPoly α α k := by
  unfold pTilde; rfl

@[simp]
theorem pTilde_eval (α : ℝ) (k : ℕ) (x : ℝ) :
    (pTilde α k).eval x =
      (Real.sqrt (hAlpha α k))⁻¹ * (Polynomial.jacobiPoly ℝ α α k).eval x := by
  rw [pTilde_def, hAlpha_def, Polynomial.orthonormalJacobiPoly_def]
  simp

/-- Constant `C(α) = (π / e² * (α + 3/4))^(1/4)` from Lemma 2 and Proposition 1. -/
def CAlpha (α : ℝ) : ℝ :=
  (Real.pi / Real.exp 2 * (α + 3 / 4)) ^ (1 / 4 : ℝ)

/-- Unfolding equation for `CAlpha`. -/
theorem CAlpha_def (α : ℝ) :
    CAlpha α = (Real.pi / Real.exp 2 * (α + 3 / 4)) ^ (1 / 4 : ℝ) := by
  unfold CAlpha; rfl

/-- Constant `η_α = π^(1/4) * e^(α + 3/4) / √2` from Corollary 1. -/
def etaAlpha (α : ℝ) : ℝ :=
  Real.pi ^ (1 / 4 : ℝ) * Real.exp (α + 3 / 4) / Real.sqrt 2

/-- Unfolding equation for `etaAlpha`. -/
theorem etaAlpha_def (α : ℝ) :
    etaAlpha α = Real.pi ^ (1 / 4 : ℝ) * Real.exp (α + 3 / 4) / Real.sqrt 2 := by
  unfold etaAlpha; rfl

/-- Constant `D(N, α)` from Lemma 4 (`Lm1:Bounds`). -/
def DConst (N : ℕ) (α : ℝ) : ℝ :=
  if α = -(1 / 2 : ℝ) then 2
  else Real.pi ^ (3 / 4 : ℝ) * (N : ℝ) ^ (α + 1 / 2) * Real.exp (α + 3 / 4)

/-- Unfolding equation for `DConst`. -/
theorem DConst_def (N : ℕ) (α : ℝ) :
    DConst N α = if α = -(1 / 2 : ℝ) then 2
      else Real.pi ^ (3 / 4 : ℝ) * (N : ℝ) ^ (α + 1 / 2) * Real.exp (α + 3 / 4) := by
  unfold DConst; rfl

/-- Value of `DConst N (-(1 / 2))`. -/
theorem DConst_neg_half (N : ℕ) : DConst N (-(1 / 2 : ℝ)) = 2 := by
  rw [DConst_def, ite_eq_left_iff]
  intro h; exact absurd rfl h

/-- Value of `DConst N α` when `α ≠ -(1 / 2)`. -/
theorem DConst_of_ne_neg_half (N : ℕ) {α : ℝ} (hα : α ≠ -(1 / 2 : ℝ)) :
    DConst N α = Real.pi ^ (3 / 4 : ℝ) * (N : ℝ) ^ (α + 1 / 2) * Real.exp (α + 3 / 4) := by
  rw [DConst_def, ite_eq_right_iff]
  intro h; exact absurd h hα

/-! ### 2. Symmetric Beta Sampling Measures and Product L² Spaces -/

/-- Normalized symmetric Jacobi probability measure `(h_0^{(α)})⁻¹ w_α(x) dx` on `[-1, 1]`. -/
def symmJacobiProbMeasure (α : ℝ) : Measure ℝ :=
  ENNReal.ofReal (hAlpha α 0)⁻¹ • Polynomial.jacobiMeasure α α

/-- Unfolding equation for `symmJacobiProbMeasure`. -/
theorem symmJacobiProbMeasure_def (α : ℝ) :
    symmJacobiProbMeasure α = ENNReal.ofReal (hAlpha α 0)⁻¹ • Polynomial.jacobiMeasure α α := by
  unfold symmJacobiProbMeasure; rfl

/-- `symmJacobiProbMeasure α` is a probability measure for `-1 < α`. -/
theorem isProbabilityMeasure_symmJacobiProbMeasure {α : ℝ} (hα : -1 < α) :
    IsProbabilityMeasure (symmJacobiProbMeasure α) := by
  refine ⟨?_⟩
  let _ : IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  have hpos : 0 < hAlpha α 0 := hAlpha_pos hα 0
  have hint : ∫ _, (1 : ℝ) ∂Polynomial.jacobiMeasure α α = hAlpha α 0 := by
    rw [Polynomial.integral_jacobiMeasure_eq_intervalIntegral, hAlpha_def,
      Polynomial.jacobiNormSq_def]
    simp
  have hmeas : Polynomial.jacobiMeasure α α Set.univ = ENNReal.ofReal (hAlpha α 0) := by
    have heq := MeasureTheory.integral_const (1 : ℝ) (μ := Polynomial.jacobiMeasure α α)
    rw [smul_eq_mul, mul_one, hint] at heq
    have hnn : (Polynomial.jacobiMeasure α α).real Set.univ = hAlpha α 0 := heq.symm
    rw [MeasureTheory.measureReal_def] at hnn
    rw [← hnn, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
  rw [symmJacobiProbMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    hmeas, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one]

/-- Integral against `symmJacobiProbMeasure α`. -/
theorem integral_symmJacobiProbMeasure {α : ℝ} (hα : -1 < α) (f : ℝ → ℝ) :
    ∫ x, f x ∂(symmJacobiProbMeasure α) =
      (hAlpha α 0)⁻¹ * ∫ x, f x ∂(Polynomial.jacobiMeasure α α) := by
  have hpos : 0 < hAlpha α 0 := hAlpha_pos hα 0
  rw [symmJacobiProbMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul]

/-- The affine map `t ↦ 2 * t - 1` pushes `Beta(α + 1, α + 1)` forward to
`symmJacobiProbMeasure α`. -/
theorem map_two_mul_sub_one_betaMeasure {α : ℝ} (hα : -1 < α) :
    (ProbabilityTheory.betaMeasure (α + 1) (α + 1)).map (fun t : ℝ ↦ 2 * t - 1) =
      symmJacobiProbMeasure α := by
  have hpos : 0 < α + 1 := by linarith
  have hbpos : 0 < ProbabilityTheory.beta (α + 1) (α + 1) :=
    ProbabilityTheory.beta_pos hpos hpos
  let _ : IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  let _ : IsProbabilityMeasure (symmJacobiProbMeasure α) :=
    isProbabilityMeasure_symmJacobiProbMeasure hα
  let _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure (α + 1) (α + 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta hpos hpos
  refine Measure.ext fun s hs ↦ ?_
  have hm_pre : MeasurableSet ((fun t : ℝ ↦ 2 * t - 1) ⁻¹' s) :=
    (by fun_prop : Continuous _).measurable hs
  have hne1 : ((ProbabilityTheory.betaMeasure (α + 1) (α + 1)).map
      (fun t : ℝ ↦ 2 * t - 1)) s ≠ ⊤ := by
    rw [Measure.map_apply (by fun_prop) hs]
    exact measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hne1 (measure_ne_top _ _)]
  rw [Measure.map_apply (by fun_prop) hs]
  let f : ℝ → ℝ := s.indicator 1
  have hlhs : ((ProbabilityTheory.betaMeasure (α + 1) (α + 1))
      ((fun t : ℝ ↦ 2 * t - 1) ⁻¹' s)).toReal =
      ∫ t, f (2 * t - 1) ∂ProbabilityTheory.betaMeasure (α + 1) (α + 1) := by
    rw [← MeasureTheory.measureReal_def, ← MeasureTheory.integral_indicator_one hm_pre]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    rfl
  have hrhs : (symmJacobiProbMeasure α s).toReal =
      (hAlpha α 0)⁻¹ * ∫ x, f x ∂Polynomial.jacobiMeasure α α := by
    rw [← MeasureTheory.measureReal_def, ← MeasureTheory.integral_indicator_one hs,
      integral_symmJacobiProbMeasure hα]
  rw [hlhs, hrhs]
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hpos hpos, smul_eq_mul,
    Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
  have hIoo : ∫ t in Set.Ioo (0 : ℝ) 1,
      (t ^ (α + 1 - 1) * (1 - t) ^ (α + 1 - 1)) • f (2 * t - 1) =
      ∫ t in (0 : ℝ)..1, (t ^ α * (1 - t) ^ α) * f (2 * t - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp [smul_eq_mul]
  rw [hIoo]
  have hcov : ∫ t in (0 : ℝ)..1, (t ^ α * (1 - t) ^ α) * f (2 * t - 1) =
      (2 : ℝ) ^ (-(2 * α + 1)) * ∫ x in (-1 : ℝ)..1,
        Polynomial.jacobiWeight α α x * f x := by
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun x : ℝ ↦ ((1 + x) / 2) ^ α * ((1 - x) / 2) ^ α * f x)
      (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (by norm_num) (1 : ℝ)
    simp only [mul_zero, zero_sub, mul_one, smul_eq_mul] at hsub
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at hsub
    have hmatch : ∫ x in (0 : ℝ)..1, (x ^ α * (1 - x) ^ α) * f (2 * x - 1) =
        ∫ x in (0 : ℝ)..1, ((1 + (2 * x - 1)) / 2) ^ α *
          ((1 - (2 * x - 1)) / 2) ^ α * f (2 * x - 1) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 1; congr 1 <;> ring_nf
    rw [hmatch, hsub]
    have hneg : ∫ x in (-1 : ℝ)..1, ((1 + x) / 2) ^ α * ((1 - x) / 2) ^ α * f x =
        (2 : ℝ) ^ (-(2 * α)) * ∫ x in (-1 : ℝ)..1,
          Polynomial.jacobiWeight α α x * f x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [Polynomial.jacobiWeight_def]
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      have hx1 : 0 ≤ 1 + x := by linarith [hx.1]
      rw [Real.div_rpow hx1 (by norm_num), Real.div_rpow h1x (by norm_num)]
      have hpow : ((2 : ℝ) ^ α)⁻¹ * ((2 : ℝ) ^ α)⁻¹ = (2 : ℝ) ^ (-(2 * α)) := by
        rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
        ring_nf
      calc
        (1 + x) ^ α / (2 : ℝ) ^ α * ((1 - x) ^ α / (2 : ℝ) ^ α) * f x
          = ((2 : ℝ) ^ α)⁻¹ * ((2 : ℝ) ^ α)⁻¹ * ((1 - x) ^ α * (1 + x) ^ α * f x) := by ring
        _ = (2 : ℝ) ^ (-(2 * α)) * ((1 - x) ^ α * (1 + x) ^ α * f x) := by rw [hpow]
    rw [hneg]
    have hexp : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(2 * α)) = (2 : ℝ) ^ (-(2 * α + 1)) := by
      rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]
      ring_nf
    linear_combination (∫ x in (-1 : ℝ)..1, Polynomial.jacobiWeight α α x * f x) * hexp
  rw [hcov, hAlpha_zero_eq hα]
  have h2pow : (2 : ℝ) ^ (-(2 * α + 1)) = ((2 : ℝ) ^ (2 * α + 1))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  rw [h2pow]
  field_simp [hbpos.ne']

/-- Product symmetric Jacobi weight `\pmb w_α(x) = ∏ i, jacobiWeight α α (x i)`. -/
def prodJacobiWeight (d : ℕ) (α : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, Polynomial.jacobiWeight α α (x i)

/-- Unfolding equation for `prodJacobiWeight`. -/
theorem prodJacobiWeight_def (d : ℕ) (α : ℝ) (x : Fin d → ℝ) :
    prodJacobiWeight d α x = ∏ i : Fin d, Polynomial.jacobiWeight α α (x i) := by
  unfold prodJacobiWeight; rfl

/-- `d`-fold product Jacobi measure on `Fin d → ℝ`. -/
@[expose] def prodJacobiMeasure (d : ℕ) (α : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ Polynomial.jacobiMeasure α α)

/-- Unfolding equation for `prodJacobiMeasure`. -/
theorem prodJacobiMeasure_def (d : ℕ) (α : ℝ) :
    prodJacobiMeasure d α = Measure.pi (fun _ : Fin d ↦ Polynomial.jacobiMeasure α α) := rfl

/-- `prodJacobiMeasure d α` is a finite measure for `-1 < α`. -/
theorem isFiniteMeasure_prodJacobiMeasure (d : ℕ) {α : ℝ} (hα : -1 < α) :
    IsFiniteMeasure (prodJacobiMeasure d α) := by
  let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  rw [prodJacobiMeasure_def]
  infer_instance

/-- `d`-fold product symmetric Beta probability measure on `[-1, 1]^d`. -/
@[expose] def prodJacobiProbMeasure (d : ℕ) (α : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ symmJacobiProbMeasure α)

/-- Unfolding equation for `prodJacobiProbMeasure`. -/
theorem prodJacobiProbMeasure_def (d : ℕ) (α : ℝ) :
    prodJacobiProbMeasure d α = Measure.pi (fun _ : Fin d ↦ symmJacobiProbMeasure α) := rfl

/-- `prodJacobiProbMeasure d α` is a probability measure for `-1 < α`. -/
theorem isProbabilityMeasure_prodJacobiProbMeasure (d : ℕ) {α : ℝ} (hα : -1 < α) :
    IsProbabilityMeasure (prodJacobiProbMeasure d α) := by
  let _ : ∀ _ : Fin d, IsProbabilityMeasure (symmJacobiProbMeasure α) :=
    fun _ ↦ isProbabilityMeasure_symmJacobiProbMeasure hα
  rw [prodJacobiProbMeasure_def]
  infer_instance

/-- Relation between `prodJacobiProbMeasure` and `prodJacobiMeasure`:
`prodJacobiProbMeasure d α = (h_0^{(α)})^{-d} • prodJacobiMeasure d α`. -/
theorem prodJacobiProbMeasure_eq_smul (d : ℕ) {α : ℝ} (hα : -1 < α) :
    prodJacobiProbMeasure d α =
      ENNReal.ofReal ((hAlpha α 0) ^ d)⁻¹ • prodJacobiMeasure d α := by
  let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  let _ : ∀ _ : Fin d, IsProbabilityMeasure (symmJacobiProbMeasure α) :=
    fun _ ↦ isProbabilityMeasure_symmJacobiProbMeasure hα
  have hpos : 0 < hAlpha α 0 := hAlpha_pos hα 0
  rw [prodJacobiProbMeasure_def, prodJacobiMeasure_def]
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.pi_pi]
  have hterm : ∀ i : Fin d, symmJacobiProbMeasure α (s i) =
      ENNReal.ofReal (hAlpha α 0)⁻¹ * Polynomial.jacobiMeasure α α (s i) := by
    intro i
    rw [symmJacobiProbMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (inv_nonneg.mpr hpos.le), inv_pow]

/-- Integral against `prodJacobiProbMeasure d α`. -/
theorem integral_prodJacobiProbMeasure (d : ℕ) {α : ℝ} (hα : -1 < α)
    (f : (Fin d → ℝ) → ℝ) :
    ∫ x, f x ∂(prodJacobiProbMeasure d α) =
      ((hAlpha α 0) ^ d)⁻¹ * ∫ x, f x ∂(prodJacobiMeasure d α) := by
  have hpos : 0 < hAlpha α 0 := hAlpha_pos hα 0
  rw [prodJacobiProbMeasure_eq_smul d hα, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos hpos d).le), smul_eq_mul]

/-- Weighted inner product `⟪f, g⟫_α` on `L^2(I^d, w_α)`. -/
def weightedL2Inner (d : ℕ) (α : ℝ) (f g : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, f x * g x ∂(prodJacobiMeasure d α)

/-- Unfolding equation for `weightedL2Inner`. -/
theorem weightedL2Inner_def (d : ℕ) (α : ℝ) (f g : (Fin d → ℝ) → ℝ) :
    weightedL2Inner d α f g = ∫ x, f x * g x ∂(prodJacobiMeasure d α) := by
  unfold weightedL2Inner; rfl

/-- Weighted squared L² norm `‖f‖_α^2`. -/
def weightedL2NormSq (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, f x ^ 2 ∂(prodJacobiMeasure d α)

/-- Unfolding equation for `weightedL2NormSq`. -/
theorem weightedL2NormSq_def (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    weightedL2NormSq d α f = ∫ x, f x ^ 2 ∂(prodJacobiMeasure d α) := by
  unfold weightedL2NormSq; rfl

/-- Weighted L² norm `‖f‖_α = √(∫ f^2 d μ_α)`. -/
def weightedL2Norm (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (weightedL2NormSq d α f)

/-- Unfolding equation for `weightedL2Norm`. -/
theorem weightedL2Norm_def (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    weightedL2Norm d α f = Real.sqrt (weightedL2NormSq d α f) := by
  unfold weightedL2Norm; rfl

/-! ### 3. ANOVA-Type Jacobi Basis, Index Sets, and Polynomial Subspace -/

/-- Multivariate orthonormal Jacobi basis polynomial
`Φ_{u, k}^{(α)}(x) = ∏ i, \widetilde P_{k_i}^{(α)}(x_i)`. -/
def anovaProdPoly (d : ℕ) (α : ℝ) (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (pTilde α (k i)).eval (x i)

/-- Unfolding equation for `anovaProdPoly`. -/
theorem anovaProdPoly_def (d : ℕ) (α : ℝ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    anovaProdPoly d α k x = ∏ i : Fin d, (pTilde α (k i)).eval (x i) := by
  unfold anovaProdPoly; rfl

/-- `Φ_0^{(α)}(x) = (h_0^{(α)})^(-d/2)`. -/
theorem anovaProdPoly_zero {d : ℕ} {α : ℝ} (_hα : -1 < α) (x : Fin d → ℝ) :
    anovaProdPoly d α 0 x = (Real.sqrt (hAlpha α 0))⁻¹ ^ d := by
  rw [anovaProdPoly_def]
  have hz : ∀ i : Fin d, (pTilde α 0).eval (x i) = (Real.sqrt (hAlpha α 0))⁻¹ := by
    intro i
    simp [pTilde_eval, Polynomial.jacobiPoly_zero]
  simp [hz]

/-- ANOVA factorization of `Φ_k^{(α)}` over `u = Function.coeffSupp k`. -/
theorem anovaProdPoly_eq_prod_coeffSupp {d : ℕ} {α : ℝ} (_hα : -1 < α) (k : Fin d → ℕ)
    (x : Fin d → ℝ) :
    anovaProdPoly d α k x =
      (Real.sqrt (hAlpha α 0))⁻¹ ^ (d - (Function.coeffSupp k).card) *
        ∏ i ∈ Function.coeffSupp k, (pTilde α (k i)).eval (x i) := by
  rw [anovaProdPoly_def, ← Finset.prod_mul_prod_compl (Function.coeffSupp k)]
  have hcomp : ∏ i ∈ (Function.coeffSupp k)ᶜ, (pTilde α (k i)).eval (x i) =
      (Real.sqrt (hAlpha α 0))⁻¹ ^ (d - (Function.coeffSupp k).card) := by
    have hterm : ∀ i ∈ (Function.coeffSupp k)ᶜ,
        (pTilde α (k i)).eval (x i) = (Real.sqrt (hAlpha α 0))⁻¹ := by
      intro i hi
      simp only [Finset.mem_compl, Function.mem_coeffSupp_iff, not_not] at hi
      simp [hi, pTilde_eval, Polynomial.jacobiPoly_zero]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [hcomp, mul_comm]

/-- Multivariate Jacobi basis element in `Lp ℝ 2 (prodJacobiMeasure d α)`. -/
def anovaBasisVec {d : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin d → ℕ) :
    Lp ℝ 2 (prodJacobiMeasure d α) :=
  let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  TauCeti.piHilbertBasis (fun _ : Fin d ↦ Polynomial.jacobiHilbertBasis ℝ hα hα) k

/-- Unfolding equation for `anovaBasisVec`. -/
theorem anovaBasisVec_def {d : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin d → ℕ) :
    anovaBasisVec (d := d) hα k =
      let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
        fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
      TauCeti.piHilbertBasis (fun _ : Fin d ↦ Polynomial.jacobiHilbertBasis ℝ hα hα) k := by
  unfold anovaBasisVec; rfl

/-- Multi-indices `k : Fin d → ℕ` with exact nonzero support `u`: `F_u`. -/
def FSet (d : ℕ) (u : Finset (Fin d)) : Set (Fin d → ℕ) :=
  {k : Fin d → ℕ | Function.coeffSupp k = u}

@[simp]
theorem mem_FSet_iff {d : ℕ} {u : Finset (Fin d)} {k : Fin d → ℕ} :
    k ∈ FSet d u ↔ Function.coeffSupp k = u := by
  unfold FSet; rfl

/-- Finite index set `K_{N, p}` of multi-indices of support size `p` and `ℓ¹` norm `≤ N`. -/
def KNpFinset (d N p : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
    fun k ↦ (Function.coeffSupp k).card = p ∧ ∑ i : Fin d, k i ≤ N

@[simp]
theorem mem_KNpFinset_iff {d N p : ℕ} {k : Fin d → ℕ} :
    k ∈ KNpFinset d N p ↔ (Function.coeffSupp k).card = p ∧ ∑ i : Fin d, k i ≤ N := by
  unfold KNpFinset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hk i
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)).trans hk.2)

/-- Finite index set `K_{N, m, d}` of multi-indices with `|supp k| ≤ m` and `‖k‖₁ ≤ N`. -/
def KNmdFinset (d N m : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
    fun k ↦ (Function.coeffSupp k).card ≤ m ∧ ∑ i : Fin d, k i ≤ N

@[simp]
theorem mem_KNmdFinset_iff {d N m : ℕ} {k : Fin d → ℕ} :
    k ∈ KNmdFinset d N m ↔ (Function.coeffSupp k).card ≤ m ∧ ∑ i : Fin d, k i ≤ N := by
  unfold KNmdFinset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hk i
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)).trans hk.2)

/-- Dimension formula `M_{N,m,d} = ∑_{k=0}^m C(d, k) C(N, k)` from Proposition 2. -/
def MDim (N m d : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), d.choose k * N.choose k

/-- Unfolding equation for `MDim`. -/
theorem MDim_def (N m d : ℕ) :
    MDim N m d = ∑ k ∈ Finset.range (m + 1), d.choose k * N.choose k := by
  unfold MDim; rfl

/-- ANOVA-type multivariate Jacobi polynomial space `𝒫_{N,m,d}` in `((Fin d → ℝ) → ℝ)`. -/
def anovaPolySpace (d N m : ℕ) (α : ℝ) : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Submodule.span ℝ ((fun k ↦ anovaProdPoly d α k) '' (KNmdFinset d N m : Set (Fin d → ℕ)))

/-- Unfolding equation for `anovaPolySpace`. -/
theorem anovaPolySpace_def (d N m : ℕ) (α : ℝ) :
    anovaPolySpace d N m α =
      Submodule.span ℝ ((fun k ↦ anovaProdPoly d α k) '' (KNmdFinset d N m : Set (Fin d → ℕ))) := by
  unfold anovaPolySpace; rfl

/-- ANOVA-type multivariate Jacobi polynomial subspace `𝒫_{N,m,d}` inside `L²(I^d, w_α)`. -/
def anovaPolyLpSpace {d : ℕ} (N m : ℕ) {α : ℝ} (hα : -1 < α) :
    Submodule ℝ (Lp ℝ 2 (prodJacobiMeasure d α)) :=
  Submodule.span ℝ (anovaBasisVec (d := d) hα '' (KNmdFinset d N m : Set (Fin d → ℕ)))

/-- Unfolding equation for `anovaPolyLpSpace`. -/
theorem anovaPolyLpSpace_def {d : ℕ} (N m : ℕ) {α : ℝ} (hα : -1 < α) :
    anovaPolyLpSpace N m hα =
      Submodule.span ℝ (anovaBasisVec (d := d) hα '' (KNmdFinset d N m : Set (Fin d → ℕ))) := by
  unfold anovaPolyLpSpace; rfl

/-! ### 4. Least-Squares Design/Gram Matrices and Estimators -/

/-- Canonical enumeration `Fin (KNmdFinset d N m).card ≃ KNmdFinset d N m`. -/
def basisEnum (d N m : ℕ) : Fin (KNmdFinset d N m).card ≃ KNmdFinset d N m :=
  (KNmdFinset d N m).equivFin.symm

/-- Unfolding equation for `basisEnum`. -/
theorem basisEnum_def (d N m : ℕ) :
    basisEnum d N m = (KNmdFinset d N m).equivFin.symm := by
  unfold basisEnum; rfl

/-- Least-squares design matrix `F_{N,n,m}^{(α)}(i, j)`. -/
def designMatrix (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin (KNmdFinset d N m).card) ℝ :=
  Matrix.of fun i j ↦
    ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n) *
      anovaProdPoly d α (basisEnum d N m j).1 (X i)

@[simp]
theorem designMatrix_apply (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ)
    (i : Fin n) (j : Fin (KNmdFinset d N m).card) :
    designMatrix d N m n α X i j =
      ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n) *
        anovaProdPoly d α (basisEnum d N m j).1 (X i) := by
  unfold designMatrix; rfl

/-- Gram matrix `G_{N,n,m}^{(α)} = F^T F`. -/
def gramMatrix (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ) :
    Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ :=
  (designMatrix d N m n α X)ᵀ * designMatrix d N m n α X

/-- Unfolding equation for `gramMatrix`. -/
theorem gramMatrix_def (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ) :
    gramMatrix d N m n α X = (designMatrix d N m n α X)ᵀ * designMatrix d N m n α X := by
  unfold gramMatrix; rfl

/-- Entrywise formula for `gramMatrix` when `-1 < α` and `0 < n`. -/
theorem gramMatrix_apply (d N m : ℕ) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (X : Fin n → Fin d → ℝ) (i j : Fin (KNmdFinset d N m).card) :
    gramMatrix d N m n α X i j =
      ∑ p : Fin n, ((hAlpha α 0) ^ d / (n : ℝ)) *
        anovaProdPoly d α (basisEnum d N m i).1 (X p) *
        anovaProdPoly d α (basisEnum d N m j).1 (X p) := by
  have hpos_h : 0 < hAlpha α 0 := hAlpha_pos hα 0
  have hpos_n : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_h : (Real.sqrt (hAlpha α 0)) ^ d * (Real.sqrt (hAlpha α 0)) ^ d = (hAlpha α 0) ^ d := by
    rw [← mul_pow, Real.mul_self_sqrt hpos_h.le]
  have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hpos_n.le
  rw [gramMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.transpose_apply, designMatrix_apply]
  calc
    ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n *
        anovaProdPoly d α (basisEnum d N m i).1 (X p)) *
      ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n *
        anovaProdPoly d α (basisEnum d N m j).1 (X p))
      = ((Real.sqrt (hAlpha α 0)) ^ d * (Real.sqrt (hAlpha α 0)) ^ d) /
          (Real.sqrt n * Real.sqrt n) *
          anovaProdPoly d α (basisEnum d N m i).1 (X p) *
          anovaProdPoly d α (basisEnum d N m j).1 (X p) := by ring
    _ = ((hAlpha α 0) ^ d / (n : ℝ)) *
          anovaProdPoly d α (basisEnum d N m i).1 (X p) *
          anovaProdPoly d α (basisEnum d N m j).1 (X p) := by rw [hsq_h, hsq_n]

/-- Least-squares coefficient vector `\widehat{C}_{N,n,m}^{(α)}`. -/
def lsCoeffs (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) :
    Fin (KNmdFinset d N m).card → ℝ :=
  (gramMatrix d N m n α X)⁻¹ *ᵥ
    ((designMatrix d N m n α X)ᵀ *ᵥ
      fun i : Fin n ↦ ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n) * Y i)

/-- Unfolding equation for `lsCoeffs`. -/
theorem lsCoeffs_def (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) :
    lsCoeffs d N m n α X Y =
      (gramMatrix d N m n α X)⁻¹ *ᵥ
        ((designMatrix d N m n α X)ᵀ *ᵥ
          fun i : Fin n ↦ ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n) * Y i) := by
  unfold lsCoeffs; rfl

/-- Least-squares Jacobi–ANOVA regression estimator `\widehat{f}_{N,n,m}^{(α)}`. -/
def lsEstimator (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin (KNmdFinset d N m).card,
    lsCoeffs d N m n α X Y j * anovaProdPoly d α (basisEnum d N m j).1 x

/-- Unfolding equation for `lsEstimator`. -/
theorem lsEstimator_def (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ)
    (x : Fin d → ℝ) :
    lsEstimator d N m n α X Y x =
      ∑ j : Fin (KNmdFinset d N m).card,
        lsCoeffs d N m n α X Y j * anovaProdPoly d α (basisEnum d N m j).1 x := by
  unfold lsEstimator; rfl

/-- Sign factor used in the truncated estimator (`1` if `x ≥ 0`, `-1` if `x < 0`). -/
def truncSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Unfolding equation for `truncSign`. -/
theorem truncSign_def (x : ℝ) : truncSign x = if 0 ≤ x then 1 else -1 := by
  unfold truncSign; rfl

/-- Truncated Jacobi–ANOVA regression estimator `\widehat{F}_{N,n,m}^{(α)}`. -/
def truncEstimator (K_f : ℝ) (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ)
    (Y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  truncSign (lsEstimator d N m n α X Y x) * min K_f (|lsEstimator d N m n α X Y x|)

/-- Unfolding equation for `truncEstimator`. -/
theorem truncEstimator_def (K_f : ℝ) (d N m n : ℕ) (α : ℝ) (X : Fin n → Fin d → ℝ)
    (Y : Fin n → ℝ) (x : Fin d → ℝ) :
    truncEstimator K_f d N m n α X Y x =
      truncSign (lsEstimator d N m n α X Y x) * min K_f (|lsEstimator d N m n α X Y x|) := by
  unfold truncEstimator; rfl

/-! ### 5. Periodic Weighted Sobolev/Wiener Spaces and ANOVA Truncations -/

/-- Natural projection from `ℝ^d` to the `d`-dimensional unit torus `UnitAddTorus (Fin d)`. -/
def torusEmbed (d : ℕ) (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i ↦ (x i : UnitAddCircle)

/-- Unfolding equation for `torusEmbed`. -/
theorem torusEmbed_def (d : ℕ) (x : Fin d → ℝ) :
    torusEmbed d x = fun i ↦ (x i : UnitAddCircle) := by
  unfold torusEmbed; rfl

@[simp]
theorem torusEmbed_apply (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    torusEmbed d x i = (x i : UnitAddCircle) := by
  unfold torusEmbed; rfl

/-- Sobolev weight `w^{(s)}(p) = ∏ j, (1 + |p_j|)^s` on `ℤ^d`. -/
def sobolevWeight (d : ℕ) (s : ℝ) (p : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, (1 + |(p j : ℝ)|) ^ s

/-- Unfolding equation for `sobolevWeight`. -/
theorem sobolevWeight_def (d : ℕ) (s : ℝ) (p : Fin d → ℤ) :
    sobolevWeight d s p = ∏ j : Fin d, (1 + |(p j : ℝ)|) ^ s := by
  unfold sobolevWeight; rfl

/-- Positivity of `sobolevWeight`. -/
theorem sobolevWeight_pos (d : ℕ) (s : ℝ) (p : Fin d → ℤ) : 0 < sobolevWeight d s p := by
  rw [sobolevWeight_def]
  exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (by positivity) s

/-- Lower bound `1 ≤ sobolevWeight d s p` for `0 ≤ s`. -/
theorem one_le_sobolevWeight (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (p : Fin d → ℤ) :
    1 ≤ sobolevWeight d s p := by
  rw [sobolevWeight_def]
  classical
  have hterm : ∀ j : Fin d, (1 : ℝ) ≤ (1 + |(p j : ℝ)|) ^ s := fun j ↦
    Real.one_le_rpow (by linarith [abs_nonneg (p j : ℝ)]) hs
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
      rw [Finset.prod_insert hj]
      exact one_le_mul_of_one_le_of_one_le (hterm j) ih

/-- Fourier coefficient `a_p(f)` on `UnitAddTorus (Fin d)`. -/
def torusFourierCoeff {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ) (p : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff f p

/-- Unfolding equation for `torusFourierCoeff`. -/
theorem torusFourierCoeff_def {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ) (p : Fin d → ℤ) :
    torusFourierCoeff f p = UnitAddTorus.mFourierCoeff f p := by
  unfold torusFourierCoeff; rfl

/-- Squared weighted Sobolev norm `∑_p w^{(s)}(p)^2 |a_p(f)|^2`. -/
def sobolevNormSq (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) : ℝ :=
  ∑' p : Fin d → ℤ, sobolevWeight d s p ^ 2 * ‖torusFourierCoeff f p‖ ^ 2

/-- Unfolding equation for `sobolevNormSq`. -/
theorem sobolevNormSq_def (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    sobolevNormSq d s f =
      ∑' p : Fin d → ℤ, sobolevWeight d s p ^ 2 * ‖torusFourierCoeff f p‖ ^ 2 := by
  unfold sobolevNormSq; rfl

/-- Weighted Sobolev norm `‖f‖_{H^s(I^d)} = √(∑_p w^{(s)}(p)^2 |a_p(f)|^2)`.
Note: repairs the missing square root in `Def 1` (`\label{weighted_Sobolev}`, line 1088). -/
def sobolevNorm (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) : ℝ :=
  Real.sqrt (sobolevNormSq d s f)

/-- Unfolding equation for `sobolevNorm`. -/
theorem sobolevNorm_def (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    sobolevNorm d s f = Real.sqrt (sobolevNormSq d s f) := by
  unfold sobolevNorm; rfl

/-- Membership predicate `f ∈ H^s(I^d)` for the weighted Sobolev space. -/
def MemWeightedSobolev (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) : Prop :=
  Summable fun p : Fin d → ℤ ↦ sobolevWeight d s p ^ 2 * ‖torusFourierCoeff f p‖ ^ 2

/-- Unfolding equation for `MemWeightedSobolev`. -/
theorem memWeightedSobolev_iff (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    MemWeightedSobolev d s f ↔
      Summable fun p : Fin d → ℤ ↦ sobolevWeight d s p ^ 2 * ‖torusFourierCoeff f p‖ ^ 2 := by
  unfold MemWeightedSobolev; rfl

/-- Weighted Wiener algebra norm `‖f‖_{\mathcal{A}^s(I^d)} = ∑_p w^{(s)}(p) |a_p(f)|`. -/
def wienerWeightNorm (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) : ℝ :=
  ∑' p : Fin d → ℤ, sobolevWeight d s p * ‖torusFourierCoeff f p‖

/-- Unfolding equation for `wienerWeightNorm`. -/
theorem wienerWeightNorm_def (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    wienerWeightNorm d s f =
      ∑' p : Fin d → ℤ, sobolevWeight d s p * ‖torusFourierCoeff f p‖ := by
  unfold wienerWeightNorm; rfl

/-- Membership predicate `f ∈ \mathcal{A}^s(I^d)` for the weighted Wiener algebra. -/
def MemWeightedWiener (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) : Prop :=
  Summable fun p : Fin d → ℤ ↦ sobolevWeight d s p * ‖torusFourierCoeff f p‖

/-- Unfolding equation for `MemWeightedWiener`. -/
theorem memWeightedWiener_iff (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    MemWeightedWiener d s f ↔
      Summable fun p : Fin d → ℤ ↦ sobolevWeight d s p * ‖torusFourierCoeff f p‖ := by
  unfold MemWeightedWiener; rfl

/-- Pointwise periodic ANOVA term `f_u(x) = ∑'_{p ∈ F_u} a_p(f) e^{2π i p · x}` on `𝕋^d`. -/
def torusAnovaTermFun (d : ℕ) (u : Finset (Fin d)) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u},
    torusFourierCoeff f p.1 * UnitAddTorus.mFourier p.1 x

/-- Unfolding equation for `torusAnovaTermFun`. -/
theorem torusAnovaTermFun_def (d : ℕ) (u : Finset (Fin d)) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    torusAnovaTermFun d u f x =
      ∑' p : {p : Fin d → ℤ // Function.coeffSupp p = u},
        torusFourierCoeff f p.1 * UnitAddTorus.mFourier p.1 x := by
  unfold torusAnovaTermFun; rfl

/-- Pointwise periodic truncated ANOVA sum `T_m(f) = ∑_{|u| ≤ m} f_u` on `𝕋^d`. -/
def torusAnovaTruncFun (d m : ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m), torusAnovaTermFun d u f x

/-- Unfolding equation for `torusAnovaTruncFun`. -/
theorem torusAnovaTruncFun_def (d m : ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    torusAnovaTruncFun d m f x =
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m),
        torusAnovaTermFun d u f x := by
  unfold torusAnovaTruncFun; rfl

/-- Multivariate Jacobi expansion coefficient `C_{k, u}(f) = ⟪f, Φ_k^{(α)}⟫_α`. -/
def jacobiCoeff {d : ℕ} (α : ℝ) (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℕ) : ℂ :=
  ∫ x, f x * ((anovaProdPoly d α k x : ℝ) : ℂ) ∂(prodJacobiMeasure d α)

/-- Unfolding equation for `jacobiCoeff`. -/
theorem jacobiCoeff_def {d : ℕ} (α : ℝ) (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℕ) :
    jacobiCoeff α f k =
      ∫ x, f x * ((anovaProdPoly d α k x : ℝ) : ℂ) ∂(prodJacobiMeasure d α) := by
  unfold jacobiCoeff; rfl

/-- Orthogonal projection `\Pi_{N,m}(f)` onto `𝒫_{N,m,d}`. -/
def jacobiProj {d : ℕ} (N m : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ k ∈ KNmdFinset d N m, jacobiCoeff α f k * ((anovaProdPoly d α k x : ℝ) : ℂ)

/-- Unfolding equation for `jacobiProj`. -/
theorem jacobiProj_def {d : ℕ} (N m : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    jacobiProj N m α f x =
      ∑ k ∈ KNmdFinset d N m, jacobiCoeff α f k * ((anovaProdPoly d α k x : ℝ) : ℂ) := by
  unfold jacobiProj; rfl

/-- Real-valued multivariate Jacobi expansion coefficient `⟪f, Φ_k^{(α)}⟫_α`. -/
def jacobiCoeffReal {d : ℕ} (α : ℝ) (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℕ) : ℝ :=
  weightedL2Inner d α f (anovaProdPoly d α k)

/-- Unfolding equation for `jacobiCoeffReal`. -/
theorem jacobiCoeffReal_def {d : ℕ} (α : ℝ) (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℕ) :
    jacobiCoeffReal α f k = weightedL2Inner d α f (anovaProdPoly d α k) := by
  unfold jacobiCoeffReal; rfl

/-- Real-valued orthogonal projection `\Pi_{N,m}(f)` onto `𝒫_{N,m,d}`. -/
def jacobiProjReal {d : ℕ} (N m : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k ∈ KNmdFinset d N m, jacobiCoeffReal α f k * anovaProdPoly d α k x

/-- Unfolding equation for `jacobiProjReal`. -/
theorem jacobiProjReal_def {d : ℕ} (N m : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    jacobiProjReal N m α f x =
      ∑ k ∈ KNmdFinset d N m, jacobiCoeffReal α f k * anovaProdPoly d α k x := by
  unfold jacobiProjReal; rfl

end

end Papers.arxiv_2208_02891
