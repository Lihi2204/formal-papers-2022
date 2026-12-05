module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2209_07650.OrdinalPatterns
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Distributions.Categorical.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Distribution of Empirical Shannon Entropy (`arXiv:2209.07650`, Section 3.4)

This module formalizes Section 3.4 of Chagas, Frery, Gambini, Lucini, Ramos, and Rey
(*"Statistical Properties of the Entropy from Ordinal Patterns"*, `arXiv:2209.07650v1`):

1. **Univariate and Multivariate Delta Methods**: formalizes the first-order univariate and
   multivariate stochastic delta methods (`univariateDeltaMethod`, `multivariateDeltaMethod`)
   without requiring nonsingularity of the Jacobian matrix.
2. **Entropy component Jacobian and covariance matrix**: defines the coordinate map
   `entropyComponentMap x l = x l * Real.log (x l)`, proves its Fréchet differentiability on the
   strictly positive simplex with diagonal Jacobian `entropyJacobian p = Diag(ln p_l + 1)`,
   derives the asymptotic covariance matrix `entropyAsympCovMatrix p = B_p (D_p - p pᵀ) B_pᵀ`,
   proves positive semidefiniteness, and establishes the multivariate CLT
   `√n • (h(p̂ₙ) - h(p)) → N(0, Σ_p)`.
3. **Asymptotic variance and normality of empirical Shannon entropy**: defines the asymptotic
   variance rate `asymptoticEntropyRateVar p` and sample-size variance `asymptoticEntropyVar n p`,
   proves equivalence between the upper-triangular sum formula, the quadratic form `1ᵀ Σ_p 1 / n`,
   and the varentropy/centered second-moment expression `(∑ p_l (ln p_l)^2 - H(p)^2) / n`,
   characterizes when `asymptoticEntropyRateVar p = 0` (vanishing at uniform and Dirac
   distributions, strictly positive off uniformity on full-support simplices), and proves
   asymptotic normality and consistency of `H(p̂ₙ)` and normalized entropy `H(p̂ₙ) / ln k` for all
   i.i.d. categorical models.

## Main declarations

- `Papers.arxiv_2209_07650.univariateDeltaMethod`,
  `Papers.arxiv_2209_07650.multivariateDeltaMethod`: univariate and multivariate delta
  methods.
- `Papers.arxiv_2209_07650.entropyComponentMap`,
  `Papers.arxiv_2209_07650.entropyJacobian`,
  `Papers.arxiv_2209_07650.hasFDerivAt_entropyComponentMap`,
  `Papers.arxiv_2209_07650.entropyAsympCovMatrix`,
  `Papers.arxiv_2209_07650.posSemidef_entropyAsympCovMatrix`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_entropyComponents`: componentwise
  entropy delta method and asymptotic covariance matrix `Σ_p`.
- `Papers.arxiv_2209_07650.asymptoticEntropyRateVar`,
  `Papers.arxiv_2209_07650.asymptoticEntropyRateVarNNReal`,
  `Papers.arxiv_2209_07650.asymptoticEntropyVar`,
  `Papers.arxiv_2209_07650.asymptoticEntropyVar_eq_sum`,
  `Papers.arxiv_2209_07650.asymptoticEntropyRateVar_eq_zero_iff`,
  `Papers.arxiv_2209_07650.asymptoticEntropyRateVar_pos_of_pos_of_not_uniform`:
  asymptotic entropy variance and characterization of its zeros.
- `Papers.arxiv_2209_07650.tendstoInDistribution_shannonEntropy_clt`,
  `Papers.arxiv_2209_07650.tendsto_measureReal_shannonEntropy_sub_ge`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_normalizedEntropy_clt`,
  `Papers.arxiv_2209_07650.exists_asymptoticEntropy_clt_witness`: asymptotic normality,
  consistency, normalized entropy CLT, and non-vacuity witness.

## Source correspondence

- `main.tex` (`\label{Sec:Asymptotic}`, lines 292–388):
  - Univariate Delta Method Theorem 1 `\label{thm:delta_method}` (lines 296–300):
    `univariateDeltaMethod`.
  - Multivariate Delta Method Theorem 2 `\label{thm:delta_method_multi}` (lines 302–308):
    `multivariateDeltaMethod`, `multivariateDeltaMethod_square`.
  - Entropy component transformation & Jacobian Eqs. (19)–(23) (`\label{eq:hS_delta}`, lines
    320–356):
    `entropyComponentMap`, `entropyJacobian`, `hasFDerivAt_entropyComponentMap`,
    `entropyAsympCovMatrix`, `entropyAsympCovMatrix_eq_mul`, `posSemidef_entropyAsympCovMatrix`,
    `tendstoInDistribution_entropyComponents`.
  - Asymptotic distribution & variance of `H(p̂)` and `H(p̂) / ln k` Eqs. (25)–(26)
    (`\label{Eq:AsymptoticDistributionH}`, lines 370–388):
    `asymptoticEntropyRateVar`, `asymptoticEntropyVar`, `asymptoticEntropyVar_eq_sum`,
    `tendstoInDistribution_shannonEntropy_clt`, `tendstoInDistribution_normalizedEntropy_clt`.

## Formalization Notes

- In Theorem 2 (`\label{thm:delta_method_multi}`, line 304), non-singularity of the Jacobian `B`
  is assumed; our formalization drops this unneeded hypothesis so the theorem applies even when
  `p_l = e⁻¹` for some `l`.
- In Eq. (18) (`\label{eq:CovMulti}`, line 314), the off-diagonal entry of `D_p - p pᵀ` omits
  its negative sign; Eq. (21) (`\label{eq:cov_deltaS}`, line 339) restores the negative sign,
  matching `entropyAsympCovMatrix_offDiag`.
-/

@[expose] public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2209_07650

/-! ### 1. Univariate and Multivariate Delta Methods -/

section DeltaMethods

/-- **Univariate Delta Method** (`thm:delta_method`): if `√n (X_n - θ)` converges in distribution to
a centered Gaussian `N(0, v)` and `h : ℝ → ℝ` has derivative `h'θ` at `θ`, then
`√n (h(X_n) - h(θ))` converges in distribution to `N(0, v * (h'θ)^2)`. -/
theorem univariateDeltaMethod {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ω''] {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ} {h : ℝ → ℝ} {θ h'θ : ℝ} {v : ℝ≥0}
    (hX_aem : ∀ n, AEMeasurable (fun ω ↦ h (X n ω)) P)
    (hh : HasDerivAt h h'θ θ)
    (hXZ : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (X n ω - θ)) atTop Z
      (fun _ ↦ P) P')
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hW : HasLaw W (gaussianReal 0 ⟨(v : ℝ) * h'θ ^ 2, mul_nonneg v.coe_nonneg (sq_nonneg _)⟩)
      P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (h (X n ω) - h θ)) atTop W
      (fun _ ↦ P) P'' := by
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hfderiv : HasFDerivAt h (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h'θ) θ :=
    hh.hasFDerivAt
  have hdelta := hXZ.smul_sub_of_hasFDerivAt hr hX_aem hfderiv
  have hmapZ : P'.map (fun ω' ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h'θ (Z ω')) =
      gaussianReal 0 ⟨(v : ℝ) * h'θ ^ 2, mul_nonneg v.coe_nonneg (sq_nonneg _)⟩ := by
    have hfun : (fun ω' ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h'θ (Z ω')) =
        fun ω' ↦ h'θ * Z ω' := by
      ext ω'; simp [mul_comm]
    rw [hfun]
    have hmul := (gaussianReal_const_mul hZ h'θ).map_eq
    simp only [mul_zero] at hmul
    rw [hmul]
    congr 1
    exact NNReal.coe_injective (mul_comm _ _)
  have hpm : (⟨P'.map (fun ω' ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h'θ (Z ω')),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P''.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmapZ.trans hW.map_eq.symm)
  exact ⟨hdelta.forall_aemeasurable, hW.aemeasurable, hpm ▸ hdelta.tendsto⟩

/-- **Multivariate Delta Method** (`thm:delta_method_multi`, rectangular Jacobian): if
`√n • (X_n - θ)` converges in distribution to `multivariateGaussian 0 S` (`S.PosSemidef`) and
`h : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` has Jacobian matrix `B : Matrix κ ι ℝ` at `θ`, then
`√n • (h(X_n) - h(θ))` converges in distribution to `multivariateGaussian 0 (B * S * Bᵀ)`
(including singular `B` or singular `S`). -/
theorem multivariateDeltaMethod {ι κ Ω Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {h : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {B : Matrix κ ι ℝ}
    {W : Ω'' → EuclideanSpace ℝ κ}
    (hS : S.PosSemidef)
    (hXZ : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (X n ω - θ)) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hhX : ∀ n, AEMeasurable (fun ω ↦ h (X n ω)) P)
    (hh : HasFDerivAt h (LinearMap.toContinuousLinearMap B.toEuclideanLin) θ)
    (hW : HasLaw W (multivariateGaussian 0 (B * S * B.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (h (X n ω) - h θ)) atTop W
      (fun _ ↦ P) P'' :=
  ProbabilityTheory.tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hS (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hXZ hZ hhX hh hW

/-- Square-Jacobian specialization of `multivariateDeltaMethod` using `Matrix.toEuclideanCLM`. -/
theorem multivariateDeltaMethod_square {ι Ω Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {S B : Matrix ι ι ℝ}
    {h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {W : Ω'' → EuclideanSpace ℝ ι}
    (hS : S.PosSemidef)
    (hXZ : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (X n ω - θ)) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hhX : ∀ n, AEMeasurable (fun ω ↦ h (X n ω)) P)
    (hh : HasFDerivAt h (Matrix.toEuclideanCLM (𝕜 := ℝ) B) θ)
    (hW : HasLaw W (multivariateGaussian 0 (B * S * B.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (h (X n ω) - h θ)) atTop W
      (fun _ ↦ P) P'' :=
  ProbabilityTheory.tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanCLM
    hS (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hXZ hZ hhX hh hW

end DeltaMethods

/-! ### 2. Entropy Component Map, Jacobian, and Asymptotic Covariance Matrix -/

section EntropyComponents

variable {ι : Type*}

/-- Coordinatewise Shannon entropy transformation `h_l(x) = x_l * ln(x_l)` (`eq:hS_delta`). -/
def entropyComponentMap (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun l ↦ x l * Real.log (x l)

/-- Definitional unfolding of `entropyComponentMap`. -/
theorem entropyComponentMap_def (x : EuclideanSpace ℝ ι) :
    entropyComponentMap x = (EuclideanSpace.equiv ι ℝ).symm fun l ↦ x l * Real.log (x l) := rfl

/-- Coordinate evaluation of `entropyComponentMap`. -/
@[simp]
theorem entropyComponentMap_apply (x : EuclideanSpace ℝ ι) (l : ι) :
    entropyComponentMap x l = x l * Real.log (x l) := rfl

/-- Measurability of `entropyComponentMap` on finite index types. -/
theorem measurable_entropyComponentMap [Finite ι] :
    Measurable (entropyComponentMap (ι := ι)) := by
  refine (WithLp.measurable_toLp 2 (ι → ℝ)).comp (Measurable.of_eval fun l ↦ ?_)
  have hproj : Measurable (fun x : EuclideanSpace ℝ ι ↦ x l) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) l).measurable
  exact hproj.mul (Real.measurable_log.comp hproj)

/-- Diagonal Jacobian matrix `B_p = Diag(ln p_1 + 1, ..., ln p_k + 1)` of `entropyComponentMap`
at `p`. -/
def entropyJacobian [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun l ↦ Real.log (p.weights l : ℝ) + 1

/-- Definitional unfolding of `entropyJacobian`. -/
theorem entropyJacobian_def [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    entropyJacobian p = Matrix.diagonal fun l ↦ Real.log (p.weights l : ℝ) + 1 := rfl

/-- Diagonal entries of `entropyJacobian p` equal `ln p_l + 1`. -/
@[simp]
theorem entropyJacobian_diag [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    entropyJacobian p l l = Real.log (p.weights l : ℝ) + 1 :=
  Matrix.diagonal_apply_eq _ l

/-- Off-diagonal entries of `entropyJacobian p` vanish. -/
@[simp]
theorem entropyJacobian_offDiag [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι)
    {l j : ι} (hlj : l ≠ j) : entropyJacobian p l j = 0 :=
  Matrix.diagonal_apply_ne _ hlj

private lemma hasDerivAt_mul_log {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
  have h : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  simpa [mul_inv_cancel₀ ht.ne', add_comm] using h

/-- **Fréchet differentiability of `entropyComponentMap`** on a strictly positive simplex `p`:
its Fréchet derivative at `simplexToEuclidean p` is `Matrix.toEuclideanCLM (entropyJacobian p)`. -/
theorem hasFDerivAt_entropyComponentMap [Fintype ι] [DecidableEq ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} (hp : ∀ l, 0 < (p.weights l : ℝ)) :
    HasFDerivAt (entropyComponentMap (ι := ι))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (entropyJacobian p)) (simplexToEuclidean p) := by
  let θ : EuclideanSpace ℝ ι := simplexToEuclidean p
  have hsum_fun : (entropyComponentMap (ι := ι)) =
      fun x : EuclideanSpace ℝ ι ↦ ∑ l : ι, (x l * Real.log (x l)) •
        EuclideanSpace.single l (1 : ℝ) := by
    ext x j
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (entropyComponentMap x) =
      (EuclideanSpace.proj (𝕜 := ℝ) j)
        (∑ l : ι, (x l * Real.log (x l)) • EuclideanSpace.single l (1 : ℝ))
    rw [map_sum]
    have hpt : ∀ l : ι, (EuclideanSpace.proj (𝕜 := ℝ) j)
        ((x l * Real.log (x l)) • EuclideanSpace.single l (1 : ℝ)) =
        if l = j then x j * Real.log (x j) else 0 := by
      intro l
      by_cases hlj : l = j
      · subst hlj; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hlj]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have hterm (l : ι) :
      HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦
          (x l * Real.log (x l)) • EuclideanSpace.single l (1 : ℝ))
        ((Real.log (θ l) + 1) •
          ((EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (EuclideanSpace.single l (1 : ℝ)))) θ := by
    have hcoord : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ x l * Real.log (x l))
        ((Real.log (θ l) + 1) • (EuclideanSpace.proj (𝕜 := ℝ) l)) θ :=
      (hasDerivAt_mul_log (by simpa [θ] using hp l)).comp_hasFDerivAt θ
        (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt
    exact (hcoord.smul_const (EuclideanSpace.single l (1 : ℝ))).congr_fderiv (by
      ext v j
      simp [smul_smul, mul_comm])
  have hderiv : HasFDerivAt (entropyComponentMap (ι := ι))
      (∑ l : ι, (Real.log (θ l) + 1) •
        ((EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (EuclideanSpace.single l (1 : ℝ)))) θ := by
    rw [hsum_fun]
    exact HasFDerivAt.fun_sum fun l _ ↦ hterm l
  refine hderiv.congr_fderiv ?_
  ext v j
  have hlhs : (∑ l : ι, (Real.log (θ l) + 1) •
      ((EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (EuclideanSpace.single l (1 : ℝ)))) v j =
      (Real.log (p.weights j : ℝ) + 1) * v j := by
    change (EuclideanSpace.proj (𝕜 := ℝ) j)
      ((∑ l : ι, (Real.log (θ l) + 1) •
        ((EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (EuclideanSpace.single l (1 : ℝ)))) v) = _
    rw [sum_apply, map_sum]
    have hterm_v : ∀ l : ι, (EuclideanSpace.proj (𝕜 := ℝ) j)
        (((Real.log (θ l) + 1) •
          ((EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (EuclideanSpace.single l (1 : ℝ)))) v) =
        if l = j then (Real.log (p.weights j : ℝ) + 1) * v j else 0 := by
      intro l
      by_cases hlj : l = j
      · subst hlj
        simp [EuclideanSpace.single, θ, mul_comm]
      · simp [EuclideanSpace.single, hlj]
    simp_rw [hterm_v, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrhs : (Matrix.toEuclideanCLM (𝕜 := ℝ) (entropyJacobian p) v) j =
      (Real.log (p.weights j : ℝ) + 1) * v j := by
    change (entropyJacobian p).mulVec v.ofLp j = _
    rw [Matrix.mulVec, dotProduct]
    have hcol : ∀ l : ι, entropyJacobian p j l * v l =
        if l = j then (Real.log (p.weights j : ℝ) + 1) * v j else 0 := by
      intro l
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [entropyJacobian_offDiag p (Ne.symm hlj), hlj]
    simp_rw [hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hlhs.trans hrhs.symm

/-- Asymptotic covariance matrix `Σ_p` of the entropy components `h_l(p̂)` (`eq:cov_deltaS`):
diagonal entries `(p_l - p_l^2)(ln p_l + 1)^2` and off-diagonal entries
`-p_l p_j (ln p_l + 1)(ln p_j + 1)`. -/
def entropyAsympCovMatrix [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  Matrix.of fun l j ↦
    if l = j then
      ((p.weights l : ℝ) - (p.weights l : ℝ) ^ 2) * (Real.log (p.weights l : ℝ) + 1) ^ 2
    else
      -(p.weights l : ℝ) * (p.weights j : ℝ) *
        (Real.log (p.weights l : ℝ) + 1) * (Real.log (p.weights j : ℝ) + 1)

/-- Definitional unfolding of `entropyAsympCovMatrix`. -/
theorem entropyAsympCovMatrix_def [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    entropyAsympCovMatrix p = Matrix.of fun l j ↦
      if l = j then
        ((p.weights l : ℝ) - (p.weights l : ℝ) ^ 2) * (Real.log (p.weights l : ℝ) + 1) ^ 2
      else
        -(p.weights l : ℝ) * (p.weights j : ℝ) *
          (Real.log (p.weights l : ℝ) + 1) * (Real.log (p.weights j : ℝ) + 1) := rfl

/-- Diagonal entries of `entropyAsympCovMatrix p` (`eq:cov_deltaS`). -/
@[simp]
theorem entropyAsympCovMatrix_diag [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    entropyAsympCovMatrix p l l =
      ((p.weights l : ℝ) - (p.weights l : ℝ) ^ 2) * (Real.log (p.weights l : ℝ) + 1) ^ 2 := by
  simp [entropyAsympCovMatrix_def]

/-- Off-diagonal entries of `entropyAsympCovMatrix p` (`eq:cov_deltaS`). -/
@[simp]
theorem entropyAsympCovMatrix_offDiag [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι)
    {l j : ι} (hlj : l ≠ j) :
    entropyAsympCovMatrix p l j =
      -(p.weights l : ℝ) * (p.weights j : ℝ) *
        (Real.log (p.weights l : ℝ) + 1) * (Real.log (p.weights j : ℝ) + 1) := by
  simp [entropyAsympCovMatrix_def, hlj]

/-- Congruence factorization `Σ_p = B_p (D_p - p pᵀ) B_pᵀ` (`eq:cov_deltaS`). -/
theorem entropyAsympCovMatrix_eq_mul [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    entropyAsympCovMatrix p =
      entropyJacobian p * multinomialCovMatrix p * (entropyJacobian p).transpose := by
  ext l j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ x, (entropyJacobian p) l x *
      (multinomialCovMatrix p * (entropyJacobian p).transpose) x j =
      if x = l then (Real.log (p.weights l : ℝ) + 1) *
        (multinomialCovMatrix p l j * (Real.log (p.weights j : ℝ) + 1)) else 0 := by
    intro x
    by_cases hxl : x = l
    · subst hxl
      simp only [ite_true, entropyJacobian_diag, Matrix.mul_apply]
      congr 1
      have hcol : ∀ y, multinomialCovMatrix p x y * (entropyJacobian p).transpose y j =
          if y = j then multinomialCovMatrix p x j * (Real.log (p.weights j : ℝ) + 1) else 0 := by
        intro y
        by_cases hyj : y = j
        · subst hyj; simp [Matrix.transpose_apply]
        · simp [Matrix.transpose_apply, entropyJacobian_offDiag p (Ne.symm hyj), hyj]
      simp_rw [hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp [hxl, entropyJacobian_offDiag p (Ne.symm hxl)]
  simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hlj : l = j
  · subst hlj
    rw [entropyAsympCovMatrix_diag, multinomialCovMatrix_diag]
    ring
  · rw [entropyAsympCovMatrix_offDiag p hlj, multinomialCovMatrix_offDiag p hlj]
    ring

/-- `entropyAsympCovMatrix p` is symmetric positive semidefinite for every simplex `p`. -/
theorem posSemidef_entropyAsympCovMatrix [Finite ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    (entropyAsympCovMatrix p).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [entropyAsympCovMatrix_eq_mul]
  exact ProbabilityTheory.posSemidef_mul_mul_transpose
    (posSemidef_multinomialCovMatrix p) (entropyJacobian p)

private lemma aemeasurable_multinomialFreqEuclidean [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : Convexity.StdSimplex ℝ≥0 ι)
    {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ multinomialFreqEuclidean n
      (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun ω ↦ multinomialFreqEuclidean 0
        (fun l ↦ ((Finset.range 0).filter fun m ↦ X m ω = l).card)) =
        fun _ ↦ (0 : EuclideanSpace ℝ ι) := by
      ext ω l; simp [multinomialFreq_def]
    rw [hzero]
    exact aemeasurable_const
  · have hclt := (tendstoInDistribution_multinomialFreq_clt p hindep hX).forall_aemeasurable n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hfun : (fun ω ↦ multinomialFreqEuclidean n
          (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) =
        fun ω ↦ simplexToEuclidean p + (√(n : ℝ))⁻¹ • multinomialCenteredScaled n p
          (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card) := by
      ext ω l
      simp [multinomialCenteredScaled_def, smul_smul, hsqrt_ne]
    rw [hfun]
    exact (hclt.const_smul (√(n : ℝ))⁻¹).const_add (simplexToEuclidean p)

/-- **Vector CLT for entropy components** (`Eq:TCLh`): for i.i.d. categorical trials with strictly
positive probability vector `p`, `√n • (h(p̂ₙ) - h(p))` converges in distribution as `n → ∞` to
`multivariateGaussian 0 (entropyAsympCovMatrix p)`. -/
theorem tendstoInDistribution_entropyComponents [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : Convexity.StdSimplex ℝ≥0 ι} (hp : ∀ l, 0 < (p.weights l : ℝ))
    {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) •
        (entropyComponentMap (multinomialFreqEuclidean n
          (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
          entropyComponentMap (simplexToEuclidean p)))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P)
      (multivariateGaussian 0 (entropyAsympCovMatrix p)) := by
  let _ : IsProbabilityMeasure (multivariateGaussian 0 (multinomialCovMatrix p)) :=
    IsGaussian.toIsProbabilityMeasure _
  let _ : IsProbabilityMeasure (multivariateGaussian 0 (entropyAsympCovMatrix p)) :=
    IsGaussian.toIsProbabilityMeasure _
  have hclt := tendstoInDistribution_multinomialFreq_clt p hindep hX
  have hmeas_freq : ∀ n, AEMeasurable
      (fun ω ↦ entropyComponentMap (multinomialFreqEuclidean n
        (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card))) P :=
    fun n ↦ measurable_entropyComponentMap.comp_aemeasurable
      (aemeasurable_multinomialFreqEuclidean p hindep hX n)
  have hW : HasLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (multivariateGaussian 0 (entropyJacobian p * multinomialCovMatrix p *
        (entropyJacobian p).transpose))
      (multivariateGaussian 0 (entropyAsympCovMatrix p)) :=
    entropyAsympCovMatrix_eq_mul p ▸ HasLaw.id
  exact multivariateDeltaMethod_square (posSemidef_multinomialCovMatrix p) hclt HasLaw.id
    hmeas_freq (hasFDerivAt_entropyComponentMap hp) hW

end EntropyComponents

/-! ### 3. Asymptotic Variance and Asymptotic Normality of Empirical Shannon Entropy -/

section AsymptoticEntropy

variable {ι : Type*}

private lemma sum_coe_weights_eq_one [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∑ l : ι, (p.weights l : ℝ) = 1 := by
  exact_mod_cast p.total_of_fintype

/-- Asymptotic variance rate `σ²_p = ∑ p_l (ln p_l)^2 - (∑ p_l ln p_l)^2` of `√n (H(p̂ₙ) - H(p))`.
-/
def asymptoticEntropyRateVar [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  ∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2 -
    (∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ)) ^ 2

/-- Definitional unfolding of `asymptoticEntropyRateVar`. -/
theorem asymptoticEntropyRateVar_def [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    asymptoticEntropyRateVar p =
      ∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2 -
        (∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ)) ^ 2 := rfl

/-- Sample-size asymptotic variance `σ²_{n,p} = σ²_p / n` of `H(p̂ₙ)` (`Eq:AsymptoticVarianceH`). -/
def asymptoticEntropyVar [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  asymptoticEntropyRateVar p / (n : ℝ)

/-- Definitional unfolding of `asymptoticEntropyVar`. -/
theorem asymptoticEntropyVar_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    asymptoticEntropyVar n p = asymptoticEntropyRateVar p / (n : ℝ) := rfl

/-- Centered second-moment representation `σ²_p = ∑ p_l (ln p_l + H(p))^2`. -/
theorem asymptoticEntropyRateVar_eq_centered_sq [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    asymptoticEntropyRateVar p =
      ∑ l : ι, (p.weights l : ℝ) *
        (Real.log (p.weights l : ℝ) +
          InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ))) ^ 2 := by
  set H : ℝ := InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ))
  have hH : H = -∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) :=
    InformationTheory.finiteShannonEntropy_def _
  have hsum1 : ∑ l : ι, (p.weights l : ℝ) = 1 := sum_coe_weights_eq_one p
  have hexp : ∀ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + H) ^ 2 =
      (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2 +
        2 * H * ((p.weights l : ℝ) * Real.log (p.weights l : ℝ)) +
        H ^ 2 * (p.weights l : ℝ) := fun l ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, mul_one]
  have hsum_neg : ∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) = -H := by linarith
  rw [asymptoticEntropyRateVar_def, hsum_neg]
  ring

/-- `asymptoticEntropyRateVar p` is always nonnegative. -/
@[simp]
theorem asymptoticEntropyRateVar_nonneg [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    0 ≤ asymptoticEntropyRateVar p := by
  rw [asymptoticEntropyRateVar_eq_centered_sq]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (p.weights l).coe_nonneg (sq_nonneg _)

/-- `asymptoticEntropyVar n p` is always nonnegative. -/
@[simp]
theorem asymptoticEntropyVar_nonneg [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    0 ≤ asymptoticEntropyVar n p :=
  div_nonneg (asymptoticEntropyRateVar_nonneg p) (Nat.cast_nonneg n)

private lemma asymptoticEntropyRateVar_eq_shift_one [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    asymptoticEntropyRateVar p =
      ∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) ^ 2 -
        (∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1)) ^ 2 := by
  have hsum1 : ∑ l : ι, (p.weights l : ℝ) = 1 := sum_coe_weights_eq_one p
  have h1 : ∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) ^ 2 =
      ∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2 +
        2 * ∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) + 1 := by
    have hpt : ∀ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) ^ 2 =
        (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2 +
          2 * ((p.weights l : ℝ) * Real.log (p.weights l : ℝ)) + (p.weights l : ℝ) :=
      fun l ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
  have h2 : ∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) =
      (∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ)) + 1 := by
    have hpt : ∀ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) =
        (p.weights l : ℝ) * Real.log (p.weights l : ℝ) + (p.weights l : ℝ) :=
      fun l ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, hsum1]
  rw [h1, h2, asymptoticEntropyRateVar_def]
  ring

private lemma quadForm_diag_sub_vecMulVec [Fintype ι] [DecidableEq ι] (w g : ι → ℝ) :
    g ⬝ᵥ (Matrix.diagonal w - Matrix.vecMulVec w w).mulVec g =
      ∑ l : ι, w l * g l ^ 2 - (∑ l : ι, w l * g l) ^ 2 := by
  have h1 : g ⬝ᵥ (Matrix.diagonal w).mulVec g = ∑ l : ι, w l * g l ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : g ⬝ᵥ (Matrix.vecMulVec w w).mulVec g = (∑ l : ι, w l * g l) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    have hpt : ∀ l : ι, g l * ∑ j : ι, w l * w j * g j =
        (w l * g l) * ∑ j : ι, w j * g j := fun l ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpt, ← Finset.sum_mul, sq]
  rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]

/-- Quadratic-form identity: for `u = (-1, ..., -1)`,
`uᵀ Σ_p u = asymptoticEntropyRateVar p`. -/
theorem asymptoticEntropyRateVar_eq_quadForm [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    ((EuclideanSpace.equiv ι ℝ).symm (fun _ ↦ (-1 : ℝ))).ofLp ⬝ᵥ
        (entropyAsympCovMatrix p).mulVec
          ((EuclideanSpace.equiv ι ℝ).symm (fun _ ↦ (-1 : ℝ))).ofLp =
      asymptoticEntropyRateVar p := by
  have hmat : entropyAsympCovMatrix p =
      entropyJacobian p * multinomialCovMatrix p * (entropyJacobian p).transpose :=
    entropyAsympCovMatrix_eq_mul p
  let u : ι → ℝ := fun _ ↦ -1
  change u ⬝ᵥ (entropyAsympCovMatrix p).mulVec u = asymptoticEntropyRateVar p
  have hJT : (entropyJacobian p).transpose = entropyJacobian p := Matrix.diagonal_transpose _
  have huJ : Matrix.vecMul u (entropyJacobian p) = fun l ↦ -(Real.log (p.weights l : ℝ) + 1) := by
    ext l
    rw [entropyJacobian_def, Matrix.vecMul_diagonal]
    simp [u]
  have hJu : (entropyJacobian p).mulVec u = fun l ↦ -(Real.log (p.weights l : ℝ) + 1) := by
    ext l
    rw [entropyJacobian_def, Matrix.mulVec_diagonal]
    simp [u]
  rw [hmat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hJT, huJ, hJu, multinomialCovMatrix_def, quadForm_diag_sub_vecMulVec]
  have hsq : ∀ l : ι, (p.weights l : ℝ) * (-(Real.log (p.weights l : ℝ) + 1)) ^ 2 =
      (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) ^ 2 := fun l ↦ by ring
  have hlin : ∑ l : ι, (p.weights l : ℝ) * (-(Real.log (p.weights l : ℝ) + 1)) =
      -∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hsq]
  rw [hlin, neg_sq, ← asymptoticEntropyRateVar_eq_shift_one]

/-- **Explicit upper-triangular formula for `σ²_{n,p}`** (`Eq:AsymptoticVarianceH`):
`σ²_{n,p} = (1/n) ∑ p_l (1 - p_l) (ln p_l + 1)² - (2/n) ∑_{j<l} p_j p_l (ln p_j + 1)(ln p_l + 1)`.
-/
theorem asymptoticEntropyVar_eq_sum [Fintype ι] [LinearOrder ι] (n : ℕ)
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    asymptoticEntropyVar n p =
      (n : ℝ)⁻¹ * ∑ l : ι, (p.weights l : ℝ) * (1 - (p.weights l : ℝ)) *
          (Real.log (p.weights l : ℝ) + 1) ^ 2 -
        (2 / (n : ℝ)) * ∑ j : ι, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l),
          (p.weights j : ℝ) * (p.weights l : ℝ) *
            (Real.log (p.weights j : ℝ) + 1) * (Real.log (p.weights l : ℝ) + 1) := by
  let f : ι → ℝ := fun l ↦ (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1)
  have hsq_split : (∑ l : ι, f l) ^ 2 =
      ∑ l : ι, f l ^ 2 +
        2 * ∑ j : ι, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), f j * f l := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hpart (j : ι) : ∑ l : ι, f j * f l =
        f j ^ 2 + (∑ l ∈ Finset.univ.filter (fun l ↦ j < l), f j * f l) +
          (∑ l ∈ Finset.univ.filter (fun l ↦ l < j), f j * f l) := by
      have h1 : ∑ l : ι, f j * f l =
          (∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l), f j * f l) +
            ∑ l ∈ Finset.univ.filter (fun l ↦ ¬ (j ≤ l)), f j * f l :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun l ↦ j ≤ l) _).symm
      have h2 : ∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l), f j * f l =
          f j ^ 2 + ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), f j * f l := by
        have hle : Finset.univ.filter (fun l ↦ j ≤ l) =
            insert j (Finset.univ.filter (fun l ↦ j < l)) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
        rw [hle, Finset.sum_insert (by simp), sq]
      have h3 : Finset.univ.filter (fun l ↦ ¬ (j ≤ l)) =
          Finset.univ.filter (fun l ↦ l < j) := by
        ext l; simp [not_le]
      rw [h1, h2, h3]
    simp_rw [hpart, Finset.sum_add_distrib]
    have hswap : (∑ j : ι, ∑ l ∈ Finset.univ.filter (fun l ↦ l < j), f j * f l) =
        ∑ j : ι, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), f j * f l := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        by_cases h : j < l <;> simp [h, mul_comm]
    rw [hswap, add_assoc, ← two_mul]
    simp_rw [Finset.mul_sum]
  have hdiag : ∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) ^ 2 -
      ∑ l : ι, f l ^ 2 =
      ∑ l : ι, (p.weights l : ℝ) * (1 - (p.weights l : ℝ)) *
        (Real.log (p.weights l : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp [f]; ring
  have hoff : (∑ j : ι, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), f j * f l) =
      ∑ j : ι, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l),
        (p.weights j : ℝ) * (p.weights l : ℝ) *
          (Real.log (p.weights j : ℝ) + 1) * (Real.log (p.weights l : ℝ) + 1) := by
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by dsimp [f]; ring
  rw [asymptoticEntropyVar_def, asymptoticEntropyRateVar_eq_shift_one]
  change (∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) ^ 2 -
      (∑ l : ι, f l) ^ 2) / (n : ℝ) = _
  rw [hsq_split, sub_add_eq_sub_sub, hdiag, hoff]
  ring

/-- **Characterization of vanishing asymptotic entropy variance**: `asymptoticEntropyRateVar p = 0`
if and only if `p` is uniform on its support (all positive-weight cells have equal probability).
In particular, it vanishes at both the uniform distribution and Dirac point masses. -/
theorem asymptoticEntropyRateVar_eq_zero_iff [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    asymptoticEntropyRateVar p = 0 ↔
      ∀ l j : ι, 0 < (p.weights l : ℝ) → 0 < (p.weights j : ℝ) →
        (p.weights l : ℝ) = (p.weights j : ℝ) := by
  set H : ℝ := InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ))
  rw [asymptoticEntropyRateVar_eq_centered_sq]
  have hnonneg : ∀ l ∈ (Finset.univ : Finset ι),
      0 ≤ (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + H) ^ 2 :=
    fun l _ ↦ mul_nonneg (p.weights l).coe_nonneg (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h l j hl hj
    have hl0 := h l (Finset.mem_univ l)
    have hj0 := h j (Finset.mem_univ j)
    have hlog_l : Real.log (p.weights l : ℝ) = -H := by
      rcases mul_eq_zero.mp hl0 with hpl | hsq
      · linarith
      · exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
    have hlog_j : Real.log (p.weights j : ℝ) = -H := by
      rcases mul_eq_zero.mp hj0 with hpj | hsq
      · linarith
      · exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
    rw [← Real.exp_log hl, ← Real.exp_log hj, hlog_l, hlog_j]
  · intro hunif l _
    rcases eq_or_lt_of_le (p.weights l).coe_nonneg with h0 | hl
    · simp [← h0]
    · have hH_eq : H = -Real.log (p.weights l : ℝ) := by
        dsimp only [H]
        rw [InformationTheory.finiteShannonEntropy_def, neg_eq_iff_eq_neg, neg_neg]
        have hterm : ∀ j : ι, (p.weights j : ℝ) * Real.log (p.weights j : ℝ) =
            (p.weights j : ℝ) * Real.log (p.weights l : ℝ) := by
          intro j
          rcases eq_or_lt_of_le (p.weights j).coe_nonneg with hj0 | hj
          · simp [← hj0]
          · rw [hunif j l hj hl]
        simp_rw [hterm, ← Finset.sum_mul, sum_coe_weights_eq_one, one_mul]
      rw [hH_eq, add_neg_cancel, sq, mul_zero, mul_zero]

/-- At the uniform distribution `p_l = 1 / k`, the asymptotic entropy variance vanishes. -/
theorem asymptoticEntropyRateVar_uniform_eq_zero [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι}
    (hp : ∀ l : ι, (p.weights l : ℝ) = (Fintype.card ι : ℝ)⁻¹) :
    asymptoticEntropyRateVar p = 0 :=
  (asymptoticEntropyRateVar_eq_zero_iff p).mpr fun l j _ _ ↦ (hp l).trans (hp j).symm

/-- At a deterministic point-mass distribution (`p_{l₀} = 1`), the asymptotic entropy variance
vanishes. -/
theorem asymptoticEntropyRateVar_piSingle_eq_zero [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} {l₀ : ι} (hp : (p.weights l₀ : ℝ) = 1) :
    asymptoticEntropyRateVar p = 0 := by
  classical
  refine (asymptoticEntropyRateVar_eq_zero_iff p).mpr fun l j hl hj ↦ ?_
  have hle : ∀ x : ι, x ≠ l₀ → (p.weights x : ℝ) = 0 := by
    intro x hx
    have hsum1 : ∑ y : ι, (p.weights y : ℝ) = 1 := sum_coe_weights_eq_one p
    have hle_sum : (p.weights l₀ : ℝ) + (p.weights x : ℝ) ≤ ∑ y : ι, (p.weights y : ℝ) := by
      have hpair : ({l₀, x} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpair
        (fun y _ _ ↦ (p.weights y).coe_nonneg)
      rwa [Finset.sum_pair hx.symm] at hsub
    linarith [(p.weights x).coe_nonneg]
  have hll₀ : l = l₀ := by_contra fun h ↦ hl.ne' (hle l h)
  have hjl₀ : j = l₀ := by_contra fun h ↦ hj.ne' (hle j h)
  rw [hll₀, hjl₀]

/-- **Positivity of asymptotic entropy variance off uniformity**: if `p` has full support
(`∀ l, 0 < p_l`) and is not the uniform distribution (equivalently `0 < H(p) < ln k` on full
support), then `0 < asymptoticEntropyRateVar p`. -/
theorem asymptoticEntropyRateVar_pos_of_pos_of_not_uniform [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} (hp : ∀ l : ι, 0 < (p.weights l : ℝ))
    (hne : ¬ ∀ l : ι, (p.weights l : ℝ) = (Fintype.card ι : ℝ)⁻¹) :
    0 < asymptoticEntropyRateVar p := by
  refine lt_of_le_of_ne (asymptoticEntropyRateVar_nonneg p) ?_
  intro hzero
  have hunif := (asymptoticEntropyRateVar_eq_zero_iff p).mp hzero.symm
  obtain ⟨l₀⟩ : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : ∑ l : ι, (p.weights l : ℝ) = 0 := Finset.sum_eq_zero fun l _ ↦ (hempty.false l).elim
    linarith [sum_coe_weights_eq_one p]
  have : Nonempty ι := ⟨l₀⟩
  have hall : ∀ l : ι, (p.weights l : ℝ) = (p.weights l₀ : ℝ) :=
    fun l ↦ hunif l l₀ (hp l) (hp l₀)
  have hsum : (Fintype.card ι : ℝ) * (p.weights l₀ : ℝ) = 1 := by
    have h1 := sum_coe_weights_eq_one p
    simp_rw [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply hne
  intro l
  rw [hall l]
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hsum)

/-- **Positivity of asymptotic entropy variance from two unequal positive cell weights**:
if `0 < p_l`, `0 < p_j`, and `p_l ≠ p_j`, then `0 < asymptoticEntropyRateVar p`. -/
theorem asymptoticEntropyRateVar_pos_of_pos_of_ne [Fintype ι]
    {p : Convexity.StdSimplex ℝ≥0 ι} {l j : ι} (hl : 0 < (p.weights l : ℝ))
    (hj : 0 < (p.weights j : ℝ)) (hne : (p.weights l : ℝ) ≠ (p.weights j : ℝ)) :
    0 < asymptoticEntropyRateVar p := by
  refine lt_of_le_of_ne (asymptoticEntropyRateVar_nonneg p) ?_
  intro hzero
  exact hne ((asymptoticEntropyRateVar_eq_zero_iff p).mp hzero.symm l j hl hj)

/-- Nonnegative real wrapper for the asymptotic entropy variance rate `σ²_p`. -/
def asymptoticEntropyRateVarNNReal [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ≥0 :=
  ⟨asymptoticEntropyRateVar p, asymptoticEntropyRateVar_nonneg p⟩

/-- Definitional unfolding of `asymptoticEntropyRateVarNNReal`. -/
lemma asymptoticEntropyRateVarNNReal_def [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    asymptoticEntropyRateVarNNReal p =
      ⟨asymptoticEntropyRateVar p, asymptoticEntropyRateVar_nonneg p⟩ := rfl

/-- Real coercion of `asymptoticEntropyRateVarNNReal`. -/
@[simp, grind =]
theorem coe_asymptoticEntropyRateVarNNReal [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    (asymptoticEntropyRateVarNNReal p : ℝ) = asymptoticEntropyRateVar p := rfl

/-- Positivity of `asymptoticEntropyRateVarNNReal` iff `0 < asymptoticEntropyRateVar p`. -/
@[simp]
theorem asymptoticEntropyRateVarNNReal_pos_iff [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    0 < asymptoticEntropyRateVarNNReal p ↔ 0 < asymptoticEntropyRateVar p := by
  rw [← NNReal.coe_pos, coe_asymptoticEntropyRateVarNNReal]

/-- Nonnegative real wrapper for the normalized asymptotic entropy variance rate
`σ²_p / (ln k)^2`. -/
def asymptoticEntropyNormRateVarNNReal [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ≥0 :=
  ⟨asymptoticEntropyRateVar p / Real.log (Fintype.card ι) ^ 2,
    div_nonneg (asymptoticEntropyRateVar_nonneg p) (sq_nonneg _)⟩

/-- Definitional unfolding of `asymptoticEntropyNormRateVarNNReal`. -/
lemma asymptoticEntropyNormRateVarNNReal_def [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    asymptoticEntropyNormRateVarNNReal p =
      ⟨asymptoticEntropyRateVar p / Real.log (Fintype.card ι) ^ 2,
        div_nonneg (asymptoticEntropyRateVar_nonneg p) (sq_nonneg _)⟩ := rfl

/-- Real coercion of `asymptoticEntropyNormRateVarNNReal`. -/
@[simp, grind =]
theorem coe_asymptoticEntropyNormRateVarNNReal [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    (asymptoticEntropyNormRateVarNNReal p : ℝ) =
      asymptoticEntropyRateVar p / Real.log (Fintype.card ι) ^ 2 := rfl

private def supportEntropyMap [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  -∑ l : ι, if 0 < (p.weights l : ℝ) then x l * Real.log (x l) else 0

private def supportEntropyGrad (p : Convexity.StdSimplex ℝ≥0 ι) :
    EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun l ↦
    if 0 < (p.weights l : ℝ) then -(Real.log (p.weights l : ℝ) + 1) else 0

private lemma supportEntropyGrad_apply (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    supportEntropyGrad p l =
      if 0 < (p.weights l : ℝ) then -(Real.log (p.weights l : ℝ) + 1) else 0 := rfl

private lemma hasFDerivAt_supportEntropyMap [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    HasFDerivAt (supportEntropyMap p) (innerSL ℝ (supportEntropyGrad p))
      (simplexToEuclidean p) := by
  let θ : EuclideanSpace ℝ ι := simplexToEuclidean p
  have hterm (l : ι) :
      HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦
          -(if 0 < (p.weights l : ℝ) then x l * Real.log (x l) else 0))
        ((if 0 < (p.weights l : ℝ) then -(Real.log (p.weights l : ℝ) + 1) else 0) •
          EuclideanSpace.proj (𝕜 := ℝ) l) θ := by
    by_cases hl : 0 < (p.weights l : ℝ)
    · simp only [hl, ite_true]
      exact ((hasDerivAt_mul_log (by simpa [θ] using hl)).neg).comp_hasFDerivAt θ
        (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt
    · simp only [hl, ite_false, neg_zero, zero_smul]
      exact hasFDerivAt_const (0 : ℝ) θ
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ ι ↦
        ∑ l : ι, -(if 0 < (p.weights l : ℝ) then x l * Real.log (x l) else 0))
      (∑ l : ι, (if 0 < (p.weights l : ℝ) then -(Real.log (p.weights l : ℝ) + 1) else 0) •
        EuclideanSpace.proj (𝕜 := ℝ) l) θ :=
    HasFDerivAt.fun_sum fun l _ ↦ hterm l
  have heq : supportEntropyMap p =
      fun x : EuclideanSpace ℝ ι ↦
        ∑ l : ι, -(if 0 < (p.weights l : ℝ) then x l * Real.log (x l) else 0) := by
    ext x; simp [supportEntropyMap, Finset.sum_neg_distrib]
  rw [heq]
  refine hsum.congr_fderiv ?_
  ext v
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, supportEntropyGrad_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private lemma supportEntropyGrad_quadForm [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    (supportEntropyGrad p).ofLp ⬝ᵥ (multinomialCovMatrix p).mulVec (supportEntropyGrad p).ofLp =
      asymptoticEntropyRateVar p := by
  rw [multinomialCovMatrix_def, quadForm_diag_sub_vecMulVec]
  have h1 : ∀ l : ι, (p.weights l : ℝ) * (supportEntropyGrad p l) ^ 2 =
      (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1) ^ 2 := by
    intro l
    rcases eq_or_lt_of_le (p.weights l).coe_nonneg with h0 | hl
    · simp [← h0]
    · simp only [supportEntropyGrad_apply, hl, ite_true]
      ring
  have h2 : ∀ l : ι, (p.weights l : ℝ) * supportEntropyGrad p l =
      -((p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + 1)) := by
    intro l
    rcases eq_or_lt_of_le (p.weights l).coe_nonneg with h0 | hl
    · simp [← h0]
    · simp only [supportEntropyGrad_apply, hl, ite_true]
      ring
  simp_rw [h1, h2, Finset.sum_neg_distrib, neg_sq, ← asymptoticEntropyRateVar_eq_shift_one]

private lemma ae_supportEntropyMap_eq_finiteShannonEntropy [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (p : Convexity.StdSimplex ℝ≥0 ι)
    {X : ℕ → Ω → ι} (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      InformationTheory.finiteShannonEntropy
          (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
        InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ)) =
      supportEntropyMap p
          (multinomialFreqEuclidean n
            (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
        supportEntropyMap p (simplexToEuclidean p) := by
  have hnull : ∀ (m : ℕ) (l : {l : ι // ¬ (0 < (p.weights l : ℝ))}),
      P {ω | X m ω = l.1} = 0 := by
    intro m l
    have hp0 : p.weights l.1 = 0 := by
      apply NNReal.coe_injective
      exact le_antisymm (not_lt.mp l.2) (p.weights l.1).coe_nonneg
    have hpre : {ω | X m ω = l.1} = X m ⁻¹' {l.1} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hX m).aemeasurable (measurableSet_singleton l.1),
      (hX m).map_eq, categoricalMeasure_singleton, hp0, ENNReal.coe_zero]
  have hunion : P (⋃ (m : ℕ) (l : {l : ι // ¬ (0 < (p.weights l : ℝ))}), {ω | X m ω = l.1}) = 0 :=
    measure_iUnion_null fun m ↦ measure_iUnion_null fun l ↦ hnull m l
  have hae : ∀ᵐ ω ∂P, ∀ (m : ℕ) (l : ι), ¬ (0 < (p.weights l : ℝ)) → X m ω ≠ l := by
    rw [ae_iff, ← nonpos_iff_eq_zero, ← hunion]
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, not_forall, not_not, Set.mem_iUnion] at hω ⊢
    obtain ⟨m, l, hl, hml⟩ := hω
    exact ⟨m, ⟨l, hl⟩, hml⟩
  filter_upwards [hae] with ω hω n
  have hθ : supportEntropyMap p (simplexToEuclidean p) =
      InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ)) := by
    rw [supportEntropyMap, InformationTheory.finiteShannonEntropy_def]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : 0 < (p.weights l : ℝ)
    · simp [hl]
    · have hp0 : (p.weights l : ℝ) = 0 := le_antisymm (not_lt.mp hl) (p.weights l).coe_nonneg
      simp [hp0]
  have hx : supportEntropyMap p
      (multinomialFreqEuclidean n
        (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) =
      InformationTheory.finiteShannonEntropy
        (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) := by
    rw [supportEntropyMap, InformationTheory.finiteShannonEntropy_def]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : 0 < (p.weights l : ℝ)
    · simp [hl]
    · have hcard0 : ((Finset.range n).filter fun m ↦ X m ω = l).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _
        exact hω m l hl
      simp [hl, multinomialFreq_def, hcard0]
  rw [hθ, hx]

/-- **Asymptotic normality of empirical Shannon entropy** (`Eq:AsymptoticDistributionH`):
for an i.i.d. sequence `X : ℕ → Ω → ι` with categorical law `categoricalMeasure p`,
`√n (H(p̂ₙ) - H(p))` converges in distribution as `n → ∞` to `N(0, σ²_p)`. -/
theorem tendstoInDistribution_shannonEntropy_clt [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : Convexity.StdSimplex ℝ≥0 ι)
    {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (InformationTheory.finiteShannonEntropy
            (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
          InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)) := by
  let _ : IsProbabilityMeasure (multivariateGaussian 0 (multinomialCovMatrix p)) :=
    IsGaussian.toIsProbabilityMeasure _
  have hclt := tendstoInDistribution_multinomialFreq_clt p hindep hX
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg_meas : Measurable (supportEntropyMap p) := by
    refine Measurable.neg (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
    by_cases hl : 0 < (p.weights l : ℝ)
    · simp only [hl, ite_true]
      have hproj : Measurable (fun x : EuclideanSpace ℝ ι ↦ x l) :=
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) l).measurable
      exact hproj.mul (Real.measurable_log.comp hproj)
    · simp only [hl, ite_false]
      exact measurable_const
  have hgY : ∀ n, AEMeasurable (fun ω ↦ supportEntropyMap p
      (multinomialFreqEuclidean n
        (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card))) P :=
    fun n ↦ hg_meas.comp_aemeasurable (aemeasurable_multinomialFreqEuclidean p hindep hX n)
  let v : ℝ≥0 := ⟨(supportEntropyGrad p).ofLp ⬝ᵥ
      (multinomialCovMatrix p).mulVec (supportEntropyGrad p).ofLp,
    (posSemidef_multinomialCovMatrix p).dotProduct_mulVec_nonneg _⟩
  have hv_eq : v = asymptoticEntropyRateVarNNReal p :=
    NNReal.coe_injective (supportEntropyGrad_quadForm p)
  have hW : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v)
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)) :=
    hv_eq ▸ HasLaw.id
  have hdelta := ProbabilityTheory.tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (posSemidef_multinomialCovMatrix p) hr hclt HasLaw.id hgY (hasFDerivAt_supportEntropyMap p) hW
  have hae := ae_supportEntropyMap_eq_finiteShannonEntropy p hX
  refine hdelta.congr (fun n ↦ ?_) .rfl
  filter_upwards [hae] with ω hω
  exact congrArg (√(n : ℝ) * ·) (hω n).symm

/-- **Consistency in probability of empirical Shannon entropy** (Basharin 1959, Section 3.2):
`H(p̂ₙ) → H(p)` in `P`-probability as `n → ∞`. -/
theorem tendsto_measureReal_shannonEntropy_sub_ge [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : Convexity.StdSimplex ℝ≥0 ι)
    {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |InformationTheory.finiteShannonEntropy
          (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
        InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ))|})
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hclt := tendstoInDistribution_shannonEntropy_clt p hindep hX
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hclt hε

/-- **Asymptotic normality of normalized Shannon entropy** `H(p̂ₙ) / ln k` (Section 3.4):
for `2 ≤ k = Fintype.card ι`, `√n (H(p̂ₙ) / ln k - H(p) / ln k)` converges in distribution to
`N(0, σ²_p / (ln k)^2)`. -/
theorem tendstoInDistribution_normalizedEntropy_clt [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hk : 1 < Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : Convexity.StdSimplex ℝ≥0 ι) {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (InformationTheory.finiteShannonEntropy
            (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) /
            Real.log (Fintype.card ι) -
          InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ)) /
            Real.log (Fintype.card ι)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticEntropyNormRateVarNNReal p)) := by
  have hlog_pos : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast hk)
  let c : ℝ := (Real.log (Fintype.card ι))⁻¹
  have hclt := tendstoInDistribution_shannonEntropy_clt p hindep hX
  have hcont := hclt.continuous_comp (g := fun x : ℝ ↦ c * x) (by fun_prop)
  have hmul : (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)).map (fun x : ℝ ↦ c * x) =
      gaussianReal 0 (asymptoticEntropyNormRateVarNNReal p) := by
    have h := (gaussianReal_const_mul
      (HasLaw.id (μ := gaussianReal 0 (asymptoticEntropyRateVarNNReal p))) c).map_eq
    have hfun : (fun ω : ℝ ↦ c * id ω) = fun x : ℝ ↦ c * x := rfl
    have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * asymptoticEntropyRateVarNNReal p =
        asymptoticEntropyNormRateVarNNReal p := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, coe_asymptoticEntropyRateVarNNReal,
        coe_asymptoticEntropyNormRateVarNNReal, c]
      field_simp [hlog_pos.ne']
    rwa [mul_zero, hfun, hv] at h
  have hpm :
      (⟨(gaussianReal 0 (asymptoticEntropyRateVarNNReal p)).map (fun x : ℝ ↦ c * x),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (asymptoticEntropyNormRateVarNNReal p)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmul.trans Measure.map_id.symm)
  refine ⟨?_, aemeasurable_id, ?_⟩
  · intro n
    refine (hcont.forall_aemeasurable n).congr (.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_def]
    simp only [c]
    ring
  · rw [← hpm]
    refine hcont.tendsto.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    refine congrArg (Measure.map · P) (funext fun ω ↦ ?_)
    dsimp only [Function.comp_def]
    simp only [c]
    ring

end AsymptoticEntropy

/-! ### 4. Active Intended-Domain Non-Vacuity Witness -/

section Witness

private def asympWitnessWeights : Fin 3 → ℝ≥0 :=
  ![1 / 2, 1 / 3, 1 / 6]

private def asympWitnessSimplex : Convexity.StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm asympWitnessWeights
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    simp [Fin.sum_univ_three, asympWitnessWeights]
    norm_num

/-- Active non-vacuity witness on `Fin 3` with `p = (1/2, 1/3, 1/6)` and an explicit infinite
product probability space `(Ω, P)` carrying i.i.d. trials `X`: verifies strict positivity of all
cell weights, non-uniformity, strict positivity of `asymptoticEntropyRateVar p` and
`asymptoticEntropyVar n p`, independence and marginal laws of `X`, and full asymptotic normality
`√n (H(p̂ₙ) - H(p)) → N(0, σ²_p)`. -/
theorem exists_asymptoticEntropy_clt_witness :
    ∃ (p : Convexity.StdSimplex ℝ≥0 (Fin 3))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Fin 3),
      (∀ l, 0 < (p.weights l : ℝ)) ∧
      (¬ ∀ l, (p.weights l : ℝ) = (3 : ℝ)⁻¹) ∧
      0 < asymptoticEntropyRateVar p ∧
      (∀ n : ℕ, 0 < n → 0 < asymptoticEntropyVar n p) ∧
      iIndepFun X P ∧
      (∀ m, HasLaw (X m) (categoricalMeasure p) P) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) *
          (InformationTheory.finiteShannonEntropy
              (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
            InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ))))
        atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)) := by
  have hpos : ∀ l : Fin 3, 0 < (asympWitnessSimplex.weights l : ℝ) := by
    intro l
    fin_cases l <;> simp [asympWitnessSimplex, asympWitnessWeights]
  have hne : ¬ ∀ l : Fin 3, (asympWitnessSimplex.weights l : ℝ) = (3 : ℝ)⁻¹ := by
    intro h
    have h0 := h 0
    simp [asympWitnessSimplex, asympWitnessWeights] at h0
  have hvar : 0 < asymptoticEntropyRateVar asympWitnessSimplex :=
    asymptoticEntropyRateVar_pos_of_pos_of_not_uniform hpos
      (by simpa [Fintype.card_fin] using hne)
  let Ω := ℕ → Fin 3
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ categoricalMeasure asympWitnessSimplex)
  let X : ℕ → Ω → Fin 3 := fun m ω ↦ ω m
  have hindep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : Fin 3) ↦ x) fun _ ↦ measurable_id
  have hX : ∀ m : ℕ, HasLaw (X m) (categoricalMeasure asympWitnessSimplex) P := fun m ↦
    ⟨(measurable_pi_apply m).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ categoricalMeasure asympWitnessSimplex) m⟩
  exact ⟨asympWitnessSimplex, Ω, inferInstance, P, inferInstance, X, hpos, hne, hvar,
    fun n hn ↦ div_pos hvar (Nat.cast_pos.mpr hn), hindep, hX,
    tendstoInDistribution_shannonEntropy_clt asympWitnessSimplex hindep hX⟩

end Witness

end Papers.arxiv_2209_07650

end
