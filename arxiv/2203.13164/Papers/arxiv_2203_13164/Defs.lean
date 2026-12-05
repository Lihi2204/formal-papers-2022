module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "On the
   Kullback-Leibler divergence between pairwise isotropic Gaussian-Markov random fields",
   arXiv:2203.13164 (v1), https://arxiv.org/abs/2203.13164. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Moments.Covariance

/-!
# Pairwise Isotropic Gaussian-Markov Random Field Definitions

This module defines the local conditional densities, log-likelihood ratios, closed-form
Kullback–Leibler and symmetrized Kullback–Leibler divergence formulas, covariance-patch
decompositions, and maximum pseudo-likelihood estimators for univariate and multivariate
pairwise isotropic Gaussian-Markov random fields (GMRFs) on graphs and lattices.

## Main declarations

* `Papers.«arxiv-2203.13164».univariateLocalMean`,
  `Papers.«arxiv-2203.13164».univariateLocalConditionalPDF`,
  `Papers.«arxiv-2203.13164».univariateLocalConditionalLaw`,
  `Papers.«arxiv-2203.13164».univariateLocalLogRatio`: local conditional Gaussian model and
  log-likelihood ratio for univariate pairwise isotropic GMRFs.
* `Papers.«arxiv-2203.13164».univariateGMRFKLDiv`,
  `Papers.«arxiv-2203.13164».univariateGMRFSymKLDiv`: closed-form asymmetric and symmetrized
  Kullback–Leibler divergences between univariate pairwise isotropic GMRFs.
* `Papers.«arxiv-2203.13164».patchOffCenterRow`,
  `Papers.«arxiv-2203.13164».patchDeletedSubmatrix`,
  `Papers.«arxiv-2203.13164».vectorEntrySum`,
  `Papers.«arxiv-2203.13164».matrixEntrySum`,
  `Papers.«arxiv-2203.13164».univariatePatchGMRFKLDiv`,
  `Papers.«arxiv-2203.13164».univariatePatchGMRFSymKLDiv`,
  `Papers.«arxiv-2203.13164».secondOrderNeighbors`: decomposition of a patch covariance matrix
  into its off-center central row `ρ` and deleted principal submatrix `Σ⁻`, with entry-sum
  KL expressions and the `3 × 3` second-order neighborhood (`Δ = 8`).
* `Papers.«arxiv-2203.13164».univariatePseudoLogLik`,
  `Papers.«arxiv-2203.13164».univariateBetaMPL`,
  `Papers.«arxiv-2203.13164».patchSampleCovariance`,
  `Papers.«arxiv-2203.13164».univariatePatchBetaMPL`: univariate log pseudo-likelihood and
  closed-form maximum pseudo-likelihood estimator for the inverse temperature `β`.
* `Papers.«arxiv-2203.13164».multivariateLocalMean`,
  `Papers.«arxiv-2203.13164».multivariateLocalConditionalPDF`,
  `Papers.«arxiv-2203.13164».multivariateLocalLogRatio`,
  `Papers.«arxiv-2203.13164».multivariateGMRFKLDiv`,
  `Papers.«arxiv-2203.13164».multivariateGMRFSymKLDiv`,
  `Papers.«arxiv-2203.13164».multivariatePseudoLogLik`,
  `Papers.«arxiv-2203.13164».multivariateBetaMPLEuclidean`,
  `Papers.«arxiv-2203.13164».multivariateBetaMPL`: multivariate local conditional density,
  closed-form KL and symmetrized KL divergences, and maximum pseudo-likelihood estimators.

## Source correspondence

* Section 2, Equation `\label{eq:GMRF}` in `ecrc-template.tex`
  (`arXiv:2203.13164v1`): `univariateLocalMean`, `univariateLocalConditionalPDF`,
  `univariateLocalConditionalLaw`.
* Section 2.1, Equations `\label{eq:DKLpq}`–`\label{eq:KL_GMRF_sym}` and Figure
  `\label{fig:cov_matrix}` (`matriz_covariancia.pdf`): `univariateLocalLogRatio`,
  `univariateGMRFKLDiv`, `univariateGMRFSymKLDiv`, `patchOffCenterRow`, `patchDeletedSubmatrix`,
  `vectorEntrySum`, `matrixEntrySum`, `univariatePatchGMRFKLDiv`, `univariatePatchGMRFSymKLDiv`,
  `secondOrderNeighbors`.
* Section 2.2, Equations `\label{eq:GMRF_PL}` and `\label{eq:BetaMPL}`:
  `univariatePseudoLogLik`, `univariateBetaMPL`, `patchSampleCovariance`,
  `univariatePatchBetaMPL`.
* Section 3, multivariate local conditional density, KL divergence, and MPL estimator:
  `multivariateLocalMean`, `multivariateLocalConditionalPDF`, `multivariateLocalLogRatio`,
  `multivariateGMRFKLDiv`, `multivariateGMRFSymKLDiv`, `multivariatePseudoLogLik`,
  `multivariateBetaMPLEuclidean`, `multivariateBetaMPL`. Both the paper's unweighted ratio
  (`multivariateBetaMPLEuclidean`) and the exact precision-weighted maximizer
  (`multivariateBetaMPL`) are defined here; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2203_13164

/-! ### Univariate Pairwise Isotropic GMRF Local Model and KL Divergence -/

section UnivariateDefs

variable {V : Type*}

/-- Conditional mean `μ + β * ∑ j ∈ η, (x j - μ)` of a site in a univariate pairwise isotropic
Gaussian-Markov random field given its neighborhood `η`. -/
noncomputable def univariateLocalMean (η : Finset V) (μ β : ℝ) (x : V → ℝ) : ℝ :=
  μ + β * ∑ j ∈ η, (x j - μ)

theorem univariateLocalMean_def (η : Finset V) (μ β : ℝ) (x : V → ℝ) :
    univariateLocalMean η μ β x = μ + β * ∑ j ∈ η, (x j - μ) :=
  rfl

@[simp]
theorem univariateLocalMean_zero_beta (η : Finset V) (μ : ℝ) (x : V → ℝ) :
    univariateLocalMean η μ 0 x = μ := by
  simp [univariateLocalMean]

/-- Local conditional probability density function of site `i` given neighborhood `η` in a
univariate pairwise isotropic GMRF with mean `μ`, variance `v`, and inverse temperature `β`. -/
noncomputable def univariateLocalConditionalPDF (η : Finset V) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
    (i : V) (x : V → ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (univariateLocalMean η μ β x) v (x i)

theorem univariateLocalConditionalPDF_def (η : Finset V) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
    (i : V) (x : V → ℝ) :
    univariateLocalConditionalPDF η μ v β i x =
      ProbabilityTheory.gaussianPDFReal (univariateLocalMean η μ β x) v (x i) :=
  rfl

/-- Local conditional Gaussian Borel probability measure at a site given neighborhood `η` in a
univariate pairwise isotropic GMRF with mean `μ`, variance `v`, and inverse temperature `β`. -/
noncomputable def univariateLocalConditionalLaw (η : Finset V) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
    (x : V → ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal (univariateLocalMean η μ β x) v

theorem univariateLocalConditionalLaw_def (η : Finset V) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
    (x : V → ℝ) :
    univariateLocalConditionalLaw η μ v β x =
      ProbabilityTheory.gaussianReal (univariateLocalMean η μ β x) v :=
  rfl

/-- Pointwise log-likelihood ratio `log (p(xᵢ | η, θ₁) / q(xᵢ | η, θ₂))` between two univariate
pairwise isotropic GMRF local conditional densities at site `i`. -/
noncomputable def univariateLocalLogRatio (η : Finset V) (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ : ℝ)
    (μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (i : V) (x : V → ℝ) : ℝ :=
  Real.log (univariateLocalConditionalPDF η μ₁ v₁ β₁ i x /
    univariateLocalConditionalPDF η μ₂ v₂ β₂ i x)

theorem univariateLocalLogRatio_def (η : Finset V) (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ : ℝ)
    (μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (i : V) (x : V → ℝ) :
    univariateLocalLogRatio η μ₁ v₁ β₁ μ₂ v₂ β₂ i x =
      Real.log (univariateLocalConditionalPDF η μ₁ v₁ β₁ i x /
        univariateLocalConditionalPDF η μ₂ v₂ β₂ i x) :=
  rfl

/-- Closed-form Kullback–Leibler divergence `D_KL(p, q)` between two univariate pairwise isotropic
GMRFs with parameters `(μ₁, v₁, β₁)` and `(μ₂, v₂, β₂)`, neighborhood `η` of size `Δ = η.card`,
and covariance function `σ` under `p`. -/
noncomputable def univariateGMRFKLDiv (η : Finset V) (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ : ℝ)
    (μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (σ : V → V → ℝ) (i : V) : ℝ :=
  Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) -
    (1 / (2 * (v₁ : ℝ))) *
      ((v₁ : ℝ) - 2 * β₁ * ∑ j ∈ η, σ i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k) +
    (1 / (2 * (v₂ : ℝ))) *
      (((v₁ : ℝ) - 2 * β₂ * ∑ j ∈ η, σ i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k) +
        (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2)

theorem univariateGMRFKLDiv_def (η : Finset V) (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ : ℝ)
    (μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (σ : V → V → ℝ) (i : V) :
    univariateGMRFKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σ i =
      Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) -
        (1 / (2 * (v₁ : ℝ))) *
          ((v₁ : ℝ) - 2 * β₁ * ∑ j ∈ η, σ i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k) +
        (1 / (2 * (v₂ : ℝ))) *
          (((v₁ : ℝ) - 2 * β₂ * ∑ j ∈ η, σ i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k) +
            (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) :=
  rfl

/-- Closed-form symmetrized Kullback–Leibler divergence `2⁻¹ * (D_KL(p, q) + D_KL(q, p))` between
two univariate pairwise isotropic GMRFs with covariance functions `σp` and `σq`. -/
noncomputable def univariateGMRFSymKLDiv (η : Finset V) (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ : ℝ)
    (μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (σp σq : V → V → ℝ) (i : V) : ℝ :=
  (1 / (4 * (v₁ : ℝ) * (v₂ : ℝ))) *
    (((v₁ : ℝ) - (v₂ : ℝ)) ^ 2 -
      2 * (β₂ * (v₁ : ℝ) - β₁ * (v₂ : ℝ)) * ∑ j ∈ η, (σp i j - σq i j) +
      (β₂ ^ 2 * (v₁ : ℝ) - β₁ ^ 2 * (v₂ : ℝ)) * ∑ j ∈ η, ∑ k ∈ η, (σp j k - σq j k) +
      (μ₁ - μ₂) ^ 2 *
        ((v₁ : ℝ) * (1 - (η.card : ℝ) * β₂) ^ 2 + (v₂ : ℝ) * (1 - (η.card : ℝ) * β₁) ^ 2))

theorem univariateGMRFSymKLDiv_def (η : Finset V) (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ : ℝ)
    (μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (σp σq : V → V → ℝ) (i : V) :
    univariateGMRFSymKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σp σq i =
      (1 / (4 * (v₁ : ℝ) * (v₂ : ℝ))) *
        (((v₁ : ℝ) - (v₂ : ℝ)) ^ 2 -
          2 * (β₂ * (v₁ : ℝ) - β₁ * (v₂ : ℝ)) * ∑ j ∈ η, (σp i j - σq i j) +
          (β₂ ^ 2 * (v₁ : ℝ) - β₁ ^ 2 * (v₂ : ℝ)) * ∑ j ∈ η, ∑ k ∈ η, (σp j k - σq j k) +
          (μ₁ - μ₂) ^ 2 *
            ((v₁ : ℝ) * (1 - (η.card : ℝ) * β₂) ^ 2 + (v₂ : ℝ) * (1 - (η.card : ℝ) * β₁) ^ 2)) :=
  rfl

end UnivariateDefs

/-! ### Patch Covariance Decomposition (`ρ` and `Σ⁻`) and Entry-Sum Formulas -/

section PatchCovarianceDefs

/-- Off-center central row `ρ` extracted from a patch covariance matrix `Sp` around center `c`,
recording covariances between the center variable and its neighbors `j ∈ Finset.univ.erase c`. -/
def patchOffCenterRow {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) (Sp : Matrix ι ι ℝ) :
    ↥(Finset.univ.erase c) → ℝ :=
  fun j ↦ Sp c j.1

theorem patchOffCenterRow_def {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (Sp : Matrix ι ι ℝ) :
    patchOffCenterRow c Sp = fun j : ↥(Finset.univ.erase c) ↦ Sp c j.1 :=
  rfl

@[simp]
theorem patchOffCenterRow_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (Sp : Matrix ι ι ℝ) (j : ↥(Finset.univ.erase c)) :
    patchOffCenterRow c Sp j = Sp c j.1 :=
  rfl

/-- Principal submatrix `Σ⁻` obtained by deleting the central row `c` and central column `c` from
the patch covariance matrix `Sp`. -/
def patchDeletedSubmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) (Sp : Matrix ι ι ℝ) :
    Matrix ↥(Finset.univ.erase c) ↥(Finset.univ.erase c) ℝ :=
  Matrix.of fun j k ↦ Sp j.1 k.1

theorem patchDeletedSubmatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (Sp : Matrix ι ι ℝ) :
    patchDeletedSubmatrix c Sp =
      Matrix.of fun j k : ↥(Finset.univ.erase c) ↦ Sp j.1 k.1 :=
  rfl

@[simp]
theorem patchDeletedSubmatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (Sp : Matrix ι ι ℝ) (j k : ↥(Finset.univ.erase c)) :
    patchDeletedSubmatrix c Sp j k = Sp j.1 k.1 :=
  rfl

/-- Entry-sum functional `‖v‖₊ = ∑ j, v j` on a finite vector. -/
def vectorEntrySum {κ : Type*} [Fintype κ] (v : κ → ℝ) : ℝ :=
  ∑ j, v j

theorem vectorEntrySum_def {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    vectorEntrySum v = ∑ j, v j :=
  rfl

/-- Entry-sum functional `‖A‖₊ = ∑ j, ∑ k, A j k` on a finite matrix. -/
def matrixEntrySum {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) : ℝ :=
  ∑ j, ∑ k, A j k

theorem matrixEntrySum_def {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) :
    matrixEntrySum A = ∑ j, ∑ k, A j k :=
  rfl

/-- Patch-covariance representation of the univariate GMRF Kullback–Leibler divergence in terms
of `‖ρ⁽ᵖ⁾‖₊` and `‖Σ₍ₚ₎⁻‖₊` around center site `c` with `Δ = Fintype.card ι - 1` neighbors. -/
noncomputable def univariatePatchGMRFKLDiv {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (Sp : Matrix ι ι ℝ) : ℝ :=
  Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) -
    (1 / (2 * (v₁ : ℝ))) *
      ((v₁ : ℝ) - 2 * β₁ * vectorEntrySum (patchOffCenterRow c Sp) +
        β₁ ^ 2 * matrixEntrySum (patchDeletedSubmatrix c Sp)) +
    (1 / (2 * (v₂ : ℝ))) *
      (((v₁ : ℝ) - 2 * β₂ * vectorEntrySum (patchOffCenterRow c Sp) +
          β₂ ^ 2 * matrixEntrySum (patchDeletedSubmatrix c Sp)) +
        (μ₁ - μ₂) ^ 2 * (1 - ((Fintype.card ι - 1 : ℕ) : ℝ) * β₂) ^ 2)

theorem univariatePatchGMRFKLDiv_def {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (Sp : Matrix ι ι ℝ) :
    univariatePatchGMRFKLDiv c μ₁ v₁ β₁ μ₂ v₂ β₂ Sp =
      Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) -
        (1 / (2 * (v₁ : ℝ))) *
          ((v₁ : ℝ) - 2 * β₁ * vectorEntrySum (patchOffCenterRow c Sp) +
            β₁ ^ 2 * matrixEntrySum (patchDeletedSubmatrix c Sp)) +
        (1 / (2 * (v₂ : ℝ))) *
          (((v₁ : ℝ) - 2 * β₂ * vectorEntrySum (patchOffCenterRow c Sp) +
              β₂ ^ 2 * matrixEntrySum (patchDeletedSubmatrix c Sp)) +
            (μ₁ - μ₂) ^ 2 * (1 - ((Fintype.card ι - 1 : ℕ) : ℝ) * β₂) ^ 2) :=
  rfl

/-- Patch-covariance representation of the symmetrized univariate GMRF Kullback–Leibler
divergence in terms of `‖ρ⁽ᵖ⁾‖₊`, `‖ρ⁽q⁾‖₊`, `‖Σ₍ₚ₎⁻‖₊`, and `‖Σ₍q₎⁻‖₊`. -/
noncomputable def univariatePatchGMRFSymKLDiv {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (Sp Sq : Matrix ι ι ℝ) : ℝ :=
  (1 / (4 * (v₁ : ℝ) * (v₂ : ℝ))) *
    (((v₁ : ℝ) - (v₂ : ℝ)) ^ 2 -
      2 * (β₂ * (v₁ : ℝ) - β₁ * (v₂ : ℝ)) *
        (vectorEntrySum (patchOffCenterRow c Sp) - vectorEntrySum (patchOffCenterRow c Sq)) +
      (β₂ ^ 2 * (v₁ : ℝ) - β₁ ^ 2 * (v₂ : ℝ)) *
        (matrixEntrySum (patchDeletedSubmatrix c Sp) -
          matrixEntrySum (patchDeletedSubmatrix c Sq)) +
      (μ₁ - μ₂) ^ 2 *
        ((v₁ : ℝ) * (1 - ((Fintype.card ι - 1 : ℕ) : ℝ) * β₂) ^ 2 +
          (v₂ : ℝ) * (1 - ((Fintype.card ι - 1 : ℕ) : ℝ) * β₁) ^ 2))

theorem univariatePatchGMRFSymKLDiv_def {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (Sp Sq : Matrix ι ι ℝ) :
    univariatePatchGMRFSymKLDiv c μ₁ v₁ β₁ μ₂ v₂ β₂ Sp Sq =
      (1 / (4 * (v₁ : ℝ) * (v₂ : ℝ))) *
        (((v₁ : ℝ) - (v₂ : ℝ)) ^ 2 -
          2 * (β₂ * (v₁ : ℝ) - β₁ * (v₂ : ℝ)) *
            (vectorEntrySum (patchOffCenterRow c Sp) - vectorEntrySum (patchOffCenterRow c Sq)) +
          (β₂ ^ 2 * (v₁ : ℝ) - β₁ ^ 2 * (v₂ : ℝ)) *
            (matrixEntrySum (patchDeletedSubmatrix c Sp) -
              matrixEntrySum (patchDeletedSubmatrix c Sq)) +
          (μ₁ - μ₂) ^ 2 *
            ((v₁ : ℝ) * (1 - ((Fintype.card ι - 1 : ℕ) : ℝ) * β₂) ^ 2 +
              (v₂ : ℝ) * (1 - ((Fintype.card ι - 1 : ℕ) : ℝ) * β₁) ^ 2)) :=
  rfl

/-- The `8` neighbor indices of the central site `4 : Fin 9` in a `3 × 3` second-order lattice
patch (`Δ = 8`). -/
def secondOrderNeighbors : Finset (Fin 9) :=
  Finset.univ.erase 4

theorem secondOrderNeighbors_def :
    secondOrderNeighbors = Finset.univ.erase (4 : Fin 9) :=
  rfl

@[simp]
theorem card_secondOrderNeighbors : secondOrderNeighbors.card = 8 := by
  decide

end PatchCovarianceDefs

/-! ### Univariate Maximum Pseudo-Likelihood Estimation -/

section UnivariateMPLDefs

variable {V : Type*}

/-- Univariate log pseudo-likelihood function `log L(θ; X)` at site `i` across `n` samples. -/
noncomputable def univariatePseudoLogLik {n : ℕ} (η : Finset V) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
    (X : Fin n → V → ℝ) (i : V) : ℝ :=
  -((n : ℝ) / 2) * Real.log (2 * Real.pi * (v : ℝ)) -
    (1 / (2 * (v : ℝ))) *
      ∑ m : Fin n, (X m i - μ - β * ∑ j ∈ η, (X m j - μ)) ^ 2

theorem univariatePseudoLogLik_def {n : ℕ} (η : Finset V) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
    (X : Fin n → V → ℝ) (i : V) :
    univariatePseudoLogLik η μ v β X i =
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * (v : ℝ)) -
        (1 / (2 * (v : ℝ))) *
          ∑ m : Fin n, (X m i - μ - β * ∑ j ∈ η, (X m j - μ)) ^ 2 :=
  rfl

/-- Closed-form univariate maximum pseudo-likelihood estimator `β̂_MPL` for the inverse
temperature parameter `β` from `n` samples at site `i`. -/
noncomputable def univariateBetaMPL {n : ℕ} (η : Finset V) (μ : ℝ)
    (X : Fin n → V → ℝ) (i : V) : ℝ :=
  (∑ m : Fin n, (X m i - μ) * ∑ j ∈ η, (X m j - μ)) /
    (∑ m : Fin n, (∑ j ∈ η, (X m j - μ)) ^ 2)

theorem univariateBetaMPL_def {n : ℕ} (η : Finset V) (μ : ℝ) (X : Fin n → V → ℝ) (i : V) :
    univariateBetaMPL η μ X i =
      (∑ m : Fin n, (X m i - μ) * ∑ j ∈ η, (X m j - μ)) /
        (∑ m : Fin n, (∑ j ∈ η, (X m j - μ)) ^ 2) :=
  rfl

/-- Sample covariance matrix `(1 / n) ∑ m, (P m u - μ) * (P m v - μ)` of `n` centered patch
vectors `P : Fin n → ι → ℝ`. -/
noncomputable def patchSampleCovariance {n : ℕ} {ι : Type*} (μ : ℝ) (P : Fin n → ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun u v ↦ (1 / (n : ℝ)) * ∑ m : Fin n, (P m u - μ) * (P m v - μ)

theorem patchSampleCovariance_def {n : ℕ} {ι : Type*} (μ : ℝ) (P : Fin n → ι → ℝ) :
    patchSampleCovariance μ P =
      Matrix.of fun u v ↦ (1 / (n : ℝ)) * ∑ m : Fin n, (P m u - μ) * (P m v - μ) :=
  rfl

@[simp]
theorem patchSampleCovariance_apply {n : ℕ} {ι : Type*} (μ : ℝ) (P : Fin n → ι → ℝ) (u v : ι) :
    patchSampleCovariance μ P u v =
      (1 / (n : ℝ)) * ∑ m : Fin n, (P m u - μ) * (P m v - μ) :=
  rfl

/-- Patch covariance ratio `‖ρ‖₊ / ‖Σ⁻‖₊` for the univariate maximum pseudo-likelihood
estimator of `β` around center site `c`. -/
noncomputable def univariatePatchBetaMPL {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (Sp : Matrix ι ι ℝ) : ℝ :=
  vectorEntrySum (patchOffCenterRow c Sp) / matrixEntrySum (patchDeletedSubmatrix c Sp)

theorem univariatePatchBetaMPL_def {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (Sp : Matrix ι ι ℝ) :
    univariatePatchBetaMPL c Sp =
      vectorEntrySum (patchOffCenterRow c Sp) / matrixEntrySum (patchDeletedSubmatrix c Sp) :=
  rfl

end UnivariateMPLDefs

/-! ### Multivariate Pairwise Isotropic GMRF Local Model, KL Divergence, and MPL -/

section MultivariateDefs

variable {V : Type*}

/-- Conditional mean vector `μ + β • ∑ j ∈ η, (x j - μ)` in `EuclideanSpace ℝ ι` for a
multivariate pairwise isotropic Gaussian-Markov random field. -/
noncomputable def multivariateLocalMean {ι : Type*} (η : Finset V)
    (μ : EuclideanSpace ℝ ι) (β : ℝ) (x : V → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  μ + β • ∑ j ∈ η, (x j - μ)

theorem multivariateLocalMean_def {ι : Type*} (η : Finset V)
    (μ : EuclideanSpace ℝ ι) (β : ℝ) (x : V → EuclideanSpace ℝ ι) :
    multivariateLocalMean η μ β x = μ + β • ∑ j ∈ η, (x j - μ) :=
  rfl

@[simp]
theorem multivariateLocalMean_zero_beta {ι : Type*} (η : Finset V)
    (μ : EuclideanSpace ℝ ι) (x : V → EuclideanSpace ℝ ι) :
    multivariateLocalMean η μ 0 x = μ := by
  simp [multivariateLocalMean]

/-- Local conditional multivariate Gaussian density at site `i` given neighborhood `η` in a
multivariate pairwise isotropic GMRF with mean `μ`, covariance matrix `Σ`, and inverse
temperature `β`. -/
noncomputable def multivariateLocalConditionalPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (β : ℝ)
    (i : V) (x : V → EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (multivariateLocalMean η μ β x) S (x i)

theorem multivariateLocalConditionalPDF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (β : ℝ)
    (i : V) (x : V → EuclideanSpace ℝ ι) :
    multivariateLocalConditionalPDF η μ S β i x =
      TauCeti.Probability.multivariateGaussianPDFReal (multivariateLocalMean η μ β x) S (x i) :=
  rfl

/-- Pointwise log-likelihood ratio `log (p(xᵢ | η, θ₁) / q(xᵢ | η, θ₂))` between two
multivariate pairwise isotropic GMRF local conditional densities at site `i`. -/
noncomputable def multivariateLocalLogRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) (β₁ : ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) (β₂ : ℝ)
    (i : V) (x : V → EuclideanSpace ℝ ι) : ℝ :=
  Real.log (multivariateLocalConditionalPDF η μ₁ S₁ β₁ i x /
    multivariateLocalConditionalPDF η μ₂ S₂ β₂ i x)

theorem multivariateLocalLogRatio_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) (β₁ : ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) (β₂ : ℝ)
    (i : V) (x : V → EuclideanSpace ℝ ι) :
    multivariateLocalLogRatio η μ₁ S₁ β₁ μ₂ S₂ β₂ i x =
      Real.log (multivariateLocalConditionalPDF η μ₁ S₁ β₁ i x /
        multivariateLocalConditionalPDF η μ₂ S₂ β₂ i x) :=
  rfl

/-- Closed-form Kullback–Leibler divergence `D_KL(p, q)` between two multivariate pairwise
isotropic GMRFs with parameters `(μ₁, Σ₁, β₁)` and `(μ₂, Σ₂, β₂)` and site cross-covariance
matrices `Sp u v` under `p`. -/
noncomputable def multivariateGMRFKLDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) (β₁ : ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) (β₂ : ℝ)
    (Sp : V → V → Matrix ι ι ℝ) (i : V) : ℝ :=
  (1 / 2) * Real.log (S₂.det / S₁.det) -
    (1 / 2) *
      ((Fintype.card ι : ℝ) - 2 * β₁ * ∑ j ∈ η, (S₁⁻¹ * Sp i j).trace +
        β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (S₁⁻¹ * Sp j k).trace) +
    (1 / 2) *
      ((S₂⁻¹ * S₁).trace - 2 * β₂ * ∑ j ∈ η, (S₂⁻¹ * Sp i j).trace +
        β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (S₂⁻¹ * Sp j k).trace +
        (1 - (η.card : ℝ) * β₂) ^ 2 * inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂)))

theorem multivariateGMRFKLDiv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) (β₁ : ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) (β₂ : ℝ)
    (Sp : V → V → Matrix ι ι ℝ) (i : V) :
    multivariateGMRFKLDiv η μ₁ S₁ β₁ μ₂ S₂ β₂ Sp i =
      (1 / 2) * Real.log (S₂.det / S₁.det) -
        (1 / 2) *
          ((Fintype.card ι : ℝ) - 2 * β₁ * ∑ j ∈ η, (S₁⁻¹ * Sp i j).trace +
            β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (S₁⁻¹ * Sp j k).trace) +
        (1 / 2) *
          ((S₂⁻¹ * S₁).trace - 2 * β₂ * ∑ j ∈ η, (S₂⁻¹ * Sp i j).trace +
            β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (S₂⁻¹ * Sp j k).trace +
            (1 - (η.card : ℝ) * β₂) ^ 2 * inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂))) :=
  rfl

/-- Symmetrized Kullback–Leibler divergence `2⁻¹ * (D_KL(p, q) + D_KL(q, p))` between two
multivariate pairwise isotropic GMRFs. -/
noncomputable def multivariateGMRFSymKLDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) (β₁ : ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) (β₂ : ℝ)
    (Sp Sq : V → V → Matrix ι ι ℝ) (i : V) : ℝ :=
  (1 / 2) *
    (multivariateGMRFKLDiv η μ₁ S₁ β₁ μ₂ S₂ β₂ Sp i +
      multivariateGMRFKLDiv η μ₂ S₂ β₂ μ₁ S₁ β₁ Sq i)

theorem multivariateGMRFSymKLDiv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) (β₁ : ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) (β₂ : ℝ)
    (Sp Sq : V → V → Matrix ι ι ℝ) (i : V) :
    multivariateGMRFSymKLDiv η μ₁ S₁ β₁ μ₂ S₂ β₂ Sp Sq i =
      (1 / 2) *
        (multivariateGMRFKLDiv η μ₁ S₁ β₁ μ₂ S₂ β₂ Sp i +
          multivariateGMRFKLDiv η μ₂ S₂ β₂ μ₁ S₁ β₁ Sq i) :=
  rfl

/-- Multivariate log pseudo-likelihood function at site `i` across `n` vector-valued samples
(including the `n` multiplicity on the Gaussian normalization constants). -/
noncomputable def multivariatePseudoLogLik {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (β : ℝ)
    (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) : ℝ :=
  -((n : ℝ) * (Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
    ((n : ℝ) / 2) * Real.log S.det -
    (1 / 2) *
      ∑ m : Fin n,
        inner ℝ (X m i - μ - β • ∑ j ∈ η, (X m j - μ))
          (S⁻¹.toEuclideanLin (X m i - μ - β • ∑ j ∈ η, (X m j - μ)))

theorem multivariatePseudoLogLik_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (β : ℝ)
    (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) :
    multivariatePseudoLogLik η μ S β X i =
      -((n : ℝ) * (Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        ((n : ℝ) / 2) * Real.log S.det -
        (1 / 2) *
          ∑ m : Fin n,
            inner ℝ (X m i - μ - β • ∑ j ∈ η, (X m j - μ))
              (S⁻¹.toEuclideanLin (X m i - μ - β • ∑ j ∈ η, (X m j - μ))) :=
  rfl

/-- Unweighted Euclidean inner-product ratio stated in Equation `\label{eq:MPL}` of Section 3.2
for the multivariate inverse temperature estimator (exact only when `Σ` is a scalar multiple
of the identity matrix). -/
noncomputable def multivariateBetaMPLEuclidean {n : ℕ} {ι : Type*} [Fintype ι]
    (η : Finset V) (μ : EuclideanSpace ℝ ι)
    (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) : ℝ :=
  (∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - μ) (X m j - μ)) /
    (∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η, inner ℝ (X m j - μ) (X m k - μ))

theorem multivariateBetaMPLEuclidean_def {n : ℕ} {ι : Type*} [Fintype ι]
    (η : Finset V) (μ : EuclideanSpace ℝ ι)
    (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) :
    multivariateBetaMPLEuclidean η μ X i =
      (∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - μ) (X m j - μ)) /
        (∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η, inner ℝ (X m j - μ) (X m k - μ)) :=
  rfl

/-- Exact precision-weighted maximum pseudo-likelihood estimator `β̂_MPL(Σ)` maximizing the
multivariate log pseudo-likelihood for a general positive-definite covariance matrix `Σ`. -/
noncomputable def multivariateBetaMPL {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) : ℝ :=
  (∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m j - μ))) /
    (∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η, inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ)))

theorem multivariateBetaMPL_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) :
    multivariateBetaMPL η μ S X i =
      (∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m j - μ))) /
        (∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η, inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ))) :=
  rfl

end MultivariateDefs

end Papers.arxiv_2203_13164
