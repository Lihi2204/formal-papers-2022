module

/- Source paper attribution (adapted work):
   Adapted from: Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   "A Bayesian Approach to CT Reconstruction with Uncertain Geometry",
   arXiv:2203.01045 (v1), https://arxiv.org/abs/2203.01045.
   Copyright (c) 2022 Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2203_01045.BayesianModel
public import Papers.arxiv_2203_01045.FanBeamGeometry
public import Papers.arxiv_2203_01045.StochasticOptimization

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Center-of-Rotation Metropolis–Hastings and Hierarchical Metropolis-within-Gibbs

Formalization of the random-walk Metropolis–Hastings transition kernel for the center-of-rotation
offset $c \in \mathbb{R}$, its detailed balance, stationarity, and total-variation ergodicity,
together with the exact four-block hierarchical Metropolis-within-Gibbs Markov kernel on
`EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ` and its specialization to the SparseBeads 2D fan-beam CT
geometry from Pedersen, Jørgensen, and Andersen (`arXiv:2203.01045v1`, Sections 4.2 and 5.1).

## Main declarations

- **Proposal and acceptance ratio for `c`**: `ProbabilityTheory.BayesianCT.corProposalPDF`,
  `ProbabilityTheory.BayesianCT.corProposalPDF_eq`,
  `ProbabilityTheory.BayesianCT.corProposalPDF_symm`,
  `ProbabilityTheory.BayesianCT.corProposalPDF_pos`,
  `ProbabilityTheory.BayesianCT.lintegral_corProposalPDF_eq_one`,
  `ProbabilityTheory.BayesianCT.corAcceptProb`,
  `ProbabilityTheory.BayesianCT.corAcceptProb_eq_min_div_corCondUnnormDensity`,
  `ProbabilityTheory.BayesianCT.corAcceptProb_eq_min_exp`,
  `ProbabilityTheory.BayesianCT.ofReal_corAcceptProb_eq_targetRatioAcceptProb`,
  `ProbabilityTheory.BayesianCT.ofReal_corAcceptProb_eq_mhAcceptProb`.
- **Single-step and iterated center-of-rotation MH kernels**:
  `ProbabilityTheory.BayesianCT.corMHKernel`, `ProbabilityTheory.BayesianCT.corMHIterKernel`,
  `ProbabilityTheory.BayesianCT.isMarkovKernel_corMHKernel`,
  `ProbabilityTheory.BayesianCT.isMarkovKernel_corMHIterKernel`,
  `ProbabilityTheory.BayesianCT.isReversible_corMHKernel`,
  `ProbabilityTheory.BayesianCT.invariant_corMHKernel`,
  `ProbabilityTheory.BayesianCT.invariant_corMHIterKernel`,
  `ProbabilityTheory.BayesianCT.tendsto_tvDist_corMHIterKernel_apply_zero`.
- **Exact four-block hierarchical Metropolis-within-Gibbs sampler**:
  `ProbabilityTheory.BayesianCT.xCondMeasure_eq_map_rtoSol`,
  `ProbabilityTheory.BayesianCT.lambdaGibbsKernel`, `ProbabilityTheory.BayesianCT.deltaGibbsKernel`,
  `ProbabilityTheory.BayesianCT.corBlockMHStepKernel`,
  `ProbabilityTheory.BayesianCT.corBlockMHKernel`, `ProbabilityTheory.BayesianCT.xGibbsKernel`,
  `ProbabilityTheory.BayesianCT.exactHierarchicalMwGKernel`,
  `ProbabilityTheory.BayesianCT.isMarkovKernel_exactHierarchicalMwGKernel`,
  `ProbabilityTheory.BayesianCT.invariant_exactHierarchicalMwGKernel`,
  `ProbabilityTheory.BayesianCT.invariant_pow_exactHierarchicalMwGKernel`,
  `ProbabilityTheory.BayesianCT.sparseBeads_mwg_stationarity_and_ergodicity`.

## Source correspondence

- `main.tex` (`arXiv:2203.01045v1`):
  - Section 4.2, Algorithm 1 (, lines 191–208, 234): `corProposalPDF`,
    `corProposalPDF_eq`, `corProposalPDF_symm`, `corProposalPDF_pos`,
    `lintegral_corProposalPDF_eq_one`, `proposalDensityKernel_corProposalPDF_eq_gaussianReal`,
    `corAcceptProb`, `corAcceptProb_eq_min_div_corCondUnnormDensity`, `corAcceptProb_eq_min_exp`,
    `corAcceptProb_pos`, `corAcceptProb_le_one`, `corAcceptProb_self`,
    `ofReal_corAcceptProb_eq_mhAcceptProb`, `map_acceptRejectStep_corProposal_eq_corMHKernel`,
    `corMHKernel`, `corMHIterKernel`, `isMarkovKernel_corMHKernel`,
    `isMarkovKernel_corMHIterKernel`, `isReversible_corMHKernel`, `invariant_corMHKernel`,
    `invariant_corMHIterKernel`, `acceptRejectRejectionProb_corMHKernel_lt_one`,
    `tendsto_tvDist_corMHIterKernel_comp_zero`, `tendsto_tvDist_corMHIterKernel_apply_zero`.
  - Section 4.1 (, , lines 154–164) &
    Section 4.2, Algorithm 2 (, lines 209–235):
    `xCondMeasure_eq_map_rtoSol`, `lambdaGibbsKernel`, `deltaGibbsKernel`, `corBlockMHStepKernel`,
    `corBlockMHKernel`, `xGibbsKernel`, `exactHierarchicalMwGKernel`,
    `isMarkovKernel_lambdaGibbsKernel`, `isMarkovKernel_deltaGibbsKernel`,
    `isMarkovKernel_corBlockMHKernel`, `isMarkovKernel_xGibbsKernel`,
    `isMarkovKernel_exactHierarchicalMwGKernel`, `invariant_lambdaGibbsKernel`,
    `invariant_deltaGibbsKernel`, `invariant_corBlockMHKernel`, `invariant_xGibbsKernel`,
    `invariant_exactHierarchicalMwGKernel`, `invariant_pow_exactHierarchicalMwGKernel`.
  - Section 2.1 (line 77) & Section 5.1 (line 253): `sparseBeads_mwg_stationarity_and_ergodicity`.

## Formalization Notes

None in Section 4.2; Algorithm 2 (, line 215) lists the
input Gamma shape parameters symbolically as `\gamma_\lambda, \gamma_\delta` while lines 219–220
use `\alpha_\lambda, \alpha_\delta` consistently with Sections 3.2 and 4.1.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace ProbabilityTheory.BayesianCT

/-! ### 1. Gaussian Random-Walk Proposal and Acceptance Ratio for Center-of-Rotation Offset -/

section CorProposalAndAcceptance

/-- Symmetric Gaussian random-walk proposal density $\mathcal{N}(c, s^2)(c_{\mathrm{prop}})$ with
step size $s \in \mathbb{R}$. -/
def corProposalPDF (s c c_prop : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal c ⟨s ^ 2, sq_nonneg s⟩ c_prop

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corProposalPDF`. -/
theorem corProposalPDF_def (s c : ℝ) : corProposalPDF s c =
    fun c_prop ↦ ProbabilityTheory.gaussianPDFReal c ⟨s ^ 2, sq_nonneg s⟩ c_prop := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.BayesianCT.corProposalPDF`. -/
@[simp, grind =]
theorem corProposalPDF_apply (s c c_prop : ℝ) : corProposalPDF s c c_prop =
    ProbabilityTheory.gaussianPDFReal c ⟨s ^ 2, sq_nonneg s⟩ c_prop := by rfl

/-- Closed-form Gaussian density $(2\pi s^2)^{-1/2}\exp(-(c_{\mathrm{prop}} - c)^2/(2s^2))$ for
`corProposalPDF` when $0 < s$. -/
theorem corProposalPDF_eq {s : ℝ} (hs : 0 < s) (c c_prop : ℝ) :
    corProposalPDF s c c_prop = (2 * Real.pi * s ^ 2) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(c_prop - c) ^ 2 / (2 * s ^ 2)) := by
  have hpi : 0 ≤ 2 * Real.pi * s ^ 2 := by positivity
  change (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ * Real.exp (-(c_prop - c) ^ 2 / (2 * s ^ 2)) = _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi, show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]

/-- Exact symmetry $q_s(c, c_{\mathrm{prop}}) = q_s(c_{\mathrm{prop}}, c)$ of `corProposalPDF`. -/
theorem corProposalPDF_symm (s c c_prop : ℝ) :
    corProposalPDF s c c_prop = corProposalPDF s c_prop c := by
  change (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ * Real.exp (-(c_prop - c) ^ 2 / (2 * s ^ 2)) =
    (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ * Real.exp (-(c - c_prop) ^ 2 / (2 * s ^ 2))
  rw [show (c_prop - c) ^ 2 = (c - c_prop) ^ 2 by ring]

/-- Strict positivity of `corProposalPDF` everywhere on $\mathbb{R}^2$ when $0 < s$. -/
theorem corProposalPDF_pos {s : ℝ} (hs : 0 < s) (c c_prop : ℝ) : 0 < corProposalPDF s c c_prop :=
  gaussianPDFReal_pos c ⟨s ^ 2, sq_nonneg s⟩ c_prop
    (fun h0 ↦ (pow_ne_zero 2 hs.ne') (congrArg NNReal.toReal h0))

/-- Joint measurability of `(c, c_prop) ↦ corProposalPDF s c c_prop` on $\mathbb{R}^2$. -/
theorem measurable_uncurry_corProposalPDF (s : ℝ) :
    Measurable (Function.uncurry (corProposalPDF s)) := by
  have hcomp : Function.uncurry (corProposalPDF s) =
      fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 ⟨s ^ 2, sq_nonneg s⟩ p.2 := by
    ext ⟨c, c_prop⟩; exact corProposalPDF_apply s c c_prop
  rw [hcomp]
  exact measurable_uncurry_gaussianPDFReal.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- Exact unit lower Lebesgue integral of `corProposalPDF s c` for $0 < s$. -/
theorem lintegral_corProposalPDF_eq_one {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∫⁻ c_prop, ENNReal.ofReal (corProposalPDF s c c_prop) = 1 := by
  simp_rw [corProposalPDF_apply]
  exact lintegral_gaussianPDF_eq_one c
    (fun h0 ↦ (pow_ne_zero 2 hs.ne') (congrArg NNReal.toReal h0))

/-- Identification of the Lebesgue proposal density kernel of `corProposalPDF s` at state $c$ with
`gaussianReal c ⟨s ^ 2, sq_nonneg s⟩` when $0 < s$. -/
theorem proposalDensityKernel_corProposalPDF_eq_gaussianReal {s : ℝ} (hs : 0 < s) (c : ℝ) :
    proposalDensityKernel volume (fun c₁ c₂ ↦ ENNReal.ofReal (corProposalPDF s c₁ c₂)) c =
      gaussianReal c ⟨s ^ 2, sq_nonneg s⟩ := by
  have hv : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) ≠ 0 :=
    fun h0 ↦ (pow_ne_zero 2 hs.ne') (congrArg NNReal.toReal h0)
  rw [proposalDensityKernel_apply volume
    (show Measurable (Function.uncurry fun c₁ c₂ ↦ ENNReal.ofReal (corProposalPDF s c₁ c₂)) from
      (measurable_uncurry_corProposalPDF s).ennreal_ofReal) c,
    gaussianReal_of_var_ne_zero c hv]; rfl

/-- Metropolis–Hastings acceptance probability
$\min\bigl(1, \pi(c_{\mathrm{prop}} \mid x, \lambda, b) / \pi(c \mid x, \lambda, b)\bigr)$. -/
def corAcceptProb {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam c c_prop : ℝ) : ℝ :=
  min 1 (corCondPDF A b μ_c σ_c x lam c_prop / corCondPDF A b μ_c σ_c x lam c)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corAcceptProb`. -/
theorem corAcceptProb_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam c : ℝ) :
    corAcceptProb A b μ_c σ_c x lam c =
      fun c_prop ↦ min 1 (corCondPDF A b μ_c σ_c x lam c_prop / corCondPDF A b μ_c σ_c x lam c) :=
  by rfl

/-- Pointwise evaluation of `ProbabilityTheory.BayesianCT.corAcceptProb`. -/
@[simp, grind =]
theorem corAcceptProb_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam c c_prop : ℝ) : corAcceptProb A b μ_c σ_c x lam c c_prop =
      min 1 (corCondPDF A b μ_c σ_c x lam c_prop / corCondPDF A b μ_c σ_c x lam c) := by rfl

/-- Exact cancellation of the intractable normalizing constant `corCondPartitionZ` in
`corAcceptProb` for measurable $A$, $\sigma_c > 0$, and $\lambda \ge 0$. -/
theorem corAcceptProb_eq_min_div_corCondUnnormDensity {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m))
    (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c) (x : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) (c c_prop : ℝ) :
    corAcceptProb A b μ_c σ_c x lam c c_prop =
      min 1 (corCondUnnormDensity A b μ_c σ_c x lam c_prop /
        corCondUnnormDensity A b μ_c σ_c x lam c) := by
  rw [corAcceptProb_apply, corCondPDF_apply, corCondPDF_apply,
    div_div_div_cancel_right₀ (corCondPartitionZ_pos hA b μ_c hσ x hlam).ne']

/-- Closed-form exponential log-posterior-difference formula for `corAcceptProb` for measurable $A$,
$\sigma_c > 0$, and $\lambda \ge 0$. -/
theorem corAcceptProb_eq_min_exp {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (c c_prop : ℝ) :
    corAcceptProb A b μ_c σ_c x lam c c_prop =
      min 1 (Real.exp (-(lam / 2) *
        (‖(A c_prop).toEuclideanLin x - b‖ ^ 2 - ‖(A c).toEuclideanLin x - b‖ ^ 2) -
        ((c_prop - μ_c) ^ 2 - (c - μ_c) ^ 2) / (2 * σ_c ^ 2))) := by
  rw [corAcceptProb_eq_min_div_corCondUnnormDensity hA b μ_c hσ x hlam c c_prop,
    corCondUnnormDensity_apply, corCondUnnormDensity_apply, ← Real.exp_sub]
  congr 2; ring

/-- Strict positivity of `corAcceptProb` for measurable $A$, $\sigma_c > 0$, and $\lambda \ge 0$. -/
theorem corAcceptProb_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (c c_prop : ℝ) :
    0 < corAcceptProb A b μ_c σ_c x lam c c_prop := by
  rw [corAcceptProb_eq_min_div_corCondUnnormDensity hA b μ_c hσ x hlam c c_prop]
  exact lt_min zero_lt_one (div_pos (corCondUnnormDensity_pos A b μ_c σ_c x lam c_prop)
    (corCondUnnormDensity_pos A b μ_c σ_c x lam c))

/-- Upper bound `corAcceptProb ≤ 1` for all parameters. -/
theorem corAcceptProb_le_one {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam c c_prop : ℝ) : corAcceptProb A b μ_c σ_c x lam c c_prop ≤ 1 := by
  rw [corAcceptProb_apply]; exact min_le_left 1 _

/-- Every stationary proposal $c_{\mathrm{prop}} = c$ is accepted with probability $1$ when $A$ is
measurable, $\sigma_c > 0$, and $\lambda \ge 0$. -/
theorem corAcceptProb_self {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) :
    corAcceptProb A b μ_c σ_c x lam c c = 1 := by
  rw [corAcceptProb_eq_min_div_corCondUnnormDensity hA b μ_c hσ x hlam c c,
    div_self (corCondUnnormDensity_pos A b μ_c σ_c x lam c).ne', min_self]

/-- Joint measurability of `(c, c_prop) ↦ corAcceptProb A b μ_c σ_c x lam c c_prop` when $A$ is
measurable. -/
theorem measurable_uncurry_corAcceptProb {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Measurable (Function.uncurry (corAcceptProb A b μ_c σ_c x lam)) := by
  have hpdf : Measurable (corCondPDF A b μ_c σ_c x lam) := by
    rw [corCondPDF_def]; exact (measurable_corCondUnnormDensity hA b μ_c σ_c x lam).div_const _
  have heq : Function.uncurry (corAcceptProb A b μ_c σ_c x lam) =
      fun p : ℝ × ℝ ↦ min 1 (corCondPDF A b μ_c σ_c x lam p.2 /
        corCondPDF A b μ_c σ_c x lam p.1) := by
    ext ⟨c, c_prop⟩; exact corAcceptProb_apply A b μ_c σ_c x lam c c_prop
  rw [heq]; exact measurable_const.min ((hpdf.comp measurable_snd).div (hpdf.comp measurable_fst))

/-- Exact bridge from `corAcceptProb` to `ProbabilityTheory.targetRatioAcceptProb` on
`corCondUnnormDensity` for measurable $A$, $\sigma_c > 0$, and $\lambda \ge 0$. -/
theorem ofReal_corAcceptProb_eq_targetRatioAcceptProb {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m))
    (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c) (x : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) (c c_prop : ℝ) :
    ENNReal.ofReal (corAcceptProb A b μ_c σ_c x lam c c_prop) =
      ProbabilityTheory.targetRatioAcceptProb
        (fun c' ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c')) c c_prop := by
  have hc_pos := corCondUnnormDensity_pos A b μ_c σ_c x lam c
  have hc_ne : ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc_pos).ne'
  rw [corAcceptProb_eq_min_div_corCondUnnormDensity hA b μ_c hσ x hlam c c_prop,
    @targetRatioAcceptProb_of_ne_zero ℝ
      (fun c' ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c')) c c_prop hc_ne,
    ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hc_pos]

/-- Exact bridge from `corAcceptProb` to `ProbabilityTheory.mhAcceptProb` with symmetric Gaussian
proposal `corProposalPDF s` for measurable $A$, $\sigma_c > 0$, $\lambda \ge 0$, and $s > 0$. -/
theorem ofReal_corAcceptProb_eq_mhAcceptProb {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hs : 0 < s) (c c_prop : ℝ) :
    ENNReal.ofReal (corAcceptProb A b μ_c σ_c x lam c c_prop) =
      ProbabilityTheory.mhAcceptProb
        (fun c' ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c'))
        (fun c₁ c₂ ↦ ENNReal.ofReal (corProposalPDF s c₁ c₂)) c c_prop := by
  rw [ofReal_corAcceptProb_eq_targetRatioAcceptProb hA b μ_c hσ x hlam c c_prop]
  exact (mhAcceptProb_eq_targetRatioAcceptProb_of_symm
    (congrArg ENNReal.ofReal (corProposalPDF_symm s c c_prop))
    (ENNReal.ofReal_pos.mpr (corProposalPDF_pos hs c c_prop)) ENNReal.ofReal_ne_top).symm

end CorProposalAndAcceptance

/-! ### 2. Single-Step and Iterated Center-of-Rotation Metropolis–Hastings Kernels -/

section CorMHKernels

/-- Single-step random-walk Metropolis–Hastings Markov kernel on $\mathbb{R}$ targeting the
conditional posterior of $c$ given $(x, \lambda, b)$ with Gaussian proposal step size $s$. -/
def corMHKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam s : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  ProbabilityTheory.mhKernel MeasureTheory.volume
    (fun c ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c))
    (fun c c' ↦ ENNReal.ofReal (corProposalPDF s c c'))

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corMHKernel`. -/
theorem corMHKernel_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam s : ℝ) :
    corMHKernel A b μ_c σ_c x lam s = ProbabilityTheory.mhKernel MeasureTheory.volume
      (fun c ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c))
      (fun c c' ↦ ENNReal.ofReal (corProposalPDF s c c')) := by rfl

/-- Symmetric random-walk representation of `corMHKernel` as an `acceptRejectKernel` driven by
`targetRatioAcceptProb` when $A$ is measurable. -/
theorem corMHKernel_eq_acceptRejectKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam s : ℝ) :
    corMHKernel A b μ_c σ_c x lam s = acceptRejectKernel
      (proposalDensityKernel volume (fun c c' ↦ ENNReal.ofReal (corProposalPDF s c c')))
      (targetRatioAcceptProb
        (fun c ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c))) := by
  rw [corMHKernel_def]
  exact mhKernel_eq_acceptRejectKernel_of_symm volume
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam).ennreal_ofReal
    (measurable_uncurry_corProposalPDF s).ennreal_ofReal
    (fun c c' ↦ congrArg ENNReal.ofReal (corProposalPDF_symm s c c'))
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Pushforward equivalence between one iteration of the two-draw Gaussian proposal + uniform
accept–reject rule and `corMHKernel` at state $c$ when $A$ is measurable, $\sigma_c > 0$,
$\lambda \ge 0$, and $s > 0$. -/
theorem map_acceptRejectStep_corProposal_eq_corMHKernel {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m))
    (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c) (x : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Measure.map
      (acceptRejectStep (fun c₁ c₂ ↦ ENNReal.ofReal (corAcceptProb A b μ_c σ_c x lam c₁ c₂)) c)
      ((gaussianReal c ⟨s ^ 2, sq_nonneg s⟩).prod (TauCeti.Probability.uniformMeasure 0 1)) =
      corMHKernel A b μ_c σ_c x lam s c := by
  let P := proposalDensityKernel volume (fun c₁ c₂ ↦ ENNReal.ofReal (corProposalPDF s c₁ c₂))
  have : IsMarkovKernel P := isMarkovKernel_proposalDensityKernel volume
    (measurable_uncurry_corProposalPDF s).ennreal_ofReal (lintegral_corProposalPDF_eq_one hs)
  have hα_eq : (fun c₁ c₂ ↦ ENNReal.ofReal (corAcceptProb A b μ_c σ_c x lam c₁ c₂)) =
      mhAcceptProb (fun c' ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c'))
        (fun c₁ c₂ ↦ ENNReal.ofReal (corProposalPDF s c₁ c₂)) :=
    funext₂ (ofReal_corAcceptProb_eq_mhAcceptProb hA b μ_c hσ x hlam hs)
  have hα_meas : Measurable (Function.uncurry
      fun c₁ c₂ ↦ ENNReal.ofReal (corAcceptProb A b μ_c σ_c x lam c₁ c₂)) :=
    (measurable_uncurry_corAcceptProb hA b μ_c σ_c x lam).ennreal_ofReal
  have hle : ∀ c₁ c₂, ENNReal.ofReal (corAcceptProb A b μ_c σ_c x lam c₁ c₂) ≤ 1 := fun c₁ c₂ ↦ by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (corAcceptProb_le_one A b μ_c σ_c x lam c₁ c₂)
  rw [← proposalDensityKernel_corProposalPDF_eq_gaussianReal hs c,
    map_acceptRejectStep_prod_eq_acceptRejectKernel P hα_meas hle c,
    congr_fun (congr_arg (fun α ↦ ⇑(acceptRejectKernel P α)) hα_eq) c, ← mhKernel_def,
    ← corMHKernel_def]

/-- `corMHKernel` is a Markov kernel for any measurable forward operator family $A$ and $s > 0$. -/
theorem isMarkovKernel_corMHKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    IsMarkovKernel (corMHKernel A b μ_c σ_c x lam s) := by
  rw [corMHKernel_def]
  exact isMarkovKernel_mhKernel volume
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam).ennreal_ofReal
    (measurable_uncurry_corProposalPDF s).ennreal_ofReal (lintegral_corProposalPDF_eq_one hs)

/-- Detailed balance (`ProbabilityTheory.Kernel.IsReversible`) of `corMHKernel` with respect to
`corCondMeasure` for any measurable forward operator family $A$. -/
theorem isReversible_corMHKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam s : ℝ) :
    (corMHKernel A b μ_c σ_c x lam s).IsReversible (corCondMeasure A b μ_c σ_c x lam) := by
  rw [corMHKernel_def, corCondMeasure_def]
  exact isReversible_mhKernel_normalizedDensityMeasure volume
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam).ennreal_ofReal
    (measurable_uncurry_corProposalPDF s).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of `corCondMeasure` under `corMHKernel` for
measurable $A$ and $s > 0$. -/
theorem invariant_corMHKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    ProbabilityTheory.Kernel.Invariant
      (corMHKernel A b μ_c σ_c x lam s) (corCondMeasure A b μ_c σ_c x lam) := by
  rw [corMHKernel_def, corCondMeasure_def]
  exact invariant_mhKernel_normalizedDensityMeasure volume
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam).ennreal_ofReal
    (measurable_uncurry_corProposalPDF s).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_corProposalPDF_eq_one hs)

/-- At every offset $c \in \mathbb{R}$, the single-step rejection probability of `corMHKernel` is
strictly less than $1$ whenever $A$ is measurable and $s > 0$. -/
theorem acceptRejectRejectionProb_corMHKernel_lt_one {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    acceptRejectRejectionProb
      (proposalDensityKernel volume (fun c₁ c₂ ↦ ENNReal.ofReal (corProposalPDF s c₁ c₂)))
      (mhAcceptProb (fun c' ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c'))
        (fun c₁ c₂ ↦ ENNReal.ofReal (corProposalPDF s c₁ c₂))) c < 1 :=
  acceptRejectRejectionProb_mhKernel_lt_one (NeZero.ne volume)
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam)
    (corCondUnnormDensity_pos A b μ_c σ_c x lam)
    (measurable_uncurry_corProposalPDF s) (corProposalPDF_pos hs)
    (lintegral_corProposalPDF_eq_one hs) c

/-- Iterated $k_{\mathrm{metro}}$-step random-walk Metropolis–Hastings Markov kernel
`(corMHKernel A b μ_c σ_c x lam s) ^ k_metro` on $\mathbb{R}$ for the center-of-rotation offset. -/
def corMHIterKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam s : ℝ) (k_metro : ℕ) :
    ProbabilityTheory.Kernel ℝ ℝ :=
  (corMHKernel A b μ_c σ_c x lam s) ^ k_metro

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corMHIterKernel`. -/
theorem corMHIterKernel_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam s : ℝ) (k_metro : ℕ) :
    corMHIterKernel A b μ_c σ_c x lam s k_metro = (corMHKernel A b μ_c σ_c x lam s) ^ k_metro := by
  rfl

/-- Zero iterations of `corMHIterKernel` yield `Kernel.id`. -/
@[simp, grind =]
theorem corMHIterKernel_zero {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam s : ℝ) :
    corMHIterKernel A b μ_c σ_c x lam s 0 = Kernel.id := by
  rw [corMHIterKernel_def, pow_zero, Kernel.one_def]

/-- One iteration of `corMHIterKernel` recovers `corMHKernel`. -/
@[simp, grind =]
theorem corMHIterKernel_one {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam s : ℝ) :
    corMHIterKernel A b μ_c σ_c x lam s 1 = corMHKernel A b μ_c σ_c x lam s := by
  rw [corMHIterKernel_def, pow_one]

/-- Semigroup law for `corMHIterKernel` under iteration counts $k_1 + k_2$. -/
theorem corMHIterKernel_add {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam s : ℝ)
    (k₁ k₂ : ℕ) : corMHIterKernel A b μ_c σ_c x lam s (k₁ + k₂) =
      corMHIterKernel A b μ_c σ_c x lam s k₁ ∘ₖ corMHIterKernel A b μ_c σ_c x lam s k₂ := by
  rw [corMHIterKernel_def, corMHIterKernel_def, corMHIterKernel_def, Kernel.pow_add]

/-- `corMHIterKernel` is a Markov kernel for any measurable $A$, $s > 0$, and $k_{\mathrm{metro}}
\in \mathbb{N}$. -/
theorem isMarkovKernel_corMHIterKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {s : ℝ} (hs : 0 < s) (k_metro : ℕ) :
    IsMarkovKernel (corMHIterKernel A b μ_c σ_c x lam s k_metro) := by
  have := isMarkovKernel_corMHKernel hA b μ_c σ_c x lam hs
  rw [corMHIterKernel_def]; infer_instance

/-- Exact conditional posterior stationarity: for every $k_{\mathrm{metro}} \in \mathbb{N}$
(including both $k_{\mathrm{metro}} = 1$ and $k_{\mathrm{metro}} = 10$), `corMHIterKernel` leaves
`corCondMeasure` invariant whenever $A$ is measurable and $s > 0$. -/
theorem invariant_corMHIterKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {s : ℝ} (hs : 0 < s) (k_metro : ℕ) :
    ProbabilityTheory.Kernel.Invariant
      (corMHIterKernel A b μ_c σ_c x lam s k_metro) (corCondMeasure A b μ_c σ_c x lam) := by
  rw [corMHIterKernel_def]; exact (invariant_corMHKernel hA b μ_c σ_c x lam hs).pow k_metro

/-- Total-variation ergodicity of `corMHIterKernel` from any initial probability measure $\mu_0$ on
$\mathbb{R}$ when $A$ is measurable, $\sigma_c > 0$, $\lambda \ge 0$, and $s > 0$. -/
theorem tendsto_tvDist_corMHIterKernel_comp_zero {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m))
    (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c) (x : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hs : 0 < s) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    Filter.Tendsto (fun k_metro : ℕ ↦ MeasureTheory.tvDist
      ((corMHIterKernel A b μ_c σ_c x lam s k_metro) ∘ₘ μ₀) (corCondMeasure A b μ_c σ_c x lam))
      Filter.atTop (nhds 0) := by
  simp only [corMHIterKernel_def, corMHKernel_def, corCondMeasure_def]
  exact ProbabilityTheory.tendsto_tvDist_pow_mhKernel_comp_zero (NeZero.ne volume)
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam)
    (corCondUnnormDensity_pos A b μ_c σ_c x lam)
    (integrable_corCondUnnormDensity hA b μ_c hσ x hlam)
    (measurable_uncurry_corProposalPDF s) (corProposalPDF_pos hs)
    (lintegral_corProposalPDF_eq_one hs) μ₀

/-- Total-variation ergodicity of `corMHIterKernel` from any deterministic initial offset
$c_0 \in \mathbb{R}$ to `corCondMeasure` when $A$ is measurable, $\sigma_c > 0$, $\lambda \ge 0$,
and $s > 0$. -/
theorem tendsto_tvDist_corMHIterKernel_apply_zero {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m))
    (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c) (x : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hs : 0 < s) (c₀ : ℝ) :
    Filter.Tendsto (fun k_metro : ℕ ↦ MeasureTheory.tvDist
      ((corMHIterKernel A b μ_c σ_c x lam s k_metro) c₀) (corCondMeasure A b μ_c σ_c x lam))
      Filter.atTop (nhds 0) := by
  simp only [corMHIterKernel_def, corMHKernel_def, corCondMeasure_def]
  exact ProbabilityTheory.tendsto_tvDist_pow_mhKernel_apply_zero (NeZero.ne volume)
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam)
    (corCondUnnormDensity_pos A b μ_c σ_c x lam)
    (integrable_corCondUnnormDensity hA b μ_c hσ x hlam)
    (measurable_uncurry_corProposalPDF s) (corProposalPDF_pos hs)
    (lintegral_corProposalPDF_eq_one hs) c₀

end CorMHKernels

/-! ### 3. Exact 4-Block Hierarchical Metropolis-within-Gibbs Markov Kernel -/

/-- Exact randomize-then-optimize characterization of `xCondMeasure`: for positive-definite $S_x$
and $\lambda, \delta > 0$, `xCondMeasure A S_x b c lam δ` coincides with the pushforward of
`(stdGaussian _).prod (stdGaussian _)` under `rtoSol (A c) S_x b lam δ`. -/
theorem xCondMeasure_eq_map_rtoSol {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    xCondMeasure A S_x b c lam δ =
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
        (fun ξ ↦ rtoSol (A c) S_x b lam δ ξ.1 ξ.2) := by
  have hprec : rtoPrecision (A c) S_x lam δ = xCondPrecision A S_x c lam δ := by
    rw [rtoPrecision_def, xCondPrecision_apply]
  rw [map_rtoSol_prod_stdGaussian (A c) hS b hlam hδ, hprec, ← xCondCov_def, ← xCondMean_apply,
    ← xCondMeasure_def]

section BlockGibbsHelpers

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma map_id_prod_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsSFiniteKernel κ] {u : α × β → γ}
    (hu : Measurable u) (a : α) :
    Kernel.map (Kernel.id ×ₖ κ) u a = (κ a).map (fun b ↦ u (a, b)) := by
  rw [Kernel.map_apply _ hu a, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hu measurable_prodMk_left]; rfl

private lemma measurable_gammaPDF_rate {Ω : Type*} [MeasurableSpace Ω] (a : ℝ) {r : Ω → ℝ}
    (hr : Measurable r) :
    Measurable (Function.uncurry fun ω (t : ℝ) ↦ ProbabilityTheory.gammaPDF a (r ω) t) := by
  have heq : (Function.uncurry fun ω (t : ℝ) ↦ ProbabilityTheory.gammaPDF a (r ω) t) =
      fun p : Ω × ℝ ↦ ENNReal.ofReal
        (if 0 ≤ p.2 then (r p.1) ^ a / Real.Gamma a * p.2 ^ (a - 1) * Real.exp (-(r p.1 * p.2))
         else 0) := by ext ⟨ω, t⟩; exact gammaPDF_eq a (r ω) t
  rw [heq]
  refine ENNReal.measurable_ofReal.comp (Measurable.ite
    (measurableSet_le measurable_const measurable_snd) ?_ measurable_const)
  exact ((((hr.comp measurable_fst).pow_const a).div_const (Real.Gamma a)).mul
    (measurable_snd.pow_const (a - 1))).mul
    (Real.measurable_exp.comp (((hr.comp measurable_fst).mul measurable_snd).neg))

private lemma measurable_matrix_det {n : ℕ} :
    Measurable (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have heq : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) = fun M ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i := by
    ext M; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum _ fun _ _ ↦
    (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply).const_mul _

private lemma measurable_matrix_inv {n : ℕ} :
    Measurable (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hadj : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate i j) := by
    have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate i j) =
        fun M ↦ (M.updateRow j (Pi.single i 1)).det := by ext M; exact Matrix.adjugate_apply M i j
    rw [heq]
    refine measurable_matrix_det.comp (Measurable.of_eval_matrix _ fun r _ ↦ ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne hr]; exact Matrix.measurable_apply
  have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹ i j) =
      fun M ↦ (M.det)⁻¹ * M.adjugate i j := by
    ext M; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]; exact measurable_matrix_det.inv.mul hadj

/-- Measurability of `z ↦ xCondMeasure A S_x b z.2.1 z.2.2.1 z.2.2.2` when $A$ is measurable. -/
theorem measurable_xCondMeasure_state {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦
      xCondMeasure A S_x b z.2.1 z.2.2.1 z.2.2.2) := by
  have hc : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦ z.2.1) :=
    measurable_fst.comp measurable_snd
  have hlam : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦ z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hδ : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦ z.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hAt : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦ (A z.2.1)ᵀ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ (hA.comp hc).eval_matrix
  have hprec : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦
      xCondPrecision A S_x z.2.1 z.2.2.1 z.2.2.2) := by
    refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_
    simp_rw [xCondPrecision_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul]
    exact (hlam.mul (Finset.measurable_sum _ fun _ _ ↦
      hAt.eval_matrix.mul (hA.comp hc).eval_matrix)).add (hδ.mul measurable_const)
  have hcov : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦
      xCondCov A S_x z.2.1 z.2.2.1 z.2.2.2) := by
    simp_rw [xCondCov_def]; exact measurable_matrix_inv.comp hprec
  have hmean : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦
      xCondMean A S_x b z.2.1 z.2.2.1 z.2.2.2) := by
    simp_rw [xCondMean_apply]
    exact measurable_toEuclideanLin_apply hcov
      (hlam.smul (measurable_toEuclideanLin_apply hAt measurable_const))
  simp_rw [xCondMeasure_def]; exact measurable_multivariateGaussian.comp (hmean.prodMk hcov)

private lemma measurable_mhRatio_ennreal :
    Measurable (fun ab : ℝ≥0∞ × ℝ≥0∞ ↦ if ab.1 = 0 then (1 : ℝ≥0∞) else min 1 (ab.2 / ab.1)) := by
  refine Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const ?_
  exact measurable_const.min (measurable_snd.div measurable_fst)

private lemma measurable_add_mul_ennreal :
    Measurable (fun x : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ ↦ x.1 + x.2.1 * x.2.2) :=
  measurable_fst.add ((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd))

/-- Measurability of `z ↦ corMHKernel A b μ_c σ_c z.1 z.2.2.1 s z.2.1` when $A$ is measurable. -/
theorem measurable_corMHKernel_state {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c s : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦
      corMHKernel A b μ_c σ_c z.1 z.2.2.1 s z.2.1) := by
  let Z := EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ
  have hx : Measurable (fun z : Z ↦ z.1) := measurable_fst
  have hc : Measurable (fun z : Z ↦ z.2.1) := measurable_fst.comp measurable_snd
  have hlam : Measurable (fun z : Z ↦ z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  let q : ℝ → ℝ → ℝ≥0∞ := fun c₁ c₂ ↦ ENNReal.ofReal (corProposalPDF s c₁ c₂)
  have hq : Measurable (Function.uncurry q) := (measurable_uncurry_corProposalPDF s).ennreal_ofReal
  have : IsSFiniteKernel (proposalDensityKernel volume q) :=
    isSFiniteKernel_proposalDensityKernel volume (fun _ _ ↦ ENNReal.ofReal_ne_top)
  have hAx := measurable_toEuclideanLin_apply
    (hA.comp (measurable_snd : Measurable (@Prod.snd Z ℝ))) (hx.comp measurable_fst)
  have hexp := ((((hlam.comp measurable_fst).div_const 2).neg).mul
    (((hAx.sub (measurable_const (a := b))).norm).pow_const 2)).sub
    (((measurable_snd.sub (measurable_const (a := μ_c))).pow_const 2).div_const (2 * σ_c ^ 2))
  have hπ_pair := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hexp)
  have hq_fwd := hq.comp ((hc.comp (measurable_fst : Measurable (@Prod.fst Z ℝ))).prodMk
    measurable_snd)
  have hfwd := (hπ_pair.comp (measurable_fst.prodMk (hc.comp measurable_fst))).mul hq_fwd
  have hrev := hπ_pair.mul (hq.comp (measurable_snd.prodMk (hc.comp measurable_fst)))
  have hα_comb := measurable_mhRatio_ennreal.comp (hfwd.prodMk hrev)
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  have hI₁ := (hq_fwd.mul hα_comb).lintegral_prod_right' (ν := volume.restrict t)
  have hI₂ := (hq_fwd.mul ((measurable_const (a := (1 : ℝ≥0∞))).sub hα_comb)).lintegral_prod_right'
    (ν := volume)
  have hInd := ((measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ≥0∞)).indicator ht).comp hc
  have htot := measurable_add_mul_ennreal.comp (hI₁.prodMk (hInd.prodMk hI₂))
  refine (?_ : _ = fun z : Z ↦ corMHKernel A b μ_c σ_c z.1 z.2.2.1 s z.2.1 t) ▸ htot
  funext z
  have hπ_z := (measurable_corCondUnnormDensity hA b μ_c σ_c z.1 z.2.2.1).ennreal_ofReal
  have hα_z := measurable_uncurry_mhAcceptProb hπ_z hq
  have hqz : Measurable (q z.2.1) := hq.of_uncurry_left
  have hαz : Measurable (mhAcceptProb
      (fun c'' ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c z.1 z.2.2.1 c'')) q z.2.1) :=
    hα_z.of_uncurry_left
  symm
  rw [corMHKernel_def, mhKernel_def, acceptRejectKernel_apply' _ hα_z z.2.1 ht,
    proposalDensityKernel_apply volume hq z.2.1,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hqz hαz ht,
    lintegral_withDensity_eq_lintegral_mul volume
      (g := fun θ' ↦ 1 - mhAcceptProb
        (fun x ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c z.1 z.2.2.1 x)) q z.2.1 θ')
      hqz ((measurable_const (a := (1 : ℝ≥0∞))).sub hαz)]
  dsimp only [Function.comp_apply, Function.uncurry, Pi.mul_apply, Pi.sub_apply]
  congr 1

/-- Measurability of the positive-$\lambda$ region `{z | 0 < z.2.2.1}`. -/
theorem measurableSet_corPosRegion {n : ℕ} :
    MeasurableSet {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | 0 < z.2.2.1} :=
  measurableSet_lt measurable_const (measurable_fst.comp (measurable_snd.comp measurable_snd))

/-- Measurability of the positive-precision quadrant `{z | 0 < z.2.2.1 ∧ 0 < z.2.2.2}`. -/
theorem measurableSet_xPosRegion {n : ℕ} :
    MeasurableSet {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | 0 < z.2.2.1 ∧ 0 < z.2.2.2} :=
  (measurableSet_lt measurable_const
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
    (measurableSet_lt measurable_const
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))

private lemma lintegral_state_eq_iterated {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂volume =
      ∫⁻ x, ∫⁻ c, ∫⁻ lam, ∫⁻ δ, F (x, c, lam, δ) ∂volume ∂volume ∂volume ∂volume := by
  rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin n)) (ℝ × ℝ × ℝ),
    lintegral_prod F hF.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hFx : Measurable (fun p : ℝ × ℝ × ℝ ↦ F (x, p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), lintegral_prod (fun p ↦ F (x, p)) hFx.aemeasurable]
  refine lintegral_congr fun c ↦ ?_
  have hFxc : Measurable (fun q : ℝ × ℝ ↦ F (x, c, q)) :=
    hFx.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod (fun q ↦ F (x, c, q)) hFxc.aemeasurable]

private lemma lintegral_triple_eq_iterated {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, G ω ∂volume = ∫⁻ x, ∫⁻ a, ∫⁻ b, G (x, a, b) ∂volume ∂volume ∂volume := by
  rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin n)) (ℝ × ℝ), lintegral_prod G hG.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hGx : Measurable (fun q : ℝ × ℝ ↦ G (x, q)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod (fun q ↦ G (x, q)) hGx.aemeasurable]

private lemma invariant_withDensity_of_fubini
    {Z Y Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ω]
    (μZ : Measure Z) (μY : Measure Y) (μΩ : Measure Ω) [SigmaFinite μY]
    (mkZ : Y → Ω → Z) (hmkZ : Measurable (Function.uncurry mkZ))
    (hfubini : ∀ {F : Z → ℝ≥0∞}, Measurable F →
      ∫⁻ z, F z ∂μZ = ∫⁻ ω, ∫⁻ y, F (mkZ y ω) ∂μY ∂μΩ)
    {K : Z → ℝ≥0∞} (hK : Measurable K) (hK_top : ∫⁻ z, K z ∂μZ ≠ ⊤)
    (κ : Kernel Z Z) (τ : Ω → Y → Measure Y)
    (hκ : ∀ y ω, ∫⁻ y', K (mkZ y' ω) ∂μY ≠ 0 →
      κ (mkZ y ω) = (τ ω y).map (fun y' ↦ mkZ y' ω))
    (hslice : ∀ (ω : Ω) (s : Set Y), MeasurableSet s →
      ∫⁻ y, K (mkZ y ω) ∂μY ≠ 0 → ∫⁻ y, K (mkZ y ω) ∂μY ≠ ⊤ →
      ∫⁻ y, K (mkZ y ω) * τ ω y s ∂μY = ∫⁻ y in s, K (mkZ y ω) ∂μY) :
    κ.Invariant (μZ.withDensity K) := by
  ext S hS
  have hκS : Measurable (fun z ↦ κ z S) := κ.measurable_coe hS
  rw [Measure.bind_apply hS κ.aemeasurable, lintegral_withDensity_eq_lintegral_mul μZ hK hκS,
    withDensity_apply _ hS, ← lintegral_indicator hS,
    hfubini (hK.mul hκS), hfubini (hK.indicator hS)]
  have hfin_total : ∫⁻ ω, ∫⁻ y, K (mkZ y ω) ∂μY ∂μΩ ≠ ⊤ := by rwa [← hfubini hK]
  have hmeas_inner : Measurable (fun ω ↦ ∫⁻ y, K (mkZ y ω) ∂μY) :=
    (hK.comp hmkZ).lintegral_prod_left'
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hmeas_inner hfin_total] with ω hω_lt
  have hm_emb : Measurable (fun y' : Y ↦ mkZ y' ω) := hmkZ.comp measurable_prodMk_right
  by_cases hω0 : ∫⁻ y, K (mkZ y ω) ∂μY = 0
  · have hae0 : (fun y ↦ K (mkZ y ω)) =ᵐ[μY] 0 :=
      (lintegral_eq_zero_iff (hK.comp hm_emb)).mp hω0
    have h1 : ∫⁻ y, (K * fun z ↦ κ z S) (mkZ y ω) ∂μY = 0 :=
      (lintegral_eq_zero_iff ((hK.mul hκS).comp hm_emb)).mpr
        (hae0.mono fun y hy ↦ by
          dsimp only [Pi.zero_apply] at hy
          change K (mkZ y ω) * κ (mkZ y ω) S = 0; rw [hy, zero_mul])
    have h2 : ∫⁻ y, S.indicator K (mkZ y ω) ∂μY = 0 :=
      (lintegral_eq_zero_iff ((hK.indicator hS).comp hm_emb)).mpr
        (hae0.mono fun y hy ↦ by
          dsimp only [Pi.zero_apply] at hy; change S.indicator K (mkZ y ω) = 0
          by_cases hmem : mkZ y ω ∈ S <;> simp [hmem, hy])
    rw [h1, h2]
  · let s_ω : Set Y := (fun y' ↦ mkZ y' ω) ⁻¹' S
    have hs_ω : MeasurableSet s_ω := hS.preimage hm_emb
    have hind_eq : (fun y ↦ S.indicator K (mkZ y ω)) = s_ω.indicator (fun y ↦ K (mkZ y ω)) := by
      ext y; by_cases hy : mkZ y ω ∈ S <;> simp [s_ω, hy]
    have hκ_eval : ∀ y, (K * fun z ↦ κ z S) (mkZ y ω) = K (mkZ y ω) * τ ω y s_ω := fun y ↦ by
      change K (mkZ y ω) * κ (mkZ y ω) S = K (mkZ y ω) * τ ω y s_ω
      rw [hκ y ω hω0, Measure.map_apply hm_emb hS]
    simp_rw [hκ_eval, hind_eq, lintegral_indicator hs_ω]
    exact hslice ω s_ω hs_ω hω0 hω_lt.ne

private lemma gibbs_slice_balance {Y : Type*} [MeasurableSpace Y] {μY : Measure Y}
    {k : Y → ℝ≥0∞} (hk : Measurable k) {ν : Measure Y}
    (hnorm : normalizedDensityMeasure μY k = ν) {s : Set Y} (hs : MeasurableSet s)
    (h0 : ∫⁻ y, k y ∂μY ≠ 0) (htop : ∫⁻ y, k y ∂μY ≠ ⊤) :
    ∫⁻ y, k y * ν s ∂μY = ∫⁻ y in s, k y ∂μY := by
  rw [lintegral_mul_const (ν s) hk, ← hnorm, normalizedDensityMeasure_apply μY k hs, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop, one_mul]

private lemma mh_slice_balance {Y : Type*} [MeasurableSpace Y] {μY : Measure Y}
    {k : Y → ℝ≥0∞} (hk : Measurable k) {ν : Measure Y} (M : Kernel Y Y)
    (hinv : M.Invariant ν) (hnorm : normalizedDensityMeasure μY k = ν)
    {s : Set Y} (hs : MeasurableSet s)
    (h0 : ∫⁻ y, k y ∂μY ≠ 0) (htop : ∫⁻ y, k y ∂μY ≠ ⊤) :
    ∫⁻ y, k y * M y s ∂μY = ∫⁻ y in s, k y ∂μY := by
  have hsmul : M.Invariant ((∫⁻ y, k y ∂μY) • ν) := invariant_smul_measure hinv _
  have hwd : (∫⁻ y, k y ∂μY) • ν = μY.withDensity k := by
    rw [← hnorm, normalizedDensityMeasure_def, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
  rw [hwd] at hsmul
  calc ∫⁻ y, k y * M y s ∂μY
      = ∫⁻ y, (k * fun y' ↦ M y' s) y ∂μY := rfl
    _ = ∫⁻ y, M y s ∂(μY.withDensity k) :=
        (lintegral_withDensity_eq_lintegral_mul μY hk (M.measurable_coe hs)).symm
    _ = (M ∘ₘ (μY.withDensity k)) s := (Measure.bind_apply hs M.aemeasurable).symm
    _ = (μY.withDensity k) s := by rw [hsmul.def]
    _ = ∫⁻ y in s, k y ∂μY := withDensity_apply _ hs

private lemma pos_of_posteriorKernel_lintegral_ne_zero {Y : Type*} [MeasurableSpace Y]
    {μY : Measure Y} {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {S_x : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {μ_c σ_c α_lam β_lam α_δ β_δ : ℝ} {mkZ : Y → EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ}
    {P : Prop} (hP : ¬ P → ∀ y, ¬ (0 < (mkZ y).2.2.1 ∧ 0 < (mkZ y).2.2.2))
    (h0 : ∫⁻ y, ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (mkZ y)) ∂μY ≠ 0) : P := by
  by_contra hnot; refine h0 ?_
  have hzero : (fun y : Y ↦ ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (mkZ y))) = fun _ ↦ 0 := by
    ext y
    rw [posteriorKernel_of_not_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (hP hnot y),
      ENNReal.ofReal_zero]
  simp [hzero]

private lemma invariant_posteriorMeasure_of_coord_fubini
    {Y Ω : Type*} [MeasureSpace Y] [MeasureSpace Ω]
    [SigmaFinite (volume : Measure Y)]
    {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ)
    (mkZ : Y → Ω → EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (hmkZ : Measurable (Function.uncurry mkZ))
    (hfubini : ∀ {F : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ → ℝ≥0∞}, Measurable F →
      ∫⁻ z, F z ∂volume = ∫⁻ ω, ∫⁻ y, F (mkZ y ω) ∂(volume : Measure Y) ∂(volume : Measure Ω))
    (κ : Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ))
    (τ : Ω → Y → Measure Y)
    (hκ : ∀ y ω, ∫⁻ y', ENNReal.ofReal
        (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (mkZ y' ω)) ∂(volume : Measure Y) ≠ 0 →
      κ (mkZ y ω) = (τ ω y).map (fun y' ↦ mkZ y' ω))
    (hslice : ∀ (ω : Ω) (s : Set Y), MeasurableSet s →
      Measurable (fun y ↦ ENNReal.ofReal
        (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (mkZ y ω))) →
      ∫⁻ y, ENNReal.ofReal
        (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (mkZ y ω)) ∂(volume : Measure Y) ≠ 0 →
      ∫⁻ y, ENNReal.ofReal
        (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (mkZ y ω)) ∂(volume : Measure Y) ≠ ⊤ →
      ∫⁻ y, ENNReal.ofReal
          (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (mkZ y ω)) * τ ω y s
          ∂(volume : Measure Y) =
        ∫⁻ y in s, ENNReal.ofReal
          (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (mkZ y ω)) ∂(volume : Measure Y)) :
    κ.Invariant (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) := by
  have hK : Measurable (fun z ↦
      ENNReal.ofReal (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z)) :=
    (measurable_posteriorKernel hA S_x b μ_c σ_c α_lam β_lam α_δ β_δ).ennreal_ofReal
  rw [posteriorMeasure_def, normalizedDensityMeasure_def]
  exact invariant_smul_measure (invariant_withDensity_of_fubini volume volume volume mkZ hmkZ
    hfubini hK (lintegral_posteriorKernel_ne_top A hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ)
    κ τ hκ fun ω s hs h0 htop ↦
      hslice ω s hs (hK.comp (hmkZ.comp measurable_prodMk_right)) h0 htop) _

end BlockGibbsHelpers

section BlockGibbsKernels

/-- First Gibbs block Markov kernel on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`: updates the noise
precision $\lambda$ from `lambdaCondMeasure A b z.1 z.2.1 α_lam β_lam` while holding
$(x, c, \delta)$ fixed. -/
def lambdaGibbsKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α_lam β_lam : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  Kernel.map (Kernel.id ×ₖ Kernel.withDensity (Kernel.const _ volume)
    (fun z lam' ↦ ProbabilityTheory.gammaPDF (lambdaCondShape m α_lam)
      (lambdaCondRate A b z.1 z.2.1 β_lam) lam'))
    (fun p ↦ (p.1.1, p.1.2.1, p.2, p.1.2.2.2))

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.lambdaGibbsKernel`. -/
theorem lambdaGibbsKernel_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α_lam β_lam : ℝ) :
    lambdaGibbsKernel A b α_lam β_lam =
      Kernel.map (Kernel.id ×ₖ Kernel.withDensity (Kernel.const _ volume)
        (fun z lam' ↦ ProbabilityTheory.gammaPDF (lambdaCondShape m α_lam)
          (lambdaCondRate A b z.1 z.2.1 β_lam) lam'))
        (fun p ↦ (p.1.1, p.1.2.1, p.2, p.1.2.2.2)) := by rfl

/-- Pointwise evaluation of `lambdaGibbsKernel` at state $z = (x, c, \lambda, \delta)$ for
measurable $A$. -/
@[simp, grind =]
theorem lambdaGibbsKernel_apply {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (b : EuclideanSpace ℝ (Fin m)) (α_lam β_lam : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    lambdaGibbsKernel A b α_lam β_lam z =
      (lambdaCondMeasure A b z.1 z.2.1 α_lam β_lam).map
        (fun lam' ↦ (z.1, z.2.1, lam', z.2.2.2)) := by
  let Z := EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ
  have hrate : Measurable (fun w : Z ↦ lambdaCondRate A b w.1 w.2.1 β_lam) := by
    simp_rw [lambdaCondRate_apply]
    exact (((measurable_toEuclideanLin_apply (hA.comp (measurable_fst.comp measurable_snd))
      measurable_fst).sub measurable_const).norm.pow_const 2).const_mul (1 / 2)
      |>.add measurable_const
  have hg := measurable_gammaPDF_rate (lambdaCondShape m α_lam) hrate
  have : IsSFiniteKernel (Kernel.withDensity (Kernel.const Z volume)
      (fun w lam' ↦ ProbabilityTheory.gammaPDF (lambdaCondShape m α_lam)
        (lambdaCondRate A b w.1 w.2.1 β_lam) lam')) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [lambdaGibbsKernel_def, map_id_prod_apply _ (by fun_prop) z,
    Kernel.withDensity_apply _ hg z, Kernel.const_apply, lambdaCondMeasure_def]; rfl

/-- `lambdaGibbsKernel` is a Markov kernel whenever $A$ is measurable and $\alpha_\lambda,
\beta_\lambda > 0$. -/
theorem isMarkovKernel_lambdaGibbsKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) {α_lam β_lam : ℝ}
    (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam) :
    IsMarkovKernel (lambdaGibbsKernel A b α_lam β_lam) := by
  refine ⟨fun z ↦ ?_⟩; rw [lambdaGibbsKernel_apply hA b α_lam β_lam z]
  have := isProbabilityMeasure_lambdaCondMeasure A b z.1 z.2.1 hα_lam hβ_lam
  exact isProbabilityMeasure_map_of_measurable (by fun_prop)

/-- Exact invariance of `posteriorMeasure` under `lambdaGibbsKernel`. -/
theorem invariant_lambdaGibbsKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    ProbabilityTheory.Kernel.Invariant (lambdaGibbsKernel A b α_lam β_lam)
      (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) := by
  have hmkZ : Measurable (Function.uncurry
      fun (lam : ℝ) (ω : EuclideanSpace ℝ (Fin n) × ℝ × ℝ) ↦ (ω.1, ω.2.1, lam, ω.2.2)) := by
    fun_prop
  refine invariant_posteriorMeasure_of_coord_fubini hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ
    (fun (lam : ℝ) (ω : EuclideanSpace ℝ (Fin n) × ℝ × ℝ) ↦ (ω.1, ω.2.1, lam, ω.2.2)) hmkZ
    (fun {F} hF ↦ ?_) (lambdaGibbsKernel A b α_lam β_lam)
    (fun ω _ ↦ lambdaCondMeasure A b ω.1 ω.2.1 α_lam β_lam)
    (fun y ω _ ↦ lambdaGibbsKernel_apply hA b α_lam β_lam (ω.1, ω.2.1, y, ω.2.2))
    (fun ω s hs hk_slice h0 htop ↦ ?_)
  · rw [lintegral_state_eq_iterated hF, lintegral_triple_eq_iterated
      (fun ω ↦ ∫⁻ y, F (ω.1, ω.2.1, y, ω.2.2)) ((hF.comp hmkZ).lintegral_prod_left')]
    refine lintegral_congr fun x ↦ lintegral_congr fun c ↦ lintegral_lintegral_swap ?_
    exact (hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable
  · have hδ_pos : 0 < ω.2.2 :=
      pos_of_posteriorKernel_lintegral_ne_zero (fun hnot _ h ↦ hnot h.2) h0
    exact gibbs_slice_balance hk_slice
      (normalizedDensityMeasure_posteriorKernel_lambda
        A S_x b μ_c σ_c hα_lam hβ_lam α_δ β_δ ω.1 ω.2.1 hδ_pos) hs h0 htop

/-- Second Gibbs block Markov kernel on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`: updates the prior
precision $\delta$ from `deltaCondMeasure S_x z.1 α_δ β_δ` while holding $(x, c, \lambda)$ fixed. -/
def deltaGibbsKernel {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ) (α_δ β_δ : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  Kernel.map (Kernel.id ×ₖ Kernel.withDensity (Kernel.const _ volume)
    (fun z δ' ↦ ProbabilityTheory.gammaPDF (deltaCondShape n α_δ)
      (deltaCondRate S_x z.1 β_δ) δ'))
    (fun p ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.2))

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.deltaGibbsKernel`. -/
theorem deltaGibbsKernel_def {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ) (α_δ β_δ : ℝ) :
    deltaGibbsKernel S_x α_δ β_δ =
      Kernel.map (Kernel.id ×ₖ Kernel.withDensity (Kernel.const _ volume)
        (fun z δ' ↦ ProbabilityTheory.gammaPDF (deltaCondShape n α_δ)
          (deltaCondRate S_x z.1 β_δ) δ'))
        (fun p ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.2)) := by rfl

/-- Pointwise evaluation of `deltaGibbsKernel` at state $z = (x, c, \lambda, \delta)$. -/
@[simp, grind =]
theorem deltaGibbsKernel_apply {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ) (α_δ β_δ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    deltaGibbsKernel S_x α_δ β_δ z =
      (deltaCondMeasure S_x z.1 α_δ β_δ).map (fun δ' ↦ (z.1, z.2.1, z.2.2.1, δ')) := by
  let Z := EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ
  have hrate : Measurable (fun w : Z ↦ deltaCondRate S_x w.1 β_δ) := by
    simp_rw [deltaCondRate_apply]
    exact (((measurable_weightedNormSq S_x).comp measurable_fst).const_mul (1 / 2)).add
      measurable_const
  have hg := measurable_gammaPDF_rate (deltaCondShape n α_δ) hrate
  have : IsSFiniteKernel (Kernel.withDensity (Kernel.const Z volume)
      (fun w δ' ↦ ProbabilityTheory.gammaPDF (deltaCondShape n α_δ)
        (deltaCondRate S_x w.1 β_δ) δ')) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [deltaGibbsKernel_def, map_id_prod_apply _ (by fun_prop) z,
    Kernel.withDensity_apply _ hg z, Kernel.const_apply, deltaCondMeasure_def]; rfl

/-- `deltaGibbsKernel` is a Markov kernel whenever $S_x$ is positive definite and $\alpha_\delta,
\beta_\delta > 0$. -/
theorem isMarkovKernel_deltaGibbsKernel {n : ℕ} {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_x.PosDef) {α_δ β_δ : ℝ} (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    IsMarkovKernel (deltaGibbsKernel S_x α_δ β_δ) := by
  refine ⟨fun z ↦ ?_⟩; rw [deltaGibbsKernel_apply S_x α_δ β_δ z]
  have := isProbabilityMeasure_deltaCondMeasure hS z.1 hα_δ hβ_δ
  exact isProbabilityMeasure_map_of_measurable (by fun_prop)

/-- Exact invariance of `posteriorMeasure` under `deltaGibbsKernel`. -/
theorem invariant_deltaGibbsKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    ProbabilityTheory.Kernel.Invariant (deltaGibbsKernel S_x α_δ β_δ)
      (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) := by
  have hmkZ : Measurable (Function.uncurry
      fun (δ : ℝ) (ω : EuclideanSpace ℝ (Fin n) × ℝ × ℝ) ↦ (ω.1, ω.2.1, ω.2.2, δ)) := by
    fun_prop
  refine invariant_posteriorMeasure_of_coord_fubini hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ
    (fun (δ : ℝ) (ω : EuclideanSpace ℝ (Fin n) × ℝ × ℝ) ↦ (ω.1, ω.2.1, ω.2.2, δ)) hmkZ
    (fun {F} hF ↦ by
      rw [lintegral_state_eq_iterated hF, lintegral_triple_eq_iterated
        (fun ω ↦ ∫⁻ y, F (ω.1, ω.2.1, ω.2.2, y)) ((hF.comp hmkZ).lintegral_prod_left')])
    (deltaGibbsKernel S_x α_δ β_δ) (fun ω _ ↦ deltaCondMeasure S_x ω.1 α_δ β_δ)
    (fun y ω _ ↦ deltaGibbsKernel_apply S_x α_δ β_δ (ω.1, ω.2.1, ω.2.2, y))
    (fun ω s hs hk_slice h0 htop ↦ ?_)
  have hlam_pos : 0 < ω.2.2 :=
    pos_of_posteriorKernel_lintegral_ne_zero (fun hnot _ h ↦ hnot h.1) h0
  exact gibbs_slice_balance hk_slice
    (normalizedDensityMeasure_posteriorKernel_delta
      A hS b μ_c σ_c α_lam β_lam hα_δ hβ_δ ω.1 ω.2.1 hlam_pos) hs h0 htop

/-- Single-step third-block Metropolis-within-Gibbs Markov kernel on
`EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`: updates $c$ via `corMHKernel` when $A$ is measurable and
$0 < \lambda$, and defaults to `Kernel.id` otherwise. -/
def corBlockMHStepKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c s : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  @dite _ (Measurable A) (Classical.propDecidable _)
    (fun hA ↦ Kernel.piecewise measurableSet_corPosRegion
      (Kernel.map (Kernel.id ×ₖ
        (⟨fun z ↦ corMHKernel A b μ_c σ_c z.1 z.2.2.1 s z.2.1,
          measurable_corMHKernel_state hA b μ_c σ_c s⟩ :
          Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) ℝ))
        (fun p ↦ (p.1.1, p.2, p.1.2.2.1, p.1.2.2.2))) Kernel.id)
    (fun _ ↦ Kernel.id)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corBlockMHStepKernel`. -/
theorem corBlockMHStepKernel_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c s : ℝ) :
    corBlockMHStepKernel A b μ_c σ_c s = @dite _ (Measurable A) (Classical.propDecidable _)
      (fun hA ↦ Kernel.piecewise measurableSet_corPosRegion
        (Kernel.map (Kernel.id ×ₖ
          (⟨fun z ↦ corMHKernel A b μ_c σ_c z.1 z.2.2.1 s z.2.1,
            measurable_corMHKernel_state hA b μ_c σ_c s⟩ :
            Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) ℝ))
          (fun p ↦ (p.1.1, p.2, p.1.2.2.1, p.1.2.2.2))) Kernel.id)
      (fun _ ↦ Kernel.id) := by rfl

/-- Evaluation of `corBlockMHStepKernel` on $0 < \lambda$ for measurable $A$ and $s > 0$. -/
@[simp, grind =]
theorem corBlockMHStepKernel_of_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) {s : ℝ} (hs : 0 < s)
    {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ} (hlam : 0 < z.2.2.1) :
    corBlockMHStepKernel A b μ_c σ_c s z =
      (corMHKernel A b μ_c σ_c z.1 z.2.2.1 s z.2.1).map (fun c' ↦ (z.1, c', z.2.2.1, z.2.2.2)) := by
  let Z := EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ
  have : IsMarkovKernel (⟨fun w : Z ↦ corMHKernel A b μ_c σ_c w.1 w.2.2.1 s w.2.1,
      measurable_corMHKernel_state hA b μ_c σ_c s⟩ : Kernel Z ℝ) :=
    ⟨fun w ↦ (isMarkovKernel_corMHKernel hA b μ_c σ_c w.1 w.2.2.1 hs).isProbabilityMeasure w.2.1⟩
  have hmem : z ∈ {w : Z | 0 < w.2.2.1} := hlam
  rw [corBlockMHStepKernel_def, dite_eq_left hA, Kernel.piecewise_apply, ite_eq_left hmem,
    map_id_prod_apply _ (by fun_prop) z]; rfl

/-- Evaluation of `corBlockMHStepKernel` on $\lambda \le 0$: keeps $z$ fixed via `Measure.dirac z`.
-/
@[simp, grind =]
theorem corBlockMHStepKernel_of_nonpos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c s : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ} (hlam : z.2.2.1 ≤ 0) :
    corBlockMHStepKernel A b μ_c σ_c s z = Measure.dirac z := by
  have hnmem : z ∉ {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | 0 < w.2.2.1} := not_lt.mpr hlam
  by_cases hA : Measurable A
  · rw [corBlockMHStepKernel_def, dite_eq_left hA, Kernel.piecewise_apply, ite_eq_right hnmem,
      Kernel.id_apply]
  · rw [corBlockMHStepKernel_def, dite_eq_right hA, Kernel.id_apply]

/-- `corBlockMHStepKernel` is globally a Markov kernel on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`
whenever $s > 0$. -/
theorem isMarkovKernel_corBlockMHStepKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) {s : ℝ} (hs : 0 < s) :
    IsMarkovKernel (corBlockMHStepKernel A b μ_c σ_c s) := by
  refine ⟨fun z ↦ ?_⟩
  by_cases hA : Measurable A
  · rcases lt_or_ge 0 z.2.2.1 with hlam | hlam
    · rw [corBlockMHStepKernel_of_pos hA b μ_c σ_c hs hlam]
      have := (isMarkovKernel_corMHKernel hA b μ_c σ_c z.1 z.2.2.1 hs).isProbabilityMeasure z.2.1
      exact isProbabilityMeasure_map_of_measurable (by fun_prop)
    · rw [corBlockMHStepKernel_of_nonpos A b μ_c σ_c s hlam]; infer_instance
  · rw [corBlockMHStepKernel_def, dite_eq_right hA, Kernel.id_apply]; infer_instance

/-- Exact invariance of `posteriorMeasure` under `corBlockMHStepKernel`. -/
theorem invariant_corBlockMHStepKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ s : ℝ}
    (hσ : 0 < σ_c) (hs : 0 < s) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    ProbabilityTheory.Kernel.Invariant (corBlockMHStepKernel A b μ_c σ_c s)
      (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) := by
  have hmkZ : Measurable (Function.uncurry
      fun (c : ℝ) (ω : EuclideanSpace ℝ (Fin n) × ℝ × ℝ) ↦ (ω.1, c, ω.2.1, ω.2.2)) := by
    fun_prop
  refine invariant_posteriorMeasure_of_coord_fubini hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ
    (fun (c : ℝ) (ω : EuclideanSpace ℝ (Fin n) × ℝ × ℝ) ↦ (ω.1, c, ω.2.1, ω.2.2)) hmkZ
    (fun {F} hF ↦ ?_) (corBlockMHStepKernel A b μ_c σ_c s)
    (fun ω y ↦ corMHKernel A b μ_c σ_c ω.1 ω.2.1 s y)
    (fun y ω h0 ↦ ?_) (fun ω t ht hk_slice h0 htop ↦ ?_)
  · rw [lintegral_state_eq_iterated hF, lintegral_triple_eq_iterated
      (fun ω ↦ ∫⁻ y, F (ω.1, y, ω.2.1, ω.2.2)) ((hF.comp hmkZ).lintegral_prod_left')]
    refine lintegral_congr fun x ↦ ?_
    have hFx : Measurable (fun p : ℝ × ℝ × ℝ ↦ F (x, p)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hswap1 : ∫⁻ c, ∫⁻ lam, ∫⁻ δ, F (x, c, lam, δ) ∂volume ∂volume ∂volume =
        ∫⁻ lam, ∫⁻ c, ∫⁻ δ, F (x, c, lam, δ) ∂volume ∂volume ∂volume :=
      lintegral_lintegral_swap
        ((hFx.comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right').aemeasurable
    rw [hswap1]
    refine lintegral_congr fun lam ↦ lintegral_lintegral_swap ?_
    exact (hFx.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
  · have hpos : 0 < ω.2.1 :=
      pos_of_posteriorKernel_lintegral_ne_zero (fun hnot _ h ↦ hnot h.1) h0
    exact corBlockMHStepKernel_of_pos hA b μ_c σ_c hs (z := (ω.1, y, ω.2.1, ω.2.2)) hpos
  · have hpos : 0 < ω.2.1 ∧ 0 < ω.2.2 :=
      pos_of_posteriorKernel_lintegral_ne_zero (fun hnot _ h ↦ hnot h) h0
    exact mh_slice_balance hk_slice (corMHKernel A b μ_c σ_c ω.1 ω.2.1 s)
      (invariant_corMHKernel hA b μ_c σ_c ω.1 ω.2.1 hs)
      (normalizedDensityMeasure_posteriorKernel_cor
        A S_x b μ_c σ_c α_lam β_lam α_δ β_δ ω.1 hpos.1 hpos.2) ht h0 htop

/-- Third-block Metropolis-within-Gibbs Markov kernel on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`:
applies $k_{\mathrm{Metro}}$ iterations of `corBlockMHStepKernel`, updating $c$ via
`corMHIterKernel A b μ_c σ_c z.1 z.2.2.1 s k_Metro z.2.1` when $0 < \lambda$ (and holding $c$ at
`Measure.dirac z.2.1` when $\lambda \le 0$) while keeping $(x, \lambda, \delta)$ fixed. -/
def corBlockMHKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c s : ℝ) (k_Metro : ℕ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  (corBlockMHStepKernel A b μ_c σ_c s) ^ k_Metro

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corBlockMHKernel`. -/
theorem corBlockMHKernel_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c s : ℝ) (k_Metro : ℕ) :
    corBlockMHKernel A b μ_c σ_c s k_Metro = (corBlockMHStepKernel A b μ_c σ_c s) ^ k_Metro := by
  rfl

/-- Evaluation of `corBlockMHKernel` on $0 < \lambda$ for measurable $A$ and $s > 0$. -/
@[simp, grind =]
theorem corBlockMHKernel_of_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) {s : ℝ} (hs : 0 < s)
    (k_Metro : ℕ) {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ} (hlam : 0 < z.2.2.1) :
    corBlockMHKernel A b μ_c σ_c s k_Metro z =
      (corMHIterKernel A b μ_c σ_c z.1 z.2.2.1 s k_Metro z.2.1).map
        (fun c' ↦ (z.1, c', z.2.2.1, z.2.2.2)) := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ := fun c' ↦ (z.1, c', z.2.2.1, z.2.2.2)
  have hg : Measurable g := by fun_prop
  have := isMarkovKernel_corBlockMHStepKernel A b μ_c σ_c hs
  have := isMarkovKernel_corMHKernel hA b μ_c σ_c z.1 z.2.2.1 hs
  rw [corBlockMHKernel_def]
  induction k_Metro with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, corMHIterKernel_zero, Kernel.id_apply]
    ext E hE
    rw [Measure.map_apply hg hE, Measure.dirac_apply' _ hE,
      Measure.dirac_apply' _ (hE.preimage hg)]; rfl
  | succ k ih =>
    have hpow_blk : (corBlockMHStepKernel A b μ_c σ_c s) ^ (k + 1) =
        corBlockMHStepKernel A b μ_c σ_c s ∘ₖ ((corBlockMHStepKernel A b μ_c σ_c s) ^ k) := by
      rw [Nat.add_comm k 1, Kernel.pow_add _ 1 k, pow_one]
    have hpow_1d : corMHIterKernel A b μ_c σ_c z.1 z.2.2.1 s (k + 1) =
        corMHKernel A b μ_c σ_c z.1 z.2.2.1 s ∘ₖ corMHIterKernel A b μ_c σ_c z.1 z.2.2.1 s k := by
      rw [Nat.add_comm k 1, corMHIterKernel_add, corMHIterKernel_one]
    rw [hpow_blk, hpow_1d, Kernel.comp_apply, ih, Kernel.comp_apply]
    ext E hE
    rw [Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_map ((corBlockMHStepKernel A b μ_c σ_c s).measurable_coe hE) hg,
      Measure.map_apply hg hE, Measure.bind_apply (hE.preimage hg) (Kernel.aemeasurable _)]
    exact lintegral_congr fun c' ↦ by
      rw [corBlockMHStepKernel_of_pos hA b μ_c σ_c hs (z := g c') hlam, Measure.map_apply hg hE]

/-- Evaluation of `corBlockMHKernel` on $\lambda \le 0$: keeps $z$ fixed via `Measure.dirac z`. -/
@[simp, grind =]
theorem corBlockMHKernel_of_nonpos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c s : ℝ) (k_Metro : ℕ)
    {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ} (hlam : z.2.2.1 ≤ 0) :
    corBlockMHKernel A b μ_c σ_c s k_Metro z = Measure.dirac z := by
  rw [corBlockMHKernel_def]
  induction k_Metro with
  | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ k ih =>
    rw [show (corBlockMHStepKernel A b μ_c σ_c s) ^ (k + 1) =
        corBlockMHStepKernel A b μ_c σ_c s ∘ₖ ((corBlockMHStepKernel A b μ_c σ_c s) ^ k) by
        rw [Nat.add_comm k 1, Kernel.pow_add _ 1 k, pow_one],
      Kernel.comp_apply, ih, Measure.dirac_bind (Kernel.measurable _) z,
      corBlockMHStepKernel_of_nonpos A b μ_c σ_c s hlam]

/-- `corBlockMHKernel` is globally a Markov kernel on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ` for
any $s > 0$ and any $k_{\mathrm{Metro}} \in \mathbb{N}$. -/
theorem isMarkovKernel_corBlockMHKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) {s : ℝ} (hs : 0 < s) (k_Metro : ℕ) :
    IsMarkovKernel (corBlockMHKernel A b μ_c σ_c s k_Metro) := by
  have := isMarkovKernel_corBlockMHStepKernel A b μ_c σ_c hs
  rw [corBlockMHKernel_def]; infer_instance

/-- Exact invariance of `posteriorMeasure` under `corBlockMHKernel` for every iteration count
$k_{\mathrm{Metro}} \in \mathbb{N}$. -/
theorem invariant_corBlockMHKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ s : ℝ}
    (hσ : 0 < σ_c) (hs : 0 < s) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) (k_Metro : ℕ) :
    ProbabilityTheory.Kernel.Invariant (corBlockMHKernel A b μ_c σ_c s k_Metro)
      (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) := by
  rw [corBlockMHKernel_def]
  exact (invariant_corBlockMHStepKernel hA hS b μ_c hσ hs hα_lam hβ_lam hα_δ hβ_δ).pow k_Metro

/-- Fourth Gibbs block Markov kernel on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`: when $A$ is
measurable and $0 < \lambda \land 0 < \delta$, updates $x$ from `xCondMeasure` while holding
$(c, \lambda, \delta)$ fixed, and keeps $x$ at `Measure.dirac z.1` otherwise. -/
def xGibbsKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  @dite _ (Measurable A) (Classical.propDecidable _)
    (fun hA ↦ Kernel.piecewise measurableSet_xPosRegion
      (Kernel.map (Kernel.id ×ₖ
        (⟨fun z ↦ xCondMeasure A S_x b z.2.1 z.2.2.1 z.2.2.2,
          measurable_xCondMeasure_state hA S_x b⟩ :
          Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (EuclideanSpace ℝ (Fin n))))
        (fun p ↦ (p.2, p.1.2.1, p.1.2.2.1, p.1.2.2.2))) Kernel.id)
    (fun _ ↦ Kernel.id)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.xGibbsKernel`. -/
theorem xGibbsKernel_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    xGibbsKernel A S_x b = @dite _ (Measurable A) (Classical.propDecidable _)
      (fun hA ↦ Kernel.piecewise measurableSet_xPosRegion
        (Kernel.map (Kernel.id ×ₖ
          (⟨fun z ↦ xCondMeasure A S_x b z.2.1 z.2.2.1 z.2.2.2,
            measurable_xCondMeasure_state hA S_x b⟩ :
            Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (EuclideanSpace ℝ (Fin n))))
          (fun p ↦ (p.2, p.1.2.1, p.1.2.2.1, p.1.2.2.2))) Kernel.id)
      (fun _ ↦ Kernel.id) := by rfl

/-- Evaluation of `xGibbsKernel` on $0 < \lambda \land 0 < \delta$ for measurable $A$. -/
@[simp, grind =]
theorem xGibbsKernel_of_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ} (hlam : 0 < z.2.2.1) (hδ : 0 < z.2.2.2) :
    xGibbsKernel A S_x b z =
      (xCondMeasure A S_x b z.2.1 z.2.2.1 z.2.2.2).map
        (fun x' ↦ (x', z.2.1, z.2.2.1, z.2.2.2)) := by
  let Z := EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ
  have : IsMarkovKernel (⟨fun w : Z ↦ xCondMeasure A S_x b w.2.1 w.2.2.1 w.2.2.2,
      measurable_xCondMeasure_state hA S_x b⟩ : Kernel Z (EuclideanSpace ℝ (Fin n))) :=
    ⟨fun w ↦ isProbabilityMeasure_xCondMeasure A S_x b w.2.1 w.2.2.1 w.2.2.2⟩
  have hmem : z ∈ {w : Z | 0 < w.2.2.1 ∧ 0 < w.2.2.2} := ⟨hlam, hδ⟩
  rw [xGibbsKernel_def, dite_eq_left hA, Kernel.piecewise_apply, ite_eq_left hmem,
    map_id_prod_apply _ (by fun_prop) z]; rfl

/-- Evaluation of `xGibbsKernel` outside $0 < \lambda \land 0 < \delta$: keeps $z$ fixed via
`Measure.dirac z`. -/
@[simp, grind =]
theorem xGibbsKernel_of_not_pos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ} (h : ¬ (0 < z.2.2.1 ∧ 0 < z.2.2.2)) :
    xGibbsKernel A S_x b z = Measure.dirac z := by
  have hnmem : z ∉ {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | 0 < w.2.2.1 ∧ 0 < w.2.2.2} := h
  by_cases hA : Measurable A
  · rw [xGibbsKernel_def, dite_eq_left hA, Kernel.piecewise_apply, ite_eq_right hnmem,
      Kernel.id_apply]
  · rw [xGibbsKernel_def, dite_eq_right hA, Kernel.id_apply]

/-- Randomize-then-optimize pushforward form of `xGibbsKernel` on $0 < \lambda \land 0 < \delta$ for
measurable $A$ and positive-definite $S_x$. -/
theorem xGibbsKernel_of_pos_eq_map_rtoSol {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ}
    (hlam : 0 < z.2.2.1) (hδ : 0 < z.2.2.2) :
    xGibbsKernel A S_x b z =
      (((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
          (fun ξ ↦ rtoSol (A z.2.1) S_x b z.2.2.1 z.2.2.2 ξ.1 ξ.2)).map
        (fun x' ↦ (x', z.2.1, z.2.2.1, z.2.2.2)) := by
  rw [xGibbsKernel_of_pos hA S_x b hlam hδ, xCondMeasure_eq_map_rtoSol A hS b z.2.1 hlam hδ]

/-- `xGibbsKernel` is globally a Markov kernel on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`. -/
theorem isMarkovKernel_xGibbsKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsMarkovKernel (xGibbsKernel A S_x b) := by
  refine ⟨fun z ↦ ?_⟩
  by_cases hA : Measurable A
  · by_cases hpos : 0 < z.2.2.1 ∧ 0 < z.2.2.2
    · rw [xGibbsKernel_of_pos hA S_x b hpos.1 hpos.2]
      have := isProbabilityMeasure_xCondMeasure A S_x b z.2.1 z.2.2.1 z.2.2.2
      exact isProbabilityMeasure_map_of_measurable (by fun_prop)
    · rw [xGibbsKernel_of_not_pos A S_x b hpos]; infer_instance
  · rw [xGibbsKernel_def, dite_eq_right hA, Kernel.id_apply]; infer_instance

/-- Exact invariance of `posteriorMeasure` under `xGibbsKernel`. -/
theorem invariant_xGibbsKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    ProbabilityTheory.Kernel.Invariant (xGibbsKernel A S_x b)
      (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) := by
  refine invariant_posteriorMeasure_of_coord_fubini hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ
    (fun (x : EuclideanSpace ℝ (Fin n)) (ω : ℝ × ℝ × ℝ) ↦ (x, ω)) measurable_id
    (fun {F} hF ↦ by
      rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin n)) (ℝ × ℝ × ℝ),
        lintegral_prod_symm F hF.aemeasurable])
    (xGibbsKernel A S_x b) (fun ω _ ↦ xCondMeasure A S_x b ω.1 ω.2.1 ω.2.2)
    (fun y ω h0 ↦ ?_) (fun ω s hs hk_slice h0 htop ↦ ?_)
  · have hpos : 0 < ω.2.1 ∧ 0 < ω.2.2 :=
      pos_of_posteriorKernel_lintegral_ne_zero (fun hnot _ h ↦ hnot h) h0
    exact xGibbsKernel_of_pos hA S_x b (z := (y, ω)) hpos.1 hpos.2
  · have hpos : 0 < ω.2.1 ∧ 0 < ω.2.2 :=
      pos_of_posteriorKernel_lintegral_ne_zero (fun hnot _ h ↦ hnot h) h0
    exact gibbs_slice_balance hk_slice
      (normalizedDensityMeasure_posteriorKernel_x
        A hS b μ_c σ_c α_lam β_lam α_δ β_δ ω.1 hpos.1 hpos.2) hs h0 htop

end BlockGibbsKernels

/-! ### 4. Full Sweep Hierarchical Metropolis-within-Gibbs Kernel and SparseBeads Specialization -/

section FullSweepMwG

/-- Exact four-block hierarchical Metropolis-within-Gibbs sweep Markov kernel on
`EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`, sequentially updating $\lambda$, then $\delta$, then $c$
via $k_{\mathrm{Metro}}$ iterations of random-walk Metropolis–Hastings, and finally $x$ from its
exact Gaussian conditional posterior. -/
def exactHierarchicalMwGKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ s : ℝ) (k_Metro : ℕ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  xGibbsKernel A S_x b ∘ₖ corBlockMHKernel A b μ_c σ_c s k_Metro ∘ₖ
    deltaGibbsKernel S_x α_δ β_δ ∘ₖ lambdaGibbsKernel A b α_lam β_lam

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.exactHierarchicalMwGKernel`. -/
theorem exactHierarchicalMwGKernel_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ s : ℝ) (k_Metro : ℕ) :
    exactHierarchicalMwGKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro =
      xGibbsKernel A S_x b ∘ₖ corBlockMHKernel A b μ_c σ_c s k_Metro ∘ₖ
        deltaGibbsKernel S_x α_δ β_δ ∘ₖ lambdaGibbsKernel A b α_lam β_lam := by rfl

/-- `exactHierarchicalMwGKernel` is a Markov kernel on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ` for
any measurable $A$, positive-definite $S_x$, $s > 0$, $\alpha_\lambda, \beta_\lambda,
\alpha_\delta, \beta_\delta > 0$, and any $k_{\mathrm{Metro}} \in \mathbb{N}$. -/
theorem isMarkovKernel_exactHierarchicalMwGKernel {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) {α_lam β_lam α_δ β_δ s : ℝ}
    (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam) (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ)
    (hs : 0 < s) (k_Metro : ℕ) :
    IsMarkovKernel (exactHierarchicalMwGKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro) := by
  have := isMarkovKernel_lambdaGibbsKernel hA b hα_lam hβ_lam
  have := isMarkovKernel_deltaGibbsKernel hS hα_δ hβ_δ
  have := isMarkovKernel_corBlockMHKernel A b μ_c σ_c hs k_Metro
  have := isMarkovKernel_xGibbsKernel A S_x b
  rw [exactHierarchicalMwGKernel_def]; infer_instance

/-- Every $k_{\mathrm{Gibbs}}$-step iterate of `exactHierarchicalMwGKernel` is a Markov kernel. -/
theorem isMarkovKernel_pow_exactHierarchicalMwGKernel {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) {α_lam β_lam α_δ β_δ s : ℝ}
    (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam) (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ)
    (hs : 0 < s) (k_Metro k_Gibbs : ℕ) :
    IsMarkovKernel
      ((exactHierarchicalMwGKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro) ^ k_Gibbs) := by
  have := isMarkovKernel_exactHierarchicalMwGKernel hA hS b μ_c σ_c
    hα_lam hβ_lam hα_δ hβ_δ hs k_Metro
  infer_instance

/-- Full-sweep stationarity: `exactHierarchicalMwGKernel` leaves the joint posterior probability
measure `posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ` invariant for any measurable $A$,
positive-definite $S_x$, $\sigma_c > 0$, $s > 0$, $\alpha_\lambda, \beta_\lambda, \alpha_\delta,
\beta_\delta > 0$, and every $k_{\mathrm{Metro}} \in \mathbb{N}$. -/
theorem invariant_exactHierarchicalMwGKernel {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ s : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) (hs : 0 < s) (k_Metro : ℕ) :
    ProbabilityTheory.Kernel.Invariant
      (exactHierarchicalMwGKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro)
      (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) := by
  have h1 := invariant_lambdaGibbsKernel hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ
  have h2 := invariant_deltaGibbsKernel hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ
  have h3 := invariant_corBlockMHKernel hA hS b μ_c hσ hs hα_lam hβ_lam hα_δ hβ_δ k_Metro
  have h4 := invariant_xGibbsKernel hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ
  rw [exactHierarchicalMwGKernel_def]; exact ((h4.comp h3).comp h2).comp h1

/-- Multi-sweep stationarity: every $k_{\mathrm{Gibbs}}$-step iterate of
`exactHierarchicalMwGKernel` leaves `posteriorMeasure` invariant for every $k_{\mathrm{Metro}},
k_{\mathrm{Gibbs}} \in \mathbb{N}$. -/
theorem invariant_pow_exactHierarchicalMwGKernel {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ s : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) (hs : 0 < s) (k_Metro k_Gibbs : ℕ) :
    ProbabilityTheory.Kernel.Invariant
      ((exactHierarchicalMwGKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro) ^ k_Gibbs)
      (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) :=
  (invariant_exactHierarchicalMwGKernel hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ hs k_Metro).pow
    k_Gibbs

/-- Concrete intended-domain SparseBeads 2D fan-beam CT corollary ($R_{\mathrm{src}} = 122$,
$R_{\mathrm{det}} = 1400$, $m = n = 2$, $\forall j,\, a_j > 0$, $s = 2.5 \times 10^{-3}$,
$\mu_c = 0$, $\sigma_c = 20$, $S_x = I_2$, $\alpha_\lambda = \alpha_\delta = 1$,
$\beta_\lambda = \beta_\delta = 10^{-4}$, $k_{\mathrm{Metro}} = 10$): establishes entrywise
positivity of $A_c$, properness of `posteriorMeasure`, Markov and full-posterior invariance
properties of `exactHierarchicalMwGKernel` (and all its iterates), and total-variation ergodicity
of `corMHIterKernel` from initial offset $c_0 = 0$ to `corCondMeasure`. -/
theorem sparseBeads_mwg_stationarity_and_ergodicity {a : Fin 2 → ℝ} (ha : ∀ j : Fin 2, 0 < a j)
    (centers rays : Fin 2 → ℝ × ℝ) (b x : EuclideanSpace ℝ (Fin 2))
    {lam : ℝ} (hlam : 0 ≤ lam) (k_Gibbs : ℕ) :
    let A := fanBeamGaussianMatrix 122 1400 a centers rays
    let S_x : Matrix (Fin 2) (Fin 2) ℝ := 1
    let s : ℝ := (2.5 : ℝ) * (10 : ℝ)⁻¹ ^ 3
    let post := posteriorMeasure A S_x b 0 20 1 ((10 : ℝ)⁻¹ ^ 4) 1 ((10 : ℝ)⁻¹ ^ 4)
    let K_mwg := exactHierarchicalMwGKernel A S_x b 0 20 1 ((10 : ℝ)⁻¹ ^ 4) 1 ((10 : ℝ)⁻¹ ^ 4) s 10
    (∀ c i j, 0 < A c i j) ∧ IsProbabilityMeasure post ∧ IsMarkovKernel K_mwg ∧
      ProbabilityTheory.Kernel.Invariant K_mwg post ∧
      ProbabilityTheory.Kernel.Invariant (K_mwg ^ k_Gibbs) post ∧
      Filter.Tendsto (fun k_metro : ℕ ↦ MeasureTheory.tvDist
        ((corMHIterKernel A b 0 20 x lam s k_metro) 0) (corCondMeasure A b 0 20 x lam))
        Filter.atTop (nhds 0) := by
  intro A S_x s post K_mwg
  have hA : Measurable A := measurable_fanBeamGaussianMatrix 122 1400 a centers rays
  have hS : S_x.PosDef := Matrix.PosDef.one
  have hσ : (0 : ℝ) < 20 := by norm_num
  have hs : 0 < s := by dsimp [s]; positivity
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hβ : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 4 := by positivity
  exact ⟨fanBeamGaussianMatrix_pos 122 1400 ha centers rays,
    isProbabilityMeasure_posteriorMeasure hA hS b 0 hσ hα hβ hα hβ,
    isMarkovKernel_exactHierarchicalMwGKernel hA hS b 0 20 hα hβ hα hβ hs 10,
    invariant_exactHierarchicalMwGKernel hA hS b 0 hσ hα hβ hα hβ hs 10,
    invariant_pow_exactHierarchicalMwGKernel hA hS b 0 hσ hα hβ hα hβ hs 10 k_Gibbs,
    tendsto_tvDist_corMHIterKernel_apply_zero hA b 0 hσ x hlam hs 0⟩

end FullSweepMwG

end ProbabilityTheory.BayesianCT
