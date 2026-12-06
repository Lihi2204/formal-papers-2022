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
public import Papers.arxiv_2203_01045.ProjectionComplexity
public import Papers.arxiv_2203_01045.StochasticOptimization

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Truncated-FISTA Metropolis-within-Gibbs Sampler, Non-Stationarity, and SparseBeads Benchmark

This module formalizes the realized-sequence Algorithm 2 recursions, truncation analysis,
non-stationarity, computational complexity, post-burn-in posterior estimators, and end-to-end 2D
fan-beam CT benchmark from Sections 4.2 and 5 of Pedersen, Jørgensen, and Andersen
(`arXiv:2203.01045v1`) (with the fully coupled four-block Algorithm 2 Markov kernels proved in
`Papers.arxiv_2203_01045.Alg2Kernels` and instrumented primitives in
`Papers.arxiv_2203_01045.ProjectionComplexity`):
1. **Cross-module bridges**: identity between `rtoPrecision` and `xCondPrecision`, pushforward
   and `HasLaw` bridges between `rtoSol` and `xCondMeasure`, `ctNonnegOrthant` concentration of
   `nonnegRtoMeasure`, and uniqueness of `tikhonovReconMinimizer (A c) b (δ / lam)` as the
   nonnegative MAP maximizer of both the conditional Gaussian PDF and `posteriorKernel`.
2. **Algorithm 2 realized-sequence recursions & convergence**: warm-started truncated-FISTA
   recursions (`alg2FistaStep`, `alg2FistaChain`, `alg2NonnegFistaStep`, `alg2NonnegFistaChain`),
   nonnegativity invariance, `O(1 / (k_{\mathrm{FISTA}} + 2))` warm-start error bounds, and
   exactness as `k_{\mathrm{FISTA}} \to \infty`.
3. **Truncated-FISTA non-stationarity**: for every `0 < τ < 1 / 2` in the interior of the FISTA
   step-size interval of the 1D unit problem, one warm-started FISTA step from the stationary
   conditional `xCondMeasure` has strictly smaller second moment `(1 / 2) - 2 * τ * (1 - 2 * τ) <
   1 / 2` and hence differs strictly (`≠`) from `xCondMeasure` (with equality at `τ = 1 / 2`).
4. **Projection complexity & post-burn-in estimators**: forward/back-projection counts derived from
   instrumented executions (`alg2FistaChainInstrumented`, `alg2NonnegFistaChainInstrumented`),
   the `(5 / 2) * k_{\mathrm{Gibbs}} * k_{\mathrm{FISTA}}` scaling law when
   `2 * k_{\mathrm{Metro}} = k_{\mathrm{FISTA}}`, post-burn-in sample mean `postBurnInMean`, and
   empirical Tikhonov ratio `postBurnInAlpha`.
5. **SparseBeads fan-beam CT benchmark**: concrete `2 × 2` misaligned fan-beam Radon operator
   `sparseBeadsFanBeamMatrix` (`R_src = 122`, `R_det = 1400`) under Section 5.1 hyperpriors,
   jointly proving smoothness, strict non-affinity, midline incidence, posterior properness, RTO
   and FISTA laws, and unique nonnegative Tikhonov MAP characterization for every sinogram `b`.

## Main declarations

- `Papers.arxiv_2203_01045.rtoPrecision_eq_xCondPrecision`,
  `Papers.arxiv_2203_01045.map_rtoSol_eq_xCondMeasure`,
  `Papers.arxiv_2203_01045.hasLaw_rtoSol_xCondMeasure`,
  `Papers.arxiv_2203_01045.nonnegRtoMeasure_ctNonnegOrthant`,
  `Papers.arxiv_2203_01045.tikhonovReconMinimizer_is_unique_nonneg_map`,
  `Papers.arxiv_2203_01045.tikhonovReconMinimizer_is_unique_nonneg_map_posteriorKernel`.
- `Papers.arxiv_2203_01045.alg2FistaStep`, `Papers.arxiv_2203_01045.alg2FistaChain`,
  `Papers.arxiv_2203_01045.alg2NonnegFistaStep`,
  `Papers.arxiv_2203_01045.alg2NonnegFistaChain`,
  `Papers.arxiv_2203_01045.alg2NonnegFistaChain_fst_mem_ctNonnegOrthant`,
  `Papers.arxiv_2203_01045.norm_alg2FistaStep_fst_sub_rtoSol_le`,
  `Papers.arxiv_2203_01045.norm_alg2NonnegFistaStep_fst_sub_nonnegRtoSol_le`,
  `Papers.arxiv_2203_01045.tendsto_alg2FistaStep_fst`,
  `Papers.arxiv_2203_01045.tendsto_alg2NonnegFistaStep_fst`.
- `Papers.arxiv_2203_01045.rtoGradLip_one_one`,
  `Papers.arxiv_2203_01045.xCondMeasure_const_one_zero`,
  `Papers.arxiv_2203_01045.map_rtoFistaIter_one_eq_multivariateGaussian`,
  `Papers.arxiv_2203_01045.map_rtoFistaIter_one_ne_xCondMeasure`,
  `Papers.arxiv_2203_01045.hasLaw_rtoFistaIter_one_not_xCondMeasure`,
  `Papers.arxiv_2203_01045.map_rtoFistaIter_one_half_eq_xCondMeasure`.
- `Papers.arxiv_2203_01045.mhForwardProjections`,
  `Papers.arxiv_2203_01045.fistaForwardProjections`,
  `Papers.arxiv_2203_01045.fistaBackProjections`,
  `Papers.arxiv_2203_01045.totalEquivalentForwardProjections`,
  `Papers.arxiv_2203_01045.alg2FistaChainInstrumented`,
  `Papers.arxiv_2203_01045.alg2NonnegFistaChainInstrumented`,
  `Papers.arxiv_2203_01045.equivForward_alg2FistaChainInstrumented`,
  `Papers.arxiv_2203_01045.equivForward_alg2NonnegFistaChainInstrumented`,
  `Papers.arxiv_2203_01045.cast_totalEquivalentForwardProjections_of_two_mul_eq`,
  `Papers.arxiv_2203_01045.postBurnInMean`, `Papers.arxiv_2203_01045.postBurnInAlpha`,
  `Papers.arxiv_2203_01045.sparseBeadsFanBeamMatrix`,
  `Papers.arxiv_2203_01045.sparseBeads_fanBeam_bayesian_benchmark`.

## Source correspondence

Read against `main.tex` (`arXiv:2203.01045v1`):

- Section 3.1, Section 4.1, Section 4.2 (line 234), & Section 5.1
  (line 262): `rtoPrecision_eq_xCondPrecision`, `inv_rtoPrecision_eq_xCondCov`,
  `rtoSol_zero_noise_eq_xCondMean`, `map_rtoSol_eq_xCondMeasure`, `hasLaw_rtoSol_xCondMeasure`,
  `nonnegRtoSol_mem_ctNonnegOrthant`, `nonnegRtoMeasure_ctNonnegOrthant`,
  `eq_tikhonovReconMinimizer_iff_isMaxOn_xCondPDF`, `tikhonovReconMinimizer_is_unique_nonneg_map`,
  `tikhonovReconMinimizer_is_unique_nonneg_map_posteriorKernel`.
- Section 4.2, Algorithm 2 (lines 211–235):
  `alg2FistaStep`, `alg2FistaChain`, `alg2NonnegFistaStep`, `alg2NonnegFistaChain`,
  `alg2NonnegFistaStep_fst_mem_ctNonnegOrthant`,
  `alg2NonnegFistaChain_succ_fst_mem_ctNonnegOrthant`,
  `alg2NonnegFistaChain_fst_mem_ctNonnegOrthant`,
  `alg2NonnegFistaChain_tikhonovInit_fst_mem_ctNonnegOrthant`,
  `norm_alg2FistaStep_fst_sub_rtoSol_le`, `norm_alg2NonnegFistaStep_fst_sub_nonnegRtoSol_le`,
  `tendsto_alg2FistaStep_fst`, `tendsto_alg2NonnegFistaStep_fst`.
- Section 4.2, truncated-FISTA non-stationarity (line 188): `rtoPrecision_one_one`,
  `rtoGradLip_one_one`, `xCondMeasure_const_one_zero`, `rtoFistaIter_one_one_step_one`,
  `map_rtoFistaIter_one_eq_multivariateGaussian`, `integral_norm_sq_xCondMeasure_const_one_zero`,
  `integral_norm_sq_map_rtoFistaIter_one`, `map_rtoFistaIter_one_ne_xCondMeasure`,
  `hasLaw_rtoFistaIter_one_not_xCondMeasure`,
  `map_rtoFistaIter_one_half_eq_xCondMeasure`.
- Section 4.2 (lines 237–238) & Section 5.1 (lines 253–263): `mhForwardProjections`,
  `fistaForwardProjections`, `fistaBackProjections`, `totalEquivalentForwardProjections`,
  `alg2FistaChainInstrumented`, `alg2NonnegFistaChainInstrumented`,
  `equivForward_alg2FistaChainInstrumented`, `equivForward_alg2NonnegFistaChainInstrumented`,
  `totalEquivalentForwardProjections_eq_mul_add`,
  `cast_totalEquivalentForwardProjections_of_two_mul_eq`,
  `totalEquivalentForwardProjections_default`,
  `totalEquivalentForwardProjections_sparseBeads_fullScan`, `postBurnInMean`,
  `postBurnInMean_mem_of_convex`, `postBurnInMean_mem_ctNonnegOrthant`, `postBurnInMean_pos`,
  `postBurnInAlpha`, `postBurnInAlpha_eq_sum_div_sum`, `postBurnInAlpha_pos`,
  `eq_tikhonovReconMinimizer_postBurnInAlpha_iff`.
- Section 2.1, Section 3.2, & Section 5.1: `sparseBeadsFanBeamMatrix`,
  `contDiff_sparseBeadsFanBeamMatrix`, `measurable_sparseBeadsFanBeamMatrix`,
  `not_affine_sparseBeadsFanBeamMatrix`, `sparseBeads_fanBeam_bayesian_benchmark`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2203_01045

/-! ### 1. Cross-Module Unification Bridges (Bayesian Conditionals ↔ RTO ↔ Nonnegative MAP) -/

section ConditionalRtoAndMapBridges

variable {m n : ℕ}

/-- Exact equality between `rtoPrecision (A c)` and `xCondPrecision A`. -/
theorem rtoPrecision_eq_xCondPrecision (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (c lam δ : ℝ) :
    rtoPrecision (A c) S_x lam δ = xCondPrecision A S_x c lam δ := by
  rw [rtoPrecision_def, xCondPrecision_apply]

/-- Exact equality between `(rtoPrecision (A c) S_x lam δ)⁻¹` and `xCondCov A S_x c lam δ`. -/
theorem inv_rtoPrecision_eq_xCondCov (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (c lam δ : ℝ) :
    (rtoPrecision (A c) S_x lam δ)⁻¹ = xCondCov A S_x c lam δ := by
  rw [xCondCov_def, rtoPrecision_eq_xCondPrecision]

/-- At zero noise `(0, 0)`, `rtoSol (A c)` equals the conditional Gaussian mean `xCondMean`. -/
theorem rtoSol_zero_noise_eq_xCondMean (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c lam δ : ℝ) :
    rtoSol (A c) S_x b lam δ 0 0 = xCondMean A S_x b c lam δ := by
  rw [rtoSol_zero_noise, xCondMean_apply, inv_rtoPrecision_eq_xCondCov]

/-- Pushforward bridge: for `S_x.PosDef`, `0 < lam`, and `0 < δ`, pushing
`(stdGaussian _).prod (stdGaussian _)` forward along `rtoSol (A c)` recovers
`xCondMeasure A S_x b c lam δ`. -/
theorem map_rtoSol_eq_xCondMeasure (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
      (fun ξ ↦ rtoSol (A c) S_x b lam δ ξ.1 ξ.2) = xCondMeasure A S_x b c lam δ := by
  rw [map_rtoSol_prod_stdGaussian (A c) hS b hlam hδ, xCondMeasure_def, xCondMean_apply,
    inv_rtoPrecision_eq_xCondCov]

/-- Random-variable `HasLaw` bridge: for independent standard Gaussian `ξ_m`, `ξ_n` and
`S_x.PosDef`, `0 < lam`, `0 < δ`, `rtoSol (A c)` has law `xCondMeasure A S_x b c lam δ`. -/
theorem hasLaw_rtoSol_xCondMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    {ξ_m : Ω → EuclideanSpace ℝ (Fin m)} {ξ_n : Ω → EuclideanSpace ℝ (Fin n)}
    (hξm : HasLaw ξ_m (stdGaussian (EuclideanSpace ℝ (Fin m))) P)
    (hξn : HasLaw ξ_n (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hindep : IndepFun ξ_m ξ_n P) :
    HasLaw (fun ω ↦ rtoSol (A c) S_x b lam δ (ξ_m ω) (ξ_n ω))
      (xCondMeasure A S_x b c lam δ) P := by
  simpa only [xCondMeasure_def, xCondMean_apply, inv_rtoPrecision_eq_xCondCov] using
    hasLaw_rtoSol (A c) hS b hlam hδ hξm hξn hindep

/-- Every nonnegativity-constrained RTO solution `nonnegRtoSol` belongs to `ctNonnegOrthant n`. -/
theorem nonnegRtoSol_mem_ctNonnegOrthant (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    nonnegRtoSol M S_x b lam δ ξ_m ξ_n ∈ ctNonnegOrthant n := by
  rw [mem_ctNonnegOrthant_iff]; exact nonnegRtoSol_nonneg M S_x b lam δ ξ_m ξ_n

/-- `nonnegRtoMeasure` assigns full probability mass `1` to `ctNonnegOrthant n`. -/
theorem nonnegRtoMeasure_ctNonnegOrthant (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ) :
    nonnegRtoMeasure M S_x b lam δ (ctNonnegOrthant n) = 1 := by
  rw [ctNonnegOrthant_def, nonnegRtoMeasure_nonnegOrthant]

/-- Characterization of `tikhonovReconMinimizer (A c) b (δ / lam)` as the unique maximizer of the
conditional Gaussian posterior density on `ctNonnegOrthant n` (`S_x = 1`, `0 < lam`, `0 < δ`). -/
theorem eq_tikhonovReconMinimizer_iff_isMaxOn_xCondPDF (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x = tikhonovReconMinimizer (A c) b (δ / lam) ↔ x ∈ ctNonnegOrthant n ∧
      IsMaxOn (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal
          (xCondMean A 1 b c lam δ) (xCondCov A 1 c lam δ) y) (ctNonnegOrthant n) x := by
  rw [eq_tikhonovReconMinimizer_iff (A c) b (div_pos hδ hlam) x]
  refine and_congr_right fun _ ↦ ?_; rw [tikhonovReconObj_def, ctNonnegOrthant_def]
  exact (isMaxOn_xCondPDF_iff_isMinOn_tikhonov A b c hlam hδ x).symm

/-- Nonnegative MAP uniqueness theorem: for `0 < lam`, `0 < δ`, and `S_x = 1`,
`tikhonovReconMinimizer (A c) b (δ / lam)` is the unique vector in `ctNonnegOrthant n` maximizing
the conditional Gaussian posterior density. -/
theorem tikhonovReconMinimizer_is_unique_nonneg_map (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    tikhonovReconMinimizer (A c) b (δ / lam) ∈ ctNonnegOrthant n ∧
      IsMaxOn (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal
          (xCondMean A 1 b c lam δ) (xCondCov A 1 c lam δ) x)
        (ctNonnegOrthant n) (tikhonovReconMinimizer (A c) b (δ / lam)) ∧
      ∀ y ∈ ctNonnegOrthant n,
        IsMaxOn (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal
            (xCondMean A 1 b c lam δ) (xCondCov A 1 c lam δ) x) (ctNonnegOrthant n) y →
        y = tikhonovReconMinimizer (A c) b (δ / lam) := by
  have h := (eq_tikhonovReconMinimizer_iff_isMaxOn_xCondPDF A b c hlam hδ _).mp rfl
  exact ⟨h.1, h.2, fun y hy hmax ↦
    (eq_tikhonovReconMinimizer_iff_isMaxOn_xCondPDF A b c hlam hδ y).mpr ⟨hy, hmax⟩⟩

/-- Joint-posterior slice MAP uniqueness theorem: for `0 < lam`, `0 < δ`, and `S_x = 1`,
`tikhonovReconMinimizer (A c) b (δ / lam)` is the unique vector in `ctNonnegOrthant n` maximizing
`x ↦ posteriorKernel A 1 b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ)`. -/
theorem tikhonovReconMinimizer_is_unique_nonneg_map_posteriorKernel
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    tikhonovReconMinimizer (A c) b (δ / lam) ∈ ctNonnegOrthant n ∧
      IsMaxOn (fun x ↦ posteriorKernel A 1 b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ))
        (ctNonnegOrthant n) (tikhonovReconMinimizer (A c) b (δ / lam)) ∧
      ∀ y ∈ ctNonnegOrthant n,
        IsMaxOn (fun x ↦ posteriorKernel A 1 b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ))
          (ctNonnegOrthant n) y → y = tikhonovReconMinimizer (A c) b (δ / lam) := by
  have hiff : ∀ x : EuclideanSpace ℝ (Fin n), x = tikhonovReconMinimizer (A c) b (δ / lam) ↔
      x ∈ ctNonnegOrthant n ∧
        IsMaxOn (fun y ↦ posteriorKernel A 1 b μ_c σ_c α_lam β_lam α_δ β_δ (y, c, lam, δ))
          (ctNonnegOrthant n) x := fun x ↦ by
    rw [eq_tikhonovReconMinimizer_iff (A c) b (div_pos hδ hlam) x]
    refine and_congr_right fun _ ↦ ?_; rw [tikhonovReconObj_def, ctNonnegOrthant_def]
    exact (isMaxOn_posteriorKernel_x_iff_isMinOn_tikhonov
      A b μ_c σ_c α_lam β_lam α_δ β_δ c hlam hδ x).symm
  have h := (hiff (tikhonovReconMinimizer (A c) b (δ / lam))).mp rfl
  exact ⟨h.1, h.2, fun y hy hmax ↦ (hiff y).mpr ⟨hy, hmax⟩⟩

end ConditionalRtoAndMapBridges

/-! ### 2. Algorithm 2: Truncated-FISTA Sampler -/

section Alg2Defs

variable {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

/-- Single unconstrained truncated-FISTA Gibbs sweep update, running `k_FISTA` FISTA iterations on
`rtoObj` warm-started at `state.1`. -/
def alg2FistaStep (k_FISTA : ℕ) (τ : ℝ) (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lam_next δ_next c_next : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ :=
  (rtoFistaIter (A c_next) S_x b lam_next δ_next ξ_m ξ_n τ state.1 k_FISTA,
    c_next, lam_next, δ_next)
theorem alg2FistaStep_def (k_FISTA : ℕ) (τ : ℝ) (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lam_next δ_next c_next : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) :
    alg2FistaStep A S_x b k_FISTA τ state lam_next δ_next c_next ξ_m ξ_n =
      (rtoFistaIter (A c_next) S_x b lam_next δ_next ξ_m ξ_n τ state.1 k_FISTA,
        c_next, lam_next, δ_next) := by rfl
@[simp, grind =] theorem alg2FistaStep_apply (k_FISTA : ℕ) (τ : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lam_next δ_next c_next : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    alg2FistaStep A S_x b k_FISTA τ state lam_next δ_next c_next ξ_m ξ_n =
      (rtoFistaIter (A c_next) S_x b lam_next δ_next ξ_m ξ_n τ state.1 k_FISTA,
        c_next, lam_next, δ_next) := by rfl

/-- Sample-chain recursion for the unconstrained truncated-FISTA Metropolis-within-Gibbs sampler. -/
def alg2FistaChain (k_FISTA : ℕ) (τ : ℕ → ℝ) (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lamSeq δSeq cSeq : ℕ → ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ
  | 0 => init
  | k + 1 => alg2FistaStep A S_x b k_FISTA (τ k)
      (alg2FistaChain k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq k)
      (lamSeq k) (δSeq k) (cSeq k) (ξmSeq k) (ξnSeq k)
@[simp, grind =] theorem alg2FistaChain_zero (k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq cSeq : ℕ → ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    alg2FistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq 0 = init := by rfl
@[simp, grind =] theorem alg2FistaChain_succ (k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq cSeq : ℕ → ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg2FistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq (k + 1) =
      alg2FistaStep A S_x b k_FISTA (τ k)
        (alg2FistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq k)
        (lamSeq k) (δSeq k) (cSeq k) (ξmSeq k) (ξnSeq k) := by rfl
theorem alg2FistaChain_def (k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq cSeq : ℕ → ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg2FistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq k =
      Nat.casesOn k init fun j ↦ alg2FistaStep A S_x b k_FISTA (τ j)
        (alg2FistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq j)
        (lamSeq j) (δSeq j) (cSeq j) (ξmSeq j) (ξnSeq j) := by cases k <;> rfl

/-- Single nonnegativity-constrained truncated-FISTA Gibbs sweep update, running `k_FISTA`
projected FISTA iterations warm-started at `state.1`. -/
def alg2NonnegFistaStep (k_FISTA : ℕ) (τ : ℝ) (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lam_next δ_next c_next : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ :=
  (nonnegRtoFistaIter (A c_next) S_x b lam_next δ_next ξ_m ξ_n τ state.1 k_FISTA,
    c_next, lam_next, δ_next)
theorem alg2NonnegFistaStep_def (k_FISTA : ℕ) (τ : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lam_next δ_next c_next : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    alg2NonnegFistaStep A S_x b k_FISTA τ state lam_next δ_next c_next ξ_m ξ_n =
      (nonnegRtoFistaIter (A c_next) S_x b lam_next δ_next ξ_m ξ_n τ state.1 k_FISTA,
        c_next, lam_next, δ_next) := by rfl
@[simp, grind =] theorem alg2NonnegFistaStep_apply (k_FISTA : ℕ) (τ : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lam_next δ_next c_next : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    alg2NonnegFistaStep A S_x b k_FISTA τ state lam_next δ_next c_next ξ_m ξ_n =
      (nonnegRtoFistaIter (A c_next) S_x b lam_next δ_next ξ_m ξ_n τ state.1 k_FISTA,
        c_next, lam_next, δ_next) := by rfl

/-- Sample-chain recursion for the nonnegativity-constrained truncated-FISTA
Metropolis-within-Gibbs sampler. -/
def alg2NonnegFistaChain (k_FISTA : ℕ) (τ : ℕ → ℝ) (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lamSeq δSeq cSeq : ℕ → ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ
  | 0 => init
  | k + 1 => alg2NonnegFistaStep A S_x b k_FISTA (τ k)
      (alg2NonnegFistaChain k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq k)
      (lamSeq k) (δSeq k) (cSeq k) (ξmSeq k) (ξnSeq k)
@[simp, grind =] theorem alg2NonnegFistaChain_zero (k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq cSeq : ℕ → ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    alg2NonnegFistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq 0 = init := by rfl
@[simp, grind =] theorem alg2NonnegFistaChain_succ (k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq cSeq : ℕ → ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg2NonnegFistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq (k + 1) =
      alg2NonnegFistaStep A S_x b k_FISTA (τ k)
        (alg2NonnegFistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq k)
        (lamSeq k) (δSeq k) (cSeq k) (ξmSeq k) (ξnSeq k) := by rfl
theorem alg2NonnegFistaChain_def (k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq cSeq : ℕ → ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg2NonnegFistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq k =
      Nat.casesOn k init fun j ↦ alg2NonnegFistaStep A S_x b k_FISTA (τ j)
        (alg2NonnegFistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq j)
        (lamSeq j) (δSeq j) (cSeq j) (ξmSeq j) (ξnSeq j) := by cases k <;> rfl

/-- Single-step nonnegativity guarantee: whenever `1 ≤ k_FISTA` and `0 < τ`, the updated
reconstruction `(alg2NonnegFistaStep ...).1` belongs to `ctNonnegOrthant n`. -/
theorem alg2NonnegFistaStep_fst_mem_ctNonnegOrthant {k_FISTA : ℕ} (hk : 1 ≤ k_FISTA)
    {τ : ℝ} (hτ : 0 < τ) (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lam_next δ_next c_next : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) :
    (alg2NonnegFistaStep A S_x b k_FISTA τ state lam_next δ_next c_next ξ_m ξ_n).1 ∈
      ctNonnegOrthant n := by
  rw [alg2NonnegFistaStep_apply, mem_ctNonnegOrthant_iff]
  exact nonnegRtoFistaIter_nonneg (A c_next) S_x b lam_next δ_next ξ_m ξ_n hτ state.1 hk

/-- Every post-initial sample `(alg2NonnegFistaChain ... (k + 1)).1` belongs to `ctNonnegOrthant n`
whenever `1 ≤ k_FISTA` and `0 < τ k`. -/
theorem alg2NonnegFistaChain_succ_fst_mem_ctNonnegOrthant {k_FISTA : ℕ} (hk : 1 ≤ k_FISTA)
    {τ : ℕ → ℝ} {k : ℕ} (hτ : 0 < τ k) (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lamSeq δSeq cSeq : ℕ → ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    (alg2NonnegFistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq (k + 1)).1 ∈
      ctNonnegOrthant n := by
  rw [alg2NonnegFistaChain_succ]
  exact alg2NonnegFistaStep_fst_mem_ctNonnegOrthant A S_x b hk hτ _ _ _ _ _ _

/-- Global nonnegativity invariance across all `k : ℕ`: if `init.1 ∈ ctNonnegOrthant n` and
`∀ j, 0 < τ j`, then `(alg2NonnegFistaChain ... k).1 ∈ ctNonnegOrthant n` for every `k : ℕ`. -/
theorem alg2NonnegFistaChain_fst_mem_ctNonnegOrthant (k_FISTA : ℕ) {τ : ℕ → ℝ} (hτ : ∀ j, 0 < τ j)
    {init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ} (hinit : init.1 ∈ ctNonnegOrthant n)
    (lamSeq δSeq cSeq : ℕ → ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (alg2NonnegFistaChain A S_x b k_FISTA τ init lamSeq δSeq cSeq ξmSeq ξnSeq k).1 ∈
      ctNonnegOrthant n := by
  induction k with
  | zero => exact hinit
  | succ j ih =>
    rcases Nat.eq_zero_or_pos k_FISTA with rfl | hk_pos
    · simpa only [alg2NonnegFistaChain_succ, alg2NonnegFistaStep_apply,
        nonnegRtoFistaIter_zero] using ih
    · exact alg2NonnegFistaChain_succ_fst_mem_ctNonnegOrthant A S_x b hk_pos (hτ j)
        init lamSeq δSeq cSeq ξmSeq ξnSeq

/-- Warm-start initialization bridge: initializing `alg2NonnegFistaChain` at
`x⁰ = tikhonovReconMinimizer (A c₀) b α` (`0 < α`) keeps every iterate in `ctNonnegOrthant n`. -/
theorem alg2NonnegFistaChain_tikhonovInit_fst_mem_ctNonnegOrthant (k_FISTA : ℕ) {τ : ℕ → ℝ}
    (hτ : ∀ j, 0 < τ j) (c₀ lam₀ δ₀ : ℝ) {α : ℝ} (hα : 0 < α) (lamSeq δSeq cSeq : ℕ → ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (alg2NonnegFistaChain A S_x b k_FISTA τ (tikhonovReconMinimizer (A c₀) b α, c₀, lam₀, δ₀)
      lamSeq δSeq cSeq ξmSeq ξnSeq k).1 ∈ ctNonnegOrthant n :=
  alg2NonnegFistaChain_fst_mem_ctNonnegOrthant A S_x b k_FISTA hτ
    (tikhonovReconMinimizer_mem (A c₀) b hα) lamSeq δSeq cSeq ξmSeq ξnSeq k

end Alg2Defs

section Alg2Convergence

variable {m n : ℕ}

/-- Explicit `O(1 / (k_FISTA + 2))` warm-start Euclidean truncation error bound for
`alg2FistaStep`, proportional to `‖state.1 - rtoSol ...‖`. -/
theorem norm_alg2FistaStep_fst_sub_rtoSol_le (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (k_FISTA : ℕ) {τ : ℝ} (hτ : 0 < τ) (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    {lam_next δ_next : ℝ} (hlam : 0 < lam_next) (hδ : 0 < δ_next) (c_next : ℝ)
    (hτ_le : τ * rtoGradLip (A c_next) S_x lam_next δ_next ≤ 1)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    ‖(alg2FistaStep A S_x b (k_FISTA + 1) τ state lam_next δ_next c_next ξ_m ξ_n).1 -
        rtoSol (A c_next) S_x b lam_next δ_next ξ_m ξ_n‖ ≤
      2 * Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (xCondCov A S_x c_next lam_next δ_next)‖ / τ) *
        ‖state.1 - rtoSol (A c_next) S_x b lam_next δ_next ξ_m ξ_n‖ /
          ((k_FISTA : ℝ) + 2) := by
  rw [alg2FistaStep_apply, ← inv_rtoPrecision_eq_xCondCov]
  exact norm_rtoFistaIter_succ_sub_le (A c_next) hS b hlam hδ ξ_m ξ_n hτ hτ_le state.1 k_FISTA

/-- Explicit `O(1 / (k_FISTA + 2))` warm-start Euclidean truncation error bound for
`alg2NonnegFistaStep`, proportional to `‖state.1 - nonnegRtoSol ...‖`. -/
theorem norm_alg2NonnegFistaStep_fst_sub_nonnegRtoSol_le (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (k_FISTA : ℕ) {τ : ℝ} (hτ : 0 < τ) (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    {lam_next δ_next : ℝ} (hlam : 0 < lam_next) (hδ : 0 < δ_next) (c_next : ℝ)
    (hτ_le : τ * rtoGradLip (A c_next) S_x lam_next δ_next ≤ 1)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    ‖(alg2NonnegFistaStep A S_x b (k_FISTA + 1) τ state lam_next δ_next c_next ξ_m ξ_n).1 -
        nonnegRtoSol (A c_next) S_x b lam_next δ_next ξ_m ξ_n‖ ≤
      2 * Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (xCondCov A S_x c_next lam_next δ_next)‖ / τ) *
        ‖state.1 - nonnegRtoSol (A c_next) S_x b lam_next δ_next ξ_m ξ_n‖ /
          ((k_FISTA : ℝ) + 2) := by
  rw [alg2NonnegFistaStep_apply, ← inv_rtoPrecision_eq_xCondCov]
  exact norm_nonnegRtoFistaIter_succ_sub_le (A c_next) hS b hlam hδ ξ_m ξ_n
    hτ hτ_le state.1 k_FISTA

/-- Asymptotic exactness of `alg2FistaStep` as `k_FISTA → ∞`: the reconstruction coordinate
converges in norm to `rtoSol (A c_next) S_x b lam_next δ_next ξ_m ξ_n`. -/
theorem tendsto_alg2FistaStep_fst (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    {τ : ℝ} (hτ : 0 < τ) (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    {lam_next δ_next : ℝ} (hlam : 0 < lam_next) (hδ : 0 < δ_next) (c_next : ℝ)
    (hτ_le : τ * rtoGradLip (A c_next) S_x lam_next δ_next ≤ 1)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k_FISTA ↦
        (alg2FistaStep A S_x b k_FISTA τ state lam_next δ_next c_next ξ_m ξ_n).1)
      atTop (𝓝 (rtoSol (A c_next) S_x b lam_next δ_next ξ_m ξ_n)) :=
  tendsto_rtoFistaIter (A c_next) hS b hlam hδ ξ_m ξ_n hτ hτ_le state.1

/-- Asymptotic exactness of `alg2NonnegFistaStep` as `k_FISTA → ∞`: the reconstruction coordinate
converges in norm to `nonnegRtoSol (A c_next) S_x b lam_next δ_next ξ_m ξ_n`. -/
theorem tendsto_alg2NonnegFistaStep_fst (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    {τ : ℝ} (hτ : 0 < τ) (state : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    {lam_next δ_next : ℝ} (hlam : 0 < lam_next) (hδ : 0 < δ_next) (c_next : ℝ)
    (hτ_le : τ * rtoGradLip (A c_next) S_x lam_next δ_next ≤ 1)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k_FISTA ↦
        (alg2NonnegFistaStep A S_x b k_FISTA τ state lam_next δ_next c_next ξ_m ξ_n).1)
      atTop (𝓝 (nonnegRtoSol (A c_next) S_x b lam_next δ_next ξ_m ξ_n)) :=
  tendsto_nonnegRtoFistaIter (A c_next) hS b hlam hδ ξ_m ξ_n hτ hτ_le state.1

end Alg2Convergence

/-! ### 3. Truncated-FISTA Non-Stationarity (Section 4.2) -/

section TruncatedFistaNonStationarity

private lemma toEuclideanLin_one_id {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl

private lemma inv_one_mat {k : ℕ} : (1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private lemma inv_two_smul_one {k : ℕ} :
    ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  simpa [Units.smul_def, one_div] using
    Matrix.inv_smul' (1 : Matrix (Fin k) (Fin k) ℝ) (Units.mk0 (2 : ℝ) two_ne_zero) (by simp)

/-- In the 1D unit-parameter setting (`M = 1`, `S_x = 1`, `lam = 1`, `δ = 1`), the RTO precision
matrix equals `2 • 1`. -/
theorem rtoPrecision_one_one :
    rtoPrecision (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 = (2 : ℝ) • 1 := by
  rw [rtoPrecision_def, Matrix.transpose_one, Matrix.mul_one, inv_one_mat, one_smul, ← two_smul ℝ]

/-- In the 1D unit-parameter setting, `rtoGradLip 1 1 1 1 = 2`, so standard FISTA step sizes
satisfy `0 < τ ≤ 1 / 2`. -/
theorem rtoGradLip_one_one :
    rtoGradLip (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 = 2 := by
  rw [rtoGradLip_def, rtoPrecision_one_one]
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by ext x i; simp
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h⟩
  rw [hclm, norm_smul, ContinuousLinearMap.norm_id]; norm_num

/-- Exact Gaussian conditional posterior `xCondMeasure (fun _ ↦ 1) 1 0 0 1 1 =
multivariateGaussian 0 ((1 / 2) • 1)`. -/
theorem xCondMeasure_const_one_zero :
    xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1 =
      multivariateGaussian 0 ((1 / 2 : ℝ) • 1) := by
  rw [xCondMeasure_def, xCondMean_apply, map_zero, smul_zero, map_zero, xCondCov_def,
    ← rtoPrecision_eq_xCondPrecision, rtoPrecision_one_one, inv_two_smul_one]

/-- Explicit closed form of 1-step warm-started unconstrained FISTA on the 1D unit problem for
`0 < τ`: `rtoFistaIter 1 1 0 1 1 ξ_m ξ_n τ x₀ 1 = (1 - 2 * τ) • x₀ + τ • ξ_m + τ • ξ_n`. -/
theorem rtoFistaIter_one_one_step_one {τ : ℝ} (hτ : 0 < τ)
    (ξ_m ξ_n x₀ : EuclideanSpace ℝ (Fin 1)) :
    rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1 ξ_m ξ_n τ x₀ 1 =
      (1 - 2 * τ) • x₀ + τ • ξ_m + τ • ξ_n := by
  rw [rtoFistaIter_def, TauCeti.fistaX_succ, TauCeti.fistaY_zero,
    TauCeti.proxGradStep_zero_regularizer, Real.coe_toNNReal τ hτ.le,
    rtoGrad_eq_rtoPrecision_sub 1 Matrix.PosDef.one 0 zero_lt_one zero_lt_one ξ_m ξ_n x₀,
    rtoPrecision_one_one]
  have htwo : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x₀ = (2 : ℝ) • x₀ := by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_id]
  have hsqrt : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by rw [inv_one_mat, CFC.sqrt_one]
  rw [htwo, Matrix.transpose_one, map_zero, smul_zero, zero_add, Real.sqrt_one, one_smul, one_smul,
    hsqrt, toEuclideanLin_one_id, toEuclideanLin_one_id]; module

/-- Exact pushforward law of 1-step warm-started FISTA from `xCondMeasure (fun _ ↦ 1) 1 0 0 1 1`
and independent `(ξ_m, ξ_n) ~ stdGaussian × stdGaussian` (`0 < τ`): centered Gaussian with
covariance `((1 / 2) - 2 * τ * (1 - 2 * τ)) • 1`. -/
theorem map_rtoFistaIter_one_eq_multivariateGaussian {τ : ℝ} (hτ : 0 < τ) :
    (((xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin 1))))).map
      (fun p ↦ rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1 p.2.1 p.2.2 τ p.1 1)) =
      multivariateGaussian 0 (((1 / 2 : ℝ) - 2 * τ * (1 - 2 * τ)) • 1) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let g₁ : E1 → E1 := fun x₀ ↦ 0 + (1 - 2 * τ) • x₀
  let h_smul : E1 → E1 := fun ξ ↦ 0 + τ • ξ
  let g₂ : E1 × E1 → E1 := (fun q : E1 × E1 ↦ q.1 + q.2) ∘ Prod.map h_smul h_smul
  have hg₁_meas : Measurable g₁ := by fun_prop
  have hh_meas : Measurable h_smul := by fun_prop
  have hg₂ : Measurable g₂ := (measurable_fst.add measurable_snd).comp (hh_meas.prodMap hh_meas)
  have hfun : (fun p : E1 × (E1 × E1) ↦
        rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1 p.2.1 p.2.2 τ p.1 1) =
      (fun q : E1 × E1 ↦ q.1 + q.2) ∘ Prod.map g₁ g₂ := by
    funext p
    change rtoFistaIter 1 1 0 1 1 p.2.1 p.2.2 τ p.1 1 = g₁ p.1 + (h_smul p.2.1 + h_smul p.2.2)
    simp only [g₁, h_smul, zero_add]; rw [rtoFistaIter_one_one_step_one hτ, add_assoc]
  have hpsd_half : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hmap₁ : (multivariateGaussian (0 : E1) ((1 / 2 : ℝ) • 1)).map g₁ =
      multivariateGaussian 0 (((1 - 2 * τ) ^ 2 * (1 / 2 : ℝ)) • 1) := by
    simpa only [g₁, smul_zero, add_zero, smul_smul] using
      TauCeti.Probability.map_add_smul_multivariateGaussian (0 : E1) hpsd_half 0 (1 - 2 * τ)
  have hmap_ξ : (stdGaussian E1).map h_smul = multivariateGaussian 0 ((τ ^ 2) • 1) := by
    rw [← multivariateGaussian_zero_one]
    simpa only [h_smul, smul_zero, add_zero, smul_smul, mul_one] using
      TauCeti.Probability.map_add_smul_multivariateGaussian (0 : E1) Matrix.PosSemidef.one 0 τ
  have hpsd_τ : ((τ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg τ)
  have hmap₂ : ((stdGaussian E1).prod (stdGaussian E1)).map g₂ =
      multivariateGaussian 0 ((2 * τ ^ 2) • 1) := by
    simp only [g₂]
    rw [← Measure.map_map (by fun_prop) (hh_meas.prodMap hh_meas),
      ← Measure.map_prod_map _ _ hh_meas hh_meas, ← Measure.conv, hmap_ξ,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hpsd_τ hpsd_τ,
      add_zero, ← add_smul, ← two_mul]
  have hpsd₁ : (((1 - 2 * τ) ^ 2 * (1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hpsd₂ : ((2 * τ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  rw [xCondMeasure_const_one_zero, hfun, ← Measure.map_map (by fun_prop) (hg₁_meas.prodMap hg₂),
    ← Measure.map_prod_map _ _ hg₁_meas hg₂, ← Measure.conv, hmap₁, hmap₂,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hpsd₁ hpsd₂,
    add_zero, ← add_smul]
  congr 2; ring

private lemma integral_norm_sq_multivariateGaussian_fin_one {v : ℝ} (hv : 0 ≤ v) :
    ∫ x, ‖x‖ ^ 2 ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (v • 1) = v := by
  have hpsd : (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv
  have hmp := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) hpsd (i := (0 : Fin 1))).map_eq
  have hnorm : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) = fun x ↦ (x 0) ^ 2 := by
    ext x; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hint : ∫ t : ℝ, t ^ 2 ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (v • 1)).map
      (fun x ↦ x 0)) = ∫ x : EuclideanSpace ℝ (Fin 1), (x 0) ^ 2 ∂multivariateGaussian 0 (v • 1) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [hnorm, ← hint, hmp, TauCeti.Probability.integral_sq_gaussianReal]
  simp [Real.coe_toNNReal v hv]

/-- Exact second moment `1 / 2` of `xCondMeasure (fun _ ↦ 1) 1 0 0 1 1`. -/
theorem integral_norm_sq_xCondMeasure_const_one_zero :
    ∫ x, ‖x‖ ^ 2 ∂(xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1) =
      1 / 2 := by
  rw [xCondMeasure_const_one_zero]
  exact integral_norm_sq_multivariateGaussian_fin_one (by norm_num)

/-- Exact second moment `(1 / 2) - 2 * τ * (1 - 2 * τ)` of the 1-step warm-started FISTA iterate
distribution (`0 < τ`). -/
theorem integral_norm_sq_map_rtoFistaIter_one {τ : ℝ} (hτ : 0 < τ) :
    ∫ x, ‖x‖ ^ 2 ∂(((xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin 1))))).map
      (fun p ↦ rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1 p.2.1 p.2.2 τ p.1 1)) =
      (1 / 2 : ℝ) - 2 * τ * (1 - 2 * τ) := by
  have hv : 0 ≤ (1 / 2 : ℝ) - 2 * τ * (1 - 2 * τ) := by
    have heq : (1 / 2 : ℝ) - 2 * τ * (1 - 2 * τ) = (1 - 2 * τ) ^ 2 / 2 + 2 * τ ^ 2 := by ring
    rw [heq]; positivity
  rw [map_rtoFistaIter_one_eq_multivariateGaussian hτ,
    integral_norm_sq_multivariateGaussian_fin_one hv]

/-- **Truncated-FISTA non-stationarity theorem**: for every step size `0 < τ < 1 / 2` in the
interior of `0 < τ ≤ 1 / rtoGradLip 1 1 1 1`, drawing `x₀` from
`xCondMeasure (fun _ ↦ 1) 1 0 0 1 1` independently of `(ξ_m, ξ_n) ~ stdGaussian × stdGaussian` and
running `1` warm-started FISTA step yields second moment `(1 / 2) - 2 * τ * (1 - 2 * τ) < 1 / 2`
and a distribution strictly unequal (`≠`) to `xCondMeasure (fun _ ↦ 1) 1 0 0 1 1`. -/
theorem map_rtoFistaIter_one_ne_xCondMeasure {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / 2) :
    ∫ x, ‖x‖ ^ 2 ∂(((xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin 1))))).map
      (fun p ↦ rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1 p.2.1 p.2.2 τ p.1 1)) =
      (1 / 2 : ℝ) - 2 * τ * (1 - 2 * τ) ∧
    (1 / 2 : ℝ) - 2 * τ * (1 - 2 * τ) <
      ∫ x, ‖x‖ ^ 2 ∂(xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1) ∧
    (((xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin 1))))).map
      (fun p ↦ rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1 p.2.1 p.2.2 τ p.1 1)) ≠
      xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1 := by
  have hm_step := integral_norm_sq_map_rtoFistaIter_one hτ_pos
  have hm_stat := integral_norm_sq_xCondMeasure_const_one_zero
  have hlt : (1 / 2 : ℝ) - 2 * τ * (1 - 2 * τ) < 1 / 2 := by nlinarith
  refine ⟨hm_step, by rw [hm_stat]; exact hlt, fun heq ↦ ?_⟩
  have hm_eq := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ∫ x, ‖x‖ ^ 2 ∂μ) heq
  rw [hm_step, hm_stat] at hm_eq; exact hlt.ne hm_eq

/-- Random-variable `HasLaw` form of truncated-FISTA non-stationarity: for every `0 < τ < 1 / 2`,
when `x₀ ~ xCondMeasure (fun _ ↦ 1) 1 0 0 1 1` is independent of independent standard Gaussian
`(ξ_m, ξ_n)`, the 1-step warm-started FISTA iterate does not have law `xCondMeasure`. -/
theorem hasLaw_rtoFistaIter_one_not_xCondMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x₀ ξ_m ξ_n : Ω → EuclideanSpace ℝ (Fin 1)}
    (hx₀ : HasLaw x₀ (xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1) P)
    (hξm : HasLaw ξ_m (stdGaussian (EuclideanSpace ℝ (Fin 1))) P)
    (hξn : HasLaw ξ_n (stdGaussian (EuclideanSpace ℝ (Fin 1))) P)
    (hindep_ξ : IndepFun ξ_m ξ_n P) (hindep_x : IndepFun x₀ (fun ω ↦ (ξ_m ω, ξ_n ω)) P)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / 2) :
    ¬ HasLaw (fun ω ↦ rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1
        (ξ_m ω) (ξ_n ω) τ (x₀ ω) 1)
      (xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1) P := by
  have : IsProbabilityMeasure P := hξm.isProbabilityMeasure
  intro hlaw
  let E1 := EuclideanSpace ℝ (Fin 1)
  let F : E1 × (E1 × E1) → E1 :=
    fun p ↦ rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1 p.2.1 p.2.2 τ p.1 1
  have hF_meas : Measurable F := by
    rw [show F = fun p ↦ (1 - 2 * τ) • p.1 + τ • p.2.1 + τ • p.2.2 from
      funext fun p ↦ rtoFistaIter_one_one_step_one hτ_pos p.2.1 p.2.2 p.1]; fun_prop
  have hpair_ξ : AEMeasurable (fun ω ↦ (ξ_m ω, ξ_n ω)) P := hξm.aemeasurable.prodMk hξn.aemeasurable
  have htriple : AEMeasurable (fun ω ↦ (x₀ ω, (ξ_m ω, ξ_n ω))) P := hx₀.aemeasurable.prodMk hpair_ξ
  have hmap_eq := hlaw.map_eq
  have hcomp : (fun ω ↦ rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1
      (ξ_m ω) (ξ_n ω) τ (x₀ ω) 1) = F ∘ fun ω ↦ (x₀ ω, (ξ_m ω, ξ_n ω)) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hF_meas.aemeasurable htriple,
    hindep_x.map_prod_eq_prod_map_map hx₀.aemeasurable hpair_ξ,
    hindep_ξ.map_prod_eq_prod_map_map hξm.aemeasurable hξn.aemeasurable,
    hx₀.map_eq, hξm.map_eq, hξn.map_eq] at hmap_eq
  exact (map_rtoFistaIter_one_ne_xCondMeasure hτ_pos hτ_lt).2.2 hmap_eq

/-- Sharpness of `τ < 1 / 2` in 1D: at `τ = 1 / 2`, a single isotropic gradient step cancels `x₀`
and recovers `xCondMeasure (fun _ ↦ 1) 1 0 0 1 1`. -/
theorem map_rtoFistaIter_one_half_eq_xCondMeasure :
    (((xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin 1))))).map
      (fun p ↦ rtoFistaIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 1 p.2.1 p.2.2 (1 / 2 : ℝ) p.1 1)) =
      xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1 := by
  rw [map_rtoFistaIter_one_eq_multivariateGaussian (by norm_num : (0 : ℝ) < 1 / 2),
    xCondMeasure_const_one_zero]; congr 2; norm_num

end TruncatedFistaNonStationarity

/-! ### 4. Computational Projection Complexity and Post-Burn-In Estimators -/

section ProjectionComplexityAndPostBurnIn

/-- Forward projections `A_c x` per Gibbs sweep in `k_Metro` Metropolis–Hastings steps. -/
def mhForwardProjections (k_Metro : ℕ) : ℕ := k_Metro
theorem mhForwardProjections_def (k_Metro : ℕ) : mhForwardProjections k_Metro = k_Metro := by rfl
@[simp, grind =]
theorem mhForwardProjections_apply (k_Metro : ℕ) : mhForwardProjections k_Metro = k_Metro := by rfl

/-- Forward projections `A_c y` per Gibbs sweep in `k_FISTA` inner FISTA iterations. -/
def fistaForwardProjections (k_FISTA : ℕ) : ℕ := k_FISTA
theorem fistaForwardProjections_def (k_FISTA : ℕ) :
    fistaForwardProjections k_FISTA = k_FISTA := by rfl
@[simp, grind =] theorem fistaForwardProjections_apply (k_FISTA : ℕ) :
    fistaForwardProjections k_FISTA = k_FISTA := by rfl

/-- Back projections `A_cᵀ r` per Gibbs sweep in `k_FISTA` inner FISTA iterations. -/
def fistaBackProjections (k_FISTA : ℕ) : ℕ := k_FISTA
theorem fistaBackProjections_def (k_FISTA : ℕ) : fistaBackProjections k_FISTA = k_FISTA := by rfl
@[simp, grind =] theorem fistaBackProjections_apply (k_FISTA : ℕ) :
    fistaBackProjections k_FISTA = k_FISTA := by rfl

/-- Total equivalent forward-projection cost `k_Gibbs * (2 * k_FISTA + k_Metro)` over `k_Gibbs`
outer Metropolis-within-Gibbs sweeps. -/
def totalEquivalentForwardProjections (k_Gibbs k_FISTA k_Metro : ℕ) : ℕ :=
  k_Gibbs * (2 * k_FISTA + k_Metro)
theorem totalEquivalentForwardProjections_def (k_Gibbs k_FISTA k_Metro : ℕ) :
    totalEquivalentForwardProjections k_Gibbs k_FISTA k_Metro =
      k_Gibbs * (2 * k_FISTA + k_Metro) := by rfl
@[simp, grind =] theorem totalEquivalentForwardProjections_apply (k_Gibbs k_FISTA k_Metro : ℕ) :
    totalEquivalentForwardProjections k_Gibbs k_FISTA k_Metro =
      k_Gibbs * (2 * k_FISTA + k_Metro) := by rfl

/-- Additive decomposition of `totalEquivalentForwardProjections` across `k_Gibbs` sweeps. -/
theorem totalEquivalentForwardProjections_eq_mul_add (k_Gibbs k_FISTA k_Metro : ℕ) :
    totalEquivalentForwardProjections k_Gibbs k_FISTA k_Metro =
      k_Gibbs * (fistaForwardProjections k_FISTA + fistaBackProjections k_FISTA +
        mhForwardProjections k_Metro) := by
  simp only [totalEquivalentForwardProjections_apply, fistaForwardProjections_apply,
    fistaBackProjections_apply, mhForwardProjections_apply]; ring

/-- Projection-cost scaling identity: whenever `2 * k_Metro = k_FISTA`, the total equivalent
forward-projection cost equals `(5 / 2) * k_Gibbs * k_FISTA`. -/
theorem cast_totalEquivalentForwardProjections_of_two_mul_eq {k_Gibbs k_FISTA k_Metro : ℕ}
    (h : 2 * k_Metro = k_FISTA) :
    (totalEquivalentForwardProjections k_Gibbs k_FISTA k_Metro : ℝ) =
      (5 / 2 : ℝ) * (k_Gibbs : ℝ) * (k_FISTA : ℝ) := by
  have hR : 2 * (k_Metro : ℝ) = (k_FISTA : ℝ) := by exact_mod_cast h
  rw [totalEquivalentForwardProjections_apply]; push_cast; rw [← hR]; ring

/-- At the inner iteration counts `k_FISTA = 20` and `k_Metro = 10`, `k_Gibbs` outer sweeps use
`50 * k_Gibbs` equivalent forward projections. -/
theorem totalEquivalentForwardProjections_default (k_Gibbs : ℕ) :
    totalEquivalentForwardProjections k_Gibbs 20 10 = 50 * k_Gibbs := by
  rw [totalEquivalentForwardProjections_apply]; ring

/-- Full-angle SparseBeads projection budget (`k_Gibbs = 5000`, `k_FISTA = 20`, `k_Metro = 10`):
`250000` equivalent forward projections. -/
theorem totalEquivalentForwardProjections_sparseBeads_fullScan :
    totalEquivalentForwardProjections 5000 20 10 = 250000 := by
  rw [totalEquivalentForwardProjections_apply]

/-- Instrumented `k_Gibbs`-sweep recursion for unconstrained Algorithm 2 (`main.tex` Section 4.2,
Algorithm 2 & Computational remarks, line 237): runs `k_Metro` cached Metropolis–Hastings steps
on `c` via `mhCorLoopInstrumented` and `k_FISTA` FISTA iterations on `x` via
`rtoFistaStateInstrumented` per sweep, accumulating exact `ProjCounts`. -/
def alg2FistaChainInstrumented {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ) (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lamSeq δSeq : ℕ → ℝ) (mhStreams : ℕ → ℕ → ℝ × ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) × ProjCounts
  | 0 => (init, ProjCounts.zero)
  | k + 1 =>
    let (state_k, cnt_k) := alg2FistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init
      lamSeq δSeq mhStreams ξmSeq ξnSeq k
    let ((c_next, _), cnt_mh) := mhCorLoopInstrumented A b μ_c σ_c (lamSeq k) state_k.1
      state_k.2.1 (mhStreams k) k_Metro
    let ((x_next, _), cnt_fista) := rtoFistaStateInstrumented (A c_next) S_x b (lamSeq k)
      (δSeq k) (ξmSeq k) (ξnSeq k) (τ k) state_k.1 k_FISTA
    ((x_next, c_next, lamSeq k, δSeq k), ProjCounts.add cnt_k (ProjCounts.add cnt_mh cnt_fista))

@[simp, grind =] theorem alg2FistaChainInstrumented_zero {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    alg2FistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq mhStreams
      ξmSeq ξnSeq 0 = (init, ProjCounts.zero) := by rfl

@[simp, grind =] theorem alg2FistaChainInstrumented_succ {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg2FistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq mhStreams
        ξmSeq ξnSeq (k + 1) =
      let (state_k, cnt_k) := alg2FistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init
        lamSeq δSeq mhStreams ξmSeq ξnSeq k
      let ((c_next, _), cnt_mh) := mhCorLoopInstrumented A b μ_c σ_c (lamSeq k) state_k.1
        state_k.2.1 (mhStreams k) k_Metro
      let ((x_next, _), cnt_fista) := rtoFistaStateInstrumented (A c_next) S_x b (lamSeq k)
        (δSeq k) (ξmSeq k) (ξnSeq k) (τ k) state_k.1 k_FISTA
      ((x_next, c_next, lamSeq k, δSeq k),
        ProjCounts.add cnt_k (ProjCounts.add cnt_mh cnt_fista)) := by rfl

/-- Exact accumulated projection count of `alg2FistaChainInstrumented`: `k_Gibbs * (k_Metro +
k_FISTA)` forward projections and `k_Gibbs * k_FISTA` back projections. -/
@[simp, grind =] theorem alg2FistaChainInstrumented_snd {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k_Gibbs : ℕ) :
    (alg2FistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq mhStreams
      ξmSeq ξnSeq k_Gibbs).2 = ⟨k_Gibbs * (k_Metro + k_FISTA), k_Gibbs * k_FISTA⟩ := by
  induction k_Gibbs with
  | zero =>
    rw [alg2FistaChainInstrumented_zero, zero_mul, zero_mul]
    exact congrArg₂ ProjCounts.mk ProjCounts.zero_fwd ProjCounts.zero_back
  | succ k ih =>
    rw [alg2FistaChainInstrumented_succ]; dsimp only
    rw [ih, mhCorLoopInstrumented_snd, rtoFistaStateInstrumented_snd,
      ProjCounts.add_mk, ProjCounts.add_mk]
    congr 1 <;> ring

/-- Derived equivalent forward-projection cost of `alg2FistaChainInstrumented`: equals
`totalEquivalentForwardProjections k_Gibbs k_FISTA k_Metro`. -/
theorem equivForward_alg2FistaChainInstrumented {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k_Gibbs : ℕ) :
    (alg2FistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq mhStreams
        ξmSeq ξnSeq k_Gibbs).2.equivForward =
      totalEquivalentForwardProjections k_Gibbs k_FISTA k_Metro := by
  rw [alg2FistaChainInstrumented_snd, ProjCounts.equivForward_mk,
    totalEquivalentForwardProjections_apply]
  ring

/-- Functional equivalence between `alg2FistaChainInstrumented` and `alg2FistaChain` driven by the
instrumented MH sequence `cSeq`. -/
theorem alg2FistaChainInstrumented_fst_eq {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ) (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lamSeq δSeq : ℕ → ℝ) (mhStreams : ℕ → ℕ → ℝ × ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (alg2FistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq mhStreams
        ξmSeq ξnSeq k).1 =
      alg2FistaChain A S_x b k_FISTA τ init lamSeq δSeq
        (fun j ↦ (alg2FistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq
          mhStreams ξmSeq ξnSeq (j + 1)).1.2.1)
        ξmSeq ξnSeq k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [alg2FistaChainInstrumented_succ, alg2FistaChain_succ, alg2FistaStep_apply]
    dsimp only
    rw [rtoFistaStateInstrumented_fst_fst]
    refine Prod.ext ?_ rfl
    exact congr_arg
      (rtoFistaIter (A _) S_x b (lamSeq j) (δSeq j) (ξmSeq j) (ξnSeq j) (τ j) · k_FISTA)
      (congr_arg Prod.fst ih)

/-- Instrumented `k_Gibbs`-sweep recursion for nonnegativity-constrained Algorithm 2 (`main.tex`
Section 4.2, line 231 & line 237): runs `k_Metro` cached Metropolis–Hastings steps on `c` via
`mhCorLoopInstrumented` and `k_FISTA` projected FISTA iterations on `x` via
`nonnegRtoFistaStateInstrumented` per sweep, accumulating exact `ProjCounts`. -/
def alg2NonnegFistaChainInstrumented {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ) (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (lamSeq δSeq : ℕ → ℝ) (mhStreams : ℕ → ℕ → ℝ × ℝ)
    (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m)) (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) × ProjCounts
  | 0 => (init, ProjCounts.zero)
  | k + 1 =>
    let (state_k, cnt_k) := alg2NonnegFistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ
      init lamSeq δSeq mhStreams ξmSeq ξnSeq k
    let ((c_next, _), cnt_mh) := mhCorLoopInstrumented A b μ_c σ_c (lamSeq k) state_k.1
      state_k.2.1 (mhStreams k) k_Metro
    let ((x_next, _), cnt_fista) := nonnegRtoFistaStateInstrumented (A c_next) S_x b (lamSeq k)
      (δSeq k) (ξmSeq k) (ξnSeq k) (τ k) state_k.1 k_FISTA
    ((x_next, c_next, lamSeq k, δSeq k), ProjCounts.add cnt_k (ProjCounts.add cnt_mh cnt_fista))

@[simp, grind =] theorem alg2NonnegFistaChainInstrumented_zero {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    alg2NonnegFistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq
      mhStreams ξmSeq ξnSeq 0 = (init, ProjCounts.zero) := by rfl

@[simp, grind =] theorem alg2NonnegFistaChainInstrumented_succ {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg2NonnegFistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq
        mhStreams ξmSeq ξnSeq (k + 1) =
      let (state_k, cnt_k) := alg2NonnegFistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA
        τ init lamSeq δSeq mhStreams ξmSeq ξnSeq k
      let ((c_next, _), cnt_mh) := mhCorLoopInstrumented A b μ_c σ_c (lamSeq k) state_k.1
        state_k.2.1 (mhStreams k) k_Metro
      let ((x_next, _), cnt_fista) := nonnegRtoFistaStateInstrumented (A c_next) S_x b (lamSeq k)
        (δSeq k) (ξmSeq k) (ξnSeq k) (τ k) state_k.1 k_FISTA
      ((x_next, c_next, lamSeq k, δSeq k),
        ProjCounts.add cnt_k (ProjCounts.add cnt_mh cnt_fista)) := by rfl

/-- Exact accumulated projection count of `alg2NonnegFistaChainInstrumented`: `k_Gibbs * (k_Metro +
k_FISTA)` forward projections and `k_Gibbs * k_FISTA` back projections. -/
@[simp, grind =] theorem alg2NonnegFistaChainInstrumented_snd {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k_Gibbs : ℕ) :
    (alg2NonnegFistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq
      mhStreams ξmSeq ξnSeq k_Gibbs).2 = ⟨k_Gibbs * (k_Metro + k_FISTA), k_Gibbs * k_FISTA⟩ := by
  induction k_Gibbs with
  | zero =>
    rw [alg2NonnegFistaChainInstrumented_zero, zero_mul, zero_mul]
    exact congrArg₂ ProjCounts.mk ProjCounts.zero_fwd ProjCounts.zero_back
  | succ k ih =>
    rw [alg2NonnegFistaChainInstrumented_succ]; dsimp only
    rw [ih, mhCorLoopInstrumented_snd, nonnegRtoFistaStateInstrumented_snd,
      ProjCounts.add_mk, ProjCounts.add_mk]
    congr 1 <;> ring

/-- Derived equivalent forward-projection cost of `alg2NonnegFistaChainInstrumented`: equals
`totalEquivalentForwardProjections k_Gibbs k_FISTA k_Metro`. -/
theorem equivForward_alg2NonnegFistaChainInstrumented {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℕ → ℝ)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k_Gibbs : ℕ) :
    (alg2NonnegFistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq
        mhStreams ξmSeq ξnSeq k_Gibbs).2.equivForward =
      totalEquivalentForwardProjections k_Gibbs k_FISTA k_Metro := by
  rw [alg2NonnegFistaChainInstrumented_snd, ProjCounts.equivForward_mk,
    totalEquivalentForwardProjections_apply]
  ring

/-- Functional equivalence (`∀ k, 0 < τ k`) between `alg2NonnegFistaChainInstrumented` and
`alg2NonnegFistaChain` driven by the instrumented MH sequence `cSeq`. -/
theorem alg2NonnegFistaChainInstrumented_fst_eq {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (k_Metro k_FISTA : ℕ) {τ : ℕ → ℝ} (hτ : ∀ j, 0 < τ j)
    (init : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) (lamSeq δSeq : ℕ → ℝ)
    (mhStreams : ℕ → ℕ → ℝ × ℝ) (ξmSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (ξnSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (alg2NonnegFistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq δSeq
        mhStreams ξmSeq ξnSeq k).1 =
      alg2NonnegFistaChain A S_x b k_FISTA τ init lamSeq δSeq
        (fun j ↦ (alg2NonnegFistaChainInstrumented A S_x b μ_c σ_c k_Metro k_FISTA τ init lamSeq
          δSeq mhStreams ξmSeq ξnSeq (j + 1)).1.2.1)
        ξmSeq ξnSeq k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [alg2NonnegFistaChainInstrumented_succ, alg2NonnegFistaChain_succ,
      alg2NonnegFistaStep_apply]
    dsimp only
    rw [nonnegRtoFistaStateInstrumented_fst_fst _ _ _ _ _ _ _ (hτ j)]
    refine Prod.ext ?_ rfl
    exact congr_arg
      (nonnegRtoFistaIter (A _) S_x b (lamSeq j) (δSeq j) (ξmSeq j) (ξnSeq j) (τ j) · k_FISTA)
      (congr_arg Prod.fst ih)

/-- Post-burn-in posterior sample mean `(k_kept : ℝ)⁻¹ • ∑ i ∈ range k_kept, chain (k_burn + 1 + i)`
over `k_kept` retained samples after `k_burn` burn-in samples. -/
def postBurnInMean {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (chain : ℕ → E) (k_burn k_kept : ℕ) : E :=
  ((k_kept : ℝ)⁻¹) • ∑ i ∈ Finset.range k_kept, chain (k_burn + 1 + i)
theorem postBurnInMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (chain : ℕ → E) (k_burn k_kept : ℕ) :
    postBurnInMean chain k_burn k_kept =
      ((k_kept : ℝ)⁻¹) • ∑ i ∈ Finset.range k_kept, chain (k_burn + 1 + i) := by rfl
@[simp, grind =] theorem postBurnInMean_zero_kept {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (chain : ℕ → E) (k_burn : ℕ) : postBurnInMean chain k_burn 0 = 0 := by simp [postBurnInMean_def]
@[simp, grind =] theorem postBurnInMean_one_kept {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (chain : ℕ → E) (k_burn : ℕ) : postBurnInMean chain k_burn 1 = chain (k_burn + 1) := by
  simp [postBurnInMean_def]

/-- Convex-set preservation under `postBurnInMean` for `0 < k_kept`. -/
theorem postBurnInMean_mem_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {chain : ℕ → E} {k_burn k_kept : ℕ} (hk : 0 < k_kept)
    (hmem : ∀ i < k_kept, chain (k_burn + 1 + i) ∈ S) :
    postBurnInMean chain k_burn k_kept ∈ S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero => rw [postBurnInMean_one_kept]; exact hmem 0 zero_lt_one
  | succ m ih =>
    have ih_mem := ih (Nat.succ_pos m) fun i hi ↦ hmem i (Nat.lt_succ_of_lt hi)
    have hlast := hmem (m + 1) (Nat.lt_succ_self (m + 1))
    set a : ℝ := ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)
    set b : ℝ := 1 / ((m + 2 : ℕ) : ℝ)
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hab : a + b = 1 := by simp only [a, b]; field_simp [hm2.ne']; push_cast; ring
    have hcomb := hS ih_mem hlast (div_nonneg hm1.le hm2.le) (div_nonneg zero_le_one hm2.le) hab
    have heq : a • postBurnInMean chain k_burn (m + 1) + b • chain (k_burn + 1 + (m + 1)) =
        postBurnInMean chain k_burn (m + 2) := by
      rw [postBurnInMean_def, postBurnInMean_def (k_kept := m + 2),
        Finset.sum_range_succ _ (m + 1), smul_add, smul_smul]
      congr 1
      · congr 1; simp only [a]; field_simp [hm1.ne', hm2.ne']
      · simp only [b, one_div]
    rwa [heq] at hcomb

/-- Nonnegativity preservation of `postBurnInMean` on `ctNonnegOrthant n` for `0 < k_kept`. -/
theorem postBurnInMean_mem_ctNonnegOrthant {n : ℕ} {xChain : ℕ → EuclideanSpace ℝ (Fin n)}
    {k_burn k_kept : ℕ} (hk : 0 < k_kept)
    (hmem : ∀ i < k_kept, xChain (k_burn + 1 + i) ∈ ctNonnegOrthant n) :
    postBurnInMean xChain k_burn k_kept ∈ ctNonnegOrthant n :=
  postBurnInMean_mem_of_convex (convex_ctNonnegOrthant n) hk hmem

/-- Strict positivity of `postBurnInMean` on positive real chains when `0 < k_kept`. -/
theorem postBurnInMean_pos {chain : ℕ → ℝ} {k_burn k_kept : ℕ} (hk : 0 < k_kept)
    (hpos : ∀ i < k_kept, 0 < chain (k_burn + 1 + i)) :
    0 < postBurnInMean chain k_burn k_kept :=
  postBurnInMean_mem_of_convex (convex_Ioi (0 : ℝ)) hk hpos

/-- Post-burn-in empirical Tikhonov regularization parameter
`α := postBurnInMean deltaChain k_burn k_kept / postBurnInMean lamChain k_burn k_kept`. -/
def postBurnInAlpha (lamChain deltaChain : ℕ → ℝ) (k_burn k_kept : ℕ) : ℝ :=
  postBurnInMean deltaChain k_burn k_kept / postBurnInMean lamChain k_burn k_kept
theorem postBurnInAlpha_def (lamChain deltaChain : ℕ → ℝ) (k_burn k_kept : ℕ) :
    postBurnInAlpha lamChain deltaChain k_burn k_kept =
      postBurnInMean deltaChain k_burn k_kept / postBurnInMean lamChain k_burn k_kept := by rfl
@[simp, grind =]
theorem postBurnInAlpha_apply (lamChain deltaChain : ℕ → ℝ) (k_burn k_kept : ℕ) :
    postBurnInAlpha lamChain deltaChain k_burn k_kept =
      postBurnInMean deltaChain k_burn k_kept / postBurnInMean lamChain k_burn k_kept := by rfl

/-- For `0 < k_kept`, `postBurnInAlpha` simplifies to the ratio of post-burn-in sums. -/
theorem postBurnInAlpha_eq_sum_div_sum (lamChain deltaChain : ℕ → ℝ) (k_burn : ℕ)
    {k_kept : ℕ} (hk : 0 < k_kept) :
    postBurnInAlpha lamChain deltaChain k_burn k_kept =
      (∑ i ∈ Finset.range k_kept, deltaChain (k_burn + 1 + i)) /
        (∑ i ∈ Finset.range k_kept, lamChain (k_burn + 1 + i)) := by
  have hk_inv : ((k_kept : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')
  rw [postBurnInAlpha_apply, postBurnInMean_def, postBurnInMean_def, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hk_inv]

/-- Strict positivity `0 < postBurnInAlpha lamChain deltaChain k_burn k_kept` for `0 < k_kept`
whenever all retained `λ` and `δ` samples are strictly positive. -/
theorem postBurnInAlpha_pos {lamChain deltaChain : ℕ → ℝ} {k_burn k_kept : ℕ} (hk : 0 < k_kept)
    (hlam : ∀ i < k_kept, 0 < lamChain (k_burn + 1 + i))
    (hδ : ∀ i < k_kept, 0 < deltaChain (k_burn + 1 + i)) :
    0 < postBurnInAlpha lamChain deltaChain k_burn k_kept :=
  div_pos (postBurnInMean_pos hk hδ) (postBurnInMean_pos hk hlam)

/-- Post-burn-in MAP comparator theorem: for `0 < k_kept` and positive retained `(lamChain,
deltaChain)`, `tikhonovReconMinimizer (A c_est) b (postBurnInAlpha ...)` uniquely maximizes the
conditional Gaussian posterior density on `ctNonnegOrthant n` at the post-burn-in means. -/
theorem eq_tikhonovReconMinimizer_postBurnInAlpha_iff {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c_est : ℝ)
    {lamChain deltaChain : ℕ → ℝ} {k_burn k_kept : ℕ} (hk : 0 < k_kept)
    (hlam : ∀ i < k_kept, 0 < lamChain (k_burn + 1 + i))
    (hδ : ∀ i < k_kept, 0 < deltaChain (k_burn + 1 + i)) (x : EuclideanSpace ℝ (Fin n)) :
    x = tikhonovReconMinimizer (A c_est) b (postBurnInAlpha lamChain deltaChain k_burn k_kept) ↔
      x ∈ ctNonnegOrthant n ∧
        IsMaxOn (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal
            (xCondMean A 1 b c_est
              (postBurnInMean lamChain k_burn k_kept) (postBurnInMean deltaChain k_burn k_kept))
            (xCondCov A 1 c_est
              (postBurnInMean lamChain k_burn k_kept) (postBurnInMean deltaChain k_burn k_kept)) y)
          (ctNonnegOrthant n) x := by
  rw [postBurnInAlpha_apply]
  exact eq_tikhonovReconMinimizer_iff_isMaxOn_xCondPDF A b c_est
    (postBurnInMean_pos hk hlam) (postBurnInMean_pos hk hδ) x

end ProjectionComplexityAndPostBurnIn

/-! ### 5. End-to-End Intended-Domain SparseBeads Fan-Beam CT Benchmark -/

section SparseBeadsFanBeamBenchmark

/-- Concrete `2 × 2` misaligned fan-beam Radon forward operator `A_SB(c)` built from the SparseBeads
geometry (`R_src = 122`, `R_det = 1400`), off-axis Gaussian centers `(-1, 0)` and `(1, 0)`, and
off-midline fan-beam rays `(0, -1)` and `(π / 2, 1)`. -/
def sparseBeadsFanBeamMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fanBeamGaussianMatrix 122 1400 (fun _ : Fin 2 ↦ (1 : ℝ))
    ![((-1 : ℝ), (0 : ℝ)), (1, 0)] ![((0 : ℝ), (-1 : ℝ)), (Real.pi / 2, 1)] c
theorem sparseBeadsFanBeamMatrix_def :
    sparseBeadsFanBeamMatrix =
      fanBeamGaussianMatrix 122 1400 (fun _ : Fin 2 ↦ (1 : ℝ))
        ![((-1 : ℝ), (0 : ℝ)), (1, 0)] ![((0 : ℝ), (-1 : ℝ)), (Real.pi / 2, 1)] := by rfl
@[simp, grind =] theorem sparseBeadsFanBeamMatrix_apply (c : ℝ) (i j : Fin 2) :
    sparseBeadsFanBeamMatrix c i j =
      fanBeamGaussianMatrix 122 1400 (fun _ : Fin 2 ↦ (1 : ℝ))
        ![((-1 : ℝ), (0 : ℝ)), (1, 0)] ![((0 : ℝ), (-1 : ℝ)), (Real.pi / 2, 1)] c i j := by rfl

open scoped Matrix.Norms.Elementwise in
/-- Real-analyticity (`ContDiff ℝ ⊤`, hence `C^∞` smoothness) of
`c ↦ sparseBeadsFanBeamMatrix c`. -/
theorem contDiff_sparseBeadsFanBeamMatrix : ContDiff ℝ ⊤ sparseBeadsFanBeamMatrix := by
  rw [sparseBeadsFanBeamMatrix_def]; exact contDiff_fanBeamGaussianMatrix 122 1400 _ _ _

/-- Borel measurability of `c ↦ sparseBeadsFanBeamMatrix c`. -/
theorem measurable_sparseBeadsFanBeamMatrix : Measurable sparseBeadsFanBeamMatrix := by
  rw [sparseBeadsFanBeamMatrix_def]; exact measurable_fanBeamGaussianMatrix 122 1400 _ _ _

/-- Strict nonlinearity (non-affinity) of `c ↦ sparseBeadsFanBeamMatrix c`: no matrices `M₀, M₁`
satisfy `sparseBeadsFanBeamMatrix c = M₀ + c • M₁` for all `c : ℝ`. -/
theorem not_affine_sparseBeadsFanBeamMatrix :
    ¬ ∃ M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ, ∀ c : ℝ,
      sparseBeadsFanBeamMatrix c = M₀ + c • M₁ := by
  rintro ⟨M₀, M₁, hM⟩
  have hpos_entry : ∀ c : ℝ, 0 < sparseBeadsFanBeamMatrix c 0 0 := fun c ↦ by
    rw [sparseBeadsFanBeamMatrix_apply]
    exact fanBeamGaussianMatrix_pos 122 1400 (fun _ ↦ zero_lt_one) _ _ c 0 0
  have hM₁_zero : M₁ 0 0 = 0 := by
    by_contra hne
    let c_bad : ℝ := -(M₀ 0 0 + 1) / M₁ 0 0
    have hval := congr_fun (congr_fun (hM c_bad) 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hval
    have hneg : M₀ 0 0 + c_bad * M₁ 0 0 = -1 := by simp only [c_bad]; field_simp [hne]; ring
    linarith [hpos_entry c_bad]
  have hconst : ∀ c : ℝ, sparseBeadsFanBeamMatrix c 0 0 = M₀ 0 0 := fun c ↦ by
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hM₁_zero] using
      congr_fun (congr_fun (hM c) 0) 0
  let s₀ : ℝ := -Real.cos (fanBeamNormalAngle 122 1400 0 (-1)) +
    0 * Real.sin (fanBeamNormalAngle 122 1400 0 (-1))
  let D : ℝ := Real.sqrt ((-1 : ℝ) ^ 2 + (122 + 1400 : ℝ) ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let c₁ : ℝ := ((-1 : ℝ) * 122 - D * s₀) / (122 + 1400)
  have heval : ∀ c : ℝ, sparseBeadsFanBeamMatrix c 0 0 =
      Real.sqrt Real.pi * Real.exp (-(fanBeamSignedOffset 122 1400 c (-1) - s₀) ^ 2) := fun c ↦ by
    rw [sparseBeadsFanBeamMatrix_apply, fanBeamGaussianMatrix_apply,
      fanBeamXRayTransform_shiftedPlanarGaussian 122 1400 c zero_lt_one]
    simp only [Matrix.cons_val_zero, div_one, neg_one_mul]; rfl
  have hc₁_off : fanBeamSignedOffset 122 1400 c₁ (-1) - s₀ = 0 := by
    rw [fanBeamSignedOffset_apply]
    change ((-1 : ℝ) * 122 - c₁ * (122 + 1400)) / D - s₀ = 0
    simp only [c₁]; field_simp [hD_pos.ne']; ring
  have hc₂_off : fanBeamSignedOffset 122 1400 (c₁ + 1) (-1) - s₀ = -(1522 / D) := by
    rw [fanBeamSignedOffset_apply]
    change ((-1 : ℝ) * 122 - (c₁ + 1) * (122 + 1400)) / D - s₀ = -(1522 / D)
    simp only [c₁]; field_simp [hD_pos.ne']; ring
  have h12 : sparseBeadsFanBeamMatrix (c₁ + 1) 0 0 = sparseBeadsFanBeamMatrix c₁ 0 0 := by
    rw [hconst (c₁ + 1), hconst c₁]
  rw [heval (c₁ + 1), heval c₁, hc₁_off, hc₂_off, zero_pow two_ne_zero, neg_zero] at h12
  have hexp_eq := mul_left_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne' h12
  have hsq_pos : 0 < (-(1522 / D)) ^ 2 :=
    sq_pos_of_ne_zero (neg_ne_zero.mpr (div_pos (by norm_num : (0 : ℝ) < 1522) hD_pos).ne')
  exact (Real.exp_lt_exp.mpr (neg_lt_zero.mpr hsq_pos)).ne hexp_eq

open scoped Matrix.Norms.Elementwise in
/-- **End-to-end SparseBeads 2D fan-beam Bayesian CT benchmark**: for the physical SparseBeads
geometry (`R_src = 122`, `R_det = 1400`) and hyperprior parameters (`S_x = 1`, `μ_c = 0`,
`σ_c = 20`, `α_lam = 1`, `β_lam = 10⁻⁴`, `α_δ = 1`, `β_δ = 10⁻⁴`) and every sinogram
`b : EuclideanSpace ℝ (Fin 2)`:
1. `sparseBeadsFanBeamMatrix` is real-analytic (`ContDiff ℝ ⊤`, hence `C^∞` smooth) and strictly
   non-affine in `c`, with exact midline incidence `fanBeamSignedOffset 122 1400 c 0 = 0 ↔ c = 0`;
2. `posteriorPartitionZ > 0` and `posteriorMeasure` is a valid probability measure;
3. for every `c : ℝ` and `0 < lam`, `0 < δ`, Bardsley's unconstrained RTO pushforward equals
   `xCondMeasure`, `nonnegRtoMeasure` concentrates mass `1` on `ctNonnegOrthant 2`, warm-started
   FISTA converges to `rtoSol` and `nonnegRtoSol` as `k → ∞`, and
   `tikhonovReconMinimizer (sparseBeadsFanBeamMatrix c) b (δ / lam)` is the unique maximizer of
   the conditional Gaussian posterior density on `ctNonnegOrthant 2`. -/
theorem sparseBeads_fanBeam_bayesian_benchmark (b : EuclideanSpace ℝ (Fin 2)) :
    (ContDiff ℝ ⊤ sparseBeadsFanBeamMatrix ∧
      (¬ ∃ M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ, ∀ c : ℝ, sparseBeadsFanBeamMatrix c = M₀ + c • M₁) ∧
      ∀ c : ℝ, fanBeamSignedOffset 122 1400 c 0 = 0 ↔ c = 0) ∧
    (0 < posteriorPartitionZ sparseBeadsFanBeamMatrix 1 b 0 20 1 ((10 : ℝ)⁻¹ ^ 4)
        1 ((10 : ℝ)⁻¹ ^ 4) ∧
      IsProbabilityMeasure (posteriorMeasure sparseBeadsFanBeamMatrix 1 b 0 20 1 ((10 : ℝ)⁻¹ ^ 4)
        1 ((10 : ℝ)⁻¹ ^ 4))) ∧
    (∀ c : ℝ, ∀ {lam δ : ℝ}, 0 < lam → 0 < δ →
      (((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
        (fun ξ ↦ rtoSol (sparseBeadsFanBeamMatrix c) 1 b lam δ ξ.1 ξ.2) =
        xCondMeasure sparseBeadsFanBeamMatrix 1 b c lam δ) ∧
      nonnegRtoMeasure (sparseBeadsFanBeamMatrix c) 1 b lam δ (ctNonnegOrthant 2) = 1 ∧
      (∀ {τ : ℝ}, 0 < τ → τ * rtoGradLip (sparseBeadsFanBeamMatrix c) 1 lam δ ≤ 1 →
        ∀ (x₀ ξ_m ξ_n : EuclideanSpace ℝ (Fin 2)),
          Tendsto (fun k ↦ rtoFistaIter (sparseBeadsFanBeamMatrix c) 1 b lam δ ξ_m ξ_n τ x₀ k)
            atTop (𝓝 (rtoSol (sparseBeadsFanBeamMatrix c) 1 b lam δ ξ_m ξ_n)) ∧
          Tendsto
            (fun k ↦ nonnegRtoFistaIter (sparseBeadsFanBeamMatrix c) 1 b lam δ ξ_m ξ_n τ x₀ k)
            atTop (𝓝 (nonnegRtoSol (sparseBeadsFanBeamMatrix c) 1 b lam δ ξ_m ξ_n))) ∧
      (tikhonovReconMinimizer (sparseBeadsFanBeamMatrix c) b (δ / lam) ∈ ctNonnegOrthant 2 ∧
        IsMaxOn (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal
            (xCondMean sparseBeadsFanBeamMatrix 1 b c lam δ)
            (xCondCov sparseBeadsFanBeamMatrix 1 c lam δ) x)
          (ctNonnegOrthant 2) (tikhonovReconMinimizer (sparseBeadsFanBeamMatrix c) b (δ / lam)) ∧
        ∀ y ∈ ctNonnegOrthant 2,
          IsMaxOn (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal
              (xCondMean sparseBeadsFanBeamMatrix 1 b c lam δ)
              (xCondCov sparseBeadsFanBeamMatrix 1 c lam δ) x) (ctNonnegOrthant 2) y →
          y = tikhonovReconMinimizer (sparseBeadsFanBeamMatrix c) b (δ / lam))) := by
  refine ⟨⟨contDiff_sparseBeadsFanBeamMatrix, not_affine_sparseBeadsFanBeamMatrix,
      fun c ↦ fanBeamSignedOffset_zero_eq_zero_iff (by norm_num) (by norm_num) c⟩,
    ⟨posteriorPartitionZ_pos measurable_sparseBeadsFanBeamMatrix Matrix.PosDef.one b 0
        (by norm_num) zero_lt_one (by positivity) zero_lt_one (by positivity),
      isProbabilityMeasure_posteriorMeasure measurable_sparseBeadsFanBeamMatrix Matrix.PosDef.one
        b 0 (by norm_num) zero_lt_one (by positivity) zero_lt_one (by positivity)⟩,
    fun c {lam δ} hlam hδ ↦
      ⟨map_rtoSol_eq_xCondMeasure sparseBeadsFanBeamMatrix Matrix.PosDef.one b c hlam hδ,
        nonnegRtoMeasure_ctNonnegOrthant (sparseBeadsFanBeamMatrix c) 1 b lam δ,
        fun {τ} hτ hτ_le x₀ ξ_m ξ_n ↦
          ⟨tendsto_rtoFistaIter (sparseBeadsFanBeamMatrix c) Matrix.PosDef.one b hlam hδ
              ξ_m ξ_n hτ hτ_le x₀,
            tendsto_nonnegRtoFistaIter (sparseBeadsFanBeamMatrix c) Matrix.PosDef.one b hlam hδ
              ξ_m ξ_n hτ hτ_le x₀⟩,
        tikhonovReconMinimizer_is_unique_nonneg_map sparseBeadsFanBeamMatrix b c hlam hδ⟩⟩

end SparseBeadsFanBeamBenchmark

end Papers.arxiv_2203_01045
