module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Abdullah Naeem, Miroslav Pajic,
   "Transportation-Inequalities, Lyapunov Stability and Sampling for Dynamical Systems on
   Continuous State Space", arXiv:2205.12448 (v1), https://arxiv.org/abs/2205.12448. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MarkovContraction
public import PaperLib.InformationTheory.KullbackLeibler.MarkovTensorization
public import PaperLib.InformationTheory.KullbackLeibler.Talagrand
public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Stable Linear Dynamical Systems: Transportation–Entropy and Concentration

This module formalizes the discrete-time linear dynamical system (LDS) concentration theory
with isotropic Gaussian innovations `ε_t ~ N(0, I_n)` on `EuclideanSpace ℝ (Fin n)`, including:

1. **LDS transition kernel and Gelfand stability remark**:
   `ldsKernel A` models `y_{t+1} = A y_t + ε_t` with `ε_t ~ stdGaussian (EuclideanSpace ℝ (Fin n))`
   and identifies `ldsKernel A x` with `multivariateGaussian (Matrix.toEuclideanCLM A x) 1`.
   Gelfand's formula yields `‖A ^ k‖ ≤ M * ρ ^ k` whenever `ρ(A) < ρ`.
2. **Uniform transportation–entropy and exact Wasserstein contractivity**:
   every one-step transition law `ldsKernel A x` satisfies `HasQuadraticTransportEntropy · 1`
   (`T₂(1)`) and hence `HasTransportEntropy · 1` (`T₁(1)`). Moreover, for every `1 ≤ p`,
   `TauCeti.wassersteinEDist p (ldsKernel A x) (ldsKernel A y) = edist (A x) (A y)`, giving both
   `W₁ ≤ W₂ = ‖Ax - Ay‖ₑ ≤ ‖A‖₊ * d(x, y)`.
3. **Trajectory `T₁` tensorization and correlation decay**:
   pushing `markovChainLaw (Measure.dirac x) (ldsKernel A)` onto `(y_1, ..., y_N)` in
   `PiLp 1 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))` satisfies `HasTransportEntropy` with
   constant `dgwSubgaussianConst 1 ‖A‖₊ N ≤ N / (1 - ‖A‖) ^ 2` when `‖A‖ < 1`, and Lipschitz
   observables enjoy exponential covariance decay `|cov(f(Y_n), g(Y_{n+k}))| ≤ ... * ‖A‖ ^ k`.
4. **Stationary Gaussian law, Lyapunov series, and uniqueness**:
   for `‖A‖ < 1`, `ldsStationaryCov A := ∑' k : ℕ, A ^ k * (Aᵀ) ^ k` is symmetric and positive
   definite, solves the discrete Lyapunov equation `S_π = 1 + A * S_π * Aᵀ`, and defines the
   unique invariant probability measure `ldsInvariantMeasure A = multivariateGaussian 0 S_π`.
5. **Empirical-average concentration inequalities**:
   for `‖A‖ < 1`, any `ldsKernel A`-invariant probability measure `ν_π`, `0 < N`, `0 ≤ ε`, and any
   `1`-Lipschitz observable `r` (in particular `r(y) = ‖y‖`), the empirical average along
   `(y_1, ..., y_N)` concentrates exponentially around both its expectation and `⟨r⟩_{ν_π}` with
   rate `2 * exp (-N * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2)`.
6. **Concrete non-degenerate 2D witness**:
   the non-symmetric upper-triangular matrix `ldsWitnessMatrix` on `ℝ²` satisfies
   `0 < ‖ldsWitnessMatrix‖ ≤ 3 / 4 < 1` and instantiates both invariant-law uniqueness and the
   empirical-average concentration inequality.

## Main declarations

* `Papers.arxiv_2205_12448.ldsKernel`,
  `Papers.arxiv_2205_12448.ldsKernel_eq_multivariateGaussian`,
  `Papers.arxiv_2205_12448.norm_pow_le_mul_pow_of_spectralRadius_lt`.
* `Papers.arxiv_2205_12448.hasQuadraticTransportEntropy_ldsKernel`,
  `Papers.arxiv_2205_12448.hasTransportEntropy_ldsKernel`,
  `Papers.arxiv_2205_12448.wassersteinEDist_ldsKernel_eq`,
  `Papers.arxiv_2205_12448.wassersteinEDist_two_ldsKernel_eq`,
  `Papers.arxiv_2205_12448.wassersteinEDist_one_ldsKernel_le`.
* `Papers.arxiv_2205_12448.ldsKernel_prefix_hasTransportEntropy`,
  `Papers.arxiv_2205_12448.ldsKernel_prefix_hasTransportEntropy_uniform`,
  `Papers.arxiv_2205_12448.ldsKernel_abs_covariance_le`.
* `Papers.arxiv_2205_12448.ldsStationaryCov`,
  `Papers.arxiv_2205_12448.ldsStationaryCov_eq_one_add`,
  `Papers.arxiv_2205_12448.ldsStationaryCov_posDef`,
  `Papers.arxiv_2205_12448.ldsInvariantMeasure`,
  `Papers.arxiv_2205_12448.ldsKernel_invariant_ldsInvariantMeasure`,
  `Papers.arxiv_2205_12448.existsUnique_invariant_ldsKernel`.
* `Papers.arxiv_2205_12448.ldsKernel_lipschitz_empirical_average_deviation`,
  `Papers.arxiv_2205_12448.ldsKernel_norm_empirical_average_deviation_le_centered`,
  `Papers.arxiv_2205_12448.ldsKernel_norm_empirical_average_centered_deviation`,
  `Papers.arxiv_2205_12448.ldsKernel_norm_empirical_average_deviation`,
  `Papers.arxiv_2205_12448.ldsKernel_norm_empirical_average_deviation_stationary`.
* `Papers.arxiv_2205_12448.ldsWitnessMatrix`,
  `Papers.arxiv_2205_12448.norm_ldsWitnessMatrix_lt_one`,
  `Papers.arxiv_2205_12448.ldsWitness_norm_empirical_average_deviation`.

## Source correspondence

* `l4dc2023-sample.tex` (`arXiv:2205.12448v1`), Section 2.4:
  - `\label{eq:LDS}`: `ldsKernel`, `ldsKernel_eq_multivariateGaussian`,
    `norm_pow_le_mul_pow_of_spectralRadius_lt`.
  - Uniform `T₁(1)` and exact Wasserstein contractivity:
    `hasQuadraticTransportEntropy_ldsKernel`, `hasTransportEntropy_ldsKernel`,
    `wassersteinEDist_ldsKernel_eq`, `wassersteinEDist_two_ldsKernel_eq`,
    `wassersteinEDist_one_ldsKernel_le_two`, `wassersteinEDist_one_ldsKernel_le`.
  - Trajectory `T₁` and invariant law: `ldsKernel_prefix_hasTransportEntropy_uniform`,
    `ldsInvariantMeasure`, `ldsKernel_invariant_ldsInvariantMeasure`,
    `existsUnique_invariant_ldsKernel`.
  - `\label{eq:ldsconc}`: `ldsKernel_norm_empirical_average_deviation_le_centered`,
    `ldsKernel_norm_empirical_average_centered_deviation`,
    `ldsKernel_norm_empirical_average_deviation`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2205_12448

/-! ### 1. Linear dynamical system kernel and Gelfand stability bound -/

section KernelAndStability

/-- Transition kernel of the discrete-time linear dynamical system `y_{t+1} = A y_t + ε_t` on
`EuclideanSpace ℝ (Fin n)` with i.i.d. standard Gaussian innovations `ε_t ~ N(0, I_n)`. -/
@[expose] noncomputable def ldsKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun x := (stdGaussian (EuclideanSpace ℝ (Fin n))).map
    (fun ε ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A x + ε)
  measurable' := by
    rw [Measure.measurable_measure]
    intro s hs
    simp_rw [Measure.map_apply
      (by fun_prop : Measurable fun ε ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A _ + ε) hs]
    let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {p | Matrix.toEuclideanCLM (𝕜 := ℝ) A p.1 + p.2 ∈ s}
    exact measurable_measure_prodMk_left (s := S) (hs.preimage (by fun_prop))

/-- Pointwise evaluation of `ldsKernel A`. -/
@[simp] theorem ldsKernel_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ldsKernel A x =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun ε ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A x + ε) := rfl

/-- Identification of `ldsKernel A x` as the multivariate Gaussian law
`multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) 1`. -/
theorem ldsKernel_eq_multivariateGaussian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ldsKernel A x = multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) 1 := by
  simp [ldsKernel_apply, multivariateGaussian]

/-- `ldsKernel A` is a Markov kernel on `EuclideanSpace ℝ (Fin n)`. -/
instance instIsMarkovKernelLdsKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsMarkovKernel (ldsKernel A) :=
  ⟨fun x ↦ by rw [ldsKernel_eq_multivariateGaussian]; infer_instance⟩

private lemma norm_le_norm_map_ofReal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ ‖M.map Complex.ofReal‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i ↦ (x i : ℂ)
  have hz_norm : ‖z‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [z, EuclideanSpace.norm_sq_eq]
  have hMz_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M.map Complex.ofReal) z‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Matrix.map_apply, z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : (∑ j : Fin n, (M i j : ℂ) * (x j : ℂ)) =
        ((∑ j : Fin n, M i j * x j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, Complex.norm_real]
  rw [← hMz_norm, ← hz_norm]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (M.map Complex.ofReal)).le_opNorm z

private lemma completeSpace_matrix_l2op (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    CompleteSpace (Matrix (Fin n) (Fin n) 𝕜) := by
  let _ : FiniteDimensional 𝕜 (Matrix (Fin n) (Fin n) 𝕜) :=
    (Matrix.toEuclideanLin (n := Fin n) (m := Fin n) (𝕜 := 𝕜)).symm.finiteDimensional
  exact FiniteDimensional.completeSpace 𝕜 (Matrix (Fin n) (Fin n) 𝕜)

/-- **Gelfand spectral-radius decay bound**: if the complex spectral radius of `A` is strictly less
than `ρ` (`spectralRadius ℂ (A.map Complex.ofReal) < ρ`), then there exists `M > 0` such that
`‖A ^ k‖ ≤ M * ρ ^ k` for all `k : ℕ`. -/
theorem norm_pow_le_mul_pow_of_spectralRadius_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {ρ : ℝ} (hρ : spectralRadius ℂ (A.map Complex.ofReal) < ENNReal.ofReal ρ) :
    ∃ M > 0, ∀ k : ℕ, ‖A ^ k‖ ≤ M * ρ ^ k := by
  let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := completeSpace_matrix_l2op ℂ n
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have hρ_pos : 0 < ρ := by
    by_contra hle
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hρ
    exact (not_lt_zero hρ).elim
  have hgelf : gelfandRadius Ac < ρ := by
    have hsp : ENNReal.ofReal (gelfandRadius Ac) < ENNReal.ofReal ρ := by
      simpa [Ac, spectrum.spectralRadius_eq_gelfandRadius] using hρ
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hsp
  obtain ⟨M, hM, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Ac hgelf
  refine ⟨M, hM, fun k ↦ ?_⟩
  have hpow : Ac ^ k = (A ^ k).map Complex.ofReal := by
    change ((algebraMap ℝ ℂ).mapMatrix A) ^ k = (algebraMap ℝ ℂ).mapMatrix (A ^ k)
    exact (map_pow (algebraMap ℝ ℂ).mapMatrix A k).symm
  exact (norm_le_norm_map_ofReal (A ^ k)).trans (hpow ▸ hbound k)

end KernelAndStability

/-! ### 2. One-step `T₂(1)`, `T₁(1)`, and exact Wasserstein shift contractivity -/

section OneStepTransportAndContractivity

/-- Every one-step LDS transition law `ldsKernel A x` satisfies Talagrand's quadratic
transportation–entropy inequality `HasQuadraticTransportEntropy (ldsKernel A x) 1` (`T₂(1)`). -/
theorem hasQuadraticTransportEntropy_ldsKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    InformationTheory.HasQuadraticTransportEntropy (ldsKernel A x) 1 := by
  have hstd := InformationTheory.hasQuadraticTransportEntropy_stdGaussian
    (EuclideanSpace ℝ (Fin n))
  have hiso : Isometry (fun ε : EuclideanSpace ℝ (Fin n) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) A x + ε) :=
    isometry_add_left (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)
  have hmap := hstd.map measurable_edist (by fun_prop) hiso.lipschitzWith
  simpa [ldsKernel_apply] using hmap

/-- Every one-step LDS transition law `ldsKernel A x` satisfies Marton's `L¹`
transportation–entropy inequality `HasTransportEntropy (ldsKernel A x) 1` (`T₁(1)`). -/
theorem hasTransportEntropy_ldsKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    InformationTheory.HasTransportEntropy (ldsKernel A x) 1 :=
  (hasQuadraticTransportEntropy_ldsKernel A x).hasTransportEntropy

/-- **Exact `p`-Wasserstein identity for LDS transition laws**: for every `1 ≤ p` and all
`x, y : EuclideanSpace ℝ (Fin n)`,
`TauCeti.wassersteinEDist p (ldsKernel A x) (ldsKernel A y) = edist (A x) (A y)`. -/
theorem wassersteinEDist_ldsKernel_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist p (ldsKernel A x) (ldsKernel A y) =
      edist (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) (Matrix.toEuclideanCLM (𝕜 := ℝ) A y) := by
  let a : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A y - Matrix.toEuclideanCLM (𝕜 := ℝ) A x
  have hshift : ldsKernel A y = (ldsKernel A x).map (· + a) := by
    rw [ldsKernel_apply, ldsKernel_apply,
      Measure.map_map (measurable_add_const a) (measurable_const_add _)]
    congr 1; funext ε; simp only [Function.comp_apply, a]; abel
  rw [hshift, TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist hp (ldsKernel A x) a,
    edist_comm, eDist_eq_eNorm_sub]

/-- Exact `2`-Wasserstein distance between two LDS transition laws:
`W₂(ldsKernel A x, ldsKernel A y) = ‖Ax - Ay‖ₑ`. -/
theorem wassersteinEDist_two_ldsKernel_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist 2 (ldsKernel A x) (ldsKernel A y) =
      edist (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) (Matrix.toEuclideanCLM (𝕜 := ℝ) A y) :=
  wassersteinEDist_ldsKernel_eq A one_le_two x y

/-- `2`-Wasserstein Lipschitz contraction for LDS transition laws:
`W₂(ldsKernel A x, ldsKernel A y) ≤ ‖A‖₊ * edist x y`. -/
theorem wassersteinEDist_two_ldsKernel_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist 2 (ldsKernel A x) (ldsKernel A y) ≤ (‖A‖₊ : ℝ≥0∞) * edist x y := by
  rw [wassersteinEDist_two_ldsKernel_eq A x y, Matrix.cstar_nnNorm_def A]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lipschitzWith.edist_le_mul x y

/-- Jensen comparison `W₁ ≤ W₂` for LDS transition laws. -/
theorem wassersteinEDist_one_ldsKernel_le_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist 1 (ldsKernel A x) (ldsKernel A y) ≤
      TauCeti.wassersteinEDist 2 (ldsKernel A x) (ldsKernel A y) :=
  TauCeti.wassersteinEDist_mono_exponent one_le_two (ldsKernel A x) (ldsKernel A y)

/-- Exact `1`-Wasserstein distance between two LDS transition laws:
`W₁(ldsKernel A x, ldsKernel A y) = ‖Ax - Ay‖ₑ`. -/
theorem wassersteinEDist_one_ldsKernel_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist 1 (ldsKernel A x) (ldsKernel A y) =
      edist (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) (Matrix.toEuclideanCLM (𝕜 := ℝ) A y) :=
  wassersteinEDist_ldsKernel_eq A le_rfl x y

/-- `1`-Wasserstein Lipschitz contraction for LDS transition laws:
`W₁(ldsKernel A x, ldsKernel A y) ≤ ‖A‖₊ * edist x y`. -/
theorem wassersteinEDist_one_ldsKernel_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist 1 (ldsKernel A x) (ldsKernel A y) ≤
      (‖A‖₊ : ℝ≥0∞) * edist x y :=
  (wassersteinEDist_one_ldsKernel_le_two A x y).trans (wassersteinEDist_two_ldsKernel_le A x y)

end OneStepTransportAndContractivity

/-! ### 3. Trajectory `T₁` tensorization and exponential correlation decay -/

section TrajectoryTensorization

/-- Trajectory `T₁` inequality for the `N`-step LDS path law `(y_1, ..., y_N)` in
`PiLp 1 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))` started at `x`, with sharp
Djellout–Guillin–Wu constant `dgwSubgaussianConst 1 ‖A‖₊ N`. -/
theorem ldsKernel_prefix_hasTransportEntropy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    InformationTheory.HasTransportEntropy
      ((TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).map
        (fun ω ↦ WithLp.toLp 1 (fun i : Fin N ↦ ω (i.1 + 1))))
      (ProbabilityTheory.Kernel.dgwSubgaussianConst 1 ‖A‖₊ N) :=
  ProbabilityTheory.Kernel.hasTransportEntropy_markovChainLaw_prefix_succ
    (ldsKernel A) (hasTransportEntropy_ldsKernel A) (wassersteinEDist_one_ldsKernel_le A) x N

/-- Uniform linear-in-horizon trajectory `T₁` inequality for a contracting LDS (`‖A‖ < 1`):
`(y_1, ..., y_N)` in `PiLp 1 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))` satisfies
`HasTransportEntropy · (N / (1 - ‖A‖) ^ 2)`. -/
theorem ldsKernel_prefix_hasTransportEntropy_uniform {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ‖A‖ < 1) (x : EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    InformationTheory.HasTransportEntropy
      ((TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).map
        (fun ω ↦ WithLp.toLp 1 (fun i : Fin N ↦ ω (i.1 + 1))))
      ⟨(N : ℝ) / (1 - ‖A‖) ^ 2, div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)⟩ := by
  have hA_nn : ‖A‖₊ < 1 := by simpa [← NNReal.coe_lt_coe] using hA
  refine (ldsKernel_prefix_hasTransportEntropy A x N).mono (NNReal.coe_le_coe.mp ?_)
  change (ProbabilityTheory.Kernel.dgwSubgaussianConst 1 ‖A‖₊ N : ℝ) ≤ (N : ℝ) / (1 - ‖A‖) ^ 2
  simpa using ProbabilityTheory.Kernel.coe_dgwSubgaussianConst_le 1 hA_nn N

/-- `N`-step marginal `T₁` inequality for `(ldsKernel A ^ N) x`. -/
theorem ldsKernel_pow_hasTransportEntropy {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ‖A‖ < 1) (x : EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    InformationTheory.HasTransportEntropy ((ldsKernel A ^ N) x)
      ⟨(N : ℝ) / (1 - ‖A‖) ^ 2, div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)⟩ := by
  have hA_nn : ‖A‖₊ < 1 := by simpa [← NNReal.coe_lt_coe] using hA
  simpa using ProbabilityTheory.Kernel.hasTransportEntropy_pow_uniform (ldsKernel A)
    (hasTransportEntropy_ldsKernel A) (wassersteinEDist_one_ldsKernel_le A) hA_nn x N

/-- Uniform-in-time geometric `N`-step marginal `T₁` inequality for `(ldsKernel A ^ N) x` when
`‖A‖ < 1`: `HasTransportEntropy ((ldsKernel A ^ N) x) (1 / (1 - ‖A‖ ^ 2))`. -/
theorem ldsKernel_pow_hasTransportEntropy_le_geom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ‖A‖ < 1) (x : EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    InformationTheory.HasTransportEntropy ((ldsKernel A ^ N) x)
      ⟨1 / (1 - ‖A‖ ^ 2),
        div_nonneg zero_le_one (by nlinarith [norm_nonneg A])⟩ := by
  have hA_nn : ‖A‖₊ < 1 := by simpa [← NNReal.coe_lt_coe] using hA
  simpa using ProbabilityTheory.Kernel.hasTransportEntropy_pow_le_geom (ldsKernel A)
    (hasTransportEntropy_ldsKernel A) (wassersteinEDist_one_ldsKernel_le A) hA_nn x N

/-- Exponential correlation decay for Lipschitz observables along trajectories of a contracting LDS
(`‖A‖ < 1`):
`|cov(f(Y_n), g(Y_{n + k}))| ≤ (1 / (1 - ‖A‖ ^ 2)) * Kf * Kg * ‖A‖ ^ k`. -/
theorem ldsKernel_abs_covariance_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ‖A‖ < 1) (x : EuclideanSpace ℝ (Fin n))
    {Kf Kg : ℝ≥0} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (m k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω m)) (fun ω ↦ g (ω (m + k)))
        (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A))| ≤
      (1 / (1 - ‖A‖ ^ 2)) * (Kf : ℝ) * (Kg : ℝ) * ‖A‖ ^ k := by
  have hA_nn : ‖A‖₊ < 1 := by simpa [← NNReal.coe_lt_coe] using hA
  simpa using ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_dirac_le_geom
    (ldsKernel A) (hasTransportEntropy_ldsKernel A) (wassersteinEDist_one_ldsKernel_le A)
    hA_nn x hf hg m k

end TrajectoryTensorization

/-! ### 4. Stationary Gaussian covariance, Lyapunov equation, and uniqueness -/

section StationaryMeasure

private lemma norm_one_matrix_le_one (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp [Matrix.toEuclideanCLM]

private lemma norm_pow_matrix_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero => simpa using norm_one_matrix_le_one n
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

private lemma summable_ldsStationaryCov {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) :
    Summable (fun k : ℕ ↦ A ^ k * (Aᵀ) ^ k) := by
  let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := completeSpace_matrix_l2op ℝ n
  have hgeom : Summable (fun k : ℕ ↦ (‖A‖ ^ 2) ^ k) :=
    summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg A])
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hT_norm : ‖Aᵀ‖ = ‖A‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  calc ‖A ^ k * (Aᵀ) ^ k‖
      ≤ ‖A ^ k‖ * ‖(Aᵀ) ^ k‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ ^ k * ‖Aᵀ‖ ^ k :=
        mul_le_mul (norm_pow_matrix_le A k) (norm_pow_matrix_le Aᵀ k) (norm_nonneg _)
          (pow_nonneg (norm_nonneg _) k)
    _ = (‖A‖ ^ 2) ^ k := by rw [hT_norm, ← mul_pow, sq]

/-- Stationary covariance matrix `S_π := ∑' k : ℕ, A ^ k * (Aᵀ) ^ k` of the linear dynamical
system `y_{t+1} = A y_t + ε_t` with `ε_t ~ N(0, I_n)`. -/
@[expose] noncomputable def ldsStationaryCov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑' k : ℕ, A ^ k * (Aᵀ) ^ k

/-- Discrete Lyapunov equation `S_π = 1 + A * S_π * Aᵀ` for a contracting matrix `‖A‖ < 1`. -/
theorem ldsStationaryCov_eq_one_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) :
    ldsStationaryCov A = 1 + A * ldsStationaryCov A * Aᵀ := by
  have hsum := summable_ldsStationaryCov hA
  have h1 : Summable (fun k : ℕ ↦ A * (A ^ k * (Aᵀ) ^ k)) := hsum.mul_left A
  have hright : A * (∑' k : ℕ, A ^ k * (Aᵀ) ^ k) * Aᵀ =
      ∑' k : ℕ, A ^ (k + 1) * (Aᵀ) ^ (k + 1) := by
    rw [← hsum.tsum_mul_left A, ← h1.tsum_mul_right Aᵀ]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ' A k, pow_succ Aᵀ k]
    simp only [Matrix.mul_assoc]
  rw [ldsStationaryCov, hright]
  simpa using hsum.tsum_eq_zero_add

/-- Symmetry (`IsHermitian`) of `ldsStationaryCov A` when `‖A‖ < 1`. -/
theorem ldsStationaryCov_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) :
    (ldsStationaryCov A).IsHermitian := by
  have hsum := summable_ldsStationaryCov hA
  have hlim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, A ^ k * (Aᵀ) ^ k) atTop
      (𝓝 (ldsStationaryCov A)) := hsum.hasSum.tendsto_sum_nat
  have hsym_part (m : ℕ) :
      (∑ k ∈ Finset.range m, A ^ k * (Aᵀ) ^ k)ᵀ = ∑ k ∈ Finset.range m, A ^ k * (Aᵀ) ^ k := by
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_mul, ← Matrix.transpose_pow, Matrix.transpose_transpose]
  have hcont_tr : Continuous (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  have hlim_tr : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, A ^ k * (Aᵀ) ^ k)ᵀ) atTop
      (𝓝 (ldsStationaryCov A)ᵀ) := hcont_tr.continuousAt.tendsto.comp hlim
  have hlim_tr' : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, A ^ k * (Aᵀ) ^ k)ᵀ) atTop
      (𝓝 (ldsStationaryCov A)) := by
    simpa only [hsym_part] using hlim
  exact tendsto_nhds_unique hlim_tr hlim_tr'

/-- Positive definiteness of `ldsStationaryCov A` when `‖A‖ < 1`. -/
theorem ldsStationaryCov_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) :
    (ldsStationaryCov A).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨ldsStationaryCov_isHermitian hA, fun x hx ↦ ?_⟩
  have hsum := summable_ldsStationaryCov hA
  have hlim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), A ^ k * (Aᵀ) ^ k) atTop
      (𝓝 (ldsStationaryCov A)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hcont_q : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ star x ⬝ᵥ M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hlim_q : Tendsto (fun m : ℕ ↦ star x ⬝ᵥ
      (∑ k ∈ Finset.range (m + 1), A ^ k * (Aᵀ) ^ k) *ᵥ x) atTop
      (𝓝 (star x ⬝ᵥ (ldsStationaryCov A) *ᵥ x)) :=
    hcont_q.continuousAt.tendsto.comp hlim
  have hxx_pos : 0 < star x ⬝ᵥ x := by
    simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  have hge (m : ℕ) : star x ⬝ᵥ x ≤
      star x ⬝ᵥ (∑ k ∈ Finset.range (m + 1), A ^ k * (Aᵀ) ^ k) *ᵥ x := by
    rw [Finset.sum_range_succ', pow_zero, pow_zero, Matrix.one_mul, Matrix.add_mulVec,
      dotProduct_add, Matrix.one_mulVec]
    have hrest : 0 ≤ star x ⬝ᵥ
        (∑ k ∈ Finset.range m, A ^ (k + 1) * (Aᵀ) ^ (k + 1)) *ᵥ x := by
      have hpsd : (∑ k ∈ Finset.range m, A ^ (k + 1) * (Aᵀ) ^ (k + 1)).PosSemidef := by
        refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.PosSemidef)
          (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
        have heq : A ^ (k + 1) * (Aᵀ) ^ (k + 1) = A ^ (k + 1) * (A ^ (k + 1))ᴴ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow]
        rw [heq]
        exact Matrix.posSemidef_self_mul_conjTranspose _
      exact hpsd.dotProduct_mulVec_nonneg x
    linarith
  exact hxx_pos.trans_le (ge_of_tendsto hlim_q (.of_forall hge))

/-- Positive semidefiniteness of `ldsStationaryCov A` when `‖A‖ < 1`. -/
theorem ldsStationaryCov_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) :
    (ldsStationaryCov A).PosSemidef :=
  (ldsStationaryCov_posDef hA).posSemidef

/-- Stationary Gaussian distribution `multivariateGaussian 0 (ldsStationaryCov A)` of the linear
dynamical system `y_{t+1} = A y_t + ε_t` with `ε_t ~ N(0, I_n)`. -/
@[expose] noncomputable def ldsInvariantMeasure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (ldsStationaryCov A)

/-- `ldsInvariantMeasure A` is a Borel probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance isProbabilityMeasure_ldsInvariantMeasure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (ldsInvariantMeasure A) := by
  rw [ldsInvariantMeasure]; infer_instance

/-- Pushing any measure `μ` through one step of `ldsKernel A` equals convolving `μ.map A` with
the standard Gaussian innovation measure `stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem ldsKernel_comp_eq_conv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    ldsKernel A ∘ₘ μ =
      (μ.map (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) ∗ stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  ext s hs
  rw [Measure.bind_apply hs (ldsKernel A).aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (hs.preimage measurable_add),
    MeasureTheory.lintegral_map (measurable_measure_prodMk_left (hs.preimage measurable_add))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable]
  refine lintegral_congr fun x ↦ ?_
  rw [ldsKernel_apply, Measure.map_apply (measurable_const_add _) hs]
  rfl

/-- **Stationarity of `ldsInvariantMeasure A`**: when `‖A‖ < 1`, `ldsInvariantMeasure A` is
invariant under `ldsKernel A`. -/
theorem ldsKernel_invariant_ldsInvariantMeasure {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ‖A‖ < 1) :
    (ldsKernel A).Invariant (ldsInvariantMeasure A) := by
  have hS := ldsStationaryCov_posSemidef hA
  have hASA : (A * ldsStationaryCov A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A
  have hmap : (ldsInvariantMeasure A).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian 0 (A * ldsStationaryCov A * Aᵀ) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hS A 0
    have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ Matrix.toEuclideanLin A x + 0) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
      funext x; rw [add_zero]; rfl
    rw [hfn] at h
    simpa [ldsInvariantMeasure] using h
  rw [ProbabilityTheory.Kernel.Invariant, ldsKernel_comp_eq_conv A (ldsInvariantMeasure A),
    hmap, ← ProbabilityTheory.multivariateGaussian_zero_one,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hASA
      Matrix.PosSemidef.one]
  rw [ldsInvariantMeasure, zero_add, add_comm (A * ldsStationaryCov A * Aᵀ) 1,
    ← ldsStationaryCov_eq_one_add hA]

/-- Every invariant probability measure `ν_π` of a contracting LDS (`‖A‖ < 1`) satisfies `T₁` with
constant `1 / (1 - ‖A‖ ^ 2)`. -/
theorem hasTransportEntropy_of_invariant_ldsKernel {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ‖A‖ < 1) {ν_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν_π]
    (hinv : (ldsKernel A).Invariant ν_π) :
    InformationTheory.HasTransportEntropy ν_π
      ⟨1 / (1 - ‖A‖ ^ 2), div_nonneg zero_le_one (by nlinarith [norm_nonneg A])⟩ := by
  have hA_nn : ‖A‖₊ < 1 := by simpa [← NNReal.coe_lt_coe] using hA
  simpa using ProbabilityTheory.Kernel.hasTransportEntropy_of_invariant (ldsKernel A)
    (hasTransportEntropy_ldsKernel A) (wassersteinEDist_one_ldsKernel_le A) hA_nn hinv

/-- **Existence and uniqueness of the stationary distribution**: when `‖A‖ < 1`,
`ldsInvariantMeasure A` is the unique invariant probability measure of `ldsKernel A`. -/
theorem existsUnique_invariant_ldsKernel {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) :
    ∃! ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure ν ∧ (ldsKernel A).Invariant ν := by
  refine ⟨ldsInvariantMeasure A,
    ⟨isProbabilityMeasure_ldsInvariantMeasure A, ldsKernel_invariant_ldsInvariantMeasure hA⟩, ?_⟩
  rintro ν ⟨_, hinv⟩
  have hmom_ν : TauCeti.HasFiniteMoment 1 ν :=
    (hasTransportEntropy_of_invariant_ldsKernel hA hinv).hasFiniteMoment_one
  have hinv_st := ldsKernel_invariant_ldsInvariantMeasure hA
  have hmom_st : TauCeti.HasFiniteMoment 1 (ldsInvariantMeasure A) :=
    (hasTransportEntropy_of_invariant_ldsKernel hA hinv_st).hasFiniteMoment_one
  have hW_ne : TauCeti.wassersteinEDist 1 ν (ldsInvariantMeasure A) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hmom_ν).mp hmom_st
  have hcomp_ν : ldsKernel A ∘ₘ ν = ν := hinv.def
  have hcomp_st : ldsKernel A ∘ₘ ldsInvariantMeasure A = ldsInvariantMeasure A := hinv_st.def
  have hW_contr : TauCeti.wassersteinEDist 1 ν (ldsInvariantMeasure A) ≤
      (‖A‖₊ : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ν (ldsInvariantMeasure A) := by
    conv_lhs => rw [← hcomp_ν, ← hcomp_st]
    exact TauCeti.wassersteinEDist_comp_le_mul le_rfl ENNReal.one_ne_top
      (hcomp_ν.symm ▸ hmom_ν) (hcomp_st.symm ▸ hmom_st) (wassersteinEDist_one_ldsKernel_le A)
  have hW_zero : TauCeti.wassersteinEDist 1 ν (ldsInvariantMeasure A) = 0 := by
    by_contra hne
    have hlt_top : TauCeti.wassersteinEDist 1 ν (ldsInvariantMeasure A) < ∞ := hW_ne.lt_top
    have hpos : 0 < TauCeti.wassersteinEDist 1 ν (ldsInvariantMeasure A) :=
      pos_iff_ne_zero.mpr hne
    have hA_lt : (‖A‖₊ : ℝ≥0∞) < 1 := by
      simpa [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] using hA
    have hstrict : (‖A‖₊ : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ν (ldsInvariantMeasure A) <
        1 * TauCeti.wassersteinEDist 1 ν (ldsInvariantMeasure A) := by
      rw [mul_comm _ (TauCeti.wassersteinEDist _ _ _), mul_comm 1 _]
      exact ENNReal.mul_lt_mul_right hpos.ne' hlt_top.ne hA_lt
    rw [one_mul] at hstrict
    exact (hW_contr.trans_lt hstrict).false
  exact (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top _ _).mp hW_zero

end StationaryMeasure

/-! ### 5. Empirical-average concentration inequalities for stable LDS -/

section EmpiricalAverageConcentration

private lemma comp_dirac_eq {α : Type*} [MeasurableSpace α] (κ : Kernel α α) (x : α) :
    κ ∘ₘ Measure.dirac x = κ x := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' x (κ.measurable_coe hs)]

private lemma kernel_pow_succ_apply {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (m : ℕ) (x : α) :
    (κ ^ (m + 1)) x = (κ ^ m : Kernel α α) ∘ₘ (κ x) := by
  rw [pow_succ]; exact Kernel.comp_apply (κ ^ m) κ x

private lemma geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have hmul : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (sub_pos.mpr hr1), hmul]
  linarith [pow_nonneg hr0 N]

private lemma lipschitzWith_empAvg {n N : ℕ} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : LipschitzWith 1 r) :
    LipschitzWith (⟨1 / (N : ℝ), by positivity⟩ : ℝ≥0)
      (fun w : PiLp 1 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ↦
        (1 / (N : ℝ)) * ∑ i : Fin N, r (w i)) := by
  refine LipschitzWith.of_dist_le_mul fun w w' ↦ ?_
  rw [Real.dist_eq]
  calc |(1 / (N : ℝ)) * ∑ i : Fin N, r (w i) - (1 / (N : ℝ)) * ∑ i : Fin N, r (w' i)|
      = |(1 / (N : ℝ)) * ∑ i : Fin N, (r (w i) - r (w' i))| := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
    _ = (1 / (N : ℝ)) * |∑ i : Fin N, (r (w i) - r (w' i))| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |r (w i) - r (w' i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, dist (w i) (w' i) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        simpa [Real.dist_eq] using hr.dist_le_mul (w i) (w' i)
    _ = ((⟨1 / (N : ℝ), by positivity⟩ : ℝ≥0) : ℝ) * dist w w' := by
        rw [PiLp.dist_eq_sum (by norm_num)]; simp

private lemma wassersteinEDist_one_pow_succ_invariant_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (x : EuclideanSpace ℝ (Fin n))
    {ν_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν_π]
    (hinv : (ldsKernel A).Invariant ν_π) (m : ℕ) :
    TauCeti.wassersteinEDist 1 ((ldsKernel A ^ (m + 1)) x) ν_π ≤
      ((‖A‖₊ ^ m : ℝ≥0) : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π := by
  have hmom_x : TauCeti.HasFiniteMoment 1 ((ldsKernel A ^ m : Kernel _ _) ∘ₘ ldsKernel A x) := by
    rw [← kernel_pow_succ_apply]
    exact (ldsKernel_pow_hasTransportEntropy hA x (m + 1)).hasFiniteMoment_one
  have hinv_m : (ldsKernel A ^ m : Kernel _ _) ∘ₘ ν_π = ν_π :=
    ProbabilityTheory.Kernel.Invariant.pow_comp hinv m
  have hmom_π : TauCeti.HasFiniteMoment 1 ((ldsKernel A ^ m : Kernel _ _) ∘ₘ ν_π) := by
    rw [hinv_m]
    exact (hasTransportEntropy_of_invariant_ldsKernel hA hinv).hasFiniteMoment_one
  have hW_m : ∀ z₁ z₂,
      TauCeti.wassersteinEDist 1 ((ldsKernel A ^ m) z₁) ((ldsKernel A ^ m) z₂) ≤
        ((‖A‖₊ ^ m : ℝ≥0) : ℝ≥0∞) * edist z₁ z₂ :=
    ProbabilityTheory.Kernel.wassersteinEDist_one_pow_le (ldsKernel A)
      (hasTransportEntropy_ldsKernel A) (wassersteinEDist_one_ldsKernel_le A) m
  calc TauCeti.wassersteinEDist 1 ((ldsKernel A ^ (m + 1)) x) ν_π
      = TauCeti.wassersteinEDist 1 ((ldsKernel A ^ m : Kernel _ _) ∘ₘ ldsKernel A x)
          ((ldsKernel A ^ m : Kernel _ _) ∘ₘ ν_π) := by
        rw [kernel_pow_succ_apply, hinv_m]
    _ ≤ ((‖A‖₊ ^ m : ℝ≥0) : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π :=
        TauCeti.wassersteinEDist_comp_le_mul le_rfl ENNReal.one_ne_top hmom_x hmom_π hW_m

private lemma abs_integral_empAvg_sub_invariant_le {n N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n))
    {ν_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν_π]
    (hinv : (ldsKernel A).Invariant ν_π)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr : LipschitzWith 1 r) :
    |∫ ω', ((1 / (N : ℝ)) * ∑ i : Fin N, r (ω' (i.1 + 1)))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)) -
        ∫ y, r y ∂ν_π| ≤
      (TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π).toReal / ((N : ℝ) * (1 - ‖A‖)) := by
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)
  have hmom_π : TauCeti.HasFiniteMoment 1 ν_π :=
    (hasTransportEntropy_of_invariant_ldsKernel hA hinv).hasFiniteMoment_one
  have hr_int_π : Integrable r ν_π := hmom_π.integrable_of_lipschitzWith hr
  have hmom_step (i : Fin N) : TauCeti.HasFiniteMoment 1 ((ldsKernel A ^ (i.1 + 1)) x) :=
    (ldsKernel_pow_hasTransportEntropy hA x (i.1 + 1)).hasFiniteMoment_one
  have hr_int_step (i : Fin N) : Integrable r ((ldsKernel A ^ (i.1 + 1)) x) :=
    (hmom_step i).integrable_of_lipschitzWith hr
  have hr_int_coord (i : Fin N) : Integrable (fun ω' : ℕ → _ ↦ r (ω' (i.1 + 1))) P := by
    have hmap : P.map (fun ω' ↦ ω' (i.1 + 1)) = (ldsKernel A ^ (i.1 + 1)) x :=
      (Measure.markovChainLaw_map_eval (Measure.dirac x) (ldsKernel A) (i.1 + 1)).trans
        (comp_dirac_eq (ldsKernel A ^ (i.1 + 1)) x)
    exact (integrable_map_measure hr.continuous.aestronglyMeasurable
      (measurable_pi_apply (i.1 + 1)).aemeasurable).mp (hmap.symm ▸ hr_int_step i)
  have hE_coord (i : Fin N) :
      ∫ ω', r (ω' (i.1 + 1)) ∂P = ∫ z, r z ∂((ldsKernel A ^ (i.1 + 1)) x) := by
    have hmap : P.map (fun ω' ↦ ω' (i.1 + 1)) = (ldsKernel A ^ (i.1 + 1)) x :=
      (Measure.markovChainLaw_map_eval (Measure.dirac x) (ldsKernel A) (i.1 + 1)).trans
        (comp_dirac_eq (ldsKernel A ^ (i.1 + 1)) x)
    rw [← hmap, integral_map (measurable_pi_apply (i.1 + 1)).aemeasurable
      hr.continuous.aestronglyMeasurable]
  have hE_avg : ∫ ω', ((1 / (N : ℝ)) * ∑ i : Fin N, r (ω' (i.1 + 1))) ∂P =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∫ z, r z ∂((ldsKernel A ^ (i.1 + 1)) x) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hr_int_coord i]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ hE_coord i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hE_π : ∫ y, r y ∂ν_π = (1 / (N : ℝ)) * ∑ _i : Fin N, ∫ y, r y ∂ν_π := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hN_pos.ne', one_mul]
  have hW_ne : TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasTransportEntropy_ldsKernel A x).hasFiniteMoment_one).mp hmom_π
  let W₀ : ℝ := (TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π).toReal
  have hstep_abs (i : Fin N) :
      |∫ z, r z ∂((ldsKernel A ^ (i.1 + 1)) x) - ∫ y, r y ∂ν_π| ≤ ‖A‖ ^ i.1 * W₀ := by
    have hpos_le :
        ENNReal.ofReal (∫ z, r z ∂((ldsKernel A ^ (i.1 + 1)) x) - ∫ y, r y ∂ν_π) ≤
          ((‖A‖₊ ^ i.1 : ℝ≥0) : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π :=
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hr (hr_int_step i)
        hr_int_π).trans (wassersteinEDist_one_pow_succ_invariant_le hA x hinv i.1)
    have hneg_le :
        ENNReal.ofReal (∫ y, r y ∂ν_π - ∫ z, r z ∂((ldsKernel A ^ (i.1 + 1)) x)) ≤
          ((‖A‖₊ ^ i.1 : ℝ≥0) : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π := by
      have h1 := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hr.neg
        (hr_int_step i).neg hr_int_π.neg).trans
        (wassersteinEDist_one_pow_succ_invariant_le hA x hinv i.1)
      simpa only [Pi.neg_apply, integral_neg, neg_sub_neg] using h1
    have htop :
        ((‖A‖₊ ^ i.1 : ℝ≥0) : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hW_ne
    have h1 := (ENNReal.ofReal_le_iff_le_toReal htop).mp hpos_le
    have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).mp hneg_le
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow, coe_nnNorm] at h1 h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hgeom : ∑ i : Fin N, ‖A‖ ^ i.1 ≤ 1 / (1 - ‖A‖) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ‖A‖ ^ k)]
    exact geom_sum_range_le (norm_nonneg A) hA N
  have hW₀_nn : 0 ≤ W₀ := ENNReal.toReal_nonneg
  rw [hE_avg, hE_π, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  calc (1 / (N : ℝ)) * |∑ i : Fin N, (∫ z, r z ∂((ldsKernel A ^ (i.1 + 1)) x) - ∫ y, r y ∂ν_π)|
      ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |∫ z, r z ∂((ldsKernel A ^ (i.1 + 1)) x) - ∫ y, r y ∂ν_π| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ‖A‖ ^ i.1 * W₀ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hstep_abs i) (by positivity)
    _ = (1 / (N : ℝ)) * ((∑ i : Fin N, ‖A‖ ^ i.1) * W₀) := by rw [Finset.sum_mul]
    _ ≤ (1 / (N : ℝ)) * ((1 / (1 - ‖A‖)) * W₀) := by gcongr
    _ = W₀ / ((N : ℝ) * (1 - ‖A‖)) := by
        field_simp [hN_pos.ne', (sub_pos.mpr hA).ne']

/-- First inequality of the empirical-average deviation bound for any `1`-Lipschitz observable `r`
under a contracting LDS (`‖A‖ < 1`) with invariant probability measure `ν_π`:
shifts the deviation around `⟨r⟩_{ν_π}` by the Wasserstein bias `(W₁(P(x, ·), ν_π)) / (N (1 - ‖A‖))`
to the centered deviation around the `N`-step trajectory mean. -/
theorem ldsKernel_lipschitz_empirical_average_deviation_le_centered {n N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n))
    {ν_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν_π]
    (hinv : (ldsKernel A).Invariant ν_π)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr : LipschitzWith 1 r) (ε : ℝ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | (TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π).toReal / ((N : ℝ) * (1 - ‖A‖)) + ε <
          |(1 / (N : ℝ)) * ∑ i : Fin N, r (ω (i.1 + 1)) - ∫ y, r y ∂ν_π|} ≤
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, r (ω (i.1 + 1)) -
          ∫ ω', ((1 / (N : ℝ)) * ∑ i : Fin N, r (ω' (i.1 + 1)))
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A))|} := by
  refine measureReal_mono fun ω hω ↦ ?_
  have hbias := abs_integral_empAvg_sub_invariant_le hA hN x hinv hr
  have htri :
      |(1 / (N : ℝ)) * ∑ i : Fin N, r (ω (i.1 + 1)) - ∫ y, r y ∂ν_π| ≤
        |(1 / (N : ℝ)) * ∑ i : Fin N, r (ω (i.1 + 1)) -
          ∫ ω', ((1 / (N : ℝ)) * ∑ i : Fin N, r (ω' (i.1 + 1)))
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A))| +
        |∫ ω', ((1 / (N : ℝ)) * ∑ i : Fin N, r (ω' (i.1 + 1)))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)) - ∫ y, r y ∂ν_π| :=
    abs_sub_le _ _ _
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- Centered empirical-average exponential concentration for any `1`-Lipschitz observable `r` along
a contracting LDS (`‖A‖ < 1`) trajectory `(y_1, ..., y_N)`:
`ℙ^N[|(1/N) ∑ r(y_i) - 𝔼[(1/N) ∑ r(y_i)]| > ε] ≤ 2 * exp (-N * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2)`. -/
theorem ldsKernel_lipschitz_empirical_average_centered_deviation {n N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n))
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr : LipschitzWith 1 r) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, r (ω (i.1 + 1)) -
          ∫ ω', ((1 / (N : ℝ)) * ∑ i : Fin N, r (ω' (i.1 + 1)))
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A))|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2) := by
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)
  let Y : (ℕ → EuclideanSpace ℝ (Fin n)) → PiLp 1 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) :=
    fun ω ↦ WithLp.toLp 1 (fun i : Fin N ↦ ω (i.1 + 1))
  have hY_meas : Measurable Y := (WithLp.measurable_toLp 1 _).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1))
  let Φ : PiLp 1 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun w ↦ (1 / (N : ℝ)) * ∑ i : Fin N, r (w i)
  let KΦ : ℝ≥0 := ⟨1 / (N : ℝ), by positivity⟩
  let Ctraj : ℝ≥0 := ⟨(N : ℝ) / (1 - ‖A‖) ^ 2, div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)⟩
  have hΦ_lip : LipschitzWith KΦ Φ := lipschitzWith_empAvg hr
  have hT_traj : InformationTheory.HasTransportEntropy (P.map Y) Ctraj :=
    ldsKernel_prefix_hasTransportEntropy_uniform hA x N
  have hsub_map := hT_traj.hasSubgaussianMGF_of_lipschitzWith' hΦ_lip
  have hmean_eq : ∫ z, Φ z ∂(P.map Y) = ∫ ω', Φ (Y ω') ∂P :=
    integral_map hY_meas.aemeasurable hΦ_lip.continuous.aestronglyMeasurable
  let Z : (ℕ → EuclideanSpace ℝ (Fin n)) → ℝ := fun ω ↦ Φ (Y ω) - ∫ ω', Φ (Y ω') ∂P
  let cAvg : ℝ≥0 := ⟨1 / ((N : ℝ) * (1 - ‖A‖) ^ 2), div_nonneg zero_le_one (by positivity)⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1A_pos : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  have hc_eq : KΦ ^ 2 * Ctraj = cAvg := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_pow]
    change (1 / (N : ℝ)) ^ 2 * ((N : ℝ) / (1 - ‖A‖) ^ 2) = 1 / ((N : ℝ) * (1 - ‖A‖) ^ 2)
    field_simp [hN_pos.ne', h1A_pos.ne']
  have hsub_map' :
      ProbabilityTheory.HasSubgaussianMGF (fun z ↦ Φ z - ∫ ω', Φ (Y ω') ∂P) cAvg (P.map Y) := by
    simpa only [hmean_eq, hc_eq] using hsub_map
  have hsub_Z : ProbabilityTheory.HasSubgaussianMGF Z cAvg P := by
    have hcomp : Z = (fun z ↦ Φ z - ∫ ω', Φ (Y ω') ∂P) ∘ Y := rfl
    rw [hcomp]
    exact ProbabilityTheory.HasSubgaussianMGF.of_map hY_meas.aemeasurable hsub_map'
  have hsub_set : {ω | ε < |Z ω|} ⊆ {ω | ε ≤ Z ω} ∪ {ω | ε ≤ -Z ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total 0 (Z ω) with h0 | h0
    · left; rw [abs_of_nonneg h0] at hω; exact hω.le
    · right; rw [abs_of_nonpos h0] at hω; exact hω.le
  have hpos_tail := hsub_Z.measure_ge_le hε
  have hneg_tail := hsub_Z.neg.measure_ge_le hε
  have hexp_eq : -ε ^ 2 / (2 * (cAvg : ℝ)) = -(N : ℝ) * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2 := by
    change -ε ^ 2 / (2 * (1 / ((N : ℝ) * (1 - ‖A‖) ^ 2))) = _
    field_simp
  calc P.real {ω | ε < |Z ω|}
      ≤ P.real ({ω | ε ≤ Z ω} ∪ {ω | ε ≤ -Z ω}) := measureReal_mono hsub_set
    _ ≤ P.real {ω | ε ≤ Z ω} + P.real {ω | ε ≤ -Z ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (cAvg : ℝ))) + Real.exp (-ε ^ 2 / (2 * (cAvg : ℝ))) :=
        add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(N : ℝ) * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2) := by rw [hexp_eq]; ring

/-- Full empirical-average deviation bound for any `1`-Lipschitz observable `r` under a contracting
LDS (`‖A‖ < 1`) with invariant probability measure `ν_π`. -/
theorem ldsKernel_lipschitz_empirical_average_deviation {n N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n))
    {ν_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν_π]
    (hinv : (ldsKernel A).Invariant ν_π)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr : LipschitzWith 1 r) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | (TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π).toReal / ((N : ℝ) * (1 - ‖A‖)) + ε <
          |(1 / (N : ℝ)) * ∑ i : Fin N, r (ω (i.1 + 1)) - ∫ y, r y ∂ν_π|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2) :=
  (ldsKernel_lipschitz_empirical_average_deviation_le_centered hA hN x hinv hr ε).trans
    (ldsKernel_lipschitz_empirical_average_centered_deviation hA hN x hr hε)

private lemma lipschitzWith_norm (n : ℕ) :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_norm_le x y

/-- First inequality of the LDS norm-average deviation bound: reduces deviation around `⟨‖y‖⟩_{ν_π}`
by the Wasserstein bias `(W₁(P(x, ·), ν_π)) / (N (1 - ‖A‖))` to the centered trajectory
deviation. -/
theorem ldsKernel_norm_empirical_average_deviation_le_centered {n N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n))
    {ν_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν_π]
    (hinv : (ldsKernel A).Invariant ν_π) (ε : ℝ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | (TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π).toReal /
            ((N : ℝ) * (1 - ‖A‖)) + ε <
          |(1 / (N : ℝ)) * ∑ i : Fin N, ‖ω (i.1 + 1)‖ - ∫ y, ‖y‖ ∂ν_π|} ≤
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, ‖ω (i.1 + 1)‖ -
          ∫ ω', ((1 / (N : ℝ)) * ∑ i : Fin N, ‖ω' (i.1 + 1)‖)
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A))|} :=
  ldsKernel_lipschitz_empirical_average_deviation_le_centered hA hN x hinv (lipschitzWith_norm n) ε

/-- Second inequality of the LDS norm-average deviation bound: exponential concentration of
`(1/N) ∑_{i=1}^N ‖y_i‖` around its trajectory expectation. -/
theorem ldsKernel_norm_empirical_average_centered_deviation {n N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, ‖ω (i.1 + 1)‖ -
          ∫ ω', ((1 / (N : ℝ)) * ∑ i : Fin N, ‖ω' (i.1 + 1)‖)
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A))|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2) :=
  ldsKernel_lipschitz_empirical_average_centered_deviation hA hN x (lipschitzWith_norm n) hε

/-- **LDS norm empirical-average concentration inequality**: for a contracting LDS (`‖A‖ < 1`) with
invariant probability measure `ν_π`, `0 < N`, and `0 ≤ ε`,
`ℙ^N[|(1/N) ∑ ‖y_i‖ - ⟨‖y‖⟩_{ν_π}| > W₁(P(x, ·), ν_π) / (N (1 - ‖A‖)) + ε] ≤
2 exp (-N ε² (1 - ‖A‖)² / 2)`. -/
theorem ldsKernel_norm_empirical_average_deviation {n N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n))
    {ν_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν_π]
    (hinv : (ldsKernel A).Invariant ν_π) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | (TauCeti.wassersteinEDist 1 (ldsKernel A x) ν_π).toReal /
            ((N : ℝ) * (1 - ‖A‖)) + ε <
          |(1 / (N : ℝ)) * ∑ i : Fin N, ‖ω (i.1 + 1)‖ - ∫ y, ‖y‖ ∂ν_π|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2) :=
  ldsKernel_lipschitz_empirical_average_deviation hA hN x hinv (lipschitzWith_norm n) hε

/-- Specialization of `ldsKernel_norm_empirical_average_deviation` to the canonical stationary
Gaussian distribution `ldsInvariantMeasure A`. -/
theorem ldsKernel_norm_empirical_average_deviation_stationary {n N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ < 1) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ldsKernel A)).real
        {ω | (TauCeti.wassersteinEDist 1 (ldsKernel A x)
            (ldsInvariantMeasure A)).toReal / ((N : ℝ) * (1 - ‖A‖)) + ε <
          |(1 / (N : ℝ)) * ∑ i : Fin N, ‖ω (i.1 + 1)‖ -
            ∫ y, ‖y‖ ∂(ldsInvariantMeasure A)|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 * (1 - ‖A‖) ^ 2 / 2) :=
  ldsKernel_norm_empirical_average_deviation hA hN x (ldsKernel_invariant_ldsInvariantMeasure hA) hε

end EmpiricalAverageConcentration

/-! ### 6. Concrete non-degenerate `2 × 2` contracting LDS witness -/

section NonVacuityWitness

/-- Non-symmetric upper-triangular `2 × 2` contracting system matrix `[[1/2, 1/4], [0, 1/2]]`. -/
@[expose] noncomputable def ldsWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), (1 / 4 : ℝ); (0 : ℝ), (1 / 2 : ℝ)]

/-- `ldsWitnessMatrix` has strictly positive operator norm (`1 / 2 ≤ ‖ldsWitnessMatrix‖`). -/
theorem norm_ldsWitnessMatrix_pos : 0 < ‖ldsWitnessMatrix‖ := by
  rw [Matrix.cstar_norm_def]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    simp [e₀, EuclideanSpace.norm_sq_eq]
  have himg_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ldsWitnessMatrix e₀‖ = 1 / 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    simp [ldsWitnessMatrix, e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) ldsWitnessMatrix).le_opNorm e₀
  rw [he₀_norm, mul_one, himg_norm] at hle
  linarith

/-- Operator norm bound `‖ldsWitnessMatrix‖ ≤ 3 / 4`. -/
theorem norm_ldsWitnessMatrix_le : ‖ldsWitnessMatrix‖ ≤ 3 / 4 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    ldsWitnessMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (2 * x 1 - x 0), sq_nonneg (x 0)]

/-- Strict contraction `‖ldsWitnessMatrix‖ < 1`. -/
theorem norm_ldsWitnessMatrix_lt_one : ‖ldsWitnessMatrix‖ < 1 :=
  norm_ldsWitnessMatrix_le.trans_lt (by norm_num)

/-- The concrete `2`-dimensional LDS generated by `ldsWitnessMatrix` has unique invariant
distribution `ldsInvariantMeasure ldsWitnessMatrix`. -/
theorem ldsWitness_stationary_invariant :
    (ldsKernel ldsWitnessMatrix).Invariant (ldsInvariantMeasure ldsWitnessMatrix) ∧
      (ldsStationaryCov ldsWitnessMatrix).PosDef :=
  ⟨ldsKernel_invariant_ldsInvariantMeasure norm_ldsWitnessMatrix_lt_one,
    ldsStationaryCov_posDef norm_ldsWitnessMatrix_lt_one⟩

/-- Concrete non-vacuous instantiation of `ldsKernel_norm_empirical_average_deviation_stationary`
for `ldsWitnessMatrix`, `x = (1, -1)`, `N = 100`, and `ε = 1`. -/
theorem ldsWitness_norm_empirical_average_deviation :
    (TauCeti.Probability.markovChainLaw
        (Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ)]))
        (ldsKernel ldsWitnessMatrix)).real
        {ω | (TauCeti.wassersteinEDist 1
            (ldsKernel ldsWitnessMatrix (WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ)]))
            (ldsInvariantMeasure ldsWitnessMatrix)).toReal /
            ((100 : ℝ) * (1 - ‖ldsWitnessMatrix‖)) + 1 <
          |(1 / (100 : ℝ)) * ∑ i : Fin 100, ‖ω (i.1 + 1)‖ -
            ∫ y, ‖y‖ ∂(ldsInvariantMeasure ldsWitnessMatrix)|} ≤
      2 * Real.exp (-(100 : ℝ) * (1 : ℝ) ^ 2 * (1 - ‖ldsWitnessMatrix‖) ^ 2 / 2) :=
  ldsKernel_norm_empirical_average_deviation_stationary norm_ldsWitnessMatrix_lt_one
    (by decide : 0 < 100) (WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ)]) zero_le_one

end NonVacuityWitness

end Papers.arxiv_2205_12448
