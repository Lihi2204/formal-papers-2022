module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Isha Slavin and Daniel McKenzie, "Adapting Zeroth Order Algorithms for Comparison-Based
Optimization", arXiv:2210.05824 (2022), https://arxiv.org/abs/2210.05824. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, algorithms, statements, and proofs formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_05824.CompAlgorithms
public import Papers.arxiv_2210_05824.TestProblems

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Comparison-Based CMA-ES

Formalization of Algorithm 8 (`CMA-ES`, lines 785–834) of Isha Slavin and
Daniel McKenzie, *Adapting Zeroth Order Algorithms for Comparison-Based Optimization*
(`arXiv:2210.05824`, `main.tex`), modeling parameters, state,
Gaussian candidate sampling, rank-based recombination, step-size control, covariance matrix
adaptation, `ComparisonOnlyIter` ZOO-to-CBO compilation, query complexity, monotone transformation
invariance, covariance symmetry and positive (semi)definiteness preservation, and a concrete
2-dimensional benchmark witness.

## Main declarations

- **Parameters and state**: `Papers.arxiv_2210_05824.CMAESParams` (`sampleCMAESParams` for
  `n = 2`, `lam = 4`, `mu = 2`), `Papers.arxiv_2210_05824.CMAESState`,
  `Papers.arxiv_2210_05824.cmaInitialState`, `cmaInitialState_cov_posSemidef`,
  `cmaInitialState_cov_posDef`, `cmaInitialState_cov_isSymm`.
- **Sampling and update equations**: `Papers.arxiv_2210_05824.cmaSampleY`,
  `map_cmaSampleY`, `Papers.arxiv_2210_05824.cmaCandidates`, `map_cmaCandidate`,
  `Papers.arxiv_2210_05824.cmaRecombination`, `Papers.arxiv_2210_05824.cmaMeanUpdate`,
  `Papers.arxiv_2210_05824.cmaInvSqrtCov`, `Papers.arxiv_2210_05824.cmaExpectedNorm`,
  `Papers.arxiv_2210_05824.cmaPSigmaUpdate`, `Papers.arxiv_2210_05824.cmaSigmaUpdate`,
  `Papers.arxiv_2210_05824.cmaPCUpdate`, `Papers.arxiv_2210_05824.cmaWeightCirc`,
  `Papers.arxiv_2210_05824.cmaCovUpdate`, `Papers.arxiv_2210_05824.cmaNextState`.
- **ZOO/CBO decision trees and rollouts**: `Papers.arxiv_2210_05824.cmaIter`,
  `Papers.arxiv_2210_05824.cmaStepZOO`, `Papers.arxiv_2210_05824.cmaStepCBO`,
  `Papers.arxiv_2210_05824.cmaRolloutZOO`, `Papers.arxiv_2210_05824.cmaRolloutCBO`.
- **Query complexity, invariance, equivalence, and covariance preservation**:
  `Papers.arxiv_2210_05824.cmaStepZOO_queries`, `cmaStepCBO_queries`,
  `cmaStepCBO_queries_le`, `cmaRolloutCBO_queries`, `cmaRolloutCBO_queries_le`,
  `cmaStepCBO_comp_strictMono`, `cmaRolloutCBO_comp_strictMono`,
  `cmaStepCBO_eq_zoo_of_injective`, `cmaRolloutCBO_eq_zoo_of_injective`,
  `Papers.arxiv_2210_05824.vecMulVec_self_posSemidef`, `vecMulVec_self_isSymm`,
  `cmaCovUpdate_isSymm`, `cmaCovUpdate_posSemidef`, `cmaCovUpdate_posDef`,
  `cmaNextState_cov_isSymm`, `cmaNextState_cov_posSemidef_of_nonneg_weights`,
  `cmaNextState_cov_posDef_of_nonneg_weights`, `cmaStepCBO_cov_posSemidef_of_nonneg_weights`,
  `cmaRolloutCBO_cov_posSemidef_of_nonneg_weights`.
- **Concrete witness**: `Papers.arxiv_2210_05824.cmaStepCBO_sample_witness`.

## Source correspondence

- `main.tex` (`arXiv:2210.05824`, Appendix A, Algorithm 8, lines 785–834):
  - Parameters & initialization (lines 790–793): `CMAESParams`, `CMAESState`, `cmaInitialState`.
  - Candidate sampling (lines 796–803): `cmaSampleY`, `cmaCandidates`, `map_cmaSampleY`,
    `map_cmaCandidate`.
  - Ranking / `CompSort` (lines 804–806): `cmaIter`, `cmaStepZOO`, `cmaStepCBO` (using the
    `λ`-length candidate tuple matching line 804 rather than the `x_n` index typo on line 806).
  - Recombination & mean update (lines 807–813): `cmaRecombination`, `cmaMeanUpdate`.
  - Step-size control (lines 814–820): `cmaInvSqrtCov`, `cmaExpectedNorm`, `cmaPSigmaUpdate`,
    `cmaSigmaUpdate`.
  - Covariance matrix adaptation (lines 821–829): `cmaPCUpdate`, `cmaWeightCirc`,
    `cmaCovUpdate`, `cmaNextState`.
  - `K`-iteration loop (lines 795, 830): `cmaRolloutZOO`, `cmaRolloutCBO`.
-/

public section

open MeasureTheory ProbabilityTheory QueryComplexity
open scoped MatrixOrder

namespace Papers.arxiv_2210_05824

/-! ### 1. Parameters and State -/

/-- Hyperparameter bundle for `CMA-ES` in ambient dimension `n` with population size `lam` and
parent count `mu ≤ lam`. -/
@[ext]
structure CMAESParams (n lam mu : ℕ) where
  /-- Parent count does not exceed population size (`μ ≤ λ`). -/
  hmu : mu ≤ lam
  /-- Recombination weights `w_i` indexed by `i : Fin lam`. -/
  weights : Fin lam → ℝ
  /-- Cumulation rate `c_σ` for the conjugate evolution path `p_σ`. -/
  cSigma : ℝ
  /-- Damping factor `d_σ` for step-size adaptation. -/
  dSigma : ℝ
  /-- Cumulation rate `c_c` for the covariance evolution path `p_c`. -/
  cC : ℝ
  /-- Rank-one learning rate `c_1`. -/
  c1 : ℝ
  /-- Rank-`μ` learning rate `c_μ`. -/
  cMu : ℝ
  /-- Mean update learning rate `c_m`. -/
  cM : ℝ
  /-- Variance effective selection mass `μ_{eff}`. -/
  muEff : ℝ

/-- Mutable state of `CMA-ES` in dimension `n`: mean `m`, step size `σ`, evolution paths
`p_σ` and `p_c`, covariance matrix `C`, and generation counter `g`. -/
@[ext]
structure CMAESState (n : ℕ) where
  /-- Current distribution mean `m ∈ ℝ^n`. -/
  mean : EuclideanSpace ℝ (Fin n)
  /-- Current global step size `σ ∈ ℝ`. -/
  sigma : ℝ
  /-- Conjugate evolution path `p_σ ∈ ℝ^n`. -/
  pSigma : EuclideanSpace ℝ (Fin n)
  /-- Covariance evolution path `p_c ∈ ℝ^n`. -/
  pC : EuclideanSpace ℝ (Fin n)
  /-- Covariance matrix `C ∈ ℝ^{n × n}`. -/
  cov : Matrix (Fin n) (Fin n) ℝ
  /-- Generation counter `g`. -/
  gen : ℕ

/-- Standard initialization of `CMA-ES` from initial mean `m₀` and initial step size `σ₀`:
sets `p_σ = 0`, `p_c = 0`, `C = I`, and `g = 0`. -/
def cmaInitialState (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) : CMAESState n where
  mean := m₀
  sigma := σ₀
  pSigma := 0
  pC := 0
  cov := 1
  gen := 0

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaInitialState`. -/
theorem cmaInitialState_def (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    cmaInitialState n m₀ σ₀ =
      { mean := m₀, sigma := σ₀, pSigma := 0, pC := 0, cov := 1, gen := 0 } := by
  unfold cmaInitialState; rfl

/-- Initial mean of `cmaInitialState` equals `m₀`. -/
@[simp, grind =] theorem cmaInitialState_mean (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    (cmaInitialState n m₀ σ₀).mean = m₀ := by
  unfold cmaInitialState; rfl

/-- Initial step size of `cmaInitialState` equals `σ₀`. -/
@[simp, grind =] theorem cmaInitialState_sigma (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    (cmaInitialState n m₀ σ₀).sigma = σ₀ := by
  unfold cmaInitialState; rfl

/-- Initial conjugate evolution path `p_σ` of `cmaInitialState` vanishes. -/
@[simp, grind =] theorem cmaInitialState_pSigma (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n))
    (σ₀ : ℝ) : (cmaInitialState n m₀ σ₀).pSigma = 0 := by
  unfold cmaInitialState; rfl

/-- Initial covariance evolution path `p_c` of `cmaInitialState` vanishes. -/
@[simp, grind =] theorem cmaInitialState_pC (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    (cmaInitialState n m₀ σ₀).pC = 0 := by
  unfold cmaInitialState; rfl

/-- Initial covariance matrix of `cmaInitialState` equals the identity `1`. -/
@[simp, grind =] theorem cmaInitialState_cov (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    (cmaInitialState n m₀ σ₀).cov = 1 := by
  unfold cmaInitialState; rfl

/-- Initial generation counter of `cmaInitialState` equals `0`. -/
@[simp, grind =] theorem cmaInitialState_gen (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    (cmaInitialState n m₀ σ₀).gen = 0 := by
  unfold cmaInitialState; rfl

/-- The initial covariance matrix `I` of `cmaInitialState` is positive semidefinite. -/
theorem cmaInitialState_cov_posSemidef (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    (cmaInitialState n m₀ σ₀).cov.PosSemidef := by
  rw [cmaInitialState_cov]
  exact Matrix.PosSemidef.one

/-- The initial covariance matrix `I` of `cmaInitialState` is positive definite. -/
theorem cmaInitialState_cov_posDef (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    (cmaInitialState n m₀ σ₀).cov.PosDef := by
  rw [cmaInitialState_cov]
  exact Matrix.PosDef.one

/-- The initial covariance matrix `I` of `cmaInitialState` is symmetric. -/
theorem cmaInitialState_cov_isSymm (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    (cmaInitialState n m₀ σ₀).cov.IsSymm :=
  (cmaInitialState_cov_posSemidef n m₀ σ₀).isHermitian.isSymm

/-! ### 2. Sampling, Recombination, Step-Size Control, and Covariance Adaptation -/

/-- Transforms a vector `z ∈ ℝ^n` by `C^{1/2}` (`CFC.sqrt C`), producing `y = C^{1/2} z`. -/
noncomputable def cmaSampleY {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm ((CFC.sqrt C).mulVec (WithLp.ofLp z))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaSampleY`. -/
theorem cmaSampleY_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    cmaSampleY C z =
      (WithLp.equiv 2 (Fin n → ℝ)).symm ((CFC.sqrt C).mulVec (WithLp.ofLp z)) := by
  unfold cmaSampleY; rfl

/-- At `C = I`, `cmaSampleY 1 z = z`. -/
@[simp, grind =]
theorem cmaSampleY_one {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    cmaSampleY (1 : Matrix (Fin n) (Fin n) ℝ) z = z := by
  ext i
  simp [cmaSampleY_def]

/-- Pushing `stdGaussian (EuclideanSpace ℝ (Fin n))` forward along `cmaSampleY C` gives the
centered multivariate Gaussian distribution `multivariateGaussian 0 C`. -/
theorem map_cmaSampleY (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (cmaSampleY C) =
      multivariateGaussian 0 C := by
  have hfn : cmaSampleY C = fun x ↦ 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) x := by
    ext z i
    simp [cmaSampleY_def, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hfn, multivariateGaussian]

/-- Candidate population `x_k = m + σ y_k` for `k : Fin lam`. -/
def cmaCandidates {n lam : ℕ} (m : EuclideanSpace ℝ (Fin n)) (sigma : ℝ)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) : Fin lam → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ m + sigma • y k

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaCandidates`. -/
theorem cmaCandidates_def {n lam : ℕ} (m : EuclideanSpace ℝ (Fin n)) (sigma : ℝ)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) :
    cmaCandidates m sigma y = fun k ↦ m + sigma • y k := by
  unfold cmaCandidates; rfl

/-- Componentwise evaluation of `cmaCandidates`: the `k`-th candidate is `m + σ • y k`. -/
@[simp, grind =]
theorem cmaCandidates_apply {n lam : ℕ} (m : EuclideanSpace ℝ (Fin n)) (sigma : ℝ)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) (k : Fin lam) :
    cmaCandidates m sigma y k = m + sigma • y k := by
  unfold cmaCandidates; rfl

/-- Pushing `multivariateGaussian 0 C` (`C.PosSemidef`) forward along `y ↦ m + σ • y` yields
`multivariateGaussian m (σ ^ 2 • C)`. -/
theorem map_cmaCandidate (n : ℕ) (m : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    (multivariateGaussian 0 C).map (fun y ↦ m + σ • y) =
      multivariateGaussian m (σ ^ 2 • C) := by
  have h1 : (fun y : EuclideanSpace ℝ (Fin n) ↦ m + σ • y) =
      (fun y ↦ m + y) ∘ (σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := rfl
  have : IsGaussian ((multivariateGaussian 0 C).map (fun y ↦ m + σ • y)) := by
    rw [h1, ← Measure.map_map (measurable_const_add m) (by fun_prop)]
    infer_instance
  apply IsGaussian.ext
  · rw [integral_map (by fun_prop) (by fun_prop), integral_id_multivariateGaussian']
    change ∫ x : EuclideanSpace ℝ (Fin n), m + σ • x ∂multivariateGaussian 0 C = m
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ σ • x)
        (multivariateGaussian 0 C) :=
      IsGaussian.integrable_id.smul σ
    rw [integral_add (integrable_const _) hint, integral_const, integral_smul,
      integral_id_multivariateGaussian, smul_zero, add_zero]
    simp
  · rw [h1, ← Measure.map_map (measurable_const_add m) (by fun_prop),
      covarianceBilin_map_const_add]
    ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hC,
      covarianceBilin_multivariateGaussian (hC.smul (sq_nonneg σ))]
    simp [ContinuousLinearMap.adjoint_id, Matrix.smul_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    ring

/-- Weighted recombination step `⟨y⟩_w = ∑_{i=0}^{μ-1} w_i y_{π(i)}`. -/
def cmaRecombination {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin lam)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin mu, params.weights (Fin.castLE params.hmu i) • y (π (Fin.castLE params.hmu i))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaRecombination`. -/
theorem cmaRecombination_def {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin lam)) :
    cmaRecombination params y π =
      ∑ i : Fin mu, params.weights (Fin.castLE params.hmu i) • y (π (Fin.castLE params.hmu i)) := by
  unfold cmaRecombination; rfl

/-- Mean update `m' = m + c_m σ ⟨y⟩_w`. -/
def cmaMeanUpdate {n lam mu : ℕ} (params : CMAESParams n lam mu) (state : CMAESState n)
    (yw : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  state.mean + (params.cM * state.sigma) • yw

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaMeanUpdate`. -/
theorem cmaMeanUpdate_def {n lam mu : ℕ} (params : CMAESParams n lam mu) (state : CMAESState n)
    (yw : EuclideanSpace ℝ (Fin n)) :
    cmaMeanUpdate params state yw = state.mean + (params.cM * state.sigma) • yw := by
  unfold cmaMeanUpdate; rfl

/-- Inverse square root `C^{-1/2} = (CFC.sqrt C)⁻¹` of a covariance matrix `C`. -/
noncomputable def cmaInvSqrtCov {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt C)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaInvSqrtCov`. -/
theorem cmaInvSqrtCov_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    cmaInvSqrtCov C = (CFC.sqrt C)⁻¹ := by
  unfold cmaInvSqrtCov; rfl

/-- At `C = I`, `cmaInvSqrtCov 1 = 1`. -/
@[simp, grind =]
theorem cmaInvSqrtCov_one (n : ℕ) :
    cmaInvSqrtCov (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [cmaInvSqrtCov_def]

/-- For every matrix `C`, `cmaInvSqrtCov C` is positive semidefinite. -/
theorem cmaInvSqrtCov_posSemidef {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (cmaInvSqrtCov C).PosSemidef := by
  rw [cmaInvSqrtCov_def]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).inv

/-- For every matrix `C`, `cmaInvSqrtCov C` is symmetric. -/
theorem cmaInvSqrtCov_isSymm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (cmaInvSqrtCov C).IsSymm :=
  (cmaInvSqrtCov_posSemidef C).isHermitian.isSymm

/-- For positive definite `C`, `cmaInvSqrtCov C` is positive definite. -/
theorem cmaInvSqrtCov_posDef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    (cmaInvSqrtCov C).PosDef := by
  have hpsd : (CFC.sqrt C).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  rw [cmaInvSqrtCov_def]
  refine (hpsd.posDef_iff_det_ne_zero.mpr fun h ↦ ?_).inv
  have hp := hC.det_pos
  rw [← hsq, Matrix.det_mul, h, mul_zero] at hp
  exact lt_irrefl 0 hp

/-- For positive definite `C`, `C^{-1/2} * C * C^{-1/2} = I`. -/
theorem cmaInvSqrtCov_mul_cov_mul_self {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    cmaInvSqrtCov C * C * cmaInvSqrtCov C = 1 := by
  have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt C).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hC.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  calc cmaInvSqrtCov C * C * cmaInvSqrtCov C
      = (CFC.sqrt C)⁻¹ * (CFC.sqrt C * CFC.sqrt C) * (CFC.sqrt C)⁻¹ := by
        rw [cmaInvSqrtCov_def]; nth_rw 2 [← hsq]
    _ = ((CFC.sqrt C)⁻¹ * CFC.sqrt C) * (CFC.sqrt C * (CFC.sqrt C)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- Expected Euclidean norm `𝔼‖𝒩(0, I_n)‖` appearing in the step-size update. -/
noncomputable def cmaExpectedNorm (n : ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaExpectedNorm`. -/
theorem cmaExpectedNorm_def (n : ℕ) :
    cmaExpectedNorm n =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  unfold cmaExpectedNorm; rfl

/-- `cmaExpectedNorm n` is always nonnegative. -/
theorem cmaExpectedNorm_nonneg (n : ℕ) : 0 ≤ cmaExpectedNorm n := by
  rw [cmaExpectedNorm_def]
  exact integral_nonneg fun _ ↦ norm_nonneg _

/-- For every nonzero dimension `n`, `cmaExpectedNorm n` is strictly positive. -/
theorem cmaExpectedNorm_pos (n : ℕ) [NeZero n] : 0 < cmaExpectedNorm n := by
  rw [cmaExpectedNorm_def]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))).norm
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint]
  have hopen : IsOpen (Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)) :=
    isOpen_ne_fun continuous_norm continuous_const
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 : ℝ)
  have hx₀ : x₀ ∈ Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) := by simp [x₀]
  have hmem : x₀ ∈ (stdGaussian (EuclideanSpace ℝ (Fin n))).support := by
    rw [TauCeti.Probability.support_stdGaussian]; trivial
  exact (Measure.mem_support_iff_forall x₀).mp hmem _ (hopen.mem_nhds hx₀)

/-- Conjugate evolution path update
`p_σ' = (1 - c_σ) p_σ + √(c_σ (2 - c_σ) μ_{eff}) C^{-1/2} ⟨y⟩_w`. -/
noncomputable def cmaPSigmaUpdate {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (CinvHalf : Matrix (Fin n) (Fin n) ℝ)
    (yw : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 - params.cSigma) • state.pSigma +
    Real.sqrt (params.cSigma * (2 - params.cSigma) * params.muEff) •
      (WithLp.equiv 2 (Fin n → ℝ)).symm (CinvHalf.mulVec (WithLp.ofLp yw))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaPSigmaUpdate`. -/
theorem cmaPSigmaUpdate_def {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (CinvHalf : Matrix (Fin n) (Fin n) ℝ)
    (yw : EuclideanSpace ℝ (Fin n)) :
    cmaPSigmaUpdate params state CinvHalf yw =
      (1 - params.cSigma) • state.pSigma +
        Real.sqrt (params.cSigma * (2 - params.cSigma) * params.muEff) •
          (WithLp.equiv 2 (Fin n → ℝ)).symm (CinvHalf.mulVec (WithLp.ofLp yw)) := by
  unfold cmaPSigmaUpdate; rfl

/-- Step-size adaptation `σ' = σ * exp((c_σ / d_σ) * (‖p_σ'‖ / expectedNorm - 1))`. -/
noncomputable def cmaSigmaUpdate {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (sigma : ℝ) (pSigma' : EuclideanSpace ℝ (Fin n)) (expectedNorm : ℝ) : ℝ :=
  sigma * Real.exp ((params.cSigma / params.dSigma) * (‖pSigma'‖ / expectedNorm - 1))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaSigmaUpdate`. -/
theorem cmaSigmaUpdate_def {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (sigma : ℝ) (pSigma' : EuclideanSpace ℝ (Fin n)) (expectedNorm : ℝ) :
    cmaSigmaUpdate params sigma pSigma' expectedNorm =
      sigma * Real.exp ((params.cSigma / params.dSigma) * (‖pSigma'‖ / expectedNorm - 1)) := by
  unfold cmaSigmaUpdate; rfl

/-- Step-size adaptation preserves strict positivity of `σ`. -/
theorem cmaSigmaUpdate_pos {n lam mu : ℕ} (params : CMAESParams n lam mu)
    {sigma : ℝ} (hsigma : 0 < sigma) (pSigma' : EuclideanSpace ℝ (Fin n)) (expectedNorm : ℝ) :
    0 < cmaSigmaUpdate params sigma pSigma' expectedNorm := by
  rw [cmaSigmaUpdate_def]
  exact mul_pos hsigma (Real.exp_pos _)

/-- Covariance evolution path update `p_c' = (1 - c_c) p_c + h_σ √(c_c (2 - c_c) μ_{eff}) ⟨y⟩_w`. -/
noncomputable def cmaPCUpdate {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (hSigma : ℝ) (yw : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 - params.cC) • state.pC +
    (hSigma * Real.sqrt (params.cC * (2 - params.cC) * params.muEff)) • yw

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaPCUpdate`. -/
theorem cmaPCUpdate_def {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (hSigma : ℝ) (yw : EuclideanSpace ℝ (Fin n)) :
    cmaPCUpdate params state hSigma yw =
      (1 - params.cC) • state.pC +
        (hSigma * Real.sqrt (params.cC * (2 - params.cC) * params.muEff)) • yw := by
  unfold cmaPCUpdate; rfl

/-- Active covariance weight `w_i^∘ = w_i` if `w_i ≥ 0`, else `w_i * (n / zNormSq)`. -/
noncomputable def cmaWeightCirc (n : ℕ) (w : ℝ) (zNormSq : ℝ) : ℝ :=
  if 0 ≤ w then w else w * ((n : ℝ) / zNormSq)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaWeightCirc`. -/
theorem cmaWeightCirc_def (n : ℕ) (w : ℝ) (zNormSq : ℝ) :
    cmaWeightCirc n w zNormSq = if 0 ≤ w then w else w * ((n : ℝ) / zNormSq) := by
  unfold cmaWeightCirc; rfl

/-- When `0 ≤ w`, `cmaWeightCirc n w zNormSq = w`. -/
@[simp, grind =]
theorem cmaWeightCirc_of_nonneg (n : ℕ) {w : ℝ} (hw : 0 ≤ w) (zNormSq : ℝ) :
    cmaWeightCirc n w zNormSq = w := by
  simp [cmaWeightCirc_def, hw]

/-- When `0 ≤ w`, `cmaWeightCirc n w zNormSq` is nonnegative. -/
theorem cmaWeightCirc_nonneg_of_nonneg (n : ℕ) {w : ℝ} (hw : 0 ≤ w) (zNormSq : ℝ) :
    0 ≤ cmaWeightCirc n w zNormSq := by
  rwa [cmaWeightCirc_of_nonneg n hw zNormSq]

/-- Covariance matrix rank-one plus rank-`μ` update equation. -/
def cmaCovUpdate {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (pC' : EuclideanSpace ℝ (Fin n))
    (ySorted : Fin lam → EuclideanSpace ℝ (Fin n)) (wCirc : Fin lam → ℝ)
    (deltaHSigma : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 + params.c1 * deltaHSigma - params.c1 -
      params.cMu * ∑ j : Fin lam, params.weights j) • state.cov +
    params.c1 • Matrix.vecMulVec (WithLp.ofLp pC') (WithLp.ofLp pC') +
    params.cMu • ∑ i : Fin lam,
      wCirc i • Matrix.vecMulVec (WithLp.ofLp (ySorted i)) (WithLp.ofLp (ySorted i))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaCovUpdate`. -/
theorem cmaCovUpdate_def {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (pC' : EuclideanSpace ℝ (Fin n))
    (ySorted : Fin lam → EuclideanSpace ℝ (Fin n)) (wCirc : Fin lam → ℝ)
    (deltaHSigma : ℝ) :
    cmaCovUpdate params state pC' ySorted wCirc deltaHSigma =
      (1 + params.c1 * deltaHSigma - params.c1 -
          params.cMu * ∑ j : Fin lam, params.weights j) • state.cov +
        params.c1 • Matrix.vecMulVec (WithLp.ofLp pC') (WithLp.ofLp pC') +
        params.cMu • ∑ i : Fin lam,
          wCirc i • Matrix.vecMulVec (WithLp.ofLp (ySorted i)) (WithLp.ofLp (ySorted i)) := by
  unfold cmaCovUpdate; rfl

/-- Full single-generation `CMA-ES` state transition induced by a ranking permutation
`π : Equiv.Perm (Fin lam)`. -/
noncomputable def cmaNextState {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam)) : CMAESState n :=
  let yw := cmaRecombination params y π
  let ySorted : Fin lam → EuclideanSpace ℝ (Fin n) := fun i ↦ y (π i)
  let CinvHalf := cmaInvSqrtCov state.cov
  let pSigma' := cmaPSigmaUpdate params state CinvHalf yw
  let pC' := cmaPCUpdate params state hSigma yw
  let wCirc : Fin lam → ℝ := fun i ↦
    cmaWeightCirc n (params.weights i)
      (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (CinvHalf.mulVec (WithLp.ofLp (ySorted i)))‖ ^ 2)
  { mean := cmaMeanUpdate params state yw
    sigma := cmaSigmaUpdate params state.sigma pSigma' expectedNorm
    pSigma := pSigma', pC := pC'
    cov := cmaCovUpdate params state pC' ySorted wCirc deltaHSigma
    gen := state.gen + 1 }

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaNextState`. -/
theorem cmaNextState_def {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam)) :
    cmaNextState params state y expectedNorm hSigma deltaHSigma π =
      let yw := cmaRecombination params y π
      let ySorted : Fin lam → EuclideanSpace ℝ (Fin n) := fun i ↦ y (π i)
      let CinvHalf := cmaInvSqrtCov state.cov
      let pSigma' := cmaPSigmaUpdate params state CinvHalf yw
      let pC' := cmaPCUpdate params state hSigma yw
      let wCirc : Fin lam → ℝ := fun i ↦ cmaWeightCirc n (params.weights i)
        (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (CinvHalf.mulVec (WithLp.ofLp (ySorted i)))‖ ^ 2)
      { mean := cmaMeanUpdate params state yw
        sigma := cmaSigmaUpdate params state.sigma pSigma' expectedNorm
        pSigma := pSigma', pC := pC'
        cov := cmaCovUpdate params state pC' ySorted wCirc deltaHSigma
        gen := state.gen + 1 } := by
  unfold cmaNextState; rfl

/-- Mean component of `cmaNextState`. -/
@[simp, grind =] theorem cmaNextState_mean {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam)) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).mean =
      cmaMeanUpdate params state (cmaRecombination params y π) := by
  unfold cmaNextState; rfl

/-- Conjugate evolution path component `p_σ` of `cmaNextState`. -/
@[simp, grind =] theorem cmaNextState_pSigma {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam)) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).pSigma =
      cmaPSigmaUpdate params state (cmaInvSqrtCov state.cov) (cmaRecombination params y π) := by
  unfold cmaNextState; rfl

/-- Step-size component `σ` of `cmaNextState`. -/
@[simp, grind =] theorem cmaNextState_sigma {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam)) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).sigma =
      cmaSigmaUpdate params state.sigma
        (cmaPSigmaUpdate params state (cmaInvSqrtCov state.cov) (cmaRecombination params y π))
        expectedNorm := by
  unfold cmaNextState; rfl

/-- Covariance evolution path component `p_c` of `cmaNextState`. -/
@[simp, grind =] theorem cmaNextState_pC {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam)) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).pC =
      cmaPCUpdate params state hSigma (cmaRecombination params y π) := by
  unfold cmaNextState; rfl

/-- Covariance matrix component `C` of `cmaNextState`. -/
@[simp, grind =] theorem cmaNextState_cov {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam)) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).cov =
      cmaCovUpdate params state (cmaPCUpdate params state hSigma (cmaRecombination params y π))
        (fun i ↦ y (π i))
        (fun i ↦ cmaWeightCirc n (params.weights i)
          (‖(WithLp.equiv 2 (Fin n → ℝ)).symm
            ((cmaInvSqrtCov state.cov).mulVec (WithLp.ofLp (y (π i))))‖ ^ 2))
        deltaHSigma := by
  unfold cmaNextState; rfl

/-- Generation counter of `cmaNextState` increments `state.gen` by `1`. -/
@[simp, grind =] theorem cmaNextState_gen {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam)) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).gen = state.gen + 1 := by
  unfold cmaNextState; rfl

/-! ### 3. ZOO-to-CBO Compilation, Query Complexity, and Monotone Invariance -/

/-- One generation of `CMA-ES` packaged as a `ComparisonOnlyIter` sorting the `lam` candidate
points `cmaCandidates state.mean state.sigma y`. -/
@[expose] noncomputable def cmaIter {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) :
    ComparisonOnlyIter (EuclideanSpace ℝ (Fin n)) (CMAESState n) :=
  .sort lam (cmaCandidates state.mean state.sigma y)
    (fun π ↦ cmaNextState params state y expectedNorm hSigma deltaHSigma π)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaIter`. -/
theorem cmaIter_def {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) :
    cmaIter params state y expectedNorm hSigma deltaHSigma =
      .sort lam (cmaCandidates state.mean state.sigma y)
        (fun π ↦ cmaNextState params state y expectedNorm hSigma deltaHSigma π) := by
  unfold cmaIter; rfl

/-- Zeroth-order evaluation count of `cmaIter` equals `lam`. -/
@[simp, grind =] theorem cmaIter_zooM {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n)) (e h d : ℝ) :
    (cmaIter params state y e h d).zooM = lam := by
  unfold cmaIter; rfl

/-- Candidate vector tuple of `cmaIter` equals `cmaCandidates state.mean state.sigma y`. -/
@[simp, grind =] theorem cmaIter_candidates {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n)) (e h d : ℝ) :
    (cmaIter params state y e h d).candidates = cmaCandidates state.mean state.sigma y := by
  dsimp only [cmaIter]
  exact ComparisonOnlyIter.candidates_sort _ _ _

/-- Zeroth-order `OracleAlg` for one generation of `CMA-ES`. -/
noncomputable def cmaStepZOO {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) :
    OracleAlg (EuclideanSpace ℝ (Fin n)) (fun _ ↦ ℝ) (CMAESState n) :=
  (cmaIter params state y expectedNorm hSigma deltaHSigma).toZOOAlg

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaStepZOO`. -/
theorem cmaStepZOO_def {n lam mu : ℕ} (params : CMAESParams n lam mu) (state : CMAESState n)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) (expectedNorm hSigma deltaHSigma : ℝ) :
    cmaStepZOO params state y expectedNorm hSigma deltaHSigma =
      (cmaIter params state y expectedNorm hSigma deltaHSigma).toZOOAlg := by
  unfold cmaStepZOO; rfl

/-- Compiled comparison-based `OracleAlg` for one generation of `CMA-ES`. -/
noncomputable def cmaStepCBO {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) :
    OracleAlg (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (fun _ ↦ ℤ)
      (CMAESState n) :=
  (cmaIter params state y expectedNorm hSigma deltaHSigma).toCBOAlg

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaStepCBO`. -/
theorem cmaStepCBO_def {n lam mu : ℕ} (params : CMAESParams n lam mu) (state : CMAESState n)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) (expectedNorm hSigma deltaHSigma : ℝ) :
    cmaStepCBO params state y expectedNorm hSigma deltaHSigma =
      (cmaIter params state y expectedNorm hSigma deltaHSigma).toCBOAlg := by
  unfold cmaStepCBO; rfl

/-- `K`-generation zeroth-order rollout of `CMA-ES`. -/
noncomputable def cmaRolloutZOO {n lam mu : ℕ} (K : ℕ) (params : CMAESParams n lam mu)
    (init : CMAESState n) (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ) :
    OracleAlg (EuclideanSpace ℝ (Fin n)) (fun _ ↦ ℝ) (CMAESState n) :=
  comparisonOnlyZOORollout K
    (fun k s ↦ cmaIter params s (y k s) expectedNorm (hSigma k) (deltaHSigma k)) init

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaRolloutZOO`. -/
theorem cmaRolloutZOO_def {n lam mu : ℕ} (K : ℕ) (params : CMAESParams n lam mu)
    (init : CMAESState n) (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ) :
    cmaRolloutZOO K params init y expectedNorm hSigma deltaHSigma = comparisonOnlyZOORollout K
      (fun k s ↦ cmaIter params s (y k s) expectedNorm (hSigma k) (deltaHSigma k)) init := by
  unfold cmaRolloutZOO; rfl

/-- `K`-generation comparison-based rollout of `CMA-ES`. -/
noncomputable def cmaRolloutCBO {n lam mu : ℕ} (K : ℕ) (params : CMAESParams n lam mu)
    (init : CMAESState n) (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ) :
    OracleAlg (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (fun _ ↦ ℤ)
      (CMAESState n) :=
  comparisonOnlyRollout K
    (fun k s ↦ cmaIter params s (y k s) expectedNorm (hSigma k) (deltaHSigma k)) init

/-- Definitional unfolding of `Papers.arxiv_2210_05824.cmaRolloutCBO`. -/
theorem cmaRolloutCBO_def {n lam mu : ℕ} (K : ℕ) (params : CMAESParams n lam mu)
    (init : CMAESState n) (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ) :
    cmaRolloutCBO K params init y expectedNorm hSigma deltaHSigma = comparisonOnlyRollout K
      (fun k s ↦ cmaIter params s (y k s) expectedNorm (hSigma k) (deltaHSigma k)) init := by
  unfold cmaRolloutCBO; rfl

/-- One generation of zeroth-order `CMA-ES` makes exactly `lam` function evaluations. -/
theorem cmaStepZOO_queries {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (cmaStepZOO params state y expectedNorm hSigma deltaHSigma).queries f = lam := by
  rw [cmaStepZOO_def, toZOOAlg_queries, cmaIter_zooM]

/-- One generation of comparison-based `CMA-ES` makes `lam * (lam - 1) / 2` oracle queries. -/
theorem cmaStepCBO_queries {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ)
    (O : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℤ) :
    (cmaStepCBO params state y expectedNorm hSigma deltaHSigma).queries O =
      lam * (lam - 1) / 2 := by
  rw [cmaStepCBO_def, cmaIter_def, toCBOAlg_sort_queries]

/-- One generation of comparison-based `CMA-ES` makes at most `lam ^ 2` oracle queries. -/
theorem cmaStepCBO_queries_le {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ)
    (O : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℤ) :
    (cmaStepCBO params state y expectedNorm hSigma deltaHSigma).queries O ≤ lam ^ 2 := by
  rw [cmaStepCBO_def, cmaIter_def]
  exact toCBOAlg_sort_queries_le lam _ _ _ O

/-- A `K`-generation comparison-based `CMA-ES` rollout makes `K * (lam * (lam - 1) / 2)`
oracle queries. -/
theorem cmaRolloutCBO_queries {n lam mu : ℕ} (K : ℕ) (params : CMAESParams n lam mu)
    (init : CMAESState n) (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ)
    (O : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℤ) :
    (cmaRolloutCBO K params init y expectedNorm hSigma deltaHSigma).queries O =
      K * (lam * (lam - 1) / 2) := by
  rw [cmaRolloutCBO_def, comparisonOnlyRollout_def, OracleAlg.queries_foldFin_eq_sum]
  have hstep : ∀ (k : Fin K) (s : CMAESState n),
      ((cmaIter params s (y k s) expectedNorm (hSigma k) (deltaHSigma k)).toCBOAlg
        (fun _ ↦ true)).queries O = lam * (lam - 1) / 2 := fun k s ↦ by
    rw [cmaIter_def, toCBOAlg_sort_queries]
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A `K`-generation comparison-based `CMA-ES` rollout makes at most `K * lam ^ 2`
oracle queries. -/
theorem cmaRolloutCBO_queries_le {n lam mu : ℕ} (K : ℕ) (params : CMAESParams n lam mu)
    (init : CMAESState n) (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ)
    (O : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℤ) :
    (cmaRolloutCBO K params init y expectedNorm hSigma deltaHSigma).queries O ≤ K * lam ^ 2 := by
  rw [cmaRolloutCBO_def]
  exact comparisonOnlyRollout_queries_le K lam _ init _ O fun k s ↦
    (cmaIter_zooM params s (y k s) expectedNorm (hSigma k) (deltaHSigma k)).le

/-- Monotone transformation invariance of one-step `CMA-ES`: composing `f` with any strictly
monotone `φ : ℝ → ℝ` leaves `cmaStepCBO` invariant. -/
theorem cmaStepCBO_comp_strictMono {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    (cmaStepCBO params state y expectedNorm hSigma deltaHSigma).run
        (fun p ↦ comparisonOracle (φ ∘ f) p.1 p.2) =
      (cmaStepCBO params state y expectedNorm hSigma deltaHSigma).run
        (fun p ↦ comparisonOracle f p.1 p.2) := by
  rw [cmaStepCBO_def]
  exact toCBOAlg_run_comp_strictMono _ _ f hφ

/-- Monotone transformation invariance of `K`-step `cmaRolloutCBO`. -/
theorem cmaRolloutCBO_comp_strictMono {n lam mu : ℕ} (K : ℕ) (params : CMAESParams n lam mu)
    (init : CMAESState n) (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    (cmaRolloutCBO K params init y expectedNorm hSigma deltaHSigma).run
        (fun p ↦ comparisonOracle (φ ∘ f) p.1 p.2) =
      (cmaRolloutCBO K params init y expectedNorm hSigma deltaHSigma).run
        (fun p ↦ comparisonOracle f p.1 p.2) := by
  rw [comparisonOracle_comp_strictMono f hφ]

/-- Exact state equality between one-step `cmaStepCBO` and `cmaStepZOO` when objective values on
the candidate population are injective. -/
theorem cmaStepCBO_eq_zoo_of_injective {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hinj : Function.Injective (f ∘ cmaCandidates state.mean state.sigma y)) :
    (cmaStepCBO params state y expectedNorm hSigma deltaHSigma).run
        (fun p ↦ comparisonOracle f p.1 p.2) =
      (cmaStepZOO params state y expectedNorm hSigma deltaHSigma).run f := by
  rw [cmaStepCBO_def, cmaStepZOO_def]
  exact comparisonOnlyIter_cbo_run_eq_of_injective _ f _
    (by rwa [cmaIter_candidates])

/-- Exact state equality between `K`-step `cmaRolloutCBO` and `cmaRolloutZOO` when objective
values on every candidate population are injective. -/
theorem cmaRolloutCBO_eq_zoo_of_injective {n lam mu : ℕ} (K : ℕ) (params : CMAESParams n lam mu)
    (init : CMAESState n) (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hinj : ∀ k s, Function.Injective (f ∘ cmaCandidates s.mean s.sigma (y k s))) :
    (cmaRolloutCBO K params init y expectedNorm hSigma deltaHSigma).run
        (fun p ↦ comparisonOracle f p.1 p.2) =
      (cmaRolloutZOO K params init y expectedNorm hSigma deltaHSigma).run f := by
  rw [cmaRolloutCBO_def, cmaRolloutZOO_def]
  exact comparisonOnlyRollout_run_eq_zoo_of_injective K _ init _ f
    (fun k s ↦ by rw [cmaIter_candidates]; exact hinj k s)

/-! ### 4. Covariance Symmetry and Positive Semidefiniteness Preservation -/

/-- Every real rank-one outer product `v vᵀ = Matrix.vecMulVec v v` is positive semidefinite. -/
theorem vecMulVec_self_posSemidef {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star v

/-- Every real rank-one outer product `v vᵀ = Matrix.vecMulVec v v` is symmetric. -/
theorem vecMulVec_self_isSymm {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.vecMulVec v v).IsSymm :=
  (vecMulVec_self_posSemidef v).isHermitian.isSymm

/-- `cmaCovUpdate` preserves matrix symmetry unconditionally whenever `state.cov` is symmetric. -/
theorem cmaCovUpdate_isSymm {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (pC' : EuclideanSpace ℝ (Fin n))
    (ySorted : Fin lam → EuclideanSpace ℝ (Fin n)) (wCirc : Fin lam → ℝ) (deltaHSigma : ℝ)
    (hsym : state.cov.IsSymm) :
    (cmaCovUpdate params state pC' ySorted wCirc deltaHSigma).IsSymm := by
  rw [cmaCovUpdate_def]
  refine ((hsym.smul _).add ((vecMulVec_self_isSymm _).smul _)).add ?_
  refine Matrix.IsSymm.smul ?_ _
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((vecMulVec_self_isSymm _).smul _).eq

/-- `cmaCovUpdate` preserves positive semidefiniteness when `state.cov.PosSemidef`, the
covariance retention coefficient and learning rates are nonnegative, and `∀ i, 0 ≤ wCirc i`. -/
theorem cmaCovUpdate_posSemidef {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (pC' : EuclideanSpace ℝ (Fin n))
    (ySorted : Fin lam → EuclideanSpace ℝ (Fin n)) (wCirc : Fin lam → ℝ) (deltaHSigma : ℝ)
    (hcov : state.cov.PosSemidef)
    (hcoef : 0 ≤ 1 + params.c1 * deltaHSigma - params.c1 -
      params.cMu * ∑ j : Fin lam, params.weights j)
    (hc1 : 0 ≤ params.c1) (hcMu : 0 ≤ params.cMu) (hw : ∀ i : Fin lam, 0 ≤ wCirc i) :
    (cmaCovUpdate params state pC' ySorted wCirc deltaHSigma).PosSemidef := by
  rw [cmaCovUpdate_def]
  refine ((hcov.smul hcoef).add ((vecMulVec_self_posSemidef _).smul hc1)).add ?_
  refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul hcMu
  exact (vecMulVec_self_posSemidef _).smul (hw i)

/-- `cmaCovUpdate` preserves strict positive definiteness when `state.cov.PosDef` and the
retention coefficient is strictly positive, with nonnegative learning rates and `wCirc`. -/
theorem cmaCovUpdate_posDef {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (pC' : EuclideanSpace ℝ (Fin n))
    (ySorted : Fin lam → EuclideanSpace ℝ (Fin n)) (wCirc : Fin lam → ℝ) (deltaHSigma : ℝ)
    (hcov : state.cov.PosDef)
    (hcoef : 0 < 1 + params.c1 * deltaHSigma - params.c1 -
      params.cMu * ∑ j : Fin lam, params.weights j)
    (hc1 : 0 ≤ params.c1) (hcMu : 0 ≤ params.cMu) (hw : ∀ i : Fin lam, 0 ≤ wCirc i) :
    (cmaCovUpdate params state pC' ySorted wCirc deltaHSigma).PosDef := by
  rw [cmaCovUpdate_def]
  refine ((hcov.smul hcoef).add_posSemidef ((vecMulVec_self_posSemidef _).smul hc1)).add_posSemidef
    ((Matrix.posSemidef_sum Finset.univ fun i _ ↦
      (vecMulVec_self_posSemidef _).smul (hw i)).smul hcMu)

/-- `cmaNextState` preserves covariance matrix symmetry for every permutation `π`. -/
theorem cmaNextState_cov_isSymm {n lam mu : ℕ} (params : CMAESParams n lam mu)
    (state : CMAESState n) (y : Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm hSigma deltaHSigma : ℝ) (π : Equiv.Perm (Fin lam))
    (hsym : state.cov.IsSymm) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).cov.IsSymm :=
  cmaCovUpdate_isSymm params state _ _ _ deltaHSigma hsym

/-- `cmaNextState` preserves covariance positive semidefiniteness for every permutation `π` when
all recombination weights `params.weights i` are nonnegative. -/
theorem cmaNextState_cov_posSemidef_of_nonneg_weights {n lam mu : ℕ}
    (params : CMAESParams n lam mu) (state : CMAESState n)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) (expectedNorm hSigma deltaHSigma : ℝ)
    (π : Equiv.Perm (Fin lam)) (hcov : state.cov.PosSemidef)
    (hcoef : 0 ≤ 1 + params.c1 * deltaHSigma - params.c1 -
      params.cMu * ∑ j : Fin lam, params.weights j)
    (hc1 : 0 ≤ params.c1) (hcMu : 0 ≤ params.cMu)
    (hw : ∀ i : Fin lam, 0 ≤ params.weights i) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).cov.PosSemidef :=
  cmaCovUpdate_posSemidef params state _ _ _ deltaHSigma hcov hcoef hc1 hcMu
    fun i ↦ cmaWeightCirc_nonneg_of_nonneg n (hw i) _

/-- `cmaNextState` preserves covariance positive definiteness for every permutation `π` when
`state.cov.PosDef`, the retention coefficient is strictly positive, `0 ≤ c1`, `0 ≤ cMu`, and all
weights are nonnegative. -/
theorem cmaNextState_cov_posDef_of_nonneg_weights {n lam mu : ℕ}
    (params : CMAESParams n lam mu) (state : CMAESState n)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) (expectedNorm hSigma deltaHSigma : ℝ)
    (π : Equiv.Perm (Fin lam)) (hcov : state.cov.PosDef)
    (hcoef : 0 < 1 + params.c1 * deltaHSigma - params.c1 -
      params.cMu * ∑ j : Fin lam, params.weights j)
    (hc1 : 0 ≤ params.c1) (hcMu : 0 ≤ params.cMu)
    (hw : ∀ i : Fin lam, 0 ≤ params.weights i) :
    (cmaNextState params state y expectedNorm hSigma deltaHSigma π).cov.PosDef :=
  cmaCovUpdate_posDef params state _ _ _ deltaHSigma hcov hcoef hc1 hcMu
    fun i ↦ cmaWeightCirc_nonneg_of_nonneg n (hw i) _

/-- One generation of `cmaStepCBO` preserves covariance positive semidefiniteness against any
comparison oracle `O`. -/
theorem cmaStepCBO_cov_posSemidef_of_nonneg_weights {n lam mu : ℕ}
    (params : CMAESParams n lam mu) (state : CMAESState n)
    (y : Fin lam → EuclideanSpace ℝ (Fin n)) (expectedNorm hSigma deltaHSigma : ℝ)
    (O : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℤ)
    (hcov : state.cov.PosSemidef)
    (hcoef : 0 ≤ 1 + params.c1 * deltaHSigma - params.c1 -
      params.cMu * ∑ j : Fin lam, params.weights j)
    (hc1 : 0 ≤ params.c1) (hcMu : 0 ≤ params.cMu)
    (hw : ∀ i : Fin lam, 0 ≤ params.weights i) :
    ((cmaStepCBO params state y expectedNorm hSigma deltaHSigma).run O).cov.PosSemidef := by
  rw [cmaStepCBO_def, cmaIter_def, ComparisonOnlyIter.toCBOAlg_sort, OracleAlg.run_map]
  exact cmaNextState_cov_posSemidef_of_nonneg_weights params state y expectedNorm hSigma
    deltaHSigma _ hcov hcoef hc1 hcMu hw

/-- A `K`-generation `cmaRolloutCBO` preserves covariance positive semidefiniteness against any
comparison oracle `O`. -/
theorem cmaRolloutCBO_cov_posSemidef_of_nonneg_weights {n lam mu : ℕ} (K : ℕ)
    (params : CMAESParams n lam mu) (init : CMAESState n)
    (y : Fin K → CMAESState n → Fin lam → EuclideanSpace ℝ (Fin n))
    (expectedNorm : ℝ) (hSigma deltaHSigma : Fin K → ℝ)
    (O : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℤ)
    (hcov : init.cov.PosSemidef)
    (hcoef : ∀ k : Fin K, 0 ≤ 1 + params.c1 * deltaHSigma k - params.c1 -
      params.cMu * ∑ j : Fin lam, params.weights j)
    (hc1 : 0 ≤ params.c1) (hcMu : 0 ≤ params.cMu)
    (hw : ∀ i : Fin lam, 0 ≤ params.weights i) :
    ((cmaRolloutCBO K params init y expectedNorm hSigma deltaHSigma).run O).cov.PosSemidef := by
  rw [cmaRolloutCBO_def, comparisonOnlyRollout_def, OracleAlg.run_foldFin]
  induction K generalizing init with
  | zero => simpa using hcov
  | succ K ih =>
    rw [Fin.foldl_succ, cmaIter_def, ComparisonOnlyIter.toCBOAlg_sort, OracleAlg.run_map]
    refine ih _ (fun k s ↦ y k.succ s) (fun k ↦ hSigma k.succ) (fun k ↦ deltaHSigma k.succ)
      (cmaNextState_cov_posSemidef_of_nonneg_weights params init _ expectedNorm (hSigma 0)
        (deltaHSigma 0) _ hcov (hcoef 0) hc1 hcMu hw)
      (fun k ↦ hcoef k.succ)

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witness -/

/-- Concrete `CMA-ES` hyperparameter configuration for `n = 2`, `lam = 4`, `mu = 2`, with
weights `![1/2, 1/2, 0, 0]`, `μ_{eff} = 2`, `c_m = 1`, `c_σ = 4 / 9`, `d_σ = 13 / 9`,
`c_c = 5 / 8`, `c_1 = 1 / 6`, and `c_μ = 1 / 18`. -/
noncomputable def sampleCMAESParams : CMAESParams 2 4 2 where
  hmu := by decide
  weights := ![1 / 2, 1 / 2, 0, 0]
  cSigma := 4 / 9
  dSigma := 13 / 9
  cC := 5 / 8
  c1 := 1 / 6
  cMu := 1 / 18
  cM := 1
  muEff := 2

/-- Definitional unfolding of `Papers.arxiv_2210_05824.sampleCMAESParams`. -/
theorem sampleCMAESParams_def :
    sampleCMAESParams =
      { hmu := by decide, weights := ![1 / 2, 1 / 2, 0, 0], cSigma := 4 / 9, dSigma := 13 / 9,
        cC := 5 / 8, c1 := 1 / 6, cMu := 1 / 18, cM := 1, muEff := 2 } := by
  unfold sampleCMAESParams; rfl

/-- All scalar learning rates of `sampleCMAESParams` are strictly positive, all weights are
nonnegative and sum to `1`, and the covariance retention factor at `δ(h_σ) = 0` is `7 / 9 > 0`. -/
theorem sampleCMAESParams_valid :
    0 < sampleCMAESParams.cSigma ∧ 0 < sampleCMAESParams.dSigma ∧ 0 < sampleCMAESParams.cC ∧
      0 < sampleCMAESParams.c1 ∧ 0 < sampleCMAESParams.cMu ∧ 0 < sampleCMAESParams.cM ∧
      0 < sampleCMAESParams.muEff ∧ (∀ i : Fin 4, 0 ≤ sampleCMAESParams.weights i) ∧
      (∑ j : Fin 4, sampleCMAESParams.weights j = 1) ∧
      1 + sampleCMAESParams.c1 * 0 - sampleCMAESParams.c1 -
        sampleCMAESParams.cMu * ∑ j : Fin 4, sampleCMAESParams.weights j = 7 / 9 := by
  refine ⟨by norm_num [sampleCMAESParams], by norm_num [sampleCMAESParams],
    by norm_num [sampleCMAESParams], by norm_num [sampleCMAESParams],
    by norm_num [sampleCMAESParams], by norm_num [sampleCMAESParams],
    by norm_num [sampleCMAESParams], fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [sampleCMAESParams]
  · simp [sampleCMAESParams, Fin.sum_univ_four]; norm_num
  · simp [sampleCMAESParams, Fin.sum_univ_four]; norm_num

/-- Concrete non-degenerate intended-domain witness in `EuclideanSpace ℝ (Fin 2)` for
`sampleCMAESParams`, `cmaInitialState 2 (WithLp.toLp 2 ![1, 2]) 1`, and objective
`nonSparseQuadratic 2`: `cmaStepCBO` issues `6 ≤ 16` comparison oracle queries, moves the mean
from `(1, 2)` to `(1 / 2, 1)` (strictly decreasing the objective from `5` to `5 / 4`), keeps
`σ > 0`, preserves positive definiteness, positive semidefiniteness, and symmetry of the
covariance matrix, increments `gen` to `1`, equals `cmaStepZOO`, and is invariant under all
strictly monotone objective transformations. -/
theorem cmaStepCBO_sample_witness :
    let m₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let s₀ : CMAESState 2 := cmaInitialState 2 m₀ 1
    let y : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, -1],
        WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![0, 1]]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := nonSparseQuadratic 2
    let O : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℤ :=
      fun p ↦ comparisonOracle f p.1 p.2
    let alg := cmaStepCBO sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0
    let zoo := cmaStepZOO sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0
    alg.queries O = 6 ∧ alg.queries O ≤ 16 ∧
      (alg.run O).mean = WithLp.toLp 2 ![1 / 2, 1] ∧ (alg.run O).mean ≠ s₀.mean ∧
      f (alg.run O).mean < f s₀.mean ∧ 0 < (alg.run O).sigma ∧
      (alg.run O).cov.PosSemidef ∧ (alg.run O).cov.PosDef ∧ (alg.run O).cov.IsSymm ∧
      (alg.run O).gen = 1 ∧ alg.run O = zoo.run f ∧
      (∀ (φ : ℝ → ℝ), StrictMono φ →
        alg.run (fun p ↦ comparisonOracle (φ ∘ f) p.1 p.2) = alg.run O) := by
  intro m₀ s₀ y f O alg zoo
  have hq : alg.queries O = 6 := by
    simpa [alg] using cmaStepCBO_queries sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0 O
  have hqle : alg.queries O ≤ 16 := by
    simpa [alg] using cmaStepCBO_queries_le sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0 O
  have hvals : f ∘ cmaCandidates s₀.mean s₀.sigma y = ![8, 2, 1, 10] := by
    ext i
    fin_cases i <;> (simp [f, s₀, m₀, y, nonSparseQuadratic_def, Fin.sum_univ_two]; norm_num)
  have hvals' : ∀ i : Fin 4,
      f (cmaCandidates s₀.mean s₀.sigma y i) = (![8, 2, 1, 10] : Fin 4 → ℝ) i :=
    fun i ↦ congrFun hvals i
  have hinj : Function.Injective (f ∘ cmaCandidates s₀.mean s₀.sigma y) := by
    intro i j hij
    change f (cmaCandidates s₀.mean s₀.sigma y i) = f (cmaCandidates s₀.mean s₀.sigma y j) at hij
    rw [hvals', hvals'] at hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hmono : Monotone ((f ∘ cmaCandidates s₀.mean s₀.sigma y) ∘ Equiv.swap (0 : Fin 4) 2) := by
    intro i j hij
    change f (cmaCandidates s₀.mean s₀.sigma y (Equiv.swap (0 : Fin 4) 2 i)) ≤
      f (cmaCandidates s₀.mean s₀.sigma y (Equiv.swap (0 : Fin 4) 2 j))
    rw [hvals', hvals']
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [Equiv.swap_apply_def]
  have hperm : (compSortAlg 4 (cmaCandidates s₀.mean s₀.sigma y)).run O = Equiv.swap 0 2 := by
    rw [compSortAlg_run_eq_tupleSort _ f hinj]
    have huniq := Tuple.unique_monotone (Tuple.monotone_sort (f ∘ cmaCandidates s₀.mean s₀.sigma y))
      hmono
    exact Equiv.ext fun k ↦ hinj (congrFun huniq k)
  have hrun_eq : alg.run O =
      cmaNextState sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0 (Equiv.swap 0 2) := by
    rw [show alg = cmaStepCBO sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0 from rfl,
      cmaStepCBO_def, cmaIter_def, ComparisonOnlyIter.toCBOAlg_sort, OracleAlg.run_map, hperm]
  have hmean : (alg.run O).mean = WithLp.toLp 2 ![1 / 2, 1] := by
    rw [hrun_eq, cmaNextState_mean, cmaMeanUpdate_def, cmaRecombination_def]
    ext k
    fin_cases k <;>
      simp [s₀, m₀, y, sampleCMAESParams, Fin.sum_univ_two, Equiv.swap_apply_def] <;> norm_num
  have hne : (alg.run O).mean ≠ s₀.mean := by
    rw [hmean]; intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [s₀, m₀] at h0
  have hdec : f (alg.run O).mean < f s₀.mean := by
    rw [hmean]
    have hf_new : f (WithLp.toLp 2 ![1 / 2, 1]) = 5 / 4 := by
      simp [f, nonSparseQuadratic_def, Fin.sum_univ_two]; norm_num
    have hf_old : f s₀.mean = 5 := by
      simp [f, s₀, m₀, nonSparseQuadratic_def, Fin.sum_univ_two]; norm_num
    linarith
  have hsigma : 0 < (alg.run O).sigma := by
    rw [hrun_eq, cmaNextState_sigma]; exact cmaSigmaUpdate_pos sampleCMAESParams (by simp [s₀]) _ _
  have hvalid := sampleCMAESParams_valid
  have hcoef_pos : 0 < 1 + sampleCMAESParams.c1 * 0 - sampleCMAESParams.c1 -
      sampleCMAESParams.cMu * ∑ j : Fin 4, sampleCMAESParams.weights j := by
    rw [hvalid.2.2.2.2.2.2.2.2.2]; norm_num
  have hcov_pd : (alg.run O).cov.PosDef := by
    rw [hrun_eq]
    exact cmaNextState_cov_posDef_of_nonneg_weights sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0
      (Equiv.swap 0 2) (cmaInitialState_cov_posDef 2 m₀ 1) hcoef_pos
      hvalid.2.2.2.1.le hvalid.2.2.2.2.1.le hvalid.2.2.2.2.2.2.2.1
  exact ⟨hq, hqle, hmean, hne, hdec, hsigma, hcov_pd.posSemidef, hcov_pd,
    hcov_pd.posSemidef.isHermitian.isSymm,
    by rw [hrun_eq, cmaNextState_gen, cmaInitialState_gen],
    cmaStepCBO_eq_zoo_of_injective sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0 f hinj,
    fun φ hφ ↦ cmaStepCBO_comp_strictMono sampleCMAESParams s₀ y (cmaExpectedNorm 2) 1 0 f hφ⟩

end Papers.arxiv_2210_05824
