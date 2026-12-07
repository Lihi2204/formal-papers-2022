module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pelamatti, Rodolphe Le Riche, Céline
   Helbert, Christophette Blanchet-Scalliet, "Coupling and selecting constraints in Bayesian
   optimization under uncertainties", arXiv:2204.00527, https://arxiv.org/abs/2204.00527.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GaussianConditioning
public import PaperLib.Statistics.Bayesian.HypersphereKernel
public import Papers.arxiv_2204_00527.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Multi-Output Constraint Gaussian Process Regression and Feasibility Estimation

Formalization under standard Lean axioms of multi-output Gaussian process (GP) constraint
regression via the output-as-input (OAI) hypersphere decomposition, vanishing angle-hyperparameter
gradients, the integrated objective GP, the stochastic constraint margin process, the multivariate
Gaussian lower-orthant cumulative distribution function, Fubini's identity for the expected
constraint margin, the incumbent best feasible target value, and Monte Carlo
probability-of-feasibility (PoF) estimation and error metrics in Pelamatti, Le Riche, Helbert, and
Blanchet-Scalliet, *Coupling and selecting constraints in Bayesian optimization under
uncertainties* (`arXiv:2204.00527v2`).

## Main declarations

`oaiHypersphereKernel`, `isCovarianceKernel_oaiHypersphereKernel`,
`posDef_hypersphereKernelMatrix_pi_div_three`,
`hypersphereFactor_transpose_mul_self_zero_zero_pi_div_three`,
`hypersphereFactor_transpose_mul_self_ne_kernelMatrix`,
`deriv_hypersphereKernelMatrix_of_le`, `deriv_hypersphereKernelMatrix_of_sin_eq_zero`,
`multiOutputCrossCov`, `multiOutputPosteriorMean`, `multiOutputPosteriorCov`,
`multiOutputPosteriorMean_eq_matrix`, `multiOutputPosteriorCov_eq_matrix`,
`isSymm_multiOutputPosteriorCov_self`, `posSemidef_multiOutputPosteriorCov_self`, `isotopicDesign`,
`card_isotopicDesign`, `gpGramMatrix_isotopicDesign_oai`, `posDef_gpGramMatrix_isotopicDesign_oai`,
`posDef_gpGramMatrix_isotopicDesign_oaiHypersphere`, `integratedObjMean`, `integratedObjCov`,
`integratedObjVar`, `integratedObjStd`, `integratedObjMean_eq_integral`,
`integratedObjMean_eq_expectedObjective`, `integratedObjCov_eq_double_integral`,
`integratedObjCov_symm`, `isCovarianceKernel_integratedObjCov`, `integratedObjVar_nonneg`,
`sq_integratedObjStd`, `zgp_duplicate_density_ne_integratedObjCov`, `mvnLowerOrthantEvent`,
`measurableSet_mvnLowerOrthantEvent`, `mvnLowerOrthantCDF`, `mvnLowerOrthantCDF_mem_Icc`,
`measurable_mvnLowerOrthantCDF`, `multivariateGaussian_diagonal`, `mvnLowerOrthantCDF_diagonal`,
`mvnLowerOrthantCDF_diagonal_of_pos`, `constraintMarginProcess`, `constraintMarginProcess_mem_Icc`,
`not_hasLaw_gaussianReal_constraintMarginProcess`, `expectedFeasibilityProb`,
`expectedConstraintMargin`, `integral_constraintMarginProcess_eq`,
`exists_measurable_hasLaw_multiOutputPosterior`, `incumbentFeasibleTarget`,
`incumbentFeasibleTarget_of_exists_feasible`, `incumbentFeasibleTarget_of_forall_infeasible`,
`mcTrajectoryFeasibleProb`, `mcTrajectoryFeasibleProb_mem_Icc`,
`integral_mcTrajectoryFeasibleProb_eq`, `pofModelingError`, `pofModelingError_mem_Icc`.

## Source correspondence

- `article.tex` Section 4.1 (,
  Eqs. `\eqref{eq:K_G}`, `\eqref{eq:kernelTensorP}`, `\eqref{ZGP}`, and line 406):
  `oaiHypersphereKernel`, `isCovarianceKernel_oaiHypersphereKernel`, `multiOutputCrossCov`,
  `multiOutputPosteriorMean`, `multiOutputPosteriorCov`, `multiOutputPosteriorMean_eq_matrix`,
  `multiOutputPosteriorCov_eq_matrix`, `posSemidef_multiOutputPosteriorCov_self`, `isotopicDesign`,
  `card_isotopicDesign`, `gpGramMatrix_isotopicDesign_oai`, `integratedObjMean`, `integratedObjCov`,
  `integratedObjVar`, `integratedObjStd`, `integratedObjMean_eq_integral`,
  `integratedObjCov_eq_double_integral`, `isCovarianceKernel_integratedObjCov`,
  `integratedObjVar_nonneg`, `zgp_duplicate_density_ne_integratedObjCov`,
  `constraintMarginProcess`, `not_hasLaw_gaussianReal_constraintMarginProcess`.
- `article.tex` Section 4.3 (, line 524):
  `pofModelingError`, `pofModelingError_eq_abs_sum`, `pofModelingError_mem_Icc`.
- `article.tex` Section 6.2.1 (lines 840–845):
  `deriv_hypersphereKernelMatrix_of_le`, `deriv_hypersphereKernelMatrix_of_sin_eq_zero`.
- `article.tex` Appendix B:
  `posDef_hypersphereKernelMatrix_pi_div_three`,
  `hypersphereFactor_transpose_mul_self_zero_zero_pi_div_three`,
  `hypersphereFactor_transpose_mul_self_ne_kernelMatrix`.
- `article.tex` Appendix C (,
  Eq. `\eqref{CurrFeasMin}`): `mvnLowerOrthantEvent`, `mvnLowerOrthantCDF`,
  `mvnLowerOrthantCDF_diagonal`, `mvnLowerOrthantCDF_diagonal_of_pos`, `expectedFeasibilityProb`,
  `expectedConstraintMargin`, `integral_constraintMarginProcess_eq`, `incumbentFeasibleTarget`,
  `incumbentFeasibleTarget_of_exists_feasible`, `incumbentFeasibleTarget_of_forall_infeasible`,
  `mcTrajectoryFeasibleProb`, `mcTrajectoryFeasibleProb_mem_Icc`,
  `integral_mcTrajectoryFeasibleProb_eq`.

## Formalization Notes

- **Section 4.1 (, line 398 of `arXiv:2204.00527v2`)**: Line 398 writes the integrated
  posterior covariance integrand with $\rho_{\mathbf{U}}(\mathbf{u}')\rho_{\mathbf{U}}(\mathbf{u}')$
  rather than $\rho_{\mathbf{U}}(\mathbf{u})\rho_{\mathbf{U}}(\mathbf{u}')$. As witnessed in
  `zgp_duplicate_density_ne_integratedObjCov`, for the genuine probability density
  $\rho_U(u) = \mathbf{1}_{(0, 1]}(u) \cdot 2u$ on $\mathbb{R}$ and unit covariance kernel
  $k_F \equiv 1$, the duplicate-density integral equals $4 / 3 \ne 1$, whereas `integratedObjCov`
  uses the genuine bilinear expectation $\iint k_F^{(t)}(\mathbf{x}, \mathbf{u}, \mathbf{x}',
  \mathbf{u}')\, d\mu(\mathbf{u})\, d\mu(\mathbf{u}') = 1$.
- **Appendix B (, line 1242 vs. line 1238 of `arXiv:2204.00527v2`)**:
  Line 1238 defines the discrete hypersphere covariance kernel via Euclidean inner products of the
  row feature mappings $k(z_m, z_{m'}) = \phi(z_m)^\top \phi(z_{m'})$ of the lower-triangular
  matrix $\mathbf{L}$ (lines 1246–1253), which equals $(\mathbf{L}\mathbf{L}^\top)_{m, m'}$
  (`ProbabilityTheory.hypersphereKernelMatrix`), whereas line 1242 writes
  $\mathbf{T} = \mathbf{L}^\top \mathbf{L}$. As witnessed in
  `hypersphereFactor_transpose_mul_self_ne_kernelMatrix`, for $l = 2$, $\sigma_z = 1$, and
  $\theta_{m, d} = \pi / 3 \in [-\pi, \pi]$, the $(0, 0)$ entry of $\mathbf{L}^\top \mathbf{L}$
  equals $5 / 4 \ne 1$, whereas $\mathbf{L}\mathbf{L}^\top$ is strictly positive definite with
  constant diagonal $\sigma_z^2 = 1$. We use $\mathbf{T} = \mathbf{L}\mathbf{L}^\top$ throughout.
-/

public section

open ProbabilityTheory MeasureTheory Matrix Set WithLp ChanceConstrained
open scoped ENNReal Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2204_00527

/-! ### Output-as-input (OAI) hypersphere kernel and Appendix B transpose note -/

section OAIHypersphere

/-- Output-as-input (OAI) tensor-product covariance kernel on `(X × U) × Fin l` pairing a joint
design-uncertainty kernel `kXU : (X × U) → (X × U) → ℝ` with `hypersphereKernel σ θ` on `Fin l`. -/
noncomputable def oaiHypersphereKernel {X U : Type*} {l : ℕ} (kXU : (X × U) → (X × U) → ℝ)
    (σ : ℝ) (θ : Fin l → Fin l → ℝ) : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ :=
  tensorProductKernel kXU (hypersphereKernel σ θ)
theorem oaiHypersphereKernel_def {X U : Type*} {l : ℕ} (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) :
    oaiHypersphereKernel kXU σ θ = tensorProductKernel kXU (hypersphereKernel σ θ) := by rfl
@[simp, grind =] theorem oaiHypersphereKernel_apply {X U : Type*} {l : ℕ}
    (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ) (θ : Fin l → Fin l → ℝ) (a b : (X × U) × Fin l) :
    oaiHypersphereKernel kXU σ θ a b = kXU a.1 b.1 * hypersphereKernelMatrix σ θ a.2 b.2 := by rfl

/-- If `kXU` is a covariance kernel on `X × U`, then `oaiHypersphereKernel kXU σ θ` is a
covariance kernel on `(X × U) × Fin l`. -/
theorem isCovarianceKernel_oaiHypersphereKernel {X U : Type*} {l : ℕ}
    {kXU : (X × U) → (X × U) → ℝ} (hkXU : IsCovarianceKernel kXU) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) : IsCovarianceKernel (oaiHypersphereKernel kXU σ θ) :=
  isCovarianceKernel_oai_hypersphere hkXU σ θ

/-- At `σ = 1` and constant angle `π / 3 ∈ [-π, π]` for `l = 2`, `hypersphereKernelMatrix` is
strictly positive definite. -/
theorem posDef_hypersphereKernelMatrix_pi_div_three :
    (hypersphereKernelMatrix (1 : ℝ) (fun _ _ : Fin 2 ↦ Real.pi / 3)).PosDef :=
  posDef_hypersphereKernelMatrix one_ne_zero fun _ _ _ ↦ by rw [Real.sin_pi_div_three]; positivity

/-- For `l = 2`, `σ = 1`, and `θ = fun _ _ ↦ π / 3`, entry `(0, 0)` of `Lᵀ * L` equals `5 / 4`
rather than `σ ^ 2 = 1`. -/
theorem hypersphereFactor_transpose_mul_self_zero_zero_pi_div_three :
    ((hypersphereFactor (1 : ℝ) (fun _ _ : Fin 2 ↦ Real.pi / 3))ᵀ *
      hypersphereFactor (1 : ℝ) (fun _ _ : Fin 2 ↦ Real.pi / 3)) 0 0 = 5 / 4 := by
  let θ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ Real.pi / 3
  have h00 : hypersphereCoord θ 0 0 = 1 := hypersphereCoord_zero_zero θ
  have h10 : hypersphereCoord θ 1 0 = 1 / 2 := by
    rw [hypersphereCoord_of_lt (by decide : (0 : Fin 2).1 < (1 : Fin 2).1)]
    simp [θ, Real.cos_pi_div_three]
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, hypersphereFactor_apply, one_mul]
  change hypersphereCoord θ 0 0 * hypersphereCoord θ 0 0 +
      hypersphereCoord θ 1 0 * hypersphereCoord θ 1 0 = 5 / 4
  rw [h00, h10]; norm_num

/-- Counterexample to `T = Lᵀ * L`: for `l = 2`, `σ = 1`, and smooth interior angle
`θ = fun _ _ ↦ π / 3` (where `hypersphereKernelMatrix 1 θ = L * Lᵀ` is strictly positive definite
with unit diagonal), `(hypersphereFactor 1 θ)ᵀ * hypersphereFactor 1 θ` does not equal
`hypersphereKernelMatrix 1 θ`. -/
theorem hypersphereFactor_transpose_mul_self_ne_kernelMatrix :
    (hypersphereFactor (1 : ℝ) (fun _ _ : Fin 2 ↦ Real.pi / 3))ᵀ *
      hypersphereFactor (1 : ℝ) (fun _ _ : Fin 2 ↦ Real.pi / 3) ≠
      hypersphereKernelMatrix (1 : ℝ) (fun _ _ : Fin 2 ↦ Real.pi / 3) := fun heq ↦ by
  have h00 := congrFun (congrFun heq 0) 0
  rw [hypersphereFactor_transpose_mul_self_zero_zero_pi_div_three,
    hypersphereKernelMatrix_diag] at h00
  norm_num at h00
end OAIHypersphere

/-! ### Multi-output posterior mean vector, covariance matrix, and isotopic training designs -/

section MultiOutputPosterior
variable {X U ι : Type*} {l : ℕ}

section CrossCov
variable (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι → (X × U) × Fin l)
/-- Cross-covariance matrix `K_G(x, u; D_g) ∈ ℝ^{l × |ι|}` between all `l` constraint outputs at
`(x, u)` and an OAI constraint design `Dg : ι → (X × U) × Fin l`. -/
def multiOutputCrossCov (x : X) (u : U) : Matrix (Fin l) ι ℝ :=
  Matrix.of fun p i ↦ kG ((x, u), p) (Dg i)
theorem multiOutputCrossCov_def (x : X) (u : U) :
    multiOutputCrossCov kG Dg x u = Matrix.of fun p i ↦ kG ((x, u), p) (Dg i) := by rfl
@[simp, grind =] theorem multiOutputCrossCov_apply (x : X) (u : U) (p : Fin l) (i : ι) :
    multiOutputCrossCov kG Dg x u p i = kG ((x, u), p) (Dg i) := by rfl
end CrossCov

section Conditioned
variable [Fintype ι] [DecidableEq ι]

section MeanDefs
variable (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
  (Dg : ι → (X × U) × Fin l) (yg : ι → ℝ)
/-- Multi-output GP posterior mean vector `m_G^{(t)}(x, u) ∈ EuclideanSpace ℝ (Fin l)`. -/
noncomputable def multiOutputPosteriorMean (x : X) (u : U) : EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 (fun p : Fin l ↦ gpPosteriorMean mG kG Dg 0 yg ((x, u), p))
theorem multiOutputPosteriorMean_def (x : X) (u : U) :
    multiOutputPosteriorMean mG kG Dg yg x u =
      WithLp.toLp 2 (fun p : Fin l ↦ gpPosteriorMean mG kG Dg 0 yg ((x, u), p)) := by rfl
/-- Coordinatewise identity expressing `multiOutputPosteriorMean` via `gpPosteriorMean`. -/
theorem multiOutputPosteriorMean_eq_gpPosteriorMean (x : X) (u : U) (p : Fin l) :
    (multiOutputPosteriorMean mG kG Dg yg x u).ofLp p =
      gpPosteriorMean mG kG Dg 0 yg ((x, u), p) := by rfl
@[simp, grind =] theorem multiOutputPosteriorMean_apply (x : X) (u : U) (p : Fin l) :
    multiOutputPosteriorMean mG kG Dg yg x u p = mG ((x, u), p) +
      gpCrossCov kG Dg ((x, u), p) ⬝ᵥ ((gpGramMatrix kG Dg)⁻¹ *ᵥ (yg - fun i ↦ mG (Dg i))) :=
  gpPosteriorMean_zero_apply mG kG Dg yg ((x, u), p)
/-- Vector-matrix kriging equation for the multi-output posterior mean:
`m_G^{(t)}(x, u) = m_G(x, u) + K_G(x, u; D_g) K_G(D_g, D_g)⁻¹ (y_g - m_G(D_g))`. -/
theorem multiOutputPosteriorMean_eq_matrix (hsymm : ∀ s t, kG s t = kG t s) (x : X) (u : U) :
    (multiOutputPosteriorMean mG kG Dg yg x u).ofLp = (fun p ↦ mG ((x, u), p)) +
      multiOutputCrossCov kG Dg x u *ᵥ ((gpGramMatrix kG Dg)⁻¹ *ᵥ (yg - fun i ↦ mG (Dg i))) := by
  ext p
  change gpPosteriorMean mG kG Dg 0 yg ((x, u), p) = _
  rw [gpPosteriorMean_zero_apply, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, multiOutputCrossCov_apply, gpCrossCov_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hsymm]
end MeanDefs

section CovDefs
variable (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι → (X × U) × Fin l)
/-- Multi-output GP posterior covariance matrix `K_G^{(t)}(x, u; x', u') ∈ ℝ^{l × l}`. -/
noncomputable def multiOutputPosteriorCov (x : X) (u : U) (x' : X) (u' : U) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun p p' : Fin l ↦ gpPosteriorCov kG Dg 0 ((x, u), p) ((x', u'), p')
theorem multiOutputPosteriorCov_def (x : X) (u : U) (x' : X) (u' : U) :
    multiOutputPosteriorCov kG Dg x u x' u' =
      Matrix.of fun p p' : Fin l ↦ gpPosteriorCov kG Dg 0 ((x, u), p) ((x', u'), p') := by rfl
/-- Entrywise identity expressing `multiOutputPosteriorCov` via `gpPosteriorCov`. -/
theorem multiOutputPosteriorCov_eq_gpPosteriorCov (x : X) (u : U) (x' : X) (u' : U) (p p' : Fin l) :
    multiOutputPosteriorCov kG Dg x u x' u' p p' =
      gpPosteriorCov kG Dg 0 ((x, u), p) ((x', u'), p') := by rfl
@[simp, grind =] theorem multiOutputPosteriorCov_apply (x : X) (u : U) (x' : X) (u' : U)
    (p p' : Fin l) :
    multiOutputPosteriorCov kG Dg x u x' u' p p' = kG ((x, u), p) ((x', u'), p') -
      gpCrossCov kG Dg ((x, u), p) ⬝ᵥ
        ((gpGramMatrix kG Dg)⁻¹ *ᵥ gpCrossCov kG Dg ((x', u'), p')) :=
  gpPosteriorCov_zero_apply kG Dg ((x, u), p) ((x', u'), p')
/-- Matrix kriging equation for the multi-output posterior covariance:
`K_G^{(t)}(x, u; x', u') = K_G(x, u; x', u') - K_G(x, u; D_g) K_G(D_g, D_g)⁻¹ K_G(x', u'; D_g)ᵀ`.
-/
theorem multiOutputPosteriorCov_eq_matrix (hsymm : ∀ s t, kG s t = kG t s)
    (x : X) (u : U) (x' : X) (u' : U) :
    multiOutputPosteriorCov kG Dg x u x' u' =
      (Matrix.of fun p p' ↦ kG ((x, u), p) ((x', u'), p')) -
        multiOutputCrossCov kG Dg x u * (gpGramMatrix kG Dg)⁻¹ *
          (multiOutputCrossCov kG Dg x' u')ᵀ := by
  ext p p'
  rw [multiOutputPosteriorCov_def, Matrix.of_apply, gpPosteriorCov_zero_apply, Matrix.sub_apply,
    Matrix.of_apply, Matrix.mul_assoc]
  congr 1
  simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, multiOutputCrossCov_apply, gpCrossCov_apply,
    hsymm]
end CovDefs

/-- Symmetry of the single-point `l × l` posterior covariance matrix when `kG` is symmetric. -/
theorem isSymm_multiOutputPosteriorCov_self {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hsymm : ∀ s t, kG s t = kG t s) (Dg : ι → (X × U) × Fin l) (x : X) (u : U) :
    (multiOutputPosteriorCov kG Dg x u x u).IsSymm := by
  ext p p'; rw [Matrix.transpose_apply, multiOutputPosteriorCov_eq_gpPosteriorCov,
    multiOutputPosteriorCov_eq_gpPosteriorCov, gpPosteriorCov_symm hsymm]

/-- Positive semidefiniteness of `multiOutputPosteriorCov kG Dg x u x u` when `kG` is a covariance
kernel and `gpGramMatrix kG Dg` is positive definite. -/
theorem posSemidef_multiOutputPosteriorCov_self {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hkG : IsCovarianceKernel kG) {Dg : ι → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    (x : X) (u : U) : (multiOutputPosteriorCov kG Dg x u x u).PosSemidef := by
  rw [multiOutputPosteriorCov_def, ← gpGramMatrix_def]
  exact gpGramMatrix_posSemidef (isCovarianceKernel_gpPosteriorCov_zero hkG hDg)
    (fun p : Fin l ↦ ((x, u), p))
end Conditioned

/-- Isotopic OAI design replicating `D : t → X × U` across all `l` constraint outputs `Fin l`. -/
def isotopicDesign {X U : Type*} (l : ℕ) {t : Type*} (D : t → X × U) :
    (t × Fin l) → (X × U) × Fin l := fun ip ↦ (D ip.1, ip.2)
theorem isotopicDesign_def {X U : Type*} (l : ℕ) {t : Type*} (D : t → X × U) :
    isotopicDesign l D = fun ip ↦ (D ip.1, ip.2) := by rfl
@[simp, grind =] theorem isotopicDesign_apply {X U : Type*} (l : ℕ) {t : Type*} (D : t → X × U)
    (ip : t × Fin l) : isotopicDesign l D ip = (D ip.1, ip.2) := by rfl

/-- An isotopic design over `t` input locations and `l` outputs has size `Fintype.card t * l`. -/
theorem card_isotopicDesign (t : Type*) [Fintype t] (l : ℕ) :
    Fintype.card (t × Fin l) = Fintype.card t * l := by rw [Fintype.card_prod, Fintype.card_fin]

/-- On `isotopicDesign l D`, the Gram matrix of `tensorProductKernel kXU kP` factors as the
Kronecker product `gpGramMatrix kXU D ⊗ₖ Matrix.of kP`. -/
theorem gpGramMatrix_isotopicDesign_oai {t : Type*} (kXU : (X × U) → (X × U) → ℝ)
    (kP : Fin l → Fin l → ℝ) (D : t → X × U) :
    gpGramMatrix (tensorProductKernel kXU kP) (isotopicDesign l D) =
      gpGramMatrix kXU D ⊗ₖ Matrix.of kP := by
  rw [gpGramMatrix_def, gpGramMatrix_def]
  exact matrix_tensorProductKernel_eq_kronecker kXU kP D id

/-- Positive definiteness of the Kronecker Gram matrix on a finite isotopic design. -/
theorem posDef_gpGramMatrix_isotopicDesign_oai {t : Type*} [Finite t]
    {kXU : (X × U) → (X × U) → ℝ} {kP : Fin l → Fin l → ℝ} {D : t → X × U}
    (hXU : (gpGramMatrix kXU D).PosDef) (hP : (Matrix.of kP).PosDef) :
    (gpGramMatrix (tensorProductKernel kXU kP) (isotopicDesign l D)).PosDef := by
  rw [gpGramMatrix_isotopicDesign_oai]; exact posDef_kronecker hXU hP

/-- Positive definiteness of the OAI hypersphere Gram matrix on a finite isotopic design. -/
theorem posDef_gpGramMatrix_isotopicDesign_oaiHypersphere {t : Type*} [Finite t]
    {kXU : (X × U) → (X × U) → ℝ} {D : t → X × U} {σ : ℝ} {θ : Fin l → Fin l → ℝ}
    (hXU : (gpGramMatrix kXU D).PosDef) (hσ : σ ≠ 0)
    (hsin : ∀ i k : Fin l, k.1 < i.1 → Real.sin (θ i k) ≠ 0) :
    (gpGramMatrix (oaiHypersphereKernel kXU σ θ) (isotopicDesign l D)).PosDef :=
  posDef_gpGramMatrix_isotopicDesign_oai hXU (posDef_hypersphereKernelMatrix hσ hsin)
end MultiOutputPosterior

/-! ### Integrated objective Gaussian process `Z^{(t)}(x) = E_U[F^{(t)}(x, U)]` -/

section IntegratedObjectiveGP
variable {X U ι : Type*} [MeasurableSpace U] [Fintype ι] [DecidableEq ι]

section MeanDefs
variable (μ : Measure U) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ) (Df : ι → X × U)
  (yf : ι → ℝ)
/-- Posterior mean `m_Z^{(t)}(x) = ∫ u, m_F^{(t)}(x, u) ∂μ` of the integrated objective GP. -/
noncomputable def integratedObjMean (x : X) : ℝ :=
  integratedMean μ (gpPosteriorMean mF kF Df 0 yf) x
theorem integratedObjMean_def (x : X) :
    integratedObjMean μ mF kF Df yf x = integratedMean μ (gpPosteriorMean mF kF Df 0 yf) x := by
  rfl
/-- Integral expression `m_Z^{(t)}(x) = ∫ u, gpPosteriorMean mF kF Df 0 yf (x, u) ∂μ`. -/
theorem integratedObjMean_eq_integral (x : X) :
    integratedObjMean μ mF kF Df yf x = ∫ u, gpPosteriorMean mF kF Df 0 yf (x, u) ∂μ := by rfl
/-- `integratedObjMean` coincides with `expectedObjective` of the curried GP posterior mean. -/
theorem integratedObjMean_eq_expectedObjective (x : X) :
    integratedObjMean μ mF kF Df yf x =
      expectedObjective μ (fun x' u ↦ gpPosteriorMean mF kF Df 0 yf (x', u)) x := by
  rw [integratedObjMean_eq_integral, expectedObjective_apply]
end MeanDefs

@[simp, grind =] theorem integratedObjMean_zero_measure (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι → X × U) (yf : ι → ℝ) (x : X) :
    integratedObjMean (0 : Measure U) mF kF Df yf x = 0 := by simp [integratedObjMean_def]

section CovDefs
variable (μ : Measure U) (kF : (X × U) → (X × U) → ℝ) (Df : ι → X × U)
/-- Posterior covariance `k_Z^{(t)}(x, x') = ∫ u, ∫ u', k_F^{(t)}((x, u), (x', u')) ∂μ ∂μ`. -/
noncomputable def integratedObjCov (x x' : X) : ℝ := integratedCov μ (gpPosteriorCov kF Df 0) x x'
theorem integratedObjCov_def (x x' : X) :
    integratedObjCov μ kF Df x x' = integratedCov μ (gpPosteriorCov kF Df 0) x x' := by rfl
/-- Double-integral expression for `integratedObjCov`. -/
theorem integratedObjCov_eq_double_integral (x x' : X) :
    integratedObjCov μ kF Df x x' =
      ∫ u, ∫ u', gpPosteriorCov kF Df 0 (x, u) (x', u') ∂μ ∂μ := by rfl
/-- Posterior variance `(σ_Z^{(t)}(x))^2 = k_Z^{(t)}(x, x)` of the integrated objective GP. -/
noncomputable def integratedObjVar (x : X) : ℝ := integratedObjCov μ kF Df x x
theorem integratedObjVar_def (x : X) :
    integratedObjVar μ kF Df x = integratedObjCov μ kF Df x x := by rfl
@[simp, grind =] theorem integratedObjVar_apply (x : X) :
    integratedObjVar μ kF Df x = integratedObjCov μ kF Df x x := by rfl
/-- Posterior standard deviation `σ_Z^{(t)}(x) = √(k_Z^{(t)}(x, x))`. -/
noncomputable def integratedObjStd (x : X) : ℝ := Real.sqrt (integratedObjVar μ kF Df x)
theorem integratedObjStd_def (x : X) :
    integratedObjStd μ kF Df x = Real.sqrt (integratedObjVar μ kF Df x) := by rfl
@[simp, grind =] theorem integratedObjStd_apply (x : X) :
    integratedObjStd μ kF Df x = Real.sqrt (integratedObjCov μ kF Df x x) := by rfl
end CovDefs

@[simp, grind =] theorem integratedObjCov_zero_measure (kF : (X × U) → (X × U) → ℝ)
    (Df : ι → X × U) (x x' : X) : integratedObjCov (0 : Measure U) kF Df x x' = 0 := by
  simp [integratedObjCov_def]

/-- Symmetry of `integratedObjCov` when `kF` is symmetric and the product section is integrable. -/
theorem integratedObjCov_symm (μ : Measure U) [SFinite μ] {kF : (X × U) → (X × U) → ℝ}
    (hsymm : ∀ s t, kF s t = kF t s) (Df : ι → X × U) {x x' : X}
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov kF Df 0 (x, p.1) (x', p.2)) (μ.prod μ)) :
    integratedObjCov μ kF Df x x' = integratedObjCov μ kF Df x' x :=
  integratedCov_symm μ (gpPosteriorCov_symm hsymm Df 0) hprod

section Positivity
variable (μ : Measure U) [IsProbabilityMeasure μ] {kF : (X × U) → (X × U) → ℝ} {Df : ι → X × U}
/-- Covariance-kernel validity of `integratedObjCov μ kF Df`. -/
theorem isCovarianceKernel_integratedObjCov (hkF : IsCovarianceKernel kF)
    (hDf : (gpGramMatrix kF Df).PosDef)
    (hdiag : ∀ x, Integrable (fun u ↦ gpPosteriorCov kF Df 0 (x, u) (x, u)) μ)
    (hprod : ∀ x x',
      Integrable (fun p : U × U ↦ gpPosteriorCov kF Df 0 (x, p.1) (x', p.2)) (μ.prod μ)) :
    IsCovarianceKernel (integratedObjCov μ kF Df) :=
  isCovarianceKernel_integratedCov μ (isCovarianceKernel_gpPosteriorCov_zero hkF hDf) hdiag hprod
/-- Nonnegativity of `integratedObjVar μ kF Df x` when the sections at `x` are integrable. -/
theorem integratedObjVar_nonneg (hkF : IsCovarianceKernel kF) (hDf : (gpGramMatrix kF Df).PosDef)
    (x : X) (hdiag : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (x, u) (x, u)) μ)
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov kF Df 0 (x, p.1) (x, p.2)) (μ.prod μ)) :
    0 ≤ integratedObjVar μ kF Df x := by
  let k0 : (Unit × U) → (Unit × U) → ℝ := fun a b ↦ gpPosteriorCov kF Df 0 (x, a.2) (x, b.2)
  have hk0 : IsCovarianceKernel k0 :=
    (isCovarianceKernel_gpPosteriorCov_zero hkF hDf).comp (fun a : Unit × U ↦ (x, a.2))
  exact (isCovarianceKernel_integratedCov μ hk0 (fun _ ↦ hdiag) (fun _ _ ↦ hprod)).diag_nonneg ()
/-- Squaring `integratedObjStd` recovers `integratedObjVar`. -/
theorem sq_integratedObjStd (hkF : IsCovarianceKernel kF) (hDf : (gpGramMatrix kF Df).PosDef)
    (x : X) (hdiag : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (x, u) (x, u)) μ)
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov kF Df 0 (x, p.1) (x, p.2)) (μ.prod μ)) :
    integratedObjStd μ kF Df x ^ 2 = integratedObjVar μ kF Df x :=
  Real.sq_sqrt (integratedObjVar_nonneg μ hkF hDf x hdiag hprod)
end Positivity
end IntegratedObjectiveGP

/-! ### Multivariate Gaussian lower-orthant CDF and diagonal factorization -/

section MultivariateOrthantCDF
/-- Closed lower orthant `{y ∈ EuclideanSpace ℝ (Fin l) | ∀ p, y.ofLp p ≤ 0}`. -/
def mvnLowerOrthantEvent (l : ℕ) : Set (EuclideanSpace ℝ (Fin l)) := {y | ∀ p : Fin l, y.ofLp p ≤ 0}
theorem mvnLowerOrthantEvent_def (l : ℕ) :
    mvnLowerOrthantEvent l = {y | ∀ p : Fin l, y.ofLp p ≤ 0} := by rfl
@[simp, grind =] theorem mem_mvnLowerOrthantEvent_iff {l : ℕ} {y : EuclideanSpace ℝ (Fin l)} :
    y ∈ mvnLowerOrthantEvent l ↔ ∀ p : Fin l, y.ofLp p ≤ 0 := by rfl
/-- `mvnLowerOrthantEvent l` is closed in `EuclideanSpace ℝ (Fin l)`. -/
theorem isClosed_mvnLowerOrthantEvent (l : ℕ) : IsClosed (mvnLowerOrthantEvent l) := by
  have heq : mvnLowerOrthantEvent l = ⋂ p : Fin l, {y : EuclideanSpace ℝ (Fin l) | y.ofLp p ≤ 0} :=
    by ext y; simp
  exact heq ▸ isClosed_iInter fun p ↦ isClosed_le (PiLp.continuous_apply 2 _ p) continuous_const
/-- `mvnLowerOrthantEvent l` is Borel measurable in `EuclideanSpace ℝ (Fin l)`. -/
theorem measurableSet_mvnLowerOrthantEvent (l : ℕ) : MeasurableSet (mvnLowerOrthantEvent l) :=
  (isClosed_mvnLowerOrthantEvent l).measurableSet

section OrthantCDF
variable {l : ℕ}
/-- Multivariate Gaussian lower-orthant cumulative probability
`Φ(0 - m, S) = (multivariateGaussian m S).real (mvnLowerOrthantEvent l)`. -/
noncomputable def mvnLowerOrthantCDF (m : EuclideanSpace ℝ (Fin l))
    (S : Matrix (Fin l) (Fin l) ℝ) : ℝ :=
  (multivariateGaussian m S).real (mvnLowerOrthantEvent l)
theorem mvnLowerOrthantCDF_def (m : EuclideanSpace ℝ (Fin l)) (S : Matrix (Fin l) (Fin l) ℝ) :
    mvnLowerOrthantCDF m S = (multivariateGaussian m S).real (mvnLowerOrthantEvent l) := by rfl
/-- `mvnLowerOrthantCDF m S` always lies in `[0, 1]`. -/
theorem mvnLowerOrthantCDF_mem_Icc (m : EuclideanSpace ℝ (Fin l)) (S : Matrix (Fin l) (Fin l) ℝ) :
    mvnLowerOrthantCDF m S ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
/-- Joint Borel measurability of `(m, S) ↦ mvnLowerOrthantCDF m S`. -/
theorem measurable_mvnLowerOrthantCDF :
    Measurable (Function.uncurry (mvnLowerOrthantCDF (l := l))) :=
  (Measure.measurable_measure.mp (measurable_multivariateGaussian (ι := Fin l))
    (mvnLowerOrthantEvent l) (measurableSet_mvnLowerOrthantEvent l)).ennreal_toReal

private lemma posSemidef_diagonal_of_nonneg {d : Fin l → ℝ} (hd : ∀ p, 0 ≤ d p) :
    (Matrix.diagonal d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      by_cases h : i = j; · subst h; simp
      · simp [h, Ne.symm h]) fun x ↦ ?_
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial]
  exact Finset.sum_nonneg fun p _ ↦ by nlinarith [hd p, mul_self_nonneg (x p)]

/-- A multivariate Gaussian measure with nonnegative diagonal covariance `Matrix.diagonal d` is the
pushforward under `WithLp.toLp 2` of the product of independent 1D Gaussian marginals. -/
theorem multivariateGaussian_diagonal (m : EuclideanSpace ℝ (Fin l)) {d : Fin l → ℝ}
    (hd : ∀ p, 0 ≤ d p) :
    multivariateGaussian m (Matrix.diagonal d) =
      (Measure.pi fun p : Fin l ↦
        gaussianReal (m.ofLp p) (Real.toNNReal (d p))).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun; ext t
  rw [charFun_multivariateGaussian (posSemidef_diagonal_of_nonneg hd), charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]; congr 1; rw [PiLp.inner_apply]
  have hquad : (t.ofLp ⬝ᵥ Matrix.diagonal d *ᵥ t.ofLp) = ∑ p : Fin l, d p * (t.ofLp p) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hquad]; push_cast; rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.coe_toNNReal (d p) (hd p)]
  simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Diagonal factorization of `mvnLowerOrthantCDF` for nonnegative variances `d p ≥ 0`. -/
theorem mvnLowerOrthantCDF_diagonal (m : EuclideanSpace ℝ (Fin l)) {d : Fin l → ℝ}
    (hd : ∀ p, 0 ≤ d p) :
    mvnLowerOrthantCDF m (Matrix.diagonal d) =
      ∏ p : Fin l, (gaussianReal (m.ofLp p) (Real.toNNReal (d p))).real (Set.Iic 0) := by
  rw [mvnLowerOrthantCDF_def, multivariateGaussian_diagonal m hd,
    map_measureReal_apply (WithLp.measurable_toLp 2 _) (measurableSet_mvnLowerOrthantEvent l)]
  have hpre : WithLp.toLp 2 ⁻¹' mvnLowerOrthantEvent l =
      Set.pi Set.univ (fun _ : Fin l ↦ Set.Iic (0 : ℝ)) := by ext y; simp [Pi.le_def]
  rw [hpre, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]; rfl

/-- Standard-normal CDF product formula `∏ p, Φ(-m_p / √(d_p))` when `d p > 0` for all `p`. -/
theorem mvnLowerOrthantCDF_diagonal_of_pos (m : EuclideanSpace ℝ (Fin l)) {d : Fin l → ℝ}
    (hd : ∀ p, 0 < d p) :
    mvnLowerOrthantCDF m (Matrix.diagonal d) =
      ∏ p : Fin l, cdf (gaussianReal 0 1) (-m.ofLp p / Real.sqrt (d p)) := by
  rw [mvnLowerOrthantCDF_diagonal m (fun p ↦ (hd p).le)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hv : Real.toNNReal (d p) ≠ 0 := by simp [hd p]
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (m.ofLp p) hv 0,
    Real.coe_toNNReal (d p) (hd p).le, zero_sub]
end OrthantCDF
end MultivariateOrthantCDF

/-! ### Stochastic constraint margin process `C^{(t)}(x)`, non-Gaussianity, and Fubini identity -/

section ConstraintMarginProcess
variable {Ω X U ι : Type*} [MeasurableSpace U] {l : ℕ}

section ProcessBasic
variable (μ : Measure U) (α : ℝ) (G : Ω → X → U → Fin l → ℝ)
/-- Stochastic constraint margin process `C(ω, x) = 1 - α - μ.real {u | ∀ p, G ω x u p ≤ 0}`. -/
noncomputable def constraintMarginProcess (ω : Ω) (x : X) : ℝ :=
  chanceConstraintMargin μ (fun p x' u ↦ G ω x' u p) α x
theorem constraintMarginProcess_def (ω : Ω) (x : X) :
    constraintMarginProcess μ α G ω x = chanceConstraintMargin μ (fun p x' u ↦ G ω x' u p) α x := by
  rfl
@[simp, grind =] theorem constraintMarginProcess_apply (ω : Ω) (x : X) :
    constraintMarginProcess μ α G ω x =
      1 - α - μ.real (jointSatisfiedEvent (fun p x' u ↦ G ω x' u p) x) := by
  rw [constraintMarginProcess_def, chanceConstraintMargin_apply, jointFeasibilityProb_apply]

/-- Integral-indicator representation `C(ω, x) = 1 - α - ∫ u, 1_{G(ω, x, u) ≤ 0} ∂μ`. -/
theorem constraintMarginProcess_eq_integral_indicator (ω : Ω) (x : X)
    (hm : MeasurableSet (jointSatisfiedEvent (fun p x' u ↦ G ω x' u p) x)) :
    constraintMarginProcess μ α G ω x = 1 - α -
      ∫ u, (jointSatisfiedEvent (fun p x' u ↦ G ω x' u p) x).indicator (fun _ ↦ (1 : ℝ)) u ∂μ := by
  rw [constraintMarginProcess_def, chanceConstraintMargin_apply,
    jointFeasibilityProb_eq_integral_indicator μ _ x hm]

/-- Under a probability measure `μ`, `constraintMarginProcess μ α G ω x ∈ [-α, 1 - α]`. -/
theorem constraintMarginProcess_mem_Icc [IsProbabilityMeasure μ] (ω : Ω) (x : X) :
    constraintMarginProcess μ α G ω x ∈ Set.Icc (-α) (1 - α) := by
  have hprob := jointFeasibilityProb_mem_Icc μ (fun p x' u ↦ G ω x' u p) x
  rw [constraintMarginProcess_def, chanceConstraintMargin_apply]
  exact ⟨by linarith [hprob.2], by linarith [hprob.1]⟩

/-- **Non-Gaussianity of `C^{(t)}(x)`**: because `constraintMarginProcess` is bounded above by
`1 - α` whereas every nondegenerate Gaussian measure assigns strictly positive mass to `(1 - α, ∞)`,
`ω ↦ constraintMarginProcess μ α G ω x` never has law `gaussianReal m v` for any `v ≠ 0`. -/
theorem not_hasLaw_gaussianReal_constraintMarginProcess [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure μ] (x : X) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ HasLaw (fun ω ↦ constraintMarginProcess μ α G ω x) (gaussianReal m v) P := fun hLaw ↦ by
  have hpos : 0 < (gaussianReal m v).real (Set.Ioi (1 - α)) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hempty : (fun ω ↦ constraintMarginProcess μ α G ω x) ⁻¹' Set.Ioi (1 - α) = ∅ := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (constraintMarginProcess_mem_Icc μ α G ω x).2
  have hzero : (gaussianReal m v).real (Set.Ioi (1 - α)) = 0 := by
    rw [← hLaw.map_eq, Measure.real,
      Measure.map_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Ioi, hempty,
      measure_empty, ENNReal.toReal_zero]
  linarith
end ProcessBasic

section ExpectedMargin
variable [Fintype ι] [DecidableEq ι]

section Defs
variable (μ : Measure U) (α : ℝ) (mG : (X × U) × Fin l → ℝ)
  (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι → (X × U) × Fin l) (yg : ι → ℝ)
/-- Expected probability of feasibility
`PoF^{(t)}(x) = ∫ u, Φ(0 - m_G^{(t)}(x, u), K_G^{(t)}(x, u; x, u)) ∂μ`. -/
noncomputable def expectedFeasibilityProb (x : X) : ℝ :=
  ∫ u, mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg x u)
    (multiOutputPosteriorCov kG Dg x u x u) ∂μ
theorem expectedFeasibilityProb_def (x : X) :
    expectedFeasibilityProb μ mG kG Dg yg x =
      ∫ u, mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg x u)
        (multiOutputPosteriorCov kG Dg x u x u) ∂μ := by rfl
/-- Expected constraint margin
`E[C^{(t)}(x)] = 1 - α - ∫ u, Φ(0 - m_G^{(t)}(x, u), K_G^{(t)}(x, u; x, u)) ∂μ`. -/
noncomputable def expectedConstraintMargin (x : X) : ℝ :=
  1 - α - ∫ u, mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg x u)
    (multiOutputPosteriorCov kG Dg x u x u) ∂μ
theorem expectedConstraintMargin_def (x : X) :
    expectedConstraintMargin μ α mG kG Dg yg x =
      1 - α - ∫ u, mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg x u)
        (multiOutputPosteriorCov kG Dg x u x u) ∂μ := by rfl
/-- Relation `expectedConstraintMargin = 1 - α - expectedFeasibilityProb`. -/
theorem expectedConstraintMargin_eq_one_sub_expectedFeasibilityProb (x : X) :
    expectedConstraintMargin μ α mG kG Dg yg x =
      1 - α - expectedFeasibilityProb μ mG kG Dg yg x := by rfl
end Defs

@[simp, grind =] theorem expectedFeasibilityProb_zero_measure (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι → (X × U) × Fin l) (yg : ι → ℝ)
    (x : X) : expectedFeasibilityProb (0 : Measure U) mG kG Dg yg x = 0 := by
  simp [expectedFeasibilityProb_def]

section Bounds
variable {mG : (X × U) × Fin l → ℝ} {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
  {Dg : ι → (X × U) × Fin l}

/-- Integrability of `u ↦ mvnLowerOrthantCDF (m_G^{(t)}(x, u)) (K_G^{(t)}(x, u; x, u))` under any
finite measure `μ` when the prior mean and kernel sections at `x` are measurable in `u`. -/
theorem integrable_mvnLowerOrthantCDF_multiOutputPosterior (μ : Measure U) [IsFiniteMeasure μ]
    (hsymm : ∀ s t, kG s t = kG t s)
    (yg : ι → ℝ) {x : X} (hmG : ∀ p, Measurable fun u ↦ mG ((x, u), p))
    (hkD : ∀ p i, Measurable fun u ↦ kG ((x, u), p) (Dg i))
    (hkself : ∀ p p', Measurable fun u ↦ kG ((x, u), p) ((x, u), p')) :
    Integrable (fun u ↦ mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg x u)
      (multiOutputPosteriorCov kG Dg x u x u)) μ := by
  have hkD' (p : Fin l) (i : ι) : Measurable fun u ↦ kG (Dg i) ((x, u), p) := by
    convert hkD p i using 1; ext u; exact hsymm _ _
  have hm_meas : Measurable fun u ↦ multiOutputPosteriorMean mG kG Dg yg x u := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun p ↦ ?_)
    simp only [gpPosteriorMean_zero_apply, dotProduct, gpCrossCov_apply]
    exact (hmG p).add (Finset.measurable_sum _ fun i _ ↦ (hkD' p i).mul_const _)
  have hS_meas : Measurable fun u ↦ multiOutputPosteriorCov kG Dg x u x u := by
    refine Measurable.of_eval_matrix _ fun p p' ↦ ?_
    simp only [multiOutputPosteriorCov_def, Matrix.of_apply, gpPosteriorCov_zero_apply, dotProduct,
      Matrix.mulVec, gpCrossCov_apply]
    refine (hkself p p').sub (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact (hkD' p i).mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hkD' p' j))
  refine Integrable.of_bound
    (measurable_mvnLowerOrthantCDF.comp (hm_meas.prodMk hS_meas)).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ ?_)
  have hb := mvnLowerOrthantCDF_mem_Icc (multiOutputPosteriorMean mG kG Dg yg x u)
    (multiOutputPosteriorCov kG Dg x u x u)
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2

/-- Under a probability measure `μ`, `expectedFeasibilityProb ∈ [0, 1]` when integrable. -/
theorem expectedFeasibilityProb_mem_Icc (μ : Measure U) [IsProbabilityMeasure μ] {yg : ι → ℝ}
    {x : X} (hint : Integrable (fun u ↦ mvnLowerOrthantCDF
      (multiOutputPosteriorMean mG kG Dg yg x u) (multiOutputPosteriorCov kG Dg x u x u)) μ) :
    expectedFeasibilityProb μ mG kG Dg yg x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun _ ↦ (mvnLowerOrthantCDF_mem_Icc _ _).1,
    (integral_mono hint (integrable_const (1 : ℝ)) fun _ ↦
      (mvnLowerOrthantCDF_mem_Icc _ _).2).trans_eq (by simp)⟩

/-- Under a probability measure `μ`, `expectedConstraintMargin ∈ [-α, 1 - α]` when integrable. -/
theorem expectedConstraintMargin_mem_Icc (μ : Measure U) [IsProbabilityMeasure μ] (α : ℝ)
    {yg : ι → ℝ} {x : X} (hint : Integrable (fun u ↦ mvnLowerOrthantCDF
      (multiOutputPosteriorMean mG kG Dg yg x u) (multiOutputPosteriorCov kG Dg x u x u)) μ) :
    expectedConstraintMargin μ α mG kG Dg yg x ∈ Set.Icc (-α) (1 - α) := by
  have hp := expectedFeasibilityProb_mem_Icc μ hint
  rw [expectedConstraintMargin_eq_one_sub_expectedFeasibilityProb]
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
end Bounds

/-- **Fubini expected constraint margin identity**: if `(ω, u) ↦ G ω x u p` is jointly measurable
for each `p : Fin l` and for every `u : U` the vector `ω ↦ WithLp.toLp 2 (G ω x u)` has marginal
law `multivariateGaussian (multiOutputPosteriorMean mG kG Dg yg x u)
(multiOutputPosteriorCov kG Dg x u x u)` under `P`, then
`∫ ω, constraintMarginProcess μ α G ω x ∂P = 1 - α - ∫ u, mvnLowerOrthantCDF ... ∂μ`. -/
theorem integral_constraintMarginProcess_eq [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure U) [IsProbabilityMeasure μ] (α : ℝ)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι → (X × U) × Fin l) (yg : ι → ℝ) (G : Ω → X → U → Fin l → ℝ) (x : X)
    (hG_meas : ∀ p : Fin l, Measurable fun q : Ω × U ↦ G q.1 x q.2 p)
    (hG_law : ∀ u : U, HasLaw (fun ω ↦ WithLp.toLp 2 (G ω x u))
      (multivariateGaussian (multiOutputPosteriorMean mG kG Dg yg x u)
        (multiOutputPosteriorCov kG Dg x u x u)) P) :
    ∫ ω, constraintMarginProcess μ α G ω x ∂P =
      1 - α - ∫ u, mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg x u)
        (multiOutputPosteriorCov kG Dg x u x u) ∂μ := by
  let E : Set (Ω × U) := {q | ∀ p : Fin l, G q.1 x q.2 p ≤ 0}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ p : Fin l, {q : Ω × U | G q.1 x q.2 p ≤ 0} := by ext q; simp [E]
    exact heq ▸ MeasurableSet.iInter fun p ↦ measurableSet_le (hG_meas p) measurable_const
  let f : Ω → U → ℝ := fun ω u ↦ E.indicator (1 : Ω × U → ℝ) (ω, u)
  have hf_int : Integrable (Function.uncurry f) (P.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hslice_ω : ∀ ω : Ω,
      ∫ u, f ω u ∂μ = μ.real (jointSatisfiedEvent (fun p x' u ↦ G ω x' u p) x) := fun ω ↦ by
    have hsec : Prod.mk ω ⁻¹' E = jointSatisfiedEvent (fun p x' u ↦ G ω x' u p) x := by
      ext u; simp [E]
    have hind : f ω = (Prod.mk ω ⁻¹' E).indicator (1 : U → ℝ) := by
      ext u; by_cases h : (ω, u) ∈ E <;> simp [f, h]
    rw [hind, integral_indicator_one (hE_meas.preimage measurable_prodMk_left), hsec]
  have hslice_u : ∀ u : U,
      ∫ ω, f ω u ∂P = mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg x u)
        (multiOutputPosteriorCov kG Dg x u x u) := fun u ↦ by
    have hind : (fun ω ↦ f ω u) = ((fun ω ↦ (ω, u)) ⁻¹' E).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : (ω, u) ∈ E <;> simp [f, h]
    have hEu_eq : (fun ω ↦ (ω, u)) ⁻¹' E =
        (fun ω ↦ WithLp.toLp 2 (G ω x u)) ⁻¹' mvnLowerOrthantEvent l := by ext ω; simp [E]
    rw [hind, integral_indicator_one (hE_meas.preimage measurable_prodMk_right), hEu_eq,
      mvnLowerOrthantCDF_def, ← (hG_law u).map_eq, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hG_law u).aemeasurable
        (measurableSet_mvnLowerOrthantEvent l)]
  have hfub := integral_integral_swap hf_int
  simp_rw [hslice_ω, hslice_u] at hfub
  have hint_ω : Integrable (fun ω ↦ μ.real (jointSatisfiedEvent (fun p x' u ↦ G ω x' u p) x)) P :=
    hf_int.integral_prod_left.congr (ae_of_all _ hslice_ω)
  simp_rw [constraintMarginProcess_apply]
  rw [integral_sub (integrable_const (1 - α)) hint_ω, integral_const, probReal_univ, one_smul,
    hfub]

/-- **Intended-domain realization witness**: whenever the multi-output posterior mean and covariance
at `x` are measurable in `u`, `(EuclideanSpace ℝ (Fin l), stdGaussian)` supports a jointly
measurable trajectory family realizing the posterior marginal Gaussian laws at all `u : U`. -/
theorem exists_measurable_hasLaw_multiOutputPosterior
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι → (X × U) × Fin l) (yg : ι → ℝ) (x : X)
    (hm_meas : Measurable fun u : U ↦ multiOutputPosteriorMean mG kG Dg yg x u)
    (hS_meas : Measurable fun u : U ↦ multiOutputPosteriorCov kG Dg x u x u) :
    ∃ G : EuclideanSpace ℝ (Fin l) → X → U → Fin l → ℝ,
      (∀ p : Fin l, Measurable fun q : EuclideanSpace ℝ (Fin l) × U ↦ G q.1 x q.2 p) ∧
      (∀ u : U, HasLaw (fun ω ↦ WithLp.toLp 2 (G ω x u))
        (multivariateGaussian (multiOutputPosteriorMean mG kG Dg yg x u)
          (multiOutputPosteriorCov kG Dg x u x u))
        (stdGaussian (EuclideanSpace ℝ (Fin l)))) := by
  let G : EuclideanSpace ℝ (Fin l) → X → U → Fin l → ℝ := fun ω x' u p ↦
    (multiOutputPosteriorMean mG kG Dg yg x' u +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (multiOutputPosteriorCov kG Dg x' u x' u)) ω).ofLp p
  refine ⟨G, fun p ↦ ?_, fun u ↦ ?_⟩
  · have hm : Measurable fun q : EuclideanSpace ℝ (Fin l) × U ↦
        multiOutputPosteriorMean mG kG Dg yg x q.2 := hm_meas.comp measurable_snd
    have hS : Measurable fun q : EuclideanSpace ℝ (Fin l) × U ↦
        multiOutputPosteriorCov kG Dg x q.2 x q.2 := hS_meas.comp measurable_snd
    have hvec : Measurable fun q : EuclideanSpace ℝ (Fin l) × U ↦
        multiOutputPosteriorMean mG kG Dg yg x q.2 +
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (multiOutputPosteriorCov kG Dg x q.2 x q.2)) q.1 := hm.add (by fun_prop)
    exact (PiLp.continuous_apply 2 _ p).measurable.comp hvec
  · have hfun : (fun ω ↦ WithLp.toLp 2 (G ω x u)) = fun ω ↦
        multiOutputPosteriorMean mG kG Dg yg x u +
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (multiOutputPosteriorCov kG Dg x u x u)) ω := by ext ω p; rfl
    rw [hfun]; exact ⟨(by fun_prop : Measurable _).aemeasurable, rfl⟩
end ExpectedMargin
end ConstraintMarginProcess

/-! ### Incumbent best feasible solution `z_min^feas` and Monte Carlo PoF estimators -/

section IncumbentTarget
variable {X U ι_f ι_g : Type*} [MeasurableSpace U] [Fintype ι_f] [DecidableEq ι_f]
  [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}

/-- Minimizing `expectedConstraintMargin` over `S` is equivalent to maximizing
`expectedFeasibilityProb` over `S`. -/
theorem isMinOn_expectedConstraintMargin_iff_isMaxOn_expectedFeasibilityProb
    (μ : Measure U) (α : ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ)
    (S : Set X) (x : X) :
    IsMinOn (expectedConstraintMargin μ α mG kG Dg yg) S x ↔
      IsMaxOn (expectedFeasibilityProb μ mG kG Dg yg) S x := by
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, Filter.eventually_principal,
    expectedConstraintMargin_eq_one_sub_expectedFeasibilityProb]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section TargetAPI
variable (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
  (Df : ι_f → X × U) (yf : ι_f → ℝ) (mG : (X × U) × Fin l → ℝ)
  (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ)

/-- Canonical incumbent best feasible target `z_min^feas` over a nonempty finite candidate design
set `candX : Finset X`: the minimum of `integratedObjMean` over `{x ∈ candX |
expectedConstraintMargin x ≤ 0}` when nonempty, and otherwise the minimum of `integratedObjMean`
over the candidates maximizing `expectedFeasibilityProb`. -/
noncomputable def incumbentFeasibleTarget (candX : Finset X) (hX : candX.Nonempty) : ℝ := by
  classical
  let mZ : X → ℝ := integratedObjMean μ mF kF Df yf
  let cBar : X → ℝ := expectedConstraintMargin μ α mG kG Dg yg
  let feasX : Finset X := candX.filter (fun x ↦ cBar x ≤ 0)
  exact if hfeas : feasX.Nonempty then feasX.inf' hfeas mZ
  else
    let bestFeasX : Finset X := candX.filter (fun x ↦ cBar x = candX.inf' hX cBar)
    have hbest : bestFeasX.Nonempty :=
      let ⟨x₀, hx₀, heq⟩ := candX.exists_mem_eq_inf' hX cBar
      ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, heq.symm⟩⟩
    bestFeasX.inf' hbest mZ

theorem incumbentFeasibleTarget_def (candX : Finset X) (hX : candX.Nonempty) :
    incumbentFeasibleTarget μ α mF kF Df yf mG kG Dg yg candX hX = by
      classical
      let mZ : X → ℝ := integratedObjMean μ mF kF Df yf
      let cBar : X → ℝ := expectedConstraintMargin μ α mG kG Dg yg
      let feasX : Finset X := candX.filter (fun x ↦ cBar x ≤ 0)
      exact if hfeas : feasX.Nonempty then feasX.inf' hfeas mZ
      else
        let bestFeasX : Finset X := candX.filter (fun x ↦ cBar x = candX.inf' hX cBar)
        have hbest : bestFeasX.Nonempty :=
          let ⟨x₀, hx₀, heq⟩ := candX.exists_mem_eq_inf' hX cBar
          ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, heq.symm⟩⟩
        bestFeasX.inf' hbest mZ := by rfl

/-- When at least one candidate in `candX` satisfies `expectedConstraintMargin ≤ 0`,
`incumbentFeasibleTarget` is attained at a constrained minimizer over the feasible subset. -/
theorem incumbentFeasibleTarget_of_exists_feasible {candX : Finset X} (hX : candX.Nonempty)
    (hfeas : ∃ x ∈ candX, expectedConstraintMargin μ α mG kG Dg yg x ≤ 0) :
    ∃ xStar ∈ candX, expectedConstraintMargin μ α mG kG Dg yg xStar ≤ 0 ∧
      IsMinOn (integratedObjMean μ mF kF Df yf)
        {x ∈ (candX : Set X) | expectedConstraintMargin μ α mG kG Dg yg x ≤ 0} xStar ∧
      incumbentFeasibleTarget μ α mF kF Df yf mG kG Dg yg candX hX =
        integratedObjMean μ mF kF Df yf xStar := by
  classical
  let mZ : X → ℝ := integratedObjMean μ mF kF Df yf
  let cBar : X → ℝ := expectedConstraintMargin μ α mG kG Dg yg
  let feasX : Finset X := candX.filter (fun x ↦ cBar x ≤ 0)
  have hfeas_ne : feasX.Nonempty :=
    let ⟨x₀, hx₀, hc₀⟩ := hfeas; ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hc₀⟩⟩
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := feasX.exists_mem_eq_inf' hfeas_ne mZ
  obtain ⟨hxStar_cand, hxStar_c⟩ := Finset.mem_filter.mp hxStar_mem
  refine ⟨xStar, hxStar_cand, hxStar_c, fun y ⟨hy_cand, hy_c⟩ ↦ ?_, ?_⟩
  · change mZ xStar ≤ mZ y
    exact hxStar_eq ▸ feasX.inf'_le mZ (Finset.mem_filter.mpr ⟨hy_cand, hy_c⟩)
  · rw [incumbentFeasibleTarget_def]
    simp only [mZ, cBar, feasX, dite_eq_left_of_eq_true (eq_true hfeas_ne), hxStar_eq]

/-- Infeasible fallback: when no candidate in `candX` satisfies `expectedConstraintMargin ≤ 0`,
`incumbentFeasibleTarget` evaluates `integratedObjMean` at a maximizer of
`expectedFeasibilityProb` on `candX`. -/
theorem incumbentFeasibleTarget_of_forall_infeasible {candX : Finset X} (hX : candX.Nonempty)
    (hinfeas : ∀ x ∈ candX, 0 < expectedConstraintMargin μ α mG kG Dg yg x) :
    ∃ xStar ∈ candX, IsMaxOn (expectedFeasibilityProb μ mG kG Dg yg) (candX : Set X) xStar ∧
      incumbentFeasibleTarget μ α mF kF Df yf mG kG Dg yg candX hX =
        integratedObjMean μ mF kF Df yf xStar := by
  classical
  let mZ : X → ℝ := integratedObjMean μ mF kF Df yf
  let cBar : X → ℝ := expectedConstraintMargin μ α mG kG Dg yg
  let feasX : Finset X := candX.filter (fun x ↦ cBar x ≤ 0)
  have hfeas_empty : ¬ feasX.Nonempty := fun ⟨x, hx⟩ ↦
    let ⟨hx_cand, hx_le⟩ := Finset.mem_filter.mp hx; (not_le_of_gt (hinfeas x hx_cand)) hx_le
  let bestFeasX : Finset X := candX.filter (fun x ↦ cBar x = candX.inf' hX cBar)
  have hbest : bestFeasX.Nonempty :=
    let ⟨x₀, hx₀, heq⟩ := candX.exists_mem_eq_inf' hX cBar
    ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, heq.symm⟩⟩
  obtain ⟨xStar, hxStar_best, hxStar_eq⟩ := bestFeasX.exists_mem_eq_inf' hbest mZ
  obtain ⟨hxStar_cand, hxStar_min⟩ := Finset.mem_filter.mp hxStar_best
  refine ⟨xStar, hxStar_cand, ?_, ?_⟩
  · rw [← isMinOn_expectedConstraintMargin_iff_isMaxOn_expectedFeasibilityProb _ α]
    intro y hy; change cBar xStar ≤ cBar y; exact hxStar_min ▸ candX.inf'_le cBar hy
  · rw [incumbentFeasibleTarget_def]
    simp only [mZ, cBar, feasX, dite_eq_right_of_eq_false (eq_false hfeas_empty), bestFeasX,
      hxStar_eq]
end TargetAPI
end IncumbentTarget

/-! ### Double-loop Monte Carlo feasibility estimator and Section 4.3 PoF modeling error -/

section MonteCarloPoF

/-- Double-loop Monte Carlo estimator of `ℙ(C^{(t)}(x) ≤ 0)` over `N` simulated multi-output GP
trajectories `G_traj : Fin N → U → Fin l → ℝ` evaluated at `M` uncertainty samples
`u_sample : Fin M → U` (`0` when `N = 0`). -/
noncomputable def mcTrajectoryFeasibleProb {U : Type*} {l N M : ℕ} (α : ℝ)
    (G_traj : Fin N → U → Fin l → ℝ) (u_sample : Fin M → U) : ℝ := by
  classical
  exact (N : ℝ)⁻¹ * ∑ k : Fin N,
    if 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
        (if ∀ p : Fin l, G_traj k (u_sample j) p ≤ 0 then (1 : ℝ) else 0) ≤ 0
      then (1 : ℝ) else 0
theorem mcTrajectoryFeasibleProb_def {U : Type*} {l N M : ℕ} (α : ℝ)
    (G_traj : Fin N → U → Fin l → ℝ) (u_sample : Fin M → U) :
    mcTrajectoryFeasibleProb α G_traj u_sample = by
      classical
      exact (N : ℝ)⁻¹ * ∑ k : Fin N,
        if 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
            (if ∀ p : Fin l, G_traj k (u_sample j) p ≤ 0 then (1 : ℝ) else 0) ≤ 0
          then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem mcTrajectoryFeasibleProb_zero_left {U : Type*} {l M : ℕ} (α : ℝ)
    (G_traj : Fin 0 → U → Fin l → ℝ) (u_sample : Fin M → U) :
    mcTrajectoryFeasibleProb α G_traj u_sample = 0 := by
  classical
  simp [mcTrajectoryFeasibleProb_def]

/-- `mcTrajectoryFeasibleProb α G_traj u_sample` always lies in `[0, 1]`. -/
theorem mcTrajectoryFeasibleProb_mem_Icc {U : Type*} {l N M : ℕ} (α : ℝ)
    (G_traj : Fin N → U → Fin l → ℝ) (u_sample : Fin M → U) :
    mcTrajectoryFeasibleProb α G_traj u_sample ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [mcTrajectoryFeasibleProb_def]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum : (∑ k : Fin N,
        if 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
            (if ∀ p : Fin l, G_traj k (u_sample j) p ≤ 0 then (1 : ℝ) else 0) ≤ 0
          then (1 : ℝ) else 0) ≤ (N : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
        (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)).trans_eq
      (inv_mul_cancel₀ hN_pos.ne')

/-- Unbiasedness of the outer trajectory Monte Carlo average: for `0 < N` simulated trajectory
processes `G_sim : Fin N → Ω → U → Fin l → ℝ` whose finite-sample empirical feasibility events
all have probability `p_M` under `P`, the expectation of `mcTrajectoryFeasibleProb` equals `p_M`.
-/
theorem integral_mcTrajectoryFeasibleProb_eq {Ω U : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {l N M : ℕ} (hN : 0 < N) (α : ℝ)
    (G_sim : Fin N → Ω → U → Fin l → ℝ) (u_sample : Fin M → U) {p_M : ℝ}
    (hmeas : ∀ (k : Fin N) (j : Fin M) (p : Fin l),
      Measurable fun ω ↦ G_sim k ω (u_sample j) p)
    (hprob : ∀ k : Fin N,
      P.real {ω | 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
        (if ∀ p : Fin l, G_sim k ω (u_sample j) p ≤ 0 then (1 : ℝ) else 0) ≤ 0} = p_M) :
    ∫ ω, mcTrajectoryFeasibleProb α (fun k ↦ G_sim k ω) u_sample ∂P = p_M := by
  classical
  let Ek : Fin N → Set Ω := fun k ↦
    {ω | 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
      (if ∀ p : Fin l, G_sim k ω (u_sample j) p ≤ 0 then (1 : ℝ) else 0) ≤ 0}
  have hEk_meas : ∀ k : Fin N, MeasurableSet (Ek k) := fun k ↦ by
    have hj_meas : ∀ j : Fin M,
        Measurable (fun ω ↦ if ∀ p : Fin l, G_sim k ω (u_sample j) p ≤ 0 then (1 : ℝ) else 0) :=
      fun j ↦ by
        let Aj : Set Ω := ⋂ p : Fin l, {ω | G_sim k ω (u_sample j) p ≤ 0}
        have hAj : MeasurableSet Aj :=
          MeasurableSet.iInter fun p ↦ measurableSet_le (hmeas k j p) measurable_const
        have heq : (fun ω ↦ if ∀ p : Fin l, G_sim k ω (u_sample j) p ≤ 0 then (1 : ℝ) else 0) =
            Aj.indicator (1 : Ω → ℝ) := by
          ext ω; by_cases h : ∀ p : Fin l, G_sim k ω (u_sample j) p ≤ 0 <;> simp [Aj, h]
        exact heq ▸ measurable_const.indicator hAj
    exact measurableSet_le
      (measurable_const.sub ((Finset.measurable_sum _ fun j _ ↦ hj_meas j).const_mul _))
      measurable_const
  have hfn : (fun ω ↦ mcTrajectoryFeasibleProb α (fun k ↦ G_sim k ω) u_sample) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, (Ek k).indicator (1 : Ω → ℝ) ω := by
    ext ω; rw [mcTrajectoryFeasibleProb_def]
    refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    by_cases h : ω ∈ Ek k
    · rw [Set.indicator_of_mem h, Pi.one_apply]; exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim
    · rw [Set.indicator_of_notMem h]; exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Integrable ((Ek k).indicator (1 : Ω → ℝ)) P := fun k _ ↦ by
    change Integrable ((Ek k).indicator (fun _ ↦ (1 : ℝ))) P
    exact (integrable_const (1 : ℝ)).indicator (hEk_meas k)
  rw [hfn, integral_const_mul, integral_finsetSum _ hint]
  have hsum : (∑ k : Fin N, ∫ ω, (Ek k).indicator (1 : Ω → ℝ) ω ∂P) = (N : ℝ) * p_M := by
    calc (∑ k : Fin N, ∫ ω, (Ek k).indicator (1 : Ω → ℝ) ω ∂P)
        = ∑ k : Fin N, P.real (Ek k) :=
          Finset.sum_congr rfl fun k _ ↦ integral_indicator_one (hEk_meas k)
      _ = ∑ _k : Fin N, p_M := Finset.sum_congr rfl fun k _ ↦ hprob k
      _ = (N : ℝ) * p_M := by simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

section PoFError
variable {X U : Type*} {l N : ℕ}
/-- Absolute Probability-of-Feasibility (PoF) modeling error comparing `pofModel x` against
`sampleJCCRate g x u_sample` over `N` validation samples `u_sample : Fin N → U`. -/
noncomputable def pofModelingError (pofModel : X → ℝ) (g : Fin l → X → U → ℝ)
    (u_sample : Fin N → U) (x : X) : ℝ := |pofModel x - sampleJCCRate g x u_sample|
theorem pofModelingError_def (pofModel : X → ℝ) (g : Fin l → X → U → ℝ)
    (u_sample : Fin N → U) (x : X) :
    pofModelingError pofModel g u_sample x = |pofModel x - sampleJCCRate g x u_sample| := by rfl
@[simp, grind =] theorem pofModelingError_apply (pofModel : X → ℝ) (g : Fin l → X → U → ℝ)
    (u_sample : Fin N → U) (x : X) :
    pofModelingError pofModel g u_sample x = |pofModel x - sampleJCCRate g x u_sample| := by rfl

/-- Explicit sample-sum expansion of `pofModelingError`. -/
theorem pofModelingError_eq_abs_sum (pofModel : X → ℝ) (g : Fin l → X → U → ℝ)
    (u_sample : Fin N → U) (x : X) :
    pofModelingError pofModel g u_sample x = by
      classical
      exact |pofModel x - (N : ℝ)⁻¹ *
        ∑ j : Fin N, if ∀ p : Fin l, g p x (u_sample j) ≤ 0 then (1 : ℝ) else 0| := by
  classical
  rw [pofModelingError_def, sampleJCCRate_def]; congr 2
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases h : ∀ p : Fin l, g p x (u_sample j) ≤ 0 <;> simp [h]

/-- Whenever `pofModel x ∈ [0, 1]`, `pofModelingError pofModel g u_sample x ∈ [0, 1]`. -/
theorem pofModelingError_mem_Icc {pofModel : X → ℝ} (g : Fin l → X → U → ℝ)
    (u_sample : Fin N → U) {x : X} (hpof : pofModel x ∈ Set.Icc (0 : ℝ) 1) :
    pofModelingError pofModel g u_sample x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pofModelingError_def]
  have hs0 := sampleJCCRate_nonneg g x u_sample
  have hs1 := sampleJCCRate_le_one g x u_sample
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hpof.1], by linarith [hpof.2]⟩⟩

/-- Triangle-inequality bound splitting `pofModelingError` into exact surrogate PoF error and
finite-sample Monte Carlo validation error. -/
theorem pofModelingError_le_add_abs [MeasurableSpace U] (μ : Measure U) (pofModel : X → ℝ)
    (g : Fin l → X → U → ℝ) (u_sample : Fin N → U) (x : X) :
    pofModelingError pofModel g u_sample x ≤
      |pofModel x - jointFeasibilityProb μ g x| +
        |jointFeasibilityProb μ g x - sampleJCCRate g x u_sample| :=
  abs_sub_le (pofModel x) (jointFeasibilityProb μ g x) (sampleJCCRate g x u_sample)
end PoFError
end MonteCarloPoF

/-! ### Section 6.2.1 vanishing hypersphere gradients and Section 4.1 `ZGP` density note -/

section HypersphereGradientsAndZGPNote

private lemma hypersphereCoord_update_of_le {l : ℕ} (θ : Fin l → Fin l → ℝ) {m d : Fin l}
    (hmd : m.1 ≤ d.1) (t : ℝ) (i j : Fin l) :
    hypersphereCoord (Function.update θ m (Function.update (θ m) d t)) i j =
      hypersphereCoord θ i j := by
  classical
  by_cases him : i = m
  · subst him
    rcases lt_trichotomy j.1 i.1 with hji | hjeq | hij
    · rw [hypersphereCoord_of_lt hji, hypersphereCoord_of_lt hji, Function.update_self]
      have hne_j : j ≠ d := fun h ↦ by subst h; omega
      rw [Function.update_of_ne hne_j]
      refine congrArg (· * Real.cos (θ i j)) (Finset.prod_congr rfl fun k hk ↦ ?_)
      have hklt : k.1 < j.1 := (Finset.mem_filter.mp hk).2
      have hkd : k ≠ d := fun h ↦ by subst h; omega
      simp [Function.update_of_ne hkd]
    · have hji_eq : j = i := Fin.ext hjeq
      subst hji_eq
      rw [hypersphereCoord_diag, hypersphereCoord_diag, Function.update_self]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hklt : k.1 < j.1 := (Finset.mem_filter.mp hk).2
      have hkd : k ≠ d := fun h ↦ by subst h; omega
      simp [Function.update_of_ne hkd]
    · rw [hypersphereCoord_of_gt hij, hypersphereCoord_of_gt hij]
  · simp [hypersphereCoord_def, Function.update_of_ne him]

/-- **Vanishing gradient for super-diagonal / diagonal angle hyperparameters (`m ≤ d`)**:
updating `θ m d` for `m.1 ≤ d.1` leaves every entry of `hypersphereKernelMatrix` constant, so its
derivative with respect to `θ m d` vanishes identically. -/
theorem deriv_hypersphereKernelMatrix_of_le {l : ℕ} (σ : ℝ) (θ : Fin l → Fin l → ℝ)
    {m d : Fin l} (hmd : m.1 ≤ d.1) (i j : Fin l) (t₀ : ℝ) :
    deriv (fun t ↦ hypersphereKernelMatrix σ
      (Function.update θ m (Function.update (θ m) d t)) i j) t₀ = 0 := by
  have hconst : (fun t ↦ hypersphereKernelMatrix σ
      (Function.update θ m (Function.update (θ m) d t)) i j) =
      fun _ ↦ hypersphereKernelMatrix σ θ i j := by
    ext t
    simp only [hypersphereKernelMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      hypersphereFactor_apply, hypersphereCoord_update_of_le θ hmd t]
  rw [hconst, deriv_const]

private lemma hypersphereCoord_update_of_sin_eq_zero {l : ℕ} (θ : Fin l → Fin l → ℝ)
    {m d k : Fin l} (hkd : k.1 < d.1) (hdm : d.1 < m.1) (hsin : Real.sin (θ m k) = 0)
    (t : ℝ) (i j : Fin l) :
    hypersphereCoord (Function.update θ m (Function.update (θ m) d t)) i j =
      hypersphereCoord θ i j := by
  classical
  by_cases him : i = m
  · subst him
    by_cases hjd : j.1 < d.1
    · have hji : j.1 < i.1 := lt_trans hjd hdm
      rw [hypersphereCoord_of_lt hji, hypersphereCoord_of_lt hji, Function.update_self]
      have hne_j : j ≠ d := fun h ↦ by subst h; exact lt_irrefl _ hjd
      rw [Function.update_of_ne hne_j]
      refine congrArg (· * Real.cos (θ i j)) (Finset.prod_congr rfl fun r hr ↦ ?_)
      have hrj : r.1 < j.1 := (Finset.mem_filter.mp hr).2
      have hrd : r ≠ d := fun h ↦ by subst h; omega
      simp [Function.update_of_ne hrd]
    · push Not at hjd
      have hk_mem : k ∈ Finset.univ.filter (fun r : Fin l ↦ r.1 < j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_lt_of_le hkd hjd⟩
      have hkd_ne : k ≠ d := fun h ↦ by subst h; exact lt_irrefl _ hkd
      have hzero_upd : (∏ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.1 < j.1),
          Real.sin (Function.update (θ i) d t r)) = 0 :=
        Finset.prod_eq_zero hk_mem (by simp [Function.update_of_ne hkd_ne, hsin])
      have hzero_orig : (∏ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.1 < j.1),
          Real.sin (θ i r)) = 0 :=
        Finset.prod_eq_zero hk_mem hsin
      rcases lt_trichotomy j.1 i.1 with hji | hjeq | hij
      · rw [hypersphereCoord_of_lt hji, hypersphereCoord_of_lt hji, Function.update_self,
          hzero_upd, hzero_orig, zero_mul, zero_mul]
      · have hji_eq : j = i := Fin.ext hjeq
        subst hji_eq
        rw [hypersphereCoord_diag, hypersphereCoord_diag, Function.update_self,
          hzero_upd, hzero_orig]
      · rw [hypersphereCoord_of_gt hij, hypersphereCoord_of_gt hij]
  · simp [hypersphereCoord_def, Function.update_of_ne him]

/-- **Vanishing gradient at boundary angles (`sin(θ m k) = 0` for `k < d < m`)**: when an earlier
spherical angle `θ m k` (`k.1 < d.1 < m.1`) has `sin(θ m k) = 0`, every entry of
`hypersphereKernelMatrix` is independent of `θ m d`, so its derivative vanishes identically. -/
theorem deriv_hypersphereKernelMatrix_of_sin_eq_zero {l : ℕ} (σ : ℝ) (θ : Fin l → Fin l → ℝ)
    {m d k : Fin l} (hkd : k.1 < d.1) (hdm : d.1 < m.1) (hsin : Real.sin (θ m k) = 0)
    (i j : Fin l) (t₀ : ℝ) :
    deriv (fun t ↦ hypersphereKernelMatrix σ
      (Function.update θ m (Function.update (θ m) d t)) i j) t₀ = 0 := by
  have hconst : (fun t ↦ hypersphereKernelMatrix σ
      (Function.update θ m (Function.update (θ m) d t)) i j) =
      fun _ ↦ hypersphereKernelMatrix σ θ i j := by
    ext t
    simp only [hypersphereKernelMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      hypersphereFactor_apply, hypersphereCoord_update_of_sin_eq_zero θ hkd hdm hsin t]
  rw [hconst, deriv_const]

/-- **Counterexample to the duplicate-density factor in Eq. `\eqref{ZGP}` (line 398)**:
for the genuine probability density `ρ_U(u) = 2u` on `S_U = [0, 1]`, unit covariance kernel
`k_F ≡ 1`, and empty training design `Df : Fin 0 → Unit × ℝ`, the genuine integrated posterior
covariance `integratedObjCov μ k_F Df () ()` equals `1`, whereas evaluating line 398's literal
integrand `k_F^{(t)}(x, u, x', u') * ρ_U(u') * ρ_U(u')` over `S_U × S_U` yields `4 / 3 ≠ 1`. -/
theorem zgp_duplicate_density_ne_integratedObjCov :
    let ρU : ℝ → ℝ := fun u ↦ 2 * u
    let μ : Measure ℝ :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun u ↦ ENNReal.ofReal (ρU u))
    let kF : (Unit × ℝ) → (Unit × ℝ) → ℝ := fun _ _ ↦ 1
    let Df : Fin 0 → Unit × ℝ := Fin.elim0
    IsProbabilityMeasure μ ∧ IsCovarianceKernel kF ∧ (gpGramMatrix kF Df).PosDef ∧
      integratedObjCov μ kF Df () () = 1 ∧
      (∫ u in Set.Icc (0 : ℝ) 1,
        ∫ u' in Set.Icc (0 : ℝ) 1,
          gpPosteriorCov kF Df 0 ((), u) ((), u') * ρU u' * ρU u') = 4 / 3 ∧
      (∫ u in Set.Icc (0 : ℝ) 1,
        ∫ u' in Set.Icc (0 : ℝ) 1,
          gpPosteriorCov kF Df 0 ((), u) ((), u') * ρU u' * ρU u') ≠
        integratedObjCov μ kF Df () () := by
  dsimp only
  let ρU : ℝ → ℝ := fun u ↦ 2 * u
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μ : Measure ℝ := ν.withDensity (fun u ↦ ENNReal.ofReal (ρU u))
  let kF : (Unit × ℝ) → (Unit × ℝ) → ℝ := fun _ _ ↦ 1
  let Df : Fin 0 → Unit × ℝ := Fin.elim0
  have hρ_int : ∫ u in Set.Icc (0 : ℝ) 1, ρU u = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    change ∫ u in (0 : ℝ)..1, 2 * u = 1
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hρ_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρU u := fun u hu ↦ by
    dsimp [ρU]; linarith [hu.1]
  have hμ_univ : μ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : IntegrableOn ρU (Set.Icc (0 : ℝ) 1) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    have hae : ∀ᵐ u ∂ν, 0 ≤ ρU u :=
      (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hρ_nonneg)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hae, hρ_int, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hkF : IsCovarianceKernel kF := by
    have heq : kF = fun a b : Unit × ℝ ↦
        hypersphereKernel (1 : ℝ) (fun _ _ : Fin 1 ↦ 0) (0 : Fin 1) (0 : Fin 1) := by
      ext a b
      rw [hypersphereKernel_apply, hypersphereKernelMatrix_diag]
      norm_num [kF]
    rw [heq]
    exact (isCovarianceKernel_hypersphereKernel 1 (fun _ _ : Fin 1 ↦ 0)).comp (fun _ ↦ 0)
  have hDf : (gpGramMatrix kF Df).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i ↦ Fin.elim0 i)
      fun x hx ↦ (hx (Subsingleton.elim x 0)).elim
  have hpost : ∀ u u' : ℝ, gpPosteriorCov kF Df 0 ((), u) ((), u') = 1 := fun u u' ↦ by
    simp [kF]
  have hint_cov : integratedObjCov μ kF Df () () = 1 := by
    rw [integratedObjCov_eq_double_integral]
    simp_rw [hpost, integral_const, probReal_univ, one_smul]
  have hdup : (∫ u in Set.Icc (0 : ℝ) 1,
      ∫ u' in Set.Icc (0 : ℝ) 1,
        gpPosteriorCov kF Df 0 ((), u) ((), u') * ρU u' * ρU u') = 4 / 3 := by
    simp_rw [hpost, one_mul]
    have hinner : (∫ u' in Set.Icc (0 : ℝ) 1, ρU u' * ρU u') = 4 / 3 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hfn : (fun u' : ℝ ↦ ρU u' * ρU u') = fun u' ↦ 4 * u' ^ 2 := by
        ext u'; dsimp [ρU]; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    simp_rw [hinner]
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  refine ⟨hprob, hkF, hDf, hint_cov, hdup, ?_⟩
  rw [hdup, hint_cov]
  norm_num

end HypersphereGradientsAndZGPNote

end Papers.arxiv_2204_00527
