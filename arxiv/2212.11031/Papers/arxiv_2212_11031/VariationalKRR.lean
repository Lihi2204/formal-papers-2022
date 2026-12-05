module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2212_11031.Defs
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Inducing-Variable Variational Posterior and Kernel Ridge Regression Equivalence

This module formalizes three parts of Nieman, Szabo, and van Zanten (`arXiv:2212.11031`):

1. **Kernel ridge regression characterization of the variational posterior mean** (Section 2.2,
   Lemma `l:krr`, eqs. `e:vpmkrr` and `e:score`): on a real reproducing kernel Hilbert space
   `RKHS ℝ H X ℝ`, the general inducing-variable variational posterior mean uniquely minimizes
   the ridge objective `f ↦ ∑ i, (y i - f (x i)) ^ 2 + σ ^ 2 * ‖f‖ ^ 2` over the finite-dimensional
   subspace `Submodule.span ℝ (Set.range h)` spanned by the inducing kernel representers.
2. **Errata counterexample for eq. `e:vpm`** (lines 199 and 756 of `variationalUQ.tex`): an
   explicit 1-dimensional genuine RKHS witness (`RKHS.OfKernel constOneKernel`) demonstrating that
   the literal formula `(Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ *ᵥ (Kfuᵀ *ᵥ y)` (missing the factor
   `σ⁻¹ ^ 2`) fails to minimize the KRR objective, whereas the repaired formula matching Appendix
   A.7 (line 916) and eq. `e:vpmu` (line 263) attains the unique minimum.
3. **General inducing-variable variational posterior via ELBO / KL minimization** (Appendix A.7,
   `sec:vb:ind:var`, eqs. `e:klmin`, `e:ELBO`, `e:optimalVP`, `e:uVarDist`, repaired `e:vpm`, and
   `e:vpc`) and its **specialization to population spectral features** (Section 2.3, eqs. `e:k`,
   `e:vpmu`, and `e:vpcu`).

## Main declarations

- `Papers.arxiv_2212_11031.varMeanCoeffGeneral`, `varMeanRKHS`, `krrObjective`
- `Papers.arxiv_2212_11031.score_eq_varMeanCoeffGeneral` (eq. `e:score`)
- `Papers.arxiv_2212_11031.krrObjective_varMeanRKHS_le`,
  `krrObjective_eq_iff_eq_varMeanRKHS` (Lemma `l:krr`, eq. `e:vpmkrr`)
- `Papers.arxiv_2212_11031.errata_eq_vpm_missing_sigma_inv_sq` (Errata counterexample 1)
- `Papers.arxiv_2212_11031.optInducingCov`, `optInducingMean`, `optInducingMeasure`,
  `expectedCondLogLik`, `inducingElbo`
- `Papers.arxiv_2212_11031.inv_optInducingCov`, `inv_optInducingCov_mulVec_optInducingMean`,
  `inducing_negLogDensity_complete_square` (eq. `e:uVarDist`)
- `Papers.arxiv_2212_11031.inducingElbo_eq_sub_klDiv`,
  `inducingElbo_optInducingMeasure_eq_log_integral`, `inducingElbo_le_optInducing`,
  `inducingElbo_eq_optInducing_iff`, `inducingElbo_multivariateGaussian_le_optInducing`,
  `klDiv_optInducing_gaussian_le` (eqs. `e:klmin`, `e:ELBO`, `e:optimalVP`)
- `Papers.arxiv_2212_11031.induced_varMean_eq`, `integral_induced_varMean_eq`,
  `induced_varCov_eq`, `cov_induced_varMean_eq` (repaired `e:vpm` and `e:vpc`)
- `Papers.arxiv_2212_11031.optInducingCov_spectral`, `optInducingMean_spectral`,
  `varMean_spectral_eq_varPostMeanFun`, `varCov_spectral_eq_varPostCovKernel` (eqs. `e:vpmu`,
  `e:vpcu`)

## Source correspondence

- Section 2.2 (`l:krr`, `e:vpm`, `e:vpc`, `e:vpmkrr`), Section 2.3 (`e:k`, `e:vpmu`, `e:vpcu`),
  Appendix A.5 (`sec:proof:krr`, `e:score`), and Appendix A.7 (`sec:vb:ind:var`, `e:ELBO`,
  `e:optimalVP`, `e:uVarDist`) in `variationalUQ.tex` (`arXiv:2212.11031`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory InformationTheory Matrix InnerProductSpace
open scoped InnerProductSpace BigOperators ENNReal NNReal

section PrivateHelpers

private lemma sub_dotProduct_self {n : ℕ} (a b : Fin n → ℝ) :
    (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (b ⬝ᵥ a) + b ⬝ᵥ b := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm a b]; ring

private lemma mulVec_dotProduct_eq {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  calc (A *ᵥ u) ⬝ᵥ v = v ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
    _ = (v ᵥ* A) ⬝ᵥ u := Matrix.dotProduct_mulVec v A u
    _ = (Aᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
    _ = u ⬝ᵥ (Aᵀ *ᵥ v) := dotProduct_comm _ _

private lemma dotProduct_symm_comm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (u v : Fin m → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  simpa only [hM.eq] using (mulVec_dotProduct_eq M u v).symm.trans (dotProduct_comm _ _)

private lemma dotProduct_mulVec_eq_inner {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    v ⬝ᵥ (M *ᵥ u.ofLp) = ⟪WithLp.toLp 2 v, M.toEuclideanLin u⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (M.toEuclideanLin u).ofLp = M *ᵥ u.ofLp := rfl
  rw [h1, dotProduct_comm]
  simp only [star_trivial]

private lemma inner_toEuclideanLin_eq_dotProduct {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simpa using (dotProduct_mulVec_eq_inner M v.ofLp v).symm

end PrivateHelpers

section GeneralKRR

/-! ### 1. General Inducing-Variable Variational Mean and Lemma `l:krr` -/

variable {m n : ℕ}

/-- Repaired inducing-variable variational mean coefficient vector
$\boldsymbol{a}^\star = (\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} +
K_{\boldsymbol{u}\boldsymbol{f}} K_{\boldsymbol{f}\boldsymbol{u}})^{-1}
K_{\boldsymbol{u}\boldsymbol{f}} \boldsymbol{y}$ (Appendix A.7, line 916; equivalent to
$\sigma^{-2} (K_{\boldsymbol{u}\boldsymbol{u}} + \sigma^{-2} K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}\boldsymbol{f}} \boldsymbol{y}$). -/
noncomputable def varMeanCoeffGeneral (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) : Fin m → ℝ :=
  (σ ^ 2 • Kuu + Kfuᵀ * Kfu)⁻¹ *ᵥ (Kfuᵀ *ᵥ y)

/-- Definitional unfolding of `varMeanCoeffGeneral`. -/
lemma varMeanCoeffGeneral_def (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) :
    varMeanCoeffGeneral Kuu Kfu σ y = (σ ^ 2 • Kuu + Kfuᵀ * Kfu)⁻¹ *ᵥ (Kfuᵀ *ᵥ y) := by rfl

/-- The regularized Gram matrix $\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} +
K_{\boldsymbol{u}\boldsymbol{f}} K_{\boldsymbol{f}\boldsymbol{u}}$ is positive definite whenever
$K_{\boldsymbol{u}\boldsymbol{u}}$ is positive definite and $\sigma > 0$. -/
theorem posDef_sigma_sq_smul_add_gram {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • Kuu + Kfuᵀ * Kfu).PosDef :=
  (hKuu.smul (sq_pos_of_pos hσ)).add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self Kfu)

/-- The scaled precision-update matrix $K_{\boldsymbol{u}\boldsymbol{u}} +
\sigma^{-2} K_{\boldsymbol{u}\boldsymbol{f}} K_{\boldsymbol{f}\boldsymbol{u}}$ is positive definite
whenever $K_{\boldsymbol{u}\boldsymbol{u}}$ is positive definite. -/
theorem posDef_add_sigma_inv_sq_smul_gram {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) :
    (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu)).PosDef :=
  hKuu.add_posSemidef ((Matrix.posSemidef_conjTranspose_mul_self Kfu).smul (sq_nonneg σ⁻¹))

/-- Inverse scaling identity relating $(\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} +
K_{\boldsymbol{u}\boldsymbol{f}} K_{\boldsymbol{f}\boldsymbol{u}})^{-1}$ and
$(K_{\boldsymbol{u}\boldsymbol{u}} + \sigma^{-2} K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}})^{-1}$. -/
theorem inv_sigma_sq_smul_add_gram {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • Kuu + Kfuᵀ * Kfu)⁻¹ = σ⁻¹ ^ 2 • (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ := by
  set A := Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu)
  have hA_unit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (posDef_add_sigma_inv_sq_smul_gram hKuu Kfu σ).det_pos.ne'
  have hσ2 : σ ^ 2 * σ⁻¹ ^ 2 = 1 := by field_simp [hσ.ne']
  have hfac : σ ^ 2 • Kuu + Kfuᵀ * Kfu = σ ^ 2 • A := by
    simp only [A, smul_add, smul_smul, hσ2, one_smul]
  refine Matrix.inv_eq_right_inv ?_
  rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσ2, one_smul,
    Matrix.mul_nonsing_inv A hA_unit]

/-- Equivalent form of `varMeanCoeffGeneral` making the factor $\sigma^{-2}$ explicit. -/
theorem varMeanCoeffGeneral_eq_inv_sigma_sq {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) :
    varMeanCoeffGeneral Kuu Kfu σ y =
      σ⁻¹ ^ 2 • ((Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ *ᵥ (Kfuᵀ *ᵥ y)) := by
  rw [varMeanCoeffGeneral_def, inv_sigma_sq_smul_add_gram hKuu Kfu hσ, Matrix.smul_mulVec]

/-- **Score equation (`e:score`, line 754)**:
$(\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} + K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}}) \boldsymbol{a}^\star = K_{\boldsymbol{u}\boldsymbol{f}}
\boldsymbol{y}$. -/
theorem score_eq_varMeanCoeffGeneral {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) :
    (σ ^ 2 • Kuu + Kfuᵀ * Kfu) *ᵥ varMeanCoeffGeneral Kuu Kfu σ y = Kfuᵀ *ᵥ y := by
  set M := σ ^ 2 • Kuu + Kfuᵀ * Kfu
  have hM_unit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (posDef_sigma_sq_smul_add_gram hKuu Kfu hσ).det_pos.ne'
  rw [varMeanCoeffGeneral_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit,
    Matrix.one_mulVec]

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- General inducing-variable variational posterior mean in an RKHS `H`, defined as the linear
combination $\hat{f}^{\mathrm{v}} = \sum_{j=1}^m a^\star_j h_j$ of the inducing representers. -/
noncomputable def varMeanRKHS (h : Fin m → H) (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) : H :=
  ∑ j : Fin m, varMeanCoeffGeneral Kuu Kfu σ y j • h j

/-- Definitional unfolding of `varMeanRKHS`. -/
lemma varMeanRKHS_def (h : Fin m → H) (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) :
    varMeanRKHS h Kuu Kfu σ y = ∑ j : Fin m, varMeanCoeffGeneral Kuu Kfu σ y j • h j := by rfl

/-- Kernel ridge regression objective
$J(f) = \sum_{i=1}^n (y_i - f(x_i))^2 + \sigma^2 \|f\|_{\mathbb{H}}^2$ (eq. `e:vpmkrr`). -/
noncomputable def krrObjective (x : Fin n → X) (y : Fin n → ℝ) (σ : ℝ) (f : H) : ℝ :=
  ∑ i : Fin n, (y i - f (x i)) ^ 2 + σ ^ 2 * ‖f‖ ^ 2

/-- Definitional unfolding of `krrObjective`. -/
lemma krrObjective_def (x : Fin n → X) (y : Fin n → ℝ) (σ : ℝ) (f : H) :
    krrObjective x y σ f = ∑ i : Fin n, (y i - f (x i)) ^ 2 + σ ^ 2 * ‖f‖ ^ 2 := by rfl

/-- The variational posterior mean `varMeanRKHS` belongs to the inducing subspace
$\mathbb{H}_m = \mathrm{span}\{h_1, \dots, h_m\}$. -/
theorem varMeanRKHS_mem_span (h : Fin m → H) (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) :
    varMeanRKHS h Kuu Kfu σ y ∈ Submodule.span ℝ (Set.range h) := by
  rw [varMeanRKHS_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

private lemma rkhs_sum_apply (h : Fin m → H) (a : Fin m → ℝ) (t : X) :
    (∑ j : Fin m, a j • h j) t = ∑ j : Fin m, a j * h j t := by
  rw [← RKHS.eval_apply (𝕜 := ℝ) (H := H) t, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, RKHS.eval_apply, smul_eq_mul]

private lemma norm_sq_rkhs_linearComb (h : Fin m → H) (a : Fin m → ℝ) :
    ‖∑ j : Fin m, a j • h j‖ ^ 2 =
      a ⬝ᵥ ((Matrix.of fun j l : Fin m ↦ ⟪h j, h l⟫_ℝ) *ᵥ a) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Quadratic form representation of `krrObjective` on linear combinations
$f = \sum_{j=1}^m a_j h_j \in \mathbb{H}_m$ (Appendix A.5, lines 748–751). -/
theorem krrObjective_linearComb_eq (h : Fin m → H) (x : Fin n → X) (y : Fin n → ℝ) (σ : ℝ)
    (a : Fin m → ℝ) :
    krrObjective x y σ (∑ j : Fin m, a j • h j) =
      ∑ i : Fin n, (y i - ((Matrix.of fun r j ↦ h j (x r)) *ᵥ a) i) ^ 2 +
        σ ^ 2 * (a ⬝ᵥ ((Matrix.of fun j l ↦ ⟪h j, h l⟫_ℝ) *ᵥ a)) := by
  rw [krrObjective_def, norm_sq_rkhs_linearComb]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rkhs_sum_apply]
  congr 2
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Exact quadratic completion of `krrObjective` around `varMeanRKHS`: for any coefficient vector
`a`, the excess KRR loss over `varMeanRKHS` equals the positive-definite quadratic form
$(a - a^\star)^\top (\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} + K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}}) (a - a^\star)$. -/
theorem krrObjective_linearComb_eq_add_quad (h : Fin m → H) (x : Fin n → X)
    (y : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hKuu : (Matrix.of fun j l : Fin m ↦ ⟪h j, h l⟫_ℝ).PosDef) (a : Fin m → ℝ) :
    let Kuu : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l ↦ ⟪h j, h l⟫_ℝ
    let Kfu : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ h j (x i)
    let aStar := varMeanCoeffGeneral Kuu Kfu σ y
    krrObjective x y σ (∑ j : Fin m, a j • h j) =
      krrObjective x y σ (varMeanRKHS h Kuu Kfu σ y) +
        (a - aStar) ⬝ᵥ ((σ ^ 2 • Kuu + Kfuᵀ * Kfu) *ᵥ (a - aStar)) := by
  intro Kuu Kfu aStar
  set d := a - aStar
  have ha : a = aStar + d := by ext j; simp [d]
  have hscore : (σ ^ 2 • Kuu + Kfuᵀ * Kfu) *ᵥ aStar = Kfuᵀ *ᵥ y :=
    score_eq_varMeanCoeffGeneral hKuu Kfu hσ y
  rw [krrObjective_linearComb_eq, varMeanRKHS_def, krrObjective_linearComb_eq, ha]
  set r : Fin n → ℝ := y - Kfu *ᵥ aStar
  set w : Fin n → ℝ := Kfu *ᵥ d
  have hsum_sq : ∀ v : Fin n → ℝ, ∑ i : Fin n, (v i) ^ 2 = v ⬝ᵥ v := fun v ↦ by
    simp [dotProduct, sq]
  have hres_eq : (fun i ↦ y i - (Kfu *ᵥ (aStar + d)) i) = r - w := by
    ext i; simp [r, w, Matrix.mulVec_add, sub_sub]
  have h1 : ∑ i : Fin n, (y i - (Kfu *ᵥ (aStar + d)) i) ^ 2 =
      ∑ i : Fin n, (y i - (Kfu *ᵥ aStar) i) ^ 2 -
        2 * (d ⬝ᵥ (Kfuᵀ *ᵥ y)) + 2 * (d ⬝ᵥ ((Kfuᵀ * Kfu) *ᵥ aStar)) +
        d ⬝ᵥ ((Kfuᵀ * Kfu) *ᵥ d) := by
    rw [hsum_sq (fun i ↦ y i - (Kfu *ᵥ (aStar + d)) i),
      hsum_sq (fun i ↦ y i - (Kfu *ᵥ aStar) i), hres_eq]
    have hc1 : w ⬝ᵥ r = d ⬝ᵥ (Kfuᵀ *ᵥ y) - d ⬝ᵥ ((Kfuᵀ * Kfu) *ᵥ aStar) := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_mulVec]
    have hc2 : w ⬝ᵥ w = d ⬝ᵥ ((Kfuᵀ * Kfu) *ᵥ d) := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
    rw [sub_dotProduct_self, hc1, hc2]; change _ = r ⬝ᵥ r - _ + _ + _; ring
  have hKuu_sym : Kuu.IsSymm := hKuu.isHermitian
  have h2 : σ ^ 2 * ((aStar + d) ⬝ᵥ (Kuu *ᵥ (aStar + d))) =
      σ ^ 2 * (aStar ⬝ᵥ (Kuu *ᵥ aStar)) + 2 * (d ⬝ᵥ ((σ ^ 2 • Kuu) *ᵥ aStar)) +
        d ⬝ᵥ ((σ ^ 2 • Kuu) *ᵥ d) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_symm_comm hKuu_sym aStar d, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hcross : d ⬝ᵥ ((σ ^ 2 • Kuu) *ᵥ aStar) + d ⬝ᵥ ((Kfuᵀ * Kfu) *ᵥ aStar) =
      d ⬝ᵥ (Kfuᵀ *ᵥ y) := by rw [← dotProduct_add, ← Matrix.add_mulVec, hscore]
  have hquad : d ⬝ᵥ ((σ ^ 2 • Kuu + Kfuᵀ * Kfu) *ᵥ d) =
      d ⬝ᵥ ((σ ^ 2 • Kuu) *ᵥ d) + d ⬝ᵥ ((Kfuᵀ * Kfu) *ᵥ d) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [h1, h2, hquad]; linarith

/-- **Lemma `l:krr` (eq. `e:vpmkrr`, lines 218–223)**: the general inducing-variable variational
posterior mean `varMeanRKHS` minimizes the kernel ridge regression objective over the subspace
$\mathbb{H}_m = \mathrm{span}\{h_1, \dots, h_m\} \subset \mathbb{H}$. -/
theorem krrObjective_varMeanRKHS_le (h : Fin m → H) (x : Fin n → X)
    (y : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hKuu : (Matrix.of fun j l : Fin m ↦ ⟪h j, h l⟫_ℝ).PosDef)
    {f : H} (hf : f ∈ Submodule.span ℝ (Set.range h)) :
    let Kuu : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l ↦ ⟪h j, h l⟫_ℝ
    let Kfu : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ h j (x i)
    krrObjective x y σ (varMeanRKHS h Kuu Kfu σ y) ≤ krrObjective x y σ f := by
  intro Kuu Kfu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hf
  rw [krrObjective_linearComb_eq_add_quad h x y hσ hKuu a]
  have hM := posDef_sigma_sq_smul_add_gram hKuu Kfu hσ
  have hnn : 0 ≤ (a - varMeanCoeffGeneral Kuu Kfu σ y) ⬝ᵥ
      ((σ ^ 2 • Kuu + Kfuᵀ * Kfu) *ᵥ (a - varMeanCoeffGeneral Kuu Kfu σ y)) := by
    simpa only [star_trivial] using
      hM.posSemidef.dotProduct_mulVec_nonneg (a - varMeanCoeffGeneral Kuu Kfu σ y)
  linarith

/-- **Uniqueness in Lemma `l:krr` (eq. `e:vpmkrr`)**: an element
$f \in \mathbb{H}_m = \mathrm{span}\{h_1, \dots, h_m\}$ achieves the minimal KRR objective if and
only if $f = \hat{f}^{\mathrm{v}}$. -/
theorem krrObjective_eq_iff_eq_varMeanRKHS (h : Fin m → H) (x : Fin n → X)
    (y : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hKuu : (Matrix.of fun j l : Fin m ↦ ⟪h j, h l⟫_ℝ).PosDef)
    {f : H} (hf : f ∈ Submodule.span ℝ (Set.range h)) :
    let Kuu : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l ↦ ⟪h j, h l⟫_ℝ
    let Kfu : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ h j (x i)
    krrObjective x y σ f = krrObjective x y σ (varMeanRKHS h Kuu Kfu σ y) ↔
      f = varMeanRKHS h Kuu Kfu σ y := by
  intro Kuu Kfu
  refine ⟨fun heq ↦ ?_, fun hfeq ↦ by rw [hfeq]⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hf
  have hquad := krrObjective_linearComb_eq_add_quad h x y hσ hKuu a
  dsimp only at hquad
  have hzero : (a - varMeanCoeffGeneral Kuu Kfu σ y) ⬝ᵥ
      ((σ ^ 2 • Kuu + Kfuᵀ * Kfu) *ᵥ (a - varMeanCoeffGeneral Kuu Kfu σ y)) = 0 := by linarith
  have hM := posDef_sigma_sq_smul_add_gram hKuu Kfu hσ
  have hd : a - varMeanCoeffGeneral Kuu Kfu σ y = 0 := by
    by_contra hne
    have hpos : 0 < (a - varMeanCoeffGeneral Kuu Kfu σ y) ⬝ᵥ
        ((σ ^ 2 • Kuu + Kfuᵀ * Kfu) *ᵥ (a - varMeanCoeffGeneral Kuu Kfu σ y)) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hne
    linarith
  rw [varMeanRKHS_def, sub_eq_zero.mp hd]

end GeneralKRR

section ErrataCounterexample

/-! ### 2. Errata Counterexample 1: Missing `σ⁻²` Factor in eq. `e:vpm` (lines 199 & 756) -/

/-- Constant kernel $k(x, y) = 1$ on `Unit` represented as a positive-semidefinite operator-valued
kernel matrix via `RKHS.outerKernel`. -/
noncomputable def constOneKernel : Matrix Unit Unit (ℝ →L[ℝ] ℝ) :=
  RKHS.outerKernel ℝ (fun _ : Unit ↦ (1 : ℝ))

/-- Definitional unfolding of `constOneKernel`. -/
lemma constOneKernel_def :
    constOneKernel = RKHS.outerKernel ℝ (fun _ : Unit ↦ (1 : ℝ)) := by rfl

/-- `constOneKernel` is positive semidefinite (providing `Fact` for `RKHS.OfKernel`). -/
instance instFactPosSemidefConstOneKernel : Fact constOneKernel.PosSemidef :=
  ⟨by rw [constOneKernel_def]; exact RKHS.posSemidef_outerKernel ℝ _⟩

/-- **Errata Counterexample 1** (`arXiv:2212.11031`, eq. `e:vpm` on line 199 and proof of
Lemma `l:krr` on line 756): on the 1-dimensional genuine RKHS `RKHS.OfKernel constOneKernel`
(constant kernel `1` on `Unit`) with `n = 1`, `m = 1`, `σ = 2`, `y = 1`, and
`h 0 = RKHS.kerFun _ () 1` (giving `Kuu = 1` and `Kfu = 1`), the literal formula
$(K_{\boldsymbol{u}\boldsymbol{u}} + \sigma^{-2} K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}\boldsymbol{f}} \boldsymbol{y}$ (omitting
the factor $\sigma^{-2}$) yields coefficient `4 / 5` and KRR objective `65 / 25`, strictly larger
than the unique KRR minimizer `varMeanRKHS` with coefficient `1 / 5` and objective `4 / 5`. -/
theorem errata_eq_vpm_missing_sigma_inv_sq :
    let H := RKHS.OfKernel constOneKernel
    let x : Fin 1 → Unit := fun _ ↦ ()
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let σ : ℝ := 2
    let h : Fin 1 → H := fun _ ↦ RKHS.kerFun H () (1 : ℝ)
    let Kuu : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun j l ↦ ⟪h j, h l⟫_ℝ
    let Kfu : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ h j (x i)
    let aLit : Fin 1 → ℝ := (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ *ᵥ (Kfuᵀ *ᵥ y)
    let fLit : H := ∑ j : Fin 1, aLit j • h j
    Kuu.PosDef ∧ 0 < σ ∧ fLit ∈ Submodule.span ℝ (Set.range h) ∧
      aLit 0 = 4 / 5 ∧
      varMeanCoeffGeneral Kuu Kfu σ y 0 = 1 / 5 ∧
      krrObjective x y σ (varMeanRKHS h Kuu Kfu σ y) = 4 / 5 ∧
      krrObjective x y σ fLit = 65 / 25 ∧
      krrObjective x y σ (varMeanRKHS h Kuu Kfu σ y) < krrObjective x y σ fLit ∧
      fLit ≠ varMeanRKHS h Kuu Kfu σ y := by
  intro H x y σ h Kuu Kfu aLit fLit
  have hh_eval : h 0 () = (1 : ℝ) := by
    change (RKHS.kerFun H () (1 : ℝ)) () = 1
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
    simp [constOneKernel_def, RKHS.outerKernel_apply]
  have hh_inner : ⟪h 0, h 0⟫_ℝ = 1 := by
    change ⟪RKHS.kerFun H () (1 : ℝ), h 0⟫_ℝ = 1
    rw [RKHS.kerFun_inner, hh_eval]; simp
  have hKuu_eq : Kuu = 1 := by ext i j; fin_cases i; fin_cases j; simpa [Kuu] using hh_inner
  have hKfu_eq : Kfu = 1 := by ext i j; fin_cases i; fin_cases j; simpa [Kfu, x] using hh_eval
  have hinv_smul_one : ∀ c : ℝ, c ≠ 0 →
      ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) = c⁻¹ • 1 := fun c hc ↦
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]
  have haLit : aLit 0 = 4 / 5 := by
    have hM : Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu) = ((5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [hKuu_eq, hKfu_eq]; ext i j; fin_cases i; fin_cases j; norm_num [σ]
    have hinv : (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ =
        ((4 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [hM, hinv_smul_one (5 / 4) (by norm_num)]; congr 1; norm_num
    dsimp only [aLit]
    rw [hinv, hKfu_eq]
    simp [Matrix.smul_mulVec, y]
  have haStar : varMeanCoeffGeneral Kuu Kfu σ y 0 = 1 / 5 := by
    have hM : σ ^ 2 • Kuu + Kfuᵀ * Kfu = ((5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [hKuu_eq, hKfu_eq]; ext i j; fin_cases i; fin_cases j; norm_num [σ]
    have hinv : (σ ^ 2 • Kuu + Kfuᵀ * Kfu)⁻¹ =
        ((1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [hM, hinv_smul_one 5 (by norm_num)]; congr 1; norm_num
    rw [varMeanCoeffGeneral_def, hinv, hKfu_eq]
    simp [Matrix.smul_mulVec, y]
  have hobj_formula : ∀ a : Fin 1 → ℝ,
      krrObjective x y σ (∑ j : Fin 1, a j • h j) = (1 - a 0) ^ 2 + 4 * (a 0) ^ 2 := fun a ↦ by
    rw [krrObjective_linearComb_eq]
    change ∑ i : Fin 1, (y i - (Kfu *ᵥ a) i) ^ 2 + σ ^ 2 * (a ⬝ᵥ (Kuu *ᵥ a)) = _
    rw [hKfu_eq, hKuu_eq, Matrix.one_mulVec]
    simp only [Fin.sum_univ_one, dotProduct, y, σ]; ring
  have hobj_star : krrObjective x y σ (varMeanRKHS h Kuu Kfu σ y) = 4 / 5 := by
    rw [varMeanRKHS_def, hobj_formula, haStar]; norm_num
  have hobj_lit : krrObjective x y σ fLit = 65 / 25 := by
    rw [show fLit = ∑ j : Fin 1, aLit j • h j from rfl, hobj_formula, haLit]; norm_num
  have hlt : krrObjective x y σ (varMeanRKHS h Kuu Kfu σ y) < krrObjective x y σ fLit := by
    rw [hobj_star, hobj_lit]; norm_num
  exact ⟨by rw [hKuu_eq]; exact Matrix.PosDef.one, by norm_num [σ],
    Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)),
    haLit, haStar, hobj_star, hobj_lit, hlt, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩

end ErrataCounterexample

section AppendixA7

/-! ### 3. Appendix A.7: General Inducing-Variable Variational Posterior (`sec:vb:ind:var`) -/

variable {m n : ℕ}

/-- Optimal inducing-variable covariance matrix
$\Sigma_{\boldsymbol{u}}^\star = K_{\boldsymbol{u}\boldsymbol{u}}
(K_{\boldsymbol{u}\boldsymbol{u}} + \sigma^{-2} K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}\boldsymbol{u}}$
(Appendix A.7, line 912). -/
noncomputable def optInducingCov (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Kuu * (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ * Kuu

/-- Definitional unfolding of `optInducingCov`. -/
lemma optInducingCov_def (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) :
    optInducingCov Kuu Kfu σ = Kuu * (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ * Kuu := by rfl

/-- Optimal inducing-variable mean vector
$\mu_{\boldsymbol{u}}^\star = K_{\boldsymbol{u}\boldsymbol{u}}
(\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} + K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}\boldsymbol{f}} \boldsymbol{y}$
(Appendix A.7, line 912). -/
noncomputable def optInducingMean (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) : Fin m → ℝ :=
  Kuu *ᵥ varMeanCoeffGeneral Kuu Kfu σ y

/-- Definitional unfolding of `optInducingMean`. -/
lemma optInducingMean_def (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) :
    optInducingMean Kuu Kfu σ y = Kuu *ᵥ varMeanCoeffGeneral Kuu Kfu σ y := by rfl

/-- Optimal inducing-variable Gaussian distribution
$\Psi_{\boldsymbol{u}}^\star = \mathcal{N}(\mu_{\boldsymbol{u}}^\star,
\Sigma_{\boldsymbol{u}}^\star)$ on `EuclideanSpace ℝ (Fin m)` (eq. `e:optimalVP`, line 912). -/
noncomputable def optInducingMeasure (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  multivariateGaussian (WithLp.toLp 2 (optInducingMean Kuu Kfu σ y)) (optInducingCov Kuu Kfu σ)

/-- Definitional unfolding of `optInducingMeasure`. -/
lemma optInducingMeasure_def (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) :
    optInducingMeasure Kuu Kfu σ y =
      multivariateGaussian (WithLp.toLp 2 (optInducingMean Kuu Kfu σ y))
        (optInducingCov Kuu Kfu σ) := by rfl

/-- `optInducingMeasure` is a Gaussian Borel probability measure on `EuclideanSpace ℝ (Fin m)`. -/
instance instIsGaussianOptInducingMeasure (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) :
    IsGaussian (optInducingMeasure Kuu Kfu σ y) := by
  rw [optInducingMeasure_def]; infer_instance

/-- The $\boldsymbol{u}$-dependent expected conditional log-likelihood term
$-\frac{1}{2\sigma^2} \sum_{i=1}^n (y_i - (K_{\boldsymbol{f}\boldsymbol{u}}
K_{\boldsymbol{u}\boldsymbol{u}}^{-1} \boldsymbol{u})_i)^2$ from eq. `e:uVarDist`. -/
noncomputable def expectedCondLogLik (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(2⁻¹ * σ⁻¹ ^ 2) * ∑ i : Fin n, (y i - (Kfu *ᵥ (Kuu⁻¹ *ᵥ u.ofLp)) i) ^ 2

/-- Definitional unfolding of `expectedCondLogLik`. -/
lemma expectedCondLogLik_def (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    expectedCondLogLik Kuu Kfu σ y u =
      -(2⁻¹ * σ⁻¹ ^ 2) * ∑ i : Fin n, (y i - (Kfu *ᵥ (Kuu⁻¹ *ᵥ u.ofLp)) i) ^ 2 := by rfl

/-- Reduced inducing-variable evidence lower bound (ELBO up to the $\Psi_{\boldsymbol{u}}$-free
conditional-variance and Gaussian-normalizer constants from lines 880 and 900–904):
$\int \mathrm{expectedCondLogLik}(\boldsymbol{u})\, d\Psi_{\boldsymbol{u}}(\boldsymbol{u}) -
\mathrm{KL}(\Psi_{\boldsymbol{u}} \| \Pi_{\boldsymbol{u}})$. -/
noncomputable def inducingElbo (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ)
    (Ψu : Measure (EuclideanSpace ℝ (Fin m))) : ℝ :=
  (∫ u, expectedCondLogLik Kuu Kfu σ y u ∂Ψu) -
    (klDiv Ψu (multivariateGaussian 0 Kuu)).toReal

/-- Definitional unfolding of `inducingElbo`. -/
lemma inducingElbo_def (Kuu : Matrix (Fin m) (Fin m) ℝ)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ)
    (Ψu : Measure (EuclideanSpace ℝ (Fin m))) :
    inducingElbo Kuu Kfu σ y Ψu =
      (∫ u, expectedCondLogLik Kuu Kfu σ y u ∂Ψu) -
        (klDiv Ψu (multivariateGaussian 0 Kuu)).toReal := by rfl

/-- The optimal inducing-variable covariance matrix `optInducingCov` is positive definite whenever
$K_{\boldsymbol{u}\boldsymbol{u}}$ is positive definite. -/
theorem posDef_optInducingCov {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) :
    (optInducingCov Kuu Kfu σ).PosDef := by
  rw [optInducingCov_def]
  have hA := posDef_add_sigma_inv_sq_smul_gram hKuu Kfu σ
  have hconj := hA.inv.conjTranspose_mul_mul_same hKuu.mulVec_injective
  rwa [hKuu.isHermitian.eq] at hconj

/-- **Precision matrix identity** (Appendix A.7, lines 904–912):
$(\Sigma_{\boldsymbol{u}}^\star)^{-1} = K_{\boldsymbol{u}\boldsymbol{u}}^{-1} +
\sigma^{-2} K_{\boldsymbol{u}\boldsymbol{u}}^{-1} K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}} K_{\boldsymbol{u}\boldsymbol{u}}^{-1}$. -/
theorem inv_optInducingCov {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) :
    (optInducingCov Kuu Kfu σ)⁻¹ =
      Kuu⁻¹ + σ⁻¹ ^ 2 • (Kuu⁻¹ * Kfuᵀ * Kfu * Kuu⁻¹) := by
  set A := Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu)
  have hKuu_unit : IsUnit Kuu.det := isUnit_iff_ne_zero.mpr hKuu.det_pos.ne'
  have hA_unit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (posDef_add_sigma_inv_sq_smul_gram hKuu Kfu σ).det_pos.ne'
  have hfac : Kuu⁻¹ + σ⁻¹ ^ 2 • (Kuu⁻¹ * Kfuᵀ * Kfu * Kuu⁻¹) = Kuu⁻¹ * A * Kuu⁻¹ := by
    simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul Kuu hKuu_unit, Matrix.one_mul, Matrix.mul_assoc]
  refine Matrix.inv_eq_right_inv ?_
  rw [optInducingCov_def, hfac]
  calc (Kuu * A⁻¹ * Kuu) * (Kuu⁻¹ * A * Kuu⁻¹)
      = Kuu * A⁻¹ * (Kuu * Kuu⁻¹) * A * Kuu⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Kuu * (A⁻¹ * A) * Kuu⁻¹ := by
        rw [Matrix.mul_nonsing_inv Kuu hKuu_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Kuu * Kuu⁻¹ := by rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv Kuu hKuu_unit

/-- **Canonical-parameter identity** (Appendix A.7, lines 904–912):
$(\Sigma_{\boldsymbol{u}}^\star)^{-1} \mu_{\boldsymbol{u}}^\star =
\sigma^{-2} K_{\boldsymbol{u}\boldsymbol{u}}^{-1}
K_{\boldsymbol{u}\boldsymbol{f}} \boldsymbol{y}$. -/
theorem inv_optInducingCov_mulVec_optInducingMean {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) :
    (optInducingCov Kuu Kfu σ)⁻¹ *ᵥ optInducingMean Kuu Kfu σ y =
      σ⁻¹ ^ 2 • (Kuu⁻¹ *ᵥ (Kfuᵀ *ᵥ y)) := by
  have hKuu_unit : IsUnit Kuu.det := isUnit_iff_ne_zero.mpr hKuu.det_pos.ne'
  rw [optInducingMean_def, varMeanCoeffGeneral_eq_inv_sigma_sq hKuu Kfu hσ y,
    inv_optInducingCov hKuu Kfu σ]
  set A := Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu)
  have hA_unit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (posDef_add_sigma_inv_sq_smul_gram hKuu Kfu σ).det_pos.ne'
  have hfac : Kuu⁻¹ + σ⁻¹ ^ 2 • (Kuu⁻¹ * Kfuᵀ * Kfu * Kuu⁻¹) = Kuu⁻¹ * A * Kuu⁻¹ := by
    simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul Kuu hKuu_unit, Matrix.one_mul, Matrix.mul_assoc]
  rw [hfac, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hmat : Kuu⁻¹ * A * Kuu⁻¹ * Kuu * A⁻¹ = Kuu⁻¹ := by
    calc Kuu⁻¹ * A * Kuu⁻¹ * Kuu * A⁻¹
        = Kuu⁻¹ * A * (Kuu⁻¹ * Kuu) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Kuu⁻¹ * (A * A⁻¹) := by
          rw [Matrix.nonsing_inv_mul Kuu hKuu_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Kuu⁻¹ := by rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]

/-- **Completing the square in the negative log-density (`e:uVarDist`, line 912)**:
$\boldsymbol{u}^\top K_{\boldsymbol{u}\boldsymbol{u}}^{-1} \boldsymbol{u} +
\sigma^{-2} \sum_{i=1}^n (y_i - (K_{\boldsymbol{f}\boldsymbol{u}}
K_{\boldsymbol{u}\boldsymbol{u}}^{-1} \boldsymbol{u})_i)^2$
equals $(\boldsymbol{u} - \mu_{\boldsymbol{u}}^\star)^\top (\Sigma_{\boldsymbol{u}}^\star)^{-1}
(\boldsymbol{u} - \mu_{\boldsymbol{u}}^\star)$ plus a $\boldsymbol{u}$-independent constant. -/
theorem inducing_negLogDensity_complete_square {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) (u : Fin m → ℝ) :
    u ⬝ᵥ (Kuu⁻¹ *ᵥ u) + σ⁻¹ ^ 2 * ∑ i : Fin n, (y i - (Kfu *ᵥ (Kuu⁻¹ *ᵥ u)) i) ^ 2 =
      (u - optInducingMean Kuu Kfu σ y) ⬝ᵥ
          ((optInducingCov Kuu Kfu σ)⁻¹ *ᵥ (u - optInducingMean Kuu Kfu σ y)) +
        (σ⁻¹ ^ 2 * (y ⬝ᵥ y) -
          optInducingMean Kuu Kfu σ y ⬝ᵥ
            ((optInducingCov Kuu Kfu σ)⁻¹ *ᵥ optInducingMean Kuu Kfu σ y)) := by
  set muStar := optInducingMean Kuu Kfu σ y
  set covStar := optInducingCov Kuu Kfu σ
  have hS_inv_sym : covStar⁻¹.IsSymm := (posDef_optInducingCov hKuu Kfu σ).inv.isHermitian
  have hKuu_inv_sym : Kuu⁻¹.IsSymm := hKuu.inv.isHermitian
  have hsum_sq : ∑ i : Fin n, (y i - (Kfu *ᵥ (Kuu⁻¹ *ᵥ u)) i) ^ 2 =
      y ⬝ᵥ y - 2 * (u ⬝ᵥ (Kuu⁻¹ *ᵥ (Kfuᵀ *ᵥ y))) +
        u ⬝ᵥ ((Kuu⁻¹ * Kfuᵀ * Kfu * Kuu⁻¹) *ᵥ u) := by
    have h1 : ∑ i : Fin n, (y i - (Kfu *ᵥ (Kuu⁻¹ *ᵥ u)) i) ^ 2 =
        (y - Kfu *ᵥ (Kuu⁻¹ *ᵥ u)) ⬝ᵥ (y - Kfu *ᵥ (Kuu⁻¹ *ᵥ u)) := by simp [dotProduct, sq]
    rw [h1, sub_dotProduct_self]
    have hcross : (Kfu *ᵥ (Kuu⁻¹ *ᵥ u)) ⬝ᵥ y = u ⬝ᵥ (Kuu⁻¹ *ᵥ (Kfuᵀ *ᵥ y)) := by
      rw [mulVec_dotProduct_eq, mulVec_dotProduct_eq, hKuu_inv_sym.eq]
    have hquad : (Kfu *ᵥ (Kuu⁻¹ *ᵥ u)) ⬝ᵥ (Kfu *ᵥ (Kuu⁻¹ *ᵥ u)) =
        u ⬝ᵥ ((Kuu⁻¹ * Kfuᵀ * Kfu * Kuu⁻¹) *ᵥ u) := by
      rw [mulVec_dotProduct_eq, mulVec_dotProduct_eq, hKuu_inv_sym.eq, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hcross, hquad]
  have hrhs_quad : (u - muStar) ⬝ᵥ (covStar⁻¹ *ᵥ (u - muStar)) =
      u ⬝ᵥ (covStar⁻¹ *ᵥ u) - 2 * (u ⬝ᵥ (covStar⁻¹ *ᵥ muStar)) +
        muStar ⬝ᵥ (covStar⁻¹ *ᵥ muStar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_symm_comm hS_inv_sym muStar u]; ring
  have hu_prec : u ⬝ᵥ (covStar⁻¹ *ᵥ u) =
      u ⬝ᵥ (Kuu⁻¹ *ᵥ u) + σ⁻¹ ^ 2 * (u ⬝ᵥ ((Kuu⁻¹ * Kfuᵀ * Kfu * Kuu⁻¹) *ᵥ u)) := by
    rw [inv_optInducingCov hKuu Kfu σ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hu_lin : u ⬝ᵥ (covStar⁻¹ *ᵥ muStar) = σ⁻¹ ^ 2 * (u ⬝ᵥ (Kuu⁻¹ *ᵥ (Kfuᵀ *ᵥ y))) := by
    rw [inv_optInducingCov_mulVec_optInducingMean hKuu Kfu hσ y, dotProduct_smul, smul_eq_mul]
  rw [hsum_sq, hrhs_quad, hu_prec, hu_lin]; ring

/-- Log-likelihood ratio of the optimal inducing-variable variational distribution
`optInducingMeasure` against the Gaussian prior `multivariateGaussian 0 Kuu` (eqs. `e:optimalVP`
and `e:uVarDist`): it equals `expectedCondLogLik` up to an explicit normalizing constant. -/
theorem llr_optInducingMeasure_prior_ae_volume {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) :
    let covStar := optInducingCov Kuu Kfu σ
    let muStar := optInducingMean Kuu Kfu σ y
    let logZ := 2⁻¹ * (Real.log (Kuu.det / covStar.det) +
      (σ⁻¹ ^ 2 * (y ⬝ᵥ y) - muStar ⬝ᵥ (covStar⁻¹ *ᵥ muStar)))
    llr (optInducingMeasure Kuu Kfu σ y) (multivariateGaussian 0 Kuu) =ᵐ[volume]
      fun u ↦ logZ + expectedCondLogLik Kuu Kfu σ y u := by
  intro covStar muStar logZ
  have hS := posDef_optInducingCov hKuu Kfu σ
  filter_upwards [llr_multivariateGaussian_ae_volume (WithLp.toLp 2 muStar) 0 hS hKuu] with u hu
  rw [optInducingMeasure_def, hu, sub_zero, inner_toEuclideanLin_eq_dotProduct,
    inner_toEuclideanLin_eq_dotProduct, expectedCondLogLik_def]
  have hcs := inducing_negLogDensity_complete_square hKuu Kfu hσ y u.ofLp
  change _ = logZ + _
  have hsub : (u - WithLp.toLp 2 muStar).ofLp = u.ofLp - muStar := rfl
  rw [hsub]; dsimp only [logZ]; linarith

private lemma integrable_expectedCondLogLik {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) {Ψu : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Ψu]
    (hΨ : MemLp id 2 Ψu) :
    Integrable (expectedCondLogLik Kuu Kfu σ y) Ψu := by
  set covStar := optInducingCov Kuu Kfu σ
  set muStar := optInducingMean Kuu Kfu σ y
  set logZ := 2⁻¹ * (Real.log (Kuu.det / covStar.det) +
    (σ⁻¹ ^ 2 * (y ⬝ᵥ y) - muStar ⬝ᵥ (covStar⁻¹ *ᵥ muStar)))
  have hpt : expectedCondLogLik Kuu Kfu σ y = fun u ↦
      2⁻¹ * ((Real.log (Kuu.det / covStar.det) -
        ⟪u - WithLp.toLp 2 muStar, covStar⁻¹.toEuclideanLin (u - WithLp.toLp 2 muStar)⟫_ℝ) +
        ⟪u - 0, Kuu⁻¹.toEuclideanLin (u - 0)⟫_ℝ) - logZ := funext fun u ↦ by
    rw [sub_zero, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      expectedCondLogLik_def]
    have hcs := inducing_negLogDensity_complete_square hKuu Kfu hσ y u.ofLp
    have hsub : (u - WithLp.toLp 2 muStar).ofLp = u.ofLp - muStar := rfl
    rw [hsub]; dsimp only [logZ]; linarith
  rw [hpt]
  exact ((((integrable_const _).sub
    (integrable_inner_toEuclideanLin_sub_of_memLp_two hΨ covStar⁻¹ (WithLp.toLp 2 muStar))).add
    (integrable_inner_toEuclideanLin_sub_of_memLp_two hΨ Kuu⁻¹ 0)).const_mul _).sub
    (integrable_const _)

private lemma inducingElbo_optInducingMeasure_eq_neg_logZ {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) :
    let covStar := optInducingCov Kuu Kfu σ
    let muStar := optInducingMean Kuu Kfu σ y
    inducingElbo Kuu Kfu σ y (optInducingMeasure Kuu Kfu σ y) =
      -(2⁻¹ * (Real.log (Kuu.det / covStar.det) +
        (σ⁻¹ ^ 2 * (y ⬝ᵥ y) - muStar ⬝ᵥ (covStar⁻¹ *ᵥ muStar)))) := by
  intro covStar muStar
  set priorU := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) Kuu
  set psiStar := optInducingMeasure Kuu Kfu σ y
  set logZ := 2⁻¹ * (Real.log (Kuu.det / covStar.det) +
    (σ⁻¹ ^ 2 * (y ⬝ᵥ y) - muStar ⬝ᵥ (covStar⁻¹ *ᵥ muStar)))
  have hS := posDef_optInducingCov hKuu Kfu σ
  have hac : psiStar ≪ priorU :=
    multivariateGaussian_absolutelyContinuous_multivariateGaussian
      (WithLp.toLp 2 muStar) 0 hS hKuu
  have hllr_star : llr psiStar priorU =ᵐ[psiStar]
      fun u ↦ logZ + expectedCondLogLik Kuu Kfu σ y u :=
    (multivariateGaussian_absolutelyContinuous_volume (WithLp.toLp 2 muStar) hS).ae_le
      (llr_optInducingMeasure_prior_ae_volume hKuu Kfu hσ y)
  have hint_lik : Integrable (expectedCondLogLik Kuu Kfu σ y) psiStar :=
    integrable_expectedCondLogLik hKuu Kfu hσ y IsGaussian.memLp_two_id
  rw [inducingElbo_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae hllr_star, integral_add (integrable_const logZ) hint_lik,
    integral_const, probReal_univ, one_smul]
  ring

/-- Exact ELBO–KL identity (Appendix A.7, lines 874–888): for any square-integrable probability
measure `Ψu` on `EuclideanSpace ℝ (Fin m)` with finite prior KL divergence,
`klDiv Ψu (optInducingMeasure Kuu Kfu σ y) ≠ ∞` and
`inducingElbo Kuu Kfu σ y Ψu = inducingElbo Kuu Kfu σ y (optInducingMeasure Kuu Kfu σ y) -
  (klDiv Ψu (optInducingMeasure Kuu Kfu σ y)).toReal`. -/
theorem inducingElbo_eq_sub_klDiv {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ) (y : Fin n → ℝ)
    {Ψu : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Ψu] (hΨ : MemLp id 2 Ψu)
    (hfin : klDiv Ψu (multivariateGaussian 0 Kuu) ≠ ∞) :
    klDiv Ψu (optInducingMeasure Kuu Kfu σ y) ≠ ∞ ∧
      inducingElbo Kuu Kfu σ y Ψu =
        inducingElbo Kuu Kfu σ y (optInducingMeasure Kuu Kfu σ y) -
          (klDiv Ψu (optInducingMeasure Kuu Kfu σ y)).toReal := by
  set priorU := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) Kuu
  set psiStar := optInducingMeasure Kuu Kfu σ y
  set covStar := optInducingCov Kuu Kfu σ
  set muStar := optInducingMean Kuu Kfu σ y
  set logZ := 2⁻¹ * (Real.log (Kuu.det / covStar.det) +
    (σ⁻¹ ^ 2 * (y ⬝ᵥ y) - muStar ⬝ᵥ (covStar⁻¹ *ᵥ muStar)))
  have hS := posDef_optInducingCov hKuu Kfu σ
  obtain ⟨hac_prior, hint_prior⟩ := klDiv_ne_top_iff.mp hfin
  have hac_star : Ψu ≪ psiStar :=
    hac_prior.trans (multivariateGaussian_absolutelyContinuous_multivariateGaussian
      0 (WithLp.toLp 2 muStar) hKuu hS)
  have hllr_Ψ : llr psiStar priorU =ᵐ[Ψu] fun u ↦ logZ + expectedCondLogLik Kuu Kfu σ y u :=
    (hac_prior.trans (multivariateGaussian_absolutelyContinuous_volume 0 hKuu)).ae_le
      (llr_optInducingMeasure_prior_ae_volume hKuu Kfu hσ y)
  have hchain : llr Ψu psiStar + llr psiStar priorU =ᵐ[Ψu] llr Ψu priorU :=
    TauCeti.llr_add_llr hac_star hac_prior
  have hint_lik_Ψ := integrable_expectedCondLogLik hKuu Kfu hσ y hΨ
  have hint_llr_star_Ψ : Integrable (llr psiStar priorU) Ψu :=
    (integrable_congr hllr_Ψ).mpr ((integrable_const logZ).add hint_lik_Ψ)
  have hint_Ψ_star : Integrable (llr Ψu psiStar) Ψu := by
    have hdiff : llr Ψu psiStar =ᵐ[Ψu] fun u ↦ llr Ψu priorU u - llr psiStar priorU u := by
      filter_upwards [hchain] with u hu
      have hu' : llr Ψu psiStar u + llr psiStar priorU u = llr Ψu priorU u := hu
      linarith
    exact (integrable_congr hdiff).mpr (hint_prior.sub hint_llr_star_Ψ)
  have hkl_Ψ : (klDiv Ψu priorU).toReal =
      (klDiv Ψu psiStar).toReal + logZ + ∫ u, expectedCondLogLik Kuu Kfu σ y u ∂Ψu := by
    rw [toReal_klDiv_of_measure_eq hac_prior (by simp),
      toReal_klDiv_of_measure_eq hac_star (by simp),
      ← integral_congr_ae hchain, Pi.add_def, integral_add hint_Ψ_star hint_llr_star_Ψ,
      integral_congr_ae hllr_Ψ, integral_add (integrable_const logZ) hint_lik_Ψ,
      integral_const, probReal_univ, one_smul, add_assoc]
  refine ⟨klDiv_ne_top hac_star hint_Ψ_star, ?_⟩
  rw [inducingElbo_optInducingMeasure_eq_neg_logZ hKuu Kfu hσ y, inducingElbo_def, hkl_Ψ]
  dsimp only [logZ]; ring

/-- **Exact ELBO maximum identity (eq. `e:ELBO`, line 887)**: at the optimal inducing-variable
distribution `optInducingMeasure`, `inducingElbo` equals the log-evidence integral
$\log \int \exp(\mathrm{expectedCondLogLik}(\boldsymbol{u}))\,
d\Pi_{\boldsymbol{u}}(\boldsymbol{u})$. -/
theorem inducingElbo_optInducingMeasure_eq_log_integral {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) :
    inducingElbo Kuu Kfu σ y (optInducingMeasure Kuu Kfu σ y) =
      Real.log (∫ u, Real.exp (expectedCondLogLik Kuu Kfu σ y u) ∂multivariateGaussian 0 Kuu) := by
  set priorU := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) Kuu
  set psiStar := optInducingMeasure Kuu Kfu σ y
  set covStar := optInducingCov Kuu Kfu σ
  set muStar := optInducingMean Kuu Kfu σ y
  set logZ := 2⁻¹ * (Real.log (Kuu.det / covStar.det) +
    (σ⁻¹ ^ 2 * (y ⬝ᵥ y) - muStar ⬝ᵥ (covStar⁻¹ *ᵥ muStar)))
  have hS := posDef_optInducingCov hKuu Kfu σ
  have hac : psiStar ≪ priorU :=
    multivariateGaussian_absolutelyContinuous_multivariateGaussian
      (WithLp.toLp 2 muStar) 0 hS hKuu
  have hac_rev : priorU ≪ psiStar :=
    multivariateGaussian_absolutelyContinuous_multivariateGaussian
      0 (WithLp.toLp 2 muStar) hKuu hS
  have hllr_prior : llr psiStar priorU =ᵐ[priorU]
      fun u ↦ logZ + expectedCondLogLik Kuu Kfu σ y u :=
    (multivariateGaussian_absolutelyContinuous_volume 0 hKuu).ae_le
      (llr_optInducingMeasure_prior_ae_volume hKuu Kfu hσ y)
  have : IsProbabilityMeasure priorU := by dsimp only [priorU]; infer_instance
  have : IsProbabilityMeasure psiStar := by dsimp only [psiStar]; infer_instance
  have : psiStar.HaveLebesgueDecomposition priorU :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite psiStar priorU
  have hrn_ae : psiStar.rnDeriv priorU =ᵐ[priorU]
      fun u ↦ ENNReal.ofReal (Real.exp (logZ + expectedCondLogLik Kuu Kfu σ y u)) := by
    filter_upwards [hllr_prior, Measure.rnDeriv_lt_top psiStar priorU,
      hac_rev.ae_le (Measure.rnDeriv_pos hac)] with u hu htop hpos
    have hlog : Real.log (psiStar.rnDeriv priorU u).toReal =
        logZ + expectedCondLogLik Kuu Kfu σ y u := hu
    rw [← hlog, Real.exp_log (ENNReal.toReal_pos hpos.ne' htop.ne),
      ENNReal.ofReal_toReal htop.ne]
  have hlint_one : ∫⁻ u, ENNReal.ofReal (Real.exp (logZ + expectedCondLogLik Kuu Kfu σ y u))
      ∂priorU = 1 := by
    rw [← lintegral_congr_ae hrn_ae, Measure.lintegral_rnDeriv hac, measure_univ]
  have hlint_eq : ∫⁻ u, ENNReal.ofReal (Real.exp (expectedCondLogLik Kuu Kfu σ y u)) ∂priorU =
      ENNReal.ofReal (Real.exp (-logZ)) := by
    have hmul : ENNReal.ofReal (Real.exp logZ) *
        ∫⁻ u, ENNReal.ofReal (Real.exp (expectedCondLogLik Kuu Kfu σ y u)) ∂priorU = 1 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      convert hlint_one using 2
      ext u; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hinv : ENNReal.ofReal (Real.exp (-logZ)) * ENNReal.ofReal (Real.exp logZ) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    calc ∫⁻ u, ENNReal.ofReal (Real.exp (expectedCondLogLik Kuu Kfu σ y u)) ∂priorU
        = ENNReal.ofReal (Real.exp (-logZ)) * (ENNReal.ofReal (Real.exp logZ) *
            ∫⁻ u, ENNReal.ofReal (Real.exp (expectedCondLogLik Kuu Kfu σ y u)) ∂priorU) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = ENNReal.ofReal (Real.exp (-logZ)) := by rw [hmul, mul_one]
  have hmeas_exp : AEStronglyMeasurable
      (fun u ↦ Real.exp (expectedCondLogLik Kuu Kfu σ y u)) priorU :=
    (show Continuous fun u : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (expectedCondLogLik Kuu Kfu σ y u) by unfold expectedCondLogLik; fun_prop
    ).aestronglyMeasurable
  rw [inducingElbo_optInducingMeasure_eq_neg_logZ hKuu Kfu hσ y,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le) hmeas_exp,
    hlint_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- **Global ELBO maximization (eqs. `e:klmin`, `e:ELBO`, `e:optimalVP`)**: among all
square-integrable probability measures `Ψu` on `EuclideanSpace ℝ (Fin m)` with finite prior KL
divergence, `optInducingMeasure` maximizes `inducingElbo`. -/
theorem inducingElbo_le_optInducing {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ) (y : Fin n → ℝ)
    {Ψu : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Ψu] (hΨ : MemLp id 2 Ψu)
    (hfin : klDiv Ψu (multivariateGaussian 0 Kuu) ≠ ∞) :
    inducingElbo Kuu Kfu σ y Ψu ≤ inducingElbo Kuu Kfu σ y (optInducingMeasure Kuu Kfu σ y) := by
  have hdecomp := (inducingElbo_eq_sub_klDiv hKuu Kfu hσ y hΨ hfin).2
  linarith [ENNReal.toReal_nonneg (a := klDiv Ψu (optInducingMeasure Kuu Kfu σ y))]

/-- **Unique ELBO maximizer (eq. `e:optimalVP`)**: a square-integrable probability measure `Ψu`
with finite prior KL achieves the maximum ELBO if and only if `Ψu = optInducingMeasure`. -/
theorem inducingElbo_eq_optInducing_iff {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ) (y : Fin n → ℝ)
    {Ψu : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Ψu] (hΨ : MemLp id 2 Ψu)
    (hfin : klDiv Ψu (multivariateGaussian 0 Kuu) ≠ ∞) :
    inducingElbo Kuu Kfu σ y Ψu = inducingElbo Kuu Kfu σ y (optInducingMeasure Kuu Kfu σ y) ↔
      Ψu = optInducingMeasure Kuu Kfu σ y := by
  obtain ⟨hfin_star, hdecomp⟩ := inducingElbo_eq_sub_klDiv hKuu Kfu hσ y hΨ hfin
  refine ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  have htoReal : (klDiv Ψu (optInducingMeasure Kuu Kfu σ y)).toReal = 0 := by linarith
  exact klDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right hfin_star)

/-- **ELBO optimality over the Gaussian variational class $\mathcal{Q}$** (lines 192 and 870):
every nondegenerate multivariate Gaussian `multivariateGaussian muU Su` (`Su.PosDef`) satisfies
`inducingElbo ≤ inducingElbo (optInducingMeasure ...)`. -/
theorem inducingElbo_multivariateGaussian_le_optInducing
    {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (y : Fin n → ℝ) (muU : EuclideanSpace ℝ (Fin m))
    {Su : Matrix (Fin m) (Fin m) ℝ} (hSu : Su.PosDef) :
    inducingElbo Kuu Kfu σ y (multivariateGaussian muU Su) ≤
      inducingElbo Kuu Kfu σ y (optInducingMeasure Kuu Kfu σ y) :=
  inducingElbo_le_optInducing hKuu Kfu hσ y IsGaussian.memLp_two_id
    (klDiv_multivariateGaussian_ne_top hSu hKuu)

/-- Unique attainment of the ELBO maximum within the nondegenerate Gaussian variational class. -/
theorem inducingElbo_multivariateGaussian_eq_iff {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) {σ : ℝ} (hσ : 0 < σ) (y : Fin n → ℝ)
    (muU : EuclideanSpace ℝ (Fin m)) {Su : Matrix (Fin m) (Fin m) ℝ} (hSu : Su.PosDef) :
    inducingElbo Kuu Kfu σ y (multivariateGaussian muU Su) =
        inducingElbo Kuu Kfu σ y (optInducingMeasure Kuu Kfu σ y) ↔
      multivariateGaussian muU Su = optInducingMeasure Kuu Kfu σ y :=
  inducingElbo_eq_optInducing_iff hKuu Kfu hσ y IsGaussian.memLp_two_id
    (klDiv_multivariateGaussian_ne_top hSu hKuu)

/-- **Gaussian moment-projection optimality for the inducing-variable KL objective**: for every
square-integrable probability measure `Ψu` with positive-definite covariance matrix, matching its
mean and covariance with a multivariate Gaussian weakly decreases the KL divergence to
`optInducingMeasure`, and the global minimum `0` is uniquely attained at `optInducingMeasure`. -/
theorem klDiv_optInducing_gaussian_le {Kuu : Matrix (Fin m) (Fin m) ℝ}
    (hKuu : Kuu.PosDef) (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ)
    {Ψu : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Ψu] (hΨ : MemLp id 2 Ψu)
    (hcov : (TauCeti.covMatrix Ψu).PosDef) :
    klDiv (multivariateGaussian (∫ u, u ∂Ψu) (TauCeti.covMatrix Ψu))
        (optInducingMeasure Kuu Kfu σ y) ≤
      klDiv Ψu (optInducingMeasure Kuu Kfu σ y) ∧
      (klDiv Ψu (optInducingMeasure Kuu Kfu σ y) = 0 ↔ Ψu = optInducingMeasure Kuu Kfu σ y) :=
  ⟨klDiv_multivariateGaussian_covMatrix_le_klDiv hΨ hcov _ (posDef_optInducingCov hKuu Kfu σ),
    klDiv_eq_zero_iff⟩

/-- **Induced variational GP mean formula (Appendix A.7, line 916; repaired eq. `e:vpm`)**:
$K_{x\boldsymbol{u}} K_{\boldsymbol{u}\boldsymbol{u}}^{-1} \mu_{\boldsymbol{u}}^\star =
K_{x\boldsymbol{u}} (\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} + K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}\boldsymbol{f}} \boldsymbol{y}$. -/
theorem induced_varMean_eq {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) (Kxu : Fin m → ℝ) :
    Kxu ⬝ᵥ (Kuu⁻¹ *ᵥ optInducingMean Kuu Kfu σ y) =
      Kxu ⬝ᵥ ((σ ^ 2 • Kuu + Kfuᵀ * Kfu)⁻¹ *ᵥ (Kfuᵀ *ᵥ y)) := by
  have hKuu_unit : IsUnit Kuu.det := isUnit_iff_ne_zero.mpr hKuu.det_pos.ne'
  rw [optInducingMean_def, varMeanCoeffGeneral_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul Kuu hKuu_unit, Matrix.one_mulVec]

/-- **Integral representation of the induced variational GP mean (lines 914–916)**:
$\int K_{x\boldsymbol{u}} K_{\boldsymbol{u}\boldsymbol{u}}^{-1} \boldsymbol{u}\,
d\Psi_{\boldsymbol{u}}^\star(\boldsymbol{u}) = K_{x\boldsymbol{u}}
(\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} + K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}\boldsymbol{f}} \boldsymbol{y}$. -/
theorem integral_induced_varMean_eq {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) (Kxu : Fin m → ℝ) :
    ∫ u, Kxu ⬝ᵥ (Kuu⁻¹ *ᵥ u.ofLp) ∂optInducingMeasure Kuu Kfu σ y =
      Kxu ⬝ᵥ ((σ ^ 2 • Kuu + Kfuᵀ * Kfu)⁻¹ *ᵥ (Kfuᵀ *ᵥ y)) := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (innerSL ℝ (WithLp.toLp 2 Kxu)).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) Kuu⁻¹)
  have hL : ∀ u : EuclideanSpace ℝ (Fin m), Kxu ⬝ᵥ (Kuu⁻¹ *ᵥ u.ofLp) = L u :=
    fun u ↦ dotProduct_mulVec_eq_inner Kuu⁻¹ Kxu u
  simp_rw [hL]
  have hcomm :=
    L.integral_comp_comm (IsGaussian.integrable_id (μ := optInducingMeasure Kuu Kfu σ y))
  simp only [id_eq] at hcomm
  rw [hcomm, optInducingMeasure_def, integral_id_multivariateGaussian, ← hL]
  exact induced_varMean_eq hKuu Kfu σ y Kxu

private lemma inv_mul_optInducingCov_mul_inv {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) :
    Kuu⁻¹ * optInducingCov Kuu Kfu σ * Kuu⁻¹ = (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ := by
  have hKuu_unit : IsUnit Kuu.det := isUnit_iff_ne_zero.mpr hKuu.det_pos.ne'
  calc Kuu⁻¹ * optInducingCov Kuu Kfu σ * Kuu⁻¹
      = (Kuu⁻¹ * Kuu) * (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ * (Kuu * Kuu⁻¹) := by
        rw [optInducingCov_def]; simp only [Matrix.mul_assoc]
    _ = (Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ := by
        rw [Matrix.nonsing_inv_mul Kuu hKuu_unit, Matrix.mul_nonsing_inv Kuu hKuu_unit,
          Matrix.one_mul, Matrix.mul_one]

/-- **Induced variational GP covariance formula (Appendix A.7, line 923; eq. `e:vpc`)**:
substituting $\Sigma_{\boldsymbol{u}}^\star$ into the law of total covariance yields
$k(x, y) - K_{x\boldsymbol{u}} K_{\boldsymbol{u}\boldsymbol{u}}^{-1} K_{\boldsymbol{u}y} +
K_{x\boldsymbol{u}} (K_{\boldsymbol{u}\boldsymbol{u}} + \sigma^{-2}
K_{\boldsymbol{u}\boldsymbol{f}} K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}y}$. -/
theorem induced_varCov_eq {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (k_xy : ℝ) (Kxu Kuy : Fin m → ℝ) :
    k_xy - Kxu ⬝ᵥ (Kuu⁻¹ *ᵥ Kuy) +
        Kxu ⬝ᵥ (Kuu⁻¹ *ᵥ (optInducingCov Kuu Kfu σ *ᵥ (Kuu⁻¹ *ᵥ Kuy))) =
      k_xy - Kxu ⬝ᵥ (Kuu⁻¹ *ᵥ Kuy) +
        Kxu ⬝ᵥ ((Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ *ᵥ Kuy) := by
  congr 2
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, inv_mul_optInducingCov_mul_inv hKuu Kfu σ]

/-- **Law-of-total-covariance term under `optInducingMeasure` (lines 921–923)**:
$\mathrm{cov}_{\Psi_{\boldsymbol{u}}^\star}(K_{x\boldsymbol{u}}
K_{\boldsymbol{u}\boldsymbol{u}}^{-1} \boldsymbol{u}, K_{y\boldsymbol{u}}
K_{\boldsymbol{u}\boldsymbol{u}}^{-1} \boldsymbol{u}) = K_{x\boldsymbol{u}}
(K_{\boldsymbol{u}\boldsymbol{u}} + \sigma^{-2} K_{\boldsymbol{u}\boldsymbol{f}}
K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}y}$. -/
theorem cov_induced_varMean_eq {Kuu : Matrix (Fin m) (Fin m) ℝ} (hKuu : Kuu.PosDef)
    (Kfu : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (y : Fin n → ℝ) (Kxu Kuy : Fin m → ℝ) :
    cov[fun u : EuclideanSpace ℝ (Fin m) ↦ Kxu ⬝ᵥ (Kuu⁻¹ *ᵥ u.ofLp),
        fun u : EuclideanSpace ℝ (Fin m) ↦ Kuy ⬝ᵥ (Kuu⁻¹ *ᵥ u.ofLp);
        optInducingMeasure Kuu Kfu σ y] =
      Kxu ⬝ᵥ ((Kuu + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ *ᵥ Kuy) := by
  simp_rw [dotProduct_mulVec_eq_inner]
  rw [optInducingMeasure_def,
    TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
      _ (posDef_optInducingCov hKuu Kfu σ).posSemidef Kuu⁻¹ Kuu⁻¹
      (WithLp.toLp 2 Kxu) (WithLp.toLp 2 Kuy)]
  have hKuu_inv_sym : Kuu⁻¹.IsSymm := hKuu.inv.isHermitian
  change Kxu ⬝ᵥ ((Kuu⁻¹ * optInducingCov Kuu Kfu σ * Kuu⁻¹ᵀ) *ᵥ Kuy) = _
  rw [hKuu_inv_sym.eq, inv_mul_optInducingCov_mul_inv hKuu Kfu σ]

end AppendixA7

section SpectralSpecialization

/-! ### 4. Specialization to Population Spectral Features (`e:k`, `e:vpmu`, `e:vpcu`) -/

private lemma diagonal_mul_inv_diagonal {m : ℕ} {lam : ℕ → ℝ} (hlam : ∀ j : Fin m, 0 < lam j.1) :
    Matrix.diagonal (fun j : Fin m ↦ lam j.1) *
      Matrix.diagonal (fun j : Fin m ↦ (lam j.1)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext j; exact mul_inv_cancel₀ (hlam j).ne'

private lemma inv_diagonal_mul_diagonal {m : ℕ} {lam : ℕ → ℝ} (hlam : ∀ j : Fin m, 0 < lam j.1) :
    Matrix.diagonal (fun j : Fin m ↦ (lam j.1)⁻¹) *
      Matrix.diagonal (fun j : Fin m ↦ lam j.1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext j; exact inv_mul_cancel₀ (hlam j).ne'

private lemma inv_spectral_inner {X : Type*} (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (hlam : ∀ j : Fin m, 0 < lam j.1) :
    let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ lam j.1
    let Λinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ (lam j.1)⁻¹
    let Kfu : Matrix (Fin n) (Fin m) ℝ := designMatrix φ m x * Λ
    (Λ + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ = Λinv * varCovMatrix lam σ φ m x * Λinv := by
  intro Λ Λinv Kfu
  set Φ := designMatrix φ m x
  set B := Λinv + σ⁻¹ ^ 2 • (Φᵀ * Φ)
  have hC : varCovMatrix lam σ φ m x = B⁻¹ := varCovMatrix_eq_inv_add lam σ φ m x hlam
  have hB_pd : B.PosDef := (Matrix.PosDef.diagonal fun j ↦ inv_pos.mpr (hlam j)).add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self Φ).smul (sq_nonneg σ⁻¹))
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'
  have hΛ_mul : Λ * Λinv = 1 := diagonal_mul_inv_diagonal hlam
  have hΛ_tr : Λᵀ = Λ := Matrix.diagonal_transpose _
  have hfac : Λ + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu) = Λ * B * Λ := by
    simp only [B, Kfu, Matrix.transpose_mul, hΛ_tr, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Λ Λinv Λ, hΛ_mul, Matrix.one_mul]
  refine Matrix.inv_eq_right_inv ?_
  rw [hfac, hC]
  calc (Λ * B * Λ) * (Λinv * B⁻¹ * Λinv)
      = Λ * B * (Λ * Λinv) * B⁻¹ * Λinv := by simp only [Matrix.mul_assoc]
    _ = Λ * (B * B⁻¹) * Λinv := by rw [hΛ_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Λ * Λinv := by rw [Matrix.mul_nonsing_inv B hB_unit, Matrix.mul_one]
    _ = 1 := hΛ_mul

/-- Under population spectral features ($K_{\boldsymbol{u}\boldsymbol{u}} = \Lambda$,
$K_{\boldsymbol{f}\boldsymbol{u}} = \Phi \Lambda$, eq. `e:k`), the optimal inducing-variable
covariance matrix `optInducingCov` equals `varCovMatrix`. -/
theorem optInducingCov_spectral {X : Type*} (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (hlam : ∀ j : Fin m, 0 < lam j.1) :
    let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ lam j.1
    optInducingCov Λ (designMatrix φ m x * Λ) σ = varCovMatrix lam σ φ m x := by
  intro Λ
  set Λinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ (lam j.1)⁻¹
  rw [optInducingCov_def, inv_spectral_inner lam σ φ m x hlam]
  calc Λ * (Λinv * varCovMatrix lam σ φ m x * Λinv) * Λ
      = (Λ * Λinv) * varCovMatrix lam σ φ m x * (Λinv * Λ) := by simp only [Matrix.mul_assoc]
    _ = varCovMatrix lam σ φ m x := by
        rw [diagonal_mul_inv_diagonal hlam, inv_diagonal_mul_diagonal hlam, Matrix.one_mul,
          Matrix.mul_one]

/-- Under population spectral features (eq. `e:k`), the optimal inducing-variable mean vector
`optInducingMean` equals `varPostMeanCoeff`. -/
theorem optInducingMean_spectral {X : Type*} (lam : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ)
    (hlam : ∀ j : Fin m, 0 < lam j.1) :
    let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ lam j.1
    optInducingMean Λ (designMatrix φ m x * Λ) σ y = varPostMeanCoeff lam σ φ m x y := by
  intro Λ
  set Λinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ (lam j.1)⁻¹
  have hΛ_pd : Λ.PosDef := Matrix.PosDef.diagonal hlam
  have hΛ_tr : Λᵀ = Λ := Matrix.diagonal_transpose _
  rw [optInducingMean_def, varMeanCoeffGeneral_eq_inv_sigma_sq hΛ_pd _ hσ y,
    inv_spectral_inner lam σ φ m x hlam, Matrix.mulVec_smul, varPostMeanCoeff_def]
  congr 1
  rw [Matrix.transpose_mul, hΛ_tr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hmat : Λ * (Λinv * varCovMatrix lam σ φ m x * Λinv) * (Λ * (designMatrix φ m x)ᵀ) =
      varCovMatrix lam σ φ m x * (designMatrix φ m x)ᵀ := by
    calc Λ * (Λinv * varCovMatrix lam σ φ m x * Λinv) * (Λ * (designMatrix φ m x)ᵀ)
        = (Λ * Λinv) * varCovMatrix lam σ φ m x * (Λinv * Λ) * (designMatrix φ m x)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = varCovMatrix lam σ φ m x * (designMatrix φ m x)ᵀ := by
          rw [diagonal_mul_inv_diagonal hlam, inv_diagonal_mul_diagonal hlam, Matrix.one_mul,
            Matrix.mul_one]
  rw [hmat, ← Matrix.mulVec_mulVec]

/-- **Specialization of the general variational mean to population spectral features (eq. `e:vpmu`,
line 263)**: setting $K_{\boldsymbol{u}\boldsymbol{u}} = \Lambda$,
$K_{\boldsymbol{f}\boldsymbol{u}} = \Phi \Lambda$, and $K_{t\boldsymbol{u}, j} =
\lambda_j \varphi_j(t)$ recovers `varPostMeanFun`. -/
theorem varMean_spectral_eq_varPostMeanFun {X : Type*} (lam : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ)
    (hlam : ∀ j : Fin m, 0 < lam j.1) (t : X) :
    let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ lam j.1
    ∑ j : Fin m,
      varMeanCoeffGeneral Λ (designMatrix φ m x * Λ) σ y j * (lam j.1 * φ j.1 t) =
      varPostMeanFun lam σ φ m x y t := by
  intro Λ
  have hmean := optInducingMean_spectral lam hσ φ m x y hlam
  rw [varPostMeanFun_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : lam j.1 * varMeanCoeffGeneral Λ (designMatrix φ m x * Λ) σ y j =
      varPostMeanCoeff lam σ φ m x y j := by
    simpa [optInducingMean_def, Λ, Matrix.mulVec_diagonal] using congrFun hmean j
  calc varMeanCoeffGeneral Λ (designMatrix φ m x * Λ) σ y j * (lam j.1 * φ j.1 t)
      = (lam j.1 * varMeanCoeffGeneral Λ (designMatrix φ m x * Λ) σ y j) * φ j.1 t := by ring
    _ = varPostMeanCoeff lam σ φ m x y j * φ j.1 t := by rw [hj]

/-- **Specialization of the general variational covariance to population spectral features
(eq. `e:vpcu`, lines 265–267)**: plugging the Mercer kernel `mercerKernel` and the population
spectral feature matrices (`e:k`) into eq. `e:vpc` yields `varPostCovKernel`. -/
theorem varCov_spectral_eq_varPostCovKernel {X : Type*} (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (hlam : ∀ j : Fin m, 0 < lam j.1) {u v : X}
    (hsum : Summable fun j : ℕ ↦ lam j * φ j u * φ j v) :
    let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ lam j.1
    let Kfu : Matrix (Fin n) (Fin m) ℝ := designMatrix φ m x * Λ
    let Kxu : Fin m → ℝ := fun j ↦ lam j.1 * φ j.1 u
    let Kuy : Fin m → ℝ := fun j ↦ lam j.1 * φ j.1 v
    mercerKernel lam φ u v - Kxu ⬝ᵥ (Λ⁻¹ *ᵥ Kuy) +
        Kxu ⬝ᵥ ((Λ + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ *ᵥ Kuy) =
      varPostCovKernel lam σ φ m x u v := by
  intro Λ Kfu Kxu Kuy
  set Λinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ (lam j.1)⁻¹
  have hΛ_inv : Λ⁻¹ = Λinv := Matrix.inv_eq_right_inv (diagonal_mul_inv_diagonal hlam)
  have hhead : Kxu ⬝ᵥ (Λ⁻¹ *ᵥ Kuy) = ∑ j ∈ Finset.range m, lam j * φ j u * φ j v := by
    rw [hΛ_inv, ← Fin.sum_univ_eq_sum_range (fun j ↦ lam j * φ j u * φ j v)]
    simp only [dotProduct, Matrix.mulVec_diagonal, Λinv, Kxu, Kuy]
    refine Finset.sum_congr rfl fun j _ ↦ by field_simp [(hlam j).ne']
  have hsplit : mercerKernel lam φ u v - ∑ j ∈ Finset.range m, lam j * φ j u * φ j v =
      ∑' j : ℕ, if m ≤ j then lam j * φ j u * φ j v else 0 := by
    rw [mercerKernel_def]
    have hterm : (fun j : ℕ ↦ lam j * φ j u * φ j v) =
        fun j ↦ (if j < m then lam j * φ j u * φ j v else 0) +
          (if m ≤ j then lam j * φ j u * φ j v else 0) := funext fun j ↦ by
      by_cases hj : j < m
      · simp [hj, not_le.mpr hj]
      · simp [hj, not_lt.mp hj]
    have hsum1 : Summable fun j : ℕ ↦ if j < m then lam j * φ j u * φ j v else 0 :=
      summable_of_ne_finset_zero (s := Finset.range m) fun j hj ↦ by
        simp [Finset.mem_range.not.mp hj]
    have hsum2 : Summable fun j : ℕ ↦ if m ≤ j then lam j * φ j u * φ j v else 0 :=
      Summable.of_norm_bounded hsum.norm fun j ↦ by
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
    have htsum_eq : ∑' j : ℕ, lam j * φ j u * φ j v =
        (∑ j ∈ Finset.range m, lam j * φ j u * φ j v) +
          ∑' j : ℕ, if m ≤ j then lam j * φ j u * φ j v else 0 := by
      conv_lhs => rw [hterm]
      rw [Summable.tsum_add hsum1 hsum2]
      congr 1
      rw [tsum_eq_sum (s := Finset.range m) fun j hj ↦ by simp [Finset.mem_range.not.mp hj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
    linarith
  have hquad : Kxu ⬝ᵥ ((Λ + σ⁻¹ ^ 2 • (Kfuᵀ * Kfu))⁻¹ *ᵥ Kuy) =
      ∑ j : Fin m, ∑ l : Fin m, varCovMatrix lam σ φ m x j l * φ j.1 u * φ l.1 v := by
    rw [inv_spectral_inner lam σ φ m x hlam]
    have hKuy : Λinv *ᵥ Kuy = fun l : Fin m ↦ φ l.1 v := by
      ext l; simp only [Matrix.mulVec_diagonal, Λinv, Kuy]; field_simp [(hlam l).ne']
    have hKxu : Kxu ᵥ* Λinv = fun j : Fin m ↦ φ j.1 u := by
      ext j; simp only [Matrix.vecMul_diagonal, Λinv, Kxu]; field_simp [(hlam j).ne']
    calc Kxu ⬝ᵥ ((Λinv * varCovMatrix lam σ φ m x * Λinv) *ᵥ Kuy)
        = Kxu ⬝ᵥ (Λinv *ᵥ (varCovMatrix lam σ φ m x *ᵥ (Λinv *ᵥ Kuy))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (Kxu ᵥ* Λinv) ⬝ᵥ (varCovMatrix lam σ φ m x *ᵥ (Λinv *ᵥ Kuy)) :=
          Matrix.dotProduct_mulVec Kxu Λinv _
      _ = (fun j : Fin m ↦ φ j.1 u) ⬝ᵥ
            (varCovMatrix lam σ φ m x *ᵥ fun l : Fin m ↦ φ l.1 v) := by rw [hKxu, hKuy]
      _ = ∑ j : Fin m, ∑ l : Fin m, varCovMatrix lam σ φ m x j l * φ j.1 u * φ l.1 v := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [varPostCovKernel_def, hhead, hsplit, hquad, add_comm]

end SpectralSpecialization

end Papers.arxiv_2212_11031
