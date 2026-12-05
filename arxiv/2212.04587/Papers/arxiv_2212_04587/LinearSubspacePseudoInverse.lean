module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587, https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2212_04587.LinearComparisons
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Informed Subspaces, Least Squares, and Pseudoinverse MUD (`arXiv:2212.04587`)

Formalization of Section 4.5 (`\label{sec:high-dim-linear-example}`, ll. 1083, 1089–1091,
1101, 1158, 1172) of Michael Pilosov, Carlos del-Castillo-Negrete, Tian Yu Yen, Troy Butler,
and Clint Dawson, *Parameter Estimation with Maximal Updated Densities* (`arXiv:2212.04587`,
`main.tex`). All results in this module rely only on standard Lean
axioms.

## Main declarations

* **Covariance-pseudoinverse MUD definition and scaling**:
  - `Papers.arxiv_2212_04587.mudPointPseudo`, `Papers.arxiv_2212_04587.mudPointPseudo_def`,
    `Papers.arxiv_2212_04587.mudPointPseudo_apply`,
    `Papers.arxiv_2212_04587.continuous_mudPointPseudo`,
    `Papers.arxiv_2212_04587.measurable_mudPointPseudo`: rank-deficient pseudoinverse MUD point
    `λ_MUD^+ = λ₀ + Σ_init Aᵀ Σ_pred⁺ (y - b - A λ₀)`.
  - `Papers.arxiv_2212_04587.mudPointPseudo_smul_cov`: scale invariance under `α • Σ_init`
    (`0 < α`).
* **Informed affine subspace and solution-contour dimension**:
  - `Papers.arxiv_2212_04587.finrank_ker_toEuclideanLin_eq`: for `A : Matrix (Fin m) (Fin p) ℝ`
    with `A.rank = m`, `Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) = p - m`.
  - `Papers.arxiv_2212_04587.mudPoint_sub_mem_range`,
    `Papers.arxiv_2212_04587.mapPoint_sub_mem_range`,
    `Papers.arxiv_2212_04587.range_initCov_mul_transpose_eq_orthogonal_ker`,
    `Papers.arxiv_2212_04587.mudPointPseudo_unique_in_informed_affine`,
    `Papers.arxiv_2212_04587.mudPoint_unique_in_informed_affine`: characterization of the informed
    affine subspace `λ₀ + range (Σ_init Aᵀ) = λ₀ + (ker (A Σ_init))ᗮ` and uniqueness on the
    solution contour.
* **Isotropic least-squares equivalence and rank-deficient pseudoinverse MUD**:
  - `Papers.arxiv_2212_04587.mudPoint_isotropic_zero_eq`,
    `Papers.arxiv_2212_04587.mudPoint_isotropic_min_norm`: equivalence of zero-mean isotropic MUD
    (`λ₀ = 0`, `Σ_init = α I`) with the unique minimum-norm solution of `Q(λ) = y`.
  - `Papers.arxiv_2212_04587.mudPointPseudo_eq_mudPoint`,
    `Papers.arxiv_2212_04587.mudPointPseudo_sub_mem_range`,
    `Papers.arxiv_2212_04587.mudPointPseudo_is_least_squares`,
    `Papers.arxiv_2212_04587.mudPointPseudo_isotropic_zero_eq_moorePenrose`,
    `Papers.arxiv_2212_04587.mudPointPseudo_isotropic_eq_moorePenrose_add_proj`,
    `Papers.arxiv_2212_04587.mudPointPseudo_isotropic_closest_to_init`: agreement with `mudPoint`
    under full row rank, informed-subspace membership, general least-squares residual minimization,
    Moore–Penrose formula `A⁺ (y - b) + (λ₀ - A⁺ A λ₀)` for arbitrary `λ₀`, and unique
    `λ₀`-closest least-squares characterization.

## Source correspondence

* `main.tex`, Section 4.5:
  - Solution-contour dimension and informed affine subspace (ll. 1083, 1089–1091):
    `finrank_ker_toEuclideanLin_eq`, `mudPoint_sub_mem_range`, `mapPoint_sub_mem_range`,
    `range_initCov_mul_transpose_eq_orthogonal_ker`, `mudPointPseudo_unique_in_informed_affine`,
    `mudPoint_unique_in_informed_affine`.
  - Isotropic least-squares equivalence (l. 1158): `mudPoint_isotropic_zero_eq`,
    `mudPoint_isotropic_min_norm`, `mudPointPseudo_isotropic_zero_eq_moorePenrose`,
    `mudPointPseudo_isotropic_eq_moorePenrose_add_proj`, `mudPointPseudo_isotropic_closest_to_init`.
  - Rank-deficient covariance pseudoinverse MUD (ll. 1101, 1172): `mudPointPseudo`,
    `mudPointPseudo_smul_cov`, `mudPointPseudo_eq_mudPoint`, `mudPointPseudo_sub_mem_range`,
    `mudPointPseudo_is_least_squares`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open Filter MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

/-! ### 1. Pseudoinverse MUD Definition and Scaling -/

section Definitions

variable {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (lam₀ : EuclideanSpace ℝ (Fin p)) (S_init : Matrix (Fin p) (Fin p) ℝ)

/-- Rank-deficient pseudoinverse MUD point
`λ_MUD^+ = λ₀ + Σ_init Aᵀ Σ_pred⁺ (y - b - A λ₀)` (`\label{sec:high-dim-linear-example}`,
l. 1172). -/
def mudPointPseudo (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin p) :=
  lam₀ + (S_init * Aᵀ * (predCov A S_init).covariancePseudoInverse).toEuclideanLin
    (y - b - A.toEuclideanLin lam₀)

lemma mudPointPseudo_def : mudPointPseudo A b lam₀ S_init = fun y ↦
    lam₀ + (S_init * Aᵀ * (predCov A S_init).covariancePseudoInverse).toEuclideanLin
      (y - b - A.toEuclideanLin lam₀) := by rfl

@[simp, grind =] lemma mudPointPseudo_apply (y : EuclideanSpace ℝ (Fin m)) :
    mudPointPseudo A b lam₀ S_init y = lam₀ +
      (S_init * Aᵀ * (predCov A S_init).covariancePseudoInverse).toEuclideanLin
        (y - b - A.toEuclideanLin lam₀) := by rfl

@[fun_prop] lemma continuous_mudPointPseudo : Continuous (mudPointPseudo A b lam₀ S_init) :=
  continuous_const.add (((S_init * Aᵀ * (predCov A S_init).covariancePseudoInverse).toEuclideanLin
    |>.continuous_of_finiteDimensional).comp ((continuous_id.sub continuous_const).sub
      continuous_const))

@[fun_prop] lemma measurable_mudPointPseudo : Measurable (mudPointPseudo A b lam₀ S_init) :=
  (continuous_mudPointPseudo A b lam₀ S_init).measurable

end Definitions

/-! ### 2. Private Linear-Algebra Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₁ K₂ : Submodule ℝ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) (x : E) : K₁.starProjection x = K₂.starProjection x :=
  (Submodule.eq_starProjection_of_mem_orthogonal
    (h ▸ Submodule.starProjection_apply_mem K₁ x)
    (h ▸ Submodule.sub_starProjection_mem_orthogonal x)).symm

private lemma range_predCov_eq_range {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef) :
    LinearMap.range (predCov A S_init).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  apply le_antisymm
  · rw [predCov_def, Matrix.mul_assoc, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · rw [← Submodule.orthogonal_orthogonal (LinearMap.range A.toEuclideanLin),
      ← Submodule.orthogonal_orthogonal (LinearMap.range (predCov A S_init).toEuclideanLin)]
    refine Submodule.orthogonal_le fun u hu ↦ ?_
    have hu_self : ⟪u, (predCov A S_init).toEuclideanLin u⟫ = 0 := by
      rw [real_inner_comm]; exact hu _ ⟨u, rfl⟩
    have hquad : ⟪Aᵀ.toEuclideanLin u, S_init.toEuclideanLin (Aᵀ.toEuclideanLin u)⟫ = 0 := by
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Aᵀ S_init u
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial Aᵀ, Matrix.transpose_transpose,
        ← predCov_def A S_init, hu_self] at h1
    have hAt : Aᵀ.toEuclideanLin u = 0 := by
      set v := Aᵀ.toEuclideanLin u
      by_contra hne
      have hdot := hS_init.dotProduct_mulVec_pos
        (show v.ofLp ≠ 0 from fun h ↦ hne (WithLp.ofLp_injective _ h))
      have hpos : 0 < ⟪v, S_init.toEuclideanLin v⟫ := by
        simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, mul_comm] using hdot
      linarith
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial A, hAt, inner_zero_right]

private lemma toEuclideanLin_transpose_mul_self_pinv {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    (Aᵀ * (A * Aᵀ).covariancePseudoInverse).toEuclideanLin =
      A.toEuclideanLin.moorePenroseInverse := by
  have hC_psd : (A * Aᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.posSemidef_self_mul_conjTranspose A
  have hC_eq : predCov A (1 : Matrix (Fin p) (Fin p) ℝ) = A * Aᵀ := by
    rw [predCov_def, Matrix.mul_one]
  refine (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse A.toEuclideanLin).mp
    ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same]
    refine LinearMap.ext fun x ↦ ?_
    have hmul : A * (Aᵀ * (A * Aᵀ).covariancePseudoInverse) * A =
        ((A * Aᵀ) * (A * Aᵀ).covariancePseudoInverse) * A := by simp only [Matrix.mul_assoc]
    have hcomp : ((A * Aᵀ) * (A * Aᵀ).covariancePseudoInverse * A).toEuclideanLin =
        ((A * Aᵀ) * (A * Aᵀ).covariancePseudoInverse).toEuclideanLin.comp A.toEuclideanLin := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hproj_eq :
        ((A * Aᵀ) * (A * Aᵀ).covariancePseudoInverse).toEuclideanLin (A.toEuclideanLin x) =
          (LinearMap.range A.toEuclideanLin).starProjection (A.toEuclideanLin x) := by
      rw [Matrix.toEuclideanLin_mul_covariancePseudoInverse hC_psd]
      exact starProjection_congr
        (by rw [← hC_eq]; exact range_predCov_eq_range A Matrix.PosDef.one) (A.toEuclideanLin x)
    have hact : ((A * (Aᵀ * (A * Aᵀ).covariancePseudoInverse)) * A).toEuclideanLin x =
        A.toEuclideanLin x := by
      rw [hmul, hcomp, LinearMap.comp_apply, hproj_eq]
      exact Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self _ _)
    simpa [Matrix.mul_assoc] using hact
  · rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same]; congr 1
    calc Aᵀ * (A * Aᵀ).covariancePseudoInverse * (A * (Aᵀ * (A * Aᵀ).covariancePseudoInverse))
        = Aᵀ * ((A * Aᵀ).covariancePseudoInverse * (A * Aᵀ) *
            (A * Aᵀ).covariancePseudoInverse) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * (A * Aᵀ).covariancePseudoInverse := by
            rw [Matrix.covariancePseudoInverse_mul_self_mul]
  · rw [← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_mul_covariancePseudoInverse (A * Aᵀ))
  · rw [← Matrix.toLpLin_mul_same]
    refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.conjTranspose_eq_transpose_of_trivial Aᵀ, Matrix.transpose_transpose,
      (Matrix.posSemidef_covariancePseudoInverse (A * Aᵀ)).isHermitian.eq, Matrix.mul_assoc]

end Helpers

/-! ### 3. Scaling, Informed Subspaces, Least Squares, and Pseudoinverse MUD -/

section InformedSubspaceAndLeastSquares

/-- Scaling the initial covariance by `0 < α` leaves `mudPointPseudo` unchanged. -/
theorem mudPointPseudo_smul_cov {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    (S_init : Matrix (Fin p) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 < α) :
    mudPointPseudo A b lam₀ (α • S_init) y = mudPointPseudo A b lam₀ S_init y := by
  have hpred : predCov A (α • S_init) = α • predCov A S_init := by
    simp only [predCov_def, Matrix.mul_smul, Matrix.smul_mul]
  rw [mudPointPseudo_apply, mudPointPseudo_apply, hpred,
    Matrix.covariancePseudoInverse_smul _ hα.le, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

/-- When `A : Matrix (Fin m) (Fin p) ℝ` has full row rank `A.rank = m`, the kernel of
`A.toEuclideanLin` has dimension `p - m`, formalizing the `(p - m)`-dimensional solution contour
`Q⁻¹(y)` (`\label{sec:high-dim-linear-example}`, l. 1083). -/
theorem finrank_ker_toEuclideanLin_eq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) :
    Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) = p - m := by
  have h := A.toEuclideanLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin A, hA, finrank_euclideanSpace_fin] at h
  omega

/-- `mudPoint - λ₀` always lies in the data-informed subspace `range (Σ_init Aᵀ)`. -/
theorem mudPoint_sub_mem_range {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    (S_init : Matrix (Fin p) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    mudPoint A b lam₀ S_init y - lam₀ ∈ LinearMap.range (S_init * Aᵀ).toEuclideanLin := by
  rw [mudPoint_apply, add_sub_cancel_left, toEuclideanLin_mul_apply]
  exact LinearMap.mem_range_self _ _

/-- `mapPoint - λ₀` lies in the data-informed subspace `range (Σ_init Aᵀ)` whenever
`S_init.PosDef` and `S_obs.PosDef` (`\label{sec:high-dim-linear-example}`, ll. 1089–1091). -/
theorem mapPoint_sub_mem_range {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    mapPoint A b lam₀ S_init y S_obs - lam₀ ∈ LinearMap.range (S_init * Aᵀ).toEuclideanLin := by
  have hwood := (mapPoint_smul_cov_eq A b lam₀ hS_init y hS_obs zero_lt_one).1
  rw [one_smul, inv_one, one_smul] at hwood
  rw [hwood, add_sub_cancel_left, toEuclideanLin_mul_apply]
  exact LinearMap.mem_range_self _ _

/-- Orthogonal-nullspace characterization of the data-informed subspace
(`\label{sec:high-dim-linear-example}`, l. 1090): for symmetric positive-definite `Σ_init`,
`range (Σ_init Aᵀ) = (ker (A Σ_init))ᗮ`. -/
theorem range_initCov_mul_transpose_eq_orthogonal_ker {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef) :
    LinearMap.range (S_init * Aᵀ).toEuclideanLin =
      (LinearMap.ker (A * S_init).toEuclideanLin)ᗮ := by
  have hS_sym : S_initᵀ = S_init := by simpa using hS_init.isHermitian.eq
  have hadj : (A * S_init).toEuclideanLin.adjoint = (S_init * Aᵀ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hS_sym]
  rw [← hadj, LinearMap.orthogonal_ker]

/-- Uniqueness of the MUD point on the solution contour intersected with the informed affine
subspace `λ₀ + range (Σ_init Aᵀ)` (without requiring full row rank). -/
theorem mudPointPseudo_unique_in_informed_affine {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {lam : EuclideanSpace ℝ (Fin p)}
    (hqoi : qoiAffine A b lam = y)
    (hmem : lam - lam₀ ∈ LinearMap.range (S_init * Aᵀ).toEuclideanLin) :
    lam = mudPointPseudo A b lam₀ S_init y := by
  obtain ⟨u, hu⟩ := hmem
  have hr : y - b - A.toEuclideanLin lam₀ = (predCov A S_init).toEuclideanLin u := by
    rw [← hqoi, qoiAffine_apply,
      show A.toEuclideanLin lam + b - b - A.toEuclideanLin lam₀ =
        A.toEuclideanLin (lam - lam₀) by rw [map_sub]; abel,
      ← hu, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, predCov_def]
  have hpred_psd : (predCov A S_init).PosSemidef := by
    rw [predCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hS_init.posSemidef.mul_mul_conjTranspose_same A
  set C := predCov A S_init
  have hproj : (C.covariancePseudoInverse * C).toEuclideanLin u - u ∈
      (LinearMap.range C.toEuclideanLin)ᗮ := by
    rw [Matrix.toEuclideanLin_covariancePseudoInverse_mul hpred_psd, ContinuousLinearMap.coe_coe]
    simpa only [neg_sub] using neg_mem
      (Submodule.sub_starProjection_mem_orthogonal (K := LinearMap.range C.toEuclideanLin) u)
  rw [range_predCov_eq_range A hS_init] at hproj
  have hAt : Aᵀ.toEuclideanLin ((C.covariancePseudoInverse * C).toEuclideanLin u - u) = 0 := by
    have hmem_ker : (C.covariancePseudoInverse * C).toEuclideanLin u - u ∈
        LinearMap.ker A.toEuclideanLin.adjoint := by rwa [← LinearMap.orthogonal_range]
    rwa [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hmem_ker
  have hSA : (S_init * Aᵀ).toEuclideanLin ((C.covariancePseudoInverse * C).toEuclideanLin u) =
      (S_init * Aᵀ).toEuclideanLin u := by
    rw [← sub_eq_zero, ← map_sub, toEuclideanLin_mul_apply, hAt, map_zero]
  rw [mudPointPseudo_apply, hr, ← toEuclideanLin_mul_apply, Matrix.mul_assoc (S_init * Aᵀ),
    toEuclideanLin_mul_apply (S_init * Aᵀ), hSA, hu]; abel

/-- Uniqueness of `mudPoint` on the solution contour intersected with the informed affine
subspace `λ₀ + range (Σ_init Aᵀ)`. -/
theorem mudPoint_unique_in_informed_affine {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {lam : EuclideanSpace ℝ (Fin p)}
    (hqoi : qoiAffine A b lam = y)
    (hmem : lam - lam₀ ∈ LinearMap.range (S_init * Aᵀ).toEuclideanLin) :
    lam = mudPoint A b lam₀ S_init y := by
  rw [mudPointPseudo_unique_in_informed_affine A b lam₀ hS_init y hqoi hmem, mudPointPseudo_apply,
    Matrix.covariancePseudoInverse_of_posDef (posDef_predCov_of_rank_eq hA hS_init), mudPoint_apply]

/-- For zero initial mean `λ₀ = 0` and isotropic covariance `α • 1` (`α ≠ 0`), the MUD point
equals `(Aᵀ (A Aᵀ)⁻¹) (y - b)` (`\label{sec:high-dim-linear-example}`, l. 1158). -/
theorem mudPoint_isotropic_zero_eq {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : α ≠ 0) (y : EuclideanSpace ℝ (Fin m)) :
    mudPoint A b 0 (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y =
      (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin (y - b) := by
  rw [mudPoint_smul_cov A b 0 1 y hα, mudPoint_apply, predCov_def]
  simp only [Matrix.one_mul, Matrix.mul_one, map_zero, sub_zero, zero_add]

/-- When `A` has full row rank (`A.rank = m`), `mudPoint A b 0 (α • 1) y` (`α ≠ 0`) is the unique
minimum-norm solution to `Q(λ) = y` (`\label{sec:high-dim-linear-example}`, l. 1158). -/
theorem mudPoint_isotropic_min_norm {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : α ≠ 0) (y : EuclideanSpace ℝ (Fin m)) :
    ∀ lam : EuclideanSpace ℝ (Fin p), qoiAffine A b lam = y →
      ‖mudPoint A b 0 (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y‖ ≤ ‖lam‖ ∧
        (‖mudPoint A b 0 (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y‖ = ‖lam‖ ↔
          lam = mudPoint A b 0 (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y) := by
  let m_iso := mudPoint A b 0 (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y
  have hm_eq : m_iso = mudPoint A b 0 1 y := mudPoint_smul_cov A b 0 1 y hα
  have hqoi_m : qoiAffine A b m_iso = y :=
    hm_eq ▸ qoiAffine_mudPoint hA b 0 Matrix.PosDef.one y
  have hm_range : m_iso ∈ LinearMap.range Aᵀ.toEuclideanLin := by
    simpa only [sub_zero, Matrix.one_mul, hm_eq] using mudPoint_sub_mem_range A b 0 1 y
  intro lam hlam; obtain ⟨u, hu⟩ := hm_range
  have hker : A.toEuclideanLin (lam - m_iso) = 0 := by
    rw [map_sub,
      show A.toEuclideanLin lam = qoiAffine A b lam - b by simp only [qoiAffine_apply]; abel,
      show A.toEuclideanLin m_iso = qoiAffine A b m_iso - b by simp only [qoiAffine_apply]; abel,
      hlam, hqoi_m, sub_self]
  have horth : ⟪m_iso, lam - m_iso⟫ = 0 := by
    nth_rw 1 [← hu]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hker,
      inner_zero_right]
  have hpyth : ‖lam‖ ^ 2 = ‖m_iso‖ ^ 2 + ‖lam - m_iso‖ ^ 2 := by
    calc ‖lam‖ ^ 2 = ‖m_iso + (lam - m_iso)‖ ^ 2 := by rw [add_sub_cancel]
      _ = ‖m_iso‖ ^ 2 + ‖lam - m_iso‖ ^ 2 := by
          simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  refine ⟨(sq_le_sq₀ (norm_nonneg m_iso) (norm_nonneg lam)).mp
    (by linarith [sq_nonneg ‖lam - m_iso‖]), ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by rw [heq] at hpyth; linarith)))

/-- Under full row rank `A.rank = m` and `S_init.PosDef`, `mudPointPseudo` agrees with
`mudPoint` (`\label{sec:high-dim-linear-example}`, l. 1172). -/
theorem mudPointPseudo_eq_mudPoint {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) :
    mudPointPseudo A b lam₀ S_init y = mudPoint A b lam₀ S_init y := by
  have hpred := posDef_predCov_of_rank_eq hA hS_init
  rw [mudPointPseudo_apply, Matrix.covariancePseudoInverse_of_posDef hpred, mudPoint_apply]

/-- `mudPointPseudo - λ₀` always lies in the data-informed subspace `range (Σ_init Aᵀ)`. -/
theorem mudPointPseudo_sub_mem_range {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    (S_init : Matrix (Fin p) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    mudPointPseudo A b lam₀ S_init y - lam₀ ∈
      LinearMap.range (S_init * Aᵀ).toEuclideanLin := by
  rw [mudPointPseudo_apply, add_sub_cancel_left, toEuclideanLin_mul_apply]
  exact LinearMap.mem_range_self _ _

/-- For arbitrary (possibly rank-deficient) `A` and `S_init.PosDef`, `Q(mudPointPseudo) - y` is
orthogonal to `range A`, so `mudPointPseudo` is a least-squares minimizer of
`‖Q(λ) - y‖` (`\label{sec:high-dim-linear-example}`, l. 1172). -/
theorem mudPointPseudo_is_least_squares {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) :
    qoiAffine A b (mudPointPseudo A b lam₀ S_init y) - y ∈ (LinearMap.range A.toEuclideanLin)ᗮ ∧
      ∀ lam : EuclideanSpace ℝ (Fin p),
        ‖qoiAffine A b (mudPointPseudo A b lam₀ S_init y) - y‖ ≤ ‖qoiAffine A b lam - y‖ := by
  let C := predCov A S_init
  have hC_psd : C.PosSemidef := by
    rw [show C = A * S_init * Aᵀ from predCov_def A S_init,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hS_init.posSemidef.mul_mul_conjTranspose_same A
  let r := y - b - A.toEuclideanLin lam₀
  have hres : qoiAffine A b (mudPointPseudo A b lam₀ S_init y) - y =
      -(r - (LinearMap.range A.toEuclideanLin).starProjection r) := by
    rw [qoiAffine_apply, mudPointPseudo_apply, map_add, ← toEuclideanLin_mul_apply,
      show A * (S_init * Aᵀ * C.covariancePseudoInverse) = C * C.covariancePseudoInverse by
        simp only [C, predCov_def, Matrix.mul_assoc],
      Matrix.toEuclideanLin_mul_covariancePseudoInverse hC_psd]
    change A.toEuclideanLin lam₀ + (LinearMap.range C.toEuclideanLin).starProjection r + b - y =
      -(r - (LinearMap.range A.toEuclideanLin).starProjection r)
    rw [starProjection_congr (range_predCov_eq_range A hS_init) r]; dsimp only [r]; abel
  have horth : qoiAffine A b (mudPointPseudo A b lam₀ S_init y) - y ∈
      (LinearMap.range A.toEuclideanLin)ᗮ := by
    rw [hres]
    exact neg_mem (Submodule.sub_starProjection_mem_orthogonal
      (K := LinearMap.range A.toEuclideanLin) r)
  refine ⟨horth, fun lam ↦ ?_⟩
  let w := mudPointPseudo A b lam₀ S_init y
  have hinner : ⟪A.toEuclideanLin (lam - w), qoiAffine A b w - y⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth _ (LinearMap.mem_range_self _ (lam - w))
  have hpyth : ‖qoiAffine A b lam - y‖ ^ 2 =
      ‖A.toEuclideanLin (lam - w)‖ ^ 2 + ‖qoiAffine A b w - y‖ ^ 2 := by
    rw [show qoiAffine A b lam - y = A.toEuclideanLin (lam - w) + (qoiAffine A b w - y) by
      simp only [qoiAffine_apply, map_sub]; abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖A.toEuclideanLin (lam - w)‖])

/-- For arbitrary initial mean `λ₀` and isotropic covariance `α • 1` (`0 < α`), `mudPointPseudo`
equals `A⁺ (y - b) + (λ₀ - A⁺ (A λ₀))` (`\label{sec:high-dim-linear-example}`, l. 1158). -/
theorem mudPointPseudo_isotropic_eq_moorePenrose_add_proj {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {α : ℝ} (hα : 0 < α) (y : EuclideanSpace ℝ (Fin m)) :
    mudPointPseudo A b lam₀ (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y =
      A.toEuclideanLin.moorePenroseInverse (y - b) +
        (lam₀ - A.toEuclideanLin.moorePenroseInverse (A.toEuclideanLin lam₀)) := by
  rw [mudPointPseudo_smul_cov A b lam₀ 1 y hα, mudPointPseudo_apply, predCov_def,
    Matrix.one_mul, Matrix.mul_one, toEuclideanLin_transpose_mul_self_pinv A, map_sub]
  abel

/-- For zero initial mean `λ₀ = 0` and isotropic covariance `α • 1` (`0 < α`), `mudPointPseudo`
agrees with the Moore–Penrose pseudoinverse solution `A⁺ (y - b)`
(`\label{sec:high-dim-linear-example}`, ll. 1101, 1158, 1172). -/
theorem mudPointPseudo_isotropic_zero_eq_moorePenrose {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) (y : EuclideanSpace ℝ (Fin m)) :
    mudPointPseudo A b 0 (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y =
      A.toEuclideanLin.moorePenroseInverse (y - b) := by
  rw [mudPointPseudo_isotropic_eq_moorePenrose_add_proj A b 0 hα y, map_zero, map_zero,
    sub_zero, add_zero]

/-- For arbitrary (possibly rank-deficient) `A`, arbitrary `λ₀`, and isotropic covariance `α • 1`
(`0 < α`), `mudPointPseudo A b lam₀ (α • 1) y` is the unique least-squares minimizer closest to
`λ₀` (`\label{sec:high-dim-linear-example}`, l. 1158). -/
theorem mudPointPseudo_isotropic_closest_to_init {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {α : ℝ} (hα : 0 < α) (y : EuclideanSpace ℝ (Fin m)) :
    ∀ lam : EuclideanSpace ℝ (Fin p),
      (∀ lam' : EuclideanSpace ℝ (Fin p),
        ‖qoiAffine A b lam - y‖ ≤ ‖qoiAffine A b lam' - y‖) →
      ‖mudPointPseudo A b lam₀ (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y - lam₀‖ ≤
          ‖lam - lam₀‖ ∧
        (‖mudPointPseudo A b lam₀ (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y - lam₀‖ =
            ‖lam - lam₀‖ ↔
          lam = mudPointPseudo A b lam₀ (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y) := by
  let w := mudPointPseudo A b lam₀ (α • (1 : Matrix (Fin p) (Fin p) ℝ)) y
  have hS : (α • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := Matrix.PosDef.one.smul hα
  obtain ⟨horth_res, hmin_w⟩ := mudPointPseudo_is_least_squares A b lam₀ hS y
  have hw_range : w - lam₀ ∈ LinearMap.range Aᵀ.toEuclideanLin := by
    have hw_eq : w = mudPointPseudo A b lam₀ 1 y := mudPointPseudo_smul_cov A b lam₀ 1 y hα
    simpa only [hw_eq, Matrix.one_mul] using mudPointPseudo_sub_mem_range A b lam₀ 1 y
  intro lam hmin_lam
  obtain ⟨u, hu⟩ := hw_range
  have hnorm_res : ‖qoiAffine A b lam - y‖ = ‖qoiAffine A b w - y‖ :=
    le_antisymm (hmin_lam w) (hmin_w lam)
  have hinner_res : ⟪A.toEuclideanLin (lam - w), qoiAffine A b w - y⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth_res _ (LinearMap.mem_range_self _ (lam - w))
  have hpyth_res : ‖qoiAffine A b lam - y‖ ^ 2 =
      ‖A.toEuclideanLin (lam - w)‖ ^ 2 + ‖qoiAffine A b w - y‖ ^ 2 := by
    rw [show qoiAffine A b lam - y = A.toEuclideanLin (lam - w) + (qoiAffine A b w - y) by
      simp only [qoiAffine_apply, map_sub]; abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real hinner_res
  have hker : A.toEuclideanLin (lam - w) = 0 := by
    have hsq : ‖A.toEuclideanLin (lam - w)‖ ^ 2 = 0 := by
      rw [hnorm_res] at hpyth_res; linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have horth : ⟪w - lam₀, lam - w⟫ = 0 := by
    rw [← hu, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hker,
      inner_zero_right]
  have hpyth : ‖lam - lam₀‖ ^ 2 = ‖w - lam₀‖ ^ 2 + ‖lam - w‖ ^ 2 := by
    calc ‖lam - lam₀‖ ^ 2 = ‖(w - lam₀) + (lam - w)‖ ^ 2 := by
          rw [show lam - lam₀ = (w - lam₀) + (lam - w) by abel]
      _ = ‖w - lam₀‖ ^ 2 + ‖lam - w‖ ^ 2 := by
          simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖lam - w‖]), ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by rw [heq] at hpyth; linarith)))

end InformedSubspaceAndLeastSquares

end Papers.arxiv_2212_04587

end

end
