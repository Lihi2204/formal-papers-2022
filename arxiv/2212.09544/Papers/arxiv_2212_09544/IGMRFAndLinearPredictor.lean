module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2212_09544.Defs
public import Papers.arxiv_2212_09544.BetaTwoAndMellin
public import Papers.arxiv_2212_09544.GaussianQuadraticForms
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Intrinsic GMRFs, Prior Elicitation, and Linear Predictor Variance Decomposition

Formalizes Sections 2.2, 3.3, 3.4, and 3.5 of Gardini, Greco, and
Trivisano (`arXiv:2212.09544v1`), together with the concrete RW1, connected CAR / graph Laplacian,
and RW2 rank-deficiency properties referenced in Sections 3.3 and 5.

## Main declarations

* `sorbyeRue_normalize_expectation`: Sørbye–Rue scaling of a PSD covariance matrix `S` by
  `(n - 1) / ∑_k λ_k` normalizes `𝔼[V_ν | σ²] = σ²` identically.
* `igmrfUPos`, `igmrfUNull`, `igmrfLambdaPos`, `igmrfLambdaPosInv`, `igmrfPseudoinverse`:
  spectral blocks and Moore–Penrose pseudoinverse `K_ν⁻ = U_+ Λ_+⁻¹ U_+ᵀ` of a rank-deficient
  intrinsic GMRF precision matrix `K_ν`.
* `igmrf_orthogonal_decomp`, `igmrf_spectral_decomp`, `igmrf_eq_UPos_mulVec_of_constraint`:
  the trend/residual decomposition Eq. (17) and linear identifiability constraint
  `U_0ᵀ ν = 0`.
* `igmrf_constrained_samplingVariance_eq`, `igmrf_constrained_law_and_eigenvalues`,
  `igmrf_design_law_and_eigenvalues`, `igmrf_design_trace_pow_eq`,
  `igmrf_design_samplingVariance_of_null_constraint`, `igmrf_design_constrained_decomp`,
  `igmrf_design_constrained_decomp_iff_orth`, `igmrf_design_erratum_n_two`:
  constrained IGMRF sampling variance, law `U_+ ν_+ ~ 𝒩(0, σ² K_ν⁻)`, unconditional
  eigenvalue coincidence `eig(U_+ᵀ M U_+ Λ_+⁻¹) = eig(M K_ν⁻)` (both for `Z = I_n` and general
  design `Z`), sharp orthogonality condition for `U_{γ0}ᵀ Zᵀ (Z γ) = 0`, and counterexample
  for general unbalanced design matrices.
* `connected_lapMatrix_finrank_ker`, `rw1PrecisionMatrix_posSemidef_and_ker`,
  `rw2PrecisionMatrix_posSemidef_and_ker`: null-space characterizations and rank deficiencies
  `κ = 1` (connected CAR / RW1) and `κ = 2` (RW2).
* `dsd_default_half_t_and_existence`, `existsUnique_dsd_calibrated_scale`,
  `dsd_calibrated_scale_strictAnti`: Section 3.4 default `p = 1/2, q = 3/2` and monotonicity of
  the quantile-calibrated scale `b(π₀)`.
* `samplingVariance_linearPredictor_decomp`, `integral_samplingCovariance_eq_zero_of_indepFun`,
  `integral_samplingVariance_linearPredictor_eq_mul`: Section 3.5 variance-covariance
  decomposition `V_η = ∑_j V_{ν_j} + 2 ∑_{k < j} C_{ν_j, ν_k}` and prior expectation
  `𝔼[V_η] = (P + Q) 𝔼[𝒱]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Matrix MatrixOrder

private lemma euclideanSpace_ofLp_sum {κ ι : Type*} (s : Finset κ)
    (f : κ → EuclideanSpace ℝ ι) (r : ι) :
    (∑ i ∈ s, f i).ofLp r = ∑ i ∈ s, (f i).ofLp r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### 1. Positive Sørbye–Rue scaling normalization (`2_latent_gaussian_models.tex` §2.2) -/

section SorbyeRueScaling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive Sørbye–Rue scaling (Section 2.2, Section 3.1 L38–41): scaling a PSD covariance
matrix `S` by `c = (n - 1) / ∑_k λ_k` (where `λ = eig((CFC.sqrt S) M (CFC.sqrt S))` has
positive trace) yields a PSD matrix `c • S` with `𝔼[V_ν | σ²] = σ²` identically. -/
theorem sorbyeRue_normalize_expectation {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hcard : 2 ≤ Fintype.card ι) :
    let B := (CFC.sqrt S) * centeringMatrix ι * (CFC.sqrt S)
    let hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S isHermitian_centeringMatrix
    0 < ∑ k : ι, hB.eigenvalues k →
      let c := ((Fintype.card ι : ℝ) - 1) / ∑ k : ι, hB.eigenvalues k
      0 < c ∧ (c • S).PosSemidef ∧
        ∀ {σSq : ℝ}, 0 < σSq →
          ∫ x : EuclideanSpace ℝ ι, samplingVariance x.ofLp
              ∂ProbabilityTheory.multivariateGaussian 0 (σSq • (c • S)) = σSq := by
  intro B hB hsum c
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
  have hc : 0 < c := div_pos hn1 hsum
  refine ⟨hc, hS.smul hc.le, fun {σSq} hσ ↦ ?_⟩
  rw [← smul_assoc, smul_eq_mul,
    integral_samplingVariance_multivariateGaussian hS (mul_pos hσ hc)]
  dsimp only [c, B]
  field_simp [hn1.ne', hsum.ne']

end SorbyeRueScaling

/-! ### 2. Intrinsic GMRFs: spectral decomposition, pseudoinverse, and constraints (Section 3.3) -/

section IntrinsicGMRF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Index subtype of strictly positive eigenvalues of a symmetric matrix `K`. -/
abbrev igmrfPosIdx {K : Matrix ι ι ℝ} (hK : K.IsHermitian) : Type _ :=
  {i : ι // 0 < hK.eigenvalues i}

/-- Index subtype of zero eigenvalues of a symmetric matrix `K`. -/
abbrev igmrfNullIdx {K : Matrix ι ι ℝ} (hK : K.IsHermitian) : Type _ :=
  {i : ι // hK.eigenvalues i = 0}

/-- Matrix `U_+` whose columns are the orthonormal eigenvectors of `K` with positive eigenvalues
(Eq. (17)). -/
def igmrfUPos {K : Matrix ι ι ℝ} (hK : K.IsHermitian) : Matrix ι (igmrfPosIdx hK) ℝ :=
  fun r c ↦ (hK.eigenvectorBasis c.1).ofLp r

/-- Matrix `U_0` whose columns are the orthonormal eigenvectors of `K` with zero eigenvalues,
spanning the null space of `K` (Eq. (17)). -/
def igmrfUNull {K : Matrix ι ι ℝ} (hK : K.IsHermitian) : Matrix ι (igmrfNullIdx hK) ℝ :=
  fun r c ↦ (hK.eigenvectorBasis c.1).ofLp r

/-- Diagonal matrix `Λ_+` of strictly positive eigenvalues of `K`. -/
def igmrfLambdaPos {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    Matrix (igmrfPosIdx hK) (igmrfPosIdx hK) ℝ :=
  Matrix.diagonal fun i ↦ hK.eigenvalues i.1

/-- Inverse diagonal matrix `Λ_+⁻¹` of strictly positive eigenvalues of `K`. -/
def igmrfLambdaPosInv {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    Matrix (igmrfPosIdx hK) (igmrfPosIdx hK) ℝ :=
  Matrix.diagonal fun i ↦ (hK.eigenvalues i.1)⁻¹

/-- Moore–Penrose spectral pseudoinverse `K⁻ = U_+ Λ_+⁻¹ U_+ᵀ` of a symmetric PSD precision
matrix `K` (`3_Balanced_priors.tex` L225, L236). -/
def igmrfPseudoinverse {K : Matrix ι ι ℝ} (hK : K.IsHermitian) : Matrix ι ι ℝ :=
  igmrfUPos hK * igmrfLambdaPosInv hK * (igmrfUPos hK)ᵀ

private lemma inner_eigenvectorBasis_eq_sum {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (i j : ι) :
    ∑ r : ι, (hK.eigenvectorBasis i).ofLp r * (hK.eigenvectorBasis j).ofLp r =
      if i = j then 1 else 0 := by
  have h1 : ⟪hK.eigenvectorBasis i, hK.eigenvectorBasis j⟫ =
      ∑ r : ι, (hK.eigenvectorBasis i).ofLp r * (hK.eigenvectorBasis j).ofLp r := by
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← h1]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, hK.eigenvectorBasis.orthonormal.1 i, one_pow]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hK.eigenvectorBasis.orthonormal.2 hij]

/-- Columns of `U_+` are orthonormal: `U_+ᵀ * U_+ = 1`. -/
lemma igmrfUPos_transpose_mul_self {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (igmrfUPos hK)ᵀ * igmrfUPos hK = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, igmrfUPos, Matrix.one_apply,
    inner_eigenvectorBasis_eq_sum, Subtype.ext_iff]

/-- Columns of `U_0` are orthonormal: `U_0ᵀ * U_0 = 1`. -/
lemma igmrfUNull_transpose_mul_self {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (igmrfUNull hK)ᵀ * igmrfUNull hK = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, igmrfUNull, Matrix.one_apply,
    inner_eigenvectorBasis_eq_sum, Subtype.ext_iff]

/-- The null-space basis `U_0` and positive-eigenvalue basis `U_+` are mutually orthogonal:
`U_0ᵀ * U_+ = 0`. -/
lemma igmrfUNull_transpose_mul_igmrfUPos {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (igmrfUNull hK)ᵀ * igmrfUPos hK = 0 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, igmrfUNull, igmrfUPos, Matrix.zero_apply,
    inner_eigenvectorBasis_eq_sum]
  rw [ite_eq_right_iff]
  intro heq
  have h0 : hK.eigenvalues c₁.1 = 0 := c₁.2
  have hp : 0 < hK.eigenvalues c₂.1 := c₂.2
  rw [heq] at h0
  linarith

/-- Transpose orthogonality `U_+ᵀ * U_0 = 0`. -/
lemma igmrfUPos_transpose_mul_igmrfUNull {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (igmrfUPos hK)ᵀ * igmrfUNull hK = 0 := by
  rw [← Matrix.transpose_transpose (igmrfUNull hK), ← Matrix.transpose_mul,
    igmrfUNull_transpose_mul_igmrfUPos, Matrix.transpose_zero]

/-- Orthogonal trend/residual decomposition (Eq. (17)): every vector `ν` splits
uniquely into `U_0 (U_0ᵀ ν) + U_+ (U_+ᵀ ν)`. -/
theorem igmrf_orthogonal_decomp {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (ν : ι → ℝ) :
    ν = igmrfUNull hK.1 *ᵥ ((igmrfUNull hK.1)ᵀ *ᵥ ν) +
      igmrfUPos hK.1 *ᵥ ((igmrfUPos hK.1)ᵀ *ᵥ ν) := by
  let b := hK.1.eigenvectorBasis
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 ν
  have hsum := b.sum_repr x
  ext r
  have hr : ν r = ∑ i : ι, b.repr x i * (b i).ofLp r := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp r) hsum
    rw [euclideanSpace_ofLp_sum] at h1
    simpa [x] using h1.symm
  have hrepr (i : ι) : b.repr x i = ∑ s : ι, (b i).ofLp s * ν s := by
    rw [b.repr_apply_apply x i]
    simp [x, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hr]
  let P : ι → Prop := fun i ↦ 0 < hK.1.eigenvalues i
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P, add_comm]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    igmrfUNull, igmrfUPos]
  congr 1
  · refine Finset.sum_bij (t := (Finset.univ : Finset (igmrfNullIdx hK.1)))
      (fun i hi ↦ ⟨i, ?_⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Subtype.mk.inj hab)
      (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [P, c.2]⟩, rfl⟩)
      (fun i _ ↦ by dsimp only [b]; rw [hrepr i]; ring)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt] at hi
    exact le_antisymm hi (hK.eigenvalues_nonneg i)
  · refine Finset.sum_bij (t := (Finset.univ : Finset (igmrfPosIdx hK.1)))
      (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Subtype.mk.inj hab)
      (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
      (fun i _ ↦ by dsimp only [b]; rw [hrepr i]; ring)

/-- Spectral factorization `K = U_+ Λ_+ U_+ᵀ` of a symmetric PSD precision matrix `K`
(Eq. (17)). -/
theorem igmrf_spectral_decomp {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K = igmrfUPos hK.1 * igmrfLambdaPos hK.1 * (igmrfUPos hK.1)ᵀ := by
  let b := hK.1.eigenvectorBasis
  ext r s
  have hmulvec : K *ᵥ (Pi.single s 1) =
      (igmrfUPos hK.1 * igmrfLambdaPos hK.1 * (igmrfUPos hK.1)ᵀ) *ᵥ (Pi.single s 1) := by
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single s 1)
    have hsum := b.sum_repr x
    have hofLp : x.ofLp = ∑ i : ι, b.repr x i • (b i).ofLp := by
      ext q
      conv_lhs => rw [← hsum, euclideanSpace_ofLp_sum]
      simp
    have h1 : K *ᵥ x.ofLp = ∑ i : ι, b.repr x i • (hK.1.eigenvalues i • (b i).ofLp) := by
      rw [hofLp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hK.1.mulVec_eigenvectorBasis i]
    have hrepr (i : ι) : b.repr x i = (b i).ofLp s := by
      rw [b.repr_apply_apply x i]
      simp [x, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    ext q
    have hq := congrFun h1 q
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrepr] at hq
    rw [hq]
    let P : ι → Prop := fun i ↦ 0 < hK.1.eigenvalues i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬P i),
        (b i).ofLp s * (hK.1.eigenvalues i * (b i).ofLp q) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt] at hi
        simp [le_antisymm hi (hK.eigenvalues_nonneg i)]
    rw [hzero, add_zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      igmrfUPos, igmrfLambdaPos, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.single_apply, mul_one]
    refine Finset.sum_bij (t := (Finset.univ : Finset (igmrfPosIdx hK.1)))
      (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Subtype.mk.inj hab)
      (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
      (fun i _ ↦ by dsimp only [b]; ring)
  simpa [Matrix.mulVec_single] using congrFun hmulvec r

/-- `U_0` spans the kernel of `K`: `K * U_0 = 0`. -/
lemma igmrf_mul_UNull_eq_zero {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K * igmrfUNull hK.1 = 0 := by
  calc K * igmrfUNull hK.1
      = (igmrfUPos hK.1 * igmrfLambdaPos hK.1 * (igmrfUPos hK.1)ᵀ) * igmrfUNull hK.1 :=
        congrArg (· * igmrfUNull hK.1) (igmrf_spectral_decomp hK)
    _ = 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc,
          igmrfUPos_transpose_mul_igmrfUNull, Matrix.mul_zero, Matrix.mul_zero]

/-- Kernel characterization: `K *ᵥ ν = 0 ↔ (U_+ᵀ) *ᵥ ν = 0`. -/
theorem igmrf_mulVec_eq_zero_iff {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (ν : ι → ℝ) :
    K *ᵥ ν = 0 ↔ (igmrfUPos hK.1)ᵀ *ᵥ ν = 0 := by
  constructor
  · intro h0
    have h1 : (igmrfLambdaPosInv hK.1 * (igmrfUPos hK.1)ᵀ) *ᵥ (K *ᵥ ν) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rw [congrArg (· *ᵥ ν) (igmrf_spectral_decomp hK),
      Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (igmrfLambdaPosInv hK.1) (igmrfUPos hK.1)ᵀ (igmrfUPos hK.1),
      igmrfUPos_transpose_mul_self, Matrix.mul_one] at h1
    have hdiag : igmrfLambdaPosInv hK.1 * igmrfLambdaPos hK.1 = 1 := by
      ext c₁ c₂
      simp only [igmrfLambdaPosInv, igmrfLambdaPos, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hc : c₁ = c₂
      · subst hc; simp [inv_mul_cancel₀ c₁.2.ne']
      · simp [hc]
    rwa [hdiag, Matrix.one_mul] at h1
  · intro h0
    rw [congrArg (· *ᵥ ν) (igmrf_spectral_decomp hK),
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

/-- Identifiability under the linear constraint `U_0ᵀ *ᵥ ν = 0` (`3_Balanced_priors.tex` L219):
every constrained vector equals `U_+ *ᵥ ν_+` with `ν_+ = U_+ᵀ *ᵥ ν`, and conversely every
vector of the form `U_+ *ᵥ ν_+` satisfies `U_0ᵀ *ᵥ (U_+ *ᵥ ν_+) = 0`. -/
theorem igmrf_eq_UPos_mulVec_of_constraint {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {ν : ι → ℝ}
    (hcons : (igmrfUNull hK.1)ᵀ *ᵥ ν = 0) :
    ν = igmrfUPos hK.1 *ᵥ ((igmrfUPos hK.1)ᵀ *ᵥ ν) := by
  have hdec := igmrf_orthogonal_decomp hK ν
  rw [hcons, Matrix.mulVec_zero, zero_add] at hdec
  exact hdec

/-- The spectral pseudoinverse `K⁻ = U_+ Λ_+⁻¹ U_+ᵀ` is positive semidefinite and satisfies the
Moore–Penrose reflexive identities `K * K⁻ * K = K` and `K⁻ * K * K⁻ = K⁻`. -/
theorem igmrfPseudoinverse_posSemidef_and_moorePenrose {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    (igmrfPseudoinverse hK.1).PosSemidef ∧
      K * igmrfPseudoinverse hK.1 * K = K ∧
      igmrfPseudoinverse hK.1 * K * igmrfPseudoinverse hK.1 = igmrfPseudoinverse hK.1 := by
  have hΛinv_psd : (igmrfLambdaPosInv hK.1).PosSemidef := by
    rw [igmrfLambdaPosInv, Matrix.posSemidef_diagonal_iff]
    intro c
    exact inv_nonneg.mpr c.2.le
  have hpinv_psd : (igmrfPseudoinverse hK.1).PosSemidef := by
    simpa [igmrfPseudoinverse, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΛinv_psd.mul_mul_conjTranspose_same (igmrfUPos hK.1)
  have hdiag1 : igmrfLambdaPos hK.1 * igmrfLambdaPosInv hK.1 = 1 := by
    ext c₁ c₂
    simp only [igmrfLambdaPos, igmrfLambdaPosInv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hc : c₁ = c₂
    · subst hc; simp [mul_inv_cancel₀ c₁.2.ne']
    · simp [hc]
  have hdiag2 : igmrfLambdaPosInv hK.1 * igmrfLambdaPos hK.1 = 1 := by
    ext c₁ c₂
    simp only [igmrfLambdaPos, igmrfLambdaPosInv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hc : c₁ = c₂
    · subst hc; simp [inv_mul_cancel₀ c₁.2.ne']
    · simp [hc]
  have hspec := igmrf_spectral_decomp hK
  refine ⟨hpinv_psd, ?_, ?_⟩
  · calc K * igmrfPseudoinverse hK.1 * K
        = (igmrfUPos hK.1 * igmrfLambdaPos hK.1 * (igmrfUPos hK.1)ᵀ) *
            igmrfPseudoinverse hK.1 *
            (igmrfUPos hK.1 * igmrfLambdaPos hK.1 * (igmrfUPos hK.1)ᵀ) :=
          congrArg (fun M ↦ M * igmrfPseudoinverse hK.1 * M) hspec
      _ = igmrfUPos hK.1 * (igmrfLambdaPos hK.1 *
            ((igmrfUPos hK.1)ᵀ * igmrfUPos hK.1) * igmrfLambdaPosInv hK.1) *
            ((igmrfUPos hK.1)ᵀ * igmrfUPos hK.1) * igmrfLambdaPos hK.1 * (igmrfUPos hK.1)ᵀ := by
          simp only [igmrfPseudoinverse, Matrix.mul_assoc]
      _ = igmrfUPos hK.1 * igmrfLambdaPos hK.1 * (igmrfUPos hK.1)ᵀ := by
          rw [igmrfUPos_transpose_mul_self, Matrix.mul_one, Matrix.mul_one, hdiag1,
            Matrix.mul_one]
      _ = K := hspec.symm
  · calc igmrfPseudoinverse hK.1 * K * igmrfPseudoinverse hK.1
        = igmrfPseudoinverse hK.1 *
            (igmrfUPos hK.1 * igmrfLambdaPos hK.1 * (igmrfUPos hK.1)ᵀ) *
            igmrfPseudoinverse hK.1 :=
          congrArg (fun M ↦ igmrfPseudoinverse hK.1 * M * igmrfPseudoinverse hK.1) hspec
      _ = igmrfUPos hK.1 * (igmrfLambdaPosInv hK.1 *
            ((igmrfUPos hK.1)ᵀ * igmrfUPos hK.1) * igmrfLambdaPos hK.1) *
            ((igmrfUPos hK.1)ᵀ * igmrfUPos hK.1) * igmrfLambdaPosInv hK.1 * (igmrfUPos hK.1)ᵀ := by
          simp only [igmrfPseudoinverse, Matrix.mul_assoc]
      _ = igmrfUPos hK.1 * igmrfLambdaPosInv hK.1 * (igmrfUPos hK.1)ᵀ := by
          rw [igmrfUPos_transpose_mul_self, Matrix.mul_one, Matrix.mul_one, hdiag2,
            Matrix.mul_one]
      _ = igmrfPseudoinverse hK.1 := rfl

/-- Constrained IGMRF sampling variance (`3_Balanced_priors.tex` L223): when `U_0ᵀ *ᵥ ν = 0`,
`V_{ν | U_0ᵀ ν = 0} = ν_+ᵀ (U_+ᵀ M U_+) ν_+ / (n - 1)` where `ν_+ = U_+ᵀ *ᵥ ν`. -/
theorem igmrf_constrained_samplingVariance_eq {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {ν : EuclideanSpace ℝ ι} (hcons : (igmrfUNull hK.1)ᵀ *ᵥ ν.ofLp = 0) :
    let νPos : EuclideanSpace ℝ (igmrfPosIdx hK.1) := WithLp.toLp 2 ((igmrfUPos hK.1)ᵀ *ᵥ ν.ofLp)
    samplingVariance ν.ofLp =
      ⟪νPos, ((igmrfUPos hK.1)ᵀ * centeringMatrix ι * igmrfUPos hK.1).toEuclideanLin νPos⟫ /
        ((Fintype.card ι : ℝ) - 1) := by
  intro νPos
  have hν : ν = (igmrfUPos hK.1).toEuclideanLin νPos := by
    ext r
    exact congrFun (igmrf_eq_UPos_mulVec_of_constraint hK hcons) r
  rw [hν, samplingVariance_mulVec_eq]

/-- Law and nonzero eigenvalue equivalence for a constrained IGMRF (`3_Balanced_priors.tex`
L217, L225): if `ν_+ | σ² ~ 𝒩(0, σ² Λ_+⁻¹)`, then `U_+ ν_+ ~ 𝒩(0, σ² K⁻)` and the nonzero
eigenvalues of `(U_+ Λ_+^{-1/2})ᵀ M (U_+ Λ_+^{-1/2})` coincide with those of
`CFC.sqrt K⁻ * M * CFC.sqrt K⁻`. -/
theorem igmrf_constrained_law_and_eigenvalues {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    let L : Matrix (igmrfPosIdx hK.1) ι ℝ :=
      CFC.sqrt (igmrfLambdaPosInv hK.1) * (igmrfUPos hK.1)ᵀ
    (ProbabilityTheory.multivariateGaussian 0 (σSq • igmrfLambdaPosInv hK.1)).map
        (igmrfUPos hK.1).toEuclideanLin =
      ProbabilityTheory.multivariateGaussian 0 (σSq • igmrfPseudoinverse hK.1) ∧
    (Finset.univ.val.map
        (Matrix.isHermitian_mul_mul_conjTranspose L isHermitian_centeringMatrix).eigenvalues).filter
        (· ≠ 0) =
      (Finset.univ.val.map
        (Matrix.isHermitian_sqrt_mul_mul_sqrt
          (igmrfPseudoinverse hK.1) isHermitian_centeringMatrix).eigenvalues).filter (· ≠ 0) := by
  intro L
  have hΛinv_psd : (igmrfLambdaPosInv hK.1).PosSemidef := by
    rw [igmrfLambdaPosInv, Matrix.posSemidef_diagonal_iff]
    intro c
    exact inv_nonneg.mpr c.2.le
  have hsqrt_symm : (CFC.sqrt (igmrfLambdaPosInv hK.1))ᵀ = CFC.sqrt (igmrfLambdaPosInv hK.1) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq]
  let L₁ : Matrix (igmrfPosIdx hK.1) (igmrfPosIdx hK.1) ℝ :=
    √σSq • CFC.sqrt (igmrfLambdaPosInv hK.1)
  let L₂ : Matrix (igmrfPosIdx hK.1) ι ℝ := L₁ * (igmrfUPos hK.1)ᵀ
  have hL₁ : L₁ᵀ * L₁ = σSq • igmrfLambdaPosInv hK.1 := by
    dsimp only [L₁]
    rw [Matrix.transpose_smul, hsqrt_symm, smul_mul_smul_comm, ← sq, Real.sq_sqrt hσ.le,
      CFC.sqrt_mul_sqrt_self _ hΛinv_psd.nonneg]
  have hL₂ : L₂ᵀ * L₂ = σSq • igmrfPseudoinverse hK.1 := by
    ext r c
    simp only [L₂, igmrfPseudoinverse, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hL₁_ba : ∑ k : igmrfPosIdx hK.1, L₁ k b * L₁ k a =
        σSq * igmrfLambdaPosInv hK.1 b a := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using
        congrFun (congrFun hL₁ b) a
    have hΛinv_symm : igmrfLambdaPosInv hK.1 a b = igmrfLambdaPosInv hK.1 b a := by
      simp only [igmrfLambdaPosInv, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; rfl
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    calc
      ∑ k : igmrfPosIdx hK.1, L₁ k a * igmrfUPos hK.1 r a * (L₁ k b * igmrfUPos hK.1 c b) =
        igmrfUPos hK.1 r a * (∑ k : igmrfPosIdx hK.1, L₁ k b * L₁ k a) * igmrfUPos hK.1 c b := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = σSq * (igmrfUPos hK.1 r a * igmrfLambdaPosInv hK.1 a b * igmrfUPos hK.1 c b) := by
          rw [hL₁_ba, ← hΛinv_symm]; ring
  have hLTL : Lᵀ * L = igmrfPseudoinverse hK.1 := by
    simp only [L, igmrfPseudoinverse, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt _)ᵀ, hsqrt_symm,
      CFC.sqrt_mul_sqrt_self _ hΛinv_psd.nonneg]
  refine ⟨?_, ?_⟩
  · rw [← hL₁, ← hL₂, multivariateGaussian_zero_eq_map_transpose L₁,
      multivariateGaussian_zero_eq_map_transpose L₂]
    have hL₁_meas : Measurable (L₁ᵀ.toEuclideanLin :
        EuclideanSpace ℝ (igmrfPosIdx hK.1) → EuclideanSpace ℝ (igmrfPosIdx hK.1)) :=
      L₁ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
    have hU_meas : Measurable ((igmrfUPos hK.1).toEuclideanLin :
        EuclideanSpace ℝ (igmrfPosIdx hK.1) → EuclideanSpace ℝ ι) :=
      (igmrfUPos hK.1).toEuclideanLin.continuous_of_finiteDimensional.measurable
    rw [Measure.map_map hU_meas hL₁_meas]
    congr 1
    ext x r
    simp [L₂, Matrix.transpose_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec]
  · have hfilt := filter_map_eigenvalues_sandwich_eq_sqrt L posSemidef_centeringMatrix
    simpa [hLTL] using hfilt

private lemma trace_mul_pow_comm_local {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (V : Matrix n m ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((U * V) ^ k).trace = ((V * U) ^ k).trace := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.trace_mul_comm]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      calc V * (U * V) ^ (k + 1) * U
          = (V * (U * V) ^ k * U) * (V * U) := by
            rw [pow_succ]; simp only [Matrix.mul_assoc]
        _ = (V * U) ^ (k + 1) * (V * U) := by rw [ih (by omega)]
        _ = (V * U) ^ (k + 1 + 1) := (pow_succ _ _).symm

/-- Unconditional design-matrix law and eigenvalue equivalence (`3_Balanced_priors.tex`
L227–236): for `ν = Z γ` with `K_γ.PosSemidef` and `γ_+ | σ² ~ 𝒩(0, σ² Λ_{γ+}⁻¹)`, the
projected random effect `(Z U_{γ+}) γ_+` has law `𝒩(0, σ² Z K_γ⁻ Zᵀ)`, and the nonzero
eigenvalues of `(Z U_{γ+} Λ_{γ+}^{-1/2})ᵀ M (Z U_{γ+} Λ_{γ+}^{-1/2})` coincide with those of
`CFC.sqrt (Z K_γ⁻ Zᵀ) * M * CFC.sqrt (Z K_γ⁻ Zᵀ)` unconditionally for every design matrix `Z`
(without requiring `Z` to be balanced or injective on `ker K_γ`). -/
theorem igmrf_design_law_and_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix ι m ℝ) {Kγ : Matrix m m ℝ} (hKγ : Kγ.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    let L : Matrix (igmrfPosIdx hKγ.1) ι ℝ :=
      CFC.sqrt (igmrfLambdaPosInv hKγ.1) * (igmrfUPos hKγ.1)ᵀ * Zᵀ
    (ProbabilityTheory.multivariateGaussian 0 (σSq • igmrfLambdaPosInv hKγ.1)).map
        (Z * igmrfUPos hKγ.1).toEuclideanLin =
      ProbabilityTheory.multivariateGaussian 0 (σSq • (Z * igmrfPseudoinverse hKγ.1 * Zᵀ)) ∧
    (Finset.univ.val.map
        (Matrix.isHermitian_mul_mul_conjTranspose L isHermitian_centeringMatrix).eigenvalues).filter
        (· ≠ 0) =
      (Finset.univ.val.map
        (Matrix.isHermitian_sqrt_mul_mul_sqrt
          (Z * igmrfPseudoinverse hKγ.1 * Zᵀ) isHermitian_centeringMatrix).eigenvalues).filter
        (· ≠ 0) := by
  intro L
  have hΛinv_psd : (igmrfLambdaPosInv hKγ.1).PosSemidef := by
    rw [igmrfLambdaPosInv, Matrix.posSemidef_diagonal_iff]
    intro c
    exact inv_nonneg.mpr c.2.le
  have hsqrt_symm :
      (CFC.sqrt (igmrfLambdaPosInv hKγ.1))ᵀ = CFC.sqrt (igmrfLambdaPosInv hKγ.1) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq]
  have hLTL : Lᵀ * L = Z * igmrfPseudoinverse hKγ.1 * Zᵀ := by
    simp only [L, igmrfPseudoinverse, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt _)ᵀ, hsqrt_symm,
      CFC.sqrt_mul_sqrt_self _ hΛinv_psd.nonneg]
  let L₁ : Matrix (igmrfPosIdx hKγ.1) (igmrfPosIdx hKγ.1) ℝ :=
    √σSq • CFC.sqrt (igmrfLambdaPosInv hKγ.1)
  let L₂ : Matrix (igmrfPosIdx hKγ.1) ι ℝ := √σSq • L
  have hL₁ : L₁ᵀ * L₁ = σSq • igmrfLambdaPosInv hKγ.1 := by
    dsimp only [L₁]
    rw [Matrix.transpose_smul, hsqrt_symm, smul_mul_smul_comm, ← sq, Real.sq_sqrt hσ.le,
      CFC.sqrt_mul_sqrt_self _ hΛinv_psd.nonneg]
  have hL₂ : L₂ᵀ * L₂ = σSq • (Z * igmrfPseudoinverse hKγ.1 * Zᵀ) := by
    dsimp only [L₂]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      Real.sq_sqrt hσ.le, hLTL]
  refine ⟨?_, ?_⟩
  · rw [← hL₁, ← hL₂, multivariateGaussian_zero_eq_map_transpose L₁,
      multivariateGaussian_zero_eq_map_transpose L₂]
    have hL₁_meas : Measurable (L₁ᵀ.toEuclideanLin :
        EuclideanSpace ℝ (igmrfPosIdx hKγ.1) → EuclideanSpace ℝ (igmrfPosIdx hKγ.1)) :=
      L₁ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
    have hZU_meas : Measurable ((Z * igmrfUPos hKγ.1).toEuclideanLin :
        EuclideanSpace ℝ (igmrfPosIdx hKγ.1) → EuclideanSpace ℝ ι) :=
      (Z * igmrfUPos hKγ.1).toEuclideanLin.continuous_of_finiteDimensional.measurable
    rw [Measure.map_map hZU_meas hL₁_meas]
    congr 1
    ext x r
    simp [L₂, L₁, L, Matrix.transpose_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec]
  · have hfilt := filter_map_eigenvalues_sandwich_eq_sqrt L posSemidef_centeringMatrix
    simpa [hLTL] using hfilt

/-- Unconditional trace-power coincidence (`3_Balanced_priors.tex` L236): for every design
matrix `Z`, PSD precision `K_γ`, and `k ≥ 1`,
`tr((L M Lᵀ)^k) = tr((Zᵀ M Z K_γ⁻)^k)` where `L = √(Λ_{γ+}⁻¹) U_{γ+}ᵀ Zᵀ`. -/
theorem igmrf_design_trace_pow_eq {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix ι m ℝ) {Kγ : Matrix m m ℝ} (hKγ : Kγ.PosSemidef)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : Matrix (igmrfPosIdx hKγ.1) ι ℝ :=
      CFC.sqrt (igmrfLambdaPosInv hKγ.1) * (igmrfUPos hKγ.1)ᵀ * Zᵀ
    ((L * centeringMatrix ι * Lᵀ) ^ k).trace =
      ((Zᵀ * centeringMatrix ι * Z * igmrfPseudoinverse hKγ.1) ^ k).trace := by
  intro L
  have hΛinv_psd : (igmrfLambdaPosInv hKγ.1).PosSemidef := by
    rw [igmrfLambdaPosInv, Matrix.posSemidef_diagonal_iff]
    intro c
    exact inv_nonneg.mpr c.2.le
  have hsqrt_symm :
      (CFC.sqrt (igmrfLambdaPosInv hKγ.1))ᵀ = CFC.sqrt (igmrfLambdaPosInv hKγ.1) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq]
  let A : Matrix (igmrfPosIdx hKγ.1) m ℝ :=
    CFC.sqrt (igmrfLambdaPosInv hKγ.1) * (igmrfUPos hKγ.1)ᵀ
  let B : Matrix m (igmrfPosIdx hKγ.1) ℝ :=
    Zᵀ * centeringMatrix ι * Z * igmrfUPos hKγ.1 * CFC.sqrt (igmrfLambdaPosInv hKγ.1)
  have hAB : A * B = L * centeringMatrix ι * Lᵀ := by
    simp only [A, B, L, Matrix.transpose_mul, Matrix.transpose_transpose, hsqrt_symm,
      Matrix.mul_assoc]
  have hBA : B * A = Zᵀ * centeringMatrix ι * Z * igmrfPseudoinverse hKγ.1 := by
    simp only [A, B, igmrfPseudoinverse, Matrix.mul_assoc]
    congr 4
    rw [← Matrix.mul_assoc (CFC.sqrt _), CFC.sqrt_mul_sqrt_self _ hΛinv_psd.nonneg]
  rw [← hAB, ← hBA]
  exact trace_mul_pow_comm_local A B hk

/-- Unconditional sampling variance under the direct null-space constraint `U_{γ0}ᵀ γ = 0`
(`3_Balanced_priors.tex` L227–235): for every design matrix `Z` and every `γ` satisfying
`U_{γ0}ᵀ γ = 0` (which holds a.s. under `γ | σ² ~ 𝒩_m(0, σ² K_γ⁻)`), we have
`Z γ = (Z U_{γ+}) γ_+` and `V_{Z γ} = γ_+ᵀ (U_{γ+}ᵀ Zᵀ M Z U_{γ+}) γ_+ / (n - 1)`. -/
theorem igmrf_design_samplingVariance_of_null_constraint {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix ι m ℝ) {Kγ : Matrix m m ℝ} (hKγ : Kγ.PosSemidef)
    {γ : m → ℝ} (hcons : (igmrfUNull hKγ.1)ᵀ *ᵥ γ = 0) :
    let γPos : EuclideanSpace ℝ (igmrfPosIdx hKγ.1) :=
      WithLp.toLp 2 ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)
    Z *ᵥ γ = (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) ∧
      samplingVariance (Z *ᵥ γ) =
        ⟪γPos, ((Z * igmrfUPos hKγ.1)ᵀ * centeringMatrix ι *
            (Z * igmrfUPos hKγ.1)).toEuclideanLin γPos⟫ /
          ((Fintype.card ι : ℝ) - 1) := by
  intro γPos
  have hZ : Z *ᵥ γ = (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) := by
    calc Z *ᵥ γ = Z *ᵥ (igmrfUPos hKγ.1 *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)) :=
          congrArg (Z *ᵥ ·) (igmrf_eq_UPos_mulVec_of_constraint hKγ hcons)
      _ = (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) :=
          Matrix.mulVec_mulVec _ _ _
  refine ⟨hZ, ?_⟩
  have hZ' : Z *ᵥ γ = ((Z * igmrfUPos hKγ.1).toEuclideanLin γPos).ofLp := hZ
  rw [hZ', samplingVariance_mulVec_eq]

/-- Design-matrix extension for constrained IGMRFs (`3_Balanced_priors.tex` L230–236; see
`README.md#formalization-notes` item 4): when `Zᵀ Z` preserves orthogonality between `ker(K_γ)`
and `range(K_γ)` (`horth : U_{γ0}ᵀ Zᵀ Z U_{γ+} = 0`), the linear constraint
`U_{γ0}ᵀ Zᵀ (Z γ) = 0` forces `Z γ = (Z U_{γ+}) γ_+` and hence
`V_{Z γ} = γ_+ᵀ (U_{γ+}ᵀ Zᵀ M Z U_{γ+}) γ_+ / (n - 1)`, without requiring `Z` to be injective
on `ker(K_γ)`. Note that `horth` is sharp (`igmrf_design_constrained_decomp_iff_orth` and
`igmrf_design_erratum_n_two`), while the eigenvalue coincidence and `𝒩(0, σ² Z K_γ⁻ Zᵀ)` law
hold unconditionally for every `Z` (`igmrf_design_law_and_eigenvalues`). -/
theorem igmrf_design_constrained_decomp {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix ι m ℝ) {Kγ : Matrix m m ℝ} (hKγ : Kγ.PosSemidef)
    (horth : ∀ u : igmrfPosIdx hKγ.1 → ℝ,
      (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ (igmrfUPos hKγ.1 *ᵥ u))) = 0)
    {γ : m → ℝ} (hcons : (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ γ)) = 0) :
    let γPos : EuclideanSpace ℝ (igmrfPosIdx hKγ.1) :=
      WithLp.toLp 2 ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)
    Z *ᵥ γ = (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) ∧
      samplingVariance (Z *ᵥ γ) =
        ⟪γPos, ((Z * igmrfUPos hKγ.1)ᵀ * centeringMatrix ι *
            (Z * igmrfUPos hKγ.1)).toEuclideanLin γPos⟫ /
          ((Fintype.card ι : ℝ) - 1) := by
  intro γPos
  have hdec := igmrf_orthogonal_decomp hKγ γ
  have hcons0 : (igmrfUNull hKγ.1)ᵀ *ᵥ
      (Zᵀ *ᵥ (Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ)))) = 0 := by
    have h1 := congrArg (fun v ↦ (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ v))) hdec
    simp only [Matrix.mulVec_add, horth, add_zero] at h1
    exact h1.symm.trans hcons
  have hdot : (Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ))) ⬝ᵥ
      (Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ))) = 0 := by
    have h0 : ((igmrfUNull hKγ.1)ᵀ *ᵥ
        (Zᵀ *ᵥ (Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ))))) ⬝ᵥ
        ((igmrfUNull hKγ.1)ᵀ *ᵥ γ) = 0 := by
      rw [hcons0, zero_dotProduct]
    rwa [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec] at h0
  have hvec0 : Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ)) = 0 := by
    simp only [dotProduct, ← sq] at hdot
    ext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hdot
      x (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hx
  have hZ : Z *ᵥ γ = (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) := by
    calc Z *ᵥ γ = Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ) +
            igmrfUPos hKγ.1 *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)) :=
          congrArg (Z *ᵥ ·) hdec
      _ = Z *ᵥ (igmrfUPos hKγ.1 *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)) := by
          rw [Matrix.mulVec_add, hvec0, zero_add]
      _ = (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) :=
          Matrix.mulVec_mulVec _ _ _
  refine ⟨hZ, ?_⟩
  have hZ' : Z *ᵥ γ = ((Z * igmrfUPos hKγ.1).toEuclideanLin γPos).ofLp := hZ
  rw [hZ', samplingVariance_mulVec_eq]

omit [DecidableEq ι] in
/-- When `Z` is additionally injective on `ker(K_γ)` (`hinj`), `U_{γ0}ᵀ Zᵀ (Z γ) = 0` also
identifies the null-space coefficients `U_{γ0}ᵀ γ = 0`. -/
theorem igmrf_design_null_eq_zero_of_inj_orth {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix ι m ℝ) {Kγ : Matrix m m ℝ} (hKγ : Kγ.PosSemidef)
    (hinj : ∀ u : igmrfNullIdx hKγ.1 → ℝ, Z *ᵥ (igmrfUNull hKγ.1 *ᵥ u) = 0 → u = 0)
    (horth : ∀ u : igmrfPosIdx hKγ.1 → ℝ,
      (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ (igmrfUPos hKγ.1 *ᵥ u))) = 0)
    {γ : m → ℝ} (hcons : (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ γ)) = 0) :
    (igmrfUNull hKγ.1)ᵀ *ᵥ γ = 0 := by
  have hdec := igmrf_orthogonal_decomp hKγ γ
  have hcons0 : (igmrfUNull hKγ.1)ᵀ *ᵥ
      (Zᵀ *ᵥ (Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ)))) = 0 := by
    have h1 := congrArg (fun v ↦ (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ v))) hdec
    simp only [Matrix.mulVec_add, horth, add_zero] at h1
    exact h1.symm.trans hcons
  have hdot : (Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ))) ⬝ᵥ
      (Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ))) = 0 := by
    have h0 : ((igmrfUNull hKγ.1)ᵀ *ᵥ
        (Zᵀ *ᵥ (Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ))))) ⬝ᵥ
        ((igmrfUNull hKγ.1)ᵀ *ᵥ γ) = 0 := by
      rw [hcons0, zero_dotProduct]
    rwa [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec] at h0
  have hvec0 : Z *ᵥ (igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ)) = 0 := by
    simp only [dotProduct, ← sq] at hdot
    ext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hdot
      x (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hx
  exact hinj _ hvec0

omit [DecidableEq ι] in
/-- Sharpness of `horth` (`README.md#formalization-notes` item 4): the literal implication
`U_{γ0}ᵀ Zᵀ (Z γ) = 0 → Z γ = (Z U_{γ+}) (U_{γ+}ᵀ γ)` holds for all `γ` if and only if
`U_{γ0}ᵀ Zᵀ Z U_{γ+} = 0`. -/
theorem igmrf_design_constrained_decomp_iff_orth {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix ι m ℝ) {Kγ : Matrix m m ℝ} (hKγ : Kγ.PosSemidef) :
    (∀ γ : m → ℝ, (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ γ)) = 0 →
      Z *ᵥ γ = (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)) ↔
    (∀ u : igmrfPosIdx hKγ.1 → ℝ,
      (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ (igmrfUPos hKγ.1 *ᵥ u))) = 0) := by
  classical
  refine ⟨fun himp u ↦ ?_, fun horth γ hcons ↦
    (igmrf_design_constrained_decomp Z hKγ horth hcons).1⟩
  let A : Matrix ι (igmrfNullIdx hKγ.1) ℝ := Z * igmrfUNull hKγ.1
  let v : ι → ℝ := Z *ᵥ (igmrfUPos hKγ.1 *ᵥ u)
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range A.toEuclideanLin
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (-v)
  let p : EuclideanSpace ℝ ι := W.starProjection y
  have hp_mem : p ∈ W := Submodule.starProjection_apply_mem W y
  obtain ⟨x, hx⟩ := hp_mem
  let γ : m → ℝ := igmrfUNull hKγ.1 *ᵥ x.ofLp + igmrfUPos hKγ.1 *ᵥ u
  have hγ_pos : (igmrfUPos hKγ.1)ᵀ *ᵥ γ = u := by
    simp only [γ, Matrix.mulVec_add, Matrix.mulVec_mulVec, igmrfUPos_transpose_mul_igmrfUNull,
      igmrfUPos_transpose_mul_self, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  have hZγ : Z *ᵥ γ = A *ᵥ x.ofLp + v := by
    simp only [γ, A, v, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hAT : Aᵀ *ᵥ (A *ᵥ x.ofLp + v) = 0 := by
    ext j
    let ej : EuclideanSpace ℝ (igmrfNullIdx hKγ.1) := WithLp.toLp 2 (Pi.single j 1)
    have hproj : ⟪y - p, A.toEuclideanLin ej⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero y _ (LinearMap.mem_range_self A.toEuclideanLin ej)
    have hpx : p.ofLp = A *ᵥ x.ofLp := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx.symm
    have hej : (A.toEuclideanLin ej).ofLp = fun i ↦ A i j := by
      ext i
      simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
    have hinner : ⟪y - p, A.toEuclideanLin ej⟫ = -(Aᵀ *ᵥ (A *ᵥ x.ofLp + v)) j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, y, hpx,
        Pi.neg_apply, hej, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hneg : -(Aᵀ *ᵥ (A *ᵥ x.ofLp + v)) j = 0 := hinner.symm.trans hproj
    simpa using hneg
  have hcons : (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ γ)) = 0 := by
    rw [hZγ]
    simpa [A, Matrix.transpose_mul, Matrix.mulVec_mulVec] using hAT
  have hEq := himp γ hcons
  rw [hZγ, hγ_pos] at hEq
  have hAx : A *ᵥ x.ofLp = 0 := by
    have hEq' : A *ᵥ x.ofLp + v = 0 + v := by
      rw [zero_add]
      simpa [v, Matrix.mulVec_mulVec] using hEq
    exact add_right_cancel hEq'
  have hAv : Aᵀ *ᵥ v = 0 := by
    rw [Matrix.mulVec_add, hAx, Matrix.mulVec_zero, zero_add] at hAT
    exact hAT
  dsimp only [A, v] at hAv
  rwa [Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at hAv

end IntrinsicGMRF

/-! ### 3. Canonical IGMRF precision matrices: connected CAR, RW1, and RW2 (Section 3.3 L219) -/

section CanonicalIGMRFExamples

/-- Connected graph Laplacian / CAR precision matrix (`3_Balanced_priors.tex` L219, Section 5.1
L38): for a nonempty finite connected graph `G`, `G.lapMatrix ℝ` is symmetric PSD with kernel
dimension `κ = 1` (spanned by the constant vector `1`). -/
theorem connected_lapMatrix_finrank_ker {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.lapMatrix ℝ).PosSemidef ∧
      Module.finrank ℝ (Matrix.toLin' (G.lapMatrix ℝ)).ker = 1 := by
  refine ⟨G.posSemidef_lapMatrix (R := ℝ), ?_⟩
  rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  have : Unique G.ConnectedComponent :=
    ⟨⟨G.connectedComponentMk hconn.nonempty.some⟩, fun c ↦ by
      obtain ⟨v, rfl⟩ := c.exists_rep
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v _)⟩
  exact Fintype.card_unique

/-- First-order difference matrix `D₁ : Matrix (Fin (n - 1)) (Fin n) ℝ` with `(D₁ v)_i = v_{i+1}
- v_i`. -/
def rw1DiffMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  fun i j ↦ if j.1 = i.1 + 1 then 1 else if j.1 = i.1 then -1 else 0

/-- First-order random walk (`RW1`) precision matrix `K_{RW1} = D₁ᵀ * D₁` on `Fin n`
(`3_Balanced_priors.tex` L219). -/
def rw1PrecisionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (rw1DiffMatrix n)ᵀ * rw1DiffMatrix n

/-- `rw1PrecisionMatrix n` is symmetric PSD, and its kernel (`κ = 1`) consists precisely of the
constant vectors (`3_Balanced_priors.tex` L219). -/
theorem rw1PrecisionMatrix_posSemidef_and_ker (n : ℕ) :
    (rw1PrecisionMatrix n).PosSemidef ∧
      ∀ v : Fin n → ℝ, rw1PrecisionMatrix n *ᵥ v = 0 ↔ ∀ i j : Fin n, v i = v j := by
  have hpsd : (rw1PrecisionMatrix n).PosSemidef := by
    simpa [rw1PrecisionMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (rw1DiffMatrix n)
  have hdiff (v : Fin n → ℝ) (i : Fin (n - 1)) :
      (rw1DiffMatrix n *ᵥ v) i = v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩ := by
    simp only [Matrix.mulVec, dotProduct, rw1DiffMatrix, ite_mul, one_mul, neg_mul, zero_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin n))]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨i.1 + 1, by omega⟩ : Fin n),
        (if x.1 = i.1 + 1 then v x else if x.1 = i.1 then -v x else 0) = -v ⟨i.1, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin n)]
      · have hne2 : (⟨i.1, by omega⟩ : Fin n).1 ≠ i.1 + 1 := by simp
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
        simp only [↓reduceIte]
      · intro x hx hne3
        have hx' : x.1 ≠ i.1 + 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hne3' : x.1 ≠ i.1 := fun h ↦ hne3 (Fin.ext h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne3')]
      · intro hmem
        exfalso
        apply hmem
        rw [Finset.mem_erase]
        exact ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    rw [hrest]; ring
  refine ⟨hpsd, fun v ↦ ⟨fun h0 ↦ ?_, fun hconst ↦ ?_⟩⟩
  · have hdot : v ⬝ᵥ (rw1PrecisionMatrix n *ᵥ v) = 0 := by rw [h0, dotProduct_zero]
    have hsq : ∑ i : Fin (n - 1), (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) ^ 2 = 0 := by
      have h1 : v ⬝ᵥ (rw1PrecisionMatrix n *ᵥ v) =
          ∑ i : Fin (n - 1), (rw1DiffMatrix n *ᵥ v) i ^ 2 := by
        simp only [rw1PrecisionMatrix, dotProduct, Matrix.mulVec, Matrix.mul_apply,
          Matrix.transpose_apply, sq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun x _ ↦ by ring
      simp_rw [← hdiff]
      rwa [← h1]
    have hstep : ∀ k : ℕ, (hk : k + 1 < n) → v ⟨k + 1, hk⟩ = v ⟨k, by omega⟩ := by
      intro k hk
      have hmem : (⟨k, by omega⟩ : Fin (n - 1)) ∈ Finset.univ := Finset.mem_univ _
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq
        ⟨k, by omega⟩ hmem
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk0)
    have hzero : ∀ k : ℕ, (hk : k < n) → v ⟨k, hk⟩ = v ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; rw [hstep k hk, ih (by omega)]
    intro i j
    rw [hzero i.1 i.2, hzero j.1 j.2]
  · have hd0 : rw1DiffMatrix n *ᵥ v = 0 := by
      ext i
      rw [Pi.zero_apply, hdiff, hconst ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩, sub_self]
    rw [rw1PrecisionMatrix, ← Matrix.mulVec_mulVec, hd0, Matrix.mulVec_zero]

/-- Counterexample to the literal design-matrix constraint implication (`3_Balanced_priors.tex`
L232–235, `README.md#formalization-notes` item 4): for `n = m = 2`, `K_γ = rw1PrecisionMatrix 2`,
unbalanced design `Z = diag(2, 1)`, and `γ = ![1, -4]`, the constraint `U_{γ0}ᵀ Zᵀ (Z γ) = 0`
holds, yet `Z γ ≠ (Z U_{γ+}) (U_{γ+}ᵀ γ)` and
`V_{Z γ} = 18 ≠ 225 / 8 = V_{Z U_{γ+} γ_+}`. -/
theorem igmrf_design_erratum_n_two :
    let Kγ := rw1PrecisionMatrix 2
    let hKγ : Kγ.PosSemidef := (rw1PrecisionMatrix_posSemidef_and_ker 2).1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let γ : Fin 2 → ℝ := ![1, -4]
    (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ γ)) = 0 ∧
      Z *ᵥ γ ≠ (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) ∧
      samplingVariance (Z *ᵥ γ) = 18 ∧
      samplingVariance ((Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)) = 225 / 8 ∧
      samplingVariance (Z *ᵥ γ) ≠
        samplingVariance ((Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)) := by
  intro Kγ hKγ Z γ
  have hker := (rw1PrecisionMatrix_posSemidef_and_ker 2).2
  have hZTZγ : Zᵀ *ᵥ (Z *ᵥ γ) = ![4, -4] := by
    ext j
    fin_cases j
    · simp [Z, γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [Z, γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcons : (igmrfUNull hKγ.1)ᵀ *ᵥ (Zᵀ *ᵥ (Z *ᵥ γ)) = 0 := by
    ext i
    have hKbi : Kγ *ᵥ (hKγ.1.eigenvectorBasis i.1).ofLp = 0 := by
      have hmul := hKγ.1.mulVec_eigenvectorBasis i.1
      rw [i.2, zero_smul] at hmul
      simpa [Kγ] using hmul
    have hconst : (hKγ.1.eigenvectorBasis i.1).ofLp 0 =
        (hKγ.1.eigenvectorBasis i.1).ofLp 1 := (hker _).mp hKbi 0 1
    rw [hZTZγ]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, igmrfUNull,
      Fin.sum_univ_two, Pi.zero_apply]
    rw [hconst]
    norm_num
  let u : Fin 2 → ℝ := igmrfUNull hKγ.1 *ᵥ ((igmrfUNull hKγ.1)ᵀ *ᵥ γ)
  let w : Fin 2 → ℝ := igmrfUPos hKγ.1 *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)
  have hdec : γ = u + w := igmrf_orthogonal_decomp hKγ γ
  have hu_const : u 0 = u 1 := by
    have hKu : Kγ *ᵥ u = 0 := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, igmrf_mul_UNull_eq_zero hKγ, Matrix.zero_mulVec]
    exact (hker u).mp hKu 0 1
  have hw_sum : w 0 + w 1 = 0 := by
    have h1 : Kγ *ᵥ ![1, 1] = 0 :=
      (hker ![1, 1]).mpr (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    have hUP1 : (igmrfUPos hKγ.1)ᵀ *ᵥ ![1, 1] = 0 :=
      (igmrf_mulVec_eq_zero_iff hKγ ![1, 1]).mp h1
    have h1w : (![1, 1] : Fin 2 → ℝ) ᵥ* igmrfUPos hKγ.1 = (igmrfUPos hKγ.1)ᵀ *ᵥ ![1, 1] :=
      (Matrix.mulVec_transpose (igmrfUPos hKγ.1) ![1, 1]).symm
    have hdot : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ w = 0 := by
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, h1w, hUP1, zero_dotProduct]
    simpa [dotProduct, Fin.sum_univ_two] using hdot
  have hγ0 : γ 0 = u 0 + w 0 := congrFun hdec 0
  have hγ1 : γ 1 = u 1 + w 1 := congrFun hdec 1
  have hw0 : w 0 = 5 / 2 := by
    have h0 : (1 : ℝ) = u 0 + w 0 := by simpa [γ] using hγ0
    have h1 : (-4 : ℝ) = u 1 + w 1 := by simpa [γ] using hγ1
    linarith
  have hw1 : w 1 = -5 / 2 := by linarith
  have hZw : (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) = ![5, -5 / 2] := by
    have hZw' : (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) = Z *ᵥ w :=
      (Matrix.mulVec_mulVec _ _ _).symm
    rw [hZw']
    ext j
    fin_cases j
    · simp [Z, hw0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [Z, hw1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hZγ : Z *ᵥ γ = ![2, -4] := by
    ext j
    fin_cases j <;> simp [Z, γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : Z *ᵥ γ ≠ (Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ) := by
    intro h
    have h0 := congrFun h 0
    rw [hZγ, hZw] at h0
    norm_num at h0
  have hsv1 : samplingVariance (Z *ᵥ γ) = 18 := by
    have h1 : samplingVariance (WithLp.toLp 2 (Z *ᵥ γ)).ofLp =
        ⟪WithLp.toLp 2 (Z *ᵥ γ),
          (centeringMatrix (Fin 2)).toEuclideanLin (WithLp.toLp 2 (Z *ᵥ γ))⟫ /
          ((Fintype.card (Fin 2) : ℝ) - 1) :=
      samplingVariance_eq_inner_centeringMatrix (WithLp.toLp 2 (Z *ᵥ γ))
    have hcard : (Fintype.card (Fin 2) : ℝ) - 1 = 1 := by norm_num
    rw [WithLp.ofLp_toLp, hcard, div_one] at h1
    rw [h1]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, hZγ, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      centeringMatrix_apply]
    norm_num
  have hsv2 : samplingVariance ((Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)) = 225 / 8 := by
    have h1 : samplingVariance (WithLp.toLp 2
          ((Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ))).ofLp =
        ⟪WithLp.toLp 2 ((Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)),
          (centeringMatrix (Fin 2)).toEuclideanLin
            (WithLp.toLp 2 ((Z * igmrfUPos hKγ.1) *ᵥ ((igmrfUPos hKγ.1)ᵀ *ᵥ γ)))⟫ /
          ((Fintype.card (Fin 2) : ℝ) - 1) :=
      samplingVariance_eq_inner_centeringMatrix _
    have hcard : (Fintype.card (Fin 2) : ℝ) - 1 = 1 := by norm_num
    rw [WithLp.ofLp_toLp, hcard, div_one] at h1
    rw [h1]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, hZw, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      centeringMatrix_apply]
    norm_num
  refine ⟨hcons, hne, hsv1, hsv2, ?_⟩
  rw [hsv1, hsv2]
  norm_num

/-- Second-order difference matrix `D₂ : Matrix (Fin (n - 2)) (Fin n) ℝ` with
`(D₂ v)_i = v_i - 2 v_{i+1} + v_{i+2}`. -/
def rw2DiffMatrix (n : ℕ) : Matrix (Fin (n - 2)) (Fin n) ℝ :=
  fun i j ↦
    if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -2 else if j.1 = i.1 + 2 then 1 else 0

/-- Second-order random walk (`RW2`) precision matrix `K_{RW2} = D₂ᵀ * D₂` on `Fin n`
(`3_Balanced_priors.tex` L219, Section 5.1 L38). -/
def rw2PrecisionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (rw2DiffMatrix n)ᵀ * rw2DiffMatrix n

/-- `rw2PrecisionMatrix n` is symmetric PSD, and its kernel (`κ = 2`) consists precisely of the
first-order polynomials `v_i = a + b i` (`3_Balanced_priors.tex` L219, Section 5.1 L38). -/
theorem rw2PrecisionMatrix_posSemidef_and_ker (n : ℕ) :
    (rw2PrecisionMatrix n).PosSemidef ∧
      ∀ v : Fin n → ℝ, rw2PrecisionMatrix n *ᵥ v = 0 ↔
        ∃ a b : ℝ, ∀ i : Fin n, v i = a + b * (i.1 : ℝ) := by
  have hpsd : (rw2PrecisionMatrix n).PosSemidef := by
    simpa [rw2PrecisionMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (rw2DiffMatrix n)
  have hdiff (v : Fin n → ℝ) (i : Fin (n - 2)) :
      (rw2DiffMatrix n *ᵥ v) i =
        v ⟨i.1, by omega⟩ - 2 * v ⟨i.1 + 1, by omega⟩ + v ⟨i.1 + 2, by omega⟩ := by
    simp only [Matrix.mulVec, dotProduct, rw2DiffMatrix, ite_mul, one_mul, neg_mul, zero_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨i.1, by omega⟩ : Fin n))]
    simp only [↓reduceIte]
    have hmem1 : (⟨i.1 + 1, by omega⟩ : Fin n) ∈
        Finset.univ.erase (⟨i.1, by omega⟩ : Fin n) := by
      rw [Finset.mem_erase]
      exact ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem1]
    have hne10 : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ i.1 := by simp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne10)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ (Finset.univ.erase (⟨i.1, by omega⟩ : Fin n)).erase
          (⟨i.1 + 1, by omega⟩ : Fin n),
        (if x.1 = i.1 then v x else if x.1 = i.1 + 1 then -(2 * v x)
          else if x.1 = i.1 + 2 then v x else 0) = v ⟨i.1 + 2, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨i.1 + 2, by omega⟩ : Fin n)]
      · have hne20 : (⟨i.1 + 2, by omega⟩ : Fin n).1 ≠ i.1 := by simp
        have hne21 : (⟨i.1 + 2, by omega⟩ : Fin n).1 ≠ i.1 + 1 := by simp
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne20),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne21)]
        simp only [↓reduceIte]
      · intro x hx hne3
        have hx2 := Finset.mem_erase.mp hx
        have hx1 := Finset.mem_erase.mp hx2.2
        have hne0 : x.1 ≠ i.1 := fun h ↦ hx1.1 (Fin.ext h)
        have hne1 : x.1 ≠ i.1 + 1 := fun h ↦ hx2.1 (Fin.ext h)
        have hne2 : x.1 ≠ i.1 + 2 := fun h ↦ hne3 (Fin.ext h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
      · intro hmem
        exfalso
        apply hmem
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨by simp [Fin.ext_iff], by simp [Fin.ext_iff], Finset.mem_univ _⟩
    rw [hrest]; ring
  refine ⟨hpsd, fun v ↦ ⟨fun h0 ↦ ?_, fun ⟨a, b, hlin⟩ ↦ ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · exact ⟨0, 0, fun i ↦ Fin.elim0 i⟩
    · rcases eq_or_ne n 1 with rfl | hne1
      · refine ⟨v ⟨0, zero_lt_one⟩, 0, fun i ↦ ?_⟩
        fin_cases i
        simp
      · have hn2 : 2 ≤ n := by omega
        have hdot : v ⬝ᵥ (rw2PrecisionMatrix n *ᵥ v) = 0 := by rw [h0, dotProduct_zero]
        have hsq : ∑ i : Fin (n - 2), (rw2DiffMatrix n *ᵥ v) i ^ 2 = 0 := by
          have h1 : v ⬝ᵥ (rw2PrecisionMatrix n *ᵥ v) =
              ∑ i : Fin (n - 2), (rw2DiffMatrix n *ᵥ v) i ^ 2 := by
            simp only [rw2PrecisionMatrix, dotProduct, Matrix.mulVec, Matrix.mul_apply,
              Matrix.transpose_apply, sq, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm, Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦
              Finset.sum_congr rfl fun x _ ↦ by ring
          rwa [← h1]
        have hstep : ∀ k : ℕ, (hk : k + 2 < n) →
            v ⟨k + 2, hk⟩ = 2 * v ⟨k + 1, by omega⟩ - v ⟨k, by omega⟩ := by
          intro k hk
          have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq
            ⟨k, by omega⟩ (Finset.mem_univ _)
          have hd := sq_eq_zero_iff.mp hk0
          rw [hdiff] at hd
          linarith
        let a : ℝ := v ⟨0, by omega⟩
        let b : ℝ := v ⟨1, by omega⟩ - v ⟨0, by omega⟩
        refine ⟨a, b, fun i ↦ ?_⟩
        obtain ⟨k, hk⟩ := i
        induction k using Nat.strongRecOn with
        | ind k ih =>
          rcases k with _ | _ | m
          · simp [a]
          · simp [a, b]
          · rw [hstep m hk, ih (m + 1) (by omega) (by omega), ih m (by omega) (by omega)]
            push_cast
            ring
  · have hd0 : rw2DiffMatrix n *ᵥ v = 0 := by
      ext i
      rw [Pi.zero_apply, hdiff, hlin ⟨i.1, by omega⟩, hlin ⟨i.1 + 1, by omega⟩,
        hlin ⟨i.1 + 2, by omega⟩]
      push_cast
      ring
    rw [rw2PrecisionMatrix, ← Matrix.mulVec_mulVec, hd0, Matrix.mulVec_zero]

end CanonicalIGMRFExamples

/-! ### 4. Prior elicitation defaults and calibrated scale monotonicity (Section 3.4) -/

section PriorElicitation

/-- Default elicitation choices (`3_Balanced_priors.tex` §3.4 L244–245): setting `p = 1/2` and
`q = 3/2` guarantees `p ≤ boxTildeAlpha lam` for every nonnegative nonzero spectrum `lam` and
gives a Half-`t` prior on `σ` with `3` degrees of freedom and finite positive density at `0`. -/
theorem dsd_default_half_t_and_existence {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) {b : ℝ} (hb : 0 < b) :
    (1 / 2 : ℝ) ≤ boxTildeAlpha lam ∧
      (b2Measure b (1 / 2) (3 / 2)).map Real.sqrt =
        (TauCeti.Probability.studentTMeasure 3).map (fun t ↦ √(b / 3) * |t|) := by
  refine ⟨half_le_boxTildeAlpha hnonneg hpos, ?_⟩
  have h1 := congrArg (Measure.map Real.sqrt)
    (studentTMeasure_map_mul_sq (d := 3) (c := √(b / 3)) (by norm_num) (by positivity)).symm
  have hsq : √(b / 3) ^ 2 * 3 = b := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [hsq, Measure.map_map Real.continuous_sqrt.measurable (by fun_prop)] at h1
  refine h1.trans ?_
  congr 1
  funext t
  simp only [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < b / 3))]

/-- Quantile calibration (Eq. (20), `3_Balanced_priors.tex` L251–255): for any `c > 0`
and target probability `π₀ ∈ (0, 1)`, there is a unique scale `b > 0` such that
`ℙ_{₂ℱ₀(α, β / b, p, q)}[V ≤ c] = π₀`. -/
theorem existsUnique_dsd_calibrated_scale {α β p q c π₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hπ : π₀ ∈ Ioo 0 1) :
    ∃! b : ℝ, 0 < b ∧ cdf (twoF0Measure α (β / b) p q) c = π₀ :=
  existsUnique_scale_cdf_twoF0Measure hα hβ hp hq hc hπ

/-- Monotonicity of the calibrated scale `b(π₀)` (`3_Balanced_priors.tex` L253): increasing the
target quantile probability `π₀` strictly decreases the calibrated scale `b`, inducing heavier
shrinkage toward the base model. -/
theorem dsd_calibrated_scale_strictAnti {α β p q c b₁ b₂ π₁ π₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h1 : cdf (twoF0Measure α (β / b₁) p q) c = π₁)
    (h2 : cdf (twoF0Measure α (β / b₂) p q) c = π₂)
    (hπ : π₁ < π₂) :
    b₂ < b₁ := by
  rw [cdf_twoF0Measure_div_eq hα hβ hb₁ hp hq c] at h1
  rw [cdf_twoF0Measure_div_eq hα hβ hb₂ hp hq c] at h2
  have hmono := strictMonoOn_cdf_twoF0Measure_Ici hα hβ hp hq
  have hcb : c / b₁ < c / b₂ := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · rw [← heq] at h1; linarith
    · have := hmono (div_pos hc hb₂).le (div_pos hc hb₁).le hgt
      linarith
  exact (div_lt_div_iff_of_pos_left hc hb₁ hb₂).mp hcb

end PriorElicitation

/-! ### 5. Decomposition of the linear predictor sampling variance (`3_Balanced_priors.tex` §3.5) -/

section LinearPredictorDecomposition

private lemma samplingCovariance_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → ℝ) :
    samplingCovariance u v =
      ∑ i : ι, ∑ j : ι, (centeringMatrix ι i j / ((Fintype.card ι : ℝ) - 1)) * (u i * v j) := by
  have hmean_add : sampleMean (u + v) = sampleMean u + sampleMean v := by
    simp only [ProbabilityTheory.sampleMean_apply, Pi.add_apply, Finset.sum_add_distrib, add_div]
  have hpol : samplingCovariance u v =
      (samplingVariance (u + v) - samplingVariance u - samplingVariance v) / 2 := by
    simp only [samplingCovariance_def, samplingVariance_def,
      ProbabilityTheory.unbiasedSampleVariance_def, ProbabilityTheory.sampleCovariance_def,
      hmean_add, Pi.add_apply]
    have hsum : ∑ i : ι,
        ((u i + v i - (sampleMean u + sampleMean v)) ^ 2 -
          (u i - sampleMean u) ^ 2 - (v i - sampleMean v) ^ 2) =
        2 * ∑ i : ι, (u i - sampleMean u) * (v i - sampleMean v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, hsum]
    by_cases h0 : (Fintype.card ι : ℝ) = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0)
      simp
    · field_simp [h0]
  have hsv_quad (x : ι → ℝ) :
      samplingVariance x =
        ((Fintype.card ι : ℝ) - 1)⁻¹ * (x ⬝ᵥ ((centeringMatrix ι) *ᵥ x)) := by
    rw [samplingVariance_def, ProbabilityTheory.unbiasedSampleVariance_def,
      ← dotProduct_centeringMatrix_mulVec, div_eq_inv_mul]
  rw [hpol, hsv_quad (u + v), hsv_quad u, hsv_quad v]
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply]
  have hM (i j : ι) : centeringMatrix ι i j = centeringMatrix ι j i := by
    simpa using isHermitian_centeringMatrix.apply j i
  have hsymm : ∑ i : ι, ∑ j : ι,
      ((Fintype.card ι : ℝ) - 1)⁻¹ * (centeringMatrix ι i j * (v i * u j)) =
      ∑ i : ι, ∑ j : ι,
        ((Fintype.card ι : ℝ) - 1)⁻¹ * (centeringMatrix ι i j * (u i * v j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM i j]
    ring
  have hdiff : ∑ i : ι,
      (((Fintype.card ι : ℝ) - 1)⁻¹ *
          ((u i + v i) * ∑ j : ι, centeringMatrix ι i j * (u j + v j)) -
        ((Fintype.card ι : ℝ) - 1)⁻¹ * (u i * ∑ j : ι, centeringMatrix ι i j * u j) -
        ((Fintype.card ι : ℝ) - 1)⁻¹ * (v i * ∑ j : ι, centeringMatrix ι i j * v j)) =
      ∑ i : ι, ∑ j : ι,
        ((Fintype.card ι : ℝ) - 1)⁻¹ * (centeringMatrix ι i j * (u i * v j)) +
      ∑ i : ι, ∑ j : ι,
        ((Fintype.card ι : ℝ) - 1)⁻¹ * (centeringMatrix ι i j * (v i * u j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, hdiff, hsymm, ← two_mul]
  simp only [div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_and_integral_finset_sum {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset κ) (f : κ → Ω → ℝ)
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) μ ∧
      ∫ ω, ∑ k ∈ s, f k ω ∂μ = ∑ k ∈ s, ∫ ω, f k ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    exact ⟨hfa.add hfs.1, (integral_add hfa hfs.1).trans (by rw [hfs.2])⟩

/-- Left linearity of `samplingCovariance` over finite sums. -/
lemma samplingCovariance_sum_left {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (u : κ → ι → ℝ) (v : ι → ℝ) :
    samplingCovariance (∑ j ∈ s, u j) v = ∑ j ∈ s, samplingCovariance (u j) v := by
  classical
  simp only [samplingCovariance_eq_sum]
  simp_rw [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]

/-- Right linearity of `samplingCovariance` over finite sums. -/
lemma samplingCovariance_sum_right {ι κ : Type*} [Fintype ι] (u : ι → ℝ)
    (s : Finset κ) (v : κ → ι → ℝ) :
    samplingCovariance u (∑ j ∈ s, v j) = ∑ j ∈ s, samplingCovariance u (v j) := by
  rw [samplingCovariance_comm, samplingCovariance_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ samplingCovariance_comm _ _

/-- Invariance of `samplingCovariance` under constant shifts (`centeringMatrix ι *ᵥ 1 = 0`). -/
lemma samplingCovariance_const_add_left {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℝ) :
    samplingCovariance ((fun _ : ι ↦ c) + u) v = samplingCovariance u v := by
  classical
  simp only [samplingCovariance_eq_sum, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  have hM (i j : ι) : centeringMatrix ι i j = centeringMatrix ι j i := by
    simpa using isHermitian_centeringMatrix.apply j i
  have h0 : ∑ i : ι, ∑ j : ι,
      (centeringMatrix ι i j / ((Fintype.card ι : ℝ) - 1)) * (c * v j) = 0 := by
    have hsymm : ∑ i : ι, ∑ j : ι,
        (centeringMatrix ι i j / ((Fintype.card ι : ℝ) - 1)) * (c * v j) =
        ∑ j : ι, (v j / ((Fintype.card ι : ℝ) - 1)) *
          ((centeringMatrix ι) *ᵥ (fun _ : ι ↦ c)) j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hM i j]
      ring
    rw [hsymm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [centeringMatrix_mulVec_const, Pi.zero_apply, mul_zero]
  rw [h0, zero_add]

/-- Exact variance-covariance decomposition of the linear predictor sampling variance
(`3_Balanced_priors.tex` L271): for `η = 1 β₀ + ∑_{j=1}^M ν_j`,
`V_η = ∑_{j=1}^M V_{ν_j} + 2 ∑_{j=1}^M ∑_{k < j} C_{ν_j, ν_k}`. -/
theorem samplingVariance_linearPredictor_decomp {ι : Type*} [Fintype ι]
    (β₀ : ℝ) {M : ℕ} (ν : Fin M → ι → ℝ) :
    samplingVariance ((fun _ : ι ↦ β₀) + ∑ j : Fin M, ν j) =
      ∑ j : Fin M, samplingVariance (ν j) +
        2 * ∑ j : Fin M, ∑ k ∈ Finset.Iio j, samplingCovariance (ν j) (ν k) := by
  rw [← samplingCovariance_self, samplingCovariance_const_add_left,
    samplingCovariance_comm, samplingCovariance_const_add_left,
    samplingCovariance_sum_left]
  simp_rw [samplingCovariance_sum_right]
  have hsplit : ∀ j : Fin M,
      ∑ k : Fin M, samplingCovariance (ν j) (ν k) =
        samplingVariance (ν j) +
          ∑ k ∈ Finset.Iio j, samplingCovariance (ν j) (ν k) +
          ∑ k ∈ Finset.Ioi j, samplingCovariance (ν j) (ν k) := by
    intro j
    have huniv : (Finset.univ : Finset (Fin M)) =
        insert j (Finset.Iio j ∪ Finset.Ioi j) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy k j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj1 : j ∉ Finset.Iio j ∪ Finset.Ioi j := by simp
    have hdisj2 : Disjoint (Finset.Iio j) (Finset.Ioi j) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ lt_asymm (Finset.mem_Iio.mp hk1)
        (Finset.mem_Ioi.mp hk2)
    rw [huniv, Finset.sum_insert hdisj1, Finset.sum_union hdisj2,
      samplingCovariance_self]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : ∑ j : Fin M, ∑ k ∈ Finset.Ioi j, samplingCovariance (ν j) (ν k) =
      ∑ j : Fin M, ∑ k ∈ Finset.Iio j, samplingCovariance (ν j) (ν k) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ samplingCovariance_comm _ _)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
        true_and] at hp ⊢
      exact hp
    · cases p₁; cases p₂; cases h; rfl
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
        true_and] at hq ⊢
      exact ⟨⟨q.2, q.1⟩, hq, rfl⟩
  rw [hswap]
  ring

/-- Under prior independence and zero mean (`𝔼[X] = 0`), the expected sampling cross-covariance
`𝔼[C_{X, Y}]` vanishes (`3_Balanced_priors.tex` L276). -/
theorem integral_samplingCovariance_eq_zero_of_indepFun {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ι → ℝ}
    (hindep : ProbabilityTheory.IndepFun X Y μ)
    (hX_int : ∀ i : ι, Integrable (fun ω ↦ X ω i) μ)
    (hY_int : ∀ i : ι, Integrable (fun ω ↦ Y ω i) μ)
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂μ = 0) :
    ∫ ω, samplingCovariance (X ω) (Y ω) ∂μ = 0 := by
  classical
  have hindep_coord (i j : ι) : ProbabilityTheory.IndepFun (fun ω ↦ X ω i) (fun ω ↦ Y ω j) μ :=
    hindep.comp (measurable_pi_apply i) (measurable_pi_apply j)
  have hprod_int (i j : ι) : Integrable (fun ω ↦ X ω i * Y ω j) μ :=
    (hindep_coord i j).integrable_mul (hX_int i) (hY_int j)
  have hprod_ev (i j : ι) : ∫ ω, X ω i * Y ω j ∂μ = 0 := by
    have hmul := (hindep_coord i j).integral_mul_eq_mul_integral
      (hX_int i).aestronglyMeasurable (hY_int j).aestronglyMeasurable
    simpa [Pi.mul_apply, hX_mean i] using hmul
  have hrew : (fun ω ↦ samplingCovariance (X ω) (Y ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι,
        ((centeringMatrix ι i j / ((Fintype.card ι : ℝ) - 1)) * (X ω i * Y ω j)) := by
    funext ω
    exact samplingCovariance_eq_sum (X ω) (Y ω)
  rw [hrew, (integrable_and_integral_finset_sum Finset.univ _ fun i _ ↦
    (integrable_and_integral_finset_sum Finset.univ _ fun j _ ↦
      (hprod_int i j).const_mul _).1).2]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(integrable_and_integral_finset_sum Finset.univ _ fun j _ ↦
    (hprod_int i j).const_mul _).2]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, hprod_ev i j, mul_zero]

/-- A priori expectation of the linear predictor sampling variance (`3_Balanced_priors.tex`
L276): when the `M = P + Q` model components `ν_1, ..., ν_M` are pairwise independent, centered
(`𝔼[ν_j] = 0`), and calibrated under DSD priors so that each `V_{ν_j} ~ ₂ℱ₀(α, β / b, p, q)`
with `1 < q`, we have `𝔼[V_η] = M * 𝔼[𝒱]`. -/
theorem integral_samplingVariance_linearPredictor_eq_mul {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} (β₀ : ℝ)
    {M : ℕ} (ν : Fin M → Ω → ι → ℝ)
    (hindep : Pairwise fun j k ↦ ProbabilityTheory.IndepFun (ν j) (ν k) μ)
    (hν_meas : ∀ j : Fin M, Measurable (ν j))
    (hν_int : ∀ (j : Fin M) (i : ι), Integrable (fun ω ↦ ν j ω i) μ)
    (hν_mean : ∀ (j : Fin M) (i : ι), ∫ ω, ν j ω i ∂μ = 0)
    {α β b p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 1 < q)
    (hmarg : ∀ j : Fin M,
      μ.map (fun ω ↦ samplingVariance (ν j ω)) = twoF0Measure α (β / b) p q) :
    ∫ ω, samplingVariance ((fun _ : ι ↦ β₀) + ∑ j : Fin M, ν j ω) ∂μ =
      (M : ℝ) * ∫ v, v ∂twoF0Measure α (β / b) p q := by
  classical
  have hsv_int (j : Fin M) : Integrable (fun ω ↦ samplingVariance (ν j ω)) μ := by
    have h2F0_int : Integrable id (twoF0Measure α (β / b) p q) :=
      (integrable_id_twoF0Measure_iff hα (div_pos hβ hb) hp (zero_lt_one.trans hq)).mpr hq
    rw [← hmarg j] at h2F0_int
    exact (MeasureTheory.integrable_map_measure h2F0_int.1
      (measurable_samplingVariance.comp (hν_meas j)).aemeasurable).mp h2F0_int
  have hcov_int (j k : Fin M) (hjk : j ≠ k) :
      Integrable (fun ω ↦ samplingCovariance (ν j ω) (ν k ω)) μ := by
    have hindep_coord (r s : ι) :
        ProbabilityTheory.IndepFun (fun ω ↦ ν j ω r) (fun ω ↦ ν k ω s) μ :=
      (hindep hjk).comp (measurable_pi_apply r) (measurable_pi_apply s)
    have hrew : (fun ω ↦ samplingCovariance (ν j ω) (ν k ω)) =
        fun ω ↦ ∑ r : ι, ∑ s : ι,
          ((centeringMatrix ι r s / ((Fintype.card ι : ℝ) - 1)) * (ν j ω r * ν k ω s)) := by
      funext ω
      exact samplingCovariance_eq_sum (ν j ω) (ν k ω)
    rw [hrew]
    exact (integrable_and_integral_finset_sum Finset.univ _ fun r _ ↦
      (integrable_and_integral_finset_sum Finset.univ _ fun s _ ↦
        ((hindep_coord r s).integrable_mul (hν_int j r) (hν_int k s)).const_mul _).1).1
  have hcov_sum_int (j : Fin M) :
      Integrable (fun ω ↦ ∑ k ∈ Finset.Iio j, samplingCovariance (ν j ω) (ν k ω)) μ :=
    (integrable_and_integral_finset_sum _ _ fun k hk ↦
      hcov_int j k (ne_of_gt (Finset.mem_Iio.mp hk))).1
  have hdecomp : (fun ω ↦ samplingVariance ((fun _ : ι ↦ β₀) + ∑ j : Fin M, ν j ω)) =
      fun ω ↦ ∑ j : Fin M, samplingVariance (ν j ω) +
        2 * ∑ j : Fin M, ∑ k ∈ Finset.Iio j, samplingCovariance (ν j ω) (ν k ω) := by
    funext ω
    simpa [Finset.sum_apply] using
      samplingVariance_linearPredictor_decomp β₀ (fun j ↦ ν j ω)
  rw [hdecomp, integral_add
    (integrable_and_integral_finset_sum Finset.univ _ fun j _ ↦ hsv_int j).1
    ((integrable_and_integral_finset_sum Finset.univ _ fun j _ ↦ hcov_sum_int j).1.const_mul 2),
    (integrable_and_integral_finset_sum Finset.univ _ fun j _ ↦ hsv_int j).2,
    integral_const_mul,
    (integrable_and_integral_finset_sum Finset.univ _ fun j _ ↦ hcov_sum_int j).2]
  have hcov_zero : ∑ j : Fin M, ∫ ω, ∑ k ∈ Finset.Iio j,
      samplingCovariance (ν j ω) (ν k ω) ∂μ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(integrable_and_integral_finset_sum _ _ fun k hk ↦
      hcov_int j k (ne_of_gt (Finset.mem_Iio.mp hk))).2]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    exact integral_samplingCovariance_eq_zero_of_indepFun
      (hindep (ne_of_gt (Finset.mem_Iio.mp hk))) (hν_int j) (hν_int k) (hν_mean j)
  have hsv_ev (j : Fin M) :
      ∫ ω, samplingVariance (ν j ω) ∂μ = ∫ v, v ∂twoF0Measure α (β / b) p q := by
    have hmap := integral_map (μ := μ)
      (measurable_samplingVariance.comp (hν_meas j)).aemeasurable
      aemeasurable_id.aestronglyMeasurable
    change ∫ y, y ∂Measure.map (fun ω ↦ samplingVariance (ν j ω)) μ =
      ∫ ω, samplingVariance (ν j ω) ∂μ at hmap
    rw [← hmap, hmarg j]
  simp_rw [hsv_ev, hcov_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end LinearPredictorDecomposition

end Papers.arxiv_2212_09544
