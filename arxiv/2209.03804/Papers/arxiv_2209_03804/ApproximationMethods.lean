module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Powell, Jia Guo, Sai Tej Parachuri,
   John Burns, Boone Estes, Andrew Kurdila, "Kernel Methods for Regression in Continuous Time
   over Subsets and Manifolds", arXiv:2209.03804, https://arxiv.org/abs/2209.03804. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2209_03804.SubsetRKHS
public import Papers.arxiv_2209_03804.TrajectoryOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Approximation Methods, Empirical Risk Minimization, and Numerical Studies
Sections 3.2.3, 3.2.4, 3.3, and 4 of `arXiv:2209.03804` (standard Lean axioms).
## Main declarations
* Method (1) & quadrature: `method1Matrix`, `method1Rhs`, `quadCrossMatrix`, `quadApproxMatrix`,
  `quadApproxRhs`, `quadErrorFunctional`, `kernelLinComb_eq_galerkinRegressor_iff`,
  `isMinOn_quadErrorFunctional_iff`.
* Method (2): `method2VecKernel`, `Method2IntegralSol`, `Method2ODESol`,
  `method2IntegralSol_iff_method2ODESol`, `hasDerivWithinAt_method2_norm_sq_of_mem`,
  `antitoneOn_method2_norm_sq`.
* Discrete ERM: `discreteEmpiricalRisk`, `ermGramMatrix`, `ermRhs`,
  `isMinOn_discreteEmpiricalRisk_nodal_iff`, `quadApprox_const_weights_iff_erm`.
* Power function & examples: `powerFunction_sq_eq`, `powerFunction_eq_sqrt`,
  `norm_sub_starProjection_le_integral_powerFunction`, `maternThreeHalvesKernel`,
  `norm_galerkinRegressor_sub_starProjection_powerBound`, `maternThreeHalvesRKHS`,
  `maternPrintedKernel`, `not_posSemidef_maternPrintedKernel`, `lorenzObservable`,
  `sagittalAnklePos`, `sagittalAnkleB2Coord`.
## Source correspondence
Sections 3.2.3 (`eq:approxN1`, `eq:quadApprox`, `alg:approx1`), 3.2.4 (`eq:approxN2`,
`eq:approxNevolution`, `alg:approx2`), 3.3 (`eq:standardApprox`), and 4 (`eq:powerFunction`,
`eq:powerBound`, `fig:kinematicFigure`) in
`continuousRegression.tex` (`arXiv:2209.03804v1`).
## Formalization Notes
`eq:approxN2` prints `ξ_{N,k}` for `ξ_{N,i}`; `eq:approxNevolution` prints entrywise reciprocal
for `(γ K)⁻¹`; `eq:standardApprox` omits `1/M` on `E_M`; Intro and `eq:powerFunction` omit `√`;
Section 4 (`eq:powerBound`) writes `‖G‖_{H_S}` for `‖w‖_{L²}` and `‖x - ξ‖₂²` in Matérn-3/2,
which fails PSD for every `β > 0`. -/

public section
noncomputable section
open Filter Matrix MeasureTheory Set
open scoped InnerProductSpace Real Topology
namespace Papers.arxiv_2209_03804
variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

private lemma kernel_symm (x y : X) : RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  rw [← inner_kerFun_one H x y, real_inner_comm, inner_kerFun_one]
private lemma nodalSubspace_eq_sampleSubspace {J : Type*} (ξ : J → X) :
    RKHS.nodalSubspace H ξ = RKHS.sampleSubspace H ξ := by
  rw [RKHS.nodalSubspace_def, RKHS.sampleSubspace_def]
/-- Completeness of the finite-dimensional nodal subspace `RKHS.nodalSubspace H ξ`. -/
scoped instance instCompleteSpaceNodalSubspace {J : Type*} [Finite J] (ξ : J → X) :
    CompleteSpace (RKHS.nodalSubspace H ξ) :=
  have : FiniteDimensional ℝ (RKHS.nodalSubspace H ξ) :=
    (nodalSubspace_eq_sampleSubspace H ξ) ▸ inferInstance; FiniteDimensional.completeSpace ℝ _

/-! ### Section 1: Approximation Method (1) and Quadrature -/
section Method1
variable {N Nw : ℕ} (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) (ξ : Fin N → X)
/-- The `N × N` system matrix for Approximation Method (1). -/
def method1Matrix : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
  (∫ τ in Set.Icc 0 t, RKHS.kernel H (ξ j) (φ τ) 1 * RKHS.kernel H (φ τ) (ξ i) 1 ∂ν) +
    γ * RKHS.kernel H (ξ j) (ξ i) 1
theorem method1Matrix_def : method1Matrix H φ ν γ t ξ = Matrix.of fun i j ↦
    (∫ τ in Set.Icc 0 t, RKHS.kernel H (ξ j) (φ τ) 1 * RKHS.kernel H (φ τ) (ξ i) 1 ∂ν) +
      γ * RKHS.kernel H (ξ j) (ξ i) 1 := by rfl
@[simp] theorem method1Matrix_apply (i j : Fin N) : method1Matrix H φ ν γ t ξ i j =
    (∫ τ in Set.Icc 0 t, RKHS.kernel H (ξ j) (φ τ) 1 * RKHS.kernel H (φ τ) (ξ i) 1 ∂ν) +
      γ * RKHS.kernel H (ξ j) (ξ i) 1 := by rfl
/-- Right-hand side vector for Approximation Method (1) with `y(τ) = G(φ(τ))`. -/
def method1Rhs (G : H) : Fin N → ℝ :=
  fun i ↦ ∫ τ in Set.Icc 0 t, RKHS.kernel H (ξ i) (φ τ) 1 * G (φ τ) ∂ν
theorem method1Rhs_def (G : H) : method1Rhs H φ ν t ξ G =
    fun i ↦ ∫ τ in Set.Icc 0 t, RKHS.kernel H (ξ i) (φ τ) 1 * G (φ τ) ∂ν := by rfl
@[simp] theorem method1Rhs_apply (G : H) (i : Fin N) : method1Rhs H φ ν t ξ G i =
    ∫ τ in Set.Icc 0 t, RKHS.kernel H (ξ i) (φ τ) 1 * G (φ τ) ∂ν := by rfl
theorem method1Matrix_mulVec_apply
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (α : Fin N → ℝ)
    (i : Fin N) : (method1Matrix H φ ν γ t ξ *ᵥ α) i =
      ⟪trajRegOp H φ ν γ t (RKHS.kernelLinComb H ξ α), RKHS.kerFun H (ξ i) 1⟫_ℝ := by
  rw [RKHS.kernelLinComb_def, map_sum, sum_inner, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_left, RCLike.conj_to_real, inner_trajRegOp, inner_trajOp H hInt,
    inner_kerFun_one, mul_comm (method1Matrix H φ ν γ t ξ i j), method1Matrix_apply]
  congr 2; exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
    rw [RKHS.kerFun_apply, RKHS.kerFun_apply, kernel_symm H (φ τ) (ξ j)]
theorem method1Rhs_apply_eq_inner
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (G : H) (i : Fin N) :
    method1Rhs H φ ν t ξ G i = ⟪trajOp H φ ν 0 t G, RKHS.kerFun H (ξ i) 1⟫_ℝ := by
  rw [inner_trajOp H hInt, method1Rhs_apply]; exact setIntegral_congr_fun measurableSet_Icc
    fun τ _ ↦ by rw [RKHS.kerFun_apply, kernel_symm, mul_comm]
/-- Method (1) normal equation holds iff the weak Galerkin equation holds on `nodalSubspace`. -/
theorem method1Matrix_mulVec_eq_iff_weak_eq
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (α : Fin N → ℝ)
    (G : H) : method1Matrix H φ ν γ t ξ *ᵥ α = method1Rhs H φ ν t ξ G ↔
      ∀ v ∈ RKHS.nodalSubspace H ξ,
        ⟪trajRegOp H φ ν γ t (RKHS.kernelLinComb H ξ α), v⟫_ℝ = ⟪trajOp H φ ν 0 t G, v⟫_ℝ := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · rw [RKHS.nodalSubspace_def] at hv; induction hv using Submodule.span_induction with
    | mem _ hu =>
        obtain ⟨i, rfl⟩ := hu; have hi := congrFun h i
        rwa [method1Matrix_mulVec_apply H φ ν γ t ξ hInt α i,
          method1Rhs_apply_eq_inner H φ ν t ξ hInt G i] at hi
    | zero => simp
    | add _ _ _ _ hu hw => simp only [inner_add_right, hu, hw]
    | smul _ _ _ hu => simp only [real_inner_smul_right, hu]
  · rw [method1Matrix_mulVec_apply H φ ν γ t ξ hInt α i, method1Rhs_apply_eq_inner H φ ν t ξ
      hInt G i]; exact h _ (RKHS.kerFun_mem_nodalSubspace ξ i)
/-- Method (1) linear system holds iff `kernelLinComb H ξ α` equals `galerkinRegressor`. -/
theorem kernelLinComb_eq_galerkinRegressor_iff
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (α : Fin N → ℝ) (G : H) :
    method1Matrix H φ ν γ t ξ *ᵥ α = method1Rhs H φ ν t ξ G ↔ RKHS.kernelLinComb H ξ α =
      (galerkinRegressor H φ ν γ t hInt hγ (RKHS.nodalSubspace H ξ) G : H) := by
  rw [method1Matrix_mulVec_eq_iff_weak_eq H φ ν γ t ξ hInt α G]
  refine ⟨fun h ↦ congrArg Subtype.val <| galerkinRegressor_unique_weak_eq H hInt hγ _ G
    (u := ⟨RKHS.kernelLinComb H ξ α, (nodalSubspace_eq_sampleSubspace H ξ).symm ▸
      RKHS.kernelLinComb_mem_sampleSubspace H ξ α⟩) fun v ↦ h v.1 v.2, fun h v hv ↦ ?_⟩
  rw [h]; exact galerkinRegressor_weak_eq H hInt hγ (RKHS.nodalSubspace H ξ) G ⟨v, hv⟩
/-- There always exists a coefficient vector `α` solving the Method (1) linear system. -/
theorem exists_method1Matrix_mulVec_eq
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) (G : H) :
    ∃ α : Fin N → ℝ, method1Matrix H φ ν γ t ξ *ᵥ α = method1Rhs H φ ν t ξ G ∧
      RKHS.kernelLinComb H ξ α =
        (galerkinRegressor H φ ν γ t hInt hγ (RKHS.nodalSubspace H ξ) G : H) := by
  have hmem : (galerkinRegressor H φ ν γ t hInt hγ (RKHS.nodalSubspace H ξ) G : H) ∈
      RKHS.sampleSubspace H ξ := (nodalSubspace_eq_sampleSubspace H ξ) ▸ Submodule.coe_mem _
  obtain ⟨α, hα⟩ := RKHS.mem_sampleSubspace_iff_exists_kernelLinComb.mp hmem
  exact ⟨α, (kernelLinComb_eq_galerkinRegressor_iff H φ ν γ t ξ hInt hγ α G).mpr hα, hα⟩
theorem method1Matrix_isSymm : (method1Matrix H φ ν γ t ξ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, method1Matrix_apply]
  rw [kernel_symm H (ξ i) (ξ j)]; congr 1; exact setIntegral_congr_fun measurableSet_Icc
    fun τ _ ↦ by rw [mul_comm, kernel_symm H (ξ i) (φ τ), kernel_symm H (φ τ) (ξ j)]
theorem dotProduct_method1Matrix_mulVec
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (α : Fin N → ℝ) :
    α ⬝ᵥ (method1Matrix H φ ν γ t ξ *ᵥ α) =
      ⟪trajRegOp H φ ν γ t (RKHS.kernelLinComb H ξ α), RKHS.kernelLinComb H ξ α⟫_ℝ := by
  rw [dotProduct]; nth_rw 2 [RKHS.kernelLinComb_def]; rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [method1Matrix_mulVec_apply H φ ν γ t ξ hInt α i, real_inner_smul_right]
theorem method1Matrix_posSemidef
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 ≤ γ) :
    (method1Matrix H φ ν γ t ξ).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  (Matrix.isHermitian_iff_isSymm.mpr (method1Matrix_isSymm H φ ν γ t ξ)) fun α ↦ by
  rw [star_trivial, dotProduct_method1Matrix_mulVec H φ ν γ t ξ hInt α, inner_trajRegOp,
    real_inner_self_eq_norm_sq]
  exact add_nonneg (inner_trajOp_self_nonneg H hInt _) (mul_nonneg hγ (sq_nonneg _))
theorem method1Matrix_posDef (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (hK : (RKHS.sampleGramMatrix H ξ).PosDef) :
    (method1Matrix H φ ν γ t ξ).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
  (Matrix.isHermitian_iff_isSymm.mpr (method1Matrix_isSymm H φ ν γ t ξ)) fun α hα ↦ by
  rw [star_trivial, dotProduct_method1Matrix_mulVec H φ ν γ t ξ hInt α, inner_trajRegOp,
    real_inner_self_eq_norm_sq, RKHS.norm_sq_kernelLinComb]
  exact add_pos_of_nonneg_of_pos (inner_trajOp_self_nonneg H hInt _)
    (mul_pos hγ (by simpa [star_trivial] using hK.dotProduct_mulVec_pos hα))
/-- Unique inverse solution of the Method (1) system when `sampleGramMatrix H ξ` is `PosDef`. -/
theorem existsUnique_method1Matrix_mulVec_eq
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (hK : (RKHS.sampleGramMatrix H ξ).PosDef) (G : H) :
    (∃! α : Fin N → ℝ, method1Matrix H φ ν γ t ξ *ᵥ α = method1Rhs H φ ν t ξ G) ∧
      ∀ α : Fin N → ℝ, method1Matrix H φ ν γ t ξ *ᵥ α = method1Rhs H φ ν t ξ G →
        α = (method1Matrix H φ ν γ t ξ)⁻¹ *ᵥ method1Rhs H φ ν t ξ G := by
  have hunit : IsUnit (method1Matrix H φ ν γ t ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (method1Matrix_posDef H φ ν γ t ξ hInt hγ hK).isUnit
  have huniq : ∀ α : Fin N → ℝ,
      method1Matrix H φ ν γ t ξ *ᵥ α = method1Rhs H φ ν t ξ G →
        α = (method1Matrix H φ ν γ t ξ)⁻¹ *ᵥ method1Rhs H φ ν t ξ G := by
    intro α hα
    calc
      α = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ α := (Matrix.one_mulVec α).symm
      _ = ((method1Matrix H φ ν γ t ξ)⁻¹ * method1Matrix H φ ν γ t ξ) *ᵥ α := by
        rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (method1Matrix H φ ν γ t ξ)⁻¹ *ᵥ method1Rhs H φ ν t ξ G := by
        rw [← Matrix.mulVec_mulVec, hα]
  refine ⟨⟨(method1Matrix H φ ν γ t ξ)⁻¹ *ᵥ method1Rhs H φ ν t ξ G, ?_, fun _ h ↦ huniq _ h⟩,
    huniq⟩
  dsimp only
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-! ### Quadrature Approximation -/
variable {φ ν t}
/-- Cross-kernel matrix `k(ξ_i, η_k)` between centers `ξ` and quadrature nodes `η`. -/
def quadCrossMatrix (η : Fin Nw → X) : Matrix (Fin N) (Fin Nw) ℝ :=
  Matrix.of fun i k ↦ RKHS.kernel H (ξ i) (η k) 1
theorem quadCrossMatrix_def (η : Fin Nw → X) :
    quadCrossMatrix H ξ η = Matrix.of fun i k ↦ RKHS.kernel H (ξ i) (η k) 1 := by rfl
@[simp] theorem quadCrossMatrix_apply (η : Fin Nw → X) (i : Fin N) (k : Fin Nw) :
    quadCrossMatrix H ξ η i k = RKHS.kernel H (ξ i) (η k) 1 := by rfl
/-- Quadrature approximation matrix `B W Bᵀ + γ K`. -/
def quadApproxMatrix (η : Fin Nw → X) (w : Fin Nw → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  quadCrossMatrix H ξ η * Matrix.diagonal w * (quadCrossMatrix H ξ η)ᵀ +
    γ • RKHS.sampleGramMatrix H ξ
theorem quadApproxMatrix_def (η : Fin Nw → X) (w : Fin Nw → ℝ) : quadApproxMatrix H γ ξ η w =
    quadCrossMatrix H ξ η * Matrix.diagonal w * (quadCrossMatrix H ξ η)ᵀ +
      γ • RKHS.sampleGramMatrix H ξ := by rfl
@[simp] theorem quadApproxMatrix_apply (η : Fin Nw → X) (w : Fin Nw → ℝ) (i j : Fin N) :
    quadApproxMatrix H γ ξ η w i j =
      (∑ k : Fin Nw, w k * RKHS.kernel H (ξ j) (η k) 1 * RKHS.kernel H (η k) (ξ i) 1) +
        γ * RKHS.kernel H (ξ j) (ξ i) 1 := by
  simp only [quadApproxMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, quadCrossMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    RKHS.sampleGramMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; rw [kernel_symm H (ξ j) (ξ i)]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [kernel_symm H (ξ j) (η k), kernel_symm H (η k) (ξ i)]; ring
theorem quadApproxMatrix_self (w : Fin N → ℝ) : quadApproxMatrix H γ ξ ξ w =
    RKHS.sampleGramMatrix H ξ * Matrix.diagonal w * RKHS.sampleGramMatrix H ξ +
      γ • RKHS.sampleGramMatrix H ξ := by
  rw [quadApproxMatrix_def, show quadCrossMatrix H ξ ξ = RKHS.sampleGramMatrix H ξ by ext; simp,
    (RKHS.sampleGramMatrix_isSymm H ξ).eq]
/-- Quadrature right-hand side vector `B *ᵥ (w * y)`. -/
def quadApproxRhs (η : Fin Nw → X) (w y : Fin Nw → ℝ) : Fin N → ℝ :=
  quadCrossMatrix H ξ η *ᵥ (fun k ↦ w k * y k)
theorem quadApproxRhs_def (η : Fin Nw → X) (w y : Fin Nw → ℝ) :
    quadApproxRhs H ξ η w y = quadCrossMatrix H ξ η *ᵥ (fun k ↦ w k * y k) := by rfl
@[simp] theorem quadApproxRhs_apply (η : Fin Nw → X) (w y : Fin Nw → ℝ) (i : Fin N) :
    quadApproxRhs H ξ η w y i = ∑ k : Fin Nw, w k * RKHS.kernel H (ξ i) (η k) 1 * y k := by
  rw [quadApproxRhs_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [quadCrossMatrix_apply]; ring
private lemma inner_kernelLinComb (α β : Fin N → ℝ) :
    ⟪RKHS.kernelLinComb H ξ α, RKHS.kernelLinComb H ξ β⟫_ℝ =
      β ⬝ᵥ (RKHS.sampleGramMatrix H ξ *ᵥ α) := by
  rw [dotProduct]; nth_rw 2 [RKHS.kernelLinComb_def]; rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, real_inner_comm,
    RKHS.kerFun_inner, Real.inner_apply, one_mul, RKHS.kernelLinComb_apply_sample, mul_comm]
private lemma quadCrossMatrix_transpose_mulVec (η : Fin Nw → X) (α : Fin N → ℝ) :
    (quadCrossMatrix H ξ η)ᵀ *ᵥ α = fun k ↦ RKHS.kernelLinComb H ξ α (η k) := by
  ext k; rw [Matrix.mulVec, dotProduct, RKHS.kernelLinComb_apply]; exact Finset.sum_congr rfl
    fun i _ ↦ by rw [Matrix.transpose_apply, quadCrossMatrix_apply, kernel_symm, mul_comm]
theorem dotProduct_quadApproxMatrix_mulVec (η : Fin Nw → X) (w : Fin Nw → ℝ) (α β : Fin N → ℝ) :
    β ⬝ᵥ (quadApproxMatrix H γ ξ η w *ᵥ α) =
      (∑ k : Fin Nw, w k * RKHS.kernelLinComb H ξ α (η k) * RKHS.kernelLinComb H ξ β (η k)) +
        γ * ⟪RKHS.kernelLinComb H ξ α, RKHS.kernelLinComb H ξ β⟫_ℝ := by
  rw [quadApproxMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, inner_kernelLinComb, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    quadCrossMatrix_transpose_mulVec, quadCrossMatrix_transpose_mulVec]
  congr 1; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
theorem quadApproxMatrix_isSymm (η : Fin Nw → X) (w : Fin Nw → ℝ) :
    (quadApproxMatrix H γ ξ η w).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, quadApproxMatrix_apply]
  rw [kernel_symm H (ξ i) (ξ j)]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [kernel_symm H (ξ i) (η k), kernel_symm H (η k) (ξ j)]; ring
theorem quadApproxMatrix_posSemidef (η : Fin Nw → X) {w : Fin Nw → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hγ : 0 ≤ γ) : (quadApproxMatrix H γ ξ η w).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (quadApproxMatrix_isSymm H γ ξ η w)) fun α ↦ by
  rw [star_trivial, dotProduct_quadApproxMatrix_mulVec H γ ξ η w α α, real_inner_self_eq_norm_sq]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_assoc (w k) _ _ ▸ mul_nonneg (hw k)
    (mul_self_nonneg _)) (mul_nonneg hγ (sq_nonneg _))
theorem quadApproxMatrix_posDef (η : Fin Nw → X) {w : Fin Nw → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hγ : 0 < γ) (hK : (RKHS.sampleGramMatrix H ξ).PosDef) :
    (quadApproxMatrix H γ ξ η w).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
  (Matrix.isHermitian_iff_isSymm.mpr (quadApproxMatrix_isSymm H γ ξ η w)) fun α hα ↦ by
  rw [star_trivial, dotProduct_quadApproxMatrix_mulVec H γ ξ η w α α, real_inner_self_eq_norm_sq,
    RKHS.norm_sq_kernelLinComb]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ mul_assoc (w k) _ _ ▸ mul_nonneg
    (hw k) (mul_self_nonneg _))
    (mul_pos hγ (by simpa [star_trivial] using hK.dotProduct_mulVec_pos hα))
/-- Quadrature error functional `(1/2) ∑ k, w k * (y k - g_α(η k))² + (1/2) γ ‖g_α‖²`. -/
def quadErrorFunctional (η : Fin Nw → X) (w y : Fin Nw → ℝ) (α : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ k : Fin Nw, w k * (y k - RKHS.kernelLinComb H ξ α (η k)) ^ 2) +
    (1 / 2 : ℝ) * γ * ‖RKHS.kernelLinComb H ξ α‖ ^ 2
theorem quadErrorFunctional_def (η : Fin Nw → X) (w y : Fin Nw → ℝ) (α : Fin N → ℝ) :
    quadErrorFunctional H γ ξ η w y α =
      (1 / 2 : ℝ) * (∑ k : Fin Nw, w k * (y k - RKHS.kernelLinComb H ξ α (η k)) ^ 2) +
        (1 / 2 : ℝ) * γ * ‖RKHS.kernelLinComb H ξ α‖ ^ 2 := by rfl
private lemma quadErrorFunctional_add (η : Fin Nw → X) (w y : Fin Nw → ℝ) (α δ : Fin N → ℝ) :
    quadErrorFunctional H γ ξ η w y (α + δ) = quadErrorFunctional H γ ξ η w y α +
      δ ⬝ᵥ (quadApproxMatrix H γ ξ η w *ᵥ α - quadApproxRhs H ξ η w y) +
      (1 / 2 : ℝ) * (δ ⬝ᵥ (quadApproxMatrix H γ ξ η w *ᵥ δ)) := by
  have hsum : ∑ k : Fin Nw, w k * (y k - RKHS.kernelLinComb H ξ (α + δ) (η k)) ^ 2 =
      (∑ k : Fin Nw, w k * (y k - RKHS.kernelLinComb H ξ α (η k)) ^ 2) + 2 *
        ((∑ k, w k * RKHS.kernelLinComb H ξ α (η k) * RKHS.kernelLinComb H ξ δ (η k)) -
          ∑ k, RKHS.kernelLinComb H ξ δ (η k) * (w k * y k)) +
        ∑ k, w k * RKHS.kernelLinComb H ξ δ (η k) * RKHS.kernelLinComb H ξ δ (η k) := by
    simp_rw [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [RKHS.kernelLinComb_add, RKHS.coe_add, Pi.add_apply]; ring
  rw [quadErrorFunctional_def, quadErrorFunctional_def, hsum, dotProduct_sub,
    dotProduct_quadApproxMatrix_mulVec H γ ξ η w α δ, quadApproxRhs_def,
    dotProduct_quadApproxMatrix_mulVec H γ ξ η w δ δ, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, quadCrossMatrix_transpose_mulVec, dotProduct,
    RKHS.kernelLinComb_add, norm_add_sq_real, real_inner_self_eq_norm_sq]; ring
/-- First-order optimality: `α` minimizes `quadErrorFunctional` iff `M *ᵥ α = rhs`. -/
theorem isMinOn_quadErrorFunctional_iff (η : Fin Nw → X) {w : Fin Nw → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hγ : 0 ≤ γ) (y : Fin Nw → ℝ) (α : Fin N → ℝ) :
    IsMinOn (quadErrorFunctional H γ ξ η w y) Set.univ α ↔
      quadApproxMatrix H γ ξ η w *ᵥ α = quadApproxRhs H ξ η w y := by
  refine ⟨fun hmin ↦ ?_, fun heq β _ ↦ ?_⟩
  · set r := quadApproxMatrix H γ ξ η w *ᵥ α - quadApproxRhs H ξ η w y
    set q := r ⬝ᵥ (quadApproxMatrix H γ ξ η w *ᵥ r); set t : ℝ := -(r ⬝ᵥ r) / (q + 1)
    have hq : 0 ≤ q := by simpa [q, star_trivial] using
      (quadApproxMatrix_posSemidef H γ ξ η hw hγ).dotProduct_mulVec_nonneg r
    have hle : _ ≤ _ := hmin (Set.mem_univ (α + t • r)); rw [quadErrorFunctional_add] at hle
    simp only [smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul] at hle
    have hval : t * (r ⬝ᵥ r) + (1 / 2 : ℝ) * (t * (t * q)) =
        -((r ⬝ᵥ r) ^ 2) * (q + 2) / (2 * (q + 1) ^ 2) := by
      dsimp [t]; field_simp [show q + 1 ≠ 0 by linarith]; ring
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q + 1) ^ 2)).mp (by linarith [hval])
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [mul_nonneg (sq_nonneg (r ⬝ᵥ r)) hq]) (sq_nonneg _))))
  · have hq : 0 ≤ (β - α) ⬝ᵥ (quadApproxMatrix H γ ξ η w *ᵥ (β - α)) := by
      simpa [star_trivial] using
        (quadApproxMatrix_posSemidef H γ ξ η hw hγ).dotProduct_mulVec_nonneg (β - α)
    have hle := quadErrorFunctional_add H γ ξ η w y α (β - α)
    rw [add_sub_cancel, heq, sub_self, dotProduct_zero, add_zero] at hle
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) hq)).trans_eq hle.symm
/-- Unique inverse minimizer of `quadErrorFunctional` when `sampleGramMatrix` is `PosDef`. -/
theorem quadApprox_unique_minimizer (η : Fin Nw → X) {w : Fin Nw → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hγ : 0 < γ) (hK : (RKHS.sampleGramMatrix H ξ).PosDef) (y : Fin Nw → ℝ) :
    (∃! α : Fin N → ℝ, IsMinOn (quadErrorFunctional H γ ξ η w y) Set.univ α) ∧
      ∀ α : Fin N → ℝ, IsMinOn (quadErrorFunctional H γ ξ η w y) Set.univ α →
        α = (quadApproxMatrix H γ ξ η w)⁻¹ *ᵥ quadApproxRhs H ξ η w y := by
  have hunit : IsUnit (quadApproxMatrix H γ ξ η w).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (quadApproxMatrix_posDef H γ ξ η hw hγ hK).isUnit
  have huniq : ∀ α : Fin N → ℝ,
      IsMinOn (quadErrorFunctional H γ ξ η w y) Set.univ α →
        α = (quadApproxMatrix H γ ξ η w)⁻¹ *ᵥ quadApproxRhs H ξ η w y := by
    intro α hα
    have hmul : quadApproxMatrix H γ ξ η w *ᵥ α = quadApproxRhs H ξ η w y :=
      (isMinOn_quadErrorFunctional_iff H γ ξ η hw hγ.le y α).mp hα
    calc
      α = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ α := (Matrix.one_mulVec α).symm
      _ = ((quadApproxMatrix H γ ξ η w)⁻¹ * quadApproxMatrix H γ ξ η w) *ᵥ α := by
        rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (quadApproxMatrix H γ ξ η w)⁻¹ *ᵥ quadApproxRhs H ξ η w y := by
        rw [← Matrix.mulVec_mulVec, hmul]
  refine ⟨⟨(quadApproxMatrix H γ ξ η w)⁻¹ *ᵥ quadApproxRhs H ξ η w y, ?_, fun _ h ↦ huniq _ h⟩,
    huniq⟩
  dsimp only
  rw [isMinOn_quadErrorFunctional_iff H γ ξ η hw hγ.le y, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
end Method1

/-! ### Section 2: Approximation Method (2) -/
section Method2
variable {N : ℕ} (ξ : Fin N → X)
/-- Nodal kernel evaluation vector `k(S_N, x) := (k(ξ_i, x))_{i=1}^N`. -/
def method2VecKernel (x : X) : Fin N → ℝ := fun i ↦ RKHS.kernel H (ξ i) x 1
theorem method2VecKernel_def (x : X) :
    method2VecKernel H ξ x = fun i ↦ RKHS.kernel H (ξ i) x 1 := by rfl
@[simp] theorem method2VecKernel_apply (x : X) (i : Fin N) :
    method2VecKernel H ξ x i = RKHS.kernel H (ξ i) x 1 := by rfl
theorem dotProduct_method2VecKernel_eq_kernelLinComb (α : Fin N → ℝ) (x : X) :
    α ⬝ᵥ method2VecKernel H ξ x = RKHS.kernelLinComb H ξ α x := by
  rw [dotProduct, RKHS.kernelLinComb_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [method2VecKernel_apply, kernel_symm]
/-- Integral formulation of Approximation Method (2) on `[0, T]`. -/
def Method2IntegralSol (φ : ℝ → X) (y : ℝ → ℝ) (γ : ℝ) (α : ℝ → Fin N → ℝ) (T : ℝ) : Prop :=
  0 ≤ T ∧ ContinuousOn α (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
    (∫ τ in (0 : ℝ)..t, (α τ ⬝ᵥ method2VecKernel H ξ (φ τ)) • method2VecKernel H ξ (φ τ)) +
      γ • (RKHS.sampleGramMatrix H ξ *ᵥ α t) = ∫ τ in (0 : ℝ)..t, y τ • method2VecKernel H ξ (φ τ)
theorem method2IntegralSol_def (φ : ℝ → X) (y : ℝ → ℝ) (γ : ℝ) (α : ℝ → Fin N → ℝ) (T : ℝ) :
    Method2IntegralSol H ξ φ y γ α T ↔ 0 ≤ T ∧ ContinuousOn α (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
      (∫ τ in (0 : ℝ)..t, (α τ ⬝ᵥ method2VecKernel H ξ (φ τ)) • method2VecKernel H ξ (φ τ)) +
        γ • (RKHS.sampleGramMatrix H ξ *ᵥ α t) =
        ∫ τ in (0 : ℝ)..t, y τ • method2VecKernel H ξ (φ τ) := by rfl
/-- ODE formulation of Approximation Method (2) on `[0, T]` with initial condition `α 0 = 0`. -/
def Method2ODESol (φ : ℝ → X) (y : ℝ → ℝ) (γ : ℝ) (α : ℝ → Fin N → ℝ) (T : ℝ) : Prop :=
  0 ≤ T ∧ α 0 = 0 ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt α ((γ • RKHS.sampleGramMatrix H ξ)⁻¹ *ᵥ
    ((y t - α t ⬝ᵥ method2VecKernel H ξ (φ t)) • method2VecKernel H ξ (φ t))) (Set.Icc 0 T) t
theorem method2ODESol_def (φ : ℝ → X) (y : ℝ → ℝ) (γ : ℝ) (α : ℝ → Fin N → ℝ) (T : ℝ) :
    Method2ODESol H ξ φ y γ α T ↔ 0 ≤ T ∧ α 0 = 0 ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt α
      ((γ • RKHS.sampleGramMatrix H ξ)⁻¹ *ᵥ ((y t - α t ⬝ᵥ method2VecKernel H ξ (φ t)) •
        method2VecKernel H ξ (φ t))) (Set.Icc 0 T) t := by rfl
theorem Method2ODESol.hasDerivAt_of_mem_Ioo {φ : ℝ → X} {y : ℝ → ℝ} {γ : ℝ}
    {α : ℝ → Fin N → ℝ} {T t : ℝ} (h : Method2ODESol H ξ φ y γ α T) (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt α ((γ • RKHS.sampleGramMatrix H ξ)⁻¹ *ᵥ
      ((y t - α t ⬝ᵥ method2VecKernel H ξ (φ t)) • method2VecKernel H ξ (φ t))) t :=
  (h.2.2 t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
private lemma isUnit_smul_matrix {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M)
    {γ : ℝ} (hγ : γ ≠ 0) : IsUnit (γ • M) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]; simpa using
    (pow_ne_zero (Fintype.card (Fin N)) hγ).isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).mp hM)
private lemma intervalIntegrable_of_Icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {T u : ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) (hu : u ∈ Set.Icc 0 T) :
    IntervalIntegrable g volume 0 u :=
  (hg.mono (Set.uIcc_of_le hu.1 ▸ Set.Icc_subset_Icc_right hu.2)).intervalIntegrable
/-- FTC equivalence for Method (2): the Volterra integral equation holds iff the ODE holds. -/
theorem method2IntegralSol_iff_method2ODESol [TopologicalSpace X]
    (hk : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1) {φ : ℝ → X} {y : ℝ → ℝ} {γ : ℝ}
    {α : ℝ → Fin N → ℝ} {T : ℝ} (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hy : ContinuousOn y (Set.Icc 0 T)) (hγ : γ ≠ 0) (hK : IsUnit (RKHS.sampleGramMatrix H ξ)) :
    Method2IntegralSol H ξ φ y γ α T ↔ Method2ODESol H ξ φ y γ α T := by
  set M := γ • RKHS.sampleGramMatrix H ξ
  have hMinv : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_smul_matrix hK hγ)
  let v := fun τ ↦ method2VecKernel H ξ (φ τ); let f := fun τ ↦ (y τ - α τ ⬝ᵥ v τ) • v τ
  have hv : ContinuousOn v (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun _ ↦ hk.comp_continuousOn (continuousOn_const.prodMk hφ)
  have hdot (β) (hβ : ContinuousOn β (Set.Icc 0 T)) : ContinuousOn (fun τ ↦ β τ ⬝ᵥ v τ)
      (Set.Icc 0 T) := continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hβ).mul ((continuous_apply i).comp_continuousOn hv)
  have hInv {a b} (hab : M *ᵥ a = b) : a = M⁻¹ *ᵥ b := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMinv] using congrArg (M⁻¹ *ᵥ ·) hab
  have hSub {u} (hα : ContinuousOn α (Set.Icc 0 T)) (hu : u ∈ Set.Icc 0 T) :
      (∫ τ in (0 : ℝ)..u, y τ • v τ) - ∫ τ in (0 : ℝ)..u, (α τ ⬝ᵥ v τ) • v τ =
        ∫ τ in (0 : ℝ)..u, f τ := (intervalIntegral.integral_sub
    (intervalIntegrable_of_Icc (hy.smul hv) hu) (intervalIntegrable_of_Icc
      ((hdot α hα).smul hv) hu)).symm.trans (intervalIntegral.integral_congr fun τ _ ↦
        (sub_smul (y τ) (α τ ⬝ᵥ v τ) (v τ)).symm)
  refine ⟨fun ⟨hT, hα, hint⟩ ↦ ⟨hT, ?_, fun t ht ↦ ?_⟩,
      fun ⟨hT, hα0, hderiv⟩ ↦ ⟨hT, fun t ht ↦ (hderiv t ht).continuousWithinAt, fun t ht ↦ ?_⟩⟩
  · have h0 := hint 0 ⟨le_rfl, hT⟩
    simp only [intervalIntegral.integral_same, zero_add, ← Matrix.smul_mulVec] at h0
    simpa [Matrix.mulVec_zero] using hInv h0
  · have hf : ContinuousOn f (Set.Icc 0 T) := (hy.sub (hdot α hα)).smul hv
    have hF : ∀ u ∈ Set.Icc 0 T, α u = M⁻¹ *ᵥ (∫ τ in (0 : ℝ)..u, f τ) := fun u hu ↦
      hInv (by rw [← hSub hα hu, Matrix.smul_mulVec]; exact eq_sub_of_add_eq' (hint u hu))
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
    exact (M⁻¹.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc 0 T)
        (intervalIntegrable_of_Icc hf ht) (hf.stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Icc t) (hf t ht))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall hF) (hF t ht)
  · have hα : ContinuousOn α (Set.Icc 0 T) := fun u hu ↦ (hderiv u hu).continuousWithinAt
    have hg : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt (fun s ↦ M *ᵥ α s) (f τ) τ := fun τ hτ ↦ by
      have hd := (M.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt τ
        (hderiv τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)).hasDerivAt
          (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
      change HasDerivAt (fun s ↦ M *ᵥ α s) (M *ᵥ (M⁻¹ *ᵥ f τ)) τ at hd
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMinv, Matrix.one_mulVec] at hd
    have hftc : (∫ τ in (0 : ℝ)..t, f τ) = M *ᵥ α t - M *ᵥ α 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((M.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hα).mono
          (Set.Icc_subset_Icc_right ht.2)) hg
        (intervalIntegrable_of_Icc ((hy.sub (hdot α hα)).smul hv) ht)
    rw [hα0, Matrix.mulVec_zero, sub_zero, ← hSub hα ht, sub_eq_iff_eq_add] at hftc
    simpa only [M, v, Matrix.smul_mulVec, add_comm] using hftc.symm
/-- Instantaneous RKHS energy identity along a `Method2ODESol`. -/
theorem hasDerivWithinAt_method2_norm_sq {φ : ℝ → X} {y : ℝ → ℝ} {γ : ℝ} {α : ℝ → Fin N → ℝ}
    {T t : ℝ} (h : Method2ODESol H ξ φ y γ α T) (hγ : γ ≠ 0)
    (hK : IsUnit (RKHS.sampleGramMatrix H ξ)) (G : H) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ‖RKHS.kernelLinComb H ξ (α τ) -
        (RKHS.nodalSubspace H ξ).starProjection G‖ ^ 2)
      (γ⁻¹ * (y t - RKHS.kernelLinComb H ξ (α t) (φ t)) * (RKHS.kernelLinComb H ξ (α t) (φ t) -
        ((RKHS.nodalSubspace H ξ).starProjection G) (φ t))) (Set.Icc 0 T) t := by
  let L : (Fin N → ℝ) →L[ℝ] H :=
    ∑ i : Fin N, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (RKHS.kerFun H (ξ i) 1)
  have hL : ∀ β, L β = RKHS.kernelLinComb H ξ β := fun β ↦ by simp [L, RKHS.kernelLinComb_def]
  set α' := (γ • RKHS.sampleGramMatrix H ξ)⁻¹ *ᵥ
    ((y t - α t ⬝ᵥ method2VecKernel H ξ (φ t)) • method2VecKernel H ξ (φ t))
  have hsq := ((show HasDerivWithinAt (fun τ ↦ RKHS.kernelLinComb H ξ (α τ) -
      (RKHS.nodalSubspace H ξ).starProjection G) (L α') (Set.Icc 0 T) t by
    simpa only [Function.comp_def, hL] using (L.hasFDerivAt.comp_hasDerivWithinAt t
      (h.2.2 t ht)).sub_const ((RKHS.nodalSubspace H ξ).starProjection G)).norm_sq).const_mul
      (1 / 2 : ℝ)
  have hmem : RKHS.kernelLinComb H ξ (α t) - (RKHS.nodalSubspace H ξ).starProjection G ∈
      RKHS.sampleSubspace H ξ := (nodalSubspace_eq_sampleSubspace H ξ) ▸
    (RKHS.nodalSubspace H ξ).sub_mem (nodalSubspace_eq_sampleSubspace H ξ ▸
      RKHS.kernelLinComb_mem_sampleSubspace H ξ (α t))
      ((RKHS.nodalSubspace H ξ).starProjection_apply_mem G)
  obtain ⟨β, hβ⟩ := RKHS.mem_sampleSubspace_iff_exists_kernelLinComb.mp hmem
  have hKmul : RKHS.sampleGramMatrix H ξ *ᵥ α' =
      γ⁻¹ • ((y t - α t ⬝ᵥ method2VecKernel H ξ (φ t)) • method2VecKernel H ξ (φ t)) := by
    rw [← inv_smul_smul₀ hγ (RKHS.sampleGramMatrix H ξ *ᵥ α'), ← Matrix.smul_mulVec]
    dsimp [α']; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_matrix hK hγ)), Matrix.one_mulVec]
  convert hsq using 1; rw [hL α', ← hβ, real_inner_comm, inner_kernelLinComb H ξ α' β, hKmul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_method2VecKernel_eq_kernelLinComb, dotProduct_method2VecKernel_eq_kernelLinComb,
    hβ, RKHS.coe_sub, Pi.sub_apply]; ring
theorem hasDerivWithinAt_method2_norm_sq_of_mem {φ : ℝ → X} {γ : ℝ} {α : ℝ → Fin N → ℝ}
    {T t : ℝ} {G : H} (hG : G ∈ RKHS.nodalSubspace H ξ)
    (h : Method2ODESol H ξ φ (fun τ ↦ G (φ τ)) γ α T) (hγ : γ ≠ 0)
    (hK : IsUnit (RKHS.sampleGramMatrix H ξ)) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ‖RKHS.kernelLinComb H ξ (α τ) - G‖ ^ 2)
      (-(γ⁻¹ * (RKHS.kernelLinComb H ξ (α t) (φ t) - G (φ t)) ^ 2)) (Set.Icc 0 T) t := by
  have hd := hasDerivWithinAt_method2_norm_sq H ξ h hγ hK G ht
  rw [(RKHS.nodalSubspace H ξ).starProjection_eq_self_iff.mpr hG] at hd; convert hd using 2; ring
/-- Error nonincrease along `Method2ODESol`: `t ↦ ‖g_N(t) - G‖²` is antitone on `[0, T]`. -/
theorem antitoneOn_method2_norm_sq {φ : ℝ → X} {γ : ℝ} {α : ℝ → Fin N → ℝ} {T : ℝ} {G : H}
    (hG : G ∈ RKHS.nodalSubspace H ξ) (h : Method2ODESol H ξ φ (fun τ ↦ G (φ τ)) γ α T)
    (hγ : 0 < γ) (hK : IsUnit (RKHS.sampleGramMatrix H ξ)) :
    AntitoneOn (fun τ ↦ ‖RKHS.kernelLinComb H ξ (α τ) - G‖ ^ 2) (Set.Icc 0 T) := by
  have hd : ∀ t ∈ Set.Icc 0 T, _ :=
    fun t ht ↦ hasDerivWithinAt_method2_norm_sq_of_mem H ξ hG h hγ.ne' hK ht
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    fun t _ ↦ neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hγ.le) (sq_nonneg _))
  intro s hs t ht hst; linarith [hanti hs ht hst]
end Method2

/-! ### Section 3: Discrete Empirical Risk Minimization -/
section DiscreteERM
variable {M N Nw : ℕ}
omit [CompleteSpace H] in
/-- Discrete empirical risk functional `E_M(g) := (1/M) ∑ i, (y_i - g(x_i))² + γ normSq(g)`. -/
def discreteEmpiricalRisk (x : Fin M → X) (y : Fin M → ℝ) (normSq : H → ℝ) (γ : ℝ)
    (g : H) : ℝ := (1 / (M : ℝ)) * (∑ i : Fin M, (y i - g (x i)) ^ 2) + γ * normSq g
omit [CompleteSpace H] in
theorem discreteEmpiricalRisk_def (x : Fin M → X) (y : Fin M → ℝ) (normSq : H → ℝ) (γ : ℝ) :
    discreteEmpiricalRisk H x y normSq γ = fun g ↦
      (1 / (M : ℝ)) * (∑ i : Fin M, (y i - g (x i)) ^ 2) + γ * normSq g := by rfl
omit [CompleteSpace H] in
@[simp] theorem discreteEmpiricalRisk_apply (x : Fin M → X) (y : Fin M → ℝ) (normSq : H → ℝ)
    (γ : ℝ) (g : H) : discreteEmpiricalRisk H x y normSq γ g =
      (1 / (M : ℝ)) * (∑ i : Fin M, (y i - g (x i)) ^ 2) + γ * normSq g := by rfl
/-- Normal-equation Gram matrix `B Bᵀ + γ K` from discrete ERM. -/
def ermGramMatrix (ξ : Fin N → X) (x : Fin M → X) (γ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  quadCrossMatrix H ξ x * (quadCrossMatrix H ξ x)ᵀ + γ • RKHS.sampleGramMatrix H ξ
theorem ermGramMatrix_def (ξ : Fin N → X) (x : Fin M → X) (γ : ℝ) : ermGramMatrix H ξ x γ =
    quadCrossMatrix H ξ x * (quadCrossMatrix H ξ x)ᵀ + γ • RKHS.sampleGramMatrix H ξ := by rfl
@[simp] theorem ermGramMatrix_apply (ξ : Fin N → X) (x : Fin M → X) (γ : ℝ) (j k : Fin N) :
    ermGramMatrix H ξ x γ j k =
      (∑ i : Fin M, RKHS.kernel H (ξ k) (x i) 1 * RKHS.kernel H (x i) (ξ j) 1) +
        γ * RKHS.kernel H (ξ k) (ξ j) 1 := by
  rw [show ermGramMatrix H ξ x γ = quadApproxMatrix H γ ξ x (fun _ ↦ 1) by
    rw [ermGramMatrix_def, quadApproxMatrix_def, Matrix.diagonal_one, Matrix.mul_one]]
  simp only [quadApproxMatrix_apply, one_mul]
/-- Right-hand side vector `∑ i, y_i k(ξ_k, x_i)` for discrete ERM. -/
def ermRhs (ξ : Fin N → X) (x : Fin M → X) (y : Fin M → ℝ) : Fin N → ℝ :=
  quadCrossMatrix H ξ x *ᵥ y
theorem ermRhs_def (ξ : Fin N → X) (x : Fin M → X) (y : Fin M → ℝ) :
    ermRhs H ξ x y = quadCrossMatrix H ξ x *ᵥ y := by rfl
@[simp] theorem ermRhs_apply (ξ : Fin N → X) (x : Fin M → X) (y : Fin M → ℝ) (k : Fin N) :
    ermRhs H ξ x y k = ∑ i : Fin M, y i * RKHS.kernel H (ξ k) (x i) 1 := by
  rw [ermRhs_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [quadCrossMatrix_apply, mul_comm]
theorem discreteEmpiricalRisk_eq_two_div_mul_quadErrorFunctional {ξ : Fin N → X} {x : Fin M → X}
    {y : Fin M → ℝ} {γ : ℝ} (hM : 0 < M) (α : Fin N → ℝ) :
    discreteEmpiricalRisk H x y (fun g ↦ ‖g‖ ^ 2) γ (RKHS.kernelLinComb H ξ α) =
      (2 / (M : ℝ)) * quadErrorFunctional H ((M : ℝ) * γ) ξ x (fun _ ↦ 1) y α := by
  rw [discreteEmpiricalRisk_apply, quadErrorFunctional_def]; simp only [one_mul]
  field_simp [Nat.cast_ne_zero.mpr hM.ne']
/-- Discrete ERM optimality over `RKHS.nodalSubspace H ξ` with effective penalty `M * γ`. -/
theorem isMinOn_discreteEmpiricalRisk_nodal_iff {ξ : Fin N → X} {x : Fin M → X}
    {y : Fin M → ℝ} {γ : ℝ} (hM : 0 < M) (hγ : 0 ≤ γ) (α : Fin N → ℝ) :
    IsMinOn (fun β ↦ discreteEmpiricalRisk H x y (fun g ↦ ‖g‖ ^ 2) γ
        (RKHS.kernelLinComb H ξ β)) Set.univ α ↔
      ermGramMatrix H ξ x ((M : ℝ) * γ) *ᵥ α = ermRhs H ξ x y := by
  have h1 : IsMinOn (fun β ↦ discreteEmpiricalRisk H x y (fun g ↦ ‖g‖ ^ 2) γ
      (RKHS.kernelLinComb H ξ β)) Set.univ α ↔
      IsMinOn (quadErrorFunctional H ((M : ℝ) * γ) ξ x (fun _ ↦ 1) y) Set.univ α := by
    simp only [IsMinOn, IsMinFilter, eventually_principal, Set.mem_univ, forall_true_left,
      discreteEmpiricalRisk_eq_two_div_mul_quadErrorFunctional H hM,
      mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 / M)]
  rw [h1, isMinOn_quadErrorFunctional_iff H ((M : ℝ) * γ) ξ x (fun _ ↦ zero_le_one)
    (mul_nonneg (Nat.cast_nonneg M) hγ) y α, quadApproxMatrix_def, ermGramMatrix_def,
    Matrix.diagonal_one, Matrix.mul_one, quadApproxRhs_def, ermRhs_def]; simp only [one_mul]
theorem quadApproxMatrix_const_weights (ξ : Fin N → X) (η : Fin Nw → X) (γ : ℝ) {Δt : ℝ}
    (hΔ : Δt ≠ 0) :
    quadApproxMatrix H γ ξ η (fun _ ↦ Δt) = Δt • ermGramMatrix H ξ η (γ / Δt) := by
  ext i j; simp only [quadApproxMatrix_apply, Matrix.smul_apply, smul_eq_mul, ermGramMatrix_apply,
    mul_add, Finset.mul_sum]; congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [kernel_symm H (ξ j) (η k), kernel_symm H (η k) (ξ i)]; ring
  · field_simp [hΔ]
/-- Equivalence between uniform-weight quadrature Method (1) and discrete ERM. -/
theorem quadApprox_const_weights_iff_erm (ξ : Fin N → X) (η : Fin Nw → X) (y : Fin Nw → ℝ)
    {γ Δt : ℝ} (hΔ : Δt ≠ 0) (α : Fin N → ℝ) :
    quadApproxMatrix H γ ξ η (fun _ ↦ Δt) *ᵥ α = quadApproxRhs H ξ η (fun _ ↦ Δt) y ↔
      ermGramMatrix H ξ η (γ / Δt) *ᵥ α = ermRhs H ξ η y := by
  have hrhs : quadApproxRhs H ξ η (fun _ ↦ Δt) y = Δt • ermRhs H ξ η y := by
    ext i; simp only [quadApproxRhs_apply, Pi.smul_apply, smul_eq_mul, ermRhs_apply,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [quadApproxMatrix_const_weights H ξ η γ hΔ, Matrix.smul_mulVec, hrhs]
  exact ⟨fun h ↦ by simpa [inv_smul_smul₀ hΔ] using congrArg (Δt⁻¹ • ·) h, fun h ↦ by rw [h]⟩
end DiscreteERM

/-! ### Section 4: Power Function Bounds and Numerical Examples -/
section PowerFunction
private lemma powerFunction_eq_norm_sub_starProjection {N : ℕ} (ξ : Fin N → X) (z : X) :
    RKHS.powerFunction H ξ z =
      ‖RKHS.kerFun H z 1 - (RKHS.nodalSubspace H ξ).starProjection (RKHS.kerFun H z 1)‖ := by
  rw [RKHS.powerFunction_def, norm_sub_starProjection_eq_sInf]; congr 1; ext r
  simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨RKHS.kernelLinComb H ξ u, (nodalSubspace_eq_sampleSubspace H ξ).symm ▸
    RKHS.kernelLinComb_mem_sampleSubspace H ξ u⟩, by simpa [RKHS.kernelLinComb_def] using hu⟩,
    fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := RKHS.mem_sampleSubspace_iff_exists_kernelLinComb.mp
    (show (w : H) ∈ RKHS.sampleSubspace H ξ from (nodalSubspace_eq_sampleSubspace H ξ) ▸ w.2)
  rw [← hu, RKHS.kernelLinComb_def] at hw; exact ⟨u, hw⟩
/-- Exact squared power-function identity `P_N(z)² = k(z, z) - k_N(z, z)`. -/
theorem powerFunction_sq_eq {N : ℕ} (ξ : Fin N → X) (z : X) : RKHS.powerFunction H ξ z ^ 2 =
    RKHS.kernel H z z 1 - RKHS.kernel (RKHS.nodalSubspace H ξ) z z 1 := by
  set V := RKHS.nodalSubspace H ξ; set k := RKHS.kerFun H z 1; set p := V.starProjection k
  have horth := V.starProjection_inner_eq_zero k p (V.starProjection_apply_mem k)
  have hpyth := norm_add_sq_real (k - p) p
  rw [sub_add_cancel, horth, mul_zero, add_zero] at hpyth
  have hk_sub : RKHS.kernel V z z 1 = ‖p‖ ^ 2 := by
    have hker := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (RKHS.kernel_submodule (H := H) V z z)
    simp only [ContinuousLinearMap.comp_apply, RKHS.adjoint_kerFun] at hker
    rw [show RKHS.kernel V z z 1 = (V.starProjection k) z from hker,
      show (V.starProjection k) z = ⟪k, p⟫_ℝ by rw [RKHS.kerFun_inner, Real.inner_apply, one_mul],
      show k = (k - p) + p from (sub_add_cancel k p).symm, inner_add_left, horth, zero_add,
      real_inner_self_eq_norm_sq]
  rw [powerFunction_eq_norm_sub_starProjection, hk_sub, ← norm_kerFun_one_sq H z]; linarith
/-- Square-root formula `P_N(z) = √(k(z, z) - k_N(z, z))`. -/
theorem powerFunction_eq_sqrt {N : ℕ} (ξ : Fin N → X) (z : X) : RKHS.powerFunction H ξ z =
    Real.sqrt (RKHS.kernel H z z 1 - RKHS.kernel (RKHS.nodalSubspace H ξ) z z 1) := by
  rw [← powerFunction_sq_eq, Real.sqrt_sq (RKHS.powerFunction_nonneg _ _)]
theorem abs_sub_starProjection_le_powerFunction {N : ℕ} (ξ : Fin N → X) (h : H) (z : X) :
    |(h - (RKHS.nodalSubspace H ξ).starProjection h) z| ≤
      RKHS.powerFunction H ξ z * ‖h - (RKHS.nodalSubspace H ξ).starProjection h‖ ∧
    |(h - (RKHS.nodalSubspace H ξ).starProjection h) z| ≤ RKHS.powerFunction H ξ z * ‖h‖ := by
  have hinterp : ∀ j : Fin N, ((RKHS.nodalSubspace H ξ).starProjection h) (ξ j) = h (ξ j) :=
    fun j ↦ Eq.symm (by
      have h0 := (RKHS.nodalSubspace H ξ).starProjection_inner_eq_zero h _
        (RKHS.kerFun_mem_nodalSubspace ξ j)
      simpa [real_inner_comm, RKHS.kerFun_inner, sub_eq_zero] using h0)
  rw [RKHS.coe_sub, Pi.sub_apply]
  exact ⟨RKHS.abs_sub_apply_le_powerFunction_mul_norm_sub hinterp z,
    RKHS.abs_sub_apply_le_powerFunction_mul_norm
      ((RKHS.nodalSubspace H ξ).starProjection_apply_mem h) hinterp z⟩
/-- Source-condition `L²(S, μ)` orthogonal-projection bound via the power function. -/
theorem norm_sub_starProjection_le_integral_powerFunction [MeasurableSpace X]
    {N : ℕ} (ξ : Fin N → X) {μ : Measure X} {S : Set X} {w : X → ℝ} {h : H}
    (hIntw : IntegrableOn (fun x ↦ w x • RKHS.kerFun H x 1) S μ)
    (hh : h = ∫ x in S, w x • RKHS.kerFun H x 1 ∂μ)
    (hP : MemLp (RKHS.powerFunction H ξ) 2 (μ.restrict S)) (hw : MemLp w 2 (μ.restrict S)) :
    ‖h - (RKHS.nodalSubspace H ξ).starProjection h‖ ≤
      (∫ x in S, RKHS.powerFunction H ξ x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x in S, w x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  set V := RKHS.nodalSubspace H ξ; set e := h - V.starProjection h
  rcases eq_or_lt_of_le (norm_nonneg e) with he0 | he_pos
  · rw [← he0]; positivity
  have he_eval : ∀ x : X, (innerSL ℝ e) (w x • RKHS.kerFun H x 1) = w x * e x := fun x ↦ by
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, RKHS.kerFun_inner,
      Real.inner_apply, one_mul]
  have hsq : ‖e‖ ^ 2 = ∫ x in S, w x * e x ∂μ := by
    have hinner : ‖e‖ ^ 2 = ⟪e, h⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, show e = h - V.starProjection h from rfl, inner_sub_right,
        V.starProjection_inner_eq_zero h _ (V.starProjection_apply_mem h), sub_zero]
    rw [hinner, congrArg (⟪e, ·⟫_ℝ) hh]; change (innerSL ℝ e) _ = _
    rw [← (innerSL ℝ e).integral_comp_comm hIntw]
    exact integral_congr_ae (Filter.Eventually.of_forall he_eval)
  have hmono : ∫ x in S, w x * e x ∂μ ≤ ‖e‖ * ∫ x in S, |w x| * RKHS.powerFunction H ξ x ∂μ := by
    rw [← integral_const_mul]; refine integral_mono (((innerSL ℝ e).integrable_comp hIntw).congr
      (Filter.Eventually.of_forall he_eval)) ((hw.abs.integrable_mul hP).const_mul ‖e‖) fun x ↦
      (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (w x),
        (abs_sub_starProjection_le_powerFunction H ξ h x).1])
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (by constructor <;> norm_num :
      Real.HolderConjugate 2 2) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall (RKHS.powerFunction_nonneg ξ))
    (by change MemLp (|w|) (ENNReal.ofReal 2) (μ.restrict S); simpa using hw.abs)
    (by simpa using hP)
  simp only [Real.rpow_two, sq_abs] at hcs
  refine le_of_mul_le_mul_left (by rw [← sq, hsq]; exact hmono.trans (mul_le_mul_of_nonneg_left
    (by simpa only [one_div, mul_comm] using hcs) he_pos.le)) he_pos
/-- Combined Galerkin–power-function bound on `RKHS.nodalSubspace H ξ`. -/
theorem norm_galerkinRegressor_sub_starProjection_powerBound [MeasurableSpace X]
    {N : ℕ} (ξ : Fin N → X) {kbar : ℝ} (hk_bound : ∀ x, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    {φ : ℝ → X} {ν : Measure ℝ} {γ γ₁ m Δ : ℝ} (hγ : 0 < γ) (hγ₁ : 0 ≤ γ₁) (hm : 0 ≤ m)
    (hΔ : 0 ≤ Δ) (hν : ν (Set.Icc 0 (m * Δ)) ≠ ⊤) (hν_le : ν.real (Set.Icc 0 (m * Δ)) ≤ m * Δ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 (m * Δ)) ν)
    (hPE : ∀ u : RKHS.nodalSubspace H ξ,
      (γ₁ * m + γ) * ‖(u : H)‖ ^ 2 ≤ ⟪trajRegOp H φ ν γ (m * Δ) u, (u : H)⟫_ℝ)
    {μ : Measure X} {S : Set X} {w : X → ℝ} {G : H}
    (hIntw : IntegrableOn (fun x ↦ w x • RKHS.kerFun H x 1) S μ)
    (hG : G = ∫ x in S, w x • RKHS.kerFun H x 1 ∂μ)
    (hP : MemLp (RKHS.powerFunction H ξ) 2 (μ.restrict S)) (hw : MemLp w 2 (μ.restrict S)) :
    ‖(galerkinRegressor H φ ν γ (m * Δ) hInt hγ (RKHS.nodalSubspace H ξ) G : H) -
        (RKHS.nodalSubspace H ξ).starProjection G‖ ≤
      ((kbar ^ 2 * m * Δ) / (γ₁ * m + γ)) * ((∫ x in S, RKHS.powerFunction H ξ x ^ 2 ∂μ) ^
        (1 / 2 : ℝ) * (∫ x in S, w x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) +
        (γ / (γ₁ * m + γ)) * ‖(RKHS.nodalSubspace H ξ).starProjection G‖ := by
  set V := RKHS.nodalSubspace H ξ; set gN := galerkinRegressor H φ ν γ (m * Δ) hInt hγ V G
  set pG := V.starProjection G; set e : V := gN - ⟨pG, V.starProjection_apply_mem G⟩
  have hden : 0 < γ₁ * m + γ := add_pos_of_nonneg_of_pos (mul_nonneg hγ₁ hm) hγ
  have he_eq : ⟪trajRegOp H φ ν γ (m * Δ) (e : H), (e : H)⟫_ℝ =
      ⟪trajOp H φ ν 0 (m * Δ) (G - pG), (e : H)⟫_ℝ - γ * ⟪pG, (e : H)⟫_ℝ := by
    nth_rw 1 [show (e : H) = (gN : H) - pG from rfl]; rw [map_sub, inner_sub_left,
      galerkinRegressor_weak_eq H hInt hγ V G e, inner_trajRegOp, map_sub, inner_sub_left]; ring
  have hbd : (γ₁ * m + γ) * ‖(e : H)‖ ^ 2 ≤
      (kbar ^ 2 * (m * Δ) * ‖G - pG‖ + γ * ‖pG‖) * ‖(e : H)‖ := by
    have h3 : ‖trajOp H φ ν 0 (m * Δ) (G - pG)‖ ≤ kbar ^ 2 * (m * Δ) * ‖G - pG‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((norm_trajOp_le H
        hk_bound hν).trans (mul_le_mul_of_nonneg_left hν_le (sq_nonneg kbar))) (norm_nonneg _))
    nlinarith [norm_nonneg (e : H), he_eq ▸ hPE e,
      (abs_le.mp (abs_real_inner_le_norm (trajOp H φ ν 0 (m * Δ) (G - pG)) e)).2,
      mul_le_mul_of_nonneg_left (neg_le.mp (abs_le.mp (abs_real_inner_le_norm pG (e : H))).1)
        hγ.le]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (norm_sub_starProjection_le_integral_powerFunction H ξ hIntw hG hP hw)
    (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hm) hΔ) hden.le)) le_rfl)
  change ‖(e : H)‖ ≤ _; rcases eq_or_lt_of_le (norm_nonneg (e : H)) with he0 | he_pos
  · rw [← he0]; positivity
  · exact ((le_div_iff₀' hden).mpr (le_of_mul_le_mul_right
      (by simpa [sq, mul_assoc] using hbd) he_pos)).trans_eq (by ring)
end PowerFunction

/-! ### Section 4 Examples: Matérn-3/2, Lorenz Observable, and Sagittal Kinematics -/
section Examples
/-- Canonical Matérn-3/2 kernel on `ℝ²` (`ν = 3/2`, length parameter `a = √3 / β`). -/
def maternThreeHalvesKernel (β : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.maternKernel (3 / 2) (Real.sqrt 3 / β) x y
theorem maternThreeHalvesKernel_def (β : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    maternThreeHalvesKernel β x y = Real.maternKernel (3 / 2) (Real.sqrt 3 / β) x y := by rfl
theorem maternThreeHalvesKernel_eq {β : ℝ} (hβ : 0 < β) (x y : EuclideanSpace ℝ (Fin 2)) :
    maternThreeHalvesKernel β x y =
      (1 + Real.sqrt 3 / β * ‖x - y‖) * Real.exp (-(Real.sqrt 3 / β) * ‖x - y‖) := by
  rw [maternThreeHalvesKernel_def, Real.maternKernel_def, Real.maternCorrelation_three_halves
    (div_pos (Real.sqrt_pos.mpr (by norm_num)) hβ)]
theorem posSemidef_maternThreeHalvesKernel {β : ℝ} (hβ : 0 < β) : Matrix.PosSemidef
    (maternThreeHalvesKernel β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Real.posSemidef_maternKernel (by norm_num) (div_pos (Real.sqrt_pos.mpr (by norm_num)) hβ)
/-- Canonical RKHS on `ℝ²` associated with `maternThreeHalvesKernel β` (`0 < β`). -/
abbrev maternThreeHalvesRKHS {β : ℝ} (hβ : 0 < β) :=
  Real.MaternRKHS (EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 3 / 2)
    (div_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hβ)
theorem kernel_maternThreeHalvesRKHS_one {β : ℝ} (hβ : 0 < β) (x y : EuclideanSpace ℝ (Fin 2)) :
    RKHS.kernel (maternThreeHalvesRKHS hβ) x y 1 = maternThreeHalvesKernel β x y := by
  rw [Real.kernel_maternRKHS_one, maternThreeHalvesKernel_def, Real.maternKernel_def]
/-- As-printed squared-norm Matérn variant using `‖x - y‖²`. -/
def maternPrintedKernel (β : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + Real.sqrt 3 / β * ‖x - y‖ ^ 2) * Real.exp (-(Real.sqrt 3 / β) * ‖x - y‖ ^ 2)
theorem maternPrintedKernel_def (β : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    maternPrintedKernel β x y = (1 + Real.sqrt 3 / β * ‖x - y‖ ^ 2) *
      Real.exp (-(Real.sqrt 3 / β) * ‖x - y‖ ^ 2) := by rfl
/-- The as-printed squared-norm variant `maternPrintedKernel β` fails PSD for every `β > 0`. -/
theorem not_posSemidef_maternPrintedKernel {β : ℝ} (hβ : 0 < β) : ¬ Matrix.PosSemidef
    (maternPrintedKernel β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) := by
  intro hpsd; set a : ℝ := Real.sqrt 3 / β; set s : ℝ := Real.sqrt (1 / (4 * a))
  have hs : a * s ^ 2 = 1 / 4 := by
    have ha : 0 < a := div_pos (Real.sqrt_pos.mpr (by norm_num)) hβ
    rw [Real.sq_sqrt (by positivity)]; field_simp [ha.ne']
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, s • e₀, (2 * s) • e₀]
  let c : Fin 3 → ℝ := ![1, -2, 1]
  have h1 : a * ‖pts 0 - pts 1‖ ^ 2 = 1 / 4 := by simpa [pts, norm_smul, he₀] using hs
  have h12 : a * ‖pts 1 - pts 2‖ ^ 2 = 1 / 4 := by
    simpa [show pts 1 - pts 2 = (-s) • e₀ by simp [pts]; module, norm_smul, he₀] using hs
  have h2 : a * ‖pts 0 - pts 2‖ ^ 2 = 1 := by simp [pts, norm_smul, he₀, mul_pow]; linarith [hs]
  have hqf := (hpsd.submatrix pts).dotProduct_mulVec_nonneg c; rw [star_trivial] at hqf
  have hquad : c ⬝ᵥ (Matrix.submatrix (Matrix.of (maternPrintedKernel β)) pts pts *ᵥ c) =
      6 - 10 * Real.exp (-(1 / 4)) + 4 * Real.exp (-1) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.isValue, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, maternPrintedKernel_def, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, Real.exp_zero, mul_one]
    simp_rw [norm_sub_rev (pts 1) (pts 0), norm_sub_rev (pts 2) (pts 1),
      norm_sub_rev (pts 2) (pts 0), show Real.sqrt 3 / β = a from rfl, neg_mul, h1, h12, h2]
    ring
  have hlow := Real.add_one_le_exp (-(1 / 4 : ℝ))
  have hneg : Real.exp (-1) ≤ 24 / 65 := by
    have hone := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hone
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  change 0 ≤ c ⬝ᵥ (Matrix.submatrix (Matrix.of (maternPrintedKernel β)) pts pts *ᵥ c) at hqf
  linarith
private lemma coord_contDiff (i : Fin 2) : ContDiff ℝ ⊤ fun p : EuclideanSpace ℝ (Fin 2) ↦ p i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff
/-- Lorenz observable `G(x, y) = -10 sin(y / 10) + (x + y)³ / 2000 + 200`. -/
def lorenzObservable (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -10 * Real.sin (p 1 / 10) + (p 0 + p 1) ^ 3 / 2000 + 200
theorem lorenzObservable_def (p : EuclideanSpace ℝ (Fin 2)) : lorenzObservable p =
    -10 * Real.sin (p 1 / 10) + (p 0 + p 1) ^ 3 / 2000 + 200 := by rfl
theorem contDiff_lorenzObservable : ContDiff ℝ ⊤ lorenzObservable :=
  ((contDiff_const.mul (Real.contDiff_sin.comp ((coord_contDiff 1).div_const 10))).add
    ((((coord_contDiff 0).add (coord_contDiff 1)).pow 3).div_const 2000)).add contDiff_const
/-- Sagittal ankle position `(b₁, b₂)` from lengths `L₁, L₂` and angles `(θ^(1), θ^(2))`. -/
def sagittalAnklePos (L₁ L₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![L₁ * Real.cos (θ 0) + L₂ * Real.cos (θ 0 - θ 1),
    L₁ * Real.sin (θ 0) + L₂ * Real.sin (θ 0 - θ 1)]
theorem sagittalAnklePos_def (L₁ L₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    sagittalAnklePos L₁ L₂ θ = WithLp.toLp 2 ![L₁ * Real.cos (θ 0) + L₂ * Real.cos (θ 0 - θ 1),
      L₁ * Real.sin (θ 0) + L₂ * Real.sin (θ 0 - θ 1)] := by rfl
@[simp] theorem sagittalAnklePos_apply_zero (L₁ L₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    sagittalAnklePos L₁ L₂ θ 0 = L₁ * Real.cos (θ 0) + L₂ * Real.cos (θ 0 - θ 1) := by rfl
@[simp] theorem sagittalAnklePos_apply_one (L₁ L₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    sagittalAnklePos L₁ L₂ θ 1 = L₁ * Real.sin (θ 0) + L₂ * Real.sin (θ 0 - θ 1) := by rfl
/-- Sagittal ankle coordinate along `b^(2)` estimated in the human kinematics study. -/
def sagittalAnkleB2Coord (L₁ L₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  L₁ * Real.sin (θ 0) + L₂ * Real.sin (θ 0 - θ 1)
theorem sagittalAnkleB2Coord_def (L₁ L₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    sagittalAnkleB2Coord L₁ L₂ θ = L₁ * Real.sin (θ 0) + L₂ * Real.sin (θ 0 - θ 1) := by rfl
theorem sagittalAnkleB2Coord_eq_pos_one (L₁ L₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    sagittalAnkleB2Coord L₁ L₂ θ = sagittalAnklePos L₁ L₂ θ 1 := by rfl
theorem contDiff_sagittalAnkleB2Coord (L₁ L₂ : ℝ) :
    ContDiff ℝ ⊤ (sagittalAnkleB2Coord L₁ L₂) :=
  (contDiff_const.mul (Real.contDiff_sin.comp (coord_contDiff 0))).add
    (contDiff_const.mul (Real.contDiff_sin.comp ((coord_contDiff 0).sub (coord_contDiff 1))))
theorem abs_sagittalAnkleB2Coord_le (L₁ L₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    |sagittalAnkleB2Coord L₁ L₂ θ| ≤ |L₁| + |L₂| := by
  rw [sagittalAnkleB2Coord_def]; refine (abs_add_le _ _).trans ?_; simp only [abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
end Examples
end Papers.arxiv_2209_03804
