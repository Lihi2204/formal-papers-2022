module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. N. Namboodiri, "Regularity Of The
   Semi-group Of Regular Probability Measures On Compact Hausdorff Topological Groups",
   arXiv:2204.09478 (v1), https://arxiv.org/abs/2204.09478v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.RegularSubsemigroup
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.MeasureTheory.Group.CompactConvolution.Basic
public import PaperLib.MeasureTheory.Group.CompactConvolution.Convolution
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import Papers.arxiv_2204_09478.Regularity
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Noncommutative Fourier Transform and Embeddings into Regular Semigroups

This module formalizes Section 4 of M. N. N. Namboodiri,
*Regularity Of The Semi-group Of Regular Probability Measures On Compact Hausdorff Topological
Groups* (`arXiv:2204.09478v1`, 2022-04-20):

1. **Unitary dual and trivial representation**: `trivialIrrepModel`, `trivialIrrepClass`,
   `dim_trivialIrrepClass`, `rep_trivialIrrepClass`, and `dim_model_eq_one_of_comm` showing every
   irreducible representation in `TauCeti.IrrepClass ℂ G` is finite-dimensional and `1`-dimensional
   when `G` is commutative.
2. **Matrix and operator bridge**: `matrixOfCLM`, `clmOfMatrix`, `repMatrix`, and
   `fourierSynthesisMatrix` connecting matrix algebras $M_{d_\pi}(\mathbb{C})$ with
   `TauCeti.IrrepModel` and `TauCeti.fourierSynthesis`, together with
   `exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule`.
3. **Compatible maps and enveloping regular semigroups**: `DeltaSemigroup G` ($\Delta(G)$),
   `IrrepMatrixUnion G` ($\mathcal{M} = \bigcup_\pi M_{d_\pi}(\mathbb{C})$),
   `SMapSemigroup G` ($\tilde{S}(G)$), `IsCompatible`, `compatibleSubsemigroup`,
   `compatibleEquivDeltaSemigroup`, `deltaToSMapHom`, and von Neumann regularity of
   `DeltaSemigroup G` and `SMapSemigroup G` via pointwise `Matrix.pinv`.
4. **Noncommutative Fourier transform on `RegularProbabilityMeasure G`**: `fourierOp` and
   `fourierTransform`, together with `fourierTransform_one`, `fourierTransform_mul`
   (anti-multiplicativity `(μ * ν)^ = ν^ * μ^`), `fourierTransform_dirac`,
   `fourierOp_haarProb_eq_model_fourierOp`, `fourierTransform_haarProb_mul`,
   `mul_fourierTransform_haarProb`, `fourierTransform_trivialIrrepClass`,
   `fourierTransform_injective`, `fourierTransformOppositeHom`, `fourierTransformSubsemigroup`,
   `not_isRegular_fourierTransformSubsemigroup`, and `sum_trace_repMatrix_mul_fourierTransform`.

## Main declarations

* `Papers.arxiv_2204_09478.trivialIrrepClass`,
  `Papers.arxiv_2204_09478.dim_trivialIrrepClass`,
  `Papers.arxiv_2204_09478.rep_trivialIrrepClass`,
  `Papers.arxiv_2204_09478.dim_model_eq_one_of_comm`
* `Papers.arxiv_2204_09478.DeltaSemigroup`,
  `Papers.arxiv_2204_09478.IrrepMatrixUnion`,
  `Papers.arxiv_2204_09478.SMapSemigroup`,
  `Papers.arxiv_2204_09478.IsCompatible`,
  `Papers.arxiv_2204_09478.compatibleEquivDeltaSemigroup`
* `Papers.arxiv_2204_09478.fourierOp`,
  `Papers.arxiv_2204_09478.fourierTransform`,
  `Papers.arxiv_2204_09478.fourierTransform_one`,
  `Papers.arxiv_2204_09478.fourierTransform_mul`,
  `Papers.arxiv_2204_09478.fourierTransform_injective`,
  `Papers.arxiv_2204_09478.fourierTransformOppositeHom`,
  `Papers.arxiv_2204_09478.not_isRegular_fourierTransformSubsemigroup`
* `Papers.arxiv_2204_09478.isRegular_deltaSemigroup`,
  `Papers.arxiv_2204_09478.isRegular_sMapSemigroup`
* `Papers.arxiv_2204_09478.fourierSynthesisMatrix`,
  `Papers.arxiv_2204_09478.exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule`,
  `Papers.arxiv_2204_09478.integral_fourierSynthesisMatrix`,
  `Papers.arxiv_2204_09478.sum_trace_repMatrix_mul_fourierTransform`

## Source correspondence

* Section 4:
  - Section 4.1 (`Regularity.tex:668–707`): `trivialIrrepClass`, `dim_model_eq_one_of_comm`,
    `fourierOp`, `fourierTransform`, `DeltaSemigroup`, `IrrepMatrixUnion`, `SMapSemigroup`,
    `IsCompatible`, `fourierTransform_mul`, `fourierTransform_injective`,
    `not_isRegular_fourierTransformSubsemigroup`.
  - Theorem 4.1 (`Regularity.tex:708–716`): `isRegular_deltaSemigroup`, `isRegular_sMapSemigroup`,
    `isRegularSubsemigroup_compatibleSubsemigroup`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2204_09478

section TrivialAndAbelian

variable {G : Type*} [Group G] [TopologicalSpace G]

variable (G) in
/-- The canonical `1`-dimensional trivial unitary irreducible model on `G`. -/
noncomputable def trivialIrrepModel :
    TauCeti.IrrepModel ℂ G where
  dim := 1
  rep := ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1))
  continuous_rep := continuous_const
  isUnitary := ContRepresentation.isUnitary_trivial
  isIrreducible := Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin

variable (G) in
/-- The equivalence class in `TauCeti.IrrepClass ℂ G` of the trivial `1`-dimensional
representation, chosen via `TauCeti.isIrrepSkeleton_model`. -/
noncomputable def trivialIrrepClass : TauCeti.IrrepClass ℂ G :=
  ((TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq
    (trivialIrrepModel G).dim (trivialIrrepModel G).rep (trivialIrrepModel G).continuous_rep
    (trivialIrrepModel G).isUnitary (trivialIrrepModel G).isIrreducible).choose

private lemma exists_equiv_trivialIrrepModel :
    ∃ e : EuclideanSpace ℂ (Fin (trivialIrrepModel G).dim) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (trivialIrrepModel G).rep =
        (TauCeti.IrrepClass.model (trivialIrrepClass G)).rep :=
  ((TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq
    (trivialIrrepModel G).dim (trivialIrrepModel G).rep (trivialIrrepModel G).continuous_rep
    (trivialIrrepModel G).isUnitary (trivialIrrepModel G).isIrreducible).choose_spec

/-- The model dimension of `trivialIrrepClass G` is `1`. -/
@[simp]
theorem dim_trivialIrrepClass :
    (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim = 1 := by
  obtain ⟨e, _⟩ := exists_equiv_trivialIrrepModel (G := G)
  have h1 : (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim = (trivialIrrepModel G).dim := by
    simpa [finrank_euclideanSpace] using e.toLinearEquiv.finrank_eq.symm
  exact h1

/-- Every group element acts as the identity operator in the model of `trivialIrrepClass G`. -/
@[simp]
theorem rep_trivialIrrepClass (g : G) :
    (TauCeti.IrrepClass.model (trivialIrrepClass G)).rep g = 1 := by
  obtain ⟨e, he⟩ := exists_equiv_trivialIrrepModel (G := G)
  rw [← he]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearEquiv.congr_apply]
  change e.toContinuousLinearEquiv
    ((1 : EuclideanSpace ℂ (Fin (trivialIrrepModel G).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (trivialIrrepModel G).dim)) (e.toContinuousLinearEquiv.symm v)) = _
  simp

/-- Every irreducible model class of a commutative compact group has dimension `1`. -/
theorem dim_model_eq_one_of_comm [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hcomm : ∀ g h : G, g * h = h * g) (π : TauCeti.IrrepClass ℂ G) :
    (TauCeti.IrrepClass.model π).dim = 1 :=
  (TauCeti.mul_comm_iff_forall_irrepModel_dim_eq_one (G := G)).mp hcomm
    (TauCeti.IrrepClass.model π)

end TrivialAndAbelian

section MatrixBridge

/-- Matrix of a continuous linear endomorphism on `EuclideanSpace ℂ (Fin d)` in
`EuclideanSpace.basisFun`. -/
noncomputable def matrixOfCLM {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis T.toLinearMap

/-- Continuous linear endomorphism on `EuclideanSpace ℂ (Fin d)` corresponding to a matrix `A`
in `EuclideanSpace.basisFun`. -/
noncomputable def clmOfMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis).symm A).toContinuousLinearMap

@[simp]
theorem matrixOfCLM_clmOfMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixOfCLM (clmOfMatrix A) = A := by
  simp [matrixOfCLM, clmOfMatrix]

@[simp]
theorem clmOfMatrix_matrixOfCLM {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    clmOfMatrix (matrixOfCLM T) = T := by
  ext v
  simp [matrixOfCLM, clmOfMatrix]

/-- Entry `(j, k)` of `matrixOfCLM T` equals `⟪e_j, T e_k⟫_ℂ`. -/
theorem matrixOfCLM_apply {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) (j k : Fin d) :
    matrixOfCLM T j k =
      ⟪EuclideanSpace.basisFun (Fin d) ℂ j, T (EuclideanSpace.basisFun (Fin d) ℂ k)⟫_ℂ := by
  rw [matrixOfCLM, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
  rfl

@[simp]
theorem matrixOfCLM_one {d : ℕ} :
    matrixOfCLM (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) = 1 := by
  ext j k
  rw [matrixOfCLM_apply]
  simp [Matrix.one_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

@[simp]
theorem matrixOfCLM_comp {d : ℕ}
    (S T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    matrixOfCLM (S ∘L T) = matrixOfCLM S * matrixOfCLM T := by
  let e := EuclideanSpace.basisFun (Fin d) ℂ
  ext j k
  rw [matrixOfCLM_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply]
  have hexp : T (e k) = ∑ i : Fin d, ⟪e i, T (e k)⟫_ℂ • e i := (e.sum_repr' (T (e k))).symm
  conv_lhs => rw [hexp, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, inner_smul_right, matrixOfCLM_apply, matrixOfCLM_apply, mul_comm]

@[simp]
theorem clmOfMatrix_one {d : ℕ} :
    clmOfMatrix (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [← matrixOfCLM_one, clmOfMatrix_matrixOfCLM]

@[simp]
theorem clmOfMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    clmOfMatrix (A * B) = clmOfMatrix A ∘L clmOfMatrix B := by
  rw [← matrixOfCLM_clmOfMatrix A, ← matrixOfCLM_clmOfMatrix B,
    ← matrixOfCLM_comp, clmOfMatrix_matrixOfCLM, matrixOfCLM_clmOfMatrix,
    matrixOfCLM_clmOfMatrix]

/-- Matrix trace agrees with operator trace under `matrixOfCLM`. -/
@[simp]
theorem trace_matrixOfCLM {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    (matrixOfCLM T).trace = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) T.toLinearMap := by
  simp [matrixOfCLM, LinearMap.trace_eq_matrix_trace ℂ
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis T.toLinearMap]

/-- Operator trace of `clmOfMatrix A` equals `A.trace`. -/
@[simp]
theorem trace_clmOfMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) (clmOfMatrix A).toLinearMap = A.trace := by
  rw [← trace_matrixOfCLM, matrixOfCLM_clmOfMatrix]

/-- The representing matrix of `π` at `g : G` in its canonical orthonormal basis. -/
noncomputable def repMatrix {G : Type*} [Group G] [TopologicalSpace G]
    (π : TauCeti.IrrepClass ℂ G) (g : G) :
    Matrix (Fin (TauCeti.IrrepClass.model π).dim) (Fin (TauCeti.IrrepClass.model π).dim) ℂ :=
  matrixOfCLM ((TauCeti.IrrepClass.model π).rep g)

theorem repMatrix_apply {G : Type*} [Group G] [TopologicalSpace G]
    (π : TauCeti.IrrepClass ℂ G) (g : G)
    (j k : Fin (TauCeti.IrrepClass.model π).dim) :
    repMatrix π g j k =
      ⟪EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ j,
        (TauCeti.IrrepClass.model π).rep g
          (EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ k)⟫_ℂ := by
  rw [repMatrix, matrixOfCLM_apply]

@[simp]
theorem repMatrix_one {G : Type*} [Group G] [TopologicalSpace G]
    (π : TauCeti.IrrepClass ℂ G) :
    repMatrix π 1 = 1 := by
  rw [repMatrix, map_one, matrixOfCLM_one]

@[simp]
theorem repMatrix_mul {G : Type*} [Group G] [TopologicalSpace G]
    (π : TauCeti.IrrepClass ℂ G) (g h : G) :
    repMatrix π (g * h) = repMatrix π g * repMatrix π h := by
  rw [repMatrix, map_mul, ContinuousLinearMap.mul_def, matrixOfCLM_comp, repMatrix, repMatrix]

@[simp]
theorem repMatrix_trivialIrrepClass {G : Type*} [Group G] [TopologicalSpace G] (g : G) :
    repMatrix (trivialIrrepClass G) g = 1 := by
  rw [repMatrix, rep_trivialIrrepClass, matrixOfCLM_one]

end MatrixBridge

section Semigroups

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The compatible semigroup $\Delta(G) = \prod_{\pi \in \widehat{G}} M_{d_\pi}(\mathbb{C})$ under
entrywise matrix multiplication. -/
abbrev DeltaSemigroup :=
  ∀ π : TauCeti.IrrepClass ℂ G,
    Matrix (Fin (TauCeti.IrrepClass.model π).dim) (Fin (TauCeti.IrrepClass.model π).dim) ℂ

/-- The union semigroup $\mathcal{M} = \bigcup_{\pi \in \widehat{G}} M_{d_\pi}(\mathbb{C})$,
realized as $\mathbb{N} \times \mathbb{N}$ complex matrices supported in the top-left
`d_π × d_π` block of some irreducible representation class `π`. -/
@[ext]
structure IrrepMatrixUnion where
  /-- Matrix entry at `(i, j) : ℕ × ℕ`. -/
  toFun : ℕ → ℕ → ℂ
  /-- Support bound by the dimension of some irreducible representation class. -/
  exists_dim_support :
    ∃ π : TauCeti.IrrepClass ℂ G,
      ∀ i j : ℕ, (TauCeti.IrrepClass.model π).dim ≤ i ∨
        (TauCeti.IrrepClass.model π).dim ≤ j → toFun i j = 0

variable {G}

namespace IrrepMatrixUnion

/-- Corner embedding of a `d_π × d_π` complex matrix into `IrrepMatrixUnion G`. -/
noncomputable def ofMatrix (π : TauCeti.IrrepClass ℂ G)
    (A : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ) :
    IrrepMatrixUnion G where
  toFun i j :=
    if hi : i < (TauCeti.IrrepClass.model π).dim then
      if hj : j < (TauCeti.IrrepClass.model π).dim then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0
  exists_dim_support := ⟨π, fun i j hij ↦ by
    rcases hij with hi | hj
    · simp [not_lt.mpr hi]
    · split_ifs with hi' hj'
      · exact absurd hj (not_le.mpr hj')
      · rfl
      · rfl⟩

@[simp]
theorem ofMatrix_apply {π : TauCeti.IrrepClass ℂ G}
    (A : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ)
    {i j : ℕ} (hi : i < (TauCeti.IrrepClass.model π).dim)
    (hj : j < (TauCeti.IrrepClass.model π).dim) :
    (ofMatrix π A).toFun i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [ofMatrix, hi, hj]

theorem ofMatrix_apply_eq_zero_of_le {π : TauCeti.IrrepClass ℂ G}
    (A : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ)
    {i j : ℕ} (hij : (TauCeti.IrrepClass.model π).dim ≤ i ∨
      (TauCeti.IrrepClass.model π).dim ≤ j) :
    (ofMatrix π A).toFun i j = 0 := by
  rcases hij with hi | hj
  · simp [ofMatrix, not_lt.mpr hi]
  · simp only [ofMatrix]
    split_ifs with _ hj'
    · exact absurd hj (not_le.mpr hj')
    · rfl
    · rfl

theorem ofMatrix_injective (π : TauCeti.IrrepClass ℂ G) :
    Function.Injective (ofMatrix (G := G) π) := by
  intro A B h
  ext i j
  have hfun := congrArg (fun M ↦ M.toFun i.1 j.1) h
  simpa [ofMatrix_apply, i.2, j.2] using hfun

private lemma sum_range_eq_of_term_zero {f : ℕ → ℂ} {N₁ N₂ : ℕ}
    (hN₁ : ∀ k, N₁ ≤ k → f k = 0) (hN₂ : ∀ k, N₂ ≤ k → f k = 0) :
    ∑ k ∈ Finset.range N₁, f k = ∑ k ∈ Finset.range N₂, f k := by
  let M := max N₁ N₂
  have eq_M : ∀ N, (∀ k, N ≤ k → f k = 0) → N ≤ M →
      ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range M, f k := fun N hN hNM ↦ by
    refine Finset.sum_subset (Finset.range_mono hNM) fun k _ hkN ↦ ?_
    rw [Finset.mem_range] at hkN
    exact hN k (not_lt.mp hkN)
  exact (eq_M N₁ hN₁ (le_max_left _ _)).trans (eq_M N₂ hN₂ (le_max_right _ _)).symm

/-- Matrix multiplication on `IrrepMatrixUnion G`. -/
noncomputable instance instMul : Mul (IrrepMatrixUnion G) where
  mul A B :=
    { toFun i j :=
        ∑ k ∈ Finset.range (TauCeti.IrrepClass.model A.exists_dim_support.choose).dim,
          A.toFun i k * B.toFun k j
      exists_dim_support := by
        let π₁ := A.exists_dim_support.choose
        let π₂ := B.exists_dim_support.choose
        have hπ₁ := A.exists_dim_support.choose_spec
        have hπ₂ := B.exists_dim_support.choose_spec
        by_cases hdim : (TauCeti.IrrepClass.model π₁).dim ≤ (TauCeti.IrrepClass.model π₂).dim
        · refine ⟨π₂, fun i j hij ↦ Finset.sum_eq_zero fun k _ ↦ ?_⟩
          rcases hij with hi | hj
          · rw [hπ₁ i k (Or.inl (hdim.trans hi)), zero_mul]
          · rw [hπ₂ k j (Or.inr hj), mul_zero]
        · refine ⟨π₁, fun i j hij ↦ Finset.sum_eq_zero fun k _ ↦ ?_⟩
          rcases hij with hi | hj
          · rw [hπ₁ i k (Or.inl hi), zero_mul]
          · rw [hπ₂ k j (Or.inr ((le_of_not_ge hdim).trans hj)), mul_zero] }

theorem mul_apply_eq_sum_range (A B : IrrepMatrixUnion G) (i j N : ℕ)
    (hN : (∀ k, N ≤ k → A.toFun i k = 0) ∨ (∀ k, N ≤ k → B.toFun k j = 0)) :
    (A * B).toFun i j = ∑ k ∈ Finset.range N, A.toFun i k * B.toFun k j := by
  change ∑ k ∈ Finset.range (TauCeti.IrrepClass.model A.exists_dim_support.choose).dim,
      A.toFun i k * B.toFun k j = _
  have hA := A.exists_dim_support.choose_spec
  refine sum_range_eq_of_term_zero (fun k hk ↦ by rw [hA i k (Or.inr hk), zero_mul]) fun k hk ↦ ?_
  rcases hN with hNA | hNB
  · rw [hNA k hk, zero_mul]
  · rw [hNB k hk, mul_zero]

noncomputable instance instSemigroup : Semigroup (IrrepMatrixUnion G) where
  mul := (· * ·)
  mul_assoc A B C := by
    ext i j
    obtain ⟨π₁, hπ₁⟩ := A.exists_dim_support
    obtain ⟨π₂, hπ₂⟩ := B.exists_dim_support
    obtain ⟨π₃, hπ₃⟩ := C.exists_dim_support
    let N := max ((TauCeti.IrrepClass.model π₁).dim)
      (max (TauCeti.IrrepClass.model π₂).dim (TauCeti.IrrepClass.model π₃).dim)
    have hAB_k : ∀ k, N ≤ k → (A * B).toFun i k = 0 := fun k hk ↦ by
      rw [mul_apply_eq_sum_range A B i k N (Or.inl fun l hl ↦ hπ₁ i l (Or.inr (by omega)))]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [hπ₂ l k (Or.inr (by omega)), mul_zero]
    have hBC_k : ∀ k, N ≤ k → (B * C).toFun k j = 0 := fun k hk ↦ by
      rw [mul_apply_eq_sum_range B C k j N (Or.inr fun l hl ↦ hπ₃ l j (Or.inl (by omega)))]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [hπ₂ k l (Or.inl (by omega)), zero_mul]
    rw [mul_apply_eq_sum_range (A * B) C i j N (Or.inl hAB_k),
      mul_apply_eq_sum_range A (B * C) i j N (Or.inr hBC_k)]
    have hL : ∑ l ∈ Finset.range N, (A * B).toFun i l * C.toFun l j =
        ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range N, A.toFun i k * B.toFun k l * C.toFun l j := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_apply_eq_sum_range A B i l N (Or.inl fun k hk ↦ hπ₁ i k (Or.inr (by omega))),
        Finset.sum_mul]
    have hR : ∑ k ∈ Finset.range N, A.toFun i k * (B * C).toFun k j =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, A.toFun i k * (B.toFun k l * C.toFun l j) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_apply_eq_sum_range B C k j N (Or.inr fun l hl ↦ hπ₃ l j (Or.inl (by omega))),
        Finset.mul_sum]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

theorem ofMatrix_mul (π : TauCeti.IrrepClass ℂ G)
    (A B : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ) :
    ofMatrix π (A * B) = ofMatrix π A * ofMatrix π B := by
  let d := (TauCeti.IrrepClass.model π).dim
  ext i j
  rw [mul_apply_eq_sum_range (ofMatrix π A) (ofMatrix π B) i j d
    (Or.inl fun k hk ↦ ofMatrix_apply_eq_zero_of_le A (Or.inr hk))]
  by_cases hi : i < d
  · by_cases hj : j < d
    · rw [ofMatrix_apply _ hi hj, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ofMatrix_apply _ hi k.2, ofMatrix_apply _ k.2 hj]
    · rw [ofMatrix_apply_eq_zero_of_le (A * B) (Or.inr (not_lt.mp hj))]
      exact (Finset.sum_eq_zero fun k _ ↦ by
        rw [ofMatrix_apply_eq_zero_of_le B (Or.inr (not_lt.mp hj)), mul_zero]).symm
  · rw [ofMatrix_apply_eq_zero_of_le (A * B) (Or.inl (not_lt.mp hi))]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      rw [ofMatrix_apply_eq_zero_of_le A (Or.inl (not_lt.mp hi)), zero_mul]).symm

/-- Moore–Penrose generalized inverse on `IrrepMatrixUnion G`. -/
noncomputable def pinv (A : IrrepMatrixUnion G) : IrrepMatrixUnion G :=
  let π := A.exists_dim_support.choose
  let A₀ : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ :=
    Matrix.of fun i j ↦ A.toFun i.1 j.1
  ofMatrix π A₀.pinv

/-- Every element of `IrrepMatrixUnion G` satisfies `A * A.pinv * A = A`. -/
theorem mul_pinv_mul_self (A : IrrepMatrixUnion G) : A * A.pinv * A = A := by
  let π := A.exists_dim_support.choose
  have hπ := A.exists_dim_support.choose_spec
  let A₀ : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ :=
    Matrix.of fun i j ↦ A.toFun i.1 j.1
  have hAeq : A = ofMatrix π A₀ := by
    ext i j
    by_cases hi : i < (TauCeti.IrrepClass.model π).dim
    · by_cases hj : j < (TauCeti.IrrepClass.model π).dim
      · rw [ofMatrix_apply _ hi hj]
        rfl
      · rw [ofMatrix_apply_eq_zero_of_le _ (Or.inr (not_lt.mp hj)),
          hπ i j (Or.inr (not_lt.mp hj))]
    · rw [ofMatrix_apply_eq_zero_of_le _ (Or.inl (not_lt.mp hi)),
        hπ i j (Or.inl (not_lt.mp hi))]
  change A * ofMatrix π A₀.pinv * A = A
  conv_lhs => rw [hAeq]
  rw [← ofMatrix_mul, ← ofMatrix_mul, Matrix.mul_pinv_mul_self, ← hAeq]

end IrrepMatrixUnion

/-- The union semigroup `IrrepMatrixUnion G` is von Neumann regular. -/
theorem isRegular_irrepMatrixUnion : Semigroup.IsRegular (IrrepMatrixUnion G) :=
  fun A ↦ ⟨A.pinv, A.mul_pinv_mul_self⟩

variable (G) in
/-- The ambient semigroup $\tilde{S}(G) = (\widehat{G} \to \mathcal{M})$ of all maps from the
unitary dual to `IrrepMatrixUnion G` under pointwise multiplication. -/
abbrev SMapSemigroup :=
  TauCeti.IrrepClass ℂ G → IrrepMatrixUnion G

/-- Compatibility condition for a map $\Phi : \widehat{G} \to \mathcal{M}$: for every
$\pi \in \widehat{G}$, $\Phi(\pi)$ lies in the $d_\pi \times d_\pi$ top-left matrix block. -/
def IsCompatible (Φ : SMapSemigroup G) : Prop :=
  ∀ π : TauCeti.IrrepClass ℂ G, ∀ i j : ℕ,
    (TauCeti.IrrepClass.model π).dim ≤ i ∨ (TauCeti.IrrepClass.model π).dim ≤ j →
      (Φ π).toFun i j = 0

variable (G) in
/-- Canonical multiplicative homomorphism $\Delta(G) \to \tilde{S}(G)$ embedding compatible matrix
families into `SMapSemigroup G`. -/
noncomputable def deltaToSMapHom :
    DeltaSemigroup G →ₙ* SMapSemigroup G where
  toFun γ π := IrrepMatrixUnion.ofMatrix π (γ π)
  map_mul' γ₁ γ₂ := funext fun π ↦ IrrepMatrixUnion.ofMatrix_mul π (γ₁ π) (γ₂ π)

@[simp]
theorem deltaToSMapHom_apply
    (γ : DeltaSemigroup G) (π : TauCeti.IrrepClass ℂ G) :
    deltaToSMapHom G γ π = IrrepMatrixUnion.ofMatrix π (γ π) := by
  rw [deltaToSMapHom]; rfl

variable (G) in
theorem deltaToSMapHom_injective :
    Function.Injective (deltaToSMapHom G) := fun _ _ h ↦ funext fun π ↦
  IrrepMatrixUnion.ofMatrix_injective π (congrFun h π)

theorem isCompatible_deltaToSMapHom
    (γ : DeltaSemigroup G) :
    IsCompatible (deltaToSMapHom G γ) := fun π _ _ hij ↦
  IrrepMatrixUnion.ofMatrix_apply_eq_zero_of_le (γ π) hij

variable (G) in
/-- The compatible subsemigroup $\Delta(G) \subseteq \tilde{S}(G)$ inside `SMapSemigroup G`. -/
def compatibleSubsemigroup :
    Subsemigroup (SMapSemigroup G) where
  carrier := {Φ : SMapSemigroup G | IsCompatible Φ}
  mul_mem' {Φ Ψ} hΦ hΨ π i j hij := by
    let d := (TauCeti.IrrepClass.model π).dim
    change ((Φ π) * (Ψ π)).toFun i j = 0
    rw [IrrepMatrixUnion.mul_apply_eq_sum_range (Φ π) (Ψ π) i j d
      (Or.inl fun k hk ↦ hΦ π i k (Or.inr hk))]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rcases hij with hi | hj
      · rw [hΦ π i k (Or.inl hi), zero_mul]
      · rw [hΨ π k j (Or.inr hj), mul_zero]

variable (G) in
/-- Multiplicative equivalence between `compatibleSubsemigroup G` and `DeltaSemigroup G`. -/
noncomputable def compatibleEquivDeltaSemigroup :
    compatibleSubsemigroup G ≃* DeltaSemigroup G where
  toFun Φ π := Matrix.of fun i j ↦ (Φ.1 π).toFun i.1 j.1
  invFun γ := ⟨deltaToSMapHom G γ, isCompatible_deltaToSMapHom γ⟩
  left_inv Φ := Subtype.ext <| funext fun π ↦ IrrepMatrixUnion.ext <|
    funext fun i ↦ funext fun j ↦ by
    change (deltaToSMapHom G (fun π' ↦ Matrix.of fun a b ↦ (Φ.1 π').toFun a.1 b.1) π).toFun i j =
      (Φ.1 π).toFun i j
    rw [deltaToSMapHom_apply]
    by_cases hi : i < (TauCeti.IrrepClass.model π).dim
    · by_cases hj : j < (TauCeti.IrrepClass.model π).dim
      · rw [IrrepMatrixUnion.ofMatrix_apply _ hi hj]
        rfl
      · rw [IrrepMatrixUnion.ofMatrix_apply_eq_zero_of_le _ (Or.inr (not_lt.mp hj))]
        exact (Φ.2 π i j (Or.inr (not_lt.mp hj))).symm
    · rw [IrrepMatrixUnion.ofMatrix_apply_eq_zero_of_le _ (Or.inl (not_lt.mp hi))]
      exact (Φ.2 π i j (Or.inl (not_lt.mp hi))).symm
  right_inv γ := funext fun π ↦ by
    ext i j
    change (deltaToSMapHom G γ π).toFun i.1 j.1 = γ π i j
    rw [deltaToSMapHom_apply, IrrepMatrixUnion.ofMatrix_apply _ i.2 j.2]
  map_mul' Φ Ψ := funext fun π ↦ by
    ext i j
    change (Φ.1 π * Ψ.1 π).toFun i.1 j.1 =
      ∑ k : Fin (TauCeti.IrrepClass.model π).dim,
        (Φ.1 π).toFun i.1 k.1 * (Ψ.1 π).toFun k.1 j.1
    rw [IrrepMatrixUnion.mul_apply_eq_sum_range (Φ.1 π) (Ψ.1 π) i.1 j.1
      (TauCeti.IrrepClass.model π).dim (Or.inl fun k hk ↦ Φ.2 π i.1 k (Or.inr hk)),
      ← Fin.sum_univ_eq_sum_range]

/-- `DeltaSemigroup G` is a von Neumann regular semigroup via pointwise Moore–Penrose matrix
inversion. -/
theorem isRegular_deltaSemigroup : Semigroup.IsRegular (DeltaSemigroup G) :=
  fun γ ↦ ⟨fun π ↦ (γ π).pinv, funext fun π ↦ Matrix.mul_pinv_mul_self (γ π)⟩

/-- `SMapSemigroup G` is a von Neumann regular semigroup via pointwise Moore–Penrose inversion in
`IrrepMatrixUnion G`. -/
theorem isRegular_sMapSemigroup : Semigroup.IsRegular (SMapSemigroup G) :=
  fun γ ↦ ⟨fun π ↦ (γ π).pinv, funext fun π ↦ (γ π).mul_pinv_mul_self⟩

/-- `compatibleSubsemigroup G` is also a regular subsemigroup of `SMapSemigroup G`. -/
theorem isRegularSubsemigroup_compatibleSubsemigroup :
    Semigroup.IsRegularSubsemigroup (compatibleSubsemigroup G) :=
  (compatibleEquivDeltaSemigroup G).isRegular_iff.mpr (isRegular_deltaSemigroup (G := G))

end Semigroups

section FourierTransform

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Operator-valued Fourier transform of a regular probability measure `μ` at an irreducible
unitary model `m`: `fourierOp μ m ψ = ∫ g, m.rep g⁻¹ ψ ∂μ.toMeasure`. -/
noncomputable def fourierOp (μ : RegularProbabilityMeasure G)
    (m : TauCeti.IrrepModel ℂ G) :
    EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim) :=
  ∫ g : G, (m.rep g).adjoint ∂μ.toMeasure

omit [T2Space G] in
private lemma integrable_rep_adjoint (μ : RegularProbabilityMeasure G)
    (m : TauCeti.IrrepModel ℂ G) :
    Integrable (fun g : G ↦ (m.rep g).adjoint) μ.toMeasure := by
  have hcont : Continuous fun g : G ↦ (m.rep g).adjoint :=
    (m.continuous_rep.comp continuous_inv).congr fun g ↦ (m.isUnitary.adjoint_eq_inv g).symm
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space G] in
private lemma integrable_rep_inv_apply (μ : RegularProbabilityMeasure G)
    (m : TauCeti.IrrepModel ℂ G) (ψ : EuclideanSpace ℂ (Fin m.dim)) :
    Integrable (fun g : G ↦ m.rep g⁻¹ ψ) μ.toMeasure :=
  ((m.continuous_rep.comp continuous_inv).clm_apply
    continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space G] in
/-- Pointwise evaluation formula for `fourierOp μ m`:
`fourierOp μ m ψ = ∫ g, m.rep g⁻¹ ψ ∂μ.toMeasure`. -/
theorem fourierOp_apply (μ : RegularProbabilityMeasure G) (m : TauCeti.IrrepModel ℂ G)
    (ψ : EuclideanSpace ℂ (Fin m.dim)) :
    fourierOp μ m ψ = ∫ g : G, m.rep g⁻¹ ψ ∂μ.toMeasure := by
  rw [fourierOp, ContinuousLinearMap.integral_apply (integrable_rep_adjoint μ m)]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  change (m.rep g).adjoint ψ = m.rep g⁻¹ ψ
  rw [m.isUnitary.adjoint_eq_inv g]

omit [T2Space G] in
/-- Alternative inner-product formula with `g` in the first slot:
`⟪u, fourierOp μ m v⟫_ℂ = ∫ g, ⟪m.rep g u, v⟫_ℂ ∂μ.toMeasure`. -/
theorem inner_fourierOp_eq_integral_inner_rep (μ : RegularProbabilityMeasure G)
    (m : TauCeti.IrrepModel ℂ G) (u v : EuclideanSpace ℂ (Fin m.dim)) :
    ⟪u, fourierOp μ m v⟫_ℂ = ∫ g : G, ⟪m.rep g u, v⟫_ℂ ∂μ.toMeasure := by
  rw [fourierOp_apply]
  have hcomm := (innerSL ℂ u).integral_comp_comm (integrable_rep_inv_apply μ m v)
  dsimp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  simpa using m.isUnitary.inner_map_right g⁻¹ u v

omit [T2Space G] in
/-- Inner-product matrix-coefficient identity for `fourierOp μ m`. -/
theorem inner_fourierOp_right (μ : RegularProbabilityMeasure G) (m : TauCeti.IrrepModel ℂ G)
    (u v : EuclideanSpace ℂ (Fin m.dim)) :
    ⟪u, fourierOp μ m v⟫_ℂ =
      ∫ g : G, ContRepresentation.matrixCoeff m.rep m.continuous_rep u v g ∂μ.toMeasure := by
  rw [inner_fourierOp_eq_integral_inner_rep]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  exact (ContRepresentation.matrixCoeff_apply m.rep m.continuous_rep u v g).symm

omit [T2Space G] in
/-- Compatibility with `TauCeti.IrrepModel.fourierOp`: on `haarProb G`, `fourierOp` agrees with
evaluating `m.fourierOp` at the constant function `1`. -/
theorem fourierOp_haarProb_eq_model_fourierOp (m : TauCeti.IrrepModel ℂ G) :
    fourierOp (RegularProbabilityMeasure.haarProb G) m = m.fourierOp (1 : G → ℂ) := by
  have hhaar : TauCeti.haarProb G = Measure.haarProbMeasure G :=
    Measure.eq_haarProbMeasure_of_isMulLeftInvariant (TauCeti.haarProb G)
  rw [fourierOp, TauCeti.IrrepModel.fourierOp_def, RegularProbabilityMeasure.toMeasure_haarProb,
    hhaar]
  simp

/-- The noncommutative Fourier transform $\hat{\mu} \in \Delta(G)$ of a regular probability
measure `μ`, sending `π : IrrepClass ℂ G` to the matrix of `fourierOp μ (IrrepClass.model π)`. -/
noncomputable def fourierTransform (μ : RegularProbabilityMeasure G) : DeltaSemigroup G :=
  fun π ↦ matrixOfCLM (fourierOp μ (TauCeti.IrrepClass.model π))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G] in
theorem fourierTransform_apply (μ : RegularProbabilityMeasure G) (π : TauCeti.IrrepClass ℂ G) :
    fourierTransform μ π = matrixOfCLM (fourierOp μ (TauCeti.IrrepClass.model π)) := by
  rw [fourierTransform]

omit [T2Space G] in
theorem fourierTransform_entry (μ : RegularProbabilityMeasure G) (π : TauCeti.IrrepClass ℂ G)
    (j k : Fin (TauCeti.IrrepClass.model π).dim) :
    fourierTransform μ π j k =
      ∫ g : G, ⟪(TauCeti.IrrepClass.model π).rep g ((TauCeti.IrrepClass.model π).basis j),
        (TauCeti.IrrepClass.model π).basis k⟫_ℂ ∂μ.toMeasure := by
  rw [fourierTransform_apply, matrixOfCLM_apply, TauCeti.IrrepModel.basis_def]
  exact inner_fourierOp_eq_integral_inner_rep μ (TauCeti.IrrepClass.model π) _ _

/-- The Fourier transform maps the convolution identity `1 = dirac 1` to `1 : DeltaSemigroup G`. -/
@[simp]
theorem fourierTransform_one :
    fourierTransform (1 : RegularProbabilityMeasure G) = 1 := by
  funext π
  rw [Pi.one_apply, fourierTransform_apply, ← matrixOfCLM_one]
  congr 1
  ext ψ
  rw [fourierOp_apply, RegularProbabilityMeasure.toMeasure_one, integral_dirac]
  simp

/-- The Fourier transform at a Dirac mass `dirac x` is `repMatrix π x⁻¹`. -/
@[simp]
theorem fourierTransform_dirac (x : G) (π : TauCeti.IrrepClass ℂ G) :
    fourierTransform (RegularProbabilityMeasure.dirac x) π = repMatrix π x⁻¹ := by
  rw [fourierTransform_apply, repMatrix]
  congr 1
  ext ψ
  rw [fourierOp_apply, RegularProbabilityMeasure.toMeasure_dirac', integral_dirac]

omit [T2Space G] in
/-- At the trivial representation class `trivialIrrepClass G`, every probability measure has Fourier
transform equal to `1`. -/
@[simp]
theorem fourierTransform_trivialIrrepClass (μ : RegularProbabilityMeasure G) :
    fourierTransform μ (trivialIrrepClass G) = 1 := by
  rw [fourierTransform_apply, ← matrixOfCLM_one]
  congr 1
  ext ψ
  rw [fourierOp_apply]
  simp_rw [rep_trivialIrrepClass]
  simp only [one_apply_eq_self, integral_const, RegularProbabilityMeasure.measureReal_univ,
    one_smul]

/-- **Anti-multiplicativity of the noncommutative Fourier transform**:
`fourierTransform (μ * ν) = fourierTransform ν * fourierTransform μ`. -/
@[simp]
theorem fourierTransform_mul (μ ν : RegularProbabilityMeasure G) :
    fourierTransform (μ * ν) = fourierTransform ν * fourierTransform μ := by
  funext π
  rw [Pi.mul_apply, fourierTransform_apply, fourierTransform_apply, fourierTransform_apply,
    ← matrixOfCLM_comp]
  congr 1
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  let m := TauCeti.IrrepClass.model π
  have hgoal : fourierOp (μ * ν) m ψ = fourierOp ν m (fourierOp μ m ψ) := by
    rw [fourierOp_apply (μ * ν), fourierOp_apply μ]
    refine ext_inner_left ℂ fun u ↦ ?_
    have hcomm1 := (innerSL ℂ u).integral_comp_comm (integrable_rep_inv_apply (μ * ν) m ψ)
    dsimp only [innerSL_apply_apply] at hcomm1
    rw [← hcomm1]
    let f : C(G, ℂ) := ⟨fun z ↦ ⟪u, m.rep z⁻¹ ψ⟫_ℂ,
      continuous_const.inner ((m.continuous_rep.comp continuous_inv).clm_apply continuous_const)⟩
    change ∫ z : G, f z ∂(μ * ν).toMeasure =
      ⟪u, fourierOp ν m (∫ x : G, m.rep x⁻¹ ψ ∂μ.toMeasure)⟫_ℂ
    rw [RegularProbabilityMeasure.integral_mul_complex]
    have hinner : ∀ x : G, (∫ y : G, f (x * y) ∂ν.toMeasure) =
        ⟪u, fourierOp ν m (m.rep x⁻¹ ψ)⟫_ℂ := fun x ↦ by
      rw [fourierOp_apply]
      have hcomm2 := (innerSL ℂ u).integral_comp_comm
        (integrable_rep_inv_apply ν m (m.rep x⁻¹ ψ))
      dsimp only [innerSL_apply_apply] at hcomm2
      rw [← hcomm2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      change ⟪u, m.rep (x * y)⁻¹ ψ⟫_ℂ = ⟪u, m.rep y⁻¹ (m.rep x⁻¹ ψ)⟫_ℂ
      rw [mul_inv_rev, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    simp_rw [hinner]
    have hcomm3 := ((innerSL ℂ u).comp (fourierOp ν m)).integral_comp_comm
      (integrable_rep_inv_apply μ m ψ)
    simpa using hcomm3
  exact hgoal

/-- Absorbing property of Haar measure under the Fourier transform. -/
theorem fourierTransform_haarProb_mul (μ : RegularProbabilityMeasure G) :
    fourierTransform μ * fourierTransform (RegularProbabilityMeasure.haarProb G) =
      fourierTransform (RegularProbabilityMeasure.haarProb G) := by
  rw [← fourierTransform_mul, RegularProbabilityMeasure.haarProb_mul]

/-- Right-absorbing property of Haar measure under the Fourier transform. -/
theorem mul_fourierTransform_haarProb (μ : RegularProbabilityMeasure G) :
    fourierTransform (RegularProbabilityMeasure.haarProb G) * fourierTransform μ =
      fourierTransform (RegularProbabilityMeasure.haarProb G) := by
  rw [← fourierTransform_mul, RegularProbabilityMeasure.mul_haarProb]

end FourierTransform

section SynthesisBridge

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Trigonometric polynomial `x ↦ ∑ π ∈ S, d_π * tr(π(x) * B(π))` associated with a finite set
`S` and compatible matrix family `B : DeltaSemigroup G`. -/
noncomputable def fourierSynthesisMatrix (S : Finset (TauCeti.IrrepClass ℂ G))
    (B : DeltaSemigroup G) : C(G, ℂ) :=
  TauCeti.fourierSynthesis (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) S
    fun π ↦ clmOfMatrix (B π)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
@[simp]
theorem fourierSynthesisMatrix_apply (S : Finset (TauCeti.IrrepClass ℂ G))
    (B : DeltaSemigroup G) (g : G) :
    fourierSynthesisMatrix S B g =
      ∑ π ∈ S, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * B π).trace := by
  rw [fourierSynthesisMatrix, TauCeti.fourierSynthesis_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  congr 1
  rw [← trace_matrixOfCLM, matrixOfCLM_comp, repMatrix, matrixOfCLM_clmOfMatrix]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem fourierSynthesisMatrix_empty (B : DeltaSemigroup G) :
    fourierSynthesisMatrix ∅ B = 0 := by
  ext g
  simp

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem fourierSynthesisMatrix_smul (c : ℂ) (S : Finset (TauCeti.IrrepClass ℂ G))
    (B : DeltaSemigroup G) :
    c • fourierSynthesisMatrix S B = fourierSynthesisMatrix S (fun π ↦ c • B π) := by
  ext g
  simp only [ContinuousMap.smul_apply, smul_eq_mul, fourierSynthesisMatrix_apply,
    Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  ring

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem fourierSynthesisMatrix_add
    (S₁ S₂ : Finset (TauCeti.IrrepClass ℂ G))
    (B₁ B₂ : DeltaSemigroup G) :
    let _ := Classical.decEq (TauCeti.IrrepClass ℂ G)
    fourierSynthesisMatrix S₁ B₁ + fourierSynthesisMatrix S₂ B₂ =
      fourierSynthesisMatrix (S₁ ∪ S₂)
        (fun π ↦ (if π ∈ S₁ then B₁ π else 0) + (if π ∈ S₂ then B₂ π else 0)) := by
  let _ := Classical.decEq (TauCeti.IrrepClass ℂ G)
  ext g
  simp only [ContinuousMap.add_apply, fourierSynthesisMatrix_apply,
    Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun π hπ ↦ ?_
      simp [hπ]
    · intro π _ hπ
      simp [hπ]
  · rw [← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun π hπ ↦ ?_
      simp [hπ]
    · intro π _ hπ
      simp [hπ]

omit [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private def invConjSubrep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ V) {π : ContRepresentation ℂ G V}
    (U : Subrepresentation (e.conjugate π).toRepresentation) :
    Subrepresentation π.toRepresentation where
  toSubmodule :=
    { carrier := {v : V | e.conjugation v ∈ U.toSubmodule}
      add_mem' {a b} ha hb := by
        change e.conjugation (a + b) ∈ U.toSubmodule; rw [map_add]; exact add_mem ha hb
      zero_mem' := by
        change e.conjugation 0 ∈ U.toSubmodule; rw [map_zero]; exact U.toSubmodule.zero_mem
      smul_mem' c {v} hv := by
        change e.conjugation (c • v) ∈ U.toSubmodule
        rw [map_smulₛₗ]; exact U.toSubmodule.smul_mem (starRingEnd ℂ c) hv }
  apply_mem_toSubmodule g v hv := by
    change e.conjugation (π g v) ∈ U.toSubmodule
    have hmem := U.apply_mem_toSubmodule g (hv : e.conjugation v ∈ U.toSubmodule)
    change e.conjugate π g (e.conjugation v) ∈ U.toSubmodule at hmem
    rwa [e.conjugate_apply, e.conjCLM_apply, e.conjugation_conjugation] at hmem

omit [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma isIrreducible_conjugate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ V) {π : ContRepresentation ℂ G V}
    (hπ : π.toRepresentation.IsIrreducible) :
    (e.conjugate π).toRepresentation.IsIrreducible := by
  have : IsSimpleOrder (Subrepresentation π.toRepresentation) := hπ
  have hnt : Nontrivial (Subrepresentation (e.conjugate π).toRepresentation) :=
    ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (α := Subrepresentation π.toRepresentation) <|
      Subrepresentation.ext <| Submodule.ext fun x ↦
        ⟨fun hx ↦ hx.symm ▸ (⊤ : Submodule ℂ V).zero_mem, fun _ ↦ by
          have hx : e.conjugation x ∈
              (⊤ : Subrepresentation (e.conjugate π).toRepresentation).toSubmodule :=
            Submodule.mem_top
          rw [← h] at hx; have h0 : e.conjugation x = 0 := hx
          rw [← e.conjugation_conjugation x, h0, map_zero]; exact Submodule.zero_mem _⟩⟩⟩
  refine { toNontrivial := hnt, eq_bot_or_eq_top := fun U ↦ ?_ }
  rcases eq_bot_or_eq_top (invConjSubrep e U) with hbot | htop
  · left; refine Subrepresentation.ext (Submodule.ext fun x ↦
      ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ U.toSubmodule.zero_mem⟩)
    have hx' : e.conjugation x ∈ (invConjSubrep e U).toSubmodule := by
      change e.conjugation (e.conjugation x) ∈ U.toSubmodule; rwa [e.conjugation_conjugation]
    rw [hbot] at hx'; have h0 : e.conjugation x = 0 := hx'
    rw [← e.conjugation_conjugation x, h0, map_zero]; exact Submodule.zero_mem _
  · right; refine Subrepresentation.ext (Submodule.ext fun x ↦
      ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩)
    have hx' : e.conjugation x ∈ (invConjSubrep e U).toSubmodule := by
      rw [htop]; exact Submodule.mem_top
    change e.conjugation (e.conjugation x) ∈ U.toSubmodule at hx'
    rwa [e.conjugation_conjugation] at hx'

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma matrixCoeff_model_eq_fourierSynthesisMatrix (π₀ : TauCeti.IrrepClass ℂ G)
    (u w : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model π₀).dim)) :
    ∃ (π₁ : TauCeti.IrrepClass ℂ G) (B : DeltaSemigroup G),
      ContRepresentation.matrixCoeff (TauCeti.IrrepClass.model π₀).rep
        (TauCeti.IrrepClass.model π₀).continuous_rep u w =
        fourierSynthesisMatrix {π₁} B := by
  classical
  let m₀ := TauCeti.IrrepClass.model π₀
  let e₀ := m₀.basis
  let mConj : TauCeti.IrrepModel ℂ G :=
    { dim := m₀.dim
      rep := e₀.conjugate m₀.rep
      continuous_rep := e₀.continuous_conjugate m₀.rep m₀.continuous_rep
      isUnitary := e₀.isUnitary_conjugate m₀.isUnitary
      isIrreducible := isIrreducible_conjugate e₀ m₀.isIrreducible }
  obtain ⟨π₁, eqv, heqv⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq mConj.dim mConj.rep
    mConj.continuous_rep mConj.isUnitary mConj.isIrreducible
  let u₁ := eqv (e₀.conjugation u)
  let w₁ := eqv (e₀.conjugation w)
  let T : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model π₁).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model π₁).dim) :=
    (((TauCeti.IrrepClass.model π₁).dim : ℂ)⁻¹) • ((innerSL ℂ w₁).smulRight u₁)
  let B : DeltaSemigroup G := fun π ↦
    if hπ : π = π₁ then hπ ▸ matrixOfCLM T else 0
  refine ⟨π₁, B, ContinuousMap.ext fun g ↦ ?_⟩
  have hBπ₁ : B π₁ = matrixOfCLM T := by simp [B]
  have hstar_eq : ContRepresentation.matrixCoeff m₀.rep m₀.continuous_rep u w g =
      ⟪w₁, (TauCeti.IrrepClass.model π₁).rep g u₁⟫_ℂ := by
    have h1 := congrArg (fun φ : C(G, ℂ) ↦ star (φ g))
      (e₀.star_matrixCoeff_eq_matrixCoeff_conjugate m₀.rep m₀.continuous_rep u w)
    have h2 : Continuous (ContinuousLinearEquiv.congr eqv.toContinuousLinearEquiv mConj.rep) :=
      heqv.symm ▸ (TauCeti.IrrepClass.model π₁).continuous_rep
    have h3 := congrArg (fun φ : C(G, ℂ) ↦ φ g)
      (eqv.matrixCoeff_congr (π := mConj.rep) h2 (e₀.conjugation u) (e₀.conjugation w))
    have h4 : ContRepresentation.matrixCoeff m₀.rep m₀.continuous_rep u w g =
        star (ContRepresentation.matrixCoeff (TauCeti.IrrepClass.model π₁).rep
          (TauCeti.IrrepClass.model π₁).continuous_rep u₁ w₁ g) := by
      have h1' : ContRepresentation.matrixCoeff m₀.rep m₀.continuous_rep u w g =
          star ((ContRepresentation.matrixCoeff mConj.rep mConj.continuous_rep
            (e₀.conjugation u) (e₀.conjugation w)) g) := by
        simp [mConj]
      rw [h1', ← h3]
      congr 1
      change ContRepresentation.matrixCoeff
          (ContinuousLinearEquiv.congr eqv.toContinuousLinearEquiv mConj.rep) h2 _ _ g = _
      simp_rw [heqv]
      rfl
    rw [h4, ContRepresentation.matrixCoeff_apply, RCLike.star_def, inner_conj_symm]
  rw [hstar_eq, fourierSynthesisMatrix_apply, Finset.sum_singleton, hBπ₁]
  rw [repMatrix, ← matrixOfCLM_comp, trace_matrixOfCLM]
  let m₁ := TauCeti.IrrepClass.model π₁
  have htr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m₁.dim)) (m₁.rep g ∘L T).toLinearMap =
      ((m₁.dim : ℂ)⁻¹) * ⟪w₁, m₁.rep g u₁⟫_ℂ := by
    rw [LinearMap.trace_eq_sum_inner _ m₁.basis]
    have hsum : ∀ k : Fin m₁.dim,
        ⟪m₁.basis k, (m₁.rep g ∘L T).toLinearMap (m₁.basis k)⟫_ℂ =
          ((m₁.dim : ℂ)⁻¹) * (⟪w₁, m₁.basis k⟫_ℂ * ⟪m₁.basis k, m₁.rep g u₁⟫_ℂ) := fun k ↦ by
      change ⟪m₁.basis k, m₁.rep g (((m₁.dim : ℂ)⁻¹) • (⟪w₁, m₁.basis k⟫_ℂ • u₁))⟫_ℂ = _
      rw [map_smul, map_smul, inner_smul_right, inner_smul_right]
    simp_rw [hsum, ← Finset.mul_sum]
    congr 1
    have hexp : ∑ k : Fin m₁.dim, ⟪m₁.basis k, m₁.rep g u₁⟫_ℂ • m₁.basis k = m₁.rep g u₁ :=
      m₁.basis.sum_repr' (m₁.rep g u₁)
    calc ∑ k : Fin m₁.dim, ⟪w₁, m₁.basis k⟫_ℂ * ⟪m₁.basis k, m₁.rep g u₁⟫_ℂ
        = ∑ k : Fin m₁.dim, ⟪m₁.basis k, m₁.rep g u₁⟫_ℂ * ⟪w₁, m₁.basis k⟫_ℂ :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ⟪w₁, ∑ k : Fin m₁.dim, ⟪m₁.basis k, m₁.rep g u₁⟫_ℂ • m₁.basis k⟫_ℂ := by
          simp [inner_sum, inner_smul_right]
      _ = ⟪w₁, m₁.rep g u₁⟫_ℂ := by rw [hexp]
  have hd0 : (m₁.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.dim_pos.ne'
  have hgoal : (m₁.dim : ℂ) *
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m₁.dim)) (m₁.rep g ∘L T).toLinearMap =
      ⟪w₁, m₁.rep g u₁⟫_ℂ := by
    rw [htr, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  exact hgoal.symm

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_fourierSynthesisMatrix_eq_of_isRepresentative {f : C(G, ℂ)}
    (hf : TauCeti.IsRepresentative f) :
    ∃ (S : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G),
      f = fourierSynthesisMatrix S B := by
  classical
  obtain ⟨n, ρ, hρ, hu, v, w, rfl⟩ := TauCeti.isRepresentative_iff_exists_isUnitary.mp hf
  obtain ⟨k, U, hirr, _, hint, _⟩ := hu.exists_orthogonal_irreducible_decomposition
  obtain ⟨x, hx⟩ := hint.2 v
  let dec : Fin k → EuclideanSpace ℂ (Fin n) := fun i ↦ ((x i : (U i).toSubmodule) : _)
  have hv_sum : v = ∑ i : Fin k, dec i := by
    rw [← hx, ← DirectSum.sum_support_of x]
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    refine Finset.sum_subset (f := dec) (Finset.subset_univ x.support) fun i _ hi ↦ ?_
    dsimp only [dec]
    rw [DFinsupp.notMem_support_iff.mp hi]
    rfl
  have hf_sum : ContRepresentation.matrixCoeff ρ hρ v w =
      ∑ i : Fin k, ContRepresentation.matrixCoeff ρ hρ (dec i) w := by
    ext g
    rw [ContRepresentation.matrixCoeff_apply, ContinuousMap.sum_apply, hv_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContRepresentation.matrixCoeff_apply]
  have hterm : ∀ i : Fin k, ∃ (S : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G),
      ContRepresentation.matrixCoeff ρ hρ (dec i) w = fourierSynthesisMatrix S B := fun i ↦ by
    let W := (U i).toSubmodule
    have hU : ∀ g, ∀ y ∈ W, ρ g y ∈ W := fun g y hy ↦ (U i).apply_mem_toSubmodule g hy
    let ρW := ContRepresentation.subrepresentation ρ W hU
    have hρW : Continuous ρW := ContRepresentation.continuous_subrepresentation hρ
    have huW : ρW.IsUnitary := hu.subrepresentation hU
    have hirrW : ρW.toRepresentation.IsIrreducible := by
      rw [ContRepresentation.toRepresentation_subrepresentation]
      exact hirr i
    have hproj : ContRepresentation.matrixCoeff ρ hρ (dec i) w =
        ContRepresentation.matrixCoeff ρ hρ (dec i) (W.starProjection w) := by
      ext g
      rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply]
      calc ⟪ρ g (dec i), w⟫_ℂ
          = ⟪W.starProjection (ρ g (dec i)), w⟫_ℂ := by
            rw [Submodule.starProjection_eq_self_iff.2 (hU g _ (x i).2)]
        _ = ⟪ρ g (dec i), W.starProjection w⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right _ _ _
    have hsub := ContRepresentation.matrixCoeff_subrepresentation (π := ρ) (hπ := hρ) hU
      (x i) ⟨W.starProjection w, W.starProjection_apply_mem w⟩
    let e := (stdOrthonormalBasis ℂ W).repr
    obtain ⟨πᵢ, e', he'⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq _
      (ContinuousLinearEquiv.congr e.toContinuousLinearEquiv ρW)
      (ContinuousLinearEquiv.continuous_congr _ hρW) (huW.congr e)
      (ContinuousLinearEquiv.isIrreducible_congr _ hirrW)
    have hcon : ContRepresentation.matrixCoeff ρW hρW (x i)
        ⟨W.starProjection w, W.starProjection_apply_mem w⟩ =
        ContRepresentation.matrixCoeff (TauCeti.IrrepClass.model πᵢ).rep
          (TauCeti.IrrepClass.model πᵢ).continuous_rep
          (e' (e (x i))) (e' (e ⟨W.starProjection w, W.starProjection_apply_mem w⟩)) := by
      ext g
      have hg : (TauCeti.IrrepClass.model πᵢ).rep g =
          ContinuousLinearEquiv.congr e'.toContinuousLinearEquiv
            (ContinuousLinearEquiv.congr e.toContinuousLinearEquiv ρW) g := by rw [he']
      rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply, hg]
      simp
    obtain ⟨π₁, B, hB⟩ := matrixCoeff_model_eq_fourierSynthesisMatrix πᵢ
      (e' (e (x i))) (e' (e ⟨W.starProjection w, W.starProjection_apply_mem w⟩))
    refine ⟨{π₁}, B, ?_⟩
    rw [hproj, ← hsub, hcon, hB]
  choose Si Bi hBi using hterm
  have hsum_step : ∀ s : Finset (Fin k), ∃ (S : Finset (TauCeti.IrrepClass ℂ G))
      (B : DeltaSemigroup G),
      (∑ i ∈ s, ContRepresentation.matrixCoeff ρ hρ (dec i) w) =
        fourierSynthesisMatrix S B := fun s ↦ by
    induction s using Finset.induction with
    | empty => exact ⟨∅, 0, (fourierSynthesisMatrix_empty (G := G) 0).symm⟩
    | insert a s ha ih =>
        obtain ⟨Ss, Bs, hBs⟩ := ih
        rw [Finset.sum_insert ha, hBi a, hBs, fourierSynthesisMatrix_add]
        exact ⟨_, _, rfl⟩
  obtain ⟨S, B, hSB⟩ := hsum_step Finset.univ
  exact ⟨S, B, hf_sum.trans hSB⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Every element of `TauCeti.representativeSubmodule ℂ G` is a finite Fourier synthesis polynomial
`fourierSynthesisMatrix S B`. -/
theorem exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule {f : C(G, ℂ)}
    (hf : f ∈ TauCeti.representativeSubmodule ℂ G) :
    ∃ (S : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G),
      f = fourierSynthesisMatrix S B := by
  classical
  rw [TauCeti.representativeSubmodule_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact exists_fourierSynthesisMatrix_eq_of_isRepresentative hx
  | zero => exact ⟨∅, 0, (fourierSynthesisMatrix_empty (G := G) 0).symm⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨S₁, B₁, rfl⟩ := ihx
      obtain ⟨S₂, B₂, rfl⟩ := ihy
      exact ⟨_, _, fourierSynthesisMatrix_add S₁ S₂ B₁ B₂⟩
  | smul c x _ ih =>
      obtain ⟨S, B, rfl⟩ := ih
      exact ⟨S, fun π ↦ c • B π, fourierSynthesisMatrix_smul c S B⟩

omit [T2Space G] in
/-- Fundamental pairing formula between a compatible family `fourierTransform μ` and
trigonometric polynomials:
`∑ π ∈ S, d_π * tr(π(g) * μ^(π) * B(π)) = ∫ h, fourierSynthesisMatrix S B (g * h⁻¹) ∂μ`. -/
theorem sum_trace_repMatrix_mul_fourierTransform (μ : RegularProbabilityMeasure G)
    (S : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G) (g : G) :
    ∑ π ∈ S, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * fourierTransform μ π * B π).trace =
      ∫ h : G, fourierSynthesisMatrix S B (g * h⁻¹) ∂μ.toMeasure := by
  have hterm : ∀ π ∈ S,
      ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * fourierTransform μ π * B π).trace =
        ∫ h : G, ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π (g * h⁻¹) * B π).trace ∂μ.toMeasure := by
    intro π _
    let e := EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ
    have hL : (repMatrix π g * fourierTransform μ π * B π).trace =
        ∑ i : Fin (TauCeti.IrrepClass.model π).dim,
          ⟪e i, (TauCeti.IrrepClass.model π).rep g
            (fourierOp μ (TauCeti.IrrepClass.model π) (clmOfMatrix (B π) (e i)))⟫_ℂ := by
      rw [fourierTransform_apply, repMatrix, ← matrixOfCLM_clmOfMatrix (B π),
        ← matrixOfCLM_comp, ← matrixOfCLM_comp, trace_matrixOfCLM,
        LinearMap.trace_eq_sum_inner _ e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e]
    have hR : ∀ h : G, (repMatrix π (g * h⁻¹) * B π).trace =
        ∑ i : Fin (TauCeti.IrrepClass.model π).dim,
          ⟪e i, (TauCeti.IrrepClass.model π).rep g
            ((TauCeti.IrrepClass.model π).rep h⁻¹ (clmOfMatrix (B π) (e i)))⟫_ℂ := fun h ↦ by
      rw [repMatrix, ← matrixOfCLM_clmOfMatrix (B π), ← matrixOfCLM_comp, trace_matrixOfCLM,
        LinearMap.trace_eq_sum_inner _ e]
      simp_rw [matrixOfCLM_clmOfMatrix]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪e i, (TauCeti.IrrepClass.model π).rep (g * h⁻¹) (clmOfMatrix (B π) (e i))⟫_ℂ = _
      rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hint_i : ∀ i : Fin (TauCeti.IrrepClass.model π).dim, Integrable
        (fun h : G ↦ ⟪e i, (TauCeti.IrrepClass.model π).rep g
          ((TauCeti.IrrepClass.model π).rep h⁻¹ (clmOfMatrix (B π) (e i)))⟫_ℂ) μ.toMeasure :=
      fun i ↦ by
        have h1 : Continuous fun h : G ↦
            (TauCeti.IrrepClass.model π).rep h⁻¹ (clmOfMatrix (B π) (e i)) :=
          ((TauCeti.IrrepClass.model π).continuous_rep.comp continuous_inv).clm_apply
            continuous_const
        have h2 : Continuous fun h : G ↦ (TauCeti.IrrepClass.model π).rep g
            ((TauCeti.IrrepClass.model π).rep h⁻¹ (clmOfMatrix (B π) (e i))) :=
          ((TauCeti.IrrepClass.model π).rep g).continuous.comp h1
        exact (continuous_const.inner h2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hL]
    simp_rw [hR]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fourierOp_apply]
    have hcomm := ((innerSL ℂ (e i)).comp ((TauCeti.IrrepClass.model π).rep g)).integral_comp_comm
      (integrable_rep_inv_apply μ (TauCeti.IrrepClass.model π) (clmOfMatrix (B π) (e i)))
    simpa using hcomm.symm
  rw [Finset.sum_congr rfl hterm]
  have hint_π : ∀ π ∈ S, Integrable
      (fun h : G ↦ ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π (g * h⁻¹) * B π).trace) μ.toMeasure := fun π _ ↦ by
    let e := EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ
    have hfun : (fun h : G ↦ (((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π (g * h⁻¹) * B π).trace)) =
        fun h : G ↦ ((TauCeti.IrrepClass.model π).dim : ℂ) *
          ∑ i : Fin (TauCeti.IrrepClass.model π).dim,
            ⟪e i, (TauCeti.IrrepClass.model π).rep (g * h⁻¹) (clmOfMatrix (B π) (e i))⟫_ℂ := by
      ext h
      congr 1
      rw [repMatrix, ← matrixOfCLM_clmOfMatrix (B π), ← matrixOfCLM_comp, trace_matrixOfCLM,
        LinearMap.trace_eq_sum_inner _ e]
      simp_rw [matrixOfCLM_clmOfMatrix]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e]
    rw [hfun]
    have hcont_i : ∀ i : Fin (TauCeti.IrrepClass.model π).dim,
        Continuous fun h : G ↦ ⟪e i, (TauCeti.IrrepClass.model π).rep (g * h⁻¹)
          (clmOfMatrix (B π) (e i))⟫_ℂ := fun i ↦
      continuous_const.inner
        (((TauCeti.IrrepClass.model π).continuous_rep.comp
          (continuous_const.mul continuous_inv)).clm_apply continuous_const)
    exact (integrable_finsetSum _ fun i _ ↦
      (hcont_i i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [← integral_finsetSum S hint_π]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  exact (fourierSynthesisMatrix_apply S B (g * h⁻¹)).symm

omit [T2Space G] in
/-- Direct pairing formula for integrating `fourierSynthesisMatrix S B` against `μ`:
`∫ g, fourierSynthesisMatrix S B g ∂μ = ∑ π ∈ S, d_π * tr((μ^(π))ᴴ * B(π))`. -/
theorem integral_fourierSynthesisMatrix (μ : RegularProbabilityMeasure G)
    (S : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G) :
    ∫ g : G, fourierSynthesisMatrix S B g ∂μ.toMeasure =
      ∑ π ∈ S, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        ((fourierTransform μ π)ᴴ * B π).trace := by
  have hint : ∀ π ∈ S, Integrable
      (fun g : G ↦ ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * B π).trace) μ.toMeasure := fun π _ ↦ by
    let e := EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ
    have hfun : (fun g : G ↦ (((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * B π).trace)) =
        fun g : G ↦ ((TauCeti.IrrepClass.model π).dim : ℂ) *
          ∑ i : Fin (TauCeti.IrrepClass.model π).dim,
            ⟪e i, (TauCeti.IrrepClass.model π).rep g (clmOfMatrix (B π) (e i))⟫_ℂ := by
      ext g
      congr 1
      rw [repMatrix, ← matrixOfCLM_clmOfMatrix (B π), ← matrixOfCLM_comp, trace_matrixOfCLM,
        LinearMap.trace_eq_sum_inner _ e]
      simp_rw [matrixOfCLM_clmOfMatrix]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e]
    rw [hfun]
    exact (integrable_finsetSum _ fun i _ ↦
      (continuous_const.inner
        ((TauCeti.IrrepClass.model π).continuous_rep.clm_apply
          continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
  calc ∫ g : G, fourierSynthesisMatrix S B g ∂μ.toMeasure
      = ∫ g : G, ∑ π ∈ S, ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * B π).trace ∂μ.toMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        exact fourierSynthesisMatrix_apply S B g
    _ = ∑ π ∈ S, ∫ g : G, ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * B π).trace ∂μ.toMeasure := integral_finsetSum S hint
    _ = ∑ π ∈ S, ((TauCeti.IrrepClass.model π).dim : ℂ) *
          ((fourierTransform μ π)ᴴ * B π).trace := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [integral_const_mul]
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        have hint_jk : ∀ j k : Fin (TauCeti.IrrepClass.model π).dim,
            Integrable (fun g : G ↦ repMatrix π g j k * B π k j) μ.toMeasure := fun j k ↦ by
          let e := EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ
          have hfun : (fun g : G ↦ repMatrix π g j k * B π k j) =
              fun g : G ↦ ⟪e j, (TauCeti.IrrepClass.model π).rep g (e k)⟫_ℂ * B π k j := by
            ext g
            rw [repMatrix, matrixOfCLM_apply]
          rw [hfun]
          exact ((continuous_const.inner
            ((TauCeti.IrrepClass.model π).continuous_rep.clm_apply
              continuous_const)).mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hsum_j : ∀ j : Fin (TauCeti.IrrepClass.model π).dim,
            Integrable (fun g : G ↦ ∑ k, repMatrix π g j k * B π k j) μ.toMeasure := fun j ↦
          integrable_finsetSum _ fun k _ ↦ hint_jk j k
        rw [integral_finsetSum _ fun j _ ↦ hsum_j j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_mul_const]
        congr 1
        rw [Matrix.conjTranspose_apply, fourierTransform_entry, TauCeti.IrrepModel.basis_def,
          RCLike.star_def, ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        dsimp only [repMatrix]
        rw [matrixOfCLM_apply]
        exact (inner_conj_symm _ _).symm

end SynthesisBridge

section FourierInjectivityAndNonRegularity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Injectivity of the noncommutative Fourier transform** on `RegularProbabilityMeasure G` for
every compact Hausdorff topological group `G`. -/
theorem fourierTransform_injective :
    Function.Injective (fourierTransform (G := G)) := by
  intro μ ν h
  have h_rep : ∀ φ ∈ TauCeti.representativeSubmodule ℂ G,
      ∫ g : G, φ g ∂μ.toMeasure = ∫ g : G, φ g ∂ν.toMeasure := by
    intro φ hφ
    obtain ⟨S, B, rfl⟩ := exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule hφ
    rw [integral_fourierSynthesisMatrix, integral_fourierSynthesisMatrix, h]
  refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
  let fC : C(G, ℂ) := ⟨fun g ↦ (f g : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hdense : Dense (TauCeti.representativeSubmodule ℂ G : Set C(G, ℂ)) :=
    TauCeti.dense_representativeSubmodule ℂ G
  have h_eq_C : ∫ g : G, fC g ∂μ.toMeasure = ∫ g : G, fC g ∂ν.toMeasure := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨φ, hφS, hφdist⟩ := Metric.mem_closure_iff.mp (hdense fC) (ε / 2) (half_pos hε)
    rw [dist_comm, dist_eq_norm] at hφdist
    have hint_diff : ∀ ρ : RegularProbabilityMeasure G,
        ‖∫ g : G, fC g ∂ρ.toMeasure - ∫ g : G, φ g ∂ρ.toMeasure‖ ≤ ε / 2 := fun ρ ↦ by
      rw [← integral_sub
        (fC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      calc ‖∫ g : G, (fC g - φ g) ∂ρ.toMeasure‖
          ≤ ∫ g : G, ‖fC g - φ g‖ ∂ρ.toMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, (ε / 2) ∂ρ.toMeasure :=
            integral_mono
              ((fC - φ).continuous.norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _)
              fun g ↦ le_trans (ContinuousMap.norm_coe_le_norm (fC - φ) g)
                (by simpa [norm_sub_rev] using hφdist.le)
        _ = ε / 2 := by simp [ρ.measureReal_univ]
    rw [dist_eq_norm]
    calc ‖∫ g : G, fC g ∂μ.toMeasure - ∫ g : G, fC g ∂ν.toMeasure‖
        = ‖(∫ g : G, fC g ∂μ.toMeasure - ∫ g : G, φ g ∂μ.toMeasure) -
            (∫ g : G, fC g ∂ν.toMeasure - ∫ g : G, φ g ∂ν.toMeasure)‖ := by
          rw [h_rep φ hφS]; ring_nf
      _ ≤ ‖∫ g : G, fC g ∂μ.toMeasure - ∫ g : G, φ g ∂μ.toMeasure‖ +
            ‖∫ g : G, fC g ∂ν.toMeasure - ∫ g : G, φ g ∂ν.toMeasure‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hint_diff μ) (hint_diff ν)
      _ = ε := add_halves ε
  have hre := congrArg Complex.re h_eq_C
  have hre_eval : ∀ ρ : RegularProbabilityMeasure G,
      (∫ g : G, fC g ∂ρ.toMeasure).re = ∫ g : G, f g ∂ρ.toMeasure := fun ρ ↦ by
    have hcomm := Complex.reCLM.integral_comp_comm
      (fC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (μ := ρ.toMeasure)
    simpa [fC] using hcomm.symm
  rw [hre_eval μ, hre_eval ν] at hre
  exact hre

variable (G) in
/-- Injective monoid embedding of `RegularProbabilityMeasure G` into `(DeltaSemigroup G)ᵐᵒᵖ`
via `MulOpposite.op ∘ fourierTransform`. -/
noncomputable def fourierTransformOppositeHom :
    RegularProbabilityMeasure G →* (DeltaSemigroup G)ᵐᵒᵖ where
  toFun μ := MulOpposite.op (fourierTransform μ)
  map_one' := by simp
  map_mul' μ ν := by simp

theorem fourierTransformOppositeHom_injective :
    Function.Injective (fourierTransformOppositeHom G) := fun _ _ h ↦
  fourierTransform_injective (MulOpposite.op_injective h)

variable (G) in
/-- Injective semigroup embedding of `RegularProbabilityMeasure G` into `(SMapSemigroup G)ᵐᵒᵖ`. -/
noncomputable def fourierTransformSMapOppositeHom :
    RegularProbabilityMeasure G →ₙ* (SMapSemigroup G)ᵐᵒᵖ where
  toFun μ := MulOpposite.op (deltaToSMapHom G (fourierTransform μ))
  map_mul' μ ν := by
    simp only [fourierTransform_mul]
    rw [← MulOpposite.op_mul, ← (deltaToSMapHom G).map_mul]

theorem fourierTransformSMapOppositeHom_injective :
    Function.Injective (fourierTransformSMapOppositeHom G) := fun _ _ h ↦
  fourierTransform_injective (deltaToSMapHom_injective G (MulOpposite.op_injective h))

variable (G) in
/-- The Fourier image $\widehat{P(G)}$ as a subsemigroup of `DeltaSemigroup G`. -/
noncomputable def fourierTransformSubsemigroup :
    Subsemigroup (DeltaSemigroup G) where
  carrier := Set.range (fourierTransform (G := G))
  mul_mem' := by
    rintro _ _ ⟨μ, rfl⟩ ⟨ν, rfl⟩
    exact ⟨ν * μ, fourierTransform_mul ν μ⟩

@[simp]
theorem mem_fourierTransformSubsemigroup_iff {γ : DeltaSemigroup G} :
    γ ∈ fourierTransformSubsemigroup G ↔ ∃ μ : RegularProbabilityMeasure G,
      fourierTransform μ = γ := Iff.rfl

/-- Because `fourierTransform` is a semigroup anti-isomorphism onto
`fourierTransformSubsemigroup G`, $\widehat{P(G)}$ is not algebraically regular for any
nontrivial compact Hausdorff group `G`. -/
theorem not_isRegular_fourierTransformSubsemigroup [Nontrivial G] :
    ¬ Semigroup.IsRegular (fourierTransformSubsemigroup G) := by
  intro hreg
  have hP : Semigroup.IsRegular (RegularProbabilityMeasure G) := by
    intro μ
    obtain ⟨⟨γ, ν, hν⟩, hmul⟩ := hreg ⟨fourierTransform μ, μ, rfl⟩
    refine ⟨ν, fourierTransform_injective ?_⟩
    have hval := congrArg Subtype.val hmul
    change fourierTransform μ * γ * fourierTransform μ = fourierTransform μ at hval
    rw [fourierTransform_mul, fourierTransform_mul, hν, ← mul_assoc]
    exact hval
  exact not_isRegular_regularProbabilityMeasure (G := G) hP

end FourierInjectivityAndNonRegularity

end Papers.arxiv_2204_09478
