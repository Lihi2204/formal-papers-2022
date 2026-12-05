module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Augmentation-Based Preconditioners for Saddle-Point Systems with Singular Leading Blocks",
   arXiv:2206.13624 (v1), https://arxiv.org/abs/2206.13624v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13624.Background
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Saddle-Point Positive Eigenvalue Lower Bounds

Formalization of the Section 2.2 positive eigenvalue lower bound for saddle-point systems with
singular leading blocks in Bradley–Greif (`arXiv:2206.13624v1`) under standard Lean axioms:

1. **Spectral, singular-value, and principal-angle quantities**: `smallestPosEigenvalue`,
   `smallestSingularValue`, and `minPrincipalCosine` with `_def`, nonnegativity, strict positivity
   / disjointness characterizations (`smallestPosEigenvalue_pos_iff`,
   `exists_eigenvalue_eq_smallestPosEigenvalue`, `smallestSingularValue_pos_iff`,
   `minPrincipalCosine_lt_one_iff_disjoint`), and Euclidean coercivity / inner-product bounds.
2. **Positive eigenvalue lower bound for saddle-point matrices**:
   lower bound
   $\min\{\mu_{\min}^+(1 - \cos\theta_{\min}), \sigma_{\min}\sqrt{1 - \cos\theta_{\min}}\}$
   for every positive eigenvalue $\lambda > 0$ of `saddleMatrix A B` (stated for `toEuclideanLin`
   eigenpairs, `mulVec` eigenpairs, and the complex `spectrum`), together with strict positivity
   of the lower bound in the maximally rank-deficient regime
   (`pos_eigenvalue_saddleMatrix_lower_bound_pos` and `pos_eigenvalue_saddleMatrix_pos_and_ge`).
3. **Non-vacuity witness**: concrete `Fin 2` / `Fin 1` realization
   `exists_spectralBounds_bnd_witness`.

## Main declarations

- Quantities & coercivity: `smallestPosEigenvalue`, `smallestPosEigenvalue_def`,
  `smallestPosEigenvalue_nonneg`, `smallestPosEigenvalue_le_eigenvalues_of_pos`,
  `smallestPosEigenvalue_pos_iff`, `exists_eigenvalue_eq_smallestPosEigenvalue`,
  `smallestPosEigenvalue_mul_norm_le_norm_of_mem_range`, `smallestSingularValue`,
  `smallestSingularValue_def`, `smallestSingularValue_nonneg`, `smallestSingularValue_pos_iff`,
  `smallestSingularValue_mul_norm_le`, `minPrincipalCosine`, `minPrincipalCosine_def`,
  `minPrincipalCosine_nonneg`, `minPrincipalCosine_le_one`,
  `minPrincipalCosine_eq_norm_cosThetaMap`, `minPrincipalCosine_lt_one_iff_disjoint`,
  `abs_inner_le_minPrincipalCosine_mul_norm`.
- Positive eigenvalue lower bound: `pos_eigenvalue_saddleMatrix_ge`,
  `pos_eigenvalue_saddleMatrix_ge_of_mulVec`, `pos_eigenvalue_saddleMatrix_ge_of_mem_spectrum`,
  `pos_eigenvalue_saddleMatrix_lower_bound_pos`, `pos_eigenvalue_saddleMatrix_pos_and_ge`.
- Witness: `exists_spectralBounds_bnd_witness`.

## Source correspondence

Corresponds to `bg22.tex` (`arXiv:2206.13624v1`, lines 194–202):
- Section 2.2, `\label{thm:mrd_K_bnd}`: `pos_eigenvalue_saddleMatrix_ge`,
  `pos_eigenvalue_saddleMatrix_ge_of_mulVec`, `pos_eigenvalue_saddleMatrix_ge_of_mem_spectrum`,
  `pos_eigenvalue_saddleMatrix_lower_bound_pos`, `pos_eigenvalue_saddleMatrix_pos_and_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_13624

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### Private Helpers -/

private lemma finrank_range_of_hasFullRowRank {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card m := by
  rw [LinearMap.range_eq_top.mpr ((hasFullRowRank_def B).mp hB), finrank_top, Module.finrank_pi]

private lemma card_le_of_hasFullRowRank {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    Fintype.card m ≤ Fintype.card n := by
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, finrank_range_of_hasFullRowRank hB] at hrnB
  omega

private lemma rank_eq_card_sub_of_finrank_ker_eq {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hB : B.HasFullRowRank)
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m) :
    A.rank = Fintype.card n - Fintype.card m := by
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hm := card_le_of_hasFullRowRank hB
  rw [Module.finrank_fintype_fun_eq_card] at hrnA
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card n - Fintype.card m
  omega

private lemma isCompl_ker_of_finrank_ker_eq {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m) :
    IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr hker
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrangeB := finrank_range_of_hasFullRowRank hB
  rw [Module.finrank_fintype_fun_eq_card] at hrnB ⊢
  omega

private lemma isSymmetric_toEuclideanLin_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : A.toEuclideanLin.IsSymmetric := by
  rw [isSymmetric_toEuclideanLin_iff]
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq

private lemma toEuclideanLin_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = (hA.eigenvalues i) • hA.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  simpa only [toLpLin_apply, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis i

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using toEuclideanLin_conjTranspose_eq_adjoint B

private lemma exists_mulVec_eq_smul_of_mem_spectrum_map_ofReal {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : (lam : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal)) :
    ∃ z : ι → ℝ, z ≠ 0 ∧ M *ᵥ z = lam • z := by
  rw [spectrum.mem_iff] at hlam
  have hnotunit : ¬ IsUnit (algebraMap ℝ (Matrix ι ι ℝ) lam - M) := by
    intro hu
    apply hlam
    have hmap : (algebraMap ℝ (Matrix ι ι ℝ) lam - M).map (algebraMap ℝ ℂ) =
        algebraMap ℂ (Matrix ι ι ℂ) (lam : ℂ) - M.map Complex.ofReal := by
      ext i j
      by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
    rw [← hmap]
    exact hu.map (RingHom.mapMatrix (algebraMap ℝ ℂ))
  have hnotinj : ¬ Function.Injective (algebraMap ℝ (Matrix ι ι ℝ) lam - M).mulVec :=
    fun hinj ↦ hnotunit (mulVec_injective_iff_isUnit.mp hinj)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨z₁, z₂, heq, hne⟩ := hnotinj
  refine ⟨z₁ - z₂, sub_ne_zero.mpr hne, ?_⟩
  have hsub : (algebraMap ℝ (Matrix ι ι ℝ) lam - M) *ᵥ (z₁ - z₂) = 0 := by
    rw [mulVec_sub, heq, sub_self]
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hsub
  exact hsub.symm

/-! ### 1. Smallest Positive Eigenvalue, Smallest Singular Value, and Principal Cosine -/

section SpectralQuantities

/-- The smallest strictly positive eigenvalue $\mu_{\min}^+(A)$ of a real symmetric matrix `A`
(evaluating to `0` when `A` is not Hermitian or has no positive eigenvalues). -/
noncomputable def smallestPosEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ℝ :=
  if hA : A.IsHermitian then
    sInf {μ : ℝ | 0 < μ ∧ ∃ i : n, hA.eigenvalues i = μ}
  else 0

/-- Definitional expansion of `smallestPosEigenvalue`. -/
theorem smallestPosEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    smallestPosEigenvalue A =
      if hA : A.IsHermitian then
        sInf {μ : ℝ | 0 < μ ∧ ∃ i : n, hA.eigenvalues i = μ}
      else 0 := by
  rfl

/-- `smallestPosEigenvalue A` is unconditionally nonnegative. -/
theorem smallestPosEigenvalue_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : 0 ≤ smallestPosEigenvalue A := by
  rw [smallestPosEigenvalue_def]
  split_ifs with hA
  · exact Real.sInf_nonneg fun μ hμ ↦ hμ.1.le
  · exact le_rfl

/-- Every strictly positive eigenvalue of a Hermitian matrix `A` is bounded below by
`smallestPosEigenvalue A`. -/
theorem smallestPosEigenvalue_le_eigenvalues_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {i : n} (hi : 0 < hA.eigenvalues i) :
    smallestPosEigenvalue A ≤ hA.eigenvalues i := by
  simp only [smallestPosEigenvalue_def, hA, ↓reduceDIte]
  exact csInf_le ⟨0, fun μ hμ ↦ hμ.1.le⟩ ⟨hi, i, rfl⟩

/-- For a positive semidefinite matrix `A`, `0 < smallestPosEigenvalue A` holds if and only if
`A ≠ 0`. -/
theorem smallestPosEigenvalue_pos_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    0 < smallestPosEigenvalue A ↔ A ≠ 0 := by
  simp only [smallestPosEigenvalue_def, hA.1, ↓reduceDIte]
  let S : Set ℝ := {μ : ℝ | 0 < μ ∧ ∃ i : n, hA.1.eigenvalues i = μ}
  have hS_fin : S.Finite :=
    (Set.finite_range hA.1.eigenvalues).subset fun μ hμ ↦ hμ.2
  constructor
  · intro hpos hA0
    change 0 < sInf S at hpos
    have heig0 : hA.1.eigenvalues = 0 := hA.1.eigenvalues_eq_zero_iff.mpr hA0
    have hS_emp : S = ∅ := Set.eq_empty_of_forall_notMem fun μ hμ ↦ by
      obtain ⟨hμpos, i, hi⟩ := hμ
      simp [heig0] at hi
      linarith
    rw [hS_emp, Real.sInf_empty] at hpos
    exact lt_irrefl 0 hpos
  · intro hAne
    have heig_ne : hA.1.eigenvalues ≠ 0 :=
      fun h0 ↦ hAne (hA.1.eigenvalues_eq_zero_iff.mp h0)
    obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp heig_ne
    have hi_pos : 0 < hA.1.eigenvalues i :=
      lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hi_ne)
    exact (hS_fin.lt_csInf_iff ⟨hA.1.eigenvalues i, hi_pos, i, rfl⟩).mpr fun μ hμ ↦ hμ.1

/-- A nonzero positive semidefinite matrix `A` attains `smallestPosEigenvalue A` as one of its
eigenvalues. -/
theorem exists_eigenvalue_eq_smallestPosEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hAne : A ≠ 0) :
    ∃ i : n, hA.isHermitian.eigenvalues i = smallestPosEigenvalue A := by
  simp only [smallestPosEigenvalue_def, hA.isHermitian, ↓reduceDIte]
  let S : Set ℝ := {μ : ℝ | 0 < μ ∧ ∃ i : n, hA.isHermitian.eigenvalues i = μ}
  have hS_fin : S.Finite :=
    (Set.finite_range hA.isHermitian.eigenvalues).subset fun μ hμ ↦ hμ.2
  have heig_ne : hA.isHermitian.eigenvalues ≠ 0 :=
    fun h0 ↦ hAne (hA.isHermitian.eigenvalues_eq_zero_iff.mp h0)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heig_ne
  have hi₀_pos : 0 < hA.isHermitian.eigenvalues i₀ :=
    lt_of_le_of_ne (hA.eigenvalues_nonneg i₀) (Ne.symm hi₀)
  have hS_ne : S.Nonempty := ⟨hA.isHermitian.eigenvalues i₀, hi₀_pos, i₀, rfl⟩
  let F : Finset ℝ := hS_fin.toFinset
  have hF_ne : F.Nonempty := by simpa only [F, Set.Finite.toFinset_nonempty] using hS_ne
  have hmin_mem : F.min' hF_ne ∈ S := hS_fin.mem_toFinset.mp (Finset.min'_mem F hF_ne)
  have hmin_eq : sInf S = F.min' hF_ne :=
    le_antisymm (csInf_le ⟨0, fun μ hμ ↦ hμ.1.le⟩ hmin_mem)
      (le_csInf hS_ne fun μ hμ ↦ Finset.min'_le F μ (hS_fin.mem_toFinset.mpr hμ))
  exact (hmin_eq ▸ hmin_mem).2

/-- **Range coercivity for positive semidefinite matrices**: for `hA : A.PosSemidef` and
`u ∈ LinearMap.range A.toEuclideanLin`,
`smallestPosEigenvalue A * ‖u‖ ≤ ‖A.toEuclideanLin u‖`. -/
theorem smallestPosEigenvalue_mul_norm_le_norm_of_mem_range {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {u : EuclideanSpace ℝ n}
    (hu : u ∈ LinearMap.range A.toEuclideanLin) :
    smallestPosEigenvalue A * ‖u‖ ≤ ‖A.toEuclideanLin u‖ := by
  obtain ⟨w, rfl⟩ := hu
  let b := hA.1.eigenvectorBasis
  have hSymm : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_of_isSymm hA.1.isSymm
  have hcoeff : ∀ i : n, b.repr (A.toEuclideanLin (A.toEuclideanLin w)) i =
      hA.1.eigenvalues i * b.repr (A.toEuclideanLin w) i := by
    intro i
    rw [b.repr_apply_apply, b.repr_apply_apply, ← hSymm (b i) (A.toEuclideanLin w),
      toEuclideanLin_eigenvectorBasis hA.1 i, real_inner_smul_left]
  have hsq_term : ∀ i : n,
      (smallestPosEigenvalue A * b.repr (A.toEuclideanLin w) i) ^ 2 ≤
        (b.repr (A.toEuclideanLin (A.toEuclideanLin w)) i) ^ 2 := by
    intro i
    by_cases h0 : hA.1.eigenvalues i = 0
    · have hbi0 : A.toEuclideanLin (b i) = 0 := by
        rw [toEuclideanLin_eigenvectorBasis hA.1 i, h0, zero_smul]
      have hrepr0 : b.repr (A.toEuclideanLin w) i = 0 := by
        rw [b.repr_apply_apply, ← hSymm (b i) w, hbi0, inner_zero_left]
      simp [hrepr0, hcoeff i]
    · have hpos : 0 < hA.1.eigenvalues i :=
        lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm h0)
      have hle : smallestPosEigenvalue A ≤ hA.1.eigenvalues i :=
        smallestPosEigenvalue_le_eigenvalues_of_pos hA.1 hpos
      rw [hcoeff i]
      have habs : |smallestPosEigenvalue A * b.repr (A.toEuclideanLin w) i| ≤
          |hA.1.eigenvalues i * b.repr (A.toEuclideanLin w) i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (smallestPosEigenvalue_nonneg A),
          abs_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      exact sq_le_sq.mpr habs
  have hnorm_sq : ∀ x : EuclideanSpace ℝ n, ‖x‖ ^ 2 = ∑ i : n, (b.repr x i) ^ 2 := by
    intro x
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsq : (smallestPosEigenvalue A * ‖A.toEuclideanLin w‖) ^ 2 ≤
      ‖A.toEuclideanLin (A.toEuclideanLin w)‖ ^ 2 := by
    calc (smallestPosEigenvalue A * ‖A.toEuclideanLin w‖) ^ 2
        = smallestPosEigenvalue A ^ 2 * ‖A.toEuclideanLin w‖ ^ 2 := by ring
      _ = ∑ i : n, (smallestPosEigenvalue A * b.repr (A.toEuclideanLin w) i) ^ 2 := by
          rw [hnorm_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : n, (b.repr (A.toEuclideanLin (A.toEuclideanLin w)) i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hsq_term i
      _ = ‖A.toEuclideanLin (A.toEuclideanLin w)‖ ^ 2 := (hnorm_sq _).symm
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- The smallest singular value $\sigma_{\min}(B) = \sigma_{|m|}(B^T)$ of `B : Matrix m n ℝ`. -/
noncomputable def smallestSingularValue {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m n ℝ) : ℝ :=
  (Matrix.transpose B).minSingularValue

/-- Definitional expansion of `smallestSingularValue`. -/
theorem smallestSingularValue_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m n ℝ) :
    smallestSingularValue B = Bᵀ.minSingularValue := by
  rfl

/-- `smallestSingularValue B` is unconditionally nonnegative. -/
theorem smallestSingularValue_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m n ℝ) : 0 ≤ smallestSingularValue B :=
  Bᵀ.minSingularValue_nonneg

/-- `0 < smallestSingularValue B` holds if and only if `m` is nonempty and `B` has full row
rank. -/
theorem smallestSingularValue_pos_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m n ℝ) :
    0 < smallestSingularValue B ↔ Nonempty m ∧ B.HasFullRowRank := by
  rw [smallestSingularValue_def, Bᵀ.minSingularValue_pos_iff,
    B.hasFullRowRank_iff_transpose_mulVec_injective]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hinj y₁ y₂ hy
    have hlin : Bᵀ.toEuclideanLin (WithLp.toLp 2 y₁) = Bᵀ.toEuclideanLin (WithLp.toLp 2 y₂) := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply] using hy
    exact congrArg WithLp.ofLp (hinj hlin)
  · intro hinj y₁ y₂ hy
    apply WithLp.ofLp_injective 2
    exact hinj (by simpa only [toLpLin_apply] using congrArg WithLp.ofLp hy)

/-- **Transpose coercivity**: `smallestSingularValue B * ‖y‖ ≤ ‖Bᵀ.toEuclideanLin y‖` for every
`y : EuclideanSpace ℝ m`. -/
theorem smallestSingularValue_mul_norm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    smallestSingularValue B * ‖y‖ ≤ ‖Bᵀ.toEuclideanLin y‖ :=
  Bᵀ.minSingularValue_mul_norm_le y

/-- The cosine $\cos(\theta_{\min}) = \sigma_0(P_V P_U)$ of the minimum principal angle between
subspaces `U` and `V` of `EuclideanSpace ℝ n`. -/
noncomputable def minPrincipalCosine {n : Type*} [Fintype n]
    (U V : Submodule ℝ (EuclideanSpace ℝ n)) : ℝ :=
  U.principalCosines V 0

/-- Definitional expansion of `minPrincipalCosine`. -/
theorem minPrincipalCosine_def {n : Type*} [Fintype n]
    (U V : Submodule ℝ (EuclideanSpace ℝ n)) :
    minPrincipalCosine U V = U.principalCosines V 0 := by
  rfl

/-- `minPrincipalCosine U V` is unconditionally nonnegative. -/
theorem minPrincipalCosine_nonneg {n : Type*} [Fintype n]
    (U V : Submodule ℝ (EuclideanSpace ℝ n)) :
    0 ≤ minPrincipalCosine U V :=
  U.principalCosines_nonneg V 0

/-- `minPrincipalCosine U V` is at most `1`. -/
theorem minPrincipalCosine_le_one {n : Type*} [Fintype n]
    (U V : Submodule ℝ (EuclideanSpace ℝ n)) :
    minPrincipalCosine U V ≤ 1 :=
  U.principalCosines_le_one V 0

/-- `minPrincipalCosine U V` equals the operator norm `‖U.cosThetaMap V‖`. -/
theorem minPrincipalCosine_eq_norm_cosThetaMap {n : Type*} [Fintype n]
    (U V : Submodule ℝ (EuclideanSpace ℝ n)) :
    minPrincipalCosine U V = ‖U.cosThetaMap V‖ := by
  rw [minPrincipalCosine_def, Submodule.principalCosines_def,
    ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_zero, coe_nnNorm]

/-- `minPrincipalCosine U V < 1` if and only if the subspaces `U` and `V` are disjoint. -/
theorem minPrincipalCosine_lt_one_iff_disjoint {n : Type*} [Fintype n]
    (U V : Submodule ℝ (EuclideanSpace ℝ n)) :
    minPrincipalCosine U V < 1 ↔ Disjoint U V := by
  have hmap : U.cosThetaMap V = U.sinThetaMap Vᗮ := by
    rw [Submodule.cosThetaMap_def, Submodule.sinThetaMap_def,
      Submodule.starProjection_orthogonal Vᗮ, Submodule.starProjection_orthogonal V, sub_sub_cancel]
  rw [minPrincipalCosine_eq_norm_cosThetaMap, hmap, Submodule.norm_sinThetaMap,
    Submodule.directedProjectionGap_lt_one_iff, Submodule.orthogonal_orthogonal]

/-- **Principal-cosine inner-product bound**: for `a ∈ U` and `b ∈ V`,
`|⟪a, b⟫_ℝ| ≤ minPrincipalCosine U V * ‖a‖ * ‖b‖`. -/
theorem abs_inner_le_minPrincipalCosine_mul_norm {n : Type*} [Fintype n]
    {U V : Submodule ℝ (EuclideanSpace ℝ n)} {a b : EuclideanSpace ℝ n}
    (ha : a ∈ U) (hb : b ∈ V) :
    |⟪a, b⟫_ℝ| ≤ minPrincipalCosine U V * ‖a‖ * ‖b‖ := by
  have hinner : ⟪a, b⟫_ℝ = ⟪U.cosThetaMap V a, b⟫_ℝ := by
    rw [Submodule.cosThetaMap_apply, Submodule.starProjection_eq_self_iff.mpr ha,
      V.inner_starProjection_left_eq_right a b, Submodule.starProjection_eq_self_iff.mpr hb]
  rw [hinner, minPrincipalCosine_eq_norm_cosThetaMap]
  calc |⟪U.cosThetaMap V a, b⟫_ℝ|
      ≤ ‖U.cosThetaMap V a‖ * ‖b‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖U.cosThetaMap V‖ * ‖a‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right ((U.cosThetaMap V).le_opNorm a) (norm_nonneg b)

end SpectralQuantities

/-! ### 2. Positive Eigenvalue Lower Bound (`thm:mrd_K_bnd`) -/

section PositiveEigenvalueBound

/-- **Positive eigenvalue lower bound for saddle-point matrices**: when `A` is positive
semidefinite and `(lam, z)` is a positive eigenpair of `(saddleMatrix A B).toEuclideanLin`,
$$\min\{\mu_{\min}^+(A)(1 - \cos\theta_{\min}),\, \sigma_{\min}(B)\sqrt{1 - \cos\theta_{\min}}\}
\le \lambda.$$ -/
theorem pos_eigenvalue_saddleMatrix_ge {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) {z : EuclideanSpace ℝ (n ⊕ m)} (hz : z ≠ 0)
    (heig : (saddleMatrix A B).toEuclideanLin z = lam • z) :
    let c := minPrincipalCosine (LinearMap.range A.toEuclideanLin)
      (LinearMap.range Bᵀ.toEuclideanLin)
    min (smallestPosEigenvalue A * (1 - c)) (smallestSingularValue B * Real.sqrt (1 - c)) ≤
      lam := by
  intro c
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inl i)
  let y : EuclideanSpace ℝ m := WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inr j)
  have hofLp_eq : saddleMatrix A B *ᵥ z.ofLp = lam • z.ofLp := by
    simpa only [toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp heig
  have hdecomp_z : z.ofLp = Sum.elim x.ofLp y.ofLp := by ext (i | j) <;> rfl
  rw [hdecomp_z, saddleMatrix_mulVec_sumElim] at hofLp_eq
  have heq1 : A.toEuclideanLin x + Bᵀ.toEuclideanLin y = lam • x := by
    apply WithLp.ofLp_injective 2
    ext i
    simpa only [toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.smul_apply, Sum.elim_inl] using congrFun hofLp_eq (Sum.inl i)
  have heq2 : B.toEuclideanLin x = lam • y := by
    apply WithLp.ofLp_injective 2
    ext j
    simpa only [toLpLin_apply, WithLp.ofLp_smul,
      Pi.smul_apply, Sum.elim_inr] using congrFun hofLp_eq (Sum.inr j)
  let U : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range A.toEuclideanLin
  let u : EuclideanSpace ℝ n := U.starProjection x
  let v : EuclideanSpace ℝ n := Uᗮ.starProjection x
  have hx_uv : u + v = x := U.starProjection_add_starProjection_orthogonal x
  have hu_mem : u ∈ U := U.starProjection_apply_mem x
  have hv_mem : v ∈ Uᗮ := Uᗮ.starProjection_apply_mem x
  have hSymmA : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_of_isSymm hA.1.isSymm
  have hAv0 : A.toEuclideanLin v = 0 := by
    apply ext_inner_left ℝ fun w ↦ ?_
    rw [← hSymmA w v, inner_zero_right]
    exact (Submodule.mem_orthogonal U v).mp hv_mem (A.toEuclideanLin w) ⟨w, rfl⟩
  have hAx_eq : A.toEuclideanLin x = A.toEuclideanLin u := by
    rw [← hx_uv, map_add, hAv0, add_zero]
  rw [hAx_eq] at heq1
  have huy_ne : u ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hu0, hy0⟩
    have hlamx : lam • x = 0 := by
      simpa only [hu0, hy0, map_zero, add_zero] using heq1.symm
    have hx0 : x = 0 := (smul_eq_zero.mp hlamx).resolve_left hlam.ne'
    apply hz
    apply WithLp.ofLp_injective 2
    rw [hdecomp_z, hx0, hy0]
    ext (i | j) <;> rfl
  have hc0 : 0 ≤ c := minPrincipalCosine_nonneg _ _
  have hc1 : c ≤ 1 := minPrincipalCosine_le_one _ _
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hinner_bound :
      -⟪A.toEuclideanLin u, Bᵀ.toEuclideanLin y⟫_ℝ ≤
        c * ‖A.toEuclideanLin u‖ * ‖Bᵀ.toEuclideanLin y‖ :=
    (neg_le_abs _).trans <| abs_inner_le_minPrincipalCosine_mul_norm
      (show A.toEuclideanLin u ∈ U from ⟨u, rfl⟩)
      (show Bᵀ.toEuclideanLin y ∈ LinearMap.range Bᵀ.toEuclideanLin from ⟨y, rfl⟩)
  have hamgm :
      2 * ‖A.toEuclideanLin u‖ * ‖Bᵀ.toEuclideanLin y‖ ≤
        ‖A.toEuclideanLin u‖ ^ 2 + ‖Bᵀ.toEuclideanLin y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A.toEuclideanLin u‖ - ‖Bᵀ.toEuclideanLin y‖)]
  have hnorm_lamx :
      (1 - c) * (‖A.toEuclideanLin u‖ ^ 2 + ‖Bᵀ.toEuclideanLin y‖ ^ 2) ≤
        lam ^ 2 * ‖x‖ ^ 2 := by
    have hsq1 : ‖lam • x‖ ^ 2 = lam ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    rw [← hsq1, ← heq1, norm_add_sq_real]
    have hc_prod :
        2 * (c * ‖A.toEuclideanLin u‖ * ‖Bᵀ.toEuclideanLin y‖) ≤
          c * (‖A.toEuclideanLin u‖ ^ 2 + ‖Bᵀ.toEuclideanLin y‖ ^ 2) := by
      nlinarith
    linarith
  have hsig_sq : smallestSingularValue B ^ 2 * ‖y‖ ^ 2 ≤ ‖Bᵀ.toEuclideanLin y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (smallestSingularValue_nonneg B) (norm_nonneg y))
      (smallestSingularValue_mul_norm_le B y) 2
  have hineq1 :
      (1 - c) * (‖A.toEuclideanLin u‖ ^ 2 + smallestSingularValue B ^ 2 * ‖y‖ ^ 2) ≤
        lam ^ 2 * ‖x‖ ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) h1c) hnorm_lamx
  have hinner_x_Au : ⟪x, A.toEuclideanLin u⟫_ℝ ≤ ‖u‖ * ‖A.toEuclideanLin u‖ := by
    have hv_ortho : ⟪v, A.toEuclideanLin u⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal U v).mp hv_mem (A.toEuclideanLin u) ⟨u, rfl⟩
    rw [← hx_uv, inner_add_left, hv_ortho, add_zero]
    exact real_inner_le_norm u (A.toEuclideanLin u)
  have hinner_x_BTy : ⟪x, Bᵀ.toEuclideanLin y⟫_ℝ = lam * ‖y‖ ^ 2 := by
    rw [toEuclideanLin_transpose_eq_adjoint, LinearMap.adjoint_inner_right, heq2,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hineq2 :
      lam ^ 2 * ‖x‖ ^ 2 ≤ lam * ‖u‖ * ‖A.toEuclideanLin u‖ + lam ^ 2 * ‖y‖ ^ 2 := by
    have hlamx_inner : lam * ‖x‖ ^ 2 = ⟪x, A.toEuclideanLin u + Bᵀ.toEuclideanLin y⟫_ℝ := by
      rw [heq1, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [inner_add_right, hinner_x_BTy] at hlamx_inner
    nlinarith
  have hcomb :
      (1 - c) * ‖A.toEuclideanLin u‖ ^ 2 + (1 - c) * smallestSingularValue B ^ 2 * ‖y‖ ^ 2 ≤
        lam * ‖u‖ * ‖A.toEuclideanLin u‖ + lam ^ 2 * ‖y‖ ^ 2 := by
    linarith
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  rcases hlt with ⟨hltA, hltB⟩
  set mu1 := smallestPosEigenvalue A
  set sig1 := smallestSingularValue B
  have hmu1_pos : 0 < mu1 := by
    by_contra h0
    have heq0 : mu1 = 0 := le_antisymm (not_lt.mp h0) (smallestPosEigenvalue_nonneg A)
    simp [heq0] at hltA
    linarith
  have hlam_sq_lt : lam ^ 2 < (1 - c) * sig1 ^ 2 := by
    have hsq := pow_lt_pow_left₀ hltB hlam.le two_ne_zero
    rwa [mul_pow, Real.sq_sqrt h1c, mul_comm] at hsq
  have hterm_y : lam ^ 2 * ‖y‖ ^ 2 ≤ (1 - c) * sig1 ^ 2 * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hlam_sq_lt.le (sq_nonneg ‖y‖)
  have hcoerc : mu1 * ‖u‖ ≤ ‖A.toEuclideanLin u‖ :=
    smallestPosEigenvalue_mul_norm_le_norm_of_mem_range hA hu_mem
  rcases huy_ne with hu_ne | hy_ne
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hAu_pos : 0 < ‖A.toEuclideanLin u‖ := lt_of_lt_of_le (mul_pos hmu1_pos hu_pos) hcoerc
    have hstep1 : lam * ‖u‖ < (1 - c) * ‖A.toEuclideanLin u‖ := by
      calc lam * ‖u‖ < (mu1 * (1 - c)) * ‖u‖ := mul_lt_mul_of_pos_right hltA hu_pos
        _ = (1 - c) * (mu1 * ‖u‖) := by ring
        _ ≤ (1 - c) * ‖A.toEuclideanLin u‖ := mul_le_mul_of_nonneg_left hcoerc h1c
    have hterm_u : lam * ‖u‖ * ‖A.toEuclideanLin u‖ < (1 - c) * ‖A.toEuclideanLin u‖ ^ 2 := by
      calc lam * ‖u‖ * ‖A.toEuclideanLin u‖
          < ((1 - c) * ‖A.toEuclideanLin u‖) * ‖A.toEuclideanLin u‖ :=
            mul_lt_mul_of_pos_right hstep1 hAu_pos
        _ = (1 - c) * ‖A.toEuclideanLin u‖ ^ 2 := by ring
    linarith
  · have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy_ne)
    have hterm_y_strict : lam ^ 2 * ‖y‖ ^ 2 < (1 - c) * sig1 ^ 2 * ‖y‖ ^ 2 :=
      mul_lt_mul_of_pos_right hlam_sq_lt hy_pos
    have hstep1 : lam * ‖u‖ ≤ (1 - c) * ‖A.toEuclideanLin u‖ := by
      calc lam * ‖u‖ ≤ (mu1 * (1 - c)) * ‖u‖ := mul_le_mul_of_nonneg_right hltA.le (norm_nonneg u)
        _ = (1 - c) * (mu1 * ‖u‖) := by ring
        _ ≤ (1 - c) * ‖A.toEuclideanLin u‖ := mul_le_mul_of_nonneg_left hcoerc h1c
    have hterm_u : lam * ‖u‖ * ‖A.toEuclideanLin u‖ ≤ (1 - c) * ‖A.toEuclideanLin u‖ ^ 2 := by
      calc lam * ‖u‖ * ‖A.toEuclideanLin u‖
          ≤ ((1 - c) * ‖A.toEuclideanLin u‖) * ‖A.toEuclideanLin u‖ :=
            mul_le_mul_of_nonneg_right hstep1 (norm_nonneg _)
        _ = (1 - c) * ‖A.toEuclideanLin u‖ ^ 2 := by ring
    linarith

/-- Matrix-vector form of the positive eigenvalue lower bound for `saddleMatrix A B`. -/
theorem pos_eigenvalue_saddleMatrix_ge_of_mulVec {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) {z : n ⊕ m → ℝ} (hz : z ≠ 0)
    (heig : saddleMatrix A B *ᵥ z = lam • z) :
    let c := minPrincipalCosine (LinearMap.range A.toEuclideanLin)
      (LinearMap.range Bᵀ.toEuclideanLin)
    min (smallestPosEigenvalue A * (1 - c)) (smallestSingularValue B * Real.sqrt (1 - c)) ≤
      lam := by
  refine pos_eigenvalue_saddleMatrix_ge hA hlam
    (z := WithLp.toLp 2 z) (fun h0 ↦ hz (congrArg WithLp.ofLp h0)) ?_
  apply WithLp.ofLp_injective 2
  simpa only [toLpLin_apply, WithLp.ofLp_smul] using heig

/-- Complex-spectrum form of the positive eigenvalue lower bound for `saddleMatrix A B`. -/
theorem pos_eigenvalue_saddleMatrix_ge_of_mem_spectrum {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam)
    (hspec : (lam : ℂ) ∈ spectrum ℂ ((saddleMatrix A B).map Complex.ofReal)) :
    let c := minPrincipalCosine (LinearMap.range A.toEuclideanLin)
      (LinearMap.range Bᵀ.toEuclideanLin)
    min (smallestPosEigenvalue A * (1 - c)) (smallestSingularValue B * Real.sqrt (1 - c)) ≤
      lam := by
  obtain ⟨z, hz, heig⟩ :=
    exists_mulVec_eq_smul_of_mem_spectrum_map_ofReal (saddleMatrix A B) hspec
  exact pos_eigenvalue_saddleMatrix_ge_of_mulVec hA hlam hz heig

/-- **Strict positivity of the eigenvalue lower bound**: in the maximally rank-deficient
invertible regime (`A.PosSemidef`, `B.HasFullRowRank`, `ker(A) ∩ ker(B) = {0}`,
`A.rank = card n - card m`, `Nonempty m`, and `card m < card n`), the spectral lower bound
`min (smallestPosEigenvalue A * (1 - c)) (smallestSingularValue B * Real.sqrt (1 - c))` is
strictly positive. -/
theorem pos_eigenvalue_saddleMatrix_lower_bound_pos {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hrank : A.rank = Fintype.card n - Fintype.card m)
    (hm_lt : Fintype.card m < Fintype.card n) :
    let c := minPrincipalCosine (LinearMap.range A.toEuclideanLin)
      (LinearMap.range Bᵀ.toEuclideanLin)
    0 < min (smallestPosEigenvalue A * (1 - c)) (smallestSingularValue B * Real.sqrt (1 - c)) := by
  intro c
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, rank_zero] at hrank
    omega
  have hmu_pos : 0 < smallestPosEigenvalue A :=
    (smallestPosEigenvalue_pos_iff hA).mpr hAne
  have hsig_pos : 0 < smallestSingularValue B :=
    (smallestSingularValue_pos_iff B).mpr ⟨inferInstance, hB⟩
  have hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m := by
    have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hrnA
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card n - Fintype.card m at hrank
    omega
  have hcompl := isCompl_ker_of_finrank_ker_eq hB hker hnull
  have hdisj_range :
      Disjoint (LinearMap.range A.toEuclideanLin) (LinearMap.range Bᵀ.toEuclideanLin) := by
    rw [Submodule.disjoint_def]
    rintro z ⟨u, hu⟩ ⟨v, hv⟩
    have hdot_zero : ∀ w : n → ℝ, w ⬝ᵥ z.ofLp = 0 := fun w ↦ by
      obtain ⟨w₁, hw₁, w₂, hw₂, hww⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : w ∈ _)
      have h1 : w₁ ⬝ᵥ z.ofLp = 0 := by
        have hw₁' : A *ᵥ w₁ = 0 := hw₁
        have hzu : z.ofLp = A *ᵥ u.ofLp := by
          simpa only [toLpLin_apply] using congrArg WithLp.ofLp hu.symm
        rw [hzu, dotProduct_mulVec, ← mulVec_transpose, hA.isHermitian.isSymm.eq, hw₁',
          zero_dotProduct]
      have h2 : w₂ ⬝ᵥ z.ofLp = 0 := by
        have hw₂' : B *ᵥ w₂ = 0 := hw₂
        have hzv : z.ofLp = Bᵀ *ᵥ v.ofLp := by
          simpa only [toLpLin_apply] using congrArg WithLp.ofLp hv.symm
        rw [hzv, dotProduct_mulVec, vecMul_transpose, hw₂', zero_dotProduct]
      rw [← hww, add_dotProduct, h1, h2, add_zero]
    apply WithLp.ofLp_injective 2
    exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hdot_zero z.ofLp)
  have hc_lt : c < 1 := (minPrincipalCosine_lt_one_iff_disjoint _ _).mpr hdisj_range
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  exact lt_min (mul_pos hmu_pos h1c_pos) (mul_pos hsig_pos (Real.sqrt_pos.mpr h1c_pos))

/-- Combined strict-positivity and eigenvalue lower bound in the maximally rank-deficient
invertible saddle-point regime. -/
theorem pos_eigenvalue_saddleMatrix_pos_and_ge {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hrank : A.rank = Fintype.card n - Fintype.card m)
    (hm_lt : Fintype.card m < Fintype.card n)
    {lam : ℝ} (hlam : 0 < lam) {z : EuclideanSpace ℝ (n ⊕ m)} (hz : z ≠ 0)
    (heig : (saddleMatrix A B).toEuclideanLin z = lam • z) :
    let c := minPrincipalCosine (LinearMap.range A.toEuclideanLin)
      (LinearMap.range Bᵀ.toEuclideanLin)
    let lb := min (smallestPosEigenvalue A * (1 - c))
      (smallestSingularValue B * Real.sqrt (1 - c))
    0 < lb ∧ lb ≤ lam :=
  ⟨pos_eigenvalue_saddleMatrix_lower_bound_pos hA hB hker hrank hm_lt,
    pos_eigenvalue_saddleMatrix_ge hA hlam hz heig⟩

end PositiveEigenvalueBound

/-! ### 3. Non-Vacuity Witness -/

section Witnesses

/-- Concrete `Fin 2` / `Fin 1` non-vacuity witness satisfying all hypotheses and conclusions of the
positive eigenvalue lower bound in the maximally rank-deficient regime (`0 < lb ∧ lb ≤ 1`). -/
theorem exists_spectralBounds_bnd_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      A.PosSemidef ∧ B.HasFullRowRank ∧
        Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) ∧
        A.rank = Fintype.card (Fin 2) - Fintype.card (Fin 1) ∧
        0 < smallestPosEigenvalue A ∧
        0 < smallestSingularValue B ∧
        (∃ z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
          z ≠ 0 ∧ (saddleMatrix A B).toEuclideanLin z = (1 : ℝ) • z) ∧
        let c := minPrincipalCosine (LinearMap.range A.toEuclideanLin)
          (LinearMap.range Bᵀ.toEuclideanLin)
        let lb := min (smallestPosEigenvalue A * (1 - c))
          (smallestSingularValue B * Real.sqrt (1 - c))
        0 < lb ∧ lb ≤ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then (1 : ℝ) else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAne : A ≠ 0 := by
    intro h0
    have h00 : A 0 0 = 0 := by simp [h0]
    simp [A] at h00
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_def]
    intro y
    refine ⟨fun j ↦ if j = 1 then y 0 else 0, ?_⟩
    ext i
    obtain rfl := Fin.eq_zero i
    change (B *ᵥ fun j ↦ if j = 1 then y 0 else 0) 0 = y 0
    simp [B, mulVec, dotProduct]
  have hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    have hAx0 : (A *ᵥ x) 0 = 0 := congrFun (show A *ᵥ x = 0 from hxA) 0
    have hBx0 : (B *ᵥ x) 0 = 0 := congrFun (show B *ᵥ x = 0 from hxB) 0
    simp only [A, mulVec_diagonal, ↓reduceIte, one_mul] at hAx0
    simp only [B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte, zero_mul, one_mul, zero_add] at hBx0
    ext i
    fin_cases i <;> simp [hAx0, hBx0]
  have hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card (Fin 1) := by
    let e : LinearMap.ker A.mulVecLin ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨fun j ↦ if j = 1 then c else 0, by
          change A *ᵥ (fun j ↦ if j = 1 then c else 0) = 0
          ext i
          fin_cases i <;> simp [A, mulVec_diagonal]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hAx0 : (A *ᵥ x.1) 0 = 0 := congrFun (show A *ᵥ x.1 = 0 from x.2) 0
          simp only [A, mulVec_diagonal, ↓reduceIte, one_mul] at hAx0
          ext i
          fin_cases i <;> simp [hAx0]
        right_inv := fun c ↦ by simp }
    rw [e.finrank_eq, Module.finrank_self, Fintype.card_fin]
  have hrank : A.rank = Fintype.card (Fin 2) - Fintype.card (Fin 1) :=
    rank_eq_card_sub_of_finrank_ker_eq hB hnull
  let z0 : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else 0) (fun _ ↦ 0)
  have hz0 : z0 ≠ 0 := by
    intro h0
    have h00 : z0 (Sum.inl 0) = 0 := congrFun h0 (Sum.inl 0)
    simp [z0] at h00
  have hz0_lp : WithLp.toLp 2 z0 ≠ 0 := fun h0 ↦ hz0 (congrArg WithLp.ofLp h0)
  have heig0 : (saddleMatrix A B).toEuclideanLin (WithLp.toLp 2 z0) =
      (1 : ℝ) • WithLp.toLp 2 z0 := by
    apply WithLp.ofLp_injective 2
    simp only [toLpLin_apply, one_smul]
    dsimp only [z0]
    rw [saddleMatrix_mulVec_sumElim]
    ext (i | j)
    · fin_cases i <;> simp [A, B, mulVec, dotProduct]
    · obtain rfl := Fin.eq_zero j
      simp [B, mulVec, dotProduct]
  have hlb := pos_eigenvalue_saddleMatrix_pos_and_ge hA hB hker hrank
    (by simp) zero_lt_one hz0_lp heig0
  exact ⟨A, B, hA, hB, hker, hrank,
    (smallestPosEigenvalue_pos_iff hA).mpr hAne,
    (smallestSingularValue_pos_iff B).mpr ⟨inferInstance, hB⟩,
    ⟨WithLp.toLp 2 z0, hz0_lp, heig0⟩, hlb⟩

end Witnesses

end Papers.arxiv_2206_13624
