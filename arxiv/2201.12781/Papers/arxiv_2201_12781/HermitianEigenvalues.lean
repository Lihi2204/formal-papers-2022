module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, David M. Alexander, Zhongming
   Chen, Chen Ling, Ziyan Luo, "Low Rank Approximation of Dual Complex Matrices",
   arXiv:2201.12781v1, https://arxiv.org/abs/2201.12781. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2201_12781.DualComplexNorms

import PaperLib.Algebra.DualNumber.Matrix
import PaperLib.LinearAlgebra.Quaternion.DualComplexAdjoint

/-!
# Eigenvalues and Unitary Spectral Decomposition of Dual Complex Hermitian Matrices

This module formalizes Section 4 of Qi, Alexander, Chen, Ling, and Luo (`arXiv:2201.12781v1`) on
eigenvalues and unitary diagonalization of dual complex matrices `Matrix n n ℂ[ε]`, covering
appreciable eigenpairs, standard/infinitesimal splitting, the `ℝ[ε]`-valued Hermitian quadratic
form and positive (semi)definiteness, Rayleigh perturbation, eigenvector orthogonality, unitary
spectral decomposition and uniqueness (sorted and multiplicity-grouped), full Hermitian spectrum
bounds, orthonormal eigenvector bases, spectral definiteness criteria, and Gram semidefiniteness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12781`:

* `IsDualEigenpair`, `IsDualEigenvalue`, `isDualEigenpair_iff_fst_and_snd`,
  `IsDualEigenpair.fst_eigenpair`, `isDualEigenpair_iff_snd_of_fst_eigenpair`
* `star_dotProduct_mulVec_self_of_isHermitian`, `dualQuadForm`, `ofReal_dualQuadForm`,
  `IsDualPosSemidef`, `IsDualPosDef`, `dualQuadForm_eq_zero_of_isInfinitesimalVec`,
  `IsDualPosDef.isDualPosSemidef`
* `mem_range_ofReal_of_isDualEigenvalue`, `fst_eigenvalue_of_isDualEigenpair`,
  `IsDualEigenpair.star_fst_dotProduct_self_ne_zero`, `snd_eigenvalue_eq_rayleigh`,
  `IsDualPosSemidef.posSemidef_map_fst`, `IsDualPosSemidef.eigenvalue_nonneg`,
  `IsDualPosDef.posDef_map_fst`, `IsDualPosDef.eigenvalue_pos_appreciable`,
  `dotProduct_eq_zero_of_fst_ne`
* `dualEigenvalues`, `antitone_dualEigenvalues`,
  `exists_unitary_conjTranspose_mul_mul_eq_diagonal`, `dualEigenvalues_eq_of_unitary_diagonal`,
  `exists_grouped_dualEigenvalues`, `grouped_dualEigenvalues_unique`
* `isDualEigenvalue_iff`, `finite_and_ncard_isDualEigenvalue_le`,
  `exists_orthonormalDualBasis_dualEigenvalues`, `isDualPosSemidef_iff_dualEigenvalues_nonneg`,
  `isDualPosDef_iff_dualEigenvalues_pos_appreciable`, `dualQuadForm_conjTranspose_mul_self`,
  `isDualPosSemidef_conjTranspose_mul_self`, `exists_fin_three_hermitian_dualEigenvalues_witness`

## Source correspondence

* Section 4 (`DCMbrain.tex`, lines 448–485):
  - : `IsDualEigenpair`, `IsDualEigenvalue`.
  - , , : `isDualEigenpair_iff_fst_and_snd`,
    `IsDualEigenpair.fst_eigenpair`, `isDualEigenpair_iff_snd_of_fst_eigenpair`.
* Section 4 (`DCMbrain.tex`, lines 492–536):
  - Lines 492–495: `star_dotProduct_mulVec_self_of_isHermitian`, `dualQuadForm`,
    `ofReal_dualQuadForm`, `IsDualPosSemidef`, `IsDualPosDef`.
  - , : `mem_range_ofReal_of_isDualEigenvalue`,
    `fst_eigenvalue_of_isDualEigenpair`, `IsDualEigenpair.star_fst_dotProduct_self_ne_zero`,
    `snd_eigenvalue_eq_rayleigh`, `finite_and_ncard_isDualEigenvalue_le`,
    `IsDualPosSemidef.posSemidef_map_fst`, `IsDualPosSemidef.eigenvalue_nonneg`,
    `IsDualPosDef.posDef_map_fst`, `IsDualPosDef.eigenvalue_pos_appreciable`.
  - : `dotProduct_eq_zero_of_fst_ne`.
* Section 4 (`DCMbrain.tex`, lines 539–599):
  - , , : `dualEigenvalues`,
    `antitone_dualEigenvalues`, `exists_unitary_conjTranspose_mul_mul_eq_diagonal`,
    `dualEigenvalues_eq_of_unitary_diagonal`, `exists_grouped_dualEigenvalues`,
    `grouped_dualEigenvalues_unique`.
  - : `isDualEigenvalue_iff`, `exists_orthonormalDualBasis_dualEigenvalues`,
    `isDualPosSemidef_iff_dualEigenvalues_nonneg`,
    `isDualPosDef_iff_dualEigenvalues_pos_appreciable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12781

open Matrix TrivSqZeroExt DualNumber
open scoped Matrix ComplexOrder nonZeroDivisors Papers.arxiv_2201_12781

/-! ### 1. Eigenvalues and eigenvectors of dual complex matrices -/

section Eigenpairs

variable {n : Type*} [Fintype n]

/-- A pair `(lam, x)` of a dual complex scalar `lam : ℂ[ε]` and a vector `x : n → ℂ[ε]` is a *dual
eigenpair* of `A : Matrix n n ℂ[ε]` if `x` is appreciable and `A *ᵥ x = lam • x`. -/
def IsDualEigenpair (A : Matrix n n ℂ[ε]) (lam : ℂ[ε]) (x : n → ℂ[ε]) : Prop :=
  IsAppreciableVec x ∧ A *ᵥ x = lam • x
/-- Definitional characterization of `IsDualEigenpair`. -/
theorem isDualEigenpair_def (A : Matrix n n ℂ[ε]) (lam : ℂ[ε]) (x : n → ℂ[ε]) :
    IsDualEigenpair A lam x ↔ IsAppreciableVec x ∧ A *ᵥ x = lam • x := by rfl
@[simp, grind =] theorem isDualEigenpair_iff (A : Matrix n n ℂ[ε]) (lam : ℂ[ε]) (x : n → ℂ[ε]) :
    IsDualEigenpair A lam x ↔ IsAppreciableVec x ∧ A *ᵥ x = lam • x := by rfl
/-- A dual complex number `lam : ℂ[ε]` is an *eigenvalue* of `A : Matrix n n ℂ[ε]` if it admits an
appreciable eigenvector `x : n → ℂ[ε]`. -/
def IsDualEigenvalue (A : Matrix n n ℂ[ε]) (lam : ℂ[ε]) : Prop := ∃ x, IsDualEigenpair A lam x
/-- Definitional characterization of `IsDualEigenvalue`. -/
theorem isDualEigenvalue_def (A : Matrix n n ℂ[ε]) (lam : ℂ[ε]) :
    IsDualEigenvalue A lam ↔ ∃ x, IsDualEigenpair A lam x := by rfl

/-- Full standard-and-infinitesimal characterization of a dual complex eigenpair: `(lam, x)` is a
dual eigenpair of `A` if and only if `x_st` is a nonzero eigenvector of `A_st` for `lam_st` and
`lam_I • x_st = A_I *ᵥ x_st + A_st *ᵥ x_I - lam_st • x_I`. -/
theorem isDualEigenpair_iff_fst_and_snd (A : Matrix n n ℂ[ε]) (lam : ℂ[ε]) (x : n → ℂ[ε]) :
    IsDualEigenpair A lam x ↔
      ((fun i ↦ (x i).fst) ≠ 0 ∧
        A.map fst *ᵥ (fun i ↦ (x i).fst) = lam.fst • (fun i ↦ (x i).fst)) ∧
      lam.snd • (fun i ↦ (x i).fst) =
        A.map snd *ᵥ (fun i ↦ (x i).fst) + A.map fst *ᵥ (fun i ↦ (x i).snd) -
          lam.fst • (fun i ↦ (x i).snd) := by
  rw [isDualEigenpair_def, isAppreciableVec_iff_fst_ne_zero]
  have heq : A *ᵥ x = lam • x ↔
      A.map fst *ᵥ (fun i ↦ (x i).fst) = lam.fst • (fun i ↦ (x i).fst) ∧
        lam.snd • (fun i ↦ (x i).fst) =
          A.map snd *ᵥ (fun i ↦ (x i).fst) + A.map fst *ᵥ (fun i ↦ (x i).snd) -
            lam.fst • (fun i ↦ (x i).snd) := by
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨hf, hs⟩ ↦ funext fun i ↦ ?_⟩
    · simpa [fst_mulVec_apply, Pi.smul_apply, smul_eq_mul] using congrArg fst (congrFun h i)
    · have hs := congrArg snd (congrFun h i)
      simp only [snd_mulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        DualNumber.snd_mul] at hs ⊢
      linear_combination -hs
    · ext
      · simpa [fst_mulVec_apply, Pi.smul_apply, smul_eq_mul] using congrFun hf i
      · have hsi := congrFun hs i
        simp only [snd_mulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          DualNumber.snd_mul] at hsi ⊢
        linear_combination -hsi
  rw [heq, and_assoc]

/-- If `(lam, x)` is a dual eigenpair of `A`, then `(lam.fst, fun i ↦ (x i).fst)` is a complex
eigenpair of `A.map fst` with nonzero eigenvector. -/
theorem IsDualEigenpair.fst_eigenpair {A : Matrix n n ℂ[ε]} {lam : ℂ[ε]} {x : n → ℂ[ε]}
    (h : IsDualEigenpair A lam x) :
    (fun i ↦ (x i).fst) ≠ 0 ∧
      A.map fst *ᵥ (fun i ↦ (x i).fst) = lam.fst • (fun i ↦ (x i).fst) :=
  ((isDualEigenpair_iff_fst_and_snd A lam x).mp h).1

/-- When `fun i ↦ (x i).fst` is already a nonzero eigenvector of `A.map fst` associated with
`lam.fst`, `(lam, x)` is a dual eigenpair of `A` if and only if the infinitesimal equation
`lam.snd • x_st = A.map snd *ᵥ x_st + A.map fst *ᵥ x_I - lam.fst • x_I` holds. -/
theorem isDualEigenpair_iff_snd_of_fst_eigenpair {A : Matrix n n ℂ[ε]} {lam : ℂ[ε]}
    {x : n → ℂ[ε]} (hx_ne : (fun i ↦ (x i).fst) ≠ 0)
    (hx_fst : A.map fst *ᵥ (fun i ↦ (x i).fst) = lam.fst • (fun i ↦ (x i).fst)) :
    IsDualEigenpair A lam x ↔
      lam.snd • (fun i ↦ (x i).fst) =
        A.map snd *ᵥ (fun i ↦ (x i).fst) + A.map fst *ᵥ (fun i ↦ (x i).snd) -
          lam.fst • (fun i ↦ (x i).snd) := by
  rw [isDualEigenpair_iff_fst_and_snd, and_iff_right ⟨hx_ne, hx_fst⟩]

end Eigenpairs

/-! ### 2. Hermitian quadratic forms, definiteness, Rayleigh formula, and orthogonality -/

section HermitianProjections
private lemma isHermitian_map_fst {n : Type*} {A : Matrix n n ℂ[ε]} (hA : A.IsHermitian) :
    (A.map fst).IsHermitian := by
  ext i j; simpa [conjTranspose_apply] using congrArg fst (congr_fun₂ hA.eq i j)
private lemma isHermitian_map_snd {n : Type*} {A : Matrix n n ℂ[ε]} (hA : A.IsHermitian) :
    (A.map snd).IsHermitian := by
  ext i j; simpa [conjTranspose_apply] using congrArg snd (congr_fun₂ hA.eq i j)
end HermitianProjections

section HermitianAndQuadForm

variable {n : Type*} [Fintype n]

/-- For a Hermitian dual complex matrix `A` and any vector `x : n → ℂ[ε]`, the quadratic scalar
`star x ⬝ᵥ (A *ᵥ x)` is fixed by complex conjugation `star`. -/
theorem star_dotProduct_mulVec_self_of_isHermitian {A : Matrix n n ℂ[ε]} (hA : A.IsHermitian)
    (x : n → ℂ[ε]) : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
  calc star (star x ⬝ᵥ (A *ᵥ x))
      = star (A *ᵥ x) ⬝ᵥ x := by
          rw [dotProduct, dotProduct, star_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.star_apply, Pi.star_apply, star_mul, star_star]
    _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [star_mulVec]
    _ = star x ⬝ᵥ (A *ᵥ x) := by rw [← dotProduct_mulVec, hA.eq]

/-- The `ℝ[ε]`-valued quadratic form `x ↦ x* A x` associated to `A : Matrix n n ℂ[ε]`. -/
def dualQuadForm (A : Matrix n n ℂ[ε]) (x : n → ℂ[ε]) : ℝ[ε] :=
  ⟨(star x ⬝ᵥ (A *ᵥ x)).fst.re, (star x ⬝ᵥ (A *ᵥ x)).snd.re⟩
/-- Definitional coordinate formula for `dualQuadForm`. -/
theorem dualQuadForm_def (A : Matrix n n ℂ[ε]) (x : n → ℂ[ε]) :
    dualQuadForm A x = ⟨(star x ⬝ᵥ (A *ᵥ x)).fst.re, (star x ⬝ᵥ (A *ᵥ x)).snd.re⟩ := by rfl
@[simp, grind =] theorem fst_dualQuadForm (A : Matrix n n ℂ[ε]) (x : n → ℂ[ε]) :
    (dualQuadForm A x).fst = (star x ⬝ᵥ (A *ᵥ x)).fst.re := by rfl
@[simp, grind =] theorem snd_dualQuadForm (A : Matrix n n ℂ[ε]) (x : n → ℂ[ε]) :
    (dualQuadForm A x).snd = (star x ⬝ᵥ (A *ᵥ x)).snd.re := by rfl

/-- When `A` is Hermitian, embedding `dualQuadForm A x : ℝ[ε]` into `ℂ[ε]` recovers
`star x ⬝ᵥ (A *ᵥ x)`. -/
theorem ofReal_dualQuadForm {A : Matrix n n ℂ[ε]} (hA : A.IsHermitian)
    (x : n → ℂ[ε]) : ofReal (dualQuadForm A x) = star x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨p, hp⟩ :=
    (star_eq_self_iff_mem_range_ofReal _).mp (star_dotProduct_mulVec_self_of_isHermitian hA x)
  have hpeq : p = dualQuadForm A x :=
    TrivSqZeroExt.ext (by simpa using congrArg (Complex.re ∘ fst) hp)
      (by simpa using congrArg (Complex.re ∘ snd) hp)
  rwa [← hpeq]

/-- A dual complex matrix `A : Matrix n n ℂ[ε]` is *positive semidefinite* if it is Hermitian and
`0 ≤ dualQuadForm A x` holds for every `x : n → ℂ[ε]`. -/
def IsDualPosSemidef (A : Matrix n n ℂ[ε]) : Prop := A.IsHermitian ∧ ∀ x, 0 ≤ dualQuadForm A x
/-- Definitional characterization of `IsDualPosSemidef`. -/
theorem isDualPosSemidef_def (A : Matrix n n ℂ[ε]) :
    IsDualPosSemidef A ↔ A.IsHermitian ∧ ∀ x, 0 ≤ dualQuadForm A x := by rfl
/-- Every dual positive semidefinite matrix is Hermitian. -/
theorem IsDualPosSemidef.isHermitian {A : Matrix n n ℂ[ε]} (hA : IsDualPosSemidef A) :
    A.IsHermitian := hA.1
/-- A dual complex matrix `A : Matrix n n ℂ[ε]` is *positive definite* if it is Hermitian and for
every appreciable `x : n → ℂ[ε]`, `dualQuadForm A x` is strictly positive and appreciable. -/
def IsDualPosDef (A : Matrix n n ℂ[ε]) : Prop :=
  A.IsHermitian ∧ ∀ x, IsAppreciableVec x →
    0 < dualQuadForm A x ∧ IsAppreciable (dualQuadForm A x)
/-- Definitional characterization of `IsDualPosDef`. -/
theorem isDualPosDef_def (A : Matrix n n ℂ[ε]) :
    IsDualPosDef A ↔ A.IsHermitian ∧ ∀ x, IsAppreciableVec x →
      0 < dualQuadForm A x ∧ IsAppreciable (dualQuadForm A x) := by rfl
/-- Every dual positive definite matrix is Hermitian. -/
theorem IsDualPosDef.isHermitian {A : Matrix n n ℂ[ε]} (hA : IsDualPosDef A) :
    A.IsHermitian := hA.1

/-- On any infinitesimal dual complex vector `x`, the quadratic form `dualQuadForm A x` vanishes. -/
theorem dualQuadForm_eq_zero_of_isInfinitesimalVec (A : Matrix n n ℂ[ε]) {x : n → ℂ[ε]}
    (hx : IsInfinitesimalVec x) : dualQuadForm A x = 0 := by
  have hx0 : ∀ i, (x i).fst = 0 := by simpa [isInfinitesimalVec_def] using hx
  have hmv0 : ∀ i, ((A *ᵥ x) i).fst = 0 := fun i ↦ by
    rw [fst_mulVec_apply]; simp [mulVec, dotProduct, hx0]
  have hdot : star x ⬝ᵥ (A *ᵥ x) = 0 := Finset.sum_eq_zero fun i _ ↦ by ext <;> simp [hx0 i, hmv0 i]
  ext <;> simp [dualQuadForm_def, hdot]
/-- Every dual positive definite matrix is dual positive semidefinite. -/
theorem IsDualPosDef.isDualPosSemidef {A : Matrix n n ℂ[ε]} (hA : IsDualPosDef A) :
    IsDualPosSemidef A := by
  refine ⟨hA.1, fun x ↦ ?_⟩
  by_cases hx : IsAppreciableVec x
  · exact (hA.2 x hx).1.le
  · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
    rw [dualQuadForm_eq_zero_of_isInfinitesimalVec A hx]
private lemma dualVecNorm_sq_fst_pos {x : n → ℂ[ε]} (hx : IsAppreciableVec x) :
    0 < (dualVecNorm x ^ 2).fst := by
  obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_def x).mp hx
  rw [isAppreciable_iff] at hi₀
  rw [fst_pow, fst_dualVecNorm]
  exact sq_pos_of_pos (Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩))
/-- Every eigenvalue of a Hermitian dual complex matrix `A : Matrix n n ℂ[ε]` is a real dual number
(belongs to `Set.range ofReal`). -/
theorem mem_range_ofReal_of_isDualEigenvalue {A : Matrix n n ℂ[ε]}
    (hA : A.IsHermitian) {lam : ℂ[ε]} (hlam : IsDualEigenvalue A lam) :
    lam ∈ Set.range ofReal := by
  obtain ⟨x, hx_app, hx_eq⟩ := hlam
  rw [← star_eq_self_iff_mem_range_ofReal]
  have hquad : star x ⬝ᵥ (A *ᵥ x) = lam * (star x ⬝ᵥ x) := by
    rw [hx_eq, dotProduct_smul, smul_eq_mul]
  have hself : star (star x ⬝ᵥ x) = star x ⬝ᵥ x := by
    rw [← ofReal_dualVecNorm_sq, star_ofReal]
  have hstar_eq : star lam * (star x ⬝ᵥ x) = lam * (star x ⬝ᵥ x) := by
    calc star lam * (star x ⬝ᵥ x) = star (lam * (star x ⬝ᵥ x)) := by rw [star_mul, hself, mul_comm]
      _ = star x ⬝ᵥ (A *ᵥ x) := by rw [← hquad, star_dotProduct_mulVec_self_of_isHermitian hA]
      _ = lam * (star x ⬝ᵥ x) := hquad
  have hsub : (star lam - lam) * (star x ⬝ᵥ x) = 0 := by rw [sub_mul, hstar_eq, sub_self]
  have hreg : star x ⬝ᵥ x ∈ (ℂ[ε])⁰ := by
    rw [DualNumber.mem_nonZeroDivisors_iff, ← ofReal_dualVecNorm_sq, fst_ofReal]
    exact Complex.ofReal_ne_zero.mpr (dualVecNorm_sq_fst_pos hx_app).ne'
  exact sub_eq_zero.mp ((_root_.mem_nonZeroDivisors_iff.mp hreg).2 _ hsub)

/-- For a dual eigenpair `(lam, x)` of a Hermitian matrix `A : Matrix n n ℂ[ε]`, `A.map fst` is
complex Hermitian and `lam.fst` is a real eigenvalue of `A.map fst` with nonzero eigenvector
`fun i ↦ (x i).fst`. -/
theorem fst_eigenvalue_of_isDualEigenpair {A : Matrix n n ℂ[ε]} (hA : A.IsHermitian)
    {lam : ℂ[ε]} {x : n → ℂ[ε]} (hx : IsDualEigenpair A lam x) :
    (A.map fst).IsHermitian ∧ (fun i ↦ (x i).fst) ≠ 0 ∧
      A.map fst *ᵥ (fun i ↦ (x i).fst) = lam.fst • (fun i ↦ (x i).fst) :=
  ⟨isHermitian_map_fst hA, hx.fst_eigenpair.1, hx.fst_eigenpair.2⟩

/-- For any dual eigenpair `(lam, x)` of `A`, the standard-part inner product
`star x_st ⬝ᵥ x_st` is nonzero. -/
theorem IsDualEigenpair.star_fst_dotProduct_self_ne_zero {A : Matrix n n ℂ[ε]} {lam : ℂ[ε]}
    {x : n → ℂ[ε]} (hx : IsDualEigenpair A lam x) :
    star (fun i ↦ (x i).fst) ⬝ᵥ (fun i ↦ (x i).fst) ≠ 0 := by
  have hf := congrArg fst (ofReal_dualVecNorm_sq x)
  rw [fst_ofReal] at hf
  have hdot : star (fun i ↦ (x i).fst) ⬝ᵥ (fun i ↦ (x i).fst) =
      ((dualVecNorm x ^ 2).fst : ℂ) := by simpa [dotProduct, fst_sum] using hf.symm
  rw [hdot]; exact Complex.ofReal_ne_zero.mpr (dualVecNorm_sq_fst_pos hx.1).ne'

/-- Rayleigh quotient formula for the infinitesimal part of an eigenvalue of a Hermitian dual
complex matrix: `lam.snd = (x_st* A_I x_st) / (x_st* x_st)`. -/
theorem snd_eigenvalue_eq_rayleigh {A : Matrix n n ℂ[ε]} (hA : A.IsHermitian)
    {lam : ℂ[ε]} {x : n → ℂ[ε]} (hx : IsDualEigenpair A lam x) :
    lam.snd =
      (star (fun i ↦ (x i).fst) ⬝ᵥ (A.map snd *ᵥ fun i ↦ (x i).fst)) /
        (star (fun i ↦ (x i).fst) ⬝ᵥ fun i ↦ (x i).fst) := by
  obtain ⟨⟨_, hfst⟩, hsnd⟩ := (isDualEigenpair_iff_fst_and_snd A lam x).mp hx
  obtain ⟨μ, hμ⟩ := mem_range_ofReal_of_isDualEigenvalue hA ⟨x, hx⟩
  set x₀ : n → ℂ := fun i ↦ (x i).fst
  set x₁ : n → ℂ := fun i ↦ (x i).snd
  have hstar_lam : star lam.fst = lam.fst := by rw [← hμ, fst_ofReal]; simp
  have hcancel : star x₀ ⬝ᵥ (A.map fst *ᵥ x₁) = lam.fst * (star x₀ ⬝ᵥ x₁) := by
    calc star x₀ ⬝ᵥ (A.map fst *ᵥ x₁)
        = (star x₀ ᵥ* (A.map fst)ᴴ) ⬝ᵥ x₁ := by
            rw [← dotProduct_mulVec, (isHermitian_map_fst hA).eq]
      _ = lam.fst * (star x₀ ⬝ᵥ x₁) := by
            rw [← star_mulVec, hfst, star_smul, smul_dotProduct, smul_eq_mul, hstar_lam]
  have hd : star x₀ ⬝ᵥ (lam.snd • x₀) =
      star x₀ ⬝ᵥ (A.map snd *ᵥ x₀ + A.map fst *ᵥ x₁ - lam.fst • x₁) :=
    congrArg (star x₀ ⬝ᵥ ·) hsnd
  simp only [dotProduct_smul, dotProduct_sub, dotProduct_add, smul_eq_mul] at hd
  rw [hcancel] at hd
  exact eq_div_of_mul_eq hx.star_fst_dotProduct_self_ne_zero (by linear_combination hd)

private lemma nonneg_of_mul_nonneg_of_fst_pos {μ s : ℝ[ε]} (hs : 0 < s.fst) (h : 0 ≤ μ * s) :
    0 ≤ μ := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < s * (-μ) := mul_pos_of_fst_pos hs (neg_pos.mpr hlt)
  rw [mul_neg, mul_comm s μ, neg_pos] at hpos
  exact not_lt_of_ge h hpos

private lemma star_dotProduct_map_fst_eq_ofReal {A : Matrix n n ℂ[ε]} (hA : A.IsHermitian)
    (v : n → ℂ) :
    star v ⬝ᵥ (A.map fst *ᵥ v) = ((dualQuadForm A (fun i ↦ inl (v i))).fst : ℂ) := by
  have hf := congrArg fst (ofReal_dualQuadForm hA (fun i ↦ inl (v i)))
  rw [fst_ofReal] at hf
  simpa [dotProduct, fst_sum, fst_mulVec_apply] using hf.symm

/-- If `A : Matrix n n ℂ[ε]` is dual positive semidefinite, then its standard part `A.map fst` is
complex positive semidefinite. -/
theorem IsDualPosSemidef.posSemidef_map_fst {A : Matrix n n ℂ[ε]} (hA : IsDualPosSemidef A) :
    (A.map fst).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_map_fst hA.1, fun v ↦ ?_⟩
  rw [star_dotProduct_map_fst_eq_ofReal hA.1 v]
  exact Complex.nonneg_iff.mpr ⟨by simpa using fst_nonneg_of_nonneg (hA.2 _), by simp⟩

/-- Every eigenvalue of a dual positive semidefinite matrix `A : Matrix n n ℂ[ε]` is a nonnegative
real dual number. -/
theorem IsDualPosSemidef.eigenvalue_nonneg {A : Matrix n n ℂ[ε]} (hA : IsDualPosSemidef A)
    {lam : ℂ[ε]} (hlam : IsDualEigenvalue A lam) :
    ∃ μ : ℝ[ε], 0 ≤ μ ∧ ofReal μ = lam := by
  obtain ⟨μ, hμ⟩ := mem_range_ofReal_of_isDualEigenvalue hA.1 hlam
  obtain ⟨x, hx_app, hx_eq⟩ := hlam
  have hquad : dualQuadForm A x = μ * dualVecNorm x ^ 2 := ofReal_injective
    (by rw [ofReal_dualQuadForm hA.1, map_mul, hμ, ofReal_dualVecNorm_sq, hx_eq,
      dotProduct_smul, smul_eq_mul])
  exact ⟨μ, nonneg_of_mul_nonneg_of_fst_pos (dualVecNorm_sq_fst_pos hx_app) (hquad ▸ hA.2 x), hμ⟩

/-- If `A : Matrix n n ℂ[ε]` is dual positive definite, then its standard part `A.map fst` is
complex positive definite. -/
theorem IsDualPosDef.posDef_map_fst {A : Matrix n n ℂ[ε]} (hA : IsDualPosDef A) :
    (A.map fst).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_map_fst hA.1, fun v hv ↦ ?_⟩
  obtain ⟨hpos, happ⟩ := hA.2 (fun i ↦ inl (v i))
    ((isAppreciableVec_iff_fst_ne_zero _).mpr (by simpa using hv))
  rw [isAppreciable_iff] at happ
  rw [star_dotProduct_map_fst_eq_ofReal hA.1 v]
  exact Complex.pos_iff.mpr
    ⟨by simpa using lt_of_le_of_ne (fst_nonneg_of_nonneg hpos.le) (Ne.symm happ), by simp⟩

/-- Every eigenvalue of a dual positive definite matrix `A : Matrix n n ℂ[ε]` is a strictly
positive appreciable real dual number. -/
theorem IsDualPosDef.eigenvalue_pos_appreciable {A : Matrix n n ℂ[ε]} (hA : IsDualPosDef A)
    {lam : ℂ[ε]} (hlam : IsDualEigenvalue A lam) :
    ∃ μ : ℝ[ε], 0 < μ ∧ IsAppreciable μ ∧ ofReal μ = lam := by
  obtain ⟨μ, hμ⟩ := mem_range_ofReal_of_isDualEigenvalue hA.1 hlam
  obtain ⟨x, hx_app, hx_eq⟩ := hlam
  obtain ⟨hpos, happ⟩ := hA.2 x hx_app
  rw [isAppreciable_iff] at happ
  have hquad : dualQuadForm A x = μ * dualVecNorm x ^ 2 := ofReal_injective
    (by rw [ofReal_dualQuadForm hA.1, map_mul, hμ, ofReal_dualVecNorm_sq, hx_eq,
      dotProduct_smul, smul_eq_mul])
  have hμ_nn : 0 ≤ μ :=
    nonneg_of_mul_nonneg_of_fst_pos (dualVecNorm_sq_fst_pos hx_app) (hquad ▸ hpos.le)
  have hμ_fst_ne : μ.fst ≠ 0 := fun h0 ↦ happ (by rw [hquad, fst_mul, h0, zero_mul])
  have hμ_fst_pos : 0 < μ.fst :=
    lt_of_le_of_ne (fst_nonneg_of_nonneg hμ_nn) (Ne.symm hμ_fst_ne)
  exact ⟨μ, (lt_iff 0 μ).mpr (Or.inl hμ_fst_pos), (isAppreciable_iff μ).mpr hμ_fst_ne, hμ⟩

/-- Two eigenvectors of a Hermitian dual complex matrix `A : Matrix n n ℂ[ε]` associated with
eigenvalues having distinct standard parts are orthogonal (`star x ⬝ᵥ y = 0`). -/
theorem dotProduct_eq_zero_of_fst_ne {A : Matrix n n ℂ[ε]} (hA : A.IsHermitian)
    {lam mu : ℂ[ε]} {x y : n → ℂ[ε]} (hx : IsDualEigenpair A lam x)
    (hy : IsDualEigenpair A mu y) (hne : lam.fst ≠ mu.fst) : star x ⬝ᵥ y = 0 := by
  have hstar_lam : star lam = lam :=
    (star_eq_self_iff_mem_range_ofReal lam).mpr (mem_range_ofReal_of_isDualEigenvalue hA ⟨x, hx⟩)
  have heq : lam * (star x ⬝ᵥ y) = mu * (star x ⬝ᵥ y) := by
    calc lam * (star x ⬝ᵥ y)
        = (lam • star x) ⬝ᵥ y := by rw [smul_dotProduct, smul_eq_mul]
      _ = star (lam • x) ⬝ᵥ y := by
          congr 1; funext i; simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
            hstar_lam, mul_comm]
      _ = (star x ᵥ* Aᴴ) ⬝ᵥ y := by rw [← hx.2, star_mulVec]
      _ = mu * (star x ⬝ᵥ y) := by
          rw [← dotProduct_mulVec, hA.eq, hy.2, dotProduct_smul, smul_eq_mul]
  have hsub : (lam - mu) * (star x ⬝ᵥ y) = 0 := by rw [sub_mul, heq, sub_self]
  have hreg : lam - mu ∈ (ℂ[ε])⁰ :=
    DualNumber.mem_nonZeroDivisors_iff.mpr (by rw [fst_sub]; exact sub_ne_zero.mpr hne)
  exact (_root_.mem_nonZeroDivisors_iff.mp hreg).1 _ hsub

end HermitianAndQuadForm

/-! ### 3. Unitary spectral decomposition and uniqueness -/

section SpectralDecomposition

private noncomputable def sortedEigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hM.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)
private lemma sortedEigenvalues_antitone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : Antitone (sortedEigenvalues hM) := fun _ _ hij ↦
  hM.eigenvalues₀_antitone (by simpa [finCongr] using hij)
private noncomputable def sortedPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
private lemma eigenvalues_sortedPerm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (i : Fin n) :
    hM.eigenvalues (sortedPerm n i) = sortedEigenvalues hM i := by
  simp [IsHermitian.eigenvalues, sortedPerm, sortedEigenvalues]
private noncomputable def sortedUnitary {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : Matrix (Fin n) (Fin n) ℂ :=
  (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).submatrix id (sortedPerm n)
private lemma mem_unitary_iff_conjTranspose {R m : Type*} [Fintype m] [DecidableEq m]
    [Ring R] [StarRing R] {U : Matrix m m R} :
    U ∈ unitary (Matrix m m R) ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
private lemma sortedUnitary_mem_unitary {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : sortedUnitary hM ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  let U : Matrix (Fin n) (Fin n) ℂ := hM.eigenvectorUnitary
  obtain ⟨hU₁, hU₂⟩ := mem_unitary_iff_conjTranspose.mp hM.eigenvectorUnitary.2
  refine mem_unitary_iff_conjTranspose.mpr ⟨?_, ?_⟩
  · ext i j
    simpa [sortedUnitary, Matrix.mul_apply, Matrix.one_apply, (sortedPerm n).injective.eq_iff]
      using congr_fun₂ hU₁ (sortedPerm n i) (sortedPerm n j)
  · ext i j
    rw [Matrix.mul_apply, show sortedUnitary hM = U.submatrix id (sortedPerm n) from rfl]
    simp only [submatrix_apply, id_eq, conjTranspose_apply]
    rw [Equiv.sum_comp (sortedPerm n) fun l ↦ U i l * star (U j l)]
    simpa [U, Matrix.mul_apply, conjTranspose_apply] using congr_fun₂ hU₂ i j
private lemma conjTranspose_sortedUnitary_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    (sortedUnitary hM)ᴴ * M * sortedUnitary hM =
      diagonal (Complex.ofReal ∘ sortedEigenvalues hM) := by
  let U : Matrix (Fin n) (Fin n) ℂ := hM.eigenvectorUnitary
  have hdiag : Uᴴ * M * U = diagonal (Complex.ofReal ∘ hM.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hM.conjStarAlgAut_star_eigenvectorUnitary
  ext i j
  have h := congr_fun₂ hdiag (sortedPerm n i) (sortedPerm n j)
  have hmul : ((sortedUnitary hM)ᴴ * M * sortedUnitary hM) i j =
      (Uᴴ * M * U) (sortedPerm n i) (sortedPerm n j) := by simp [sortedUnitary, U, Matrix.mul_apply]
  rw [hmul, h]
  by_cases hij : i = j
  · subst hij; simp [eigenvalues_sortedPerm]
  · simp [hij, (sortedPerm n).injective.ne hij]
private lemma charpoly_eq_prod_sortedEigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C ((sortedEigenvalues hM i : ℝ) : ℂ)) := by
  rw [hM.charpoly_eq]
  simpa [eigenvalues_sortedPerm] using (Equiv.prod_comp (sortedPerm n)
    fun l ↦ (Polynomial.X - Polynomial.C ((hM.eigenvalues l : ℝ) : ℂ))).symm
private lemma eq_and_offDiag_zero_of_antitone_unitary_diagonal {m : ℕ} {d₁ d₂ : Fin m → ℝ}
    (hd₁ : Antitone d₁) (hd₂ : Antitone d₂) {Q : Matrix (Fin m) (Fin m) ℂ}
    (hQ : Q ∈ unitary (Matrix (Fin m) (Fin m) ℂ))
    (hcomm : diagonal (Complex.ofReal ∘ d₁) * Q = Q * diagonal (Complex.ofReal ∘ d₂)) :
    d₁ = d₂ ∧ ∀ p q : Fin m, d₁ p ≠ d₂ q → Q p q = 0 := by
  have hoff : ∀ p q : Fin m, d₁ p ≠ d₂ q → Q p q = 0 := fun p q hne ↦ by
    have hpq := congr_fun₂ hcomm p q
    simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at hpq
    have hsub : (((d₁ p - d₂ q : ℝ) : ℂ)) * Q p q = 0 := by push_cast; linear_combination hpq
    exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  refine ⟨?_, hoff⟩
  obtain ⟨hQ₁, hQ₂⟩ := mem_unitary_iff_conjTranspose.mp hQ
  set D₁ : Matrix (Fin m) (Fin m) ℂ := diagonal (Complex.ofReal ∘ d₁)
  set D₂ : Matrix (Fin m) (Fin m) ℂ := diagonal (Complex.ofReal ∘ d₂)
  have hD₁ : D₁ = Q * D₂ * Qᴴ := by rw [← hcomm, Matrix.mul_assoc, hQ₂, Matrix.mul_one]
  have hcp : D₁.charpoly = D₂.charpoly := by
    rw [hD₁, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ₁, Matrix.one_mul]
  have hroots : ∀ d : Fin m → ℝ,
      ((diagonal (Complex.ofReal ∘ d)).charpoly.roots.map Complex.re) =
        (List.ofFn d : Multiset ℝ) := fun d ↦ by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp [Function.comp_def, Fin.univ_val_map]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hperm : (List.ofFn d₁).Perm (List.ofFn d₂) :=
    Multiset.coe_eq_coe.mp (by rw [← hroots d₁, ← hroots d₂, hcp])
  exact List.ofFn_inj.mp (hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hba hab)
    hd₁.sortedGE_ofFn.pairwise hd₂.sortedGE_ofFn.pairwise)
private noncomputable def fiberFinset {n : ℕ} (d : Fin n → ℝ) (c : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun p ↦ d p = c
private noncomputable def fiberOrderIso {n : ℕ} (d : Fin n → ℝ) (c : ℝ) :
    Fin (fiberFinset d c).card ≃o fiberFinset d c := (fiberFinset d c).orderIsoOfFin rfl
private lemma sum_eq_sum_fiberOrderIso {n : ℕ} (d : Fin n → ℝ) (c : ℝ) (g : Fin n → ℂ)
    (hg : ∀ r : Fin n, d r ≠ c → g r = 0) :
    ∑ r : Fin n, g r = ∑ i : Fin (fiberFinset d c).card, g (fiberOrderIso d c i).1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ d r = c) g,
    Finset.sum_eq_zero fun r hr ↦ hg r (Finset.mem_filter.mp hr).2, add_zero]
  change ∑ r ∈ fiberFinset d c, g r = _
  rw [← Finset.sum_attach (fiberFinset d c) g]
  exact (Equiv.sum_comp (fiberOrderIso d c).toEquiv fun x ↦ g x.1).symm
private lemma isHermitian_submatrix_self {m k : Type*} {M : Matrix m m ℂ}
    (hM : M.IsHermitian) (f : k → m) : (M.submatrix f f).IsHermitian := by
  ext i j; simpa [conjTranspose_apply] using congr_fun₂ hM.eq (f i) (f j)

private lemma exists_fiber_unitary_diag {n : ℕ} (d : Fin n → ℝ) {H₀ : Matrix (Fin n) (Fin n) ℂ}
    (hH₀ : H₀.IsHermitian) :
    ∃ (V : Matrix (Fin n) (Fin n) ℂ) (d_inf : Fin n → ℝ),
      V ∈ unitary (Matrix (Fin n) (Fin n) ℂ) ∧
      (∀ p q : Fin n, d p ≠ d q → V p q = 0) ∧
      Vᴴ * diagonal (Complex.ofReal ∘ d) * V = diagonal (Complex.ofReal ∘ d) ∧
      (Vᴴ * H₀ * V).IsHermitian ∧
      (∀ p : Fin n, (Vᴴ * H₀ * V) p p = (d_inf p : ℂ)) ∧
      (∀ p q : Fin n, d p = d q → p ≠ q → (Vᴴ * H₀ * V) p q = 0) ∧
      (∀ p q : Fin n, d p = d q → p ≤ q → d_inf q ≤ d_inf p) := by
  let HBlock (c : ℝ) : Matrix (Fin (fiberFinset d c).card) (Fin (fiberFinset d c).card) ℂ :=
    H₀.submatrix (fun i ↦ (fiberOrderIso d c i).1) (fun i ↦ (fiberOrderIso d c i).1)
  have hHBlock (c : ℝ) : (HBlock c).IsHermitian :=
    isHermitian_submatrix_self hH₀ (fun i ↦ (fiberOrderIso d c i).1)
  let UBlock (c : ℝ) := sortedUnitary (hHBlock c)
  let idx (c : ℝ) (p : Fin n) (hp : d p = c) : Fin (fiberFinset d c).card :=
    (fiberOrderIso d c).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let V : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun p q ↦ if h : d p = d q then UBlock (d q) (idx (d q) p h) (idx (d q) q rfl) else 0
  let valOn (c : ℝ) (p : Fin n) (hp : d p = c) : ℝ := sortedEigenvalues (hHBlock c) (idx c p hp)
  let d_inf : Fin n → ℝ := fun p ↦ valOn (d p) p rfl
  have hvalOn : ∀ (c : ℝ) (p : Fin n) (hp : d p = c), d_inf p = valOn c p hp := by
    intro c p hp; subst hp; rfl
  have hV_off : ∀ p q : Fin n, d p ≠ d q → V p q = 0 := fun p q hne ↦ by simp [V, hne]
  have hV_on : ∀ (c : ℝ) (p q : Fin n) (hp : d p = c) (hq : d q = c),
      V p q = UBlock c (idx c p hp) (idx c q hq) := by intro c p q hp hq; subst hq; simp [V, hp]
  have hidx_iso : ∀ (c : ℝ) (i : Fin (fiberFinset d c).card),
      idx c (fiberOrderIso d c i).1 (Finset.mem_filter.mp (fiberOrderIso d c i).2).2 = i :=
    fun c i ↦ (fiberOrderIso d c).symm_apply_apply i
  have hVH_V : Vᴴ * V = 1 := by
    ext p q; rw [Matrix.mul_apply]
    by_cases h : d p = d q
    · set c := d q
      rw [sum_eq_sum_fiberOrderIso d c _ (fun r hr ↦ by rw [hV_off r q hr, mul_zero])]
      have hterms : ∀ i : Fin (fiberFinset d c).card,
          (Vᴴ) p (fiberOrderIso d c i).1 * V (fiberOrderIso d c i).1 q =
            star (UBlock c i (idx c p h)) * UBlock c i (idx c q rfl) := fun i ↦ by
        have hi : d (fiberOrderIso d c i).1 = c := (Finset.mem_filter.mp (fiberOrderIso d c i).2).2
        rw [conjTranspose_apply, hV_on c _ p hi h, hV_on c _ q hi rfl, hidx_iso c i]
      simp_rw [hterms]
      have hU := (mem_unitary_iff_conjTranspose.mp (sortedUnitary_mem_unitary (hHBlock c))).1
      have hentry := congr_fun₂ hU (idx c p h) (idx c q rfl)
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hentry
      rw [hentry]
      have hinj : idx c p h = idx c q rfl ↔ p = q := by simp [idx, Subtype.ext_iff]
      simp [Matrix.one_apply, hinj]
    · rw [Finset.sum_eq_zero]
      · simp [show p ≠ q from fun hpq ↦ h (hpq ▸ rfl)]
      · intro r _
        by_cases hr : d r = d p
        · rw [hV_off r q (hr ▸ h), mul_zero]
        · rw [conjTranspose_apply, hV_off r p hr, star_zero, zero_mul]
  have hV_unit : V ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    mem_unitary_iff_conjTranspose.mpr ⟨hVH_V, mul_eq_one_comm.mp hVH_V⟩
  have hcomm_d : diagonal (Complex.ofReal ∘ d) * V = V * diagonal (Complex.ofReal ∘ d) := by
    ext p q; simp only [diagonal_mul, mul_diagonal, Function.comp_apply]
    by_cases h : d p = d q
    · rw [h, mul_comm]
    · rw [hV_off p q h, mul_zero, zero_mul]
  have hV_diag : Vᴴ * diagonal (Complex.ofReal ∘ d) * V = diagonal (Complex.ofReal ∘ d) := by
    rw [Matrix.mul_assoc, hcomm_d, ← Matrix.mul_assoc, hVH_V, Matrix.one_mul]
  have hH₁_herm : (Vᴴ * H₀ * V).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hH₀.eq, Matrix.mul_assoc]
  have hH₁_on : ∀ (c : ℝ) (p q : Fin n) (hp : d p = c) (hq : d q = c),
      (Vᴴ * H₀ * V) p q =
        diagonal (Complex.ofReal ∘ sortedEigenvalues (hHBlock c)) (idx c p hp) (idx c q hq) := by
    intro c p q hp hq
    calc (Vᴴ * H₀ * V) p q
        = ∑ r : Fin n, (Vᴴ * H₀) p r * V r q := by rw [Matrix.mul_apply]
      _ = ∑ j : Fin (fiberFinset d c).card,
            (Vᴴ * H₀) p (fiberOrderIso d c j).1 * V (fiberOrderIso d c j).1 q :=
          sum_eq_sum_fiberOrderIso d c _ fun r hr ↦ by rw [hV_off r q (hq ▸ hr), mul_zero]
      _ = ∑ j : Fin (fiberFinset d c).card,
            (∑ i : Fin (fiberFinset d c).card,
              star (UBlock c i (idx c p hp)) * HBlock c i j) * UBlock c j (idx c q hq) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : d (fiberOrderIso d c j).1 = c :=
            (Finset.mem_filter.mp (fiberOrderIso d c j).2).2
          rw [hV_on c _ q hj hq, hidx_iso c j]
          congr 1
          rw [Matrix.mul_apply, sum_eq_sum_fiberOrderIso d c _ fun r hr ↦ by
            rw [conjTranspose_apply, hV_off r p (hp ▸ hr), star_zero, zero_mul]]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : d (fiberOrderIso d c i).1 = c :=
            (Finset.mem_filter.mp (fiberOrderIso d c i).2).2
          rw [conjTranspose_apply, hV_on c _ p hi hp, hidx_iso c i]; rfl
      _ = ((UBlock c)ᴴ * HBlock c * UBlock c) (idx c p hp) (idx c q hq) := by
          simp [Matrix.mul_apply]
      _ = diagonal (Complex.ofReal ∘ sortedEigenvalues (hHBlock c)) (idx c p hp) (idx c q hq) := by
          rw [conjTranspose_sortedUnitary_mul (hHBlock c)]
  refine ⟨V, d_inf, hV_unit, hV_off, hV_diag, hH₁_herm,
    fun p ↦ by rw [hH₁_on (d p) p p rfl rfl]; simp [d_inf, valOn], fun p q h hne ↦ ?_,
    fun p q h hpq ↦ ?_⟩
  · rw [hH₁_on (d q) p q h rfl]
    simp [show idx (d q) p h ≠ idx (d q) q rfl from fun heq ↦
      hne (by simpa [idx, Subtype.ext_iff] using congrArg (fiberOrderIso d (d q)) heq)]
  · rw [hvalOn (d q) p h, hvalOn (d q) q rfl]
    exact sortedEigenvalues_antitone (hHBlock (d q)) ((fiberOrderIso d (d q)).symm.monotone hpq)

private lemma exists_antitone_unitary_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hA : A.IsHermitian) :
    ∃ μ : Fin n → ℝ[ε], Antitone μ ∧
      (∀ p : Fin n, (μ p).fst = sortedEigenvalues (isHermitian_map_fst hA) p) ∧
      ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε]),
        Uᴴ * A * U = diagonal (ofReal ∘ μ) ∧
        ∀ j : Fin n, IsDualEigenpair A (ofReal (μ j)) (fun i ↦ U i j) := by
  classical
  have hA₀ : (A.map fst).IsHermitian := isHermitian_map_fst hA
  have hA₁ : (A.map snd).IsHermitian := isHermitian_map_snd hA
  set d : Fin n → ℝ := sortedEigenvalues hA₀
  have hd : Antitone d := sortedEigenvalues_antitone hA₀
  set W₀ : Matrix (Fin n) (Fin n) ℂ := sortedUnitary hA₀
  have hW₀_unit : W₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := sortedUnitary_mem_unitary hA₀
  have hW₀_diag : W₀ᴴ * A.map fst * W₀ = diagonal (Complex.ofReal ∘ d) :=
    conjTranspose_sortedUnitary_mul hA₀
  set H₀ : Matrix (Fin n) (Fin n) ℂ := W₀ᴴ * A.map snd * W₀
  have hH₀ : H₀.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hA₁.eq, ← Matrix.mul_assoc]
  obtain ⟨V, d_inf, hV_unit, _, hV_diag, hH₁_herm, hH₁_diag, hH₁_off, hd_inf_anti⟩ :=
    exists_fiber_unitary_diag d hH₀
  set H₁ : Matrix (Fin n) (Fin n) ℂ := Vᴴ * H₀ * V
  let μ : Fin n → ℝ[ε] := fun p ↦ inl (d p) + inr (d_inf p)
  have hμ_anti : Antitone μ := fun p q hpq ↦ by
    rw [le_iff]
    simp only [μ, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add]
    exact (hd hpq).lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, hd_inf_anti p q heq.symm hpq⟩
  let B : Matrix (Fin n) (Fin n) ℂ[ε] := diagonal (ofReal ∘ μ)
  have hB_fst : B.map fst = diagonal (Complex.ofReal ∘ d) := by
    ext p q; by_cases h : p = q <;> [subst h; simp [B, h]]; simp [B, μ]
  have hB_snd : B.map snd = diagonal (Complex.ofReal ∘ d_inf) := by
    ext p q; by_cases h : p = q <;> [subst h; simp [B, h]]; simp [B, μ]
  let U₀ : Matrix (Fin n) (Fin n) ℂ := (W₀ * V)ᴴ
  have hU₀_unit : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    Unitary.star_mem (mul_mem hW₀_unit hV_unit)
  have hU₀_fst : U₀ * A.map fst * U₀ᴴ = B.map fst := by
    rw [hB_fst]; simp only [U₀, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Vᴴ * W₀ᴴ * A.map fst * (W₀ * V)
        = Vᴴ * (W₀ᴴ * A.map fst * W₀) * V := by simp only [Matrix.mul_assoc]
      _ = diagonal (Complex.ofReal ∘ d) := by rw [hW₀_diag, hV_diag]
  have hU₀_snd : U₀ * A.map snd * U₀ᴴ = H₁ := by
    simp only [U₀, H₁, H₀, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  let S : Matrix (Fin n) (Fin n) ℂ :=
    fun p q ↦ if d p ≠ d q then -H₁ p q / ((d p : ℂ) - (d q : ℂ)) else 0
  have hS_skew : S ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) := by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; ext p q
    change star (S q p) = -S p q; dsimp only [S]
    by_cases h : d p = d q
    · rw [ite_eq_right (not_not.mpr h.symm), ite_eq_right (not_not.mpr h), star_zero, neg_zero]
    · rw [ite_eq_left (Ne.symm h), ite_eq_left h]
      have hH₁_qp : star (H₁ q p) = H₁ p q := by
        simpa [conjTranspose_apply] using congr_fun₂ hH₁_herm.eq p q
      simp only [star_div₀, star_neg, star_sub, hH₁_qp, Complex.star_def, Complex.conj_ofReal]
      have hden : (d q : ℂ) - (d p : ℂ) = -((d p : ℂ) - (d q : ℂ)) := by ring
      rw [hden, div_neg]
  have hS_sylv : B.map fst * S - S * B.map fst = B.map snd - U₀ * A.map snd * U₀ᴴ := by
    rw [hB_fst, hB_snd, hU₀_snd]; ext p q
    change (diagonal (Complex.ofReal ∘ d) * S) p q - (S * diagonal (Complex.ofReal ∘ d)) p q =
      diagonal (Complex.ofReal ∘ d_inf) p q - H₁ p q
    rw [diagonal_mul, mul_diagonal]; dsimp only [Function.comp_apply, S]
    by_cases hd_eq : d p = d q
    · rw [ite_eq_right (not_not.mpr hd_eq), mul_zero, zero_mul, sub_zero]
      by_cases hpq : p = q
      · subst hpq; simp [hH₁_diag p]
      · simp [hpq, hH₁_off p q hd_eq hpq]
    · rw [ite_eq_left hd_eq]
      have hpq : p ≠ q := fun hpq ↦ hd_eq (hpq ▸ rfl)
      have hden : (d p : ℂ) - (d q : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hd_eq)
      simp only [diagonal_apply_ne _ hpq, zero_sub]
      calc (d p : ℂ) * (-H₁ p q / ((d p : ℂ) - (d q : ℂ))) -
            -H₁ p q / ((d p : ℂ) - (d q : ℂ)) * (d q : ℂ)
          = ((d p : ℂ) - (d q : ℂ)) * (-H₁ p q / ((d p : ℂ) - (d q : ℂ))) := by ring
        _ = -H₁ p q := mul_div_cancel₀ _ hden
  obtain ⟨U, hU_unit, hU_diag⟩ := isUnitarySimilar_iff_star_mul_mul.mp
    ((isUnitarySimilar_dualNumber_iff A B).mpr ⟨U₀, hU₀_unit, hU₀_fst, S, hS_skew, hS_sylv⟩)
  refine ⟨μ, hμ_anti, fun p ↦ by simp [μ], U, hU_unit, hU_diag, fun j ↦ ?_⟩
  obtain ⟨hU₁, hU₂⟩ := mem_unitary_iff_conjTranspose.mp hU_unit
  have hcol_unit : IsUnitDualVec (fun i ↦ U i j) := by
    rw [isUnitDualVec_iff_dotProduct_self]
    simpa [Matrix.mul_apply, dotProduct, conjTranspose_apply] using congr_fun₂ hU₁ j j
  have hAU : A * U = U * B := by
    rw [← hU_diag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₂, Matrix.one_mul]
  refine ⟨hcol_unit.isAppreciableVec, funext fun i ↦ ?_⟩
  have hij := congr_fun₂ hAU i j
  rw [Matrix.mul_apply, mul_diagonal] at hij
  simpa [B, mulVec, dotProduct, mul_comm] using hij

/-- The sorted tuple `Fin n → ℝ[ε]` of `n` real-dual eigenvalues of a Hermitian dual complex
matrix `A : Matrix (Fin n) (Fin n) ℂ[ε]` in nonincreasing Qi–Ling–Yan order. -/
noncomputable def dualEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hA : A.IsHermitian) : Fin n → ℝ[ε] := (exists_antitone_unitary_diagonal hA).choose
/-- `dualEigenvalues hA` is antitone (`i ≤ j → dualEigenvalues hA j ≤ dualEigenvalues hA i`). -/
theorem antitone_dualEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hA : A.IsHermitian) : Antitone (dualEigenvalues hA) :=
  (exists_antitone_unitary_diagonal hA).choose_spec.1
private lemma fst_dualEigenvalues_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hA : A.IsHermitian) (p : Fin n) :
    (dualEigenvalues hA p).fst = sortedEigenvalues (isHermitian_map_fst hA) p :=
  (exists_antitone_unitary_diagonal hA).choose_spec.2.1 p

/-- **Unitary spectral decomposition of Hermitian dual complex matrices**: there exists a unitary
`U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε])` with
`Uᴴ * A * U = diagonal (ofReal ∘ dualEigenvalues hA)` whose columns are eigenvectors. -/
theorem exists_unitary_conjTranspose_mul_mul_eq_diagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ[ε]} (hA : A.IsHermitian) :
    ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε]),
      Uᴴ * A * U = diagonal (ofReal ∘ dualEigenvalues hA) ∧
      ∀ j : Fin n, IsDualEigenpair A (ofReal (dualEigenvalues hA j)) (fun i ↦ U i j) :=
  (exists_antitone_unitary_diagonal hA).choose_spec.2.2
private lemma antitone_snd_on_fiber {α : Type*} [Preorder α] {m : α → ℝ[ε]} (hm : Antitone m)
    {c : ℝ} (hc : ∀ i, (m i).fst = c) : Antitone (fun i ↦ (m i).snd) := fun i j hij ↦ by
  rcases (le_iff _ _).mp (hm hij) with hlt | ⟨_, hs⟩
  · rw [hc j, hc i] at hlt; exact absurd hlt (lt_irrefl c)
  · exact hs

/-- **Uniqueness of the sorted real-dual eigenvalue diagonal**: if `μ : Fin n → ℝ[ε]` is antitone
and `U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε])` satisfies
`Uᴴ * A * U = diagonal (ofReal ∘ μ)`, then `μ = dualEigenvalues hA`. -/
theorem dualEigenvalues_eq_of_unitary_diagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ[ε]} (hA : A.IsHermitian) {μ : Fin n → ℝ[ε]}
    (hμ : Antitone μ) {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε]))
    (hdiag : Uᴴ * A * U = diagonal (ofReal ∘ μ)) :
    μ = dualEigenvalues hA := by
  obtain ⟨U₂, hU₂, hdiag₂, _⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
  set μ₂ := dualEigenvalues hA
  have hμ₂ : Antitone μ₂ := antitone_dualEigenvalues hA
  let Q : Matrix (Fin n) (Fin n) ℂ[ε] := Uᴴ * U₂
  have hQ_unit : Q ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε]) :=
    mul_mem (by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU) hU₂
  have hU_mul_star := (mem_unitary_iff_conjTranspose.mp hU).2
  have hU₂_mul_star := (mem_unitary_iff_conjTranspose.mp hU₂).2
  have hQ_comm : diagonal (ofReal ∘ μ) * Q = Q * diagonal (ofReal ∘ μ₂) := by
    dsimp only [Q]
    calc diagonal (ofReal ∘ μ) * (Uᴴ * U₂)
        = Uᴴ * A * (U * Uᴴ) * U₂ := by rw [← hdiag]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U₂ * U₂ᴴ) * A * U₂ := by rw [hU_mul_star, hU₂_mul_star]; simp
      _ = (Uᴴ * U₂) * diagonal (ofReal ∘ μ₂) := by
          rw [← hdiag₂]; simp only [Matrix.mul_assoc]
  set Q₀ : Matrix (Fin n) (Fin n) ℂ := Q.map fst
  have hQ₀_unit : Q₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    ((mem_unitary_dualNumber_iff Q).mp hQ_unit).1
  have hQ₀_comm :
      diagonal (Complex.ofReal ∘ fst ∘ μ) * Q₀ = Q₀ * diagonal (Complex.ofReal ∘ fst ∘ μ₂) := by
    ext p q; simpa [Q₀, diagonal_mul, mul_diagonal] using congrArg fst (congr_fun₂ hQ_comm p q)
  obtain ⟨hfst_eq, hQ₀_off⟩ := eq_and_offDiag_zero_of_antitone_unitary_diagonal
    (fun _ _ hpq ↦ fst_mono (hμ hpq))
    (fun _ _ hpq ↦ fst_mono (hμ₂ hpq)) hQ₀_unit hQ₀_comm
  set d : Fin n → ℝ := fst ∘ μ
  have hd₂ : ∀ q : Fin n, (μ₂ q).fst = d q := fun q ↦ (congrFun hfst_eq q).symm
  have hsnd_fiber : ∀ p q : Fin n, d p = d q →
      ((μ p).snd : ℂ) * Q₀ p q = Q₀ p q * ((μ₂ q).snd : ℂ) := fun p q hdpq ↦ by
    have hpq := congrArg snd (congr_fun₂ hQ_comm p q)
    simp only [diagonal_mul, mul_diagonal, Function.comp_apply, DualNumber.snd_mul,
      fst_ofReal, snd_ofReal] at hpq
    change (d p : ℂ) * (Q p q).snd + ((μ p).snd : ℂ) * Q₀ p q =
      Q₀ p q * ((μ₂ q).snd : ℂ) + (Q p q).snd * ((μ₂ q).fst : ℂ) at hpq
    rw [hd₂ q, hdpq] at hpq; linear_combination hpq
  have hsnd_eq : ∀ p : Fin n, (μ p).snd = (μ₂ p).snd := fun p ↦ by
    set c := d p; let φ := fiberOrderIso d c
    let QBlock : Matrix (Fin (fiberFinset d c).card) (Fin (fiberFinset d c).card) ℂ :=
      Q₀.submatrix (fun i ↦ (φ i).1) (fun i ↦ (φ i).1)
    obtain ⟨hQ₀₁, _⟩ := mem_unitary_iff_conjTranspose.mp hQ₀_unit
    have hQB₁ : QBlockᴴ * QBlock = 1 := by
      ext i j; rw [Matrix.mul_apply]
      have hj : d (φ j).1 = c := (Finset.mem_filter.mp (φ j).2).2
      have hsum := sum_eq_sum_fiberOrderIso d c (fun r ↦ star (Q₀ r (φ i).1) * Q₀ r (φ j).1)
        fun r hr ↦ by rw [hQ₀_off r (φ j).1 (by rw [hd₂, hj]; exact hr), mul_zero]
      simp only [QBlock, submatrix_apply, conjTranspose_apply]; rw [← hsum]
      have hentry := congr_fun₂ hQ₀₁ (φ i).1 (φ j).1
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hentry
      have hinj : (φ i).1 = (φ j).1 ↔ i = j := by simp
      rw [hentry]; simp [Matrix.one_apply, hinj]
    have hQB_unit : QBlock ∈ unitary (Matrix (Fin (fiberFinset d c).card)
        (Fin (fiberFinset d c).card) ℂ) :=
      mem_unitary_iff_conjTranspose.mpr ⟨hQB₁, mul_eq_one_comm.mp hQB₁⟩
    let s₁ : Fin (fiberFinset d c).card → ℝ := fun i ↦ (μ (φ i).1).snd
    let s₂ : Fin (fiberFinset d c).card → ℝ := fun i ↦ (μ₂ (φ i).1).snd
    have hs₁_anti : Antitone s₁ := antitone_snd_on_fiber (hμ.comp_monotone φ.monotone)
      fun i ↦ (Finset.mem_filter.mp (φ i).2).2
    have hs₂_anti : Antitone s₂ := antitone_snd_on_fiber (hμ₂.comp_monotone φ.monotone)
      fun i ↦ (hd₂ (φ i).1).trans (Finset.mem_filter.mp (φ i).2).2
    have hQB_comm :
        diagonal (Complex.ofReal ∘ s₁) * QBlock = QBlock * diagonal (Complex.ofReal ∘ s₂) := by
      ext i j; simp only [diagonal_mul, mul_diagonal, Function.comp_apply, QBlock,
        submatrix_apply, s₁, s₂]
      exact hsnd_fiber (φ i).1 (φ j).1
        ((Finset.mem_filter.mp (φ i).2).2.trans (Finset.mem_filter.mp (φ j).2).2.symm)
    have hs_eq : s₁ = s₂ :=
      (eq_and_offDiag_zero_of_antitone_unitary_diagonal hs₁_anti hs₂_anti hQB_unit hQB_comm).1
    let ip : Fin (fiberFinset d c).card :=
      φ.symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
    have hip : (φ ip).1 = p := by simp [ip]
    simpa [s₁, s₂, hip] using congrFun hs_eq ip
  exact funext fun p ↦ TrivSqZeroExt.ext (congrFun hfst_eq p) (hsnd_eq p)

/-! ### 4. Multiplicity-grouped block form and uniqueness -/

/-- **Grouped multiplicity form of the Hermitian dual spectral decomposition**: for any Hermitian
`A : Matrix (Fin n) (Fin n) ℂ[ε]`, there exist a count `r` of distinct standard eigenvalues,
block multiplicities `k : Fin r → ℕ` (`0 < k i`, `∑ i, k i = n`), strictly decreasing real
standard eigenvalues `lam_st : Fin r → ℝ` where `lam_st i` has multiplicity `k i` in
`(A.map fst).charpoly`, antitone infinitesimal parts `lam_inf : (i : Fin r) → Fin (k i) → ℝ`, a
lexicographic order-preserving bijection `e : (Σ i : Fin r, Fin (k i)) ≃ Fin n`, and a unitary
`U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε])` diagonalizing `A` with column eigenvectors matching
`⟨lam_st i, lam_inf i j⟩`. -/
theorem exists_grouped_dualEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hA : A.IsHermitian) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (lam_st : Fin r → ℝ) (lam_inf : (i : Fin r) → Fin (k i) → ℝ)
      (e : (Σ i : Fin r, Fin (k i)) ≃ Fin n) (U : Matrix (Fin n) (Fin n) ℂ[ε]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε]) ∧
      (∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e p < e q) ∧
      (∀ i, 0 < k i) ∧ ∑ i, k i = n ∧ StrictAnti lam_st ∧ (∀ i, Antitone (lam_inf i)) ∧
      (∀ i, (A.map fst).charpoly.rootMultiplicity (lam_st i : ℂ) = k i) ∧
      (∀ i j, dualEigenvalues hA (e ⟨i, j⟩) = ⟨lam_st i, lam_inf i j⟩) ∧
      Uᴴ * A * U = diagonal (ofReal ∘ dualEigenvalues hA) ∧
      ∀ i j, IsDualEigenpair A (ofReal ⟨lam_st i, lam_inf i j⟩)
        (fun row ↦ U row (e ⟨i, j⟩)) := by
  classical
  obtain ⟨U, hU, hdiag, heig⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
  let d : Fin n → ℝ := fun p ↦ (dualEigenvalues hA p).fst
  have hd_anti : Antitone d := fun _ _ hpq ↦ fst_mono (antitone_dualEigenvalues hA hpq)
  let valsOd : Finset ℝᵒᵈ :=
    (Finset.image d Finset.univ).map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  let r : ℕ := valsOd.card
  let isoOd : Fin r ≃o valsOd := valsOd.orderIsoOfFin rfl
  let lam_st : Fin r → ℝ := fun i ↦ OrderDual.ofDual (isoOd i).1
  have hlam_anti : StrictAnti lam_st := fun _ _ hlt ↦ isoOd.strictMono hlt
  let k : Fin r → ℕ := fun i ↦ (fiberFinset d (lam_st i)).card
  have hk_pos : ∀ i : Fin r, 0 < k i := fun i ↦ by
    have hmem : lam_st i ∈ Finset.image d Finset.univ := by simpa [valsOd, lam_st] using (isoOd i).2
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let toFin : (Σ i : Fin r, Fin (k i)) → Fin n := fun p ↦ (fiberOrderIso d (lam_st p.1) p.2).1
  have hdp_mem : ∀ p : Fin n, OrderDual.toDual (d p) ∈ valsOd := fun p ↦
    Finset.mem_map.mpr ⟨d p, Finset.mem_image_of_mem d (Finset.mem_univ p), rfl⟩
  let invIdx : Fin n → Fin r := fun p ↦ isoOd.symm ⟨OrderDual.toDual (d p), hdp_mem p⟩
  have hlam_invIdx : ∀ p : Fin n, lam_st (invIdx p) = d p := fun p ↦ by
    change OrderDual.ofDual (isoOd (isoOd.symm ⟨OrderDual.toDual (d p), hdp_mem p⟩)).1 = d p
    rw [isoOd.apply_symm_apply]; rfl
  let mkFrom (i' : Fin r) (p : Fin n) (hp : lam_st i' = d p) : Σ i : Fin r, Fin (k i) :=
    ⟨i', (fiberOrderIso d (lam_st i')).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.symm⟩⟩⟩
  let fromFin : Fin n → Σ i : Fin r, Fin (k i) := fun p ↦ mkFrom (invIdx p) p (hlam_invIdx p)
  have hmkFrom : ∀ (i i' : Fin r) (j : Fin (k i)) (hi' : i' = i)
      (hp : lam_st i' = d (toFin ⟨i, j⟩)), mkFrom i' (toFin ⟨i, j⟩) hp = ⟨i, j⟩ := by
    intro i i' j hi' hp; subst i'; dsimp only [mkFrom, toFin]; congr 1
    apply (fiberOrderIso d (lam_st i)).injective; ext; simp
  let e : (Σ i : Fin r, Fin (k i)) ≃ Fin n :=
    { toFun := toFin, invFun := fromFin
      left_inv := fun ⟨i, j⟩ ↦ hmkFrom i (invIdx (toFin ⟨i, j⟩)) j
        (hlam_anti.injective ((hlam_invIdx _).trans
          (Finset.mem_filter.mp (fiberOrderIso d (lam_st i) j).2).2)) (hlam_invIdx _)
      right_inv := fun p ↦ by simp [toFin, fromFin, mkFrom] }
  have he_card : ∑ i : Fin r, k i = n := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr e
  have he_lex : ∀ p q : Σ i : Fin r, Fin (k i),
      Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e p < e q := by
    have hfwd : ∀ p q : Σ i : Fin r, Fin (k i),
        Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q → e p < e q := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hlex
      rcases Sigma.lex_iff.mp hlex with hi | ⟨heq, hj⟩
      · dsimp only at hi
        have hd₁ : d (e ⟨i₁, j₁⟩) = lam_st i₁ :=
          (Finset.mem_filter.mp (fiberOrderIso d (lam_st i₁) j₁).2).2
        have hd₂ : d (e ⟨i₂, j₂⟩) = lam_st i₂ :=
          (Finset.mem_filter.mp (fiberOrderIso d (lam_st i₂) j₂).2).2
        by_contra hnot; push Not at hnot
        have hle := hd_anti hnot
        rw [hd₁, hd₂] at hle
        exact not_lt_of_ge hle (hlam_anti hi)
      · dsimp only at heq hj; subst i₂; exact (fiberOrderIso d (lam_st i₁)).strictMono hj
    intro p q; refine ⟨hfwd p q, fun hlt ↦ ?_⟩
    rcases trichotomous_of (Sigma.Lex (· < ·) (fun _ ↦ (· < ·))) p q with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hfwd q p h) (not_lt.mpr hlt.le)
  let lam_inf : (i : Fin r) → Fin (k i) → ℝ := fun i j ↦ (dualEigenvalues hA (e ⟨i, j⟩)).snd
  have hμ_eq : ∀ i j, dualEigenvalues hA (e ⟨i, j⟩) = ⟨lam_st i, lam_inf i j⟩ := fun i j ↦
    TrivSqZeroExt.ext (Finset.mem_filter.mp (fiberOrderIso d (lam_st i) j).2).2 rfl
  have hinf_anti : ∀ i : Fin r, Antitone (lam_inf i) := fun i j₁ j₂ hj ↦ by
    have he_le : e ⟨i, j₁⟩ ≤ e ⟨i, j₂⟩ :=
      hj.lt_or_eq.elim (fun hlt ↦ ((he_lex _ _).mp (Sigma.Lex.right _ _ hlt)).le) (· ▸ le_rfl)
    have hle := (le_iff _ _).mp (antitone_dualEigenvalues hA he_le)
    rw [congrArg fst (hμ_eq i j₁), congrArg fst (hμ_eq i j₂)] at hle
    exact (hle.resolve_left (lt_irrefl _)).2
  have hmult : ∀ i : Fin r, (A.map fst).charpoly.rootMultiplicity (lam_st i : ℂ) = k i := fun i ↦ by
    have hcp : (A.map fst).charpoly =
        ∏ p : Fin n, (Polynomial.X - Polynomial.C ((d p : ℝ) : ℂ)) := by
      rw [charpoly_eq_prod_sortedEigenvalues (isHermitian_map_fst hA)]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [← fst_dualEigenvalues_eq hA p]
    rw [← Polynomial.count_roots, hcp, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.count_bind, Multiset.count_singleton]
      have hsum : (Finset.univ.val.map
          fun a : Fin n ↦ if (lam_st i : ℂ) = (d a : ℂ) then 1 else 0).sum =
          ∑ a : Fin n, if d a = lam_st i then 1 else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by simp [Complex.ofReal_inj, eq_comm]
      rw [hsum, Finset.sum_boole]; rfl
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  refine ⟨r, k, lam_st, lam_inf, e, U, hU, he_lex, hk_pos, he_card, hlam_anti, hinf_anti,
    hmult, hμ_eq, hdiag, fun i j ↦ ?_⟩
  rw [← hμ_eq i j]; exact heig (e ⟨i, j⟩)

/-- **Uniqueness of the multiplicity-grouped dual spectral form**: any two multiplicity-grouped
unitary diagonalizations of a Hermitian matrix `A : Matrix (Fin n) (Fin n) ℂ[ε]` produce the same
diagonal matrix `diagonal (ofReal ∘ dualEigenvalues hA)` and agree in block count `r`, standard
eigenvalues `lam_st`, multiplicities `k`, infinitesimal eigenvalues `lam_inf`, and lexicographic
index bijection `e`. -/
theorem grouped_dualEigenvalues_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hA : A.IsHermitian) {r₁ r₂ : ℕ} {k₁ : Fin r₁ → ℕ} {k₂ : Fin r₂ → ℕ}
    {lam_st₁ : Fin r₁ → ℝ} {lam_st₂ : Fin r₂ → ℝ}
    {lam_inf₁ : (i : Fin r₁) → Fin (k₁ i) → ℝ} {lam_inf₂ : (i : Fin r₂) → Fin (k₂ i) → ℝ}
    {e₁ : (Σ i : Fin r₁, Fin (k₁ i)) ≃ Fin n} {e₂ : (Σ i : Fin r₂, Fin (k₂ i)) ≃ Fin n}
    {U₁ U₂ : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε]))
    (he₁ : ∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e₁ p < e₁ q)
    (he₂ : ∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e₂ p < e₂ q)
    (hk₁ : ∀ i, 0 < k₁ i) (hk₂ : ∀ i, 0 < k₂ i)
    (hst₁ : StrictAnti lam_st₁) (hst₂ : StrictAnti lam_st₂)
    (hinf₁ : ∀ i, Antitone (lam_inf₁ i)) (hinf₂ : ∀ i, Antitone (lam_inf₂ i))
    (hdiag₁ : U₁ᴴ * A * U₁ = diagonal fun col ↦
      ofReal ⟨lam_st₁ (e₁.symm col).1, lam_inf₁ (e₁.symm col).1 (e₁.symm col).2⟩)
    (hdiag₂ : U₂ᴴ * A * U₂ = diagonal fun col ↦
      ofReal ⟨lam_st₂ (e₂.symm col).1, lam_inf₂ (e₂.symm col).1 (e₂.symm col).2⟩) :
    (fun col ↦ (⟨lam_st₁ (e₁.symm col).1, lam_inf₁ (e₁.symm col).1 (e₁.symm col).2⟩ : ℝ[ε])) =
        dualEigenvalues hA ∧
      (fun col ↦ (⟨lam_st₂ (e₂.symm col).1, lam_inf₂ (e₂.symm col).1 (e₂.symm col).2⟩ : ℝ[ε])) =
        dualEigenvalues hA ∧
      r₁ = r₂ ∧
      (∀ (i₁ : Fin r₁) (i₂ : Fin r₂), (i₁ : ℕ) = (i₂ : ℕ) →
        lam_st₁ i₁ = lam_st₂ i₂ ∧ k₁ i₁ = k₂ i₂ ∧
          ∀ (j₁ : Fin (k₁ i₁)) (j₂ : Fin (k₂ i₂)), (j₁ : ℕ) = (j₂ : ℕ) →
            lam_inf₁ i₁ j₁ = lam_inf₂ i₂ j₂ ∧ e₁ ⟨i₁, j₁⟩ = e₂ ⟨i₂, j₂⟩) := by
  classical
  let μ₁ : Fin n → ℝ[ε] :=
    fun col ↦ ⟨lam_st₁ (e₁.symm col).1, lam_inf₁ (e₁.symm col).1 (e₁.symm col).2⟩
  let μ₂ : Fin n → ℝ[ε] :=
    fun col ↦ ⟨lam_st₂ (e₂.symm col).1, lam_inf₂ (e₂.symm col).1 (e₂.symm col).2⟩
  have hanti_of : ∀ {r : ℕ} {k : Fin r → ℕ} {lst : Fin r → ℝ}
      {linf : (i : Fin r) → Fin (k i) → ℝ} {e : (Σ i : Fin r, Fin (k i)) ≃ Fin n}
      (μ : Fin n → ℝ[ε]),
      (∀ col, μ col = ⟨lst (e.symm col).1, linf (e.symm col).1 (e.symm col).2⟩) →
      (∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e p < e q) →
      StrictAnti lst → (∀ i, Antitone (linf i)) → Antitone μ := by
    intro r k lst linf e μ hμ_def he hst hinf p q hpq
    rcases hpq.lt_or_eq with hlt | rfl
    · rcases hp : e.symm p with ⟨i₁, j₁⟩
      rcases hq : e.symm q with ⟨i₂, j₂⟩
      have hlex : Sigma.Lex (α := fun i ↦ Fin (k i)) (· < ·) (fun _ ↦ (· < ·))
          ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ := by rw [← hp, ← hq, he]; simpa using hlt
      have hfp : (μ p).fst = lst i₁ := by rw [hμ_def p, hp]; rfl
      have hsp : (μ p).snd = linf i₁ j₁ := by rw [hμ_def p, hp]; rfl
      have hfq : (μ q).fst = lst i₂ := by rw [hμ_def q, hq]; rfl
      have hsq : (μ q).snd = linf i₂ j₂ := by rw [hμ_def q, hq]; rfl
      rw [le_iff, hfp, hsp, hfq, hsq]
      rcases Sigma.lex_iff.mp hlex with hi | ⟨heq, hj⟩
      · exact Or.inl (hst hi)
      · dsimp only at heq hj; subst heq; exact Or.inr ⟨rfl, hinf _ hj.le⟩
    · exact le_rfl
  have hμ₁_eq : μ₁ = dualEigenvalues hA :=
    dualEigenvalues_eq_of_unitary_diagonal hA
      (hanti_of μ₁ (fun _ ↦ rfl) he₁ hst₁ hinf₁) hU₁ hdiag₁
  have hμ₂_eq : μ₂ = dualEigenvalues hA :=
    dualEigenvalues_eq_of_unitary_diagonal hA
      (hanti_of μ₂ (fun _ ↦ rfl) he₂ hst₂ hinf₂) hU₂ hdiag₂
  have hrange_of : ∀ {r : ℕ} {k : Fin r → ℕ} {lst : Fin r → ℝ}
      {e : (Σ i : Fin r, Fin (k i)) ≃ Fin n} (μ : Fin n → ℝ[ε]),
      (∀ col, (μ col).fst = lst (e.symm col).1) → (∀ i, 0 < k i) → StrictAnti lst →
      μ = dualEigenvalues hA →
      Set.range lst = Set.range (fst ∘ dualEigenvalues hA) ∧ (Set.range lst).ncard = r := by
    intro r k lst e μ hfst hk hst hμ
    refine ⟨?_, by rw [← Set.image_univ, Set.ncard_image_of_injective _ hst.injective,
      Set.ncard_univ, Nat.card_fin]⟩
    ext c; simp only [Set.mem_range, Function.comp_apply, ← hμ]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e ⟨i, ⟨0, hk i⟩⟩, by rw [hfst, e.symm_apply_apply, hi]⟩,
      fun ⟨p, hp⟩ ↦ ⟨(e.symm p).1, (hfst p).symm.trans hp⟩⟩
  obtain ⟨hr₁, hc₁⟩ := hrange_of μ₁ (fun _ ↦ rfl) hk₁ hst₁ hμ₁_eq
  obtain ⟨hr₂, hc₂⟩ := hrange_of μ₂ (fun _ ↦ rfl) hk₂ hst₂ hμ₂_eq
  have hrange : Set.range lam_st₁ = Set.range lam_st₂ := hr₁.trans hr₂.symm
  have hr_eq : r₁ = r₂ := by rw [← hc₁, hrange, hc₂]
  subst hr_eq
  have hlam_st_eq : lam_st₁ = lam_st₂ := by
    have hsm₁ : StrictMono (OrderDual.toDual ∘ lam_st₁) := fun _ _ h ↦ hst₁ h
    have hsm₂ : StrictMono (OrderDual.toDual ∘ lam_st₂) := fun _ _ h ↦ hst₂ h
    have hod_eq : OrderDual.toDual ∘ lam_st₁ = OrderDual.toDual ∘ lam_st₂ := by
      rw [← hsm₁.range_inj_of_wellFoundedLT hsm₂]; simp [Set.range_comp, hrange]
    exact funext fun i ↦ congrArg OrderDual.ofDual (congrFun hod_eq i)
  subst hlam_st_eq
  have hcard_block : ∀ {k : Fin r₁ → ℕ} {linf : (i : Fin r₁) → Fin (k i) → ℝ}
      {e : (Σ i : Fin r₁, Fin (k i)) ≃ Fin n},
      (fun col ↦ (⟨lam_st₁ (e.symm col).1, linf (e.symm col).1 (e.symm col).2⟩ : ℝ[ε])) =
        dualEigenvalues hA →
      ∀ i : Fin r₁,
        k i = Fintype.card {p : Fin n // (dualEigenvalues hA p).fst = lam_st₁ i} := by
    intro k linf e hμ i; rw [← Fintype.card_fin (k i)]
    refine Fintype.card_of_bijective (f := fun j : Fin (k i) ↦
      ⟨e ⟨i, j⟩, by simp [← hμ]⟩) ⟨fun j₁ j₂ h ↦ ?_, ?_⟩
    · exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective (Subtype.ext_iff.mp h))).2
    · rintro ⟨p, hp⟩
      rcases hp' : e.symm p with ⟨i', j'⟩
      have hii : i' = i := hst₁.injective (by simpa [hp', hp] using congrArg fst (congrFun hμ p))
      subst hii; exact ⟨j', Subtype.ext (by simpa using congrArg e hp'.symm)⟩
  have hk_eq : k₁ = k₂ := funext fun i ↦ (hcard_block hμ₁_eq i).trans (hcard_block hμ₂_eq i).symm
  subst hk_eq
  have he_eq : e₁ = e₂ := by
    let φ : Fin n ≃ Fin n := e₂.symm.trans e₁
    have hφ_mono : StrictMono φ := fun p q hpq ↦
      (he₁ _ _).mp ((he₂ _ _).mpr (by simpa using hpq))
    let oiso : Fin n ≃o Fin n :=
      ⟨φ, ⟨fun h ↦ hφ_mono.le_iff_le.mp h, fun h ↦ hφ_mono.monotone h⟩⟩
    have hoiso : oiso = OrderIso.refl (Fin n) := Subsingleton.elim _ _
    refine Equiv.ext fun x ↦ ?_
    simpa [oiso, φ] using congrArg (fun f : Fin n ≃o Fin n ↦ f (e₂ x)) hoiso
  subst he_eq
  refine ⟨hμ₁_eq, hμ₂_eq, rfl, fun i₁ i₂ hi ↦ ?_⟩
  have hii : i₁ = i₂ := Fin.ext hi; subst hii
  refine ⟨rfl, rfl, fun j₁ j₂ hj ↦ ?_⟩
  have hjj : j₁ = j₂ := Fin.ext hj; subst hjj
  have hval : μ₁ (e₁ ⟨i₁, j₁⟩) = μ₂ (e₁ ⟨i₁, j₁⟩) := by rw [hμ₁_eq, hμ₂_eq]
  dsimp only [μ₁, μ₂] at hval; rw [e₁.symm_apply_apply] at hval
  exact ⟨congrArg snd hval, rfl⟩

end SpectralDecomposition

/-! ### 5. Complete Hermitian spectrum, definiteness characterizations, and Gram matrices -/

section SpectrumAndDefiniteness

private lemma isAppreciableVec_conjTranspose_mulVec {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε])) {x : Fin n → ℂ[ε]}
    (hx : IsAppreciableVec x) : IsAppreciableVec (Uᴴ *ᵥ x) := by
  obtain ⟨_, hU₂⟩ := mem_unitary_iff_conjTranspose.mp hU
  by_contra hnot
  rw [not_isAppreciableVec_iff_isInfinitesimalVec, isInfinitesimalVec_iff_fst_eq_zero] at hnot
  have hUy : U *ᵥ (Uᴴ *ᵥ x) = x := by rw [mulVec_mulVec, hU₂, one_mulVec]
  have hx0 : (fun i ↦ (x i).fst) = 0 := funext fun i ↦ by
    rw [← hUy, fst_mulVec_apply, hnot, mulVec_zero, Pi.zero_apply]
  exact ((isAppreciableVec_iff_fst_ne_zero x).mp hx) hx0

/-- **Exact spectrum characterization of Hermitian dual complex matrices**: a dual complex scalar
`lam : ℂ[ε]` is an eigenvalue of `A : Matrix (Fin n) (Fin n) ℂ[ε]` if and only if
`lam = ofReal (dualEigenvalues hA j)` for some `j : Fin n`. -/
theorem isDualEigenvalue_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hA : A.IsHermitian) (lam : ℂ[ε]) :
    IsDualEigenvalue A lam ↔ ∃ j : Fin n, lam = ofReal (dualEigenvalues hA j) := by
  obtain ⟨U, hU, hdiag, heig⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
  refine ⟨?_, fun ⟨j, hj⟩ ↦ hj ▸ ⟨fun i ↦ U i j, heig j⟩⟩
  rintro ⟨x, hx_app, hx_eq⟩
  obtain ⟨_, hU₂⟩ := mem_unitary_iff_conjTranspose.mp hU
  set y : Fin n → ℂ[ε] := Uᴴ *ᵥ x
  have hUy : U *ᵥ y = x := by rw [mulVec_mulVec, hU₂, one_mulVec]
  have hdiag_y : diagonal (ofReal ∘ dualEigenvalues hA) *ᵥ y = lam • y := by
    calc diagonal (ofReal ∘ dualEigenvalues hA) *ᵥ y
        = (Uᴴ * A * U) *ᵥ y := by rw [hdiag]
      _ = Uᴴ *ᵥ (A *ᵥ (U *ᵥ y)) := by simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = lam • y := by rw [hUy, hx_eq, mulVec_smul]
  obtain ⟨j, hj⟩ := (isAppreciableVec_def y).mp
    (isAppreciableVec_conjTranspose_mulVec hU hx_app)
  have hj_reg : y j ∈ (ℂ[ε])⁰ :=
    DualNumber.mem_nonZeroDivisors_iff.mpr ((isAppreciable_iff (y j)).mp hj)
  have hmul_j := congrFun hdiag_y j
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hmul_j
  have hsub : (lam - ofReal (dualEigenvalues hA j)) * y j = 0 := by
    linear_combination -hmul_j
  exact ⟨j, sub_eq_zero.mp ((_root_.mem_nonZeroDivisors_iff.mp hj_reg).2 _ hsub)⟩

/-- A Hermitian dual complex matrix `A : Matrix (Fin n) (Fin n) ℂ[ε]` has finitely many eigenvalues,
at most `n` distinct eigenvalues, and every eigenvalue lies in `Set.range ofReal`. -/
theorem finite_and_ncard_isDualEigenvalue_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ[ε]} (hA : A.IsHermitian) :
    {lam : ℂ[ε] | IsDualEigenvalue A lam}.Finite ∧
      Set.ncard {lam : ℂ[ε] | IsDualEigenvalue A lam} ≤ n ∧
      {lam : ℂ[ε] | IsDualEigenvalue A lam} ⊆ Set.range ofReal := by
  have hset : {lam : ℂ[ε] | IsDualEigenvalue A lam} =
      (ofReal ∘ dualEigenvalues hA) '' Set.univ := by
    ext lam; simp [isDualEigenvalue_iff hA, eq_comm]
  rw [hset]
  refine ⟨Set.toFinite _, ?_, fun _ ⟨j, _, h⟩ ↦ h ▸ ⟨dualEigenvalues hA j, rfl⟩⟩
  calc ((ofReal ∘ dualEigenvalues hA) '' Set.univ).ncard
      ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_image_le
    _ = n := by rw [Set.ncard_univ, Nat.card_fin]

/-- Every Hermitian matrix `A : Matrix (Fin n) (Fin n) ℂ[ε]` has `n` real-dual eigenvalues (counted
with multiplicity in `dualEigenvalues hA`) and admits an orthonormal dual basis of `n` associated
eigenvectors. -/
theorem exists_orthonormalDualBasis_dualEigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ[ε]} (hA : A.IsHermitian) :
    (List.ofFn (dualEigenvalues hA) : Multiset ℝ[ε]).card = n ∧
      ∃ v : Fin n → Fin n → ℂ[ε],
        IsOrthonormalDualBasis v ∧
          ∀ j : Fin n, IsDualEigenpair A (ofReal (dualEigenvalues hA j)) (v j) := by
  obtain ⟨U, hU, _, heig⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
  obtain ⟨hU₁, _⟩ := mem_unitary_iff_conjTranspose.mp hU
  refine ⟨by simp, ⟨fun j i ↦ U i j, ?_, heig⟩⟩
  rw [isOrthonormalDualBasis_iff]; intro i j
  simpa [Matrix.mul_apply, dotProduct, conjTranspose_apply, Matrix.one_apply] using
    congr_fun₂ hU₁ i j

private lemma dualQuadForm_eq_sum_dualEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hA : A.IsHermitian) {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ[ε]))
    (hdiag : Uᴴ * A * U = diagonal (ofReal ∘ dualEigenvalues hA))
    (x : Fin n → ℂ[ε]) :
    dualQuadForm A x =
      ∑ j : Fin n, dualEigenvalues hA j * dualAbs ((Uᴴ *ᵥ x) j) ^ 2 := by
  obtain ⟨_, hU₂⟩ := mem_unitary_iff_conjTranspose.mp hU
  set y : Fin n → ℂ[ε] := Uᴴ *ᵥ x
  have hA_eq : A = U * diagonal (ofReal ∘ dualEigenvalues hA) * Uᴴ := by
    rw [← hdiag]; simp only [Matrix.mul_assoc]; rw [hU₂, Matrix.mul_one, ← Matrix.mul_assoc, hU₂,
      Matrix.one_mul]
  apply ofReal_injective; rw [ofReal_dualQuadForm hA, map_sum]
  calc star x ⬝ᵥ (A *ᵥ x)
      = (star x ᵥ* U) ⬝ᵥ (diagonal (ofReal ∘ dualEigenvalues hA) *ᵥ y) := by
          conv_lhs => rw [hA_eq]
          rw [← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_mulVec]
    _ = star y ⬝ᵥ (diagonal (ofReal ∘ dualEigenvalues hA) *ᵥ y) := by
          rw [show star y = star x ᵥ* U by
            rw [show y = Uᴴ *ᵥ x from rfl, star_mulVec, conjTranspose_conjTranspose]]
    _ = ∑ j : Fin n, ofReal (dualEigenvalues hA j * dualAbs (y j) ^ 2) := by
          rw [dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Pi.star_apply, mulVec_diagonal, Function.comp_apply, map_mul,
            ← star_mul_self_eq_ofReal_dualAbs_sq]; ring

/-- A Hermitian matrix `A : Matrix (Fin n) (Fin n) ℂ[ε]` is positive semidefinite if and only if all
of its dual eigenvalues `dualEigenvalues hA j` are nonnegative. -/
theorem isDualPosSemidef_iff_dualEigenvalues_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ[ε]} (hA : A.IsHermitian) :
    IsDualPosSemidef A ↔ ∀ j : Fin n, 0 ≤ dualEigenvalues hA j := by
  refine ⟨fun hPSD j ↦ ?_, fun hnn ↦ ?_⟩
  · obtain ⟨μ, hμ_nn, hμ_eq⟩ := hPSD.eigenvalue_nonneg ((isDualEigenvalue_iff hA _).mpr ⟨j, rfl⟩)
    rwa [← ofReal_injective hμ_eq]
  · obtain ⟨U, hU, hdiag, _⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
    refine ⟨hA, fun x ↦ ?_⟩
    rw [dualQuadForm_eq_sum_dualEigenvalues hA hU hdiag x]
    exact Finset.sum_nonneg fun j _ ↦ dualMul_nonneg (hnn j) (dualSq_nonneg _)

/-- A Hermitian matrix `A : Matrix (Fin n) (Fin n) ℂ[ε]` is positive definite if and only if all of
its dual eigenvalues `dualEigenvalues hA j` are strictly positive and appreciable. -/
theorem isDualPosDef_iff_dualEigenvalues_pos_appreciable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ[ε]} (hA : A.IsHermitian) :
    IsDualPosDef A ↔
      ∀ j : Fin n, 0 < dualEigenvalues hA j ∧ IsAppreciable (dualEigenvalues hA j) := by
  refine ⟨fun hPD j ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨μ, hμ_pos, hμ_app, hμ_eq⟩ :=
      hPD.eigenvalue_pos_appreciable ((isDualEigenvalue_iff hA _).mpr ⟨j, rfl⟩)
    have h := ofReal_injective hμ_eq
    exact ⟨h ▸ hμ_pos, h ▸ hμ_app⟩
  · obtain ⟨U, hU, hdiag, _⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
    refine ⟨hA, fun x hx_app ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := (isAppreciableVec_def (Uᴴ *ᵥ x)).mp
      (isAppreciableVec_conjTranspose_mulVec hU hx_app)
    rw [isAppreciable_iff] at hj₀
    have hfst_pos : 0 < (dualQuadForm A x).fst := by
      rw [dualQuadForm_eq_sum_dualEigenvalues hA hU hdiag x, TrivSqZeroExt.fst_sum]
      refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · rw [fst_mul, fst_pow, fst_dualAbs]
        exact _root_.mul_nonneg (fst_nonneg_of_nonneg (hpos j).1.le) (sq_nonneg _)
      · rw [fst_mul, fst_pow, fst_dualAbs]
        have hμ_fst : 0 < (dualEigenvalues hA j₀).fst :=
          lt_of_le_of_ne (fst_nonneg_of_nonneg (hpos j₀).1.le)
            (Ne.symm ((isAppreciable_iff _).mp (hpos j₀).2))
        exact _root_.mul_pos hμ_fst (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
    exact ⟨(lt_iff 0 _).mpr (Or.inl hfst_pos), (isAppreciable_iff _).mpr hfst_pos.ne'⟩

/-- The quadratic form of a dual complex Gram matrix `Bᴴ * B` equals `dualVecNorm (B *ᵥ x) ^ 2`. -/
theorem dualQuadForm_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ[ε]) (x : n → ℂ[ε]) :
    dualQuadForm (Bᴴ * B) x = dualVecNorm (B *ᵥ x) ^ 2 := by
  apply ofReal_injective
  rw [ofReal_dualQuadForm (isHermitian_conjTranspose_mul_self B),
    ofReal_dualVecNorm_sq, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]
/-- For every rectangular dual complex matrix `B : Matrix m n ℂ[ε]`, the Gram matrix `Bᴴ * B` is
dual positive semidefinite. -/
theorem isDualPosSemidef_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ[ε]) : IsDualPosSemidef (Bᴴ * B) :=
  ⟨isHermitian_conjTranspose_mul_self B, fun x ↦ by
    rw [dualQuadForm_conjTranspose_mul_self]; exact dualSq_nonneg _⟩
end SpectrumAndDefiniteness
/-! ### 6. Intended-domain benchmark witness -/
section BenchmarkWitness
/-- Concrete non-diagonal `Fin 3` Hermitian dual complex matrix witness with a repeated standard
eigenvalue (`2` of multiplicity `2` with distinct infinitesimal eigenvalues `3` and `-1`, plus `1`
with infinitesimal eigenvalue `5`), certifying simultaneously `IsHermitian`, non-diagonality,
`IsDualPosDef` (despite the negative infinitesimal part `-1` on `2 - ε`), and the exact sorted
spectrum `![⟨2, 3⟩, ⟨2, -1⟩, ⟨1, 5⟩]`. -/
theorem exists_fin_three_hermitian_dualEigenvalues_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ[ε]) (hA : A.IsHermitian),
      A 0 2 ≠ 0 ∧ IsDualPosDef A ∧ dualEigenvalues hA = ![⟨2, 3⟩, ⟨2, -1⟩, ⟨1, 5⟩] := by
  let μ : Fin 3 → ℝ[ε] := ![inl 2 + inr 3, inl 2 + inr (-1), inl 1 + inr 5]
  have hμ_mk : μ = ![⟨2, 3⟩, ⟨2, -1⟩, ⟨1, 5⟩] := by funext i; fin_cases i <;> ext <;> simp [μ]
  let D : Matrix (Fin 3) (Fin 3) ℂ[ε] := diagonal (ofReal ∘ μ)
  let K : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, 0, Complex.I], ![0, 0, 0], ![Complex.I, 0, 0]]
  have hK_skew : K ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, conjTranspose_apply]
  let U : Matrix (Fin 3) (Fin 3) ℂ[ε] := 1 + K.map inr
  have hU_unit : U ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ[ε]) := by
    rw [mem_unitary_dualNumber_iff_exists_skewAdjoint]; refine ⟨1, one_mem _, K, hK_skew, ?_⟩
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ).map (inl : ℂ → ℂ[ε]) = 1 := by
      ext i j : 2 <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1, Matrix.mul_one]
  let A : Matrix (Fin 3) (Fin 3) ℂ[ε] := U * D * Uᴴ
  have hD_herm : D.IsHermitian := by
    ext i j : 2 <;> by_cases h : i = j <;> simp [D, conjTranspose_apply, h, eq_comm]
  have hA_herm : A.IsHermitian := IsUnitarySimilar.isHermitian (R := ℂ[ε])
    ((isUnitarySimilar_def (R := ℂ[ε]) D A).mpr ⟨U, hU_unit, rfl⟩) hD_herm
  obtain ⟨hU₁, _⟩ := mem_unitary_iff_conjTranspose.mp hU_unit
  have hdiag : Uᴴ * A * U = D := by
    dsimp only [A]
    calc Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hU₁, Matrix.one_mul, Matrix.mul_one]
  have heigs : dualEigenvalues hA_herm = μ := by
    refine (dualEigenvalues_eq_of_unitary_diagonal hA_herm (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [μ, le_iff] at hij ⊢; norm_num)
      hU_unit hdiag).symm
  have hA_pd : IsDualPosDef A := by
    rw [isDualPosDef_iff_dualEigenvalues_pos_appreciable hA_herm, heigs]
    intro j; fin_cases j <;> simp [μ, lt_iff]
  have hA02 : A 0 2 ≠ 0 := fun h0 ↦ by
    have hsnd := congrArg (Complex.im ∘ snd) h0
    simp [A, U, D, K, μ, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply] at hsnd
    norm_num at hsnd
  exact ⟨A, hA_herm, hA02, hA_pd, heigs.trans hμ_mk⟩
end BenchmarkWitness
end Papers.arxiv_2201_12781
