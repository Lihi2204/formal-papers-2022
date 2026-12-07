module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabet Edvardsson, J Lukas K König,
   Marcus Stålhammar, "Biorthogonal Renormalization", arXiv:2212.06004 (v2),
   https://arxiv.org/abs/2212.06004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06004.Defs
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Hatano–Nelson Model and Exact Spectral Theorem (`arXiv:2212.06004v2`)

Formalization of the open-boundary Hatano–Nelson model (`\label{eq:hatano_nelson}`, Figure 1)
and its exact general-`N` spectral decomposition from Section 2.2 of *Biorthogonal
Renormalization* (`arXiv:2212.06004v2`):

* The `N × N` non-Hermitian tight-binding matrix `hatanoNelsonMatrix` and continuous linear
  operator `hatanoNelsonOp` on `EuclideanSpace ℂ (Fin N)` (`\label{eq:hatano_nelson}`, Fig. 1),
  adjoint relation `H(γ)† = H(-γ*)`, and Hermiticity characterization `γ.re = 0` (`γ = 0` for
  real `γ`, `N ≥ 2`).
* Exact general-`N` spectral theorem for `|γ| < 1`: eigenvalues `2 √(1 - γ²) cos((m+1)π/(N+1))`,
  right and left eigenvectors `hnRightVec` and `hnLeftVec`, biorthogonal spanning pair
  `isBiorthogonalPair_hn`, strict positivity `isStrictlyPositive_basisIndepMetric_hn`, and
  `G`-self-adjointness `isMetricSelfAdjoint_hatanoNelsonOp`.

## Source correspondence

Cites `main-IOP.tex` (`arXiv:2212.06004v2`):
* `\label{sec:compham}` (L208–226, Fig. 1): Sections 1–2.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

/-! ### Section 1: Hatano–Nelson Matrix and Operator (`\label{eq:hatano_nelson}`, Fig. 1) -/

section HatanoNelsonOp

/-- The `N × N` open-boundary Hatano–Nelson matrix (`\label{eq:hatano_nelson}`, Fig. 1) with
zero diagonal, superdiagonal `1 + γ` at `(i, i + 1)`, and subdiagonal `1 - γ` at `(i + 1, i)`.
-/
def hatanoNelsonMatrix (N : ℕ) (γ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.tridiagonalMatrix (fun _ ↦ 1 - γ) 0 (fun _ ↦ 1 + γ) N

/-- Definitional equation for `hatanoNelsonMatrix`. -/
theorem hatanoNelsonMatrix_def (N : ℕ) (γ : ℂ) :
    hatanoNelsonMatrix N γ = Matrix.tridiagonalMatrix (fun _ ↦ 1 - γ) 0 (fun _ ↦ 1 + γ) N := by
  rw [hatanoNelsonMatrix]

/-- Entrywise evaluation of `hatanoNelsonMatrix`. -/
@[simp, grind =]
theorem hatanoNelsonMatrix_apply (N : ℕ) (γ : ℂ) (i j : Fin N) :
    hatanoNelsonMatrix N γ i j =
      if (i : ℕ) = j then 0
      else if (i : ℕ) + 1 = j then 1 + γ
      else if (i : ℕ) = (j : ℕ) + 1 then 1 - γ
      else 0 := by
  rw [hatanoNelsonMatrix_def, Matrix.tridiagonalMatrix_apply]; rfl

/-- Diagonal entries of `hatanoNelsonMatrix` are zero. -/
theorem hatanoNelsonMatrix_diag (N : ℕ) (γ : ℂ) (i : Fin N) :
    hatanoNelsonMatrix N γ i i = 0 := by simp

/-- Superdiagonal hopping amplitude `(i, i + 1)` equals `1 + γ` (Fig. 1). -/
theorem hatanoNelsonMatrix_superdiag {N : ℕ} (γ : ℂ) {i j : Fin N}
    (hij : (i : ℕ) + 1 = j) : hatanoNelsonMatrix N γ i j = 1 + γ := by
  rw [hatanoNelsonMatrix_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Subdiagonal hopping amplitude `(j + 1, j)` equals `1 - γ` (Fig. 1). -/
theorem hatanoNelsonMatrix_subdiag {N : ℕ} (γ : ℂ) {i j : Fin N}
    (hij : (i : ℕ) = (j : ℕ) + 1) : hatanoNelsonMatrix N γ i j = 1 - γ := by
  rw [hatanoNelsonMatrix_apply]; split_ifs <;> first | rfl | (exfalso; omega)

/-- Conjugate transpose of `hatanoNelsonMatrix N γ` equals `hatanoNelsonMatrix N (-star γ)`. -/
@[simp]
theorem hatanoNelsonMatrix_conjTranspose (N : ℕ) (γ : ℂ) :
    (hatanoNelsonMatrix N γ).conjTranspose = hatanoNelsonMatrix N (-star γ) := by
  ext i j
  rw [Matrix.conjTranspose_apply, hatanoNelsonMatrix_apply, hatanoNelsonMatrix_apply]
  split_ifs <;> first | (exfalso; omega) | simp [sub_eq_add_neg]

/-- For real `γ : ℝ`, `(hatanoNelsonMatrix N γ).conjTranspose = hatanoNelsonMatrix N (-γ)`. -/
theorem hatanoNelsonMatrix_conjTranspose_real (N : ℕ) (γ : ℝ) :
    (hatanoNelsonMatrix N (γ : ℂ)).conjTranspose = hatanoNelsonMatrix N ((-γ : ℝ) : ℂ) := by
  rw [hatanoNelsonMatrix_conjTranspose, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg]

/-- The open-boundary Hatano–Nelson Hamiltonian on `EuclideanSpace ℂ (Fin N)` as a continuous
linear operator. -/
noncomputable def hatanoNelsonOp (N : ℕ) (γ : ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (Matrix.toEuclideanLin (hatanoNelsonMatrix N γ)).toContinuousLinearMap

/-- Definitional equation for `hatanoNelsonOp`. -/
theorem hatanoNelsonOp_def (N : ℕ) (γ : ℂ) :
    hatanoNelsonOp N γ =
      (Matrix.toEuclideanLin (hatanoNelsonMatrix N γ)).toContinuousLinearMap := by
  rw [hatanoNelsonOp]

/-- Pointwise coordinate evaluation of `hatanoNelsonOp`. -/
@[simp, grind =]
theorem hatanoNelsonOp_apply (N : ℕ) (γ : ℂ) (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    hatanoNelsonOp N γ x i = ∑ j : Fin N, hatanoNelsonMatrix N γ i j * x j := by
  rw [hatanoNelsonOp_def, LinearMap.coe_toContinuousLinearMap']
  change (Matrix.toEuclideanLin (hatanoNelsonMatrix N γ) x) i = _
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Explicit two-neighbor tight-binding component formula for `hatanoNelsonOp` at site `i`. -/
theorem hatanoNelsonOp_component (N : ℕ) (γ : ℂ) (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    hatanoNelsonOp N γ x i =
      (if h₀ : 0 < (i : ℕ) then (1 - γ) * x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h₁ : (i : ℕ) + 1 < N then (1 + γ) * x ⟨(i : ℕ) + 1, h₁⟩ else 0) := by
  rw [hatanoNelsonOp_apply]
  have hterm : ∀ j : Fin N,
      hatanoNelsonMatrix N γ i j * x j =
        (if (j : ℕ) + 1 = (i : ℕ) then (1 - γ) * x j else 0) +
          (if (j : ℕ) = (i : ℕ) + 1 then (1 + γ) * x j else 0) := fun j ↦ by
    rw [hatanoNelsonMatrix_apply]; split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h₀
    · rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin N)]
      · simp [show ((i : ℕ) - 1 : ℕ) + 1 = (i : ℕ) by omega]
      · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext (by simp; omega))).elim
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by exfalso; omega
  · split_ifs with h₁
    · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h₁⟩ : Fin N)]
      · simp
      · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext (by simp; omega))).elim
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by exfalso; omega

/-- Hilbert-space adjoint of `hatanoNelsonOp N γ`: `(hatanoNelsonOp N γ).adjoint =
hatanoNelsonOp N (-star γ)`. -/
@[simp]
theorem hatanoNelsonOp_adjoint (N : ℕ) (γ : ℂ) :
    (hatanoNelsonOp N γ).adjoint = hatanoNelsonOp N (-star γ) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hatanoNelsonOp_def,
    LinearMap.coe_toContinuousLinearMap']
  have hlin : ⟪x, Matrix.toEuclideanLin (hatanoNelsonMatrix N γ) y⟫_ℂ =
      ⟪(Matrix.toEuclideanLin (hatanoNelsonMatrix N γ)).adjoint x, y⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left]
  rw [hlin, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hatanoNelsonMatrix_conjTranspose]
  rfl

/-- For real `γ : ℝ`, `(hatanoNelsonOp N γ).adjoint = hatanoNelsonOp N (-γ)`. -/
theorem hatanoNelsonOp_adjoint_real (N : ℕ) (γ : ℝ) :
    (hatanoNelsonOp N (γ : ℂ)).adjoint = hatanoNelsonOp N ((-γ : ℝ) : ℂ) := by
  rw [hatanoNelsonOp_adjoint, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg]

/-- For `N ≥ 2` and complex `γ`, `hatanoNelsonOp N γ` is self-adjoint iff `γ.re = 0`. -/
theorem isSelfAdjoint_hatanoNelsonOp_iff_re {N : ℕ} (hN : 2 ≤ N) (γ : ℂ) :
    IsSelfAdjoint (hatanoNelsonOp N γ) ↔ γ.re = 0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', hatanoNelsonOp_adjoint]
  refine ⟨fun h ↦ ?_, fun hre ↦ ?_⟩
  · have hpt := congrArg (fun T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) ↦
      T (EuclideanSpace.single ⟨1, by omega⟩ 1) ⟨0, by omega⟩) h
    simp only [hatanoNelsonOp_component] at hpt
    have h01 : (0 : ℕ) + 1 < N := by omega
    have hval1 : (EuclideanSpace.single (⟨1, by omega⟩ : Fin N) (1 : ℂ) :
        EuclideanSpace ℂ (Fin N)) ⟨(0 : ℕ) + 1, h01⟩ = 1 := by simp
    simp only [lt_self_iff_false, ↓reduceDIte, h01, hval1, mul_one, zero_add] at hpt
    have hconj : star γ = -γ := by linear_combination -hpt
    have him := congrArg Complex.re hconj
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at him; linarith
  · have hstar : -star γ = γ := by
      apply Complex.ext
      · rw [Complex.neg_re, Complex.star_def, Complex.conj_re]; linarith
      · rw [Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
    rw [hstar]

/-- For `N ≥ 2` and real `γ : ℝ`, `hatanoNelsonOp N γ` is self-adjoint iff `γ = 0` (Fig. 1). -/
theorem isSelfAdjoint_hatanoNelsonOp_iff {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) :
    IsSelfAdjoint (hatanoNelsonOp N (γ : ℂ)) ↔ γ = 0 := by
  rw [isSelfAdjoint_hatanoNelsonOp_iff_re hN, Complex.ofReal_re]

end HatanoNelsonOp

/-! ### Section 2: Exact General-`N` Spectral Theorem for `|γ| < 1` -/

section SpectralTheorem

/-- Standing-wave wavenumber angle `θ_m = (m + 1) π / (N + 1)` for `m : Fin N`. -/
noncomputable def hnAngle (N : ℕ) (m : Fin N) : ℝ :=
  ((m : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)

/-- Definitional equation for `hnAngle`. -/
theorem hnAngle_def (N : ℕ) (m : Fin N) :
    hnAngle N m = ((m : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) := by rw [hnAngle]

/-- Pointwise evaluation of `hnAngle`. -/
@[simp, grind =]
theorem hnAngle_apply (N : ℕ) (m : Fin N) :
    hnAngle N m = ((m : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) := by rw [hnAngle]

/-- Every wavenumber angle `hnAngle N m` lies strictly in `(0, π)`. -/
theorem hnAngle_mem_Ioo {N : ℕ} (m : Fin N) : hnAngle N m ∈ Set.Ioo 0 Real.pi := by
  rw [hnAngle_def, Set.mem_Ioo]
  have hm : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr m.isLt
  have hlt : (m : ℝ) + 1 < (N : ℝ) + 1 := by linarith
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hden, mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right hlt Real.pi_pos

/-- The wavenumber angles `m ↦ hnAngle N m` are strictly increasing on `Fin N`. -/
theorem hnAngle_strictMono (N : ℕ) : StrictMono (hnAngle N) := fun m₁ m₂ hm ↦ by
  rw [hnAngle_def, hnAngle_def]
  have hm' : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  have hlt : (m₁ : ℝ) + 1 < (m₂ : ℝ) + 1 := by linarith
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt Real.pi_pos) hden

/-- Exact `m`-th eigenvalue `E_m = 2 √(1 - γ²) cos θ_m` of `hatanoNelsonOp N γ` for `|γ| < 1`. -/
noncomputable def hnEigenvalue (N : ℕ) (γ : ℝ) (m : Fin N) : ℂ :=
  ((2 * Real.sqrt (1 - γ ^ 2) * Real.cos (hnAngle N m) : ℝ) : ℂ)

/-- Definitional equation for `hnEigenvalue`. -/
theorem hnEigenvalue_def (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnEigenvalue N γ m = ((2 * Real.sqrt (1 - γ ^ 2) * Real.cos (hnAngle N m) : ℝ) : ℂ) := by
  rw [hnEigenvalue]

/-- Symmetry `hnEigenvalue N (-γ) m = hnEigenvalue N γ m`. -/
@[simp]
theorem hnEigenvalue_neg (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnEigenvalue N (-γ) m = hnEigenvalue N γ m := by
  rw [hnEigenvalue_def, hnEigenvalue_def, neg_sq]

/-- Every eigenvalue `hnEigenvalue N γ m` is real (`im = 0`). -/
@[simp]
theorem hnEigenvalue_im (N : ℕ) (γ : ℝ) (m : Fin N) : (hnEigenvalue N γ m).im = 0 := by
  rw [hnEigenvalue_def, Complex.ofReal_im]

/-- All `N` eigenvalues `hnEigenvalue N γ` are pairwise distinct when `|γ| < 1`. -/
theorem hnEigenvalue_injective {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    Function.Injective (hnEigenvalue N γ) := by
  have hb := abs_lt.mp hγ
  have hrad : 0 < 2 * Real.sqrt (1 - γ ^ 2) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (by nlinarith))
  have hanti : StrictAnti (fun m : Fin N ↦ 2 * Real.sqrt (1 - γ ^ 2) * Real.cos (hnAngle N m)) :=
    fun m₁ m₂ hm ↦ mul_lt_mul_of_pos_left
      (Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self (hnAngle_mem_Ioo m₁))
        (Set.Ioo_subset_Icc_self (hnAngle_mem_Ioo m₂)) (hnAngle_strictMono N hm)) hrad
  intro m₁ m₂ heq; rw [hnEigenvalue_def, hnEigenvalue_def] at heq
  exact hanti.injective (Complex.ofReal_injective heq)

/-- Non-Hermitian skin-mode ratio `r(γ) = √((1 - γ) / (1 + γ))`. -/
noncomputable def hnRatio (γ : ℝ) : ℝ := Real.sqrt ((1 - γ) / (1 + γ))

/-- Definitional equation for `hnRatio`. -/
theorem hnRatio_def (γ : ℝ) : hnRatio γ = Real.sqrt ((1 - γ) / (1 + γ)) := by rw [hnRatio]

/-- Positivity of `hnRatio γ` for `|γ| < 1`. -/
theorem hnRatio_pos {γ : ℝ} (hγ : |γ| < 1) : 0 < hnRatio γ := by
  have hb := abs_lt.mp hγ
  rw [hnRatio_def]; exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Inversion under `γ ↦ -γ`: `hnRatio (-γ) = (hnRatio γ)⁻¹`. -/
theorem hnRatio_neg (γ : ℝ) : hnRatio (-γ) = (hnRatio γ)⁻¹ := by
  rw [hnRatio_def, hnRatio_def, ← Real.sqrt_inv]; congr 1; rw [inv_div]; ring

/-- Hopping identity `(1 + γ) * hnRatio γ = √(1 - γ²)` for `|γ| < 1`. -/
theorem one_add_mul_hnRatio {γ : ℝ} (hγ : |γ| < 1) :
    (1 + γ) * hnRatio γ = Real.sqrt (1 - γ ^ 2) := by
  have hb := abs_lt.mp hγ
  have h1 : 0 < 1 + γ := by linarith
  have hs : 1 + γ = Real.sqrt ((1 + γ) ^ 2) := (Real.sqrt_sq h1.le).symm
  rw [hnRatio_def]; conv_lhs => lhs; rw [hs]
  rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [h1.ne']; ring

/-- Hopping identity `(1 - γ) / hnRatio γ = √(1 - γ²)` for `|γ| < 1`. -/
theorem one_sub_div_hnRatio {γ : ℝ} (hγ : |γ| < 1) :
    (1 - γ) / hnRatio γ = Real.sqrt (1 - γ ^ 2) := by
  have hb := abs_lt.mp hγ
  have h1 : 0 < 1 + γ := by linarith
  have h2 : 0 < 1 - γ := by linarith
  have hs : 1 - γ = Real.sqrt ((1 - γ) ^ 2) := (Real.sqrt_sq h2.le).symm
  rw [hnRatio_def]; conv_lhs => lhs; rw [hs]
  rw [← Real.sqrt_div (sq_nonneg _)]; congr 1; field_simp [h1.ne', h2.ne']; ring

/-- Unnormalized `m`-th right eigenvector `hnRightVec N γ m` with entry
`r(γ)^j * sin((j + 1) θ_m)`. -/
noncomputable def hnRightVec (N : ℕ) (γ : ℝ) (m : Fin N) : EuclideanSpace ℂ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm fun j ↦
    ((hnRatio γ ^ (j : ℕ) * Real.sin (((j : ℝ) + 1) * hnAngle N m) : ℝ) : ℂ)

/-- Definitional equation for `hnRightVec`. -/
theorem hnRightVec_def (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnRightVec N γ m = (EuclideanSpace.equiv (Fin N) ℂ).symm fun j ↦
      ((hnRatio γ ^ (j : ℕ) * Real.sin (((j : ℝ) + 1) * hnAngle N m) : ℝ) : ℂ) := by
  rw [hnRightVec]

/-- Coordinate evaluation of `hnRightVec`. -/
@[simp, grind =]
theorem hnRightVec_apply (N : ℕ) (γ : ℝ) (m j : Fin N) :
    hnRightVec N γ m j =
      ((hnRatio γ ^ (j : ℕ) * Real.sin (((j : ℝ) + 1) * hnAngle N m) : ℝ) : ℂ) := by
  rw [hnRightVec_def]; rfl

/-- Unnormalized `m`-th left eigenvector `hnLeftVec N γ m` with entry
`r(γ)⁻¹^j * sin((j + 1) θ_m)`. -/
noncomputable def hnLeftVec (N : ℕ) (γ : ℝ) (m : Fin N) : EuclideanSpace ℂ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm fun j ↦
    (((hnRatio γ)⁻¹ ^ (j : ℕ) * Real.sin (((j : ℝ) + 1) * hnAngle N m) : ℝ) : ℂ)

/-- Definitional equation for `hnLeftVec`. -/
theorem hnLeftVec_def (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnLeftVec N γ m = (EuclideanSpace.equiv (Fin N) ℂ).symm fun j ↦
      (((hnRatio γ)⁻¹ ^ (j : ℕ) * Real.sin (((j : ℝ) + 1) * hnAngle N m) : ℝ) : ℂ) := by
  rw [hnLeftVec]

/-- Coordinate evaluation of `hnLeftVec`. -/
@[simp, grind =]
theorem hnLeftVec_apply (N : ℕ) (γ : ℝ) (m j : Fin N) :
    hnLeftVec N γ m j =
      (((hnRatio γ)⁻¹ ^ (j : ℕ) * Real.sin (((j : ℝ) + 1) * hnAngle N m) : ℝ) : ℂ) := by
  rw [hnLeftVec_def]; rfl

/-- Relation between left and right eigenvectors under `γ ↦ -γ`. -/
theorem hnLeftVec_eq_hnRightVec_neg (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnLeftVec N γ m = hnRightVec N (-γ) m := by
  ext j; rw [hnLeftVec_apply, hnRightVec_apply, hnRatio_neg]

/-- At `γ = 0`, `hnLeftVec N 0 m` coincides with `hnRightVec N 0 m`. -/
theorem hnLeftVec_zero_eq_hnRightVec {N : ℕ} (m : Fin N) :
    hnLeftVec N 0 m = hnRightVec N 0 m := by
  simpa using hnLeftVec_eq_hnRightVec_neg N 0 m

/-- Every right eigenvector `hnRightVec N γ m` is nonzero. -/
theorem hnRightVec_ne_zero (N : ℕ) (γ : ℝ) (m : Fin N) : hnRightVec N γ m ≠ 0 := by
  have hN : 0 < N := Fin.pos m
  intro h0
  have hj := congrArg (fun x : EuclideanSpace ℂ (Fin N) ↦ x ⟨0, hN⟩) h0
  simp only [hnRightVec_apply, pow_zero, one_mul, Nat.cast_zero, zero_add,
    PiLp.zero_apply, Complex.ofReal_eq_zero] at hj
  exact (Real.sin_pos_of_pos_of_lt_pi (hnAngle_mem_Ioo m).1 (hnAngle_mem_Ioo m).2).ne' hj

/-- Every left eigenvector `hnLeftVec N γ m` is nonzero. -/
theorem hnLeftVec_ne_zero (N : ℕ) (γ : ℝ) (m : Fin N) : hnLeftVec N γ m ≠ 0 := by
  rw [hnLeftVec_eq_hnRightVec_neg]; exact hnRightVec_ne_zero N (-γ) m

/-- Exact right-eigenvector equation `hatanoNelsonOp N γ (hnRightVec N γ m) =
hnEigenvalue N γ m • hnRightVec N γ m` for all `|γ| < 1`. -/
theorem hatanoNelsonOp_hnRightVec {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) (m : Fin N) :
    hatanoNelsonOp N (γ : ℂ) (hnRightVec N γ m) = hnEigenvalue N γ m • hnRightVec N γ m := by
  have hr_pos : 0 < hnRatio γ := hnRatio_pos hγ
  have hadd : (1 + γ) * hnRatio γ = Real.sqrt (1 - γ ^ 2) := one_add_mul_hnRatio hγ
  have hsub : (1 - γ) / hnRatio γ = Real.sqrt (1 - γ ^ 2) := one_sub_div_hnRatio hγ
  ext i
  rw [hatanoNelsonOp_component, PiLp.smul_apply, smul_eq_mul, hnEigenvalue_def, hnRightVec_apply]
  let θ := hnAngle N m
  have hleft :
      (if h₀ : 0 < (i : ℕ) then
          (1 - (γ : ℂ)) * hnRightVec N γ m ⟨(i : ℕ) - 1, by omega⟩
        else 0) =
        ((Real.sqrt (1 - γ ^ 2) * hnRatio γ ^ (i : ℕ) * Real.sin ((i : ℝ) * θ) : ℝ) : ℂ) := by
    split_ifs with h₀
    · rw [hnRightVec_apply]
      set k := (i : ℕ) - 1
      have hk : (i : ℕ) = k + 1 := by omega
      have hcast : ((k : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hk.symm
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]; congr 1
      calc (1 - γ) * (hnRatio γ ^ k * Real.sin (((k : ℝ) + 1) * θ))
          = ((1 - γ) / hnRatio γ) * (hnRatio γ ^ (k + 1) * Real.sin ((i : ℝ) * θ)) := by
              rw [hcast, pow_succ]; field_simp [hr_pos.ne']
        _ = Real.sqrt (1 - γ ^ 2) * hnRatio γ ^ (i : ℕ) * Real.sin ((i : ℝ) * θ) := by
              rw [hsub, ← hk]; ring
    · have hi0 : (i : ℕ) = 0 := by omega
      simp [hi0]
  have hright :
      (if h₁ : (i : ℕ) + 1 < N then
          (1 + (γ : ℂ)) * hnRightVec N γ m ⟨(i : ℕ) + 1, h₁⟩
        else 0) =
        ((Real.sqrt (1 - γ ^ 2) * hnRatio γ ^ (i : ℕ) *
          Real.sin (((i : ℝ) + 2) * θ) : ℝ) : ℂ) := by
    split_ifs with h₁
    · rw [hnRightVec_apply, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      have hcast : (((((i : ℕ) + 1 : ℕ) : ℝ) + 1)) = (i : ℝ) + 2 := by push_cast; ring
      calc (1 + γ) * (hnRatio γ ^ ((i : ℕ) + 1) * Real.sin (((((i : ℕ) + 1 : ℕ) : ℝ) + 1) * θ))
          = ((1 + γ) * hnRatio γ) * (hnRatio γ ^ (i : ℕ) * Real.sin (((i : ℝ) + 2) * θ)) := by
              rw [hcast, pow_succ]; ring
        _ = Real.sqrt (1 - γ ^ 2) * hnRatio γ ^ (i : ℕ) * Real.sin (((i : ℝ) + 2) * θ) := by
              rw [hadd]; ring
    · have hiN : (i : ℕ) + 1 = N := by omega
      have harg : ((i : ℝ) + 2) * θ = ((m + 1 : ℕ) : ℝ) * Real.pi := by
        have hN : (i : ℝ) + 2 = (N : ℝ) + 1 := by
          have : (i : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hiN
          linarith
        have hden : (N : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [θ]; rw [hnAngle_def, hN]; push_cast; field_simp [hden]
      rw [harg, Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]
  rw [hleft, hright, ← Complex.ofReal_add, ← Complex.ofReal_mul]; congr 1
  have htrig : Real.sin ((i : ℝ) * θ) + Real.sin (((i : ℝ) + 2) * θ) =
      2 * Real.cos θ * Real.sin (((i : ℝ) + 1) * θ) := by
    rw [show (i : ℝ) * θ = ((i : ℝ) + 1) * θ - θ by ring,
      show ((i : ℝ) + 2) * θ = ((i : ℝ) + 1) * θ + θ by ring, Real.sin_sub, Real.sin_add]
    ring
  calc Real.sqrt (1 - γ ^ 2) * hnRatio γ ^ (i : ℕ) * Real.sin ((i : ℝ) * θ) +
        Real.sqrt (1 - γ ^ 2) * hnRatio γ ^ (i : ℕ) * Real.sin (((i : ℝ) + 2) * θ)
      = Real.sqrt (1 - γ ^ 2) * hnRatio γ ^ (i : ℕ) *
          (Real.sin ((i : ℝ) * θ) + Real.sin (((i : ℝ) + 2) * θ)) := by ring
    _ = 2 * Real.sqrt (1 - γ ^ 2) * Real.cos θ *
          (hnRatio γ ^ (i : ℕ) * Real.sin (((i : ℝ) + 1) * θ)) := by rw [htrig]; ring

/-- Exact left-eigenvector equation `(hatanoNelsonOp N γ).adjoint (hnLeftVec N γ m) =
star (hnEigenvalue N γ m) • hnLeftVec N γ m` for all `|γ| < 1`. -/
theorem hatanoNelsonOp_adjoint_hnLeftVec {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) (m : Fin N) :
    (hatanoNelsonOp N (γ : ℂ)).adjoint (hnLeftVec N γ m) =
      star (hnEigenvalue N γ m) • hnLeftVec N γ m := by
  rw [hatanoNelsonOp_adjoint_real, hnLeftVec_eq_hnRightVec_neg,
    hatanoNelsonOp_hnRightVec (by rwa [abs_neg]) m, hnEigenvalue_neg, hnEigenvalue_def,
    Complex.star_def, Complex.conj_ofReal]

/-- Right eigenvectors `hnRightVec N γ` span `EuclideanSpace ℂ (Fin N)` when `|γ| < 1`. -/
theorem span_hnRightVec_eq_top {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    Submodule.span ℂ (Set.range (hnRightVec N γ)) = ⊤ := by
  have heig : ∀ m : Fin N,
      Module.End.HasEigenvector
        (hatanoNelsonOp N (γ : ℂ) : Module.End ℂ (EuclideanSpace ℂ (Fin N)))
        (hnEigenvalue N γ m) (hnRightVec N γ m) := fun m ↦
    ⟨Module.End.mem_eigenspace_iff.mpr (hatanoNelsonOp_hnRightVec hγ m), hnRightVec_ne_zero N γ m⟩
  have hli : LinearIndependent ℂ (hnRightVec N γ) :=
    Module.End.eigenvectors_linearIndependent' _ (hnEigenvalue N γ)
      (hnEigenvalue_injective hγ) (hnRightVec N γ) heig
  have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range (hnRightVec N γ))) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) := by
    rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin, Fintype.card_fin]
  exact Submodule.eq_top_of_finrank_eq hfin

/-- The right and left Hatano–Nelson eigenbases form an `IsBiorthogonalPair` for `|γ| < 1`. -/
theorem isBiorthogonalPair_hn {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    IsBiorthogonalPair (hnRightVec N γ) (hnLeftVec N γ) :=
  IsBiorthogonalPair.of_eigenvectors (hatanoNelsonOp N (γ : ℂ)) (hnEigenvalue_injective hγ)
    (hnLeftVec_ne_zero N γ) (hatanoNelsonOp_hnRightVec hγ)
    (hatanoNelsonOp_adjoint_hnLeftVec hγ) (span_hnRightVec_eq_top hγ)

/-- Strict positivity of `basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ)` for `|γ| < 1`. -/
theorem isStrictlyPositive_basisIndepMetric_hn {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    IsStrictlyPositive (basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ)) :=
  isStrictlyPositive_basisIndepMetric (isBiorthogonalPair_hn hγ)

/-- For `|γ| < 1`, `hatanoNelsonOp N γ` is `G`-self-adjoint (pseudo-Hermitian) with respect to
`G = basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ)`. -/
theorem isMetricSelfAdjoint_hatanoNelsonOp {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    IsMetricSelfAdjoint (basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ))
      (hatanoNelsonOp N (γ : ℂ)) := by
  let hpair := isBiorthogonalPair_hn (N := N) hγ
  rw [isMetricSelfAdjoint_iff]
  refine hpair.clm_ext_inner_right fun k m ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hatanoNelsonOp_hnRightVec hγ m, map_smul, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, hatanoNelsonOp_hnRightVec hγ k, inner_smul_left,
    starRingEnd_apply]
  by_cases hkm : k = m
  · subst hkm; rw [hnEigenvalue_def, Complex.star_def, Complex.conj_ofReal]
  · rw [inner_right_basisIndepMetric_ne hpair hkm, mul_zero, mul_zero]

end SpectralTheorem

end Papers.arxiv_2212_06004

end
