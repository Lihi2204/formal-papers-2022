module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Nikolai Zamarashkin,
   Eugene Tyrtyshnikov, "On the algorithm of best approximation by low rank matrices in the
   Chebyshev norm", arXiv:2201.12301, https://arxiv.org/abs/2201.12301. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2201_12301.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Equidistant Points and Exact `(r + 1) × r` Chebyshev Error Formula

Formalizes Section 3.3 of `arXiv:2201.12301` (Dzyadyk's structure theorems for equidistant points
and best uniform approximation on `(r + 1) × r` systems), plus the general `(r + 1) × r`
Chebyshev error formula used in Sections 4.1–4.3.

## Main declarations

* `Papers.arxiv_2201_12301.IsEquidistantPoint`,
  `Papers.arxiv_2201_12301.IsBestEquidistantPoint` (Definition 3).
* `Papers.arxiv_2201_12301.deletedRowMatrix`, `Papers.arxiv_2201_12301.deletedRowDet`,
  `Papers.arxiv_2201_12301.deletedRowVec`, `Papers.arxiv_2201_12301.deletedRowSol`,
  `Papers.arxiv_2201_12301.augMatrix`.
* `Papers.arxiv_2201_12301.det_augMatrix_eq`,
  `Papers.arxiv_2201_12301.sum_negOnePow_mulVec_deletedRowDet_eq_zero`,
  `Papers.arxiv_2201_12301.augMatrix_det_ne_zero_of_not_mem`.
* `Papers.arxiv_2201_12301.full_equidistant_part1`,
  `Papers.arxiv_2201_12301.full_equidistant_part2`,
  `Papers.arxiv_2201_12301.full_equidistant_part3`.
* `Papers.arxiv_2201_12301.bestEquidistantSol`,
  `Papers.arxiv_2201_12301.bestEquidistantRadius`,
  `Papers.arxiv_2201_12301.best_equidistant_solution`,
  `Papers.arxiv_2201_12301.chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero`,
  `Papers.arxiv_2201_12301.sub_mulVec_bestEquidistantSol_eq`.

## Formalization Notes

* Line 500 of `main.tex` writes `n + 1` for `r + 1`; formalized
  with `Fin (r + 1)`. Theorems 7 and 8
  implicitly assume `D_j ≠ 0` for all `j`, made explicit here
  (`∀ j, deletedRowDet V j ≠ 0`), while `chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero`
  needs only `∃ j, deletedRowDet V j ≠ 0`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2201_12301

section Definitions

/-- `IsEquidistantPoint V a u` asserts that all residuals `(V *ᵥ u) j - a j` have equal norm
(`arXiv:2201.12301`, Definition 3). -/
@[nolint defsWithUnderscore]
def IsEquidistantPoint {𝕜 : Type*} [RCLike 𝕜] {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) 𝕜)
    (a : Fin (r + 1) → 𝕜) (u : Fin r → 𝕜) : Prop :=
  ∀ j k : Fin (r + 1), ‖(V *ᵥ u) j - a j‖ = ‖(V *ᵥ u) k - a k‖

/-- Definitional characterization of `IsEquidistantPoint`. -/
theorem isEquidistantPoint_def {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) 𝕜) (a : Fin (r + 1) → 𝕜) (u : Fin r → 𝕜) :
    IsEquidistantPoint V a u ↔ ∀ j k, ‖(V *ᵥ u) j - a j‖ = ‖(V *ᵥ u) k - a k‖ := Iff.rfl

@[simp, grind =]
theorem isEquidistantPoint_iff {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) 𝕜} {a : Fin (r + 1) → 𝕜} {u : Fin r → 𝕜} :
    IsEquidistantPoint V a u ↔ ∀ j k, ‖(V *ᵥ u) j - a j‖ = ‖(V *ᵥ u) k - a k‖ := Iff.rfl

theorem IsEquidistantPoint.norm_sub_mulVec_eq {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) 𝕜} {a : Fin (r + 1) → 𝕜} {u : Fin r → 𝕜}
    (hu : IsEquidistantPoint V a u) (j : Fin (r + 1)) : ‖a - V *ᵥ u‖ = ‖(V *ᵥ u) j - a j‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ by
      rw [Pi.sub_apply, norm_sub_rev]; exact (hu k j).le)
    (by rw [← norm_sub_rev (a j)]; exact norm_le_pi_norm (a - V *ᵥ u) j)

/-- `IsBestEquidistantPoint V a u` asserts that `u` is an equidistant point minimizing
`‖a - V *ᵥ u‖` among all equidistant points (`arXiv:2201.12301`, Definition 3). -/
@[nolint defsWithUnderscore]
def IsBestEquidistantPoint {𝕜 : Type*} [RCLike 𝕜] {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) 𝕜)
    (a : Fin (r + 1) → 𝕜) (u : Fin r → 𝕜) : Prop :=
  IsEquidistantPoint V a u ∧
    ∀ w : Fin r → 𝕜, IsEquidistantPoint V a w → ‖a - V *ᵥ u‖ ≤ ‖a - V *ᵥ w‖

/-- Definitional characterization of `IsBestEquidistantPoint`. -/
theorem isBestEquidistantPoint_def {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) 𝕜) (a : Fin (r + 1) → 𝕜) (u : Fin r → 𝕜) :
    IsBestEquidistantPoint V a u ↔ IsEquidistantPoint V a u ∧
      ∀ w, IsEquidistantPoint V a w → ‖a - V *ᵥ u‖ ≤ ‖a - V *ᵥ w‖ := Iff.rfl

@[simp, grind =]
theorem isBestEquidistantPoint_iff {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) 𝕜} {a : Fin (r + 1) → 𝕜} {u : Fin r → 𝕜} :
    IsBestEquidistantPoint V a u ↔ IsEquidistantPoint V a u ∧
      ∀ w, IsEquidistantPoint V a w → ‖a - V *ᵥ u‖ ≤ ‖a - V *ᵥ w‖ := Iff.rfl

theorem isBestEquidistantPoint_iff_forall {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) 𝕜} {a : Fin (r + 1) → 𝕜} {u : Fin r → 𝕜} :
    IsBestEquidistantPoint V a u ↔ IsEquidistantPoint V a u ∧
      ∀ w, IsEquidistantPoint V a w → ∀ j, ‖(V *ᵥ u) j - a j‖ ≤ ‖(V *ᵥ w) j - a j‖ := by
  rw [isBestEquidistantPoint_iff]; refine and_congr_right fun hu ↦ forall₂_congr fun w hw ↦ ?_
  exact ⟨fun h j ↦ by simpa only [hu.norm_sub_mulVec_eq j, hw.norm_sub_mulVec_eq j] using h,
    fun h ↦ by simpa only [hu.norm_sub_mulVec_eq 0, hw.norm_sub_mulVec_eq 0] using h 0⟩

/-- Square `r × r` matrix `\widehat{V}_j` obtained by deleting row `j` of `V`. -/
@[nolint defsWithUnderscore]
def deletedRowMatrix {α : Type*} {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) α)
    (j : Fin (r + 1)) : Matrix (Fin r) (Fin r) α := V.submatrix j.succAbove id

theorem deletedRowMatrix_def {α : Type*} {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) α)
    (j : Fin (r + 1)) : deletedRowMatrix V j = V.submatrix j.succAbove id := by rfl

@[simp, grind =]
theorem deletedRowMatrix_apply {α : Type*} {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) α)
    (j : Fin (r + 1)) (i k : Fin r) : deletedRowMatrix V j i k = V (j.succAbove i) k := by rfl

/-- Determinant `D_j = \det \widehat{V}_j` of the `j`-th deleted-row submatrix. -/
@[nolint defsWithUnderscore]
def deletedRowDet {R : Type*} [CommRing R] {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) R)
    (j : Fin (r + 1)) : R := (deletedRowMatrix V j).det

theorem deletedRowDet_def {R : Type*} [CommRing R] {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) R)
    (j : Fin (r + 1)) : deletedRowDet V j = (deletedRowMatrix V j).det := by rfl

theorem deletedRowDet_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) R) (j : Fin (r + 1)) :
    deletedRowDet (V.map f) j = f (deletedRowDet V j) := by
  rw [deletedRowDet_def, deletedRowDet_def, deletedRowMatrix_def, deletedRowMatrix_def,
    show (V.map f).submatrix j.succAbove id = f.mapMatrix (V.submatrix j.succAbove id) by
      ext; simp [RingHom.mapMatrix_apply], RingHom.map_det]

/-- Vector `\widehat{a}_j` obtained by deleting entry `j` of `a`. -/
@[nolint defsWithUnderscore]
def deletedRowVec {α : Type*} {r : ℕ} (a : Fin (r + 1) → α) (j : Fin (r + 1)) : Fin r → α :=
  a ∘ j.succAbove

theorem deletedRowVec_def {α : Type*} {r : ℕ} (a : Fin (r + 1) → α) (j : Fin (r + 1)) :
    deletedRowVec a j = a ∘ j.succAbove := by rfl

@[simp, grind =]
theorem deletedRowVec_apply {α : Type*} {r : ℕ} (a : Fin (r + 1) → α) (j : Fin (r + 1))
    (i : Fin r) : deletedRowVec a j i = a (j.succAbove i) := by rfl

/-- Solution `\widehat{u}^j = \widehat{V}_j^{-1} \widehat{a}_j` of the `j`-th deleted-row
system. -/
@[nolint defsWithUnderscore]
noncomputable def deletedRowSol {R : Type*} [CommRing R] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) R) (a : Fin (r + 1) → R) (j : Fin (r + 1)) : Fin r → R :=
  (deletedRowMatrix V j)⁻¹ *ᵥ deletedRowVec a j

theorem deletedRowSol_def {R : Type*} [CommRing R] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) R) (a : Fin (r + 1) → R) (j : Fin (r + 1)) :
    deletedRowSol V a j = (deletedRowMatrix V j)⁻¹ *ᵥ deletedRowVec a j := by rfl

theorem mulVec_deletedRowSol_succAbove {𝕜 : Type*} [Field 𝕜] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) 𝕜) (a : Fin (r + 1) → 𝕜) (j : Fin (r + 1))
    (hD : deletedRowDet V j ≠ 0) (i : Fin r) :
    (V *ᵥ deletedRowSol V a j) (j.succAbove i) = a (j.succAbove i) := by
  rw [show (V *ᵥ deletedRowSol V a j) (j.succAbove i) =
        (deletedRowMatrix V j *ᵥ deletedRowSol V a j) i by
      simp [Matrix.mulVec, dotProduct, deletedRowMatrix_apply], deletedRowSol_def,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (by simpa [deletedRowDet_def] using hD)), Matrix.one_mulVec, deletedRowVec_apply]

theorem mulVec_deletedRowSol_of_ne {𝕜 : Type*} [Field 𝕜] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) 𝕜) (a : Fin (r + 1) → 𝕜) (j : Fin (r + 1))
    (hD : deletedRowDet V j ≠ 0) {i : Fin (r + 1)} (hij : i ≠ j) :
    (V *ᵥ deletedRowSol V a j) i = a i := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; exact mulVec_deletedRowSol_succAbove V a j hD k

theorem eq_zero_of_mulVec_eq_zero_of_deletedRowDet_ne_zero {𝕜 : Type*} [Field 𝕜] {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) 𝕜} {j : Fin (r + 1)} (hD : deletedRowDet V j ≠ 0)
    {u : Fin r → 𝕜} (hu : V *ᵥ u = 0) : u = 0 := by
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (by simpa [deletedRowDet_def] using hD))] using
    congrArg ((deletedRowMatrix V j)⁻¹ *ᵥ ·) (show deletedRowMatrix V j *ᵥ u = 0 by
      ext i; simpa [Matrix.mulVec, dotProduct, deletedRowMatrix_apply] using congrFun hu _)

/-- Augmented `(r + 1) × (r + 1)` matrix `[V  a]` obtained by appending `a` as the last column. -/
@[nolint defsWithUnderscore]
def augMatrix {α : Type*} {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) α) (a : Fin (r + 1) → α) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) α := Matrix.of fun i j ↦ Fin.lastCases (a i) (V i) j

theorem augMatrix_def {α : Type*} {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) α)
    (a : Fin (r + 1) → α) :
    augMatrix V a = Matrix.of fun i j ↦ Fin.lastCases (a i) (V i) j := by rfl

@[simp, grind =]
theorem augMatrix_apply_castSucc {α : Type*} {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) α)
    (a : Fin (r + 1) → α) (i : Fin (r + 1)) (k : Fin r) :
    augMatrix V a i k.castSucc = V i k := by simp [augMatrix_def]

@[simp, grind =]
theorem augMatrix_apply_last {α : Type*} {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) α)
    (a : Fin (r + 1) → α) (i : Fin (r + 1)) : augMatrix V a i (Fin.last r) = a i := by
  simp [augMatrix_def]

end Definitions

section DeterminantIdentities

/-- Laplace expansion of `det [V a]` along the last column `Fin.last r`. -/
theorem det_augMatrix_eq {R : Type*} [CommRing R] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) R) (a : Fin (r + 1) → R) : (augMatrix V a).det =
      (-1 : R) ^ r * ∑ ν : Fin (r + 1), (-1 : R) ^ (ν : ℕ) * a ν * deletedRowDet V ν := by
  rw [Matrix.det_succ_column (augMatrix V a) (Fin.last r), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show (augMatrix V a).submatrix ν.succAbove (Fin.last r).succAbove = deletedRowMatrix V ν by
      ext; simp [deletedRowMatrix_apply], ← deletedRowDet_def, augMatrix_apply_last,
    Fin.val_last, add_comm, pow_add]; ring

theorem det_augMatrix_eq_zero_of_forall_deletedRowDet_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) R) (a : Fin (r + 1) → R)
    (h : ∀ j : Fin (r + 1), deletedRowDet V j = 0) : (augMatrix V a).det = 0 := by
  simp [det_augMatrix_eq, h]

/-- Orthogonality of any vector `V *ᵥ u` against the alternating deleted-row determinants. -/
theorem sum_negOnePow_mulVec_deletedRowDet_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) R) (u : Fin r → R) :
    ∑ ν : Fin (r + 1), (-1 : R) ^ (ν : ℕ) * (V *ᵥ u) ν * deletedRowDet V ν = 0 := by
  let E : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (-u) i) (fun k ↦ if i = k.castSucc then 1 else 0) j
  have hE_row : ∀ j, E (Fin.last r) j = if j = Fin.last r then 1 else 0 :=
    Fin.lastCases (by simp [E]) fun k ↦ by simp [E, (Fin.castSucc_lt_last k).ne']
  have hE_det : E.det = 1 := by
    rw [Matrix.det_succ_row E (Fin.last r), Finset.sum_eq_single (Fin.last r)]
    · rw [hE_row (Fin.last r), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        show E.submatrix (Fin.last r).succAbove (Fin.last r).succAbove = 1 by
          ext; simp [E, Matrix.one_apply, Fin.castSucc_inj], Matrix.det_one, Fin.val_last,
        ← two_mul, pow_mul]; simp
    · intro j _ hj; rw [hE_row j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hprod := Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) (A := augMatrix V (V *ᵥ u) * E)
    fun i ↦ by rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [E, Finset.sum_neg_distrib,
      Matrix.mulVec, dotProduct]
  rw [Matrix.det_mul, hE_det, mul_one, det_augMatrix_eq] at hprod
  have hpow2 : (-1 : R) ^ r * (-1 : R) ^ r = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  simpa [mul_assoc, hpow2] using congrArg ((-1 : R) ^ r * ·) hprod

theorem sum_negOnePow_map_mulVec_deletedRowDet_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) R) (u : Fin r → S) :
    ∑ ν : Fin (r + 1), (-1 : S) ^ (ν : ℕ) * (V.map f *ᵥ u) ν * f (deletedRowDet V ν) = 0 := by
  simpa [deletedRowDet_map] using sum_negOnePow_mulVec_deletedRowDet_eq_zero (V.map f) u

theorem sum_negOnePow_ofReal_mulVec_deletedRowDet_eq_zero {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (u : Fin r → ℂ) : ∑ ν : Fin (r + 1),
      (-1 : ℂ) ^ (ν : ℕ) * (V.map Complex.ofReal *ᵥ u) ν * ((deletedRowDet V ν : ℝ) : ℂ) = 0 :=
  sum_negOnePow_map_mulVec_deletedRowDet_eq_zero Complex.ofRealHom V u

theorem augMatrix_det_ne_zero_of_not_mem {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) 𝕜} {a : Fin (r + 1) → 𝕜}
    (ha : a ∉ approxSubspace V) (hD : ∃ j : Fin (r + 1), deletedRowDet V j ≠ 0) :
    (augMatrix V a).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hcne, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := augMatrix V a)).mpr hdet
  have hsplit : ∀ i, (V *ᵥ fun k : Fin r ↦ c k.castSucc) i + c (Fin.last r) * a i = 0 := by
    intro i; have hi := congrFun hmul i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      at hi; simpa [Matrix.mulVec, dotProduct, mul_comm (a i)] using hi
  by_cases hlast : c (Fin.last r) = 0
  · obtain ⟨j₀, hj₀⟩ := hD
    have hcast := eq_zero_of_mulVec_eq_zero_of_deletedRowDet_ne_zero hj₀
      (by ext i; simpa [hlast] using hsplit i)
    exact hcne (by ext i; exact Fin.lastCases hlast (fun k ↦ congrFun hcast k) i)
  · exact ha <| mem_approxSubspace_iff.mpr
      ⟨-(c (Fin.last r))⁻¹ • (fun k : Fin r ↦ c k.castSucc), by
        ext i; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          eq_neg_of_add_eq_zero_left (hsplit i)]; field_simp [hlast]⟩

theorem sum_negOnePow_mul_deletedRowDet_ne_zero_of_not_mem {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) 𝕜} {a : Fin (r + 1) → 𝕜}
    (ha : a ∉ approxSubspace V) (hD : ∃ j : Fin (r + 1), deletedRowDet V j ≠ 0) :
    ∑ ν : Fin (r + 1), (-1 : 𝕜) ^ (ν : ℕ) * a ν * deletedRowDet V ν ≠ 0 := by
  intro hsum; apply augMatrix_det_ne_zero_of_not_mem ha hD; rw [det_augMatrix_eq, hsum, mul_zero]

end DeterminantIdentities

section EquidistantParametrization

private lemma abs_det_augMatrix_eq_abs_sum {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) : |(augMatrix V a).det| =
      |∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν| := by
  rw [det_augMatrix_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma sum_negOnePow_mul_comm {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) : ∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * deletedRowDet V ν * a ν =
      ∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma real_sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h <;>
    [rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]; simp;
     rw [Real.sign_of_pos h, abs_of_pos h, one_mul]]

private lemma abs_mul_inv_eq_real_sign (x : ℝ) : |x| * x⁻¹ = Real.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h <;>
    [rw [abs_of_neg h, Real.sign_of_neg h, neg_mul, mul_inv_cancel₀ h.ne]; simp;
     rw [abs_of_pos h, Real.sign_of_pos h, mul_inv_cancel₀ h.ne']]

private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma abs_real_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

/-- Part 1 of Theorem 7 (Dzyadyk 1974): explicit residual of
the `j`-th deleted-row solution at row `j`. -/
theorem full_equidistant_part1 {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (j : Fin (r + 1)) (hD : deletedRowDet V j ≠ 0) :
    (V *ᵥ deletedRowSol V a j) j - a j = ((-1 : ℝ) ^ ((j : ℕ) + 1) / deletedRowDet V j) *
      ∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν := by
  let b : Fin (r + 1) → ℝ := fun ν ↦ (V *ᵥ deletedRowSol V a j) ν - a ν
  have hsingle : ∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * b ν * deletedRowDet V ν =
      (-1 : ℝ) ^ (j : ℕ) * b j * deletedRowDet V j :=
    Finset.sum_eq_single j (fun ν _ hν ↦ by simp [b, mulVec_deletedRowSol_of_ne V a j hD hν])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have hexpand : ∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * b ν * deletedRowDet V ν =
      -∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν := by
    simp_rw [show ∀ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * b ν * deletedRowDet V ν =
        (-1 : ℝ) ^ (ν : ℕ) * (V *ᵥ deletedRowSol V a j) ν * deletedRowDet V ν -
          (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν from fun ν ↦ by simp only [b]; ring,
      Finset.sum_sub_distrib, sum_negOnePow_mulVec_deletedRowDet_eq_zero, zero_sub]
  have hmul : b j = ((-1 : ℝ) ^ (j : ℕ))⁻¹ * (deletedRowDet V j)⁻¹ *
      (-∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν) := by
    rw [← hsingle.symm.trans hexpand]
    field_simp [pow_ne_zero (j : ℕ) (by norm_num : (-1 : ℝ) ≠ 0), hD]
  rw [show (V *ᵥ deletedRowSol V a j) j - a j = b j from rfl, hmul,
    show ((-1 : ℝ) ^ (j : ℕ))⁻¹ = (-1 : ℝ) ^ (j : ℕ) by rw [← inv_pow]; norm_num, pow_succ]
  ring

/-- Complex radius parameter `\rho` in Theorem 7. -/
@[nolint defsWithUnderscore]
noncomputable def equidistantRho {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (k : Fin (r + 1) → ℝ) : ℂ :=
  (∑ j : Fin (r + 1), Complex.exp (Complex.I * (k j : ℂ)) /
    ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ))⁻¹

theorem equidistantRho_def {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (k : Fin (r + 1) → ℝ) : equidistantRho V a k =
      (∑ j : Fin (r + 1), Complex.exp (Complex.I * (k j : ℂ)) /
        ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ))⁻¹ := by rfl

/-- Complex equidistant point `u` in Theorem 7. -/
@[nolint defsWithUnderscore]
noncomputable def equidistantPoint {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (k : Fin (r + 1) → ℝ) : Fin r → ℂ :=
  equidistantRho V a k • ∑ j : Fin (r + 1), (Complex.exp (Complex.I * (k j : ℂ)) /
    ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ)) • (Complex.ofReal ∘ deletedRowSol V a j)

theorem equidistantPoint_def {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (k : Fin (r + 1) → ℝ) : equidistantPoint V a k =
      equidistantRho V a k • ∑ j : Fin (r + 1), (Complex.exp (Complex.I * (k j : ℂ)) /
        ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ)) •
        (Complex.ofReal ∘ deletedRowSol V a j) := by rfl

@[simp, grind =]
theorem equidistantPoint_apply {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (k : Fin (r + 1) → ℝ) (i : Fin r) :
    equidistantPoint V a k i = equidistantRho V a k * ∑ j : Fin (r + 1),
      Complex.exp (Complex.I * (k j : ℂ)) / ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ) *
        Complex.ofReal (deletedRowSol V a j i) := by
  simp [equidistantPoint_def, Finset.sum_apply, Finset.mul_sum]

private lemma abs_deletedRowResidual_eq {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (j : Fin (r + 1)) (hD : deletedRowDet V j ≠ 0) :
    |(V *ᵥ deletedRowSol V a j) j - a j| = |∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν *
      deletedRowDet V ν| / |deletedRowDet V j| := by
  rw [full_equidistant_part1 V a j hD, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    one_div, inv_mul_eq_div]

private lemma sum_exp_div_absResidual_eq {r : ℕ} {V : Matrix (Fin (r + 1)) (Fin r) ℝ}
    {a : Fin (r + 1) → ℝ} (ha : a ∉ approxSubspace V)
    (hD : ∀ j : Fin (r + 1), deletedRowDet V j ≠ 0) (k : Fin (r + 1) → ℝ) :
    (∑ j : Fin (r + 1), Complex.exp (Complex.I * (k j : ℂ)) /
      ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ)) =
      (∑ j : Fin (r + 1), ((|deletedRowDet V j| : ℝ) : ℂ) * Complex.exp (Complex.I * (k j : ℂ))) /
        ((|∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| : ℝ) : ℂ) := by
  have habsX : |∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| ≠ 0 := by
    rw [sum_negOnePow_mul_comm]
    exact abs_ne_zero.mpr (sum_negOnePow_mul_deletedRowDet_ne_zero_of_not_mem ha ⟨0, hD 0⟩)
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_deletedRowResidual_eq V a j (hD j), ← sum_negOnePow_mul_comm]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hD j)),
    Complex.ofReal_ne_zero.mpr habsX]

private lemma mulVec_equidistantPoint_sub {r : ℕ} {V : Matrix (Fin (r + 1)) (Fin r) ℝ}
    {a : Fin (r + 1) → ℝ} (ha : a ∉ approxSubspace V)
    (hD : ∀ j : Fin (r + 1), deletedRowDet V j ≠ 0) {k : Fin (r + 1) → ℝ}
    (hk : ∑ j : Fin (r + 1),
      ((|deletedRowDet V j| : ℝ) : ℂ) * Complex.exp (Complex.I * (k j : ℂ)) ≠ 0)
    (i : Fin (r + 1)) :
    (V.map Complex.ofReal *ᵥ equidistantPoint V a k) i - (a i : ℂ) = equidistantRho V a k *
      (Complex.exp (Complex.I * (k i : ℂ)) / ((|(V *ᵥ deletedRowSol V a i) i - a i| : ℝ) : ℂ)) *
        (((V *ᵥ deletedRowSol V a i) i - a i : ℝ) : ℂ) := by
  have hrho_mul : equidistantRho V a k * (∑ j : Fin (r + 1), Complex.exp (Complex.I * (k j : ℂ)) /
      ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ)) = 1 := by
    rw [equidistantRho_def, sum_exp_div_absResidual_eq ha hD k]
    refine inv_mul_cancel₀ (div_ne_zero hk (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ?_)))
    rw [sum_negOnePow_mul_comm]
    exact sum_negOnePow_mul_deletedRowDet_ne_zero_of_not_mem ha ⟨0, hD 0⟩
  have hmul : (V.map Complex.ofReal *ᵥ equidistantPoint V a k) i = equidistantRho V a k *
      ∑ j : Fin (r + 1), (Complex.exp (Complex.I * (k j : ℂ)) /
        ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ)) *
        (((V *ᵥ deletedRowSol V a j) i : ℝ) : ℂ) := by
    simp only [equidistantPoint_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_sum, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by congr 1; simp [Matrix.mulVec, dotProduct]
  rw [hmul, show (a i : ℂ) = equidistantRho V a k * ∑ j : Fin (r + 1),
      (Complex.exp (Complex.I * (k j : ℂ)) /
        ((|(V *ᵥ deletedRowSol V a j) j - a j| : ℝ) : ℂ)) * (a i : ℂ) by
      rw [← Finset.sum_mul, ← mul_assoc, hrho_mul, one_mul], ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Complex.ofReal_sub]; rw [Finset.sum_eq_single i]
  · rw [mul_assoc]
  · intro j _ hj; rw [mulVec_deletedRowSol_of_ne V a j (hD j) hj.symm, sub_self,
      Complex.ofReal_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Part 2 of Theorem 7 (Dzyadyk 1974): any phase choice `k`
with nonzero denominator produces an equidistant point with radius `‖equidistantRho V a k‖`. -/
theorem full_equidistant_part2 {r : ℕ} {V : Matrix (Fin (r + 1)) (Fin r) ℝ}
    {a : Fin (r + 1) → ℝ} (ha : a ∉ approxSubspace V)
    (hD : ∀ j : Fin (r + 1), deletedRowDet V j ≠ 0) {k : Fin (r + 1) → ℝ}
    (hk : ∑ j : Fin (r + 1),
      ((|deletedRowDet V j| : ℝ) : ℂ) * Complex.exp (Complex.I * (k j : ℂ)) ≠ 0) :
    equidistantRho V a k =
      ((|∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| : ℝ) : ℂ) /
        ∑ j : Fin (r + 1), ((|deletedRowDet V j| : ℝ) : ℂ) * Complex.exp (Complex.I * (k j : ℂ)) ∧
    equidistantPoint V a k = (equidistantRho V a k /
        ((|∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| : ℝ) : ℂ)) •
      ∑ j : Fin (r + 1), (((|deletedRowDet V j| : ℝ) : ℂ) * Complex.exp (Complex.I * (k j : ℂ))) •
        (fun i ↦ Complex.ofReal (deletedRowSol V a j i)) ∧
    IsEquidistantPoint (V.map Complex.ofReal) (Complex.ofReal ∘ a) (equidistantPoint V a k) ∧
    (∀ j : Fin (r + 1),
      ‖(V.map Complex.ofReal *ᵥ equidistantPoint V a k) j - (a j : ℂ)‖ = ‖equidistantRho V a k‖) ∧
    ‖Complex.ofReal ∘ a - V.map Complex.ofReal *ᵥ equidistantPoint V a k‖ =
      ‖equidistantRho V a k‖ := by
  have hX := sum_negOnePow_mul_deletedRowDet_ne_zero_of_not_mem ha ⟨0, hD 0⟩
  have hX_abs :
      ((|∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| : ℝ) : ℂ) ≠ 0 := by
    rw [sum_negOnePow_mul_comm]; exact Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hX)
  have hpt : equidistantPoint V a k = (equidistantRho V a k /
        ((|∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| : ℝ) : ℂ)) •
      ∑ j : Fin (r + 1), (((|deletedRowDet V j| : ℝ) : ℂ) * Complex.exp (Complex.I * (k j : ℂ))) •
        (fun i ↦ Complex.ofReal (deletedRowSol V a j i)) := by
    ext i; simp only [equidistantPoint_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_deletedRowResidual_eq V a j (hD j), ← sum_negOnePow_mul_comm]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hD j)), hX_abs]
  have hnorm : ∀ i, ‖(V.map Complex.ofReal *ᵥ equidistantPoint V a k) i - (a i : ℂ)‖ =
      ‖equidistantRho V a k‖ := fun i ↦ by
    have hdi : (V *ᵥ deletedRowSol V a i) i - a i ≠ 0 := by
      rw [full_equidistant_part1 V a i (hD i)]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (hD i)) hX
    rw [mulVec_equidistantPoint_sub ha hD hk i, norm_mul, norm_mul, norm_div, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
      mul_comm Complex.I (k i : ℂ), Complex.norm_exp_ofReal_mul_I, one_div, mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr hdi), mul_one]
  have heq : IsEquidistantPoint (V.map Complex.ofReal) (Complex.ofReal ∘ a)
      (equidistantPoint V a k) := fun j l ↦ by
    simpa only [Function.comp_apply] using (hnorm j).trans (hnorm l).symm
  refine ⟨by rw [equidistantRho_def, sum_exp_div_absResidual_eq ha hD k, inv_div], hpt, heq,
    fun j ↦ by simpa only [Function.comp_apply] using hnorm j, by
    rw [heq.norm_sub_mulVec_eq 0]; simpa only [Function.comp_apply] using hnorm 0⟩

/-- Part 3 of Theorem 7 (Dzyadyk 1974): every complex
equidistant point arises from the parametrization of Part 2 via residual arguments. -/
theorem full_equidistant_part3 {r : ℕ} {V : Matrix (Fin (r + 1)) (Fin r) ℝ}
    {a : Fin (r + 1) → ℝ} (ha : a ∉ approxSubspace V)
    (hD : ∀ j : Fin (r + 1), deletedRowDet V j ≠ 0) {u : Fin r → ℂ}
    (hu : IsEquidistantPoint (V.map Complex.ofReal) (Complex.ofReal ∘ a) u) :
    let k : Fin (r + 1) → ℝ := fun j ↦
      Complex.arg ((V.map Complex.ofReal *ᵥ u) j - (a j : ℂ)) -
        Complex.arg (((V *ᵥ deletedRowSol V a j) j - a j : ℝ) : ℂ)
    (∑ j : Fin (r + 1),
      ((|deletedRowDet V j| : ℝ) : ℂ) * Complex.exp (Complex.I * (k j : ℂ)) ≠ 0) ∧
    u = equidistantPoint V a k := by
  intro k
  let z : Fin (r + 1) → ℂ := fun j ↦ (V.map Complex.ofReal *ᵥ u) j - (a j : ℂ)
  let d : Fin (r + 1) → ℝ := fun j ↦ (V *ᵥ deletedRowSol V a j) j - a j
  let R : ℝ := ‖Complex.ofReal ∘ a - V.map Complex.ofReal *ᵥ u‖
  let X : ℝ := ∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν
  have hX : X ≠ 0 := sum_negOnePow_mul_deletedRowDet_ne_zero_of_not_mem ha ⟨0, hD 0⟩
  have hR_pos : 0 < R := lt_of_le_of_ne (norm_nonneg _) fun hzero ↦ ha <| by
    rw [mem_approxSubspace_iff]; refine ⟨fun i ↦ (u i).re, ?_⟩; ext j
    have hj := congrFun (norm_eq_zero.mp hzero.symm) j
    rw [Pi.zero_apply, Pi.sub_apply, Function.comp_apply, sub_eq_zero] at hj
    simpa [Matrix.mulVec, dotProduct] using (congrArg Complex.re hj).symm
  have hz_norm (j) : ‖z j‖ = R := by simpa [z, R] using (hu.norm_sub_mulVec_eq j).symm
  have hd_ne (j) : d j ≠ 0 := by
    dsimp [d]; rw [full_equidistant_part1 V a j (hD j)]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (hD j)) hX
  have hexp_k : ∀ j, Complex.exp (Complex.I * (k j : ℂ)) =
      (z j / (R : ℂ)) * (((|d j| : ℝ) : ℂ) / (d j : ℂ)) := fun j ↦ by
    rw [show Complex.I * (k j : ℂ) = Complex.arg (z j) * Complex.I - Complex.arg (d j : ℂ) *
      Complex.I by dsimp only [k, z, d]; rw [Complex.ofReal_sub]; ring, Complex.exp_sub]
    have hz_exp : Complex.exp (Complex.arg (z j) * Complex.I) = z j / (R : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I (z j); rw [hz_norm j] at h
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hR_pos.ne') (by rw [mul_comm, h])
    have hd_exp : Complex.exp (Complex.arg (d j : ℂ) * Complex.I) =
        (d j : ℂ) / ((|d j| : ℝ) : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I (d j : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hd_ne j)))
        (by rw [mul_comm, h])
    rw [hz_exp, hd_exp, div_div_eq_mul_div, mul_div_assoc']
  have hterm : ∀ j, ((|deletedRowDet V j| : ℝ) : ℂ) * Complex.exp (Complex.I * (k j : ℂ)) =
      (((|X| / X : ℝ) : ℂ) / (R : ℂ)) *
        ((-1 : ℂ) ^ ((j : ℕ) + 1) * ((deletedRowDet V j : ℝ) : ℂ) * z j) := fun j ↦ by
    have hfc : ((|deletedRowDet V j| : ℝ) : ℂ) * (((|d j| : ℝ) : ℂ) / (d j : ℂ)) =
        (((|X| / X : ℝ) : ℂ)) * ((-1 : ℂ) ^ ((j : ℕ) + 1) * ((deletedRowDet V j : ℝ) : ℂ)) := by
      exact_mod_cast (show |deletedRowDet V j| * (|d j| / d j) =
          (|X| / X) * ((-1 : ℝ) ^ ((j : ℕ) + 1) * deletedRowDet V j) by
        dsimp only [d, X]; rw [abs_deletedRowResidual_eq V a j (hD j),
          full_equidistant_part1 V a j (hD j)]; field_simp [abs_ne_zero.mpr (hD j), hD j, hX]
        rw [← pow_mul, mul_comm ((j : ℕ) + 1) 2, pow_mul]; norm_num)
    rw [hexp_k j]; linear_combination (z j / (R : ℂ)) * hfc
  have hsum_denom : ∑ j : Fin (r + 1), ((|deletedRowDet V j| : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k j : ℂ)) = ((|X| : ℝ) : ℂ) / (R : ℂ) := by
    simp_rw [hterm, ← Finset.mul_sum, show ∑ j : Fin (r + 1), (-1 : ℂ) ^ ((j : ℕ) + 1) *
          ((deletedRowDet V j : ℝ) : ℂ) * z j = (X : ℂ) by
        simp_rw [show ∀ j : Fin (r + 1), (-1 : ℂ) ^ ((j : ℕ) + 1) *
            ((deletedRowDet V j : ℝ) : ℂ) * z j = -((-1 : ℂ) ^ (j : ℕ) *
              (V.map Complex.ofReal *ᵥ u) j * ((deletedRowDet V j : ℝ) : ℂ)) +
            (-1 : ℂ) ^ (j : ℕ) * (a j : ℂ) * ((deletedRowDet V j : ℝ) : ℂ) from fun j ↦ by
            simp only [z, pow_succ]; ring, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          sum_negOnePow_ofReal_mulVec_deletedRowDet_eq_zero V u, neg_zero, zero_add]
        push_cast [X]; rfl]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hX, Complex.ofReal_ne_zero.mpr hR_pos.ne']
  have hk_ne : ∑ j : Fin (r + 1), ((|deletedRowDet V j| : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k j : ℂ)) ≠ 0 := hsum_denom ▸ div_ne_zero
    (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hX)) (Complex.ofReal_ne_zero.mpr hR_pos.ne')
  refine ⟨hk_ne, ?_⟩
  obtain ⟨hrho, _, _, _, _⟩ := full_equidistant_part2 ha hD hk_ne
  have hrho_eq : equidistantRho V a k = (R : ℂ) := by
    rw [hrho, show |∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| = |X| by
      rw [sum_negOnePow_mul_comm], hsum_denom, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hX))]
  have hV_eq : V.map Complex.ofReal *ᵥ (u - equidistantPoint V a k) = 0 := by
    ext i; rw [Matrix.mulVec_sub, Pi.zero_apply, Pi.sub_apply, sub_eq_zero, eq_comm,
      ← sub_left_inj (a := (a i : ℂ)), mulVec_equidistantPoint_sub ha hD hk_ne i, hrho_eq,
      hexp_k i, show (V *ᵥ deletedRowSol V a i) i - a i = d i from rfl]
    field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne', Complex.ofReal_ne_zero.mpr (hd_ne i),
      Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hd_ne i))]; rfl
  exact sub_eq_zero.mp (eq_zero_of_mulVec_eq_zero_of_deletedRowDet_ne_zero (by
    rw [show V.map Complex.ofReal = V.map Complex.ofRealHom from rfl, deletedRowDet_map]
    exact Complex.ofReal_ne_zero.mpr (hD 0)) hV_eq)

end EquidistantParametrization

section BestEquidistantAndErrorFormula

/-- Radius `\rho^*` of the best equidistant point (`arXiv:2201.12301`, Theorem 8). -/
@[nolint defsWithUnderscore]
noncomputable def bestEquidistantRadius {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) : ℝ := |(augMatrix V a).det| / ∑ j : Fin (r + 1), |deletedRowDet V j|

theorem bestEquidistantRadius_def {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) : bestEquidistantRadius V a =
      |(augMatrix V a).det| / ∑ j : Fin (r + 1), |deletedRowDet V j| := by rfl

/-- Best equidistant point `u^*` (`arXiv:2201.12301`, Theorem 8). -/
@[nolint defsWithUnderscore]
noncomputable def bestEquidistantSol {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) : Fin r → ℝ :=
  (∑ j : Fin (r + 1), |deletedRowDet V j|)⁻¹ •
    ∑ j : Fin (r + 1), |deletedRowDet V j| • deletedRowSol V a j

theorem bestEquidistantSol_def {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) : bestEquidistantSol V a =
      (∑ j : Fin (r + 1), |deletedRowDet V j|)⁻¹ •
        ∑ j : Fin (r + 1), |deletedRowDet V j| • deletedRowSol V a j := by rfl

@[simp, grind =]
theorem bestEquidistantSol_apply {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (i : Fin r) : bestEquidistantSol V a i =
      (∑ j : Fin (r + 1), |deletedRowDet V j|)⁻¹ *
        ∑ j : Fin (r + 1), |deletedRowDet V j| * deletedRowSol V a j i := by
  simp [bestEquidistantSol_def, Finset.sum_apply]

/-- Universal complex lower bound on the residual norm for any `(r + 1) × r` real matrix with
at least one nonzero `r × r` minor. -/
theorem abs_det_augMatrix_div_sum_le_norm_sub_complex {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (a : Fin (r + 1) → ℝ)
    (hD : ∃ j : Fin (r + 1), deletedRowDet V j ≠ 0) (w : Fin r → ℂ) :
    bestEquidistantRadius V a ≤ ‖Complex.ofReal ∘ a - V.map Complex.ofReal *ᵥ w‖ := by
  obtain ⟨j₀, hj₀⟩ := hD; have hS_pos : 0 < ∑ j : Fin (r + 1), |deletedRowDet V j| :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩
  have hsum_id : ∑ ν : Fin (r + 1), (-1 : ℂ) ^ (ν : ℕ) *
        ((a ν : ℂ) - (V.map Complex.ofReal *ᵥ w) ν) * ((deletedRowDet V ν : ℝ) : ℂ) =
      ((∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν : ℝ) : ℂ) := by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib,
      sum_negOnePow_ofReal_mulVec_deletedRowDet_eq_zero V w, sub_zero]; push_cast; rfl
  rw [bestEquidistantRadius_def, div_le_iff₀ hS_pos, abs_det_augMatrix_eq_abs_sum,
    ← Real.norm_eq_abs, ← Complex.norm_real, ← hsum_id]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ν _ ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (norm_le_pi_norm (Complex.ofReal ∘ a - V.map Complex.ofReal *ᵥ w) ν) (abs_nonneg _)

/-- Universal real lower bound on the residual norm for any `(r + 1) × r` real matrix with at
least one nonzero `r × r` minor. -/
theorem abs_det_augMatrix_div_sum_le_norm_sub {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (hD : ∃ j : Fin (r + 1), deletedRowDet V j ≠ 0) (w : Fin r → ℝ) :
    bestEquidistantRadius V a ≤ ‖a - V *ᵥ w‖ := by
  have h := abs_det_augMatrix_div_sum_le_norm_sub_complex V a hD (fun i ↦ (w i : ℂ))
  rw [show Complex.ofReal ∘ a - V.map Complex.ofReal *ᵥ (fun i ↦ (w i : ℂ)) =
      fun j ↦ ((a - V *ᵥ w) j : ℂ) by ext j; simp [Matrix.mulVec, dotProduct]] at h
  exact h.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
    rw [Complex.norm_real]; exact norm_le_pi_norm (a - V *ᵥ w) j)

/-- Explicit residual formula for `bestEquidistantSol` (`arXiv:2201.12301`, Sec. 4.2): holds
for every row `j`, even if `deletedRowDet V j = 0`, when some `deletedRowDet V j₀ ≠ 0`. -/
theorem sub_mulVec_bestEquidistantSol_eq {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (hD : ∃ j₀ : Fin (r + 1), deletedRowDet V j₀ ≠ 0)
    (j : Fin (r + 1)) :
    a j - (V *ᵥ bestEquidistantSol V a) j = (-1 : ℝ) ^ (j : ℕ) * Real.sign (deletedRowDet V j) *
      (∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν) /
      ∑ ν : Fin (r + 1), |deletedRowDet V ν| := by
  obtain ⟨j₀, hj₀⟩ := hD; let S : ℝ := ∑ ν : Fin (r + 1), |deletedRowDet V ν|
  have hS_pos : 0 < S :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩
  have hmulVec : (V *ᵥ bestEquidistantSol V a) j = S⁻¹ * ∑ k : Fin (r + 1),
      |deletedRowDet V k| * (V *ᵥ deletedRowSol V a k) j := by
    simp only [bestEquidistantSol_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_sum, Finset.sum_apply]; rfl
  rw [show a j = S⁻¹ * ∑ k : Fin (r + 1), |deletedRowDet V k| * a j by rw [← Finset.sum_mul,
      ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul], hmulVec, ← mul_sub,
    ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]; rw [Finset.sum_eq_single j]
  · by_cases hDj : deletedRowDet V j = 0
    · simp [hDj]
    · rw [show a j - (V *ᵥ deletedRowSol V a j) j = -((V *ᵥ deletedRowSol V a j) j - a j) by
          ring, full_equidistant_part1 V a j hDj, pow_succ,
        show S⁻¹ * (|deletedRowDet V j| * -((-1 : ℝ) ^ (j : ℕ) * (-1) / deletedRowDet V j *
            ∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν)) =
          (-1 : ℝ) ^ (j : ℕ) * (|deletedRowDet V j| * (deletedRowDet V j)⁻¹) *
            (∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν) / S by
          rw [div_eq_inv_mul, div_eq_mul_inv]; ring, abs_mul_inv_eq_real_sign]
  · intro k _ hk; by_cases hDk : deletedRowDet V k = 0 <;>
      [simp [hDk]; rw [mulVec_deletedRowSol_of_ne V a k hDk hk.symm, sub_self, mul_zero]]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem mul_deletedRowDet_sub_mulVec_bestEquidistantSol {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (a : Fin (r + 1) → ℝ)
    (hD : ∃ j₀ : Fin (r + 1), deletedRowDet V j₀ ≠ 0) (j : Fin (r + 1)) :
    (a j - (V *ᵥ bestEquidistantSol V a) j) * deletedRowDet V j = (-1 : ℝ) ^ (j : ℕ) *
      |deletedRowDet V j| * (∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν) /
        ∑ ν : Fin (r + 1), |deletedRowDet V ν| := by
  rw [sub_mulVec_bestEquidistantSol_eq V a hD j, div_mul_eq_mul_div,
    mul_right_comm _ _ (deletedRowDet V j), mul_assoc ((-1 : ℝ) ^ (j : ℕ)), real_sign_mul_self]

theorem norm_sub_mulVec_bestEquidistantSol_eq {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (hD : ∃ j₀ : Fin (r + 1), deletedRowDet V j₀ ≠ 0) :
    ‖a - V *ᵥ bestEquidistantSol V a‖ = bestEquidistantRadius V a := by
  refine le_antisymm ?_ (abs_det_augMatrix_div_sum_le_norm_sub V a hD (bestEquidistantSol V a))
  have hS : 0 ≤ ∑ ν : Fin (r + 1), |deletedRowDet V ν| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [pi_norm_le_iff_of_nonneg
    (by rw [bestEquidistantRadius_def]; exact div_nonneg (abs_nonneg _) hS)]
  intro j; rw [Pi.sub_apply, Real.norm_eq_abs, sub_mulVec_bestEquidistantSol_eq V a hD j,
    abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hS,
    ← abs_det_augMatrix_eq_abs_sum, bestEquidistantRadius_def]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (abs_real_sign_le_one _)
    (abs_nonneg _)).trans_eq (one_mul _)) hS

theorem isBestCoeff_bestEquidistantSol_of_exists_det_ne_zero {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (a : Fin (r + 1) → ℝ)
    (hD : ∃ j₀ : Fin (r + 1), deletedRowDet V j₀ ≠ 0) :
    IsBestCoeff V a (bestEquidistantSol V a) := by
  rw [isBestCoeff_iff]; intro w; rw [norm_sub_mulVec_bestEquidistantSol_eq V a hD]
  exact abs_det_augMatrix_div_sum_le_norm_sub V a hD w

/-- General `(r + 1) × r` Chebyshev approximation error formula (`arXiv:2201.12301`, Sec. 4.1):
holds whenever at least one `r × r` minor `deletedRowDet V j` is nonzero, without requiring
`a ∉ approxSubspace V` or all `deletedRowDet V j ≠ 0`. -/
theorem chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (a : Fin (r + 1) → ℝ)
    (hD : ∃ j₀ : Fin (r + 1), deletedRowDet V j₀ ≠ 0) :
    chebApproxError V a = |(augMatrix V a).det| / ∑ j : Fin (r + 1), |deletedRowDet V j| := by
  rw [← (isBestCoeff_bestEquidistantSol_of_exists_det_ne_zero V a hD).norm_sub_mulVec_eq,
    norm_sub_mulVec_bestEquidistantSol_eq V a hD, bestEquidistantRadius_def]

/-- Theorem 8 (Dzyadyk 1974): explicit formula for the best
equidistant point `u^*` and its optimality over both `ℝ^r` and `ℂ^r`. -/
theorem best_equidistant_solution {r : ℕ} {V : Matrix (Fin (r + 1)) (Fin r) ℝ}
    {a : Fin (r + 1) → ℝ} (ha : a ∉ approxSubspace V)
    (hD : ∀ j : Fin (r + 1), deletedRowDet V j ≠ 0) :
    bestEquidistantSol V a = bestEquidistantRadius V a • ∑ j : Fin (r + 1),
        (|(V *ᵥ deletedRowSol V a j) j - a j|)⁻¹ • deletedRowSol V a j ∧
    bestEquidistantSol V a = (∑ j : Fin (r + 1), |deletedRowDet V j|)⁻¹ •
        ∑ j : Fin (r + 1), |deletedRowDet V j| • deletedRowSol V a j ∧
    bestEquidistantRadius V a =
      (∑ j : Fin (r + 1), (|(V *ᵥ deletedRowSol V a j) j - a j|)⁻¹)⁻¹ ∧
    bestEquidistantRadius V a =
      |∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| /
        ∑ j : Fin (r + 1), |deletedRowDet V j| ∧
    IsBestEquidistantPoint V a (bestEquidistantSol V a) ∧
    IsBestEquidistantPoint (V.map Complex.ofReal) (Complex.ofReal ∘ a)
      (fun i ↦ (bestEquidistantSol V a i : ℂ)) ∧
    IsBestCoeff V a (bestEquidistantSol V a) ∧
    chebApproxError V a = bestEquidistantRadius V a := by
  have hX_abs : |∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * deletedRowDet V j * a j| ≠ 0 := by
    rw [sum_negOnePow_mul_comm]
    exact abs_ne_zero.mpr (sum_negOnePow_mul_deletedRowDet_ne_zero_of_not_mem ha ⟨0, hD 0⟩)
  have hS_pos : 0 < ∑ ν : Fin (r + 1), |deletedRowDet V ν| :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨0, Finset.mem_univ 0, abs_pos.mpr (hD 0)⟩
  have hrad_alt : bestEquidistantRadius V a = |∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) *
      deletedRowDet V j * a j| / ∑ j : Fin (r + 1), |deletedRowDet V j| := by
    rw [bestEquidistantRadius_def, abs_det_augMatrix_eq_abs_sum, sum_negOnePow_mul_comm]
  have heq_real_norm (j) : ‖(V *ᵥ bestEquidistantSol V a) j - a j‖ =
      bestEquidistantRadius V a := by
    rw [norm_sub_rev, Real.norm_eq_abs, sub_mulVec_bestEquidistantSol_eq V a ⟨0, hD 0⟩ j,
      abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_real_sign_of_ne_zero (hD j), one_mul, abs_of_nonneg hS_pos.le,
      ← abs_det_augMatrix_eq_abs_sum, bestEquidistantRadius_def]
  have heq_complex_norm (j) : ‖(V.map Complex.ofReal *ᵥ
        (fun i ↦ (bestEquidistantSol V a i : ℂ))) j - (a j : ℂ)‖ =
      bestEquidistantRadius V a := by
    rw [show (V.map Complex.ofReal *ᵥ (fun i ↦ (bestEquidistantSol V a i : ℂ))) j - (a j : ℂ) =
        (((V *ᵥ bestEquidistantSol V a) j - a j : ℝ) : ℂ) by simp [Matrix.mulVec, dotProduct],
      Complex.norm_real]; exact heq_real_norm j
  have heq_complex : IsEquidistantPoint (V.map Complex.ofReal) (Complex.ofReal ∘ a)
      (fun i ↦ (bestEquidistantSol V a i : ℂ)) := fun j k ↦ by
    simpa only [Function.comp_apply] using (heq_complex_norm j).trans (heq_complex_norm k).symm
  refine ⟨?_, bestEquidistantSol_def V a, ?_, hrad_alt,
    ⟨fun j k ↦ (heq_real_norm j).trans (heq_real_norm k).symm, fun w _ ↦
      (norm_sub_mulVec_bestEquidistantSol_eq V a ⟨0, hD 0⟩).trans_le
        (abs_det_augMatrix_div_sum_le_norm_sub V a ⟨0, hD 0⟩ w)⟩,
    ⟨heq_complex, fun w _ ↦ by
      rw [heq_complex.norm_sub_mulVec_eq 0]; simpa only [Function.comp_apply] using
        (heq_complex_norm 0).trans_le
          (abs_det_augMatrix_div_sum_le_norm_sub_complex V a ⟨0, hD 0⟩ w)⟩,
    isBestCoeff_bestEquidistantSol_of_exists_det_ne_zero V a ⟨0, hD 0⟩,
    chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero V a ⟨0, hD 0⟩⟩
  · ext i; simp only [bestEquidistantSol_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      hrad_alt, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_deletedRowResidual_eq V a j (hD j), ← sum_negOnePow_mul_comm, inv_div]
      field_simp [hX_abs, hS_pos.ne']
  · rw [hrad_alt, ← inv_div]; congr 1; rw [Finset.sum_div]; refine Finset.sum_congr rfl
      fun j _ ↦ by rw [abs_deletedRowResidual_eq V a j (hD j), ← sum_negOnePow_mul_comm, inv_div]

end BestEquidistantAndErrorFormula

end Papers.arxiv_2201_12301
