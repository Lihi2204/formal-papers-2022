module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Papers.arxiv_2204_04459.HankelBasic
public import TauCeti.LinearAlgebra.Matrix.Triangular

import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Reduced `(ρ, π)`-Form, Banded Elimination, and Principal-Submatrix Compatibility

Formalization under standard Lean axioms of the algorithmic `(ρ, π)`-reduction of square Hankel
matrices from Section 3.1 of Yiasemides (`arXiv:2204.04459v1`), reusing upstream
`Matrix.IsUpperUnitriangular` (`Lᵀ.IsUpperUnitriangular` for lower-unitriangular elimination
matrices) and `Matrix.leadingPrincipalSubmatrix`.

## Main declarations

* `Papers.«arxiv-2204.04459».vecLastNonzero`,
  `Papers.«arxiv-2204.04459».vecLastNonzero_transpose_mulVec`,
  `Papers.«arxiv-2204.04459».monicVecEquiv`,
  `Papers.«arxiv-2204.04459».lastNonzeroOneEquiv`:
  last-nonzero vector entry and lower-unitriangular congruence bijections.
* `Papers.«arxiv-2204.04459».hankelElim1`, `Papers.«arxiv-2204.04459».hankelRed1`,
  `Papers.«arxiv-2204.04459».hankelElim`, `Papers.«arxiv-2204.04459».hankelRed`,
  `Papers.«arxiv-2204.04459».hankelRed_smul_of_ne_zero`,
  `Papers.«arxiv-2204.04459».hankelRed1_structure`,
  `Papers.«arxiv-2204.04459».hankelRed1_eq_finBlockDiag2`,
  `Papers.«arxiv-2204.04459».hankelRed_eq_finBlockDiag2`,
  `Papers.«arxiv-2204.04459».hankelRed_leadingPrincipalSubmatrix`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 3.1, lines 527–637 and 926 (`Definition 3.1.1`): `hankelElim1`, `hankelRed1`,
    `hankelElim`, `hankelRed`, `hankelRed1_structure`, `hankelRed_eq_finBlockDiag2`,
    `hankelRed_leadingPrincipalSubmatrix`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2204_04459

/-! ### 1. Lower-Unitriangular Matrices (`Lᵀ.IsUpperUnitriangular`) and Last-Nonzero Invariance -/

section LowerUnitriangular

theorem isUpperUnitriangular_transpose_iff {R : Type*} [Zero R] [One R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} :
    Lᵀ.IsUpperUnitriangular ↔ (∀ i : Fin n, L i i = 1) ∧ ∀ i j : Fin n, i < j → L i j = 0 := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun ⟨hu, hd⟩ ↦ ⟨hd, fun i j hij ↦ hu hij⟩, fun ⟨hd, hl⟩ ↦ ⟨fun i j hij ↦ hl j i hij, hd⟩⟩

theorem isLowerTriangular_of_transpose_isUpperUnitriangular {R : Type*} [Zero R] [One R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular) : L.IsLowerTriangular :=
  fun _ _ hij ↦ hL.isUpperTriangular hij

theorem isUpperUnitriangular_transpose_one {R : Type*} [Zero R] [One R] {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R)ᵀ.IsUpperUnitriangular :=
  isUpperUnitriangular_transpose_iff.mpr
    ⟨fun _ ↦ Matrix.one_apply_eq _, fun _ _ h ↦ Matrix.one_apply_ne h.ne⟩

theorem det_eq_one_of_transpose_isUpperUnitriangular {R : Type*} [CommRing R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular) : L.det = 1 := by
  rw [← Matrix.det_transpose L]
  exact hL.det_eq_one

theorem isUnit_of_transpose_isUpperUnitriangular {R : Type*} [CommRing R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular) : IsUnit L := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eq_one_of_transpose_isUpperUnitriangular hL]
  exact isUnit_one

theorem isUpperUnitriangular_transpose_mul {R : Type*} [Semiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : Aᵀ.IsUpperUnitriangular)
    (hB : Bᵀ.IsUpperUnitriangular) : (A * B)ᵀ.IsUpperUnitriangular := by
  rw [isUpperUnitriangular_transpose_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [show A i i = 1 from hA.apply_diag i, show B i i = 1 from hB.apply_diag i, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hki | hik
      · rw [show B k i = 0 from hB.isUpperTriangular hki, mul_zero]
      · rw [show A i k = 0 from hA.isUpperTriangular hik, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge i k with hik | hki
    · rw [show A i k = 0 from hA.isUpperTriangular hik, zero_mul]
    · rw [show B k j = 0 from hB.isUpperTriangular (lt_of_le_of_lt hki hij), mul_zero]

theorem isUpperUnitriangular_transpose_finBlockDiag2 {R : Type*} [Zero R] [One R] {m r n : ℕ}
    (hmr : m + r = n) {A : Matrix (Fin m) (Fin m) R} {D : Matrix (Fin r) (Fin r) R}
    (hA : Aᵀ.IsUpperUnitriangular) (hD : Dᵀ.IsUpperUnitriangular) :
    (finBlockDiag2 hmr A D)ᵀ.IsUpperUnitriangular := by
  rw [isUpperUnitriangular_transpose_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [finBlockDiag2_apply]
    split_ifs with hi
    · exact hA.apply_diag _
    · exact hD.apply_diag _
  · rw [finBlockDiag2_apply]
    split_ifs with hi hj
    · exact hA.isUpperTriangular hij
    · rfl
    · rfl
    · exact hD.isUpperTriangular (by simpa [Fin.lt_def] using by omega :
        (⟨i.1 - m, by omega⟩ : Fin r) < ⟨j.1 - m, by omega⟩)

theorem isUpperUnitriangular_transpose_leadingPrincipalSubmatrix {R : Type*} [Zero R] [One R]
    {n k : ℕ} (hk : k ≤ n) {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular) :
    (L.leadingPrincipalSubmatrix hk)ᵀ.IsUpperUnitriangular := by
  rw [← Matrix.leadingPrincipalSubmatrix_transpose]
  exact hL.submatrix (Fin.strictMono_castLE hk)

/-- Leading principal submatrix of a congruence `L * A * Lᵀ` with lower-unitriangular `L`. -/
theorem leadingPrincipalSubmatrix_mul_mul_transpose {R : Type*} [Semiring R]
    {n k : ℕ} (hk : k ≤ n) {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular)
    (A : Matrix (Fin n) (Fin n) R) :
    (L * A * Lᵀ).leadingPrincipalSubmatrix hk =
      L.leadingPrincipalSubmatrix hk * A.leadingPrincipalSubmatrix hk *
        (L.leadingPrincipalSubmatrix hk)ᵀ := by
  rw [Matrix.leadingPrincipalSubmatrix_mul_mul_of_triangular
    (isLowerTriangular_of_transpose_isUpperUnitriangular hL) hL.isUpperTriangular hk,
    Matrix.leadingPrincipalSubmatrix_transpose]

/-- Congruence by a lower-unitriangular matrix preserves invertibility of all leading principal
submatrices. -/
theorem isUnit_leadingPrincipalSubmatrix_mul_mul_transpose {F : Type*} [Field F]
    {n k : ℕ} (hk : k ≤ n) {L : Matrix (Fin n) (Fin n) F} (hL : Lᵀ.IsUpperUnitriangular)
    (A : Matrix (Fin n) (Fin n) F) :
    IsUnit ((L * A * Lᵀ).leadingPrincipalSubmatrix hk) ↔
      IsUnit (A.leadingPrincipalSubmatrix hk) := by
  rw [leadingPrincipalSubmatrix_mul_mul_transpose hk hL]
  have hLk : IsUnit (L.leadingPrincipalSubmatrix hk).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_of_transpose_isUpperUnitriangular
        (isUpperUnitriangular_transpose_leadingPrincipalSubmatrix hk hL))
  have hLkt : IsUnit (L.leadingPrincipalSubmatrix hk)ᵀ.det := by
    simpa [Matrix.det_transpose] using hLk
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff,
    and_iff_left hLkt, IsUnit.mul_iff, and_iff_right hLk, ← Matrix.isUnit_iff_isUnit_det]

theorem strictHankelRho_mul_mul_transpose {F : Type*} [Field F] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) F} (hL : Lᵀ.IsUpperUnitriangular)
    (A : Matrix (Fin n) (Fin n) F) :
    strictHankelRho (L * A * Lᵀ) = strictHankelRho A :=
  strictHankelRho_congr fun _ hkn _ ↦
    isUnit_leadingPrincipalSubmatrix_mul_mul_transpose hkn.le hL A

theorem rank_mul_mul_transpose {F : Type*} [Field F] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) F} (hL : Lᵀ.IsUpperUnitriangular)
    (A : Matrix (Fin n) (Fin n) F) :
    (L * A * Lᵀ).rank = A.rank := by
  have hLdet : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_transpose_isUpperUnitriangular hL)
  have hL_left : (L * A).rank = A.rank := Matrix.rank_mul_eq_right_of_isUnit_det L A hLdet
  have h1 : (L * A * Lᵀ).rank = ((L * A * Lᵀ)ᵀ).rank := (Matrix.rank_transpose _).symm
  have h2 : (L * A * Lᵀ)ᵀ = L * (L * A)ᵀ := by
    rw [Matrix.transpose_mul (L * A) Lᵀ, Matrix.transpose_transpose]
  have h3 : (L * (L * A)ᵀ).rank = ((L * A)ᵀ).rank :=
    Matrix.rank_mul_eq_right_of_isUnit_det L _ hLdet
  rw [h1, h2, h3, Matrix.rank_transpose, hL_left]

theorem strictHankelPi_mul_mul_transpose {F : Type*} [Field F] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) F} (hL : Lᵀ.IsUpperUnitriangular)
    (A : Matrix (Fin n) (Fin n) F) :
    strictHankelPi (L * A * Lᵀ) = strictHankelPi A := by
  simp [strictHankelPi_def, rank_mul_mul_transpose hL, strictHankelRho_mul_mul_transpose hL]

/-- The last nonzero entry `ℓ(v)` of a vector `v : Fin n → R`, equal to `0` if `v = 0`. -/
noncomputable def vecLastNonzero {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) : R :=
  let _ := Classical.decEq R
  if h : ∃ k : Fin n, v k ≠ 0 then
    v ((Finset.univ.filter fun k : Fin n ↦ v k ≠ 0).max' (by
      obtain ⟨k, hk⟩ := h
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩))
  else 0

theorem vecLastNonzero_eq_zero_of_eq_zero {R : Type*} [Zero R] {n : ℕ} {v : Fin n → R}
    (hv : v = 0) : vecLastNonzero v = 0 := by
  have hno : ¬ ∃ k : Fin n, v k ≠ 0 := by simp [hv]
  simp [vecLastNonzero, hno]

/-- Explicit characterization of `vecLastNonzero v` when `v k ≠ 0` and all later entries
`i > k` vanish. -/
theorem vecLastNonzero_eq_of_lt_eq_zero {R : Type*} [Zero R] {n : ℕ} {v : Fin n → R}
    {k : Fin n} (hk : v k ≠ 0) (hvan : ∀ i : Fin n, k < i → v i = 0) :
    vecLastNonzero v = v k := by
  let _ := Classical.decEq R
  have hex : ∃ i : Fin n, v i ≠ 0 := ⟨k, hk⟩
  rw [vecLastNonzero, dite_eq_left hex]
  set s := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have hmax : s.max' hs = k := by
    refine le_antisymm ?_ (Finset.le_max' s k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
    rw [Finset.max'_le_iff]
    intro i hi
    by_contra hgt
    exact (Finset.mem_filter.mp hi).2 (hvan i (lt_of_not_ge hgt))
  congr 1

/-- Every nonzero vector `v : Fin n → R` has a unique last nonzero index `k` with `v k ≠ 0` and
`∀ i > k, v i = 0`, at which `vecLastNonzero v = v k`. -/
theorem exists_last_nonzero_index {R : Type*} [Zero R] {n : ℕ} {v : Fin n → R} (hv : v ≠ 0) :
    ∃ k : Fin n, v k ≠ 0 ∧ (∀ i : Fin n, k < i → v i = 0) ∧ vecLastNonzero v = v k := by
  let _ := Classical.decEq R
  have hex : ∃ k : Fin n, v k ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv (funext hno)
  set s := Finset.univ.filter fun k : Fin n ↦ v k ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k := s.max' hs
  have hk_ne : v k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hk_van : ∀ i : Fin n, k < i → v i = 0 := by
    intro i hi
    by_contra hvi
    have hle := Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
    exact absurd (lt_of_lt_of_le hi hle) (lt_irrefl _)
  exact ⟨k, hk_ne, hk_van, vecLastNonzero_eq_of_lt_eq_zero hk_ne hk_van⟩

/-- Multiplication by the transpose `Lᵀ` of a lower-unitriangular matrix `L` preserves the
last nonzero coordinate `vecLastNonzero` of every vector `v : Fin n → R`. -/
theorem vecLastNonzero_transpose_mulVec {R : Type*} [Semiring R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular) (v : Fin n → R) :
    vecLastNonzero (Lᵀ *ᵥ v) = vecLastNonzero v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [vecLastNonzero_eq_zero_of_eq_zero]
  obtain ⟨k, hk_ne, hk_van, hlast⟩ := exists_last_nonzero_index hv
  have hLTk : (Lᵀ *ᵥ v) k = v k := by
    change (∑ j : Fin n, Lᵀ k j * v j) = v k
    rw [Finset.sum_eq_single k]
    · rw [hL.apply_diag, one_mul]
    · intro j _ hjk
      rcases lt_or_gt_of_ne hjk with hjk_lt | hkj_lt
      · rw [hL.isUpperTriangular hjk_lt, zero_mul]
      · simp [hk_van j hkj_lt]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  have hLT_van : ∀ i : Fin n, k < i → (Lᵀ *ᵥ v) i = 0 := by
    intro i hi
    change (∑ j : Fin n, Lᵀ i j * v j) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases le_or_gt j k with hjk | hkj
    · rw [hL.isUpperTriangular (lt_of_le_of_lt hjk hi), zero_mul]
    · simp [hk_van j hkj]
  rw [hlast, vecLastNonzero_eq_of_lt_eq_zero (by simpa [hLTk] using hk_ne) hLT_van, hLTk]

/-- Multiplication by `Lᵀ` preserves the last coordinate `v (Fin.last n)`. -/
theorem transpose_mulVec_last {R : Type*} [Semiring R] {n : ℕ}
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hL : Lᵀ.IsUpperUnitriangular)
    (v : Fin (n + 1) → R) :
    (Lᵀ *ᵥ v) (Fin.last n) = v (Fin.last n) := by
  change (∑ j : Fin (n + 1), Lᵀ (Fin.last n) j * v j) = v (Fin.last n)
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [hL.apply_diag, one_mul]
  · intro j _ hj
    have hj_lt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) hj
    rw [show Lᵀ (Fin.last n) j = 0 from hL.isUpperTriangular hj_lt, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ (Fin.last n)) h

/-- Linear equivalence induced by `Lᵀ *ᵥ ·` for a lower-unitriangular matrix `L` over a
commutative ring. -/
noncomputable def transposeMulVecEquiv {R : Type*} [CommRing R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular) :
    (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  let _ : Invertible Lᵀ := Matrix.invertibleOfIsUnitDet Lᵀ (by
    rw [hL.det_eq_one]; exact isUnit_one)
  Matrix.toLinearEquiv' Lᵀ inferInstance

theorem transposeMulVecEquiv_apply {R : Type*} [CommRing R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular) (v : Fin n → R) :
    transposeMulVecEquiv hL v = Lᵀ *ᵥ v := by
  simp [transposeMulVecEquiv]
  rfl

/-- Bijection on monic `(n + 1)`-vectors `{v | v (Fin.last n) = 1}` induced by `Lᵀ *ᵥ ·`. -/
noncomputable def monicVecEquiv {R : Type*} [CommRing R] {n : ℕ}
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hL : Lᵀ.IsUpperUnitriangular) :
    {v : Fin (n + 1) → R // v (Fin.last n) = 1} ≃
      {v : Fin (n + 1) → R // v (Fin.last n) = 1} where
  toFun v := ⟨transposeMulVecEquiv hL v.1, by
    rw [transposeMulVecEquiv_apply hL, transpose_mulVec_last hL, v.2]⟩
  invFun v := ⟨(transposeMulVecEquiv hL).symm v.1, by
    have h1 := transpose_mulVec_last hL ((transposeMulVecEquiv hL).symm v.1)
    rw [← transposeMulVecEquiv_apply hL, LinearEquiv.apply_symm_apply, v.2] at h1
    exact h1.symm⟩
  left_inv v := Subtype.ext ((transposeMulVecEquiv hL).symm_apply_apply v.1)
  right_inv v := Subtype.ext ((transposeMulVecEquiv hL).apply_symm_apply v.1)

/-- Bijection on vectors `{v : Fin n → R | vecLastNonzero v = 1}` induced by `Lᵀ *ᵥ ·`. -/
noncomputable def lastNonzeroOneEquiv {R : Type*} [CommRing R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular) :
    {v : Fin n → R // vecLastNonzero v = 1} ≃ {v : Fin n → R // vecLastNonzero v = 1} where
  toFun v := ⟨transposeMulVecEquiv hL v.1, by
    rw [transposeMulVecEquiv_apply hL, vecLastNonzero_transpose_mulVec hL, v.2]⟩
  invFun v := ⟨(transposeMulVecEquiv hL).symm v.1, by
    have h1 := vecLastNonzero_transpose_mulVec hL ((transposeMulVecEquiv hL).symm v.1)
    rw [← transposeMulVecEquiv_apply hL, LinearEquiv.apply_symm_apply, v.2] at h1
    exact h1.symm⟩
  left_inv v := Subtype.ext ((transposeMulVecEquiv hL).symm_apply_apply v.1)
  right_inv v := Subtype.ext ((transposeMulVecEquiv hL).apply_symm_apply v.1)

end LowerUnitriangular

/-! ### 2. Stage-1 banded elimination and iterative reduced `(ρ, π)`-form -/

section HankelReduction

variable {F : Type*} [Field F]

/-- The Stage-1 elimination vector `x = H[ρ₁; ρ₁]⁻¹ *ᵥ (α_{ρ₁}, …, α_{2ρ₁ - 1})` when
`0 < strictHankelRho H`. Returns `0` if `strictHankelRho H = 0`. -/
noncomputable def hankelElimVec {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    Fin (strictHankelRho H) → F :=
  (H.leadingPrincipalSubmatrix (strictHankelRho_le H))⁻¹ *ᵥ
    fun j : Fin (strictHankelRho H) ↦ hankelSeq H (strictHankelRho H + j.1)

theorem hankelElimVec_def {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    hankelElimVec H = (H.leadingPrincipalSubmatrix (strictHankelRho_le H))⁻¹ *ᵥ
      fun j : Fin (strictHankelRho H) ↦ hankelSeq H (strictHankelRho H + j.1) := rfl

/-- Stage-1 banded lower-unitriangular elimination matrix `E₁(H)` of a square matrix `H`. -/
noncomputable def hankelElim1 {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  if _ : strictHankelRho H = 0 then 1
  else
    let ρ := strictHankelRho H
    let x := hankelElimVec H
    Matrix.of fun (i k : Fin n) ↦
      if i = k then 1
      else if _ : ρ ≤ i.1 ∧ i.1 - ρ ≤ k.1 ∧ k.1 < i.1 then
        -x ⟨k.1 - (i.1 - ρ), by omega⟩
      else 0

theorem hankelElim1_def {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    hankelElim1 H =
      if _ : strictHankelRho H = 0 then 1
      else
        let ρ := strictHankelRho H
        let x := hankelElimVec H
        Matrix.of fun (i k : Fin n) ↦
          if i = k then 1
          else if _ : ρ ≤ i.1 ∧ i.1 - ρ ≤ k.1 ∧ k.1 < i.1 then
            -x ⟨k.1 - (i.1 - ρ), by omega⟩
          else 0 := rfl

/-- Stage-1 `(ρ, π)`-reduced form `Red₁(H) := E₁(H) * H * (E₁(H))ᵀ`. -/
noncomputable def hankelRed1 {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  hankelElim1 H * H * (hankelElim1 H)ᵀ

theorem hankelRed1_def {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    hankelRed1 H = hankelElim1 H * H * (hankelElim1 H)ᵀ := rfl

theorem isUpperUnitriangular_transpose_hankelElim1 {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    (hankelElim1 H)ᵀ.IsUpperUnitriangular := by
  rw [hankelElim1_def]
  split_ifs with hρ
  · exact isUpperUnitriangular_transpose_one
  · rw [isUpperUnitriangular_transpose_iff]
    refine ⟨fun i ↦ by simp, fun i k hik ↦ ?_⟩
    simp only [Matrix.of_apply]
    split_ifs with heq hband
    · exfalso; exact hik.ne heq
    · exfalso; have : i.1 < k.1 := hik; omega
    · rfl

/-- Recursive cumulative lower-unitriangular elimination matrix `E(H)` for `Red(H)`. -/
noncomputable def hankelElim : {n : ℕ} → Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F
  | 0, _ => 1
  | n + 1, H =>
    if _ : strictHankelRho H = 0 then 1
    else
      have hlt : strictHankelRho H < n + 1 := strictHankelRho_lt (Nat.succ_pos n) H
      let Esub := hankelElim (H.leadingPrincipalSubmatrix hlt.le)
      finBlockDiag2 (Nat.add_sub_of_le hlt.le) Esub 1 * hankelElim1 H
termination_by n _ => n

theorem hankelElim_succ_def {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    hankelElim H =
      if _ : strictHankelRho H = 0 then 1
      else
        have hlt : strictHankelRho H < n + 1 := strictHankelRho_lt (Nat.succ_pos n) H
        let Esub := hankelElim (H.leadingPrincipalSubmatrix hlt.le)
        finBlockDiag2 (Nat.add_sub_of_le hlt.le) Esub 1 * hankelElim1 H := by
  rw [hankelElim]

/-- Iterative reduced `(ρ, π)`-form `Red(H) := E(H) * H * (E(H))ᵀ`. -/
noncomputable def hankelRed {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  hankelElim H * H * (hankelElim H)ᵀ

theorem hankelRed_def {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    hankelRed H = hankelElim H * H * (hankelElim H)ᵀ := rfl

@[simp]
theorem hankelElim_of_strictHankelRho_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) F}
    (hρ : strictHankelRho H = 0) : hankelElim H = 1 := by
  cases n with
  | zero => rw [hankelElim]
  | succ m => simp [hankelElim, hρ]

@[simp]
theorem hankelRed_of_strictHankelRho_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) F}
    (hρ : strictHankelRho H = 0) : hankelRed H = H := by
  simp [hankelRed, hankelElim_of_strictHankelRho_eq_zero hρ]

theorem isUpperUnitriangular_transpose_hankelElim :
    ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) F), (hankelElim H)ᵀ.IsUpperUnitriangular
  | 0, H => by
    rw [hankelElim_of_strictHankelRho_eq_zero (strictHankelRho_of_le_one (by omega) H)]
    exact isUpperUnitriangular_transpose_one
  | n + 1, H => by
    rw [hankelElim]
    split_ifs with hρ
    · exact isUpperUnitriangular_transpose_one
    · have hlt : strictHankelRho H < n + 1 := strictHankelRho_lt (Nat.succ_pos n) H
      have hsub := isUpperUnitriangular_transpose_hankelElim (H.leadingPrincipalSubmatrix hlt.le)
      exact isUpperUnitriangular_transpose_mul
        (isUpperUnitriangular_transpose_finBlockDiag2 _ hsub
          isUpperUnitriangular_transpose_one)
        (isUpperUnitriangular_transpose_hankelElim1 H)
termination_by n _ => n

theorem isUnit_hankelElim1 {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    IsUnit (hankelElim1 H) :=
  isUnit_of_transpose_isUpperUnitriangular (isUpperUnitriangular_transpose_hankelElim1 H)

theorem isUnit_hankelElim {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    IsUnit (hankelElim H) :=
  isUnit_of_transpose_isUpperUnitriangular (isUpperUnitriangular_transpose_hankelElim H)

private theorem isUnit_leadingPrincipalSubmatrix_of_eq {n r : ℕ} (hr : r ≤ n)
    {H : Matrix (Fin n) (Fin n) F} (hH_eq : strictHankelRho H = r) (hr_pos : 0 < r) :
    IsUnit (H.leadingPrincipalSubmatrix hr) := by
  have hu := isUnit_leadingPrincipalSubmatrix_strictHankelRho (hH_eq ▸ hr_pos)
  have haux : ∀ {r' : ℕ} (hr' : r' ≤ n), r' = r → IsUnit (H.leadingPrincipalSubmatrix hr') →
      IsUnit (H.leadingPrincipalSubmatrix hr) := by
    intro r' hr' heq; subst heq; exact id
  exact haux (strictHankelRho_le H) hH_eq hu

private theorem hankelElimVec_congr_rho {n : ℕ} {γ : F} (hγ : γ ≠ 0)
    (H : Matrix (Fin n) (Fin n) F) (r : ℕ) (hr : r ≤ n) (hr_eq : strictHankelRho (γ • H) = r)
    (hH_eq : strictHankelRho H = r) :
    (fun i : Fin r ↦ hankelElimVec (γ • H) (Fin.cast hr_eq.symm i)) =
      fun i : Fin r ↦ hankelElimVec H (Fin.cast hH_eq.symm i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · ext i; exact Fin.elim0 i
  · have hn : 0 < n :=
      Nat.zero_lt_of_lt (strictHankelRho_lt_of_pos (hr_eq ▸ hr_pos))
    have hu_H : IsUnit (H.leadingPrincipalSubmatrix hr) :=
      isUnit_leadingPrincipalSubmatrix_of_eq hr hH_eq hr_pos
    have hinv : (γ • H.leadingPrincipalSubmatrix hr)⁻¹ =
        γ⁻¹ • (H.leadingPrincipalSubmatrix hr)⁻¹ := by
      have hdet_H : IsUnit (H.leadingPrincipalSubmatrix hr).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hu_H
      have hdet_gH : IsUnit (γ • H.leadingPrincipalSubmatrix hr).det := by
        rw [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
        exact mul_ne_zero (pow_ne_zero _ hγ) (isUnit_iff_ne_zero.mp hdet_H)
      have _ : Invertible (H.leadingPrincipalSubmatrix hr) := Matrix.invertibleOfIsUnitDet _ hdet_H
      have _ : Invertible (γ • H.leadingPrincipalSubmatrix hr) :=
        Matrix.invertibleOfIsUnitDet _ hdet_gH
      rw [← Matrix.invOf_eq_nonsing_inv, ← Matrix.invOf_eq_nonsing_inv]
      refine invOf_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm γ γ⁻¹, inv_mul_cancel₀ hγ,
        one_smul, mul_invOf_self]
    have hlhs : (fun i : Fin r ↦ hankelElimVec (γ • H) (Fin.cast hr_eq.symm i)) =
        (γ • H.leadingPrincipalSubmatrix hr)⁻¹ *ᵥ
          fun j : Fin r ↦ hankelSeq (γ • H) (r + j.1) := by
      subst hr_eq; rfl
    have hrhs : (fun i : Fin r ↦ hankelElimVec H (Fin.cast hH_eq.symm i)) =
        (H.leadingPrincipalSubmatrix hr)⁻¹ *ᵥ fun j : Fin r ↦ hankelSeq H (r + j.1) := by
      subst hH_eq; rfl
    rw [hlhs, hrhs, hinv]
    have hseq : (fun j : Fin r ↦ hankelSeq (γ • H) (r + j.1)) =
        γ • fun j : Fin r ↦ hankelSeq H (r + j.1) := by
      ext j
      simp only [hankelSeq_def, hn, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hseq]
    ext i
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hγ, one_mul]

private theorem hankelElim1_eq_of_ne_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) F}
    (hρ_ne : strictHankelRho H ≠ 0) :
    hankelElim1 H = Matrix.of fun (i k : Fin n) ↦
      if i = k then 1
      else if _ : strictHankelRho H ≤ i.1 ∧ i.1 - strictHankelRho H ≤ k.1 ∧ k.1 < i.1 then
        -hankelElimVec H ⟨k.1 - (i.1 - strictHankelRho H), by omega⟩
      else 0 := by
  rw [hankelElim1, dite_eq_right (fun h ↦ absurd h hρ_ne)]

theorem hankelElim1_smul_of_ne_zero {n : ℕ} {γ : F} (hγ : γ ≠ 0)
    (H : Matrix (Fin n) (Fin n) F) :
    hankelElim1 (γ • H) = hankelElim1 H := by
  have hρ : strictHankelRho (γ • H) = strictHankelRho H := strictHankelRho_smul_of_ne_zero hγ H
  have hvec := hankelElimVec_congr_rho hγ H (strictHankelRho H) (strictHankelRho_le H) hρ rfl
  rcases eq_or_ne (strictHankelRho H) 0 with h0 | hne
  · simp [hankelElim1, hρ, h0]
  · rw [hankelElim1_eq_of_ne_zero (hρ ▸ hne), hankelElim1_eq_of_ne_zero hne]
    ext i k
    simp only [Matrix.of_apply]
    by_cases hik : i = k
    · simp [hik]
    · simp only [hik, ↓reduceIte]
      by_cases hg1 : strictHankelRho (γ • H) ≤ i.1 ∧ i.1 - strictHankelRho (γ • H) ≤ k.1 ∧
          k.1 < i.1
      · have hg2 : strictHankelRho H ≤ i.1 ∧ i.1 - strictHankelRho H ≤ k.1 ∧ k.1 < i.1 :=
          hρ ▸ hg1
        rw [dite_eq_left hg1, dite_eq_left hg2]
        congr 1
        have harg : (⟨k.1 - (i.1 - strictHankelRho (γ • H)), by omega⟩ :
            Fin (strictHankelRho (γ • H))) =
            Fin.cast hρ.symm ⟨k.1 - (i.1 - strictHankelRho H), by omega⟩ := by
          ext; simp [hρ]
        rw [harg]
        exact congrFun hvec ⟨k.1 - (i.1 - strictHankelRho H), by omega⟩
      · have hg2 : ¬ (strictHankelRho H ≤ i.1 ∧ i.1 - strictHankelRho H ≤ k.1 ∧ k.1 < i.1) :=
          hρ ▸ hg1
        rw [dite_eq_right hg1, dite_eq_right hg2]

private theorem hankelElim_blockDiag_congr {n : ℕ} {γ : F}
    (ih : ∀ {m : ℕ} (_ : m < n) (M : Matrix (Fin m) (Fin m) F),
      hankelElim (γ • M) = hankelElim M)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < n) (hr₂ : r₂ < n) (heq : r₁ = r₂)
    (H : Matrix (Fin n) (Fin n) F) :
    finBlockDiag2 (Nat.add_sub_of_le hr₁.le)
        (hankelElim ((γ • H).leadingPrincipalSubmatrix hr₁.le)) 1 =
      finBlockDiag2 (Nat.add_sub_of_le hr₂.le)
        (hankelElim (H.leadingPrincipalSubmatrix hr₂.le)) 1 := by
  subst heq
  change finBlockDiag2 _ (hankelElim (γ • H.leadingPrincipalSubmatrix hr₁.le)) 1 = _
  rw [ih hr₁]

private theorem hankelElim_eq_of_pos {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hρ : strictHankelRho H ≠ 0) :
    hankelElim H =
      finBlockDiag2 (Nat.add_sub_of_le (strictHankelRho_lt (Nat.succ_pos m) H).le)
        (hankelElim (H.leadingPrincipalSubmatrix
          (strictHankelRho_lt (Nat.succ_pos m) H).le)) 1 * hankelElim1 H := by
  rw [hankelElim, dite_eq_right (fun h ↦ absurd h hρ)]

theorem hankelElim_smul_of_ne_zero :
    ∀ {n : ℕ} {γ : F} (_ : γ ≠ 0) (H : Matrix (Fin n) (Fin n) F),
      hankelElim (γ • H) = hankelElim H
  | 0, γ, hγ, H => by
    rw [hankelElim_of_strictHankelRho_eq_zero (strictHankelRho_of_le_one (by omega) (γ • H)),
      hankelElim_of_strictHankelRho_eq_zero (strictHankelRho_of_le_one (by omega) H)]
  | n + 1, γ, hγ, H => by
    have hρ : strictHankelRho (γ • H) = strictHankelRho H := strictHankelRho_smul_of_ne_zero hγ H
    rcases eq_or_ne (strictHankelRho H) 0 with h0 | hne
    · rw [hankelElim_of_strictHankelRho_eq_zero (hρ.trans h0),
        hankelElim_of_strictHankelRho_eq_zero h0]
    · rw [hankelElim_eq_of_pos (hρ ▸ hne), hankelElim_eq_of_pos hne,
        hankelElim1_smul_of_ne_zero hγ H]
      congr 1
      exact hankelElim_blockDiag_congr (fun {_} _ M ↦ hankelElim_smul_of_ne_zero hγ M)
        (strictHankelRho_lt (Nat.succ_pos n) (γ • H)) (strictHankelRho_lt (Nat.succ_pos n) H)
        hρ H
termination_by n _ _ _ => n

/-- Nonzero scalar equivariance `hankelRed (γ • H) = γ • hankelRed H`. -/
theorem hankelRed_smul_of_ne_zero {n : ℕ} {γ : F} (hγ : γ ≠ 0)
    (H : Matrix (Fin n) (Fin n) F) :
    hankelRed (γ • H) = γ • hankelRed H := by
  rw [hankelRed, hankelElim_smul_of_ne_zero hγ H, hankelRed,
    Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem hankelRed_neg {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    hankelRed (-H) = -hankelRed H := by
  rw [← neg_one_smul F H, hankelRed_smul_of_ne_zero (neg_ne_zero.mpr one_ne_zero), neg_one_smul]

/-- **Stage-1 block decomposition and two-sided convolution**: for a Hankel matrix `H` with
`1 ≤ ρ₁ := strictHankelRho H`, `hankelRed1 H` equals
`finBlockDiag2 _ (H.leadingPrincipalSubmatrix hρn) H₁`, where `H₁` is an `(n - ρ₁) × (n - ρ₁)`
Hankel matrix with `strictHankelRho H₁ = 0` and `strictHankelPi H₁ = strictHankelPi H`, given
explicitly by the two-sided convolution `(H₁)_{r, s} = ∑ u, ∑ v, c_u * c_v * α_{r + s + u + v}`. -/
theorem hankelRed1_structure {n : ℕ} {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) (hρ : 0 < strictHankelRho H) :
    let ρ₁ := strictHankelRho H
    let hρn : ρ₁ ≤ n := (strictHankelRho_le H)
    let H₁ := bottomRightSubmatrix (n - ρ₁) (Nat.sub_le _ _) (hankelRed1 H)
    let c : Fin (ρ₁ + 1) → F := fun u ↦
      if hu : u.1 < ρ₁ then -(hankelElimVec H ⟨u.1, hu⟩) else 1
    hankelRed1 H = finBlockDiag2 (Nat.add_sub_of_le hρn) (H.leadingPrincipalSubmatrix hρn) H₁ ∧
      H₁.IsHankelMatrix ∧
      (∀ r s : Fin (n - ρ₁),
        H₁ r s = ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
          c u * c v * hankelSeq H (r.1 + s.1 + u.1 + v.1)) ∧
      strictHankelRho H₁ = 0 ∧
      strictHankelPi H₁ = strictHankelPi H := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt (strictHankelRho_lt_of_pos hρ)
  let ρ₁ := strictHankelRho H
  have hρn : ρ₁ ≤ n := (strictHankelRho_le H)
  let E₁ := hankelElim1 H
  let x := hankelElimVec H
  let c : Fin (ρ₁ + 1) → F := fun u ↦ if hu : u.1 < ρ₁ then -x ⟨u.1, hu⟩ else 1
  have hρ_ne : strictHankelRho H ≠ 0 := hρ.ne'
  have hE₁_eq := hankelElim1_eq_of_ne_zero hρ_ne
  have hE₁_top : ∀ (i : Fin n), i.1 < ρ₁ → ∀ (k : Fin n), E₁ i k = if i = k then 1 else 0 := by
    intro i hi k
    rw [show E₁ = hankelElim1 H from rfl, hE₁_eq, Matrix.of_apply]
    split_ifs with hik hk
    · rfl
    · exfalso; omega
    · rfl
  have hE₁_bot : ∀ (r : Fin (n - ρ₁)) (k : Fin n),
      E₁ ⟨ρ₁ + r.1, by omega⟩ k =
        if _ : r.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + r.1 then
          if hlt : k.1 - r.1 < ρ₁ then -x ⟨k.1 - r.1, hlt⟩ else 1
        else 0 := by
    intro r k
    rw [show E₁ = hankelElim1 H from rfl, hE₁_eq, Matrix.of_apply]
    by_cases heq : (⟨ρ₁ + r.1, by omega⟩ : Fin n) = k
    · have hkeq : k.1 = ρ₁ + r.1 := (congrArg Fin.val heq).symm
      rw [ite_eq_left heq, dite_eq_left ⟨by omega, by omega⟩, dite_eq_right (by omega)]
    · rw [ite_eq_right heq]
      by_cases hband : r.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + r.1
      · have hkeq : k.1 ≠ ρ₁ + r.1 := fun h ↦ heq (Fin.ext h.symm)
        have hlt_kr : k.1 - r.1 < ρ₁ := by omega
        have hband1 : strictHankelRho H ≤ (⟨ρ₁ + r.1, by omega⟩ : Fin n).1 ∧
            (⟨ρ₁ + r.1, by omega⟩ : Fin n).1 - strictHankelRho H ≤ k.1 ∧
            k.1 < (⟨ρ₁ + r.1, by omega⟩ : Fin n).1 := by
          change ρ₁ ≤ ρ₁ + r.1 ∧ ρ₁ + r.1 - ρ₁ ≤ k.1 ∧ k.1 < ρ₁ + r.1; omega
        rw [dite_eq_left hband1, dite_eq_left hband, dite_eq_left hlt_kr]
        congr 2; ext; simp [ρ₁]
      · have hband1 : ¬ (strictHankelRho H ≤ (⟨ρ₁ + r.1, by omega⟩ : Fin n).1 ∧
            (⟨ρ₁ + r.1, by omega⟩ : Fin n).1 - strictHankelRho H ≤ k.1 ∧
            k.1 < (⟨ρ₁ + r.1, by omega⟩ : Fin n).1) := by
          change ¬ (ρ₁ ≤ ρ₁ + r.1 ∧ ρ₁ + r.1 - ρ₁ ≤ k.1 ∧ k.1 < ρ₁ + r.1); omega
        rw [dite_eq_right hband1, dite_eq_right hband]
  let α := hankelSeq H
  have hH_eq : H = Matrix.hankelOfSeq n n α := isHankelMatrix_eq_hankelOfSeq_hankelSeq hH
  let β : ℕ → F := fun s ↦ ∑ u : Fin (ρ₁ + 1), c u * α (s + u.1)
  have hEH_top : ∀ (i : Fin n), i.1 < ρ₁ → ∀ (j : Fin n), (E₁ * H) i j = H i j := by
    intro i hi j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hE₁_top i hi i]
    · intro k _ hki
      simp [hE₁_top i hi k, hki.symm]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hEH_bot : ∀ (r : Fin (n - ρ₁)) (j : Fin n),
      (E₁ * H) ⟨ρ₁ + r.1, by omega⟩ j = β (r.1 + j.1) := by
    intro r j
    rw [Matrix.mul_apply]
    let f : Fin (ρ₁ + 1) → Fin n := fun u ↦ ⟨r.1 + u.1, by omega⟩
    have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp [f] at this; omega
    have hout : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        k ∉ Finset.univ.image f → E₁ ⟨ρ₁ + r.1, by omega⟩ k * H k j = 0 := by
      intro k _ hk
      rw [hE₁_bot]
      have hnot : ¬ (r.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + r.1) := by
        intro ⟨h1, h2⟩
        exact hk (Finset.mem_image.mpr ⟨⟨k.1 - r.1, by omega⟩, Finset.mem_univ _,
          by ext; dsimp [f]; omega⟩)
      simp [hnot]
    rw [← Finset.sum_subset (Finset.subset_univ _) hout,
      Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hE_u : E₁ ⟨ρ₁ + r.1, by omega⟩ (f u) = c u := by
      rw [hE₁_bot]
      have h1 : r.1 ≤ (f u).1 := by dsimp [f]; omega
      have h2 : (f u).1 ≤ ρ₁ + r.1 := by dsimp [f]; omega
      simp only [h1, h2, and_self, ↓reduceDIte]
      by_cases hu : u.1 < ρ₁
      · have hu' : (f u).1 - r.1 < ρ₁ := by dsimp [f]; omega
        simp only [hu', c, hu, ↓reduceDIte]; congr 2; ext; dsimp [f]; omega
      · have hu' : ¬ (f u).1 - r.1 < ρ₁ := by dsimp [f]; omega
        simp [hu', c, hu]
    rw [hE_u, hH_eq, Matrix.hankelOfSeq_apply]
    simp only [f]
    ring_nf
  have hβ_init : ∀ j < ρ₁, β j = 0 := by
    intro j hj
    have hA_unit : IsUnit (H.leadingPrincipalSubmatrix hρn) :=
      isUnit_leadingPrincipalSubmatrix_strictHankelRho hρ
    have hmulVec : (H.leadingPrincipalSubmatrix hρn) *ᵥ x =
        fun i : Fin ρ₁ ↦ α (ρ₁ + i.1) := by
      have _ : Invertible (H.leadingPrincipalSubmatrix hρn) :=
        Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
      change (H.leadingPrincipalSubmatrix hρn) *ᵥ ((H.leadingPrincipalSubmatrix hρn)⁻¹ *ᵥ _) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit), Matrix.one_mulVec]
    have hj_eq := congrFun hmulVec ⟨j, hj⟩
    change (∑ u : Fin ρ₁, (H.leadingPrincipalSubmatrix hρn) ⟨j, hj⟩ u * x u) = α (ρ₁ + j) at hj_eq
    have hsum_split : β j =
        (∑ u : Fin ρ₁, -x u * α (j + u.1)) + α (ρ₁ + j) := by
      simp only [β, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.add_comm j ρ₁]
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [c, u.2]
      · simp [c]
    rw [hsum_split]
    have hdot : ∑ u : Fin ρ₁, x u * α (j + u.1) = α (ρ₁ + j) := by
      rw [← hj_eq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.leadingPrincipalSubmatrix_apply, hH_eq, Matrix.hankelOfSeq_apply,
        Fin.val_castLE, Fin.val_castLE, mul_comm]
    calc
      (∑ u : Fin ρ₁, -x u * α (j + u.1)) + α (ρ₁ + j)
          = -(∑ u : Fin ρ₁, x u * α (j + u.1)) + α (ρ₁ + j) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      _ = -α (ρ₁ + j) + α (ρ₁ + j) := by rw [hdot]
      _ = 0 := neg_add_cancel _
  have hβ_all : ∀ s < n - 1, β s = 0 := by
    by_contra hno
    push Not at hno
    let m₀ := Nat.find hno
    have hm₀_spec : m₀ < n - 1 ∧ β m₀ ≠ 0 := Nat.find_spec hno
    have hm₀_min : ∀ s < m₀, β s = 0 := fun s hs ↦ by
      have hnot := Nat.find_min hno hs
      have hlt : s < n - 1 := lt_trans hs hm₀_spec.1
      tauto
    have hm₀_ge : ρ₁ ≤ m₀ := by
      by_contra hlt
      exact hm₀_spec.2 (hβ_init m₀ (Nat.lt_of_not_ge hlt))
    let k₀ := m₀ + 1
    have hk₀_gt : ρ₁ < k₀ := by omega
    have hk₀_lt : k₀ < n := by omega
    let M₀ := E₁.leadingPrincipalSubmatrix hk₀_lt.le * H.leadingPrincipalSubmatrix hk₀_lt.le
    have hM₀_eq : M₀ = (E₁ * H).leadingPrincipalSubmatrix hk₀_lt.le :=
      ((isLowerTriangular_of_transpose_isUpperUnitriangular
        (isUpperUnitriangular_transpose_hankelElim1 H)).leadingPrincipalSubmatrix_mul H
        hk₀_lt.le).symm
    have hM₀_bl : ∀ (r : Fin (k₀ - ρ₁)) (j : Fin ρ₁),
        M₀ ⟨ρ₁ + r.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
      intro r j
      rw [hM₀_eq, Matrix.leadingPrincipalSubmatrix_apply]
      have hval := hEH_bot ⟨r.1, by omega⟩ ⟨j.1, by omega⟩
      dsimp at hval ⊢
      rw [hval]
      exact hm₀_min (r.1 + j.1) (by omega)
    let B₀ := bottomRightSubmatrix (k₀ - ρ₁) (Nat.sub_le _ _) M₀
    have hB₀_entry : ∀ (u v : Fin (k₀ - ρ₁)), B₀ u v = β (u.1 + (ρ₁ + v.1)) := by
      intro u v
      change M₀ ⟨k₀ - (k₀ - ρ₁) + u.1, _⟩ ⟨k₀ - (k₀ - ρ₁) + v.1, _⟩ = _
      rw [hM₀_eq, Matrix.leadingPrincipalSubmatrix_apply]
      have hsub : k₀ - (k₀ - ρ₁) = ρ₁ := by omega
      have e1 : Fin.castLE hk₀_lt.le ⟨k₀ - (k₀ - ρ₁) + u.1, by omega⟩ =
          ⟨ρ₁ + u.1, by omega⟩ := by ext; simp [hsub]
      have e2 : Fin.castLE hk₀_lt.le ⟨k₀ - (k₀ - ρ₁) + v.1, by omega⟩ =
          ⟨ρ₁ + v.1, by omega⟩ := by ext; simp [hsub]
      rw [e1, e2]
      exact hEH_bot ⟨u.1, by omega⟩ ⟨ρ₁ + v.1, by omega⟩
    have hB₀_skew : IsLowerSkewTriangularHankel B₀ := by
      rw [isLowerSkewTriangularHankel_iff_mainSkewDiagEntry]
      refine ⟨by omega, fun u u' v v' h ↦ ?_, fun u v huv ↦ ?_, ?_⟩
      · rw [hB₀_entry u v, hB₀_entry u' v']
        have hsum : u.1 + (ρ₁ + v.1) = u'.1 + (ρ₁ + v'.1) := by omega
        rw [hsum]
      · rw [hB₀_entry u v]
        exact hm₀_min (u.1 + (ρ₁ + v.1)) (by omega)
      · rw [mainSkewDiagEntry_of_pos (by omega), hB₀_entry]
        have hidx : (0 : ℕ) + (ρ₁ + (k₀ - ρ₁ - 1)) = m₀ := by omega
        simpa [hidx] using hm₀_spec.2
    let e : Fin ρ₁ ⊕ Fin (k₀ - ρ₁) ≃ Fin k₀ :=
      finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hk₀_gt.le)).toEquiv
    have hM₀_blocks : M₀.reindex e.symm e.symm =
        Matrix.fromBlocks (H.leadingPrincipalSubmatrix hρn)
          (Matrix.of fun i j ↦ M₀ ⟨i.1, by omega⟩ ⟨ρ₁ + j.1, by omega⟩) 0 B₀ := by
      ext (i | i) (j | j)
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₁, e,
          Equiv.trans_apply, finSumFinEquiv_apply_left]
        rw [hM₀_eq, Matrix.leadingPrincipalSubmatrix_apply]
        have he1 : Fin.castLE hk₀_lt.le
            ((Fin.castOrderIso (Nat.add_sub_of_le hk₀_gt.le)).toEquiv (Fin.castAdd (k₀ - ρ₁) i)) =
            ⟨i.1, by omega⟩ := by ext; simp
        have he2 : Fin.castLE hk₀_lt.le
            ((Fin.castOrderIso (Nat.add_sub_of_le hk₀_gt.le)).toEquiv (Fin.castAdd (k₀ - ρ₁) j)) =
            ⟨j.1, by omega⟩ := by ext; simp
        rw [he1, he2, hEH_top ⟨i.1, by omega⟩ i.2 ⟨j.1, by omega⟩]
        rfl
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₂, e,
          Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.of_apply]
        congr 1
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₁, e,
          Equiv.trans_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
        have he1 : ((Fin.castOrderIso (Nat.add_sub_of_le hk₀_gt.le)).toEquiv
            (Fin.natAdd ρ₁ i)) = ⟨ρ₁ + i.1, by omega⟩ := by ext; simp
        have he2 : ((Fin.castOrderIso (Nat.add_sub_of_le hk₀_gt.le)).toEquiv
            (Fin.castAdd (k₀ - ρ₁) j)) = ⟨j.1, by omega⟩ := by ext; simp
        rw [he1, he2]
        exact hM₀_bl i j
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₂, e,
          Equiv.trans_apply, finSumFinEquiv_apply_right]
        change M₀ _ _ = M₀ _ _
        congr 1 <;> ext <;> simp <;> omega
    have hM₀_det : M₀.det ≠ 0 := by
      rw [← Matrix.det_reindex_self e.symm M₀, hM₀_blocks, Matrix.det_fromBlocks_zero₂₁]
      exact mul_ne_zero
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_leadingPrincipalSubmatrix_strictHankelRho hρ)))
        hB₀_skew.det_ne_zero
    have hH_k₀_unit : IsUnit (H.leadingPrincipalSubmatrix hk₀_lt.le) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hE_det : (E₁.leadingPrincipalSubmatrix hk₀_lt.le).det = 1 :=
        det_eq_one_of_transpose_isUpperUnitriangular
          (isUpperUnitriangular_transpose_leadingPrincipalSubmatrix hk₀_lt.le
            (isUpperUnitriangular_transpose_hankelElim1 H))
      have hmul_det : M₀.det = (H.leadingPrincipalSubmatrix hk₀_lt.le).det := by
        dsimp [M₀]; rw [Matrix.det_mul, hE_det, one_mul]
      rw [← hmul_det]
      exact hM₀_det.isUnit
    exact not_isUnit_leadingPrincipalSubmatrix_of_strictHankelRho_lt hk₀_gt hk₀_lt hH_k₀_unit
  let R₁ := hankelRed1 H
  let H₁ := bottomRightSubmatrix (n - ρ₁) (Nat.sub_le _ _) R₁
  have hR₁_symm : R₁.IsSymm := by
    rw [Matrix.IsSymm, show R₁ = E₁ * H * E₁ᵀ from rfl, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hH.isSymm.eq, Matrix.mul_assoc]
  have hR₁_tl : R₁.leadingPrincipalSubmatrix hρn = H.leadingPrincipalSubmatrix hρn := by
    rw [show R₁ = E₁ * H * E₁ᵀ from rfl,
      leadingPrincipalSubmatrix_mul_mul_transpose hρn
        (isUpperUnitriangular_transpose_hankelElim1 H)]
    have hE_lead : E₁.leadingPrincipalSubmatrix hρn = 1 := by
      ext i j
      rw [Matrix.leadingPrincipalSubmatrix_apply, hE₁_top _ i.2]
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hE_lead, Matrix.transpose_one, one_mul, mul_one]
  have hR₁_bl : ∀ (r : Fin (n - ρ₁)) (j : Fin ρ₁),
      R₁ ⟨ρ₁ + r.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
    intro r j
    change ((E₁ * H) * E₁ᵀ) ⟨ρ₁ + r.1, by omega⟩ ⟨j.1, by omega⟩ = 0
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, by omega⟩]
    · simp only [Matrix.transpose_apply, hE₁_top ⟨j.1, by omega⟩ j.2 ⟨j.1, by omega⟩,
        ↓reduceIte, mul_one, hEH_bot]
      exact hβ_all (r.1 + j.1) (by omega)
    · intro k _ hkj
      have hne : (⟨j.1, by omega⟩ : Fin n) ≠ k :=
        fun h ↦ hkj (by ext; exact (congrArg Fin.val h).symm)
      simp [Matrix.transpose_apply, hE₁_top ⟨j.1, by omega⟩ j.2 k, hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hR₁_tr : ∀ (i : Fin ρ₁) (s : Fin (n - ρ₁)),
      R₁ ⟨i.1, by omega⟩ ⟨ρ₁ + s.1, by omega⟩ = 0 := by
    intro i s
    have h : R₁ᵀ ⟨ρ₁ + s.1, by omega⟩ ⟨i.1, by omega⟩ =
        R₁ ⟨ρ₁ + s.1, by omega⟩ ⟨i.1, by omega⟩ := congrFun (congrFun hR₁_symm _) _
    rw [Matrix.transpose_apply] at h
    exact h.trans (hR₁_bl s i)
  have hR₁_block : R₁ =
      finBlockDiag2 (Nat.add_sub_of_le hρn) (H.leadingPrincipalSubmatrix hρn) H₁ := by
    ext i j
    rw [finBlockDiag2_apply]
    split_ifs with hi hj hj'
    · have := congrFun (congrFun hR₁_tl ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [Matrix.leadingPrincipalSubmatrix_apply] using this
    · have h := hR₁_tr ⟨i.1, hi⟩ ⟨j.1 - ρ₁, by omega⟩
      have ei : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      have ej : (⟨ρ₁ + (j.1 - ρ₁), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rw [← ei, ← ej]; exact h
    · have h := hR₁_bl ⟨i.1 - ρ₁, by omega⟩ ⟨j.1, hj'⟩
      have ei : (⟨ρ₁ + (i.1 - ρ₁), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      have ej : (⟨j.1, by omega⟩ : Fin n) = j := Fin.ext rfl
      rw [← ei, ← ej]; exact h
    · simp only [H₁, bottomRightSubmatrix_apply]
      have ei : (⟨n - (n - ρ₁) + (i.1 - ρ₁), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      have ej : (⟨n - (n - ρ₁) + (j.1 - ρ₁), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rw [ei, ej]
  have hH₁_formula : ∀ r s : Fin (n - ρ₁),
      H₁ r s = ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
        c u * c v * α (r.1 + s.1 + u.1 + v.1) := by
    intro r s
    have hsub : n - (n - ρ₁) = ρ₁ := by omega
    have hr' : (⟨n - (n - ρ₁) + r.1, by omega⟩ : Fin n) = ⟨ρ₁ + r.1, by omega⟩ := by
      ext; simp [hsub]
    have hs' : (⟨n - (n - ρ₁) + s.1, by omega⟩ : Fin n) = ⟨ρ₁ + s.1, by omega⟩ := by
      ext; simp [hsub]
    change R₁ ⟨n - (n - ρ₁) + r.1, by omega⟩ ⟨n - (n - ρ₁) + s.1, by omega⟩ = _
    rw [hr', hs']
    change ((E₁ * H) * E₁ᵀ) ⟨ρ₁ + r.1, by omega⟩ ⟨ρ₁ + s.1, by omega⟩ = _
    rw [Matrix.mul_apply]
    let g : Fin (ρ₁ + 1) → Fin n := fun v ↦ ⟨s.1 + v.1, by omega⟩
    have hg_inj : Function.Injective g := fun v₁ v₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp [g] at this; omega
    have hout : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        k ∉ Finset.univ.image g →
        (E₁ * H) ⟨ρ₁ + r.1, by omega⟩ k * E₁ᵀ k ⟨ρ₁ + s.1, by omega⟩ = 0 := by
      intro k _ hk
      rw [Matrix.transpose_apply, hE₁_bot]
      have hnot : ¬ (s.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + s.1) := by
        intro ⟨h1, h2⟩
        exact hk (Finset.mem_image.mpr ⟨⟨k.1 - s.1, by omega⟩, Finset.mem_univ _,
          by ext; dsimp [g]; omega⟩)
      simp [hnot]
    rw [← Finset.sum_subset (Finset.subset_univ _) hout,
      Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]
    have hsum_v : ∑ v : Fin (ρ₁ + 1),
        (E₁ * H) ⟨ρ₁ + r.1, by omega⟩ (g v) * E₁ᵀ (g v) ⟨ρ₁ + s.1, by omega⟩ =
        ∑ v : Fin (ρ₁ + 1), β (r.1 + (s.1 + v.1)) * c v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hEH_bot r (g v), Matrix.transpose_apply, hE₁_bot]
      have h1 : s.1 ≤ (g v).1 := by dsimp [g]; omega
      have h2 : (g v).1 ≤ ρ₁ + s.1 := by dsimp [g]; omega
      simp only [h1, h2, and_self, ↓reduceDIte]
      by_cases hv : v.1 < ρ₁
      · have hv' : (g v).1 - s.1 < ρ₁ := by dsimp [g]; omega
        simp only [hv', c, hv, ↓reduceDIte]; congr 3; ext; dsimp [g]; omega
      · have hv' : ¬ (g v).1 - s.1 < ρ₁ := by dsimp [g]; omega
        simp [c, hv, g]
    rw [hsum_v]
    simp_rw [β, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring_nf
  have hH₁_hankel : H₁.IsHankelMatrix := by
    intro r r' s s' h
    rw [hH₁_formula r s, hH₁_formula r' s']
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    congr 2; omega
  have hH₁_rho : strictHankelRho H₁ = 0 := by
    rw [strictHankelRho_eq_zero_iff]
    intro k₁ hk₁_lt _ hu
    have hk_lt : ρ₁ + k₁ < n := by omega
    have hR₁_unit : IsUnit (R₁.leadingPrincipalSubmatrix hk_lt.le) := by
      rw [hR₁_block, leadingPrincipalSubmatrix_finBlockDiag2_of_ge (Nat.add_sub_of_le hρn)
        (Nat.le_add_right ρ₁ k₁) hk_lt.le]
      have hu_aux : ∀ {a : ℕ} (ha : a ≤ n - ρ₁), a = k₁ →
          IsUnit (H₁.leadingPrincipalSubmatrix ha) := by
        intro a ha heq; subst heq; exact hu
      have hu' : IsUnit (H₁.leadingPrincipalSubmatrix (p := ρ₁ + k₁ - ρ₁) (by omega)) :=
        hu_aux (by omega) (Nat.add_sub_cancel_left ρ₁ k₁)
      rw [Matrix.isUnit_iff_isUnit_det, det_finBlockDiag2, IsUnit.mul_iff]
      exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_leadingPrincipalSubmatrix_strictHankelRho hρ),
        (Matrix.isUnit_iff_isUnit_det _).mp hu'⟩
    have hH_unit : IsUnit (H.leadingPrincipalSubmatrix hk_lt.le) :=
      (isUnit_leadingPrincipalSubmatrix_mul_mul_transpose hk_lt.le
        (isUpperUnitriangular_transpose_hankelElim1 H) H).mp hR₁_unit
    exact not_isUnit_leadingPrincipalSubmatrix_of_strictHankelRho_lt (by omega) hk_lt hH_unit
  have hR₁_rank : R₁.rank = H.rank :=
    rank_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim1 H) H
  have hH₁_rank : H₁.rank = strictHankelPi H := by
    have hrank_add : R₁.rank = (H.leadingPrincipalSubmatrix hρn).rank + H₁.rank := by
      rw [hR₁_block, rank_finBlockDiag2]
    have hlead_rank : (H.leadingPrincipalSubmatrix hρn).rank = ρ₁ := by
      simpa using Matrix.rank_of_isUnit _ (isUnit_leadingPrincipalSubmatrix_strictHankelRho hρ)
    rw [hR₁_rank, hlead_rank, ← strictHankelRho_add_strictHankelPi H] at hrank_add
    change ρ₁ + strictHankelPi H = ρ₁ + H₁.rank at hrank_add
    omega
  have hH₁_pi : strictHankelPi H₁ = strictHankelPi H := by
    rw [strictHankelPi_def, hH₁_rho, Nat.sub_zero, hH₁_rank]
  exact ⟨hR₁_block, hH₁_hankel, hH₁_formula, hH₁_rho, hH₁_pi⟩

/-- Convenience projection of `hankelRed1_structure`: block-diagonal decomposition of `hankelRed1 H`
when `0 < strictHankelRho H`. -/
theorem hankelRed1_eq_finBlockDiag2 {n : ℕ} {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) (hρ : 0 < strictHankelRho H) :
    hankelRed1 H = finBlockDiag2 (Nat.add_sub_of_le (strictHankelRho_le H))
      (H.leadingPrincipalSubmatrix (strictHankelRho_le H))
      (bottomRightSubmatrix (n - strictHankelRho H) (Nat.sub_le _ _) (hankelRed1 H)) :=
  (hankelRed1_structure hH hρ).1

/-- Recursive decomposition of `hankelRed H` when `0 < strictHankelRho H`:
`hankelRed H = diag(hankelRed (H[ρ₁; ρ₁]), H₁)`. -/
theorem hankelRed_eq_finBlockDiag2 {n : ℕ} {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) (hρ : 0 < strictHankelRho H) :
    let ρ₁ := strictHankelRho H
    let hρn : ρ₁ ≤ n := (strictHankelRho_le H)
    let H₁ := bottomRightSubmatrix (n - ρ₁) (Nat.sub_le _ _) (hankelRed1 H)
    hankelRed H = finBlockDiag2 (Nat.add_sub_of_le hρn)
      (hankelRed (H.leadingPrincipalSubmatrix hρn)) H₁ := by
  cases n with
  | zero => simp at hρ
  | succ m =>
    have hρ_ne : strictHankelRho H ≠ 0 := hρ.ne'
    have hRed1 := hankelRed1_eq_finBlockDiag2 hH hρ
    let L := finBlockDiag2 (Nat.add_sub_of_le (strictHankelRho_lt (Nat.succ_pos m) H).le)
      (hankelElim (H.leadingPrincipalSubmatrix (strictHankelRho_lt (Nat.succ_pos m) H).le)) 1
    have hE : hankelElim H = L * hankelElim1 H := hankelElim_eq_of_pos hρ_ne
    rw [hankelRed, hE, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (hankelElim1 H) H, ← Matrix.mul_assoc (hankelElim1 H * H),
      ← hankelRed1_def, ← Matrix.mul_assoc L]
    rw [hRed1, finBlockDiag2_mul, transpose_finBlockDiag2, finBlockDiag2_mul]
    simp only [Matrix.transpose_one, mul_one, one_mul, hankelRed_def]
    rw [bottomRightSubmatrix_finBlockDiag2]

private theorem hankelElimVec_leadingPrincipalSubmatrix_eq {n k r : ℕ} (hk : k ≤ n) (hrk : r < k)
    {H : Matrix (Fin n) (Fin n) F} (hH : H.IsHankelMatrix)
    (hρH : strictHankelRho H = r) (hρk : strictHankelRho (H.leadingPrincipalSubmatrix hk) = r)
    (u : Fin r) :
    hankelElimVec H (Fin.cast hρH.symm u) =
      hankelElimVec (H.leadingPrincipalSubmatrix hk) (Fin.cast hρk.symm u) := by
  have hrn : r ≤ n := hrk.le.trans hk
  have hr_le_k : r ≤ k := hrk.le
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hrk
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hk_pos hk
  have hlead_eq : H.leadingPrincipalSubmatrix hrn =
      (H.leadingPrincipalSubmatrix hk).leadingPrincipalSubmatrix hr_le_k :=
    rfl
  have hseq_eq : (fun j : Fin r ↦ hankelSeq H (r + j.1)) =
      fun j : Fin r ↦ hankelSeq (H.leadingPrincipalSubmatrix hk) (r + j.1) := by
    ext j
    have hrj_lt : r + j.1 < k + k - 1 := by omega
    have hrj_lt_n : r + j.1 < n + n - 1 := by omega
    simp only [hankelSeq_def, hk_pos, hn_pos, hrj_lt, hrj_lt_n, ↓reduceDIte]
    by_cases hn_lt : r + j.1 < n <;> by_cases hk_lt : r + j.1 < k
    · simp only [hn_lt, hk_lt, ↓reduceDIte, Matrix.leadingPrincipalSubmatrix_apply]
      exact hH ⟨0, hn_pos⟩ ⟨0, hn_pos⟩ ⟨r + j.1, hn_lt⟩ ⟨r + j.1, hn_lt⟩ rfl
    · simp only [hn_lt, hk_lt, ↓reduceDIte, Matrix.leadingPrincipalSubmatrix_apply]
      exact hH ⟨0, hn_pos⟩ ⟨r + j.1 - (k - 1), by omega⟩ ⟨r + j.1, hn_lt⟩ ⟨k - 1, by omega⟩
        (by simp; omega)
    · exfalso; exact hn_lt (lt_of_lt_of_le hk_lt hk)
    · simp only [hn_lt, hk_lt, ↓reduceDIte, Matrix.leadingPrincipalSubmatrix_apply]
      exact hH ⟨r + j.1 - (n - 1), by omega⟩ ⟨r + j.1 - (k - 1), by omega⟩
        ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩ (by simp; omega)
  have hlhs : (fun v : Fin r ↦ hankelElimVec H (Fin.cast hρH.symm v)) =
      (H.leadingPrincipalSubmatrix hrn)⁻¹ *ᵥ fun j : Fin r ↦ hankelSeq H (r + j.1) := by
    subst hρH; rfl
  have hrhs : (fun v : Fin r ↦
      hankelElimVec (H.leadingPrincipalSubmatrix hk) (Fin.cast hρk.symm v)) =
      ((H.leadingPrincipalSubmatrix hk).leadingPrincipalSubmatrix hr_le_k)⁻¹ *ᵥ
        fun j : Fin r ↦ hankelSeq (H.leadingPrincipalSubmatrix hk) (r + j.1) := by
    subst hρk; rfl
  have hfun : (fun v : Fin r ↦ hankelElimVec H (Fin.cast hρH.symm v)) =
      fun v : Fin r ↦ hankelElimVec (H.leadingPrincipalSubmatrix hk) (Fin.cast hρk.symm v) := by
    rw [hlhs, hrhs, hlead_eq, hseq_eq]
  exact congrFun hfun u

private theorem finBlockDiag2_eq_of_eq {R : Type*} [Zero R] {m₁ m₂ r₁ r₂ k : ℕ}
    (hm₁ : m₁ + r₁ = k) (hm₂ : m₂ + r₂ = k) (heq : m₁ = m₂)
    (A₁ : Matrix (Fin m₁) (Fin m₁) R) (A₂ : Matrix (Fin m₂) (Fin m₂) R)
    (D₁ : Matrix (Fin r₁) (Fin r₁) R) (D₂ : Matrix (Fin r₂) (Fin r₂) R)
    (hA : ∀ (i j : Fin m₁), A₁ i j = A₂ (Fin.cast heq i) (Fin.cast heq j))
    (hD : ∀ (i j : Fin r₁), D₁ i j = D₂ (Fin.cast (by omega) i) (Fin.cast (by omega) j)) :
    finBlockDiag2 hm₁ A₁ D₁ = finBlockDiag2 hm₂ A₂ D₂ := by
  subst heq
  have hr : r₁ = r₂ := by omega
  subst hr
  ext i j
  rw [finBlockDiag2_apply, finBlockDiag2_apply]
  split_ifs
  · exact hA _ _
  · rfl
  · rfl
  · exact hD _ _

/-- **Principal-submatrix compatibility of `hankelRed`**: for every square Hankel matrix `H` and
every `k ≤ n`,
`hankelRed (H.leadingPrincipalSubmatrix hk) = (hankelRed H).leadingPrincipalSubmatrix hk`. -/
theorem hankelRed_leadingPrincipalSubmatrix :
    ∀ {n k : ℕ} (hk : k ≤ n) {H : Matrix (Fin n) (Fin n) F},
      H.IsHankelMatrix →
        hankelRed (H.leadingPrincipalSubmatrix hk) = (hankelRed H).leadingPrincipalSubmatrix hk
  | n, k, hk, H, hH => by
    rcases eq_or_ne k n with rfl | _
    · simp
    · rcases Nat.eq_zero_or_pos (strictHankelRho H) with hρ0 | hρ_pos
      · have hρk0 : strictHankelRho (H.leadingPrincipalSubmatrix hk) = 0 := by
          rw [strictHankelRho_eq_zero_iff]
          intro j hjk hj1
          rw [leadingPrincipalSubmatrix_leadingPrincipalSubmatrix]
          exact strictHankelRho_eq_zero_iff.mp hρ0 j (lt_of_lt_of_le hjk hk) hj1
        rw [hankelRed_of_strictHankelRho_eq_zero hρk0,
          hankelRed_of_strictHankelRho_eq_zero hρ0]
      · set ρ₁ := strictHankelRho H
        have hRed := hankelRed_eq_finBlockDiag2 hH hρ_pos
        rw [hRed]
        rcases le_or_gt k ρ₁ with hkρ | hρk
        · rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le
            (Nat.add_sub_of_le (strictHankelRho_le H)) hkρ]
          have ih := hankelRed_leadingPrincipalSubmatrix hkρ
            (isHankelMatrix_leadingPrincipalSubmatrix (strictHankelRho_le H) hH)
          rw [leadingPrincipalSubmatrix_leadingPrincipalSubmatrix] at ih
          exact ih
        · have hρk_le : ρ₁ ≤ k := hρk.le
          have hρ_sub : strictHankelRho (H.leadingPrincipalSubmatrix hk) = ρ₁ := by
            rw [strictHankelRho_eq_iff hρ_pos hρk]
            refine ⟨?_, fun j hjk hj_gt ↦ ?_⟩
            · rw [leadingPrincipalSubmatrix_leadingPrincipalSubmatrix]
              exact isUnit_leadingPrincipalSubmatrix_of_eq ((strictHankelRho_le H)) rfl hρ_pos
            · rw [leadingPrincipalSubmatrix_leadingPrincipalSubmatrix]
              exact not_isUnit_leadingPrincipalSubmatrix_of_strictHankelRho_lt hj_gt
                (lt_of_lt_of_le hjk hk)
          have hHk := hankelRed_eq_finBlockDiag2
            (isHankelMatrix_leadingPrincipalSubmatrix hk hH) (hρ_sub ▸ hρ_pos)
          have hE₁_match : (hankelElim1 H).leadingPrincipalSubmatrix hk =
              hankelElim1 (H.leadingPrincipalSubmatrix hk) := by
            ext i j
            have h1 := hankelElim1_eq_of_ne_zero hρ_pos.ne'
            have h2 := hankelElim1_eq_of_ne_zero
              (by omega : strictHankelRho (H.leadingPrincipalSubmatrix hk) ≠ 0)
            rw [Matrix.leadingPrincipalSubmatrix_apply, h1, h2, Matrix.of_apply, Matrix.of_apply]
            have hcast_eq : Fin.castLE hk i = Fin.castLE hk j ↔ i = j :=
              ⟨fun h ↦ Fin.castLE_injective hk h, fun h ↦ congrArg _ h⟩
            by_cases hij : i = j
            · rw [ite_eq_left (hcast_eq.mpr hij), ite_eq_left hij]
            · rw [ite_eq_right (mt hcast_eq.mp hij), ite_eq_right hij]
              by_cases hband : strictHankelRho H ≤ (Fin.castLE hk i).1 ∧
                  (Fin.castLE hk i).1 - strictHankelRho H ≤ (Fin.castLE hk j).1 ∧
                  (Fin.castLE hk j).1 < (Fin.castLE hk i).1
              · have hband2 : strictHankelRho (H.leadingPrincipalSubmatrix hk) ≤ i.1 ∧
                    i.1 - strictHankelRho (H.leadingPrincipalSubmatrix hk) ≤ j.1 ∧ j.1 < i.1 := by
                  simpa [hρ_sub, ρ₁] using hband
                rw [dite_eq_left hband, dite_eq_left hband2]
                congr 1
                have hidx := hankelElimVec_leadingPrincipalSubmatrix_eq hk hρk hH rfl hρ_sub
                  ⟨j.1 - (i.1 - ρ₁), by omega⟩
                have hcast1 : (⟨(Fin.castLE hk j).1 - ((Fin.castLE hk i).1 - strictHankelRho H),
                    by omega⟩ : Fin (strictHankelRho H)) =
                    Fin.cast rfl ⟨j.1 - (i.1 - ρ₁), by omega⟩ := by ext; simp [ρ₁]
                have hcast2 : (⟨j.1 - (i.1 - strictHankelRho (H.leadingPrincipalSubmatrix hk)),
                    by omega⟩ : Fin (strictHankelRho (H.leadingPrincipalSubmatrix hk))) =
                    Fin.cast hρ_sub.symm ⟨j.1 - (i.1 - ρ₁), by omega⟩ := by
                  ext; simp [hρ_sub, ρ₁]
                rw [hcast1, hcast2, hidx]
              · have hband2 : ¬ (strictHankelRho (H.leadingPrincipalSubmatrix hk) ≤ i.1 ∧
                    i.1 - strictHankelRho (H.leadingPrincipalSubmatrix hk) ≤ j.1 ∧ j.1 < i.1) := by
                  simpa [hρ_sub, ρ₁] using hband
                rw [dite_eq_right hband, dite_eq_right hband2]
          have hRed1_k : (hankelRed1 H).leadingPrincipalSubmatrix hk =
              hankelRed1 (H.leadingPrincipalSubmatrix hk) := by
            rw [hankelRed1_def, hankelRed1_def,
              leadingPrincipalSubmatrix_mul_mul_transpose hk
                (isUpperUnitriangular_transpose_hankelElim1 H) H,
              hE₁_match]
          rw [leadingPrincipalSubmatrix_finBlockDiag2_of_ge
            (Nat.add_sub_of_le (strictHankelRho_le H))
            hρk_le hk, hHk]
          have hbr : ∀ u v : Fin (k - strictHankelRho (H.leadingPrincipalSubmatrix hk)),
              bottomRightSubmatrix (k - strictHankelRho (H.leadingPrincipalSubmatrix hk))
                (Nat.sub_le _ _) (hankelRed1 (H.leadingPrincipalSubmatrix hk)) u v =
              (bottomRightSubmatrix (n - ρ₁) (Nat.sub_le _ _)
                (hankelRed1 H)).leadingPrincipalSubmatrix (p := k - ρ₁) (by omega)
                (Fin.cast (by omega) u) (Fin.cast (by omega) v) := by
            intro u v
            simp only [bottomRightSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply,
              ← hRed1_k]
            have hsub1 : n - (n - ρ₁) = ρ₁ := by omega
            have hsub2 : k - (k - strictHankelRho (H.leadingPrincipalSubmatrix hk)) = ρ₁ := by omega
            congr 1 <;> ext <;> simp [hsub1, hsub2]
          refine finBlockDiag2_eq_of_eq _ _ hρ_sub _ _ _ _ (fun i j ↦ ?_) hbr
          have hleft_congr : ∀ {r' : ℕ} (hr' : r' ≤ k) (heq : r' = ρ₁) (a b : Fin r'),
              hankelRed ((H.leadingPrincipalSubmatrix hk).leadingPrincipalSubmatrix hr') a b =
                hankelRed (H.leadingPrincipalSubmatrix (strictHankelRho_le H))
                  (Fin.cast heq a) (Fin.cast heq b) := by
            intro r' hr' heq a b; subst heq; rfl
          exact hleft_congr (strictHankelRho_le (H.leadingPrincipalSubmatrix hk)) hρ_sub i j
termination_by n _ _ _ _ => n
decreasing_by
  exact strictHankelRho_lt_of_pos hρ_pos

end HankelReduction

end Papers.arxiv_2204_04459
