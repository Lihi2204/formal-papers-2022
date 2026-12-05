module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd Nesbitt, "Leveraging the Cayley
   Hamilton Theorem for Efficiently Solving the Jordan Canonical Form Problem",
   arXiv:2203.00177, https://arxiv.org/abs/2203.00177. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00177.PartialTransition
public import Mathlib.Algebra.Field.Rat

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Incremental LU Factorization of `P_i` and Triangular Inversion

This module formalizes the incremental LU factorization scheme and triangular inversion step of
Lloyd Nesbitt, *Leveraging the Cayley Hamilton Theorem for Efficiently Solving the Jordan Canonical
Form Problem* (`arXiv:2203.00177`, Section 4 Step B.4 and Section 5 Implementation Notes), under
standard Lean axioms:

1. **Lower unitriangular matrices (`IsLowerUnitriangular`) and LU factorizations
   (`IsLUFactorization`)**: closure under multiplication and inversion, unit determinant, and
   `IsUnit`.
2. **Contiguous column replacement (`replaceColsRange`, `replaceTwoCols`) and identity-tail
   invariant (`HasIdentityColsFrom`)**: preserving standard basis columns `e_r, …, e_{n-1}` across
   partial transition iterations.
3. **Incremental LU update (`incremental_lu_update`, `incremental_lu_update_two`)**: when `d`
   columns `H` replace columns `r .. r + d - 1` of `P_i = L_i * U_i`, setting
   `Q := replaceColsRange r hd U_i (L_i⁻¹ * H)` yields `Q = L_i⁻¹ * P_next` with `Q` unchanged in
   columns `< r` and identity in columns `≥ r + d`; any middle-columns LU factorization
   `Q = Q_L * Q_U` updates `L_next` by direct column copying (`L_next = L_i * Q_L`) with
   `U_next = Q_U`.
4. **Inversion via LU factors (`inv_eq_of_isLUFactorization`) and concrete `3 × 3` rational
   benchmark (`incremental_lu_update_rat_fin_three_benchmark`)**.

## Main declarations

* `IsLowerUnitriangular`, `isLowerUnitriangular_def`, `IsLowerUnitriangular.isLowerTriangular`,
  `IsLowerUnitriangular.apply_diag`, `isLowerUnitriangular_one`, `IsLowerUnitriangular.mul`,
  `IsLowerUnitriangular.det_eq_one`, `IsLowerUnitriangular.isUnit_det`,
  `IsLowerUnitriangular.isUnit`, `IsLowerUnitriangular.mul_inv_cancel`,
  `IsLowerUnitriangular.inv_mul_cancel`, `IsLowerUnitriangular.inv`.
* `IsLUFactorization`, `isLUFactorization_def`.
* `replaceColsRange`, `replaceColsRange_def`, `replaceColsRange_apply_mem`,
  `replaceColsRange_apply_lt`, `replaceColsRange_apply_ge`, `replaceTwoCols`,
  `replaceTwoCols_def`, `replaceTwoCols_apply_first`, `replaceTwoCols_apply_second`.
* `HasIdentityColsFrom`, `hasIdentityColsFrom_def`, `hasIdentityColsFrom_one`,
  `hasIdentityColsFrom_partialTransitionMatrix`, `HasIdentityColsFrom.mono`,
  `mul_apply_of_hasIdentityColsFrom_right`, `HasIdentityColsFrom.mul`,
  `HasIdentityColsFrom.inv_of_isLowerUnitriangular`.
* `incremental_lu_update`, `incremental_lu_update_two`, `inv_eq_of_isLUFactorization`,
  `incremental_lu_update_rat_fin_three_benchmark`.

## Source correspondence

Corresponds to `jordPap.tex`:
* Section 4, Steps B.3–B.4 (lines 124, 171): incremental LU update across iterations and
  computing `P⁻¹` from the completed LU factorization.
* Section 5, Implementation Notes (line 181): updating `(L_i, U_i)` to `(L_{i+1}, U_{i+1})` when
  replacing columns `r_i + 1, r_i + 2` by `h_1, h_2` via `Q` with `y_1 = E h_1, y_2 = E h_2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2203_00177

/-- A square matrix `L` of size `n × n` is *lower unitriangular* if it is lower triangular and has
all diagonal entries equal to `1`. -/
def IsLowerUnitriangular {n : ℕ} {R : Type*} [Zero R] [One R] (L : Matrix (Fin n) (Fin n) R) :
    Prop := L.IsLowerTriangular ∧ ∀ i, L i i = 1

/-- Definitional expansion of `IsLowerUnitriangular`. -/
theorem isLowerUnitriangular_def {n : ℕ} {R : Type*} [Zero R] [One R]
    (L : Matrix (Fin n) (Fin n) R) :
    IsLowerUnitriangular L ↔ L.IsLowerTriangular ∧ ∀ i, L i i = 1 := Iff.rfl

/-- A lower-unitriangular matrix is lower triangular. -/
theorem IsLowerUnitriangular.isLowerTriangular {n : ℕ} {R : Type*} [Zero R] [One R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUnitriangular L) : L.IsLowerTriangular := hL.1

/-- Every diagonal entry of a lower-unitriangular matrix equals `1`. -/
theorem IsLowerUnitriangular.apply_diag {n : ℕ} {R : Type*} [Zero R] [One R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUnitriangular L) (i : Fin n) : L i i = 1 := hL.2 i

/-- The identity matrix is lower unitriangular. -/
@[simp]
theorem isLowerUnitriangular_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    IsLowerUnitriangular (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨Matrix.blockTriangular_one, fun i ↦ Matrix.one_apply_eq i⟩

/-- Lower-unitriangular matrices are closed under multiplication. -/
theorem IsLowerUnitriangular.mul {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {L₁ L₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : IsLowerUnitriangular L₁) (h₂ : IsLowerUnitriangular L₂) :
    IsLowerUnitriangular (L₁ * L₂) :=
  ⟨h₁.1.mul h₂.1, fun i ↦ by
    rw [Matrix.mul_apply_diag_of_isLowerTriangular h₁.1 h₂.1, h₁.2 i, h₂.2 i, one_mul]⟩

/-- Every lower-unitriangular matrix over a commutative ring has determinant `1`. -/
theorem IsLowerUnitriangular.det_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUnitriangular L) : L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L hL.1]; exact Finset.prod_eq_one fun i _ ↦ hL.2 i

/-- The determinant of a lower-unitriangular matrix over a commutative ring is a unit. -/
theorem IsLowerUnitriangular.isUnit_det {n : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUnitriangular L) : IsUnit L.det :=
  hL.det_eq_one ▸ isUnit_one

/-- Every lower-unitriangular matrix over a commutative ring is invertible (`IsUnit`). -/
theorem IsLowerUnitriangular.isUnit {n : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUnitriangular L) : IsUnit L :=
  (Matrix.isUnit_iff_isUnit_det L).mpr hL.isUnit_det

/-- Right-inverse cancellation `L * L⁻¹ = 1` for a lower-unitriangular matrix. -/
theorem IsLowerUnitriangular.mul_inv_cancel {n : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUnitriangular L) : L * L⁻¹ = 1 :=
  Matrix.mul_nonsing_inv L hL.isUnit_det

/-- Left-inverse cancellation `L⁻¹ * L = 1` for a lower-unitriangular matrix. -/
theorem IsLowerUnitriangular.inv_mul_cancel {n : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUnitriangular L) : L⁻¹ * L = 1 :=
  Matrix.nonsing_inv_mul L hL.isUnit_det

/-- Lower-unitriangular matrices over a commutative ring are closed under `L⁻¹`. -/
theorem IsLowerUnitriangular.inv {n : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUnitriangular L) : IsLowerUnitriangular L⁻¹ := by
  let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hL.isUnit_det
  have htri : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL.1
  refine ⟨htri, fun i ↦ ?_⟩
  have hdiag := congrFun (congrFun hL.inv_mul_cancel i) i
  rwa [Matrix.mul_apply_diag_of_isLowerTriangular htri hL.1, hL.2 i, mul_one,
    Matrix.one_apply_eq] at hdiag

/-- `(L, U)` is a unit-lower / upper *LU factorization* of `P` if `L` is lower unitriangular, `U`
is upper triangular, and `L * U = P`. -/
def IsLUFactorization {n : ℕ} {R : Type*} [Semiring R] (P L U : Matrix (Fin n) (Fin n) R) : Prop :=
  IsLowerUnitriangular L ∧ U.IsUpperTriangular ∧ L * U = P

/-- Definitional expansion of `IsLUFactorization`. -/
theorem isLUFactorization_def {n : ℕ} {R : Type*} [Semiring R] (P L U : Matrix (Fin n) (Fin n) R) :
    IsLUFactorization P L U ↔ IsLowerUnitriangular L ∧ U.IsUpperTriangular ∧ L * U = P := Iff.rfl

/-- Contiguous column-replacement operation replacing columns `r .. r + d - 1` (`r + d ≤ n`) of `M`
with the `d` columns of `C : Matrix (Fin n) (Fin d) R` via iterated `Matrix.updateCol`. -/
def replaceColsRange {n d : ℕ} {R : Type*} (r : ℕ) (hd : r + d ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin n) (Fin d) R) : Matrix (Fin n) (Fin n) R :=
  match d with
  | 0 => M
  | d' + 1 =>
    Matrix.updateCol
      (replaceColsRange r (Nat.le_of_succ_le hd) M (C.submatrix id Fin.castSucc))
      ⟨r + d', by omega⟩ (fun i ↦ C i (Fin.last d'))

/-- Explicit entrywise characterization of `replaceColsRange`. -/
theorem replaceColsRange_def {n d : ℕ} {R : Type*} (r : ℕ) (hd : r + d ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin n) (Fin d) R) :
    replaceColsRange r hd M C = Matrix.of fun (i j : Fin n) ↦
      if hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + d then C i ⟨(j : ℕ) - r, by omega⟩ else M i j := by
  induction d with
  | zero => ext i j; simp [replaceColsRange]
  | succ d' ih =>
    ext i j
    rw [replaceColsRange, Matrix.updateCol_apply, ih (Nat.le_of_succ_le hd), Matrix.of_apply,
      Matrix.of_apply]
    by_cases hjeq : j = ⟨r + d', by omega⟩
    · subst hjeq
      have hcond : r ≤ r + d' ∧ r + d' < r + (d' + 1) := by omega
      simp [hcond]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjeq]
      have hj_ne : (j : ℕ) ≠ r + d' := fun h ↦ hjeq (Fin.ext h)
      by_cases hcond : r ≤ (j : ℕ) ∧ (j : ℕ) < r + d'
      · have hcond' : r ≤ (j : ℕ) ∧ (j : ℕ) < r + (d' + 1) := by omega
        simp [hcond, hcond', Matrix.submatrix_apply, Fin.castSucc_mk]
      · have hcond' : ¬ (r ≤ (j : ℕ) ∧ (j : ℕ) < r + (d' + 1)) := by omega
        simp [hcond, hcond']

/-- Evaluating `replaceColsRange r hd M C` inside `r ≤ j < r + d` yields `C i ⟨j - r, _⟩`. -/
@[simp, grind =]
theorem replaceColsRange_apply_mem {n d : ℕ} {R : Type*} (r : ℕ) (hd : r + d ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin n) (Fin d) R)
    (i j : Fin n) (hrj : r ≤ (j : ℕ)) (hjd : (j : ℕ) < r + d) :
    replaceColsRange r hd M C i j = C i ⟨(j : ℕ) - r, by omega⟩ := by
  rw [replaceColsRange_def]; simp [hrj, hjd]

/-- Evaluating `replaceColsRange r hd M C` strictly to the left of `r` (`j < r`) gives `M i j`. -/
@[simp, grind =]
theorem replaceColsRange_apply_lt {n d : ℕ} {R : Type*} (r : ℕ) (hd : r + d ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin n) (Fin d) R) (i j : Fin n) (hj : (j : ℕ) < r) :
    replaceColsRange r hd M C i j = M i j := by
  have hnot : ¬ (r ≤ (j : ℕ) ∧ (j : ℕ) < r + d) := by omega
  rw [replaceColsRange_def]; simp [hnot]

/-- Evaluating `replaceColsRange r hd M C` at or to the right of `r + d` gives `M i j`. -/
@[simp, grind =]
theorem replaceColsRange_apply_ge {n d : ℕ} {R : Type*} (r : ℕ) (hd : r + d ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin n) (Fin d) R)
    (i j : Fin n) (hj : r + d ≤ (j : ℕ)) : replaceColsRange r hd M C i j = M i j := by
  have hnot : ¬ (r ≤ (j : ℕ) ∧ (j : ℕ) < r + d) := by omega
  rw [replaceColsRange_def]; simp [hnot]

/-- Two-column specialization of `replaceColsRange` replacing columns `r` and `r + 1` (`r + 2 ≤ n`)
of `M` by `h₁` and `h₂`. -/
def replaceTwoCols {n : ℕ} {R : Type*} (r : ℕ) (hd : r + 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (h₁ h₂ : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  replaceColsRange r hd M
    (Matrix.of fun (i : Fin n) (s : Fin 2) ↦ if (s : ℕ) = 0 then h₁ i else h₂ i)

/-- Definitional expansion of `replaceTwoCols`. -/
theorem replaceTwoCols_def {n : ℕ} {R : Type*} (r : ℕ) (hd : r + 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (h₁ h₂ : Fin n → R) :
    replaceTwoCols r hd M h₁ h₂ = replaceColsRange r hd M
      (Matrix.of fun (i : Fin n) (s : Fin 2) ↦ if (s : ℕ) = 0 then h₁ i else h₂ i) := rfl

/-- Column `r` of `replaceTwoCols r hd M h₁ h₂` equals `h₁`. -/
@[simp, grind =]
theorem replaceTwoCols_apply_first {n : ℕ} {R : Type*} (r : ℕ) (hd : r + 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (h₁ h₂ : Fin n → R) (i : Fin n) :
    replaceTwoCols r hd M h₁ h₂ i ⟨r, by omega⟩ = h₁ i := by
  rw [replaceTwoCols_def,
    replaceColsRange_apply_mem r hd M _ i ⟨r, by omega⟩ (by simp) (by dsimp; omega)]; simp

/-- Column `r + 1` of `replaceTwoCols r hd M h₁ h₂` equals `h₂`. -/
@[simp, grind =]
theorem replaceTwoCols_apply_second {n : ℕ} {R : Type*} (r : ℕ) (hd : r + 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (h₁ h₂ : Fin n → R) (i : Fin n) :
    replaceTwoCols r hd M h₁ h₂ i ⟨r + 1, by omega⟩ = h₂ i := by
  rw [replaceTwoCols_def,
    replaceColsRange_apply_mem r hd M _ i ⟨r + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  simp

/-- Partial-stage identity-tail invariant: columns `r` through `n - 1` of `M` coincide with the
standard basis vectors `e_r, …, e_{n - 1}`. -/
def HasIdentityColsFrom {n : ℕ} {R : Type*} [Zero R] [One R]
    (r : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, r ≤ (j : ℕ) → M i j = if i = j then 1 else 0

/-- Definitional expansion of `HasIdentityColsFrom`. -/
theorem hasIdentityColsFrom_def {n : ℕ} {R : Type*} [Zero R] [One R]
    (r : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    HasIdentityColsFrom r M ↔ ∀ i j : Fin n, r ≤ (j : ℕ) → M i j = if i = j then 1 else 0 := Iff.rfl

/-- The identity matrix satisfies `HasIdentityColsFrom r` for every `r`. -/
@[simp]
theorem hasIdentityColsFrom_one {n : ℕ} {R : Type*} [Zero R] [One R] (r : ℕ) :
    HasIdentityColsFrom r (1 : Matrix (Fin n) (Fin n) R) :=
  fun i j _ ↦ Matrix.one_apply (i := i) (j := j)

/-- Every `partialTransitionMatrix hr B` satisfies `HasIdentityColsFrom r`. -/
theorem hasIdentityColsFrom_partialTransitionMatrix {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) :
    HasIdentityColsFrom r (partialTransitionMatrix hr B) :=
  fun i j hj ↦ partialTransitionMatrix_apply_ge hr B i j hj

/-- Increasing the starting column index (`r₁ ≤ r₂`) preserves `HasIdentityColsFrom`. -/
theorem HasIdentityColsFrom.mono {n : ℕ} {R : Type*} [Zero R] [One R] {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    {M : Matrix (Fin n) (Fin n) R} (hM : HasIdentityColsFrom r₁ M) : HasIdentityColsFrom r₂ M :=
  fun i j hj ↦ hM i j (hle.trans hj)

/-- Right-multiplying `A` by `B` satisfying `HasIdentityColsFrom r B` leaves columns `r ≤ j` of `A`
unchanged. -/
theorem mul_apply_of_hasIdentityColsFrom_right {n : ℕ} {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {B : Matrix (Fin n) (Fin n) R} (hB : HasIdentityColsFrom r B)
    (i j : Fin n) (hj : r ≤ (j : ℕ)) : (A * B) i j = A i j := by
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin n, A i k * B k j = ∑ k : Fin n, A i k * (if k = j then 1 else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hB k j hj]
  rw [hsum]; simp

/-- `HasIdentityColsFrom r` is closed under matrix multiplication. -/
theorem HasIdentityColsFrom.mul {n : ℕ} {R : Type*} [NonAssocSemiring R] {r : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : HasIdentityColsFrom r A) (hB : HasIdentityColsFrom r B) :
    HasIdentityColsFrom r (A * B) := fun i j hj ↦ by
  rw [mul_apply_of_hasIdentityColsFrom_right A hB i j hj]; exact hA i j hj

/-- If a lower-unitriangular matrix `L` satisfies `HasIdentityColsFrom r L`, so does `L⁻¹`. -/
theorem HasIdentityColsFrom.inv_of_isLowerUnitriangular {n : ℕ} {R : Type*} [CommRing R] {r : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL_uni : IsLowerUnitriangular L)
    (hL_id : HasIdentityColsFrom r L) : HasIdentityColsFrom r L⁻¹ := by
  intro i j hj
  have h1 := mul_apply_of_hasIdentityColsFrom_right L⁻¹ hL_id i j hj
  rw [hL_uni.inv_mul_cancel, Matrix.one_apply] at h1; exact h1.symm

/-- **Incremental LU factorization update theorem.** Suppose `IsLUFactorization P_i L_i U_i` holds
over a commutative ring `R` with `HasIdentityColsFrom r P_i` and `HasIdentityColsFrom r L_i`
(`r + d ≤ n`), and let `E := L_i⁻¹`. For `d` new columns `H : Matrix (Fin n) (Fin d) R`, set
`P_next := replaceColsRange r hd P_i H` and `Q := replaceColsRange r hd U_i (E * H)`. Then:
1. Both `E` and `U_i` satisfy `HasIdentityColsFrom r`.
2. `Q = E * P_next`, `L_i * Q = P_next`, `Q` agrees with `U_i` (hence vanishes strictly below the
   diagonal) in columns `< r`, and `HasIdentityColsFrom (r + d) Q` holds.
3. For any middle-columns LU factorization `IsLUFactorization Q Q_L Q_U` whose lower factor `Q_L`
   has identity columns `< r` and satisfies `HasIdentityColsFrom (r + d) Q_L`, setting
   `L_next := replaceColsRange r hd L_i (Matrix.of fun i s ↦ Q_L i ⟨r + s, _⟩)` (direct column
   copying with zero matrix multiplications) and `U_next := Q_U` yields `L_next = L_i * Q_L`,
   `IsLUFactorization P_next L_next U_next`, `HasIdentityColsFrom (r + d) P_next`, and
   `HasIdentityColsFrom (r + d) L_next`. -/
theorem incremental_lu_update {n d : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (hd : r + d ≤ n) {P_i L_i U_i : Matrix (Fin n) (Fin n) R}
    (hLU : IsLUFactorization P_i L_i U_i)
    (hP_id : HasIdentityColsFrom r P_i) (hL_id : HasIdentityColsFrom r L_i)
    (H : Matrix (Fin n) (Fin d) R) :
    let E := L_i⁻¹
    let P_next := replaceColsRange r hd P_i H
    let Q := replaceColsRange r hd U_i (E * H)
    HasIdentityColsFrom r E ∧
      HasIdentityColsFrom r U_i ∧
      Q = E * P_next ∧
      L_i * Q = P_next ∧
      (∀ i j : Fin n, (j : ℕ) < r → Q i j = U_i i j) ∧
      (∀ i j : Fin n, (j : ℕ) < r → j < i → Q i j = 0) ∧
      HasIdentityColsFrom (r + d) Q ∧
      ∀ {Q_L Q_U : Matrix (Fin n) (Fin n) R},
        IsLUFactorization Q Q_L Q_U →
        (∀ i j : Fin n, (j : ℕ) < r → Q_L i j = if i = j then 1 else 0) →
        HasIdentityColsFrom (r + d) Q_L →
        let L_next := replaceColsRange r hd L_i
          (Matrix.of fun (i : Fin n) (s : Fin d) ↦ Q_L i ⟨r + s, by omega⟩)
        L_next = L_i * Q_L ∧
          IsLUFactorization P_next L_next Q_U ∧
          HasIdentityColsFrom (r + d) P_next ∧
          HasIdentityColsFrom (r + d) L_next := by
  dsimp only
  obtain ⟨hL_uni, hU_tri, hLUP⟩ := hLU
  have hE_id : HasIdentityColsFrom r L_i⁻¹ :=
    HasIdentityColsFrom.inv_of_isLowerUnitriangular hL_uni hL_id
  have hEP : L_i⁻¹ * P_i = U_i := by
    rw [← hLUP, ← Matrix.mul_assoc, hL_uni.inv_mul_cancel, Matrix.one_mul]
  have hU_id : HasIdentityColsFrom r U_i := hEP ▸ hE_id.mul hP_id
  have hQ_eq : replaceColsRange r hd U_i (L_i⁻¹ * H) = L_i⁻¹ * replaceColsRange r hd P_i H := by
    ext i j
    by_cases hj_lt : (j : ℕ) < r
    · rw [replaceColsRange_apply_lt r hd U_i (L_i⁻¹ * H) i j hj_lt, ← hEP,
        Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [replaceColsRange_apply_lt r hd P_i H k j hj_lt]
    · by_cases hj_mid : (j : ℕ) < r + d
      · have hrj : r ≤ (j : ℕ) := by omega
        rw [replaceColsRange_apply_mem r hd U_i (L_i⁻¹ * H) i j hrj hj_mid,
          Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [replaceColsRange_apply_mem r hd P_i H k j hrj hj_mid]
      · have hj_ge : r + d ≤ (j : ℕ) := by omega
        rw [replaceColsRange_apply_ge r hd U_i (L_i⁻¹ * H) i j hj_ge, ← hEP,
          Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [replaceColsRange_apply_ge r hd P_i H k j hj_ge]
  have hLQ : L_i * replaceColsRange r hd U_i (L_i⁻¹ * H) = replaceColsRange r hd P_i H := by
    rw [hQ_eq, ← Matrix.mul_assoc, hL_uni.mul_inv_cancel, Matrix.one_mul]
  have hQ_lt (i j : Fin n) (hj : (j : ℕ) < r) :
      replaceColsRange r hd U_i (L_i⁻¹ * H) i j = U_i i j :=
    replaceColsRange_apply_lt r hd U_i (L_i⁻¹ * H) i j hj
  have hQ_subdiag (i j : Fin n) (hj : (j : ℕ) < r) (hji : j < i) :
      replaceColsRange r hd U_i (L_i⁻¹ * H) i j = 0 :=
    (hQ_lt i j hj).trans (hU_tri hji)
  have hQ_id : HasIdentityColsFrom (r + d) (replaceColsRange r hd U_i (L_i⁻¹ * H)) := by
    intro i j hj
    rw [replaceColsRange_apply_ge r hd U_i (L_i⁻¹ * H) i j hj]
    exact hU_id i j (by omega)
  refine ⟨hE_id, hU_id, hQ_eq, hLQ, hQ_lt, hQ_subdiag, hQ_id, ?_⟩
  intro Q_L Q_U hQLU hQL_lt hQL_ge
  obtain ⟨hQL_uni, hQU_tri, hQLQU⟩ := hQLU
  let C_L : Matrix (Fin n) (Fin d) R :=
    Matrix.of fun (i : Fin n) (s : Fin d) ↦ Q_L i ⟨r + s, by omega⟩
  have hLnext_eq : replaceColsRange r hd L_i C_L = L_i * Q_L := by
    ext i j
    by_cases hj_lt : (j : ℕ) < r
    · rw [replaceColsRange_apply_lt r hd L_i C_L i j hj_lt, Matrix.mul_apply]
      have hsum : ∑ k : Fin n, L_i i k * Q_L k j =
          ∑ k : Fin n, L_i i k * (if k = j then 1 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hQL_lt k j hj_lt]
      rw [hsum]; simp
    · by_cases hj_mid : (j : ℕ) < r + d
      · have hrj : r ≤ (j : ℕ) := by omega
        rw [replaceColsRange_apply_mem r hd L_i C_L i j hrj hj_mid, Matrix.mul_apply]
        change Q_L i ⟨r + ((j : ℕ) - r), by omega⟩ = _
        have hj_idx : (⟨r + ((j : ℕ) - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [hj_idx]
        have hsum : ∑ k : Fin n, L_i i k * Q_L k j =
            ∑ k : Fin n, (if i = k then 1 else 0) * Q_L k j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkr : (k : ℕ) < r
          · have hkj : OrderDual.toDual j < OrderDual.toDual k :=
              OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (by omega))
            rw [hQL_uni.1 hkj, mul_zero, mul_zero]
          · rw [hL_id i k (by omega)]
        rw [hsum]; simp
      · have hj_ge : r + d ≤ (j : ℕ) := by omega
        rw [replaceColsRange_apply_ge r hd L_i C_L i j hj_ge,
          mul_apply_of_hasIdentityColsFrom_right L_i hQL_ge i j hj_ge]
  refine ⟨hLnext_eq, ⟨hLnext_eq.symm ▸ hL_uni.mul hQL_uni, hQU_tri, ?_⟩, ?_, ?_⟩
  · rw [hLnext_eq, Matrix.mul_assoc, hQLQU, hLQ]
  · intro i j hj
    rw [replaceColsRange_apply_ge r hd P_i H i j hj]
    exact hP_id i j (by omega)
  · intro i j hj
    rw [replaceColsRange_apply_ge r hd L_i C_L i j hj]
    exact hL_id i j (by omega)

/-- Two-column (`d = 2`) specialization of `incremental_lu_update` replacing columns `r` and
`r + 1` of `P_i` by `h₁` and `h₂` and replacing columns `r` and `r + 1` of `U_i` by
`y₁ = L_i⁻¹ *ᵥ h₁` and `y₂ = L_i⁻¹ *ᵥ h₂`. -/
theorem incremental_lu_update_two {n : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (hd : r + 2 ≤ n) {P_i L_i U_i : Matrix (Fin n) (Fin n) R}
    (hLU : IsLUFactorization P_i L_i U_i)
    (hP_id : HasIdentityColsFrom r P_i) (hL_id : HasIdentityColsFrom r L_i)
    (h₁ h₂ : Fin n → R) {Q_L Q_U : Matrix (Fin n) (Fin n) R}
    (hQLU : IsLUFactorization
      (replaceTwoCols r hd U_i (L_i⁻¹ *ᵥ h₁) (L_i⁻¹ *ᵥ h₂)) Q_L Q_U)
    (hQL_lt : ∀ i j : Fin n, (j : ℕ) < r → Q_L i j = if i = j then 1 else 0)
    (hQL_ge : HasIdentityColsFrom (r + 2) Q_L) :
    let P_next := replaceTwoCols r hd P_i h₁ h₂
    let L_next := replaceTwoCols r hd L_i
      (fun i ↦ Q_L i ⟨r, by omega⟩) (fun i ↦ Q_L i ⟨r + 1, by omega⟩)
    L_next = L_i * Q_L ∧
      IsLUFactorization P_next L_next Q_U ∧
      HasIdentityColsFrom (r + 2) P_next ∧
      HasIdentityColsFrom (r + 2) L_next := by
  let H : Matrix (Fin n) (Fin 2) R :=
    Matrix.of fun (i : Fin n) (s : Fin 2) ↦ if (s : ℕ) = 0 then h₁ i else h₂ i
  have hQ_eq : replaceTwoCols r hd U_i (L_i⁻¹ *ᵥ h₁) (L_i⁻¹ *ᵥ h₂) =
      replaceColsRange r hd U_i (L_i⁻¹ * H) := by
    rw [replaceTwoCols_def]
    congr 1; ext i s; fin_cases s <;> simp [H, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hL_eq : replaceTwoCols r hd L_i
      (fun i ↦ Q_L i ⟨r, by omega⟩) (fun i ↦ Q_L i ⟨r + 1, by omega⟩) =
      replaceColsRange r hd L_i
        (Matrix.of fun (i : Fin n) (s : Fin 2) ↦ Q_L i ⟨r + s, by omega⟩) := by
    rw [replaceTwoCols_def]; congr 1; ext i s; fin_cases s <;> simp
  rw [hQ_eq] at hQLU
  have hupd := (incremental_lu_update r hd hLU hP_id hL_id H).2.2.2.2.2.2.2 hQLU hQL_lt hQL_ge
  dsimp only at hupd ⊢
  rw [← hL_eq] at hupd
  exact hupd

/-- **Matrix inversion from an LU factorization.** Over a field `K`, if `IsLUFactorization P L U`
holds and every diagonal pivot `U i i` is nonzero, then `U` and `P` are invertible (`IsUnit`) and
`P⁻¹ = U⁻¹ * L⁻¹`. -/
theorem inv_eq_of_isLUFactorization {n : ℕ} {K : Type*} [Field K]
    {P L U : Matrix (Fin n) (Fin n) K}
    (hLU : IsLUFactorization P L U) (hU_diag : ∀ i : Fin n, U i i ≠ 0) :
    IsUnit P ∧ IsUnit U ∧ P⁻¹ = U⁻¹ * L⁻¹ := by
  obtain ⟨hL_uni, hU_tri, rfl⟩ := hLU
  have hU_det : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hU_diag i
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr hU_det
  have hmul_one : (L * U) * (U⁻¹ * L⁻¹) = 1 := by
    calc
      (L * U) * (U⁻¹ * L⁻¹) = L * (U * U⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * 1 * L⁻¹ := by rw [Matrix.mul_nonsing_inv U hU_det]
      _ = L * L⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := hL_uni.mul_inv_cancel
  exact ⟨hL_uni.isUnit.mul hU_unit, hU_unit, Matrix.inv_eq_right_inv hmul_one⟩

/-- **Non-degenerate `3 × 3` rational benchmark for `incremental_lu_update` and
`inv_eq_of_isLUFactorization` (`r = 1`, `d = 2`).** Starting from the `r = 1` partial transition
matrix `P₁ = partialTransitionMatrix _ B₁` with nontrivial column `(2, 4, -2)ᵀ` and LU factors
`(L₁, U₁)`, replacing columns `1` and `2` by `H = [(1, 5, 2)ᵀ | (3, 4, 1)ᵀ]` produces a valid
middle-columns LU factorization `(Q_L, Q_U)` whose column-copied factor `L_next` satisfies
`L_next = L₁ * Q_L`, `IsLUFactorization P_next L_next Q_U`, and `P_next⁻¹ = Q_U⁻¹ * L_next⁻¹`. -/
theorem incremental_lu_update_rat_fin_three_benchmark :
    let hr : 1 ≤ 3 := by omega
    let hd : 1 + 2 ≤ 3 := by omega
    let B₁ : Matrix (Fin 3) (Fin 1) ℚ :=
      Matrix.of fun (i : Fin 3) _ ↦ match (i : ℕ) with | 0 => 2 | 1 => 4 | _ => -2
    let L₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun (i j : Fin 3) ↦ match (i : ℕ), (j : ℕ) with
      | 0, 0 => 1 | 1, 0 => 2 | 1, 1 => 1 | 2, 0 => -1 | 2, 2 => 1 | _, _ => 0
    let U₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun (i j : Fin 3) ↦ match (i : ℕ), (j : ℕ) with
      | 0, 0 => 2 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
    let H : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of fun (i : Fin 3) (s : Fin 2) ↦
      match (i : ℕ), (s : ℕ) with
      | 0, 0 => 1 | 1, 0 => 5 | 2, 0 => 2 | 0, _ => 3 | 1, _ => 4 | _, _ => 1
    let Q_L : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun (i j : Fin 3) ↦ match (i : ℕ), (j : ℕ) with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0
    let Q_U : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun (i j : Fin 3) ↦ match (i : ℕ), (j : ℕ) with
      | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 3 | 1, 1 => 3 | 1, 2 => -2 | 2, 2 => 6 | _, _ => 0
    let P₁ := partialTransitionMatrix hr B₁
    let P_next := replaceColsRange 1 hd P₁ H
    let L_next := replaceColsRange 1 hd L₁
      (Matrix.of fun (i : Fin 3) (s : Fin 2) ↦ Q_L i ⟨1 + s, by omega⟩)
    IsLUFactorization P₁ L₁ U₁ ∧ HasIdentityColsFrom 1 P₁ ∧ HasIdentityColsFrom 1 L₁ ∧
      IsLUFactorization (replaceColsRange 1 hd U₁ (L₁⁻¹ * H)) Q_L Q_U ∧
      L_next = L₁ * Q_L ∧ IsLUFactorization P_next L_next Q_U ∧
      IsUnit P_next ∧ P_next⁻¹ = Q_U⁻¹ * L_next⁻¹ := by
  intro hr hd B₁ L₁ U₁ H Q_L Q_U P₁ P_next L_next
  have hLU₁ : IsLUFactorization P₁ L₁ U₁ := by
    refine ⟨⟨?_, fun i ↦ by fin_cases i <;> rfl⟩, ?_, ?_⟩
    · intro i j hij; change i < j at hij; fin_cases i <;> fin_cases j <;> simp_all [L₁]
    · intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [U₁]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P₁, partialTransitionMatrix_def, partialTransitionMatrixGen_def,
          B₁, L₁, U₁, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
  have hP₁_id : HasIdentityColsFrom 1 P₁ := hasIdentityColsFrom_partialTransitionMatrix hr B₁
  have hL₁_id : HasIdentityColsFrom 1 L₁ := fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [L₁]
  let Einv : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun (i j : Fin 3) ↦ match (i : ℕ), (j : ℕ) with
    | 0, 0 => 1 | 1, 0 => -2 | 1, 1 => 1 | 2, 0 => 1 | 2, 2 => 1 | _, _ => 0
  have hL₁_inv : L₁⁻¹ = Einv := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L₁, Einv, Matrix.mul_apply, Fin.sum_univ_three]
  have hQLU : IsLUFactorization (replaceColsRange 1 hd U₁ (L₁⁻¹ * H)) Q_L Q_U := by
    refine ⟨⟨?_, fun i ↦ by fin_cases i <;> rfl⟩, ?_, ?_⟩
    · intro i j hij; change i < j at hij; fin_cases i <;> fin_cases j <;> simp_all [Q_L]
    · intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [Q_U]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hL₁_inv, Einv, H, U₁, Q_L, Q_U, Matrix.mul_apply, Fin.sum_univ_three] <;>
        norm_num
  have hQL_lt : ∀ i j : Fin 3, (j : ℕ) < 1 → Q_L i j = if i = j then 1 else 0 := fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Q_L]
  have hQL_ge : HasIdentityColsFrom (1 + 2) Q_L := fun _ _ hj ↦ by omega
  obtain ⟨hLnext_eq, hLU_next, _, _⟩ :=
    (incremental_lu_update 1 hd hLU₁ hP₁_id hL₁_id H).2.2.2.2.2.2.2 hQLU hQL_lt hQL_ge
  have hQU_diag : ∀ i : Fin 3, Q_U i i ≠ 0 := fun i ↦ by fin_cases i <;> simp [Q_U]
  obtain ⟨hPnext_unit, _, hPnext_inv⟩ := inv_eq_of_isLUFactorization hLU_next hQU_diag
  exact ⟨hLU₁, hP₁_id, hL₁_id, hQLU, hLnext_eq, hLU_next, hPnext_unit, hPnext_inv⟩

end Papers.arxiv_2203_00177
