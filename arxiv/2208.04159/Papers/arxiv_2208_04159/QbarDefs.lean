module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v1), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04159.Parameters
public import Papers.arxiv_2208_04159.PolyDiv

import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Definitions and Base Cases for the $\overline{Q}$ Matrix (`z₁ = 0` and `z₁ = 1`)

This module defines the normalized block matrix $\overline{Q}$
(`Papers.arxiv_2208_04159.qbarMatrix`), its row-to-column index equivalence
`Papers.arxiv_2208_04159.qbarRowEquiv`, its square reindexing
`Papers.arxiv_2208_04159.qbarSquareMatrix`, and its generic integer polynomial lift
`Papers.arxiv_2208_04159.QbarVar` / `Papers.arxiv_2208_04159.qbarPoly` /
`Papers.arxiv_2208_04159.qbarSquarePoly`, and proves the base-case determinant formulas for
`z₁ = 0` and `z₁ = 1` (`arXiv:2208.04159v1`).

## Main declarations

* **Concrete and generic polynomial $\overline{Q}$ matrices**:
  `Papers.arxiv_2208_04159.qbarMatrix`,
  `Papers.arxiv_2208_04159.qbarMatrix_def`,
  `Papers.arxiv_2208_04159.qbarMatrix_apply_succ`,
  `Papers.arxiv_2208_04159.qbarMatrix_apply_insert_false`,
  `Papers.arxiv_2208_04159.qbarMatrix_apply_insert_true`,
  `Papers.arxiv_2208_04159.qbarMatrix_apply_eq_zero_of_dropBitAt_ne`,
  `Papers.arxiv_2208_04159.qbarMatrix_map`,
  `Papers.arxiv_2208_04159.qbarRowEquiv`,
  `Papers.arxiv_2208_04159.qbarRowEquiv_def`,
  `Papers.arxiv_2208_04159.qbarRowEquiv_apply_succ`,
  `Papers.arxiv_2208_04159.qbarRowEquiv_symm_apply_succ`,
  `Papers.arxiv_2208_04159.qbarSquareMatrix`,
  `Papers.arxiv_2208_04159.qbarSquareMatrix_def`,
  `Papers.arxiv_2208_04159.qbarSquareMatrix_apply`,
  `Papers.arxiv_2208_04159.qbarSquareMatrix_map`,
  `Papers.arxiv_2208_04159.QbarVar`,
  `Papers.arxiv_2208_04159.qbarPoly`,
  `Papers.arxiv_2208_04159.qbarPoly_def`,
  `Papers.arxiv_2208_04159.qbarPoly_apply`,
  `Papers.arxiv_2208_04159.qbarPoly_map_eval₂`,
  `Papers.arxiv_2208_04159.qbarSquarePoly`,
  `Papers.arxiv_2208_04159.qbarSquarePoly_def`,
  `Papers.arxiv_2208_04159.qbarSquarePoly_apply`,
  `Papers.arxiv_2208_04159.qbarSquarePoly_eq`,
  `Papers.arxiv_2208_04159.qbarSquarePoly_map_eval₂`.
* **Explicit base-case determinants (`z₁ = 0` and `z₁ = 1`)**:
  `Papers.arxiv_2208_04159.det_qbarMatrix_zero`,
  `Papers.arxiv_2208_04159.det_qbarMatrix_one`,
  `Papers.arxiv_2208_04159.det_qbarMatrix_one_ne_zero`.

## Source correspondence

* `main.tex` (`arXiv:2208.04159v1`):
  - : `Papers.arxiv_2208_04159.qbarMatrix`,
    `Papers.arxiv_2208_04159.qbarPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix

/-! ### Definition and entry API for `qbarMatrix` and `qbarSquareMatrix` -/

section MatrixDefs

/-- Normalized $(2^{z_1} z_1) \times (2^{z_1} z_1)$ block matrix $\overline{Q}$ with rows
indexed by `(a, k) : Fin (2 ^ z₁) × Fin z₁` and columns indexed by
`((i, u), b) : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))`. -/
def qbarMatrix {R : Type*} [CommRing R] (z₁ : ℕ) (lam γ : Fin z₁ → Bool → R) :
    Matrix (Fin (2 ^ z₁) × Fin z₁) ((Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) R :=
  match z₁, lam, γ with
  | 0, _, _ => fun r _ ↦ Fin.elim0 r.2
  | m + 1, lam, γ =>
    Matrix.of fun ⟨a, k⟩ ⟨⟨i, u⟩, b⟩ ↦
      if a = msrInsertBitAt m i false b then vandermondeCol (m + 1) (lam i u) k
      else if a = msrInsertBitAt m i true b then γ i u * vandermondeCol (m + 1) (lam i u) k
      else 0

/-- Unfolding identity for `qbarMatrix`. -/
theorem qbarMatrix_def {R : Type*} [CommRing R] (z₁ : ℕ) (lam γ : Fin z₁ → Bool → R) :
    qbarMatrix z₁ lam γ =
      match z₁, lam, γ with
      | 0, _, _ => fun r _ ↦ Fin.elim0 r.2
      | m + 1, lam, γ =>
        Matrix.of fun ⟨a, k⟩ ⟨⟨i, u⟩, b⟩ ↦
          if a = msrInsertBitAt m i false b then vandermondeCol (m + 1) (lam i u) k
          else if a = msrInsertBitAt m i true b then γ i u * vandermondeCol (m + 1) (lam i u) k
          else 0 := rfl

@[simp, grind =]
theorem qbarMatrix_apply_succ {R : Type*} [CommRing R] (m : ℕ)
    (lam γ : Fin (m + 1) → Bool → R) (a : Fin (2 ^ (m + 1))) (k : Fin (m + 1))
    (i : Fin (m + 1)) (u : Bool) (b : Fin (2 ^ m)) :
    qbarMatrix (m + 1) lam γ (a, k) ((i, u), b) =
      if a = msrInsertBitAt m i false b then vandermondeCol (m + 1) (lam i u) k
      else if a = msrInsertBitAt m i true b then γ i u * vandermondeCol (m + 1) (lam i u) k
      else 0 := rfl

/-- Entry of `qbarMatrix (m + 1)` at row `(msrInsertBitAt m i false b, k)` and column
`((i, u), b)`. -/
theorem qbarMatrix_apply_insert_false {R : Type*} [CommRing R] (m : ℕ)
    (lam γ : Fin (m + 1) → Bool → R) (k i : Fin (m + 1)) (u : Bool) (b : Fin (2 ^ m)) :
    qbarMatrix (m + 1) lam γ (msrInsertBitAt m i false b, k) ((i, u), b) =
      vandermondeCol (m + 1) (lam i u) k := by
  simp only [qbarMatrix_apply_succ, ↓reduceIte]

/-- Entry of `qbarMatrix (m + 1)` at row `(msrInsertBitAt m i true b, k)` and column
`((i, u), b)`. -/
theorem qbarMatrix_apply_insert_true {R : Type*} [CommRing R] (m : ℕ)
    (lam γ : Fin (m + 1) → Bool → R) (k i : Fin (m + 1)) (u : Bool) (b : Fin (2 ^ m)) :
    qbarMatrix (m + 1) lam γ (msrInsertBitAt m i true b, k) ((i, u), b) =
      γ i u * vandermondeCol (m + 1) (lam i u) k := by
  simp only [qbarMatrix_apply_succ, msrInsertBitAt_inj, Bool.true_eq_false, false_and,
    ↓reduceIte]

/-- Entry of `qbarMatrix (m + 1)` vanishes whenever dropping bit `i` of `a` differs from `b`. -/
theorem qbarMatrix_apply_eq_zero_of_dropBitAt_ne {R : Type*} [CommRing R] (m : ℕ)
    (lam γ : Fin (m + 1) → Bool → R) {a : Fin (2 ^ (m + 1))} (k i : Fin (m + 1)) (u : Bool)
    {b : Fin (2 ^ m)} (h : msrDropBitAt m i a ≠ b) :
    qbarMatrix (m + 1) lam γ (a, k) ((i, u), b) = 0 := by
  rw [qbarMatrix_apply_succ]
  have h1 : a ≠ msrInsertBitAt m i false b := fun ha ↦ h (by rw [ha, msrDropBitAt_msrInsertBitAt])
  have h2 : a ≠ msrInsertBitAt m i true b := fun ha ↦ h (by rw [ha, msrDropBitAt_msrInsertBitAt])
  simp [h1, h2]

/-- Mapping a ring homomorphism across `qbarMatrix` pushes forward both parameter families. -/
theorem qbarMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z₁ : ℕ)
    (lam γ : Fin z₁ → Bool → R) :
    (qbarMatrix z₁ lam γ).map f =
      qbarMatrix z₁ (fun i u ↦ f (lam i u)) (fun i u ↦ f (γ i u)) := by
  cases z₁ with
  | zero =>
    ext ⟨_, k⟩ _
    exact Fin.elim0 k
  | succ m =>
    ext ⟨a, k⟩ ⟨⟨i, u⟩, b⟩
    simp only [Matrix.map_apply, qbarMatrix_apply_succ, vandermondeCol_apply]
    split_ifs <;> simp

/-- Canonical equivalence identifying row indices `Fin (2 ^ z₁) × Fin z₁` with column indices
`(Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))`. -/
def qbarRowEquiv (z₁ : ℕ) : Fin (2 ^ z₁) × Fin z₁ ≃ (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)) :=
  match z₁ with
  | 0 =>
    { toFun := fun r ↦ Fin.elim0 r.2
      invFun := fun c ↦ Fin.elim0 c.1.1
      left_inv := fun r ↦ Fin.elim0 r.2
      right_inv := fun c ↦ Fin.elim0 c.1.1 }
  | m + 1 =>
    { toFun := fun ⟨a, i⟩ ↦ ((i, msrBitAt (m + 1) a i), msrDropBitAt m i a)
      invFun := fun ⟨⟨i, u⟩, b⟩ ↦ (msrInsertBitAt m i u b, i)
      left_inv := fun ⟨a, i⟩ ↦ Prod.ext (msrInsertBitAt_msrDropBitAt m i a) rfl
      right_inv := fun ⟨⟨i, u⟩, b⟩ ↦ by
        simp only [msrBitAt_msrInsertBitAt_self, msrDropBitAt_msrInsertBitAt] }

/-- Unfolding identity for `qbarRowEquiv`. -/
theorem qbarRowEquiv_def (z₁ : ℕ) :
    qbarRowEquiv z₁ =
      match z₁ with
      | 0 =>
        { toFun := fun r ↦ Fin.elim0 r.2
          invFun := fun c ↦ Fin.elim0 c.1.1
          left_inv := fun r ↦ Fin.elim0 r.2
          right_inv := fun c ↦ Fin.elim0 c.1.1 }
      | m + 1 =>
        { toFun := fun ⟨a, i⟩ ↦ ((i, msrBitAt (m + 1) a i), msrDropBitAt m i a)
          invFun := fun ⟨⟨i, u⟩, b⟩ ↦ (msrInsertBitAt m i u b, i)
          left_inv := fun ⟨a, i⟩ ↦ Prod.ext (msrInsertBitAt_msrDropBitAt m i a) rfl
          right_inv := fun ⟨⟨i, u⟩, b⟩ ↦ by
            simp only [msrBitAt_msrInsertBitAt_self, msrDropBitAt_msrInsertBitAt] } := rfl

@[grind =]
theorem qbarRowEquiv_apply_succ (m : ℕ) (a : Fin (2 ^ (m + 1))) (i : Fin (m + 1)) :
    qbarRowEquiv (m + 1) (a, i) = ((i, msrBitAt (m + 1) a i), msrDropBitAt m i a) := rfl

@[grind =]
theorem qbarRowEquiv_symm_apply_succ (m : ℕ) (i : Fin (m + 1)) (u : Bool) (b : Fin (2 ^ m)) :
    (qbarRowEquiv (m + 1)).symm ((i, u), b) = (msrInsertBitAt m i u b, i) := rfl

/-- Square reindexing of `qbarMatrix` onto the column index type
`(Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))`. -/
def qbarSquareMatrix {R : Type*} [CommRing R] (z₁ : ℕ) (lam γ : Fin z₁ → Bool → R) :
    Matrix ((Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)))
      ((Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) R :=
  (qbarMatrix z₁ lam γ).reindex (qbarRowEquiv z₁) (Equiv.refl _)

/-- Unfolding identity for `qbarSquareMatrix`. -/
theorem qbarSquareMatrix_def {R : Type*} [CommRing R] (z₁ : ℕ) (lam γ : Fin z₁ → Bool → R) :
    qbarSquareMatrix z₁ lam γ =
      (qbarMatrix z₁ lam γ).reindex (qbarRowEquiv z₁) (Equiv.refl _) := rfl

@[simp, grind =]
theorem qbarSquareMatrix_apply {R : Type*} [CommRing R] (z₁ : ℕ) (lam γ : Fin z₁ → Bool → R)
    (r c : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) :
    qbarSquareMatrix z₁ lam γ r c = qbarMatrix z₁ lam γ ((qbarRowEquiv z₁).symm r) c := rfl

/-- Mapping a ring homomorphism across `qbarSquareMatrix` pushes forward both parameter
families. -/
theorem qbarSquareMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z₁ : ℕ)
    (lam γ : Fin z₁ → Bool → R) :
    (qbarSquareMatrix z₁ lam γ).map f =
      qbarSquareMatrix z₁ (fun i u ↦ f (lam i u)) (fun i u ↦ f (γ i u)) := by
  ext r c
  simp only [Matrix.map_apply, qbarSquareMatrix_apply]
  exact congrFun (congrFun (qbarMatrix_map f z₁ lam γ) ((qbarRowEquiv z₁).symm r)) c

/-- Variable index type for the generic polynomial matrix `qbarPoly z₁`: `Sum.inl (i, u)`
corresponds to $\lambda_{i, u}$ and `Sum.inr (i, u)` corresponds to $\gamma_{i, u}$. -/
abbrev QbarVar (z₁ : ℕ) : Type := (Fin z₁ × Bool) ⊕ (Fin z₁ × Bool)

/-- Generic multivariate polynomial matrix over `ℤ` lifting `qbarMatrix z₁`. -/
noncomputable def qbarPoly (z₁ : ℕ) :
    Matrix (Fin (2 ^ z₁) × Fin z₁) ((Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)))
      (MvPolynomial (QbarVar z₁) ℤ) :=
  qbarMatrix z₁ (fun i u ↦ MvPolynomial.X (Sum.inl (i, u)))
    (fun i u ↦ MvPolynomial.X (Sum.inr (i, u)))

/-- Unfolding identity for `qbarPoly`. -/
theorem qbarPoly_def (z₁ : ℕ) :
    qbarPoly z₁ =
      qbarMatrix z₁ (fun i u ↦ MvPolynomial.X (Sum.inl (i, u)))
        (fun i u ↦ MvPolynomial.X (Sum.inr (i, u))) := rfl

@[simp, grind =]
theorem qbarPoly_apply (z₁ : ℕ) (r : Fin (2 ^ z₁) × Fin z₁)
    (c : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) :
    qbarPoly z₁ r c =
      qbarMatrix z₁ (fun i u ↦ MvPolynomial.X (Sum.inl (i, u)))
        (fun i u ↦ MvPolynomial.X (Sum.inr (i, u))) r c := rfl

/-- Evaluating the generic polynomial matrix `qbarPoly z₁` at parameter families `lam` and `γ`
yields `qbarMatrix z₁ lam γ`. -/
theorem qbarPoly_map_eval₂ {R : Type*} [CommRing R] (z₁ : ℕ) (lam γ : Fin z₁ → Bool → R) :
    (qbarPoly z₁).map (MvPolynomial.eval₂ (Int.castRingHom R)
      (Sum.elim (Function.uncurry lam) (Function.uncurry γ))) = qbarMatrix z₁ lam γ := by
  let φ : MvPolynomial (QbarVar z₁) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (Function.uncurry lam) (Function.uncurry γ))
  change (qbarPoly z₁).map φ = qbarMatrix z₁ lam γ
  rw [qbarPoly_def, qbarMatrix_map]
  congr 1 <;> ext i u <;> simp [φ]

/-- Square reindexing of `qbarPoly z₁` onto `(Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))`. -/
noncomputable def qbarSquarePoly (z₁ : ℕ) :
    Matrix ((Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) ((Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)))
      (MvPolynomial (QbarVar z₁) ℤ) :=
  (qbarPoly z₁).reindex (qbarRowEquiv z₁) (Equiv.refl _)

/-- Unfolding identity for `qbarSquarePoly`. -/
theorem qbarSquarePoly_def (z₁ : ℕ) :
    qbarSquarePoly z₁ = (qbarPoly z₁).reindex (qbarRowEquiv z₁) (Equiv.refl _) := rfl

@[simp, grind =]
theorem qbarSquarePoly_apply (z₁ : ℕ) (r c : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) :
    qbarSquarePoly z₁ r c = qbarPoly z₁ ((qbarRowEquiv z₁).symm r) c := rfl

/-- `qbarSquarePoly z₁` equals `qbarSquareMatrix z₁` applied to the generic variables. -/
theorem qbarSquarePoly_eq (z₁ : ℕ) :
    qbarSquarePoly z₁ =
      qbarSquareMatrix z₁ (fun i u ↦ MvPolynomial.X (Sum.inl (i, u)))
        (fun i u ↦ MvPolynomial.X (Sum.inr (i, u))) := rfl

/-- Evaluating `qbarSquarePoly z₁` at `lam` and `γ` yields `qbarSquareMatrix z₁ lam γ`. -/
theorem qbarSquarePoly_map_eval₂ {R : Type*} [CommRing R] (z₁ : ℕ)
    (lam γ : Fin z₁ → Bool → R) :
    (qbarSquarePoly z₁).map (MvPolynomial.eval₂ (Int.castRingHom R)
      (Sum.elim (Function.uncurry lam) (Function.uncurry γ))) =
      qbarSquareMatrix z₁ lam γ := by
  ext r c
  simp only [Matrix.map_apply, qbarSquarePoly_apply, qbarSquareMatrix_apply]
  exact congrFun (congrFun (qbarPoly_map_eval₂ z₁ lam γ) ((qbarRowEquiv z₁).symm r)) c

end MatrixDefs

/-! ### Base cases `z₁ = 0` and `z₁ = 1` -/

section BaseCases

/-- For `z₁ = 0`, the empty `qbarSquareMatrix 0 lam γ` has determinant `1`. -/
theorem det_qbarMatrix_zero {R : Type*} [CommRing R] (lam γ : Fin 0 → Bool → R) :
    (qbarSquareMatrix 0 lam γ).det = 1 :=
  Matrix.det_isEmpty

private def qbarOneEquiv : (Fin 1 × Bool) × Fin (2 ^ (1 - 1)) ≃ Fin 2 where
  toFun c := if c.1.2 then 1 else 0
  invFun x := if x = 0 then ((0, false), 0) else ((0, true), 0)
  left_inv c := by
    rcases c with ⟨⟨i, u⟩, b⟩
    fin_cases i
    fin_cases b
    cases u <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

/-- For `z₁ = 1`, the $2 \times 2$ determinant of `qbarSquareMatrix 1 lam γ` equals
`γ 0 true - γ 0 false`. -/
theorem det_qbarMatrix_one {R : Type*} [CommRing R] (lam γ : Fin 1 → Bool → R) :
    (qbarSquareMatrix 1 lam γ).det = γ 0 true - γ 0 false := by
  rw [← Matrix.det_reindex_self qbarOneEquiv (qbarSquareMatrix 1 lam γ), Matrix.det_fin_two]
  have hs0 : qbarOneEquiv.symm 0 = ((0, false), 0) := rfl
  have hs1 : qbarOneEquiv.symm 1 = ((0, true), 0) := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1, qbarSquareMatrix_apply,
    qbarRowEquiv_symm_apply_succ, qbarMatrix_apply_insert_false, qbarMatrix_apply_insert_true,
    vandermondeCol_zero, one_mul, mul_one]

/-- For `z₁ = 1`, `qbarSquareMatrix 1 lam γ` has nonzero determinant whenever
`γ 0 false ≠ γ 0 true`. -/
theorem det_qbarMatrix_one_ne_zero {R : Type*} [CommRing R] {lam γ : Fin 1 → Bool → R}
    (hγ : γ 0 false ≠ γ 0 true) :
    (qbarSquareMatrix 1 lam γ).det ≠ 0 := by
  rw [det_qbarMatrix_one]
  exact sub_ne_zero.mpr hγ.symm

end BaseCases

end Papers.arxiv_2208_04159
