module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Zhang, "Periodic multivariate formal
   power series", arXiv:2206.05525 (v1), https://arxiv.org/abs/2206.05525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.RingTheory.MvPowerSeries.CoordAuto
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Matrix Diagonalizability, Conjugation Transport, and `CoordAuto` Iteration

Finite-order diagonalizability targeting canonical `Matrix.IsDiagonalizable`, linear conjugation
transport, formal compositional iteration (`Papers.arxiv_2206_05525.substCompIter`), diagonal
reduction, and bundled `MvPowerSeries.CoordAuto` power bridges for `arXiv:2206.05525v2`.
All declarations live in `namespace Papers.arxiv_2206_05525` and are proved under standard Lean
axioms.

## Main declarations (in `Papers.arxiv_2206_05525`)

- `isDiagonalizable_of_pow_eq_one`, `isDiagonalizable_of_pow_eq_one_complex`, `swapTwoComplex`,
  `exists_isDiagonalizable_not_isDiag`: finite-order diagonalizability over algebraically closed
  fields and `ℂ` for canonical `Matrix.IsDiagonalizable`, plus a non-diagonal witness.
- `originJacobian_substComp_linearFamily_left`, `originJacobian_conj_linearFamily`,
  `isFormalCoordAuto_conj_linearFamily`, `linearFamily_of_isDiag`, `linearFamily_diagonal`,
  `isFormalCoordAuto_diagonal_iff`: linear-family Jacobian conjugation and diagonal reduction.
- `formalCoordInv_conj`, `substComp_formalCoordInv_of_semiconj`, `formalCoordInv_of_semiconj`,
  `substCompIter`, `substCompIter_add`, `substComp_substCompIter_of_semiconj`,
  `substCompIter_conj`, `substCompIter_conj_linearFamily`, `substCompIter_conj_eq_X_iff`,
  `substCompIter_conj_linearFamily_eq_X_iff`: inversion and compositional iteration calculus.
- `exists_conj_linearFamily_isDiag`, `exists_conj_linearFamily_isDiag_of_substCompIter_eq_X`,
  `exists_nonlinear_periodic_nonDiag_jacobian_complex`, `coordAuto_coe_pow`, `linearSection_pow`,
  `conj_isDiag_of_pow_eq_one`: diagonalization bridges and a nonlinear complex periodic witness.

## Source correspondence

* `main.tex`: `Papers.arxiv_2206_05525.isDiagonalizable_of_pow_eq_one`,
  `originJacobian_conj_linearFamily`, `substCompIter`, `exists_conj_linearFamily_isDiag`,
  `exists_conj_linearFamily_isDiag_of_substCompIter_eq_X`, `coordAuto_coe_pow`,
  `linearSection_pow`, `conj_isDiag_of_pow_eq_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_05525

open MvPowerSeries MvPowerSeries.CoordAuto Matrix

section FiniteOrder

/-- **Finite-order diagonalizability**: over an algebraically closed field `K`, any square matrix
`A` satisfying `A ^ m = 1` with `(m : K) ≠ 0` is diagonalizable. -/
theorem isDiagonalizable_of_pow_eq_one {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [IsAlgClosed K] {A : Matrix n n K} {m : ℕ} (hm : (m : K) ≠ 0) (hA : A ^ m = 1) :
    PaperLib.Matrix.IsDiagonalizable A := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · exact PaperLib.Matrix.IsDiag.isDiagonalizable (Matrix.isDiag_of_subsingleton A)
  let f : Module.End K (n → K) := Matrix.toLin' A
  have hf : f ^ m = 1 := by rw [← Matrix.toLin'_pow, hA, Matrix.toLin'_one]; rfl
  have hint := Module.End.isInternal_eigenspace_of_pow_eq_one hm hf
  let b₀ := hint.collectedBasis fun μ : K ↦ Module.finBasis K (f.eigenspace μ)
  have hfin : Finite (Σ μ : K, Fin (Module.finrank K (f.eigenspace μ))) :=
    Module.Finite.finite_basis b₀
  let hft : Fintype (Σ μ : K, Fin (Module.finrank K (f.eigenspace μ))) := Fintype.ofFinite _
  let e := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fintype_fun_eq_card] :
    Fintype.card (Σ μ : K, Fin (Module.finrank K (f.eigenspace μ))) = Fintype.card n)
  let b := b₀.reindex e; let eStd := Pi.basisFun K n
  rw [PaperLib.Matrix.isDiagonalizable_iff]
  refine ⟨⟨eStd.toMatrix b, b.toMatrix eStd, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩, fun i ↦ (e.symm i).1, ?_⟩
  have hdiag : LinearMap.toMatrix b b f = Matrix.diagonal fun i ↦ (e.symm i).1 := by
    rw [Module.Basis.toMatrix_eq_diagonal_iff]; intro i; rw [Module.Basis.reindex_apply]
    exact Module.End.mem_eigenspace_iff.mp (hint.collectedBasis_mem _ (e.symm i))
  change b.toMatrix eStd * A * eStd.toMatrix b = Matrix.diagonal fun i ↦ (e.symm i).1
  rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix_eq_toMatrix',
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, hdiag]

/-- Over `ℂ`, any square matrix `A` satisfying `A ^ m = 1` with `m ≠ 0` is diagonalizable. -/
theorem isDiagonalizable_of_pow_eq_one_complex {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {m : ℕ} (hm : m ≠ 0) (hA : A ^ m = 1) :
    PaperLib.Matrix.IsDiagonalizable A :=
  isDiagonalizable_of_pow_eq_one (Nat.cast_ne_zero.mpr hm) hA

/-- Concrete `2 × 2` complex reflection matrix `[[0, 1], [1, 0]]`. -/
def swapTwoComplex : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional formula for `swapTwoComplex`. -/
theorem swapTwoComplex_def :
    swapTwoComplex = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1 := by rfl

/-- Entrywise evaluation of `swapTwoComplex`. -/
@[simp, grind =] theorem swapTwoComplex_apply (i j : Fin 2) :
    swapTwoComplex i j = if i = j then (0 : ℂ) else 1 := by rfl

/-- Non-vacuity witness over `ℂ`: `swapTwoComplex` has `A ^ 2 = 1`, `A ≠ 1`, `¬ A.IsDiag`, and
`A.IsDiagonalizable`. -/
theorem exists_isDiagonalizable_not_isDiag :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A ^ 2 = 1 ∧ A ≠ 1 ∧ ¬ A.IsDiag ∧ PaperLib.Matrix.IsDiagonalizable A := by
  have hsq : swapTwoComplex ^ 2 = 1 := by
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨swapTwoComplex, hsq, fun h ↦ by simpa using congrArg (fun M : Matrix _ _ ℂ ↦ M 0 0) h,
    fun h ↦ by have h01 : swapTwoComplex 0 1 = 0 := h (by decide); simp at h01,
    isDiagonalizable_of_pow_eq_one_complex (by decide) hsq⟩

end FiniteOrder

section LinearFamilyConj
variable {σ τ υ R : Type*} [CommRing R]

/-- Left composition with `linearFamily A` multiplies `originJacobian` on the left by `A`. -/
theorem originJacobian_substComp_linearFamily_left [Fintype τ] (A : Matrix σ τ R)
    (g : τ → MvPowerSeries υ R) :
    originJacobian (substComp (linearFamily A) g) = A * originJacobian g := by
  ext i l; rw [originJacobian_apply, substComp_linearFamily_left, map_sum, map_sum,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_mul, constantCoeff_C,
      originJacobian_apply]

/-- **Jacobian conjugation formula** for linear coordinate changes `linearFamily P.val`. -/
theorem originJacobian_conj_linearFamily [Fintype σ] [DecidableEq σ]
    (P : Matrix.GeneralLinearGroup σ R) (f : σ → MvPowerSeries σ R) :
    originJacobian (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) =
      P⁻¹.val * originJacobian f * P.val := by
  rw [originJacobian_substComp_linearFamily_left,
    originJacobian_substComp f (constantCoeff_linearFamily P.val),
    originJacobian_linearFamily, Matrix.mul_assoc]

/-- Conjugating a formal coordinate automorphism by `linearFamily P.val` stays a formal
coordinate automorphism. -/
theorem isFormalCoordAuto_conj_linearFamily [Fintype σ] [DecidableEq σ]
    (P : Matrix.GeneralLinearGroup σ R) {f : σ → MvPowerSeries σ R} (hf : IsFormalCoordAuto f) :
    IsFormalCoordAuto (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) :=
  (isFormalCoordAuto_linearFamily P⁻¹).substComp (hf.substComp (isFormalCoordAuto_linearFamily P))

/-- For a diagonal matrix `A`, `linearFamily A i` reduces to `C (A i i) * X i`. -/
theorem linearFamily_of_isDiag [Fintype σ] {A : Matrix σ σ R} (hA : A.IsDiag) (i : σ) :
    linearFamily A i = C (A i i) * X i := by
  rw [linearFamily_apply, Finset.sum_eq_single i]
  · intro j _ hji; rw [hA hji.symm, map_zero, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- For a diagonal vector `d`, `linearFamily (Matrix.diagonal d) i` is `C (d i) * X i`. -/
theorem linearFamily_diagonal [Fintype σ] [DecidableEq σ] (d : σ → R) (i : σ) :
    linearFamily (Matrix.diagonal d) i = C (d i) * X i := by
  simpa using linearFamily_of_isDiag (Matrix.isDiag_diagonal d) i

/-- A diagonal linear family `linearFamily (Matrix.diagonal d)` is a formal coordinate
automorphism if and only if every diagonal entry `d i` is a unit. -/
theorem isFormalCoordAuto_diagonal_iff [Fintype σ] [DecidableEq σ] (d : σ → R) :
    IsFormalCoordAuto (linearFamily (Matrix.diagonal d)) ↔ ∀ i, IsUnit (d i) := by
  rw [isFormalCoordAuto_iff_isUnit_det, originJacobian_linearFamily, Matrix.det_diagonal,
    IsUnit.prod_iff]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i),
    fun h ↦ ⟨constantCoeff_linearFamily _, fun i _ ↦ h i⟩⟩

end LinearFamilyConj

section CoordAutoAndIter
variable {σ R : Type*} [CommRing R]

private lemma cc_auto {f : σ → MvPowerSeries σ R} (hf : IsFormalCoordAuto f) (i : σ) :
    constantCoeff (f i) = 0 := (isFormalCoordAuto_iff.mp hf).1 i

private lemma det_auto [Fintype σ] [DecidableEq σ] {f : σ → MvPowerSeries σ R}
    (hf : IsFormalCoordAuto f) : IsUnit (originJacobian f).det :=
  (isFormalCoordAuto_iff_isUnit_det.mp hf).2

private lemma cc_comp [Finite σ] {f g : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hg₀ : ∀ i, constantCoeff (g i) = 0) (i : σ) :
    constantCoeff (substComp f g i) = 0 := by rw [constantCoeff_substComp f hg₀, hf₀]

/-- Formal coordinate inversion commutes with conjugation by an automorphism `φ`. -/
theorem formalCoordInv_conj [Fintype σ] [DecidableEq σ] {φ f : σ → MvPowerSeries σ R}
    (hφ : IsFormalCoordAuto φ) (hf : IsFormalCoordAuto f) :
    formalCoordInv (substComp (formalCoordInv φ) (substComp f φ)) =
      substComp (formalCoordInv φ) (substComp (formalCoordInv f) φ) := by
  rw [formalCoordInv_substComp hφ.formalCoordInv (hf.substComp hφ),
    formalCoordInv_substComp hf hφ, formalCoordInv_formalCoordInv hφ, substComp_assoc
      (formalCoordInv φ) (constantCoeff_formalCoordInv (cc_auto hf) (det_auto hf)) (cc_auto hφ)]

/-- Semiconjugacy `substComp φ f = substComp g φ` along a constant-free family `φ` passes to
formal coordinate inverses of automorphisms `f, g`. -/
theorem substComp_formalCoordInv_of_semiconj [Fintype σ] [DecidableEq σ]
    {φ f g : σ → MvPowerSeries σ R} (hφ₀ : ∀ i, constantCoeff (φ i) = 0)
    (hf : IsFormalCoordAuto f) (hg : IsFormalCoordAuto g) (h : substComp φ f = substComp g φ) :
    substComp (formalCoordInv g) φ = substComp φ (formalCoordInv f) := by
  have hf0 := cc_auto hf; have hg0 := cc_auto hg
  have hfi := constantCoeff_formalCoordInv hf0 (det_auto hf)
  rw [← substComp_X_right (substComp (formalCoordInv g) φ), ← substComp_formalCoordInv_right hf0
    (det_auto hf), substComp_assoc (formalCoordInv g) hφ₀ (cc_comp hf0 hfi),
    ← substComp_assoc φ hf0 hfi, h, substComp_assoc g hφ₀ hfi,
    ← substComp_assoc (formalCoordInv g) hg0 (cc_comp hφ₀ hfi),
    substComp_formalCoordInv_left hg0 (det_auto hg), X_substComp (cc_comp hφ₀ hfi)]

/-- Conjugacy `substComp φ f = substComp g φ` conjugates `formalCoordInv f` to
`formalCoordInv g`. -/
theorem formalCoordInv_of_semiconj [Fintype σ] [DecidableEq σ]
    {φ f g : σ → MvPowerSeries σ R} (hφ : IsFormalCoordAuto φ)
    (hf : IsFormalCoordAuto f) (hg : IsFormalCoordAuto g) (h : substComp φ f = substComp g φ) :
    formalCoordInv g = substComp φ (substComp (formalCoordInv f) (formalCoordInv φ)) := by
  have hφ0 := cc_auto hφ; have hφi := constantCoeff_formalCoordInv hφ0 (det_auto hφ)
  rw [← substComp_X_right (formalCoordInv g), ← substComp_formalCoordInv_right hφ0 (det_auto hφ),
    ← substComp_assoc (formalCoordInv g) hφ0 hφi,
    substComp_formalCoordInv_of_semiconj hφ0 hf hg h,
    substComp_assoc φ (constantCoeff_formalCoordInv (cc_auto hf) (det_auto hf)) hφi]

/-- The `k`-fold formal compositional iterate of `f : σ → MvPowerSeries σ R` under `substComp`. -/
noncomputable def substCompIter (f : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => X
  | k + 1 => substComp f (substCompIter f k)

/-- Definitional specification of `substCompIter`. -/
theorem substCompIter_def (f : σ → MvPowerSeries σ R) (k : ℕ) :
    substCompIter f k = Nat.rec X (fun _ ih ↦ substComp f ih) k := by
  induction k with | zero => rfl | succ k ih => rw [substCompIter, ih]

/-- The `0`-th formal compositional iterate is `X`. -/
@[simp, grind =] theorem substCompIter_zero (f : σ → MvPowerSeries σ R) :
    substCompIter f 0 = X := by rfl

/-- Step law for `substCompIter`. -/
@[simp, grind =] theorem substCompIter_succ (f : σ → MvPowerSeries σ R) (k : ℕ) :
    substCompIter f (k + 1) = substComp f (substCompIter f k) := by rfl

/-- The `1`-st formal compositional iterate of `f` equals `f`. -/
@[grind =] theorem substCompIter_one (f : σ → MvPowerSeries σ R) :
    substCompIter f 1 = f := substComp_X_right f

/-- Every formal compositional iterate of `X` is `X`. -/
@[simp] theorem substCompIter_X (k : ℕ) : substCompIter (X : σ → MvPowerSeries σ R) k = X := by
  induction k with | zero => rfl | succ k ih => rw [substCompIter_succ, ih, substComp_X_right]

/-- Iterating a constant-free family preserves vanishing of constant coefficients. -/
theorem constantCoeff_substCompIter [Finite σ] {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (k : ℕ) (i : σ) :
    constantCoeff (substCompIter f k i) = 0 := by
  induction k generalizing i
  case zero => exact constantCoeff_X i
  case succ k ih => rw [substCompIter_succ, constantCoeff_substComp f ih, hf₀]

/-- The origin Jacobian of `substCompIter f k` is `(originJacobian f) ^ k`. -/
theorem originJacobian_substCompIter [Fintype σ] [DecidableEq σ] {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (k : ℕ) :
    originJacobian (substCompIter f k) = originJacobian f ^ k := by
  induction k
  case zero => simp
  case succ k ih =>
    rw [substCompIter_succ, originJacobian_substComp f (constantCoeff_substCompIter hf₀ k),
      ih, pow_succ']

/-- Iterates of a formal coordinate automorphism are formal coordinate automorphisms. -/
theorem isFormalCoordAuto_substCompIter [Finite σ] {f : σ → MvPowerSeries σ R}
    (hf : IsFormalCoordAuto f) (k : ℕ) : IsFormalCoordAuto (substCompIter f k) := by
  induction k with | zero => exact isFormalCoordAuto_X | succ k ih => exact hf.substComp ih

/-- Additivity of formal compositional iterates: `f^[m + k] = f^[m] ∘_subst f^[k]`. -/
theorem substCompIter_add [Finite σ] {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (m k : ℕ) :
    substCompIter f (m + k) = substComp (substCompIter f m) (substCompIter f k) := by
  induction m
  case zero =>
    rw [zero_add, substCompIter_zero, X_substComp (constantCoeff_substCompIter hf₀ k)]
  case succ m ih =>
    rw [Nat.succ_add, substCompIter_succ, ih, substCompIter_succ, substComp_assoc f
      (constantCoeff_substCompIter hf₀ m) (constantCoeff_substCompIter hf₀ k)]

/-- Right-multiplication step for `substCompIter`: `f^[k + 1] = f^[k] ∘_subst f`. -/
theorem substCompIter_succ_right [Finite σ] {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (k : ℕ) :
    substCompIter f (k + 1) = substComp (substCompIter f k) f := by
  simpa using substCompIter_add hf₀ k 1

/-- Iterating a linear family raises its matrix to the `k`-th power. -/
theorem substCompIter_linearFamily [Fintype σ] [DecidableEq σ] (A : Matrix σ σ R) (k : ℕ) :
    substCompIter (linearFamily A) k = linearFamily (A ^ k) := by
  induction k
  case zero => simp
  case succ k ih => rw [substCompIter_succ, ih, substComp_linearFamily_linearFamily, pow_succ']

/-- Semiconjugacy `substComp φ f = substComp g φ` intertwines compositional iterates. -/
theorem substComp_substCompIter_of_semiconj [Finite σ] {φ f g : σ → MvPowerSeries σ R}
    (hφ₀ : ∀ i, constantCoeff (φ i) = 0) (hf₀ : ∀ i, constantCoeff (f i) = 0)
    (hg₀ : ∀ i, constantCoeff (g i) = 0) (h : substComp φ f = substComp g φ) (k : ℕ) :
    substComp φ (substCompIter f k) = substComp (substCompIter g k) φ := by
  induction k
  case zero => rw [substCompIter_zero, substCompIter_zero, substComp_X_right, X_substComp hφ₀]
  case succ k ih =>
    rw [substCompIter_succ_right hf₀, substCompIter_succ_right hg₀,
      ← substComp_assoc φ (constantCoeff_substCompIter hf₀ k) hf₀, ih,
      substComp_assoc (substCompIter g k) hφ₀ hf₀, h,
      ← substComp_assoc (substCompIter g k) hg₀ hφ₀]

/-- Conjugation equivariance for `substCompIter`. -/
theorem substCompIter_conj [Fintype σ] [DecidableEq σ] {φ f : σ → MvPowerSeries σ R}
    (hφ : IsFormalCoordAuto φ) (hf₀ : ∀ i, constantCoeff (f i) = 0) (k : ℕ) :
    substCompIter (substComp (formalCoordInv φ) (substComp f φ)) k =
      substComp (formalCoordInv φ) (substComp (substCompIter f k) φ) := by
  have hφ0 := cc_auto hφ; have hφi := constantCoeff_formalCoordInv hφ0 (det_auto hφ)
  have hg₀ := cc_comp hφi (cc_comp hf₀ hφ0)
  rw [← X_substComp (constantCoeff_substCompIter hg₀ k), ← substComp_formalCoordInv_left hφ0
    (det_auto hφ), substComp_assoc (formalCoordInv φ) hφ0 (constantCoeff_substCompIter hg₀ k),
    substComp_substCompIter_of_semiconj hφ0 hg₀ hf₀ (by
      rw [← substComp_assoc φ hφi (cc_comp hf₀ hφ0),
        substComp_formalCoordInv_right hφ0 (det_auto hφ), X_substComp (cc_comp hf₀ hφ0)]) k]

/-- Conjugation by `linearFamily P.val` commutes with `substCompIter`. -/
theorem substCompIter_conj_linearFamily [Fintype σ] [DecidableEq σ]
    (P : Matrix.GeneralLinearGroup σ R) {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (k : ℕ) :
    substCompIter (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) k =
      substComp (linearFamily P⁻¹.val) (substComp (substCompIter f k) (linearFamily P.val)) := by
  simpa [formalCoordInv_linearFamily] using
    substCompIter_conj (isFormalCoordAuto_linearFamily P) hf₀ k

/-- Conjugation by `φ` preserves `k`-periodicity `substCompIter f k = X`. -/
theorem substCompIter_conj_eq_X_iff [Fintype σ] [DecidableEq σ] {φ f : σ → MvPowerSeries σ R}
    (hφ : IsFormalCoordAuto φ) (hf₀ : ∀ i, constantCoeff (f i) = 0) (k : ℕ) :
    substCompIter (substComp (formalCoordInv φ) (substComp f φ)) k = X ↔
      substCompIter f k = X := by
  have hφ0 := cc_auto hφ; have hφi := constantCoeff_formalCoordInv hφ0 (det_auto hφ)
  have hfk0 := constantCoeff_substCompIter hf₀ k; rw [substCompIter_conj hφ hf₀ k]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, X_substComp hφ0, substComp_formalCoordInv_left hφ0 (det_auto hφ)]⟩
  have h1 := congrArg (fun u ↦ substComp (substComp φ u) (formalCoordInv φ)) h
  rwa [← substComp_assoc φ hφi (cc_comp hfk0 hφ0),
    substComp_formalCoordInv_right hφ0 (det_auto hφ),
    X_substComp (cc_comp hfk0 hφ0), substComp_assoc (substCompIter f k) hφ0 hφi,
    substComp_formalCoordInv_right hφ0 (det_auto hφ), substComp_X_right, substComp_X_right,
    substComp_formalCoordInv_right hφ0 (det_auto hφ)] at h1

/-- Conjugation by `linearFamily P.val` preserves `k`-periodicity `substCompIter f k = X`. -/
theorem substCompIter_conj_linearFamily_eq_X_iff [Fintype σ] [DecidableEq σ]
    (P : Matrix.GeneralLinearGroup σ R) {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (k : ℕ) :
    substCompIter (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) k = X ↔
      substCompIter f k = X := by
  simpa [formalCoordInv_linearFamily] using
    substCompIter_conj_eq_X_iff (isFormalCoordAuto_linearFamily P) hf₀ k

end CoordAutoAndIter

section DiagonalBridge
variable {σ R : Type*} [CommRing R]

/-- When `originJacobian g` is diagonal, `homogeneousComponent 1 (g i)` is a single monomial. -/
theorem homogeneousComponent_one_eq_C_mul_X_of_isDiag [Finite σ] {g : σ → MvPowerSeries σ R}
    (hg : (originJacobian g).IsDiag) (i : σ) :
    homogeneousComponent 1 (g i) = C (originJacobian g i i) * X i := by
  cases nonempty_fintype σ
  rw [homogeneousComponent_one_eq_linearFamily, linearFamily_of_isDiag hg i]

/-- **Jacobian diagonalization bridge**: any formal coordinate automorphism `f` with
diagonalizable origin Jacobian conjugates via `linearFamily P.val` to diagonal linear part. -/
theorem exists_conj_linearFamily_isDiag [Fintype σ] [DecidableEq σ]
    {f : σ → MvPowerSeries σ R} (hf : IsFormalCoordAuto f)
    (hdiag : PaperLib.Matrix.IsDiagonalizable (originJacobian f)) :
    ∃ P : Matrix.GeneralLinearGroup σ R,
      IsFormalCoordAuto (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) ∧
      (originJacobian
        (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val)))).IsDiag ∧
      ∀ i, homogeneousComponent 1
          (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val)) i) =
        C (originJacobian
          (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) i i) * X i := by
  rcases (PaperLib.Matrix.isDiagonalizable_iff _).mp hdiag with ⟨P, d, hP⟩
  have hPdiag : (P⁻¹.val * originJacobian f * P.val).IsDiag := by
    rw [hP]; exact Matrix.isDiag_diagonal d
  exact ⟨P, isFormalCoordAuto_conj_linearFamily P hf, by rwa [originJacobian_conj_linearFamily],
    fun i ↦ homogeneousComponent_one_eq_C_mul_X_of_isDiag
      (by rwa [originJacobian_conj_linearFamily]) i⟩

/-- **Periodic diagonalization reduction**: over an algebraically closed field `K`, any
`m`-periodic formal coordinate automorphism (`(m : K) ≠ 0`) conjugates to diagonal linear part. -/
theorem exists_conj_linearFamily_isDiag_of_substCompIter_eq_X {σ K : Type*} [Fintype σ]
    [DecidableEq σ] [Field K] [IsAlgClosed K] {f : σ → MvPowerSeries σ K}
    (hf : IsFormalCoordAuto f) {m : ℕ} (hm : (m : K) ≠ 0) (hfm : substCompIter f m = X) :
    ∃ P : Matrix.GeneralLinearGroup σ K,
      IsFormalCoordAuto (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) ∧
      substCompIter
        (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) m = X ∧
      (originJacobian
        (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val)))).IsDiag ∧
      ∀ i, homogeneousComponent 1
          (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val)) i) =
        C (originJacobian
          (substComp (linearFamily P⁻¹.val) (substComp f (linearFamily P.val))) i i) * X i := by
  have hf0 := cc_auto hf
  obtain ⟨P, hauto, hJdiag, hhom⟩ := exists_conj_linearFamily_isDiag hf
    (isDiagonalizable_of_pow_eq_one hm (by
      rw [← originJacobian_substCompIter hf0 m, hfm, originJacobian_X]))
  exact ⟨P, hauto, (substCompIter_conj_linearFamily_eq_X_iff P hf0 m).mpr hfm, hJdiag, hhom⟩

/-- Non-vacuity witness: a nonlinear `2`-periodic formal coordinate automorphism over `ℂ` with
non-diagonal origin Jacobian `swapTwoComplex`. -/
theorem exists_nonlinear_periodic_nonDiag_jacobian_complex :
    ∃ f : Fin 2 → MvPowerSeries (Fin 2) ℂ,
      IsFormalCoordAuto f ∧ substCompIter f 2 = X ∧
      ¬ (originJacobian f).IsDiag ∧ f ≠ linearFamily (originJacobian f) := by
  let φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := shearQuadAuto 0
  let A := swapTwoComplex; let s : Fin 2 → MvPowerSeries (Fin 2) ℂ := linearFamily A
  let f : Fin 2 → MvPowerSeries (Fin 2) ℂ := substComp (formalCoordInv φ) (substComp s φ)
  have hφ : IsFormalCoordAuto φ := isFormalCoordAuto_shearQuadAuto 0; have hφ0 := cc_auto hφ
  have hsq : A ^ 2 = 1 := by
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hs : IsFormalCoordAuto s :=
    isFormalCoordAuto_linearFamily ⟨A, A, by simpa [sq] using hsq, by simpa [sq] using hsq⟩
  have hs0 := cc_auto hs
  have hJ : originJacobian f = A := by
    rw [originJacobian_substComp _ (cc_comp hs0 hφ0), originJacobian_substComp s hφ0,
      originJacobian_formalCoordInv hφ0 (det_auto hφ), show originJacobian φ = 1 from by simp [φ],
      inv_one, Matrix.one_mul, show originJacobian s = A from by simp [s], Matrix.mul_one]
  have hf1 : f 1 = X 0 + X 0 ^ 2 := by
    have hinv1 : formalCoordInv φ 1 = X 1 := by
      have hc := congrFun (substComp_formalCoordInv_right hφ0 (det_auto hφ)) 1
      rwa [substComp_apply, show φ 1 = X 1 from shearQuadAuto_apply_of_ne (by decide), subst_X
        (hasSubst_of_constantCoeff_zero (constantCoeff_formalCoordInv hφ0 (det_auto hφ)))] at hc
    have hs1 : s 1 = X 0 := by dsimp [s, A]; rw [linearFamily_apply, Fin.sum_univ_two]; simp
    dsimp [f]; rw [substComp_apply, hinv1, subst_X (hasSubst_of_constantCoeff_zero
      (cc_comp hs0 hφ0)), substComp_apply, hs1, subst_X (hasSubst_of_constantCoeff_zero hφ0)]
    exact shearQuadAuto_apply_self 0
  exact ⟨f, hφ.formalCoordInv.substComp (hs.substComp hφ),
    (substCompIter_conj_eq_X_iff hφ hs0 2).mpr
      (by rw [show s = linearFamily A from rfl, substCompIter_linearFamily, hsq,
        linearFamily_one]),
    fun h ↦ by have h01 : A 0 1 = 0 := hJ ▸ h (by decide); simp [A] at h01,
    fun heq ↦ by
      have hc := congrArg (coeff (Finsupp.single 0 2)) (congrFun heq 1)
      rw [hf1, hJ, linearFamily_apply, Fin.sum_univ_two] at hc
      simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff] at hc⟩

end DiagonalBridge

section CoordAutoBridge

section
variable {σ R : Type*} [CommRing R]

/-- Evaluating the `k`-th group power `φ ^ k` in `CoordAuto σ R` equals the `k`-fold formal
compositional iterate `substCompIter φ k`. -/
theorem coordAuto_coe_pow [Finite σ] (φ : CoordAuto σ R) (k : ℕ) :
    ((φ ^ k : CoordAuto σ R) : σ → MvPowerSeries σ R) = substCompIter φ k := by
  induction k with
  | zero => rw [pow_zero, coe_one, substCompIter_zero]
  | succ k ih => rw [pow_succ', coe_mul, ih, substCompIter_succ]

/-- The linear section `CoordAuto.linearSection` commutes with natural-number powers. -/
theorem linearSection_pow [Fintype σ] [DecidableEq σ] (A : Matrix.GeneralLinearGroup σ R)
    (k : ℕ) : (linearSection A) ^ k = linearSection (A ^ k) :=
  (map_pow linearSection A k).symm

end

/-- **Periodic diagonalization reduction in `CoordAuto`**: over an algebraically closed field `K`,
any `φ : CoordAuto σ K` satisfying `φ ^ m = 1` with `(m : K) ≠ 0` conjugates by `linearSection P`
to an automorphism with diagonal origin Jacobian. -/
theorem conj_isDiag_of_pow_eq_one {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    [IsAlgClosed K] {φ : CoordAuto σ K} {m : ℕ} (hm : (m : K) ≠ 0) (hφm : φ ^ m = 1) :
    ∃ P : Matrix.GeneralLinearGroup σ K,
      (originJacobian
        ((linearSection P⁻¹ * φ * linearSection P : CoordAuto σ K) :
          σ → MvPowerSeries σ K)).IsDiag := by
  have hfm : substCompIter (φ : σ → MvPowerSeries σ K) m = X := by
    rw [← coordAuto_coe_pow, hφm, coe_one]
  obtain ⟨P, -, -, hJdiag, -⟩ :=
    exists_conj_linearFamily_isDiag_of_substCompIter_eq_X φ.isFormalCoordAuto hm hfm
  refine ⟨P, ?_⟩
  rwa [mul_assoc, coe_mul, coe_mul, linearSection_apply, linearSection_apply]

end CoordAutoBridge

end Papers.arxiv_2206_05525
