module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2201_06518.VibroAcoustic
import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

/-!
# Companion First-Order Realizations and Dual Generalized Lyapunov Equations

First-order companion descriptor realizations of constant-coefficient second-order systems on
`n ⊕ n`, Schur-complement determinant and transfer-function equivalence, dual generalized
controllability and observability Lyapunov equations, Hurwitz Gramian existence and uniqueness,
partitioned Cholesky Gramian factorizations, zero-damping and unstable-eigenvalue Lyapunov
obstructions, and exact rational `Fin 2` Hurwitz-stable SPD witnesses under standard Lean axioms.

## Main declarations
* `compE`, `compA`, `compB`, `compD`, `compTransfer`, `det_sub_compA`, `isUnit_sub_compA_iff`,
  `comp_state_iff`, `compTransfer_eq_quad_inv`, `compTransfer_complex_eq_sotfTransfer`.
* `IsCompCtrlLyapunov`, `IsCompObsLyapunov`, `compStdA`, `compStdB`, `isCompCtrlLyapunov_iff_std`,
  `isCompObsLyapunov_iff_std`, `compCtrlGramian`, `compObsGramian`, `compCtrlGramian_properties`,
  `compObsGramian_properties`, `existsUnique_isCompCtrlLyapunov`,
  `existsUnique_isCompObsLyapunov`,
  `not_exists_posSemidef_compCtrlLyapunov_of_unstable_eigenvector`.
* `IsPartGramianFactor`, `exists_isPartGramianFactor_of_posDef`,
  `not_exists_isSymm_compCtrlLyapunov_of_damping_zero`, `companion_lyapunov_witness_fin_two`.

## Source correspondence
Formalizes Section 3.4 (`sections/mor.tex`, lines 538–575) and Section 4
remarks (`sections/numerics.tex`, lines 276–277, 544–545) of Q. Aumann and S. W. R. Werner
(`arXiv:2201.06518v1`).

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2201_06518
open Matrix

/-! ### 1. First-Order Companion Descriptor Realization on `n ⊕ n` -/

section CompanionRealization
variable {n m p q R : Type*}

/-- Companion descriptor matrix `fromBlocks 1 0 0 M` on `n ⊕ n`. -/
def compE [DecidableEq n] [CommRing R] (M : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 1 0 0 M
/-- Definitional expansion of `compE`. -/
theorem compE_def [DecidableEq n] [CommRing R] (M : Matrix n n R) :
    compE M = fromBlocks 1 0 0 M := by rfl
/-- Transpose formula for `compE`. -/
@[simp] theorem compE_transpose [DecidableEq n] [CommRing R] (M : Matrix n n R) :
    (compE M)ᵀ = compE Mᵀ := by simp [compE_def, fromBlocks_transpose]
/-- Companion state matrix `fromBlocks 0 1 (-K) (-C)` on `n ⊕ n`. -/
def compA [DecidableEq n] [CommRing R] (K C : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 0 1 (-K) (-C)
/-- Definitional expansion of `compA`. -/
theorem compA_def [DecidableEq n] [CommRing R] (K C : Matrix n n R) :
    compA K C = fromBlocks 0 1 (-K) (-C) := by rfl
/-- Companion input matrix `fromRows 0 F` mapping `m` into `n ⊕ n`. -/
def compB [CommRing R] (F : Matrix n m R) : Matrix (n ⊕ n) m R := fromRows 0 F
/-- Definitional expansion of `compB`. -/
theorem compB_def [CommRing R] (F : Matrix n m R) : compB F = fromRows 0 F := by rfl
/-- Companion output matrix `fromCols G 0` mapping `n ⊕ n` into `p`. -/
def compD [CommRing R] (G : Matrix p n R) : Matrix p (n ⊕ n) R := fromCols G 0
/-- Definitional expansion of `compD`. -/
theorem compD_def [CommRing R] (G : Matrix p n R) : compD G = fromCols G 0 := by rfl
/-- First-order descriptor transfer function `D * (s • E - A)⁻¹ * B`. -/
noncomputable def compTransfer [Fintype q] [DecidableEq q] [CommRing R]
    (E A : Matrix q q R) (B : Matrix q m R) (D : Matrix p q R) (s : R) : Matrix p m R :=
  D * (s • E - A)⁻¹ * B
/-- Definitional expansion of `compTransfer`. -/
theorem compTransfer_def [Fintype q] [DecidableEq q] [CommRing R]
    (E A : Matrix q q R) (B : Matrix q m R) (D : Matrix p q R) (s : R) :
    compTransfer E A B D s = D * (s • E - A)⁻¹ * B := by rfl
/-- Vanishing of `compTransfer` for zero output matrix. -/
@[simp] theorem compTransfer_zero_output [Fintype q] [DecidableEq q] [CommRing R]
    (E A : Matrix q q R) (B : Matrix q m R) (s : R) :
    compTransfer E A B (0 : Matrix p q R) s = 0 := by simp [compTransfer_def]
/-- Compatibility of `compE` with `Complex.ofReal`. -/
theorem compE_map_ofReal [DecidableEq n] (M : Matrix n n ℝ) :
    (compE M).map Complex.ofReal = compE (M.map Complex.ofReal) := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [compE_def, h]
/-- Compatibility of `compA` with `Complex.ofReal`. -/
theorem compA_map_ofReal [DecidableEq n] (K C : Matrix n n ℝ) :
    (compA K C).map Complex.ofReal = compA (K.map Complex.ofReal) (C.map Complex.ofReal) := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [compA_def, h]
/-- Compatibility of `compB` with `Complex.ofReal`. -/
theorem compB_map_ofReal (F : Matrix n m ℝ) :
    (compB F).map Complex.ofReal = compB (F.map Complex.ofReal) := by
  ext (i | i) j <;> simp [compB_def]
/-- Compatibility of `compD` with `Complex.ofReal`. -/
theorem compD_map_ofReal (G : Matrix p n ℝ) :
    (compD G).map Complex.ofReal = compD (G.map Complex.ofReal) := by
  ext i (j | j) <;> simp [compD_def]
private theorem sub_compA_eq_fromBlocks [DecidableEq n] [CommRing R] (M C K : Matrix n n R)
    (s : R) : s • compE M - compA K C = fromBlocks (s • 1) (-1) K (s • M + C) := by
  ext (i | i) (j | j) <;> simp [compE_def, compA_def, sub_neg_eq_add]

private theorem det_symplecticSwap_eq_one [Fintype n] [DecidableEq n] [CommRing R] :
    (fromBlocks (0 : Matrix n n R) (1 : Matrix n n R) (-1) 0).det = 1 := by
  have hfac : fromBlocks (0 : Matrix n n R) (1 : Matrix n n R) (-1) 0 =
      fromBlocks (1 : Matrix n n R) (1 : Matrix n n R) (0 : Matrix n n R) 1 *
        fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (-1) 1 *
        fromBlocks (1 : Matrix n n R) (1 : Matrix n n R) (0 : Matrix n n R) 1 := by
    simp [fromBlocks_multiply]
  rw [hfac, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]; simp
/-- **Schur-complement determinant identity**: `(s • compE M - compA K C).det` equals the
determinant of `(s ^ 2) • M + s • C + K`. -/
theorem det_sub_compA [Fintype n] [DecidableEq n] [CommRing R] (M C K : Matrix n n R) (s : R) :
    (s • compE M - compA K C).det = ((s ^ 2) • M + s • C + K).det := by
  let W : Matrix (n ⊕ n) (n ⊕ n) R :=
    fromBlocks (1 : Matrix n n R) 0 (s • 1) 1 * fromBlocks 0 1 (-1) 0
  have hWdet : W.det = 1 := by
    rw [det_mul, det_fromBlocks_zero₁₂, det_symplecticSwap_eq_one]; simp
  have hprod : (s • compE M - compA K C) * W =
      fromBlocks 1 0 (-(s • M + C)) ((s ^ 2) • M + s • C + K) := by
    dsimp [W]; rw [sub_compA_eq_fromBlocks, ← Matrix.mul_assoc, fromBlocks_multiply,
      fromBlocks_multiply]; ext (i | i) (j | j) <;> simp [sq, mul_smul, add_comm]
  have hdet := congrArg Matrix.det hprod
  rwa [det_mul, hWdet, mul_one, det_fromBlocks_zero₁₂, det_one, one_mul] at hdet
/-- Invertibility equivalence between `s • compE M - compA K C` and `(s ^ 2) • M + s • C + K`. -/
theorem isUnit_sub_compA_iff [Fintype n] [DecidableEq n] [CommRing R] (M C K : Matrix n n R)
    (s : R) : IsUnit (s • compE M - compA K C) ↔ IsUnit ((s ^ 2) • M + s • C + K) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_sub_compA]
/-- Equivalence between the first-order companion state equation on `Sum.elim x_p x_v` and the
coupled equations `x_v = s • x_p` and `((s ^ 2) • M + s • C + K) *ᵥ x_p = F *ᵥ u`. -/
theorem comp_state_iff [Fintype n] [DecidableEq n] [Fintype m] [CommRing R]
    (M C K : Matrix n n R) (F : Matrix n m R) (s : R) (x_p x_v : n → R) (u : m → R) :
    (s • compE M - compA K C) *ᵥ Sum.elim x_p x_v = compB F *ᵥ u ↔
      x_v = s • x_p ∧ ((s ^ 2) • M + s • C + K) *ᵥ x_p = F *ᵥ u := by
  rw [sub_compA_eq_fromBlocks, compB_def, fromBlocks_mulVec, fromRows_mulVec, Sum.elim_eq_iff]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, one_mulVec, neg_mulVec,
    add_mulVec, zero_mulVec, sq, mul_smul]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hxv, h2⟩ ↦ ?_⟩
  · have hxv : x_v = s • x_p := funext fun i ↦ by
      have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, ← sub_eq_add_neg] at hi
      exact (sub_eq_zero.mp hi).symm
    rw [hxv, mulVec_smul, mulVec_smul] at h2
    exact ⟨hxv, by rw [← h2]; ext i; simp only [Pi.add_apply, Pi.smul_apply]; ring⟩
  · subst hxv; refine ⟨by ext i; simp, ?_⟩
    rw [mulVec_smul, mulVec_smul, ← h2]; ext i; simp only [Pi.add_apply, Pi.smul_apply]; ring
/-- Action of `compD G` on a partitioned state vector `Sum.elim x_p x_v` extracts `G *ᵥ x_p`. -/
@[simp] theorem compD_mulVec_elim [Fintype n] [CommRing R] (G : Matrix p n R) (x_p x_v : n → R) :
    compD G *ᵥ Sum.elim x_p x_v = G *ᵥ x_p := by rw [compD_def, fromCols_mulVec_sumElim]; simp
private theorem sub_compA_inv_eq_of_isUnit [Fintype n] [DecidableEq n] [CommRing R]
    {M C K : Matrix n n R} {s : R} (hQ : IsUnit ((s ^ 2) • M + s • C + K)) :
    (s • compE M - compA K C)⁻¹ =
      let Q := (s ^ 2) • M + s • C + K; let L := s • M + C
      fromBlocks (Q⁻¹ * L) Q⁻¹ (-1 + s • (Q⁻¹ * L)) (s • Q⁻¹) := by
  set Q : Matrix n n R := (s ^ 2) • M + s • C + K; set L : Matrix n n R := s • M + C
  have hQQinv : Q * Q⁻¹ = 1 := mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ)
  have hQeq : K + s • L = Q := by dsimp [Q, L]; ext i j; simp [sq, mul_assoc, add_comm]
  apply inv_eq_right_inv; rw [sub_compA_eq_fromBlocks, fromBlocks_multiply, ← fromBlocks_one]
  congr 1; · simp
  · simp
  · calc K * (Q⁻¹ * L) + L * (-1 + s • (Q⁻¹ * L))
        = K * (Q⁻¹ * L) + (-L + (s • L) * (Q⁻¹ * L)) := by
            rw [Matrix.mul_add L, Matrix.mul_neg L, Matrix.mul_one L, Matrix.mul_smul L,
              Matrix.smul_mul]
      _ = (K + s • L) * (Q⁻¹ * L) - L := by
            rw [Matrix.add_mul K (s • L) (Q⁻¹ * L), sub_eq_add_neg, add_assoc]
            congr 1; exact add_comm _ _
      _ = 0 := by rw [hQeq, ← Matrix.mul_assoc, hQQinv, Matrix.one_mul, sub_self]
  · calc K * Q⁻¹ + L * (s • Q⁻¹) = (K + s • L) * Q⁻¹ := by simp [Matrix.add_mul]
      _ = 1 := by rw [hQeq, hQQinv]
/-- **Unconditional companion transfer-function equivalence**: over any commutative ring `R`,
`compTransfer (compE M) (compA K C) (compB F) (compD G) s` equals
`G * ((s ^ 2) • M + s • C + K)⁻¹ * F` at every `s : R`. -/
theorem compTransfer_eq_quad_inv [Fintype n] [DecidableEq n] [CommRing R]
    (M C K : Matrix n n R) (F : Matrix n m R) (G : Matrix p n R) (s : R) :
    compTransfer (compE M) (compA K C) (compB F) (compD G) s =
      G * ((s ^ 2) • M + s • C + K)⁻¹ * F := by
  by_cases hQ : IsUnit ((s ^ 2) • M + s • C + K)
  · rw [compTransfer_def, sub_compA_inv_eq_of_isUnit hQ, compD_def, compB_def,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp
  · have hP : ¬ IsUnit (s • compE M - compA K C) := by rwa [isUnit_sub_compA_iff]
    rw [compTransfer_def, nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hP),
      nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hQ)]; simp
/-- Equivalence between `compTransfer` of the complex companion realization and `sotfTransfer`. -/
theorem compTransfer_complex_eq_sotfTransfer [Fintype n] [DecidableEq n]
    (M C K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    compTransfer (compE M) (compA K C) (compB F) (compD G) s = sotfTransfer M C K F G s := by
  rw [compTransfer_eq_quad_inv, sotfTransfer_eq_mul_inv_mul]
end CompanionRealization

/-! ### 2. Dual Generalized Lyapunov Equations and Hurwitz Existence/Uniqueness -/

/-- Determinant of `compE M` equals `M.det`. -/
@[simp] theorem det_compE {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) : (compE M).det = M.det := by
  rw [compE_def, det_fromBlocks_zero₁₂, det_one, one_mul]
/-- `compE M` is invertible if and only if `M` is invertible. -/
@[simp] theorem isUnit_compE_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) : IsUnit (compE M) ↔ IsUnit M := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_compE]
/-- Explicit block inverse of `compE M` when `M` is invertible. -/
theorem compE_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {M : Matrix n n R}
    (hM : IsUnit M) : (compE M)⁻¹ = fromBlocks 1 0 0 M⁻¹ := by
  apply inv_eq_right_inv
  rw [compE_def, fromBlocks_multiply, mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM)]
  simp [fromBlocks_one]

section RealDualLyapunov
variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Generalized companion controllability Lyapunov equation on `n ⊕ n`. -/
def IsCompCtrlLyapunov [Fintype m] (M C K : Matrix n n ℝ) (F : Matrix n m ℝ)
    (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Prop :=
  compA K C * P * (compE M)ᵀ + compE M * P * (compA K C)ᵀ + compB F * (compB F)ᵀ = 0
/-- Equivalence characterization of `IsCompCtrlLyapunov`. -/
@[simp, grind =] theorem isCompCtrlLyapunov_iff [Fintype m] (M C K : Matrix n n ℝ)
    (F : Matrix n m ℝ) (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) : IsCompCtrlLyapunov M C K F P ↔
      compA K C * P * (compE M)ᵀ + compE M * P * (compA K C)ᵀ + compB F * (compB F)ᵀ = 0 := by
  exact Iff.rfl
/-- Generalized companion observability Lyapunov equation on `n ⊕ n`. -/
def IsCompObsLyapunov [Fintype p] (M C K : Matrix n n ℝ) (G : Matrix p n ℝ)
    (Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Prop :=
  (compA K C)ᵀ * Q * compE M + (compE M)ᵀ * Q * compA K C + (compD G)ᵀ * compD G = 0
/-- Equivalence characterization of `IsCompObsLyapunov`. -/
@[simp, grind =] theorem isCompObsLyapunov_iff [Fintype p] (M C K : Matrix n n ℝ)
    (G : Matrix p n ℝ) (Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) : IsCompObsLyapunov M C K G Q ↔
      (compA K C)ᵀ * Q * compE M + (compE M)ᵀ * Q * compA K C + (compD G)ᵀ * compD G = 0 := by
  exact Iff.rfl
/-- Standard first-order companion drift matrix `(compE M)⁻¹ * compA K C`. -/
noncomputable def compStdA (M C K : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  (compE M)⁻¹ * compA K C
/-- Definitional expansion of `compStdA`. -/
theorem compStdA_def (M C K : Matrix n n ℝ) : compStdA M C K = (compE M)⁻¹ * compA K C := by rfl
/-- Standard first-order companion input matrix `(compE M)⁻¹ * compB F`. -/
noncomputable def compStdB (M : Matrix n n ℝ) (F : Matrix n m ℝ) : Matrix (n ⊕ n) m ℝ :=
  (compE M)⁻¹ * compB F
/-- Definitional expansion of `compStdB`. -/
theorem compStdB_def (M : Matrix n n ℝ) (F : Matrix n m ℝ) :
    compStdB M F = (compE M)⁻¹ * compB F := by rfl
/-- Explicit block representation `fromBlocks 0 1 (-M⁻¹ * K) (-M⁻¹ * C)` of `compStdA M C K`. -/
theorem compStdA_eq_fromBlocks {M : Matrix n n ℝ} (hM : IsUnit M) (C K : Matrix n n ℝ) :
    compStdA M C K = fromBlocks 0 1 (-M⁻¹ * K) (-M⁻¹ * C) := by
  rw [compStdA_def, compE_inv hM, compA_def, fromBlocks_multiply]; simp
/-- Explicit block representation `fromRows 0 (M⁻¹ * F)` of `compStdB M F`. -/
theorem compStdB_eq_fromRows {M : Matrix n n ℝ} (hM : IsUnit M) (F : Matrix n m ℝ) :
    compStdB M F = fromRows 0 (M⁻¹ * F) := by
  rw [compStdB_def, compE_inv hM, compB_def, fromBlocks_mul_fromRows]; simp
private theorem compE_mul_inv {M : Matrix n n ℝ} (hM : IsUnit M) : compE M * (compE M)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ((isUnit_compE_iff M).mpr hM))
private theorem inv_mul_compE {M : Matrix n n ℝ} (hM : IsUnit M) : (compE M)⁻¹ * compE M = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ((isUnit_compE_iff M).mpr hM))

/-- Equivalence between `IsCompCtrlLyapunov` and the standard ODE controllability Lyapunov
equation for `(compStdA M C K, compStdB M F)` when `M` is invertible. -/
theorem isCompCtrlLyapunov_iff_std [Fintype m] {M : Matrix n n ℝ} (hM : IsUnit M)
    (C K : Matrix n n ℝ) (F : Matrix n m ℝ) (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    IsCompCtrlLyapunov M C K F P ↔
      compStdA M C K * P + P * (compStdA M C K)ᵀ = -(compStdB M F * (compStdB M F)ᵀ) := by
  have hEA : compE M * compStdA M C K = compA K C := by
    rw [compStdA_def, ← Matrix.mul_assoc, compE_mul_inv hM, Matrix.one_mul]
  have hEB : compE M * compStdB M F = compB F := by
    rw [compStdB_def, ← Matrix.mul_assoc, compE_mul_inv hM, Matrix.one_mul]
  let S := compStdA M C K * P + P * (compStdA M C K)ᵀ + compStdB M F * (compStdB M F)ᵀ
  have hcong : compA K C * P * (compE M)ᵀ + compE M * P * (compA K C)ᵀ +
      compB F * (compB F)ᵀ = compE M * S * (compE M)ᵀ := by
    dsimp [S]; rw [← hEA, ← hEB, transpose_mul, transpose_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [isCompCtrlLyapunov_iff, hcong]; refine ⟨fun h0 ↦ ?_, fun hS ↦ ?_⟩
  · have hET : (compE M)ᵀ * ((compE M)⁻¹)ᵀ = 1 := by
      rw [← transpose_mul, inv_mul_compE hM, transpose_one]
    have hS : S = 0 := by
      calc S = ((compE M)⁻¹ * compE M) * S * ((compE M)ᵀ * ((compE M)⁻¹)ᵀ) := by
            rw [inv_mul_compE hM, hET, Matrix.one_mul, Matrix.mul_one]
        _ = (compE M)⁻¹ * (compE M * S * (compE M)ᵀ) * ((compE M)⁻¹)ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_left hS
  · have h0 : S = 0 := by dsimp [S]; rw [hS, neg_add_cancel]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- Equivalence between `IsCompObsLyapunov` and the standard Lyapunov equation for
`((compStdA M C K)ᵀ, (compD G)ᵀ)` in `(compE M)ᵀ * Q * compE M` when `M` is invertible. -/
theorem isCompObsLyapunov_iff_std [Fintype p] {M : Matrix n n ℝ} (hM : IsUnit M)
    (C K : Matrix n n ℝ) (G : Matrix p n ℝ) (Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    IsCompObsLyapunov M C K G Q ↔
      (compStdA M C K)ᵀ * ((compE M)ᵀ * Q * compE M) +
        ((compE M)ᵀ * Q * compE M) * compStdA M C K = -((compD G)ᵀ * compD G) := by
  have hEA : compE M * compStdA M C K = compA K C := by
    rw [compStdA_def, ← Matrix.mul_assoc, compE_mul_inv hM, Matrix.one_mul]
  have hAT : (compStdA M C K)ᵀ * (compE M)ᵀ = (compA K C)ᵀ := by rw [← transpose_mul, hEA]
  have lhs_eq : (compStdA M C K)ᵀ * ((compE M)ᵀ * Q * compE M) +
      ((compE M)ᵀ * Q * compE M) * compStdA M C K =
      (compA K C)ᵀ * Q * compE M + (compE M)ᵀ * Q * compA K C := by
    simp only [← Matrix.mul_assoc, hAT]; simp only [Matrix.mul_assoc, hEA]
  rw [isCompObsLyapunov_iff, lhs_eq]
  exact ⟨eq_neg_of_add_eq_zero_left, fun h ↦ by rw [h, neg_add_cancel]⟩

/-- Infinite-horizon companion controllability Gramian on `n ⊕ n`. -/
noncomputable def compCtrlGramian [Fintype m] (M C K : Matrix n n ℝ) (F : Matrix n m ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ := infiniteControllabilityGramian (compStdA M C K) (compStdB M F)
/-- Definitional expansion of `compCtrlGramian`. -/
theorem compCtrlGramian_def [Fintype m] (M C K : Matrix n n ℝ) (F : Matrix n m ℝ) :
    compCtrlGramian M C K F =
      infiniteControllabilityGramian (compStdA M C K) (compStdB M F) := by rfl
/-- Infinite-horizon companion observability Gramian on `n ⊕ n`. -/
noncomputable def compObsGramian [Fintype p] (M C K : Matrix n n ℝ) (G : Matrix p n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  ((compE M)⁻¹)ᵀ * infiniteControllabilityGramian (compStdA M C K)ᵀ (compD G)ᵀ * (compE M)⁻¹
/-- Definitional expansion of `compObsGramian`. -/
theorem compObsGramian_def [Fintype p] (M C K : Matrix n n ℝ) (G : Matrix p n ℝ) :
    compObsGramian M C K G = ((compE M)⁻¹)ᵀ *
      infiniteControllabilityGramian (compStdA M C K)ᵀ (compD G)ᵀ * (compE M)⁻¹ := by rfl
private theorem compE_transpose_mul_compObsGramian_mul [Fintype p] {M : Matrix n n ℝ}
    (hM : IsUnit M) (C K : Matrix n n ℝ) (G : Matrix p n ℝ) :
    (compE M)ᵀ * compObsGramian M C K G * compE M =
      infiniteControllabilityGramian (compStdA M C K)ᵀ (compD G)ᵀ := by
  have hET : (compE M)ᵀ * ((compE M)⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, inv_mul_compE hM, transpose_one]
  rw [compObsGramian_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hET, Matrix.one_mul,
    Matrix.mul_assoc, inv_mul_compE hM, Matrix.mul_one]

/-- **Companion controllability Gramian characterization**: under `IsUnit M` and Hurwitz
stability of `compStdA M C K`, `compCtrlGramian M C K F` uniquely solves `IsCompCtrlLyapunov`,
is symmetric and positive semidefinite, and is positive definite if and only if
`(compStdA M C K, compStdB M F)` is controllable. -/
theorem compCtrlGramian_properties [Fintype m] {M C K : Matrix n n ℝ} (hM : IsUnit M)
    (hHurw : (compStdA M C K).IsHurwitzStable) (F : Matrix n m ℝ) :
    IsCompCtrlLyapunov M C K F (compCtrlGramian M C K F) ∧
    (∀ P, IsCompCtrlLyapunov M C K F P → P = compCtrlGramian M C K F) ∧
    (compCtrlGramian M C K F).IsSymm ∧ (compCtrlGramian M C K F).PosSemidef ∧
    ((compCtrlGramian M C K F).PosDef ↔ (compStdA M C K).IsControllable (compStdB M F)) := by
  refine ⟨?_, fun P hP ↦ ?_, ?_, ?_, ?_⟩
  · rw [isCompCtrlLyapunov_iff_std hM, compCtrlGramian_def]
    exact hHurw.mul_infiniteControllabilityGramian_add_mul_transpose _
  · rw [isCompCtrlLyapunov_iff_std hM] at hP; rw [compCtrlGramian_def]
    exact hHurw.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hP
  · rw [compCtrlGramian_def]; exact isSymm_infiniteControllabilityGramian _ _
  · rw [compCtrlGramian_def]; exact posSemidef_infiniteControllabilityGramian _ _
  · rw [compCtrlGramian_def]; exact hHurw.posDef_infiniteControllabilityGramian_iff _

/-- **Existence and uniqueness of the companion controllability Gramian** under `IsUnit M` and
Hurwitz stability of `compStdA M C K`. -/
theorem existsUnique_isCompCtrlLyapunov [Fintype m] {M C K : Matrix n n ℝ} (hM : IsUnit M)
    (hHurw : (compStdA M C K).IsHurwitzStable) (F : Matrix n m ℝ) :
    ∃! P : Matrix (n ⊕ n) (n ⊕ n) ℝ, IsCompCtrlLyapunov M C K F P :=
  ⟨compCtrlGramian M C K F, (compCtrlGramian_properties hM hHurw F).1,
    (compCtrlGramian_properties hM hHurw F).2.1⟩

/-- **Companion observability Gramian characterization**: under `IsUnit M` and Hurwitz stability
of `compStdA M C K`, `compObsGramian M C K G` uniquely solves `IsCompObsLyapunov`, is symmetric
and positive semidefinite, and is positive definite if and only if
`((compStdA M C K)ᵀ, (compD G)ᵀ)` is controllable. -/
theorem compObsGramian_properties [Fintype p] {M C K : Matrix n n ℝ} (hM : IsUnit M)
    (hHurw : (compStdA M C K).IsHurwitzStable) (G : Matrix p n ℝ) :
    IsCompObsLyapunov M C K G (compObsGramian M C K G) ∧
    (∀ Q, IsCompObsLyapunov M C K G Q → Q = compObsGramian M C K G) ∧
    (compObsGramian M C K G).IsSymm ∧ (compObsGramian M C K G).PosSemidef ∧
    ((compObsGramian M C K G).PosDef ↔ (compStdA M C K)ᵀ.IsControllable (compD G)ᵀ) := by
  have hE : IsUnit (compE M) := (isUnit_compE_iff M).mpr hM
  refine ⟨?_, fun Q hQ ↦ ?_, ?_, ?_, ?_⟩
  · rw [isCompObsLyapunov_iff_std hM, compE_transpose_mul_compObsGramian_mul hM]
    simpa [transpose_transpose] using
      hHurw.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (compD G)ᵀ
  · have hinvET : ((compE M)⁻¹)ᵀ * (compE M)ᵀ = 1 := by
      rw [← transpose_mul, compE_mul_inv hM, transpose_one]
    rw [isCompObsLyapunov_iff_std hM] at hQ
    have hQeq : (compStdA M C K)ᵀ * ((compE M)ᵀ * Q * compE M) +
        ((compE M)ᵀ * Q * compE M) * ((compStdA M C K)ᵀ)ᵀ = -((compD G)ᵀ * ((compD G)ᵀ)ᵀ) := by
      simpa [transpose_transpose] using hQ
    have hgram :=
      hHurw.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hQeq
    rw [compObsGramian_def, ← hgram, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvET,
      Matrix.one_mul, Matrix.mul_assoc, compE_mul_inv hM, Matrix.mul_one]
  · rw [Matrix.IsSymm, compObsGramian_def, transpose_mul, transpose_mul, transpose_transpose,
      transpose_infiniteControllabilityGramian, Matrix.mul_assoc]
  · rw [compObsGramian_def]
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (posSemidef_infiniteControllabilityGramian (compStdA M C K)ᵀ
        (compD G)ᵀ).conjTranspose_mul_mul_same (compE M)⁻¹
  · rw [← hHurw.transpose.posDef_infiniteControllabilityGramian_iff (compD G)ᵀ]
    refine ⟨fun hQ ↦ ?_, fun hgram ↦ ?_⟩
    · have hpd := hQ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hE)
      rwa [conjTranspose_eq_transpose_of_trivial,
        compE_transpose_mul_compObsGramian_mul hM] at hpd
    · have hEinv : IsUnit (compE M)⁻¹ := by
        rw [isUnit_iff_isUnit_det, det_nonsing_inv]
        exact ((isUnit_iff_isUnit_det _).mp hE).ringInverse
      have hpd := hgram.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hEinv)
      rw [conjTranspose_eq_transpose_of_trivial] at hpd; rwa [compObsGramian_def]

/-- **Existence and uniqueness of the companion observability Gramian** under `IsUnit M` and
Hurwitz stability of `compStdA M C K`. -/
theorem existsUnique_isCompObsLyapunov [Fintype p] {M C K : Matrix n n ℝ} (hM : IsUnit M)
    (hHurw : (compStdA M C K).IsHurwitzStable) (G : Matrix p n ℝ) :
    ∃! Q : Matrix (n ⊕ n) (n ⊕ n) ℝ, IsCompObsLyapunov M C K G Q :=
  ⟨compObsGramian M C K G, (compObsGramian_properties hM hHurw G).1,
    (compObsGramian_properties hM hHurw G).2.1⟩

/-- **Unstable-eigenvalue Gramian obstruction**: if `(compStdA M C K)ᵀ` admits a real eigenvector
`v` with eigenvalue `μ ≥ 0` such that `(compStdB M F)ᵀ *ᵥ v ≠ 0`, then no positive-semidefinite
matrix `P` can solve `IsCompCtrlLyapunov M C K F P`. -/
theorem not_exists_posSemidef_compCtrlLyapunov_of_unstable_eigenvector [Fintype m]
    {M C K : Matrix n n ℝ} (hM : IsUnit M) {F : Matrix n m ℝ} {v : n ⊕ n → ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (heig : (compStdA M C K)ᵀ *ᵥ v = μ • v) (hexc : (compStdB M F)ᵀ *ᵥ v ≠ 0) :
    ¬ ∃ P : Matrix (n ⊕ n) (n ⊕ n) ℝ, P.PosSemidef ∧ IsCompCtrlLyapunov M C K F P := by
  rintro ⟨P, hPpsd, hPlyap⟩; rw [isCompCtrlLyapunov_iff_std hM] at hPlyap
  have hPv_nonneg : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by simpa using hPpsd.dotProduct_mulVec_nonneg v
  have h1 : v ⬝ᵥ ((compStdA M C K * P) *ᵥ v) = μ * (v ⬝ᵥ (P *ᵥ v)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, heig, smul_dotProduct,
      smul_eq_mul]
  have h2 : v ⬝ᵥ ((P * (compStdA M C K)ᵀ) *ᵥ v) = μ * (v ⬝ᵥ (P *ᵥ v)) := by
    rw [← mulVec_mulVec, heig, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h3 : v ⬝ᵥ (-(compStdB M F * (compStdB M F)ᵀ) *ᵥ v) =
      -(((compStdB M F)ᵀ *ᵥ v) ⬝ᵥ ((compStdB M F)ᵀ *ᵥ v)) := by
    rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hpos : 0 < ((compStdB M F)ᵀ *ᵥ v) ⬝ᵥ ((compStdB M F)ᵀ *ᵥ v) := by
    classical
    simpa using (PosDef.one (n := m) (R := ℝ)).dotProduct_mulVec_pos hexc
  have hquad := congrArg (fun X ↦ v ⬝ᵥ (X *ᵥ v)) hPlyap
  rw [add_mulVec, dotProduct_add, h1, h2, h3] at hquad; nlinarith
end RealDualLyapunov

/-! ### 3. Partitioned Gramian Factors and Cholesky Existence -/

section PartitionedFactors
variable {n k : Type*} [Fintype k]

/-- A pair `(R_p, R_v)` of `n × k` real matrices is a partitioned Gramian factor of
`P : Matrix (n ⊕ n) (n ⊕ n) ℝ` if `P = fromRows R_p R_v * (fromRows R_p R_v)ᵀ`. -/
def IsPartGramianFactor (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (R_p R_v : Matrix n k ℝ) : Prop :=
  P = fromRows R_p R_v * (fromRows R_p R_v)ᵀ
/-- Equivalence characterization of `IsPartGramianFactor`. -/
@[simp, grind =] theorem isPartGramianFactor_iff (P : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (R_p R_v : Matrix n k ℝ) :
    IsPartGramianFactor P R_p R_v ↔ P = fromRows R_p R_v * (fromRows R_p R_v)ᵀ := by exact Iff.rfl
section FactorAPI
variable {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} {R_p R_v : Matrix n k ℝ}

/-- Explicit `2 × 2` block decomposition of `P` induced by `IsPartGramianFactor P R_p R_v`. -/
theorem IsPartGramianFactor.eq_fromBlocks (h : IsPartGramianFactor P R_p R_v) :
    P = fromBlocks (R_p * R_pᵀ) (R_p * R_vᵀ) (R_v * R_pᵀ) (R_v * R_vᵀ) := by
  rw [isPartGramianFactor_iff] at h; rw [h, transpose_fromRows, fromRows_mul_fromCols]
/-- Position Gramian block `P.toBlocks₁₁ = R_p * R_pᵀ`. -/
theorem IsPartGramianFactor.top_left (h : IsPartGramianFactor P R_p R_v) :
    P.toBlocks₁₁ = R_p * R_pᵀ := by rw [h.eq_fromBlocks, toBlocks_fromBlocks₁₁]
/-- Position-velocity cross-Gramian block `P.toBlocks₁₂ = R_p * R_vᵀ`. -/
theorem IsPartGramianFactor.top_right (h : IsPartGramianFactor P R_p R_v) :
    P.toBlocks₁₂ = R_p * R_vᵀ := by rw [h.eq_fromBlocks, toBlocks_fromBlocks₁₂]
/-- Velocity-position cross-Gramian block `P.toBlocks₂₁ = R_v * R_pᵀ`. -/
theorem IsPartGramianFactor.bottom_left (h : IsPartGramianFactor P R_p R_v) :
    P.toBlocks₂₁ = R_v * R_pᵀ := by rw [h.eq_fromBlocks, toBlocks_fromBlocks₂₁]
/-- Velocity Gramian block `P.toBlocks₂₂ = R_v * R_vᵀ`. -/
theorem IsPartGramianFactor.bottom_right (h : IsPartGramianFactor P R_p R_v) :
    P.toBlocks₂₂ = R_v * R_vᵀ := by rw [h.eq_fromBlocks, toBlocks_fromBlocks₂₂]
/-- Every matrix admitting a partitioned Gramian factor is symmetric. -/
theorem IsPartGramianFactor.isSymm (h : IsPartGramianFactor P R_p R_v) : P.IsSymm := by
  rw [isPartGramianFactor_iff] at h; rw [Matrix.IsSymm, h, transpose_mul, transpose_transpose]
/-- Every matrix admitting a partitioned Gramian factor is positive semidefinite. -/
theorem IsPartGramianFactor.posSemidef (h : IsPartGramianFactor P R_p R_v) :
    P.PosSemidef := by
  rw [isPartGramianFactor_iff] at h; rw [h, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _
/-- Positive definiteness of `R_p * R_pᵀ` when `P` is positive definite. -/
theorem IsPartGramianFactor.posDef_position (h : IsPartGramianFactor P R_p R_v) (hP : P.PosDef) :
    (R_p * R_pᵀ).PosDef := by
  have hsub : P.submatrix Sum.inl Sum.inl = R_p * R_pᵀ := by rw [← h.top_left]; rfl
  rw [← hsub]; exact hP.submatrix Sum.inl_injective
/-- Positive definiteness of `R_v * R_vᵀ` when `P` is positive definite. -/
theorem IsPartGramianFactor.posDef_velocity (h : IsPartGramianFactor P R_p R_v) (hP : P.PosDef) :
    (R_v * R_vᵀ).PosDef := by
  have hsub : P.submatrix Sum.inr Sum.inr = R_v * R_vᵀ := by rw [← h.bottom_right]; rfl
  rw [← hsub]; exact hP.submatrix Sum.inr_injective
end FactorAPI

/-- **Partitioned Cholesky Gramian factorization**: every positive-definite matrix
`P : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ` admits full-rank partitioned Cholesky factors
`R_p, R_v : Matrix (Fin d) (Fin (d + d)) ℝ` such that `IsPartGramianFactor P R_p R_v`, the
reindexed square factor `(fromRows R_p R_v).submatrix finSumFinEquiv.symm id` is invertible, and
both `R_p * R_pᵀ` and `R_v * R_vᵀ` are positive definite. -/
theorem exists_isPartGramianFactor_of_posDef {d : ℕ}
    {P : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hP : P.PosDef) :
    ∃ R_p R_v : Matrix (Fin d) (Fin (d + d)) ℝ, IsPartGramianFactor P R_p R_v ∧
      IsUnit ((fromRows R_p R_v).submatrix finSumFinEquiv.symm id) ∧
      (R_p * R_pᵀ).PosDef ∧ (R_v * R_vᵀ).PosDef := by
  let P_fin := P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hP_fin : P_fin.PosDef := hP.submatrix finSumFinEquiv.symm.injective
  let A : TauCeti.PosDefMatrix (d + d) :=
    ⟨⟨P_fin, isHermitian_iff_isSelfAdjoint.mp hP_fin.isHermitian⟩, hP_fin⟩
  let L := TauCeti.cholesky A
  let M : Matrix (Fin (d + d)) (Fin (d + d)) ℝ := ↑L
  let R_p : Matrix (Fin d) (Fin (d + d)) ℝ := fun i j ↦ M (finSumFinEquiv (Sum.inl i)) j
  let R_v : Matrix (Fin d) (Fin (d + d)) ℝ := fun i j ↦ M (finSumFinEquiv (Sum.inr i)) j
  have hR : fromRows R_p R_v = M.submatrix finSumFinEquiv (Equiv.refl _) := by
    ext (i | i) j <;> rfl
  have hsub_eq : (fromRows R_p R_v).submatrix finSumFinEquiv.symm id = M := by
    rw [hR]; ext i j; simp
  have hM_unit : IsUnit M := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_of_isLowerTriangular M L.2.1]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (L.2.2 i).ne'
  have hfact : IsPartGramianFactor P R_p R_v := by
    have hMMT : M * Mᵀ = P_fin := TauCeti.cholesky_mul_transpose A
    rw [isPartGramianFactor_iff, hR, transpose_submatrix,
      submatrix_mul_equiv M Mᵀ finSumFinEquiv (Equiv.refl _) finSumFinEquiv, hMMT]
    ext x y; simp [P_fin]
  exact ⟨R_p, R_v, hfact, hsub_eq.symm ▸ hM_unit, hfact.posDef_position hP,
    hfact.posDef_velocity hP⟩
end PartitionedFactors

/-! ### 4. Zero-Damping (`C = 0`) Lyapunov Obstruction -/

private theorem trace_inv_mul_mul_transpose_pos {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {M : Matrix n n ℝ} (hM : M.PosDef) {F : Matrix n m ℝ} (hF : F ≠ 0) :
    0 < (M⁻¹ * (F * Fᵀ)).trace := by
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have htr : (M⁻¹ * (F * Fᵀ)).trace = ∑ j : m, (fun i ↦ F i j) ⬝ᵥ (M⁻¹ *ᵥ fun i ↦ F i j) := by
    rw [← Matrix.mul_assoc, trace_mul_comm (M⁻¹ * F) Fᵀ, trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [transpose_apply, Matrix.mul_apply, mulVec, dotProduct]
  have hcol : ∀ j : m, M *ᵥ (M⁻¹ *ᵥ fun i ↦ F i j) = fun i ↦ F i j := fun j ↦ by
    rw [mulVec_mulVec, hMM, one_mulVec]
  have hterm : ∀ j : m, (fun i ↦ F i j) ⬝ᵥ (M⁻¹ *ᵥ fun i ↦ F i j) =
      (M⁻¹ *ᵥ fun i ↦ F i j) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ fun i ↦ F i j)) := fun j ↦ by
    rw [hcol j, dotProduct_comm]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset m),
      0 ≤ (fun i ↦ F i j) ⬝ᵥ (M⁻¹ *ᵥ fun i ↦ F i j) := fun j _ ↦ by
    rw [hterm j]; simpa using hM.posSemidef.dotProduct_mulVec_nonneg (M⁻¹ *ᵥ fun i ↦ F i j)
  have ⟨i₀, j₀, hij₀⟩ : ∃ i₀ : n, ∃ j₀ : m, F i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hF (Matrix.ext hall)
  rw [htr]; refine Finset.sum_pos' hnonneg ⟨j₀, Finset.mem_univ j₀, ?_⟩; rw [hterm j₀]
  have hne : (M⁻¹ *ᵥ fun i ↦ F i j₀) ≠ 0 := fun hy ↦ by
    have hc := hcol j₀; rw [hy, mulVec_zero] at hc; exact hij₀ (congrFun hc.symm i₀)
  simpa using hM.dotProduct_mulVec_pos hne

/-- **Zero-damping controllability Lyapunov obstruction**: for positive-definite mass `M`,
symmetric stiffness `K`, and nonzero input matrix `F ≠ 0`, the undamped (`C = 0`) generalized
controllability Lyapunov equation admits no symmetric solution `P`. -/
theorem not_exists_isSymm_compCtrlLyapunov_of_damping_zero
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.IsSymm) {F : Matrix n m ℝ} (hF : F ≠ 0) :
    ¬ ∃ P : Matrix (n ⊕ n) (n ⊕ n) ℝ, P.IsSymm ∧ IsCompCtrlLyapunov M 0 K F P := by
  rintro ⟨P, hPsym, hPlyap⟩; rw [isCompCtrlLyapunov_iff] at hPlyap
  have hMsym : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hMinvM := nonsing_inv_mul M hMdet; have hMMinv := mul_nonsing_inv M hMdet
  let P₁₁ := P.toBlocks₁₁; let P₁₂ := P.toBlocks₁₂
  let P₂₁ := P.toBlocks₂₁; let P₂₂ := P.toBlocks₂₂
  have hP_blocks : P = fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ := P.fromBlocks_toBlocks.symm
  have hP12T : P₁₂ᵀ = P₂₁ := by
    simpa [hP_blocks, fromBlocks_transpose] using congrArg toBlocks₂₁ hPsym.eq
  have hX : compA K 0 * P * (compE M)ᵀ =
      fromBlocks P₂₁ (P₂₂ * M) (-K * P₁₁) (-K * P₁₂ * M) := by
    rw [compA_def, compE_transpose, hMsym, compE_def, hP_blocks, fromBlocks_multiply,
      fromBlocks_multiply]; simp [Matrix.mul_assoc]
  have hXT : compE M * P * (compA K 0)ᵀ = (compA K 0 * P * (compE M)ᵀ)ᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hPsym.eq, Matrix.mul_assoc]
  have hBB : compB F * (compB F)ᵀ = fromBlocks 0 0 0 (F * Fᵀ) := by
    rw [compB_def, transpose_fromRows, fromRows_mul_fromCols]; simp
  have h0_blocks : (0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      fromBlocks (0 : Matrix n n ℝ) 0 0 0 := fromBlocks_zero.symm
  rw [hXT, hX, fromBlocks_transpose, hBB, fromBlocks_add, fromBlocks_add, h0_blocks] at hPlyap
  rcases fromBlocks_inj.mp hPlyap with ⟨h11, _, _, h22⟩
  have hP21 : P₂₁ = -P₁₂ := by
    have hP21T : P₂₁ᵀ = P₁₂ := by rw [← hP12T, transpose_transpose]
    rw [add_zero, hP21T] at h11; exact eq_neg_of_add_eq_zero_left h11
  have h22T : (-K * P₁₂ * M)ᵀ = M * P₁₂ * K := by
    rw [transpose_mul, transpose_mul, transpose_neg, hMsym, hP12T, hP21, hK.eq]
    simp [Matrix.mul_assoc]
  rw [h22T, Matrix.neg_mul, Matrix.neg_mul] at h22
  have hFF : F * Fᵀ = K * P₁₂ * M - M * P₁₂ * K := eq_sub_iff_add_eq.mpr <| by
    calc F * Fᵀ + M * P₁₂ * K
        = (-(K * P₁₂ * M) + M * P₁₂ * K + F * Fᵀ) + K * P₁₂ * M := by abel
      _ = K * P₁₂ * M := by rw [h22, zero_add]
  have htr0 : (M⁻¹ * (F * Fᵀ)).trace = 0 := by
    have c1 : M⁻¹ * (K * P₁₂ * M) = (M⁻¹ * K * P₁₂) * M := by simp [Matrix.mul_assoc]
    have c2 : M⁻¹ * (M * P₁₂ * K) = P₁₂ * K := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMinvM, Matrix.one_mul]
    have c3 : M * (M⁻¹ * K * P₁₂) = K * P₁₂ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
    rw [hFF, Matrix.mul_sub, c1, c2, trace_sub, trace_mul_comm (M⁻¹ * K * P₁₂) M, c3,
      trace_mul_comm K P₁₂, sub_self]
  exact (trace_inv_mul_mul_transpose_pos hM hF).ne' htr0

/-! ### 5. Exact Rational `Fin 2` Hurwitz-Stable SPD Companion & Dual-Lyapunov Witness -/

/-- Concrete `Fin 2` SPD mass matrix `diagonal ![2, 2]`. -/
def witnessSobM : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
/-- Definitional expansion of `witnessSobM`. -/
theorem witnessSobM_def : witnessSobM = diagonal ![2, 2] := by rfl
/-- Concrete `Fin 2` SPD damping matrix `diagonal ![1, 4]`. -/
def witnessSobC : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
/-- Definitional expansion of `witnessSobC`. -/
theorem witnessSobC_def : witnessSobC = diagonal ![1, 4] := by rfl
/-- Concrete `Fin 2` SPD stiffness matrix `diagonal ![8 / 9, 9 / 2]`. -/
noncomputable def witnessSobK : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![8 / 9, 9 / 2]
/-- Definitional expansion of `witnessSobK`. -/
theorem witnessSobK_def : witnessSobK = diagonal ![8 / 9, 9 / 2] := by rfl
/-- Concrete `Fin 2` input matrix `diagonal ![4, 6]`. -/
def witnessSobF : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 6]
/-- Definitional expansion of `witnessSobF`. -/
theorem witnessSobF_def : witnessSobF = diagonal ![4, 6] := by rfl
/-- Concrete `Fin 2` output matrix `diagonal ![4, 6]`. -/
def witnessSobG : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 6]
/-- Definitional expansion of `witnessSobG`. -/
theorem witnessSobG_def : witnessSobG = diagonal ![4, 6] := by rfl
/-- Exact rational position Cholesky factor `R_p` of `witnessSobP`. -/
def witnessSobRp : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 1, 1 => 1 | _, _ => 0
/-- Definitional expansion of `witnessSobRp`. -/
theorem witnessSobRp_def : witnessSobRp =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 1, 1 => 1 | _, _ => 0 := by rfl
/-- Exact rational velocity Cholesky factor `R_v` of `witnessSobP`. -/
noncomputable def witnessSobRv : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 2 => 2 | 1, 3 => 3 / 2 | _, _ => 0
/-- Definitional expansion of `witnessSobRv`. -/
theorem witnessSobRv_def : witnessSobRv =
    Matrix.of fun i j ↦ match i, j with | 0, 2 => 2 | 1, 3 => 3 / 2 | _, _ => 0 := by rfl
/-- Exact rational position Cholesky factor `L_p` of `witnessSobQ`. -/
def witnessSobLp : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 5 | 1, 1 => 5 | _, _ => 0
/-- Definitional expansion of `witnessSobLp`. -/
theorem witnessSobLp_def : witnessSobLp =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 5 | 1, 1 => 5 | _, _ => 0 := by rfl
/-- Exact rational velocity Cholesky factor `L_v` of `witnessSobQ`. -/
noncomputable def witnessSobLv : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 9 / 5 | 0, 2 => 12 / 5 | 1, 1 => 4 / 5 | 1, 3 => 3 / 5 | _, _ => 0
/-- Definitional expansion of `witnessSobLv`. -/
theorem witnessSobLv_def : witnessSobLv = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 9 / 5 | 0, 2 => 12 / 5 | 1, 1 => 4 / 5 | 1, 3 => 3 / 5 | _, _ => 0 := by rfl
/-- Exact rational controllability Gramian `P` of the `Fin 2` benchmark companion system. -/
noncomputable def witnessSobP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (diagonal ![9, 1]) 0 0 (diagonal ![4, 9 / 4])
/-- Definitional expansion of `witnessSobP`. -/
theorem witnessSobP_def :
    witnessSobP = fromBlocks (diagonal ![9, 1]) 0 0 (diagonal ![4, 9 / 4]) := by rfl
/-- Exact rational observability Gramian `Q` of the `Fin 2` benchmark companion system. -/
def witnessSobQ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (diagonal ![25, 25]) (diagonal ![9, 4]) (diagonal ![9, 4]) (diagonal ![9, 1])
/-- Definitional expansion of `witnessSobQ`. -/
theorem witnessSobQ_def : witnessSobQ =
    fromBlocks (diagonal ![25, 25]) (diagonal ![9, 4]) (diagonal ![9, 4]) (diagonal ![9, 1]) := by
  rfl
private def modePerm : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun | Sum.inl 0 => Sum.inl 0 | Sum.inr 0 => Sum.inl 1
        | Sum.inl 1 => Sum.inr 0 | Sum.inr 1 => Sum.inr 1
  invFun | Sum.inl 0 => Sum.inl 0 | Sum.inl 1 => Sum.inr 0
         | Sum.inr 0 => Sum.inl 1 | Sum.inr 1 => Sum.inr 1
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

/-- Hurwitz stability of the `Fin 2` benchmark companion drift matrix. -/
theorem isHurwitzStable_witnessSob :
    (compStdA witnessSobM witnessSobC witnessSobK).IsHurwitzStable := by
  have hMinv : witnessSobM⁻¹ = diagonal ![1 / 2, 1 / 2] := by
    apply inv_eq_right_inv; rw [witnessSobM_def, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hMunit : IsUnit witnessSobM := by
    rw [isUnit_iff_isUnit_det, witnessSobM_def, det_diagonal]; norm_num [Fin.prod_univ_two]
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -4 / 9 | 1, 1 => -1 / 2
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -9 / 4 | 1, 1 => -2
  have hreind : reindex modePerm modePerm
      (compStdA witnessSobM witnessSobC witnessSobK) = fromBlocks A₀ 0 0 A₁ := by
    rw [compStdA_eq_fromBlocks hMunit, hMinv, witnessSobC_def, witnessSobK_def]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [modePerm, A₀, A₁] <;> norm_num
  have hA₀ : A₀.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff]; norm_num [A₀, trace, Fin.sum_univ_two, det_fin_two]
  have hA₁ : A₁.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff]; norm_num [A₁, trace, Fin.sum_univ_two, det_fin_two]
  rw [← isHurwitzStable_reindex_iff modePerm, hreind, isHurwitzStable_iff]
  intro z hz; rw [charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero] at hz
  exact hz.elim ((isHurwitzStable_iff.mp hA₀) z) ((isHurwitzStable_iff.mp hA₁) z)
private theorem posDef_of_partGramianFactor_right_inv
    {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} {R_p R_v : Matrix (Fin 2) (Fin 4) ℝ}
    (hfact : IsPartGramianFactor P R_p R_v) {Rinv : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℝ}
    (hinv : fromRows R_p R_v * Rinv = 1) : P.PosDef := by
  have hinj : Function.Injective (fromRows R_p R_v).vecMul := fun u v huv ↦ by
    dsimp at huv
    calc u = u ᵥ* (fromRows R_p R_v * Rinv) := by rw [hinv, vecMul_one]
      _ = (v ᵥ* fromRows R_p R_v) ᵥ* Rinv := by rw [← vecMul_vecMul, huv]
      _ = v := by rw [vecMul_vecMul, hinv, vecMul_one]
  have h := PosDef.mul_conjTranspose_self (fromRows R_p R_v) hinj
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rwa [(isPartGramianFactor_iff P R_p R_v).mp hfact]

/-- **Benchmark `Fin 2` companion realization and dual-Lyapunov witness**: `(witnessSobM,
witnessSobC, witnessSobK, witnessSobF, witnessSobG)` has SPD mass, damping, and stiffness
matrices, Hurwitz-stable companion drift, exact rational controllability and observability
Gramians `witnessSobP` and `witnessSobQ` with exact rational Cholesky factors
`(witnessSobRp, witnessSobRv)` and `(witnessSobLp, witnessSobLv)`, and full companion
controllability and observability. -/
theorem companion_lyapunov_witness_fin_two :
    witnessSobM.PosDef ∧ witnessSobC.PosDef ∧ witnessSobK.PosDef ∧
    (compStdA witnessSobM witnessSobC witnessSobK).IsHurwitzStable ∧
    compCtrlGramian witnessSobM witnessSobC witnessSobK witnessSobF = witnessSobP ∧
    compObsGramian witnessSobM witnessSobC witnessSobK witnessSobG = witnessSobQ ∧
    IsPartGramianFactor witnessSobP witnessSobRp witnessSobRv ∧
    IsPartGramianFactor witnessSobQ witnessSobLp witnessSobLv ∧
    witnessSobP.PosDef ∧ witnessSobQ.PosDef ∧
    (compStdA witnessSobM witnessSobC witnessSobK).IsControllable
      (compStdB witnessSobM witnessSobF) ∧
    (compStdA witnessSobM witnessSobC witnessSobK)ᵀ.IsControllable (compD witnessSobG)ᵀ := by
  have hMpd : witnessSobM.PosDef := by
    rw [witnessSobM_def, posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hCpd : witnessSobC.PosDef := by
    rw [witnessSobC_def, posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hKpd : witnessSobK.PosDef := by
    rw [witnessSobK_def, posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hMunit : IsUnit witnessSobM :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hMpd.det_pos.ne')
  have hHurw := isHurwitzStable_witnessSob
  have hcp := compCtrlGramian_properties hMunit hHurw witnessSobF
  have hop := compObsGramian_properties hMunit hHurw witnessSobG
  have hPl : IsCompCtrlLyapunov witnessSobM witnessSobC witnessSobK witnessSobF witnessSobP := by
    rw [isCompCtrlLyapunov_iff, witnessSobM_def, witnessSobC_def, witnessSobK_def,
      witnessSobF_def, witnessSobP_def, compA_def, compE_def, compB_def, fromBlocks_transpose,
      fromBlocks_transpose, transpose_fromRows, fromRows_mul_fromCols, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hQl : IsCompObsLyapunov witnessSobM witnessSobC witnessSobK witnessSobG witnessSobQ := by
    rw [isCompObsLyapunov_iff, witnessSobM_def, witnessSobC_def, witnessSobK_def,
      witnessSobG_def, witnessSobQ_def, compA_def, compE_def, compD_def, fromBlocks_transpose,
      fromBlocks_transpose, transpose_fromCols, fromRows_mul_fromCols, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hPeq := (hcp.2.1 witnessSobP hPl).symm; have hQeq := (hop.2.1 witnessSobQ hQl).symm
  have hPfact : IsPartGramianFactor witnessSobP witnessSobRp witnessSobRv := by
    rw [isPartGramianFactor_iff, witnessSobP_def, witnessSobRp_def, witnessSobRv_def,
      transpose_fromRows, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Function.swap] <;> norm_num
  have hQfact : IsPartGramianFactor witnessSobQ witnessSobLp witnessSobLv := by
    rw [isPartGramianFactor_iff, witnessSobQ_def, witnessSobLp_def, witnessSobLv_def,
      transpose_fromRows, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Function.swap] <;> norm_num
  have hPpd : witnessSobP.PosDef := posDef_of_partGramianFactor_right_inv hPfact
    (Rinv := fromCols (Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / 3 | 1, 1 => 1 | _, _ => 0)
      (Matrix.of fun i j ↦ match i, j with | 2, 0 => 1 / 2 | 3, 1 => 2 / 3 | _, _ => 0))
    (by rw [fromRows_mul_fromCols, witnessSobRp_def, witnessSobRv_def]
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_four])
  have hQpd : witnessSobQ.PosDef := posDef_of_partGramianFactor_right_inv hQfact
    (Rinv := fromCols (Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / 5 | 1, 1 => 1 / 5 | 2, 0 => -3 / 20 | 3, 1 => -4 / 15 | _, _ => 0)
      (Matrix.of fun i j ↦ match i, j with | 2, 0 => 5 / 12 | 3, 1 => 5 / 3 | _, _ => 0))
    (by rw [fromRows_mul_fromCols, witnessSobLp_def, witnessSobLv_def]
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num)
  exact ⟨hMpd, hCpd, hKpd, hHurw, hPeq, hQeq, hPfact, hQfact, hPpd, hQpd,
    hcp.2.2.2.2.mp (hPeq.symm ▸ hPpd), hop.2.2.2.2.mp (hQeq.symm ▸ hQpd)⟩
end Papers.arxiv_2201_06518
