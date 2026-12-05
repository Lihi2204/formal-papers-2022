module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamín A. Itzá-Ortiz and Rubén A. Martínez-Avendaño, "Matrices similar to centrosymmetric
matrices", arXiv:2210.04594 (v1), https://arxiv.org/abs/2210.04594 (published in J. Korean Math.
Soc. 59 (2022), no. 5, 997-1013, DOI: 10.4134/JKMS.j220108). Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Similarity to Centrosymmetric Matrices via Block Matrix Equations

This module formalizes Section 1 of Benjamín A. Itzá-Ortiz and Rubén A.
Martínez-Avendaño, "Matrices similar to centrosymmetric matrices" (`arXiv:2210.04594v1`):

0. **Centrosymmetric definitions and block characterizations**: 1-to-1 recalls of
centrosymmetry, the reversal matrix `J_n`, the
   commutation criterion `M * J_n = J_n * M`, and the even/odd block characterizations upstreamed to
   `PaperLib.LinearAlgebra.Matrix.Centrosymmetric`.
1. **Sufficient block-equation conditions for similarity**:
   over any commutative ring `K`, if a `2m × 2m` block matrix `evenBlockMatrix A B C D` admits a
   unit `X` with `X * A = D * X` and `C = X * B * X`, then `Q := evenBlockMatrix 1 0 0 (X * J_m)`
   is a unit and `Q⁻¹ * M * Q` is centrosymmetric; analogously in odd size `2m + 1`, if
   `oddBlockMatrix A B C D x w y z μ` admits a unit `X` with `X * A = D * X`, `C = X * B * X`,
   `w = X * x`, and `y = z * X`, then `Q := oddBlockDiag (X * J_m)` is a unit and `Q⁻¹ * M * Q` is
   centrosymmetric. Specializations for arbitrary `Even n` and `Odd n` `Fin n` matrices are also
   provided.
2. **Unitary similarity remark**: over any commutative star ring `R` (in particular `ℂ`), if the
   intertwining solution `X` is unitary, then the conjugating block matrix `Q` is unitary as well,
   so `Qᴴ * M * Q` is centrosymmetric.
3. **Non-necessity witness**: the `2 × 2` complex matrix `((1, 3), (2, 2))` admits no invertible
   `1 × 1` solution `X` to `X * A = D * X` and `C = X * B * X`, yet is similar to the
   centrosymmetric matrix `((3/2, 5/2), (5/2, 3/2))`, with both having eigenvalues `{-1, 4}`.
4. **Characterization of `2 × 2` complex matrices similar to centrosymmetric matrices**: a `2 × 2`
   complex matrix is similar to a centrosymmetric matrix if and only if it is a scalar multiple of
   the identity or has two distinct eigenvalues.

## Main declarations

* `Papers.arxiv_2210_04594.IsCentrosymmetric`,
  `Papers.arxiv_2210_04594.reversalMatrix`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_iff_comm_reversal`: recalls of the definition of
  centrosymmetry, reversal matrix `J_n`, and commutation criterion.
* `Papers.arxiv_2210_04594.char_centrosymmetric_evenBlockMatrix_iff`,
  `Papers.arxiv_2210_04594.char_centrosymmetric_even_iff`,
  `Papers.arxiv_2210_04594.char_centrosymmetric_oddBlockMatrix_iff`,
  `Papers.arxiv_2210_04594.char_centrosymmetric_odd_iff`: recalls of the even and odd block
  characterizations of centrosymmetric matrices.
* `Papers.arxiv_2210_04594.isCentrosymmetric_conj_evenBlockMatrix`,
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_evenBlockMatrix`,
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_even`: even-dimension similarity
  theorem.
* `Papers.arxiv_2210_04594.isCentrosymmetric_conj_oddBlockMatrix`,
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_oddBlockMatrix`,
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_odd`: odd-dimension similarity theorem.
* `Papers.arxiv_2210_04594.isCentrosymmetric_unitary_conj_evenBlockMatrix`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_unitary_conj_oddBlockMatrix`: unitary similarity
  remark for unitary solutions `X`.
* `Papers.arxiv_2210_04594.fin_two_non_necessity_witness`: concrete `2 × 2` complex
  counterexample to necessity of the block equations, together with similarity to a centrosymmetric
  matrix and common eigenvalues `{-1, 4}`.
* `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_fin_two_complex_iff`: exact
  characterization of `2 × 2` complex matrices similar to a centrosymmetric matrix.

## Source correspondence

Compiled LaTeX source: `main.tex` (`arXiv:2210.04594v1`),
Section 1:
*  and reversal matrix `J_n`:
  `Papers.arxiv_2210_04594.IsCentrosymmetric`,
  `Papers.arxiv_2210_04594.reversalMatrix`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_iff_comm_reversal`.
* :
  `Papers.arxiv_2210_04594.char_centrosymmetric_evenBlockMatrix_iff`,
  `Papers.arxiv_2210_04594.char_centrosymmetric_even_iff`,
  `Papers.arxiv_2210_04594.char_centrosymmetric_oddBlockMatrix_iff`,
  `Papers.arxiv_2210_04594.char_centrosymmetric_odd_iff`.
* :
  `Papers.arxiv_2210_04594.isCentrosymmetric_conj_evenBlockMatrix`,
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_evenBlockMatrix`,
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_even`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_conj_oddBlockMatrix`,
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_oddBlockMatrix`,
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_odd`.
* Unitary similarity remark after  (unitary `X` yields unitary `Q`):
  `Papers.arxiv_2210_04594.isCentrosymmetric_unitary_conj_evenBlockMatrix`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_unitary_conj_oddBlockMatrix`.
* Non-necessity counterexample (`((1, 3), (2, 2))` vs `((3/2, 5/2), (5/2, 3/2))`):
  `Papers.arxiv_2210_04594.fin_two_non_necessity_witness`.
* Characterization of `2 × 2` complex matrices similar to centrosymmetric matrices:
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_fin_two_complex_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04594

open Matrix
open PaperLib.Matrix (reversal reversal_mul_self)

section SimilarityHelper

private lemma isConj_of_isUnit_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M Q : Matrix n n R} (hQ : IsUnit Q) : IsConj M (Q⁻¹ * M * Q) := by
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  refine ⟨hQ.unit⁻¹, ?_⟩
  have hinv : ((hQ.unit⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = Q⁻¹ := by
    symm
    apply inv_eq_left_inv
    calc
      ((hQ.unit⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * Q =
          ((hQ.unit⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * (hQ.unit : Matrix n n R) := by
        rw [IsUnit.unit_spec]
      _ = 1 := Units.inv_mul hQ.unit
  rw [SemiconjBy, hinv, Matrix.mul_assoc (Q⁻¹ * M) Q Q⁻¹, mul_nonsing_inv Q hQdet, Matrix.mul_one]

private lemma isConj_reindex {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] (e : m ≃ n) {A B : Matrix m m R} (h : IsConj A B) :
    IsConj (A.reindex e e) (B.reindex e e) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (reindexAlgEquiv R R e).toMonoidHom u, ?_⟩
  simpa [SemiconjBy, Units.coe_map] using congrArg (reindex e e) hu.eq

private lemma isCentrosymmetric_reindex_finCongr {m n : ℕ} {R : Type*} (hmn : m = n)
    {C : Matrix (Fin m) (Fin m) R} (hC : C.IsCentrosymmetric) :
    (C.reindex (finCongr hmn) (finCongr hmn)).IsCentrosymmetric := by
  subst hmn
  simpa [reindex_apply] using hC

end SimilarityHelper

section CentrosymmetricRecalls

/-- Recall of the centrosymmetric matrix predicate: `M i j = M i.rev j.rev` for all indices. -/
abbrev IsCentrosymmetric {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α) : Prop :=
  Matrix.IsCentrosymmetric M

/-- Recall of the `n × n` reversal (exchange) matrix `J_n`. -/
abbrev reversalMatrix (n : ℕ) (α : Type*) [Zero α] [One α] :
    Matrix (Fin n) (Fin n) α :=
  PaperLib.Matrix.reversal n α

/-- Recall of the commutation criterion for centrosymmetry: `M` is centrosymmetric iff
`M * J_n = J_n * M`. -/
theorem isCentrosymmetric_iff_comm_reversal {n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) :
    M.IsCentrosymmetric ↔ M * reversal n R = reversal n R * M :=
  Matrix.isCentrosymmetric_iff_mul_reversal M

/-- Recall of the even-block characterization of centrosymmetric matrices for explicit blocks
`evenBlockMatrix A B C D`. -/
theorem char_centrosymmetric_evenBlockMatrix_iff {m : ℕ} {R : Type*} [Semiring R]
    (A B C D : Matrix (Fin m) (Fin m) R) :
    (evenBlockMatrix A B C D).IsCentrosymmetric ↔
      reversal m R * A = D * reversal m R ∧ C = reversal m R * B * reversal m R :=
  Matrix.isCentrosymmetric_evenBlockMatrix_iff A B C D

/-- Recall of the existential even-block characterization of `2m × 2m` centrosymmetric matrices. -/
theorem char_centrosymmetric_even_iff {m : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    M.IsCentrosymmetric ↔
      ∃ A B C D : Matrix (Fin m) (Fin m) R,
        M = evenBlockMatrix A B C D ∧
          reversal m R * A = D * reversal m R ∧ C = reversal m R * B * reversal m R :=
  Matrix.isCentrosymmetric_even_iff M

/-- Recall of the odd-block characterization of centrosymmetric matrices for explicit blocks
`oddBlockMatrix A B C D x w y z μ`. -/
theorem char_centrosymmetric_oddBlockMatrix_iff {m : ℕ} {R : Type*} [Semiring R]
    (A B C D : Matrix (Fin m) (Fin m) R) (x w : Matrix (Fin m) (Fin 1) R)
    (y z : Matrix (Fin 1) (Fin m) R) (μ : R) :
    (oddBlockMatrix A B C D x w y z μ).IsCentrosymmetric ↔
      reversal m R * A = D * reversal m R ∧
        C = reversal m R * B * reversal m R ∧
        w = reversal m R * x ∧
        y = z * reversal m R :=
  Matrix.isCentrosymmetric_oddBlockMatrix_iff A B C D x w y z μ

/-- Recall of the existential odd-block characterization of `(2m + 1) × (2m + 1)` centrosymmetric
matrices. -/
theorem char_centrosymmetric_odd_iff {m : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R) :
    M.IsCentrosymmetric ↔
      ∃ (A B C D : Matrix (Fin m) (Fin m) R) (x w : Matrix (Fin m) (Fin 1) R)
        (y z : Matrix (Fin 1) (Fin m) R) (μ : R),
        M = oddBlockMatrix A B C D x w y z μ ∧
          reversal m R * A = D * reversal m R ∧
          C = reversal m R * B * reversal m R ∧
          w = reversal m R * x ∧
          y = z * reversal m R :=
  Matrix.isCentrosymmetric_odd_iff M

end CentrosymmetricRecalls

/-! ### 1. Sufficient block-equation conditions for similarity -/

section SimCenEven

variable {m : ℕ} {K : Type*} [CommRing K]

/-- Explicit even-dimension conjugation theorem: if `X` is a unit satisfying `X * A = D * X` and
`C = X * B * X`, then `Q := evenBlockMatrix 1 0 0 (X * reversal m K)` is a unit and
`Q⁻¹ * evenBlockMatrix A B C D * Q` is centrosymmetric. -/
theorem isCentrosymmetric_conj_evenBlockMatrix
    (A B C D X : Matrix (Fin m) (Fin m) K) (hX : IsUnit X)
    (hAD : X * A = D * X) (hCB : C = X * B * X) :
    let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) K := evenBlockMatrix 1 0 0 (X * reversal m K)
    IsUnit Q ∧ (Q⁻¹ * evenBlockMatrix A B C D * Q).IsCentrosymmetric := by
  intro Q
  have hXdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX
  have hQunit : IsUnit Q := by
    rw [isUnit_evenBlockMatrix_diag]
    exact ⟨isUnit_one, hX.mul isUnit_reversal⟩
  have hJ : reversal m K * reversal m K = 1 := reversal_mul_self m K
  let Qinv : Matrix (Fin (2 * m)) (Fin (2 * m)) K := evenBlockMatrix 1 0 0 (reversal m K * X⁻¹)
  have hQinv_mul : Qinv * Q = 1 := by
    rw [show Qinv = evenBlockMatrix 1 0 0 (reversal m K * X⁻¹) from rfl,
      show Q = evenBlockMatrix 1 0 0 (X * reversal m K) from rfl,
      evenBlockMatrix_mul]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hbot : (reversal m K * X⁻¹) * (X * reversal m K) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X⁻¹ X (reversal m K),
        nonsing_inv_mul X hXdet, Matrix.one_mul, hJ]
    rw [hbot, evenBlockMatrix_one]
  have hinv_eq : Q⁻¹ = Qinv := inv_eq_left_inv hQinv_mul
  have hconj_eq : Q⁻¹ * evenBlockMatrix A B C D * Q =
      evenBlockMatrix A (B * X * reversal m K) (reversal m K * X⁻¹ * C)
        (reversal m K * X⁻¹ * D * X * reversal m K) := by
    rw [hinv_eq]
    rw [show Qinv = evenBlockMatrix 1 0 0 (reversal m K * X⁻¹) from rfl,
      show Q = evenBlockMatrix 1 0 0 (X * reversal m K) from rfl,
      evenBlockMatrix_mul, evenBlockMatrix_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_assoc]
  refine ⟨hQunit, ?_⟩
  rw [hconj_eq, isCentrosymmetric_evenBlockMatrix_iff]
  constructor
  · calc
      reversal m K * A = reversal m K * (X⁻¹ * (X * A)) := by
        rw [nonsing_inv_mul_cancel_left _ _ hXdet]
      _ = reversal m K * (X⁻¹ * (D * X)) := by rw [hAD]
      _ = (reversal m K * X⁻¹ * D * X * reversal m K) * reversal m K := by
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
  · calc
      reversal m K * X⁻¹ * C = reversal m K * X⁻¹ * (X * B * X) := by rw [hCB]
      _ = reversal m K * B * X := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc X⁻¹ X (B * X),
          nonsing_inv_mul X hXdet, Matrix.one_mul, ← Matrix.mul_assoc]
      _ = reversal m K * (B * X * reversal m K) * reversal m K := by
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]

/-- Existential similarity form of the even-dimension theorem: if `X` is a unit with
`X * A = D * X` and `C = X * B * X`, then `evenBlockMatrix A B C D` is conjugate to a
centrosymmetric matrix. -/
theorem exists_isConj_isCentrosymmetric_evenBlockMatrix
    (A B C D X : Matrix (Fin m) (Fin m) K) (hX : IsUnit X)
    (hAD : X * A = D * X) (hCB : C = X * B * X) :
    ∃ C₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) K,
      C₀.IsCentrosymmetric ∧ IsConj (evenBlockMatrix A B C D) C₀ := by
  have ⟨hQ, hC⟩ := isCentrosymmetric_conj_evenBlockMatrix A B C D X hX hAD hCB
  exact ⟨_, hC, isConj_of_isUnit_conj hQ⟩

/-- General even `n` specialization (`Even n`): if `M : Matrix (Fin n) (Fin n) K` is reindexed
from `evenBlockMatrix A B C D` along `Fin (2 * (n / 2)) ≃ Fin n` and admits a unit `X` with
`X * A = D * X` and `C = X * B * X`, then `M` is conjugate to a centrosymmetric matrix. -/
theorem exists_isConj_isCentrosymmetric_even {n : ℕ} (hn : Even n)
    (M : Matrix (Fin n) (Fin n) K)
    (A B C D : Matrix (Fin (n / 2)) (Fin (n / 2)) K)
    (hM : M = (evenBlockMatrix A B C D).reindex
      (finCongr (by obtain ⟨k, hk⟩ := hn; omega))
      (finCongr (by obtain ⟨k, hk⟩ := hn; omega)))
    (X : Matrix (Fin (n / 2)) (Fin (n / 2)) K) (hX : IsUnit X)
    (hAD : X * A = D * X) (hCB : C = X * B * X) :
    ∃ C₀ : Matrix (Fin n) (Fin n) K, C₀.IsCentrosymmetric ∧ IsConj M C₀ := by
  let e : Fin (2 * (n / 2)) ≃ Fin n := finCongr (by obtain ⟨k, hk⟩ := hn; omega)
  obtain ⟨C₀, hC₀, hconj⟩ :=
    exists_isConj_isCentrosymmetric_evenBlockMatrix A B C D X hX hAD hCB
  refine ⟨C₀.reindex e e, isCentrosymmetric_reindex_finCongr _ hC₀, ?_⟩
  rw [hM]
  exact isConj_reindex e hconj

end SimCenEven

section SimCenOdd

variable {m : ℕ} {K : Type*} [CommRing K]

/-- Explicit odd-dimension conjugation theorem: if `X` is a unit satisfying `X * A = D * X`,
`C = X * B * X`, `w = X * x`, and `y = z * X`, then `Q := oddBlockDiag (X * reversal m K)` is a
unit and `Q⁻¹ * oddBlockMatrix A B C D x w y z μ * Q` is centrosymmetric. -/
theorem isCentrosymmetric_conj_oddBlockMatrix
    (A B C D : Matrix (Fin m) (Fin m) K) (x w : Matrix (Fin m) (Fin 1) K)
    (y z : Matrix (Fin 1) (Fin m) K) (μ : K) (X : Matrix (Fin m) (Fin m) K)
    (hX : IsUnit X) (hAD : X * A = D * X) (hCB : C = X * B * X)
    (hxw : w = X * x) (hyz : y = z * X) :
    let Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
      oddBlockDiag (X * reversal m K)
    IsUnit Q ∧ (Q⁻¹ * oddBlockMatrix A B C D x w y z μ * Q).IsCentrosymmetric := by
  intro Q
  have hXdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX
  have hQunit : IsUnit Q := by
    rw [isUnit_oddBlockDiag]
    exact hX.mul isUnit_reversal
  have hJ : reversal m K * reversal m K = 1 := reversal_mul_self m K
  let Qinv : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
    oddBlockDiag (reversal m K * X⁻¹)
  have hQinv_mul : Qinv * Q = 1 := by
    rw [show Qinv = oddBlockDiag (reversal m K * X⁻¹) from rfl,
      show Q = oddBlockDiag (X * reversal m K) from rfl,
      oddBlockDiag_mul]
    have hbot : (reversal m K * X⁻¹) * (X * reversal m K) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X⁻¹ X (reversal m K),
        nonsing_inv_mul X hXdet, Matrix.one_mul, hJ]
    rw [hbot, oddBlockDiag_one]
  have hinv_eq : Q⁻¹ = Qinv := inv_eq_left_inv hQinv_mul
  have hconj_eq : Q⁻¹ * oddBlockMatrix A B C D x w y z μ * Q =
      oddBlockMatrix A (B * (X * reversal m K)) ((reversal m K * X⁻¹) * C)
        ((reversal m K * X⁻¹) * D * (X * reversal m K)) x
        ((reversal m K * X⁻¹) * w) y (z * (X * reversal m K)) μ := by
    rw [hinv_eq]
    rw [show Qinv = oddBlockDiag (reversal m K * X⁻¹) from rfl,
      show Q = oddBlockDiag (X * reversal m K) from rfl,
      oddBlockDiag_mul_oddBlockMatrix, oddBlockMatrix_mul_oddBlockDiag, Matrix.mul_assoc]
  refine ⟨hQunit, ?_⟩
  rw [hconj_eq, isCentrosymmetric_oddBlockMatrix_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      reversal m K * A = reversal m K * (X⁻¹ * (X * A)) := by
        rw [nonsing_inv_mul_cancel_left _ _ hXdet]
      _ = reversal m K * (X⁻¹ * (D * X)) := by rw [hAD]
      _ = (reversal m K * X⁻¹ * D * (X * reversal m K)) * reversal m K := by
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
  · calc
      reversal m K * X⁻¹ * C = reversal m K * X⁻¹ * (X * B * X) := by rw [hCB]
      _ = reversal m K * B * X := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc X⁻¹ X (B * X),
          nonsing_inv_mul X hXdet, Matrix.one_mul, ← Matrix.mul_assoc]
      _ = reversal m K * (B * (X * reversal m K)) * reversal m K := by
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
  · calc
      reversal m K * X⁻¹ * w = reversal m K * (X⁻¹ * (X * x)) := by
        rw [hxw, Matrix.mul_assoc]
      _ = reversal m K * x := by
        rw [nonsing_inv_mul_cancel_left _ _ hXdet]
  · calc
      y = z * X := hyz
      _ = z * (X * reversal m K) * reversal m K := by
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]

/-- Existential similarity form of the odd-dimension theorem: if `X` is a unit with
`X * A = D * X`, `C = X * B * X`, `w = X * x`, and `y = z * X`, then
`oddBlockMatrix A B C D x w y z μ` is conjugate to a centrosymmetric matrix. -/
theorem exists_isConj_isCentrosymmetric_oddBlockMatrix
    (A B C D : Matrix (Fin m) (Fin m) K) (x w : Matrix (Fin m) (Fin 1) K)
    (y z : Matrix (Fin 1) (Fin m) K) (μ : K) (X : Matrix (Fin m) (Fin m) K)
    (hX : IsUnit X) (hAD : X * A = D * X) (hCB : C = X * B * X)
    (hxw : w = X * x) (hyz : y = z * X) :
    ∃ C₀ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K,
      C₀.IsCentrosymmetric ∧ IsConj (oddBlockMatrix A B C D x w y z μ) C₀ := by
  have ⟨hQ, hC⟩ := isCentrosymmetric_conj_oddBlockMatrix A B C D x w y z μ X hX hAD hCB hxw hyz
  exact ⟨_, hC, isConj_of_isUnit_conj hQ⟩

/-- General odd `n` specialization (`Odd n`): if `M : Matrix (Fin n) (Fin n) K` is reindexed
from `oddBlockMatrix A B C D x w y z μ` along `Fin (2 * ((n - 1) / 2) + 1) ≃ Fin n` and admits a
unit `X` with `X * A = D * X`, `C = X * B * X`, `w = X * x`, and `y = z * X`, then `M` is
conjugate to a centrosymmetric matrix. -/
theorem exists_isConj_isCentrosymmetric_odd {n : ℕ} (hn : Odd n)
    (M : Matrix (Fin n) (Fin n) K)
    (A B C D : Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) K)
    (x w : Matrix (Fin ((n - 1) / 2)) (Fin 1) K)
    (y z : Matrix (Fin 1) (Fin ((n - 1) / 2)) K) (μ : K)
    (hM : M = (oddBlockMatrix A B C D x w y z μ).reindex
      (finCongr (by obtain ⟨k, hk⟩ := hn; omega))
      (finCongr (by obtain ⟨k, hk⟩ := hn; omega)))
    (X : Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) K) (hX : IsUnit X)
    (hAD : X * A = D * X) (hCB : C = X * B * X) (hxw : w = X * x) (hyz : y = z * X) :
    ∃ C₀ : Matrix (Fin n) (Fin n) K, C₀.IsCentrosymmetric ∧ IsConj M C₀ := by
  let e : Fin (2 * ((n - 1) / 2) + 1) ≃ Fin n :=
    finCongr (by obtain ⟨k, hk⟩ := hn; omega)
  obtain ⟨C₀, hC₀, hconj⟩ :=
    exists_isConj_isCentrosymmetric_oddBlockMatrix A B C D x w y z μ X hX hAD hCB hxw hyz
  refine ⟨C₀.reindex e e, isCentrosymmetric_reindex_finCongr _ hC₀, ?_⟩
  rw [hM]
  exact isConj_reindex e hconj

end SimCenOdd

/-! ### 2. Unitary similarity remark -/

section UnitaryRemark

variable {m : ℕ} {R : Type*} [CommRing R] [StarRing R]

/-- Even-dimension unitary remark: over any commutative star ring `R` (in particular `ℂ`), if `X`
is unitary and satisfies `X * A = D * X` and `C = X * B * X`, then
`Q := evenBlockMatrix 1 0 0 (X * reversal m R)` is unitary and `Qᴴ * evenBlockMatrix A B C D * Q`
is centrosymmetric. -/
theorem isCentrosymmetric_unitary_conj_evenBlockMatrix
    (A B C D X : Matrix (Fin m) (Fin m) R)
    (hX : X ∈ Matrix.unitaryGroup (Fin m) R)
    (hAD : X * A = D * X) (hCB : C = X * B * X) :
    let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) R := evenBlockMatrix 1 0 0 (X * reversal m R)
    Q ∈ Matrix.unitaryGroup (Fin (2 * m)) R ∧
      (Qᴴ * evenBlockMatrix A B C D * Q).IsCentrosymmetric := by
  intro Q
  have hQmem : Q ∈ Matrix.unitaryGroup (Fin (2 * m)) R := by
    rw [evenBlockMatrix_diag_mem_unitaryGroup_iff]
    exact ⟨one_mem _, mul_mem hX reversal_mem_unitaryGroup⟩
  have hXunit : IsUnit X := (Unitary.toUnits ⟨X, hX⟩).isUnit
  have ⟨_, hC⟩ := isCentrosymmetric_conj_evenBlockMatrix A B C D X hXunit hAD hCB
  have hQinv_eq : Q⁻¹ = Qᴴ := by
    apply inv_eq_left_inv
    rw [← star_eq_conjTranspose]
    exact hQmem.1
  rw [← hQinv_eq]
  exact ⟨hQmem, hC⟩

/-- Odd-dimension unitary remark: over any commutative star ring `R` (in particular `ℂ`), if `X`
is unitary and satisfies `X * A = D * X`, `C = X * B * X`, `w = X * x`, and `y = z * X`, then
`Q := oddBlockDiag (X * reversal m R)` is unitary and `Qᴴ * oddBlockMatrix A B C D x w y z μ * Q`
is centrosymmetric. -/
theorem isCentrosymmetric_unitary_conj_oddBlockMatrix
    (A B C D : Matrix (Fin m) (Fin m) R) (x w : Matrix (Fin m) (Fin 1) R)
    (y z : Matrix (Fin 1) (Fin m) R) (μ : R) (X : Matrix (Fin m) (Fin m) R)
    (hX : X ∈ Matrix.unitaryGroup (Fin m) R)
    (hAD : X * A = D * X) (hCB : C = X * B * X)
    (hxw : w = X * x) (hyz : y = z * X) :
    let Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R :=
      oddBlockDiag (X * reversal m R)
    Q ∈ Matrix.unitaryGroup (Fin (2 * m + 1)) R ∧
      (Qᴴ * oddBlockMatrix A B C D x w y z μ * Q).IsCentrosymmetric := by
  intro Q
  have hQmem : Q ∈ Matrix.unitaryGroup (Fin (2 * m + 1)) R := by
    rw [oddBlockDiag_mem_unitaryGroup_iff]
    exact mul_mem hX reversal_mem_unitaryGroup
  have hXunit : IsUnit X := (Unitary.toUnits ⟨X, hX⟩).isUnit
  have ⟨_, hC⟩ :=
    isCentrosymmetric_conj_oddBlockMatrix A B C D x w y z μ X hXunit hAD hCB hxw hyz
  have hQinv_eq : Q⁻¹ = Qᴴ := by
    apply inv_eq_left_inv
    rw [← star_eq_conjTranspose]
    exact hQmem.1
  rw [← hQinv_eq]
  exact ⟨hQmem, hC⟩

end UnitaryRemark

/-! ### 3. Non-necessity witness -/

section NonNecessity

/-- Concrete `2 × 2` complex witness showing the block-equation hypotheses are not necessary for
similarity to a centrosymmetric matrix:
`M = ((1, 3), (2, 2))` admits no invertible `1 × 1` solution `X` to `X * A = D * X` and
`C = X * B * X`, yet is similar to the centrosymmetric matrix `C₀ = ((3/2, 5/2), (5/2, 3/2))`, and
both have eigenvalues `{-1, 4}`. -/
theorem fin_two_non_necessity_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 3) else (if j = 0 then 2 else 2)
    let C₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (3 / 2 : ℂ) else 5 / 2
    let N := M.submatrix (evenBlockEquiv 1) (evenBlockEquiv 1)
    (¬ ∃ X : Matrix (Fin 1) (Fin 1) ℂ, IsUnit X ∧
        X * N.toBlocks₁₁ = N.toBlocks₂₂ * X ∧ N.toBlocks₂₁ = X * N.toBlocks₁₂ * X) ∧
      C₀.IsCentrosymmetric ∧
      IsConj M C₀ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue M.toLin' μ ↔ μ = -1 ∨ μ = 4) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue C₀.toLin' μ ↔ μ = -1 ∨ μ = 4) := by
  intro M C₀ N
  have hnoX : ¬ ∃ X : Matrix (Fin 1) (Fin 1) ℂ, IsUnit X ∧
      X * N.toBlocks₁₁ = N.toBlocks₂₂ * X ∧ N.toBlocks₂₁ = X * N.toBlocks₁₂ * X := by
    rintro ⟨X, hX, hAD, -⟩
    have h00 := congrFun (congrFun hAD 0) 0
    have hA : N.toBlocks₁₁ 0 0 = 1 := by
      simp [N, M, evenBlockEquiv_def]
      rfl
    have hD : N.toBlocks₂₂ 0 0 = 2 := by
      simp [N, M, evenBlockEquiv_def]
      rfl
    have hX0 : X 0 0 = 0 := by
      have hmul : X 0 0 * 1 = 2 * X 0 0 := by
        simpa [Matrix.mul_apply, hA, hD] using h00
      linear_combination -hmul
    have hdet : X.det = 0 := by
      rw [det_unique]
      exact hX0
    exact ((isUnit_iff_isUnit_det X).mp hX).ne_zero hdet
  have hC₀ : C₀.IsCentrosymmetric := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C₀]
  let P : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if j = 0 then 1 else (if i = 0 then 3 else -2)
  have hPdet : P.det = -5 := by
    rw [det_fin_two]
    norm_num [P]
  have hPunit : IsUnit P := by
    rw [isUnit_iff_isUnit_det, hPdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![4, -1]
  have hMP : M * P = P * D₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, P, D₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMPinv : P⁻¹ * M * P = D₀ := by
    have hPdet' : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hPunit
    rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, nonsing_inv_mul P hPdet', Matrix.one_mul]
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
  have hUdet : U.det = -2 := by
    rw [det_fin_two]
    norm_num [U]
  have hUunit : IsUnit U := by
    rw [isUnit_iff_isUnit_det, hUdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hDC : D₀ * U = U * C₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D₀, U, C₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hDUinv : U⁻¹ * D₀ * U = C₀ := by
    have hUdet' : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hUunit
    rw [Matrix.mul_assoc, hDC, ← Matrix.mul_assoc, nonsing_inv_mul U hUdet', Matrix.one_mul]
  have hconj : IsConj M C₀ :=
    (hMPinv ▸ isConj_of_isUnit_conj hPunit).trans (hDUinv ▸ isConj_of_isUnit_conj hUunit)
  have heigM : ∀ μ : ℂ, Module.End.HasEigenvalue M.toLin' μ ↔ μ = -1 ∨ μ = 4 := by
    intro μ
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      Polynomial.IsRoot.def, charpoly_fin_two]
    have htr : M.trace = 3 := by
      rw [trace_fin_two]
      norm_num [M]
    have hdetM : M.det = -4 := by
      rw [det_fin_two]
      norm_num [M]
    rw [htr, hdetM]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    constructor
    · intro h
      have hfac : (μ + 1) * (μ - 4) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h4
      · exact Or.inl (by linear_combination h1)
      · exact Or.inr (by linear_combination h4)
    · rintro (rfl | rfl) <;> norm_num
  have heigC : ∀ μ : ℂ, Module.End.HasEigenvalue C₀.toLin' μ ↔ μ = -1 ∨ μ = 4 := by
    intro μ
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      Polynomial.IsRoot.def, charpoly_fin_two]
    have htr : C₀.trace = 3 := by
      rw [trace_fin_two]
      norm_num [C₀]
    have hdetC : C₀.det = -4 := by
      rw [det_fin_two]
      norm_num [C₀]
    rw [htr, hdetC]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    constructor
    · intro h
      have hfac : (μ + 1) * (μ - 4) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h4
      · exact Or.inl (by linear_combination h1)
      · exact Or.inr (by linear_combination h4)
    · rintro (rfl | rfl) <;> norm_num
  exact ⟨hnoX, hC₀, hconj, heigM, heigC⟩

end NonNecessity

/-! ### 4. `2 × 2` similarity characterization over `ℂ` -/

section FinTwoChar

private lemma fin_two_isCentrosymmetric_eq (C : Matrix (Fin 2) (Fin 2) ℂ)
    (hC : C.IsCentrosymmetric) :
    C 1 1 = C 0 0 ∧ C 1 0 = C 0 1 :=
  ⟨(hC 0 0).symm, (hC 0 1).symm⟩

private lemma hasEigenvalue_of_isConj {n : ℕ} (M C : Matrix (Fin n) (Fin n) ℂ)
    (hMC : IsConj M C) (μ : ℂ) :
    Module.End.HasEigenvalue C.toLin' μ → Module.End.HasEigenvalue M.toLin' μ := by
  intro hC
  obtain ⟨Q, hQ⟩ := hMC
  have hchar : C.charpoly = M.charpoly := by
    have hconj : (Q : Matrix (Fin n) (Fin n) ℂ) * M * ((Q : Matrix (Fin n) (Fin n) ℂ)⁻¹) = C := by
      rw [SemiconjBy] at hQ
      rw [← coe_units_inv Q, hQ, Matrix.mul_assoc]
      simp
    rw [← hconj]
    exact charpoly_units_conj Q M
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', ← hchar]
  rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hC

/-- Characterization of `2 × 2` complex matrices similar to a centrosymmetric matrix:
`M : Matrix (Fin 2) (Fin 2) ℂ` is similar to a centrosymmetric matrix if and only if `M` is a
scalar multiple of the identity or `M` has two distinct eigenvalues. -/
theorem exists_isConj_isCentrosymmetric_fin_two_complex_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ C : Matrix (Fin 2) (Fin 2) ℂ, C.IsCentrosymmetric ∧ IsConj M C) ↔
      (∃ c : ℂ, M = c • 1) ∨
        (∃ lam₁ lam₂ : ℂ, lam₁ ≠ lam₂ ∧
          Module.End.HasEigenvalue M.toLin' lam₁ ∧ Module.End.HasEigenvalue M.toLin' lam₂) := by
  constructor
  · rintro ⟨C, hC, hMC⟩
    obtain ⟨hC11, hC10⟩ := fin_two_isCentrosymmetric_eq C hC
    let a : ℂ := C 0 0
    let b : ℂ := C 0 1
    by_cases hb : b = 0
    · left
      refine ⟨a, ?_⟩
      have hCa : C = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [a, hC11, hC10, show C 0 1 = 0 from hb]
      obtain ⟨Q, hQ⟩ := hMC
      have hMQ : (Q : Matrix (Fin 2) (Fin 2) ℂ) * M = C * Q := hQ.eq
      rw [hCa, Matrix.smul_mul, Matrix.one_mul] at hMQ
      have hMQ' :
          (Q : Matrix (Fin 2) (Fin 2) ℂ) * M = Q.val * (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        simpa [Matrix.mul_smul, Matrix.mul_one] using hMQ
      exact Q.isUnit.mul_left_cancel hMQ'
    · right
      refine ⟨a + b, a - b, ?_, ?_, ?_⟩
      · intro h
        apply hb
        linear_combination (h : a + b = a - b) / 2
      · apply hasEigenvalue_of_isConj M C hMC
        apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, 1])
        refine ⟨?_, ?_⟩
        · rw [Module.End.mem_eigenspace_iff]
          ext i
          fin_cases i <;>
            simp [toLin'_apply, Matrix.mulVec, dotProduct, a, b, hC11, hC10, add_comm]
        · intro h0
          have h00 := congrFun h0 0
          simp at h00
      · apply hasEigenvalue_of_isConj M C hMC
        apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -1])
        refine ⟨?_, ?_⟩
        · rw [Module.End.mem_eigenspace_iff]
          ext i
          fin_cases i <;> simp [toLin'_apply, Matrix.mulVec, dotProduct, a, b, hC11, hC10] <;> ring
        · intro h0
          have h00 := congrFun h0 0
          simp at h00
  · rintro (⟨c, rfl⟩ | ⟨lam₁, lam₂, hne, h1, h2⟩)
    · refine ⟨c • (1 : Matrix (Fin 2) (Fin 2) ℂ), isCentrosymmetric_one.smul c, IsConj.refl _⟩
    · obtain ⟨v₁, hv₁⟩ := h1.exists_hasEigenvector
      obtain ⟨v₂, hv₂⟩ := h2.exists_hasEigenvector
      let lam : Fin 2 → ℂ := ![lam₁, lam₂]
      let v : Fin 2 → (Fin 2 → ℂ) := ![v₁, v₂]
      have hlin : LinearIndependent ℂ v := by
        refine Module.End.eigenvectors_linearIndependent' M.toLin' lam ?_ v ?_
        · intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact False.elim (hne hij)
          · exact False.elim (hne hij.symm)
          · rfl
        · intro i
          fin_cases i <;> simpa [lam, v]
      let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ v j i
      have hPcol : LinearIndependent ℂ P.col := by
        have hcol_eq : P.col = v := by
          ext j i
          rfl
        rw [hcol_eq]
        exact hlin
      have hPunit : IsUnit P := linearIndependent_col_iff_isUnit.mp hPcol
      have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hPunit
      have hv₁eq : M *ᵥ v₁ = lam₁ • v₁ := by
        simpa [toLin'_apply] using hv₁.apply_eq_smul
      have hv₂eq : M *ᵥ v₂ = lam₂ • v₂ := by
        simpa [toLin'_apply] using hv₂.apply_eq_smul
      have hMP : M * P = P * diagonal lam := by
        ext i j
        rw [Matrix.mul_apply, Matrix.mul_diagonal]
        fin_cases j
        · have hi := congrFun hv₁eq i
          simpa [P, v, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
        · have hi := congrFun hv₂eq i
          simpa [P, v, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
      have hMPinv : P⁻¹ * M * P = diagonal lam := by
        rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, nonsing_inv_mul P hPdet, Matrix.one_mul]
      let U : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
      have hUdet : U.det = -2 := by
        rw [det_fin_two]
        norm_num [U]
      have hUunit : IsUnit U := by
        rw [isUnit_iff_isUnit_det, hUdet]
        exact isUnit_iff_ne_zero.mpr (by norm_num)
      have hUdet' : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hUunit
      let C : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun i j ↦ if i = j then (lam₁ + lam₂) / 2 else (lam₁ - lam₂) / 2
      have hC : C.IsCentrosymmetric := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [C]
      have hUC : diagonal lam * U = U * C := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [lam, U, C, Matrix.mul_apply] <;> ring
      have hDUinv : U⁻¹ * diagonal lam * U = C := by
        rw [Matrix.mul_assoc, hUC, ← Matrix.mul_assoc, nonsing_inv_mul U hUdet', Matrix.one_mul]
      refine ⟨C, hC, ?_⟩
      exact (hMPinv ▸ isConj_of_isUnit_conj hPunit).trans (hDUinv ▸ isConj_of_isUnit_conj hUunit)

end FinTwoChar

end Papers.arxiv_2210_04594
