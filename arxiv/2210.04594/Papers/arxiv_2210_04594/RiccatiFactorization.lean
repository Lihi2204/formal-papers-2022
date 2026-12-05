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

/-!
# Block Determinant Factorizations via Algebraic Matrix Riccati Equations

This module formalizes the algebraic matrix Riccati determinant factorizations, their comparison
for invertible and non-inverse solution pairs, the counterexample showing that an invertible
Riccati solution need not imply similarity to a centrosymmetric matrix, and the resulting
singularity criterion for block matrices from Section 2 of Itzá-Ortiz and
Martínez-Avendaño, "Matrices similar to centrosymmetric matrices" (`arXiv:2210.04594v1`), together
with 1-to-1 recalls of Aitken's centrosymmetric determinant factorizations.

## Main declarations

- `Papers.arxiv_2210_04594.det_centrosymmetric_evenBlockMatrix` and
  `Papers.arxiv_2210_04594.det_centrosymmetric_oddBlockMatrix`: 1-to-1 recalls of Aitken's
  even- and odd-dimension centrosymmetric determinant factorizations from
  `PaperLib.LinearAlgebra.Matrix.Centrosymmetric`.
- `Papers.arxiv_2210_04594.det_fromBlocks_of_riccati_left`: If
  `C = X * A - D * X + X * B * X`, then
  `(fromBlocks A B C D).det = (A + B * X).det * (D - X * B).det`.
- `Papers.arxiv_2210_04594.det_eq_of_reindex_fromBlocks_of_riccati_left`: `Fin n`-indexed
  block-partition specialization of `det_fromBlocks_of_riccati_left` for blocks of sizes `s` and
  `n - s`.
- `Papers.arxiv_2210_04594.det_fromBlocks_of_riccati_right`: If
  `B = Y * D - A * Y + Y * C * Y`, then
  `(fromBlocks A B C D).det = (A - Y * C).det * (D + C * Y).det`.
- `Papers.arxiv_2210_04594.det_eq_of_reindex_fromBlocks_of_riccati_right`: `Fin n`-indexed
  block-partition specialization of `det_fromBlocks_of_riccati_right` for blocks of sizes `s` and
  `n - s`.
- `Papers.arxiv_2210_04594.riccati_right_of_riccati_left_isUnit` and
  `Papers.arxiv_2210_04594.det_riccati_factors_eq_of_isUnit`: When `X` is an invertible square
  solution of `C = X * A - D * X + X * B * X`, `X⁻¹` solves `B = Y * D - A * Y + Y * C * Y` and
  the two determinant factorizations have matching factors (swapped in order).
- `Papers.arxiv_2210_04594.riccati_non_inverse_witness`: Concrete block-matrix witness showing
  both Riccati equations can be satisfied by matrices `X` and `Y` that are not inverses of each
  other while yielding the same determinant factorization.
- `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_eq_mul_and_mul_eq`,
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_eq_neg_mul_and_mul_eq_neg`,
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_eq_mul_right_and_mul_eq`,
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_eq_neg_mul_right_and_mul_eq_neg`,
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_riccati_system`, and
  `Papers.arxiv_2210_04594.det_eq_zero_of_reindex_fromBlocks_of_riccati_system`: Over an
  integral domain, a nonzero solution to any of the four two-equation Riccati subsystems forces
  `(fromBlocks A B C D).det = 0` (and the `Fin n`-indexed block-partition specialization).
- `Papers.arxiv_2210_04594.eq_zero_of_isCentrosymmetric_of_mul_self_eq_zero`: Over an integral
  domain with `(2 : K) ≠ 0`, every `2 × 2` centrosymmetric matrix `C₀` satisfying `C₀ * C₀ = 0`
  is `0`.
- `Papers.arxiv_2210_04594.riccati_not_similar_centrosymmetric_witness`: Concrete `2 × 2`
  witness `M = Matrix.of fun _ j ↦ if j = 0 then 1 else -1` over an integral domain with
  `(2 : K) ≠ 0` satisfying `C = X * A - D * X + X * B * X` (and both left two-equation
  subsystems) for `X = 1`, yet `M * M = 0`, `M ≠ 0`, and `M` is not similar to any
  centrosymmetric matrix.

## Source correspondence

Compiled LaTeX source: `main.tex` (`arXiv:2210.04594v1`),
Section 2:
- : `Papers.arxiv_2210_04594.det_centrosymmetric_evenBlockMatrix`,
  `Papers.arxiv_2210_04594.det_centrosymmetric_oddBlockMatrix` (recalling
  `Matrix.det_evenBlockMatrix_of_isCentrosymmetric` and
  `Matrix.det_oddBlockMatrix_of_isCentrosymmetric` from
  `PaperLib.LinearAlgebra.Matrix.Centrosymmetric`).
- : `Papers.arxiv_2210_04594.det_fromBlocks_of_riccati_left`,
  `Papers.arxiv_2210_04594.det_eq_of_reindex_fromBlocks_of_riccati_left`.
- Non-similarity example following  (`2 × 2` witness in characteristic `≠ 2`):
  `Papers.arxiv_2210_04594.eq_zero_of_isCentrosymmetric_of_mul_self_eq_zero`,
  `Papers.arxiv_2210_04594.riccati_not_similar_centrosymmetric_witness`.
- : `Papers.arxiv_2210_04594.det_fromBlocks_of_riccati_right`,
  `Papers.arxiv_2210_04594.det_eq_of_reindex_fromBlocks_of_riccati_right`.
- Comparison of the two Riccati factorizations (invertible `X` and non-inverse example):
  `Papers.arxiv_2210_04594.riccati_right_of_riccati_left_isUnit`,
  `Papers.arxiv_2210_04594.det_riccati_factors_eq_of_isUnit`,
  `Papers.arxiv_2210_04594.riccati_non_inverse_witness`.
- Singularity proposition for four two-equation systems:
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_eq_mul_and_mul_eq`,
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_eq_neg_mul_and_mul_eq_neg`,
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_eq_mul_right_and_mul_eq`,
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_eq_neg_mul_right_and_mul_eq_neg`,
  `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_riccati_system`,
  `Papers.arxiv_2210_04594.det_eq_zero_of_reindex_fromBlocks_of_riccati_system`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04594

open Matrix
open PaperLib.Matrix (reversal)

section AitkenRecalls

variable {m : ℕ} {R : Type*} [CommRing R]

/-- **Aitken's even-dimension determinant factorization**: over any commutative ring `R`, any
centrosymmetric block matrix `evenBlockMatrix A B C D` satisfies
`det (evenBlockMatrix A B C D) = det (A + B * J_m) * det (A - B * J_m)`. -/
theorem det_centrosymmetric_evenBlockMatrix {A B C D : Matrix (Fin m) (Fin m) R}
    (hM : (evenBlockMatrix A B C D).IsCentrosymmetric) :
    (evenBlockMatrix A B C D).det =
      (A + B * reversal m R).det * (A - B * reversal m R).det :=
  Matrix.det_evenBlockMatrix_of_isCentrosymmetric hM

/-- **Aitken's odd-dimension determinant factorization**: over any commutative ring `R`, any
centrosymmetric block matrix `oddBlockMatrix A B C D x w y z μ` satisfies
`det (oddBlockMatrix A B C D x w y z μ) =`
`det (fromBlocks (A + B * J_m) x (2 • y) μ) * det (A - B * J_m)`. -/
theorem det_centrosymmetric_oddBlockMatrix {A B C D : Matrix (Fin m) (Fin m) R}
    {x w : Matrix (Fin m) (Fin 1) R} {y z : Matrix (Fin 1) (Fin m) R} {μ : R}
    (hM : (oddBlockMatrix A B C D x w y z μ).IsCentrosymmetric) :
    (oddBlockMatrix A B C D x w y z μ).det =
      (fromBlocks (A + B * reversal m R) x ((2 : R) • y) (Matrix.of fun _ _ ↦ μ)).det *
        (A - B * reversal m R).det :=
  Matrix.det_oddBlockMatrix_of_isCentrosymmetric hM

end AitkenRecalls

section RiccatiFactorization

variable {m k K : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [CommRing K]

/-- If `X` satisfies the algebraic matrix Riccati equation `C = X * A - D * X + X * B * X`,
then the determinant of `fromBlocks A B C D` factors as `(A + B * X).det * (D - X * B).det`. -/
theorem det_fromBlocks_of_riccati_left
    (A : Matrix m m K) (B : Matrix m k K) (C : Matrix k m K) (D : Matrix k k K)
    (X : Matrix k m K) (hC : C = X * A - D * X + X * B * X) :
    (fromBlocks A B C D).det = (A + B * X).det * (D - X * B).det := by
  have hmul :
      fromBlocks (1 : Matrix m m K) 0 (-X) 1 * fromBlocks A B C D *
          fromBlocks (1 : Matrix m m K) 0 X 1 =
        fromBlocks (A + B * X) B 0 (D - X * B) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul]
    congr 1
    · rw [hC, Matrix.add_mul, Matrix.neg_mul]
      abel
    · rw [sub_eq_add_neg, add_comm]
  have hdet := congrArg Matrix.det hmul
  simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one,
    one_mul] at hdet
  exact hdet

/-- `Fin n`-indexed block-partition form of `det_fromBlocks_of_riccati_left`: if an
`n × n` matrix `M` is reindexed from `fromBlocks A B C D` with `s × s` upper-left block `A` and
`(n - s) × (n - s)` lower-right block `D` (for `s ≤ n`), and `C = X * A - D * X + X * B * X`,
then `M.det = (A + B * X).det * (D - X * B).det`. -/
theorem det_eq_of_reindex_fromBlocks_of_riccati_left {n s : ℕ} (hs : s ≤ n)
    (M : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin s) (Fin s) K) (B : Matrix (Fin s) (Fin (n - s)) K)
    (C : Matrix (Fin (n - s)) (Fin s) K) (D : Matrix (Fin (n - s)) (Fin (n - s)) K)
    (hM : M = (fromBlocks A B C D).reindex
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs)))
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))))
    (X : Matrix (Fin (n - s)) (Fin s) K) (hC : C = X * A - D * X + X * B * X) :
    M.det = (A + B * X).det * (D - X * B).det := by
  rw [hM, det_reindex_self]
  exact det_fromBlocks_of_riccati_left A B C D X hC

/-- If `Y` satisfies the algebraic matrix Riccati equation `B = Y * D - A * Y + Y * C * Y`,
then the determinant of `fromBlocks A B C D` factors as `(A - Y * C).det * (D + C * Y).det`. -/
theorem det_fromBlocks_of_riccati_right
    (A : Matrix m m K) (B : Matrix m k K) (C : Matrix k m K) (D : Matrix k k K)
    (Y : Matrix m k K) (hB : B = Y * D - A * Y + Y * C * Y) :
    (fromBlocks A B C D).det = (A - Y * C).det * (D + C * Y).det := by
  have hmul :
      fromBlocks (1 : Matrix m m K) (-Y) 0 1 * fromBlocks A B C D *
          fromBlocks (1 : Matrix m m K) Y 0 1 =
        fromBlocks (A - Y * C) 0 C (D + C * Y) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul]
    congr 1
    · rw [sub_eq_add_neg]
    · rw [hB, Matrix.add_mul, Matrix.neg_mul]
      abel
    · rw [add_comm]
  have hdet := congrArg Matrix.det hmul
  simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one,
    one_mul] at hdet
  exact hdet

/-- `Fin n`-indexed block-partition form of `det_fromBlocks_of_riccati_right`: if an
`n × n` matrix `M` is reindexed from `fromBlocks A B C D` with `s × s` upper-left block `A` and
`(n - s) × (n - s)` lower-right block `D` (for `s ≤ n`), and `B = Y * D - A * Y + Y * C * Y`,
then `M.det = (A - Y * C).det * (D + C * Y).det`. -/
theorem det_eq_of_reindex_fromBlocks_of_riccati_right {n s : ℕ} (hs : s ≤ n)
    (M : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin s) (Fin s) K) (B : Matrix (Fin s) (Fin (n - s)) K)
    (C : Matrix (Fin (n - s)) (Fin s) K) (D : Matrix (Fin (n - s)) (Fin (n - s)) K)
    (hM : M = (fromBlocks A B C D).reindex
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs)))
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))))
    (Y : Matrix (Fin s) (Fin (n - s)) K) (hB : B = Y * D - A * Y + Y * C * Y) :
    M.det = (A - Y * C).det * (D + C * Y).det := by
  rw [hM, det_reindex_self]
  exact det_fromBlocks_of_riccati_right A B C D Y hB

end RiccatiFactorization

section RiccatiComparison

variable {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]

/-- If `X` is an invertible square matrix satisfying `C = X * A - D * X + X * B * X`, then
`X⁻¹` satisfies the dual Riccati equation `B = X⁻¹ * D - A * X⁻¹ + X⁻¹ * C * X⁻¹`. -/
theorem riccati_right_of_riccati_left_isUnit
    (A B C D X : Matrix m m K) (hX : IsUnit X)
    (hC : C = X * A - D * X + X * B * X) :
    B = X⁻¹ * D - A * X⁻¹ + X⁻¹ * C * X⁻¹ := by
  have hdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX
  calc
    B = X⁻¹ * (X * B * X) * X⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet,
        Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
    _ = X⁻¹ * (C - X * A + D * X) * X⁻¹ := by
      congr 2
      rw [hC]
      abel
    _ = X⁻¹ * C * X⁻¹ - X⁻¹ * (X * A) * X⁻¹ + X⁻¹ * (D * X) * X⁻¹ := by
      rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
    _ = X⁻¹ * C * X⁻¹ - A * X⁻¹ + X⁻¹ * D := by
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet,
        ← Matrix.mul_assoc X⁻¹ D X, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
    _ = X⁻¹ * D - A * X⁻¹ + X⁻¹ * C * X⁻¹ := by
      abel

/-- When `X` is an invertible square matrix satisfying `C = X * A - D * X + X * B * X`, the
determinant factors from the two Riccati factorizations agree up to order:
`(A - X⁻¹ * C).det = (D - X * B).det` and `(D + C * X⁻¹).det = (A + B * X).det`. -/
theorem det_riccati_factors_eq_of_isUnit
    (A B C D X : Matrix m m K) (hX : IsUnit X)
    (hC : C = X * A - D * X + X * B * X) :
    (A - X⁻¹ * C).det = (D - X * B).det ∧ (D + C * X⁻¹).det = (A + B * X).det := by
  have hdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX
  have h1 : A - X⁻¹ * C = X⁻¹ * (D - X * B) * X := by
    calc
      A - X⁻¹ * C = A - X⁻¹ * (X * A - D * X + X * B * X) := by rw [hC]
      _ = A - (X⁻¹ * (X * A) - X⁻¹ * (D * X) + X⁻¹ * (X * (B * X))) := by
        rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc X B X]
      _ = A - (A - X⁻¹ * (D * X) + B * X) := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet,
          Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
      _ = X⁻¹ * (D * X) - B * X := by abel
      _ = X⁻¹ * (D * X) - X⁻¹ * (X * (B * X)) := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
      _ = X⁻¹ * (D - X * B) * X := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : D + C * X⁻¹ = X * (A + B * X) * X⁻¹ := by
    calc
      D + C * X⁻¹ = D + (X * A - D * X + X * B * X) * X⁻¹ := by rw [hC]
      _ = D + (X * A * X⁻¹ - D * X * X⁻¹ + X * B * X * X⁻¹) := by
        rw [Matrix.add_mul, Matrix.sub_mul]
      _ = D + (X * A * X⁻¹ - D + X * B) := by
        rw [Matrix.mul_nonsing_inv_cancel_right _ _ hdet,
          Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
      _ = X * A * X⁻¹ + X * B := by abel
      _ = X * A * X⁻¹ + X * B * X * X⁻¹ := by
        rw [Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
      _ = X * (A + B * X) * X⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc X B X]
  exact ⟨by rw [h1, det_conj' hX], by rw [h2, det_conj hX]⟩

/-- For the block matrix with blocks `A = 1`, `B = 1`, `C = 0`, `D = (2 : K) • 1` on any nonempty
finite index set over a nontrivial commutative ring, `X = 0` solves the left Riccati equation,
`Y = 1` solves the right Riccati equation, `X` and `Y` are not inverses (`X * Y ≠ 1`), and both
determinant factorizations yield identical factors. -/
theorem riccati_non_inverse_witness [Nonempty m] [Nontrivial K] :
    let A : Matrix m m K := 1
    let B : Matrix m m K := 1
    let C : Matrix m m K := 0
    let D : Matrix m m K := (2 : K) • 1
    let X : Matrix m m K := 0
    let Y : Matrix m m K := 1
    C = X * A - D * X + X * B * X ∧
      B = Y * D - A * Y + Y * C * Y ∧
      X * Y ≠ 1 ∧
      (A + B * X).det = (A - Y * C).det ∧
      (D - X * B).det = (D + C * Y).det := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [two_smul]
  · rw [Matrix.zero_mul]
    exact zero_ne_one
  · simp
  · simp

end RiccatiComparison

section SingularityHelpers

variable {m k K : Type*} [CommRing K] [IsDomain K]

/-- Over an integral domain, if `P * X = 0` for a square matrix `P` and a nonzero matrix `X`,
then `P.det = 0`. -/
private lemma det_eq_zero_of_mul_eq_zero_of_ne_zero [Fintype k] [DecidableEq k]
    {P : Matrix k k K} {X : Matrix k m K} (hPX : P * X = 0) (hX : X ≠ 0) :
    P.det = 0 := by
  have hsmul : P.det • X = 0 := by
    calc
      P.det • X = (P.det • (1 : Matrix k k K)) * X := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (adjugate P * P) * X := by rw [adjugate_mul]
      _ = adjugate P * (P * X) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hPX, Matrix.mul_zero]
  have ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    ext i j
    exact h i j
  have hmul : P.det * X i j = 0 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hsmul i) j
  exact (mul_eq_zero.mp hmul).resolve_right hij

/-- Over an integral domain, if `X * P = 0` for a square matrix `P` and a nonzero matrix `X`,
then `P.det = 0`. -/
private lemma det_eq_zero_of_mul_eq_zero_left_of_ne_zero [Fintype m] [DecidableEq m]
    {P : Matrix m m K} {X : Matrix k m K} (hXP : X * P = 0) (hX : X ≠ 0) :
    P.det = 0 := by
  have hsmul : P.det • X = 0 := by
    calc
      P.det • X = X * (P.det • (1 : Matrix m m K)) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      _ = X * (P * adjugate P) := by rw [mul_adjugate]
      _ = (X * P) * adjugate P := by rw [← Matrix.mul_assoc]
      _ = 0 := by rw [hXP, Matrix.zero_mul]
  have ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    ext i j
    exact h i j
  have hmul : P.det * X i j = 0 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hsmul i) j
  exact (mul_eq_zero.mp hmul).resolve_right hij

end SingularityHelpers

section SingularityCriterion

variable {m k K : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
  [CommRing K] [IsDomain K]

/-- Over an integral domain, if there exists `X ≠ 0` such that `C = X * A` and `D * X = X * B * X`,
then `(fromBlocks A B C D).det = 0`. -/
theorem det_fromBlocks_eq_zero_of_eq_mul_and_mul_eq
    (A : Matrix m m K) (B : Matrix m k K) (C : Matrix k m K) (D : Matrix k k K)
    (X : Matrix k m K) (hX : X ≠ 0) (hC : C = X * A) (hDX : D * X = X * B * X) :
    (fromBlocks A B C D).det = 0 := by
  have hric : C = X * A - D * X + X * B * X := by
    rw [hC, hDX, sub_add_cancel]
  have hzero : (D - X * B) * X = 0 := by
    rw [Matrix.sub_mul, hDX, sub_self]
  rw [det_fromBlocks_of_riccati_left A B C D X hric,
    det_eq_zero_of_mul_eq_zero_of_ne_zero hzero hX, mul_zero]

/-- Over an integral domain, if there exists `X ≠ 0` such that `C = -(D * X)` and
`X * A = -(X * B * X)`, then `(fromBlocks A B C D).det = 0`. -/
theorem det_fromBlocks_eq_zero_of_eq_neg_mul_and_mul_eq_neg
    (A : Matrix m m K) (B : Matrix m k K) (C : Matrix k m K) (D : Matrix k k K)
    (X : Matrix k m K) (hX : X ≠ 0) (hC : C = -(D * X)) (hXA : X * A = -(X * B * X)) :
    (fromBlocks A B C D).det = 0 := by
  have hric : C = X * A - D * X + X * B * X := by
    rw [hC, hXA]
    abel
  have hzero : X * (A + B * X) = 0 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hXA, neg_add_cancel]
  rw [det_fromBlocks_of_riccati_left A B C D X hric,
    det_eq_zero_of_mul_eq_zero_left_of_ne_zero hzero hX, zero_mul]

/-- Over an integral domain, if there exists `Y ≠ 0` such that `B = Y * D` and `A * Y = Y * C * Y`,
then `(fromBlocks A B C D).det = 0`. -/
theorem det_fromBlocks_eq_zero_of_eq_mul_right_and_mul_eq
    (A : Matrix m m K) (B : Matrix m k K) (C : Matrix k m K) (D : Matrix k k K)
    (Y : Matrix m k K) (hY : Y ≠ 0) (hB : B = Y * D) (hAY : A * Y = Y * C * Y) :
    (fromBlocks A B C D).det = 0 := by
  have hric : B = Y * D - A * Y + Y * C * Y := by
    rw [hB, hAY, sub_add_cancel]
  have hzero : (A - Y * C) * Y = 0 := by
    rw [Matrix.sub_mul, hAY, sub_self]
  rw [det_fromBlocks_of_riccati_right A B C D Y hric,
    det_eq_zero_of_mul_eq_zero_of_ne_zero hzero hY, zero_mul]

/-- Over an integral domain, if there exists `Y ≠ 0` such that `B = -(A * Y)` and
`Y * D = -(Y * C * Y)`, then `(fromBlocks A B C D).det = 0`. -/
theorem det_fromBlocks_eq_zero_of_eq_neg_mul_right_and_mul_eq_neg
    (A : Matrix m m K) (B : Matrix m k K) (C : Matrix k m K) (D : Matrix k k K)
    (Y : Matrix m k K) (hY : Y ≠ 0) (hB : B = -(A * Y)) (hYD : Y * D = -(Y * C * Y)) :
    (fromBlocks A B C D).det = 0 := by
  have hric : B = Y * D - A * Y + Y * C * Y := by
    rw [hB, hYD]
    abel
  have hzero : Y * (D + C * Y) = 0 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hYD, neg_add_cancel]
  rw [det_fromBlocks_of_riccati_right A B C D Y hric,
    det_eq_zero_of_mul_eq_zero_left_of_ne_zero hzero hY, mul_zero]

/-- Over an integral domain, if a block matrix `fromBlocks A B C D` admits a nonzero matrix `X`
or `Y` satisfying any of the four two-equation Riccati subsystems
1. `C = X * A` and `D * X = X * B * X`,
2. `C = -(D * X)` and `X * A = -(X * B * X)`,
3. `B = Y * D` and `A * Y = Y * C * Y`,
4. `B = -(A * Y)` and `Y * D = -(Y * C * Y)`,
then `(fromBlocks A B C D).det = 0`. -/
theorem det_fromBlocks_eq_zero_of_riccati_system
    (A : Matrix m m K) (B : Matrix m k K) (C : Matrix k m K) (D : Matrix k k K)
    (h : (∃ X : Matrix k m K, X ≠ 0 ∧ C = X * A ∧ D * X = X * B * X) ∨
      (∃ X : Matrix k m K, X ≠ 0 ∧ C = -(D * X) ∧ X * A = -(X * B * X)) ∨
      (∃ Y : Matrix m k K, Y ≠ 0 ∧ B = Y * D ∧ A * Y = Y * C * Y) ∨
      (∃ Y : Matrix m k K, Y ≠ 0 ∧ B = -(A * Y) ∧ Y * D = -(Y * C * Y))) :
    (fromBlocks A B C D).det = 0 := by
  rcases h with ⟨X, hX, hC, hDX⟩ | ⟨X, hX, hC, hXA⟩ | ⟨Y, hY, hB, hAY⟩ | ⟨Y, hY, hB, hYD⟩
  · exact det_fromBlocks_eq_zero_of_eq_mul_and_mul_eq A B C D X hX hC hDX
  · exact det_fromBlocks_eq_zero_of_eq_neg_mul_and_mul_eq_neg A B C D X hX hC hXA
  · exact det_fromBlocks_eq_zero_of_eq_mul_right_and_mul_eq A B C D Y hY hB hAY
  · exact det_fromBlocks_eq_zero_of_eq_neg_mul_right_and_mul_eq_neg A B C D Y hY hB hYD

/-- `Fin n`-indexed block-partition form of `det_fromBlocks_eq_zero_of_riccati_system`:
over an integral domain, if an `n × n` matrix `M` is reindexed from `fromBlocks A B C D` with
`s × s` upper-left block `A` and `(n - s) × (n - s)` lower-right block `D` (for `s ≤ n`), and
admits a nonzero matrix `X` or `Y` satisfying any of the four two-equation Riccati subsystems
1. `C = X * A` and `D * X = X * B * X`,
2. `C = -(D * X)` and `X * A = -(X * B * X)`,
3. `B = Y * D` and `A * Y = Y * C * Y`,
4. `B = -(A * Y)` and `Y * D = -(Y * C * Y)`,
then `M.det = 0`. -/
theorem det_eq_zero_of_reindex_fromBlocks_of_riccati_system {n s : ℕ} (hs : s ≤ n)
    (M : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin s) (Fin s) K) (B : Matrix (Fin s) (Fin (n - s)) K)
    (C : Matrix (Fin (n - s)) (Fin s) K) (D : Matrix (Fin (n - s)) (Fin (n - s)) K)
    (hM : M = (fromBlocks A B C D).reindex
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs)))
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))))
    (h : (∃ X : Matrix (Fin (n - s)) (Fin s) K, X ≠ 0 ∧ C = X * A ∧ D * X = X * B * X) ∨
      (∃ X : Matrix (Fin (n - s)) (Fin s) K, X ≠ 0 ∧ C = -(D * X) ∧ X * A = -(X * B * X)) ∨
      (∃ Y : Matrix (Fin s) (Fin (n - s)) K, Y ≠ 0 ∧ B = Y * D ∧ A * Y = Y * C * Y) ∨
      (∃ Y : Matrix (Fin s) (Fin (n - s)) K, Y ≠ 0 ∧ B = -(A * Y) ∧ Y * D = -(Y * C * Y))) :
    M.det = 0 := by
  rw [hM, det_reindex_self]
  exact det_fromBlocks_eq_zero_of_riccati_system A B C D h

end SingularityCriterion

section CentrosymmetricCounterexample

variable {K : Type*} [CommRing K] [IsDomain K]

/-- Over an integral domain in which `(2 : K) ≠ 0`, every `2 × 2` centrosymmetric matrix `C₀`
satisfying `C₀ * C₀ = 0` equals `0`. -/
theorem eq_zero_of_isCentrosymmetric_of_mul_self_eq_zero
    (C₀ : Matrix (Fin 2) (Fin 2) K) (h2 : (2 : K) ≠ 0)
    (hcent : C₀.IsCentrosymmetric) (hsq : C₀ * C₀ = 0) :
    C₀ = 0 := by
  have hrev0 : (0 : Fin 2).rev = 1 := by decide
  have hrev1 : (1 : Fin 2).rev = 0 := by decide
  have h11 : C₀ 1 1 = C₀ 0 0 := by
    simpa [hrev0] using (hcent.apply 0 0).symm
  have h10 : C₀ 1 0 = C₀ 0 1 := by
    simpa [hrev0, hrev1] using (hcent.apply 0 1).symm
  have h00_sq := congrFun (congrFun hsq 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, Matrix.zero_apply] at h00_sq
  have h01_sq := congrFun (congrFun hsq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, Matrix.zero_apply] at h01_sq
  have h01_eq : (2 : K) * (C₀ 0 0 * C₀ 0 1) = 0 := by
    calc
      (2 : K) * (C₀ 0 0 * C₀ 0 1) = C₀ 0 0 * C₀ 0 1 + C₀ 0 0 * C₀ 0 1 := two_mul _
      _ = C₀ 0 0 * C₀ 0 1 + C₀ 0 1 * C₀ 0 0 := by rw [mul_comm (C₀ 0 0) (C₀ 0 1)]
      _ = 0 := h01_sq
  have hprod : C₀ 0 0 * C₀ 0 1 = 0 := (mul_eq_zero.mp h01_eq).resolve_left h2
  have h00 : C₀ 0 0 = 0 := by
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact h0
    · have hsq0 : C₀ 0 0 * C₀ 0 0 = 0 := by
        simpa [h1] using h00_sq
      exact mul_self_eq_zero.mp hsq0
  have h01 : C₀ 0 1 = 0 := by
    have hsq1 : C₀ 0 1 * C₀ 0 1 = 0 := by
      simpa [h00] using h00_sq
    exact mul_self_eq_zero.mp hsq1
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · simpa [h10] using h01
  · simpa [h11] using h00

/-- Over an integral domain in which `(2 : K) ≠ 0` (in particular, any field of characteristic
`≠ 2`), the `2 × 2` matrix `M = Matrix.of fun _ j ↦ if j = 0 then 1 else -1` admits the block
decomposition `evenBlockMatrix 1 (-1) 1 (-1)` (and `fromBlocks 1 (-1) 1 (-1)` via
`finSumFinEquiv`) with invertible solution `X = 1` to `C = X * A - D * X + X * B * X` and both
left two-equation subsystems, satisfies `M * M = 0` and `M ≠ 0`, and is not similar to any
centrosymmetric matrix. -/
theorem riccati_not_similar_centrosymmetric_witness (h2 : (2 : K) ≠ 0) :
    let A : Matrix (Fin 1) (Fin 1) K := 1
    let B : Matrix (Fin 1) (Fin 1) K := -1
    let C : Matrix (Fin 1) (Fin 1) K := 1
    let D : Matrix (Fin 1) (Fin 1) K := -1
    let X : Matrix (Fin 1) (Fin 1) K := 1
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
    M = evenBlockMatrix A B C D ∧
      M = (fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv ∧
      IsUnit X ∧
      C = X * A - D * X + X * B * X ∧
      (C = X * A ∧ D * X = X * B * X) ∧
      (C = -(D * X) ∧ X * A = -(X * B * X)) ∧
      M * M = 0 ∧
      M ≠ 0 ∧
      (¬ ∃ C₀ : Matrix (Fin 2) (Fin 2) K, C₀.IsCentrosymmetric ∧ IsConj M C₀) ∧
      (∀ Q C₀ : Matrix (Fin 2) (Fin 2) K, IsUnit Q → C₀.IsCentrosymmetric →
        Q⁻¹ * M * Q ≠ C₀) := by
  intro A B C D X M
  have heven : M = evenBlockMatrix A B C D := by
    have h0 : evenBlockEquiv 1 (Sum.inl 0) = 0 := by decide
    have h1 : evenBlockEquiv 1 (Sum.inr 0) = 1 := by decide
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [M, A, h0] using (evenBlockMatrix_apply_inl_inl A B C D 0 0).symm
    · simpa [M, B, h0, h1] using (evenBlockMatrix_apply_inl_inr A B C D 0 0).symm
    · simpa [M, C, h0, h1] using (evenBlockMatrix_apply_inr_inl A B C D 0 0).symm
    · simpa [M, D, h1] using (evenBlockMatrix_apply_inr_inr A B C D 0 0).symm
  have hblocks : M = (fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv := by
    have hs0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
    have hs1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, A, B, C, D, reindex_apply, hs0, hs1]
  have hunitX : IsUnit X := isUnit_one
  have hric : C = X * A - D * X + X * B * X := by
    simp [A, B, C, D, X]
  have hsys1 : C = X * A ∧ D * X = X * B * X := by
    simp [A, B, C, D, X]
  have hsys2 : C = -(D * X) ∧ X * A = -(X * B * X) := by
    simp [A, B, C, D, X]
  have hM2 : M * M = 0 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    by_cases hj : j = 0 <;> simp [M, h10, hj]
  have hMne : M ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp [M] at h00
  have hnot_conj : ¬ ∃ C₀ : Matrix (Fin 2) (Fin 2) K, C₀.IsCentrosymmetric ∧ IsConj M C₀ := by
    rintro ⟨C₀, hcent, hconj⟩
    have hsq : IsConj (M ^ 2) (C₀ ^ 2) := hconj.pow 2
    rw [pow_two, pow_two, hM2] at hsq
    rcases hsq with ⟨u, hu⟩
    have hC2 : C₀ * C₀ = 0 := by
      have hmul : C₀ * C₀ * (u : Matrix (Fin 2) (Fin 2) K) = 0 := by
        simpa using hu.eq.symm
      simpa [Matrix.mul_assoc] using congrArg (· * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) K)) hmul
    have hC0 : C₀ = 0 := eq_zero_of_isCentrosymmetric_of_mul_self_eq_zero C₀ h2 hcent hC2
    rw [hC0] at hconj
    rcases hconj with ⟨v, hv⟩
    have hM0 : M = 0 := by
      have hmul : (v : Matrix (Fin 2) (Fin 2) K) * M = 0 := by
        simpa using hv.eq
      simpa [← Matrix.mul_assoc] using congrArg ((↑v⁻¹ : Matrix (Fin 2) (Fin 2) K) * ·) hmul
    exact hMne hM0
  have hnot_sim :
      ∀ Q C₀ : Matrix (Fin 2) (Fin 2) K, IsUnit Q → C₀.IsCentrosymmetric →
        Q⁻¹ * M * Q ≠ C₀ := by
    intro Q C₀ hQ hcent hsim
    have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
    let u : (Matrix (Fin 2) (Fin 2) K)ˣ :=
      ⟨Q⁻¹, Q, Matrix.nonsing_inv_mul Q hdet, Matrix.mul_nonsing_inv Q hdet⟩
    have hconj : IsConj M C₀ := by
      refine ⟨u, ?_⟩
      change Q⁻¹ * M = C₀ * Q⁻¹
      calc
        Q⁻¹ * M = Q⁻¹ * M * (Q * Q⁻¹) := by
          rw [Matrix.mul_nonsing_inv Q hdet, Matrix.mul_one]
        _ = Q⁻¹ * M * Q * Q⁻¹ := by
          rw [← Matrix.mul_assoc (Q⁻¹ * M) Q Q⁻¹]
        _ = C₀ * Q⁻¹ := by
          rw [hsim]
    exact hnot_conj ⟨C₀, hcent, hconj⟩
  exact ⟨heven, hblocks, hunitX, hric, hsys1, hsys2, hM2, hMne, hnot_conj, hnot_sim⟩

end CentrosymmetricCounterexample

end Papers.arxiv_2210_04594
