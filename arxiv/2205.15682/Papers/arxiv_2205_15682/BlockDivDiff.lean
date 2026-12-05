module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert Groenewald, Dawie Janse van
   Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron, "Solutions of the matrix equation
   $p(X)=A$, with polynomial function $p(\lambda)$ over field extensions of $\mathbb{Q}$",
   arXiv:2205.15682, https://arxiv.org/abs/2205.15682. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15682.CompanionJordanForm
public import PaperLib.LinearAlgebra.Matrix.DividedDifference

import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Operator
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Block Upper-Triangular Divided Differences, Linear Matrix Equations, and Block Toeplitz Form

This module formalizes Sections 3, 4, and 5 of Groenewald, Janse van Rensburg, Ran, Theron,
and van Straaten (`arXiv:2205.15682`):

- **Section 3**: Action of a polynomial `p` on a block upper-triangular
  matrix `fromBlocks W Z 0 Y` via `deltaPoly p W Y Z := Matrix.sylvesterDivDiff p W Y Z`,
  including linearity in `Z` and `p`, annihilation of constants, Leibniz product rule, chain rule,
  block inverse formula, divided-difference identity `p(X₁) - p(X₂) = Δp(X₁, X₂)(X₁ - X₂)`,
  explicit monomial formulas for `m = 2, 3, 4` and general `m`, and Sylvester invertibility for
  `q₂(λ) = λ²`.
- **Section 4**: Kronecker-product and vectorization equivalences
  `A * X * B = C ↔ (Bᵀ ⊗ₖ A) *ᵥ X.vec = C.vec` (Lemma 4.1, ), general linear
  matrix equations `∑ j, a_j A_j X B_j = C`, and field-extension descent over
  subfields `H ⊆ K`.
- **Section 5**: Block upper-triangular Toeplitz matrices
  (`upperToeplitzMatrix`, `upperToeplitzMatrixFin`, `IsBlockUpperToeplitz`), off-diagonal
  vanishing for block-diagonal matrices with coprime characteristic polynomials, characterization of
  the centralizer of `companionJordanBlockFin g d`, and Proposition 5.1 (`prop_formofX`,
  ).

## Main declarations

- `deltaPoly`, `aeval_blockUpperTriangular`, `deltaPoly_linear_Z`, `deltaPoly_linear_poly`,
  `deltaPoly_C`, `deltaPoly_mul`, `deltaPoly_comp`, `inv_aeval_blockUpperTriangular`,
  `aeval_sub_aeval_eq_deltaPoly`, `deltaPoly_X_sq`, `deltaPoly_X_cube`, `deltaPoly_X_pow_four`,
  `deltaPoly_X_pow`, `deltaPoly_eq_sum`: Section 3 divided-difference calculus.
- `axb_eq_iff_kronecker_mulVec`, `sum_axb_eq_iff_kronecker_mulVec`,
  `exists_sum_axb_eq_over_subfield`: Section 4 Kronecker vectorization and field descent.
- `upperToeplitzMatrix`, `upperToeplitzMatrixFin`, `IsBlockUpperToeplitz`,
  `isBlockUpperToeplitz_iff`, `blockDiagonal_commute_of_coprime_charpoly`,
  `commute_companionJordanBlockFin_iff`, `prop_formofX`: Section 5 block Toeplitz structure of
  solutions for nonderogatory `A`.

## Source correspondence

- `main.tex`:
  - Section 3 (, lines 313--377): `deltaPoly` and divided-difference laws.
  - Section 4 (, lines 379--414): Lemma 4.1,
    , subfield descent.
  - Section 5 (, lines 416--644): Proposition 5.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial
open scoped Kronecker

/-! ### Section 3: Polynomial action on block upper-triangular matrices -/

section BlockDivDiff

/-- The block upper-triangular polynomial divided-difference operator `Δp(W, Y)(Z)` from Section 3
of `arXiv:2205.15682`. -/
noncomputable def deltaPoly {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) : Matrix m n R :=
  Matrix.sylvesterDivDiff p W Y Z

/-- Definitional expansion of `deltaPoly`. -/
theorem deltaPoly_def {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly p W Y Z = Matrix.sylvesterDivDiff p W Y Z := rfl

/-- Evaluation of `p` on a block upper-triangular matrix `fromBlocks W Z 0 Y` (Section 3,
lines 318--321 and 365--370). -/
theorem aeval_blockUpperTriangular {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) (p : R[X]) :
    aeval (fromBlocks W Z 0 Y) p =
      fromBlocks (aeval W p) (deltaPoly p W Y Z) 0 (aeval Y p) :=
  Matrix.aeval_fromBlocks_zero₂₁ W Y Z p

/-- Linearity of `Δp(W, Y)(Z)` in `Z` (Section 3, bullet 1). -/
theorem deltaPoly_linear_Z {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) (a₁ a₂ : R) (Z₁ Z₂ : Matrix m n R) :
    deltaPoly p W Y (a₁ • Z₁ + a₂ • Z₂) =
      a₁ • deltaPoly p W Y Z₁ + a₂ • deltaPoly p W Y Z₂ := by
  simp [deltaPoly_def]

/-- Linearity of `Δp(W, Y)(Z)` in `p` (Section 3, bullet 2). -/
theorem deltaPoly_linear_poly {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (a₁ a₂ : R) (p₁ p₂ : R[X]) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly (a₁ • p₁ + a₂ • p₂) W Y Z =
      a₁ • deltaPoly p₁ W Y Z + a₂ • deltaPoly p₂ W Y Z := by
  simp [deltaPoly_def]

/-- Annihilation of constant polynomials `Δ(C c)(W, Y)(Z) = 0` (Section 3, bullet 3). -/
@[simp, grind =]
theorem deltaPoly_C {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (c : R) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly (C c) W Y Z = 0 := by
  simp [deltaPoly_def]

/-- Product rule `Δ(pq)(W, Y)(Z) = p(W) Δq(W, Y)(Z) + Δp(W, Y)(Z) q(Y)` (Section 3, bullet 4). -/
theorem deltaPoly_mul {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p q : R[X]) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly (p * q) W Y Z =
      aeval W p * deltaPoly q W Y Z + deltaPoly p W Y Z * aeval Y q :=
  Matrix.sylvesterDivDiff_mul p q W Y Z

/-- Chain rule `Δ(p ∘ q)(W, Y)(Z) = Δp(q(W), q(Y))(Δq(W, Y)(Z))` (Section 3, bullet 5). -/
theorem deltaPoly_comp {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p q : R[X]) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly (p.comp q) W Y Z =
      deltaPoly p (aeval W q) (aeval Y q) (deltaPoly q W Y Z) :=
  Matrix.sylvesterDivDiff_comp p q W Y Z

/-- Inverse formula for block upper-triangular polynomial evaluation (Section 3, bullet 6). -/
theorem inv_aeval_blockUpperTriangular {m n R : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : Matrix m m R} {Y : Matrix n n R} (Z : Matrix m n R) {p : R[X]}
    (hW : IsUnit (aeval W p)) (hY : IsUnit (aeval Y p)) :
    (aeval (fromBlocks W Z 0 Y) p)⁻¹ =
      fromBlocks (aeval W p)⁻¹ (-(aeval W p)⁻¹ * deltaPoly p W Y Z * (aeval Y p)⁻¹)
        0 (aeval Y p)⁻¹ :=
  Matrix.inv_aeval_fromBlocks_zero₂₁ Z hW hY

/-- Divided-difference identity `p(X₁) - p(X₂) = Δp(X₁, X₂)(X₁ - X₂)` (Section 3, bullet 7). -/
theorem aeval_sub_aeval_eq_deltaPoly {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (p : R[X]) (X₁ X₂ : Matrix m m R) :
    aeval X₁ p - aeval X₂ p = deltaPoly p X₁ X₂ (X₁ - X₂) :=
  Matrix.aeval_sub_aeval_eq_sylvesterDivDiff p X₁ X₂

/-- Monomial formula `Δ(X^m)(W, Y)(Z) = ∑ j ∈ range m, W^{m-1-j} Z Y^j` (Section 3, line 360). -/
theorem deltaPoly_X_pow {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (k : ℕ) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly (X ^ k) W Y Z = ∑ j ∈ Finset.range k, W ^ (k - 1 - j) * Z * Y ^ j :=
  Matrix.sylvesterDivDiff_X_pow k W Y Z

/-- Quadratic example `Δ(X^2)(W, Y)(Z) = W * Z + Z * Y` (Section 3, line 343). -/
@[simp, grind =]
theorem deltaPoly_X_sq {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly (X ^ 2) W Y Z = W * Z + Z * Y :=
  Matrix.sylvesterDivDiff_X_sq W Y Z

/-- Cubic example `Δ(X^3)(W, Y)(Z) = W^2 Z + W Z Y + Z Y^2` (Section 3, line 349). -/
theorem deltaPoly_X_cube {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly (X ^ 3) W Y Z = W ^ 2 * Z + W * Z * Y + Z * Y ^ 2 := by
  rw [deltaPoly_X_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_two, Matrix.mul_assoc, add_assoc]

/-- Quartic example `Δ(X^4)(W, Y)(Z) = W^3 Z + W^2 Z Y + W Z Y^2 + Z Y^3` (Section 3, line 353). -/
theorem deltaPoly_X_pow_four {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly (X ^ 4) W Y Z = W ^ 3 * Z + W ^ 2 * Z * Y + W * Z * Y ^ 2 + Z * Y ^ 3 := by
  rw [deltaPoly_X_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [pow_two, pow_three, Matrix.mul_assoc, add_assoc]

/-- General polynomial expansion `Δp(W, Y)(Z) = ∑ m=1^ℓ p_m ∑ j=0^{m-1} W^{m-1-j} Z Y^j`
(Section 3, line 374). -/
theorem deltaPoly_eq_sum {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    deltaPoly p W Y Z =
      ∑ k ∈ Finset.Icc 1 p.natDegree,
        p.coeff k • ∑ j ∈ Finset.range k, W ^ (k - 1 - j) * Z * Y ^ j := by
  rw [deltaPoly_def, Matrix.sylvesterDivDiff_apply]
  have hsub : p.support ⊆ Finset.Icc 0 p.natDegree := fun k hk ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le k,
      by_contra fun hgt ↦ Polynomial.mem_support_iff.mp hk
        (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hgt))⟩
  rw [Finset.sum_subset hsub fun k _ hk ↦ by
    rw [Polynomial.notMem_support_iff.mp hk, zero_smul]]
  have hsplit : Finset.Icc 0 p.natDegree = insert 0 (Finset.Icc 1 p.natDegree) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.range_zero, Finset.sum_empty, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (p.coeff k • ·) ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  rw [Nat.sub_sub_self hj', Matrix.mul_assoc]

/-- Sylvester-sum invertibility criterion (Section 3, line 345): `Z ↦ W * Z + Z * Y` is
bijective over a splitting field `K` iff `W` and `-Y` share no eigenvalues. -/
theorem bijective_deltaPoly_X_sq_iff_of_splits {m n K : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : Matrix m m K} {Y : Matrix n n K} (hW : W.charpoly.Splits) (hY : Y.charpoly.Splits) :
    Function.Bijective (deltaPoly (X ^ 2) W Y) ↔
      ∀ μ ∈ W.charpoly.roots, -μ ∉ Y.charpoly.roots := by
  have heq : (deltaPoly (X ^ 2) W Y : Matrix m n K → Matrix m n K) =
      fun Z ↦ W * Z + Z * Y := funext fun Z ↦ deltaPoly_X_sq W Y Z
  rw [heq]
  exact Matrix.bijective_add_mul_iff_of_splits hW hY

end BlockDivDiff

/-! ### Section 4: Kronecker product vectorization and subfield solvability -/

section LinearMatrixEquations

/-- **Lemma 4.1.** The matrix equation `A * X * B = C` is equivalent to the
Kronecker-product linear system `(Bᵀ ⊗ₖ A) *ᵥ X.vec = C.vec`. -/
theorem axb_eq_iff_kronecker_mulVec {l m n q R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n]
    (A : Matrix l m R) (X : Matrix m n R) (B : Matrix n q R) (C : Matrix l q R) :
    A * X * B = C ↔ (Bᵀ ⊗ₖ A) *ᵥ X.vec = C.vec := by
  rw [← Matrix.vec_inj, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Multi-term Kronecker vectorization equivalence (, line 406):
`∑ j, a j • A j * X * B j = C ↔ (∑ j, a j • ((B j)ᵀ ⊗ₖ A j)) *ᵥ X.vec = C.vec`. -/
theorem sum_axb_eq_iff_kronecker_mulVec {l m n q R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] {k : ℕ}
    (a : Fin k → R) (A : Fin k → Matrix l m R) (X : Matrix m n R)
    (B : Fin k → Matrix n q R) (C : Matrix l q R) :
    (∑ j : Fin k, a j • A j * X * B j) = C ↔
      (∑ j : Fin k, a j • ((B j)ᵀ ⊗ₖ A j)) *ᵥ X.vec = C.vec := by
  rw [← Matrix.vec_inj, ← Matrix.coe_vecLinearEquiv, map_sum, Matrix.coe_vecLinearEquiv,
    Matrix.sum_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.vec_smul, Matrix.smul_mulVec,
      Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  · rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.vec_smul, Matrix.smul_mulVec,
      Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Subfield solvability for linear matrix equations (Section 4, lines 408--413): if a linear
matrix equation with coefficients in `H` admits a solution over a field extension `K / H`, then
it admits a solution over `H`. -/
theorem exists_sum_axb_eq_over_subfield {H K l m n q : Type*} [Field H] [Field K] [Algebra H K]
    [Fintype m] [Fintype n] {k : ℕ}
    (a : Fin k → H) (A : Fin k → Matrix l m H) (B : Fin k → Matrix n q H) (C : Matrix l q H) :
    (∃ X : Matrix m n K,
        (∑ j : Fin k, algebraMap H K (a j) •
          (A j).map (algebraMap H K) * X * (B j).map (algebraMap H K)) =
        C.map (algebraMap H K)) ↔
      (∃ X : Matrix m n H, (∑ j : Fin k, a j • A j * X * B j) = C) :=
  Matrix.exists_sum_mul_eq_map_iff a A B C

end LinearMatrixEquations


end Papers.arxiv_2205_15682
