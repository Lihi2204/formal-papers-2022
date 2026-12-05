module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Fin.Basic
public import Papers.arxiv_2211_06294.ModulatedChain

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Reduced Monodromy Factorization and Progressive Eigenmodes

This module formalizes Section 3.3 and the progressive-mode and simultaneous-eigenvector
foundations of Section 3.4 (lines 361--436) of Nassar, Norris, and Huang (`arXiv:2211.06294v1`)
under standard Lean axioms:

1. **Cyclic shift matrices and progressive covariance**:
   the `N × N` cyclic shift matrix `shiftMatrix N`, its `2N × 2N` block lift `phaseShift N`,
   orthogonality and symplecticity (`phaseShift_mem_symplecticGroup`), progressive modulation
   covariance `IsProgCovariant`, and the covariance laws for mass, stiffness, and chain generator
   matrices.
2. **Reduced monodromy factorization**:
   the reduced monodromy `reducedMonodromy m k τ`, the propagator shift identity, the iterated
   reduced-period formula, and the factorization `chainMonodromy = 𝐒^Z * (𝐒ᵀ * 𝐦)^Z`.
3. **Complexified chain ODEs, progressive wave profiles, and simultaneous eigenvectors**:
   complexified chain ODEs `IsComplexChainSol`, full-monodromy Floquet modes and `2π/T` frequency
   ambiguity, reduced-monodromy progressive eigenstates and profiles, unit-cell commutation
   `IsCellPeriodic`, and existence of simultaneous eigenvectors of `𝐒ᵀ 𝐦` and `(𝐒ᵀ)^Z`.

## Main declarations

* `Papers.arxiv_2211_06294.shiftMatrix`, `Papers.arxiv_2211_06294.phaseShift`,
  `Papers.arxiv_2211_06294.phaseShift_mem_symplecticGroup`.
* `Papers.arxiv_2211_06294.IsProgCovariant`,
  `Papers.arxiv_2211_06294.isProgCovariant_progMod`,
  `Papers.arxiv_2211_06294.chainMatrix_add_of_isProgCovariant`.
* `Papers.arxiv_2211_06294.reducedMonodromy`,
  `Papers.arxiv_2211_06294.shiftedReducedMonodromy`,
  `Papers.arxiv_2211_06294.chainFund_add_of_isProgCovariant`,
  `Papers.arxiv_2211_06294.chainMonodromy_eq_phaseShift_pow_mul`.
* `Papers.arxiv_2211_06294.IsComplexChainSol`,
  `Papers.arxiv_2211_06294.reduced_mode_progressive_profile`,
  `Papers.arxiv_2211_06294.IsCellPeriodic`,
  `Papers.arxiv_2211_06294.exists_simultaneous_eigenvector`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`):

* Section 3.3 (lines 361--396): `shiftMatrix`, `phaseShift`, `IsProgCovariant`,
  `reducedMonodromy`, `chainFund_add_of_isProgCovariant`,
  `chainMonodromy_eq_phaseShift_pow_mul`.
* Section 3.4 (, , ,
  lines 397--436): `IsComplexChainSol`, `floquet_mode_add_period`,
  `planeWave_floquet_multiplier_iff`, `reduced_mode_add_period`,
  `reduced_mode_shift_components`, `reduced_mode_progressive_profile`, `IsCellPeriodic`,
  `phaseShift_transpose_pow_comm_shiftedReducedMonodromy`, `exists_simultaneous_eigenvector`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Complex
open scoped Fin.NatCast Matrix Matrix.Norms.Operator Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

noncomputable section

private theorem exp_add_int_mul_two_pi_I (z : ℂ) (k : ℤ) :
    Complex.exp (z + (k : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z :=
  Complex.exp_periodic.int_mul k z

private theorem exp_int_mul_two_pi_I (k : ℤ) :
    Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  simpa only [zero_add, Complex.exp_zero] using exp_add_int_mul_two_pi_I 0 k

private theorem matrix_map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem matrix_map_ofReal_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℕ) :
    (A ^ r).map Complex.ofReal = (A.map Complex.ofReal) ^ r :=
  Matrix.map_pow A Complex.ofRealHom r

private theorem matrix_map_ofReal_fromBlocks {m n p q : Type*}
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (C : Matrix n p ℝ) (D : Matrix n q ℝ) :
    (Matrix.fromBlocks A B C D).map Complex.ofReal =
      Matrix.fromBlocks (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) :=
  Matrix.fromBlocks_map A B C D Complex.ofReal

private theorem fin_natCast_self (N : ℕ) [NeZero N] : (Nat.cast N : Fin N) = 0 := by
  ext
  simp

private theorem fin_eq_sub_one_iff {N : ℕ} [NeZero N] (i j : Fin N) :
    i = j - 1 ↔ j = i + 1 := by
  rw [eq_sub_iff_add_eq, eq_comm]

private theorem matrix_eq_of_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : ∀ j i, (A *ᵥ Pi.single j 1) i = (B *ᵥ Pi.single j 1) i) :
    A = B := by
  ext i j
  have hji := h j i
  simpa [Matrix.mulVec_single, mul_one] using hji

/-! ### Cyclic Shift Matrices and Progressive Covariance -/

section CyclicShift
variable {N : ℕ}

/-- Cyclic right-shift permutation matrix `S` of size `N × N` sending `u` to `(u (i - 1))_i`. -/
def shiftMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = i - 1 then 1 else 0

theorem shiftMatrix_def (N : ℕ) [NeZero N] :
    shiftMatrix N = Matrix.of fun i j ↦ if j = i - 1 then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem shiftMatrix_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    shiftMatrix N i j = if j = i - 1 then (1 : ℝ) else 0 := by rfl

/-- Action of `shiftMatrix N` on a vector: `(shiftMatrix N *ᵥ u) i = u (i - 1)`. -/
@[simp] theorem shiftMatrix_mulVec_apply [NeZero N] (u : Fin N → ℝ) (i : Fin N) :
    (shiftMatrix N *ᵥ u) i = u (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, shiftMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Action of `(shiftMatrix N)ᵀ` on a vector: `((shiftMatrix N)ᵀ *ᵥ u) i = u (i + 1)`. -/
@[simp] theorem shiftMatrix_transpose_mulVec_apply [NeZero N] (u : Fin N → ℝ) (i : Fin N) :
    ((shiftMatrix N)ᵀ *ᵥ u) i = u (i + 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, shiftMatrix_apply, ite_mul,
    one_mul, zero_mul, fin_eq_sub_one_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Complexified shift matrix action: `((shiftMatrix N).map Complex.ofReal *ᵥ u) i = u (i - 1)`. -/
@[simp] theorem shiftMatrix_map_ofReal_mulVec_apply [NeZero N] (u : Fin N → ℂ) (i : Fin N) :
    ((shiftMatrix N).map Complex.ofReal *ᵥ u) i = u (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, shiftMatrix_apply,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Complexified transpose shift matrix action:
`(((shiftMatrix N)ᵀ).map Complex.ofReal *ᵥ u) i = u (i + 1)`. -/
@[simp] theorem shiftMatrix_transpose_map_ofReal_mulVec_apply [NeZero N] (u : Fin N → ℂ)
    (i : Fin N) :
    (((shiftMatrix N)ᵀ).map Complex.ofReal *ᵥ u) i = u (i + 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, shiftMatrix_apply,
    fin_eq_sub_one_iff, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The compatibility matrix satisfies `compatMatrix N = (shiftMatrix N)ᵀ - 1`. -/
theorem compatMatrix_eq_shiftMatrix_transpose_sub_one (N : ℕ) [NeZero N] :
    compatMatrix N = (shiftMatrix N)ᵀ - 1 := by
  ext i j
  simp only [compatMatrix_apply, Matrix.sub_apply, Matrix.transpose_apply, shiftMatrix_apply,
    Matrix.one_apply, fin_eq_sub_one_iff, @eq_comm _ i j]

/-- Orthogonality: `shiftMatrix N * (shiftMatrix N)ᵀ = 1`. -/
theorem shiftMatrix_mul_transpose (N : ℕ) [NeZero N] :
    shiftMatrix N * (shiftMatrix N)ᵀ = 1 := by
  refine matrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [← Matrix.mulVec_mulVec, shiftMatrix_mulVec_apply, shiftMatrix_transpose_mulVec_apply,
    sub_add_cancel, Matrix.one_mulVec]

/-- Orthogonality: `(shiftMatrix N)ᵀ * shiftMatrix N = 1`. -/
theorem shiftMatrix_transpose_mul (N : ℕ) [NeZero N] :
    (shiftMatrix N)ᵀ * shiftMatrix N = 1 := by
  refine matrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [← Matrix.mulVec_mulVec, shiftMatrix_transpose_mulVec_apply, shiftMatrix_mulVec_apply,
    add_sub_cancel_right, Matrix.one_mulVec]

/-- Commutation of `shiftMatrix N` and `compatMatrix N`. -/
theorem shiftMatrix_mul_compatMatrix (N : ℕ) [NeZero N] :
    shiftMatrix N * compatMatrix N = compatMatrix N * shiftMatrix N := by
  rw [compatMatrix_eq_shiftMatrix_transpose_sub_one, Matrix.mul_sub, Matrix.sub_mul,
    shiftMatrix_mul_transpose, shiftMatrix_transpose_mul, Matrix.mul_one, Matrix.one_mul]

/-- Commutation of `(shiftMatrix N)ᵀ` and `compatMatrix N`. -/
theorem shiftMatrix_transpose_mul_compatMatrix (N : ℕ) [NeZero N] :
    (shiftMatrix N)ᵀ * compatMatrix N = compatMatrix N * (shiftMatrix N)ᵀ := by
  rw [compatMatrix_eq_shiftMatrix_transpose_sub_one, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Power action of `shiftMatrix N`: `(shiftMatrix N ^ r *ᵥ u) i = u (i - Nat.cast r)`. -/
@[simp] theorem shiftMatrix_pow_mulVec_apply [NeZero N] (r : ℕ) (u : Fin N → ℝ) (i : Fin N) :
    (shiftMatrix N ^ r *ᵥ u) i = u (i - (Nat.cast r : Fin N)) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, shiftMatrix_mulVec_apply, ih]
      congr 1; rw [Nat.cast_add, Nat.cast_one]; abel

/-- Power action of `(shiftMatrix N)ᵀ`:
`(((shiftMatrix N)ᵀ ^ r) *ᵥ u) i = u (i + Nat.cast r)`. -/
@[simp] theorem shiftMatrix_transpose_pow_mulVec_apply [NeZero N] (r : ℕ) (u : Fin N → ℝ)
    (i : Fin N) :
    (((shiftMatrix N)ᵀ ^ r) *ᵥ u) i = u (i + (Nat.cast r : Fin N)) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, shiftMatrix_transpose_mulVec_apply, ih]
      congr 1; rw [Nat.cast_add, Nat.cast_one]; abel

/-- Complexified power action of `shiftMatrix N`. -/
theorem shiftMatrix_pow_map_ofReal_mulVec_apply [NeZero N] (r : ℕ) (u : Fin N → ℂ) (i : Fin N) :
    ((shiftMatrix N ^ r).map Complex.ofReal *ᵥ u) i = u (i - (Nat.cast r : Fin N)) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec,
        shiftMatrix_map_ofReal_mulVec_apply, ih]
      congr 1; rw [Nat.cast_add, Nat.cast_one]; abel

/-- Complexified power action of `(shiftMatrix N)ᵀ`. -/
theorem shiftMatrix_transpose_pow_map_ofReal_mulVec_apply [NeZero N] (r : ℕ) (u : Fin N → ℂ)
    (i : Fin N) :
    (((shiftMatrix N)ᵀ ^ r).map Complex.ofReal *ᵥ u) i = u (i + (Nat.cast r : Fin N)) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec,
        shiftMatrix_transpose_map_ofReal_mulVec_apply, ih]
      congr 1; rw [Nat.cast_add, Nat.cast_one]; abel

/-- Periodicity of `shiftMatrix N`: `shiftMatrix N ^ N = 1`. -/
@[simp] theorem shiftMatrix_pow_self (N : ℕ) [NeZero N] : shiftMatrix N ^ N = 1 := by
  refine matrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [shiftMatrix_pow_mulVec_apply, fin_natCast_self, sub_zero, Matrix.one_mulVec]

/-- Periodicity of `(shiftMatrix N)ᵀ`: `(shiftMatrix N)ᵀ ^ N = 1`. -/
@[simp] theorem shiftMatrix_transpose_pow_self (N : ℕ) [NeZero N] :
    (shiftMatrix N)ᵀ ^ N = 1 := by
  refine matrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [shiftMatrix_transpose_pow_mulVec_apply, fin_natCast_self, add_zero, Matrix.one_mulVec]

/-- Casting `Z` into `Fin (Z * c)` equals `unitCellOffset Z c`. -/
@[simp] theorem natCast_eq_unitCellOffset (Z c : ℕ) [NeZero Z] [NeZero c] :
    (Nat.cast Z : Fin (Z * c)) = unitCellOffset Z c := by
  ext
  simp [val_unitCellOffset]

/-- Unit-cell shift via `(shiftMatrix (Z * c))ᵀ ^ Z`. -/
theorem shiftMatrix_transpose_pow_unitCell_mulVec_apply (Z c : ℕ) [NeZero Z] [NeZero c]
    (u : Fin (Z * c) → ℝ) (n : Fin (Z * c)) :
    (((shiftMatrix (Z * c))ᵀ ^ Z) *ᵥ u) n = u (n + unitCellOffset Z c) := by
  rw [shiftMatrix_transpose_pow_mulVec_apply, natCast_eq_unitCellOffset]

/-- Inverse unit-cell shift via `shiftMatrix (Z * c) ^ Z`. -/
theorem shiftMatrix_pow_unitCell_mulVec_apply (Z c : ℕ) [NeZero Z] [NeZero c]
    (u : Fin (Z * c) → ℝ) (n : Fin (Z * c)) :
    (shiftMatrix (Z * c) ^ Z *ᵥ u) (n + unitCellOffset Z c) = u n := by
  rw [shiftMatrix_pow_mulVec_apply, natCast_eq_unitCellOffset, add_sub_cancel_right]

/-- Block phase-space shift matrix `𝐒 = diag(S, S)` of size `2N × 2N`. -/
def phaseShift (N : ℕ) [NeZero N] : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (shiftMatrix N) 0 0 (shiftMatrix N)

theorem phaseShift_def (N : ℕ) [NeZero N] :
    phaseShift N = Matrix.fromBlocks (shiftMatrix N) 0 0 (shiftMatrix N) := by rfl

@[simp, grind =] theorem phaseShift_apply (N : ℕ) [NeZero N] (i j : Fin N ⊕ Fin N) :
    phaseShift N i j = Matrix.fromBlocks (shiftMatrix N) 0 0 (shiftMatrix N) i j := by rfl

@[simp] theorem phaseShift_toBlocks₁₁ (N : ℕ) [NeZero N] :
    (phaseShift N).toBlocks₁₁ = shiftMatrix N := by
  rw [phaseShift_def, Matrix.toBlocks_fromBlocks₁₁]

@[simp] theorem phaseShift_toBlocks₁₂ (N : ℕ) [NeZero N] : (phaseShift N).toBlocks₁₂ = 0 := by
  rw [phaseShift_def, Matrix.toBlocks_fromBlocks₁₂]

@[simp] theorem phaseShift_toBlocks₂₁ (N : ℕ) [NeZero N] : (phaseShift N).toBlocks₂₁ = 0 := by
  rw [phaseShift_def, Matrix.toBlocks_fromBlocks₂₁]

@[simp] theorem phaseShift_toBlocks₂₂ (N : ℕ) [NeZero N] :
    (phaseShift N).toBlocks₂₂ = shiftMatrix N := by
  rw [phaseShift_def, Matrix.toBlocks_fromBlocks₂₂]

/-- Orthogonality of `phaseShift N`: `phaseShift N * (phaseShift N)ᵀ = 1`. -/
theorem phaseShift_mul_transpose (N : ℕ) [NeZero N] :
    phaseShift N * (phaseShift N)ᵀ = 1 := by
  rw [phaseShift_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, shiftMatrix_mul_transpose]
  simp [Matrix.fromBlocks_one]

/-- Orthogonality of `phaseShift N`: `(phaseShift N)ᵀ * phaseShift N = 1`. -/
theorem phaseShift_transpose_mul (N : ℕ) [NeZero N] :
    (phaseShift N)ᵀ * phaseShift N = 1 := by
  rw [phaseShift_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, shiftMatrix_transpose_mul]
  simp [Matrix.fromBlocks_one]

/-- Block power formula for `phaseShift N`. -/
theorem phaseShift_pow_eq_fromBlocks (N : ℕ) [NeZero N] (r : ℕ) :
    phaseShift N ^ r = Matrix.fromBlocks (shiftMatrix N ^ r) 0 0 (shiftMatrix N ^ r) := by
  induction r with
  | zero => simp [Matrix.fromBlocks_one]
  | succ r ih =>
      rw [pow_succ', ih, phaseShift_def, Matrix.fromBlocks_multiply]
      simp [pow_succ']

/-- Block power formula for `(phaseShift N)ᵀ`. -/
theorem phaseShift_transpose_pow_eq_fromBlocks (N : ℕ) [NeZero N] (r : ℕ) :
    (phaseShift N)ᵀ ^ r = Matrix.fromBlocks ((shiftMatrix N)ᵀ ^ r) 0 0 ((shiftMatrix N)ᵀ ^ r) := by
  induction r with
  | zero => simp [Matrix.fromBlocks_one]
  | succ r ih =>
      rw [pow_succ', ih, phaseShift_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply]
      simp [pow_succ']

/-- Periodicity of `phaseShift N`: `phaseShift N ^ N = 1`. -/
@[simp] theorem phaseShift_pow_self (N : ℕ) [NeZero N] : phaseShift N ^ N = 1 := by
  rw [phaseShift_pow_eq_fromBlocks, shiftMatrix_pow_self, Matrix.fromBlocks_one]

/-- Periodicity of `(phaseShift N)ᵀ`: `(phaseShift N)ᵀ ^ N = 1`. -/
@[simp] theorem phaseShift_transpose_pow_self (N : ℕ) [NeZero N] :
    (phaseShift N)ᵀ ^ N = 1 := by
  rw [phaseShift_transpose_pow_eq_fromBlocks, shiftMatrix_transpose_pow_self, Matrix.fromBlocks_one]

/-- `phaseShift N` has determinant `1`. -/
@[simp] theorem det_phaseShift (N : ℕ) [NeZero N] : (phaseShift N).det = 1 := by
  calc (phaseShift N).det = (shiftMatrix N).det * (shiftMatrix N).det := by
          rw [phaseShift_def, Matrix.det_fromBlocks_zero₂₁]
    _ = (shiftMatrix N * (shiftMatrix N)ᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
    _ = 1 := by rw [shiftMatrix_mul_transpose, Matrix.det_one]

/-- `phaseShift N` belongs to the real symplectic group. -/
theorem phaseShift_mem_symplecticGroup (N : ℕ) [NeZero N] :
    phaseShift N ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  rw [SymplecticGroup.mem_iff']
  rw [phaseShift_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.J,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, shiftMatrix_transpose_mul, neg_zero]

end CyclicShift

/-! ### Progressive Covariance and Reduced Monodromy Factorization -/

section ReducedMonodromy
variable {N : ℕ}

/-- Progressive space-time covariance of a chain profile `a : ℝ → Fin N → ℝ` with reduced period
`τ`: advancing time by `τ` shifts the spatial index by `-1` modulo `N`. -/
def IsProgCovariant [NeZero N] (a : ℝ → Fin N → ℝ) (τ : ℝ) : Prop :=
  ∀ t n, a (t + τ) n = a t (n - 1)

theorem isProgCovariant_def [NeZero N] (a : ℝ → Fin N → ℝ) (τ : ℝ) :
    IsProgCovariant a τ = ∀ t n, a (t + τ) n = a t (n - 1) := by rfl

@[simp, grind =] theorem isProgCovariant_iff [NeZero N] (a : ℝ → Fin N → ℝ) (τ : ℝ) :
    IsProgCovariant a τ ↔ ∀ t n, a (t + τ) n = a t (n - 1) := by rfl

/-- Iterated shift identity for progressively covariant profiles. -/
theorem IsProgCovariant.add_natCast_mul [NeZero N] {a : ℝ → Fin N → ℝ} {τ : ℝ}
    (ha : IsProgCovariant a τ) (r : ℕ) (t : ℝ) (n : Fin N) :
    a (t + (r : ℝ) * τ) n = a t (n - (Nat.cast r : Fin N)) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, ha, ih]
      congr 1; rw [Nat.cast_add, Nat.cast_one]; abel

/-- Any progressively covariant profile is `(N * τ)`-periodic in time. -/
theorem IsProgCovariant.periodic_natCast_mul [NeZero N] {a : ℝ → Fin N → ℝ} {τ : ℝ}
    (ha : IsProgCovariant a τ) : Function.Periodic a ((N : ℝ) * τ) := fun t ↦ by
  ext n
  rw [ha.add_natCast_mul N t n, fin_natCast_self, sub_zero]

/-- `progMod` is progressively covariant with reduced period `2π / (ν * Z)` when `ν ≠ 0`. -/
theorem isProgCovariant_progMod {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) [NeZero Z] [NeZero c]
    {ν : ℝ} (hν : ν ≠ 0) :
    IsProgCovariant (progMod (c := c) a₀ δa Z ν) (2 * Real.pi / (ν * Z)) := fun t n ↦
  progMod_shift a₀ δa Z hν t n

/-- Mass matrix covariance under `IsProgCovariant`. -/
theorem massMatrix_add_of_isProgCovariant [NeZero N] {m : ℝ → Fin N → ℝ} {τ : ℝ}
    (hm : IsProgCovariant m τ) (t : ℝ) :
    massMatrix (m (t + τ)) = shiftMatrix N * massMatrix (m t) * (shiftMatrix N)ᵀ := by
  refine matrix_eq_of_mulVec_single fun j i ↦ ?_
  simp only [← Matrix.mulVec_mulVec, shiftMatrix_mulVec_apply, massMatrix_def,
    Matrix.mulVec_diagonal, shiftMatrix_transpose_mulVec_apply, sub_add_cancel, hm t i]

/-- Inverse mass matrix covariance under `IsProgCovariant`. -/
theorem massMatrix_inv_add_of_isProgCovariant [NeZero N] {m : ℝ → Fin N → ℝ} {τ : ℝ}
    (hm : IsProgCovariant m τ) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    (massMatrix (m (t + τ)))⁻¹ = shiftMatrix N * (massMatrix (m t))⁻¹ * (shiftMatrix N)ᵀ := by
  have hm_inv : IsProgCovariant (fun s n ↦ (m s n)⁻¹) τ := fun s n ↦ by dsimp only; rw [hm s n]
  rw [massMatrix_inv_eq_diagonal (hm0 (t + τ)), massMatrix_inv_eq_diagonal (hm0 t)]
  simpa only [massMatrix_def] using massMatrix_add_of_isProgCovariant hm_inv t

/-- Diagonal constitutive matrix covariance under `IsProgCovariant`. -/
private theorem diagonal_add_of_isProgCovariant [NeZero N] {k : ℝ → Fin N → ℝ} {τ : ℝ}
    (hk : IsProgCovariant k τ) (t : ℝ) :
    Matrix.diagonal (k (t + τ)) =
      shiftMatrix N * Matrix.diagonal (k t) * (shiftMatrix N)ᵀ := by
  simpa [massMatrix_def] using massMatrix_add_of_isProgCovariant hk t

/-- Stiffness matrix covariance under `IsProgCovariant`. -/
theorem stiffMatrix_add_of_isProgCovariant [NeZero N] {k : ℝ → Fin N → ℝ} {τ : ℝ}
    (hk : IsProgCovariant k τ) (t : ℝ) :
    stiffMatrix (k (t + τ)) = shiftMatrix N * stiffMatrix (k t) * (shiftMatrix N)ᵀ := by
  rw [stiffMatrix_def, diagonal_add_of_isProgCovariant hk t, stiffMatrix_def]
  have h1 : (compatMatrix N)ᵀ * shiftMatrix N = shiftMatrix N * (compatMatrix N)ᵀ := by
    have h := congrArg Matrix.transpose (shiftMatrix_transpose_mul_compatMatrix N)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  calc (compatMatrix N)ᵀ * (shiftMatrix N * Matrix.diagonal (k t) * (shiftMatrix N)ᵀ) *
        compatMatrix N
      = ((compatMatrix N)ᵀ * shiftMatrix N) * Matrix.diagonal (k t) *
          ((shiftMatrix N)ᵀ * compatMatrix N) := by simp only [Matrix.mul_assoc]
    _ = (shiftMatrix N * (compatMatrix N)ᵀ) * Matrix.diagonal (k t) *
          (compatMatrix N * (shiftMatrix N)ᵀ) := by
          rw [h1, shiftMatrix_transpose_mul_compatMatrix]
    _ = shiftMatrix N * ((compatMatrix N)ᵀ * Matrix.diagonal (k t) * compatMatrix N) *
          (shiftMatrix N)ᵀ := by simp only [Matrix.mul_assoc]

/-- Chain generator matrix covariance under `IsProgCovariant`. -/
theorem chainMatrix_add_of_isProgCovariant [NeZero N] {m k : ℝ → Fin N → ℝ} {τ : ℝ}
    (hm : IsProgCovariant m τ) (hk : IsProgCovariant k τ) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    chainMatrix (m (t + τ)) (k (t + τ)) =
      phaseShift N * chainMatrix (m t) (k t) * (phaseShift N)ᵀ := by
  rw [chainMatrix_eq_fromBlocks, chainMatrix_eq_fromBlocks, phaseShift_def,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    neg_zero, massMatrix_inv_add_of_isProgCovariant hm hm0 t,
    stiffMatrix_add_of_isProgCovariant hk t]

/-- Reduced monodromy matrix `𝐦 = Φ(τ)` over the reduced period `τ`. -/
noncomputable def reducedMonodromy [NeZero N] (m k : ℝ → Fin N → ℝ) (τ : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  chainFund m k τ

theorem reducedMonodromy_def [NeZero N] (m k : ℝ → Fin N → ℝ) (τ : ℝ) :
    reducedMonodromy m k τ = chainFund m k τ := by rfl

@[simp, grind =] theorem reducedMonodromy_apply [NeZero N] (m k : ℝ → Fin N → ℝ) (τ : ℝ)
    (i j : Fin N ⊕ Fin N) :
    reducedMonodromy m k τ i j = chainFund m k τ i j := by rfl

/-- Shifted reduced monodromy matrix `𝐒ᵀ * 𝐦`. -/
noncomputable def shiftedReducedMonodromy [NeZero N] (m k : ℝ → Fin N → ℝ) (τ : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  (phaseShift N)ᵀ * reducedMonodromy m k τ

theorem shiftedReducedMonodromy_def [NeZero N] (m k : ℝ → Fin N → ℝ) (τ : ℝ) :
    shiftedReducedMonodromy m k τ = (phaseShift N)ᵀ * reducedMonodromy m k τ := by rfl

@[simp, grind =] theorem shiftedReducedMonodromy_apply [NeZero N] (m k : ℝ → Fin N → ℝ) (τ : ℝ)
    (i j : Fin N ⊕ Fin N) :
    shiftedReducedMonodromy m k τ i j =
      ((phaseShift N)ᵀ * reducedMonodromy m k τ) i j := by rfl

/-- The reduced monodromy matrix belongs to the real symplectic group. -/
theorem reducedMonodromy_mem_symplecticGroup [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (τ : ℝ) :
    reducedMonodromy m k τ ∈ Matrix.symplecticGroup (Fin N) ℝ :=
  chainFund_mem_symplecticGroup hm hk hm0 τ

/-- The reduced monodromy matrix has determinant `1`. -/
@[simp] theorem det_reducedMonodromy [NeZero N] {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (τ : ℝ) :
    (reducedMonodromy m k τ).det = 1 :=
  det_chainFund hm hk hm0 τ

/-- The shifted reduced monodromy matrix has determinant `1`. -/
@[simp] theorem det_shiftedReducedMonodromy [NeZero N] {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (τ : ℝ) :
    (shiftedReducedMonodromy m k τ).det = 1 := by
  rw [shiftedReducedMonodromy_def, Matrix.det_mul, Matrix.det_transpose, det_phaseShift,
    det_reducedMonodromy hm hk hm0 τ, one_mul]

/-- **Propagator shift law**: under progressive covariance,
`Φ(t + τ) = 𝐒 * Φ(t) * 𝐒ᵀ * 𝐦` for all `t : ℝ`. -/
theorem chainFund_add_of_isProgCovariant [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ}
    (hmc : IsProgCovariant m τ) (hkc : IsProgCovariant k τ) (t : ℝ) :
    chainFund m k (t + τ) =
      phaseShift N * chainFund m k t * (phaseShift N)ᵀ * reducedMonodromy m k τ := by
  let p : ℝ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    fun s ↦ chainMatrix (m (s + τ)) (k (s + τ))
  have hp : Continuous p :=
    (continuous_chainMatrix hm hk hm0).comp (continuous_id.add continuous_const)
  let f₁ : ℝ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fun s ↦ chainFund m k (s + τ)
  let f₂ : ℝ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    fun s ↦ phaseShift N * chainFund m k s * (phaseShift N)ᵀ * reducedMonodromy m k τ
  have hf₁ : ∀ s, HasDerivAt f₁ (p s * f₁ s) s := fun s ↦
    (hasDerivAt_chainFund hm hk hm0 (s + τ)).comp_add_const s τ
  have hf₂ : ∀ s, HasDerivAt f₂ (p s * f₂ s) s := fun s ↦ by
    have h0 := (((hasDerivAt_chainFund hm hk hm0 s).const_mul (phaseShift N)).mul_const
      ((phaseShift N)ᵀ)).mul_const (reducedMonodromy m k τ)
    refine h0.congr_deriv ?_
    calc phaseShift N * (chainMatrix (m s) (k s) * chainFund m k s) * (phaseShift N)ᵀ *
          reducedMonodromy m k τ
        = (phaseShift N * chainMatrix (m s) (k s) * 1) * chainFund m k s * (phaseShift N)ᵀ *
            reducedMonodromy m k τ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (phaseShift N * chainMatrix (m s) (k s) * ((phaseShift N)ᵀ * phaseShift N)) *
            chainFund m k s * (phaseShift N)ᵀ * reducedMonodromy m k τ := by
            rw [phaseShift_transpose_mul]
      _ = (phaseShift N * chainMatrix (m s) (k s) * (phaseShift N)ᵀ) *
            (phaseShift N * chainFund m k s * (phaseShift N)ᵀ * reducedMonodromy m k τ) := by
            simp only [Matrix.mul_assoc]
      _ = p s * f₂ s := by
            dsimp only [p, f₂]
            rw [← chainMatrix_add_of_isProgCovariant hmc hkc hm0 s]
  have h1 := TauCeti.eq_dysonSeriesLeft_mul hp hf₁ t
  have h2 := TauCeti.eq_dysonSeriesLeft_mul hp hf₂ t
  have hf0 : f₁ 0 = f₂ 0 := by
    simp [f₁, f₂, reducedMonodromy_def, chainFund_zero, phaseShift_mul_transpose]
  rw [hf0] at h1
  exact h1.trans h2.symm

/-- Iterated reduced-period formula: `Φ(r * τ) = 𝐒^r * (𝐒ᵀ * 𝐦)^r`. -/
theorem chainFund_natCast_mul_of_isProgCovariant [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ}
    (hmc : IsProgCovariant m τ) (hkc : IsProgCovariant k τ) (r : ℕ) :
    chainFund m k ((r : ℝ) * τ) = phaseShift N ^ r * shiftedReducedMonodromy m k τ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        chainFund_add_of_isProgCovariant hm hk hm0 hmc hkc, ih, pow_succ' (phaseShift N),
        pow_succ (shiftedReducedMonodromy m k τ), shiftedReducedMonodromy_def]
      simp only [Matrix.mul_assoc]

/-- **Reduced monodromy factorization**: for a chain of `Z * c` nodes,
`chainMonodromy m k (Z * τ) = 𝐒^Z * (𝐒ᵀ * 𝐦)^Z`. -/
theorem chainMonodromy_eq_phaseShift_pow_mul (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ} (hmc : IsProgCovariant m τ)
    (hkc : IsProgCovariant k τ) :
    chainMonodromy m k ((Z : ℝ) * τ) =
      phaseShift (Z * c) ^ Z * shiftedReducedMonodromy m k τ ^ Z := by
  rw [chainMonodromy_def]
  exact chainFund_natCast_mul_of_isProgCovariant hm hk hm0 hmc hkc Z

/-- Specialization of the reduced monodromy factorization to progressive sinusoidal modulations
`progMod` with full period `2π / ν` and reduced period `2π / (ν * Z)`. -/
theorem chainMonodromy_progMod_eq_phaseShift_pow_mul (Z c : ℕ) [NeZero Z] [NeZero c]
    (m₀ δm k₀ δk : ℝ) (hm0 : |δm| < m₀) {ν : ℝ} (hν : ν ≠ 0) :
    chainMonodromy (progMod (c := c) m₀ δm Z ν) (progMod (c := c) k₀ δk Z ν)
        (2 * Real.pi / ν) =
      phaseShift (Z * c) ^ Z *
        shiftedReducedMonodromy (progMod (c := c) m₀ δm Z ν) (progMod (c := c) k₀ δk Z ν)
          (2 * Real.pi / (ν * Z)) ^ Z := by
  have hZ : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Z)
  have hT : (Z : ℝ) * (2 * Real.pi / (ν * (Z : ℝ))) = 2 * Real.pi / ν := by
    field_simp [hν, hZ]
  rw [← hT]
  exact chainMonodromy_eq_phaseShift_pow_mul Z c (continuous_progMod m₀ δm Z ν)
    (continuous_progMod k₀ δk Z ν) (fun t n ↦ (progMod_pos hm0 Z ν t n).ne')
    (isProgCovariant_progMod m₀ δm Z hν) (isProgCovariant_progMod k₀ δk Z hν)

end ReducedMonodromy

/-! ### Complexified Chain ODEs and Floquet Eigenmodes -/

section FloquetModes
variable {N : ℕ}

/-- Complex phase-space state vector `φ(t) = [u(t); p(t)]` in `Fin N ⊕ Fin N → ℂ`. -/
def complexChainStateVec (u p : ℝ → Fin N → ℂ) (t : ℝ) : Fin N ⊕ Fin N → ℂ :=
  Sum.elim (u t) (p t)

theorem complexChainStateVec_def (u p : ℝ → Fin N → ℂ) :
    complexChainStateVec u p = fun t ↦ Sum.elim (u t) (p t) := by rfl

@[simp, grind =] theorem complexChainStateVec_apply (u p : ℝ → Fin N → ℂ) (t : ℝ) :
    complexChainStateVec u p t = Sum.elim (u t) (p t) := by rfl

/-- Complexified nodal spring-mass ODE system. -/
def IsComplexChainSol [NeZero N] (m k : ℝ → Fin N → ℝ) (u p : ℝ → Fin N → ℂ) : Prop :=
  ∀ t i,
    HasDerivAt (fun s ↦ u s i) (p t i / (m t i : ℂ)) t ∧
    HasDerivAt (fun s ↦ p s i)
      ((k t i : ℂ) * (u t (i + 1) - u t i) - (k t (i - 1) : ℂ) * (u t i - u t (i - 1))) t

theorem isComplexChainSol_def [NeZero N] (m k : ℝ → Fin N → ℝ) (u p : ℝ → Fin N → ℂ) :
    IsComplexChainSol m k u p =
      ∀ t i,
        HasDerivAt (fun s ↦ u s i) (p t i / (m t i : ℂ)) t ∧
        HasDerivAt (fun s ↦ p s i)
          ((k t i : ℂ) * (u t (i + 1) - u t i) - (k t (i - 1) : ℂ) * (u t i - u t (i - 1))) t := by
  rfl

@[simp, grind =] theorem isComplexChainSol_iff [NeZero N] (m k : ℝ → Fin N → ℝ)
    (u p : ℝ → Fin N → ℂ) :
    IsComplexChainSol m k u p ↔
      ∀ t i,
        HasDerivAt (fun s ↦ u s i) (p t i / (m t i : ℂ)) t ∧
        HasDerivAt (fun s ↦ p s i)
          ((k t i : ℂ) * (u t (i + 1) - u t i) - (k t (i - 1) : ℂ) * (u t i - u t (i - 1))) t := by
  rfl

private theorem isComplexChainSol_iff_re_im [NeZero N] (m k : ℝ → Fin N → ℝ)
    (u p : ℝ → Fin N → ℂ) :
    IsComplexChainSol m k u p ↔
      IsChainSol m k (fun t i ↦ (u t i).re) (fun t i ↦ (p t i).re) ∧
      IsChainSol m k (fun t i ↦ (u t i).im) (fun t i ↦ (p t i).im) := by
  have hd_iff (f : ℝ → ℂ) (v : ℂ) (t : ℝ) :
      HasDerivAt f v t ↔
        HasDerivAt (fun s ↦ (f s).re) v.re t ∧ HasDerivAt (fun s ↦ (f s).im) v.im t := by
    constructor
    · intro h
      exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h,
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h⟩
    · rintro ⟨hre, him⟩
      have h : HasDerivAt (fun s ↦ ((f s).re : ℂ) + ((f s).im : ℂ) * Complex.I)
          ((v.re : ℂ) + (v.im : ℂ) * Complex.I) t :=
        hre.ofReal_comp.add (him.ofReal_comp.mul_const Complex.I)
      simpa only [Complex.re_add_im] using h
  simp only [isComplexChainSol_iff, isChainSol_iff, hd_iff, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨fun h ↦ ⟨fun t i ↦ ⟨(h t i).1.1, (h t i).2.1⟩, fun t i ↦ ⟨(h t i).1.2, (h t i).2.2⟩⟩,
    fun ⟨h1, h2⟩ t i ↦ ⟨⟨(h1 t i).1, (h2 t i).1⟩, ⟨(h1 t i).2, (h2 t i).2⟩⟩⟩

/-- Complexified propagator formula: every complex chain solution is propagated by
`(chainFund m k t).map Complex.ofReal`. -/
theorem complexChainStateVec_eq_chainFund_mulVec [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0)
    {u p : ℝ → Fin N → ℂ} (hsol : IsComplexChainSol m k u p) (t : ℝ) :
    complexChainStateVec u p t =
      (chainFund m k t).map Complex.ofReal *ᵥ complexChainStateVec u p 0 := by
  obtain ⟨hre, him⟩ := (isComplexChainSol_iff_re_im m k u p).1 hsol
  have h1 := chainStateVec_eq_chainFund_mulVec hm hk hm0 hre t
  have h2 := chainStateVec_eq_chainFund_mulVec hm hk hm0 him t
  have hv_re : chainStateVec (fun t i ↦ (u t i).re) (fun t i ↦ (p t i).re) 0 =
      fun j ↦ (complexChainStateVec u p 0 j).re := by
    ext j; rcases j with i | i <;> simp
  have hv_im : chainStateVec (fun t i ↦ (u t i).im) (fun t i ↦ (p t i).im) 0 =
      fun j ↦ (complexChainStateVec u p 0 j).im := by
    ext j; rcases j with i | i <;> simp
  ext x
  have h1x := congrFun h1 x
  have h2x := congrFun h2 x
  rw [hv_re] at h1x
  rw [hv_im] at h2x
  have hmul : ∀ (A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (v : Fin N ⊕ Fin N → ℂ),
      (A.map Complex.ofReal *ᵥ v) x =
        ((A *ᵥ fun j ↦ (v j).re) x : ℂ) +
          Complex.I * ((A *ᵥ fun j ↦ (v j).im) x : ℂ) := fun A v ↦ by
    apply Complex.ext
    · simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
    · simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
  rw [hmul]
  rcases x with i | i
  · simp only [complexChainStateVec_apply, chainStateVec_apply, Sum.elim_inl] at h1x h2x ⊢
    apply Complex.ext
    · simp [h1x]
    · simp [h2x]
  · simp only [complexChainStateVec_apply, chainStateVec_apply, Sum.elim_inr] at h1x h2x ⊢
    apply Complex.ext
    · simp [h1x]
    · simp [h2x]

/-- Every initial vector `φ₀ : Fin N ⊕ Fin N → ℂ` generates a global solution of the complexified
chain ODEs via `(chainFund m k t).map Complex.ofReal *ᵥ φ₀`. -/
theorem isComplexChainSol_chainFund_mulVec [NeZero N] {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (φ₀ : Fin N ⊕ Fin N → ℂ) :
    IsComplexChainSol m k
      (fun t i ↦ ((chainFund m k t).map Complex.ofReal *ᵥ φ₀) (Sum.inl i))
      (fun t i ↦ ((chainFund m k t).map Complex.ofReal *ᵥ φ₀) (Sum.inr i)) := by
  rw [isComplexChainSol_iff_re_im]
  have hre_vec :
      (fun t i ↦ (((chainFund m k t).map Complex.ofReal *ᵥ φ₀) (Sum.inl i)).re) =
        fun t i ↦ (chainFund m k t *ᵥ fun j ↦ (φ₀ j).re) (Sum.inl i) := by
    ext t i; simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  have hre_mom :
      (fun t i ↦ (((chainFund m k t).map Complex.ofReal *ᵥ φ₀) (Sum.inr i)).re) =
        fun t i ↦ (chainFund m k t *ᵥ fun j ↦ (φ₀ j).re) (Sum.inr i) := by
    ext t i; simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  have him_vec :
      (fun t i ↦ (((chainFund m k t).map Complex.ofReal *ᵥ φ₀) (Sum.inl i)).im) =
        fun t i ↦ (chainFund m k t *ᵥ fun j ↦ (φ₀ j).im) (Sum.inl i) := by
    ext t i; simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  have him_mom :
      (fun t i ↦ (((chainFund m k t).map Complex.ofReal *ᵥ φ₀) (Sum.inr i)).im) =
        fun t i ↦ (chainFund m k t *ᵥ fun j ↦ (φ₀ j).im) (Sum.inr i) := by
    ext t i; simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  rw [hre_vec, hre_mom, him_vec, him_mom]
  exact ⟨isChainSol_chainFund_mulVec hm hk hm0 (fun j ↦ (φ₀ j).re),
    isChainSol_chainFund_mulVec hm hk hm0 (fun j ↦ (φ₀ j).im)⟩

/-- Full-monodromy Floquet propagation: if `𝐌_ℂ *ᵥ φ₀ = Λ • φ₀`, then `φ(t) = Φ(t)_ℂ *ᵥ φ₀`
satisfies `φ(t + T) = Λ • φ(t)` for all `t : ℝ`. -/
theorem floquet_mode_add_period [NeZero N] {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {T : ℝ} (hmper : Function.Periodic m T)
    (hkper : Function.Periodic k T) {φ₀ : Fin N ⊕ Fin N → ℂ} {Λ : ℂ}
    (heig : (chainMonodromy m k T).map Complex.ofReal *ᵥ φ₀ = Λ • φ₀) (t : ℝ) :
    (chainFund m k (t + T)).map Complex.ofReal *ᵥ φ₀ =
      Λ • ((chainFund m k t).map Complex.ofReal *ᵥ φ₀) := by
  rw [chainFund_add_of_periodic hm hk hm0 hmper hkper t, matrix_map_ofReal_mul,
    ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]

/-- Plane-wave Floquet multiplier relation (`eq:Lambda`). -/
theorem planeWave_floquet_multiplier_iff (q ω : ℂ) {T : ℝ} (Λ : ℂ) (t : ℝ) (n : ℕ) :
    (Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * (t + T)) =
        Λ * (Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * t))) ↔
      Λ = Complex.exp (-Complex.I * ω * T) := by
  have h1 : Complex.exp (-Complex.I * ω * (t + T)) =
      Complex.exp (-Complex.I * ω * T) * Complex.exp (-Complex.I * ω * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1]
  have hne : Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * t) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  constructor
  · intro h
    have h' : Complex.exp (-Complex.I * ω * T) *
          (Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * t)) =
        Λ * (Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * t)) := by
      simpa only [mul_left_comm, mul_assoc] using h
    exact (mul_right_cancel₀ hne h').symm
  · intro h; rw [h]; ring

/-- Adding integer multiples of `2π / T` to `ω` leaves `exp (-i ω T)` invariant. -/
theorem exp_neg_I_mul_add_two_pi_div (ω : ℂ) {T : ℝ} (hT : T ≠ 0) (j : ℤ) :
    Complex.exp (-Complex.I * (ω + (2 * Real.pi / T : ℝ) * (j : ℂ)) * T) =
      Complex.exp (-Complex.I * ω * T) := by
  have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
  have harg : -Complex.I * (ω + (2 * Real.pi / T : ℝ) * (j : ℂ)) * (T : ℂ) =
      (-Complex.I * ω * (T : ℂ)) + ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hT_c]; ring
  rw [harg, exp_add_int_mul_two_pi_I]

/-- Reduced-monodromy eigenmode shift: if `(𝐒ᵀ 𝐦)_ℂ *ᵥ φ₀ = μ • φ₀`, then `φ(t) = Φ(t)_ℂ *ᵥ φ₀`
satisfies `φ(t + τ) = μ • (𝐒_ℂ *ᵥ φ(t))`. -/
theorem reduced_mode_add_period [NeZero N] {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ} (hmc : IsProgCovariant m τ)
    (hkc : IsProgCovariant k τ) {φ₀ : Fin N ⊕ Fin N → ℂ} {μ : ℂ}
    (heig : (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ₀ = μ • φ₀) (t : ℝ) :
    (chainFund m k (t + τ)).map Complex.ofReal *ᵥ φ₀ =
      μ • ((phaseShift N).map Complex.ofReal *ᵥ ((chainFund m k t).map Complex.ofReal *ᵥ φ₀)) := by
  rw [chainFund_add_of_isProgCovariant hm hk hm0 hmc hkc t, Matrix.mul_assoc, Matrix.mul_assoc]
  change (phaseShift N * (chainFund m k t * shiftedReducedMonodromy m k τ)).map Complex.ofReal *ᵥ
    φ₀ = _
  rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    heig, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Component form of reduced-monodromy eigenmode propagation (`eq:eigenstates`):
`u (t + τ) n = μ * u t (n - 1)` and `p (t + τ) n = μ * p t (n - 1)`. -/
theorem reduced_mode_shift_components [NeZero N] {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ} (hmc : IsProgCovariant m τ)
    (hkc : IsProgCovariant k τ) {φ₀ : Fin N ⊕ Fin N → ℂ} {μ : ℂ}
    (heig : (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ₀ = μ • φ₀)
    (t : ℝ) (n : Fin N) :
    let u := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inl i)
    let p := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inr i)
    u (t + τ) n = μ * u t (n - 1) ∧ p (t + τ) n = μ * p t (n - 1) := by
  intro u p
  have h := reduced_mode_add_period hm hk hm0 hmc hkc heig t
  have hblk : (phaseShift N).map Complex.ofReal =
      Matrix.fromBlocks ((shiftMatrix N).map Complex.ofReal) 0 0
        ((shiftMatrix N).map Complex.ofReal) := by
    rw [phaseShift_def, matrix_map_ofReal_fromBlocks]
    simp
  have hl := congrFun h (Sum.inl n)
  have hr := congrFun h (Sum.inr n)
  rw [hblk] at hl hr
  change u (t + τ) n = _ at hl
  change p (t + τ) n = _ at hr
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    Matrix.zero_mulVec, add_zero, zero_add, shiftMatrix_map_ofReal_mulVec_apply] at hl hr
  exact ⟨hl, hr⟩

/-- General `r`-step progressive wave profile for any `r : ℕ`. -/
theorem progressive_profile_nat_step [NeZero N] {u : ℝ → Fin N → ℂ} {τ : ℝ} {μ : ℂ}
    (hstep : ∀ t n, u (t + τ) n = μ * u t (n - 1)) (r : ℕ) (t : ℝ) (n : Fin N) :
    u t n = μ ^ r * u (t - (r : ℝ) * τ) (n - (Nat.cast r : Fin N)) := by
  induction r generalizing t n with
  | zero => simp
  | succ r ih =>
      have h1 : u t n = μ * u (t - τ) (n - 1) := by
        simpa only [sub_add_cancel] using hstep (t - τ) n
      rw [h1, ih (t - τ) (n - 1), ← mul_assoc, ← pow_succ']
      congr 2
      · rw [Nat.cast_add, Nat.cast_one]; ring
      · rw [Nat.cast_add, Nat.cast_one, sub_sub, add_comm 1 (Nat.cast r : Fin N)]

/-- **Progressive wave profile (`eq:flo`)**: `u t n = μ ^ (n : ℕ) * u (t - (n : ℕ) * τ) 0` and
`p t n = μ ^ (n : ℕ) * p (t - (n : ℕ) * τ) 0`. -/
theorem reduced_mode_progressive_profile [NeZero N] {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ} (hmc : IsProgCovariant m τ)
    (hkc : IsProgCovariant k τ) {φ₀ : Fin N ⊕ Fin N → ℂ} {μ : ℂ}
    (heig : (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ₀ = μ • φ₀)
    (t : ℝ) (n : Fin N) :
    let u := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inl i)
    let p := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inr i)
    u t n = μ ^ (n : ℕ) * u (t - (n : ℕ) * τ) 0 ∧
      p t n = μ ^ (n : ℕ) * p (t - (n : ℕ) * τ) 0 := by
  intro u p
  have hcast : (Nat.cast (n : ℕ) : Fin N) = n := by ext; simp
  have hcomp := reduced_mode_shift_components hm hk hm0 hmc hkc heig
  have hu := progressive_profile_nat_step (u := u) (τ := τ) (μ := μ)
    (fun s i ↦ (hcomp s i).1) (n : ℕ) t n
  have hp := progressive_profile_nat_step (u := p) (τ := τ) (μ := μ)
    (fun s i ↦ (hcomp s i).2) (n : ℕ) t n
  rw [hcast, sub_self] at hu hp
  exact ⟨hu, hp⟩

end FloquetModes

/-! ### Unit-Cell Periodicity and Simultaneous Eigenvectors -/

section UnitCellCommutation

/-- Spatial unit-cell periodicity of a profile `a : ℝ → Fin (Z * c) → ℝ`. -/
def IsCellPeriodic (Z c : ℕ) [NeZero Z] [NeZero c] (a : ℝ → Fin (Z * c) → ℝ) : Prop :=
  ∀ t n, a t (n + unitCellOffset Z c) = a t n

theorem isCellPeriodic_def (Z c : ℕ) [NeZero Z] [NeZero c] (a : ℝ → Fin (Z * c) → ℝ) :
    IsCellPeriodic Z c a = ∀ t n, a t (n + unitCellOffset Z c) = a t n := by rfl

@[simp, grind =] theorem isCellPeriodic_iff (Z c : ℕ) [NeZero Z] [NeZero c]
    (a : ℝ → Fin (Z * c) → ℝ) :
    IsCellPeriodic Z c a ↔ ∀ t n, a t (n + unitCellOffset Z c) = a t n := by rfl

/-- `progMod` is spatially unit-cell periodic. -/
theorem isCellPeriodic_progMod {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) [NeZero Z] [NeZero c] (ν : ℝ) :
    IsCellPeriodic Z c (progMod (c := c) a₀ δa Z ν) := fun t n ↦
  progMod_add_unitCell a₀ δa Z ν t n

private theorem shiftMatrix_transpose_pow_comm_compatMatrix (N : ℕ) [NeZero N] (r : ℕ) :
    (shiftMatrix N)ᵀ ^ r * compatMatrix N = compatMatrix N * (shiftMatrix N)ᵀ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
        shiftMatrix_transpose_mul_compatMatrix, Matrix.mul_assoc]

private theorem shiftMatrix_pow_comm_compatMatrix (N : ℕ) [NeZero N] (r : ℕ) :
    shiftMatrix N ^ r * compatMatrix N = compatMatrix N * shiftMatrix N ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
        shiftMatrix_mul_compatMatrix, Matrix.mul_assoc]

/-- Commutation of `(shiftMatrix (Z * c))ᵀ ^ Z` with `massMatrix (m t)` under `IsCellPeriodic`. -/
theorem shiftMatrix_transpose_pow_comm_massMatrix (Z c : ℕ) [NeZero Z] [NeZero c]
    {m : ℝ → Fin (Z * c) → ℝ} (hm : IsCellPeriodic Z c m) (t : ℝ) :
    (shiftMatrix (Z * c))ᵀ ^ Z * massMatrix (m t) =
      massMatrix (m t) * (shiftMatrix (Z * c))ᵀ ^ Z := by
  refine matrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    shiftMatrix_transpose_pow_unitCell_mulVec_apply, massMatrix_def, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, shiftMatrix_transpose_pow_unitCell_mulVec_apply, hm t i]

/-- Commutation of `(shiftMatrix (Z * c))ᵀ ^ Z` with `(massMatrix (m t))⁻¹`. -/
theorem shiftMatrix_transpose_pow_comm_massMatrix_inv (Z c : ℕ) [NeZero Z] [NeZero c]
    {m : ℝ → Fin (Z * c) → ℝ} (hm : IsCellPeriodic Z c m) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    (shiftMatrix (Z * c))ᵀ ^ Z * (massMatrix (m t))⁻¹ =
      (massMatrix (m t))⁻¹ * (shiftMatrix (Z * c))ᵀ ^ Z := by
  have hm_inv : IsCellPeriodic Z c (fun s n ↦ (m s n)⁻¹) := fun s n ↦ by
    dsimp only; rw [hm s n]
  rw [massMatrix_inv_eq_diagonal (hm0 t)]
  simpa only [massMatrix_def] using shiftMatrix_transpose_pow_comm_massMatrix Z c hm_inv t

/-- Commutation of `(shiftMatrix (Z * c))ᵀ ^ Z` with `stiffMatrix (k t)`. -/
theorem shiftMatrix_transpose_pow_comm_stiffMatrix (Z c : ℕ) [NeZero Z] [NeZero c]
    {k : ℝ → Fin (Z * c) → ℝ} (hk : IsCellPeriodic Z c k) (t : ℝ) :
    (shiftMatrix (Z * c))ᵀ ^ Z * stiffMatrix (k t) =
      stiffMatrix (k t) * (shiftMatrix (Z * c))ᵀ ^ Z := by
  have hA := shiftMatrix_transpose_pow_comm_compatMatrix (Z * c) Z
  have hAt : (shiftMatrix (Z * c))ᵀ ^ Z * (compatMatrix (Z * c))ᵀ =
      (compatMatrix (Z * c))ᵀ * (shiftMatrix (Z * c))ᵀ ^ Z := by
    have ht := congrArg Matrix.transpose (shiftMatrix_pow_comm_compatMatrix (Z * c) Z)
    simpa only [Matrix.transpose_mul, Matrix.transpose_pow] using ht.symm
  have hD : (shiftMatrix (Z * c))ᵀ ^ Z * Matrix.diagonal (k t) =
      Matrix.diagonal (k t) * (shiftMatrix (Z * c))ᵀ ^ Z := by
    simpa only [massMatrix_def] using shiftMatrix_transpose_pow_comm_massMatrix Z c hk t
  rw [stiffMatrix_def]
  calc (shiftMatrix (Z * c))ᵀ ^ Z * ((compatMatrix (Z * c))ᵀ * Matrix.diagonal (k t) *
          compatMatrix (Z * c))
      = ((shiftMatrix (Z * c))ᵀ ^ Z * (compatMatrix (Z * c))ᵀ) * Matrix.diagonal (k t) *
          compatMatrix (Z * c) := by simp only [Matrix.mul_assoc]
    _ = (compatMatrix (Z * c))ᵀ * ((shiftMatrix (Z * c))ᵀ ^ Z * Matrix.diagonal (k t)) *
          compatMatrix (Z * c) := by rw [hAt]; simp only [Matrix.mul_assoc]
    _ = (compatMatrix (Z * c))ᵀ * Matrix.diagonal (k t) *
          ((shiftMatrix (Z * c))ᵀ ^ Z * compatMatrix (Z * c)) := by
          rw [hD]; simp only [Matrix.mul_assoc]
    _ = ((compatMatrix (Z * c))ᵀ * Matrix.diagonal (k t) * compatMatrix (Z * c)) *
          (shiftMatrix (Z * c))ᵀ ^ Z := by rw [hA]; simp only [Matrix.mul_assoc]

/-- Commutation of `(phaseShift (Z * c))ᵀ ^ Z` with `chainMatrix (m t) (k t)`. -/
theorem phaseShift_transpose_pow_comm_chainMatrix (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : IsCellPeriodic Z c m) (hk : IsCellPeriodic Z c k)
    (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    (phaseShift (Z * c))ᵀ ^ Z * chainMatrix (m t) (k t) =
      chainMatrix (m t) (k t) * (phaseShift (Z * c))ᵀ ^ Z := by
  rw [chainMatrix_eq_fromBlocks, phaseShift_transpose_pow_eq_fromBlocks,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    neg_zero, shiftMatrix_transpose_pow_comm_massMatrix_inv Z c hm hm0 t,
    shiftMatrix_transpose_pow_comm_stiffMatrix Z c hk t]

/-- Commutation of `(phaseShift (Z * c))ᵀ ^ Z` with `chainFund m k t`. -/
theorem phaseShift_transpose_pow_comm_chainFund (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (t : ℝ) :
    (phaseShift (Z * c))ᵀ ^ Z * chainFund m k t =
      chainFund m k t * (phaseShift (Z * c))ᵀ ^ Z := by
  let P := (phaseShift (Z * c))ᵀ ^ Z
  let p : ℝ → Matrix (Fin (Z * c) ⊕ Fin (Z * c)) (Fin (Z * c) ⊕ Fin (Z * c)) ℝ :=
    fun s ↦ chainMatrix (m s) (k s)
  have hp := continuous_chainMatrix hm hk hm0
  let f₁ : ℝ → Matrix (Fin (Z * c) ⊕ Fin (Z * c)) (Fin (Z * c) ⊕ Fin (Z * c)) ℝ :=
    fun s ↦ P * chainFund m k s
  let f₂ : ℝ → Matrix (Fin (Z * c) ⊕ Fin (Z * c)) (Fin (Z * c) ⊕ Fin (Z * c)) ℝ :=
    fun s ↦ chainFund m k s * P
  have hf₁ : ∀ s, HasDerivAt f₁ (p s * f₁ s) s := fun s ↦ by
    refine ((hasDerivAt_chainFund hm hk hm0 s).const_mul P).congr_deriv ?_
    rw [← Matrix.mul_assoc, phaseShift_transpose_pow_comm_chainMatrix Z c hmc hkc hm0 s,
      Matrix.mul_assoc]
  have hf₂ : ∀ s, HasDerivAt f₂ (p s * f₂ s) s := fun s ↦ by
    simpa [f₂, Matrix.mul_assoc] using (hasDerivAt_chainFund hm hk hm0 s).mul_const P
  have h1 := TauCeti.eq_dysonSeriesLeft_mul hp hf₁ t
  have h2 := TauCeti.eq_dysonSeriesLeft_mul hp hf₂ t
  have hf0 : f₁ 0 = f₂ 0 := by simp [f₁, f₂]
  rw [hf0] at h1
  exact h1.trans h2.symm

/-- Commutation of `(phaseShift (Z * c))ᵀ ^ Z` with `reducedMonodromy m k τ`. -/
theorem phaseShift_transpose_pow_comm_reducedMonodromy (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (τ : ℝ) :
    (phaseShift (Z * c))ᵀ ^ Z * reducedMonodromy m k τ =
      reducedMonodromy m k τ * (phaseShift (Z * c))ᵀ ^ Z :=
  phaseShift_transpose_pow_comm_chainFund Z c hm hk hm0 hmc hkc τ

/-- Commutation of `(phaseShift (Z * c))ᵀ ^ Z` with `shiftedReducedMonodromy m k τ`. -/
theorem phaseShift_transpose_pow_comm_shiftedReducedMonodromy (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (τ : ℝ) :
    (phaseShift (Z * c))ᵀ ^ Z * shiftedReducedMonodromy m k τ =
      shiftedReducedMonodromy m k τ * (phaseShift (Z * c))ᵀ ^ Z := by
  have hcomm : (phaseShift (Z * c))ᵀ ^ Z * (phaseShift (Z * c))ᵀ =
      (phaseShift (Z * c))ᵀ * (phaseShift (Z * c))ᵀ ^ Z := by
    rw [← pow_succ, ← pow_succ']
  rw [shiftedReducedMonodromy_def, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
    phaseShift_transpose_pow_comm_reducedMonodromy Z c hm hk hm0 hmc hkc τ, ← Matrix.mul_assoc]

private theorem phaseShift_pow_mul_transpose_pow (N : ℕ) [NeZero N] (r : ℕ) :
    phaseShift N ^ r * (phaseShift N)ᵀ ^ r = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
      calc phaseShift N ^ (r + 1) * (phaseShift N)ᵀ ^ (r + 1)
          = phaseShift N ^ r * (phaseShift N * (phaseShift N)ᵀ) * (phaseShift N)ᵀ ^ r := by
              rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [phaseShift_mul_transpose, Matrix.mul_one, ih]

private theorem phaseShift_transpose_pow_mul_pow (N : ℕ) [NeZero N] (r : ℕ) :
    (phaseShift N)ᵀ ^ r * phaseShift N ^ r = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
      calc (phaseShift N)ᵀ ^ (r + 1) * phaseShift N ^ (r + 1)
          = (phaseShift N)ᵀ ^ r * ((phaseShift N)ᵀ * phaseShift N) * phaseShift N ^ r := by
              rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [phaseShift_transpose_mul, Matrix.mul_one, ih]

/-- Commutation of `phaseShift (Z * c) ^ Z` with `shiftedReducedMonodromy m k τ`. -/
theorem phaseShift_pow_comm_shiftedReducedMonodromy (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (τ : ℝ) :
    phaseShift (Z * c) ^ Z * shiftedReducedMonodromy m k τ =
      shiftedReducedMonodromy m k τ * phaseShift (Z * c) ^ Z := by
  have hS := phaseShift_pow_mul_transpose_pow (Z * c) Z
  have hS' := phaseShift_transpose_pow_mul_pow (Z * c) Z
  calc phaseShift (Z * c) ^ Z * shiftedReducedMonodromy m k τ
      = phaseShift (Z * c) ^ Z * shiftedReducedMonodromy m k τ *
          ((phaseShift (Z * c))ᵀ ^ Z * phaseShift (Z * c) ^ Z) := by
          rw [hS', Matrix.mul_one]
    _ = phaseShift (Z * c) ^ Z *
          (shiftedReducedMonodromy m k τ * (phaseShift (Z * c))ᵀ ^ Z) *
          phaseShift (Z * c) ^ Z := by simp only [Matrix.mul_assoc]
    _ = phaseShift (Z * c) ^ Z *
          ((phaseShift (Z * c))ᵀ ^ Z * shiftedReducedMonodromy m k τ) *
          phaseShift (Z * c) ^ Z := by
          rw [phaseShift_transpose_pow_comm_shiftedReducedMonodromy Z c hm hk hm0 hmc hkc τ]
    _ = (phaseShift (Z * c) ^ Z * (phaseShift (Z * c))ᵀ ^ Z) *
          shiftedReducedMonodromy m k τ * phaseShift (Z * c) ^ Z := by
          simp only [Matrix.mul_assoc]
    _ = shiftedReducedMonodromy m k τ * phaseShift (Z * c) ^ Z := by rw [hS, Matrix.one_mul]

/-- Explicit nonzero Bloch wave vector in `ker (((phaseShift (Z * c))ᵀ ^ Z)_ℂ - Q • 1)`. -/
private def blochTestVector (Z c : ℕ) (Q : ℂ) :
    Fin (Z * c) ⊕ Fin (Z * c) → ℂ :=
  Sum.elim (fun n ↦ if (n : ℕ) % Z = 0 then Q ^ ((n : ℕ) / Z) else 0) 0

private theorem blochTestVector_ne_zero (Z c : ℕ) [NeZero Z] [NeZero c] (Q : ℂ) :
    blochTestVector Z c Q ≠ 0 := by
  intro h
  have hZc : 0 < Z * c := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne Z))
    (Nat.pos_of_ne_zero (NeZero.ne c))
  have h0 := congrFun h (Sum.inl ⟨0, hZc⟩)
  simp [blochTestVector] at h0

private theorem blochTestVector_eig (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ} (hQc : Q ^ c = 1) :
    (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ blochTestVector Z c Q =
      Q • blochTestVector Z c Q := by
  have hZ_pos : 0 < Z := Nat.pos_of_ne_zero (NeZero.ne Z)
  have hblk : (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) =
      Matrix.fromBlocks (((shiftMatrix (Z * c))ᵀ ^ Z).map Complex.ofReal) 0 0
        (((shiftMatrix (Z * c))ᵀ ^ Z).map Complex.ofReal) := by
    rw [phaseShift_transpose_pow_eq_fromBlocks, matrix_map_ofReal_fromBlocks]
    simp
  ext x
  rcases x with n | n
  · rw [hblk]
    simp only [blochTestVector, Matrix.fromBlocks_mulVec, Function.comp_apply, Sum.elim_inl,
      Matrix.zero_mulVec, add_zero, shiftMatrix_transpose_pow_map_ofReal_mulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [natCast_eq_unitCellOffset]
    have hval : ((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) = ((n : ℕ) + Z) % (Z * c) := by
      rw [Fin.val_add, val_unitCellOffset, Nat.add_mod_mod]
    have hmodZ : (((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) % Z) = (n : ℕ) % Z := by
      rw [hval, Nat.mod_mod_of_dvd _ ⟨c, rfl⟩, Nat.add_mod_right]
    rw [hmodZ]
    by_cases hdiv : (n : ℕ) % Z = 0
    · simp only [hdiv, ↓reduceIte]
      by_cases hlt : (n : ℕ) + Z < Z * c
      · have hval' : ((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) = (n : ℕ) + Z := by
          rw [hval, Nat.mod_eq_of_lt hlt]
        rw [hval', Nat.add_div_right _ hZ_pos, pow_succ']
      · have hge : Z * c ≤ (n : ℕ) + Z := Nat.le_of_not_lt hlt
        have hZ_le : Z ≤ Z * c := Nat.le_mul_of_pos_right Z (NeZero.pos c)
        have hlt2 : (n : ℕ) + Z - Z * c < Z * c :=
          Nat.sub_lt_left_of_lt_add hge (by linarith [n.isLt, hZ_le])
        have hval' : ((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) = (n : ℕ) + Z - Z * c := by
          rw [hval, ← Nat.mod_eq_of_lt hlt2, Nat.mod_eq_sub_mod hge]
        have hq : (n : ℕ) / Z + 1 = c := by
          have hn1 : (n : ℕ) = Z * ((n : ℕ) / Z) := by
            have hd := Nat.div_add_mod (n : ℕ) Z
            omega
          have hn2 : (n : ℕ) < Z * c := n.isLt
          have h1 : (n : ℕ) / Z < c := by
            rw [hn1, Nat.mul_lt_mul_left hZ_pos] at hn2; exact hn2
          have h2 : Z * c ≤ Z * ((n : ℕ) / Z + 1) := by
            rw [mul_add, mul_one, ← hn1]; exact hge
          rw [Nat.mul_le_mul_left_iff hZ_pos] at h2
          omega
        have hsub : (n : ℕ) + Z - Z * c = 0 := by
          have hn1 : (n : ℕ) = Z * ((n : ℕ) / Z) := by
            have hd := Nat.div_add_mod (n : ℕ) Z
            omega
          rw [hn1, ← mul_add_one, hq, Nat.sub_self]
        rw [hval', hsub, Nat.zero_div, pow_zero]
        calc (1 : ℂ) = Q ^ c := hQc.symm
          _ = Q ^ ((n : ℕ) / Z + 1) := by rw [hq]
          _ = Q * Q ^ ((n : ℕ) / Z) := pow_succ' Q _
    · simp [hdiv]
  · rw [hblk]
    simp [blochTestVector, Matrix.fromBlocks_mulVec]

/-- **Simultaneous eigenvector existence**: for every unit-cell periodic chain and every `c`-th root
of unity `Q = exp (2π i ℓ / c)`, `(shiftedReducedMonodromy m k τ)_ℂ` and
`((phaseShift (Z * c))ᵀ ^ Z)_ℂ` admit a common nonzero eigenvector with eigenvalues `μ ≠ 0` and `Q`.
-/
theorem exists_simultaneous_eigenvector (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (τ : ℝ) (ℓ : Fin c) :
    let Q := Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℕ) / (c : ℕ))
    ∃ (φ₀ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ) (μ : ℂ),
      φ₀ ≠ 0 ∧ μ ≠ 0 ∧
      (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ₀ = μ • φ₀ ∧
      (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ φ₀ = Q • φ₀ := by
  intro Q
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne c)
  have hQc : Q ^ c = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℕ) / (c : ℕ)) ^ c = 1
    rw [← Complex.exp_nat_mul]
    have harg : (c : ℂ) * (2 * Real.pi * Complex.I * (ℓ : ℕ) / (c : ℕ)) =
        ((ℓ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hc_ne]
    rw [harg, exp_int_mul_two_pi_I]
  let X : Matrix (Fin (Z * c) ⊕ Fin (Z * c)) (Fin (Z * c) ⊕ Fin (Z * c)) ℂ :=
    ((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal
  let Y : Matrix (Fin (Z * c) ⊕ Fin (Z * c)) (Fin (Z * c) ⊕ Fin (Z * c)) ℂ :=
    (shiftedReducedMonodromy m k τ).map Complex.ofReal
  let fX : Module.End ℂ (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) := Matrix.mulVecLin X
  let fY : Module.End ℂ (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) := Matrix.mulVecLin Y
  let W : Submodule ℂ (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) := LinearMap.ker (fX - Q • LinearMap.id)
  have hv₀ : blochTestVector Z c Q ∈ W := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have he := blochTestVector_eig Z c hQc
    change X *ᵥ blochTestVector Z c Q = Q • blochTestVector Z c Q at he
    change fX (blochTestVector Z c Q) - Q • blochTestVector Z c Q = 0
    simp only [fX, Matrix.mulVecLin_apply, he, sub_self]
  have : Nontrivial W := ⟨⟨⟨blochTestVector Z c Q, hv₀⟩, 0, fun h ↦
    blochTestVector_ne_zero Z c Q (congrArg Subtype.val h)⟩⟩
  have hcomm : X * Y = Y * X := by
    dsimp only [X, Y]
    rw [← matrix_map_ofReal_mul, ← matrix_map_ofReal_mul,
      phaseShift_transpose_pow_comm_shiftedReducedMonodromy Z c hm hk hm0 hmc hkc τ]
  have hWinv : ∀ w ∈ W, fY w ∈ W := fun w hw ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hw ⊢
    change X *ᵥ (Y *ᵥ w) = Q • (Y *ᵥ w)
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
    have hw' : X *ᵥ w = Q • w := hw
    rw [hw', Matrix.mulVec_smul]
  let fYW : Module.End ℂ W := LinearMap.restrict fY hWinv
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fYW
  obtain ⟨⟨φ₀, hφ₀W⟩, hφ₀_eig⟩ := hμ.exists_hasUnifEigenvector
  have hφ₀_ne : φ₀ ≠ 0 := fun h ↦ hφ₀_eig.2 (Subtype.ext h)
  have hYφ : Y *ᵥ φ₀ = μ • φ₀ := by
    have h1 := congrArg Subtype.val hφ₀_eig.apply_eq_smul
    simpa [fYW, fY, Matrix.mulVecLin_apply] using h1
  have hXφ : X *ᵥ φ₀ = Q • φ₀ := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hφ₀W
    exact hφ₀W
  have hμ_ne : μ ≠ 0 := by
    intro hμ0
    rw [hμ0, zero_smul] at hYφ
    have hdetY : Y.det = 1 := by
      change ((Complex.ofRealHom.mapMatrix) (shiftedReducedMonodromy m k τ)).det = 1
      rw [← RingHom.map_det, det_shiftedReducedMonodromy hm hk hm0 τ, map_one]
    have h0 : φ₀ = 0 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdetY]; exact one_ne_zero) hYφ
    exact hφ₀_ne h0
  exact ⟨φ₀, μ, hφ₀_ne, hμ_ne, hYφ, hXφ⟩

end UnitCellCommutation


end

end Papers.arxiv_2211_06294
