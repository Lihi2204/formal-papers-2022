module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Doubled-Up Matrices, $\flat$- and $\sharp$-Adjoints, and Bogoliubov–Symplectic Isomorphism

This module formalizes Section 1 (Notation) and the quadrature unitary transformation of Section 2
of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*, `arXiv:2205.04080v1`,
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.04080».conjMat`, `Papers.«arxiv-2205.04080».doubledVec`,
  `Papers.«arxiv-2205.04080».colCommutator`, `Papers.«arxiv-2205.04080».rowColCommutator`,
  `Papers.«arxiv-2205.04080».quadForm`, `Papers.«arxiv-2205.04080».commutator_quadForm_eq`:
  entrywise complex conjugation $X^\#$, doubled-up vectors $\breve{x}$, operator-vector commutator
  matrices, and the quadratic-form commutator identity.
- `Papers.«arxiv-2205.04080».jDiag`, `Papers.«arxiv-2205.04080».flatAdjoint`,
  `Papers.«arxiv-2205.04080».doubledUp`, `Papers.«arxiv-2205.04080».IsDoubledUp`,
  `Papers.«arxiv-2205.04080».IsBogoliubov`, `Papers.«arxiv-2205.04080».BogoliubovMat`:
  signature matrix $J_\iota$, $\flat$-adjoint $X^\flat = J_\kappa X^\dagger J_\iota$, doubled-up
  matrices $\Delta(U, V)$, and the Bogoliubov group.
- `Papers.«arxiv-2205.04080».jSymp`, `Papers.«arxiv-2205.04080».realJSymp`,
  `Papers.«arxiv-2205.04080».sharpAdjoint`, `Papers.«arxiv-2205.04080».realSharpAdjoint`,
  `Papers.«arxiv-2205.04080».IsSymplecticMat`, `Papers.«arxiv-2205.04080».IsRealSymplecticMat`:
  canonical symplectic matrices $\mathbb{J}_\iota = -J_{\mathrm{Mathlib}}$, $\sharp$-adjoint, and
  bridges to `Matrix.symplecticGroup`.
- `Papers.«arxiv-2205.04080».quadratureUnitary`,
  `Papers.«arxiv-2205.04080».isBogoliubov_iff_isSymplecticMat_and_real`,
  `Papers.«arxiv-2205.04080».bogoliubovMulEquivSymplecticGroup`:
  unitary quadrature transformation $V_\iota$ and explicit group isomorphism between the Bogoliubov
  group and `Matrix.symplecticGroup ι ℝ`.

## Source correspondence

- Section 1 (lines 527–608): `conjMat`, `doubledVec`, `colCommutator`, `rowColCommutator`,
  `jDiag`, `flatAdjoint`, `doubledUp`, `IsDoubledUp`, `IsBogoliubov`, `BogoliubovMat`, `jSymp`,
  `realJSymp`, `sharpAdjoint`, `realSharpAdjoint`, `IsSymplecticMat`, `IsRealSymplecticMat`,
  `bogoliubovMulEquivSymplecticGroup`.
- Section 2 (lines 997–1002) and Section 5 (line 1720): `quadratureUnitary`,
  `quadratureUnitary_doubledUp_conjTranspose`, `commutator_quadForm_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04080

open Matrix
open scoped Matrix ComplexOrder

variable {ι κ μ m n p q : Type*}

/-! ### Section 1: Entrywise Complex Conjugation, Doubled-Up Vectors, and Commutators -/

/-- Entrywise complex conjugation $X^\#$ of a complex matrix $X$, with $(X^\#)_{jk} = x_{jk}^\ast$.
-/
def conjMat (X : Matrix m n ℂ) : Matrix m n ℂ := X.map star

theorem conjMat_def (X : Matrix m n ℂ) : conjMat X = X.map star := rfl

@[simp, grind =] theorem conjMat_apply (X : Matrix m n ℂ) (i : m) (j : n) :
    conjMat X i j = star (X i j) := rfl

@[simp, grind =] theorem conjMat_conjMat (X : Matrix m n ℂ) : conjMat (conjMat X) = X := by
  ext i j; simp [conjMat]

@[simp, grind =] theorem conjMat_add (X Y : Matrix m n ℂ) :
    conjMat (X + Y) = conjMat X + conjMat Y := by
  ext i j; simp [conjMat]

@[simp, grind =] theorem conjMat_sub (X Y : Matrix m n ℂ) :
    conjMat (X - Y) = conjMat X - conjMat Y := by
  ext i j; simp [conjMat]

@[simp, grind =] theorem conjMat_neg (X : Matrix m n ℂ) : conjMat (-X) = -conjMat X := by
  ext i j; simp [conjMat]

@[simp, grind =] theorem conjMat_mul [Fintype n] (X : Matrix m n ℂ) (Y : Matrix n p ℂ) :
    conjMat (X * Y) = conjMat X * conjMat Y := by
  ext i k; simp [conjMat, Matrix.mul_apply]

@[simp, grind =] theorem conjMat_smul (c : ℂ) (X : Matrix m n ℂ) :
    conjMat (c • X) = star c • conjMat X := by
  ext i j; simp [conjMat]

@[simp, grind =] theorem conjMat_zero : conjMat (0 : Matrix m n ℂ) = 0 := by
  ext i j; simp [conjMat]

@[simp, grind =] theorem conjMat_one [DecidableEq m] : conjMat (1 : Matrix m m ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]

@[simp, grind =] theorem conjMat_transpose_eq_conjTranspose (X : Matrix m n ℂ) :
    (conjMat X)ᵀ = Xᴴ := rfl

@[simp, grind =] theorem transpose_conjMat_eq_conjTranspose (X : Matrix m n ℂ) :
    conjMat Xᵀ = Xᴴ := rfl

@[simp, grind =] theorem conjMat_conjTranspose (X : Matrix m n ℂ) : conjMat Xᴴ = Xᵀ := by
  ext i j; simp [conjMat]

@[simp, grind =] theorem conjTranspose_conjMat (X : Matrix m n ℂ) : (conjMat X)ᴴ = Xᵀ := by
  ext i j; simp [conjMat]

theorem conjMat_eq_transpose_conjTranspose (X : Matrix m n ℂ) : conjMat X = (Xᴴ)ᵀ := by
  ext i j; simp [conjMat]

@[simp, grind =] theorem conjMat_fromBlocks (A : Matrix m n ℂ) (B : Matrix m q ℂ)
    (C : Matrix p n ℂ) (D : Matrix p q ℂ) :
    conjMat (fromBlocks A B C D) =
      fromBlocks (conjMat A) (conjMat B) (conjMat C) (conjMat D) := by
  ext (i | i) (j | j) <;> rfl

@[simp, grind =] theorem conjMat_fromRows (A : Matrix m n ℂ) (B : Matrix p n ℂ) :
    conjMat (fromRows A B) = fromRows (conjMat A) (conjMat B) := by
  ext (i | i) j <;> rfl

@[simp, grind =] theorem conjMat_fromCols (A : Matrix m n ℂ) (B : Matrix m q ℂ) :
    conjMat (fromCols A B) = fromCols (conjMat A) (conjMat B) := by
  ext i (j | j) <;> rfl

/-- Doubled-up vector $\breve{x} = [x^\top, x^{\#\top}]^\top$ for $x : \iota \to \mathbb{C}$. -/
def doubledVec (x : ι → ℂ) : ι ⊕ ι → ℂ := Sum.elim x (star x)

theorem doubledVec_def (x : ι → ℂ) : doubledVec x = Sum.elim x (star x) := rfl

@[simp, grind =] theorem doubledVec_inl (x : ι → ℂ) (i : ι) : doubledVec x (Sum.inl i) = x i := rfl

@[simp, grind =] theorem doubledVec_inr (x : ι → ℂ) (i : ι) :
    doubledVec x (Sum.inr i) = star (x i) := rfl

@[simp, grind =] theorem doubledVec_add (x y : ι → ℂ) :
    doubledVec (x + y) = doubledVec x + doubledVec y := by
  ext (i | i) <;> simp [doubledVec]

/-- Column-vector commutator matrix $[\mathbf{X}, \mathbf{Y}^\top] = ([X_j, Y_k])_{j,k}$. -/
def colCommutator {R : Type*} [Ring R] (X Y : ι → R) : Matrix ι ι R :=
  Matrix.of fun j k ↦ X j * Y k - Y k * X j

theorem colCommutator_def {R : Type*} [Ring R] (X Y : ι → R) :
    colCommutator X Y = Matrix.of fun j k ↦ X j * Y k - Y k * X j := rfl

@[simp, grind =] theorem colCommutator_apply {R : Type*} [Ring R] (X Y : ι → R) (j k : ι) :
    colCommutator X Y j k = X j * Y k - Y k * X j := rfl

/-- Row-column commutator matrix $[\mathbf{X}, \mathbf{Y}] = ([X_k, Y_j])_{j,k}$. -/
def rowColCommutator {R : Type*} [Ring R] (X : κ → R) (Y : ι → R) : Matrix ι κ R :=
  Matrix.of fun j k ↦ X k * Y j - Y j * X k

theorem rowColCommutator_def {R : Type*} [Ring R] (X : κ → R) (Y : ι → R) :
    rowColCommutator X Y = Matrix.of fun j k ↦ X k * Y j - Y j * X k := rfl

@[simp, grind =] theorem rowColCommutator_apply {R : Type*} [Ring R] (X : κ → R) (Y : ι → R)
    (j : ι) (k : κ) : rowColCommutator X Y j k = X k * Y j - Y j * X k := rfl

/-- Bilinear operator quadratic form $\mathbf{Y}^\top M \mathbf{Z} = \sum_{j,k} M_{jk} Y_j Z_k$. -/
def quadForm {A : Type*} [Ring A] [Algebra ℂ A] [Fintype m] [Fintype n]
    (Y : m → A) (M : Matrix m n ℂ) (Z : n → A) : A :=
  ∑ j : m, ∑ k : n, M j k • (Y j * Z k)

theorem quadForm_def {A : Type*} [Ring A] [Algebra ℂ A] [Fintype m] [Fintype n]
    (Y : m → A) (M : Matrix m n ℂ) (Z : n → A) :
    quadForm Y M Z = ∑ j : m, ∑ k : n, M j k • (Y j * Z k) := rfl

/-- Commutator identity $[\mathbf{X}, \mathbf{Y}^\top M \mathbf{Z}] =
[\mathbf{X}, \mathbf{Y}^\top] M \mathbf{Z} + [\mathbf{X}, \mathbf{Z}^\top] M^\top \mathbf{Y}$ when
pairwise commutators are scalar multiples of the identity. -/
theorem commutator_quadForm_eq {A : Type*} [Ring A] [Algebra ℂ A] [Fintype m] [Fintype n]
    (X : p → A) (Y : m → A) (Z : n → A) (M : Matrix m n ℂ)
    (CY : Matrix p m ℂ) (CZ : Matrix p n ℂ)
    (hY : ∀ i j, X i * Y j - Y j * X i = CY i j • (1 : A))
    (hZ : ∀ i k, X i * Z k - Z k * X i = CZ i k • (1 : A)) (i : p) :
    X i * quadForm Y M Z - quadForm Y M Z * X i =
      (∑ k : n, (CY * M) i k • Z k) + (∑ j : m, (CZ * Mᵀ) i j • Y j) := by
  classical
  rw [quadForm_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : m,
      X i * (∑ k : n, M j k • (Y j * Z k)) - (∑ k : n, M j k • (Y j * Z k)) * X i =
        ∑ k : n, ((CY i j * M j k) • Z k + (CZ i k * M j k) • Y j) := fun j ↦ by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    have hsplit : X i * (Y j * Z k) - Y j * Z k * X i =
        (X i * Y j - Y j * X i) * Z k + Y j * (X i * Z k - Z k * X i) := by noncomm_ring
    rw [hsplit, hY i j, hZ i k, Algebra.smul_mul_assoc, one_mul,
      Algebra.mul_smul_comm, mul_one, smul_add, smul_smul, smul_smul,
      mul_comm (M j k) (CY i j), mul_comm (M j k) (CZ i k)]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.transpose_apply]

/-! ### Section 1: Signature Matrix $J_\iota$, $\flat$-Adjoint, Doubled-Up and Bogoliubov Group -/

/-- The diagonal signature matrix $J_\iota = \mathrm{diag}(I_\iota, -I_\iota)$. -/
def jDiag (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 1 0 0 (-1)

theorem jDiag_def (ι : Type*) [DecidableEq ι] : jDiag ι = fromBlocks 1 0 0 (-1) := rfl

@[simp, grind =] theorem jDiag_mul_self [Fintype ι] [DecidableEq ι] : jDiag ι * jDiag ι = 1 := by
  simp [jDiag, fromBlocks_multiply, ← fromBlocks_one]

@[simp, grind =] theorem jDiag_conjTranspose [DecidableEq ι] : (jDiag ι)ᴴ = jDiag ι := by
  simp [jDiag, fromBlocks_conjTranspose]

@[simp, grind =] theorem jDiag_transpose [DecidableEq ι] : (jDiag ι)ᵀ = jDiag ι := by
  simp [jDiag, fromBlocks_transpose]

@[simp, grind =] theorem conjMat_jDiag [DecidableEq ι] : conjMat (jDiag ι) = jDiag ι := by
  simp [jDiag]

section FlatAdjoint
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The $\flat$-adjoint $X^\flat \triangleq J_\kappa X^\dagger J_\iota$ of a block matrix $X$. -/
def flatAdjoint (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ :=
  jDiag κ * Xᴴ * jDiag ι

theorem flatAdjoint_def (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    flatAdjoint X = jDiag κ * Xᴴ * jDiag ι := rfl

@[simp, grind =] theorem flatAdjoint_add (A B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    flatAdjoint (A + B) = flatAdjoint A + flatAdjoint B := by
  simp [flatAdjoint, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =] theorem flatAdjoint_sub (A B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    flatAdjoint (A - B) = flatAdjoint A - flatAdjoint B := by
  simp [flatAdjoint, Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =] theorem flatAdjoint_neg (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    flatAdjoint (-A) = -flatAdjoint A := by
  simp [flatAdjoint]

@[simp, grind =] theorem flatAdjoint_smul (c : ℂ) (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    flatAdjoint (c • A) = star c • flatAdjoint A := by
  simp [flatAdjoint, conjTranspose_smul]

/-- Antilinearity $(x_1 A + x_2 B)^\flat = x_1^\ast A^\flat + x_2^\ast B^\flat$ of `flatAdjoint`.
-/
theorem flatAdjoint_linear_comb (x₁ x₂ : ℂ) (A B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    flatAdjoint (x₁ • A + x₂ • B) = star x₁ • flatAdjoint A + star x₂ • flatAdjoint B := by
  simp

@[simp, grind =] theorem flatAdjoint_mul [Fintype μ] [DecidableEq μ]
    (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) (B : Matrix (κ ⊕ κ) (μ ⊕ μ) ℂ) :
    flatAdjoint (A * B) = flatAdjoint B * flatAdjoint A := by
  simp only [flatAdjoint, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (jDiag μ * Bᴴ) (jDiag κ), jDiag_mul_self, Matrix.mul_one]

@[simp, grind =] theorem flatAdjoint_flatAdjoint (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    flatAdjoint (flatAdjoint A) = A := by
  simp only [flatAdjoint, conjTranspose_mul, jDiag_conjTranspose, conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jDiag_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, jDiag_mul_self, Matrix.mul_one]

@[simp, grind =] theorem flatAdjoint_zero : flatAdjoint (0 : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) = 0 := by
  simp [flatAdjoint]

end FlatAdjoint

@[simp, grind =] theorem flatAdjoint_one [Fintype ι] [DecidableEq ι] :
    flatAdjoint (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = 1 := by
  simp [flatAdjoint]

/-- Doubled-up matrix $\Delta(U, V) = \begin{bmatrix} U & V \\ V^\# & U^\# \end{bmatrix}$. -/
def doubledUp (U V : Matrix ι κ ℂ) : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ :=
  fromBlocks U V (conjMat V) (conjMat U)

theorem doubledUp_def (U V : Matrix ι κ ℂ) :
    doubledUp U V = fromBlocks U V (conjMat V) (conjMat U) := rfl

/-- Predicate asserting that a block matrix $X$ has doubled-up form $X = \Delta(U, V)$. -/
def IsDoubledUp (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) : Prop :=
  ∃ U V : Matrix ι κ ℂ, X = doubledUp U V

theorem isDoubledUp_def (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    IsDoubledUp X ↔ ∃ U V : Matrix ι κ ℂ, X = doubledUp U V := Iff.rfl

@[simp, grind =] theorem isDoubledUp_iff (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    IsDoubledUp X ↔ ∃ U V : Matrix ι κ ℂ, X = doubledUp U V := Iff.rfl

theorem isDoubledUp_doubledUp (U V : Matrix ι κ ℂ) : IsDoubledUp (doubledUp U V) := ⟨U, V, rfl⟩

@[simp, grind =] theorem doubledUp_zero : doubledUp (0 : Matrix ι κ ℂ) 0 = 0 := by
  simp [doubledUp, fromBlocks_zero]

@[simp, grind =] theorem doubledUp_one [DecidableEq ι] : doubledUp (1 : Matrix ι ι ℂ) 0 = 1 := by
  simp [doubledUp, fromBlocks_one]

@[simp, grind =] theorem doubledUp_add (U₁ V₁ U₂ V₂ : Matrix ι κ ℂ) :
    doubledUp U₁ V₁ + doubledUp U₂ V₂ = doubledUp (U₁ + U₂) (V₁ + V₂) := by
  simp [doubledUp, fromBlocks_add]

@[simp, grind =] theorem doubledUp_neg (U V : Matrix ι κ ℂ) :
    -doubledUp U V = doubledUp (-U) (-V) := by
  simp [doubledUp, fromBlocks_neg]

@[simp, grind =] theorem doubledUp_sub (U₁ V₁ U₂ V₂ : Matrix ι κ ℂ) :
    doubledUp U₁ V₁ - doubledUp U₂ V₂ = doubledUp (U₁ - U₂) (V₁ - V₂) := by
  rw [sub_eq_add_neg, doubledUp_neg, doubledUp_add, ← sub_eq_add_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem doubledUp_mul [Fintype κ] (U₁ V₁ : Matrix ι κ ℂ) (U₂ V₂ : Matrix κ μ ℂ) :
    doubledUp U₁ V₁ * doubledUp U₂ V₂ =
      doubledUp (U₁ * U₂ + V₁ * conjMat V₂) (U₁ * V₂ + V₁ * conjMat U₂) := by
  simp [doubledUp, fromBlocks_multiply, add_comm]

@[simp, grind =] theorem flatAdjoint_doubledUp [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (U V : Matrix ι κ ℂ) :
    flatAdjoint (doubledUp U V) = doubledUp Uᴴ (-Vᵀ) := by
  simp [flatAdjoint, jDiag, doubledUp, fromBlocks_conjTranspose, fromBlocks_multiply]

theorem IsDoubledUp.add {X Y : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} (hX : IsDoubledUp X)
    (hY : IsDoubledUp Y) : IsDoubledUp (X + Y) := by
  rcases hX with ⟨U₁, V₁, rfl⟩; rcases hY with ⟨U₂, V₂, rfl⟩; exact ⟨_, _, doubledUp_add _ _ _ _⟩

theorem IsDoubledUp.sub {X Y : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} (hX : IsDoubledUp X)
    (hY : IsDoubledUp Y) : IsDoubledUp (X - Y) := by
  rcases hX with ⟨U₁, V₁, rfl⟩; rcases hY with ⟨U₂, V₂, rfl⟩; exact ⟨_, _, doubledUp_sub _ _ _ _⟩

theorem IsDoubledUp.neg {X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} (hX : IsDoubledUp X) :
    IsDoubledUp (-X) := by
  rcases hX with ⟨U, V, rfl⟩; exact ⟨-U, -V, doubledUp_neg U V⟩

theorem IsDoubledUp.mul [Fintype κ] {X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ}
    {Y : Matrix (κ ⊕ κ) (μ ⊕ μ) ℂ} (hX : IsDoubledUp X) (hY : IsDoubledUp Y) :
    IsDoubledUp (X * Y) := by
  rcases hX with ⟨U₁, V₁, rfl⟩; rcases hY with ⟨U₂, V₂, rfl⟩; exact ⟨_, _, doubledUp_mul _ _ _ _⟩

theorem IsDoubledUp.flatAdjoint [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} (hX : IsDoubledUp X) : IsDoubledUp (flatAdjoint X) := by
  rcases hX with ⟨U, V, rfl⟩; exact ⟨Uᴴ, -Vᵀ, flatAdjoint_doubledUp U V⟩

/-- Every doubled-up matrix $X$ decomposes into blocks as $X = \Delta(X_{11}, X_{12})$. -/
theorem IsDoubledUp.eq_doubledUp_toBlocks {X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} (hX : IsDoubledUp X) :
    X = doubledUp X.toBlocks₁₁ X.toBlocks₁₂ := by
  rcases hX with ⟨U, V, rfl⟩; rfl

/-- Block swap matrix $\Sigma_\iota = \begin{bmatrix} 0 & I_\iota \\ I_\iota & 0 \end{bmatrix}$. -/
def swapDiag (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 0 1 1 0

theorem swapDiag_def (ι : Type*) [DecidableEq ι] : swapDiag ι = fromBlocks 0 1 1 0 := rfl

@[simp, grind =] theorem swapDiag_mul_self [Fintype ι] [DecidableEq ι] :
    swapDiag ι * swapDiag ι = 1 := by
  simp [swapDiag, fromBlocks_multiply, ← fromBlocks_one]

@[simp, grind =] theorem swapDiag_conjTranspose [DecidableEq ι] : (swapDiag ι)ᴴ = swapDiag ι := by
  simp [swapDiag, fromBlocks_conjTranspose]

@[simp, grind =] theorem swapDiag_transpose [DecidableEq ι] : (swapDiag ι)ᵀ = swapDiag ι := by
  simp [swapDiag, fromBlocks_transpose]

@[simp, grind =] theorem conjMat_swapDiag [DecidableEq ι] : conjMat (swapDiag ι) = swapDiag ι := by
  simp [swapDiag]

/-- A block matrix $X$ is doubled-up if and only if $\Sigma_\iota X^\# \Sigma_\kappa = X$. -/
theorem isDoubledUp_iff_swapDiag_conjMat [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    IsDoubledUp X ↔ swapDiag ι * conjMat X * swapDiag κ = X := by
  refine ⟨by rintro ⟨U, V, rfl⟩; simp [doubledUp, swapDiag, fromBlocks_multiply], fun h ↦ ?_⟩
  refine ⟨X.toBlocks₁₁, X.toBlocks₁₂, ?_⟩
  have hX := (fromBlocks_toBlocks X).symm
  have hswap : swapDiag ι * conjMat X * swapDiag κ =
      fromBlocks (conjMat X.toBlocks₂₂) (conjMat X.toBlocks₂₁)
        (conjMat X.toBlocks₁₂) (conjMat X.toBlocks₁₁) := by
    conv_lhs => rw [hX]; simp [swapDiag, fromBlocks_multiply]
  rw [h] at hswap
  have h₂₁ : X.toBlocks₂₁ = conjMat X.toBlocks₁₂ := by simpa using congrArg toBlocks₂₁ hswap
  have h₂₂ : X.toBlocks₂₂ = conjMat X.toBlocks₁₁ := by simpa using congrArg toBlocks₂₂ hswap
  conv_lhs => rw [hX]
  rw [h₂₁, h₂₂]; rfl

/-- The matrix exponential commutes with entrywise complex conjugation `conjMat`. -/
theorem conjMat_exp [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    conjMat (NormedSpace.exp A) = NormedSpace.exp (conjMat A) := by
  rw [conjMat_eq_transpose_conjTranspose, ← exp_conjTranspose,
    ← exp_transpose, ← conjMat_eq_transpose_conjTranspose]

/-- The matrix exponential of a doubled-up matrix is doubled-up. -/
theorem IsDoubledUp.exp [Fintype ι] [DecidableEq ι] {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (hA : IsDoubledUp A) : IsDoubledUp (NormedSpace.exp A) := by
  rw [isDoubledUp_iff_swapDiag_conjMat] at hA ⊢
  let u : (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ˣ :=
    ⟨swapDiag ι, swapDiag ι, swapDiag_mul_self, swapDiag_mul_self⟩
  have hconj := exp_units_conj u (conjMat A)
  change NormedSpace.exp (swapDiag ι * conjMat A * swapDiag ι) =
    swapDiag ι * NormedSpace.exp (conjMat A) * swapDiag ι at hconj
  rw [conjMat_exp, ← hconj, hA]

section Bogoliubov
variable [Fintype ι] [DecidableEq ι]

/-- A matrix $T$ is Bogoliubov if it is doubled-up and satisfies $T T^\flat = T^\flat T = I$. -/
def IsBogoliubov (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : Prop :=
  IsDoubledUp T ∧ T * flatAdjoint T = 1 ∧ flatAdjoint T * T = 1

theorem isBogoliubov_def (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    IsBogoliubov T ↔ IsDoubledUp T ∧ T * flatAdjoint T = 1 ∧ flatAdjoint T * T = 1 := Iff.rfl

@[simp, grind =] theorem isBogoliubov_iff (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    IsBogoliubov T ↔ IsDoubledUp T ∧ T * flatAdjoint T = 1 ∧ flatAdjoint T * T = 1 := Iff.rfl

theorem isBogoliubov_one : IsBogoliubov (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := by
  refine ⟨⟨1, 0, doubledUp_one.symm⟩, ?_, ?_⟩ <;> simp

theorem IsBogoliubov.mul {T₁ T₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (h₁ : IsBogoliubov T₁) (h₂ : IsBogoliubov T₂) : IsBogoliubov (T₁ * T₂) := by
  rcases h₁ with ⟨hd₁, hR₁, hL₁⟩; rcases h₂ with ⟨hd₂, hR₂, hL₂⟩
  refine ⟨hd₁.mul hd₂, ?_, ?_⟩
  · rw [flatAdjoint_mul, ← Matrix.mul_assoc, Matrix.mul_assoc T₁ T₂, hR₂, Matrix.mul_one, hR₁]
  · rw [flatAdjoint_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (flatAdjoint T₂), hL₁,
      Matrix.mul_one, hL₂]

theorem IsBogoliubov.flatAdjoint {T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hT : IsBogoliubov T) :
    IsBogoliubov (flatAdjoint T) := by
  rcases hT with ⟨hd, hR, hL⟩; exact ⟨hd.flatAdjoint, by simpa using hL, by simpa using hR⟩

end Bogoliubov

/-- Submonoid of Bogoliubov matrices in $M_{2\iota}(\mathbb{C})$, equipped with a `Group`
structure whose inverse is $T^\flat$. -/
def bogoliubovSubmonoid (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Submonoid (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) where
  carrier := { T | IsBogoliubov T }
  one_mem' := isBogoliubov_one
  mul_mem' ha hb := ha.mul hb

/-- Type of Bogoliubov matrices over index set `ι`. -/
abbrev BogoliubovMat (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  bogoliubovSubmonoid ι

/-- Group structure on `BogoliubovMat ι` with inverse given by `flatAdjoint`. -/
noncomputable instance instGroupBogoliubovMat [Fintype ι] [DecidableEq ι] :
    Group (BogoliubovMat ι) where
  inv T := ⟨flatAdjoint T.1, T.2.flatAdjoint⟩
  inv_mul_cancel T := Subtype.ext T.2.2.2

@[simp, grind =] theorem coe_inv_bogoliubovMat [Fintype ι] [DecidableEq ι]
    (T : BogoliubovMat ι) :
    ((T⁻¹ : BogoliubovMat ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = flatAdjoint T.1 := rfl

/-! ### Section 1: Symplectic Form, $\sharp$-Adjoint, and `Matrix.symplecticGroup` Bridges -/

/-- Complex symplectic form matrix $\mathbb{J}_\iota = \begin{bmatrix} 0 & I_\iota \\ -I_\iota & 0
\end{bmatrix} = -\mathrm{Matrix.J}\,\iota\,\mathbb{C}$. -/
def jSymp (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 0 1 (-1) 0

theorem jSymp_def (ι : Type*) [DecidableEq ι] : jSymp ι = fromBlocks 0 1 (-1) 0 := rfl

/-- Real symplectic form matrix $\mathbb{J}_\iota = \begin{bmatrix} 0 & I_\iota \\ -I_\iota & 0
\end{bmatrix} = -\mathrm{Matrix.J}\,\iota\,\mathbb{R}$. -/
def realJSymp (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 0 1 (-1) 0

theorem realJSymp_def (ι : Type*) [DecidableEq ι] : realJSymp ι = fromBlocks 0 1 (-1) 0 := rfl

/-- Exact bridge relating `jSymp ι` to Mathlib's `Matrix.J ι ℂ`. -/
theorem jSymp_eq_neg_J [DecidableEq ι] : jSymp ι = -Matrix.J ι ℂ := by
  simp [jSymp, Matrix.J, fromBlocks_neg]

/-- Exact bridge relating `realJSymp ι` to Mathlib's `Matrix.J ι ℝ`. -/
theorem realJSymp_eq_neg_J [DecidableEq ι] : realJSymp ι = -Matrix.J ι ℝ := by
  simp [realJSymp, Matrix.J, fromBlocks_neg]

@[simp, grind =] theorem map_ofReal_realJSymp [DecidableEq ι] :
    (realJSymp ι).map Complex.ofReal = jSymp ι := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [realJSymp, jSymp, h]

@[simp, grind =] theorem jSymp_mul_self [Fintype ι] [DecidableEq ι] :
    jSymp ι * jSymp ι = -1 := by
  rw [← fromBlocks_one, fromBlocks_neg]; simp [jSymp, fromBlocks_multiply]

@[simp, grind =] theorem jSymp_conjTranspose [DecidableEq ι] : (jSymp ι)ᴴ = -jSymp ι := by
  simp [jSymp, fromBlocks_conjTranspose, fromBlocks_neg]

@[simp, grind =] theorem jSymp_transpose [DecidableEq ι] : (jSymp ι)ᵀ = -jSymp ι := by
  simp [jSymp, fromBlocks_transpose, fromBlocks_neg]

@[simp, grind =] theorem conjMat_jSymp [DecidableEq ι] : conjMat (jSymp ι) = jSymp ι := by
  simp [jSymp]

theorem jDiag_mul_swapDiag [Fintype ι] [DecidableEq ι] : jDiag ι * swapDiag ι = jSymp ι := by
  simp [jDiag, swapDiag, jSymp, fromBlocks_multiply]

theorem swapDiag_mul_jDiag [Fintype ι] [DecidableEq ι] : swapDiag ι * jDiag ι = -jSymp ι := by
  simp [jDiag, swapDiag, jSymp, fromBlocks_multiply, fromBlocks_neg]

@[simp, grind =] theorem realJSymp_mul_self [Fintype ι] [DecidableEq ι] :
    realJSymp ι * realJSymp ι = -1 := by
  rw [← fromBlocks_one, fromBlocks_neg]; simp [realJSymp, fromBlocks_multiply]

@[simp, grind =] theorem realJSymp_transpose [DecidableEq ι] :
    (realJSymp ι)ᵀ = -realJSymp ι := by
  simp [realJSymp, fromBlocks_transpose, fromBlocks_neg]

@[simp, grind =] theorem map_ofReal_mul [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i k; simp [Matrix.mul_apply]

@[simp, grind =] theorem map_ofReal_neg (A : Matrix m n ℝ) :
    (-A).map Complex.ofReal = -A.map Complex.ofReal := by
  ext i j; simp

section SharpAdjoint
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Complex $\sharp$-adjoint $X^\sharp \triangleq -\mathbb{J}_\kappa X^\dagger \mathbb{J}_\iota$.
-/
def sharpAdjoint (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ :=
  -jSymp κ * Xᴴ * jSymp ι

theorem sharpAdjoint_def (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    sharpAdjoint X = -jSymp κ * Xᴴ * jSymp ι := rfl

/-- Real $\sharp$-adjoint $X^\sharp \triangleq -\mathbb{J}_\kappa X^\top \mathbb{J}_\iota$. -/
def realSharpAdjoint (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ :=
  -realJSymp κ * Xᵀ * realJSymp ι

theorem realSharpAdjoint_def (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    realSharpAdjoint X = -realJSymp κ * Xᵀ * realJSymp ι := rfl

@[simp, grind =] theorem map_ofReal_realSharpAdjoint (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    (realSharpAdjoint X).map Complex.ofReal = sharpAdjoint (X.map Complex.ofReal) := by
  have htr : (Xᵀ).map Complex.ofReal = (X.map Complex.ofReal)ᴴ := by
    ext j i; simp [conjTranspose_apply]
  simp [realSharpAdjoint, sharpAdjoint, htr]

@[simp, grind =] theorem sharpAdjoint_add (A B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    sharpAdjoint (A + B) = sharpAdjoint A + sharpAdjoint B := by
  simp [sharpAdjoint, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =] theorem sharpAdjoint_neg (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    sharpAdjoint (-A) = -sharpAdjoint A := by
  simp [sharpAdjoint]

@[simp, grind =] theorem sharpAdjoint_sub (A B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    sharpAdjoint (A - B) = sharpAdjoint A - sharpAdjoint B := by
  rw [sub_eq_add_neg, sharpAdjoint_add, sharpAdjoint_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem sharpAdjoint_smul (c : ℂ) (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    sharpAdjoint (c • A) = star c • sharpAdjoint A := by
  simp [sharpAdjoint, conjTranspose_smul]

/-- Antilinearity $(x_1 A + x_2 B)^\sharp = x_1^\ast A^\sharp + x_2^\ast B^\sharp$. -/
theorem sharpAdjoint_linear_comb (x₁ x₂ : ℂ) (A B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    sharpAdjoint (x₁ • A + x₂ • B) = star x₁ • sharpAdjoint A + star x₂ • sharpAdjoint B := by
  simp

@[simp, grind =] theorem sharpAdjoint_mul [Fintype μ] [DecidableEq μ]
    (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) (B : Matrix (κ ⊕ κ) (μ ⊕ μ) ℂ) :
    sharpAdjoint (A * B) = sharpAdjoint B * sharpAdjoint A := by
  simp only [sharpAdjoint, conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (jSymp μ * Bᴴ) (jSymp κ), jSymp_mul_self, neg_neg, Matrix.mul_one]

@[simp, grind =] theorem sharpAdjoint_sharpAdjoint (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    sharpAdjoint (sharpAdjoint A) = A := by
  simp only [sharpAdjoint, conjTranspose_mul, conjTranspose_neg, jSymp_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jSymp_mul_self, Matrix.neg_mul, Matrix.one_mul,
    Matrix.mul_assoc, jSymp_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]

@[simp, grind =] theorem sharpAdjoint_zero : sharpAdjoint (0 : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) = 0 := by
  simp [sharpAdjoint]

@[simp, grind =] theorem realSharpAdjoint_add (A B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    realSharpAdjoint (A + B) = realSharpAdjoint A + realSharpAdjoint B := by
  simp [realSharpAdjoint, transpose_add, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =] theorem realSharpAdjoint_neg (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    realSharpAdjoint (-A) = -realSharpAdjoint A := by
  simp [realSharpAdjoint]

@[simp, grind =] theorem realSharpAdjoint_sub (A B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    realSharpAdjoint (A - B) = realSharpAdjoint A - realSharpAdjoint B := by
  rw [sub_eq_add_neg, realSharpAdjoint_add, realSharpAdjoint_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem realSharpAdjoint_smul (c : ℝ) (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    realSharpAdjoint (c • A) = c • realSharpAdjoint A := by
  simp [realSharpAdjoint, transpose_smul]

@[simp, grind =] theorem realSharpAdjoint_mul [Fintype μ] [DecidableEq μ]
    (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) (B : Matrix (κ ⊕ κ) (μ ⊕ μ) ℝ) :
    realSharpAdjoint (A * B) = realSharpAdjoint B * realSharpAdjoint A := by
  simp only [realSharpAdjoint, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (realJSymp μ * Bᵀ) (realJSymp κ), realJSymp_mul_self, neg_neg, Matrix.mul_one]

@[simp, grind =] theorem realSharpAdjoint_realSharpAdjoint (A : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    realSharpAdjoint (realSharpAdjoint A) = A := by
  simp only [realSharpAdjoint, transpose_mul, transpose_neg, realJSymp_transpose,
    transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, realJSymp_mul_self, Matrix.neg_mul, Matrix.one_mul,
    Matrix.mul_assoc, realJSymp_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]

@[simp, grind =] theorem realSharpAdjoint_zero :
    realSharpAdjoint (0 : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) = 0 := by
  simp [realSharpAdjoint]

end SharpAdjoint

section Symplectic
variable [Fintype ι] [DecidableEq ι]

@[simp, grind =] theorem sharpAdjoint_one : sharpAdjoint (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = 1 := by
  simp [sharpAdjoint]

@[simp, grind =] theorem realSharpAdjoint_one :
    realSharpAdjoint (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = 1 := by
  simp [realSharpAdjoint]

/-- A complex block matrix $S$ satisfies the $\sharp$-unitary symplectic relation
$S S^\sharp = S^\sharp S = I$. -/
def IsSymplecticMat (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : Prop :=
  S * sharpAdjoint S = 1 ∧ sharpAdjoint S * S = 1

theorem isSymplecticMat_def (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    IsSymplecticMat S ↔ S * sharpAdjoint S = 1 ∧ sharpAdjoint S * S = 1 := Iff.rfl

/-- A real block matrix $S$ is symplectic if $S S^\sharp = S^\sharp S = I$. -/
def IsRealSymplecticMat (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Prop :=
  S * realSharpAdjoint S = 1 ∧ realSharpAdjoint S * S = 1

theorem isRealSymplecticMat_def (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    IsRealSymplecticMat S ↔ S * realSharpAdjoint S = 1 ∧ realSharpAdjoint S * S = 1 := Iff.rfl

theorem isSymplecticMat_one : IsSymplecticMat (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := by
  simp [IsSymplecticMat]

theorem IsSymplecticMat.mul {S₁ S₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (h₁ : IsSymplecticMat S₁) (h₂ : IsSymplecticMat S₂) : IsSymplecticMat (S₁ * S₂) := by
  rcases h₁ with ⟨hR₁, hL₁⟩; rcases h₂ with ⟨hR₂, hL₂⟩
  refine ⟨?_, ?_⟩
  · rw [sharpAdjoint_mul, ← Matrix.mul_assoc, Matrix.mul_assoc S₁ S₂, hR₂, Matrix.mul_one, hR₁]
  · rw [sharpAdjoint_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (sharpAdjoint S₂), hL₁,
      Matrix.mul_one, hL₂]

theorem IsSymplecticMat.sharpAdjoint {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (hS : IsSymplecticMat S) : IsSymplecticMat (sharpAdjoint S) := by
  rcases hS with ⟨hR, hL⟩; exact ⟨by simpa using hL, by simpa using hR⟩

theorem isRealSymplecticMat_one : IsRealSymplecticMat (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  simp [IsRealSymplecticMat]

theorem IsRealSymplecticMat.mul {S₁ S₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (h₁ : IsRealSymplecticMat S₁) (h₂ : IsRealSymplecticMat S₂) :
    IsRealSymplecticMat (S₁ * S₂) := by
  rcases h₁ with ⟨hR₁, hL₁⟩; rcases h₂ with ⟨hR₂, hL₂⟩
  refine ⟨?_, ?_⟩
  · rw [realSharpAdjoint_mul, ← Matrix.mul_assoc, Matrix.mul_assoc S₁ S₂, hR₂, Matrix.mul_one, hR₁]
  · rw [realSharpAdjoint_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (realSharpAdjoint S₂), hL₁,
      Matrix.mul_one, hL₂]

theorem IsRealSymplecticMat.realSharpAdjoint {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hS : IsRealSymplecticMat S) : IsRealSymplecticMat (realSharpAdjoint S) := by
  rcases hS with ⟨hR, hL⟩; exact ⟨by simpa using hL, by simpa using hR⟩

/-- A real matrix $S$ satisfies `IsRealSymplecticMat S` iff
$S \mathbb{J}_\iota S^\top = \mathbb{J}_\iota$ and $S^\top \mathbb{J}_\iota S = \mathbb{J}_\iota$.
-/
theorem isRealSymplecticMat_iff_mul_realJSymp (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    IsRealSymplecticMat S ↔
      S * realJSymp ι * Sᵀ = realJSymp ι ∧ Sᵀ * realJSymp ι * S = realJSymp ι := by
  rw [isRealSymplecticMat_def, realSharpAdjoint_def]
  constructor
  · rintro ⟨hR, hL⟩
    refine ⟨by simpa [Matrix.mul_assoc] using congrArg (· * realJSymp ι) hR, ?_⟩
    simpa [← Matrix.mul_assoc] using congrArg (realJSymp ι * ·) hL
  · rintro ⟨hR, hL⟩
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hR, realJSymp_mul_self,
        neg_neg]
    · simp only [Matrix.mul_assoc, hL, Matrix.neg_mul, realJSymp_mul_self, neg_neg]

/-- Canonical bridge identifying `IsRealSymplecticMat S` with membership in Mathlib's
`Matrix.symplecticGroup ι ℝ`. -/
@[simp, grind =] theorem isRealSymplecticMat_iff_mem_symplecticGroup
    (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    IsRealSymplecticMat S ↔ S ∈ Matrix.symplecticGroup ι ℝ := by
  rw [isRealSymplecticMat_iff_mul_realJSymp, realJSymp_eq_neg_J]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj, ← SymplecticGroup.mem_iff,
    ← SymplecticGroup.mem_iff']
  exact and_iff_left_of_imp id

end Symplectic

/-! ### Section 1 & Section 2: Quadrature Unitary $V_\iota$ and Bogoliubov–Symplectic Isomorphism -/

/-- Unitary quadrature transformation
$V_\iota = \frac{1}{\sqrt{2}}\begin{bmatrix} I_\iota & I_\iota \\ -\imath I_\iota & \imath I_\iota
\end{bmatrix}$. -/
noncomputable def quadratureUnitary (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • fromBlocks 1 1 (-Complex.I • 1) (Complex.I • 1)

theorem quadratureUnitary_def (ι : Type*) [DecidableEq ι] :
    quadratureUnitary ι =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • fromBlocks 1 1 (-Complex.I • 1) (Complex.I • 1) := rfl

private theorem inv_sqrt_two_mul_self :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  simpa using congrArg ((↑) : ℝ → ℂ) hreal

theorem quadratureUnitary_conjTranspose [DecidableEq ι] :
    (quadratureUnitary ι)ᴴ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • fromBlocks 1 (Complex.I • 1) 1 (-Complex.I • 1) := by
  simp [quadratureUnitary, fromBlocks_conjTranspose, conjTranspose_smul]

section QuadratureUnitary
variable [Fintype ι] [DecidableEq ι]

@[simp, grind =] theorem quadratureUnitary_mul_conjTranspose :
    quadratureUnitary ι * (quadratureUnitary ι)ᴴ = 1 := by
  rw [quadratureUnitary_conjTranspose, quadratureUnitary_def,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  ext (i | i) (j | j) <;> by_cases h : i = j <;>
    simp [fromBlocks_multiply, Matrix.one_apply, h] <;> ring

@[simp, grind =] theorem conjTranspose_mul_quadratureUnitary :
    (quadratureUnitary ι)ᴴ * quadratureUnitary ι = 1 := by
  rw [quadratureUnitary_conjTranspose, quadratureUnitary_def,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  ext (i | i) (j | j) <;> by_cases h : i = j <;>
    simp [fromBlocks_multiply, Matrix.one_apply, h] <;> ring

@[simp, grind =] theorem conjTranspose_quadratureUnitary_mul_cancel (M : Matrix (ι ⊕ ι) n ℂ) :
    (quadratureUnitary ι)ᴴ * (quadratureUnitary ι * M) = M := by
  rw [← Matrix.mul_assoc, conjTranspose_mul_quadratureUnitary, Matrix.one_mul]

@[simp, grind =] theorem quadratureUnitary_mul_conjTranspose_cancel (M : Matrix (ι ⊕ ι) n ℂ) :
    quadratureUnitary ι * ((quadratureUnitary ι)ᴴ * M) = M := by
  rw [← Matrix.mul_assoc, quadratureUnitary_mul_conjTranspose, Matrix.one_mul]

/-- Unitary intertwining $V_\iota J_\iota V_\iota^\dagger = \imath \mathbb{J}_\iota$. -/
theorem quadratureUnitary_jDiag_conjTranspose :
    quadratureUnitary ι * jDiag ι * (quadratureUnitary ι)ᴴ = Complex.I • jSymp ι := by
  rw [quadratureUnitary_conjTranspose, quadratureUnitary_def, jDiag_def,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt_two_mul_self]
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [jSymp, fromBlocks_multiply, h] <;> ring

theorem conjTranspose_jSymp_quadratureUnitary :
    (quadratureUnitary ι)ᴴ * (Complex.I • jSymp ι) * quadratureUnitary ι = jDiag ι := by
  rw [← quadratureUnitary_jDiag_conjTranspose]; simp [Matrix.mul_assoc]

theorem quadratureUnitary_mul_swapDiag :
    quadratureUnitary ι * swapDiag ι = conjMat (quadratureUnitary ι) := by
  simp [quadratureUnitary, swapDiag, fromBlocks_multiply]

theorem swapDiag_mul_conjTranspose_quadratureUnitary :
    swapDiag ι * (quadratureUnitary ι)ᴴ = conjMat (quadratureUnitary ι)ᴴ := by
  have h := congrArg conjTranspose (quadratureUnitary_mul_swapDiag (ι := ι))
  simpa [conjTranspose_mul, ← conjMat_conjTranspose] using h

end QuadratureUnitary

/-- Quadrature unitary intertwining
$V_\kappa X^\flat V_\iota^\dagger = (V_\iota X V_\kappa^\dagger)^\sharp$. -/
theorem quadratureUnitary_flatAdjoint_conjTranspose [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    quadratureUnitary κ * flatAdjoint X * (quadratureUnitary ι)ᴴ =
      sharpAdjoint (quadratureUnitary ι * X * (quadratureUnitary κ)ᴴ) := by
  have hJκ : quadratureUnitary κ * jDiag κ = (Complex.I • jSymp κ) * quadratureUnitary κ := by
    rw [← quadratureUnitary_jDiag_conjTranspose]; simp [Matrix.mul_assoc]
  have hJι : jDiag ι * (quadratureUnitary ι)ᴴ = (quadratureUnitary ι)ᴴ * (Complex.I • jSymp ι) := by
    rw [← quadratureUnitary_jDiag_conjTranspose]; simp [Matrix.mul_assoc]
  calc quadratureUnitary κ * flatAdjoint X * (quadratureUnitary ι)ᴴ
    _ = ((Complex.I • jSymp κ) * quadratureUnitary κ) * Xᴴ *
        ((quadratureUnitary ι)ᴴ * (Complex.I • jSymp ι)) := by
      rw [← hJκ, ← hJι]; simp only [flatAdjoint, Matrix.mul_assoc]
    _ = sharpAdjoint (quadratureUnitary ι * X * (quadratureUnitary κ)ᴴ) := by
      simp [sharpAdjoint, conjTranspose_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]

/-- A matrix $X$ is doubled-up iff $V_\iota X V_\kappa^\dagger$ is entrywise real. -/
theorem isDoubledUp_iff_conjMat_quadrature [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    IsDoubledUp X ↔ conjMat (quadratureUnitary ι * X * (quadratureUnitary κ)ᴴ) =
      quadratureUnitary ι * X * (quadratureUnitary κ)ᴴ := by
  rw [isDoubledUp_iff_swapDiag_conjMat]
  have hconj : conjMat (quadratureUnitary ι * X * (quadratureUnitary κ)ᴴ) =
      quadratureUnitary ι * (swapDiag ι * conjMat X * swapDiag κ) * (quadratureUnitary κ)ᴴ := by
    rw [conjMat_mul, conjMat_mul, ← quadratureUnitary_mul_swapDiag,
      ← swapDiag_mul_conjTranspose_quadratureUnitary]
    simp only [Matrix.mul_assoc]
  rw [hconj]; refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  simpa [Matrix.mul_assoc] using congrArg ((quadratureUnitary ι)ᴴ * · * quadratureUnitary κ) h

/-- Characterization of Bogoliubov matrices $T$ as matrices whose quadrature transform
$V_\iota T V_\iota^\dagger$ is entrywise real and symplectic. -/
theorem isBogoliubov_iff_isSymplecticMat_and_real [Fintype ι] [DecidableEq ι]
    (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    IsBogoliubov T ↔
      conjMat (quadratureUnitary ι * T * (quadratureUnitary ι)ᴴ) =
        quadratureUnitary ι * T * (quadratureUnitary ι)ᴴ ∧
      IsSymplecticMat (quadratureUnitary ι * T * (quadratureUnitary ι)ᴴ) := by
  rw [isBogoliubov_def, isDoubledUp_iff_conjMat_quadrature, isSymplecticMat_def,
    ← quadratureUnitary_flatAdjoint_conjTranspose]
  refine and_congr_right' ?_
  have hmul : ∀ A B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      (quadratureUnitary ι * A * (quadratureUnitary ι)ᴴ) *
        (quadratureUnitary ι * B * (quadratureUnitary ι)ᴴ) =
        quadratureUnitary ι * (A * B) * (quadratureUnitary ι)ᴴ := fun A B ↦ by
    simp [Matrix.mul_assoc]
  have hinj : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      M = 1 ↔ quadratureUnitary ι * M * (quadratureUnitary ι)ᴴ = 1 := fun M ↦
    ⟨by rintro rfl; simp, fun hM ↦ by
      simpa [Matrix.mul_assoc] using congrArg ((quadratureUnitary ι)ᴴ * · * quadratureUnitary ι) hM⟩
  rw [hmul, hmul, ← hinj (T * flatAdjoint T), ← hinj (flatAdjoint T * T)]

private lemma map_ofReal_re_of_conjMat_eq {M : Matrix m n ℂ} (hM : conjMat M = M) :
    (M.map Complex.re).map Complex.ofReal = M := by
  ext i j
  have hij : star (M i j) = M i j := congr_fun (congr_fun hM i) j
  have him : (M i j).im = 0 := by
    have h := congrArg Complex.im hij; simp at h; linarith
  apply Complex.ext <;> simp [him]

/-- Explicit multiplicative group isomorphism between the Bogoliubov group `BogoliubovMat ι` and
Mathlib's real symplectic group `Matrix.symplecticGroup ι ℝ`. -/
noncomputable def bogoliubovMulEquivSymplecticGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    BogoliubovMat ι ≃* Matrix.symplecticGroup ι ℝ where
  toFun T := ⟨(quadratureUnitary ι * T.1 * (quadratureUnitary ι)ᴴ).map Complex.re, by
    rw [← isRealSymplecticMat_iff_mem_symplecticGroup, isRealSymplecticMat_def]
    rcases (isBogoliubov_iff_isSymplecticMat_and_real T.1).mp T.2 with ⟨hreal, hR, hL⟩
    have hmap := map_ofReal_re_of_conjMat_eq hreal
    have hcoe : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
    have hinj : Function.Injective (Complex.ofRealHom.mapMatrix :
        Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →+* Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := fun A B h ↦ by
      ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)
    refine ⟨hinj ?_, hinj ?_⟩
    · rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hcoe,
        hmap, map_ofReal_realSharpAdjoint, hmap, hR]
    · rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hcoe,
        map_ofReal_realSharpAdjoint, hmap, hL]⟩
  invFun S := ⟨(quadratureUnitary ι)ᴴ * S.1.map Complex.ofReal * quadratureUnitary ι, by
    change IsBogoliubov ((quadratureUnitary ι)ᴴ * S.1.map Complex.ofReal * quadratureUnitary ι)
    rw [isBogoliubov_iff_isSymplecticMat_and_real]
    have hV : quadratureUnitary ι *
        ((quadratureUnitary ι)ᴴ * S.1.map Complex.ofReal * quadratureUnitary ι) *
        (quadratureUnitary ι)ᴴ = S.1.map Complex.ofReal := by simp [Matrix.mul_assoc]
    rw [hV]
    have hS := (isRealSymplecticMat_iff_mem_symplecticGroup S.1).mpr S.2
    have hcoe : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
    refine ⟨by ext i j; simp [conjMat], ?_⟩
    rw [isSymplecticMat_def, ← map_ofReal_realSharpAdjoint, ← hcoe, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, hS.1, hS.2, map_one]
    exact ⟨rfl, rfl⟩⟩
  left_inv T := Subtype.ext <| by
    rcases (isBogoliubov_iff_isSymplecticMat_and_real T.1).mp T.2 with ⟨hreal, _⟩
    change (quadratureUnitary ι)ᴴ *
      ((quadratureUnitary ι * T.1 * (quadratureUnitary ι)ᴴ).map Complex.re).map Complex.ofReal *
      quadratureUnitary ι = T.1
    rw [map_ofReal_re_of_conjMat_eq hreal]
    simp [Matrix.mul_assoc]
  right_inv S := Subtype.ext <| by
    have hV : quadratureUnitary ι *
        ((quadratureUnitary ι)ᴴ * S.1.map Complex.ofReal * quadratureUnitary ι) *
        (quadratureUnitary ι)ᴴ = S.1.map Complex.ofReal := by simp [Matrix.mul_assoc]
    simp only [hV]; ext i j; simp
  map_mul' T₁ T₂ := Subtype.ext <| by
    rcases (isBogoliubov_iff_isSymplecticMat_and_real T₁.1).mp T₁.2 with ⟨hr₁, _⟩
    rcases (isBogoliubov_iff_isSymplecticMat_and_real T₂.1).mp T₂.2 with ⟨hr₂, _⟩
    have hcoe : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
    have hinj : Function.Injective (Complex.ofRealHom.mapMatrix :
        Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →+* Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := fun A B h ↦ by
      ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)
    apply hinj
    have hmul : quadratureUnitary ι * (T₁.1 * T₂.1) * (quadratureUnitary ι)ᴴ =
        (quadratureUnitary ι * T₁.1 * (quadratureUnitary ι)ᴴ) *
          (quadratureUnitary ι * T₂.1 * (quadratureUnitary ι)ᴴ) := by simp [Matrix.mul_assoc]
    rcases (isBogoliubov_iff_isSymplecticMat_and_real (T₁.1 * T₂.1)).mp (T₁.2.mul T₂.2) with
      ⟨hr₁₂, _⟩
    change Complex.ofRealHom.mapMatrix
        ((quadratureUnitary ι * (T₁.1 * T₂.1) * (quadratureUnitary ι)ᴴ).map Complex.re) =
      Complex.ofRealHom.mapMatrix
        (((quadratureUnitary ι * T₁.1 * (quadratureUnitary ι)ᴴ).map Complex.re) *
          ((quadratureUnitary ι * T₂.1 * (quadratureUnitary ι)ᴴ).map Complex.re))
    rw [RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hcoe,
      map_ofReal_re_of_conjMat_eq hr₁₂, map_ofReal_re_of_conjMat_eq hr₁,
      map_ofReal_re_of_conjMat_eq hr₂, hmul]

/-- Block formula for $V_\kappa \Delta(U, V) V_\iota^\dagger$ in real and imaginary parts. -/
theorem quadratureUnitary_doubledUp_conjTranspose [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (U V : Matrix κ ι ℂ) :
    quadratureUnitary κ * doubledUp U V * (quadratureUnitary ι)ᴴ =
      fromBlocks ((U + V).map fun z ↦ (z.re : ℂ)) ((-U + V).map fun z ↦ (z.im : ℂ))
        ((U + V).map fun z ↦ (z.im : ℂ)) ((U - V).map fun z ↦ (z.re : ℂ)) := by
  rw [quadratureUnitary_conjTranspose, quadratureUnitary_def, doubledUp_def,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt_two_mul_self]
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, fromBlocks_smul]
  ext (i | i) (j | j) <;> · apply Complex.ext <;> simp [conjMat]; ring

end Papers.arxiv_2205_04080
