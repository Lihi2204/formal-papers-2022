module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habibul Islam, Anna-Lena Horlemann, "Galois
   Hull Dimensions of Gabidulin Codes", arXiv:2211.05068 (v1), https://arxiv.org/abs/2211.05068.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Trace-Dual Bases, Self-Dual Bases, and Frobenius Moore Matrix Inversion

This module formalizes the finite-field foundation of Section 2 of Islam and Horlemann,
*Galois Hull Dimensions of Gabidulin Codes* (`arXiv:2211.05068v1`):

1. **The $q$-Frobenius automorphism and Frobenius Moore matrices** (`qFrobeniusAlgEquiv`,
   `qFrobeniusEquiv`, `frobeniusVec`, `frobeniusZVec`, `frobeniusMooreMatrix`,
   `squareFrobeniusMooreMatrix`): for a finite base field $K = \mathbb{F}_q$
   ($q = \mathrm{Nat.card}\ K$) and a finite extension field $L = \mathbb{F}_{q^m}$ of degree
   $m = \mathrm{Module.finrank}\ K\ L$, the $q$-power Frobenius map $x \mapsto x^q$ defines a
   $K$-algebra automorphism of $L$ of order dividing $m$, and generates the $k \times m$ and
   $m \times m$ Frobenius Moore matrices with rows $\boldsymbol{\alpha}, \boldsymbol{\alpha}^q,
   \dots, \boldsymbol{\alpha}^{q^{k-1}}$.
2. **Trace-dual and self-dual bases, and Moore matrix two-sided inversion** (`IsDualBasis`,
   `IsSelfDualBasis`, `transpose_squareFrobeniusMooreMatrix_mul`,
   `mul_transpose_squareFrobeniusMooreMatrix_eq_one_of_isDualBasis`): for two bases
   $\boldsymbol{\alpha}, \boldsymbol{\beta}$ of $L$ over $K$, $\boldsymbol{\beta}$ is trace-dual to
   $\boldsymbol{\alpha}$ ($\mathrm{Tr}_{L/K}(\alpha_i \beta_j) = \delta_{i, j}$, uniquely realized
   by `Module.Basis.traceDual`) if and only if $B^\top A = I_m$ and $A B^\top = I_m$, where $A$ and
   $B$ are the $m \times m$ Frobenius Moore matrices of $\boldsymbol{\alpha}$ and
   $\boldsymbol{\beta}$.
3. **Existence of self-dual bases (Lemma 2.1, `\label{lemma exist}`)**
   (`det_squareFrobeniusMooreMatrix_pow_card`, `exists_isSelfDualBasis_iff`,
   `exists_isSelfDualBasis_fintype_iff`): via the cyclic row-shift Frobenius determinant identity
   $(\det A)^q = (-1)^{m-1} \det A$, the characteristic-$2$ orthonormal diagonalization theorem, and
   the finite-field rank-discriminant classification of regular quadratic forms in odd
   characteristic, $L$ admits a self-dual basis over $K$ if and only if $q$ is even or both $q$ and
   $m$ are odd (Seroussi–Lempel 1980; Wan 2003).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_05068

open Module Matrix Polynomial QuadraticMap TauCeti
open scoped Matrix

/-! ### 1. The $q$-Frobenius Automorphism and Coordinatewise Powers -/

section FrobeniusAutomorphism

variable (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]

/-- The $q$-power Frobenius $K$-algebra automorphism $x \mapsto x^{|K|}$ of a finite extension
field $L$ over a finite field $K$. -/
def qFrobeniusAlgEquiv : L ≃ₐ[K] L :=
  let _ := Fintype.ofFinite K
  AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom K L)
    (Finite.injective_iff_bijective.mp (FiniteField.frobeniusAlgHom K L).injective)

@[simp, grind =]
theorem qFrobeniusAlgEquiv_apply (x : L) :
    qFrobeniusAlgEquiv K L x = x ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  change (FiniteField.frobeniusAlgHom K L) x = x ^ Nat.card K
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

theorem qFrobeniusAlgEquiv_pow_apply (r : ℕ) (x : L) :
    (qFrobeniusAlgEquiv K L ^ r) x = x ^ (Nat.card K ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, qFrobeniusAlgEquiv_apply, ← pow_mul, pow_succ]

omit [Finite K] in
private lemma natCard_extension_eq_pow_finrank :
    Nat.card L = Nat.card K ^ Module.finrank K L := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank (K := K) (V := L)

omit [Finite K] in
theorem pow_natCard_pow_finrank (x : L) :
    x ^ (Nat.card K ^ Module.finrank K L) = x := by
  let _ := Fintype.ofFinite L
  rw [← natCard_extension_eq_pow_finrank K L, Nat.card_eq_fintype_card, FiniteField.pow_card]

@[simp]
theorem qFrobeniusAlgEquiv_pow_finrank :
    qFrobeniusAlgEquiv K L ^ Module.finrank K L = 1 := by
  ext x
  rw [qFrobeniusAlgEquiv_pow_apply, pow_natCard_pow_finrank, AlgEquiv.one_apply]

/-- The $\mathbb{Z}$-indexed $e$-th iterate $x \mapsto \sigma_q^e(x)$ of the $q$-Frobenius
automorphism of $L$ over $K$, packaged as a ring automorphism `L ≃+* L` for compatibility with
`RingEquiv.galoisDual`. -/
def qFrobeniusEquiv (e : ℤ) : L ≃+* L :=
  ((qFrobeniusAlgEquiv K L) ^ e).toRingEquiv

@[simp, grind =]
theorem qFrobeniusEquiv_natCast_apply (r : ℕ) (x : L) :
    qFrobeniusEquiv K L (r : ℤ) x = x ^ (Nat.card K ^ r) := by
  change ((qFrobeniusAlgEquiv K L ^ r) x) = _
  exact qFrobeniusAlgEquiv_pow_apply K L r x

theorem qFrobeniusAlgEquiv_zpow_apply_eq_qFrobeniusEquiv (z : ℤ) (x : L) :
    (qFrobeniusAlgEquiv K L ^ z) x = qFrobeniusEquiv K L z x := by
  rfl

@[simp]
theorem qFrobeniusEquiv_zero :
    qFrobeniusEquiv K L 0 = RingEquiv.refl L := by
  ext x
  simp [qFrobeniusEquiv]

theorem qFrobeniusEquiv_add (a b : ℤ) :
    qFrobeniusEquiv K L (a + b) = (qFrobeniusEquiv K L b).trans (qFrobeniusEquiv K L a) := by
  ext x
  change ((qFrobeniusAlgEquiv K L ^ (a + b)) x) =
    (qFrobeniusAlgEquiv K L ^ a) ((qFrobeniusAlgEquiv K L ^ b) x)
  rw [zpow_add, AlgEquiv.mul_apply]

theorem qFrobeniusEquiv_symm (e : ℤ) :
    (qFrobeniusEquiv K L e).symm = qFrobeniusEquiv K L (-e) := by
  ext x
  change ((qFrobeniusAlgEquiv K L ^ e)⁻¹ x) = ((qFrobeniusAlgEquiv K L ^ (-e)) x)
  rw [zpow_neg]

theorem qFrobeniusEquiv_finrank_mul (z : ℤ) :
    qFrobeniusEquiv K L ((Module.finrank K L : ℤ) * z) = RingEquiv.refl L := by
  ext x
  change ((qFrobeniusAlgEquiv K L ^ ((Module.finrank K L : ℤ) * z)) x) = x
  rw [zpow_mul, zpow_natCast, qFrobeniusAlgEquiv_pow_finrank, one_zpow, AlgEquiv.one_apply]

theorem qFrobeniusEquiv_sub_eq_of_le {e : ℕ} (he : e ≤ Module.finrank K L) (r : ℕ) (x : L) :
    qFrobeniusEquiv K L ((r : ℤ) - (e : ℤ)) x =
      (x ^ (Nat.card K ^ r)) ^ (Nat.card K ^ (Module.finrank K L - e)) := by
  have hcast : ((r : ℤ) - (e : ℤ)) + (Module.finrank K L : ℤ) =
      ((r + (Module.finrank K L - e) : ℕ) : ℤ) := by omega
  have hperiod : qFrobeniusEquiv K L (((r : ℤ) - (e : ℤ)) + (Module.finrank K L : ℤ)) x =
      qFrobeniusEquiv K L ((r : ℤ) - (e : ℤ)) x := by
    rw [qFrobeniusEquiv_add]
    have h1 := qFrobeniusEquiv_finrank_mul K L 1
    rw [mul_one] at h1
    simp [h1]
  rw [← hperiod, hcast, qFrobeniusEquiv_natCast_apply, pow_add, pow_mul]

end FrobeniusAutomorphism

/-! ### 2. Coordinatewise Frobenius Maps and Frobenius Moore Matrices -/

section FrobeniusMooreMatrix

variable (K : Type*)

/-- Coordinatewise application of the $q^r$-power map to a tuple
$\boldsymbol{\alpha} : \iota \to L$, sending $(\alpha_j)_{j \in \iota}$ to
$(\alpha_j^{q^r})_{j \in \iota}$ where $q = \mathrm{Nat.card}\ K$. -/
def frobeniusVec {L ι : Type*} [CommRing L] (r : ℕ) (α : ι → L) : ι → L :=
  fun j ↦ α j ^ (Nat.card K ^ r)

@[simp, grind =]
theorem frobeniusVec_apply {L ι : Type*} [CommRing L] (r : ℕ) (α : ι → L) (j : ι) :
    frobeniusVec K r α j = α j ^ (Nat.card K ^ r) := by
  rfl

@[simp]
theorem frobeniusVec_zero {L ι : Type*} [CommRing L] (α : ι → L) :
    frobeniusVec K 0 α = α := by
  ext j
  simp [frobeniusVec]

theorem frobeniusVec_add {L ι : Type*} [CommRing L] (r s : ℕ) (α : ι → L) :
    frobeniusVec K r (frobeniusVec K s α) = frobeniusVec K (s + r) α := by
  ext j
  simp [frobeniusVec, pow_add, pow_mul]

/-- Coordinatewise application of the $\mathbb{Z}$-indexed $q$-Frobenius power $\sigma_q^z$ to a
tuple $\boldsymbol{\alpha} : \iota \to L$. -/
def frobeniusZVec [Field K] [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L]
    (z : ℤ) (α : ι → L) : ι → L :=
  fun j ↦ qFrobeniusEquiv K L z (α j)

@[simp, grind =]
theorem frobeniusZVec_apply [Field K] [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L]
    (z : ℤ) (α : ι → L) (j : ι) :
    frobeniusZVec K z α j = qFrobeniusEquiv K L z (α j) := by
  rfl

@[simp]
theorem frobeniusZVec_natCast [Field K] [Finite K] {L ι : Type*} [Field L] [Finite L]
    [Algebra K L] (r : ℕ) (α : ι → L) :
    frobeniusZVec K (r : ℤ) α = frobeniusVec K r α := by
  ext j
  simp [frobeniusZVec, frobeniusVec]

/-- The $k \times \iota$ Frobenius Moore matrix (Equation (1) of the paper) with rows
$\boldsymbol{\alpha}, \boldsymbol{\alpha}^q, \dots, \boldsymbol{\alpha}^{q^{k-1}}$. -/
def frobeniusMooreMatrix {L ι : Type*} [CommRing L] (α : ι → L) (k : ℕ) :
    Matrix (Fin k) ι L :=
  Matrix.of fun (r : Fin k) (j : ι) ↦ α j ^ (Nat.card K ^ (r : ℕ))

@[simp, grind =]
theorem frobeniusMooreMatrix_apply {L ι : Type*} [CommRing L] (α : ι → L) (k : ℕ)
    (r : Fin k) (j : ι) :
    frobeniusMooreMatrix K α k r j = α j ^ (Nat.card K ^ (r : ℕ)) := by
  rfl

@[simp]
theorem row_frobeniusMooreMatrix {L ι : Type*} [CommRing L] (α : ι → L) (k : ℕ) (r : Fin k) :
    (frobeniusMooreMatrix K α k).row r = frobeniusVec K (r : ℕ) α := by
  rfl

/-- The full $[L : K] \times \iota$ Frobenius Moore matrix $B$ (Section 2, lines 85–90) with rows
$\boldsymbol{\alpha}, \boldsymbol{\alpha}^q, \dots, \boldsymbol{\alpha}^{q^{m-1}}$, where
$m = \mathrm{Module.finrank}\ K\ L$. -/
def squareFrobeniusMooreMatrix [Field K] {L ι : Type*} [Field L] [Algebra K L] (α : ι → L) :
    Matrix (Fin (Module.finrank K L)) ι L :=
  frobeniusMooreMatrix K α (Module.finrank K L)

@[simp, grind =]
theorem squareFrobeniusMooreMatrix_apply [Field K] {L ι : Type*} [Field L] [Algebra K L]
    (α : ι → L) (r : Fin (Module.finrank K L)) (j : ι) :
    squareFrobeniusMooreMatrix K α r j = α j ^ (Nat.card K ^ (r : ℕ)) := by
  rfl

@[simp]
theorem row_squareFrobeniusMooreMatrix [Field K] {L ι : Type*} [Field L] [Algebra K L]
    (α : ι → L) (r : Fin (Module.finrank K L)) :
    (squareFrobeniusMooreMatrix K α).row r = frobeniusVec K (r : ℕ) α := by
  rfl

/-- **Frobenius Moore Gram identity**: for any tuples $\boldsymbol{\alpha} : \iota_1 \to L$ and
$\boldsymbol{\beta} : \iota_2 \to L$ in a finite extension $L / K$, the $(i, j)$-entry of
$A^\top B$ equals $\mathrm{Tr}_{L / K}(\alpha_i \beta_j)$ viewed in $L$. -/
theorem transpose_squareFrobeniusMooreMatrix_mul [Field K] [Finite K] {L ι₁ ι₂ : Type*}
    [Field L] [Finite L] [Algebra K L] (α : ι₁ → L) (β : ι₂ → L) :
    (squareFrobeniusMooreMatrix K α)ᵀ * squareFrobeniusMooreMatrix K β =
      Matrix.of fun i j ↦ algebraMap K L (Algebra.trace K L (α i * β j)) := by
  let _ := Fintype.ofFinite K
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, FiniteField.algebraMap_trace_eq_sum_pow]
  simp only [Matrix.transpose_apply, squareFrobeniusMooreMatrix_apply, ← mul_pow]
  exact Fin.sum_univ_eq_sum_range (fun r ↦ (α i * β j) ^ (Nat.card K ^ r)) (Module.finrank K L)

end FrobeniusMooreMatrix

/-! ### 3. Trace-Dual Bases, Self-Dual Bases, and Moore Matrix Inversion -/

section DualAndSelfDualBasis

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- A $K$-basis $\boldsymbol{\beta}$ of $L$ is a *dual (orthogonal) basis* of a $K$-basis
$\boldsymbol{\alpha}$ of $L$ (Section 2, line 78) if
$\mathrm{Tr}_{L/K}(\alpha_i \beta_j) = \delta_{i, j}$ for all $i, j \in \iota$. -/
def IsDualBasis [DecidableEq ι] (α β : Module.Basis ι K L) : Prop :=
  ∀ i j : ι, Algebra.trace K L (α i * β j) = if i = j then 1 else 0

@[simp, grind =]
theorem isDualBasis_iff [DecidableEq ι] {α β : Module.Basis ι K L} :
    IsDualBasis α β ↔ ∀ i j : ι, Algebra.trace K L (α i * β j) = if i = j then 1 else 0 :=
  Iff.rfl

theorem IsDualBasis.symm [DecidableEq ι] {α β : Module.Basis ι K L} (h : IsDualBasis α β) :
    IsDualBasis β α := by
  intro i j
  simpa [mul_comm, eq_comm] using h j i

/-- For any finite $K$-basis $\boldsymbol{\alpha}$ of $L$, Mathlib's `Module.Basis.traceDual` is
a dual basis to $\boldsymbol{\alpha}$. -/
theorem isDualBasis_traceDual [Finite K] [Finite L] [Finite ι] [DecidableEq ι]
    (α : Module.Basis ι K L) :
    IsDualBasis α α.traceDual := by
  let _ := Fintype.ofFinite K
  have : FiniteDimensional K L := Module.Finite.of_finite
  intro i j
  exact α.trace_mul_traceDual i j

/-- **Uniqueness of the trace-dual basis** (Section 2, line 85): $\boldsymbol{\beta}$ is a dual
basis to $\boldsymbol{\alpha}$ if and only if
$\boldsymbol{\beta} = \boldsymbol{\alpha}.\mathrm{traceDual}$. -/
theorem isDualBasis_iff_eq_traceDual [Finite K] [Finite L] [Finite ι] [DecidableEq ι]
    (α β : Module.Basis ι K L) :
    IsDualBasis α β ↔ β = α.traceDual := by
  let _ := Fintype.ofFinite K
  have : FiniteDimensional K L := Module.Finite.of_finite
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isDualBasis_traceDual α⟩
  ext j
  apply α.traceDual.repr.injective
  ext i
  rw [α.traceDual_repr_apply, α.traceDual_repr_apply, Algebra.traceForm_apply,
    Algebra.traceForm_apply, mul_comm (β j) (α i), mul_comm (α.traceDual j) (α i),
    h i j, (isDualBasis_traceDual α) i j]

/-- **Matrix characterization of dual bases** ($B^\top G = I$, Section 2, line 90):
$\boldsymbol{\beta}$ is a dual basis to $\boldsymbol{\alpha}$ if and only if
$B^\top A = I$ where $A$ and $B$ are the Frobenius Moore matrices of $\boldsymbol{\alpha}$ and
$\boldsymbol{\beta}$. -/
theorem isDualBasis_iff_transpose_mul_eq_one [Finite K] [Finite L] [DecidableEq ι]
    (α β : Module.Basis ι K L) :
    IsDualBasis α β ↔
      (squareFrobeniusMooreMatrix K β)ᵀ * squareFrobeniusMooreMatrix K α = 1 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one, isDualBasis_iff, transpose_squareFrobeniusMooreMatrix_mul,
    ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

/-- **Two-sided Moore matrix inversion** ($G B^\top = I$, Section 2, line 90): when
$\boldsymbol{\beta}$ is the dual basis to $\boldsymbol{\alpha}$, $A B^\top = I_m$. -/
theorem mul_transpose_squareFrobeniusMooreMatrix_eq_one_of_isDualBasis
    [Finite K] [Finite L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) :
    squareFrobeniusMooreMatrix K α * (squareFrobeniusMooreMatrix K β)ᵀ = 1 := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hcard : Fintype.card (Fin (Module.finrank K L)) = Fintype.card ι := by
    rw [Fintype.card_fin, Module.finrank_eq_card_basis α]
  let e : Fin (Module.finrank K L) ≃ ι := Fintype.equivOfCardEq hcard
  have h1 : (squareFrobeniusMooreMatrix K α)ᵀ * squareFrobeniusMooreMatrix K β = 1 :=
    (isDualBasis_iff_transpose_mul_eq_one β α).mp h.symm
  have h2 : (squareFrobeniusMooreMatrix K β)ᵀ * squareFrobeniusMooreMatrix K α = 1 :=
    (isDualBasis_iff_transpose_mul_eq_one α β).mp h
  let A : Matrix (Fin (Module.finrank K L)) (Fin (Module.finrank K L)) L :=
    (squareFrobeniusMooreMatrix K α).submatrix id e
  let B : Matrix (Fin (Module.finrank K L)) (Fin (Module.finrank K L)) L :=
    (squareFrobeniusMooreMatrix K β)ᵀ.submatrix e id
  have hBA : B * A = 1 := by
    ext r s
    have hentry := congrFun (congrFun h2 (e r)) (e s)
    simpa [B, A, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hentry
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  ext r s
  have hentry := congrFun (congrFun hAB r) s
  have hsum : ∑ k : Fin (Module.finrank K L), A r k * B k s =
      ∑ i : ι, squareFrobeniusMooreMatrix K α r i * (squareFrobeniusMooreMatrix K β)ᵀ i s :=
    Equiv.sum_comp e fun i ↦
      squareFrobeniusMooreMatrix K α r i * (squareFrobeniusMooreMatrix K β)ᵀ i s
  simpa [Matrix.mul_apply, hsum] using hentry

/-- For dual bases $\boldsymbol{\alpha}$ and $\boldsymbol{\beta}$, the rows of their full Frobenius
Moore matrices satisfy
$\boldsymbol{\alpha}^{q^r} \cdot \boldsymbol{\beta}^{q^s} = \delta_{r, s}$. -/
theorem dotProduct_frobeniusVec_of_isDualBasis [Finite K] [Finite L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) (r s : Fin (Module.finrank K L)) :
    frobeniusVec K (r : ℕ) α ⬝ᵥ frobeniusVec K (s : ℕ) β = if r = s then 1 else 0 := by
  have hmul := congrFun (congrFun
    (mul_transpose_squareFrobeniusMooreMatrix_eq_one_of_isDualBasis h) r) s
  simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, squareFrobeniusMooreMatrix,
    frobeniusVec] using hmul

/-- A $K$-basis $\boldsymbol{\alpha}$ of $L$ is a *self-dual basis* (Section 2, line 78) if it is
its own dual basis, i.e., $\mathrm{Tr}_{L/K}(\alpha_i \alpha_j) = \delta_{i, j}$ for all
$i, j \in \iota$. -/
def IsSelfDualBasis [DecidableEq ι] (α : Module.Basis ι K L) : Prop :=
  IsDualBasis α α

theorem isSelfDualBasis_def [DecidableEq ι] (α : Module.Basis ι K L) :
    IsSelfDualBasis α ↔ IsDualBasis α α :=
  Iff.rfl

theorem IsSelfDualBasis.isDualBasis [DecidableEq ι] {α : Module.Basis ι K L}
    (h : IsSelfDualBasis α) : IsDualBasis α α :=
  h

@[simp, grind =]
theorem isSelfDualBasis_iff [DecidableEq ι] {α : Module.Basis ι K L} :
    IsSelfDualBasis α ↔ ∀ i j : ι, Algebra.trace K L (α i * α j) = if i = j then 1 else 0 :=
  Iff.rfl

theorem isSelfDualBasis_iff_traceMatrix_eq_one [DecidableEq ι] (α : Module.Basis ι K L) :
    IsSelfDualBasis α ↔ Algebra.traceMatrix K α = 1 := by
  rw [isSelfDualBasis_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.one_apply]

theorem toMatrix_traceForm_eq_traceMatrix [Fintype ι] [DecidableEq ι]
    (α : Module.Basis ι K L) :
    LinearMap.BilinForm.toMatrix α (Algebra.traceForm K L) = Algebra.traceMatrix K α := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Algebra.traceMatrix_apply]

theorem isSelfDualBasis_iff_toMatrix_traceForm_eq_one [Fintype ι] [DecidableEq ι]
    (α : Module.Basis ι K L) :
    IsSelfDualBasis α ↔ LinearMap.BilinForm.toMatrix α (Algebra.traceForm K L) = 1 := by
  rw [toMatrix_traceForm_eq_traceMatrix, isSelfDualBasis_iff_traceMatrix_eq_one]

theorem isSelfDualBasis_iff_eq_traceDual [Finite K] [Finite L] [Finite ι] [DecidableEq ι]
    (α : Module.Basis ι K L) :
    IsSelfDualBasis α ↔ α = α.traceDual :=
  isDualBasis_iff_eq_traceDual α α

theorem isSelfDualBasis_iff_transpose_mul_eq_one [Finite K] [Finite L] [DecidableEq ι]
    (α : Module.Basis ι K L) :
    IsSelfDualBasis α ↔
      (squareFrobeniusMooreMatrix K α)ᵀ * squareFrobeniusMooreMatrix K α = 1 :=
  isDualBasis_iff_transpose_mul_eq_one α α

theorem isSelfDualBasis_iff_mul_transpose_eq_one [Finite K] [Finite L] [Fintype ι] [DecidableEq ι]
    (α : Module.Basis ι K L) :
    IsSelfDualBasis α ↔
      squareFrobeniusMooreMatrix K α * (squareFrobeniusMooreMatrix K α)ᵀ = 1 := by
  refine ⟨mul_transpose_squareFrobeniusMooreMatrix_eq_one_of_isDualBasis, fun h ↦ ?_⟩
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hcard : Fintype.card (Fin (Module.finrank K L)) = Fintype.card ι := by
    rw [Fintype.card_fin, Module.finrank_eq_card_basis α]
  let e : Fin (Module.finrank K L) ≃ ι := Fintype.equivOfCardEq hcard
  let A : Matrix (Fin (Module.finrank K L)) (Fin (Module.finrank K L)) L :=
    (squareFrobeniusMooreMatrix K α).submatrix id e
  have hAA : A * Aᵀ = 1 := by
    ext r s
    have hsum : ∑ k : Fin (Module.finrank K L), A r k * Aᵀ k s =
        ∑ i : ι, squareFrobeniusMooreMatrix K α r i * (squareFrobeniusMooreMatrix K α)ᵀ i s :=
      Equiv.sum_comp e fun i ↦
        squareFrobeniusMooreMatrix K α r i * (squareFrobeniusMooreMatrix K α)ᵀ i s
    rw [Matrix.mul_apply, hsum, ← Matrix.mul_apply, h]
  have hAtA : Aᵀ * A = 1 := mul_eq_one_comm.mp hAA
  rw [isSelfDualBasis_iff_transpose_mul_eq_one]
  ext i j
  have hentry := congrFun (congrFun hAtA (e.symm i)) (e.symm j)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry ⊢
  simpa [A, e.symm.injective.eq_iff] using hentry

end DualAndSelfDualBasis

/-! ### 4. Frobenius Moore Determinant Shift and Lemma 2.1 (Existence of Self-Dual Bases) -/

section ExistenceOfSelfDualBasis

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

private lemma finrank_pos_of_field [Finite L] : 0 < Module.finrank K L := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  exact Module.finrank_pos

private lemma map_frobenius_frobeniusMooreMatrix_of_pow_eq [Fintype K] {m : ℕ}
    (α : Fin m → L) (hα : ∀ j, α j ^ (Nat.card K ^ m) = α j) :
    (frobeniusMooreMatrix K α m).map (FiniteField.frobeniusAlgHom K L) =
      (frobeniusMooreMatrix K α m).submatrix (finRotate m) id := by
  cases m with
  | zero =>
    ext r
    exact r.elim0
  | succ n =>
    ext r j
    simp only [Matrix.map_apply, FiniteField.coe_frobeniusAlgHom, Matrix.submatrix_apply, id_eq,
      frobeniusMooreMatrix_apply, ← Nat.card_eq_fintype_card, ← pow_mul]
    rw [show Nat.card K ^ (r : ℕ) * Nat.card K = Nat.card K ^ ((r : ℕ) + 1) by rw [pow_succ],
      coe_finRotate]
    by_cases hlast : r = Fin.last n
    · rw [ite_eq_left hlast, pow_zero, pow_one]
      have hr : (r : ℕ) + 1 = n + 1 := by
        rw [hlast]
        rfl
      rw [hr, hα j]
    · rw [ite_eq_right hlast]

/-- Applying the $q$-Frobenius endomorphism entrywise to a square Frobenius Moore matrix cyclically
permutes its rows via `finRotate (Module.finrank K L)`. -/
theorem map_frobenius_squareFrobeniusMooreMatrix [Fintype K] [Finite L]
    (α : Fin (Module.finrank K L) → L) :
    (squareFrobeniusMooreMatrix K α).map (FiniteField.frobeniusAlgHom K L) =
      (squareFrobeniusMooreMatrix K α).submatrix (finRotate (Module.finrank K L)) id :=
  map_frobenius_frobeniusMooreMatrix_of_pow_eq K L α fun j ↦ pow_natCard_pow_finrank K L (α j)

/-- **Cyclic row-shift Frobenius determinant identity**: for any tuple
$\boldsymbol{\alpha} : \mathrm{Fin}\ m \to L$ ($m = [L : K]$), the determinant of its square
Frobenius Moore matrix satisfies $(\det A)^q = (-1)^{m - 1} \det A$. -/
theorem det_squareFrobeniusMooreMatrix_pow_card [Finite K] [Finite L]
    (α : Fin (Module.finrank K L) → L) :
    (squareFrobeniusMooreMatrix K α).det ^ Nat.card K =
      (-1 : L) ^ (Module.finrank K L - 1) * (squareFrobeniusMooreMatrix K α).det := by
  let _ := Fintype.ofFinite K
  have hcast :
      (((Equiv.Perm.sign (finRotate (Module.finrank K L)) : ℤˣ) : ℤ) : L) =
        (-1 : L) ^ (Module.finrank K L - 1) := by
    rw [sign_finRotate, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  calc (squareFrobeniusMooreMatrix K α).det ^ Nat.card K
      = (FiniteField.frobeniusAlgHom K L) (squareFrobeniusMooreMatrix K α).det := by
        rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
    _ = ((squareFrobeniusMooreMatrix K α).map
          (FiniteField.frobeniusAlgHom K L).toRingHom).det :=
        RingHom.map_det (FiniteField.frobeniusAlgHom K L).toRingHom
          (squareFrobeniusMooreMatrix K α)
    _ = ((squareFrobeniusMooreMatrix K α).submatrix
          (finRotate (Module.finrank K L)) id).det := by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_frobenius_squareFrobeniusMooreMatrix K L α]
    _ = (((Equiv.Perm.sign (finRotate (Module.finrank K L)) : ℤˣ) : ℤ) : L) *
          (squareFrobeniusMooreMatrix K α).det :=
        Matrix.det_permute (finRotate (Module.finrank K L)) (squareFrobeniusMooreMatrix K α)
    _ = (-1 : L) ^ (Module.finrank K L - 1) * (squareFrobeniusMooreMatrix K α).det := by
        rw [hcast]

/-- An element $x \in L$ is fixed by the $q$-Frobenius ($x^q = x$) if and only if it belongs to the
base field $K$ (`Set.range (algebraMap K L)`). -/
theorem pow_natCard_eq_self_iff_mem_range_algebraMap [Finite K] (x : L) :
    x ^ Nat.card K = x ↔ x ∈ Set.range (algebraMap K L) := by
  let _ := Fintype.ofFinite K
  refine ⟨fun hx ↦ ?_, ?_⟩
  · classical
    let P : L[X] := X ^ Fintype.card K - X
    have hP_deg : P.natDegree = Fintype.card K := by
      dsimp [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (Fintype.card K)
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact Fintype.one_lt_card
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have := Fintype.one_lt_card (α := K)
      rw [← hP_deg, h0, Polynomial.natDegree_zero] at this
      omega
    let S : Finset L := Finset.univ.image (algebraMap K L)
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, -, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, ← map_pow, FiniteField.pow_card]
    have hS_card : S.card = Fintype.card K := by
      rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
    have hroots_card : P.roots.toFinset.card ≤ Fintype.card K :=
      (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg.le)
    have hEq : S = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (hroots_card.trans_eq hS_card.symm)
    have hx_mem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      rw [Nat.card_eq_fintype_card] at hx
      simp [P, hx]
    rw [← hEq] at hx_mem
    rcases Finset.mem_image.mp hx_mem with ⟨c, -, hcx⟩
    exact ⟨c, hcx⟩
  · rintro ⟨c, rfl⟩
    rw [Nat.card_eq_fintype_card, ← map_pow, FiniteField.pow_card]

private lemma det_squareFrobeniusMooreMatrix_ne_zero [Finite K] [Finite L]
    (α : Module.Basis (Fin (Module.finrank K L)) K L) :
    (squareFrobeniusMooreMatrix K α).det ≠ 0 := by
  have h1 := mul_transpose_squareFrobeniusMooreMatrix_eq_one_of_isDualBasis
    (isDualBasis_traceDual α)
  have hdet := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

private lemma isSquare_of_charP_two {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F) :
    IsSquare a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(frobeniusEquiv F 2).symm a, ?_⟩
  rw [← _root_.sq]
  exact ((frobeniusEquiv F 2).apply_symm_apply a).symm

private lemma even_natCard_iff_charP_two [Finite K] :
    Even (Nat.card K) ↔ CharP K 2 := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  obtain ⟨p, hcharP, n, hp, hcard⟩ := FiniteField.card' K
  rw [hcard, Nat.even_pow' n.ne_zero, hp.even_iff]
  exact ⟨fun hp2 ↦ hp2 ▸ hcharP, fun h2 ↦ CharP.eq K hcharP h2⟩

private lemma even_natCard_iff_two_eq_zero [Finite K] :
    Even (Nat.card K) ↔ (2 : K) = 0 := by
  let _ := Fintype.ofFinite K
  rw [even_natCard_iff_charP_two]
  refine ⟨fun h ↦ @CharP.cast_eq_zero K _ 2 h, fun h2 ↦ ?_⟩
  obtain ⟨p, hcharP, _, hp, _⟩ := FiniteField.card' K
  have hdvd : p ∣ 2 := by
    rw [← @CharP.cast_eq_zero_iff K _ p hcharP 2]
    exact_mod_cast h2
  have hp2 : p = 2 := ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp hdvd).symm
  exact hp2 ▸ hcharP

private lemma not_isAlt_traceForm [Finite K] [Finite L] :
    ¬ (Algebra.traceForm K L).IsAlt := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite L
  have : FiniteDimensional K L := Module.Finite.of_finite
  intro halt
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement K L
  have htr_ne : Algebra.trace K L α ≠ 0 := hα.trace_ne_zero
  by_cases heven : Even (Nat.card K)
  · have h2K : (2 : K) = 0 := (even_natCard_iff_two_eq_zero K).mp heven
    have h2L : (2 : L) = 0 := by
      rw [← map_ofNat (algebraMap K L) 2, h2K, map_zero]
    have hevenL : Even (Nat.card L) := (even_natCard_iff_two_eq_zero L).mpr h2L
    have : CharP L 2 := (even_natCard_iff_charP_two L).mp hevenL
    obtain ⟨x, hx⟩ := isSquare_of_charP_two α
    have hself : Algebra.traceForm K L x x = 0 := halt x
    rw [Algebra.traceForm_apply, ← hx] at hself
    exact htr_ne hself
  · have h2 : (2 : K) ≠ 0 := (even_natCard_iff_two_eq_zero K).not.mp heven
    have hself : Algebra.traceForm K L 1 α = 0 := by
      have h1 : Algebra.traceForm K L (1 + α) (1 + α) = 0 := halt (1 + α)
      have h00 : Algebra.traceForm K L 1 1 = 0 := halt 1
      have h11 : Algebra.traceForm K L α α = 0 := halt α
      have hsymm : Algebra.traceForm K L α 1 = Algebra.traceForm K L 1 α :=
        (Algebra.traceForm_isSymm K).eq α 1
      simp only [map_add, LinearMap.add_apply, h00, h11, hsymm, add_zero, zero_add] at h1
      rw [← two_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left h2
    rw [Algebra.traceForm_apply, one_mul] at hself
    exact htr_ne hself

/-- In even characteristic (`Even (Nat.card K)`), $L$ admits a self-dual basis over $K$. -/
theorem exists_isSelfDualBasis_of_even_natCard [Finite K] [Finite L]
    (heven : Even (Nat.card K)) :
    ∃ α : Module.Basis (Fin (Module.finrank K L)) K L, IsSelfDualBasis α := by
  let _ := Fintype.ofFinite K
  have : FiniteDimensional K L := Module.Finite.of_finite
  have : CharP K 2 := (even_natCard_iff_charP_two K).mp heven
  have hsq : ∀ a : K, IsSquare a := isSquare_of_charP_two
  have hsymm : (Algebra.traceForm K L).IsSymm := Algebra.traceForm_isSymm K
  have hnd : (Algebra.traceForm K L).Nondegenerate := traceForm_nondegenerate K L
  have halt : (Algebra.traceForm K L).IsAlt → Algebra.traceForm K L = 0 :=
    fun h ↦ (not_isAlt_traceForm K L h).elim
  obtain ⟨α, hα⟩ := hsymm.exists_basis_toMatrix_eq_one hsq hnd halt
  exact ⟨α, (isSelfDualBasis_iff_toMatrix_traceForm_eq_one α).mpr hα⟩

/-- When $m = \mathrm{Module.finrank}\ K\ L$ is odd, the determinant of `Algebra.traceMatrix K α`
is a square in $K$ for every $K$-basis $\boldsymbol{\alpha}$ of $L$. -/
theorem isSquare_det_traceMatrix_of_odd_finrank [Finite K] [Finite L]
    (hodd_m : Odd (Module.finrank K L))
    (α : Module.Basis (Fin (Module.finrank K L)) K L) :
    IsSquare (Algebra.traceMatrix K α).det := by
  have hpow := det_squareFrobeniusMooreMatrix_pow_card K L α
  obtain ⟨k, hk⟩ := hodd_m
  have hsign : (-1 : L) ^ (Module.finrank K L - 1) = 1 := by
    rw [hk, Nat.add_sub_cancel]
    exact Even.neg_one_pow ⟨k, by ring⟩
  rw [hsign, one_mul] at hpow
  obtain ⟨c, hc⟩ := (pow_natCard_eq_self_iff_mem_range_algebraMap K L _).mp hpow
  have hgram : (squareFrobeniusMooreMatrix K α)ᵀ * squareFrobeniusMooreMatrix K α =
      (Algebra.traceMatrix K α).map (algebraMap K L) := by
    rw [transpose_squareFrobeniusMooreMatrix_mul]
    ext i j
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  have hdet := congrArg Matrix.det hgram
  have hmap_det : ((Algebra.traceMatrix K α).map (algebraMap K L)).det =
      algebraMap K L (Algebra.traceMatrix K α).det :=
    (RingHom.map_det (algebraMap K L) (Algebra.traceMatrix K α)).symm
  rw [Matrix.det_mul, Matrix.det_transpose, hmap_det, ← hc, ← map_mul] at hdet
  exact ⟨c, (algebraMap K L).injective hdet.symm⟩

/-- When $q = \mathrm{Nat.card}\ K$ and $m = \mathrm{Module.finrank}\ K\ L$ are both odd,
$L$ admits a self-dual basis over $K$. -/
theorem exists_isSelfDualBasis_of_odd_natCard_of_odd_finrank [Finite K] [Finite L]
    (hodd_q : Odd (Nat.card K)) (hodd_m : Odd (Module.finrank K L)) :
    ∃ α : Module.Basis (Fin (Module.finrank K L)) K L, IsSelfDualBasis α := by
  let _ := Fintype.ofFinite K
  have : FiniteDimensional K L := Module.Finite.of_finite
  have h2 : (2 : K) ≠ 0 :=
    (even_natCard_iff_two_eq_zero K).not.mp (Nat.not_even_iff_odd.mpr hodd_q)
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let m := Module.finrank K L
  let B : LinearMap.BilinForm K L := Algebra.traceForm K L
  have hB_symm : B.IsSymm := Algebra.traceForm_isSymm K
  have hB_nd : B.Nondegenerate := traceForm_nondegenerate K L
  let B_std : LinearMap.BilinForm K (Fin m → K) :=
    Matrix.toBilin' (1 : Matrix (Fin m) (Fin m) K)
  have hB_std_symm : B_std.IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mpr Matrix.isSymm_one
  have hB_std_nd : B_std.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, Matrix.det_one]
    exact one_ne_zero
  let Q₁ : QuadraticForm K L := B.toQuadraticMap
  let Q₂ : QuadraticForm K (Fin m → K) := B_std.toQuadraticMap
  have hQ₁_assoc : QuadraticMap.associated Q₁ = B :=
    QuadraticMap.associated_left_inverse K hB_symm.eq
  have hQ₂_assoc : QuadraticMap.associated Q₂ = B_std :=
    QuadraticMap.associated_left_inverse K hB_std_symm.eq
  have hQ₁_nd : Q₁.Nondegenerate :=
    QuadraticMap.nondegenerate_associated_iff.mp (hQ₁_assoc.symm ▸ hB_nd)
  have hQ₂_nd : Q₂.Nondegenerate :=
    QuadraticMap.nondegenerate_associated_iff.mp (hQ₂_assoc.symm ▸ hB_std_nd)
  let b₀ : Module.Basis (Fin m) K L := Module.finBasis K L
  have hQB_det : Q₁.discr b₀ = (Algebra.traceMatrix K b₀).det := by
    change (LinearMap.BilinForm.toMatrix b₀ (QuadraticMap.associated Q₁)).det = _
    rw [hQ₁_assoc, toMatrix_traceForm_eq_traceMatrix]
  have hdet_ne : (Algebra.traceMatrix K b₀).det ≠ 0 := by
    rw [← toMatrix_traceForm_eq_traceMatrix]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b₀).mp hB_nd
  let u₁ : Kˣ := Units.mk0 (Algebra.traceMatrix K b₀).det hdet_ne
  have hdiscr₁ : RegularFormClass.discr (formClass Q₁ hQ₁_nd) = 0 := by
    rw [discr_formClass_eq_squareClass Q₁ hQ₁_nd b₀ (u := u₁) hQB_det.symm,
      squareClass_eq_zero_iff, ← Units.isSquare_coe_iff]
    exact isSquare_det_traceMatrix_of_odd_finrank K L hodd_m b₀
  let b_std : Module.Basis (Fin m) K (Fin m → K) := Pi.basisFun K (Fin m)
  have hQB_std_det : Q₂.discr b_std = ((1 : Kˣ) : K) := by
    change (LinearMap.BilinForm.toMatrix b_std (QuadraticMap.associated Q₂)).det = _
    rw [hQ₂_assoc, LinearMap.BilinForm.toMatrix_basisFun,
      LinearMap.BilinForm.toMatrix'_toBilin', Matrix.det_one, Units.val_one]
  have hdiscr₂ : RegularFormClass.discr (formClass Q₂ hQ₂_nd) = 0 := by
    rw [discr_formClass_eq_squareClass Q₂ hQ₂_nd b_std
      (u := 1) hQB_std_det.symm, squareClass_one]
  have hQ_equiv : Q₁.Equivalent Q₂ :=
    (QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite
      Q₁ hQ₁_nd Q₂ hQ₂_nd).mpr
      ⟨(Module.finrank_fin_fun K).symm, hdiscr₁.trans hdiscr₂.symm⟩
  have hB_equiv : B.Equivalent B_std :=
    (hB_symm.equivalent_iff_toQuadraticMap_equivalent hB_std_symm
      (IsUnit.mem_nonZeroDivisors (Ne.isUnit h2))).mpr hQ_equiv
  obtain ⟨f⟩ := hB_equiv.symm
  let α : Module.Basis (Fin m) K L := b_std.map f.toLinearEquiv
  refine ⟨α, (isSelfDualBasis_iff_toMatrix_traceForm_eq_one α).mpr ?_⟩
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_apply]
  change B (f (b_std i)) (f (b_std j)) = (1 : Matrix (Fin m) (Fin m) K) i j
  rw [f.map_app, ← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_basisFun,
    LinearMap.BilinForm.toMatrix'_toBilin']

/-- **Lemma 2.1 (`\label{lemma exist}` of `arXiv:2211.05068v1`)**: The vector space
$\mathbb{F}_{q^m}$ over $\mathbb{F}_q$ has a self-dual basis if and only if $q$ is even or both
$q$ and $m$ are odd. -/
theorem exists_isSelfDualBasis_iff [Finite K] [Finite L] :
    (∃ α : Module.Basis (Fin (Module.finrank K L)) K L, IsSelfDualBasis α) ↔
      Even (Nat.card K) ∨ (Odd (Nat.card K) ∧ Odd (Module.finrank K L)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα⟩
    by_cases heven : Even (Nat.card K)
    · exact Or.inl heven
    · right
      refine ⟨Nat.not_even_iff_odd.mp heven, ?_⟩
      by_contra hnot_odd
      have heven_m : Even (Module.finrank K L) := Nat.not_odd_iff_even.mp hnot_odd
      have hm_pos : 0 < Module.finrank K L := finrank_pos_of_field K L
      have hodd_pred : Odd (Module.finrank K L - 1) := by
        rcases heven_m with ⟨k, hk⟩
        have hk_pos : 0 < k := by omega
        exact ⟨k - 1, by omega⟩
      have hgram := (isSelfDualBasis_iff_transpose_mul_eq_one α).mp hα
      have hdet_sq : (squareFrobeniusMooreMatrix K α).det ^ 2 = 1 := by
        have h := congrArg Matrix.det hgram
        rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← _root_.sq] at h
      have hdet_pow : (squareFrobeniusMooreMatrix K α).det ^ Nat.card K =
          (squareFrobeniusMooreMatrix K α).det := by
        rcases sq_eq_one_iff.mp hdet_sq with h1 | hneg1
        · rw [h1, one_pow]
        · rw [hneg1, Odd.neg_one_pow (Nat.not_even_iff_odd.mp heven)]
      have hshift := det_squareFrobeniusMooreMatrix_pow_card K L α
      rw [hdet_pow, Odd.neg_one_pow hodd_pred, neg_one_mul] at hshift
      have h2det : (2 : L) * (squareFrobeniusMooreMatrix K α).det = 0 := by
        linear_combination hshift
      have h2L : (2 : L) = 0 :=
        (mul_eq_zero.mp h2det).resolve_right (det_squareFrobeniusMooreMatrix_ne_zero K L α)
      have h2K : (2 : K) = 0 := by
        apply (algebraMap K L).injective
        rw [map_ofNat, map_zero, h2L]
      exact heven ((even_natCard_iff_two_eq_zero K).mpr h2K)
  · rintro (heven | ⟨hodd_q, hodd_m⟩)
    · exact exists_isSelfDualBasis_of_even_natCard K L heven
    · exact exists_isSelfDualBasis_of_odd_natCard_of_odd_finrank K L hodd_q hodd_m

/-- Arbitrary finite-index version of **Lemma 2.1 (`\label{lemma exist}`)**: for any finite index
type $\iota$ of cardinality $[L : K]$, a self-dual basis
$\boldsymbol{\alpha} : \mathrm{Basis}\ \iota\ K\ L$ exists if and only if $q$ is even or both
$q$ and $m$ are odd. -/
theorem exists_isSelfDualBasis_fintype_iff [Finite K] [Finite L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = Module.finrank K L) :
    (∃ α : Module.Basis ι K L, IsSelfDualBasis α) ↔
      Even (Nat.card K) ∨ (Odd (Nat.card K) ∧ Odd (Module.finrank K L)) := by
  have hcard : Fintype.card ι = Fintype.card (Fin (Module.finrank K L)) := by
    rw [hι, Fintype.card_fin]
  let e : Fin (Module.finrank K L) ≃ ι := (Fintype.equivOfCardEq hcard).symm
  rw [← exists_isSelfDualBasis_iff K L]
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨α.reindex e.symm, fun i j ↦ ?_⟩,
    fun ⟨α, hα⟩ ↦ ⟨α.reindex e, fun i j ↦ ?_⟩⟩
  · simpa [e.symm.injective.eq_iff] using hα (e i) (e j)
  · simpa [e.injective.eq_iff] using hα (e.symm i) (e.symm j)

end ExistenceOfSelfDualBasis

end Papers.arxiv_2211_05068
