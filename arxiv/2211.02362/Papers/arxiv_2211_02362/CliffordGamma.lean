module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Clifford Gamma Matrices and Reality Split

Formalizes the Pauli tensor-product spinor space, the `4 × 4` Dirac matrices `γ₁, …, γ₅`,
the six `8 × 8` Hermitian Clifford gamma matrices `Γ₁, …, Γ₆`, their universal Clifford
algebra representation, and the pseudo-real / real split `Υᵢ = Γ_{2i-1}`, `Λᵢ = Γ_{2i}` from
Section 2.1 of L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological matter and
fractional chiral states* (`arXiv:2211.02362v1`).

## Main declarations

- `SpinorIdx`, `finEightEquiv`, `SpinorVec`, `SpinorSpace`: 8-component tensor spinor carrier.
- `matConj`: entrywise complex conjugation `K = (·)^*` on complex matrices.
- `pauliMat`: the identity and Pauli matrices `σ₀, σ₁, σ₂, σ₃` via `TauCeti.pauli`.
- `smallGamma`: the five `4 × 4` Hermitian Dirac matrices `γ₁, …, γ₅`.
- `gamma`, `gammaLin`, `gammaCliffordHom`: the six `8 × 8` Hermitian Clifford matrices `Γ₁, …, Γ₆`
  and the induced algebra homomorphism from `CliffordAlgebra (QuadraticForm.ofRealInner _)`.
- `upsilon`, `lambda`: the pseudo-real (`Υᵢ = Γ_{2i-1}`) and real (`Λᵢ = Γ_{2i}`) split.

## Source correspondence

- `1Manuscript.tex`: Section 2.1.1, eqs. `(27)` and `(fl)`.

## Formalization notes

See Papers/arxiv-2211.02362/README.md (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex
open scoped ComplexConjugate Kronecker

/-- Tensor-product spinor index `(ϱ, τ, σ) ∈ Fin 2 × Fin 2 × Fin 2` for 8-band models. -/
abbrev SpinorIdx : Type := Fin 2 × Fin 2 × Fin 2

/-- Explicit bijection identifying `SpinorIdx` with `Fin 8`. -/
def finEightEquiv : SpinorIdx ≃ Fin 8 :=
  (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv)

/-- `SpinorIdx` has cardinality `8`. -/
theorem card_spinorIdx : Fintype.card SpinorIdx = 8 := by decide

/-- Eight-component complex spinor vector. -/
abbrev SpinorVec : Type := SpinorIdx → ℂ

/-- Eight-dimensional Hilbert space of complex spinors. -/
abbrev SpinorSpace : Type := EuclideanSpace ℂ SpinorIdx

/-- Entrywise complex conjugation `K = (·)^*` of a complex matrix. -/
def matConj {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A.map star

/-- Entrywise formula for `matConj`. -/
@[simp]
theorem matConj_apply {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    matConj A i j = star (A i j) := by rfl

/-- `matConj` distributes over matrix addition. -/
@[simp]
theorem matConj_add {m n : Type*} (A B : Matrix m n ℂ) :
    matConj (A + B) = matConj A + matConj B := by
  ext i j; simp [matConj]

/-- `matConj` acts by conjugate scalar multiplication. -/
@[simp]
theorem matConj_smul {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) :
    matConj (c • A) = star c • matConj A := by
  ext i j; simp [matConj]

/-- `matConj` distributes over matrix negation. -/
@[simp]
theorem matConj_neg {m n : Type*} (A : Matrix m n ℂ) :
    matConj (-A) = -matConj A := by
  ext i j; simp [matConj]

/-- `matConj` commutes with matrix multiplication. -/
@[simp]
theorem matConj_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    matConj (A * B) = matConj A * matConj B := by
  ext i j
  simp [matConj, Matrix.mul_apply, map_sum, map_mul]

/-- `matConj` preserves the identity matrix. -/
@[simp]
theorem matConj_one {n : Type*} [DecidableEq n] :
    matConj (1 : Matrix n n ℂ) = 1 := by
  ext i j
  simp [matConj, Matrix.one_apply]

/-- `matConj` distributes over Kronecker products. -/
@[simp]
theorem matConj_kronecker {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    matConj (A ⊗ₖ B) = matConj A ⊗ₖ matConj B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [matConj]

/-- `matConj` is an involution. -/
@[simp]
theorem matConj_matConj {m n : Type*} (A : Matrix m n ℂ) :
    matConj (matConj A) = A := by
  ext i j; simp [matConj]

/-- `matConj` equals transpose for a Hermitian matrix. -/
theorem matConj_eq_transpose_of_isHermitian {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : matConj A = Aᵀ := by
  ext i j
  have hij := congrFun₂ hA.eq j i
  simpa [matConj, conjTranspose_apply] using hij

/-- `matConj` of a real-entry matrix is itself. -/
theorem matConj_ofReal {m n : Type*} (A : Matrix m n ℝ) :
    matConj (A.map Complex.ofReal) = A.map Complex.ofReal := by
  ext i j; simp [matConj]

section PauliMatrices

/-- The `2 × 2` identity and Pauli matrices `σ₀, σ₁, σ₂, σ₃`, constructed via `TauCeti.pauli`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => TauCeti.pauli (Pi.single 0 1)
  | 2 => TauCeti.pauli (Pi.single 1 1)
  | 3 => TauCeti.pauli (Pi.single 2 1)

/-- `pauliMat 0` is the `2 × 2` identity matrix. -/
@[simp]
theorem pauliMat_zero : pauliMat 0 = 1 := by rfl

/-- `pauliMat 1` is `σ₁ = TauCeti.pauli (Pi.single 0 1)`. -/
theorem pauliMat_one : pauliMat 1 = TauCeti.pauli (Pi.single 0 1) := by rfl

/-- `pauliMat 2` is `σ₂ = TauCeti.pauli (Pi.single 1 1)`. -/
theorem pauliMat_two : pauliMat 2 = TauCeti.pauli (Pi.single 1 1) := by rfl

/-- `pauliMat 3` is `σ₃ = TauCeti.pauli (Pi.single 2 1)`. -/
theorem pauliMat_three : pauliMat 3 = TauCeti.pauli (Pi.single 2 1) := by rfl

/-- Explicit entries of `pauliMat 1`. -/
theorem pauliMat_one_eq : pauliMat 1 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_one, TauCeti.pauli_apply]

/-- Explicit entries of `pauliMat 2`. -/
theorem pauliMat_two_eq : pauliMat 2 = !![0, -I; I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_two, TauCeti.pauli_apply]

/-- Explicit entries of `pauliMat 3`. -/
theorem pauliMat_three_eq : pauliMat 3 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_three, TauCeti.pauli_apply]

/-- Every `pauliMat k` is Hermitian. -/
theorem isHermitian_pauliMat (k : Fin 4) : (pauliMat k).IsHermitian := by
  fin_cases k <;> dsimp
  · exact isHermitian_one
  · rw [pauliMat_one]; exact TauCeti.isHermitian_pauli _
  · rw [pauliMat_two]; exact TauCeti.isHermitian_pauli _
  · rw [pauliMat_three]; exact TauCeti.isHermitian_pauli _

/-- Conjugate transpose of `pauliMat k`. -/
@[simp]
theorem conjTranspose_pauliMat (k : Fin 4) : (pauliMat k)ᴴ = pauliMat k :=
  (isHermitian_pauliMat k).eq

/-- Every `pauliMat k` squares to the identity matrix. -/
@[simp]
theorem pauliMat_mul_self (k : Fin 4) : pauliMat k * pauliMat k = 1 := by
  fin_cases k <;> dsimp
  · simp
  · rw [pauliMat_one, TauCeti.pauli_mul_self]; simp
  · rw [pauliMat_two, TauCeti.pauli_mul_self]; simp
  · rw [pauliMat_three, TauCeti.pauli_mul_self]; simp

/-- Trace of `pauliMat k`: `2` for `k = 0`, and `0` for `k ∈ {1, 2, 3}`. -/
@[simp]
theorem trace_pauliMat (k : Fin 4) : (pauliMat k).trace = if k = 0 then 2 else 0 := by
  fin_cases k <;> dsimp
  · simp [trace_one]
  · simp [pauliMat_one, TauCeti.trace_pauli]
  · simp [pauliMat_two, TauCeti.trace_pauli]
  · simp [pauliMat_three, TauCeti.trace_pauli]

/-- Anticommutation of nonzero Pauli matrices indexed by `Fin 4`. -/
theorem pauliMat_anticomm_fin4 {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    pauliMat a * pauliMat b + pauliMat b * pauliMat a = 0 := by
  fin_cases a <;> fin_cases b <;> dsimp at * <;> try contradiction
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat_one_eq, pauliMat_two_eq, pauliMat_three_eq]

/-- Anticommutation of distinct Pauli matrices `σ₁, σ₂, σ₃`. -/
theorem pauliMat_anticomm {i j : Fin 3} (hij : i ≠ j) :
    pauliMat i.succ * pauliMat j.succ + pauliMat j.succ * pauliMat i.succ = 0 :=
  pauliMat_anticomm_fin4 (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) (Fin.succ_injective _ |>.ne hij)

/-- Explicit Pauli cyclic product `σ₁ σ₂ = i σ₃`. -/
theorem pauliMat_one_mul_two : pauliMat 1 * pauliMat 2 = I • pauliMat 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_one_eq, pauliMat_two_eq, pauliMat_three_eq]

/-- Explicit Pauli cyclic product `σ₂ σ₁ = -i σ₃`. -/
theorem pauliMat_two_mul_one : pauliMat 2 * pauliMat 1 = (-I) • pauliMat 3 := by
  have h := eq_neg_of_add_eq_zero_right
    (pauliMat_anticomm_fin4 (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0)
      (by decide : (1 : Fin 4) ≠ 2))
  rw [h, pauliMat_one_mul_two, neg_smul]

/-- Explicit Pauli cyclic product `σ₂ σ₃ = i σ₁`. -/
theorem pauliMat_two_mul_three : pauliMat 2 * pauliMat 3 = I • pauliMat 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_one_eq, pauliMat_two_eq, pauliMat_three_eq]

/-- Explicit Pauli cyclic product `σ₃ σ₁ = i σ₂`. -/
theorem pauliMat_three_mul_one : pauliMat 3 * pauliMat 1 = I • pauliMat 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_one_eq, pauliMat_two_eq, pauliMat_three_eq]

/-- Complex conjugation of `σ₁`. -/
@[simp]
theorem matConj_pauliMat_one : matConj (pauliMat 1) = pauliMat 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_one_eq]

/-- Complex conjugation of `σ₂`. -/
@[simp]
theorem matConj_pauliMat_two : matConj (pauliMat 2) = -pauliMat 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_two_eq]

/-- Complex conjugation of `σ₃`. -/
@[simp]
theorem matConj_pauliMat_three : matConj (pauliMat 3) = pauliMat 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_three_eq]

end PauliMatrices

section SmallGammaMatrices

private lemma neg_kronecker' {l m n p R : Type*} [Ring R]
    (A : Matrix l m R) (B : Matrix n p R) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma kronecker_neg' {l m n p R : Type*} [Ring R]
    (A : Matrix l m R) (B : Matrix n p R) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma kronecker_anticomm_same_left {l m R : Type*} [Fintype l] [Fintype m]
    [CommRing R] (A : Matrix l l R) {B₁ B₂ : Matrix m m R}
    (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    (A ⊗ₖ B₁) * (A ⊗ₖ B₂) + (A ⊗ₖ B₂) * (A ⊗ₖ B₁) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, eq_neg_of_add_eq_zero_left hB,
    kronecker_neg', neg_add_cancel]

private lemma kronecker_anticomm_one_left {l m R : Type*} [Fintype l] [Fintype m]
    [DecidableEq l] [CommRing R] (A : Matrix l l R) {B₁ B₂ : Matrix m m R}
    (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    ((1 : Matrix l l R) ⊗ₖ B₁) * (A ⊗ₖ B₂) + (A ⊗ₖ B₂) * ((1 : Matrix l l R) ⊗ₖ B₁) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one,
    eq_neg_of_add_eq_zero_left hB, kronecker_neg', neg_add_cancel]

private lemma kronecker_anticomm_one_left' {l m R : Type*} [Fintype l] [Fintype m]
    [DecidableEq l] [CommRing R] (A : Matrix l l R) {B₁ B₂ : Matrix m m R}
    (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    (A ⊗ₖ B₂) * ((1 : Matrix l l R) ⊗ₖ B₁) + ((1 : Matrix l l R) ⊗ₖ B₁) * (A ⊗ₖ B₂) = 0 := by
  rw [add_comm]; exact kronecker_anticomm_one_left A hB

private lemma kronecker_anticomm_same_right {l m R : Type*} [Fintype l] [Fintype m]
    [CommRing R] {A₁ A₂ : Matrix l l R} (B : Matrix m m R)
    (hA : A₁ * A₂ + A₂ * A₁ = 0) :
    (A₁ ⊗ₖ B) * (A₂ ⊗ₖ B) + (A₂ ⊗ₖ B) * (A₁ ⊗ₖ B) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, eq_neg_of_add_eq_zero_left hA,
    neg_kronecker', neg_add_cancel]

private lemma kronecker_anticomm_one_right {l m R : Type*} [Fintype l] [Fintype m]
    [DecidableEq m] [CommRing R] {A₁ A₂ : Matrix l l R} (B : Matrix m m R)
    (hA : A₁ * A₂ + A₂ * A₁ = 0) :
    (A₁ ⊗ₖ B) * (A₂ ⊗ₖ (1 : Matrix m m R)) + (A₂ ⊗ₖ (1 : Matrix m m R)) * (A₁ ⊗ₖ B) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul,
    eq_neg_of_add_eq_zero_left hA, neg_kronecker', neg_add_cancel]

private lemma kronecker_anticomm_one_right' {l m R : Type*} [Fintype l] [Fintype m]
    [DecidableEq m] [CommRing R] {A₁ A₂ : Matrix l l R} (B : Matrix m m R)
    (hA : A₁ * A₂ + A₂ * A₁ = 0) :
    (A₂ ⊗ₖ (1 : Matrix m m R)) * (A₁ ⊗ₖ B) + (A₁ ⊗ₖ B) * (A₂ ⊗ₖ (1 : Matrix m m R)) = 0 := by
  rw [add_comm]; exact kronecker_anticomm_one_right B hA

/-- The five `4 × 4` Hermitian Dirac matrices `γ₁, …, γ₅` on `Fin 2 × Fin 2`:
`γᵢ = τ₂ ⊗ σᵢ` (`i = 1,2,3`), `γ₄ = τ₁ ⊗ σ₀`, `γ₅ = -τ₃ ⊗ σ₀`. -/
def smallGamma : Fin 5 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => pauliMat 2 ⊗ₖ pauliMat 1
  | 1 => pauliMat 2 ⊗ₖ pauliMat 2
  | 2 => pauliMat 2 ⊗ₖ pauliMat 3
  | 3 => pauliMat 1 ⊗ₖ pauliMat 0
  | 4 => -(pauliMat 3 ⊗ₖ pauliMat 0)

/-- `smallGamma 0` is `τ₂ ⊗ σ₁`. -/
theorem smallGamma_zero : smallGamma 0 = pauliMat 2 ⊗ₖ pauliMat 1 := by rfl
/-- `smallGamma 1` is `τ₂ ⊗ σ₂`. -/
theorem smallGamma_one : smallGamma 1 = pauliMat 2 ⊗ₖ pauliMat 2 := by rfl
/-- `smallGamma 2` is `τ₂ ⊗ σ₃`. -/
theorem smallGamma_two : smallGamma 2 = pauliMat 2 ⊗ₖ pauliMat 3 := by rfl
/-- `smallGamma 3` is `τ₁ ⊗ σ₀`. -/
theorem smallGamma_three : smallGamma 3 = pauliMat 1 ⊗ₖ pauliMat 0 := by rfl
/-- `smallGamma 4` is `-τ₃ ⊗ σ₀`. -/
theorem smallGamma_four : smallGamma 4 = -(pauliMat 3 ⊗ₖ pauliMat 0) := by rfl

/-- Every `smallGamma α` is Hermitian. -/
theorem isHermitian_smallGamma (α : Fin 5) : (smallGamma α).IsHermitian := by
  fin_cases α <;> dsimp
  · rw [smallGamma_zero]; exact (isHermitian_pauliMat 2).kronecker (isHermitian_pauliMat 1)
  · rw [smallGamma_one]; exact (isHermitian_pauliMat 2).kronecker (isHermitian_pauliMat 2)
  · rw [smallGamma_two]; exact (isHermitian_pauliMat 2).kronecker (isHermitian_pauliMat 3)
  · rw [smallGamma_three]; exact (isHermitian_pauliMat 1).kronecker (isHermitian_pauliMat 0)
  · rw [smallGamma_four]; exact ((isHermitian_pauliMat 3).kronecker (isHermitian_pauliMat 0)).neg

/-- Conjugate transpose of `smallGamma α`. -/
@[simp]
theorem conjTranspose_smallGamma (α : Fin 5) : (smallGamma α)ᴴ = smallGamma α :=
  (isHermitian_smallGamma α).eq

/-- Every `smallGamma α` is traceless. -/
@[simp]
theorem trace_smallGamma (α : Fin 5) : (smallGamma α).trace = 0 := by
  fin_cases α <;> dsimp <;>
    simp [smallGamma_zero, smallGamma_one, smallGamma_two, smallGamma_three, smallGamma_four,
      trace_kronecker]

/-- Every `smallGamma α` squares to `1`. -/
@[simp]
theorem smallGamma_mul_self (α : Fin 5) : smallGamma α * smallGamma α = 1 := by
  fin_cases α <;> dsimp <;>
    simp [smallGamma_zero, smallGamma_one, smallGamma_two, smallGamma_three, smallGamma_four,
      ← mul_kronecker_mul]

private lemma pauli_anticomm_neg3_left {a : Fin 4} (ha0 : a ≠ 0) (ha3 : a ≠ 3) :
    pauliMat a * (-pauliMat 3) + (-pauliMat 3) * pauliMat a = 0 := by
  have h := pauliMat_anticomm_fin4 ha0 (by decide : (3 : Fin 4) ≠ 0) ha3
  rw [mul_neg, neg_mul, ← neg_add, h, neg_zero]

private lemma pauli_anticomm_neg3_right {a : Fin 4} (ha0 : a ≠ 0) (ha3 : a ≠ 3) :
    (-pauliMat 3) * pauliMat a + pauliMat a * (-pauliMat 3) = 0 := by
  rw [add_comm]; exact pauli_anticomm_neg3_left ha0 ha3

/-- Clifford anticommutation relations for the `4 × 4` gamma matrices `smallGamma`. -/
theorem smallGamma_clifford (α β : Fin 5) :
    smallGamma α * smallGamma β + smallGamma β * smallGamma α =
      if α = β then (2 : ℂ) • 1 else 0 := by
  by_cases h : α = β
  · subst h; simp [two_smul]
  · simp only [h, ↓reduceIte]
    have h4 : smallGamma 4 = (-pauliMat 3) ⊗ₖ pauliMat 0 := by
      rw [smallGamma_four, neg_kronecker']
    fin_cases α <;> fin_cases β <;> dsimp at h ⊢ <;> try exact absurd rfl h
    all_goals
      simp only [smallGamma_zero, smallGamma_one, smallGamma_two, smallGamma_three, h4,
        pauliMat_zero]
    · exact kronecker_anticomm_same_left _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_same_left _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_one_right _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_one_right _ (pauli_anticomm_neg3_left (by decide) (by decide))
    · exact kronecker_anticomm_same_left _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_same_left _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_one_right _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_one_right _ (pauli_anticomm_neg3_left (by decide) (by decide))
    · exact kronecker_anticomm_same_left _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_same_left _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_one_right _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_one_right _ (pauli_anticomm_neg3_left (by decide) (by decide))
    · exact kronecker_anticomm_one_right' _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_one_right' _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_one_right' _
        (pauliMat_anticomm_fin4 (by decide) (by decide) (by decide))
    · exact kronecker_anticomm_same_right _ (pauli_anticomm_neg3_left (by decide) (by decide))
    · exact kronecker_anticomm_one_right' _ (pauli_anticomm_neg3_left (by decide) (by decide))
    · exact kronecker_anticomm_one_right' _ (pauli_anticomm_neg3_left (by decide) (by decide))
    · exact kronecker_anticomm_one_right' _ (pauli_anticomm_neg3_left (by decide) (by decide))
    · exact kronecker_anticomm_same_right _ (pauli_anticomm_neg3_right (by decide) (by decide))

end SmallGammaMatrices

section GammaMatrices

/-- The six `8 × 8` Hermitian gamma matrices `Γ₁, …, Γ₆` on `SpinorIdx`:
`Γ₁..Γ₄ = ϱ₀ ⊗ γ₁..γ₄`, `Γ₅ = ϱ₂ ⊗ γ₅`, `Γ₆ = ϱ₁ ⊗ γ₅`. -/
def gamma : Fin 6 → Matrix SpinorIdx SpinorIdx ℂ
  | 0 => pauliMat 0 ⊗ₖ smallGamma 0
  | 1 => pauliMat 0 ⊗ₖ smallGamma 1
  | 2 => pauliMat 0 ⊗ₖ smallGamma 2
  | 3 => pauliMat 0 ⊗ₖ smallGamma 3
  | 4 => pauliMat 2 ⊗ₖ smallGamma 4
  | 5 => pauliMat 1 ⊗ₖ smallGamma 4

/-- `gamma 0` is `ϱ₀ ⊗ γ₁`. -/
theorem gamma_zero : gamma 0 = pauliMat 0 ⊗ₖ smallGamma 0 := by rfl
/-- `gamma 1` is `ϱ₀ ⊗ γ₂`. -/
theorem gamma_one : gamma 1 = pauliMat 0 ⊗ₖ smallGamma 1 := by rfl
/-- `gamma 2` is `ϱ₀ ⊗ γ₃`. -/
theorem gamma_two : gamma 2 = pauliMat 0 ⊗ₖ smallGamma 2 := by rfl
/-- `gamma 3` is `ϱ₀ ⊗ γ₄`. -/
theorem gamma_three : gamma 3 = pauliMat 0 ⊗ₖ smallGamma 3 := by rfl
/-- `gamma 4` is `ϱ₂ ⊗ γ₅`. -/
theorem gamma_four : gamma 4 = pauliMat 2 ⊗ₖ smallGamma 4 := by rfl
/-- `gamma 5` is `ϱ₁ ⊗ γ₅`. -/
theorem gamma_five : gamma 5 = pauliMat 1 ⊗ₖ smallGamma 4 := by rfl

/-- Every `gamma A` is Hermitian. -/
theorem isHermitian_gamma (A : Fin 6) : (gamma A).IsHermitian := by
  fin_cases A <;> dsimp
  · rw [gamma_zero]; exact (isHermitian_pauliMat 0).kronecker (isHermitian_smallGamma 0)
  · rw [gamma_one]; exact (isHermitian_pauliMat 0).kronecker (isHermitian_smallGamma 1)
  · rw [gamma_two]; exact (isHermitian_pauliMat 0).kronecker (isHermitian_smallGamma 2)
  · rw [gamma_three]; exact (isHermitian_pauliMat 0).kronecker (isHermitian_smallGamma 3)
  · rw [gamma_four]; exact (isHermitian_pauliMat 2).kronecker (isHermitian_smallGamma 4)
  · rw [gamma_five]; exact (isHermitian_pauliMat 1).kronecker (isHermitian_smallGamma 4)

/-- Conjugate transpose of `gamma A`. -/
@[simp]
theorem conjTranspose_gamma (A : Fin 6) : (gamma A)ᴴ = gamma A :=
  (isHermitian_gamma A).eq

/-- Every `gamma A` is traceless. -/
@[simp]
theorem trace_gamma (A : Fin 6) : (gamma A).trace = 0 := by
  fin_cases A <;> dsimp <;>
    simp [gamma_zero, gamma_one, gamma_two, gamma_three, gamma_four, gamma_five, trace_kronecker]

/-- Every `gamma A` squares to `1`. -/
@[simp]
theorem gamma_mul_self (A : Fin 6) : gamma A * gamma A = 1 := by
  fin_cases A <;> dsimp <;>
    simp [gamma_zero, gamma_one, gamma_two, gamma_three, gamma_four, gamma_five,
      ← mul_kronecker_mul]

private lemma gamma_anticomm_lt {A B : Fin 6} (h : A < B) :
    gamma A * gamma B + gamma B * gamma A = 0 := by
  have hsm (α β : Fin 5) (hne : α ≠ β) :
      smallGamma α * smallGamma β + smallGamma β * smallGamma α = 0 := by
    simpa [hne] using smallGamma_clifford α β
  fin_cases A <;> fin_cases B <;> dsimp at h ⊢ <;> try contradiction
  all_goals
    simp only [gamma_zero, gamma_one, gamma_two, gamma_three, gamma_four, gamma_five, pauliMat_zero]
  · exact kronecker_anticomm_same_left _ (hsm 0 1 (by decide))
  · exact kronecker_anticomm_same_left _ (hsm 0 2 (by decide))
  · exact kronecker_anticomm_same_left _ (hsm 0 3 (by decide))
  · exact kronecker_anticomm_one_left _ (hsm 0 4 (by decide))
  · exact kronecker_anticomm_one_left _ (hsm 0 4 (by decide))
  · exact kronecker_anticomm_same_left _ (hsm 1 2 (by decide))
  · exact kronecker_anticomm_same_left _ (hsm 1 3 (by decide))
  · exact kronecker_anticomm_one_left _ (hsm 1 4 (by decide))
  · exact kronecker_anticomm_one_left _ (hsm 1 4 (by decide))
  · exact kronecker_anticomm_same_left _ (hsm 2 3 (by decide))
  · exact kronecker_anticomm_one_left _ (hsm 2 4 (by decide))
  · exact kronecker_anticomm_one_left _ (hsm 2 4 (by decide))
  · exact kronecker_anticomm_one_left _ (hsm 3 4 (by decide))
  · exact kronecker_anticomm_one_left _ (hsm 3 4 (by decide))
  · exact kronecker_anticomm_same_right _
      (pauliMat_anticomm_fin4 (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (2 : Fin 4) ≠ 1))

/-- Clifford algebra relations `Γ_A Γ_B + Γ_B Γ_A = 2 δ_{AB} I_8`. -/
theorem gamma_clifford (A B : Fin 6) :
    gamma A * gamma B + gamma B * gamma A = if A = B then (2 : ℂ) • 1 else 0 := by
  rcases lt_trichotomy A B with h | rfl | h
  · simp only [h.ne, ↓reduceIte, gamma_anticomm_lt h]
  · simp [two_smul]
  · simp only [h.ne', ↓reduceIte]
    rw [add_comm, gamma_anticomm_lt h]

/-- Anticommutation of distinct `gamma A` and `gamma B`. -/
theorem gamma_mul_anticomm {A B : Fin 6} (hAB : A ≠ B) :
    gamma A * gamma B = -(gamma B * gamma A) := by
  have h := gamma_clifford A B
  simp only [hAB, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Canonical `ℝ`-linear map `EuclideanSpace ℝ (Fin 6) → Matrix SpinorIdx SpinorIdx ℂ`
sending basis vector `e_A` to `Γ_A`. -/
noncomputable def gammaLin : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] Matrix SpinorIdx SpinorIdx ℂ where
  toFun v := ∑ A : Fin 6, (v A : ℂ) • gamma A
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp [Complex.ofReal_mul, mul_smul]

/-- Value of `gammaLin` on standard basis vector `e_A`. -/
@[simp]
theorem gammaLin_single (A : Fin 6) :
    gammaLin (EuclideanSpace.single A (1 : ℝ)) = gamma A := by
  simp [gammaLin, PiLp.single_apply]

/-- Universal property: `gammaLin` induces an `ℝ`-algebra homomorphism from the Euclidean
Clifford algebra `CliffordAlgebra (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 6)))`
into `Matrix SpinorIdx SpinorIdx ℂ`. -/
noncomputable def gammaCliffordHom :
    CliffordAlgebra (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 6))) →ₐ[ℝ]
      Matrix SpinorIdx SpinorIdx ℂ :=
  CliffordAlgebra.lift (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 6)))
    ⟨gammaLin, fun v ↦ by
      simp only [QuadraticForm.ofRealInner_apply, real_inner_self_eq_norm_sq,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hterm : ∀ A B : Fin 6,
          ((v A : ℂ) • gamma A) * ((v B : ℂ) • gamma B) =
            ((v A * v B : ℝ) : ℂ) • (gamma A * gamma B) := by
        intro A B; rw [smul_mul_smul_comm, Complex.ofReal_mul]
      have hcomm : ∀ A B : Fin 6,
          ((v A * v B : ℝ) : ℂ) • (gamma A * gamma B) +
            ((v B * v A : ℝ) : ℂ) • (gamma B * gamma A) =
              ((v A * v B : ℝ) : ℂ) • (gamma A * gamma B + gamma B * gamma A) := by
        intro A B; rw [mul_comm (v B) (v A), smul_add]
      change (∑ A : Fin 6, (v A : ℂ) • gamma A) * (∑ B : Fin 6, (v B : ℂ) • gamma B) =
        algebraMap ℝ (Matrix SpinorIdx SpinorIdx ℂ) (∑ A : Fin 6, v A ^ 2)
      rw [Finset.sum_mul_sum]
      simp_rw [hterm]
      have h2 : 2 • ∑ A : Fin 6, ∑ B : Fin 6, ((v A * v B : ℝ) : ℂ) • (gamma A * gamma B) =
          ∑ A : Fin 6, ∑ B : Fin 6,
            ((v A * v B : ℝ) : ℂ) • (gamma A * gamma B + gamma B * gamma A) := by
        rw [two_smul]
        conv_lhs =>
          rhs; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B _ ↦ hcomm A B
      have hrow : ∀ A : Fin 6, ∑ B : Fin 6,
          ((v A * v B : ℝ) : ℂ) • (gamma A * gamma B + gamma B * gamma A) =
            (2 : ℂ) • ((v A ^ 2 : ℝ) : ℂ) • (1 : Matrix SpinorIdx SpinorIdx ℂ) := by
        intro A
        simp only [gamma_clifford, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        rw [smul_comm, sq]
      have hrhs : ∑ A : Fin 6, ∑ B : Fin 6,
          ((v A * v B : ℝ) : ℂ) • (gamma A * gamma B + gamma B * gamma A) =
            (2 : ℂ) • algebraMap ℝ (Matrix SpinorIdx SpinorIdx ℂ) (∑ A : Fin 6, v A ^ 2) := by
        simp_rw [hrow]
        rw [← Finset.smul_sum]
        congr 1
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← Algebra.algebraMap_eq_smul_one]
        exact (IsScalarTower.algebraMap_apply ℝ ℂ (Matrix SpinorIdx SpinorIdx ℂ) _).symm
      have htot := h2.trans hrhs
      simp only [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul] at htot
      have hsm : (2 : ℂ) • (∑ A : Fin 6, ∑ B : Fin 6,
          ((v A * v B : ℝ) : ℂ) • (gamma A * gamma B)) =
          (2 : ℂ) • algebraMap ℝ (Matrix SpinorIdx SpinorIdx ℂ) (∑ A : Fin 6, v A ^ 2) := by
        simp only [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul]
        exact htot
      exact smul_right_injective (Matrix SpinorIdx SpinorIdx ℂ) (by norm_num : (2 : ℂ) ≠ 0) hsm⟩

/-- `gammaCliffordHom` sends the basis Clifford generator `ι e_A` to `Γ_A`. -/
@[simp]
theorem gammaCliffordHom_ι_single (A : Fin 6) :
    gammaCliffordHom (CliffordAlgebra.ι _ (EuclideanSpace.single A (1 : ℝ))) = gamma A := by
  unfold gammaCliffordHom
  rw [CliffordAlgebra.lift_ι_apply]
  simp

end GammaMatrices

section UpsilonLambdaSplit

/-- Pseudo-real gamma matrices `Υᵢ = Γ_{2i-1}` (`i = 0,1,2` corresponding to `Γ₁, Γ₃, Γ₅`). -/
def upsilon (i : Fin 3) : Matrix SpinorIdx SpinorIdx ℂ :=
  gamma ⟨2 * i.1, by omega⟩

/-- Real gamma matrices `Λᵢ = Γ_{2i}` (`i = 0,1,2` corresponding to `Γ₂, Γ₄, Γ₆`). -/
def lambda (i : Fin 3) : Matrix SpinorIdx SpinorIdx ℂ :=
  gamma ⟨2 * i.1 + 1, by omega⟩

/-- `upsilon 0 = Γ₁`. -/
theorem upsilon_zero : upsilon 0 = gamma 0 := by rfl
/-- `upsilon 1 = Γ₃`. -/
theorem upsilon_one : upsilon 1 = gamma 2 := by rfl
/-- `upsilon 2 = Γ₅`. -/
theorem upsilon_two : upsilon 2 = gamma 4 := by rfl
/-- `lambda 0 = Γ₂`. -/
theorem lambda_zero : lambda 0 = gamma 1 := by rfl
/-- `lambda 1 = Γ₄`. -/
theorem lambda_one : lambda 1 = gamma 3 := by rfl
/-- `lambda 2 = Γ₆`. -/
theorem lambda_two : lambda 2 = gamma 5 := by rfl

/-- `upsilon i` is Hermitian. -/
theorem isHermitian_upsilon (i : Fin 3) : (upsilon i).IsHermitian :=
  isHermitian_gamma _

/-- `lambda i` is Hermitian. -/
theorem isHermitian_lambda (i : Fin 3) : (lambda i).IsHermitian :=
  isHermitian_gamma _

/-- Conjugate transpose of `upsilon i`. -/
@[simp]
theorem conjTranspose_upsilon (i : Fin 3) : (upsilon i)ᴴ = upsilon i :=
  (isHermitian_upsilon i).eq

/-- Conjugate transpose of `lambda i`. -/
@[simp]
theorem conjTranspose_lambda (i : Fin 3) : (lambda i)ᴴ = lambda i :=
  (isHermitian_lambda i).eq

/-- `upsilon i` is pseudo-real: `Υᵢ^* = -Υᵢ`. -/
@[simp]
theorem matConj_upsilon (i : Fin 3) : matConj (upsilon i) = -upsilon i := by
  fin_cases i <;> dsimp
  · rw [upsilon_zero, gamma_zero, smallGamma_zero]; simp [neg_kronecker', kronecker_neg']
  · rw [upsilon_one, gamma_two, smallGamma_two]; simp [neg_kronecker', kronecker_neg']
  · rw [upsilon_two, gamma_four, smallGamma_four]; simp [neg_kronecker']

/-- `lambda i` is real: `Λᵢ^* = Λᵢ`. -/
@[simp]
theorem matConj_lambda (i : Fin 3) : matConj (lambda i) = lambda i := by
  fin_cases i <;> dsimp
  · rw [lambda_zero, gamma_one, smallGamma_one]; simp [neg_kronecker', kronecker_neg']
  · rw [lambda_one, gamma_three, smallGamma_three]; simp
  · rw [lambda_two, gamma_five, smallGamma_four]; simp

/-- Clifford relations among `upsilon`: `Υᵢ Υⱼ + Υⱼ Υᵢ = 2 δ_{ij} I₈`. -/
theorem upsilon_clifford (i j : Fin 3) :
    upsilon i * upsilon j + upsilon j * upsilon i = if i = j then (2 : ℂ) • 1 else 0 := by
  rw [upsilon, upsilon, gamma_clifford]
  have h : (⟨2 * i.1, by omega⟩ : Fin 6) = ⟨2 * j.1, by omega⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  simp [h]

/-- Clifford relations among `lambda`: `Λₐ Λ_b + Λ_b Λₐ = 2 δ_{ab} I₈`. -/
theorem lambda_clifford (a b : Fin 3) :
    lambda a * lambda b + lambda b * lambda a = if a = b then (2 : ℂ) • 1 else 0 := by
  rw [lambda, lambda, gamma_clifford]
  have h : (⟨2 * a.1 + 1, by omega⟩ : Fin 6) = ⟨2 * b.1 + 1, by omega⟩ ↔ a = b := by
    simp [Fin.ext_iff]
  simp [h]

/-- `upsilon i` and `lambda a` anticommute. -/
theorem upsilon_mul_lambda (i a : Fin 3) :
    upsilon i * lambda a = -(lambda a * upsilon i) := by
  apply gamma_mul_anticomm
  fin_cases i <;> fin_cases a <;> decide

/-- `upsilon i` squares to `1`. -/
@[simp]
theorem upsilon_mul_self (i : Fin 3) : upsilon i * upsilon i = 1 :=
  gamma_mul_self _

/-- `lambda a` squares to `1`. -/
@[simp]
theorem lambda_mul_self (a : Fin 3) : lambda a * lambda a = 1 :=
  gamma_mul_self _

/-- `upsilon i` is traceless. -/
@[simp]
theorem trace_upsilon (i : Fin 3) : (upsilon i).trace = 0 :=
  trace_gamma _

/-- `lambda a` is traceless. -/
@[simp]
theorem trace_lambda (a : Fin 3) : (lambda a).trace = 0 :=
  trace_gamma _

end UpsilonLambdaSplit

end Papers.arxiv_2211_02362
