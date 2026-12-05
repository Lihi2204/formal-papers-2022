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

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2211_02362.CliffordGamma

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Chiral Matrix Gamma-Seven, Fractional Charges, and Multi-Band Extensions

Formalizes the chiral symmetry operator `Γ₇`, fractional chiral observables `Cₓ, C_y, C_z`,
companions `C'ᵢ`, Pauli charge operators `Qᵢ`, the `ℤ₂³` fractional symmetry representation
(Appendix D), and the `8n`-band generalization (Appendix B) from L. B. Drissi, S. Lounis,
and E. H. Saidi, *Higher order topological matter and fractional chiral states*
(`arXiv:2211.02362v1`).

## Main declarations

- `gamma7`: the chiral matrix `Γ₇ = -i Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ = -ϱ₃ ⊗ τ₃ ⊗ σ₀`.
- `chiralOp`, `chiralCompanion`: fractional chiral operators `Cₓ, C_y, C_z` and `C'ᵢ = Cᵢ Γ₇`.
- `pauliChargeOp`: diagonal Pauli charge operators `Qₓ, Q_y, Q_z`.
- `fractionalChiralMat`, `fractionalChiralRep`: faithful `ℤ₂³` unitary representation.
- `genPauliR`, `genGamma`, `genGamma7`, `genChiralOp`: `8n`-band multi-spinor extension.

## Source correspondence

- `1Manuscript.tex`: Section 2.1.2, Section 2.2, eqs. `(g7)`,
  `(xyz)`, `(lf)`, `(tt)`, `(608)`, Appendix B `(B1)`, and Appendix D `(D.1)`.

## Formalization notes

See Papers/arxiv-2211.02362/README.md (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex
open scoped Kronecker

private lemma neg_kronecker'' {l m n p R : Type*} [Ring R]
    (A : Matrix l m R) (B : Matrix n p R) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma kronecker_neg'' {l m n p R : Type*} [Ring R]
    (A : Matrix l m R) (B : Matrix n p R) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma kronecker_anticomm_same_left' {l m R : Type*} [Fintype l] [Fintype m]
    [CommRing R] (A : Matrix l l R) {B₁ B₂ : Matrix m m R}
    (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    (A ⊗ₖ B₁) * (A ⊗ₖ B₂) + (A ⊗ₖ B₂) * (A ⊗ₖ B₁) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, eq_neg_of_add_eq_zero_left hB,
    kronecker_neg'', neg_add_cancel]

private lemma kronecker_anticomm_one_left'' {l m R : Type*} [Fintype l] [Fintype m]
    [DecidableEq l] [CommRing R] (A : Matrix l l R) {B₁ B₂ : Matrix m m R}
    (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    ((1 : Matrix l l R) ⊗ₖ B₁) * (A ⊗ₖ B₂) + (A ⊗ₖ B₂) * ((1 : Matrix l l R) ⊗ₖ B₁) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one,
    eq_neg_of_add_eq_zero_left hB, kronecker_neg'', neg_add_cancel]

private lemma kronecker_anticomm_one_left''' {l m R : Type*} [Fintype l] [Fintype m]
    [DecidableEq l] [CommRing R] (A : Matrix l l R) {B₁ B₂ : Matrix m m R}
    (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    (A ⊗ₖ B₂) * ((1 : Matrix l l R) ⊗ₖ B₁) + ((1 : Matrix l l R) ⊗ₖ B₁) * (A ⊗ₖ B₂) = 0 := by
  rw [add_comm]; exact kronecker_anticomm_one_left'' A hB

private lemma kronecker_anticomm_same_right' {l m R : Type*} [Fintype l] [Fintype m]
    [CommRing R] {A₁ A₂ : Matrix l l R} (B : Matrix m m R)
    (hA : A₁ * A₂ + A₂ * A₁ = 0) :
    (A₁ ⊗ₖ B) * (A₂ ⊗ₖ B) + (A₂ ⊗ₖ B) * (A₁ ⊗ₖ B) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, eq_neg_of_add_eq_zero_left hA,
    neg_kronecker'', neg_add_cancel]

section GammaSevenAndChiral

/-- The chiral operator `Γ₇ = -i Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆`. -/
noncomputable def gamma7 : Matrix SpinorIdx SpinorIdx ℂ :=
  (-I) • (gamma 0 * gamma 1 * gamma 2 * gamma 3 * gamma 4 * gamma 5)

/-- The three fractional chiral observables `Cₓ = i Γ₁ Γ₂`, `C_y = i Γ₃ Γ₄`, `C_z = i Γ₅ Γ₆`. -/
noncomputable def chiralOp : Fin 3 → Matrix SpinorIdx SpinorIdx ℂ
  | 0 => I • (gamma 0 * gamma 1)
  | 1 => I • (gamma 2 * gamma 3)
  | 2 => I • (gamma 4 * gamma 5)

/-- `Cₓ = i Γ₁ Γ₂`. -/
theorem chiralOp_zero : chiralOp 0 = I • (gamma 0 * gamma 1) := by rfl
/-- `C_y = i Γ₃ Γ₄`. -/
theorem chiralOp_one : chiralOp 1 = I • (gamma 2 * gamma 3) := by rfl
/-- `C_z = i Γ₅ Γ₆`. -/
theorem chiralOp_two : chiralOp 2 = I • (gamma 4 * gamma 5) := by rfl

/-- Factorization `Γ₇ = Cₓ C_y C_z`. -/
theorem gamma7_eq_prod_chiralOp : gamma7 = chiralOp 0 * chiralOp 1 * chiralOp 2 := by
  rw [gamma7, chiralOp_zero, chiralOp_one, chiralOp_two]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [show (I : ℂ) * (I * I) = -I by
    calc (I : ℂ) * (I * I) = I * (-1) := by rw [I_mul_I]
      _ = -I := by ring]

/-- Explicit tensor expression `Cₓ = -ϱ₀ ⊗ τ₀ ⊗ σ₃`. -/
theorem chiralOp_zero_eq :
    chiralOp 0 = -(pauliMat 0 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 3)) := by
  rw [chiralOp_zero, gamma_zero, gamma_one, smallGamma_zero, smallGamma_one]
  simp only [← mul_kronecker_mul, pauliMat_mul_self, pauliMat_one_mul_two, kronecker_smul,
    smul_smul, pauliMat_zero, mul_one]
  rw [I_mul_I, neg_one_smul]

/-- Explicit tensor expression `C_y = ϱ₀ ⊗ τ₃ ⊗ σ₃`. -/
theorem chiralOp_one_eq :
    chiralOp 1 = pauliMat 0 ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 3) := by
  rw [chiralOp_one, gamma_two, gamma_three, smallGamma_two, smallGamma_three]
  simp only [← mul_kronecker_mul, pauliMat_zero, mul_one, pauliMat_two_mul_one,
    smul_kronecker, kronecker_smul, smul_smul]
  rw [show (I : ℂ) * (-I) = 1 by calc (I : ℂ) * (-I) = -(I * I) := by ring
    _ = 1 := by rw [I_mul_I]; ring, one_smul]

/-- Explicit tensor expression `C_z = ϱ₃ ⊗ τ₀ ⊗ σ₀`. -/
theorem chiralOp_two_eq :
    chiralOp 2 = pauliMat 3 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 0) := by
  rw [chiralOp_two, gamma_four, gamma_five, smallGamma_four]
  simp only [neg_mul, mul_neg, neg_neg, ← mul_kronecker_mul, pauliMat_zero, mul_one,
    pauliMat_mul_self, pauliMat_two_mul_one, smul_kronecker, smul_smul]
  rw [I_mul_I, neg_neg, one_smul]

/-- Explicit tensor-product representation `Γ₇ = -ϱ₃ ⊗ τ₃ ⊗ σ₀`. -/
theorem gamma7_eq_pauli :
    gamma7 = -(pauliMat 3 ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 0)) := by
  rw [gamma7_eq_prod_chiralOp, chiralOp_zero_eq, chiralOp_one_eq, chiralOp_two_eq]
  simp [← mul_kronecker_mul]

/-- `Γ₇` is Hermitian. -/
theorem isHermitian_gamma7 : gamma7.IsHermitian := by
  rw [gamma7_eq_pauli]
  exact ((isHermitian_pauliMat 3).kronecker
    ((isHermitian_pauliMat 3).kronecker (isHermitian_pauliMat 0))).neg

/-- Conjugate transpose of `Γ₇`. -/
@[simp]
theorem conjTranspose_gamma7 : gamma7ᴴ = gamma7 :=
  isHermitian_gamma7.eq

/-- `Γ₇` is an involution: `Γ₇² = I₈`. -/
@[simp]
theorem gamma7_mul_self : gamma7 * gamma7 = 1 := by
  rw [gamma7_eq_pauli, neg_mul_neg, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp

/-- `Γ₇` is traceless. -/
@[simp]
theorem trace_gamma7 : gamma7.trace = 0 := by
  rw [gamma7_eq_pauli, trace_neg, trace_kronecker, trace_pauliMat]
  simp

/-- `Γ₇` is real under entrywise complex conjugation: `Γ₇^* = Γ₇`. -/
@[simp]
theorem matConj_gamma7 : matConj gamma7 = gamma7 := by
  rw [gamma7_eq_pauli]
  simp

/-- `Γ₇` anticommutes with every `Γ_A`. -/
theorem gamma7_mul_gamma (A : Fin 6) : gamma7 * gamma A = -(gamma A * gamma7) := by
  rw [gamma7_eq_pauli]
  have h13 : pauliMat 3 * pauliMat 1 = -(pauliMat 1 * pauliMat 3) :=
    eq_neg_of_add_eq_zero_left
      (pauliMat_anticomm_fin4 (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 1))
  have h23 : pauliMat 3 * pauliMat 2 = -(pauliMat 2 * pauliMat 3) :=
    eq_neg_of_add_eq_zero_left
      (pauliMat_anticomm_fin4 (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 2))
  fin_cases A <;> dsimp
  · rw [gamma_zero, smallGamma_zero]
    simp [← mul_kronecker_mul, h23, neg_kronecker'', kronecker_neg'']
  · rw [gamma_one, smallGamma_one]
    simp [← mul_kronecker_mul, h23, neg_kronecker'', kronecker_neg'']
  · rw [gamma_two, smallGamma_two]
    simp [← mul_kronecker_mul, h23, neg_kronecker'', kronecker_neg'']
  · rw [gamma_three, smallGamma_three]
    simp [← mul_kronecker_mul, h13, neg_kronecker'', kronecker_neg'']
  · rw [gamma_four, smallGamma_four]
    simp [← mul_kronecker_mul, h23, neg_kronecker'', kronecker_neg'']
  · rw [gamma_five, smallGamma_four]
    simp [← mul_kronecker_mul, h13, neg_kronecker'', kronecker_neg'']

/-- `Γ₇` anticommutes with every `Υᵢ`. -/
theorem gamma7_mul_upsilon (i : Fin 3) : gamma7 * upsilon i = -(upsilon i * gamma7) := by
  fin_cases i <;> dsimp
  · rw [upsilon_zero]; exact gamma7_mul_gamma 0
  · rw [upsilon_one]; exact gamma7_mul_gamma 2
  · rw [upsilon_two]; exact gamma7_mul_gamma 4

/-- `Γ₇` anticommutes with every `Λₐ`. -/
theorem gamma7_mul_lambda (a : Fin 3) : gamma7 * lambda a = -(lambda a * gamma7) := by
  fin_cases a <;> dsimp
  · rw [lambda_zero]; exact gamma7_mul_gamma 1
  · rw [lambda_one]; exact gamma7_mul_gamma 3
  · rw [lambda_two]; exact gamma7_mul_gamma 5

/-- Every `chiralOp i` is Hermitian. -/
theorem isHermitian_chiralOp (i : Fin 3) : (chiralOp i).IsHermitian := by
  fin_cases i <;> dsimp
  · rw [chiralOp_zero_eq]
    exact ((isHermitian_pauliMat 0).kronecker
      ((isHermitian_pauliMat 0).kronecker (isHermitian_pauliMat 3))).neg
  · rw [chiralOp_one_eq]
    exact (isHermitian_pauliMat 0).kronecker
      ((isHermitian_pauliMat 3).kronecker (isHermitian_pauliMat 3))
  · rw [chiralOp_two_eq]
    exact (isHermitian_pauliMat 3).kronecker
      ((isHermitian_pauliMat 0).kronecker (isHermitian_pauliMat 0))

/-- Conjugate transpose of `chiralOp i`. -/
@[simp]
theorem conjTranspose_chiralOp (i : Fin 3) : (chiralOp i)ᴴ = chiralOp i :=
  (isHermitian_chiralOp i).eq

/-- Every `chiralOp i` squares to `1`. -/
@[simp]
theorem chiralOp_mul_self (i : Fin 3) : chiralOp i * chiralOp i = 1 := by
  fin_cases i <;> dsimp
  · rw [chiralOp_zero_eq, neg_mul_neg, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  · rw [chiralOp_one_eq, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  · rw [chiralOp_two_eq, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

/-- Every `chiralOp i` is traceless. -/
@[simp]
theorem trace_chiralOp (i : Fin 3) : (chiralOp i).trace = 0 := by
  fin_cases i <;> dsimp
  · rw [chiralOp_zero_eq]; simp [trace_kronecker]
  · rw [chiralOp_one_eq]; simp [trace_kronecker]
  · rw [chiralOp_two_eq]; simp [trace_kronecker]

/-- Every `chiralOp i` is real under complex conjugation: `Cᵢ^* = Cᵢ`. -/
@[simp]
theorem matConj_chiralOp (i : Fin 3) : matConj (chiralOp i) = chiralOp i := by
  fin_cases i <;> dsimp
  · rw [chiralOp_zero_eq]; simp
  · rw [chiralOp_one_eq]; simp
  · rw [chiralOp_two_eq]; simp

/-- The operators `Cₓ, C_y, C_z` pairwise commute. -/
theorem chiralOp_commute (i j : Fin 3) : chiralOp i * chiralOp j = chiralOp j * chiralOp i := by
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [chiralOp_zero_eq, chiralOp_one_eq, chiralOp_two_eq, neg_mul, mul_neg,
      ← mul_kronecker_mul, pauliMat_zero, mul_one, one_mul, pauliMat_mul_self]

/-- Each `chiralOp i` commutes with `Γ₇`. -/
theorem chiralOp_commute_gamma7 (i : Fin 3) : chiralOp i * gamma7 = gamma7 * chiralOp i := by
  fin_cases i <;> dsimp <;> rw [gamma7_eq_pauli]
  · rw [chiralOp_zero_eq]
    simp [← mul_kronecker_mul]
  · rw [chiralOp_one_eq]
    simp [← mul_kronecker_mul]
  · rw [chiralOp_two_eq]
    simp [← mul_kronecker_mul]

/-- Companion observables `C'ᵢ = Cᵢ Γ₇`. -/
noncomputable def chiralCompanion (i : Fin 3) : Matrix SpinorIdx SpinorIdx ℂ :=
  chiralOp i * gamma7

/-- Companion observables equal the complementary `2/3` products `C_y C_z`, `Cₓ C_z`, `Cₓ C_y`. -/
theorem chiralCompanion_eq (i : Fin 3) :
    chiralCompanion i = match i with
      | 0 => chiralOp 1 * chiralOp 2
      | 1 => chiralOp 0 * chiralOp 2
      | 2 => chiralOp 0 * chiralOp 1 := by
  unfold chiralCompanion
  rw [gamma7_eq_prod_chiralOp]
  fin_cases i <;> dsimp
  · rw [← mul_assoc, ← mul_assoc, chiralOp_mul_self, one_mul]
  · calc chiralOp 1 * (chiralOp 0 * chiralOp 1 * chiralOp 2)
        = (chiralOp 1 * chiralOp 0) * chiralOp 1 * chiralOp 2 := by simp [mul_assoc]
      _ = (chiralOp 0 * chiralOp 1) * chiralOp 1 * chiralOp 2 := by rw [chiralOp_commute 1 0]
      _ = chiralOp 0 * (chiralOp 1 * chiralOp 1) * chiralOp 2 := by simp [mul_assoc]
      _ = chiralOp 0 * chiralOp 2 := by simp
  · calc chiralOp 2 * (chiralOp 0 * chiralOp 1 * chiralOp 2)
        = (chiralOp 2 * chiralOp 0) * chiralOp 1 * chiralOp 2 := by simp [mul_assoc]
      _ = (chiralOp 0 * chiralOp 2) * chiralOp 1 * chiralOp 2 := by rw [chiralOp_commute 2 0]
      _ = chiralOp 0 * (chiralOp 2 * chiralOp 1) * chiralOp 2 := by simp [mul_assoc]
      _ = chiralOp 0 * (chiralOp 1 * chiralOp 2) * chiralOp 2 := by rw [chiralOp_commute 2 1]
      _ = chiralOp 0 * chiralOp 1 * (chiralOp 2 * chiralOp 2) := by simp [mul_assoc]
      _ = chiralOp 0 * chiralOp 1 := by simp

/-- Every `chiralCompanion i` squares to `1`. -/
@[simp]
theorem chiralCompanion_mul_self (i : Fin 3) : chiralCompanion i * chiralCompanion i = 1 := by
  unfold chiralCompanion
  calc chiralOp i * gamma7 * (chiralOp i * gamma7)
      = chiralOp i * (gamma7 * chiralOp i) * gamma7 := by simp [mul_assoc]
    _ = chiralOp i * (chiralOp i * gamma7) * gamma7 := by rw [chiralOp_commute_gamma7]
    _ = (chiralOp i * chiralOp i) * (gamma7 * gamma7) := by simp [mul_assoc]
    _ = 1 := by simp

/-- Every `chiralCompanion i` is Hermitian. -/
theorem isHermitian_chiralCompanion (i : Fin 3) : (chiralCompanion i).IsHermitian := by
  rw [IsHermitian, chiralCompanion, conjTranspose_mul, conjTranspose_gamma7,
    conjTranspose_chiralOp, chiralOp_commute_gamma7]

/-- Companion observables `C'ᵢ` pairwise commute. -/
theorem chiralCompanion_commute (i j : Fin 3) :
    chiralCompanion i * chiralCompanion j = chiralCompanion j * chiralCompanion i := by
  simp only [chiralCompanion]
  calc chiralOp i * gamma7 * (chiralOp j * gamma7)
      = chiralOp i * (gamma7 * chiralOp j) * gamma7 := by simp [mul_assoc]
    _ = chiralOp i * (chiralOp j * gamma7) * gamma7 := by rw [chiralOp_commute_gamma7]
    _ = (chiralOp i * chiralOp j) * (gamma7 * gamma7) := by simp [mul_assoc]
    _ = (chiralOp j * chiralOp i) * (gamma7 * gamma7) := by rw [chiralOp_commute]
    _ = chiralOp j * (chiralOp i * gamma7) * gamma7 := by simp [mul_assoc]
    _ = chiralOp j * (gamma7 * chiralOp i) * gamma7 := by rw [← chiralOp_commute_gamma7]
    _ = chiralOp j * gamma7 * (chiralOp i * gamma7) := by simp [mul_assoc]

/-- Each `chiralCompanion i` commutes with `Γ₇`. -/
theorem chiralCompanion_commute_gamma7 (i : Fin 3) :
    chiralCompanion i * gamma7 = gamma7 * chiralCompanion i := by
  rw [chiralCompanion, mul_assoc, gamma7_mul_self, mul_one,
    chiralOp_commute_gamma7, ← mul_assoc, gamma7_mul_self, one_mul]

/-- Every `chiralCompanion i` is traceless. -/
@[simp]
theorem trace_chiralCompanion (i : Fin 3) : (chiralCompanion i).trace = 0 := by
  fin_cases i <;>
    simp [chiralCompanion, chiralOp_zero_eq, chiralOp_one_eq, chiralOp_two_eq,
      gamma7_eq_pauli, ← mul_kronecker_mul, trace_kronecker]

/-- For an involution `C² = 1`, `C H C = -H` is equivalent to `C H + H C = 0` (`eq. (c1)`). -/
theorem chiralSymm_conj_iff_anticomm {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C H : Matrix n n R} (hC : C * C = 1) :
    C * H * C = -H ↔ C * H + H * C = 0 := by
  constructor
  · intro h
    have h1 : C * H = -(H * C) := by
      calc C * H = (C * H * C) * C := by rw [mul_assoc, hC, mul_one]
        _ = (-H) * C := by rw [h]
        _ = -(H * C) := by rw [neg_mul]
    rw [h1, neg_add_cancel]
  · intro h
    have h1 : C * H = -(H * C) := eq_neg_of_add_eq_zero_left h
    calc C * H * C = (-(H * C)) * C := by rw [h1]
      _ = -(H * (C * C)) := by rw [neg_mul, mul_assoc]
      _ = -H := by rw [hC, mul_one]

/-- Chiral symmetry constraint `Γ₇ H Γ₇ = -H ↔ Γ₇ H + H Γ₇ = 0` (`eq. (c1)`). -/
theorem gamma7_conj_eq_neg_iff (H : Matrix SpinorIdx SpinorIdx ℂ) :
    gamma7 * H * gamma7 = -H ↔ gamma7 * H + H * gamma7 = 0 :=
  chiralSymm_conj_iff_anticomm gamma7_mul_self

/-- Three basic diagonal Pauli charge operators `Qₓ, Q_y, Q_z`. -/
def pauliChargeOp : Fin 3 → Matrix SpinorIdx SpinorIdx ℂ
  | 0 => pauliMat 3 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 0)
  | 1 => pauliMat 0 ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 0)
  | 2 => pauliMat 0 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 3)

/-- `Qₓ = ϱ₃ ⊗ τ₀ ⊗ σ₀`. -/
theorem pauliChargeOp_zero :
    pauliChargeOp 0 = pauliMat 3 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 0) := by rfl
/-- `Q_y = ϱ₀ ⊗ τ₃ ⊗ σ₀`. -/
theorem pauliChargeOp_one :
    pauliChargeOp 1 = pauliMat 0 ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 0) := by rfl
/-- `Q_z = ϱ₀ ⊗ τ₀ ⊗ σ₃`. -/
theorem pauliChargeOp_two :
    pauliChargeOp 2 = pauliMat 0 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 3) := by rfl

/-- `pauliChargeOp` matrices are Hermitian and square to `1`. -/
@[simp]
theorem pauliChargeOp_mul_self (i : Fin 3) : pauliChargeOp i * pauliChargeOp i = 1 := by
  fin_cases i <;> dsimp
  · rw [pauliChargeOp_zero, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  · rw [pauliChargeOp_one, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  · rw [pauliChargeOp_two, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

/-- Relations expressing `Cₓ, C_y, C_z, Γ₇` in terms of `Qₓ, Q_y, Q_z`. -/
theorem chiralOp_eq_pauliChargeOp :
    chiralOp 0 = -pauliChargeOp 2 ∧
    chiralOp 1 = pauliChargeOp 1 * pauliChargeOp 2 ∧
    chiralOp 2 = pauliChargeOp 0 ∧
    gamma7 = -(pauliChargeOp 0 * pauliChargeOp 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chiralOp_zero_eq, pauliChargeOp_two]
  · rw [chiralOp_one_eq, pauliChargeOp_one, pauliChargeOp_two,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp
  · rw [chiralOp_two_eq, pauliChargeOp_zero]
  · rw [gamma7_eq_pauli, pauliChargeOp_zero, pauliChargeOp_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp

/-- Factorization `Λ_l = -i Υ_l C_l` used in the mass-matrix form of `H`. -/
theorem lambda_eq_neg_I_mul_upsilon_mul_chiralOp (l : Fin 3) :
    lambda l = (-I) • (upsilon l * chiralOp l) := by
  fin_cases l <;> dsimp
  · rw [lambda_zero, upsilon_zero, chiralOp_zero]
    simp [← mul_assoc, smul_smul, show (-I : ℂ) * I = 1 by linear_combination -I_sq]
  · rw [lambda_one, upsilon_one, chiralOp_one]
    simp [← mul_assoc, smul_smul, show (-I : ℂ) * I = 1 by linear_combination -I_sq]
  · rw [lambda_two, upsilon_two, chiralOp_two]
    simp [← mul_assoc, smul_smul, show (-I : ℂ) * I = 1 by linear_combination -I_sq]

/-- Factorization `C_l = i Υ_l Λ_l`. -/
theorem chiralOp_eq_I_mul_upsilon_mul_lambda (l : Fin 3) :
    chiralOp l = I • (upsilon l * lambda l) := by
  rw [lambda_eq_neg_I_mul_upsilon_mul_chiralOp, mul_smul_comm, smul_smul, ← mul_assoc,
    upsilon_mul_self, one_mul,
    show (I : ℂ) * (-I) = 1 by rw [mul_neg, I_mul_I, neg_neg], one_smul]

/-- Anticommutation of `C_l` with `Υ_l` and commutation with `Υ_j` (`j ≠ l`). -/
theorem chiralOp_mul_upsilon (l j : Fin 3) :
    chiralOp l * upsilon j =
      if l = j then -(upsilon j * chiralOp l) else upsilon j * chiralOp l := by
  by_cases h : l = j
  · subst h
    simp only [↓reduceIte]
    fin_cases l <;> dsimp
    · rw [chiralOp_zero, upsilon_zero, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (1 : Fin 6) ≠ 0), mul_neg, ← mul_assoc,
        gamma_mul_self, one_mul, smul_neg]
    · rw [chiralOp_one, upsilon_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (3 : Fin 6) ≠ 2), mul_neg, ← mul_assoc,
        gamma_mul_self, one_mul, smul_neg]
    · rw [chiralOp_two, upsilon_two, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (5 : Fin 6) ≠ 4), mul_neg, ← mul_assoc,
        gamma_mul_self, one_mul, smul_neg]
  · simp only [h, ↓reduceIte]
    fin_cases l <;> fin_cases j <;> dsimp at h ⊢ <;> try exact absurd rfl h
    · rw [chiralOp_zero, upsilon_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (1 : Fin 6) ≠ 2), mul_neg, ← mul_assoc (gamma 0),
        gamma_mul_anticomm (by decide : (0 : Fin 6) ≠ 2), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_zero, upsilon_two, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (1 : Fin 6) ≠ 4), mul_neg, ← mul_assoc (gamma 0),
        gamma_mul_anticomm (by decide : (0 : Fin 6) ≠ 4), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_one, upsilon_zero, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (3 : Fin 6) ≠ 0), mul_neg, ← mul_assoc (gamma 2),
        gamma_mul_anticomm (by decide : (2 : Fin 6) ≠ 0), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_one, upsilon_two, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (3 : Fin 6) ≠ 4), mul_neg, ← mul_assoc (gamma 2),
        gamma_mul_anticomm (by decide : (2 : Fin 6) ≠ 4), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_two, upsilon_zero, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (5 : Fin 6) ≠ 0), mul_neg, ← mul_assoc (gamma 4),
        gamma_mul_anticomm (by decide : (4 : Fin 6) ≠ 0), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_two, upsilon_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (5 : Fin 6) ≠ 2), mul_neg, ← mul_assoc (gamma 4),
        gamma_mul_anticomm (by decide : (4 : Fin 6) ≠ 2), neg_mul, neg_neg, mul_assoc]

/-- Anticommutation of `C_l` with `Λ_l` and commutation with `Λ_j` (`j ≠ l`). -/
theorem chiralOp_mul_lambda (l j : Fin 3) :
    chiralOp l * lambda j =
      if l = j then -(lambda j * chiralOp l) else lambda j * chiralOp l := by
  by_cases h : l = j
  · subst h
    simp only [↓reduceIte]
    fin_cases l <;> dsimp
    · rw [chiralOp_zero, lambda_zero, smul_mul_assoc, mul_smul_comm, mul_assoc (gamma 0),
        gamma_mul_self, mul_one, ← mul_assoc (gamma 1),
        gamma_mul_anticomm (by decide : (1 : Fin 6) ≠ 0), neg_mul, mul_assoc,
        gamma_mul_self, mul_one, smul_neg, neg_neg]
    · rw [chiralOp_one, lambda_one, smul_mul_assoc, mul_smul_comm, mul_assoc (gamma 2),
        gamma_mul_self, mul_one, ← mul_assoc (gamma 3),
        gamma_mul_anticomm (by decide : (3 : Fin 6) ≠ 2), neg_mul, mul_assoc,
        gamma_mul_self, mul_one, smul_neg, neg_neg]
    · rw [chiralOp_two, lambda_two, smul_mul_assoc, mul_smul_comm, mul_assoc (gamma 4),
        gamma_mul_self, mul_one, ← mul_assoc (gamma 5),
        gamma_mul_anticomm (by decide : (5 : Fin 6) ≠ 4), neg_mul, mul_assoc,
        gamma_mul_self, mul_one, smul_neg, neg_neg]
  · simp only [h, ↓reduceIte]
    fin_cases l <;> fin_cases j <;> dsimp at h ⊢ <;> try exact absurd rfl h
    · rw [chiralOp_zero, lambda_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (1 : Fin 6) ≠ 3), mul_neg, ← mul_assoc (gamma 0),
        gamma_mul_anticomm (by decide : (0 : Fin 6) ≠ 3), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_zero, lambda_two, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (1 : Fin 6) ≠ 5), mul_neg, ← mul_assoc (gamma 0),
        gamma_mul_anticomm (by decide : (0 : Fin 6) ≠ 5), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_one, lambda_zero, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (3 : Fin 6) ≠ 1), mul_neg, ← mul_assoc (gamma 2),
        gamma_mul_anticomm (by decide : (2 : Fin 6) ≠ 1), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_one, lambda_two, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (3 : Fin 6) ≠ 5), mul_neg, ← mul_assoc (gamma 2),
        gamma_mul_anticomm (by decide : (2 : Fin 6) ≠ 5), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_two, lambda_zero, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (5 : Fin 6) ≠ 1), mul_neg, ← mul_assoc (gamma 4),
        gamma_mul_anticomm (by decide : (4 : Fin 6) ≠ 1), neg_mul, neg_neg, mul_assoc]
    · rw [chiralOp_two, lambda_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
        gamma_mul_anticomm (by decide : (5 : Fin 6) ≠ 3), mul_neg, ← mul_assoc (gamma 4),
        gamma_mul_anticomm (by decide : (4 : Fin 6) ≠ 3), neg_mul, neg_neg, mul_assoc]

/-- Conjugation action of `C_l` on `Υ_j`: flips sign iff `l = j`. -/
theorem chiralOp_conj_upsilon (l j : Fin 3) :
    chiralOp l * upsilon j * chiralOp l =
      if l = j then -upsilon j else upsilon j := by
  rw [chiralOp_mul_upsilon]
  split_ifs <;> simp [mul_assoc]

/-- Conjugation action of `C_l` on `Λ_j`: flips sign iff `l = j`. -/
theorem chiralOp_conj_lambda (l j : Fin 3) :
    chiralOp l * lambda j * chiralOp l =
      if l = j then -lambda j else lambda j := by
  rw [chiralOp_mul_lambda]
  split_ifs <;> simp [mul_assoc]

end GammaSevenAndChiral

section FractionalSymmetryGroup

private noncomputable def chiralFactor (i : Fin 3) (b : ZMod 2) :
    Matrix SpinorIdx SpinorIdx ℂ :=
  if b = 1 then chiralOp i else 1

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma chiralFactor_add (i : Fin 3) (a b : ZMod 2) :
    chiralFactor i (a + b) = chiralFactor i a * chiralFactor i b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [chiralFactor, show (1 : ZMod 2) + 1 = 0 by decide]

private lemma chiralFactor_comm (i j : Fin 3) (a b : ZMod 2) :
    chiralFactor i a * chiralFactor j b = chiralFactor j b * chiralFactor i a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [chiralFactor, chiralOp_commute]

/-- Unitary representation of `ℤ₂ × ℤ₂ × ℤ₂` generated by `Cₓ, C_y, C_z` (Appendix D). -/
noncomputable def fractionalChiralMat (g : Fin 3 → ZMod 2) : Matrix SpinorIdx SpinorIdx ℂ :=
  chiralFactor 0 (g 0) * chiralFactor 1 (g 1) * chiralFactor 2 (g 2)

/-- `fractionalChiralMat 0 = 1`. -/
@[simp]
theorem fractionalChiralMat_zero : fractionalChiralMat 0 = 1 := by
  simp [fractionalChiralMat, chiralFactor]

/-- `fractionalChiralMat` is multiplicative on `Multiplicative (Fin 3 → ZMod 2)`. -/
theorem fractionalChiralMat_add (g h : Fin 3 → ZMod 2) :
    fractionalChiralMat (g + h) = fractionalChiralMat g * fractionalChiralMat h := by
  simp only [fractionalChiralMat, Pi.add_apply, chiralFactor_add]
  have h10 : chiralFactor 0 (h 0) * chiralFactor 1 (g 1) =
      chiralFactor 1 (g 1) * chiralFactor 0 (h 0) := chiralFactor_comm _ _ _ _
  have h12 : chiralFactor 1 (h 1) * chiralFactor 2 (g 2) =
      chiralFactor 2 (g 2) * chiralFactor 1 (h 1) := chiralFactor_comm _ _ _ _
  have h02 : chiralFactor 0 (h 0) * chiralFactor 2 (g 2) =
      chiralFactor 2 (g 2) * chiralFactor 0 (h 0) := chiralFactor_comm _ _ _ _
  calc (chiralFactor 0 (g 0) * chiralFactor 0 (h 0)) *
        (chiralFactor 1 (g 1) * chiralFactor 1 (h 1)) *
        (chiralFactor 2 (g 2) * chiralFactor 2 (h 2))
      = chiralFactor 0 (g 0) * ((chiralFactor 0 (h 0) * chiralFactor 1 (g 1)) *
          chiralFactor 1 (h 1)) * (chiralFactor 2 (g 2) * chiralFactor 2 (h 2)) := by
        simp [mul_assoc]
    _ = chiralFactor 0 (g 0) * chiralFactor 1 (g 1) *
          (chiralFactor 0 (h 0) * (chiralFactor 1 (h 1) * chiralFactor 2 (g 2))) *
          chiralFactor 2 (h 2) := by
        rw [h10]; simp [mul_assoc]
    _ = chiralFactor 0 (g 0) * chiralFactor 1 (g 1) *
          ((chiralFactor 0 (h 0) * chiralFactor 2 (g 2)) * chiralFactor 1 (h 1)) *
          chiralFactor 2 (h 2) := by
        rw [h12]; simp [mul_assoc]
    _ = (chiralFactor 0 (g 0) * chiralFactor 1 (g 1) * chiralFactor 2 (g 2)) *
          (chiralFactor 0 (h 0) * chiralFactor 1 (h 1) * chiralFactor 2 (h 2)) := by
        rw [h02]; simp [mul_assoc]

/-- Every `fractionalChiralMat g` is Hermitian. -/
theorem isHermitian_fractionalChiralMat (g : Fin 3 → ZMod 2) :
    (fractionalChiralMat g).IsHermitian := by
  have hf : ∀ i (b : ZMod 2), (chiralFactor i b)ᴴ = chiralFactor i b := by
    intro i b; rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [chiralFactor]
  rw [IsHermitian, fractionalChiralMat, conjTranspose_mul, conjTranspose_mul, hf, hf, hf]
  calc chiralFactor 2 (g 2) * (chiralFactor 1 (g 1) * chiralFactor 0 (g 0))
      = chiralFactor 2 (g 2) * (chiralFactor 0 (g 0) * chiralFactor 1 (g 1)) := by
        rw [chiralFactor_comm 1 0]
    _ = (chiralFactor 2 (g 2) * chiralFactor 0 (g 0)) * chiralFactor 1 (g 1) := by
        simp [mul_assoc]
    _ = (chiralFactor 0 (g 0) * chiralFactor 2 (g 2)) * chiralFactor 1 (g 1) := by
        rw [chiralFactor_comm 2 0]
    _ = chiralFactor 0 (g 0) * (chiralFactor 2 (g 2) * chiralFactor 1 (g 1)) := by
        simp [mul_assoc]
    _ = chiralFactor 0 (g 0) * chiralFactor 1 (g 1) * chiralFactor 2 (g 2) := by
        rw [chiralFactor_comm 2 1]; simp [mul_assoc]

/-- Every `fractionalChiralMat g` is unitary. -/
theorem fractionalChiralMat_mem_unitaryGroup (g : Fin 3 → ZMod 2) :
    fractionalChiralMat g ∈ Matrix.unitaryGroup SpinorIdx ℂ := by
  have hg : g + g = 0 := funext fun i ↦ CharTwo.add_self_eq_zero (g i)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (isHermitian_fractionalChiralMat g).eq, ← fractionalChiralMat_add, hg,
    fractionalChiralMat_zero]

/-- Group homomorphism `Multiplicative (Fin 3 → ZMod 2) →* unitaryGroup SpinorIdx ℂ`. -/
noncomputable def fractionalChiralRep :
    Multiplicative (Fin 3 → ZMod 2) →* Matrix.unitaryGroup SpinorIdx ℂ where
  toFun g := ⟨fractionalChiralMat (Multiplicative.toAdd g),
    fractionalChiralMat_mem_unitaryGroup _⟩
  map_one' := by
    ext i j
    change fractionalChiralMat 0 i j = (1 : Matrix SpinorIdx SpinorIdx ℂ) i j
    simp
  map_mul' g h := by
    ext i j
    exact congrFun₂ (fractionalChiralMat_add _ _) i j

/-- The generator `e_i` of `ℤ₂³` maps to `chiralOp i`. -/
theorem fractionalChiralRep_single (i : Fin 3) :
    (fractionalChiralRep (Multiplicative.ofAdd (Pi.single i 1)) :
      Matrix SpinorIdx SpinorIdx ℂ) = chiralOp i := by
  fin_cases i <;> dsimp [fractionalChiralRep, fractionalChiralMat, chiralFactor] <;> simp

/-- `fractionalChiralMat (Pi.single i 1)` equals `chiralOp i`. -/
theorem fractionalChiralMat_single_eq_chiralOp (i : Fin 3) :
    fractionalChiralMat (Pi.single i 1) = chiralOp i := by
  fin_cases i <;> dsimp [fractionalChiralMat, chiralFactor] <;> simp

/-- The full element `(1, 1, 1) ∈ ℤ₂³` maps to `Γ₇ = Cₓ C_y C_z`. -/
theorem fractionalChiralRep_all_ones :
    (fractionalChiralRep (Multiplicative.ofAdd (fun _ ↦ (1 : ZMod 2))) :
      Matrix SpinorIdx SpinorIdx ℂ) = gamma7 := by
  simp [fractionalChiralRep, fractionalChiralMat, chiralFactor, gamma7_eq_prod_chiralOp]

/-- The `ℤ₂³` fractional chiral representation is faithful:
`fractionalChiralMat g = 1 ↔ g = 0`. -/
theorem fractionalChiralMat_eq_one_iff (g : Fin 3 → ZMod 2) :
    fractionalChiralMat g = 1 ↔ g = 0 := by
  refine ⟨fun hg ↦ ?_, fun h ↦ by subst h; exact fractionalChiralMat_zero⟩
  have htr : (fractionalChiralMat g).trace = 8 := by
    rw [hg, trace_one, card_spinorIdx]
    norm_num
  rcases zmod2_eq_zero_or_one (g 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (g 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (g 2) with h2 | h2
  · ext i; fin_cases i <;> simp [h0, h1, h2]
  all_goals
    have htr0 : (fractionalChiralMat g).trace = 0 := by
      simp [fractionalChiralMat, chiralFactor, h0, h1, h2, chiralOp_zero_eq, chiralOp_one_eq,
        chiralOp_two_eq, ← mul_kronecker_mul, trace_kronecker]
    rw [htr0] at htr
    norm_num at htr

/-- The `ℤ₂³` unitary representation `fractionalChiralRep` is injective (faithful). -/
theorem fractionalChiralRep_injective : Function.Injective fractionalChiralRep := by
  intro g₁ g₂ h
  have hmat : (fractionalChiralRep g₁ : Matrix SpinorIdx SpinorIdx ℂ) =
      (fractionalChiralRep g₂ : Matrix SpinorIdx SpinorIdx ℂ) := congrArg Subtype.val h
  have hsub : fractionalChiralMat (Multiplicative.toAdd g₁ - Multiplicative.toAdd g₂) = 1 := by
    have hadd : Multiplicative.toAdd g₁ =
        Multiplicative.toAdd g₂ + (Multiplicative.toAdd g₁ - Multiplicative.toAdd g₂) := by abel
    have hmul : fractionalChiralMat (Multiplicative.toAdd g₁) =
        fractionalChiralMat (Multiplicative.toAdd g₂) := hmat
    have hinv : fractionalChiralMat (Multiplicative.toAdd g₂) *
        fractionalChiralMat (Multiplicative.toAdd g₂) = 1 := by
      rw [← fractionalChiralMat_add]
      have hg2 : Multiplicative.toAdd g₂ + Multiplicative.toAdd g₂ = 0 :=
        funext fun i ↦ CharTwo.add_self_eq_zero _
      rw [hg2, fractionalChiralMat_zero]
    calc fractionalChiralMat (Multiplicative.toAdd g₁ - Multiplicative.toAdd g₂)
        = 1 * fractionalChiralMat (Multiplicative.toAdd g₁ - Multiplicative.toAdd g₂) := by
            rw [one_mul]
      _ = (fractionalChiralMat (Multiplicative.toAdd g₂) *
            fractionalChiralMat (Multiplicative.toAdd g₂)) *
            fractionalChiralMat (Multiplicative.toAdd g₁ - Multiplicative.toAdd g₂) := by
            rw [hinv]
      _ = fractionalChiralMat (Multiplicative.toAdd g₂) *
            fractionalChiralMat (Multiplicative.toAdd g₁) := by
            rw [mul_assoc, ← fractionalChiralMat_add, ← hadd]
      _ = fractionalChiralMat (Multiplicative.toAdd g₂) *
            fractionalChiralMat (Multiplicative.toAdd g₂) := by rw [hmul]
      _ = 1 := hinv
  have h0 : Multiplicative.toAdd g₁ - Multiplicative.toAdd g₂ = 0 :=
    (fractionalChiralMat_eq_one_iff _).mp hsub
  exact Multiplicative.toAdd.injective (sub_eq_zero.mp h0)

end FractionalSymmetryGroup

section MultiBandExtension

/-- Generalized `2n × 2n` block Pauli matrices `Rₓ, R_y, R_z` from Appendix B (`eq. (B1)`). -/
def genPauliR (n : ℕ) (k : Fin 4) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  pauliMat k ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Generalized `8n × 8n` gamma matrices `Γ_A^(n)` replacing `ϱ_k` by `R_k`. -/
def genGamma (n : ℕ) : Fin 6 →
    Matrix ((Fin 2 × Fin n) × (Fin 2 × Fin 2)) ((Fin 2 × Fin n) × (Fin 2 × Fin 2)) ℂ
  | 0 => genPauliR n 0 ⊗ₖ smallGamma 0
  | 1 => genPauliR n 0 ⊗ₖ smallGamma 1
  | 2 => genPauliR n 0 ⊗ₖ smallGamma 2
  | 3 => genPauliR n 0 ⊗ₖ smallGamma 3
  | 4 => genPauliR n 2 ⊗ₖ smallGamma 4
  | 5 => genPauliR n 1 ⊗ₖ smallGamma 4

/-- Generalized `2n × 2n` Pauli blocks satisfy the same multiplication rules as `pauliMat`. -/
theorem genPauliR_mul (n : ℕ) (a b : Fin 4) :
    genPauliR n a * genPauliR n b =
      (pauliMat a * pauliMat b) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  simp [genPauliR, ← mul_kronecker_mul]

/-- Entrywise matrix elements of `R₁ = σ₁ ⊗ Iₙ` (`eq. (B1)`). -/
theorem genPauliR_one_apply (n : ℕ) (a b : Fin 2) (i j : Fin n) :
    genPauliR n 1 (a, i) (b, j) = if a ≠ b ∧ i = j then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [genPauliR, pauliMat_one_eq, Matrix.one_apply]

/-- Entrywise matrix elements of `R₂ = σ₂ ⊗ Iₙ` (`eq. (B1)`). -/
theorem genPauliR_two_apply (n : ℕ) (a b : Fin 2) (i j : Fin n) :
    genPauliR n 2 (a, i) (b, j) =
      if a = 0 ∧ b = 1 ∧ i = j then -I else if a = 1 ∧ b = 0 ∧ i = j then I else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [genPauliR, pauliMat_two_eq, Matrix.one_apply]

/-- Entrywise matrix elements of `R₃ = σ₃ ⊗ Iₙ` (`eq. (B1)`). -/
theorem genPauliR_three_apply (n : ℕ) (a b : Fin 2) (i j : Fin n) :
    genPauliR n 3 (a, i) (b, j) =
      if a = 0 ∧ b = 0 ∧ i = j then 1 else if a = 1 ∧ b = 1 ∧ i = j then -1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [genPauliR, pauliMat_three_eq, Matrix.one_apply]

/-- Every generalized `8n × 8n` gamma matrix is Hermitian. -/
theorem isHermitian_genGamma (n : ℕ) (A : Fin 6) : (genGamma n A).IsHermitian := by
  have hR (k : Fin 4) : (genPauliR n k).IsHermitian :=
    (isHermitian_pauliMat k).kronecker isHermitian_one
  fin_cases A <;> dsimp [genGamma]
  · exact (hR 0).kronecker (isHermitian_smallGamma 0)
  · exact (hR 0).kronecker (isHermitian_smallGamma 1)
  · exact (hR 0).kronecker (isHermitian_smallGamma 2)
  · exact (hR 0).kronecker (isHermitian_smallGamma 3)
  · exact (hR 2).kronecker (isHermitian_smallGamma 4)
  · exact (hR 1).kronecker (isHermitian_smallGamma 4)

/-- Every generalized `8n × 8n` gamma matrix squares to `1`. -/
@[simp]
theorem genGamma_mul_self (n : ℕ) (A : Fin 6) : genGamma n A * genGamma n A = 1 := by
  have hR2 (k : Fin 4) : genPauliR n k * genPauliR n k = 1 := by
    rw [genPauliR_mul, pauliMat_mul_self, one_kronecker_one]
  fin_cases A <;> simp [genGamma, ← mul_kronecker_mul, hR2]

private lemma genGamma_anticomm_lt (n : ℕ) {A B : Fin 6} (h : A < B) :
    genGamma n A * genGamma n B + genGamma n B * genGamma n A = 0 := by
  have h1 : genPauliR n 0 = 1 := by simp [genPauliR]
  have hR21 : genPauliR n 2 * genPauliR n 1 + genPauliR n 1 * genPauliR n 2 = 0 := by
    rw [genPauliR_mul, genPauliR_mul, ← add_kronecker,
      pauliMat_anticomm_fin4 (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (2 : Fin 4) ≠ 1), zero_kronecker]
  have hsm (α β : Fin 5) (hne : α ≠ β) :
      smallGamma α * smallGamma β + smallGamma β * smallGamma α = 0 := by
    simpa [hne] using smallGamma_clifford α β
  fin_cases A <;> fin_cases B <;> dsimp at h ⊢ <;> try contradiction
  all_goals simp only [genGamma, h1]
  · exact kronecker_anticomm_same_left' _ (hsm 0 1 (by decide))
  · exact kronecker_anticomm_same_left' _ (hsm 0 2 (by decide))
  · exact kronecker_anticomm_same_left' _ (hsm 0 3 (by decide))
  · exact kronecker_anticomm_one_left'' _ (hsm 0 4 (by decide))
  · exact kronecker_anticomm_one_left'' _ (hsm 0 4 (by decide))
  · exact kronecker_anticomm_same_left' _ (hsm 1 2 (by decide))
  · exact kronecker_anticomm_same_left' _ (hsm 1 3 (by decide))
  · exact kronecker_anticomm_one_left'' _ (hsm 1 4 (by decide))
  · exact kronecker_anticomm_one_left'' _ (hsm 1 4 (by decide))
  · exact kronecker_anticomm_same_left' _ (hsm 2 3 (by decide))
  · exact kronecker_anticomm_one_left'' _ (hsm 2 4 (by decide))
  · exact kronecker_anticomm_one_left'' _ (hsm 2 4 (by decide))
  · exact kronecker_anticomm_one_left'' _ (hsm 3 4 (by decide))
  · exact kronecker_anticomm_one_left'' _ (hsm 3 4 (by decide))
  · exact kronecker_anticomm_same_right' _ hR21

/-- Generalized `8n × 8n` gamma matrices satisfy the 6D Clifford algebra for every `n`. -/
theorem genGamma_clifford (n : ℕ) (A B : Fin 6) :
    genGamma n A * genGamma n B + genGamma n B * genGamma n A =
      if A = B then (2 : ℂ) • 1 else 0 := by
  rcases lt_trichotomy A B with h | rfl | h
  · simp only [h.ne, ↓reduceIte, genGamma_anticomm_lt n h]
  · simp [two_smul]
  · simp only [h.ne', ↓reduceIte]
    rw [add_comm, genGamma_anticomm_lt n h]

/-- Generalized chiral matrix `Γ₇^(n) = -i Γ₁^(n) … Γ₆^(n)`. -/
noncomputable def genGamma7 (n : ℕ) :
    Matrix ((Fin 2 × Fin n) × (Fin 2 × Fin 2)) ((Fin 2 × Fin n) × (Fin 2 × Fin 2)) ℂ :=
  (-I) • (genGamma n 0 * genGamma n 1 * genGamma n 2 *
    genGamma n 3 * genGamma n 4 * genGamma n 5)

/-- Generalized fractional chiral observables `Cₓ^(n), C_y^(n), C_z^(n)`. -/
noncomputable def genChiralOp (n : ℕ) : Fin 3 →
    Matrix ((Fin 2 × Fin n) × (Fin 2 × Fin 2)) ((Fin 2 × Fin n) × (Fin 2 × Fin 2)) ℂ
  | 0 => I • (genGamma n 0 * genGamma n 1)
  | 1 => I • (genGamma n 2 * genGamma n 3)
  | 2 => I • (genGamma n 4 * genGamma n 5)

/-- Factorization `Γ₇^(n) = Cₓ^(n) C_y^(n) C_z^(n)` holds for every `n`. -/
theorem genGamma7_eq_prod_genChiralOp (n : ℕ) :
    genGamma7 n = genChiralOp n 0 * genChiralOp n 1 * genChiralOp n 2 := by
  simp only [genGamma7, genChiralOp, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  rw [show (-I : ℂ) = I * (I * I) by
    calc (-I : ℂ) = -(1 * I) := by ring
      _ = I * (I * I) := by rw [I_mul_I]; ring]

private lemma genChiralOp_zero_eq (n : ℕ) :
    genChiralOp n 0 = -(genPauliR n 0 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 3)) := by
  simp only [genChiralOp, genGamma, genPauliR, smallGamma_zero, smallGamma_one,
    ← mul_kronecker_mul, pauliMat_mul_self, pauliMat_one_mul_two, kronecker_smul, smul_smul,
    pauliMat_zero, mul_one]
  rw [I_mul_I, neg_one_smul]

private lemma genChiralOp_one_eq (n : ℕ) :
    genChiralOp n 1 = genPauliR n 0 ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 3) := by
  simp only [genChiralOp, genGamma, genPauliR, smallGamma_two, smallGamma_three,
    ← mul_kronecker_mul, pauliMat_zero, mul_one, pauliMat_two_mul_one,
    smul_kronecker, kronecker_smul, smul_smul]
  rw [show (I : ℂ) * (-I) = 1 by rw [mul_neg, I_mul_I, neg_neg], one_smul]

private lemma genChiralOp_two_eq (n : ℕ) :
    genChiralOp n 2 = genPauliR n 3 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 0) := by
  simp only [genChiralOp, genGamma, genPauliR, smallGamma_four, neg_mul, mul_neg, neg_neg,
    ← mul_kronecker_mul, pauliMat_zero, mul_one, pauliMat_mul_self,
    pauliMat_two_mul_one, smul_kronecker, smul_smul]
  rw [I_mul_I, neg_neg, one_smul]

private lemma genGamma7_eq_pauli (n : ℕ) :
    genGamma7 n = -(genPauliR n 3 ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 0)) := by
  rw [genGamma7_eq_prod_genChiralOp, genChiralOp_zero_eq, genChiralOp_one_eq,
    genChiralOp_two_eq]
  simp only [neg_mul, ← mul_kronecker_mul, genPauliR, pauliMat_zero, one_mul, mul_one,
    pauliMat_mul_self]

/-- Every generalized fractional chiral observable `Cᵢ^(n)` is Hermitian. -/
theorem isHermitian_genChiralOp (n : ℕ) (i : Fin 3) : (genChiralOp n i).IsHermitian := by
  have hR (k : Fin 4) : (genPauliR n k).IsHermitian :=
    (isHermitian_pauliMat k).kronecker isHermitian_one
  fin_cases i <;> dsimp
  · rw [genChiralOp_zero_eq]
    exact ((hR 0).kronecker ((isHermitian_pauliMat 0).kronecker (isHermitian_pauliMat 3))).neg
  · rw [genChiralOp_one_eq]
    exact (hR 0).kronecker ((isHermitian_pauliMat 3).kronecker (isHermitian_pauliMat 3))
  · rw [genChiralOp_two_eq]
    exact (hR 3).kronecker ((isHermitian_pauliMat 0).kronecker (isHermitian_pauliMat 0))

/-- Every generalized fractional chiral observable `Cᵢ^(n)` squares to `1`. -/
@[simp]
theorem genChiralOp_mul_self (n : ℕ) (i : Fin 3) : genChiralOp n i * genChiralOp n i = 1 := by
  have hR2 (k : Fin 4) : genPauliR n k * genPauliR n k = 1 := by
    rw [genPauliR_mul, pauliMat_mul_self, one_kronecker_one]
  fin_cases i <;> dsimp
  · rw [genChiralOp_zero_eq, neg_mul_neg, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp [hR2]
  · rw [genChiralOp_one_eq, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp [hR2]
  · rw [genChiralOp_two_eq, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp [hR2]

/-- Generalized fractional chiral observables `Cₓ^(n), C_y^(n), C_z^(n)` pairwise commute. -/
theorem genChiralOp_commute (n : ℕ) (i j : Fin 3) :
    genChiralOp n i * genChiralOp n j = genChiralOp n j * genChiralOp n i := by
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [genChiralOp_zero_eq, genChiralOp_one_eq, genChiralOp_two_eq, neg_mul, mul_neg,
      ← mul_kronecker_mul, genPauliR_mul, pauliMat_zero, mul_one, one_mul, pauliMat_mul_self]

/-- Generalized chiral matrix `Γ₇^(n)` is Hermitian. -/
theorem isHermitian_genGamma7 (n : ℕ) : (genGamma7 n).IsHermitian := by
  rw [genGamma7_eq_pauli]
  exact (((isHermitian_pauliMat 3).kronecker isHermitian_one).kronecker
    ((isHermitian_pauliMat 3).kronecker (isHermitian_pauliMat 0))).neg

/-- Generalized chiral matrix `Γ₇^(n)` squares to `1`. -/
@[simp]
theorem genGamma7_mul_self (n : ℕ) : genGamma7 n * genGamma7 n = 1 := by
  rw [genGamma7_eq_pauli, neg_mul_neg, ← mul_kronecker_mul, ← mul_kronecker_mul, genPauliR_mul]
  simp

/-- Generalized chiral matrix `Γ₇^(n)` anticommutes with every `Γ_A^(n)`. -/
theorem genGamma7_mul_genGamma (n : ℕ) (A : Fin 6) :
    genGamma7 n * genGamma n A = -(genGamma n A * genGamma7 n) := by
  rw [genGamma7_eq_pauli]
  have h13 : pauliMat 3 * pauliMat 1 = -(pauliMat 1 * pauliMat 3) :=
    eq_neg_of_add_eq_zero_left
      (pauliMat_anticomm_fin4 (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 1))
  have h23 : pauliMat 3 * pauliMat 2 = -(pauliMat 2 * pauliMat 3) :=
    eq_neg_of_add_eq_zero_left
      (pauliMat_anticomm_fin4 (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 2))
  fin_cases A <;> dsimp [genGamma]
  · rw [smallGamma_zero]
    simp [← mul_kronecker_mul, genPauliR_mul, h23, neg_kronecker'', kronecker_neg'']
  · rw [smallGamma_one]
    simp [← mul_kronecker_mul, genPauliR_mul, h23, neg_kronecker'', kronecker_neg'']
  · rw [smallGamma_two]
    simp [← mul_kronecker_mul, genPauliR_mul, h23, neg_kronecker'', kronecker_neg'']
  · rw [smallGamma_three]
    simp [← mul_kronecker_mul, genPauliR_mul, h13, neg_kronecker'', kronecker_neg'']
  · rw [smallGamma_four]
    simp [← mul_kronecker_mul, genPauliR_mul, h23, neg_kronecker'', kronecker_neg'']
  · rw [smallGamma_four]
    simp [← mul_kronecker_mul, genPauliR_mul, h13, neg_kronecker'', kronecker_neg'']

end MultiBandExtension

end Papers.arxiv_2211_02362
