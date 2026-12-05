/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11998.Conjugation

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Conjugate Multivectors and Real Subalgebras

This module formalizes conjugate multivectors `\bar{a} = C a^* C^{-1}`, rotor and spinor
outer-product conjugation, orthonormal basis multivectors `\bgamma_A` in arbitrary signature
`(K, M)`, and the characterization of the real multivector subalgebra `\bar{a} = a`
(`arXiv:2212.11998`, Sec. 6.2).

## Main declarations

- `Papers.arxiv_2212_11998.conjMultivector`: conjugate multivector `C a^* Cᴴ` (= `C a^* C⁻¹`),
  multiplicativity, involution, rotor equivariance, and spinor
  outer-product conjugation.
- `Papers.arxiv_2212_11998.sigMultivectorMat`: ordered orthonormal basis multivector matrices
  in signature `(K, M)`, conjugation laws,
  universal spanning, and linear independence in even total dimension `K + M`.
- `Papers.arxiv_2212_11998.realMultivectorSubalgebra`,
  `Papers.arxiv_2212_11998.mem_realMultivectorSubalgebra_iff_coeff`: the real subalgebra
  `{a | \bar{a} = a}`, existential real/parity basis characterizations for all
  `(K, M)`, fixed-coefficient characterization for even `K + M`, and the `(3 + 1)` Dirac subalgebra.

## Source correspondence

- `\label{rotormultivector}` (conjugate rotors): `conjMultivector_std_rotor_conj`,
  `conjMultivector_alt_rotor_conj`.
- `\label{conjspinorouterproduct}`: `conjMultivector_spinorOuter_conjSpinor_std`,
  `conjMultivector_spinorOuter_conjSpinor_alt`.
- `\label{conjbasisvectorN}`, `\label{conjbasisvectoraN}`: `conjMultivector_std_sigBasisVecMat`,
  `conjMultivector_alt_sigBasisVecMat`, `conjMultivector_sigMultivectorMat`,
  `conjMultivector_sum_sigMultivectorMat`.
- `\label{conjaaKM}`: `realMultivectorSubalgebra`, `sigMultivectorMat_span_eq_top`,
  `mem_realMultivectorSubalgebra_iff_exists_coeffs`, `mem_realMultivectorSubalgebra_iff_coeff`,
  `mem_realMultivectorSubalgebra_iff_real_basis`,
  `mem_realMultivectorSubalgebra_dirac_iff_real_basis`,
  `mem_realMultivectorSubalgebra_iff_parity_basis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ### Private Matrix Conjugation Helpers -/

private theorem map_conj_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℂ).map (starRingEnd ℂ) = 1 := by ext i j; simp [Matrix.one_apply]

private theorem map_conj_smul {m : Type*} (c : ℂ) (A : Matrix m m ℂ) :
    (c • A).map (starRingEnd ℂ) = conj c • A.map (starRingEnd ℂ) := by ext i j; simp

private theorem map_conj_add {m : Type*} (A B : Matrix m m ℂ) :
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by ext; simp

private theorem map_conj_sub {m : Type*} (A B : Matrix m m ℂ) :
    (A - B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) - B.map (starRingEnd ℂ) := by ext; simp

private theorem map_conj_neg {m : Type*} (A : Matrix m m ℂ) :
    (-A).map (starRingEnd ℂ) = -(A.map (starRingEnd ℂ)) := by ext; simp

private theorem map_conj_mul {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private theorem map_conj_conjTranspose {m : Type*} (A : Matrix m m ℂ) :
    (Aᴴ).map (starRingEnd ℂ) = Aᵀ := by ext i j; simp

private theorem map_conj_map_conj {m : Type*} (A : Matrix m m ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by ext i j; simp

private theorem star_mulVec_eq {m : Type*} [Fintype m] (A : Matrix m m ℂ) (ψ : m → ℂ) :
    star (A *ᵥ ψ) = A.map (starRingEnd ℂ) *ᵥ star ψ := by ext; simp [Matrix.mulVec, dotProduct]

/-! ### 1. Conjugate Multivectors and Equivariance -/

/-- Conjugate multivector `\bar{a} = C a^* C^\dagger` (which equals `C a^* C^{-1}` since `C` is
unitary whenever `Eᵀ E = 1` and `E^* = E`, avoiding matrix-inverse totalization). -/
def conjMultivector (K M : ℕ)
    (E A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  conjOp K M E * A.map (starRingEnd ℂ) * (conjOp K M E)ᴴ

/-- Unfolding lemma for `conjMultivector`. -/
theorem conjMultivector_def (K M : ℕ)
    (E A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M E A = conjOp K M E * A.map (starRingEnd ℂ) * (conjOp K M E)ᴴ := (rfl)

/-- Equivalence with `C a^* C^{-1}` when `Eᵀ * E = 1` and `E^* = E`. -/
theorem conjMultivector_eq_mul_inv {K M : ℕ}
    (E A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) :
    conjMultivector K M E A = conjOp K M E * A.map (starRingEnd ℂ) * (conjOp K M E)⁻¹ := by
  rw [conjMultivector_def, Matrix.inv_eq_right_inv (conjOp_mul_conjTranspose K M E hE1 hE2)]

/-- Right multiplication identity `\bar{a} C = C a^*` when `Eᵀ * E = 1` and `E^* = E`. -/
theorem conjMultivector_mul_conjOp {K M : ℕ}
    (E A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) :
    conjMultivector K M E A * conjOp K M E = conjOp K M E * A.map (starRingEnd ℂ) := by
  rw [conjMultivector_def, Matrix.mul_assoc, conjOp_conjTranspose_mul K M E hE1 hE2,
    Matrix.mul_one]

@[simp] theorem conjMultivector_zero (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M E 0 = 0 := by
  have hz : (0 : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ).map
      (starRingEnd ℂ) = 0 := by ext; simp
  simp [conjMultivector_def, hz]

@[simp] theorem conjMultivector_add (K M : ℕ)
    (E A B : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M E (A + B) = conjMultivector K M E A + conjMultivector K M E B := by
  simp [conjMultivector_def, map_conj_add, mul_add, add_mul]

@[simp] theorem conjMultivector_sub (K M : ℕ)
    (E A B : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M E (A - B) = conjMultivector K M E A - conjMultivector K M E B := by
  simp [conjMultivector_def, map_conj_sub, mul_sub, sub_mul]

@[simp] theorem conjMultivector_neg (K M : ℕ)
    (E A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M E (-A) = -conjMultivector K M E A := by
  simp [conjMultivector_def, map_conj_neg]

@[simp] theorem conjMultivector_smul (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (c : ℂ)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M E (c • A) = conj c • conjMultivector K M E A := by
  simp [conjMultivector_def, map_conj_smul]

/-- `conjMultivector` is `ℝ`-linear with respect to real scalar multiplication. -/
theorem conjMultivector_smul_real (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (r : ℝ)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M E ((r : ℂ) • A) = (r : ℂ) • conjMultivector K M E A := by
  rw [conjMultivector_smul, Complex.conj_ofReal]

@[simp] theorem conjMultivector_one {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) :
    conjMultivector K M E 1 = 1 := by
  rw [conjMultivector_def, map_conj_one, Matrix.mul_one, conjOp_mul_conjTranspose K M E hE1 hE2]

@[simp] theorem conjMultivector_mul {K M : ℕ}
    (E A B : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) :
    conjMultivector K M E (A * B) = conjMultivector K M E A * conjMultivector K M E B := by
  simp only [conjMultivector_def, map_conj_mul, Matrix.mul_assoc]
  have hCC : (conjOp K M E)ᴴ * conjOp K M E = 1 := conjOp_conjTranspose_mul K M E hE1 hE2
  calc conjOp K M E * (A.map (starRingEnd ℂ) * (B.map (starRingEnd ℂ) * (conjOp K M E)ᴴ))
      = conjOp K M E * (A.map (starRingEnd ℂ) *
          (((conjOp K M E)ᴴ * conjOp K M E) * (B.map (starRingEnd ℂ) * (conjOp K M E)ᴴ))) := by
        rw [hCC, Matrix.one_mul]
    _ = conjOp K M E * (A.map (starRingEnd ℂ) * ((conjOp K M E)ᴴ *
          (conjOp K M E * (B.map (starRingEnd ℂ) * (conjOp K M E)ᴴ)))) := by
        simp only [Matrix.mul_assoc]

/-- Compatibility of multivector and spinor conjugation:
`\overline{a \psi} = \bar{a} \bar{\psi}` (`arXiv:2212.11998`, Sec. 6.2). -/
theorem conjMultivector_mulVec {K M : ℕ}
    (E A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E)
    (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjMultivector K M E A *ᵥ conjSpinor K M E ψ = conjSpinor K M E (A *ᵥ ψ) := by
  rw [conjMultivector_def, conjSpinor_def, conjSpinor_def, star_mulVec_eq, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, conjOp_conjTranspose_mul K M E hE1 hE2, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

/-- Double conjugation of a multivector is the identity whenever `C C^* = τ • 1` with
`τ^2 = 1` and `τ^* = τ`. -/
theorem conjMultivector_involutive_of_mul_conj {K M : ℕ}
    (E A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (τ : ℂ) (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hτ_sq : τ * τ = 1)
    (hτ_conj : conj τ = τ)
    (hC : conjOp K M E * (conjOp K M E).map (starRingEnd ℂ) = τ • 1) :
    conjMultivector K M E (conjMultivector K M E A) = A := by
  have hUH : (conjOp K M E)ᴴ * conjOp K M E = 1 := conjOp_conjTranspose_mul K M E hE1 hE2
  have hHU : conjOp K M E * (conjOp K M E)ᴴ = 1 := conjOp_mul_conjTranspose K M E hE1 hE2
  have hCconj : (conjOp K M E).map (starRingEnd ℂ) = τ • (conjOp K M E)ᴴ := by
    have h1 := congrArg ((conjOp K M E)ᴴ * ·) hC
    rw [← Matrix.mul_assoc, hUH, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
    exact h1
  have hCT : (conjOp K M E)ᵀ = τ • conjOp K M E := by
    have h1 := congrArg (Matrix.map · (starRingEnd ℂ)) hCconj
    rw [map_conj_map_conj, map_conj_smul, hτ_conj, map_conj_conjTranspose] at h1
    have h2 := congrArg (τ • ·) h1
    rw [smul_smul, hτ_sq, one_smul] at h2
    exact h2.symm
  have hHconj : ((conjOp K M E)ᴴ).map (starRingEnd ℂ) * (conjOp K M E)ᴴ = τ • 1 := by
    rw [map_conj_conjTranspose, hCT, smul_mul_assoc, hHU]
  rw [conjMultivector_def, conjMultivector_def, map_conj_mul, map_conj_mul, map_conj_map_conj]
  calc conjOp K M E * ((conjOp K M E).map (starRingEnd ℂ) * A *
          ((conjOp K M E)ᴴ).map (starRingEnd ℂ)) * (conjOp K M E)ᴴ
      = (conjOp K M E * (conjOp K M E).map (starRingEnd ℂ)) * A *
          (((conjOp K M E)ᴴ).map (starRingEnd ℂ) * (conjOp K M E)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (τ • 1) * A * (τ • 1) := by rw [hC, hHconj]
    _ = A := by simp [smul_smul, hτ_sq]

/-- Double conjugation is the identity for `conjOpStd` (`E = chiralSpinorMetric (K + M)`). -/
theorem conjMultivector_std_involutive (K M : ℕ)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M (chiralSpinorMetric (K + M))
      (conjMultivector K M (chiralSpinorMetric (K + M)) A) = A :=
  conjMultivector_involutive_of_mul_conj (K := K) (M := M) (chiralSpinorMetric (K + M)) A
    ((-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 1) / 4))
    (chiralSpinorMetric_transpose_mul _) (chiralSpinorMetric_map_conj _)
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]) (by simp)
    (by simpa [conjOpStd_def] using conjOpStd_mul_conj K M)

/-- Double conjugation is the identity for `conjOpAlt`
(`E = chiralAltSpinorMetric (K + M)`). -/
theorem conjMultivector_alt_involutive (K M : ℕ)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjMultivector K M (chiralAltSpinorMetric (K + M))
      (conjMultivector K M (chiralAltSpinorMetric (K + M)) A) = A :=
  conjMultivector_involutive_of_mul_conj (K := K) (M := M) (chiralAltSpinorMetric (K + M)) A
    ((-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 2) / 4))
    (chiralAltSpinorMetric_transpose_mul _) (chiralAltSpinorMetric_map_conj _)
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]) (by simp)
    (by simpa [conjOpAlt_def] using conjOpAlt_mul_conj K M)

/-- Rotor equivariance for multivector conjugation:
`\overline{R a \tilde{R}} = R \bar{a} \tilde{R}` whenever `C R^* = R C`. -/
theorem conjMultivector_rotor_conj {K M : ℕ}
    (E A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E)
    (R : spinGroup (TauCeti.realCliffordForm K M))
    (hC : conjOp K M E * (sigSpinMatrixRep K M R).map (starRingEnd ℂ) =
      sigSpinMatrixRep K M R * conjOp K M E) :
    conjMultivector K M E
        (sigSpinMatrixRep K M R * A *
          sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _))) =
      sigSpinMatrixRep K M R * conjMultivector K M E A *
        sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  let Rmat := sigSpinMatrixRep K M R
  let Rrev := sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _))
  have hRR : Rmat * Rrev = 1 := sigSpinMatrixRep_mul_reverse K M R
  have hrevR : Rrev * Rmat = 1 := sigSpinMatrixRep_reverse_mul K M R
  have hC_rev : conjOp K M E * Rrev.map (starRingEnd ℂ) = Rrev * conjOp K M E := by
    have h1 := congrArg (fun X ↦ Rrev * X * Rrev.map (starRingEnd ℂ)) hC
    rw [Matrix.mul_assoc Rrev, Matrix.mul_assoc (conjOp K M E), ← map_conj_mul, hRR,
      map_conj_one, Matrix.mul_one, ← Matrix.mul_assoc Rrev Rmat, hrevR, Matrix.one_mul] at h1
    exact h1.symm
  have hH_rev : Rrev.map (starRingEnd ℂ) * (conjOp K M E)ᴴ = (conjOp K M E)ᴴ * Rrev := by
    have h1 := congrArg (fun X ↦ (conjOp K M E)ᴴ * X * (conjOp K M E)ᴴ) hC_rev
    rw [← Matrix.mul_assoc (conjOp K M E)ᴴ (conjOp K M E), conjOp_conjTranspose_mul K M E hE1 hE2,
      Matrix.one_mul, Matrix.mul_assoc (conjOp K M E)ᴴ, Matrix.mul_assoc Rrev,
      conjOp_mul_conjTranspose K M E hE1 hE2, Matrix.mul_one] at h1
    exact h1
  rw [conjMultivector_def, conjMultivector_def, map_conj_mul, map_conj_mul]
  calc conjOp K M E * (Rmat.map (starRingEnd ℂ) * A.map (starRingEnd ℂ) *
          Rrev.map (starRingEnd ℂ)) * (conjOp K M E)ᴴ
      = (conjOp K M E * Rmat.map (starRingEnd ℂ)) * A.map (starRingEnd ℂ) *
          (Rrev.map (starRingEnd ℂ) * (conjOp K M E)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (Rmat * conjOp K M E) * A.map (starRingEnd ℂ) * ((conjOp K M E)ᴴ * Rrev) := by
        rw [hC, hH_rev]
    _ = Rmat * (conjOp K M E * A.map (starRingEnd ℂ) * (conjOp K M E)ᴴ) * Rrev := by
        simp only [Matrix.mul_assoc]

/-- Standard rotor equivariance `\overline{R a \tilde{R}} = R \bar{a} \tilde{R}`
(`conjOpStd`). -/
theorem conjMultivector_std_rotor_conj (K M : ℕ)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    conjMultivector K M (chiralSpinorMetric (K + M))
        (sigSpinMatrixRep K M R * A *
          sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _))) =
      sigSpinMatrixRep K M R * conjMultivector K M (chiralSpinorMetric (K + M)) A *
        sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  have hC := conjOpStd_mul_conj_sigSpinMatrixRep K M R
  rw [conjOpStd_def] at hC
  exact conjMultivector_rotor_conj (chiralSpinorMetric (K + M)) A
    (chiralSpinorMetric_transpose_mul _) (chiralSpinorMetric_map_conj _) R hC

/-- Alternative rotor equivariance `\overline{R a \tilde{R}} = R \bar{a} \tilde{R}`
(`conjOpAlt`). -/
theorem conjMultivector_alt_rotor_conj (K M : ℕ)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    conjMultivector K M (chiralAltSpinorMetric (K + M))
        (sigSpinMatrixRep K M R * A *
          sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _))) =
      sigSpinMatrixRep K M R * conjMultivector K M (chiralAltSpinorMetric (K + M)) A *
        sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  have hC := conjOpAlt_mul_conj_sigSpinMatrixRep K M R
  rw [conjOpAlt_def] at hC
  exact conjMultivector_rotor_conj (chiralAltSpinorMetric (K + M)) A
    (chiralAltSpinorMetric_transpose_mul _) (chiralAltSpinorMetric_map_conj _) R hC

/-- Conjugation of a spinor outer product `\psi \bar{\chi}\cdot`: `\overline{\psi
\bar{\chi}\cdot} = \sigma \bar{\psi} \chi\cdot`
when `Eᵀ = \sigma E`. -/
theorem conjMultivector_spinorOuter_conjSpinor {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hET : Eᵀ = σ • E)
    (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjMultivector K M E (spinorOuter E ψ (conjSpinor K M E χ)) =
      σ • spinorOuter E (conjSpinor K M E ψ) χ := by
  have houter_conj : ∀ u v : Fin (2 ^ ((K + M) / 2)) → ℂ,
      (spinorOuter E u v).map (starRingEnd ℂ) = spinorOuter E (star u) (star v) := fun u v ↦ by
    ext i j
    simp only [Matrix.map_apply, spinorOuter_apply, map_mul, Pi.star_apply, Complex.star_def,
      rowSpinor_def, Matrix.vecMul, dotProduct, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (starRingEnd ℂ) (E k j) = E k j := by simpa using congrFun (congrFun hE2 k) j
    rw [hk]
  have hCH : (conjOp K M E)ᴴ = (timelikeGamma K M)ᵀ * Eᵀ := by
    have hE_H : Eᴴ = Eᵀ := by ext i j; simpa using congrFun (congrFun hE2 j) i
    have hGT_H : ((timelikeGamma K M)ᵀ)ᴴ = (timelikeGamma K M)ᵀ := by
      ext i j; simpa using congrFun (congrFun (timelikeGamma_conjTranspose K M) j) i
    rw [conjOp_def, Matrix.conjTranspose_mul, hE_H, hGT_H]
  have hCEC : (conjOp K M E)ᴴ * E * (conjOp K M E)ᴴ = σ • E := by
    rw [hCH]
    calc ((timelikeGamma K M)ᵀ * Eᵀ) * E * ((timelikeGamma K M)ᵀ * Eᵀ)
        = (timelikeGamma K M)ᵀ * (Eᵀ * E) * (timelikeGamma K M)ᵀ * Eᵀ := by
          simp only [Matrix.mul_assoc]
      _ = ((timelikeGamma K M)ᵀ * (timelikeGamma K M)ᵀ) * Eᵀ := by rw [hE1, Matrix.mul_one]
      _ = (timelikeGamma K M * timelikeGamma K M)ᵀ * Eᵀ := by rw [← Matrix.transpose_mul]
      _ = σ • E := by rw [timelikeGamma_mul_self, Matrix.transpose_one, Matrix.one_mul, hET]
  have hstar_conj : star (conjSpinor K M E χ) = χ ᵥ* (conjOp K M E)ᴴ := by
    rw [conjSpinor_def, star_mulVec_eq, star_star, ← Matrix.vecMul_transpose]; rfl
  rw [conjMultivector_def, houter_conj, mul_spinorOuter, ← conjSpinor_def, spinorOuter_def,
    Matrix.vecMulVec_mul, hstar_conj, rowSpinor_def, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    ← Matrix.mul_assoc (conjOp K M E)ᴴ E, hCEC, Matrix.vecMul_smul, Matrix.vecMulVec_smul,
    ← rowSpinor_def, ← spinorOuter_def]

/-- Outer-product conjugation for `chiralSpinorMetric (K + M)`.
-/
theorem conjMultivector_spinorOuter_conjSpinor_std (K M : ℕ)
    (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjMultivector K M (chiralSpinorMetric (K + M))
        (spinorOuter (chiralSpinorMetric (K + M)) ψ
          (conjSpinor K M (chiralSpinorMetric (K + M)) χ)) =
      ((-1 : ℂ) ^ ((K + M + 1) / 4)) •
        spinorOuter (chiralSpinorMetric (K + M))
          (conjSpinor K M (chiralSpinorMetric (K + M)) ψ) χ :=
  conjMultivector_spinorOuter_conjSpinor (chiralSpinorMetric (K + M)) _
    (chiralSpinorMetric_transpose_mul _) (chiralSpinorMetric_map_conj _)
    (chiralSpinorMetric_transpose_eq _) ψ χ

/-- Outer-product conjugation for
`chiralAltSpinorMetric (K + M)`. -/
theorem conjMultivector_spinorOuter_conjSpinor_alt (K M : ℕ)
    (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjMultivector K M (chiralAltSpinorMetric (K + M))
        (spinorOuter (chiralAltSpinorMetric (K + M)) ψ
          (conjSpinor K M (chiralAltSpinorMetric (K + M)) χ)) =
      ((-1 : ℂ) ^ ((K + M + 2) / 4)) •
        spinorOuter (chiralAltSpinorMetric (K + M))
          (conjSpinor K M (chiralAltSpinorMetric (K + M)) ψ) χ :=
  conjMultivector_spinorOuter_conjSpinor (chiralAltSpinorMetric (K + M)) _
    (chiralAltSpinorMetric_transpose_mul _) (chiralAltSpinorMetric_map_conj _)
    (chiralAltSpinorMetric_transpose_eq _) ψ χ

/-! ### 2. Basis Multivector Conjugation and the Real Subalgebra -/

/-- Orthonormal basis `p`-vector matrix `\bgamma_A` in signature `(K, M)`, ordered by `<` on
`Fin (K + M)`. -/
def sigMultivectorMat (K M : ℕ) (s : Finset (Fin (K + M))) :
    Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  ((s.sort (· ≤ ·)).map (sigBasisVecMat K M)).prod

/-- Unfolding lemma for `sigMultivectorMat`. -/
theorem sigMultivectorMat_def (K M : ℕ) (s : Finset (Fin (K + M))) :
    sigMultivectorMat K M s = ((s.sort (· ≤ ·)).map (sigBasisVecMat K M)).prod := (rfl)

@[simp] theorem sigMultivectorMat_empty (K M : ℕ) : sigMultivectorMat K M ∅ = 1 := by
  simp [sigMultivectorMat_def]

@[simp] theorem sigMultivectorMat_singleton (K M : ℕ) (a : Fin (K + M)) :
    sigMultivectorMat K M {a} = sigBasisVecMat K M a := by simp [sigMultivectorMat_def]

/-- Conjugation of an orthonormal basis vector:
`\bar{\bgamma}_a = (s_E (-1)^M) \bgamma_a` for both spacelike and timelike `a`. -/
theorem conjMultivector_sigBasisVecMat {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (a : Fin (K + M)) :
    conjMultivector K M E (sigBasisVecMat K M a) =
      (s_E * (-1 : ℂ) ^ M) • sigBasisVecMat K M a := by
  rw [conjMultivector_def, conjOp_mul_sigBasisVecMat_map_conj E s_E σ hE1 hEsq hET hσ hE a,
    smul_mul_assoc, Matrix.mul_assoc, conjOp_mul_conjTranspose K M E hE1 hE2, Matrix.mul_one]

/-- Conjugation of an orthonormal basis vector under `conjOpStd`.
-/
theorem conjMultivector_std_sigBasisVecMat (K M : ℕ) (a : Fin (K + M)) :
    conjMultivector K M (chiralSpinorMetric (K + M)) (sigBasisVecMat K M a) =
      ((-1 : ℂ) ^ ((K + M + 3) / 2) * (-1 : ℂ) ^ M) • sigBasisVecMat K M a :=
  conjMultivector_sigBasisVecMat (chiralSpinorMetric (K + M))
    ((-1 : ℂ) ^ ((K + M + 3) / 2)) ((-1 : ℂ) ^ ((K + M + 1) / 4))
    (chiralSpinorMetric_transpose_mul _) (chiralSpinorMetric_map_conj _)
    (chiralSpinorMetric_mul_self _) (chiralSpinorMetric_transpose_eq _)
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (sigBasisVecMat_transpose_mul_chiralSpinorMetric K M) a

/-- Conjugation of an orthonormal basis vector under `conjOpAlt`.
-/
theorem conjMultivector_alt_sigBasisVecMat (K M : ℕ) (a : Fin (K + M)) :
    conjMultivector K M (chiralAltSpinorMetric (K + M)) (sigBasisVecMat K M a) =
      ((-1 : ℂ) ^ ((K + M) / 2) * (-1 : ℂ) ^ M) • sigBasisVecMat K M a :=
  conjMultivector_sigBasisVecMat (chiralAltSpinorMetric (K + M))
    ((-1 : ℂ) ^ ((K + M) / 2)) ((-1 : ℂ) ^ ((K + M + 2) / 4))
    (chiralAltSpinorMetric_transpose_mul _) (chiralAltSpinorMetric_map_conj _)
    (chiralAltSpinorMetric_mul_self _) (chiralAltSpinorMetric_transpose_eq _)
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (sigBasisVecMat_transpose_mul_chiralAltSpinorMetric K M) a

/-- Conjugation of an orthonormal basis `p`-vector:
`\bar{\bgamma}_A = (s_E (-1)^M)^{|A|} \bgamma_A`. -/
theorem conjMultivector_sigMultivectorMat {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (s : Finset (Fin (K + M))) :
    conjMultivector K M E (sigMultivectorMat K M s) =
      (s_E * (-1 : ℂ) ^ M) ^ s.card • sigMultivectorMat K M s := by
  have hlist : ∀ l : List (Fin (K + M)),
      conjMultivector K M E (l.map (sigBasisVecMat K M)).prod =
        (s_E * (-1 : ℂ) ^ M) ^ l.length • (l.map (sigBasisVecMat K M)).prod := fun l ↦ by
    induction l with
    | nil => simp [conjMultivector_one E hE1 hE2]
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons,
        conjMultivector_mul E _ _ hE1 hE2, ih,
        conjMultivector_sigBasisVecMat E s_E σ hE1 hE2 hEsq hET hσ hE a,
        smul_mul_smul_comm, pow_succ']
  rw [sigMultivectorMat_def, hlist (s.sort (· ≤ ·)), Finset.length_sort]

/-- Basis expansion of a conjugate multivector (`\label{conjbasisvectorN}`, L3031--3034):
`\overline{\sum_A c_A \bgamma_A} = \sum_A c_A^* (s_E (-1)^M)^{|A|} \bgamma_A`. -/
theorem conjMultivector_sum_sigMultivectorMat {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (c : Finset (Fin (K + M)) → ℂ) :
    conjMultivector K M E (∑ s : Finset (Fin (K + M)), c s • sigMultivectorMat K M s) =
      ∑ s : Finset (Fin (K + M)),
        (starRingEnd ℂ (c s) * (s_E * (-1 : ℂ) ^ M) ^ s.card) • sigMultivectorMat K M s := by
  have hsum : ∀ (t : Finset (Finset (Fin (K + M))))
      (f : Finset (Fin (K + M)) →
        Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ),
      conjMultivector K M E (∑ s ∈ t, f s) = ∑ s ∈ t, conjMultivector K M E (f s) := by
    intro t f
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, conjMultivector_add, ih, Finset.sum_insert ha]
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [conjMultivector_smul, conjMultivector_sigMultivectorMat E s_E σ hE1 hE2 hEsq hET hσ hE s,
    smul_smul]

/-- The real subalgebra `{a | \bar{a} = a}` of multivectors fixed by conjugation. -/
def realMultivectorSubalgebra (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) :
    Subalgebra ℝ (Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) where
  carrier := {A | conjMultivector K M E A = A}
  mul_mem' {A B} hA hB := by
    change conjMultivector K M E (A * B) = A * B
    rw [conjMultivector_mul E A B hE1 hE2, hA, hB]
  one_mem' := conjMultivector_one E hE1 hE2
  add_mem' {A B} hA hB := by
    change conjMultivector K M E (A + B) = A + B
    rw [conjMultivector_add, hA, hB]
  zero_mem' := conjMultivector_zero K M E
  algebraMap_mem' r := by
    change conjMultivector K M E (algebraMap ℝ _ r) = algebraMap ℝ _ r
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (Matrix _ _ ℂ), Algebra.algebraMap_eq_smul_one,
      Complex.coe_algebraMap, conjMultivector_smul_real, conjMultivector_one E hE1 hE2]

@[simp] theorem mem_realMultivectorSubalgebra_iff (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    A ∈ realMultivectorSubalgebra K M E hE1 hE2 ↔ conjMultivector K M E A = A := Iff.rfl

private theorem list_prod_smul_eq {m : Type*} [Fintype m] [DecidableEq m] {α : Type*}
    (c : α → ℂ) (f : α → Matrix m m ℂ) (l : List α) :
    (l.map fun a ↦ c a • f a).prod = (l.map c).prod • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

private theorem sigMultivectorMat_eq_smul_evenMultivectorMat (K M : ℕ) (hKM : (K + M) % 2 = 0)
    (s : Finset (Fin (K + M))) :
    sigMultivectorMat K M s =
      (∏ a ∈ s, (if a.val < K then (1 : ℂ) else Complex.I)) •
        evenMultivectorMat ((K + M) / 2)
          (s.map (Fin.castOrderIso (by omega : K + M = 2 * ((K + M) / 2))).toEquiv.toEmbedding) :=
  by
  let e : Fin (K + M) ≃o Fin (2 * ((K + M) / 2)) :=
    Fin.castOrderIso (by omega : K + M = 2 * ((K + M) / 2))
  have ha_eq : ∀ a : Fin (K + M), (⟨a.val, by omega⟩ : Fin (2 * ((K + M) / 2))) = e a :=
    fun _ ↦ Fin.ext rfl
  have hfun : sigBasisVecMat K M = fun a ↦
      (if a.val < K then (1 : ℂ) else Complex.I) • evenBasisVecMat ((K + M) / 2) (e a) := by
    ext a i j
    simp only [sigBasisVecMat_def, chiralBasisVecMat_of_even hKM, ha_eq]
    split_ifs <;> simp
  have hsort : (s.sort (· ≤ ·)).map e = (s.map e.toEquiv.toEmbedding).sort (· ≤ ·) :=
    Finset.map_sort (r := (· ≤ ·)) (r' := (· ≤ ·)) e.toEquiv.toEmbedding s
      fun _ _ _ _ ↦ e.le_iff_le.symm
  have hprod : ((s.sort (· ≤ ·)).map fun a ↦ if a.val < K then (1 : ℂ) else Complex.I).prod =
      ∏ a ∈ s, (if a.val < K then (1 : ℂ) else Complex.I) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, s.sort_eq]; rfl
  have hmap : ((s.sort (· ≤ ·)).map fun a ↦ evenBasisVecMat ((K + M) / 2) (e a)) =
      ((s.sort (· ≤ ·)).map e).map (evenBasisVecMat ((K + M) / 2)) := by
    rw [List.map_map]; rfl
  rw [sigMultivectorMat_def, hfun,
    list_prod_smul_eq _ (fun a ↦ evenBasisVecMat ((K + M) / 2) (e a)),
    hprod, hmap, hsort, ← evenMultivectorMat_def]

/-- Linear independence of the `2^(K + M)` orthonormal basis multivector matrices in any even
total dimension `(K + M) % 2 = 0`. -/
theorem sigMultivectorMat_linearIndependent (K M : ℕ) (hKM : (K + M) % 2 = 0) :
    LinearIndependent ℂ (sigMultivectorMat K M) := by
  let e : Fin (K + M) ≃o Fin (2 * ((K + M) / 2)) :=
    Fin.castOrderIso (by omega : K + M = 2 * ((K + M) / 2))
  let φ : Finset (Fin (K + M)) ≃ Finset (Fin (2 * ((K + M) / 2))) :=
    { toFun := fun s ↦ s.map e.toEquiv.toEmbedding
      invFun := fun t ↦ t.map e.symm.toEquiv.toEmbedding
      left_inv := fun s ↦ by ext a; simp [e]
      right_inv := fun t ↦ by ext b; simp [e] }
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  let w : Finset (Fin (K + M)) → ℂ :=
    fun u ↦ ∏ a ∈ u, (if a.val < K then (1 : ℂ) else Complex.I)
  have hw : w s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ by split_ifs <;> norm_num
  have hsum : ∑ t : Finset (Fin (2 * ((K + M) / 2))),
      (c (φ.symm t) * w (φ.symm t)) • evenMultivectorMat ((K + M) / 2) t = 0 := by
    rw [← hc]
    refine (Fintype.sum_equiv φ _ _ fun u ↦ ?_).symm
    change c u • sigMultivectorMat K M u =
      (c (φ.symm (φ u)) * w (φ.symm (φ u))) • evenMultivectorMat ((K + M) / 2) (φ u)
    rw [φ.symm_apply_apply u, sigMultivectorMat_eq_smul_evenMultivectorMat K M hKM u, smul_smul]
    rfl
  have hc0 := Fintype.linearIndependent_iff.mp
    (evenMultivectorMat_linearIndependent ((K + M) / 2)) _ hsum (φ s)
  rw [φ.symm_apply_apply s] at hc0
  exact (mul_eq_zero.mp hc0).resolve_right hw

/-- Spanning property of `sigMultivectorMat K M` in `Matrix (Fin (2 ^ ((K + M) / 2))) ... ℂ` for
all signatures `(K, M)`. -/
theorem sigMultivectorMat_span_eq_top (K M : ℕ) :
    Submodule.span ℂ (Set.range (sigMultivectorMat K M)) = ⊤ := by
  let n := (K + M) / 2
  let ι : Fin (2 * n) ↪o Fin (K + M) :=
    OrderEmbedding.ofStrictMono (Fin.castLE (by omega)) fun _ _ h ↦ h
  have hchiral : ∀ a : Fin (2 * n), chiralBasisVecMat (K + M) (ι a) = evenBasisVecMat n a := by
    intro a
    rcases Nat.mod_two_eq_zero_or_one (K + M) with hKM | hKM
    · rw [chiralBasisVecMat_of_even hKM]
      exact congrArg (evenBasisVecMat n) (Fin.ext rfl)
    · rw [chiralBasisVecMat_of_odd hKM, oddBasisVecMat_of_lt a.isLt]
      exact congrArg (evenBasisVecMat n) (Fin.ext rfl)
  have hspan : ∀ t : Finset (Fin (2 * n)),
      evenMultivectorMat n t ∈ Submodule.span ℂ (Set.range (sigMultivectorMat K M)) := by
    intro t
    let w : ℂ := ∏ a ∈ t, (if (ι a).val < K then (1 : ℂ) else Complex.I)
    have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ by split_ifs <;> norm_num
    have hsort : (t.map ι.toEmbedding).sort (· ≤ ·) = (t.sort (· ≤ ·)).map ι :=
      (Finset.map_sort (r := (· ≤ ·)) (r' := (· ≤ ·)) ι.toEmbedding t
        fun _ _ _ _ ↦ ι.le_iff_le.symm).symm
    have hprod_w : ((t.sort (· ≤ ·)).map fun a ↦
        if (ι a).val < K then (1 : ℂ) else Complex.I).prod = w := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, t.sort_eq]; rfl
    have heq : sigMultivectorMat K M (t.map ι.toEmbedding) = w • evenMultivectorMat n t := by
      rw [sigMultivectorMat_def, hsort, List.map_map]
      have hfun : (sigBasisVecMat K M ∘ ⇑ι) =
          fun a ↦ (if (ι a).val < K then (1 : ℂ) else Complex.I) • evenBasisVecMat n a := by
        ext a i j
        simp only [Function.comp_apply, sigBasisVecMat_def, hchiral a, Matrix.smul_apply,
          smul_eq_mul]
        split_ifs <;> simp
      rw [hfun, list_prod_smul_eq _ (evenBasisVecMat n), hprod_w, evenMultivectorMat_def]
    have hmem : sigMultivectorMat K M (t.map ι.toEmbedding) ∈
        Submodule.span ℂ (Set.range (sigMultivectorMat K M)) :=
      Submodule.subset_span ⟨t.map ι.toEmbedding, rfl⟩
    rw [heq] at hmem
    simpa [smul_smul, inv_mul_cancel₀ hw] using
      Submodule.smul_mem (Submodule.span ℂ (Set.range (sigMultivectorMat K M))) w⁻¹ hmem
  rw [eq_top_iff, ← evenMultivectorMat_span_eq_top n, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact hspan t

/-- Every matrix in `2 ^ ((K + M) / 2)` dimensions expands uniquely in the orthonormal basis
`sigMultivectorMat K M` when `(K + M) % 2 = 0`. -/
theorem existsUnique_sigMultivectorMat_coeffs (K M : ℕ) (hKM : (K + M) % 2 = 0)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    ∃! c : Finset (Fin (K + M)) → ℂ, A = ∑ s, c s • sigMultivectorMat K M s := by
  have hmem : A ∈ Submodule.span ℂ (Set.range (sigMultivectorMat K M)) := by
    rw [sigMultivectorMat_span_eq_top K M]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨c, hc.symm, fun c' hc' ↦ funext fun s ↦ ?_⟩
  have h0 : ∑ t, (c' t - c t) • sigMultivectorMat K M t = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hc', ← hc, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (sigMultivectorMat_linearIndependent K M hKM) _ h0 s)

private theorem sq_eq_one_of_transpose_mul_eq_smul {K M : ℕ} (hKM0 : 0 < K + M)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E : ℂ)
    (hE1 : Eᵀ * E = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a)) :
    s_E * s_E = 1 := by
  let a : Fin (K + M) := ⟨0, hKM0⟩
  let A := sigBasisVecMat K M a
  let ca : ℂ := if a.val < K then 1 else -1
  have hca : ca ≠ 0 := by dsimp [ca]; split_ifs <;> norm_num
  have hAA : A * A = ca • 1 := sigBasisVecMat_mul_self K M a
  have hLHS : Aᵀ * (Aᵀ * E) = ca • E := by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hAA, Matrix.transpose_smul,
      Matrix.transpose_one, smul_mul_assoc, Matrix.one_mul]
  have hRHS : Aᵀ * (Aᵀ * E) = (s_E * s_E * ca) • E := by
    rw [hE a, Matrix.mul_smul, ← Matrix.mul_assoc, hE a, Matrix.smul_mul, Matrix.mul_assoc, hAA,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
  have hmat : ca • (1 : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) =
      (s_E * s_E * ca) • 1 := by
    have h1 := congrArg (Eᵀ * ·) (hLHS.symm.trans hRHS)
    rw [Matrix.mul_smul, Matrix.mul_smul, hE1] at h1
    exact h1
  let i0 : Fin (2 ^ ((K + M) / 2)) := ⟨0, Nat.two_pow_pos _⟩
  have hentry := congrArg (fun M : Matrix _ _ ℂ ↦ M i0 i0) hmat
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  exact mul_right_cancel₀ hca (by simpa [one_mul] using hentry.symm)

/-- A linear combination `\sum_A c_A \bgamma_A` belongs to `realMultivectorSubalgebra` whenever
`c_A^* = (s_E (-1)^M)^{|A|} c_A`. -/
theorem sum_sigMultivectorMat_mem_realMultivectorSubalgebra {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (c : Finset (Fin (K + M)) → ℂ)
    (hc : ∀ s : Finset (Fin (K + M)),
      starRingEnd ℂ (c s) = (s_E * (-1 : ℂ) ^ M) ^ s.card * c s) :
    (∑ s : Finset (Fin (K + M)), c s • sigMultivectorMat K M s) ∈
      realMultivectorSubalgebra K M E hE1 hE2 := by
  rw [mem_realMultivectorSubalgebra_iff,
    conjMultivector_sum_sigMultivectorMat E s_E σ hE1 hE2 hEsq hET hσ hE c]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [hc s]
  by_cases hKM0 : K + M = 0
  · have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a _ ↦ absurd a.isLt (by omega)
    simp [hs0]
  · have hsE : s_E * s_E = 1 :=
      sq_eq_one_of_transpose_mul_eq_smul (Nat.pos_of_ne_zero hKM0) E s_E hE1 hE
    have hbase : (s_E * (-1 : ℂ) ^ M) * (s_E * (-1 : ℂ) ^ M) = 1 := by
      calc (s_E * (-1 : ℂ) ^ M) * (s_E * (-1 : ℂ) ^ M)
          = (s_E * s_E) * ((-1 : ℂ) ^ M * (-1 : ℂ) ^ M) := by ring
        _ = 1 := by rw [hsE, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    calc (s_E * (-1 : ℂ) ^ M) ^ s.card * c s * (s_E * (-1 : ℂ) ^ M) ^ s.card
        = ((s_E * (-1 : ℂ) ^ M) * (s_E * (-1 : ℂ) ^ M)) ^ s.card * c s := by
          rw [mul_pow]; ring
      _ = c s := by rw [hbase, one_pow, one_mul]

/-- Complete coefficient characterization of `realMultivectorSubalgebra` in even total dimension
`(K + M) % 2 = 0`. -/
theorem mem_realMultivectorSubalgebra_iff_coeff {K M : ℕ} (hKM : (K + M) % 2 = 0)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (c : Finset (Fin (K + M)) → ℂ) (hA : A = ∑ s, c s • sigMultivectorMat K M s) :
    A ∈ realMultivectorSubalgebra K M E hE1 hE2 ↔
      ∀ s : Finset (Fin (K + M)),
        starRingEnd ℂ (c s) = (s_E * (-1 : ℂ) ^ M) ^ s.card * c s := by
  refine ⟨fun hmem s ↦ ?_, fun hc ↦ hA ▸
    sum_sigMultivectorMat_mem_realMultivectorSubalgebra E s_E σ hE1 hE2 hEsq hET hσ hE c hc⟩
  rw [mem_realMultivectorSubalgebra_iff, hA,
    conjMultivector_sum_sigMultivectorMat E s_E σ hE1 hE2 hEsq hET hσ hE c] at hmem
  have h0 : ∑ t : Finset (Fin (K + M)),
      (starRingEnd ℂ (c t) * (s_E * (-1 : ℂ) ^ M) ^ t.card - c t) •
        sigMultivectorMat K M t = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hmem, sub_self]
  have hs := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (sigMultivectorMat_linearIndependent K M hKM) _ h0 s)
  by_cases hKM0 : K + M = 0
  · have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a _ ↦ absurd a.isLt (by omega)
    simpa [hs0] using hs
  · have hsE : s_E * s_E = 1 :=
      sq_eq_one_of_transpose_mul_eq_smul (Nat.pos_of_ne_zero hKM0) E s_E hE1 hE
    have hbase : (s_E * (-1 : ℂ) ^ M) * (s_E * (-1 : ℂ) ^ M) = 1 := by
      calc (s_E * (-1 : ℂ) ^ M) * (s_E * (-1 : ℂ) ^ M)
          = (s_E * s_E) * ((-1 : ℂ) ^ M * (-1 : ℂ) ^ M) := by ring
        _ = 1 := by rw [hsE, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have hmul := congrArg (· * (s_E * (-1 : ℂ) ^ M) ^ s.card) hs
    rw [mul_assoc, ← mul_pow, hbase, one_pow, mul_one, mul_comm (c s)] at hmul
    exact hmul

/-- Existence-of-coefficients characterization of `realMultivectorSubalgebra` across all
signatures `(K, M)`. -/
theorem mem_realMultivectorSubalgebra_iff_exists_coeffs {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    A ∈ realMultivectorSubalgebra K M E hE1 hE2 ↔
      ∃ c : Finset (Fin (K + M)) → ℂ, A = ∑ s, c s • sigMultivectorMat K M s ∧
        ∀ s : Finset (Fin (K + M)),
          starRingEnd ℂ (c s) = (s_E * (-1 : ℂ) ^ M) ^ s.card * c s := by
  refine ⟨fun hmem ↦ ?_, fun ⟨c, hA, hc⟩ ↦ hA ▸
    sum_sigMultivectorMat_mem_realMultivectorSubalgebra E s_E σ hE1 hE2 hEsq hET hσ hE c hc⟩
  have hmem_span : A ∈ Submodule.span ℂ (Set.range (sigMultivectorMat K M)) := by
    rw [sigMultivectorMat_span_eq_top K M]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem_span
  let α : ℂ := s_E * (-1 : ℂ) ^ M
  let c' : Finset (Fin (K + M)) → ℂ :=
    fun s ↦ (1 / 2 : ℂ) * (c s + α ^ s.card * starRingEnd ℂ (c s))
  refine ⟨c', ?_, ?_⟩
  · have hconj : conjMultivector K M E A = A :=
      (mem_realMultivectorSubalgebra_iff K M E hE1 hE2 A).mp hmem
    have hsum_conj : ∑ s : Finset (Fin (K + M)),
        (α ^ s.card * starRingEnd ℂ (c s)) • sigMultivectorMat K M s = A := by
      calc ∑ s : Finset (Fin (K + M)),
            (α ^ s.card * starRingEnd ℂ (c s)) • sigMultivectorMat K M s
          = ∑ s : Finset (Fin (K + M)),
              (starRingEnd ℂ (c s) * α ^ s.card) • sigMultivectorMat K M s := by
            refine Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]
        _ = conjMultivector K M E (∑ s, c s • sigMultivectorMat K M s) :=
            (conjMultivector_sum_sigMultivectorMat E s_E σ hE1 hE2 hEsq hET hσ hE c).symm
        _ = A := by rw [hc, hconj]
    calc A = (1 / 2 : ℂ) • (A + A) := by module
      _ = (1 / 2 : ℂ) • ((∑ s, c s • sigMultivectorMat K M s) +
            ∑ s, (α ^ s.card * starRingEnd ℂ (c s)) • sigMultivectorMat K M s) := by
          rw [hc, hsum_conj]
      _ = ∑ s, c' s • sigMultivectorMat K M s := by
          rw [← Finset.sum_add_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← add_smul, smul_smul]
  · intro s
    have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    by_cases hKM0 : K + M = 0
    · have hs0 : s = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun a _ ↦ absurd a.isLt (by omega)
      simp [c', hs0, mul_add, h2]; ring
    · have hsE : s_E * s_E = 1 :=
        sq_eq_one_of_transpose_mul_eq_smul (Nat.pos_of_ne_zero hKM0) E s_E hE1 hE
      have hconj_sE : starRingEnd ℂ s_E = s_E := by
        rcases mul_self_eq_one_iff.mp hsE with rfl | rfl <;> simp
      have hconj_α : starRingEnd ℂ α = α := by simp [α, hconj_sE]
      have hα_sq : α * α = 1 := by
        calc α * α = (s_E * s_E) * ((-1 : ℂ) ^ M * (-1 : ℂ) ^ M) := by dsimp [α]; ring
          _ = 1 := by rw [hsE, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      have hα_pow_sq : α ^ s.card * α ^ s.card = 1 := by
        rw [← mul_pow, hα_sq, one_pow]
      dsimp [c']
      calc starRingEnd ℂ ((1 / 2 : ℂ) * (c s + α ^ s.card * starRingEnd ℂ (c s)))
          = (1 / 2 : ℂ) * (starRingEnd ℂ (c s) + α ^ s.card * c s) := by
            simp [map_mul, map_add, map_pow, hconj_α, h2]
        _ = α ^ s.card * ((1 / 2 : ℂ) * (c s + α ^ s.card * starRingEnd ℂ (c s))) := by
            calc (1 / 2 : ℂ) * (starRingEnd ℂ (c s) + α ^ s.card * c s)
                = (1 / 2 : ℂ) * ((α ^ s.card * α ^ s.card) * starRingEnd ℂ (c s) +
                    α ^ s.card * c s) := by rw [hα_pow_sq, one_mul]
              _ = α ^ s.card * ((1 / 2 : ℂ) * (c s + α ^ s.card * starRingEnd ℂ (c s))) := by
                  ring

/-- Positive-sign case of `\label{conjaaKM}` (L3062--3065): when `s_E (-1)^M = 1`, a multivector
belongs to `realMultivectorSubalgebra` iff every orthonormal basis coefficient is real. -/
theorem mem_realMultivectorSubalgebra_iff_coeff_im_eq_zero {K M : ℕ} (hKM : (K + M) % 2 = 0)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (hsign : s_E * (-1 : ℂ) ^ M = 1)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (c : Finset (Fin (K + M)) → ℂ) (hA : A = ∑ s, c s • sigMultivectorMat K M s) :
    A ∈ realMultivectorSubalgebra K M E hE1 hE2 ↔ ∀ s : Finset (Fin (K + M)), (c s).im = 0 := by
  rw [mem_realMultivectorSubalgebra_iff_coeff hKM E s_E σ hE1 hE2 hEsq hET hσ hE A c hA]
  simp [hsign, Complex.conj_eq_iff_im]

/-- Existential real-basis characterization of `\label{conjaaKM}` when `s_E (-1)^M = 1`:
for all `(K, M)`, the real subalgebra consists precisely of real linear combinations of
`sigMultivectorMat K M s`. -/
theorem mem_realMultivectorSubalgebra_iff_real_basis {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (hsign : s_E * (-1 : ℂ) ^ M = 1)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    A ∈ realMultivectorSubalgebra K M E hE1 hE2 ↔
      ∃ r : Finset (Fin (K + M)) → ℝ, A = ∑ s, (r s : ℂ) • sigMultivectorMat K M s := by
  refine ⟨fun hmem ↦ ?_, fun ⟨r, hA⟩ ↦ ?_⟩
  · obtain ⟨c, hA, hc⟩ :=
      (mem_realMultivectorSubalgebra_iff_exists_coeffs E s_E σ hE1 hE2 hEsq hET hσ hE A).mp hmem
    refine ⟨fun s ↦ (c s).re, ?_⟩
    rw [hA]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (· • sigMultivectorMat K M s) ?_
    have him : (c s).im = 0 := by simpa [hsign, Complex.conj_eq_iff_im] using hc s
    exact (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)).symm
  · rw [hA]
    exact sum_sigMultivectorMat_mem_realMultivectorSubalgebra E s_E σ hE1 hE2 hEsq hET hσ hE
      (fun s ↦ (r s : ℂ)) fun s ↦ by rw [hsign, one_pow, one_mul, Complex.conj_ofReal]

/-- Explicit `(3 + 1)`-dimensional Dirac algebra instance of `\label{conjaaKM}` (L3063): with
`E = chiralSpinorMetric (3 + 1)`, the real subalgebra consists of real linear combinations of
`sigMultivectorMat 3 1 s`. -/
theorem mem_realMultivectorSubalgebra_dirac_iff_real_basis
    (A : Matrix (Fin (2 ^ ((3 + 1) / 2))) (Fin (2 ^ ((3 + 1) / 2))) ℂ) :
    A ∈ realMultivectorSubalgebra 3 1 (chiralSpinorMetric (3 + 1))
        (chiralSpinorMetric_transpose_mul (3 + 1)) (chiralSpinorMetric_map_conj (3 + 1)) ↔
      ∃ r : Finset (Fin (3 + 1)) → ℝ, A = ∑ s, (r s : ℂ) • sigMultivectorMat 3 1 s :=
  mem_realMultivectorSubalgebra_iff_real_basis (K := 3) (M := 1)
    (chiralSpinorMetric (3 + 1)) ((-1 : ℂ) ^ ((3 + 1 + 3) / 2))
    ((-1 : ℂ) ^ ((3 + 1 + 1) / 4))
    (chiralSpinorMetric_transpose_mul (3 + 1)) (chiralSpinorMetric_map_conj (3 + 1))
    (chiralSpinorMetric_mul_self (3 + 1)) (chiralSpinorMetric_transpose_eq (3 + 1))
    (by norm_num) (sigBasisVecMat_transpose_mul_chiralSpinorMetric 3 1) (by norm_num) A

/-- Negative-sign case of `\label{conjaaKM}` (L3066--3069): when `s_E (-1)^M = -1`, a
multivector belongs to `realMultivectorSubalgebra` iff even-grade coefficients are real and
odd-grade coefficients are pure imaginary. -/
theorem mem_realMultivectorSubalgebra_iff_coeff_parity {K M : ℕ} (hKM : (K + M) % 2 = 0)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (hsign : s_E * (-1 : ℂ) ^ M = -1)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (c : Finset (Fin (K + M)) → ℂ) (hA : A = ∑ s, c s • sigMultivectorMat K M s) :
    A ∈ realMultivectorSubalgebra K M E hE1 hE2 ↔
      ∀ s : Finset (Fin (K + M)),
        (Even s.card → (c s).im = 0) ∧ (Odd s.card → (c s).re = 0) := by
  rw [mem_realMultivectorSubalgebra_iff_coeff hKM E s_E σ hE1 hE2 hEsq hET hσ hE A c hA]
  refine ⟨fun h s ↦ ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩, fun h s ↦ ?_⟩
  · have hs := h s
    rw [hsign, hev.neg_one_pow, one_mul, Complex.conj_eq_iff_im] at hs
    exact hs
  · have hs := h s
    rw [hsign, hodd.neg_one_pow, neg_one_mul] at hs
    have hre := congrArg Complex.re hs
    simp only [Complex.conj_re, Complex.neg_re] at hre
    linarith
  · rcases Nat.even_or_odd s.card with hev | hodd
    · rw [hsign, hev.neg_one_pow, one_mul, Complex.conj_eq_iff_im]
      exact (h s).1 hev
    · rw [hsign, hodd.neg_one_pow, neg_one_mul]
      exact Complex.ext (by simp [(h s).2 hodd]) (by simp)

/-- Existential parity-basis characterization of `\label{conjaaKM}` when `s_E (-1)^M = -1`:
for all `(K, M)`, the real subalgebra consists precisely of real combinations of even-grade
`sigMultivectorMat K M s` and pure-imaginary combinations of odd-grade `sigMultivectorMat K M s`.
-/
theorem mem_realMultivectorSubalgebra_iff_parity_basis {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s_E σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s_E • (E * sigBasisVecMat K M a))
    (hsign : s_E * (-1 : ℂ) ^ M = -1)
    (A : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    A ∈ realMultivectorSubalgebra K M E hE1 hE2 ↔
      ∃ r : Finset (Fin (K + M)) → ℝ,
        A = ∑ s, (if Even s.card then (r s : ℂ) else (r s : ℂ) * Complex.I) •
          sigMultivectorMat K M s := by
  refine ⟨fun hmem ↦ ?_, fun ⟨r, hA⟩ ↦ ?_⟩
  · obtain ⟨c, hA, hc⟩ :=
      (mem_realMultivectorSubalgebra_iff_exists_coeffs E s_E σ hE1 hE2 hEsq hET hσ hE A).mp hmem
    refine ⟨fun s ↦ if Even s.card then (c s).re else (c s).im, ?_⟩
    rw [hA]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (· • sigMultivectorMat K M s) ?_
    by_cases hev : Even s.card
    · have him : (c s).im = 0 := by
        simpa [hsign, hev.neg_one_pow, Complex.conj_eq_iff_im] using hc s
      simp only [hev, ↓reduceIte]
      exact (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)).symm
    · have hodd : Odd s.card := Nat.not_even_iff_odd.mp hev
      have hre : (c s).re = 0 := by
        have hs := hc s
        rw [hsign, hodd.neg_one_pow, neg_one_mul] at hs
        have hc_re := congrArg Complex.re hs
        simp only [Complex.conj_re, Complex.neg_re] at hc_re
        linarith
      simp only [hev, ↓reduceIte]
      exact (Complex.ext (by simp [hre]) (by simp)).symm
  · rw [hA]
    refine sum_sigMultivectorMat_mem_realMultivectorSubalgebra E s_E σ hE1 hE2 hEsq hET hσ hE _
      fun s ↦ ?_
    by_cases hev : Even s.card
    · simp [hev, hsign, hev.neg_one_pow]
    · have hodd : Odd s.card := Nat.not_even_iff_odd.mp hev
      simp [hev, hsign, hodd.neg_one_pow]

end Papers.arxiv_2212_11998
