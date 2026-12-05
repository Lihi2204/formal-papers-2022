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

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2212_11998.OddDimensions
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic

/-!
# Arbitrary Signature `(K, M)`, Lorentz Boosts, and Conjugate Rotors

This module formalizes arbitrary spacetime signatures `(K, M)` with `K` spacelike and `M`
timelike dimensions, Lorentz boost transformations on chiral vectors and basis spinors, and the
axis-reflection closure property showing that the complex conjugate of a rotor is a rotor
(`arXiv:2212.11998`, Sec. 1, Secs. 2.1--2.2, and Sec. 6.1).

## Main declarations

- `Papers.arxiv_2212_11998.sigBasisVecMat`, `Papers.arxiv_2212_11998.sigVecLinear`,
  `Papers.arxiv_2212_11998.sigRepHom`, `Papers.arxiv_2212_11998.sigSpinMatrixRep`:
  signature `(K, M)` chiral representation and universal spinor metric invariance.
- `Papers.arxiv_2212_11998.boostSpinRotor`: Lorentz boost rotors in `Spin(K, M)` and chiral
  vector / basis spinor boost laws.
- `Papers.arxiv_2212_11998.sigConjIsometry`, `Papers.arxiv_2212_11998.sigConjRotor`,
  `Papers.arxiv_2212_11998.sigSpinMatrixRep_sigConjRotor`: axis-sign reflection isometry and
  proof that the complex conjugate of any `Spin(K, M)` rotor matrix is again the matrix of a
  `Spin(K, M)` rotor.

## Source correspondence

- `\label{gammaNplusminusboost}`, `\label{gammaNupdownboost}`: `boostSpinRotor`,
  `spinVectorAction_boostSpinRotor_left`, `spinVectorAction_boostSpinRotor_right`,
  `boostSpinRotor_conj_chiralVecMat`, `boostSpinRotor_conj_chiralBarVecMat`,
  `boostSpinRotor_mulVec_basisSpinor_true`, `boostSpinRotor_mulVec_basisSpinor_false`.
- `\label{rotorscalarproduct}`, Table 2:
  `sigBasisVecMat_transpose_mul_chiralSpinorMetric`,
  `sigBasisVecMat_transpose_mul_chiralAltSpinorMetric`,
  `sigSpinMatrixRep_transpose_mul_chiralSpinorMetric`,
  `spinorScalar_chiralSpinorMetric_sig_rotor_mulVec`.
- `\label{conjugationop-sec}` (`R^*` rotor closure): `sigConjIsometry`, `sigConjRotor`,
  `exists_sigSpinMatrixRep_eq_map_conj`.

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
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem map_conj_mul {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

/-! ### 1. Arbitrary Signature `(K, M)` Representation & Spinor Metric Invariance -/

/-- Orthonormal basis vector matrix `\bgamma_a` in arbitrary signature `(K, M)`:
`chiralBasisVecMat (K + M) a` for spacelike `a < K`, and `i • chiralBasisVecMat (K + M) a`
for timelike `K ≤ a`. -/
def sigBasisVecMat (K M : ℕ) (a : Fin (K + M)) :
    Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  if a.val < K then chiralBasisVecMat (K + M) a else Complex.I • chiralBasisVecMat (K + M) a

/-- Unfolding lemma for `sigBasisVecMat`. -/
theorem sigBasisVecMat_def (K M : ℕ) (a : Fin (K + M)) :
    sigBasisVecMat K M a =
      if a.val < K then chiralBasisVecMat (K + M) a
      else Complex.I • chiralBasisVecMat (K + M) a := (rfl)

/-- Evaluation of `sigBasisVecMat K M a` on spacelike indices `a.val < K`. -/
theorem sigBasisVecMat_of_lt {K M : ℕ} {a : Fin (K + M)} (ha : a.val < K) :
    sigBasisVecMat K M a = chiralBasisVecMat (K + M) a := by
  simp [sigBasisVecMat_def, ha]

/-- Evaluation of `sigBasisVecMat K M a` on timelike indices `K ≤ a.val`. -/
theorem sigBasisVecMat_of_le {K M : ℕ} {a : Fin (K + M)} (ha : K ≤ a.val) :
    sigBasisVecMat K M a = Complex.I • chiralBasisVecMat (K + M) a := by
  simp [sigBasisVecMat_def, not_lt_of_ge ha]

@[simp]
theorem sigBasisVecMat_mul_self (K M : ℕ) (a : Fin (K + M)) :
    sigBasisVecMat K M a * sigBasisVecMat K M a =
      (if a.val < K then (1 : ℂ) else -1) • 1 := by
  rw [sigBasisVecMat_def]
  split_ifs
  · simp
  · simp [smul_smul, Complex.I_mul_I]

/-- Squaring `sigBasisVecMat K M a` gives the signature weight `TauCeti.realCliffordWeight K M a`.
-/
theorem sigBasisVecMat_mul_self_weight (K M : ℕ) (a : Fin (K + M)) :
    sigBasisVecMat K M a * sigBasisVecMat K M a =
      (TauCeti.realCliffordWeight K M a : ℂ) • 1 := by
  rw [sigBasisVecMat_mul_self]
  by_cases ha : a.val < K
  · rw [TauCeti.realCliffordWeight_of_lt ha]; simp [ha]
  · rw [TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt ha)]; simp [ha]

/-- Distinct orthonormal basis vector matrices in signature `(K, M)` anticommute. -/
theorem sigBasisVecMat_anticomm (K M : ℕ) {a b : Fin (K + M)} (hab : a ≠ b) :
    sigBasisVecMat K M a * sigBasisVecMat K M b =
      -(sigBasisVecMat K M b * sigBasisVecMat K M a) := by
  rw [sigBasisVecMat_def, sigBasisVecMat_def]
  split_ifs
  · exact chiralBasisVecMat_anticomm (K + M) hab
  · rw [mul_smul_comm, smul_mul_assoc, chiralBasisVecMat_anticomm (K + M) hab, smul_neg]
  · rw [smul_mul_assoc, mul_smul_comm, chiralBasisVecMat_anticomm (K + M) hab, smul_neg]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, chiralBasisVecMat_anticomm (K + M) hab, smul_neg]

@[simp]
theorem sigBasisVecMat_transpose (K M : ℕ) (a : Fin (K + M)) :
    (sigBasisVecMat K M a)ᵀ =
      (if a.val % 2 = 0 then (1 : ℂ) else -1) • sigBasisVecMat K M a := by
  rw [sigBasisVecMat_def]
  split_ifs with ha hp hp
  · simp [hp]
  · simp [hp]
  · simp [Matrix.transpose_smul, hp]
  · simp [Matrix.transpose_smul, hp]

@[simp]
theorem sigBasisVecMat_map_conj (K M : ℕ) (a : Fin (K + M)) :
    (sigBasisVecMat K M a).map (starRingEnd ℂ) =
      (if a.val < K then (1 : ℂ) else -1) •
        (if a.val % 2 = 0 then (1 : ℂ) else -1) • sigBasisVecMat K M a := by
  rw [sigBasisVecMat_def]
  split_ifs with ha hp hp
  · simp [hp]
  · simp [hp]
  · rw [map_conj_smul, chiralBasisVecMat_map_conj]
    simp [hp, smul_smul]
  · rw [map_conj_smul, chiralBasisVecMat_map_conj]
    simp [hp, smul_smul]

/-- Complex conjugation relates to transpose by the signature sign:
`(\bgamma_a)^* = \pm \bgamma_a^\top`. -/
theorem sigBasisVecMat_map_conj_eq_transpose (K M : ℕ) (a : Fin (K + M)) :
    (sigBasisVecMat K M a).map (starRingEnd ℂ) =
      (if a.val < K then (1 : ℂ) else -1) • (sigBasisVecMat K M a)ᵀ := by
  rw [sigBasisVecMat_map_conj, sigBasisVecMat_transpose]

@[simp]
theorem sigBasisVecMat_conjTranspose (K M : ℕ) (a : Fin (K + M)) :
    (sigBasisVecMat K M a)ᴴ =
      (if a.val < K then (1 : ℂ) else -1) • sigBasisVecMat K M a := by
  change ((sigBasisVecMat K M a).map (starRingEnd ℂ))ᵀ = _
  rw [sigBasisVecMat_map_conj_eq_transpose, Matrix.transpose_smul, Matrix.transpose_transpose]

/-- Every signature `(K, M)` orthonormal basis vector matrix is unitary. -/
theorem sigBasisVecMat_mem_unitary (K M : ℕ) (a : Fin (K + M)) :
    sigBasisVecMat K M a ∈ Matrix.unitaryGroup (Fin (2 ^ ((K + M) / 2))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, sigBasisVecMat_conjTranspose,
    mul_smul_comm, sigBasisVecMat_mul_self, smul_smul]
  split_ifs <;> simp

/-- Signature `(K, M)` Table 2 commutation with standard spinor metric `\varepsilon_{K+M}`. -/
theorem sigBasisVecMat_transpose_mul_chiralSpinorMetric (K M : ℕ) (a : Fin (K + M)) :
    (sigBasisVecMat K M a)ᵀ * chiralSpinorMetric (K + M) =
      ((-1 : ℂ) ^ ((K + M + 3) / 2)) •
        (chiralSpinorMetric (K + M) * sigBasisVecMat K M a) := by
  rw [sigBasisVecMat_def]
  split_ifs
  · exact chiralBasisVecMat_transpose_mul_chiralSpinorMetric (K + M) a
  · rw [Matrix.transpose_smul, smul_mul_assoc,
      chiralBasisVecMat_transpose_mul_chiralSpinorMetric (K + M) a, mul_smul_comm, smul_comm]

/-- Signature `(K, M)` Table 2 commutation with alternative spinor metric
`\varepsilon_{\mathrm{alt}, K+M}`. -/
theorem sigBasisVecMat_transpose_mul_chiralAltSpinorMetric (K M : ℕ) (a : Fin (K + M)) :
    (sigBasisVecMat K M a)ᵀ * chiralAltSpinorMetric (K + M) =
      ((-1 : ℂ) ^ ((K + M) / 2)) •
        (chiralAltSpinorMetric (K + M) * sigBasisVecMat K M a) := by
  rw [sigBasisVecMat_def]
  split_ifs
  · exact chiralBasisVecMat_transpose_mul_chiralAltSpinorMetric (K + M) a
  · rw [Matrix.transpose_smul, smul_mul_assoc,
      chiralBasisVecMat_transpose_mul_chiralAltSpinorMetric (K + M) a, mul_smul_comm, smul_comm]

/-- Real linear map sending `Fin (K + M) → ℝ` to linear combinations of `sigBasisVecMat K M a`.
-/
def sigVecLinear (K M : ℕ) :
    (Fin (K + M) → ℝ) →ₗ[ℝ]
      Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ where
  toFun v := ∑ a : Fin (K + M), (v a : ℂ) • sigBasisVecMat K M a
  map_add' _ _ := by
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.coe_smul, smul_smul]

/-- Unfolding lemma for `sigVecLinear`. -/
theorem sigVecLinear_def (K M : ℕ) (v : Fin (K + M) → ℝ) :
    sigVecLinear K M v = ∑ a : Fin (K + M), (v a : ℂ) • sigBasisVecMat K M a := (rfl)

@[simp]
theorem sigVecLinear_single (K M : ℕ) (a : Fin (K + M)) (c : ℝ) :
    sigVecLinear K M (Pi.single a c) = (c : ℂ) • sigBasisVecMat K M a := by
  rw [sigVecLinear_def, Finset.sum_eq_single a] <;> simp_all

/-- Clifford squaring identity for `sigVecLinear K M`. -/
theorem sigVecLinear_mul_self (K M : ℕ) (v : Fin (K + M) → ℝ) :
    sigVecLinear K M v * sigVecLinear K M v =
      algebraMap ℝ (Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
        (TauCeti.realCliffordForm K M v) := by
  rw [sigVecLinear_def, IsScalarTower.algebraMap_apply ℝ ℂ (Matrix _ _ ℂ),
    Algebra.algebraMap_eq_smul_one, Complex.coe_algebraMap, TauCeti.realCliffordForm_apply]
  have htwo : (2 : ℂ) • ((∑ a, (v a : ℂ) • sigBasisVecMat K M a) *
      (∑ b, (v b : ℂ) • sigBasisVecMat K M b)) =
      (2 : ℂ) • (((∑ i, TauCeti.realCliffordWeight K M i * (v i * v i) : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)) := by
    rw [two_smul, Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_smul_comm]
    nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib, Complex.ofReal_sum, smul_comm,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single a]
    · simp only [← smul_add, sigBasisVecMat_mul_self_weight, two_smul, smul_smul,
        Complex.ofReal_mul]
      congr 1; ring
    · intro b _ hba
      rw [mul_comm ((v b : ℂ)), ← smul_add, sigBasisVecMat_anticomm K M hba.symm,
        neg_add_cancel, smul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simpa [smul_smul] using congrArg ((1 / 2 : ℂ) • ·) htwo

/-- Chiral representation of `CliffordAlgebra (TauCeti.realCliffordForm K M)` into `2^((K+M)/2)`
complex matrices. -/
noncomputable def sigRepHom (K M : ℕ) :
    CliffordAlgebra (TauCeti.realCliffordForm K M) →ₐ[ℝ]
      Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  CliffordAlgebra.lift (TauCeti.realCliffordForm K M)
    ⟨sigVecLinear K M, sigVecLinear_mul_self K M⟩

/-- Unfolding lemma for `sigRepHom`. -/
theorem sigRepHom_def (K M : ℕ) :
    sigRepHom K M = CliffordAlgebra.lift (TauCeti.realCliffordForm K M)
      ⟨sigVecLinear K M, sigVecLinear_mul_self K M⟩ := (rfl)

/-- Evaluation of `sigRepHom K M` on a Clifford vector `ι _ v`. -/
theorem sigRepHom_ι (K M : ℕ) (v : Fin (K + M) → ℝ) :
    sigRepHom K M (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) v) =
      ∑ a : Fin (K + M), (v a : ℂ) • sigBasisVecMat K M a := by
  rw [sigRepHom_def, CliffordAlgebra.lift_ι_apply, sigVecLinear_def]

@[simp]
theorem sigRepHom_ι_single (K M : ℕ) (a : Fin (K + M)) :
    sigRepHom K M (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1)) =
      sigBasisVecMat K M a := by
  rw [sigRepHom_def, CliffordAlgebra.lift_ι_apply, sigVecLinear_single, Complex.ofReal_one,
    one_smul]

/-- Spinor representation matrix of a rotor in `spinGroup (TauCeti.realCliffordForm K M)`. -/
noncomputable def sigSpinMatrixRep (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  sigRepHom K M (R : CliffordAlgebra (TauCeti.realCliffordForm K M))

/-- Unfolding lemma for `sigSpinMatrixRep`. -/
theorem sigSpinMatrixRep_def (K M : ℕ) (R : spinGroup (TauCeti.realCliffordForm K M)) :
    sigSpinMatrixRep K M R =
      sigRepHom K M (R : CliffordAlgebra (TauCeti.realCliffordForm K M)) := (rfl)

@[simp]
theorem sigSpinMatrixRep_one (K M : ℕ) : sigSpinMatrixRep K M 1 = 1 := by
  rw [sigSpinMatrixRep_def, OneMemClass.coe_one, map_one]

@[simp]
theorem sigSpinMatrixRep_mul (K M : ℕ) (R₁ R₂ : spinGroup (TauCeti.realCliffordForm K M)) :
    sigSpinMatrixRep K M (R₁ * R₂) = sigSpinMatrixRep K M R₁ * sigSpinMatrixRep K M R₂ := by
  rw [sigSpinMatrixRep_def, Submonoid.coe_mul, map_mul]; rfl

private theorem sig_spinGroup_reverse_eq_star {K M : ℕ}
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm K M)) =
      star (R : CliffordAlgebra (TauCeti.realCliffordForm K M)) :=
  CliffordAlgebra.reverse_eq_star_of_mem_even ⟨_, spinGroup.mem_even R.2⟩

/-- Right product of `sigSpinMatrixRep K M R` and the matrix of `\reverse{R}` is `1`. -/
theorem sigSpinMatrixRep_mul_reverse (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    sigSpinMatrixRep K M R *
        sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _)) = 1 := by
  rw [sigSpinMatrixRep_def, ← map_mul, sig_spinGroup_reverse_eq_star,
    spinGroup.mul_star_self_of_mem R.2, map_one]

/-- Left product of the matrix of `\reverse{R}` and `sigSpinMatrixRep K M R` is `1`. -/
theorem sigSpinMatrixRep_reverse_mul (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _)) *
        sigSpinMatrixRep K M R = 1 := by
  rw [sigSpinMatrixRep_def, ← map_mul, sig_spinGroup_reverse_eq_star,
    spinGroup.star_mul_self_of_mem R.2, map_one]

@[simp]
theorem sigSpinMatrixRep_inv (K M : ℕ) (R : spinGroup (TauCeti.realCliffordForm K M)) :
    sigSpinMatrixRep K M R⁻¹ =
      sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  rw [sigSpinMatrixRep_def, ← spinGroup.star_eq_inv, spinGroup.coe_star,
    sig_spinGroup_reverse_eq_star]

/-- General even-subalgebra metric invariance `(sigRepHom K M x)ᵀ * E = E * sigRepHom K M (~x)`.
-/
theorem sigRepHom_even_transpose_mul_metric {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s : ℂ) (hs : s * s = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s • (E * sigBasisVecMat K M a))
    {x : CliffordAlgebra (TauCeti.realCliffordForm K M)}
    (hx : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm K M)) :
    (sigRepHom K M x)ᵀ * E = E * sigRepHom K M (CliffordAlgebra.reverse x) := by
  have hι : ∀ v : Fin (K + M) → ℝ, (sigRepHom K M (CliffordAlgebra.ι _ v))ᵀ * E =
      s • (E * sigRepHom K M (CliffordAlgebra.ι _ v)) := fun v ↦ by
    rw [sigRepHom_ι, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Matrix.transpose_smul, Matrix.smul_mul, hE a, Matrix.mul_smul, smul_comm]
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℝ ℂ (Matrix _ _ ℂ), Algebra.algebraMap_eq_smul_one]
    simp
  | add x y _ _ ihx ihy =>
    rw [map_add, map_add, map_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have hpair : (sigRepHom K M (CliffordAlgebra.ι _ m₁ * CliffordAlgebra.ι _ m₂))ᵀ * E =
        E * sigRepHom K M (CliffordAlgebra.ι _ m₂ * CliffordAlgebra.ι _ m₁) := by
      rw [map_mul, Matrix.transpose_mul, Matrix.mul_assoc, hι m₁, Matrix.mul_smul,
        ← Matrix.mul_assoc, hι m₂, Matrix.smul_mul, smul_smul, hs, one_smul, Matrix.mul_assoc,
        map_mul]
    rw [map_mul, Matrix.transpose_mul, Matrix.mul_assoc, hpair, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, ← map_mul, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι]

/-- Universal spinor metric invariance `Rᵀ \varepsilon_{K+M} = \varepsilon_{K+M} \reverse{R}`
for all `(K, M)` and all `R : spinGroup (TauCeti.realCliffordForm K M)`. -/
theorem sigSpinMatrixRep_transpose_mul_chiralSpinorMetric (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    (sigSpinMatrixRep K M R)ᵀ * chiralSpinorMetric (K + M) =
      chiralSpinorMetric (K + M) *
        sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _)) :=
  sigRepHom_even_transpose_mul_metric (chiralSpinorMetric (K + M))
    ((-1 : ℂ) ^ ((K + M + 3) / 2))
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (sigBasisVecMat_transpose_mul_chiralSpinorMetric K M) (spinGroup.mem_even R.2)

/-- Universal alternative spinor metric invariance
`Rᵀ \varepsilon_{\mathrm{alt}, K+M} = \varepsilon_{\mathrm{alt}, K+M} \reverse{R}`
for all `(K, M)` and all `R : spinGroup (TauCeti.realCliffordForm K M)`. -/
theorem sigSpinMatrixRep_transpose_mul_chiralAltSpinorMetric (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    (sigSpinMatrixRep K M R)ᵀ * chiralAltSpinorMetric (K + M) =
      chiralAltSpinorMetric (K + M) *
        sigRepHom K M (CliffordAlgebra.reverse (R : CliffordAlgebra _)) :=
  sigRepHom_even_transpose_mul_metric (chiralAltSpinorMetric (K + M))
    ((-1 : ℂ) ^ ((K + M) / 2))
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (sigBasisVecMat_transpose_mul_chiralAltSpinorMetric K M) (spinGroup.mem_even R.2)

/-- Direct metric invariance `Rᵀ \varepsilon_{K+M} R = \varepsilon_{K+M}` for all `(K, M)`. -/
theorem sigSpinMatrixRep_transpose_mul_chiralSpinorMetric_mul (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    (sigSpinMatrixRep K M R)ᵀ * chiralSpinorMetric (K + M) * sigSpinMatrixRep K M R =
      chiralSpinorMetric (K + M) := by
  rw [sigSpinMatrixRep_transpose_mul_chiralSpinorMetric, Matrix.mul_assoc,
    sigSpinMatrixRep_reverse_mul, Matrix.mul_one]

/-- Direct metric invariance
`Rᵀ \varepsilon_{\mathrm{alt}, K+M} R = \varepsilon_{\mathrm{alt}, K+M}` for all `(K, M)`. -/
theorem sigSpinMatrixRep_transpose_mul_chiralAltSpinorMetric_mul (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    (sigSpinMatrixRep K M R)ᵀ * chiralAltSpinorMetric (K + M) * sigSpinMatrixRep K M R =
      chiralAltSpinorMetric (K + M) := by
  rw [sigSpinMatrixRep_transpose_mul_chiralAltSpinorMetric, Matrix.mul_assoc,
    sigSpinMatrixRep_reverse_mul, Matrix.mul_one]

/-- Invariance of the `\varepsilon_{K+M}` scalar product under `Spin(K, M)` rotors. -/
theorem spinorScalar_chiralSpinorMetric_sig_rotor_mulVec (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    spinorScalar (chiralSpinorMetric (K + M))
        (sigSpinMatrixRep K M R *ᵥ ψ) (sigSpinMatrixRep K M R *ᵥ χ) =
      spinorScalar (chiralSpinorMetric (K + M)) ψ χ := by
  rw [spinorScalar_def, spinorScalar_def, rowSpinor_def, rowSpinor_def, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, sigSpinMatrixRep_transpose_mul_chiralSpinorMetric,
    ← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    sigSpinMatrixRep_reverse_mul, Matrix.vecMul_one]

/-- Invariance of the `\varepsilon_{\mathrm{alt}, K+M}` scalar product under `Spin(K, M)` rotors.
-/
theorem spinorScalar_chiralAltSpinorMetric_sig_rotor_mulVec (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    spinorScalar (chiralAltSpinorMetric (K + M))
        (sigSpinMatrixRep K M R *ᵥ ψ) (sigSpinMatrixRep K M R *ᵥ χ) =
      spinorScalar (chiralAltSpinorMetric (K + M)) ψ χ := by
  rw [spinorScalar_def, spinorScalar_def, rowSpinor_def, rowSpinor_def, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, sigSpinMatrixRep_transpose_mul_chiralAltSpinorMetric,
    ← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    sigSpinMatrixRep_reverse_mul, Matrix.vecMul_one]

/-! ### 2. Lorentz Boost Transformations -/

private theorem boost_vector_norm_eq_one (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) :
    TauCeti.realCliffordForm K M (Pi.single a 1) *
        TauCeti.realCliffordForm K M
          (Real.cosh (θ / 2) • Pi.single a 1 - Real.sinh (θ / 2) • Pi.single b 1) = 1 := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  have h1 : Real.cosh (θ / 2) • Pi.single a (1 : ℝ) = Pi.single a (Real.cosh (θ / 2)) := by
    ext i; simp [Pi.single_apply]
  have h2 : (-Real.sinh (θ / 2)) • Pi.single b (1 : ℝ) =
      Pi.single b (-Real.sinh (θ / 2)) := by
    ext i; simp [Pi.single_apply]
  have hortho : (TauCeti.realCliffordForm K M).IsOrtho
      (Pi.single a (Real.cosh (θ / 2))) (Pi.single b (-Real.sinh (θ / 2))) :=
    TauCeti.isOrtho_realCliffordForm_single hab _ _
  rw [sub_eq_add_neg, ← neg_smul, h1, h2, QuadraticMap.isOrtho_def.mp hortho]
  simp [ha, hb, ← sub_eq_add_neg]

/-- Hyperbolic Lorentz boost rotor in `spinGroup (TauCeti.realCliffordForm K M)` with rapidity
`θ` in the plane of a spacelike axis `a < K` and timelike axis `K ≤ b`. -/
noncomputable def boostSpinRotor (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K) (hb : K ≤ b.val)
    (θ : ℝ) : spinGroup (TauCeti.realCliffordForm K M) :=
  ⟨CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
      CliffordAlgebra.ι (TauCeti.realCliffordForm K M)
        (Real.cosh (θ / 2) • Pi.single a 1 - Real.sinh (θ / 2) • Pi.single b 1),
    CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one _ _
      (boost_vector_norm_eq_one K M a b ha hb θ)⟩

/-- Unfolding lemma for `boostSpinRotor`. -/
theorem boostSpinRotor_def (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K) (hb : K ≤ b.val)
    (θ : ℝ) :
    (boostSpinRotor K M a b ha hb θ : CliffordAlgebra (TauCeti.realCliffordForm K M)) =
      CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M)
          (Real.cosh (θ / 2) • Pi.single a 1 - Real.sinh (θ / 2) • Pi.single b 1) := (rfl)

/-- Closed-form Clifford-algebra expression for `boostSpinRotor`:
`cosh (θ / 2) - sinh (θ / 2) • (ι e_a * ι e_b)`. -/
theorem coe_boostSpinRotor (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K) (hb : K ≤ b.val)
    (θ : ℝ) :
    (boostSpinRotor K M a b ha hb θ : CliffordAlgebra (TauCeti.realCliffordForm K M)) =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm K M)) (Real.cosh (θ / 2)) -
        Real.sinh (θ / 2) •
          (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
            CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single b 1)) := by
  rw [boostSpinRotor_def, map_sub, map_smul, map_smul, mul_sub, mul_smul_comm, mul_smul_comm,
    CliffordAlgebra.ι_sq_scalar, TauCeti.realCliffordForm_apply_single,
    TauCeti.realCliffordWeight_of_lt ha, one_pow, mul_one, map_one,
    ← Algebra.algebraMap_eq_smul_one]

@[simp]
theorem boostSpinRotor_zero (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K) (hb : K ≤ b.val) :
    boostSpinRotor K M a b ha hb 0 = 1 := by
  apply Subtype.ext
  rw [coe_boostSpinRotor, zero_div, Real.cosh_zero, Real.sinh_zero, zero_smul, sub_zero,
    map_one, OneMemClass.coe_one]

/-- Matrix representation of `boostSpinRotor` under `sigSpinMatrixRep`. -/
theorem sigSpinMatrixRep_boostSpinRotor (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) :
    sigSpinMatrixRep K M (boostSpinRotor K M a b ha hb θ) =
      (Real.cosh (θ / 2) : ℂ) • 1 -
        (Real.sinh (θ / 2) : ℂ) • (sigBasisVecMat K M a * sigBasisVecMat K M b) := by
  rw [sigSpinMatrixRep_def, coe_boostSpinRotor, map_sub, AlgHom.commutes, map_smul, map_mul,
    sigRepHom_ι_single, sigRepHom_ι_single, IsScalarTower.algebraMap_apply ℝ ℂ (Matrix _ _ ℂ),
    Algebra.algebraMap_eq_smul_one, Complex.coe_algebraMap, ← Complex.coe_smul]

/-- Matrix representation of `\reverse{boostSpinRotor}`. -/
theorem sigRepHom_reverse_boostSpinRotor (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) :
    sigRepHom K M (CliffordAlgebra.reverse
        (boostSpinRotor K M a b ha hb θ : CliffordAlgebra (TauCeti.realCliffordForm K M))) =
      (Real.cosh (θ / 2) : ℂ) • 1 +
        (Real.sinh (θ / 2) : ℂ) • (sigBasisVecMat K M a * sigBasisVecMat K M b) := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  rw [coe_boostSpinRotor, map_sub, CliffordAlgebra.reverse.commutes, map_smul,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι,
    map_sub, AlgHom.commutes, map_smul, map_mul, sigRepHom_ι_single, sigRepHom_ι_single,
    sigBasisVecMat_anticomm K M hab.symm, smul_neg, sub_neg_eq_add,
    IsScalarTower.algebraMap_apply ℝ ℂ (Matrix _ _ ℂ), Algebra.algebraMap_eq_smul_one,
    Complex.coe_algebraMap, ← Complex.coe_smul]

/-- Multiplicativity of boosts in the same `(a, b)` plane: `R(θ₁) * R(θ₂) = R(θ₁ + θ₂)`. -/
theorem boostSpinRotor_mul (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K) (hb : K ≤ b.val)
    (θ₁ θ₂ : ℝ) :
    boostSpinRotor K M a b ha hb θ₁ * boostSpinRotor K M a b ha hb θ₂ =
      boostSpinRotor K M a b ha hb (θ₁ + θ₂) := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  have hortho : (TauCeti.realCliffordForm K M).IsOrtho (Pi.single a 1) (Pi.single b 1) :=
    TauCeti.isOrtho_realCliffordForm_single hab 1 1
  have hJsq : (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
      CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single b 1)) *
      (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
      CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single b 1)) = 1 := by
    rw [CliffordAlgebra.ι_mul_ι_mul_self_of_isOrtho hortho, TauCeti.realCliffordForm_apply_single,
      TauCeti.realCliffordForm_apply_single, TauCeti.realCliffordWeight_of_lt ha,
      TauCeti.realCliffordWeight_of_le hb]; simp
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_boostSpinRotor, coe_boostSpinRotor, coe_boostSpinRotor,
    add_div, Real.cosh_add, Real.sinh_add]
  set J := CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
    CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single b 1)
  have hJmul : ∀ r : ℝ, J * algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm K M)) r =
      r • J := fun r ↦ by rw [← Algebra.commutes, ← Algebra.smul_def]
  have hmulJ : ∀ r : ℝ, algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm K M)) r * J =
      r • J := fun r ↦ by rw [← Algebra.smul_def]
  rw [sub_mul, mul_sub, mul_sub, ← map_mul, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
    hJsq, ← Algebra.algebraMap_eq_smul_one, hJmul, hmulJ, map_add]
  module

private theorem boost_spinVectorAction_aux (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) (u w : Fin (K + M) → ℝ)
    (h1 : (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single b 1)) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) u =
      -(CliffordAlgebra.ι (TauCeti.realCliffordForm K M) w))
    (h2 : CliffordAlgebra.ι (TauCeti.realCliffordForm K M) u *
        (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
          CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single b 1)) =
      CliffordAlgebra.ι (TauCeti.realCliffordForm K M) w)
    (h3 : CliffordAlgebra.ι (TauCeti.realCliffordForm K M) w *
        (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
          CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single b 1)) =
      CliffordAlgebra.ι (TauCeti.realCliffordForm K M) u) :
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm K M)
        (boostSpinRotor K M a b ha hb θ) u =
      Real.cosh θ • u + Real.sinh θ • w := by
  have hcosh : Real.cosh θ * Real.cosh (θ / 2) - Real.sinh θ * Real.sinh (θ / 2) =
      Real.cosh (θ / 2) := by rw [← Real.cosh_sub, show θ - θ / 2 = θ / 2 by ring]
  have hsinh : Real.sinh θ * Real.cosh (θ / 2) - Real.cosh θ * Real.sinh (θ / 2) =
      Real.sinh (θ / 2) := by rw [← Real.sinh_sub, show θ - θ / 2 = θ / 2 by ring]
  apply CliffordAlgebra.spinVectorAction_eq_of_mul_ι_eq
  rw [coe_boostSpinRotor, sub_mul, ← Algebra.smul_def, smul_mul_assoc, h1, map_add, map_smul,
    map_smul, mul_sub, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, ← Algebra.commutes _ (CliffordAlgebra.ι _ u),
    ← Algebra.commutes _ (CliffordAlgebra.ι _ w), ← Algebra.smul_def, ← Algebra.smul_def,
    mul_smul_comm, mul_smul_comm, h2, h3]
  have hlhs : Real.cosh (θ / 2) • CliffordAlgebra.ι (TauCeti.realCliffordForm K M) u -
      Real.sinh (θ / 2) • -(CliffordAlgebra.ι (TauCeti.realCliffordForm K M) w) =
      (Real.cosh θ * Real.cosh (θ / 2) - Real.sinh θ * Real.sinh (θ / 2)) •
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) u +
      (Real.sinh θ * Real.cosh (θ / 2) - Real.cosh θ * Real.sinh (θ / 2)) •
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) w := by
    rw [hcosh, hsinh, smul_neg, sub_neg_eq_add]
  rw [hlhs]
  module

/-- Vector action of `boostSpinRotor` on the spacelike axis `e_a`:
`e_a ↦ cosh θ • e_a + sinh θ • e_b`. -/
theorem spinVectorAction_boostSpinRotor_left (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) :
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm K M)
        (boostSpinRotor K M a b ha hb θ) (Pi.single a 1) =
      Real.cosh θ • Pi.single a 1 + Real.sinh θ • Pi.single b 1 := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  have hortho : (TauCeti.realCliffordForm K M).IsOrtho (Pi.single a 1) (Pi.single b 1) :=
    TauCeti.isOrtho_realCliffordForm_single hab 1 1
  have hQa : TauCeti.realCliffordForm K M (Pi.single a 1) = 1 := by simp [ha]
  have hQb : TauCeti.realCliffordForm K M (Pi.single b 1) = -1 := by simp [hb]
  refine boost_spinVectorAction_aux K M a b ha hb θ (Pi.single a 1) (Pi.single b 1) ?_ ?_ ?_
  · rw [mul_assoc, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hortho.symm, mul_neg, ← mul_assoc,
      CliffordAlgebra.ι_sq_scalar, hQa, map_one, one_mul]
  · rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, hQa, map_one, one_mul]
  · rw [← mul_assoc, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hortho.symm, neg_mul, mul_assoc,
      CliffordAlgebra.ι_sq_scalar, hQb, map_neg, map_one, mul_neg, mul_one, neg_neg]

/-- Vector action of `boostSpinRotor` on the timelike axis `e_b`:
`e_b ↦ cosh θ • e_b + sinh θ • e_a`. -/
theorem spinVectorAction_boostSpinRotor_right (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) :
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm K M)
        (boostSpinRotor K M a b ha hb θ) (Pi.single b 1) =
      Real.cosh θ • Pi.single b 1 + Real.sinh θ • Pi.single a 1 := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  have hortho : (TauCeti.realCliffordForm K M).IsOrtho (Pi.single a 1) (Pi.single b 1) :=
    TauCeti.isOrtho_realCliffordForm_single hab 1 1
  have hQa : TauCeti.realCliffordForm K M (Pi.single a 1) = 1 := by simp [ha]
  have hQb : TauCeti.realCliffordForm K M (Pi.single b 1) = -1 := by simp [hb]
  refine boost_spinVectorAction_aux K M a b ha hb θ (Pi.single b 1) (Pi.single a 1) ?_ ?_ ?_
  · rw [mul_assoc, CliffordAlgebra.ι_sq_scalar, hQb, map_neg, map_one, mul_neg, mul_one]
  · rw [← mul_assoc, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hortho.symm, neg_mul, mul_assoc,
      CliffordAlgebra.ι_sq_scalar, hQb, map_neg, map_one, mul_neg, mul_one, neg_neg]
  · rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, hQa, map_one, one_mul]

private theorem boostSpinRotor_conj_eigen (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) (μ : ℂ)
    (X : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hL : (sigBasisVecMat K M a * sigBasisVecMat K M b) * X = μ • X)
    (hR : X * (sigBasisVecMat K M a * sigBasisVecMat K M b) = (-μ) • X) :
    sigSpinMatrixRep K M (boostSpinRotor K M a b ha hb θ) * X *
        sigRepHom K M (CliffordAlgebra.reverse
          (boostSpinRotor K M a b ha hb θ : CliffordAlgebra _)) =
      ((Real.cosh (θ / 2) : ℂ) - (Real.sinh (θ / 2) : ℂ) * μ) ^ 2 • X := by
  rw [sigSpinMatrixRep_boostSpinRotor, sigRepHom_reverse_boostSpinRotor,
    sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hL, smul_smul, ← sub_smul,
    mul_add, smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, hR]
  simp only [smul_smul, ← add_smul]; congr 1; ring

private theorem boost_sig_pair_comm (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (c : ℂ) :
    (sigBasisVecMat K M a * sigBasisVecMat K M b) *
        (sigBasisVecMat K M a + c • sigBasisVecMat K M b) =
      -(sigBasisVecMat K M b + c • sigBasisVecMat K M a) ∧
    (sigBasisVecMat K M a + c • sigBasisVecMat K M b) *
        (sigBasisVecMat K M a * sigBasisVecMat K M b) =
      sigBasisVecMat K M b + c • sigBasisVecMat K M a := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  have ha_sq : sigBasisVecMat K M a * sigBasisVecMat K M a = 1 := by simp [ha]
  have hb_sq : sigBasisVecMat K M b * sigBasisVecMat K M b = -1 := by simp [not_lt_of_ge hb]
  have hanti := sigBasisVecMat_anticomm K M hab.symm
  refine ⟨?_, ?_⟩
  · rw [mul_add, mul_smul_comm, mul_assoc, hanti, mul_neg, ← mul_assoc, ha_sq, one_mul,
      mul_assoc, hb_sq, mul_neg, mul_one, smul_neg]
    module
  · rw [add_mul, smul_mul_assoc, ← mul_assoc, ha_sq, one_mul, ← mul_assoc, hanti, neg_mul,
      mul_assoc, hb_sq, mul_neg, mul_one, neg_neg]

/-- Lorentz boost transformation on the chiral `+` vector `(γ_a + i γ_b^-) / √2`: `R \bgamma_k
\reverse{R} = e^θ \bgamma_k`. -/
theorem boostSpinRotor_conj_chiralPlus (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) :
    sigSpinMatrixRep K M (boostSpinRotor K M a b ha hb θ) *
        ((1 / (Real.sqrt 2 : ℂ)) • (chiralBasisVecMat (K + M) a + sigBasisVecMat K M b)) *
        sigRepHom K M (CliffordAlgebra.reverse
          (boostSpinRotor K M a b ha hb θ : CliffordAlgebra _)) =
      (Real.exp θ : ℂ) •
        ((1 / (Real.sqrt 2 : ℂ)) • (chiralBasisVecMat (K + M) a + sigBasisVecMat K M b)) := by
  obtain ⟨hL0, hR0⟩ := boost_sig_pair_comm K M a b ha hb 1
  have ha_eq : chiralBasisVecMat (K + M) a = sigBasisVecMat K M a :=
    (sigBasisVecMat_of_lt ha).symm
  have hL : (sigBasisVecMat K M a * sigBasisVecMat K M b) *
      ((1 / (Real.sqrt 2 : ℂ)) • (chiralBasisVecMat (K + M) a + sigBasisVecMat K M b)) =
      (-1 : ℂ) • ((1 / (Real.sqrt 2 : ℂ)) •
        (chiralBasisVecMat (K + M) a + sigBasisVecMat K M b)) := by
    rw [ha_eq, mul_smul_comm]; simpa [add_comm] using congrArg ((1 / (Real.sqrt 2 : ℂ)) • ·) hL0
  have hR : ((1 / (Real.sqrt 2 : ℂ)) • (chiralBasisVecMat (K + M) a + sigBasisVecMat K M b)) *
      (sigBasisVecMat K M a * sigBasisVecMat K M b) =
      (-(-1 : ℂ)) • ((1 / (Real.sqrt 2 : ℂ)) •
        (chiralBasisVecMat (K + M) a + sigBasisVecMat K M b)) := by
    rw [ha_eq, smul_mul_assoc]; simpa [add_comm] using congrArg ((1 / (Real.sqrt 2 : ℂ)) • ·) hR0
  rw [boostSpinRotor_conj_eigen K M a b ha hb θ (-1) _ hL hR]
  have hexp : ((Real.cosh (θ / 2) : ℂ) - (Real.sinh (θ / 2) : ℂ) * (-1 : ℂ)) ^ 2 =
      (Real.exp θ : ℂ) := by
    have h1 : Real.cosh (θ / 2) + Real.sinh (θ / 2) = Real.exp (θ / 2) := Real.cosh_add_sinh _
    have h2 : Real.exp (θ / 2) ^ 2 = Real.exp θ := by rw [sq, ← Real.exp_add, add_halves]
    rw [mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_add, h1, ← Complex.ofReal_pow, h2]
  rw [hexp]

/-- Lorentz boost transformation on the chiral `-` vector `(γ_a - i γ_b^-) / √2`: `R
\bgamma_{\bar k} \reverse{R} = e^{-θ} \bgamma_{\bar k}`. -/
theorem boostSpinRotor_conj_chiralMinus (K M : ℕ) (a b : Fin (K + M)) (ha : a.val < K)
    (hb : K ≤ b.val) (θ : ℝ) :
    sigSpinMatrixRep K M (boostSpinRotor K M a b ha hb θ) *
        ((1 / (Real.sqrt 2 : ℂ)) • (chiralBasisVecMat (K + M) a - sigBasisVecMat K M b)) *
        sigRepHom K M (CliffordAlgebra.reverse
          (boostSpinRotor K M a b ha hb θ : CliffordAlgebra _)) =
      (Real.exp (-θ) : ℂ) •
        ((1 / (Real.sqrt 2 : ℂ)) • (chiralBasisVecMat (K + M) a - sigBasisVecMat K M b)) := by
  obtain ⟨hL0, hR0⟩ := boost_sig_pair_comm K M a b ha hb (-1)
  have ha_eq : chiralBasisVecMat (K + M) a = sigBasisVecMat K M a :=
    (sigBasisVecMat_of_lt ha).symm
  simp only [neg_one_smul, ← sub_eq_add_neg] at hL0 hR0
  have hL : (sigBasisVecMat K M a * sigBasisVecMat K M b) *
      ((1 / (Real.sqrt 2 : ℂ)) • (chiralBasisVecMat (K + M) a - sigBasisVecMat K M b)) =
      (1 : ℂ) • ((1 / (Real.sqrt 2 : ℂ)) •
        (chiralBasisVecMat (K + M) a - sigBasisVecMat K M b)) := by
    rw [ha_eq, mul_smul_comm, hL0, one_smul, neg_sub]
  have hR : ((1 / (Real.sqrt 2 : ℂ)) • (chiralBasisVecMat (K + M) a - sigBasisVecMat K M b)) *
      (sigBasisVecMat K M a * sigBasisVecMat K M b) =
      (-1 : ℂ) • ((1 / (Real.sqrt 2 : ℂ)) •
        (chiralBasisVecMat (K + M) a - sigBasisVecMat K M b)) := by
    rw [ha_eq, smul_mul_assoc, hR0, neg_one_smul, ← smul_neg, neg_sub]
  rw [boostSpinRotor_conj_eigen K M a b ha hb θ 1 _ hL hR]
  have hexp : ((Real.cosh (θ / 2) : ℂ) - (Real.sinh (θ / 2) : ℂ) * 1) ^ 2 =
      (Real.exp (-θ) : ℂ) := by
    have h1 : Real.cosh (θ / 2) - Real.sinh (θ / 2) = Real.exp (-(θ / 2)) :=
      Real.cosh_sub_sinh _
    have h2 : Real.exp (-(θ / 2)) ^ 2 = Real.exp (-θ) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_one, ← Complex.ofReal_sub, h1, ← Complex.ofReal_pow, h2]
  rw [hexp]

private theorem sigBasisVecMat_boost_pair_even (K M : ℕ) (hKM : (K + M) % 2 = 0)
    (k : Fin ((K + M) / 2)) (_ha : 2 * k.val < K) (hb : K ≤ 2 * k.val + 1) :
    chiralBasisVecMat (K + M) ⟨2 * k.val, by omega⟩ = gammaPlusMat ((K + M) / 2) k ∧
      sigBasisVecMat K M ⟨2 * k.val + 1, by omega⟩ =
        Complex.I • gammaMinusMat ((K + M) / 2) k := by
  refine ⟨?_, ?_⟩
  · rw [chiralBasisVecMat_of_even hKM, evenBasisVecMat_two_mul]
  · rw [sigBasisVecMat_of_le hb, chiralBasisVecMat_of_even hKM, evenBasisVecMat_two_mul_add_one]

/-- In even total dimension `K + M`, boosting the `(2k, 2k+1)` spacelike-timelike pair transforms
`chiralVecMat ((K + M) / 2) k` by `e^θ`. -/
theorem boostSpinRotor_conj_chiralVecMat (K M : ℕ) (hKM : (K + M) % 2 = 0)
    (k : Fin ((K + M) / 2)) (ha : 2 * k.val < K) (hb : K ≤ 2 * k.val + 1) (θ : ℝ) :
    sigSpinMatrixRep K M (boostSpinRotor K M ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          ha hb θ) *
        chiralVecMat ((K + M) / 2) k *
        sigRepHom K M (CliffordAlgebra.reverse (boostSpinRotor K M ⟨2 * k.val, by omega⟩
          ⟨2 * k.val + 1, by omega⟩ ha hb θ : CliffordAlgebra _)) =
      (Real.exp θ : ℂ) • chiralVecMat ((K + M) / 2) k := by
  obtain ⟨h1, h2⟩ := sigBasisVecMat_boost_pair_even K M hKM k ha hb
  rw [chiralVecMat_def, ← h1, ← h2]
  exact boostSpinRotor_conj_chiralPlus K M ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
    ha hb θ

/-- In even total dimension `K + M`, boosting the `(2k, 2k+1)` spacelike-timelike pair transforms
`chiralBarVecMat ((K + M) / 2) k` by `e^{-θ}`. -/
theorem boostSpinRotor_conj_chiralBarVecMat (K M : ℕ) (hKM : (K + M) % 2 = 0)
    (k : Fin ((K + M) / 2)) (ha : 2 * k.val < K) (hb : K ≤ 2 * k.val + 1) (θ : ℝ) :
    sigSpinMatrixRep K M (boostSpinRotor K M ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          ha hb θ) *
        chiralBarVecMat ((K + M) / 2) k *
        sigRepHom K M (CliffordAlgebra.reverse (boostSpinRotor K M ⟨2 * k.val, by omega⟩
          ⟨2 * k.val + 1, by omega⟩ ha hb θ : CliffordAlgebra _)) =
      (Real.exp (-θ) : ℂ) • chiralBarVecMat ((K + M) / 2) k := by
  obtain ⟨h1, h2⟩ := sigBasisVecMat_boost_pair_even K M hKM k ha hb
  rw [chiralBarVecMat_def, ← h1, ← h2]
  exact boostSpinRotor_conj_chiralMinus K M ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
    ha hb θ

/-- Lorentz boost transformation on any chiral basis spinor:
`R \bepsilon_s = e^{(spinorBitCharge s k) \theta} \bepsilon_s`. -/
theorem boostSpinRotor_mulVec_basisSpinor (K M : ℕ) (hKM : (K + M) % 2 = 0)
    (k : Fin ((K + M) / 2)) (ha : 2 * k.val < K) (hb : K ≤ 2 * k.val + 1) (θ : ℝ)
    (s : Fin ((K + M) / 2) → Bool) :
    sigSpinMatrixRep K M (boostSpinRotor K M ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          ha hb θ) *ᵥ
        basisSpinor ((K + M) / 2) s =
      (Real.exp (spinorBitCharge s k * θ) : ℂ) • basisSpinor ((K + M) / 2) s := by
  obtain ⟨h1, h2⟩ := sigBasisVecMat_boost_pair_even K M hKM k ha hb
  have ha' : sigBasisVecMat K M ⟨2 * k.val, by omega⟩ = gammaPlusMat ((K + M) / 2) k := by
    rw [sigBasisVecMat_of_lt ha, h1]
  rw [sigSpinMatrixRep_boostSpinRotor, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ha', h2, mul_smul_comm, Matrix.smul_mulVec,
    gammaPlusMat_mul_gammaMinusMat_mulVec_basisSpinor]
  cases hs : s k
  · simp only [Bool.false_eq_true, ↓reduceIte, spinorBitCharge_false hs, smul_smul, ← sub_smul,
      mul_neg, Complex.I_mul_I, neg_neg]
    rw [mul_one, show (-1 / 2 : ℝ) * θ = -(θ / 2) by ring, ← Real.cosh_sub_sinh,
      ← Complex.ofReal_sub]
  · simp only [↓reduceIte, spinorBitCharge_true hs, smul_smul, ← sub_smul, Complex.I_mul_I]
    rw [mul_neg_one, sub_neg_eq_add, show (1 / 2 : ℝ) * θ = θ / 2 by ring, ← Real.cosh_add_sinh,
      ← Complex.ofReal_add]

/-- Boost action on an up-bit basis spinor (`s k = true`): `e^{\theta/2} \bepsilon_s`. -/
theorem boostSpinRotor_mulVec_basisSpinor_true (K M : ℕ) (hKM : (K + M) % 2 = 0)
    (k : Fin ((K + M) / 2)) (ha : 2 * k.val < K) (hb : K ≤ 2 * k.val + 1) (θ : ℝ)
    {s : Fin ((K + M) / 2) → Bool} (hs : s k = true) :
    sigSpinMatrixRep K M (boostSpinRotor K M ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          ha hb θ) *ᵥ
        basisSpinor ((K + M) / 2) s =
      (Real.exp (θ / 2) : ℂ) • basisSpinor ((K + M) / 2) s := by
  rw [boostSpinRotor_mulVec_basisSpinor K M hKM k ha hb θ s, spinorBitCharge_true hs,
    show (1 / 2 : ℝ) * θ = θ / 2 by ring]

/-- Boost action on a down-bit basis spinor (`s k = false`): `e^{-\theta/2} \bepsilon_s`. -/
theorem boostSpinRotor_mulVec_basisSpinor_false (K M : ℕ) (hKM : (K + M) % 2 = 0)
    (k : Fin ((K + M) / 2)) (ha : 2 * k.val < K) (hb : K ≤ 2 * k.val + 1) (θ : ℝ)
    {s : Fin ((K + M) / 2) → Bool} (hs : s k = false) :
    sigSpinMatrixRep K M (boostSpinRotor K M ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          ha hb θ) *ᵥ
        basisSpinor ((K + M) / 2) s =
      (Real.exp (-θ / 2) : ℂ) • basisSpinor ((K + M) / 2) s := by
  rw [boostSpinRotor_mulVec_basisSpinor K M hKM k ha hb θ s, spinorBitCharge_false hs,
    show (-1 / 2 : ℝ) * θ = -θ / 2 by ring]

/-! ### 3. Complex Conjugation Preserves the Spin Group -/

private def sigConjAxisSign (K : ℕ) (a : ℕ) : ℝ :=
  if a < K then (if a % 2 = 0 then 1 else -1) else (if a % 2 = 0 then -1 else 1)

private theorem sigConjAxisSign_mul_self (K a : ℕ) :
    sigConjAxisSign K a * sigConjAxisSign K a = 1 := by
  rw [sigConjAxisSign]; split_ifs <;> norm_num

private theorem sigBasisVecMat_map_conj_eq_sigConjAxisSign (K M : ℕ) (a : Fin (K + M)) :
    (sigBasisVecMat K M a).map (starRingEnd ℂ) =
      (sigConjAxisSign K a.val : ℂ) • sigBasisVecMat K M a := by
  rw [sigBasisVecMat_map_conj, sigConjAxisSign, smul_smul]
  congr 1; split_ifs <;> norm_num

/-- Axis-sign reflection isometry on `(Fin (K + M) → ℝ, realCliffordForm K M)` realizing complex
conjugation in the chiral representation. -/
def sigConjIsometry (K M : ℕ) :
    (TauCeti.realCliffordForm K M).IsometryEquiv (TauCeti.realCliffordForm K M) where
  toFun v a := sigConjAxisSign K a.val * v a
  invFun v a := sigConjAxisSign K a.val * v a
  left_inv v := by ext a; simp [← mul_assoc, sigConjAxisSign_mul_self]
  right_inv v := by ext a; simp [← mul_assoc, sigConjAxisSign_mul_self]
  map_add' _ _ := by ext a; simp [mul_add]
  map_smul' _ _ := by ext a; simp [mul_left_comm]
  map_app' v := by
    simp only [TauCeti.realCliffordForm_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_mul_mul_comm, sigConjAxisSign_mul_self, one_mul]

@[simp]
theorem sigConjIsometry_apply (K M : ℕ) (v : Fin (K + M) → ℝ) (a : Fin (K + M)) :
    sigConjIsometry K M v a =
      (if a.val < K then (if a.val % 2 = 0 then (1 : ℝ) else -1)
        else (if a.val % 2 = 0 then -1 else 1)) * v a := (rfl)

@[simp]
theorem sigConjIsometry_symm (K M : ℕ) : (sigConjIsometry K M).symm = sigConjIsometry K M := by
  refine DFunLike.ext _ _ fun v ↦ (QuadraticMap.IsometryEquiv.symm_apply_eq _).mpr ?_
  ext a; simp only [sigConjIsometry_apply, ← mul_assoc]; split_ifs <;> simp

/-- Complex conjugation in the chiral representation corresponds to the Clifford algebra map
induced by `sigConjIsometry K M`. -/
theorem sigRepHom_map_conj (K M : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm K M)) :
    (sigRepHom K M x).map (starRingEnd ℂ) =
      sigRepHom K M (CliffordAlgebra.map (sigConjIsometry K M).toIsometry x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℝ ℂ (Matrix _ _ ℂ), Algebra.algebraMap_eq_smul_one,
      Complex.coe_algebraMap, map_conj_smul, map_conj_one, Complex.conj_ofReal]
  | ι v =>
    rw [CliffordAlgebra.map_apply_ι, QuadraticMap.IsometryEquiv.toIsometry_apply, sigRepHom_ι,
      sigRepHom_ι]
    have hsum : (∑ a : Fin (K + M), (v a : ℂ) • sigBasisVecMat K M a).map (starRingEnd ℂ) =
        ∑ a : Fin (K + M), ((v a : ℂ) • sigBasisVecMat K M a).map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.sum_apply]
    rw [hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_conj_smul, Complex.conj_ofReal, sigBasisVecMat_map_conj_eq_sigConjAxisSign,
      smul_smul]
    simp only [sigConjIsometry_apply, sigConjAxisSign]; congr 1; push_cast; ring
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_conj_add, ihx, ihy]
  | mul x y ihx ihy => rw [map_mul, map_mul, map_mul, map_conj_mul, ihx, ihy]

/-- Complex-conjugate rotor in `spinGroup (TauCeti.realCliffordForm K M)` induced by the
axis-sign reflection isometry `sigConjIsometry K M`. -/
noncomputable def sigConjRotor (K M : ℕ) (R : spinGroup (TauCeti.realCliffordForm K M)) :
    spinGroup (TauCeti.realCliffordForm K M) :=
  QuadraticMap.Isometry.spinGroupMap (sigConjIsometry K M).toIsometry R

/-- Unfolding lemma for `sigConjRotor`. -/
theorem sigConjRotor_def (K M : ℕ) (R : spinGroup (TauCeti.realCliffordForm K M)) :
    sigConjRotor K M R =
      QuadraticMap.Isometry.spinGroupMap (sigConjIsometry K M).toIsometry R := (rfl)

@[simp]
theorem sigConjRotor_involutive (K M : ℕ) (R : spinGroup (TauCeti.realCliffordForm K M)) :
    sigConjRotor K M (sigConjRotor K M R) = R := by
  apply Subtype.ext
  have h1 : ((sigConjIsometry K M).toIsometry.comp (sigConjIsometry K M).toIsometry :
      (TauCeti.realCliffordForm K M) →qᵢ (TauCeti.realCliffordForm K M)) =
      QuadraticMap.Isometry.id (TauCeti.realCliffordForm K M) := by
    ext v a
    simp only [QuadraticMap.Isometry.comp_apply, QuadraticMap.IsometryEquiv.toIsometry_apply,
      QuadraticMap.Isometry.id_apply, sigConjIsometry_apply, ← mul_assoc]
    split_ifs <;> ring
  have h2 := DFunLike.congr_fun (QuadraticMap.Isometry.spinGroupMap_comp
    (sigConjIsometry K M).toIsometry (sigConjIsometry K M).toIsometry) R
  simp only [MonoidHom.comp_apply, h1, QuadraticMap.Isometry.spinGroupMap_id,
    MonoidHom.id_apply] at h2
  simpa [sigConjRotor_def] using congrArg Subtype.val h2

/-- The matrix representation of `sigConjRotor K M R` is the entrywise complex conjugate of
`sigSpinMatrixRep K M R`. -/
@[simp]
theorem sigSpinMatrixRep_sigConjRotor (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    sigSpinMatrixRep K M (sigConjRotor K M R) =
      (sigSpinMatrixRep K M R).map (starRingEnd ℂ) := by
  rw [sigSpinMatrixRep_def, sigConjRotor_def, QuadraticMap.Isometry.coe_spinGroupMap_apply,
    ← sigRepHom_map_conj, ← sigSpinMatrixRep_def]

/-- The entrywise complex conjugate of any `Spin(K, M)` rotor matrix is again the representation
matrix of a `Spin(K, M)` rotor. -/
theorem exists_sigSpinMatrixRep_eq_map_conj (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    ∃ R' : spinGroup (TauCeti.realCliffordForm K M),
      sigSpinMatrixRep K M R' = (sigSpinMatrixRep K M R).map (starRingEnd ℂ) :=
  ⟨sigConjRotor K M R, sigSpinMatrixRep_sigConjRotor K M R⟩

end Papers.arxiv_2212_11998
