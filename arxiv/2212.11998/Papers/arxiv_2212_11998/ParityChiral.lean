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

public import Papers.arxiv_2212_11998.ParityTime

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Primed Odd-Dimensional Spinor Metrics and Chiral Subalgebras

Formalizes Appendix C and Section 5 of Hamilton (*The Supergeometric Algebra*, arXiv:2212.11998),
together with the second form of the odd-dimensional multivector transpose-commutation identity.

## Main declarations

- `Papers.arxiv_2212_11998.primedOddSpinorMetric`,
  `Papers.arxiv_2212_11998.primedOddAltDropSpinorMetric`: primed odd-dimensional spinor metrics
  in `2^{n+1} × 2^{n+1}` matrices, block identifications (`liftSignedMat`), transpose-commutation
  laws avoiding the scalar coordinate, and `Spin(2n + 1)` invariance under `scalarEmbedSkipOddSpin`
  and `scalarEmbedSkipEvenSpin`.
- `Papers.arxiv_2212_11998.bitUpCount`, `Papers.arxiv_2212_11998.chiralProjR`,
  `Papers.arxiv_2212_11998.chiralProjL`, `Papers.arxiv_2212_11998.chiralProjRElem`,
  `Papers.arxiv_2212_11998.chiralProjLElem`: chiral projectors `½ (1 ± \varkappa_{2n})`,
  idempotency, orthogonality, Hodge-dual expression, outer-product chirality, invariance under
  `Spin(2n)` and version-2 odd `Spin(2n + 1)` embeddings, and non-invariance under version-1
  odd `Spin(2n + 1)` rotations.

## Source correspondence

- Appendix C: `primedOddSpinorMetric`,
  `primedOddAltDropSpinorMetric`, `primedOddSpinorMetric_eq_liftSignedMat`,
  `primedOddAltDropSpinorMetric_mul_I_gammaMinusMat`,
  `scalarEmbedSkipOddSpin_transpose_mul_primedOddSpinorMetric_mul`,
  `scalarEmbedSkipEvenSpin_transpose_mul_primedOddAltDropSpinorMetric_mul`,
  `skipAxisSpinHom_transpose_mul_evenAltSpinorMetric_mul`.
- Section 5: `chiralProjR`, `chiralProjL`, `chiralProjR_mul_self`,
  `chiralProjL_mul_self`, `chiralProjR_mul_eq_pseudoscalar`,
  `evenSpinMatrixRep_commute_chiralProjR`,
  `oddSpinMatrixRep_oddExtraSpinRotation_not_preserve_chiralR`,
  `evenSpinMatrixRep_skipAxisSpinHom_commute_evenChiralOpMat`.
- `\label{pspinormetriccommutepp}`: `oddMultivectorMat_transpose_mul_oddSpinorMetric'`,
  `oddMultivectorMat_transpose_mul_evenAltSpinorMetric'`.

## Formalization Notes

Section 5 (`L2570--2573`) states `(P_R)^2 = (P_L)^2 = 1`; the true law is idempotency
(`chiralProjR_mul_self`, `chiralProjL_mul_self`), while `chiralProjR_ne_one` (`n ≥ 1`) and
`chiralProjL_ne_one` (`n : ℕ`) disprove `P^2 = 1` (see `Errata` Item 3).
-/

public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ### 1. Appendix C: Primed Odd-Dimensional Spinor Metrics and Invariance -/

/-- Primed standard spinor metric `\varepsilon'_N = \varepsilon_{N+1} \bgamma_N` in
`2^{n+1} × 2^{n+1}` matrices (`\label{pspinormetricpodd2}`, Appendix C). -/
def primedOddSpinorMetric (n : ℕ) : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  evenSpinorMetric (n + 1) * gammaPlusMat (n + 1) (Fin.last n)

/-- Unfolding lemma for `primedOddSpinorMetric`. -/
theorem primedOddSpinorMetric_def (n : ℕ) :
    primedOddSpinorMetric n = evenSpinorMetric (n + 1) * gammaPlusMat (n + 1) (Fin.last n) := (rfl)

/-- Primed dropped alternative spinor metric
`\varepsilon'_{\mathrm{alt}, N} = \varepsilon_{\mathrm{alt}, N+1} (-i \bgamma_{N+1})`
in `2^{n+1} × 2^{n+1}` matrices (`\label{pspinormetricpodd2}`, Appendix C). -/
def primedOddAltDropSpinorMetric (n : ℕ) : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  evenAltSpinorMetric (n + 1) * ((-Complex.I) • gammaMinusMat (n + 1) (Fin.last n))

/-- Unfolding lemma for `primedOddAltDropSpinorMetric`. -/
theorem primedOddAltDropSpinorMetric_def (n : ℕ) :
    primedOddAltDropSpinorMetric n =
      evenAltSpinorMetric (n + 1) * ((-Complex.I) • gammaMinusMat (n + 1) (Fin.last n)) := (rfl)

/-- Identity `\varepsilon'_N = \mathrm{diag}(\varepsilon_{N-1}, (-1)^n \varepsilon_{N-1})`. -/
theorem primedOddSpinorMetric_eq_liftSignedMat (n : ℕ) :
    primedOddSpinorMetric n = liftSignedMat ((-1 : ℂ) ^ n) (evenSpinorMetric n) := by
  rw [primedOddSpinorMetric_def, evenSpinorMetric_succ, gammaPlusMat_succ_last, blockMat_mul,
    liftSignedMat_def]
  simp

/-- Identity
`\varepsilon'_{\mathrm{alt}, N} =
\mathrm{diag}(\varepsilon_{\mathrm{alt}, N-1}, (-1)^n \varepsilon_{\mathrm{alt}, N-1})`. -/
theorem primedOddAltDropSpinorMetric_eq_liftSignedMat (n : ℕ) :
    primedOddAltDropSpinorMetric n = liftSignedMat ((-1 : ℂ) ^ n) (evenAltSpinorMetric n) := by
  have h1 : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
  have h2 : (-Complex.I) * (-Complex.I) = -1 := by simp [Complex.I_mul_I]
  rw [primedOddAltDropSpinorMetric_def, evenAltSpinorMetric_succ, gammaMinusMat_succ_last,
    blockMat_smul, smul_zero, smul_smul, smul_smul, h1, h2, one_smul, neg_one_smul, blockMat_mul,
    liftSignedMat_def]
  simp [pow_succ']

/-- Adjoining `i \bgamma_{N+1}` recovers `\varepsilon_{\mathrm{alt}, N+1}`. -/
theorem primedOddAltDropSpinorMetric_mul_I_gammaMinusMat (n : ℕ) :
    primedOddAltDropSpinorMetric n * (Complex.I • gammaMinusMat (n + 1) (Fin.last n)) =
      evenAltSpinorMetric (n + 1) := by
  rw [primedOddAltDropSpinorMetric_def, mul_assoc, smul_mul_smul_comm, neg_mul, Complex.I_mul_I,
    neg_neg, gammaMinusMat_mul_self, one_smul, mul_one]

@[simp]
theorem primedOddSpinorMetric_map_conj (n : ℕ) :
    (primedOddSpinorMetric n).map (starRingEnd ℂ) = primedOddSpinorMetric n := by
  rw [primedOddSpinorMetric_eq_liftSignedMat, liftSignedMat_map_conj (by simp),
    evenSpinorMetric_map_conj]

@[simp]
theorem primedOddAltDropSpinorMetric_map_conj (n : ℕ) :
    (primedOddAltDropSpinorMetric n).map (starRingEnd ℂ) = primedOddAltDropSpinorMetric n := by
  rw [primedOddAltDropSpinorMetric_eq_liftSignedMat, liftSignedMat_map_conj (by simp),
    evenAltSpinorMetric_map_conj]

@[simp]
theorem primedOddSpinorMetric_transpose_mul (n : ℕ) :
    (primedOddSpinorMetric n)ᵀ * primedOddSpinorMetric n = 1 := by
  rw [primedOddSpinorMetric_eq_liftSignedMat, liftSignedMat_transpose, liftSignedMat_mul,
    evenSpinorMetric_transpose_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    liftSignedMat_def, one_smul, blockMat_one]

@[simp]
theorem primedOddSpinorMetric_mul_transpose (n : ℕ) :
    primedOddSpinorMetric n * (primedOddSpinorMetric n)ᵀ = 1 := by
  rw [primedOddSpinorMetric_eq_liftSignedMat, liftSignedMat_transpose, liftSignedMat_mul,
    evenSpinorMetric_mul_transpose, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    liftSignedMat_def, one_smul, blockMat_one]

@[simp]
theorem primedOddAltDropSpinorMetric_transpose_mul (n : ℕ) :
    (primedOddAltDropSpinorMetric n)ᵀ * primedOddAltDropSpinorMetric n = 1 := by
  rw [primedOddAltDropSpinorMetric_eq_liftSignedMat, liftSignedMat_transpose, liftSignedMat_mul,
    evenAltSpinorMetric_transpose_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    liftSignedMat_def, one_smul, blockMat_one]

@[simp]
theorem primedOddAltDropSpinorMetric_mul_transpose (n : ℕ) :
    primedOddAltDropSpinorMetric n * (primedOddAltDropSpinorMetric n)ᵀ = 1 := by
  rw [primedOddAltDropSpinorMetric_eq_liftSignedMat, liftSignedMat_transpose, liftSignedMat_mul,
    evenAltSpinorMetric_mul_transpose, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    liftSignedMat_def, one_smul, blockMat_one]

/-- Square of `primedOddSpinorMetric n`, matching `\varepsilon_{2n}^2 = (-1)^{(2n+1)/4} \cdot 1`.
-/
theorem primedOddSpinorMetric_mul_self (n : ℕ) :
    primedOddSpinorMetric n * primedOddSpinorMetric n =
      ((-1 : ℂ) ^ ((2 * n + 1) / 4)) • 1 := by
  rw [primedOddSpinorMetric_eq_liftSignedMat, liftSignedMat_mul, evenSpinorMetric_mul_self,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, liftSignedMat_smul,
    liftSignedMat_def, one_smul, blockMat_one]

/-- Symmetry sign of `(primedOddSpinorMetric n)ᵀ = (-1)^{(2n+1)/4} \varepsilon'_N`. -/
theorem primedOddSpinorMetric_transpose_eq_sign_smul (n : ℕ) :
    (primedOddSpinorMetric n)ᵀ = ((-1 : ℂ) ^ ((2 * n + 1) / 4)) • primedOddSpinorMetric n := by
  rw [primedOddSpinorMetric_eq_liftSignedMat, liftSignedMat_transpose,
    evenSpinorMetric_transpose_eq_sign_smul, liftSignedMat_smul]

/-- Square of `primedOddAltDropSpinorMetric n`, matching `\varepsilon_{\mathrm{alt}, 2n}^2`. -/
theorem primedOddAltDropSpinorMetric_mul_self (n : ℕ) :
    primedOddAltDropSpinorMetric n * primedOddAltDropSpinorMetric n =
      ((-1 : ℂ) ^ ((2 * n + 2) / 4)) • 1 := by
  rw [primedOddAltDropSpinorMetric_eq_liftSignedMat, liftSignedMat_mul,
    evenAltSpinorMetric_mul_self, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    liftSignedMat_smul, liftSignedMat_def, one_smul, blockMat_one]

/-- Symmetry sign
`(primedOddAltDropSpinorMetric n)ᵀ = (-1)^{(2n+2)/4} \varepsilon'_{\mathrm{alt}, N}`. -/
theorem primedOddAltDropSpinorMetric_transpose_eq_sign_smul (n : ℕ) :
    (primedOddAltDropSpinorMetric n)ᵀ =
      ((-1 : ℂ) ^ ((2 * n + 2) / 4)) • primedOddAltDropSpinorMetric n := by
  rw [primedOddAltDropSpinorMetric_eq_liftSignedMat, liftSignedMat_transpose,
    evenAltSpinorMetric_transpose_eq_sign_smul, liftSignedMat_smul]

/-- Transpose-commutation law for `primedOddSpinorMetric n` on all basis vectors avoiding `2n`. -/
theorem evenBasisVecMat_transpose_mul_primedOddSpinorMetric (n : ℕ)
    {b : Fin (2 * (n + 1))} (hb : b ≠ ⟨2 * n, by omega⟩) :
    (evenBasisVecMat (n + 1) b)ᵀ * primedOddSpinorMetric n =
      ((-1 : ℂ) ^ (n + 1)) • (primedOddSpinorMetric n * evenBasisVecMat (n + 1) b) := by
  rw [primedOddSpinorMetric_eq_liftSignedMat]
  by_cases hlt : b.val < 2 * n
  · let b0 : Fin (2 * n) := ⟨b.val, hlt⟩
    have hb' : b = ⟨b0.val, by omega⟩ := Fin.ext rfl
    rw [hb', evenBasisVecMat_succ_castAdd b0, liftSignedMat_transpose, liftSignedMat_mul,
      liftSignedMat_mul, evenBasisVecMat_transpose_mul_evenSpinorMetric,
      show (2 * n + 3) / 2 = n + 1 by omega, liftSignedMat_smul, mul_comm (-1 : ℂ)]
  · have h21 : b.val = 2 * n + 1 := by
      have hne : b.val ≠ 2 * n := fun e ↦ hb (Fin.ext e)
      omega
    have hb' : b = ⟨2 * n + 1, by omega⟩ := Fin.ext h21
    rw [hb', evenBasisVecMat_succ_two_mul_last_add_one, gammaMinusMat_succ_last, liftSignedMat_def]
    simp only [blockMat_transpose, transpose_zero, transpose_smul, transpose_neg, transpose_one,
      blockMat_mul, mul_zero, zero_mul, add_zero, zero_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, blockMat_smul, smul_zero, smul_smul, neg_smul, neg_mul, mul_neg, neg_zero]
    have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    congr 1
    · rw [pow_succ, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
    · rw [pow_succ, ← neg_smul]; congr 1
      linear_combination Complex.I * hpow

/-- Transpose-commutation law for `evenAltSpinorMetric (n + 1)` on all basis vectors. -/
theorem evenBasisVecMat_transpose_mul_evenAltSpinorMetric_succ (n : ℕ) (b : Fin (2 * (n + 1))) :
    (evenBasisVecMat (n + 1) b)ᵀ * evenAltSpinorMetric (n + 1) =
      ((-1 : ℂ) ^ (n + 1)) • (evenAltSpinorMetric (n + 1) * evenBasisVecMat (n + 1) b) := by
  simpa [show (2 * (n + 1)) / 2 = n + 1 by omega] using
    evenBasisVecMat_transpose_mul_evenAltSpinorMetric (n + 1) b

/-- Transpose-commutation law for `primedOddAltDropSpinorMetric n` on all basis vectors avoiding
`2n + 1`. -/
theorem evenBasisVecMat_transpose_mul_primedOddAltDropSpinorMetric (n : ℕ)
    {b : Fin (2 * (n + 1))} (hb : b ≠ ⟨2 * n + 1, by omega⟩) :
    (evenBasisVecMat (n + 1) b)ᵀ * primedOddAltDropSpinorMetric n =
      ((-1 : ℂ) ^ n) • (primedOddAltDropSpinorMetric n * evenBasisVecMat (n + 1) b) := by
  rw [primedOddAltDropSpinorMetric_eq_liftSignedMat]
  by_cases hlt : b.val < 2 * n
  · let b0 : Fin (2 * n) := ⟨b.val, hlt⟩
    have hb' : b = ⟨b0.val, by omega⟩ := Fin.ext rfl
    rw [hb', evenBasisVecMat_succ_castAdd b0, liftSignedMat_transpose, liftSignedMat_mul,
      liftSignedMat_mul, evenBasisVecMat_transpose_mul_evenAltSpinorMetric,
      show (2 * n) / 2 = n by omega, liftSignedMat_smul, mul_comm (-1 : ℂ)]
  · have h20 : b.val = 2 * n := by
      have hne : b.val ≠ 2 * n + 1 := fun e ↦ hb (Fin.ext e)
      omega
    have hb' : b = ⟨2 * n, by omega⟩ := Fin.ext h20
    rw [hb', evenBasisVecMat_succ_two_mul_last, gammaPlusMat_succ_last, liftSignedMat_def]
    simp only [blockMat_transpose, transpose_zero, transpose_one, blockMat_mul, mul_zero,
      zero_mul, add_zero, zero_add, mul_smul_comm, one_mul, mul_one,
      blockMat_smul, smul_zero, smul_smul]
    have hs : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hs, one_smul]

private theorem evenRealRepHom_skipAxis_ι_transpose_mul_metric {n : ℕ}
    (skip : Fin (2 * (n + 1))) (E : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) (s : ℂ)
    (hE : ∀ b : Fin (2 * (n + 1)), b ≠ skip →
      (evenBasisVecMat (n + 1) b)ᵀ * E = s • (E * evenBasisVecMat (n + 1) b))
    (v : Fin (2 * n + 1) → ℝ) :
    (evenRealRepHom (n + 1)
        (CliffordAlgebra.ι _ (skipAxisIsometry (2 * n + 1) skip v)))ᵀ * E =
      s • (E * evenRealRepHom (n + 1)
        (CliffordAlgebra.ι _ (skipAxisIsometry (2 * n + 1) skip v))) := by
  rw [evenRealRepHom_ι, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b = skip
  · subst hb
    simp [skipAxisIsometry_apply]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, hE b hb, Matrix.mul_smul, smul_comm]

/-- Even elements avoiding the scalar axis `skip` satisfy `Rᵀ * E = E * R̃` for any matrix `E`
whose basis transpose-commutation holds off `skip`. -/
theorem evenRealRepHom_skipAxis_even_transpose_mul_metric {n : ℕ}
    (skip : Fin (2 * (n + 1))) (E : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) (s : ℂ)
    (hs : s * s = 1)
    (hE : ∀ b : Fin (2 * (n + 1)), b ≠ skip →
      (evenBasisVecMat (n + 1) b)ᵀ * E = s • (E * evenBasisVecMat (n + 1) b))
    {x : CliffordAlgebra (TauCeti.realCliffordForm (2 * n + 1) 0)}
    (hx : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    (evenRealRepHom (n + 1)
        (CliffordAlgebra.map (skipAxisIsometry (2 * n + 1) skip) x))ᵀ * E =
      E * evenRealRepHom (n + 1)
        (CliffordAlgebra.reverse (CliffordAlgebra.map (skipAxisIsometry (2 * n + 1) skip) x)) := by
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ ihx ihy =>
    simp [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have hpair :
        ((evenRealRepHom (n + 1))
            ((CliffordAlgebra.map (skipAxisIsometry (2 * n + 1) skip))
              (CliffordAlgebra.ι _ m₂)))ᵀ *
          (((evenRealRepHom (n + 1))
            ((CliffordAlgebra.map (skipAxisIsometry (2 * n + 1) skip))
              (CliffordAlgebra.ι _ m₁)))ᵀ * E) =
        E * ((evenRealRepHom (n + 1))
            ((CliffordAlgebra.map (skipAxisIsometry (2 * n + 1) skip))
              (CliffordAlgebra.ι _ m₂)) *
          (evenRealRepHom (n + 1))
            ((CliffordAlgebra.map (skipAxisIsometry (2 * n + 1) skip))
              (CliffordAlgebra.ι _ m₁))) := by
      have hm1 :
          ((evenRealRepHom (n + 1))
            (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
              (skipAxisIsometry (2 * n + 1) skip m₁)))ᵀ * E =
          s • (E * (evenRealRepHom (n + 1))
            (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
              (skipAxisIsometry (2 * n + 1) skip m₁))) :=
        evenRealRepHom_skipAxis_ι_transpose_mul_metric skip E s hE m₁
      have hm2 :
          ((evenRealRepHom (n + 1))
            (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
              (skipAxisIsometry (2 * n + 1) skip m₂)))ᵀ * E =
          s • (E * (evenRealRepHom (n + 1))
            (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
              (skipAxisIsometry (2 * n + 1) skip m₂))) :=
        evenRealRepHom_skipAxis_ι_transpose_mul_metric skip E s hE m₂
      rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι, hm1, Matrix.mul_smul,
        ← Matrix.mul_assoc, hm2, Matrix.smul_mul, smul_smul, hs, one_smul, Matrix.mul_assoc]
    have hrev1 :
        CliffordAlgebra.reverse
            (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
              (skipAxisIsometry (2 * n + 1) skip m₁)) =
          CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
            (skipAxisIsometry (2 * n + 1) skip m₁) :=
      CliffordAlgebra.reverse_ι _
    have hrev2 :
        CliffordAlgebra.reverse
            (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
              (skipAxisIsometry (2 * n + 1) skip m₂)) =
          CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
            (skipAxisIsometry (2 * n + 1) skip m₂) :=
      CliffordAlgebra.reverse_ι _
    rw [map_mul, map_mul, map_mul, map_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hpair, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι,
      hrev2, hrev1, ← map_mul, ← map_mul]

/-- Spin-group invariance `Rᵀ * ε'_N * R = ε'_N` under the embedded `Spin(2n + 1)` subgroup
avoiding `γ_N` (`2n`). -/
theorem scalarEmbedSkipOddSpin_transpose_mul_primedOddSpinorMetric_mul (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    (evenSpinMatrixRep (n + 1) (scalarEmbedSkipOddSpin n R))ᵀ * primedOddSpinorMetric n *
        evenSpinMatrixRep (n + 1) (scalarEmbedSkipOddSpin n R) =
      primedOddSpinorMetric n := by
  have htr : (evenSpinMatrixRep (n + 1) (scalarEmbedSkipOddSpin n R))ᵀ *
        primedOddSpinorMetric n =
      primedOddSpinorMetric n * evenRealRepHom (n + 1)
        (CliffordAlgebra.reverse (scalarEmbedSkipOddSpin n R : CliffordAlgebra _)) := by
    simp_rw [evenSpinMatrixRep_def, scalarEmbedSkipOddSpin_def, scalarEmbedSkipOddIsometry_def,
      QuadraticMap.Isometry.coe_spinGroupMap_apply]
    exact evenRealRepHom_skipAxis_even_transpose_mul_metric ⟨2 * n, by omega⟩
      (primedOddSpinorMetric n) ((-1 : ℂ) ^ (n + 1)) (by rw [← mul_pow]; simp)
      (fun b hb ↦ evenBasisVecMat_transpose_mul_primedOddSpinorMetric n hb)
      (spinGroup.mem_even R.2)
  rw [htr, Matrix.mul_assoc, evenSpinMatrixRep_reverse_mul, Matrix.mul_one]

/-- Spin-group invariance `Rᵀ * ε'_{\mathrm{alt}, N} * R = ε'_{\mathrm{alt}, N}` under the
embedded `Spin(2n + 1)` subgroup avoiding `γ_{N+1}` (`2n + 1`). -/
theorem scalarEmbedSkipEvenSpin_transpose_mul_primedOddAltDropSpinorMetric_mul (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    (evenSpinMatrixRep (n + 1) (scalarEmbedSkipEvenSpin n R))ᵀ * primedOddAltDropSpinorMetric n *
        evenSpinMatrixRep (n + 1) (scalarEmbedSkipEvenSpin n R) =
      primedOddAltDropSpinorMetric n := by
  have htr : (evenSpinMatrixRep (n + 1) (scalarEmbedSkipEvenSpin n R))ᵀ *
        primedOddAltDropSpinorMetric n =
      primedOddAltDropSpinorMetric n * evenRealRepHom (n + 1)
        (CliffordAlgebra.reverse (scalarEmbedSkipEvenSpin n R : CliffordAlgebra _)) := by
    simp_rw [evenSpinMatrixRep_def, scalarEmbedSkipEvenSpin_def, scalarEmbedSkipEvenIsometry_def,
      QuadraticMap.Isometry.coe_spinGroupMap_apply]
    exact evenRealRepHom_skipAxis_even_transpose_mul_metric ⟨2 * n + 1, by omega⟩
      (primedOddAltDropSpinorMetric n) ((-1 : ℂ) ^ n) (by rw [← mul_pow]; simp)
      (fun b hb ↦ evenBasisVecMat_transpose_mul_primedOddAltDropSpinorMetric n hb)
      (spinGroup.mem_even R.2)
  rw [htr, Matrix.mul_assoc, evenSpinMatrixRep_reverse_mul, Matrix.mul_one]

/-- `Spin(2n + 1)` invariance of `evenAltSpinorMetric (n + 1)` under BOTH embeddings. -/
theorem skipAxisSpinHom_transpose_mul_evenAltSpinorMetric_mul (n : ℕ)
    (skip : Fin (2 * (n + 1))) (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    (evenSpinMatrixRep (n + 1) (skipAxisSpinHom (2 * n + 1) skip R))ᵀ *
        evenAltSpinorMetric (n + 1) *
        evenSpinMatrixRep (n + 1) (skipAxisSpinHom (2 * n + 1) skip R) =
      evenAltSpinorMetric (n + 1) :=
  evenSpinMatrixRep_transpose_mul_evenAltSpinorMetric_mul (n + 1) _

/-! ### 2. Section 5: Chiral Subalgebras, Projections, and Rotational Invariance -/

/-- Number of up (`true`) bits in a spinor bitcode `a : Fin n → Bool`. -/
def bitUpCount {n : ℕ} (a : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k ↦ a k = true).card

/-- Unfolding lemma for `bitUpCount`. -/
theorem bitUpCount_def {n : ℕ} (a : Fin n → Bool) :
    bitUpCount a = (Finset.univ.filter fun k ↦ a k = true).card := (rfl)

/-- The counts of up bits and down bits in `a : Fin n → Bool` sum to `n`. -/
theorem bitUpCount_add_bitDownCount {n : ℕ} (a : Fin n → Bool) :
    bitUpCount a + bitDownCount a = n := by
  rw [bitUpCount_def, bitDownCount_def]
  have hpart : (Finset.univ.filter fun k : Fin n ↦ a k = true) ∪
      (Finset.univ.filter fun k : Fin n ↦ a k = false) = Finset.univ := by
    ext k; cases a k <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ a k = true)
      (Finset.univ.filter fun k : Fin n ↦ a k = false) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp_all
  rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_fin]

/-- Action of `\varkappa_{2n}` on a basis spinor: `\varkappa_{2n} \bepsilon_a = (-1)^{|down(a)|}
\bepsilon_a`. -/
theorem evenChiralOpMat_mulVec_basisSpinor_eq_bitDownCount (n : ℕ) (a : Fin n → Bool) :
    evenChiralOpMat n *ᵥ basisSpinor n a =
      ((-1 : ℂ) ^ bitDownCount a) • basisSpinor n a :=
  evenChiralOpMat_mulVec_basisSpinor n a

@[simp]
theorem evenChiralOpMat_mulVec_basisSpinor_allTrue (n : ℕ) :
    evenChiralOpMat n *ᵥ basisSpinor n (fun _ ↦ true) = basisSpinor n (fun _ ↦ true) := by
  rw [evenChiralOpMat_mulVec_basisSpinor_eq_bitDownCount, bitDownCount_def]
  simp

/-- Right-handed chiral projection matrix `P_R = ½ (1 + \varkappa_{2n})`. -/
noncomputable def chiralProjR (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (1 / 2 : ℂ) • (1 + evenChiralOpMat n)

/-- Left-handed chiral projection matrix `P_L = ½ (1 - \varkappa_{2n})`. -/
noncomputable def chiralProjL (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (1 / 2 : ℂ) • (1 - evenChiralOpMat n)

theorem chiralProjR_def (n : ℕ) :
    chiralProjR n = (1 / 2 : ℂ) • (1 + evenChiralOpMat n) := (rfl)

theorem chiralProjL_def (n : ℕ) :
    chiralProjL n = (1 / 2 : ℂ) • (1 - evenChiralOpMat n) := (rfl)

/-- Right-handed chiral projection element `½ (1 + \varkappa_{2n})` in `CliffordAlgebra`. -/
noncomputable def chiralProjRElem (n : ℕ) : CliffordAlgebra (euclidComplexForm (2 * n)) :=
  (1 / 2 : ℂ) • (1 + chiralElem n)

/-- Left-handed chiral projection element `½ (1 - \varkappa_{2n})` in `CliffordAlgebra`. -/
noncomputable def chiralProjLElem (n : ℕ) : CliffordAlgebra (euclidComplexForm (2 * n)) :=
  (1 / 2 : ℂ) • (1 - chiralElem n)

theorem chiralProjRElem_def (n : ℕ) :
    chiralProjRElem n = (1 / 2 : ℂ) • (1 + chiralElem n) := (rfl)

theorem chiralProjLElem_def (n : ℕ) :
    chiralProjLElem n = (1 / 2 : ℂ) • (1 - chiralElem n) := (rfl)

@[simp]
theorem evenRepHom_chiralProjRElem (n : ℕ) :
    evenRepHom n (chiralProjRElem n) = chiralProjR n := by
  rw [chiralProjRElem_def, chiralProjR_def, map_smul, map_add, map_one, evenRepHom_chiralElem]

@[simp]
theorem evenRepHom_chiralProjLElem (n : ℕ) :
    evenRepHom n (chiralProjLElem n) = chiralProjL n := by
  rw [chiralProjLElem_def, chiralProjL_def, map_smul, map_sub, map_one, evenRepHom_chiralElem]

@[simp]
theorem chiralElem_mul_self (n : ℕ) : chiralElem n * chiralElem n = 1 := by
  apply (chiralEvenAlgEquiv n).injective
  simp

/-- True idempotent law `(P_R)^2 = P_R` (contrasting with the Section 5 L2571 typo `= 1`). -/
@[simp]
theorem chiralProjR_mul_self (n : ℕ) : chiralProjR n * chiralProjR n = chiralProjR n := by
  rw [chiralProjR_def, smul_mul_smul_comm, mul_add, add_mul, add_mul]
  simp only [one_mul, mul_one, evenChiralOpMat_mul_self]
  module

/-- True idempotent law `(P_L)^2 = P_L` (contrasting with the Section 5 L2571 typo `= 1`). -/
@[simp]
theorem chiralProjL_mul_self (n : ℕ) : chiralProjL n * chiralProjL n = chiralProjL n := by
  rw [chiralProjL_def, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul]
  simp only [one_mul, mul_one, evenChiralOpMat_mul_self]
  module

/-- For `n ≥ 1`, the right-handed projector `P_R` is distinct from the identity matrix `1`. -/
theorem chiralProjR_ne_one {n : ℕ} (hn : 1 ≤ n) : chiralProjR n ≠ 1 := by
  intro h
  have htr := congrArg Matrix.trace h
  rw [chiralProjR_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    evenChiralOpMat_trace, ite_eq_right (by omega), add_zero, smul_eq_mul] at htr
  have hp : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hmul : (1 / 2 : ℂ) * ((2 ^ n : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) := htr
  have hhalf : (1 / 2 : ℂ) = 1 := mul_right_cancel₀ hp (hmul.trans (one_mul _).symm)
  norm_num at hhalf

/-- For every `n : ℕ`, the left-handed projector `P_L` is distinct from the identity matrix `1`. -/
theorem chiralProjL_ne_one (n : ℕ) : chiralProjL n ≠ 1 := by
  intro h
  have hmul := congrArg (· *ᵥ basisSpinor n (fun _ ↦ true)) h
  have hlhs : chiralProjL n *ᵥ basisSpinor n (fun _ ↦ true) = 0 := by
    rw [chiralProjL_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      evenChiralOpMat_mulVec_basisSpinor_allTrue, sub_self, smul_zero]
  rw [hlhs, Matrix.one_mulVec] at hmul
  have hentry := congrFun hmul (bitcodeEquiv n (fun _ ↦ true))
  simp at hentry

@[simp]
theorem chiralProjR_mul_chiralProjL (n : ℕ) : chiralProjR n * chiralProjL n = 0 := by
  rw [chiralProjR_def, chiralProjL_def, smul_mul_smul_comm, mul_sub, add_mul, add_mul]
  simp only [one_mul, mul_one, evenChiralOpMat_mul_self]
  module

@[simp]
theorem chiralProjL_mul_chiralProjR (n : ℕ) : chiralProjL n * chiralProjR n = 0 := by
  rw [chiralProjL_def, chiralProjR_def, smul_mul_smul_comm, mul_add, sub_mul, sub_mul]
  simp only [one_mul, mul_one, evenChiralOpMat_mul_self]
  module

@[simp]
theorem chiralProjR_add_chiralProjL (n : ℕ) : chiralProjR n + chiralProjL n = 1 := by
  rw [chiralProjR_def, chiralProjL_def]; module

/-- Expression of `P_R` in terms of the even pseudoscalar `I_{2n}`. -/
theorem chiralProjR_eq_pseudoscalar (n : ℕ) :
    chiralProjR n = (1 / 2 : ℂ) • (1 + (-Complex.I) ^ n • evenPseudoscalarMat n) := by
  rw [chiralProjR_def, evenChiralOpMat_def]

/-- Expression of `P_L` in terms of the even pseudoscalar `I_{2n}`. -/
theorem chiralProjL_eq_pseudoscalar (n : ℕ) :
    chiralProjL n = (1 / 2 : ℂ) • (1 - (-Complex.I) ^ n • evenPseudoscalarMat n) := by
  rw [chiralProjL_def, evenChiralOpMat_def]

@[simp]
theorem chiralProjRElem_mul_self (n : ℕ) :
    chiralProjRElem n * chiralProjRElem n = chiralProjRElem n := by
  apply (chiralEvenAlgEquiv n).injective; simp

@[simp]
theorem chiralProjLElem_mul_self (n : ℕ) :
    chiralProjLElem n * chiralProjLElem n = chiralProjLElem n := by
  apply (chiralEvenAlgEquiv n).injective; simp

@[simp]
theorem chiralProjRElem_mul_chiralProjLElem (n : ℕ) :
    chiralProjRElem n * chiralProjLElem n = 0 := by
  apply (chiralEvenAlgEquiv n).injective; simp

@[simp]
theorem chiralProjLElem_mul_chiralProjRElem (n : ℕ) :
    chiralProjLElem n * chiralProjRElem n = 0 := by
  apply (chiralEvenAlgEquiv n).injective; simp

@[simp]
theorem chiralProjRElem_add_chiralProjLElem (n : ℕ) :
    chiralProjRElem n + chiralProjLElem n = 1 := by
  apply (chiralEvenAlgEquiv n).injective; simp

@[simp]
theorem evenChiralOpMat_mul_chiralProjR (n : ℕ) :
    evenChiralOpMat n * chiralProjR n = chiralProjR n := by
  rw [chiralProjR_def, mul_smul_comm, mul_add, mul_one, evenChiralOpMat_mul_self, add_comm]

@[simp]
theorem evenChiralOpMat_mul_chiralProjL (n : ℕ) :
    evenChiralOpMat n * chiralProjL n = -chiralProjL n := by
  rw [chiralProjL_def, mul_smul_comm, mul_sub, mul_one, evenChiralOpMat_mul_self]
  module

/-- Decomposition of any `2^n × 2^n` matrix into its right-handed and left-handed parts. -/
theorem matrix_eq_chiralProjR_add_chiralProjL (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    M = chiralProjR n * M + chiralProjL n * M := by
  rw [← add_mul, chiralProjR_add_chiralProjL, one_mul]

/-- The right-handed matrix part `P_R M` is a `+1`-eigenvector of `\varkappa_{2n}`. -/
theorem evenChiralOpMat_mul_chiralProjR_mul (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    evenChiralOpMat n * (chiralProjR n * M) = chiralProjR n * M := by
  rw [← mul_assoc, evenChiralOpMat_mul_chiralProjR]

/-- The left-handed matrix part `P_L M` is a `-1`-eigenvector of `\varkappa_{2n}`. -/
theorem evenChiralOpMat_mul_chiralProjL_mul (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    evenChiralOpMat n * (chiralProjL n * M) = -(chiralProjL n * M) := by
  rw [← mul_assoc, evenChiralOpMat_mul_chiralProjL, neg_mul]

/-- Decomposition of any spinor vector `ψ` into right-handed and left-handed chiral components. -/
theorem vec_eq_chiralProjR_add_chiralProjL (n : ℕ) (ψ : Fin (2 ^ n) → ℂ) :
    ψ = chiralProjR n *ᵥ ψ + chiralProjL n *ᵥ ψ := by
  rw [← Matrix.add_mulVec, chiralProjR_add_chiralProjL, Matrix.one_mulVec]

theorem evenChiralOpMat_mulVec_eq_self_iff (n : ℕ) (ψ : Fin (2 ^ n) → ℂ) :
    evenChiralOpMat n *ᵥ ψ = ψ ↔ chiralProjR n *ᵥ ψ = ψ := by
  constructor
  · intro h
    rw [chiralProjR_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h]
    module
  · intro h
    rw [← h, Matrix.mulVec_mulVec, evenChiralOpMat_mul_chiralProjR]

theorem evenChiralOpMat_mulVec_eq_neg_iff (n : ℕ) (ψ : Fin (2 ^ n) → ℂ) :
    evenChiralOpMat n *ᵥ ψ = -ψ ↔ chiralProjL n *ᵥ ψ = ψ := by
  constructor
  · intro h
    rw [chiralProjL_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h]
    module
  · intro h
    rw [← h, Matrix.mulVec_mulVec, evenChiralOpMat_mul_chiralProjL, Matrix.neg_mulVec]

theorem evenChiralOpMat_mulVec_basisSpinor_eq_self_iff (n : ℕ) (a : Fin n → Bool) :
    evenChiralOpMat n *ᵥ basisSpinor n a = basisSpinor n a ↔ Even (bitDownCount a) := by
  rw [evenChiralOpMat_mulVec_basisSpinor_eq_bitDownCount]
  have hne : basisSpinor n a ≠ 0 := fun h ↦ by
    have h0 := congrFun h (bitcodeEquiv n a)
    simp at h0
  constructor
  · intro h
    have hc : (-1 : ℂ) ^ bitDownCount a = 1 :=
      (smul_left_injective ℂ hne) (h.trans (one_smul ℂ _).symm)
    rcases Nat.even_or_odd (bitDownCount a) with hev | hodd
    · exact hev
    · rw [hodd.neg_one_pow] at hc; norm_num at hc
  · intro hev; rw [hev.neg_one_pow, one_smul]

theorem evenChiralOpMat_mulVec_basisSpinor_eq_neg_iff (n : ℕ) (a : Fin n → Bool) :
    evenChiralOpMat n *ᵥ basisSpinor n a = -basisSpinor n a ↔ Odd (bitDownCount a) := by
  rw [evenChiralOpMat_mulVec_basisSpinor_eq_bitDownCount]
  have hne : basisSpinor n a ≠ 0 := fun h ↦ by
    have h0 := congrFun h (bitcodeEquiv n a)
    simp at h0
  constructor
  · intro h
    have hc : (-1 : ℂ) ^ bitDownCount a = -1 :=
      (smul_left_injective ℂ hne) (h.trans (neg_one_smul ℂ _).symm)
    rcases Nat.even_or_odd (bitDownCount a) with hev | hodd
    · rw [hev.neg_one_pow] at hc; norm_num at hc
    · exact hodd
  · intro hodd; rw [hodd.neg_one_pow, neg_one_smul]

/-- Left action of `chiralProjR n` on a spinor outer product `χ ψ·` projects `χ`. -/
theorem chiralProjR_mul_spinorOuter {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) :
    chiralProjR n * spinorOuter E χ ψ = spinorOuter E (chiralProjR n *ᵥ χ) ψ := by
  rw [mul_spinorOuter]

/-- Left action of `chiralProjL n` on a spinor outer product `χ ψ·` projects `χ`. -/
theorem chiralProjL_mul_spinorOuter {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) :
    chiralProjL n * spinorOuter E χ ψ = spinorOuter E (chiralProjL n *ᵥ χ) ψ := by
  rw [mul_spinorOuter]

/-- Every even real Clifford element commutes with `evenChiralOpMat n` in `2n` dimensions. -/
theorem evenRealRepHom_even_commute_evenChiralOpMat (n : ℕ)
    {x : CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0)}
    (hx : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm (2 * n) 0)) :
    Commute (evenRealRepHom n x) (evenChiralOpMat n) := by
  have hanti : ∀ v : Fin (2 * n) → ℝ,
      evenChiralOpMat n * evenRealRepHom n (CliffordAlgebra.ι _ v) =
        -(evenRealRepHom n (CliffordAlgebra.ι _ v) * evenChiralOpMat n) := fun v ↦ by
    rw [evenRealRepHom_ι, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, evenChiralOpMat_mul_evenBasisVecMat, smul_neg]
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      Algebra.algebraMap_eq_smul_one]
    exact (Commute.one_left _).smul_left _
  | add x y _ _ ihx ihy => rw [map_add]; exact ihx.add_left ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [map_mul, map_mul]
    refine Commute.mul_left ?_ ih
    have hanti' : ∀ v : Fin (2 * n) → ℝ,
        evenRealRepHom n (CliffordAlgebra.ι _ v) * evenChiralOpMat n =
          -(evenChiralOpMat n * evenRealRepHom n (CliffordAlgebra.ι _ v)) := fun v ↦ by
      rw [hanti v, neg_neg]
    rw [Commute, SemiconjBy, mul_assoc, hanti' m₂, mul_neg, ← mul_assoc, hanti' m₁, neg_mul,
      neg_neg, mul_assoc]

/-- Chiral operator invariance under `Spin(2n)`: every rotor commutes with `\varkappa_{2n}`. -/
theorem evenSpinMatrixRep_commute_evenChiralOpMat (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    Commute (evenSpinMatrixRep n R) (evenChiralOpMat n) :=
  evenRealRepHom_even_commute_evenChiralOpMat n (spinGroup.mem_even R.2)

/-- Every `Spin(2n)` rotor commutes with the right-handed chiral projector `chiralProjR n`. -/
theorem evenSpinMatrixRep_commute_chiralProjR (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    Commute (evenSpinMatrixRep n R) (chiralProjR n) := by
  rw [chiralProjR_def]
  exact ((Commute.one_right _).add_right
    (evenSpinMatrixRep_commute_evenChiralOpMat n R)).smul_right _

/-- Every `Spin(2n)` rotor commutes with the left-handed chiral projector `chiralProjL n`. -/
theorem evenSpinMatrixRep_commute_chiralProjL (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    Commute (evenSpinMatrixRep n R) (chiralProjL n) := by
  rw [chiralProjL_def]
  exact ((Commute.one_right _).sub_right
    (evenSpinMatrixRep_commute_evenChiralOpMat n R)).smul_right _

/-- Chiral part `P_R M` expressed via Hodge dual `I_{2n} M` (`\label{chiral-sec}`,
L2585--2588). -/
theorem chiralProjR_mul_eq_pseudoscalar (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    chiralProjR n * M =
      (1 / 2 : ℂ) • (M + (-Complex.I) ^ n • (evenPseudoscalarMat n * M)) := by
  rw [chiralProjR_eq_pseudoscalar, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc]

/-- Left-chiral part `P_L M` expressed via Hodge dual `I_{2n} M` (`\label{chiral-sec}`,
L2585--2588). -/
theorem chiralProjL_mul_eq_pseudoscalar (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    chiralProjL n * M =
      (1 / 2 : ℂ) • (M - (-Complex.I) ^ n • (evenPseudoscalarMat n * M)) := by
  rw [chiralProjL_eq_pseudoscalar, smul_mul_assoc, sub_mul, one_mul, smul_mul_assoc]

/-- In even dimensions `2n`, `Spin(2n)` preserves right-handed spinors. -/
theorem evenChiralOpMat_mulVec_rotor_eq_self (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) {ψ : Fin (2 ^ n) → ℂ}
    (hψ : evenChiralOpMat n *ᵥ ψ = ψ) :
    evenChiralOpMat n *ᵥ (evenSpinMatrixRep n R *ᵥ ψ) = evenSpinMatrixRep n R *ᵥ ψ := by
  rw [Matrix.mulVec_mulVec, ← (evenSpinMatrixRep_commute_evenChiralOpMat n R).eq,
    ← Matrix.mulVec_mulVec, hψ]

/-- In even dimensions `2n`, `Spin(2n)` preserves left-handed spinors. -/
theorem evenChiralOpMat_mulVec_rotor_eq_neg (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) {ψ : Fin (2 ^ n) → ℂ}
    (hψ : evenChiralOpMat n *ᵥ ψ = -ψ) :
    evenChiralOpMat n *ᵥ (evenSpinMatrixRep n R *ᵥ ψ) = -(evenSpinMatrixRep n R *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec, ← (evenSpinMatrixRep_commute_evenChiralOpMat n R).eq,
    ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_neg]

/-- Odd-`N` version 1 non-invariance: for `n ≥ 1`, rotating the all-up
right-handed spinor by `oddExtraSpinRotation n 0 (π / 2)` gives a spinor that is neither
right-handed nor left-handed, and `oddSpinMatrixRep` does not commute with `evenChiralOpMat n`. -/
theorem oddSpinMatrixRep_oddExtraSpinRotation_not_preserve_chiralR {n : ℕ} (hn : 1 ≤ n) :
    let a : Fin (2 * n) := ⟨0, by omega⟩
    let R := oddExtraSpinRotation n a (Real.pi / 2)
    let ψ := basisSpinor n (fun _ ↦ true)
    evenChiralOpMat n *ᵥ ψ = ψ ∧
    evenChiralOpMat n *ᵥ (oddSpinMatrixRep n R *ᵥ ψ) ≠ oddSpinMatrixRep n R *ᵥ ψ ∧
    evenChiralOpMat n *ᵥ (oddSpinMatrixRep n R *ᵥ ψ) ≠ -(oddSpinMatrixRep n R *ᵥ ψ) ∧
    ¬ Commute (oddSpinMatrixRep n R) (evenChiralOpMat n) := by
  intro a R ψ
  have hψ : evenChiralOpMat n *ᵥ ψ = ψ := evenChiralOpMat_mulVec_basisSpinor_allTrue n
  have hR : oddSpinMatrixRep n R *ᵥ ψ =
      (Real.cos (Real.pi / 4) : ℂ) • ψ -
        (Real.sin (Real.pi / 4) : ℂ) • (evenBasisVecMat n a *ᵥ ψ) := by
    rw [show R = oddExtraSpinRotation n a (Real.pi / 2) from rfl,
      oddSpinMatrixRep_oddExtraSpinRotation, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hψ,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring]
  have hKR : evenChiralOpMat n *ᵥ (oddSpinMatrixRep n R *ᵥ ψ) =
      (Real.cos (Real.pi / 4) : ℂ) • ψ +
        (Real.sin (Real.pi / 4) : ℂ) • (evenBasisVecMat n a *ᵥ ψ) := by
    rw [hR, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hψ,
      Matrix.mulVec_mulVec, evenChiralOpMat_mul_evenBasisVecMat, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, hψ, smul_neg, sub_neg_eq_add]
  have hneψ : ψ ≠ 0 := fun h ↦ by
    have h0 := congrFun h (bitcodeEquiv n (fun _ ↦ true))
    simp [ψ] at h0
  have hneaψ : evenBasisVecMat n a *ᵥ ψ ≠ 0 := fun h ↦ by
    have h1 := congrArg (evenBasisVecMat n a *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, evenBasisVecMat_mul_self, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hneψ h1
  have hsin : (Real.sin (Real.pi / 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos])).ne'
  have hcos : (Real.cos (Real.pi / 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hnotR : evenChiralOpMat n *ᵥ (oddSpinMatrixRep n R *ᵥ ψ) ≠ oddSpinMatrixRep n R *ᵥ ψ := by
    intro h
    rw [hKR, hR] at h
    have hzero : (2 * (Real.sin (Real.pi / 4) : ℂ)) • (evenBasisVecMat n a *ᵥ ψ) = 0 := by
      have hdiff := congrArg (· - ((Real.cos (Real.pi / 4) : ℂ) • ψ -
        (Real.sin (Real.pi / 4) : ℂ) • (evenBasisVecMat n a *ᵥ ψ))) h
      rw [sub_self] at hdiff
      convert hdiff using 1
      module
    rcases smul_eq_zero.mp hzero with hc | hv
    · exact hsin ((mul_eq_zero.mp hc).resolve_left two_ne_zero)
    · exact hneaψ hv
  have hnotL : evenChiralOpMat n *ᵥ (oddSpinMatrixRep n R *ᵥ ψ) ≠ -(oddSpinMatrixRep n R *ᵥ ψ) := by
    intro h
    rw [hKR, hR] at h
    have hzero : (2 * (Real.cos (Real.pi / 4) : ℂ)) • ψ = 0 := by
      have hsum := congrArg (· + ((Real.cos (Real.pi / 4) : ℂ) • ψ -
        (Real.sin (Real.pi / 4) : ℂ) • (evenBasisVecMat n a *ᵥ ψ))) h
      rw [neg_add_cancel] at hsum
      convert hsum using 1
      module
    rcases smul_eq_zero.mp hzero with hc | hv
    · exact hcos ((mul_eq_zero.mp hc).resolve_left two_ne_zero)
    · exact hneψ hv
  refine ⟨hψ, hnotR, hnotL, fun hcomm ↦ hnotR ?_⟩
  rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hψ]

/-- Odd-`N` version 2 invariance: embedded `Spin(2n + 1)` rotors in
`Spin(2n + 2)` commute with `\varkappa_{2(n+1)}` and its chiral projections `P_R`, `P_L`. -/
theorem evenSpinMatrixRep_skipAxisSpinHom_commute_evenChiralOpMat (n : ℕ)
    (skip : Fin (2 * (n + 1))) (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    Commute (evenSpinMatrixRep (n + 1) (skipAxisSpinHom (2 * n + 1) skip R))
      (evenChiralOpMat (n + 1)) :=
  evenSpinMatrixRep_commute_evenChiralOpMat (n + 1) _

/-- Under `scalarEmbedSkipOddSpin n`, embedded `Spin(2n + 1)` rotors commute with `chiralProjR`. -/
theorem evenSpinMatrixRep_scalarEmbedSkipOddSpin_commute_chiralProjR (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    Commute (evenSpinMatrixRep (n + 1) (scalarEmbedSkipOddSpin n R)) (chiralProjR (n + 1)) :=
  evenSpinMatrixRep_commute_chiralProjR (n + 1) _

/-- Under `scalarEmbedSkipEvenSpin n`, embedded `Spin(2n + 1)` rotors commute with `chiralProjR`.
-/
theorem evenSpinMatrixRep_scalarEmbedSkipEvenSpin_commute_chiralProjR (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    Commute (evenSpinMatrixRep (n + 1) (scalarEmbedSkipEvenSpin n R)) (chiralProjR (n + 1)) :=
  evenSpinMatrixRep_commute_chiralProjR (n + 1) _

/-- Second form of `\label{pspinormetriccommutepp}` in odd dimensions:
`\bgamma_A^\top \varepsilon_{2n+1} = ((-1)^n)^p (-1)^{[p/2]} \varepsilon_{2n+1} \bgamma_A`. -/
theorem oddMultivectorMat_transpose_mul_oddSpinorMetric' (n : ℕ)
    (s : Finset (Fin (2 * n + 1))) :
    (oddMultivectorMat n s)ᵀ * oddSpinorMetric n =
      (((-1 : ℂ) ^ n) ^ s.card * (-1 : ℂ) ^ (s.card / 2)) •
        (oddSpinorMetric n * oddMultivectorMat n s) := by
  rw [oddMultivectorMat_transpose_mul_oddSpinorMetric, oddMultivectorRevMat_eq, mul_smul_comm,
    smul_smul]

/-- Second form of `\label{pspinormetriccommutepp}` for `\varepsilon_{\mathrm{alt}, 2n}` in odd
dimensions `2n + 1`. -/
theorem oddMultivectorMat_transpose_mul_evenAltSpinorMetric' (n : ℕ)
    (s : Finset (Fin (2 * n + 1))) :
    (oddMultivectorMat n s)ᵀ * evenAltSpinorMetric n =
      (((-1 : ℂ) ^ n) ^ s.card * (-1 : ℂ) ^ (s.card / 2)) •
        (evenAltSpinorMetric n * oddMultivectorMat n s) := by
  have halt : evenAltSpinorMetric n = (-1 : ℂ) ^ n • oddSpinorMetric n := by
    rw [oddSpinorMetric_eq_sign_evenAltSpinorMetric, smul_smul, ← mul_pow]; simp
  rw [halt, mul_smul_comm, oddMultivectorMat_transpose_mul_oddSpinorMetric', smul_mul_assoc,
    smul_smul, smul_smul, mul_comm ((-1 : ℂ) ^ n)]

/-- Under `skipAxisSpinHom (2 * n + 1) skip`, every embedded `Spin(2n + 1)` rotor commutes in the
`Spin(2n + 2)` matrix representation with the scalar basis matrix `evenBasisVecMat (n + 1) skip`. -/
theorem evenSpinMatrixRep_skipAxisSpinHom_commute_basisVec (n : ℕ)
    (skip : Fin (2 * (n + 1))) (R : spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0)) :
    Commute (evenSpinMatrixRep (n + 1) (skipAxisSpinHom (2 * n + 1) skip R))
      (evenBasisVecMat (n + 1) skip) := by
  have heq : (skipAxisSpinHom (2 * n + 1) skip R :
        CliffordAlgebra (TauCeti.realCliffordForm (2 * (n + 1)) 0)) *
      CliffordAlgebra.ι _ (Pi.single skip 1) =
      CliffordAlgebra.ι _ (Pi.single skip 1) *
        (skipAxisSpinHom (2 * n + 1) skip R :
          CliffordAlgebra (TauCeti.realCliffordForm (2 * (n + 1)) 0)) := by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    have hact := CliffordAlgebra.ι_spinVectorAction_apply_mul
      (TauCeti.realCliffordForm (2 * n + 1 + 1) 0)
      (skipAxisSpinHom (2 * n + 1) skip R) (Pi.single skip 1)
    rw [spinVectorAction_skipAxisSpinHom_self (2 * n + 1) skip R] at hact
    exact hact.symm
  have hmap := congrArg (evenRealRepHom (n + 1)) heq
  rw [map_mul, map_mul] at hmap
  have hskip : evenRealRepHom (n + 1)
      (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n + 1 + 1) 0) (Pi.single skip 1)) =
      evenBasisVecMat (n + 1) skip := evenRealRepHom_ι_single (n + 1) skip
  rw [hskip] at hmap
  exact hmap

end Papers.arxiv_2212_11998
