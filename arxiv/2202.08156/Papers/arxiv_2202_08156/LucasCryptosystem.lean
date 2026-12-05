module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Hrishikesh Mahato, Munesh
   Kumari, "A novel public key cryptography based on generalized Lucas matrices",
   arXiv:2202.08156 (v1), https://arxiv.org/abs/2202.08156, DOI:
   https://doi.org/10.22049/CCO.2024.28022.1419. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2202_08156.ElGamalAffineHill
public import Papers.arxiv_2202_08156.GenLucasMatrix

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Lucas Public-Key Cryptosystem and Worked Examples

This module formalizes Section 4 of Kalika Prasad, Hrishikesh Mahato, and Munesh Kumari,
*A novel public key cryptography based on generalized Lucas matrices*
(`5thLucasCryptography.tex`, `arXiv:2202.08156v1`), combining
ElGamal key agreement with generalized Lucas matrices $L_\lambda^{(s)}$ in the Affine-Hill cipher,
establishing end-to-end encryption–decryption correctness, verifying Table 1 and the `NOBLE2022`
worked example over $\mathbb{F}_{37}$, and recording compiled-source boundary witnesses for
Algorithm 4.1.

## Main declarations

- **Cryptosystem key matrix, shift vector, and block maps**:
  `Papers.arxiv_2202_08156.lucasKeyMatrix`,
  `Papers.arxiv_2202_08156.lucasKeyMatrix_def`,
  `Papers.arxiv_2202_08156.lucasKeyMatrix_apply`,
  `Papers.arxiv_2202_08156.lucasKeyMatrix_eq_genLucasMatrixR`,
  `Papers.arxiv_2202_08156.lucasShiftVector`,
  `Papers.arxiv_2202_08156.lucasShiftVector_def`,
  `Papers.arxiv_2202_08156.lucasShiftVector_apply`,
  `Papers.arxiv_2202_08156.lucasDecryptionMatrix`,
  `Papers.arxiv_2202_08156.lucasDecryptionMatrix_def`,
  `Papers.arxiv_2202_08156.lucasDecryptionMatrix_apply`,
  `Papers.arxiv_2202_08156.lucasDecryptionMatrix_eq_genLucasMatrixR`,
  `Papers.arxiv_2202_08156.lucasEncryptBlock`,
  `Papers.arxiv_2202_08156.lucasEncryptBlock_def`,
  `Papers.arxiv_2202_08156.lucasEncryptBlock_apply`,
  `Papers.arxiv_2202_08156.lucasDecryptBlock`,
  `Papers.arxiv_2202_08156.lucasDecryptBlock_def`,
  `Papers.arxiv_2202_08156.lucasDecryptBlock_apply`,
  `Papers.arxiv_2202_08156.lucasDecryptBlockWithKeyStar`,
  `Papers.arxiv_2202_08156.lucasDecryptBlockWithKeyStar_def`,
  `Papers.arxiv_2202_08156.lucasDecryptBlockWithKeyStar_apply`.
- **Invertibility, block roundtrip, and end-to-end session correctness**:
  `Papers.arxiv_2202_08156.isUnit_matMod_init_sq_of_not_dvd`,
  `Papers.arxiv_2202_08156.lucasKeyMatrix_mul_lucasDecryptionMatrix`,
  `Papers.arxiv_2202_08156.lucasDecryptionMatrix_mul_lucasKeyMatrix`,
  `Papers.arxiv_2202_08156.lucasDecryptionMatrix_eq_inv`,
  `Papers.arxiv_2202_08156.lucasDecryptBlockWithKeyStar_eq`,
  `Papers.arxiv_2202_08156.lucasDecryptBlock_lucasEncryptBlock`,
  `Papers.arxiv_2202_08156.lucasEncryptBlock_lucasDecryptBlock`,
  `Papers.arxiv_2202_08156.lucasCryptosystem_correct`,
  `Papers.arxiv_2202_08156.exists_valid_lucasCryptosystem_session`.
- **Worked examples and Table 1**:
  `Papers.arxiv_2202_08156.table_one_genLucas_three`,
  `Papers.arxiv_2202_08156.example_two_key_and_shift`,
  `Papers.arxiv_2202_08156.example_two_H_and_decryptionMatrix`,
  `Papers.arxiv_2202_08156.example_two_NOBLE2022_roundtrip`.
- **Compiled-source discrepancy witnesses**:
  `Papers.arxiv_2202_08156.erratum_algorithm_singular_modulus_eleven`,
  `Papers.arxiv_2202_08156.erratum_algorithm_order_one_thirtyseven`.

## Source correspondence

- `5thLucasCryptography.tex` (`arXiv:2202.08156v1`, Section 4):
  - Section 4.1: `lucasKeyMatrix`, `lucasShiftVector`,
    `lucasDecryptionMatrix`, `lucasEncryptBlock`, `lucasDecryptBlock`,
    `lucasDecryptBlockWithKeyStar`, `isUnit_matMod_init_sq_of_not_dvd`,
    `lucasKeyMatrix_mul_lucasDecryptionMatrix`, `lucasDecryptionMatrix_mul_lucasKeyMatrix`,
    `lucasDecryptionMatrix_eq_inv`, `lucasDecryptBlockWithKeyStar_eq`,
    `lucasDecryptBlock_lucasEncryptBlock`, `lucasEncryptBlock_lucasDecryptBlock`,
    `lucasCryptosystem_correct`, `exists_valid_lucasCryptosystem_session`.
  - Section 4.2 (, Table 1 , Encryption–Decryption example):
    `table_one_genLucas_three`, `example_two_key_and_shift`, `example_two_H_and_decryptionMatrix`,
    `example_two_NOBLE2022_roundtrip`.

## Formalization Notes

- **Invertibility condition on $H = (L_\lambda^{(0)})^2 \pmod p$ (,
  `arXiv:2202.08156v1`, Section 4.1)**: Algorithm 4.1 forms $K^* = L_\lambda^{(-s)} H^{-1} \pmod p$
  without requiring $p \nmid \det(L_\lambda^{(0)})$. When $p = 11$, $\alpha = 2$, $D = 7$, and
  $e = 4$, all explicit ElGamal hypotheses hold and $\lambda = 3 \ge 2$, yet
  $\det(L_3^{(0)}) = 44 \equiv 0 \pmod{11}$, so $H \pmod{11}$ is singular and encryption is not
  injective (`erratum_algorithm_singular_modulus_eleven`).
- **Order bound $\lambda \ge 2$ (, `arXiv:2202.08156v1`, Section 4.1)**:
  Algorithm 4.1 only assumes $1 < D < \phi(p)$ and $1 < e < \phi(p)$ without requiring
  $\lambda \equiv E_2^e \pmod p$ to satisfy $\lambda \ge 2$. When $p = 37$, $\alpha = 17$,
  $D = 10$, and $e = 18$, all explicit ElGamal bounds hold, yet
  $\lambda \equiv 28^{18} \equiv 1 \pmod{37}$, falling outside the $k \ge 2$ domain of
  generalized Lucas matrices (`erratum_algorithm_order_one_thirtyseven`).
-/

@[expose] public section

namespace Papers.arxiv_2202_08156

/-! ### 1. Generalized Lucas ElGamal-Affine-Hill Definitions -/

/-- Encryption key matrix $K = L_\lambda^{(s)} \pmod p$ of order $\lambda$ over `ZMod p`. -/
def lucasKeyMatrix (p lam : ℕ) (s : ℤ) : Matrix (Fin lam) (Fin lam) (ZMod p) :=
  matMod (genLucasMatrix lam s) p

/-- Definitional unfolding of `lucasKeyMatrix`. -/
theorem lucasKeyMatrix_def (p lam : ℕ) (s : ℤ) :
    lucasKeyMatrix p lam s = matMod (genLucasMatrix lam s) p :=
  rfl

/-- Entry evaluation of `lucasKeyMatrix`. -/
@[simp, grind =]
theorem lucasKeyMatrix_apply (p lam : ℕ) (s : ℤ) (i j : Fin lam) :
    lucasKeyMatrix p lam s i j = (genLucasMatrix lam s i j : ZMod p) :=
  rfl

/-- `lucasKeyMatrix p lam s` coincides with `genLucasMatrixR (ZMod p) lam s`. -/
theorem lucasKeyMatrix_eq_genLucasMatrixR (p lam : ℕ) (s : ℤ) :
    lucasKeyMatrix p lam s = genLucasMatrixR (ZMod p) lam s := by
  ext i j
  rw [lucasKeyMatrix_apply, genLucasMatrixR_apply]

/-- Shift vector $B = [l_{\lambda,\lambda}, l_{\lambda,\lambda+1}, \dots, l_{\lambda,2\lambda-1}]$
reduced modulo `p` in `Fin lam → ZMod p`. -/
def lucasShiftVector (p lam : ℕ) : Fin lam → ZMod p :=
  fun i : Fin lam ↦ (genLucas lam ((lam : ℤ) + (i : ℤ)) : ZMod p)

/-- Definitional unfolding of `lucasShiftVector`. -/
theorem lucasShiftVector_def (p lam : ℕ) :
    lucasShiftVector p lam = fun i : Fin lam ↦ (genLucas lam ((lam : ℤ) + (i : ℤ)) : ZMod p) :=
  rfl

/-- Coordinate evaluation of `lucasShiftVector`. -/
@[simp, grind =]
theorem lucasShiftVector_apply (p lam : ℕ) (i : Fin lam) :
    lucasShiftVector p lam i = (genLucas lam ((lam : ℤ) + (i : ℤ)) : ZMod p) :=
  rfl

/-- Decryption key matrix $K^* = L_\lambda^{(-s)} \bigl((L_\lambda^{(0)})^2\bigr)^{-1} \pmod p$
over `ZMod p`. -/
noncomputable def lucasDecryptionMatrix (p lam : ℕ) (s : ℤ) :
    Matrix (Fin lam) (Fin lam) (ZMod p) :=
  matMod (genLucasMatrix lam (-s)) p * (matMod (genLucasMatrix lam 0) p ^ 2)⁻¹

/-- Definitional unfolding of `lucasDecryptionMatrix`. -/
theorem lucasDecryptionMatrix_def (p lam : ℕ) (s : ℤ) :
    lucasDecryptionMatrix p lam s =
      matMod (genLucasMatrix lam (-s)) p * (matMod (genLucasMatrix lam 0) p ^ 2)⁻¹ :=
  rfl

/-- Entry evaluation of `lucasDecryptionMatrix`. -/
@[simp, grind =]
theorem lucasDecryptionMatrix_apply (p lam : ℕ) (s : ℤ) (i j : Fin lam) :
    lucasDecryptionMatrix p lam s i j =
      ∑ k : Fin lam,
        (genLucasMatrix lam (-s) i k : ZMod p) *
          ((matMod (genLucasMatrix lam 0) p ^ 2)⁻¹ k j) := by
  rw [lucasDecryptionMatrix_def, Matrix.mul_apply]
  simp only [matMod_apply]

/-- `lucasDecryptionMatrix p lam s` expressed in terms of `genLucasMatrixR (ZMod p)`. -/
theorem lucasDecryptionMatrix_eq_genLucasMatrixR (p lam : ℕ) (s : ℤ) :
    lucasDecryptionMatrix p lam s =
      genLucasMatrixR (ZMod p) lam (-s) * (genLucasMatrixR (ZMod p) lam 0 ^ 2)⁻¹ := by
  rw [lucasDecryptionMatrix_def]
  have hneg : matMod (genLucasMatrix lam (-s)) p = genLucasMatrixR (ZMod p) lam (-s) := by
    ext i j
    rw [matMod_apply, genLucasMatrixR_apply]
  have hzero : matMod (genLucasMatrix lam 0) p = genLucasMatrixR (ZMod p) lam 0 := by
    ext i j
    rw [matMod_apply, genLucasMatrixR_apply]
  rw [hneg, hzero]

/-- Block encryption $c = (m K + B) \pmod p$ using `lucasKeyMatrix` and `lucasShiftVector`. -/
def lucasEncryptBlock (p lam : ℕ) (s : ℤ) (msg : Fin lam → ZMod p) : Fin lam → ZMod p :=
  affineHillEncrypt (lucasKeyMatrix p lam s) (lucasShiftVector p lam) msg

/-- Definitional unfolding of `lucasEncryptBlock`. -/
theorem lucasEncryptBlock_def (p lam : ℕ) (s : ℤ) (msg : Fin lam → ZMod p) :
    lucasEncryptBlock p lam s msg =
      affineHillEncrypt (lucasKeyMatrix p lam s) (lucasShiftVector p lam) msg :=
  rfl

/-- Coordinate evaluation of `lucasEncryptBlock`. -/
@[simp, grind =]
theorem lucasEncryptBlock_apply (p lam : ℕ) (s : ℤ)
    (msg : Fin lam → ZMod p) (i : Fin lam) :
    lucasEncryptBlock p lam s msg i =
      ∑ j : Fin lam, msg j * lucasKeyMatrix p lam s j i + lucasShiftVector p lam i := by
  rw [lucasEncryptBlock_def, affineHillEncrypt_apply]

/-- Block decryption via `affineHillDecrypt` using `(lucasKeyMatrix p lam s)⁻¹`. -/
noncomputable def lucasDecryptBlock (p lam : ℕ) (s : ℤ)
    (cipher : Fin lam → ZMod p) : Fin lam → ZMod p :=
  affineHillDecrypt (lucasKeyMatrix p lam s) (lucasShiftVector p lam) cipher

/-- Definitional unfolding of `lucasDecryptBlock`. -/
theorem lucasDecryptBlock_def (p lam : ℕ) (s : ℤ) (cipher : Fin lam → ZMod p) :
    lucasDecryptBlock p lam s cipher =
      affineHillDecrypt (lucasKeyMatrix p lam s) (lucasShiftVector p lam) cipher :=
  rfl

/-- Coordinate evaluation of `lucasDecryptBlock`. -/
@[simp, grind =]
theorem lucasDecryptBlock_apply (p lam : ℕ) (s : ℤ)
    (cipher : Fin lam → ZMod p) (i : Fin lam) :
    lucasDecryptBlock p lam s cipher i =
      ∑ j : Fin lam,
        (cipher j - lucasShiftVector p lam j) * (lucasKeyMatrix p lam s)⁻¹ j i := by
  rw [lucasDecryptBlock_def, affineHillDecrypt_apply]

/-- Receiver block decryption $m = (c - B) K^* \pmod p$ using `lucasDecryptionMatrix`. -/
noncomputable def lucasDecryptBlockWithKeyStar (p lam : ℕ) (s : ℤ)
    (cipher : Fin lam → ZMod p) : Fin lam → ZMod p :=
  Matrix.vecMul (cipher - lucasShiftVector p lam) (lucasDecryptionMatrix p lam s)

/-- Definitional unfolding of `lucasDecryptBlockWithKeyStar`. -/
theorem lucasDecryptBlockWithKeyStar_def (p lam : ℕ) (s : ℤ)
    (cipher : Fin lam → ZMod p) :
    lucasDecryptBlockWithKeyStar p lam s cipher =
      Matrix.vecMul (cipher - lucasShiftVector p lam) (lucasDecryptionMatrix p lam s) :=
  rfl

/-- Coordinate evaluation of `lucasDecryptBlockWithKeyStar`. -/
@[simp, grind =]
theorem lucasDecryptBlockWithKeyStar_apply (p lam : ℕ) (s : ℤ)
    (cipher : Fin lam → ZMod p) (i : Fin lam) :
    lucasDecryptBlockWithKeyStar p lam s cipher i =
      ∑ j : Fin lam,
        (cipher j - lucasShiftVector p lam j) * lucasDecryptionMatrix p lam s j i :=
  rfl

/-! ### 2. Invertibility and Cryptosystem Correctness -/

/-- When `p` is prime and `¬ (p : ℤ) ∣ (genLucasMatrix lam 0).det`, the squared initial matrix
`(L_\lambda^{(0)})^2 \pmod p` is a unit in `Matrix (Fin lam) (Fin lam) (ZMod p)`. -/
theorem isUnit_matMod_init_sq_of_not_dvd {p lam : ℕ} [Fact p.Prime]
    (hndvd : ¬ (p : ℤ) ∣ (genLucasMatrix lam 0).det) :
    IsUnit (matMod (genLucasMatrix lam 0) p ^ 2) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_pow, det_matMod]
  refine IsUnit.pow 2 (isUnit_iff_ne_zero.mpr ?_)
  intro hzero
  exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero)

private theorem isUnit_genLucasMatrixR_init_sq {p lam : ℕ}
    (hH : IsUnit (matMod (genLucasMatrix lam 0) p ^ 2)) :
    IsUnit (genLucasMatrixR (ZMod p) lam 0 ^ 2) := by
  have h0 : matMod (genLucasMatrix lam 0) p = genLucasMatrixR (ZMod p) lam 0 := by
    ext i j
    rw [matMod_apply, genLucasMatrixR_apply]
  rwa [← h0]

/-- Right-inverse identity $K K^* = I_\lambda$ over `ZMod p` when `2 ≤ lam` and
`(L_\lambda^{(0)})^2 \pmod p` is a unit. -/
theorem lucasKeyMatrix_mul_lucasDecryptionMatrix {p lam : ℕ} (s : ℤ) (hlam : 2 ≤ lam)
    (hH : IsUnit (matMod (genLucasMatrix lam 0) p ^ 2)) :
    lucasKeyMatrix p lam s * lucasDecryptionMatrix p lam s = 1 := by
  rw [lucasKeyMatrix_eq_genLucasMatrixR, lucasDecryptionMatrix_eq_genLucasMatrixR]
  exact genLucasMatrixR_mul_inv hlam (isUnit_genLucasMatrixR_init_sq hH) s

/-- Left-inverse identity $K^* K = I_\lambda$ over `ZMod p` when `2 ≤ lam` and
`(L_\lambda^{(0)})^2 \pmod p` is a unit. -/
theorem lucasDecryptionMatrix_mul_lucasKeyMatrix {p lam : ℕ} (s : ℤ) (hlam : 2 ≤ lam)
    (hH : IsUnit (matMod (genLucasMatrix lam 0) p ^ 2)) :
    lucasDecryptionMatrix p lam s * lucasKeyMatrix p lam s = 1 := by
  rw [lucasKeyMatrix_eq_genLucasMatrixR, lucasDecryptionMatrix_eq_genLucasMatrixR]
  exact inv_mul_genLucasMatrixR hlam (isUnit_genLucasMatrixR_init_sq hH) s

/-- Explicit matrix inverse identification $K^{-1} = K^*$ over `ZMod p`. -/
theorem lucasDecryptionMatrix_eq_inv {p lam : ℕ} (s : ℤ) (hlam : 2 ≤ lam)
    (hH : IsUnit (matMod (genLucasMatrix lam 0) p ^ 2)) :
    (lucasKeyMatrix p lam s)⁻¹ = lucasDecryptionMatrix p lam s :=
  Matrix.inv_eq_right_inv (lucasKeyMatrix_mul_lucasDecryptionMatrix s hlam hH)

/-- Receiver decryption via `lucasDecryptionMatrix` agrees with `lucasDecryptBlock`. -/
theorem lucasDecryptBlockWithKeyStar_eq {p lam : ℕ} (s : ℤ) (hlam : 2 ≤ lam)
    (hH : IsUnit (matMod (genLucasMatrix lam 0) p ^ 2)) (cipher : Fin lam → ZMod p) :
    lucasDecryptBlockWithKeyStar p lam s cipher = lucasDecryptBlock p lam s cipher := by
  rw [lucasDecryptBlockWithKeyStar_def, lucasDecryptBlock_def, affineHillDecrypt_def,
    lucasDecryptionMatrix_eq_inv s hlam hH]

private theorem isUnit_det_lucasKeyMatrix {p lam : ℕ} (s : ℤ) (hlam : 2 ≤ lam)
    (hH : IsUnit (matMod (genLucasMatrix lam 0) p ^ 2)) :
    IsUnit (lucasKeyMatrix p lam s).det := by
  have hmul : (lucasKeyMatrix p lam s).det * (lucasDecryptionMatrix p lam s).det = 1 := by
    rw [← Matrix.det_mul, lucasKeyMatrix_mul_lucasDecryptionMatrix s hlam hH, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hmul

/-- Block decryption recovers any plaintext block `msg` after encryption when `2 ≤ lam` and
`(L_\lambda^{(0)})^2 \pmod p` is a unit. -/
theorem lucasDecryptBlock_lucasEncryptBlock {p lam : ℕ} (s : ℤ) (hlam : 2 ≤ lam)
    (hH : IsUnit (matMod (genLucasMatrix lam 0) p ^ 2)) (msg : Fin lam → ZMod p) :
    lucasDecryptBlockWithKeyStar p lam s (lucasEncryptBlock p lam s msg) = msg := by
  rw [lucasDecryptBlockWithKeyStar_eq s hlam hH, lucasDecryptBlock_def, lucasEncryptBlock_def]
  exact affineHillDecrypt_affineHillEncrypt (isUnit_det_lucasKeyMatrix s hlam hH)
    (lucasShiftVector p lam) msg

/-- Block encryption recovers any ciphertext block `cipher` after decryption when `2 ≤ lam` and
`(L_\lambda^{(0)})^2 \pmod p` is a unit. -/
theorem lucasEncryptBlock_lucasDecryptBlock {p lam : ℕ} (s : ℤ) (hlam : 2 ≤ lam)
    (hH : IsUnit (matMod (genLucasMatrix lam 0) p ^ 2)) (cipher : Fin lam → ZMod p) :
    lucasEncryptBlock p lam s (lucasDecryptBlockWithKeyStar p lam s cipher) = cipher := by
  rw [lucasDecryptBlockWithKeyStar_eq s hlam hH, lucasEncryptBlock_def, lucasDecryptBlock_def]
  exact affineHillEncrypt_affineHillDecrypt (isUnit_det_lucasKeyMatrix s hlam hH)
    (lucasShiftVector p lam) cipher

private theorem reindex_lucasDecryptionMatrix {p m n : ℕ} (h : m = n) (s : ℤ) :
    Matrix.reindex (finCongr h) (finCongr h) (lucasDecryptionMatrix p m s) =
      lucasDecryptionMatrix p n s := by
  subst h
  simp

private theorem cast_lucasDecryptBlockWithKeyStar {p m n : ℕ} (h : m = n) (s : ℤ)
    (cipher : Fin n → ZMod p) :
    (lucasDecryptBlockWithKeyStar p m s (cipher ∘ Fin.cast h)) ∘ Fin.cast h.symm =
      lucasDecryptBlockWithKeyStar p n s cipher := by
  subst h
  rfl

/-- End-to-end correctness of the generalized Lucas public-key cryptosystem: for prime `p`,
base `α : ZMod p`, receiver private exponent `d`, and sender ephemeral exponent `e`, if the shared
secret `lamAlice = (α ^ d) ^ e` satisfies `2 ≤ lamAlice.val` and
`¬ (p : ℤ) ∣ (genLucasMatrix lamAlice.val 0).det`, then Bob recovers `lamBob = lamAlice`,
`K * K^* = 1`, and decryption recovers every single plaintext block and block sequence. -/
theorem lucasCryptosystem_correct (p : ℕ) [Fact p.Prime] (α : ZMod p) (d e : ℕ)
    (hlam : 2 ≤ (elgamalSenderSecret (mkElGamalPublicKey p α d) e).val)
    (hndvd : ¬ (p : ℤ) ∣
      (genLucasMatrix (elgamalSenderSecret (mkElGamalPublicKey p α d) e).val 0).det) :
    let pk := mkElGamalPublicKey p α d
    let s := elgamalSignature pk e
    let lamAlice := elgamalSenderSecret pk e
    let lamBob := elgamalReceiverSecret s d
    let hval : lamBob.val = lamAlice.val := congrArg ZMod.val (elgamal_key_recovery p α d e)
    lamBob = lamAlice ∧
      lucasKeyMatrix p lamAlice.val (s.val : ℤ) *
          Matrix.reindex (finCongr hval) (finCongr hval)
            (lucasDecryptionMatrix p lamBob.val (s.val : ℤ)) = 1 ∧
        (∀ msg : Fin lamAlice.val → ZMod p,
          (lucasDecryptBlockWithKeyStar p lamBob.val (s.val : ℤ)
            (lucasEncryptBlock p lamAlice.val (s.val : ℤ) msg ∘ Fin.cast hval)) ∘
              Fin.cast hval.symm = msg) ∧
        (∀ (r : ℕ) (P : Fin r → Fin lamAlice.val → ZMod p) (i : Fin r),
          (lucasDecryptBlockWithKeyStar p lamBob.val (s.val : ℤ)
            (lucasEncryptBlock p lamAlice.val (s.val : ℤ) (P i) ∘ Fin.cast hval)) ∘
              Fin.cast hval.symm = P i) := by
  intro pk s lamAlice lamBob hval
  have hrec : lamBob = lamAlice := elgamal_key_recovery p α d e
  have hH : IsUnit (matMod (genLucasMatrix lamAlice.val 0) p ^ 2) :=
    isUnit_matMod_init_sq_of_not_dvd hndvd
  have hmul :
      lucasKeyMatrix p lamAlice.val (s.val : ℤ) *
        Matrix.reindex (finCongr hval) (finCongr hval)
          (lucasDecryptionMatrix p lamBob.val (s.val : ℤ)) = 1 := by
    rw [reindex_lucasDecryptionMatrix hval (s.val : ℤ)]
    exact lucasKeyMatrix_mul_lucasDecryptionMatrix (s.val : ℤ) hlam hH
  have hblock :
      ∀ msg : Fin lamAlice.val → ZMod p,
        (lucasDecryptBlockWithKeyStar p lamBob.val (s.val : ℤ)
          (lucasEncryptBlock p lamAlice.val (s.val : ℤ) msg ∘ Fin.cast hval)) ∘
            Fin.cast hval.symm = msg := by
    intro msg
    rw [cast_lucasDecryptBlockWithKeyStar hval (s.val : ℤ)]
    exact lucasDecryptBlock_lucasEncryptBlock (s.val : ℤ) hlam hH msg
  exact ⟨hrec, hmul, hblock, fun _ P i ↦ hblock (P i)⟩

/-- Joint intended-domain satisfiability witness for all hypotheses of `lucasCryptosystem_correct`
and the ElGamal setup, instantiated at `p = 37`, `α = 17`, `d = 10`, `e = 23`. -/
theorem exists_valid_lucasCryptosystem_session :
    ∃ p α d e : ℕ,
      Nat.Prime p ∧ Odd p ∧
        IsPrimitiveRoot (α : ZMod p) (Nat.totient p) ∧
        1 < d ∧ d < Nat.totient p ∧
        1 < e ∧ e < Nat.totient p ∧
        2 ≤ (elgamalSenderSecret (mkElGamalPublicKey p (α : ZMod p) d) e).val ∧
        ¬ (p : ℤ) ∣
          (genLucasMatrix
            (elgamalSenderSecret (mkElGamalPublicKey p (α : ZMod p) d) e).val 0).det := by
  refine ⟨37, 17, 10, 23, by decide, by decide, isPrimitiveRoot_17_zmod_37,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hval :
      (elgamalSenderSecret (mkElGamalPublicKey 37 ((17 : ℕ) : ZMod 37) 10) 23).val = 3 := by
    decide
  rw [hval, det_genLucasMatrix_three_zero]
  decide

/-! ### 3. Worked Examples and Table 1 -/

private def lucasThreeStep : ℕ → ℤ × ℤ × ℤ
  | 0 => (3, 1, 3)
  | n + 1 =>
    let (a, b, c) := lucasThreeStep n
    (b, c, a + b + c)

private theorem lucasThreeStep_eq (n : ℕ) :
    lucasThreeStep n =
      (genLucas 3 (n : ℤ), genLucas 3 ((n : ℤ) + 1), genLucas 3 ((n : ℤ) + 2)) := by
  induction n with
  | zero =>
    have h0 : genLucas 3 0 = 3 := genLucas_zero (k := 3) (by omega)
    have h1 : genLucas 3 1 = 1 :=
      genLucas_pos_lt (k := 3) (by omega) (r := 1) (by omega) (by omega)
    have h2 : genLucas 3 2 = 3 :=
      genLucas_pos_lt (k := 3) (by omega) (r := 2) (by omega) (by omega)
    simp [lucasThreeStep, h0, h1, h2]
  | succ n ih =>
    simp only [lucasThreeStep, ih, Nat.cast_add, Nat.cast_one]
    have hadd := genLucas_add (k := 3) (by omega) (n : ℤ)
    rw [Fin.sum_univ_three] at hadd
    simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Fin.val_one, Nat.cast_one,
      Fin.val_two, Nat.cast_ofNat] at hadd
    rw [← hadd]
    have h1 : (n : ℤ) + 2 = (n : ℤ) + 1 + 1 := by omega
    have h2 : (3 : ℤ) + (n : ℤ) = (n : ℤ) + 1 + 2 := by omega
    rw [h1, h2]

private theorem genLucas_three_nat (n : ℕ) :
    genLucas 3 (n : ℤ) = (lucasThreeStep n).1 := by
  rw [lucasThreeStep_eq]

private theorem lucasThreeStep_add (m : ℕ) :
    (lucasThreeStep (m + 3)).1 =
      (lucasThreeStep m).1 + (lucasThreeStep (m + 1)).1 + (lucasThreeStep (m + 2)).1 := by
  simp [lucasThreeStep]

private theorem genLucas_three_neg_one : genLucas 3 (-1) = -1 :=
  genLucas_neg_of_lt (k := 3) (by omega) (m := 1) (by omega) (by omega)

/-- Verification of all 14 displayed values of the order-$3$ generalized Lucas sequence
$\{l_{3,n}\}$ in Table 1 (`n ∈ {-1, 0, 1, 2, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20}`). -/
theorem table_one_genLucas_three :
    genLucas 3 (-1) = -1 ∧ genLucas 3 0 = 3 ∧ genLucas 3 1 = 1 ∧
      genLucas 3 2 = 3 ∧ genLucas 3 3 = 7 ∧ genLucas 3 4 = 11 ∧
      genLucas 3 5 = 21 ∧ genLucas 3 6 = 39 ∧ genLucas 3 15 = 9327 ∧
      genLucas 3 16 = 17155 ∧ genLucas 3 17 = 31553 ∧ genLucas 3 18 = 58035 ∧
      genLucas 3 19 = 106743 ∧ genLucas 3 20 = 196331 :=
  ⟨genLucas_three_neg_one,
    (genLucas_three_nat 0).trans (by decide),
    (genLucas_three_nat 1).trans (by decide),
    (genLucas_three_nat 2).trans (by decide),
    (genLucas_three_nat 3).trans (by decide),
    (genLucas_three_nat 4).trans (by decide),
    (genLucas_three_nat 5).trans (by decide),
    (genLucas_three_nat 6).trans (by decide),
    (genLucas_three_nat 15).trans (by decide),
    (genLucas_three_nat 16).trans (by decide),
    (genLucas_three_nat 17).trans (by decide),
    (genLucas_three_nat 18).trans (by decide),
    (genLucas_three_nat 19).trans (by decide),
    (genLucas_three_nat 20).trans (by decide)⟩

private theorem sum_three_genLucas_three_eq {z : ℤ} {m : ℕ} (h : z = (m : ℤ)) :
    (∑ x : Fin 3, genLucas 3 (z + (x : ℤ))) = (lucasThreeStep (m + 3)).1 := by
  subst h
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Fin.val_one, Nat.cast_one,
    Fin.val_two, Nat.cast_ofNat]
  have h1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
  have h2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
  rw [h1, h2, genLucas_three_nat, genLucas_three_nat, genLucas_three_nat, lucasThreeStep_add]

private theorem sum_two_genLucas_three_eq {z : ℤ} {m : ℕ} (h : z = (m : ℤ)) :
    (∑ x : Fin 2, genLucas 3 (z + (x : ℤ))) =
      (lucasThreeStep m).1 + (lucasThreeStep (m + 1)).1 := by
  subst h
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Fin.val_one, Nat.cast_one]
  have h1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
  rw [h1, genLucas_three_nat, genLucas_three_nat]

private theorem sum_one_genLucas_three_eq {z : ℤ} {m : ℕ} (h : z = (m : ℤ)) :
    (∑ x : Fin 1, genLucas 3 (z + (x : ℤ))) = (lucasThreeStep m).1 := by
  subst h
  rw [Fin.sum_univ_one]
  simp [genLucas_three_nat]

private theorem genLucasMatrix_three_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    genLucasMatrix 3 (n : ℤ) =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (lucasThreeStep (n + 2)).1
        | 0, 1 => (lucasThreeStep n).1 + (lucasThreeStep (n + 1)).1
        | 0, 2 => (lucasThreeStep (n + 1)).1
        | 1, 0 => (lucasThreeStep (n + 1)).1
        | 1, 1 => (lucasThreeStep (n - 1)).1 + (lucasThreeStep n).1
        | 1, 2 => (lucasThreeStep n).1
        | 2, 0 => (lucasThreeStep n).1
        | 2, 1 => (lucasThreeStep (n - 2)).1 + (lucasThreeStep (n - 1)).1
        | 2, 2 => (lucasThreeStep (n - 1)).1 := by
  ext i j
  rw [genLucasMatrix_apply_eq_sum]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat]
  · have hn2 : n + 2 = (n - 1) + 3 := by omega
    rw [hn2]
    exact sum_three_genLucas_three_eq (by omega)
  · exact sum_two_genLucas_three_eq (by omega)
  · exact sum_one_genLucas_three_eq (by omega)
  · have hn1 : n + 1 = (n - 2) + 3 := by omega
    rw [hn1]
    exact sum_three_genLucas_three_eq (by omega)
  · have hn0 : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn0]
    exact sum_two_genLucas_three_eq (by omega)
  · exact sum_one_genLucas_three_eq (by omega)
  · have hn0 : n = (n - 3) + 3 := by omega
    rw [hn0]
    exact sum_three_genLucas_three_eq (by omega)
  · have hn1 : n - 1 = (n - 2) + 1 := by omega
    conv_rhs => rw [hn1]
    exact sum_two_genLucas_three_eq (by omega)
  · exact sum_one_genLucas_three_eq (by omega)

/-- Worked example over `ZMod 37` with `p = 37`, `α = 17`, `d = 10`, `e = 23`: verifies
`s = 18`, `lam = 3`, the explicit key matrix `lucasKeyMatrix 37 3 18`, and the explicit shift
vector `lucasShiftVector 37 3 = ![7, 11, 21]`. -/
theorem example_two_key_and_shift :
    let pk := mkElGamalPublicKey 37 (17 : ZMod 37) 10
    let s := elgamalSignature pk 23
    let lam := elgamalSenderSecret pk 23
    s = 18 ∧ lam = 3 ∧
      lucasKeyMatrix 37 3 18 = Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 9 | 0, 1 => 17 | 0, 2 => 35
        | 1, 0 => 35 | 1, 1 => 11 | 1, 2 => 19
        | 2, 0 => 19 | 2, 1 => 16 | 2, 2 => 29) ∧
      lucasShiftVector 37 3 = ![7, 11, 21] := by
  have hs : elgamalSignature (mkElGamalPublicKey 37 (17 : ZMod 37) 10) 23 = 18 := by decide
  have hlam : elgamalSenderSecret (mkElGamalPublicKey 37 (17 : ZMod 37) 10) 23 = 3 := by decide
  have hK :
      lucasKeyMatrix 37 3 18 = Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 9 | 0, 1 => 17 | 0, 2 => 35
        | 1, 0 => 35 | 1, 1 => 11 | 1, 2 => 19
        | 2, 0 => 19 | 2, 1 => 16 | 2, 2 => 29) := by
    ext i j
    rw [lucasKeyMatrix_apply]
    have h18 : (18 : ℤ) = ((18 : ℕ) : ℤ) := rfl
    rw [h18, genLucasMatrix_three_of_ge_three (n := 18) (by omega)]
    fin_cases i <;> fin_cases j <;> decide
  have hB : lucasShiftVector 37 3 = ![7, 11, 21] := by
    have h3 : genLucas 3 3 = 7 := table_one_genLucas_three.2.2.2.2.1
    have h4 : genLucas 3 4 = 11 := table_one_genLucas_three.2.2.2.2.2.1
    have h5 : genLucas 3 5 = 21 := table_one_genLucas_three.2.2.2.2.2.2.1
    ext i
    rw [lucasShiftVector_apply]
    fin_cases i <;> simp [h3, h4, h5]
  exact ⟨hs, hlam, hK, hB⟩

/-- Worked example matrix computations for `H = (L_3^{(0)})^2`, `(44 : ℚ) • (H_ℚ)⁻¹`, the
decryption key matrix `lucasDecryptionMatrix 37 3 18`, and `K * K^* = 1`. -/
theorem example_two_H_and_decryptionMatrix :
    genLucasMatrix 3 0 ^ 2 = Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (16 : ℤ) | 0, 1 => 18 | 0, 2 => 14
        | 1, 0 => 14 | 1, 1 => 2 | 1, 2 => 4
        | 2, 0 => 4 | 2, 1 => 10 | 2, 2 => -2) ∧
      (44 : ℚ) • ((genLucasMatrixR ℚ 3 0 ^ 2)⁻¹) = Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (-1 : ℚ) | 0, 1 => 4 | 0, 2 => 1
        | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 3
        | 2, 0 => 3 | 2, 1 => -2 | 2, 2 => -5) ∧
      lucasDecryptionMatrix 37 3 18 = Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (18 : ZMod 37) | 0, 1 => 36 | 0, 2 => 7
        | 1, 0 => 7 | 1, 1 => 11 | 1, 2 => 29
        | 2, 0 => 29 | 2, 1 => 15 | 2, 2 => 19) ∧
      lucasKeyMatrix 37 3 18 * lucasDecryptionMatrix 37 3 18 = 1 := by
  have hH_int :
      genLucasMatrix 3 0 ^ 2 = Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (16 : ℤ) | 0, 1 => 18 | 0, 2 => 14
        | 1, 0 => 14 | 1, 1 => 2 | 1, 2 => 4
        | 2, 0 => 4 | 2, 1 => 10 | 2, 2 => -2) := by
    rw [sq, genLucasMatrix_three_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hH_rat :
      (44 : ℚ) • ((genLucasMatrixR ℚ 3 0 ^ 2)⁻¹) = Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (-1 : ℚ) | 0, 1 => 4 | 0, 2 => 1
        | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 3
        | 2, 0 => 3 | 2, 1 => -2 | 2, 2 => -5) := by
    let adjQ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => (-1 : ℚ) | 0, 1 => 4 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 3
      | 2, 0 => 3 | 2, 1 => -2 | 2, 2 => -5
    have hmul : (genLucasMatrixR ℚ 3 0 ^ 2) * ((44 : ℚ)⁻¹ • adjQ) = 1 := by
      have hcast : genLucasMatrixR ℚ 3 0 ^ 2 = (genLucasMatrix 3 0 ^ 2).map Int.cast := by
        ext i j
        simp only [sq, Matrix.mul_apply, genLucasMatrixR_apply, Matrix.map_apply, Int.cast_sum,
          Int.cast_mul]
      rw [hcast, hH_int]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [adjQ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [Matrix.inv_eq_right_inv hmul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  have hKstar :
      lucasDecryptionMatrix 37 3 18 = Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (18 : ZMod 37) | 0, 1 => 36 | 0, 2 => 7
        | 1, 0 => 7 | 1, 1 => 11 | 1, 2 => 29
        | 2, 0 => 29 | 2, 1 => 15 | 2, 2 => 19) := by
    have hH_unit : IsUnit (matMod (genLucasMatrix 3 0) 37 ^ 2) :=
      isUnit_genLucasMatrixR_three_zero_sq_zmod_37
    rw [← lucasDecryptionMatrix_eq_inv (p := 37) (lam := 3) 18 (by omega) hH_unit]
    refine Matrix.inv_eq_right_inv ?_
    rw [example_two_key_and_shift.2.2.1]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hprod : lucasKeyMatrix 37 3 18 * lucasDecryptionMatrix 37 3 18 = 1 :=
    lucasKeyMatrix_mul_lucasDecryptionMatrix 18 (by omega)
      isUnit_genLucasMatrixR_three_zero_sq_zmod_37
  exact ⟨hH_int, hH_rat, hKstar, hprod⟩

/-- Encryption–decryption roundtrip verification for all three blocks of `NOBLE2022` over
`ZMod 37` with `s = 18` and `lam = 3`:
`![13, 14, 1] ↦ ![4, 32, 31] ↦ ![13, 14, 1]`,
`![11, 4, 28] ↦ ![1, 24, 36] ↦ ![11, 4, 28]`, and
`![26, 28, 28] ↦ ![14, 25, 18] ↦ ![26, 28, 28]`. -/
theorem example_two_NOBLE2022_roundtrip :
    let p₁ : Fin 3 → ZMod 37 := ![13, 14, 1]
    let p₂ : Fin 3 → ZMod 37 := ![11, 4, 28]
    let p₃ : Fin 3 → ZMod 37 := ![26, 28, 28]
    let c₁ : Fin 3 → ZMod 37 := ![4, 32, 31]
    let c₂ : Fin 3 → ZMod 37 := ![1, 24, 36]
    let c₃ : Fin 3 → ZMod 37 := ![14, 25, 18]
    lucasEncryptBlock 37 3 18 p₁ = c₁ ∧
      lucasDecryptBlockWithKeyStar 37 3 18 c₁ = p₁ ∧
      lucasEncryptBlock 37 3 18 p₂ = c₂ ∧
      lucasDecryptBlockWithKeyStar 37 3 18 c₂ = p₂ ∧
      lucasEncryptBlock 37 3 18 p₃ = c₃ ∧
      lucasDecryptBlockWithKeyStar 37 3 18 c₃ = p₃ := by
  intro p₁ p₂ p₃ c₁ c₂ c₃
  have hK := example_two_key_and_shift.2.2.1
  have hB := example_two_key_and_shift.2.2.2
  have henc₁ : lucasEncryptBlock 37 3 18 p₁ = c₁ := by
    ext i
    rw [lucasEncryptBlock_apply, hK, hB]
    fin_cases i <;> decide
  have henc₂ : lucasEncryptBlock 37 3 18 p₂ = c₂ := by
    ext i
    rw [lucasEncryptBlock_apply, hK, hB]
    fin_cases i <;> decide
  have henc₃ : lucasEncryptBlock 37 3 18 p₃ = c₃ := by
    ext i
    rw [lucasEncryptBlock_apply, hK, hB]
    fin_cases i <;> decide
  have hH : IsUnit (matMod (genLucasMatrix 3 0) 37 ^ 2) :=
    isUnit_genLucasMatrixR_three_zero_sq_zmod_37
  refine ⟨henc₁, ?_, henc₂, ?_, henc₃, ?_⟩
  · rw [← henc₁]
    exact lucasDecryptBlock_lucasEncryptBlock 18 (by omega) hH p₁
  · rw [← henc₂]
    exact lucasDecryptBlock_lucasEncryptBlock 18 (by omega) hH p₂
  · rw [← henc₃]
    exact lucasDecryptBlock_lucasEncryptBlock 18 (by omega) hH p₃

/-! ### 4. Compiled-Source Discrepancy Witnesses for Algorithm 4.1 -/

/-- Compiled-source erratum witness for Algorithm 4.1: at `p = 11`, `α = 2`, `d = 7`, `e = 4`,
all explicit ElGamal hypotheses hold (`Nat.Prime 11`, `Odd 11`,
`IsPrimitiveRoot (2 : ZMod 11) (Nat.totient 11)`, `1 < 7 < Nat.totient 11`,
`1 < 4 < Nat.totient 11`) and `lam.val = 3 ≥ 2`, yet `(11 : ℤ) ∣ (genLucasMatrix 3 0).det`,
`¬ IsUnit (matMod (genLucasMatrix 3 0) 11 ^ 2)` (so `H⁻¹ mod 11` does not exist), and
`lucasEncryptBlock 11 3 5 ![0, 0, 0] = lucasEncryptBlock 11 3 5 ![2, 1, 5]`. -/
theorem erratum_algorithm_singular_modulus_eleven :
    let pk := mkElGamalPublicKey 11 (2 : ZMod 11) 7
    let s := elgamalSignature pk 4
    let lam := elgamalSenderSecret pk 4
    Nat.Prime 11 ∧ Odd 11 ∧
      IsPrimitiveRoot (2 : ZMod 11) (Nat.totient 11) ∧
      1 < 7 ∧ 7 < Nat.totient 11 ∧
      1 < 4 ∧ 4 < Nat.totient 11 ∧
      s = 5 ∧ lam.val = 3 ∧ 2 ≤ lam.val ∧
      (11 : ℤ) ∣ (genLucasMatrix 3 0).det ∧
      ¬ IsUnit (matMod (genLucasMatrix 3 0) 11 ^ 2) ∧
      lucasEncryptBlock 11 3 5 ![0, 0, 0] = lucasEncryptBlock 11 3 5 ![2, 1, 5] := by
  have hprim : IsPrimitiveRoot (2 : ZMod 11) (Nat.totient 11) := by
    rw [isPrimitiveRoot_zmod_iff (by decide : 0 < 11) (2 : ZMod 11)]
    have htot : Nat.totient 11 = 10 := by decide
    rw [htot]
    refine ⟨by decide, fun r hr1 hr2 ↦ ?_⟩
    interval_cases r <;> decide
  have hdvd : (11 : ℤ) ∣ (genLucasMatrix 3 0).det := by
    rw [det_genLucasMatrix_three_zero]
    decide
  have hnunit : ¬ IsUnit (matMod (genLucasMatrix 3 0) 11 ^ 2) := by
    have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
    intro hu
    have hdet : IsUnit (matMod (genLucasMatrix 3 0) 11 ^ 2).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [Matrix.det_pow, det_matMod, det_genLucasMatrix_three_zero] at hdet
    have hzero : ((44 : ℤ) : ZMod 11) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 44 11).mpr (by decide)
    rw [hzero, zero_pow (by decide)] at hdet
    exact not_isUnit_zero hdet
  have hcoll :
      lucasEncryptBlock 11 3 5 ![0, 0, 0] = lucasEncryptBlock 11 3 5 ![2, 1, 5] := by
    ext i
    rw [lucasEncryptBlock_apply, lucasEncryptBlock_apply]
    congr 1
    simp only [lucasKeyMatrix_apply]
    have h5 : (5 : ℤ) = ((5 : ℕ) : ℤ) := rfl
    rw [h5, genLucasMatrix_three_of_ge_three (n := 5) (by omega)]
    fin_cases i <;> decide
  refine ⟨by decide, by decide, hprim, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, hdvd, hnunit, hcoll⟩

/-- Compiled-source erratum witness for Algorithm 4.1: at `p = 37`, `α = 17`, `d = 10`, `e = 18`,
all explicit ElGamal hypotheses hold (`Nat.Prime 37`, `Odd 37`,
`IsPrimitiveRoot (17 : ZMod 37) (Nat.totient 37)`, `1 < 10 < Nat.totient 37`,
`1 < 18 < Nat.totient 37`), yet `(elgamalSenderSecret (mkElGamalPublicKey 37 17 10) 18).val = 1`,
producing order `λ = 1 < 2` outside the `k ≥ 2` definition of generalized Lucas matrices. -/
theorem erratum_algorithm_order_one_thirtyseven :
    let pk := mkElGamalPublicKey 37 (17 : ZMod 37) 10
    Nat.Prime 37 ∧ Odd 37 ∧
      IsPrimitiveRoot (17 : ZMod 37) (Nat.totient 37) ∧
      1 < 10 ∧ 10 < Nat.totient 37 ∧
      1 < 18 ∧ 18 < Nat.totient 37 ∧
      (elgamalSenderSecret pk 18).val = 1 ∧
      ¬ 2 ≤ (elgamalSenderSecret pk 18).val := by
  exact ⟨by decide, by decide, isPrimitiveRoot_17_zmod_37, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end Papers.arxiv_2202_08156
