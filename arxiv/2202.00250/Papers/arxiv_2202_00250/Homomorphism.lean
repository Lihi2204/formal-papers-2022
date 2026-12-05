module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahina, Shwetha U, Poorna, Supriya, Rama
   Moorthy H, Dr. Vasudeva, "Securing the data in cloud using Algebra Homomorphic Encryption
   scheme based on updated Elgamal(AHEE)", arXiv:2202.00250, https://arxiv.org/abs/2202.00250.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00250.Correctness
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Computational.ElGamal.Homomorphism

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Homomorphism Analysis, Impossibility Theorems, and Table 1 Recalls (`arXiv:2202.00250`)

This module formalizes and sharply characterizes all homomorphic claims in `arXiv:2202.00250`
(Table 1, `paper.md:84-98`; Figure 2 Step 5.1, `paper.md:116`; Section 4, `paper.md:139`):

1. **Inner layer `E₁` is fully ring-homomorphic (Figure 2, Step 5.1, `paper.md:116`)**:
   `E₁(M) = (M + r * p) mod N` supports addition (`encryptE1_add`), subtraction (`encryptE1_sub`),
   multiplication (`encryptE1_mul`), and evaluation of arbitrary univariate and multivariate
   integer polynomials (`projModP_eval_encryptE1`, `projModP_mvEval_encryptE1`) modulo `p`.
2. **Outer layer `E_g` is multiplicatively homomorphic (Table 1, `paper.md:95`)**:
   Componentwise multiplication `ciphertextMul (a₁, b₁) (a₂, b₂) = (a₁ * a₂, b₁ * b₂)` satisfies
   `D_g(E_g(M₁; r₁, k₁) ⊙ E_g(M₂; r₂, k₂)) = M₁ * M₂` in `ZMod p` for arbitrary independent
   randomness `k₁, k₂` (`decryptDg_ciphertextMul_encryptEg`).
3. **Outer layer `E_g` is additively homomorphic *only* under shared randomness `k₁ = k₂`
   (Section 4, `paper.md:139`)**:
   `sameRandAdd (a, b₁) (_, b₂) = (a, b₁ + b₂)` recovers `M₁ + M₂` when `k₁ = k₂`
   (`decryptDg_sameRandAdd_encryptEg`), and scalar multiplication recovers `s * M`
   (`decryptDg_ciphertextScalarMul_encryptEg`).
4. **Refutation of fresh-randomness mixed/full homomorphism for `E_g` (Table 1 `paper.md:95`,
   Section 4 `paper.md:139`)**:
   - Componentwise addition fails (`not_componentwiseAdd_homomorphic`).
   - `sameRandAdd` fails whenever `y ^ k₁ ≠ y ^ k₂` and `M₂ ≠ 0` (`not_sameRandAdd_distinct_k`).
   - **General impossibility (`no_keyIndependent_additive_homomorphism`)**: for every odd prime
     `p > 2`, no key-independent binary ciphertext operation `addCt` can add fresh-randomness
     AHEE ciphertexts across all valid secret keys `x < p`.
   - **DDH decision reduction (`additive_homomorphism_decides_ddh`)**: even a public-key-dependent
     ciphertext adder returning nonzero first component immediately decides the Diffie–Hellman
     relation `Z = y ^ k` with zero error.
5. **Table 1 comparison recalls (`paper.md:84-98`)**:
   Recalls Paillier additive homomorphism (`table1_paillier_additive_homomorphic` via
   `Cslib.Crypto.Paillier.decrypt_addCiphertexts`), RSA multiplicative homomorphism
   (`table1_rsa_multiplicative_homomorphic` and `table1_rsa_decrypt_mul` via
   `Cslib.Crypto.rsaEval`), and ElGamal multiplicative homomorphism
   (`table1_elgamal_multiplicative_homomorphic` via
   `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt_add` on `schnorrGroups`).

## Main definitions

- `Papers.arxiv_2202_00250.ciphertextMul` / `ciphertextMulNat`: multiplicative combiner.
- `Papers.arxiv_2202_00250.sameRandAdd`: same-randomness additive ciphertext combiner.
- `Papers.arxiv_2202_00250.ciphertextScalarMul`: plaintext-scalar multiplication on ciphertexts.

## Main results

- `Papers.arxiv_2202_00250.AHEEGroup.projModP_mvEval_encryptE1`: full polynomial homomorphism
  of `E₁`.
- `Papers.arxiv_2202_00250.AHEEKey.decryptDg_ciphertextMul_encryptEg`: multiplicative
  homomorphism of `E_g`.
- `Papers.arxiv_2202_00250.AHEEKey.decryptDg_sameRandAdd_encryptEg`: same-randomness additive
  homomorphism of `E_g`.
- `Papers.arxiv_2202_00250.AHEEGroup.no_keyIndependent_additive_homomorphism`: impossibility of
  key-independent fresh-randomness ciphertext addition for every odd prime `p > 2`.
- `Papers.arxiv_2202_00250.AHEEKey.additive_homomorphism_decides_ddh`: any valid
  public-key-dependent ciphertext adder decides DDH with zero error.
-/

public section

namespace Papers.arxiv_2202_00250

open Cslib Cslib.Crypto

/-! ### Inner Layer `E₁`: Full Algebraic (Ring & Polynomial) Homomorphism (`paper.md:116`) -/

namespace AHEEGroup

/-- Additive homomorphism of Step 5.1 encryption `E₁` inside `ZMod N`. -/
theorem encryptE1_add (G : AHEEGroup) (M₁ M₂ r₁ r₂ : ℤ) :
    G.encryptE1 M₁ r₁ + G.encryptE1 M₂ r₂ = G.encryptE1 (M₁ + M₂) (r₁ + r₂) := by
  simp only [G.encryptE1_eq]
  push_cast
  ring

/-- Subtractive homomorphism of Step 5.1 encryption `E₁` inside `ZMod N`. -/
theorem encryptE1_sub (G : AHEEGroup) (M₁ M₂ r₁ r₂ : ℤ) :
    G.encryptE1 M₁ r₁ - G.encryptE1 M₂ r₂ = G.encryptE1 (M₁ - M₂) (r₁ - r₂) := by
  simp only [G.encryptE1_eq]
  push_cast
  ring

/-- Multiplicative homomorphism of Step 5.1 encryption `E₁` inside `ZMod N`. -/
theorem encryptE1_mul (G : AHEEGroup) (M₁ M₂ r₁ r₂ : ℤ) :
    G.encryptE1 M₁ r₁ * G.encryptE1 M₂ r₂ =
      G.encryptE1 (M₁ * M₂) (M₁ * r₂ + M₂ * r₁ + r₁ * r₂ * (G.p : ℤ)) := by
  simp only [G.encryptE1_eq]
  push_cast
  ring

/-- **Univariate polynomial homomorphism of `E₁`**: evaluating any polynomial `f : Polynomial ℤ`
on an `E₁`-ciphertext in `ZMod N` and projecting modulo `p` equals evaluating `f` on `M` in
`ZMod p`. -/
theorem projModP_eval_encryptE1 (G : AHEEGroup) (f : Polynomial ℤ) (M r : ℤ) :
    G.projModP (Polynomial.eval₂ (Int.castRingHom (ZMod G.modulus)) (G.encryptE1 M r) f) =
      Polynomial.eval₂ (Int.castRingHom (ZMod G.p)) (M : ZMod G.p) f := by
  rw [Polynomial.hom_eval₂, G.projModP_encryptE1]
  congr 1
  exact Subsingleton.elim _ _

/-- **Multivariate polynomial (full algebraic) homomorphism of `E₁`**: evaluating any multivariate
integer polynomial `f : MvPolynomial σ ℤ` on `E₁`-ciphertexts in `ZMod N` and projecting modulo `p`
equals evaluating `f` on the plaintexts in `ZMod p`. -/
theorem projModP_mvEval_encryptE1 {σ : Type*} (G : AHEEGroup)
    (f : MvPolynomial σ ℤ) (M r : σ → ℤ) :
    G.projModP
        (MvPolynomial.eval₂ (Int.castRingHom (ZMod G.modulus))
          (fun i ↦ G.encryptE1 (M i) (r i)) f) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod G.p)) (fun i ↦ (M i : ZMod G.p)) f := by
  rw [MvPolynomial.hom_eval₂]
  have hcomp : G.projModP.comp (Int.castRingHom (ZMod G.modulus)) = Int.castRingHom (ZMod G.p) :=
    Subsingleton.elim _ _
  rw [hcomp]
  congr 1
  funext i
  exact G.projModP_encryptE1 (M i) (r i)

end AHEEGroup

/-! ### Outer Layer `E_g`: Multiplicative & Same-Randomness Additive Homomorphisms -/

/-- Componentwise ciphertext multiplication `(a₁, b₁) ⊙ (a₂, b₂) = (a₁ * a₂, b₁ * b₂)` in
`ZMod p × ZMod p`. -/
@[expose]
def ciphertextMul {p : ℕ} (c₁ c₂ : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (c₁.1 * c₂.1, c₁.2 * c₂.2)

/-- Natural-number componentwise ciphertext multiplication modulo `p`. -/
@[expose]
def ciphertextMulNat (p : ℕ) (c₁ c₂ : ℕ × ℕ) : ℕ × ℕ :=
  (c₁.1 * c₂.1 % p, c₁.2 * c₂.2 % p)

/-- Same-randomness ciphertext addition `(a₁, b₁) ⊕_same (a₂, b₂) = (a₁, b₁ + b₂)` in
`ZMod p × ZMod p`. -/
@[expose]
def sameRandAdd {p : ℕ} (c₁ c₂ : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (c₁.1, c₁.2 + c₂.2)

/-- Plaintext-scalar multiplication `s ⬝ (a, b) = (a, s * b)` on AHEE ciphertexts. -/
@[expose]
def ciphertextScalarMul {p : ℕ} (s : ZMod p) (c : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (c.1, s * c.2)

namespace AHEEKey

/-- Multiplying two AHEE ciphertexts with arbitrary independent randomness `(r₁, k₁)` and `(r₂, k₂)`
yields a valid AHEE encryption of `M₁ * M₂` with randomness `k₁ + k₂` (and any inner `r₃`). -/
theorem ciphertextMul_encryptEg (K : AHEEKey) (M₁ M₂ r₁ r₂ r₃ k₁ k₂ : ℤ) :
    ciphertextMul (K.encryptEg M₁ r₁ k₁) (K.encryptEg M₂ r₂ k₂) =
      K.encryptEg (M₁ * M₂) r₃ (k₁ + k₂) := by
  rw [K.encryptEg_eq_elGamal M₁ r₁ k₁, K.encryptEg_eq_elGamal M₂ r₂ k₂,
    K.encryptEg_eq_elGamal (M₁ * M₂) r₃ (k₁ + k₂)]
  simp only [ciphertextMul, zpow_add, Units.val_mul, Int.cast_mul, Prod.mk.injEq]
  exact ⟨trivial, by ring⟩

/-- `D_g` is a multiplicative homomorphism on all ciphertexts with nonzero first component. -/
theorem decryptDg_ciphertextMul (K : AHEEKey) {c₁ c₂ : ZMod K.p × ZMod K.p}
    (hc₁ : c₁.1 ≠ 0) (hc₂ : c₂.1 ≠ 0) :
    K.decryptDg (ciphertextMul c₁ c₂) = K.decryptDg c₁ * K.decryptDg c₂ := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  simp only [K.decryptDg_eq, ciphertextMul, mul_pow, mul_inv]
  have _ := hc₁
  have _ := hc₂
  ring

/-- **Multiplicative homomorphism of AHEE (`E_g`)**: for all plaintexts `M₁, M₂` and independent
randomness `(r₁, k₁)`, `(r₂, k₂)`, decrypting `ciphertextMul (E_g M₁) (E_g M₂)` yields `M₁ * M₂`
in `ZMod p`. -/
theorem decryptDg_ciphertextMul_encryptEg (K : AHEEKey) (M₁ M₂ r₁ r₂ k₁ k₂ : ℤ) :
    K.decryptDg (ciphertextMul (K.encryptEg M₁ r₁ k₁) (K.encryptEg M₂ r₂ k₂)) =
      ((M₁ * M₂ : ℤ) : ZMod K.p) := by
  rw [K.ciphertextMul_encryptEg M₁ M₂ r₁ r₂ 0 k₁ k₂, K.decryptDg_encryptEg]

/-- Natural-number multiplicative homomorphism of AHEE modulo `p`. -/
theorem decryptDgNat_ciphertextMulNat_encryptEgNat (K : AHEEKey) (M₁ M₂ r₁ r₂ k₁ k₂ : ℕ) :
    K.decryptDgNat (ciphertextMulNat K.p (K.encryptEgNat M₁ r₁ k₁) (K.encryptEgNat M₂ r₂ k₂)) =
      (M₁ * M₂) % K.p := by
  let _ : NeZero K.p := ⟨K.hp.ne_zero⟩
  have hcast :
      (((ciphertextMulNat K.p (K.encryptEgNat M₁ r₁ k₁) (K.encryptEgNat M₂ r₂ k₂)).1 : ZMod K.p),
        ((ciphertextMulNat K.p (K.encryptEgNat M₁ r₁ k₁) (K.encryptEgNat M₂ r₂ k₂)).2 : ZMod K.p)) =
        ciphertextMul (K.encryptEg (M₁ : ℤ) (r₁ : ℤ) (k₁ : ℤ))
          (K.encryptEg (M₂ : ℤ) (r₂ : ℤ) (k₂ : ℤ)) := by
    simp only [ciphertextMulNat, ciphertextMul, Prod.mk.injEq]
    constructor
    · rw [ZMod.natCast_mod, Nat.cast_mul, K.natCast_encryptEgNat_fst, K.natCast_encryptEgNat_fst]
    · rw [ZMod.natCast_mod, Nat.cast_mul, K.natCast_encryptEgNat_snd, K.natCast_encryptEgNat_snd]
  rw [K.decryptDgNat_eq, hcast, K.decryptDg_ciphertextMul_encryptEg]
  norm_cast
  rw [ZMod.val_natCast]

/-- **Same-randomness additive homomorphism of `E_g`** (Section 4, `paper.md:139`):
when two ciphertexts share the *same* randomness `k`, `(a, b₁ + b₂)` is a valid AHEE encryption
of `M₁ + M₂` under the same randomness `k`. -/
theorem sameRandAdd_encryptEg (K : AHEEKey) (M₁ M₂ r₁ r₂ k : ℤ) :
    sameRandAdd (K.encryptEg M₁ r₁ k) (K.encryptEg M₂ r₂ k) =
      K.encryptEg (M₁ + M₂) (r₁ + r₂) k := by
  rw [K.encryptEg_eq_elGamal M₁ r₁ k, K.encryptEg_eq_elGamal M₂ r₂ k,
    K.encryptEg_eq_elGamal (M₁ + M₂) (r₁ + r₂) k]
  simp only [sameRandAdd, Int.cast_add, Prod.mk.injEq]
  exact ⟨trivial, by ring⟩

/-- Decryption under same-randomness addition recovers `M₁ + M₂` in `ZMod p`. -/
theorem decryptDg_sameRandAdd_encryptEg (K : AHEEKey) (M₁ M₂ r₁ r₂ k : ℤ) :
    K.decryptDg (sameRandAdd (K.encryptEg M₁ r₁ k) (K.encryptEg M₂ r₂ k)) =
      ((M₁ + M₂ : ℤ) : ZMod K.p) := by
  rw [K.sameRandAdd_encryptEg, K.decryptDg_encryptEg]

/-- Plaintext-scalar multiplication on an AHEE ciphertext scales the decrypted message by `s`. -/
theorem decryptDg_ciphertextScalarMul_encryptEg (K : AHEEKey) (s : ZMod K.p) (M r k : ℤ) :
    K.decryptDg (ciphertextScalarMul s (K.encryptEg M r k)) = s * (M : ZMod K.p) := by
  have hdec := K.decryptDg_encryptEg M r k
  simp only [K.decryptDg_eq, ciphertextScalarMul] at hdec ⊢
  rw [mul_assoc, hdec]

/-! ### Refutation of Fresh-Randomness Additive / Mixed Homomorphism of `E_g` (`paper.md:95,139`) -/

/-- Counterexample showing naive componentwise ciphertext addition `(a₁ + a₂, b₁ + b₂)` fails on
`sampleKey` (`p = 7, q = 11, g = 3, x = 5`) for `M₁ = 1, M₂ = 1, k₁ = 0, k₂ = 1`. -/
theorem not_componentwiseAdd_homomorphic :
    let c₁ := sampleKey.encryptEg 1 0 0
    let c₂ := sampleKey.encryptEg 1 0 1
    sampleKey.decryptDg (c₁.1 + c₂.1, c₁.2 + c₂.2) ≠ ((1 + 1 : ℤ) : ZMod sampleKey.p) := by
  dsimp only
  rw [sampleKey_encryptEg_one_zero, sampleKey_encryptEg_one_one]
  exact sampleKey_decryptDg_componentwise_ne_two

/-- General failure of `sameRandAdd` when the two ciphertexts use fresh randomness with distinct
masks `y ^ k₁ ≠ y ^ k₂` and `M₂ ≠ 0 (mod p)`. -/
theorem not_sameRandAdd_distinct_k (K : AHEEKey) {M₁ M₂ r₁ r₂ k₁ k₂ : ℤ}
    (hk : ((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p) ≠
      ((K.yUnit ^ k₂ : (ZMod K.p)ˣ) : ZMod K.p))
    (hM₂ : (M₂ : ZMod K.p) ≠ 0) :
    K.decryptDg (sameRandAdd (K.encryptEg M₁ r₁ k₁) (K.encryptEg M₂ r₂ k₂)) ≠
      ((M₁ + M₂ : ℤ) : ZMod K.p) := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  rw [K.encryptEg_eq_elGamal M₁ r₁ k₁, K.encryptEg_eq_elGamal M₂ r₂ k₂, sameRandAdd,
    K.decryptDg_eq]
  have hpow : (((K.gUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p)) ^ K.x =
      ((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p) := by
    rw [← Units.val_pow_eq_pow_val, K.yUnit_eq, ← zpow_natCast, ← zpow_mul,
      mul_comm k₁ (K.x : ℤ), zpow_mul, zpow_natCast]
  rw [hpow, add_mul, mul_comm (((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p)), mul_assoc,
    mul_inv_cancel₀ (Units.ne_zero _), mul_one, Int.cast_add]
  intro heq
  have h2 : (((K.yUnit ^ k₂ : (ZMod K.p)ˣ) : ZMod K.p) * (M₂ : ZMod K.p)) *
      (((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p))⁻¹ = (M₂ : ZMod K.p) :=
    add_left_cancel heq
  have h3 : ((K.yUnit ^ k₂ : (ZMod K.p)ˣ) : ZMod K.p) *
      (((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p))⁻¹ = 1 := by
    apply mul_right_cancel₀ hM₂
    rw [one_mul]
    calc
      ((K.yUnit ^ k₂ : (ZMod K.p)ˣ) : ZMod K.p) *
          (((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p))⁻¹ * (M₂ : ZMod K.p)
          = (((K.yUnit ^ k₂ : (ZMod K.p)ˣ) : ZMod K.p) * (M₂ : ZMod K.p)) *
              (((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p))⁻¹ := by ring
      _ = (M₂ : ZMod K.p) := h2
  have h4 : ((K.yUnit ^ k₂ : (ZMod K.p)ˣ) : ZMod K.p) =
      ((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p) := by
    calc
      ((K.yUnit ^ k₂ : (ZMod K.p)ˣ) : ZMod K.p)
          = ((K.yUnit ^ k₂ : (ZMod K.p)ˣ) : ZMod K.p) *
              (((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p))⁻¹ *
              ((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p) := by
            rw [mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
      _ = ((K.yUnit ^ k₁ : (ZMod K.p)ˣ) : ZMod K.p) := by rw [h3, one_mul]
  exact hk h4.symm

end AHEEKey

/-- **General impossibility of key-independent additive homomorphism for AHEE (`E_g`)**
(refuting Table 1 `paper.md:95` "Mixed-Homo ✓" and Section 4 `paper.md:139` "subset of the fully
homomorphism" for fresh randomness): for *every* odd prime `p > 2`, there exists no binary
ciphertext operation `addCt` (independent of the secret key `x`) whose decryption recovers
`M₁ + M₂` across all valid secret keys `x < p` and fresh randomness `k₁, k₂`. -/
theorem AHEEGroup.no_keyIndependent_additive_homomorphism (G : AHEEGroup) (hp2 : 2 < G.p) :
    ¬ ∃ addCt : (ZMod G.p × ZMod G.p) → (ZMod G.p × ZMod G.p) → (ZMod G.p × ZMod G.p),
      ∀ (x : ℕ) (hx : x < G.p) (M₁ M₂ r₁ r₂ k₁ k₂ : ℤ),
        (G.withSecret x hx).decryptDg
          (addCt ((G.withSecret x hx).encryptEg M₁ r₁ k₁)
            ((G.withSecret x hx).encryptEg M₂ r₂ k₂)) =
          ((M₁ + M₂ : ℤ) : ZMod G.p) := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  rintro ⟨addCt, hadd⟩
  have hg_ne_one : (G.g : ZMod G.p) ≠ 1 := by
    have h1 := G.hg_prim.pow_ne_one_of_pos_of_lt (by decide : 1 ≠ 0) (by omega : 1 < G.p - 1)
    simpa only [pow_one] using h1
  have h2_ne_zero : (2 : ZMod G.p) ≠ 0 := by
    intro h2z
    have hdvd : G.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 G.p).mp (by simpa using h2z)
    have hle : G.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let c₁ : ZMod G.p × ZMod G.p := (1, 1)
  let c₂ : ZMod G.p × ZMod G.p := ((G.g : ZMod G.p), 1)
  have hkey : ∀ (x : ℕ) (hx : x < G.p),
      (addCt c₁ c₂).2 * ((addCt c₁ c₂).1 ^ x)⁻¹ = 1 + ((G.g : ZMod G.p) ^ x)⁻¹ := by
    intro x hx
    let K := G.withSecret x hx
    have hc₁ : K.encryptEg 1 0 0 = c₁ := by
      rw [K.encryptEg_eq_elGamal]
      simp only [zpow_zero, Units.val_one, Int.cast_one, mul_one]
      rfl
    let M₂ : ℤ := (((G.g : ZMod G.p) ^ x)⁻¹.val : ℤ)
    have hM₂_cast : (M₂ : ZMod K.p) = K.publicKey⁻¹ := by
      rw [K.publicKey_eq]
      change (M₂ : ZMod G.p) = ((G.g : ZMod G.p) ^ x)⁻¹
      simp [M₂]
    have hc₂ : K.encryptEg M₂ 0 1 = c₂ := by
      let _ : Fact K.p.Prime := ⟨K.hp⟩
      rw [K.encryptEg_eq_elGamal]
      simp only [zpow_one, AHEEGroup.coe_gUnit, AHEEKey.coe_yUnit, hM₂_cast,
        mul_inv_cancel₀ K.publicKey_ne_zero]
      rfl
    have hspec := hadd x hx 1 M₂ 0 0 0 1
    rw [hc₁, hc₂] at hspec
    change (addCt c₁ c₂).2 * ((addCt c₁ c₂).1 ^ x)⁻¹ = ((1 + M₂ : ℤ) : ZMod G.p) at hspec
    have hM₂_G : (M₂ : ZMod G.p) = ((G.g : ZMod G.p) ^ x)⁻¹ := by
      simp [M₂]
    rw [Int.cast_add, Int.cast_one, hM₂_G] at hspec
    exact hspec
  have h0 := hkey 0 G.p_pos
  have h1 := hkey 1 G.hp.one_lt
  have h2 := hkey 2 hp2
  simp only [pow_zero, inv_one, mul_one] at h0
  have hb : (addCt c₁ c₂).2 = 2 := by
    simpa only [one_add_one_eq_two] using h0
  rw [hb, pow_one, pow_one] at h1
  rw [hb] at h2
  by_cases ha : (addCt c₁ c₂).1 = 0
  · rw [ha, inv_zero, mul_zero] at h1
    rw [ha, zero_pow (by decide : 2 ≠ 0), inv_zero, mul_zero] at h2
    have hginv : (G.g : ZMod G.p)⁻¹ = -1 := eq_neg_of_add_eq_zero_right h1.symm
    have hgsq : ((G.g : ZMod G.p) ^ 2)⁻¹ = 1 := by
      rw [← inv_pow, hginv, neg_one_sq]
    rw [hgsq, one_add_one_eq_two] at h2
    exact h2_ne_zero h2.symm
  · set u : ZMod G.p := (addCt c₁ c₂).1⁻¹
    set v : ZMod G.p := (G.g : ZMod G.p)⁻¹
    have hu2 : ((addCt c₁ c₂).1 ^ 2)⁻¹ = u ^ 2 := by rw [← inv_pow]
    have hv2 : ((G.g : ZMod G.p) ^ 2)⁻¹ = v ^ 2 := by rw [← inv_pow]
    rw [hu2, hv2] at h2
    have hsq : (1 - v) ^ 2 = 0 := by
      calc
        (1 - v) ^ 2 = 2 * (1 + v ^ 2) - (1 + v) ^ 2 := by ring
        _ = 2 * (2 * u ^ 2) - (2 * u) ^ 2 := by rw [← h1, ← h2]
        _ = 0 := by ring
    have hv1 : 1 - v = 0 := sq_eq_zero_iff.mp hsq
    have hv_eq : v = 1 := (sub_eq_zero.mp hv1).symm
    have hg1 : (G.g : ZMod G.p) = 1 := by
      have := congrArg (·⁻¹) hv_eq
      simpa only [v, inv_inv, inv_one] using this
    exact hg_ne_one hg1

/-- **Public-key-dependent additive homomorphism decides DDH with zero error**:
even if a ciphertext-addition procedure `addCt` is allowed to depend arbitrarily on the public
key `y = g ^ x`, as long as it outputs a ciphertext with nonzero first component decrypting to
`M₁ + M₂`, testing `(addCt (g ^ k, Z) (1, -1)).2 = 0` decides `Z = y ^ k` exactly. -/
theorem AHEEKey.additive_homomorphism_decides_ddh (K : AHEEKey)
    (addCt : (ZMod K.p × ZMod K.p) → (ZMod K.p × ZMod K.p) → (ZMod K.p × ZMod K.p))
    (hadd : ∀ (M₁ M₂ r₁ r₂ k₁ k₂ : ℤ),
      let c := addCt (K.encryptEg M₁ r₁ k₁) (K.encryptEg M₂ r₂ k₂)
      c.1 ≠ 0 ∧ K.decryptDg c = ((M₁ + M₂ : ℤ) : ZMod K.p))
    (k : ℤ) (Z : ZMod K.p) :
    (addCt (((K.gUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p), Z) (1, -1)).2 = 0 ↔
      Z = ((K.yUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p) := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  set yk : ZMod K.p := ((K.yUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p)
  have hyk_ne : yk ≠ 0 := Units.ne_zero _
  let M₁ : ℤ := ((Z * yk⁻¹).val : ℤ)
  have hM₁_cast : (M₁ : ZMod K.p) = Z * yk⁻¹ := by simp [M₁]
  have hc₁ : K.encryptEg M₁ 0 k = (((K.gUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p), Z) := by
    rw [K.encryptEg_eq_elGamal, hM₁_cast]
    refine Prod.ext rfl ?_
    calc
      yk * (Z * yk⁻¹) = Z * (yk * yk⁻¹) := by ring
      _ = Z := by rw [mul_inv_cancel₀ hyk_ne, mul_one]
  have hc₂ : K.encryptEg (-1) 0 0 = (1, -1) := by
    rw [K.encryptEg_eq_elGamal]
    simp
  obtain ⟨hc1_ne, hdec⟩ := hadd M₁ (-1) 0 0 k 0
  rw [hc₁, hc₂] at hc1_ne hdec
  set c := addCt (((K.gUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p), Z) (1, -1)
  have hcx_inv_ne : (c.1 ^ K.x)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero K.x hc1_ne)
  have hdec' : c.2 * (c.1 ^ K.x)⁻¹ = Z * yk⁻¹ - 1 := by
    rw [K.decryptDg_eq] at hdec
    simpa only [Int.cast_add, Int.cast_neg, Int.cast_one, hM₁_cast, sub_eq_add_neg] using hdec
  constructor
  · intro hc2
    rw [hc2, zero_mul] at hdec'
    have hmul : Z * yk⁻¹ = 1 := (sub_eq_zero.mp hdec'.symm)
    calc
      Z = Z * yk⁻¹ * yk := by rw [mul_assoc, inv_mul_cancel₀ hyk_ne, mul_one]
      _ = yk := by rw [hmul, one_mul]
  · intro hZ
    rw [hZ, mul_inv_cancel₀ hyk_ne, sub_self] at hdec'
    exact (mul_eq_zero.mp hdec').resolve_right hcx_inv_ne

/-! ### Table 1 Comparison Scheme Recalls via Upstream `CslibFrontier` (`paper.md:84-98`) -/

/-- **Table 1, Row 1 (`paper.md:89`)**: Paillier encryption is additively homomorphic, directly
recalling `Cslib.Crypto.Paillier.decrypt_addCiphertexts`. -/
theorem table1_paillier_additive_homomorphic
    {gen : ℕ → ProbComp BalancedModulus.Desc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (Paillier.keyGen gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (Paillier.encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (Paillier.encrypt n keys.1 m₂)).support) :
    Paillier.decrypt keys.2 (Paillier.addCiphertexts keys.1 ct₁ ct₂) =
      Turing.MultiTapeTM.encNat ((m₁ + m₂) % Turing.MultiTapeTM.ofBits keys.1) :=
  Paillier.decrypt_addCiphertexts hkeys hct₁ hct₂

/-- **Table 1, Row 2 (`paper.md:90`)**: textbook RSA (`Cslib.Crypto.rsaEval`) is multiplicatively
homomorphic modulo `N`. -/
theorem table1_rsa_multiplicative_homomorphic (N e m₁ m₂ : ℕ) :
    rsaEval N e (m₁ * m₂) = (rsaEval N e m₁ * rsaEval N e m₂) % N := by
  rw [rsaEval, rsaEval, rsaEval, mul_pow, Nat.mul_mod]

/-- **Table 1, Row 2 (`paper.md:90`)**: RSA decryption (`Cslib.Crypto.rsaInvert`) of a product of
RSA ciphertexts recovers `(m₁ * m₂) % N`. -/
theorem table1_rsa_decrypt_mul (desc : RSADesc) (m₁ m₂ : ℕ) :
    rsaInvert desc.modulus desc.d
      ((rsaEval desc.modulus desc.e m₁ * rsaEval desc.modulus desc.e m₂) % desc.modulus) =
      (m₁ * m₂) % desc.modulus := by
  rw [← table1_rsa_multiplicative_homomorphic]
  have hlt : (m₁ * m₂) % desc.modulus < desc.modulus := Nat.mod_lt _ desc.modulus_pos
  have heq : rsaEval desc.modulus desc.e (m₁ * m₂) =
      rsaEval desc.modulus desc.e ((m₁ * m₂) % desc.modulus) := by
    simp only [rsaEval, Nat.pow_mod, Nat.mod_mod]
  rw [heq, rsaInvert_rsaEval desc hlt]

/-- **Table 1, Row 3 (`paper.md:91`)**: ElGamal encryption over a prime-order group family
(`Cslib.Crypto.PrimeOrderGroupFamily`, e.g. `Cslib.Crypto.schnorrGroups`) is multiplicatively
homomorphic (written additively in `F.Carrier d`), directly recalling
`PrimeOrderGroupFamily.elGamalEncrypt_add` and
`PrimeOrderGroupFamily.elGamalDecrypt_elGamalEncrypt`. -/
theorem table1_elgamal_multiplicative_homomorphic (F : PrimeOrderGroupFamily) (d : F.Desc)
    (α β₁ β₂ : ZMod (F.order d)) (m₁ m₂ : F.Carrier d) :
    F.elGamalDecrypt d α
      (F.elGamalEncrypt d (α • F.generator d) m₁ β₁ +
        F.elGamalEncrypt d (α • F.generator d) m₂ β₂) =
      m₁ + m₂ := by
  rw [PrimeOrderGroupFamily.elGamalEncrypt_add, PrimeOrderGroupFamily.elGamalDecrypt_elGamalEncrypt]

end Papers.arxiv_2202_00250

end
