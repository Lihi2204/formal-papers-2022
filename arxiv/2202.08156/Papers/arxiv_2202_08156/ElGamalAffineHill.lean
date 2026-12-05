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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine-Hill Cipher, ElGamal Key Agreement, and Key-Space Cardinality

Formalizes Section 2 (Affine-Hill cipher, primitive roots modulo $n$, and ElGamal public-key
setup, key exchange, and key recovery) and Section 5 (general linear group key-space cardinality
over $\mathbb{F}_p$ and numerical lower bound at $p = 37$, $n = 50$) of Kalika Prasad, Hrishikesh
Mahato, and Munesh Kumari, *A novel public key cryptography based on generalized Lucas matrices*
(`5thLucasCryptography.tex`, `arXiv:2202.08156v1`).

## Main declarations

- **Affine-Hill cipher**: `Papers.arxiv_2202_08156.affineHillEncrypt`,
  `Papers.arxiv_2202_08156.affineHillEncrypt_def`,
  `Papers.arxiv_2202_08156.affineHillEncrypt_apply`,
  `Papers.arxiv_2202_08156.affineHillDecrypt`,
  `Papers.arxiv_2202_08156.affineHillDecrypt_def`,
  `Papers.arxiv_2202_08156.affineHillDecrypt_apply`,
  `Papers.arxiv_2202_08156.affineHillDecrypt_affineHillEncrypt`,
  `Papers.arxiv_2202_08156.affineHillEncrypt_affineHillDecrypt`,
  `Papers.arxiv_2202_08156.affineHillDecrypt_affineHillEncrypt_zmod`,
  `Papers.arxiv_2202_08156.affineHillEncrypt_affineHillDecrypt_zmod`,
  `Papers.arxiv_2202_08156.affineHillEquiv`,
  `Papers.arxiv_2202_08156.affineHillEquiv_apply`,
  `Papers.arxiv_2202_08156.affineHillEquiv_symm_apply`.
- **Primitive roots and ElGamal key agreement**:
  `Papers.arxiv_2202_08156.isPrimitiveRoot_zmod_iff`,
  `Papers.arxiv_2202_08156.isPrimitiveRoot_nat_iff_modEq`,
  `Papers.arxiv_2202_08156.primitiveRoot_pow_injOn`,
  `Papers.arxiv_2202_08156.primitiveRoot_coprime`,
  `Papers.arxiv_2202_08156.exists_primitiveRoot_zmod_iff`,
  `Papers.arxiv_2202_08156.ElGamalPublicKey`,
  `Papers.arxiv_2202_08156.ElGamalKeyPair`,
  `Papers.arxiv_2202_08156.mkElGamalPublicKey`,
  `Papers.arxiv_2202_08156.mkElGamalKeyPair`,
  `Papers.arxiv_2202_08156.elgamalSignature`,
  `Papers.arxiv_2202_08156.elgamalSenderSecret`,
  `Papers.arxiv_2202_08156.elgamalReceiverSecret`,
  `Papers.arxiv_2202_08156.elgamal_key_recovery`,
  `Papers.arxiv_2202_08156.elgamal_key_recovery_modEq`.
- **Key-space cardinality**: `Papers.arxiv_2202_08156.card_gl_zmod_eq_prod`,
  `Papers.arxiv_2202_08156.card_gl_zmod_eq_prod_desc`,
  `Papers.arxiv_2202_08156.pow_sub_pow_le_card_gl_zmod`,
  `Papers.arxiv_2202_08156.card_gl_zmod_ge_split`,
  `Papers.arxiv_2202_08156.card_gl_50_zmod_37_gt`.

## Source correspondence

- `5thLucasCryptography.tex`:
  - Section 2 (Equations (2.1)–(2.2)): `affineHillEncrypt`, `affineHillDecrypt`,
    `affineHillDecrypt_affineHillEncrypt`, `affineHillEncrypt_affineHillDecrypt`,
    `affineHillDecrypt_affineHillEncrypt_zmod`, `affineHillEncrypt_affineHillDecrypt_zmod`,
    `affineHillEquiv`.
  - Section 2.1 (Sections 2.1.1–2.1.3, Equation (2.3)): `isPrimitiveRoot_zmod_iff`,
    `isPrimitiveRoot_nat_iff_modEq`, `primitiveRoot_pow_injOn`, `primitiveRoot_coprime`,
    `exists_primitiveRoot_zmod_iff`, `ElGamalPublicKey`, `ElGamalKeyPair`,
    `mkElGamalPublicKey`, `mkElGamalKeyPair`, `elgamalSignature`, `elgamalSenderSecret`,
    `elgamalReceiverSecret`, `elgamal_key_recovery`, `elgamal_key_recovery_modEq`.
  - Section 4.2 (Examples 2–3): `isPrimitiveRoot_17_zmod_37`, `elgamal_example_key_recovery`,
    `affineHill_example_encrypt_decrypt`.
  - Section 5 (Equation (5.1)): `card_gl_zmod_eq_prod`, `card_gl_zmod_eq_prod_desc`,
    `card_gl_50_zmod_37_gt`.
-/

@[expose] public section

namespace Papers.arxiv_2202_08156

/-! ### 1. Affine-Hill Cipher -/

/-- Affine-Hill block cipher encryption over a commutative ring `R`: maps a row block vector
`x : Fin n → R` to `x K + B`. -/
def affineHillEncrypt {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (x : Fin n → R) : Fin n → R :=
  Matrix.vecMul x K + B

/-- Definitional unfolding of `affineHillEncrypt`. -/
theorem affineHillEncrypt_def {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (x : Fin n → R) :
    affineHillEncrypt K B x = Matrix.vecMul x K + B :=
  rfl

/-- Coordinate evaluation of `affineHillEncrypt`. -/
@[simp, grind =]
theorem affineHillEncrypt_apply {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (x : Fin n → R) (i : Fin n) :
    affineHillEncrypt K B x i = ∑ j : Fin n, x j * K j i + B i :=
  rfl

/-- Affine-Hill block cipher decryption over a commutative ring `R`: maps a ciphertext block vector
`y : Fin n → R` to `(y - B) K⁻¹`. -/
noncomputable def affineHillDecrypt {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (y : Fin n → R) : Fin n → R :=
  Matrix.vecMul (y - B) K⁻¹

/-- Definitional unfolding of `affineHillDecrypt`. -/
theorem affineHillDecrypt_def {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (y : Fin n → R) :
    affineHillDecrypt K B y = Matrix.vecMul (y - B) K⁻¹ :=
  rfl

/-- Coordinate evaluation of `affineHillDecrypt`. -/
@[simp, grind =]
theorem affineHillDecrypt_apply {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (y : Fin n → R) (i : Fin n) :
    affineHillDecrypt K B y i = ∑ j : Fin n, (y j - B j) * K⁻¹ j i :=
  rfl

/-- Left inversion of the Affine-Hill cipher over a commutative ring `R` when `K.det` is a unit. -/
theorem affineHillDecrypt_affineHillEncrypt {n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (B x : Fin n → R) :
    affineHillDecrypt K B (affineHillEncrypt K B x) = x := by
  rw [affineHillDecrypt_def, affineHillEncrypt_def, add_sub_cancel_right,
    Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv K hK, Matrix.vecMul_one]

/-- Right inversion of the Affine-Hill cipher over a commutative ring `R` when `K.det` is a
unit. -/
theorem affineHillEncrypt_affineHillDecrypt {n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (B y : Fin n → R) :
    affineHillEncrypt K B (affineHillDecrypt K B y) = y := by
  rw [affineHillEncrypt_def, affineHillDecrypt_def, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul K hK, Matrix.vecMul_one, sub_add_cancel]

private theorem isUnit_det_of_coprime_val {n p : ℕ} {K : Matrix (Fin n) (Fin n) (ZMod p)}
    (hK : Nat.Coprime K.det.val p) : IsUnit K.det := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact Int.isUnit_iff_natAbs_eq.mpr ((Nat.coprime_zero_right _).mp hK)
  · have : NeZero p := ⟨hp⟩
    rw [← ZMod.natCast_zmod_val K.det]
    exact (ZMod.isUnit_iff_coprime K.det.val p).mpr hK

/-- Left inversion of the Affine-Hill cipher modulo `p` when `gcd(det K, p) = 1`. -/
theorem affineHillDecrypt_affineHillEncrypt_zmod {n p : ℕ}
    {K : Matrix (Fin n) (Fin n) (ZMod p)} (hK : Nat.Coprime K.det.val p)
    (B x : Fin n → ZMod p) :
    affineHillDecrypt K B (affineHillEncrypt K B x) = x :=
  affineHillDecrypt_affineHillEncrypt (isUnit_det_of_coprime_val hK) B x

/-- Right inversion of the Affine-Hill cipher modulo `p` when `gcd(det K, p) = 1`. -/
theorem affineHillEncrypt_affineHillDecrypt_zmod {n p : ℕ}
    {K : Matrix (Fin n) (Fin n) (ZMod p)} (hK : Nat.Coprime K.det.val p)
    (B y : Fin n → ZMod p) :
    affineHillEncrypt K B (affineHillDecrypt K B y) = y :=
  affineHillEncrypt_affineHillDecrypt (isUnit_det_of_coprime_val hK) B y

/-- The Affine-Hill cipher with invertible key matrix `K : GL (Fin n) R` and shift vector `B`
as an equivalence on plaintext/ciphertext block vectors `Fin n → R`. -/
noncomputable def affineHillEquiv {n : ℕ} {R : Type*} [CommRing R]
    (K : GL (Fin n) R) (B : Fin n → R) : (Fin n → R) ≃ (Fin n → R) where
  toFun := affineHillEncrypt (K : Matrix (Fin n) (Fin n) R) B
  invFun := affineHillDecrypt (K : Matrix (Fin n) (Fin n) R) B
  left_inv := affineHillDecrypt_affineHillEncrypt (Matrix.isUnits_det_units K) B
  right_inv := affineHillEncrypt_affineHillDecrypt (Matrix.isUnits_det_units K) B

/-- Applying `affineHillEquiv` performs Affine-Hill encryption. -/
@[simp]
theorem affineHillEquiv_apply {n : ℕ} {R : Type*} [CommRing R]
    (K : GL (Fin n) R) (B x : Fin n → R) :
    affineHillEquiv K B x = affineHillEncrypt (K : Matrix (Fin n) (Fin n) R) B x :=
  rfl

/-- Applying `(affineHillEquiv K B).symm` performs Affine-Hill decryption. -/
@[simp]
theorem affineHillEquiv_symm_apply {n : ℕ} {R : Type*} [CommRing R]
    (K : GL (Fin n) R) (B y : Fin n → R) :
    (affineHillEquiv K B).symm y = affineHillDecrypt (K : Matrix (Fin n) (Fin n) R) B y :=
  rfl

/-! ### 2. Primitive Roots and ElGamal Key Agreement -/

/-- For `n > 0`, an element `α : ZMod n` is a primitive `φ(n)`-th root of unity if and only if
`α ^ φ(n) = 1` and `α ^ r ≠ 1` for all `1 ≤ r < φ(n)`. -/
theorem isPrimitiveRoot_zmod_iff {n : ℕ} (hn : 0 < n) (α : ZMod n) :
    IsPrimitiveRoot α (Nat.totient n) ↔
      α ^ Nat.totient n = 1 ∧ ∀ r : ℕ, 1 ≤ r → r < Nat.totient n → α ^ r ≠ 1 := by
  have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr hn
  refine ⟨fun h => ⟨h.pow_eq_one, fun r hr1 hr2 => h.pow_ne_one_of_pos_of_lt (by omega) hr2⟩, ?_⟩
  rintro ⟨hpow, hlt⟩
  exact IsPrimitiveRoot.mk_of_lt α hpos hpow fun r hr0 hr => hlt r hr0 hr

/-- Congruence formulation of primitive roots modulo `n > 0`: `α` is a primitive root modulo `n`
if and only if `α ^ φ(n) ≡ 1 [MOD n]` and `α ^ r ≢ 1 [MOD n]` for all `1 ≤ r < φ(n)`. -/
theorem isPrimitiveRoot_nat_iff_modEq {n : ℕ} (hn : 0 < n) (α : ℕ) :
    IsPrimitiveRoot (α : ZMod n) (Nat.totient n) ↔
      α ^ Nat.totient n ≡ 1 [MOD n] ∧
        ∀ r : ℕ, 1 ≤ r → r < Nat.totient n → ¬ (α ^ r ≡ 1 [MOD n]) := by
  rw [isPrimitiveRoot_zmod_iff hn (α : ZMod n)]
  have hcast : ∀ k : ℕ, (α : ZMod n) ^ k = 1 ↔ α ^ k ≡ 1 [MOD n] := by
    intro k
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  simp_rw [ne_eq, hcast]

/-- If `α : ZMod n` is a primitive root modulo `n`, then the powers `α ^ 1, α ^ 2, ..., α ^ φ(n)`
are pairwise distinct, i.e. `k ↦ α ^ k` is injective on `Finset.Icc 1 (Nat.totient n)`. -/
theorem primitiveRoot_pow_injOn {n : ℕ} {α : ZMod n}
    (hα : IsPrimitiveRoot α (Nat.totient n)) :
    Set.InjOn (fun k : ℕ => α ^ k) (Finset.Icc 1 (Nat.totient n)) := by
  intro x hx y hy hxy
  dsimp only at hxy
  simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
  have hk : Nat.totient n ≠ 0 := by omega
  have hu : IsUnit α := hα.isUnit hk
  have hxy' : α ^ (x - 1) = α ^ (y - 1) := hu.mul_right_cancel <| by
    rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel hx.1, Nat.sub_add_cancel hy.1, hxy]
  have hsub : x - 1 = y - 1 := hα.pow_inj (by omega) (by omega) hxy'
  omega

/-- Every primitive root `α` modulo `n > 0` is coprime to `n`. -/
theorem primitiveRoot_coprime {n : ℕ} (hn : 0 < n) {α : ℕ}
    (hα : IsPrimitiveRoot (α : ZMod n) (Nat.totient n)) : Nat.Coprime α n :=
  (ZMod.isUnit_iff_coprime α n).mp (hα.isUnit (Nat.totient_pos.mpr hn).ne')

private theorem isCyclic_units_iff_exists_primitiveRoot {n : ℕ} (hn : 1 ≤ n) :
    IsCyclic (ZMod n)ˣ ↔ ∃ α : ℕ, IsPrimitiveRoot (α : ZMod n) (Nat.totient n) := by
  have : NeZero n := ⟨by omega⟩
  have hcard : Nat.card (ZMod n)ˣ = Nat.totient n := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [isCyclic_iff_exists_orderOf_eq_natCard, hcard]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u : ZMod n).val, ?_⟩
    rw [ZMod.natCast_zmod_val, IsPrimitiveRoot.coe_units_iff, ← hu]
    exact ⟨pow_orderOf_eq_one u, fun _ => orderOf_dvd_of_pow_eq_one⟩
  · rintro ⟨α, hα⟩
    have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr hn
    let u : (ZMod n)ˣ := (hα.isUnit hpos.ne').unit
    have hu : IsPrimitiveRoot u (Nat.totient n) := by
      rw [← IsPrimitiveRoot.coe_units_iff]
      simpa [u] using hα
    refine ⟨u, Nat.dvd_antisymm ?_ ?_⟩
    · exact orderOf_dvd_of_pow_eq_one hu.pow_eq_one
    · exact hu.dvd_of_pow_eq_one (orderOf u) (pow_orderOf_eq_one u)

/-- Gauss's primitive root classification: for `1 ≤ n`, a primitive root modulo `n` exists if
and only if `n` is `1`, `2`, `4`, `p ^ k`, or `2 * p ^ k` for an odd prime `p` and `1 ≤ k`. -/
theorem exists_primitiveRoot_zmod_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ α : ℕ, IsPrimitiveRoot (α : ZMod n) (Nat.totient n)) ↔
      n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ p k : ℕ, Nat.Prime p ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k) := by
  rw [← isCyclic_units_iff_exists_primitiveRoot hn, ZMod.isCyclic_units_iff]
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

/-- ElGamal public key `(e₁, e₂)` modulo `p`, where `e₁ = α` and `e₂ = α ^ d`. -/
@[ext]
structure ElGamalPublicKey (p : ℕ) where
  /-- Public base element `e₁ = α` in `ZMod p`. -/
  e₁ : ZMod p
  /-- Public power element `e₂ = α ^ d` in `ZMod p`. -/
  e₂ : ZMod p
  deriving DecidableEq, Repr

/-- ElGamal key pair `(d, pk)` modulo `p` combining the secret exponent `d` and public key `pk`. -/
@[ext]
structure ElGamalKeyPair (p : ℕ) where
  /-- Receiver's secret exponent `d`. -/
  secretKey : ℕ
  /-- Receiver's public key `(e₁, e₂)`. -/
  publicKey : ElGamalPublicKey p
  deriving DecidableEq, Repr

/-- Construct an ElGamal public key `(α, α ^ d)` modulo `p`. -/
def mkElGamalPublicKey (p : ℕ) (α : ZMod p) (d : ℕ) : ElGamalPublicKey p :=
  ⟨α, α ^ d⟩

/-- Definitional unfolding of `mkElGamalPublicKey`. -/
theorem mkElGamalPublicKey_def (p : ℕ) (α : ZMod p) (d : ℕ) :
    mkElGamalPublicKey p α d = ⟨α, α ^ d⟩ :=
  rfl

/-- First component of `mkElGamalPublicKey p α d`. -/
@[simp, grind =]
theorem mkElGamalPublicKey_e₁ (p : ℕ) (α : ZMod p) (d : ℕ) :
    (mkElGamalPublicKey p α d).e₁ = α :=
  rfl

/-- Second component of `mkElGamalPublicKey p α d`. -/
@[simp, grind =]
theorem mkElGamalPublicKey_e₂ (p : ℕ) (α : ZMod p) (d : ℕ) :
    (mkElGamalPublicKey p α d).e₂ = α ^ d :=
  rfl

/-- Construct an ElGamal key pair `(d, (α, α ^ d))` modulo `p`. -/
def mkElGamalKeyPair (p : ℕ) (α : ZMod p) (d : ℕ) : ElGamalKeyPair p :=
  ⟨d, mkElGamalPublicKey p α d⟩

/-- Definitional unfolding of `mkElGamalKeyPair`. -/
theorem mkElGamalKeyPair_def (p : ℕ) (α : ZMod p) (d : ℕ) :
    mkElGamalKeyPair p α d = ⟨d, mkElGamalPublicKey p α d⟩ :=
  rfl

/-- Secret exponent of `mkElGamalKeyPair p α d`. -/
@[simp, grind =]
theorem mkElGamalKeyPair_secretKey (p : ℕ) (α : ZMod p) (d : ℕ) :
    (mkElGamalKeyPair p α d).secretKey = d :=
  rfl

/-- Public key of `mkElGamalKeyPair p α d`. -/
@[simp, grind =]
theorem mkElGamalKeyPair_publicKey (p : ℕ) (α : ZMod p) (d : ℕ) :
    (mkElGamalKeyPair p α d).publicKey = mkElGamalPublicKey p α d :=
  rfl

/-- Ephemeral ElGamal signature element `s = e₁ ^ e` sent by Alice. -/
def elgamalSignature {p : ℕ} (pk : ElGamalPublicKey p) (e : ℕ) : ZMod p :=
  pk.e₁ ^ e

/-- Definitional unfolding of `elgamalSignature`. -/
@[simp, grind =]
theorem elgamalSignature_def {p : ℕ} (pk : ElGamalPublicKey p) (e : ℕ) :
    elgamalSignature pk e = pk.e₁ ^ e :=
  rfl

/-- Ephemeral shared secret `λ = e₂ ^ e` computed by Alice from Bob's public key. -/
def elgamalSenderSecret {p : ℕ} (pk : ElGamalPublicKey p) (e : ℕ) : ZMod p :=
  pk.e₂ ^ e

/-- Definitional unfolding of `elgamalSenderSecret`. -/
@[simp, grind =]
theorem elgamalSenderSecret_def {p : ℕ} (pk : ElGamalPublicKey p) (e : ℕ) :
    elgamalSenderSecret pk e = pk.e₂ ^ e :=
  rfl

/-- Shared secret `s ^ d` recovered by Bob from Alice's signature `s` and his secret key `d`. -/
def elgamalReceiverSecret {p : ℕ} (s : ZMod p) (d : ℕ) : ZMod p :=
  s ^ d

/-- Definitional unfolding of `elgamalReceiverSecret`. -/
@[simp, grind =]
theorem elgamalReceiverSecret_def {p : ℕ} (s : ZMod p) (d : ℕ) :
    elgamalReceiverSecret s d = s ^ d :=
  rfl

/-- Key recovery by Bob: raising Alice's ephemeral signature `s = α ^ e` to Bob's secret key `d`
recovers Alice's ephemeral shared secret `λ = (α ^ d) ^ e` in `ZMod p`. -/
theorem elgamal_key_recovery (p : ℕ) (α : ZMod p) (d e : ℕ) :
    elgamalReceiverSecret (elgamalSignature (mkElGamalPublicKey p α d) e) d =
      elgamalSenderSecret (mkElGamalPublicKey p α d) e := by
  simp [← pow_mul, mul_comm]

/-- Key recovery by Bob in `ElGamalKeyPair` form. -/
theorem elgamal_key_recovery_keyPair (p : ℕ) (α : ZMod p) (d e : ℕ) :
    let kp := mkElGamalKeyPair p α d
    elgamalReceiverSecret (elgamalSignature kp.publicKey e) kp.secretKey =
      elgamalSenderSecret kp.publicKey e :=
  elgamal_key_recovery p α d e

/-- Natural-number congruence form of ElGamal key recovery modulo `p`: `(α ^ e) ^ d ≡ (α ^ d) ^ e
[MOD p]`. -/
theorem elgamal_key_recovery_modEq (p α d e : ℕ) :
    (α ^ e) ^ d ≡ (α ^ d) ^ e [MOD p] := by
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Natural-number congruence form of ElGamal key recovery from reduced signature `s ≡ α ^ e` and
public key `e₂ ≡ α ^ d` modulo `p`. -/
theorem elgamal_key_recovery_modEq_of_modEq {p α d e s e₂ : ℕ}
    (hs : s ≡ α ^ e [MOD p]) (he₂ : e₂ ≡ α ^ d [MOD p]) :
    s ^ d ≡ e₂ ^ e [MOD p] :=
  (hs.pow d).trans ((elgamal_key_recovery_modEq p α d e).trans (he₂.pow e).symm)

/-! ### 3. Key-Space Cardinality -/

/-- Cardinality of `GL (Fin n) (ZMod p)` for a prime `p`:
`|GL_n(F_p)| = ∏ i : Fin n, (p ^ n - p ^ i)`. -/
theorem card_gl_zmod_eq_prod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  simpa [ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod p) n

/-- Descending-order product formula for `|GL_n(F_p)|`:
`|GL_n(F_p)| = (p ^ n - p ^ (n - 1)) (p ^ n - p ^ (n - 2)) ⋯ (p ^ n - 1)`. -/
theorem card_gl_zmod_eq_prod_desc (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (GL (Fin n) (ZMod p)) =
      ∏ k ∈ Finset.range n, (p ^ n - p ^ (n - 1 - k)) := by
  rw [card_gl_zmod_eq_prod, Fin.prod_univ_eq_prod_range (fun i : ℕ => p ^ n - p ^ i),
    ← Finset.prod_range_reflect (fun i : ℕ => p ^ n - p ^ i) n]

/-- Coarse lower bound `((p - 1) * p ^ (n - 1)) ^ n ≤ |GL_n(F_p)|` for prime `p` and `1 ≤ n`. -/
theorem pow_sub_pow_le_card_gl_zmod (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    ((p - 1) * p ^ (n - 1)) ^ n ≤ Nat.card (GL (Fin n) (ZMod p)) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [card_gl_zmod_eq_prod, Fin.prod_univ_eq_prod_range (fun i : ℕ => p ^ n - p ^ i)]
  have hterm : ∀ i ∈ Finset.range n, (p - 1) * p ^ (n - 1) ≤ p ^ n - p ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hpow : p ^ i ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp (by omega)
    have hsplit : (p - 1) * p ^ (n - 1) = p ^ n - p ^ (n - 1) := by
      conv_rhs => lhs; rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [Nat.mul_sub_right_distrib, one_mul, mul_comm]
    omega
  calc
    ((p - 1) * p ^ (n - 1)) ^ n
        = ∏ _i ∈ Finset.range n, ((p - 1) * p ^ (n - 1)) := by
          rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range n, (p ^ n - p ^ i) :=
          Finset.prod_le_prod hterm

/-- Split lower bound for `|GL_n(F_p)|` at index `m + 1 ≤ n`: bounds the first `m + 1` factors
by `p ^ n - p ^ m = (p ^ (n - m) - 1) * p ^ m` while keeping the remaining top factors exact. -/
theorem card_gl_zmod_ge_split (p : ℕ) [Fact p.Prime] (n m : ℕ) (hm : m + 1 ≤ n) :
    ((p ^ (n - m) - 1) * p ^ m) ^ (m + 1) * ∏ i ∈ Finset.Ico (m + 1) n, (p ^ n - p ^ i) ≤
      Nat.card (GL (Fin n) (ZMod p)) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [card_gl_zmod_eq_prod, Fin.prod_univ_eq_prod_range (fun i : ℕ => p ^ n - p ^ i),
    ← Finset.prod_range_mul_prod_Ico _ hm]
  refine Nat.mul_le_mul_right _ ?_
  have hterm : ∀ i ∈ Finset.range (m + 1), (p ^ (n - m) - 1) * p ^ m ≤ p ^ n - p ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hpow : p ^ i ≤ p ^ m := Nat.pow_le_pow_right hp (by omega)
    have hsplit : (p ^ (n - m) - 1) * p ^ m = p ^ n - p ^ m := by
      rw [Nat.mul_sub_right_distrib, one_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
    omega
  calc
    ((p ^ (n - m) - 1) * p ^ m) ^ (m + 1)
        = ∏ _i ∈ Finset.range (m + 1), ((p ^ (n - m) - 1) * p ^ m) := by
          rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range (m + 1), (p ^ n - p ^ i) :=
          Finset.prod_le_prod hterm

/-- Numerical key-space lower bound at `p = 37` and `n = 50`:
`|GL_50(F_37)| > 3 * 10 ^ 3920` (approximately `3.105 * 10 ^ 3920`). -/
theorem card_gl_50_zmod_37_gt :
    3 * 10 ^ 3920 < Nat.card (GL (Fin 50) (ZMod 37)) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hge := card_gl_zmod_ge_split 37 50 47 (by norm_num)
  have hIco : ∏ i ∈ Finset.Ico 48 50, (37 ^ 50 - 37 ^ i) =
      (37 ^ 50 - 37 ^ 48) * (37 ^ 50 - 37 ^ 49) := by
    rw [Finset.prod_Ico_succ_top (by norm_num), Finset.prod_Ico_succ_top (by norm_num),
      Finset.Ico_self, Finset.prod_empty, one_mul]
  rw [hIco] at hge
  have h1 : 25709057 * 10 ^ 71 ≤ 37 ^ 50 := by norm_num
  have h1_pow : 25709057 ^ 47 * (10 ^ 71) ^ 47 ≤ (37 ^ 50) ^ 47 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h1 47
  have h2 : 3 * (10 ^ 200 * 10 ^ 200 * 10 ^ 183) <
      50652 ^ 48 * 1368 * 36 * 37 ^ 3 * 25709057 ^ 47 := by norm_num
  have h3 : 37 ^ (50 - 47) - 1 = 50652 := by norm_num
  have h4 : 37 ^ 50 - 37 ^ 48 = 1368 * 37 ^ 48 := by norm_num
  have h5 : 37 ^ 50 - 37 ^ 49 = 36 * 37 ^ 49 := by norm_num
  have hpow10 : 10 ^ 3920 = 10 ^ 200 * 10 ^ 200 * 10 ^ 183 * (10 ^ 71) ^ 47 := by
    generalize (10 : ℕ) = y
    ring
  have hpow37 : 50652 ^ 48 * 1368 * 36 * 37 ^ 3 * (37 ^ 50) ^ 47 =
      (50652 * 37 ^ 47) ^ (47 + 1) * ((1368 * 37 ^ 48) * (36 * 37 ^ 49)) := by
    generalize (37 : ℕ) = x
    ring
  have hlt : 3 * 10 ^ 3920 <
      ((37 ^ (50 - 47) - 1) * 37 ^ 47) ^ (47 + 1) *
        ((37 ^ 50 - 37 ^ 48) * (37 ^ 50 - 37 ^ 49)) := by
    calc
      3 * 10 ^ 3920
          = 3 * (10 ^ 200 * 10 ^ 200 * 10 ^ 183) * (10 ^ 71) ^ 47 := by
            rw [hpow10]
            simp only [mul_assoc]
      _ < (50652 ^ 48 * 1368 * 36 * 37 ^ 3 * 25709057 ^ 47) * (10 ^ 71) ^ 47 :=
            Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (Nat.pow_pos (by omega)))
      _ = 50652 ^ 48 * 1368 * 36 * 37 ^ 3 * (25709057 ^ 47 * (10 ^ 71) ^ 47) := by
            simp only [mul_assoc]
      _ ≤ 50652 ^ 48 * 1368 * 36 * 37 ^ 3 * (37 ^ 50) ^ 47 :=
            Nat.mul_le_mul_left _ h1_pow
      _ = (50652 * 37 ^ 47) ^ (47 + 1) * ((1368 * 37 ^ 48) * (36 * 37 ^ 49)) := hpow37
      _ = ((37 ^ (50 - 47) - 1) * 37 ^ 47) ^ (47 + 1) *
            ((37 ^ 50 - 37 ^ 48) * (37 ^ 50 - 37 ^ 49)) := by rw [h3, h4, h5]
  exact lt_of_lt_of_le hlt hge

/-! ### 4. Concrete Benchmark Witnesses -/

/-- Witness that `17` is a primitive root modulo `37`. -/
theorem isPrimitiveRoot_17_zmod_37 :
    IsPrimitiveRoot (17 : ZMod 37) (Nat.totient 37) := by
  rw [isPrimitiveRoot_zmod_iff (by decide : 0 < 37) (17 : ZMod 37)]
  have htot : Nat.totient 37 = 36 := by decide
  rw [htot]
  refine ⟨by decide, fun r hr1 hr2 => ?_⟩
  interval_cases r <;> decide

/-- Concrete ElGamal key-setup and key-recovery witness at `p = 37`, `α = 17`, `d = 10`, `e = 23`:
public key `(17, 28)`, ephemeral signature `18`, and shared secret `3`. -/
theorem elgamal_example_key_recovery :
    let pk := mkElGamalPublicKey 37 (17 : ZMod 37) 10
    pk = ⟨17, 28⟩ ∧
      elgamalSignature pk 23 = 18 ∧
      elgamalSenderSecret pk 23 = 3 ∧
      elgamalReceiverSecret (elgamalSignature pk 23) 10 = 3 := by
  decide

/-- Concrete Affine-Hill encryption and decryption witness over `ZMod 37` on the first plaintext
block `[13, 14, 1]` with key matrix `[[9, 17, 35], [35, 11, 19], [19, 16, 29]]` and shift
vector `[7, 11, 21]`, producing ciphertext block `[4, 32, 31]` and recovering `[13, 14, 1]`. -/
theorem affineHill_example_encrypt_decrypt :
    let K : Matrix (Fin 3) (Fin 3) (ZMod 37) := Matrix.of fun i j =>
      match i, j with
      | 0, 0 => 9 | 0, 1 => 17 | 0, 2 => 35
      | 1, 0 => 35 | 1, 1 => 11 | 1, 2 => 19
      | 2, 0 => 19 | 2, 1 => 16 | 2, 2 => 29
    let B : Fin 3 → ZMod 37 := fun | 0 => 7 | 1 => 11 | 2 => 21
    let p₁ : Fin 3 → ZMod 37 := fun | 0 => 13 | 1 => 14 | 2 => 1
    let c₁ : Fin 3 → ZMod 37 := fun | 0 => 4 | 1 => 32 | 2 => 31
    Nat.Coprime K.det.val 37 ∧
      affineHillEncrypt K B p₁ = c₁ ∧
      affineHillDecrypt K B c₁ = p₁ := by
  intro K B p₁ c₁
  have hcop : Nat.Coprime K.det.val 37 := by decide
  have henc : affineHillEncrypt K B p₁ = c₁ := by
    ext i
    fin_cases i <;> decide
  refine ⟨hcop, henc, ?_⟩
  rw [← henc]
  exact affineHillDecrypt_affineHillEncrypt_zmod hcop B p₁

end Papers.arxiv_2202_08156
