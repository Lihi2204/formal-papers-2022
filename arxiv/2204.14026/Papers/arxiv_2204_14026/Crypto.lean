module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernandez-Hernandez, Simon Cancela,
   Rafael Terris-Gallego, Gonzalo Seco-Granados, José A. López-Salcedo, C. O'Driscoll, J.
   Winkel, A. Dalla Chiara, C. Sarto, Vincent Rijmen, Daniel Blonski, Javier de Blas,
   "Semi-Assisted Signal Authentication Based on Galileo ACAS", arXiv:2204.14026v3,
   https://arxiv.org/abs/2204.14026. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.CBCMode
public import CslibFrontier.Crypto.Computational.Encryption.OFBMode
public import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2204_14026.AES256

import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cryptographic Operations for Galileo ACAS Semi-Assisted Authentication

Formalizes the cryptographic operations described in Section "Cryptographic Operations"
(Equations (1)–(7)) of *Semi-Assisted Signal Authentication Based on Galileo ACAS*
(`arXiv:2204.14026v3`), instantiated concretely with `CslibFrontier`'s FIPS 180-4 SHA-256
(`Cslib.Crypto.SHA2.sha256`), concrete FIPS-197 AES-256 (`aes256`), big-endian byte/bit strings
(`Cslib.Crypto.FixedBytes`, `Cslib.BitString`), and symmetric block-cipher modes of operation
(`Cslib.Crypto.ofbEncryptBlocks`, `Cslib.Crypto.cbcEncryptBlocks`, `Cslib.Crypto.cbcDecryptBlocks`).

## Main definitions

* `Papers.arxiv_2204_14026.fixedBytesBitStringEquiv`, `fixedBytesToNatBE`: big-endian bijections
  between `FixedBytes n`, `BitString (8 * n)`, and `ℕ`.
* `Papers.arxiv_2204_14026.aes256`: concrete FIPS-197 AES-256 keyed permutation
  `FixedBytes 32 → Equiv.Perm (BitString 128)`.
* `Papers.arxiv_2204_14026.recsDecryptionKey`, `slrecsDecryptionKey`: SHA-256 RECS decryption
  key derivation `K'_j = SHA256(K_j)` and Slow-RECS offset indexing (Eq. (1)).
* `Papers.arxiv_2204_14026.ivPlaintext`, `acasIV`, `acasIVBits`: 128-bit GST plaintext padding
  `P_j = (GST_{SF,j} | 0^96)` (Eq. (4)) and truncated SHA-256 initialization vector
  `IV = trunc(128, SHA256(P_j))` (Eq. (3)).
* `Papers.arxiv_2204_14026.randomizationCiphertext`, `acasRandomizationCiphertext`: OFB-mode
  zero-plaintext ciphertext block stream `(C_1, ..., C_N) = AES256_OFB(K'_{j+SLRECS}, 0, IV)`
  (Eq. (2)).
* `Papers.arxiv_2204_14026.randAllocationEquiv`, `randByteAt`, `randomDelayPeriods`,
  `randomDelayMs`, `randomDelaySeconds`: 48-byte-per-epoch randomization byte allocation (Eq. (5))
  and modulo random delay `Δτ_i^k = B_i^k mod (Δτ_MAX + 1)` in 8-ms periods (Eq. (6)).
* `Papers.arxiv_2204_14026.encryptRECS`, `decryptRECS`, `acasEncryptRECS`, `acasDecryptRECS`:
  concrete AES-256 CBC-mode RECS encryption and decryption (Eq. (7)).
* `Papers.arxiv_2204_14026.acasCbcOneTimeGame`, `acasOfbOneTimeGame`, `idealBlocksGame`,
  `acasSharedKeyCrossModeTest`: deterministic-IV and shared-key security experiments and test.

## Main results

* `acasIVBits_eq_fstBits`: `acasIVBits` equals the 128 MSBs (`BitString.fstBits`) of the 256-bit
  SHA-256 digest of `ivPlaintext`.
* `randomizationCiphertext_eq_ofbChain`, `randomizationCiphertext_eq_cbc_zero`: OFB encryption of
  `N` all-zero blocks equals the raw OFB keystream chain and zero-block CBC encryption.
* `randAllocationEquiv`, `randBlockIndex_eq5_matches`: bijectivity of byte allocation across
  RECS positions and 48 SVID slots, plus verification of Eq. (5) indexing (noting the typographical
  `C_8` for `C_11` at `paper.md:131`).
* `randomDelayPeriods_le`, `uniform_randomDelayPeriods_iff`: exact range bound and modulo-bias
  uniformity characterization `(Δτ_MAX + 1) ∣ 256`.
* `acasDecryptRECS_acasEncryptRECS`: full system-to-receiver ECS recovery round-trip under
  concrete FIPS-197 AES-256.
* `acas_cbc_cpa_advantage_le`, `acas_ofb_cpa_advantage_le`,
  `acas_randomizationCiphertext_prg_advantage_le`: one-time deterministic-IV (`acasIVBits gst`)
  semantic security and PRG bounds under concrete `aes256`.
* `acas_deterministicIV_cbc_cpa_advantage_eq_one`, `acas_ofb_sameIV_reuse_advantage_eq`,
  `acas_sharedKey_ofb_cbc_distinguisher_eq_one`: exact advantage-1 (and `1 - 2⁻¹²⁸`) breaks when
  deterministic `acasIVBits` or the shared key `K'_{j+SLRECS}` is reused across messages or across
  OFB (Eq. (2)) and CBC (Eq. (7)).
-/

public section

namespace Papers.arxiv_2204_14026

open Cslib Cslib.Crypto Cslib.BitString Cslib.Probability
open scoped ENNReal NNReal

/-! ### Big-endian byte/bit-string and natural-number bridges -/

/-- Convert `n` bytes (`FixedBytes n`) to an `8 * n`-bit string in big-endian bit order. -/
def fixedBytesToBitString {n : ℕ} (x : FixedBytes n) : BitString (8 * n) :=
  fun i => (bytesToBitsBE x.toList).get ⟨i.val, by simp⟩

/-- Convert an `8 * n`-bit string to `n` bytes (`FixedBytes n`) in big-endian bit order. -/
def bitStringToFixedBytes {n : ℕ} (b : BitString (8 * n)) : FixedBytes n :=
  bitsToFixedBytesBE n (List.ofFn b)

/-- Big-endian unsigned integer value of an `n`-byte array (`FixedBytes n`). -/
def fixedBytesToNatBE {n : ℕ} (x : FixedBytes n) : ℕ :=
  ∑ i : Fin n, (x i).val * 2 ^ (8 * (n - 1 - i.val))

private theorem fixedBytesToNatBE_succ {n : ℕ} (x : FixedBytes (n + 1)) :
    fixedBytesToNatBE x =
      (x 0).val * 2 ^ (8 * n) + fixedBytesToNatBE (fun i : Fin n => x i.succ) := by
  unfold fixedBytesToNatBE
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.val_succ, Nat.add_sub_cancel]
  rw [show n - (i.val + 1) = n - 1 - i.val by omega]

private theorem binaryValue_append (u v : List Bool) :
    binaryValue (u ++ v) = binaryValue u * 2 ^ v.length + binaryValue v := by
  induction v using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton v b ih =>
    rw [← List.append_assoc, binaryValue_snoc, ih, binaryValue_snoc,
      List.length_append, List.length_singleton, Nat.pow_succ]
    ring

private theorem binaryValue_bytesToBitsBE :
    ∀ {n : ℕ} (x : FixedBytes n), binaryValue (bytesToBitsBE x.toList) = fixedBytesToNatBE x
  | 0, x => by
    have hx : x.toList = [] := List.length_eq_zero_iff.mp (FixedBytes.length_toList x)
    have hsum : fixedBytesToNatBE x = 0 := Fintype.sum_empty _
    rw [hx, hsum]
    rfl
  | n + 1, x => by
    let tail : FixedBytes n := fun i => x i.succ
    have hx : x.toList = x 0 :: tail.toList := by
      simp only [FixedBytes.toList, List.ofFn_succ, tail]
    have hbits : bytesToBitsBE x.toList = byteBitsBE (x 0) ++ bytesToBitsBE tail.toList := by
      rw [hx]; rfl
    rw [hbits, binaryValue_append, length_bytesToBitsBE, FixedBytes.length_toList,
      binaryValue_bytesToBitsBE tail, byteBitsBE, binaryValue_binaryWord,
      fixedBytesToNatBE_succ]

/-- Decoding `natToFixedBytesBE n value` via `fixedBytesToNatBE` recovers `value % 2 ^ (8 * n)`. -/
theorem fixedBytesToNatBE_natToFixedBytesBE (n value : ℕ) :
    fixedBytesToNatBE (natToFixedBytesBE n value) = value % 2 ^ (8 * n) := by
  rw [← binaryValue_bytesToBitsBE, bytesToBitsBE_natToFixedBytesBE, binaryValue_binaryWord]

private theorem bytesToBitsBE_append (X Y : List Byte) :
    bytesToBitsBE (X ++ Y) = bytesToBitsBE X ++ bytesToBitsBE Y := by
  induction X with
  | nil => rfl
  | cons x xs ih => simp [bytesToBitsBE, ih, List.append_assoc]

private theorem bytesToBitsBE_injective_of_length_eq {X Y : List Byte}
    (hlen : X.length = Y.length) (h : bytesToBitsBE X = bytesToBitsBE Y) : X = Y := by
  induction X generalizing Y with
  | nil =>
    exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons x xs ih =>
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [bytesToBitsBE] at h
    have h8 : (byteBitsBE x).length = (byteBitsBE y).length := by
      have hx : (bytesToBitsBE [x]).length = 8 := by simp
      have hy : (bytesToBitsBE [y]).length = 8 := by simp
      simp only [bytesToBitsBE, List.append_nil] at hx hy
      omega
    have hpair := List.append_inj h h8
    have hxy : x = y := by
      have := congrArg byteOfBitsBE hpair.1
      simpa using this
    exact congrArg₂ List.cons hxy (ih hlen hpair.2)

/-- Converting `FixedBytes n` to `BitString (8 * n)` and back recovers the byte array. -/
@[simp]
theorem bitStringToFixedBytes_fixedBytesToBitString {n : ℕ} (x : FixedBytes n) :
    bitStringToFixedBytes (fixedBytesToBitString x) = x := by
  have hof : List.ofFn (fixedBytesToBitString x) = bytesToBitsBE x.toList := by
    refine List.ext_get (by simp) fun i h₁ h₂ => ?_
    simp [fixedBytesToBitString]
  have hbits : bytesToBitsBE (bitStringToFixedBytes (fixedBytesToBitString x)).toList =
      bytesToBitsBE x.toList := by
    rw [bitStringToFixedBytes, hof]
    exact bytesToBitsBE_bitsToFixedBytesBE n (bytesToBitsBE x.toList) (by simp)
  have hlist : (bitStringToFixedBytes (fixedBytesToBitString x)).toList = x.toList :=
    bytesToBitsBE_injective_of_length_eq (by simp) hbits
  exact List.ofFn_injective hlist

/-- Converting `BitString (8 * n)` to `FixedBytes n` and back recovers the bit string. -/
@[simp]
theorem fixedBytesToBitString_bitStringToFixedBytes {n : ℕ} (b : BitString (8 * n)) :
    fixedBytesToBitString (bitStringToFixedBytes b) = b := by
  funext i
  have hbits : bytesToBitsBE (bitStringToFixedBytes b).toList = List.ofFn b := by
    rw [bitStringToFixedBytes]
    exact bytesToBitsBE_bitsToFixedBytesBE n (List.ofFn b) (by simp)
  simp [fixedBytesToBitString, hbits]

/-- Big-endian equivalence between `n`-byte arrays and `8 * n`-bit strings. -/
def fixedBytesBitStringEquiv (n : ℕ) : FixedBytes n ≃ BitString (8 * n) where
  toFun := fixedBytesToBitString
  invFun := bitStringToFixedBytes
  left_inv := bitStringToFixedBytes_fixedBytesToBitString
  right_inv := fixedBytesToBitString_bitStringToFixedBytes

/-- Forward evaluation of `fixedBytesBitStringEquiv`. -/
@[simp]
theorem fixedBytesBitStringEquiv_apply {n : ℕ} (x : FixedBytes n) :
    fixedBytesBitStringEquiv n x = fixedBytesToBitString x := by rfl

/-- Inverse evaluation of `fixedBytesBitStringEquiv`. -/
@[simp]
theorem fixedBytesBitStringEquiv_symm_apply {n : ℕ} (b : BitString (8 * n)) :
    (fixedBytesBitStringEquiv n).symm b = bitStringToFixedBytes b := by rfl

/-- **Concrete FIPS-197 AES-256** (`Nk = 8`, `Nb = 4`, `Nr = 14`) lifted to a keyed permutation
on `BitString 128` via `fixedBytesBitStringEquiv 16`. -/
def aes256 (key : FixedBytes 32) : Equiv.Perm (BitString 128) :=
  (fixedBytesBitStringEquiv 16).permCongr (aes256Bytes key)

/-- Forward evaluation of `aes256` via `aes256Bytes`. -/
theorem aes256_apply (key : FixedBytes 32) (x : BitString 128) :
    aes256 key x = fixedBytesToBitString (aes256Bytes key (bitStringToFixedBytes x)) := by
  rfl

/-- Inverse evaluation of `(aes256 key).symm` via `(aes256Bytes key).symm`. -/
theorem aes256_symm_apply (key : FixedBytes 32) (x : BitString 128) :
    (aes256 key).symm x =
      fixedBytesToBitString ((aes256Bytes key).symm (bitStringToFixedBytes x)) := by
  rfl

/-- `aes256` satisfies the official FIPS-197 Appendix C.3 Known-Answer Test on `BitString 128`. -/
theorem aes256_fips197_testVector :
    let key : FixedBytes 32 := listToFixedBytes 32
      [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
       0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
       0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
       0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]
    let pt : BitString 128 := fixedBytesToBitString (listToFixedBytes 16
      [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
       0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff])
    let ct : BitString 128 := fixedBytesToBitString (listToFixedBytes 16
      [0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf,
       0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89])
    aes256 key pt = ct ∧ (aes256 key).symm ct = pt := by
  intro key pt ct
  have h := aes256Bytes_fips197_testVector
  dsimp only at h
  have hfwd : aes256 key pt = ct := by
    change (fixedBytesBitStringEquiv 16) ((aes256Bytes key)
      ((fixedBytesBitStringEquiv 16).symm (fixedBytesBitStringEquiv 16 _))) =
      fixedBytesBitStringEquiv 16 _
    rw [Equiv.symm_apply_apply, h.1]
  exact ⟨hfwd, (Equiv.symm_apply_eq _).2 hfwd.symm⟩

/-! ### Equations (1), (3), (4): Key derivation and IV generation -/

/-- **Equation (1)** (`paper.md:98`): RECS decryption key derived from the OSNMA key `K_j` via
SHA-256, `K'_j = SHA256(K_j)`. -/
def recsDecryptionKey (osnmaKey : List Byte) : FixedBytes 32 :=
  SHA2.sha256 osnmaKey

/-- Slow-RECS (SLRECS) shifted decryption key `K'_{j + SLRECS}` (`paper.md:106, 154`). -/
def slrecsDecryptionKey (osnmaKey : ℕ → List Byte) (j slrecs : ℕ) : FixedBytes 32 :=
  recsDecryptionKey (osnmaKey (j + slrecs))

/-- With `SLRECS = 0`, the decryption key belongs to the current OSNMA block `j`. -/
@[simp]
theorem slrecsDecryptionKey_zero (osnmaKey : ℕ → List Byte) (j : ℕ) :
    slrecsDecryptionKey osnmaKey j 0 = recsDecryptionKey (osnmaKey j) := by rfl

/-- **Equation (4)** (`paper.md:118`): 128-bit (16-byte) IV-derivation plaintext
`P_j = (GST_{SF,j} | p1)`, concatenating the 32-bit GST with 96 zero bits (12 zero bytes). -/
def ivPlaintext (gst : FixedBytes 4) : FixedBytes 16 :=
  fun i => if h : i.val < 4 then gst ⟨i.val, h⟩ else 0

/-- Construct `P_j` directly from an unsigned integer GST via 4-byte big-endian encoding. -/
def ivPlaintextOfNat (gst : ℕ) : FixedBytes 16 :=
  ivPlaintext (natToFixedBytesBE 4 gst)

/-- The byte-list view of `ivPlaintext gst` is the 4 GST bytes followed by 12 zero bytes. -/
theorem ivPlaintext_toList (gst : FixedBytes 4) :
    (ivPlaintext gst).toList = gst.toList ++ List.replicate 12 0 := by
  refine List.ext_get (by simp) fun i h₁ h₂ => ?_
  simp only [FixedBytes.toList, List.get_eq_getElem, List.getElem_ofFn, ivPlaintext]
  by_cases hi : i < 4
  · rw [List.getElem_append_left (by simp [hi])]
    simp only [hi, ↓reduceDIte, List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    simp only [hi, ↓reduceDIte]

/-- `ivPlaintext` is injective: distinct 32-bit GST values produce distinct 128-bit plaintexts. -/
theorem ivPlaintext_injective : Function.Injective ivPlaintext := by
  intro g₁ g₂ h
  funext i
  have hi := congrFun h ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  simpa [ivPlaintext, i.isLt] using hi

/-- Every `ivPlaintext gst` has length 16 bytes and satisfies `SHA2.ValidSHA256Input`. -/
theorem validSHA256Input_ivPlaintext (gst : FixedBytes 4) :
    SHA2.ValidSHA256Input (ivPlaintext gst).toList := by
  simp [SHA2.ValidSHA256Input]

/-- Byte-level MSB truncation `trunc(8 * m, x)` retaining the `m` most significant bytes. -/
def truncMSB (m : ℕ) {n : ℕ} (hm : m ≤ n) (x : FixedBytes n) : FixedBytes m :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩

/-- Byte-level truncation of the first `a` bytes of an `(a + b)`-byte array agrees with bit-level
MSB truncation `BitString.fstBits` on the big-endian bit string. -/
theorem fixedBytesToBitString_truncMSB {a b : ℕ} (x : FixedBytes (a + b)) :
    fixedBytesToBitString (truncMSB a (Nat.le_add_right a b) x) =
      fstBits (a := 8 * a) (b := 8 * b)
        (cast (congrArg BitString (Nat.mul_add 8 a b)) (fixedBytesToBitString x)) := by
  have hsplit : x.toList = (truncMSB a (Nat.le_add_right a b) x).toList ++
      (List.ofFn fun j : Fin b => x ⟨a + j.val, by omega⟩) := by
    refine List.ext_get (by simp) fun i h₁ h₂ => ?_
    simp only [FixedBytes.toList, List.get_eq_getElem, List.getElem_ofFn]
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simp [hi])]
      simp [truncMSB]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  funext i
  have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : BitString m₁) (k : Fin m₂),
      (cast (congrArg BitString h) f) k = f ⟨k.val, h ▸ k.isLt⟩ := by
    rintro m₁ _ rfl f k
    rfl
  rw [fstBits_apply, hcast (Nat.mul_add 8 a b)]
  simp only [fixedBytesToBitString, List.get_eq_getElem]
  have hbits := congrArg bytesToBitsBE hsplit
  rw [bytesToBitsBE_append] at hbits
  have hlt : i.val < (bytesToBitsBE (truncMSB a (Nat.le_add_right a b) x).toList).length := by
    simp [i.isLt]
  simp only [hbits, Fin.val_castAdd, List.getElem_append_left hlt]

/-- **Equation (3)** (`paper.md:112`): 128-bit (16-byte) initialization vector
`IV = trunc(128, SHA256(P_j))`. -/
def acasIV (gst : FixedBytes 4) : FixedBytes 16 :=
  truncMSB 16 (by decide) (SHA2.sha256 (ivPlaintext gst).toList)

/-- The 128-bit `BitString 128` view of the ACAS initialization vector `IV` (Eq. (3)). -/
def acasIVBits (gst : FixedBytes 4) : BitString 128 :=
  fixedBytesToBitString (acasIV gst)

/-- `acasIVBits gst` equals the 128 most significant bits (`fstBits`) of the 256-bit big-endian
SHA-256 digest of `ivPlaintext gst`. -/
theorem acasIVBits_eq_fstBits (gst : FixedBytes 4) :
    acasIVBits gst =
      fstBits (a := 128) (b := 128)
        (fixedBytesToBitString (SHA2.sha256 (ivPlaintext gst).toList)) :=
  fixedBytesToBitString_truncMSB (a := 16) (b := 16) (SHA2.sha256 (ivPlaintext gst).toList)

/-! ### Equation (2): OFB-mode randomization ciphertext generation with concrete AES-256 -/

/-- **Equation (2)** (`paper.md:106`): `N`-block 128-bit ciphertext stream
`(C_1, ..., C_N) = AES256_OFB(key, 0, IV)` generated by encrypting `N` all-zero blocks in OFB mode
with concrete FIPS-197 AES-256. -/
def randomizationCiphertext (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    List (BitString 128) :=
  ofbEncryptBlocks (aes256 key) iv (List.replicate N 0)

/-- Full ACAS randomization stream combining Equations (1), (2), (3), (4), and SLRECS indexing:
`(C_1, ..., C_N) = AES256_OFB(K'_{j + SLRECS}, 0, trunc(128, SHA256(GST_{SF,j} | 0^96)))`. -/
def acasRandomizationCiphertext (osnmaKey : ℕ → List Byte) (j slrecs : ℕ) (gst : FixedBytes 4)
    (N : ℕ) : List (BitString 128) :=
  randomizationCiphertext (slrecsDecryptionKey osnmaKey j slrecs) (acasIVBits gst) N

/-- The randomization ciphertext stream has exactly `N` 128-bit blocks. -/
@[simp]
theorem length_randomizationCiphertext (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    (randomizationCiphertext key iv N).length = N := by
  simp [randomizationCiphertext]

private theorem zipWith_add_replicate_zero {n : ℕ} :
    ∀ (ks : List (BitString n)), List.zipWith (· + ·) ks (List.replicate ks.length 0) = ks
  | [] => rfl
  | k :: ks => by
    simp [List.replicate_succ, zipWith_add_replicate_zero ks]

/-- Because the OFB plaintext in Equation (2) and Figure 6 (`paper.md:149`) is identically zero,
`(C_1, ..., C_N)` equals the pure OFB keystream chain `ofbChain (aes256 key) iv N`. -/
theorem randomizationCiphertext_eq_ofbChain (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    randomizationCiphertext key iv N = ofbChain (aes256 key) iv N := by
  unfold randomizationCiphertext ofbEncryptBlocks
  rw [List.length_replicate]
  simpa [length_ofbChain] using zipWith_add_replicate_zero (ofbChain (aes256 key) iv N)

/-- By the structural equivalence between OFB chains and zero-block CBC encryption
(`Cslib.Crypto.ofbChain_eq_cbcEncryptBlocks_replicate_zero`), the randomization stream of
Equation (2) equals the CBC encryption of `N` all-zero blocks under `aes256 key`. -/
theorem randomizationCiphertext_eq_cbc_zero (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    randomizationCiphertext key iv N =
      cbcEncryptBlocks (aes256 key) iv (List.replicate N 0) := by
  rw [randomizationCiphertext_eq_ofbChain, ofbChain_eq_cbcEncryptBlocks_replicate_zero]

/-- OFB decryption of the randomization ciphertext recovers the `N` all-zero plaintext blocks. -/
theorem ofbDecrypt_randomizationCiphertext (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    ofbDecryptBlocks (aes256 key) iv (randomizationCiphertext key iv N) = List.replicate N 0 :=
  ofbDecryptBlocks_ofbEncryptBlocks (aes256 key) iv (List.replicate N 0)

/-! ### Equations (5) and (6): Byte allocation and random time offset -/

/-- **Equation (5)** (`paper.md:124–131`): 0-based 128-bit ciphertext block index allocated to
0-based RECS position `i` (representing `i + 1` in 1-based notation) and 0-based satellite slot
`k : Fin 48` (representing SVID `k.val + 1 ∈ {1, ..., 48}`). Each RECS position consumes 3 blocks
(48 bytes). -/
def randBlockIndex (i : ℕ) (k : Fin 48) : ℕ :=
  3 * i + k.val / 16

/-- Byte offset within the 16-byte ciphertext block for satellite slot `k : Fin 48` (Eq. (5)). -/
def randByteOffset (k : Fin 48) : Fin 16 :=
  ⟨k.val % 16, Nat.mod_lt _ (by decide)⟩

/-- Exact bijection between `(RECS position, 48-slot SVID)` pairs and `(block index, byte offset)`
pairs in the OFB ciphertext stream (Eq. (5)). Every `(i, k)` slot receives a unique byte. -/
def randAllocationEquiv : ℕ × Fin 48 ≃ ℕ × Fin 16 where
  toFun p := (randBlockIndex p.1 p.2, randByteOffset p.2)
  invFun q := (q.1 / 3, ⟨16 * (q.1 % 3) + q.2.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨i, ⟨k, hk⟩⟩
    ext <;> simp [randBlockIndex, randByteOffset] <;> omega
  right_inv q := by
    rcases q with ⟨b, ⟨r, hr⟩⟩
    ext <;> simp [randBlockIndex, randByteOffset] <;> omega

/-- Forward evaluation of `randAllocationEquiv`. -/
@[simp]
theorem randAllocationEquiv_apply (p : ℕ × Fin 48) :
    randAllocationEquiv p = (randBlockIndex p.1 p.2, randByteOffset p.2) := by rfl

/-- `3 * M` ciphertext blocks suffice for all `M` RECS epochs across all 48 SVID slots. -/
theorem randBlockIndex_lt_three_mul {i M : ℕ} (hi : i < M) (k : Fin 48) :
    randBlockIndex i k < 3 * M := by
  simp only [randBlockIndex]
  omega

/-- Verification of the 1-based block numbering in Equation (5) (`paper.md:124–131`):
RECS positions `1, 2, 3, 4` map to blocks `C_1..C_3`, `C_4..C_6`, `C_7..C_9`, `C_10..C_12`.
In particular, the second chunk of RECS position `4` (`B_4^17..B_4^32`) maps to `C_11`
(not `C_8`, correcting the typographical index in `paper.md:131`). -/
theorem randBlockIndex_eq5_matches :
    randBlockIndex 0 ⟨0, by decide⟩ + 1 = 1 ∧
    randBlockIndex 0 ⟨16, by decide⟩ + 1 = 2 ∧
    randBlockIndex 0 ⟨32, by decide⟩ + 1 = 3 ∧
    randBlockIndex 1 ⟨0, by decide⟩ + 1 = 4 ∧
    randBlockIndex 2 ⟨0, by decide⟩ + 1 = 7 ∧
    randBlockIndex 3 ⟨0, by decide⟩ + 1 = 10 ∧
    randBlockIndex 3 ⟨16, by decide⟩ + 1 = 11 := by
  decide

/-- Extract byte `B_{i+1}^{k+1}` from the OFB ciphertext block stream `blocks` (Eq. (5)).
Callers supply `blocks` with `3 * M ≤ blocks.length` and `i < M` (see `randByteAt_eq_of_lt`). -/
def randByteAt (blocks : List (BitString 128)) (i : ℕ) (k : Fin 48) : Byte :=
  bitStringToFixedBytes (blocks.getD (randBlockIndex i k) 0) (randByteOffset k)

/-- When `blocks` has at least `3 * M` blocks and `i < M`, `randByteAt` reads the exact in-bounds
block `blocks.get ⟨randBlockIndex i k, _⟩` without invoking any default value. -/
theorem randByteAt_eq_of_lt {blocks : List (BitString 128)} {i M : ℕ} (hi : i < M)
    (hlen : 3 * M ≤ blocks.length) (k : Fin 48) :
    randByteAt blocks i k =
      bitStringToFixedBytes
        (blocks.get ⟨randBlockIndex i k,
          Nat.lt_of_lt_of_le (randBlockIndex_lt_three_mul hi k) hlen⟩)
        (randByteOffset k) := by
  have hlt : randBlockIndex i k < blocks.length :=
    Nat.lt_of_lt_of_le (randBlockIndex_lt_three_mul hi k) hlen
  simp [randByteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

/-- **Equation (6)** (`paper.md:137`): random RECS time offset `Δτ_i^k = B_i^k mod (Δτ_MAX + 1)`,
expressed as an integer number of 8-millisecond periods. -/
def randomDelayPeriods (b : Byte) (maxDelay : ℕ) : ℕ :=
  b.val % (maxDelay + 1)

/-- Random RECS time delay in milliseconds (`8 * Δτ_i^k`, `paper.md:103, 134`). -/
def randomDelayMs (b : Byte) (maxDelay : ℕ) : ℕ :=
  8 * randomDelayPeriods b maxDelay

/-- Random RECS time delay in seconds (`0.008 * Δτ_i^k`). -/
noncomputable def randomDelaySeconds (b : Byte) (maxDelay : ℕ) : ℝ :=
  (randomDelayMs b maxDelay : ℝ) / 1000

/-- Every random delay period lies in `[0, Δτ_MAX]` (`paper.md:103`). -/
theorem randomDelayPeriods_le (b : Byte) (maxDelay : ℕ) :
    randomDelayPeriods b maxDelay ≤ maxDelay :=
  Nat.lt_succ_iff.mp (Nat.mod_lt b.val (Nat.succ_pos maxDelay))

/-- When `Δτ_MAX = 0`, there is no randomization: `Δτ_i^k = 0` identically (`paper.md:103`). -/
@[simp]
theorem randomDelayPeriods_zero (b : Byte) : randomDelayPeriods b 0 = 0 := by
  simp [randomDelayPeriods, Nat.mod_one]

/-- The random delay in milliseconds is bounded by `8 * Δτ_MAX`. -/
theorem randomDelayMs_le (b : Byte) (maxDelay : ℕ) :
    randomDelayMs b maxDelay ≤ 8 * maxDelay :=
  Nat.mul_le_mul_left 8 (randomDelayPeriods_le b maxDelay)

/-- The random delay in seconds is nonnegative. -/
theorem randomDelaySeconds_nonneg (b : Byte) (maxDelay : ℕ) :
    0 ≤ randomDelaySeconds b maxDelay := by
  unfold randomDelaySeconds
  positivity

/-- The random delay in seconds is bounded above by `(8 * Δτ_MAX) / 1000`. -/
theorem randomDelaySeconds_le (b : Byte) (maxDelay : ℕ) :
    randomDelaySeconds b maxDelay ≤ ((8 * maxDelay : ℕ) : ℝ) / 1000 := by
  unfold randomDelaySeconds
  have h : (randomDelayMs b maxDelay : ℝ) ≤ ((8 * maxDelay : ℕ) : ℝ) :=
    Nat.cast_le.mpr (randomDelayMs_le b maxDelay)
  linarith

/-- Verification of the paper's worked randomization examples (`paper.md:103, 140`):
for `Δτ_MAX = 3`, `B_2^1 = 5` yields `Δτ_2^1 = 1` (8 ms), and every byte produces a delay in
`{0, 8, 16, 24}` ms. -/
theorem paper_example_randomDelay :
    randomDelayPeriods ⟨5, by decide⟩ 3 = 1 ∧
    randomDelayMs ⟨5, by decide⟩ 3 = 8 ∧
    ∀ b : Byte, randomDelayMs b 3 ∈ ({0, 8, 16, 24} : Set ℕ) := by
  refine ⟨by decide, by decide, fun b => ?_⟩
  have hle : randomDelayPeriods b 3 ≤ 3 := randomDelayPeriods_le b 3
  interval_cases h : randomDelayPeriods b 3 <;> simp [randomDelayMs, h]

private theorem card_mod_fiber_byte (m r : ℕ) (hm : 0 < m) (hr : r < m) :
    (Finset.univ.filter fun b : Byte => b.val % m = r).card =
      if r < 256 % m then 256 / m + 1 else 256 / m := by
  set q := 256 / m
  set rem := 256 % m
  have hdiv : 256 = m * q + rem := (Nat.div_add_mod 256 m).symm
  have hrem : rem < m := Nat.mod_lt 256 hm
  let k : ℕ := if r < rem then q + 1 else q
  let f : Fin k → Byte := fun j => ⟨m * j.val + r, by
    change m * j.val + r < 256
    by_cases hlt : r < rem
    · have hj : j.val ≤ q := by
        have : j.val < q + 1 := by simpa [k, hlt] using j.isLt
        omega
      have : m * j.val ≤ m * q := Nat.mul_le_mul_left m hj
      omega
    · have hj : j.val + 1 ≤ q := by
        have : j.val < q := by simpa [k, hlt] using j.isLt
        omega
      have : m * (j.val + 1) ≤ m * q := Nat.mul_le_mul_left m hj
      nlinarith⟩
  have hcard : (Finset.univ.filter fun b : Byte => b.val % m = r).card = k := by
    rw [← Fintype.card_fin k]
    refine Finset.card_bij (fun (b : Byte) hb => ⟨b.val / m, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hb256 : b.val < 256 := b.isLt
      have hbm : m * (b.val / m) + r = b.val := by
        rw [← hb]
        exact Nat.div_add_mod b.val m
      by_cases hlt : r < rem
      · simp only [k, hlt, ↓reduceIte]
        have : b.val / m ≤ q := by
          by_contra hgt
          have hge : q + 1 ≤ b.val / m := by omega
          have : m * (q + 1) ≤ m * (b.val / m) := Nat.mul_le_mul_left m hge
          nlinarith
        omega
      · simp only [k, hlt, ↓reduceIte]
        by_contra hge
        have hq : q ≤ b.val / m := by omega
        have : m * q ≤ m * (b.val / m) := Nat.mul_le_mul_left m hq
        omega
    · intro _ _
      exact Finset.mem_univ _
    · intro b₁ hb₁ b₂ hb₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      have hdivEq : b₁.val / m = b₂.val / m := congrArg Fin.val hEq
      apply Fin.ext
      rw [← Nat.div_add_mod b₁.val m, ← Nat.div_add_mod b₂.val m, hdivEq, hb₁, hb₂]
    · intro j _
      refine ⟨f j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · ext
        simp only [f]
        rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
  exact hcard

private theorem card_randomDelayPeriods_fiber (maxDelay r : ℕ) (hr : r ≤ maxDelay) :
    (Finset.univ.filter fun b : Byte => randomDelayPeriods b maxDelay = r).card =
      if r < 256 % (maxDelay + 1) then 256 / (maxDelay + 1) + 1 else 256 / (maxDelay + 1) := by
  have heq : (Finset.univ.filter fun b : Byte => randomDelayPeriods b maxDelay = r) =
      (Finset.univ.filter fun b : Byte => b.val % (maxDelay + 1) = r) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  rw [heq]
  exact card_mod_fiber_byte (maxDelay + 1) r (Nat.succ_pos maxDelay) (Nat.lt_succ_of_le hr)

/-- **Exact modulo-uniformity characterization for Equation (6)**: under a uniform byte
`B ∈ Fin 256`, the randomized offset `B mod (Δτ_MAX + 1)` has equal fiber sizes across all
`r ≤ Δτ_MAX` if and only if `(Δτ_MAX + 1) ∣ 256`. -/
theorem uniform_randomDelayPeriods_iff (maxDelay : ℕ) :
    (∀ r₁ r₂, r₁ ≤ maxDelay → r₂ ≤ maxDelay →
      (Finset.univ.filter fun b : Byte => randomDelayPeriods b maxDelay = r₁).card =
      (Finset.univ.filter fun b : Byte => randomDelayPeriods b maxDelay = r₂).card) ↔
      (maxDelay + 1) ∣ 256 := by
  have hm : 0 < maxDelay + 1 := Nat.succ_pos maxDelay
  constructor
  · intro hunif
    by_contra hndvd
    have hrem_pos : 0 < 256 % (maxDelay + 1) :=
      Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : 256 % (maxDelay + 1) < maxDelay + 1 := Nat.mod_lt 256 hm
    have hnot : ¬ maxDelay < 256 % (maxDelay + 1) := by omega
    have heq := hunif 0 maxDelay (Nat.zero_le _) le_rfl
    rw [card_randomDelayPeriods_fiber maxDelay 0 (Nat.zero_le _),
      card_randomDelayPeriods_fiber maxDelay maxDelay le_rfl] at heq
    simp only [hrem_pos, hnot, ↓reduceIte] at heq
    omega
  · intro hdvd r₁ r₂ hr₁ hr₂
    have hmod0 : 256 % (maxDelay + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [card_randomDelayPeriods_fiber maxDelay r₁ hr₁,
      card_randomDelayPeriods_fiber maxDelay r₂ hr₂, hmod0]
    simp

/-- For the paper's example `Δτ_MAX = 3` (`paper.md:103`), every delay in `{0, 1, 2, 3}` (0, 8, 16,
24 ms) has exact preimage size 64 out of 256 bytes (exact uniform distribution). -/
theorem uniform_randomDelayPeriods_max3 (r : ℕ) (hr : r ≤ 3) :
    (Finset.univ.filter fun b : Byte => randomDelayPeriods b 3 = r).card = 64 := by
  rw [card_randomDelayPeriods_fiber 3 r hr]
  norm_num

/-! ### Equation (7): Concrete AES-256 CBC-mode RECS encryption, decryption, and recovery -/

/-- System-side CBC re-encryption of an Encrypted Code Sequence (ECS) into a RECS using concrete
FIPS-197 AES-256 (Figure 1, Eq. (7), `paper.md:34, 154`). -/
def encryptRECS (key : FixedBytes 32) (iv : BitString 128) (ecs : List (BitString 128)) :
    List (BitString 128) :=
  cbcEncryptBlocks (aes256 key) iv ecs

/-- **Equation (7)** (`paper.md:154`): receiver-side CBC decryption of a RECS into an ECS using
concrete FIPS-197 AES-256 inverse cipher,
`ECS_{j,i} = AES256_CBC^{-1}(K'_{j+SLRECS}, RECS_{j,i}, IV)`. -/
def decryptRECS (key : FixedBytes 32) (iv : BitString 128) (recs : List (BitString 128)) :
    List (BitString 128) :=
  cbcDecryptBlocks (aes256 key).symm iv recs

/-- CBC RECS encryption preserves the number of 128-bit blocks. -/
@[simp]
theorem length_encryptRECS (key : FixedBytes 32) (iv : BitString 128)
    (ecs : List (BitString 128)) :
    (encryptRECS key iv ecs).length = ecs.length :=
  length_cbcEncryptBlocks (aes256 key) iv ecs

/-- CBC RECS decryption preserves the number of 128-bit blocks. -/
@[simp]
theorem length_decryptRECS (key : FixedBytes 32) (iv : BitString 128)
    (recs : List (BitString 128)) :
    (decryptRECS key iv recs).length = recs.length :=
  length_cbcDecryptBlocks (aes256 key).symm iv recs

/-- Exact round-trip correctness of Equation (7): decrypting `encryptRECS` with the same key and
IV recovers the exact original ECS block list. -/
@[simp]
theorem decryptRECS_encryptRECS (key : FixedBytes 32) (iv : BitString 128)
    (ecs : List (BitString 128)) :
    decryptRECS key iv (encryptRECS key iv ecs) = ecs :=
  cbcDecryptBlocks_cbcEncryptBlocks_perm (aes256 key) iv ecs

/-- Right-inverse property of Equation (7): re-encrypting a decrypted RECS recovers the RECS. -/
@[simp]
theorem encryptRECS_decryptRECS (key : FixedBytes 32) (iv : BitString 128)
    (recs : List (BitString 128)) :
    encryptRECS key iv (decryptRECS key iv recs) = recs :=
  cbcEncryptBlocks_cbcDecryptBlocks (aes256 key).right_inv iv recs

/-- Full ACAS system-side RECS publication pipeline combining Equations (1), (3), (4), SLRECS
indexing, and concrete AES-256 CBC encryption (Figure 1, Eq. (7)). -/
def acasEncryptRECS (osnmaKey : ℕ → List Byte) (j slrecs : ℕ) (gst : FixedBytes 4)
    (ecs : List (BitString 128)) : List (BitString 128) :=
  encryptRECS (slrecsDecryptionKey osnmaKey j slrecs) (acasIVBits gst) ecs

/-- Full ACAS receiver-side RECS decryption pipeline combining Equations (1), (3), (4), SLRECS
indexing, concrete AES-256, and Equation (7). -/
def acasDecryptRECS (osnmaKey : ℕ → List Byte) (j slrecs : ℕ) (gst : FixedBytes 4)
    (recs : List (BitString 128)) : List (BitString 128) :=
  decryptRECS (slrecsDecryptionKey osnmaKey j slrecs) (acasIVBits gst) recs

/-- End-to-end cryptographic correctness of Galileo ACAS (Eqs. (1), (3), (4), (7)): once the
receiver obtains the OSNMA key `K_{j + SLRECS}`, decrypting the published RECS recovers the
original encrypted code sequence `ECS` identically under concrete FIPS-197 AES-256. -/
theorem acasDecryptRECS_acasEncryptRECS (osnmaKey : ℕ → List Byte) (j slrecs : ℕ)
    (gst : FixedBytes 4) (ecs : List (BitString 128)) :
    acasDecryptRECS osnmaKey j slrecs gst (acasEncryptRECS osnmaKey j slrecs gst ecs) = ecs :=
  decryptRECS_encryptRECS (slrecsDecryptionKey osnmaKey j slrecs) (acasIVBits gst) ecs

/-! ### Deterministic-IV and shared-key security analysis of ACAS (Eqs. (2)–(4), (7)) -/

/-- **One-time deterministic-IV ACAS CBC experiment**: draws a uniform 256-bit key and runs the
distinguisher `D` on the single ciphertext `encryptRECS key (acasIVBits gst) ecs`. -/
noncomputable def acasCbcOneTimeGame (gst : FixedBytes 4) (ecs : List (BitString 128))
    (D : List (BitString 128) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform (FixedBytes 32)
    D (encryptRECS key (acasIVBits gst) ecs)

/-- **One-time deterministic-IV ACAS OFB experiment**: draws a uniform 256-bit key and runs the
distinguisher `D` on `ofbEncryptBlocks (aes256 key) (acasIVBits gst) ms`. When `ms = replicate N 0`,
this is the exact Equation (2) randomization stream `randomizationCiphertext`. -/
noncomputable def acasOfbOneTimeGame (gst : FixedBytes 4) (ms : List (BitString 128))
    (D : List (BitString 128) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform (FixedBytes 32)
    D (ofbEncryptBlocks (aes256 key) (acasIVBits gst) ms)

/-- Ideal uniform-block reference game of `ℓ` independent 128-bit blocks fed to `D`. -/
noncomputable def idealBlocksGame (ℓ : ℕ) (D : List (BitString 128) → ProbComp Bool) : Game :=
  (uniformBlocks (n := 128) ℓ).bind fun cs => ProbComp.eval (D cs)

/-- PRF reduction for one-time fixed-IV ACAS CBC encryption. -/
noncomputable def acasCbcOneTimeReduction (iv : BitString 128) (ecs : List (BitString 128))
    (D : List (BitString 128) → ProbComp Bool) :
    ProbOracleComp (fun _ : BitString 128 => BitString 128) Bool :=
  cbcChainQueries iv ecs >>= fun cs => ProbOracleComp.sample (D cs)

/-- PRF reduction for one-time fixed-IV ACAS OFB encryption. -/
noncomputable def acasOfbOneTimeReduction (iv : BitString 128) (ms : List (BitString 128))
    (D : List (BitString 128) → ProbComp Bool) :
    ProbOracleComp (fun _ : BitString 128 => BitString 128) Bool :=
  ofbChainQueries iv ms.length >>= fun ks =>
    ProbOracleComp.sample (D (List.zipWith (· + ·) ks ms))

private def localCbcCache {n : ℕ} :
    List (BitString n × BitString n) → BitString n → List (BitString n) → List (BitString n) →
      List (BitString n × BitString n)
  | t, c, m :: ms, u :: us => localCbcCache ((c + m, u) :: t) u ms us
  | t, _, _, _ => t

private def localCbcFlag {n : ℕ} :
    List (BitString n × BitString n) → BitString n → List (BitString n) → List (BitString n) →
      Bool
  | t, c, m :: ms, u :: us => (t.lookup (c + m)).isSome || localCbcFlag ((c + m, u) :: t) u ms us
  | _, _, _, _ => false

private theorem not_goodChain_of_localCbcFlag {n : ℕ} (t : List (BitString n × BitString n))
    (c : BitString n) (ms us : List (BitString n)) (h : localCbcFlag t c ms us = true) :
    ¬goodChain (t.map Prod.fst) c ms us := by
  fun_induction localCbcFlag t c ms us with
  | case1 t c m ms u us ih =>
    rintro ⟨hc, hg⟩
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨p, hp, hcp⟩ := List.lookup_isSome_iff.1 h
      exact hc (List.mem_map.2 ⟨p, hp, (beq_iff_eq.1 hcp).symm⟩)
    · exact ih h hg
  | case2 => cases h

private theorem runWith_freshStep_cbcChain {n : ℕ} (c : BitString n) (ms : List (BitString n))
    (s : FlagState n) :
    ProbOracleComp.runWith freshStep (cbcChainQueries c ms) s =
      (uniformBlocks ms.length).map fun us =>
        (us, (localCbcCache s.1 c ms us, s.2 || localCbcFlag s.1 c ms us)) := by
  induction ms generalizing c s with
  | nil => simp [cbcChainQueries, localCbcCache, localCbcFlag]
  | cons m ms ih =>
    simp only [cbcChainQueries, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, freshStep, List.length_cons, uniformBlocks_succ]
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    simp only [Function.comp_def, ih, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
      localCbcCache, localCbcFlag, Bool.or_assoc]

private def localOfbCache {n : ℕ} :
    List (BitString n × BitString n) → BitString n → List (BitString n) →
      List (BitString n × BitString n)
  | c, _, [] => c
  | c, x, u :: us => localOfbCache ((x, u) :: c) u us

private def localOfbFlag {n : ℕ} :
    List (BitString n × BitString n) → BitString n → List (BitString n) → Bool
  | _, _, [] => false
  | c, x, u :: us => (c.lookup x).isSome || localOfbFlag ((x, u) :: c) u us

private theorem not_goodChain_of_localOfbFlag {n : ℕ} (c : List (BitString n × BitString n))
    (x : BitString n) (us : List (BitString n)) (h : localOfbFlag c x us = true) :
    ¬goodChain (c.map Prod.fst) x (List.replicate us.length 0) us := by
  induction us generalizing c x with
  | nil => simp [localOfbFlag] at h
  | cons u us ih =>
    simp only [List.length_cons, List.replicate_succ, goodChain, add_zero, not_and]
    intro hx
    simp only [localOfbFlag, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨p, hp, hxp⟩ := List.lookup_isSome_iff.1 h
      exact absurd (List.mem_map.2 ⟨p, hp, (beq_iff_eq.1 hxp).symm⟩) hx
    · exact ih ((x, u) :: c) u h

private theorem runWith_freshStep_ofbChain {n : ℕ} (x : BitString n) (k : ℕ) (s : FlagState n) :
    ProbOracleComp.runWith freshStep (ofbChainQueries x k) s =
      (uniformBlocks k).map fun us =>
        (us, (localOfbCache s.1 x us, s.2 || localOfbFlag s.1 x us)) := by
  induction k generalizing x s with
  | zero => simp [ofbChainQueries, localOfbCache, localOfbFlag]
  | succ k ih =>
    simp only [ofbChainQueries, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, freshStep, uniformBlocks_succ]
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    simp only [Function.comp_def, ih, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
      localOfbCache, localOfbFlag, Bool.or_assoc]

private theorem toOuterMeasure_snd_repeated_bind {α : Type*} (μ : PMF α)
    (f : α → PMF Bool) (g : α → FlagState 128) :
    (μ.bind fun a => (f a).map fun b => (b, g a)).toOuterMeasure
        {x : Bool × FlagState 128 | x.2.repeated = true} =
      μ.toOuterMeasure {a | (g a).repeated = true} := by
  have h1 : (μ.bind fun a => (f a).map fun b => (b, g a)).map (fun x => x.2.repeated) =
      μ.map (fun a => (g a).repeated) := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.map_comp]
    exact PMF.map_const (f a) (g a).repeated
  have hL : {x : Bool × FlagState 128 | x.2.repeated = true} =
      (fun x : Bool × FlagState 128 => x.2.repeated) ⁻¹' {true} := rfl
  have hR : {a : α | (g a).repeated = true} = (fun a => (g a).repeated) ⁻¹' {true} := rfl
  rw [hL, hR, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply, h1]

private theorem toOuterMeasure_bad_cbcOneTime_le (iv : BitString 128)
    (ecs : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    (ProbOracleComp.runWith freshStep (acasCbcOneTimeReduction iv ecs D) ([], false)).toOuterMeasure
        {x | x.2.repeated = true} ≤
      ((ecs.length.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  cases ecs with
  | nil =>
    simp [acasCbcOneTimeReduction, cbcChainQueries, ProbOracleComp.runWith_sample,
      PMF.toOuterMeasure_map_apply]
  | cons m bs =>
    simp only [acasCbcOneTimeReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
    rw [runWith_freshStep_cbcChain, PMF.bind_map]
    simp only [List.length_cons, uniformBlocks_succ, Function.comp_def]
    have heq :
        (((PMF.uniformOfFintype (BitString 128)).bind fun u =>
          (uniformBlocks (n := 128) bs.length).map (u :: ·)).bind fun x =>
            (ProbComp.eval (D x)).map fun x_1 =>
              (x_1, (localCbcCache [] iv (m :: bs) x,
                false || localCbcFlag [] iv (m :: bs) x))).toOuterMeasure
            {x : Bool × FlagState 128 | x.2.repeated = true} =
        (((PMF.uniformOfFintype (BitString 128)).bind fun u =>
          (uniformBlocks (n := 128) bs.length).map (u, ·)).bind fun p =>
            (ProbComp.eval (D (p.1 :: p.2))).map fun b =>
              (b, (localCbcCache [(iv + m, p.1)] p.1 bs p.2,
                localCbcFlag [(iv + m, p.1)] p.1 bs p.2))).toOuterMeasure
            {x : Bool × FlagState 128 | x.2.repeated = true} := by
      congr 2
      rw [PMF.bind_bind, PMF.bind_bind]
      refine congrArg _ (funext fun u => ?_)
      rw [PMF.bind_map, PMF.bind_map]
      simp [Function.comp_def, localCbcCache, localCbcFlag]
    rw [heq, toOuterMeasure_snd_repeated_bind]
    refine (MeasureTheory.measure_mono (t := {p : BitString 128 × List (BitString 128) |
        ¬goodChain [iv + m] p.1 bs p.2}) fun p hp =>
      not_goodChain_of_localCbcFlag [(iv + m, p.1)] p.1 bs p.2 (by simpa using hp)).trans ?_
    refine (toOuterMeasure_badChain_le bs [iv + m]).trans (le_of_eq ?_)
    rw [List.length_singleton, Nat.mul_one, Nat.choose_succ_succ' bs.length 1, Nat.choose_one_right,
      Nat.add_comm]

private theorem toOuterMeasure_bad_ofbOneTime_le (iv : BitString 128)
    (ms : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    (ProbOracleComp.runWith freshStep (acasOfbOneTimeReduction iv ms D) ([], false)).toOuterMeasure
        {x | x.2.repeated = true} ≤
      ((ms.length.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  cases hlen : ms.length with
  | zero =>
    simp [acasOfbOneTimeReduction, hlen, ofbChainQueries, ProbOracleComp.runWith_sample,
      PMF.toOuterMeasure_map_apply]
  | succ k =>
    simp only [acasOfbOneTimeReduction, hlen, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample]
    rw [runWith_freshStep_ofbChain, PMF.bind_map, uniformBlocks_succ]
    simp only [Function.comp_def]
    have heq :
        (((PMF.uniformOfFintype (BitString 128)).bind fun u =>
          (uniformBlocks (n := 128) k).map (u :: ·)).bind fun x =>
            (ProbComp.eval (D (List.zipWith (· + ·) x ms))).map fun x_1 =>
              (x_1, (localOfbCache (([], false) : FlagState 128).1 iv x,
                (([], false) : FlagState 128).2 ||
                localOfbFlag (([], false) : FlagState 128).1 iv x))).toOuterMeasure
            {x : Bool × FlagState 128 | x.2.repeated = true} =
        (((PMF.uniformOfFintype (BitString 128)).bind fun u =>
          (uniformBlocks (n := 128) k).map (u, ·)).bind fun p =>
            (ProbComp.eval (D (List.zipWith (· + ·) (p.1 :: p.2) ms))).map fun b =>
              (b, (localOfbCache [(iv, p.1)] p.1 p.2,
                localOfbFlag [(iv, p.1)] p.1 p.2))).toOuterMeasure
            {x : Bool × FlagState 128 | x.2.repeated = true} := by
      congr 2
      rw [PMF.bind_bind, PMF.bind_bind]
      refine congrArg _ (funext fun u => ?_)
      rw [PMF.bind_map, PMF.bind_map]
      simp [Function.comp_def, localOfbCache, localOfbFlag]
    rw [heq, toOuterMeasure_snd_repeated_bind]
    refine (PMF.toOuterMeasure_mono _ (t := {p : BitString 128 × List (BitString 128) |
        ¬goodChain ([iv] : List (BitString 128)) p.1 (List.replicate k 0) p.2}) ?_).trans ?_
    · change {p : BitString 128 × List (BitString 128) |
          localOfbFlag [(iv, p.1)] p.1 p.2 = true} ∩
          ↑((PMF.uniformOfFintype (BitString 128)).bind fun u =>
            (uniformBlocks (n := 128) k).map (u, ·)).support ⊆
        {p : BitString 128 × List (BitString 128) |
          ¬goodChain ([iv] : List (BitString 128)) p.1 (List.replicate k 0) p.2}
      rintro p ⟨hflag, hp⟩
      have hlen2 : p.2.length = k := length_snd_of_mem_support_uniformDraws hp
      have hg := not_goodChain_of_localOfbFlag [(iv, p.1)] p.1 p.2 (by simpa using hflag)
      simpa [hlen2] using hg
    · have hbad := toOuterMeasure_badChain_le (List.replicate k (0 : BitString 128)) [iv]
      rw [List.length_replicate, List.length_singleton, Nat.mul_one] at hbad
      exact hbad.trans (le_of_eq (by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.add_comm]))

private theorem isQueryBounded_acasCbcOneTimeReduction (iv : BitString 128)
    (ecs : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    ProbOracleComp.IsQueryBounded (acasCbcOneTimeReduction iv ecs D) ecs.length := by
  refine (OracleComp.IsCostBounded.bind (isQueryBounded_cbcChainQueries iv ecs) fun cs =>
    ProbOracleComp.isCostBounded_sample (fun _ => 1) (D cs)).mono ?_
  simp

private theorem isQueryBounded_acasOfbOneTimeReduction (iv : BitString 128)
    (ms : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    ProbOracleComp.IsQueryBounded (acasOfbOneTimeReduction iv ms D) ms.length := by
  refine (OracleComp.IsCostBounded.bind (isQueryBounded_ofbChainQueries iv ms.length) fun ks =>
    ProbOracleComp.isCostBounded_sample (fun _ => 1)
      (D (List.zipWith (· + ·) ks ms))).mono ?_
  simp

private theorem eval_acasCbcOneTimeReduction_real (gst : FixedBytes 4)
    (ecs : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    ProbComp.eval (PRF.realExperiment (fun k => ⇑(aes256 k))
        (acasCbcOneTimeReduction (acasIVBits gst) ecs D)) =
      acasCbcOneTimeGame gst ecs D := by
  simp only [PRF.realExperiment, acasCbcOneTimeReduction, acasCbcOneTimeGame,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, run_cbcChainQueries,
    pure_bind, encryptRECS]

private theorem eval_acasOfbOneTimeReduction_real (gst : FixedBytes 4)
    (ms : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    ProbComp.eval (PRF.realExperiment (fun k => ⇑(aes256 k))
        (acasOfbOneTimeReduction (acasIVBits gst) ms D)) =
      acasOfbOneTimeGame gst ms D := by
  simp only [PRF.realExperiment, acasOfbOneTimeReduction, acasOfbOneTimeGame,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, run_ofbChainQueries,
    pure_bind, ofbEncryptBlocks]

private theorem eval_acasCbcOneTimeReduction_freshStep (iv : BitString 128)
    (ecs : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    (ProbOracleComp.runWith freshStep
        (acasCbcOneTimeReduction iv ecs D) ([], false)).map Prod.fst =
      idealBlocksGame ecs.length D := by
  have hmap : ∀ p : PMF Bool, p.map (fun x => x) = p := PMF.map_id
  simp only [acasCbcOneTimeReduction, idealBlocksGame, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, runWith_freshStep_cbcChain, PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_map, hmap]

private theorem eval_acasOfbOneTimeReduction_freshStep (iv : BitString 128)
    (ms : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    (ProbOracleComp.runWith freshStep
        (acasOfbOneTimeReduction iv ms D) ([], false)).map Prod.fst =
      idealBlocksGame ms.length D := by
  have hmap : ∀ p : PMF Bool, p.map (fun x => x) = p := PMF.map_id
  simp only [acasOfbOneTimeReduction, idealBlocksGame, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, runWith_freshStep_ofbChain, PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_map, hmap]
  conv_rhs =>
    rw [← map_zipWith_uniformBlocks ms]
    simp only [PMF.bind_map, Function.comp_def]

private theorem acas_cbc_oneTime_ideal_advantage_le (gst : FixedBytes 4)
    (ecs : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    (Game.advantage (acasCbcOneTimeGame gst ecs D) (idealBlocksGame ecs.length D) : ℝ) ≤
      PRP.advantage aes256 (acasCbcOneTimeReduction (acasIVBits gst) ecs D) +
        2 * ((ecs.length.choose 2 : ℝ) / 2 ^ 128) := by
  rw [← eval_acasCbcOneTimeReduction_real]
  have hprp :
      (PRF.advantage (fun k => ⇑(aes256 k))
          (acasCbcOneTimeReduction (acasIVBits gst) ecs D) : ℝ) ≤
        PRP.advantage aes256 (acasCbcOneTimeReduction (acasIVBits gst) ecs D) +
          ((ecs.length.choose 2 : ℝ) / 2 ^ 128) := by
    have h := PRP.prfAdvantage_le_advantage_add aes256
      (isQueryBounded_acasCbcOneTimeReduction (acasIVBits gst) ecs D)
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hfresh :=
    advantage_idealExperiment_freshStep_le (acasCbcOneTimeReduction (acasIVBits gst) ecs D)
  rw [eval_acasCbcOneTimeReduction_freshStep] at hfresh
  have hbad := toOuterMeasure_bad_cbcOneTime_le (acasIVBits gst) ecs D
  ennreal_to_real at hbad
  have hbad' :
      ((ProbOracleComp.runWith freshStep
        (acasCbcOneTimeReduction (acasIVBits gst) ecs D) ([], false)).toOuterMeasure
        {x | x.2.repeated = true}).toReal ≤ (ecs.length.choose 2 : ℝ) / 2 ^ 128 := by
    exact hbad.trans_eq (by ring)
  have htri :
      (Game.advantage
          (ProbComp.eval (PRF.realExperiment (fun k => ⇑(aes256 k))
            (acasCbcOneTimeReduction (acasIVBits gst) ecs D)))
          (idealBlocksGame ecs.length D) : ℝ) ≤
        Game.advantage
            (ProbComp.eval (PRF.realExperiment (fun k => ⇑(aes256 k))
              (acasCbcOneTimeReduction (acasIVBits gst) ecs D)))
            (ProbComp.eval (PRF.idealExperiment
              (acasCbcOneTimeReduction (acasIVBits gst) ecs D))) +
          Game.advantage
            (ProbComp.eval (PRF.idealExperiment
              (acasCbcOneTimeReduction (acasIVBits gst) ecs D)))
            (idealBlocksGame ecs.length D) := by
    exact_mod_cast Game.advantage_triangle _ _ _
  linarith

private theorem acas_ofb_oneTime_ideal_advantage_le (gst : FixedBytes 4)
    (ms : List (BitString 128)) (D : List (BitString 128) → ProbComp Bool) :
    (Game.advantage (acasOfbOneTimeGame gst ms D) (idealBlocksGame ms.length D) : ℝ) ≤
      PRP.advantage aes256 (acasOfbOneTimeReduction (acasIVBits gst) ms D) +
        2 * ((ms.length.choose 2 : ℝ) / 2 ^ 128) := by
  rw [← eval_acasOfbOneTimeReduction_real]
  have hprp :
      (PRF.advantage (fun k => ⇑(aes256 k))
          (acasOfbOneTimeReduction (acasIVBits gst) ms D) : ℝ) ≤
        PRP.advantage aes256 (acasOfbOneTimeReduction (acasIVBits gst) ms D) +
          ((ms.length.choose 2 : ℝ) / 2 ^ 128) := by
    have h := PRP.prfAdvantage_le_advantage_add aes256
      (isQueryBounded_acasOfbOneTimeReduction (acasIVBits gst) ms D)
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hfresh :=
    advantage_idealExperiment_freshStep_le (acasOfbOneTimeReduction (acasIVBits gst) ms D)
  rw [eval_acasOfbOneTimeReduction_freshStep] at hfresh
  have hbad := toOuterMeasure_bad_ofbOneTime_le (acasIVBits gst) ms D
  ennreal_to_real at hbad
  have hbad' :
      ((ProbOracleComp.runWith freshStep
        (acasOfbOneTimeReduction (acasIVBits gst) ms D) ([], false)).toOuterMeasure
        {x | x.2.repeated = true}).toReal ≤ (ms.length.choose 2 : ℝ) / 2 ^ 128 := by
    exact hbad.trans_eq (by ring)
  have htri :
      (Game.advantage
          (ProbComp.eval (PRF.realExperiment (fun k => ⇑(aes256 k))
            (acasOfbOneTimeReduction (acasIVBits gst) ms D)))
          (idealBlocksGame ms.length D) : ℝ) ≤
        Game.advantage
            (ProbComp.eval (PRF.realExperiment (fun k => ⇑(aes256 k))
              (acasOfbOneTimeReduction (acasIVBits gst) ms D)))
            (ProbComp.eval (PRF.idealExperiment
              (acasOfbOneTimeReduction (acasIVBits gst) ms D))) +
          Game.advantage
            (ProbComp.eval (PRF.idealExperiment
              (acasOfbOneTimeReduction (acasIVBits gst) ms D)))
            (idealBlocksGame ms.length D) := by
    exact_mod_cast Game.advantage_triangle _ _ _
  linarith

/-- **One-time deterministic-IV semantic security of ACAS CBC-mode RECS encryption (Eq. (7))**:
under a single fresh uniform 256-bit key with public deterministic ACAS IV `acasIVBits gst`, any
distinguisher `D` between two equal-length ECS block lists `ecs₀, ecs₁` achieves advantage at most
the two `aes256` PRP reduction advantages plus `4 * choose ecs₀.length 2 / 2 ^ 128`. -/
theorem acas_cbc_cpa_advantage_le (gst : FixedBytes 4)
    {ecs₀ ecs₁ : List (BitString 128)} (hlen : ecs₀.length = ecs₁.length)
    (D : List (BitString 128) → ProbComp Bool) :
    (Game.advantage (acasCbcOneTimeGame gst ecs₀ D) (acasCbcOneTimeGame gst ecs₁ D) : ℝ) ≤
      PRP.advantage aes256 (acasCbcOneTimeReduction (acasIVBits gst) ecs₀ D) +
        PRP.advantage aes256 (acasCbcOneTimeReduction (acasIVBits gst) ecs₁ D) +
          4 * ((ecs₀.length.choose 2 : ℝ) / 2 ^ 128) := by
  have h0 := acas_cbc_oneTime_ideal_advantage_le gst ecs₀ D
  have h1 := acas_cbc_oneTime_ideal_advantage_le gst ecs₁ D
  rw [← hlen] at h1
  have htwo := advantage_le_two (acasCbcOneTimeGame gst ecs₀ D) (idealBlocksGame ecs₀.length D)
    (acasCbcOneTimeGame gst ecs₁ D)
  linarith

/-- **PRG indistinguishability of Equation (2)'s `randomizationCiphertext` under a one-time key**:
under a fresh uniform 256-bit key with public deterministic IV `acasIVBits gst`, the `N`-block OFB
randomization stream `randomizationCiphertext key (acasIVBits gst) N` is indistinguishable from `N`
uniform independent 128-bit blocks up to the `aes256` PRP advantage plus `2 * choose N 2 / 2 ^ 128`.
-/
theorem acas_randomizationCiphertext_prg_advantage_le (gst : FixedBytes 4) (N : ℕ)
    (D : List (BitString 128) → ProbComp Bool) :
    (Game.advantage (acasOfbOneTimeGame gst (List.replicate N 0) D) (idealBlocksGame N D) : ℝ) ≤
      PRP.advantage aes256
          (acasOfbOneTimeReduction (acasIVBits gst) (List.replicate N 0) D) +
        2 * ((N.choose 2 : ℝ) / 2 ^ 128) := by
  simpa [List.length_replicate] using
    acas_ofb_oneTime_ideal_advantage_le gst (List.replicate N 0) D

/-- **One-time deterministic-IV semantic security of ACAS OFB-mode encryption (Eq. (2))**:
under a single fresh uniform 256-bit key with public deterministic ACAS IV `acasIVBits gst`, any
distinguisher `D` between two equal-length block sequences `ms₀, ms₁` achieves advantage at most
the two `aes256` PRP reduction advantages plus `4 * choose ms₀.length 2 / 2 ^ 128`. -/
theorem acas_ofb_cpa_advantage_le (gst : FixedBytes 4)
    {ms₀ ms₁ : List (BitString 128)} (hlen : ms₀.length = ms₁.length)
    (D : List (BitString 128) → ProbComp Bool) :
    (Game.advantage (acasOfbOneTimeGame gst ms₀ D) (acasOfbOneTimeGame gst ms₁ D) : ℝ) ≤
      PRP.advantage aes256 (acasOfbOneTimeReduction (acasIVBits gst) ms₀ D) +
        PRP.advantage aes256 (acasOfbOneTimeReduction (acasIVBits gst) ms₁ D) +
          4 * ((ms₀.length.choose 2 : ℝ) / 2 ^ 128) := by
  have h0 := acas_ofb_oneTime_ideal_advantage_le gst ms₀ D
  have h1 := acas_ofb_oneTime_ideal_advantage_le gst ms₁ D
  rw [← hlen] at h1
  have htwo := advantage_le_two (acasOfbOneTimeGame gst ms₀ D) (idealBlocksGame ms₀.length D)
    (acasOfbOneTimeGame gst ms₁ D)
  linarith

/-- **Deterministic/predictable-IV CBC CPA break for ACAS (Eqs. (3)–(4), (7))**: because
`acasIVBits gst` is publicly determinable from the subframe GST, reusing the same AES-256 key
across two CBC encryptions under `gst₁` and `gst₂` breaks multi-query IND-CPA with exact advantage
`1` for any distinct blocks `m₀ ≠ m₁`. -/
theorem acas_deterministicIV_cbc_cpa_advantage_eq_one (key : FixedBytes 32)
    (gst₁ gst₂ : FixedBytes 4) {m₀ m₁ : BitString 128} (hne : m₀ ≠ m₁) :
    Game.advantage
        (cbcPredictableIVGame (aes256 key) (acasIVBits gst₁) (acasIVBits gst₂) m₀ m₁ false)
        (cbcPredictableIVGame (aes256 key) (acasIVBits gst₁) (acasIVBits gst₂) m₀ m₁ true) =
      1 :=
  advantage_cbcPredictableIVGame_eq_one (aes256 key).injective
    (acasIVBits gst₁) (acasIVBits gst₂) m₀ m₁ hne

/-- **OFB same-IV keystream cancellation under ACAS**: encrypting two equal-length block sequences
`ms₀, ms₁` under the same `(key, acasIVBits gst)` cancels the keystream and reveals
`List.zipWith (· + ·) ms₀ ms₁`. -/
theorem acas_ofb_sameIV_reuse_cancel (key : FixedBytes 32) (gst : FixedBytes 4)
    {ms₀ ms₁ : List (BitString 128)} (hlen : ms₁.length = ms₀.length) :
    List.zipWith (· + ·)
        (ofbEncryptBlocks (aes256 key) (acasIVBits gst) ms₀)
        (ofbEncryptBlocks (aes256 key) (acasIVBits gst) ms₁) =
      List.zipWith (· + ·) ms₀ ms₁ :=
  ofbEncryptBlocks_zipWith_add_same_iv (aes256 key) (acasIVBits gst) hlen

/-- **OFB same-IV keystream reuse distinguisher under ACAS**: reusing the one-block keystream pad
`aes256 key (acasIVBits gst)` across two messages `m₀, m₁` achieves exact distinguishing advantage
`1 - 2⁻¹²⁸` against uniform 128-bit ciphertext pairs. -/
theorem acas_ofb_sameIV_reuse_advantage_eq (gst : FixedBytes 4) (m₀ m₁ : BitString 128) :
    let padDist : PMF (BitString 128) :=
      (PMF.uniformOfFintype (FixedBytes 32)).map fun key => aes256 key (acasIVBits gst)
    Game.advantage (streamIVReuseRealGame padDist m₀ m₁) (streamIVReuseIdealGame (n := 128) m₀ m₁) =
      1 - ((2 : ℝ≥0) ^ 128)⁻¹ :=
  advantage_streamIVReuseGame_eq _ m₀ m₁

/-- Distinguisher comparing the first block of the public OFB randomization stream (Eq. (2)) with
the first block of a CBC-encrypted RECS (Eq. (7)). -/
def acasSharedKeyCrossModeTest (ofb recs : List (BitString 128)) : Bool :=
  decide (ofb.head? = recs.head?)

/-- **Shared-key OFB/CBC cross-mode indistinguishability break in ACAS (Eqs. (2)–(4), (7))**:
because ACAS reuses the same key `K'_{j + SLRECS}` and deterministic `acasIVBits gst` for both the
public OFB randomization stream `randomizationCiphertext` (Eq. (2)) and CBC RECS encryption
(Eq. (7)), the first OFB block equals the CBC encryption of `0`. Hence `acasSharedKeyCrossModeTest`
distinguishes an ECS starting with `0` from an ECS starting with any `m ≠ 0` with advantage `1`. -/
theorem acas_sharedKey_ofb_cbc_distinguisher_eq_one (osnmaKey : ℕ → List Byte)
    (j slrecs N : ℕ) (hN : 0 < N) (gst : FixedBytes 4) {m : BitString 128} (hm : m ≠ 0) :
    let key := slrecsDecryptionKey osnmaKey j slrecs
    let iv := acasIVBits gst
    let cOfb := randomizationCiphertext key iv N
    Game.advantage
        (PMF.pure (acasSharedKeyCrossModeTest cOfb (acasEncryptRECS osnmaKey j slrecs gst [0])))
        (PMF.pure (acasSharedKeyCrossModeTest cOfb (acasEncryptRECS osnmaKey j slrecs gst [m]))) =
      1 := by
  intro key iv cOfb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hofbHead : cOfb.head? = some (aes256 key iv) := by
    simp [cOfb, randomizationCiphertext, ofbEncryptBlocks, List.replicate_succ, ofbChain]
  have hzero : (acasEncryptRECS osnmaKey j slrecs gst [0]).head? = some (aes256 key iv) := by
    simp [acasEncryptRECS, encryptRECS, key, iv]
  have hnonzero :
      (acasEncryptRECS osnmaKey j slrecs gst [m]).head? = some (aes256 key (iv + m)) := by
    simp [acasEncryptRECS, encryptRECS, key, iv]
  have hne : aes256 key iv ≠ aes256 key (iv + m) := by
    intro h
    have hinj : iv = iv + m := (aes256 key).injective h
    have hm0 : m = 0 := by
      have := congrArg (iv + ·) hinj
      simpa using this.symm
    exact hm hm0
  simp [acasSharedKeyCrossModeTest, hofbHead, hzero, hnonzero, hne, Game.advantage,
    Game.succProbability]

attribute [nolint defsWithUnderscore]
  acasCbcOneTimeGame acasCbcOneTimeReduction acasDecryptRECS acasEncryptRECS
  acasIV acasIVBits acasOfbOneTimeGame acasOfbOneTimeReduction
  acasRandomizationCiphertext acasSharedKeyCrossModeTest aes256
  bitStringToFixedBytes decryptRECS encryptRECS
  fixedBytesBitStringEquiv fixedBytesToBitString fixedBytesToNatBE
  idealBlocksGame ivPlaintext ivPlaintextOfNat
  randAllocationEquiv randBlockIndex randByteAt randByteOffset
  randomDelayMs randomDelayPeriods randomDelaySeconds randomizationCiphertext
  recsDecryptionKey slrecsDecryptionKey truncMSB

end Papers.arxiv_2204_14026
