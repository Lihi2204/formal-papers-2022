module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernandez-Hernandez, Simon Cancela,
   Rafael Terris-Gallego, Gonzalo Seco-Granados, José A. López-Salcedo, C. O'Driscoll, J.
   Winkel, A. dalla Chiara, C. Sarto, Vincent Rijmen, Daniel Blonski, Javier de Blas,
   "Semi-Assisted Signal Authentication based on Galileo ACAS", arXiv:2204.14026,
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

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cryptographic Operations for Galileo ACAS Semi-Assisted Authentication

Formalizes the cryptographic operations described in Section "Cryptographic Operations"
(Equations (1)–(7)) of *Semi-Assisted Signal Authentication based on Galileo ACAS*
(`arXiv:2204.14026`), built directly on `CslibFrontier`'s SHA-256 (`Cslib.Crypto.SHA2.sha256`),
big-endian byte/bit strings (`Cslib.Crypto.FixedBytes`, `Cslib.BitString`), and symmetric
block-cipher modes of operation (`Cslib.Crypto.ofbEncryptBlocks`, `Cslib.Crypto.cbcEncryptBlocks`,
`Cslib.Crypto.cbcDecryptBlocks`).

## Main definitions

* `Papers.arxiv_2204_14026.fixedBytesBitStringEquiv`: big-endian bijection between `FixedBytes n`
  and `BitString (8 * n)`.
* `Papers.arxiv_2204_14026.recsDecryptionKey`, `slrecsDecryptionKey`: SHA-256 RECS decryption
  key derivation `K'_j = SHA256(K_j)` and Slow-RECS offset indexing (Eq. (1)).
* `Papers.arxiv_2204_14026.ivPlaintext`, `acasIV`, `acasIVBits`: 128-bit GST plaintext padding
  `P_j = (GST_{SF,j} | 0^96)` (Eq. (4)) and truncated SHA-256 initialization vector
  `IV = trunc(128, SHA256(P_j))` (Eq. (3)).
* `Papers.arxiv_2204_14026.randomizationCiphertext`: OFB-mode zero-plaintext ciphertext block
  stream `(C_1, ..., C_N) = AES256_OFB(K'_{j+SLRECS}, 0, IV)` (Eq. (2)).
* `Papers.arxiv_2204_14026.randAllocationEquiv`, `randByteAt`, `randomDelayPeriods`,
  `randomDelayMs`, `randomDelaySeconds`: 48-byte-per-epoch randomization byte allocation (Eq. (5))
  and modulo random delay `Δτ_i^k = B_i^k mod (Δτ_MAX + 1)` in 8-ms periods (Eq. (6)).
* `Papers.arxiv_2204_14026.encryptRECS`, `decryptRECS`, `acasEncryptRECS`, `acasDecryptRECS`:
  CBC-mode RECS encryption and decryption (Eq. (7)).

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
* `acasDecryptRECS_acasEncryptRECS`: full system-to-receiver ECS recovery round-trip under any
  256-bit-key, 128-bit-block permutation.
* `acas_cbc_cpa_advantage_le`, `acas_ofb_cpa_advantage_le`: CPA advantage bounds specialized from
  `CslibFrontier` to 256-bit keys and 128-bit blocks.
-/

public section

namespace Papers.arxiv_2204_14026

open Cslib Cslib.Crypto Cslib.BitString

/-! ### Big-endian byte/bit-string bridge -/

/-- Convert `n` bytes (`FixedBytes n`) to an `8 * n`-bit string in big-endian bit order. -/
def fixedBytesToBitString {n : ℕ} (x : FixedBytes n) : BitString (8 * n) :=
  fun i => (bytesToBitsBE x.toList).get ⟨i.val, by simp⟩

/-- Convert an `8 * n`-bit string to `n` bytes (`FixedBytes n`) in big-endian bit order. -/
def bitStringToFixedBytes {n : ℕ} (b : BitString (8 * n)) : FixedBytes n :=
  bitsToFixedBytesBE n (List.ofFn b)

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

/-! ### Equation (2): OFB-mode randomization ciphertext generation -/

/-- **Equation (2)** (`paper.md:106`): `N`-block 128-bit ciphertext stream
`(C_1, ..., C_N) = AES256_OFB(K'_{j+SLRECS}, 0, IV)` generated by encrypting `N` all-zero blocks
in OFB mode. Parameterized by any 256-bit-key, 128-bit-block permutation `cipher` (instantiated
by FIPS-197 AES-256 in operational ACAS). -/
def randomizationCiphertext (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) : List (BitString 128) :=
  ofbEncryptBlocks (cipher key) iv (List.replicate N 0)

/-- The randomization ciphertext stream has exactly `N` 128-bit blocks. -/
@[simp]
theorem length_randomizationCiphertext (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    (randomizationCiphertext cipher key iv N).length = N := by
  simp [randomizationCiphertext]

private theorem zipWith_add_replicate_zero {n : ℕ} :
    ∀ (ks : List (BitString n)), List.zipWith (· + ·) ks (List.replicate ks.length 0) = ks
  | [] => rfl
  | k :: ks => by
    simp [List.replicate_succ, zipWith_add_replicate_zero ks]

/-- Because the OFB plaintext in Equation (2) and Figure 6 (`paper.md:149`) is identically zero,
`(C_1, ..., C_N)` equals the pure OFB keystream chain `ofbChain (cipher key) iv N`. -/
theorem randomizationCiphertext_eq_ofbChain (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    randomizationCiphertext cipher key iv N = ofbChain (cipher key) iv N := by
  unfold randomizationCiphertext ofbEncryptBlocks
  rw [List.length_replicate]
  simpa [length_ofbChain] using zipWith_add_replicate_zero (ofbChain (cipher key) iv N)

/-- By the structural equivalence between OFB chains and zero-block CBC encryption
(`Cslib.Crypto.ofbChain_eq_cbcEncryptBlocks_replicate_zero`), the randomization stream of
Equation (2) equals the CBC encryption of `N` all-zero blocks. -/
theorem randomizationCiphertext_eq_cbc_zero (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    randomizationCiphertext cipher key iv N =
      cbcEncryptBlocks (cipher key) iv (List.replicate N 0) := by
  rw [randomizationCiphertext_eq_ofbChain, ofbChain_eq_cbcEncryptBlocks_replicate_zero]

/-- OFB decryption of the randomization ciphertext recovers the `N` all-zero plaintext blocks. -/
theorem ofbDecrypt_randomizationCiphertext (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (N : ℕ) :
    ofbDecryptBlocks (cipher key) iv (randomizationCiphertext cipher key iv N) =
      List.replicate N 0 :=
  ofbDecryptBlocks_ofbEncryptBlocks (cipher key) iv (List.replicate N 0)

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

/-! ### Equation (7): CBC-mode RECS encryption, decryption, and end-to-end recovery -/

/-- System-side CBC re-encryption of an Encrypted Code Sequence (ECS) into a RECS
(Figure 1, `paper.md:34, 154`). -/
def encryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (ecs : List (BitString 128)) :
    List (BitString 128) :=
  cbcEncryptBlocks (cipher key) iv ecs

/-- **Equation (7)** (`paper.md:154`): receiver-side CBC decryption of a RECS into an ECS,
`ECS_{j,i} = AES256_CBC^{-1}(K'_{j+SLRECS}, RECS_{j,i}, IV)`. -/
def decryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (recs : List (BitString 128)) :
    List (BitString 128) :=
  cbcDecryptBlocks (cipher key).symm iv recs

/-- CBC RECS encryption preserves the number of 128-bit blocks. -/
@[simp]
theorem length_encryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (ecs : List (BitString 128)) :
    (encryptRECS cipher key iv ecs).length = ecs.length :=
  length_cbcEncryptBlocks (cipher key) iv ecs

/-- CBC RECS decryption preserves the number of 128-bit blocks. -/
@[simp]
theorem length_decryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (recs : List (BitString 128)) :
    (decryptRECS cipher key iv recs).length = recs.length :=
  length_cbcDecryptBlocks (cipher key).symm iv recs

/-- Exact round-trip correctness of Equation (7): decrypting `encryptRECS` with the same key and
IV recovers the exact original ECS block list. -/
@[simp]
theorem decryptRECS_encryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (ecs : List (BitString 128)) :
    decryptRECS cipher key iv (encryptRECS cipher key iv ecs) = ecs :=
  cbcDecryptBlocks_cbcEncryptBlocks_perm (cipher key) iv ecs

/-- Right-inverse property of Equation (7): re-encrypting a decrypted RECS recovers the RECS. -/
@[simp]
theorem encryptRECS_decryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (key : FixedBytes 32) (iv : BitString 128) (recs : List (BitString 128)) :
    encryptRECS cipher key iv (decryptRECS cipher key iv recs) = recs :=
  cbcEncryptBlocks_cbcDecryptBlocks (cipher key).right_inv iv recs

/-- Full ACAS system-side RECS publication pipeline combining Equations (1), (3), (4), SLRECS
indexing, and CBC encryption (Figure 1, Eq. (7)). -/
def acasEncryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (osnmaKey : ℕ → List Byte) (j slrecs : ℕ) (gst : FixedBytes 4)
    (ecs : List (BitString 128)) : List (BitString 128) :=
  encryptRECS cipher (slrecsDecryptionKey osnmaKey j slrecs) (acasIVBits gst) ecs

/-- Full ACAS receiver-side RECS decryption pipeline combining Equations (1), (3), (4), SLRECS
indexing, and Equation (7). -/
def acasDecryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (osnmaKey : ℕ → List Byte) (j slrecs : ℕ) (gst : FixedBytes 4)
    (recs : List (BitString 128)) : List (BitString 128) :=
  decryptRECS cipher (slrecsDecryptionKey osnmaKey j slrecs) (acasIVBits gst) recs

/-- End-to-end cryptographic correctness of Galileo ACAS (Eqs. (1), (3), (4), (7)): once the
receiver obtains the OSNMA key `K_{j + SLRECS}`, decrypting the published RECS recovers the
original encrypted code sequence `ECS` identically. -/
theorem acasDecryptRECS_acasEncryptRECS (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (osnmaKey : ℕ → List Byte) (j slrecs : ℕ) (gst : FixedBytes 4)
    (ecs : List (BitString 128)) :
    acasDecryptRECS cipher osnmaKey j slrecs gst
      (acasEncryptRECS cipher osnmaKey j slrecs gst ecs) = ecs :=
  decryptRECS_encryptRECS cipher (slrecsDecryptionKey osnmaKey j slrecs) (acasIVBits gst) ecs

/-! ### CPA security bounds for 256-bit-key, 128-bit-block CBC and OFB modes -/

/-- Left-or-right IND-CPA advantage bound for CBC encryption with a 256-bit-key, 128-bit-block
permutation `cipher` under fresh random IVs, specialized directly from
`Cslib.Crypto.advantage_cbcCpaGame_le`. -/
theorem acas_cbc_cpa_advantage_le (cipher : FixedBytes 32 → Equiv.Perm (BitString 128)) (ℓ : ℕ)
    {adversary : BlockModeAdversary 128} {K : ℕ}
    (h : OracleComp.IsCostBounded (blockModeCost ℓ) adversary K) :
    (Game.advantage (cbcCpaGame (fun k => ⇑(cipher k)) ℓ false adversary)
        (cbcCpaGame (fun k => ⇑(cipher k)) ℓ true adversary) : ℝ) ≤
      PRP.advantage cipher (cbcReduction ℓ false adversary) +
        PRP.advantage cipher (cbcReduction ℓ true adversary) +
        4 * ((K.choose 2 : ℝ) / 2 ^ 128) :=
  advantage_cbcCpaGame_le cipher ℓ h

/-- Left-or-right IND-CPA advantage bound for OFB mode with a 256-bit-key, 128-bit-block
permutation `cipher` under fresh random IVs, specialized directly from
`Cslib.Crypto.advantage_ofbCpaGame_le`. -/
theorem acas_ofb_cpa_advantage_le (cipher : FixedBytes 32 → Equiv.Perm (BitString 128)) (ℓ : ℕ)
    {adversary : BlockModeAdversary 128} {K : ℕ}
    (h : OracleComp.IsCostBounded (blockModeCost ℓ) adversary K) :
    (Game.advantage (ofbCpaGame (fun k => ⇑(cipher k)) ℓ false adversary)
        (ofbCpaGame (fun k => ⇑(cipher k)) ℓ true adversary) : ℝ) ≤
      PRF.advantage (fun k => ⇑(cipher k)) (ofbReduction ℓ false adversary) +
        PRF.advantage (fun k => ⇑(cipher k)) (ofbReduction ℓ true adversary) +
        2 * ((K : ℝ) * (K + ℓ) / 2 ^ 128) :=
  advantage_ofbCpaGame_le (fun k => ⇑(cipher k)) ℓ h

end Papers.arxiv_2204_14026
