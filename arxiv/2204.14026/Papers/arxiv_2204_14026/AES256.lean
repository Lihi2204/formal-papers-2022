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

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Logic.Equiv.Defs

/-!
# Concrete FIPS-197 AES-256 Block Cipher

Implements the concrete 256-bit-key, 128-bit-block Advanced Encryption Standard (AES-256, `Nk = 8`,
`Nb = 4`, `Nr = 14`) per NIST FIPS-197, exposing `aes256Bytes : FixedBytes 32 → Equiv.Perm
(FixedBytes 16)` as an exact keyed permutation (with `.symm` equal to the FIPS-197 inverse cipher)
and verifying the official FIPS-197 Appendix C.3 test vector (`aes256Bytes_fips197_testVector`).

## Main definitions

* `Papers.arxiv_2204_14026.gfMul`, `Papers.arxiv_2204_14026.aesSboxByte`: `GF(2^8)` arithmetic
  modulo `x^8 + x^4 + x^3 + x + 1` (`0x11b`) and the FIPS-197 S-box.
* `Papers.arxiv_2204_14026.AesState`, `Papers.arxiv_2204_14026.aesKeyExpansion256`: materialized
  4×4 column-major state and 15-round (60-word) AES-256 key schedule.
* `Papers.arxiv_2204_14026.aes256Bytes`: concrete FIPS-197 AES-256 keyed permutation on
  `FixedBytes 16`.

## Main results

* `Papers.arxiv_2204_14026.aes256Bytes_fips197_testVector`: verified FIPS-197 Appendix C.3
  AES-256 encryption and decryption test vector.
-/

public section

namespace Papers.arxiv_2204_14026

open Cslib.Crypto

/-! ### GF(2^8) arithmetic modulo x^8 + x^4 + x^3 + x + 1 -/

/-- Multiplication by `x` (`0x02`) in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1` (FIPS-197 §4.2.1).
-/
def xtimeBV (x : BitVec 8) : BitVec 8 :=
  (x <<< 1) ^^^ (if x.msb then 0x1b else 0x00)

private theorem bitvec_shiftLeft_xor (a b : BitVec 8) (n : ℕ) :
    (a ^^^ b) <<< n = (a <<< n) ^^^ (b <<< n) := by
  ext i hi
  simp [Bool.and_xor_distrib_left]

private theorem xtimeBV_xor (a b : BitVec 8) :
    xtimeBV (a ^^^ b) = xtimeBV a ^^^ xtimeBV b := by
  unfold xtimeBV
  rw [bitvec_shiftLeft_xor, BitVec.msb_xor]
  cases ha : a.msb <;> cases hb : b.msb <;>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BitVec.ofNat_eq_ofNat,
      BitVec.xor_zero]
  · ac_rfl
  · ac_rfl
  · calc (a <<< 1 ^^^ b <<< 1)
        = (a <<< 1 ^^^ b <<< 1) ^^^ (27 ^^^ 27) := by rw [BitVec.xor_self, BitVec.xor_zero]
      _ = (a <<< 1 ^^^ 27) ^^^ (b <<< 1 ^^^ 27) := by ac_rfl

private def gfMulStep (acc aa bb : BitVec 8) : BitVec 8 × BitVec 8 × BitVec 8 :=
  (if bb.getLsbD 0 then acc ^^^ aa else acc, xtimeBV aa, bb >>> 1)

/-- Multiplication in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1` (FIPS-197 §4.2.1). -/
def gfMul (a b : BitVec 8) : BitVec 8 :=
  let s0 := (0, a, b)
  let s1 := gfMulStep s0.1 s0.2.1 s0.2.2
  let s2 := gfMulStep s1.1 s1.2.1 s1.2.2
  let s3 := gfMulStep s2.1 s2.2.1 s2.2.2
  let s4 := gfMulStep s3.1 s3.2.1 s3.2.2
  let s5 := gfMulStep s4.1 s4.2.1 s4.2.2
  let s6 := gfMulStep s5.1 s5.2.1 s5.2.2
  let s7 := gfMulStep s6.1 s6.2.1 s6.2.2
  (gfMulStep s7.1 s7.2.1 s7.2.2).1

/-- Multiplicative inverse in `GF(2^8)` via `x^254`, mapping `0 ↦ 0` (FIPS-197 §5.1.1). -/
def gfInv (x : BitVec 8) : BitVec 8 :=
  let x2 := gfMul x x
  let x4 := gfMul x2 x2
  let x8 := gfMul x4 x4
  let x16 := gfMul x8 x8
  let x32 := gfMul x16 x16
  let x64 := gfMul x32 x32
  let x128 := gfMul x64 x64
  gfMul x2 (gfMul x4 (gfMul x8 (gfMul x16 (gfMul x32 (gfMul x64 x128)))))

/-- Doubling in `GF(2^8)` (`0x02 * x`). -/
def gfMul2 (x : BitVec 8) : BitVec 8 := xtimeBV x

/-- Multiplication by `0x03` in `GF(2^8)`. -/
def gfMul3 (x : BitVec 8) : BitVec 8 := xtimeBV x ^^^ x

/-- Multiplication by `0x04` in `GF(2^8)`. -/
def gfMul4 (x : BitVec 8) : BitVec 8 := xtimeBV (gfMul2 x)

/-- Multiplication by `0x08` in `GF(2^8)`. -/
def gfMul8 (x : BitVec 8) : BitVec 8 := xtimeBV (gfMul4 x)

/-- Multiplication by `0x09` in `GF(2^8)`. -/
def gfMul9 (x : BitVec 8) : BitVec 8 := gfMul8 x ^^^ x

/-- Multiplication by `0x0b` in `GF(2^8)`. -/
def gfMul11 (x : BitVec 8) : BitVec 8 := gfMul8 x ^^^ gfMul2 x ^^^ x

/-- Multiplication by `0x0d` in `GF(2^8)`. -/
def gfMul13 (x : BitVec 8) : BitVec 8 := gfMul8 x ^^^ gfMul4 x ^^^ x

/-- Multiplication by `0x0e` in `GF(2^8)`. -/
def gfMul14 (x : BitVec 8) : BitVec 8 := gfMul8 x ^^^ gfMul4 x ^^^ gfMul2 x

private theorem gfMul2_xor (a b : BitVec 8) : gfMul2 (a ^^^ b) = gfMul2 a ^^^ gfMul2 b :=
  xtimeBV_xor a b

private theorem gfMul3_xor (a b : BitVec 8) : gfMul3 (a ^^^ b) = gfMul3 a ^^^ gfMul3 b := by
  simp only [gfMul3, xtimeBV_xor]
  ac_rfl

private theorem gfMul4_xor (a b : BitVec 8) : gfMul4 (a ^^^ b) = gfMul4 a ^^^ gfMul4 b := by
  simp only [gfMul4, gfMul2_xor, xtimeBV_xor]

private theorem gfMul8_xor (a b : BitVec 8) : gfMul8 (a ^^^ b) = gfMul8 a ^^^ gfMul8 b := by
  simp only [gfMul8, gfMul4_xor, xtimeBV_xor]

private theorem gfMul9_xor (a b : BitVec 8) : gfMul9 (a ^^^ b) = gfMul9 a ^^^ gfMul9 b := by
  simp only [gfMul9, gfMul8_xor]
  ac_rfl

private theorem gfMul11_xor (a b : BitVec 8) : gfMul11 (a ^^^ b) = gfMul11 a ^^^ gfMul11 b := by
  simp only [gfMul11, gfMul8_xor, gfMul2_xor]
  ac_rfl

private theorem gfMul13_xor (a b : BitVec 8) : gfMul13 (a ^^^ b) = gfMul13 a ^^^ gfMul13 b := by
  simp only [gfMul13, gfMul8_xor, gfMul4_xor]
  ac_rfl

private theorem gfMul14_xor (a b : BitVec 8) : gfMul14 (a ^^^ b) = gfMul14 a ^^^ gfMul14 b := by
  simp only [gfMul14, gfMul8_xor, gfMul4_xor, gfMul2_xor]
  ac_rfl

/-! ### Helper for shallow 16×16 exhaustive BitVec 8 verification -/

private theorem forall_bitvec8_of_grid (P : BitVec 8 → Prop) [DecidablePred P]
    (h : (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo => decide (P (BitVec.ofNat 8 (16 * hi + lo))))) = true)
    (x : BitVec 8) : P x := by
  have hhi : x.toNat / 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hlo : x.toNat % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp h (x.toNat / 16) hhi
  have h2 := List.all_eq_true.mp h1 (x.toNat % 16) hlo
  have hdiv : 16 * (x.toNat / 16) + x.toNat % 16 = x.toNat := by omega
  rw [hdiv, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2
  exact of_decide_eq_true h2

/-! ### FIPS-197 S-box and Inverse S-box (algebraic + lookup table) -/

/-- FIPS-197 forward S-box via algebraic `GF(2^8)` inverse and affine transform (Section 5.1.1).
-/
def aesSboxAlgebraic (x : BitVec 8) : BitVec 8 :=
  let b := gfInv x
  b ^^^ b.rotateLeft 1 ^^^ b.rotateLeft 2 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 4 ^^^ 0x63

/-- FIPS-197 inverse S-box via inverse affine transform and `GF(2^8)` inverse (Section 5.3.2).
-/
def aesInvSboxAlgebraic (y : BitVec 8) : BitVec 8 :=
  gfInv (y.rotateLeft 1 ^^^ y.rotateLeft 3 ^^^ y.rotateLeft 6 ^^^ 0x05)

private def sboxRow (r : ℕ) : List (BitVec 8) :=
  match r with
  | 0 => [0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76]
  | 1 => [0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0]
  | 2 => [0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15]
  | 3 => [0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75]
  | 4 => [0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84]
  | 5 => [0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf]
  | 6 => [0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8]
  | 7 => [0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2]
  | 8 => [0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73]
  | 9 => [0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb]
  | 10 => [0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79]
  | 11 => [0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08]
  | 12 => [0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a]
  | 13 => [0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e]
  | 14 => [0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf]
  | _ => [0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16]

private def invSboxRow (r : ℕ) : List (BitVec 8) :=
  match r with
  | 0 => [0x52,0x09,0x6a,0xd5,0x30,0x36,0xa5,0x38,0xbf,0x40,0xa3,0x9e,0x81,0xf3,0xd7,0xfb]
  | 1 => [0x7c,0xe3,0x39,0x82,0x9b,0x2f,0xff,0x87,0x34,0x8e,0x43,0x44,0xc4,0xde,0xe9,0xcb]
  | 2 => [0x54,0x7b,0x94,0x32,0xa6,0xc2,0x23,0x3d,0xee,0x4c,0x95,0x0b,0x42,0xfa,0xc3,0x4e]
  | 3 => [0x08,0x2e,0xa1,0x66,0x28,0xd9,0x24,0xb2,0x76,0x5b,0xa2,0x49,0x6d,0x8b,0xd1,0x25]
  | 4 => [0x72,0xf8,0xf6,0x64,0x86,0x68,0x98,0x16,0xd4,0xa4,0x5c,0xcc,0x5d,0x65,0xb6,0x92]
  | 5 => [0x6c,0x70,0x48,0x50,0xfd,0xed,0xb9,0xda,0x5e,0x15,0x46,0x57,0xa7,0x8d,0x9d,0x84]
  | 6 => [0x90,0xd8,0xab,0x00,0x8c,0xbc,0xd3,0x0a,0xf7,0xe4,0x58,0x05,0xb8,0xb3,0x45,0x06]
  | 7 => [0xd0,0x2c,0x1e,0x8f,0xca,0x3f,0x0f,0x02,0xc1,0xaf,0xbd,0x03,0x01,0x13,0x8a,0x6b]
  | 8 => [0x3a,0x91,0x11,0x41,0x4f,0x67,0xdc,0xea,0x97,0xf2,0xcf,0xce,0xf0,0xb4,0xe6,0x73]
  | 9 => [0x96,0xac,0x74,0x22,0xe7,0xad,0x35,0x85,0xe2,0xf9,0x37,0xe8,0x1c,0x75,0xdf,0x6e]
  | 10 => [0x47,0xf1,0x1a,0x71,0x1d,0x29,0xc5,0x89,0x6f,0xb7,0x62,0x0e,0xaa,0x18,0xbe,0x1b]
  | 11 => [0xfc,0x56,0x3e,0x4b,0xc6,0xd2,0x79,0x20,0x9a,0xdb,0xc0,0xfe,0x78,0xcd,0x5a,0xf4]
  | 12 => [0x1f,0xdd,0xa8,0x33,0x88,0x07,0xc7,0x31,0xb1,0x12,0x10,0x59,0x27,0x80,0xec,0x5f]
  | 13 => [0x60,0x51,0x7f,0xa9,0x19,0xb5,0x4a,0x0d,0x2d,0xe5,0x7a,0x9f,0x93,0xc9,0x9c,0xef]
  | 14 => [0xa0,0xe0,0x3b,0x4d,0xae,0x2a,0xf5,0xb0,0xc8,0xeb,0xbb,0x3c,0x83,0x53,0x99,0x61]
  | _ => [0x17,0x2b,0x04,0x7e,0xba,0x77,0xd6,0x26,0xe1,0x69,0x14,0x63,0x55,0x21,0x0c,0x7d]

/-- Fast O(1)-branch FIPS-197 S-box on `BitVec 8` (Figure 7). -/
def aesSboxBV (x : BitVec 8) : BitVec 8 :=
  (sboxRow (x.toNat / 16)).getD (x.toNat % 16) 0

/-- Fast O(1)-branch FIPS-197 inverse S-box on `BitVec 8` (Figure 14). -/
def aesInvSboxBV (y : BitVec 8) : BitVec 8 :=
  (invSboxRow (y.toNat / 16)).getD (y.toNat % 16) 0

/-- Table lookup `aesSboxBV` matches the algebraic `GF(2^8)` definition on all 256 bytes. -/
theorem aesSboxBV_eq_algebraic (x : BitVec 8) : aesSboxBV x = aesSboxAlgebraic x :=
  forall_bitvec8_of_grid (fun y => aesSboxBV y = aesSboxAlgebraic y) (by decide +kernel) x

/-- Table lookup `aesInvSboxBV` matches the algebraic `GF(2^8)` definition on all 256 bytes. -/
theorem aesInvSboxBV_eq_algebraic (y : BitVec 8) : aesInvSboxBV y = aesInvSboxAlgebraic y :=
  forall_bitvec8_of_grid (fun z => aesInvSboxBV z = aesInvSboxAlgebraic z) (by decide +kernel) y

private theorem aesInvSboxBV_aesSboxBV (x : BitVec 8) : aesInvSboxBV (aesSboxBV x) = x :=
  forall_bitvec8_of_grid (fun y => aesInvSboxBV (aesSboxBV y) = y) (by decide) x

private theorem aesSboxBV_aesInvSboxBV (y : BitVec 8) : aesSboxBV (aesInvSboxBV y) = y :=
  forall_bitvec8_of_grid (fun z => aesSboxBV (aesInvSboxBV z) = z) (by decide) y

/-- FIPS-197 forward S-box on `Byte`. -/
def aesSboxByte (b : Byte) : Byte :=
  (aesSboxBV (BitVec.ofFin b)).toFin

/-- FIPS-197 inverse S-box on `Byte`. -/
def aesInvSboxByte (b : Byte) : Byte :=
  (aesInvSboxBV (BitVec.ofFin b)).toFin

/-- `aesSboxBV` as an exact `Equiv.Perm (BitVec 8)`. -/
def aesSboxBVPerm : Equiv.Perm (BitVec 8) where
  toFun := aesSboxBV
  invFun := aesInvSboxBV
  left_inv := aesInvSboxBV_aesSboxBV
  right_inv := aesSboxBV_aesInvSboxBV

/-! ### Materialized 4×4 AES State (4 columns × 4 bytes) -/

/-- One 4-byte column of the AES state (`b0` = row 0, ..., `b3` = row 3). -/
structure AesCol where
  /-- Row 0 byte. -/
  b0 : BitVec 8
  /-- Row 1 byte. -/
  b1 : BitVec 8
  /-- Row 2 byte. -/
  b2 : BitVec 8
  /-- Row 3 byte. -/
  b3 : BitVec 8
  deriving DecidableEq

/-- Materialized 16-byte (4×4 column-major) AES state, ensuring linear-time round evaluation in
kernel reductions. -/
structure AesState where
  /-- Column 0 (bytes 0..3). -/
  c0 : AesCol
  /-- Column 1 (bytes 4..7). -/
  c1 : AesCol
  /-- Column 2 (bytes 8..11). -/
  c2 : AesCol
  /-- Column 3 (bytes 12..15). -/
  c3 : AesCol
  deriving DecidableEq

private def aesColMap (f : BitVec 8 → BitVec 8) (c : AesCol) : AesCol :=
  ⟨f c.b0, f c.b1, f c.b2, f c.b3⟩

/-- Convert a `FixedBytes 16` array into a materialized `AesState`. -/
def fixedBytesToAesState (s : FixedBytes 16) : AesState where
  c0 := ⟨BitVec.ofFin (s ⟨0, by decide⟩), BitVec.ofFin (s ⟨1, by decide⟩),
    BitVec.ofFin (s ⟨2, by decide⟩), BitVec.ofFin (s ⟨3, by decide⟩)⟩
  c1 := ⟨BitVec.ofFin (s ⟨4, by decide⟩), BitVec.ofFin (s ⟨5, by decide⟩),
    BitVec.ofFin (s ⟨6, by decide⟩), BitVec.ofFin (s ⟨7, by decide⟩)⟩
  c2 := ⟨BitVec.ofFin (s ⟨8, by decide⟩), BitVec.ofFin (s ⟨9, by decide⟩),
    BitVec.ofFin (s ⟨10, by decide⟩), BitVec.ofFin (s ⟨11, by decide⟩)⟩
  c3 := ⟨BitVec.ofFin (s ⟨12, by decide⟩), BitVec.ofFin (s ⟨13, by decide⟩),
    BitVec.ofFin (s ⟨14, by decide⟩), BitVec.ofFin (s ⟨15, by decide⟩)⟩

/-- Convert a materialized `AesState` back to `FixedBytes 16`. -/
def aesStateToFixedBytes (s : AesState) (i : Fin 16) : Byte :=
  match i.val with
  | 0 => s.c0.b0.toFin
  | 1 => s.c0.b1.toFin
  | 2 => s.c0.b2.toFin
  | 3 => s.c0.b3.toFin
  | 4 => s.c1.b0.toFin
  | 5 => s.c1.b1.toFin
  | 6 => s.c1.b2.toFin
  | 7 => s.c1.b3.toFin
  | 8 => s.c2.b0.toFin
  | 9 => s.c2.b1.toFin
  | 10 => s.c2.b2.toFin
  | 11 => s.c2.b3.toFin
  | 12 => s.c3.b0.toFin
  | 13 => s.c3.b1.toFin
  | 14 => s.c3.b2.toFin
  | _ => s.c3.b3.toFin

/-- Equivalence between `FixedBytes 16` and `AesState`. -/
def fixedBytesAesStateEquiv : FixedBytes 16 ≃ AesState where
  toFun := fixedBytesToAesState
  invFun := aesStateToFixedBytes
  left_inv s := by
    funext i
    rcases i with ⟨v, hv⟩
    have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨
        v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv s := by
    rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    rfl

/-! ### Round transformations as `Equiv.Perm AesState` -/

/-- `SubBytes` permutation on `AesState` (FIPS-197 §5.1.1). -/
def subBytesPerm : Equiv.Perm AesState where
  toFun s := ⟨aesColMap aesSboxBV s.c0, aesColMap aesSboxBV s.c1,
    aesColMap aesSboxBV s.c2, aesColMap aesSboxBV s.c3⟩
  invFun s := ⟨aesColMap aesInvSboxBV s.c0, aesColMap aesInvSboxBV s.c1,
    aesColMap aesInvSboxBV s.c2, aesColMap aesInvSboxBV s.c3⟩
  left_inv s := by
    rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    simp [aesColMap, aesInvSboxBV_aesSboxBV]
  right_inv s := by
    rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    simp [aesColMap, aesSboxBV_aesInvSboxBV]

/-- `ShiftRows` permutation on `AesState` (FIPS-197 §5.1.2). -/
def shiftRowsPerm : Equiv.Perm AesState where
  toFun s :=
    ⟨⟨s.c0.b0, s.c1.b1, s.c2.b2, s.c3.b3⟩,
     ⟨s.c1.b0, s.c2.b1, s.c3.b2, s.c0.b3⟩,
     ⟨s.c2.b0, s.c3.b1, s.c0.b2, s.c1.b3⟩,
     ⟨s.c3.b0, s.c0.b1, s.c1.b2, s.c2.b3⟩⟩
  invFun s :=
    ⟨⟨s.c0.b0, s.c3.b1, s.c2.b2, s.c1.b3⟩,
     ⟨s.c1.b0, s.c0.b1, s.c3.b2, s.c2.b3⟩,
     ⟨s.c2.b0, s.c1.b1, s.c0.b2, s.c3.b3⟩,
     ⟨s.c3.b0, s.c2.b1, s.c1.b2, s.c0.b3⟩⟩
  left_inv s := by
    rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    rfl
  right_inv s := by
    rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    rfl

private def mixCol (c : AesCol) : AesCol :=
  ⟨gfMul2 c.b0 ^^^ gfMul3 c.b1 ^^^ c.b2 ^^^ c.b3,
   c.b0 ^^^ gfMul2 c.b1 ^^^ gfMul3 c.b2 ^^^ c.b3,
   c.b0 ^^^ c.b1 ^^^ gfMul2 c.b2 ^^^ gfMul3 c.b3,
   gfMul3 c.b0 ^^^ c.b1 ^^^ c.b2 ^^^ gfMul2 c.b3⟩

private def invMixCol (c : AesCol) : AesCol :=
  ⟨gfMul14 c.b0 ^^^ gfMul11 c.b1 ^^^ gfMul13 c.b2 ^^^ gfMul9 c.b3,
   gfMul9 c.b0 ^^^ gfMul14 c.b1 ^^^ gfMul11 c.b2 ^^^ gfMul13 c.b3,
   gfMul13 c.b0 ^^^ gfMul9 c.b1 ^^^ gfMul14 c.b2 ^^^ gfMul11 c.b3,
   gfMul11 c.b0 ^^^ gfMul13 c.b1 ^^^ gfMul9 c.b2 ^^^ gfMul14 c.b3⟩

private theorem invMixCol_diag (x : BitVec 8) :
    gfMul14 (gfMul2 x) ^^^ gfMul11 x ^^^ gfMul13 x ^^^ gfMul9 (gfMul3 x) = x :=
  forall_bitvec8_of_grid
    (fun y => gfMul14 (gfMul2 y) ^^^ gfMul11 y ^^^ gfMul13 y ^^^ gfMul9 (gfMul3 y) = y)
    (by decide) x

private theorem invMixCol_off1 (x : BitVec 8) :
    gfMul14 (gfMul3 x) ^^^ gfMul11 (gfMul2 x) ^^^ gfMul13 x ^^^ gfMul9 x = 0 :=
  forall_bitvec8_of_grid
    (fun y => gfMul14 (gfMul3 y) ^^^ gfMul11 (gfMul2 y) ^^^ gfMul13 y ^^^ gfMul9 y = 0)
    (by decide) x

private theorem invMixCol_off2 (x : BitVec 8) :
    gfMul14 x ^^^ gfMul11 (gfMul3 x) ^^^ gfMul13 (gfMul2 x) ^^^ gfMul9 x = 0 :=
  forall_bitvec8_of_grid
    (fun y => gfMul14 y ^^^ gfMul11 (gfMul3 y) ^^^ gfMul13 (gfMul2 y) ^^^ gfMul9 y = 0)
    (by decide) x

private theorem invMixCol_off3 (x : BitVec 8) :
    gfMul14 x ^^^ gfMul11 x ^^^ gfMul13 (gfMul3 x) ^^^ gfMul9 (gfMul2 x) = 0 :=
  forall_bitvec8_of_grid
    (fun y => gfMul14 y ^^^ gfMul11 y ^^^ gfMul13 (gfMul3 y) ^^^ gfMul9 (gfMul2 y) = 0)
    (by decide) x

private theorem mixCol_diag (x : BitVec 8) :
    gfMul2 (gfMul14 x) ^^^ gfMul3 (gfMul9 x) ^^^ gfMul13 x ^^^ gfMul11 x = x :=
  forall_bitvec8_of_grid
    (fun y => gfMul2 (gfMul14 y) ^^^ gfMul3 (gfMul9 y) ^^^ gfMul13 y ^^^ gfMul11 y = y)
    (by decide) x

private theorem mixCol_off1 (x : BitVec 8) :
    gfMul2 (gfMul11 x) ^^^ gfMul3 (gfMul14 x) ^^^ gfMul9 x ^^^ gfMul13 x = 0 :=
  forall_bitvec8_of_grid
    (fun y => gfMul2 (gfMul11 y) ^^^ gfMul3 (gfMul14 y) ^^^ gfMul9 y ^^^ gfMul13 y = 0)
    (by decide) x

private theorem mixCol_off2 (x : BitVec 8) :
    gfMul2 (gfMul13 x) ^^^ gfMul3 (gfMul11 x) ^^^ gfMul14 x ^^^ gfMul9 x = 0 :=
  forall_bitvec8_of_grid
    (fun y => gfMul2 (gfMul13 y) ^^^ gfMul3 (gfMul11 y) ^^^ gfMul14 y ^^^ gfMul9 y = 0)
    (by decide) x

private theorem mixCol_off3 (x : BitVec 8) :
    gfMul2 (gfMul9 x) ^^^ gfMul3 (gfMul13 x) ^^^ gfMul11 x ^^^ gfMul14 x = 0 :=
  forall_bitvec8_of_grid
    (fun y => gfMul2 (gfMul9 y) ^^^ gfMul3 (gfMul13 y) ^^^ gfMul11 y ^^^ gfMul14 y = 0)
    (by decide) x

private theorem invMixCol_mixCol (c : AesCol) : invMixCol (mixCol c) = c := by
  rcases c with ⟨a, b, c, d⟩
  simp only [mixCol, invMixCol, gfMul14_xor, gfMul11_xor, gfMul13_xor, gfMul9_xor]
  congr 1
  · calc _ = (gfMul14 (gfMul2 a) ^^^ gfMul11 a ^^^ gfMul13 a ^^^ gfMul9 (gfMul3 a)) ^^^
             (gfMul14 (gfMul3 b) ^^^ gfMul11 (gfMul2 b) ^^^ gfMul13 b ^^^ gfMul9 b) ^^^
             (gfMul14 c ^^^ gfMul11 (gfMul3 c) ^^^ gfMul13 (gfMul2 c) ^^^ gfMul9 c) ^^^
             (gfMul14 d ^^^ gfMul11 d ^^^ gfMul13 (gfMul3 d) ^^^ gfMul9 (gfMul2 d)) := by ac_rfl
      _ = a := by rw [invMixCol_diag, invMixCol_off1, invMixCol_off2, invMixCol_off3]; simp
  · calc _ = (gfMul14 a ^^^ gfMul11 a ^^^ gfMul13 (gfMul3 a) ^^^ gfMul9 (gfMul2 a)) ^^^
             (gfMul14 (gfMul2 b) ^^^ gfMul11 b ^^^ gfMul13 b ^^^ gfMul9 (gfMul3 b)) ^^^
             (gfMul14 (gfMul3 c) ^^^ gfMul11 (gfMul2 c) ^^^ gfMul13 c ^^^ gfMul9 c) ^^^
             (gfMul14 d ^^^ gfMul11 (gfMul3 d) ^^^ gfMul13 (gfMul2 d) ^^^ gfMul9 d) := by ac_rfl
      _ = b := by rw [invMixCol_off3, invMixCol_diag, invMixCol_off1, invMixCol_off2]; simp
  · calc _ = (gfMul14 a ^^^ gfMul11 (gfMul3 a) ^^^ gfMul13 (gfMul2 a) ^^^ gfMul9 a) ^^^
             (gfMul14 b ^^^ gfMul11 b ^^^ gfMul13 (gfMul3 b) ^^^ gfMul9 (gfMul2 b)) ^^^
             (gfMul14 (gfMul2 c) ^^^ gfMul11 c ^^^ gfMul13 c ^^^ gfMul9 (gfMul3 c)) ^^^
             (gfMul14 (gfMul3 d) ^^^ gfMul11 (gfMul2 d) ^^^ gfMul13 d ^^^ gfMul9 d) := by ac_rfl
      _ = c := by rw [invMixCol_off2, invMixCol_off3, invMixCol_diag, invMixCol_off1]; simp
  · calc _ = (gfMul14 (gfMul3 a) ^^^ gfMul11 (gfMul2 a) ^^^ gfMul13 a ^^^ gfMul9 a) ^^^
             (gfMul14 b ^^^ gfMul11 (gfMul3 b) ^^^ gfMul13 (gfMul2 b) ^^^ gfMul9 b) ^^^
             (gfMul14 c ^^^ gfMul11 c ^^^ gfMul13 (gfMul3 c) ^^^ gfMul9 (gfMul2 c)) ^^^
             (gfMul14 (gfMul2 d) ^^^ gfMul11 d ^^^ gfMul13 d ^^^ gfMul9 (gfMul3 d)) := by ac_rfl
      _ = d := by rw [invMixCol_off1, invMixCol_off2, invMixCol_off3, invMixCol_diag]; simp

private theorem mixCol_invMixCol (c : AesCol) : mixCol (invMixCol c) = c := by
  rcases c with ⟨a, b, c, d⟩
  simp only [mixCol, invMixCol, gfMul2_xor, gfMul3_xor]
  congr 1
  · calc _ = (gfMul2 (gfMul14 a) ^^^ gfMul3 (gfMul9 a) ^^^ gfMul13 a ^^^ gfMul11 a) ^^^
             (gfMul2 (gfMul11 b) ^^^ gfMul3 (gfMul14 b) ^^^ gfMul9 b ^^^ gfMul13 b) ^^^
             (gfMul2 (gfMul13 c) ^^^ gfMul3 (gfMul11 c) ^^^ gfMul14 c ^^^ gfMul9 c) ^^^
             (gfMul2 (gfMul9 d) ^^^ gfMul3 (gfMul13 d) ^^^ gfMul11 d ^^^ gfMul14 d) := by ac_rfl
      _ = a := by rw [mixCol_diag, mixCol_off1, mixCol_off2, mixCol_off3]; simp
  · calc _ = (gfMul2 (gfMul9 a) ^^^ gfMul3 (gfMul13 a) ^^^ gfMul11 a ^^^ gfMul14 a) ^^^
             (gfMul2 (gfMul14 b) ^^^ gfMul3 (gfMul9 b) ^^^ gfMul13 b ^^^ gfMul11 b) ^^^
             (gfMul2 (gfMul11 c) ^^^ gfMul3 (gfMul14 c) ^^^ gfMul9 c ^^^ gfMul13 c) ^^^
             (gfMul2 (gfMul13 d) ^^^ gfMul3 (gfMul11 d) ^^^ gfMul14 d ^^^ gfMul9 d) := by ac_rfl
      _ = b := by rw [mixCol_off3, mixCol_diag, mixCol_off1, mixCol_off2]; simp
  · calc _ = (gfMul2 (gfMul13 a) ^^^ gfMul3 (gfMul11 a) ^^^ gfMul14 a ^^^ gfMul9 a) ^^^
             (gfMul2 (gfMul9 b) ^^^ gfMul3 (gfMul13 b) ^^^ gfMul11 b ^^^ gfMul14 b) ^^^
             (gfMul2 (gfMul14 c) ^^^ gfMul3 (gfMul9 c) ^^^ gfMul13 c ^^^ gfMul11 c) ^^^
             (gfMul2 (gfMul11 d) ^^^ gfMul3 (gfMul14 d) ^^^ gfMul9 d ^^^ gfMul13 d) := by ac_rfl
      _ = c := by rw [mixCol_off2, mixCol_off3, mixCol_diag, mixCol_off1]; simp
  · calc _ = (gfMul2 (gfMul11 a) ^^^ gfMul3 (gfMul14 a) ^^^ gfMul9 a ^^^ gfMul13 a) ^^^
             (gfMul2 (gfMul13 b) ^^^ gfMul3 (gfMul11 b) ^^^ gfMul14 b ^^^ gfMul9 b) ^^^
             (gfMul2 (gfMul9 c) ^^^ gfMul3 (gfMul13 c) ^^^ gfMul11 c ^^^ gfMul14 c) ^^^
             (gfMul2 (gfMul14 d) ^^^ gfMul3 (gfMul9 d) ^^^ gfMul13 d ^^^ gfMul11 d) := by ac_rfl
      _ = d := by rw [mixCol_off1, mixCol_off2, mixCol_off3, mixCol_diag]; simp

/-- `MixColumns` permutation on `AesState` (FIPS-197 §5.1.3). -/
def mixColumnsPerm : Equiv.Perm AesState where
  toFun s := ⟨mixCol s.c0, mixCol s.c1, mixCol s.c2, mixCol s.c3⟩
  invFun s := ⟨invMixCol s.c0, invMixCol s.c1, invMixCol s.c2, invMixCol s.c3⟩
  left_inv s := by
    rcases s with ⟨c0, c1, c2, c3⟩
    simp [invMixCol_mixCol]
  right_inv s := by
    rcases s with ⟨c0, c1, c2, c3⟩
    simp [mixCol_invMixCol]

private def xorCol (c k : AesCol) : AesCol :=
  ⟨c.b0 ^^^ k.b0, c.b1 ^^^ k.b1, c.b2 ^^^ k.b2, c.b3 ^^^ k.b3⟩

private def xorState (s rk : AesState) : AesState :=
  ⟨xorCol s.c0 rk.c0, xorCol s.c1 rk.c1, xorCol s.c2 rk.c2, xorCol s.c3 rk.c3⟩

private theorem xorState_cancel (s rk : AesState) : xorState (xorState s rk) rk = s := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases rk with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp [xorState, xorCol, BitVec.xor_assoc, BitVec.xor_self]

/-- `AddRoundKey` involution on `AesState` (FIPS-197 §5.1.4). -/
def addRoundKeyPerm (rk : AesState) : Equiv.Perm AesState where
  toFun s := xorState s rk
  invFun s := xorState s rk
  left_inv s := xorState_cancel s rk
  right_inv s := xorState_cancel s rk

/-! ### AES-256 Key Expansion (FIPS-197 §5.2, Nk = 8, Nr = 14) -/

private def rotCol (w : AesCol) : AesCol := ⟨w.b1, w.b2, w.b3, w.b0⟩

private def subCol (w : AesCol) : AesCol := aesColMap aesSboxBV w

private def rconByte (j : ℕ) : BitVec 8 :=
  match j with
  | 1 => 0x01
  | 2 => 0x02
  | 3 => 0x04
  | 4 => 0x08
  | 5 => 0x10
  | 6 => 0x20
  | 7 => 0x40
  | _ => 0x00

private def rconCol (j : ℕ) : AesCol := ⟨rconByte j, 0, 0, 0⟩

/-- 15 round keys (`rk[0..14]`) for AES-256 (FIPS-197 §5.2, Algorithm 2). -/
structure AesRoundKeys256 where
  /-- Round 0 key (`w[0..3]`). -/
  rk0 : AesState
  /-- Round 1 key (`w[4..7]`). -/
  rk1 : AesState
  /-- Round 2 key (`w[8..11]`). -/
  rk2 : AesState
  /-- Round 3 key (`w[12..15]`). -/
  rk3 : AesState
  /-- Round 4 key (`w[16..19]`). -/
  rk4 : AesState
  /-- Round 5 key (`w[20..23]`). -/
  rk5 : AesState
  /-- Round 6 key (`w[24..27]`). -/
  rk6 : AesState
  /-- Round 7 key (`w[28..31]`). -/
  rk7 : AesState
  /-- Round 8 key (`w[32..35]`). -/
  rk8 : AesState
  /-- Round 9 key (`w[36..39]`). -/
  rk9 : AesState
  /-- Round 10 key (`w[40..43]`). -/
  rk10 : AesState
  /-- Round 11 key (`w[44..47]`). -/
  rk11 : AesState
  /-- Round 12 key (`w[48..51]`). -/
  rk12 : AesState
  /-- Round 13 key (`w[52..55]`). -/
  rk13 : AesState
  /-- Round 14 key (`w[56..59]`). -/
  rk14 : AesState

private def expandFourWords (idx : ℕ) (w0 w1 w2 w3 w7 : AesCol) :
    AesCol × AesCol × AesCol × AesCol :=
  let t0 := if idx % 8 = 0 then xorCol (subCol (rotCol w7)) (rconCol (idx / 8))
    else subCol w7
  let u0 := xorCol w0 t0
  let u1 := xorCol w1 u0
  let u2 := xorCol w2 u1
  let u3 := xorCol w3 u2
  (u0, u1, u2, u3)

/-- Compute the 15 round keys for AES-256 (FIPS-197 §5.2, Algorithm 2). -/
def aesKeyExpansion256 (key : FixedBytes 32) : AesRoundKeys256 :=
  let colOf (i : ℕ) (hi : 4 * i + 3 < 32) : AesCol :=
    ⟨BitVec.ofFin (key ⟨4 * i, by omega⟩),
     BitVec.ofFin (key ⟨4 * i + 1, by omega⟩),
     BitVec.ofFin (key ⟨4 * i + 2, by omega⟩),
     BitVec.ofFin (key ⟨4 * i + 3, by omega⟩)⟩
  let w0 := colOf 0 (by decide)
  let w1 := colOf 1 (by decide)
  let w2 := colOf 2 (by decide)
  let w3 := colOf 3 (by decide)
  let w4 := colOf 4 (by decide)
  let w5 := colOf 5 (by decide)
  let w6 := colOf 6 (by decide)
  let w7 := colOf 7 (by decide)
  let (w8, w9, w10, w11) := expandFourWords 8 w0 w1 w2 w3 w7
  let (w12, w13, w14, w15) := expandFourWords 12 w4 w5 w6 w7 w11
  let (w16, w17, w18, w19) := expandFourWords 16 w8 w9 w10 w11 w15
  let (w20, w21, w22, w23) := expandFourWords 20 w12 w13 w14 w15 w19
  let (w24, w25, w26, w27) := expandFourWords 24 w16 w17 w18 w19 w23
  let (w28, w29, w30, w31) := expandFourWords 28 w20 w21 w22 w23 w27
  let (w32, w33, w34, w35) := expandFourWords 32 w24 w25 w26 w27 w31
  let (w36, w37, w38, w39) := expandFourWords 36 w28 w29 w30 w31 w35
  let (w40, w41, w42, w43) := expandFourWords 40 w32 w33 w34 w35 w39
  let (w44, w45, w46, w47) := expandFourWords 44 w36 w37 w38 w39 w43
  let (w48, w49, w50, w51) := expandFourWords 48 w40 w41 w42 w43 w47
  let (w52, w53, w54, w55) := expandFourWords 52 w44 w45 w46 w47 w51
  let (w56, w57, w58, w59) := expandFourWords 56 w48 w49 w50 w51 w55
  { rk0 := ⟨w0, w1, w2, w3⟩
    rk1 := ⟨w4, w5, w6, w7⟩
    rk2 := ⟨w8, w9, w10, w11⟩
    rk3 := ⟨w12, w13, w14, w15⟩
    rk4 := ⟨w16, w17, w18, w19⟩
    rk5 := ⟨w20, w21, w22, w23⟩
    rk6 := ⟨w24, w25, w26, w27⟩
    rk7 := ⟨w28, w29, w30, w31⟩
    rk8 := ⟨w32, w33, w34, w35⟩
    rk9 := ⟨w36, w37, w38, w39⟩
    rk10 := ⟨w40, w41, w42, w43⟩
    rk11 := ⟨w44, w45, w46, w47⟩
    rk12 := ⟨w48, w49, w50, w51⟩
    rk13 := ⟨w52, w53, w54, w55⟩
    rk14 := ⟨w56, w57, w58, w59⟩ }

/-! ### Concrete FIPS-197 AES-256 Keyed Permutation and Test Vector -/

/-- One standard AES round: `SubBytes`, `ShiftRows`, `MixColumns`, `AddRoundKey` (FIPS-197 §5.1). -/
def aesRoundPerm (rk : AesState) : Equiv.Perm AesState :=
  ((subBytesPerm.trans shiftRowsPerm).trans mixColumnsPerm).trans (addRoundKeyPerm rk)

/-- Final AES round (without `MixColumns`): `SubBytes`, `ShiftRows`, `AddRoundKey` (FIPS-197 §5.1).
-/
def aesFinalRoundPerm (rk : AesState) : Equiv.Perm AesState :=
  (subBytesPerm.trans shiftRowsPerm).trans (addRoundKeyPerm rk)

/-- Concrete FIPS-197 AES-256 permutation on `AesState`. -/
def aes256StatePerm (key : FixedBytes 32) : Equiv.Perm AesState :=
  let rks := aesKeyExpansion256 key
  ((((((((((((((addRoundKeyPerm rks.rk0).trans
    (aesRoundPerm rks.rk1)).trans
    (aesRoundPerm rks.rk2)).trans
    (aesRoundPerm rks.rk3)).trans
    (aesRoundPerm rks.rk4)).trans
    (aesRoundPerm rks.rk5)).trans
    (aesRoundPerm rks.rk6)).trans
    (aesRoundPerm rks.rk7)).trans
    (aesRoundPerm rks.rk8)).trans
    (aesRoundPerm rks.rk9)).trans
    (aesRoundPerm rks.rk10)).trans
    (aesRoundPerm rks.rk11)).trans
    (aesRoundPerm rks.rk12)).trans
    (aesRoundPerm rks.rk13)).trans
    (aesFinalRoundPerm rks.rk14)

/-- **Concrete FIPS-197 AES-256** (`Nk = 8`, `Nb = 4`, `Nr = 14`) as an exact keyed permutation
on 16-byte blocks (`FixedBytes 16`). `aes256Bytes key` is encryption and `(aes256Bytes key).symm`
is the exact inverse cipher decryption. -/
def aes256Bytes (key : FixedBytes 32) : Equiv.Perm (FixedBytes 16) :=
  fixedBytesAesStateEquiv.symm.permCongr (aes256StatePerm key)

/-- Forward application of `aes256Bytes` via `aes256StatePerm`. -/
theorem aes256Bytes_apply (key : FixedBytes 32) (x : FixedBytes 16) :
    aes256Bytes key x = aesStateToFixedBytes (aes256StatePerm key (fixedBytesToAesState x)) := by
  rw [aes256Bytes, Equiv.permCongr_apply]
  rfl

/-- Inverse application of `(aes256Bytes key).symm` via `(aes256StatePerm key).symm`. -/
theorem aes256Bytes_symm_apply (key : FixedBytes 32) (y : FixedBytes 16) :
    (aes256Bytes key).symm y =
      aesStateToFixedBytes ((aes256StatePerm key).symm (fixedBytesToAesState y)) := by
  rw [Equiv.symm_apply_eq, aes256Bytes_apply]
  change y = aesStateToFixedBytes (aes256StatePerm key
    (fixedBytesAesStateEquiv (fixedBytesAesStateEquiv.symm
      ((aes256StatePerm key).symm (fixedBytesToAesState y)))))
  rw [fixedBytesAesStateEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (fixedBytesAesStateEquiv.left_inv y).symm

/-- Construct `FixedBytes n` from a list of byte literals (zero-padded). -/
def listToFixedBytes (n : ℕ) (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

/-- Indexing into `listToFixedBytes n xs` reads the `i`-th element or `0`. -/
@[simp]
theorem listToFixedBytes_apply (n : ℕ) (xs : List Byte) (i : Fin n) :
    listToFixedBytes n xs i = xs.getD i.val 0 := by rfl

/-- Official FIPS-197 Appendix C.3 AES-256 Known-Answer Test vector:
key `000102...1f`, plaintext `001122...ff`, ciphertext `8ea2b7ca516745bfeafc49904b496089`. -/
theorem aes256Bytes_fips197_testVector :
    let key : FixedBytes 32 := listToFixedBytes 32
      [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
       0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
       0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
       0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]
    let pt : FixedBytes 16 := listToFixedBytes 16
      [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
       0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]
    let ct : FixedBytes 16 := listToFixedBytes 16
      [0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf,
       0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89]
    aes256Bytes key pt = ct ∧ (aes256Bytes key).symm ct = pt := by
  intro key pt ct
  have hstate :
      aes256StatePerm key (fixedBytesToAesState pt) = fixedBytesToAesState ct ∧
      (aes256StatePerm key).symm (fixedBytesToAesState ct) = fixedBytesToAesState pt := by
    decide +kernel
  constructor
  · rw [aes256Bytes_apply, hstate.1]
    exact fixedBytesAesStateEquiv.left_inv ct
  · rw [aes256Bytes_symm_apply, hstate.2]
    exact fixedBytesAesStateEquiv.left_inv pt

attribute [nolint defsWithUnderscore]
  AesCol.b0 AesCol.b1 AesCol.b2 AesCol.b3
  AesRoundKeys256.rk0 AesRoundKeys256.rk1 AesRoundKeys256.rk2 AesRoundKeys256.rk3
  AesRoundKeys256.rk4 AesRoundKeys256.rk5 AesRoundKeys256.rk6 AesRoundKeys256.rk7
  AesRoundKeys256.rk8 AesRoundKeys256.rk9 AesRoundKeys256.rk10 AesRoundKeys256.rk11
  AesRoundKeys256.rk12 AesRoundKeys256.rk13 AesRoundKeys256.rk14
  AesState.c0 AesState.c1 AesState.c2 AesState.c3
  addRoundKeyPerm aes256Bytes aes256StatePerm aesFinalRoundPerm
  aesInvSboxAlgebraic aesInvSboxBV aesInvSboxByte aesKeyExpansion256 aesRoundPerm
  aesSboxAlgebraic aesSboxBV aesSboxBVPerm aesSboxByte aesStateToFixedBytes
  fixedBytesAesStateEquiv fixedBytesToAesState
  gfInv gfMul gfMul2 gfMul3 gfMul4 gfMul8 gfMul9 gfMul11 gfMul13 gfMul14
  instDecidableEqAesCol instDecidableEqAesCol.decEq
  instDecidableEqAesState instDecidableEqAesState.decEq
  listToFixedBytes mixColumnsPerm shiftRowsPerm subBytesPerm xtimeBV

end Papers.arxiv_2204_14026
