module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, "Matrix Based Adaptive Short
   Block Cipher", arXiv:2212.12300, https://arxiv.org/abs/2212.12300. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2212_12300.DepressedCubic
public import Papers.arxiv_2212_12300.InitialEncoding
public import Papers.arxiv_2212_12300.MatrixProperties

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Proposed Short Block Cipher: Encryption and Decryption (`arXiv:2212.12300`, Section 9)

This module formalizes Section 9 (`main.tex:235-270`) and the rotation-key speedup of Section 11
(`main.tex:283-284`) of Awnon Bhowmik, *Matrix Based Adaptive Short Block Cipher*
(`arXiv:2212.12300`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Block packing and `0`-padding** (`main.tex:241, 266`): `packBlocks4`, `unpackBlocks4`, and
  exact round-trip recovery `unpackBlocks4_packBlocks4` for sequences of nonzero entries (which
  holds automatically for every initial encoding with prime keys `y`).
* **Single-block encryption and decryption** (`main.tex:242-264`): `encryptBlock`, `decryptBlock`,
  exact invertibility `decryptBlock_encryptBlock`, the transpose-only rotation-key variant
  `decryptBlockRotKey` (`main.tex:283-284`), and exact integer/rational quarter-turn variants
  `encryptBlockInt`, `decryptBlockInt`, `decryptBlockRat`.
* **End-to-end message encryption and decryption** (`main.tex:236-267`): `encryptMessage`,
  `decryptMessageCardano`, `encryptMessageInt`, `decryptMessageInt`, full round-trip theorems
  connecting Sections 6–9 and 12 (`decryptMessageCardano_encryptMessage`,
  `decryptMessageInt_encryptMessageInt`, `decryptMessageCardano_encryptMessage_of_colIndep`), and
  an unconditional non-degenerate multi-block witness `cipher_end_to_end_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2212_12300

open scoped Matrix

/-! ### Block Packing, `0`-Padding, and Unpacking (`main.tex:241, 266`) -/

/-- Pack four entries `(a, b, c, d)` into a `2 × 2` block matrix `[[a, b], [c, d]]`
(`main.tex:241`). -/
def tupleToBlock {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]

/-- Flatten a `2 × 2` block matrix `B` back into a `1 × 4` list `[B 0 0, B 0 1, B 1 0, B 1 1]`
(`main.tex:266`). -/
def blockToList {R : Type*} (B : Matrix (Fin 2) (Fin 2) R) : List R :=
  [B 0 0, B 0 1, B 1 0, B 1 1]

/-- Flattening a packed `2 × 2` block recovers its four entries. -/
theorem blockToList_tupleToBlock {R : Type*} (a b c d : R) :
    blockToList (tupleToBlock a b c d) = [a, b, c, d] := by
  simp [blockToList, tupleToBlock]

/-- Split a list into `2 × 2` blocks of 4 entries, right-padding an incomplete final block with
`0` (`main.tex:241`). -/
def packBlocks4 {R : Type*} [Zero R] : List R → List (Matrix (Fin 2) (Fin 2) R)
  | [] => []
  | [a] => [tupleToBlock a 0 0 0]
  | [a, b] => [tupleToBlock a b 0 0]
  | [a, b, c] => [tupleToBlock a b c 0]
  | a :: b :: c :: d :: rest => tupleToBlock a b c d :: packBlocks4 rest

/-- Remove trailing `0` padding from a list (`main.tex:266`). -/
def removeTrailingZeros {R : Type*} [Zero R] [DecidableEq R] (xs : List R) : List R :=
  (xs.reverse.dropWhile (fun x ↦ decide (x = 0))).reverse

/-- Convert a list of `2 × 2` block matrices back to a flat list and remove trailing `0` padding
(`main.tex:266`). -/
def unpackBlocks4 {R : Type*} [Zero R] [DecidableEq R] (bs : List (Matrix (Fin 2) (Fin 2) R)) :
    List R :=
  removeTrailingZeros (bs.flatMap blockToList)

/-- Real-valued block unpacking (using classical equality on `ℝ`). -/
noncomputable def unpackBlocks4Real (bs : List (Matrix (Fin 2) (Fin 2) ℝ)) : List ℝ := by
  classical
  exact unpackBlocks4 bs

/-- Flattening `packBlocks4 xs` equals `xs` followed by at most 3 trailing zeros. -/
private lemma flatMap_blockToList_packBlocks4 {R : Type*} [Zero R] :
    ∀ xs : List R, ∃ k : ℕ, (packBlocks4 xs).flatMap blockToList = xs ++ List.replicate k 0
  | [] => ⟨0, by simp [packBlocks4]⟩
  | [a] => ⟨3, by simp [packBlocks4, blockToList_tupleToBlock]⟩
  | [a, b] => ⟨2, by simp [packBlocks4, blockToList_tupleToBlock]⟩
  | [a, b, c] => ⟨1, by simp [packBlocks4, blockToList_tupleToBlock]⟩
  | a :: b :: c :: d :: rest => by
    obtain ⟨k, hk⟩ := flatMap_blockToList_packBlocks4 rest
    refine ⟨k, ?_⟩
    simp only [packBlocks4, List.flatMap_cons, blockToList_tupleToBlock, hk, List.cons_append,
      List.nil_append]

/-- Dropping leading zeros from `List.replicate k 0 ++ ys`. -/
private lemma dropWhile_zero_replicate_append {R : Type*} [Zero R] [DecidableEq R]
    (k : ℕ) (ys : List R) :
    (List.replicate k (0 : R) ++ ys).dropWhile (fun x ↦ decide (x = 0)) =
      ys.dropWhile (fun x ↦ decide (x = 0)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, ih]

/-- Removing trailing zeros from `xs ++ List.replicate k 0` recovers `xs` whenever every entry of
`xs` is nonzero. -/
private lemma removeTrailingZeros_append_replicate_zero {R : Type*} [Zero R] [DecidableEq R]
    (xs : List R) (k : ℕ) (hxs : ∀ t ∈ xs, t ≠ 0) :
    removeTrailingZeros (xs ++ List.replicate k 0) = xs := by
  unfold removeTrailingZeros
  rw [List.reverse_append, List.reverse_replicate, dropWhile_zero_replicate_append]
  cases hrev : xs.reverse with
  | nil =>
    have hnil : xs = [] := List.reverse_eq_nil_iff.mp hrev
    simp [hnil]
  | cons last init =>
    have hmem : last ∈ xs := by
      have : last ∈ xs.reverse := by simp [hrev]
      exact List.mem_reverse.mp this
    have hne : last ≠ 0 := hxs last hmem
    have hdrop : List.dropWhile (fun x ↦ decide (x = 0)) (last :: init) = last :: init := by
      simp [hne]
    rw [hdrop, ← hrev, List.reverse_reverse]

/-- Removing trailing zeros from a list ending in `0` strips that trailing `0`. -/
theorem removeTrailingZeros_append_zero {R : Type*} [Zero R] [DecidableEq R] (xs : List R) :
    removeTrailingZeros (xs ++ [0]) = removeTrailingZeros xs := by
  unfold removeTrailingZeros
  simp

/-- Packing an empty list yields no blocks. -/
@[simp]
theorem packBlocks4_nil {R : Type*} [Zero R] : packBlocks4 ([] : List R) = [] := by
  simp [packBlocks4]

/-- Packing a singleton list `[a]` pads with three trailing zeros. -/
theorem packBlocks4_singleton {R : Type*} [Zero R] (a : R) :
    packBlocks4 [a] = [tupleToBlock a 0 0 0] := by
  simp [packBlocks4]

/-- Packing a two-element list `[a, b]` pads with two trailing zeros. -/
theorem packBlocks4_pair {R : Type*} [Zero R] (a b : R) :
    packBlocks4 [a, b] = [tupleToBlock a b 0 0] := by
  simp [packBlocks4]

/-- Unpacking a single packed block `[tupleToBlock a b c d]` strips trailing zeros from
`[a, b, c, d]`. -/
theorem unpackBlocks4_singleton_tupleToBlock {R : Type*} [Zero R] [DecidableEq R]
    (a b c d : R) :
    unpackBlocks4 [tupleToBlock a b c d] = removeTrailingZeros [a, b, c, d] := by
  unfold unpackBlocks4
  simp [blockToList_tupleToBlock]

/-- Exact block packing and unpadding round-trip (`main.tex:241, 266`): if every entry of `xs` is
nonzero, then `unpackBlocks4 (packBlocks4 xs) = xs`. -/
theorem unpackBlocks4_packBlocks4 {R : Type*} [Zero R] [DecidableEq R] (xs : List R)
    (hxs : ∀ t ∈ xs, t ≠ 0) :
    unpackBlocks4 (packBlocks4 xs) = xs := by
  unfold unpackBlocks4
  obtain ⟨k, hk⟩ := flatMap_blockToList_packBlocks4 xs
  rw [hk]
  exact removeTrailingZeros_append_replicate_zero xs k hxs

/-- Real-valued specialization of `unpackBlocks4_packBlocks4`. -/
theorem unpackBlocks4Real_packBlocks4 (xs : List ℝ) (hxs : ∀ t ∈ xs, t ≠ 0) :
    unpackBlocks4Real (packBlocks4 xs) = xs := by
  unfold unpackBlocks4Real
  classical
  exact unpackBlocks4_packBlocks4 xs hxs

/-! ### Single-Block Encryption and Decryption (`main.tex:242-264, 283-284`) -/

/-- Single-block encryption of the proposed cipher (`main.tex:242-254`):
`C = B · Qⁿ`, `D = (C · R(θ))ᵀ`, `E = D · K`. -/
noncomputable def encryptBlock (n : ℕ) (θ : ℝ) (K B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((B * (fibQRing ℝ) ^ n) * rotMatrix θ)ᵀ * K

/-- Single-block decryption of the proposed cipher (`main.tex:259-264`):
`D = E · K⁻¹`, `D' = Dᵀ`, `C = D' · R(θ)⁻¹`, `B = C · (Qⁿ)⁻¹`. -/
noncomputable def decryptBlock (n : ℕ) (θ : ℝ) (K E : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (((E * K⁻¹)ᵀ) * (rotMatrix θ)⁻¹) * ((fibQRing ℝ) ^ n)⁻¹

/-- Encrypting with the singular zero key `K = 0` annihilates every block `B`. -/
theorem encryptBlock_zero_key (n : ℕ) (θ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    encryptBlock n θ 0 B = 0 := by
  unfold encryptBlock
  exact Matrix.mul_zero _

/-- Decrypting the zero ciphertext block returns the zero block. -/
theorem decryptBlock_zero (n : ℕ) (θ : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    decryptBlock n θ K 0 = 0 := by
  unfold decryptBlock
  simp

/-- **Single-block encryption/decryption round-trip theorem** (`main.tex:242-264`): for any
Fibonacci exponent `n`, angle `θ ∈ ℝ`, invertible `2 × 2` key `K` (`IsUnit K.det`), and block
`B`, decryption exactly recovers `B`. -/
theorem decryptBlock_encryptBlock (n : ℕ) (θ : ℝ) {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : IsUnit K.det) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    decryptBlock n θ K (encryptBlock n θ K B) = B := by
  unfold decryptBlock encryptBlock
  have hR : IsUnit (rotMatrix θ).det := by
    rw [det_rotMatrix]
    exact isUnit_one
  have hQ : IsUnit ((fibQRing ℝ) ^ n).det := isUnit_det_fibQRing_pow ℝ n
  rw [hill_decrypt_encrypt_right hK, Matrix.transpose_transpose,
    hill_decrypt_encrypt_right hR, hill_decrypt_encrypt_right hQ]

/-- Transpose-only single-block decryption for the special case where `K = R(φ)` is itself a
rotation matrix (`main.tex:283-284`), avoiding general matrix inversion by using `K⁻¹ = Kᵀ`,
`R(θ)⁻¹ = R(θ)ᵀ`, and `(Qⁿ)⁻¹ = fibQPowInv n`. -/
noncomputable def decryptBlockRotKey (n : ℕ) (θ φ : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (((E * (rotMatrix φ)ᵀ)ᵀ) * (rotMatrix θ)ᵀ) * (fibQPowInv n).map Int.cast

/-- `decryptBlockRotKey` agrees with `decryptBlock` when `K = rotMatrix φ` (`main.tex:283-284`). -/
theorem decryptBlockRotKey_eq_decryptBlock (n : ℕ) (θ φ : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    decryptBlockRotKey n θ φ E = decryptBlock n θ (rotMatrix φ) E := by
  unfold decryptBlockRotKey decryptBlock
  rw [rotMatrix_inv_eq_transpose φ, rotMatrix_inv_eq_transpose θ, fibQRing_pow_inv ℝ n]

/-- Exact round-trip for the rotation-key speedup (`main.tex:283-284`). -/
theorem decryptBlockRotKey_encryptBlock (n : ℕ) (θ φ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    decryptBlockRotKey n θ φ (encryptBlock n θ (rotMatrix φ) B) = B := by
  rw [decryptBlockRotKey_eq_decryptBlock]
  exact decryptBlock_encryptBlock n θ (by rw [det_rotMatrix]; exact isUnit_one) B

/-- Exact integer single-block encryption for quarter-turn angles `θ = m π / 2` (`main.tex:246,
281`). -/
def encryptBlockInt (n : ℕ) (m : ℤ) (K B : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  ((B * fibQ ^ n) * quarterTurnMatrix m)ᵀ * K

/-- Exact integer single-block decryption for quarter-turn angles `θ = m π / 2` and unimodular
integer keys `K` (`IsUnit K.det`). -/
noncomputable def decryptBlockInt (n : ℕ) (m : ℤ) (K E : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  (((E * K⁻¹)ᵀ) * (quarterTurnMatrix m)ᵀ) * fibQPowInv n

/-- Exact rational single-block decryption for quarter-turn angles `θ = m π / 2` and any
non-singular integer key `K` (`K.det ≠ 0`, `main.tex:281, 300-316`), avoiding floating-point
precision loss. -/
noncomputable def decryptBlockRat (n : ℕ) (m : ℤ) (K E : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  (((E.map (Int.cast : ℤ → ℚ) * (K.map (Int.cast : ℤ → ℚ))⁻¹)ᵀ) *
    ((quarterTurnMatrix m)ᵀ).map (Int.cast : ℤ → ℚ)) *
    (fibQPowInv n).map (Int.cast : ℤ → ℚ)

/-- Compatibility of `encryptBlockInt` with real `encryptBlock` at `θ = m π / 2`. -/
theorem encryptBlockInt_cast_real (n : ℕ) (m : ℤ) (K B : Matrix (Fin 2) (Fin 2) ℤ) :
    (encryptBlockInt n m K B).map (Int.cast : ℤ → ℝ) =
      encryptBlock n ((m : ℝ) * Real.pi / 2)
        (K.map (Int.cast : ℤ → ℝ)) (B.map (Int.cast : ℤ → ℝ)) := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  unfold encryptBlockInt encryptBlock
  have hpow : (fibQ ^ n).map f = (fibQRing ℝ) ^ n := (fibQRing_pow_eq_map ℝ n).symm
  change (((B * fibQ ^ n) * quarterTurnMatrix m)ᵀ * K).map f =
    (((B.map f * (fibQRing ℝ) ^ n) * rotMatrix ((m : ℝ) * Real.pi / 2))ᵀ) * K.map f
  rw [Matrix.map_mul, Matrix.transpose_map, Matrix.map_mul, Matrix.map_mul, hpow]
  have hrot : (quarterTurnMatrix m).map f = rotMatrix ((m : ℝ) * Real.pi / 2) :=
    quarterTurnMatrix_cast_eq_rotMatrix m
  rw [hrot]

/-- Exact integer single-block round-trip for unimodular `K : Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem decryptBlockInt_encryptBlockInt (n : ℕ) (m : ℤ) {K : Matrix (Fin 2) (Fin 2) ℤ}
    (hK : IsUnit K.det) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    decryptBlockInt n m K (encryptBlockInt n m K B) = B := by
  unfold decryptBlockInt encryptBlockInt
  rw [hill_decrypt_encrypt_right hK, Matrix.transpose_transpose]
  have hR : (B * fibQ ^ n) * quarterTurnMatrix m * (quarterTurnMatrix m)ᵀ = B * fibQ ^ n := by
    rw [Matrix.mul_assoc, quarterTurnMatrix_mul_transpose m, Matrix.mul_one]
  rw [hR, Matrix.mul_assoc, fibQ_pow_mul_inv n, Matrix.mul_one]

/-- Exact rational single-block round-trip for any non-singular integer key `K` (`K.det ≠ 0`). -/
theorem decryptBlockRat_encryptBlockInt (n : ℕ) (m : ℤ) {K : Matrix (Fin 2) (Fin 2) ℤ}
    (hK : K.det ≠ 0) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    decryptBlockRat n m K (encryptBlockInt n m K B) = B.map (Int.cast : ℤ → ℚ) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  unfold decryptBlockRat encryptBlockInt
  have hdetQ : IsUnit (K.map f).det := by
    have hdet : (K.map f).det = f K.det := (RingHom.map_det f K).symm
    rw [hdet, isUnit_iff_ne_zero]
    simpa [f] using hK
  have hR : (quarterTurnMatrix m).map f * ((quarterTurnMatrix m)ᵀ).map f = 1 := by
    rw [← Matrix.map_mul, quarterTurnMatrix_mul_transpose m]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have hQ : (fibQ ^ n).map f * (fibQPowInv n).map f = 1 := by
    rw [← Matrix.map_mul, fibQ_pow_mul_inv n]
    exact Matrix.map_one f (map_zero f) (map_one f)
  change ((((((B * fibQ ^ n) * quarterTurnMatrix m)ᵀ * K).map f * (K.map f)⁻¹)ᵀ) *
    ((quarterTurnMatrix m)ᵀ).map f) * (fibQPowInv n).map f = B.map f
  rw [Matrix.map_mul, hill_decrypt_encrypt_right hdetQ,
    Matrix.transpose_map, Matrix.transpose_transpose, Matrix.map_mul, Matrix.map_mul]
  have hR' : (B.map f * (fibQ ^ n).map f) * (quarterTurnMatrix m).map f *
      ((quarterTurnMatrix m)ᵀ).map f = B.map f * (fibQ ^ n).map f := by
    rw [Matrix.mul_assoc, hR, Matrix.mul_one]
  rw [hR', Matrix.mul_assoc, hQ, Matrix.mul_one]

/-! ### End-to-End Message Encryption and Decryption (`main.tex:236-267`) -/

/-- Step 3 of encryption (`main.tex:240`): apply the initial cubic encoding `encodePair` elementwise
to the ASCII message list and paired prime list. -/
def encodeMessageList (msg primes : List ℕ) : List ℕ :=
  List.zipWith encodePair msg primes

/-- End-to-end message encryption (`main.tex:236-254`): encode `(msg, primes)` via Section 6,
pack into `2 × 2` blocks with `0`-padding, and encrypt each block via `encryptBlock`. -/
noncomputable def encryptMessage (n : ℕ) (θ : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (msg primes : List ℕ) : List (Matrix (Fin 2) (Fin 2) ℝ) :=
  (packBlocks4 ((encodeMessageList msg primes).map (Nat.cast : ℕ → ℝ))).map (encryptBlock n θ K)

/-- End-to-end message decryption using exact Cardano root recovery (`main.tex:259-267`):
decrypt each `2 × 2` block, flatten and remove `0`-padding, and apply `cardanoDecodeReal` with
the known prime list. -/
noncomputable def decryptMessageCardano (n : ℕ) (θ : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (primes : List ℕ) (cipher : List (Matrix (Fin 2) (Fin 2) ℝ)) : List ℝ :=
  List.zipWith cardanoDecodeReal (unpackBlocks4Real (cipher.map (decryptBlock n θ K))) primes

/-- End-to-end integer message encryption for quarter-turn angles `θ = m π / 2`
(`main.tex:236-254, 281`). -/
def encryptMessageInt (n : ℕ) (m : ℤ) (K : Matrix (Fin 2) (Fin 2) ℤ)
    (msg primes : List ℕ) : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  (packBlocks4 ((encodeMessageList msg primes).map (Nat.cast : ℕ → ℤ))).map (encryptBlockInt n m K)

/-- End-to-end integer message decryption for quarter-turn angles `θ = m π / 2` and
unimodular integer keys `K` (`main.tex:259-267`). -/
noncomputable def decryptMessageInt (n : ℕ) (m : ℤ) (K : Matrix (Fin 2) (Fin 2) ℤ)
    (primes : List ℕ) (cipher : List (Matrix (Fin 2) (Fin 2) ℤ)) : List ℕ :=
  List.zipWith (fun t y ↦ decodePairNat t.toNat y)
    (unpackBlocks4 (cipher.map (decryptBlockInt n m K))) primes

/-- Auxiliary: every entry of `encodeMessageList msg primes` is strictly positive whenever all
entries of `primes` are prime. -/
private lemma encodeMessageList_pos :
    ∀ (msg primes : List ℕ), (∀ p ∈ primes, p.Prime) →
      ∀ t ∈ encodeMessageList msg primes, 0 < t
  | [], _, _, _, ht => by simp [encodeMessageList] at ht
  | _, [], _, _, ht => by simp [encodeMessageList] at ht
  | x :: xs, p :: ps, hprimes, t, ht => by
    simp only [encodeMessageList, List.zipWith_cons_cons, List.mem_cons] at ht
    rcases ht with rfl | hmem
    · exact encodePair_pos_of_prime x (hprimes p (by simp))
    · exact encodeMessageList_pos xs ps (fun q hq ↦ hprimes q (by simp [hq])) t hmem

/-- Auxiliary: Cardano decoding after `encodeMessageList` recovers `msg.map Nat.cast`. -/
private lemma zipWith_cardanoDecodeReal_encodeMessageList :
    ∀ (msg primes : List ℕ), msg.length = primes.length → (∀ p ∈ primes, p.Prime) →
      List.zipWith cardanoDecodeReal
        ((encodeMessageList msg primes).map (Nat.cast : ℕ → ℝ)) primes =
        msg.map (Nat.cast : ℕ → ℝ)
  | [], [], _, _ => by simp [encodeMessageList]
  | x :: xs, p :: ps, hlen, hprimes => by
    have hcons : encodeMessageList (x :: xs) (p :: ps) =
        encodePair x p :: encodeMessageList xs ps := rfl
    rw [hcons, List.map_cons, List.zipWith_cons_cons, List.map_cons]
    have hp : p.Prime := hprimes p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq ↦ hprimes q (by simp [hq])
    have hlen' : xs.length = ps.length := by simpa using hlen
    rw [cardanoDecodeReal_encodePair_of_prime x hp,
      zipWith_cardanoDecodeReal_encodeMessageList xs ps hlen' hps]
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen

/-- Auxiliary: natural-number decoding after `encodeMessageList` recovers `msg`. -/
private lemma zipWith_decodePairNat_encodeMessageList :
    ∀ (msg primes : List ℕ), msg.length = primes.length → (∀ p ∈ primes, p.Prime) →
      List.zipWith (fun t y ↦ decodePairNat t.toNat y)
        ((encodeMessageList msg primes).map (Nat.cast : ℕ → ℤ)) primes = msg
  | [], [], _, _ => by simp [encodeMessageList]
  | x :: xs, p :: ps, hlen, hprimes => by
    have hcons : encodeMessageList (x :: xs) (p :: ps) =
        encodePair x p :: encodeMessageList xs ps := rfl
    rw [hcons, List.map_cons, List.zipWith_cons_cons, Int.toNat_natCast]
    have hp : p.Prime := hprimes p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq ↦ hprimes q (by simp [hq])
    have hlen' : xs.length = ps.length := by simpa using hlen
    rw [decodePairNat_encodePair_of_prime x hp,
      zipWith_decodePairNat_encodeMessageList xs ps hlen' hps]
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen

/-- **End-to-end proposed block cipher round-trip theorem (Cardano decoder)** (`main.tex:235-267`):
for any message `msg : List ℕ`, matching prime list `primes`, Fibonacci exponent `n`, rotation
angle `θ ∈ ℝ`, and invertible `2 × 2` key matrix `K` (`IsUnit K.det`), encrypting and then
decrypting recovers the exact message. -/
theorem decryptMessageCardano_encryptMessage (n : ℕ) (θ : ℝ)
    {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : IsUnit K.det)
    (msg primes : List ℕ) (hlen : msg.length = primes.length)
    (hprimes : ∀ p ∈ primes, p.Prime) :
    decryptMessageCardano n θ K primes (encryptMessage n θ K msg primes) =
      msg.map (Nat.cast : ℕ → ℝ) := by
  unfold decryptMessageCardano encryptMessage
  rw [List.map_map]
  have hcomp : decryptBlock n θ K ∘ encryptBlock n θ K = id := by
    funext B
    exact decryptBlock_encryptBlock n θ hK B
  rw [hcomp, List.map_id]
  have hnz : ∀ t ∈ (encodeMessageList msg primes).map (Nat.cast : ℕ → ℝ), t ≠ 0 := by
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨m, hm, rfl⟩ := ht
    have hpos : 0 < m := encodeMessageList_pos msg primes hprimes m hm
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [unpackBlocks4Real_packBlocks4 _ hnz]
  exact zipWith_cardanoDecodeReal_encodeMessageList msg primes hlen hprimes

/-- **End-to-end proposed block cipher round-trip theorem with Section 12 column-independent integer
key generation** (`main.tex:235-267, 299-317`): for any quarter-turn angle `θ = m π / 2` and any
column-independent integer key `K : Matrix (Fin 2) (Fin 2) ℤ`, encrypting and decrypting recovers
the exact message. -/
theorem decryptMessageCardano_encryptMessage_of_colIndep (n : ℕ) (m : ℤ)
    {K : Matrix (Fin 2) (Fin 2) ℤ} (hK : LinearIndependent ℤ K.col)
    (msg primes : List ℕ) (hlen : msg.length = primes.length)
    (hprimes : ∀ p ∈ primes, p.Prime) :
    decryptMessageCardano n ((m : ℝ) * Real.pi / 2) (K.map (Int.cast : ℤ → ℝ)) primes
      (encryptMessage n ((m : ℝ) * Real.pi / 2) (K.map (Int.cast : ℤ → ℝ)) msg primes) =
      msg.map (Nat.cast : ℕ → ℝ) :=
  decryptMessageCardano_encryptMessage n ((m : ℝ) * Real.pi / 2)
    (isUnit_map_real_of_colIndep2x2_int hK) msg primes hlen hprimes

/-- **End-to-end integer-exact block cipher round-trip theorem** (`main.tex:235-267, 281`): for
any quarter-turn angle `θ = m π / 2` and unimodular integer key `K` (`IsUnit K.det`), computable
integer encryption followed by computable integer decryption recovers `msg` identically. -/
theorem decryptMessageInt_encryptMessageInt (n : ℕ) (m : ℤ)
    {K : Matrix (Fin 2) (Fin 2) ℤ} (hK : IsUnit K.det)
    (msg primes : List ℕ) (hlen : msg.length = primes.length)
    (hprimes : ∀ p ∈ primes, p.Prime) :
    decryptMessageInt n m K primes (encryptMessageInt n m K msg primes) = msg := by
  unfold decryptMessageInt encryptMessageInt
  rw [List.map_map]
  have hcomp : decryptBlockInt n m K ∘ encryptBlockInt n m K = id := by
    funext B
    exact decryptBlockInt_encryptBlockInt n m hK B
  rw [hcomp, List.map_id]
  have hnz : ∀ t ∈ (encodeMessageList msg primes).map (Nat.cast : ℕ → ℤ), t ≠ 0 := by
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    have hpos : 0 < k := encodeMessageList_pos msg primes hprimes k hk
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [unpackBlocks4_packBlocks4 _ hnz]
  exact zipWith_decodePairNat_encodeMessageList msg primes hlen hprimes

/-! ### Unconditional Non-Degenerate End-to-End Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness for the full proposed block cipher:
the 5-character ASCII message `[65, 66, 67, 68, 69]` (`"ABCDE"`, spanning 2 blocks with 3 entries
of `0`-padding), 5 distinct primes `[13, 17, 19, 23, 29]`, Fibonacci exponent `n = 5`, quarter-turn
rotation `m = 1` (`θ = π / 2`), and non-diagonal unimodular integer key `K = [[2, 1], [3, 2]]`
jointly satisfy all hypotheses and round-trip cleanly under both integer and Cardano decryption. -/
theorem cipher_end_to_end_nonvacuity_witness :
    let msg : List ℕ := [65, 66, 67, 68, 69]
    let primes : List ℕ := [13, 17, 19, 23, 29]
    let K : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![3, 2]]
    msg.length = primes.length ∧
    (∀ p ∈ primes, p.Prime) ∧
    LinearIndependent ℤ K.col ∧
    IsUnit K.det ∧
    (encryptMessageInt 5 1 K msg primes).length = 2 ∧
    decryptMessageInt 5 1 K primes (encryptMessageInt 5 1 K msg primes) = msg ∧
    decryptMessageCardano 5 ((1 : ℤ) * Real.pi / 2) (K.map (Int.cast : ℤ → ℝ)) primes
      (encryptMessage 5 ((1 : ℤ) * Real.pi / 2) (K.map (Int.cast : ℤ → ℝ)) msg primes) =
      msg.map (Nat.cast : ℕ → ℝ) := by
  intro msg primes K
  have hlen : msg.length = primes.length := by decide
  have hprimes : ∀ p ∈ primes, p.Prime := by
    intro p hp
    simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hdet : K.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [K]
  have hunit : IsUnit K.det := by
    rw [hdet]
    exact isUnit_one
  have hind : LinearIndependent ℤ K.col :=
    (colIndep2x2_iff_det_ne_zero K).mpr (by rw [hdet]; norm_num)
  have hblocks : (encryptMessageInt 5 1 K msg primes).length = 2 := by
    simp [encryptMessageInt, encodeMessageList, packBlocks4, msg, primes]
  exact ⟨hlen, hprimes, hind, hunit, hblocks,
    decryptMessageInt_encryptMessageInt 5 1 hunit msg primes hlen hprimes,
    decryptMessageCardano_encryptMessage_of_colIndep 5 1 hind msg primes hlen hprimes⟩

end Papers.arxiv_2212_12300
