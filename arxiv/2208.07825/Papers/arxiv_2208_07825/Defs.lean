module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Shariatzadeh, Mohammad Javad Rostami,
   Mahdi Eftekhari, "An Adaptive Image Encryption Scheme Guided by Fuzzy Models",
   arXiv:2208.07825, https://arxiv.org/abs/2208.07825, DOI:
   https://doi.org/10.22111/IJFS.2023.7876. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.ContinuousOn

/-!
# Core Definitions, Tent Chaotic Map, Key Schedule, and 1029-Bit Key Structure

This module defines the foundational data types and mathematical primitives of
Shariatzadeh, Rostami, and Eftekhari, *"An Adaptive Image Encryption Scheme Guided by
Fuzzy Models"* (`arXiv:2208.07825`), Sections 3.1, 3.2, 3.3, and 4.1.

## Main definitions

- `Pixel`, `Block128`, `Block512`, `DecKeyBits`, `FlatImage`, `GridImage`: grayscale pixel,
  128-bit AES block, 512-bit SHA-512 / XOR-chaining block, 1029-bit decryption key, and
  1D/2D image carriers built on `Cslib.BitString`.
- `flattenImage`, `block128EquivPixels`, `block512EquivPixels`, `flatImageEquivAesBlocks`,
  `flatImageEquivHashBlocks`: lossless block-reshaping equivalences via
  `Cslib.BitString.blocksEquiv`.
- `tentMap`, `tentOrbit`, `tentSeq`, `tentByte`: tent chaotic map (`main.tex:250-255`, Eq. 1)
  and byte quantization (`main.tex:420`, Eq. 3).
- `bi2de`, `keyToUnitReal`, `KeySchedule`, `deriveKeySchedule`: SHA-512 key splitting into
  initial chaotic values `x₀, x₁, x₂, x_AES ∈ [0, 1)` and 128-bit Phase 2 key
  (`main.tex:402-413`, Eq. 2; `main.tex:512-515`, Eq. 4).
- `DecryptionKey`, `decryptionKeyEquiv`: 1029-bit decryption key structure (`512 + 512 + 1 + 4`)
  and exact bijection with `Cslib.BitString 1029` (`main.tex:521`, `main.tex:536-539`).
- `shaCh`, `shaMa`: SHA-512 bitwise choice and majority round primitives (`main.tex:325`).

## Main results

- `tentMap_mem_Icc`, `tentOrbit_mem_Icc`, `continuous_tentMap`, `tentMap_symm`,
  `tentMap_fixed_interior`, `abs_tentMap_sub_of_lt_half`, `abs_tentMap_sub_of_half_le`.
- `keyToUnitReal_mem_Ico`, `deriveKeySchedule_x0_mem_Ico`, `deriveKeySchedule_x1_mem_Ico`,
  `deriveKeySchedule_x2_mem_Ico`, `deriveKeySchedule_xAes_mem_Ico`.
- `card_decryptionKey`, `keySpace_precision_bounds`.
- `shaCh_apply_eq_cond`, `shaMa_apply_eq_true_iff`, `shaMa_comm_left`, `shaMa_comm_right`.
-/

public section

namespace Papers.arxiv_2208_07825

open Cslib

/-! ### Image and Bit-Block Carriers -/

/-- An 8-bit grayscale pixel intensity (`0` to `255`), represented as `Cslib.BitString 8`. -/
abbrev Pixel : Type := BitString 8

/-- A 128-bit data block or AES-128 key (`4 × 4` grayscale pixels). -/
abbrev Block128 : Type := BitString 128

/-- A 512-bit block: primary key, SHA-512 digest, or XOR-by-hash block (`64` pixels). -/
abbrev Block512 : Type := BitString 512

/-- A packed 1029-bit decryption key (`512 + 512 + 1 + 4 = 1029` bits, `main.tex:521`). -/
abbrev DecKeyBits : Type := BitString 1029

/-- A flattened 1D grayscale image of `L` pixels (`main.tex:296`). -/
abbrev FlatImage (L : ℕ) : Type := Fin L → Pixel

/-- A 2D `M × N` grayscale image (`main.tex:295`). -/
abbrev GridImage (M N : ℕ) : Type := Fin M × Fin N → Pixel

/-- Lossless flattening equivalence between an `M × N` 2D image and a 1D vector of `M * N` pixels
(`main.tex:295-296`). -/
def flattenImage {M N : ℕ} : GridImage M N ≃ FlatImage (M * N) :=
  Equiv.arrowCongr finProdFinEquiv (Equiv.refl Pixel)

/-- Lossless equivalence between a 128-bit block and `16` grayscale pixels (`4 × 4` block,
`main.tex:516`). -/
def block128EquivPixels : Block128 ≃ (Fin 16 → Pixel) :=
  BitString.blocksEquiv (m := 16) (k := 8)

/-- Lossless equivalence between a 512-bit block and `64` grayscale pixels (`main.tex:518`). -/
def block512EquivPixels : Block512 ≃ (Fin 64 → Pixel) :=
  BitString.blocksEquiv (m := 64) (k := 8)

/-- Lossless partition of a `(b * 16)`-pixel image into `b` 128-bit AES blocks (`main.tex:516`). -/
def flatImageEquivAesBlocks (b : ℕ) : FlatImage (b * 16) ≃ (Fin b → Block128) :=
  (BitString.blocksEquiv (m := b) (k := 16)).trans
    (Equiv.piCongrRight fun _ ↦ block128EquivPixels.symm)

/-- Lossless partition of a `(b * 64)`-pixel image into `b` 512-bit hash blocks (`main.tex:518`). -/
def flatImageEquivHashBlocks (b : ℕ) : FlatImage (b * 64) ≃ (Fin b → Block512) :=
  (BitString.blocksEquiv (m := b) (k := 64)).trans
    (Equiv.piCongrRight fun _ ↦ block512EquivPixels.symm)

/-- Lossless partition of a `(b * 64)`-pixel image into `b * 4` 128-bit AES blocks. -/
def flatImageEquivQuadAesBlocks (b : ℕ) : FlatImage (b * 64) ≃ (Fin (b * 4) → Block128) :=
  (Equiv.arrowCongr (finCongr (by ring : b * 64 = (b * 4) * 16)) (Equiv.refl Pixel)).trans
    (flatImageEquivAesBlocks (b * 4))

/-! ### Tent Chaotic Map (`main.tex:241-290`, Eq. 1 & `main.tex:419-421`, Eq. 3) -/

/-- The one-dimensional tent chaotic map with parameter `μ` (`main.tex:250-255`, Eq. 1):
`T_μ(x) = μ x` if `x < 1/2`, and `μ (1 - x)` if `x ≥ 1/2`. -/
noncomputable def tentMap (μ x : ℝ) : ℝ :=
  if x < 1 / 2 then μ * x else μ * (1 - x)

/-- Evaluation of `tentMap` on the left branch `x < 1 / 2`. -/
theorem tentMap_of_lt_half {μ x : ℝ} (hx : x < 1 / 2) : tentMap μ x = μ * x := by
  simp only [tentMap, hx, ↓reduceIte]

/-- Evaluation of `tentMap` on the right branch `1 / 2 ≤ x`. -/
theorem tentMap_of_half_le {μ x : ℝ} (hx : 1 / 2 ≤ x) : tentMap μ x = μ * (1 - x) := by
  simp only [tentMap, not_lt.mpr hx, ↓reduceIte]

/-- Mirror symmetry of the tent map about `x = 1 / 2`: `T_μ(1 - x) = T_μ(x)`. -/
theorem tentMap_symm (μ x : ℝ) : tentMap μ (1 - x) = tentMap μ x := by
  by_cases hx : x < 1 / 2
  · have h1 : ¬ (1 - x < 1 / 2) := by linarith
    simp only [tentMap, hx, h1, ↓reduceIte]
    ring
  · by_cases hEq : x = 1 / 2
    · subst hEq
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf]
    · have hgt : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hx) (Ne.symm hEq)
      have h1 : 1 - x < 1 / 2 := by linarith
      simp only [tentMap, hx, h1, ↓reduceIte]

/-- For `0 ≤ μ` and `x ∈ [0, 1]`, the tent map stays nonnegative. -/
theorem tentMap_nonneg {μ x : ℝ} (hμ : 0 ≤ μ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ tentMap μ x := by
  unfold tentMap
  split_ifs with h
  · positivity
  · have : 0 ≤ 1 - x := by linarith
    positivity

/-- For `0 ≤ μ`, the tent map is bounded above by `μ / 2`. -/
theorem tentMap_le_half_mul {μ x : ℝ} (hμ : 0 ≤ μ) : tentMap μ x ≤ μ / 2 := by
  unfold tentMap
  split_ifs with h
  · nlinarith
  · have : 1 - x ≤ 1 / 2 := by linarith
    nlinarith

/-- Invariance of `[0, 1]` under the tent chaotic map for `μ ∈ [0, 2]` (`main.tex:417`). -/
theorem tentMap_mem_Icc {μ x : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    tentMap μ x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tentMap_nonneg hμ0 hx.1 hx.2, ?_⟩
  have hle := tentMap_le_half_mul (x := x) hμ0
  linarith

/-- Continuity of the tent chaotic map on `ℝ`. -/
@[fun_prop]
theorem continuous_tentMap (μ : ℝ) : Continuous (tentMap μ) := by
  have hEq : tentMap μ = fun x ↦ μ * min x (1 - x) := by
    ext x
    unfold tentMap
    split_ifs with h
    · rw [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith)]
  rw [hEq]
  fun_prop

/-- Zero is a fixed point of `tentMap μ` for every `μ`. -/
theorem tentMap_fixed_zero (μ : ℝ) : tentMap μ 0 = 0 := by
  rw [tentMap_of_lt_half (by norm_num : (0 : ℝ) < 1 / 2), mul_zero]

/-- For `1 ≤ μ`, `μ / (1 + μ)` is a nonzero fixed point of `tentMap μ` in `[1/2, 1)`. -/
theorem tentMap_fixed_interior {μ : ℝ} (hμ : 1 ≤ μ) :
    tentMap μ (μ / (1 + μ)) = μ / (1 + μ) := by
  have hpos : 0 < 1 + μ := by linarith
  have hhalf : 1 / 2 ≤ μ / (1 + μ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
    linarith
  rw [tentMap_of_half_le hhalf]
  field_simp [hpos.ne']
  ring

/-- Local stretching by factor `|μ|` on the left branch `(-∞, 1/2)` (sensitivity to initial
conditions when `μ > 1`, `main.tex:244`). -/
theorem abs_tentMap_sub_of_lt_half {μ x y : ℝ} (hx : x < 1 / 2) (hy : y < 1 / 2) :
    |tentMap μ x - tentMap μ y| = |μ| * |x - y| := by
  rw [tentMap_of_lt_half hx, tentMap_of_lt_half hy, ← mul_sub, abs_mul]

/-- Local stretching by factor `|μ|` on the right branch `[1/2, ∞)` (sensitivity to initial
conditions when `μ > 1`, `main.tex:244`). -/
theorem abs_tentMap_sub_of_half_le {μ x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |tentMap μ x - tentMap μ y| = |μ| * |x - y| := by
  rw [tentMap_of_half_le hx, tentMap_of_half_le hy]
  have h : μ * (1 - x) - μ * (1 - y) = -μ * (x - y) := by ring
  rw [h, abs_mul, abs_neg]

/-- The `n`-th iterate `x_n = T_μ^[n](x_0)` of the tent chaotic map. -/
noncomputable def tentOrbit (μ x₀ : ℝ) (n : ℕ) : ℝ :=
  (tentMap μ)^[n] x₀

/-- Base case `tentOrbit μ x₀ 0 = x₀`. -/
@[simp]
theorem tentOrbit_zero (μ x₀ : ℝ) : tentOrbit μ x₀ 0 = x₀ := by
  rfl

/-- Step recurrence `tentOrbit μ x₀ (n + 1) = tentMap μ (tentOrbit μ x₀ n)`. -/
@[simp]
theorem tentOrbit_succ (μ x₀ : ℝ) (n : ℕ) :
    tentOrbit μ x₀ (n + 1) = tentMap μ (tentOrbit μ x₀ n) := by
  exact Function.iterate_succ_apply' (tentMap μ) n x₀

/-- Every iterate of the tent map starting in `[0, 1]` stays in `[0, 1]` for `μ ∈ [0, 2]`. -/
theorem tentOrbit_mem_Icc {μ x₀ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2)
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    tentOrbit μ x₀ n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx₀
  | succ k ih =>
    rw [tentOrbit_succ]
    exact tentMap_mem_Icc hμ0 hμ2 ih

/-- Chaotic sequence of length `L` generated by iterating the tent map (`x₁, …, x_L`). -/
noncomputable def tentSeq (μ x₀ : ℝ) (L : ℕ) : Fin L → ℝ :=
  fun i ↦ tentOrbit μ x₀ (i.val + 1)

/-- Every entry of `tentSeq μ x₀ L` lies in `[0, 1]` for `μ ∈ [0, 2]` and `x₀ ∈ [0, 1]`. -/
theorem tentSeq_mem_Icc {μ x₀ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2)
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (L : ℕ) (i : Fin L) :
    tentSeq μ x₀ L i ∈ Set.Icc (0 : ℝ) 1 :=
  tentOrbit_mem_Icc hμ0 hμ2 hx₀ (i.val + 1)

/-- Byte quantization `t_i = mod(⌊x_i × 10¹⁴⌋, 256)` mapped to `Pixel = BitString 8`
(`main.tex:420`, Eq. 3). -/
noncomputable def tentByte (x : ℝ) : Pixel :=
  (BitString.equivFin 8).symm ⟨⌊x * (10 : ℝ) ^ 14⌋₊ % 256, Nat.mod_lt _ (by decide)⟩

/-- The integer value of `tentByte x` equals `⌊x * 10¹⁴⌋₊ % 256` and lies in `[0, 255]`. -/
theorem val_equivFin_tentByte (x : ℝ) :
    (BitString.equivFin 8 (tentByte x) : ℕ) = ⌊x * (10 : ℝ) ^ 14⌋₊ % 256 := by
  simp only [tentByte, Equiv.apply_symm_apply]

/-! ### Key Schedule (`main.tex:402-413`, Eq. 2 & `main.tex:512-515`, Eq. 4) -/

/-- Binary-to-decimal conversion `bi2de` of an `n`-bit string (`main.tex:414`). -/
def bi2de {n : ℕ} (w : BitString n) : ℕ :=
  (BitString.equivFin n w).val

/-- `bi2de w` is strictly less than `2 ^ n`. -/
theorem bi2de_lt {n : ℕ} (w : BitString n) : bi2de w < 2 ^ n :=
  (BitString.equivFin n w).isLt

/-- `bi2de` is injective on `BitString n`. -/
theorem bi2de_injective {n : ℕ} : Function.Injective (bi2de (n := n)) := by
  intro x y h
  exact (BitString.equivFin n).injective (Fin.ext h)

/-- `bi2de` inverts `(BitString.equivFin n).symm`. -/
@[simp]
theorem bi2de_equivFin_symm {n : ℕ} (k : Fin (2 ^ n)) :
    bi2de ((BitString.equivFin n).symm k) = k.val := by
  unfold bi2de
  simp only [Equiv.apply_symm_apply]

/-- Normalizes a 128-bit vector into `[0, 1)` via `bi2de(w) / 2¹²⁸` (`main.tex:405-409, 514`). -/
noncomputable def keyToUnitReal (w : Block128) : ℝ :=
  (bi2de w : ℝ) / (2 : ℝ) ^ 128

/-- `keyToUnitReal w` always lies in the half-open unit interval `[0, 1)`. -/
theorem keyToUnitReal_mem_Ico (w : Block128) : keyToUnitReal w ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · unfold keyToUnitReal
    positivity
  · unfold keyToUnitReal
    rw [div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128)]
    have hlt : bi2de w < 2 ^ 128 := bi2de_lt w
    exact_mod_cast hlt

/-- `keyToUnitReal w` always lies in `[0, 1]`, giving a valid initial value for the tent map. -/
theorem keyToUnitReal_mem_Icc (w : Block128) : keyToUnitReal w ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ico_subset_Icc_self (keyToUnitReal_mem_Ico w)

/-- Chaotic initial conditions and Phase 2 AES key derived from `K_512 = SHA-512(primaryKey)`
(`main.tex:402-413`, Eq. 2 & `main.tex:512-515`, Eq. 4). -/
@[ext]
structure KeySchedule where
  /-- Initial condition `x₀` for the Step 3 tent-map XOR stream. -/
  x0 : ℝ
  /-- Initial condition `x₁` for the Step 4 pixel-shuffling tent map. -/
  x1 : ℝ
  /-- Initial condition `x₂` for the Step 5 genetic-crossover tent map. -/
  x2 : ℝ
  /-- 128-bit key `K_512[385:512]` for the Phase 2 AES-Chaos module. -/
  phase2Key : Block128
  /-- Initial condition `x_AES = bi2de(phase2Key) / 2¹²⁸` for AES-Chaos block ordering. -/
  xAes : ℝ

/-- Derives `(x₀, x₁, x₂, phase2Key, x_AES)` by partitioning `k512 : Block512` into four
128-bit segments (`main.tex:402-413, 512-515`). -/
noncomputable def deriveKeySchedule (k512 : Block512) : KeySchedule :=
  let seg : Fin 4 → Block128 := BitString.block (m := 4) (k := 128) k512
  { x0 := keyToUnitReal (seg 0)
    x1 := keyToUnitReal (seg 1)
    x2 := keyToUnitReal (seg 2)
    phase2Key := seg 3
    xAes := keyToUnitReal (seg 3) }

/-- `x₀` derived from any 512-bit hash lies in `[0, 1)`. -/
theorem deriveKeySchedule_x0_mem_Ico (k512 : Block512) :
    (deriveKeySchedule k512).x0 ∈ Set.Ico (0 : ℝ) 1 :=
  keyToUnitReal_mem_Ico _

/-- `x₁` derived from any 512-bit hash lies in `[0, 1)`. -/
theorem deriveKeySchedule_x1_mem_Ico (k512 : Block512) :
    (deriveKeySchedule k512).x1 ∈ Set.Ico (0 : ℝ) 1 :=
  keyToUnitReal_mem_Ico _

/-- `x₂` derived from any 512-bit hash lies in `[0, 1)`. -/
theorem deriveKeySchedule_x2_mem_Ico (k512 : Block512) :
    (deriveKeySchedule k512).x2 ∈ Set.Ico (0 : ℝ) 1 :=
  keyToUnitReal_mem_Ico _

/-- `x_AES` derived from any 512-bit hash lies in `[0, 1)`. -/
theorem deriveKeySchedule_xAes_mem_Ico (k512 : Block512) :
    (deriveKeySchedule k512).xAes ∈ Set.Ico (0 : ℝ) 1 :=
  keyToUnitReal_mem_Ico _

/-- Consistency equation `x_AES = bi2de(phase2Key) / 2¹²⁸` (Eq. 4, `main.tex:514`). -/
theorem deriveKeySchedule_xAes_eq (k512 : Block512) :
    (deriveKeySchedule k512).xAes = keyToUnitReal (deriveKeySchedule k512).phase2Key := by
  rfl

/-! ### 1029-Bit Decryption Key and Key Space (`main.tex:521, 536-539`) -/

/-- The 1029-bit decryption key produced during encryption (`main.tex:521`):
512-bit primary key, 512-bit plain-image SHA-512 hash, 1-bit AES-Chaos flag, and
4-bit XOR-by-hash iteration counter (`0` to `15`). -/
@[ext]
structure DecryptionKey where
  /-- 512-bit master primary key. -/
  primaryKey : Block512
  /-- 512-bit SHA-512 digest of the plain image (Phase 1, Step 1). -/
  imageHash : Block512
  /-- 1-bit flag recording whether the AES-Chaos module was executed (Phase 2, Checkpoint 1). -/
  aesFlag : Bool
  /-- 4-bit count (`0..15`) of XOR-by-hash iterations applied (Phase 2, Checkpoint 2). -/
  xorRounds : Fin 16

private def appendEquiv (a b : ℕ) : BitString a × BitString b ≃ BitString (a + b) where
  toFun p := Fin.append p.1 p.2
  invFun x := (BitString.fstBits x, BitString.sndBits x)
  left_inv p := Prod.ext (BitString.fstBits_append p.1 p.2) (BitString.sndBits_append p.1 p.2)
  right_inv x := BitString.append_fstBits_sndBits x

private def boolEquivBitStringOne : Bool ≃ BitString 1 where
  toFun b := fun _ ↦ b
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := by
    funext i
    fin_cases i
    rfl

private def fin16EquivBitStringFour : Fin 16 ≃ BitString 4 :=
  (BitString.equivFin 4).symm

/-- Exact bit-packing bijection between `DecryptionKey` and `BitString 1029`
(`512 + 512 + 1 + 4 = 1029` bits, `main.tex:521`). -/
def decryptionKeyEquiv : DecryptionKey ≃ DecKeyBits where
  toFun k :=
    appendEquiv 1025 4
      (appendEquiv 1024 1
        (appendEquiv 512 512 (k.primaryKey, k.imageHash), boolEquivBitStringOne k.aesFlag),
        fin16EquivBitStringFour k.xorRounds)
  invFun w :=
    let p1 := (appendEquiv 1025 4).symm w
    let p2 := (appendEquiv 1024 1).symm p1.1
    let p3 := (appendEquiv 512 512).symm p2.1
    { primaryKey := p3.1
      imageHash := p3.2
      aesFlag := boolEquivBitStringOne.symm p2.2
      xorRounds := fin16EquivBitStringFour.symm p1.2 }
  left_inv k := by
    cases k
    simp only [Equiv.symm_apply_apply]
  right_inv w := by
    simp only [Equiv.apply_symm_apply, Prod.mk.eta]

instance instFintypeDecryptionKey : Fintype DecryptionKey :=
  Fintype.ofEquiv DecKeyBits decryptionKeyEquiv.symm

/-- The structured decryption key space has exact cardinality `2 ^ 1029` (`main.tex:536`). -/
theorem card_decryptionKey : Fintype.card DecryptionKey = 2 ^ 1029 := by
  rw [Fintype.card_congr decryptionKeyEquiv, BitString.card]

/-- Exact integer bounds verifying the key-space precision calculation in Section 4.1
(`main.tex:538`, Eq. 5): `2¹⁰⁷⁵ = 2¹⁰²⁹ · 2⁴⁶ < 2¹⁰²⁹ · 10¹⁴ < 2¹⁰⁷⁶`. -/
theorem keySpace_precision_bounds :
    2 ^ 1075 < 2 ^ 1029 * 10 ^ 14 ∧ 2 ^ 1029 * 10 ^ 14 < 2 ^ 1076 := by
  have h1 : 2 ^ 46 < 10 ^ 14 := by norm_num
  have h2 : 10 ^ 14 < 2 ^ 47 := by norm_num
  have hpos : 0 < 2 ^ 1029 := by positivity
  constructor
  · calc
      2 ^ 1075 = 2 ^ 1029 * 2 ^ 46 := by rw [← pow_add]
      _ < 2 ^ 1029 * 10 ^ 14 := Nat.mul_lt_mul_of_pos_left h1 hpos
  · calc
      2 ^ 1029 * 10 ^ 14 < 2 ^ 1029 * 2 ^ 47 := Nat.mul_lt_mul_of_pos_left h2 hpos
      _ = 2 ^ 1076 := by rw [← pow_add]

/-! ### SHA-512 Round Boolean Primitives (Fig. 2 caption, `main.tex:325`) -/

/-- Bitwise choice function `Ch(E, F, G) = (E ∧ F) ⊕ (¬E ∧ G)` (`main.tex:325`). -/
def shaCh {n : ℕ} (e f g : BitString n) : BitString n :=
  fun i ↦ xor (e i && f i) ((!e i) && g i)

/-- Bitwise majority function `Ma(A, B, C) = (A ∧ B) ⊕ (A ∧ C) ⊕ (B ∧ C)` (`main.tex:325`). -/
def shaMa {n : ℕ} (a b c : BitString n) : BitString n :=
  fun i ↦ xor (xor (a i && b i) (a i && c i)) (b i && c i)

/-- `shaCh e f g` selects bit `f i` when `e i = true` and `g i` when `e i = false`. -/
theorem shaCh_apply_eq_cond {n : ℕ} (e f g : BitString n) (i : Fin n) :
    shaCh e f g i = if e i then f i else g i := by
  unfold shaCh
  cases e i <;> cases f i <;> cases g i <;> rfl

/-- `shaMa a b c` outputs `true` at bit `i` iff at least two of `a i`, `b i`, `c i` are `true`. -/
theorem shaMa_apply_eq_true_iff {n : ℕ} (a b c : BitString n) (i : Fin n) :
    shaMa a b c i = true ↔ 2 ≤ (a i).toNat + (b i).toNat + (c i).toNat := by
  unfold shaMa
  cases a i <;> cases b i <;> cases c i <;> decide

/-- Symmetry of `shaMa` in its first two arguments. -/
theorem shaMa_comm_left {n : ℕ} (a b c : BitString n) : shaMa a b c = shaMa b a c := by
  funext i
  unfold shaMa
  cases a i <;> cases b i <;> cases c i <;> rfl

/-- Symmetry of `shaMa` in its last two arguments. -/
theorem shaMa_comm_right {n : ℕ} (a b c : BitString n) : shaMa a b c = shaMa a c b := by
  funext i
  unfold shaMa
  cases a i <;> cases b i <;> cases c i <;> rfl

end Papers.arxiv_2208_07825
