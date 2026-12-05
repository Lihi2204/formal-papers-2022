module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipnarayan Das, Asha Durafe, Vinod Patidar,
   "An Efficient Light-weight LSB steganography with Deep learning Steganalysis",
   arXiv:2211.08680, https://arxiv.org/abs/2211.08680, DOI:
   https://doi.org/10.1201/9781003218111-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Lightweight Two-Layer LSB Steganography

This module defines the data types, encoding maps, decimal last-digit embedding and extraction
operations, residual standard-deviation channel selector, disjoint-channel graphical key overlay,
and image quality metrics (`MSE`, `PSNR`, `SSIM`) from Dipnarayan Das, Asha Durafe, and Vinod
Patidar, *An Efficient Light-weight LSB steganography with Deep learning Steganalysis*
(`arXiv:2211.08680`, Sections 2–4 and Appendix 1–9).

## Main definitions

* `Papers.arxiv_2211_08680.Channel`: RGB/BGR color channels (`.blue`, `.green`, `.red`).
* `Papers.arxiv_2211_08680.RGBImage`: lossless 8-bit 3-channel image on `Cslib.Crypto.Byte`.
* `Papers.arxiv_2211_08680.ASCIIKey`: single-letter ASCII encryption key (`a-zA-Z`, 52 keys).
* `Papers.arxiv_2211_08680.Dec3`: 3-digit base-10 character code representation.
* `Papers.arxiv_2211_08680.embedDigitNat`, `embedDigitThreeBranch`, `embedDigitApp4`,
  `embedDigitByte`, `embedDigitWrap`, `embedDigitSat`: decimal last-digit pixel embedding.
* `Papers.arxiv_2211_08680.selectChannel`: minimum residual standard-deviation channel selector.
* `Papers.arxiv_2211_08680.overlayMaskSingle`, `overlayMaskDual`: Layer-2 graphical key overlays.
* `Papers.arxiv_2211_08680.imageMSE`, `imagePSNR`, `sampleSSIM`: image fidelity metrics.
-/

public section

namespace Papers.arxiv_2211_08680

open Cslib.Crypto

/-! ### RGB Channels and Lossless 8-Bit Images -/

/-- The three color channels of an RGB/BGR cover image (Section 2; Appendix 3 BGR ordering). -/
inductive Channel : Type
  /-- Blue channel (OpenCV index `0`, Appendix 6 `choose = 1`). -/
  | blue
  /-- Green channel (OpenCV index `1`, Appendix 6 `choose = 2`). -/
  | green
  /-- Red channel (OpenCV index `2`, Appendix 6 `choose = 3`). -/
  | red
  deriving DecidableEq, Repr

/-- Equivalence between `Channel` and `Fin 3` matching Appendix 3's BGR indexing. -/
def Channel.equivFin3 : Channel ≃ Fin 3 where
  toFun
    | .blue => 0
    | .green => 1
    | .red => 2
  invFun
    | ⟨0, _⟩ => .blue
    | ⟨1, _⟩ => .green
    | ⟨2, _⟩ => .red
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Channel` is finite with 3 elements. -/
instance Channel.instFintype : Fintype Channel :=
  Fintype.ofEquiv (Fin 3) Channel.equivFin3.symm

/-- A 3-channel color image has exactly 3 color channels. -/
@[simp] theorem card_channel : Fintype.card Channel = 3 := by
  rw [Fintype.card_congr Channel.equivFin3, Fintype.card_fin]

/-- Summation over `Channel` expands into blue, green, and red terms. -/
theorem sum_channel {M : Type*} [AddCommMonoid M] (f : Channel → M) :
    ∑ c : Channel, f c = f .blue + f .green + f .red := by
  rw [Fintype.sum_equiv Channel.equivFin3 f (fun i ↦ f (Channel.equivFin3.symm i))
    (fun c ↦ by simp)]
  rw [Fin.sum_univ_three]
  rfl

/-- A lossless 8-bit 3-channel RGB image of dimensions `rows × cols` (Section 2; Appendix 3).
Each pixel intensity per channel is a canonical unsigned byte `Cslib.Crypto.Byte = Fin (2 ^ 8)`. -/
@[ext]
structure RGBImage (rows cols : ℕ) where
  /-- Intensity value in `{0, …, 255}` at row `r`, column `c`, and channel `ch`. -/
  pixel : Fin rows → Fin cols → Channel → Byte

/-- Row-major serialization of a single channel into a function on `Fin (rows * cols)`
(Appendix 3: `for i in range(rows): for j in range(cols):`). -/
def RGBImage.serializeChannelFn {rows cols : ℕ} (img : RGBImage rows cols) (ch : Channel) :
    Fin (rows * cols) → Byte :=
  fun idx ↦
    let rc := finProdFinEquiv.symm idx
    img.pixel rc.1 rc.2 ch

/-- Row-major serialization of a single channel as a `List Byte` of length `rows * cols`. -/
def RGBImage.serializeChannel {rows cols : ℕ} (img : RGBImage rows cols) (ch : Channel) :
    List Byte :=
  List.ofFn (img.serializeChannelFn ch)

/-- Evaluation of `serializeChannelFn` at row-major index `finProdFinEquiv (r, c)`. -/
@[simp] theorem RGBImage.serializeChannelFn_finProdFinEquiv {rows cols : ℕ}
    (img : RGBImage rows cols) (ch : Channel) (r : Fin rows) (c : Fin cols) :
    img.serializeChannelFn ch (finProdFinEquiv (r, c)) = img.pixel r c ch := by
  simp [RGBImage.serializeChannelFn]

/-- Serializing a channel of an `rows × cols` image yields `rows * cols` bytes. -/
@[simp] theorem RGBImage.length_serializeChannel {rows cols : ℕ}
    (img : RGBImage rows cols) (ch : Channel) :
    (img.serializeChannel ch).length = rows * cols := by
  simp [RGBImage.serializeChannel]

/-- Replace a single channel `ch` of an RGB image from a serialized `Fin (rows * cols) → Byte`
array, leaving the other two channels unchanged. -/
def RGBImage.setChannelFromFn {rows cols : ℕ} (img : RGBImage rows cols) (ch : Channel)
    (vals : Fin (rows * cols) → Byte) : RGBImage rows cols where
  pixel r c ch' :=
    if ch' = ch then vals (finProdFinEquiv (r, c)) else img.pixel r c ch'

/-- Reading back the channel written by `setChannelFromFn` recovers `vals` pointwise. -/
@[simp] theorem RGBImage.serializeChannelFn_setChannelFromFn_self {rows cols : ℕ}
    (img : RGBImage rows cols) (ch : Channel) (vals : Fin (rows * cols) → Byte) :
    (img.setChannelFromFn ch vals).serializeChannelFn ch = vals := by
  funext idx
  simp only [RGBImage.serializeChannelFn, RGBImage.setChannelFromFn, ↓reduceIte]
  exact congrArg vals (finProdFinEquiv.apply_symm_apply idx)

/-- Updating channel `ch` leaves every other channel `ch' ≠ ch` untouched. -/
theorem RGBImage.serializeChannelFn_setChannelFromFn_ne {rows cols : ℕ}
    (img : RGBImage rows cols) {ch ch' : Channel} (hne : ch' ≠ ch)
    (vals : Fin (rows * cols) → Byte) :
    (img.setChannelFromFn ch vals).serializeChannelFn ch' = img.serializeChannelFn ch' := by
  funext idx
  simp [RGBImage.serializeChannelFn, RGBImage.setChannelFromFn, hne]

/-- Pixel lookup on a channel written by `setChannelFromFn` for a distinct channel is unchanged. -/
theorem RGBImage.pixel_setChannelFromFn_ne {rows cols : ℕ}
    (img : RGBImage rows cols) {ch ch' : Channel} (hne : ch' ≠ ch)
    (vals : Fin (rows * cols) → Byte) (r : Fin rows) (c : Fin cols) :
    (img.setChannelFromFn ch vals).pixel r c ch' = img.pixel r c ch' := by
  simp [RGBImage.setChannelFromFn, hne]

/-- Pixel lookup on the channel written by `setChannelFromFn` equals the serialized entry. -/
@[simp] theorem RGBImage.pixel_setChannelFromFn_self {rows cols : ℕ}
    (img : RGBImage rows cols) (ch : Channel)
    (vals : Fin (rows * cols) → Byte) (r : Fin rows) (c : Fin cols) :
    (img.setChannelFromFn ch vals).pixel r c ch = vals (finProdFinEquiv (r, c)) := by
  simp [RGBImage.setChannelFromFn]

/-- Writing back an image's own serialized channel leaves the image unchanged. -/
@[simp] theorem RGBImage.setChannelFromFn_serializeChannelFn {rows cols : ℕ}
    (img : RGBImage rows cols) (ch : Channel) :
    img.setChannelFromFn ch (img.serializeChannelFn ch) = img := by
  ext r c ch'
  by_cases h : ch' = ch
  · subst h
    simp [RGBImage.setChannelFromFn, RGBImage.serializeChannelFn]
  · simp [RGBImage.setChannelFromFn, h]

/-! ### ASCII Letter Key Space (`a-zA-Z`) -/

/-- Predicate asserting that a byte is an ASCII letter in `'A'..'Z'` (`65..90`) or
`'a'..'z'` (`97..122`), matching Appendix 1 and Appendix 6. -/
@[expose] def IsASCIILetter (b : Byte) : Prop :=
  (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122)

/-- Computable decidability of `IsASCIILetter`. -/
instance instDecidablePredIsASCIILetter : DecidablePred IsASCIILetter :=
  fun b ↦ inferInstanceAs (Decidable ((65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122)))

/-- Characterization of `IsASCIILetter`. -/
theorem isASCIILetter_iff (b : Byte) :
    IsASCIILetter b ↔ (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122) :=
  Iff.rfl

/-- A single-character ASCII letter key (`a-zA-Z`) used for Caesar encryption and graphical
character lookup (Appendix 1; Appendix 6). -/
@[ext]
structure ASCIIKey where
  /-- ASCII byte value of the key character. -/
  code : Byte
  /-- Proof that `code` lies in `'A'..'Z'` or `'a'..'z'`. -/
  isLetter : IsASCIILetter code
  deriving DecidableEq

/-- Every `ASCIIKey` has integer ASCII value at least `65`. -/
theorem ASCIIKey.code_ge_65 (k : ASCIIKey) : 65 ≤ k.code.val := by
  rcases k.isLetter with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- Every `ASCIIKey` has integer ASCII value at most `122`. -/
theorem ASCIIKey.code_le_122 (k : ASCIIKey) : k.code.val ≤ 122 := by
  rcases k.isLetter with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- Appendix 6 character-database index map sending `'A'..'Z'` to `0..25` and `'a'..'z'`
to `26..51` (`paper.md` lines 624–627). -/
def ASCIIKey.toFin52 (k : ASCIIKey) : Fin 52 :=
  if h : k.code.val ≤ 90 then
    ⟨k.code.val - 65, by
      have := k.code_ge_65
      omega⟩
  else
    ⟨26 + (k.code.val - 97), by
      rcases k.isLetter with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Inverse of `ASCIIKey.toFin52` mapping `0..25` to `'A'..'Z'` and `26..51` to `'a'..'z'`. -/
def ASCIIKey.ofFin52 (i : Fin 52) : ASCIIKey :=
  if h : i.val < 26 then
    { code := ⟨65 + i.val, by omega⟩
      isLetter := Or.inl ⟨by dsimp; omega, by dsimp; omega⟩ }
  else
    { code := ⟨97 + (i.val - 26), by omega⟩
      isLetter := Or.inr ⟨by dsimp; omega, by dsimp; omega⟩ }

/-- Bijection between `ASCIIKey` and `Fin 52` realizing the 52-glyph character database indexing
of Appendix 6 (`paper.md` lines 624–627). -/
def ASCIIKey.equivFin52 : ASCIIKey ≃ Fin 52 where
  toFun := ASCIIKey.toFin52
  invFun := ASCIIKey.ofFin52
  left_inv k := by
    ext
    rcases k.isLetter with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [ASCIIKey.toFin52, ASCIIKey.ofFin52, h2, dite_true]
      have hlt : k.code.val - 65 < 26 := by omega
      simp only [hlt, dite_true]
      omega
    · have hnot : ¬ k.code.val ≤ 90 := by omega
      simp only [ASCIIKey.toFin52, ASCIIKey.ofFin52, hnot, dite_false]
      have hnot2 : ¬ 26 + (k.code.val - 97) < 26 := by omega
      simp only [hnot2, dite_false]
      omega
  right_inv i := by
    ext
    by_cases h : i.val < 26
    · simp only [ASCIIKey.ofFin52, h, dite_true, ASCIIKey.toFin52]
      have hle : 65 + i.val ≤ 90 := by omega
      simp only [hle, dite_true]
      omega
    · simp only [ASCIIKey.ofFin52, h, dite_false, ASCIIKey.toFin52]
      have hnot : ¬ 97 + (i.val - 26) ≤ 90 := by omega
      simp only [hnot, dite_false]
      omega

/-- `ASCIIKey` is finite with cardinality `52`. -/
instance ASCIIKey.instFintype : Fintype ASCIIKey :=
  Fintype.ofEquiv (Fin 52) ASCIIKey.equivFin52.symm

/-- `ASCIIKey` is nonempty (e.g., `'A'`). -/
instance ASCIIKey.instNonempty : Nonempty ASCIIKey :=
  ⟨ASCIIKey.ofFin52 ⟨0, by decide⟩⟩

/-- There are exactly 52 valid single-letter ASCII keys (`a-zA-Z`). -/
@[simp] theorem card_asciiKey : Fintype.card ASCIIKey = 52 := by
  rw [Fintype.card_congr ASCIIKey.equivFin52, Fintype.card_fin]

/-! ### Caesar Shift Encryption and 3-Digit Decimal Encoding -/

/-- Additive Caesar shift encryption of a single byte by the ASCII code of `k`
(Section 2; Section 2.2 step 8; Appendix 1 and 7). -/
def caesarEncryptCode (k : ASCIIKey) (b : Byte) : ℕ :=
  b.val + k.code.val

/-- Additive Caesar shift decryption subtracting the ASCII code of `k`
(Section 2.2 step 8; Appendix 7 line 667). -/
def caesarDecryptCode (k : ASCIIKey) (c : ℕ) : ℕ :=
  c - k.code.val

/-- Formula for `caesarEncryptCode`. -/
theorem caesarEncryptCode_eq (k : ASCIIKey) (b : Byte) :
    caesarEncryptCode k b = b.val + k.code.val := by rfl

/-- Formula for `caesarDecryptCode`. -/
theorem caesarDecryptCode_eq (k : ASCIIKey) (c : ℕ) :
    caesarDecryptCode k c = c - k.code.val := by rfl

/-- Elementwise Caesar encryption of a byte message. -/
def caesarEncryptList (k : ASCIIKey) (msg : List Byte) : List ℕ :=
  msg.map (caesarEncryptCode k)

/-- Elementwise Caesar decryption of an integer ciphertext list. -/
def caesarDecryptList (k : ASCIIKey) (ct : List ℕ) : List ℕ :=
  ct.map (caesarDecryptCode k)

/-- `caesarEncryptList` expands as `List.map (caesarEncryptCode k)`. -/
theorem caesarEncryptList_eq (k : ASCIIKey) (msg : List Byte) :
    caesarEncryptList k msg = msg.map (caesarEncryptCode k) := by rfl

/-- `caesarDecryptList` expands as `List.map (caesarDecryptCode k)`. -/
theorem caesarDecryptList_eq (k : ASCIIKey) (ct : List ℕ) :
    caesarDecryptList k ct = ct.map (caesarDecryptCode k) := by rfl

/-- `caesarEncryptList` preserves message length. -/
@[simp] theorem length_caesarEncryptList (k : ASCIIKey) (msg : List Byte) :
    (caesarEncryptList k msg).length = msg.length :=
  List.length_map _

/-- `caesarDecryptList` preserves ciphertext length. -/
@[simp] theorem length_caesarDecryptList (k : ASCIIKey) (ct : List ℕ) :
    (caesarDecryptList k ct).length = ct.length :=
  List.length_map _

/-- A zero-padded 3-digit base-10 integer representation `(hundreds, tens, ones)` used to
serialize each encrypted ASCII code across 3 pixels (Section 2.1–2.2; Figure 3; Appendix 7). -/
@[ext]
structure Dec3 where
  /-- Most significant decimal digit (`0..9`). -/
  hundreds : Fin 10
  /-- Middle decimal digit (`0..9`). -/
  tens : Fin 10
  /-- Least significant decimal digit (`0..9`). -/
  ones : Fin 10
  deriving DecidableEq, Repr

/-- Natural number decoded from a 3-digit decimal triple: `100 * d₂ + 10 * d₁ + d₀`. -/
def Dec3.toNat (t : Dec3) : ℕ :=
  100 * t.hundreds.val + 10 * t.tens.val + t.ones.val

/-- Encode a natural number into its low 3 decimal digits `(n / 100 % 10, n / 10 % 10, n % 10)`. -/
def Dec3.ofNat (n : ℕ) : Dec3 where
  hundreds := ⟨(n / 100) % 10, Nat.mod_lt _ (by decide)⟩
  tens := ⟨(n / 10) % 10, Nat.mod_lt _ (by decide)⟩
  ones := ⟨n % 10, Nat.mod_lt _ (by decide)⟩

/-- Convert a `Dec3` triple to its 3-element decimal digit list `[hundreds, tens, ones]`. -/
def Dec3.toList (t : Dec3) : List (Fin 10) :=
  [t.hundreds, t.tens, t.ones]

/-- Formula for `Dec3.toNat`. -/
theorem Dec3.toNat_mk (d₂ d₁ d₀ : Fin 10) :
    (Dec3.mk d₂ d₁ d₀).toNat = 100 * d₂.val + 10 * d₁.val + d₀.val := by rfl

/-- Hundreds digit of `Dec3.ofNat n`. -/
@[simp] theorem Dec3.ofNat_hundreds (n : ℕ) : (Dec3.ofNat n).hundreds.val = (n / 100) % 10 := by
  rfl

/-- Tens digit of `Dec3.ofNat n`. -/
@[simp] theorem Dec3.ofNat_tens (n : ℕ) : (Dec3.ofNat n).tens.val = (n / 10) % 10 := by rfl

/-- Ones digit of `Dec3.ofNat n`. -/
@[simp] theorem Dec3.ofNat_ones (n : ℕ) : (Dec3.ofNat n).ones.val = n % 10 := by rfl

/-- `Dec3.toList` always has length `3`. -/
@[simp] theorem Dec3.length_toList (t : Dec3) : t.toList.length = 3 := by rfl

/-- `Dec3.toNat` is strictly below `1000`. -/
theorem Dec3.toNat_lt_1000 (t : Dec3) : t.toNat < 1000 := by
  have h2 := t.hundreds.isLt
  have h1 := t.tens.isLt
  have h0 := t.ones.isLt
  simp only [Dec3.toNat]
  omega

/-- Serialize a list of natural numbers by concatenating their 3-digit base-10 representations. -/
def encodeDec3List (xs : List ℕ) : List (Fin 10) :=
  xs.flatMap fun x ↦ (Dec3.ofNat x).toList

/-- `encodeDec3List` on the empty list is empty. -/
@[simp] theorem encodeDec3List_nil : encodeDec3List [] = [] := by rfl

/-- `encodeDec3List` on a cons prepends the 3 digits of the head. -/
@[simp] theorem encodeDec3List_cons (x : ℕ) (xs : List ℕ) :
    encodeDec3List (x :: xs) =
      (Dec3.ofNat x).hundreds :: (Dec3.ofNat x).tens :: (Dec3.ofNat x).ones ::
        encodeDec3List xs := by rfl

/-- Decode a stream of decimal digits in consecutive groups of 3 pixels into integers
(Section 2.2 steps 1–6; Appendix 7 `zip(*[iter(red1)]*3)`). -/
def decodeDec3List : List (Fin 10) → List ℕ
  | d₂ :: d₁ :: d₀ :: rest => (Dec3.mk d₂ d₁ d₀).toNat :: decodeDec3List rest
  | _ => []

/-- `decodeDec3List` on the empty list is empty. -/
@[simp] theorem decodeDec3List_nil : decodeDec3List [] = [] := by rfl

/-- `decodeDec3List` on a triple head decodes the first 3 digits and recurses. -/
@[simp] theorem decodeDec3List_cons_triple (d₂ d₁ d₀ : Fin 10) (rest : List (Fin 10)) :
    decodeDec3List (d₂ :: d₁ :: d₀ :: rest) =
      (Dec3.mk d₂ d₁ d₀).toNat :: decodeDec3List rest := by rfl

/-- Full Layer-1 message preprocessing: Caesar shift followed by 3-digit decimal serialization. -/
def encodeSecretDigits (k : ASCIIKey) (msg : List Byte) : List (Fin 10) :=
  encodeDec3List (caesarEncryptList k msg)

/-- Expansion of `encodeSecretDigits`. -/
theorem encodeSecretDigits_eq (k : ASCIIKey) (msg : List Byte) :
    encodeSecretDigits k msg = encodeDec3List (caesarEncryptList k msg) := by rfl

/-- `encodeSecretDigits` produces `3 * msg.length` decimal digits. -/
@[simp] theorem length_encodeSecretDigits (k : ASCIIKey) (msg : List Byte) :
    (encodeSecretDigits k msg).length = 3 * msg.length := by
  simp only [encodeSecretDigits, encodeDec3List, List.length_flatMap, Dec3.length_toList,
    List.map_const', List.sum_replicate, smul_eq_mul, length_caesarEncryptList]
  omega

/-! ### Decimal Last-Digit Embedding and Extraction -/

/-- Unified natural-number decimal last-digit replacement `10 * (p / 10) + d`
(Section 2; Section 2.1 step 10; Appendix 4). -/
def embedDigitNat (p : ℕ) (d : Fin 10) : ℕ :=
  10 * (p / 10) + d.val

/-- Formula for `embedDigitNat`. -/
theorem embedDigitNat_eq (p : ℕ) (d : Fin 10) :
    embedDigitNat p d = 10 * (p / 10) + d.val := by rfl

/-- Literal 3-branch pixel replacement from Section 2.1 step 10 (`length == 1`, `length == 2`,
`length == 3`; `paper.md` lines 76–90). -/
def embedDigitThreeBranch (p : ℕ) (d : Fin 10) : ℕ :=
  if p < 10 then
    d.val
  else if p < 100 then
    (p / 10) * 10 + d.val
  else
    (p / 10) * 10 + d.val

/-- Formula for `embedDigitThreeBranch`. -/
theorem embedDigitThreeBranch_eq (p : ℕ) (d : Fin 10) :
    embedDigitThreeBranch p d =
      if p < 10 then d.val else if p < 100 then (p / 10) * 10 + d.val
      else (p / 10) * 10 + d.val := by rfl

/-- Literal 2-branch pixel replacement from Appendix 4 (`len(str(p)) >= 2` vs `< 2`;
`paper.md` lines 574–579). -/
def embedDigitApp4 (p : ℕ) (d : Fin 10) : ℕ :=
  if 10 ≤ p then
    10 * (p / 10) + d.val
  else
    d.val

/-- Formula for `embedDigitApp4`. -/
theorem embedDigitApp4_eq (p : ℕ) (d : Fin 10) :
    embedDigitApp4 p d = if 10 ≤ p then 10 * (p / 10) + d.val else d.val := by rfl

/-- Sharp no-overflow condition ensuring that replacing the decimal last digit of 8-bit pixel `p`
with `d` stays inside `{0, …, 255}`. -/
@[expose] def NoDigitOverflow (p : Byte) (d : Fin 10) : Prop :=
  p.val < 250 ∨ d.val ≤ 5

/-- Computable decidability of `NoDigitOverflow`. -/
instance instDecidableNoDigitOverflow (p : Byte) (d : Fin 10) :
    Decidable (NoDigitOverflow p d) :=
  inferInstanceAs (Decidable (p.val < 250 ∨ d.val ≤ 5))

/-- Characterization of `NoDigitOverflow`. -/
theorem noDigitOverflow_iff (p : Byte) (d : Fin 10) :
    NoDigitOverflow p d ↔ p.val < 250 ∨ d.val ≤ 5 :=
  Iff.rfl

/-- Safe 8-bit decimal last-digit embedding when `NoDigitOverflow p d` holds. -/
def embedDigitByte (p : Byte) (d : Fin 10) (h : NoDigitOverflow p d) : Byte :=
  ⟨embedDigitNat p.val d, by
    have hp := p.isLt
    have hd := d.isLt
    simp only [embedDigitNat]
    rcases h with hlt | hle <;> omega⟩

/-- Value of `embedDigitByte` as a natural number equals `embedDigitNat p.val d`. -/
@[simp] theorem val_embedDigitByte (p : Byte) (d : Fin 10) (h : NoDigitOverflow p d) :
    (embedDigitByte p d h).val = embedDigitNat p.val d := by rfl

/-- 8-bit modular wrap-around (`uint8`, mod 256) semantics for decimal last-digit replacement. -/
def embedDigitWrap (p : Byte) (d : Fin 10) : Byte :=
  ⟨embedDigitNat p.val d % 256, Nat.mod_lt _ (by decide)⟩

/-- Value of `embedDigitWrap` as a natural number. -/
@[simp] theorem val_embedDigitWrap (p : Byte) (d : Fin 10) :
    (embedDigitWrap p d).val = embedDigitNat p.val d % 256 := by rfl

/-- 8-bit saturating (`min 255`) semantics for decimal last-digit replacement. -/
def embedDigitSat (p : Byte) (d : Fin 10) : Byte :=
  ⟨min 255 (embedDigitNat p.val d), by omega⟩

/-- Value of `embedDigitSat` as a natural number. -/
@[simp] theorem val_embedDigitSat (p : Byte) (d : Fin 10) :
    (embedDigitSat p d).val = min 255 (embedDigitNat p.val d) := by rfl

/-- Extract the decimal last digit `p % 10` (Section 2.2 step 4; Appendix 7 line 667). -/
def extractDigit (p : ℕ) : Fin 10 :=
  ⟨p % 10, Nat.mod_lt _ (by decide)⟩

/-- Value of `extractDigit p` as a natural number. -/
@[simp] theorem val_extractDigit (p : ℕ) : (extractDigit p).val = p % 10 := by rfl

/-- Pointwise 8-bit no-overflow condition for embedding `digits` into a serialized channel `ch`. -/
@[expose] def ChannelNoOverflow {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10)) : Prop :=
  ∀ (i : Fin N) (hi : i.val < digits.length), NoDigitOverflow (ch i) digits[i.val]

/-- Characterization of `ChannelNoOverflow`. -/
theorem channelNoOverflow_iff {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10)) :
    ChannelNoOverflow ch digits ↔
      ∀ (i : Fin N) (hi : i.val < digits.length), NoDigitOverflow (ch i) digits[i.val] :=
  Iff.rfl

/-- Embed a digit list into a serialized channel over `ℕ`, leaving indices `≥ digits.length`
unchanged (Appendix 4 lines 573–582). -/
def embedChannelNat {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10)) : Fin N → ℕ :=
  fun i ↦
    if hi : i.val < digits.length then
      embedDigitNat (ch i).val digits[i.val]
    else
      (ch i).val

/-- Embed a digit list into a serialized channel using 8-bit modular wrap-around. -/
def embedChannelWrap {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10)) : Fin N → Byte :=
  fun i ↦
    if hi : i.val < digits.length then
      embedDigitWrap (ch i) digits[i.val]
    else
      ch i

/-- Safe 8-bit channel embedding when `ChannelNoOverflow ch digits` holds. -/
def embedChannelSafe {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10))
    (h : ChannelNoOverflow ch digits) : Fin N → Byte :=
  fun i ↦
    if hi : i.val < digits.length then
      embedDigitByte (ch i) digits[i.val] (h i hi)
    else
      ch i

/-- Evaluation of `embedChannelSafe` at an embedded index `i < digits.length`. -/
theorem embedChannelSafe_apply_of_lt {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10))
    (h : ChannelNoOverflow ch digits) (i : Fin N) (hi : i.val < digits.length) :
    embedChannelSafe ch digits h i = embedDigitByte (ch i) digits[i.val] (h i hi) := by
  simp [embedChannelSafe, hi]

/-- Evaluation of `embedChannelSafe` at an untouched suffix index `digits.length ≤ i`. -/
theorem embedChannelSafe_apply_of_ge {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10))
    (h : ChannelNoOverflow ch digits) (i : Fin N) (hi : digits.length ≤ i.val) :
    embedChannelSafe ch digits h i = ch i := by
  have hnot : ¬ i.val < digits.length := by omega
  simp [embedChannelSafe, hnot]

/-- Evaluation of `embedChannelNat` at an embedded index `i < digits.length`. -/
theorem embedChannelNat_apply_of_lt {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10))
    (i : Fin N) (hi : i.val < digits.length) :
    embedChannelNat ch digits i = embedDigitNat (ch i).val digits[i.val] := by
  simp [embedChannelNat, hi]

/-- Evaluation of `embedChannelNat` at an untouched suffix index `digits.length ≤ i`. -/
theorem embedChannelNat_apply_of_ge {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10))
    (i : Fin N) (hi : digits.length ≤ i.val) :
    embedChannelNat ch digits i = (ch i).val := by
  have hnot : ¬ i.val < digits.length := by omega
  simp [embedChannelNat, hnot]

/-- Evaluation of `embedChannelWrap` at an embedded index `i < digits.length`. -/
theorem embedChannelWrap_apply_of_lt {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10))
    (i : Fin N) (hi : i.val < digits.length) :
    embedChannelWrap ch digits i = embedDigitWrap (ch i) digits[i.val] := by
  simp [embedChannelWrap, hi]

/-- Evaluation of `embedChannelWrap` at an untouched suffix index `digits.length ≤ i`. -/
theorem embedChannelWrap_apply_of_ge {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10))
    (i : Fin N) (hi : digits.length ≤ i.val) :
    embedChannelWrap ch digits i = ch i := by
  have hnot : ¬ i.val < digits.length := by omega
  simp [embedChannelWrap, hnot]

/-- Extract the decimal last digits of the first `count` pixels of a serialized channel
(Section 2.2 steps 1–5; Appendix 7). -/
def extractChannelDigits {N : ℕ} (ch : Fin N → Byte) (count : ℕ) : List (Fin 10) :=
  ((List.ofFn ch).take count).map (fun b ↦ extractDigit b.val)

/-- Formula for `extractChannelDigits`. -/
theorem extractChannelDigits_eq {N : ℕ} (ch : Fin N → Byte) (count : ℕ) :
    extractChannelDigits ch count =
      ((List.ofFn ch).take count).map (fun b ↦ extractDigit b.val) := by rfl

/-- Length of `extractChannelDigits` equals `min count N`. -/
@[simp] theorem length_extractChannelDigits {N : ℕ} (ch : Fin N → Byte) (count : ℕ) :
    (extractChannelDigits ch count).length = min count N := by
  simp [extractChannelDigits]

/-- Extract `msgLen` decrypted integer character codes from a serialized stego channel using
key `k` (Section 2.2 steps 1–8; Appendix 7). -/
def extractChannelMessage {N : ℕ} (ch : Fin N → Byte) (msgLen : ℕ) (k : ASCIIKey) : List ℕ :=
  caesarDecryptList k (decodeDec3List (extractChannelDigits ch (3 * msgLen)))

/-- Formula for `extractChannelMessage`. -/
theorem extractChannelMessage_eq {N : ℕ} (ch : Fin N → Byte) (msgLen : ℕ) (k : ASCIIKey) :
    extractChannelMessage ch msgLen k =
      caesarDecryptList k (decodeDec3List (extractChannelDigits ch (3 * msgLen))) := by rfl

/-- Maximum number of ASCII characters embeddable in one `rows × cols` channel under the
3-pixels-per-character decimal scheme (Section 2.2; Section 3.3). -/
def singleChannelCharCapacity (rows cols : ℕ) : ℕ :=
  (rows * cols) / 3

/-- Maximum secret payload in bits (8 bits per byte/character) embeddable in one `rows × cols`
channel under the 3-pixels-per-character decimal scheme. -/
def singleChannelBitCapacity (rows cols : ℕ) : ℕ :=
  8 * singleChannelCharCapacity rows cols

/-- Formula for `singleChannelCharCapacity`. -/
theorem singleChannelCharCapacity_eq (rows cols : ℕ) :
    singleChannelCharCapacity rows cols = (rows * cols) / 3 := by rfl

/-- Formula for `singleChannelBitCapacity`. -/
theorem singleChannelBitCapacity_eq (rows cols : ℕ) :
    singleChannelBitCapacity rows cols = 8 * ((rows * cols) / 3) := by rfl

/-! ### Empirical Statistics and Minimum-SD Channel Selection -/

/-- Empirical mean of a real-valued vector of length `n`. -/
noncomputable def empiricalMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Empirical (population) variance of a real-valued vector of length `n`. -/
noncomputable def empiricalVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - empiricalMean x) ^ 2) / (n : ℝ)

/-- Empirical (population) standard deviation of a real-valued vector of length `n`
(Section 2; Section 2.1 step 9; Appendix 5). -/
noncomputable def empiricalStdDev {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (empiricalVariance x)

/-- Empirical (population) covariance of two real-valued vectors of length `n`. -/
noncomputable def empiricalCovariance {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - empiricalMean x) * (y i - empiricalMean y)) / (n : ℝ)

/-- Formula for `empiricalMean`. -/
theorem empiricalMean_eq {n : ℕ} (x : Fin n → ℝ) :
    empiricalMean x = (∑ i : Fin n, x i) / (n : ℝ) := by rfl

/-- Formula for `empiricalVariance`. -/
theorem empiricalVariance_eq {n : ℕ} (x : Fin n → ℝ) :
    empiricalVariance x = (∑ i : Fin n, (x i - empiricalMean x) ^ 2) / (n : ℝ) := by rfl

/-- Formula for `empiricalStdDev`. -/
theorem empiricalStdDev_eq {n : ℕ} (x : Fin n → ℝ) :
    empiricalStdDev x = Real.sqrt (empiricalVariance x) := by rfl

/-- Formula for `empiricalCovariance`. -/
theorem empiricalCovariance_eq {n : ℕ} (x y : Fin n → ℝ) :
    empiricalCovariance x y =
      (∑ i : Fin n, (x i - empiricalMean x) * (y i - empiricalMean y)) / (n : ℝ) := by rfl

/-- Channel-wise residual vector `cover - embedded` matching Appendix 5
(`np.subtract(blue, temp_blue)`, `paper.md` lines 613–615). -/
noncomputable def channelResidual {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) : Fin (rows * cols) → ℝ :=
  fun i ↦
    ((img.serializeChannelFn ch i).val : ℝ) -
      (embedChannelNat (img.serializeChannelFn ch) digits i : ℝ)

/-- Evaluation of `channelResidual` at index `i`. -/
theorem channelResidual_apply {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) (i : Fin (rows * cols)) :
    channelResidual img digits ch i =
      ((img.serializeChannelFn ch i).val : ℝ) -
        (embedChannelNat (img.serializeChannelFn ch) digits i : ℝ) := by rfl

/-- Standard deviation of the embedding residual on channel `ch` (Section 2; Appendix 5). -/
noncomputable def channelResidualStdDev {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) : ℝ :=
  empiricalStdDev (channelResidual img digits ch)

/-- Evaluation of `channelResidualStdDev`. -/
theorem channelResidualStdDev_eq {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) :
    channelResidualStdDev img digits ch = empiricalStdDev (channelResidual img digits ch) := by
  rfl

/-- Channel selector choosing the channel minimizing `channelResidualStdDev`
(Section 2 line 58; Section 2.1 step 9; Appendix 5), with deterministic tie-breaking
`blue ≤ green ≤ red`. -/
noncomputable def selectChannel {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) : Channel :=
  let sb := channelResidualStdDev img digits .blue
  let sg := channelResidualStdDev img digits .green
  let sr := channelResidualStdDev img digits .red
  if sb ≤ sg ∧ sb ≤ sr then
    .blue
  else if sg ≤ sr then
    .green
  else
    .red

/-- Formula characterizing `selectChannel`. -/
theorem selectChannel_eq {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) :
    selectChannel img digits =
      if channelResidualStdDev img digits .blue ≤ channelResidualStdDev img digits .green ∧
         channelResidualStdDev img digits .blue ≤ channelResidualStdDev img digits .red then
        .blue
      else if channelResidualStdDev img digits .green ≤ channelResidualStdDev img digits .red then
        .green
      else
        .red := by rfl

/-! ### Layer-2 Graphical Key Overlay and Noisy-Region Diversity -/

/-- Add an unsigned offset `offset` modulo 256 to an 8-bit pixel intensity (Appendix 6 `+= 30`). -/
def addOffsetWrap (p : Byte) (offset : ℕ) : Byte :=
  ⟨(p.val + offset) % 256, Nat.mod_lt _ (by decide)⟩

/-- Value of `addOffsetWrap p offset`. -/
@[simp] theorem val_addOffsetWrap (p : Byte) (offset : ℕ) :
    (addOffsetWrap p offset).val = (p.val + offset) % 256 := by rfl

/-- Single-channel graphical key overlay modifying pixels selected by `mask` on a single channel
`overlayCh` with offset `offset` (Section 2 line 60; Section 3.3 line 166). -/
def overlayMaskSingle {rows cols : ℕ} (img : RGBImage rows cols) (overlayCh : Channel)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) : RGBImage rows cols where
  pixel r c ch :=
    if ch = overlayCh ∧ mask r c then addOffsetWrap (img.pixel r c ch) offset
    else img.pixel r c ch

/-- Dual-complement-channel graphical key overlay modifying all pixels selected by `mask` on both
channels `ch ≠ selectedCh` (Appendix 6 lines 632–640). -/
def overlayMaskDual {rows cols : ℕ} (img : RGBImage rows cols) (selectedCh : Channel)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) : RGBImage rows cols where
  pixel r c ch :=
    if ch ≠ selectedCh ∧ mask r c then addOffsetWrap (img.pixel r c ch) offset
    else img.pixel r c ch

/-- Pixel lookup on `overlayMaskSingle` for any channel distinct from `overlayCh`. -/
theorem overlayMaskSingle_pixel_ne {rows cols : ℕ} (img : RGBImage rows cols)
    {overlayCh ch : Channel} (hne : ch ≠ overlayCh)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) (r : Fin rows) (c : Fin cols) :
    (overlayMaskSingle img overlayCh mask offset).pixel r c ch = img.pixel r c ch := by
  simp [overlayMaskSingle, hne]

/-- Pixel lookup on `overlayMaskSingle` on the overlay channel `overlayCh`. -/
theorem overlayMaskSingle_pixel_self {rows cols : ℕ} (img : RGBImage rows cols)
    (overlayCh : Channel) (mask : Fin rows → Fin cols → Bool) (offset : ℕ)
    (r : Fin rows) (c : Fin cols) :
    (overlayMaskSingle img overlayCh mask offset).pixel r c overlayCh =
      if mask r c then addOffsetWrap (img.pixel r c overlayCh) offset
      else img.pixel r c overlayCh := by
  simp [overlayMaskSingle]

/-- Pixel lookup on `overlayMaskDual` for the protected secret channel `selectedCh`. -/
@[simp] theorem overlayMaskDual_pixel_selected {rows cols : ℕ} (img : RGBImage rows cols)
    (selectedCh : Channel) (mask : Fin rows → Fin cols → Bool) (offset : ℕ)
    (r : Fin rows) (c : Fin cols) :
    (overlayMaskDual img selectedCh mask offset).pixel r c selectedCh =
      img.pixel r c selectedCh := by
  simp [overlayMaskDual]

/-- Pixel lookup on `overlayMaskDual` on any channel `ch ≠ selectedCh`. -/
theorem overlayMaskDual_pixel_ne {rows cols : ℕ} (img : RGBImage rows cols)
    {selectedCh ch : Channel} (hne : ch ≠ selectedCh)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) (r : Fin rows) (c : Fin cols) :
    (overlayMaskDual img selectedCh mask offset).pixel r c ch =
      if mask r c then addOffsetWrap (img.pixel r c ch) offset
      else img.pixel r c ch := by
  simp [overlayMaskDual, hne]

/-- Number of distinct RGB pixel colors present in a block of coordinates `block`
(Section 2 line 60: "The noisy region is chosen depending upon the number of different colors
under a small block"). -/
def blockColorCount {rows cols : ℕ} (img : RGBImage rows cols)
    (block : Finset (Fin rows × Fin cols)) : ℕ :=
  (block.image (fun p ↦ img.pixel p.1 p.2)).card

/-- Formula for `blockColorCount`. -/
theorem blockColorCount_eq {rows cols : ℕ} (img : RGBImage rows cols)
    (block : Finset (Fin rows × Fin cols)) :
    blockColorCount img block = (block.image (fun p ↦ img.pixel p.1 p.2)).card := by rfl

/-- Appendix 6 horizontal placement start coordinate of the `k`-th glyph when `diff` is
incremented *before* drawing character `k` (`paper.md` lines 630–633). -/
def app6GlyphStart (widths : List ℕ) (k : ℕ) : ℕ :=
  40 + (widths.take (k + 1)).sum

/-- Formula for `app6GlyphStart`. -/
theorem app6GlyphStart_eq (widths : List ℕ) (k : ℕ) :
    app6GlyphStart widths k = 40 + (widths.take (k + 1)).sum := by rfl

/-- Repaired horizontal placement start coordinate when `diff` is incremented *after* drawing
each glyph with a 1-pixel inter-character gap. -/
def repairedGlyphStart (widths : List ℕ) (k : ℕ) : ℕ :=
  40 + (widths.take k).sum + k

/-- Formula for `repairedGlyphStart`. -/
theorem repairedGlyphStart_eq (widths : List ℕ) (k : ℕ) :
    repairedGlyphStart widths k = 40 + (widths.take k).sum + k := by rfl

/-! ### Image Quality Metrics (`MSE`, `PSNR`, `SSIM`) and Dataset Filtering -/

/-- Mean Squared Error (`MSE`) between two `rows × cols` 3-channel 8-bit RGB images
(Section 3; Appendix 8). -/
noncomputable def imageMSE {rows cols : ℕ} (img₁ img₂ : RGBImage rows cols) : ℝ :=
  (∑ r : Fin rows, ∑ c : Fin cols, ∑ ch : Channel,
    (((img₁.pixel r c ch).val : ℝ) - ((img₂.pixel r c ch).val : ℝ)) ^ 2) /
    (3 * (rows : ℝ) * (cols : ℝ))

/-- Formula for `imageMSE`. -/
theorem imageMSE_eq {rows cols : ℕ} (img₁ img₂ : RGBImage rows cols) :
    imageMSE img₁ img₂ =
      (∑ r : Fin rows, ∑ c : Fin cols, ∑ ch : Channel,
        (((img₁.pixel r c ch).val : ℝ) - ((img₂.pixel r c ch).val : ℝ)) ^ 2) /
        (3 * (rows : ℝ) * (cols : ℝ)) := by rfl

/-- Peak Signal-to-Noise Ratio (`PSNR`, in dB) for 8-bit images (`MAX_I = 255`) as a function of
mean squared error `m` (Section 3; Figure 6; Appendix 8). -/
noncomputable def psnrOfMSE (m : ℝ) : ℝ :=
  10 * Real.logb 10 ((255 : ℝ) ^ 2 / m)

/-- Formula for `psnrOfMSE`. -/
theorem psnrOfMSE_eq (m : ℝ) :
    psnrOfMSE m = 10 * Real.logb 10 ((255 : ℝ) ^ 2 / m) := by rfl

/-- Peak Signal-to-Noise Ratio (`PSNR`, in dB) between two 8-bit RGB images. -/
noncomputable def imagePSNR {rows cols : ℕ} (img₁ img₂ : RGBImage rows cols) : ℝ :=
  psnrOfMSE (imageMSE img₁ img₂)

/-- Formula for `imagePSNR`. -/
theorem imagePSNR_eq {rows cols : ℕ} (img₁ img₂ : RGBImage rows cols) :
    imagePSNR img₁ img₂ = psnrOfMSE (imageMSE img₁ img₂) := by rfl

/-- Structural Similarity Index (`SSIM`) algebraic formula in terms of means, variances,
covariance, and positive stabilization constants `C₁, C₂ > 0` (Section 3; Section 4.2; App. 9). -/
noncomputable def ssimFormula (μx μy σxSq σySq σxy C₁ C₂ : ℝ) : ℝ :=
  ((2 * μx * μy + C₁) * (2 * σxy + C₂)) /
    ((μx ^ 2 + μy ^ 2 + C₁) * (σxSq + σySq + C₂))

/-- Formula for `ssimFormula`. -/
theorem ssimFormula_eq (μx μy σxSq σySq σxy C₁ C₂ : ℝ) :
    ssimFormula μx μy σxSq σySq σxy C₁ C₂ =
      ((2 * μx * μy + C₁) * (2 * σxy + C₂)) /
        ((μx ^ 2 + μy ^ 2 + C₁) * (σxSq + σySq + C₂)) := by rfl

/-- Empirical SSIM between two real-valued image patches `x, y : Fin n → ℝ` with stabilization
constants `C₁, C₂`. -/
noncomputable def sampleSSIM {n : ℕ} (x y : Fin n → ℝ) (C₁ C₂ : ℝ) : ℝ :=
  ssimFormula (empiricalMean x) (empiricalMean y)
    (empiricalVariance x) (empiricalVariance y) (empiricalCovariance x y) C₁ C₂

/-- Formula for `sampleSSIM`. -/
theorem sampleSSIM_eq {n : ℕ} (x y : Fin n → ℝ) (C₁ C₂ : ℝ) :
    sampleSSIM x y C₁ C₂ =
      ssimFormula (empiricalMean x) (empiricalMean y)
        (empiricalVariance x) (empiricalVariance y) (empiricalCovariance x y) C₁ C₂ := by rfl

/-- Subset of a dataset `D` passing the SSIM quality threshold `τ ≤ score x`
(Section 4.2 "Good Case", `τ = 9 / 10`). -/
noncomputable def ssimGoodSubset {α : Type*} (D : Finset α) (score : α → ℝ) (τ : ℝ) :
    Finset α := by
  classical
  exact D.filter (fun x ↦ τ ≤ score x)

/-- Subset of a dataset `D` failing the SSIM quality threshold `score x < τ`
(Section 4.2 destroyed images). -/
noncomputable def ssimBelowSubset {α : Type*} (D : Finset α) (score : α → ℝ) (τ : ℝ) :
    Finset α := by
  classical
  exact D.filter (fun x ↦ score x < τ)

/-- Membership characterization for `ssimGoodSubset`. -/
theorem mem_ssimGoodSubset {α : Type*} {D : Finset α} {score : α → ℝ} {τ : ℝ} {x : α} :
    x ∈ ssimGoodSubset D score τ ↔ x ∈ D ∧ τ ≤ score x := by
  classical
  simp [ssimGoodSubset]

/-- Membership characterization for `ssimBelowSubset`. -/
theorem mem_ssimBelowSubset {α : Type*} {D : Finset α} {score : α → ℝ} {τ : ℝ} {x : α} :
    x ∈ ssimBelowSubset D score τ ↔ x ∈ D ∧ score x < τ := by
  classical
  simp [ssimBelowSubset]

end Papers.arxiv_2211_08680

end
