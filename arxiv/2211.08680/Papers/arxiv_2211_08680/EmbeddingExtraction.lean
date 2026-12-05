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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2211_08680.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum

/-!
# Layer-1 Decimal LSB Embedding, Caesar Encoding, Extraction, and Capacity

This module formalizes the Layer-1 message preprocessing, decimal last-digit pixel replacement,
channel-level extraction round-trip, single-channel capacity analysis, and edge-case counterexamples
for `arXiv:2211.08680` (Sections 2, 2.1, 2.2, 3.3, and Appendices 1–4, 7).

## Main results

* `embedDigitThreeBranch_eq_embedDigitNat`, `embedDigitApp4_eq_embedDigitNat`: all three
  formulations of pixel last-digit replacement in Section 2.1 and Appendix 4 agree identically.
* `embedDigitNat_lt_256_iff`: sharp characterization of 8-bit overflow (`p < 250 ∨ d ≤ 5`).
* `embedDigitWrap_corrupts_digit_of_overflow`, `embedDigitSat_corrupts_digit_of_overflow`:
  exact failure of both 8-bit wrap and saturation when `p ≥ 250` and `d ≥ 6`.
* `embedDigitNat_abs_diff_lt_two_pow_four` and `binary_bit_change_exceeds_four_bits`: arithmetic
  perturbation is at most `9 < 2^4`, whereas binary Hamming distance can reach `8 > 4` bits
  (witnessed at `128 ↦ 127` on `Cslib.Crypto.byteBitsBE`).
* `extractChannelMessage_embedChannelSafe`: exact Layer-1 message recovery whenever `3 * |msg| ≤ N`
  and `ChannelNoOverflow` holds.
* `table1_payloads_within_algo_capacity` and `table1_reported_capacity_exceeds_single_channel_algo`:
  exact capacity calculations for Table 1 (`256×256` and `512×512`).
-/

public section

namespace Papers.arxiv_2211_08680

open Cslib.Crypto

/-! ### Equivalence and Algebraic Properties of Decimal Last-Digit Replacement -/

/-- Section 2.1 step 10's 3-branch string-length formula coincides identically with
`embedDigitNat p d = 10 * (p / 10) + d`. -/
theorem embedDigitThreeBranch_eq_embedDigitNat (p : ℕ) (d : Fin 10) :
    embedDigitThreeBranch p d = embedDigitNat p d := by
  rw [embedDigitThreeBranch_eq, embedDigitNat_eq]
  split_ifs <;> omega

/-- Appendix 4's 2-branch `len(str(p)) >= 2` formula coincides identically with
`embedDigitNat p d = 10 * (p / 10) + d`. -/
theorem embedDigitApp4_eq_embedDigitNat (p : ℕ) (d : Fin 10) :
    embedDigitApp4 p d = embedDigitNat p d := by
  rw [embedDigitApp4_eq, embedDigitNat_eq]
  split_ifs <;> omega

/-- Replacing the last decimal digit of `p` with `d` yields last decimal digit `d`. -/
theorem embedDigitNat_mod_ten (p : ℕ) (d : Fin 10) :
    embedDigitNat p d % 10 = d.val := by
  rw [embedDigitNat_eq]
  have hd := d.isLt
  omega

/-- Extracting the decimal last digit after `embedDigitNat` recovers `d` exactly. -/
@[simp] theorem extractDigit_embedDigitNat (p : ℕ) (d : Fin 10) :
    extractDigit (embedDigitNat p d) = d := by
  ext
  simp [embedDigitNat_mod_ten]

/-- Replacing the last decimal digit preserves the quotient `p / 10`. -/
theorem embedDigitNat_div_ten (p : ℕ) (d : Fin 10) :
    embedDigitNat p d / 10 = p / 10 := by
  rw [embedDigitNat_eq]
  have hd := d.isLt
  omega

/-- Embedding twice overwrites the first digit cleanly. -/
theorem embedDigitNat_idem (p : ℕ) (d₁ d₂ : Fin 10) :
    embedDigitNat (embedDigitNat p d₁) d₂ = embedDigitNat p d₂ := by
  rw [embedDigitNat_eq, embedDigitNat_div_ten, ← embedDigitNat_eq]

/-- Re-embedding a pixel's own last decimal digit leaves the pixel unchanged. -/
theorem embedDigitNat_self (p : ℕ) :
    embedDigitNat p (extractDigit p) = p := by
  rw [embedDigitNat_eq, val_extractDigit]
  omega

/-- Replacing the decimal last digit changes a pixel's numeric value by at most `9`. -/
theorem embedDigitNat_abs_diff_le_nine (p : ℕ) (d : Fin 10) :
    |(embedDigitNat p d : ℤ) - (p : ℤ)| ≤ 9 := by
  rw [embedDigitNat_eq]
  have hd := d.isLt
  rw [abs_le]
  constructor <;> omega

/-- Arithmetic reading of Section 2 (`paper.md` line 50): the numeric magnitude of pixel change is
strictly below `2 ^ 4 = 16` (at most `9`). -/
theorem embedDigitNat_abs_diff_lt_two_pow_four (p : ℕ) (d : Fin 10) :
    |(embedDigitNat p d : ℤ) - (p : ℤ)| < 2 ^ 4 := by
  have h := embedDigitNat_abs_diff_le_nine p d
  omega

/-! ### Sharp 8-Bit Overflow Characterization and Counterexamples -/

/-- Replacing the decimal last digit of an 8-bit pixel `p` with `d` stays below `256` if and only
if `NoDigitOverflow p d` (`p.val < 250 ∨ d.val ≤ 5`). -/
theorem embedDigitNat_lt_256_iff (p : Byte) (d : Fin 10) :
    embedDigitNat p.val d < 256 ↔ NoDigitOverflow p d := by
  rw [embedDigitNat_eq, noDigitOverflow_iff]
  have hp := p.isLt
  have hd := d.isLt
  omega

/-- Any pixel intensity `≤ 249` safely accepts every decimal digit `0..9` without 8-bit overflow. -/
theorem noDigitOverflow_of_val_le_249 {p : Byte} (hp : p.val ≤ 249) (d : Fin 10) :
    NoDigitOverflow p d :=
  Or.inl (by omega)

/-- Extracting the decimal last digit from `embedDigitByte` recovers `d` exactly. -/
theorem extractDigit_embedDigitByte (p : Byte) (d : Fin 10) (h : NoDigitOverflow p d) :
    extractDigit (embedDigitByte p d h).val = d := by
  simp [val_embedDigitByte]

/-- Whenever `NoDigitOverflow p d` holds, 8-bit wrap-around coincides with safe exact embedding. -/
theorem embedDigitWrap_eq_embedDigitByte_of_noOverflow (p : Byte) (d : Fin 10)
    (h : NoDigitOverflow p d) :
    embedDigitWrap p d = embedDigitByte p d h := by
  ext
  simp only [val_embedDigitWrap, val_embedDigitByte]
  exact Nat.mod_eq_of_lt ((embedDigitNat_lt_256_iff p d).mpr h)

/-- Formalization Note 1 (overflow regime): for any `p ∈ {250, …, 255}` and `d ∈ {6, 7, 8, 9}`,
decimal last-digit replacement overflows the 8-bit unsigned range `{0, …, 255}`. -/
theorem embedDigitNat_ge_256_of_overflow {p : Byte} {d : Fin 10}
    (hp : 250 ≤ p.val) (hd : 6 ≤ d.val) :
    256 ≤ embedDigitNat p.val d := by
  rw [embedDigitNat_eq]
  omega

/-- Formalization Note 1 (uint8 wrap corruption): in the overflow regime `p ≥ 250, d ≥ 6`,
8-bit modular wrap maps the pixel to `d - 6 ∈ {0, 1, 2, 3}`, corrupting the extracted digit and
causing an intensity drop of at least `247`. -/
theorem embedDigitWrap_corrupts_digit_of_overflow {p : Byte} {d : Fin 10}
    (hp : 250 ≤ p.val) (hd : 6 ≤ d.val) :
    (embedDigitWrap p d).val = d.val - 6 ∧
      extractDigit (embedDigitWrap p d).val ≠ d ∧
      247 ≤ (p.val : ℤ) - ((embedDigitWrap p d).val : ℤ) := by
  have hp_lt := p.isLt
  have hd_lt := d.isLt
  have hval : (embedDigitWrap p d).val = d.val - 6 := by
    rw [val_embedDigitWrap, embedDigitNat_eq]
    omega
  refine ⟨hval, ?_, ?_⟩
  · intro heq
    have hv := congrArg Fin.val heq
    rw [val_extractDigit, hval] at hv
    omega
  · omega

/-- Formalization Note 1 (uint8 saturation corruption): in the overflow regime `p ≥ 250, d ≥ 6`,
8-bit saturation clamps the pixel to `255`, whose last digit `5` disagrees with `d`. -/
theorem embedDigitSat_corrupts_digit_of_overflow {p : Byte} {d : Fin 10}
    (hp : 250 ≤ p.val) (hd : 6 ≤ d.val) :
    (embedDigitSat p d).val = 255 ∧ extractDigit (embedDigitSat p d).val ≠ d := by
  have hge := embedDigitNat_ge_256_of_overflow hp hd
  have hval : (embedDigitSat p d).val = 255 := by
    rw [val_embedDigitSat]
    omega
  refine ⟨hval, ?_⟩
  intro heq
  have hv := congrArg Fin.val heq
  rw [val_extractDigit, hval] at hv
  omega

/-- Concrete counterexample at `p = 250`, `d = 6`: `embedDigitNat 250 6 = 256` overflows 8-bit
pixels, wrapping to `0` (wrong extracted digit `0 ≠ 6`, intensity jump `250`) and saturating to
`255` (wrong extracted digit `5 ≠ 6`). -/
theorem overflow_counterexample_250_6 :
    let p : Byte := ⟨250, by decide⟩
    let d : Fin 10 := ⟨6, by decide⟩
    embedDigitNat p.val d = 256 ∧
      (embedDigitWrap p d).val = 0 ∧
      extractDigit (embedDigitWrap p d).val ≠ d ∧
      (embedDigitSat p d).val = 255 ∧
      extractDigit (embedDigitSat p d).val ≠ d := by
  dsimp only
  have hw := embedDigitWrap_corrupts_digit_of_overflow
    (p := (⟨250, by decide⟩ : Byte)) (d := (⟨6, by decide⟩ : Fin 10)) (by decide) (by decide)
  have hs := embedDigitSat_corrupts_digit_of_overflow
    (p := (⟨250, by decide⟩ : Byte)) (d := (⟨6, by decide⟩ : Fin 10)) (by decide) (by decide)
  refine ⟨?_, hw.1, hw.2.1, hs.1, hs.2⟩
  rw [embedDigitNat_eq]
  norm_num

/-! ### Binary Bit-Flip Analysis on `Cslib.Crypto.byteBitsBE` -/

/-- Big-endian 8-bit vector representation of a `Cslib.Crypto.Byte` as a `Cslib.BitString 8`,
derived directly from `Cslib.Crypto.byteBitsBE`. -/
def byteBits8 (b : Byte) : Cslib.BitString 8 :=
  fun i ↦ (byteBitsBE b).get ⟨i.val, by
    rw [byteBitsBE, Cslib.BitString.length_binaryWord b.isLt]
    exact i.isLt⟩

/-- Formalization Note 2 (binary bit-flip refutation of Section 2 `paper.md` line 50):
while decimal last-digit replacement changes a pixel's numeric value by at most `9 < 2^4`, it can
flip all `8` binary bits simultaneously due to binary borrow/carry across bit `7`. Specifically,
for `p = 128` (`10000000₂`) and `d = 7`, the embedded pixel is `p' = 127` (`01111111₂`), with
numeric difference `1` and `hammingDist (byteBits8 p) (byteBits8 p') = 8 > 4`. -/
theorem binary_bit_change_exceeds_four_bits :
    let p : Byte := ⟨128, by decide⟩
    let d : Fin 10 := ⟨7, by decide⟩
    let h : NoDigitOverflow p d := noDigitOverflow_of_val_le_249 (by decide) d
    let p' : Byte := embedDigitByte p d h
    p'.val = 127 ∧
      |(p'.val : ℤ) - (p.val : ℤ)| = 1 ∧
      hammingDist (byteBits8 p) (byteBits8 p') = 8 ∧
      4 < hammingDist (byteBits8 p) (byteBits8 p') := by
  dsimp only
  have hp' :
      (embedDigitByte ⟨128, by decide⟩ ⟨7, by decide⟩
        (noDigitOverflow_of_val_le_249 (by decide) ⟨7, by decide⟩)).val = 127 := by
    rw [val_embedDigitByte, embedDigitNat_eq]
    norm_num
  have hp'_eq :
      embedDigitByte ⟨128, by decide⟩ ⟨7, by decide⟩
        (noDigitOverflow_of_val_le_249 (by decide) ⟨7, by decide⟩) = ⟨127, by decide⟩ :=
    Fin.ext hp'
  have hham :
      hammingDist (byteBits8 ⟨128, by decide⟩)
        (byteBits8 (embedDigitByte ⟨128, by decide⟩ ⟨7, by decide⟩
          (noDigitOverflow_of_val_le_249 (by decide) ⟨7, by decide⟩))) = 8 := by
    rw [hp'_eq]
    decide
  refine ⟨hp', ?_, hham, by rw [hham]; decide⟩
  rw [hp']
  norm_num

/-! ### Caesar Shift Encryption and 3-Digit Decimal Bijection -/

/-- Every byte encrypted with any `ASCIIKey` (`65..122`) lies strictly below `1000` (in fact
`≤ 377`), so it fits without truncation in 3 decimal digits. -/
theorem caesarEncryptCode_lt_1000 (k : ASCIIKey) (b : Byte) :
    caesarEncryptCode k b < 1000 := by
  rw [caesarEncryptCode_eq]
  have hb := b.isLt
  have hk := k.code_le_122
  omega

/-- For standard 7-bit ASCII characters (`b.val < 128`) and any `ASCIIKey`, the Caesar-shifted
code lies in `[65, 249]`. -/
theorem caesarEncryptCode_bounds_ascii (k : ASCIIKey) {b : Byte} (hb : b.val < 128) :
    65 ≤ caesarEncryptCode k b ∧ caesarEncryptCode k b ≤ 249 := by
  rw [caesarEncryptCode_eq]
  have hk1 := k.code_ge_65
  have hk2 := k.code_le_122
  omega

/-- Caesar decryption is a left inverse to Caesar encryption for every key and byte. -/
@[simp] theorem caesarDecryptCode_caesarEncryptCode (k : ASCIIKey) (b : Byte) :
    caesarDecryptCode k (caesarEncryptCode k b) = b.val := by
  rw [caesarDecryptCode_eq, caesarEncryptCode_eq]
  omega

/-- Elementwise Caesar decryption recovers the original byte values of any message. -/
@[simp] theorem caesarDecryptList_caesarEncryptList (k : ASCIIKey) (msg : List Byte) :
    caesarDecryptList k (caesarEncryptList k msg) = msg.map (·.val) := by
  rw [caesarDecryptList_eq, caesarEncryptList_eq, List.map_map]
  congr 1
  funext b
  exact caesarDecryptCode_caesarEncryptCode k b

/-- 3-digit decimal decoding inverts 3-digit encoding for every integer `n < 1000`. -/
theorem Dec3.toNat_ofNat {n : ℕ} (hn : n < 1000) : (Dec3.ofNat n).toNat = n := by
  rw [Dec3.toNat_mk, Dec3.ofNat_hundreds, Dec3.ofNat_tens, Dec3.ofNat_ones]
  omega

/-- 3-digit decimal encoding inverts decoding on every `Dec3` triple. -/
@[simp] theorem Dec3.ofNat_toNat (t : Dec3) : Dec3.ofNat t.toNat = t := by
  cases t with
  | mk d₂ d₁ d₀ =>
    have h2 := d₂.isLt
    have h1 := d₁.isLt
    have h0 := d₀.isLt
    ext
    · rw [Dec3.ofNat_hundreds, Dec3.toNat_mk]; dsimp only; omega
    · rw [Dec3.ofNat_tens, Dec3.toNat_mk]; dsimp only; omega
    · rw [Dec3.ofNat_ones, Dec3.toNat_mk]; dsimp only; omega

/-- `encodeDec3List` produces exactly `3 * xs.length` decimal digits. -/
@[simp] theorem length_encodeDec3List (xs : List ℕ) :
    (encodeDec3List xs).length = 3 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [encodeDec3List_cons, List.length_cons, ih]
    omega

/-- `decodeDec3List` is a left inverse to `encodeDec3List` whenever all entries are `< 1000`. -/
theorem decodeDec3List_encodeDec3List {xs : List ℕ} (hxs : ∀ x ∈ xs, x < 1000) :
    decodeDec3List (encodeDec3List xs) = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [encodeDec3List_cons, decodeDec3List_cons_triple]
    have hx : x < 1000 := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ xs, y < 1000 := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    rw [show Dec3.mk (Dec3.ofNat x).hundreds (Dec3.ofNat x).tens (Dec3.ofNat x).ones =
      Dec3.ofNat x from rfl, Dec3.toNat_ofNat hx, ih hrest]

/-- Decoding `encodeSecretDigits k msg` recovers the Caesar-encrypted code list exactly. -/
theorem decodeDec3List_encodeSecretDigits (k : ASCIIKey) (msg : List Byte) :
    decodeDec3List (encodeSecretDigits k msg) = caesarEncryptList k msg := by
  rw [encodeSecretDigits_eq]
  refine decodeDec3List_encodeDec3List ?_
  intro x hx
  rw [caesarEncryptList_eq, List.mem_map] at hx
  rcases hx with ⟨b, _, rfl⟩
  exact caesarEncryptCode_lt_1000 k b

/-- Concrete worked verification of the `"abcd" -> 97-98-99-100` example in Section 2
(`paper.md` line 58) encrypted with key `'A'` (`65`). -/
theorem caesar_abcd_example :
    let keyA : ASCIIKey := { code := ⟨65, by decide⟩, isLetter := Or.inl ⟨by decide, by decide⟩ }
    let abcd : List Byte := [⟨97, by decide⟩, ⟨98, by decide⟩, ⟨99, by decide⟩, ⟨100, by decide⟩]
    caesarEncryptList keyA abcd = [162, 163, 164, 165] ∧
      (encodeSecretDigits keyA abcd).map Fin.val = [1, 6, 2, 1, 6, 3, 1, 6, 4, 1, 6, 5] ∧
      caesarDecryptList keyA (decodeDec3List (encodeSecretDigits keyA abcd)) =
        [97, 98, 99, 100] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [caesarEncryptList_eq, caesarEncryptCode_eq]
  · simp [encodeSecretDigits_eq, caesarEncryptList_eq, caesarEncryptCode_eq]
  · rw [decodeDec3List_encodeSecretDigits, caesarDecryptList_caesarEncryptList]
    rfl

/-! ### Channel-Level Embedding and Extraction Round-Trip -/

/-- Whenever `ChannelNoOverflow ch digits` holds, 8-bit wrap embedding on a channel agrees
pointwise with exact safe embedding. -/
theorem embedChannelWrap_eq_embedChannelSafe_of_noOverflow {N : ℕ}
    (ch : Fin N → Byte) (digits : List (Fin 10)) (h : ChannelNoOverflow ch digits) :
    embedChannelWrap ch digits = embedChannelSafe ch digits h := by
  funext i
  by_cases hi : i.val < digits.length
  · rw [embedChannelWrap_apply_of_lt ch digits i hi,
      embedChannelSafe_apply_of_lt ch digits h i hi]
    exact embedDigitWrap_eq_embedDigitByte_of_noOverflow (ch i) digits[i.val] (h i hi)
  · have hge : digits.length ≤ i.val := by omega
    rw [embedChannelWrap_apply_of_ge ch digits i hge,
      embedChannelSafe_apply_of_ge ch digits h i hge]

/-- Extracting `digits.length` last digits from a safely embedded channel recovers `digits`
identically whenever `digits.length ≤ N`. -/
theorem extractChannelDigits_embedChannelSafe {N : ℕ}
    (ch : Fin N → Byte) (digits : List (Fin 10)) (hfit : digits.length ≤ N)
    (h : ChannelNoOverflow ch digits) :
    extractChannelDigits (embedChannelSafe ch digits h) digits.length = digits := by
  apply List.ext_getElem
  · rw [length_extractChannelDigits, Nat.min_eq_left hfit]
  · intro idx h1 h2
    have hidxN : idx < N := lt_of_lt_of_le h2 hfit
    simp only [extractChannelDigits_eq, List.getElem_map, List.getElem_take, List.getElem_ofFn]
    rw [embedChannelSafe_apply_of_lt ch digits h ⟨idx, hidxN⟩ h2]
    exact extractDigit_embedDigitByte (ch ⟨idx, hidxN⟩) digits[idx] (h ⟨idx, hidxN⟩ h2)

/-- Full Layer-1 round-trip correctness (Sections 2.1 and 2.2): embedding a Caesar-encrypted byte
message into a serialized channel of length `N ≥ 3 * msg.length` satisfying `ChannelNoOverflow`,
and extracting with the same key `k`, recovers the exact original byte sequence. -/
theorem extractChannelMessage_embedChannelSafe {N : ℕ}
    (ch : Fin N → Byte) (k : ASCIIKey) (msg : List Byte)
    (hfit : 3 * msg.length ≤ N)
    (h : ChannelNoOverflow ch (encodeSecretDigits k msg)) :
    extractChannelMessage (embedChannelSafe ch (encodeSecretDigits k msg) h) msg.length k =
      msg.map (·.val) := by
  rw [extractChannelMessage_eq]
  have hlen : (encodeSecretDigits k msg).length = 3 * msg.length :=
    length_encodeSecretDigits k msg
  rw [← hlen, extractChannelDigits_embedChannelSafe ch (encodeSecretDigits k msg) (by omega) h,
    decodeDec3List_encodeSecretDigits, caesarDecryptList_caesarEncryptList]

/-- Corollary for cover channels whose embedded prefix has all pixel intensities `≤ 249`:
`ChannelNoOverflow` holds automatically for every message and key. -/
theorem channelNoOverflow_of_all_le_249 {N : ℕ} (ch : Fin N → Byte) (digits : List (Fin 10))
    (h249 : ∀ i : Fin N, i.val < digits.length → (ch i).val ≤ 249) :
    ChannelNoOverflow ch digits :=
  fun i hi ↦ noDigitOverflow_of_val_le_249 (h249 i hi) digits[i.val]

/-! ### Single-Channel Capacity and Table 1 Analysis (Section 3.3) -/

/-- A message of `m` bytes fits in a single `rows × cols` channel (requiring `3 * m` pixels)
if and only if `m ≤ singleChannelCharCapacity rows cols`. -/
theorem embed_fits_iff_le_singleChannelCharCapacity (rows cols m : ℕ) :
    3 * m ≤ rows * cols ↔ m ≤ singleChannelCharCapacity rows cols := by
  rw [singleChannelCharCapacity_eq]
  omega

/-- Table 1 pixel counts (`paper.md` lines 173–174): `256 * 256 * 3 = 196,608` and
`512 * 512 * 3 = 786,432`. -/
theorem table1_pixel_counts :
    256 * 256 * 3 = 196608 ∧ 512 * 512 * 3 = 786432 := by
  norm_num

/-- Table 1 embedded payload sizes (`152,000` bits for `256×256` and `648,000` bits for `512×512`)
fit strictly within the true single-channel 3-pixel-per-character capacities (`174,760` bits and
`699,048` bits respectively). -/
theorem table1_payloads_within_algo_capacity :
    singleChannelCharCapacity 256 256 = 21845 ∧
      singleChannelBitCapacity 256 256 = 174760 ∧
      152000 ≤ singleChannelBitCapacity 256 256 ∧
      singleChannelCharCapacity 512 512 = 87381 ∧
      singleChannelBitCapacity 512 512 = 699048 ∧
      648000 ≤ singleChannelBitCapacity 512 512 := by
  simp only [singleChannelCharCapacity_eq, singleChannelBitCapacity_eq]
  norm_num

/-- Formalization Note 3 (Table 1 reported capacity discrepancy, `paper.md` lines 173–174):
the "Embedding Capacity (bits)" column lists `1,048,576 = 16 * 256²` and `4,194,304 = 16 * 512²`
(two full 8-bit channels), which exceed both the single-channel 3-pixel-per-character capacity
(`174,760` and `699,048` bits) and even `4` bits per sample across all 3 channels (`786,432` and
`3,145,728` bits). -/
theorem table1_reported_capacity_exceeds_single_channel_algo :
    singleChannelBitCapacity 256 256 < 1048576 ∧
      1048576 = 16 * (256 * 256) ∧
      4 * (256 * 256 * 3) < 1048576 ∧
      singleChannelBitCapacity 512 512 < 4194304 ∧
      4194304 = 16 * (512 * 512) ∧
      4 * (512 * 512 * 3) < 4194304 := by
  simp only [singleChannelBitCapacity_eq]
  norm_num

end Papers.arxiv_2211_08680

end
