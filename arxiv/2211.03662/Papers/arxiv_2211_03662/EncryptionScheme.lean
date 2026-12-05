module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawad Ahmed, Muneeb Ur Rehman, Jawad Ahmad,
   Muhammad Shahbaz Khan, Wadii Boulila, Gautam Srivastava, Jerry Chun-Wei Lin, William J.
   Buchanan, "A DNA Based Colour Image Encryption Scheme Using A Convolutional Autoencoder",
   arXiv:2211.03662, https://arxiv.org/abs/2211.03662, DOI: https://doi.org/10.1145/3570165.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2211_03662.DnaCoding
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DNA-Based Reduced-Dimension Image Encryption Scheme and Information-Theoretic Properties

Formalization of the reduced-dimension grayscale encryption and decryption pipeline (Section 4.2,
Steps 3–12, `main.tex:720-740`) and the ideal Shannon entropy and secrecy properties referenced
in Section 5.2 (`main.tex:754`) of arXiv:2211.03662, built directly on
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `Cslib.Probability.PMF`, and
`CslibFrontier.Probability.Entropy`.

## Main definitions

- `Papers.arxiv_2211_03662.GrayscaleImage` and `ColorImage`: canonical `P × Q` 8-bit
  grayscale and `N × M × 3` colour image spaces (`main.tex:201, 434, 717`).
- `Papers.arxiv_2211_03662.EncryptionKeyAux` and `EncryptionKey`: per-image symmetric key
  material parameterizing the row/column permutations (Steps 3–4), Intertwining XOR mask
  (Steps 5–6), three bijective 8-bit S-boxes and selector (Step 7), and Chirikov-driven DNA
  encoding, second mask, DNA XOR, and DNA decoding rules (Steps 8–12).
- `Papers.arxiv_2211_03662.encryptGrayscale` and `decryptGrayscale`: the full 10-stage
  confusion-diffusion encryption transformation (Steps 3–12) and its exact inverse.
- `Papers.arxiv_2211_03662.grayscaleEncScheme`: canonical lifting into
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.

## Main results

- `Papers.arxiv_2211_03662.decryptGrayscale_encryptGrayscale` and
  `encryptGrayscale_decryptGrayscale`: exact symmetric invertibility of Steps 3–12 for every
  key `k : EncryptionKey P Q`.
- `Papers.arxiv_2211_03662.permuteCols_permuteRows_comm` and `histCount_permuteRows` /
  `histCount_permuteCols`: commutation and exact pixel-histogram invariance of Steps 3–4.
- `Papers.arxiv_2211_03662.dnaLayer_sameRule_eq_xorImage`: when all four DNA stages use the
  same Table 1 rule, Steps 8–12 reduce to pixelwise byte XOR.
- `Papers.arxiv_2211_03662.grayscaleEncScheme_perfectlySecret_of_uniform_mask1`: under a
  uniformly random independent Intertwining mask `mask1` and arbitrary distribution on the
  remaining key components, the ciphertext distribution is exactly uniform on
  `GrayscaleImage P Q` and the scheme satisfies `EncScheme.PerfectlySecret`.
- `Papers.arxiv_2211_03662.ideal_byte_entropy_eq_eight` and
  `grayscale_ciphertext_entropy_eq`: ideal 8-bit Shannon entropy (`main.tex:754`) for a uniform
  8-bit pixel source and maximal `8 · P · Q`-bit entropy for uniform ciphertexts, plus
  Shannon's keyspace bound via `EncScheme.perfectlySecret_keySpace_ge`.
-/

public section

namespace Papers.arxiv_2211_03662

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-- A `P × Q` 8-bit grayscale image (`main.tex:392, 434, 717`), represented as a matrix of
`BitVec 8` pixel intensities (`0..255`). -/
abbrev GrayscaleImage (P Q : ℕ) : Type :=
  Matrix (Fin P) (Fin Q) (BitVec 8)

/-- An `N × M × 3` 8-bit RGB colour image (`main.tex:201, 434, 717`). -/
abbrev ColorImage (N M : ℕ) : Type :=
  Fin N → Fin M → Fin 3 → BitVec 8

/-- A `P × Q` DNA-encoded image where each 8-bit pixel is represented by four nucleotide bases
(`main.tex:730-739`). -/
abbrev DnaImage (P Q : ℕ) : Type :=
  Matrix (Fin P) (Fin Q) (Fin 4 → DnaBase)

/-- Cardinality of `BitVec 8` is `256 = 2⁸`. -/
theorem card_bitVec8 : Fintype.card (BitVec 8) = 256 := by
  rw [Fintype.card_congr (bitVecEquivFin 8), Fintype.card_fin]
  rfl

/-- Cardinality of `GrayscaleImage P Q` is `2 ^ (8 * (P * Q))`. -/
theorem card_grayscaleImage (P Q : ℕ) :
    Fintype.card (GrayscaleImage P Q) = 2 ^ (8 * (P * Q)) := by
  change Fintype.card (Fin P → Fin Q → BitVec 8) = 2 ^ (8 * (P * Q))
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_bitVec8]
  have h256 : (256 : ℕ) = 2 ^ 8 := by decide
  rw [h256, ← pow_mul, ← pow_mul]
  congr 1
  ring

/-! ### Step-by-Step Transformations (Section 4.2, Steps 3–12, `main.tex:720-739`) -/

/-- Step 3 (`main.tex:720`): permute the rows of `img` by `σ : Equiv.Perm (Fin P)` to obtain
`I_PR`. -/
def permuteRows {P Q : ℕ} (σ : Equiv.Perm (Fin P)) (img : GrayscaleImage P Q) :
    GrayscaleImage P Q :=
  fun i j => img (σ i) j

/-- Step 4 (`main.tex:722`): permute the columns of `img` by `τ : Equiv.Perm (Fin Q)` to obtain
`I_P`. -/
def permuteCols {P Q : ℕ} (τ : Equiv.Perm (Fin Q)) (img : GrayscaleImage P Q) :
    GrayscaleImage P Q :=
  fun i j => img i (τ j)

/-- Row and column permutations commute (`I_P` is independent of whether rows or columns are
permuted first). -/
theorem permuteCols_permuteRows_comm {P Q : ℕ} (σ : Equiv.Perm (Fin P)) (τ : Equiv.Perm (Fin Q))
    (img : GrayscaleImage P Q) :
    permuteCols τ (permuteRows σ img) = permuteRows σ (permuteCols τ img) := by
  rfl

/-- Inverse of row permutation `permuteRows σ` is `permuteRows σ.symm`. -/
@[simp]
theorem permuteRows_symm_apply {P Q : ℕ} (σ : Equiv.Perm (Fin P)) (img : GrayscaleImage P Q) :
    permuteRows σ.symm (permuteRows σ img) = img := by
  funext i j
  simp [permuteRows]

/-- Right inverse of row permutation `permuteRows σ`. -/
@[simp]
theorem permuteRows_apply_symm {P Q : ℕ} (σ : Equiv.Perm (Fin P)) (img : GrayscaleImage P Q) :
    permuteRows σ (permuteRows σ.symm img) = img := by
  funext i j
  simp [permuteRows]

/-- Inverse of column permutation `permuteCols τ` is `permuteCols τ.symm`. -/
@[simp]
theorem permuteCols_symm_apply {P Q : ℕ} (τ : Equiv.Perm (Fin Q)) (img : GrayscaleImage P Q) :
    permuteCols τ.symm (permuteCols τ img) = img := by
  funext i j
  simp [permuteCols]

/-- Right inverse of column permutation `permuteCols τ`. -/
@[simp]
theorem permuteCols_apply_symm {P Q : ℕ} (τ : Equiv.Perm (Fin Q)) (img : GrayscaleImage P Q) :
    permuteCols τ (permuteCols τ.symm img) = img := by
  funext i j
  simp [permuteCols]

/-- Pixel histogram frequency of intensity `v : BitVec 8` in `img` (`main.tex:745-746`). -/
def histCount {P Q : ℕ} (img : GrayscaleImage P Q) (v : BitVec 8) : ℕ :=
  (Finset.univ.filter fun p : Fin P × Fin Q => img p.1 p.2 = v).card

/-- Row permutation preserves the pixel histogram of every intensity `v`. -/
theorem histCount_permuteRows {P Q : ℕ} (σ : Equiv.Perm (Fin P)) (img : GrayscaleImage P Q)
    (v : BitVec 8) :
    histCount (permuteRows σ img) v = histCount img v := by
  unfold histCount permuteRows
  refine Finset.card_bij (fun p _ => (σ p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (σ.injective h1) h2
  · intro q hq
    refine ⟨(σ.symm q.1, q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simpa only [Equiv.apply_symm_apply] using hq
    · simp only [Equiv.apply_symm_apply]

/-- Column permutation preserves the pixel histogram of every intensity `v`. -/
theorem histCount_permuteCols {P Q : ℕ} (τ : Equiv.Perm (Fin Q)) (img : GrayscaleImage P Q)
    (v : BitVec 8) :
    histCount (permuteCols τ img) v = histCount img v := by
  unfold histCount permuteCols
  refine Finset.card_bij (fun p _ => (p.1, τ p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (τ.injective h2)
  · intro q hq
    refine ⟨(q.1, τ.symm q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simpa only [Equiv.apply_symm_apply] using hq
    · simp only [Equiv.apply_symm_apply]

/-- Step 6 (`main.tex:726`): pixelwise XOR of `img` with random byte matrix `mask` (`R_T1`)
to obtain `I_PX`. -/
def xorImage {P Q : ℕ} (img mask : GrayscaleImage P Q) : GrayscaleImage P Q :=
  fun i j => img i j ^^^ mask i j

/-- `xorImage` is self-inverse in its first argument for a fixed mask. -/
@[simp]
theorem xorImage_cancel_right {P Q : ℕ} (img mask : GrayscaleImage P Q) :
    xorImage (xorImage img mask) mask = img := by
  funext i j
  exact xor_cancel_right (img i j) (mask i j)

/-- `xorImage` is self-inverse in its second argument for a fixed mask. -/
@[simp]
theorem xorImage_cancel_left {P Q : ℕ} (mask img : GrayscaleImage P Q) :
    xorImage mask (xorImage mask img) = img := by
  funext i j
  exact xor_cancel_left (mask i j) (img i j)

/-- `xorImage` is commutative. -/
theorem xorImage_comm {P Q : ℕ} (img₁ img₂ : GrayscaleImage P Q) :
    xorImage img₁ img₂ = xorImage img₂ img₁ := by
  funext i j
  exact BitVec.xor_comm (img₁ i j) (img₂ i j)

/-- Step 7 (`main.tex:728`): pixelwise substitution selecting one of three bijective 8-bit
S-boxes via `sel` (generated by NCA map `C_3`) to obtain `I_PS`. -/
def substituteImage {P Q : ℕ} (sboxes : Fin 3 → Equiv.Perm (BitVec 8))
    (sel : Matrix (Fin P) (Fin Q) (Fin 3)) (img : GrayscaleImage P Q) : GrayscaleImage P Q :=
  fun i j => sboxes (sel i j) (img i j)

/-- Inverse of Step 7 S-box substitution. -/
def invSubstituteImage {P Q : ℕ} (sboxes : Fin 3 → Equiv.Perm (BitVec 8))
    (sel : Matrix (Fin P) (Fin Q) (Fin 3)) (img : GrayscaleImage P Q) : GrayscaleImage P Q :=
  fun i j => (sboxes (sel i j)).symm (img i j)

/-- Inverse S-box substitution reverses forward substitution. -/
@[simp]
theorem invSubstituteImage_substituteImage {P Q : ℕ} (sboxes : Fin 3 → Equiv.Perm (BitVec 8))
    (sel : Matrix (Fin P) (Fin Q) (Fin 3)) (img : GrayscaleImage P Q) :
    invSubstituteImage sboxes sel (substituteImage sboxes sel img) = img := by
  funext i j
  simp [invSubstituteImage, substituteImage]

/-- Forward S-box substitution reverses inverse substitution. -/
@[simp]
theorem substituteImage_invSubstituteImage {P Q : ℕ} (sboxes : Fin 3 → Equiv.Perm (BitVec 8))
    (sel : Matrix (Fin P) (Fin Q) (Fin 3)) (img : GrayscaleImage P Q) :
    substituteImage sboxes sel (invSubstituteImage sboxes sel img) = img := by
  funext i j
  simp [invSubstituteImage, substituteImage]

/-- Steps 8 and 10 (`main.tex:730, 735`): pixelwise DNA encoding of an 8-bit image under
position-dependent Table 1 rules `rules` (selected by Chirikov map `C_4`). -/
def dnaEncodeImage {P Q : ℕ} (rules : Matrix (Fin P) (Fin Q) DnaRule)
    (img : GrayscaleImage P Q) : DnaImage P Q :=
  fun i j => encodePixel (rules i j) (img i j)

/-- Step 11 (`main.tex:737`): basewise DNA XOR of two DNA-encoded images under
position-dependent rule `xorRules` to obtain `I_PY`. -/
def dnaXorImage {P Q : ℕ} (xorRules : Matrix (Fin P) (Fin Q) DnaRule)
    (img₁ img₂ : DnaImage P Q) : DnaImage P Q :=
  fun i j k => dnaXor (xorRules i j) (img₁ i j k) (img₂ i j k)

/-- Step 12 (`main.tex:739`): pixelwise DNA decoding of a DNA image back to `GrayscaleImage P Q`
under position-dependent rules `decRules`. -/
def dnaDecodeImage {P Q : ℕ} (decRules : Matrix (Fin P) (Fin Q) DnaRule)
    (img : DnaImage P Q) : GrayscaleImage P Q :=
  fun i j => decodePixel (decRules i j) (img i j)

/-- Combined DNA diffusion layer (Steps 8–12, `main.tex:730-739`). -/
def dnaDiffusionLayer {P Q : ℕ}
    (encRule maskRule xorRule decRule : Matrix (Fin P) (Fin Q) DnaRule)
    (mask2 img : GrayscaleImage P Q) : GrayscaleImage P Q :=
  dnaDecodeImage decRule
    (dnaXorImage xorRule (dnaEncodeImage encRule img) (dnaEncodeImage maskRule mask2))

/-- Exact inverse of the combined DNA diffusion layer (Steps 8–12). -/
def dnaUndiffusionLayer {P Q : ℕ}
    (encRule maskRule xorRule decRule : Matrix (Fin P) (Fin Q) DnaRule)
    (mask2 img : GrayscaleImage P Q) : GrayscaleImage P Q :=
  dnaDecodeImage encRule
    (dnaXorImage xorRule (dnaEncodeImage decRule img) (dnaEncodeImage maskRule mask2))

/-- `dnaUndiffusionLayer` is the left inverse of `dnaDiffusionLayer`. -/
@[simp]
theorem dnaUndiffusionLayer_diffusion {P Q : ℕ}
    (encRule maskRule xorRule decRule : Matrix (Fin P) (Fin Q) DnaRule)
    (mask2 img : GrayscaleImage P Q) :
    dnaUndiffusionLayer encRule maskRule xorRule decRule mask2
      (dnaDiffusionLayer encRule maskRule xorRule decRule mask2 img) = img := by
  funext i j
  unfold dnaUndiffusionLayer dnaDiffusionLayer dnaDecodeImage dnaXorImage dnaEncodeImage
  have h : (fun k => dnaXor (xorRule i j)
      (encodePixel (decRule i j) (decodePixel (decRule i j) fun m =>
        dnaXor (xorRule i j) (encodePixel (encRule i j) (img i j) m)
          (encodePixel (maskRule i j) (mask2 i j) m)) k)
      (encodePixel (maskRule i j) (mask2 i j) k)) = encodePixel (encRule i j) (img i j) := by
    funext k
    rw [encodePixel_decodePixel, dnaXor_cancel_right]
  rw [h, decodePixel_encodePixel]

/-- `dnaDiffusionLayer` is the left inverse of `dnaUndiffusionLayer`. -/
@[simp]
theorem dnaDiffusionLayer_undiffusion {P Q : ℕ}
    (encRule maskRule xorRule decRule : Matrix (Fin P) (Fin Q) DnaRule)
    (mask2 img : GrayscaleImage P Q) :
    dnaDiffusionLayer encRule maskRule xorRule decRule mask2
      (dnaUndiffusionLayer encRule maskRule xorRule decRule mask2 img) = img := by
  funext i j
  unfold dnaDiffusionLayer dnaUndiffusionLayer dnaDecodeImage dnaXorImage dnaEncodeImage
  have h : (fun k => dnaXor (xorRule i j)
      (encodePixel (encRule i j) (decodePixel (encRule i j) fun m =>
        dnaXor (xorRule i j) (encodePixel (decRule i j) (img i j) m)
          (encodePixel (maskRule i j) (mask2 i j) m)) k)
      (encodePixel (maskRule i j) (mask2 i j) k)) = encodePixel (decRule i j) (img i j) := by
    funext k
    rw [encodePixel_decodePixel, dnaXor_cancel_right]
  rw [h, decodePixel_encodePixel]

/-- When all four DNA rule matrices coincide, Steps 8–12 simplify exactly to `xorImage`. -/
theorem dnaLayer_sameRule_eq_xorImage {P Q : ℕ} (r : Matrix (Fin P) (Fin Q) DnaRule)
    (mask2 img : GrayscaleImage P Q) :
    dnaDiffusionLayer r r r r mask2 img = xorImage img mask2 := by
  funext i j
  exact decodePixel_dnaXor_encodePixel (r i j) (img i j) (mask2 i j)

/-! ### Complete Reduced-Dimension Encryption Scheme (`main.tex:720-740`) -/

/-- Auxiliary symmetric key components (Steps 3–4 and Steps 7–12) separated from the Step 5–6
Intertwining XOR mask `mask1`. -/
@[ext]
structure EncryptionKeyAux (P Q : ℕ) where
  /-- Row permutation generated by TD-ERCS map `C_1` (Step 3). -/
  rowPerm : Equiv.Perm (Fin P)
  /-- Column permutation generated by TD-ERCS map `C_1` (Step 4). -/
  colPerm : Equiv.Perm (Fin Q)
  /-- Three bijective 8-bit S-boxes (`main.tex:367, 728`). -/
  sboxes : Fin 3 → Equiv.Perm (BitVec 8)
  /-- Per-pixel S-box selector generated by NCA map `C_3` (Step 7). -/
  sboxSel : Matrix (Fin P) (Fin Q) (Fin 3)
  /-- Per-pixel DNA encoding rule for `I_PS` generated by Chirikov map `C_4` (Step 8). -/
  encRule : Matrix (Fin P) (Fin Q) DnaRule
  /-- Second random byte matrix `R_T2` generated by Chirikov map `C_4` (Step 9). -/
  mask2 : GrayscaleImage P Q
  /-- Per-pixel DNA encoding rule for `R_T2` generated by Chirikov map `C_4` (Step 10). -/
  maskRule : Matrix (Fin P) (Fin Q) DnaRule
  /-- Per-pixel DNA XOR rule (Step 11). -/
  xorRule : Matrix (Fin P) (Fin Q) DnaRule
  /-- Per-pixel DNA decoding rule (Step 12). -/
  decRule : Matrix (Fin P) (Fin Q) DnaRule

/-- Full symmetric encryption key for the `P × Q` grayscale encryption module (Steps 3–12,
`main.tex:720-740`). -/
@[ext]
structure EncryptionKey (P Q : ℕ) where
  /-- Random byte matrix `R_T1` generated by Intertwining map `C_2` (Steps 5–6). -/
  mask1 : GrayscaleImage P Q
  /-- Remaining permutation, S-box, and DNA key material (Steps 3–4, 7–12). -/
  aux : EncryptionKeyAux P Q

/-- Post-XOR layers (Steps 7–12): S-box substitution followed by DNA encoding, DNA XOR, and
DNA decoding. -/
def postMaskLayer {P Q : ℕ} (aux : EncryptionKeyAux P Q) (img : GrayscaleImage P Q) :
    GrayscaleImage P Q :=
  dnaDiffusionLayer aux.encRule aux.maskRule aux.xorRule aux.decRule aux.mask2
    (substituteImage aux.sboxes aux.sboxSel img)

/-- Exact inverse of `postMaskLayer` (inverting Steps 12 down to 7). -/
def invPostMaskLayer {P Q : ℕ} (aux : EncryptionKeyAux P Q) (img : GrayscaleImage P Q) :
    GrayscaleImage P Q :=
  invSubstituteImage aux.sboxes aux.sboxSel
    (dnaUndiffusionLayer aux.encRule aux.maskRule aux.xorRule aux.decRule aux.mask2 img)

/-- `invPostMaskLayer` is the left inverse of `postMaskLayer`. -/
@[simp]
theorem invPostMaskLayer_postMaskLayer {P Q : ℕ} (aux : EncryptionKeyAux P Q)
    (img : GrayscaleImage P Q) :
    invPostMaskLayer aux (postMaskLayer aux img) = img := by
  unfold invPostMaskLayer postMaskLayer
  rw [dnaUndiffusionLayer_diffusion, invSubstituteImage_substituteImage]

/-- `postMaskLayer` is the left inverse of `invPostMaskLayer`. -/
@[simp]
theorem postMaskLayer_invPostMaskLayer {P Q : ℕ} (aux : EncryptionKeyAux P Q)
    (img : GrayscaleImage P Q) :
    postMaskLayer aux (invPostMaskLayer aux img) = img := by
  unfold postMaskLayer invPostMaskLayer
  rw [substituteImage_invSubstituteImage, dnaDiffusionLayer_undiffusion]

/-- Complete reduced-dimension grayscale encryption (Steps 3–12, `main.tex:720-740`):
row permutation → column permutation → XOR with `R_T1` → S-box substitution → DNA encoding →
DNA XOR with `R_TD` → DNA decoding. -/
def encryptGrayscale {P Q : ℕ} (k : EncryptionKey P Q) (img : GrayscaleImage P Q) :
    GrayscaleImage P Q :=
  postMaskLayer k.aux
    (xorImage (permuteCols k.aux.colPerm (permuteRows k.aux.rowPerm img)) k.mask1)

/-- Exact symmetric decryption inverting Steps 12 down to 3 (`main.tex:253-261, 452`). -/
def decryptGrayscale {P Q : ℕ} (k : EncryptionKey P Q) (cipher : GrayscaleImage P Q) :
    GrayscaleImage P Q :=
  permuteRows k.aux.rowPerm.symm
    (permuteCols k.aux.colPerm.symm (xorImage (invPostMaskLayer k.aux cipher) k.mask1))

/-- Exact symmetric round-trip correctness: decrypting an encrypted `P × Q` image with the same
key recovers the original image pixel-for-pixel. -/
@[simp]
theorem decryptGrayscale_encryptGrayscale {P Q : ℕ} (k : EncryptionKey P Q)
    (img : GrayscaleImage P Q) :
    decryptGrayscale k (encryptGrayscale k img) = img := by
  unfold decryptGrayscale encryptGrayscale
  rw [invPostMaskLayer_postMaskLayer, xorImage_cancel_right, permuteCols_symm_apply,
    permuteRows_symm_apply]

/-- Re-encrypting a decrypted ciphertext recovers the ciphertext pixel-for-pixel. -/
@[simp]
theorem encryptGrayscale_decryptGrayscale {P Q : ℕ} (k : EncryptionKey P Q)
    (cipher : GrayscaleImage P Q) :
    encryptGrayscale k (decryptGrayscale k cipher) = cipher := by
  unfold encryptGrayscale decryptGrayscale
  rw [permuteRows_apply_symm, permuteCols_apply_symm, xorImage_cancel_right,
    postMaskLayer_invPostMaskLayer]

/-- For every fixed key `k`, grayscale encryption is a permutation of `GrayscaleImage P Q`. -/
def encryptGrayscaleEquiv {P Q : ℕ} (k : EncryptionKey P Q) :
    Equiv.Perm (GrayscaleImage P Q) where
  toFun := encryptGrayscale k
  invFun := decryptGrayscale k
  left_inv := decryptGrayscale_encryptGrayscale k
  right_inv := encryptGrayscale_decryptGrayscale k

/-! ### `Cslib` `EncScheme` Lift, Perfect Secrecy, and Ideal Shannon Entropy (`main.tex:754`) -/

/-- Lift the reduced-dimension grayscale encryption/decryption functions into the canonical
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` carrier for any key distribution `gen`. -/
noncomputable def grayscaleEncScheme {P Q : ℕ} (gen : PMF (EncryptionKey P Q)) :
    EncScheme (GrayscaleImage P Q) (EncryptionKey P Q) (GrayscaleImage P Q) :=
  EncScheme.ofPure gen encryptGrayscale decryptGrayscale fun k img =>
    decryptGrayscale_encryptGrayscale k img

/-- Key generator sampling auxiliary components from an arbitrary `auxGen` and independently
sampling `mask1` uniformly over `GrayscaleImage P Q`. -/
noncomputable def uniformMaskKeyGen {P Q : ℕ} (auxGen : PMF (EncryptionKeyAux P Q)) :
    PMF (EncryptionKey P Q) :=
  auxGen.bind fun aux =>
    (uniformOfFintype (GrayscaleImage P Q)).map fun mask1 => ⟨mask1, aux⟩

/-- For fixed auxiliary key material `aux` and plaintext `img`, varying the Step 5–6 XOR mask
`mask1` induces a bijection on `GrayscaleImage P Q`. -/
def encryptAsMaskPerm {P Q : ℕ} (aux : EncryptionKeyAux P Q) (img : GrayscaleImage P Q) :
    Equiv.Perm (GrayscaleImage P Q) where
  toFun mask1 := encryptGrayscale ⟨mask1, aux⟩ img
  invFun cipher :=
    xorImage (permuteCols aux.colPerm (permuteRows aux.rowPerm img))
      (invPostMaskLayer aux cipher)
  left_inv mask1 := by
    dsimp only
    unfold encryptGrayscale
    dsimp only
    rw [invPostMaskLayer_postMaskLayer, xorImage_cancel_left]
  right_inv cipher := by
    dsimp only
    unfold encryptGrayscale
    dsimp only
    rw [xorImage_cancel_left, postMaskLayer_invPostMaskLayer]

/-- When `mask1` is drawn uniformly and independently of the remaining key components, the
ciphertext distribution for every plaintext image `img` is exactly uniform over
`GrayscaleImage P Q`. -/
theorem grayscaleEncScheme_ciphertextDist_uniform {P Q : ℕ}
    (auxGen : PMF (EncryptionKeyAux P Q)) (img : GrayscaleImage P Q) :
    (grayscaleEncScheme (uniformMaskKeyGen auxGen)).ciphertextDist img =
      uniformOfFintype (GrayscaleImage P Q) := by
  change (uniformMaskKeyGen auxGen).bind (fun k => PMF.pure (encryptGrayscale k img)) =
    uniformOfFintype (GrayscaleImage P Q)
  unfold uniformMaskKeyGen
  rw [PMF.bind_bind]
  have hinner : ∀ aux : EncryptionKeyAux P Q,
      ((uniformOfFintype (GrayscaleImage P Q)).map fun mask1 => EncryptionKey.mk mask1 aux).bind
        (fun k => PMF.pure (encryptGrayscale k img)) =
      uniformOfFintype (GrayscaleImage P Q) := by
    intro aux
    rw [PMF.bind_map]
    change (uniformOfFintype (GrayscaleImage P Q)).bind
        (PMF.pure ∘ ⇑(encryptAsMaskPerm aux img)) =
      uniformOfFintype (GrayscaleImage P Q)
    rw [PMF.bind_pure_comp, uniformOfFintype_map_equiv]
  simp only [hinner, PMF.bind_const]

/-- Under a uniform independent Intertwining mask `mask1`, the reduced-dimension encryption
scheme achieves exact `Cslib` perfect secrecy (`EncScheme.PerfectlySecret`). -/
theorem grayscaleEncScheme_perfectlySecret_of_uniform_mask1 {P Q : ℕ}
    (auxGen : PMF (EncryptionKeyAux P Q)) :
    (grayscaleEncScheme (uniformMaskKeyGen auxGen)).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ =>
    (grayscaleEncScheme_ciphertextDist_uniform auxGen m₀).trans
      (grayscaleEncScheme_ciphertextDist_uniform auxGen m₁).symm

/-- Shannon's keyspace lower bound for grayscale images (`Cslib` `perfectlySecret_keySpace_ge`):
any perfectly secret encryption scheme on `P × Q` 8-bit grayscale images requires at least
`2 ^ (8 * (P * Q))` keys. -/
theorem grayscale_perfectlySecret_keySpace_ge {P Q : ℕ} {K : Type} [Finite K]
    (scheme : EncScheme (GrayscaleImage P Q) K (GrayscaleImage P Q))
    (h : scheme.PerfectlySecret) :
    2 ^ (8 * (P * Q)) ≤ Nat.card K := by
  have hge := scheme.perfectlySecret_keySpace_ge h
  rwa [Nat.card_eq_fintype_card, card_grayscaleImage] at hge

/-- Ideal Shannon entropy of a truly random 8-bit pixel source (`main.tex:754`):
a uniform source over `2⁸ = 256` grayscale levels has Shannon entropy equal to `8` bits. -/
theorem ideal_byte_entropy_eq_eight :
    Cslib.Probability.PMF.entropy (uniformOfFintype (BitVec 8)) = 8 := by
  rw [Cslib.Probability.PMF.entropy_uniform, card_bitVec8]
  have h256 : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Every 8-bit grayscale pixel distribution has Shannon entropy in `[0, 8]` bits. -/
theorem byte_entropy_bounds (p : PMF (BitVec 8)) :
    0 ≤ Cslib.Probability.PMF.entropy p ∧ Cslib.Probability.PMF.entropy p ≤ 8 := by
  refine ⟨Cslib.Probability.PMF.entropy_nonneg p, ?_⟩
  have hle := Cslib.Probability.PMF.entropy_le_log_card p
  rw [card_bitVec8] at hle
  have h256 : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hle
  norm_num at hle
  exact hle

/-- Under uniform independent `mask1`, the full ciphertext image distribution achieves the
maximal Shannon entropy of `8 * (P * Q)` bits. -/
theorem grayscale_ciphertext_entropy_eq {P Q : ℕ}
    (auxGen : PMF (EncryptionKeyAux P Q)) (img : GrayscaleImage P Q) :
    Cslib.Probability.PMF.entropy
      ((grayscaleEncScheme (uniformMaskKeyGen auxGen)).ciphertextDist img) =
      8 * ((P * Q : ℕ) : ℝ) := by
  rw [grayscaleEncScheme_ciphertextDist_uniform, Cslib.Probability.PMF.entropy_uniform,
    card_grayscaleImage]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

/-- Non-degenerate concrete `2 × 2` encryption witness confirming nontrivial encryption,
exact round-trip decryption, and joint inhabitation of `EncryptionKey 2 2`. -/
theorem encryptionScheme_nonvacuity :
    ∃ (k : EncryptionKey 2 2) (img : GrayscaleImage 2 2),
      encryptGrayscale k img ≠ img ∧ decryptGrayscale k (encryptGrayscale k img) = img := by
  let sbox0 : Equiv.Perm (BitVec 8) := Equiv.xor (0x5A#8)
  let sbox1 : Equiv.Perm (BitVec 8) := Equiv.xor (0xA5#8)
  let sbox2 : Equiv.Perm (BitVec 8) := Equiv.xor (0x3C#8)
  let aux : EncryptionKeyAux 2 2 :=
    { rowPerm := Equiv.swap 0 1
      colPerm := Equiv.swap 0 1
      sboxes := fun i => match i with | ⟨0, _⟩ => sbox0 | ⟨1, _⟩ => sbox1 | ⟨2, _⟩ => sbox2
      sboxSel := fun i j => if i = j then 0 else if i = 0 then 1 else 2
      encRule := fun i j => if i = 0 ∧ j = 0 then .R2 else .R5
      mask2 := fun i j => if i = 0 ∧ j = 0 then 0xC8#8 else 0x17#8
      maskRule := fun i j => if i = 0 ∧ j = 0 then .R2 else .R7
      xorRule := fun i j => if i = 0 ∧ j = 0 then .R2 else .R1
      decRule := fun i j => if i = 0 ∧ j = 0 then .R2 else .R8 }
  let k : EncryptionKey 2 2 :=
    { mask1 := fun i j => if i = 0 ∧ j = 0 then 0xFF#8 else 0x0F#8
      aux := aux }
  let img : GrayscaleImage 2 2 := fun i j =>
    if i = 0 ∧ j = 0 then 200#8 else 42#8
  refine ⟨k, img, ?_, decryptGrayscale_encryptGrayscale k img⟩
  intro h
  have h00 : encryptGrayscale k img 0 0 = img 0 0 := congrFun (congrFun h 0) 0
  have heval : encryptGrayscale k img 0 0 = ((42#8 ^^^ 0xFF#8) ^^^ 0x5A#8) ^^^ 0xC8#8 := by
    unfold encryptGrayscale postMaskLayer dnaDiffusionLayer dnaDecodeImage dnaXorImage
      dnaEncodeImage substituteImage xorImage permuteCols permuteRows
    simp only [k, aux, img, sbox0, Equiv.swap_apply_left, Fin.isValue, and_self, ↓reduceIte,
      Fin.reduceEq, Equiv.xor, Equiv.coe_fn_mk]
    rw [BitVec.xor_comm 0x5A#8]
    exact decodePixel_dnaXor_encodePixel .R2 ((42#8 ^^^ 0xFF#8) ^^^ 0x5A#8) 0xC8#8
  rw [heval] at h00
  have hne : ((42#8 ^^^ 0xFF#8) ^^^ 0x5A#8) ^^^ 0xC8#8 ≠ img 0 0 := by decide
  exact hne h00

end Papers.arxiv_2211_03662
