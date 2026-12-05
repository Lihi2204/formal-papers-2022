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

public import Papers.arxiv_2208_07825.PhaseTwo

import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses for `arXiv:2208.07825`

This module constructs unconditional, concrete, non-degenerate intended-domain witnesses
inhabiting all structures and hypotheses of the formalization of Shariatzadeh, Rostami, and
Eftekhari, *"An Adaptive Image Encryption Scheme Guided by Fuzzy Models"* (`arXiv:2208.07825`):

- A non-constant `16 × 16` (`256`-pixel, `4`-hash-block) grayscale image covering all `256`
  8-bit intensities uniformly, attaining the exact maximum Shannon entropy `8` (`main.tex:578`).
- A concrete non-trivial `EncryptConfig 4 5 5` with chaotic tent parameter `μ = 1.9`
  (`main.tex:267`), a concrete keyed 128-bit permutation breaking ECB uniform-block repetition,
  and strictly positive Gaussian Mamdani controllers `FIS1` and `FIS2`.
- Concrete non-constant pixel sequences with strictly positive sample variance witnessing
  `|pearsonCorr x y| ≤ 1`, and concrete image pairs realizing both sharp bounds
  `NPCR / 255 = UACI` and `UACI = NPCR`.
- Concrete nonzero 512-bit block lists witnessing 2-round head-block restoration under
  `xorHashBlocksEncrypt`.

## Main definitions

- `uniformRampImage`, `samplePrimaryKey`, `sampleAes`, `sampleOutputGrid`, `sampleFis1`,
  `sampleFis2`, `sampleEncryptConfig`.

## Main results

- `witness_uniformRampImage_entropy_eight`: concrete `16 × 16` image attaining exact entropy `8`.
- `witness_full_encrypt_decrypt_roundtrip`: concrete non-degenerate full round-trip witness.
- `witness_aesChain_breaks_uniform`: concrete uniform-plaintext anti-repetition witness.
- `witness_pearsonCorr_positive_variance`: concrete positive-variance correlation witness.
- `witness_uaci_sharp_bounds`: concrete sharp lower and upper NPCR–UACI comparison witnesses.
- `witness_xorHash_two_round_head_restore`: concrete nonzero 2-round head-block restoration.
-/

public section

namespace Papers.arxiv_2208_07825

open Cslib

/-! ### Concrete Non-Degenerate `16 × 16` Image and Uniform Entropy Witness -/

/-- A concrete non-constant `16 × 16` (`4 * 64 = 256` pixels) grayscale image containing each
8-bit gray level `0..255` exactly once. -/
def uniformRampImage : FlatImage (4 * 64) :=
  fun i ↦ (BitString.equivFin 8).symm ⟨i.val, i.isLt⟩

/-- `uniformRampImage` is non-constant (pixels `0` and `1` have distinct intensities). -/
theorem uniformRampImage_nonconst :
    uniformRampImage ⟨0, by decide⟩ ≠ uniformRampImage ⟨1, by decide⟩ := by
  intro h
  have hval := congrArg (fun p ↦ (BitString.equivFin 8 p).val) h
  simp only [uniformRampImage, Equiv.apply_symm_apply] at hval
  omega

/-- Concrete intended-domain witness attaining the exact maximum entropy `8` (`main.tex:578`)
on the `16 × 16` image `uniformRampImage`. -/
theorem witness_uniformRampImage_entropy_eight :
    imageEntropy uniformRampImage = 8 := by
  refine imageEntropy_eq_eight_of_uniform uniformRampImage ?_
  refine pixelPMF_eq_uniform_of_bijective uniformRampImage ?_
  constructor
  · intro i j hij
    have hval := congrArg (fun p ↦ (BitString.equivFin 8 p).val) hij
    simp only [uniformRampImage, Equiv.apply_symm_apply] at hval
    exact Fin.ext hval
  · intro p
    refine ⟨⟨(BitString.equivFin 8 p).val, (BitString.equivFin 8 p).isLt⟩, ?_⟩
    simp only [uniformRampImage, Fin.eta, Equiv.symm_apply_apply]

/-! ### Concrete Non-Degenerate Encryption Configuration & Full Round-Trip Witness -/

/-- Concrete nonzero 512-bit primary key (bit `0` set to `true`, all other bits `false`). -/
def samplePrimaryKey : Block512 :=
  fun i ↦ decide (i.val = 0)

/-- `samplePrimaryKey` is nonzero. -/
theorem samplePrimaryKey_ne_zero : samplePrimaryKey ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by decide⟩
  simp only [samplePrimaryKey, Pi.zero_apply] at h0
  exact Bool.noConfusion h0

/-- Concrete keyed 128-bit block permutation (key XOR followed by 1-bit cyclic rotation)
modeling a non-trivial invertible block cipher. -/
def sampleAes (k : Block128) : Equiv.Perm Block128 :=
  (Equiv.addRight k).trans
    (Equiv.arrowCongr (Equiv.addRight (1 : Fin 128)) (Equiv.refl Bool))

/-- Concrete 5-point output discretization grid `{0, 1/4, 1/2, 3/4, 1}` in `[0, 1]`. -/
noncomputable def sampleOutputGrid : OutputGrid 5 where
  pts i := (i.val : ℝ) / 4
  mem_Icc i := by
    have hi : i.val ≤ 4 := Nat.lt_succ_iff.mp i.isLt
    have hi' : (i.val : ℝ) ≤ 4 := by exact_mod_cast hi
    constructor
    · positivity
    · linarith

/-- Concrete non-degenerate `FIS1` Gaussian Mamdani controller (`main.tex:450-455`). -/
noncomputable def sampleFis1 : FIS1Config 5 where
  entropyLow := ⟨2, 1.5, by norm_num⟩
  entropyHigh := ⟨7.5, 1.0, by norm_num⟩
  secHigh := ⟨80, 20, by norm_num⟩
  sdiveLow := ⟨0.2, 0.2, by norm_num⟩
  sdiveHigh := ⟨0.8, 0.2, by norm_num⟩
  grid := sampleOutputGrid

/-- Concrete non-degenerate `FIS2` Gaussian Mamdani controller (`main.tex:503-509`). -/
noncomputable def sampleFis2 : FIS2Config 5 where
  uaciLow := ⟨10, 10, by norm_num⟩
  uaciHigh := ⟨33.4, 8, by norm_num⟩
  npcrLow := ⟨40, 20, by norm_num⟩
  npcrHigh := ⟨99.6, 5, by norm_num⟩
  secHigh := ⟨80, 20, by norm_num⟩
  ddiveLow := ⟨0.2, 0.2, by norm_num⟩
  ddiveHigh := ⟨0.8, 0.2, by norm_num⟩
  grid := sampleOutputGrid

/-- Concrete non-trivial `EncryptConfig 4 5 5` for `16 × 16` images using chaotic parameter
`μ = 1.9` (`main.tex:267`). -/
noncomputable def sampleEncryptConfig : EncryptConfig 4 5 5 where
  decCfg :=
    { phase1 :=
        { sha512Key := fun k i ↦ k (i + 7)
          muXor := 1.9
          muShuffle := 1.9
          muCross := 1.9
          partnerOf := chaoticPartner
          cutOf := chaoticCut }
      aes := sampleAes
      muAes := 1.9 }
  sha512Image := fun img ↦ flatImageEquivHashBlocks 4 img ⟨0, by decide⟩
  fis1 := sampleFis1
  fis2 := sampleFis2
  sec := 85
  threshold1 := 0.7
  threshold2 := 0.7
  refCipher := xorWithMask (fun _ ↦ (BitString.equivFin 8).symm ⟨1, by decide⟩) uniformRampImage

/-- Unconditional concrete non-degenerate witness of `fullDecrypt_fullEncrypt`,
`fis1Eval_mem_Icc`, and `fis2Eval_mem_Icc` on `uniformRampImage` with nonzero primary key. -/
theorem witness_full_encrypt_decrypt_roundtrip :
    let out := fullEncrypt sampleEncryptConfig samplePrimaryKey uniformRampImage
    fullDecrypt sampleEncryptConfig.decCfg out.2 out.1 = uniformRampImage ∧
      samplePrimaryKey ≠ 0 ∧
      fis1Eval sampleFis1 7.9 85 ∈ Set.Icc (0 : ℝ) 1 ∧
      fis2Eval sampleFis2 33.5 99.7 85 ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨fullDecrypt_fullEncrypt sampleEncryptConfig samplePrimaryKey uniformRampImage,
    samplePrimaryKey_ne_zero,
    fis1Eval_mem_Icc sampleFis1 7.9 85,
    fis2Eval_mem_Icc sampleFis2 33.5 99.7 85⟩

/-- Concrete witness that chained-key `sampleAes` encrypts identical zero plaintext blocks `[0, 0]`
into two distinct ciphertext blocks (`main.tex:79, 234`). -/
theorem witness_aesChain_breaks_uniform :
    let k : Block128 := fun i ↦ decide (i.val = 0)
    ∃ c₀ c₁ : Block128, aesChainEncrypt sampleAes k [0, 0] = [c₀, c₁] ∧ c₀ ≠ c₁ := by
  let k : Block128 := fun i ↦ decide (i.val = 0)
  refine aesChainEncrypt_breaks_uniform_blocks sampleAes k 0 ?_
  intro h
  have h1 := congrFun h ⟨1, by decide⟩
  simp only [sampleAes, Equiv.trans_apply, Equiv.arrowCongr_apply] at h1
  revert h1
  decide

/-! ### Concrete Non-Degenerate Correlation, NPCR–UACI, and XOR-Periodicity Witnesses -/

/-- Concrete positive-variance witness for the Pearson correlation bound `|r_{xy}| ≤ 1`
(`main.tex:712`). -/
theorem witness_pearsonCorr_positive_variance :
    let x : Fin 4 → ℝ := fun i ↦ (i.val : ℝ) * 50
    let y : Fin 4 → ℝ := fun i ↦ (i.val : ℝ) * 30 + 10
    0 < sampleVariance x ∧ 0 < sampleVariance y ∧ |pearsonCorr x y| ≤ 1 := by
  let x : Fin 4 → ℝ := fun i ↦ (i.val : ℝ) * 50
  let y : Fin 4 → ℝ := fun i ↦ (i.val : ℝ) * 30 + 10
  have hx : 0 < sampleVariance x := by
    by_contra h
    have h0 : sampleVariance x = 0 :=
      le_antisymm (not_lt.mp h) (sampleVariance_nonneg x)
    have hconst := (sampleVariance_eq_zero_iff_const x).mp h0 ⟨0, by decide⟩ ⟨1, by decide⟩
    norm_num [x] at hconst
  have hy : 0 < sampleVariance y := by
    by_contra h
    have h0 : sampleVariance y = 0 :=
      le_antisymm (not_lt.mp h) (sampleVariance_nonneg y)
    have hconst := (sampleVariance_eq_zero_iff_const y).mp h0 ⟨0, by decide⟩ ⟨1, by decide⟩
    norm_num [y] at hconst
  exact ⟨hx, hy, abs_pearsonCorr_le_one x y hx hy⟩

/-- Concrete non-degenerate images achieving both sharp bounds `UACI = NPCR / 255` and
`UACI = NPCR = 1`. -/
theorem witness_uaci_sharp_bounds :
    let img0 : FlatImage 4 := fun _ ↦ (BitString.equivFin 8).symm ⟨0, by decide⟩
    let img1 : FlatImage 4 := fun _ ↦ (BitString.equivFin 8).symm ⟨1, by decide⟩
    let img255 : FlatImage 4 := fun _ ↦ (BitString.equivFin 8).symm ⟨255, by decide⟩
    npcr img0 img1 = 1 ∧ uaci img0 img1 = 1 / 255 ∧
      npcr img0 img255 = 1 ∧ uaci img0 img255 = 1 := by
  let img0 : FlatImage 4 := fun _ ↦ (BitString.equivFin 8).symm ⟨0, by decide⟩
  let img1 : FlatImage 4 := fun _ ↦ (BitString.equivFin 8).symm ⟨1, by decide⟩
  let img255 : FlatImage 4 := fun _ ↦ (BitString.equivFin 8).symm ⟨255, by decide⟩
  have h01 : (BitString.equivFin 8).symm ⟨0, by decide⟩ ≠
      (BitString.equivFin 8).symm ⟨1, by decide⟩ := by
    intro h
    have hv := congrArg (fun p ↦ (BitString.equivFin 8 p).val) h
    simp only [Equiv.apply_symm_apply] at hv
    omega
  have h0255 : (BitString.equivFin 8).symm ⟨0, by decide⟩ ≠
      (BitString.equivFin 8).symm ⟨255, by decide⟩ := by
    intro h
    have hv := congrArg (fun p ↦ (BitString.equivFin 8 p).val) h
    simp only [Equiv.apply_symm_apply] at hv
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [npcr_eq_sum]
    simp only [h01, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [uaci_eq_sum]
    simp only [bi2de_equivFin_symm, Nat.cast_zero, Nat.cast_one]
    norm_num
  · rw [npcr_eq_sum]
    simp only [h0255, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [uaci_eq_sum]
    simp only [bi2de_equivFin_symm, Nat.cast_zero, Nat.cast_ofNat]
    norm_num

/-- Concrete nonzero witness of 2-round head-block restoration under `xorHashBlocksEncrypt`. -/
theorem witness_xorHash_two_round_head_restore :
    let h : Block512 := fun i ↦ decide (i.val = 0)
    let b0 : Block512 := fun i ↦ decide (i.val = 1)
    let b1 : Block512 := fun i ↦ decide (i.val = 2)
    h ≠ 0 ∧ b0 ≠ 0 ∧
      ((xorHashBlocksEncrypt h)^[2] [b0, b1])[0]'(by
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
          length_xorHashBlocksEncrypt, List.length_cons, List.length_nil]
        decide) = b0 := by
  refine ⟨?_, ?_, xorHashBlocksEncrypt_two_head _ _ _⟩
  · intro h0
    have hz := congrFun h0 ⟨0, by decide⟩
    simp only [Pi.zero_apply] at hz
    exact Bool.noConfusion hz
  · intro hb
    have hz := congrFun hb ⟨1, by decide⟩
    simp only [Pi.zero_apply] at hz
    exact Bool.noConfusion hz

end Papers.arxiv_2208_07825
