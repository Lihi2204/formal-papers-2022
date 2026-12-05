module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinod Patidar, Gurpreet Kaur, "A novel
   conservative chaos driven dynamic DNA coding for image encryption", arXiv:2207.05475,
   https://arxiv.org/abs/2207.05475, DOI: https://doi.org/10.3389/fams.2022.1100839. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05475.Cipher
public import Papers.arxiv_2207_05475.Metrics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses and Benchmark Verifications

Provides unconditional, non-degenerate intended-domain witnesses for all paper-local structures,
predicates, and headline theorems of `Papers.arxiv_2207_05475`:

1. A concrete valid `SecretKey` (`sampleSecretKey`) and 8-region `EqualAreaPartition`
   (`gridPartition`) jointly witnessing exact cipher round-trip inversion and universal
   first-pixel diffusion on a non-constant 4-pixel (`2 × 2`) image.
2. A concrete 256-pixel (`16 × 16`) uniform image (`uniformImage256`) jointly witnessing
   `IsUniformHistogram`, `globalEntropy = 8`, `chiSquareHist = 0`, `histVar = 0`, and
   `repairedDI = 0`.
3. The paper's `200 × 200` (`40,000`-pixel) `AllBlack` benchmark image (`allBlack200`),
   matching Table 5 (`χ² = 10,200,000`), Table 11 (`H = 0`), and witnessing the Section 3.1(ii)
   discrepancy between `literalDI = 0` and `repairedDI = 255 / 128 > 0`.
4. A concrete 2-block `2 × 2` image (`sampleBlocks`) witnessing strict separation
   `localEntropy < globalEntropy`.

## Main definitions

* `Papers.arxiv_2207_05475.sampleSecretKey`: concrete valid `SecretKey`.
* `Papers.arxiv_2207_05475.samplePlain`, `samplePlainPerturbed`: non-constant 4-pixel images
  differing at pixel `2`.
* `Papers.arxiv_2207_05475.uniformImage256`: 256-pixel image realizing every 8-bit intensity
  once.
* `Papers.arxiv_2207_05475.allBlack200`: `200 × 200` `AllBlack` benchmark image.

## Main results

* `Papers.arxiv_2207_05475.witness_cipher_roundtrip_and_diffusion`: joint non-vacuity witness
  for `SecretKey`, `EqualAreaPartition`, `encryptImage`/`decryptImage`, and first-pixel diffusion.
* `Papers.arxiv_2207_05475.witness_uniformImage256`: joint witness for `IsUniformHistogram`,
  maximum entropy `8`, and zero uniformity deviations.
* `Papers.arxiv_2207_05475.witness_allBlack200_benchmarks`: Table 5/11 exact match and
  Section 3.1(ii) `literalDI` vs. `repairedDI` separation.
* `Papers.arxiv_2207_05475.witness_local_lt_global_entropy`: strict separation between local
  and global entropy on a concrete partitioned 4-pixel image.
-/

public section

namespace Papers.arxiv_2207_05475

open Finset

/-! ### Concrete secret key, 2 × 2 cipher round-trip, and diffusion witness -/

/-- Concrete valid `SecretKey`: $(X_0, Y_0) = (\pi/2, \pi)$, $K = 6\pi > 18$,
$(K_1, K_2, K_3, K_4) = (20, 21, 22, 23)$, and $N = 1$. -/
noncomputable def sampleSecretKey : SecretKey where
  x0 := Real.pi / 2
  y0 := Real.pi
  K := 6 * Real.pi
  K1 := 20
  K2 := 21
  K3 := 22
  K4 := 23
  N := 1
  hx0 := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  hy0 := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  hK := by linarith [Real.pi_gt_three]
  hK1 := by norm_num
  hK2 := by norm_num
  hK3 := by norm_num
  hK4 := by norm_num
  hN := ⟨by decide, by decide⟩

/-- Non-constant 4-pixel (`2 × 2`) grayscale plain image `[12, 85, 170, 243]`. -/
def samplePlain : Fin 4 → BitVec 8 := ![12#8, 85#8, 170#8, 243#8]

/-- Single-pixel perturbation of `samplePlain` differing only at index `2` (`170 → 171`). -/
def samplePlainPerturbed : Fin 4 → BitVec 8 := ![12#8, 85#8, 171#8, 243#8]

/-- Joint non-vacuity witness for `SecretKey`, `EqualAreaPartition`, exact decryption recovery,
and universal first-pixel diffusion on a non-constant 4-pixel image. -/
theorem witness_cipher_roundtrip_and_diffusion :
    let ks := keystreamFromKeyRepaired sampleSecretKey gridPartition.region 4
    decryptImage ks (encryptImage ks samplePlain) = samplePlain ∧
      encryptImage ks samplePlain 0 ≠ encryptImage ks samplePlainPerturbed 0 ∧
      (dnaImageCipher gridPartition.region 4).Correct := by
  refine ⟨decryptImage_encryptImage _ samplePlain, ?_, dnaImageCipher_correct _ 4⟩
  refine universal_first_pixel_diffusion (by decide : 0 < 4) _ samplePlain samplePlainPerturbed 2
    (by decide) ?_
  intro k hk
  fin_cases k
  · rfl
  · rfl
  · exact absurd rfl hk
  · rfl

/-! ### Uniform 256-pixel histogram witness -/

/-- Concrete 256-pixel (`16 × 16`) image containing each 8-bit pixel intensity exactly once. -/
def uniformImage256 : Fin 256 → BitVec 8 := fun i ↦ BitVec.ofNat 8 i.val

/-- Every intensity appears exactly once in `uniformImage256`, so its histogram is perfectly
uniform. -/
theorem uniformImage256_isUniform : IsUniformHistogram uniformImage256 := by
  rw [isUniformHistogram_iff]
  intro v
  have hcount : pixelCount uniformImage256 v = 1 := by
    rw [pixelCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun k : Fin 256 ↦ uniformImage256 k = v) =
        {⟨v.toNat, v.isLt⟩} := by
      ext k
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, uniformImage256]
      constructor
      · intro h
        apply Fin.ext
        have hnat := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt k.isLt] at hnat
        exact hnat
      · intro h
        subst h
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt v.isLt
    rw [hfilt, Finset.card_singleton]
  rw [hcount]
  norm_num

/-- Joint non-vacuity witness for `IsUniformHistogram`, maximum Shannon entropy (`8` bits/pixel),
and zero histogram uniformity deviations (`χ² = 0`, `HistVar = 0`, `DI_abs = 0`). -/
theorem witness_uniformImage256 :
    IsUniformHistogram uniformImage256 ∧
      globalEntropy (by decide : 0 < 256) uniformImage256 = 8 ∧
      chiSquareHist uniformImage256 = 0 ∧
      histVar uniformImage256 = 0 ∧
      repairedDI uniformImage256 = 0 := by
  have hu := uniformImage256_isUniform
  exact ⟨hu,
    globalEntropy_uniform (by decide) hu,
    (chiSquareHist_eq_zero_iff (by decide) _).mpr hu,
    (histVar_eq_zero_iff (by decide) _).mpr hu,
    (repairedDI_eq_zero_iff (by decide) _).mpr hu⟩

/-! ### `200 × 200` `AllBlack` benchmark and Section 3.1(ii) `DI` separation witness -/

/-- The `200 × 200` (`40,000`-pixel) `AllBlack` test image used in Section 3 (`paper.md:211`). -/
def allBlack200 : Fin 40000 → BitVec 8 := fun _ ↦ 0#8

/-- Exact benchmark verification on `allBlack200`: matches Table 5 (`χ² = 10,200,000`),
Table 11 (`H = 0`), and exhibits the Section 3.1(ii) discrepancy where `literalDI = 0` while
`repairedDI = 255 / 128 > 0`. -/
theorem witness_allBlack200_benchmarks :
    chiSquareHist allBlack200 = 10200000 ∧
      globalEntropy (by decide : 0 < 40000) allBlack200 = 0 ∧
      literalDI allBlack200 = 0 ∧
      repairedDI allBlack200 = 255 / 128 := by
  have hall : allBlack200 = fun _ : Fin 40000 ↦ 0#8 := rfl
  refine ⟨?_, ?_, literalDI_eq_zero _, ?_⟩
  · rw [hall, chiSquareHist_const (by decide : 0 < 40000) 0#8]
    norm_num
  · rw [hall]
    exact globalEntropy_const (by decide) 0#8
  · rw [hall]
    exact repairedDI_const (by decide) 0#8

/-! ### Strict local-vs-global entropy separation witness -/

/-- Two flat 2-pixel blocks `[10, 10]` and `[200, 200]` forming a 4-pixel image with two
equiprobable intensities (`localEntropy = 0`, `globalEntropy > 0`). -/
def sampleBlocks : Fin 2 → Fin 2 → BitVec 8 :=
  ![![10#8, 10#8], ![200#8, 200#8]]

/-- Concrete witness of strict inequality `localEntropy < globalEntropy`. -/
theorem witness_local_lt_global_entropy :
    localEntropy (by decide : 0 < 2) sampleBlocks = 0 ∧
      0 < globalEntropy (by decide : 0 < 2 * 2) (flattenBlocks sampleBlocks) ∧
      localEntropy (by decide : 0 < 2) sampleBlocks <
        globalEntropy (by decide : 0 < 2 * 2) (flattenBlocks sampleBlocks) := by
  have hloc : localEntropy (by decide : 0 < 2) sampleBlocks = 0 := by
    rw [localEntropy_eq_avg]
    have h0 : sampleBlocks 0 = fun _ ↦ 10#8 := by
      funext j; fin_cases j <;> rfl
    have h1 : sampleBlocks 1 = fun _ ↦ 200#8 := by
      funext j; fin_cases j <;> rfl
    rw [Fin.sum_univ_two, h0, h1, globalEntropy_const, globalEntropy_const]
    norm_num
  have hcnt : pixelCount (flattenBlocks sampleBlocks) 10#8 = 2 := by
    rw [pixelCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun k : Fin (2 * 2) ↦ flattenBlocks sampleBlocks k = 10#8) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext k
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, flattenBlocks_apply]
      fin_cases k <;> decide
    rw [hfilt]
    decide
  have hglob : 0 < globalEntropy (by decide : 0 < 2 * 2) (flattenBlocks sampleBlocks) :=
    globalEntropy_pos_of_lt_count (by decide) _ (by rw [hcnt]; decide) (by rw [hcnt]; decide)
  exact ⟨hloc, hglob, by linarith⟩

end Papers.arxiv_2207_05475
