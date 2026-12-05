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

public import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
public import Papers.arxiv_2208_07825.SecurityMetrics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2 Fuzzy Controllers, AES-Chaos, XOR-by-Hash Dynamics, and Full Decryption Correctness

This module formalizes Phase 2 and the decryption architecture of Shariatzadeh, Rostami, and
Eftekhari, *"An Adaptive Image Encryption Scheme Guided by Fuzzy Models"* (`arXiv:2208.07825`),
Sections 3.1.6, 3.2 (Phase 2), and 3.3:

- **Gaussian Mamdani Fuzzy Inference Systems (`FIS1`, `FIS2`)** (`main.tex:367-385, 450-509`):
  Gaussian membership functions, Mamdani min/max rule evaluation for the 2-rule `FIS1`
  (`Entropy, SEC ↦ S-Dive ∈ [0, 1]`) and 3-rule `FIS2` (`UACI, NPCR, SEC ↦ D-Dive ∈ [0, 1]`),
  and discrete centroid defuzzification proved to stay strictly well-defined and within `[0, 1]`.
- **AES-Chaos Module** (`main.tex:511-516`, Eq. 4): tent-map block permutation composed with
  chained-key 128-bit block encryption (`c_0 = E(K_2, b_0)`, `c_{i+1} = E(c_i, b_{i+1})`),
  exact decryption invertibility, and uniform-block anti-repetition (`main.tex:79, 234`).
- **XOR by Hash Code Module** (`main.tex:518, 448`): formalized directly via
  `Cslib.Crypto.cbcEncryptBlocks id hash` and `Cslib.Crypto.cbcDecryptBlocks id hash`, proving
  exact invertibility for arbitrary round counts and an `𝔽₂`-unipotent periodicity theorem showing
  that `2^k` iterations restore the first `2^k - 1` 512-bit blocks (e.g., 2 rounds restore block 0
  and 16 rounds restore the first 15 blocks), giving an algebraic explanation of the paper's
  observation at `main.tex:448`.
- **Full Two-Phase Adaptive Scheme** (`main.tex:386-526`): Checkpoints 1 and 2, bounded `≤ 15`-
  round loop, 1029-bit decryption key packing, and the main theorem `fullDecrypt_fullEncrypt`
  proving exact plaintext recovery without invoking `FIS1` or `FIS2` during decryption
  (`main.tex:523`).

## Main definitions

- `GaussianMF`, `OutputGrid`, `centroidDefuzz`, `FIS1Config`, `fis1Eval`, `FIS2Config`,
  `fis2Eval`: Gaussian Mamdani fuzzy controllers.
- `aesChainEncrypt`, `aesChainDecrypt`, `aesChaosEncrypt`, `aesChaosDecrypt`: chained-key
  AES-Chaos block encryption and decryption.
- `xorHashBlocksEncrypt`, `xorHashBlocksDecrypt`, `xorHashRound`, `xorHashInvRound`:
  XOR-by-hash chaining built on `Cslib.Crypto.cbcEncryptBlocks`.
- `DecryptConfig`, `EncryptConfig`, `fullEncrypt`, `fullDecrypt`: complete two-phase adaptive
  encryption and key-guided decryption.

## Main results

- `fis1Eval_mem_Icc`, `fis2Eval_mem_Icc`: Mamdani outputs always lie in `[0, 1]`.
- `aesChainDecrypt_aesChainEncrypt`, `aesChaosDecrypt_aesChaosEncrypt`,
  `aesChainEncrypt_breaks_uniform_blocks`.
- `xorHashBlocksDecrypt_xorHashBlocksEncrypt`, `xorHashInvRound_iterate_xorHashRound_iterate`,
  `xorHashBlocksEncrypt_iterate_two_pow_prefix`, `xorHashBlocksEncrypt_two_head`,
  `xorHashBlocksEncrypt_sixteen_prefix`.
- `fullDecrypt_fullEncrypt`, `fullEncrypt_key_components`.
-/

public section

namespace Papers.arxiv_2208_07825

open Cslib

/-! ### Gaussian Mamdani Fuzzy Inference Systems (`main.tex:367-385, 450-509`) -/

/-- A Gaussian membership function `μ(x) = exp(-(x - mean)² / (2 σ²))` with `σ > 0`
(`main.tex:450, 503`). -/
@[ext]
structure GaussianMF where
  /-- Center (mean) of the Gaussian curve. -/
  mean : ℝ
  /-- Standard deviation (width) parameter `σ`. -/
  sigma : ℝ
  /-- Positivity of the width parameter `σ > 0`. -/
  sigma_pos : 0 < sigma

/-- Evaluates a Gaussian membership function at `x ∈ ℝ`. -/
noncomputable def GaussianMF.eval (mf : GaussianMF) (x : ℝ) : ℝ :=
  Real.exp (-((x - mf.mean) ^ 2) / (2 * mf.sigma ^ 2))

/-- Every Gaussian membership value is strictly positive. -/
theorem GaussianMF.eval_pos (mf : GaussianMF) (x : ℝ) : 0 < mf.eval x :=
  Real.exp_pos _

/-- Every Gaussian membership value is at most `1`. -/
theorem GaussianMF.eval_le_one (mf : GaussianMF) (x : ℝ) : mf.eval x ≤ 1 := by
  unfold GaussianMF.eval
  rw [Real.exp_le_one_iff]
  have hden : 0 < 2 * mf.sigma ^ 2 := by
    have hs := mf.sigma_pos
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hden.le

/-- A Gaussian membership function attains its peak value `1` at its mean. -/
theorem GaussianMF.eval_mean (mf : GaussianMF) : mf.eval mf.mean = 1 := by
  simp only [GaussianMF.eval, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero]

/-- Symmetry of a Gaussian membership function about its mean. -/
theorem GaussianMF.eval_symm (mf : GaussianMF) (δ : ℝ) :
    mf.eval (mf.mean - δ) = mf.eval (mf.mean + δ) := by
  unfold GaussianMF.eval
  congr 1
  ring

/-- Continuity of a Gaussian membership function on `ℝ`. -/
@[fun_prop]
theorem GaussianMF.continuous_eval (mf : GaussianMF) : Continuous mf.eval := by
  unfold GaussianMF.eval
  fun_prop

/-- Finite discretization grid of `G` sample points in `[0, 1]` used for centroid defuzzification
(`main.tex:380, 450, 503`). -/
@[ext]
structure OutputGrid (G : ℕ) where
  /-- Sample points in the output universe `[0, 1]`. -/
  pts : Fin G → ℝ
  /-- Every sample point lies in `[0, 1]`. -/
  mem_Icc : ∀ k : Fin G, pts k ∈ Set.Icc (0 : ℝ) 1

/-- Discrete centroid defuzzification `(∑ y_k μ(y_k)) / (∑ μ(y_k))` (`main.tex:380`). -/
noncomputable def centroidDefuzz {G : ℕ} (grid : OutputGrid G) (μ : ℝ → ℝ) : ℝ :=
  (∑ k : Fin G, grid.pts k * μ (grid.pts k)) / (∑ k : Fin G, μ (grid.pts k))

/-- For any strictly positive aggregated membership function `μ` on a nonempty grid in `[0, 1]`,
the centroid defuzzification is strictly well-defined and lies in `[0, 1]`. -/
theorem centroidDefuzz_mem_Icc {G : ℕ} [NeZero G] (grid : OutputGrid G) (μ : ℝ → ℝ)
    (hpos : ∀ y, 0 < μ y) : centroidDefuzz grid μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < ∑ k : Fin G, μ (grid.pts k) :=
    Finset.sum_pos (fun k _ ↦ hpos (grid.pts k)) Finset.univ_nonempty
  unfold centroidDefuzz
  refine ⟨?_, ?_⟩
  · refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) hden.le
    exact mul_nonneg (grid.mem_Icc k).1 (hpos (grid.pts k)).le
  · rw [div_le_one hden]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hle1 : grid.pts k ≤ 1 := (grid.mem_Icc k).2
    have hμ : 0 ≤ μ (grid.pts k) := (hpos (grid.pts k)).le
    nlinarith

/-- Configuration of the two-rule Mamdani fuzzy inference system `FIS1` (`main.tex:450-455`)
computing `S-Dive ∈ [0, 1]` from `(Entropy, SEC)`. -/
@[ext]
structure FIS1Config (G : ℕ) where
  /-- Gaussian membership function for `Entropy is Low`. -/
  entropyLow : GaussianMF
  /-- Gaussian membership function for `Entropy is High`. -/
  entropyHigh : GaussianMF
  /-- Gaussian membership function for `SEC is High`. -/
  secHigh : GaussianMF
  /-- Gaussian membership function for output `S-Dive is Low`. -/
  sdiveLow : GaussianMF
  /-- Gaussian membership function for output `S-Dive is High`. -/
  sdiveHigh : GaussianMF
  /-- Discretization grid on `[0, 1]` for centroid defuzzification. -/
  grid : OutputGrid G

/-- Aggregated Mamdani output membership function for `FIS1` (`main.tex:452-455`):
1. `if Entropy is Low and SEC is High then S-Dive is Low`
2. `if Entropy is High then S-Dive is High`. -/
noncomputable def fis1Agg {G : ℕ} (cfg : FIS1Config G) (entropy sec y : ℝ) : ℝ :=
  let r1 := min (min (cfg.entropyLow.eval entropy) (cfg.secHigh.eval sec)) (cfg.sdiveLow.eval y)
  let r2 := min (cfg.entropyHigh.eval entropy) (cfg.sdiveHigh.eval y)
  max r1 r2

/-- `fis1Agg` is strictly positive everywhere because all Gaussian membership functions are
strictly positive. -/
theorem fis1Agg_pos {G : ℕ} (cfg : FIS1Config G) (entropy sec y : ℝ) :
    0 < fis1Agg cfg entropy sec y := by
  unfold fis1Agg
  dsimp only
  refine lt_max_of_lt_left (lt_min (lt_min ?_ ?_) ?_)
  · exact cfg.entropyLow.eval_pos entropy
  · exact cfg.secHigh.eval_pos sec
  · exact cfg.sdiveLow.eval_pos y

/-- Evaluates `FIS1` to obtain the static diversity indicator `S-Dive` (`main.tex:446, 450`). -/
noncomputable def fis1Eval {G : ℕ} (cfg : FIS1Config G) (entropy sec : ℝ) : ℝ :=
  centroidDefuzz cfg.grid (fis1Agg cfg entropy sec)

/-- The `FIS1` output `S-Dive` always lies in `[0, 1]` (`main.tex:450`). -/
theorem fis1Eval_mem_Icc {G : ℕ} [NeZero G] (cfg : FIS1Config G) (entropy sec : ℝ) :
    fis1Eval cfg entropy sec ∈ Set.Icc (0 : ℝ) 1 :=
  centroidDefuzz_mem_Icc cfg.grid (fis1Agg cfg entropy sec) (fis1Agg_pos cfg entropy sec)

/-- Configuration of the three-rule Mamdani fuzzy inference system `FIS2` (`main.tex:503-509`)
computing `D-Dive ∈ [0, 1]` from `(UACI, NPCR, SEC)`. -/
@[ext]
structure FIS2Config (G : ℕ) where
  /-- Gaussian membership function for `UACI is Low`. -/
  uaciLow : GaussianMF
  /-- Gaussian membership function for `UACI is High`. -/
  uaciHigh : GaussianMF
  /-- Gaussian membership function for `NPCR is Low`. -/
  npcrLow : GaussianMF
  /-- Gaussian membership function for `NPCR is High`. -/
  npcrHigh : GaussianMF
  /-- Gaussian membership function for `SEC is High`. -/
  secHigh : GaussianMF
  /-- Gaussian membership function for output `D-Dive is Low`. -/
  ddiveLow : GaussianMF
  /-- Gaussian membership function for output `D-Dive is High`. -/
  ddiveHigh : GaussianMF
  /-- Discretization grid on `[0, 1]` for centroid defuzzification. -/
  grid : OutputGrid G

/-- Aggregated Mamdani output membership function for `FIS2` (`main.tex:504-508`):
1. `if UACI is Low and SEC is High then D-Dive is Low`
2. `if NPCR is Low and SEC is High then D-Dive is Low`
3. `if UACI is High and NPCR is High then D-Dive is High`. -/
noncomputable def fis2Agg {G : ℕ} (cfg : FIS2Config G) (uaciVal npcrVal sec y : ℝ) : ℝ :=
  let r1 := min (min (cfg.uaciLow.eval uaciVal) (cfg.secHigh.eval sec)) (cfg.ddiveLow.eval y)
  let r2 := min (min (cfg.npcrLow.eval npcrVal) (cfg.secHigh.eval sec)) (cfg.ddiveLow.eval y)
  let r3 := min (min (cfg.uaciHigh.eval uaciVal) (cfg.npcrHigh.eval npcrVal)) (cfg.ddiveHigh.eval y)
  max (max r1 r2) r3

/-- `fis2Agg` is strictly positive everywhere. -/
theorem fis2Agg_pos {G : ℕ} (cfg : FIS2Config G) (uaciVal npcrVal sec y : ℝ) :
    0 < fis2Agg cfg uaciVal npcrVal sec y := by
  unfold fis2Agg
  dsimp only
  refine lt_max_of_lt_left (lt_max_of_lt_left (lt_min (lt_min ?_ ?_) ?_))
  · exact cfg.uaciLow.eval_pos uaciVal
  · exact cfg.secHigh.eval_pos sec
  · exact cfg.ddiveLow.eval_pos y

/-- Evaluates `FIS2` to obtain the dynamic diversity indicator `D-Dive` (`main.tex:448, 503`). -/
noncomputable def fis2Eval {G : ℕ} (cfg : FIS2Config G) (uaciVal npcrVal sec : ℝ) : ℝ :=
  centroidDefuzz cfg.grid (fis2Agg cfg uaciVal npcrVal sec)

/-- The `FIS2` output `D-Dive` always lies in `[0, 1]` (`main.tex:503`). -/
theorem fis2Eval_mem_Icc {G : ℕ} [NeZero G] (cfg : FIS2Config G) (uaciVal npcrVal sec : ℝ) :
    fis2Eval cfg uaciVal npcrVal sec ∈ Set.Icc (0 : ℝ) 1 :=
  centroidDefuzz_mem_Icc cfg.grid (fis2Agg cfg uaciVal npcrVal sec)
    (fis2Agg_pos cfg uaciVal npcrVal sec)

/-! ### AES-Chaos Module (`main.tex:511-516`, Eq. 4) -/

/-- Chained-key 128-bit block encryption (`main.tex:516`): encrypts the first block with key `k`
and uses each encrypted block as the AES key for the next block. -/
def aesChainEncrypt (aes : Block128 → Equiv.Perm Block128) (k : Block128) :
    List Block128 → List Block128
  | [] => []
  | m :: ms =>
    let c := aes k m
    c :: aesChainEncrypt aes c ms

/-- Chained-key 128-bit block decryption (`main.tex:523`): recovers each plaintext block using
either the initial key `k` or the previous ciphertext block. -/
def aesChainDecrypt (aes : Block128 → Equiv.Perm Block128) (k : Block128) :
    List Block128 → List Block128
  | [] => []
  | c :: cs => (aes k).symm c :: aesChainDecrypt aes c cs

/-- `aesChainEncrypt` preserves block-list length. -/
theorem length_aesChainEncrypt (aes : Block128 → Equiv.Perm Block128) (k : Block128)
    (ms : List Block128) : (aesChainEncrypt aes k ms).length = ms.length := by
  induction ms generalizing k with
  | nil => rfl
  | cons m ms ih =>
    simp only [aesChainEncrypt, List.length_cons, ih]

/-- `aesChainDecrypt` preserves block-list length. -/
theorem length_aesChainDecrypt (aes : Block128 → Equiv.Perm Block128) (k : Block128)
    (cs : List Block128) : (aesChainDecrypt aes k cs).length = cs.length := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp only [aesChainDecrypt, List.length_cons, ih]

/-- Exact decryption correctness of the chained-key AES mode (`main.tex:516, 523`). -/
theorem aesChainDecrypt_aesChainEncrypt (aes : Block128 → Equiv.Perm Block128) (k : Block128)
    (ms : List Block128) :
    aesChainDecrypt aes k (aesChainEncrypt aes k ms) = ms := by
  induction ms generalizing k with
  | nil => rfl
  | cons m ms ih =>
    simp only [aesChainEncrypt, aesChainDecrypt, Equiv.symm_apply_apply, ih]

/-- Exact encryption-after-decryption round-trip of the chained-key AES mode. -/
theorem aesChainEncrypt_aesChainDecrypt (aes : Block128 → Equiv.Perm Block128) (k : Block128)
    (cs : List Block128) :
    aesChainEncrypt aes k (aesChainDecrypt aes k cs) = cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp only [aesChainDecrypt, aesChainEncrypt, Equiv.apply_symm_apply, ih]

/-- Chained-key AES breaks ECB identical-block repetition on a uniform image (`main.tex:79, 234`):
if encrypting `m` under the chained key `c₀ = aes k m` differs from `c₀`, then identical adjacent
plaintext blocks `[m, m]` produce distinct ciphertext blocks. -/
theorem aesChainEncrypt_breaks_uniform_blocks (aes : Block128 → Equiv.Perm Block128)
    (k m : Block128) (hdiff : aes (aes k m) m ≠ aes k m) :
    ∃ c₀ c₁ : Block128, aesChainEncrypt aes k [m, m] = [c₀, c₁] ∧ c₀ ≠ c₁ := by
  refine ⟨aes k m, aes (aes k m) m, rfl, Ne.symm hdiff⟩

private def liftListOp {α : Type*} {n : ℕ} (f : List α → List α)
    (hlen : ∀ l, (f l).length = l.length) (v : Fin n → α) : Fin n → α :=
  fun i ↦ (f (List.ofFn v))[i.val]'(by rw [hlen, List.length_ofFn]; exact i.isLt)

private theorem ofFn_liftListOp {α : Type*} {n : ℕ} (f : List α → List α)
    (hlen : ∀ l, (f l).length = l.length) (v : Fin n → α) :
    List.ofFn (liftListOp f hlen v) = f (List.ofFn v) := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_ofFn, hlen, List.length_ofFn]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, liftListOp]

private theorem liftListOp_leftInverse {α : Type*} {n : ℕ} (f g : List α → List α)
    (hf : ∀ l, (f l).length = l.length) (hg : ∀ l, (g l).length = l.length)
    (hinv : ∀ l, g (f l) = l) (v : Fin n → α) :
    liftListOp g hg (liftListOp f hf v) = v := by
  funext i
  change (g (List.ofFn (liftListOp f hf v)))[i.val]'(by
    rw [hg, List.length_ofFn]; exact i.isLt) = v i
  simp only [ofFn_liftListOp, hinv, List.getElem_ofFn]

/-- Full AES-Chaos module encryption on a `(b * 64)`-pixel image (`b * 4` 128-bit blocks,
`main.tex:511-516`): permutes the `4 × 4` blocks by the tent-map sorting permutation seeded with
`x_AES` and applies chained-key AES starting from `phase2Key`. -/
noncomputable def aesChaosEncrypt {b : ℕ} (aes : Block128 → Equiv.Perm Block128) (μAes : ℝ)
    (phase2Key : Block128) (img : FlatImage (b * 64)) : FlatImage (b * 64) :=
  let blocks := flatImageEquivQuadAesBlocks b img
  let σ := shufflePerm μAes (keyToUnitReal phase2Key) (b * 4)
  let permuted := fun i : Fin (b * 4) ↦ blocks (σ i)
  let encrypted :=
    liftListOp (aesChainEncrypt aes phase2Key) (length_aesChainEncrypt aes phase2Key) permuted
  (flatImageEquivQuadAesBlocks b).symm encrypted

/-- Full AES-Chaos module decryption (`main.tex:523`): inverts chained-key AES and undoes the
tent-map block permutation. -/
noncomputable def aesChaosDecrypt {b : ℕ} (aes : Block128 → Equiv.Perm Block128) (μAes : ℝ)
    (phase2Key : Block128) (img : FlatImage (b * 64)) : FlatImage (b * 64) :=
  let blocks := flatImageEquivQuadAesBlocks b img
  let decrypted :=
    liftListOp (aesChainDecrypt aes phase2Key) (length_aesChainDecrypt aes phase2Key) blocks
  let σ := shufflePerm μAes (keyToUnitReal phase2Key) (b * 4)
  let unpermuted := fun j : Fin (b * 4) ↦ decrypted (σ.symm j)
  (flatImageEquivQuadAesBlocks b).symm unpermuted

/-- Exact decryption correctness of the AES-Chaos module (`main.tex:516, 523`). -/
theorem aesChaosDecrypt_aesChaosEncrypt {b : ℕ} (aes : Block128 → Equiv.Perm Block128)
    (μAes : ℝ) (phase2Key : Block128) (img : FlatImage (b * 64)) :
    aesChaosDecrypt aes μAes phase2Key (aesChaosEncrypt aes μAes phase2Key img) = img := by
  unfold aesChaosDecrypt aesChaosEncrypt
  dsimp only
  rw [Equiv.apply_symm_apply]
  have hinv := liftListOp_leftInverse (aesChainEncrypt aes phase2Key)
    (aesChainDecrypt aes phase2Key) (length_aesChainEncrypt aes phase2Key)
    (length_aesChainDecrypt aes phase2Key) (aesChainDecrypt_aesChainEncrypt aes phase2Key)
    (fun i : Fin (b * 4) ↦ flatImageEquivQuadAesBlocks b img
      (shufflePerm μAes (keyToUnitReal phase2Key) (b * 4) i))
  rw [hinv]
  have hback :
      (fun j : Fin (b * 4) ↦
        flatImageEquivQuadAesBlocks b img
          (shufflePerm μAes (keyToUnitReal phase2Key) (b * 4)
            ((shufflePerm μAes (keyToUnitReal phase2Key) (b * 4)).symm j))) =
        flatImageEquivQuadAesBlocks b img := by
    funext j
    simp only [Equiv.apply_symm_apply]
  rw [hback, Equiv.symm_apply_apply]

/-- Exact encryption-after-decryption round-trip of the AES-Chaos module. -/
theorem aesChaosEncrypt_aesChaosDecrypt {b : ℕ} (aes : Block128 → Equiv.Perm Block128)
    (μAes : ℝ) (phase2Key : Block128) (img : FlatImage (b * 64)) :
    aesChaosEncrypt aes μAes phase2Key (aesChaosDecrypt aes μAes phase2Key img) = img := by
  unfold aesChaosEncrypt aesChaosDecrypt
  dsimp only
  rw [Equiv.apply_symm_apply]
  have hback :
      (fun i : Fin (b * 4) ↦
        liftListOp (aesChainDecrypt aes phase2Key) (length_aesChainDecrypt aes phase2Key)
          (flatImageEquivQuadAesBlocks b img)
          ((shufflePerm μAes (keyToUnitReal phase2Key) (b * 4)).symm
            (shufflePerm μAes (keyToUnitReal phase2Key) (b * 4) i))) =
        liftListOp (aesChainDecrypt aes phase2Key) (length_aesChainDecrypt aes phase2Key)
          (flatImageEquivQuadAesBlocks b img) := by
    funext i
    simp only [Equiv.symm_apply_apply]
  rw [hback]
  have hinv := liftListOp_leftInverse (aesChainDecrypt aes phase2Key)
    (aesChainEncrypt aes phase2Key) (length_aesChainDecrypt aes phase2Key)
    (length_aesChainEncrypt aes phase2Key) (aesChainEncrypt_aesChainDecrypt aes phase2Key)
    (flatImageEquivQuadAesBlocks b img)
  rw [hinv, Equiv.symm_apply_apply]

/-! ### XOR by Hash Code Module (`main.tex:518, 448`) via `Cslib.Crypto.cbcEncryptBlocks` -/

/-- One round of the XOR-by-hash-code module (`main.tex:518`) on 512-bit blocks, expressed directly
via upstream `Cslib.Crypto.cbcEncryptBlocks id hash`:
`C_0 = hash ⊕ B_0`, `C_{j+1} = C_j ⊕ B_{j+1}`. -/
def xorHashBlocksEncrypt (hash : Block512) (bs : List Block512) : List Block512 :=
  Cslib.Crypto.cbcEncryptBlocks id hash bs

/-- Exact inverse of one round of the XOR-by-hash-code module (`main.tex:523`), expressed directly
via upstream `Cslib.Crypto.cbcDecryptBlocks id hash`. -/
def xorHashBlocksDecrypt (hash : Block512) (cs : List Block512) : List Block512 :=
  Cslib.Crypto.cbcDecryptBlocks id hash cs

/-- `xorHashBlocksEncrypt` preserves list length. -/
theorem length_xorHashBlocksEncrypt (hash : Block512) (bs : List Block512) :
    (xorHashBlocksEncrypt hash bs).length = bs.length :=
  Cslib.Crypto.length_cbcEncryptBlocks id hash bs

/-- `xorHashBlocksDecrypt` preserves list length. -/
theorem length_xorHashBlocksDecrypt (hash : Block512) (cs : List Block512) :
    (xorHashBlocksDecrypt hash cs).length = cs.length :=
  Cslib.Crypto.length_cbcDecryptBlocks id hash cs

/-- Exact left inverse of one round of XOR-by-hash chaining, directly via
`Cslib.Crypto.cbcDecryptBlocks_cbcEncryptBlocks`. -/
theorem xorHashBlocksDecrypt_xorHashBlocksEncrypt (hash : Block512) (bs : List Block512) :
    xorHashBlocksDecrypt hash (xorHashBlocksEncrypt hash bs) = bs :=
  Cslib.Crypto.cbcDecryptBlocks_cbcEncryptBlocks (fun _ ↦ rfl) hash bs

/-- Exact right inverse of one round of XOR-by-hash chaining, directly via
`Cslib.Crypto.cbcEncryptBlocks_cbcDecryptBlocks`. -/
theorem xorHashBlocksEncrypt_xorHashBlocksDecrypt (hash : Block512) (cs : List Block512) :
    xorHashBlocksEncrypt hash (xorHashBlocksDecrypt hash cs) = cs :=
  Cslib.Crypto.cbcEncryptBlocks_cbcDecryptBlocks (fun _ ↦ rfl) hash cs

/-- One round of XOR-by-hash encryption lifted to a `(b * 64)`-pixel image (`main.tex:518`). -/
def xorHashRound {b : ℕ} (hash : Block512) (img : FlatImage (b * 64)) : FlatImage (b * 64) :=
  let blocks := flatImageEquivHashBlocks b img
  let enc := liftListOp (xorHashBlocksEncrypt hash) (length_xorHashBlocksEncrypt hash) blocks
  (flatImageEquivHashBlocks b).symm enc

/-- One round of XOR-by-hash decryption lifted to a `(b * 64)`-pixel image (`main.tex:523`). -/
def xorHashInvRound {b : ℕ} (hash : Block512) (img : FlatImage (b * 64)) : FlatImage (b * 64) :=
  let blocks := flatImageEquivHashBlocks b img
  let dec := liftListOp (xorHashBlocksDecrypt hash) (length_xorHashBlocksDecrypt hash) blocks
  (flatImageEquivHashBlocks b).symm dec

/-- Single-round image-level invertibility of XOR-by-hash. -/
theorem xorHashInvRound_xorHashRound {b : ℕ} (hash : Block512) (img : FlatImage (b * 64)) :
    xorHashInvRound hash (xorHashRound hash img) = img := by
  unfold xorHashInvRound xorHashRound
  dsimp only
  rw [Equiv.apply_symm_apply]
  rw [liftListOp_leftInverse (xorHashBlocksEncrypt hash) (xorHashBlocksDecrypt hash)
    (length_xorHashBlocksEncrypt hash) (length_xorHashBlocksDecrypt hash)
    (xorHashBlocksDecrypt_xorHashBlocksEncrypt hash)]
  exact Equiv.symm_apply_apply _ _

/-- `r`-round image-level invertibility of XOR-by-hash (`main.tex:448, 523`). -/
theorem xorHashInvRound_iterate_xorHashRound_iterate {b : ℕ} (hash : Block512) (r : ℕ)
    (img : FlatImage (b * 64)) :
    (xorHashInvRound hash)^[r] ((xorHashRound hash)^[r] img) = img := by
  induction r generalizing img with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      xorHashInvRound_xorHashRound, ih]

/-! ### `𝔽₂`-Unipotent Periodicity of Iterated XOR-by-Hash (`main.tex:448`) -/

private def strictLowerXor {m : ℕ} : (Fin m → Block512) →+ (Fin m → Block512) where
  toFun v k := ∑ i ∈ Finset.univ.filter (· < k), v i
  map_zero' := by
    funext k
    simp only [Pi.zero_apply, Finset.sum_const_zero]
  map_add' u v := by
    funext k
    simp only [Pi.add_apply, Finset.sum_add_distrib]

private def prefixXorStep {m : ℕ} (v : Fin m → Block512) : Fin m → Block512 :=
  v + strictLowerXor v

private theorem prefixXorStep_apply {m : ℕ} (v : Fin m → Block512) (k : Fin m) :
    prefixXorStep v k = ∑ i ∈ Finset.univ.filter (· ≤ k), v i := by
  unfold prefixXorStep strictLowerXor
  dsimp only [Pi.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hsplit :
      Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  have hnotmem : k ∉ Finset.univ.filter (· < k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
  rw [hsplit, Finset.sum_insert hnotmem]

private theorem add_self_vec {m : ℕ} (v : Fin m → Block512) : v + v = 0 := by
  funext k
  exact BitString.add_self (v k)

private theorem iterate_two_pow_id_add {m : ℕ} (N : (Fin m → Block512) →+ (Fin m → Block512))
    (k : ℕ) (v : Fin m → Block512) :
    (fun x ↦ x + N x)^[2 ^ k] v = v + N^[2 ^ k] v := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero, Function.iterate_one]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow, Function.iterate_add_apply, ih, ih]
    have hhom : ∀ t (a b : Fin m → Block512), N^[t] (a + b) = N^[t] a + N^[t] b := by
      intro t
      induction t with
      | zero => intro a b; rfl
      | succ t iht =>
        intro a b
        simp only [Function.iterate_succ_apply', iht, map_add]
    rw [hhom, ← add_assoc, add_assoc v, add_self_vec, add_zero, ← Function.iterate_add_apply]

private theorem strictLowerXor_iterate_eq_zero {m : ℕ} (r : ℕ) (v : Fin m → Block512)
    (k : Fin m) (hk : k.val < r) : (strictLowerXor^[r] v) k = 0 := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change ∑ i ∈ Finset.univ.filter (· < k), (strictLowerXor^[r] v) i = 0
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : i < k := (Finset.mem_filter.mp hi).2
    exact ih i (by omega)

private theorem cbcEncryptBlocks_id_getElem (hash : Block512) (bs : List Block512)
    (j : ℕ) (hj : j < bs.length) :
    (Cslib.Crypto.cbcEncryptBlocks id hash bs)[j]'(by
      rw [Cslib.Crypto.length_cbcEncryptBlocks]; exact hj) =
      hash + ∑ i : Fin (j + 1), bs[i.val]'(by omega) := by
  induction bs generalizing hash j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [Cslib.Crypto.cbcEncryptBlocks_cons, id_eq, List.getElem_cons_zero]
      rw [Fin.sum_univ_one]
      rfl
    | succ j =>
      simp only [Cslib.Crypto.cbcEncryptBlocks_cons, id_eq, List.getElem_cons_succ]
      rw [ih (hash + b) j (by simpa using hj)]
      symm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        add_assoc]

private theorem prefixXorStep_cons (hash : Block512) {m : ℕ} (v : Fin m → Block512) :
    prefixXorStep (Fin.cons hash v) =
      Fin.cons hash (fun j : Fin m ↦
        (xorHashBlocksEncrypt hash (List.ofFn v))[j.val]'(by
          rw [length_xorHashBlocksEncrypt, List.length_ofFn]; exact j.isLt)) := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [prefixXorStep_apply]
    have hfilt : Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_zero_iff]
    rw [hfilt, Finset.sum_singleton, Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ, prefixXorStep_apply]
    unfold xorHashBlocksEncrypt
    rw [cbcEncryptBlocks_id_getElem hash (List.ofFn v) j.val
      (by rw [List.length_ofFn]; exact j.isLt)]
    have hsum :
        ∑ i ∈ Finset.univ.filter (· ≤ j.succ), (Fin.cons hash v : Fin (m + 1) → Block512) i =
          hash + ∑ i : Fin (j.val + 1), v ⟨i.val, by omega⟩ := by
      have hsplit :
          Finset.univ.filter (· ≤ j.succ) =
            insert 0 ((Finset.univ.filter (· ≤ j)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext x
        refine Fin.cases ?_ (fun y ↦ ?_) x
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.zero_le, Finset.mem_insert,
            true_or]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_le_succ_iff,
            Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
            Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
      have h0 : (0 : Fin (m + 1)) ∉
          (Finset.univ.filter (· ≤ j)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false, exists_false, not_false_eq_true]
      rw [hsplit, Finset.sum_insert h0, Fin.cons_zero, Finset.sum_map]
      congr 1
      simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
      refine Finset.sum_bij (fun (a : Fin m) (ha : a ∈ Finset.univ.filter (· ≤ j)) ↦
        (⟨a.val, Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2⟩ : Fin (j.val + 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro b _
        refine ⟨⟨b.val, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · intro _ _; rfl
    rw [hsum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [List.getElem_ofFn]

private theorem prefixXorStep_iterate_cons (hash : Block512) {m : ℕ} (v : Fin m → Block512)
    (t : ℕ) :
    prefixXorStep^[t] (Fin.cons hash v) =
      Fin.cons hash (fun j : Fin m ↦
        ((xorHashBlocksEncrypt hash)^[t] (List.ofFn v))[j.val]'(by
          have hlen : ∀ r (l : List Block512),
              ((xorHashBlocksEncrypt hash)^[r] l).length = l.length := by
            intro r
            induction r with
            | zero => intro l; rfl
            | succ r ihr =>
              intro l
              rw [Function.iterate_succ_apply', length_xorHashBlocksEncrypt, ihr]
          rw [hlen, List.length_ofFn]; exact j.isLt)) := by
  induction t with
  | zero =>
    funext k
    refine Fin.cases rfl (fun j ↦ ?_) k
    simp only [Function.iterate_zero, id_eq, Fin.cons_succ, List.getElem_ofFn]
  | succ t iht =>
    rw [Function.iterate_succ_apply', iht, prefixXorStep_cons]
    have hofFn :
        List.ofFn (fun j : Fin m ↦
          ((xorHashBlocksEncrypt hash)^[t] (List.ofFn v))[j.val]'(by
            have hlen : ∀ r (l : List Block512),
                ((xorHashBlocksEncrypt hash)^[r] l).length = l.length := by
              intro r
              induction r with
              | zero => intro l; rfl
              | succ r ihr =>
                intro l
                rw [Function.iterate_succ_apply', length_xorHashBlocksEncrypt, ihr]
            rw [hlen, List.length_ofFn]; exact j.isLt)) =
          (xorHashBlocksEncrypt hash)^[t] (List.ofFn v) := by
      have hlen : ((xorHashBlocksEncrypt hash)^[t] (List.ofFn v)).length = m := by
        have hlen' : ∀ r (l : List Block512),
            ((xorHashBlocksEncrypt hash)^[r] l).length = l.length := by
          intro r
          induction r with
          | zero => intro l; rfl
          | succ r ihr =>
            intro l
            rw [Function.iterate_succ_apply', length_xorHashBlocksEncrypt, ihr]
        rw [hlen', List.length_ofFn]
      refine List.ext_getElem ?_ ?_
      · rw [List.length_ofFn, hlen]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
    funext k
    refine Fin.cases rfl (fun j ↦ ?_) k
    simp only [Fin.cons_succ, Function.iterate_succ_apply', hofFn]

/-- **`𝔽₂`-unipotent prefix-restoration theorem (`main.tex:448`)**: applying `2^k` rounds of the
XOR-by-hash-code chaining module restores the first `2^k - 1` 512-bit blocks identically to their
initial values. -/
theorem xorHashBlocksEncrypt_iterate_two_pow_prefix (hash : Block512) (bs : List Block512)
    (k j : ℕ) (hj : j < bs.length) (hjk : j + 1 < 2 ^ k) :
    ((xorHashBlocksEncrypt hash)^[2 ^ k] bs)[j]'(by
      have hlen : ∀ r (l : List Block512),
          ((xorHashBlocksEncrypt hash)^[r] l).length = l.length := by
        intro r
        induction r with
        | zero => intro l; rfl
        | succ r ihr =>
          intro l
          rw [Function.iterate_succ_apply', length_xorHashBlocksEncrypt, ihr]
      rw [hlen]; exact hj) = bs[j] := by
  let v : Fin bs.length → Block512 := fun i ↦ bs[i.val]
  have hv : List.ofFn v = bs := List.ofFn_getElem (xs := bs)
  have hstep := congrFun (prefixXorStep_iterate_cons hash v (2 ^ k)) (Fin.succ ⟨j, hj⟩)
  have hlin : prefixXorStep^[2 ^ k] (Fin.cons hash v : Fin (bs.length + 1) → Block512)
      (Fin.succ ⟨j, hj⟩) =
      (Fin.cons hash v : Fin (bs.length + 1) → Block512) (Fin.succ ⟨j, hj⟩) := by
    change ((fun x ↦ x + strictLowerXor x)^[2 ^ k]
      (Fin.cons hash v : Fin (bs.length + 1) → Block512)) (Fin.succ ⟨j, hj⟩) = _
    rw [iterate_two_pow_id_add strictLowerXor k (Fin.cons hash v : Fin (bs.length + 1) → Block512),
      Pi.add_apply]
    have hz := strictLowerXor_iterate_eq_zero (2 ^ k)
      (Fin.cons hash v : Fin (bs.length + 1) → Block512) (Fin.succ ⟨j, hj⟩)
      (by simpa only [Fin.val_succ] using hjk)
    rw [hz, add_zero]
  rw [hlin] at hstep
  simp only [Fin.cons_succ, hv, v] at hstep
  exact hstep.symm

/-- Two rounds of XOR-by-hash always restore the first 512-bit block unchanged (`k = 1`). -/
theorem xorHashBlocksEncrypt_two_head (hash : Block512) (b0 : Block512) (bs : List Block512) :
    ((xorHashBlocksEncrypt hash)^[2] (b0 :: bs))[0]'(by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
        length_xorHashBlocksEncrypt, List.length_cons]
      omega) = b0 :=
  xorHashBlocksEncrypt_iterate_two_pow_prefix hash (b0 :: bs) 1 0
    (Nat.zero_lt_succ _) (by decide)

/-- Sixteen rounds of XOR-by-hash restore the first 15 512-bit blocks unchanged (`k = 4`,
explaining the 15-round cap in `main.tex:448`). -/
theorem xorHashBlocksEncrypt_sixteen_prefix (hash : Block512) (bs : List Block512)
    (j : ℕ) (hj : j < bs.length) (hj15 : j < 15) :
    ((xorHashBlocksEncrypt hash)^[16] bs)[j]'(by
      have hlen : ∀ r (l : List Block512),
          ((xorHashBlocksEncrypt hash)^[r] l).length = l.length := by
        intro r
        induction r with
        | zero => intro l; rfl
        | succ r ihr =>
          intro l
          rw [Function.iterate_succ_apply', length_xorHashBlocksEncrypt, ihr]
      rw [hlen]; exact hj) = bs[j] :=
  xorHashBlocksEncrypt_iterate_two_pow_prefix hash bs 4 j hj (by omega)

/-! ### Complete Two-Phase Adaptive Scheme & Decryption Correctness (`main.tex:386-526`) -/

/-- Decryption-side configuration (`main.tex:520-526`). Note that `FIS1`, `FIS2`, `SEC`, and
thresholds `T₁, T₂` do **not** appear here, reflecting Section 3.3 (`main.tex:523`):
*"fuzzy inference systems are no longer used in the decryption process."* -/
@[ext]
structure DecryptConfig (b : ℕ) where
  /-- Phase 1 parameters (SHA-512 key hash, tent parameters, crossover selectors). -/
  phase1 : Phase1Params (b * 64)
  /-- Keyed 128-bit block cipher permutation modeling AES-128 (`main.tex:338-366`). -/
  aes : Block128 → Equiv.Perm Block128
  /-- Tent-map parameter `μ` for AES-Chaos block ordering (`main.tex:515`). -/
  muAes : ℝ

/-- Complete encryption-side configuration (`main.tex:386-519`), adding plain-image hashing,
the fuzzy controllers `FIS1` and `FIS2`, user security level `SEC`, and checkpoints `T₁, T₂`. -/
@[ext]
structure EncryptConfig (b G₁ G₂ : ℕ) where
  /-- Shared cryptographic parameters also used by decryption. -/
  decCfg : DecryptConfig b
  /-- SHA-512 hash function applied to the plain image (Phase 1 Step 1, `main.tex:397`). -/
  sha512Image : FlatImage (b * 64) → Block512
  /-- Checkpoint 1 Mamdani fuzzy inference system `FIS1` (`main.tex:450-455`). -/
  fis1 : FIS1Config G₁
  /-- Checkpoint 2 Mamdani fuzzy inference system `FIS2` (`main.tex:503-509`). -/
  fis2 : FIS2Config G₂
  /-- User-requested security level `SEC ∈ [0, 100]` (`main.tex:446`). -/
  sec : ℝ
  /-- Checkpoint 1 threshold `T₁` deciding whether AES-Chaos runs (`main.tex:446`). -/
  threshold1 : ℝ
  /-- Checkpoint 2 threshold `T₂` controlling the XOR-by-hash loop (`main.tex:448`). -/
  threshold2 : ℝ
  /-- Reference perturbed encrypted image used to compute `NPCR` and `UACI` at Checkpoint 2
  (`main.tex:448, 782`). -/
  refCipher : FlatImage (b * 64)

/-- Bounded Checkpoint 2 loop (`main.tex:448`): repeatedly applies `xorHashRound hash` while
`D-Dive < T₂`, terminating after at most `fuel` iterations. -/
noncomputable def xorHashLoop {b G₁ G₂ : ℕ} (cfg : EncryptConfig b G₁ G₂) (hash : Block512) :
    ℕ → FlatImage (b * 64) → ℕ → FlatImage (b * 64) × ℕ
  | 0, acc, rounds => (acc, rounds)
  | fuel + 1, acc, rounds =>
    let dDive := fis2Eval cfg.fis2 (100 * uaci acc cfg.refCipher)
      (100 * npcr acc cfg.refCipher) cfg.sec
    if dDive < cfg.threshold2 then
      xorHashLoop cfg hash fuel (xorHashRound hash acc) (rounds + 1)
    else
      (acc, rounds)

private theorem xorHashLoop_spec {b G₁ G₂ : ℕ} (cfg : EncryptConfig b G₁ G₂) (hash : Block512)
    (fuel : ℕ) (acc : FlatImage (b * 64)) (rounds : ℕ) :
    let res := xorHashLoop cfg hash fuel acc rounds
    rounds ≤ res.2 ∧ res.2 ≤ rounds + fuel ∧
      res.1 = (xorHashRound hash)^[res.2 - rounds] acc := by
  induction fuel generalizing acc rounds with
  | zero =>
    simp only [xorHashLoop]
    refine ⟨le_refl _, by omega, ?_⟩
    simp only [Nat.sub_self, Function.iterate_zero, id_eq]
  | succ fuel ih =>
    unfold xorHashLoop
    dsimp only
    split_ifs with hlt
    · obtain ⟨hge, hle, heq⟩ := ih (xorHashRound hash acc) (rounds + 1)
      refine ⟨by omega, by omega, ?_⟩
      have hsub : (xorHashLoop cfg hash fuel (xorHashRound hash acc) (rounds + 1)).2 - rounds =
          ((xorHashLoop cfg hash fuel (xorHashRound hash acc) (rounds + 1)).2 - (rounds + 1)) +
            1 := by
        omega
      rw [hsub, Function.iterate_succ_apply]
      exact heq
    · refine ⟨le_refl _, by omega, ?_⟩
      simp only [Nat.sub_self, Function.iterate_zero, id_eq]

/-- Complete two-phase adaptive encryption (`main.tex:386-519`): returns the encrypted image and
the packed 1029-bit decryption key (`DecKeyBits = BitString 1029`). -/
noncomputable def fullEncrypt {b G₁ G₂ : ℕ} [NeZero b] (cfg : EncryptConfig b G₁ G₂)
    (primaryKey : Block512) (img : FlatImage (b * 64)) : FlatImage (b * 64) × DecKeyBits :=
  let _ : NeZero (b * 64) := ⟨Nat.mul_ne_zero (NeZero.ne b) (by decide)⟩
  let imgHash := cfg.sha512Image img
  let sched := deriveKeySchedule (cfg.decCfg.phase1.sha512Key primaryKey)
  let preEnc := phase1Encrypt cfg.decCfg.phase1 primaryKey img
  let sDive := fis1Eval cfg.fis1 (imageEntropy preEnc) cfg.sec
  let aesFlag := decide (sDive < cfg.threshold1)
  let afterAes :=
    if aesFlag then aesChaosEncrypt cfg.decCfg.aes cfg.decCfg.muAes sched.phase2Key preEnc
    else preEnc
  let loopRes := xorHashLoop cfg imgHash 15 afterAes 0
  have hle15 : loopRes.2 ≤ 15 := by
    have hspec := xorHashLoop_spec cfg imgHash 15 afterAes 0
    dsimp only [loopRes]
    omega
  let decKey : DecryptionKey :=
    { primaryKey := primaryKey
      imageHash := imgHash
      aesFlag := aesFlag
      xorRounds := ⟨loopRes.2, by omega⟩ }
  (loopRes.1, decryptionKeyEquiv decKey)

/-- Key-guided decryption (`main.tex:520-526`): unpacks the 1029-bit decryption key and reverses
XOR-by-hash, conditional AES-Chaos, and Phase 1 without invoking `FIS1` or `FIS2`. -/
noncomputable def fullDecrypt {b : ℕ} (cfg : DecryptConfig b) (decKeyBits : DecKeyBits)
    (cipher : FlatImage (b * 64)) : FlatImage (b * 64) :=
  let key := decryptionKeyEquiv.symm decKeyBits
  let sched := deriveKeySchedule (cfg.phase1.sha512Key key.primaryKey)
  let afterHash := (xorHashInvRound key.imageHash)^[key.xorRounds.val] cipher
  let afterAes :=
    if key.aesFlag then aesChaosDecrypt cfg.aes cfg.muAes sched.phase2Key afterHash
    else afterHash
  phase1Decrypt cfg.phase1 key.primaryKey afterAes

/-- **Main Functional Correctness Theorem (`main.tex:386-526`)**: for every valid encryption
configuration, fuzzy rule-base, user security level, 512-bit master key, and plain image,
key-guided decryption recovers the exact plain image without re-invoking `FIS1` or `FIS2`. -/
theorem fullDecrypt_fullEncrypt {b G₁ G₂ : ℕ} [NeZero b] (cfg : EncryptConfig b G₁ G₂)
    (primaryKey : Block512) (img : FlatImage (b * 64)) :
    let out := fullEncrypt cfg primaryKey img
    fullDecrypt cfg.decCfg out.2 out.1 = img := by
  dsimp only
  unfold fullDecrypt fullEncrypt
  dsimp only
  rw [Equiv.symm_apply_apply]
  dsimp only
  have hspec := xorHashLoop_spec cfg (cfg.sha512Image img) 15
    (if decide (fis1Eval cfg.fis1
        (let _ : NeZero (b * 64) := ⟨Nat.mul_ne_zero (NeZero.ne b) (by decide)⟩
        imageEntropy (phase1Encrypt cfg.decCfg.phase1 primaryKey img)) cfg.sec < cfg.threshold1)
      then aesChaosEncrypt cfg.decCfg.aes cfg.decCfg.muAes
        (deriveKeySchedule (cfg.decCfg.phase1.sha512Key primaryKey)).phase2Key
        (phase1Encrypt cfg.decCfg.phase1 primaryKey img)
      else phase1Encrypt cfg.decCfg.phase1 primaryKey img) 0
  have hloopEq := hspec.2.2
  simp only [Nat.sub_zero] at hloopEq
  rw [hloopEq, xorHashInvRound_iterate_xorHashRound_iterate]
  split_ifs with hflag
  · rw [aesChaosDecrypt_aesChaosEncrypt, phase1Decrypt_phase1Encrypt]
  · exact phase1Decrypt_phase1Encrypt cfg.decCfg.phase1 primaryKey img

/-- Unpacking the 1029-bit decryption key returned by `fullEncrypt` yields the exact primary key,
plain-image SHA-512 hash, AES-Chaos flag, and a bounded round count `≤ 15` (`main.tex:521`). -/
theorem fullEncrypt_key_components {b G₁ G₂ : ℕ} [NeZero b] (cfg : EncryptConfig b G₁ G₂)
    (primaryKey : Block512) (img : FlatImage (b * 64)) :
    let key := decryptionKeyEquiv.symm (fullEncrypt cfg primaryKey img).2
    key.primaryKey = primaryKey ∧
      key.imageHash = cfg.sha512Image img ∧
      key.xorRounds.val ≤ 15 := by
  dsimp only
  refine ⟨?_, ?_, Nat.lt_succ_iff.mp (decryptionKeyEquiv.symm
    (fullEncrypt cfg primaryKey img).2).xorRounds.isLt⟩
  · unfold fullEncrypt
    dsimp only
    rw [Equiv.symm_apply_apply]
  · unfold fullEncrypt
    dsimp only
    rw [Equiv.symm_apply_apply]

end Papers.arxiv_2208_07825
