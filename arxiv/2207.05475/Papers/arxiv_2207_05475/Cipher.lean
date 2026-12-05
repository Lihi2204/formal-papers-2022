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

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import Papers.arxiv_2207_05475.DNACoding
public import Papers.arxiv_2207_05475.StandardMap

import CslibFrontier.Languages.Probabilistic.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conservative-Chaos Dynamic DNA Image Cipher (Section 2.3 & Section 3.8)

Formalizes the complete two-part image encryption and decryption algorithm of Patidar and Kaur,
*"A novel conservative chaos driven dynamic DNA coding for image encryption"*
(`arXiv:2207.05475`, `paper.md:148-199`, `552-556`), including:

1. The secret key domain (`SecretKey`) and real-parameter key-space cardinality (`Infinite`),
   together with formal verification of two Section 3.8 key-space arithmetic discrepancies
   (`paper.md:554-555`).
2. Part-I keystream generation (Steps 1–6) under both the literal printed Step 2 formula
   (`paper.md:162-163`, where both `DOTP1` and `DOTP2` use $X_{N+k}$, causing
   `DOTP1 ⊕ DOTP2 = 0` identically) and the repaired Step 2 formula using $(X_{N+k}, Y_{N+k})$
   (`paper.md:159`, proved non-trivial on a concrete valid key).
3. Part-II pixel-wise forward encryption (Steps 7–13, incorporating feed-forward `PIDT`,
   feedback `CIDT`, dynamic `DOTP`, initial DNA block `'ATCG'`, and per-pixel rules
   `RSQ1`–`RSQ4`) and its exact backward decryption algorithm replacing DNA addition by DNA
   subtraction (`paper.md:150, 425`).
4. Bijectivity (`imageCipherEquiv`), instantiation of `Cslib.Crypto.Cipher` with
   `Cslib.Crypto.Cipher.Correct`, universal first-pixel diffusion under any single-pixel
   plaintext perturbation, and sharpness via two-pixel suffix-sum collisions.

## Main definitions

* `Papers.arxiv_2207_05475.SecretKey`: secret key `(x0, y0, K, K1, K2, K3, K4, N)`.
* `Papers.arxiv_2207_05475.Keystream`, `keystreamFromKeyLiteral`, `keystreamFromKeyRepaired`:
  Part-I keystream generators (Steps 1–6).
* `Papers.arxiv_2207_05475.pidt`, `cidt`, `computeDOTP`, `initCipherDNA`: Part-II feed-forward
  and feedback state terms (Steps 7–8, 12).
* `Papers.arxiv_2207_05475.encryptImage`, `decryptImage`, `imageCipherEquiv`: forward
  encryption, backward decryption, and induced bijection on `Fin L → BitVec 8`.
* `Papers.arxiv_2207_05475.dnaImageCipher`, `dnaImageCipherLiteral`: `Cslib.Crypto.Cipher`
  instances on `SecretKey` and `Fin L → BitVec 8`.

## Main results

* `Papers.arxiv_2207_05475.infinite_secretKey`: the real-parameter key space is infinite
  (`paper.md:555`).
* `Papers.arxiv_2207_05475.literal_dotp1_xor_dotp2_eq_zero` and
  `Papers.arxiv_2207_05475.repaired_dotp1_xor_dotp2_nontrivial`: Step 2 typo analysis
  (`paper.md:162-163`).
* `Papers.arxiv_2207_05475.decryptImage_encryptImage`, `encryptImage_decryptImage`,
  `dnaImageCipher_correct`, `dnaImageCipherLiteral_correct`: exact invertibility and cipher
  correctness (`paper.md:150, 425`).
* `Papers.arxiv_2207_05475.universal_first_pixel_diffusion`: any single-pixel plaintext
  perturbation strictly changes the first ciphertext pixel $C_0$.
* `Papers.arxiv_2207_05475.two_pixel_sum_collision_first_pixel`: sharpness of first-pixel
  diffusion under equal suffix sums.
* `Papers.arxiv_2207_05475.keySpace_initCond_printed_lt_one`,
  `Papers.arxiv_2207_05475.card_valid_skip_count`: Section 3.8 key-space discrepancy witnesses
  (`paper.md:554-555`).
-/

public section

namespace Papers.arxiv_2207_05475

open Finset InformationTheory.Coding

/-! ### Secret key and key-space analysis (Section 2.3 & Section 3.8) -/

/-- Secret key of the proposed conservative-chaos dynamic DNA image encryption algorithm
(`paper.md:152, 554-555`): initial conditions `(x0, y0) ∈ (0, 2π)²`, five chaotic standard map
parameters `(K, K1, K2, K3, K4) > 18`, and transient skip count `0 < N < 1000`. -/
@[ext]
structure SecretKey where
  /-- Initial horizontal state coordinate $X_0 \in (0, 2\pi)$. -/
  x0 : ℝ
  /-- Initial vertical state coordinate $Y_0 \in (0, 2\pi)$. -/
  y0 : ℝ
  /-- Standard map parameter $K > 18$ for transient skipping and DOTP generation. -/
  K : ℝ
  /-- Standard map parameter $K_1 > 18$ for generating `RSQ1`. -/
  K1 : ℝ
  /-- Standard map parameter $K_2 > 18$ for generating `RSQ2`. -/
  K2 : ℝ
  /-- Standard map parameter $K_3 > 18$ for generating `RSQ3`. -/
  K3 : ℝ
  /-- Standard map parameter $K_4 > 18$ for generating `RSQ4`. -/
  K4 : ℝ
  /-- Number of initial standard map iterations $0 < N < 1000$ skipped in Step 1. -/
  N : ℕ
  /-- Domain bound $0 < X_0 < 2\pi$. -/
  hx0 : 0 < x0 ∧ x0 < 2 * Real.pi
  /-- Domain bound $0 < Y_0 < 2\pi$. -/
  hy0 : 0 < y0 ∧ y0 < 2 * Real.pi
  /-- Chaos threshold $K > 18$. -/
  hK : 18 < K
  /-- Chaos threshold $K_1 > 18$. -/
  hK1 : 18 < K1
  /-- Chaos threshold $K_2 > 18$. -/
  hK2 : 18 < K2
  /-- Chaos threshold $K_3 > 18$. -/
  hK3 : 18 < K3
  /-- Chaos threshold $K_4 > 18$. -/
  hK4 : 18 < K4
  /-- Transient skip count bound $0 < N < 1000$. -/
  hN : 0 < N ∧ N < 1000

/-- Over real parameters $(K, K_1, K_2, K_3, K_4) > 18$, the secret key space is infinite
(`paper.md:555`). -/
theorem infinite_secretKey : Infinite SecretKey := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine Infinite.of_injective (fun m : ℕ ↦
    { x0 := 1, y0 := 2, K := 19 + (m : ℝ), K1 := 20, K2 := 21, K3 := 22, K4 := 23, N := 1,
      hx0 := ⟨by norm_num, by linarith⟩,
      hy0 := ⟨by norm_num, by linarith⟩,
      hK := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))],
      hK1 := by norm_num, hK2 := by norm_num, hK3 := by norm_num, hK4 := by norm_num,
      hN := ⟨by decide, by decide⟩ }) ?_
  intro m₁ m₂ h
  have hK : (19 : ℝ) + (m₁ : ℝ) = 19 + (m₂ : ℝ) := congrArg SecretKey.K h
  exact Nat.cast_injective (by linarith : (m₁ : ℝ) = (m₂ : ℝ))

/-- Section 3.8 formalization note (`paper.md:554`): the printed initial-condition count
$(2\pi \times 10^{-14})^2$ has a sign typo in the exponent and is strictly less than $1$. -/
theorem keySpace_initCond_printed_lt_one :
    (2 * Real.pi * (10 : ℝ) ^ (-14 : ℤ)) ^ 2 < 1 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpos : 0 ≤ 2 * Real.pi * (10 : ℝ) ^ (-14 : ℤ) := by positivity
  have hlt : 2 * Real.pi * (10 : ℝ) ^ (-14 : ℤ) < 1 := by
    have : (10 : ℝ) ^ (-14 : ℤ) = (1 : ℝ) / 10 ^ 14 := by norm_num
    rw [this]
    linarith
  nlinarith

/-- Section 3.8 intended grid count (`paper.md:554`): with precision $10^{-14}$ on $(0, 2\pi)^2$,
$(2\pi \times 10^{14})^2 > 3.6 \times 10^{29}$. -/
theorem keySpace_initCond_intended_gt :
    (36 : ℝ) * 10 ^ 28 < (2 * Real.pi * (10 : ℝ) ^ (14 : ℤ)) ^ 2 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1 : (6 : ℝ) * 10 ^ 14 < 2 * Real.pi * (10 : ℝ) ^ (14 : ℤ) := by
    have : (10 : ℝ) ^ (14 : ℤ) = (10 : ℝ) ^ 14 := by norm_num
    rw [this]
    linarith
  nlinarith

/-- Section 3.8 formalization note (`paper.md:555`): there are $999$ integers satisfying
$0 < N < 1000$, not $10^3 = 1000$. -/
theorem card_valid_skip_count : (Finset.Ioo 0 1000).card = 999 := by
  simp [Nat.card_Ioo]

/-! ### Part-I keystream generation (Steps 1–6) -/

/-- Part-I keystream for an `L`-pixel image (`L = H × W`): two byte-valued dynamic one-time pixel
streams `dotp1, dotp2` and four dynamic DNA coding/operation rule streams `rsq1`–`rsq4`. -/
@[ext]
structure Keystream (L : ℕ) where
  /-- First chaotic DOTP byte stream `DOTP1` (Step 2). -/
  dotp1 : Fin L → BitVec 8
  /-- Second chaotic DOTP byte stream `DOTP2` (Step 2). -/
  dotp2 : Fin L → BitVec 8
  /-- DNA encoding rule sequence `RSQ1` for `DOTP(i)` (Steps 3, 9). -/
  rsq1 : Fin L → Fin 8
  /-- DNA encoding rule sequence `RSQ2` for `PI(i)` (Steps 4, 10). -/
  rsq2 : Fin L → Fin 8
  /-- DNA addition/subtraction rule sequence `RSQ3` (Steps 5, 11–12). -/
  rsq3 : Fin L → Fin 8
  /-- DNA decoding rule sequence `RSQ4` for `CI(i)` (Steps 6, 13). -/
  rsq4 : Fin L → Fin 8

/-- Literal Part-I keystream generator matching `paper.md:157-170` verbatim, where Step 2 prints
$X_{N+k}$ in both `DOTP1(k)` and `DOTP2(k)`. -/
noncomputable def keystreamFromKeyLiteral (key : SecretKey) (part : ℝ × ℝ → Fin 8) (L : ℕ) :
    Keystream L :=
  let pN := (standardMapMod key.K)^[key.N] (key.x0, key.y0)
  let p1 := (standardMapMod key.K)^[L] pN
  let p2 := (standardMapMod key.K1)^[L] p1
  let p3 := (standardMapMod key.K2)^[L] p2
  let p4 := (standardMapMod key.K3)^[L] p3
  { dotp1 := fun k ↦ quantizeToByte ((standardMapMod key.K)^[k.val + 1] pN).1
    dotp2 := fun k ↦ quantizeToByte ((standardMapMod key.K)^[k.val + 1] pN).1
    rsq1 := prngSequence key.K1 p1 part L
    rsq2 := prngSequence key.K2 p2 part L
    rsq3 := prngSequence key.K3 p3 part L
    rsq4 := prngSequence key.K4 p4 part L }

/-- Repaired Part-I keystream generator using $X_{N+k}$ for `DOTP1(k)` and $Y_{N+k}$ for
`DOTP2(k)`, restoring the prose intent of Step 2 (`paper.md:159`: "all the iterates X and Y are
used in the following way to generate the DOTP1 and DOTP2"). -/
noncomputable def keystreamFromKeyRepaired (key : SecretKey) (part : ℝ × ℝ → Fin 8) (L : ℕ) :
    Keystream L :=
  let pN := (standardMapMod key.K)^[key.N] (key.x0, key.y0)
  let p1 := (standardMapMod key.K)^[L] pN
  let p2 := (standardMapMod key.K1)^[L] p1
  let p3 := (standardMapMod key.K2)^[L] p2
  let p4 := (standardMapMod key.K3)^[L] p3
  { dotp1 := fun k ↦ quantizeToByte ((standardMapMod key.K)^[k.val + 1] pN).1
    dotp2 := fun k ↦ quantizeToByte ((standardMapMod key.K)^[k.val + 1] pN).2
    rsq1 := prngSequence key.K1 p1 part L
    rsq2 := prngSequence key.K2 p2 part L
    rsq3 := prngSequence key.K3 p3 part L
    rsq4 := prngSequence key.K4 p4 part L }

/-- Formalization note on Step 2 (`paper.md:162-163`): under the literal printed formula using
$X_{N+k}$ for both `DOTP1` and `DOTP2`, their XOR in Step 8 vanishes identically for every key
and every pixel index. -/
theorem literal_dotp1_xor_dotp2_eq_zero (key : SecretKey) (part : ℝ × ℝ → Fin 8) (L : ℕ)
    (i : Fin L) :
    (keystreamFromKeyLiteral key part L).dotp1 i ^^^
      (keystreamFromKeyLiteral key part L).dotp2 i = 0 := by
  simp [keystreamFromKeyLiteral]

/-- Under the repaired Step 2 formula using $(X_{N+k}, Y_{N+k})$, `DOTP1 ⊕ DOTP2` is non-trivial:
witnessed symbolically by the valid key $(X_0, Y_0) = (\pi/2, \pi)$, $K = 6\pi > 18$, $N = 1$,
where $(X_2, Y_2) = (\pi/2, 0)$ gives `DOTP1(0) = 64` and `DOTP2(0) = 0`. -/
theorem repaired_dotp1_xor_dotp2_nontrivial :
    ∃ (key : SecretKey) (part : ℝ × ℝ → Fin 8),
      (keystreamFromKeyRepaired key part 1).dotp1 0 ^^^
        (keystreamFromKeyRepaired key part 1).dotp2 0 ≠ 0 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := Real.pi_pos
  let key : SecretKey :=
    { x0 := Real.pi / 2, y0 := Real.pi, K := 6 * Real.pi,
      K1 := 20, K2 := 21, K3 := 22, K4 := 23, N := 1,
      hx0 := ⟨by linarith, by linarith⟩,
      hy0 := ⟨by linarith, by linarith⟩,
      hK := by linarith,
      hK1 := by norm_num, hK2 := by norm_num, hK3 := by norm_num, hK4 := by norm_num,
      hN := ⟨by decide, by decide⟩ }
  refine ⟨key, gridPartition.region, ?_⟩
  have hpN : standardMapMod (6 * Real.pi) (Real.pi / 2, Real.pi) =
      (Real.pi / 2, 3 * Real.pi / 2) := by
    rw [standardMapMod_eq, Real.sin_pi, mul_zero, add_zero,
      modTwoPi_eq_self (by linarith) (by linarith)]
    have hsum : Real.pi / 2 + Real.pi = 3 * Real.pi / 2 := by ring
    rw [hsum, modTwoPi_eq_self (by linarith) (by linarith)]
  have hp1 : standardMapMod (6 * Real.pi) (Real.pi / 2, 3 * Real.pi / 2) =
      (Real.pi / 2, 0) := by
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    have hmod1 : modTwoPi (Real.pi / 2 + 6 * Real.pi * (-1)) = Real.pi / 2 := by
      have hrew : Real.pi / 2 + 6 * Real.pi * (-1) =
          Real.pi / 2 + (-3 : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [hrew, modTwoPi_add_int_mul_two_pi, modTwoPi_eq_self (by linarith) (by linarith)]
    have hmod2 : modTwoPi (Real.pi / 2 + 3 * Real.pi / 2) = 0 := by
      have hrew : Real.pi / 2 + 3 * Real.pi / 2 = 2 * Real.pi := by ring
      rw [hrew, modTwoPi_two_pi]
    rw [standardMapMod_eq, hsin, hmod1, hmod2]
  have hq1 : quantizeToByte (Real.pi / 2) = 64#8 := by
    have hval : Real.pi / 2 / (2 * Real.pi) * 256 = (64 : ℕ) := by
      have hne : Real.pi ≠ 0 := ne_of_gt hpi0
      field_simp [hne]
      norm_num
    exact quantizeToByte_of_eq_nat hval
  have hq2 : quantizeToByte 0 = 0#8 := quantizeToByte_zero
  simp only [keystreamFromKeyRepaired, key, Function.iterate_one, Fin.val_zero, Nat.zero_add,
    hpN, hp1, hq1, hq2]
  decide

/-! ### Part-II pixel-wise dynamic DNA encryption and decryption (Steps 7–13) -/

/-- Fixed initial cipher DNA sequence `'ATCG'` used in Step 12 when encrypting pixel `0`
(`paper.md:194`). -/
def initCipherDNA : DNAWord 4 := ![.A, .T, .C, .G]

/-- Plain-image dependent term $\mathrm{PIDT}(i) = (\sum_{k > i} PI_k) \bmod 256$ (Step 7,
`paper.md:180`), computed natively in the ring `BitVec 8` ($\mathbb{Z}/256\mathbb{Z}$). -/
def pidt {L : ℕ} (P : Fin L → BitVec 8) (i : Fin L) : BitVec 8 :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ i < k), P k

/-- Cipher-image dependent term $\mathrm{CIDT}(i) = (\sum_{k < i} CI_k) \bmod 256$ (Step 7,
`paper.md:181`), computed natively in `BitVec 8`. -/
def cidt {L : ℕ} (C : Fin L → BitVec 8) (i : Fin L) : BitVec 8 :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < i), C k

/-- For the first pixel `i = 0`, `CIDT(0) = 0` (`paper.md:184`). -/
@[simp]
theorem cidt_zero {L : ℕ} (hL : 0 < L) (C : Fin L → BitVec 8) :
    cidt C ⟨0, hL⟩ = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hk
  omega

/-- For the last pixel `i = L - 1`, `PIDT(L - 1) = 0`. -/
@[simp]
theorem pidt_last {L : ℕ} (hL : 0 < L) (P : Fin L → BitVec 8) :
    pidt P ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hk
  omega

/-- Dynamic one-time pixel modification (Step 8, `paper.md:187`):
`DOTP(i) = ((DOTP1(i) ⊕ DOTP2(i)) ⊕ PIDT(i)) ⊕ CIDT(i)`. -/
def computeDOTP {L : ℕ} (ks : Keystream L) (pidtVal cidtVal : BitVec 8) (i : Fin L) : BitVec 8 :=
  ((ks.dotp1 i ^^^ ks.dotp2 i) ^^^ pidtVal) ^^^ cidtVal

/-- Under the literal Step 2 formula, `computeDOTP` collapses to `pidtVal ⊕ cidtVal`, losing all
dependence on `DOTP1` and `DOTP2` (`paper.md:162-163, 187`). -/
theorem computeDOTP_literal_eq_pidt_xor_cidt (key : SecretKey) (part : ℝ × ℝ → Fin 8) (L : ℕ)
    (pidtVal cidtVal : BitVec 8) (i : Fin L) :
    computeDOTP (keystreamFromKeyLiteral key part L) pidtVal cidtVal i =
      pidtVal ^^^ cidtVal := by
  simp [computeDOTP, literal_dotp1_xor_dotp2_eq_zero]

/-- Previous cipher pixel's DNA sequence used in Step 12 (`paper.md:194`): `'ATCG'` for pixel `0`,
and the Step-12 DNA word `encodePixel (ks.rsq4 (i - 1)) (C (i - 1))` for `i > 0`. -/
def prevCipherDNA {L : ℕ} (ks : Keystream L) (C : Fin L → BitVec 8) (i : Fin L) : DNAWord 4 :=
  if h : i.val = 0 then initCipherDNA
  else encodePixel (ks.rsq4 ⟨i.val - 1, by omega⟩) (C ⟨i.val - 1, by omega⟩)

/-- Single-pixel forward DNA encryption step (Steps 8–13, `paper.md:185-196`). -/
def encryptPixelStep {L : ℕ} (ks : Keystream L) (i : Fin L) (pidtVal cidtVal p : BitVec 8)
    (prevDNA : DNAWord 4) : BitVec 8 :=
  let dotpDNA := encodePixel (ks.rsq1 i) (computeDOTP ks pidtVal cidtVal i)
  let plainDNA := encodePixel (ks.rsq2 i) p
  let sum1 := dnaWordAdd (ks.rsq3 i) dotpDNA plainDNA
  let cipherDNA := dnaWordAdd (ks.rsq3 i) sum1 prevDNA
  decodePixel (ks.rsq4 i) cipherDNA

/-- Single-pixel inverse DNA decryption step (`paper.md:150`), replacing DNA addition with DNA
subtraction. -/
def decryptPixelStep {L : ℕ} (ks : Keystream L) (i : Fin L) (pidtVal cidtVal c : BitVec 8)
    (prevDNA : DNAWord 4) : BitVec 8 :=
  let cipherDNA := encodePixel (ks.rsq4 i) c
  let sum1 := dnaWordSub (ks.rsq3 i) cipherDNA prevDNA
  let dotpDNA := encodePixel (ks.rsq1 i) (computeDOTP ks pidtVal cidtVal i)
  let plainDNA := dnaWordSub (ks.rsq3 i) sum1 dotpDNA
  decodePixel (ks.rsq2 i) plainDNA

/-- Pixel-level decryption is a left inverse of pixel-level encryption. -/
@[simp]
theorem decryptPixelStep_encryptPixelStep {L : ℕ} (ks : Keystream L) (i : Fin L)
    (pidtVal cidtVal p : BitVec 8) (prevDNA : DNAWord 4) :
    decryptPixelStep ks i pidtVal cidtVal
      (encryptPixelStep ks i pidtVal cidtVal p prevDNA) prevDNA = p := by
  simp only [encryptPixelStep, decryptPixelStep, encodePixel_decodePixel, dnaWordSub_add_cancel]
  rw [dnaWordAdd_comm, dnaWordSub_add_cancel, decodePixel_encodePixel]

/-- Pixel-level encryption is a right inverse of pixel-level decryption. -/
@[simp]
theorem encryptPixelStep_decryptPixelStep {L : ℕ} (ks : Keystream L) (i : Fin L)
    (pidtVal cidtVal c : BitVec 8) (prevDNA : DNAWord 4) :
    encryptPixelStep ks i pidtVal cidtVal
      (decryptPixelStep ks i pidtVal cidtVal c prevDNA) prevDNA = c := by
  simp only [encryptPixelStep, decryptPixelStep, encodePixel_decodePixel]
  rw [dnaWordAdd_comm (ks.rsq3 i) _ (dnaWordSub _ _ _), dnaWordAdd_sub_cancel,
    dnaWordAdd_sub_cancel, decodePixel_encodePixel]

private def encryptImageAux {L : ℕ} (ks : Keystream L) (P : Fin L → BitVec 8) :
    (m : ℕ) → m < L → BitVec 8
  | m, hm =>
    let cidtVal : BitVec 8 :=
      ∑ k : Fin m, encryptImageAux ks P k.val (Nat.lt_trans k.isLt hm)
    let prevDNA : DNAWord 4 :=
      match m with
      | 0 => initCipherDNA
      | k + 1 => encodePixel (ks.rsq4 ⟨k, Nat.lt_of_succ_lt hm⟩)
          (encryptImageAux ks P k (Nat.lt_of_succ_lt hm))
    encryptPixelStep ks ⟨m, hm⟩ (pidt P ⟨m, hm⟩) cidtVal (P ⟨m, hm⟩) prevDNA

/-- Full Part-II forward image encryption (Steps 7–13, `paper.md:172-197`), iterating sequentially
from pixel `0` to pixel `L - 1`. -/
def encryptImage {L : ℕ} (ks : Keystream L) (P : Fin L → BitVec 8) : Fin L → BitVec 8 :=
  fun i ↦ encryptImageAux ks P i.val i.isLt

private def decryptImageAux {L : ℕ} (ks : Keystream L) (C : Fin L → BitVec 8) :
    (m : ℕ) → m < L → BitVec 8
  | m, hm =>
    let pidtVal : BitVec 8 :=
      ∑ d : Fin (L - 1 - m), decryptImageAux ks C (m + 1 + d.val) (by omega)
    decryptPixelStep ks ⟨m, hm⟩ pidtVal (cidt C ⟨m, hm⟩) (C ⟨m, hm⟩)
      (prevCipherDNA ks C ⟨m, hm⟩)
termination_by m _ => L - m

/-- Full Part-II backward image decryption (`paper.md:150, 425`), recovering plain pixels from
`L - 1` down to `0` using DNA subtraction and reconstructed feed-forward `PIDT` sums. -/
def decryptImage {L : ℕ} (ks : Keystream L) (C : Fin L → BitVec 8) : Fin L → BitVec 8 :=
  fun i ↦ decryptImageAux ks C i.val i.isLt

private lemma sum_prefix_eq_cidt {L : ℕ} (C : Fin L → BitVec 8) (i : Fin L) :
    (∑ k : Fin i.val, C ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩) = cidt C i := by
  unfold cidt
  refine Finset.sum_nbij (fun k : Fin i.val ↦ (⟨k.val, Nat.lt_trans k.isLt i.isLt⟩ : Fin L))
    ?_ ?_ ?_ ?_
  · intro k _
    simp only [mem_filter, mem_univ, true_and]
    exact k.isLt
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  · intro k hk
    simp only [mem_coe, mem_filter, mem_univ, true_and, Fin.lt_def] at hk
    exact ⟨⟨k.val, hk⟩, mem_coe.mpr (mem_univ _), Fin.ext rfl⟩
  · intro _ _; rfl

private lemma sum_suffix_eq_pidt {L : ℕ} (P : Fin L → BitVec 8) (i : Fin L) :
    (∑ d : Fin (L - 1 - i.val), P ⟨i.val + 1 + d.val, by omega⟩) = pidt P i := by
  unfold pidt
  refine Finset.sum_nbij (fun d : Fin (L - 1 - i.val) ↦ (⟨i.val + 1 + d.val, by omega⟩ : Fin L))
    ?_ ?_ ?_ ?_
  · intro d _
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
    omega
  · intro d₁ _ d₂ _ h
    simp only [Fin.ext_iff] at h
    exact Fin.ext (by omega)
  · intro k hk
    simp only [mem_coe, mem_filter, mem_univ, true_and, Fin.lt_def] at hk
    refine ⟨⟨k.val - (i.val + 1), by omega⟩, mem_coe.mpr (mem_univ _), ?_⟩
    apply Fin.ext
    dsimp only
    omega
  · intro _ _; rfl

/-- Exact pixelwise specification of `encryptImage` matching Steps 7–13 (`paper.md:177-196`). -/
theorem encryptImage_apply {L : ℕ} (ks : Keystream L) (P : Fin L → BitVec 8) (i : Fin L) :
    encryptImage ks P i =
      encryptPixelStep ks i (pidt P i) (cidt (encryptImage ks P) i) (P i)
        (prevCipherDNA ks (encryptImage ks P) i) := by
  rcases i with ⟨m, hm⟩
  change encryptImageAux ks P m hm = _
  rw [encryptImageAux.eq_def]
  dsimp only
  have hcidt : (∑ k : Fin m, encryptImageAux ks P k.val (Nat.lt_trans k.isLt hm)) =
      cidt (encryptImage ks P) ⟨m, hm⟩ := sum_prefix_eq_cidt (encryptImage ks P) ⟨m, hm⟩
  rw [hcidt]
  cases m with
  | zero => simp [prevCipherDNA]
  | succ k => simp [prevCipherDNA, encryptImage]

/-- Exact pixelwise specification of `decryptImage` (`paper.md:150`). -/
theorem decryptImage_apply {L : ℕ} (ks : Keystream L) (C : Fin L → BitVec 8) (i : Fin L) :
    decryptImage ks C i =
      decryptPixelStep ks i (pidt (decryptImage ks C) i) (cidt C i) (C i)
        (prevCipherDNA ks C i) := by
  rcases i with ⟨m, hm⟩
  change decryptImageAux ks C m hm = _
  rw [decryptImageAux]
  have hpidt : (∑ d : Fin (L - 1 - m), decryptImageAux ks C (m + 1 + d.val) (by omega)) =
      pidt (decryptImage ks C) ⟨m, hm⟩ := sum_suffix_eq_pidt (decryptImage ks C) ⟨m, hm⟩
  rw [hpidt]

/-- Backward decryption exactly recovers every plaintext image encrypted by `encryptImage`
(`paper.md:150, 425`). -/
theorem decryptImage_encryptImage {L : ℕ} (ks : Keystream L) (P : Fin L → BitVec 8) :
    decryptImage ks (encryptImage ks P) = P := by
  suffices h : ∀ d : ℕ, ∀ i : Fin L, L - 1 - i.val = d →
      decryptImage ks (encryptImage ks P) i = P i by
    funext i
    exact h (L - 1 - i.val) i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hd
    have hpidt : pidt (decryptImage ks (encryptImage ks P)) i = pidt P i := by
      unfold pidt
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hk
      exact ih (L - 1 - k.val) (by omega) k rfl
    rw [decryptImage_apply, hpidt, encryptImage_apply, decryptPixelStep_encryptPixelStep]

/-- Forward encryption is a right inverse of backward decryption on all ciphertexts. -/
theorem encryptImage_decryptImage {L : ℕ} (ks : Keystream L) (C : Fin L → BitVec 8) :
    encryptImage ks (decryptImage ks C) = C := by
  suffices h : ∀ m : ℕ, ∀ (hm : m < L),
      encryptImage ks (decryptImage ks C) ⟨m, hm⟩ = C ⟨m, hm⟩ by
    funext ⟨m, hm⟩
    exact h m hm
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let i : Fin L := ⟨m, hm⟩
    have hcidt : cidt (encryptImage ks (decryptImage ks C)) i = cidt C i := by
      unfold cidt
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def, i] at hk
      exact ih k.val hk k.isLt
    have hprev : prevCipherDNA ks (encryptImage ks (decryptImage ks C)) i =
        prevCipherDNA ks C i := by
      unfold prevCipherDNA
      split_ifs with h0
      · rfl
      · dsimp only [i] at h0
        congr 1
        exact ih (m - 1) (by omega) (by omega)
    rw [encryptImage_apply, hcidt, hprev, decryptImage_apply, encryptPixelStep_decryptPixelStep]

/-- For every keystream `ks`, `encryptImage ks` is an exact bijection on `Fin L → BitVec 8`. -/
def imageCipherEquiv {L : ℕ} (ks : Keystream L) : (Fin L → BitVec 8) ≃ (Fin L → BitVec 8) where
  toFun := encryptImage ks
  invFun := decryptImage ks
  left_inv := decryptImage_encryptImage ks
  right_inv := encryptImage_decryptImage ks

/-- The conservative-chaos dynamic DNA image cipher (using the repaired Step 2 keystream)
packaged as a `Cslib.Crypto.Cipher`. -/
noncomputable def dnaImageCipher (part : ℝ × ℝ → Fin 8) (L : ℕ) :
    Cslib.Crypto.Cipher SecretKey (Fin L → BitVec 8) (Fin L → BitVec 8) where
  encrypt k P := pure (encryptImage (keystreamFromKeyRepaired k part L) P)
  decrypt k C := some (decryptImage (keystreamFromKeyRepaired k part L) C)

/-- The conservative-chaos dynamic DNA image cipher (using the literal Step 2 keystream)
packaged as a `Cslib.Crypto.Cipher`. -/
noncomputable def dnaImageCipherLiteral (part : ℝ × ℝ → Fin 8) (L : ℕ) :
    Cslib.Crypto.Cipher SecretKey (Fin L → BitVec 8) (Fin L → BitVec 8) where
  encrypt k P := pure (encryptImage (keystreamFromKeyLiteral k part L) P)
  decrypt k C := some (decryptImage (keystreamFromKeyLiteral k part L) C)

/-- Exact correctness (`Cslib.Crypto.Cipher.Correct`) of `dnaImageCipher`. -/
theorem dnaImageCipher_correct (part : ℝ × ℝ → Fin 8) (L : ℕ) :
    (dnaImageCipher part L).Correct := by
  intro k P C hC
  simp only [dnaImageCipher, Cslib.ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hC
  subst hC
  simp [dnaImageCipher, decryptImage_encryptImage]

/-- Exact correctness (`Cslib.Crypto.Cipher.Correct`) of `dnaImageCipherLiteral`. -/
theorem dnaImageCipherLiteral_correct (part : ℝ × ℝ → Fin 8) (L : ℕ) :
    (dnaImageCipherLiteral part L).Correct := by
  intro k P C hC
  simp only [dnaImageCipherLiteral, Cslib.ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hC
  subst hC
  simp [dnaImageCipherLiteral, decryptImage_encryptImage]

/-! ### Feed-forward plaintext diffusion and sharpness theorems -/

private lemma xor_right_cancel {w : ℕ} {a b c : BitVec w} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 := congrArg (· ^^^ c) h
  simpa [BitVec.xor_assoc] using h1

private lemma xor_left_cancel {w : ℕ} {a b c : BitVec w} (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [BitVec.xor_comm c a, BitVec.xor_comm c b] at h
  exact xor_right_cancel h

/-- **Universal first-pixel diffusion**: for any keystream and any two plain images differing at
exactly one pixel `j`, their ciphertexts strictly differ at the very first pixel `0`. This is a
direct mathematical consequence of the feed-forward `PIDT` mechanism (`paper.md:180, 189`). -/
theorem universal_first_pixel_diffusion {L : ℕ} (hL : 0 < L) (ks : Keystream L)
    (P P' : Fin L → BitVec 8) (j : Fin L) (hdiff : P j ≠ P' j)
    (heq : ∀ k : Fin L, k ≠ j → P k = P' k) :
    encryptImage ks P ⟨0, hL⟩ ≠ encryptImage ks P' ⟨0, hL⟩ := by
  intro hC
  rw [encryptImage_apply, encryptImage_apply] at hC
  simp only [cidt_zero, prevCipherDNA, dite_true, encryptPixelStep] at hC
  have h1 := (decodePixel (ks.rsq4 ⟨0, hL⟩)).injective hC
  have h2 := dnaWordAdd_right_cancel (ks.rsq3 ⟨0, hL⟩) h1
  by_cases hj : j = ⟨0, hL⟩
  · subst hj
    have hpidt : pidt P ⟨0, hL⟩ = pidt P' ⟨0, hL⟩ := by
      unfold pidt
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hk
      exact heq k (ne_of_gt hk)
    rw [hpidt] at h2
    have h3 := dnaWordAdd_left_cancel (ks.rsq3 ⟨0, hL⟩) h2
    exact hdiff ((encodePixel (ks.rsq2 ⟨0, hL⟩)).injective h3)
  · have h0 : P ⟨0, hL⟩ = P' ⟨0, hL⟩ := heq ⟨0, hL⟩ (Ne.symm hj)
    rw [h0] at h2
    have h3 := dnaWordAdd_right_cancel (ks.rsq3 ⟨0, hL⟩) h2
    have h4 := (encodePixel (ks.rsq1 ⟨0, hL⟩)).injective h3
    simp only [computeDOTP] at h4
    have hpidt : pidt P ⟨0, hL⟩ = pidt P' ⟨0, hL⟩ :=
      xor_left_cancel (xor_right_cancel h4)
    have hjpos : (⟨0, hL⟩ : Fin L) < j := by
      rw [Fin.lt_def]
      dsimp only
      have hne : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      omega
    have hjmem : j ∈ Finset.univ.filter (fun k : Fin L ↦ (⟨0, hL⟩ : Fin L) < k) := by
      simp [hjpos]
    have hsum1 := Finset.add_sum_erase _ P hjmem
    have hsum2 := Finset.add_sum_erase _ P' hjmem
    have herase : ∑ x ∈ (Finset.univ.filter (fun k : Fin L ↦ (⟨0, hL⟩ : Fin L) < k)).erase j, P x =
        ∑ x ∈ (Finset.univ.filter (fun k : Fin L ↦ (⟨0, hL⟩ : Fin L) < k)).erase j, P' x := by
      refine Finset.sum_congr rfl fun x hx ↦ heq x (mem_erase.mp hx).1
    have hPe : P j + ∑ x ∈ (Finset.univ.filter (fun k : Fin L ↦ (⟨0, hL⟩ : Fin L) < k)).erase j,
        P x = P' j + ∑ x ∈ (Finset.univ.filter (fun k : Fin L ↦ (⟨0, hL⟩ : Fin L) < k)).erase j,
        P' x := hsum1.trans (hpidt.trans hsum2.symm)
    rw [herase] at hPe
    exact hdiff (add_right_cancel hPe)

/-- **Sharpness of first-pixel diffusion**: if two plain images agree on pixel `0` and have equal
mod-256 suffix sums `pidt P 0 = pidt P' 0`, then their first ciphertext pixels coincide even when
the images differ at multiple later positions. -/
theorem two_pixel_sum_collision_first_pixel {L : ℕ} (hL : 0 < L) (ks : Keystream L)
    (P P' : Fin L → BitVec 8) (h0 : P ⟨0, hL⟩ = P' ⟨0, hL⟩)
    (hsum : pidt P ⟨0, hL⟩ = pidt P' ⟨0, hL⟩) :
    encryptImage ks P ⟨0, hL⟩ = encryptImage ks P' ⟨0, hL⟩ := by
  rw [encryptImage_apply, encryptImage_apply]
  simp only [cidt_zero, prevCipherDNA, dite_true, h0, hsum]

end Papers.arxiv_2207_05475
