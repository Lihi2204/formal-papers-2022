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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2208_07825.Defs

import Cslib.Probability.PMF
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi

/-!
# Phase 1 Encryption Primitives and Invertibility

This module formalizes Phase 1 of the image encryption algorithm in Shariatzadeh, Rostami, and
Eftekhari, *"An Adaptive Image Encryption Scheme Guided by Fuzzy Models"* (`arXiv:2208.07825`),
comprising:

- Step 3: Bitwise XOR with the tent-map chaotic byte stream (`main.tex:416-422`, Eq. 3).
- Step 4: Chaotic pixel shuffling via ascending-order index sorting (`main.tex:291-297, 424-425`),
  built directly on Mathlib's `Tuple.sort`.
- Step 5: Sequential single-point bitwise genetic crossover and its reverse-order decryption
  (`main.tex:298-315, 427-435`).

## Main definitions

- `tentMask`, `xorWithMask`, `xorWithMaskEquiv`: Step 3 tent-map keystream XOR.
- `shufflePerm`, `pixelShuffle`, `pixelUnshuffle`, `pixelShuffleEquiv`: Step 4 chaotic pixel
  shuffling and reverse shuffling.
- `singlePointCrossover`, `crossoverStep`, `geneticCrossover`, `geneticUncrossover`,
  `chaoticPartner`, `chaoticCut`: Step 5 single-point bitwise crossover and reverse-order
  decryption.
- `Phase1Params`, `phase1Encrypt`, `phase1Decrypt`, `phase1EncScheme`: complete Phase 1 cipher
  and its instantiation as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.

## Main results

- `xorWithMask_involutive`: Step 3 XOR is an exact involution.
- `pixelUnshuffle_pixelShuffle`, `pixelShuffle_pixelUnshuffle`,
  `monotone_tentSeq_comp_shufflePerm`: exact invertibility and sorting monotonicity of Step 4.
- `singlePointCrossover_involutive`, `crossoverStep_involutive`,
  `geneticUncrossover_geneticCrossover`, `geneticCrossover_geneticUncrossover`: exact
  invertibility of Step 5 under reverse-order decryption (`main.tex:314`).
- `phase1Decrypt_phase1Encrypt`, `phase1Encrypt_phase1Decrypt`: full Phase 1 round-trip
  correctness.
-/

public section

namespace Papers.arxiv_2208_07825

open Cslib

/-! ### Step 3: Tent-Map Chaotic XOR (`main.tex:416-422`, Eq. 3) -/

/-- Generates the chaotic byte mask `T = {t_i}` of length `L` from the tent map (`main.tex:420`). -/
noncomputable def tentMask (μ x₀ : ℝ) (L : ℕ) : FlatImage L :=
  fun i ↦ tentByte (tentSeq μ x₀ L i)

/-- Bitwise XOR of every pixel in `img` with the corresponding byte in `mask` (`main.tex:422`). -/
def xorWithMask {L : ℕ} (mask img : FlatImage L) : FlatImage L :=
  fun i ↦ img i + mask i

/-- Pointwise evaluation of `xorWithMask`. -/
@[simp]
theorem xorWithMask_apply {L : ℕ} (mask img : FlatImage L) (i : Fin L) :
    xorWithMask mask img i = img i + mask i := by
  rfl

/-- Applying `xorWithMask mask` twice recovers the original image (involution). -/
theorem xorWithMask_involutive {L : ℕ} (mask : FlatImage L) :
    Function.Involutive (xorWithMask mask) := by
  intro img
  funext i
  exact BitString.add_cancel_right (img i) (mask i)

/-- Self-inverse equivalence induced by `xorWithMask mask`. -/
def xorWithMaskEquiv {L : ℕ} (mask : FlatImage L) : FlatImage L ≃ FlatImage L where
  toFun := xorWithMask mask
  invFun := xorWithMask mask
  left_inv := xorWithMask_involutive mask
  right_inv := xorWithMask_involutive mask

/-! ### Step 4: Pixel Shuffling (`main.tex:291-297, 424-425`) -/

/-- Sorting permutation `I = {i_1, …, i_L}` obtained by sorting the tent-map sequence in ascending
order (`main.tex:296`), using Mathlib's `Tuple.sort`. -/
noncomputable def shufflePerm (μ x₁ : ℝ) (L : ℕ) : Equiv.Perm (Fin L) :=
  Tuple.sort (tentSeq μ x₁ L)

/-- The chaotic sequence reordered by `shufflePerm` is monotone increasing. -/
theorem monotone_tentSeq_comp_shufflePerm (μ x₁ : ℝ) (L : ℕ) :
    Monotone (tentSeq μ x₁ L ∘ shufflePerm μ x₁ L) := by
  exact Tuple.monotone_sort (tentSeq μ x₁ L)

/-- Forward pixel shuffling: places the `σ(k)`-th pixel of `img` at position `k`
(`main.tex:296`). -/
def pixelShuffle {L : ℕ} (σ : Equiv.Perm (Fin L)) (img : FlatImage L) : FlatImage L :=
  fun k ↦ img (σ k)

/-- Reverse pixel shuffling: places the `k`-th pixel of `img` back at position `σ(k)`
(`main.tex:296`). -/
def pixelUnshuffle {L : ℕ} (σ : Equiv.Perm (Fin L)) (img : FlatImage L) : FlatImage L :=
  fun j ↦ img (σ.symm j)

/-- Pointwise evaluation of `pixelShuffle`. -/
@[simp]
theorem pixelShuffle_apply {L : ℕ} (σ : Equiv.Perm (Fin L)) (img : FlatImage L) (k : Fin L) :
    pixelShuffle σ img k = img (σ k) := by
  rfl

/-- Pointwise evaluation of `pixelUnshuffle`. -/
@[simp]
theorem pixelUnshuffle_apply {L : ℕ} (σ : Equiv.Perm (Fin L)) (img : FlatImage L) (j : Fin L) :
    pixelUnshuffle σ img j = img (σ.symm j) := by
  rfl

/-- Reverse shuffling cancels forward pixel shuffling (`main.tex:296`). -/
theorem pixelUnshuffle_pixelShuffle {L : ℕ} (σ : Equiv.Perm (Fin L)) (img : FlatImage L) :
    pixelUnshuffle σ (pixelShuffle σ img) = img := by
  funext j
  simp only [pixelUnshuffle_apply, pixelShuffle_apply, Equiv.apply_symm_apply]

/-- Forward shuffling cancels reverse pixel shuffling. -/
theorem pixelShuffle_pixelUnshuffle {L : ℕ} (σ : Equiv.Perm (Fin L)) (img : FlatImage L) :
    pixelShuffle σ (pixelUnshuffle σ img) = img := by
  funext k
  simp only [pixelShuffle_apply, pixelUnshuffle_apply, Equiv.symm_apply_apply]

/-- Bijection on `FlatImage L` induced by pixel shuffling with permutation `σ`. -/
def pixelShuffleEquiv {L : ℕ} (σ : Equiv.Perm (Fin L)) : FlatImage L ≃ FlatImage L where
  toFun := pixelShuffle σ
  invFun := pixelUnshuffle σ
  left_inv := pixelUnshuffle_pixelShuffle σ
  right_inv := pixelShuffle_pixelUnshuffle σ

/-! ### Step 5: Genetic Crossover Operator (`main.tex:298-315, 427-435`) -/

/-- Single-point bitwise crossover of two 8-bit pixels `(a, b)` at cut position `cut ∈ {0, …, 8}`
(`main.tex:308`): bits strictly below `cut` are kept while bits `≥ cut` are exchanged. -/
def singlePointCrossover (cut : Fin 9) (a b : Pixel) : Pixel × Pixel :=
  (fun bit ↦ if bit.val < cut.val then a bit else b bit,
   fun bit ↦ if bit.val < cut.val then b bit else a bit)

/-- Single-point bitwise crossover is an involution on pixel pairs. -/
theorem singlePointCrossover_involutive (cut : Fin 9) :
    Function.Involutive (fun p : Pixel × Pixel ↦ singlePointCrossover cut p.1 p.2) := by
  intro ⟨a, b⟩
  apply Prod.ext
  · funext bit
    unfold singlePointCrossover
    by_cases h : bit.val < cut.val <;> simp only [h, ↓reduceIte]
  · funext bit
    unfold singlePointCrossover
    by_cases h : bit.val < cut.val <;> simp only [h, ↓reduceIte]

/-- Crossover of a pixel with itself is the identity. -/
theorem singlePointCrossover_self (cut : Fin 9) (a : Pixel) :
    singlePointCrossover cut a a = (a, a) := by
  apply Prod.ext <;>
  · funext bit
    simp only [singlePointCrossover, ite_self]

/-- At cut point `0`, single-point crossover swaps the two pixels completely. -/
theorem singlePointCrossover_zero (a b : Pixel) :
    singlePointCrossover 0 a b = (b, a) := by
  apply Prod.ext <;>
  · funext bit
    unfold singlePointCrossover
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]

/-- At cut point `8 = Fin.last 8`, single-point crossover leaves both pixels unchanged. -/
theorem singlePointCrossover_last (a b : Pixel) :
    singlePointCrossover (Fin.last 8) a b = (a, b) := by
  apply Prod.ext <;>
  · funext bit
    unfold singlePointCrossover
    simp only [Fin.val_last, bit.isLt, ↓reduceIte]

/-- Applies single-point crossover to pixels `k` and `j` of an image (`main.tex:305-308`).
When `k = j`, both pixels coincide so the image is unchanged. -/
def crossoverStep {L : ℕ} (k j : Fin L) (cut : Fin 9) (img : FlatImage L) : FlatImage L :=
  if k = j then
    img
  else
    let swapped := singlePointCrossover cut (img k) (img j)
    fun i ↦ if i = k then swapped.1 else if i = j then swapped.2 else img i

/-- Every single-pixel-pair crossover step is an exact involution, whether `k = j` or `k ≠ j`. -/
theorem crossoverStep_involutive {L : ℕ} (k j : Fin L) (cut : Fin 9) :
    Function.Involutive (crossoverStep k j cut) := by
  intro img
  unfold crossoverStep
  by_cases hkj : k = j
  · simp only [hkj, ↓reduceIte]
  · simp only [hkj, ↓reduceIte]
    have hjk : j ≠ k := Ne.symm hkj
    have hinv := singlePointCrossover_involutive cut (img k, img j)
    have h1 : (singlePointCrossover cut (singlePointCrossover cut (img k) (img j)).1
        (singlePointCrossover cut (img k) (img j)).2).1 = img k := congrArg Prod.fst hinv
    have h2 : (singlePointCrossover cut (singlePointCrossover cut (img k) (img j)).1
        (singlePointCrossover cut (img k) (img j)).2).2 = img j := congrArg Prod.snd hinv
    funext i
    simp only [↓reduceIte, hjk]
    by_cases hik : i = k
    · subst hik
      simpa only [↓reduceIte] using h1
    · by_cases hij : i = j
      · subst hij
        simpa only [hjk, ↓reduceIte] using h2
      · simp only [hik, hij, ↓reduceIte]

private theorem foldl_involutions_reverse {α β : Type*} (step : β → α → α)
    (hinv : ∀ b, Function.Involutive (step b)) (l : List β) (x : α) :
    l.reverse.foldl (fun acc b ↦ step b acc) (l.foldl (fun acc b ↦ step b acc) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [ih (step b x), hinv b x]

/-- Forward genetic crossover sweeps sequentially through pixels `k = 0, …, L - 1`
(`main.tex:305-311`). -/
def geneticCrossover {L : ℕ} (partner : Fin L → Fin L) (cut : Fin L → Fin 9)
    (img : FlatImage L) : FlatImage L :=
  (List.finRange L).foldl (fun acc k ↦ crossoverStep k (partner k) (cut k) acc) img

/-- Reverse genetic crossover applies the same steps in reverse order `k = L - 1, …, 0`
(`main.tex:314`). -/
def geneticUncrossover {L : ℕ} (partner : Fin L → Fin L) (cut : Fin L → Fin 9)
    (img : FlatImage L) : FlatImage L :=
  (List.finRange L).reverse.foldl (fun acc k ↦ crossoverStep k (partner k) (cut k) acc) img

/-- Reverse-order genetic crossover exactly inverts forward genetic crossover (`main.tex:314`). -/
theorem geneticUncrossover_geneticCrossover {L : ℕ} (partner : Fin L → Fin L)
    (cut : Fin L → Fin 9) (img : FlatImage L) :
    geneticUncrossover partner cut (geneticCrossover partner cut img) = img := by
  exact foldl_involutions_reverse (fun k acc ↦ crossoverStep k (partner k) (cut k) acc)
    (fun k ↦ crossoverStep_involutive k (partner k) (cut k)) (List.finRange L) img

/-- Forward genetic crossover also inverts reverse-order genetic crossover. -/
theorem geneticCrossover_geneticUncrossover {L : ℕ} (partner : Fin L → Fin L)
    (cut : Fin L → Fin 9) (img : FlatImage L) :
    geneticCrossover partner cut (geneticUncrossover partner cut img) = img := by
  have h := foldl_involutions_reverse (fun k acc ↦ crossoverStep k (partner k) (cut k) acc)
    (fun k ↦ crossoverStep_involutive k (partner k) (cut k)) (List.finRange L).reverse img
  simpa only [List.reverse_reverse, geneticCrossover, geneticUncrossover] using h

/-- Canonical tent-map partner pixel selector `⌊s_k × 10¹⁴⌋ mod L` for Step 5 (`main.tex:305`). -/
noncomputable def chaoticPartner {L : ℕ} [NeZero L] (seq : Fin L → ℝ) (k : Fin L) : Fin L :=
  ⟨⌊seq k * (10 : ℝ) ^ 14⌋₊ % L, Nat.mod_lt _ (NeZero.pos L)⟩

/-- Canonical tent-map single-point cut position `1 + (⌊s_k × 10¹⁴⌋ mod 7) ∈ {1, …, 7}`
for nontrivial 8-bit crossover (`main.tex:308`). -/
noncomputable def chaoticCut {L : ℕ} (seq : Fin L → ℝ) (k : Fin L) : Fin 9 :=
  ⟨1 + ⌊seq k * (10 : ℝ) ^ 14⌋₊ % 7, by omega⟩

/-! ### Complete Phase 1 Cipher and `Cslib` `EncScheme` Instantiation -/

/-- Parameter configuration for Phase 1 encryption and decryption (`main.tex:393-436`). -/
@[ext]
structure Phase1Params (L : ℕ) where
  /-- SHA-512 hash function applied to the 512-bit primary key (`main.tex:400`). -/
  sha512Key : Block512 → Block512
  /-- Tent-map parameter `μ` used for the Step 3 XOR mask. -/
  muXor : ℝ
  /-- Tent-map parameter `μ_p` used for Step 4 pixel shuffling (`main.tex:296`). -/
  muShuffle : ℝ
  /-- Tent-map parameter `μ` used for Step 5 genetic crossover. -/
  muCross : ℝ
  /-- Partner pixel selector derived from the Step 5 chaotic sequence. -/
  partnerOf : (Fin L → ℝ) → Fin L → Fin L
  /-- Single-point crossover bit-cut selector derived from the Step 5 chaotic sequence. -/
  cutOf : (Fin L → ℝ) → Fin L → Fin 9

/-- Phase 1 encryption (`main.tex:393-436`): derives `(x₀, x₁, x₂)` from `SHA-512(primaryKey)`,
then applies Step 3 (tent-map XOR), Step 4 (pixel shuffling), and Step 5 (genetic crossover). -/
noncomputable def phase1Encrypt {L : ℕ} (params : Phase1Params L) (primaryKey : Block512)
    (img : FlatImage L) : FlatImage L :=
  let sched := deriveKeySchedule (params.sha512Key primaryKey)
  let step3 := xorWithMask (tentMask params.muXor sched.x0 L) img
  let step4 := pixelShuffle (shufflePerm params.muShuffle sched.x1 L) step3
  let seqCross := tentSeq params.muCross sched.x2 L
  geneticCrossover (params.partnerOf seqCross) (params.cutOf seqCross) step4

/-- Phase 1 decryption (`main.tex:523`): inverts Step 5, Step 4, and Step 3 in reverse order
using `(x₀, x₁, x₂)` derived from `SHA-512(primaryKey)`. -/
noncomputable def phase1Decrypt {L : ℕ} (params : Phase1Params L) (primaryKey : Block512)
    (img : FlatImage L) : FlatImage L :=
  let sched := deriveKeySchedule (params.sha512Key primaryKey)
  let seqCross := tentSeq params.muCross sched.x2 L
  let inv5 := geneticUncrossover (params.partnerOf seqCross) (params.cutOf seqCross) img
  let inv4 := pixelUnshuffle (shufflePerm params.muShuffle sched.x1 L) inv5
  xorWithMask (tentMask params.muXor sched.x0 L) inv4

/-- Phase 1 decryption recovers the exact plain image for every primary key and parameter set. -/
theorem phase1Decrypt_phase1Encrypt {L : ℕ} (params : Phase1Params L) (primaryKey : Block512)
    (img : FlatImage L) :
    phase1Decrypt params primaryKey (phase1Encrypt params primaryKey img) = img := by
  unfold phase1Decrypt phase1Encrypt
  simp only [geneticUncrossover_geneticCrossover, pixelUnshuffle_pixelShuffle]
  exact xorWithMask_involutive _ img

/-- Phase 1 encryption recovers the pre-encrypted ciphertext after Phase 1 decryption. -/
theorem phase1Encrypt_phase1Decrypt {L : ℕ} (params : Phase1Params L) (primaryKey : Block512)
    (img : FlatImage L) :
    phase1Encrypt params primaryKey (phase1Decrypt params primaryKey img) = img := by
  unfold phase1Encrypt phase1Decrypt
  dsimp only
  rw [xorWithMask_involutive, pixelShuffle_pixelUnshuffle, geneticCrossover_geneticUncrossover]

/-- Phase 1 packaged as a pure `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` with a
uniformly sampled 512-bit primary key. -/
noncomputable def phase1EncScheme {L : ℕ} (params : Phase1Params L) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (FlatImage L) Block512 (FlatImage L) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure
    (Cslib.Probability.PMF.uniformOfFintype Block512)
    (phase1Encrypt params)
    (phase1Decrypt params)
    (phase1Decrypt_phase1Encrypt params)

end Papers.arxiv_2208_07825
