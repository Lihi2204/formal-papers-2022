module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernandez-Hernandez, Simon Cancela,
   Rafael Terris-Gallego, Gonzalo Seco-Granados, José A. López-Salcedo, C. O'Driscoll, J.
   Winkel, A. dalla Chiara, C. Sarto, Vincent Rijmen, Daniel Blonski, Javier de Blas,
   "Semi-Assisted Signal Authentication Based on Galileo ACAS", arXiv:2204.14026v3,
   https://arxiv.org/abs/2204.14026. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14026.Authentication

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Galileo ACAS Integration and Non-Degenerate Witnesses

Connects the cryptographic layer (`AES256.lean`, `Crypto.lean`, Equations (1)–(7)), the E6C
snapshot and pseudorange residual model (`SignalModel.lean`, Equations (8)–(21) and Annex A), and
the statistical authentication check (`Authentication.lean`, Equations (22)–(25)) into a unified
end-to-end theorem, accompanied by unconditional non-degenerate joint witnesses on a concrete
4-satellite Galileo E1B/E6C constellation, concrete FIPS-197 AES-256 (`aes256`), decoded GST
timestamps (`fixedBytesToNatBE gst`), full Annex A pseudorange subtraction, and a 7-factor strictly
positive Gaussian error space.

## Main definitions

* `bitRotate128`, `witnessBlockCipher`: cyclic 7-bit rotation permutation on `BitString 128` used to
  construct a distinct-block ECS witness, and a concrete non-identity keyed 256-bit-key,
  128-bit-block permutation.
* `galileoWitnessPropTimes`, `galileoWitnessErrorVars`: realistic 4-satellite Galileo propagation
  times (`77–97` ms) and strictly positive 7-component error variances.

## Main results

* `acas_end_to_end_pipeline`: unified theorem combining concrete AES-256 CBC RECS/ECS recovery,
  concrete AES-256 OFB randomization containment inside the combined all-satellite snapshot (with
  `gstSec` derived from `gst`), full Annex A pseudorange subtraction `τ_{E6}^k - τ̂_{E6}^k`
  yielding the exact Gaussian residual law, 95%/99.7% confidence bounds, and multi-satellite
  false-rejection union bound via `positionAuthProduct`.
* `aes256_fips197_ne_id`, `witnessBlockCipher_ne_id`: prove concrete FIPS-197 AES-256 and the
  witness block cipher are strictly non-identity.
* `galileo_joint_nonvacuity_witness`: unconditional joint non-vacuity witness inhabiting all
  cryptographic, snapshot-timing, deterministic authentication, and stochastic Gaussian theorems
  on a concrete 4-satellite Galileo E1/E6 scenario.
-/

public section

namespace Papers.arxiv_2204_14026

open Cslib Cslib.Crypto Cslib.BitString MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Unified end-to-end Galileo ACAS theorem -/

private theorem residualRV_eq_terms {Ω : Type*} (f₁ f₆ : ℝ) (ε : Fin 7 → Ω → ℝ) (ω : Ω) :
    residualRV f₁ f₆ ε ω =
      ε 0 ω + ε 1 ω + ε 2 ω * ionoDispersionFactor f₁ f₆ + ε 3 ω - ε 4 ω + ε 5 ω - ε 6 ω := by
  rw [residualRV_eq_sum, Fin.sum_univ_seven]
  change (1 * ε 0 ω + 1 * ε 1 ω + ionoDispersionFactor f₁ f₆ * ε 2 ω + 1 * ε 3 ω +
    (-1) * ε 4 ω + 1 * ε 5 ω + (-1) * ε 6 ω) = _
  ring

/-- **End-to-end Galileo ACAS protocol theorem**: for any `κ`-satellite constellation (`κ ≥ 1`),
any OSNMA key schedule `osnmaKey`, any 32-bit subframe timestamp `gst : FixedBytes 4` (decoded into
seconds as `gstSec := (fixedBytesToNatBE gst : ℝ)`), any RECS epoch `i < M`, physical range and
bias parameters, and per-satellite mutually independent zero-mean Gaussian error components with
strictly positive repaired variance under concrete FIPS-197 AES-256 (`aes256`):
1. Concrete AES-256 CBC RECS decryption recovers every satellite's ECS identically
   (Eqs. (1), (3), (4), (7));
2. Concrete AES-256 OFB randomization yields in-bounds bytes whose narrowed acquisition windows lie
   inside the combined all-satellite snapshot referred to `gstSec` (Eqs. (2), (5), (6), (8)–(14));
3. Composing `rawPseudorangeE6`, `rawPseudorangeE1`, `estimatedPseudorangeE6`, and `timeBiasE1E6`
   via `pseudorangeResidual_eq_annexA` shows every satellite's signed residual
   `τ_{E6}^k - τ̂_{E6}^k` follows `N(0, σ_{auth,corr}^2)` (repaired Eq. (25) & Annex A);
4. Setting `γ_auth = 2 σ_{auth,corr}` (resp. `3 σ_{auth,corr}`) guarantees per-satellite
   authentication probability strictly exceeding `95%` (resp. `99.7%`), and the `κ`-satellite
   position false-rejection probability of `positionAuthProduct τE6 τE6Hat γ` is bounded by the
   sum of per-satellite Komatu tail bounds (Eqs. (22)–(24)). -/
theorem acas_end_to_end_pipeline {κ : ℕ} [NeZero κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    (osnmaKey : ℕ → List Byte) (j slrecs M i : ℕ) (hi : i < M) (gst : FixedBytes 4)
    (ecs : Fin κ → List (BitString 128))
    (svid : Fin κ → Fin 48) (maxDelay : ℕ)
    (δRecs c δtRxE1 hwbHat nChips : ℝ)
    (range δtSatE1 bgdHat iE1Hat tHat : Fin κ → ℝ)
    (εT : Fin κ → Ω → ℝ)
    (ε : Fin κ → Fin 7 → Ω → ℝ) (v : Fin κ → Fin 7 → ℝ≥0)
    (hind : ∀ k : Fin κ, iIndepFun (ε k) P)
    (hgauss : ∀ (k : Fin κ) (r : Fin 7), HasLaw (ε k r) (gaussianReal 0 (v k r)) P)
    (hvpos : ∀ k : Fin κ, repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz (v k) ≠ 0) :
    let key := slrecsDecryptionKey osnmaKey j slrecs
    let iv := acasIVBits gst
    let ofbBlocks := randomizationCiphertext key iv (3 * M)
    let gstSec : ℝ := (fixedBytesToNatBE gst : ℝ)
    let τProp : Fin κ → ℝ := fun k => range k / c
    let δE1E6 : Fin κ → ℝ := fun k =>
      timeBiasE1E6 (bgdHat k) (ionoDiffDelay (iE1Hat k) galileoF1MHz galileoF6MHz) hwbHat
    let τE6 : Fin κ → Ω → ℝ := fun k ω =>
      rawPseudorangeE6 (range k) c δtRxE1 (hwbHat + ε k 0 ω) (δtSatE1 k)
        (bgdHat k + ε k 1 ω) (iE1Hat k) (ε k 2 ω) galileoF1MHz galileoF6MHz
        (tHat k) (εT k ω) (ε k 3 ω) (ε k 5 ω)
    let τE6Hat : Fin κ → Ω → ℝ := fun k ω =>
      estimatedPseudorangeE6
        (rawPseudorangeE1 (range k) c δtRxE1 (δtSatE1 k) (iE1Hat k) (ε k 2 ω)
          (tHat k) (εT k ω) (ε k 4 ω) (ε k 6 ω))
        (δE1E6 k)
    let vAuth : Fin κ → ℝ≥0 := fun k => repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz (v k)
    (∀ k : Fin κ,
      acasDecryptRECS osnmaKey j slrecs gst
        (acasEncryptRECS osnmaKey j slrecs gst (ecs k)) = ecs k) ∧
    (∀ k : Fin κ,
      randBlockIndex i (svid k) < ofbBlocks.length ∧
      let b := randByteAt ofbBlocks i (svid k)
      Set.Ico
          (acqStart (snapshotStart gstSec δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k))
            (randomDelaySeconds b maxDelay))
          (acqEnd (snapshotStart gstSec δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k))
            (randomDelaySeconds b maxDelay) nChips galileoE6ChipRate) ⊆
        Set.Ico
          (allSnapshotStart gstSec δRecs δtRxE1
            (fun m => satPropTerm (τProp m) (δtSatE1 m) (δE1E6 m)))
          (allSnapshotEnd gstSec δRecs δtRxE1 (((8 * maxDelay : ℕ) : ℝ) / 1000) nChips
            galileoE6ChipRate (fun m => satPropTerm (τProp m) (δtSatE1 m) (δE1E6 m)))) ∧
    (∀ k : Fin κ, HasLaw (fun ω => τE6 k ω - τE6Hat k ω) (gaussianReal 0 (vAuth k)) P) ∧
    (∀ k : Fin κ,
      ENNReal.ofReal (95 / 100) <
        P {ω | |τE6 k ω - τE6Hat k ω| ≤ authThreshold 2 √(vAuth k : ℝ)} ∧
      ENNReal.ofReal (997 / 1000) <
        P {ω | |τE6 k ω - τE6Hat k ω| ≤ authThreshold 3 √(vAuth k : ℝ)}) ∧
    (∀ (γ : ℝ) (K : ℝ), 0 ≤ K → (∀ k : Fin κ, authThreshold K √(vAuth k : ℝ) ≤ γ) →
      P {ω | positionAuthProduct (fun k => τE6 k ω) (fun k => τE6Hat k ω) γ = 0} ≤
        (κ : ℝ≥0∞) *
          ENNReal.ofReal (√(2 / Real.pi) * (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2))) := by
  intro key iv ofbBlocks gstSec τProp δE1E6 τE6 τE6Hat vAuth
  have hres : ∀ k ω, τE6 k ω - τE6Hat k ω = residualRV galileoF1MHz galileoF6MHz (ε k) ω := by
    intro k ω
    dsimp only [τE6, τE6Hat, δE1E6]
    rw [pseudorangeResidual_eq_annexA, residualRV_eq_terms]
    ring
  have hlaw : ∀ k : Fin κ,
      HasLaw (fun ω => τE6 k ω - τE6Hat k ω) (gaussianReal 0 (vAuth k)) P := by
    intro k
    have hfun : (fun ω => τE6 k ω - τE6Hat k ω) = residualRV galileoF1MHz galileoF6MHz (ε k) :=
      funext (hres k)
    rw [hfun]
    exact residualRV_hasLaw_gaussianReal galileoF1MHz galileoF6MHz (hind k) (hgauss k)
  refine ⟨fun k => acasDecryptRECS_acasEncryptRECS osnmaKey j slrecs gst (ecs k),
    fun k => ⟨by
        rw [show ofbBlocks.length = 3 * M from length_randomizationCiphertext _ _ _]
        exact randBlockIndex_lt_three_mul hi (svid k),
      cryptoAcqWindow_subset_allSnapshot gstSec δRecs δtRxE1 nChips galileoE6ChipRate
        τProp δtSatE1 δE1E6 k (randByteAt ofbBlocks i (svid k)) maxDelay⟩,
    hlaw,
    fun k => ⟨gaussian_confidence_K2_gt_95pct (hvpos k) (hlaw k),
      gaussian_confidence_K3_gt_997pct (hvpos k) (hlaw k)⟩,
    fun γ K hK hγ => ?_⟩
  have hunion := prob_position_not_authenticated_le_sum (P := P) τE6 τE6Hat γ
  refine hunion.trans ?_
  calc ∑ k : Fin κ, P {ω | γ < |τE6 k ω - τE6Hat k ω|}
      ≤ ∑ k : Fin κ, P {ω | authThreshold K √(vAuth k : ℝ) ≤ |τE6 k ω - τE6Hat k ω|} := by
        refine Finset.sum_le_sum fun k _ => measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact le_trans (hγ k) (le_of_lt hω)
    _ ≤ ∑ _k : Fin κ,
          ENNReal.ofReal (√(2 / Real.pi) * (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2)) :=
        Finset.sum_le_sum fun k _ => gaussianReal_abs_ge_le_komatu (hvpos k) (hlaw k) hK
    _ = (κ : ℝ≥0∞) *
          ENNReal.ofReal (√(2 / Real.pi) * (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2)) := by
        simp [Finset.sum_const, Finset.card_univ]

/-! ### Unconditional non-degenerate intended-domain witnesses -/

/-- Cyclic 7-bit rotation permutation on `BitString 128`. -/
def bitRotate128 : Equiv.Perm (BitString 128) where
  toFun b i := b ⟨(i.val + 7) % 128, Nat.mod_lt _ (by decide)⟩
  invFun b i := b ⟨(i.val + 121) % 128, Nat.mod_lt _ (by decide)⟩
  left_inv b := by
    funext i
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    omega
  right_inv b := by
    funext i
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- Concrete non-identity keyed 256-bit-key, 128-bit-block permutation: cyclic 7-bit rotation
followed by XOR with the folded 256-bit key. -/
def witnessBlockCipher (key : FixedBytes 32) : Equiv.Perm (BitString 128) :=
  let keyBits := fixedBytesToBitString key
  let mask : BitString 128 := fstBits (a := 128) (b := 128) keyBits +
    sndBits (a := 128) (b := 128) keyBits
  { toFun := fun x => bitRotate128 x + mask
    invFun := fun y => bitRotate128.symm (y + mask)
    left_inv := fun x => by simp [BitString.add_cancel_right]
    right_inv := fun y => by simp [BitString.add_cancel_right] }

/-- `witnessBlockCipher key` is strictly non-identity for every 256-bit key `key`. -/
theorem witnessBlockCipher_ne_id (key : FixedBytes 32) :
    witnessBlockCipher key ≠ Equiv.refl (BitString 128) := by
  intro heq
  let e0 : BitString 128 := fun i => decide (i.val = 0)
  have h0 : witnessBlockCipher key 0 = 0 := by
    simpa using congrArg (fun π : Equiv.Perm (BitString 128) => π 0) heq
  have he : witnessBlockCipher key e0 = e0 := by
    simpa using congrArg (fun π : Equiv.Perm (BitString 128) => π e0) heq
  have hmask :
      fstBits (a := 128) (b := 128) (fixedBytesToBitString key) +
        sndBits (a := 128) (b := 128) (fixedBytesToBitString key) = 0 := by
    have hrot0 : bitRotate128 0 = 0 := by
      funext i
      rfl
    simpa [witnessBlockCipher, hrot0] using h0
  have hrot_e0 : bitRotate128 e0 = e0 := by
    simpa [witnessBlockCipher, hmask] using he
  have hcoord := congrFun hrot_e0 ⟨0, by decide⟩
  simp [bitRotate128, e0] at hcoord

/-- Concrete FIPS-197 AES-256 (`aes256`) is strictly non-identity on the Appendix C.3 test key. -/
theorem aes256_fips197_ne_id :
    let key : FixedBytes 32 := listToFixedBytes 32
      [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
       0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
       0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
       0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]
    aes256 key ≠ Equiv.refl (BitString 128) := by
  intro key h
  let pt : FixedBytes 16 := listToFixedBytes 16
    [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
     0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]
  let ct : FixedBytes 16 := listToFixedBytes 16
    [0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf,
     0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89]
  have htv := (aes256_fips197_testVector).1
  have hpt : aes256 key (fixedBytesToBitString pt) = fixedBytesToBitString pt :=
    congrArg (fun π : Equiv.Perm (BitString 128) => π (fixedBytesToBitString pt)) h
  have hct_eq : fixedBytesToBitString ct = fixedBytesToBitString pt := htv.symm.trans hpt
  have hct_bytes : ct = pt := (fixedBytesBitStringEquiv 16).injective
    (by rw [fixedBytesBitStringEquiv_apply, fixedBytesBitStringEquiv_apply]; exact hct_eq)
  have hne : ct ⟨0, by decide⟩ ≠ pt ⟨0, by decide⟩ := by
    simp [ct, pt]
  exact hne (congrArg (fun x : FixedBytes 16 => x ⟨0, by decide⟩) hct_bytes)

/-- Realistic 4-satellite Galileo propagation times in `[77 ms, 97 ms]` (`paper.md:176`). -/
def galileoWitnessPropTimes : Fin 4 → ℝ
  | ⟨0, _⟩ => 0.077
  | ⟨1, _⟩ => 0.083
  | ⟨2, _⟩ => 0.091
  | ⟨3, _⟩ => 0.097

/-- Strictly positive 7-component error variances (in ns² units) for the non-vacuity witness. -/
def galileoWitnessErrorVars : Fin 7 → ℝ≥0
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 1

/-- The witness authentication variance is strictly positive. -/
theorem galileoWitnessAuthVar_ne_zero :
    repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz galileoWitnessErrorVars ≠ 0 :=
  repairedAuthVarianceNNReal_ne_zero_of_pos_zero (by unfold galileoWitnessErrorVars; norm_num)

/-- **Unconditional non-degenerate joint witness**: inhabits the concrete FIPS-197 AES-256
cryptographic pipeline (`SLRECS = 1`, 2-block non-zero ECS, `Δτ_MAX = 3`), the coupled 32-bit
`gst` decoding `gstSec = 123456789`, the 4-satellite Galileo snapshot model (`77–97` ms propagation
spread, `10` ms ECS at `R_c = 5.115e6` chips/s), both deterministic pass and single-satellite
spoofing-rejection cases of Equation (23) composed from `rawPseudorangeE6` and
`estimatedPseudorangeE6`, the exact 7-Gaussian residual law with `> 95%` (`K = 2`) and `> 99.7%`
(`K = 3`) confidence, and both statistical counterexamples (`paper.md:287, 290, 354`)
simultaneously under standard Lean axioms. -/
theorem galileo_joint_nonvacuity_witness :
    let osnmaKey : ℕ → List Byte := fun n => (natToFixedBytesBE 16 (n + 1)).toList
    let gst : FixedBytes 4 := natToFixedBytesBE 4 123456789
    let gstSec : ℝ := (fixedBytesToNatBE gst : ℝ)
    let fipsKey : FixedBytes 32 := listToFixedBytes 32
      [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
       0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
       0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
       0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]
    let ecsBlock : BitString 128 := fun i => decide (i.val % 2 = 0)
    let ecs : List (BitString 128) := [ecsBlock, bitRotate128 ecsBlock]
    let P := sevenGaussianMeasure galileoWitnessErrorVars
    let coord : Fin 7 → (Fin 7 → ℝ) → ℝ := fun i ω => ω i
    let c : ℝ := 299792458
    let range : Fin 4 → ℝ := fun k => c * galileoWitnessPropTimes k
    let δE1E6 : ℝ := timeBiasE1E6 2.5 (ionoDiffDelay 20.0 galileoF1MHz galileoF6MHz) 1.5
    let τE6Pass : Fin 4 → ℝ := fun k =>
      rawPseudorangeE6 (range k) c 1000 (1.5 + 0.5) 1e5 2.5 20.0 0 galileoF1MHz galileoF6MHz
        8.0 0.5 0 0
    let τE6Spoof : Fin 4 → ℝ := fun k =>
      rawPseudorangeE6 (range k) c 1000 (1.5 + 0.5) 1e5 2.5 20.0 0 galileoF1MHz galileoF6MHz
        8.0 0.5 (if k.val = 2 then 4.0 else 0) 0
    let τE6Hat : Fin 4 → ℝ := fun k =>
      estimatedPseudorangeE6
        (rawPseudorangeE1 (range k) c 1000 1e5 20.0 0 8.0 0.5 0 0) δE1E6
    let τE6RV : (Fin 7 → ℝ) → ℝ := fun ω =>
      rawPseudorangeE6 (range 0) c 1000 (1.5 + coord 0 ω) 1e5 (2.5 + coord 1 ω) 20.0 (coord 2 ω)
        galileoF1MHz galileoF6MHz 8.0 0.5 (coord 3 ω) (coord 5 ω)
    let τE6HatRV : (Fin 7 → ℝ) → ℝ := fun ω =>
      estimatedPseudorangeE6
        (rawPseudorangeE1 (range 0) c 1000 1e5 20.0 (coord 2 ω) 8.0 0.5 (coord 4 ω) (coord 6 ω))
        δE1E6
    let D := fun ω : Fin 7 → ℝ => τE6RV ω - τE6HatRV ω
    let vAuth := repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz galileoWitnessErrorVars
    aes256 fipsKey ≠ Equiv.refl (BitString 128) ∧
    gstSec = 123456789 ∧
    acasDecryptRECS osnmaKey 0 1 gst
      (acasEncryptRECS osnmaKey 0 1 gst ecs) = ecs ∧
    (∀ k : Fin 4,
      let ofb := randomizationCiphertext (slrecsDecryptionKey osnmaKey 0 1) (acasIVBits gst) 6
      let b := randByteAt ofb 0 ⟨k.val, by omega⟩
      Set.Ico
          (acqStart (snapshotStart gstSec 0.5 (range k / c) 1e-4 1e-6 2e-8)
            (randomDelaySeconds b 3))
          (acqEnd (snapshotStart gstSec 0.5 (range k / c) 1e-4 1e-6 2e-8)
            (randomDelaySeconds b 3) 51150 galileoE6ChipRate) ⊆
        Set.Ico
          (allSnapshotStart gstSec 0.5 1e-6
            (fun m => satPropTerm (range m / c) 1e-4 2e-8))
          (allSnapshotEnd gstSec 0.5 1e-6 (((8 * 3 : ℕ) : ℝ) / 1000) 51150 galileoE6ChipRate
            (fun m => satPropTerm (range m / c) 1e-4 2e-8))) ∧
    positionAuthProduct τE6Pass τE6Hat 1.0 = 1 ∧
    positionAuthProduct τE6Spoof τE6Hat 1.0 = 0 ∧
    HasLaw D (gaussianReal 0 vAuth) P ∧
    ENNReal.ofReal (95 / 100) < P {ω | |D ω| ≤ authThreshold 2 √(vAuth : ℝ)} ∧
    ENNReal.ofReal (997 / 1000) < P {ω | |D ω| ≤ authThreshold 3 √(vAuth : ℝ)} ∧
    Var[D; P] < paperEq25AuthVariance galileoF1MHz galileoF6MHz 1 1 4 2 2 1 1 ∧
    ∀ w : ℝ≥0, ¬ HasLaw (fun ω => |D ω|) (gaussianReal 0 w) P := by
  intro osnmaKey gst gstSec fipsKey ecsBlock ecs P coord c range δE1E6 τE6Pass τE6Spoof τE6Hat
    τE6RV τE6HatRV D vAuth
  have hgst : gstSec = 123456789 := by
    change ((fixedBytesToNatBE (natToFixedBytesBE 4 123456789) : ℕ) : ℝ) = 123456789
    rw [fixedBytesToNatBE_natToFixedBytesBE]
    norm_num
  have hc : c ≠ 0 := by norm_num [c]
  have hrange : ∀ k, range k / c = galileoWitnessPropTimes k := fun k => by
    dsimp only [range]
    rw [mul_div_cancel_left₀ _ hc]
  have hD_eq : D = residualRV galileoF1MHz galileoF6MHz coord := by
    funext ω
    dsimp only [D, τE6RV, τE6HatRV, δE1E6]
    rw [pseudorangeResidual_eq_annexA, residualRV_eq_terms]
    ring
  have hlaw : HasLaw D (gaussianReal 0 vAuth) P := by
    rw [hD_eq]
    exact residualRV_hasLaw_gaussianReal galileoF1MHz galileoF6MHz
      (iIndepFun_eval_sevenGaussian galileoWitnessErrorVars)
      (hasLaw_eval_sevenGaussian galileoWitnessErrorVars)
  have hce := counterexample_eq25_variance_galileo galileoWitnessErrorVars (by
    unfold galileoWitnessErrorVars
    norm_num)
  have hceAbs := counterexample_line287_abs_not_gaussian galileoWitnessErrorVars
    galileoWitnessAuthVar_ne_zero
  refine ⟨aes256_fips197_ne_id, hgst,
    acasDecryptRECS_acasEncryptRECS osnmaKey 0 1 gst ecs,
    fun k => by
      simpa only [hrange] using
        cryptoAcqWindow_subset_allSnapshot gstSec 0.5 1e-6 51150 galileoE6ChipRate
          galileoWitnessPropTimes (fun _ => 1e-4) (fun _ => 2e-8) k
          (randByteAt (randomizationCiphertext
            (slrecsDecryptionKey osnmaKey 0 1) (acasIVBits gst) 6) 0 ⟨k.val, by omega⟩) 3,
    ?_, ?_, hlaw,
    gaussian_confidence_K2_gt_95pct galileoWitnessAuthVar_ne_zero hlaw,
    gaussian_confidence_K3_gt_997pct galileoWitnessAuthVar_ne_zero hlaw,
    ?_, ?_⟩
  · rw [positionAuthProduct_eq_one_iff]
    intro k
    dsimp only [τE6Pass, τE6Hat, δE1E6]
    rw [pseudorangeResidual_eq_annexA]
    norm_num
  · rw [positionAuthProduct_eq_zero_iff]
    refine ⟨⟨2, by decide⟩, ?_⟩
    dsimp only [τE6Spoof, τE6Hat, δE1E6]
    rw [pseudorangeResidual_eq_annexA]
    norm_num
  · rw [hD_eq]
    simpa [galileoWitnessErrorVars, P, coord] using hce.2.2.2.1
  · rw [hD_eq]
    exact hceAbs.2

attribute [nolint defsWithUnderscore]
  bitRotate128 galileoWitnessErrorVars galileoWitnessPropTimes witnessBlockCipher

end Papers.arxiv_2204_14026
