module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernandez-Hernandez, Simon Cancela,
   Rafael Terris-Gallego, Gonzalo Seco-Granados, José A. López-Salcedo, C. O'Driscoll, J.
   Winkel, A. dalla Chiara, C. Sarto, Vincent Rijmen, Daniel Blonski, Javier de Blas,
   "Semi-Assisted Signal Authentication based on Galileo ACAS", arXiv:2204.14026,
   https://arxiv.org/abs/2204.14026. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14026.Authentication

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# End-to-End Galileo ACAS Integration and Non-Degenerate Witnesses

Connects the cryptographic layer (`Crypto.lean`, Equations (1)–(7)), the E6C snapshot and
pseudorange residual model (`SignalModel.lean`, Equations (8)–(21) and Annex A), and the
statistical authentication check (`Authentication.lean`, Equations (22)–(25)) into a unified
end-to-end theorem, accompanied by unconditional non-degenerate joint witnesses on a concrete
4-satellite Galileo E1B/E6C constellation, a non-identity keyed 128-bit block permutation, and a
7-factor strictly positive Gaussian error space.

## Main definitions

* `bitRotate128`, `witnessBlockCipher`: concrete non-identity keyed 256-bit-key, 128-bit-block
  permutation witnessing all cryptographic theorems.
* `galileoWitnessPropTimes`, `galileoWitnessErrorVars`: realistic 4-satellite Galileo propagation
  times (`77–97` ms) and strictly positive 7-component error variances.

## Main results

* `acas_end_to_end_pipeline`: unified theorem combining CBC RECS/ECS recovery, OFB randomization
  containment inside the combined all-satellite snapshot, exact Gaussian residual law, 95%/99.7%
  confidence bounds, and multi-satellite false-rejection union bound.
* `witnessBlockCipher_ne_id`: proves the witness block cipher is strictly non-identity on every
  key.
* `galileo_joint_nonvacuity_witness`: unconditional joint non-vacuity witness inhabiting all
  cryptographic, snapshot-timing, deterministic authentication, and stochastic Gaussian theorems
  on a concrete 4-satellite Galileo E1/E6 scenario.
-/

public section

namespace Papers.arxiv_2204_14026

open Cslib Cslib.Crypto Cslib.BitString MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Unified end-to-end Galileo ACAS theorem -/

/-- **End-to-end Galileo ACAS protocol theorem**: for any `κ`-satellite constellation (`κ ≥ 1`),
any 256-bit-key 128-bit-block permutation `cipher`, any OSNMA key schedule `osnmaKey`, any RECS
epoch `i < M`, and per-satellite mutually independent zero-mean Gaussian error components with
strictly positive repaired variance:
1. CBC RECS decryption recovers every satellite's ECS identically (Eqs. (1), (3), (4), (7));
2. OFB randomization yields in-bounds bytes whose narrowed acquisition windows lie inside the
   combined all-satellite snapshot (Eqs. (2), (5), (6), (10)–(14));
3. Every satellite's signed residual `τ_{E6}^k - τ̂_{E6}^k` follows `N(0, σ_{auth,corr}^2)`
   (repaired Eq. (25) & Annex A);
4. Setting `γ_auth = 2 σ_{auth,corr}` (resp. `3 σ_{auth,corr}`) guarantees per-satellite
   authentication probability strictly exceeding `95%` (resp. `99.7%`), and the `κ`-satellite
   position false-rejection probability is bounded by the sum of per-satellite Komatu tail
   bounds (Eqs. (22)–(24)). -/
theorem acas_end_to_end_pipeline {κ : ℕ} [NeZero κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    (cipher : FixedBytes 32 → Equiv.Perm (BitString 128))
    (osnmaKey : ℕ → List Byte) (j slrecs M i : ℕ) (hi : i < M) (gst : FixedBytes 4)
    (ecs : Fin κ → List (BitString 128))
    (svid : Fin κ → Fin 48) (maxDelay : ℕ)
    (gstSec δRecs δtRxE1 nChips : ℝ) (τProp δtSatE1 δE1E6 : Fin κ → ℝ)
    (ε : Fin κ → Fin 7 → Ω → ℝ) (v : Fin κ → Fin 7 → ℝ≥0)
    (hind : ∀ k : Fin κ, iIndepFun (ε k) P)
    (hgauss : ∀ (k : Fin κ) (r : Fin 7), HasLaw (ε k r) (gaussianReal 0 (v k r)) P)
    (hvpos : ∀ k : Fin κ, repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz (v k) ≠ 0) :
    let key := slrecsDecryptionKey osnmaKey j slrecs
    let iv := acasIVBits gst
    let ofbBlocks := randomizationCiphertext cipher key iv (3 * M)
    let D : Fin κ → Ω → ℝ := fun k => residualRV galileoF1MHz galileoF6MHz (ε k)
    let vAuth : Fin κ → ℝ≥0 := fun k => repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz (v k)
    (∀ k : Fin κ,
      acasDecryptRECS cipher osnmaKey j slrecs gst
        (acasEncryptRECS cipher osnmaKey j slrecs gst (ecs k)) = ecs k) ∧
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
    (∀ k : Fin κ, HasLaw (D k) (gaussianReal 0 (vAuth k)) P) ∧
    (∀ k : Fin κ,
      ENNReal.ofReal (95 / 100) < P {ω | |D k ω| ≤ authThreshold 2 √(vAuth k : ℝ)} ∧
      ENNReal.ofReal (997 / 1000) < P {ω | |D k ω| ≤ authThreshold 3 √(vAuth k : ℝ)}) ∧
    (∀ (γ : ℝ) (K : ℝ), 0 ≤ K → (∀ k : Fin κ, authThreshold K √(vAuth k : ℝ) ≤ γ) →
      P {ω | positionAuthProduct (fun k => D k ω) (fun _ => 0) γ = 0} ≤
        (κ : ℝ≥0∞) *
          ENNReal.ofReal (√(2 / Real.pi) * (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2))) := by
  intro key iv ofbBlocks D vAuth
  have hlaw : ∀ k : Fin κ, HasLaw (D k) (gaussianReal 0 (vAuth k)) P := fun k =>
    residualRV_hasLaw_gaussianReal galileoF1MHz galileoF6MHz (hind k) (hgauss k)
  refine ⟨fun k => acasDecryptRECS_acasEncryptRECS cipher osnmaKey j slrecs gst (ecs k),
    fun k => ⟨by
        rw [show ofbBlocks.length = 3 * M from length_randomizationCiphertext _ _ _ _]
        exact randBlockIndex_lt_three_mul hi (svid k),
      cryptoAcqWindow_subset_allSnapshot gstSec δRecs δtRxE1 nChips galileoE6ChipRate
        τProp δtSatE1 δE1E6 k (randByteAt ofbBlocks i (svid k)) maxDelay⟩,
    hlaw,
    fun k => ⟨gaussian_confidence_K2_gt_95pct (hvpos k) (hlaw k),
      gaussian_confidence_K3_gt_997pct (hvpos k) (hlaw k)⟩,
    fun γ K hK hγ => ?_⟩
  have hunion := prob_position_not_authenticated_le_sum (P := P)
    (fun k ω => D k ω) (fun _ _ => (0 : ℝ)) γ
  refine hunion.trans ?_
  calc ∑ k : Fin κ, P {ω | γ < |D k ω - 0|}
      ≤ ∑ k : Fin κ, P {ω | authThreshold K √(vAuth k : ℝ) ≤ |D k ω|} := by
        refine Finset.sum_le_sum fun k _ => measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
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

/-- **Unconditional non-degenerate joint witness**: inhabits the cryptographic pipeline
(`SLRECS = 1`, non-identity cipher, 2-block non-zero ECS, `Δτ_MAX = 3`), the 4-satellite Galileo
snapshot model (`77–97` ms propagation spread, `10` ms ECS at `R_c = 5.115e6` chips/s), both
deterministic pass and single-satellite spoofing-rejection cases of Equation (23), the exact
7-Gaussian residual law with `> 95%` (`K = 2`) and `> 99.7%` (`K = 3`) confidence, and both
statistical counterexamples (`paper.md:287, 290, 354`) simultaneously under standard Lean axioms.
-/
theorem galileo_joint_nonvacuity_witness :
    let osnmaKey : ℕ → List Byte := fun n => (natToFixedBytesBE 16 (n + 1)).toList
    let gst : FixedBytes 4 := natToFixedBytesBE 4 123456789
    let ecsBlock : BitString 128 := fun i => decide (i.val % 2 = 0)
    let ecs : List (BitString 128) := [ecsBlock, bitRotate128 ecsBlock]
    let P := sevenGaussianMeasure galileoWitnessErrorVars
    let coord : Fin 7 → (Fin 7 → ℝ) → ℝ := fun i ω => ω i
    let D := residualRV galileoF1MHz galileoF6MHz coord
    let vAuth := repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz galileoWitnessErrorVars
    witnessBlockCipher (slrecsDecryptionKey osnmaKey 0 1) ≠ Equiv.refl (BitString 128) ∧
    acasDecryptRECS witnessBlockCipher osnmaKey 0 1 gst
      (acasEncryptRECS witnessBlockCipher osnmaKey 0 1 gst ecs) = ecs ∧
    (∀ k : Fin 4,
      let ofb := randomizationCiphertext witnessBlockCipher
        (slrecsDecryptionKey osnmaKey 0 1) (acasIVBits gst) 6
      let b := randByteAt ofb 0 ⟨k.val, by omega⟩
      Set.Ico
          (acqStart (snapshotStart 100 0.5 (galileoWitnessPropTimes k) 1e-4 1e-6 2e-8)
            (randomDelaySeconds b 3))
          (acqEnd (snapshotStart 100 0.5 (galileoWitnessPropTimes k) 1e-4 1e-6 2e-8)
            (randomDelaySeconds b 3) 51150 galileoE6ChipRate) ⊆
        Set.Ico
          (allSnapshotStart 100 0.5 1e-6
            (fun m => satPropTerm (galileoWitnessPropTimes m) 1e-4 2e-8))
          (allSnapshotEnd 100 0.5 1e-6 (((8 * 3 : ℕ) : ℝ) / 1000) 51150 galileoE6ChipRate
            (fun m => satPropTerm (galileoWitnessPropTimes m) 1e-4 2e-8))) ∧
    positionAuthProduct (fun _ : Fin 4 => (1.5 : ℝ)) (fun _ : Fin 4 => (1.0 : ℝ)) 1.0 = 1 ∧
    positionAuthProduct
      (fun k : Fin 4 => if k.val = 2 then (5.0 : ℝ) else 1.5)
      (fun _ : Fin 4 => (1.0 : ℝ)) 1.0 = 0 ∧
    HasLaw D (gaussianReal 0 vAuth) P ∧
    ENNReal.ofReal (95 / 100) < P {ω | |D ω| ≤ authThreshold 2 √(vAuth : ℝ)} ∧
    ENNReal.ofReal (997 / 1000) < P {ω | |D ω| ≤ authThreshold 3 √(vAuth : ℝ)} ∧
    Var[D; P] < paperEq25AuthVariance galileoF1MHz galileoF6MHz 1 1 4 2 2 1 1 ∧
    ∀ w : ℝ≥0, ¬ HasLaw (fun ω => |D ω|) (gaussianReal 0 w) P := by
  intro osnmaKey gst ecsBlock ecs P coord D vAuth
  have hlaw : HasLaw D (gaussianReal 0 vAuth) P :=
    residualRV_hasLaw_gaussianReal galileoF1MHz galileoF6MHz
      (iIndepFun_eval_sevenGaussian galileoWitnessErrorVars)
      (hasLaw_eval_sevenGaussian galileoWitnessErrorVars)
  have hce := counterexample_eq25_variance_galileo galileoWitnessErrorVars (by
    unfold galileoWitnessErrorVars
    norm_num)
  have hceAbs := counterexample_line287_abs_not_gaussian galileoWitnessErrorVars
    galileoWitnessAuthVar_ne_zero
  refine ⟨witnessBlockCipher_ne_id _,
    acasDecryptRECS_acasEncryptRECS witnessBlockCipher osnmaKey 0 1 gst ecs,
    fun k => cryptoAcqWindow_subset_allSnapshot 100 0.5 1e-6 51150 galileoE6ChipRate
      galileoWitnessPropTimes (fun _ => 1e-4) (fun _ => 2e-8) k
      (randByteAt (randomizationCiphertext witnessBlockCipher
        (slrecsDecryptionKey osnmaKey 0 1) (acasIVBits gst) 6) 0 ⟨k.val, by omega⟩) 3,
    ?_, ?_, hlaw,
    gaussian_confidence_K2_gt_95pct galileoWitnessAuthVar_ne_zero hlaw,
    gaussian_confidence_K3_gt_997pct galileoWitnessAuthVar_ne_zero hlaw,
    ?_, hceAbs.2⟩
  · rw [positionAuthProduct_eq_one_iff]
    intro _
    norm_num
  · rw [positionAuthProduct_eq_zero_iff]
    refine ⟨⟨2, by decide⟩, ?_⟩
    norm_num
  · simpa [galileoWitnessErrorVars, P, coord, D] using hce.2.2.2.1

end Papers.arxiv_2204_14026
