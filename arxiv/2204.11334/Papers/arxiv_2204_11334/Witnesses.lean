module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehong Wang, Dennis Sylvester, Hun-Seok
   Kim, David Blaauw, "Hardware Acceleration for Third-Generation FHE and PSI Based on It",
   arXiv:2204.11334, https://arxiv.org/abs/2204.11334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11334.PSIProtocol
public import Papers.arxiv_2204_11334.NTT
import Mathlib.Tactic.NormNum.Prime

/-!
# Intended-Domain Non-Vacuity Witnesses and Parameter-Set Checks

Unconditional non-degenerate joint-hypothesis witnesses verifying that the hypotheses of all
headline theorems in `Papers.arxiv_2204_11334` are simultaneously inhabited on genuine,
non-trivial mathematical objects (nonzero secrets, nonzero plaintexts, nonzero encryption noise,
nontrivial polynomial rings `N ≥ 4`, nontrivial PSI sets with both members and non-members),
together with algebraic checks on the FHEW and PSI parameter sets of Table 1 and Section 5.3
(`main.tex:401-424`, `463`).

## Main results

* `lwe_nonvacuity_witness`: non-degenerate LWE encryption, additive homomorphism, and decryption
  at `q = 512`, `t = 4`, `n = 4` with nonzero secret, mask, plaintexts, and error.
* `verticalPackedLUT_nonvacuity_witness`: joint inhabitation of `verticalPackedLUT_decrypt` at
  `N = 4`, `Q = 65536`, `T = 4`, `B = 4`, `dc = 8` with nonzero secret and nonzero noise.
* `optimized_psi_nonvacuity_witness`: joint inhabitation of `optimized_psi_correct` at `N = 4`,
  `Q = 15000003`, `T = 3`, `B = 2`, `dc = 24`, `r = 2`, `m = 1`, `k = 2` (5-bit universe) with
  nonzero secret `z = 1 + X`, nonzero packing/key-switch/RGSW/LUT errors, nontrivial hash `H`,
  and receiver queries hitting both members and non-members of `Y`.
* `ntt_convolution_nonvacuity_witness`: concrete negacyclic NTT convolution and prime-modulus
  root existence (`Q = 17, N = 4` and `Q = 257, N = 16`).
* `table1_parameter_sets_witness`: algebraic consistency of Table 1 (`main.tex:401-424`) and
  Section 5.3 PSI parameters (`main.tex:463`).
-/

public section

namespace Papers.arxiv_2204_11334

open Cslib

/-- Unconditional non-degenerate witness for `lweDecrypt_lweEncrypt` and `isLWEEnc_add` at
`q = 512`, `t = 4`, `n = 4` with nonzero secret, nonzero masks, nonzero errors `e₁ = 7, e₂ = -5`,
and nonzero plaintexts `m₁ = 1, m₂ = 2`. -/
theorem lwe_nonvacuity_witness :
    ∃ (s a₁ a₂ : Fin 4 → ZMod 512) (e₁ e₂ : ℤ) (m₁ m₂ : ZMod 4),
      s ≠ 0 ∧ e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧
      lweDecrypt 4 s (lweEncrypt 512 4 4 s a₁ e₁ m₁) = m₁ ∧
      lweDecrypt 4 s (lweEncrypt 512 4 4 s a₁ e₁ m₁ + lweEncrypt 512 4 4 s a₂ e₂ m₂) = m₁ + m₂ := by
  let s : Fin 4 → ZMod 512 := ![1, 3, 2, 1]
  let a₁ : Fin 4 → ZMod 512 := ![5, 7, 11, 13]
  let a₂ : Fin 4 → ZMod 512 := ![17, 19, 23, 29]
  refine ⟨s, a₁, a₂, 7, -5, 1, 2, ?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    exact absurd h0 (by decide)
  · exact lweDecrypt_lweEncrypt (by decide) (by decide) (by decide) s a₁ 7 1 (by decide)
  · have hadd := isLWEEnc_add (q := 512) (t := 4) (n := 4) (by decide)
      (isLWEEnc_lweEncrypt 512 4 4 s a₁ 7 1) (isLWEEnc_lweEncrypt 512 4 4 s a₂ (-5) 2)
    exact lweDecrypt_eq_of_isLWEEnc (by decide) (by decide) (by decide) hadd (by decide)

/-- Helper constructing a valid fresh `RLWE'` gadget vector with constant unit noise `e = 1`. -/
private def mkFreshRLWEPrime (Q N B dc : ℕ) (z m : Negacyclic (ZMod Q) N)
    (a : Fin dc → Negacyclic (ZMod Q) N) (e : Fin dc → Negacyclic ℤ N) : RLWEPrime Q N dc :=
  fun i => rlweEncryptRaw Q N z (a i) (e i) (constPoly N ((B ^ i.val : ℕ) : ZMod Q) * m)

private theorem mkFreshRLWEPrime_enc (Q N B dc : ℕ) (z m : Negacyclic (ZMod Q) N)
    (a : Fin dc → Negacyclic (ZMod Q) N) (e : Fin dc → Negacyclic ℤ N) :
    IsRLWEPrimeEnc Q N B dc z m e (mkFreshRLWEPrime Q N B dc z m a e) := by
  rw [isRLWEPrimeEnc_iff]
  intro i
  exact isRLWEEncRaw_rlweEncryptRaw Q N z (a i) (e i) _

/-- Helper constructing a valid fresh `RGSW` ciphertext with explicit masks and noise vectors. -/
private def mkFreshRGSW (Q N B dc : ℕ) (z m : Negacyclic (ZMod Q) N)
    (a₀ a₁ : Fin dc → Negacyclic (ZMod Q) N)
    (e₀ e₁ : Fin dc → Negacyclic ℤ N) : RGSWCiphertext Q N dc :=
  ⟨mkFreshRLWEPrime Q N B dc z (-(z * m)) a₀ e₀, mkFreshRLWEPrime Q N B dc z m a₁ e₁⟩

private theorem mkFreshRGSW_enc (Q N B dc : ℕ) (z m : Negacyclic (ZMod Q) N)
    (a₀ a₁ : Fin dc → Negacyclic (ZMod Q) N)
    (e₀ e₁ : Fin dc → Negacyclic ℤ N) :
    IsRGSWEnc Q N B dc z m e₀ e₁ (mkFreshRGSW Q N B dc z m a₀ a₁ e₀ e₁) := by
  rw [isRGSWEnc_iff]
  exact ⟨mkFreshRLWEPrime_enc .., mkFreshRLWEPrime_enc ..⟩

private theorem polyNoiseBound_one (N : ℕ) : PolyNoiseBound (1 : Negacyclic ℤ N) 1 := by
  rw [polyNoiseBound_iff]
  intro i
  rw [Negacyclic.coeffs_one]
  split_ifs <;> decide

private theorem polyNoiseBound_one_add_X :
    PolyNoiseBound (1 + monomialX ℤ 4 1 : Negacyclic ℤ 4) 1 := by
  rw [polyNoiseBound_iff]
  intro i
  simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_one, monomialX_coeffs]
  fin_cases i <;> decide

/-- Unconditional non-degenerate joint-hypothesis witness for `verticalPackedLUT_decrypt` at
`N = 4` (`r = 2`), `m = 1`, `Q = 65536`, `T = 4`, `B = 4`, `dc = 8`, with nonzero secret
`z = 1 + X`, nonzero encryption noise `e = 1`, and a non-constant 8-entry table `f`. -/
theorem verticalPackedLUT_nonvacuity_witness :
    let z : Negacyclic (ZMod 65536) 4 := negacyclicIntCast 65536 4 (1 + monomialX ℤ 4 1)
    let f : Fin (2 ^ (2 + 1)) → ZMod 4 := fun x => (x.val : ZMod 4)
    ∃ (packedTable : Fin (2 ^ 1) → RLWECiphertext 65536 4)
      (csLow : Fin 2 → RGSWCiphertext 65536 4 8)
      (csHigh : Fin 1 → RGSWCiphertext 65536 4 8),
      z ≠ 0 ∧
      lweDecrypt 4 z.coeffs (verticalPackedLUT 4 csLow csHigh packedTable) = f ⟨5, by decide⟩ := by
  let z : Negacyclic (ZMod 65536) 4 := negacyclicIntCast 65536 4 (1 + monomialX ℤ 4 1)
  let f : Fin (2 ^ (2 + 1)) → ZMod 4 := fun x => (x.val : ZMod 4)
  let aPoly : Negacyclic (ZMod 65536) 4 := monomialX (ZMod 65536) 4 1
  let e1 : Negacyclic ℤ 4 := 1
  let packedTable : Fin (2 ^ 1) → RLWECiphertext 65536 4 :=
    fun q => rlweEncrypt 65536 4 4 z aPoly e1 (packLUTPoly 2 1 f q)
  let bitsLow : Fin 2 → Bool := ![true, false]
  let bitsHigh : Fin 1 → Bool := ![true]
  let csLow : Fin 2 → RGSWCiphertext 65536 4 8 := fun i =>
    mkFreshRGSW 65536 4 4 8 z (constPoly 4 ((bitsLow i).toNat : ZMod 65536))
      (fun _ => aPoly) (fun _ => aPoly) (fun _ => e1) (fun _ => e1)
  let csHigh : Fin 1 → RGSWCiphertext 65536 4 8 := fun i =>
    mkFreshRGSW 65536 4 4 8 z (constPoly 4 ((bitsHigh i).toNat : ZMod 65536))
      (fun _ => aPoly) (fun _ => aPoly) (fun _ => e1) (fun _ => e1)
  refine ⟨packedTable, csLow, csHigh, ?_, ?_⟩
  · intro hz
    have h0 := congrArg (fun p : Negacyclic (ZMod 65536) 4 => p.coeffs ⟨0, by decide⟩) hz
    simp only [negacyclicIntCast_coeffs, Negacyclic.coeffs_add, Pi.add_apply,
      Negacyclic.coeffs_one, monomialX_coeffs, Negacyclic.coeffs_zero, Pi.zero_apply] at h0
    exact absurd h0 (by decide)
  · have hdec := verticalPackedLUT_decrypt (Q := 65536) (T := 4) (B := 4) (dc := 8)
      (r := 2) (m := 1) (E := 1) (E_C := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) f
      (bitsLow := bitsLow) (bitsHigh := bitsHigh)
      (fun q => isRLWEEnc_rlweEncrypt 65536 4 4 z aPoly e1 (packLUTPoly 2 1 f q))
      (fun _ => polyNoiseBound_one 4)
      (fun i => mkFreshRGSW_enc 65536 4 4 8 z (constPoly 4 ((bitsLow i).toNat : ZMod 65536))
        (fun _ => aPoly) (fun _ => aPoly) (fun _ => e1) (fun _ => e1))
      (fun i => mkFreshRGSW_enc 65536 4 4 8 z (constPoly 4 ((bitsHigh i).toNat : ZMod 65536))
        (fun _ => aPoly) (fun _ => aPoly) (fun _ => e1) (fun _ => e1))
      (fun _ _ => polyNoiseBound_one 4) (fun _ _ => polyNoiseBound_one 4)
      (fun _ _ => polyNoiseBound_one 4) (fun _ _ => polyNoiseBound_one 4)
      (by decide)
    have hidx : bitsToNat bitsLow + 2 ^ 2 * bitsToNat bitsHigh = 5 := by
      rw [bitsToNat_eq, bitsToNat_eq]
      decide
    convert hdec using 2
    ext
    exact hidx.symm

/-- Unconditional non-degenerate joint-hypothesis witness for `optimized_psi_correct` at
`N = 4` (`r = 2`), `m = 1`, `k = 2` (5-bit elements), `Q = 15000003`, `T = 3`, `B = 2`,
`dc = 24`, with nonzero secret `z = 1 + X`, nonzero unit encryption noise across all packed,
key-switch, `RGSW(-z)`, and bin-LUT ciphertexts, nontrivial hash `H`, and 4 distinct receiver
elements hitting both members (`fullX 0, fullX 2 ∈ Y`) and non-members
(`fullX 1, fullX 3 ∉ Y`). -/
theorem optimized_psi_nonvacuity_witness :
    let Q : ℕ := 15000003
    let zInt : Negacyclic ℤ 4 := 1 + monomialX ℤ 4 1
    let z : Negacyclic (ZMod Q) 4 := negacyclicIntCast Q 4 zInt
    let H : BitVec (2 + 1) → BitVec 2 := fun h => h.extractLsb' 0 2
    let Y : Finset (BitVec ((2 + 1) + 2)) := {5#5, 19#5, 28#5}
    let fullX : Fin 4 → BitVec ((2 + 1) + 2) := ![5#5, 11#5, 19#5, 30#5]
    ∃ (packed : Fin (2 + 1) → Fin 24 → RLWECiphertext Q 4)
      (ksks : Fin 2 → RLWEKeySwitchKey Q 4 24)
      (rgswNegZ : RGSWCiphertext Q 4 24)
      (binTables : BitVec 2 → Fin 2 → RLWECiphertext Q 4),
      z ≠ 0 ∧
      (fullX 0 ∈ Y ∧ fullX 1 ∉ Y ∧ fullX 2 ∈ Y ∧ fullX 3 ∉ Y) ∧
      lweDecrypt 3 z.coeffs
        (evalOptimizedPSI 2 ksks rgswNegZ packed (binTables (permHashPos H (fullX 0))) 0) = 1 ∧
      lweDecrypt 3 z.coeffs
        (evalOptimizedPSI 2 ksks rgswNegZ packed (binTables (permHashPos H (fullX 1))) 1) = 0 ∧
      lweDecrypt 3 z.coeffs
        (evalOptimizedPSI 2 ksks rgswNegZ packed (binTables (permHashPos H (fullX 2))) 2) = 1 ∧
      lweDecrypt 3 z.coeffs
        (evalOptimizedPSI 2 ksks rgswNegZ packed (binTables (permHashPos H (fullX 3))) 3) = 0 := by
  let Q : ℕ := 15000003
  let zInt : Negacyclic ℤ 4 := 1 + monomialX ℤ 4 1
  let z : Negacyclic (ZMod Q) 4 := negacyclicIntCast Q 4 zInt
  let inv4 : ZMod Q := 3750001
  let H : BitVec (2 + 1) → BitVec 2 := fun h => h.extractLsb' 0 2
  let Y : Finset (BitVec ((2 + 1) + 2)) := {5#5, 19#5, 28#5}
  let fullX : Fin 4 → BitVec ((2 + 1) + 2) := ![5#5, 11#5, 19#5, 30#5]
  let aPoly : Negacyclic (ZMod Q) 4 := monomialX (ZMod Q) 4 1
  let e1 : Negacyclic ℤ 4 := 1
  let packed : Fin (2 + 1) → Fin 24 → RLWECiphertext Q 4 := fun u j =>
    rlweEncryptRaw Q 4 z aPoly e1
      (constPoly 4 inv4 * packQueryBitsPoly Q 2 24 2 1 (fun i => permHashHigh (fullX i)) u j)
  let ksks : Fin 2 → RLWEKeySwitchKey Q 4 24 := fun s =>
    mkFreshRLWEPrime Q 4 2 24 z (galoisSub (2 ^ (2 - s.val) + 1) z)
      (fun _ => aPoly) (fun _ => e1)
  let rgswNegZ : RGSWCiphertext Q 4 24 :=
    mkFreshRGSW Q 4 2 24 z (negacyclicIntCast Q 4 (-zInt))
      (fun _ => aPoly) (fun _ => aPoly) (fun _ => e1) (fun _ => e1)
  let binTables : BitVec 2 → Fin 2 → RLWECiphertext Q 4 := fun p q =>
    rlweEncrypt Q 3 4 z aPoly e1 (packLUTPoly 2 1 (permHashBinLUT 3 Y H p) q)
  have hmain : ∀ i : Fin 4,
      lweDecrypt 3 z.coeffs
        (evalOptimizedPSI 2 ksks rgswNegZ packed (binTables (permHashPos H (fullX i))) i) =
      if fullX i ∈ Y then 1 else 0 := fun i =>
    optimized_psi_correct (Q := Q) (T := 3) (B := 2) (dc := 24) (r := 2) (m := 1) (k := 2)
      (E_pack := 1) (E_KS := 1) (E_z := 1) (E_Z := 1) (E_lut := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (zInt := zInt) (invN := inv4) (by decide) H Y fullX
      (fun u j => isRLWEEncRaw_rlweEncryptRaw Q 4 z aPoly e1 _)
      (fun _ _ => polyNoiseBound_one 4)
      (fun s => (isRLWEKeySwitchKey_iff ..).mpr (mkFreshRLWEPrime_enc ..))
      (fun _ _ => polyNoiseBound_one 4)
      polyNoiseBound_one_add_X
      (mkFreshRGSW_enc ..)
      (fun _ => polyNoiseBound_one 4) (fun _ => polyNoiseBound_one 4)
      (fun p q => isRLWEEnc_rlweEncrypt Q 3 4 z aPoly e1 _)
      (fun _ _ => polyNoiseBound_one 4)
      (by decide) i
  refine ⟨packed, ksks, rgswNegZ, binTables, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · intro hz
    have h0 := congrArg (fun p : Negacyclic (ZMod Q) 4 => p.coeffs ⟨0, by decide⟩) hz
    simp only [negacyclicIntCast_coeffs, Negacyclic.coeffs_add, Pi.add_apply,
      Negacyclic.coeffs_one, monomialX_coeffs, Negacyclic.coeffs_zero, Pi.zero_apply] at h0
    exact absurd h0 (by decide)
  · rw [hmain 0]; decide
  · rw [hmain 1]; decide
  · rw [hmain 2]; decide
  · rw [hmain 3]; decide

/-- Unconditional non-degenerate witnesses for `intt_ntt_mul` (at `Q = 17, N = 4, ψ = 2` on
nonzero polynomials `a, b`) and `exists_negacyclic_root_zmod` (at prime `Q = 257, N = 16`). -/
theorem ntt_convolution_nonvacuity_witness :
    (let a : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![1, 2, 3, 4]
     let b : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![5, 6, 7, 8]
     Negacyclic.ofCoeffs (intt 2 (9 : ZMod 17) 13
       (fun j => ntt 2 (2 : ZMod 17) a.coeffs j * ntt 2 2 b.coeffs j)) = a * b) ∧
    (∃ ψ ψInv inv16 : ZMod 257,
      ψ ^ 16 = -1 ∧ ψ * ψInv = 1 ∧ (16 : ZMod 257) * inv16 = 1) := by
  constructor
  · exact intt_ntt_mul 2 (by decide) (by decide) (by decide) _ _
  · have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    exact exists_negacyclic_root_zmod (Q := 257) (k := 4) (by decide)

/-- Algebraic consistency check of Table 1 FHEW parameter sets (`main.tex:401-424`) and Section
5.3 PSI parameters (`N = 2048`, `log₂(Q) = 54`, `B_G = B_KS = 2^9`, `dc = 6`, `main.tex:463`). -/
theorem table1_parameter_sets_witness :
    (4 ∣ 512 ∧ 4 ∣ 1024) ∧
    (1024 = 2 ^ 10 ∧ 2048 = 2 ^ 11) ∧
    ((2 ^ 9) ^ 3 = 2 ^ 27 ∧ (2 ^ 13) ^ 3 ≥ 2 ^ 37 ∧ (2 ^ 10) ^ 3 ≥ 2 ^ 29 ∧
     (2 ^ 12) ^ 3 ≥ 2 ^ 35 ∧ (2 ^ 7) ^ 4 ≥ 2 ^ 27) ∧
    ((2 ^ 9) ^ 6 = 2 ^ 54) := by
  decide

end Papers.arxiv_2204_11334
