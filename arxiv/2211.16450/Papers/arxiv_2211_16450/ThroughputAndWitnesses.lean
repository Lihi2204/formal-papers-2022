module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikio Fujiwara, Hiroki Hashimoto, Kazuaki
   Doi, Mamiko Kujiraoka, Yoshimichi Tanizawa, Yusuke Ishida, Masahide Sasaki, Masao Nagasaki,
   "Secure secondary utilization system of genomic data using quantum secure cloud",
   arXiv:2211.16450, https://arxiv.org/abs/2211.16450, DOI:
   https://doi.org/10.1038/s41598-022-22804-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BitString.SubsetSum
public import Papers.arxiv_2211_16450.HybridKeyErasure
public import Papers.arxiv_2211_16450.XorSecretSharing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DSGD Throughput Definitions and Non-Degenerate Witnesses

Formalization of the five DSGD throughput equations (1)–(5) from Fujiwara et al.,
*Secure secondary utilization system of genomic data using quantum secure cloud*,
`arXiv:2211.16450` (Section "Benchmarking of DSGD", `paper.md` lines 146–156 and 246),
together with unconditional non-degenerate concrete witnesses instantiating all main
constructions and theorems across `XorSecretSharing` and `HybridKeyErasure`.

## Main definitions

- `Papers.arxiv_2211_16450.throughputA`, `throughputB1`, `throughputB2`, `throughputB3`,
  `totalThroughput`: Equations (1)–(5) of `paper.md` lines 149–153.

## Main results

- `totalThroughput_le_div_stage`, `totalThroughput_le_throughputA`,
  `totalThroughput_lt_throughputA`, `totalThroughput_eq_stage_mul_ratio`: DRAGEN bottleneck
  relations showing that end-to-end throughput is bounded above by the DRAGEN stage rate when
  `tA ≤ tTotal` (`paper.md` line 246).
- `xorSecretSharing_witness_8`, `hybridKeyErasure_witness_16_8`,
  `wegmanCarter_hybridPad_witness_16_8`, `throughput_witness_table2`: concrete non-degenerate
  unconditional witnesses verifying joint satisfiability of all headline theorems on intended-domain
  objects (`BitVec 8 × BitVec 8`, `BitVec 16`, `BitVec 8`, `Cslib.BitString 16`, and Table 2
  positive genomic volumes/times).
-/

public section

namespace Papers.arxiv_2211_16450

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.CarterWegman
open Cslib.Probability
open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Throughput Equations (1)–(5) (`paper.md` lines 149–153) -/

/-- Stage A throughput (DRAGEN FASTQ → VCF conversion, Eq. (1), `paper.md` line 149):
`A = (size(FASTQ) + size(VCF)) / processing time`. -/
noncomputable def throughputA (sizeFastq sizeVcf tA : ℝ) : ℝ :=
  (sizeFastq + sizeVcf) / tA

/-- Stage B-1 throughput (VCF.gz decompression, Eq. (2), `paper.md` line 150):
`B-1 = (size(VCF.gz) + size(VCF)) / processing time`. -/
noncomputable def throughputB1 (sizeVcfGz sizeVcf tB1 : ℝ) : ℝ :=
  (sizeVcfGz + sizeVcf) / tB1

/-- Stage B-2 throughput (VCF genotype filtering, Eq. (3), `paper.md` line 151):
`B-2 = (size(VCF) + size(F_VCF)) / processing time`. -/
noncomputable def throughputB2 (sizeVcf sizeFVcf tB2 : ℝ) : ℝ :=
  (sizeVcf + sizeFVcf) / tB2

/-- Stage B-3 throughput (filtered VCF compression, Eq. (4), `paper.md` line 152):
`B-3 = (size(F_VCF) + size(F_VCF.gz)) / processing time`. -/
noncomputable def throughputB3 (sizeFVcf sizeFVcfGz tB3 : ℝ) : ℝ :=
  (sizeFVcf + sizeFVcfGz) / tB3

/-- End-to-end DSGD throughput (Eq. (5), `paper.md` line 153):
`Total throughput = size(FASTQ) / total processing time`. -/
noncomputable def totalThroughput (sizeFastq tTotal : ℝ) : ℝ :=
  sizeFastq / tTotal

/-- When total processing time is at least the DRAGEN processing time `tA > 0`, end-to-end
throughput (Eq. (5)) cannot exceed the DRAGEN input rate `size(FASTQ) / tA`. -/
theorem totalThroughput_le_div_stage {sizeFastq tA tTotal : ℝ}
    (hF : 0 ≤ sizeFastq) (htA : 0 < tA) (hle : tA ≤ tTotal) :
    totalThroughput sizeFastq tTotal ≤ sizeFastq / tA := by
  exact div_le_div_of_nonneg_left hF htA hle

/-- DRAGEN bottleneck bound (`paper.md` line 246): for nonnegative file sizes and `0 < tA ≤ tTotal`,
the end-to-end throughput (Eq. (5)) is bounded above by the Stage A throughput (Eq. (1)). -/
theorem totalThroughput_le_throughputA {sizeFastq sizeVcf tA tTotal : ℝ}
    (hF : 0 ≤ sizeFastq) (hV : 0 ≤ sizeVcf) (htA : 0 < tA) (hle : tA ≤ tTotal) :
    totalThroughput sizeFastq tTotal ≤ throughputA sizeFastq sizeVcf tA := by
  calc
    totalThroughput sizeFastq tTotal
      ≤ sizeFastq / tA := totalThroughput_le_div_stage hF htA hle
    _ ≤ (sizeFastq + sizeVcf) / tA :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right hV) htA.le

/-- Strict bottleneck inequality whenever `size(FASTQ) > 0`, `size(VCF) ≥ 0`, and downstream stages
add strictly positive processing time `tA < tTotal`. -/
theorem totalThroughput_lt_throughputA {sizeFastq sizeVcf tA tTotal : ℝ}
    (hF : 0 < sizeFastq) (hV : 0 ≤ sizeVcf) (htA : 0 < tA) (hlt : tA < tTotal) :
    totalThroughput sizeFastq tTotal < throughputA sizeFastq sizeVcf tA := by
  have hlt1 : sizeFastq / tTotal < sizeFastq / tA :=
    div_lt_div_of_pos_left hF htA hlt
  have hle2 : sizeFastq / tA ≤ (sizeFastq + sizeVcf) / tA :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hV) htA.le
  exact lt_of_lt_of_le hlt1 hle2

/-- Exact pipeline efficiency factorization: writing `tTotal = tA + tOverhead` with `tA > 0` and
`0 ≤ tOverhead`, end-to-end throughput equals `(size(FASTQ) / tA) * (tA / (tA + tOverhead))`. -/
theorem totalThroughput_eq_stage_mul_ratio {sizeFastq tA tOverhead : ℝ}
    (htA : 0 < tA) (hOv : 0 ≤ tOverhead) :
    totalThroughput sizeFastq (tA + tOverhead) =
      (sizeFastq / tA) * (tA / (tA + tOverhead)) := by
  have hsum : tA + tOverhead ≠ 0 := by linarith
  have htA' : tA ≠ 0 := htA.ne'
  unfold totalThroughput
  field_simp

/-! ### Unconditional non-degenerate concrete witnesses -/

/-- Non-degenerate concrete witness for the `(2, 3)` XOR secret sharing scheme at block size
`n = 8` (`2^16 = 65,536` secrets), verifying exact pairwise reconstruction, randomness recovery,
perfect privacy, zero single-share mutual information, ideal `16`-bit share entropy, and failure
of modular arithmetic additive homomorphism. -/
theorem xorSecretSharing_witness_8 :
    let s : BlockPair 8 := (0xA5#8, 0x3C#8)
    let r : BlockPair 8 := (0x5A#8, 0xC3#8)
    reconstructAB (shareA r s) (shareB r s) = s ∧
    reconstructAC (shareA r s) (shareC r s) = s ∧
    reconstructBC (shareB r s) (shareC r s) = s ∧
    recoverRandomnessAB (shareA r s) (shareB r s) = r ∧
    (xorSecretSharing 8).PerfectlyPrivate ∧
    mutualInfo (jointSecretView (uniformOfFintype (BlockPair 8)) (xorShare 8)
      {ShareHolder.A} (uniformOfFintype (BlockPair 8))) = 0 ∧
    entropy ((uniformOfFintype (BlockPair 8)).map (fun r' => xorShare 8 r' s .A)) = 16 ∧
    (∃ r₁ r₂ s₁ s₂ : BlockPair 8,
      reconstructAC (addPair (shareA r₁ s₁) (shareA r₂ s₂))
        (addPair (shareC r₁ s₁) (shareC r₂ s₂)) ≠ addPair s₁ s₂) := by
  refine ⟨reconstructAB_correct _ _, reconstructAC_correct _ _, reconstructBC_correct _ _,
    recoverRandomnessAB_correct _ _, xorSecretSharing_perfectlyPrivate 8, ?_, ?_,
    not_add_homomorphic (by decide)⟩
  · exact xorAccessScheme_mutualInfo_unauthorized_eq_zero 8 (by decide) _
  · rw [xorShare_entropy_eq_two_mul_length 8 .A (0xA5#8, 0x3C#8)]
    norm_num

/-- Concrete non-constant expanding generator `BitVec 8 → BitVec 16` (`K₂ ↦ K₂ ++ (K₂ ⊕ 0xA5)`)
for non-vacuity verification of the hybrid QKD + PRG key-erasure theorems. -/
def concreteExpander16 : PRG.Generator (BitVec 8) (BitVec 16) where
  toFun k₂ := k₂ ++ (k₂ ^^^ 0xA5#8)

/-- Non-degenerate concrete witness for the hybrid QKD + PRG key-erasure protocol at
`n₁ = 16, n₂ = 8` (`n₂ < n₁`), simultaneously witnessing:
1. unconditional channel perfect secrecy and DRAM-seed compromise secrecy;
2. full `16`-bit unconditional entropy of `K₄`;
3. strict expansion and impossibility of information-theoretic security after SSD theft;
4. conditional entropy drop to at most `8` bits given stolen `K₁`; and
5. failure of Shannon perfect secrecy for the residual scheme conditioned on stolen `k₁`. -/
theorem hybridKeyErasure_witness_16_8 :
    (hybridOtp concreteExpander16).PerfectlySecret ∧
    (hybridOtpWithDramSeed concreteExpander16).PerfectlySecret ∧
    entropy ((uniformOfFintype (BitVec 16 × BitVec 8)).map
      fun k => deriveOtpKey concreteExpander16 k.1 k.2) = 16 ∧
    (ssdViewGenerator concreteExpander16).IsExpanding ∧
    ¬ (ssdViewGenerator concreteExpander16).Secure (fun _ => True) 0 ∧
    conditionalEntropy ((uniformOfFintype (BitVec 16 × BitVec 8)).map
      fun k => (k.1, deriveOtpKey concreteExpander16 k.1 k.2)) ≤ 8 ∧
    ¬ (ssdResidualOtp concreteExpander16 0x1234#16).PerfectlySecret := by
  refine ⟨hybridOtp_perfectlySecret concreteExpander16,
    hybridOtpWithDramSeed_perfectlySecret concreteExpander16, ?_,
    ssdViewGenerator_isExpanding concreteExpander16 (by decide),
    ssdViewGenerator_not_secure_unbounded concreteExpander16 (by decide), ?_,
    ssdResidualOtp_not_perfectlySecret concreteExpander16 0x1234#16 (by decide)⟩
  · simpa using deriveOtpKey_entropy_eq concreteExpander16
  · simpa using ssdView_conditionalEntropy_le concreteExpander16

/-- Non-degenerate concrete witness composing `concreteExpander16` (`n₁ = 16, n₂ = 8`) with the
`CslibFrontier` subset-sum Δ-universal hash family (`Fin 8 → BitString 16`) for Wegman–Carter
one-time authentication (`paper.md` lines 131, 252), bounding every adaptive one-time forger by
`(Fintype.card (Cslib.BitString 16))⁻¹ = 2⁻¹⁶`. -/
theorem wegmanCarter_hybridPad_witness_16_8
    (forger : OneTimeForger (Fin 8 → Bool) (Cslib.BitString 16)) :
    maskedOneTimeGame (uniformOfFintype (Fin 8 → Cslib.BitString 16))
      ((uniformOfFintype (BitVec 16 × BitVec 8)).map
        fun k => Cslib.BitString.equivBitVec.symm (deriveOtpKey concreteExpander16 k.1 k.2))
      Cslib.BitString.SubsetSum.hash forger true ≤
        (Fintype.card (Cslib.BitString 16) : ℝ≥0∞)⁻¹ :=
  wegmanCarter_hybridPad_oneTime_le concreteExpander16
    (Cslib.BitString.SubsetSum.isDeltaUniversalHash (ι := Fin 8) (G := Cslib.BitString 16))
    forger

/-- Concrete positive witness for the DSGD throughput bottleneck inequality using Table 2
parameters (`size(FASTQ) = 22676 MB`, `size(VCF) = 822 MB`, `tA = 355.5 s`, `tTotal = 377.2 s`;
`paper.md` lines 182, 209). -/
theorem throughput_witness_table2 :
    totalThroughput 22676 377.2 < throughputA 22676 822 355.5 :=
  totalThroughput_lt_throughputA (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2211_16450
