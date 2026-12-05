module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Fahad Khan, Khalid Saleem,
   Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif
   Gondal, "Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption
   Algorithms", arXiv:2206.09424, https://arxiv.org/abs/2206.09424, DOI:
   https://doi.org/10.32604/cmc.2022.027655. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09424.BitTree
public import Papers.arxiv_2206_09424.Cryptanalysis
public import Papers.arxiv_2206_09424.Defs
public import Papers.arxiv_2206_09424.Nonlinearity
public import Papers.arxiv_2206_09424.PackedEval
public import Papers.arxiv_2206_09424.Tables
import Mathlib.Tactic.NormNum

/-!
# Full 255-Component Linear Approximation Verification for Optimized Sbox-3 (`arXiv:2206.09424`)

This module verifies over all `255` nonzero output linear masks `β ∈ 𝔽₂⁸ \ {0}` (and all `256`
input masks `φ ∈ 𝔽₂⁸`) via the GMP base-1024 packed Fast Walsh–Hadamard Transform
(`BitTree.walshPackLe`) purely inside the Lean 4 kernel that:

* `sbox3_maxComponentAbsWalshNat`: `max_{β ≠ 0, φ} |S_{β · sbox3}(φ)| = 72` (attained at `β = 7`).
* `sbox3_minNonlinearity`: the cryptographic minimum component nonlinearity of Optimized Sbox-3 is
  `92`.
* `sbox3_linearApproxProb`: **Section 4.4 (`paper.md:277`)** — the exact Linear Approximation
  Probability of Optimized Sbox-3 (Table 1c) is `9 / 64 = 0.140625`, matching the paper's printed
  value identically.
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Cslib.Crypto

private def sbox3WalshPackLe72 (k : ℕ) : Bool := sbox3Tree.walshPackLe k 72

private theorem sbox3_wp0 : BitTree.checkRangeIf sbox3WalshPackLe72 1 31 = true := Eq.refl true
private theorem sbox3_wp1 : BitTree.checkRangeIf sbox3WalshPackLe72 32 32 = true := Eq.refl true
private theorem sbox3_wp2 : BitTree.checkRangeIf sbox3WalshPackLe72 64 32 = true := Eq.refl true
private theorem sbox3_wp3 : BitTree.checkRangeIf sbox3WalshPackLe72 96 32 = true := Eq.refl true
private theorem sbox3_wp4 : BitTree.checkRangeIf sbox3WalshPackLe72 128 32 = true := Eq.refl true
private theorem sbox3_wp5 : BitTree.checkRangeIf sbox3WalshPackLe72 160 32 = true := Eq.refl true
private theorem sbox3_wp6 : BitTree.checkRangeIf sbox3WalshPackLe72 192 32 = true := Eq.refl true
private theorem sbox3_wp7 : BitTree.checkRangeIf sbox3WalshPackLe72 224 32 = true := Eq.refl true

private theorem forall_nonzero_byte_of_8_chunks (f : ℕ → Bool)
    (h0 : BitTree.checkRangeIf f 1 31 = true)
    (h1 : BitTree.checkRangeIf f 32 32 = true)
    (h2 : BitTree.checkRangeIf f 64 32 = true)
    (h3 : BitTree.checkRangeIf f 96 32 = true)
    (h4 : BitTree.checkRangeIf f 128 32 = true)
    (h5 : BitTree.checkRangeIf f 160 32 = true)
    (h6 : BitTree.checkRangeIf f 192 32 = true)
    (h7 : BitTree.checkRangeIf f 224 32 = true)
    (b : Byte) (hb : b ≠ 0) : f b.val = true := by
  have hpos : 1 ≤ b.val := by
    by_contra h
    exact hb (Fin.ext (by change b.val = 0; omega))
  have hlt : b.val < 256 := b.isLt
  by_cases c0 : b.val < 32
  · exact (BitTree.checkRangeIf_eq_true_iff f 1 31).mp h0 b.val hpos c0
  · by_cases c1 : b.val < 64
    · exact (BitTree.checkRangeIf_eq_true_iff f 32 32).mp h1 b.val (by omega) c1
    · by_cases c2 : b.val < 96
      · exact (BitTree.checkRangeIf_eq_true_iff f 64 32).mp h2 b.val (by omega) c2
      · by_cases c3 : b.val < 128
        · exact (BitTree.checkRangeIf_eq_true_iff f 96 32).mp h3 b.val (by omega) c3
        · by_cases c4 : b.val < 160
          · exact (BitTree.checkRangeIf_eq_true_iff f 128 32).mp h4 b.val (by omega) c4
          · by_cases c5 : b.val < 192
            · exact (BitTree.checkRangeIf_eq_true_iff f 160 32).mp h5 b.val (by omega) c5
            · by_cases c6 : b.val < 224
              · exact (BitTree.checkRangeIf_eq_true_iff f 192 32).mp h6 b.val (by omega) c6
              · exact (BitTree.checkRangeIf_eq_true_iff f 224 32).mp h7 b.val (by omega) hlt

/-- Maximum component Walsh magnitude of Optimized Sbox-3 (Table 1c) is exactly `72` (attained at
output mask `β = 7`, input mask `φ = 226`). -/
theorem sbox3_maxComponentAbsWalshNat : maxComponentAbsWalshNat sbox3 = 72 := by
  have hall : ∀ b : Byte, b ≠ 0 → sbox3Tree.walshPackLe b.val 72 = true :=
    forall_nonzero_byte_of_8_chunks sbox3WalshPackLe72
      sbox3_wp0 sbox3_wp1 sbox3_wp2 sbox3_wp3
      sbox3_wp4 sbox3_wp5 sbox3_wp6 sbox3_wp7
  apply maxComponentAbsWalshNat_eq_of_bounds
  · intro β hβ
    set b : Byte := BitString.equivFin 8 β
    have hb : b ≠ 0 := by
      intro h0
      apply hβ
      have h0' : BitString.equivFin 8 (0 : BitString 8) = 0 :=
        Fin.ext (BitString.val_equivFin_false 8)
      exact (BitString.equivFin 8).injective (h0.trans h0'.symm)
    have hsymm : (BitString.equivFin 8).symm b = β := (BitString.equivFin 8).symm_apply_apply β
    rw [← hsymm, sbox3_eq]
    exact BitTree.maxAbsWalshNat_le_of_walshPackLe sbox3Tree sbox3Tree_lt b 72 (by omega)
      (hall b hb)
  · refine ⟨(BitString.equivFin 8).symm (7 : Byte), ?_, ?_⟩
    · intro h0
      have h7 : (7 : Byte) = 0 := by
        have h1 := congrArg (BitString.equivFin 8) h0
        rw [Equiv.apply_symm_apply] at h1
        have h0' : BitString.equivFin 8 (0 : BitString 8) = 0 :=
          Fin.ext (BitString.val_equivFin_false 8)
        exact h1.trans h0'
      exact absurd h7 (by decide)
    · rw [sbox3_eq]
      exact BitTree.maxAbsWalshNat_eq_of_walshAllLe_and_anyEq sbox3Tree sbox3Tree_lt (7 : Byte) 72
        (Eq.refl true) (Eq.refl true)

/-- Exact minimum component nonlinearity of Optimized Sbox-3 (Table 1c) over all `255` nonzero
output linear combinations is `92`. -/
theorem sbox3_minNonlinearity : sboxMinNonlinearity sbox3 = 92 := by
  rw [sboxMinNonlinearity_eq_sub_div_two (by omega), sbox3_maxComponentAbsWalshNat]
  norm_num

/-- **Section 4.4 (`paper.md:277`)**: the exact Linear Approximation Probability of Optimized
Sbox-3 (Table 1c) is `9 / 64 = 0.140625`, matching the paper's reported value identically. -/
theorem sbox3_linearApproxProb : linearApproxProb sbox3 = 9 / 64 := by
  have hdual := linearApproxProb_eq_of_bijective (by omega : 1 ≤ 8) sbox3Perm
  rw [coe_sbox3Perm, sbox3_minNonlinearity] at hdual
  rw [hdual]
  norm_num

end Papers.arxiv_2206_09424
