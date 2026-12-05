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
public import Papers.arxiv_2206_09424.PackedEval
public import Papers.arxiv_2206_09424.Tables
import Mathlib.Tactic.NormNum

/-!
# Full 255-Row Differential Distribution Table Verification for Proposed Sbox-1 (`arXiv:2206.09424`)

This module verifies over all `255` nonzero input differences `Δx ∈ 𝔽₂⁸ \ {0}` and all `256` output
differences `Δy ∈ 𝔽₂⁸` via the GMP base-256 packed differential histogram (`BitTree.dpRowHalfLe`)
purely inside the Lean 4 kernel that:

* `sbox1_diffUniformity`: the exact differential uniformity of Table 1a (Proposed Sbox-1) is `10`
  (attained at `Δx = 7`, `Δy = 18`).
* `sbox1_maxDiffProb`: **Section 4.5, Table 4 (`paper.md:288–311`)** — the exact maximum
  Differential Approximation Probability of Proposed Sbox-1 is `10 / 256 = 5 / 128 = 0.0390625`.
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Cslib.Crypto

private def sbox1DpHalfLe5 (k : ℕ) : Bool := sbox1Tree.dpRowHalfLe k 5

private theorem sbox1_dp_0a : BitTree.checkRange sbox1DpHalfLe5 1 7 = true := Eq.refl true
private theorem sbox1_dp_0b : BitTree.checkRange sbox1DpHalfLe5 8 8 = true := Eq.refl true
private theorem sbox1_dp_1a : BitTree.checkRange sbox1DpHalfLe5 16 8 = true := Eq.refl true
private theorem sbox1_dp_1b : BitTree.checkRange sbox1DpHalfLe5 24 8 = true := Eq.refl true
private theorem sbox1_dp_2a : BitTree.checkRange sbox1DpHalfLe5 32 8 = true := Eq.refl true
private theorem sbox1_dp_2b : BitTree.checkRange sbox1DpHalfLe5 40 8 = true := Eq.refl true
private theorem sbox1_dp_3a : BitTree.checkRange sbox1DpHalfLe5 48 8 = true := Eq.refl true
private theorem sbox1_dp_3b : BitTree.checkRange sbox1DpHalfLe5 56 8 = true := Eq.refl true
private theorem sbox1_dp_4a : BitTree.checkRange sbox1DpHalfLe5 64 8 = true := Eq.refl true
private theorem sbox1_dp_4b : BitTree.checkRange sbox1DpHalfLe5 72 8 = true := Eq.refl true
private theorem sbox1_dp_5a : BitTree.checkRange sbox1DpHalfLe5 80 8 = true := Eq.refl true
private theorem sbox1_dp_5b : BitTree.checkRange sbox1DpHalfLe5 88 8 = true := Eq.refl true
private theorem sbox1_dp_6a : BitTree.checkRange sbox1DpHalfLe5 96 8 = true := Eq.refl true
private theorem sbox1_dp_6b : BitTree.checkRange sbox1DpHalfLe5 104 8 = true := Eq.refl true
private theorem sbox1_dp_7a : BitTree.checkRange sbox1DpHalfLe5 112 8 = true := Eq.refl true
private theorem sbox1_dp_7b : BitTree.checkRange sbox1DpHalfLe5 120 8 = true := Eq.refl true
private theorem sbox1_dp_8a : BitTree.checkRange sbox1DpHalfLe5 128 8 = true := Eq.refl true
private theorem sbox1_dp_8b : BitTree.checkRange sbox1DpHalfLe5 136 8 = true := Eq.refl true
private theorem sbox1_dp_9a : BitTree.checkRange sbox1DpHalfLe5 144 8 = true := Eq.refl true
private theorem sbox1_dp_9b : BitTree.checkRange sbox1DpHalfLe5 152 8 = true := Eq.refl true
private theorem sbox1_dp_10a : BitTree.checkRange sbox1DpHalfLe5 160 8 = true := Eq.refl true
private theorem sbox1_dp_10b : BitTree.checkRange sbox1DpHalfLe5 168 8 = true := Eq.refl true
private theorem sbox1_dp_11a : BitTree.checkRange sbox1DpHalfLe5 176 8 = true := Eq.refl true
private theorem sbox1_dp_11b : BitTree.checkRange sbox1DpHalfLe5 184 8 = true := Eq.refl true
private theorem sbox1_dp_12a : BitTree.checkRange sbox1DpHalfLe5 192 8 = true := Eq.refl true
private theorem sbox1_dp_12b : BitTree.checkRange sbox1DpHalfLe5 200 8 = true := Eq.refl true
private theorem sbox1_dp_13a : BitTree.checkRange sbox1DpHalfLe5 208 8 = true := Eq.refl true
private theorem sbox1_dp_13b : BitTree.checkRange sbox1DpHalfLe5 216 8 = true := Eq.refl true
private theorem sbox1_dp_14a : BitTree.checkRange sbox1DpHalfLe5 224 8 = true := Eq.refl true
private theorem sbox1_dp_14b : BitTree.checkRange sbox1DpHalfLe5 232 8 = true := Eq.refl true
private theorem sbox1_dp_15a : BitTree.checkRange sbox1DpHalfLe5 240 8 = true := Eq.refl true
private theorem sbox1_dp_15b : BitTree.checkRange sbox1DpHalfLe5 248 8 = true := Eq.refl true

private theorem combineRange {P : ℕ → Bool} {a b k₁ k₂ k : ℕ}
    (hb : b = a + k₁) (hk : k = k₁ + k₂)
    (h1 : BitTree.checkRange P a k₁ = true) (h2 : BitTree.checkRange P b k₂ = true) :
    BitTree.checkRange P a k = true := by
  subst hb
  subst hk
  exact checkRange_append h1 h2

/-- Exact differential uniformity of Table 1a (Proposed Sbox-1) is `10` (attained at
`Δx = 7`, `Δy = 18`). -/
theorem sbox1_diffUniformity : diffUniformity sbox1 = 10 := by
  have hall : ∀ b : Byte, b ≠ 0 → sbox1Tree.dpRowHalfLe b.val 5 = true :=
    forall_nonzero_byte_of_16_chunks sbox1DpHalfLe5 (fun _ _ _ hk ↦ hk)
      (combineRange rfl rfl sbox1_dp_0a sbox1_dp_0b)
      (combineRange rfl rfl sbox1_dp_1a sbox1_dp_1b)
      (combineRange rfl rfl sbox1_dp_2a sbox1_dp_2b)
      (combineRange rfl rfl sbox1_dp_3a sbox1_dp_3b)
      (combineRange rfl rfl sbox1_dp_4a sbox1_dp_4b)
      (combineRange rfl rfl sbox1_dp_5a sbox1_dp_5b)
      (combineRange rfl rfl sbox1_dp_6a sbox1_dp_6b)
      (combineRange rfl rfl sbox1_dp_7a sbox1_dp_7b)
      (combineRange rfl rfl sbox1_dp_8a sbox1_dp_8b)
      (combineRange rfl rfl sbox1_dp_9a sbox1_dp_9b)
      (combineRange rfl rfl sbox1_dp_10a sbox1_dp_10b)
      (combineRange rfl rfl sbox1_dp_11a sbox1_dp_11b)
      (combineRange rfl rfl sbox1_dp_12a sbox1_dp_12b)
      (combineRange rfl rfl sbox1_dp_13a sbox1_dp_13b)
      (combineRange rfl rfl sbox1_dp_14a sbox1_dp_14b)
      (combineRange rfl rfl sbox1_dp_15a sbox1_dp_15b)
  apply diffUniformity_eq_of_bounds
  · intro Δx hΔx Δy
    set b : Byte := BitString.equivFin 8 Δx
    have hb : b ≠ 0 := by
      intro h0
      apply hΔx
      have h0' : BitString.equivFin 8 (0 : BitString 8) = 0 :=
        Fin.ext (BitString.val_equivFin_false 8)
      exact (BitString.equivFin 8).injective (h0.trans h0'.symm)
    have hnat : BitTree.natToBitString8 b.val = Δx := by
      rw [BitTree.natToBitString8_eq_equivFin_symm, Equiv.symm_apply_apply]
    have hle := BitTree.dpCount_le_of_dpRowHalfLe sbox1Tree sbox1Tree_lt b.val 5
      (by rwa [hnat]) (hall b hb) Δy
    rw [hnat, ← sbox1_eq] at hle
    exact hle
  · set Δx : BitString 8 := BitTree.natToBitString8 7
    set Δy : BitString 8 := BitTree.natToBitString8 18
    have hΔx : Δx ≠ 0 := by
      intro h0
      have h7 : (7 : Byte) = 0 := by
        have h1 := congrArg (BitString.equivFin 8) h0
        have heq : BitString.equivFin 8 Δx = (7 : Byte) := by
          dsimp only [Δx]
          rw [show (7 : ℕ) = (7 : Byte).val from rfl, BitTree.natToBitString8_eq_equivFin_symm,
            Equiv.apply_symm_apply]
        have h0' : BitString.equivFin 8 (0 : BitString 8) = 0 :=
          Fin.ext (BitString.val_equivFin_false 8)
        exact heq.symm.trans (h1.trans h0')
      exact absurd h7 (by decide)
    refine ⟨Δx, Δy, hΔx, ?_⟩
    rw [sbox1_eq, BitTree.dpCount_eq_two_mul_halfDigit sbox1Tree sbox1Tree_lt 7 18 hΔx (by omega)]
    have h5 : (BitTree.halfSumPow256Xor 7 128 sbox1Tree / 256 ^ 18) % 256 = 5 := Eq.refl 5
    rw [h5]

/-- **Section 4.5, Table 4 (`paper.md:288–311`)**: the exact maximum Differential Approximation
Probability of Table 1a (Proposed Sbox-1) is `10 / 256 = 5 / 128 = 0.0390625`. -/
theorem sbox1_maxDiffProb : maxDiffProb sbox1 = 5 / 128 := by
  rw [maxDiffProb_eq_div, sbox1_diffUniformity]
  norm_num

end Papers.arxiv_2206_09424
