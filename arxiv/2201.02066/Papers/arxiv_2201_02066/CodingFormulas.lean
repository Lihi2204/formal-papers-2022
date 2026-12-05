module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar Khadir, "A simple coding-decoding algorithm for the Hamming code", arXiv:2201.02066 (v1),
https://arxiv.org/abs/2201.02066. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2201_02066.CodeBridge
public import Papers.arxiv_2201_02066.Sets

/-!
# Parity-Check, Syndrome, and Error-Location Formulas (`arXiv:2201.02066v1`)

This module formalizes the explicit parity-check, syndrome, and error-location formulas, their
block, stride, and quotient-remainder evaluations, their bridges to `TauCeti.binaryHammingCode`,
and the concrete worked examples from Omar Khadir, *"A simple coding-decoding algorithm for the
Hamming code"* (`arXiv:2201.02066v1`):

1. **Parity-check bits, syndrome bits, and decimal error location**:
   - `Papers.arxiv_2201_02066.parityCheckBit j k a`: modulo-`2` sum of `a u` over
     `hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}`.
   - `Papers.arxiv_2201_02066.syndromeBit j k a`: modulo-`2` sum of `a u` over
     `hammingSupportSet j (2 ^ k - 1)`.
   - `Papers.arxiv_2201_02066.errorLocation k a`: base-`2` integer
     `∑ j ∈ Finset.range k, syndromeBit j k a * 2 ^ j`, together with upper bound `< 2 ^ k`,
     binary bit extraction `Papers.arxiv_2201_02066.testBit_errorLocation`, and parity-check
     relations `Papers.arxiv_2201_02066.syndromeBit_eq_add_parityCheckBit` and
     `Papers.arxiv_2201_02066.syndromeBit_eq_zero_iff_parityCheckBit`.
2. **Block, stride, and quotient-remainder formulas**:
   - Double-sum coding and decoding formulas (`Papers.arxiv_2201_02066.two_pow_le_doubleSum`,
     `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_add_two_pow`,
     `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_sub`,
     `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_of_zero`,
     `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_split`,
     `Papers.arxiv_2201_02066.syndromeBit_eq_doubleSum`).
   - Stride-sum and quotient-remainder coding and decoding formulas
     (`Papers.arxiv_2201_02066.parityCheckBit_eq_strideSum`,
     `Papers.arxiv_2201_02066.syndromeBit_eq_strideSum`,
     `Papers.arxiv_2201_02066.parityCheckBit_eq_divSum`,
     `Papers.arxiv_2201_02066.syndromeBit_eq_divSum`).
3. **Bridges to `ZMod 2` and `TauCeti.binaryHammingCode`**:
   - Identification of `syndromeBit` with `TauCeti.hammingParityCheck`
     (`Papers.arxiv_2201_02066.cast_syndromeBit_eq_hammingParityCheck`), codeword membership
     characterizations (`Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_syndromeBit_eq_zero`,
     `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_errorLocation_eq_zero`,
     `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_parityCheckBit`), and single-error
     location recovery (`Papers.arxiv_2201_02066.errorLocation_eq_of_hammingDist_eq_one`,
     `Papers.arxiv_2201_02066.errorLocation_pos_of_hammingDist_eq_one`).
4. **Concrete worked examples**:
   - `15`-bit decoding example (`Papers.arxiv_2201_02066.example21Word`,
     `Papers.arxiv_2201_02066.example21_syndromes`,
     `Papers.arxiv_2201_02066.example21_errorLocation`,
     `Papers.arxiv_2201_02066.example21_corrected_mem_code`).
   - Minitel `127`-bit (`k = 7`, `j = 4`) block decomposition and coding/decoding bit formulas
     (`Papers.arxiv_2201_02066.minitel_table2_blocks`,
     `Papers.arxiv_2201_02066.minitel_coding_bit16`,
     `Papers.arxiv_2201_02066.minitel_decoding_bit4`).

## Main declarations

* `Papers.arxiv_2201_02066.parityCheckBit`, `Papers.arxiv_2201_02066.parityCheckBit_def`,
  `Papers.arxiv_2201_02066.parityCheckBit_lt_two`,
  `Papers.arxiv_2201_02066.syndromeBit`, `Papers.arxiv_2201_02066.syndromeBit_def`,
  `Papers.arxiv_2201_02066.syndromeBit_lt_two`,
  `Papers.arxiv_2201_02066.errorLocation`, `Papers.arxiv_2201_02066.errorLocation_def`,
  `Papers.arxiv_2201_02066.errorLocation_lt_two_pow`,
  `Papers.arxiv_2201_02066.testBit_errorLocation`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_add_parityCheckBit`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_zero_iff_parityCheckBit`.
* `Papers.arxiv_2201_02066.two_pow_le_doubleSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_add_two_pow`,
  `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_sub`,
  `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_of_zero`,
  `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_split`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_doubleSum`.
* `Papers.arxiv_2201_02066.parityCheckBit_eq_strideSum`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_strideSum`,
  `Papers.arxiv_2201_02066.parityCheckBit_eq_divSum`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_divSum`.
* `Papers.arxiv_2201_02066.cast_syndromeBit_eq_hammingParityCheck`,
  `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_syndromeBit_eq_zero`,
  `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_errorLocation_eq_zero`,
  `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_parityCheckBit`,
  `Papers.arxiv_2201_02066.errorLocation_eq_of_hammingDist_eq_one`,
  `Papers.arxiv_2201_02066.errorLocation_pos_of_hammingDist_eq_one`.
* `Papers.arxiv_2201_02066.example21Word`, `Papers.arxiv_2201_02066.example21Word_def`,
  `Papers.arxiv_2201_02066.example21_syndromes`,
  `Papers.arxiv_2201_02066.example21_errorLocation`,
  `Papers.arxiv_2201_02066.example21_corrected_mem_code`.
* `Papers.arxiv_2201_02066.minitel_table2_blocks`,
  `Papers.arxiv_2201_02066.minitel_coding_bit16`,
  `Papers.arxiv_2201_02066.minitel_decoding_bit4`.

## Source correspondence

* Section 2, Subsections 2.1–2.2 (`main.tex` lines 93–106):
  `Papers.arxiv_2201_02066.parityCheckBit`, `Papers.arxiv_2201_02066.syndromeBit`,
  `Papers.arxiv_2201_02066.errorLocation`, `Papers.arxiv_2201_02066.testBit_errorLocation`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_add_parityCheckBit`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_zero_iff_parityCheckBit`.
* Section 2, Subsection 2.3, Example 2.1 & Table 1 (`main.tex` lines 110–137):
  `Papers.arxiv_2201_02066.example21Word`, `Papers.arxiv_2201_02066.example21_syndromes`,
  `Papers.arxiv_2201_02066.example21_errorLocation`,
  `Papers.arxiv_2201_02066.example21_corrected_mem_code`.
* Section 3, Corollary 3.1, Eqs. (4)–(5) (`main.tex` lines 207–223) and Section 4, Algorithm 1
  (`main.tex` lines 346–352): `Papers.arxiv_2201_02066.two_pow_le_doubleSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_add_two_pow`,
  `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_sub`,
  `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_of_zero`,
  `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_split`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_doubleSum`.
* Section 3, Example 3.1 & Table 2 (`main.tex` lines 226–260):
  `Papers.arxiv_2201_02066.minitel_table2_blocks`,
  `Papers.arxiv_2201_02066.minitel_coding_bit16`,
  `Papers.arxiv_2201_02066.minitel_decoding_bit4`.
* Section 3, Corollary 3.2, Eqs. (7)–(8) (`main.tex` lines 278–298):
  `Papers.arxiv_2201_02066.parityCheckBit_eq_strideSum`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_strideSum`.
* Section 3, Corollary 3.3, Eqs. (10)–(11) (`main.tex` lines 304–316):
  `Papers.arxiv_2201_02066.parityCheckBit_eq_divSum`,
  `Papers.arxiv_2201_02066.syndromeBit_eq_divSum`.
* Section 4, Algorithms 1–2 (`main.tex` lines 332–391) & `TauCeti.binaryHammingCode` bridge:
  `Papers.arxiv_2201_02066.cast_syndromeBit_eq_hammingParityCheck`,
  `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_syndromeBit_eq_zero`,
  `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_errorLocation_eq_zero`,
  `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_parityCheckBit`,
  `Papers.arxiv_2201_02066.errorLocation_eq_of_hammingDist_eq_one`,
  `Papers.arxiv_2201_02066.errorLocation_pos_of_hammingDist_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02066

open TauCeti

/-! ### Parity-check bits, syndrome bits, and decimal error location -/

section CoreFormulas

/-- The `j`-th parity-check bit of a `1`-based sequence `a : ℕ → ℕ` for redundancy `k`, defined
as the modulo-`2` sum of `a u` over `hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}`. -/
def parityCheckBit (j k : ℕ) (a : ℕ → ℕ) : ℕ :=
  (∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, a u) % 2

/-- Definitional expansion of `Papers.arxiv_2201_02066.parityCheckBit`. -/
theorem parityCheckBit_def (j k : ℕ) (a : ℕ → ℕ) :
    parityCheckBit j k a = (∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, a u) % 2 := rfl

/-- Every parity-check bit `parityCheckBit j k a` is strictly less than `2`. -/
theorem parityCheckBit_lt_two (j k : ℕ) (a : ℕ → ℕ) :
    parityCheckBit j k a < 2 := by
  rw [parityCheckBit_def]
  exact Nat.mod_lt _ (by decide)

/-- The `j`-th syndrome bit of a `1`-based sequence `a : ℕ → ℕ` for redundancy `k`, defined as
the modulo-`2` sum of `a u` over `hammingSupportSet j (2 ^ k - 1)`. -/
def syndromeBit (j k : ℕ) (a : ℕ → ℕ) : ℕ :=
  (∑ u ∈ hammingSupportSet j (2 ^ k - 1), a u) % 2

/-- Definitional expansion of `Papers.arxiv_2201_02066.syndromeBit`. -/
theorem syndromeBit_def (j k : ℕ) (a : ℕ → ℕ) :
    syndromeBit j k a = (∑ u ∈ hammingSupportSet j (2 ^ k - 1), a u) % 2 := rfl

/-- Every syndrome bit `syndromeBit j k a` is strictly less than `2`. -/
theorem syndromeBit_lt_two (j k : ℕ) (a : ℕ → ℕ) :
    syndromeBit j k a < 2 := by
  rw [syndromeBit_def]
  exact Nat.mod_lt _ (by decide)

/-- The decimal error location `∑ j ∈ Finset.range k, syndromeBit j k a * 2 ^ j` computed from
the `k` syndrome bits of `a : ℕ → ℕ`. -/
def errorLocation (k : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, syndromeBit j k a * 2 ^ j

/-- Definitional expansion of `Papers.arxiv_2201_02066.errorLocation`. -/
theorem errorLocation_def (k : ℕ) (a : ℕ → ℕ) :
    errorLocation k a = ∑ j ∈ Finset.range k, syndromeBit j k a * 2 ^ j := rfl

private lemma sum_range_two_pow_lt (k : ℕ) : ∑ j ∈ Finset.range k, 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- The decimal error location `errorLocation k a` is strictly less than `2 ^ k`. -/
@[simp]
theorem errorLocation_lt_two_pow (k : ℕ) (a : ℕ → ℕ) :
    errorLocation k a < 2 ^ k := by
  rw [errorLocation_def]
  have hle : ∑ j ∈ Finset.range k, syndromeBit j k a * 2 ^ j ≤ ∑ j ∈ Finset.range k, 2 ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlt : syndromeBit j k a < 2 := syndromeBit_lt_two j k a
    exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ j) (Nat.le_of_lt_succ hlt)) (one_mul (2 ^ j)).le
  exact Nat.lt_of_le_of_lt hle (sum_range_two_pow_lt k)

/-- For `j < k`, the `j`-th binary digit of `errorLocation k a` is `true` if and only if
`syndromeBit j k a = 1`. -/
theorem testBit_errorLocation {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    (errorLocation k a).testBit j = decide (syndromeBit j k a = 1) := by
  rw [errorLocation_def]
  have hsum :
      ∑ m ∈ Finset.range k, syndromeBit m k a * 2 ^ m =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ syndromeBit (m : ℕ) k a = 1),
          2 ^ (m : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ syndromeBit m k a * 2 ^ m) k, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlt : syndromeBit (m : ℕ) k a < 2 := syndromeBit_lt_two (m : ℕ) k a
    rcases (by omega : syndromeBit (m : ℕ) k a = 0 ∨ syndromeBit (m : ℕ) k a = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum, Nat.testBit_sum_fin_two_pow _ ⟨j, hj⟩]
  simp

/-- For `j < k`, the `j`-th syndrome bit equals `(a (2 ^ j) + parityCheckBit j k a) % 2`. -/
theorem syndromeBit_eq_add_parityCheckBit {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    syndromeBit j k a = (a (2 ^ j) + parityCheckBit j k a) % 2 := by
  rw [syndromeBit_def, parityCheckBit_def]
  have hmem : 2 ^ j ∈ hammingSupportSet j (2 ^ k - 1) :=
    two_pow_mem_hammingSupportSet_iff.mpr ⟨hj, rfl⟩
  have hsum :
      ∑ u ∈ hammingSupportSet j (2 ^ k - 1), a u =
        a (2 ^ j) + ∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, a u := by
    rw [← Finset.erase_eq]
    exact (Finset.add_sum_erase (hammingSupportSet j (2 ^ k - 1)) a hmem).symm
  rw [hsum, Nat.add_mod_mod]

/-- For `j < k`, `syndromeBit j k a = 0` if and only if
`parityCheckBit j k a = a (2 ^ j) % 2`. -/
theorem syndromeBit_eq_zero_iff_parityCheckBit {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    syndromeBit j k a = 0 ↔ parityCheckBit j k a = a (2 ^ j) % 2 := by
  rw [syndromeBit_eq_add_parityCheckBit hj a, Nat.add_mod]
  have hp : parityCheckBit j k a < 2 := parityCheckBit_lt_two j k a
  have ha : a (2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

end CoreFormulas

/-! ### Double-sum, stride-sum, and quotient-remainder formulas -/

section SumFormulas

/-- For any `j k : ℕ` and `a : ℕ → ℕ`, the entry `a (2 ^ j)` is bounded above by the full
block double sum over `0 ≤ α ≤ 2 ^ (k - j - 1) - 1` and `0 ≤ i ≤ 2 ^ j - 1`. -/
theorem two_pow_le_doubleSum (j k : ℕ) (a : ℕ → ℕ) :
    a (2 ^ j) ≤
      ∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
        ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i) := by
  have hi0 : 0 ∈ Finset.Icc 0 (2 ^ j - 1) := Finset.left_mem_Icc.mpr (Nat.zero_le _)
  have hα0 : 0 ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1) := Finset.left_mem_Icc.mpr (Nat.zero_le _)
  have hinner :
      a (2 ^ j) ≤ ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j 0 i) := by
    calc
      a (2 ^ j) = a (hammingBlockIndex j 0 0) := by rw [hammingBlockIndex_zero_zero]
      _ ≤ ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j 0 i) :=
        Finset.single_le_sum (f := fun i ↦ a (hammingBlockIndex j 0 i))
          (fun _ _ ↦ Nat.zero_le _) hi0
  exact hinner.trans
    (Finset.single_le_sum
      (f := fun α ↦ ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i))
      (fun _ _ ↦ Nat.zero_le _) hα0)

/-- Adding `f (2 ^ j)` to the punctured sum over `hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}`
recovers the full block double sum for `j < k`. -/
theorem sum_hammingSupportSet_sdiff_two_pow_add_two_pow {M : Type*} [AddCommMonoid M]
    {j k : ℕ} (hj : j < k) (f : ℕ → M) :
    (∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, f u) + f (2 ^ j) =
      ∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
        ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), f (hammingBlockIndex j α i) := by
  have hmem : 2 ^ j ∈ hammingSupportSet j (2 ^ k - 1) :=
    two_pow_mem_hammingSupportSet_iff.mpr ⟨hj, rfl⟩
  have hk : 1 ≤ k := by omega
  calc
    (∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, f u) + f (2 ^ j)
      = f (2 ^ j) + ∑ u ∈ (hammingSupportSet j (2 ^ k - 1)).erase (2 ^ j), f u := by
        rw [add_comm, Finset.erase_eq]
    _ = ∑ u ∈ hammingSupportSet j (2 ^ k - 1), f u :=
        Finset.add_sum_erase (hammingSupportSet j (2 ^ k - 1)) f hmem
    _ = ∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
          ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), f (hammingBlockIndex j α i) :=
        sum_hammingSupportSet_eq_doubleSum hk hj f

/-- For `j < k`, `parityCheckBit j k a` equals the full block double sum minus `a (2 ^ j)`
reduced modulo `2`. -/
theorem parityCheckBit_eq_doubleSum_sub {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    parityCheckBit j k a =
      ((∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
          ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i)) - a (2 ^ j)) % 2 := by
  rw [parityCheckBit_def]
  have hsum :
      ∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, a u =
        (∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
          ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i)) - a (2 ^ j) :=
    Nat.eq_sub_of_add_eq (sum_hammingSupportSet_sdiff_two_pow_add_two_pow hj a)
  rw [hsum]

/-- When `j < k` and `a (2 ^ j) = 0`, `parityCheckBit j k a` equals the full block double sum
reduced modulo `2`. -/
theorem parityCheckBit_eq_doubleSum_of_zero {j k : ℕ} (hj : j < k) {a : ℕ → ℕ}
    (ha : a (2 ^ j) = 0) :
    parityCheckBit j k a =
      (∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
        ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i)) % 2 := by
  rw [parityCheckBit_eq_doubleSum_sub hj a, ha, Nat.sub_zero]

/-- For `j < k`, `parityCheckBit j k a` equals the split block double sum (omitting `(0, 0)`)
reduced modulo `2`. -/
theorem parityCheckBit_eq_doubleSum_split {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    parityCheckBit j k a =
      ((∑ i ∈ Finset.Icc 1 (2 ^ j - 1), a (hammingBlockIndex j 0 i)) +
        ∑ α ∈ Finset.Icc 1 (2 ^ (k - j - 1) - 1),
          ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i)) % 2 := by
  rw [parityCheckBit_def, sum_hammingSupportSet_sdiff_two_pow_eq_doubleSum (by omega) hj a]

/-- For `j < k`, `syndromeBit j k a` equals the full block double sum reduced modulo `2`. -/
theorem syndromeBit_eq_doubleSum {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    syndromeBit j k a =
      (∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
        ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i)) % 2 := by
  rw [syndromeBit_def, sum_hammingSupportSet_eq_doubleSum (by omega) hj a]

/-- For `j < k`, `parityCheckBit j k a` equals the stride-indexed sum over
`1 ≤ i ≤ 2 ^ (k - 1) - 1` reduced modulo `2`. -/
theorem parityCheckBit_eq_strideSum {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    parityCheckBit j k a =
      (∑ i ∈ Finset.Icc 1 (2 ^ (k - 1) - 1), a (hammingStrideIndex j i)) % 2 := by
  rw [parityCheckBit_def, sum_hammingSupportSet_sdiff_two_pow_eq_strideSum (by omega) hj a]

/-- For `j < k`, `syndromeBit j k a` equals the stride-indexed sum over
`0 ≤ i ≤ 2 ^ (k - 1) - 1` reduced modulo `2`. -/
theorem syndromeBit_eq_strideSum {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    syndromeBit j k a =
      (∑ i ∈ Finset.Icc 0 (2 ^ (k - 1) - 1), a (hammingStrideIndex j i)) % 2 := by
  rw [syndromeBit_def, sum_hammingSupportSet_eq_strideSum (by omega) hj a]

/-- For `j < k`, `parityCheckBit j k a` equals the quotient-remainder sum over
`1 ≤ i ≤ 2 ^ (k - 1) - 1` reduced modulo `2`. -/
theorem parityCheckBit_eq_divSum {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    parityCheckBit j k a =
      (∑ i ∈ Finset.Icc 1 (2 ^ (k - 1) - 1), a (2 ^ j * (1 + i / 2 ^ j) + i)) % 2 := by
  rw [parityCheckBit_def, sum_hammingSupportSet_sdiff_two_pow_eq_divSum (by omega) hj a]

/-- For `j < k`, `syndromeBit j k a` equals the quotient-remainder sum over
`0 ≤ i ≤ 2 ^ (k - 1) - 1` reduced modulo `2`. -/
theorem syndromeBit_eq_divSum {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    syndromeBit j k a =
      (∑ i ∈ Finset.Icc 0 (2 ^ (k - 1) - 1), a (2 ^ j * (1 + i / 2 ^ j) + i)) % 2 := by
  rw [syndromeBit_def, sum_hammingSupportSet_eq_divSum (by omega) hj a]

end SumFormulas

/-! ### Bridges to `ZMod 2` and `TauCeti.binaryHammingCode` -/

section CodeBridges

/-- Casting `syndromeBit (j : ℕ) k b` to `ZMod 2` recovers the `j`-th coordinate of
`hammingParityCheck k (toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2))`. -/
theorem cast_syndromeBit_eq_hammingParityCheck (k : ℕ) (b : ℕ → ℕ) (j : Fin k) :
    (syndromeBit (j : ℕ) k b : ZMod 2) =
      hammingParityCheck k (toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2)) j := by
  rw [syndromeBit_def, hammingParityCheck_toNonzeroBitVecWord, ← hammingSupportSet_def]
  rw [ZMod.natCast_mod, Nat.cast_sum]

/-- An embedded `1`-based word `toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2))` belongs to
`binaryHammingCode k` if and only if all `k` syndrome bits `syndromeBit j k b` vanish. -/
theorem mem_binaryHammingCode_iff_syndromeBit_eq_zero (k : ℕ) (b : ℕ → ℕ) :
    toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2)) ∈ binaryHammingCode k ↔
      ∀ j < k, syndromeBit j k b = 0 := by
  rw [binaryHammingCode_def, LinearMap.mem_ker, funext_iff]
  simp_rw [Pi.zero_apply, ← cast_syndromeBit_eq_hammingParityCheck]
  rw [Fin.forall_iff]
  refine forall₂_congr fun j _ ↦ ?_
  have hlt : syndromeBit j k b < 2 := syndromeBit_lt_two j k b
  rcases (by omega : syndromeBit j k b = 0 ∨ syndromeBit j k b = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- An embedded `1`-based word `toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2))` belongs to
`binaryHammingCode k` if and only if `errorLocation k b = 0`. -/
theorem mem_binaryHammingCode_iff_errorLocation_eq_zero (k : ℕ) (b : ℕ → ℕ) :
    toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2)) ∈ binaryHammingCode k ↔
      errorLocation k b = 0 := by
  rw [mem_binaryHammingCode_iff_syndromeBit_eq_zero, errorLocation_def, Finset.sum_eq_zero_iff]
  simp_rw [Finset.mem_range]
  refine forall₂_congr fun j _ ↦ ?_
  simp

/-- An embedded `1`-based word `toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2))` belongs to
`binaryHammingCode k` if and only if `parityCheckBit j k b = b (2 ^ j) % 2` for all `j < k`. -/
theorem mem_binaryHammingCode_iff_parityCheckBit (k : ℕ) (b : ℕ → ℕ) :
    toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2)) ∈ binaryHammingCode k ↔
      ∀ j < k, parityCheckBit j k b = b (2 ^ j) % 2 := by
  rw [mem_binaryHammingCode_iff_syndromeBit_eq_zero]
  refine forall₂_congr fun j hj ↦ ?_
  exact syndromeBit_eq_zero_iff_parityCheckBit hj b

/-- If `c ∈ binaryHammingCode k` and `toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2))` has
Hamming distance `1` from `c`, then there is a unique `1`-based error position `e : posIcc k`
where the two words differ by `Pi.single (posIccEquivNonzeroBitVec k e) 1`, and
`errorLocation k b = e.1`. -/
theorem errorLocation_eq_of_hammingDist_eq_one {k : ℕ} {c : NonzeroBitVec k → ZMod 2}
    (hc : c ∈ binaryHammingCode k) {b : ℕ → ℕ}
    (hdist : hammingDist c (toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2)) = 1) :
    ∃! e : posIcc k,
      toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2)) =
        c + Pi.single (posIccEquivNonzeroBitVec k e) 1 ∧ errorLocation k b = e.1 := by
  let w : NonzeroBitVec k → ZMod 2 := toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2)
  obtain ⟨⟨v₀, hv₀, hv₀_uniq⟩, hsyn⟩ := syndrome_eq_errorPos_of_hammingDist_eq_one hc hdist
  let e₀ : posIcc k := (posIccEquivNonzeroBitVec k).symm v₀
  have he₀_apply : posIccEquivNonzeroBitVec k e₀ = v₀ :=
    (posIccEquivNonzeroBitVec k).apply_symm_apply v₀
  have herr : errorLocation k b = e₀.1 := by
    have hsum_val := hsyn v₀ hv₀
    rw [errorLocation_def, ← Fin.sum_univ_eq_sum_range (fun j ↦ syndromeBit j k b * 2 ^ j) k]
    rw [← hsum_val]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← cast_syndromeBit_eq_hammingParityCheck k b j,
      ZMod.val_natCast_of_lt (syndromeBit_lt_two (j : ℕ) k b)]
  refine ⟨e₀, ⟨by rw [he₀_apply]; exact hv₀, herr⟩, ?_⟩
  rintro e ⟨he_eq, _⟩
  apply (posIccEquivNonzeroBitVec k).injective
  rw [he₀_apply]
  exact hv₀_uniq (posIccEquivNonzeroBitVec k e) he_eq

/-- If `c ∈ binaryHammingCode k` and `toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2))` has
Hamming distance `1` from `c`, then `0 < errorLocation k b`. -/
theorem errorLocation_pos_of_hammingDist_eq_one {k : ℕ} {c : NonzeroBitVec k → ZMod 2}
    (hc : c ∈ binaryHammingCode k) {b : ℕ → ℕ}
    (hdist : hammingDist c (toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2)) = 1) :
    0 < errorLocation k b := by
  obtain ⟨e, ⟨_, he⟩, _⟩ := errorLocation_eq_of_hammingDist_eq_one hc hdist
  rw [he]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one e.2.1

end CodeBridges

/-! ### Concrete worked examples -/

section Examples

/-- The `15`-bit received message `[0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1]` indexed from
`1` to `15` (and `0` outside `{1, …, 15}`). -/
def example21Word : ℕ → ℕ := fun u ↦
  match u with
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 1
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 1
  | _ => 0

/-- Definitional expansion of `Papers.arxiv_2201_02066.example21Word`. -/
theorem example21Word_def :
    example21Word = fun u ↦
      match u with
      | 1 => 0
      | 2 => 1
      | 3 => 1
      | 4 => 0
      | 5 => 1
      | 6 => 0
      | 7 => 0
      | 8 => 0
      | 9 => 1
      | 10 => 0
      | 11 => 1
      | 12 => 1
      | 13 => 0
      | 14 => 0
      | 15 => 1
      | _ => 0 := rfl

/-- The four syndrome bits of `example21Word` for `k = 4` are `(1, 0, 1, 0)`. -/
theorem example21_syndromes :
    syndromeBit 0 4 example21Word = 1 ∧
      syndromeBit 1 4 example21Word = 0 ∧
      syndromeBit 2 4 example21Word = 1 ∧
      syndromeBit 3 4 example21Word = 0 := by
  decide

/-- The decimal error location of `example21Word` for `k = 4` is `5`. -/
theorem example21_errorLocation :
    errorLocation 4 example21Word = 5 := by
  decide

/-- Flipping bit `5` of `example21Word` yields a codeword in `binaryHammingCode 4`. -/
theorem example21_corrected_mem_code :
    toNonzeroBitVecWord 4
        (fun u ↦ ((if u = 5 then 0 else example21Word u : ℕ) : ZMod 2)) ∈
      binaryHammingCode 4 := by
  rw [mem_binaryHammingCode_iff_syndromeBit_eq_zero]
  decide

private lemma minitel_block_image_eq (α : ℕ) :
    (Finset.Icc 0 15).image (hammingBlockIndex 4 α) =
      Finset.Icc ((2 * α + 1) * 16) ((2 * α + 1) * 16 + 15) := by
  ext u
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩
    rw [hammingBlockIndex_def, show 2 ^ 4 = 16 by decide]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨u - (2 * α + 1) * 16, ⟨Nat.zero_le _, by omega⟩, ?_⟩
    rw [hammingBlockIndex_def, show 2 ^ 4 = 16 by decide]
    omega

private lemma minitel_supportSet_eq :
    hammingSupportSet 4 127 =
      Finset.Icc 16 31 ∪ Finset.Icc 48 63 ∪ Finset.Icc 80 95 ∪ Finset.Icc 112 127 := by
  ext u
  rw [mem_hammingSupportSet_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  rw [show 2 ^ 4 = 16 by decide]
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- For `k = 7` (`n = 127`) and `j = 4`, the four blocks `(2 * α + 1) * 16 + i` (`0 ≤ i ≤ 15`)
for `α ∈ {0, 1, 2, 3}` are `Icc 16 31`, `Icc 48 63`, `Icc 80 95`, and `Icc 112 127`, and their
union is `hammingSupportSet 4 127` of cardinality `64`. -/
theorem minitel_table2_blocks :
    (Finset.Icc 0 15).image (hammingBlockIndex 4 0) = Finset.Icc 16 31 ∧
      (Finset.Icc 0 15).image (hammingBlockIndex 4 1) = Finset.Icc 48 63 ∧
      (Finset.Icc 0 15).image (hammingBlockIndex 4 2) = Finset.Icc 80 95 ∧
      (Finset.Icc 0 15).image (hammingBlockIndex 4 3) = Finset.Icc 112 127 ∧
      hammingSupportSet 4 127 =
        Finset.Icc 16 31 ∪ Finset.Icc 48 63 ∪ Finset.Icc 80 95 ∪ Finset.Icc 112 127 ∧
      (hammingSupportSet 4 127).card = 64 := by
  refine ⟨minitel_block_image_eq 0, minitel_block_image_eq 1,
    minitel_block_image_eq 2, minitel_block_image_eq 3, minitel_supportSet_eq, ?_⟩
  have hcard : (hammingSupportSet 4 (2 ^ 7 - 1)).card = 2 ^ (7 - 1) :=
    card_hammingSupportSet (by decide) (by decide)
  exact hcard

/-- For `k = 7` (`n = 127`), the parity-check bit `parityCheckBit 4 7 a` at position `2 ^ 4 = 16`
is the modulo-`2` sum of `a u` over `Icc 17 31`, `Icc 48 63`, `Icc 80 95`, and `Icc 112 127`. -/
theorem minitel_coding_bit16 (a : ℕ → ℕ) :
    parityCheckBit 4 7 a =
      ((∑ u ∈ Finset.Icc 17 31, a u) +
        (∑ u ∈ Finset.Icc 48 63, a u) +
        (∑ u ∈ Finset.Icc 80 95, a u) +
        (∑ u ∈ Finset.Icc 112 127, a u)) % 2 := by
  rw [parityCheckBit_def]
  have h127 : 2 ^ 7 - 1 = 127 := by decide
  have h16 : 2 ^ 4 = 16 := by decide
  have hset :
      hammingSupportSet 4 127 \ {16} =
        Finset.Icc 17 31 ∪ Finset.Icc 48 63 ∪ Finset.Icc 80 95 ∪ Finset.Icc 112 127 := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton, minitel_supportSet_eq,
      Finset.mem_union, Finset.mem_Icc]
    omega
  have hd1 : Disjoint (Finset.Icc 17 31) (Finset.Icc 48 63) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hd2 : Disjoint (Finset.Icc 17 31 ∪ Finset.Icc 48 63) (Finset.Icc 80 95) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hd3 :
      Disjoint (Finset.Icc 17 31 ∪ Finset.Icc 48 63 ∪ Finset.Icc 80 95) (Finset.Icc 112 127) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  rw [h127, h16, hset, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]

/-- For `k = 7` (`n = 127`), the syndrome bit `syndromeBit 4 7 a` at position `2 ^ 4 = 16` is the
modulo-`2` sum of `a u` over `Icc 16 31`, `Icc 48 63`, `Icc 80 95`, and `Icc 112 127`. -/
theorem minitel_decoding_bit4 (a : ℕ → ℕ) :
    syndromeBit 4 7 a =
      ((∑ u ∈ Finset.Icc 16 31, a u) +
        (∑ u ∈ Finset.Icc 48 63, a u) +
        (∑ u ∈ Finset.Icc 80 95, a u) +
        (∑ u ∈ Finset.Icc 112 127, a u)) % 2 := by
  rw [syndromeBit_def]
  have h127 : 2 ^ 7 - 1 = 127 := by decide
  have hd1 : Disjoint (Finset.Icc 16 31) (Finset.Icc 48 63) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hd2 : Disjoint (Finset.Icc 16 31 ∪ Finset.Icc 48 63) (Finset.Icc 80 95) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hd3 :
      Disjoint (Finset.Icc 16 31 ∪ Finset.Icc 48 63 ∪ Finset.Icc 80 95) (Finset.Icc 112 127) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  rw [h127, minitel_supportSet_eq, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]

end Examples

end Papers.arxiv_2201_02066
