module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar Khadir, "A simple coding-decoding algorithm for the Hamming code", arXiv:2201.02066 (v1),
https://arxiv.org/abs/2201.02066. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2201_02066.CodingFormulas

/-!
# Coding and Decoding Algorithms for Binary Hamming Codes (`arXiv:2201.02066v1`)

This module formalizes the iterative coding and decoding procedures and worked `15`-bit examples
from Section 4 of Omar Khadir, *"A simple coding-decoding algorithm for the Hamming code"*
(`arXiv:2201.02066v1`), together with end-to-end correctness and single-error correction theorems:

1. **Iterative parity-check encoding**:
   - `Papers.arxiv_2201_02066.hammingInnerSum` and `Papers.arxiv_2201_02066.hammingBlockSum`:
     nested list-fold accumulations over `0 ≤ i ≤ 2 ^ j - 1` and `0 ≤ α ≤ 2 ^ (k - j - 1) - 1`,
     identified with the single and double sums over `hammingBlockIndex j α i`
     (`Papers.arxiv_2201_02066.hammingInnerSum_eq_add_sum`,
     `Papers.arxiv_2201_02066.hammingBlockSum_eq_doubleSum`).
   - `Papers.arxiv_2201_02066.encodeStep` and `Papers.arxiv_2201_02066.encodeHammingAlg`: iterative
     updates at parity-check positions `2 ^ j` for `0 ≤ j < k`, together with loop invariants
     proving `Papers.arxiv_2201_02066.encodeHammingAlg_two_pow`,
     `Papers.arxiv_2201_02066.encodeHammingAlg_of_ne_two_pow`,
     `Papers.arxiv_2201_02066.encodeHammingAlg_lt_two`,
     `Papers.arxiv_2201_02066.encodeHammingAlg_mem_binaryHammingCode`, and
     `Papers.arxiv_2201_02066.encodeHammingAlg_idempotent_of_mem_code`.
2. **Iterative syndrome computation and single-error correction**:
   - `Papers.arxiv_2201_02066.decodeStep`, `Papers.arxiv_2201_02066.decodeHammingAlg`, and
     `Papers.arxiv_2201_02066.correctHammingWord`: base-`2` accumulation of syndrome bits into the
     decimal error location `X` and single-bit correction when `X ≠ 0`.
   - `Papers.arxiv_2201_02066.decodeHammingAlg_eq_errorLocation`,
     `Papers.arxiv_2201_02066.decodeHammingAlg_eq_zero_iff_mem_code`,
     `Papers.arxiv_2201_02066.decodeHammingAlg_eq_errorPos_of_hammingDist_eq_one`,
     `Papers.arxiv_2201_02066.correctHammingWord_eq_of_hammingDist_le_one`,
     `Papers.arxiv_2201_02066.correctHammingWord_info_eq_of_hammingDist_le_one`, and
     `Papers.arxiv_2201_02066.toNonzeroBitVecWord_correctHammingWord_eq`: equivalence with
     `Papers.arxiv_2201_02066.errorLocation` and `TauCeti.binaryHammingCode` membership, unique
     error-position recovery, and end-to-end single-error correction on all coordinates
     `{1, …, 2 ^ k - 1}` and on information positions.
3. **Concrete `15`-bit worked examples**:
   - `Papers.arxiv_2201_02066.algo1ExampleWord`, `Papers.arxiv_2201_02066.algo1Example_encoded`,
     and `Papers.arxiv_2201_02066.algo2Example_decoded`: explicit `k = 4` encoding,
     error-location decoding (`X = 14`), and codeword recovery on
     `[1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1]`.

## Main declarations

* `Papers.arxiv_2201_02066.hammingInnerSum`, `Papers.arxiv_2201_02066.hammingInnerSum_def`,
  `Papers.arxiv_2201_02066.hammingInnerSum_zero`,
  `Papers.arxiv_2201_02066.hammingInnerSum_eq_add_sum`.
* `Papers.arxiv_2201_02066.hammingBlockSum`, `Papers.arxiv_2201_02066.hammingBlockSum_def`,
  `Papers.arxiv_2201_02066.hammingBlockSum_eq_doubleSum`.
* `Papers.arxiv_2201_02066.encodeStep`, `Papers.arxiv_2201_02066.encodeStep_def`,
  `Papers.arxiv_2201_02066.encodeStep_apply`, `Papers.arxiv_2201_02066.encodeHammingAlg`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_def`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_zero`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_two_pow`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_of_ne_two_pow`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_lt_two`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_mem_binaryHammingCode`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_idempotent_of_mem_code`.
* `Papers.arxiv_2201_02066.decodeStep`, `Papers.arxiv_2201_02066.decodeStep_def`,
  `Papers.arxiv_2201_02066.decodeStep_zero`, `Papers.arxiv_2201_02066.decodeHammingAlg`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_def`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_zero`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_eq_errorLocation`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_lt_two_pow`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_eq_zero_iff_mem_code`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_eq_errorPos_of_hammingDist_eq_one`.
* `Papers.arxiv_2201_02066.correctHammingWord`, `Papers.arxiv_2201_02066.correctHammingWord_def`,
  `Papers.arxiv_2201_02066.correctHammingWord_apply`,
  `Papers.arxiv_2201_02066.correctHammingWord_eq_self_of_zero`,
  `Papers.arxiv_2201_02066.correctHammingWord_eq_update_of_ne_zero`,
  `Papers.arxiv_2201_02066.correctHammingWord_eq_of_hammingDist_le_one`,
  `Papers.arxiv_2201_02066.correctHammingWord_info_eq_of_hammingDist_le_one`,
  `Papers.arxiv_2201_02066.toNonzeroBitVecWord_correctHammingWord_eq`.
* `Papers.arxiv_2201_02066.algo1ExampleWord`, `Papers.arxiv_2201_02066.algo1ExampleWord_def`,
  `Papers.arxiv_2201_02066.algo1Example_encoded`, `Papers.arxiv_2201_02066.algo2Example_decoded`.

## Source correspondence

* Section 4, Algorithm 1 (`main.tex` lines 332–356): `Papers.arxiv_2201_02066.hammingInnerSum`,
  `Papers.arxiv_2201_02066.hammingBlockSum`, `Papers.arxiv_2201_02066.encodeStep`,
  `Papers.arxiv_2201_02066.encodeHammingAlg`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_two_pow`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_of_ne_two_pow`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_lt_two`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_mem_binaryHammingCode`,
  `Papers.arxiv_2201_02066.encodeHammingAlg_idempotent_of_mem_code`.
* Section 4, Algorithm 2 (`main.tex` lines 362–391): `Papers.arxiv_2201_02066.decodeStep`,
  `Papers.arxiv_2201_02066.decodeHammingAlg`, `Papers.arxiv_2201_02066.correctHammingWord`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_eq_errorLocation`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_eq_zero_iff_mem_code`,
  `Papers.arxiv_2201_02066.decodeHammingAlg_eq_errorPos_of_hammingDist_eq_one`,
  `Papers.arxiv_2201_02066.correctHammingWord_eq_of_hammingDist_le_one`,
  `Papers.arxiv_2201_02066.correctHammingWord_info_eq_of_hammingDist_le_one`,
  `Papers.arxiv_2201_02066.toNonzeroBitVecWord_correctHammingWord_eq`.
* Section 4, `15`-bit worked examples (`main.tex` lines 340–341, 369):
  `Papers.arxiv_2201_02066.algo1ExampleWord`, `Papers.arxiv_2201_02066.algo1Example_encoded`,
  `Papers.arxiv_2201_02066.algo2Example_decoded`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02066

open TauCeti

/-! ### Iterative block summation and encoding procedure -/

section EncodingAlgorithm

private lemma foldl_add_eq_add_sum_Icc (m : ℕ) (f : ℕ → ℕ) (S : ℕ) :
    (List.range (m + 1)).foldl (fun acc i ↦ acc + f i) S =
      S + ∑ i ∈ Finset.Icc 0 m, f i := by
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Finset.sum_Icc_succ_top (Nat.zero_le (m + 1)), add_assoc]

/-- Inner loop accumulation over `0 ≤ i < 2 ^ j` adding `a ((2 * α + 1) * 2 ^ j + i)` to `S`.
-/
def hammingInnerSum (j α : ℕ) (a : ℕ → ℕ) (S : ℕ) : ℕ :=
  (List.range (2 ^ j)).foldl (fun acc i ↦ acc + a ((2 * α + 1) * 2 ^ j + i)) S

/-- Definitional expansion of `Papers.arxiv_2201_02066.hammingInnerSum`. -/
theorem hammingInnerSum_def (j α : ℕ) (a : ℕ → ℕ) (S : ℕ) :
    hammingInnerSum j α a S =
      (List.range (2 ^ j)).foldl (fun acc i ↦ acc + a ((2 * α + 1) * 2 ^ j + i)) S := rfl

/-- At `j = 0`, `hammingInnerSum 0 α a S` adds `a (2 * α + 1)` to `S`. -/
@[simp, grind =]
theorem hammingInnerSum_zero (α : ℕ) (a : ℕ → ℕ) (S : ℕ) :
    hammingInnerSum 0 α a S = S + a (2 * α + 1) := by
  simp [hammingInnerSum_def]

/-- `hammingInnerSum j α a S` equals `S` plus the sum of `a (hammingBlockIndex j α i)` over
`0 ≤ i ≤ 2 ^ j - 1`. -/
theorem hammingInnerSum_eq_add_sum (j α : ℕ) (a : ℕ → ℕ) (S : ℕ) :
    hammingInnerSum j α a S =
      S + ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i) := by
  rw [hammingInnerSum_def]
  have hpow : 2 ^ j = (2 ^ j - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  conv_lhs => rw [hpow, foldl_add_eq_add_sum_Icc]
  refine congrArg (S + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← hpow, hammingBlockIndex_def]

/-- Outer loop accumulation over `0 ≤ α < 2 ^ (k - j - 1)` summing `hammingInnerSum j α a`
from `0`. -/
def hammingBlockSum (j k : ℕ) (a : ℕ → ℕ) : ℕ :=
  (List.range (2 ^ (k - j - 1))).foldl (fun acc α ↦ hammingInnerSum j α a acc) 0

/-- Definitional expansion of `Papers.arxiv_2201_02066.hammingBlockSum`. -/
theorem hammingBlockSum_def (j k : ℕ) (a : ℕ → ℕ) :
    hammingBlockSum j k a =
      (List.range (2 ^ (k - j - 1))).foldl (fun acc α ↦ hammingInnerSum j α a acc) 0 := rfl

/-- `hammingBlockSum j k a` equals the double sum of `a (hammingBlockIndex j α i)` over
`0 ≤ α ≤ 2 ^ (k - j - 1) - 1` and `0 ≤ i ≤ 2 ^ j - 1`. -/
theorem hammingBlockSum_eq_doubleSum (j k : ℕ) (a : ℕ → ℕ) :
    hammingBlockSum j k a =
      ∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
        ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), a (hammingBlockIndex j α i) := by
  rw [hammingBlockSum_def]
  simp_rw [hammingInnerSum_eq_add_sum]
  have hpow : 2 ^ (k - j - 1) = (2 ^ (k - j - 1) - 1) + 1 :=
    (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  conv_lhs => rw [hpow, foldl_add_eq_add_sum_Icc, zero_add]

private lemma hammingBlockSum_sub_mod_eq_parityCheckBit {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    (hammingBlockSum j k a - a (2 ^ j)) % 2 = parityCheckBit j k a := by
  rw [hammingBlockSum_eq_doubleSum, ← parityCheckBit_eq_doubleSum_sub hj a]

private lemma hammingBlockSum_mod_eq_syndromeBit {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    hammingBlockSum j k a % 2 = syndromeBit j k a := by
  rw [hammingBlockSum_eq_doubleSum, ← syndromeBit_eq_doubleSum hj a]

/-- Single iteration of the coding loop at parity-check index `j`, updating coordinate `2 ^ j`
to `(hammingBlockSum j k a - a (2 ^ j)) % 2`. -/
def encodeStep (k : ℕ) (a : ℕ → ℕ) (j : ℕ) : ℕ → ℕ :=
  Function.update a (2 ^ j) ((hammingBlockSum j k a - a (2 ^ j)) % 2)

/-- Definitional expansion of `Papers.arxiv_2201_02066.encodeStep`. -/
theorem encodeStep_def (k : ℕ) (a : ℕ → ℕ) (j : ℕ) :
    encodeStep k a j =
      Function.update a (2 ^ j) ((hammingBlockSum j k a - a (2 ^ j)) % 2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2201_02066.encodeStep`. -/
@[simp, grind =]
theorem encodeStep_apply (k : ℕ) (a : ℕ → ℕ) (j u : ℕ) :
    encodeStep k a j u =
      if u = 2 ^ j then (hammingBlockSum j k a - a (2 ^ j)) % 2 else a u := by
  rw [encodeStep_def, Function.update_apply]

/-- Iterative Hamming coding procedure over `0 ≤ j < k`, setting each parity-check entry `2 ^ j`
via `encodeStep k`. -/
def encodeHammingAlg (k : ℕ) (a : ℕ → ℕ) : ℕ → ℕ :=
  (List.range k).foldl (encodeStep k) a

/-- Definitional expansion of `Papers.arxiv_2201_02066.encodeHammingAlg`. -/
theorem encodeHammingAlg_def (k : ℕ) (a : ℕ → ℕ) :
    encodeHammingAlg k a = (List.range k).foldl (encodeStep k) a := rfl

/-- At `k = 0`, `encodeHammingAlg 0 a` leaves `a` unchanged. -/
@[simp, grind =]
theorem encodeHammingAlg_zero (a : ℕ → ℕ) :
    encodeHammingAlg 0 a = a := rfl

private lemma foldl_encodeStep_of_ne_two_pow {t k u : ℕ} (hu : ∀ j < t, u ≠ 2 ^ j)
    (a : ℕ → ℕ) :
    (List.range t).foldl (encodeStep k) a u = a u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, encodeStep_apply]
    have hne : u ≠ 2 ^ t := hu t (Nat.lt_succ_self t)
    rw [ite_eq_right (fun h ↦ absurd h hne)]
    exact ih fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)

private lemma foldl_encodeStep_two_pow {t j k : ℕ} (ht : t ≤ k) (hj : j < t) (a : ℕ → ℕ) :
    (List.range t).foldl (encodeStep k) a (2 ^ j) = parityCheckBit j k a := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, encodeStep_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hne : (2 ^ j : ℕ) ≠ 2 ^ t := fun h ↦
        Nat.ne_of_lt hlt (Nat.pow_right_injective (by decide : 1 < 2) h)
      rw [ite_eq_right (fun h ↦ absurd h hne)]
      exact ih (Nat.le_of_lt ht) hlt
    · rw [hammingBlockSum_sub_mod_eq_parityCheckBit ht]
      simp only [↓reduceIte]
      rw [parityCheckBit_def, parityCheckBit_def]
      congr 1
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hv
      refine foldl_encodeStep_of_ne_two_pow (fun i hi hvi ↦ ?_) a
      have hmem : 2 ^ i ∈ hammingSupportSet j (2 ^ k - 1) := hvi ▸ hv.1
      obtain ⟨_, rfl⟩ := two_pow_mem_hammingSupportSet_iff.mp hmem
      omega

/-- For `j < k`, `encodeHammingAlg k a (2 ^ j)` equals `parityCheckBit j k a`. -/
theorem encodeHammingAlg_two_pow {j k : ℕ} (hj : j < k) (a : ℕ → ℕ) :
    encodeHammingAlg k a (2 ^ j) = parityCheckBit j k a := by
  rw [encodeHammingAlg_def]
  exact foldl_encodeStep_two_pow le_rfl hj a

/-- For any coordinate `u` not of the form `2 ^ j` (`j < k`), `encodeHammingAlg k a u` equals
`a u`. -/
theorem encodeHammingAlg_of_ne_two_pow {k u : ℕ} (hu : ∀ j < k, u ≠ 2 ^ j) (a : ℕ → ℕ) :
    encodeHammingAlg k a u = a u := by
  rw [encodeHammingAlg_def]
  exact foldl_encodeStep_of_ne_two_pow hu a

/-- If `a u < 2` whenever `u` is not a power of two `2 ^ j` (`j < k`), then
`encodeHammingAlg k a u < 2`. -/
theorem encodeHammingAlg_lt_two {k u : ℕ} {a : ℕ → ℕ} (hu : (∀ j < k, u ≠ 2 ^ j) → a u < 2) :
    encodeHammingAlg k a u < 2 := by
  by_cases hpow : ∃ j < k, u = 2 ^ j
  · obtain ⟨j, hj, rfl⟩ := hpow
    rw [encodeHammingAlg_two_pow hj a]
    exact parityCheckBit_lt_two j k a
  · push Not at hpow
    rw [encodeHammingAlg_of_ne_two_pow hpow a]
    exact hu hpow

/-- For every `k : ℕ` and `a : ℕ → ℕ`, embedding `encodeHammingAlg k a` into
`NonzeroBitVec k → ZMod 2` produces a codeword of `binaryHammingCode k`. -/
theorem encodeHammingAlg_mem_binaryHammingCode (k : ℕ) (a : ℕ → ℕ) :
    toNonzeroBitVecWord k (fun u ↦ (encodeHammingAlg k a u : ZMod 2)) ∈ binaryHammingCode k := by
  rw [mem_binaryHammingCode_iff_parityCheckBit]
  intro j hj
  rw [encodeHammingAlg_two_pow hj a, Nat.mod_eq_of_lt (parityCheckBit_lt_two j k a)]
  rw [parityCheckBit_def, parityCheckBit_def]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
  refine encodeHammingAlg_of_ne_two_pow (fun m hm hum ↦ ?_) a
  have hmem : 2 ^ m ∈ hammingSupportSet j (2 ^ k - 1) := hum ▸ hu.1
  obtain ⟨_, hjm⟩ := two_pow_mem_hammingSupportSet_iff.mp hmem
  exact hu.2 (hjm ▸ hum)

/-- If `a (2 ^ j) < 2` for all `j < k` and `toNonzeroBitVecWord k (fun u ↦ (a u : ZMod 2))` lies
in `binaryHammingCode k`, then `encodeHammingAlg k a` agrees with `a` everywhere. -/
theorem encodeHammingAlg_idempotent_of_mem_code {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j < k, a (2 ^ j) < 2)
    (hcode : toNonzeroBitVecWord k (fun u ↦ (a u : ZMod 2)) ∈ binaryHammingCode k) (u : ℕ) :
    encodeHammingAlg k a u = a u := by
  by_cases hpow : ∃ j < k, u = 2 ^ j
  · obtain ⟨j, hj, rfl⟩ := hpow
    rw [encodeHammingAlg_two_pow hj a]
    rw [mem_binaryHammingCode_iff_parityCheckBit] at hcode
    rw [hcode j hj, Nat.mod_eq_of_lt (ha j hj)]
  · push Not at hpow
    exact encodeHammingAlg_of_ne_two_pow hpow a

end EncodingAlgorithm

/-! ### Iterative decoding and single-error correction -/

section DecodingAlgorithm

/-- Single iteration of the decoding loop at bit position `j`, accumulating
`(hammingBlockSum j k b % 2) * 2 ^ j` into `X`. -/
def decodeStep (k : ℕ) (b : ℕ → ℕ) (X j : ℕ) : ℕ :=
  X + (hammingBlockSum j k b % 2) * 2 ^ j

/-- Definitional expansion of `Papers.arxiv_2201_02066.decodeStep`. -/
theorem decodeStep_def (k : ℕ) (b : ℕ → ℕ) (X j : ℕ) :
    decodeStep k b X j = X + (hammingBlockSum j k b % 2) * 2 ^ j := rfl

/-- Starting from `0`, one step of `decodeStep k b` at `j` evaluates to
`(hammingBlockSum j k b % 2) * 2 ^ j`. -/
@[simp, grind =]
theorem decodeStep_zero (k : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    decodeStep k b 0 j = (hammingBlockSum j k b % 2) * 2 ^ j := by
  simp [decodeStep_def]

/-- Iterative Hamming decoding procedure over `0 ≤ j < k`, accumulating the decimal error
position from `0`. -/
def decodeHammingAlg (k : ℕ) (b : ℕ → ℕ) : ℕ :=
  (List.range k).foldl (decodeStep k b) 0

/-- Definitional expansion of `Papers.arxiv_2201_02066.decodeHammingAlg`. -/
theorem decodeHammingAlg_def (k : ℕ) (b : ℕ → ℕ) :
    decodeHammingAlg k b = (List.range k).foldl (decodeStep k b) 0 := rfl

/-- At `k = 0`, `decodeHammingAlg 0 b` returns `0`. -/
@[simp, grind =]
theorem decodeHammingAlg_zero (b : ℕ → ℕ) :
    decodeHammingAlg 0 b = 0 := rfl

private lemma foldl_decodeStep_eq_sum {t k : ℕ} (ht : t ≤ k) (b : ℕ → ℕ) (X : ℕ) :
    (List.range t).foldl (decodeStep k b) X =
      X + ∑ j ∈ Finset.range t, syndromeBit j k b * 2 ^ j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, decodeStep_def,
      ih (Nat.le_of_lt ht), hammingBlockSum_mod_eq_syndromeBit ht b,
      Finset.sum_range_succ, add_assoc]

/-- The iterative decoding output `decodeHammingAlg k b` equals `errorLocation k b`. -/
theorem decodeHammingAlg_eq_errorLocation (k : ℕ) (b : ℕ → ℕ) :
    decodeHammingAlg k b = errorLocation k b := by
  rw [decodeHammingAlg_def, foldl_decodeStep_eq_sum le_rfl b 0, zero_add, errorLocation_def]

/-- The decoding output `decodeHammingAlg k b` is strictly less than `2 ^ k`. -/
@[simp]
theorem decodeHammingAlg_lt_two_pow (k : ℕ) (b : ℕ → ℕ) :
    decodeHammingAlg k b < 2 ^ k := by
  rw [decodeHammingAlg_eq_errorLocation]
  exact errorLocation_lt_two_pow k b

/-- `decodeHammingAlg k b = 0` if and only if `toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2))`
belongs to `binaryHammingCode k`. -/
theorem decodeHammingAlg_eq_zero_iff_mem_code (k : ℕ) (b : ℕ → ℕ) :
    decodeHammingAlg k b = 0 ↔
      toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2)) ∈ binaryHammingCode k := by
  rw [decodeHammingAlg_eq_errorLocation, mem_binaryHammingCode_iff_errorLocation_eq_zero]

/-- If `c ∈ binaryHammingCode k` and `toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2))` has
Hamming distance `1` from `c`, then there is a unique `1`-based position `e : posIcc k` where
they differ by `Pi.single (posIccEquivNonzeroBitVec k e) 1`, and `decodeHammingAlg k b = e.1`. -/
theorem decodeHammingAlg_eq_errorPos_of_hammingDist_eq_one {k : ℕ}
    {c : NonzeroBitVec k → ZMod 2} (hc : c ∈ binaryHammingCode k) {b : ℕ → ℕ}
    (hdist : hammingDist c (toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2)) = 1) :
    ∃! e : posIcc k,
      toNonzeroBitVecWord k (fun u ↦ (b u : ZMod 2)) =
        c + Pi.single (posIccEquivNonzeroBitVec k e) 1 ∧ decodeHammingAlg k b = e.1 := by
  simpa only [decodeHammingAlg_eq_errorLocation] using
    errorLocation_eq_of_hammingDist_eq_one hc hdist

/-- Single-error correction on `1`-based words: leaves `b` unchanged when
`decodeHammingAlg k b = 0`, and flips coordinate `X = decodeHammingAlg k b` modulo `2`
otherwise. -/
def correctHammingWord (k : ℕ) (b : ℕ → ℕ) : ℕ → ℕ :=
  let X := decodeHammingAlg k b
  if X = 0 then b else Function.update b X ((b X + 1) % 2)

/-- Definitional expansion of `Papers.arxiv_2201_02066.correctHammingWord`. -/
theorem correctHammingWord_def (k : ℕ) (b : ℕ → ℕ) :
    correctHammingWord k b =
      let X := decodeHammingAlg k b
      if X = 0 then b else Function.update b X ((b X + 1) % 2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2201_02066.correctHammingWord`. -/
@[simp, grind =]
theorem correctHammingWord_apply (k : ℕ) (b : ℕ → ℕ) (u : ℕ) :
    correctHammingWord k b u =
      if decodeHammingAlg k b = 0 then b u
      else if u = decodeHammingAlg k b then (b u + 1) % 2 else b u := by
  rw [correctHammingWord_def]
  dsimp only
  split_ifs with h0 hu
  · rfl
  · rw [hu, Function.update_self]
  · rw [Function.update_of_ne hu]

/-- When `decodeHammingAlg k b = 0`, `correctHammingWord k b` equals `b`. -/
theorem correctHammingWord_eq_self_of_zero {k : ℕ} {b : ℕ → ℕ}
    (hX : decodeHammingAlg k b = 0) :
    correctHammingWord k b = b := by
  rw [correctHammingWord_def]
  simp [hX]

/-- When `decodeHammingAlg k b ≠ 0`, `correctHammingWord k b` updates coordinate
`X = decodeHammingAlg k b` to `(b X + 1) % 2`. -/
theorem correctHammingWord_eq_update_of_ne_zero {k : ℕ} {b : ℕ → ℕ}
    (hX : decodeHammingAlg k b ≠ 0) :
    correctHammingWord k b =
      Function.update b (decodeHammingAlg k b) ((b (decodeHammingAlg k b) + 1) % 2) := by
  rw [correctHammingWord_def]
  simp [hX]

private lemma eq_of_cast_zmod_two_eq {x y : ℕ} (hx : x < 2) (hy : y < 2)
    (h : (x : ZMod 2) = (y : ZMod 2)) : x = y := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
    revert h <;> decide

private lemma eq_add_one_mod_of_cast_zmod_two_ne {x y : ℕ} (hx : x < 2) (hy : y < 2)
    (h : (y : ZMod 2) ≠ (x : ZMod 2)) : x = (y + 1) % 2 := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
    revert h <;> decide

/-- End-to-end single-error correction: if `a` and `b` take values in `{0, 1}` on
`{1, …, 2 ^ k - 1}` and the received word `b` has Hamming distance at most `1` from the encoded
word `encodeHammingAlg k a`, then `correctHammingWord k b` agrees with `encodeHammingAlg k a` at
every coordinate `1 ≤ u ≤ 2 ^ k - 1`. -/
theorem correctHammingWord_eq_of_hammingDist_le_one {k : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ u, 1 ≤ u → u ≤ 2 ^ k - 1 → a u < 2)
    (hb : ∀ u, 1 ≤ u → u ≤ 2 ^ k - 1 → b u < 2)
    (hdist :
      hammingDist
        (toNonzeroBitVecWord k fun u ↦ (encodeHammingAlg k a u : ZMod 2))
        (toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2)) ≤ 1)
    {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ k - 1) :
    correctHammingWord k b u = encodeHammingAlg k a u := by
  let c : NonzeroBitVec k → ZMod 2 :=
    toNonzeroBitVecWord k fun v ↦ (encodeHammingAlg k a v : ZMod 2)
  let w : NonzeroBitVec k → ZMod 2 :=
    toNonzeroBitVecWord k fun v ↦ (b v : ZMod 2)
  have hc : c ∈ binaryHammingCode k := encodeHammingAlg_mem_binaryHammingCode k a
  have henc_lt : encodeHammingAlg k a u < 2 :=
    encodeHammingAlg_lt_two fun _ ↦ ha u hu1 hu2
  have hb_lt : b u < 2 := hb u hu1 hu2
  let u' : posIcc k := ⟨u, hu1, hu2⟩
  let v : NonzeroBitVec k := posIccEquivNonzeroBitVec k u'
  have hcv : c v = (encodeHammingAlg k a u : ZMod 2) :=
    toNonzeroBitVecWord_posIccEquivNonzeroBitVec k _ u'
  have hwv : w v = (b u : ZMod 2) :=
    toNonzeroBitVecWord_posIccEquivNonzeroBitVec k _ u'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdist with h0 | h1
  · have hcw : c = w := hammingDist_eq_zero.mp h0
    have hw_mem : w ∈ binaryHammingCode k := hcw ▸ hc
    have hX : decodeHammingAlg k b = 0 :=
      (decodeHammingAlg_eq_zero_iff_mem_code k b).mpr hw_mem
    rw [correctHammingWord_eq_self_of_zero hX]
    have hcast : (b u : ZMod 2) = (encodeHammingAlg k a u : ZMod 2) := by
      rw [← hwv, ← hcv, hcw]
    exact eq_of_cast_zmod_two_eq hb_lt henc_lt hcast
  · obtain ⟨e, ⟨hw_eq, hX⟩, _⟩ := decodeHammingAlg_eq_errorPos_of_hammingDist_eq_one hc h1
    have hX_ne : decodeHammingAlg k b ≠ 0 := by
      have he1 : 1 ≤ e.1 := e.2.1
      omega
    rw [correctHammingWord_eq_update_of_ne_zero hX_ne, hX]
    have hev : w v =
        c v + (Pi.single (posIccEquivNonzeroBitVec k e) (1 : ZMod 2) :
          NonzeroBitVec k → ZMod 2) v := by
      simpa [c, w] using congrFun hw_eq v
    rw [hcv, hwv] at hev
    by_cases hue : u = e.1
    · have hu'e : u' = e := posIcc.ext hue
      have hsingle :
          (Pi.single (posIccEquivNonzeroBitVec k e) (1 : ZMod 2) :
            NonzeroBitVec k → ZMod 2) v = 1 := by
        change (Pi.single (posIccEquivNonzeroBitVec k e) (1 : ZMod 2) :
          NonzeroBitVec k → ZMod 2) (posIccEquivNonzeroBitVec k u') = 1
        rw [hu'e, Pi.single_eq_same]
      rw [hsingle] at hev
      have hne : (b u : ZMod 2) ≠ (encodeHammingAlg k a u : ZMod 2) := by
        rw [hev]
        generalize (encodeHammingAlg k a u : ZMod 2) = z
        revert z
        decide
      rw [hue, Function.update_self]
      exact (eq_add_one_mod_of_cast_zmod_two_ne
        (hue ▸ henc_lt) (hue ▸ hb_lt) (hue ▸ hne)).symm
    · have hu'e : u' ≠ e := fun h ↦ hue (congrArg Subtype.val h)
      have hve : v ≠ posIccEquivNonzeroBitVec k e :=
        fun h ↦ hu'e ((posIccEquivNonzeroBitVec k).injective h)
      rw [Pi.single_eq_of_ne hve, add_zero] at hev
      rw [Function.update_of_ne hue]
      exact eq_of_cast_zmod_two_eq hb_lt henc_lt hev

/-- Under the hypotheses of `correctHammingWord_eq_of_hammingDist_le_one`, at every
non-power-of-two coordinate `1 ≤ u ≤ 2 ^ k - 1`, `correctHammingWord k b u` recovers the
original information bit `a u`. -/
theorem correctHammingWord_info_eq_of_hammingDist_le_one {k : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ u, 1 ≤ u → u ≤ 2 ^ k - 1 → a u < 2)
    (hb : ∀ u, 1 ≤ u → u ≤ 2 ^ k - 1 → b u < 2)
    (hdist :
      hammingDist
        (toNonzeroBitVecWord k fun u ↦ (encodeHammingAlg k a u : ZMod 2))
        (toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2)) ≤ 1)
    {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ k - 1) (hpow : ∀ j < k, u ≠ 2 ^ j) :
    correctHammingWord k b u = a u := by
  rw [correctHammingWord_eq_of_hammingDist_le_one ha hb hdist hu1 hu2,
    encodeHammingAlg_of_ne_two_pow hpow a]

/-- Under the hypotheses of `correctHammingWord_eq_of_hammingDist_le_one`, the embedded
corrected word `toNonzeroBitVecWord k (fun u ↦ (correctHammingWord k b u : ZMod 2))` equals
the embedded encoded word `toNonzeroBitVecWord k (fun u ↦ (encodeHammingAlg k a u : ZMod 2))`.
-/
theorem toNonzeroBitVecWord_correctHammingWord_eq {k : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ u, 1 ≤ u → u ≤ 2 ^ k - 1 → a u < 2)
    (hb : ∀ u, 1 ≤ u → u ≤ 2 ^ k - 1 → b u < 2)
    (hdist :
      hammingDist
        (toNonzeroBitVecWord k fun u ↦ (encodeHammingAlg k a u : ZMod 2))
        (toNonzeroBitVecWord k fun u ↦ (b u : ZMod 2)) ≤ 1) :
    toNonzeroBitVecWord k (fun u ↦ (correctHammingWord k b u : ZMod 2)) =
      toNonzeroBitVecWord k (fun u ↦ (encodeHammingAlg k a u : ZMod 2)) := by
  ext v
  rw [toNonzeroBitVecWord_apply, toNonzeroBitVecWord_apply]
  have hv := ((posIccEquivNonzeroBitVec k).symm v).2
  rw [correctHammingWord_eq_of_hammingDist_le_one ha hb hdist hv.1 hv.2]

end DecodingAlgorithm

/-! ### Concrete `15`-bit worked examples -/

section Examples

/-- The `15`-bit message `[1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1]` indexed from `1` to `15`
(and `0` outside `{1, …, 15}`). -/
def algo1ExampleWord : ℕ → ℕ := fun u ↦
  match u with
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 0
  | 15 => 1
  | _ => 0

/-- Definitional expansion of `Papers.arxiv_2201_02066.algo1ExampleWord`. -/
theorem algo1ExampleWord_def :
    algo1ExampleWord = fun u ↦
      match u with
      | 1 => 1
      | 2 => 1
      | 3 => 0
      | 4 => 0
      | 5 => 0
      | 6 => 0
      | 7 => 0
      | 8 => 1
      | 9 => 0
      | 10 => 0
      | 11 => 1
      | 12 => 1
      | 13 => 1
      | 14 => 0
      | 15 => 1
      | _ => 0 := rfl

/-- Encoding `algo1ExampleWord` with `k = 4` produces
`[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1]` and lies in `binaryHammingCode 4`. -/
theorem algo1Example_encoded :
    (List.range 15).map (fun i ↦ encodeHammingAlg 4 algo1ExampleWord (i + 1)) =
        [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1] ∧
      toNonzeroBitVecWord 4 (fun u ↦ (encodeHammingAlg 4 algo1ExampleWord u : ZMod 2)) ∈
        binaryHammingCode 4 :=
  ⟨by decide, encodeHammingAlg_mem_binaryHammingCode 4 algo1ExampleWord⟩

/-- Decoding `algo1ExampleWord` with `k = 4` yields error position `14`, and correcting bit `14`
produces `[1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1]`, which belongs to `binaryHammingCode 4`.
-/
theorem algo2Example_decoded :
    decodeHammingAlg 4 algo1ExampleWord = 14 ∧
      (List.range 15).map (fun i ↦ correctHammingWord 4 algo1ExampleWord (i + 1)) =
        [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1] ∧
      toNonzeroBitVecWord 4 (fun u ↦ (correctHammingWord 4 algo1ExampleWord u : ZMod 2)) ∈
        binaryHammingCode 4 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [← decodeHammingAlg_eq_zero_iff_mem_code]
  decide

end Examples

end Papers.arxiv_2201_02066
