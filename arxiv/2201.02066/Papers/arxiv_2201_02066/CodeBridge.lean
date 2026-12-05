module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar Khadir, "A simple coding-decoding algorithm for the Hamming code", arXiv:2201.02066 (v1),
https://arxiv.org/abs/2201.02066. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.Data.Nat.BinaryProduct
public import Mathlib.Data.Finset.Interval

/-!
# Coordinate and Syndrome Bridge Between 1-Based Binary Words and `binaryHammingCode`

This module constructs the canonical coordinate and syndrome bridge connecting `1`-based
bit-string indexing on `{1, …, 2^k - 1}` (as used in Omar Khadir, *A simple coding-decoding
algorithm for the Hamming code*, `arXiv:2201.02066v1`) with `TauCeti.NonzeroBitVec k` and
`TauCeti.binaryHammingCode k`:

1. **1-based position subtype `Papers.arxiv_2201_02066.posIcc`**: the subtype
   `{u : ℕ // 1 ≤ u ∧ u ≤ 2 ^ k - 1}` equipped with `DecidableEq`, `Fintype`, coercion to `ℕ`,
   extensionality `Papers.arxiv_2201_02066.posIcc.ext`, definitional lemma
   `Papers.arxiv_2201_02066.posIcc_def`, and cardinality `Papers.arxiv_2201_02066.card_posIcc`.
2. **Binary representation bijections**:
   - `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec k : posIcc k ≃ NonzeroBitVec k` identifying
     each position `u` with its binary bit vector `j ↦ if u.testBit j then 1 else 0` and each
     nonzero bit vector `v` with `∑ j, if v.1 j = 0 then 0 else 2 ^ j`, together with
     `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_two_pow` and
     `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_symm_single` mapping parity-check positions
     `2 ^ j` to standard basis vectors `Pi.single j 1`.
   - `Papers.arxiv_2201_02066.finEquivNonzeroBitVec k : Fin (2 ^ k - 1) ≃ NonzeroBitVec k` via
     `i ↦ i.1 + 1`.
3. **Word embedding and parity-check / syndrome correspondence**:
   - `Papers.arxiv_2201_02066.toNonzeroBitVecWord` embedding `1`-based words `a : ℕ → ZMod 2` into
     `NonzeroBitVec k → ZMod 2`.
   - `Papers.arxiv_2201_02066.hammingParityCheck_toNonzeroBitVecWord` and
     `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_sum_testBit_eq_zero` identifying the
     `j`-th parity check of `toNonzeroBitVecWord k a` with the sum of `a u` over the bit-support
     set `{u ∈ [0, 2^k - 1] | u.testBit j = true}` and characterizing codewords of
     `TauCeti.binaryHammingCode k`.
   - `Papers.arxiv_2201_02066.hammingParityCheck_add_single_of_mem_code` and
     `Papers.arxiv_2201_02066.syndrome_eq_errorPos_of_hammingDist_eq_one` proving that for any
     received word at Hamming distance `1` from a codeword `c ∈ binaryHammingCode k`, there is a
     unique error coordinate `v₀` and the base-`2` integer value of the syndrome
     `hammingParityCheck k b` recovers the `1`-based error position
     `((posIccEquivNonzeroBitVec k).symm v₀ : ℕ)`.

## Main declarations

* `Papers.arxiv_2201_02066.posIcc`, `Papers.arxiv_2201_02066.posIcc_def`,
  `Papers.arxiv_2201_02066.instCoeOutPosIccNat`, `Papers.arxiv_2201_02066.instDecidableEqPosIcc`,
  `Papers.arxiv_2201_02066.instFintypePosIcc`, `Papers.arxiv_2201_02066.posIcc.ext`,
  `Papers.arxiv_2201_02066.card_posIcc`.
* `Papers.arxiv_2201_02066.posIcc_testBit_ne_zero`,
  `Papers.arxiv_2201_02066.sum_nonzeroBitVec_mem_posIcc`,
  `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec`,
  `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_def`,
  `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_apply`,
  `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_symm_apply`,
  `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_two_pow`,
  `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_symm_single`.
* `Papers.arxiv_2201_02066.pred_mem_fin_of_posIcc`,
  `Papers.arxiv_2201_02066.finEquivNonzeroBitVec`,
  `Papers.arxiv_2201_02066.finEquivNonzeroBitVec_def`,
  `Papers.arxiv_2201_02066.finEquivNonzeroBitVec_apply`,
  `Papers.arxiv_2201_02066.finEquivNonzeroBitVec_symm_apply`.
* `Papers.arxiv_2201_02066.toNonzeroBitVecWord`, `Papers.arxiv_2201_02066.toNonzeroBitVecWord_def`,
  `Papers.arxiv_2201_02066.toNonzeroBitVecWord_apply`,
  `Papers.arxiv_2201_02066.toNonzeroBitVecWord_posIccEquivNonzeroBitVec`.
* `Papers.arxiv_2201_02066.hammingParityCheck_toNonzeroBitVecWord`,
  `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_sum_testBit_eq_zero`,
  `Papers.arxiv_2201_02066.hammingParityCheck_add_single_of_mem_code`,
  `Papers.arxiv_2201_02066.syndrome_eq_errorPos_of_hammingDist_eq_one`.

## Source correspondence

* `arXiv:2201.02066v1`, Section 2 (*Brief recall on the Hamming code*, Subsections 2.1–2.2) and
  Section 3 (*Preliminaries*, Equation (1)):
  * 1-based message coordinates `{1, …, 2^k - 1}` and parity-check bit positions `2 ^ j`:
    `Papers.arxiv_2201_02066.posIcc`, `Papers.arxiv_2201_02066.card_posIcc`,
    `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec`,
    `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_two_pow`,
    `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec_symm_single`,
    `Papers.arxiv_2201_02066.finEquivNonzeroBitVec`.
  * Bit-support sets $S(j, 2^k - 1) = \{0 \le u \le 2^k - 1 \mid u\text{ has bit }j\text{ set}\}$
    and parity-check equations: `Papers.arxiv_2201_02066.toNonzeroBitVecWord`,
    `Papers.arxiv_2201_02066.hammingParityCheck_toNonzeroBitVecWord`,
    `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_sum_testBit_eq_zero`.
* `arXiv:2201.02066v1`, Subsection 2.2 and Section 4 (*Our algorithms for the Hamming code*,
  decoding algorithm):
  * Single-error syndrome decoding and recovery of the decimal error position
    $X = \sum_{j=0}^{k-1} \epsilon_j 2^j$:
    `Papers.arxiv_2201_02066.hammingParityCheck_add_single_of_mem_code`,
    `Papers.arxiv_2201_02066.syndrome_eq_errorPos_of_hammingDist_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02066

open TauCeti

section PosIcc

/-- The subtype of `1`-based bit positions `{1, …, 2 ^ k - 1}` for a binary Hamming code of
redundancy `k`. -/
def posIcc (k : ℕ) : Type :=
  {u : ℕ // 1 ≤ u ∧ u ≤ 2 ^ k - 1}

/-- Definitional expansion of `Papers.arxiv_2201_02066.posIcc`. -/
theorem posIcc_def (k : ℕ) : posIcc k = {u : ℕ // 1 ≤ u ∧ u ≤ 2 ^ k - 1} := rfl

/-- Coercion from `posIcc k` to `ℕ`. -/
instance instCoeOutPosIccNat (k : ℕ) : CoeOut (posIcc k) ℕ :=
  ⟨Subtype.val⟩

/-- Decidable equality on `posIcc k`. -/
instance instDecidableEqPosIcc (k : ℕ) : DecidableEq (posIcc k) :=
  inferInstanceAs (DecidableEq {u : ℕ // 1 ≤ u ∧ u ≤ 2 ^ k - 1})

/-- Extensionality for `posIcc k` via underlying natural-number equality. -/
@[ext]
theorem posIcc.ext {k : ℕ} {u v : posIcc k} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

/-- Subtracting `1` from any `u : posIcc k` produces an index strictly below `2 ^ k - 1`. -/
theorem pred_mem_fin_of_posIcc {k : ℕ} (u : posIcc k) : (u : ℕ) - 1 < 2 ^ k - 1 := by
  have h1 : 1 ≤ (u : ℕ) := u.2.1
  have h2 : (u : ℕ) ≤ 2 ^ k - 1 := u.2.2
  omega

/-- Finite-type instance on `posIcc k`. -/
instance instFintypePosIcc (k : ℕ) : Fintype (posIcc k) :=
  Fintype.ofEquiv (Fin (2 ^ k - 1))
    { toFun := fun i ↦ ⟨i.1 + 1, Nat.succ_pos i.1, i.isLt⟩
      invFun := fun u ↦ ⟨u.1 - 1, pred_mem_fin_of_posIcc u⟩
      left_inv := fun i ↦ Fin.ext (Nat.add_sub_cancel i.1 1)
      right_inv := fun u ↦ posIcc.ext (Nat.sub_add_cancel u.2.1) }

/-- The cardinality of `posIcc k` is `2 ^ k - 1`. -/
@[simp]
theorem card_posIcc (k : ℕ) : Fintype.card (posIcc k) = 2 ^ k - 1 := by
  refine (Fintype.card_congr
    { toFun := fun u : posIcc k ↦ (⟨u.1 - 1, pred_mem_fin_of_posIcc u⟩ : Fin (2 ^ k - 1))
      invFun := fun i ↦ ⟨i.1 + 1, Nat.succ_pos i.1, i.isLt⟩
      left_inv := fun u ↦ posIcc.ext (Nat.sub_add_cancel u.2.1)
      right_inv := fun i ↦ Fin.ext (Nat.add_sub_cancel i.1 1) }).trans ?_
  exact Fintype.card_fin (2 ^ k - 1)

end PosIcc

section BitVecEquiv

/-- The bit vector of any `u : posIcc k` in `Fin k → ZMod 2` is nonzero. -/
theorem posIcc_testBit_ne_zero {k : ℕ} (u : posIcc k) :
    (fun j : Fin k ↦ if (u : ℕ).testBit (j : ℕ) then (1 : ZMod 2) else 0) ≠ 0 := by
  intro h
  have hbit : ∀ j : Fin k, (u : ℕ).testBit (j : ℕ) = false := by
    intro j
    have hj := congrFun h j
    simp only [Pi.zero_apply] at hj
    cases htb : (u : ℕ).testBit (j : ℕ)
    · rfl
    · simp [htb] at hj
  have hu_lt : (u : ℕ) < 2 ^ k := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hle : (u : ℕ) ≤ 2 ^ k - 1 := u.2.2
    omega
  have hsum := Nat.sum_univ_ite_testBit_two_pow hu_lt
  simp only [hbit, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero] at hsum
  have hpos : 1 ≤ (u : ℕ) := u.2.1
  omega

/-- The base-`2` integer value of any `v : NonzeroBitVec k` lies in `{1, …, 2 ^ k - 1}`. -/
theorem sum_nonzeroBitVec_mem_posIcc {k : ℕ} (v : NonzeroBitVec k) :
    1 ≤ (∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ)) ∧
      (∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ)) ≤ 2 ^ k - 1 := by
  let J : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ v.1 j ≠ 0
  have hsum : (∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ)) = ∑ j ∈ J, 2 ^ (j : ℕ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp_all
  rw [hsum]
  refine ⟨?_, Nat.le_sub_one_of_lt (Nat.sum_fin_two_pow_lt J)⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp v.2
  have hj₀_mem : j₀ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  exact Nat.one_le_two_pow.trans
    (Finset.single_le_sum (f := fun j : Fin k ↦ 2 ^ (j : ℕ)) (fun _ _ ↦ Nat.zero_le _) hj₀_mem)

private lemma posIccEquivNonzeroBitVec_left_inv (k : ℕ) (u : posIcc k) :
    (⟨∑ j : Fin k,
        if (if (u : ℕ).testBit (j : ℕ) then (1 : ZMod 2) else 0) = 0 then 0 else 2 ^ (j : ℕ),
      sum_nonzeroBitVec_mem_posIcc
        ⟨fun j : Fin k ↦ if (u : ℕ).testBit (j : ℕ) then 1 else 0,
          posIcc_testBit_ne_zero u⟩⟩ : posIcc k) = u := by
  apply posIcc.ext
  have hu_lt : (u : ℕ) < 2 ^ k := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hle : (u : ℕ) ≤ 2 ^ k - 1 := u.2.2
    omega
  calc
    ∑ j : Fin k,
        (if (if (u : ℕ).testBit (j : ℕ) then (1 : ZMod 2) else 0) = 0 then 0 else 2 ^ (j : ℕ))
      = ∑ j : Fin k, (if (u : ℕ).testBit (j : ℕ) then 2 ^ (j : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases (u : ℕ).testBit (j : ℕ) <;> simp
    _ = (u : ℕ) := Nat.sum_univ_ite_testBit_two_pow hu_lt

private lemma posIccEquivNonzeroBitVec_right_inv (k : ℕ) (v : NonzeroBitVec k) :
    (⟨fun i : Fin k ↦
        if (∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ)).testBit (i : ℕ) then 1 else 0,
      posIcc_testBit_ne_zero
        ⟨∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ),
          sum_nonzeroBitVec_mem_posIcc v⟩⟩ : NonzeroBitVec k) = v := by
  ext i
  let J : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ v.1 j ≠ 0
  have hsum : (∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ)) = ∑ j ∈ J, 2 ^ (j : ℕ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp_all
  change (if (∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ)).testBit (i : ℕ) then
    (1 : ZMod 2) else 0) = v.1 i
  rw [hsum, Nat.testBit_sum_fin_two_pow]
  have hz : ∀ c : ZMod 2, (if decide (c ≠ 0) then (1 : ZMod 2) else 0) = c := by decide
  simpa [J] using hz (v.1 i)

/-- Canonical bijection between `1`-based positions `posIcc k` and `NonzeroBitVec k`, sending `u`
to its binary bit vector `j ↦ if u.testBit j then 1 else 0` and `v` to its base-`2` integer
`∑ j, if v.1 j = 0 then 0 else 2 ^ j`. -/
def posIccEquivNonzeroBitVec (k : ℕ) : posIcc k ≃ NonzeroBitVec k where
  toFun u :=
    ⟨fun j : Fin k ↦ if (u : ℕ).testBit (j : ℕ) then 1 else 0, posIcc_testBit_ne_zero u⟩
  invFun v :=
    ⟨∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ), sum_nonzeroBitVec_mem_posIcc v⟩
  left_inv := by exact posIccEquivNonzeroBitVec_left_inv k
  right_inv := by exact posIccEquivNonzeroBitVec_right_inv k

/-- Definitional expansion of `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec`. -/
theorem posIccEquivNonzeroBitVec_def (k : ℕ) :
    posIccEquivNonzeroBitVec k =
      { toFun := fun u ↦
          ⟨fun j : Fin k ↦ if (u : ℕ).testBit (j : ℕ) then 1 else 0, posIcc_testBit_ne_zero u⟩
        invFun := fun v ↦
          ⟨∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ), sum_nonzeroBitVec_mem_posIcc v⟩
        left_inv := (posIccEquivNonzeroBitVec k).left_inv
        right_inv := (posIccEquivNonzeroBitVec k).right_inv } := rfl

/-- Forward evaluation of `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec`. -/
@[simp, grind =]
theorem posIccEquivNonzeroBitVec_apply (k : ℕ) (u : posIcc k) :
    posIccEquivNonzeroBitVec k u =
      ⟨fun j : Fin k ↦ if (u : ℕ).testBit (j : ℕ) then 1 else 0, posIcc_testBit_ne_zero u⟩ :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec`. -/
@[simp, grind =]
theorem posIccEquivNonzeroBitVec_symm_apply (k : ℕ) (v : NonzeroBitVec k) :
    (posIccEquivNonzeroBitVec k).symm v =
      ⟨∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ), sum_nonzeroBitVec_mem_posIcc v⟩ :=
  rfl

/-- `posIccEquivNonzeroBitVec k` maps the power of two `2 ^ (j : ℕ)` to the `j`-th standard
basis vector `Pi.single j 1`. -/
theorem posIccEquivNonzeroBitVec_two_pow {k : ℕ} (j : Fin k) :
    posIccEquivNonzeroBitVec k
        ⟨2 ^ (j : ℕ), Nat.one_le_two_pow,
          Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by decide) j.isLt)⟩ =
      ⟨Pi.single j 1, Function.ne_iff.mpr ⟨j, by simp⟩⟩ := by
  apply Subtype.ext
  funext i
  change (if (2 ^ (j : ℕ)).testBit (i : ℕ) then (1 : ZMod 2) else 0) =
    (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Fin.val_inj, Ne.symm hij]

/-- `(posIccEquivNonzeroBitVec k).symm` maps the `j`-th standard basis vector `Pi.single j 1` to
the power of two `2 ^ (j : ℕ)`. -/
theorem posIccEquivNonzeroBitVec_symm_single {k : ℕ} (j : Fin k) :
    (posIccEquivNonzeroBitVec k).symm ⟨Pi.single j 1, Function.ne_iff.mpr ⟨j, by simp⟩⟩ =
      ⟨2 ^ (j : ℕ), Nat.one_le_two_pow,
        Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by decide) j.isLt)⟩ := by
  apply (posIccEquivNonzeroBitVec k).injective
  erw [(posIccEquivNonzeroBitVec k).apply_symm_apply]
  exact (posIccEquivNonzeroBitVec_two_pow j).symm

private lemma finEquivNonzeroBitVec_left_inv (k : ℕ) (i : Fin (2 ^ k - 1)) :
    (⟨((posIccEquivNonzeroBitVec k).symm
        (posIccEquivNonzeroBitVec k ⟨i.1 + 1, Nat.succ_pos i.1, i.isLt⟩)).1 - 1,
      pred_mem_fin_of_posIcc ((posIccEquivNonzeroBitVec k).symm
        (posIccEquivNonzeroBitVec k ⟨i.1 + 1, Nat.succ_pos i.1, i.isLt⟩))⟩ :
      Fin (2 ^ k - 1)) = i := by
  apply Fin.ext
  erw [(posIccEquivNonzeroBitVec k).symm_apply_apply]
  exact Nat.add_sub_cancel i.1 1

private lemma finEquivNonzeroBitVec_right_inv (k : ℕ) (v : NonzeroBitVec k) :
    posIccEquivNonzeroBitVec k
        ⟨((posIccEquivNonzeroBitVec k).symm v).1 - 1 + 1,
          Nat.succ_pos _,
          pred_mem_fin_of_posIcc ((posIccEquivNonzeroBitVec k).symm v)⟩ = v := by
  have h1 : 1 ≤ ((posIccEquivNonzeroBitVec k).symm v).1 :=
    ((posIccEquivNonzeroBitVec k).symm v).2.1
  have hsub :
      (⟨((posIccEquivNonzeroBitVec k).symm v).1 - 1 + 1,
        Nat.succ_pos _,
        pred_mem_fin_of_posIcc ((posIccEquivNonzeroBitVec k).symm v)⟩ : posIcc k) =
        (posIccEquivNonzeroBitVec k).symm v :=
    posIcc.ext (Nat.sub_add_cancel h1)
  erw [hsub]
  exact (posIccEquivNonzeroBitVec k).apply_symm_apply v

/-- Canonical bijection `Fin (2 ^ k - 1) ≃ NonzeroBitVec k` sending `0`-based index `i` to the
binary representation of `i + 1`. -/
def finEquivNonzeroBitVec (k : ℕ) : Fin (2 ^ k - 1) ≃ NonzeroBitVec k where
  toFun i := posIccEquivNonzeroBitVec k ⟨i.1 + 1, Nat.succ_pos i.1, i.isLt⟩
  invFun v :=
    ⟨((posIccEquivNonzeroBitVec k).symm v).1 - 1,
      pred_mem_fin_of_posIcc ((posIccEquivNonzeroBitVec k).symm v)⟩
  left_inv := by exact finEquivNonzeroBitVec_left_inv k
  right_inv := by exact finEquivNonzeroBitVec_right_inv k

/-- Definitional expansion of `Papers.arxiv_2201_02066.finEquivNonzeroBitVec`. -/
theorem finEquivNonzeroBitVec_def (k : ℕ) :
    finEquivNonzeroBitVec k =
      { toFun := fun i ↦ posIccEquivNonzeroBitVec k ⟨i.1 + 1, Nat.succ_pos i.1, i.isLt⟩
        invFun := fun v ↦
          ⟨((posIccEquivNonzeroBitVec k).symm v).1 - 1,
            pred_mem_fin_of_posIcc ((posIccEquivNonzeroBitVec k).symm v)⟩
        left_inv := (finEquivNonzeroBitVec k).left_inv
        right_inv := (finEquivNonzeroBitVec k).right_inv } := rfl

/-- Forward evaluation of `Papers.arxiv_2201_02066.finEquivNonzeroBitVec`. -/
@[simp, grind =]
theorem finEquivNonzeroBitVec_apply (k : ℕ) (i : Fin (2 ^ k - 1)) :
    finEquivNonzeroBitVec k i =
      ⟨fun j : Fin k ↦ if (i.1 + 1).testBit (j : ℕ) then 1 else 0,
        posIcc_testBit_ne_zero ⟨i.1 + 1, Nat.succ_pos i.1, i.isLt⟩⟩ := rfl

/-- Inverse evaluation of `Papers.arxiv_2201_02066.finEquivNonzeroBitVec`. -/
@[simp, grind =]
theorem finEquivNonzeroBitVec_symm_apply (k : ℕ) (v : NonzeroBitVec k) :
    (finEquivNonzeroBitVec k).symm v =
      ⟨(∑ j : Fin k, if v.1 j = 0 then 0 else 2 ^ (j : ℕ)) - 1,
        pred_mem_fin_of_posIcc ((posIccEquivNonzeroBitVec k).symm v)⟩ := rfl

end BitVecEquiv

section ParityCheckBridge

/-- Embedding a `1`-based binary sequence `a : ℕ → ZMod 2` into a word `NonzeroBitVec k → ZMod 2`
by evaluating `a` at the `1`-based position corresponding to each nonzero bit vector. -/
def toNonzeroBitVecWord (k : ℕ) (a : ℕ → ZMod 2) : NonzeroBitVec k → ZMod 2 :=
  fun v ↦ a ((posIccEquivNonzeroBitVec k).symm v).1

/-- Definitional expansion of `Papers.arxiv_2201_02066.toNonzeroBitVecWord`. -/
theorem toNonzeroBitVecWord_def (k : ℕ) (a : ℕ → ZMod 2) :
    toNonzeroBitVecWord k a = fun v ↦ a ((posIccEquivNonzeroBitVec k).symm v).1 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2201_02066.toNonzeroBitVecWord`. -/
@[simp, grind =]
theorem toNonzeroBitVecWord_apply (k : ℕ) (a : ℕ → ZMod 2) (v : NonzeroBitVec k) :
    toNonzeroBitVecWord k a v = a ((posIccEquivNonzeroBitVec k).symm v).1 := rfl

/-- Evaluating `toNonzeroBitVecWord k a` at `posIccEquivNonzeroBitVec k u` recovers `a u.1`. -/
@[simp↓]
theorem toNonzeroBitVecWord_posIccEquivNonzeroBitVec (k : ℕ) (a : ℕ → ZMod 2) (u : posIcc k) :
    toNonzeroBitVecWord k a (posIccEquivNonzeroBitVec k u) = a u.1 := by
  rw [toNonzeroBitVecWord_apply, Equiv.symm_apply_apply]

/-- For every `k : ℕ`, `a : ℕ → ZMod 2`, and `j : Fin k`, the `j`-th coordinate of
`hammingParityCheck k (toNonzeroBitVecWord k a)` equals the sum of `a u` over all
`u ∈ Finset.Icc 0 (2 ^ k - 1)` whose `(j : ℕ)`-th bit is set. -/
theorem hammingParityCheck_toNonzeroBitVecWord (k : ℕ) (a : ℕ → ZMod 2) (j : Fin k) :
    hammingParityCheck k (toNonzeroBitVecWord k a) j =
      ∑ u ∈ (Finset.Icc 0 (2 ^ k - 1)).filter (fun u ↦ u.testBit (j : ℕ)), a u := by
  rw [hammingParityCheck_apply, Finset.sum_apply]
  calc
    ∑ v : NonzeroBitVec k, (toNonzeroBitVecWord k a v • v.1) j
      = ∑ u : posIcc k,
          (toNonzeroBitVecWord k a (posIccEquivNonzeroBitVec k u) •
            (posIccEquivNonzeroBitVec k u).1) j :=
        (Fintype.sum_equiv (posIccEquivNonzeroBitVec k) _ _ fun _ ↦ rfl).symm
    _ = ∑ u : posIcc k, if u.1.testBit (j : ℕ) then a u.1 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, toNonzeroBitVecWord_posIccEquivNonzeroBitVec,
          posIccEquivNonzeroBitVec_apply]
        change a u.1 * (if (u : ℕ).testBit (j : ℕ) then (1 : ZMod 2) else 0) =
          if u.1.testBit (j : ℕ) then a u.1 else 0
        split_ifs <;> simp
    _ = ∑ u ∈ Finset.Icc 1 (2 ^ k - 1), if u.testBit (j : ℕ) then a u else 0 := by
        refine Finset.sum_bij (fun (u : posIcc k) _ ↦ (u : ℕ))
          (fun u _ ↦ Finset.mem_Icc.mpr u.2)
          (fun _ _ _ _ h ↦ posIcc.ext h)
          (fun u hu ↦ ⟨⟨u, Finset.mem_Icc.mp hu⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
    _ = ∑ u ∈ (Finset.Icc 1 (2 ^ k - 1)).filter (fun u ↦ u.testBit (j : ℕ)), a u :=
        (Finset.sum_filter _ _).symm
    _ = ∑ u ∈ (Finset.Icc 0 (2 ^ k - 1)).filter (fun u ↦ u.testBit (j : ℕ)), a u := by
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_Icc]
        rcases eq_or_ne u 0 with rfl | hu
        · simp
        · refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.zero_le u, h1.2⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨?_, h1.2⟩, h2⟩⟩
          omega

/-- An embedded word `toNonzeroBitVecWord k a` belongs to `binaryHammingCode k` if and only if
for every `j : Fin k`, the sum of `a u` over all `u ∈ Finset.Icc 0 (2 ^ k - 1)` with bit `j` set
vanishes in `ZMod 2`. -/
theorem mem_binaryHammingCode_iff_sum_testBit_eq_zero (k : ℕ) (a : ℕ → ZMod 2) :
    toNonzeroBitVecWord k a ∈ binaryHammingCode k ↔
      ∀ j : Fin k,
        ∑ u ∈ (Finset.Icc 0 (2 ^ k - 1)).filter (fun u ↦ u.testBit (j : ℕ)), a u = 0 := by
  rw [binaryHammingCode_def, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Pi.zero_apply, hammingParityCheck_toNonzeroBitVecWord]

/-- Adding a single unit error at `v₀ : NonzeroBitVec k` to a codeword `c ∈ binaryHammingCode k`
yields syndrome `v₀.1`. -/
theorem hammingParityCheck_add_single_of_mem_code {k : ℕ} {c : NonzeroBitVec k → ZMod 2}
    (hc : c ∈ binaryHammingCode k) (v₀ : NonzeroBitVec k) :
    hammingParityCheck k (c + Pi.single v₀ 1) = v₀.1 := by
  have hc_ker : hammingParityCheck k c = 0 :=
    LinearMap.mem_ker.mp (binaryHammingCode_def k ▸ hc)
  rw [map_add, hc_ker, zero_add, hammingParityCheck_single, one_smul]

/-- If `c ∈ binaryHammingCode k` and `b : NonzeroBitVec k → ZMod 2` has Hamming distance `1` from
`c`, then there is a unique error coordinate `v₀ : NonzeroBitVec k` such that
`b = c + Pi.single v₀ 1`, and for any such `v₀`, the base-`2` integer value of the syndrome
`hammingParityCheck k b` equals the `1`-based position `((posIccEquivNonzeroBitVec k).symm v₀ : ℕ)`.
-/
theorem syndrome_eq_errorPos_of_hammingDist_eq_one {k : ℕ} {c b : NonzeroBitVec k → ZMod 2}
    (hc : c ∈ binaryHammingCode k) (hdist : hammingDist c b = 1) :
    (∃! v₀ : NonzeroBitVec k, b = c + Pi.single v₀ 1) ∧
      ∀ v₀ : NonzeroBitVec k, b = c + Pi.single v₀ 1 →
        ∑ j : Fin k, (hammingParityCheck k b j).val * 2 ^ (j : ℕ) =
          ((posIccEquivNonzeroBitVec k).symm v₀ : ℕ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v₀, hv₀⟩ := (hammingDist_eq_one_iff_exists_single c b).mp hdist
    refine ⟨v₀, hv₀, fun v₁ hv₁ ↦ ?_⟩
    have hsingle : (Pi.single v₁ (1 : ZMod 2) : NonzeroBitVec k → ZMod 2) = Pi.single v₀ 1 :=
      add_left_cancel (hv₁.symm.trans hv₀)
    by_contra hne
    have hev := congrFun hsingle v₁
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hev
    exact one_ne_zero hev
  · rintro v₀ rfl
    rw [hammingParityCheck_add_single_of_mem_code hc v₀, posIccEquivNonzeroBitVec_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : ∀ x : ZMod 2, x.val = if x = 0 then 0 else 1 := by decide
    rw [hval (v₀.1 j)]
    split_ifs <;> simp

end ParityCheckBridge

end Papers.arxiv_2201_02066
