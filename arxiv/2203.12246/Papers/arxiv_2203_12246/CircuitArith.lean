module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihuai Chen, Siyao Guo, Qian Li, Chengyu
   Lin, Xiaoming Sun, "New Distinguishers for Negation-Limited Weak Pseudorandom Functions",
   arXiv:2203.12246, https://arxiv.org/abs/2203.12246. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Synthesis
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Computability.Circuit.Boolean.Word
public import Papers.arxiv_2203_12246.SliceBasis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Morgan Circuit Arithmetic and Filmus Basis Synthesis

Constructive De Morgan circuit synthesis bounds (`Cslib.Circuits.Synthesis`) for unsigned
`BitVec w` arithmetic (bit-to-word, shift, finite list sums, absolute difference, unsigned
multiplication, keyed argmin), Hamming-weight equality testing, and Filmus basis evaluations
`χ_{A, B}` and `χ_B` over packed sample bitstrings. These combinators instantiate the explicit
De Morgan circuits for Algorithm 1 (`Distinguisher.lean`) and Algorithm 2 (`WeakLearner.lean`).

## Main definitions

* `Papers.arxiv_2203_12246.packSamples`, `unpackSampleX`, `unpackSampleY`: packing and
  unpacking `m` labelled `n`-bit samples in `BitString (m * (n + 1))`.
* `Papers.arxiv_2203_12246.bitVecSum`: modular sum of a list of `BitVec w` words.
* `Papers.arxiv_2203_12246.wordAbsSub`: unsigned absolute difference `|a - b|` in `BitVec w`.
* `Papers.arxiv_2203_12246.keyedMinWord`: keyed minimum of `(BitVec k, Bool)` pairs.
* `Papers.arxiv_2203_12246.chiPairPos`, `chiPairNeg`: Boolean indicators for `χ_{A, B}(x) = 1`
  and `χ_{A, B}(x) = -1`.

## Main results

* `Papers.arxiv_2203_12246.synthesis_word_ofBool`, `synthesis_word_sum_list`,
  `synthesis_word_absSub`, `synthesis_word_mul`, `synthesis_word_ule`,
  `synthesis_foldl_keyedMinWord`: De Morgan gate bounds for word arithmetic.
* `Papers.arxiv_2203_12246.synthesis_weight_word`, `synthesis_weight_eq`: Hamming-weight word
  and exact weight equality test in `O(n w)` gates.
* `Papers.arxiv_2203_12246.synthesis_chiPairFlags`: computing `(chiPairPos, chiPairNeg)` in
  `O(d)` gates.
-/

public section

namespace Papers.arxiv_2203_12246

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open scoped BigOperators

/-! ### Packing and unpacking `m` labelled `n`-bit samples -/

/-- Pack `m` labelled samples `(x_j, y_j)` into a bitstring of width `m * (n + 1)`. -/
def packSamples {m n : ℕ} (s : Fin m → BitString n × Bool) : BitString (m * (n + 1)) :=
  fun idx =>
    let q := idx.1 / (n + 1)
    let r := idx.1 % (n + 1)
    if hq : q < m then
      if hr : r < n then (s ⟨q, hq⟩).1 ⟨r, hr⟩
      else (s ⟨q, hq⟩).2
    else false

/-- Index of coordinate `i` of sample `j`'s input `x_j` inside `BitString (m * (n + 1))`. -/
def sampleXIdx {m n : ℕ} (j : Fin m) (i : Fin n) : Fin (m * (n + 1)) :=
  ⟨j.1 * (n + 1) + i.1, by
    have h1 : j.1 + 1 ≤ m := j.2
    have h2 : (j.1 + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) h1
    have hi : i.1 < n := i.2
    nlinarith⟩

/-- Value of `sampleXIdx j i`. -/
theorem sampleXIdx_val {m n : ℕ} (j : Fin m) (i : Fin n) :
    (sampleXIdx j i).1 = j.1 * (n + 1) + i.1 := by rfl

/-- Index of sample `j`'s label bit `y_j` inside `BitString (m * (n + 1))`. -/
def sampleYIdx {m n : ℕ} (j : Fin m) : Fin (m * (n + 1)) :=
  ⟨j.1 * (n + 1) + n, by
    have h1 : j.1 + 1 ≤ m := j.2
    have h2 : (j.1 + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) h1
    nlinarith⟩

/-- Value of `sampleYIdx j`. -/
theorem sampleYIdx_val {m : ℕ} (n : ℕ) (j : Fin m) :
    (sampleYIdx (n := n) j).1 = j.1 * (n + 1) + n := by rfl

/-- Extract the `j`-th sample point `x_j` from a packed bitstring. -/
def unpackSampleX {m n : ℕ} (z : BitString (m * (n + 1))) (j : Fin m) : BitString n :=
  fun i => z (sampleXIdx j i)

/-- Coordinate evaluation of `unpackSampleX`. -/
theorem unpackSampleX_apply {m n : ℕ} (z : BitString (m * (n + 1))) (j : Fin m) (i : Fin n) :
    unpackSampleX z j i = z (sampleXIdx j i) := by rfl

/-- Extract the `j`-th sample label `y_j` from a packed bitstring. -/
def unpackSampleY {m n : ℕ} (z : BitString (m * (n + 1))) (j : Fin m) : Bool :=
  z (sampleYIdx j)

/-- Evaluation of `unpackSampleY`. -/
theorem unpackSampleY_apply {m n : ℕ} (z : BitString (m * (n + 1))) (j : Fin m) :
    unpackSampleY z j = z (sampleYIdx j) := by rfl

/-- Unpacking `x_j` recovers the original point from `packSamples`. -/
@[simp]
theorem unpackSampleX_packSamples {m n : ℕ} (s : Fin m → BitString n × Bool) (j : Fin m) :
    unpackSampleX (packSamples s) j = (s j).1 := by
  funext i
  unfold unpackSampleX packSamples sampleXIdx
  have hdiv : (j.1 * (n + 1) + i.1) / (n + 1) = j.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (j.1 * (n + 1) + i.1) % (n + 1) = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [hdiv, hmod, j.2, i.2, ↓reduceDIte]

/-- Unpacking `y_j` recovers the original label from `packSamples`. -/
@[simp]
theorem unpackSampleY_packSamples {m n : ℕ} (s : Fin m → BitString n × Bool) (j : Fin m) :
    unpackSampleY (packSamples s) j = (s j).2 := by
  unfold unpackSampleY packSamples sampleYIdx
  have hdiv : (j.1 * (n + 1) + n) / (n + 1) = j.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (j.1 * (n + 1) + n) % (n + 1) = n := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [hdiv, hmod, j.2, lt_irrefl, ↓reduceDIte]

/-! ### Unsigned `BitVec w` arithmetic synthesis -/

/-- Helper: every bit of an available word is in `s`. -/
theorem mem_of_wordWires_subset {N w : ℕ} {s : Set (BooleanFunction N)}
    {a : BitString N → BitVec w} (ha : wordWires a ⊆ s) (i : Fin w) :
    (fun x => (a x).getLsbD i.val) ∈ s :=
  ha ⟨i, rfl⟩

/-- Unsigned `≤` comparison `a ≤ b` (`!b.ult a`) in `5 w + 3` gates. -/
theorem synthesis_word_ule {N w : ℕ} {s : Set (BooleanFunction N)}
    {a b : BitString N → BitVec w} (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis interpretation s {fun x => decide (a x ≤ b x)} (5 * w + 3) := by
  have hult := Synthesis.word_ult b a (mem_of_wordWires_subset hb) (mem_of_wordWires_subset ha)
  refine Synthesis.congr_iff hult.not fun x => ?_
  simp only [BitVec.ult, BitVec.le_def, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt]

/-- Single-bit `Bool` promoted to a `w`-bit unsigned word (`0` or `1`) using `1` gate. -/
theorem synthesis_word_ofBool {N w : ℕ} {s : Set (BooleanFunction N)}
    {f : BooleanFunction N} (hf : f ∈ s) :
    Synthesis interpretation s
      (wordWires fun x => BitVec.ofNat w (f x).toNat) 1 := by
  have hconst : Synthesis interpretation s {fun _ : BitString N => false} 1 :=
    Synthesis.const false
  refine hconst.trans (Synthesis.of_subset ?_)
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val = 0
  · left
    have hw : 0 < w := by omega
    have hfun : (fun x : BitString N => (BitVec.ofNat w (f x).toNat).getLsbD i.val) = f := by
      funext x
      rw [hi, BitVec.getLsbD_ofNat]
      cases f x <;> simp [hw]
    simpa only [hfun] using hf
  · right
    have hfun : (fun x : BitString N => (BitVec.ofNat w (f x).toNat).getLsbD i.val) =
        fun _ => false := by
      funext x
      have hlt : (f x).toNat < 2 ^ i.val := by
        have h2 : 2 ≤ 2 ^ i.val := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ i.val := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hf1 : (f x).toNat ≤ 1 := by cases f x <;> simp
        omega
      rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hlt, Bool.and_false]
    exact Set.mem_singleton_iff.mpr hfun

/-- Modular sum of a list of `BitVec w` words (right-folded). -/
def bitVecSum {w : ℕ} : List (BitVec w) → BitVec w
  | [] => 0
  | a :: l => a + bitVecSum l

/-- Sum of an empty list of words is `0`. -/
@[simp]
theorem bitVecSum_nil {w : ℕ} : bitVecSum ([] : List (BitVec w)) = 0 := by rfl

/-- Sum of a cons list adds the head to the tail sum. -/
@[simp]
theorem bitVecSum_cons {w : ℕ} (a : BitVec w) (l : List (BitVec w)) :
    bitVecSum (a :: l) = a + bitVecSum l := by rfl

/-- Modular value of `bitVecSum`: `(bitVecSum l).toNat = (l.map BitVec.toNat).sum % 2 ^ w`. -/
theorem toNat_bitVecSum {w : ℕ} (l : List (BitVec w)) :
    (bitVecSum l).toNat = (l.map BitVec.toNat).sum % 2 ^ w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [bitVecSum_cons, BitVec.toNat_add, ih, List.map_cons, List.sum_cons, Nat.add_mod,
      Nat.mod_mod, ← Nat.add_mod]

/-- Exact value of `bitVecSum` when the natural-number sum does not overflow `2 ^ w`. -/
theorem toNat_bitVecSum_of_lt {w : ℕ} (l : List (BitVec w))
    (hlt : (l.map BitVec.toNat).sum < 2 ^ w) :
    (bitVecSum l).toNat = (l.map BitVec.toNat).sum := by
  rw [toNat_bitVecSum, Nat.mod_eq_of_lt hlt]

/-- Synthesize a list of `BitVec w` words (each at cost `≤ c`) and sum them in `BitVec w`. -/
theorem synthesis_word_sum_list {N w : ℕ} {α : Type*} {s : Set (BooleanFunction N)}
    (l : List α) (f : α → BitString N → BitVec w) {c : ℕ}
    (hf : ∀ a ∈ l, Synthesis interpretation s (wordWires (f a)) c) :
    Synthesis interpretation s (wordWires fun x => bitVecSum (l.map fun a => f a x))
      (w + l.length * (c + 12 * w + 1)) := by
  induction l with
  | nil =>
    simpa [bitVecSum] using (Synthesis.word_const (s := s) (0 : BitVec w))
  | cons a l ih =>
    have ha := hf a (List.mem_cons_self ..)
    have htl := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    have hboth := ha.union htl
    have hadd := Synthesis.word_add
      (s := s ∪ (wordWires (f a) ∪ wordWires fun x => bitVecSum (l.map fun b => f b x)))
      (f a) (fun x => bitVecSum (l.map fun b => f b x))
      (fun i => Or.inr (Or.inl ⟨i, rfl⟩))
      (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
    have hcomb := hboth.trans hadd
    refine hcomb.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [List.length_cons]
    ring_nf
    omega

/-- Unsigned absolute difference `|a - b|` in `BitVec w`. -/
def wordAbsSub {w : ℕ} (a b : BitVec w) : BitVec w :=
  if a.ult b then b - a else a - b

/-- Exact natural-number value of `wordAbsSub a b`. -/
theorem toNat_wordAbsSub {w : ℕ} (a b : BitVec w) :
    (wordAbsSub a b).toNat = Int.natAbs ((a.toNat : ℤ) - (b.toNat : ℤ)) := by
  unfold wordAbsSub
  by_cases h : a.toNat < b.toNat
  · have hult : a.ult b = true := by simp [BitVec.ult, h]
    rw [ite_eq_left hult]
    have hsub : (b - a).toNat = b.toNat - a.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (le_of_lt h))
    rw [hsub]
    omega
  · have hult : a.ult b = false := by simp [BitVec.ult, h]
    rw [ite_eq_right (by simp [hult])]
    have hle : b ≤ a := BitVec.le_def.mpr (not_lt.mp h)
    have hsub : (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le hle
    rw [hsub]
    omega

/-- Real-valued cast of `wordAbsSub a b` equals `|(a.toNat : ℝ) - (b.toNat : ℝ)|`. -/
theorem toNat_wordAbsSub_real {w : ℕ} (a b : BitVec w) :
    ((wordAbsSub a b).toNat : ℝ) = |(a.toNat : ℝ) - (b.toNat : ℝ)| := by
  rw [toNat_wordAbsSub]
  by_cases h : a.toNat ≤ b.toNat
  · have hnat : Int.natAbs ((a.toNat : ℤ) - (b.toNat : ℤ)) = b.toNat - a.toNat := by omega
    have hle : (a.toNat : ℝ) ≤ (b.toNat : ℝ) := by exact_mod_cast h
    rw [hnat, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have hlt : b.toNat ≤ a.toNat := by omega
    have hnat : Int.natAbs ((a.toNat : ℤ) - (b.toNat : ℤ)) = a.toNat - b.toNat := by omega
    have hge : (b.toNat : ℝ) ≤ (a.toNat : ℝ) := by exact_mod_cast hlt
    rw [hnat, Nat.cast_sub hlt, abs_of_nonneg (by linarith)]

/-- Synthesizing `wordAbsSub a b` from available `a` and `b` costs `35 * w + 4` gates. -/
theorem synthesis_word_absSub {N w : ℕ} {s : Set (BooleanFunction N)}
    {a b : BitString N → BitVec w} (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis interpretation s (wordWires fun x => wordAbsSub (a x) (b x)) (35 * w + 4) := by
  have h1 := Synthesis.word_ult a b (mem_of_wordWires_subset ha) (mem_of_wordWires_subset hb)
  have h2 := Synthesis.word_sub b a (mem_of_wordWires_subset hb) (mem_of_wordWires_subset ha)
  have h3 := Synthesis.word_sub a b (mem_of_wordWires_subset ha) (mem_of_wordWires_subset hb)
  have h123 := (h1.union h2).union h3
  have hmux := Synthesis.word_mux
    (s := s ∪ ((({fun x => (a x).ult (b x)} ∪ wordWires fun x => b x - a x) ∪
      wordWires fun x => a x - b x)))
    (fun x => b x - a x) (fun x => a x - b x) (fun x => (a x).ult (b x))
    (Or.inr (Or.inl (Or.inl rfl)))
    (fun i => Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))
    (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
  exact (h123.trans hmux).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Shift-and-add identity for `BitVec w` multiplication:
`a * b = bitVecSum (List.ofFn fun i : Fin w => if b.getLsbD i.val then a <<< i.val else 0)`. -/
theorem bitVec_mul_eq_sum_shift {w : ℕ} (a b : BitVec w) :
    a * b =
      bitVecSum (List.ofFn fun i : Fin w => if b.getLsbD i.val then a <<< i.val else 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_bitVecSum, BitVec.toNat_mul, List.map_ofFn, List.sum_ofFn]
  have hb_exp : b.toNat = ∑ i : Fin w, (if b.getLsbD i.val then 2 ^ i.val else 0) := by
    have hgen : ∀ k (n : ℕ), n < 2 ^ k →
        n = ∑ i : Fin k, if n.testBit i.val then 2 ^ i.val else 0 := by
      intro k
      induction k with
      | zero =>
        intro n hn
        simp at hn ⊢
        omega
      | succ k ih =>
        intro n hn
        rw [Fin.sum_univ_succ]
        have hdiv : n / 2 < 2 ^ k := by
          rw [pow_succ'] at hn
          omega
        have hrec := ih (n / 2) hdiv
        have hstep : ∑ i : Fin k, (if n.testBit i.succ.val then 2 ^ i.succ.val else 0) =
            2 * ∑ i : Fin k, (if (n / 2).testBit i.val then 2 ^ i.val else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.val_succ, Nat.testBit_succ, pow_succ']
          split_ifs <;> ring
        rw [hstep, ← hrec]
        have h0 : (if n.testBit 0 then 2 ^ 0 else 0) = n % 2 := by
          rw [Nat.testBit_zero]
          by_cases hodd : n % 2 = 1
          · simp [hodd]
          · simp [hodd]; omega
        rw [Fin.val_zero, h0]
        omega
    exact hgen w b.toNat b.isLt
  have hterm : ∀ i : Fin w,
      (if b.getLsbD i.val then a <<< i.val else 0).toNat % 2 ^ w =
        (a.toNat * if b.getLsbD i.val then 2 ^ i.val else 0) % 2 ^ w := by
    intro i
    split_ifs with hb
    · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mod]
    · simp
  rw [Finset.sum_nat_mod]
  conv_lhs => rw [hb_exp, Finset.mul_sum, Finset.sum_nat_mod]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hterm i).symm

/-- Unsigned `w`-bit multiplication `a * b` in `13 * w ^ 2 + 2 * w + 1` gates. -/
theorem synthesis_word_mul {N w : ℕ} {s : Set (BooleanFunction N)}
    {a b : BitString N → BitVec w} (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis interpretation s (wordWires fun x => a x * b x) (13 * w ^ 2 + 2 * w + 1) := by
  have hfalse : Synthesis interpretation s {fun _ : BitString N => false} 1 :=
    Synthesis.const false
  have hpart (i : Fin w) :
      Synthesis interpretation (s ∪ {fun _ : BitString N => false})
        (wordWires fun x => if (b x).getLsbD i.val then a x <<< i.val else 0) w := by
    have hfam := Synthesis.family (I := interpretation) (s := s ∪ {fun _ : BitString N => false})
      (fun j : Fin w => fun x =>
        (if (b x).getLsbD i.val then a x <<< i.val else 0).getLsbD j.val)
      (fun _ => 1) fun j => by
        by_cases hji : i.val ≤ j.val
        · have heq : (fun x : BitString N =>
              (if (b x).getLsbD i.val then a x <<< i.val else 0).getLsbD j.val) =
              fun x => (b x).getLsbD i.val && (a x).getLsbD (j.val - i.val) := by
            funext x
            cases hbi : (b x).getLsbD i.val
            · simp
            · simp only [↓reduceIte, Bool.true_and]
              rw [BitVec.getLsbD_shiftLeft]
              simp [j.isLt, not_lt.mpr hji]
          rw [heq]
          exact (Synthesis.of_mem (Or.inl (hb ⟨i, rfl⟩))).and
            (Synthesis.of_mem (Or.inl (ha ⟨⟨j.val - i.val, by omega⟩, rfl⟩)))
        · have hzero : (fun x : BitString N =>
              (if (b x).getLsbD i.val then a x <<< i.val else 0).getLsbD j.val) =
              fun _ => false := by
            funext x
            have hlt : j.val < i.val := by omega
            cases hbi : (b x).getLsbD i.val
            · simp
            · simp only [↓reduceIte]
              rw [BitVec.getLsbD_shiftLeft]
              simp [hlt]
          rw [hzero]
          exact (Synthesis.of_mem (Or.inr rfl)).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
    simpa [wordWires, Finset.sum_const, smul_eq_mul] using hfam
  have hsum := synthesis_word_sum_list (s := s ∪ {fun _ : BitString N => false})
    (List.finRange w)
    (fun i x => if (b x).getLsbD i.val then a x <<< i.val else 0)
    (fun i _ => hpart i)
  have hmap_finRange (g : Fin w → BitVec w) : (List.finRange w).map g = List.ofFn g := by
    apply List.ext_getElem <;> simp
  have heq : (fun x => bitVecSum ((List.finRange w).map fun i =>
      if (b x).getLsbD i.val then a x <<< i.val else 0)) =
      fun x => a x * b x := by
    funext x
    rw [bitVec_mul_eq_sum_shift (a x) (b x), hmap_finRange]
  rw [heq] at hsum
  refine (hfalse.trans hsum).mono Set.Subset.rfl Set.Subset.rfl ?_
  rw [List.length_finRange]
  ring_nf
  omega

/-- Multiply an available word `a` by a constant `c : BitVec w` in
`13 * w ^ 2 + 3 * w + 1` gates. -/
theorem synthesis_word_mul_const {N w : ℕ} {s : Set (BooleanFunction N)}
    {a : BitString N → BitVec w} (ha : wordWires a ⊆ s) (c : BitVec w) :
    Synthesis interpretation s (wordWires fun x => a x * c) (13 * w ^ 2 + 3 * w + 1) := by
  have hc := Synthesis.word_const (s := s) c
  have hmul := synthesis_word_mul (s := s ∪ wordWires fun _ => c) (a := a) (b := fun _ => c)
    (ha.trans Set.subset_union_left) Set.subset_union_right
  exact (hc.trans hmul).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-! ### Keyed minimum (argmin) over a finite list of `(key, payload)` records -/

/-- Select the `(key, payload)` pair with the smaller `BitVec k` key (first on ties). -/
def keyedMinWord {k : ℕ} (a b : BitVec k × Bool) : BitVec k × Bool :=
  if b.1.ult a.1 then b else a

/-- Defining equation of `keyedMinWord`. -/
theorem keyedMinWord_eq {k : ℕ} (a b : BitVec k × Bool) :
    keyedMinWord a b = if b.1.ult a.1 then b else a := by rfl

/-- Folding `keyedMinWord` over a nonempty list returns a pair achieving the minimum key. -/
theorem foldl_keyedMinWord_spec {k : ℕ} (hd : BitVec k × Bool) (tl : List (BitVec k × Bool)) :
    let res := tl.foldl keyedMinWord hd
    (res = hd ∨ res ∈ tl) ∧
      res.1.toNat ≤ hd.1.toNat ∧ ∀ p ∈ tl, res.1.toNat ≤ p.1.toNat := by
  induction tl generalizing hd with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons]
    have hrec := ih (keyedMinWord hd x)
    have hstep : (keyedMinWord hd x).1.toNat ≤ hd.1.toNat ∧
        (keyedMinWord hd x).1.toNat ≤ x.1.toNat ∧
        (keyedMinWord hd x = hd ∨ keyedMinWord hd x = x) := by
      unfold keyedMinWord
      by_cases hlt : x.1.toNat < hd.1.toNat
      · have hult : x.1.ult hd.1 = true := by simp [BitVec.ult, hlt]
        rw [ite_eq_left hult]
        exact ⟨le_of_lt hlt, le_rfl, Or.inr rfl⟩
      · have hult : x.1.ult hd.1 = false := by simp [BitVec.ult, hlt]
        rw [ite_eq_right (by simp [hult])]
        exact ⟨le_rfl, not_lt.mp hlt, Or.inl rfl⟩
    refine ⟨?_, hrec.2.1.trans hstep.1, fun p hp => ?_⟩
    · rcases hrec.1 with heq | hmem
      · rcases hstep.2.2 with h1 | h2
        · exact Or.inl (heq.trans h1)
        · exact Or.inr (List.mem_cons_self .. |> fun h => (heq.trans h2).symm ▸ h)
      · exact Or.inr (List.mem_cons_of_mem x hmem)
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact hrec.2.1.trans hstep.2.1
      · exact hrec.2.2 p hmem

/-- Synthesizing `keyedMinWord` of two available `(BitVec k, Bool)` pairs costs
`9 * k + 6` gates. -/
theorem synthesis_keyedMinWord {N k : ℕ} {s : Set (BooleanFunction N)}
    {ak bk : BitString N → BitVec k} {ap bp : BooleanFunction N}
    (hak : wordWires ak ⊆ s) (hbk : wordWires bk ⊆ s) (hap : ap ∈ s) (hbp : bp ∈ s) :
    Synthesis interpretation s
      (wordWires (fun x => (keyedMinWord (ak x, ap x) (bk x, bp x)).1) ∪
        {fun x => (keyedMinWord (ak x, ap x) (bk x, bp x)).2}) (9 * k + 6) := by
  have hult := Synthesis.word_ult bk ak (mem_of_wordWires_subset hbk) (mem_of_wordWires_subset hak)
  have hkmux := Synthesis.word_mux (s := s ∪ {fun x => (bk x).ult (ak x)}) bk ak
    (fun x => (bk x).ult (ak x)) (Or.inr rfl)
    (fun i => Or.inl (hbk ⟨i, rfl⟩)) (fun i => Or.inl (hak ⟨i, rfl⟩))
  have hpmux := Synthesis.mux (s := s ∪ {fun x => (bk x).ult (ak x)})
    (f := fun x => (bk x).ult (ak x)) (a := bp) (b := ap)
    (Or.inr rfl) (Or.inl hbp) (Or.inl hap)
  have hcomb := hult.trans (hkmux.union hpmux)
  have h1 : (fun x => (keyedMinWord (ak x, ap x) (bk x, bp x)).1) =
      fun x => if (bk x).ult (ak x) then bk x else ak x := by
    funext x; unfold keyedMinWord; split_ifs <;> rfl
  have h2 : (fun x => (keyedMinWord (ak x, ap x) (bk x, bp x)).2) =
      fun x => if (bk x).ult (ak x) then bp x else ap x := by
    funext x; unfold keyedMinWord; split_ifs <;> rfl
  rw [h1, h2]
  exact hcomb.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Synthesizing the `foldl keyedMinWord` across a list of available pairs. -/
theorem synthesis_foldl_keyedMinWord {N k : ℕ} {s : Set (BooleanFunction N)}
    (hd : (BitString N → BitVec k) × BooleanFunction N)
    (tl : List ((BitString N → BitVec k) × BooleanFunction N))
    (hhd : wordWires hd.1 ⊆ s ∧ hd.2 ∈ s)
    (htl : ∀ p ∈ tl, wordWires p.1 ⊆ s ∧ p.2 ∈ s) :
    Synthesis interpretation s
      (wordWires (fun x => ((tl.map fun p => (p.1 x, p.2 x)).foldl keyedMinWord (hd.1 x, hd.2 x)).1)
        ∪ {fun x => ((tl.map fun p => (p.1 x, p.2 x)).foldl keyedMinWord (hd.1 x, hd.2 x)).2})
      (tl.length * (9 * k + 6)) := by
  induction tl generalizing hd s with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, List.length_nil, zero_mul]
    exact Synthesis.of_subset (Set.union_subset hhd.1 (Set.singleton_subset_iff.mpr hhd.2))
  | cons p tl ih =>
    have hp := htl p (List.mem_cons_self ..)
    have hstep := synthesis_keyedMinWord hhd.1 hp.1 hhd.2 hp.2
    let nxt : (BitString N → BitVec k) × BooleanFunction N :=
      (fun x => (keyedMinWord (hd.1 x, hd.2 x) (p.1 x, p.2 x)).1,
       fun x => (keyedMinWord (hd.1 x, hd.2 x) (p.1 x, p.2 x)).2)
    have hrec := ih (s := s ∪ (wordWires nxt.1 ∪ {nxt.2})) nxt
      ⟨Set.Subset.trans Set.subset_union_left Set.subset_union_right,
       Or.inr (Or.inr rfl)⟩
      (fun q hq =>
        let h := htl q (List.mem_cons_of_mem p hq)
        ⟨h.1.trans Set.subset_union_left, Or.inl h.2⟩)
    have hcomb := hstep.trans hrec
    have hfold : ∀ x,
        ((tl.map fun q => (q.1 x, q.2 x)).foldl keyedMinWord (nxt.1 x, nxt.2 x)) =
          (((p :: tl).map fun q => (q.1 x, q.2 x)).foldl keyedMinWord (hd.1 x, hd.2 x)) := by
      intro x
      simp [nxt]
    simp_rw [hfold] at hcomb
    refine hcomb.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [List.length_cons]
    ring_nf
    omega

/-! ### Hamming-weight and Filmus `χ_{A, B}` synthesis -/

/-- Computing `BitVec.ofNat w (weight (fun i => f i x))` from available bits `f : Fin n → _`. -/
theorem synthesis_weight_word {N n w : ℕ} {s : Set (BooleanFunction N)}
    (f : Fin n → BooleanFunction N) (hf : ∀ i : Fin n, f i ∈ s) :
    Synthesis interpretation s
      (wordWires fun x => BitVec.ofNat w (weight fun i => f i x))
      (w + n * (12 * w + 2)) := by
  have hsum := synthesis_word_sum_list (s := s) (List.finRange n)
    (fun i x => BitVec.ofNat w (f i x).toNat)
    (fun i _ => synthesis_word_ofBool (hf i))
  have heq : (fun x => bitVecSum ((List.finRange n).map fun i => BitVec.ofNat w (f i x).toNat)) =
      fun x => BitVec.ofNat w (weight fun i => f i x) := by
    funext x
    apply BitVec.eq_of_toNat_eq
    rw [toNat_bitVecSum, BitVec.toNat_ofNat, weight_eq_sum_toNat, List.map_map]
    have hmap_finRange (g : Fin n → ℕ) : (List.finRange n).map g = List.ofFn g := by
      apply List.ext_getElem <;> simp
    rw [hmap_finRange, List.sum_ofFn, Finset.sum_nat_mod,
      Finset.sum_nat_mod (f := fun i => (f i x).toNat)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (BitVec.ofNat w (f i x).toNat).toNat % 2 ^ w = (f i x).toNat % 2 ^ w
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  rw [heq] at hsum
  refine hsum.mono Set.Subset.rfl Set.Subset.rfl ?_
  rw [List.length_finRange]
  ring_nf
  omega

/-- Testing exact Hamming weight `weight (fun i => f i x) = r` when `n < 2 ^ w` and `r < 2 ^ w`. -/
theorem synthesis_weight_eq {N n w r : ℕ} {s : Set (BooleanFunction N)}
    (f : Fin n → BooleanFunction N) (hf : ∀ i : Fin n, f i ∈ s)
    (hn : n < 2 ^ w) (hr : r < 2 ^ w) :
    Synthesis interpretation s {fun x => decide (weight (fun i => f i x) = r)}
      (n * (12 * w + 2) + 3 * w + 1) := by
  have hwt := synthesis_weight_word (w := w) f hf
  have heq := Synthesis.word_eq_const
    (s := s ∪ wordWires fun x => BitVec.ofNat w (weight fun i => f i x))
    (fun x => BitVec.ofNat w (weight fun i => f i x))
    (fun i => Or.inr ⟨i, rfl⟩) (BitVec.ofNat w r)
  have hcomb := hwt.trans heq
  refine (Synthesis.congr_iff hcomb fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl (by linarith)
  have hle : weight (fun i => f i x) ≤ n := by
    simpa [Fintype.card_fin] using weight_le (fun i => f i x)
  simp only [decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_le_of_lt hle hn), Nat.mod_eq_of_lt hr]

/-- Indicator that `χ_{A, B}(x) = 1`. -/
def chiPairPos {n d : ℕ} (A B : Fin d ↪ Fin n) (x : BitString n) : Bool :=
  decide (∀ i : Fin d, x (A i) ≠ x (B i)) && !(∑ i : Fin d, (!x (A i) && x (B i)))

/-- Indicator that `χ_{A, B}(x) = -1`. -/
def chiPairNeg {n d : ℕ} (A B : Fin d ↪ Fin n) (x : BitString n) : Bool :=
  decide (∀ i : Fin d, x (A i) ≠ x (B i)) && (∑ i : Fin d, (!x (A i) && x (B i)))

/-- Exact decomposition `χ_{A, B}(x) = (chiPairPos A B x).toNat - (chiPairNeg A B x).toNat`. -/
theorem chiPair_eq_pos_sub_neg {n d : ℕ} (A B : Fin d ↪ Fin n) (x : BitString n) :
    chiPair A B x =
      ((chiPairPos A B x).toNat : ℝ) - ((chiPairNeg A B x).toNat : ℝ) := by
  rw [chiPair_eq_prod]
  by_cases hall : ∀ i : Fin d, x (A i) ≠ x (B i)
  · have hfactor : ∀ i : Fin d,
        bitVal ℝ (x (A i)) - bitVal ℝ (x (B i)) =
          (-1 : ℝ) ^ ((!x (A i) && x (B i)).toNat) := by
      intro i
      have hne := hall i
      cases h1 : x (A i) <;> cases h2 : x (B i) <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_pow_eq_pow_sum]
    have hpar : ∀ (S : Finset (Fin d)) (g : Fin d → Bool),
        (-1 : ℝ) ^ (∑ i ∈ S, (g i).toNat) = if ∑ i ∈ S, g i then (-1 : ℝ) else 1 := by
      intro S g
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, pow_zero]
        rfl
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_add, ih]
        change (-1 : ℝ) ^ (g a).toNat * (if ∑ i ∈ S, g i then (-1 : ℝ) else 1) =
          if g a ^^ ∑ i ∈ S, g i then (-1 : ℝ) else 1
        cases g a <;> cases ∑ i ∈ S, g i <;> norm_num
    rw [hpar]
    unfold chiPairPos chiPairNeg
    rw [decide_eq_true hall, Bool.true_and, Bool.true_and]
    cases ∑ i : Fin d, (!x (A i) && x (B i)) <;> norm_num
  · have hall' := hall
    push Not at hall'
    obtain ⟨i₀, hi₀⟩ := hall'
    have hprod0 : ∏ i : Fin d, (bitVal ℝ (x (A i)) - bitVal ℝ (x (B i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, sub_self])
    rw [hprod0]
    unfold chiPairPos chiPairNeg
    rw [decide_eq_false hall]
    simp

/-- Synthesizing both `chiPairPos A B (x z)` and `chiPairNeg A B (x z)` costs `11 * d + 5` gates. -/
theorem synthesis_chiPairFlags {N n d : ℕ} {s : Set (BooleanFunction N)}
    (x : BitString N → BitString n) (hx : ∀ i : Fin n, (fun z => x z i) ∈ s)
    (A B : Fin d ↪ Fin n) :
    Synthesis interpretation s
      ({fun z => chiPairPos A B (x z), fun z => chiPairNeg A B (x z)}) (11 * d + 5) := by
  have hall : Synthesis interpretation s
      {fun z => decide (∀ i : Fin d, x z (A i) ≠ x z (B i))} (5 * d + 1) := by
    have h := Synthesis.forall_mem (s := s) (Finset.univ : Finset (Fin d))
      (fun i z => x z (A i) ^^ x z (B i)) (fun _ => 4)
      (fun i _ => (Synthesis.of_mem (hx (A i))).xor (Synthesis.of_mem (hx (B i))))
    refine (Synthesis.congr_iff h fun z => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · simp only [Finset.mem_univ, forall_true_left, decide_eq_true_eq]
      refine forall_congr' fun i => ?_
      cases x z (A i) <;> cases x z (B i) <;> simp
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
  have hpar : Synthesis interpretation s
      {fun z => ∑ i : Fin d, (!x z (A i) && x z (B i))} (6 * d + 1) := by
    have h := Synthesis.sum (s := s) (Finset.univ : Finset (Fin d))
      (fun i z => !x z (A i) && x z (B i)) (fun _ => 2)
      (fun i _ => (Synthesis.of_mem (hx (A i))).not.and (Synthesis.of_mem (hx (B i))))
    refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hboth := hall.union hpar
  let s' := s ∪ ({fun z => decide (∀ i : Fin d, x z (A i) ≠ x z (B i))} ∪
    {fun z => ∑ i : Fin d, (!x z (A i) && x z (B i))})
  have hpos : Synthesis interpretation s' {fun z => chiPairPos A B (x z)} 2 :=
    (Synthesis.of_mem (Or.inr (Or.inl rfl))).and (Synthesis.of_mem (Or.inr (Or.inr rfl))).not
  have hneg : Synthesis interpretation s' {fun z => chiPairNeg A B (x z)} 1 :=
    (Synthesis.of_mem (Or.inr (Or.inl rfl))).and (Synthesis.of_mem (Or.inr (Or.inr rfl)))
  have hfin := hboth.trans (hpos.union hneg)
  refine hfin.mono Set.Subset.rfl ?_ (by omega)
  rintro g (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

end Papers.arxiv_2203_12246
