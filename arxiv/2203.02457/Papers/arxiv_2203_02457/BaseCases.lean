module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Thotsaporn Aek Thanatipanonda,
   "The Arithmetic-Periodicity of \textsc{cut} for $\mathcal{C}=\{1,2c\}$", arXiv:2203.02457v1,
   https://arxiv.org/abs/2203.02457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02457.Defs

import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Bitwise

/-!
# Base Cases $c = 2, 3$, `{1, 6}` Nim-Set Identities, and Family D

This module formalizes the unconditional arithmetic-periodicity proofs for the base cut-sets
$\{1, 4\}$ ($c = 2$) and $\{1, 6\}$ ($c = 3$), the $\{1, 6\}$ nim-set identities needed in
the general correspondence proof, and the initial $36$ terms of Family D ($\mathcal{C} = \{1, 2\}$)
under standard Lean axioms.

## Main declarations

- **Unconditional base cases $c = 2$ and $c = 3$**:
  `cutGrundy_one_four_eq_targetNimSeq`, `cutGrundy_one_six_eq_targetNimSeq`,
  `mem_nimSet_one_six_seven_of_lt_eight_mul`.
- **`{1, 6}` identities for the general correspondence**:
  `optionNimVal_one_six_witness_27`, `mem_one_nimSet_27_7`,
  `nimSet_one_six_two_six_mul_add_five_eq`, `nimSet_one_six_union_six_mul_add_five_eq`.
- **Family D initial values**:
  `familyDInitialList`, `length_familyDInitialList`, `cutGrundy_one_two_first_36`.

## Source correspondence

- `main.tex` (`arXiv:2203.02457v1`):
  - Section 2, Theorem 3 for base cases $c = 2, 3$:
    `cutGrundy_one_four_eq_targetNimSeq`, `cutGrundy_one_six_eq_targetNimSeq`.
  - Section 5, proof of Theorem 15 (Claim `(b)` and witness $O_{27} = (13, 3, 3, 2, 2, 2, 2)$):
    `optionNimVal_one_six_witness_27`, `mem_one_nimSet_27_7`,
    `nimSet_one_six_two_six_mul_add_five_eq`, `nimSet_one_six_union_six_mul_add_five_eq`.
  - Section 7, Family D ($\mathcal{C} = \{1, 2\}$):
    `familyDInitialList`, `cutGrundy_one_two_first_36`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_02457

/-! ### 1. Computable Bitmask DP for Bounded Partition Nim-Sets -/

private def xorShiftAux (bound mask v : ℕ) : ℕ :=
  match bound with
  | 0 => 0
  | u + 1 =>
    let rest := xorShiftAux u mask v
    if mask.testBit u then rest ||| (1 <<< (u ^^^ v)) else rest

private def xorShift (bound mask v : ℕ) : ℕ :=
  if mask = 0 then 0 else xorShiftAux bound mask v

private def xorShift8 (mask v : ℕ) : ℕ :=
  if mask = 0 then 0
  else
    let m0 := if v &&& 1 = 1 then ((mask &&& 85) <<< 1) ||| ((mask &&& 170) >>> 1) else mask
    let m1 := if v &&& 2 = 2 then ((m0 &&& 51) <<< 2) ||| ((m0 &&& 204) >>> 2) else m0
    if v &&& 4 = 4 then ((m1 &&& 15) <<< 4) ||| ((m1 &&& 240) >>> 4) else m1

private def stepEntry (shift : ℕ → ℕ → ℕ) (vals revPrefix : List ℕ) : ℕ :=
  (List.zipWith shift revPrefix vals).foldr (· ||| ·) 0

private def stepMasksAux (shift : ℕ → ℕ → ℕ) (vals revPrefix : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => stepEntry shift vals revPrefix :: stepMasksAux shift vals (x :: revPrefix) xs

private def stepMasks (shift : ℕ → ℕ → ℕ) (vals prev : List ℕ) : List ℕ :=
  stepMasksAux shift vals [] prev

private def partXorMasks (shift : ℕ → ℕ → ℕ) (vals : List ℕ) (maxSum : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate maxSum 0
  | k + 1 => stepMasks shift vals (partXorMasks shift vals maxSum k)

private def checkInitialValues (shift : ℕ → ℕ → ℕ) (vals : List ℕ) (N p : ℕ) : Bool :=
  let m2 := partXorMasks shift vals N 2
  let mp := partXorMasks shift vals N p
  (List.range N).all fun i ↦
    let v := vals.getD i 0
    let mask := m2.getD (i + 1) 0 ||| mp.getD (i + 1) 0
    !(mask.testBit v) && (List.range v).all fun b ↦ mask.testBit b

private def checkFirstPeriod (c p : ℕ) : Bool :=
  checkInitialValues xorShift8 (firstPeriodList c) (12 * c) p

private def checkBoundedWitness (c p : ℕ) : Bool :=
  let P := 12 * c
  let vals := firstPeriodList c
  let mp := partXorMasks xorShift8 vals (3 * P) p
  (List.range (2 * P)).all fun j ↦
    let mask := mp.getD (P + 1 + j) 0
    (List.range 8).all fun u ↦ mask.testBit u

private lemma checkFirstPeriod_two : checkFirstPeriod 2 5 = true := by decide
private lemma checkBoundedWitness_two : checkBoundedWitness 2 5 = true := by decide
private lemma checkFirstPeriod_three : checkFirstPeriod 3 7 = true := by decide
private lemma checkBoundedWitness_three : checkBoundedWitness 3 7 = true := by decide

private lemma testBit_one_shiftLeft (a w : ℕ) : (1 <<< a).testBit w = decide (a = w) := by
  rw [Nat.testBit_shiftLeft]
  by_cases haw : a ≤ w
  · simp only [haw, decide_true, Bool.true_and]
    rcases Nat.eq_or_lt_of_le haw with rfl | hlt
    · simp
    · have hpos : 0 < w - a := by omega
      have h0 : (1 : ℕ).testBit (w - a) = false := by
        obtain ⟨k, hk⟩ : ∃ k, w - a = k + 1 := ⟨w - a - 1, by omega⟩
        rw [hk, Nat.testBit_succ]; simp
      rw [h0]; simp [Nat.ne_of_lt hlt]
  · simp only [haw, decide_false, Bool.false_and]
    symm; exact decide_eq_false (fun heq ↦ haw (heq ▸ le_rfl))

private lemma testBit_xorShiftAux (bound mask v w : ℕ) :
    (xorShiftAux bound mask v).testBit w = true ↔
      ∃ u < bound, mask.testBit u = true ∧ u ^^^ v = w := by
  induction bound with
  | zero => simp [xorShiftAux]
  | succ bound ih =>
    simp only [xorShiftAux]
    by_cases hbit : mask.testBit bound = true
    · simp only [hbit, ↓reduceIte, Nat.testBit_lor, Bool.or_eq_true, ih,
        testBit_one_shiftLeft, decide_eq_true_eq]
      constructor
      · rintro (⟨u, hu, hmu, heq⟩ | heq)
        · exact ⟨u, by omega, hmu, heq⟩
        · exact ⟨bound, Nat.lt_succ_self _, hbit, heq⟩
      · rintro ⟨u, hu, hmu, heq⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
        · exact .inl ⟨u, hlt, hmu, heq⟩
        · exact .inr heq
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨u, hu, hmu, heq⟩; exact ⟨u, by omega, hmu, heq⟩
      · rintro ⟨u, hu, hmu, heq⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
        · exact ⟨u, hlt, hmu, heq⟩
        · exact (hbit hmu).elim

private lemma testBit_xorShift_iff (B mask v w : ℕ) :
    (xorShift (2 ^ B) mask v).testBit w = true ↔
      ∃ u < 2 ^ B, mask.testBit u = true ∧ u ^^^ v = w := by
  unfold xorShift
  split_ifs with hm
  · subst hm; simp
  · exact testBit_xorShiftAux (2 ^ B) mask v w

private lemma testBit_step0 {m w : ℕ} (hw : w < 8) :
    (((m &&& 85) <<< 1) ||| ((m &&& 170) >>> 1)).testBit w = m.testBit (w ^^^ 1) := by
  have h85 : ∀ j < 8, Nat.testBit 85 j = decide (j % 2 = 0) := by decide
  have h170 : ∀ j < 9, Nat.testBit 170 j = decide (j % 2 = 1) := by decide
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h85, h170]

private lemma testBit_step1 {m w : ℕ} (hw : w < 8) :
    (((m &&& 51) <<< 2) ||| ((m &&& 204) >>> 2)).testBit w = m.testBit (w ^^^ 2) := by
  have h51 : ∀ j < 8, Nat.testBit 51 j = decide (j % 4 < 2) := by decide
  have h204 : ∀ j < 10, Nat.testBit 204 j = decide (2 ≤ j % 4) := by decide
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h51, h204]

private lemma testBit_step2 {m w : ℕ} (hw : w < 8) :
    (((m &&& 15) <<< 4) ||| ((m &&& 240) >>> 4)).testBit w = m.testBit (w ^^^ 4) := by
  have h15 : ∀ j < 8, Nat.testBit 15 j = decide (j < 4) := by decide
  have h240 : ∀ j < 12, Nat.testBit 240 j = decide (4 ≤ j ∧ j < 8) := by decide
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h15, h240]

private lemma testBit_xorShift8 {mask v w : ℕ} (hv : v < 8) (hw : w < 8) :
    (xorShift8 mask v).testBit w = mask.testBit (w ^^^ v) := by
  by_cases hm : mask = 0
  · subst hm; simp [xorShift8]
  · have hw2 : w ^^^ 2 < 8 := Nat.xor_lt_two_pow (n := 3) hw (by decide)
    have hw4 : w ^^^ 4 < 8 := Nat.xor_lt_two_pow (n := 3) hw (by decide)
    have hw6 : (w ^^^ 4) ^^^ 2 < 8 := Nat.xor_lt_two_pow (n := 3) hw4 (by decide)
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [xorShift8, hm, ↓reduceIte]
      change mask.testBit w = mask.testBit (w ^^^ 0)
      rw [Nat.xor_zero]
    · simp only [xorShift8, hm, ↓reduceIte]; exact testBit_step0 hw
    · simp only [xorShift8, hm, ↓reduceIte]; exact testBit_step1 hw
    · simp only [xorShift8, hm, ↓reduceIte]
      exact (testBit_step1 hw).trans ((testBit_step0 hw2).trans (by rw [Nat.xor_assoc]; rfl))
    · simp only [xorShift8, hm, ↓reduceIte]; exact testBit_step2 hw
    · simp only [xorShift8, hm, ↓reduceIte]
      exact (testBit_step2 hw).trans ((testBit_step0 hw4).trans (by rw [Nat.xor_assoc]; rfl))
    · simp only [xorShift8, hm, ↓reduceIte]
      exact (testBit_step2 hw).trans ((testBit_step1 hw4).trans (by rw [Nat.xor_assoc]; rfl))
    · simp only [xorShift8, hm, ↓reduceIte]
      exact (testBit_step2 hw).trans ((testBit_step1 hw4).trans
        ((testBit_step0 hw6).trans (by rw [Nat.xor_assoc, Nat.xor_assoc]; rfl)))

private lemma testBit_xorShift8_iff (mask v w : ℕ) (hv : v < 2 ^ 3) (hw : w < 2 ^ 3) :
    (xorShift8 mask v).testBit w = true ↔
      ∃ u < 2 ^ 3, mask.testBit u = true ∧ u ^^^ v = w := by
  rw [testBit_xorShift8 hv hw]
  constructor
  · intro h
    refine ⟨w ^^^ v, Nat.xor_lt_two_pow (n := 3) hw hv, h, ?_⟩
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rintro ⟨u, _, hmu, rfl⟩
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact hmu

private lemma foldr_xor_map_lt_two_pow_local {f : ℕ → ℕ} {B : ℕ} :
    ∀ {O : List ℕ}, (∀ h ∈ O, f h < 2 ^ B) → (O.map f).foldr (· ^^^ ·) 0 < 2 ^ B
  | [], _ => Nat.two_pow_pos B
  | a :: _, h =>
    Nat.xor_lt_two_pow (h a List.mem_cons_self)
      (foldr_xor_map_lt_two_pow_local (fun x hx ↦ h x (List.mem_cons_of_mem a hx)))

private lemma length_stepMasksAux (shift : ℕ → ℕ → ℕ) (vals : List ℕ) :
    ∀ revPrefix xs, (stepMasksAux shift vals revPrefix xs).length = xs.length
  | _, [] => rfl
  | revPrefix, x :: xs => by
    simp [stepMasksAux, length_stepMasksAux shift vals (x :: revPrefix) xs]

private lemma length_partXorMasks (shift : ℕ → ℕ → ℕ) (vals : List ℕ) (maxSum : ℕ) :
    ∀ k, (partXorMasks shift vals maxSum k).length = maxSum + 1
  | 0 => by simp [partXorMasks]
  | k + 1 => by
    simpa [partXorMasks, stepMasks, length_stepMasksAux] using
      length_partXorMasks shift vals maxSum k

private lemma getD_stepMasksAux (shift : ℕ → ℕ → ℕ) (vals : List ℕ) :
    ∀ revPrefix xs i, i < xs.length →
      (stepMasksAux shift vals revPrefix xs).getD i 0 =
        stepEntry shift vals ((xs.take i).reverse ++ revPrefix)
  | _, [], _, hi => by simp at hi
  | revPrefix, x :: xs, 0, _ => by simp [stepMasksAux]
  | revPrefix, x :: xs, i + 1, hi => by
    simp only [stepMasksAux, List.getD_cons_succ, List.take_succ_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact getD_stepMasksAux shift vals (x :: revPrefix) xs i
      (by simp only [List.length_cons] at hi; omega)

private lemma testBit_foldr_lor (w : ℕ) :
    ∀ L : List ℕ, (L.foldr (· ||| ·) 0).testBit w = true ↔ ∃ x ∈ L, x.testBit w = true
  | [] => by simp
  | a :: L => by
    simp only [List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true, testBit_foldr_lor w L,
      List.mem_cons]
    constructor
    · rintro (ha | ⟨x, hx, hx'⟩)
      · exact ⟨a, .inl rfl, ha⟩
      · exact ⟨x, .inr hx, hx'⟩
    · rintro ⟨x, rfl | hx, hx'⟩
      · exact .inl hx'
      · exact .inr ⟨x, hx, hx'⟩

private lemma mem_zipWith_iff {f : ℕ → ℕ → ℕ} {x : ℕ} :
    ∀ A B : List ℕ,
      x ∈ List.zipWith f A B ↔ ∃ j, j < A.length ∧ j < B.length ∧ f (A.getD j 0) (B.getD j 0) = x
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: A, b :: B => by
    simp only [List.zipWith_cons_cons, List.mem_cons, mem_zipWith_iff A B, List.length_cons]
    constructor
    · rintro (rfl | ⟨j, hjA, hjB, heq⟩)
      · exact ⟨0, by omega, by omega, rfl⟩
      · exact ⟨j + 1, by omega, by omega, heq⟩
    · rintro ⟨_ | j, hjA, hjB, heq⟩
      · exact .inl heq.symm
      · exact .inr ⟨j, by omega, by omega, heq⟩

private lemma getD_reverse_take {L : List ℕ} {s j : ℕ} (hs : s ≤ L.length) (hj : j < s) :
    ((L.take s).reverse).getD j 0 = L.getD (s - 1 - j) 0 := by
  have hlen : (L.take s).length = s := List.length_take_of_le hs
  have hj1 : j < (L.take s).reverse.length := by simpa [List.length_reverse, hlen] using hj
  have hj2 : s - 1 - j < (L.take s).length := by omega
  have hj3 : s - 1 - j < L.length := by omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj3, List.getElem_reverse]
  simp only [hlen, List.getElem_take]

private lemma testBit_stepMasks_iff (shift : ℕ → ℕ → ℕ) (vals prev : List ℕ) {s w : ℕ}
    (hs : s < prev.length) :
    ((stepMasks shift vals prev).getD s 0).testBit w = true ↔
      ∃ h, 1 ≤ h ∧ h ≤ min s vals.length ∧
        (shift (prev.getD (s - h) 0) (vals.getD (h - 1) 0)).testBit w = true := by
  rw [stepMasks, getD_stepMasksAux shift vals [] prev s hs, List.append_nil, stepEntry,
    testBit_foldr_lor]
  simp only [mem_zipWith_iff, List.length_reverse, List.length_take_of_le (le_of_lt hs)]
  constructor
  · rintro ⟨x, ⟨j, hjs, hjv, rfl⟩, hx⟩
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [getD_reverse_take (le_of_lt hs) hjs] at hx
    simpa [show j + 1 - 1 = j by omega, show s - (j + 1) = s - 1 - j by omega] using hx
  · rintro ⟨h, hh1, hhm, hh⟩
    refine ⟨shift (prev.getD (s - h) 0) (vals.getD (h - 1) 0),
      ⟨h - 1, by omega, by omega, ?_⟩, hh⟩
    rw [getD_reverse_take (le_of_lt hs) (by omega),
      show s - 1 - (h - 1) = s - h by omega]

private lemma getD_lt_of_forall_mem {vals : List ℕ} {B idx : ℕ}
    (hvals : ∀ x ∈ vals, x < 2 ^ B) (hidx : idx < vals.length) :
    vals.getD idx 0 < 2 ^ B := by
  refine hvals _ ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  exact List.getElem_mem hidx

private lemma testBit_partXorMasks_iff
    {shift : ℕ → ℕ → ℕ} {B : ℕ}
    (hshift : ∀ mask v w, v < 2 ^ B → w < 2 ^ B →
      ((shift mask v).testBit w = true ↔ ∃ u < 2 ^ B, mask.testBit u = true ∧ u ^^^ v = w))
    {vals : List ℕ} (hvals : ∀ x ∈ vals, x < 2 ^ B)
    {maxSum : ℕ} :
    ∀ k {s w : ℕ}, s ≤ maxSum → w < 2 ^ B →
      (((partXorMasks shift vals maxSum k).getD s 0).testBit w = true ↔
        ∃ O : List ℕ, IsPartitionOf O s k ∧ (∀ h ∈ O, 1 ≤ h ∧ h ≤ vals.length) ∧
          (O.map fun h ↦ vals.getD (h - 1) 0).foldr (· ^^^ ·) 0 = w)
  | 0, s, w, hs, hw => by
    simp only [partXorMasks]
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp only [List.getD_cons_zero]
      constructor
      · intro h1
        have hw0 : w = 0 := by
          by_contra hwne
          have h0 : (1 : ℕ).testBit w = false := by
            obtain ⟨k, hk⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
            rw [hk, Nat.testBit_succ]; simp
          rw [h0] at h1; cases h1
        subst hw0
        exact ⟨[], ⟨rfl, fun _ hx ↦ by simp at hx, rfl⟩, fun _ hx ↦ by simp at hx, rfl⟩
      · rintro ⟨O, hO, _, rfl⟩
        have hnil : O = [] := List.length_eq_zero_iff.mp hO.length_eq
        subst hnil; simp
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hzero : ((1 :: List.replicate maxSum 0).getD (s' + 1) 0) = 0 := by
        simp [List.getD_eq_getElem?_getD, show s' < maxSum by omega]
      rw [hzero]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro O hO
      have hlen := hO.length_eq; have hsum := hO.sum_eq
      rw [List.length_eq_zero_iff.mp hlen] at hsum; simp at hsum
  | k + 1, s, w, hs, hw => by
    have hlen : (partXorMasks shift vals maxSum k).length = maxSum + 1 :=
      length_partXorMasks shift vals maxSum k
    rw [partXorMasks, testBit_stepMasks_iff shift vals _ (by omega)]
    constructor
    · rintro ⟨h, hh1, hhm, hsh⟩
      have hhval : vals.getD (h - 1) 0 < 2 ^ B := getD_lt_of_forall_mem hvals (by omega)
      obtain ⟨u, hu, hprev, heq⟩ := (hshift _ _ _ hhval hw).mp hsh
      obtain ⟨O', hO', hO'b, hO'fold⟩ :=
        (testBit_partXorMasks_iff hshift hvals (maxSum := maxSum) k (s := s - h) (w := u)
          (by omega) hu).mp hprev
      refine ⟨h :: O', ?_, ?_, ?_⟩
      · simpa [show h + (s - h) = s by omega] using isPartitionOf_cons hh1 hO'
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hh1, by omega⟩
        · exact hO'b x hx'
      · simp only [List.map_cons, List.foldr_cons, hO'fold]
        rw [Nat.xor_comm, heq]
    · rintro ⟨_ | ⟨h, O'⟩, hO, hOb, hfold⟩
      · have hlen0 := hO.length_eq; simp at hlen0
      · have hh : 1 ≤ h ∧ h ≤ vals.length := hOb h List.mem_cons_self
        have hsum : h + O'.sum = s := by simpa using hO.sum_eq
        have hO'part : IsPartitionOf O' (s - h) k := by
          refine ⟨by have := hO.length_eq; simp only [List.length_cons] at this; omega,
            fun x hx ↦ hO.one_le (List.mem_cons_of_mem h hx), by omega⟩
        have hO'b : ∀ x ∈ O', 1 ≤ x ∧ x ≤ vals.length :=
          fun x hx ↦ hOb x (List.mem_cons_of_mem h hx)
        have hvals_lt : ∀ x ∈ O', vals.getD (x - 1) 0 < 2 ^ B :=
          fun x hx ↦ getD_lt_of_forall_mem hvals (by have := hO'b x hx; omega)
        let u := (O'.map fun x ↦ vals.getD (x - 1) 0).foldr (· ^^^ ·) 0
        have hu : u < 2 ^ B := foldr_xor_map_lt_two_pow_local hvals_lt
        have hprev :=
          (testBit_partXorMasks_iff hshift hvals (maxSum := maxSum) k (s := s - h) (w := u)
            (by omega) hu).mpr ⟨O', hO'part, hO'b, rfl⟩
        have hval_h : vals.getD (h - 1) 0 < 2 ^ B := getD_lt_of_forall_mem hvals (by omega)
        refine ⟨h, hh.1, by omega, (hshift _ _ _ hval_h hw).mpr ⟨u, hu, hprev, ?_⟩⟩
        simp only [List.map_cons, List.foldr_cons] at hfold
        rwa [Nat.xor_comm]

private lemma cutGrundy_pair_eq_getD_of_checkInitialValues
    {shift : ℕ → ℕ → ℕ} {B d N : ℕ} {vals : List ℕ} (hd : 1 ≤ d)
    (hshift : ∀ mask v w, v < 2 ^ B → w < 2 ^ B →
      ((shift mask v).testBit w = true ↔ ∃ u < 2 ^ B, mask.testBit u = true ∧ u ^^^ v = w))
    (hlen : vals.length = N) (hvals : ∀ x ∈ vals, x < 2 ^ B)
    (hcheck : checkInitialValues shift vals N (d + 1) = true) :
    ∀ {n : ℕ}, 1 ≤ n → n ≤ N → cutGrundy {1, d} n = vals.getD (n - 1) 0 := by
  intro n hn1 hn2
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hi_mem : n - 1 ∈ List.range N := List.mem_range.mpr (by omega)
    have hall := (List.all_eq_true.mp hcheck) (n - 1) hi_mem
    simp only [show n - 1 + 1 = n by omega, Bool.and_eq_true, Bool.not_eq_true',
      Nat.testBit_lor, Bool.or_eq_false_iff, List.all_eq_true, List.mem_range] at hall
    obtain ⟨⟨hnot2, hnotp⟩, hlow⟩ := hall
    let v := vals.getD (n - 1) 0
    have hv_lt : v < 2 ^ B := getD_lt_of_forall_mem hvals (by omega)
    refine cutGrundy_eq_iff.mpr ⟨fun O hopt ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨k, hkC, hk1, hO⟩ := mem_cutOptions_iff.mp hopt
      have hOb : ∀ h ∈ O, 1 ≤ h ∧ h ≤ vals.length := fun h hh ↦
        ⟨hO.one_le hh, by have := hO.lt_of_mem (by omega) hh; omega⟩
      have hval : optionNimVal {1, d} O =
          (O.map fun h ↦ vals.getD (h - 1) 0).foldr (· ^^^ ·) 0 :=
        optionNimVal_congr_on fun h hh ↦ by
          have hlt := hO.lt_of_mem (by omega) hh
          exact ih h hlt (hO.one_le hh) (by omega)
      intro heq
      rw [hval] at heq
      have hbit := (testBit_partXorMasks_iff hshift hvals (k + 1) hn2 hv_lt).mpr ⟨O, hO, hOb, heq⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hkC
      rcases hkC with rfl | rfl
      · rw [hbit] at hnot2; cases hnot2
      · rw [hbit] at hnotp; cases hnotp
    · have hb_lt : b < 2 ^ B := lt_trans hb hv_lt
      have hor : (((partXorMasks shift vals N 2).getD n 0).testBit b = true) ∨
          (((partXorMasks shift vals N (d + 1)).getD n 0).testBit b = true) := by
        simpa only [Nat.testBit_lor, Bool.or_eq_true] using hlow b hb
      rcases hor with hbit2 | hbitp
      · obtain ⟨O, hO, _, hfold⟩ := (testBit_partXorMasks_iff hshift hvals 2 hn2 hb_lt).mp hbit2
        refine ⟨O, ⟨1, by simp, le_rfl, hO⟩, ?_⟩
        rw [optionNimVal_congr_on fun h hh ↦ ih h (hO.lt_of_mem (by decide) hh)
          (hO.one_le hh) (by have := hO.lt_of_mem (by decide) hh; omega)]
        exact hfold
      · obtain ⟨O, hO, _, hfold⟩ :=
          (testBit_partXorMasks_iff hshift hvals (d + 1) hn2 hb_lt).mp hbitp
        refine ⟨O, ⟨d, by simp, hd, hO⟩, ?_⟩
        rw [optionNimVal_congr_on fun h hh ↦ ih h (hO.lt_of_mem (by omega) hh)
          (hO.one_le hh) (by have := hO.lt_of_mem (by omega) hh; omega)]
        exact hfold

/-! ### 2. Unconditional Base Cases $c = 2$ and $c = 3$ -/

private lemma xor_le_add_nat : ∀ a b : ℕ, a ^^^ b ≤ a + b := by
  intro a b
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have ih' := ih (a / 2) (Nat.div_lt_self ha (by decide)) (b / 2)
      have ha2 := Nat.div_add_mod a 2
      have hb2 := Nat.div_add_mod b 2
      have hmod_xor : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
        have h0 : (a ^^^ b).testBit 0 = (a.testBit 0 != b.testBit 0) := Nat.testBit_xor a b 0
        simp only [Nat.testBit_zero] at h0
        have ha1 := Nat.mod_lt a (by decide : 0 < 2)
        have hb1 := Nat.mod_lt b (by decide : 0 < 2)
        have hab1 := Nat.mod_lt (a ^^^ b) (by decide : 0 < 2)
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha0 <;>
          rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb0 | hb0 <;>
          rcases (by omega : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1) with hab0 | hab0 <;>
          simp_all
      have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) :=
        Nat.eq_of_testBit_eq fun i ↦ by
          simp only [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.testBit_xor]
      have hdiv_add := Nat.div_add_mod (a ^^^ b) 2
      have h1 : a % 2 < 2 := Nat.mod_lt a (by decide)
      have h2 : b % 2 < 2 := Nat.mod_lt b (by decide)
      have h3 : (a % 2) ^^^ (b % 2) ≤ a % 2 + b % 2 := by
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha0 <;>
          rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb0 | hb0 <;>
          simp [ha0, hb0]
      omega

private lemma foldr_xor_le_sum : ∀ L : List ℕ, L.foldr (· ^^^ ·) 0 ≤ L.sum
  | [] => le_rfl
  | a :: L =>
    le_trans (xor_le_add_nat a (L.foldr (· ^^^ ·) 0))
      (Nat.add_le_add_left (foldr_xor_le_sum L) a)

private lemma foldr_xor_replicate_zero : ∀ k : ℕ, (List.replicate k 0).foldr (· ^^^ ·) 0 = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, foldr_xor_replicate_zero k]

private lemma mem_bounds_of_isPartitionOf {S : List ℕ} {s p P : ℕ}
    (hS : IsPartitionOf S s p) (hs : s ≤ P) : ∀ x ∈ S, 1 ≤ x ∧ x ≤ P :=
  fun _ hx ↦ ⟨hS.one_le hx, le_trans (List.le_sum_of_mem hx) (hS.sum_eq ▸ hs)⟩

private lemma isPartitionOf_zipWith_mul_add (P : ℕ) :
    ∀ {Q S : List ℕ} {m p : ℕ}, Q.length = S.length → IsPartitionOf S m p →
      IsPartitionOf (List.zipWith (fun q s ↦ q * P + s) Q S) (Q.sum * P + m) p
  | [], [], m, p, _, hS => by
    have hm : m = 0 := by simpa using hS.sum_eq.symm
    have hp : p = 0 := by simpa using hS.length_eq.symm
    subst hm hp; simp [isPartitionOf_iff]
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | q :: Q, s :: S, m, p, hlen, hS => by
    rcases p with _ | p
    · have h0 := hS.length_eq; simp at h0
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hs1 : 1 ≤ s := hS.one_le List.mem_cons_self
      have hS' : IsPartitionOf S (m - s) p := by
        refine ⟨by have := hS.length_eq; simp only [List.length_cons] at this; omega,
          fun x hx ↦ hS.one_le (List.mem_cons_of_mem s hx),
          by have := hS.sum_eq; simp only [List.sum_cons] at this; omega⟩
      have hsm : s ≤ m := by have := hS.sum_eq; simp only [List.sum_cons] at this; omega
      have ih := isPartitionOf_zipWith_mul_add P hlen hS'
      have hcons := isPartitionOf_cons (a := q * P + s) (by omega) ih
      simpa only [List.zipWith_cons_cons, List.sum_cons,
        show q * P + s + (Q.sum * P + (m - s)) = (q + Q.sum) * P + m by
          rw [Nat.add_mul]; omega] using hcons

private lemma zipWith_div_mod_eq {P : ℕ} (hP : 0 < P) :
    ∀ {O : List ℕ}, (∀ h ∈ O, 1 ≤ h) →
      List.zipWith (fun q s ↦ q * P + s)
        (O.map fun h ↦ (h - 1) / P) (O.map fun h ↦ (h - 1) % P + 1) = O
  | [], _ => rfl
  | h :: O, hpos => by
    have hh1 : 1 ≤ h := hpos h List.mem_cons_self
    have hdm : ((h - 1) / P) * P + ((h - 1) % P + 1) = h := by
      have := Nat.div_add_mod (h - 1) P
      rw [Nat.mul_comm] at this; omega
    simp only [List.map_cons, List.zipWith_cons_cons, hdm]
    exact congrArg (h :: ·) (zipWith_div_mod_eq hP fun x hx ↦ hpos x (List.mem_cons_of_mem h hx))

private lemma sum_div_mul_add_sum_mod {P : ℕ} (hP : 0 < P) :
    ∀ {O : List ℕ}, (∀ h ∈ O, 1 ≤ h) →
      (O.map fun h ↦ (h - 1) / P).sum * P + (O.map fun h ↦ (h - 1) % P + 1).sum = O.sum
  | [], _ => by simp
  | h :: O, hpos => by
    have hh1 : 1 ≤ h := hpos h List.mem_cons_self
    have ih := sum_div_mul_add_sum_mod hP fun x hx ↦ hpos x (List.mem_cons_of_mem h hx)
    have hdm : ((h - 1) / P) * P + ((h - 1) % P + 1) = h := by
      have := Nat.div_add_mod (h - 1) P
      rw [Nat.mul_comm] at this; omega
    simp only [List.map_cons, List.sum_cons]
    calc ((h - 1) / P + (O.map fun x ↦ (x - 1) / P).sum) * P +
          ((h - 1) % P + 1 + (O.map fun x ↦ (x - 1) % P + 1).sum)
        = (((h - 1) / P) * P + ((h - 1) % P + 1)) +
          ((O.map fun x ↦ (x - 1) / P).sum * P + (O.map fun x ↦ (x - 1) % P + 1).sum) := by ring
      _ = h + O.sum := by rw [hdm, ih]

private lemma mem_map_mod_bounds {P : ℕ} (hP : 0 < P) (O : List ℕ) :
    ∀ s ∈ O.map (fun h ↦ (h - 1) % P + 1), 1 ≤ s ∧ s ≤ P := by
  simp only [List.mem_map]
  rintro _ ⟨h, _, rfl⟩
  have := Nat.mod_lt (h - 1) hP
  omega

private lemma foldr_xor_targetNimSeq_zipWith {c : ℕ} (hc : 1 ≤ c) :
    ∀ {Q S : List ℕ}, Q.length = S.length → (∀ s ∈ S, 1 ≤ s ∧ s ≤ 12 * c) →
      ((List.zipWith (fun q s ↦ q * (12 * c) + s) Q S).map (targetNimSeq c)).foldr (· ^^^ ·) 0 =
        8 * Q.foldr (· ^^^ ·) 0 + (S.map (targetNimSeq c)).foldr (· ^^^ ·) 0 ∧
      (S.map (targetNimSeq c)).foldr (· ^^^ ·) 0 < 8
  | [], [], _, _ => ⟨by simp, by simp⟩
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | q :: Q, s :: S, hlen, hS => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hs := hS s List.mem_cons_self
    obtain ⟨ih_eq, ih_lt⟩ := foldr_xor_targetNimSeq_zipWith hc hlen
      (fun x hx ↦ hS x (List.mem_cons_of_mem s hx))
    have hval : targetNimSeq c (q * (12 * c) + s) = q * 2 ^ 3 + targetNimSeq c s := by
      rw [targetNimSeq_mul_twelve_add hc hs.1 hs.2]; ring
    have hslt : targetNimSeq c s < 2 ^ 3 := targetNimSeq_lt_eight hc hs.1 hs.2
    simp only [List.zipWith_cons_cons, List.map_cons, List.foldr_cons, hval, ih_eq]
    have hxor := mul_two_pow_add_xor (k₁ := q) (k₂ := Q.foldr (· ^^^ ·) 0) (t := 3) hslt ih_lt
    refine ⟨?_, Nat.xor_lt_two_pow (n := 3) hslt ih_lt⟩
    rw [show 8 * Q.foldr (· ^^^ ·) 0 = Q.foldr (· ^^^ ·) 0 * 2 ^ 3 by ring, hxor]
    ring

private lemma exists_partition_targetNimSeq_xor_of_lt_eight_mul
    {c k r b : ℕ} (hc : 2 ≤ c)
    (hvals_lt : ∀ x ∈ firstPeriodList c, x < 2 ^ 3)
    (hfp_eq : ∀ s, 1 ≤ s → s ≤ 12 * c → targetNimSeq c s = (firstPeriodList c).getD (s - 1) 0)
    (hcheck2 : checkBoundedWitness c (2 * c + 1) = true)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 12 * c) (hb : b < 8 * k) :
    ∃ O : List ℕ, IsPartitionOf O (k * (12 * c) + r) (2 * c + 1) ∧
      (O.map (targetNimSeq c)).foldr (· ^^^ ·) 0 = b := by
  let P := 12 * c
  let p := 2 * c + 1
  let m := b / 8
  let u := b % 8
  have hbu : 8 * m + u = b := Nat.div_add_mod b 8
  have hu : u < 8 := Nat.mod_lt b (by decide)
  have hmk : m < k := by omega
  obtain ⟨t, e, he1, he2, hkte⟩ : ∃ t e, 1 ≤ e ∧ e ≤ 2 ∧ m + 2 * t + e = k := by
    by_cases hpar : (k - 1 - m) % 2 = 0
    · exact ⟨(k - 1 - m) / 2, 1, le_rfl, by decide, by omega⟩
    · exact ⟨(k - 2 - m) / 2, 2, by decide, le_rfl, by omega⟩
  let S := e * P + r
  have hS_lo : P + 1 ≤ S := by dsimp [S, P]; nlinarith
  have hS_hi : S ≤ 3 * P := by dsimp [S, P]; nlinarith
  have hj_mem : S - (P + 1) ∈ List.range (2 * P) := List.mem_range.mpr (by omega)
  have hall := (List.all_eq_true.mp hcheck2) (S - (P + 1)) hj_mem
  simp only [List.all_eq_true, List.mem_range] at hall
  have hbit :
      ((partXorMasks xorShift8 (firstPeriodList c) (3 * P) p).getD S 0).testBit u = true := by
    have hidx : 12 * c + 1 + (S - (P + 1)) = S := by dsimp [P]; omega
    simpa only [P, p, hidx] using hall u hu
  obtain ⟨L, hL, hLb, hLxor⟩ :=
    (testBit_partXorMasks_iff testBit_xorShift8_iff hvals_lt p hS_hi hu).mp hbit
  have hlen_fp : (firstPeriodList c).length = P := length_firstPeriodList (by omega)
  have hLb' : ∀ s ∈ L, 1 ≤ s ∧ s ≤ P := fun s hs ↦ by
    obtain ⟨hs1, hs2⟩ := hLb s hs; exact ⟨hs1, hlen_fp ▸ hs2⟩
  have hLval : (L.map (targetNimSeq c)).foldr (· ^^^ ·) 0 = u := by
    rw [List.map_congr_left fun s hs ↦ hfp_eq s (hLb' s hs).1 (hLb' s hs).2]
    exact hLxor
  rcases L with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, L'⟩⟩⟩
  · have := hL.length_eq; dsimp [p] at this; omega
  · have := hL.length_eq; simp only [List.length_cons, List.length_nil] at this; dsimp [p] at this
    omega
  · have := hL.length_eq; simp only [List.length_cons, List.length_nil] at this; dsimp [p] at this
    omega
  · let Q : List ℕ := m :: t :: t :: List.replicate L'.length 0
    have hQlen : Q.length = (s₁ :: s₂ :: s₃ :: L').length := by simp [Q]
    have hQsum : Q.sum * P + S = k * P + r := by
      simp only [Q, List.sum_cons, List.sum_replicate, smul_eq_mul, Nat.mul_zero, Nat.add_zero]
      calc (m + (t + t)) * P + (e * P + r)
          = (m + 2 * t + e) * P + r := by ring
        _ = k * P + r := by rw [hkte]
    have hQxor : Q.foldr (· ^^^ ·) 0 = m := by
      simp only [Q, List.foldr_cons, foldr_xor_replicate_zero, Nat.xor_zero, Nat.xor_self]
    refine ⟨List.zipWith (fun q s ↦ q * P + s) Q (s₁ :: s₂ :: s₃ :: L'), ?_, ?_⟩
    · rw [← hQsum]; exact isPartitionOf_zipWith_mul_add P hQlen hL
    · rw [(foldr_xor_targetNimSeq_zipWith (by omega) hQlen hLb').1, hQxor, hLval, hbu]

private lemma cutGrundy_eq_targetNimSeq_of_checks {c : ℕ} (hc : 2 ≤ c)
    (hvals_lt : ∀ x ∈ firstPeriodList c, x < 2 ^ 3)
    (hfp_eq : ∀ s, 1 ≤ s → s ≤ 12 * c → targetNimSeq c s = (firstPeriodList c).getD (s - 1) 0)
    (hcheck1 : checkFirstPeriod c (2 * c + 1) = true)
    (hcheck2 : checkBoundedWitness c (2 * c + 1) = true) :
    ∀ {n : ℕ}, 1 ≤ n → cutGrundy {1, 2 * c} n = targetNimSeq c n := by
  let P := 12 * c
  have hP_pos : 0 < P := by dsimp [P]; omega
  have hfirst : ∀ {m : ℕ}, 1 ≤ m → m ≤ P → cutGrundy {1, 2 * c} m = targetNimSeq c m := by
    intro m hm1 hm2
    rw [cutGrundy_pair_eq_getD_of_checkInitialValues (d := 2 * c) (by omega)
      testBit_xorShift8_iff (length_firstPeriodList (by omega)) hvals_lt hcheck1 hm1 hm2,
      hfp_eq m hm1 hm2]
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnP : n ≤ P
    · exact hfirst hn hnP
    · let k := (n - 1) / P
      let r := (n - 1) % P + 1
      have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hP_pos).mpr (by omega)
      have hr1 : 1 ≤ r := by dsimp [r]; omega
      have hr2 : r ≤ P := by dsimp [r]; have := Nat.mod_lt (n - 1) hP_pos; omega
      have hn_eq : n = k * P + r := by
        have hdm := Nat.div_add_mod (n - 1) P
        dsimp [k, r]; rw [Nat.mul_comm] at hdm; omega
      have hr_lt_n : r < n := by rw [hn_eq]; nlinarith
      have htarget_n : targetNimSeq c n = 8 * k + targetNimSeq c r := by
        rw [hn_eq]; exact targetNimSeq_mul_twelve_add (by omega) hr1 hr2
      rw [htarget_n]
      refine cutGrundy_eq_iff.mpr ⟨fun O hopt ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨d, hdC, hd1, hO⟩ := mem_cutOptions_iff.mp hopt
        have hOval : optionNimVal {1, 2 * c} O = (O.map (targetNimSeq c)).foldr (· ^^^ ·) 0 :=
          optionNimVal_congr_on fun h hh ↦ ih h (hO.lt_of_mem (by omega) hh) (hO.one_le hh)
        rw [hOval]
        let Q := O.map fun h ↦ (h - 1) / P
        let S := O.map fun h ↦ (h - 1) % P + 1
        have hQS_len : Q.length = S.length := by simp [Q, S]
        have hS_bounds : ∀ s ∈ S, 1 ≤ s ∧ s ≤ P := mem_map_mod_bounds hP_pos O
        have hzip : List.zipWith (fun q s ↦ q * P + s) Q S = O := zipWith_div_mod_eq hP_pos hO.2.1
        obtain ⟨hdecomp, hu_lt⟩ := foldr_xor_targetNimSeq_zipWith (by omega) hQS_len hS_bounds
        rw [← hzip, hdecomp]
        have hsum_eq : Q.sum * P + S.sum = k * P + r := by
          rw [← hn_eq, ← hO.sum_eq]; exact sum_div_mul_add_sum_mod hP_pos hO.2.1
        have hS_part : IsPartitionOf S S.sum (d + 1) :=
          ⟨by simp [S, hO.length_eq], fun s hs ↦ (hS_bounds s hs).1, rfl⟩
        have hS_ge2 : 2 ≤ S.sum := by have := hS_part.le_sum; omega
        have hQsum_le : Q.sum ≤ k := by
          by_contra hgt
          have hk1_le : (k + 1) * P ≤ Q.sum * P := Nat.mul_le_mul_right P (by omega)
          rw [Nat.add_one_mul] at hk1_le; omega
        rcases Nat.lt_or_eq_of_le hQsum_le with hQlt | hQeq
        · have hxor_lt : Q.foldr (· ^^^ ·) 0 < k := lt_of_le_of_lt (foldr_xor_le_sum Q) hQlt
          omega
        · have hSr : S.sum = r := by rw [hQeq] at hsum_eq; omega
          rw [hSr] at hS_part
          have hS_opt : S ∈ cutOptions {1, 2 * c} r := ⟨d, hdC, hd1, hS_part⟩
          have hS_val : (S.map (targetNimSeq c)).foldr (· ^^^ ·) 0 = optionNimVal {1, 2 * c} S :=
            (optionNimVal_congr_on fun s hs ↦ ih s
              (lt_trans (hS_part.lt_of_mem (by omega) hs) hr_lt_n) (hS_part.one_le hs)).symm
          have hne_r : optionNimVal {1, 2 * c} S ≠ targetNimSeq c r :=
            (cutGrundy_eq_iff.mp (ih r hr_lt_n hr1)).1 S hS_opt
          rw [← hS_val] at hne_r
          have htr_lt : targetNimSeq c r < 8 := targetNimSeq_lt_eight (by omega) hr1 hr2
          intro heq
          have hmod := congrArg (· % 8) heq
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt, Nat.mul_add_mod,
            Nat.mod_eq_of_lt htr_lt] at hmod
          exact hne_r hmod
      · by_cases hb_low : b < 8 * k
        · obtain ⟨O, hO, hOxor⟩ := exists_partition_targetNimSeq_xor_of_lt_eight_mul hc hvals_lt
            hfp_eq hcheck2 hr1 hr2 hb_low
          rw [← hn_eq] at hO
          refine ⟨O, ⟨2 * c, by simp, by omega, hO⟩, ?_⟩
          rw [optionNimVal_congr_on fun h hh ↦ ih h (hO.lt_of_mem (by omega) hh) (hO.one_le hh)]
          exact hOxor
        · let u := b - 8 * k
          have hu_lt : u < targetNimSeq c r := by omega
          have hb_eq : 8 * k + u = b := by omega
          obtain ⟨S, hS_opt, hS_val⟩ :=
            (cutGrundy_eq_iff.mp (ih r hr_lt_n hr1)).2 u hu_lt
          obtain ⟨d, hdC, hd1, hS⟩ := mem_cutOptions_iff.mp hS_opt
          rcases S with _ | ⟨s₁, S'⟩
          · have h0 := hS.length_eq; simp at h0
          · let Q : List ℕ := k :: List.replicate S'.length 0
            have hQlen : Q.length = (s₁ :: S').length := by simp [Q]
            have hQsum : Q.sum = k := by simp [Q]
            have hQxor : Q.foldr (· ^^^ ·) 0 = k := by
              simp [Q, foldr_xor_replicate_zero]
            let O := List.zipWith (fun q s ↦ q * P + s) Q (s₁ :: S')
            have hO : IsPartitionOf O n (d + 1) := by
              rw [hn_eq, ← hQsum]
              exact isPartitionOf_zipWith_mul_add P hQlen hS
            refine ⟨O, ⟨d, hdC, hd1, hO⟩, ?_⟩
            rw [optionNimVal_congr_on fun h hh ↦ ih h (hO.lt_of_mem (by omega) hh) (hO.one_le hh),
              (foldr_xor_targetNimSeq_zipWith (by omega) hQlen
                (mem_bounds_of_isPartitionOf hS hr2)).1, hQxor]
            have hS_target : ((s₁ :: S').map (targetNimSeq c)).foldr (· ^^^ ·) 0 = u := by
              rw [← optionNimVal_congr_on (C₁ := {1, 2 * c}) fun s hs ↦
                ih s (lt_trans (hS.lt_of_mem (by omega) hs) hr_lt_n) (hS.one_le hs)]
              exact hS_val
            rw [hS_target, hb_eq]

private lemma firstPeriodList_two_lt : ∀ x ∈ firstPeriodList 2, x < 2 ^ 3 := by decide
private lemma firstPeriodList_three_lt : ∀ x ∈ firstPeriodList 3, x < 2 ^ 3 := by decide

private lemma targetNimSeq_two_eq_getD :
    ∀ s < 25, 1 ≤ s → targetNimSeq 2 s = (firstPeriodList 2).getD (s - 1) 0 := by decide

private lemma targetNimSeq_three_eq_getD :
    ∀ s < 37, 1 ≤ s → targetNimSeq 3 s = (firstPeriodList 3).getD (s - 1) 0 := by decide

/-- For every pile size `n ≥ 1`, the single-pile nim-sequence `cutGrundy {1, 4} n` equals the
arithmetic-periodic sequence `targetNimSeq 2 n` with period `24` and saltus `8`. -/
theorem cutGrundy_one_four_eq_targetNimSeq {n : ℕ} (hn : 1 ≤ n) :
    cutGrundy {1, 4} n = targetNimSeq 2 n :=
  cutGrundy_eq_targetNimSeq_of_checks (c := 2) le_rfl firstPeriodList_two_lt
    (fun s hs1 hs2 ↦ targetNimSeq_two_eq_getD s (by omega) hs1)
    checkFirstPeriod_two checkBoundedWitness_two hn

/-- For every pile size `n ≥ 1`, the single-pile nim-sequence `cutGrundy {1, 6} n` equals the
arithmetic-periodic sequence `targetNimSeq 3 n` with period `36` and saltus `8`. -/
theorem cutGrundy_one_six_eq_targetNimSeq {n : ℕ} (hn : 1 ≤ n) :
    cutGrundy {1, 6} n = targetNimSeq 3 n :=
  cutGrundy_eq_targetNimSeq_of_checks (c := 3) (by decide) firstPeriodList_three_lt
    (fun s hs1 hs2 ↦ targetNimSeq_three_eq_getD s (by omega) hs1)
    checkFirstPeriod_three checkBoundedWitness_three hn

/-- Every nonnegative integer `b < 8 * k` (`1 ≤ r ≤ 36`) is attained as the nim-value of a
`7`-part positive partition of `36 * k + r` under cut-set `{1, 6}`. -/
theorem mem_nimSet_one_six_seven_of_lt_eight_mul {k r b : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 36) (hb : b < 8 * k) :
    b ∈ nimSet (36 * k + r) 7 {1, 6} := by
  obtain ⟨O, hO, hOxor⟩ := exists_partition_targetNimSeq_xor_of_lt_eight_mul (c := 3) (by decide)
    firstPeriodList_three_lt (fun s hs1 hs2 ↦ targetNimSeq_three_eq_getD s (by omega) hs1)
    checkBoundedWitness_three hr1 hr2 hb
  rw [show k * (12 * 3) + r = 36 * k + r by ring] at hO
  refine ⟨O, hO, ?_⟩
  rw [optionNimVal_congr_on fun h hh ↦ cutGrundy_one_six_eq_targetNimSeq (hO.one_le hh)]
  exact hOxor

/-! ### 3. `{1, 6}` Nim-Set Identities for the General Correspondence -/

/-- The explicit `7`-part partition `[13, 3, 3, 2, 2, 2, 2]` of `27` has `{1, 6}` option nim-value
`1`. -/
theorem optionNimVal_one_six_witness_27 :
    IsPartitionOf [13, 3, 3, 2, 2, 2, 2] 27 7 ∧
      optionNimVal {1, 6} [13, 3, 3, 2, 2, 2, 2] = 1 := by
  refine ⟨⟨rfl, ?_, rfl⟩, ?_⟩
  · intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hpos : ∀ x ∈ ([13, 3, 3, 2, 2, 2, 2] : List ℕ), 1 ≤ x := by decide
    rw [optionNimVal_congr_on fun x hx ↦ cutGrundy_one_six_eq_targetNimSeq (hpos x hx)]
    decide

/-- The nim-value `1` belongs to `nimSet 27 7 {1, 6}`. -/
theorem mem_one_nimSet_27_7 : 1 ∈ nimSet 27 7 {1, 6} :=
  ⟨[13, 3, 3, 2, 2, 2, 2], optionNimVal_one_six_witness_27.1, optionNimVal_one_six_witness_27.2⟩

private lemma mem_nimSet_one_six_iff_testBit {n p v : ℕ} (hn : n ≤ 36) :
    v ∈ nimSet n p {1, 6} ↔
      v < 8 ∧ ((partXorMasks xorShift8 (firstPeriodList 3) 36 p).getD n 0).testBit v = true := by
  have hlen : (firstPeriodList 3).length = 36 := length_firstPeriodList (by decide)
  constructor
  · rintro ⟨O, hO, rfl⟩
    have hOb : ∀ h ∈ O, 1 ≤ h ∧ h ≤ 36 := mem_bounds_of_isPartitionOf hO hn
    have hOb_len : ∀ h ∈ O, 1 ≤ h ∧ h ≤ (firstPeriodList 3).length :=
      fun h hh ↦ ⟨(hOb h hh).1, hlen.symm ▸ (hOb h hh).2⟩
    have hval : optionNimVal {1, 6} O =
        (O.map fun h ↦ (firstPeriodList 3).getD (h - 1) 0).foldr (· ^^^ ·) 0 :=
      optionNimVal_congr_on fun h hh ↦ by
        obtain ⟨hh1, hh2⟩ := hOb h hh
        rw [cutGrundy_one_six_eq_targetNimSeq hh1]
        exact targetNimSeq_three_eq_getD h (by omega) hh1
    have hlt : optionNimVal {1, 6} O < 8 := by
      rw [hval]
      exact foldr_xor_map_lt_two_pow_local (B := 3) fun h hh ↦
        getD_lt_of_forall_mem firstPeriodList_three_lt (by have := hOb_len h hh; omega)
    exact ⟨hlt, (testBit_partXorMasks_iff testBit_xorShift8_iff firstPeriodList_three_lt p hn
      hlt).mpr ⟨O, hO, hOb_len, hval.symm⟩⟩
  · rintro ⟨hv, hbit⟩
    obtain ⟨O, hO, hOb, hfold⟩ :=
      (testBit_partXorMasks_iff testBit_xorShift8_iff firstPeriodList_three_lt p hn hv).mp hbit
    refine ⟨O, hO, ?_⟩
    rw [optionNimVal_congr_on (f := fun h ↦ (firstPeriodList 3).getD (h - 1) 0) fun h hh ↦ by
      obtain ⟨hh1, hh2⟩ := hOb h hh
      rw [cutGrundy_one_six_eq_targetNimSeq hh1]
      exact targetNimSeq_three_eq_getD h (by omega) hh1]
    exact hfold

/-- First-period relationship between `2`-part `{1, 6}` nim-sets at `6 * q + 5` and `6 * q + 3` for
`q < 6`: they coincide except at `q = 4`, where `nimSet 29 2 {1, 6} = nimSet 27 2 {1, 6} ∪ {1}`. -/
theorem nimSet_one_six_two_six_mul_add_five_eq {q : ℕ} (hq : q < 6) :
    nimSet (6 * q + 5) 2 {1, 6} =
      if q = 4 then nimSet (6 * q + 3) 2 {1, 6} ∪ {1}
      else nimSet (6 * q + 3) 2 {1, 6} := by
  have hmasks : ∀ q' < 6, ∀ v < 8,
      ((partXorMasks xorShift8 (firstPeriodList 3) 36 2).getD (6 * q' + 5) 0).testBit v =
        if q' = 4 then
          (((partXorMasks xorShift8 (firstPeriodList 3) 36 2).getD (6 * q' + 3) 0).testBit v ||
            decide (v = 1))
        else ((partXorMasks xorShift8 (firstPeriodList 3) 36 2).getD (6 * q' + 3) 0).testBit v := by
    decide
  ext v
  rw [mem_nimSet_one_six_iff_testBit (by omega)]
  by_cases hq4 : q = 4
  · subst hq4
    simp only [↓reduceIte, Set.mem_union, Set.mem_singleton_iff,
      mem_nimSet_one_six_iff_testBit (by decide : 6 * 4 + 3 ≤ 36)]
    by_cases hv : v < 8
    · have hm := hmasks 4 (by decide) v hv
      simp only [↓reduceIte] at hm
      simp only [hv, true_and, hm, Bool.or_eq_true, decide_eq_true_eq]
    · simp only [hv, false_and, false_or, false_iff]; omega
  · simp only [hq4, ↓reduceIte]
    rw [mem_nimSet_one_six_iff_testBit (by omega)]
    by_cases hv : v < 8
    · have hm := hmasks q hq v hv
      simp only [hq4, ↓reduceIte] at hm
      simp only [hv, hm]
    · simp only [hv, false_and]

private lemma decomp_nimSet_one_six_of_eight_mul_le {k s p v : ℕ} (hp : 2 ≤ p) (hs : s ≤ 36)
    (hv : 8 * k ≤ v) (hmem : v ∈ nimSet (36 * k + s) p {1, 6}) :
    ∃ (Q : List ℕ) (u : ℕ), Q.length = p ∧ Q.sum = k ∧ u ∈ nimSet s p {1, 6} ∧
      v = 8 * Q.foldr (· ^^^ ·) 0 + u := by
  obtain ⟨O, hO, rfl⟩ := hmem
  let Q := O.map fun h ↦ (h - 1) / 36
  let S := O.map fun h ↦ (h - 1) % 36 + 1
  have hP : 0 < 36 := by decide
  have hQS_len : Q.length = S.length := by simp [Q, S]
  have hS_bounds : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 36 := mem_map_mod_bounds hP O
  have hzip : List.zipWith (fun q x ↦ q * 36 + x) Q S = O := zipWith_div_mod_eq hP hO.2.1
  have hOval : optionNimVal {1, 6} O = (O.map (targetNimSeq 3)).foldr (· ^^^ ·) 0 :=
    optionNimVal_congr_on fun h hh ↦ cutGrundy_one_six_eq_targetNimSeq (hO.one_le hh)
  have hSval : optionNimVal {1, 6} S = (S.map (targetNimSeq 3)).foldr (· ^^^ ·) 0 :=
    optionNimVal_congr_on fun x hx ↦ cutGrundy_one_six_eq_targetNimSeq (hS_bounds x hx).1
  obtain ⟨hdecomp, hu_lt⟩ := foldr_xor_targetNimSeq_zipWith (c := 3) (by decide) hQS_len hS_bounds
  rw [hzip, ← hOval, ← hSval] at hdecomp
  rw [← hSval] at hu_lt
  have hsum_eq : Q.sum * 36 + S.sum = 36 * k + s := by
    rw [← hO.sum_eq]; exact sum_div_mul_add_sum_mod hP hO.2.1
  have hS_part : IsPartitionOf S S.sum p :=
    ⟨by simp [S, hO.length_eq], fun x hx ↦ (hS_bounds x hx).1, rfl⟩
  have hS_ge2 : 2 ≤ S.sum := le_trans hp hS_part.le_sum
  have hQ_le : Q.sum ≤ k := by omega
  have hQ_ge : k ≤ Q.sum := le_trans (by omega : k ≤ Q.foldr (· ^^^ ·) 0) (foldr_xor_le_sum Q)
  have hQ_eq : Q.sum = k := le_antisymm hQ_le hQ_ge
  have hS_eq : S.sum = s := by omega
  rw [hS_eq] at hS_part
  exact ⟨Q, optionNimVal {1, 6} S, by simp [Q, hO.length_eq], hQ_eq, ⟨S, hS_part, rfl⟩, hdecomp⟩

private lemma lift_nimSet_one_six_mul_add {Q : List ℕ} {s p u : ℕ} (hs : s ≤ 36)
    (hlen : Q.length = p) (hu : u ∈ nimSet s p {1, 6}) :
    8 * Q.foldr (· ^^^ ·) 0 + u ∈ nimSet (36 * Q.sum + s) p {1, 6} := by
  obtain ⟨S, hS, rfl⟩ := hu
  have hQS : Q.length = S.length := hlen.trans hS.length_eq.symm
  have hS_bounds : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 36 := mem_bounds_of_isPartitionOf hS hs
  let O' := List.zipWith (fun q x ↦ q * 36 + x) Q S
  have hO' : IsPartitionOf O' (36 * Q.sum + s) p := by
    rw [Nat.mul_comm 36 Q.sum]
    exact isPartitionOf_zipWith_mul_add 36 hQS hS
  refine ⟨O', hO', ?_⟩
  rw [optionNimVal_congr_on fun h hh ↦ cutGrundy_one_six_eq_targetNimSeq (hO'.one_le hh),
    (foldr_xor_targetNimSeq_zipWith (c := 3) (by decide) hQS hS_bounds).1,
    optionNimVal_congr_on fun x hx ↦ cutGrundy_one_six_eq_targetNimSeq (hS.one_le hx)]

/-- For every `q : ℕ`, adjoining `nimSet (6 * q + 3) 7 {1, 6}` absorbs the `q ≡ 4 [MOD 6]`
discrepancy between `nimSet (6 * q + 5) 2 {1, 6}` and `nimSet (6 * q + 3) 2 {1, 6}`. -/
theorem nimSet_one_six_union_six_mul_add_five_eq (q : ℕ) :
    nimSet (6 * q + 5) 2 {1, 6} ∪ nimSet (6 * q + 3) 7 {1, 6} =
      nimSet (6 * q + 3) 2 {1, 6} ∪ nimSet (6 * q + 3) 7 {1, 6} := by
  by_cases hq : q < 6
  · rw [nimSet_one_six_two_six_mul_add_five_eq hq]
    split_ifs with hq4
    · subst hq4
      ext v; simp only [Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ((hv2 | rfl) | hv7)
        · exact .inl hv2
        · exact .inr mem_one_nimSet_27_7
        · exact .inr hv7
      · rintro (hv2 | hv7)
        · exact .inl (.inl hv2)
        · exact .inr hv7
    · rfl
  · let k := q / 6
    let b := q % 6
    have hb : b < 6 := Nat.mod_lt q (by decide)
    have hq_eq : q = 6 * k + b := (Nat.div_add_mod q 6).symm
    have h63 : 6 * q + 3 = 36 * k + (6 * b + 3) := by rw [hq_eq]; ring
    have h65 : 6 * q + 5 = 36 * k + (6 * b + 5) := by rw [hq_eq]; ring
    ext v
    simp only [Set.mem_union]
    by_cases hv_low : v < 8 * k
    · have hv7 : v ∈ nimSet (6 * q + 3) 7 {1, 6} := by
        rw [h63]
        exact mem_nimSet_one_six_seven_of_lt_eight_mul (by omega) (by omega) hv_low
      exact ⟨fun _ ↦ .inr hv7, fun _ ↦ .inr hv7⟩
    · have hv_hi : 8 * k ≤ v := by omega
      constructor
      · rintro (hv5 | hv7)
        · rw [h65] at hv5
          obtain ⟨Q, u, hQlen, hQsum, hu, rfl⟩ :=
            decomp_nimSet_one_six_of_eight_mul_le le_rfl (by omega) hv_hi hv5
          rw [nimSet_one_six_two_six_mul_add_five_eq hb] at hu
          by_cases hb4 : b = 4
          · simp only [hb4, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hu
            rcases hu with hu3 | rfl
            · refine .inl ?_
              rw [h63, hb4, ← hQsum]
              exact lift_nimSet_one_six_mul_add (by decide) hQlen hu3
            · refine .inr ?_
              let Q₇ := Q ++ [0, 0, 0, 0, 0]
              have hQ7_len : Q₇.length = 7 := by simp [Q₇, hQlen]
              have hQ7_sum : Q₇.sum = k := by simp [Q₇, hQsum]
              have hQ7_xor : Q₇.foldr (· ^^^ ·) 0 = Q.foldr (· ^^^ ·) 0 := by
                rw [List.foldr_append]; rfl
              rw [h63, hb4, show 6 * 4 + 3 = 27 from rfl, ← hQ7_sum, ← hQ7_xor]
              exact lift_nimSet_one_six_mul_add (by decide) hQ7_len mem_one_nimSet_27_7
          · simp only [hb4, ↓reduceIte] at hu
            refine .inl ?_
            rw [h63, ← hQsum]
            exact lift_nimSet_one_six_mul_add (by omega) hQlen hu
        · exact .inr hv7
      · rintro (hv3 | hv7)
        · refine .inl ?_
          rw [h63] at hv3
          obtain ⟨Q, u, hQlen, hQsum, hu, rfl⟩ :=
            decomp_nimSet_one_six_of_eight_mul_le le_rfl (by omega) hv_hi hv3
          have hu5 : u ∈ nimSet (6 * b + 5) 2 {1, 6} := by
            rw [nimSet_one_six_two_six_mul_add_five_eq hb]
            split_ifs
            · exact .inl hu
            · exact hu
          rw [h65, ← hQsum]
          exact lift_nimSet_one_six_mul_add (by omega) hQlen hu5
        · exact .inr hv7

/-! ### 4. Initial 36 Terms of Family D ($\mathcal{C} = \{1, 2\}$) -/

/-- The initial `36` single-pile nim-values of Family D ($\mathcal{C} = \{1, 2\}$) for
$1 \le n \le 36$. -/
def familyDInitialList : List ℕ :=
  [0, 1, 2, 3, 1, 4, 3, 2, 4, 5, 6, 7, 8, 9, 7, 6, 9, 8,
   11, 10, 12, 13, 10, 11, 13, 12, 15, 14, 16, 17, 5, 15, 17, 16, 19, 18]

/-- Definitional unfolding of `familyDInitialList`. -/
lemma familyDInitialList_def :
    familyDInitialList =
      [0, 1, 2, 3, 1, 4, 3, 2, 4, 5, 6, 7, 8, 9, 7, 6, 9, 8,
       11, 10, 12, 13, 10, 11, 13, 12, 15, 14, 16, 17, 5, 15, 17, 16, 19, 18] := rfl

/-- `familyDInitialList` contains `36` entries. -/
@[simp, grind =]
theorem length_familyDInitialList : familyDInitialList.length = 36 := rfl

private lemma familyDInitialList_lt : ∀ x ∈ familyDInitialList, x < 2 ^ 5 := by decide

private lemma checkInitialValues_familyD :
    checkInitialValues (xorShift (2 ^ 5)) familyDInitialList 36 3 = true := by decide

/-- For `1 ≤ n ≤ 36`, the single-pile nim-sequence `cutGrundy {1, 2} n` of Family D matches the
`(n - 1)`-th entry of `familyDInitialList`. -/
theorem cutGrundy_one_two_first_36 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 36) :
    cutGrundy {1, 2} n = familyDInitialList.getD (n - 1) 0 :=
  cutGrundy_pair_eq_getD_of_checkInitialValues (B := 5) (d := 2) (by decide)
    (fun mask v w _ _ ↦ testBit_xorShift_iff 5 mask v w)
    length_familyDInitialList familyDInitialList_lt checkInitialValues_familyD hn1 hn2

end Papers.arxiv_2203_02457
