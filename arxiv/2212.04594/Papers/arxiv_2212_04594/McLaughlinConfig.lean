module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04594.DesignGegenbauer
public import Papers.arxiv_2212_04594.MainTheorems

import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors

/-!
# McLaughlin $275$-Point Configuration on $S^{21}$ (Table 4, Row 8)

Explicit construction and verification of the McLaughlin $275$-point configuration
$\overline{\omega}_{275} \subset S^{21}$ appearing in Section 5 (Table 4, Row 8) of Sergiy
Borodachov, *Absolute Minima of Potentials of a Certain Class of Spherical Designs*
(`arXiv:2212.04594`), under standard Lean axioms.

## Construction overview

Fix two minimal vectors $u, v \in \Lambda_{24}$ of the Leech lattice (in congruence coordinates,
$u = (0, 4, 4, 0^{21})$ and $v = (-3, 1^{23})$ with $\langle u, u \rangle = \langle v, v \rangle =
4$ and $\langle u, v \rangle = 1$). The $275$ minimal vectors $a \in \Lambda_{24}$ satisfying
$\langle a, u \rangle = \langle a, v \rangle = 2$ decompose into five explicit families:
$2$ pair vectors, $56 + 105$ octad vectors, and $56 + 56$ odd vectors. For any distinct $a, b$
among these $275$ vectors, the Leech lattice minimum $4$ applied to $a - b$ and $a + b - u - v$
forces $\langle a, b \rangle \in \{1, 2\}$. Projecting orthogonally onto
$W = \mathrm{span}(u, v)^\perp \cong \mathbb{R}^{22}$ and normalizing produces $275$ unit vectors
on $S^{21}$ with off-diagonal inner products $\{-1/4, 1/6\}$. Finally, expanding
$r(t) = (t + 1/4)^2 (t - 1/6)^2$ in the normalized Gegenbauer polynomials $P_k^{(21)}$ ($0 \le k
\le 4$) and applying Schoenberg positivity yields that $\overline{\omega}_{275}$ is a tight
spherical $4$-design, hence strongly $2$-sharp, establishing Table 4, Row 8 via Theorem 4.5.

## Main declarations

* `Papers.arxiv_2212_04594.mclaughlin275`: the $275$-point McLaughlin configuration on $S^{21}$.
* `Papers.arxiv_2212_04594.card_mclaughlin275`: $|\overline{\omega}_{275}| = 275$.
* `Papers.arxiv_2212_04594.offDiagDotProducts_mclaughlin275`:
  off-diagonal inner products are $\{-1/4, 1/6\}$.
* `Papers.arxiv_2212_04594.isSphericalDesignSet_mclaughlin275`:
  $\overline{\omega}_{275}$ is a spherical $4$-design on $S^{21}$.
* `Papers.arxiv_2212_04594.isStronglySharpConfig_mclaughlin275`:
  $\overline{\omega}_{275}$ is strongly $2$-sharp on $S^{21}$.
* `Papers.arxiv_2212_04594.disjoint_mclaughlin275_antipodal`:
  $\overline{\omega}_{275}$ is disjoint from $-\overline{\omega}_{275}$.
* `Papers.arxiv_2212_04594.sphericalPotential_le_mclaughlin275`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_antipodal_mclaughlin275`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_mclaughlin275`: Table 4, Row 8 consequences.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`):
  - Section 5 (Table 4, Row 8, ): `mclaughlin275`, `card_mclaughlin275`,
    `offDiagDotProducts_mclaughlin275`, `isSphericalDesignSet_mclaughlin275`,
    `isStronglySharpConfig_mclaughlin275`, `disjoint_mclaughlin275_antipodal`,
    `sphericalPotential_le_mclaughlin275`,
    `eq_minPotential_iff_mem_antipodal_mclaughlin275`, `isUniversalMinimum_mclaughlin275`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04594

open Finset Matrix Metric Polynomial Set TauCeti
open scoped InnerProductSpace

/-! ### 1. Computable Bitmask Counting of Constrained Golay Octads -/

private def golayBlockMask : Fin 12 → BitVec 12
  | ⟨0, _⟩  => 0xffe#12
  | ⟨1, _⟩  => 0x477#12
  | ⟨2, _⟩  => 0xa3b#12
  | ⟨3, _⟩  => 0xd1d#12
  | ⟨4, _⟩  => 0x68f#12
  | ⟨5, _⟩  => 0xb47#12
  | ⟨6, _⟩  => 0xda3#12
  | ⟨7, _⟩  => 0xed1#12
  | ⟨8, _⟩  => 0x769#12
  | ⟨9, _⟩  => 0x3b5#12
  | ⟨10, _⟩ => 0x1db#12
  | ⟨11, _⟩ => 0x8ed#12

private def msgBits (b0 b1 b2 : Bool) (m : Fin 512) : BitVec 12 :=
  BitVec.ofNat 12
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (m.val <<< 3))

private def parityBits (x : BitVec 12) : BitVec 12 :=
  (List.finRange 12).foldl
    (fun acc i ↦ if x.getLsbD i.val then acc ^^^ golayBlockMask i else acc) 0#12

private def popcount12 (x : BitVec 12) : ℕ :=
  (List.finRange 12).countP (fun i ↦ x.getLsbD i.val)

private def isOctadMsg (b0 b1 b2 : Bool) (m : Fin 512) : Bool :=
  popcount12 (msgBits b0 b1 b2 m) + popcount12 (parityBits (msgBits b0 b1 b2 m)) == 8

private lemma golayBlockMask_bit (i j : Fin 12) :
    (if (golayBlockMask i).getLsbD j.val then (1 : ZMod 2) else 0) =
      TauCeti.BinaryGolay.block i j := by
  rw [TauCeti.BinaryGolay.block_apply]
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma count_octadMsg_011 :
    (List.finRange 512).countP (isOctadMsg false true true) = 56 := by
  decide +kernel

private lemma count_octadMsg_111 :
    (List.finRange 512).countP (isOctadMsg true true true) = 21 := by
  decide +kernel

private lemma count_octadMsg_110 :
    (List.finRange 512).countP (isOctadMsg true true false) = 56 := by
  decide +kernel

private lemma count_octadMsg_101 :
    (List.finRange 512).countP (isOctadMsg true false true) = 56 := by
  decide +kernel

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private def bitsToZMod2 (x : BitVec 12) : Fin 12 → ZMod 2 :=
  fun i ↦ boolToZMod2 (x.getLsbD i.val)

private lemma bitsToZMod2_xor (x y : BitVec 12) (j : Fin 12) :
    bitsToZMod2 (x ^^^ y) j = bitsToZMod2 x j + bitsToZMod2 y j := by
  simp only [bitsToZMod2, boolToZMod2, BitVec.getLsbD_xor]
  cases x.getLsbD j.val <;> cases y.getLsbD j.val <;> decide

private lemma bitsToZMod2_zero (j : Fin 12) : bitsToZMod2 0#12 j = 0 := by
  simp [bitsToZMod2, boolToZMod2]

private lemma bitsToZMod2_foldl (x : BitVec 12) (l : List (Fin 12)) (acc : BitVec 12)
    (j : Fin 12) :
    bitsToZMod2
        (l.foldl (fun a i ↦ if x.getLsbD i.val then a ^^^ golayBlockMask i else a) acc) j =
      bitsToZMod2 acc j +
        (l.map fun i ↦ bitsToZMod2 x i * TauCeti.BinaryGolay.block i j).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    cases h : x.getLsbD i.val
    · have hxi : bitsToZMod2 x i = 0 := by
        rw [bitsToZMod2, h]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hxi, zero_mul, zero_add]
    · have hxi : bitsToZMod2 x i = 1 := by
        rw [bitsToZMod2, h]; rfl
      have hmask : bitsToZMod2 (golayBlockMask i) j = TauCeti.BinaryGolay.block i j :=
        golayBlockMask_bit i j
      simp only [↓reduceIte, bitsToZMod2_xor, hmask, hxi, one_mul]
      ring

private lemma bitsToZMod2_parityBits (x : BitVec 12) (j : Fin 12) :
    bitsToZMod2 (parityBits x) j = (bitsToZMod2 x ᵥ* TauCeti.BinaryGolay.block) j := by
  rw [parityBits, bitsToZMod2_foldl, bitsToZMod2_zero, zero_add]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_def]

private lemma popcount12_eq_hammingNorm (x : BitVec 12) :
    popcount12 x = hammingNorm (bitsToZMod2 x) := by
  rw [popcount12, hammingNorm, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter _)]
  apply congrArg Finset.card
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, bitsToZMod2,
    boolToZMod2]
  cases h : x.getLsbD i.val
  · simp [h, -BitVec.getLsbD_eq_getElem]
  · simp [h, -BitVec.getLsbD_eq_getElem]

private lemma hammingNorm_append (a b : Fin 12 → ZMod 2) :
    hammingNorm (Fin.append a b) = hammingNorm a + hammingNorm b := by
  have hcard : ∀ {n : ℕ} (v : Fin n → ZMod 2),
      hammingNorm v = ∑ i : Fin n, if v i ≠ 0 then 1 else 0 := fun v ↦ by
    rw [hammingNorm, Finset.card_filter]
  rw [hcard, hcard, hcard, Fin.sum_univ_add]
  have hL : (∑ x : Fin 12, if Fin.append a b (Fin.castAdd 12 x) ≠ 0 then 1 else 0) =
      ∑ x : Fin 12, if a x ≠ 0 then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.append_left]
  have hR : (∑ x : Fin 12, if Fin.append a b (Fin.natAdd 12 x) ≠ 0 then 1 else 0) =
      ∑ x : Fin 12, if b x ≠ 0 then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.append_right]
  rw [hL, hR]

private lemma msgBits_bit0 (b0 b1 b2 : Bool) (m : Fin 512) :
    (msgBits b0 b1 b2 m).getLsbD 0 = b0 := by
  simp only [msgBits, BitVec.getLsbD_ofNat, show (0 : ℕ) < 12 by omega, decide_true,
    Bool.true_and, Nat.testBit_zero]
  cases b0 <;> cases b1 <;> cases b2 <;> simp [Nat.shiftLeft_eq] <;> omega

private lemma msgBits_bit1 (b0 b1 b2 : Bool) (m : Fin 512) :
    (msgBits b0 b1 b2 m).getLsbD 1 = b1 := by
  simp only [msgBits, BitVec.getLsbD_ofNat, show (1 : ℕ) < 12 by omega, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> simp [Nat.shiftLeft_eq] <;> omega

private lemma msgBits_bit2 (b0 b1 b2 : Bool) (m : Fin 512) :
    (msgBits b0 b1 b2 m).getLsbD 2 = b2 := by
  simp only [msgBits, BitVec.getLsbD_ofNat, show (2 : ℕ) < 12 by omega, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> simp [Nat.shiftLeft_eq] <;> omega

private lemma msgBits_bit_ge3 (b0 b1 b2 : Bool) (m : Fin 512) {k : ℕ} (hk : k < 9) :
    (msgBits b0 b1 b2 m).getLsbD (k + 3) = m.val.testBit k := by
  simp only [msgBits, BitVec.getLsbD_ofNat, show k + 3 < 12 by omega, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftLeft_eq]
  have hbase : (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) < 2 ^ 3 := by
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  have hdiv :
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + m.val * 2 ^ 3) /
          2 ^ (k + 3) = m.val / 2 ^ k := by
    rw [show k + 3 = 3 + k by omega, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by norm_num : 0 < 2 ^ 3),
      Nat.div_eq_of_lt hbase, zero_add]
  rw [hdiv]

private lemma msgBits_injective (b0 b1 b2 : Bool) : Function.Injective (msgBits b0 b1 b2) := by
  intro m₁ m₂ h
  ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · rw [← msgBits_bit_ge3 b0 b1 b2 m₁ hk, ← msgBits_bit_ge3 b0 b1 b2 m₂ hk, h]
  · have h9k : 9 ≤ k := by omega
    have hpow : 512 ≤ 2 ^ k := by
      calc 512 = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h9k
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le m₁.isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le m₂.isLt hpow)]

private def bitsToNat : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun k ↦ f k.succ)

private lemma bitsToNat_lt : ∀ {n : ℕ} (f : Fin n → Bool), bitsToNat f < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, f => by
    have ih := bitsToNat_lt (fun k : Fin n ↦ f k.succ)
    simp only [bitsToNat, pow_succ']
    cases f 0 <;> simp <;> omega

private lemma testBit_bitsToNat :
    ∀ {n : ℕ} (f : Fin n → Bool) (k : Fin n), (bitsToNat f).testBit k.val = f k
  | 0, _, k => Fin.elim0 k
  | n + 1, f, k => by
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp
    · simp only [bitsToNat, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat fun k ↦ f k.succ) / 2 =
          bitsToNat fun k ↦ f k.succ := by
        cases f 0 <;> simp; omega
      rw [hdiv]
      exact testBit_bitsToNat (fun j : Fin n ↦ f j.succ) k'

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

private lemma zmod2_val_one : ((1 : ZMod 2).val : ℤ) = 1 := rfl

private lemma zmod2_eq_of_val_int_eq {x y : ZMod 2} (h : (x.val : ℤ) = (y.val : ℤ)) : x = y := by
  fin_cases x <;> fin_cases y
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

private lemma exists_msgBits_of_zmod2 {b0 b1 b2 : Bool} {a : Fin 12 → ZMod 2}
    (h0 : a 0 = boolToZMod2 b0) (h1 : a 1 = boolToZMod2 b1) (h2 : a 2 = boolToZMod2 b2) :
    ∃ m : Fin 512, bitsToZMod2 (msgBits b0 b1 b2 m) = a := by
  let f : Fin 9 → Bool := fun k ↦ decide (a ⟨k.val + 3, by omega⟩ = 1)
  have hlt : bitsToNat f < 512 := by
    have := bitsToNat_lt f; norm_num at this; exact this
  refine ⟨⟨bitsToNat f, hlt⟩, funext fun i ↦ ?_⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · change boolToZMod2 ((msgBits b0 b1 b2 _).getLsbD 0) = a 0
    rw [msgBits_bit0, h0]
  · rcases eq_or_ne i 1 with rfl | hi1
    · change boolToZMod2 ((msgBits b0 b1 b2 _).getLsbD 1) = a 1
      rw [msgBits_bit1, h1]
    · rcases eq_or_ne i 2 with rfl | hi2
      · change boolToZMod2 ((msgBits b0 b1 b2 _).getLsbD 2) = a 2
        rw [msgBits_bit2, h2]
      · have hi3 : 3 ≤ i.val := by
          have := i.isLt
          have h0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have h1' : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          have h2' : i.val ≠ 2 := fun h ↦ hi2 (Fin.ext h)
          omega
        let k : Fin 9 := ⟨i.val - 3, by omega⟩
        have hik : i.val = k.val + 3 := by dsimp [k]; omega
        rw [bitsToZMod2, hik, msgBits_bit_ge3 b0 b1 b2 ⟨bitsToNat f, hlt⟩ k.isLt,
          testBit_bitsToNat f k]
        dsimp [f]
        rw [show (⟨k.val + 3, by omega⟩ : Fin 12) = i from Fin.ext hik.symm]
        rcases zmod2_eq_zero_or_one (a i) with h | h <;> simp [h, boolToZMod2]

private lemma sum_zmod2_val_eq_hammingNorm (c : Fin 24 → ZMod 2) :
    (∑ k : Fin 24, ((c k).val : ℤ)) = (hammingNorm c : ℤ) := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases zmod2_eq_zero_or_one (c k) with h | h
  · simp [h]
  · rw [h]; decide

noncomputable section

private def octadSet (b0 b1 b2 : Bool) : Finset (Fin 24 → ZMod 2) := by
  classical
  exact Finset.univ.filter fun c : Fin 24 → ZMod 2 ↦
    c ∈ TauCeti.BinaryGolay.code ∧ hammingNorm c = 8 ∧
      c 0 = boolToZMod2 b0 ∧ c 1 = boolToZMod2 b1 ∧ c 2 = boolToZMod2 b2

private lemma mem_octadSet {b0 b1 b2 : Bool} {c : Fin 24 → ZMod 2} :
    c ∈ octadSet b0 b1 b2 ↔
      c ∈ TauCeti.BinaryGolay.code ∧ hammingNorm c = 8 ∧
        c 0 = boolToZMod2 b0 ∧ c 1 = boolToZMod2 b1 ∧ c 2 = boolToZMod2 b2 := by
  classical
  simp [octadSet]

private lemma card_octadSet (b0 b1 b2 : Bool) :
    (octadSet b0 b1 b2).card = (List.finRange 512).countP (isOctadMsg b0 b1 b2) := by
  classical
  have hcount : (List.finRange 512).countP (isOctadMsg b0 b1 b2) =
      (Finset.univ.filter fun m : Fin 512 ↦ isOctadMsg b0 b1 b2 m = true).card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 512).filter _)]
    apply congrArg Finset.card
    ext m
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter,
      Finset.mem_univ]
  rw [hcount]
  symm
  refine Finset.card_bij
    (fun m _ ↦ Fin.append (bitsToZMod2 (msgBits b0 b1 b2 m))
      (bitsToZMod2 (msgBits b0 b1 b2 m) ᵥ* TauCeti.BinaryGolay.block))
    (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun c hc ↦ ?_)
  · have hwt : popcount12 (msgBits b0 b1 b2 m) + popcount12 (parityBits (msgBits b0 b1 b2 m)) = 8 :=
      by simpa [isOctadMsg] using (Finset.mem_filter.mp hm).2
    have hnorm : hammingNorm (Fin.append (bitsToZMod2 (msgBits b0 b1 b2 m))
        (bitsToZMod2 (msgBits b0 b1 b2 m) ᵥ* TauCeti.BinaryGolay.block)) = 8 := by
      rw [hammingNorm_append, ← popcount12_eq_hammingNorm]
      have hp : bitsToZMod2 (parityBits (msgBits b0 b1 b2 m)) =
          bitsToZMod2 (msgBits b0 b1 b2 m) ᵥ* TauCeti.BinaryGolay.block :=
        funext (bitsToZMod2_parityBits _)
      rw [← hp, ← popcount12_eq_hammingNorm, hwt]
    rw [mem_octadSet]
    refine ⟨TauCeti.BinaryGolay.mem_code_iff.mpr ⟨_, rfl⟩, hnorm, ?_, ?_, ?_⟩
    · change Fin.append _ _ (Fin.castAdd 12 0) = _
      rw [Fin.append_left]; change boolToZMod2 ((msgBits b0 b1 b2 m).getLsbD 0) = _
      rw [msgBits_bit0]
    · change Fin.append _ _ (Fin.castAdd 12 1) = _
      rw [Fin.append_left]; change boolToZMod2 ((msgBits b0 b1 b2 m).getLsbD 1) = _
      rw [msgBits_bit1]
    · change Fin.append _ _ (Fin.castAdd 12 2) = _
      rw [Fin.append_left]; change boolToZMod2 ((msgBits b0 b1 b2 m).getLsbD 2) = _
      rw [msgBits_bit2]
  · have hleft : bitsToZMod2 (msgBits b0 b1 b2 m₁) = bitsToZMod2 (msgBits b0 b1 b2 m₂) := by
      funext i
      have hi := congrFun h (i.castAdd 12)
      simpa only [Fin.append_left] using hi
    apply msgBits_injective b0 b1 b2
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk' := congrFun hleft ⟨k, hk⟩
    simp only [bitsToZMod2, boolToZMod2] at hk'
    cases h1 : (msgBits b0 b1 b2 m₁).getLsbD k <;> cases h2 : (msgBits b0 b1 b2 m₂).getLsbD k
    · rfl
    · simp [h1, h2] at hk'
    · simp [h1, h2] at hk'
    · rfl
  · rw [mem_octadSet] at hc
    obtain ⟨hcode, hnorm, hc0, hc1, hc2⟩ := hc
    obtain ⟨a, rfl⟩ := TauCeti.BinaryGolay.mem_code_iff.mp hcode
    have ha0 : a 0 = boolToZMod2 b0 := by
      rw [← Fin.append_left a (a ᵥ* TauCeti.BinaryGolay.block) 0]; exact hc0
    have ha1 : a 1 = boolToZMod2 b1 := by
      rw [← Fin.append_left a (a ᵥ* TauCeti.BinaryGolay.block) 1]; exact hc1
    have ha2 : a 2 = boolToZMod2 b2 := by
      rw [← Fin.append_left a (a ᵥ* TauCeti.BinaryGolay.block) 2]; exact hc2
    obtain ⟨m, hm⟩ := exists_msgBits_of_zmod2 ha0 ha1 ha2
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [hm]⟩
    simp only [isOctadMsg, beq_iff_eq]
    rw [popcount12_eq_hammingNorm, popcount12_eq_hammingNorm]
    have hp : bitsToZMod2 (parityBits (msgBits b0 b1 b2 m)) =
        bitsToZMod2 (msgBits b0 b1 b2 m) ᵥ* TauCeti.BinaryGolay.block :=
      funext (bitsToZMod2_parityBits _)
    rw [hp, hm, ← hammingNorm_append, hnorm]

private lemma card_octadSet_011 : (octadSet false true true).card = 56 := by
  rw [card_octadSet, count_octadMsg_011]

private lemma card_octadSet_111 : (octadSet true true true).card = 21 := by
  rw [card_octadSet, count_octadMsg_111]

private lemma card_octadSet_110 : (octadSet true true false).card = 56 := by
  rw [card_octadSet, count_octadMsg_110]

private lemma card_octadSet_101 : (octadSet true false true).card = 56 := by
  rw [card_octadSet, count_octadMsg_101]

/-! ### 2. The $275$ Integer Leech Vectors in Congruence Coordinates -/

private def mclU : Fin 24 → ℤ := TauCeti.leechPairVector 1 2 1 1

private def mclV : Fin 24 → ℤ := TauCeti.leechOddVector 0 0

private lemma dotProduct_mclU (a : Fin 24 → ℤ) : a ⬝ᵥ mclU = 4 * a 1 + 4 * a 2 := by
  simp only [dotProduct, mclU, TauCeti.leechPairVector_apply, Units.val_one, mul_one]
  have hterm : ∀ k : Fin 24, a k * (if k = 1 then (4 : ℤ) else if k = 2 then 4 else 0) =
      (if k = 1 then 4 * a 1 else 0) + (if k = 2 then 4 * a 2 else 0) := fun k ↦ by
    by_cases h1 : k = 1
    · subst h1; simp [mul_comm]
    · by_cases h2 : k = 2
      · subst h2; simp [mul_comm]
      · simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

private lemma dotProduct_mclV (a : Fin 24 → ℤ) : a ⬝ᵥ mclV = (∑ k : Fin 24, a k) - 4 * a 0 := by
  simp only [dotProduct, mclV, TauCeti.leechOddVector_apply, Pi.zero_apply, ZMod.val_zero]
  have hterm : ∀ k : Fin 24, a k * ((if k = 0 then (-3 : ℤ) else 1) * (1 - 2 * ↑(0 : ℕ))) =
      a k + (if k = 0 then -4 * a 0 else 0) := fun k ↦ by
    by_cases h0 : k = 0
    · subst h0; norm_num; ring
    · simp [h0]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp [sub_eq_add_neg]

private lemma mclU_dot_mclU : mclU ⬝ᵥ mclU = 32 := by
  rw [dotProduct_mclU]; simp [mclU]

private lemma mclV_dot_mclV : mclV ⬝ᵥ mclV = 32 := by
  have h := (TauCeti.leechOddVector_mem (c := 0) (Submodule.zero_mem _) 0).2
  simpa only [dotProduct, mclV, sq] using h

private lemma mclU_dot_mclV : mclU ⬝ᵥ mclV = 8 := by
  rw [dotProduct_comm, dotProduct_mclU]
  simp only [mclV, TauCeti.leechOddVector_apply, Pi.zero_apply, ZMod.val_zero]
  norm_num

private def mclType1 : Finset (Fin 24 → ℤ) :=
  {TauCeti.leechPairVector 0 1 (-1) 1, TauCeti.leechPairVector 0 2 (-1) 1}

private def mclType2a : Finset (Fin 24 → ℤ) := by
  classical
  exact (octadSet false true true).image fun c ↦ TauCeti.leechOctadVector c 0

private def mclType2bIdx : Finset ((Fin 24 → ZMod 2) × Fin 24) := by
  classical
  exact (octadSet true true true).biUnion fun c ↦
    (Finset.univ.filter fun j : Fin 24 ↦ c j = 1 ∧ j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2).image fun j ↦ (c, j)

private def mclType2b : Finset (Fin 24 → ℤ) := by
  classical
  exact mclType2bIdx.image fun p ↦ TauCeti.leechOctadVector p.1 (Pi.single 0 1 + Pi.single p.2 1)

private def mclType3a : Finset (Fin 24 → ℤ) := by
  classical
  exact (octadSet true true false).image fun c ↦ TauCeti.leechOddVector c 1

private def mclType3b : Finset (Fin 24 → ℤ) := by
  classical
  exact (octadSet true false true).image fun c ↦ TauCeti.leechOddVector c 2

private def mclIntVecs : Finset (Fin 24 → ℤ) := by
  classical
  exact mclType1 ∪ mclType2a ∪ mclType2b ∪ mclType3a ∪ mclType3b

private lemma mem_mclType2a {a : Fin 24 → ℤ} :
    a ∈ mclType2a ↔ ∃ c ∈ octadSet false true true, TauCeti.leechOctadVector c 0 = a := by
  classical
  simp [mclType2a]

private lemma mem_mclType2bIdx {p : (Fin 24 → ZMod 2) × Fin 24} :
    p ∈ mclType2bIdx ↔
      p.1 ∈ octadSet true true true ∧ p.1 p.2 = 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ 2 := by
  classical
  simp only [mclType2bIdx, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, j, hj, rfl⟩; exact ⟨hc, hj⟩
  · rintro ⟨hc, hj⟩; exact ⟨p.1, hc, p.2, hj, rfl⟩

private lemma mem_mclType2b {a : Fin 24 → ℤ} :
    a ∈ mclType2b ↔
      ∃ p ∈ mclType2bIdx, TauCeti.leechOctadVector p.1 (Pi.single 0 1 + Pi.single p.2 1) = a := by
  classical
  simp [mclType2b]

private lemma mem_mclType3a {a : Fin 24 → ℤ} :
    a ∈ mclType3a ↔ ∃ c ∈ octadSet true true false, TauCeti.leechOddVector c 1 = a := by
  classical
  simp [mclType3a]

private lemma mem_mclType3b {a : Fin 24 → ℤ} :
    a ∈ mclType3b ↔ ∃ c ∈ octadSet true false true, TauCeti.leechOddVector c 2 = a := by
  classical
  simp [mclType3b]

private lemma card_mclType1 : mclType1.card = 2 := by
  refine Finset.card_pair fun h ↦ ?_
  have h1 := congrFun h 1
  simp at h1

private lemma card_mclType2a : mclType2a.card = 56 := by
  classical
  rw [mclType2a, Finset.card_image_of_injective, card_octadSet_011]
  intro c₁ c₂ h
  funext k
  have hk := congrFun h k
  simp only [TauCeti.leechOctadVector_apply, Pi.zero_apply, ZMod.val_zero] at hk
  exact zmod2_eq_of_val_int_eq (by omega)

private lemma card_mclType2bIdx : mclType2bIdx.card = 105 := by
  classical
  rw [mclType2bIdx, Finset.card_biUnion]
  · have hfib : ∀ c ∈ octadSet true true true,
        ((Finset.univ.filter fun j : Fin 24 ↦ c j = 1 ∧ j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2).image
          fun j ↦ (c, j)).card = 5 := fun c hc ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      rw [mem_octadSet] at hc
      obtain ⟨_, hnorm, hc0, hc1, hc2⟩ := hc
      simp only [boolToZMod2, ↓reduceIte] at hc0 hc1 hc2
      have heq : (Finset.univ.filter fun j : Fin 24 ↦ c j = 1 ∧ j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2) =
          (Finset.univ.filter fun j : Fin 24 ↦ c j ≠ 0) \ ({0, 1, 2} : Finset (Fin 24)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or, zmod2_ne_zero_iff]
      have hsub : ({0, 1, 2} : Finset (Fin 24)) ⊆ Finset.univ.filter fun j : Fin 24 ↦ c j ≠ 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl | rfl <;> simp [hc0, hc1, hc2]
      have h3 : ({0, 1, 2} : Finset (Fin 24)).card = 3 := by decide
      rw [heq, Finset.card_sdiff_of_subset hsub, h3]
      change hammingNorm c - 3 = 5
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_octadSet_111]
    norm_num
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, hEq⟩ := hp2
    exact hne (Prod.mk.inj hEq).1.symm

private lemma card_mclType2b : mclType2b.card = 105 := by
  classical
  rw [mclType2b, Finset.card_image_of_injOn, card_mclType2bIdx]
  rintro ⟨c₁, j₁⟩ hp1 ⟨c₂, j₂⟩ hp2 h
  rw [Finset.mem_coe, mem_mclType2bIdx] at hp1 hp2
  dsimp only at hp1 hp2
  obtain ⟨_, hc1j, hj10, _, _⟩ := hp1
  obtain ⟨_, _, _, _, _⟩ := hp2
  have hc_eq : c₁ = c₂ := by
    funext k
    have hk := congrFun h k
    simp only [TauCeti.leechOctadVector_apply] at hk
    rcases zmod2_eq_zero_or_one (c₁ k) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (c₂ k) with h2 | h2
    · rw [h1, h2]
    · simp only [h1, h2, ZMod.val_zero, zmod2_val_one, mul_one] at hk
      rcases zmod2_eq_zero_or_one ((Pi.single 0 1 + Pi.single j₂ 1 : Fin 24 → ZMod 2) k) with
        hd | hd <;>
        (rw [hd] at hk; simp only [Nat.cast_zero, mul_zero, zero_mul, ZMod.val_zero,
          zmod2_val_one] at hk; omega)
    · simp only [h1, h2, ZMod.val_zero, zmod2_val_one, mul_one] at hk
      rcases zmod2_eq_zero_or_one ((Pi.single 0 1 + Pi.single j₁ 1 : Fin 24 → ZMod 2) k) with
        hd | hd <;>
        (rw [hd] at hk; simp only [Nat.cast_zero, mul_zero, zero_mul, ZMod.val_zero,
          zmod2_val_one] at hk; omega)
    · rw [h1, h2]
  subst hc_eq
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    have hk := congrFun h j₁
    simp only [TauCeti.leechOctadVector_apply, hc1j, zmod2_val_one, mul_one, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hj10, Pi.single_eq_of_ne hne, zero_add, add_zero,
      ZMod.val_zero] at hk
    norm_num at hk
  exact Prod.ext rfl hj_eq

private lemma card_mclType3a : mclType3a.card = 56 := by
  classical
  rw [mclType3a, Finset.card_image_of_injective, card_octadSet_110]
  intro c₁ c₂ h
  funext k
  have hk := congrFun h k
  simp only [TauCeti.leechOddVector_apply] at hk
  have hne : (if k = 1 then (-3 : ℤ) else 1) ≠ 0 := by split_ifs <;> decide
  have h12 : (1 : ℤ) - 2 * ((c₁ k).val : ℤ) = 1 - 2 * ((c₂ k).val : ℤ) :=
    mul_left_cancel₀ hne hk
  exact zmod2_eq_of_val_int_eq (by omega)

private lemma card_mclType3b : mclType3b.card = 56 := by
  classical
  rw [mclType3b, Finset.card_image_of_injective, card_octadSet_101]
  intro c₁ c₂ h
  funext k
  have hk := congrFun h k
  simp only [TauCeti.leechOddVector_apply] at hk
  have hne : (if k = 2 then (-3 : ℤ) else 1) ≠ 0 := by split_ifs <;> decide
  have h12 : (1 : ℤ) - 2 * ((c₁ k).val : ℤ) = 1 - 2 * ((c₂ k).val : ℤ) :=
    mul_left_cancel₀ hne hk
  exact zmod2_eq_of_val_int_eq (by omega)

private lemma coord0_mclType1 {a : Fin 24 → ℤ} (ha : a ∈ mclType1) : a 0 = -4 := by
  simp only [mclType1, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> simp

private lemma coord0_mclType2a {a : Fin 24 → ℤ} (ha : a ∈ mclType2a) : a 0 = 0 := by
  obtain ⟨c, hc, rfl⟩ := mem_mclType2a.mp ha
  have hc0 : c 0 = 0 := by simpa [boolToZMod2] using (mem_octadSet.mp hc).2.2.1
  simp [hc0]

private lemma coord0_mclType2b {a : Fin 24 → ℤ} (ha : a ∈ mclType2b) : a 0 = -2 := by
  obtain ⟨⟨c, j⟩, hp, rfl⟩ := mem_mclType2b.mp ha
  obtain ⟨hc, _, hj0, _, _⟩ := mem_mclType2bIdx.mp hp
  have hc0 : c 0 = 1 := by simpa [boolToZMod2] using (mem_octadSet.mp hc).2.2.1
  have hd0 : (Pi.single 0 1 + Pi.single j 1 : Fin 24 → ZMod 2) 0 = 1 := by
    simp [Pi.single_eq_of_ne (Ne.symm hj0)]
  simp only [TauCeti.leechOctadVector_apply, hc0, hd0, zmod2_val_one]
  norm_num

private lemma coord01_mclType3a {a : Fin 24 → ℤ} (ha : a ∈ mclType3a) :
    a 0 = -1 ∧ a 1 = 3 := by
  obtain ⟨c, hc, rfl⟩ := mem_mclType3a.mp ha
  obtain ⟨_, _, hc0, hc1, _⟩ := mem_octadSet.mp hc
  simp only [boolToZMod2, ↓reduceIte] at hc0 hc1
  simp only [TauCeti.leechOddVector_apply, hc0, hc1, zmod2_val_one]
  norm_num

private lemma coord01_mclType3b {a : Fin 24 → ℤ} (ha : a ∈ mclType3b) :
    a 0 = -1 ∧ a 1 = 1 := by
  obtain ⟨c, hc, rfl⟩ := mem_mclType3b.mp ha
  obtain ⟨_, _, hc0, hc1, _⟩ := mem_octadSet.mp hc
  simp only [boolToZMod2, Bool.false_eq_true, ↓reduceIte] at hc0 hc1
  simp only [TauCeti.leechOddVector_apply, hc0, hc1, zmod2_val_one, ZMod.val_zero]
  norm_num

private lemma card_mclIntVecs : mclIntVecs.card = 275 := by
  classical
  have hd12 : Disjoint mclType1 mclType2a := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have := coord0_mclType1 h1; have := coord0_mclType2a h2; omega
  have hd12_2b : Disjoint (mclType1 ∪ mclType2a) mclType2b := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have h2' := coord0_mclType2b h2
    rcases Finset.mem_union.mp h1 with h | h
    · have := coord0_mclType1 h; omega
    · have := coord0_mclType2a h; omega
  have hd122b_3a : Disjoint (mclType1 ∪ mclType2a ∪ mclType2b) mclType3a := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have h2' := (coord01_mclType3a h2).1
    rcases Finset.mem_union.mp h1 with h1' | h
    · rcases Finset.mem_union.mp h1' with h | h
      · have := coord0_mclType1 h; omega
      · have := coord0_mclType2a h; omega
    · have := coord0_mclType2b h; omega
  have hd_3b : Disjoint (mclType1 ∪ mclType2a ∪ mclType2b ∪ mclType3a) mclType3b := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have h2' := coord01_mclType3b h2
    rcases Finset.mem_union.mp h1 with h1' | h
    · rcases Finset.mem_union.mp h1' with h1'' | h
      · rcases Finset.mem_union.mp h1'' with h | h
        · have := coord0_mclType1 h; omega
        · have := coord0_mclType2a h; omega
      · have := coord0_mclType2b h; omega
    · have h3a := coord01_mclType3a h; omega
  rw [mclIntVecs, Finset.card_union_of_disjoint hd_3b, Finset.card_union_of_disjoint hd122b_3a,
    Finset.card_union_of_disjoint hd12_2b, Finset.card_union_of_disjoint hd12,
    card_mclType1, card_mclType2a, card_mclType2b, card_mclType3a, card_mclType3b]

private def halfVec (a : Fin 24 → ℤ) : Fin 24 → ℚ := fun k ↦ (a k : ℚ) / 2

private lemma dotProduct_self_eq_sum_sq (a : Fin 24 → ℤ) : a ⬝ᵥ a = ∑ k : Fin 24, a k ^ 2 := by
  simp only [dotProduct, sq]

private lemma sum_leechPairVector_01 :
    ∑ k : Fin 24, TauCeti.leechPairVector 0 1 (-1) 1 k = 0 := by
  simp only [TauCeti.leechPairVector_apply, Units.val_neg, Units.val_one, mul_neg, mul_one]
  decide

private lemma sum_leechPairVector_02 :
    ∑ k : Fin 24, TauCeti.leechPairVector 0 2 (-1) 1 k = 0 := by
  simp only [TauCeti.leechPairVector_apply, Units.val_neg, Units.val_one, mul_neg, mul_one]
  decide

private lemma mclIntVecs_props {a : Fin 24 → ℤ} (ha : a ∈ mclIntVecs) :
    halfVec a ∈ TauCeti.leechLattice.carrier ∧
      a ⬝ᵥ a = 32 ∧ a ⬝ᵥ mclU = 16 ∧ a ⬝ᵥ mclV = 16 := by
  classical
  simp only [mclIntVecs, Finset.mem_union] at ha
  rcases ha with (((h1 | h2a) | h2b) | h3a) | h3b
  · simp only [mclType1, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl
    · have hm := TauCeti.leechPairVector_mem (i := 0) (j := 1) (by decide) (-1) 1
      refine ⟨hm.1, by rw [dotProduct_self_eq_sum_sq]; exact hm.2, ?_, ?_⟩
      · rw [dotProduct_mclU]; simp
      · rw [dotProduct_mclV, sum_leechPairVector_01]; simp
    · have hm := TauCeti.leechPairVector_mem (i := 0) (j := 2) (by decide) (-1) 1
      refine ⟨hm.1, by rw [dotProduct_self_eq_sum_sq]; exact hm.2, ?_, ?_⟩
      · rw [dotProduct_mclU]; simp
      · rw [dotProduct_mclV, sum_leechPairVector_02]; simp
  · obtain ⟨c, hc, rfl⟩ := mem_mclType2a.mp h2a
    obtain ⟨hcode, hnorm, hc0, hc1, hc2⟩ := mem_octadSet.mp hc
    simp only [boolToZMod2, Bool.false_eq_true, ↓reduceIte] at hc0 hc1 hc2
    have hm := TauCeti.leechOctadVector_mem (c := c) (d := 0) hcode hnorm
      (fun _ _ ↦ rfl) (by simp [hammingNorm])
    refine ⟨hm.1, by rw [dotProduct_self_eq_sum_sq]; exact hm.2, ?_, ?_⟩
    · rw [dotProduct_mclU]
      simp only [TauCeti.leechOctadVector_apply, hc1, hc2, zmod2_val_one, Pi.zero_apply,
        ZMod.val_zero]
      norm_num
    · rw [dotProduct_mclV]
      have hsum : ∑ k : Fin 24, TauCeti.leechOctadVector c 0 k = 16 := by
        have hterm : ∀ k : Fin 24, TauCeti.leechOctadVector c 0 k = 2 * ((c k).val : ℤ) :=
          fun k ↦ by simp
        simp_rw [hterm, ← Finset.mul_sum, sum_zmod2_val_eq_hammingNorm, hnorm]
        norm_num
      rw [hsum]; simp [hc0]
  · obtain ⟨⟨c, j⟩, hp, rfl⟩ := mem_mclType2b.mp h2b
    obtain ⟨hc, hcj, hj0, hj1, hj2⟩ := mem_mclType2bIdx.mp hp
    dsimp only at hc hcj hj0 hj1 hj2
    obtain ⟨hcode, hnorm, hc0, hc1, hc2⟩ := mem_octadSet.mp hc
    simp only [boolToZMod2, ↓reduceIte] at hc0 hc1 hc2
    set d : Fin 24 → ZMod 2 := Pi.single 0 1 + Pi.single j 1
    have hdc : ∀ k, c k = 0 → d k = 0 := fun k hck ↦ by
      have hk0 : k ≠ 0 := fun h ↦ by subst h; simp [hc0] at hck
      have hkj : k ≠ j := fun h ↦ by subst h; simp [hcj] at hck
      simp [d, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hkj]
    have hd_norm : hammingNorm d = 2 := by
      have hsupp : (Finset.univ.filter fun k : Fin 24 ↦ d k ≠ 0) = {0, j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hk0 : k = 0
        · subst hk0; simp [d, Pi.single_eq_of_ne (Ne.symm hj0)]
        · by_cases hkj : k = j
          · subst hkj; simp [d, Pi.single_eq_of_ne hj0]
          · simp [d, hk0, hkj]
      rw [hammingNorm, hsupp, Finset.card_pair (Ne.symm hj0)]
    have hm := TauCeti.leechOctadVector_mem hcode hnorm hdc ⟨1, by omega⟩
    refine ⟨hm.1, by rw [dotProduct_self_eq_sum_sq]; exact hm.2, ?_, ?_⟩
    · rw [dotProduct_mclU]
      have hd1 : d 1 = 0 := by simp [d, Pi.single_eq_of_ne (Ne.symm hj1)]
      have hd2 : d 2 = 0 := by simp [d, Pi.single_eq_of_ne (Ne.symm hj2)]
      simp only [TauCeti.leechOctadVector_apply, hc1, hc2, hd1, hd2, zmod2_val_one, ZMod.val_zero]
      norm_num
    · rw [dotProduct_mclV]
      have hd0 : d 0 = 1 := by simp [d, Pi.single_eq_of_ne (Ne.symm hj0)]
      have hdj : d j = 1 := by simp [d, Pi.single_eq_of_ne hj0]
      have hterm : ∀ k : Fin 24, TauCeti.leechOctadVector c d k =
          2 * ((c k).val : ℤ) + (if k = 0 then -4 else 0) + (if k = j then -4 else 0) :=
        fun k ↦ by
          by_cases hk0 : k = 0
          · subst hk0
            simp only [TauCeti.leechOctadVector_apply, hc0, hd0, zmod2_val_one, ↓reduceIte,
              Ne.symm hj0]
            norm_num
          · by_cases hkj : k = j
            · subst hkj
              simp only [TauCeti.leechOctadVector_apply, hcj, hdj, zmod2_val_one, hk0, ↓reduceIte]
              norm_num
            · have hdk : d k = 0 := by simp [d, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hkj]
              simp [TauCeti.leechOctadVector_apply, hdk, hk0, hkj]
      have hsum : ∑ k : Fin 24, TauCeti.leechOctadVector c d k = 8 := by
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zmod2_val_eq_hammingNorm,
          hnorm]
        simp
      rw [hsum]
      simp only [TauCeti.leechOctadVector_apply, hc0, hd0, zmod2_val_one]
      norm_num
  · obtain ⟨c, hc, rfl⟩ := mem_mclType3a.mp h3a
    obtain ⟨hcode, hnorm, hc0, hc1, hc2⟩ := mem_octadSet.mp hc
    simp only [boolToZMod2, Bool.false_eq_true, ↓reduceIte] at hc0 hc1 hc2
    have hm := TauCeti.leechOddVector_mem hcode 1
    refine ⟨hm.1, by rw [dotProduct_self_eq_sum_sq]; exact hm.2, ?_, ?_⟩
    · rw [dotProduct_mclU]
      simp only [TauCeti.leechOddVector_apply, hc1, hc2, zmod2_val_one, ZMod.val_zero]
      norm_num
    · rw [dotProduct_mclV]
      have hterm : ∀ k : Fin 24, TauCeti.leechOddVector c 1 k =
          (1 - 2 * ((c k).val : ℤ)) + (if k = 1 then 4 else 0) := fun k ↦ by
        by_cases hk1 : k = 1
        · subst hk1
          simp only [TauCeti.leechOddVector_apply, hc1, zmod2_val_one, ↓reduceIte]
          norm_num
        · simp [hk1]
      have hsum : ∑ k : Fin 24, TauCeti.leechOddVector c 1 k = 12 := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_zmod2_val_eq_hammingNorm, hnorm]
        simp
      rw [hsum]
      simp only [TauCeti.leechOddVector_apply, hc0, zmod2_val_one]
      norm_num
  · obtain ⟨c, hc, rfl⟩ := mem_mclType3b.mp h3b
    obtain ⟨hcode, hnorm, hc0, hc1, hc2⟩ := mem_octadSet.mp hc
    simp only [boolToZMod2, Bool.false_eq_true, ↓reduceIte] at hc0 hc1 hc2
    have hm := TauCeti.leechOddVector_mem hcode 2
    refine ⟨hm.1, by rw [dotProduct_self_eq_sum_sq]; exact hm.2, ?_, ?_⟩
    · rw [dotProduct_mclU]
      simp only [TauCeti.leechOddVector_apply, hc1, hc2, zmod2_val_one, ZMod.val_zero]
      norm_num
    · rw [dotProduct_mclV]
      have hterm : ∀ k : Fin 24, TauCeti.leechOddVector c 2 k =
          (1 - 2 * ((c k).val : ℤ)) + (if k = 2 then 4 else 0) := fun k ↦ by
        by_cases hk2 : k = 2
        · subst hk2
          simp only [TauCeti.leechOddVector_apply, hc2, zmod2_val_one, ↓reduceIte]
          norm_num
        · simp [hk2]
      have hsum : ∑ k : Fin 24, TauCeti.leechOddVector c 2 k = 12 := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_zmod2_val_eq_hammingNorm, hnorm]
        simp
      rw [hsum]
      simp only [TauCeti.leechOddVector_apply, hc0, zmod2_val_one]
      norm_num

/-! ### 3. Leech-Minimum Proof that Distinct Pairs Have Dot Product in $\{8, 16\}$ -/

private lemma leechLattice_form_halfVec (a b : Fin 24 → ℤ) :
    TauCeti.leechLattice.form (halfVec a) (halfVec b) = ((a ⬝ᵥ b : ℤ) : ℚ) / 8 := by
  rw [TauCeti.leechLattice_form, TauCeti.ConstructionA.form_apply]
  simp only [halfVec, dotProduct, Int.cast_sum, Int.cast_mul, Nat.cast_ofNat]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma halfVec_sub (a b : Fin 24 → ℤ) : halfVec (a - b) = halfVec a - halfVec b := by
  funext k; simp only [halfVec, Pi.sub_apply, Int.cast_sub]; ring

private lemma halfVec_add (a b : Fin 24 → ℤ) : halfVec (a + b) = halfVec a + halfVec b := by
  funext k; simp only [halfVec, Pi.add_apply, Int.cast_add]; ring

private lemma halfVec_injective : Function.Injective halfVec := by
  intro a b h
  funext k
  have hk := congrFun h k
  simp only [halfVec] at hk
  have : (a k : ℚ) = (b k : ℚ) := by linarith
  exact_mod_cast this

private lemma mclIntVecs_dotProduct_mem {a b : Fin 24 → ℤ} (ha : a ∈ mclIntVecs)
    (hb : b ∈ mclIntVecs) (hab : a ≠ b) : a ⬝ᵥ b = 8 ∨ a ⬝ᵥ b = 16 := by
  obtain ⟨ha_mem, haa, hau, hav⟩ := mclIntVecs_props ha
  obtain ⟨hb_mem, hbb, hbu, hbv⟩ := mclIntVecs_props hb
  have hu_mem : halfVec mclU ∈ TauCeti.leechLattice.carrier :=
    (TauCeti.leechPairVector_mem (i := 1) (j := 2) (by decide) 1 1).1
  have hv_mem : halfVec mclV ∈ TauCeti.leechLattice.carrier :=
    (TauCeti.leechOddVector_mem (c := 0) (Submodule.zero_mem _) 0).1
  let xa : TauCeti.leechLattice := ⟨halfVec a, ha_mem⟩
  let xb : TauCeti.leechLattice := ⟨halfVec b, hb_mem⟩
  set z : ℤ := TauCeti.leechLattice.integralForm xa xb
  have hz_rat : (z : ℚ) = ((a ⬝ᵥ b : ℤ) : ℚ) / 8 := by
    rw [TauCeti.IntegralLattice.integralForm_cast]
    exact leechLattice_form_halfVec a b
  have hz_int : a ⬝ᵥ b = 8 * z := by
    have : ((a ⬝ᵥ b : ℤ) : ℚ) = ((8 * z : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hsub_mem : halfVec a - halfVec b ∈ TauCeti.leechLattice.carrier :=
    TauCeti.leechLattice.carrier.sub_mem ha_mem hb_mem
  have hsub_ne : halfVec a - halfVec b ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (halfVec_injective h))
  have hsub_ge : 4 ≤ TauCeti.leechLattice.norm (halfVec a - halfVec b) :=
    TauCeti.four_le_norm_leechLattice hsub_mem hsub_ne
  have hsub_norm : TauCeti.leechLattice.norm (halfVec a - halfVec b) = 8 - 2 * (z : ℚ) := by
    rw [TauCeti.IntegralLattice.norm_sub, TauCeti.IntegralLattice.norm_apply,
      TauCeti.IntegralLattice.norm_apply, leechLattice_form_halfVec, leechLattice_form_halfVec,
      leechLattice_form_halfVec, haa, hbb, hz_int]
    push_cast; ring
  have hz_le : z ≤ 2 := by
    have : (z : ℚ) ≤ 2 := by linarith
    exact_mod_cast this
  set w : Fin 24 → ℤ := a + b - mclU - mclV
  have hw_eq : halfVec w = halfVec a + halfVec b - halfVec mclU - halfVec mclV := by
    simp only [w, halfVec_sub, halfVec_add]
  have hw_mem : halfVec w ∈ TauCeti.leechLattice.carrier := by
    rw [hw_eq]
    exact TauCeti.leechLattice.carrier.sub_mem
      (TauCeti.leechLattice.carrier.sub_mem
        (TauCeti.leechLattice.carrier.add_mem ha_mem hb_mem) hu_mem) hv_mem
  have hw_ne : halfVec w ≠ 0 := by
    intro h0
    have hwu : w ⬝ᵥ mclU = -8 := by
      simp only [w, sub_dotProduct, add_dotProduct, hau, hbu, mclU_dot_mclU, dotProduct_comm mclV,
        mclU_dot_mclV]
      ring
    have hf := leechLattice_form_halfVec w mclU
    rw [h0, map_zero, LinearMap.zero_apply, hwu] at hf
    norm_num at hf
  have hw_ge : 4 ≤ TauCeti.leechLattice.norm (halfVec w) :=
    TauCeti.four_le_norm_leechLattice hw_mem hw_ne
  have hw_dot : w ⬝ᵥ w = 16 + 2 * (a ⬝ᵥ b) := by
    simp only [w, sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add,
      haa, hbb, hau, hav, hbu, hbv, mclU_dot_mclU, mclV_dot_mclV, mclU_dot_mclV,
      dotProduct_comm b a, dotProduct_comm mclU a, dotProduct_comm mclV a,
      dotProduct_comm mclU b, dotProduct_comm mclV b, dotProduct_comm mclV mclU]
    ring
  have hw_norm : TauCeti.leechLattice.norm (halfVec w) = 2 + 2 * (z : ℚ) := by
    rw [TauCeti.IntegralLattice.norm_apply, leechLattice_form_halfVec, hw_dot, hz_int]
    push_cast; ring
  have hz_ge : 1 ≤ z := by
    have : (1 : ℚ) ≤ (z : ℚ) := by linarith
    exact_mod_cast this
  have hcases : z = 1 ∨ z = 2 := by omega
  rcases hcases with hz | hz
  · left; omega
  · right; omega

private lemma exists_mclIntVecs_dotProduct_16 :
    ∃ a ∈ mclIntVecs, ∃ b ∈ mclIntVecs, a ≠ b ∧ a ⬝ᵥ b = 16 := by
  classical
  let a := TauCeti.leechPairVector 0 1 (-1) 1
  let b := TauCeti.leechPairVector 0 2 (-1) 1
  have ha : a ∈ mclIntVecs := by
    simp only [mclIntVecs, Finset.mem_union, mclType1, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
  have hb : b ∈ mclIntVecs := by
    simp only [mclIntVecs, Finset.mem_union, mclType1, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro h; have h1 := congrFun h 1; simp [a, b] at h1
  · simp only [dotProduct, a, b, TauCeti.leechPairVector_apply, Units.val_neg, Units.val_one,
      mul_neg, mul_one]
    decide

private lemma exists_mclIntVecs_dotProduct_8 :
    ∃ a ∈ mclIntVecs, ∃ b ∈ mclIntVecs, a ≠ b ∧ a ⬝ᵥ b = 8 := by
  classical
  have h3b_ne : mclType3b.Nonempty := Finset.card_pos.mp (by rw [card_mclType3b]; omega)
  obtain ⟨b, hb3b⟩ := h3b_ne
  let a := TauCeti.leechPairVector 0 1 (-1) 1
  have ha : a ∈ mclIntVecs := by
    simp only [mclIntVecs, Finset.mem_union, mclType1, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
  have hb : b ∈ mclIntVecs := by
    simp only [mclIntVecs, Finset.mem_union]; exact Or.inr hb3b
  have hb01 := coord01_mclType3b hb3b
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; simp [a, hb01.1] at h0
  · simp only [dotProduct, a, TauCeti.leechPairVector_apply, Units.val_neg, Units.val_one,
      mul_neg, mul_one]
    have hterm : ∀ k : Fin 24, (if k = 0 then (-4 : ℤ) else if k = 1 then 4 else 0) * b k =
        (if k = 0 then -4 * b 0 else 0) + (if k = 1 then 4 * b 1 else 0) := fun k ↦ by
      by_cases h0 : k = 0
      · subst h0; simp
      · by_cases h1 : k = 1
        · subst h1; simp
        · simp [h0, h1]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp [hb01.1, hb01.2]

/-! ### 4. Orthogonal Projection to $W = \mathrm{span}(u, v)^\perp \cong \mathbb{R}^{22}$ -/

private def intToE24 (a : Fin 24 → ℤ) : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 fun k ↦ (a k : ℝ)

private lemma inner_intToE24 (a b : Fin 24 → ℤ) :
    ⟪intToE24 a, intToE24 b⟫_ℝ = ((a ⬝ᵥ b : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [intToE24, RCLike.inner_apply, conj_trivial, dotProduct, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private def mclPlane : Submodule ℝ (EuclideanSpace ℝ (Fin 24)) :=
  Submodule.span ℝ (Set.range ![intToE24 mclU, intToE24 mclV])

private def mclSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 24)) :=
  mclPlaneᗮ

private lemma linearIndependent_mclUV :
    LinearIndependent ℝ ![intToE24 mclU, intToE24 mclV] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • intToE24 mclU + g 1 • intToE24 mclV = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hu := congrArg (fun x ↦ ⟪x, intToE24 mclU⟫_ℝ) hsum
  have hv := congrArg (fun x ↦ ⟪x, intToE24 mclV⟫_ℝ) hsum
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, inner_intToE24,
    mclU_dot_mclU, mclV_dot_mclV, mclU_dot_mclV, dotProduct_comm mclV mclU] at hu hv
  have hg0 : g 0 = 0 := by norm_num at hu hv; linarith
  have hg1 : g 1 = 0 := by norm_num at hu hv; linarith
  intro i
  fin_cases i <;> assumption

private lemma finrank_mclSubspace : Module.finrank ℝ mclSubspace = 22 := by
  have hP : Module.finrank ℝ mclPlane = 2 := by
    rw [mclPlane, finrank_span_eq_card linearIndependent_mclUV, Fintype.card_fin]
  have hadd := Submodule.finrank_add_finrank_orthogonal mclPlane
  rw [finrank_euclideanSpace_fin] at hadd
  change Module.finrank ℝ mclPlane + Module.finrank ℝ mclSubspace = 24 at hadd
  omega

private def mclIso : mclSubspace ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 22) :=
  ((stdOrthonormalBasis ℝ mclSubspace).reindex (finCongr finrank_mclSubspace)).repr

private def projVec (a : Fin 24 → ℤ) : EuclideanSpace ℝ (Fin 24) :=
  intToE24 a - (2 / 5 : ℝ) • (intToE24 mclU + intToE24 mclV)

private lemma projVec_mem_mclSubspace {a : Fin 24 → ℤ} (ha : a ∈ mclIntVecs) :
    projVec a ∈ mclSubspace := by
  obtain ⟨_, _, hau, hav⟩ := mclIntVecs_props ha
  rw [mclSubspace, Submodule.mem_orthogonal]
  intro w hw
  rw [mclPlane] at hw
  refine Submodule.span_induction (p := fun w _ ↦ ⟪w, projVec a⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
    (fun r _ _ h1 ↦ by rw [real_inner_smul_left, h1, mul_zero]) hw
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · change ⟪intToE24 mclU, projVec a⟫_ℝ = 0
    rw [projVec, inner_sub_right, real_inner_smul_right, inner_add_right, inner_intToE24,
      inner_intToE24, inner_intToE24, dotProduct_comm mclU a, hau, mclU_dot_mclU, mclU_dot_mclV]
    norm_num
  · change ⟪intToE24 mclV, projVec a⟫_ℝ = 0
    rw [projVec, inner_sub_right, real_inner_smul_right, inner_add_right, inner_intToE24,
      inner_intToE24, inner_intToE24, dotProduct_comm mclV a, hav, dotProduct_comm mclV mclU,
      mclU_dot_mclV, mclV_dot_mclV]
    norm_num

private lemma inner_projVec {a b : Fin 24 → ℤ} (ha : a ∈ mclIntVecs) (hb : b ∈ mclIntVecs) :
    ⟪projVec a, projVec b⟫_ℝ = ((a ⬝ᵥ b : ℤ) : ℝ) - 64 / 5 := by
  obtain ⟨_, _, hau, hav⟩ := mclIntVecs_props ha
  obtain ⟨_, _, hbu, hbv⟩ := mclIntVecs_props hb
  simp only [projVec, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_intToE24, hau, hav,
    dotProduct_comm mclU b, dotProduct_comm mclV b, hbu, hbv, mclU_dot_mclU, mclV_dot_mclV,
    mclU_dot_mclV, dotProduct_comm mclV mclU]
  norm_num

private def unitProj (a : Fin 24 → ℤ) (ha : a ∈ mclIntVecs) : mclSubspace :=
  ⟨Real.sqrt (5 / 96 : ℝ) • projVec a, mclSubspace.smul_mem _ (projVec_mem_mclSubspace ha)⟩

private lemma inner_unitProj {a b : Fin 24 → ℤ} (ha : a ∈ mclIntVecs) (hb : b ∈ mclIntVecs) :
    ⟪unitProj a ha, unitProj b hb⟫_ℝ = (5 * ((a ⬝ᵥ b : ℤ) : ℝ) - 64) / 96 := by
  change ⟪Real.sqrt (5 / 96 : ℝ) • projVec a, Real.sqrt (5 / 96 : ℝ) • projVec b⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (by norm_num), inner_projVec ha hb]
  ring

private lemma norm_unitProj {a : Fin 24 → ℤ} (ha : a ∈ mclIntVecs) : ‖unitProj a ha‖ = 1 := by
  have hsq : ‖unitProj a ha‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitProj ha ha, (mclIntVecs_props ha).2.1]
    norm_num
  nlinarith [norm_nonneg (unitProj a ha)]

private def mclPoint (a : Fin 24 → ℤ) (ha : a ∈ mclIntVecs) : EuclideanSphere 22 :=
  ⟨mclIso (unitProj a ha), mem_sphere_zero_iff_norm.mpr
    (by rw [mclIso.norm_map]; exact norm_unitProj ha)⟩

private lemma inner_mclPoint {a b : Fin 24 → ℤ} (ha : a ∈ mclIntVecs) (hb : b ∈ mclIntVecs) :
    ⟪(mclPoint a ha : EuclideanSpace ℝ (Fin 22)),
      (mclPoint b hb : EuclideanSpace ℝ (Fin 22))⟫_ℝ = (5 * ((a ⬝ᵥ b : ℤ) : ℝ) - 64) / 96 := by
  change ⟪mclIso (unitProj a ha), mclIso (unitProj b hb)⟫_ℝ = _
  rw [mclIso.inner_map_map, inner_unitProj ha hb]

/-- The $275$-point McLaughlin configuration $\overline{\omega}_{275} \subset S^{21}$, obtained
by projecting the $275$ Leech lattice minimal vectors with inner product $2$ against two fixed
minimal vectors of inner product $1$ onto their $22$-dimensional orthogonal complement and
normalizing to unit norm. -/
def mclaughlin275 : Finset (EuclideanSphere 22) := by
  classical
  exact mclIntVecs.attach.image fun p ↦ mclPoint p.1 p.2

/-- The McLaughlin configuration $\overline{\omega}_{275}$ has cardinality $275$. -/
theorem card_mclaughlin275 : mclaughlin275.card = 275 := by
  classical
  rw [mclaughlin275, Finset.card_image_of_injective, Finset.card_attach, card_mclIntVecs]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  by_contra hne
  have hab : a ≠ b := fun h' ↦ hne (Subtype.ext h')
  have h1 : ⟪(mclPoint a ha : EuclideanSpace ℝ (Fin 22)),
      (mclPoint b hb : EuclideanSpace ℝ (Fin 22))⟫_ℝ = 1 :=
    (inner_eq_one_iff _ _).mpr h
  rw [inner_mclPoint ha hb] at h1
  rcases mclIntVecs_dotProduct_mem ha hb hab with hd | hd <;> rw [hd] at h1 <;> norm_num at h1

private lemma inner_mclaughlin275_of_ne {x y : EuclideanSphere 22} (hx : x ∈ mclaughlin275)
    (hy : y ∈ mclaughlin275) (hxy : x ≠ y) :
    ⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ = -1 / 4 ∨
      ⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ = 1 / 6 := by
  classical
  simp only [mclaughlin275, Finset.mem_image, Finset.mem_attach, true_and] at hx hy
  obtain ⟨⟨a, ha⟩, rfl⟩ := hx
  obtain ⟨⟨b, hb⟩, rfl⟩ := hy
  have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
  rw [inner_mclPoint ha hb]
  rcases mclIntVecs_dotProduct_mem ha hb hab with hd | hd
  · left; rw [hd]; norm_num
  · right; rw [hd]; norm_num

/-- The off-diagonal dot products of $\overline{\omega}_{275}$ on $S^{21}$ are precisely
$\{-1/4, 1/6\}$. -/
theorem offDiagDotProducts_mclaughlin275 :
    offDiagDotProducts mclaughlin275 = {-1 / 4, 1 / 6} := by
  classical
  ext t
  rw [mem_offDiagDotProducts, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact inner_mclaughlin275_of_ne hx hy hxy
  · rintro (rfl | rfl)
    · obtain ⟨a, ha, b, hb, _, hdot⟩ := exists_mclIntVecs_dotProduct_8
      refine ⟨mclPoint a ha, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩,
        mclPoint b hb, Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩, ?_, ?_⟩
      · intro hEq
        have h1 := (inner_eq_one_iff _ _).mpr hEq
        rw [inner_mclPoint ha hb, hdot] at h1; norm_num at h1
      · rw [inner_mclPoint ha hb, hdot]; norm_num
    · obtain ⟨a, ha, b, hb, _, hdot⟩ := exists_mclIntVecs_dotProduct_16
      refine ⟨mclPoint a ha, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩,
        mclPoint b hb, Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩, ?_, ?_⟩
      · intro hEq
        have h1 := (inner_eq_one_iff _ _).mpr hEq
        rw [inner_mclPoint ha hb, hdot] at h1; norm_num at h1
      · rw [inner_mclPoint ha hb, hdot]; norm_num

/-! ### 5. Delsarte Tightness Proof that $\overline{\omega}_{275}$ Is a Spherical $4$-Design -/

private lemma annihilator_gegenbauer_expansion (t : ℝ) :
    (t + 1 / 4) ^ 2 * (t - 1 / 6) ^ 2 =
      (25 / 6336) * (sphericalGegenbauerPoly ℝ 22 0).eval t +
      (1 / 72) * (sphericalGegenbauerPoly ℝ 22 1).eval t +
      (2023 / 13728) * (sphericalGegenbauerPoly ℝ 22 2).eval t +
      (7 / 48) * (sphericalGegenbauerPoly ℝ 22 3).eval t +
      (161 / 208) * (sphericalGegenbauerPoly ℝ 22 4).eval t := by
  simp only [sphericalGegenbauerPoly_zero, sphericalGegenbauerPoly_one, eval_one, eval_X,
    eval_sphericalGegenbauerPoly_two (d := 21) (by omega),
    eval_sphericalGegenbauerPoly_three (d := 21) (by omega),
    eval_sphericalGegenbauerPoly_four (d := 21) (by omega)]
  norm_num; ring

private lemma sum_gegenbauer_mclaughlin275_nonneg (k : ℕ) :
    0 ≤ ∑ x ∈ mclaughlin275, ∑ y ∈ mclaughlin275,
      (sphericalGegenbauerPoly ℝ 22 k).eval
        ⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ := by
  have h := InnerProductSpace.sum_sphericalGegenbauerPoly_nonneg
    (E := EuclideanSpace ℝ (Fin 22)) (by rw [finrank_euclideanSpace_fin]; omega) k mclaughlin275
    (fun _ ↦ (1 : ℝ)) (fun x ↦ (x : EuclideanSpace ℝ (Fin 22)))
    (fun x _ ↦ mem_sphere_zero_iff_norm.mp x.2)
  simpa only [finrank_euclideanSpace_fin, one_mul] using h

private lemma sum_annihilator_eq_of_offDiag {ω : Finset (EuclideanSphere 22)}
    (hcard : ω.card = 275)
    (hoff : ∀ x ∈ ω, ∀ y ∈ ω, x ≠ y →
      ⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ = -1 / 4 ∨
        ⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ = 1 / 6) :
    ∑ x ∈ ω, ∑ y ∈ ω,
      (⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ + 1 / 4) ^ 2 *
      (⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ - 1 / 6) ^ 2 =
      (275 : ℝ) * (625 / 576) := by
  have hrow : ∀ x ∈ ω,
      ∑ y ∈ ω,
        (⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ + 1 / 4) ^ 2 *
        (⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ - 1 / 6) ^ 2 =
        625 / 576 := fun x hx ↦ by
    rw [Finset.sum_eq_single x]
    · rw [(inner_eq_one_iff x x).mpr rfl]; norm_num
    · intro y hy hyx
      rcases hoff x hx y hy (Ne.symm hyx) with h | h <;> rw [h] <;> norm_num
    · intro hnx; exact absurd hx hnx
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcard]
  norm_num

/-- The McLaughlin configuration $\overline{\omega}_{275}$ is a spherical $4$-design on $S^{21}$. -/
theorem isSphericalDesignSet_mclaughlin275 : IsSphericalDesignSet 4 mclaughlin275 := by
  have hne : mclaughlin275.Nonempty := Finset.card_pos.mp (by rw [card_mclaughlin275]; omega)
  rw [isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (d := 21) (by omega) hne]
  let S : ℕ → ℝ := fun k ↦
    ∑ x ∈ mclaughlin275, ∑ y ∈ mclaughlin275,
      (sphericalGegenbauerPoly ℝ 22 k).eval
        ⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ
  have hS0 : S 0 = (275 : ℝ) * 275 := by
    simp only [S, sphericalGegenbauerPoly_zero, eval_one, Finset.sum_const, nsmul_eq_mul,
      card_mclaughlin275]
    norm_num
  have hdiag : ∑ x ∈ mclaughlin275, ∑ y ∈ mclaughlin275,
      (⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ + 1 / 4) ^ 2 *
      (⟪(x : EuclideanSpace ℝ (Fin 22)), (y : EuclideanSpace ℝ (Fin 22))⟫_ℝ - 1 / 6) ^ 2 =
      (275 : ℝ) * (625 / 576) :=
    sum_annihilator_eq_of_offDiag card_mclaughlin275
      (fun _ hx _ hy hxy ↦ inner_mclaughlin275_of_ne hx hy hxy)
  have hexp :
      (275 : ℝ) * (625 / 576) =
        (25 / 6336) * S 0 + (1 / 72) * S 1 + (2023 / 13728) * S 2 +
        (7 / 48) * S 3 + (161 / 208) * S 4 := by
    rw [← hdiag]
    simp_rw [annihilator_gegenbauer_expansion, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hS0] at hexp
  have hnn1 : 0 ≤ S 1 := sum_gegenbauer_mclaughlin275_nonneg 1
  have hnn2 : 0 ≤ S 2 := sum_gegenbauer_mclaughlin275_nonneg 2
  have hnn3 : 0 ≤ S 3 := sum_gegenbauer_mclaughlin275_nonneg 3
  have hnn4 : 0 ≤ S 4 := sum_gegenbauer_mclaughlin275_nonneg 4
  intro k hk1 hk4
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · change S 1 = 0; linarith
  · change S 2 = 0; linarith
  · change S 3 = 0; linarith
  · change S 4 = 0; linarith

/-! ### 6. Strongly $2$-Sharpness and Table 4, Row 8 Consequences -/

/-- The McLaughlin configuration $\overline{\omega}_{275}$ is strongly $2$-sharp on $S^{21}$. -/
theorem isStronglySharpConfig_mclaughlin275 : IsStronglySharpConfig 2 mclaughlin275 := by
  rw [isStronglySharpConfig_iff, isSharpConfig_iff]
  refine ⟨⟨by omega, isSphericalDesignSet_mclaughlin275.mono (by omega), ?_⟩,
    isSphericalDesignSet_mclaughlin275⟩
  rw [offDiagDotProducts_mclaughlin275, Finset.card_pair (by norm_num)]

/-- The McLaughlin configuration $\overline{\omega}_{275}$ is disjoint from its antipodal
configuration $-\overline{\omega}_{275}$. -/
theorem disjoint_mclaughlin275_antipodal :
    Disjoint mclaughlin275 (antipodalConfig mclaughlin275) :=
  disjoint_antipodalConfig_of_isStronglySharpConfig (d := 21) (by omega)
    isStronglySharpConfig_mclaughlin275

/-- **Table 4, Row 8 (existence of minima on $-\overline{\omega}_{275}$)**: for every potential
function $f$ differentiable up to order $2$ on $(0, 4)$ with concave $f'''$ on $(0, 4)$,
$p_f(\cdot, \overline{\omega}_{275})$ attains its absolute minimum over $S^{21}$ at every point of
$-\overline{\omega}_{275}$. -/
theorem sphericalPotential_le_mclaughlin275 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 3,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 3 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 22} (hy : y ∈ antipodalConfig mclaughlin275) (x : EuclideanSphere 22) :
    sphericalPotential f mclaughlin275 y ≤ sphericalPotential f mclaughlin275 x :=
  sphericalPotential_le_of_isStronglySharpConfig (d := 21) (m := 2) (by omega) hf hf_diff hf_conc
    isStronglySharpConfig_mclaughlin275 hy x

/-- **Table 4, Row 8 (strict uniqueness)**: when $f'''$ is strictly concave on $(0, 4)$, a point
$z \in S^{21}$ attains `minPotential f mclaughlin275` iff $z \in -\overline{\omega}_{275}$. -/
theorem eq_minPotential_iff_mem_antipodal_mclaughlin275 {f : ℝ → EReal}
    (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 3,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 3 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 22) :
    sphericalPotential f mclaughlin275 z = minPotential f mclaughlin275 ↔
      z ∈ antipodalConfig mclaughlin275 :=
  eq_minPotential_iff_mem_antipodalConfig_of_isStronglySharpConfig (d := 21) (m := 2) (by omega) hf
    hf_diff hf_sconc isStronglySharpConfig_mclaughlin275 z

/-- **Table 4, Row 8 (universal minima)**: every point of $-\overline{\omega}_{275}$ is a
universal minimum of $\overline{\omega}_{275}$ on $S^{21}$. -/
theorem isUniversalMinimum_mclaughlin275 {y : EuclideanSphere 22}
    (hy : y ∈ antipodalConfig mclaughlin275) : IsUniversalMinimum mclaughlin275 y :=
  isUniversalMinimum_of_isStronglySharpConfig (d := 21) (m := 2) (by omega)
    isStronglySharpConfig_mclaughlin275 hy

end

end Papers.arxiv_2212_04594

end
