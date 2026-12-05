module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, Benjamin Morine, "MWS and FWS
   Codes for Coordinate-Wise Weight Functions", arXiv:2207.08031 (v3),
   https://arxiv.org/abs/2207.08031. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08031.Defs

import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.FieldTheory.Finiteness
import TauCeti.InformationTheory.Hamming

/-!
# Lee Weight Alphabet Properties and Lee MWS Codes

This module formalizes Section 4 (Lee weight setup) and Subsection 4.1 (Lee MWS codes) of
Alderson–Morine (`arXiv:2207.08031v3`) under standard Lean axioms, building on the canonical Lee
metric carriers `ZMod.leeWeight`, `ZMod.maxElemLeeWeight`, `InformationTheory.Coding.leeNorm`,
`Set.leeMinDist`, and `Set.hammingMinDist_le_leeMinDist`.

## Main declarations

* `Papers.arxiv_2207_08031.zmodPos`, `zmodNeg`, `zmodPos_union_zmodNeg`:
  partition of `ZMod q \ {0}` into positive residues `{1, ..., ⌊q/2⌋}` and negative residues.
* `zmodPos_seven`, `zmodPos_eight`, `leeWeight_two_five_seven`, `leeWeight_two_six_eight`:
  Section 4 concrete examples for `ZMod 7` and `ZMod 8`.
* `elemWeightSet_leeWeight`, `maxElemWeight_leeWeight`, `leeWeight_eq_iff`,
  `lineMaxWeightCard_leeWeight`, `leeMinDist_eq_sInf_weightSet`:
  Lee alphabet weight set, maximum weight, collision criterion, `Δ = q / 2`, and distance bridge.
* `isMWS_leeWeight_iff`, `isMWS_leeWeight_two_iff` (`thm: defn for MWS Lee`),
  `leeNorm_eq_iff_eq_or_neg_of_isMWS`, `card_ge_of_isMWS_leeWeight` (Eq. (15)),
  `not_disjoint_support_of_isMWS_leeWeight` (`lem: disjoint support`),
  `finrank_le_ncard_support_of_isMWS_leeWeight`, `finrank_le_leeMinDist_of_isMWS_leeWeight`
  (`cor: supp at least k`), and `le_length_of_isMWS_leeWeight` (`lem: lb length of LMWS`).

## Source correspondence

* `CoordinatewiseRevisedSept23Arxiv.tex` (Section 4 & Subsection 4.1, lines 475–575, including the
  intersection-code / `d_L ≥ d_H` remark on lines 562–564).
-/

public section

open Finset Function Matrix Set TauCeti InformationTheory.Coding

namespace Papers.arxiv_2207_08031

/-! ### 1. Lee alphabet partition, examples, and 1-dimensional weight-set maximum -/

section LeeSetup

/-- Positive residues `Z_q^+ = {1, 2, ..., ⌊q / 2⌋}` in `ZMod q`. -/
def zmodPos (q : ℕ) : Set (ZMod q) :=
  {a : ZMod q | 1 ≤ a.val ∧ a.val ≤ q / 2}

/-- Definitional formula for `zmodPos`. -/
theorem zmodPos_def (q : ℕ) :
    zmodPos q = {a : ZMod q | 1 ≤ a.val ∧ a.val ≤ q / 2} := by rfl

/-- Membership characterization for `zmodPos`. -/
@[simp, grind =]
theorem mem_zmodPos {q : ℕ} {a : ZMod q} :
    a ∈ zmodPos q ↔ 1 ≤ a.val ∧ a.val ≤ q / 2 := by rfl

/-- Negative residues `Z_q^- = (Z_q \ {0}) \ Z_q^+` in `ZMod q`. -/
def zmodNeg (q : ℕ) : Set (ZMod q) :=
  {a : ZMod q | q / 2 < a.val}

/-- Definitional formula for `zmodNeg`. -/
theorem zmodNeg_def (q : ℕ) :
    zmodNeg q = {a : ZMod q | q / 2 < a.val} := by rfl

/-- Membership characterization for `zmodNeg`. -/
@[simp, grind =]
theorem mem_zmodNeg {q : ℕ} {a : ZMod q} :
    a ∈ zmodNeg q ↔ q / 2 < a.val := by rfl

/-- `zmodPos q` and `zmodNeg q` are disjoint. -/
theorem disjoint_zmodPos_zmodNeg (q : ℕ) : Disjoint (zmodPos q) (zmodNeg q) := by
  rw [Set.disjoint_left]
  intro a ha1 ha2
  rw [mem_zmodPos] at ha1
  rw [mem_zmodNeg] at ha2
  omega

/-- `zmodPos q` and `zmodNeg q` partition `{a : ZMod q | a ≠ 0}`. -/
theorem zmodPos_union_zmodNeg (q : ℕ) :
    zmodPos q ∪ zmodNeg q = {a : ZMod q | a ≠ 0} := by
  ext a
  simp only [Set.mem_union, mem_zmodPos, mem_zmodNeg, Set.mem_ofPred_eq]
  rw [ne_eq, ← ZMod.val_eq_zero a]
  omega

/-- Negation maps `zmodNeg q` into `zmodPos q` for `q ≠ 0`. -/
theorem neg_mem_zmodPos_of_mem_zmodNeg {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ∈ zmodNeg q) :
    -a ∈ zmodPos q := by
  rw [mem_zmodNeg] at ha
  have hlt : a.val < q := a.val_lt
  have ha0 : a ≠ 0 := by
    intro h0
    subst h0
    simp at ha
  have hneg : (-a).val = q - a.val := by
    rw [ZMod.neg_val]
    simp [ha0]
  rw [mem_zmodPos, hneg]
  omega

/-- Residues in `zmodPos q` have Lee weight equal to `a.val`. -/
theorem leeWeight_eq_val_of_mem_zmodPos {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ∈ zmodPos q) :
    ZMod.leeWeight a = a.val := by
  rw [mem_zmodPos] at ha
  have hlt : a.val < q := a.val_lt
  rw [ZMod.leeWeight_def]
  omega

/-- Residues in `zmodNeg q` have Lee weight equal to `q - a.val`. -/
theorem leeWeight_eq_sub_val_of_mem_zmodNeg {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ∈ zmodNeg q) :
    ZMod.leeWeight a = q - a.val := by
  rw [mem_zmodNeg] at ha
  have hlt : a.val < q := a.val_lt
  rw [ZMod.leeWeight_def]
  omega

/-- Cardinality of `zmodPos q` is `q / 2` for `q ≠ 0`. -/
theorem ncard_zmodPos (q : ℕ) [NeZero q] : (zmodPos q).ncard = q / 2 := by
  have himg : ZMod.val '' zmodPos q = Set.Icc 1 (q / 2) := by
    ext k
    simp only [Set.mem_image, mem_zmodPos, Set.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hk
      have hq : 0 < q := NeZero.pos q
      have hkq : k < q := by omega
      refine ⟨(k : ZMod q), ?_, ZMod.val_natCast_of_lt hkq⟩
      rw [ZMod.val_natCast_of_lt hkq]
      exact hk
  rw [← Set.ncard_image_of_injective (zmodPos q) (ZMod.val_injective q), himg]
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- Concrete Lee weight example: `zmodPos 7 = {1, 2, 3}`. -/
theorem zmodPos_seven : zmodPos 7 = {1, 2, 3} := by
  ext a
  simp only [mem_zmodPos, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hv : a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
    rcases hv with h | h | h
    · left; exact ZMod.val_injective 7 (h.trans (by decide))
    · right; left; exact ZMod.val_injective 7 (h.trans (by decide))
    · right; right; exact ZMod.val_injective 7 (h.trans (by decide))
  · rintro (rfl | rfl | rfl) <;> decide

/-- Concrete Lee weight example: `zmodPos 8 = {1, 2, 3, 4}`. -/
theorem zmodPos_eight : zmodPos 8 = {1, 2, 3, 4} := by
  ext a
  simp only [mem_zmodPos, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hv : a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by omega
    rcases hv with h | h | h | h
    · left; exact ZMod.val_injective 8 (h.trans (by decide))
    · right; left; exact ZMod.val_injective 8 (h.trans (by decide))
    · right; right; left; exact ZMod.val_injective 8 (h.trans (by decide))
    · right; right; right; exact ZMod.val_injective 8 (h.trans (by decide))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Concrete Lee weight example: in `ZMod 7`, `|2| = |5| = 2`. -/
theorem leeWeight_two_five_seven :
    ZMod.leeWeight (2 : ZMod 7) = 2 ∧ ZMod.leeWeight (5 : ZMod 7) = 2 := by
  constructor <;> rw [ZMod.leeWeight_def] <;> decide

/-- Concrete Lee weight example: in `ZMod 8`, `|2| = |6| = 2`. -/
theorem leeWeight_two_six_eight :
    ZMod.leeWeight (2 : ZMod 8) = 2 ∧ ZMod.leeWeight (6 : ZMod 8) = 2 := by
  constructor <;> rw [ZMod.leeWeight_def] <;> decide

/-- The nonzero Lee alphabet weight set is `{1, ..., q / 2}` for `q ≠ 0`. -/
theorem elemWeightSet_leeWeight (q : ℕ) [NeZero q] :
    elemWeightSet (ZMod.leeWeight (q := q)) = Set.Icc 1 (q / 2) := by
  ext d
  rw [mem_elemWeightSet, Set.mem_Icc]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨isCoordWeight_leeWeight.one_le ha, ZMod.leeWeight_le_maxElemLeeWeight a⟩
  · intro hd
    have hq : 0 < q := NeZero.pos q
    have hdq : d < q := by omega
    refine ⟨(d : ZMod q), ?_, ?_⟩
    · intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hdq, ZMod.val_zero] at hv
      omega
    · rw [ZMod.leeWeight_def, ZMod.val_natCast_of_lt hdq]
      omega

/-- Maximum nonzero element Lee weight is `q / 2` for `q ≠ 0`. -/
theorem maxElemWeight_leeWeight (q : ℕ) [NeZero q] :
    maxElemWeight (ZMod.leeWeight (q := q)) = q / 2 := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · have hq1 : q = 1 := by have := NeZero.pos q; omega
    subst hq1
    rw [maxElemWeight_def, elemWeightSet_leeWeight]
    simp
  · exact maxElemWeight_eq_of_elemWeightSet_eq_Icc (by omega) (elemWeightSet_leeWeight q)

/-- `maxElemWeight ZMod.leeWeight` agrees with `ZMod.maxElemLeeWeight` for `q ≠ 0`. -/
theorem maxElemWeight_leeWeight_eq_maxElemLeeWeight (q : ℕ) [NeZero q] :
    maxElemWeight (ZMod.leeWeight (q := q)) = ZMod.maxElemLeeWeight q := by
  rw [maxElemWeight_leeWeight, ZMod.maxElemLeeWeight_def]

/-- Two residues in `ZMod q` (`q ≠ 0`) have equal Lee weight iff they are equal or opposite. -/
theorem leeWeight_eq_iff {q : ℕ} [NeZero q] (a b : ZMod q) :
    ZMod.leeWeight a = ZMod.leeWeight b ↔ a = b ∨ a = -b := by
  rw [ZMod.leeWeight_def, ZMod.leeWeight_def,
    ← ZMod.valMinAbs_natAbs_eq_min a, ← ZMod.valMinAbs_natAbs_eq_min b]
  exact ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs

/-- Maximum weight-set cardinality `Δ` of a 1-dimensional subspace under Lee weight over `ZMod q`
is `1` when `q = 2` and `(q - 1) / 2` when `q` is an odd prime (equivalently `q / 2`). -/
theorem lineMaxWeightCard_leeWeight {q : ℕ} [Fact q.Prime] (k : ℕ) :
    lineMaxWeightCard (ZMod q) ZMod.leeWeight k = if q = 2 then 1 else (q - 1) / 2 := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := ⟨hprime.ne_zero⟩
  have hhalf : lineMaxWeightCard (ZMod q) ZMod.leeWeight k = q / 2 := by
    apply le_antisymm
    · rw [lineMaxWeightCard_def]
      refine csSup_le ⟨0, k, le_rfl, 0, ?_⟩ ?_
      · rw [Submodule.span_eq_bot.mpr (by simp), weightSet_bot, Set.ncard_empty]
      rintro d ⟨n, -, u, rfl⟩
      have himg : weightSet ZMod.leeWeight (Submodule.span (ZMod q) {u} : Set (Fin n → ZMod q)) ⊆
          (fun a : ZMod q ↦ leeNorm (a • u)) '' zmodPos q := by
        rintro w hw
        obtain ⟨c, hc, hc0, rfl⟩ := mem_weightSet.mp hw
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact hc0 (zero_smul (ZMod q) u)
        have ha_mem : a ∈ zmodPos q ∪ zmodNeg q := by
          rw [zmodPos_union_zmodNeg]
          exact ha0
        rcases ha_mem with ha | ha
        · exact ⟨a, ha, by rw [coordWeight_leeWeight]⟩
        · refine ⟨-a, neg_mem_zmodPos_of_mem_zmodNeg ha, ?_⟩
          dsimp only
          rw [neg_smul, leeNorm_neg, coordWeight_leeWeight]
      calc
        (weightSet ZMod.leeWeight (Submodule.span (ZMod q) {u} : Set (Fin n → ZMod q))).ncard
          ≤ ((fun a : ZMod q ↦ leeNorm (a • u)) '' zmodPos q).ncard :=
            Set.ncard_le_ncard himg (Set.toFinite _)
        _ ≤ (zmodPos q).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = q / 2 := ncard_zmodPos q
    · have hle := ncard_elemWeightSet_le_lineMaxWeightCard (F := ZMod q)
        (w := ZMod.leeWeight (q := q)) isCoordWeight_leeWeight.map_zero k
      rw [elemWeightSet_leeWeight, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hle
      simpa using hle
  rw [hhalf]
  rcases hprime.eq_two_or_odd with rfl | hodd
  · simp
  · have hne2 : q ≠ 2 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
    omega

/-- For an odd prime `q`, `lineMaxWeightCard (ZMod q) ZMod.leeWeight k = (q - 1) / 2`. -/
theorem lineMaxWeightCard_leeWeight_of_two_lt {q : ℕ} [Fact q.Prime] (hq : 2 < q) (k : ℕ) :
    lineMaxWeightCard (ZMod q) ZMod.leeWeight k = (q - 1) / 2 := by
  rw [lineMaxWeightCard_leeWeight, ite_eq_right_iff.mpr (by omega)]

/-- The Lee weight set of a code `C` is the set of `leeNorm` values of nonzero codewords. -/
theorem weightSet_leeWeight_eq {q : ℕ} {ι : Type*} [Fintype ι] (C : Set (ι → ZMod q)) :
    weightSet ZMod.leeWeight C = {d | ∃ c ∈ C, c ≠ 0 ∧ leeNorm c = d} := by
  ext d
  simp only [mem_weightSet, coordWeight_leeWeight, Set.mem_ofPred_eq]

/-- Minimum Lee distance of a linear code equals `sInf (weightSet ZMod.leeWeight C)`. -/
theorem leeMinDist_eq_sInf_weightSet {q : ℕ} {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod q) ι) :
    Set.leeMinDist (C : Set (ι → ZMod q)) =
      sInf (weightSet ZMod.leeWeight (C : Set (ι → ZMod q))) := by
  rw [← Submodule.coe_toAddSubgroup C, Set.leeMinDist_eq_sInf_leeNorm, weightSet_leeWeight_eq]
  rfl

end LeeSetup

/-! ### 2. Lee MWS Codes (Subsection 4.1) -/

section LeeMWS

private lemma odd_pow_sub_one_even {q : ℕ} (hq : q % 2 = 1) (k : ℕ) : 2 ∣ q ^ k - 1 := by
  have hodd : q ^ k % 2 = 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hq]
  have hge1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
  omega

private lemma pow_sub_one_div_mul_sub_one {q : ℕ} (hq : 1 < q) (k : ℕ) :
    ((q ^ k - 1) / (q - 1)) * (q - 1) = q ^ k - 1 := by
  rw [pow_sub_one_div_eq_geomSum hq k]
  have h := geom_sum_mul (q : ℤ) k
  have hq1 : (1 : ℤ) ≤ q := by omega
  have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
  zify [hq1, hqk1]
  exact h

private lemma pow_sub_one_div_mul_sub_one_div_two {q : ℕ} (hq : 2 < q) (hqodd : q % 2 = 1)
    (k : ℕ) :
    ((q ^ k - 1) / (q - 1)) * ((q - 1) / 2) = (q ^ k - 1) / 2 := by
  have hmul : ((q ^ k - 1) / (q - 1)) * (q - 1) = q ^ k - 1 :=
    pow_sub_one_div_mul_sub_one (by omega) k
  have hq1 : q - 1 = 2 * ((q - 1) / 2) := by omega
  have h2 : 2 * (((q ^ k - 1) / (q - 1)) * ((q - 1) / 2)) = q ^ k - 1 := by
    calc
      2 * (((q ^ k - 1) / (q - 1)) * ((q - 1) / 2))
        = ((q ^ k - 1) / (q - 1)) * (2 * ((q - 1) / 2)) := by ring
      _ = ((q ^ k - 1) / (q - 1)) * (q - 1) := by rw [← hq1]
      _ = q ^ k - 1 := hmul
  nth_rw 2 [← h2]
  rw [Nat.mul_div_right _ (by decide)]

/-- Lee-MWS spectrum characterization: for an odd prime `q`, a linear code `C` over `ZMod q` is
`L`-MWS if and only if `|w_L(C)| = (q^k - 1) / 2`. -/
theorem isMWS_leeWeight_iff {q : ℕ} [Fact q.Prime] (hq : 2 < q) {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod q) ι) :
    IsMWS ZMod.leeWeight C ↔
      (weightSet ZMod.leeWeight (C : Set (ι → ZMod q))).ncard =
        (q ^ Module.finrank (ZMod q) C - 1) / 2 := by
  have hprime : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by
    rcases hprime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  rw [isMWS_iff, ZMod.card, lineMaxWeightCard_leeWeight_of_two_lt hq,
    pow_sub_one_div_mul_sub_one_div_two hq hodd]

/-- For `q = 2`, a binary linear code `C` is `L`-MWS if and only if `|w_L(C)| = 2^k - 1`. -/
theorem isMWS_leeWeight_two_iff {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι) :
    IsMWS ZMod.leeWeight C ↔
      (weightSet ZMod.leeWeight (C : Set (ι → ZMod 2))).ncard =
        2 ^ Module.finrank (ZMod 2) C - 1 := by
  rw [isMWS_iff, ZMod.card, lineMaxWeightCard_leeWeight]
  simp

/-- In an `L`-MWS code over `ZMod q` (`q > 2` prime), two codewords have the same Lee weight
if and only if they agree up to sign. -/
theorem leeNorm_eq_iff_eq_or_neg_of_isMWS {q : ℕ} [Fact q.Prime] (hq : 2 < q) {ι : Type*}
    [Fintype ι] {C : LinearCode (ZMod q) ι} (hmws : IsMWS ZMod.leeWeight C)
    {u v : ι → ZMod q} (hu : u ∈ C) (hv : v ∈ C) :
    leeNorm u = leeNorm v ↔ u = v ∨ u = -v := by
  classical
  have hprime : q.Prime := Fact.out
  have : NeZero q := ⟨hprime.ne_zero⟩
  constructor
  · intro hnorm
    by_cases hu0 : u = 0
    · subst hu0
      rw [leeNorm_zero] at hnorm
      left
      exact (leeNorm_eq_zero_iff.mp hnorm.symm).symm
    by_cases hv0 : v = 0
    · subst hv0
      rw [leeNorm_zero] at hnorm
      left
      exact leeNorm_eq_zero_iff.mp hnorm
    by_contra hneq
    push Not at hneq
    rcases hneq with ⟨huv, hunegv⟩
    let _ : Fintype C := Fintype.ofFinite C
    let S : Finset C := Finset.univ.erase (0 : C)
    let f : C → ℕ := fun x ↦ leeNorm x.1
    have himg : (S.image f : Set ℕ) = weightSet ZMod.leeWeight (C : Set (ι → ZMod q)) := by
      ext d
      simp only [Finset.mem_coe, Finset.mem_image, S, Finset.mem_erase, Finset.mem_univ,
        and_true, mem_weightSet, coordWeight_leeWeight]
      constructor
      · rintro ⟨x, hx0, rfl⟩
        exact ⟨x.1, x.2, fun h ↦ hx0 (Subtype.ext h), rfl⟩
      · rintro ⟨c, hc, hc0, rfl⟩
        exact ⟨⟨c, hc⟩, fun h ↦ hc0 (congrArg Subtype.val h), rfl⟩
    have himg_card : (S.image f).card = (q ^ Module.finrank (ZMod q) C - 1) / 2 := by
      rw [← Set.ncard_coe_finset, himg]
      exact (isMWS_leeWeight_iff hq C).mp hmws
    have hS_card : S.card = q ^ Module.finrank (ZMod q) C - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Module.card_eq_pow_finrank (K := ZMod q) (V := C), ZMod.card]
    have htwo_ne : (2 : ZMod q) ≠ 0 := by
      intro h20
      have hval := congrArg ZMod.val h20
      rw [← Nat.cast_two, ZMod.val_natCast_of_lt hq, ZMod.val_zero] at hval
      omega
    have hne_neg : ∀ x : C, x ≠ 0 → x ≠ -x := by
      intro x hx0 hxeq
      apply hx0
      apply Subtype.ext
      have h2x : (2 : ZMod q) • x.1 = 0 := by
        rw [two_smul]
        have hx1 : x.1 = -x.1 := congrArg Subtype.val hxeq
        calc
          x.1 + x.1 = x.1 + (-x.1) := by nth_rw 2 [hx1]
          _ = 0 := add_neg_cancel x.1
      rcases smul_eq_zero.mp h2x with h2 | hx1
      · exact absurd h2 htwo_ne
      · exact hx1
    have hge2 : ∀ d ∈ S.image f, 2 ≤ (S.filter (fun y ↦ f y = d)).card := by
      intro d hd
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hd
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxS).1
      have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
      have hnxS : -x ∈ S := Finset.mem_erase.mpr ⟨hnx0, Finset.mem_univ _⟩
      have hsub : {x, -x} ⊆ S.filter (fun y ↦ f y = f x) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hxS, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hnxS, leeNorm_neg x.1⟩
      have h2 : ({x, -x} : Finset C).card = 2 := Finset.card_pair (hne_neg x hx0)
      exact h2 ▸ Finset.card_le_card hsub
    let x₀ : C := ⟨u, hu⟩
    let y₀ : C := ⟨v, hv⟩
    let d₀ : ℕ := f x₀
    have hx₀0 : x₀ ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
    have hy₀0 : y₀ ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
    have hx₀S : x₀ ∈ S := Finset.mem_erase.mpr ⟨hx₀0, Finset.mem_univ _⟩
    have hy₀S : y₀ ∈ S := Finset.mem_erase.mpr ⟨hy₀0, Finset.mem_univ _⟩
    have hd₀ : d₀ ∈ S.image f := Finset.mem_image_of_mem f hx₀S
    have hge3 : 3 ≤ (S.filter (fun y ↦ f y = d₀)).card := by
      have hsub : {x₀, -x₀, y₀} ⊆ S.filter (fun y ↦ f y = d₀) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx₀S, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hx₀0,
            Finset.mem_univ _⟩, leeNorm_neg u⟩
        · exact Finset.mem_filter.mpr ⟨hy₀S, hnorm.symm⟩
      have hne1 : x₀ ≠ -x₀ := hne_neg x₀ hx₀0
      have hne2 : x₀ ≠ y₀ := fun h ↦ huv (congrArg Subtype.val h)
      have hne3 : -x₀ ≠ y₀ := by
        intro h
        apply hunegv
        have h1 : -u = v := congrArg Subtype.val h
        rw [← h1, neg_neg]
      have h3 : ({x₀, -x₀, y₀} : Finset C).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
        simp [hne1, hne2]
      exact h3 ▸ Finset.card_le_card hsub
    have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
      (fun x hx ↦ Finset.mem_image_of_mem f hx)
    have hsplit := (Finset.add_sum_erase (S.image f)
      (fun d ↦ (S.filter (fun y ↦ f y = d)).card) hd₀).symm
    have hsum_ge : 2 * ((S.image f).card - 1) ≤
        ∑ d ∈ (S.image f).erase d₀, (S.filter (fun y ↦ f y = d)).card := by
      calc
        2 * ((S.image f).card - 1)
          = ((S.image f).erase d₀).card * 2 := by rw [Finset.card_erase_of_mem hd₀, mul_comm]
        _ = ∑ _ ∈ (S.image f).erase d₀, 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ d ∈ (S.image f).erase d₀, (S.filter (fun y ↦ f y = d)).card :=
            Finset.sum_le_sum fun d hd ↦ hge2 d (Finset.mem_of_mem_erase hd)
    have hodd : q % 2 = 1 := by
      rcases hprime.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hdvd : 2 ∣ q ^ Module.finrank (ZMod q) C - 1 :=
      odd_pow_sub_one_even hodd (Module.finrank (ZMod q) C)
    have h1le : 1 ≤ (S.image f).card := Finset.card_pos.mpr ⟨d₀, hd₀⟩
    have h2mul : 2 * ((S.image f).card - 1) + 3 = q ^ Module.finrank (ZMod q) C - 1 + 1 := by
      rw [himg_card] at h1le ⊢
      obtain ⟨t, ht⟩ := hdvd
      rw [ht] at h1le ⊢
      omega
    omega
  · rintro (rfl | rfl)
    · rfl
    · exact leeNorm_neg v

/-- Equation (15) (general coordinate version): if `C` is an `L`-MWS linear code over `ZMod q`
(`q` prime), then `(q^k - 1) / (q - 1) ≤ Fintype.card ι`. -/
theorem card_fintype_ge_of_isMWS_leeWeight {q : ℕ} [Fact q.Prime] {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod q) ι} (hmws : IsMWS ZMod.leeWeight C) :
    (q ^ Module.finrank (ZMod q) C - 1) / (q - 1) ≤ Fintype.card ι := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := ⟨hprime.ne_zero⟩
  have hsub := weightSet_subset_Icc (w := ZMod.leeWeight (q := q)) isCoordWeight_leeWeight
    (C : Set (ι → ZMod q))
  rw [maxElemWeight_leeWeight] at hsub
  have hle : (weightSet ZMod.leeWeight (C : Set (ι → ZMod q))).ncard ≤
      Fintype.card ι * (q / 2) := by
    calc
      (weightSet ZMod.leeWeight (C : Set (ι → ZMod q))).ncard
        ≤ (Set.Icc 1 (Fintype.card ι * (q / 2))).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_Icc 1 _)
      _ = Fintype.card ι * (q / 2) := by
          rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
          omega
  rcases hprime.eq_two_or_odd with rfl | hodd
  · rw [isMWS_leeWeight_two_iff] at hmws
    rw [hmws] at hle
    simpa using hle
  · have hq_ge2 : 2 ≤ q := hprime.two_le
    have hq2 : 2 < q := by omega
    rw [isMWS_leeWeight_iff hq2 C] at hmws
    rw [hmws] at hle
    have hq_div : q / 2 = (q - 1) / 2 := by omega
    rw [hq_div] at hle
    have hdvd_num : 2 ∣ q ^ Module.finrank (ZMod q) C - 1 :=
      odd_pow_sub_one_even hodd (Module.finrank (ZMod q) C)
    have hdvd_den : 2 ∣ q - 1 := by omega
    have hmul : q ^ Module.finrank (ZMod q) C - 1 ≤ (q - 1) * Fintype.card ι := by
      calc
        q ^ Module.finrank (ZMod q) C - 1
          = 2 * ((q ^ Module.finrank (ZMod q) C - 1) / 2) := (Nat.mul_div_cancel' hdvd_num).symm
        _ ≤ 2 * (Fintype.card ι * ((q - 1) / 2)) := Nat.mul_le_mul_left 2 hle
        _ = (2 * ((q - 1) / 2)) * Fintype.card ι := by ring
        _ = (q - 1) * Fintype.card ι := by rw [Nat.mul_div_cancel' hdvd_den]
    exact Nat.div_le_of_le_mul hmul

/-- Basic length lower bound: if `C : LinearCode (ZMod q) (Fin n)` (`q` prime) is `L`-MWS, then
`(q^k - 1) / (q - 1) ≤ n`. -/
theorem card_ge_of_isMWS_leeWeight {q n : ℕ} [Fact q.Prime] {C : LinearCode (ZMod q) (Fin n)}
    (hmws : IsMWS ZMod.leeWeight C) :
    (q ^ Module.finrank (ZMod q) C - 1) / (q - 1) ≤ n := by
  simpa using card_fintype_ge_of_isMWS_leeWeight hmws

private lemma leeNorm_add_eq_of_disjoint_support {q : ℕ} {ι : Type*} [Fintype ι]
    {u v : ι → ZMod q} (hdisj : Disjoint (Function.support u) (Function.support v)) :
    leeNorm (u + v) = leeNorm u + leeNorm v := by
  simp only [leeNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hui : u i = 0
  · simp [hui]
  · have hvi : v i = 0 := by
      by_contra hvi0
      exact Set.disjoint_left.mp hdisj hui hvi0
    simp [hvi]

/-- Support intersection property: in an `L`-MWS code over `ZMod q` (`q > 2` prime), any two
nonzero codewords have intersecting supports. -/
theorem not_disjoint_support_of_isMWS_leeWeight {q : ℕ} [Fact q.Prime] (hq : 2 < q)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod q) ι} (hmws : IsMWS ZMod.leeWeight C)
    {u v : ι → ZMod q} (hu : u ∈ C) (hv : v ∈ C) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ¬ Disjoint (Function.support u) (Function.support v) := by
  intro hdisj
  have hdisj_neg : Disjoint (Function.support u) (Function.support (-v)) := by
    simpa [Function.support_neg] using hdisj
  have hsum : leeNorm (u + v) = leeNorm (u - v) := by
    calc
      leeNorm (u + v) = leeNorm u + leeNorm v := leeNorm_add_eq_of_disjoint_support hdisj
      _ = leeNorm u + leeNorm (-v) := by
          have hprime : q.Prime := Fact.out
          have : NeZero q := ⟨hprime.ne_zero⟩
          rw [leeNorm_neg]
      _ = leeNorm (u + -v) := (leeNorm_add_eq_of_disjoint_support hdisj_neg).symm
      _ = leeNorm (u - v) := by rw [sub_eq_add_neg]
  have heq := (leeNorm_eq_iff_eq_or_neg_of_isMWS hq hmws (C.add_mem hu hv) (C.sub_mem hu hv)).mp
    hsum
  have htwo_ne : (2 : ZMod q) ≠ 0 := by
    intro h20
    have hval := congrArg ZMod.val h20
    rw [← Nat.cast_two, ZMod.val_natCast_of_lt hq, ZMod.val_zero] at hval
    omega
  rcases heq with heq | heq
  · have h2v : (2 : ZMod q) • v = 0 := by
      rw [two_smul]
      have hv_eq : v = -v := by
        have hsub := congrArg (· - u) heq
        simpa [add_sub_cancel_left, sub_eq_add_neg, add_comm] using hsub
      calc
        v + v = v + (-v) := by nth_rw 2 [hv_eq]
        _ = 0 := add_neg_cancel v
    rcases smul_eq_zero.mp h2v with h2 | hv_zero
    · exact htwo_ne h2
    · exact hv0 hv_zero
  · have h2u : (2 : ZMod q) • u = 0 := by
      rw [two_smul]
      have hu_eq : u = -u := by
        have hsub := congrArg (· - v) heq
        simpa [neg_sub, sub_add_cancel, add_sub_cancel_right] using hsub
      calc
        u + u = u + (-u) := by nth_rw 2 [hu_eq]
        _ = 0 := add_neg_cancel u
    rcases smul_eq_zero.mp h2u with h2 | hu_zero
    · exact htwo_ne h2
    · exact hu0 hu_zero

/-- Support lower bound: in an `L`-MWS code over `ZMod q` (`q > 2` prime), every nonzero
codeword has support size at least `Module.finrank (ZMod q) C`. -/
theorem finrank_le_ncard_support_of_isMWS_leeWeight {q : ℕ} [Fact q.Prime] (hq : 2 < q)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod q) ι} (hmws : IsMWS ZMod.leeWeight C)
    {c : ι → ZMod q} (hc : c ∈ C) (hc0 : c ≠ 0) :
    Module.finrank (ZMod q) C ≤ (Function.support c).ncard := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Finset ι := (Function.support c).toFinset
  have hS_card : S.card = (Function.support c).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [S]
  let π : C →ₗ[ZMod q] (S → ZMod q) :=
    { toFun := fun x i ↦ x.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker π
  have hrange : Module.finrank (ZMod q) (LinearMap.range π) ≤ S.card := by
    calc
      Module.finrank (ZMod q) (LinearMap.range π)
        ≤ Module.finrank (ZMod q) (S → ZMod q) := Submodule.finrank_le _
      _ = S.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hker_pos : 0 < Module.finrank (ZMod q) (LinearMap.ker π) := by omega
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hv_mem : v.1.1 ∈ C := v.1.2
  have hv_ne : v.1.1 ≠ 0 := fun h ↦ hv0 (Subtype.ext (Subtype.ext h))
  have hdisj : Disjoint (Function.support c) (Function.support v.1.1) := by
    rw [Set.disjoint_left]
    intro i hic hiv
    have hiS : i ∈ S := by simpa [S] using hic
    have hker_eq := LinearMap.mem_ker.mp v.2
    have hvi : v.1.1 i = 0 := congrFun hker_eq ⟨i, hiS⟩
    exact hiv hvi
  exact not_disjoint_support_of_isMWS_leeWeight hq hmws hc hv_mem hc0 hv_ne hdisj

/-- Minimum Lee distance lower bound: for an `L`-MWS code over `ZMod q` (`q > 2` prime),
`Module.finrank (ZMod q) C ≤ Set.leeMinDist C`. -/
theorem finrank_le_leeMinDist_of_isMWS_leeWeight {q : ℕ} [Fact q.Prime] (hq : 2 < q)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod q) ι} (hmws : IsMWS ZMod.leeWeight C) :
    Module.finrank (ZMod q) C ≤ Set.leeMinDist (C : Set (ι → ZMod q)) := by
  classical
  have hprime : q.Prime := Fact.out
  have : NeZero q := ⟨hprime.ne_zero⟩
  by_cases hC : C = ⊥
  · subst hC
    simp
  · have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
    refine (Set.le_leeMinDist_iff_leeNorm (G := C.toAddSubgroup) hC').mpr fun x hx hx0 ↦ ?_
    calc
      Module.finrank (ZMod q) C
        ≤ (Function.support x).ncard := finrank_le_ncard_support_of_isMWS_leeWeight hq hmws hx hx0
      _ = hammingNorm x := (TauCeti.hammingNorm_eq_ncard_support x).symm
      _ ≤ leeNorm x := hammingNorm_le_leeNorm x

private lemma mul_sub_one_add_two_mul_le_of_isMWS {q n k : ℕ} [Fact q.Prime] (hq : 2 < q)
    (hk : 1 ≤ k) {C : LinearCode (ZMod q) (Fin n)} (hdim : Module.finrank (ZMod q) C = k)
    (hmws : IsMWS ZMod.leeWeight C) :
    (q ^ k - 1) + 2 * (k - 1) ≤ n * (q - 1) := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := ⟨hprime.ne_zero⟩
  have hodd : q % 2 = 1 := by
    rcases hprime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hC_pos : 0 < Module.finrank (ZMod q) C := by omega
  obtain ⟨c, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hC_pos
  have hc_mem : c.1 ∈ C := c.2
  have hc_ne : c.1 ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
  have hsub : weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q)) ⊆ Set.Icc k (n * (q / 2)) := by
    intro d hd
    obtain ⟨x, hx, hx0, rfl⟩ := mem_weightSet.mp hd
    rw [coordWeight_leeWeight]
    have hlow : k ≤ leeNorm x := by
      rw [← hdim]
      exact (finrank_le_leeMinDist_of_isMWS_leeWeight hq hmws).trans
        (Set.leeMinDist_le_leeNorm C.zero_mem hx hx0)
    have hhigh : leeNorm x ≤ n * (q / 2) := by
      have hle := coordWeight_le_card_mul (w := ZMod.leeWeight (q := q))
        isCoordWeight_leeWeight.map_zero x
      rwa [coordWeight_leeWeight, Fintype.card_fin, maxElemWeight_leeWeight] at hle
    exact ⟨hlow, hhigh⟩
  have hk_le_prod : k ≤ n * (q / 2) := by
    have hd_mem : leeNorm c.1 ∈ weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q)) :=
      mem_weightSet.mpr ⟨c.1, hc_mem, hc_ne, coordWeight_leeWeight c.1⟩
    have hicc := hsub hd_mem
    exact hicc.1.trans hicc.2
  have hcard : (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard ≤
      n * (q / 2) + 1 - k := by
    calc
      (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard
        ≤ (Set.Icc k (n * (q / 2))).ncard := Set.ncard_le_ncard hsub (Set.finite_Icc k _)
      _ = n * (q / 2) + 1 - k := by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  rw [isMWS_leeWeight_iff hq C, hdim] at hmws
  rw [hmws] at hcard
  have hhalf_le : (q ^ k - 1) / 2 + (k - 1) ≤ n * (q / 2) := by omega
  have hdvd_num : 2 ∣ q ^ k - 1 := odd_pow_sub_one_even hodd k
  have hq_div : 2 * (q / 2) = q - 1 := by omega
  calc
    (q ^ k - 1) + 2 * (k - 1)
      = 2 * ((q ^ k - 1) / 2 + (k - 1)) := by
          rw [mul_add, Nat.mul_div_cancel' hdvd_num]
    _ ≤ 2 * (n * (q / 2)) := Nat.mul_le_mul_left 2 hhalf_le
    _ = n * (2 * (q / 2)) := by ring
    _ = n * (q - 1) := by rw [hq_div]

/-- Improved length lower bound (integer ceiling form): for an odd prime `q`, any `[n, k]_q`
`L`-MWS code satisfies `n ≥ (q^k - 1) / (q - 1) + ⌈2 * (k - 1) / (q - 1)⌉`. -/
theorem le_length_of_isMWS_leeWeight {q n k : ℕ} [Fact q.Prime] (hq : 2 < q)
    {C : LinearCode (ZMod q) (Fin n)} (hdim : Module.finrank (ZMod q) C = k)
    (hmws : IsMWS ZMod.leeWeight C) :
    (((q ^ k - 1) / (q - 1) : ℕ) : ℤ) + ⌈(2 * ((k : ℚ) - 1)) / ((q : ℚ) - 1)⌉ ≤ (n : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, Nat.sub_self, Nat.zero_div, Nat.cast_zero, zero_add]
    have hnum : 2 * ((0 : ℚ) - 1) ≤ 0 := by norm_num
    have hden : (0 : ℚ) < (q : ℚ) - 1 := by
      have : (2 : ℚ) < q := by exact_mod_cast hq
      linarith
    have hceil : ⌈(2 * ((0 : ℚ) - 1)) / ((q : ℚ) - 1)⌉ ≤ 0 :=
      Int.ceil_le.mpr (by simpa using div_nonpos_of_nonpos_of_nonneg hnum hden.le)
    exact hceil.trans (Int.natCast_nonneg n)
  · have hnat := mul_sub_one_add_two_mul_le_of_isMWS hq hk hdim hmws
    set a : ℕ := (q ^ k - 1) / (q - 1)
    have hmul : a * (q - 1) = q ^ k - 1 := pow_sub_one_div_mul_sub_one (by omega) k
    rw [← hmul] at hnat
    have hrat : (a : ℚ) * ((q : ℚ) - 1) + 2 * ((k : ℚ) - 1) ≤
        (n : ℚ) * ((q : ℚ) - 1) := by
      have hq_sub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      have hk_sub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      have hcast : ((a * (q - 1) + 2 * (k - 1) : ℕ) : ℚ) ≤ ((n * (q - 1) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rwa [hq_sub, hk_sub] at hcast
    have hden : (0 : ℚ) < (q : ℚ) - 1 := by
      have : (2 : ℚ) < q := by exact_mod_cast hq
      linarith
    have hdiv : (a : ℚ) + (2 * ((k : ℚ) - 1)) / ((q : ℚ) - 1) ≤ (n : ℚ) := by
      rw [← mul_le_mul_iff_left₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
      linarith
    have hceil : ⌈(2 * ((k : ℚ) - 1)) / ((q : ℚ) - 1)⌉ ≤ (n : ℤ) - (a : ℤ) := by
      rw [Int.ceil_le]
      push_cast
      linarith
    linarith

/-- Improved length lower bound (natural-number form for `1 ≤ k`): for an odd prime `q` and
`1 ≤ k`, any `[n, k]_q` `L`-MWS code satisfies
`(q^k - 1) / (q - 1) + (2 * (k - 1) + (q - 2)) / (q - 1) ≤ n`. -/
theorem le_length_of_isMWS_leeWeight_nat {q n k : ℕ} [Fact q.Prime] (hq : 2 < q) (hk : 1 ≤ k)
    {C : LinearCode (ZMod q) (Fin n)} (hdim : Module.finrank (ZMod q) C = k)
    (hmws : IsMWS ZMod.leeWeight C) :
    (q ^ k - 1) / (q - 1) + (2 * (k - 1) + (q - 2)) / (q - 1) ≤ n := by
  have hnat := mul_sub_one_add_two_mul_le_of_isMWS hq hk hdim hmws
  set a := (q ^ k - 1) / (q - 1)
  have hmul : a * (q - 1) = q ^ k - 1 := pow_sub_one_div_mul_sub_one (by omega) k
  rw [← hmul] at hnat
  have han : a ≤ n := by
    have hle : a * (q - 1) ≤ n * (q - 1) := by omega
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  have hrem : 2 * (k - 1) ≤ (n - a) * (q - 1) := by
    rw [Nat.sub_mul]
    omega
  have hlt : 2 * (k - 1) + (q - 2) < (n - a + 1) * (q - 1) := by
    have h1 : (n - a) * (q - 1) + (q - 2) < (n - a + 1) * (q - 1) := by
      rw [Nat.add_one_mul]
      omega
    omega
  have hdiv : (2 * (k - 1) + (q - 2)) / (q - 1) < n - a + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q - 1)).mpr hlt
  omega

/-- Binary length lower bound: any `[n, k]_2` `L`-MWS code satisfies `2^k - 1 ≤ n`. -/
theorem le_length_of_isMWS_leeWeight_two {n k : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    (hdim : Module.finrank (ZMod 2) C = k) (hmws : IsMWS ZMod.leeWeight C) :
    2 ^ k - 1 ≤ n := by
  have h := card_ge_of_isMWS_leeWeight hmws
  simpa [hdim] using h

end LeeMWS

end Papers.arxiv_2207_08031

end
