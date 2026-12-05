module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Igor Pak, Greta
   Panova, "Positivity of the Symmetric Group Characters Is as Hard as the Polynomial Time
   Hierarchy", arXiv:2207.05423, https://arxiv.org/abs/2207.05423, DOI:
   https://doi.org/10.1093/imrn/rnad273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05423.CharEncoding

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Inversion
import all Papers.arxiv_2207_05423.CharEncoding

/-!
# Unconditional Counting-Complexity Upper Bounds for Symmetric Group Characters

Establishes unconditional membership in `GapP`, `C_=P`, and `PP` for symmetric group character
values `χ^λ(μ)` and `χ^λ(π)`, their squares `(χ^λ)^2`, and the associated vanishing and
nonnegativity languages across binary partition, unary partition, and unary permutation encodings.

## Main declarations

* `charPartitionVal_inGapP_binary`, `charPartitionVal_inGapP_unary`, `charPermVal_inGapP_unary`:
  character evaluation lies in `GapP` across all three input encodings.
* `charSqPartitionVal_inGapP_binary`, `charSqPartitionVal_inGapP_unary`,
  `charSqPermVal_inGapP_unary`: squared character values lie in `GapP` across all three encodings.
* `charZeroPartitionLang_inCeqP_binary`, `charZeroPartitionLang_inCeqP_unary`,
  `charZeroPermLang_inCeqP_unary`: character vanishing lies in `C_=P` across all three encodings.
* `charNonnegPartitionLang_inPP_binary`, `charNonnegPartitionLang_inPP_unary`,
  `charNonnegPermLang_inPP_unary`: character nonnegativity lies in `PP` across all three encodings.

## Source correspondence

* Section 2.1 and Section 5.1 of `arXiv:2207.05423` (`main.tex`):
  unconditional `GapP` upper bound via the Frobenius character formula
  (`spechtCharValue_eq_sum_sign_orderedSetPartitionCount_of_parts`) and immediate `C_=P` / `PP`
  consequences.
-/

public section

namespace Papers.arxiv_2207_05423

open Computability Equiv Finset

/-! ### Section 1: Polynomial-Time Combinators and Binary Token Decoding -/
section BinaryDecoding

private abbrev BoolList : List Bool → List Bool := id

section Comb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ) (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea BoolList f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pappend {f g : α → List Bool} (hf : ComputableInPolyTime ea BoolList f)
    (hg : ComputableInPolyTime ea BoolList g) :
    ComputableInPolyTime ea BoolList (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea BoolList f) :
    ComputableInPolyTime ea BoolList (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma pmin {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [h, min_eq_right (Nat.le_of_not_le _)]
end Comb

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma range_filter_lt_length (n v : ℕ) (hv : v ≤ n) :
    ((List.range n).filter fun t ↦ decide (t < v)).length = v := by
  induction n with
  | zero => simp [show v = 0 by omega]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : v = n + 1
    · subst h
      rw [List.filter_eq_self.mpr fun t ht ↦
        decide_eq_true (by have := List.mem_range.mp ht; omega)]
      simp
    · simp [ih (by omega), show ¬ n < v by omega]

private lemma range_filter_eq_fin_card (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).filter P).length = (Finset.univ.filter fun i : Fin n ↦ P i.1 = true).card := by
  have hfl : ∀ (l : List (Fin n)) (Q : Fin n → Bool),
      (l.filter Q).length = (l.map fun i ↦ if Q i then 1 else 0).sum := fun l Q ↦ by
    induction l with | nil => simp | cons a as ih => cases h : Q a <;> simp [h, ih]; omega
  rw [Finset.card_filter, ← List.sum_ofFn, show List.range n = (List.finRange n).map Fin.val from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map, List.length_map, hfl]
  congr 1; refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  simp only [List.length_map, List.length_finRange] at hk
  simp

private lemma encodeBinaryNat_cons_ne (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl

private lemma encodeBinaryNat_lt_two_pow (n : ℕ) : n < 2 ^ (encodeBinaryNat n).length := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_cons_ne n hn0, List.length_cons, pow_succ']
      have := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)); omega

private lemma encodeBinaryNat_getD (n j : ℕ) :
    (encodeBinaryNat n).getD j false = decide ((n / 2 ^ j) % 2 = 1) := by
  induction j generalizing n with
  | zero => rcases eq_or_ne n 0 with rfl | hn0 <;> [simp; simp [encodeBinaryNat_cons_ne n hn0]]
  | succ j ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_cons_ne n hn0, List.getD_cons_succ, ih (n / 2), pow_succ',
        Nat.div_div_eq_div_mul, Nat.mul_comm]

private lemma sum_encodeBinaryNat_bits (n B : ℕ) (hB : (encodeBinaryNat n).length ≤ B) :
    (∑ j ∈ Finset.range B, if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := by
  have hlen : ∀ m, (∑ j ∈ Finset.range (encodeBinaryNat m).length,
      if (encodeBinaryNat m).getD j false then 2 ^ j else 0) = m := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · rw [encodeBinaryNat_cons_ne m hm0, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
        have hmul : (∑ x ∈ Finset.range (encodeBinaryNat (m / 2)).length,
            if (encodeBinaryNat (m / 2)).getD x false then 2 * 2 ^ x else 0) =
            2 * ∑ x ∈ Finset.range (encodeBinaryNat (m / 2)).length,
              if (encodeBinaryNat (m / 2)).getD x false then 2 ^ x else 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        rw [hmul, ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide))]
        by_cases hmod : m % 2 = 1 <;> simp [hmod] <;> omega
  rw [← Finset.sum_subset (Finset.range_mono hB), hlen n]
  intro j _ hj; simp only [Finset.mem_range, not_lt] at hj
  rw [List.getD_eq_default _ _ hj]; simp

private def tokIdx (enc : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(enc.getD (2 * q) false)).length
private def totalToks (enc : List Bool) : ℕ := tokIdx enc (enc.length / 2)
private def startPair (enc : List Bool) (k : ℕ) : ℕ :=
  ((List.range (enc.length / 2)).filter fun q ↦ decide (tokIdx enc q < k)).length
private def binLen (enc : List Bool) (k : ℕ) : ℕ :=
  startPair enc (k + 1) - 1 - startPair enc k
private def readBinBit (enc : List Bool) (k j : ℕ) : Bool :=
  decide (j < binLen enc k) && enc.getD (2 * (startPair enc k + j) + 1) false

private lemma encBinList_len_props (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 ∧
    (encodeBinaryNatList ds).length / 2 =
      (ds.map fun d ↦ (encodeBinaryNat d).length + 1).sum := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.sum_cons]; omega

private lemma getD_encBinList_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  refine ⟨(haux _ _ p).1, by simpa using (haux _ ([false, false] ++ encodeBinaryNatList ds) 0).2,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using
      (haux _ ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using
      (haux _ ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2⟩

private lemma tokIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, tokIdx (encodeBinaryNatList (d :: ds)) p = 0) ∧
    (∀ q, tokIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + tokIdx (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds)
  have hpre : ∀ p ≤ m, tokIdx L p = 0 := fun p hp ↦
    List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun q hq ↦ by
      rw [((getD_encBinList_cons d ds q).1 (by have := List.mem_range.mp hq; omega)).1]; decide)
  refine ⟨hpre, fun q ↦ ?_⟩
  rw [tokIdx, list_range_add (m + 1) q, List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, List.filter_cons, List.filter_nil,
    (getD_encBinList_cons d ds 0).2.1]
  have htail : (((List.range q).map (m + 1 + ·)).filter fun r ↦ !(L.getD (2 * r) false)).length =
      tokIdx (encodeBinaryNatList ds) q := by
    rw [tokIdx, List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_def, L]; rw [(getD_encBinList_cons d ds r).2.2.1]
  rw [show ((List.range m).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 from hpre m le_rfl,
    htail]; simp

private lemma totalToks_encBinList (ds : List ℕ) :
    totalToks (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [totalToks, tokIdx]
  | cons d ds ih =>
    rw [totalToks, (encBinList_len_props (d :: ds)).2]
    simp only [List.map_cons, List.sum_cons, ← (encBinList_len_props ds).2]
    rw [(tokIdx_cons d ds).2, ← totalToks, ih, List.length_cons]; omega

private lemma startPair_encBinList :
    ∀ (ds : List ℕ) (k : ℕ), k ≤ ds.length →
      startPair (encodeBinaryNatList ds) k =
        ((ds.take k).map fun d ↦ (encodeBinaryNat d).length + 1).sum
  | _, 0, _ => by
    simp only [startPair, List.take_zero, List.map_nil, List.sum_nil]
    exact List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun _ _ ↦ by simp)
  | [], _ + 1, hk => by simp at hk
  | d :: ds, k + 1, hk => by
    let m := (encodeBinaryNat d).length; let B := (encodeBinaryNatList ds).length / 2
    rw [startPair, (encBinList_len_props (d :: ds)).2]
    simp only [List.map_cons, List.sum_cons, ← (encBinList_len_props ds).2]
    rw [list_range_add (m + 1) B, List.filter_append, List.length_append]
    have hpre : ((List.range (m + 1)).filter fun q ↦
        decide (tokIdx (encodeBinaryNatList (d :: ds)) q < k + 1)).length = m + 1 := by
      rw [List.filter_eq_self.mpr fun q hq ↦ ?_, List.length_range]
      rw [(tokIdx_cons d ds).1 q (by have := List.mem_range.mp hq; omega)]; simp
    have hpost : (((List.range B).map (m + 1 + ·)).filter fun q ↦
        decide (tokIdx (encodeBinaryNatList (d :: ds)) q < k + 1)).length =
        startPair (encodeBinaryNatList ds) k := by
      rw [startPair, List.filter_map, List.length_map]; congr 1
      refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def]; rw [(tokIdx_cons d ds).2 q, decide_eq_decide]; omega
    rw [hpre, hpost, startPair_encBinList ds k (by simpa using hk)]
    simp [List.take_succ_cons, m]

private lemma binLen_and_readBinBit_encBinList :
    ∀ (ds : List ℕ) (k : ℕ), (hk : k < ds.length) →
      binLen (encodeBinaryNatList ds) k = (encodeBinaryNat ds[k]).length ∧
      ∀ j, readBinBit (encodeBinaryNatList ds) k j = (encodeBinaryNat ds[k]).getD j false := by
  intro ds; induction ds with
  | nil => intro k hk; simp at hk
  | cons d ds ih =>
    intro k hk
    have hbl : binLen (encodeBinaryNatList (d :: ds)) k =
        (encodeBinaryNat (d :: ds)[k]).length := by
      rw [binLen, startPair_encBinList (d :: ds) (k + 1) (by omega),
        startPair_encBinList (d :: ds) k (by omega), List.take_add_one,
        List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]; omega
    refine ⟨hbl, fun j ↦ ?_⟩
    cases k with
    | zero =>
      rw [readBinBit, hbl, startPair_encBinList (d :: ds) 0 (Nat.zero_le _)]
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getElem_cons_zero]
      by_cases hj : j < (encodeBinaryNat d).length
      · rw [decide_eq_true hj, Bool.true_and]; exact ((getD_encBinList_cons d ds j).1 hj).2
      · rw [decide_eq_false hj, Bool.false_and, List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    | succ k' =>
      have hk' : k' < ds.length := by simpa using hk
      obtain ⟨hbl', hbit'⟩ := ih k' hk'
      rw [readBinBit, hbl, show (d :: ds)[k' + 1] = ds[k'] from rfl]
      have hsp : startPair (encodeBinaryNatList (d :: ds)) (k' + 1) =
          (encodeBinaryNat d).length + 1 + startPair (encodeBinaryNatList ds) k' := by
        rw [startPair_encBinList (d :: ds) (k' + 1) (by omega),
          startPair_encBinList ds k' (by omega), List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [hsp, Nat.add_assoc, (getD_encBinList_cons d ds _).2.2.2]
      simpa [readBinBit, hbl'] using hbit' j

private def decodeSmallStep (p : ((List Bool × ℕ) × ℕ) × List Bool) : List Bool :=
  let enc := p.1.1.1; let k := p.1.1.2; let t := p.1.2; let s := p.2
  let b := readBinBit enc k (binLen enc k - 1 - t)
  List.replicate (min (2 * s.length + if b then 1 else 0) (enc.length / 2)) true

private def decodeSmall (enc : List Bool) (k : ℕ) : ℕ :=
  (iterUnary decodeSmallStep (fun _ ↦ []) (enc, k) (binLen enc k)).length

private lemma decodeSmall_encBinList (ds : List ℕ) (k : ℕ) (hk : k < ds.length)
    (hle : ds[k] ≤ (encodeBinaryNatList ds).length / 2) :
    decodeSmall (encodeBinaryNatList ds) k = ds[k] := by
  set enc := encodeBinaryNatList ds; set v := ds[k]
  obtain ⟨hbl, hbit⟩ := binLen_and_readBinBit_encBinList ds k hk
  set len := (encodeBinaryNat v).length
  have hinv : ∀ t ≤ len,
      (iterUnary decodeSmallStep (fun _ ↦ []) (enc, k) t).length = v / 2 ^ (len - t) := by
    intro t; induction t with
    | zero =>
      intro _; simp only [iterUnary_zero, List.length_nil, Nat.sub_zero]
      exact (Nat.div_eq_of_lt (encodeBinaryNat_lt_two_pow v)).symm
    | succ t ih =>
      intro ht; rw [iterUnary_succ]; dsimp only [decodeSmallStep]
      rw [ih (by omega), hbl, hbit, encodeBinaryNat_getD, List.length_replicate]
      set j := len - 1 - t
      have hj1 : len - t = j + 1 := by omega
      have hj2 : len - (t + 1) = j := by omega
      have hdiv : 2 * (v / 2 ^ (j + 1)) + (if decide ((v / 2 ^ j) % 2 = 1) then 1 else 0) =
          v / 2 ^ j := by
        rw [show v / 2 ^ (j + 1) = (v / 2 ^ j) / 2 by
          rw [pow_succ', Nat.mul_comm, ← Nat.div_div_eq_div_mul]]
        rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ j) with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega
      rw [hj1, hj2, hdiv, min_eq_left ((Nat.div_le_self v _).trans hle)]
  rw [decodeSmall, hbl]; simpa using hinv len le_rfl

private lemma ptokIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {w : α → List Bool} {p : α → ℕ}
    (hw : ComputableInPolyTime ea BoolList w) (hp : ComputableInPolyTime ea unaryUnit p) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tokIdx (w x) (p x)) :=
  hp.count_lt (pgetD (pfst.comp hw) (pmul (pconst _ unaryUnit 2) psnd)).not

private lemma pstartPair {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {w : α → List Bool} {k : α → ℕ}
    (hw : ComputableInPolyTime ea BoolList w) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ startPair (w x) (k x)) :=
  (pdiv (hw.comp (computableInPolyTime_length BoolList)) (pconst ea unaryUnit 2)).count_lt
    (plt (ptokIdx (pfst.comp hw) psnd) (pfst.comp hk))

private lemma pbinLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {w : α → List Bool} {k : α → ℕ}
    (hw : ComputableInPolyTime ea BoolList w) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ binLen (w x) (k x)) :=
  psub (psub (pstartPair hw (padd hk (pconst ea unaryUnit 1))) (pconst ea unaryUnit 1))
    (pstartPair hw hk)

private lemma preadBinBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {w : α → List Bool} {k j : α → ℕ}
    (hw : ComputableInPolyTime ea BoolList w) (hk : ComputableInPolyTime ea unaryUnit k)
    (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x ↦ readBinBit (w x) (k x) (j x)) :=
  (plt hj (pbinLen hw hk)).and
    (pgetD hw (padd (pmul (pconst ea unaryUnit 2) (padd (pstartPair hw hk) hj))
      (pconst ea unaryUnit 1)))

private lemma pdecodeSmall :
    ComputableInPolyTime (encodeProdList BoolList unaryUnit) unaryUnit
      (fun p : List Bool × ℕ ↦ decodeSmall p.1 p.2) := by
  let enc := encodeProdList BoolList unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) BoolList
  have hL : ComputableInPolyTime encS BoolList (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hK : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hT : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hB := pdiv (hL.comp (computableInPolyTime_length BoolList)) (pconst _ unaryUnit 2)
  have hb := preadBinBit hL hK (psub (psub (pbinLen hL hK) (pconst _ unaryUnit 1)) hT)
  have hstep : ComputableInPolyTime encS BoolList decodeSmallStep :=
    ((pmin (padd (pmul (pconst _ unaryUnit 2) (psnd.comp (computableInPolyTime_length BoolList)))
      (ComputableInPolyTime.ite hb (pconst _ unaryUnit 1) (pconst _ unaryUnit 0))) hB).prodMk
      (pconst _ encodeBool true)).comp computableInPolyTime_list_replicate
  have hiter := (pbinLen (ea := enc) pfst psnd).iterate_unary
    (pconst enc BoolList []) hstep Polynomial.X fun ⟨L, k⟩ j _ ↦ by
      cases j with
      | zero => simp
      | succ j' =>
        rw [iterUnary_succ]; dsimp only [decodeSmallStep]
        simp only [enc, List.length_replicate, Polynomial.eval_X, length_encodeProdList,
          length_unaryUnit]
        exact (Nat.min_le_right _ _).trans (by change L.length / 2 ≤ L.length + k; omega)
  exact hiter.comp (computableInPolyTime_length BoolList)

end BinaryDecoding

/-! ### Section 2: Column-Carry Binary Sum Equality and Matrix Row Indexer -/
section CarryAndMatrix

private def firstFalse (u : List Bool) : ℕ :=
  ((List.range u.length).filter fun i ↦
    (List.range (i + 1)).all fun t ↦ u.getD t false).length

private def encState (ok : Bool) (kL kR : ℕ) : List Bool :=
  ok :: List.replicate kL true ++ false :: List.replicate kR true

private lemma dec_encState (ok : Bool) (kL kR : ℕ) :
    (encState ok kL kR).headD false = ok ∧
    firstFalse (encState ok kL kR).tail = kL ∧
    (encState ok kL kR).tail.length - firstFalse (encState ok kL kR).tail - 1 = kR := by
  let u := List.replicate kL true ++ false :: List.replicate kR true
  have hu_len : u.length = kL + 1 + kR := by simp [u]; omega
  have hff : firstFalse u = kL := by
    rw [firstFalse]
    have hpred : ∀ i ∈ List.range u.length,
        ((List.range (i + 1)).all fun t ↦ u.getD t false) = decide (i < kL) := fun i _ ↦ by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨fun h ↦ ?_, fun hi t ht ↦ ?_⟩
      · by_contra hge
        have hk := h kL (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)] at hk; simp at hk
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate]
        simp [show t < kL by omega]
    rw [List.filter_congr hpred, range_filter_lt_length u.length kL (by omega)]
  exact ⟨rfl, hff, by change u.length - firstFalse u - 1 = kR; rw [hff, hu_len]; omega⟩

private def carryRec (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (carryRec c j + c j) / 2

private lemma sum_col_eq_bits_add_carry (c : ℕ → ℕ) :
    ∀ m, (∑ j ∈ Finset.range m, c j * 2 ^ j) =
      (∑ j ∈ Finset.range m, ((carryRec c j + c j) % 2) * 2 ^ j) + carryRec c m * 2 ^ m
  | 0 => by simp [carryRec]
  | m + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_col_eq_bits_add_carry c m, carryRec,
      pow_succ']
    have hdm := Nat.div_add_mod (carryRec c m + c m) 2
    have hpow : (carryRec c m + c m) * 2 ^ m =
        ((carryRec c m + c m) % 2) * 2 ^ m + ((carryRec c m + c m) / 2) * (2 * 2 ^ m) := by
      calc (carryRec c m + c m) * 2 ^ m =
            (2 * ((carryRec c m + c m) / 2) + (carryRec c m + c m) % 2) * 2 ^ m := by rw [hdm]
        _ = _ := by ring
    linarith

private lemma bits_carry_eq_of_sum_eq (b₁ b₂ : ℕ → ℕ) :
    ∀ m k₁ k₂, (∀ j < m, b₁ j < 2 ∧ b₂ j < 2) →
      (∑ j ∈ Finset.range m, b₁ j * 2 ^ j) + k₁ * 2 ^ m =
      (∑ j ∈ Finset.range m, b₂ j * 2 ^ j) + k₂ * 2 ^ m →
      (∀ j < m, b₁ j = b₂ j) ∧ k₁ = k₂
  | 0, _, _, _, h => by simpa using h
  | m + 1, k₁, k₂, hlt, h => by
    simp only [Finset.sum_range_succ, pow_succ'] at h
    obtain ⟨hp, ht⟩ := bits_carry_eq_of_sum_eq b₁ b₂ m (b₁ m + 2 * k₁) (b₂ m + 2 * k₂)
      (fun j hj ↦ hlt j (by omega)) (by linarith)
    have hm := hlt m (Nat.lt_succ_self m)
    exact ⟨fun j hj ↦ if hjm : j < m then hp j hjm else by rw [show j = m by omega]; omega,
      by omega⟩

private lemma carry_check_iff_sum_eq (cL cR : ℕ → ℕ) (B : ℕ) :
    ((∀ j < B, (carryRec cL j + cL j) % 2 = (carryRec cR j + cR j) % 2) ∧
      carryRec cL B = carryRec cR B) ↔
    (∑ j ∈ Finset.range B, cL j * 2 ^ j) = (∑ j ∈ Finset.range B, cR j * 2 ^ j) := by
  rw [sum_col_eq_bits_add_carry cL B, sum_col_eq_bits_add_carry cR B]
  refine ⟨fun ⟨hbits, htop⟩ ↦ ?_, fun heq ↦ bits_carry_eq_of_sum_eq _ _ B _ _
    (fun _ _ ↦ ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩) heq⟩
  rw [htop, Finset.sum_congr rfl fun j hj ↦ by rw [hbits j (Finset.mem_range.mp hj)]]

private def rowUniqueIdx (P : ℕ → Bool) (ℓ : ℕ) : ℕ :=
  ((List.range ℓ).filter fun j ↦ (List.range ℓ).any fun t ↦ decide (j < t) && P t).length

private lemma rowUniqueIdx_spec {P : ℕ → Bool} {ℓ : ℕ}
    (h1 : ((List.range ℓ).filter P).length = 1) :
    rowUniqueIdx P ℓ < ℓ ∧ ∀ j < ℓ, P j = true ↔ j = rowUniqueIdx P ℓ := by
  have hne : (List.range ℓ).filter P ≠ [] := fun h ↦ by rw [h] at h1; simp at h1
  rcases List.exists_cons_of_ne_nil hne with ⟨j₀, tl, hcons⟩
  have htl : tl = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg List.length hcons; rw [h1] at this; simpa using this.symm)
  subst htl
  have hj₀_mem : j₀ ∈ (List.range ℓ).filter P := by rw [hcons]; simp
  have hj₀_lt : j₀ < ℓ := List.mem_range.mp (List.mem_filter.mp hj₀_mem).1
  have hj₀_P : P j₀ = true := (List.mem_filter.mp hj₀_mem).2
  have huniq : ∀ j < ℓ, P j = true ↔ j = j₀ := fun j hj ↦
    ⟨fun hPj ↦ List.mem_singleton.mp (hcons ▸ List.mem_filter.mpr ⟨List.mem_range.mpr hj, hPj⟩),
     fun h ↦ h ▸ hj₀_P⟩
  have hru : rowUniqueIdx P ℓ = j₀ := by
    rw [rowUniqueIdx]
    have hpred : ∀ j ∈ List.range ℓ,
        ((List.range ℓ).any fun t ↦ decide (j < t) && P t) = decide (j < j₀) := fun j _ ↦ by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨t, ht, hjt, hPt⟩ ↦ by rwa [(huniq t ht).mp hPt] at hjt,
        fun h ↦ ⟨j₀, hj₀_lt, h, hj₀_P⟩⟩
    rw [List.filter_congr hpred, range_filter_lt_length ℓ j₀ (le_of_lt hj₀_lt)]
  rw [hru]; exact ⟨hj₀_lt, huniq⟩

private def permVal (w : List Bool) (L ℓ i : ℕ) : ℕ :=
  rowUniqueIdx (fun t ↦ w.getD (i * L + t) false) ℓ

private def assignVal (w : List Bool) (L ℓ r : ℕ) : ℕ :=
  rowUniqueIdx (fun t ↦ w.getD (L * L + r * L + t) false) ℓ

private def invCount (w : List Bool) (L ℓ : ℕ) : ℕ :=
  ((List.range (ℓ * ℓ)).filter fun p ↦
    decide (p / ℓ < p % ℓ) && decide (permVal w L ℓ (p % ℓ) < permVal w L ℓ (p / ℓ))).length

private def binColL (enc w : List Bool) (i j : ℕ) : ℕ :=
  let L := enc.length; let ℓ := decodeSmall enc 1; let m := totalToks enc - 2 - ℓ
  (if decide (j = 0) then i else 0) +
    ((List.range m).filter fun r ↦
      w.getD (L * L + r * L + i) false && readBinBit enc (2 + ℓ + r) j).length

private def binColR (enc w : List Bool) (i j : ℕ) : ℕ :=
  (if decide (j = 0) then permVal w enc.length (decodeSmall enc 1) i else 0) +
    (if readBinBit enc (2 + i) j then 1 else 0)

private def carryStep (q : (((List Bool × List Bool) × ℕ) × ℕ) × List Bool) : List Bool :=
  let enc := q.1.1.1.1; let w := q.1.1.1.2; let i := q.1.1.2; let j := q.1.2; let s := q.2
  let B := enc.length / 2; let kL := firstFalse s.tail; let kR := s.tail.length - kL - 1
  let sL := kL + binColL enc w i j; let sR := kR + binColR enc w i j
  encState (s.headD false && decide (sL % 2 = sR % 2))
    (min (sL / 2) (2 * B + 1)) (min (sR / 2) (2 * B + 1))

private def binSumEq (enc w : List Bool) (i : ℕ) : Bool :=
  let res := iterUnary carryStep (fun _ ↦ encState true 0 0) ((enc, w), i) (enc.length / 2)
  res.headD false && decide (firstFalse res.tail = res.tail.length - firstFalse res.tail - 1)

private lemma binSumEq_iff (enc w : List Bool) (i : ℕ)
    (hL : ∀ j < enc.length / 2, binColL enc w i j ≤ 2 * (enc.length / 2) + 1)
    (hR : ∀ j < enc.length / 2, binColR enc w i j ≤ 2 * (enc.length / 2) + 1) :
    binSumEq enc w i = true ↔
      (∑ j ∈ Finset.range (enc.length / 2), binColL enc w i j * 2 ^ j) =
      (∑ j ∈ Finset.range (enc.length / 2), binColR enc w i j * 2 ^ j) := by
  set B := enc.length / 2; set cL := binColL enc w i; set cR := binColR enc w i
  have hle : ∀ (c : ℕ → ℕ), (∀ j < B, c j ≤ 2 * B + 1) → ∀ t ≤ B, carryRec c t ≤ 2 * B + 1 := by
    intro c hc t; induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih => intro ht; rw [carryRec]; have := ih (by omega); have := hc t (by omega); omega
  have hinv : ∀ t ≤ B,
      iterUnary carryStep (fun _ ↦ encState true 0 0) ((enc, w), i) t =
        encState (decide (∀ r < t, (carryRec cL r + cL r) % 2 = (carryRec cR r + cR r) % 2))
          (carryRec cL t) (carryRec cR t) := by
    intro t; induction t with
    | zero => intro _; simp [carryRec]
    | succ t ih =>
      intro ht; rw [iterUnary_succ, ih (by omega)]; dsimp only [carryStep]
      obtain ⟨hd1, hd2, hd3⟩ := dec_encState
        (decide (∀ r < t, (carryRec cL r + cL r) % 2 = (carryRec cR r + cR r) % 2))
        (carryRec cL t) (carryRec cR t)
      rw [hd1, hd3, hd2]
      have hL' : (carryRec cL t + cL t) / 2 ≤ 2 * B + 1 := hle cL hL (t + 1) ht
      have hR' : (carryRec cR t + cR t) / 2 ≤ 2 * B + 1 := hle cR hR (t + 1) ht
      change encState _ (min ((carryRec cL t + cL t) / 2) (2 * B + 1))
        (min ((carryRec cR t + cR t) / 2) (2 * B + 1)) = _
      rw [min_eq_left hL', min_eq_left hR']
      congr 1; apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨hp, hc⟩ r hr ↦ ?_, fun h ↦ ⟨fun r hr ↦ h r (by omega), h t (by omega)⟩⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · exact hp r hlt
      · exact hc
  rw [binSumEq, hinv B le_rfl]
  obtain ⟨hd1, hd2, hd3⟩ := dec_encState
    (decide (∀ r < B, (carryRec cL r + cL r) % 2 = (carryRec cR r + cR r) % 2))
    (carryRec cL B) (carryRec cR B)
  rw [hd1, hd3, hd2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact carry_check_iff_sum_eq cL cR B

end CarryAndMatrix

/-! ### Section 3: Witness Verifier and Polynomial-Time Computability -/
section Verifier

private def verifyChar (targetParity : Bool) (enc w : List Bool) : Bool :=
  let L := enc.length; let ℓ := decodeSmall enc 1; let m := totalToks enc - 2 - ℓ
  let padSigma := (List.range L).all fun i ↦ (List.range L).all fun j ↦
    (decide (i < ℓ) && decide (j < ℓ)) || !(w.getD (i * L + j) false)
  let padK := (List.range L).all fun r ↦ (List.range L).all fun i ↦
    (decide (r < m) && decide (i < ℓ)) || !(w.getD (L * L + r * L + i) false)
  let rowSigma := (List.range ℓ).all fun i ↦
    decide (((List.range ℓ).filter fun j ↦ w.getD (i * L + j) false).length = 1)
  let colSigma := (List.range ℓ).all fun j ↦
    decide (((List.range ℓ).filter fun i ↦ w.getD (i * L + j) false).length = 1)
  let rowK := (List.range m).all fun r ↦
    decide (((List.range ℓ).filter fun i ↦ w.getD (L * L + r * L + i) false).length = 1)
  let binChk := (List.range ℓ).all fun i ↦ binSumEq enc w i
  let parChk := decide (invCount w L ℓ % 2 = 1) == targetParity
  padSigma && padK && rowSigma && colSigma && rowK && binChk && parChk

private lemma pfirstFalse : ComputableInPolyTime BoolList unaryUnit firstFalse :=
  (computableInPolyTime_length BoolList).count_lt
    ((psnd.comp computableInPolyTime_succ_unary).forall_lt (pgetD (pfst.comp pfst) psnd))

private lemma ppermVal {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {w : α → List Bool} {L ℓ i : α → ℕ}
    (hw : ComputableInPolyTime ea BoolList w) (hL : ComputableInPolyTime ea unaryUnit L)
    (hℓ : ComputableInPolyTime ea unaryUnit ℓ) (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ permVal (w x) (L x) (ℓ x) (i x)) :=
  hℓ.count_lt ((pfst.comp hℓ).exists_lt ((plt (pfst.comp psnd) psnd).and
    (pgetD ((pfst.comp pfst).comp hw)
      (padd (pmul ((pfst.comp pfst).comp hi) ((pfst.comp pfst).comp hL)) psnd))))

private lemma pverifyChar (targetParity : Bool) :
    ComputableInPolyTime (encodeProdList BoolList BoolList) encodeBool
      (fun p : List Bool × List Bool ↦ verifyChar targetParity p.1 p.2) := by
  let encP := encodeProdList BoolList BoolList
  have hEnc : ComputableInPolyTime encP BoolList (fun p : List Bool × List Bool ↦ p.1) := pfst
  have hW : ComputableInPolyTime encP BoolList (fun p : List Bool × List Bool ↦ p.2) := psnd
  have hL := hEnc.comp (computableInPolyTime_length BoolList)
  have hB := pdiv hL (pconst encP unaryUnit 2)
  have hℓ := (hEnc.prodMk (pconst encP unaryUnit 1)).comp pdecodeSmall
  have hm := psub (psub (ptokIdx hEnc hB) (pconst encP unaryUnit 2)) hℓ
  have hpadSigma := hL.forall_lt ((pfst.comp hL).forall_lt
    (((plt (pfst.comp psnd) ((pfst.comp pfst).comp hℓ)).and
      (plt psnd ((pfst.comp pfst).comp hℓ))).or
      (pgetD ((pfst.comp pfst).comp hW)
        (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hL)) psnd)).not))
  have hpadK := hL.forall_lt ((pfst.comp hL).forall_lt
    (((plt (pfst.comp psnd) ((pfst.comp pfst).comp hm)).and
      (plt psnd ((pfst.comp pfst).comp hℓ))).or
      (pgetD ((pfst.comp pfst).comp hW)
        (padd (padd (pmul ((pfst.comp pfst).comp hL) ((pfst.comp pfst).comp hL))
          (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hL))) psnd)).not))
  have hrowSigma := hℓ.forall_lt (peq ((pfst.comp hℓ).count_lt
    (pgetD ((pfst.comp pfst).comp hW)
      (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hL)) psnd))) (pconst _ unaryUnit 1))
  have hcolSigma := hℓ.forall_lt (peq ((pfst.comp hℓ).count_lt
    (pgetD ((pfst.comp pfst).comp hW)
      (padd (pmul psnd ((pfst.comp pfst).comp hL)) (pfst.comp psnd)))) (pconst _ unaryUnit 1))
  have hrowK := hm.forall_lt (peq ((pfst.comp hℓ).count_lt
    (pgetD ((pfst.comp pfst).comp hW)
      (padd (padd (pmul ((pfst.comp pfst).comp hL) ((pfst.comp pfst).comp hL))
        (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hL))) psnd))) (pconst _ unaryUnit 1))
  let encI := encodeProdList encP unaryUnit
  let encS := encodeProdList (encodeProdList encI unaryUnit) BoolList
  have hP_S : ComputableInPolyTime encS encP (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hI_S : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hJ_S : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hE_S := hP_S.comp hEnc; have hW_S := hP_S.comp hW; have hL_S := hP_S.comp hL
  have hB_S := hP_S.comp hB; have hℓ_S := hP_S.comp hℓ; have hm_S := hP_S.comp hm
  have hcL : ComputableInPolyTime encS unaryUnit
      (fun q ↦ binColL q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2) :=
    padd (ComputableInPolyTime.ite (peq hJ_S (pconst _ unaryUnit 0)) hI_S (pconst _ unaryUnit 0))
      (hm_S.count_lt ((pgetD (pfst.comp hW_S)
        (padd (padd (pmul (pfst.comp hL_S) (pfst.comp hL_S)) (pmul psnd (pfst.comp hL_S)))
          (pfst.comp hI_S))).and
        (preadBinBit (pfst.comp hE_S)
          (padd (padd (pconst _ unaryUnit 2) (pfst.comp hℓ_S)) psnd) (pfst.comp hJ_S))))
  have hcR : ComputableInPolyTime encS unaryUnit
      (fun q ↦ binColR q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2) :=
    padd (ComputableInPolyTime.ite (peq hJ_S (pconst _ unaryUnit 0))
        (ppermVal hW_S hL_S hℓ_S hI_S) (pconst _ unaryUnit 0))
      (ComputableInPolyTime.ite (preadBinBit hE_S (padd (pconst _ unaryUnit 2) hI_S) hJ_S)
        (pconst _ unaryUnit 1) (pconst _ unaryUnit 0))
  have hTail : ComputableInPolyTime encS BoolList (fun q ↦ q.2.tail) :=
    psnd.comp computableInPolyTime_list_tail
  have hKL := hTail.comp pfirstFalse
  have hKR := psub (psub (hTail.comp (computableInPolyTime_length BoolList)) hKL)
    (pconst _ unaryUnit 1)
  have hsL := padd hKL hcL; have hsR := padd hKR hcR
  have hcap := padd (pmul (pconst _ unaryUnit 2) hB_S) (pconst _ unaryUnit 1)
  have hok' := (psnd.comp computableInPolyTime_list_headD).and
    (peq (pmod hsL (pconst _ unaryUnit 2)) (pmod hsR (pconst _ unaryUnit 2)))
  have hkL' := pmin (pdiv hsL (pconst _ unaryUnit 2)) hcap
  have hkR' := pmin (pdiv hsR (pconst _ unaryUnit 2)) hcap
  have hcarryStep : ComputableInPolyTime encS BoolList carryStep :=
    (pcons hok' (pappend ((hkL'.prodMk (pconst _ encodeBool true)).comp
        computableInPolyTime_list_replicate)
      (pcons (pconst _ encodeBool false)
        ((hkR'.prodMk (pconst _ encodeBool true)).comp computableInPolyTime_list_replicate)))).of_eq
      fun _ ↦ rfl
  let S : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  have hiter : ComputableInPolyTime encI BoolList
      (fun q ↦ iterUnary carryStep (fun _ ↦ encState true 0 0) q (q.1.1.length / 2)) :=
    (pfst.comp hB).iterate_unary (pconst encI BoolList (encState true 0 0)) hcarryStep S
      fun ⟨⟨enc, w⟩, i⟩ j _ ↦ by
        cases j with
        | zero => simp [encState, S]
        | succ j' =>
          rw [iterUnary_succ]; dsimp only [carryStep, encState]
          simp only [encP, List.length_cons, List.length_append, List.length_replicate, S,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            length_encodeProdList, length_unaryUnit, BoolList, id_eq]
          have h1 := Nat.min_le_right
            ((firstFalse (iterUnary carryStep (fun _ ↦ encState true 0 0) ((enc, w), i) j').tail +
              binColL enc w i j') / 2) (2 * (enc.length / 2) + 1)
          have h2 := Nat.min_le_right
            (((iterUnary carryStep (fun _ ↦ encState true 0 0) ((enc, w), i) j').tail.length -
              firstFalse (iterUnary carryStep (fun _ ↦ encState true 0 0) ((enc, w), i) j').tail - 1
              + binColR enc w i j') / 2) (2 * (enc.length / 2) + 1)
          omega
  have hbinSumEq : ComputableInPolyTime encI encodeBool (fun q ↦ binSumEq q.1.1 q.1.2 q.2) :=
    (hiter.comp computableInPolyTime_list_headD).and
      (peq ((hiter.comp computableInPolyTime_list_tail).comp pfirstFalse)
        (psub (psub ((hiter.comp computableInPolyTime_list_tail).comp
          (computableInPolyTime_length BoolList))
          ((hiter.comp computableInPolyTime_list_tail).comp pfirstFalse)) (pconst _ unaryUnit 1)))
  have hinvCnt : ComputableInPolyTime encP unaryUnit
      (fun p ↦ invCount p.2 p.1.length (decodeSmall p.1 1)) :=
    (pmul hℓ hℓ).count_lt
      ((plt (pdiv psnd (pfst.comp hℓ)) (pmod psnd (pfst.comp hℓ))).and
        (plt (ppermVal (pfst.comp hW) (pfst.comp hL) (pfst.comp hℓ) (pmod psnd (pfst.comp hℓ)))
          (ppermVal (pfst.comp hW) (pfst.comp hL) (pfst.comp hℓ) (pdiv psnd (pfst.comp hℓ)))))
  have hparChk := (peq (pmod hinvCnt (pconst encP unaryUnit 2)) (pconst encP unaryUnit 1)).beq_bool
    (pconst encP encodeBool targetParity)
  exact (((((hpadSigma.and hpadK).and hrowSigma).and hcolSigma).and hrowK).and
    (hℓ.forall_lt hbinSumEq)).and hparChk

end Verifier

/-! ### Section 4: Witness Bijection and Binary `GapP` Upper Bound -/
section BinaryGapP

private def encodeMatrix (L R C : ℕ) (f : Fin R → Fin C) : List Bool :=
  List.ofFn fun idx : Fin (L * L) ↦
    if h : idx.1 / L < R then decide ((f ⟨idx.1 / L, h⟩).1 = idx.1 % L) else false

private lemma encodeMatrix_getD {L R C : ℕ} (f : Fin R → Fin C) {i j : ℕ}
    (hi : i < L) (hj : j < L) :
    (encodeMatrix L R C f).getD (i * L + j) false =
      if h : i < R then decide ((f ⟨i, h⟩).1 = j) else false := by
  have hlt : i * L + j < L * L := by
    have := Nat.mul_le_mul_right L (show i + 1 ≤ L by omega); rw [Nat.add_one_mul] at this; omega
  have hdiv : (i * L + j) / L = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * L + j) % L = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [encodeMatrix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]),
    Option.getD_some, List.getElem_ofFn]
  simp only [hdiv, hmod]

private lemma invCount_eq_card_inversions {L ℓ : ℕ} {w : List Bool} {σ : Equiv.Perm (Fin ℓ)}
    (hσ : ∀ i : Fin ℓ, permVal w L ℓ i.1 = (σ i).1) :
    invCount w L ℓ = (Finset.univ.inversions σ).card := by
  rw [Finset.inversions_univ]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simp [invCount]
  · rw [invCount, range_filter_eq_fin_card]
    refine Finset.card_bij
      (fun (p : Fin (ℓ * ℓ)) _ ↦
        (⟨p.1 / ℓ, Nat.div_lt_of_lt_mul p.2⟩, ⟨p.1 % ℓ, Nat.mod_lt p.1 hℓpos⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hp ⊢
      refine ⟨hp.1, ?_⟩
      change (σ ⟨p.1 % ℓ, Nat.mod_lt p.1 hℓpos⟩).1 < (σ ⟨p.1 / ℓ, Nat.div_lt_of_lt_mul p.2⟩).1
      rw [← hσ, ← hσ]; exact hp.2
    · intro p₁ _ p₂ _ heq
      have hd : p₁.1 / ℓ = p₂.1 / ℓ := congrArg (fun q ↦ q.1.1) heq
      have hm : p₁.1 % ℓ = p₂.1 % ℓ := congrArg (fun q ↦ q.2.1) heq
      have h1 := Nat.div_add_mod p₁.1 ℓ; have h2 := Nat.div_add_mod p₂.1 ℓ
      rw [hd, hm] at h1; exact Fin.ext (by omega)
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hlt : i.1 * ℓ + j.1 < ℓ * ℓ := by
        have := Nat.mul_le_mul_right ℓ (show i.1 + 1 ≤ ℓ by omega)
        rw [Nat.add_one_mul] at this; omega
      have hd : (i.1 * ℓ + j.1) / ℓ = i.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hℓpos, Nat.div_eq_of_lt j.2, Nat.add_zero]
      have hm : (i.1 * ℓ + j.1) % ℓ = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      refine ⟨⟨i.1 * ℓ + j.1, hlt⟩, ?_, Prod.ext (Fin.ext hd) (Fin.ext hm)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
        hd, hm]
      exact ⟨hij.1, by rw [hσ j, hσ i]; exact hij.2⟩

private lemma card_verified_witnesses (x : CharPartitionInput) (b : Bool) :
    let lamL := partitionPartsList x.lam; let muL := partitionPartsList x.mu
    Nat.card {w : List Bool // w.length = 2 * (encodeCharPartitionBinary x).length ^ 2 ∧
      verifyChar b (encodeCharPartitionBinary x) w = true} =
    Nat.card {p : Equiv.Perm (Fin lamL.length) × (Fin muL.length → Fin lamL.length) //
      decide ((Finset.univ.inversions p.1).card % 2 = 1) = b ∧
      ∀ i : Fin lamL.length,
        (∑ r ∈ Finset.univ.filter (fun r : Fin muL.length ↦ p.2 r = i), muL[r]) + i.1 =
          lamL[i] + (p.1 i).1} := by
  set lamL := partitionPartsList x.lam; set muL := partitionPartsList x.mu
  set ℓ := lamL.length; set m := muL.length
  set ds : List ℕ := x.n :: ℓ :: (lamL ++ muL)
  set enc := encodeCharPartitionBinary x; set L := enc.length; set B := L / 2
  have henc : enc = encodeBinaryNatList ds := rfl
  have hL_ev : L = 2 * B := by have := (encBinList_len_props ds).1; rw [← henc] at this; omega
  have hB_sum : B = (ds.map fun d ↦ (encodeBinaryNat d).length + 1).sum := by
    simpa [B, L, henc] using (encBinList_len_props ds).2
  have hds_len : ds.length = 2 + ℓ + m := by simp [ds]; omega
  have hds_le_B : ds.length ≤ B := by
    rw [hB_sum]
    have haux : ∀ l : List ℕ, l.length ≤ (l.map fun d ↦ (encodeBinaryNat d).length + 1).sum := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp; omega
    exact haux ds
  have hB_pos : 0 < B := by omega
  have hℓ_lt_B : ℓ < B := by omega
  have hm_lt_B : m < B := by omega
  have htoks : totalToks enc = 2 + ℓ + m := by rw [henc, totalToks_encBinList, hds_len]
  have hdecℓ : decodeSmall enc 1 = ℓ := by
    have hle1 : ds[1]'(by omega) ≤ (encodeBinaryNatList ds).length / 2 := le_of_lt hℓ_lt_B
    exact decodeSmall_encBinList ds 1 (by omega) hle1
  have hL_eq : enc.length = L := rfl
  have hm_eq : totalToks enc - 2 - ℓ = m := by rw [htoks]; omega
  have hbit_le_B : ∀ k (hk : k < ds.length), (encodeBinaryNat ds[k]).length ≤ B := fun k hk ↦ by
    rw [hB_sum]
    have hmem : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.sum := fun l ↦ by
      induction l with | nil => intro _ h; simp at h | cons x xs ih =>
        intro a ha; rcases List.mem_cons.mp ha with rfl | h'
        · simp
        · have := ih a h'; simp; omega
    have hle := hmem (ds.map fun d ↦ (encodeBinaryNat d).length + 1)
      ((encodeBinaryNat ds[k]).length + 1)
      (List.mem_map.mpr ⟨ds[k], List.getElem_mem hk, rfl⟩)
    omega
  have hds_lam : ∀ i : Fin ℓ, ds[2 + i.1]'(by omega) = lamL[i] := fun i ↦ by
    have heq : 2 + i.1 = i.1 + 1 + 1 := by omega
    simp only [ds, heq, List.getElem_cons_succ, List.getElem_append_left i.2]; rfl
  have hds_mu : ∀ r : Fin m, ds[2 + ℓ + r.1]'(by omega) = muL[r] := fun r ↦ by
    have heq : 2 + ℓ + r.1 = (ℓ + r.1) + 1 + 1 := by omega
    have hsub : ℓ + r.1 - lamL.length = r.1 := by omega
    simp only [ds, heq, List.getElem_cons_succ, List.getElem_append_right (Nat.le_add_right ℓ r.1),
      hsub]; rfl
  have hsum_colL : ∀ (w : List Bool) (a : Fin m → Fin ℓ) (i : Fin ℓ),
      (∀ (r : Fin m) (k : Fin ℓ), w.getD (L * L + r.1 * L + k.1) false = decide (a r = k)) →
      (∑ j ∈ Finset.range B, binColL enc w i.1 j * 2 ^ j) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ a r = i), muL[r]) + i.1 := by
    intro w a i hK
    have hterm : ∀ j ∈ Finset.range B,
        binColL enc w i.1 j * 2 ^ j = (if j = 0 then i.1 else 0) +
          ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ a r = i),
            if (encodeBinaryNat muL[r]).getD j false then 2 ^ j else 0 := fun j _ ↦ by
      simp only [binColL, hL_eq, hdecℓ, hm_eq, Nat.add_mul]
      congr 1
      · by_cases hj0 : j = 0 <;> simp [hj0]
      · rw [range_filter_eq_fin_card, Finset.card_filter, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrb : readBinBit enc (2 + ℓ + r.1) j = (encodeBinaryNat muL[r]).getD j false := by
          simpa [henc, hds_mu r] using
            (binLen_and_readBinBit_encBinList ds (2 + ℓ + r.1) (by omega)).2 j
        rw [hK r i, hrb]
        by_cases h1 : a r = i
        · cases (encodeBinaryNat muL[r]).getD j false <;> simp [h1]
        · simp [h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr hB_pos), Finset.sum_comm, Nat.add_comm]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ sum_encodeBinaryNat_bits muL[r] B ?_
    simpa [hds_mu r] using hbit_le_B (2 + ℓ + r.1) (by omega)
  have hsum_colR : ∀ (w : List Bool) (σ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ),
      permVal w L ℓ i.1 = (σ i).1 →
      (∑ j ∈ Finset.range B, binColR enc w i.1 j * 2 ^ j) = lamL[i] + (σ i).1 := by
    intro w σ i hσi
    have hterm : ∀ j ∈ Finset.range B,
        binColR enc w i.1 j * 2 ^ j = (if j = 0 then (σ i).1 else 0) +
          (if (encodeBinaryNat lamL[i]).getD j false then 2 ^ j else 0) := fun j _ ↦ by
      have hrb : readBinBit enc (2 + i.1) j = (encodeBinaryNat lamL[i]).getD j false := by
        simpa [henc, hds_lam i] using (binLen_and_readBinBit_encBinList ds (2 + i.1) (by omega)).2 j
      simp only [binColR, hL_eq, hdecℓ, hrb, Nat.add_mul]
      rw [hσi]; congr 1
      · by_cases hj0 : j = 0 <;> simp [hj0]
      · cases (encodeBinaryNat lamL[i]).getD j false <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr hB_pos), Nat.add_comm]
    congr 1; refine sum_encodeBinaryNat_bits lamL[i] B ?_
    simpa [hds_lam i] using hbit_le_B (2 + i.1) (by omega)
  have hcol_bd : ∀ (w : List Bool) (i : ℕ), i < ℓ →
      (∀ j < B, binColL enc w i j ≤ 2 * B + 1) ∧ (∀ j < B, binColR enc w i j ≤ 2 * B + 1) := by
    intro w i hi; refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩
    · simp only [binColL, hL_eq, hdecℓ, hm_eq]
      have hlen : ((List.range m).filter fun r ↦
          w.getD (L * L + r * L + i) false && readBinBit enc (2 + ℓ + r) j).length ≤ m :=
        (List.length_filter_le _ _).trans_eq List.length_range
      split_ifs <;> omega
    · simp only [binColR, hL_eq, hdecℓ]
      have hlen : permVal w L ℓ i ≤ ℓ := (List.length_filter_le _ _).trans_eq List.length_range
      split_ifs <;> omega
  have htoFun_spec : ∀ (σ : Equiv.Perm (Fin ℓ)) (a : Fin m → Fin ℓ),
      let w := encodeMatrix L ℓ ℓ σ ++ encodeMatrix L m ℓ a
      w.length = 2 * L ^ 2 ∧
      (∀ i < L, ∀ j < L, w.getD (i * L + j) false =
        if h : i < ℓ then decide ((σ ⟨i, h⟩).1 = j) else false) ∧
      (∀ r < L, ∀ i < L, w.getD (L * L + r * L + i) false =
        if h : r < m then decide ((a ⟨r, h⟩).1 = i) else false) := by
    intro σ a
    have hw1 : (encodeMatrix L ℓ ℓ σ).length = L * L := by simp [encodeMatrix]
    have hw2 : (encodeMatrix L m ℓ a).length = L * L := by simp [encodeMatrix]
    refine ⟨by simp [hw1, hw2]; ring, fun i hi j hj ↦ ?_, fun r hr i hi ↦ ?_⟩
    · have hlt : i * L + j < L * L := by
        have := Nat.mul_le_mul_right L (show i + 1 ≤ L by omega)
        rw [Nat.add_one_mul] at this; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, encodeMatrix_getD σ hi hj]
    · have hlt : r * L + i < L * L := by
        have := Nat.mul_le_mul_right L (show r + 1 ≤ L by omega)
        rw [Nat.add_one_mul] at this; omega
      rw [List.getD_eq_getElem?_getD, Nat.add_assoc, List.getElem?_append_right (by omega), hw1,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, encodeMatrix_getD a hr hi]
  have hunpack : ∀ w, verifyChar b enc w = true →
      (∀ i < L, ∀ j < L, (i < ℓ ∧ j < ℓ) ∨ w.getD (i * L + j) false = false) ∧
      (∀ r < L, ∀ i < L, (r < m ∧ i < ℓ) ∨ w.getD (L * L + r * L + i) false = false) ∧
      (∀ i < ℓ, ((List.range ℓ).filter fun j ↦ w.getD (i * L + j) false).length = 1) ∧
      (∀ j < ℓ, ((List.range ℓ).filter fun i ↦ w.getD (i * L + j) false).length = 1) ∧
      (∀ r < m, ((List.range ℓ).filter fun i ↦ w.getD (L * L + r * L + i) false).length = 1) ∧
      (∀ i < ℓ, binSumEq enc w i = true) ∧
      decide (invCount w L ℓ % 2 = 1) = b := fun w hVw ↦ by
    simp only [verifyChar, hL_eq, hdecℓ, hm_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hVw
    exact ⟨hVw.1.1.1.1.1.1, hVw.1.1.1.1.1.2, hVw.1.1.1.1.2, hVw.1.1.1.2, hVw.1.1.2, hVw.1.2, hVw.2⟩
  let toW : {p : Equiv.Perm (Fin ℓ) × (Fin m → Fin ℓ) //
        decide ((Finset.univ.inversions p.1).card % 2 = 1) = b ∧
        ∀ i : Fin ℓ, (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ p.2 r = i), muL[r]) + i.1 =
          lamL[i] + (p.1 i).1} →
      {w : List Bool // w.length = 2 * L ^ 2 ∧ verifyChar b enc w = true} :=
    fun ⟨⟨σ, a⟩, hpar, hsum⟩ ↦
    let w := encodeMatrix L ℓ ℓ σ ++ encodeMatrix L m ℓ a
    ⟨w, (htoFun_spec σ a).1, by
      obtain ⟨_, hS, hK⟩ := htoFun_spec σ a
      have hcnt1 : ∀ (n k : ℕ), k < n →
          ((List.range n).filter fun j ↦ decide (k = j)).length = 1 := fun n k hk ↦ by
        rw [range_filter_eq_fin_card]
        have : (Finset.univ.filter fun j : Fin n ↦ decide (k = j.1) = true) = {⟨k, hk⟩} := by
          ext j; simp [Fin.ext_iff, eq_comm]
        rw [this, Finset.card_singleton]
      have hrowS : ∀ i < ℓ,
          ((List.range ℓ).filter fun j ↦ w.getD (i * L + j) false).length = 1 := fun i hi ↦ by
        rw [List.filter_congr fun j hj ↦ by
          rw [hS i (by omega) j (by have := List.mem_range.mp hj; omega), dite_eq_left hi]]
        exact hcnt1 ℓ (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
      have hcolS : ∀ j < ℓ,
          ((List.range ℓ).filter fun i ↦ w.getD (i * L + j) false).length = 1 := fun j hj ↦ by
        rw [List.filter_congr (q := fun i ↦ decide ((σ.symm ⟨j, hj⟩).1 = i)) fun i hi ↦ by
          have hi' := List.mem_range.mp hi
          rw [hS i (by omega) j (by omega), dite_eq_left hi', decide_eq_decide]
          exact ⟨fun h ↦ by
              have h' : σ ⟨i, hi'⟩ = ⟨j, hj⟩ := Fin.ext h
              simpa using (congrArg (fun x ↦ (σ.symm x).1) h').symm,
            fun h ↦ by
              have h' : σ.symm ⟨j, hj⟩ = ⟨i, hi'⟩ := Fin.ext h
              simpa using (congrArg (fun x ↦ (σ x).1) h').symm⟩]
        exact hcnt1 ℓ (σ.symm ⟨j, hj⟩).1 (σ.symm ⟨j, hj⟩).2
      have hrowK' : ∀ r < m,
          ((List.range ℓ).filter fun i ↦ w.getD (L * L + r * L + i) false).length = 1 :=
        fun r hr ↦ by
        rw [List.filter_congr fun i hi ↦ by
          rw [hK r (by omega) i (by have := List.mem_range.mp hi; omega), dite_eq_left hr]]
        exact hcnt1 ℓ (a ⟨r, hr⟩).1 (a ⟨r, hr⟩).2
      have hperm : ∀ i : Fin ℓ, permVal w L ℓ i.1 = (σ i).1 := fun i ↦ by
        have hr := (rowUniqueIdx_spec (hrowS i.1 i.2)).2 (σ i).1 (σ i).2
        rw [hS i.1 (by omega) (σ i).1 (by have := (σ i).2; omega), dite_eq_left i.2] at hr
        exact (hr.mp (decide_eq_true rfl)).symm
      have hK_eq : ∀ (r : Fin m) (i : Fin ℓ),
          w.getD (L * L + r.1 * L + i.1) false = decide (a r = i) := fun r i ↦ by
        rw [hK r.1 (by omega) i.1 (by omega), dite_eq_left r.2]
        exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
      simp only [verifyChar, hL_eq, hdecℓ, hm_eq, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, hrowS⟩, hcolS⟩, hrowK'⟩, fun i hi ↦ ?_⟩, ?_⟩
      · intro i hi j hj; by_cases h1 : i < ℓ ∧ j < ℓ
        · exact Or.inl h1
        · right; rw [hS i hi j hj]; split_ifs with hi'
          · exact decide_eq_false (by have := (σ ⟨i, hi'⟩).2; omega)
          · rfl
      · intro r hr i hi; by_cases h1 : r < m ∧ i < ℓ
        · exact Or.inl h1
        · right; rw [hK r hr i hi]; split_ifs with hr'
          · exact decide_eq_false (by have := (a ⟨r, hr'⟩).2; omega)
          · rfl
      · rw [binSumEq_iff enc w i (hcol_bd w i hi).1 (hcol_bd w i hi).2,
          hsum_colL w a ⟨i, hi⟩ hK_eq, hsum_colR w σ ⟨i, hi⟩ (hperm ⟨i, hi⟩)]
        exact hsum ⟨i, hi⟩
      · rw [invCount_eq_card_inversions hperm]; exact hpar⟩
  let fromW : {w : List Bool // w.length = 2 * L ^ 2 ∧ verifyChar b enc w = true} →
      {p : Equiv.Perm (Fin ℓ) × (Fin m → Fin ℓ) //
        decide ((Finset.univ.inversions p.1).card % 2 = 1) = b ∧
        ∀ i : Fin ℓ, (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ p.2 r = i), muL[r]) + i.1 =
          lamL[i] + (p.1 i).1} := fun ⟨w, _, hVw⟩ ↦
    let h := hunpack w hVw
    let fS : Fin ℓ → Fin ℓ := fun i ↦ ⟨permVal w L ℓ i.1, (rowUniqueIdx_spec (h.2.2.1 i.1 i.2)).1⟩
    let hfS_inj : Function.Injective fS := fun i₁ i₂ heq ↦ by
      have h1 : w.getD (i₁.1 * L + (fS i₁).1) false = true :=
        ((rowUniqueIdx_spec (h.2.2.1 i₁.1 i₁.2)).2 _ (fS i₁).2).mpr rfl
      have h2 : w.getD (i₂.1 * L + (fS i₁).1) false = true :=
        ((rowUniqueIdx_spec (h.2.2.1 i₂.1 i₂.2)).2 _ (fS i₁).2).mpr (congrArg Fin.val heq)
      have hc := (rowUniqueIdx_spec (h.2.2.2.1 (fS i₁).1 (fS i₁).2)).2
      exact Fin.ext (((hc i₁.1 i₁.2).mp h1).trans ((hc i₂.1 i₂.2).mp h2).symm)
    let σ : Equiv.Perm (Fin ℓ) := Equiv.ofBijective fS (Finite.injective_iff_bijective.mp hfS_inj)
    let a : Fin m → Fin ℓ := fun r ↦
      ⟨assignVal w L ℓ r.1, (rowUniqueIdx_spec (h.2.2.2.2.1 r.1 r.2)).1⟩
    ⟨(σ, a), by
      have hpar := h.2.2.2.2.2.2
      rwa [← invCount_eq_card_inversions (fun _ ↦ rfl)], fun i ↦ by
      have ha_eq : ∀ (r : Fin m) (k : Fin ℓ),
          w.getD (L * L + r.1 * L + k.1) false = decide (a r = k) := fun r k ↦
        Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq]
          exact ((rowUniqueIdx_spec (h.2.2.2.2.1 r.1 r.2)).2 k.1 k.2).trans
            (by rw [Fin.ext_iff]; exact eq_comm))
      have hbi := h.2.2.2.2.2.1 i.1 i.2
      rwa [binSumEq_iff enc w i.1 (hcol_bd w i.1 i.2).1 (hcol_bd w i.1 i.2).2,
        hsum_colL w a i ha_eq, hsum_colR w σ i rfl] at hbi⟩
  refine Nat.card_congr
    { toFun := fromW, invFun := toW
      left_inv := fun ⟨w, hwlen, hVw⟩ ↦ Subtype.ext (by
        obtain ⟨hpadS, hpadK, hrowS, _, hrowK', _, _⟩ := hunpack w hVw
        set p := fromW ⟨w, hwlen, hVw⟩
        obtain ⟨hlen2, hS2, hK2⟩ := htoFun_spec p.1.1 p.1.2
        refine List.ext_getElem (by rw [hlen2, hwlen]) fun idx hidx _ ↦ ?_
        have hget : ∀ (u : List Bool) (hu : idx < u.length), u[idx]'hu = u.getD idx false :=
          fun u hu ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; rfl
        change (encodeMatrix L ℓ ℓ p.1.1 ++ encodeMatrix L m ℓ p.1.2)[idx]'hidx = _
        rw [hget _ hidx, hget w (hwlen.symm ▸ (hlen2 ▸ hidx))]
        by_cases hfirst : idx < L * L
        · set i := idx / L; set j := idx % L
          have hi : i < L := Nat.div_lt_of_lt_mul hfirst
          have hj : j < L := Nat.mod_lt idx (by omega)
          have hidx_eq : i * L + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx L
          rw [← hidx_eq, hS2 i hi j hj]
          by_cases hiℓ : i < ℓ
          · rw [dite_eq_left hiℓ]; by_cases hjℓ : j < ℓ
            · exact Bool.eq_iff_iff.mpr (by
                simp only [decide_eq_true_eq]
                exact eq_comm.trans ((rowUniqueIdx_spec (hrowS i hiℓ)).2 j hjℓ).symm)
            · rw [(hpadS i hi j hj).resolve_left fun h ↦ hjℓ h.2,
                decide_eq_false (by have := (p.1.1 ⟨i, hiℓ⟩).2; omega)]
          · rw [dite_eq_right hiℓ]; exact ((hpadS i hi j hj).resolve_left fun h ↦ hiℓ h.1).symm
        · set q := idx - L * L; set r := q / L; set i := q % L
          have hq : q < L * L := by rw [hlen2, sq] at hidx; omega
          have hr : r < L := Nat.div_lt_of_lt_mul hq; have hi : i < L := Nat.mod_lt q (by omega)
          have hidx_eq : L * L + r * L + i = idx := by
            have hdm : r * L + i = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q L
            omega
          rw [← hidx_eq, hK2 r hr i hi]
          by_cases hrm : r < m
          · rw [dite_eq_left hrm]; by_cases hiℓ : i < ℓ
            · exact Bool.eq_iff_iff.mpr (by
                simp only [decide_eq_true_eq]
                exact eq_comm.trans ((rowUniqueIdx_spec (hrowK' r hrm)).2 i hiℓ).symm)
            · rw [(hpadK r hr i hi).resolve_left fun h ↦ hiℓ h.2,
                decide_eq_false (by have := (p.1.2 ⟨r, hrm⟩).2; omega)]
          · rw [dite_eq_right hrm]; exact ((hpadK r hr i hi).resolve_left fun h ↦ hrm h.1).symm)
      right_inv := fun ⟨⟨σ, a⟩, hpar, hsum⟩ ↦ Subtype.ext (by
        obtain ⟨_, hS, hK⟩ := htoFun_spec σ a
        obtain ⟨_, _, hrowS, _, hrowK', _, _⟩ := hunpack _ (toW ⟨⟨σ, a⟩, hpar, hsum⟩).2.2
        refine Prod.ext (Equiv.ext fun i ↦ Fin.ext ?_) (funext fun r ↦ Fin.ext ?_)
        · have hr := (rowUniqueIdx_spec (hrowS i.1 i.2)).2 (σ i).1 (σ i).2
          have hσi : (σ i).1 < ℓ := (σ i).2
          rw [hS i.1 (by omega) (σ i).1 (by omega), dite_eq_left i.2] at hr
          exact (hr.mp (decide_eq_true rfl)).symm
        · have hr := (rowUniqueIdx_spec (hrowK' r.1 r.2)).2 (a r).1 (a r).2
          have har : (a r).1 < ℓ := (a r).2
          rw [hK r.1 (by omega) (a r).1 (by omega), dite_eq_left r.2] at hr
          exact (hr.mp (decide_eq_true rfl)).symm) }

/-- Symmetric group character evaluation `χ^λ(μ)` in binary partition encoding belongs to
`GapP`. -/
theorem charPartitionVal_inGapP_binary :
    Computability.InExactGapP encodeCharPartitionBinary charPartitionVal := by
  let q : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 2
  have hEncP : ComputableInPolyTime encodeCharPartitionBinary BoolList encodeCharPartitionBinary :=
    (computableInPolyTime_id BoolList).reencode fun _ ↦ rfl
  have hV : ∀ b : Bool, ComputableInPolyTime (encodeProdList encodeCharPartitionBinary BoolList)
      encodeBool (fun p ↦ verifyChar b (encodeCharPartitionBinary p.1) p.2) := fun b ↦
    ((pfst.comp hEncP).prodMk psnd).comp (pverifyChar b)
  let fPos (x : CharPartitionInput) : ℕ :=
    Nat.card {w : List Bool // w.length = q.eval (encodeCharPartitionBinary x).length ∧
      verifyChar false (encodeCharPartitionBinary x) w = true}
  let fNeg (x : CharPartitionInput) : ℕ :=
    Nat.card {w : List Bool // w.length = q.eval (encodeCharPartitionBinary x).length ∧
      verifyChar true (encodeCharPartitionBinary x) w = true}
  refine inExactGapP_iff.mpr ⟨fPos, fNeg,
    inExactSharpP_iff.mpr ⟨q, _, hV false, fun _ ↦ rfl⟩,
    inExactSharpP_iff.mpr ⟨q, _, hV true, fun _ ↦ rfl⟩, fun x ↦ ?_⟩
  set lamL := partitionPartsList x.lam; set muL := partitionPartsList x.mu
  have hq_eval : q.eval (encodeCharPartitionBinary x).length =
      2 * (encodeCharPartitionBinary x).length ^ 2 := by simp [q]
  have hf_eq : ∀ b : Bool,
      Nat.card {w : List Bool // w.length = q.eval (encodeCharPartitionBinary x).length ∧
        verifyChar b (encodeCharPartitionBinary x) w = true} =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin lamL.length) ↦
          decide ((Finset.univ.inversions σ).card % 2 = 1) = b),
        orderedSetPartitionCount muL (shiftedBinSizes x.lam lamL.length σ) := by
    intro b
    rw [hq_eval, card_verified_witnesses x b, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsplit : ∀ σ : Equiv.Perm (Fin lamL.length),
        orderedSetPartitionCount muL (shiftedBinSizes x.lam lamL.length σ) =
        (Finset.univ.filter fun a : Fin muL.length → Fin lamL.length ↦
          ∀ i : Fin lamL.length,
            (∑ r ∈ Finset.univ.filter (fun r : Fin muL.length ↦ a r = i), muL[r]) + i.1 =
              lamL[i] + (σ i).1).card := fun σ ↦ by
      rw [orderedSetPartitionCount_eq_card_filter]
      let eI : Fin (shiftedBinSizes x.lam lamL.length σ).length ≃ Fin lamL.length :=
        finCongr (shiftedBinSizes_length x.lam lamL.length σ)
      let e : (Fin muL.length → Fin (shiftedBinSizes x.lam lamL.length σ).length) ≃
          (Fin muL.length → Fin lamL.length) := Equiv.arrowCongr (Equiv.refl _) eI
      have hcond : ∀ f, (∀ i : Fin (shiftedBinSizes x.lam lamL.length σ).length,
          (∑ r ∈ Finset.univ.filter (fun r : Fin muL.length ↦ f r = i), (muL[r] : ℤ)) =
            (shiftedBinSizes x.lam lamL.length σ)[i]) ↔
          (∀ i : Fin lamL.length,
            (∑ r ∈ Finset.univ.filter (fun r : Fin muL.length ↦ e f r = i), muL[r]) + i.1 =
              lamL[i] + (σ i).1) := fun f ↦ by
        refine eI.forall_congr_left.trans (forall_congr' fun i ↦ ?_)
        have hfilt : Finset.univ.filter (fun r : Fin muL.length ↦ e f r = i) =
            Finset.univ.filter (fun r : Fin muL.length ↦ f r = eI.symm i) := by
          ext r; simp [e, eI, Fin.ext_iff]
        have hget : (shiftedBinSizes x.lam lamL.length σ)[eI.symm i] =
            (lamL[i] : ℤ) + (σ i : ℤ) - (i : ℤ) := by
          simp [eI, lamL, List.getElem?_eq_getElem i.2]
        rw [hfilt, hget]
        have hcast : (∑ r ∈ Finset.univ.filter (fun r : Fin muL.length ↦ f r = eI.symm i),
            (muL[r] : ℤ)) =
            ((∑ r ∈ Finset.univ.filter (fun r : Fin muL.length ↦ f r = eI.symm i), muL[r] : ℕ) : ℤ)
          := (Nat.cast_sum _ _).symm
        rw [hcast]; omega
      refine Finset.card_bij (fun f _ ↦ e f)
        (fun f hf ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← hcond] using hf)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun a ha ↦ ⟨e.symm a, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact (hcond (e.symm a)).mpr (by simpa using ha), e.apply_symm_apply a⟩)
    simp_rw [hsplit]; rw [← Finset.card_sigma]
    exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun _ hp ↦ by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] using hp)
      (fun _ _ _ _ h ↦ Prod.ext (Sigma.mk.inj_iff.mp h).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      (fun ⟨σ, a⟩ hp ↦ ⟨(σ, a), by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp, rfl⟩)
  dsimp only [fPos, fNeg]
  have hval : charPartitionVal x = TauCeti.spechtCharValue x.lam x.mu := rfl
  have hlamL_len : x.lam.parts.card ≤ lamL.length := by
    rw [← ofList_partitionPartsList x.lam, Multiset.coe_card]
  rw [hf_eq false, hf_eq true, hval,
    spechtCharValue_eq_sum_sign_orderedSetPartitionCount_of_parts x.lam x.mu
      hlamL_len (ofList_partitionPartsList x.mu),
    Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin lamL.length)))
      (fun σ ↦ decide ((Finset.univ.inversions σ).card % 2 = 1) = false),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have h0 : (Finset.univ.inversions σ).card % 2 = 0 := by
      have := (Finset.mem_filter.mp hσ).2; simp only [decide_eq_false_iff_not] at this; omega
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion σ, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Even.neg_one_pow (Nat.even_iff.mpr h0), one_mul]
  · refine Finset.sum_congr (by ext σ; simp) fun σ hσ ↦ ?_
    have h1 : (Finset.univ.inversions σ).card % 2 = 1 :=
      of_decide_eq_true (Finset.mem_filter.mp hσ).2
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion σ, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Odd.neg_one_pow (Nat.odd_iff.mpr h1), neg_one_mul]

end BinaryGapP

/-! ### Section 5: Upper-Bound Corollaries Across Encodings (`GapP`, `C_=P`, `PP`) -/
section Corollaries

/-- Character evaluation `χ^λ(μ)` in unary partition encoding belongs to `GapP`. -/
theorem charPartitionVal_inGapP_unary :
    Computability.InExactGapP encodeCharPartitionUnary charPartitionVal :=
  (charPartitionVal_inGapP_binary.comp computableInPolyTime_partitionUnary_to_binary).of_eq
    fun _ ↦ rfl

/-- Character evaluation `χ^λ(π)` in unary permutation encoding belongs to `GapP`. -/
theorem charPermVal_inGapP_unary :
    Computability.InExactGapP encodeCharPermUnary charPermVal :=
  (charPartitionVal_inGapP_unary.comp computableInPolyTime_toPartitionInput).of_eq
    charPartitionVal_toPartitionInput

/-- Squared character `(χ^λ(μ))^2` in binary partition encoding belongs to `GapP`. -/
theorem charSqPartitionVal_inGapP_binary :
    Computability.InExactGapP encodeCharPartitionBinary (fun x ↦ (charSqPartitionVal x : ℤ)) :=
  charPartitionVal_inGapP_binary.sq.of_eq fun x ↦ by
    simp only [charSqPartitionVal, Nat.cast_pow, Int.natAbs_sq]

/-- Squared character `(χ^λ(μ))^2` in unary partition encoding belongs to `GapP`. -/
theorem charSqPartitionVal_inGapP_unary :
    Computability.InExactGapP encodeCharPartitionUnary (fun x ↦ (charSqPartitionVal x : ℤ)) :=
  charPartitionVal_inGapP_unary.sq.of_eq fun x ↦ by
    simp only [charSqPartitionVal, Nat.cast_pow, Int.natAbs_sq]

/-- Squared character `(χ^λ(π))^2` in unary permutation encoding belongs to `GapP`. -/
theorem charSqPermVal_inGapP_unary :
    Computability.InExactGapP encodeCharPermUnary (fun x ↦ (charSqPermVal x : ℤ)) :=
  charPermVal_inGapP_unary.sq.of_eq fun x ↦ by
    simp only [charSqPermVal, Nat.cast_pow, Int.natAbs_sq]

/-- Character vanishing `{ (n, λ, μ) | χ^λ(μ) = 0 }` in binary partition encoding is in `C_=P`. -/
theorem charZeroPartitionLang_inCeqP_binary :
    Computability.InCeqP encodeCharPartitionBinary charZeroPartitionLang :=
  inCeqP_iff.mpr ⟨charPartitionVal, charPartitionVal_inGapP_binary, fun _ ↦ Iff.rfl⟩

/-- Character vanishing `{ (n, λ, μ) | χ^λ(μ) = 0 }` in unary partition encoding is in `C_=P`. -/
theorem charZeroPartitionLang_inCeqP_unary :
    Computability.InCeqP encodeCharPartitionUnary charZeroPartitionLang :=
  inCeqP_iff.mpr ⟨charPartitionVal, charPartitionVal_inGapP_unary, fun _ ↦ Iff.rfl⟩

/-- Character vanishing `{ (n, λ, π) | χ^λ(π) = 0 }` in unary permutation encoding is in `C_=P`. -/
theorem charZeroPermLang_inCeqP_unary :
    Computability.InCeqP encodeCharPermUnary charZeroPermLang :=
  inCeqP_iff.mpr ⟨charPermVal, charPermVal_inGapP_unary, fun _ ↦ Iff.rfl⟩

/-- Character nonnegativity `{ (n, λ, μ) | χ^λ(μ) ≥ 0 }` in binary partition encoding is in
`PP`. -/
theorem charNonnegPartitionLang_inPP_binary :
    Computability.InPP encodeCharPartitionBinary charNonnegPartitionLang :=
  inPP_iff.mpr ⟨charPartitionVal, charPartitionVal_inGapP_binary, fun _ ↦ Iff.rfl⟩

/-- Character nonnegativity `{ (n, λ, μ) | χ^λ(μ) ≥ 0 }` in unary partition encoding is in `PP`. -/
theorem charNonnegPartitionLang_inPP_unary :
    Computability.InPP encodeCharPartitionUnary charNonnegPartitionLang :=
  inPP_iff.mpr ⟨charPartitionVal, charPartitionVal_inGapP_unary, fun _ ↦ Iff.rfl⟩

/-- Character nonnegativity `{ (n, λ, π) | χ^λ(π) ≥ 0 }` in unary permutation encoding is in
`PP`. -/
theorem charNonnegPermLang_inPP_unary :
    Computability.InPP encodeCharPermUnary charNonnegPermLang :=
  inPP_iff.mpr ⟨charPermVal, charPermVal_inGapP_unary, fun _ ↦ Iff.rfl⟩

end Corollaries

end Papers.arxiv_2207_05423
