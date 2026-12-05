module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.Reduction

import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-Time Complexity of the Appendix A Coprime-Radical Reduction (`arXiv:2202.07961`)

This module proves that the Appendix A reduction `ritReduction` constructed in `Reduction.lean`
runs in deterministic polynomial time, yielding the full polynomial-time many-one reduction
from general `RIT` to coprime irreducible `RIT` (`rit_polyTimeReducible_coprime`).

## Main results

- `computableInPolyTime_powCircuitCode`: polynomial-time construction of repeated-squaring
  multiplication subcircuits.
- `computableInPolyTime_ritReduction`: polynomial-time computability of `ritReduction` on
  `encRITInstance`.
- `rit_polyTimeReducible_coprime`: `PolyTimeReducible encRITInstance encRITInstance ritLanguage
  {inst | CoprimeRITSpec inst ∧ inst ∈ ritLanguage}`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2202_07961

/-! ### 1. Elementary PolyTime arithmetic and encoding-size helpers -/

private abbrev GateInt : Type := ArithOp ℤ × List ℕ
private abbrev encGateInt : GateInt ↪ List Bool := Circuit.encGate encArithOpInt

private lemma nat_lcm_eq_mul_div_gcd (a b : ℕ) : Nat.lcm a b = a * b / Nat.gcd a b := by
  by_cases hg : Nat.gcd a b = 0
  · have ha : a = 0 := (Nat.gcd_eq_zero_iff.mp hg).1
    simp [ha]
  · have h := Nat.gcd_mul_lcm a b
    have hpos : 0 < Nat.gcd a b := Nat.pos_of_ne_zero hg
    rw [← h, Nat.mul_div_cancel_left _ hpos]

private lemma computableInPolyTime_binary_lcm :
    ComputableInPolyTime (fun p : ℕ × ℕ => Nat.lcm p.1 p.2) (encPair encNat encNat) encNat := by
  have h := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat))
    ComputableInPolyTime.binary_gcd
  convert h using 1
  funext ⟨a, b⟩
  exact (nat_lcm_eq_mul_div_gcd a b).symm

private lemma computableInPolyTime_arithOp_const :
    ComputableInPolyTime (fun c : ℤ => (ArithOp.const c : ArithOp ℤ)) encIntBin encArithOpInt := by
  have hbits : ComputableInPolyTime (fun c : ℤ => true :: encIntBin c) encIntBin encBits :=
    ComputableInPolyTime.bitsCons (.const true) (ComputableInPolyTime.of_eq fun _ => rfl)
  exact ComputableInPolyTime.of_enc_eq hbits fun _ => rfl

private lemma length_encGate_mul_le (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    (encGateInt (.mul, [a, b])).length ≤ 4 * M.size + 8 := by
  have hsa : (encNat a).length ≤ M.size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size ha
  have hsb : (encNat b).length ≤ M.size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size hb
  have h1 : (encGateInt (.mul, [a, b])).length =
      2 * (encArithOpInt .mul).length + 1 + (encList encNat [a, b]).length :=
    length_encPair ((ArithOp.mul : ArithOp ℤ), [a, b])
  have h2 : (encList encNat [a, b]).length =
      (2 * (encNat a).length + 1) + (2 * (encNat b).length + 1) := by
    simp only [encList_cons, encList_nil, List.length_append, List.length_nil,
      Turing.MultiTapeTM.length_frame, add_zero]
  have h3 : (encArithOpInt .mul).length = 2 := by simp [encArithOpInt_mul]
  omega

private lemma nat_size_lcm_le_sum (a b : ℕ) : (Nat.lcm a b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hle : Nat.lcm a b ≤ a * b := by
        rw [nat_lcm_eq_mul_div_gcd]
        exact Nat.div_le_self _ _
      exact (Nat.size_le_size hle).trans (Nat.size_mul_le a b)

private lemma nat_size_cappedPow_le (cap b e : ℕ) :
    (cappedPow cap b e).size ≤ cap.size + b.size + 2 := by
  have h1 : (cap + 1).size ≤ cap.size + 1 := by
    rw [Nat.size_le]; have := Nat.lt_size_self cap; rw [pow_succ]; omega
  have h2 : (cap * b).size ≤ cap.size + b.size := Nat.size_mul_le cap b
  have hmax : (max (cap + 1) (cap * b)).size ≤ cap.size + b.size + 2 := by
    rcases max_choice (cap + 1) (cap * b) with h | h <;> rw [h] <;> omega
  exact (Nat.size_le_size (cappedPow_le cap b e)).trans hmax

private lemma computableInPolyTime_extractPerfectPower_snd_unary :
    ComputableInPolyTime (fun m : ℕ => (extractPerfectPower m).2) encNat encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    ((ComputableInPolyTime.snd encNat encNat).comp computableInPolyTime_extractPerfectPower)
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.binary_size (.const 1))
    extractPerfectPower_snd_le

private lemma computableInPolyTime_natValuation_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ => natValuation p.1 p.2) (encPair encNat encNat) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    computableInPolyTime_natValuation
    (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.fst encNat encNat))
    fun p => natValuation_le_size p.1 p.2

/-! ### 2. Polynomial-time computability of `powCircuitCode` -/

private abbrev PowSt : Type := List GateInt × ℕ × ℕ × ℕ
private abbrev encPowSt : PowSt ↪ List Bool :=
  encPair (encList encGateInt) (encPair encNat (encPair encNat encNat))

private def powStep (acc : PowSt) (b : Bool) : PowSt :=
  let gates := acc.1; let nw := acc.2.1; let resW := acc.2.2.1; let sqW := acc.2.2.2
  if b then
    (gates ++ [(.mul, [resW, sqW]), (.mul, [sqW, sqW])], nw + 2, nw, nw + 1)
  else
    (gates ++ [(.mul, [sqW, sqW])], nw + 1, resW, nw)

private lemma powStep_bounds (nw oneW baseW exp : ℕ) :
    let M := nw + oneW + baseW + 2 * exp.bits.length
    ∀ (bs : List Bool), bs.length ≤ exp.bits.length →
      let st := bs.foldl powStep ([], nw, oneW, baseW)
      st.1.length ≤ 2 * bs.length ∧
      st.2.1 ≤ nw + 2 * bs.length ∧
      st.2.2.1 ≤ max oneW (nw + 2 * bs.length) ∧
      st.2.2.2 ≤ max baseW (nw + 2 * bs.length) ∧
      ∀ g ∈ st.1, (encGateInt g).length ≤ 4 * M.size + 8 := by
  intro M bs hbs
  induction bs using List.reverseRecOn with
  | nil =>
      refine ⟨by simp, by simp, le_max_left _ _, le_max_left _ _, fun g hg => ?_⟩
      simp at hg
  | append_singleton bs b ih =>
      have hbs' : bs.length ≤ exp.bits.length := by simp at hbs; omega
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := bs.foldl powStep ([], nw, oneW, baseW)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hbs'
      change let st' := powStep st b; _
      have hresM : st.2.2.1 ≤ M := by dsimp only [M]; omega
      have hsqM : st.2.2.2 ≤ M := by dsimp only [M]; omega
      cases b with
      | false =>
          dsimp only [powStep]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
            by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
            by simp only [List.length_append, List.length_cons, List.length_nil, le_max_iff] at h3 ⊢
               omega,
            by simp only [List.length_append, List.length_cons, List.length_nil, le_max_iff]
               right; omega,
            fun g hg => ?_⟩
          rcases List.mem_append.mp hg with hmem | hmem
          · exact h5 g hmem
          · rw [List.mem_singleton.mp hmem]
            exact length_encGate_mul_le _ _ M hsqM hsqM
      | true =>
          dsimp only [powStep]
          simp only [↓reduceIte]
          refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
            by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
            by simp only [List.length_append, List.length_cons, List.length_nil, le_max_iff]
               right; omega,
            by simp only [List.length_append, List.length_cons, List.length_nil, le_max_iff]
               right; omega,
            fun g hg => ?_⟩
          rcases List.mem_append.mp hg with hmem | hmem
          · exact h5 g hmem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · exact length_encGate_mul_le _ _ M hresM hsqM
            · exact length_encGate_mul_le _ _ M hsqM hsqM

private lemma powCircuitCode_bounds (nw oneW baseW exp : ℕ) :
    let res := powCircuitCode nw oneW baseW exp
    res.1.length ≤ 2 * exp.bits.length ∧
    res.2 ≤ max oneW (nw + 2 * exp.bits.length) ∧
    ∀ g ∈ res.1,
      (encGateInt g).length ≤
        4 * (nw + oneW + baseW + 2 * exp.bits.length).size + 8 := by
  have h0 := powStep_bounds nw oneW baseW exp exp.bits le_rfl
  exact ⟨h0.1, h0.2.2.1, h0.2.2.2.2⟩

private lemma computableInPolyTime_powStep :
    ComputableInPolyTime (fun q : PowSt × Bool => powStep q.1 q.2)
      (encPair encPowSt encBool) encPowSt := by
  let eQ := encPair encPowSt encBool
  have hgates : ComputableInPolyTime (fun q : PowSt × Bool => q.1.1) eQ (encList encGateInt) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hnw : ComputableInPolyTime (fun q : PowSt × Bool => q.1.2.1) eQ encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hresW : ComputableInPolyTime (fun q : PowSt × Bool => q.1.2.2.1) eQ encNat :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hsqW : ComputableInPolyTime (fun q : PowSt × Bool => q.1.2.2.2) eQ encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hb : ComputableInPolyTime (fun q : PowSt × Bool => q.2) eQ encBool :=
    ComputableInPolyTime.snd _ _
  have hmulOp : ComputableInPolyTime (fun _ : PowSt × Bool => (ArithOp.mul : ArithOp ℤ))
      eQ encArithOpInt := ComputableInPolyTime.const (ArithOp.mul : ArithOp ℤ)
  have hnilN : ComputableInPolyTime (fun _ : PowSt × Bool => ([] : List ℕ)) eQ (encList encNat) :=
    ComputableInPolyTime.const []
  have hnilG : ComputableInPolyTime (fun _ : PowSt × Bool => ([] : List GateInt))
      eQ (encList encGateInt) := ComputableInPolyTime.const []
  have hpair_rs : ComputableInPolyTime (fun q : PowSt × Bool => [q.1.2.2.1, q.1.2.2.2])
      eQ (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (hresW.prod ((ComputableInPolyTime.cons encNat).comp (hsqW.prod hnilN)))
  have hpair_ss : ComputableInPolyTime (fun q : PowSt × Bool => [q.1.2.2.2, q.1.2.2.2])
      eQ (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (hsqW.prod ((ComputableInPolyTime.cons encNat).comp (hsqW.prod hnilN)))
  have hgMul : ComputableInPolyTime
      (fun q : PowSt × Bool => ((ArithOp.mul : ArithOp ℤ), [q.1.2.2.1, q.1.2.2.2]))
      eQ encGateInt := hmulOp.prod hpair_rs
  have hgSq : ComputableInPolyTime
      (fun q : PowSt × Bool => ((ArithOp.mul : ArithOp ℤ), [q.1.2.2.2, q.1.2.2.2]))
      eQ encGateInt := hmulOp.prod hpair_ss
  have hl1 : ComputableInPolyTime
      (fun q : PowSt × Bool => [((ArithOp.mul : ArithOp ℤ), [q.1.2.2.2, q.1.2.2.2])])
      eQ (encList encGateInt) :=
    (ComputableInPolyTime.cons encGateInt).comp (hgSq.prod hnilG)
  have hl2 : ComputableInPolyTime
      (fun q : PowSt × Bool =>
        [((ArithOp.mul : ArithOp ℤ), [q.1.2.2.1, q.1.2.2.2]),
         ((ArithOp.mul : ArithOp ℤ), [q.1.2.2.2, q.1.2.2.2])])
      eQ (encList encGateInt) :=
    (ComputableInPolyTime.cons encGateInt).comp (hgMul.prod hl1)
  have htrue := (ComputableInPolyTime.listAppend' hgates hl2).prod
    ((ComputableInPolyTime.binary_add' hnw (.const 2)).prod
      (hnw.prod (ComputableInPolyTime.binary_add' hnw (.const 1))))
  have hfalse := (ComputableInPolyTime.listAppend' hgates hl1).prod
    ((ComputableInPolyTime.binary_add' hnw (.const 1)).prod (hresW.prod hnw))
  have hite := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hb (.const true)) htrue hfalse
  convert hite using 1
  funext ⟨⟨gs, nw, rW, sW⟩, b⟩
  cases b <;> rfl

/-- `powCircuitCode` is computable in polynomial time on binary wire numbers and exponents. -/
theorem computableInPolyTime_powCircuitCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => powCircuitCode p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encPair (encList (Circuit.encGate encArithOpInt)) encNat) := by
  let encIn := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hbits : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2.bits) encIn encBits :=
    ComputableInPolyTime.natBits.comp
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (([] : List GateInt), p.1.1, p.1.2, p.2.1))
      encIn encPowSt :=
    (ComputableInPolyTime.const ([] : List GateInt)).prod
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2.bits.foldl powStep ([], p.1.1, p.1.2, p.2.1))
      encIn encPowSt := by
    refine (ComputableInPolyTime.foldl_spec (encA := encBool) (encL := encBits) (encB := encPowSt)
      hbits hinit computableInPolyTime_powStep
      (invariant := fun p consumed st =>
        let M := p.1.1 + p.1.2 + p.2.1 + 2 * p.2.2.bits.length
        st.1.length ≤ 2 * consumed.length ∧
        st.2.1 ≤ p.1.1 + 2 * consumed.length ∧
        st.2.2.1 ≤ max p.1.2 (p.1.1 + 2 * consumed.length) ∧
        st.2.2.2 ≤ max p.2.1 (p.1.1 + 2 * consumed.length) ∧
        ∀ g ∈ st.1, (encGateInt g).length ≤ 4 * M.size + 8)
      (fun _ => ⟨by simp, by simp, le_max_left _ _, le_max_left _ _, fun _ h => by simp at h⟩)
      (fun p consumed st b hpref ⟨h1, h2, h3, h4, h5⟩ => by
        have hlen_le : consumed.length + 1 ≤ p.2.2.bits.length := by
          have := hpref.length_le; simp at this; omega
        let M := p.1.1 + p.1.2 + p.2.1 + 2 * p.2.2.bits.length
        have hrM : st.2.2.1 ≤ M := by dsimp only [M]; omega
        have hsM : st.2.2.2 ≤ M := by dsimp only [M]; omega
        cases b with
        | false =>
            dsimp only [powStep]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
              by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
              by simp only [List.length_append, List.length_cons, List.length_nil, le_max_iff]
                   at h3 ⊢
                 omega,
              by simp only [List.length_append, List.length_cons, List.length_nil, le_max_iff]
                 right; omega,
              fun g hg => ?_⟩
            rcases List.mem_append.mp hg with hm | hm
            · exact h5 g hm
            · rw [List.mem_singleton.mp hm]
              exact length_encGate_mul_le _ _ M hsM hsM
        | true =>
            dsimp only [powStep]
            simp only [↓reduceIte]
            refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
              by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
              by simp only [List.length_append, List.length_cons, List.length_nil, le_max_iff]
                 right; omega,
              by simp only [List.length_append, List.length_cons, List.length_nil, le_max_iff]
                 right; omega,
              fun g hg => ?_⟩
            rcases List.mem_append.mp hg with hm | hm
            · exact h5 g hm
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact length_encGate_mul_le _ _ M hrM hsM
              · exact length_encGate_mul_le _ _ M hsM hsM)
      (size := fun p => 100 * ((encIn p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 100 2 fun _ => le_rfl)
      (fun p consumed st hpref ⟨h1, h2, h3, h4, h5⟩ => by
        let L := (encIn p).length
        have hnw_len : p.1.1.size ≤ L := by
          have := length_encNat_eq_size p.1.1; dsimp only [L, encIn]; enc_len
        have ho_len : p.1.2.size ≤ L := by
          have := length_encNat_eq_size p.1.2; dsimp only [L, encIn]; enc_len
        have hb_len : p.2.1.size ≤ L := by
          have := length_encNat_eq_size p.2.1; dsimp only [L, encIn]; enc_len
        have he_len : p.2.2.bits.length ≤ L := by
          have : p.2.2.bits.length = (encNat p.2.2).length := by
            rw [length_encNat_eq_size, Nat.size_eq_bits_len]
          dsimp only [L, encIn]; enc_len
        have hcons_bits : consumed.length ≤ p.2.2.bits.length := hpref.length_le
        have hcons_le : consumed.length ≤ L := hcons_bits.trans he_len
        let M := p.1.1 + p.1.2 + p.2.1 + 2 * p.2.2.bits.length
        have hM_sz : M.size ≤ L + 4 := by
          have hltM : M < 2 ^ (L + 4) := by
            have h1' : p.1.1 < 2 ^ L :=
              (Nat.lt_size_self p.1.1).trans_le (Nat.pow_le_pow_right (by omega) hnw_len)
            have h2' : p.1.2 < 2 ^ L :=
              (Nat.lt_size_self p.1.2).trans_le (Nat.pow_le_pow_right (by omega) ho_len)
            have h3' : p.2.1 < 2 ^ L :=
              (Nat.lt_size_self p.2.1).trans_le (Nat.pow_le_pow_right (by omega) hb_len)
            have h4' : 2 * p.2.2.bits.length < 2 ^ (L + 1) := by
              rw [pow_succ]; have := Nat.lt_two_pow_self (n := L); omega
            have hpow : 2 ^ (L + 4) = 16 * 2 ^ L := by rw [pow_add]; ring
            have hpow1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
            dsimp only [M]; omega
          exact Nat.size_le.mpr hltM
        have hgs_len : (encList encGateInt st.1).length ≤
            st.1.length * (2 * (4 * M.size + 8) + 1) :=
          length_encList_le encGateInt st.1 h5
        have hst1_le : (encList encGateInt st.1).length ≤ 2 * L * (8 * (L + 4) + 17) := by
          calc (encList encGateInt st.1).length
              ≤ st.1.length * (2 * (4 * M.size + 8) + 1) := hgs_len
            _ ≤ (2 * L) * (8 * (L + 4) + 17) := Nat.mul_le_mul (by omega) (by omega)
        have hnw' : (encNat st.2.1).length ≤ L + 4 := by
          rw [length_encNat_eq_size]
          exact (Nat.size_le_size (by dsimp only [M]; omega)).trans hM_sz
        have hres' : (encNat st.2.2.1).length ≤ L + 4 := by
          rw [length_encNat_eq_size]
          exact (Nat.size_le_size (by dsimp only [M]; omega)).trans hM_sz
        have hsq' : (encNat st.2.2.2).length ≤ L + 4 := by
          rw [length_encNat_eq_size]
          exact (Nat.size_le_size (by dsimp only [M]; omega)).trans hM_sz
        simp only [encPowSt, length_encPair]
        have : L ≤ L + 1 := Nat.le_succ L
        nlinarith)).1
  have hproj : ComputableInPolyTime
      (fun st : PowSt => (st.1, st.2.2.1)) encPowSt (encPair (encList encGateInt) encNat) :=
    (ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  exact hproj.comp hfold

/-! ### 3. Modular PolyTime components of `ritReductionRaw` -/

private abbrev RawRIT : Type :=
  (ℕ × (List GateInt × List ℕ)) × (List ℕ × List ℕ)

private abbrev encRawRIT : RawRIT ↪ List Bool :=
  encPair (encPair encUnary (Circuit.encCode encArithOpInt))
    (encPair (encList encNat) (encList encNat))

private lemma size_le_of_le_cubic {M P : ℕ} (h : M ≤ 32 * (P + 2) ^ 3) :
    M.size ≤ 3 * P + 12 := by
  refine (Nat.size_le_size h).trans (Nat.size_le.mpr ?_)
  have h1 : P + 2 < 2 ^ (P + 2) := Nat.lt_two_pow_self
  have h2 : (P + 2) ^ 2 < 2 ^ (2 * P + 4) := by
    have := Nat.mul_lt_mul'' h1 h1
    rw [← sq, ← pow_add, show P + 2 + (P + 2) = 2 * P + 4 by omega] at this
    exact this
  have h3 : (P + 2) ^ 3 < 2 ^ (3 * P + 6) := by
    have := Nat.mul_lt_mul'' h2 h1
    rw [← pow_succ, ← pow_add, show 2 * P + 4 + (P + 2) = 3 * P + 6 by omega] at this
    exact this
  have h4 : 2 ^ (3 * P + 12) = 64 * 2 ^ (3 * P + 6) := by rw [pow_add]; ring
  omega

private def tStep (mg : ℕ × ℕ) (acc : ℕ) (ad : ℕ × ℕ) : ℕ :=
  if ad.1 < 2 ∨ ad.2 = 0 then acc
  else
    let eij := natValuation ad.1 mg.1 * mg.2
    let denom := ad.2 / Nat.gcd ad.2 eij
    Nat.lcm acc denom

private lemma computableInPolyTime_tOne :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.1.foldl (tStep p.2) 1)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) encNat := by
  let eQ := encPair (encPair (encPair encNat encNat) encNat) (encPair encNat encNat)
  have htStep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => tStep q.1.1 q.1.2 q.2) eQ encNat := by
    have hmg1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1) eQ encNat := by
      fun_prop
    have hmg2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2) eQ encNat := by
      fun_prop
    have hacc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2) eQ encNat := by
      fun_prop
    have had1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1) eQ encNat := by
      fun_prop
    have had2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.2) eQ encNat := by
      fun_prop
    have hcond := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.binary_lt' had1 (.const 2))
      (ComputableInPolyTime.decide_eq' had2 (.const 0))
    have heij := ComputableInPolyTime.binary_mul'
      (computableInPolyTime_natValuation.comp (had1.prod hmg1)) hmg2
    have hdenom := ComputableInPolyTime.binary_div' had2
      (ComputableInPolyTime.binary_gcd' had2 heij)
    have hlcm := computableInPolyTime_binary_lcm.comp (hacc.prod hdenom)
    have hite := ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hcond (.const true)) hacc hlcm
    convert hite using 1
    funext ⟨⟨mg, acc⟩, ad⟩
    dsimp only [tStep]
    by_cases h1 : ad.1 < 2 <;> by_cases h2 : ad.2 = 0 <;> simp [h1, h2]
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _) (.const 1) htStep
    (growth := fun p => (encList (encPair encNat encNat) p.1).length + 1)
    (PolyBounded.add
      ((ComputableInPolyTime.fst (encList (encPair encNat encNat))
        (encPair encNat encNat)).polyBounded_length)
      (.const 1)) ?_
  intro p acc ad had
  dsimp only [tStep]
  split_ifs
  · omega
  · have had2_len : ad.2.size ≤ (encList (encPair encNat encNat) p.1).length := by
      have hmem := length_le_encList_of_mem (encPair encNat encNat) had
      have hlen := length_encNat_eq_size ad.2
      have hp_len : (encPair encNat encNat ad).length =
          2 * (encNat ad.1).length + 1 + (encNat ad.2).length := length_encPair ad
      omega
    have hden_le : (ad.2 / Nat.gcd ad.2 (natValuation ad.1 p.2.1 * p.2.2)).size ≤ ad.2.size :=
      Nat.size_le_size (Nat.div_le_self _ _)
    have hlcm := nat_size_lcm_le_sum acc (ad.2 / Nat.gcd ad.2 (natValuation ad.1 p.2.1 * p.2.2))
    rw [length_encNat_eq_size, length_encNat_eq_size]
    omega

private def initKStep (ad : ℕ × ℕ) (acc : ℕ) (bng : ℕ × ℕ × ℕ) : ℕ :=
  let eij := natValuation ad.1 bng.1 * bng.2.2
  acc * cappedPow ad.1 bng.2.1 (eij / ad.2)

private abbrev encBng : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat encUnary)

private lemma computableInPolyTime_initK :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ) => p.1.foldl (initKStep p.2) 1)
      (encPair (encList encBng) (encPair encNat encNat)) encNat := by
  let eQ := encPair (encPair (encPair encNat encNat) encNat) encBng
  have hinitKStep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => initKStep q.1.1 q.1.2 q.2) eQ encNat := by
    have had1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.1.1)
        eQ encNat := by fun_prop
    have had2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.1.2)
        eQ encNat := by fun_prop
    have hacc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.2)
        eQ encNat := by fun_prop
    have hb1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.2.1)
        eQ encNat := by fun_prop
    have hn1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.1)
        eQ encNat := by fun_prop
    have hg_u : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2)
        eQ encUnary := by fun_prop
    have hv_u := computableInPolyTime_natValuation_unary.comp (had1.prod hb1)
    have heij_u := ComputableInPolyTime.unary_mul' hv_u hg_u
    have heij_b := ComputableInPolyTime.unary_to_binary.comp heij_u
    have hq_b := ComputableInPolyTime.binary_div' heij_b had2
    have hq_u := ComputableInPolyTime.binary_to_unary_bounded hq_b heij_u
      fun _ => Nat.div_le_self _ _
    have hcp := computableInPolyTime_cappedPow.comp ((had1.prod hn1).prod hq_u)
    exact ComputableInPolyTime.binary_mul' hacc hcp
  let eP := encPair (encList encBng) (encPair encNat encNat)
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _) (.const 1) hinitKStep
    (growth := fun p => (eP p).length + 2)
    (PolyBounded.add PolyBounded.self (.const 2)) ?_
  intro p acc bng hbng
  dsimp only [initKStep]
  have hmem := length_le_encList_of_mem encBng hbng
  have hsum_le : p.2.1.size + bng.2.1.size ≤ (eP p).length := by
    have h1 : (encNat p.2.1).length ≤ (encPair encNat encNat p.2).length := by enc_len
    have h2 : (encNat bng.2.1).length ≤ (encList encBng p.1).length :=
      (show (encNat bng.2.1).length ≤ (encBng bng).length by
        dsimp only [encBng]; enc_len).trans hmem
    have hpair : (eP p).length =
        2 * (encList encBng p.1).length + 1 + (encPair encNat encNat p.2).length := length_encPair p
    rw [length_encNat_eq_size] at h1 h2
    omega
  have hmul := Nat.size_mul_le acc
    (cappedPow p.2.1 bng.2.1 (natValuation p.2.1 bng.1 * bng.2.2 / p.2.2))
  have hcp := nat_size_cappedPow_le p.2.1 bng.2.1 (natValuation p.2.1 bng.1 * bng.2.2 / p.2.2)
  rw [length_encNat_eq_size, length_encNat_eq_size]
  omega

private abbrev Item : Type := ((ℕ × ℕ) × ℕ) × ℕ
private abbrev encItem : Item ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) encNat) encUnary
private abbrev InnerAcc : Type := List GateInt × ℕ
private abbrev encInnerAcc : InnerAcc ↪ List Bool := encPair (encList encGateInt) encNat
private abbrev InnerPar : Type := ℕ × (ℕ × ℕ)
private abbrev encInnerPar : InnerPar ↪ List Bool := encPair encUnary (encPair encNat encNat)

private def innerStep (par : InnerPar) (acc : InnerAcc) (item : Item) : InnerAcc :=
  let ell := par.1; let ad := par.2
  let curGates := acc.1; let curWire := acc.2
  let eij := natValuation ad.1 item.1.1.1 * item.1.1.2
  let remij := (eij % ad.2) * item.1.2 / ad.2
  if remij = 0 then (curGates, curWire)
  else
    let nw := ell + curGates.length
    let pRes := powCircuitCode nw (ell + 1) item.2 remij
    let mulW := nw + pRes.1.length
    (curGates ++ pRes.1 ++ [(.mul, [curWire, pRes.2])], mulW)

private def innerRem (q : (InnerPar × InnerAcc) × Item) : ℕ :=
  (natValuation q.1.1.2.1 q.2.1.1.1 * q.2.1.1.2 % q.1.1.2.2) * q.2.1.2 / q.1.1.2.2

private lemma computableInPolyTime_innerRem :
    ComputableInPolyTime innerRem
      (encPair (encPair encInnerPar encInnerAcc) encItem) encNat := by
  let eQ := encPair (encPair encInnerPar encInnerAcc) encItem
  have had1 : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.1.2.1)
      eQ encNat := by fun_prop
  have had2 : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.1.2.2)
      eQ encNat := by fun_prop
  have hmj : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.2.1.1.1)
      eQ encNat := by fun_prop
  have hgj : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.2.1.1.2)
      eQ encNat := by fun_prop
  have htj : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.2.1.2)
      eQ encNat := by fun_prop
  have heij := ComputableInPolyTime.binary_mul'
    (computableInPolyTime_natValuation.comp (had1.prod hmj)) hgj
  exact ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mod' heij had2) htj) had2

private def innerPow (q : (InnerPar × InnerAcc) × Item) : List GateInt × ℕ :=
  powCircuitCode (q.1.1.1 + q.1.2.1.length) (q.1.1.1 + 1) q.2.2 (innerRem q)

private lemma computableInPolyTime_innerPow :
    ComputableInPolyTime innerPow
      (encPair (encPair encInnerPar encInnerAcc) encItem)
      (encPair (encList encGateInt) encNat) := by
  have h1 : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.1)
      (encPair (encPair encInnerPar encInnerAcc) encItem) encInnerPar :=
    (ComputableInPolyTime.fst encInnerPar encInnerAcc).comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.2)
      (encPair (encPair encInnerPar encInnerAcc) encItem) encInnerAcc :=
    (ComputableInPolyTime.snd encInnerPar encInnerAcc).comp (ComputableInPolyTime.fst _ _)
  have hell_u : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.1.1)
      (encPair (encPair encInnerPar encInnerAcc) encItem) encUnary :=
    (ComputableInPolyTime.fst encUnary (encPair encNat encNat)).comp h1
  have hell := ComputableInPolyTime.unary_to_binary.comp hell_u
  have hcg : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.2.1)
      (encPair (encPair encInnerPar encInnerAcc) encItem) (encList encGateInt) :=
    (ComputableInPolyTime.fst (encList encGateInt) encNat).comp h2
  have hj_u : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.2.2)
      (encPair (encPair encInnerPar encInnerAcc) encItem) encUnary :=
    (ComputableInPolyTime.snd _ encUnary).comp (ComputableInPolyTime.snd _ _)
  have hj := ComputableInPolyTime.unary_to_binary.comp hj_u
  have hcgLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encGateInt).comp hcg)
  have hnw := ComputableInPolyTime.binary_add' hell hcgLen
  have honeW := ComputableInPolyTime.binary_add' hell (ComputableInPolyTime.const (1 : ℕ))
  exact ComputableInPolyTime.of_enc_eq
    (computableInPolyTime_powCircuitCode.comp
      ((hnw.prod honeW).prod (hj.prod computableInPolyTime_innerRem)))
    (fun _ => rfl)

private lemma computableInPolyTime_innerStep :
    ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => innerStep q.1.1 q.1.2 q.2)
      (encPair (encPair encInnerPar encInnerAcc) encItem) encInnerAcc := by
  let eQ := encPair (encPair encInnerPar encInnerAcc) encItem
  have hell_u : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.1.1)
      eQ encUnary := by fun_prop
  have hell := ComputableInPolyTime.unary_to_binary.comp hell_u
  have hcg : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.2.1)
      eQ (encList encGateInt) := by fun_prop
  have hcw : ComputableInPolyTime (fun q : (InnerPar × InnerAcc) × Item => q.1.2.2)
      eQ encNat := by fun_prop
  have hcgLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encGateInt).comp hcg)
  have hnw := ComputableInPolyTime.binary_add' hell hcgLen
  have hpGates := (ComputableInPolyTime.fst (encList encGateInt) encNat).comp
    computableInPolyTime_innerPow
  have hpWire := (ComputableInPolyTime.snd (encList encGateInt) encNat).comp
    computableInPolyTime_innerPow
  have hpLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encGateInt).comp hpGates)
  have hmulW := ComputableInPolyTime.binary_add' hnw hpLen
  have hnilN : ComputableInPolyTime (fun _ : (InnerPar × InnerAcc) × Item => ([] : List ℕ))
      eQ (encList encNat) := ComputableInPolyTime.const []
  have hnilG : ComputableInPolyTime (fun _ : (InnerPar × InnerAcc) × Item => ([] : List GateInt))
      eQ (encList encGateInt) := ComputableInPolyTime.const []
  have hmulOp : ComputableInPolyTime
      (fun _ : (InnerPar × InnerAcc) × Item => (ArithOp.mul : ArithOp ℤ))
      eQ encArithOpInt := ComputableInPolyTime.const (ArithOp.mul : ArithOp ℤ)
  have hargs := (ComputableInPolyTime.cons encNat).comp
    (hcw.prod ((ComputableInPolyTime.cons encNat).comp (hpWire.prod hnilN)))
  have hmulGate := (ComputableInPolyTime.cons encGateInt).comp
    ((hmulOp.prod hargs).prod hnilG)
  have hnewGates := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hcg hpGates) hmulGate
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' computableInPolyTime_innerRem (ComputableInPolyTime.const 0))
    (hcg.prod hcw) (hnewGates.prod hmulW)

private lemma innerFold_len_bound (ell : ℕ) (ad : ℕ × ℕ) (items : List Item)
    (gates1 : List GateInt) (kWire G_cap P : ℕ)
    (hellP : ell ≤ P) (hg1G : gates1.length ≤ G_cap) (hk : kWire ≤ ell + gates1.length)
    (hitP : (encList encItem items).length ≤ P) :
    let M := G_cap + P * (2 * P + 1) + 5 * P + 4
    let res := items.foldl (innerStep (ell, ad)) (gates1, kWire)
    res.1.length ≤ gates1.length + items.length * (2 * P + 1) ∧
    res.2 ≤ ell + gates1.length + items.length * (2 * P + 1) + 2 * P ∧
    (encList encGateInt res.1).length ≤
      (encList encGateInt gates1).length + items.length * ((2 * P + 1) * (8 * M.size + 17)) := by
  let M := G_cap + P * (2 * P + 1) + 5 * P + 4
  have hit_len : items.length ≤ P := (length_le_length_encList encItem items).trans hitP
  suffices h : ∀ (pref : List Item), pref <+: items →
      let acc := pref.foldl (innerStep (ell, ad)) (gates1, kWire)
      acc.1.length ≤ gates1.length + pref.length * (2 * P + 1) ∧
      acc.2 ≤ ell + gates1.length + pref.length * (2 * P + 1) + 2 * P ∧
      (encList encGateInt acc.1).length ≤
        (encList encGateInt gates1).length +
          pref.length * ((2 * P + 1) * (8 * M.size + 17)) by
    exact h items (List.prefix_refl items)
  intro pref
  induction pref using List.reverseRecOn with
  | nil =>
      intro _
      refine ⟨by simp, ?_, by simp⟩
      simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]
      omega
  | append_singleton pref item ih =>
      intro hpref
      have hpref' : pref <+: items := (List.prefix_append pref [item]).trans hpref
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := pref.foldl (innerStep (ell, ad)) (gates1, kWire)
      obtain ⟨h1, h2, h3⟩ := ih hpref'
      change let acc' := innerStep (ell, ad) acc item; _
      dsimp only [innerStep]
      split_ifs with hrem
      · refine ⟨by dsimp only; rw [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
                   omega,
          by dsimp only; rw [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
             omega,
          by dsimp only; rw [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
             omega⟩
      · have hmem : item ∈ items := hpref.subset (by simp)
        have hitem_enc := (length_le_encList_of_mem encItem hmem).trans hitP
        have ht_sz : item.1.2.size ≤ P := by
          have := length_encNat_eq_size item.1.2
          have h' : (encNat item.1.2).length ≤ (encItem item).length := by
            dsimp only [encItem]; enc_len
          omega
        have hj_le : item.2 ≤ P := by
          have h' : (encUnary item.2).length ≤ (encItem item).length := by
            dsimp only [encItem]; enc_len
          simp only [encUnary_apply, List.length_replicate] at h'
          omega
        have hrem_le : ((natValuation ad.1 item.1.1.1 * item.1.1.2 % ad.2) *
            item.1.2 / ad.2) ≤ item.1.2 := by
          by_cases h0 : ad.2 = 0
          · simp [h0]
          · have hlt := Nat.mod_lt (natValuation ad.1 item.1.1.1 * item.1.1.2)
              (Nat.pos_of_ne_zero h0)
            exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hlt.le)
        set remij := (natValuation ad.1 item.1.1.1 * item.1.1.2 % ad.2) * item.1.2 / ad.2
        have hrem_bits : remij.bits.length ≤ P := by
          rw [Nat.size_eq_bits_len]
          exact (Nat.size_le_size hrem_le).trans ht_sz
        set nw := ell + acc.1.length
        set pRes := powCircuitCode nw (ell + 1) item.2 remij
        obtain ⟨hp1, hp2, hp3⟩ := powCircuitCode_bounds nw (ell + 1) item.2 remij
        have hpref_len : pref.length + 1 ≤ P := by
          have := hpref.length_le; simp at this; omega
        have hM_val : nw + (ell + 1) + item.2 + 2 * remij.bits.length ≤ M := by
          dsimp only [nw, M]
          have : pref.length * (2 * P + 1) ≤ P * (2 * P + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hM_sz : (nw + (ell + 1) + item.2 + 2 * remij.bits.length).size ≤ M.size :=
          Nat.size_le_size hM_val
        have hcw_val : acc.2 ≤ M := by
          dsimp only [M]
          have : pref.length * (2 * P + 1) ≤ P * (2 * P + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hpw_val : pRes.2 ≤ M := by
          have : max (ell + 1) (nw + 2 * remij.bits.length) ≤ M := by
            apply max_le <;> omega
          exact hp2.trans this
        have hp1' : pRes.1.length ≤ 2 * remij.bits.length := hp1
        have hp_enc : (encList encGateInt pRes.1).length ≤ (2 * P) * (8 * M.size + 17) := by
          have hle : (encList encGateInt pRes.1).length ≤
              pRes.1.length * (2 * (4 * M.size + 8) + 1) :=
            length_encList_le encGateInt pRes.1 (fun g hg => (hp3 g hg).trans (by omega))
          calc (encList encGateInt pRes.1).length
              ≤ pRes.1.length * (2 * (4 * M.size + 8) + 1) := hle
            _ ≤ (2 * P) * (8 * M.size + 17) := Nat.mul_le_mul (by omega) (by omega)
        have hmul_enc : (encList encGateInt [(.mul, [acc.2, pRes.2])]).length ≤
            8 * M.size + 17 := by
          have hg := length_encGate_mul_le acc.2 pRes.2 M hcw_val hpw_val
          simp only [encList_cons, encList_nil, List.length_append, List.length_nil,
            Turing.MultiTapeTM.length_frame, add_zero]
          omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          rw [Nat.add_mul, one_mul]
          omega
        · dsimp only [nw]
          simp only [List.length_append, List.length_singleton]
          rw [Nat.add_mul, one_mul]
          omega
        · rw [encList_append, List.length_append, encList_append, List.length_append,
            List.length_append, List.length_singleton, Nat.add_mul, one_mul]
          have hsum_add : (2 * P) * (8 * M.size + 17) + (8 * M.size + 17) =
              (2 * P + 1) * (8 * M.size + 17) := by ring
          omega

private abbrev OuterPar : Type := ℕ × List (ℕ × ℕ × ℕ) × List Item
private abbrev encOuterPar : OuterPar ↪ List Bool :=
  encPair encUnary (encPair (encList encBng) (encList encItem))
private abbrev OuterSt : Type := List GateInt × List ℕ
private abbrev encOuterSt : OuterSt ↪ List Bool := encPair (encList encGateInt) (encList encNat)

private def outerStep (par : OuterPar) (st : OuterSt) (ad : ℕ × ℕ) : OuterSt :=
  let ell := par.1; let bngList := par.2.1; let items := par.2.2
  let gates := st.1; let xWires := st.2
  if ad.1 = 0 then (gates, xWires ++ [ell])
  else if ad.1 = 1 ∨ ad.2 = 0 then (gates, xWires ++ [ell + 1])
  else
    let initK := bngList.foldl (initKStep ad) 1
    let kWire := ell + gates.length
    let gates1 := gates ++ [(.const (initK : ℤ), [])]
    let res := items.foldl (innerStep (ell, ad)) (gates1, kWire)
    (res.1, xWires ++ [res.2])

private lemma computableInPolyTime_outerStep :
    ComputableInPolyTime (fun q : (OuterPar × OuterSt) × (ℕ × ℕ) => outerStep q.1.1 q.1.2 q.2)
      (encPair (encPair encOuterPar encOuterSt) (encPair encNat encNat)) encOuterSt := by
  let eQ := encPair (encPair encOuterPar encOuterSt) (encPair encNat encNat)
  have hell_u : ComputableInPolyTime (fun q : (OuterPar × OuterSt) × (ℕ × ℕ) => q.1.1.1)
      eQ encUnary := by fun_prop
  have hell := ComputableInPolyTime.unary_to_binary.comp hell_u
  have hbng : ComputableInPolyTime (fun q : (OuterPar × OuterSt) × (ℕ × ℕ) => q.1.1.2.1)
      eQ (encList encBng) := by fun_prop
  have hitems : ComputableInPolyTime (fun q : (OuterPar × OuterSt) × (ℕ × ℕ) => q.1.1.2.2)
      eQ (encList encItem) := by fun_prop
  have hgates : ComputableInPolyTime (fun q : (OuterPar × OuterSt) × (ℕ × ℕ) => q.1.2.1)
      eQ (encList encGateInt) := by fun_prop
  have hxW : ComputableInPolyTime (fun q : (OuterPar × OuterSt) × (ℕ × ℕ) => q.1.2.2)
      eQ (encList encNat) := by fun_prop
  have had : ComputableInPolyTime (fun q : (OuterPar × OuterSt) × (ℕ × ℕ) => q.2)
      eQ (encPair encNat encNat) := by fun_prop
  have had1 := (ComputableInPolyTime.fst encNat encNat).comp had
  have had2 := (ComputableInPolyTime.snd encNat encNat).comp had
  have hK := computableInPolyTime_initK.comp (hbng.prod had)
  have hK_int := ComputableInPolyTime.intBin_natCast.comp hK
  have hnilN : ComputableInPolyTime (fun _ : (OuterPar × OuterSt) × (ℕ × ℕ) => ([] : List ℕ))
      eQ (encList encNat) := ComputableInPolyTime.const []
  have hnilG : ComputableInPolyTime (fun _ : (OuterPar × OuterSt) × (ℕ × ℕ) => ([] : List GateInt))
      eQ (encList encGateInt) := ComputableInPolyTime.const []
  have hKGate := (ComputableInPolyTime.cons encGateInt).comp
    (((computableInPolyTime_arithOp_const.comp hK_int).prod hnilN).prod hnilG)
  have hgates1 := ComputableInPolyTime.listAppend' hgates hKGate
  have hkWire := ComputableInPolyTime.binary_add' hell
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encGateInt).comp hgates))
  have hinnerFold : ComputableInPolyTime
      (fun q : (OuterPar × OuterSt) × (ℕ × ℕ) =>
        q.1.1.2.2.foldl (innerStep (q.1.1.1, q.2))
          (q.1.2.1 ++ [(.const ((q.1.1.2.1.foldl (initKStep q.2) 1 : ℕ) : ℤ), [])],
           q.1.1.1 + q.1.2.1.length))
      eQ encInnerAcc := by
    refine ComputableInPolyTime.foldlWith (encA := encItem) (encL := encList encItem)
      (encB := encInnerAcc) (encP := encInnerPar)
      (hell_u.prod had) hitems (hgates1.prod hkWire) computableInPolyTime_innerStep
      (B := fun q => 2 * (encList encGateInt (q.1.2.1 ++
          [(.const ((q.1.1.2.1.foldl (initKStep q.2) 1 : ℕ) : ℤ), [])])).length +
          500 * ((eQ q).length + 4) ^ 3)
      (((PolyBounded.const 2).mul hgates1.polyBounded_length).add
        (PolyBounded.of_forall_le 32000 3 fun q => by
          have h1 : (eQ q).length + 4 ≤ 4 * ((eQ q).length + 1) := by omega
          have h3 : ((eQ q).length + 4) ^ 3 ≤ 64 * ((eQ q).length + 1) ^ 3 :=
            calc ((eQ q).length + 4) ^ 3
                ≤ (4 * ((eQ q).length + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
              _ = 64 * ((eQ q).length + 1) ^ 3 := by ring
          omega)) ?_
    intro q i _
    let L := (eQ q).length + 1
    have hellL : q.1.1.1 ≤ L := by
      have h' : (encUnary q.1.1.1).length ≤ (eQ q).length := by
        dsimp only [eQ, encOuterPar]; enc_len
      simp only [encUnary_apply, List.length_replicate] at h'; omega
    have hg1L : (q.1.2.1 ++
        [(ArithOp.const ((q.1.1.2.1.foldl (initKStep q.2) 1 : ℕ) : ℤ), [])]).length ≤ L := by
      have h' : (encList encGateInt q.1.2.1).length ≤ (eQ q).length := by
        dsimp only [eQ, encOuterSt]; enc_len
      have hlen := (length_le_length_encList encGateInt q.1.2.1).trans h'
      simp only [List.length_append, List.length_singleton]; omega
    have hkL : q.1.1.1 + q.1.2.1.length ≤
        q.1.1.1 + (q.1.2.1 ++
          [(ArithOp.const ((q.1.1.2.1.foldl (initKStep q.2) 1 : ℕ) : ℤ), [])]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have hitL : (encList encItem (q.1.1.2.2.take i)).length ≤ L := by
      have h1 := length_encList_take_le encItem q.1.1.2.2 i
      have h2 : (encList encItem q.1.1.2.2).length ≤ (eQ q).length := by
        dsimp only [eQ, encOuterPar]; enc_len
      omega
    have hbd := innerFold_len_bound q.1.1.1 q.2 (q.1.1.2.2.take i)
      (q.1.2.1 ++ [(.const ((q.1.1.2.1.foldl (initKStep q.2) 1 : ℕ) : ℤ), [])])
      (q.1.1.1 + q.1.2.1.length) L L hellL hg1L hkL hitL
    have htake_len : (q.1.1.2.2.take i).length ≤ L :=
      (length_le_length_encList encItem _).trans hitL
    have hM_sz : (L + L * (2 * L + 1) + 5 * L + 4).size ≤ 3 * L + 12 :=
      size_le_of_le_cubic (by ring_nf; omega)
    have htp : (q.1.1.2.2.take i).length * (2 * L + 1) ≤ L * (2 * L + 1) :=
      Nat.mul_le_mul_right _ htake_len
    have hcub : L + L + L * (2 * L + 1) + 2 * L ≤ 32 * (L + 2) ^ 3 := by ring_nf; omega
    have hw_sz : ((q.1.1.2.2.take i).foldl (innerStep (q.1.1.1, q.2))
        (q.1.2.1 ++ [(.const ((q.1.1.2.1.foldl (initKStep q.2) 1 : ℕ) : ℤ), [])],
         q.1.1.1 + q.1.2.1.length)).2.size ≤ 3 * L + 12 :=
      size_le_of_le_cubic (hbd.2.1.trans (by omega))
    simp only [encInnerAcc, length_encPair, length_encNat_eq_size]
    have h1' := hbd.2.2
    have hmul_sz : (q.1.1.2.2.take i).length *
        ((2 * L + 1) * (8 * (L + L * (2 * L + 1) + 5 * L + 4).size + 17)) ≤
        L * ((2 * L + 1) * (8 * (3 * L + 12) + 17)) :=
      Nat.mul_le_mul htake_len (Nat.mul_le_mul_left _ (by omega))
    have hpoly : 2 * (L * ((2 * L + 1) * (8 * (3 * L + 12) + 17))) + 1 + (3 * L + 12) ≤
        500 * ((eQ q).length + 4) ^ 3 := by
      dsimp only [L]; ring_nf; omega
    omega
  have hbranch0 := hgates.prod (ComputableInPolyTime.listAppend' hxW
    ((ComputableInPolyTime.cons encNat).comp (hell.prod hnilN)))
  have hbranch1 := hgates.prod (ComputableInPolyTime.listAppend' hxW
    ((ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.binary_add' hell (ComputableInPolyTime.const 1)).prod hnilN)))
  have hbranch2 :=
    ((ComputableInPolyTime.fst _ _).comp hinnerFold).prod
      (ComputableInPolyTime.listAppend' hxW
        ((ComputableInPolyTime.cons encNat).comp
          (((ComputableInPolyTime.snd _ _).comp hinnerFold).prod hnilN)))
  have hcond1 := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.decide_eq' had1 (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.decide_eq' had2 (ComputableInPolyTime.const 0))
  have hite := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' had1 (ComputableInPolyTime.const 0)) hbranch0
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hcond1 (ComputableInPolyTime.const true)) hbranch1 hbranch2)
  convert hite using 1
  funext ⟨⟨par, st⟩, ad⟩
  dsimp only [outerStep]
  by_cases h0 : ad.1 = 0
  · simp [h0]
  · by_cases h1 : ad.1 = 1 <;> by_cases h2 : ad.2 = 0 <;> simp [h0, h1, h2]

private def outerPar (r : RawRIT) : OuterPar :=
  let B := factorRefinement r.2.1
  let ngList := B.map extractPerfectPower
  let gList := ngList.map Prod.snd
  let adList := r.2.1.zip r.2.2
  let tList := (B.zip gList).map fun mg => adList.foldl (tStep mg) 1
  (B.length, B.zip ngList, ((B.zip gList).zip tList).zipIdx)

private lemma computableInPolyTime_outerPar :
    ComputableInPolyTime outerPar encRawRIT encOuterPar := by
  have haList : ComputableInPolyTime (fun r : RawRIT => r.2.1) encRawRIT (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hdList : ComputableInPolyTime (fun r : RawRIT => r.2.2) encRawRIT (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hB := computableInPolyTime_factorRefinement.comp haList
  have hextract_u : ComputableInPolyTime extractPerfectPower encNat (encPair encNat encUnary) :=
    ((ComputableInPolyTime.fst encNat encNat).comp computableInPolyTime_extractPerfectPower).prod
      computableInPolyTime_extractPerfectPower_snd_unary
  have hng_u := (ComputableInPolyTime.map hextract_u).comp hB
  have hng_b := (ComputableInPolyTime.map computableInPolyTime_extractPerfectPower).comp hB
  have hgList_b := (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)).comp hng_b
  have hell_u := (ComputableInPolyTime.length_list encNat).comp hB
  have hadList := (ComputableInPolyTime.zip encNat encNat).comp (haList.prod hdList)
  have hBg := (ComputableInPolyTime.zip encNat encNat).comp (hB.prod hgList_b)
  have htList := ComputableInPolyTime.mapWith computableInPolyTime_tOne hadList hBg
  have hbngZip := (ComputableInPolyTime.zip encNat (encPair encNat encUnary)).comp (hB.prod hng_u)
  have hitems := (ComputableInPolyTime.zipIdx (encPair (encPair encNat encNat) encNat)).comp
    ((ComputableInPolyTime.zip (encPair encNat encNat) encNat).comp (hBg.prod htList))
  exact hell_u.prod (hbngZip.prod hitems)

private lemma computableInPolyTime_built :
    ComputableInPolyTime
      (fun r : RawRIT => (r.2.1.zip r.2.2).foldl (outerStep (outerPar r))
        ([(.const 0, []), (.const 1, [])], []))
      encRawRIT encOuterSt := by
  have haList : ComputableInPolyTime (fun r : RawRIT => r.2.1) encRawRIT (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hdList : ComputableInPolyTime (fun r : RawRIT => r.2.2) encRawRIT (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hadList := (ComputableInPolyTime.zip encNat encNat).comp (haList.prod hdList)
  have hKGate_from_pair : ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
        [(ArithOp.const ((p.1.foldl (initKStep p.2) 1 : ℕ) : ℤ), ([] : List ℕ))])
      (encPair (encList encBng) (encPair encNat encNat)) (encList encGateInt) :=
    (ComputableInPolyTime.cons encGateInt).comp
      (((computableInPolyTime_arithOp_const.comp
          (ComputableInPolyTime.intBin_natCast.comp computableInPolyTime_initK)).prod
        (ComputableInPolyTime.const ([] : List ℕ))).prod
        (ComputableInPolyTime.const ([] : List GateInt)))
  obtain ⟨cK, dK, hcK⟩ := hKGate_from_pair.polyBounded_length.exists_le
  let P_r : RawRIT → ℕ := fun r =>
    (encOuterPar (outerPar r)).length +
    (encList (encPair encNat encNat) (r.2.1.zip r.2.2)).length + 4
  have hP_poly : PolyBounded (fun r => (encRawRIT r).length) P_r :=
    (computableInPolyTime_outerPar.polyBounded_length.add hadList.polyBounded_length).add
      (.const 4)
  let initLen : ℕ := (encList encGateInt [(.const 0, []), (.const 1, [])]).length
  let S_r : RawRIT → ℕ := fun r =>
    let P := P_r r
    2 * (initLen + P * (cK * (3 * P + 2) ^ dK + P * ((2 * P + 1) * (8 * (3 * P + 12) + 17)))) +
      1 + P * (2 * (3 * P + 12) + 1)
  have hS_poly : PolyBounded (fun r => (encRawRIT r).length) S_r := by
    have h1 : PolyBounded (fun r => (encRawRIT r).length) (fun r => 3 * P_r r + 2) :=
      ((PolyBounded.const 3).mul hP_poly).add (.const 2)
    have h2 : PolyBounded (fun r => (encRawRIT r).length)
        (fun r => cK * (3 * P_r r + 2) ^ dK) :=
      (PolyBounded.const cK).mul (h1.pow dK)
    have h3 : PolyBounded (fun r => (encRawRIT r).length)
        (fun r => P_r r * ((2 * P_r r + 1) * (8 * (3 * P_r r + 12) + 17))) :=
      hP_poly.mul ((((PolyBounded.const 2).mul hP_poly).add (.const 1)).mul
        (((PolyBounded.const 8).mul (((PolyBounded.const 3).mul hP_poly).add (.const 12))).add
          (.const 17)))
    have h4 : PolyBounded (fun r => (encRawRIT r).length)
        (fun r => 2 * (initLen + P_r r * (cK * (3 * P_r r + 2) ^ dK +
            P_r r * ((2 * P_r r + 1) * (8 * (3 * P_r r + 12) + 17)))) + 1) :=
      ((PolyBounded.const 2).mul ((PolyBounded.const initLen).add (hP_poly.mul (h2.add h3)))).add
        (.const 1)
    have h5 : PolyBounded (fun r => (encRawRIT r).length)
        (fun r => P_r r * (2 * (3 * P_r r + 12) + 1)) :=
      hP_poly.mul (((PolyBounded.const 2).mul (((PolyBounded.const 3).mul hP_poly).add
        (.const 12))).add (.const 1))
    exact h4.add h5
  refine (ComputableInPolyTime.foldlWith_spec (encA := encPair encNat encNat)
    (encL := encList (encPair encNat encNat)) (encB := encOuterSt) (encP := encOuterPar)
    computableInPolyTime_outerPar hadList
    (ComputableInPolyTime.const (([(.const 0, []), (.const 1, [])] : List GateInt), ([] : List ℕ)))
    computableInPolyTime_outerStep
    (invariant := fun r consumed st =>
      let P := P_r r
      st.1.length ≤ 2 + consumed.length * (1 + P * (2 * P + 1)) ∧
      (encList encGateInt st.1).length ≤
        initLen + consumed.length *
          (cK * (3 * P + 2) ^ dK + P * ((2 * P + 1) * (8 * (3 * P + 12) + 17))) ∧
      (encList encNat st.2).length ≤ consumed.length * (2 * (3 * P + 12) + 1))
    (fun _ => ⟨by simp, by simp [initLen], by simp⟩)
    (fun r consumed st ad hpref ⟨h1, h2, h3⟩ => by
      set P := P_r r
      have hP_ge4 : 4 ≤ P := by dsimp only [P, P_r]; omega
      have hellP : (outerPar r).1 ≤ P := by
        have h' : (encUnary (outerPar r).1).length ≤ (encOuterPar (outerPar r)).length := by
          dsimp only [encOuterPar]; enc_len
        simp only [encUnary_apply, List.length_replicate] at h'
        dsimp only [P, P_r]; omega
      have hitP : (encList encItem (outerPar r).2.2).length ≤ P := by
        have h' : (encList encItem (outerPar r).2.2).length ≤
            (encOuterPar (outerPar r)).length := by
          dsimp only [encOuterPar]; enc_len
        dsimp only [P, P_r]; omega
      have hit_lenP : (outerPar r).2.2.length ≤ P :=
        (length_le_length_encList encItem (outerPar r).2.2).trans hitP
      have had_mem : ad ∈ r.2.1.zip r.2.2 := hpref.subset (by simp)
      have had_lenP : (encPair encNat encNat ad).length ≤ P := by
        have h' := length_le_encList_of_mem (encPair encNat encNat) had_mem
        dsimp only [P, P_r]; omega
      have hbng_lenP : (encList encBng (outerPar r).2.1).length ≤ P := by
        have h' : (encList encBng (outerPar r).2.1).length ≤ (encOuterPar (outerPar r)).length := by
          dsimp only [encOuterPar]; enc_len
        dsimp only [P, P_r]; omega
      have hconsP : consumed.length + 1 ≤ P := by
        have h' := hpref.length_le.trans
          (length_le_length_encList (encPair encNat encNat) (r.2.1.zip r.2.2))
        simp only [List.length_append, List.length_singleton] at h'
        dsimp only [P, P_r]; omega
      set stepG := 1 + P * (2 * P + 1)
      set stepE := cK * (3 * P + 2) ^ dK + P * ((2 * P + 1) * (8 * (3 * P + 12) + 17))
      have h1' : st.1.length ≤ 2 + consumed.length * stepG := h1
      have h2' : (encList encGateInt st.1).length ≤ initLen + consumed.length * stepE := h2
      have h3' : (encList encNat st.2).length ≤ consumed.length * (2 * (3 * P + 12) + 1) := h3
      have hG_cap : st.1.length + 1 ≤ 2 + P * stepG := by
        have hmul : (consumed.length + 1) * stepG ≤ P * stepG :=
          Nat.mul_le_mul_right stepG hconsP
        have hsplit : (consumed.length + 1) * stepG = consumed.length * stepG + stepG := by
          rw [Nat.add_mul, one_mul]
        have hsg : 1 ≤ stepG := by dsimp only [stepG]; omega
        omega
      have hstep_base : ∀ w : ℕ, w.size ≤ 3 * P + 12 →
          (encList encNat (st.2 ++ [w])).length ≤
            (consumed ++ [ad]).length * (2 * (3 * P + 12) + 1) := by
        intro w hw
        rw [encList_append, List.length_append]
        have hsing : (encList encNat [w]).length = 2 * w.size + 1 := by
          simp only [encList_cons, encList_nil, List.length_append, List.length_nil,
            Turing.MultiTapeTM.length_frame, length_encNat_eq_size, add_zero]
        rw [hsing, List.length_append, List.length_singleton, Nat.add_mul, one_mul]
        omega
      have hell_cub : (outerPar r).1 ≤ 32 * (P + 2) ^ 3 := by
        have h1c : P ≤ (P + 2) ^ 3 := by
          calc P ≤ P + 2 := by omega
            _ ≤ (P + 2) ^ 3 := Nat.le_self_pow (by omega) _
        omega
      have hell1_cub : (outerPar r).1 + 1 ≤ 32 * (P + 2) ^ 3 := by
        have h1c : P + 1 ≤ (P + 2) ^ 3 := by
          calc P + 1 ≤ P + 2 := by omega
            _ ≤ (P + 2) ^ 3 := Nat.le_self_pow (by omega) _
        omega
      dsimp only [outerStep]
      split_ifs with h0 h1b
      · refine ⟨by change st.1.length ≤ 2 + (consumed ++ [ad]).length * stepG
                   simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
                   omega,
          by change (encList encGateInt st.1).length ≤ initLen + (consumed ++ [ad]).length * stepE
             simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
             omega,
          hstep_base (outerPar r).1 (size_le_of_le_cubic hell_cub)⟩
      · refine ⟨by change st.1.length ≤ 2 + (consumed ++ [ad]).length * stepG
                   simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
                   omega,
          by change (encList encGateInt st.1).length ≤ initLen + (consumed ++ [ad]).length * stepE
             simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
             omega,
          hstep_base ((outerPar r).1 + 1) (size_le_of_le_cubic hell1_cub)⟩
      · set G_cap := 2 + P * stepG
        set gates1 := st.1 ++ [(.const (((outerPar r).2.1.foldl (initKStep ad) 1 : ℕ) : ℤ), [])]
        have hg1_len : gates1.length ≤ G_cap := by
          simp only [gates1, List.length_append, List.length_singleton]; exact hG_cap
        have hk_le : (outerPar r).1 + st.1.length ≤ (outerPar r).1 + gates1.length := by
          simp [gates1]
        have hbd := innerFold_len_bound (outerPar r).1 ad (outerPar r).2.2 gates1
          ((outerPar r).1 + st.1.length) G_cap P hellP hg1_len hk_le hitP
        have hM_le : G_cap + P * (2 * P + 1) + 5 * P + 4 ≤ 32 * (P + 2) ^ 3 := by
          have hP2 : P * (2 * P + 1) ≤ 3 * P * P := by nlinarith
          have hG : G_cap ≤ 2 + P + 3 * P ^ 3 := by
            dsimp only [G_cap, stepG]; nlinarith
          have hcub : (P + 2) ^ 3 = P ^ 3 + 6 * P ^ 2 + 12 * P + 8 := by ring
          nlinarith
        have hM_sz : (G_cap + P * (2 * P + 1) + 5 * P + 4).size ≤ 3 * P + 12 :=
          size_le_of_le_cubic hM_le
        have hK_enc : (encList encGateInt
            [(.const (((outerPar r).2.1.foldl (initKStep ad) 1 : ℕ) : ℤ), [])]).length ≤
            cK * (3 * P + 2) ^ dK := by
          have hle := hcK ((outerPar r).2.1, ad)
          have hpair : (encPair (encList encBng) (encPair encNat encNat)
              ((outerPar r).2.1, ad)).length =
              2 * (encList encBng (outerPar r).2.1).length + 1 +
              (encPair encNat encNat ad).length :=
            length_encPair ((outerPar r).2.1, ad)
          have hplen : (encPair (encList encBng) (encPair encNat encNat)
              ((outerPar r).2.1, ad)).length + 1 ≤ 3 * P + 2 := by omega
          exact hle.trans (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left hplen dK))
        have hres2_sz : ((outerPar r).2.2.foldl (innerStep ((outerPar r).1, ad))
            (gates1, (outerPar r).1 + st.1.length)).2.size ≤ 3 * P + 12 := by
          refine size_le_of_le_cubic (hbd.2.1.trans ?_)
          have hprod : (outerPar r).2.2.length * (2 * P + 1) ≤ P * (2 * P + 1) :=
            Nat.mul_le_mul_right _ hit_lenP
          omega
        refine ⟨?_, ?_, hstep_base _ hres2_sz⟩
        · have h1a := hbd.1
          have hprod : (outerPar r).2.2.length * (2 * P + 1) ≤ P * (2 * P + 1) :=
            Nat.mul_le_mul_right _ hit_lenP
          change ((outerPar r).2.2.foldl (innerStep ((outerPar r).1, ad))
            (gates1, (outerPar r).1 + st.1.length)).1.length ≤
            2 + (consumed ++ [ad]).length * stepG
          have hg1_l : gates1.length = st.1.length + 1 := by simp [gates1]
          simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
          dsimp only [stepG] at h1' ⊢
          omega
        · have h2a := hbd.2.2
          have hg1_enc : (encList encGateInt gates1).length =
              (encList encGateInt st.1).length +
              (encList encGateInt
                [(.const (((outerPar r).2.1.foldl (initKStep ad) 1 : ℕ) : ℤ), [])]).length := by
            simp only [gates1, encList_append, List.length_append]
          rw [hg1_enc] at h2a
          have hmul_b : (outerPar r).2.2.length * ((2 * P + 1) *
              (8 * (G_cap + P * (2 * P + 1) + 5 * P + 4).size + 17)) ≤
              P * ((2 * P + 1) * (8 * (3 * P + 12) + 17)) :=
            Nat.mul_le_mul hit_lenP (Nat.mul_le_mul_left _ (by omega))
          change (encList encGateInt ((outerPar r).2.2.foldl (innerStep ((outerPar r).1, ad))
            (gates1, (outerPar r).1 + st.1.length)).1).length ≤
            initLen + (consumed ++ [ad]).length * stepE
          simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
          dsimp only [stepE] at h2' ⊢
          omega)
    hS_poly
    (fun r consumed st hpref ⟨_, h2, h3⟩ => by
      set P := P_r r
      have hconsP : consumed.length ≤ P := by
        have h' := hpref.length_le.trans
          (length_le_length_encList (encPair encNat encNat) (r.2.1.zip r.2.2))
        dsimp only [P, P_r]; omega
      set stepE := cK * (3 * P + 2) ^ dK + P * ((2 * P + 1) * (8 * (3 * P + 12) + 17))
      have h2' : (encList encGateInt st.1).length ≤ initLen + P * stepE :=
        h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right stepE hconsP) initLen)
      have h3' : (encList encNat st.2).length ≤ P * (2 * (3 * P + 12) + 1) :=
        h3.trans (Nat.mul_le_mul_right _ hconsP)
      have hpair : (encOuterSt st).length =
          2 * (encList encGateInt st.1).length + 1 + (encList encNat st.2).length :=
        length_encPair st
      change (encOuterSt st).length ≤ 2 * (initLen + P * stepE) + 1 + P * (2 * (3 * P + 12) + 1)
      omega)).1

private abbrev RemapPar : Type := (ℕ × ℕ) × (List ℕ × ℕ)
private abbrev encRemapPar : RemapPar ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair (encList encNat) encNat)

private def remapWireFn (par : RemapPar) (w : ℕ) : ℕ :=
  if w < par.1.1 then par.2.1.getD w par.1.2 else par.2.2 + (w - par.1.1)

private lemma computableInPolyTime_remapOne :
    ComputableInPolyTime (fun p : RemapPar × ℕ => remapWireFn p.1 p.2)
      (encPair encRemapPar encNat) encNat := by
  let eP := encPair encRemapPar encNat
  have hk : ComputableInPolyTime (fun p : RemapPar × ℕ => p.1.1.1) eP encNat := by fun_prop
  have hzW : ComputableInPolyTime (fun p : RemapPar × ℕ => p.1.1.2) eP encNat := by fun_prop
  have hxW : ComputableInPolyTime (fun p : RemapPar × ℕ => p.1.2.1) eP (encList encNat) := by
    fun_prop
  have hoff : ComputableInPolyTime (fun p : RemapPar × ℕ => p.1.2.2) eP encNat := by fun_prop
  have hw : ComputableInPolyTime (fun p : RemapPar × ℕ => p.2) eP encNat := by fun_prop
  have hget : ComputableInPolyTime (fun p : RemapPar × ℕ => p.1.2.1.getD p.2 p.1.1.2)
      eP encNat := by
    have hlen := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp hxW)
    have hget0 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hxW hw
    have hite := ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.binary_lt' hw hlen) hget0 hzW
    convert hite using 1
    funext ⟨⟨⟨k, zW⟩, ⟨xW, off⟩⟩, w⟩
    by_cases hlt : w < xW.length
    · simp [hlt, List.getD_eq_getElem?_getD]
    · simp [hlt, List.getD_eq_getElem?_getD]
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.binary_lt' hw hk)
    hget (ComputableInPolyTime.binary_add' hoff (ComputableInPolyTime.binary_sub' hw hk))

private lemma computableInPolyTime_ritReductionRaw :
    ComputableInPolyTime ritReductionRaw encRawRIT encRawRIT := by
  have hk_u : ComputableInPolyTime (fun r : RawRIT => r.1.1) encRawRIT encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hk_b := ComputableInPolyTime.unary_to_binary.comp hk_u
  have hgates0 : ComputableInPolyTime (fun r : RawRIT => r.1.2.1) encRawRIT (encList encGateInt) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have houts0 : ComputableInPolyTime (fun r : RawRIT => r.1.2.2) encRawRIT (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have haList : ComputableInPolyTime (fun r : RawRIT => r.2.1) encRawRIT (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hdList : ComputableInPolyTime (fun r : RawRIT => r.2.2) encRawRIT (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hB := computableInPolyTime_factorRefinement.comp haList
  have hng_b := (ComputableInPolyTime.map computableInPolyTime_extractPerfectPower).comp hB
  have hnList := (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)).comp hng_b
  have hgList_b := (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)).comp hng_b
  have hell_u := (ComputableInPolyTime.length_list encNat).comp hB
  have hell_b := ComputableInPolyTime.unary_to_binary.comp hell_u
  have hadList := (ComputableInPolyTime.zip encNat encNat).comp (haList.prod hdList)
  have hBg := (ComputableInPolyTime.zip encNat encNat).comp (hB.prod hgList_b)
  have htList := ComputableInPolyTime.mapWith computableInPolyTime_tOne hadList hBg
  have hprefixGates :=
    (ComputableInPolyTime.fst (encList encGateInt) (encList encNat)).comp computableInPolyTime_built
  have hxWires :=
    (ComputableInPolyTime.snd (encList encGateInt) (encList encNat)).comp computableInPolyTime_built
  have hoffset := ComputableInPolyTime.binary_add' hell_b
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encGateInt).comp hprefixGates))
  have hremapGate : ComputableInPolyTime
      (fun p : RemapPar × GateInt => (p.2.1, p.2.2.map (remapWireFn p.1)))
      (encPair encRemapPar encGateInt) encGateInt := by
    have hop : ComputableInPolyTime (fun p : RemapPar × GateInt => p.2.1)
        (encPair encRemapPar encGateInt) encArithOpInt :=
      (ComputableInPolyTime.fst encArithOpInt (encList encNat)).comp (ComputableInPolyTime.snd _ _)
    have hargs : ComputableInPolyTime (fun p : RemapPar × GateInt => p.2.2)
        (encPair encRemapPar encGateInt) (encList encNat) :=
      (ComputableInPolyTime.snd encArithOpInt (encList encNat)).comp (ComputableInPolyTime.snd _ _)
    exact hop.prod (ComputableInPolyTime.mapWith computableInPolyTime_remapOne
      (ComputableInPolyTime.fst _ _) hargs)
  have hremapPar := (hk_b.prod hell_b).prod (hxWires.prod hoffset)
  have hshiftedGates := ComputableInPolyTime.mapWith hremapGate hremapPar hgates0
  have hnewGates := ComputableInPolyTime.listAppend' hprefixGates hshiftedGates
  have hnewOuts := ComputableInPolyTime.mapWith computableInPolyTime_remapOne hremapPar houts0
  have hfinal := (hell_u.prod (hnewGates.prod hnewOuts)).prod (hnList.prod htList)
  exact ComputableInPolyTime.of_enc_eq hfinal fun _ => rfl

/-- **Polynomial-time computability of `ritReduction`** on `encRITInstance`. -/
theorem computableInPolyTime_ritReduction :
    ComputableInPolyTime ritReduction encRITInstance encRITInstance := by
  let toRaw : RITInstance → RawRIT := fun inst =>
    ((inst.numVars, inst.circuit.code),
      (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))
  have henc_eq : ∀ inst : RITInstance,
      encRITInstance inst = encRawRIT (toRaw inst) := fun inst => by
    simp only [encRITInstance_eq, encAlgebraicCircuit_eq, encPair_apply,
      Circuit.encCircuit_apply, encRawRIT, toRaw]
  have hcomp : ComputableInPolyTime (fun inst : RITInstance => ritReductionRaw (toRaw inst))
      encRITInstance encRawRIT :=
    computableInPolyTime_ritReductionRaw.comp (ComputableInPolyTime.of_enc_eq
      ComputableInPolyTime.id' fun inst => (henc_eq inst).symm)
  refine ComputableInPolyTime.of_enc_eq hcomp fun inst => ?_
  rw [henc_eq (ritReduction inst)]
  exact congrArg encRawRIT (ritReduction_toRaw inst)

/-- **Appendix A polynomial-time many-one reduction**: `RIT` reduces in deterministic polynomial
time to `RIT` restricted to `CoprimeRITSpec` instances (positive pairwise coprime radicands with
irreducible binomials `X ^ d_i - a_i` over `ℚ`). -/
theorem rit_polyTimeReducible_coprime :
    PolyTimeReducible encRITInstance encRITInstance ritLanguage
      {inst | CoprimeRITSpec inst ∧ inst ∈ ritLanguage} :=
  ⟨ritReduction, computableInPolyTime_ritReduction, fun inst => by
    simp only [Set.mem_ofPred_eq, ritReduction_coprime inst, true_and, ritReduction_iff]⟩

end Papers.arxiv_2202_07961

end

