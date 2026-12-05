/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.Defs

import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Grid Virtual Machine and Linear-Time Multi-Tape Transducers (`arXiv:2210.06845`, Section 3)

This module constructs the multi-tape Turing machine substrate for the Section 3 dynamic
programming algorithm of Ganian, Hamm, Korchemna, Okrasa, and Simonov (`arXiv:2210.06845`):

1. Active-label compression (`activeLabels`) and polynomial-time RPN edge/emptiness scanning
   handling the degenerate `signatureNumber H = 0` (`H = ⊥`) target case.
2. Mixed-radix `B ^ m` boolean grid encoding (`encodeGrid`), streaming axis-rotation and block
   functional transducers (`pickModT`, `blockPredT`), and macro combinators (`pushScalarTrueCmds`,
   `onCoordCmds`, `onSecondCoordCmds`, `andTop2Cmds`, `orTop2Cmds`, `sumOverFinBCmds`).
3. Uniform linear-time (`ComputableInO`) multi-tape Turing machine step certificate
   `computableInO_gridMachineStep` and `SafeMacro` space-bounding calculus.
-/

public section

open Cslib.Complexity Function PaperLib PaperLib.Computability PaperLib.SimpleGraph Set
open Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

universe u

/-! ### 1. Signature Number Dichotomy (`s(H) = 0 ∨ 2 ≤ s(H)`) and Active-Label Compression -/

/-- Every finite loopless graph `H` satisfies either `signatureNumber H = 0` (when `H = ⊥`) or
`2 ≤ signatureNumber H` (since any edge `t ~ s` yields distinct nonempty neighborhoods
`N(t) ≠ N(s)`). -/
theorem signatureNumber_eq_zero_or_two_le {W : Type*} [Finite W] (H : _root_.SimpleGraph W) :
    signatureNumber H = 0 ∨ 2 ≤ signatureNumber H := by
  classical
  cases nonempty_fintype W
  by_cases hempty : IsEmpty (SignatureSets H)
  · exact Or.inl (by simp [signatureNumber_eq_card])
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨⟨S, ⟨s, hs⟩, T, ⟨t, ht⟩, hTS⟩⟩ := hempty
    subst hTS
    have hts : H.Adj t s := mem_sigSet.mp hs t ht
    let S₁ : SignatureSets H :=
      ⟨H.neighborSet t, ⟨s, (H.mem_neighborSet t s).mpr hts⟩, {t}, singleton_nonempty t,
        by ext x; simp⟩
    let S₂ : SignatureSets H :=
      ⟨H.neighborSet s, ⟨t, (H.mem_neighborSet s t).mpr hts.symm⟩, {s}, singleton_nonempty s,
        by ext x; simp⟩
    have hne12 : S₁ ≠ S₂ := by
      intro heq
      have hset : H.neighborSet t = H.neighborSet s := Subtype.ext_iff.mp heq
      have ht_in : t ∈ H.neighborSet s := (H.mem_neighborSet s t).mpr hts.symm
      rw [← hset] at ht_in
      exact H.loopless.irrefl t ((H.mem_neighborSet t t).mp ht_in)
    let emb : Fin 2 ↪ SignatureSets H :=
      { toFun := fun i ↦ if i = 0 then S₁ else S₂
        inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
    right
    rw [signatureNumber_eq_card, Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_embedding emb

/-- Any finite loopless graph with `signatureNumber H = 0` has no edges (`H = ⊥`). -/
theorem eq_bot_of_signatureNumber_eq_zero {W : Type*} [Finite W] {H : _root_.SimpleGraph W}
    (h0 : signatureNumber H = 0) : H = ⊥ := by
  classical
  cases nonempty_fintype W
  ext u v
  simp only [_root_.SimpleGraph.bot_adj, iff_false]
  intro huv
  have hmem : H.neighborSet u ∈ SignatureSets H :=
    ⟨⟨v, (H.mem_neighborSet u v).mpr huv⟩, {u}, singleton_nonempty u, by ext x; simp⟩
  have : Nonempty (SignatureSets H) := ⟨⟨H.neighborSet u, hmem⟩⟩
  have hpos : 0 < signatureNumber H := Nat.card_pos
  omega

/-- All raw label indices referenced in an RPN instruction list. -/
@[expose]
def rawLabels (ops : List (ℕ × (ℕ × ℕ))) : List ℕ :=
  ops.flatMap fun op ↦ [op.2.1, op.2.2]

/-- Single step of `activeLabels` deduplicating label numbers `< k`. -/
@[expose]
def dedupLtStep (k : ℕ) (acc : List ℕ) (x : ℕ) : List ℕ :=
  if decide (x < k) && !(acc.any (· == x)) then acc ++ [x] else acc

/-- Deduplicated list of all label numbers `< inp.width` mentioned in `inp.ops`. Its length `m`
satisfies both `m ≤ inp.width` and `m ≤ 2 * inp.ops.length`. -/
@[expose]
def activeLabels (inp : CwInput) : List ℕ :=
  (rawLabels inp.ops).foldl (dedupLtStep inp.width) []

theorem activeLabels_props (inp : CwInput) :
    (activeLabels inp).Nodup ∧
      (∀ x ∈ activeLabels inp, x < inp.width) ∧
      (∀ x ∈ rawLabels inp.ops, x < inp.width → x ∈ activeLabels inp) := by
  have hfold : ∀ (l : List ℕ) (acc : List ℕ),
      acc.Nodup → (∀ y ∈ acc, y < inp.width) →
      (l.foldl (dedupLtStep inp.width) acc).Nodup ∧
        (∀ y ∈ l.foldl (dedupLtStep inp.width) acc, y < inp.width) ∧
        (∀ y, (y ∈ acc ∨ (y ∈ l ∧ y < inp.width)) →
          y ∈ l.foldl (dedupLtStep inp.width) acc) := by
    intro l
    induction l with
    | nil =>
        intro acc hnd hlt
        exact ⟨hnd, hlt, fun y hy ↦ hy.elim id fun h ↦ (List.not_mem_nil h.1).elim⟩
    | cons x xs ih =>
        intro acc hnd hlt
        simp only [List.foldl_cons, dedupLtStep]
        by_cases hx : x < inp.width ∧ x ∉ acc
        · have hcond : (decide (x < inp.width) && !(acc.any (· == x))) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false]
            exact ⟨hx.1, fun y hy ↦ by simp [show y ≠ x from fun heq ↦ hx.2 (heq ▸ hy)]⟩
          rw [hcond]
          simp only [↓reduceIte]
          have hnd' : (acc ++ [x]).Nodup :=
            List.nodup_append.mpr ⟨hnd, List.nodup_singleton x,
              fun a ha b hb heq ↦ hx.2 (by subst heq; exact (List.mem_singleton.mp hb) ▸ ha)⟩
          have hlt' : ∀ y ∈ acc ++ [x], y < inp.width := by
            intro y hy
            rcases List.mem_append.mp hy with hya | hyx
            · exact hlt y hya
            · exact (List.mem_singleton.mp hyx) ▸ hx.1
          obtain ⟨r1, r2, r3⟩ := ih (acc ++ [x]) hnd' hlt'
          refine ⟨r1, r2, fun y hy ↦ r3 y ?_⟩
          rcases hy with hya | ⟨hycons, hyk⟩
          · exact Or.inl (List.mem_append_left _ hya)
          · rcases List.mem_cons.mp hycons with rfl | hyxs
            · exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))
            · exact Or.inr ⟨hyxs, hyk⟩
        · have hcond : (decide (x < inp.width) && !(acc.any (· == x))) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases hxk : x < inp.width
            · right
              have hmem : x ∈ acc := by tauto
              simpa using hmem
            · left; simpa using hxk
          rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨r1, r2, r3⟩ := ih acc hnd hlt
          refine ⟨r1, r2, fun y hy ↦ r3 y ?_⟩
          rcases hy with hya | ⟨hycons, hyk⟩
          · exact Or.inl hya
          · rcases List.mem_cons.mp hycons with rfl | hyxs
            · exact Or.inl (by tauto)
            · exact Or.inr ⟨hyxs, hyk⟩
  obtain ⟨r1, r2, r3⟩ := hfold (rawLabels inp.ops) [] List.nodup_nil
    (fun _ h ↦ (List.not_mem_nil h).elim)
  exact ⟨r1, r2, fun x hx hxk ↦ r3 x (Or.inr ⟨hx, hxk⟩)⟩

theorem length_activeLabels_le_width (inp : CwInput) :
    (activeLabels inp).length ≤ inp.width := by
  obtain ⟨hnd, hlt, _⟩ := activeLabels_props inp
  have hsub : (activeLabels inp).toFinset ⊆ Finset.range inp.width := by
    intro x hx
    exact Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range inp.width)
  rwa [List.toFinset_card_of_nodup hnd] at hcard

theorem length_activeLabels_le_two_mul_ops (inp : CwInput) :
    (activeLabels inp).length ≤ 2 * inp.ops.length := by
  have hlen : ∀ (l : List ℕ) (acc : List ℕ),
      (l.foldl (dedupLtStep inp.width) acc).length ≤ acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, dedupLtStep]
        split_ifs
        · exact (ih (acc ++ [x])).trans (by simp; omega)
        · exact (ih acc).trans (by simp)
  have hraw : (rawLabels inp.ops).length = 2 * inp.ops.length := by
    unfold rawLabels
    induction inp.ops with
    | nil => simp
    | cons _ tl ih => simp [ih]; omega
  simpa [activeLabels, hraw] using hlen (rawLabels inp.ops) []

private theorem sublist_foldl_dedupLtStep (k : ℕ) :
    ∀ (l acc : List ℕ), List.Sublist (l.foldl (dedupLtStep k) acc) (acc ++ l)
  | [], acc => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, dedupLtStep]
      split_ifs
      · simpa [List.append_assoc] using sublist_foldl_dedupLtStep k xs (acc ++ [x])
      · exact (sublist_foldl_dedupLtStep k xs acc).trans
          (List.Sublist.append_left (List.sublist_cons_self x xs) acc)

theorem encList_length_le_of_sublist {α : Type} (enc : α ↪ List Bool) :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → (encList enc l₁).length ≤ (encList enc l₂).length
  | _, _, .slnil => le_rfl
  | _, _, .cons _ h => (encList_length_le_of_sublist enc h).trans (by simp)
  | _, _, .cons_cons _ h => by
      have ih := encList_length_le_of_sublist enc h
      simp only [encList_cons, List.length_append]
      omega

/-- Binary equality test on `encNat` in polynomial time. -/
private theorem nat_beq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x ↦ f x == g x) enc encBool :=
  ComputableInPolyTime.beq hf hg

private def cmpBitStep (ab : ℕ × ℕ) (acc : Bool) (i : ℕ) : Bool :=
  if ab.1.testBit i == ab.2.testBit i then acc else ab.2.testBit i

private theorem foldl_cmpBitStep_mod :
    ∀ (k a b : ℕ),
      (List.range k).foldl (cmpBitStep (a, b)) false = decide (a % 2 ^ k < b % 2 ^ k)
  | 0, a, b => by simp [Nat.mod_one]
  | k + 1, a, b => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_cmpBitStep_mod k a b]
      have h2k_pos : 0 < 2 ^ k := by
        induction k with
        | zero => decide
        | succ m ih => rw [Nat.pow_succ]; omega
      have hdecomp : ∀ x : ℕ, x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := by
        intro x
        have h1 := Nat.div_add_mod x (2 ^ k)
        have h2 := Nat.div_add_mod (x / 2 ^ k) 2
        have hlt_m : x % 2 ^ k < 2 ^ k := Nat.mod_lt x h2k_pos
        have hlt_tot : x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) < 2 ^ (k + 1) := by
          rw [Nat.pow_succ]
          generalize 2 ^ k = P at hlt_m ⊢
          rcases Nat.mod_two_eq_zero_or_one (x / P) with hd | hd <;> (rw [hd]; omega)
        have hfull : x = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) +
            2 ^ (k + 1) * ((x / 2 ^ k) / 2) := by
          rw [Nat.pow_succ]
          calc x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := h1.symm
            _ = 2 ^ k * (2 * ((x / 2 ^ k) / 2) + (x / 2 ^ k) % 2) + x % 2 ^ k := by
                congr 2; exact h2.symm
            _ = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) + 2 ^ k * 2 * ((x / 2 ^ k) / 2) := by ring
        conv_lhs => rw [hfull]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_tot]
      have htb : ∀ x : ℕ, x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
        intro x
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h0 | h1
        · simp [h0]
        · simp [h1]
      have ham : a % 2 ^ k < 2 ^ k := Nat.mod_lt a h2k_pos
      have hbm : b % 2 ^ k < 2 ^ k := Nat.mod_lt b h2k_pos
      dsimp [cmpBitStep]
      rw [htb a, htb b, hdecomp a, hdecomp b]
      generalize 2 ^ k = P at ham hbm ⊢
      rcases Nat.mod_two_eq_zero_or_one (a / P) with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one (b / P) with hb2 | hb2
      · simp [ha2, hb2]
      · rw [ha2, hb2]
        change true = decide (a % P + P * 0 < b % P + P * 1)
        symm; rw [decide_eq_true_eq]; omega
      · rw [ha2, hb2]
        change false = decide (a % P + P * 1 < b % P + P * 0)
        symm; rw [decide_eq_false_iff_not]; omega
      · rw [ha2, hb2]
        change decide (a % P < b % P) = decide (a % P + P * 1 < b % P + P * 1)
        rw [decide_eq_decide]; omega

/-- Binary strict comparison `decide (f x < g x)` on `encNat` in polynomial time. -/
theorem nat_lt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x ↦ decide (f x < g x)) enc encBool := by
  open ComputableInPolyTime in
  have hbitsA := (of_eq (encIn := encNat) (encOut := encBits) (f := Nat.bits) fun _ ↦ rfl).comp hf
  have hbitsB := (of_eq (encIn := encNat) (encOut := encBits) (f := Nat.bits) fun _ ↦ rfl).comp hg
  have hlenA : ComputableInPolyTime (fun x ↦ (f x).bits.length) enc encUnary :=
    (length_list encBool).comp (ComputableInDegree.bitsToList.computableInPolyTime.comp hbitsA)
  have hlenB : ComputableInPolyTime (fun x ↦ (g x).bits.length) enc encUnary :=
    (length_list encBool).comp (ComputableInDegree.bitsToList.computableInPolyTime.comp hbitsB)
  have hL := unary_add' hlenA hlenB
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × ℕ ↦ cmpBitStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encNat encNat) encBool) encUnary) encBool := by
    unfold cmpBitStep
    have hp := fst (encPair (encPair encNat encNat) encBool) encUnary
    have hi := snd (encPair (encPair encNat encNat) encBool) encUnary
    have hab := hp.fst'
    have hacc := hp.snd'
    have hta := binary_testBit hab.fst' hi
    have htb := binary_testBit hab.snd' hi
    exact (ComputableInPolyTime.beq hta htb).ite' hacc htb
  have hfold := foldlWith (B := fun _ ↦ 4) (hf.prod hg) (range.comp hL) (const false) hstep
    (const 4).polyBounded (fun _ _ _ ↦ by simp)
  refine hfold.of_enc_eq fun x ↦ ?_
  have hltA : f x < 2 ^ ((f x).bits.length + (g x).bits.length) := by
    have h1 : f x < 2 ^ (f x).bits.length := by
      rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self (f x)
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hltB : g x < 2 ^ ((f x).bits.length + (g x).bits.length) := by
    have h1 : g x < 2 ^ (g x).bits.length := by
      rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self (g x)
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  dsimp only [Function.comp_apply]
  rw [foldl_cmpBitStep_mod, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]

theorem computableInPolyTime_activeLabels :
    ComputableInPolyTime activeLabels encCwInput (encList encNat) := by
  open ComputableInPolyTime in
  let encOp := encPair encNat (encPair encNat encNat)
  have hraw : ComputableInPolyTime (fun inp : CwInput ↦ rawLabels inp.ops)
      encCwInput (encList encNat) := by
    unfold rawLabels
    refine flatMapWithInput (encCwInput_ops_polyTime id') ?_
    have ha : ComputableInPolyTime (fun p : CwInput × (ℕ × (ℕ × ℕ)) ↦ p.2.2.1)
        (encPair encCwInput encOp) encNat := ((snd _ _).snd').fst'
    have hb : ComputableInPolyTime (fun p : CwInput × (ℕ × (ℕ × ℕ)) ↦ p.2.2.2)
        (encPair encCwInput encOp) encNat := ((snd _ _).snd').snd'
    exact (cons encNat).comp (ha.prod ((cons encNat).comp (hb.prod (const []))))
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ ↦ dedupLtStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList encNat)) encNat) (encList encNat) := by
    unfold dedupLtStep
    let encIn := encPair (encPair encNat (encList encNat)) encNat
    have hk : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ ↦ p.1.1) encIn encNat :=
      (fst _ _).fst'
    have hacc : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ ↦ p.1.2) encIn (encList encNat) :=
      (fst _ _).snd'
    have hx : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ ↦ p.2) encIn encNat := snd _ _
    have hlt : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ ↦ decide (p.2 < p.1.1))
        encIn encBool := nat_lt hx hk
    have hany : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ ↦ p.1.2.any (· == p.2))
        encIn encBool :=
      anyWithInput hacc (nat_beq (snd _ _) ((fst _ _).snd'))
    have hcond := bool_and.comp (hlt.prod (bool_not.comp hany))
    have happ := (listAppend encNat).comp (hacc.prod ((cons encNat).comp (hx.prod (const []))))
    exact hcond.ite' happ hacc
  exact foldlWith (encCwInput_width_polyTime id') hraw (const []) hstep
    hraw.polyBounded_length fun inp i _ ↦ by
      have hsub : List.Sublist
          (((rawLabels inp.ops).take i).foldl (dedupLtStep inp.width) [])
          (rawLabels inp.ops) :=
        (sublist_foldl_dedupLtStep inp.width ((rawLabels inp.ops).take i) []).trans
          (by simpa using List.take_sublist i (rawLabels inp.ops))
      exact encList_length_le_of_sublist encNat hsub

/-! ### 2. Polynomial-Time RPN Scanner and Degenerate Deciders (`IsEmpty W` and `H = ⊥`) -/

/-- Update position `idx` of a length-`m` bit vector to `val`. -/
@[expose]
def setBitAt (m idx : ℕ) (val : Bool) (P : List Bool) : List Bool :=
  (List.range m).map fun j ↦ if j == idx then val else P.getD j false

theorem length_setBitAt (m idx : ℕ) (val : Bool) (P : List Bool) :
    (setBitAt m idx val P).length = m := by
  simp [setBitAt]

theorem getD_setBitAt (m idx : ℕ) (val : Bool) (P : List Bool) (j : ℕ) (hj : j < m) :
    (setBitAt m idx val P).getD j false = if j = idx then val else P.getD j false := by
  simp [setBitAt, List.getD_eq_getElem?_getD, hj, beq_iff_eq]

/-- Length-`m` unit bit vector with `true` only at `idx`. -/
@[expose]
def singleBitVec (m idx : ℕ) : List Bool :=
  (List.range m).map (· == idx)

theorem length_singleBitVec (m idx : ℕ) : (singleBitVec m idx).length = m := by
  simp [singleBitVec]

theorem getD_singleBitVec (m idx j : ℕ) (hj : j < m) :
    (singleBitVec m idx).getD j false = decide (j = idx) := by
  rcases eq_or_ne j idx with rfl | h
  · simp [singleBitVec, List.getD_eq_getElem?_getD, hj]
  · simp [singleBitVec, List.getD_eq_getElem?_getD, hj, h]

theorem computableInPolyTime_singleBitVec :
    ComputableInPolyTime (fun q : ℕ × ℕ ↦ singleBitVec q.1 q.2)
      (encPair encUnary encUnary) encBits := by
  open ComputableInPolyTime in
  unfold singleBitVec
  have hrng : ComputableInPolyTime (fun q : ℕ × ℕ ↦ List.range q.1)
      (encPair encUnary encUnary) (encList encUnary) :=
    range.comp (fst encUnary encUnary)
  have hlst : ComputableInPolyTime (fun q : ℕ × ℕ ↦ (List.range q.1).map (· == q.2))
      (encPair encUnary encUnary) (encList encBool) :=
    mapWithInput hrng
      (unary_beq (snd (encPair encUnary encUnary) encUnary)
        ((fst (encPair encUnary encUnary) encUnary).snd'))
  exact ComputableInDegree.listToBits.computableInPolyTime.comp hlst

theorem computableInPolyTime_setBitAt :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × List Bool ↦ setBitAt q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encBool) encBits) encBits := by
  open ComputableInPolyTime in
  unfold setBitAt
  let encQ := encPair (encPair (encPair encUnary encUnary) encBool) encBits
  have hrng : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × List Bool ↦ List.range q.1.1.1) encQ (encList encUnary) :=
    range.comp (((fst _ _).fst').fst')
  have hlst : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × List Bool ↦
        (List.range q.1.1.1).map fun j ↦ if j == q.1.1.2 then q.1.2 else q.2.getD j false)
      encQ (encList encBool) := by
    refine mapWithInput hrng ?_
    have hq := fst encQ encUnary
    have hj := snd encQ encUnary
    have heq := unary_beq hj (((hq.fst').fst').snd')
    have hval := (hq.fst').snd'
    have hget := bitsGetDWithInput hq.snd' hj false
    exact heq.ite' hval hget
  exact ComputableInDegree.listToBits.computableInPolyTime.comp hlst

private def rpnEdgeStep (par : ℕ × List ℕ) (stk : List (Bool × List Bool))
    (op : ℕ × (ℕ × ℕ)) : List (Bool × List Bool) :=
  let k := par.1
  let act := par.2
  let m := act.length
  let tag := op.1
  let a := op.2.1
  let b := op.2.2
  if tag == 0 then
    if a < k then (false, singleBitVec m (act.idxOf a)) :: stk
    else (false, List.replicate m false) :: stk
  else if tag == 1 then
    if !stk.isEmpty && !(stk.tail.isEmpty) then
      let top2 := stk.headD (false, [])
      let top1 := stk.tail.headD (false, [])
      (top1.1 || top2.1, List.zipWith (· || ·) top1.2 top2.2) :: stk.tail.tail
    else stk
  else if tag == 2 then
    if !stk.isEmpty && decide (a < k) && decide (b < k) && !(a == b) then
      let top := stk.headD (false, [])
      let ia := act.idxOf a
      let ib := act.idxOf b
      (top.1 || (top.2.getD ia false && top.2.getD ib false), top.2) :: stk.tail
    else stk
  else if tag == 3 then
    if !stk.isEmpty && decide (a < k) && decide (b < k) && !(a == b) then
      let top := stk.headD (false, [])
      let ia := act.idxOf a
      let ib := act.idxOf b
      let P' :=
        if top.2.getD ia false then setBitAt m ib true (setBitAt m ia false top.2)
        else top.2
      (top.1, P') :: stk.tail
    else stk
  else stk

private def rpnEdgeSummary (inp : CwInput) : Bool × List Bool :=
  let act := activeLabels inp
  let m := act.length
  (inp.ops.foldl (rpnEdgeStep (inp.width, act)) []).headD (false, List.replicate m false)

private theorem getD_cons_0 {α : Type*} (x d : α) (xs : List α) :
    (x :: xs).getD 0 d = x := rfl

private theorem getD_cons_add1 {α : Type*} (x d : α) (xs : List α) (n : ℕ) :
    (x :: xs).getD (n + 1) d = xs.getD n d := rfl

private theorem rpnEdgeStep_inv (inp : CwInput) :
    ∀ (pref : List (ℕ × (ℕ × ℕ))),
      (∀ op ∈ pref, op ∈ inp.ops) →
      (pref.foldl (rpnEdgeStep (inp.width, activeLabels inp)) []).length =
        (evalCwOps inp.width pref []).length ∧
        ∀ (t : ℕ), t < (evalCwOps inp.width pref []).length →
          ((pref.foldl (rpnEdgeStep (inp.width, activeLabels inp)) []).getD t (false,
            [])).2.length =
            (activeLabels inp).length ∧
          (∀ x : ((evalCwOps inp.width pref []).getD t .empty).Vertex,
            (((evalCwOps inp.width pref []).getD t .empty).label x).1 ∈ activeLabels inp) ∧
          (∀ (j : ℕ), j < (activeLabels inp).length →
            (((pref.foldl (rpnEdgeStep (inp.width, activeLabels inp)) []).getD t
              (false, [])).2.getD j false = true ↔
              ∃ x : ((evalCwOps inp.width pref []).getD t .empty).Vertex,
                (((evalCwOps inp.width pref []).getD t .empty).label x).1 =
                  (activeLabels inp).getD j 0)) ∧
          (((pref.foldl (rpnEdgeStep (inp.width, activeLabels inp)) []).getD t
              (false, [])).1 = true ↔
            ∃ x y : ((evalCwOps inp.width pref []).getD t .empty).Vertex,
              ((evalCwOps inp.width pref []).getD t .empty).graph.Adj x y) := by
  intro pref
  induction pref using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton pref op ih =>
      intro hsub
      obtain ⟨hlen, hinv⟩ := ih fun o ho ↦ hsub o (List.mem_append_left _ ho)
      have hop_mem : op ∈ inp.ops := hsub op (List.mem_append_right _ (List.mem_singleton_self op))
      have ha_raw : op.2.1 ∈ rawLabels inp.ops :=
        List.mem_flatMap.mpr ⟨op, hop_mem, List.mem_cons_self⟩
      have hb_raw : op.2.2 ∈ rawLabels inp.ops :=
        List.mem_flatMap.mpr ⟨op, hop_mem, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
      obtain ⟨hnd, _, hmem_act⟩ := activeLabels_props inp
      set act := activeLabels inp
      set m := act.length
      have hact_getD : ∀ j (hj : j < m), act.getD j 0 = act[j]'hj := fun j hj ↦ by
        simp [List.getD_eq_getElem?_getD, show j < act.length from hj]
      set eStk := evalCwOps inp.width pref []
      set bStk := pref.foldl (rpnEdgeStep (inp.width, act)) []
      have he_app : evalCwOps inp.width (pref ++ [op]) [] = evalCwOp inp.width eStk op := by
        simp [eStk]
      have hb_app : (pref ++ [op]).foldl (rpnEdgeStep (inp.width, act)) [] =
          rpnEdgeStep (inp.width, act) bStk op := by
        simp [bStk]
      rw [he_app, hb_app]
      rcases op with ⟨tag, a, b⟩
      by_cases h0 : tag = 0
      · subst h0
        by_cases hak : a < inp.width
        · have ha_in : a ∈ act := hmem_act a ha_raw hak
          have hia_lt : act.idxOf a < m := List.idxOf_lt_length_iff.mpr ha_in
          have hact_ia : act.getD (act.idxOf a) 0 = a :=
            (hact_getD _ hia_lt).trans (List.getElem_idxOf hia_lt)
          have hb_step : rpnEdgeStep (inp.width, act) bStk (0, (a, b)) =
              (false, singleBitVec m (act.idxOf a)) :: bStk := by
            simp [rpnEdgeStep, hak, m]
          have he_step : evalCwOp inp.width eStk (0, (a, b)) =
              (.vertex ⟨a, hak⟩) :: eStk :=
            evalCwOp_zero_lt hak eStk
          rw [hb_step, he_step]
          refine ⟨by simp [hlen], fun t ht ↦ ?_⟩
          cases t with
          | zero =>
              simp only [getD_cons_0]
              refine ⟨length_singleBitVec m _, fun _ ↦ ha_in, fun j hj ↦ ?_, ?_⟩
              · rw [getD_singleBitVec m (act.idxOf a) j hj, decide_eq_true_eq]
                constructor
                · intro h; subst h; exact ⟨(), hact_ia.symm⟩
                · rintro ⟨⟨⟩, heq⟩
                  have h1 : act[act.idxOf a]'hia_lt = act[j]'hj := by
                    rw [← hact_getD _ hia_lt, ← hact_getD _ hj, hact_ia]; exact heq
                  exact ((List.Nodup.getElem_inj_iff hnd).mp h1).symm
              · simp only [Bool.false_eq_true, false_iff]
                rintro ⟨x, y, hxy⟩
                exact hxy
          | succ t' =>
              simp only [getD_cons_add1]
              exact hinv t' (Nat.lt_of_succ_lt_succ ht)
        · have hb_step : rpnEdgeStep (inp.width, act) bStk (0, (a, b)) =
              (false, List.replicate m false) :: bStk := by
            simp [rpnEdgeStep, hak, m]
          have he_step : evalCwOp inp.width eStk (0, (a, b)) = .empty :: eStk :=
            evalCwOp_zero_not_lt hak eStk
          rw [hb_step, he_step]
          refine ⟨by simp [hlen], fun t ht ↦ ?_⟩
          cases t with
          | zero =>
              simp only [getD_cons_0]
              refine ⟨List.length_replicate, fun (x : Empty) ↦ x.elim, fun j hj ↦ ?_, ?_⟩
              · have hgf : (List.replicate m false).getD j false = false := by
                  simp [List.getD_eq_getElem?_getD, show j < m from hj]
                rw [hgf]
                simp only [Bool.false_eq_true, false_iff]
                exact fun ⟨(x : Empty), _⟩ ↦ x.elim
              · simp only [Bool.false_eq_true, false_iff]
                exact fun ⟨(x : Empty), _⟩ ↦ x.elim
          | succ t' =>
              simp only [getD_cons_add1]
              exact hinv t' (Nat.lt_of_succ_lt_succ ht)
      · by_cases h1 : tag = 1
        · subst h1
          rcases heStk : eStk with _ | ⟨e₂, _ | ⟨e₁, restE⟩⟩
          · have hb_nil : bStk = [] :=
              List.eq_nil_of_length_eq_zero (by rw [hlen, heStk]; rfl)
            have hb_step : rpnEdgeStep (inp.width, act) [] (1, (a, b)) = [] := rfl
            have he_step : evalCwOp inp.width [] (1, (a, b)) = [] := rfl
            rw [hb_nil, hb_step, he_step]
            simp
          · rcases hbStk : bStk with _ | ⟨b₂, _ | _⟩
            · exfalso; rw [heStk, hbStk] at hlen; cases hlen
            · have hb_step : rpnEdgeStep (inp.width, act) [b₂] (1, (a, b)) = [b₂] := rfl
              have he_step : evalCwOp inp.width [e₂] (1, (a, b)) = [e₂] := rfl
              rw [hb_step, he_step]
              rw [heStk, hbStk] at hlen hinv
              exact ⟨hlen, hinv⟩
            · exfalso; rw [heStk, hbStk] at hlen; simp at hlen
          · rcases hbStk : bStk with _ | ⟨b₂, _ | ⟨b₁, restB⟩⟩
            · exfalso; rw [heStk, hbStk] at hlen; cases hlen
            · exfalso; rw [heStk, hbStk] at hlen; simp at hlen
            · have hinv0 := hinv 0 (by rw [heStk]; simp)
              have hinv1 := hinv 1 (by rw [heStk]; simp)
              rw [heStk, hbStk] at hinv0 hinv1
              simp only [getD_cons_0, getD_cons_add1] at hinv0 hinv1
              have hb_step : rpnEdgeStep (inp.width, act) (b₂ :: b₁ :: restB) (1, (a, b)) =
                  (b₁.1 || b₂.1, List.zipWith (· || ·) b₁.2 b₂.2) :: restB := rfl
              have he_step : evalCwOp inp.width (e₂ :: e₁ :: restE) (1, (a, b)) =
                  (.union e₁ e₂) :: restE := rfl
              rw [hb_step, he_step]
              refine ⟨by rw [heStk, hbStk] at hlen; simp at hlen ⊢; omega, fun t ht ↦ ?_⟩
              cases t with
              | zero =>
                  simp only [getD_cons_0]
                  have hzl : (List.zipWith (· || ·) b₁.2 b₂.2).length = m := by
                    simp [hinv0.1, hinv1.1, m]
                  refine ⟨hzl, fun x ↦ ?_, fun j hj ↦ ?_, ?_⟩
                  · rcases x with x₁ | x₂
                    · exact hinv1.2.1 x₁
                    · exact hinv0.2.1 x₂
                  · have hget : (List.zipWith (· || ·) b₁.2 b₂.2).getD j false =
                        (b₁.2.getD j false || b₂.2.getD j false) := by
                      have hj1 : j < b₁.2.length := hinv1.1 ▸ hj
                      have hj2 : j < b₂.2.length := hinv0.1 ▸ hj
                      simp [List.getD_eq_getElem?_getD, hj1, hj2]
                    rw [hget, Bool.or_eq_true, hinv1.2.2.1 j hj, hinv0.2.2.1 j hj]
                    exact ⟨fun h ↦ h.elim (fun ⟨x, hx⟩ ↦ ⟨.inl x, hx⟩)
                        (fun ⟨y, hy⟩ ↦ ⟨.inr y, hy⟩),
                      fun ⟨z, hz⟩ ↦ match z with
                        | .inl x => Or.inl ⟨x, hz⟩
                        | .inr y => Or.inr ⟨y, hz⟩⟩
                  · rw [Bool.or_eq_true, hinv1.2.2.2, hinv0.2.2.2]
                    simp only [_root_.SimpleGraph.CwExpr.graph_union]
                    constructor
                    · rintro (⟨x, y, hxy⟩ | ⟨x, y, hxy⟩)
                      · exact ⟨.inl x, .inl y, hxy⟩
                      · exact ⟨.inr x, .inr y, hxy⟩
                    · rintro ⟨x | x, y | y, hxy⟩
                      · exact Or.inl ⟨x, y, hxy⟩
                      · cases hxy
                      · cases hxy
                      · exact Or.inr ⟨x, y, hxy⟩
              | succ t' =>
                  have ht2 : t' + 2 < eStk.length := by rw [heStk]; simp at ht ⊢; omega
                  have hprev := hinv (t' + 2) ht2
                  rw [heStk, hbStk] at hprev
                  simp only [getD_cons_add1] at hprev ⊢
                  exact hprev
        · by_cases h2 : tag = 2
          · subst h2
            rcases heStk : eStk with _ | ⟨e, restE⟩
            · have hb_nil : bStk = [] :=
                List.eq_nil_of_length_eq_zero (by rw [hlen, heStk]; rfl)
              have hb_step : rpnEdgeStep (inp.width, act) [] (2, (a, b)) = [] := rfl
              have he_step : evalCwOp inp.width [] (2, (a, b)) = [] := rfl
              rw [hb_nil, hb_step, he_step]; simp
            · rcases hbStk : bStk with _ | ⟨b₀, restB⟩
              · exfalso; rw [heStk, hbStk] at hlen; cases hlen
              · by_cases hcond : a < inp.width ∧ b < inp.width ∧ a ≠ b
                · obtain ⟨hak, hbk, hne_ab⟩ := hcond
                  have hne_fin : (⟨a, hak⟩ : Fin inp.width) ≠ ⟨b, hbk⟩ :=
                    fun h ↦ hne_ab (congrArg Fin.val h)
                  have ha_in : a ∈ act := hmem_act a ha_raw hak
                  have hb_in : b ∈ act := hmem_act b hb_raw hbk
                  have hia_lt : act.idxOf a < m := List.idxOf_lt_length_iff.mpr ha_in
                  have hib_lt : act.idxOf b < m := List.idxOf_lt_length_iff.mpr hb_in
                  have hact_ia : act.getD (act.idxOf a) 0 = a :=
                    (hact_getD _ hia_lt).trans (List.getElem_idxOf hia_lt)
                  have hact_ib : act.getD (act.idxOf b) 0 = b :=
                    (hact_getD _ hib_lt).trans (List.getElem_idxOf hib_lt)
                  have hinv0 := hinv 0 (by rw [heStk]; simp)
                  rw [heStk, hbStk] at hinv0
                  simp only [getD_cons_0] at hinv0
                  have hb_step : rpnEdgeStep (inp.width, act) (b₀ :: restB) (2, (a, b)) =
                      (b₀.1 || (b₀.2.getD (act.idxOf a) false && b₀.2.getD (act.idxOf b) false),
                        b₀.2) :: restB := by
                    simp [rpnEdgeStep, hak, hbk, hne_ab]
                  have he_step : evalCwOp inp.width (e :: restE) (2, (a, b)) =
                      (.join ⟨a, hak⟩ ⟨b, hbk⟩ hne_fin e) :: restE :=
                    evalCwOp_two_cons_of_valid hak hbk hne_fin e restE
                  rw [hb_step, he_step]
                  refine ⟨by rw [heStk, hbStk] at hlen; simp at hlen ⊢; omega, fun t ht ↦ ?_⟩
                  cases t with
                  | zero =>
                      simp only [getD_cons_0]
                      refine ⟨hinv0.1, hinv0.2.1, hinv0.2.2.1, ?_⟩
                      rw [Bool.or_eq_true, Bool.and_eq_true, hinv0.2.2.2,
                        hinv0.2.2.1 _ hia_lt, hinv0.2.2.1 _ hib_lt, hact_ia, hact_ib]
                      constructor
                      · rintro (⟨x, y, hxy⟩ | ⟨⟨x, hx⟩, ⟨y, hy⟩⟩)
                        · exact ⟨x, y, Or.inl hxy⟩
                        · exact ⟨x, y, Or.inr (Or.inl ⟨Fin.ext hx, Fin.ext hy⟩)⟩
                      · rintro ⟨x, y, hxy | ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
                        · exact Or.inl ⟨x, y, hxy⟩
                        · exact Or.inr ⟨⟨x, congrArg Fin.val hx⟩, ⟨y, congrArg Fin.val hy⟩⟩
                        · exact Or.inr ⟨⟨y, congrArg Fin.val hy⟩, ⟨x, congrArg Fin.val hx⟩⟩
                  | succ t' =>
                      have ht1 : t' + 1 < eStk.length := by rw [heStk]; simp at ht ⊢; omega
                      have hprev := hinv (t' + 1) ht1
                      rw [heStk, hbStk] at hprev
                      simp only [getD_cons_add1] at hprev ⊢
                      exact hprev
                · have hb_step : rpnEdgeStep (inp.width, act) (b₀ :: restB) (2, (a, b)) =
                      b₀ :: restB := by
                    unfold rpnEdgeStep
                    by_cases hak : a < inp.width
                    · by_cases hbk : b < inp.width
                      · have hab : a = b := by tauto
                        simp [hbk, hab]
                      · simp [hak, hbk]
                    · simp [hak]
                  have he_step : evalCwOp inp.width (e :: restE) (2, (a, b)) = e :: restE :=
                    evalCwOp_two_cons_of_invalid hcond e restE
                  rw [hb_step, he_step]
                  rw [heStk, hbStk] at hlen hinv
                  exact ⟨hlen, hinv⟩
          · by_cases h3 : tag = 3
            · subst h3
              rcases heStk : eStk with _ | ⟨e, restE⟩
              · have hb_nil : bStk = [] :=
                  List.eq_nil_of_length_eq_zero (by rw [hlen, heStk]; rfl)
                have hb_step : rpnEdgeStep (inp.width, act) [] (3, (a, b)) = [] := rfl
                have he_step : evalCwOp inp.width [] (3, (a, b)) = [] := rfl
                rw [hb_nil, hb_step, he_step]; simp
              · rcases hbStk : bStk with _ | ⟨b₀, restB⟩
                · exfalso; rw [heStk, hbStk] at hlen; cases hlen
                · by_cases hcond : a < inp.width ∧ b < inp.width ∧ a ≠ b
                  · obtain ⟨hak, hbk, hne_ab⟩ := hcond
                    have hne_fin : (⟨a, hak⟩ : Fin inp.width) ≠ ⟨b, hbk⟩ :=
                      fun h ↦ hne_ab (congrArg Fin.val h)
                    have ha_in : a ∈ act := hmem_act a ha_raw hak
                    have hb_in : b ∈ act := hmem_act b hb_raw hbk
                    have hia_lt : act.idxOf a < m := List.idxOf_lt_length_iff.mpr ha_in
                    have hib_lt : act.idxOf b < m := List.idxOf_lt_length_iff.mpr hb_in
                    have hact_ia : act.getD (act.idxOf a) 0 = a :=
                      (hact_getD _ hia_lt).trans (List.getElem_idxOf hia_lt)
                    have hact_ib : act.getD (act.idxOf b) 0 = b :=
                      (hact_getD _ hib_lt).trans (List.getElem_idxOf hib_lt)
                    have hinv0 := hinv 0 (by rw [heStk]; simp)
                    rw [heStk, hbStk] at hinv0
                    simp only [getD_cons_0] at hinv0
                    have hb_step : rpnEdgeStep (inp.width, act) (b₀ :: restB) (3, (a, b)) =
                        (b₀.1, if b₀.2.getD (act.idxOf a) false then
                            setBitAt m (act.idxOf b) true (setBitAt m (act.idxOf a) false b₀.2)
                          else b₀.2) :: restB := by
                      simp [rpnEdgeStep, hak, hbk, hne_ab, m]
                    have he_step : evalCwOp inp.width (e :: restE) (3, (a, b)) =
                        (.relabel ⟨a, hak⟩ ⟨b, hbk⟩ hne_fin e) :: restE :=
                      evalCwOp_three_cons_of_valid hak hbk hne_fin e restE
                    rw [hb_step, he_step]
                    refine ⟨by rw [heStk, hbStk] at hlen; simp at hlen ⊢; omega, fun t ht ↦ ?_⟩
                    cases t with
                    | zero =>
                        simp only [getD_cons_0]
                        refine ⟨?_, ?_, ?_, ?_⟩
                        · split_ifs <;> simp [length_setBitAt, hinv0.1, m]
                        · intro x
                          simp only [_root_.SimpleGraph.CwExpr.label_relabel]
                          split_ifs <;> [exact hb_in; exact hinv0.2.1 x]
                        · intro j hj
                          by_cases hp_ia : b₀.2.getD (act.idxOf a) false = true
                          · simp only [hp_ia, ↓reduceIte,
                              getD_setBitAt m (act.idxOf b) true _ j hj,
                              getD_setBitAt m (act.idxOf a) false _ j hj]
                            obtain ⟨x₀, hx₀⟩ := (hinv0.2.2.1 _ hia_lt).mp hp_ia
                            by_cases hj_ib : j = act.idxOf b
                            · subst hj_ib
                              simp only [↓reduceIte, true_iff]
                              have hlbl : e.label x₀ = ⟨a, hak⟩ := Fin.ext (hx₀.trans hact_ia)
                              refine ⟨x₀, ?_⟩
                              simp only [_root_.SimpleGraph.CwExpr.label_relabel, hlbl, ↓reduceIte]
                              exact hact_ib.symm
                            · by_cases hj_ia : j = act.idxOf a
                              · subst hj_ia
                                simp only [hj_ib, ↓reduceIte, Bool.false_eq_true, false_iff]
                                rintro ⟨x, hx⟩
                                simp only [_root_.SimpleGraph.CwExpr.label_relabel] at hx
                                split_ifs at hx with hxa
                                · exact hne_ab (hact_ia.symm.trans hx.symm)
                                · exact hxa (Fin.ext (hx.trans hact_ia))
                              · simp only [hj_ib, hj_ia, ↓reduceIte, hinv0.2.2.1 j hj]
                                have hne_ja : act.getD j 0 ≠ a := fun h ↦ by
                                  have h1 : act[j]'hj = act[act.idxOf a]'hia_lt := by
                                    rw [← hact_getD _ hj, ← hact_getD _ hia_lt, h, hact_ia]
                                  exact hj_ia ((List.Nodup.getElem_inj_iff hnd).mp h1)
                                have hne_jb : act.getD j 0 ≠ b := fun h ↦ by
                                  have h1 : act[j]'hj = act[act.idxOf b]'hib_lt := by
                                    rw [← hact_getD _ hj, ← hact_getD _ hib_lt, h, hact_ib]
                                  exact hj_ib ((List.Nodup.getElem_inj_iff hnd).mp h1)
                                constructor
                                · rintro ⟨x, hx⟩
                                  have hxa : e.label x ≠ ⟨a, hak⟩ :=
                                    fun h ↦ hne_ja (hx.symm.trans (congrArg Fin.val h))
                                  exact ⟨x, by simpa [hxa] using hx⟩
                                · rintro ⟨x, hx⟩
                                  simp only [_root_.SimpleGraph.CwExpr.label_relabel] at hx
                                  split_ifs at hx with hxa
                                  · exact absurd hx.symm hne_jb
                                  · exact ⟨x, hx⟩
                          · simp only [hp_ia, Bool.false_eq_true, ↓reduceIte, hinv0.2.2.1 j hj]
                            have hno_a : ∀ x : e.Vertex, e.label x ≠ ⟨a, hak⟩ := by
                              intro x hxa
                              have : ∃ y : e.Vertex, (e.label y).1 = act.getD (act.idxOf a) 0 :=
                                ⟨x, (congrArg Fin.val hxa).trans hact_ia.symm⟩
                              exact hp_ia ((hinv0.2.2.1 _ hia_lt).mpr this)
                            exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [hno_a x] using hx⟩,
                              fun ⟨x, hx⟩ ↦ ⟨x, by simpa [hno_a x] using hx⟩⟩
                        · simpa [_root_.SimpleGraph.CwExpr.graph_relabel] using hinv0.2.2.2
                    | succ t' =>
                        have ht1 : t' + 1 < eStk.length := by rw [heStk]; simp at ht ⊢; omega
                        have hprev := hinv (t' + 1) ht1
                        rw [heStk, hbStk] at hprev
                        simp only [getD_cons_add1] at hprev ⊢
                        exact hprev
                  · have hb_step : rpnEdgeStep (inp.width, act) (b₀ :: restB) (3, (a, b)) =
                        b₀ :: restB := by
                      unfold rpnEdgeStep
                      by_cases hak : a < inp.width
                      · by_cases hbk : b < inp.width
                        · have hab : a = b := by tauto
                          simp [hbk, hab]
                        · simp [hak, hbk]
                      · simp [hak]
                    have he_step : evalCwOp inp.width (e :: restE) (3, (a, b)) = e :: restE :=
                      evalCwOp_three_cons_of_invalid hcond e restE
                    rw [hb_step, he_step]
                    rw [heStk, hbStk] at hlen hinv
                    exact ⟨hlen, hinv⟩
            · have heval_eq : evalCwOp inp.width eStk (tag, (a, b)) = eStk :=
                evalCwOp_of_ne h0 h1 h2 h3 eStk (a, b)
              have hb_eq : rpnEdgeStep (inp.width, act) bStk (tag, (a, b)) = bStk := by
                simp [rpnEdgeStep, h0, h1, h2, h3]
              rw [hb_eq, heval_eq]
              exact ⟨hlen, hinv⟩

private theorem rpnEdgeSummary_spec (inp : CwInput) :
    ((rpnEdgeSummary inp).2.all (!·) = true ↔ IsEmpty inp.toCwExpr.Vertex) ∧
      ((!(rpnEdgeSummary inp).1) = true ↔
        ∀ x y : inp.toCwExpr.Vertex, ¬ inp.toCwExpr.graph.Adj x y) := by
  obtain ⟨hlen, hinv⟩ := rpnEdgeStep_inv inp inp.ops fun _ h ↦ h
  set act := activeLabels inp
  set m := act.length
  set eStk := evalCwOps inp.width inp.ops []
  set bStk := inp.ops.foldl (rpnEdgeStep (inp.width, act)) []
  change ((bStk.headD (false, List.replicate m false)).2.all (!·) = true ↔
      IsEmpty (eStk.headD .empty).Vertex) ∧
    ((!(bStk.headD (false, List.replicate m false)).1) = true ↔
      ∀ x y : (eStk.headD .empty).Vertex, ¬ (eStk.headD .empty).graph.Adj x y)
  rcases he : eStk with _ | ⟨e₀, restE⟩
  · have hb : bStk = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, he]; rfl)
    rw [hb]
    simp only [List.headD_nil]
    exact ⟨⟨fun _ ↦ ⟨fun (x : Empty) ↦ x.elim⟩, fun _ ↦ by simp⟩,
      ⟨fun _ (x : Empty) ↦ x.elim, fun _ ↦ rfl⟩⟩
  · rcases hb : bStk with _ | ⟨b₀, restB⟩
    · exfalso; rw [he, hb] at hlen; cases hlen
    · have h0 := hinv 0 (by rw [he]; simp)
      rw [he, hb] at h0
      simp only [getD_cons_0, List.headD_cons] at h0 ⊢
      refine ⟨?_, ?_⟩
      · rw [List.all_eq_true]
        constructor
        · intro hall
          refine ⟨fun x ↦ ?_⟩
          have hx_in : (e₀.label x).1 ∈ act := h0.2.1 x
          have hj : act.idxOf (e₀.label x).1 < m := List.idxOf_lt_length_iff.mpr hx_in
          have hgetD_ia : act.getD (act.idxOf (e₀.label x).1) 0 = (e₀.label x).1 := by
            simp [List.getD_eq_getElem?_getD, show act.idxOf (e₀.label x).1 < act.length from hj]
          have htrue : b₀.2.getD (act.idxOf (e₀.label x).1) false = true :=
            (h0.2.2.1 _ hj).mpr ⟨x, hgetD_ia.symm⟩
          have hj_b : act.idxOf (e₀.label x).1 < b₀.2.length := h0.1 ▸ hj
          have hmem_true : true ∈ b₀.2 := by
            have hidx : b₀.2[act.idxOf (e₀.label x).1]'hj_b = true := by
              simpa [List.getD_eq_getElem?_getD, hj_b] using htrue
            exact hidx ▸ List.getElem_mem hj_b
          simpa using hall true hmem_true
        · intro hempty bit hbit
          obtain ⟨j, hj_b, rfl⟩ := List.getElem_of_mem hbit
          have hj : j < m := h0.1 ▸ hj_b
          by_contra htrue
          have hbit_t : b₀.2[j]'hj_b = true := by
            simpa [Bool.not_eq_true, Bool.not_eq_false] using htrue
          have hget : b₀.2.getD j false = true := by
            simpa [List.getD_eq_getElem?_getD, hj_b] using hbit_t
          obtain ⟨x, _⟩ := (h0.2.2.1 j hj).mp hget
          exact hempty.false x
      · by_cases hb1 : b₀.1 = true
        · rw [hb1]
          simp only [Bool.not_true, Bool.false_eq_true, false_iff]
          push Not
          exact h0.2.2.2.mp hb1
        · have hbf : b₀.1 = false := Bool.eq_false_iff.mpr hb1
          rw [hbf]
          simp only [Bool.not_false, true_iff]
          intro x y hxy
          exact hb1 (h0.2.2.2.mpr ⟨x, y, hxy⟩)

private theorem computableInPolyTime_rpnEdgeSummary :
    ComputableInPolyTime rpnEdgeSummary encCwInput (encPair encBool encBits) := by
  open ComputableInPolyTime in
  let encPar := encPair encNat (encList encNat)
  let encElem := encPair encBool encBits
  let encStk := encList encElem
  let encOp := encPair encNat (encPair encNat encNat)
  have hpar : ComputableInPolyTime (fun inp : CwInput ↦ (inp.width, activeLabels inp))
      encCwInput encPar :=
    (encCwInput_width_polyTime id').prod computableInPolyTime_activeLabels
  have hsetBitVal (val : Bool) : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool ↦ setBitAt q.1.1 q.1.2 val q.2)
      (encPair (encPair encUnary encUnary) encBits) encBits :=
    computableInPolyTime_setBitAt.comp (((fst _ _).prod (const val)).prod (snd _ _))
  have hzipOr : ComputableInPolyTime
      (fun q : List Bool × List Bool ↦ List.zipWith (· || ·) q.1 q.2)
      (encPair encBits encBits) encBits := by
    have hl1 := ComputableInDegree.bitsToList.computableInPolyTime.comp (fst encBits encBits)
    have hl2 := ComputableInDegree.bitsToList.computableInPolyTime.comp (snd encBits encBits)
    have hz := (zip encBool encBool).comp (hl1.prod hl2)
    have hm : ComputableInPolyTime
        (fun q : List Bool × List Bool ↦ (List.zip q.1 q.2).map fun p ↦ p.1 || p.2)
        (encPair encBits encBits) (encList encBool) :=
      mapWith (bool_or.comp (snd encBool (encPair encBool encBool))) (const true) hz
    have hzw : ∀ l₁ l₂ : List Bool,
        List.zipWith (· || ·) l₁ l₂ = (l₁.zip l₂).map fun p ↦ p.1 || p.2 := by
      intro l₁
      induction l₁ with
      | nil => intro _; rfl
      | cons _ _ ih => intro l₂; cases l₂ <;> simp [ih]
    exact (ComputableInDegree.listToBits.computableInPolyTime.comp hm).of_enc_eq fun ⟨l₁, l₂⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [hzw l₁ l₂]
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × List (Bool × List Bool)) × (ℕ × (ℕ × ℕ)) ↦
        rpnEdgeStep p.1.1 p.1.2 p.2)
      (encPair (encPair encPar encStk) encOp) encStk := by
    unfold rpnEdgeStep
    let encIn := encPair (encPair encPar encStk) encOp
    have hk : ComputableInPolyTime (fun p ↦ p.1.1.1) encIn encNat := ((fst _ _).fst').fst'
    have hact : ComputableInPolyTime (fun p ↦ p.1.1.2) encIn (encList encNat) :=
      ((fst _ _).fst').snd'
    have hm : ComputableInPolyTime (fun p ↦ p.1.1.2.length) encIn encUnary :=
      (length_list encNat).comp hact
    have hstk : ComputableInPolyTime (fun p ↦ p.1.2) encIn encStk := (fst _ _).snd'
    have htag : ComputableInPolyTime (fun p ↦ p.2.1) encIn encNat := (snd _ _).fst'
    have ha : ComputableInPolyTime (fun p ↦ p.2.2.1) encIn encNat := ((snd _ _).snd').fst'
    have hb : ComputableInPolyTime (fun p ↦ p.2.2.2) encIn encNat := ((snd _ _).snd').snd'
    have hia : ComputableInPolyTime (fun p ↦ p.1.1.2.idxOf p.2.2.1) encIn encUnary :=
      idxOfWithInput hact ha
    have hib : ComputableInPolyTime (fun p ↦ p.1.1.2.idxOf p.2.2.2) encIn encUnary :=
      idxOfWithInput hact hb
    have htop := (headD (encA := encElem) (encL :=
      encList encElem) (false, ([] : List Bool))).comp hstk
    have htail1 := (listTail encElem).comp hstk
    have htop1 :=
      (headD (encA := encElem) (encL := encList encElem) (false, ([] : List Bool))).comp htail1
    have htail2 := (listTail encElem).comp htail1
    have hne1 := bool_not.comp ((listIsEmpty' encElem).comp hstk)
    have hne2 := bool_not.comp ((listIsEmpty' encElem).comp htail1)
    have hzeros : ComputableInPolyTime (fun p ↦ List.replicate p.1.1.2.length false)
        encIn encBits :=
      ComputableInDegree.listToBits.computableInPolyTime.comp
        (replicate hm (ComputableInPolyTime.const false))
    have hb0 : ComputableInPolyTime
        (fun p : ((ℕ × List ℕ) × List (Bool × List Bool)) × (ℕ × (ℕ × ℕ)) ↦
          if p.2.2.1 < p.1.1.1 then
            (false, singleBitVec p.1.1.2.length (p.1.1.2.idxOf p.2.2.1)) :: p.1.2
          else (false, List.replicate p.1.1.2.length false) :: p.1.2) encIn encStk :=
      ((nat_lt ha hk).ite'
        ((cons encElem).comp
          (((ComputableInPolyTime.const false).prod
            (computableInPolyTime_singleBitVec.comp (hm.prod hia))).prod hstk))
        ((cons encElem).comp
          (((ComputableInPolyTime.const false).prod hzeros).prod hstk))).of_enc_eq
        fun p ↦ by
          by_cases h : p.2.2.1 < p.1.1.1 <;> simp [h, encStk]
    have hb1 : ComputableInPolyTime _ encIn encStk :=
      (bool_and.comp (hne1.prod hne2)).ite'
        ((cons encElem).comp
          (((bool_or.comp (htop1.fst'.prod htop.fst')).prod
            (hzipOr.comp (htop1.snd'.prod htop.snd'))).prod htail2))
        hstk
    have hcond23 := bool_and.comp
      ((bool_and.comp ((bool_and.comp (hne1.prod (nat_lt ha hk))).prod (nat_lt hb hk))).prod
        (bool_not.comp (nat_beq ha hb)))
    have hbit_ia := bitsGetDWithInput htop.snd' hia false
    have hbit_ib := bitsGetDWithInput htop.snd' hib false
    have hb2 : ComputableInPolyTime _ encIn encStk :=
      hcond23.ite'
        ((cons encElem).comp
          (((bool_or.comp (htop.fst'.prod (bool_and.comp (hbit_ia.prod hbit_ib)))).prod
            htop.snd').prod htail1))
        hstk
    have hrelP : ComputableInPolyTime _ encIn encBits :=
      hbit_ia.ite'
        ((hsetBitVal true).comp
          ((hm.prod hib).prod ((hsetBitVal false).comp ((hm.prod hia).prod htop.snd'))))
        htop.snd'
    have hb3 : ComputableInPolyTime _ encIn encStk :=
      hcond23.ite' ((cons encElem).comp ((htop.fst'.prod hrelP).prod htail1)) hstk
    exact (nat_beq htag (const 0)).ite' hb0
      ((nat_beq htag (const 1)).ite' hb1
        ((nat_beq htag (const 2)).ite' hb2
          ((nat_beq htag (const 3)).ite' hb3 hstk)))
  have hops_len : ComputableInPolyTime (fun inp : CwInput ↦ inp.ops.length)
      encCwInput encUnary :=
    (length_list encOp).comp (encCwInput_ops_polyTime id')
  have hhm : ComputableInPolyTime (fun inp : CwInput ↦ (activeLabels inp).length)
      encCwInput encUnary :=
    (length_list encNat).comp computableInPolyTime_activeLabels
  have hbnd_fn : ComputableInPolyTime
      (fun inp : CwInput ↦ (inp.ops.length + 1) * (4 * (activeLabels inp).length + 16))
      encCwInput encUnary :=
    unary_mul' (unary_add' hops_len (ComputableInPolyTime.const 1))
      (unary_add' (unary_mul' (ComputableInPolyTime.const 4) hhm) (ComputableInPolyTime.const 16))
  have hbound : PolyBounded (fun inp : CwInput ↦ (encCwInput inp).length)
      (fun inp : CwInput ↦ (inp.ops.length + 1) * (4 * (activeLabels inp).length + 16)) :=
    hbnd_fn.polyBounded
  have hfold : ComputableInPolyTime
      (fun inp : CwInput ↦ inp.ops.foldl (rpnEdgeStep (inp.width, activeLabels inp)) [])
      encCwInput encStk := by
    refine foldlWith hpar (encCwInput_ops_polyTime id') (const []) hstep hbound fun inp i _ ↦ ?_
    obtain ⟨hlen, hinv⟩ := rpnEdgeStep_inv inp (inp.ops.take i) fun _ h ↦ List.mem_of_mem_take h
    let bStk := (inp.ops.take i).foldl (rpnEdgeStep (inp.width, activeLabels inp)) []
    have hstk_len : bStk.length ≤ inp.ops.length := by
      have hstep_len : ∀ (l : List (ℕ × (ℕ × ℕ))) (s : List (_root_.SimpleGraph.CwExpr inp.width)),
          (l.foldl (evalCwOp inp.width) s).length ≤ s.length + l.length := by
        intro l
        induction l with
        | nil => intro s; simp
        | cons op tl ih =>
            intro s
            refine (ih _).trans ?_
            have : (evalCwOp inp.width s op).length ≤ s.length + 1 :=
              length_evalCwOp_le inp.width s op
            simp only [List.length_cons]
            omega
      exact (hlen.trans_le (hstep_len (inp.ops.take i) [])).trans (by simp)
    have helem : ∀ e ∈ bStk, (frame (encElem e)).length ≤
        4 * (activeLabels inp).length + 16 := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
      have ht_e : t < (evalCwOps inp.width (inp.ops.take i) []).length := hlen ▸ ht
      have hgetd : bStk.getD t (false, []) = bStk[t] := by
        simp [List.getD_eq_getElem?_getD, ht]
      have hm_eq : bStk[t].2.length = (activeLabels inp).length := hgetd ▸ (hinv t ht_e).1
      have hbl : (encBool bStk[t].1).length = 1 := by cases bStk[t].1 <;> rfl
      simp only [length_frame, encElem, length_encPair, hbl, encBits_apply, hm_eq]
      omega
    have hsum : ∀ (s : List (Bool × List Bool)),
        (∀ e ∈ s, (frame (encElem e)).length ≤ 4 * (activeLabels inp).length + 16) →
        (encStk s).length ≤ s.length * (4 * (activeLabels inp).length + 16) := by
      intro s hs
      induction s with
      | nil => simp [encStk]
      | cons hd tl ih =>
          have hhd := hs hd List.mem_cons_self
          have htl := ih fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
          dsimp only [encStk] at htl
          simp only [encStk, encList_cons, List.length_append, List.length_cons]
          have hmul : (tl.length + 1) * (4 * (activeLabels inp).length + 16) =
              tl.length * (4 * (activeLabels inp).length + 16) +
                (4 * (activeLabels inp).length + 16) := by ring
          rw [hmul]
          omega
    exact (hsum bStk helem).trans (Nat.mul_le_mul_right _ (by omega))
  unfold rpnEdgeSummary
  have hdef : ComputableInPolyTime
      (fun inp : CwInput ↦ (false, List.replicate (activeLabels inp).length false))
      encCwInput encElem :=
    (ComputableInPolyTime.const false).prod
      (ComputableInDegree.listToBits.computableInPolyTime.comp
        (replicate hhm (ComputableInPolyTime.const false)))
  exact listHeadDWithInput hfold hdef

/-- Degenerate target case (`signatureNumber H = 0`): `HomGivenCw H` is decidable in polynomial
time, hence in `DecidableInBaseExpTime` for base `signatureNumber H = 0`. -/
theorem decidableInBaseExpTime_of_signatureNumber_eq_zero {W : Type} [Finite W]
    {H : _root_.SimpleGraph W} (h0 : signatureNumber H = 0) :
    DecidableInBaseExpTime (HomGivenCw H) encCwInput CwInput.width (signatureNumber H) := by
  open ComputableInPolyTime in
  have hbot : H = ⊥ := eq_bot_of_signatureNumber_eq_zero h0
  by_cases hW : Nonempty W
  · obtain ⟨w₀⟩ := hW
    let dec : CwInput → Bool := fun inp ↦ !(rpnEdgeSummary inp).1
    have hpoly : ComputableInPolyTime dec encCwInput encBool :=
      bool_not.comp computableInPolyTime_rpnEdgeSummary.fst'
    refine DecidableInBaseExpTime.of_computableInPolyTime hpoly (fun inp ↦ ?_) _ _
    rw [mem_homGivenCw_iff]
    dsimp only [dec]
    rw [(rpnEdgeSummary_spec inp).2, hbot]
    exact ⟨fun ⟨f⟩ x y hxy ↦ f.map_adj hxy, fun hno ↦ ⟨⟨fun _ ↦ w₀, fun hxy ↦ hno _ _ hxy⟩⟩⟩
  · have : IsEmpty W := not_nonempty_iff.mp hW
    let dec : CwInput → Bool := fun inp ↦ (rpnEdgeSummary inp).2.all (!·)
    have hpoly : ComputableInPolyTime dec encCwInput encBool := by
      have hlst := ComputableInDegree.bitsToList.computableInPolyTime.comp
        computableInPolyTime_rpnEdgeSummary.snd'
      exact allWith (bool_not.comp (snd encBool encBool)) (ComputableInPolyTime.const true) hlst
    refine DecidableInBaseExpTime.of_computableInPolyTime hpoly (fun inp ↦ ?_) _ _
    rw [mem_homGivenCw_iff]
    dsimp only [dec]
    rw [(rpnEdgeSummary_spec inp).1]
    exact ⟨fun ⟨f⟩ ↦ ⟨fun x ↦ isEmptyElim (f x)⟩,
      fun hempty ↦ ⟨⟨fun x ↦ hempty.elim x, fun {x _} _ ↦ hempty.elim x⟩⟩⟩

end Papers.arxiv_2210_06845
