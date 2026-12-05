module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.ComplexityClasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Tuple Decoding, PDDL Projections, and Constant Checking

This module provides foundational polynomial-time utilities for the PDDL upper bound (Theorem 3 of
Borgwardt et al., `arXiv:2203.09361`):
1. `splitFrames`: decoding framed lists of bitstrings.
2. `decodeTuple`: base-`|D|` enumeration of `k`-tuples from a finite list `D`.
3. Polynomial-time field projections for PDDL/Datalog structures and environment lookup.
4. `evalTermBits` / `evalAtomBits`: bit-level term and atom evaluation.
5. `foConstsIn`: linear-step constant checker for `FOFormula.consts ⊆ O`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Framed-List Splitter -/

/-- One step of splitting a concatenated framed bitstring into its constituent frames. -/
@[expose]
def splitFramesStep (st : List Bool × List (List Bool)) : List Bool × List (List Bool) :=
  if st.1.isEmpty then st
  else (dropFrame st.1, unframe st.1 :: st.2)

/-- Split a bitstring of concatenated frames into its list of unframed bitstrings. -/
@[expose]
def splitFrames (bs : List Bool) : List (List Bool) :=
  (splitFramesStep^[bs.length] (bs, [])).2.reverse

theorem unframe_dropFrame_len (v : List Bool) :
    2 * (unframe v).length + (dropFrame v).length ≤ v.length := by
  match v with
  | [] => simp [unframe, dropFrame]
  | [true] => simp [unframe, dropFrame]
  | false :: rest => simp [unframe, dropFrame]
  | true :: b :: rest =>
    have ih := unframe_dropFrame_len rest
    simp only [unframe, dropFrame, List.length_cons]
    omega

theorem encList_bits_length (l : List (List Bool)) :
    (encList encBits l).length = 2 * (l.map List.length).sum + l.length := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame, encBits_apply, ih,
      List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem splitFramesStep_iter_nil (n : ℕ) (acc : List (List Bool)) :
    splitFramesStep^[n] ([], acc) = ([], acc) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [splitFramesStep, List.isEmpty_nil, ↓reduceIte]
    exact ih

private theorem splitFramesStep_encList_acc (xs : List (List Bool)) (acc : List (List Bool))
    (n : ℕ) (hn : xs.length ≤ n) :
    splitFramesStep^[n] (encList encBits xs, acc) = ([], xs.reverse ++ acc) := by
  induction xs generalizing acc n with
  | nil =>
    simpa [encList_nil] using splitFramesStep_iter_nil n acc
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      have hne : (frame x ++ encList encBits xs).isEmpty = false := by
        cases h : frame x with
        | nil =>
          have := length_frame x
          rw [h] at this
          simp at this
        | cons _ _ => rfl
      simp only [splitFramesStep, encList_cons, encBits_apply, hne, Bool.false_eq_true, ↓reduceIte,
        dropFrame_frame_append, unframe_frame_append]
      rw [ih (x :: acc) n (by simpa using hn)]
      simp

theorem splitFrames_encList (xs : List (List Bool)) :
    splitFrames (encList encBits xs) = xs := by
  unfold splitFrames
  have hlen : xs.length ≤ (encList encBits xs).length := by
    rw [encList_bits_length]
    omega
  rw [splitFramesStep_encList_acc xs [] _ hlen]
  simp

theorem computableInPolyTime_splitFrames :
    ComputableInPolyTime splitFrames encBits (encList encBits) := by
  let eSt := encPair encBits (encList encBits)
  have hstep : ComputableInPolyTime splitFramesStep eSt eSt := by
    unfold splitFramesStep
    have h1 := ComputableInPolyTime.fst encBits (encList encBits)
    have h2 := ComputableInPolyTime.snd encBits (encList encBits)
    have hemp : ComputableInPolyTime (fun st : List Bool × List (List Bool) => st.1.isEmpty)
        eSt encBool :=
      (ComputableInPolyTime.beq h1 (ComputableInPolyTime.const ([] : List Bool))).of_enc_eq
        fun st => congrArg encBool (by cases st.1 <;> rfl)
    have hnext : ComputableInPolyTime
        (fun st : List Bool × List (List Bool) => (dropFrame st.1, unframe st.1 :: st.2))
        eSt eSt :=
      (ComputableInPolyTime.dropFrame.comp h1).prod
        ((ComputableInPolyTime.cons encBits).comp ((ComputableInPolyTime.unframe.comp h1).prod h2))
    exact ComputableInPolyTime.ite hemp ComputableInPolyTime.id' hnext
  have hiter := ComputableInPolyTime.iterate_spec
    (encIn := encBits) (encState := eSt)
    (count := fun bs => bs.length) (init := fun bs => (bs, [])) (step := splitFramesStep)
    ComputableInPolyTime.length_bits
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
    hstep
    (invariant := fun bs i st =>
      2 * (st.2.map List.length).sum + st.1.length ≤ bs.length ∧ st.2.length ≤ i)
    (fun bs => by simp)
    (fun bs i st _ ⟨hsum, hlen⟩ => by
      unfold splitFramesStep
      split_ifs with h
      · exact ⟨hsum, by omega⟩
      · have hud := unframe_dropFrame_len st.1
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        exact ⟨by omega, by omega⟩)
    (size := fun bs => 4 * bs.length + 2)
    (by
      refine ⟨fun N => 4 * N + 2, by fun_prop, fun bs => ?_⟩
      simp only [encBits_apply]
      omega)
    (fun bs i st hi ⟨hsum, hlen⟩ => by
      simp only [eSt, length_encPair, encBits_apply, encList_bits_length]
      omega)
  exact (ComputableInPolyTime.listReverse encBits).comp
    ((ComputableInPolyTime.snd encBits (encList encBits)).comp hiter.1)

/-! ### Generic Base-`|D|` Tuple Decoder -/

/-- Decode the `idx`-th `k`-tuple over `D` in base `D.length` (with fallback `d₀`). -/
@[expose]
def decodeTuple {α : Type*} (d₀ : α) (D : List α) : ℕ → ℕ → List α
  | 0, _ => []
  | k + 1, idx => D.getD (idx % D.length) d₀ :: decodeTuple d₀ D k (idx / D.length)

theorem decodeTuple_length {α : Type*} (d₀ : α) (D : List α) (k idx : ℕ) :
    (decodeTuple d₀ D k idx).length = k := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih => simp [decodeTuple, ih]

theorem decodeTuple_mem {α : Type*} (d₀ : α) {D : List α} (hD : D ≠ []) (k idx : ℕ)
    {x : α} (hx : x ∈ decodeTuple d₀ D k idx) : x ∈ D := by
  induction k generalizing idx with
  | zero => simp [decodeTuple] at hx
  | succ k ih =>
    simp only [decodeTuple, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hpos : 0 < D.length := List.length_pos_of_ne_nil hD
      have hlt : idx % D.length < D.length := Nat.mod_lt idx hpos
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    · exact ih (idx / D.length) hx

theorem exists_decodeTuple_eq {α : Type*} (d₀ : α) (D : List α) {k : ℕ} {xs : List α}
    (hlen : xs.length = k) (hmem : ∀ x ∈ xs, x ∈ D) :
    ∃ idx < D.length ^ k, decodeTuple d₀ D k idx = xs := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨0, by simp, rfl⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons x tl =>
      have hxD : x ∈ D := hmem x List.mem_cons_self
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxD
      obtain ⟨idx', hidx', htl⟩ :=
        ih (by simpa using hlen) (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      have hpos : 0 < D.length := by omega
      refine ⟨i + D.length * idx', ?_, ?_⟩
      · have hpow : D.length ^ (k + 1) = D.length * D.length ^ k := by
          rw [pow_succ, Nat.mul_comm]
        rw [hpow]
        have : D.length * idx' + D.length ≤ D.length * D.length ^ k := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left D.length hidx'
        omega
      · simp only [decodeTuple]
        have hmod : (i + D.length * idx') % D.length = i := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
        have hdiv : (i + D.length * idx') / D.length = idx' := by
          rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi, Nat.zero_add]
        rw [hmod, hdiv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some, htl]

private def decodeTupleStep {α : Type*} (d₀ : α) (D : List α) (st : ℕ × List α) : ℕ × List α :=
  (st.1 / D.length, D.getD (st.1 % D.length) d₀ :: st.2)

private theorem decodeTupleStep_iter {α : Type*} (d₀ : α) (D : List α) (k idx : ℕ)
    (acc : List α) :
    ((decodeTupleStep d₀ D)^[k] (idx, acc)).2 = (decodeTuple d₀ D k idx).reverse ++ acc := by
  induction k generalizing idx acc with
  | zero => simp [decodeTuple]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [decodeTupleStep, decodeTuple, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (idx / D.length) (D.getD (idx % D.length) d₀ :: acc)

theorem computableInPolyTime_decodeTuple {α : Type} {encA : α ↪ List Bool} (d₀ : α) :
    ComputableInPolyTime
      (fun p : (List α × ℕ) × ℕ => decodeTuple d₀ p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encA) encUnary) encUnary) (encList encA) := by
  let eIn := encPair (encPair (encList encA) encUnary) encUnary
  let eSt := encPair encUnary (encList encA)
  have hpar : ComputableInPolyTime (fun p : (List α × ℕ) × ℕ => p.1.1) eIn (encList encA) :=
    (ComputableInPolyTime.fst (encList encA) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encA) encUnary) encUnary)
  have hcount : ComputableInPolyTime (fun p : (List α × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd (encList encA) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encA) encUnary) encUnary)
  have hidx : ComputableInPolyTime (fun p : (List α × ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd (encPair (encList encA) encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : List α × (ℕ × List α) => decodeTupleStep d₀ q.1 q.2)
      (encPair (encList encA) eSt) eSt := by
    unfold decodeTupleStep
    have hD := ComputableInPolyTime.fst (encList encA) eSt
    have hst := ComputableInPolyTime.snd (encList encA) eSt
    have hq := (ComputableInPolyTime.fst encUnary (encList encA)).comp hst
    have hacc := (ComputableInPolyTime.snd encUnary (encList encA)).comp hst
    have hlen : ComputableInPolyTime (fun q : List α × (ℕ × List α) => q.1.length)
        (encPair (encList encA) eSt) encUnary :=
      (ComputableInPolyTime.length_list encA).comp hD
    have hdiv := ComputableInPolyTime.unary_div' hq hlen
    have hmod := ComputableInPolyTime.unary_mod' hq hlen
    have helem := ComputableInPolyTime.listGetDWithInput hD hmod d₀
    exact hdiv.prod ((ComputableInPolyTime.cons encA).comp (helem.prod hacc))
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := eIn) (encPar := encList encA) (encState := eSt)
    (par := fun p => p.1.1) (count := fun p => p.1.2)
    (init := fun p => (p.2, [])) (step := decodeTupleStep d₀)
    hpar hcount (hidx.prod (ComputableInPolyTime.const [])) hstep
    (invariant := fun p i st =>
      st.1 ≤ p.2 ∧ st.2.length ≤ i ∧
      ∀ a ∈ st.2, (encA a).length ≤ (encList encA p.1.1).length + (encA d₀).length)
    (fun p => ⟨le_rfl, le_rfl, by simp⟩)
    (fun p i st _ ⟨hqle, hlen, helem⟩ => by
      refine ⟨Nat.le_trans (Nat.div_le_self _ _) hqle, by simp [decodeTupleStep]; omega, ?_⟩
      intro a ha
      simp only [decodeTupleStep, List.mem_cons] at ha
      rcases ha with rfl | ha
      · by_cases hlt : st.1 % p.1.1.length < p.1.1.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have hmem := List.getElem_mem hlt
          have hle := SizedListEncoding.length_elem_le (encA := encA)
            (encL := encList encA) p.1.1 _ hmem
          omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          omega
      · exact helem a ha)
    (size := fun p =>
      2 * p.2 + 1 + p.1.2 * (2 * ((encList encA p.1.1).length + (encA d₀).length) + 1))
    (by
      let C := 2 * (encA d₀).length + 5
      refine ⟨fun N => C * N ^ 2 + 2, by fun_prop, fun p => ?_⟩
      have hlenIn : (eIn p).length =
          2 * (2 * (encList encA p.1.1).length + 1 + p.1.2) + 1 + p.2 := by
        simp [eIn, encUnary_apply]
      set N := (eIn p).length
      have h1 : p.2 ≤ N := by omega
      have h2 : p.1.2 ≤ N := by omega
      have h3 : (encList encA p.1.1).length ≤ N := by omega
      have h4 : p.1.2 * (2 * ((encList encA p.1.1).length + (encA d₀).length) + 1) ≤
          N * (2 * N + 2 * (encA d₀).length + 1) :=
        Nat.mul_le_mul h2 (by omega)
      have h5 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
      have h6 : N * (2 * N + 2 * (encA d₀).length + 1) ≤
          (2 + 2 * (encA d₀).length + 1) * N ^ 2 := by
        calc N * (2 * N + 2 * (encA d₀).length + 1)
            = 2 * (N * N) + (2 * (encA d₀).length + 1) * N := by ring
          _ ≤ 2 * N ^ 2 + (2 * (encA d₀).length + 1) * N ^ 2 := by
              have : N * N = N ^ 2 := (sq N).symm
              rw [this]
              gcongr
          _ = (2 + 2 * (encA d₀).length + 1) * N ^ 2 := by ring
      have h7 : 2 * p.2 + 1 ≤ 2 * N ^ 2 + 1 := by omega
      have h8 : C = 2 * (encA d₀).length + 5 := rfl
      nlinarith)
    (fun p i st hi ⟨hqle, hlen, helem⟩ => by
      simp only [eSt, length_encPair, encUnary_apply, List.length_replicate]
      have hlistLen : ∀ l : List α,
          (∀ a ∈ l, (encA a).length ≤ (encList encA p.1.1).length + (encA d₀).length) →
          (encList encA l).length ≤
            l.length * (2 * ((encList encA p.1.1).length + (encA d₀).length) + 1) := by
        intro l hl
        induction l with
        | nil => simp [encList_nil]
        | cons x xs ih =>
          simp only [encList_cons, List.length_append, length_frame, List.length_cons]
          have hx := hl x List.mem_cons_self
          have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          have hmul : (xs.length + 1) *
              (2 * ((encList encA p.1.1).length + (encA d₀).length) + 1) =
              xs.length * (2 * ((encList encA p.1.1).length + (encA d₀).length) + 1) +
              (2 * ((encList encA p.1.1).length + (encA d₀).length) + 1) := by ring
          omega
      have hl := hlistLen st.2 helem
      have hmul := Nat.mul_le_mul_right (2 * ((encList encA p.1.1).length + (encA d₀).length) + 1)
        (le_trans hlen hi)
      omega)
  have hrev := (ComputableInPolyTime.listReverse encA).comp
    ((ComputableInPolyTime.snd encUnary (encList encA)).comp hiter.1)
  exact hrev.of_enc_eq fun p => by
    congr 1
    simp only [Function.comp_apply, decodeTupleStep_iter, List.append_nil, List.reverse_reverse]

/-- Membership test `list.contains val` is polynomial-time whenever `list` and `val` are. -/
theorem poly_list_contains {α γ : Type} [BEq α] [LawfulBEq α]
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).contains (val x)) encIn encBool :=
  (ComputableInPolyTime.anyWithInput (test := fun x y => y == val x) hlist
    (ComputableInPolyTime.beq (ComputableInPolyTime.snd encIn encA)
      (hval.comp (ComputableInPolyTime.fst encIn encA)))).of_enc_eq fun x => by
    congr 1
    rw [Bool.eq_iff_iff]
    simp

/-! ### Polynomial-Time Struct Projections -/

private theorem poly_atom_unpack :
    ComputableInPolyTime (fun a : Atom => (a.pred, a.args))
      encAtom (encPair encPredSym (encList encTerm)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_atom_pred : ComputableInPolyTime Atom.pred encAtom encPredSym :=
  (ComputableInPolyTime.fst encPredSym (encList encTerm)).comp poly_atom_unpack

theorem poly_atom_args : ComputableInPolyTime Atom.args encAtom (encList encTerm) :=
  (ComputableInPolyTime.snd encPredSym (encList encTerm)).comp poly_atom_unpack

private theorem poly_groundAtom_unpack :
    ComputableInPolyTime (fun a : GroundAtom => (a.pred, a.args))
      encGroundAtom (encPair encPredSym (encList encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_groundAtom_pred : ComputableInPolyTime GroundAtom.pred encGroundAtom encPredSym :=
  (ComputableInPolyTime.fst encPredSym (encList encNat)).comp poly_groundAtom_unpack

theorem poly_groundAtom_args :
    ComputableInPolyTime GroundAtom.args encGroundAtom (encList encNat) :=
  (ComputableInPolyTime.snd encPredSym (encList encNat)).comp poly_groundAtom_unpack

theorem poly_groundAtom_mk :
    ComputableInPolyTime (fun p : PredSym × List ℕ => GroundAtom.mk p.1 p.2)
      (encPair encPredSym (encList encNat)) encGroundAtom :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_literal_unpack :
    ComputableInPolyTime (fun l : Literal => (l.pos, l.atom))
      encLiteral (encPair encBool encAtom) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_literal_pos : ComputableInPolyTime Literal.pos encLiteral encBool :=
  ((ComputableInPolyTime.fst encBool encAtom).comp poly_literal_unpack).of_enc_eq fun _ => rfl

theorem poly_literal_atom : ComputableInPolyTime Literal.atom encLiteral encAtom :=
  ((ComputableInPolyTime.snd encBool encAtom).comp poly_literal_unpack).of_enc_eq fun _ => rfl

private theorem poly_rule_unpack :
    ComputableInPolyTime (fun r : DatalogRule => (r.head, r.body))
      encDatalogRule (encPair encAtom (encList encLiteral)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_rule_head : ComputableInPolyTime DatalogRule.head encDatalogRule encAtom :=
  ((ComputableInPolyTime.fst encAtom (encList encLiteral)).comp
    poly_rule_unpack).of_enc_eq fun _ => rfl

theorem poly_rule_body :
    ComputableInPolyTime DatalogRule.body encDatalogRule (encList encLiteral) :=
  ((ComputableInPolyTime.snd encAtom (encList encLiteral)).comp
    poly_rule_unpack).of_enc_eq fun _ => rfl

private theorem poly_eff_unpack :
    ComputableInPolyTime
      (fun e : PDDLEffect => (e.vars, (e.cond, (e.add, e.del))))
      encPDDLEffect
      (encPair (encList encNat)
        (encPair encFOFormula (encPair (encList encAtom) (encList encAtom)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_eff_vars : ComputableInPolyTime PDDLEffect.vars encPDDLEffect (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp poly_eff_unpack).of_enc_eq fun _ => rfl

theorem poly_eff_cond : ComputableInPolyTime PDDLEffect.cond encPDDLEffect encFOFormula :=
  (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    poly_eff_unpack).of_enc_eq fun _ => rfl

theorem poly_eff_add : ComputableInPolyTime PDDLEffect.add encPDDLEffect (encList encAtom) :=
  (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp poly_eff_unpack).of_enc_eq fun _ => rfl

theorem poly_eff_del : ComputableInPolyTime PDDLEffect.del encPDDLEffect (encList encAtom) :=
  (((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp poly_eff_unpack).of_enc_eq fun _ => rfl

private theorem poly_action_unpack :
    ComputableInPolyTime
      (fun a : PDDLAction => (a.params, (a.pre, a.effs)))
      encPDDLAction (encPair (encList encNat) (encPair encFOFormula (encList encPDDLEffect))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_action_params :
    ComputableInPolyTime PDDLAction.params encPDDLAction (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp poly_action_unpack).of_enc_eq fun _ => rfl

theorem poly_action_pre : ComputableInPolyTime PDDLAction.pre encPDDLAction encFOFormula :=
  (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    poly_action_unpack).of_enc_eq fun _ => rfl

theorem poly_action_effs :
    ComputableInPolyTime PDDLAction.effs encPDDLAction (encList encPDDLEffect) :=
  (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    poly_action_unpack).of_enc_eq fun _ => rfl

private theorem poly_dom_unpack :
    ComputableInPolyTime
      (fun d : PDDLDomain =>
        (d.basePreds, (d.derPreds, (d.actions, (d.rules, (d.numStrata, d.strataTable))))))
      encPDDLDomain
      (encPair (encList encPredSym)
        (encPair (encList encPredSym)
          (encPair (encList encPDDLAction)
            (encPair encDatalogProgram
              (encPair encNat (encList (encPair encPredSym encNat))))))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_dom_basePreds :
    ComputableInPolyTime PDDLDomain.basePreds encPDDLDomain (encList encPredSym) :=
  ((ComputableInPolyTime.fst _ _).comp poly_dom_unpack).of_enc_eq fun _ => rfl

theorem poly_dom_derPreds :
    ComputableInPolyTime PDDLDomain.derPreds encPDDLDomain (encList encPredSym) :=
  (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    poly_dom_unpack).of_enc_eq fun _ => rfl

theorem poly_dom_actions :
    ComputableInPolyTime PDDLDomain.actions encPDDLDomain (encList encPDDLAction) :=
  (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp poly_dom_unpack).of_enc_eq fun _ => rfl

theorem poly_dom_rules :
    ComputableInPolyTime PDDLDomain.rules encPDDLDomain encDatalogProgram :=
  (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp
    poly_dom_unpack).of_enc_eq fun _ => rfl

theorem poly_dom_numStrata :
    ComputableInPolyTime PDDLDomain.numStrata encPDDLDomain encNat :=
  (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))))).comp poly_dom_unpack).of_enc_eq fun _ => rfl

theorem poly_dom_strataTable :
    ComputableInPolyTime PDDLDomain.strataTable encPDDLDomain
      (encList (encPair encPredSym encNat)) :=
  (((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))))).comp poly_dom_unpack).of_enc_eq fun _ => rfl

private theorem poly_task_unpack :
    ComputableInPolyTime
      (fun t : PDDLTask => (t.domain, (t.objs, (t.init, t.goal))))
      encPDDLTask
      (encPair encPDDLDomain (encPair (encList encNat) (encPair encState encFOFormula))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_task_domain : ComputableInPolyTime PDDLTask.domain encPDDLTask encPDDLDomain :=
  (ComputableInPolyTime.fst _ _).comp poly_task_unpack

theorem poly_task_objs : ComputableInPolyTime PDDLTask.objs encPDDLTask (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp poly_task_unpack

theorem poly_task_init : ComputableInPolyTime PDDLTask.init encPDDLTask encState :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp poly_task_unpack

theorem poly_task_goal : ComputableInPolyTime PDDLTask.goal encPDDLTask encFOFormula :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp poly_task_unpack

/-- Term tag (`true` for constant, `false` for variable). -/
@[expose]
def termIsConst : Term → Bool
  | .var _ => false
  | .const _ => true

/-- Term payload (variable or constant index). -/
@[expose]
def termPayload : Term → ℕ
  | .var v => v
  | .const c => c

theorem poly_termIsConst : ComputableInPolyTime termIsConst encTerm encBool := by
  have h := ComputableInPolyTime.bitsGetDWithInput
    (ComputableInPolyTime.of_eq (f := fun t : Term => encTerm t) (encIn := encTerm)
      (encOut := encBits) fun _ => rfl)
    (ComputableInPolyTime.const 0) false
  exact h.of_enc_eq fun t => by cases t <;> rfl

theorem poly_termPayload : ComputableInPolyTime termPayload encTerm encNat := by
  have h := ComputableInPolyTime.bitsDropWithInput
    (ComputableInPolyTime.of_eq (f := fun t : Term => encTerm t) (encIn := encTerm)
      (encOut := encBits) fun _ => rfl)
    (ComputableInPolyTime.const 1)
  exact h.of_enc_eq fun t => by cases t <;> rfl

/-- Environment lookup returning `0` for unbound variables. -/
@[expose]
def envLookup (env : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((env.find? fun p => p.1 == v).map Prod.snd).getD 0

theorem envLookup_nil (v : ℕ) : envLookup [] v = 0 := rfl

theorem envLookup_cons (v o : ℕ) (env : List (ℕ × ℕ)) (x : ℕ) :
    envLookup ((v, o) :: env) x = Function.update (envLookup env) v o x := by
  unfold envLookup
  simp only [List.find?_cons, Function.update_apply]
  by_cases h : x = v
  · subst h; simp
  · have hne : (v == x) = false := beq_false_of_ne (Ne.symm h)
    simp [hne, h]

theorem envLookup_zip_eq_assignParams (vs os : List ℕ) (x : ℕ) :
    envLookup (vs.zip os) x = assignParams vs os (fun _ => 0) x := by
  induction vs generalizing os with
  | nil => simp [assignParams_eq1, envLookup_nil]
  | cons v vs ih =>
    cases os with
    | nil => simp [assignParams_eq2, envLookup_nil]
    | cons o os =>
      simp only [List.zip_cons_cons, envLookup_cons, assignParams_eq3, Function.update_apply]
      split_ifs
      · rfl
      · exact ih os

theorem poly_envLookup :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => envLookup p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold envLookup
  let eIn := encPair (encList (encPair encNat encNat)) encNat
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.find? fun kv => kv.1 == p.2)
      eIn (encOption (encPair encNat encNat)) :=
    ComputableInPolyTime.findWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hmap : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (p.1.find? fun kv => kv.1 == p.2).map Prod.snd)
      eIn (encOption encNat) :=
    ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.optionGetDWithInput hmap (ComputableInPolyTime.const 0)

private def evalTermEnv (q : List (ℕ × ℕ) × Term) : ℕ :=
  q.2.eval (envLookup q.1)

private theorem poly_evalTermEnv :
    ComputableInPolyTime evalTermEnv
      (encPair (encList (encPair encNat encNat)) encTerm) encNat := by
  let eEnv := encList (encPair encNat encNat)
  have h1 := ComputableInPolyTime.fst eEnv encTerm
  have h2 := ComputableInPolyTime.snd eEnv encTerm
  have hpay := poly_termPayload.comp h2
  have hite := ComputableInPolyTime.ite (poly_termIsConst.comp h2)
    hpay (poly_envLookup.comp (h1.prod hpay))
  exact hite.of_enc_eq fun q => by
    congr 1
    rcases q with ⟨env, t⟩
    cases t <;> rfl

theorem poly_atom_ground_env :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × Atom => p.2.ground (envLookup p.1))
      (encPair (encList (encPair encNat encNat)) encAtom) encGroundAtom := by
  let eEnv := encList (encPair encNat encNat)
  let eIn := encPair eEnv encAtom
  have hpred : ComputableInPolyTime (fun p : List (ℕ × ℕ) × Atom => p.2.pred) eIn encPredSym :=
    poly_atom_pred.comp (ComputableInPolyTime.snd eEnv encAtom)
  have hargsList : ComputableInPolyTime (fun p : List (ℕ × ℕ) × Atom => p.2.args)
      eIn (encList encTerm) :=
    poly_atom_args.comp (ComputableInPolyTime.snd eEnv encAtom)
  have hargs : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × Atom => p.2.args.map fun t => evalTermEnv (p.1, t))
      eIn (encList encNat) :=
    ComputableInPolyTime.mapWith (f := evalTermEnv) poly_evalTermEnv
      (ComputableInPolyTime.fst eEnv encAtom) hargsList
  exact (poly_groundAtom_mk.comp (hpred.prod hargs)).of_enc_eq fun _ => rfl

/-! ### Bit-Level Term & Atom Evaluation -/

/-- Bit-level variable environment: pairs `(encNat v, encNat o)`. -/
abbrev FOEnvBits := List (List Bool × List Bool)

/-- Evaluate an encoded term `encTerm t` under a bit-level environment `env`. -/
@[expose]
def evalTermBits (env : FOEnvBits) (tb : List Bool) : List Bool :=
  if tb.getD 0 false then tb.drop 1
  else ((env.find? fun p => p.1 == tb.drop 1).map Prod.snd).getD (encNat 0)

/-- Evaluate an encoded atom `encAtom a` to `encGroundAtom (a.ground θ)` under `env`. -/
@[expose]
def evalAtomBits (env : FOEnvBits) (ab : List Bool) : List Bool :=
  frame (unframe ab) ++
    encList encBits ((splitFrames (dropFrame ab)).map (evalTermBits env))

/-- Encode an integer environment as a bit-level environment. -/
@[expose]
def encodeEnvBits (env : List (ℕ × ℕ)) : FOEnvBits :=
  env.map fun p => (encNat p.1, encNat p.2)

theorem evalTermBits_eq (env : List (ℕ × ℕ)) (t : Term) :
    evalTermBits (encodeEnvBits env) (encTerm t) = encNat (t.eval (envLookup env)) := by
  cases t with
  | const c =>
    have htc : encTerm (.const c) = true :: encNat c := rfl
    rw [htc]
    rfl
  | var v =>
    have htv : encTerm (.var v) = false :: encNat v := rfl
    rw [htv]
    simp only [evalTermBits, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, Term.eval_eq1, envLookup]
    induction env with
    | nil => rfl
    | cons p ps ih =>
      simp only [encodeEnvBits, List.map_cons, List.find?_cons]
      by_cases hv : p.1 = v
      · subst hv
        simp
      · have hne1 : (encNat p.1 == encNat v) = false :=
          beq_false_of_ne (fun h => hv (encNat.injective h))
        have hne2 : (p.1 == v) = false := beq_false_of_ne hv
        simp only [hne1, hne2]
        exact ih

theorem evalAtomBits_eq (env : List (ℕ × ℕ)) (a : Atom) :
    evalAtomBits (encodeEnvBits env) (encAtom a) = encGroundAtom (a.ground (envLookup env)) := by
  unfold evalAtomBits
  have h1 : unframe (encAtom a) = encPredSym a.pred := unframe_frame_append _ _
  have h2 : dropFrame (encAtom a) = encList encTerm a.args := dropFrame_frame_append _ _
  have hlist : encList encTerm a.args = encList encBits (a.args.map encTerm) := by
    induction a.args with
    | nil => rfl
    | cons t ts ih => simp [encList_cons, ih]
  rw [h1, h2, hlist, splitFrames_encList, List.map_map]
  have hmap : (a.args.map (evalTermBits (encodeEnvBits env) ∘ encTerm)) =
      (a.args.map (Term.eval (envLookup env))).map encNat := by
    rw [List.map_map]
    exact List.map_congr_left fun t _ => evalTermBits_eq env t
  rw [hmap]
  have hlist2 : encList encBits ((a.args.map (Term.eval (envLookup env))).map encNat) =
      encList encNat (a.args.map (Term.eval (envLookup env))) := by
    induction (a.args.map (Term.eval (envLookup env))) with
    | nil => rfl
    | cons x xs ih => simp [encList_cons, ih]
  rw [hlist2]
  rfl

theorem poly_evalTermBits :
    ComputableInPolyTime (fun p : FOEnvBits × List Bool => evalTermBits p.1 p.2)
      (encPair (encList (encPair encBits encBits)) encBits) encBits := by
  unfold evalTermBits
  let eEnv := encList (encPair encBits encBits)
  let eIn := encPair eEnv encBits
  have h1 := ComputableInPolyTime.fst eEnv encBits
  have h2 := ComputableInPolyTime.snd eEnv encBits
  have htag := ComputableInPolyTime.bitsGetDWithInput h2 (ComputableInPolyTime.const 0) false
  have hdrop := ComputableInPolyTime.bitsDropWithInput h2 (ComputableInPolyTime.const 1)
  have hfind : ComputableInPolyTime
      (fun p : FOEnvBits × List Bool => p.1.find? fun kv => kv.1 == p.2.drop 1)
      eIn (encOption (encPair encBits encBits)) :=
    ComputableInPolyTime.findWithInput h1
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.snd _ _))
        (hdrop.comp (ComputableInPolyTime.fst _ _)))
  have hmap : ComputableInPolyTime
      (fun p : FOEnvBits × List Bool => (p.1.find? fun kv => kv.1 == p.2.drop 1).map Prod.snd)
      eIn (encOption encBits) :=
    ComputableInPolyTime.optionMapWithInput (f := fun _ kv => kv.2) hfind
      ((ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd eIn (encPair encBits encBits)))
  have hres := ComputableInPolyTime.optionGetDWithInput hmap (ComputableInPolyTime.const (encNat 0))
  exact ComputableInPolyTime.ite htag hdrop hres

theorem poly_evalAtomBits :
    ComputableInPolyTime (fun p : FOEnvBits × List Bool => evalAtomBits p.1 p.2)
      (encPair (encList (encPair encBits encBits)) encBits) encBits := by
  unfold evalAtomBits
  let eEnv := encList (encPair encBits encBits)
  let eIn := encPair eEnv encBits
  have h1 := ComputableInPolyTime.fst eEnv encBits
  have h2 := ComputableInPolyTime.snd eEnv encBits
  have hpred := ComputableInPolyTime.frame.comp (ComputableInPolyTime.unframe.comp h2)
  have hsplit := computableInPolyTime_splitFrames.comp (ComputableInPolyTime.dropFrame.comp h2)
  have hmapped := ComputableInPolyTime.mapWith (f := fun p => evalTermBits p.1 p.2)
    poly_evalTermBits h1 hsplit
  have hlistBits : ComputableInPolyTime
      (fun p : FOEnvBits × List Bool =>
        encList encBits ((splitFrames (dropFrame p.2)).map (evalTermBits p.1)))
      eIn encBits :=
    (ComputableInPolyTime.of_eq (f := fun l : List (List Bool) => encList encBits l)
      (encIn := encList encBits) (encOut := encBits) fun _ => rfl).comp hmapped
  exact ComputableInPolyTime.bitsAppend hpred hlistBits

/-! ### Formula AST Size & Linear-Step Constant Checker `foConstsIn` -/

/-- AST node count of an `FOFormula`. -/
@[expose]
def foSize : FOFormula → ℕ
  | .top | .bot | .atom _ | .eq _ _ => 1
  | .not φ => foSize φ + 1
  | .and φ ψ | .or φ ψ => foSize φ + foSize ψ + 1
  | .ex _ φ | .all _ φ => foSize φ + 1

theorem foSize_le_encLen (φ : FOFormula) : foSize φ ≤ (encFOFormula φ).length := by
  induction φ with
  | top | bot => simp [foSize, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2]
  | atom _ | eq _ _ => simp [foSize, encFOFormula_def, mkEnc_def, serializeFO_eq3, serializeFO_eq4]
  | not φ ih =>
    simp only [foSize, encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq5,
      List.length_cons] at ih ⊢
    omega
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
    simp only [foSize, encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeFO_eq6,
      serializeFO_eq7, List.length_cons, List.length_append, length_frame] at ih1 ih2 ⊢
    omega
  | ex v φ ih | all v φ ih =>
    simp only [foSize, encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk,
      serializeFO_eq8, serializeFO_eq9, List.length_cons, List.length_append, length_frame] at ih ⊢
    omega

/-- Check whether all constants in an encoded `Term` lie in `OBits`. -/
@[expose]
def termConstInBits (OBits : List (List Bool)) (tb : List Bool) : Bool :=
  if tb.getD 0 false then OBits.contains (tb.drop 1) else true

/-- One step of checking all constants in a worklist of serialized `FOFormula`s. -/
@[expose]
def foConstsStep (OBits : List (List Bool)) (st : Bool × List (List Bool)) :
    Bool × List (List Bool) :=
  match st.2 with
  | [] => st
  | fb :: rest =>
    let hd4 := fb.take 4
    let body := fb.drop 4
    if hd4 == [false, false, false, false] || hd4 == [false, false, false, true] then
      (st.1, rest)
    else if hd4 == [false, false, true, false] then
      let ok := (splitFrames (dropFrame body)).all (termConstInBits OBits)
      (st.1 && ok, rest)
    else if hd4 == [false, false, true, true] then
      let ok := termConstInBits OBits (unframe body) && termConstInBits OBits (dropFrame body)
      (st.1 && ok, rest)
    else if hd4 == [false, true, false, false] then
      (st.1, body :: rest)
    else if hd4 == [false, true, false, true] || hd4 == [false, true, true, false] then
      (st.1, unframe body :: dropFrame body :: rest)
    else if hd4 == [false, true, true, true] || hd4 == [true, false, false, false] then
      (st.1, dropFrame body :: rest)
    else (false, rest)

/-- Check in polynomial time whether `φ.consts ⊆ O.toFinset`. -/
@[expose]
def foConstsIn (O : List ℕ) (φ : FOFormula) : Bool :=
  ((foConstsStep (O.map encNat))^[(encFOFormula φ).length] (true, [encFOFormula φ])).1

private theorem termConstInBits_eq (O : List ℕ) (t : Term) :
    termConstInBits (O.map encNat) (encTerm t) = true ↔ t.consts ⊆ O.toFinset := by
  cases t with
  | var v =>
    have htv : encTerm (.var v) = false :: encNat v := rfl
    rw [htv]
    simp [termConstInBits, Term.consts_eq1]
  | const c =>
    have htc : encTerm (.const c) = true :: encNat c := rfl
    rw [htc]
    simp only [termConstInBits, List.getD_cons_zero, ↓reduceIte, List.drop_succ_cons,
      List.drop_zero, List.contains_iff_mem, List.mem_map, Term.consts_eq2,
      Finset.singleton_subset_iff, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, h⟩; rwa [encNat.injective h] at hx
    · intro h; exact ⟨c, h, rfl⟩

private theorem foConstsStep_nil (OBits : List (List Bool)) (b : Bool) (n : ℕ) :
    (foConstsStep OBits)^[n] (b, []) = (b, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simpa [foConstsStep] using ih

private theorem foConstsStep_spec (O : List ℕ) (φ : FOFormula) (b : Bool)
    (rest : List (List Bool)) :
    (foConstsStep (O.map encNat))^[foSize φ] (b, encFOFormula φ :: rest) =
      (b && decide (φ.consts ⊆ O.toFinset), rest) := by
  induction φ generalizing b rest with
  | top | bot =>
    simp [foSize, foConstsStep, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
      FOFormula.consts_eq1, FOFormula.consts_eq2]
  | atom a =>
    have ha : encFOFormula (.atom a) = false :: false :: true :: false :: encAtom a := rfl
    rw [ha]
    simp only [foSize, Function.iterate_one, foConstsStep, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte]
    have hd : dropFrame (encAtom a) = encList encBits (a.args.map encTerm) := by
      have h1 : dropFrame (encAtom a) = encList encTerm a.args := dropFrame_frame_append _ _
      rw [h1]
      induction a.args with
      | nil => rfl
      | cons t ts ih => simp [encList_cons, ih]
    change (b && (splitFrames (dropFrame (encAtom a))).all
      (termConstInBits (O.map encNat)), rest) = _
    rw [hd, splitFrames_encList]
    congr 2
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    simp only [FOFormula.consts_eq3]
    constructor
    · intro h c hc
      rw [Atom.mem_consts_iff] at hc
      have htc := h (encTerm (.const c)) (List.mem_map_of_mem hc)
      exact (termConstInBits_eq O (.const c)).mp htc (by simp [Term.consts_eq2])
    · intro h tb htb
      rcases List.mem_map.mp htb with ⟨t, ht, rfl⟩
      rw [termConstInBits_eq]
      intro c hc
      apply h
      cases t with
      | var _ => simp [Term.consts_eq1] at hc
      | const d =>
        simp only [Term.consts_eq2, Finset.mem_singleton] at hc
        subst hc
        exact (Atom.mem_consts_iff a c).mpr ht
  | eq t₁ t₂ =>
    have he : encFOFormula (.eq t₁ t₂) =
        false :: false :: true :: true :: encPair encTerm encTerm (t₁, t₂) := rfl
    rw [he]
    simp only [foSize, Function.iterate_one, foConstsStep, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte]
    change (b && (termConstInBits (O.map encNat) (unframe (encPair encTerm encTerm (t₁, t₂))) &&
      termConstInBits (O.map encNat) (dropFrame (encPair encTerm encTerm (t₁, t₂)))), rest) = _
    have hu : unframe (encPair encTerm encTerm (t₁, t₂)) = encTerm t₁ := unframe_frame_append _ _
    have hd : dropFrame (encPair encTerm encTerm (t₁, t₂)) = encTerm t₂ :=
      dropFrame_frame_append _ _
    rw [hu, hd]
    congr 2
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
    simp only [FOFormula.consts_eq4, Finset.union_subset_iff, termConstInBits_eq]
  | not φ ih =>
    simp only [foSize, Function.iterate_succ_apply]
    have h0 : foConstsStep (O.map encNat) (b, encFOFormula (.not φ) :: rest) =
        (b, encFOFormula φ :: rest) := by
      simp [foConstsStep, encFOFormula_def, mkEnc_def, serializeFO_eq5]
    rw [h0, ih, FOFormula.consts_eq5]
  | and φ ψ ih1 ih2 =>
    simp only [foSize, show foSize φ + foSize ψ + 1 = foSize ψ + (foSize φ + 1) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply]
    have h0 : foConstsStep (O.map encNat) (b, encFOFormula (.and φ ψ) :: rest) =
        (b, encFOFormula φ :: encFOFormula ψ :: rest) := by
      simp [foConstsStep, encFOFormula_def, mkEnc_def, serializeFO_eq6]
    rw [h0, ih1, ih2]
    congr 1
    rw [Bool.and_assoc]
    congr 1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, FOFormula.consts_eq6, Finset.union_subset_iff]
  | or φ ψ ih1 ih2 =>
    simp only [foSize, show foSize φ + foSize ψ + 1 = foSize ψ + (foSize φ + 1) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply]
    have h0 : foConstsStep (O.map encNat) (b, encFOFormula (.or φ ψ) :: rest) =
        (b, encFOFormula φ :: encFOFormula ψ :: rest) := by
      simp [foConstsStep, encFOFormula_def, mkEnc_def, serializeFO_eq7]
    rw [h0, ih1, ih2]
    congr 1
    rw [Bool.and_assoc]
    congr 1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, FOFormula.consts_eq7, Finset.union_subset_iff]
  | ex v φ ih =>
    simp only [foSize, Function.iterate_succ_apply]
    have h0 : foConstsStep (O.map encNat) (b, encFOFormula (.ex v φ) :: rest) =
        (b, encFOFormula φ :: rest) := by
      simp [foConstsStep, encFOFormula_def, mkEnc_def, serializeFO_eq8]
    rw [h0, ih, FOFormula.consts_eq8]
  | all v φ ih =>
    simp only [foSize, Function.iterate_succ_apply]
    have h0 : foConstsStep (O.map encNat) (b, encFOFormula (.all v φ) :: rest) =
        (b, encFOFormula φ :: rest) := by
      simp [foConstsStep, encFOFormula_def, mkEnc_def, serializeFO_eq9]
    rw [h0, ih, FOFormula.consts_eq9]

theorem foConstsIn_iff (O : List ℕ) (φ : FOFormula) :
    foConstsIn O φ = true ↔ φ.consts ⊆ O.toFinset := by
  unfold foConstsIn
  have hle := foSize_le_encLen φ
  rw [show (encFOFormula φ).length = ((encFOFormula φ).length - foSize φ) + foSize φ by omega,
    Function.iterate_add_apply, foConstsStep_spec, foConstsStep_nil]
  simp

private theorem poly_termConstInBits :
    ComputableInPolyTime
      (fun q : List (List Bool) × List Bool => termConstInBits q.1 q.2)
      (encPair (encList encBits) encBits) encBool := by
  unfold termConstInBits
  have h1 := ComputableInPolyTime.fst (encList encBits) encBits
  have h2 := ComputableInPolyTime.snd (encList encBits) encBits
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.bitsGetDWithInput h2 (ComputableInPolyTime.const 0) false)
    (poly_list_contains h1
      (ComputableInPolyTime.bitsDropWithInput h2 (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.const true)

private theorem poly_foConstsStep :
    ComputableInPolyTime
      (fun q : List (List Bool) × (Bool × List (List Bool)) => foConstsStep q.1 q.2)
      (encPair (encList encBits) (encPair encBool (encList encBits)))
      (encPair encBool (encList encBits)) := by
  let eSt := encPair encBool (encList encBits)
  have hO := ComputableInPolyTime.fst (encList encBits) eSt
  have hst := ComputableInPolyTime.snd (encList encBits) eSt
  have hb := (ComputableInPolyTime.fst encBool (encList encBits)).comp hst
  have hstk := (ComputableInPolyTime.snd encBool (encList encBits)).comp hst
  have hemp := (ComputableInPolyTime.listIsEmpty' encBits).comp hstk
  have hfb := ComputableInPolyTime.listHeadDWithInput hstk
    (ComputableInPolyTime.const ([] : List Bool))
  have hrest := (ComputableInPolyTime.listTail encBits).comp hstk
  have hhd4 := ComputableInPolyTime.bitsTakeWithInput hfb (ComputableInPolyTime.const 4)
  have hbody := ComputableInPolyTime.bitsDropWithInput hfb (ComputableInPolyTime.const 4)
  have hu := ComputableInPolyTime.unframe.comp hbody
  have hd := ComputableInPolyTime.dropFrame.comp hbody
  have hAtomOk := ComputableInPolyTime.allWith
    (test := fun q : List (List Bool) × List Bool => termConstInBits q.1 q.2)
    poly_termConstInBits hO (computableInPolyTime_splitFrames.comp hd)
  have hEqOk := ComputableInPolyTime.bool_and'
    (poly_termConstInBits.comp (hO.prod hu)) (poly_termConstInBits.comp (hO.prod hd))
  have hDis :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, false, false]))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, false, true])))
      (hb.prod hrest) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, true, false]))
      ((ComputableInPolyTime.bool_and' hb hAtomOk).prod hrest) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, true, true]))
      ((ComputableInPolyTime.bool_and' hb hEqOk).prod hrest) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, false, false]))
      (hb.prod ((ComputableInPolyTime.cons encBits).comp (hbody.prod hrest))) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, false, true]))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, true, false])))
      (hb.prod ((ComputableInPolyTime.cons encBits).comp
        (hu.prod ((ComputableInPolyTime.cons encBits).comp (hd.prod hrest))))) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, true, true]))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [true, false, false, false])))
      (hb.prod ((ComputableInPolyTime.cons encBits).comp (hd.prod hrest))) <|
    (ComputableInPolyTime.const false).prod hrest
  exact (ComputableInPolyTime.ite hemp hst hDis).of_enc_eq fun q => by
    congr 1
    rcases q with ⟨O, ⟨b, stk⟩⟩
    cases stk with
    | nil => rfl
    | cons fb rest =>
      dsimp only [Function.comp_apply, List.isEmpty_cons, List.headD_cons, List.tail_cons,
        Bool.false_eq_true, ite_false]
      unfold foConstsStep
      rfl

theorem computableInPolyTime_foConstsIn :
    ComputableInPolyTime (fun p : List ℕ × FOFormula => foConstsIn p.1 p.2)
      (encPair (encList encNat) encFOFormula) encBool := by
  let eIn := encPair (encList encNat) encFOFormula
  let eSt := encPair encBool (encList encBits)
  have hOBits : ComputableInPolyTime (fun p : List ℕ × FOFormula => p.1.map encNat)
      eIn (encList encBits) :=
    (ComputableInPolyTime.of_eq (f := fun l : List ℕ => l.map encNat)
      (encIn := encList encNat) (encOut := encList encBits) fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih => simp [encList_cons, ih]).comp
      (ComputableInPolyTime.fst (encList encNat) encFOFormula)
  have hφBits : ComputableInPolyTime (fun p : List ℕ × FOFormula => encFOFormula p.2)
      eIn encBits :=
    (ComputableInPolyTime.of_eq (f := fun φ : FOFormula => encFOFormula φ)
      (encIn := encFOFormula) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.snd (encList encNat) encFOFormula)
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := eIn) (encPar := encList encBits) (encState := eSt)
    (par := fun p => p.1.map encNat)
    (count := fun p => (encFOFormula p.2).length)
    (init := fun p => (true, [encFOFormula p.2]))
    (step := foConstsStep)
    hOBits (ComputableInPolyTime.length_bits.comp hφBits)
    ((ComputableInPolyTime.const true).prod
      ((ComputableInPolyTime.cons encBits).comp
        (hφBits.prod (ComputableInPolyTime.const ([] : List (List Bool))))))
    poly_foConstsStep
    (invariant := fun p i st =>
      (st.2.map List.length).sum ≤ (encFOFormula p.2).length ∧ st.2.length ≤ i + 1)
    (fun p => by simp)
    (fun p i st _ ⟨hsum, hlen⟩ => by
      rcases st with ⟨b, stk⟩
      cases stk with
      | nil => exact ⟨by simp [foConstsStep], by simp [foConstsStep]⟩
      | cons fb rest =>
        simp only [foConstsStep]
        have hud := unframe_dropFrame_len (fb.drop 4)
        have hdrop : (fb.drop 4).length ≤ fb.length := by simp
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hlen ⊢
        split_ifs <;> simp only [List.map_cons, List.sum_cons, List.length_cons] <;> omega)
    (size := fun p => 5 + 3 * (encFOFormula p.2).length)
    (by
      refine ⟨fun N => 3 * N + 5, by fun_prop, fun p => ?_⟩
      simp only [eIn, length_encPair]
      omega)
    (fun p i st hi ⟨hsum, hlen⟩ => by
      simp only [eSt, length_encPair, encBool_apply, List.length_singleton, encList_bits_length]
      omega)
  exact (ComputableInPolyTime.fst encBool (encList encBits)).comp hiter.1

theorem decodeTuple_eq1 {α : Type*} (d₀ : α) (D : List α) (x : ℕ) :
    decodeTuple d₀ D 0 x = [] := rfl

theorem decodeTuple_eq2 {α : Type*} (d₀ : α) (D : List α) (x k : ℕ) :
    decodeTuple d₀ D k.succ x =
        D.getD (x % D.length) d₀ :: decodeTuple d₀ D k (x / D.length) :=
  rfl

theorem encodeEnvBits_def (env : List (ℕ × ℕ)) :
    encodeEnvBits env = (
  env.map fun p => (encNat p.1, encNat p.2)
) := rfl

theorem foSize_eq1 :
    foSize FOFormula.top = 1 := rfl

theorem foSize_eq2 :
    foSize FOFormula.bot = 1 := rfl

theorem foSize_eq3 (a : Atom) :
    foSize (FOFormula.atom a) = 1 := rfl

theorem foSize_eq4 (t₁ t₂ : Term) :
    foSize (FOFormula.eq t₁ t₂) = 1 := rfl

theorem foSize_eq5 (φ : FOFormula) :
    foSize φ.not = foSize φ + 1 := rfl

theorem foSize_eq6 (φ ψ : FOFormula) :
    foSize (φ.and ψ) = foSize φ + foSize ψ + 1 := rfl

theorem foSize_eq7 (φ ψ : FOFormula) :
    foSize (φ.or ψ) = foSize φ + foSize ψ + 1 := rfl

theorem foSize_eq8 (v : ℕ) (φ : FOFormula) :
    foSize (FOFormula.ex v φ) = foSize φ + 1 := rfl

theorem foSize_eq9 (v : ℕ) (φ : FOFormula) :
    foSize (FOFormula.all v φ) = foSize φ + 1 := rfl

theorem termIsConst_eq1 (v : ℕ) :
    termIsConst (Term.var v) = false := rfl

theorem termIsConst_eq2 (c : ℕ) :
    termIsConst (Term.const c) = true := rfl

theorem termPayload_eq1 (v : ℕ) :
    termPayload (Term.var v) = v := rfl

theorem termPayload_eq2 (c : ℕ) :
    termPayload (Term.const c) = c := rfl

end Papers.arxiv_2203_09361
