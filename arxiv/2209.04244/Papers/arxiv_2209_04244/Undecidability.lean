module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Praveen, S. Hitarth, "Window Expressions
   for Stream Data Processing", arXiv:2209.04244v1, https://arxiv.org/abs/2209.04244v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2209_04244.ComputableEncodings
public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Mathlib.Computability.RE

import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Reduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Undecidability of `k`-SLA Non-Emptiness, S-MSO Satisfiability, and Bounded Memory

This module formalizes Theorem 1 (`main.tex:515-532`) and the Section 6 bounded-memory
undecidability claim (`main.tex:1117`) of arXiv:2209.04244v1 (*Window Expressions for Stream Data
Processing*) by many-one reduction from binary Post's Correspondence Problem
(`Cslib.PostCorrespondence.not_computablePred_solvable_bool` in `CslibFrontier`).

## Main definitions

* `Papers.arxiv_2209_04244.encBits`: Injective bijective base-2 encoding of bitstrings
  (`encBits (u ++ v) = 2 ^ |v| * encBits u + encBits v`).
* `Papers.arxiv_2209_04244.pcpFinKSLA`, `Papers.arxiv_2209_04244.pcpSMSO`,
  `Papers.arxiv_2209_04244.pcpWindowSystem`: Primitive-recursive reductions from binary PCP
  instances to deterministic total 4-state `k`-SLAs, S-MSO sentences, and window systems.

## Main results

* `Papers.arxiv_2209_04244.solvable_iff_pcpFinKSLA_langNonempty`: Exact reduction equivalence
  between binary PCP solvability and non-emptiness of `pcpFinKSLA P` for every `k ≥ 1`.
* `Papers.arxiv_2209_04244.not_computablePred_ksla_nonempty`: Theorem 1 (part 1,
  `main.tex:515-518`) — language non-emptiness of finite `k`-SLAs is undecidable for `k ≥ 1`.
* `Papers.arxiv_2209_04244.computablePred_ksla_zero_langNonempty`: Sharpness of `1 ≤ k` —
  language non-emptiness of finite `0`-SLAs is computable whenever `𝒜.Satisfiable` is computable.
* `Papers.arxiv_2209_04244.not_computablePred_smso_satisfiable`: Theorem 1 (part 2,
  `main.tex:515-518`) — satisfiability of S-MSO sentences is undecidable for all `k ≥ 1`.
* `Papers.arxiv_2209_04244.not_computablePred_boundedMemory`: Section 6 (`main.tex:1117`) —
  checking `BoundedMemory` for deterministic total `(S, PA, WA)` systems is undecidable for all
  `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### Bijective Base-2 Bitstring Encoding and PCP Reduction -/

section PCPReduction

open Cslib.PostCorrespondence

/-- Bijective base-2 encoding of bitstrings (`false ↦ 1`, `true ↦ 2`): injective on `List Bool`
and affine under concatenation (`encBits (u ++ v) = 2 ^ |v| * encBits u + encBits v`). -/
def encBits (l : List Bool) : ℕ :=
  l.foldl (fun acc b ↦ 2 * acc + (if b then 2 else 1)) 0

/-- Power of `2` computed via `List.foldl`, equal to `2 ^ l.length`. -/
def pow2Len (l : List Bool) : ℕ :=
  l.foldl (fun acc _ ↦ 2 * acc) 1

private lemma pow2Len_eq (l : List Bool) : pow2Len l = 2 ^ l.length := by
  have haux : ∀ (acc : ℕ) (bs : List Bool),
      bs.foldl (fun a _ ↦ 2 * a) acc = 2 ^ bs.length * acc := by
    intro acc bs
    induction bs generalizing acc with
    | nil => simp
    | cons _ bs ih =>
      simp only [List.foldl_cons, ih, List.length_cons, pow_succ]
      ring
  simpa [pow2Len] using haux 1 l

private lemma encBits_append (u v : List Bool) :
    encBits (u ++ v) = pow2Len v * encBits u + encBits v := by
  rw [pow2Len_eq]
  have haux : ∀ (acc : ℕ) (bs : List Bool),
      bs.foldl (fun a b ↦ 2 * a + (if b then 2 else 1)) acc =
        2 ^ bs.length * acc + bs.foldl (fun a b ↦ 2 * a + (if b then 2 else 1)) 0 := by
    intro acc bs
    induction bs generalizing acc with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldl_cons, List.length_cons, pow_succ]
      rw [ih (2 * acc + (if b then 2 else 1)), ih (2 * 0 + (if b then 2 else 1))]
      ring
  simp only [encBits, List.foldl_append]
  exact haux _ v

private lemma encBits_pos_of_ne_nil {l : List Bool} (hl : l ≠ []) : 0 < encBits l := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton u b _ =>
    simp only [encBits, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true => simp only [↓reduceIte]; omega

private lemma encBits_injective : Function.Injective encBits := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v hv
    by_contra hne
    have hpos := encBits_pos_of_ne_nil (Ne.symm hne)
    change 0 = encBits v at hv
    omega
  | append_singleton u b ih =>
    intro v hv
    induction v using List.reverseRecOn with
    | nil =>
      have hpos := encBits_pos_of_ne_nil
        (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil b []))
      change encBits (u ++ [b]) = 0 at hv
      omega
    | append_singleton v c _ =>
      simp only [encBits, List.foldl_append, List.foldl_cons, List.foldl_nil] at hv
      have hbc : b = c := by cases b <;> cases c <;> simp at hv ⊢ <;> omega
      subst hbc
      have huv : encBits u = encBits v := by
        simp only [encBits]
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
        | true => simp only [↓reduceIte] at hv; omega
      rw [ih huv]

private lemma primrec_encBits : Primrec encBits := by
  have hstep : Primrec₂ (fun (_ : List Bool) (sb : ℕ × Bool) ↦
      2 * sb.1 + (if sb.2 then 2 else 1)) := by
    have hacc : Primrec (fun x : List Bool × (ℕ × Bool) ↦ x.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hb : Primrec (fun x : List Bool × (ℕ × Bool) ↦ x.2.2) :=
      Primrec.snd.comp Primrec.snd
    have h := Primrec.nat_add.comp (Primrec.nat_double.comp hacc)
      (Primrec.cond hb (Primrec.const 2) (Primrec.const 1))
    exact h.of_eq fun ⟨_, _, b⟩ ↦ by cases b <;> rfl
  exact Primrec.list_foldl (α := List Bool) (β := Bool) (σ := ℕ)
    Primrec.id (Primrec.const 0) hstep

private lemma primrec_pow2Len : Primrec pow2Len := by
  have hstep : Primrec₂ (fun (_ : List Bool) (sb : ℕ × Bool) ↦ 2 * sb.1) :=
    Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl (α := List Bool) (β := Bool) (σ := ℕ)
    Primrec.id (Primrec.const 1) hstep

/-- Indexed list of affine transition atoms for every domino in a binary PCP instance `P`. -/
def domAtomsAux (P : List (Domino Bool)) : ℕ × List ArithAtom :=
  P.foldl (fun st d ↦
    (st.1 + 1,
      ArithAtom.stepAff st.1 (pow2Len d.top) (encBits d.top)
        (pow2Len d.bottom) (encBits d.bottom) :: st.2)) (0, [])

/-- List of affine transition atoms for every domino `(i, P[i])` of a PCP instance `P`. -/
def domAtoms (P : List (Domino Bool)) : List ArithAtom :=
  (domAtomsAux P).2

private lemma domAtomsAux_spec (P : List (Domino Bool)) :
    (domAtomsAux P).1 = P.length ∧
    ∀ a : ArithAtom, a ∈ (domAtomsAux P).2 ↔
      ∃ i : Fin P.length,
        a = ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
          (pow2Len P[i.val].bottom) (encBits P[i.val].bottom) := by
  induction P using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun a ↦ ?_⟩
    simp [domAtomsAux]
  | append_singleton P d ih =>
    rcases ih with ⟨hlen, hmem⟩
    have hstep : domAtomsAux (P ++ [d]) =
        ((domAtomsAux P).1 + 1,
          ArithAtom.stepAff (domAtomsAux P).1 (pow2Len d.top) (encBits d.top)
            (pow2Len d.bottom) (encBits d.bottom) :: (domAtomsAux P).2) := by
      simp [domAtomsAux, List.foldl_append]
    rw [hstep]
    refine ⟨by simp [hlen], fun a ↦ ?_⟩
    rw [List.mem_cons, hmem]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · refine ⟨⟨P.length, by simp⟩, ?_⟩
        simp [hlen]
      · refine ⟨⟨i.val, by simp; omega⟩, ?_⟩
        simp [List.getElem_append_left i.isLt]
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < P.length
      · right
        refine ⟨⟨i.val, hi⟩, ?_⟩
        simp [List.getElem_append_left hi]
      · left
        have heq : i.val = P.length := by have := i.isLt; simp at this; omega
        simp [heq, hlen]

private lemma mem_domAtoms_iff (P : List (Domino Bool)) (a : ArithAtom) :
    a ∈ domAtoms P ↔
      ∃ i : Fin P.length,
        a = ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
          (pow2Len P[i.val].bottom) (encBits P[i.val].bottom) :=
  (domAtomsAux_spec P).2 a

private lemma primrec_domAtoms : Primrec domAtoms := by
  have hstepAtom : Primrec (fun x : List (Domino Bool) × (ℕ × List ArithAtom) × Domino Bool ↦
      ArithAtom.stepAff x.2.1.1 (pow2Len x.2.2.top) (encBits x.2.2.top)
        (pow2Len x.2.2.bottom) (encBits x.2.2.bottom)) := by
    rw [← Primrec.of_equiv_iff (e := arithAtomEquiv)]
    have hidx : Primrec (fun x : List (Domino Bool) × (ℕ × List ArithAtom) × Domino Bool ↦
        x.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hd : Primrec (fun x : List (Domino Bool) × (ℕ × List ArithAtom) × Domino Bool ↦
        x.2.2) := Primrec.snd.comp Primrec.snd
    have htop := Domino.primrec_top.comp hd
    have hbot := Domino.primrec_bottom.comp hd
    have htuple := Primrec.pair hidx (Primrec.pair (primrec_pow2Len.comp htop)
      (Primrec.pair (primrec_encBits.comp htop)
        (Primrec.pair (primrec_pow2Len.comp hbot) (primrec_encBits.comp hbot))))
    exact (Primrec.sumInr.comp (Primrec.sumInr.comp htuple)).of_eq fun _ ↦
      (arithAtomEquiv_stepAff _ _ _ _ _).symm
  have hstep : Primrec₂ (fun (_ : List (Domino Bool))
      (sd : (ℕ × List ArithAtom) × Domino Bool) ↦
      (sd.1.1 + 1,
        ArithAtom.stepAff sd.1.1 (pow2Len sd.2.top) (encBits sd.2.top)
          (pow2Len sd.2.bottom) (encBits sd.2.bottom) :: sd.1.2)) :=
    Primrec.pair (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.list_cons.comp hstepAtom (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have haux : Primrec domAtomsAux :=
    Primrec.list_foldl (α := List (Domino Bool)) (β := Domino Bool) (σ := ℕ × List ArithAtom)
      Primrec.id (Primrec.const (0, [])) hstep
  exact Primrec.snd.comp haux

/-- Guard table for the 4-state deterministic total PCP `k`-SLA (`0` = init, `1` = running,
`2` = accepting sink, `3` = dead sink). -/
def pcpDelta (P : List (Domino Bool)) : Fin 4 → Fin 4 → ArithGuard :=
  let atoms := domAtoms P
  let notStep : ArithGuard := [atoms.map fun a ↦ (false, a)]
  let firstWin : ArithGuard := atoms.map fun a ↦ [(true, .prevZero), (true, a), (true, .curEq)]
  let firstCont : ArithGuard := atoms.map fun a ↦ [(true, .prevZero), (true, a), (false, .curEq)]
  let firstDead : ArithGuard := [[(false, .prevZero)]] ++ notStep
  let contWin : ArithGuard := atoms.map fun a ↦ [(true, a), (true, .curEq)]
  let contCont : ArithGuard := atoms.map fun a ↦ [(true, a), (false, .curEq)]
  fun q₁ q₂ ↦ match q₁.val, q₂.val with
    | 0, 1 => firstCont
    | 0, 2 => firstWin
    | 0, 3 => firstDead
    | 1, 1 => contCont
    | 1, 2 => contWin
    | 1, 3 => notStep
    | 2, 2 => [[]]
    | 3, 3 => [[]]
    | _, _ => []

/-- Explicit `FinKSLA ArithGuard` encoding the 4-state deterministic total PCP automaton. -/
def pcpFinKSLA (P : List (Domino Bool)) : FinKSLA ArithGuard where
  numStates := 3
  init := 0
  final := [2]
  delta := (List.finRange 4).map fun q₁ ↦ (List.finRange 4).map fun q₂ ↦ pcpDelta P q₁ q₂

private lemma primrec_pcpDelta (q₁ q₂ : Fin 4) : Primrec (fun P ↦ pcpDelta P q₁ q₂) := by
  have hnegAtom : Primrec₂ (fun (_ : List (Domino Bool)) (a : ArithAtom) ↦ (false, a)) :=
    Primrec.pair (Primrec.const false) Primrec.snd
  have hposAtom : Primrec₂ (fun (_ : List (Domino Bool)) (a : ArithAtom) ↦ (true, a)) :=
    Primrec.pair (Primrec.const true) Primrec.snd
  have hnotStep : Primrec (fun P ↦ [(domAtoms P).map fun a ↦ (false, a)]) :=
    Primrec.list_cons.comp (Primrec.list_map primrec_domAtoms hnegAtom) (Primrec.const [])
  have hfirstWin : Primrec (fun P ↦ (domAtoms P).map fun a ↦
      [(true, ArithAtom.prevZero), (true, a), (true, ArithAtom.curEq)]) :=
    Primrec.list_map primrec_domAtoms
      (show Primrec₂ (fun (_ : List (Domino Bool)) (a : ArithAtom) ↦
          [(true, ArithAtom.prevZero), (true, a), (true, ArithAtom.curEq)]) from
        Primrec.list_cons.comp (Primrec.const (true, ArithAtom.prevZero))
          (Primrec.list_cons.comp hposAtom (Primrec.const [(true, ArithAtom.curEq)])))
  have hfirstCont : Primrec (fun P ↦ (domAtoms P).map fun a ↦
      [(true, ArithAtom.prevZero), (true, a), (false, ArithAtom.curEq)]) :=
    Primrec.list_map primrec_domAtoms
      (show Primrec₂ (fun (_ : List (Domino Bool)) (a : ArithAtom) ↦
          [(true, ArithAtom.prevZero), (true, a), (false, ArithAtom.curEq)]) from
        Primrec.list_cons.comp (Primrec.const (true, ArithAtom.prevZero))
          (Primrec.list_cons.comp hposAtom (Primrec.const [(false, ArithAtom.curEq)])))
  have hfirstDead : Primrec (fun P ↦
      [[(false, ArithAtom.prevZero)]] ++ [(domAtoms P).map fun a ↦ (false, a)]) :=
    Primrec.list_append.comp (Primrec.const [[(false, ArithAtom.prevZero)]]) hnotStep
  have hcontWin : Primrec (fun P ↦ (domAtoms P).map fun a ↦
      [(true, a), (true, ArithAtom.curEq)]) :=
    Primrec.list_map primrec_domAtoms
      (show Primrec₂ (fun (_ : List (Domino Bool)) (a : ArithAtom) ↦
          [(true, a), (true, ArithAtom.curEq)]) from
        Primrec.list_cons.comp hposAtom (Primrec.const [(true, ArithAtom.curEq)]))
  have hcontCont : Primrec (fun P ↦ (domAtoms P).map fun a ↦
      [(true, a), (false, ArithAtom.curEq)]) :=
    Primrec.list_map primrec_domAtoms
      (show Primrec₂ (fun (_ : List (Domino Bool)) (a : ArithAtom) ↦
          [(true, a), (false, ArithAtom.curEq)]) from
        Primrec.list_cons.comp hposAtom (Primrec.const [(false, ArithAtom.curEq)]))
  rcases q₁ with ⟨v₁, hv₁⟩
  rcases q₂ with ⟨v₂, hv₂⟩
  interval_cases v₁ <;> interval_cases v₂
  all_goals first
    | exact (Primrec.const _).of_eq fun _ ↦ rfl
    | exact hfirstCont.of_eq fun _ ↦ rfl
    | exact hfirstWin.of_eq fun _ ↦ rfl
    | exact hfirstDead.of_eq fun _ ↦ rfl
    | exact hcontCont.of_eq fun _ ↦ rfl
    | exact hcontWin.of_eq fun _ ↦ rfl
    | exact hnotStep.of_eq fun _ ↦ rfl

private lemma primrec_pcpFinKSLA : Primrec pcpFinKSLA := by
  rw [← Primrec.of_equiv_iff (e := finKSLAEquiv ArithGuard)]
  have hrow : ∀ q₁ : Fin 4,
      Primrec (fun P ↦ (List.finRange 4).map fun q₂ ↦ pcpDelta P q₁ q₂) := fun q₁ ↦ by
    have hof : Primrec (fun P ↦ List.ofFn fun q₂ : Fin 4 ↦ pcpDelta P q₁ q₂) :=
      Primrec.list_ofFn fun q₂ ↦ primrec_pcpDelta q₁ q₂
    exact hof.of_eq fun P ↦ by rw [List.ofFn_eq_map]
  have hmat : Primrec (fun P ↦ (List.finRange 4).map fun q₁ ↦
      (List.finRange 4).map fun q₂ ↦ pcpDelta P q₁ q₂) := by
    have hof : Primrec (fun P ↦ List.ofFn fun q₁ : Fin 4 ↦
        (List.finRange 4).map fun q₂ ↦ pcpDelta P q₁ q₂) :=
      Primrec.list_ofFn hrow
    exact hof.of_eq fun P ↦ by rw [List.ofFn_eq_map]
  exact (Primrec.pair (Primrec.const 3)
    (Primrec.pair (Primrec.const 0)
      (Primrec.pair (Primrec.const [2]) hmat))).of_eq fun P ↦
    (finKSLAEquiv_apply (pcpFinKSLA P)).symm

private lemma pcpFinKSLA_toKSLA_delta {k : ℕ} (hk : 1 ≤ k) (P : List (Domino Bool))
    (q₁ q₂ : Fin ((pcpFinKSLA P).numStates + 1)) :
    ((pcpFinKSLA P).toKSLA (arithTheory hk)).delta q₁ q₂ = pcpDelta P q₁ q₂ := by
  rcases q₁ with ⟨v₁, hv₁⟩
  rcases q₂ with ⟨v₂, hv₂⟩
  change v₁ < 4 at hv₁
  change v₂ < 4 at hv₂
  interval_cases v₁ <;> interval_cases v₂ <;> rfl

private lemma pcpFinKSLA_toKSLA_init {k : ℕ} (hk : 1 ≤ k) (P : List (Domino Bool)) :
    ((pcpFinKSLA P).toKSLA (arithTheory hk)).init = 0 :=
  rfl

private lemma pcpFinKSLA_toKSLA_mem_final {k : ℕ} (hk : 1 ≤ k) (P : List (Domino Bool))
    (q : Fin ((pcpFinKSLA P).numStates + 1)) :
    q ∈ ((pcpFinKSLA P).toKSLA (arithTheory hk)).final ↔ q = 2 := by
  change q.val ∈ [2] ↔ q = 2
  rw [List.mem_singleton, Fin.ext_iff]
  rfl

private lemma models_pcpDelta_iff {k : ℕ} (hk : 1 ≤ k) (P : List (Domino Bool))
    (b : Fin (k + 1) → ℕ × ℕ × ℕ) :
    let hasStep := ∃ i : Fin P.length,
      (ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
        (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)).eval hk b = true
    let pz := ArithAtom.prevZero.eval hk b = true
    let ce := ArithAtom.curEq.eval hk b = true
    ((arithTheory hk).models b (pcpDelta P 0 1) ↔ pz ∧ hasStep ∧ ¬ ce) ∧
    ((arithTheory hk).models b (pcpDelta P 0 2) ↔ pz ∧ hasStep ∧ ce) ∧
    ((arithTheory hk).models b (pcpDelta P 0 3) ↔ ¬ pz ∨ ¬ hasStep) ∧
    ((arithTheory hk).models b (pcpDelta P 1 1) ↔ hasStep ∧ ¬ ce) ∧
    ((arithTheory hk).models b (pcpDelta P 1 2) ↔ hasStep ∧ ce) ∧
    ((arithTheory hk).models b (pcpDelta P 1 3) ↔ ¬ hasStep) := by
  intro hasStep pz ce
  have h01 : pcpDelta P 0 1 =
      (domAtoms P).map fun a ↦ [(true, .prevZero), (true, a), (false, .curEq)] := rfl
  have h02 : pcpDelta P 0 2 =
      (domAtoms P).map fun a ↦ [(true, .prevZero), (true, a), (true, .curEq)] := rfl
  have h03 : pcpDelta P 0 3 =
      [[(false, .prevZero)]] ++ [(domAtoms P).map fun a ↦ (false, a)] := rfl
  have h11 : pcpDelta P 1 1 =
      (domAtoms P).map fun a ↦ [(true, a), (false, .curEq)] := rfl
  have h12 : pcpDelta P 1 2 =
      (domAtoms P).map fun a ↦ [(true, a), (true, .curEq)] := rfl
  have h13 : pcpDelta P 1 3 = [(domAtoms P).map fun a ↦ (false, a)] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h01, models_arithTheory_iff]
    simp only [List.mem_map, mem_domAtoms_iff]
    constructor
    · rintro ⟨_, ⟨a, ⟨i, rfl⟩, rfl⟩, hall⟩
      refine ⟨(hall _ List.mem_cons_self).mpr rfl,
        ⟨i, (hall _ (List.mem_cons_of_mem _ List.mem_cons_self)).mpr rfl⟩, ?_⟩
      intro hce
      have := (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).mp hce
      exact Bool.false_ne_true this
    · rintro ⟨hpz, ⟨i, hi⟩, hnce⟩
      let a := ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
        (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)
      refine ⟨[(true, .prevZero), (true, a), (false, .curEq)],
        ⟨a, ⟨i, rfl⟩, rfl⟩, fun lit hlit ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · simp [pz, hpz]
      · simp [a, hi]
      · simp [ce, hnce]
  · rw [h02, models_arithTheory_iff]
    simp only [List.mem_map, mem_domAtoms_iff]
    constructor
    · rintro ⟨_, ⟨a, ⟨i, rfl⟩, rfl⟩, hall⟩
      exact ⟨(hall _ List.mem_cons_self).mpr rfl,
        ⟨i, (hall _ (List.mem_cons_of_mem _ List.mem_cons_self)).mpr rfl⟩,
        (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).mpr rfl⟩
    · rintro ⟨hpz, ⟨i, hi⟩, hce⟩
      let a := ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
        (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)
      refine ⟨[(true, .prevZero), (true, a), (true, .curEq)],
        ⟨a, ⟨i, rfl⟩, rfl⟩, fun lit hlit ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · simp [pz, hpz]
      · simp [a, hi]
      · simp [ce, hce]
  · rw [h03, models_arithTheory_iff]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨c, rfl | rfl, hall⟩
      · left
        intro hpz
        exact Bool.false_ne_true ((hall _ List.mem_cons_self).mp hpz)
      · right
        rintro ⟨i, hi⟩
        have hmem : (false, ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
            (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)) ∈
            (domAtoms P).map fun a ↦ (false, a) :=
          List.mem_map.mpr ⟨_, (mem_domAtoms_iff P _).mpr ⟨i, rfl⟩, rfl⟩
        exact Bool.false_ne_true ((hall _ hmem).mp hi)
    · rintro (hnpz | hns)
      · refine ⟨[(false, .prevZero)], Or.inl rfl, fun lit hlit ↦ ?_⟩
        rw [List.mem_singleton] at hlit; subst hlit; simp [pz, hnpz]
      · refine ⟨(domAtoms P).map fun a ↦ (false, a), Or.inr rfl, fun lit hlit ↦ ?_⟩
        rcases List.mem_map.mp hlit with ⟨a, ha, rfl⟩
        rcases (mem_domAtoms_iff P a).mp ha with ⟨i, rfl⟩
        simp only [Bool.false_eq_true, iff_false]
        exact fun hi ↦ hns ⟨i, hi⟩
  · rw [h11, models_arithTheory_iff]
    simp only [List.mem_map, mem_domAtoms_iff]
    constructor
    · rintro ⟨_, ⟨a, ⟨i, rfl⟩, rfl⟩, hall⟩
      refine ⟨⟨i, (hall _ List.mem_cons_self).mpr rfl⟩, ?_⟩
      intro hce
      exact Bool.false_ne_true ((hall _ (List.mem_cons_of_mem _ List.mem_cons_self)).mp hce)
    · rintro ⟨⟨i, hi⟩, hnce⟩
      let a := ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
        (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)
      refine ⟨[(true, a), (false, .curEq)], ⟨a, ⟨i, rfl⟩, rfl⟩, fun lit hlit ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · simp [a, hi]
      · simp [ce, hnce]
  · rw [h12, models_arithTheory_iff]
    simp only [List.mem_map, mem_domAtoms_iff]
    constructor
    · rintro ⟨_, ⟨a, ⟨i, rfl⟩, rfl⟩, hall⟩
      exact ⟨⟨i, (hall _ List.mem_cons_self).mpr rfl⟩,
        (hall _ (List.mem_cons_of_mem _ List.mem_cons_self)).mpr rfl⟩
    · rintro ⟨⟨i, hi⟩, hce⟩
      let a := ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
        (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)
      refine ⟨[(true, a), (true, .curEq)], ⟨a, ⟨i, rfl⟩, rfl⟩, fun lit hlit ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · simp [a, hi]
      · simp [ce, hce]
  · rw [h13, models_arithTheory_iff]
    simp only [List.mem_singleton]
    constructor
    · rintro ⟨c, rfl, hall⟩ ⟨i, hi⟩
      have hmem : (false, ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
          (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)) ∈
          (domAtoms P).map fun a ↦ (false, a) :=
        List.mem_map.mpr ⟨_, (mem_domAtoms_iff P _).mpr ⟨i, rfl⟩, rfl⟩
      exact Bool.false_ne_true ((hall _ hmem).mp hi)
    · intro hns
      refine ⟨(domAtoms P).map fun a ↦ (false, a), rfl, fun lit hlit ↦ ?_⟩
      rcases List.mem_map.mp hlit with ⟨a, ha, rfl⟩
      rcases (mem_domAtoms_iff P a).mp ha with ⟨i, rfl⟩
      simp only [Bool.false_eq_true, iff_false]
      exact fun hi ↦ hns ⟨i, hi⟩

private lemma pcpFinKSLA_isDeterministic {k : ℕ} (hk : 1 ≤ k) (P : List (Domino Bool)) :
    ((pcpFinKSLA P).toKSLA (arithTheory hk)).IsDeterministic := by
  rw [KSLA.isDeterministic_iff]
  intro q q₁ q₂ b h1 h2
  rw [pcpFinKSLA_toKSLA_delta] at h1 h2
  have hm := models_pcpDelta_iff hk P b
  have hbot : ¬ (arithTheory hk).models b [] := by
    rw [← arithTheory_bot hk]
    exact (arithTheory hk).models_bot b
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro ⟨v, hv⟩
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hmain : ∀ (a a₁ a₂ : Fin 4),
      (arithTheory hk).models b (pcpDelta P a a₁) →
      (arithTheory hk).models b (pcpDelta P a a₂) → a₁ = a₂ := by
    intro a a₁ a₂ ha1 ha2
    rcases hfin4 a with rfl | rfl | rfl | rfl
    · rcases hfin4 a₁ with rfl | rfl | rfl | rfl
      · exact False.elim (hbot ha1)
      · rcases hm.1.mp ha1 with ⟨hpz, hst, hnce⟩
        rcases hfin4 a₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hbot ha2)
        · rfl
        · exact False.elim (hnce (hm.2.1.mp ha2).2.2)
        · exact False.elim ((hm.2.2.1.mp ha2).elim (fun h ↦ h hpz) (fun h ↦ h hst))
      · rcases hm.2.1.mp ha1 with ⟨hpz, hst, hce⟩
        rcases hfin4 a₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hbot ha2)
        · exact False.elim ((hm.1.mp ha2).2.2 hce)
        · rfl
        · exact False.elim ((hm.2.2.1.mp ha2).elim (fun h ↦ h hpz) (fun h ↦ h hst))
      · have h03 := hm.2.2.1.mp ha1
        rcases hfin4 a₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hbot ha2)
        · rcases hm.1.mp ha2 with ⟨hpz, hst, _⟩
          exact False.elim (h03.elim (fun h ↦ h hpz) (fun h ↦ h hst))
        · rcases hm.2.1.mp ha2 with ⟨hpz, hst, _⟩
          exact False.elim (h03.elim (fun h ↦ h hpz) (fun h ↦ h hst))
        · rfl
    · rcases hfin4 a₁ with rfl | rfl | rfl | rfl
      · exact False.elim (hbot ha1)
      · rcases hm.2.2.2.1.mp ha1 with ⟨hst, hnce⟩
        rcases hfin4 a₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hbot ha2)
        · rfl
        · exact False.elim (hnce (hm.2.2.2.2.1.mp ha2).2)
        · exact False.elim (hm.2.2.2.2.2.mp ha2 hst)
      · rcases hm.2.2.2.2.1.mp ha1 with ⟨hst, hce⟩
        rcases hfin4 a₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hbot ha2)
        · exact False.elim ((hm.2.2.2.1.mp ha2).2 hce)
        · rfl
        · exact False.elim (hm.2.2.2.2.2.mp ha2 hst)
      · have hns := hm.2.2.2.2.2.mp ha1
        rcases hfin4 a₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hbot ha2)
        · exact False.elim (hns (hm.2.2.2.1.mp ha2).1)
        · exact False.elim (hns (hm.2.2.2.2.1.mp ha2).1)
        · rfl
    · rcases hfin4 a₁ with rfl | rfl | rfl | rfl
      · exact False.elim (hbot ha1)
      · exact False.elim (hbot ha1)
      · rcases hfin4 a₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hbot ha2)
        · exact False.elim (hbot ha2)
        · rfl
        · exact False.elim (hbot ha2)
      · exact False.elim (hbot ha1)
    · rcases hfin4 a₁ with rfl | rfl | rfl | rfl
      · exact False.elim (hbot ha1)
      · exact False.elim (hbot ha1)
      · exact False.elim (hbot ha1)
      · rcases hfin4 a₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hbot ha2)
        · exact False.elim (hbot ha2)
        · exact False.elim (hbot ha2)
        · rfl
  exact hmain q q₁ q₂ h1 h2

private lemma pcpFinKSLA_isTotal {k : ℕ} (hk : 1 ≤ k) (P : List (Domino Bool)) :
    ((pcpFinKSLA P).toKSLA (arithTheory hk)).IsTotal := by
  rw [KSLA.isTotal_iff]
  intro q b
  have hm := models_pcpDelta_iff hk P b
  fin_cases q
  · by_cases h1 : ArithAtom.prevZero.eval hk b = true ∧
        ∃ i : Fin P.length,
          (ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
            (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)).eval hk b = true
    · by_cases h2 : ArithAtom.curEq.eval hk b = true
      · exact ⟨2, by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.1.mpr ⟨h1.1, h1.2, h2⟩⟩
      · exact ⟨1, by rw [pcpFinKSLA_toKSLA_delta]; exact hm.1.mpr ⟨h1.1, h1.2, h2⟩⟩
    · refine ⟨3, by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.2.1.mpr (by tauto)⟩
  · by_cases h1 : ∃ i : Fin P.length,
        (ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
          (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)).eval hk b = true
    · by_cases h2 : ArithAtom.curEq.eval hk b = true
      · exact ⟨2, by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.2.2.2.1.mpr ⟨h1, h2⟩⟩
      · exact ⟨1, by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.2.2.1.mpr ⟨h1, h2⟩⟩
    · exact ⟨3, by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.2.2.2.2.mpr h1⟩
  · exact ⟨2, by
      rw [pcpFinKSLA_toKSLA_delta]
      change (arithTheory hk).models b [[]]
      rw [← arithTheory_top hk]
      exact (arithTheory hk).models_top b⟩
  · exact ⟨3, by
      rw [pcpFinKSLA_toKSLA_delta]
      change (arithTheory hk).models b [[]]
      rw [← arithTheory_top hk]
      exact (arithTheory hk).models_top b⟩

/-- Exact reduction equivalence: a binary PCP instance `P` is solvable if and only if
`pcpFinKSLA P` has a non-empty language under `arithTheory hk`. -/
theorem solvable_iff_pcpFinKSLA_langNonempty {k : ℕ} (hk : 1 ≤ k) (P : List (Domino Bool)) :
    Solvable P ↔ (pcpFinKSLA P).LangNonempty (arithTheory hk) := by
  let M := (pcpFinKSLA P).toKSLA (arithTheory hk)
  have hdet := pcpFinKSLA_isDeterministic hk P
  have htot := pcpFinKSLA_isTotal hk P
  rw [solvable_iff_exists_indices, FinKSLA.langNonempty_iff, KSLA.langNonempty_iff]
  constructor
  · rintro ⟨is, hne, hsol⟩
    have his_pos : 1 ≤ is.length := List.length_pos_iff.mpr hne
    let valAt : ℕ → ℕ × ℕ × ℕ := fun pos ↦
      if pos < k then (0, 0, 0)
      else
        let r := pos - k
        if hr : r < is.length then
          let pref := (is.take (r + 1)).map P.get
          (encBits (tops pref), encBits (bottoms pref), (is[r]'hr).val)
        else (0, 0, 0)
    let w : List (ℕ × ℕ × ℕ) := List.ofFn fun i : Fin (k + is.length) ↦ valAt i.val
    refine ⟨w, ?_⟩
    rw [KSLA.mem_language_iff]
    refine ⟨2, (pcpFinKSLA_toKSLA_mem_final hk P 2).mpr rfl, by simp [w]; omega, ?_⟩
    rw [M.reachable_iff_runBlocks hdet htot, pcpFinKSLA_toKSLA_init]
    have hbl_len : (blockList k w).length = is.length := by
      rw [length_blockList]; simp [w]
    have hstep_at : ∀ (r : ℕ) (hr : r < is.length),
        let b := (blockList k w)[r]'(by omega)
        (ArithAtom.stepAff (is[r]'hr).val
          (pow2Len P[(is[r]'hr).val].top) (encBits P[(is[r]'hr).val].top)
          (pow2Len P[(is[r]'hr).val].bottom) (encBits P[(is[r]'hr).val].bottom)).eval hk b =
          true := by
      intro r hr b
      rw [eval_stepAff_iff]
      have hcur : b (Fin.last k) = valAt (k + r) := by
        simp only [b]
        rw [getElem_blockList]
        simp [w, Fin.last, Nat.add_comm]
      have hprev : b ⟨k - 1, by omega⟩ = valAt (r + k - 1) := by
        simp only [b]
        rw [getElem_blockList]
        simp only [w, List.getElem_ofFn]
        congr 1; omega
      have hcur_val : valAt (k + r) =
          (encBits (tops ((is.take (r + 1)).map P.get)),
           encBits (bottoms ((is.take (r + 1)).map P.get)),
           (is[r]'hr).val) := by
        simp only [valAt, show ¬ (k + r < k) by omega, ↓reduceIte,
          show k + r - k = r by omega, hr, ↓reduceDIte]
      rw [hcur, hcur_val, hprev]
      refine ⟨rfl, ?_, ?_⟩
      · cases r with
        | zero =>
          have hprev0 : valAt (0 + k - 1) = (0, 0, 0) := by
            simp only [valAt, show 0 + k - 1 < k by omega, ↓reduceIte]
          rw [hprev0]
          have htake : is.take 1 = [is[0]'hr] := by
            apply List.ext_getElem
            · simp; omega
            · intro j h₁ h₂
              have hj : j = 0 := by simp at h₂; omega
              subst hj; simp
          simp [htake, tops_cons, tops_nil]
        | succ r =>
          have hge : ¬ (r + 1 + k - 1 < k) := by omega
          have hr' : r < is.length := by omega
          have hsub : r + 1 + k - 1 - k = r := by omega
          simp only [valAt, hge, ↓reduceIte, hsub, hr', ↓reduceDIte]
          have htake : is.take (r + 1 + 1) = is.take (r + 1) ++ [is[r + 1]'hr] := by
            rw [List.take_succ_eq_append_getElem hr]
          rw [htake, List.map_append, List.map_singleton, tops_append, tops_cons, tops_nil,
            List.append_nil, encBits_append]
          rfl
      · cases r with
        | zero =>
          have hprev0 : valAt (0 + k - 1) = (0, 0, 0) := by
            simp only [valAt, show 0 + k - 1 < k by omega, ↓reduceIte]
          rw [hprev0]
          have htake : is.take 1 = [is[0]'hr] := by
            apply List.ext_getElem
            · simp; omega
            · intro j h₁ h₂
              have hj : j = 0 := by simp at h₂; omega
              subst hj; simp
          simp [htake, bottoms_cons, bottoms_nil]
        | succ r =>
          have hge : ¬ (r + 1 + k - 1 < k) := by omega
          have hr' : r < is.length := by omega
          have hsub : r + 1 + k - 1 - k = r := by omega
          simp only [valAt, hge, ↓reduceIte, hsub, hr', ↓reduceDIte]
          have htake : is.take (r + 1 + 1) = is.take (r + 1) ++ [is[r + 1]'hr] := by
            rw [List.take_succ_eq_append_getElem hr]
          rw [htake, List.map_append, List.map_singleton, bottoms_append, bottoms_cons, bottoms_nil,
            List.append_nil, encBits_append]
          rfl
    have hpz0 : ArithAtom.prevZero.eval hk ((blockList k w)[0]'(by omega)) = true := by
      rw [eval_prevZero_iff, getElem_blockList]
      have h0 : w[0 + (k - 1)]'(by simp [w]; omega) = (0, 0, 0) := by
        simp only [w, List.getElem_ofFn, valAt, show 0 + (k - 1) < k by omega, ↓reduceIte]
      rw [h0]
      exact ⟨rfl, rfl⟩
    have hce_last : ArithAtom.curEq.eval hk ((blockList k w)[is.length - 1]'(by omega)) = true := by
      rw [eval_curEq_iff, getElem_blockList]
      have hge : ¬ (is.length - 1 + k < k) := by omega
      have hsub : is.length - 1 + k - k = is.length - 1 := by omega
      have hlt : is.length - 1 < is.length := by omega
      have htake : is.take (is.length - 1 + 1) = is := by
        rw [show is.length - 1 + 1 = is.length by omega, List.take_length]
      have hlast : w[is.length - 1 + (Fin.last k).val]'(by simp [w, Fin.last]; omega) =
          (encBits (tops (is.map P.get)), encBits (bottoms (is.map P.get)),
            (is[is.length - 1]'hlt).val) := by
        simp only [w, List.getElem_ofFn, Fin.val_last, valAt, hge, ↓reduceIte, hsub, hlt,
          ↓reduceDIte, htake]
      rw [hlast, hsol]
    have hgood : ∀ (r : ℕ) (hr : 1 ≤ r) (hrle : r ≤ is.length),
        M.runBlocks htot 0 ((blockList k w).take r) = 1 ∨
        M.runBlocks htot 0 ((blockList k w).take r) = 2 := by
      intro r hr hrle
      induction r with
      | zero => omega
      | succ r ih =>
        rw [List.take_succ_eq_append_getElem (by omega), M.runBlocks_append,
          KSLA.runBlocks_cons, KSLA.runBlocks_nil]
        let b := (blockList k w)[r]'(by omega)
        have hst : ∃ i : Fin P.length,
            (ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
              (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)).eval hk b = true :=
          ⟨is[r]'(by omega), hstep_at r (by omega)⟩
        have hm := models_pcpDelta_iff hk P b
        cases r with
        | zero =>
          rw [List.take_zero, KSLA.runBlocks_nil]
          by_cases hce : ArithAtom.curEq.eval hk b = true
          · right
            exact (M.step_eq_iff hdet htot 0 2 b).mpr
              (by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.1.mpr ⟨hpz0, hst, hce⟩)
          · left
            exact (M.step_eq_iff hdet htot 0 1 b).mpr
              (by rw [pcpFinKSLA_toKSLA_delta]; exact hm.1.mpr ⟨hpz0, hst, hce⟩)
        | succ r =>
          rcases ih (by omega) (by omega) with h1 | h2
          · rw [h1]
            by_cases hce : ArithAtom.curEq.eval hk b = true
            · right
              exact (M.step_eq_iff hdet htot 1 2 b).mpr
                (by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.2.2.2.1.mpr ⟨hst, hce⟩)
            · left
              exact (M.step_eq_iff hdet htot 1 1 b).mpr
                (by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.2.2.1.mpr ⟨hst, hce⟩)
          · rw [h2]
            right
            exact (M.step_eq_iff hdet htot 2 2 b).mpr (by
              rw [pcpFinKSLA_toKSLA_delta]
              change (arithTheory hk).models b [[]]
              rw [← arithTheory_top hk]
              exact (arithTheory hk).models_top b)
    have htake_all : (blockList k w).take is.length = blockList k w := by
      rw [← hbl_len, List.take_length]
    rw [← htake_all]
    have hsplit : is.length = (is.length - 1) + 1 := by omega
    rw [hsplit, List.take_succ_eq_append_getElem (by omega), M.runBlocks_append,
      KSLA.runBlocks_cons, KSLA.runBlocks_nil]
    let blast := (blockList k w)[is.length - 1]'(by omega)
    have hst_last : ∃ i : Fin P.length,
        (ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
          (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)).eval hk blast = true :=
      ⟨is[is.length - 1]'(by omega), hstep_at (is.length - 1) (by omega)⟩
    have hm := models_pcpDelta_iff hk P blast
    by_cases h1 : is.length = 1
    · have h0 : is.length - 1 = 0 := by omega
      have htake0 : (blockList k w).take (is.length - 1) = [] := by
        rw [h0, List.take_zero]
      rw [htake0, KSLA.runBlocks_nil]
      have hpz' : ArithAtom.prevZero.eval hk blast = true := by simpa [blast, h0] using hpz0
      exact (M.step_eq_iff hdet htot 0 2 blast).mpr
        (by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.1.mpr ⟨hpz', hst_last, hce_last⟩)
    · rcases hgood (is.length - 1) (by omega) (by omega) with hq1 | hq2
      · rw [hq1]
        exact (M.step_eq_iff hdet htot 1 2 blast).mpr
          (by rw [pcpFinKSLA_toKSLA_delta]; exact hm.2.2.2.2.1.mpr ⟨hst_last, hce_last⟩)
      · rw [hq2]
        exact (M.step_eq_iff hdet htot 2 2 blast).mpr (by
          rw [pcpFinKSLA_toKSLA_delta]
          change (arithTheory hk).models blast [[]]
          rw [← arithTheory_top hk]
          exact (arithTheory hk).models_top blast)
  · -- Backward direction: accepting word of `M` yields a PCP solution.
    rintro ⟨w, hw⟩
    rw [KSLA.mem_language_iff] at hw
    rcases hw with ⟨qf, hqf, hlen, hreach⟩
    rw [pcpFinKSLA_toKSLA_mem_final hk P qf] at hqf
    subst hqf
    rw [pcpFinKSLA_toKSLA_init, M.reachable_iff_exists_seq] at hreach
    rcases hreach with ⟨seq, hseq0, hseqlast, hseqstep⟩
    have hbl_pos : 0 < (blockList k w).length := by rw [length_blockList]; omega
    -- Find the first index `r` where `seq r = 2`.
    have hex2 : ∃ r : ℕ, ∃ hr : r ≤ (blockList k w).length, seq ⟨r, by omega⟩ = 2 :=
      ⟨(blockList k w).length, le_rfl, hseqlast⟩
    let r := Nat.find hex2
    have hr_spec : ∃ hr : r ≤ (blockList k w).length, seq ⟨r, by omega⟩ = 2 :=
      Nat.find_spec hex2
    rcases hr_spec with ⟨hr_le, hseq_r⟩
    have hr_min : ∀ j < r, ∀ hj : j ≤ (blockList k w).length, seq ⟨j, by omega⟩ ≠ 2 := by
      intro j hlt hj heq
      exact Nat.find_min hex2 hlt ⟨hj, heq⟩
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have : seq 0 = 2 := by simpa [hr0] using hseq_r
      rw [hseq0] at this
      have hval : (0 : ℕ) = 2 := congrArg Fin.val this
      omega
    -- `seq` never enters `3` before `r` (since `3` is a sink) and never returns to `0`.
    have hno3 : ∀ j (hj : j ≤ r), seq ⟨j, by omega⟩ ≠ 3 := by
      intro j hj h3
      have hstay3 : ∀ d (hd : j + d ≤ (blockList k w).length), seq ⟨j + d, by omega⟩ = 3 := by
        intro d
        induction d with
        | zero => intro _; exact h3
        | succ d ihd =>
          intro hd
          let idx : Fin (blockList k w).length := ⟨j + d, by omega⟩
          have hst := hseqstep idx
          rw [pcpFinKSLA_toKSLA_delta] at hst
          have hc : seq idx.castSucc = 3 := ihd (by omega)
          have hsuc : idx.succ = ⟨j + (d + 1), by omega⟩ := by ext; simp [idx]; omega
          rw [hc, hsuc] at hst
          have hbot : ∀ {b : Fin (k + 1) → ℕ × ℕ × ℕ}, ¬ (arithTheory hk).models b [] := by
            intro b h; rw [← arithTheory_bot hk] at h; exact (arithTheory hk).models_bot b h
          generalize hq : seq ⟨j + (d + 1), by omega⟩ = q at hst ⊢
          rcases q with ⟨vq, hvq⟩
          change vq < 4 at hvq
          interval_cases vq
          · exact False.elim (hbot hst)
          · exact False.elim (hbot hst)
          · exact False.elim (hbot hst)
          · rfl
      have h3r := hstay3 (r - j) (by omega)
      have heq : (⟨j + (r - j), by omega⟩ : Fin ((blockList k w).length + 1)) = ⟨r, by omega⟩ := by
        ext; simp; omega
      rw [heq, hseq_r] at h3r
      have hval : (2 : ℕ) = 3 := congrArg Fin.val h3r
      omega
    have hmid1 : ∀ j (hj1 : 1 ≤ j) (hjr : j < r), seq ⟨j, by omega⟩ = 1 := by
      intro j hj1 hjr
      have hne2 := hr_min j hjr (by omega)
      have hne3 := hno3 j (by omega)
      have hne0 : seq ⟨j, by omega⟩ ≠ 0 := by
        let idx : Fin (blockList k w).length := ⟨j - 1, by omega⟩
        have hst := hseqstep idx
        rw [pcpFinKSLA_toKSLA_delta] at hst
        intro h0
        have hsuc : idx.succ = ⟨j, by omega⟩ := by ext; simp [idx]; omega
        rw [hsuc, h0] at hst
        have hbot : ∀ {b : Fin (k + 1) → ℕ × ℕ × ℕ}, ¬ (arithTheory hk).models b [] := by
          intro b h; rw [← arithTheory_bot hk] at h; exact (arithTheory hk).models_bot b h
        generalize hprev : seq idx.castSucc = q at hst
        rcases q with ⟨vq, hvq⟩
        change vq < 4 at hvq
        interval_cases vq <;> exact False.elim (hbot hst)
      generalize hq : seq ⟨j, by omega⟩ = q at hne0 hne2 hne3 ⊢
      rcases q with ⟨vq, hvq⟩
      change vq < 4 at hvq
      interval_cases vq
      · exact False.elim (hne0 rfl)
      · rfl
      · exact False.elim (hne2 rfl)
      · exact False.elim (hne3 rfl)
    -- Extract the domino index at each step `j < r`.
    have hstep_dom : ∀ j (hj : j < r),
        ∃ i : Fin P.length,
          (ArithAtom.stepAff i.val (pow2Len P[i.val].top) (encBits P[i.val].top)
            (pow2Len P[i.val].bottom) (encBits P[i.val].bottom)).eval hk
            ((blockList k w)[j]'(by omega)) = true := by
      intro j hj
      let idx : Fin (blockList k w).length := ⟨j, by omega⟩
      have hst := hseqstep idx
      rw [pcpFinKSLA_toKSLA_delta] at hst
      have hm := models_pcpDelta_iff hk P ((blockList k w)[j]'(by omega))
      by_cases hj0 : j = 0
      · subst hj0
        have hcs : idx.castSucc = 0 := rfl
        rw [hcs, hseq0] at hst
        by_cases hr1 : r = 1
        · have hsuc : idx.succ = ⟨r, by omega⟩ := by ext; simp [idx, hr1]
          rw [hsuc, hseq_r] at hst
          exact (hm.2.1.mp hst).2.1
        · have hsuc : idx.succ = ⟨1, by omega⟩ := by ext; simp [idx]
          rw [hsuc, hmid1 1 le_rfl (by omega)] at hst
          exact (hm.1.mp hst).2.1
      · have hcs : seq idx.castSucc = 1 := hmid1 j (by omega) hj
        rw [hcs] at hst
        by_cases hlast : j + 1 = r
        · have hsuc : idx.succ = ⟨r, by omega⟩ := by ext; simp [idx, hlast]
          rw [hsuc, hseq_r] at hst
          exact (hm.2.2.2.2.1.mp hst).1
        · have hsuc : idx.succ = ⟨j + 1, by omega⟩ := by ext; simp [idx]
          rw [hsuc, hmid1 (j + 1) (by omega) (by omega)] at hst
          exact (hm.2.2.2.1.mp hst).1
    have hpz0 : ArithAtom.prevZero.eval hk ((blockList k w)[0]'(by omega)) = true := by
      let idx : Fin (blockList k w).length := ⟨0, by omega⟩
      have hst := hseqstep idx
      rw [pcpFinKSLA_toKSLA_delta] at hst
      have hcs : idx.castSucc = 0 := rfl
      rw [hcs, hseq0] at hst
      have hm := models_pcpDelta_iff hk P ((blockList k w)[0]'(by omega))
      by_cases hr1 : r = 1
      · have hsuc : idx.succ = ⟨r, by omega⟩ := by ext; simp [idx, hr1]
        rw [hsuc, hseq_r] at hst
        exact (hm.2.1.mp hst).1
      · have hsuc : idx.succ = ⟨1, by omega⟩ := by ext; simp [idx]
        rw [hsuc, hmid1 1 le_rfl (by omega)] at hst
        exact (hm.1.mp hst).1
    have hce_last : ArithAtom.curEq.eval hk ((blockList k w)[r - 1]'(by omega)) = true := by
      let idx : Fin (blockList k w).length := ⟨r - 1, by omega⟩
      have hst := hseqstep idx
      rw [pcpFinKSLA_toKSLA_delta] at hst
      have hsuc : idx.succ = ⟨r, by omega⟩ := by ext; simp [idx]; omega
      rw [hsuc, hseq_r] at hst
      have hm := models_pcpDelta_iff hk P ((blockList k w)[r - 1]'(by omega))
      by_cases hr1 : r = 1
      · have hcs : idx.castSucc = 0 := by ext; simp [idx, hr1]
        rw [hcs, hseq0] at hst
        exact (hm.2.1.mp hst).2.2
      · have hcs : seq idx.castSucc = 1 := hmid1 (r - 1) (by omega) (by omega)
        rw [hcs] at hst
        exact (hm.2.2.2.2.1.mp hst).2
    let domAt : Fin r → Fin P.length := fun j ↦ Classical.choose (hstep_dom j.val j.isLt)
    have hdomAt : ∀ j : Fin r,
        (ArithAtom.stepAff (domAt j).val
          (pow2Len P[(domAt j).val].top) (encBits P[(domAt j).val].top)
          (pow2Len P[(domAt j).val].bottom) (encBits P[(domAt j).val].bottom)).eval hk
          ((blockList k w)[j.val]'(by omega)) = true :=
      fun j ↦ Classical.choose_spec (hstep_dom j.val j.isLt)
    let is : List (Fin P.length) := List.ofFn domAt
    have hcodes : ∀ (j : ℕ) (hj : j < r),
        (w[k + j]'(by rw [length_blockList] at hr_le; omega)).1 =
          encBits (tops ((is.take (j + 1)).map P.get)) ∧
        (w[k + j]'(by rw [length_blockList] at hr_le; omega)).2.1 =
          encBits (bottoms ((is.take (j + 1)).map P.get)) := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hst0 := hdomAt ⟨0, hj⟩
        rw [eval_stepAff_iff] at hst0
        rw [eval_prevZero_iff] at hpz0
        have hcur : ((blockList k w)[0]'(by omega)) (Fin.last k) =
            w[k + 0]'(by rw [length_blockList] at hr_le; omega) := by
          rw [getElem_blockList]; congr 1; simp [Fin.last]
        have htake1 : is.take 1 = [domAt ⟨0, hj⟩] := by
          apply List.ext_getElem
          · simp [is]; omega
          · intro t h₁ h₂
            have ht : t = 0 := by simp at h₂; omega
            subst ht; simp [is]
        rw [hcur] at hst0
        rw [hpz0.1, hpz0.2, Nat.mul_zero, Nat.zero_add] at hst0
        refine ⟨?_, ?_⟩
        · rw [hst0.2.1, htake1]; simp [tops_cons, tops_nil]
        · rw [hst0.2.2, htake1]; simp [bottoms_cons, bottoms_nil]
      | succ j ihj =>
        intro hj
        have hprev_codes := ihj (by omega)
        have hstj := hdomAt ⟨j + 1, hj⟩
        rw [eval_stepAff_iff] at hstj
        have hcur : ((blockList k w)[j + 1]'(by omega)) (Fin.last k) =
            w[k + (j + 1)]'(by rw [length_blockList] at hr_le; omega) := by
          rw [getElem_blockList]; congr 1; simp [Fin.last]; omega
        have hprev : ((blockList k w)[j + 1]'(by omega)) ⟨k - 1, by omega⟩ =
            w[k + j]'(by rw [length_blockList] at hr_le; omega) := by
          rw [getElem_blockList]; congr 1; dsimp only; omega
        rw [hcur, hprev, hprev_codes.1, hprev_codes.2] at hstj
        have htake : is.take (j + 1 + 1) = is.take (j + 1) ++ [domAt ⟨j + 1, hj⟩] := by
          have hj_is : j + 1 < is.length := by simpa [is] using hj
          rw [List.take_succ_eq_append_getElem hj_is]
          simp [is]
        rw [htake, List.map_append, List.map_singleton, tops_append, tops_cons, tops_nil,
          bottoms_append, bottoms_cons, bottoms_nil, List.append_nil, List.append_nil,
          encBits_append, encBits_append]
        exact ⟨hstj.2.1, hstj.2.2⟩
    refine ⟨is, by simp [is]; omega, ?_⟩
    apply encBits_injective
    have hlast_codes := hcodes (r - 1) (by omega)
    have htake_all : is.take (r - 1 + 1) = is := by
      have : r - 1 + 1 = is.length := by simp [is]; omega
      rw [this, List.take_length]
    rw [htake_all] at hlast_codes
    rw [eval_curEq_iff, getElem_blockList] at hce_last
    have hidx : r - 1 + k = k + (r - 1) := by omega
    have hce' : (w[k + (r - 1)]'(by rw [length_blockList] at hr_le; omega)).1 =
        (w[k + (r - 1)]'(by rw [length_blockList] at hr_le; omega)).2.1 := by
      simpa [Fin.val_last, hidx] using hce_last
    rw [← hlast_codes.1, ← hlast_codes.2]
    exact hce'

end PCPReduction

/-! ### Undecidability Theorems (Theorem 1 & Section 6 Bounded Memory) -/

section MainTheorems

open Cslib.PostCorrespondence

/-- **Theorem 1 (part 1, `main.tex:515-518`)**: Checking language non-emptiness of finite
`k`-SLAs is undecidable for every lookback `k ≥ 1`. -/
theorem not_computablePred_ksla_nonempty {k : ℕ} (hk : 1 ≤ k) :
    ¬ ComputablePred (FinKSLA.LangNonempty (arithTheory hk)) := by
  intro hcomp
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀
      FinKSLA.LangNonempty (arithTheory hk) :=
    ⟨pcpFinKSLA, primrec_pcpFinKSLA.to_comp, solvable_iff_pcpFinKSLA_langNonempty hk⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hcomp)

private lemma computable_list_map {γ σ : Type*} [Primcodable γ] [Primcodable σ]
    {g : γ → σ} (hg : Computable g) : Computable (List.map g) := by
  let step : List γ → ℕ × List σ → List σ := fun l p ↦
    match l[p.1]? with
    | none => p.2
    | some x => p.2 ++ [g x]
  have hstep : Computable₂ step := by
    have ho : Computable fun x : List γ × ℕ × List σ ↦ x.1[x.2.1]? :=
      Computable.list_getElem?.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hnone : Computable fun x : List γ × ℕ × List σ ↦ x.2.2 :=
      Computable.snd.comp Computable.snd
    have hsome : Computable₂ fun (x : List γ × ℕ × List σ) (a : γ) ↦ x.2.2 ++ [g a] :=
      (Computable.list_concat.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (hg.comp Computable.snd)).to₂
    exact (Computable.option_casesOn ho hnone hsome).of_eq fun x ↦ by
      cases hx : x.1[x.2.1]? <;> simp [step, hx]
  have hrec : Computable fun l : List γ ↦
      Nat.rec (motive := fun _ ↦ List σ) [] (fun i acc ↦ step l (i, acc)) l.length :=
    Computable.nat_rec Computable.list_length (Computable.const []) hstep
  have htake : ∀ (l : List γ) (n : ℕ), n ≤ l.length →
      Nat.rec (motive := fun _ ↦ List σ) [] (fun i acc ↦ step l (i, acc)) n =
        (l.take n).map g := by
    intro l n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : n < l.length := by omega
      simp only [ih (by omega), step, List.getElem?_eq_getElem hlt, List.take_add_one,
        Option.toList_some, List.map_append, List.map_singleton]
  exact hrec.of_eq fun l ↦ by simpa using htake l l.length le_rfl

/-- **Sharpness of `1 ≤ k` in Theorem 1**: Checking language non-emptiness of finite `0`-SLAs is
computable (decidable) over any alphabet theory whose guard satisfiability predicate
`𝒜.Satisfiable` is computable. -/
theorem computablePred_ksla_zero_langNonempty {α Ψ : Type*} [Primcodable Ψ]
    (𝒜 : AlphabetTheory α (Fin (0 + 1)) Ψ) (h_sat : ComputablePred 𝒜.Satisfiable) :
    ComputablePred (FinKSLA.LangNonempty (k := 0) 𝒜) := by
  obtain ⟨sat, hsat_comp, hsat_eq⟩ := ComputablePred.computable_iff.mp h_sat
  have hsat_iff : ∀ ψ, sat ψ = true ↔ 𝒜.Satisfiable ψ := by
    intro ψ
    have := congrFun hsat_eq ψ
    simpa using this.symm
  have hfin : Computable (finKSLAEquiv Ψ) := (Primrec.of_equiv (e := finKSLAEquiv Ψ)).to_comp
  have hns : Computable fun M : FinKSLA Ψ ↦ M.numStates :=
    (Computable.fst.comp hfin).of_eq fun M ↦ by simp [finKSLAEquiv_apply]
  have hinit : Computable fun M : FinKSLA Ψ ↦ M.init :=
    (Computable.fst.comp (Computable.snd.comp hfin)).of_eq fun M ↦ by simp [finKSLAEquiv_apply]
  have hfinl : Computable fun M : FinKSLA Ψ ↦ M.final :=
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hfin))).of_eq fun M ↦ by
      simp [finKSLAEquiv_apply]
  have hdelta : Computable fun M : FinKSLA Ψ ↦ M.delta :=
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hfin))).of_eq fun M ↦ by
      simp [finKSLAEquiv_apply]
  have hmap : Computable fun M : FinKSLA Ψ ↦ M.delta.map (List.map sat) :=
    (computable_list_map (computable_list_map hsat_comp)).comp hdelta
  have hprep : Computable fun M : FinKSLA Ψ ↦
      (M.numStates, M.init, M.final, sat 𝒜.bot, M.delta.map (List.map sat)) :=
    Computable.pair hns (Computable.pair hinit
      (Computable.pair hfinl (Computable.pair (Computable.const (sat 𝒜.bot)) hmap)))
  refine ComputablePred.computable_iff.mpr ⟨_, primrec_zeroReachBool.to_comp.comp hprep, ?_⟩
  ext M
  exact (zeroReachBool_iff 𝒜 sat hsat_iff M).symm

/-- Computable translation of a binary PCP instance into an equivalent S-MSO sentence. -/
def pcpSMSO (P : List (Domino Bool)) : SMSOSentence ArithGuard :=
  kslaFinToSMSO (r := 4) 0 (fun q ↦ decide (q = 2)) (pcpDelta P)

private lemma primrec_pcpSMSO : Primrec pcpSMSO := by
  let φ₀ : SMSOSentence (Fin 4 × Fin 4) :=
    kslaFinToSMSO (r := 4) 0 (fun q ↦ decide (q = 2)) fun q₁ q₂ ↦ (q₁, q₂)
  have heq : ∀ P, pcpSMSO P =
      SMSOFormula.mapGuard (fun p : Fin 4 × Fin 4 ↦ pcpDelta P p.1 p.2) φ₀ := fun P ↦
    kslaFinToSMSO_eq_mapGuard (fun p : Fin 4 × Fin 4 ↦ pcpDelta P p.1 p.2)
      0 (fun q ↦ decide (q = 2)) (fun q₁ q₂ ↦ (q₁, q₂))
  apply primrec_to_smsoFormula_of_rpn
  have hdelta2 : Primrec₂ (fun (P : List (Domino Bool)) (p : Fin 4 × Fin 4) ↦
      pcpDelta P p.1 p.2) := by
    have hfin : Primrec₂ (fun (q₁ : Fin 4) (q₂P : Fin 4 × List (Domino Bool)) ↦
        pcpDelta q₂P.2 q₁ q₂P.1) := by
      rw [Primrec.fin_curry₁]
      intro q₁
      exact (Primrec.fin_curry₁.mpr fun q₂ ↦ primrec_pcpDelta q₁ q₂)
    exact (hfin.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun _ ↦ rfl
  have hlist : Primrec (fun P ↦ (smsoToRPN φ₀).map
      (SMSOToken.mapGuard (fun p : Fin 4 × Fin 4 ↦ pcpDelta P p.1 p.2))) :=
    Primrec.list_map (Primrec.const (smsoToRPN φ₀)) (primrec₂_smsoToken_mapGuard hdelta2)
  exact hlist.of_eq fun P ↦ by
    rw [heq P, smsoToRPN_mapGuard]

/-- **Theorem 1 (part 2, `main.tex:515-518`)**: Checking satisfiability of S-MSO sentences is
undecidable for every lookback `k ≥ 1`. -/
theorem not_computablePred_smso_satisfiable {k : ℕ} (hk : 1 ≤ k) :
    ¬ ComputablePred (SMSOSentence.Satisfiable (arithTheory hk)) := by
  intro hcomp
  have hiff : ∀ P : List (Domino Bool),
      Solvable P ↔ SMSOSentence.Satisfiable (arithTheory hk) (pcpSMSO P) := by
    intro P
    rw [solvable_iff_pcpFinKSLA_langNonempty hk P, FinKSLA.langNonempty_iff, KSLA.langNonempty_iff,
      SMSOSentence.satisfiable_iff]
    let M := (pcpFinKSLA P).toKSLA (arithTheory hk)
    have hlang : SMSOSentence.language (arithTheory hk) (pcpSMSO P) = M.language := by
      have hfin : ∀ q : Fin ((pcpFinKSLA P).numStates + 1),
          decide (q = 2) = true ↔ q ∈ M.final := fun q ↦ by
        rw [pcpFinKSLA_toKSLA_mem_final hk P q, decide_eq_true_eq]
      have h := language_kslaFinToSMSO M (fun q ↦ decide (q = 2)) hfin
      have hdelta : M.delta = pcpDelta P := funext fun q₁ ↦ funext fun q₂ ↦
        pcpFinKSLA_toKSLA_delta hk P q₁ q₂
      have hinit : M.init = 0 := pcpFinKSLA_toKSLA_init hk P
      rw [hinit, hdelta] at h
      exact h
    rw [hlang]
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀
      SMSOSentence.Satisfiable (arithTheory hk) :=
    ⟨pcpSMSO, primrec_pcpSMSO.to_comp, hiff⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hcomp)

/-- 1-state universal `FinKSLA ArithGuard` accepting every word of length `≥ k + 1`. -/
def univFinKSLA : FinKSLA ArithGuard where
  numStates := 0
  init := 0
  final := [0]
  delta := [[[[]]]]

/-- Finite window system `(univFinKSLA, pcpFinKSLA P, univFinKSLA)` reducing PCP solvability
to failure of `BoundedMemory`. -/
def pcpWindowSystem (P : List (Domino Bool)) : FinWindowSystem ArithGuard :=
  ⟨univFinKSLA, pcpFinKSLA P, univFinKSLA⟩

private lemma primrec_pcpWindowSystem : Primrec pcpWindowSystem := by
  rw [← Primrec.of_equiv_iff (e := finWindowSystemEquiv ArithGuard)]
  exact (Primrec.pair (Primrec.const univFinKSLA)
    (Primrec.pair primrec_pcpFinKSLA (Primrec.const univFinKSLA))).of_eq fun P ↦
    (finWindowSystemEquiv_apply (pcpWindowSystem P)).symm

private lemma univFinKSLA_state_eq (q₁ q₂ : Fin (univFinKSLA.numStates + 1)) : q₁ = q₂ := by
  have h1 := q₁.isLt
  have h2 := q₂.isLt
  change q₁.val < 1 at h1
  change q₂.val < 1 at h2
  exact Fin.ext (by omega)

private lemma univFinKSLA_mem_final {k : ℕ} (hk : 1 ≤ k)
    (q : Fin (univFinKSLA.numStates + 1)) :
    q ∈ (univFinKSLA.toKSLA (arithTheory hk)).final := by
  have hq : q.val = 0 := by
    have hlt := q.isLt
    change q.val < 1 at hlt
    omega
  change q.val ∈ [0]
  rw [List.mem_singleton]
  exact hq

private lemma univFinKSLA_isDeterministic {k : ℕ} (hk : 1 ≤ k) :
    (univFinKSLA.toKSLA (arithTheory hk)).IsDeterministic := by
  rw [KSLA.isDeterministic_iff]
  intro _ q₁ q₂ _ _ _
  exact univFinKSLA_state_eq q₁ q₂

private lemma univFinKSLA_isTotal {k : ℕ} (hk : 1 ≤ k) :
    (univFinKSLA.toKSLA (arithTheory hk)).IsTotal := by
  rw [KSLA.isTotal_iff]
  intro q b
  have hq : q = 0 := univFinKSLA_state_eq q 0
  subst hq
  refine ⟨0, ?_⟩
  change (arithTheory hk).models b [[]]
  rw [← arithTheory_top hk]
  exact (arithTheory hk).models_top b

private lemma univFinKSLA_isInputSpecifier {k : ℕ} (hk : 1 ≤ k) :
    (univFinKSLA.toKSLA (arithTheory hk)).IsInputSpecifier := by
  refine ⟨univFinKSLA_isDeterministic hk, univFinKSLA_isTotal hk,
    univFinKSLA_mem_final hk _, ?_⟩
  intro q _ hq
  exact False.elim (hq (univFinKSLA_mem_final hk q))

/-- **Section 6 Bounded-Memory Undecidability (`main.tex:1117`)**: Checking whether a finite
deterministic total window system `(S, PA, WA)` operates within `BoundedMemory` is undecidable
for every lookback `k ≥ 1`. -/
theorem not_computablePred_boundedMemory {k : ℕ} (hk : 1 ≤ k) :
    ¬ ComputablePred (FinWindowSystem.HasBoundedMemory (arithTheory hk)) := by
  intro hcomp
  have hcomp_neg : ComputablePred (fun sys : FinWindowSystem ArithGuard ↦
      ¬ sys.HasBoundedMemory (arithTheory hk)) := hcomp.not
  have hiff : ∀ P : List (Domino Bool),
      Solvable P ↔ ¬ (pcpWindowSystem P).HasBoundedMemory (arithTheory hk) := by
    intro P
    let 𝒜 := arithTheory hk
    let S := univFinKSLA.toKSLA 𝒜
    let PA := (pcpFinKSLA P).toKSLA 𝒜
    let WA := univFinKSLA.toKSLA 𝒜
    have hS : S.IsInputSpecifier := univFinKSLA_isInputSpecifier hk
    have hPA_det : PA.IsDeterministic := pcpFinKSLA_isDeterministic hk P
    have hPA_tot : PA.IsTotal := pcpFinKSLA_isTotal hk P
    have hWA_det : WA.IsDeterministic := univFinKSLA_isDeterministic hk
    have hWA_tot : WA.IsTotal := univFinKSLA_isTotal hk
    have hbm_iff : (pcpWindowSystem P).HasBoundedMemory 𝒜 ↔
        BoundedMemory S PA hPA_tot WA hWA_tot := by
      rw [FinWindowSystem.hasBoundedMemory_iff]
      constructor
      · rintro ⟨_, hPA', hWA', _, _, hbm⟩
        exact hbm
      · intro hbm
        exact ⟨hS, hPA_tot, hWA_tot, hPA_det, hWA_det, hbm⟩
    rw [hbm_iff, solvable_iff_pcpFinKSLA_langNonempty hk P, FinKSLA.langNonempty_iff,
      KSLA.langNonempty_iff]
    constructor
    · -- Nonempty `L(PA)` yields `UnboundedWSI`, hence `¬ BoundedMemory`.
      rintro ⟨w₀, hw₀⟩
      have hw₀_len : k + 1 ≤ w₀.length := PA.length_ge_of_mem_language hw₀
      let w : ℕ → ℕ × ℕ × ℕ := fun i ↦ w₀.getD i (0, 0, 0)
      have hconf : S.ConformsTo w := by
        rw [S.conformsTo_iff]
        intro n hn
        rw [S.accepts_iff_runBlocks hS.det hS.total]
        exact ⟨by rw [length_streamSlice]; omega, univFinKSLA_mem_final hk _⟩
      have hpref0 : streamSlice w 0 (w₀.length - 1) = w₀ := by
        apply List.ext_getElem
        · rw [length_streamSlice]; omega
        · intro i h₁ h₂
          rw [getElem_streamSlice w 0 (w₀.length - 1) i (by omega), Nat.zero_add]
          simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
      have hPA_stay2 : ∀ bs : List (Fin (k + 1) → ℕ × ℕ × ℕ), PA.runBlocks hPA_tot 2 bs = 2 := by
        intro bs
        induction bs with
        | nil => exact KSLA.runBlocks_nil _ _ _
        | cons b bs ih =>
          rw [KSLA.runBlocks_cons,
            (PA.step_eq_iff hPA_det hPA_tot 2 2 b).mpr (by
              rw [show PA.delta 2 2 = pcpDelta P 2 2 from pcpFinKSLA_toKSLA_delta hk P 2 2]
              change (arithTheory hk).models b [[]]
              rw [← arithTheory_top hk]
              exact (arithTheory hk).models_top b), ih]
      have hPA_ge : ∀ i : ℕ, w₀.length - 1 ≤ i → streamSlice w 0 i ∈ PA.language := by
        intro i hi
        rw [KSLA.mem_language_iff] at hw₀ ⊢
        rcases hw₀ with ⟨qf, hqf, _, hr⟩
        rw [pcpFinKSLA_toKSLA_mem_final hk P qf] at hqf
        subst hqf
        rw [PA.reachable_iff_runBlocks hPA_det hPA_tot] at hr
        refine ⟨2, (pcpFinKSLA_toKSLA_mem_final hk P 2).mpr rfl,
          by rw [length_streamSlice]; omega, ?_⟩
        rw [PA.reachable_iff_runBlocks hPA_det hPA_tot]
        have hblocks : blockList k (streamSlice w 0 i) =
            blockList k w₀ ++
              List.ofFn (fun t : Fin (i - (w₀.length - 1)) ↦
                streamBlock k w (w₀.length + t.val)) := by
          have hpref_bl : blockList k w₀ = blockList k (streamSlice w 0 (w₀.length - 1)) := by
            rw [hpref0]
          rw [hpref_bl, blockList_streamSlice w (by omega), blockList_streamSlice w (by omega)]
          apply List.ext_getElem
          · simp; omega
          · intro t h₁ h₂
            simp only [List.length_ofFn] at h₁
            by_cases ht : t < w₀.length - 1 + 1 - 0 - k
            · rw [List.getElem_append_left (by simpa using ht)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_ofFn, List.getElem_ofFn]
              congr 1; omega
        rw [hblocks, PA.runBlocks_append, hr, hPA_stay2]
      apply not_boundedMemory_of_unboundedWSI S PA hPA_tot WA hWA_tot
      rw [unboundedWSI_iff]
      intro N
      let t := w₀.length + N - k
      refine ⟨w, hconf, t, ?_⟩
      let f : ℕ → ℕ := fun r ↦ w₀.length + r
      have hf_inj : Set.InjOn f ((Finset.range N : Finset ℕ) : Set ℕ) := by
        intro r₁ _ r₂ _ heq; dsimp only [f] at heq; omega
      have hsub : (Finset.range N).image f ⊆ (runProcessor PA hPA_tot WA hWA_tot w t).wsi 0 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        rw [Finset.mem_range] at hr
        have hi_eq : w₀.length - 1 + r + 1 = f r := by simp [f]; omega
        rw [← hi_eq]
        refine mem_wsi_complete PA hPA_det hPA_tot WA hWA_det hWA_tot w t
          (w₀.length - 1 + r) (by omega) (by omega) (hPA_ge _ (by omega)) 0 ?_
          (WA.not_isDeadState_of_mem_final (univFinKSLA_mem_final hk 0))
        rw [WA.reachable_iff_runBlocks hWA_det hWA_tot]
        exact univFinKSLA_state_eq _ _
      calc N = (Finset.range N).card := (Finset.card_range N).symm
        _ = ((Finset.range N).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ ((runProcessor PA hPA_tot WA hWA_tot w t).wsi 0).card := Finset.card_le_card hsub
        _ ≤ (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard := by
            rw [ProcessorState.wsiCard_eq]
            exact Finset.single_le_sum
              (f := fun q' ↦ ((runProcessor PA hPA_tot WA hWA_tot w t).wsi q').card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    · -- Empty `L(PA)` forces `wsiCard = 0` and `panes = [⟨0, none⟩]` forever.
      intro hbm_neg
      by_contra hempty
      apply hbm_neg
      rw [boundedMemory_iff]
      refine ⟨0, 1, fun w _ t ↦ ?_⟩
      have hwsi_empty : ∀ t' q, (runProcessor PA hPA_tot WA hWA_tot w t').wsi q = ∅ := by
        intro t' q
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨i, _, _, _, hPA, _⟩ :=
          mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t' q x hx
        exact hempty ⟨streamSlice w 0 i, hPA⟩
      have hcard0 : ∀ t', (runProcessor PA hPA_tot WA hWA_tot w t').wsiCard = 0 := by
        intro t'
        rw [ProcessorState.wsiCard_eq]
        simp [hwsi_empty]
      have hpanes1 : (runProcessor PA hPA_tot WA hWA_tot w t).panes = [⟨0, none⟩] := by
        induction t with
        | zero => rw [runProcessor_zero, ProcessorState.init_panes]
        | succ t ih =>
          let s := runProcessor PA hPA_tot WA hWA_tot w t
          have hnb : ¬ ((1 ≤ s.steps ∧ s.prefState ∈ PA.final) ∨
              (1 ≤ s.steps ∧ ∃ q ∈ WA.final, (s.wsi q).Nonempty)) := by
            rintro (⟨ht1, hfin⟩ | ⟨_, q, _, hne⟩)
            · rw [steps_runProcessor] at ht1
              have hacc : streamSlice w 0 (k + t - 1) ∈ PA.language := by
                rw [KSLA.mem_language_iff]
                refine ⟨s.prefState, hfin, by rw [length_streamSlice]; omega, ?_⟩
                rw [PA.reachable_iff_runBlocks hPA_det hPA_tot]
                exact (prefState_runProcessor PA hPA_tot WA hWA_tot w t ht1).symm
              exact hempty ⟨_, hacc⟩
            · rw [hwsi_empty t q] at hne
              exact Finset.not_nonempty_empty hne
          rw [runProcessor_succ, stepProcessor_panes_of_not_boundary PA hPA_tot WA hWA_tot w s hnb]
          have hsub : List.Sublist (prunePanes s.panes
              (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices) [⟨0, none⟩] := by
            rw [← ih]; exact prunePanes_sublist _ _
          have hmem : ⟨0, none⟩ ∈ prunePanes s.panes
              (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices := by
            rw [mem_prunePanes_iff, ih]
            exact ⟨List.mem_singleton_self _, trivial⟩
          cases hlist : prunePanes s.panes
              (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices with
          | nil => rw [hlist] at hmem; exact absurd hmem List.not_mem_nil
          | cons p ps =>
            rw [hlist] at hsub hmem
            have hlen : (p :: ps).length ≤ 1 := hsub.length_le
            have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by
              simp only [List.length_cons] at hlen; omega)
            subst hnil
            rw [List.mem_singleton] at hmem
            rw [hmem]
      exact ⟨by rw [hcard0 t], by rw [hpanes1]; simp⟩
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀
      (fun sys : FinWindowSystem ArithGuard ↦ ¬ sys.HasBoundedMemory (arithTheory hk)) :=
    ⟨pcpWindowSystem, primrec_pcpWindowSystem.to_comp, hiff⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hcomp_neg)

end MainTheorems

end Papers.arxiv_2209_04244
