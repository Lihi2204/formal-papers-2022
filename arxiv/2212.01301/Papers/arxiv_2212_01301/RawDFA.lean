module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.EffectiveSemilinearOps

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import TauCeti.Computability.Primrec.List

/-!
# Raw Computable Deterministic Finite Automata (`RawDFA`)

This module defines a `Primcodable` encoding `RawDFA` of finite deterministic automata over
`Fin d`, proves equivalence with `Cslib.Language.IsRegular`, and provides `Primrec` automaton
constructors (`topRawDFA`, `wordRawDFA`, `restrictRawDFA`, `withStartRawDFA`, `prodRawDFA`,
`pullbackRawDFA`) used in `EffectiveClosure.lean` (Corollary `main.tex:495`).

## Main definitions

- `RawDFA`, `RawDFA.step`, `RawDFA.run`, `RawDFA.lang`.
- `topRawDFA`, `wordRawDFA`, `restrictRawDFA`, `withStartRawDFA`, `prodRawDFA`,
  `pullbackRawDFA`.

## Main results

- `RawDFA.isRegular_lang`, `exists_rawDFA_of_isRegular`.
- `lang_topRawDFA`, `lang_wordRawDFA`, `primrec_wordRawDFA`, `primrec_restrictRawDFA`,
  `primrec₂_withStartRawDFA`, `primrec₂_prodRawDFA`, `lang_prodRawDFA`,
  `primrec_pullbackRawDFA`, `lang_pullbackRawDFA`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-- A raw finite deterministic automaton encoded using `ℕ` and `List ℕ`.
When `0 < states` and `start < states`, on alphabet `Fin d`, the transition from state `q` on
letter `a : Fin d` is `(trans.getD (q * d + a.1) 0) % states`, and `q` is accepting iff
`q ∈ accept`. -/
@[ext]
structure RawDFA where
  /-- Number of states (`0 .. states - 1`). -/
  states : ℕ
  /-- Start state index. -/
  start : ℕ
  /-- List of accepting state indices. -/
  accept : List ℕ
  /-- Flattened transition table (`trans[q * d + a] % states`). -/
  trans : List ℕ

/-- Equivalence identifying `RawDFA` with its tuple of fields for `Primcodable` encoding. -/
@[expose] def rawDFAEquiv : RawDFA ≃ ℕ × ℕ × List ℕ × List ℕ where
  toFun D := (D.states, D.start, D.accept, D.trans)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RawDFA :=
  Primcodable.ofEquiv (ℕ × ℕ × List ℕ × List ℕ) rawDFAEquiv

private theorem primrec_rawDFA_toEquiv : Primrec rawDFAEquiv :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)

private theorem primrec_rawDFA_ofEquiv : Primrec rawDFAEquiv.symm :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)

theorem primrec_rawDFA_states : Primrec RawDFA.states :=
  Primrec.fst.comp primrec_rawDFA_toEquiv

theorem primrec_rawDFA_start : Primrec RawDFA.start :=
  (Primrec.fst.comp Primrec.snd).comp primrec_rawDFA_toEquiv

theorem primrec_rawDFA_accept : Primrec RawDFA.accept :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp primrec_rawDFA_toEquiv

theorem primrec_rawDFA_trans : Primrec RawDFA.trans :=
  (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp primrec_rawDFA_toEquiv

theorem primrec_rawDFA_mk {α : Type*} [Primcodable α]
    {f1 f2 : α → ℕ} {f3 f4 : α → List ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) :
    Primrec (fun a => RawDFA.mk (f1 a) (f2 a) (f3 a) (f4 a)) :=
  primrec_rawDFA_ofEquiv.comp (h1.pair (h2.pair (h3.pair h4)))

/-- One-step transition of `D : RawDFA` on alphabet `Fin d`. -/
def RawDFA.step (d : ℕ) (D : RawDFA) (q : ℕ) (a : Fin d) : ℕ :=
  (D.trans.getD (q * d + a.1) 0) % D.states

/-- Multi-step run of `D : RawDFA` on alphabet `Fin d`. -/
def RawDFA.run (d : ℕ) (D : RawDFA) : ℕ → List (Fin d) → ℕ
  | q, [] => q
  | q, a :: w => D.run d (D.step d q a) w

/-- Language over `Fin d` accepted by `D : RawDFA`. -/
def RawDFA.lang (d : ℕ) (D : RawDFA) : Language (Fin d) :=
  { w | 0 < D.states ∧ D.start < D.states ∧ D.run d D.start w ∈ D.accept }

theorem RawDFA.mem_lang {d : ℕ} {D : RawDFA} {w : List (Fin d)} :
    w ∈ D.lang d ↔ 0 < D.states ∧ D.start < D.states ∧ D.run d D.start w ∈ D.accept :=
  Iff.rfl

theorem RawDFA.step_def (d : ℕ) (D : RawDFA) (q : ℕ) (a : Fin d) :
    D.step d q a = (D.trans.getD (q * d + a.1) 0) % D.states := by rfl

theorem RawDFA.run_nil (d : ℕ) (D : RawDFA) (q : ℕ) : D.run d q [] = q := by rfl

theorem RawDFA.run_cons (d : ℕ) (D : RawDFA) (q : ℕ) (a : Fin d) (w : List (Fin d)) :
    D.run d q (a :: w) = D.run d (D.step d q a) w := by rfl

theorem RawDFA.run_singleton (d : ℕ) (D : RawDFA) (q : ℕ) (a : Fin d) :
    D.run d q [a] = D.step d q a := by rfl

theorem RawDFA.run_append (d : ℕ) (D : RawDFA) (q : ℕ) (u v : List (Fin d)) :
    D.run d q (u ++ v) = D.run d (D.run d q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (D.step d q a)

theorem RawDFA.run_lt {d : ℕ} {D : RawDFA} (hpos : 0 < D.states) {q : ℕ} (hq : q < D.states)
    (w : List (Fin d)) : D.run d q w < D.states := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih (Nat.mod_lt _ hpos)

/-- Every `RawDFA` recognizes a regular language over `Fin d`. -/
theorem RawDFA.isRegular_lang (d : ℕ) (D : RawDFA) : (D.lang d).IsRegular := by
  by_cases h : 0 < D.states ∧ D.start < D.states
  · let M : DA.FinAcc (Fin D.states) (Fin d) :=
      { tr := fun q a => ⟨D.step d q.1 a, Nat.mod_lt _ h.1⟩
        start := ⟨D.start, h.2⟩
        accept := { q | q.1 ∈ D.accept } }
    refine IsRegular.iff_dfa.mpr ⟨Fin D.states, inferInstance, M, ?_⟩
    have hmtr : ∀ (q : Fin D.states) (u : List (Fin d)), (M.mtr q u).1 = D.run d q.1 u := by
      intro q u
      induction u generalizing q with
      | nil => rfl
      | cons a u ih => exact ih ⟨D.step d q.1 a, Nat.mod_lt _ h.1⟩
    ext w
    change (M.mtr ⟨D.start, h.2⟩ w).1 ∈ D.accept ↔
      0 < D.states ∧ D.start < D.states ∧ D.run d D.start w ∈ D.accept
    rw [hmtr]
    simp [h.1, h.2]
  · let M0 : DA.FinAcc Unit (Fin d) :=
      { tr := fun _ _ => ()
        start := ()
        accept := ∅ }
    refine IsRegular.iff_dfa.mpr ⟨Unit, inferInstance, M0, ?_⟩
    ext w
    change (M0.mtr () w ∈ (∅ : Set Unit)) ↔
      0 < D.states ∧ D.start < D.states ∧ D.run d D.start w ∈ D.accept
    simp only [Set.mem_empty_iff_false, false_iff]
    intro hw; exact h ⟨hw.1, hw.2.1⟩

/-- Every regular language over `Fin d` is recognized by some `RawDFA`. -/
theorem exists_rawDFA_of_isRegular {d : ℕ} {R : Language (Fin d)} (hR : R.IsRegular) :
    ∃ D : RawDFA, D.lang d = R := by
  classical
  obtain ⟨Q, hQ, dfa, rfl⟩ := IsRegular.iff_dfa.mp hR
  let _ : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let n := Fintype.card Q
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨dfa.start⟩
  let accList : List ℕ :=
    (List.range n).filter fun q =>
      if hq : q < n then decide (e.symm ⟨q, hq⟩ ∈ dfa.accept) else false
  let transList : List ℕ :=
    (List.range n).flatMap fun q =>
      (List.range d).map fun a =>
        if hq : q < n then
          if ha : a < d then (e (dfa.tr (e.symm ⟨q, hq⟩) ⟨a, ha⟩)).1 else 0
        else 0
  let D : RawDFA := ⟨n, (e dfa.start).1, accList, transList⟩
  refine ⟨D, ?_⟩
  have hstep : ∀ (q : Q) (a : Fin d), D.step d (e q).1 a = (e (dfa.tr q a)).1 := by
    intro q a
    dsimp only [RawDFA.step, D, transList]
    have hq_lt : (e q).1 < n := (e q).2
    rw [getD_rect_flatMap n d _ 0 hq_lt a.2]
    simp only [hq_lt, a.2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    exact Nat.mod_eq_of_lt (e (dfa.tr q a)).2
  have hrun : ∀ (q : Q) (w : List (Fin d)), D.run d (e q).1 w = (e (dfa.mtr q w)).1 := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      rw [RawDFA.run_cons, hstep, ih]; rfl
  ext w
  rw [RawDFA.mem_lang]
  change (0 < n ∧ (e dfa.start).1 < n ∧ D.run d (e dfa.start).1 w ∈ accList) ↔
    dfa.mtr dfa.start w ∈ dfa.accept
  rw [hrun]
  have hs_lt : (e dfa.start).1 < n := (e dfa.start).2
  have hm_lt : (e (dfa.mtr dfa.start w)).1 < n := (e (dfa.mtr dfa.start w)).2
  simp only [hn, hs_lt, true_and, accList, List.mem_filter, List.mem_range, hm_lt, ↓reduceDIte,
    Fin.eta, Equiv.symm_apply_apply, decide_eq_true_eq]

/-- Universal DFA accepting `⊤ : Language (Fin d)`. -/
def topRawDFA : RawDFA := ⟨1, 0, [0], []⟩

theorem lang_topRawDFA (d : ℕ) : topRawDFA.lang d = ⊤ := by
  have hrun : ∀ u : List (Fin d), topRawDFA.run d 0 u = 0 := by
    intro u; induction u with
    | nil => rfl
    | cons a u ih =>
      rw [RawDFA.run_cons]
      have : topRawDFA.step d 0 a = 0 := by simp [RawDFA.step, topRawDFA]
      rw [this, ih]
  ext w
  rw [RawDFA.mem_lang]
  change (0 < 1 ∧ 0 < 1 ∧ topRawDFA.run d 0 w ∈ [0]) ↔ True
  rw [hrun]
  simp

/-- Exact singleton DFA accepting `{w} : Language (Fin d)`. -/
def wordRawDFA (d : ℕ) (w : List (Fin d)) : RawDFA :=
  let n := w.length + 2
  let dead := w.length + 1
  let trans := (List.range n).flatMap fun q =>
    (List.range d).map fun a =>
      if (w[q]?.map Fin.val) = some a then q + 1 else dead
  ⟨n, 0, [w.length], trans⟩

theorem lang_wordRawDFA {d : ℕ} (w : List (Fin d)) :
    (wordRawDFA d w).lang d = {w} := by
  let D := wordRawDFA d w
  have hstep : ∀ (q : ℕ) (a : Fin d), q < w.length + 2 →
      D.step d q a =
        if hq : q < w.length then
          if w[q] = a then q + 1 else w.length + 1
        else w.length + 1 := by
    intro q a hq2
    dsimp only [RawDFA.step, D, wordRawDFA]
    rw [getD_rect_flatMap (w.length + 2) d _ 0 hq2 a.2]
    by_cases hq : q < w.length
    · simp only [hq, ↓reduceDIte, List.getElem?_eq_getElem hq, Option.map_some, Option.some.injEq]
      by_cases ha : w[q] = a
      · subst ha; simp [Nat.mod_eq_of_lt (by omega : q + 1 < w.length + 2)]
      · have hne : w[q].1 ≠ a.1 := fun h => ha (Fin.ext h)
        simp [ha, hne, Nat.mod_eq_of_lt (by omega : w.length + 1 < w.length + 2)]
    · simp only [hq, ↓reduceDIte, List.getElem?_eq_none (not_lt.mp hq), Option.map_none,
        reduceCtorEq, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega : w.length + 1 < w.length + 2)
  have hdead : ∀ u : List (Fin d), D.run d (w.length + 1) u = w.length + 1 := by
    intro u; induction u with
    | nil => rfl
    | cons a u ih =>
      rw [RawDFA.run_cons, hstep _ _ (by omega)]; simp [ih]
  have hrun : ∀ (u : List (Fin d)) (k : ℕ), k ≤ w.length →
      (D.run d k u = w.length ↔ u = w.drop k) := by
    intro u
    induction u with
    | nil =>
      intro k hk
      rw [RawDFA.run_nil]
      constructor
      · intro h; subst h; simp
      · intro h
        have hlen := congrArg List.length h
        simp only [List.length_nil, List.length_drop] at hlen
        omega
    | cons a u ih =>
      intro k hk
      rw [RawDFA.run_cons, hstep k a (by omega)]
      by_cases hlt : k < w.length
      · simp only [hlt, ↓reduceDIte]
        by_cases ha : w[k] = a
        · simp only [ha, ↓reduceIte]
          rw [ih (k + 1) (by omega), List.drop_eq_getElem_cons hlt, ha]
          simp
        · simp only [ha, ↓reduceIte, hdead, List.drop_eq_getElem_cons hlt]
          constructor
          · intro h; omega
          · intro h; injection h with h1 _; exact absurd h1.symm ha
      · simp only [hlt, ↓reduceDIte, hdead, List.drop_eq_nil_of_le (as := w) (i := k) (by omega)]
        constructor
        · intro h; omega
        · intro h; cases h
  ext u
  rw [RawDFA.mem_lang]
  change (0 < w.length + 2 ∧ 0 < w.length + 2 ∧ D.run d 0 u ∈ [w.length]) ↔ u = w
  simp only [Nat.zero_lt_succ, true_and, List.mem_singleton]
  simpa using hrun u 0 (Nat.zero_le _)

theorem primrec_wordRawDFA (d : ℕ) : Primrec (wordRawDFA d) := by
  unfold wordRawDFA
  have hlen : Primrec (fun w : List (Fin d) => w.length) := Primrec.list_length
  have hn : Primrec (fun w : List (Fin d) => w.length + 2) :=
    Primrec.nat_add.comp hlen (Primrec.const 2)
  have hacc : Primrec (fun w : List (Fin d) => [w.length]) :=
    Primrec.list_cons.comp hlen (Primrec.const ([] : List ℕ))
  have htrans : Primrec (fun w : List (Fin d) =>
      (List.range (w.length + 2)).flatMap fun q =>
        (List.range d).map fun a =>
          if (w[q]?.map Fin.val) = some a then q + 1 else w.length + 1) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hn) ?_
    refine Primrec.list_map (Primrec.const (List.range d)) ?_
    have hw : Primrec (fun x : (List (Fin d) × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
    have hq : Primrec (fun x : (List (Fin d) × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have ha : Primrec (fun x : (List (Fin d) × ℕ) × ℕ => x.2) := Primrec.snd
    have hdead : Primrec (fun x : (List (Fin d) × ℕ) × ℕ => x.1.1.length + 1) :=
      Primrec.succ.comp (Primrec.list_length.comp hw)
    have hget : Primrec (fun x : (List (Fin d) × ℕ) × ℕ => x.1.1[x.1.2]?) :=
      Primrec.list_getElem?.comp hw hq
    have hmapOpt : Primrec (fun x : (List (Fin d) × ℕ) × ℕ => x.1.1[x.1.2]?.map Fin.val) := by
      have hsome : Primrec₂ (fun (_ : Option (Fin d)) (a : Fin d) => some a.1) :=
        Primrec.option_some.comp (Primrec.fin_val.comp Primrec.snd)
      have hopt : Primrec (fun o : Option (Fin d) => o.map Fin.val) :=
        (Primrec.option_casesOn Primrec.id (Primrec.const (none : Option ℕ)) hsome).of_eq
          fun o => by cases o <;> rfl
      exact hopt.comp hget
    have hcond : PrimrecPred (fun x : (List (Fin d) × ℕ) × ℕ =>
        x.1.1[x.1.2]?.map Fin.val = some x.2) :=
      PrimrecRel.comp Primrec.eq hmapOpt (Primrec.option_some.comp ha)
    exact Primrec.ite hcond (Primrec.succ.comp hq) hdead
  exact primrec_rawDFA_mk hn (Primrec.const 0) hacc htrans

/-- Restrict a `RawDFA` to start state `s` and single accepting state `t`. -/
def restrictRawDFA (D : RawDFA) (s t : ℕ) : RawDFA :=
  ⟨D.states, s, [t], D.trans⟩

theorem primrec_restrictRawDFA :
    Primrec (fun p : (RawDFA × ℕ) × ℕ => restrictRawDFA p.1.1 p.1.2 p.2) :=
  primrec_rawDFA_mk (primrec_rawDFA_states.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ)))
    (primrec_rawDFA_trans.comp (Primrec.fst.comp Primrec.fst))

/-- Change only the start state of a `RawDFA`. -/
def withStartRawDFA (D : RawDFA) (s : ℕ) : RawDFA :=
  ⟨D.states, s, D.accept, D.trans⟩

theorem primrec₂_withStartRawDFA : Primrec₂ withStartRawDFA :=
  primrec_rawDFA_mk (primrec_rawDFA_states.comp Primrec.fst) Primrec.snd
    (primrec_rawDFA_accept.comp Primrec.fst) (primrec_rawDFA_trans.comp Primrec.fst)

theorem RawDFA.run_restrict (d : ℕ) (D : RawDFA) (s t q : ℕ) (w : List (Fin d)) :
    (restrictRawDFA D s t).run d q w = D.run d q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step d q a)

theorem RawDFA.run_withStart (d : ℕ) (D : RawDFA) (s q : ℕ) (w : List (Fin d)) :
    (withStartRawDFA D s).run d q w = D.run d q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step d q a)

theorem RawDFA.mem_lang_restrict {d : ℕ} {D : RawDFA} {s t : ℕ} {w : List (Fin d)} :
    w ∈ (restrictRawDFA D s t).lang d ↔ 0 < D.states ∧ s < D.states ∧ D.run d s w = t := by
  rw [RawDFA.mem_lang, RawDFA.run_restrict]; simp [restrictRawDFA]

theorem RawDFA.mem_lang_withStart {d : ℕ} {D : RawDFA} {s : ℕ} {w : List (Fin d)} :
    w ∈ (withStartRawDFA D s).lang d ↔ 0 < D.states ∧ s < D.states ∧ D.run d s w ∈ D.accept := by
  rw [RawDFA.mem_lang, RawDFA.run_withStart]; simp [withStartRawDFA]

/-- Product of two `RawDFA`s recognizing `D₁.lang d ⊓ D₂.lang d`. -/
def prodRawDFA (d : ℕ) (D₁ D₂ : RawDFA) : RawDFA :=
  let n₁ := D₁.states
  let n₂ := D₂.states
  let n := n₁ * n₂
  let start := if D₁.start < n₁ ∧ D₂.start < n₂ then D₁.start * n₂ + D₂.start else n
  let accept := (List.range n₁).flatMap fun q₁ =>
    (List.range n₂).filterMap fun q₂ =>
      if q₁ ∈ D₁.accept ∧ q₂ ∈ D₂.accept then some (q₁ * n₂ + q₂) else none
  let trans := (List.range n).flatMap fun q =>
    (List.range d).map fun a =>
      let q₁ := q / n₂
      let q₂ := q % n₂
      let q₁' := (D₁.trans.getD (q₁ * d + a) 0) % n₁
      let q₂' := (D₂.trans.getD (q₂ * d + a) 0) % n₂
      q₁' * n₂ + q₂'
  ⟨n, start, accept, trans⟩

private theorem primrec_prodAcceptAux :
    Primrec (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      (List.range p.1.1).flatMap fun q₁ =>
        (List.range p.1.2).filterMap fun q₂ =>
          if q₁ ∈ p.2.1 ∧ q₂ ∈ p.2.2 then some (q₁ * p.1.2 + q₂) else none) := by
  have hmemBool : Primrec (fun p : ℕ × List ℕ =>
      p.2.any (fun y => if p.1 = y then true else false)) :=
    Primrec.list_any Primrec.snd
      (Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const true) (Primrec.const false))
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
  refine Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) ?_
  have hn₂ : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ha₁ : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have ha₂ : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hq₁ : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hq₂ : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.2) := Primrec.snd
  have hcond1 : PrimrecPred (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
      x.1.1.2.1.any (fun y => if x.1.2 = y then true else false) = true) :=
    PrimrecRel.comp Primrec.eq (hmemBool.comp (hq₁.pair ha₁)) (Primrec.const true)
  have hcond2 : PrimrecPred (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
      x.1.1.2.2.any (fun y => if x.2 = y then true else false) = true) :=
    PrimrecRel.comp Primrec.eq (hmemBool.comp (hq₂.pair ha₂)) (Primrec.const true)
  have hval : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
      some (x.1.2 * x.1.1.1.2 + x.2)) :=
    Primrec.option_some.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hq₁ hn₂) hq₂)
  refine (Primrec.ite (hcond1.and hcond2) hval
    (Primrec.const (none : Option ℕ))).of_eq fun x => ?_
  have hany_iff : ∀ (n : ℕ) (l : List ℕ),
      l.any (fun y => if n = y then true else false) = true ↔ n ∈ l := fun n l => by
    constructor
    · intro h
      rcases List.any_eq_true.mp h with ⟨y, hy, hif⟩
      split_ifs at hif with heq
      · exact heq ▸ hy
    · intro h
      exact List.any_eq_true.mpr ⟨n, h, by simp⟩
  have hm1 := hany_iff x.1.2 x.1.1.2.1
  have hm2 := hany_iff x.2 x.1.1.2.2
  by_cases h : x.1.2 ∈ x.1.1.2.1 ∧ x.2 ∈ x.1.1.2.2
  · simp only [hm1.mpr h.1, hm2.mpr h.2, h, and_self, ↓reduceIte]
  · have h' : ¬ (x.1.1.2.1.any (fun y => if x.1.2 = y then true else false) = true ∧
        x.1.1.2.2.any (fun y => if x.2 = y then true else false) = true) := by
      rwa [hm1, hm2]
    simp only [h, h', ↓reduceIte]

private theorem primrec_prodTransAux (d : ℕ) :
    Primrec (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      (List.range (p.1.1 * p.1.2)).flatMap fun q =>
        (List.range d).map fun a =>
          (p.2.1.getD ((q / p.1.2) * d + a) 0 % p.1.1) * p.1.2 +
            (p.2.2.getD ((q % p.1.2) * d + a) 0 % p.1.2)) := by
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))) ?_
  refine Primrec.list_map (Primrec.const (List.range d)) ?_
  have hn1 : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hn2 : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ht1L : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have ht2L : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hq : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ha : Primrec (fun x : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => x.2) := Primrec.snd
  have hq1 := Primrec.nat_div.comp hq hn2
  have hq2 := Primrec.nat_mod.comp hq hn2
  have ht1 := Primrec.nat_mod.comp
    ((Primrec.list_getD 0).comp ht1L
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hq1 (Primrec.const d)) ha)) hn1
  have ht2 := Primrec.nat_mod.comp
    ((Primrec.list_getD 0).comp ht2L
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hq2 (Primrec.const d)) ha)) hn2
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp ht1 hn2) ht2

theorem primrec₂_prodRawDFA (d : ℕ) : Primrec₂ (prodRawDFA d) := by
  unfold prodRawDFA
  have hn₁ : Primrec (fun p : RawDFA × RawDFA => p.1.states) :=
    primrec_rawDFA_states.comp Primrec.fst
  have hn₂ : Primrec (fun p : RawDFA × RawDFA => p.2.states) :=
    primrec_rawDFA_states.comp Primrec.snd
  have hn : Primrec (fun p : RawDFA × RawDFA => p.1.states * p.2.states) :=
    Primrec.nat_mul.comp hn₁ hn₂
  have hs₁ : Primrec (fun p : RawDFA × RawDFA => p.1.start) :=
    primrec_rawDFA_start.comp Primrec.fst
  have hs₂ : Primrec (fun p : RawDFA × RawDFA => p.2.start) :=
    primrec_rawDFA_start.comp Primrec.snd
  have hstart : Primrec (fun p : RawDFA × RawDFA =>
      if p.1.start < p.1.states ∧ p.2.start < p.2.states then
        p.1.start * p.2.states + p.2.start
      else p.1.states * p.2.states) :=
    Primrec.ite
      ((PrimrecRel.comp Primrec.nat_lt hs₁ hn₁).and (PrimrecRel.comp Primrec.nat_lt hs₂ hn₂))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hs₁ hn₂) hs₂) hn
  have hacc := primrec_prodAcceptAux.comp
    ((hn₁.pair hn₂).pair ((primrec_rawDFA_accept.comp Primrec.fst).pair
      (primrec_rawDFA_accept.comp Primrec.snd)))
  have htrans := (primrec_prodTransAux d).comp
    ((hn₁.pair hn₂).pair ((primrec_rawDFA_trans.comp Primrec.fst).pair
      (primrec_rawDFA_trans.comp Primrec.snd)))
  exact primrec_rawDFA_mk hn hstart hacc htrans

theorem lang_prodRawDFA (d : ℕ) (D₁ D₂ : RawDFA) :
    (prodRawDFA d D₁ D₂).lang d = D₁.lang d ⊓ D₂.lang d := by
  let P := prodRawDFA d D₁ D₂
  by_cases hvalid :
      (0 < D₁.states ∧ D₁.start < D₁.states) ∧ (0 < D₂.states ∧ D₂.start < D₂.states)
  · rcases hvalid with ⟨⟨hn1, hs1⟩, ⟨hn2, hs2⟩⟩
    have hmul_lt : ∀ {q₁ q₂ : ℕ}, q₁ < D₁.states → q₂ < D₂.states →
        q₁ * D₂.states + q₂ < D₁.states * D₂.states := by
      intro q₁ q₂ h1 h2
      have : (q₁ + 1) * D₂.states ≤ D₁.states * D₂.states := Nat.mul_le_mul_right _ h1
      linarith
    have hstep : ∀ {q₁ q₂ : ℕ} (h1 : q₁ < D₁.states) (h2 : q₂ < D₂.states) (a : Fin d),
        P.step d (q₁ * D₂.states + q₂) a = D₁.step d q₁ a * D₂.states + D₂.step d q₂ a := by
      intro q₁ q₂ h1 h2 a
      dsimp only [RawDFA.step, P, prodRawDFA]
      rw [getD_rect_flatMap (D₁.states * D₂.states) d _ 0 (hmul_lt h1 h2) a.2]
      have hdiv : (q₁ * D₂.states + q₂) / D₂.states = q₁ := by
        rw [mul_comm q₁, Nat.mul_add_div hn2, Nat.div_eq_of_lt h2, add_zero]
      have hmod : (q₁ * D₂.states + q₂) % D₂.states = q₂ := by
        rw [mul_comm q₁, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      rw [hdiv, hmod]
      exact Nat.mod_eq_of_lt (hmul_lt (Nat.mod_lt _ hn1) (Nat.mod_lt _ hn2))
    have hrun : ∀ (q₁ q₂ : ℕ), q₁ < D₁.states → q₂ < D₂.states → ∀ w : List (Fin d),
        P.run d (q₁ * D₂.states + q₂) w = D₁.run d q₁ w * D₂.states + D₂.run d q₂ w := by
      intro q₁ q₂ h1 h2 w
      induction w generalizing q₁ q₂ with
      | nil => rfl
      | cons a w ih =>
        rw [RawDFA.run_cons, hstep h1 h2 a,
          ih (D₁.step d q₁ a) (D₂.step d q₂ a) (Nat.mod_lt _ hn1) (Nat.mod_lt _ hn2)]
        rfl
    ext w
    change w ∈ P.lang d ↔ w ∈ D₁.lang d ∧ w ∈ D₂.lang d
    rw [RawDFA.mem_lang, RawDFA.mem_lang, RawDFA.mem_lang]
    have hPstart : P.start = D₁.start * D₂.states + D₂.start := by
      simp [P, prodRawDFA, hs1, hs2]
    rw [hPstart, hrun D₁.start D₂.start hs1 hs2 w]
    have hlt1 := D₁.run_lt hn1 hs1 w
    have hlt2 := D₂.run_lt hn2 hs2 w
    have hPpos : 0 < P.states := Nat.mul_pos hn1 hn2
    have hPslt : D₁.start * D₂.states + D₂.start < P.states := hmul_lt hs1 hs2
    simp only [hPpos, hPslt, hn1, hs1, hn2, hs2, true_and]
    simp only [P, prodRawDFA, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨q₁, hq1, q₂, hq2, hif⟩
      split_ifs at hif with hacc
      · injection hif with heq
        have hq1_eq : q₁ = D₁.run d D₁.start w := by
          have := congrArg (· / D₂.states) heq
          rw [mul_comm q₁, Nat.mul_add_div hn2, Nat.div_eq_of_lt hq2,
            mul_comm (D₁.run d D₁.start w), Nat.mul_add_div hn2,
            Nat.div_eq_of_lt hlt2, add_zero, add_zero] at this
          exact this
        have hq2_eq : q₂ = D₂.run d D₂.start w := by
          have := congrArg (· % D₂.states) heq
          rw [mul_comm q₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hq2,
            mul_comm (D₁.run d D₁.start w), Nat.mul_add_mod,
            Nat.mod_eq_of_lt hlt2] at this
          exact this
        subst hq1_eq; subst hq2_eq; exact hacc
    · rintro ⟨h1, h2⟩
      exact ⟨D₁.run d D₁.start w, hlt1, D₂.run d D₂.start w, hlt2, by simp [h1, h2]⟩
  · ext w
    change w ∈ P.lang d ↔ w ∈ D₁.lang d ∧ w ∈ D₂.lang d
    rw [RawDFA.mem_lang, RawDFA.mem_lang, RawDFA.mem_lang]
    constructor
    · intro hP
      exfalso
      apply hvalid
      have hPstart : D₁.start < D₁.states ∧ D₂.start < D₂.states := by
        by_contra hnot
        have : P.start = P.states := by simp [P, prodRawDFA, hnot]
        omega
      exact ⟨⟨by omega, hPstart.1⟩, ⟨by omega, hPstart.2⟩⟩
    · rintro ⟨h1, h2⟩
      exact absurd ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩ hvalid

/-- Pullback of `D : RawDFA` (on `Fin d₂`) along a weak coding `f : Fin d₁ → Option (Fin d₂)`. -/
def pullbackRawDFA (d₁ d₂ : ℕ) (f : Fin d₁ → Option (Fin d₂)) (D : RawDFA) : RawDFA :=
  let trans := (List.range D.states).flatMap fun q =>
    (List.range d₁).map fun a =>
      if ha : a < d₁ then
        match f ⟨a, ha⟩ with
        | none => q
        | some b => (D.trans.getD (q * d₂ + b.1) 0) % D.states
      else 0
  ⟨D.states, D.start, D.accept, trans⟩

theorem primrec_pullbackRawDFA (d₁ d₂ : ℕ) (f : Fin d₁ → Option (Fin d₂)) :
    Primrec (pullbackRawDFA d₁ d₂ f) := by
  let fTable : List (Option ℕ) :=
    (List.range d₁).map fun a => if ha : a < d₁ then (f ⟨a, ha⟩).map Fin.val else none
  have hEq : pullbackRawDFA d₁ d₂ f = fun D =>
      ⟨D.states, D.start, D.accept,
        (List.range D.states).flatMap fun q =>
          fTable.map fun ob =>
            match ob with
            | none => q
            | some b => (D.trans.getD (q * d₂ + b) 0) % D.states⟩ := by
    funext D
    dsimp only [pullbackRawDFA]
    congr 1
    refine List.flatMap_congr fun q _ => ?_
    simp only [fTable, List.map_map, Function.comp_def]
    refine List.map_congr_left fun a ha => ?_
    have ha' : a < d₁ := List.mem_range.mp ha
    simp only [ha', ↓reduceDIte]
    cases f ⟨a, ha'⟩ <;> rfl
  rw [hEq]
  have htransAux : Primrec (fun p : ℕ × List ℕ =>
      (List.range p.1).flatMap fun q =>
        fTable.map fun ob =>
          match ob with
          | none => q
          | some b => (p.2.getD (q * d₂ + b) 0) % p.1) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) ?_
    refine Primrec.list_map (Primrec.const fTable) ?_
    have hq : Primrec (fun x : ((ℕ × List ℕ) × ℕ) × Option ℕ => x.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hob : Primrec (fun x : ((ℕ × List ℕ) × ℕ) × Option ℕ => x.2) := Primrec.snd
    have hstep : Primrec₂ (fun (x : ((ℕ × List ℕ) × ℕ) × Option ℕ) (b : ℕ) =>
        (x.1.1.2.getD (x.1.2 * d₂ + b) 0) % x.1.1.1) :=
      Primrec.nat_mod.comp
        ((Primrec.list_getD 0).comp
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp
              (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const d₂)) Primrec.snd))
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    exact (Primrec.option_casesOn hob hq hstep).of_eq fun x => by cases x.2 <;> rfl
  have htrans := htransAux.comp (primrec_rawDFA_states.pair primrec_rawDFA_trans)
  exact primrec_rawDFA_mk primrec_rawDFA_states primrec_rawDFA_start primrec_rawDFA_accept htrans

theorem lang_pullbackRawDFA (d₁ d₂ : ℕ) (f : Fin d₁ → Option (Fin d₂)) (D : RawDFA) :
    (pullbackRawDFA d₁ d₂ f D).lang d₁ = (D.lang d₂).preimage (weakCodingHom f) := by
  let P := pullbackRawDFA d₁ d₂ f D
  have hrun : ∀ (q : ℕ), 0 < D.states → q < D.states → ∀ w : List (Fin d₁),
      P.run d₁ q w = D.run d₂ q (weakCodingHom f w) := by
    intro q hpos hq w
    induction w generalizing q with
    | nil => simp [RawDFA.run]
    | cons a w ih =>
      rw [RawDFA.run_cons, Language.Hom.map_cons]
      have hstep : P.step d₁ q a =
          match f a with
          | none => q
          | some b => D.step d₂ q b := by
        dsimp only [RawDFA.step, P, pullbackRawDFA]
        rw [getD_rect_flatMap D.states d₁ _ 0 hq a.2]
        simp only [a.2, ↓reduceDIte, Fin.eta]
        cases f a with
        | none => exact Nat.mod_eq_of_lt hq
        | some b => exact Nat.mod_eq_of_lt (Nat.mod_lt _ hpos)
      rw [hstep, weakCodingHom_singleton]
      cases hfa : f a with
      | none =>
        simp only [Option.toList_none, List.nil_append]
        exact ih q hq
      | some b =>
        simp only [Option.toList_some, List.singleton_append, RawDFA.run_cons]
        exact ih (D.step d₂ q b) (Nat.mod_lt _ hpos)
  ext w
  rw [Language.mem_preimage, RawDFA.mem_lang, RawDFA.mem_lang]
  change (0 < D.states ∧ D.start < D.states ∧ P.run d₁ D.start w ∈ D.accept) ↔
    0 < D.states ∧ D.start < D.states ∧ D.run d₂ D.start (weakCodingHom f w) ∈ D.accept
  constructor
  · rintro ⟨h1, h2, h3⟩; rw [hrun D.start h1 h2 w] at h3; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; rw [← hrun D.start h1 h2 w] at h3; exact ⟨h1, h2, h3⟩

end Papers.arxiv_2212_01301
