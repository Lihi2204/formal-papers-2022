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

public import Cslib.Computability.Languages.RegularLanguage
public import Papers.arxiv_2212_01301.Section3
import Cslib.Computability.Automata.TwoWayNA.Basic

/-!
# Restricted Checking Stack Automata (`RNCSA`) and Proposition `prop-reg` (Section 4)

This module formalizes restricted (no-read) checking stack automata (`RNCSA`, `main.tex:578-626`)
from Section 4 of Ibarra–McQuillan (`arXiv:2212.01301`) and proves **Proposition `prop-reg`**
(`rncsaFamily = regFamily`, `main.tex:604`) via a two-way nondeterministic automaton simulation
(`Cslib.Automata.TwoWayNA`).

## Main definitions

* `Papers.arxiv_2212_01301.StackCell`: stack tape symbols (`leftEnd`, `sym g`, `rightEnd`).
* `Papers.arxiv_2212_01301.RNCSA`: restricted nondeterministic checking stack automaton.
* `Papers.arxiv_2212_01301.rncsaFamily`: the language family `RNCSA`.

## Main results

* `Papers.arxiv_2212_01301.prop_reg_rncsa`: **Proposition `prop-reg`** (`main.tex:604`) —
  `rncsaFamily = regFamily` (hence a full trio of semilinear languages).
-/

public section

namespace Papers.arxiv_2212_01301

open Cslib.Language Cslib.Automata

/-! ### Stack Cells and Restricted Checking Stack Automata (`RNCSA`) -/

/-- Symbols visible to the two-way read-only stack head of a checking stack automaton:
the bottom endmarker `leftEnd`, a stack symbol `sym g`, or the top endmarker `rightEnd`. -/
inductive StackCell (Γ : Type*) : Type _
  | leftEnd
  | sym (g : Γ)
  | rightEnd
  deriving DecidableEq

/-- A finite-state restricted (no-read) nondeterministic checking stack automaton (`RNCSA`,
`main.tex:578-587`). During phase 1 (the write phase) it reads input symbols left-to-right and
appends finite strings onto the stack without reading the stack; once the entire input has been
consumed, it enters phase 2 and explores the frozen stack (delimited by `leftEnd` and `rightEnd`)
with a two-way read-only head. -/
structure RNCSA (Q Γ A : Type*) where
  /-- Initial control state. -/
  init : Q
  /-- Set of accepting states (checked in the read-only phase after reaching end-of-input). -/
  accept : Set Q
  /-- Finite list of write-phase transitions `(q, a?, q', push)`. -/
  writeRules : List (Q × Option A × Q × List Γ)
  /-- Read-only two-way transitions `(q, cell, dir, q')` on the frozen stack. -/
  readStep : Set (Q × StackCell Γ × SignType × Q)

namespace RNCSA

variable {Q Γ A : Type*}

/-- Stack tape `leftEnd :: s.map sym ++ [rightEnd]` seen by the two-way read head. -/
def stackTape (s : List Γ) : List (StackCell Γ) :=
  StackCell.leftEnd :: s.map StackCell.sym ++ [StackCell.rightEnd]

lemma stackTape_length (s : List Γ) : (stackTape s).length = s.length + 2 := by
  simp [stackTape]

lemma stackTape_getElem?_zero (s : List Γ) : (stackTape s)[0]? = some .leftEnd := by
  simp [stackTape]

lemma stackTape_getElem?_succ (s : List Γ) {m : ℕ} (hm : m < s.length) :
    (stackTape s)[m + 1]? = some (.sym (s[m]'hm)) := by
  simp only [stackTape, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp [hm]), List.getElem?_map, List.getElem?_eq_getElem hm]; rfl

lemma stackTape_getElem?_last (s : List Γ) : (stackTape s)[s.length + 1]? = some .rightEnd := by
  simp only [stackTape, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]; simp

/-- One write-phase step of an `RNCSA`: consumes `a?` from the remaining input and appends
`push` onto the top (right end) of the stack. -/
inductive WriteStep (M : RNCSA Q Γ A) :
    Q × List A × List Γ → Q × List A × List Γ → Prop
  | consume {q q' : Q} {a : A} {w : List A} {s push : List Γ}
      (hr : (q, some a, q', push) ∈ M.writeRules) :
      WriteStep M (q, a :: w, s) (q', w, s ++ push)
  | eps {q q' : Q} {w : List A} {s push : List Γ}
      (hr : (q, none, q', push) ∈ M.writeRules) :
      WriteStep M (q, w, s) (q', w, s ++ push)

/-- Multi-step write-phase reachability. -/
abbrev WriteSteps (M : RNCSA Q Γ A) := Relation.ReflTransGen (WriteStep M)

/-- One read-phase step of an `RNCSA` on a frozen stack `s`: reads `(stackTape s)[pos]` and moves
the head by `dir ∈ {-1, 0, +1}` while staying within `0 ≤ pos' < s.length + 2`. -/
def ReadStep (M : RNCSA Q Γ A) (s : List Γ) (c c' : Q × Fin (s.length + 2)) : Prop :=
  ∃ (cell : StackCell Γ) (dir : SignType),
    (stackTape s)[c.2.1]? = some cell ∧
    (c.1, cell, dir, c'.1) ∈ M.readStep ∧
    (c'.2.1 : ℤ) = (c.2.1 : ℤ) + (dir.cast : ℤ)

/-- Multi-step read-phase reachability on a frozen stack `s`. -/
abbrev ReadSteps (M : RNCSA Q Γ A) (s : List Γ) := Relation.ReflTransGen (ReadStep M s)

/-- Language accepted by an `RNCSA`: from `(init, w, [])`, perform write steps to `(q₁, [], s)`
at end of input, then enter the stack at `rightEnd` (`pos = s.length + 1`) and perform read steps
to an accepting state `q₂`. -/
def language (M : RNCSA Q Γ A) : Language A :=
  { w | ∃ (q₁ : Q) (s : List Γ) (q₂ : Q) (pos : Fin (s.length + 2)),
      M.WriteSteps (M.init, w, []) (q₁, [], s) ∧
      M.ReadSteps s (q₁, ⟨s.length + 1, by omega⟩) (q₂, pos) ∧
      q₂ ∈ M.accept }

end RNCSA

/-- The family `RNCSA` of languages accepted by finite-state restricted checking stack automata. -/
def rncsaFamily : LanguageFamily :=
  ⟨fun A _ => { L | ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (M : RNCSA Q Γ A),
      M.language = L }⟩

lemma mem_rncsaFamily_iff {A : Type} [Finite A] {L : Language A} :
    L ∈ rncsaFamily.mem A ↔
      ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (M : RNCSA Q Γ A), M.language = L :=
  Iff.rfl

/-! ### Proposition `prop-reg` (`main.tex:604`): `RNCSA = REG` -/

/-- Every regular language is accepted by an `RNCSA` (with empty stack alphabet). -/
theorem regFamily_le_rncsaFamily : regFamily ≤ rncsaFamily := by
  intro A hA L hL
  obtain ⟨S, hS, dfa, hdfa⟩ := IsRegular.iff_dfa.mp (mem_regFamily_iff.mp hL)
  have : Fintype S := Fintype.ofFinite S
  have : Fintype A := Fintype.ofFinite A
  let rules : List (S × Option A × S × List Empty) :=
    ((Finset.univ : Finset (S × A)).toList).map fun p =>
      (p.1, some p.2, dfa.tr p.1 p.2, [])
  let M : RNCSA S Empty A := {
    init := dfa.start
    accept := dfa.accept
    writeRules := rules
    readStep := ∅
  }
  refine ⟨S, Empty, hS, inferInstance, M, ?_⟩
  ext w
  rw [← hdfa]
  show w ∈ M.language ↔ w ∈ Acceptor.language dfa
  have hsteps : ∀ (q : S) (u : List A),
      M.WriteSteps (q, u, []) (dfa.mtr q u, [], []) := by
    intro q u
    induction u generalizing q with
    | nil => exact Relation.ReflTransGen.refl
    | cons a u ih =>
      refine Relation.ReflTransGen.head ?_ (ih (dfa.tr q a))
      have hr : (q, some a, dfa.tr q a, ([] : List Empty)) ∈ M.writeRules := by
        simp only [M, rules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨(q, a), rfl⟩
      simpa using RNCSA.WriteStep.consume (M := M) (w := u) (s := []) hr
  have hback : ∀ {c₁ c₂ : S × List A × List Empty},
      M.WriteSteps c₁ c₂ → c₂.2.1 = [] → dfa.mtr c₁.1 c₁.2.1 = c₂.1 := by
    intro c₁ c₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro hnil; rw [hnil]; rfl
    | @head a b hstep _ ih =>
      intro hnil
      cases hstep with
      | consume hr =>
        simp only [M, rules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
          Prod.mk.injEq, Option.some.injEq] at hr
        rcases hr with ⟨⟨q₀, a₀⟩, rfl, rfl, rfl, _⟩
        exact ih hnil
      | eps hr =>
        simp only [M, rules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
          Prod.mk.injEq, reduceCtorEq] at hr
        rcases hr with ⟨_, _, hcontra, _⟩
        exact False.elim hcontra
  constructor
  · rintro ⟨q₁, s, q₂, pos, hw, hr, hacc⟩
    have hq1 : dfa.mtr dfa.start w = q₁ := hback hw rfl
    have hq2 : q₁ = q₂ := by
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ => rcases hstep with ⟨_, _, _, hfalse, _⟩; exact False.elim hfalse
    change dfa.mtr dfa.start w ∈ dfa.accept
    rw [hq1, hq2]; exact hacc
  · intro hacc
    exact ⟨dfa.mtr dfa.start w, [], dfa.mtr dfa.start w, ⟨1, by omega⟩,
      hsteps dfa.start w, .refl, hacc⟩

/-- Tape symbols for the `TwoWayNA` simulation of an `RNCSA` in Proposition `prop-reg`. -/
private inductive SimTape (A Γ : Type) : Type
  | leftM
  | inSym (a : A)
  | stSym (g : Γ)
  | rightM
  deriving DecidableEq

private instance {A Γ : Type} [Finite A] [Finite Γ] : Finite (SimTape A Γ) := by
  let f : SimTape A Γ → Unit ⊕ A ⊕ Γ ⊕ Unit := fun
    | .leftM => Sum.inl ()
    | .inSym a => Sum.inr (Sum.inl a)
    | .stSym g => Sum.inr (Sum.inr (Sum.inl g))
    | .rightM => Sum.inr (Sum.inr (Sum.inr ()))
  refine Finite.of_injective f fun x y hxy => ?_
  cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
  all_goals first | rfl | exact congrArg _ hxy

/-- Control states for the `TwoWayNA` simulation of an `RNCSA`. -/
private inductive SimState (Q : Type) (nRules maxPush : ℕ) : Type
  | initVerify
  | writeState (q : Q)
  | pushCheck (r : Fin nRules) (idx : Fin (maxPush + 1))
  | readState (q : Q)
  | skipRight (q : Q)
  | skipLeft (q : Q)
  | goRightAccept
  | acceptFinal

private instance {Q : Type} [Finite Q] {nRules maxPush : ℕ} :
    Finite (SimState Q nRules maxPush) := by
  let f : SimState Q nRules maxPush →
      Unit ⊕ Q ⊕ (Fin nRules × Fin (maxPush + 1)) ⊕ Q ⊕ Q ⊕ Q ⊕ Unit ⊕ Unit := fun
    | .initVerify => Sum.inl ()
    | .writeState q => Sum.inr (Sum.inl q)
    | .pushCheck r i => Sum.inr (Sum.inr (Sum.inl (r, i)))
    | .readState q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
    | .skipRight q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))
    | .skipLeft q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))
    | .goRightAccept => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
    | .acceptFinal => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
  refine Finite.of_injective f fun x y hxy => ?_
  cases x <;> cases y <;>
    simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hxy
  all_goals first | rfl | exact congrArg _ hxy | (rcases hxy with ⟨rfl, rfl⟩; rfl)

private def simTapeProj {A Γ : Type} : Language.Hom (SimTape A Γ) A :=
  Language.Hom.lift fun
    | .inSym a => [a]
    | .leftM | .stSym _ | .rightM => []

private lemma simTapeProj_inSym {A Γ : Type} (a : A) :
    simTapeProj ([SimTape.inSym (Γ := Γ) a]) = [a] := by
  simp [simTapeProj, Language.Hom.lift_eq_flatMap]

private lemma simTapeProj_nonIn {A Γ : Type} (x : SimTape A Γ)
    (hx : ∀ a, x ≠ .inSym a) : simTapeProj [x] = [] := by
  cases x with
  | inSym a => exact absurd rfl (hx a)
  | leftM | stSym _ | rightM => simp [simTapeProj, Language.Hom.lift_eq_flatMap]

private def simTapeToStack {A Γ : Type} : List (SimTape A Γ) → List Γ
  | [] => []
  | .stSym g :: rest => g :: simTapeToStack rest
  | _ :: rest => simTapeToStack rest

private def simTapeToCell {A Γ : Type} : SimTape A Γ → Option (StackCell Γ)
  | .leftM => some .leftEnd
  | .stSym g => some (.sym g)
  | .rightM => some .rightEnd
  | .inSym _ => none

/-- Number of non-`inSym` (stack or endmarker) cells strictly before index `idx` in `tape`. -/
private def cellRank {A Γ : Type} (tape : List (SimTape A Γ)) (idx : ℕ) : ℕ :=
  ((tape.take idx).filterMap simTapeToCell).length

private lemma simTapeToStack_append {A Γ : Type} (u v : List (SimTape A Γ)) :
    simTapeToStack (u ++ v) = simTapeToStack u ++ simTapeToStack v := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> simp [simTapeToStack, ih]

private lemma simTapeToStack_map_stSym {A Γ : Type} (s : List Γ) :
    simTapeToStack (s.map (SimTape.stSym (A := A))) = s := by
  induction s with
  | nil => rfl
  | cons g s ih => simp [simTapeToStack, ih]

private lemma simTapeProj_map_stSym {A Γ : Type} (s : List Γ) :
    simTapeProj (s.map (SimTape.stSym (A := A))) = [] := by
  induction s with
  | nil => simp
  | cons g s ih =>
    rw [List.map_cons, Language.Hom.map_cons, simTapeProj_nonIn _ (by simp), ih, List.nil_append]

private lemma filterMap_simTapeToCell_clean {A Γ : Type} {segs : List (SimTape A Γ)}
    (hclean : ∀ x ∈ segs, x ≠ .leftM ∧ x ≠ .rightM) :
    segs.filterMap simTapeToCell = (simTapeToStack segs).map StackCell.sym := by
  induction segs with
  | nil => rfl
  | cons x segs ih =>
    have htail : ∀ y ∈ segs, y ≠ .leftM ∧ y ≠ .rightM :=
      fun y hy => hclean y (List.mem_cons_of_mem x hy)
    have hx := hclean x List.mem_cons_self
    cases x with
    | leftM => exact absurd rfl hx.1
    | rightM => exact absurd rfl hx.2
    | inSym a =>
      rw [List.filterMap_cons, show simTapeToCell (.inSym a) = none from rfl]
      exact ih htail
    | stSym g =>
      rw [List.filterMap_cons, show simTapeToCell (.stSym g) = some (.sym g) from rfl]
      simp [simTapeToStack, ih htail]

private lemma filterMap_bracketed {A Γ : Type} {segs : List (SimTape A Γ)}
    (hclean : ∀ x ∈ segs, x ≠ .leftM ∧ x ≠ .rightM) :
    ([SimTape.leftM] ++ segs ++ [SimTape.rightM]).filterMap simTapeToCell =
      RNCSA.stackTape (simTapeToStack segs) := by
  simp [List.filterMap_append, simTapeToCell, filterMap_simTapeToCell_clean hclean,
    RNCSA.stackTape]

private lemma cellRank_succ_none {A Γ : Type} {tape : List (SimTape A Γ)} {i : ℕ}
    {a : A} (hget : tape[i]? = some (.inSym a)) :
    cellRank tape (i + 1) = cellRank tape i := by
  have hi : i < tape.length := (List.getElem?_eq_some_iff.mp hget).1
  have hval : tape[i]'hi = .inSym a := (List.getElem?_eq_some_iff.mp hget).2
  simp [cellRank, List.take_succ_eq_append_getElem hi, hval, List.filterMap_append, simTapeToCell]

private lemma cellRank_succ_some {A Γ : Type} {tape : List (SimTape A Γ)} {i : ℕ}
    {x : SimTape A Γ} {c : StackCell Γ}
    (hget : tape[i]? = some x) (hc : simTapeToCell x = some c) :
    cellRank tape (i + 1) = cellRank tape i + 1 := by
  have hi : i < tape.length := (List.getElem?_eq_some_iff.mp hget).1
  have hval : tape[i]'hi = x := (List.getElem?_eq_some_iff.mp hget).2
  simp [cellRank, List.take_succ_eq_append_getElem hi, hval, List.filterMap_append, hc]

private lemma filterMap_getElem_cellRank {A Γ : Type} {tape : List (SimTape A Γ)} {i : ℕ}
    {x : SimTape A Γ} {c : StackCell Γ}
    (hget : tape[i]? = some x) (hc : simTapeToCell x = some c) :
    (tape.filterMap simTapeToCell)[cellRank tape i]? = some c := by
  have hi : i < tape.length := (List.getElem?_eq_some_iff.mp hget).1
  have hval : tape[i]'hi = x := (List.getElem?_eq_some_iff.mp hget).2
  have hsp : tape = tape.take i ++ x :: tape.drop (i + 1) := by
    rw [← hval, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => arg 1; rw [hsp]
  rw [List.filterMap_append, List.filterMap_cons_some hc]
  dsimp only [cellRank]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

private lemma cellRank_mono {A Γ : Type} (tape : List (SimTape A Γ)) {i j : ℕ} (hij : i ≤ j) :
    cellRank tape i ≤ cellRank tape j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < tape.length
    · refine le_trans ih ?_
      simp only [cellRank, Nat.succ_eq_add_one, List.take_succ_eq_append_getElem hm,
        List.filterMap_append, List.length_append]
      exact Nat.le_add_right _ _
    · have h1 : tape.take (m + 1) = tape.take m := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp only [cellRank, Nat.succ_eq_add_one, h1]; exact ih

private lemma exists_idx_of_cellRank {A Γ : Type} (tape : List (SimTape A Γ))
    {k : ℕ} (hk : k < (tape.filterMap simTapeToCell).length) :
    ∃ (i : Fin tape.length) (x : SimTape A Γ) (c : StackCell Γ),
      tape[i.1]? = some x ∧ simTapeToCell x = some c ∧ cellRank tape i.1 = k := by
  have hex : ∃ i, k < cellRank tape (i + 1) := by
    refine ⟨tape.length, ?_⟩
    simp [cellRank, List.take_of_length_le (by omega : tape.length ≤ tape.length + 1), hk]
  classical
  set i := Nat.find hex
  have hi_gt : k < cellRank tape (i + 1) := Nat.find_spec hex
  change k < cellRank tape (i + 1) at hi_gt
  have hi_le : cellRank tape i ≤ k := by
    cases hi : i with
    | zero => simp [cellRank]
    | succ m =>
      have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
      change ¬ (k < cellRank tape (m + 1)) at hmin
      omega
  have hi_lt : i < tape.length := by
    by_contra hge
    have h1 : tape.take (i + 1) = tape.take i := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have h2 : cellRank tape (i + 1) = cellRank tape i := by simp [cellRank, h1]
    omega
  have hget : tape[i]? = some (tape[i]'hi_lt) := List.getElem?_eq_getElem hi_lt
  cases hc : simTapeToCell (tape[i]'hi_lt) with
  | none =>
    have hnone : ∃ a, tape[i]'hi_lt = .inSym a := by
      cases hx : tape[i]'hi_lt <;> simp [hx, simTapeToCell] at hc
      exact ⟨_, rfl⟩
    rcases hnone with ⟨a, ha⟩
    have hsame := cellRank_succ_none (hget.trans (congrArg some ha))
    omega
  | some c =>
    have hsucc := cellRank_succ_some hget hc
    have hreq : cellRank tape i = k := by omega
    exact ⟨⟨i, hi_lt⟩, tape[i]'hi_lt, c, hget, hc, hreq⟩

private lemma between_cells_inSym {A Γ : Type} {tape : List (SimTape A Γ)} {i j m : ℕ}
    (hij : i < m) (hmj : m < j) (hj : j ≤ tape.length)
    (hrank : cellRank tape (i + 1) = cellRank tape j) :
    ∃ a : A, tape[m]? = some (.inSym a) := by
  have hm : m < tape.length := by omega
  have hget : tape[m]? = some (tape[m]'hm) := List.getElem?_eq_getElem hm
  cases hc : simTapeToCell (tape[m]'hm) with
  | none =>
    cases hx : tape[m]'hm <;> simp [hx, simTapeToCell] at hc
    exact ⟨_, hget.trans (congrArg some hx)⟩
  | some c =>
    have h1 := cellRank_mono tape (show i + 1 ≤ m by omega)
    have h2 := cellRank_succ_some hget hc
    have h3 := cellRank_mono tape (show m + 1 ≤ j by omega)
    omega

/-- Stepping left from `b + 1` (with `cellRank = target + 1`) to `b` satisfies the `skipLeft`
cell-rank invariant. -/
private lemma skipLeft_inv_of_pred {A Γ : Type} {tape : List (SimTape A Γ)} {b target : ℕ}
    (hb : b < tape.length) (hrank : cellRank tape (b + 1) = target + 1) :
    ((∃ ch, tape[b]? = some (.inSym ch)) ∧ cellRank tape b = target + 1) ∨
    (∃ xb cb, tape[b]? = some xb ∧ simTapeToCell xb = some cb ∧ cellRank tape b = target) := by
  have hbget : tape[b]? = some (tape[b]'hb) := List.getElem?_eq_getElem hb
  cases hc : simTapeToCell (tape[b]'hb) with
  | none =>
    cases hxb : tape[b]'hb <;> simp [hxb, simTapeToCell] at hc
    have hg := hbget.trans (congrArg some hxb)
    exact Or.inl ⟨⟨_, hg⟩, by rw [← cellRank_succ_none hg, hrank]⟩
  | some cb =>
    have hr := cellRank_succ_some hbget hc
    exact Or.inr ⟨tape[b]'hb, cb, hbget, hc, by omega⟩

/-- Build the `TwoWayNA` simulating an `RNCSA M` on bracketed write-phase transcripts
`[leftM] ++ segs ++ [rightM]`. -/
private def rncsaToTwoWayNA {Q Γ A : Type} (M : RNCSA Q Γ A) :
    TwoWayNA (SimState Q M.writeRules.length
      (M.writeRules.foldl (fun m r => max m r.2.2.2.length) 0)) (SimTape A Γ) :=
  let maxP := M.writeRules.foldl (fun m r => max m r.2.2.2.length) 0
  { Tr := fun s x m s' =>
      match s with
      | .initVerify =>
        x = .leftM ∧ m = .pos ∧ s' = .writeState M.init
      | .writeState q =>
        (∃ (r : Fin M.writeRules.length) (a : A),
          (M.writeRules[r]).1 = q ∧ (M.writeRules[r]).2.1 = some a ∧
          x = .inSym a ∧ m = .pos ∧ s' = .pushCheck r ⟨0, Nat.zero_lt_succ _⟩) ∨
        (∃ (r : Fin M.writeRules.length),
          (M.writeRules[r]).1 = q ∧ (M.writeRules[r]).2.1 = none ∧
          x ≠ .leftM ∧ m = .zero ∧ s' = .pushCheck r ⟨0, Nat.zero_lt_succ _⟩) ∨
        (x = .rightM ∧ m = .zero ∧ s' = .readState q)
      | .pushCheck r idx =>
        let rule := M.writeRules[r]
        if hlt : idx.1 < rule.2.2.2.length then
          x = .stSym (rule.2.2.2[idx.1]'hlt) ∧ m = .pos ∧
          ∃ hlt' : idx.1 + 1 < maxP + 1, s' = .pushCheck r ⟨idx.1 + 1, hlt'⟩
        else
          x ≠ .leftM ∧ m = .zero ∧ s' = .writeState rule.2.2.1
      | .readState q =>
        (∃ q', match x with
          | .leftM => m ≠ .neg ∧ (q, .leftEnd, m, q') ∈ M.readStep ∧
              s' = match m with | .pos => .skipRight q' | _ => .readState q'
          | .stSym g => (q, .sym g, m, q') ∈ M.readStep ∧
              s' = match m with
                | .pos => .skipRight q'
                | .neg => .skipLeft q'
                | .zero => .readState q'
          | .rightM => m ≠ .pos ∧ (q, .rightEnd, m, q') ∈ M.readStep ∧
              s' = match m with | .neg => .skipLeft q' | _ => .readState q'
          | .inSym _ => False) ∨
        (q ∈ M.accept ∧ m = .zero ∧ s' = .goRightAccept)
      | .skipRight q =>
        match x with
        | .inSym _ => m = .pos ∧ s' = .skipRight q
        | _ => m = .zero ∧ s' = .readState q
      | .skipLeft q =>
        match x with
        | .inSym _ => m = .neg ∧ s' = .skipLeft q
        | _ => m = .zero ∧ s' = .readState q
      | .goRightAccept =>
        match x with
        | .rightM => m = .pos ∧ s' = .acceptFinal
        | _ => m = .pos ∧ s' = .goRightAccept
      | .acceptFinal => False
    start := { .initVerify }
    accept := { .acceptFinal } }

private lemma foldl_max_ge {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun m a => max m (f a)) init ∧
    ∀ a ∈ l, f a ≤ l.foldl (fun m a => max m (f a)) init := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f x))
    refine ⟨le_trans (le_max_left _ _) h1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hal
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a hal

private lemma toCfgNA_step_mk {State Symbol : Type*} {a : TwoWayNA State Symbol}
    {input : List Symbol} {q q' : State} {p p' : Fin (input.length + 1)}
    {x : Symbol} {m : SignType}
    (hx : input[p.1]? = some x) (htr : a.Tr q x m q')
    (hpos : (p'.1 : ℤ) = (p.1 : ℤ) + (m.cast : ℤ)) :
    (a.toCfgNA input).Tr ⟨input, q, p⟩ (x, m) ⟨input, q', p'⟩ :=
  ⟨rfl, hx.symm, htr, hpos⟩

/-- Forward simulation of `M.ReadSteps` by `rncsaToTwoWayNA M` on a bracketed tape. -/
private lemma rncsaToTwoWayNA_forward_read {Q Γ A : Type} (M : RNCSA Q Γ A)
    {segs : List (SimTape A Γ)}
    (hclean : ∀ x ∈ segs, x ≠ .leftM ∧ x ≠ .rightM)
    {c₁ c₂ : Q × Fin ((simTapeToStack segs).length + 2)}
    (hread : M.ReadSteps (simTapeToStack segs) c₁ c₂) :
    let tape : List (SimTape A Γ) := [.leftM] ++ segs ++ [.rightM]
    ∀ (i₁ : Fin tape.length) (x₁ : SimTape A Γ) (cell₁ : StackCell Γ),
      tape[i₁.1]? = some x₁ → simTapeToCell x₁ = some cell₁ → cellRank tape i₁.1 = c₁.2.1 →
      ∃ (i₂ : Fin tape.length) (x₂ : SimTape A Γ) (cell₂ : StackCell Γ) (μs : _),
        tape[i₂.1]? = some x₂ ∧ simTapeToCell x₂ = some cell₂ ∧ cellRank tape i₂.1 = c₂.2.1 ∧
        ((rncsaToTwoWayNA M).toCfgNA tape).MTr
          ⟨tape, .readState c₁.1, ⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩⟩ μs
          ⟨tape, .readState c₂.1, ⟨i₂.1, Nat.lt_succ_of_lt i₂.2⟩⟩ := by
  intro tape
  have hfm : tape.filterMap simTapeToCell = RNCSA.stackTape (simTapeToStack segs) :=
    filterMap_bracketed hclean
  have hfm_len : (tape.filterMap simTapeToCell).length = (simTapeToStack segs).length + 2 := by
    rw [hfm, RNCSA.stackTape_length]
  have hskipR : ∀ (q : Q) {a b : ℕ} (hab : a ≤ b) (hb : b < tape.length)
      {xb : SimTape A Γ} {cb : StackCell Γ}
      (_hgetb : tape[b]? = some xb) (_hcb : simTapeToCell xb = some cb)
      (_hmid : ∀ m, a ≤ m → m < b → ∃ ch, tape[m]? = some (.inSym ch)),
      ∃ μs, ((rncsaToTwoWayNA M).toCfgNA tape).MTr
        ⟨tape, .skipRight q, ⟨a, by omega⟩⟩ μs
        ⟨tape, .readState q, ⟨b, by omega⟩⟩ := by
    intro q a b hab hb xb cb hgetb hcb hmid
    generalize hd : b - a = d
    induction d generalizing a with
    | zero =>
      have hba : a = b := by omega
      subst hba
      refine ⟨[(xb, .zero)], Cslib.LTS.MTr.stepL (toCfgNA_step_mk hgetb ?_ (by simp))
        Cslib.LTS.MTr.refl⟩
      show (rncsaToTwoWayNA M).Tr (.skipRight q) xb .zero (.readState q)
      cases xb with
      | inSym _ => simp [simTapeToCell] at hcb
      | leftM | stSym _ | rightM => exact ⟨rfl, rfl⟩
    | succ d ih =>
      obtain ⟨ch, hch⟩ := hmid a le_rfl (by omega)
      have hst : ((rncsaToTwoWayNA M).toCfgNA tape).Tr
          ⟨tape, .skipRight q, ⟨a, by omega⟩⟩ (.inSym ch, .pos)
          ⟨tape, .skipRight q, ⟨a + 1, by omega⟩⟩ :=
        toCfgNA_step_mk hch ⟨rfl, rfl⟩ (by simp)
      obtain ⟨μs, hrest⟩ :=
        ih (a := a + 1) (by omega) (fun m hm1 hm2 => hmid m (by omega) hm2) (by omega)
      exact ⟨(.inSym ch, .pos) :: μs, Cslib.LTS.MTr.stepL hst hrest⟩
  have hskipL : ∀ (q : Q) {a b : ℕ} (hab : a ≤ b) (hb : b < tape.length)
      {xa : SimTape A Γ} {ca : StackCell Γ}
      (_hgeta : tape[a]? = some xa) (_hca : simTapeToCell xa = some ca)
      (_hmid : ∀ m, a < m → m ≤ b → ∃ ch, tape[m]? = some (.inSym ch)),
      ∃ μs, ((rncsaToTwoWayNA M).toCfgNA tape).MTr
        ⟨tape, .skipLeft q, ⟨b, by omega⟩⟩ μs
        ⟨tape, .readState q, ⟨a, by omega⟩⟩ := by
    intro q a b hab hb xa ca hgeta hca hmid
    generalize hd : b - a = d
    induction d generalizing b with
    | zero =>
      have hba : b = a := by omega
      subst hba
      refine ⟨[(xa, .zero)], Cslib.LTS.MTr.stepL (toCfgNA_step_mk hgeta ?_ (by simp))
        Cslib.LTS.MTr.refl⟩
      show (rncsaToTwoWayNA M).Tr (.skipLeft q) xa .zero (.readState q)
      cases xa with
      | inSym _ => simp [simTapeToCell] at hca
      | leftM | stSym _ | rightM => exact ⟨rfl, rfl⟩
    | succ d ih =>
      obtain ⟨ch, hch⟩ := hmid b (by omega) le_rfl
      have hst : ((rncsaToTwoWayNA M).toCfgNA tape).Tr
          ⟨tape, .skipLeft q, ⟨b, by omega⟩⟩ (.inSym ch, .neg)
          ⟨tape, .skipLeft q, ⟨b - 1, by omega⟩⟩ :=
        toCfgNA_step_mk hch ⟨rfl, rfl⟩ (by simp; omega)
      obtain ⟨μs, hrest⟩ := ih (b := b - 1) (by omega) (by omega)
        (fun m hm1 hm2 => hmid m hm1 (by omega)) (by omega)
      exact ⟨(.inSym ch, .neg) :: μs, Cslib.LTS.MTr.stepL hst hrest⟩
  induction hread using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro i₁ x₁ cell₁ hget₁ hc₁ hrank₁
    exact ⟨i₁, x₁, cell₁, [], hget₁, hc₁, hrank₁, Cslib.LTS.MTr.refl⟩
  | @head c₁ cₘ hstep _ ih =>
    intro i₁ x₁ cell₁ hget₁ hc₁ hrank₁
    rcases hstep with ⟨cell, dir, hcell, htr, hpos_eq⟩
    have hcell_eq : cell = cell₁ := by
      have h1 := filterMap_getElem_cellRank hget₁ hc₁
      rw [hfm, hrank₁, hcell] at h1
      exact Option.some.inj h1
    subst hcell_eq
    obtain ⟨iₘ, xₘ, cellₘ, hgetₘ, hcₘ, hrankₘ⟩ :=
      exists_idx_of_cellRank tape (show cₘ.2.1 < (tape.filterMap simTapeToCell).length by
        rw [hfm_len]; exact cₘ.2.2)
    have hstep_sim : ∃ μ₁, ((rncsaToTwoWayNA M).toCfgNA tape).MTr
        ⟨tape, .readState c₁.1, ⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩⟩ μ₁
        ⟨tape, .readState cₘ.1, ⟨iₘ.1, Nat.lt_succ_of_lt iₘ.2⟩⟩ := by
      cases dir with
      | zero =>
        have hpos_same : cₘ.2.1 = c₁.2.1 := by
          have : (cₘ.2.1 : ℤ) = (c₁.2.1 : ℤ) := by simpa using hpos_eq
          omega
        have hi_eq : iₘ.1 = i₁.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := cellRank_succ_some hgetₘ hcₘ
            have h2 := cellRank_mono tape (show iₘ.1 + 1 ≤ i₁.1 by omega)
            omega
          · have h1 := cellRank_succ_some hget₁ hc₁
            have h2 := cellRank_mono tape (show i₁.1 + 1 ≤ iₘ.1 by omega)
            omega
        have htrA : (rncsaToTwoWayNA M).Tr (.readState c₁.1) x₁ .zero (.readState cₘ.1) := by
          left; refine ⟨cₘ.1, ?_⟩
          cases x₁ with
          | inSym _ => simp only [simTapeToCell, reduceCtorEq] at hc₁
          | leftM => simp only [simTapeToCell,
            Option.some.injEq] at hc₁; subst hc₁; exact ⟨by decide, htr, rfl⟩
          | stSym g => simp only [simTapeToCell, Option.some.injEq] at hc₁; subst hc₁; exact ⟨htr,
            rfl⟩
          | rightM => simp only [simTapeToCell,
            Option.some.injEq] at hc₁; subst hc₁; exact ⟨by decide, htr, rfl⟩
        refine ⟨[(x₁, .zero)], Cslib.LTS.MTr.stepL
          (toCfgNA_step_mk hget₁ htrA (by simp [hi_eq])) Cslib.LTS.MTr.refl⟩
      | pos =>
        have hpos_inc : cₘ.2.1 = c₁.2.1 + 1 := by
          have : (cₘ.2.1 : ℤ) = (c₁.2.1 : ℤ) + 1 := by simpa using hpos_eq
          omega
        have hi_lt : i₁.1 < iₘ.1 := by
          by_contra hge
          have h1 := cellRank_mono tape (show iₘ.1 ≤ i₁.1 by omega)
          omega
        have htrA : (rncsaToTwoWayNA M).Tr (.readState c₁.1) x₁ .pos (.skipRight cₘ.1) := by
          left; refine ⟨cₘ.1, ?_⟩
          cases x₁ with
          | inSym _ => simp only [simTapeToCell, reduceCtorEq] at hc₁
          | leftM => simp only [simTapeToCell,
            Option.some.injEq] at hc₁; subst hc₁; exact ⟨by decide, htr, rfl⟩
          | stSym g => simp only [simTapeToCell, Option.some.injEq] at hc₁; subst hc₁; exact ⟨htr,
            rfl⟩
          | rightM =>
            have hti : i₁.1 = segs.length + 1 := by
              have hlt_len := i₁.2
              have htl : tape.length = segs.length + 2 := by simp [tape]
              by_contra hne
              cases hi0 : i₁.1 with
              | zero => rw [hi0] at hget₁; simp [tape] at hget₁
              | succ m =>
                have hm : m < segs.length := by omega
                have hxm : tape[m + 1]? = some (segs[m]'hm) := by
                  simp [tape, List.getElem?_append_left hm, List.getElem?_eq_getElem hm]
                rw [hi0, hxm] at hget₁
                exact (hclean _ (List.getElem_mem hm)).2 (Option.some.inj hget₁)
            have htk : tape.take (segs.length + 1) = [.leftM] ++ segs := by
              rw [show segs.length + 1 = ([SimTape.leftM] ++ segs).length by simp]
              exact List.take_left
            have hlast : cellRank tape i₁.1 = (simTapeToStack segs).length + 1 := by
              rw [hti, cellRank, htk, List.filterMap_append, filterMap_simTapeToCell_clean hclean]
              simp [simTapeToCell]
            have := cₘ.2.2; omega
        have hst1 : ((rncsaToTwoWayNA M).toCfgNA tape).Tr
            ⟨tape, .readState c₁.1, ⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩⟩ (x₁, .pos)
            ⟨tape, .skipRight cₘ.1, ⟨i₁.1 + 1, by omega⟩⟩ :=
          toCfgNA_step_mk hget₁ htrA (by simp)
        have hmid : ∀ m, i₁.1 + 1 ≤ m → m < iₘ.1 → ∃ ch, tape[m]? = some (.inSym ch) := by
          intro m hm1 hm2
          exact between_cells_inSym (i := i₁.1) (j := iₘ.1) (by omega) hm2 (le_of_lt iₘ.2)
            (by rw [cellRank_succ_some hget₁ hc₁, hrank₁, hrankₘ, hpos_inc])
        obtain ⟨μs, hsk⟩ := hskipR cₘ.1 (by omega) iₘ.2 hgetₘ hcₘ hmid
        exact ⟨(x₁, .pos) :: μs, Cslib.LTS.MTr.stepL hst1 hsk⟩
      | neg =>
        have hpos_dec : cₘ.2.1 + 1 = c₁.2.1 := by
          have : (cₘ.2.1 : ℤ) = (c₁.2.1 : ℤ) + (-1 : ℤ) := by simpa using hpos_eq
          omega
        have hi_gt : iₘ.1 < i₁.1 := by
          by_contra hge
          have h1 := cellRank_mono tape (show i₁.1 ≤ iₘ.1 by omega)
          omega
        have htrA : (rncsaToTwoWayNA M).Tr (.readState c₁.1) x₁ .neg (.skipLeft cₘ.1) := by
          left; refine ⟨cₘ.1, ?_⟩
          cases x₁ with
          | inSym _ => simp only [simTapeToCell, reduceCtorEq] at hc₁
          | rightM => simp only [simTapeToCell,
            Option.some.injEq] at hc₁; subst hc₁; exact ⟨by decide, htr, rfl⟩
          | stSym g => simp only [simTapeToCell, Option.some.injEq] at hc₁; subst hc₁; exact ⟨htr,
            rfl⟩
          | leftM =>
            have hi0 : i₁.1 = 0 := by
              by_contra hne
              have hlt_len := i₁.2
              have htl : tape.length = segs.length + 2 := by simp [tape]
              by_cases hlast : i₁.1 = segs.length + 1
              · rw [hlast] at hget₁
                have hgt' : tape[segs.length + 1]? = some .rightM := by
                  simp only [tape]
                  rw [List.getElem?_append_right (by simp)]
                  simp
                rw [hgt'] at hget₁; cases hget₁
              · cases hi1 : i₁.1 with
                | zero => omega
                | succ m =>
                  have hm : m < segs.length := by omega
                  have hxm : tape[m + 1]? = some (segs[m]'hm) := by
                    simp [tape, List.getElem?_append_left hm, List.getElem?_eq_getElem hm]
                  rw [hi1, hxm] at hget₁
                  exact (hclean _ (List.getElem_mem hm)).1 (Option.some.inj hget₁)
            have : cellRank tape i₁.1 = 0 := by simp [hi0, cellRank]
            omega
        have hst1 : ((rncsaToTwoWayNA M).toCfgNA tape).Tr
            ⟨tape, .readState c₁.1, ⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩⟩ (x₁, .neg)
            ⟨tape, .skipLeft cₘ.1, ⟨i₁.1 - 1, by omega⟩⟩ :=
          toCfgNA_step_mk hget₁ htrA (by simp; omega)
        have hmid : ∀ m, iₘ.1 < m → m ≤ i₁.1 - 1 → ∃ ch, tape[m]? = some (.inSym ch) := by
          intro m hm1 hm2
          exact between_cells_inSym (i := iₘ.1) (j := i₁.1) hm1 (by omega) (le_of_lt i₁.2)
            (by rw [cellRank_succ_some hgetₘ hcₘ, hrankₘ, hrank₁, hpos_dec])
        obtain ⟨μs, hsk⟩ := hskipL cₘ.1 (by omega) (by omega) hgetₘ hcₘ hmid
        exact ⟨(x₁, .neg) :: μs, Cslib.LTS.MTr.stepL hst1 hsk⟩
    obtain ⟨μ₁, h1⟩ := hstep_sim
    obtain ⟨i₂, x₂, cell₂, μ₂, hget₂, hc₂, hrank₂, h2⟩ := ih iₘ xₘ cellₘ hgetₘ hcₘ hrankₘ
    exact ⟨i₂, x₂, cell₂, μ₁ ++ μ₂, hget₂, hc₂, hrank₂, Cslib.LTS.MTr.comp _ h1 h2⟩

/-- Phase-2 + Phase-3 backward invariant for `rncsaToTwoWayNA M`. -/
private lemma rncsaToTwoWayNA_backward_read {Q Γ A : Type} (M : RNCSA Q Γ A)
    {tape segs : List (SimTape A Γ)} {k : ℕ}
    (hk : k < tape.length) (htk : tape[k]? = some .rightM)
    (hclean : ∀ x ∈ segs, x ≠ .leftM ∧ x ≠ .rightM)
    (hpref : tape.take (k + 1) = [.leftM] ++ segs ++ [.rightM])
    {c₁ c₂ : TwoWayNACfg _ (SimTape A Γ)} {ms}
    (hmtr : ((rncsaToTwoWayNA M).toCfgNA tape).MTr c₁ ms c₂)
    (hc1in : c₁.input = tape) (hfc : c₂.state = .acceptFinal) (hpend : c₂.pos = Fin.last _)
    (hle : c₁.pos.1 ≤ k) :
    ∀ (p : Fin ((simTapeToStack segs).length + 2)) (q : Q),
      ((c₁.state = .readState q ∧
          ∃ x c, tape[c₁.pos.1]? = some x ∧ simTapeToCell x = some c ∧
            cellRank tape c₁.pos.1 = p.1) ∨
       (c₁.state = .skipRight q ∧ cellRank tape c₁.pos.1 = p.1) ∨
       (c₁.state = .skipLeft q ∧
          (((∃ ch, tape[c₁.pos.1]? = some (.inSym ch)) ∧ cellRank tape c₁.pos.1 = p.1 + 1) ∨
           (∃ x c, tape[c₁.pos.1]? = some x ∧ simTapeToCell x = some c ∧
             cellRank tape c₁.pos.1 = p.1)))) →
      k + 1 = tape.length ∧
        ∃ (q₂ : Q) (p₂ : Fin ((simTapeToStack segs).length + 2)),
          M.ReadSteps (simTapeToStack segs) (q, p) (q₂, p₂) ∧ q₂ ∈ M.accept := by
  let A' := rncsaToTwoWayNA M
  have hlen_pre : ([SimTape.leftM] ++ segs).length = k := by
    have hlen := congrArg List.length hpref
    rw [List.length_take, Nat.min_eq_left (by omega)] at hlen
    simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
  have hmid_clean : ∀ m, 0 < m → m < k →
      ∀ x, tape[m]? = some x → x ≠ .leftM ∧ x ≠ .rightM := by
    intro m hm0 hmk x heq
    have h1 : (tape.take (k + 1))[m]? = some x := by
      rw [List.getElem?_take_of_lt (by omega)]; exact heq
    rw [hpref, List.getElem?_append_left (by omega)] at h1
    cases m with
    | zero => omega
    | succ m' =>
      simp only [List.singleton_append, List.getElem?_cons_succ] at h1
      have hm' : m' < segs.length := by simp at hlen_pre; omega
      rw [List.getElem?_eq_getElem hm'] at h1
      exact (Option.some.inj h1) ▸ hclean _ (List.getElem_mem hm')
  have ht0 : tape[0]? = some .leftM := by
    have h1 : (tape.take (k + 1))[0]? = some .leftM := by rw [hpref]; simp
    rwa [List.getElem?_take_of_lt (by omega)] at h1
  have hnoR : ∀ m, m < k → tape[m]? ≠ some .rightM := fun m hm heq => by
    cases m with
    | zero => rw [ht0] at heq; cases heq
    | succ m' => exact (hmid_clean (m' + 1) (by omega) hm _ heq).2 rfl
  have hnoL : ∀ m, 0 < m → m ≤ k → tape[m]? ≠ some .leftM := fun m hm0 hmk heq => by
    by_cases hmk' : m = k
    · rw [hmk', htk] at heq; cases heq
    · exact (hmid_clean m hm0 (by omega) _ heq).1 rfl
  have hfm_pref : (tape.take (k + 1)).filterMap simTapeToCell =
      RNCSA.stackTape (simTapeToStack segs) := by
    rw [hpref]; exact filterMap_bracketed hclean
  have hget_stack : ∀ {m : ℕ} {x : SimTape A Γ} {c : StackCell Γ},
      m ≤ k → tape[m]? = some x → simTapeToCell x = some c →
      (RNCSA.stackTape (simTapeToStack segs))[cellRank tape m]? = some c := by
    intro m x c hm hget hc
    have h1 : (tape.take (k + 1))[m]? = some x := by
      rw [List.getElem?_take_of_lt (by omega)]; exact hget
    have h2 := filterMap_getElem_cellRank h1 hc
    rw [hfm_pref] at h2
    have hr : cellRank (tape.take (k + 1)) m = cellRank tape m := by
      simp [cellRank, List.take_take, show min m (k + 1) = m by omega]
    rwa [hr] at h2
  have hrank_lt : ∀ {m : ℕ} {x : SimTape A Γ} {c : StackCell Γ},
      m ≤ k → tape[m]? = some x → simTapeToCell x = some c →
      cellRank tape m < (simTapeToStack segs).length + 2 := by
    intro m x c hm hget hc
    have h1 := (List.getElem?_eq_some_iff.mp (hget_stack hm hget hc)).1
    rwa [RNCSA.stackTape_length] at h1
  have hphase3 : ∀ {c₁ c₂ : TwoWayNACfg _ _} {ms},
      (A'.toCfgNA tape).MTr c₁ ms c₂ →
      c₁.input = tape → c₁.state = .goRightAccept →
      c₂.state = .acceptFinal → c₂.pos = Fin.last _ → c₁.pos.1 ≤ k →
      k + 1 = tape.length := by
    intro c₁ c₂ ms hm
    induction hm with
    | refl => intro _ h1 h2; rw [h1] at h2; cases h2
    | @stepL a μ b ms' c htr hrest ih =>
      intro hin ha hfc' hpend' hale
      obtain ⟨hbin, hget, hAtr, hpos⟩ := htr
      have hbin' : b.input = tape := hbin.symm.trans hin
      rw [ha] at hAtr
      have hget' : tape[a.pos.1]? = some μ.1 := by rw [← hin]; exact hget.symm
      cases hμ : μ.1 with
      | rightM =>
        rw [hμ] at hAtr hget'
        rcases hAtr with ⟨hm2, hbst⟩
        have ha_eq : a.pos.1 = k := by
          by_contra hne; exact hnoR a.pos.1 (by omega) hget'
        have hbpos : b.pos.1 = k + 1 := by
          have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + 1 := by simpa [hm2] using hpos
          omega
        cases hrest with
        | refl =>
          rw [hpend'] at hbpos
          have : (Fin.last b.input.length).1 = tape.length := by simp [hbin']
          omega
        | stepL htr2 _ =>
          rcases htr2 with ⟨_, _, hfalse, _⟩; rw [hbst] at hfalse; exact False.elim hfalse
      | leftM | inSym _ | stSym _ =>
        rw [hμ] at hAtr hget'
        rcases hAtr with ⟨hm2, hbst⟩
        have ha_lt : a.pos.1 < k := by
          by_contra hge
          have heq : a.pos.1 = k := by omega
          rw [heq, htk] at hget'; cases hget'
        have hbpos : b.pos.1 = a.pos.1 + 1 := by
          have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + 1 := by simpa [hm2] using hpos
          omega
        exact ih hbin' hbst hfc' hpend' (by omega)
  induction hmtr with
  | refl =>
    intro p q hinv
    rcases hinv with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hfc <;> cases hfc
  | @stepL a μ b ms' c htr hrest ih =>
    intro p q hinv
    obtain ⟨hbin, hget, hAtr, hpos⟩ := htr
    have hbin' : b.input = tape := hbin.symm.trans hc1in
    have hget' : tape[a.pos.1]? = some μ.1 := by rw [← hc1in]; exact hget.symm
    rcases hinv with ⟨hast, x, cell, hgetx, hcx, hranka⟩ | ⟨hast, hranka⟩ | ⟨hast, hleft⟩
    · have hx_eq : μ.1 = x := Option.some.inj (hget'.symm.trans hgetx)
      rw [hast, hx_eq] at hAtr
      rcases hAtr with ⟨q', htr_case⟩ | ⟨hacc_q, hm2, hbst⟩
      · have hstack_cell := hget_stack hle hgetx hcx
        rw [hranka] at hstack_cell
        -- Unify the three non-`inSym` cases by extracting `(dir, hMtr, hbst, bounds)`
        have hstep_info :
            (q, cell, μ.2, q') ∈ M.readStep ∧
            (μ.2 = .zero → b.state = .readState q') ∧
            (μ.2 = .pos → b.state = .skipRight q' ∧ a.pos.1 < k ∧
              p.1 + 1 < (simTapeToStack segs).length + 2) ∧
            (μ.2 = .neg → b.state = .skipLeft q' ∧ 0 < a.pos.1 ∧ 0 < p.1) := by
          have hp_pos_of : x ≠ .leftM → 0 < a.pos.1 ∧ 0 < p.1 := fun hxne => by
            have ha_pos : 0 < a.pos.1 := by
              by_contra h0; have : a.pos.1 = 0 := by omega
              rw [this, ht0] at hgetx; exact hxne (Option.some.inj hgetx.symm)
            have h1 : cellRank tape 1 = 1 := by
              simpa [cellRank] using cellRank_succ_some ht0 (c := .leftEnd) rfl
            have h2 := cellRank_mono tape (show 1 ≤ a.pos.1 by omega)
            exact ⟨ha_pos, by omega⟩
          cases x with
          | inSym _ => simp [simTapeToCell] at hcx
          | leftM =>
            simp only [simTapeToCell, Option.some.injEq] at hcx; subst hcx
            rcases htr_case with ⟨hmne, hMtr, hbst⟩
            have ha0 : a.pos.1 = 0 := by
              by_contra hne; exact hnoL a.pos.1 (by omega) hle hgetx
            have hp0 : p.1 = 0 := by rw [← hranka, ha0]; simp [cellRank]
            have hkpos : 0 < k := by
              by_contra h0; have hk0 : k = 0 := by omega
              rw [hk0] at htk; rw [htk] at ht0; cases ht0
            refine ⟨hMtr, fun hm => by rw [hm] at hbst; exact hbst,
              fun hm => ⟨by rw [hm] at hbst; exact hbst, by omega, by omega⟩,
              fun hm => absurd hm hmne⟩
          | stSym g =>
            simp only [simTapeToCell, Option.some.injEq] at hcx; subst hcx
            rcases htr_case with ⟨hMtr, hbst⟩
            obtain ⟨ha_pos, hp_pos⟩ := hp_pos_of (by simp)
            have ha_lt_k : a.pos.1 < k := by
              by_contra hge; have : a.pos.1 = k := by omega
              rw [this, htk] at hgetx; cases hgetx
            have hp_lt : p.1 + 1 < (simTapeToStack segs).length + 2 := by
              have h1 := cellRank_succ_some hgetx (c := .sym g) rfl
              have h2 := cellRank_mono tape (show a.pos.1 + 1 ≤ k by omega)
              have h3 := hrank_lt le_rfl htk (c := .rightEnd) rfl; omega
            refine ⟨hMtr, fun hm => by rw [hm] at hbst; exact hbst,
              fun hm => ⟨by rw [hm] at hbst; exact hbst, ha_lt_k, hp_lt⟩,
              fun hm => ⟨by rw [hm] at hbst; exact hbst, ha_pos, hp_pos⟩⟩
          | rightM =>
            simp only [simTapeToCell, Option.some.injEq] at hcx; subst hcx
            rcases htr_case with ⟨hmne, hMtr, hbst⟩
            obtain ⟨ha_pos, hp_pos⟩ := hp_pos_of (by simp)
            refine ⟨hMtr, fun hm => by rw [hm] at hbst; exact hbst,
              fun hm => absurd hm hmne,
              fun hm => ⟨by rw [hm] at hbst; exact hbst, ha_pos, hp_pos⟩⟩
        rcases hstep_info with ⟨hMtr, hzero, hpos_c, hneg_c⟩
        cases hm : μ.2 with
        | zero =>
          have hbst := hzero hm
          rw [hm] at hMtr hpos
          have hbpos : b.pos.1 = a.pos.1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) := by simpa using hpos
            omega
          have hstepM : M.ReadStep (simTapeToStack segs) (q, p) (q', p) :=
            ⟨cell, .zero, hstack_cell, hMtr, by simp⟩
          obtain ⟨hlen, q₂, p₂, hMrest, hacc₂⟩ :=
            ih hbin' hfc hpend (by omega) p q'
              (Or.inl ⟨hbst, x, cell, by rwa [hbpos], hcx, by rwa [hbpos]⟩)
          exact ⟨hlen, q₂, p₂, .head hstepM hMrest, hacc₂⟩
        | pos =>
          obtain ⟨hbst, ha_lt_k, hp1_lt⟩ := hpos_c hm
          rw [hm] at hMtr hpos
          have hbpos : b.pos.1 = a.pos.1 + 1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + 1 := by simpa using hpos
            omega
          let p' : Fin ((simTapeToStack segs).length + 2) := ⟨p.1 + 1, hp1_lt⟩
          have hstepM : M.ReadStep (simTapeToStack segs) (q, p) (q', p') :=
            ⟨cell, .pos, hstack_cell, hMtr, by simp [p']⟩
          have hrankb : cellRank tape b.pos.1 = p'.1 := by
            rw [hbpos, cellRank_succ_some hgetx hcx, hranka]
          obtain ⟨hlen, q₂, p₂, hMrest, hacc₂⟩ :=
            ih hbin' hfc hpend (by omega) p' q' (Or.inr (Or.inl ⟨hbst, hrankb⟩))
          exact ⟨hlen, q₂, p₂, .head hstepM hMrest, hacc₂⟩
        | neg =>
          obtain ⟨hbst, ha_pos, hp_pos⟩ := hneg_c hm
          rw [hm] at hMtr hpos
          have hbpos : b.pos.1 + 1 = a.pos.1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + (-1 : ℤ) := by simpa using hpos
            omega
          let p' : Fin ((simTapeToStack segs).length + 2) := ⟨p.1 - 1, by omega⟩
          have hstepM : M.ReadStep (simTapeToStack segs) (q, p) (q', p') :=
            ⟨cell, .neg, hstack_cell, hMtr, by simp [p']; omega⟩
          have hinv_b := skipLeft_inv_of_pred (tape := tape) (b := b.pos.1) (target := p'.1)
            (by omega) (by rw [hbpos, hranka]; simp [p']; omega)
          obtain ⟨hlen, q₂, p₂, hMrest, hacc₂⟩ :=
            ih hbin' hfc hpend (by omega) p' q' (Or.inr (Or.inr ⟨hbst, hinv_b⟩))
          exact ⟨hlen, q₂, p₂, .head hstepM hMrest, hacc₂⟩
      · have hbpos : b.pos.1 = a.pos.1 := by
          have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) := by simpa [hm2] using hpos
          omega
        exact ⟨hphase3 hrest hbin' hbst hfc hpend (by omega), q, p, .refl, hacc_q⟩
    · rw [hast] at hAtr
      cases hμ : μ.1 with
      | inSym ch =>
        rw [hμ] at hAtr hget'
        rcases hAtr with ⟨hm2, hbst⟩
        have ha_lt_k : a.pos.1 < k := by
          by_contra hge; have : a.pos.1 = k := by omega
          rw [this, htk] at hget'; cases hget'
        have hbpos : b.pos.1 = a.pos.1 + 1 := by
          have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + 1 := by simpa [hm2] using hpos
          omega
        exact ih hbin' hfc hpend (by omega) p q
          (Or.inr (Or.inl ⟨hbst, by rw [hbpos, cellRank_succ_none hget', hranka]⟩))
      | leftM | stSym _ | rightM =>
        rw [hμ] at hAtr hget'
        rcases hAtr with ⟨hm2, hbst⟩
        have hbpos : b.pos.1 = a.pos.1 := by
          have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) := by simpa [hm2] using hpos
          omega
        have hc_ex : ∃ c, simTapeToCell μ.1 = some c := by rw [hμ]; exact ⟨_, rfl⟩
        rcases hc_ex with ⟨cell, hcell⟩
        exact ih hbin' hfc hpend (by omega) p q
          (Or.inl ⟨hbst, μ.1, cell, by rwa [hbpos, hμ], hcell, by rwa [hbpos]⟩)
    · rw [hast] at hAtr
      cases hμ : μ.1 with
      | inSym ch =>
        rw [hμ] at hAtr hget'
        rcases hAtr with ⟨hm2, hbst⟩
        have hranka : cellRank tape a.pos.1 = p.1 + 1 := by
          rcases hleft with ⟨_, hr⟩ | ⟨x, c, hg, hc, _⟩
          · exact hr
          · rw [hget'] at hg; cases Option.some.inj hg; simp [simTapeToCell] at hc
        have ha_pos : 0 < a.pos.1 := by
          by_contra h0; have : a.pos.1 = 0 := by omega
          simp [this, cellRank] at hranka
        have hbpos : b.pos.1 + 1 = a.pos.1 := by
          have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + (-1 : ℤ) := by simpa [hm2] using hpos
          omega
        have hinv_b := skipLeft_inv_of_pred (tape := tape) (b := b.pos.1) (target := p.1)
          (by omega) (by rw [hbpos, hranka])
        exact ih hbin' hfc hpend (by omega) p q (Or.inr (Or.inr ⟨hbst, hinv_b⟩))
      | leftM | stSym _ | rightM =>
        rw [hμ] at hAtr hget'
        rcases hAtr with ⟨hm2, hbst⟩
        have hbpos : b.pos.1 = a.pos.1 := by
          have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) := by simpa [hm2] using hpos
          omega
        have hranka : cellRank tape a.pos.1 = p.1 := by
          rcases hleft with ⟨⟨_, hg⟩, _⟩ | ⟨_, _, _, _, hr⟩
          · rw [hget'] at hg; cases hg
          · exact hr
        have hc_ex : ∃ c, simTapeToCell μ.1 = some c := by rw [hμ]; exact ⟨_, rfl⟩
        rcases hc_ex with ⟨cell, hcell⟩
        exact ih hbin' hfc hpend (by omega) p q
          (Or.inl ⟨hbst, μ.1, cell, by rwa [hbpos, hμ], hcell, by rwa [hbpos]⟩)

/-- Reverse simulation of `rncsaToTwoWayNA M` back to `M.language`. -/
private lemma rncsaToTwoWayNA_backward {Q Γ A : Type} (M : RNCSA Q Γ A)
    {tape : List (SimTape A Γ)} (hacc : Acceptor.Accepts (rncsaToTwoWayNA M) tape) :
    simTapeProj tape ∈ M.language := by
  let A' := rncsaToTwoWayNA M
  rcases hacc with ⟨μs, c₀, hstart, cEnd, hfinal, hrun⟩
  rcases hstart with ⟨hinit_st, hpos0, hcin0⟩
  rcases hfinal with ⟨hfin_st, hposEnd⟩
  have hst0 : c₀.state = .initVerify := hinit_st
  have hstEnd : cEnd.state = .acceptFinal := hfin_st
  have hphase1 : ∀ {c₁ c₂ : TwoWayNACfg _ _} {ms},
      (A'.toCfgNA tape).MTr c₁ ms c₂ →
      c₁.input = tape → c₂.state = .acceptFinal → c₂.pos = Fin.last _ →
      0 < c₁.pos.1 → tape[0]? = some .leftM →
      (∀ m, 1 ≤ m → m < c₁.pos.1 →
        ∃ x, tape[m]? = some x ∧ x ≠ .leftM ∧ x ≠ .rightM) →
      ∀ (qAcc : Q) (wAcc : List A) (sAcc : List Γ),
        (c₁.state = .writeState qAcc ∧
          wAcc = simTapeProj ((tape.take c₁.pos.1).drop 1) ∧
          sAcc = simTapeToStack ((tape.take c₁.pos.1).drop 1) ∧
          ∀ u, M.WriteSteps (M.init, wAcc ++ u, []) (qAcc, u, sAcc)) ∨
        (∃ (r : Fin M.writeRules.length) (idx : Fin _),
          c₁.state = .pushCheck r idx ∧
          idx.1 ≤ (M.writeRules[r]).2.2.2.length ∧
          wAcc = simTapeProj ((tape.take c₁.pos.1).drop 1) ∧
          sAcc ++ ((M.writeRules[r]).2.2.2.take idx.1) =
            simTapeToStack ((tape.take c₁.pos.1).drop 1) ∧
          ∀ u, M.WriteSteps (M.init, wAcc ++ u, [])
            ((M.writeRules[r]).2.2.1, u, sAcc ++ (M.writeRules[r]).2.2.2)) →
        simTapeProj tape ∈ M.language := by
    intro c₁ c₂ ms hmtr
    induction hmtr with
    | refl =>
      intro _ hfc _ _ _ _ qAcc wAcc sAcc hinv
      rcases hinv with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> rw [h1] at hfc <;> cases hfc
    | @stepL a μ b ms' c htr hrest ih =>
      intro hin hfc hpend hapos ht0 hclean_pre qAcc wAcc sAcc hinv
      obtain ⟨hbin, hget, hAtr, hpos⟩ := htr
      have hbin' : b.input = tape := hbin.symm.trans hin
      have hget' : tape[a.pos.1]? = some μ.1 := by rw [← hin]; exact hget.symm
      have ha_lt : a.pos.1 < tape.length := (List.getElem?_eq_some_iff.mp hget').1
      rcases hinv with ⟨hast, hwAcc, hsAcc, hW⟩ | ⟨r, idx, hast, hidx_le, hwAcc, hsAcc, hW⟩
      · rw [hast] at hAtr
        rcases hAtr with ⟨r, ch, hr1, hr2, hμ1, hm2, hbst⟩ |
            ⟨r, hr1, hr2, _, hm2, hbst⟩ |
            ⟨hμ1, hm2, hbst⟩
        · have hbpos : b.pos.1 = a.pos.1 + 1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + 1 := by simpa [hm2] using hpos
            omega
          have hclean_b : ∀ m, 1 ≤ m → m < b.pos.1 →
              ∃ x, tape[m]? = some x ∧ x ≠ .leftM ∧ x ≠ .rightM := by
            intro m hm1 hm2'
            by_cases hma : m < a.pos.1
            · exact hclean_pre m hm1 hma
            · have hmeq : m = a.pos.1 := by omega
              subst hmeq; exact ⟨.inSym ch, hμ1 ▸ hget', by simp, by simp⟩
          have htk_b : (tape.take b.pos.1).drop 1 =
              (tape.take a.pos.1).drop 1 ++ [.inSym ch] := by
            have hval : tape[a.pos.1]'ha_lt = .inSym ch :=
              (List.getElem?_eq_some_iff.mp (hμ1 ▸ hget')).2
            rw [hbpos, List.take_succ_eq_append_getElem ha_lt, hval,
              List.drop_append_of_le_length (by simp; omega)]
          have hw_b : wAcc ++ [ch] = simTapeProj ((tape.take b.pos.1).drop 1) := by
            rw [htk_b, Language.Hom.map_append, ← hwAcc, simTapeProj_inSym]
          have hs_b : sAcc ++ (M.writeRules[r]).2.2.2.take 0 =
              simTapeToStack ((tape.take b.pos.1).drop 1) := by
            rw [htk_b, simTapeToStack_append, ← hsAcc]; simp [simTapeToStack]
          have hW_b : ∀ u, M.WriteSteps (M.init, (wAcc ++ [ch]) ++ u, [])
              ((M.writeRules[r]).2.2.1, u, sAcc ++ (M.writeRules[r]).2.2.2) := by
            intro u; rw [List.append_assoc, List.singleton_append]
            refine Relation.ReflTransGen.tail (hW (ch :: u)) ?_
            have hmem : (qAcc, some ch, (M.writeRules[r]).2.2.1, (M.writeRules[r]).2.2.2) ∈
                M.writeRules := by
              have := List.getElem_mem r.2
              rcases hrule : M.writeRules[r] with ⟨rq, ra, rq', rpush⟩
              simp only [hrule] at hr1 hr2 ⊢; rw [← hr1, ← hr2]; exact hrule ▸ this
            exact RNCSA.WriteStep.consume hmem
          exact ih hbin' hfc hpend (by omega) ht0 hclean_b qAcc (wAcc ++ [ch]) sAcc
            (Or.inr ⟨r, ⟨0, Nat.zero_lt_succ _⟩, hbst, Nat.zero_le _, hw_b, hs_b, hW_b⟩)
        · have hbpos : b.pos.1 = a.pos.1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) := by simpa [hm2] using hpos
            omega
          have hW_b : ∀ u, M.WriteSteps (M.init, wAcc ++ u, [])
              ((M.writeRules[r]).2.2.1, u, sAcc ++ (M.writeRules[r]).2.2.2) := by
            intro u
            refine Relation.ReflTransGen.tail (hW u) ?_
            have hmem : (qAcc, none, (M.writeRules[r]).2.2.1, (M.writeRules[r]).2.2.2) ∈
                M.writeRules := by
              have := List.getElem_mem r.2
              rcases hrule : M.writeRules[r] with ⟨rq, ra, rq', rpush⟩
              simp only [hrule] at hr1 hr2 ⊢; rw [← hr1, ← hr2]; exact hrule ▸ this
            exact RNCSA.WriteStep.eps hmem
          exact ih hbin' hfc hpend (by omega) ht0 (by rwa [hbpos]) qAcc wAcc sAcc
            (Or.inr ⟨r, ⟨0, Nat.zero_lt_succ _⟩, hbst, Nat.zero_le _, by rwa [hbpos],
              by simp [hbpos, hsAcc], hW_b⟩)
        · have hbpos : b.pos.1 = a.pos.1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) := by simpa [hm2] using hpos
            omega
          let k := a.pos.1
          let segs := (tape.take k).drop 1
          have htk : tape[k]? = some .rightM := hμ1 ▸ hget'
          have hclean_segs : ∀ x ∈ segs, x ≠ .leftM ∧ x ≠ .rightM := by
            intro x hx
            rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
            simp only [segs, List.getElem_drop, List.getElem_take]
            have hm_len : 1 + m < k := by
              simp only [segs, List.length_drop, List.length_take] at hm; omega
            obtain ⟨y, hy, hne1, hne2⟩ := hclean_pre (1 + m) (by omega) hm_len
            rw [(List.getElem?_eq_some_iff.mp hy).2]; exact ⟨hne1, hne2⟩
          have htk_eq : tape.take k = [.leftM] ++ segs := by
            have htk1 : tape.take k = (tape.take k).take 1 ++ segs :=
              (List.take_append_drop 1 (tape.take k)).symm
            have ht1 : tape.take 1 = [.leftM] := by
              rw [List.take_one, List.head?_eq_getElem?, ht0]; rfl
            rw [htk1, List.take_take, Nat.min_eq_left (by omega), ht1]
          have hpref : tape.take (k + 1) = [.leftM] ++ segs ++ [.rightM] := by
            have hval_k : tape[k]'ha_lt = .rightM := (List.getElem?_eq_some_iff.mp htk).2
            rw [List.take_succ_eq_append_getElem ha_lt, hval_k, htk_eq]
          have hrank_k : cellRank tape k = (simTapeToStack segs).length + 1 := by
            simp [cellRank, htk_eq, simTapeToCell, filterMap_simTapeToCell_clean hclean_segs]
          let pStart : Fin ((simTapeToStack segs).length + 2) :=
            ⟨(simTapeToStack segs).length + 1, by omega⟩
          obtain ⟨hlen_tape, q₂, p₂, hMread, hMacc⟩ :=
            rncsaToTwoWayNA_backward_read M ha_lt htk hclean_segs hpref hrest hbin' hfc hpend
              (by omega) pStart qAcc
              (Or.inl ⟨hbst, .rightM, .rightEnd, by rwa [hbpos], rfl, by rw [hbpos, hrank_k]⟩)
          have htape_eq : tape = [.leftM] ++ segs ++ [.rightM] := by
            rw [← hpref, hlen_tape, List.take_length]
          have hproj_eq : simTapeProj tape = wAcc := by
            rw [htape_eq, Language.Hom.map_append, Language.Hom.map_append,
              simTapeProj_nonIn _ (by simp), simTapeProj_nonIn _ (by simp),
              hwAcc, List.nil_append, List.append_nil]
          rw [hproj_eq]
          have hW0 := hW []
          rw [List.append_nil, hsAcc] at hW0
          exact ⟨qAcc, simTapeToStack segs, q₂, p₂, hW0, hMread, hMacc⟩
      · rw [hast] at hAtr
        dsimp only [A', rncsaToTwoWayNA] at hAtr
        by_cases hlt : idx.1 < (M.writeRules[r]).2.2.2.length
        · simp only [hlt, ↓reduceDIte] at hAtr
          rcases hAtr with ⟨hμ1, hm2, hlt', hbst⟩
          have hbpos : b.pos.1 = a.pos.1 + 1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + 1 := by simpa [hm2] using hpos
            omega
          have hclean_b : ∀ m, 1 ≤ m → m < b.pos.1 →
              ∃ x, tape[m]? = some x ∧ x ≠ .leftM ∧ x ≠ .rightM := by
            intro m hm1 hm2'
            by_cases hma : m < a.pos.1
            · exact hclean_pre m hm1 hma
            · have hmeq : m = a.pos.1 := by omega
              subst hmeq
              exact ⟨.stSym ((M.writeRules[r]).2.2.2[idx.1]'hlt), hμ1 ▸ hget', by simp, by simp⟩
          have htk_b : (tape.take b.pos.1).drop 1 =
              (tape.take a.pos.1).drop 1 ++ [.stSym ((M.writeRules[r]).2.2.2[idx.1]'hlt)] := by
            have hval : tape[a.pos.1]'ha_lt = .stSym ((M.writeRules[r]).2.2.2[idx.1]'hlt) :=
              (List.getElem?_eq_some_iff.mp (hμ1 ▸ hget')).2
            rw [hbpos, List.take_succ_eq_append_getElem ha_lt, hval,
              List.drop_append_of_le_length (by simp; omega)]
          have hw_b : wAcc = simTapeProj ((tape.take b.pos.1).drop 1) := by
            rw [htk_b, Language.Hom.map_append, ← hwAcc, simTapeProj_nonIn _ (by simp),
              List.append_nil]
          have hs_b : sAcc ++ (M.writeRules[r]).2.2.2.take (idx.1 + 1) =
              simTapeToStack ((tape.take b.pos.1).drop 1) := by
            rw [htk_b, simTapeToStack_append, ← hsAcc, List.take_succ_eq_append_getElem hlt,
              List.append_assoc]
            simp [simTapeToStack]
          exact ih hbin' hfc hpend (by omega) ht0 hclean_b qAcc wAcc sAcc
            (Or.inr ⟨r, ⟨idx.1 + 1, hlt'⟩, hbst, Nat.succ_le_of_lt hlt, hw_b, hs_b, hW⟩)
        · simp only [hlt, ↓reduceDIte] at hAtr
          rcases hAtr with ⟨_, hm2, hbst⟩
          have hbpos : b.pos.1 = a.pos.1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) := by simpa [hm2] using hpos
            omega
          have hidx_eq : idx.1 = (M.writeRules[r]).2.2.2.length := by omega
          have hs_done : sAcc ++ (M.writeRules[r]).2.2.2 =
              simTapeToStack ((tape.take b.pos.1).drop 1) := by
            rw [hbpos, ← hsAcc, hidx_eq, List.take_length]
          exact ih hbin' hfc hpend (by omega) ht0 (by rwa [hbpos])
            (M.writeRules[r]).2.2.1 wAcc (sAcc ++ (M.writeRules[r]).2.2.2)
            (Or.inl ⟨hbst, by rwa [hbpos], hs_done, hW⟩)
  cases hrun with
  | refl => rw [hst0] at hstEnd; cases hstEnd
  | @stepL _ μ c₁ _ _ htr0 hrest0 =>
    obtain ⟨hc1in, hget0, hAtr0, hpos1⟩ := htr0
    have hc1in' : c₁.input = tape := hc1in.symm.trans hcin0
    rw [hst0] at hAtr0
    rcases hAtr0 with ⟨hμ0, hm0, hc1st⟩
    have ht0 : tape[0]? = some .leftM := by
      have : tape[c₀.pos.1]? = some .leftM := by rw [← hcin0, ← hμ0]; exact hget0.symm
      rwa [hpos0] at this
    have hc1pos : c₁.pos.1 = 1 := by
      have : (c₁.pos.1 : ℤ) = (c₀.pos.1 : ℤ) + 1 := by simpa [hm0] using hpos1
      rw [hpos0] at this; simp at this; omega
    exact hphase1 hrest0 hc1in' hstEnd hposEnd (by omega) ht0
      (fun m hm1 hm2 => by omega) M.init [] []
      (Or.inl ⟨hc1st, by simp [hc1pos], by simp [hc1pos, simTapeToStack],
        fun u => by simpa using Relation.ReflTransGen.refl⟩)

private lemma mTr_congr {State Symbol : Type*} {a : TwoWayNA State Symbol}
    {inp₁ inp₂ : List Symbol} {s₁ s₁' s₂ s₂' : State}
    {p₁ p₂ : Fin (inp₁.length + 1)} {p₁' p₂' : Fin (inp₂.length + 1)} {μs}
    (h : (a.toCfgNA inp₁).MTr ⟨inp₁, s₁, p₁⟩ μs ⟨inp₁, s₂, p₂⟩)
    (hi : inp₁ = inp₂) (hs1 : s₁ = s₁') (hp1 : p₁.1 = p₁'.1)
    (hs2 : s₂ = s₂') (hp2 : p₂.1 = p₂'.1) :
    (a.toCfgNA inp₂).MTr ⟨inp₂, s₁', p₁'⟩ μs ⟨inp₂, s₂', p₂'⟩ := by
  subst hi hs1 hs2
  have h1 : p₁ = p₁' := Fin.ext hp1
  have h2 : p₂ = p₂' := Fin.ext hp2
  subst h1 h2; exact h

/-- Every language in `RNCSA` is regular (`main.tex:604`, hard direction via `TwoWayNA` +
homomorphic erasure of stack symbols). -/
theorem rncsaFamily_le_regFamily : rncsaFamily ≤ regFamily := by
  intro A hA L hL
  rcases mem_rncsaFamily_iff.mp hL with ⟨Q, Γ, hQ, hΓ, M, rfl⟩
  have hmaxP : ∀ r : Fin M.writeRules.length,
      (M.writeRules[r]).2.2.2.length ≤
        M.writeRules.foldl (fun m r => max m r.2.2.2.length) 0 := fun r =>
    (foldl_max_ge M.writeRules (fun x => x.2.2.2.length) 0).2 _ (List.getElem_mem r.2)
  let A' := rncsaToTwoWayNA M
  have hA_reg : (Acceptor.language A').IsRegular :=
    IsRegular.iff_twoWayNA.mpr ⟨_, inferInstance, A', rfl⟩
  have hImg_reg : ((Acceptor.language A').image (simTapeProj (A := A) (Γ := Γ))).IsRegular :=
    isRegular_image_hom hA_reg simTapeProj
  suffices heq : M.language = (Acceptor.language A').image (simTapeProj (A := A) (Γ := Γ)) by
    exact mem_regFamily_iff.mpr (heq ▸ hImg_reg)
  have hpush_run : ∀ (r : Fin M.writeRules.length) (pre suff : List (SimTape A Γ)),
      suff.head? ≠ some .leftM → suff ≠ [] →
      ∃ μs, (A'.toCfgNA (pre ++ (M.writeRules[r]).2.2.2.map .stSym ++ suff)).MTr
        ⟨pre ++ (M.writeRules[r]).2.2.2.map .stSym ++ suff,
          .pushCheck r ⟨0, Nat.zero_lt_succ _⟩, ⟨pre.length, by simp⟩⟩ μs
        ⟨pre ++ (M.writeRules[r]).2.2.2.map .stSym ++ suff,
          .writeState (M.writeRules[r]).2.2.1,
          ⟨pre.length + (M.writeRules[r]).2.2.2.length, by simp⟩⟩ := by
    intro r pre suff hhead hsuff_ne
    let push := (M.writeRules[r]).2.2.2
    let inp := pre ++ push.map .stSym ++ suff
    have hloop : ∀ (k : ℕ) (hk : k ≤ push.length),
        ∃ μs, (A'.toCfgNA inp).MTr
          ⟨inp, .pushCheck r ⟨k, Nat.lt_succ_of_le (le_trans hk (hmaxP r))⟩,
            ⟨pre.length + k, by simp [inp]; omega⟩⟩ μs
          ⟨inp, .writeState (M.writeRules[r]).2.2.1,
            ⟨pre.length + push.length, by simp [inp]⟩⟩ := by
      intro k hk
      generalize hd : push.length - k = d
      induction d generalizing k with
      | zero =>
        have hkeq : k = push.length := by omega
        subst hkeq
        rcases List.exists_cons_of_ne_nil hsuff_ne with ⟨x0, xs, hsuff_eq⟩
        have hx0_ne : x0 ≠ .leftM := by
          intro h; rw [hsuff_eq, List.head?_cons, h] at hhead; exact hhead rfl
        have hget : inp[pre.length + push.length]? = some x0 := by
          simp only [inp, hsuff_eq, List.append_assoc]
          rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]; simp
        refine ⟨[(x0, .zero)], Cslib.LTS.MTr.stepL
          (toCfgNA_step_mk hget ?_ (by simp)) Cslib.LTS.MTr.refl⟩
        show A'.Tr (.pushCheck r ⟨push.length, _⟩) x0 .zero (.writeState _)
        dsimp only [A', rncsaToTwoWayNA]
        have hnot : ¬ push.length < (M.writeRules[r]).2.2.2.length := lt_irrefl _
        simp only [hnot, ↓reduceDIte, and_true]; exact hx0_ne
      | succ d ihd =>
        have hlt : k < push.length := by omega
        have hget : inp[pre.length + k]? = some (.stSym (push[k]'hlt)) := by
          simp only [inp, List.append_assoc]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp; omega), List.getElem?_map,
            List.getElem?_eq_getElem hlt]; rfl
        have hk1 : k + 1 < M.writeRules.foldl (fun m r => max m r.2.2.2.length) 0 + 1 :=
          Nat.lt_succ_of_le (le_trans (Nat.succ_le_of_lt hlt) (hmaxP r))
        have hstep1 : (A'.toCfgNA inp).Tr
            ⟨inp, .pushCheck r ⟨k, Nat.lt_succ_of_le (le_trans hk (hmaxP r))⟩,
              ⟨pre.length + k, by simp [inp]; omega⟩⟩
            (.stSym (push[k]'hlt), .pos)
            ⟨inp, .pushCheck r ⟨k + 1, hk1⟩, ⟨pre.length + (k + 1), by simp [inp]; omega⟩⟩ := by
          refine toCfgNA_step_mk hget ?_ (by simp; omega)
          show A'.Tr (.pushCheck r ⟨k, _⟩) (.stSym (push[k]'hlt)) .pos (.pushCheck r ⟨k + 1, _⟩)
          dsimp only [A', rncsaToTwoWayNA]
          have hlt' : k < (M.writeRules[r]).2.2.2.length := hlt
          simp only [hlt', ↓reduceDIte, true_and]; exact ⟨rfl, hk1, trivial⟩
        obtain ⟨μs, hrest⟩ := ihd (k + 1) (by omega) (by omega)
        exact ⟨(.stSym (push[k]'hlt), .pos) :: μs, Cslib.LTS.MTr.stepL hstep1 hrest⟩
    obtain ⟨μs, hm⟩ := hloop 0 (Nat.zero_le _)
    exact ⟨μs, mTr_congr hm rfl rfl (by simp) rfl rfl⟩
  ext w
  constructor
  · rintro ⟨q₁, s, q₂, posEnd, hwrite, hread, hacc⟩
    have hbuild_segs : ∀ {c₁ c₂ : Q × List A × List Γ},
        M.WriteSteps c₁ c₂ → c₂.2.1 = [] →
        ∃ segs : List (SimTape A Γ),
          (∀ x ∈ segs, x ≠ .leftM ∧ x ≠ .rightM) ∧
          simTapeProj segs = c₁.2.1 ∧
          c₂.2.2 = c₁.2.2 ++ simTapeToStack segs ∧
          ∀ (pre suff : List (SimTape A Γ)),
            suff.head? ≠ some .leftM → suff ≠ [] →
            ∃ μs, (A'.toCfgNA (pre ++ segs ++ suff)).MTr
              ⟨pre ++ segs ++ suff, .writeState c₁.1, ⟨pre.length, by simp⟩⟩ μs
              ⟨pre ++ segs ++ suff, .writeState c₂.1, ⟨pre.length + segs.length, by simp⟩⟩ := by
      intro c₁ c₂ hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hnil
        refine ⟨[], by simp, by simp [hnil], by simp [simTapeToStack], fun _ _ _ _ => ⟨[], by simp⟩⟩
      | @head c₁ cₘ hstep _ ih =>
        intro hnil
        obtain ⟨segs₂, hclean₂, hproj₂, hstk₂, hrun₂⟩ := ih hnil
        cases hstep with
        | @consume q q' a w' s₀ push hr =>
          rcases List.mem_iff_getElem.mp hr with ⟨ri, hri, hreq⟩
          let r : Fin M.writeRules.length := ⟨ri, hri⟩
          let segs := SimTape.inSym a :: push.map .stSym ++ segs₂
          refine ⟨segs, ?_, ?_, ?_, fun pre suff hhead hsuff_ne => ?_⟩
          · intro x hx
            simp only [segs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hx
            rcases hx with rfl | ⟨g, _, rfl⟩ | hx2
            · exact ⟨by simp, by simp⟩
            · exact ⟨by simp, by simp⟩
            · exact hclean₂ x hx2
          · simp only [segs, List.cons_append]
            rw [Language.Hom.map_cons, Language.Hom.map_append, simTapeProj_inSym,
              simTapeProj_map_stSym, List.nil_append, hproj₂, List.singleton_append]
          · simp only [segs, List.cons_append, simTapeToStack, simTapeToStack_append,
              simTapeToStack_map_stSym, hstk₂, List.append_assoc]
          · let inp := pre ++ segs ++ suff
            have hget_a : inp[pre.length]? = some (.inSym a) := by
              simp only [inp, segs, List.cons_append, List.append_assoc]
              rw [List.getElem?_append_right le_rfl]; simp
            have hstep0 : (A'.toCfgNA inp).Tr
                ⟨inp, .writeState q, ⟨pre.length, by simp [inp]⟩⟩ (.inSym a, .pos)
                ⟨inp, .pushCheck r ⟨0, Nat.zero_lt_succ _⟩,
                  ⟨pre.length + 1, by simp [inp, segs]⟩⟩ := by
              refine toCfgNA_step_mk hget_a ?_ (by simp)
              left; exact ⟨r, a, by simp [r, hreq], by simp [r, hreq], rfl, rfl, rfl⟩
            have hs2_ne : segs₂ ++ suff ≠ [] := fun h =>
              hsuff_ne (List.append_eq_nil_iff.mp h).2
            have hs2_head : (segs₂ ++ suff).head? ≠ some .leftM := by
              cases segs₂ with
              | nil => simpa using hhead
              | cons y ys =>
                intro heq; exact (hclean₂ y List.mem_cons_self).1 (Option.some.inj heq)
            obtain ⟨μp, hp⟩ := hpush_run r (pre ++ [.inSym a]) (segs₂ ++ suff) hs2_head hs2_ne
            obtain ⟨μ2, h2⟩ := hrun₂ (pre ++ (SimTape.inSym a :: push.map SimTape.stSym)) suff
              hhead hsuff_ne
            let pMid : Fin (inp.length + 1) :=
              ⟨(pre ++ (SimTape.inSym a :: push.map SimTape.stSym)).length, by simp [inp, segs]⟩
            have hp' := mTr_congr (inp₂ := inp) (s₂' := .writeState q')
              (p₁' := ⟨pre.length + 1, by simp [inp, segs]⟩) (p₂' := pMid)
              hp (by simp [inp, segs, r, hreq, List.append_assoc]) rfl (by simp)
              (by simp [r, hreq]) (by simp [pMid, r, hreq]; omega)
            have h2' := mTr_congr (inp₂ := inp) (p₁' := pMid)
              (p₂' := ⟨pre.length + segs.length, by simp [inp]⟩) h2
              (by simp [inp, segs, List.append_assoc]) rfl rfl rfl (by simp [segs]; omega)
            exact ⟨(.inSym a, .pos) :: (μp ++ μ2),
              Cslib.LTS.MTr.stepL hstep0 (Cslib.LTS.MTr.comp _ hp' h2')⟩
        | @eps q q' w' s₀ push hr =>
          rcases List.mem_iff_getElem.mp hr with ⟨ri, hri, hreq⟩
          let r : Fin M.writeRules.length := ⟨ri, hri⟩
          let segs := push.map .stSym ++ segs₂
          refine ⟨segs, ?_, ?_, ?_, fun pre suff hhead hsuff_ne => ?_⟩
          · intro x hx
            simp only [segs, List.mem_append, List.mem_map] at hx
            rcases hx with ⟨g, _, rfl⟩ | hx2
            · exact ⟨by simp, by simp⟩
            · exact hclean₂ x hx2
          · simp only [segs, Language.Hom.map_append, simTapeProj_map_stSym, List.nil_append,
              hproj₂]
          · simp only [segs, simTapeToStack_append, simTapeToStack_map_stSym, hstk₂,
              List.append_assoc]
          · let inp := pre ++ segs ++ suff
            have hrest_ne : segs ++ suff ≠ [] := fun h =>
              hsuff_ne (List.append_eq_nil_iff.mp h).2
            rcases List.exists_cons_of_ne_nil hrest_ne with ⟨x0, xs, hrest_eq⟩
            have hx0_ne : x0 ≠ .leftM := by
              cases hsegs : segs with
              | nil =>
                rw [hsegs, List.nil_append] at hrest_eq
                intro h; rw [hrest_eq, List.head?_cons, h] at hhead; exact hhead rfl
              | cons y ys =>
                rw [hsegs, List.cons_append] at hrest_eq; injection hrest_eq with hxy _; subst hxy
                rcases List.mem_append.mp (hsegs ▸ List.mem_cons_self) with h1a | h1b
                · rcases List.mem_map.mp h1a with ⟨g, _, rfl⟩; simp
                · exact (hclean₂ y h1b).1
            have hget0 : inp[pre.length]? = some x0 := by
              simp only [inp, List.append_assoc, hrest_eq]
              rw [List.getElem?_append_right le_rfl]; simp
            have hstep0 : (A'.toCfgNA inp).Tr
                ⟨inp, .writeState q, ⟨pre.length, by simp [inp]⟩⟩ (x0, .zero)
                ⟨inp, .pushCheck r ⟨0, Nat.zero_lt_succ _⟩, ⟨pre.length, by simp [inp]⟩⟩ := by
              refine toCfgNA_step_mk hget0 ?_ (by simp)
              right; left; exact ⟨r, by simp [r, hreq], by simp [r, hreq], hx0_ne, rfl, rfl⟩
            have hs2_ne : segs₂ ++ suff ≠ [] := fun h =>
              hsuff_ne (List.append_eq_nil_iff.mp h).2
            have hs2_head : (segs₂ ++ suff).head? ≠ some .leftM := by
              cases segs₂ with
              | nil => simpa using hhead
              | cons y ys =>
                intro heq; exact (hclean₂ y List.mem_cons_self).1 (Option.some.inj heq)
            obtain ⟨μp, hp⟩ := hpush_run r pre (segs₂ ++ suff) hs2_head hs2_ne
            obtain ⟨μ2, h2⟩ := hrun₂ (pre ++ push.map SimTape.stSym) suff hhead hsuff_ne
            let pMid : Fin (inp.length + 1) :=
              ⟨(pre ++ push.map SimTape.stSym).length, by simp [inp, segs]⟩
            have hp' := mTr_congr (inp₂ := inp) (s₂' := .writeState q')
              (p₁' := ⟨pre.length, by simp [inp]⟩) (p₂' := pMid)
              hp (by simp [inp, segs, r, hreq, List.append_assoc]) rfl rfl
              (by simp [r, hreq]) (by simp [pMid, r, hreq])
            have h2' := mTr_congr (inp₂ := inp) (p₁' := pMid)
              (p₂' := ⟨pre.length + segs.length, by simp [inp]⟩) h2
              (by simp [inp, segs, List.append_assoc]) rfl rfl rfl (by simp [segs]; omega)
            exact ⟨(x0, .zero) :: (μp ++ μ2),
              Cslib.LTS.MTr.stepL hstep0 (Cslib.LTS.MTr.comp _ hp' h2')⟩
    obtain ⟨segs, hclean, hproj, hstk_eq, hrun_w⟩ := hbuild_segs hwrite rfl
    simp only [List.nil_append] at hstk_eq; subst hstk_eq
    set tape : List (SimTape A Γ) := [.leftM] ++ segs ++ [.rightM]
    have htlen : tape.length = 1 + segs.length + 1 := by simp [tape]; omega
    refine ⟨tape, ?_, ?_⟩
    · have hst0 : (A'.toCfgNA tape).Tr
          ⟨tape, .initVerify, 0⟩ (.leftM, .pos) ⟨tape, .writeState M.init, ⟨1, by omega⟩⟩ :=
        toCfgNA_step_mk (by simp [tape]) ⟨rfl, rfl, rfl⟩ (by simp)
      obtain ⟨μw, hw_run⟩ := hrun_w [.leftM] [.rightM] (by simp) (by simp)
      have hgetR : tape[1 + segs.length]? = some .rightM := by
        simp only [tape]; rw [List.getElem?_append_right (by simp)]
        have h0 : 1 + segs.length - ([SimTape.leftM] ++ segs).length = 0 := by simp; omega
        rw [h0]; rfl
      have hst_enter : (A'.toCfgNA tape).Tr
          ⟨tape, .writeState q₁, ⟨1 + segs.length, by omega⟩⟩ (.rightM, .zero)
          ⟨tape, .readState q₁, ⟨1 + segs.length, by omega⟩⟩ :=
        toCfgNA_step_mk hgetR (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by simp)
      have hrank_R : cellRank tape (1 + segs.length) = (simTapeToStack segs).length + 1 := by
        have htk : tape.take (1 + segs.length) = [.leftM] ++ segs := by
          rw [show 1 + segs.length = ([SimTape.leftM] ++ segs).length by simp; omega]
          exact List.take_left
        simp [cellRank, htk, simTapeToCell, filterMap_simTapeToCell_clean hclean]
      obtain ⟨i₂, x₂, cell₂, μr, hget₂, hc₂, _, hr_run⟩ :=
        rncsaToTwoWayNA_forward_read M hclean hread ⟨1 + segs.length, by simp; omega⟩
          .rightM .rightEnd hgetR rfl hrank_R
      have hst_go : (A'.toCfgNA tape).Tr
          ⟨tape, .readState q₂, ⟨i₂.1, Nat.lt_succ_of_lt i₂.2⟩⟩ (x₂, .zero)
          ⟨tape, .goRightAccept, ⟨i₂.1, Nat.lt_succ_of_lt i₂.2⟩⟩ :=
        toCfgNA_step_mk hget₂ (Or.inr ⟨hacc, rfl, rfl⟩) (by simp)
      have hgo_run : ∀ (m : ℕ) (hm : m ≤ 1 + segs.length),
          ∃ μg, (A'.toCfgNA tape).MTr
            ⟨tape, .goRightAccept, ⟨m, by omega⟩⟩ μg
            ⟨tape, .acceptFinal, Fin.last tape.length⟩ := by
        intro m hm; generalize hd : 1 + segs.length - m = d
        induction d generalizing m with
        | zero =>
          have hmeq : m = 1 + segs.length := by omega
          subst hmeq
          exact ⟨[(.rightM, .pos)], Cslib.LTS.MTr.stepL
            (toCfgNA_step_mk hgetR ⟨rfl, rfl⟩ (by simp [htlen])) Cslib.LTS.MTr.refl⟩
        | succ d ih =>
          have hmt : m < tape.length := by omega
          have hneR : tape[m]'hmt ≠ .rightM := by
            cases m with
            | zero => simp [tape]
            | succ m' =>
              have hm' : m' < segs.length := by omega
              rw [show tape[m' + 1]'hmt = segs[m']'hm' by simp [tape, List.getElem_append_left hm']]
              exact (hclean _ (List.getElem_mem hm')).2
          have hstepg : (A'.toCfgNA tape).Tr
              ⟨tape, .goRightAccept, ⟨m, by omega⟩⟩ (tape[m]'hmt, .pos)
              ⟨tape, .goRightAccept, ⟨m + 1, by omega⟩⟩ := by
            refine toCfgNA_step_mk (List.getElem?_eq_getElem hmt) ?_ (by simp)
            show A'.Tr .goRightAccept (tape[m]'hmt) .pos .goRightAccept
            cases hx : tape[m]'hmt with
            | rightM => exact absurd hx hneR
            | leftM | inSym _ | stSym _ => exact ⟨rfl, rfl⟩
          obtain ⟨μg, hrest⟩ := ih (m + 1) (by omega) (by omega)
          exact ⟨(tape[m]'hmt, .pos) :: μg, Cslib.LTS.MTr.stepL hstepg hrest⟩
      obtain ⟨μg, hg_run⟩ := hgo_run i₂.1 (by have := i₂.2; simp at this; omega)
      have hw_run' := mTr_congr (inp₂ := tape) (p₁' := ⟨1, by omega⟩)
        (p₂' := ⟨1 + segs.length, by omega⟩) hw_run rfl rfl (by simp) rfl (by simp)
      exact ⟨(.leftM, .pos) :: (μw ++ (.rightM, .zero) :: (μr ++ (x₂, .zero) :: μg)),
        ⟨tape, .initVerify, 0⟩, ⟨rfl, rfl, rfl⟩,
        ⟨tape, .acceptFinal, Fin.last tape.length⟩, ⟨rfl, rfl⟩,
        Cslib.LTS.MTr.stepL hst0 (Cslib.LTS.MTr.comp _ hw_run'
          (Cslib.LTS.MTr.stepL hst_enter
            (Cslib.LTS.MTr.comp _ hr_run (Cslib.LTS.MTr.stepL hst_go hg_run))))⟩
    · rw [Language.Hom.map_append, Language.Hom.map_append,
        simTapeProj_nonIn _ (by simp), simTapeProj_nonIn _ (by simp), hproj]; simp
  · rintro ⟨tape, hacc, rfl⟩; exact rncsaToTwoWayNA_backward M hacc

/-- **Proposition `prop-reg`** (`main.tex:604`):
`RNCSA` accepts exactly the regular languages, which is a full trio of semilinear languages. -/
theorem prop_reg_rncsa :
    rncsaFamily = regFamily ∧ IsFullTrio rncsaFamily ∧ IsSemilinearFamily rncsaFamily := by
  have heq : rncsaFamily = regFamily :=
    le_antisymm rncsaFamily_le_regFamily regFamily_le_rncsaFamily
  exact ⟨heq, heq ▸ isFullAFL_regFamily.toIsFullTrio, heq ▸ isSemilinearFamily_regFamily⟩

end Papers.arxiv_2212_01301
