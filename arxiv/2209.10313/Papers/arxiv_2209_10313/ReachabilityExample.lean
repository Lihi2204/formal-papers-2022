module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans de Nivelle, Dina Muktubayeva,
   "Generating Tokenizers with Flat Automata", arXiv:2209.10313,
   https://arxiv.org/abs/2209.10313, DOI: https://doi.org/10.4204/EPTCS.370.5. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10313.Examples

/-!
# Concrete Reachability and Minimization Example (`Ex_reachability_while_for`)

This module formalizes Example `Ex_reachability_while_for` (`main.tex` L1457–1488) from Hans de
Nivelle and Dina Muktubayeva, *Generating Tokenizers with Flat Automata* (`arXiv:2209.10313`,
GandALF 2022).

## Main definitions

* `IdentForToken`: token set `{E, I, F}`.
* `forClassifier`: the 7-state deterministic classifier for lower-case/digit identifiers and the
  reserved word `"for"`.
* `expectedForReachability`: exact optimal reachability table `ρ*` on `forClassifier`.

## Main results

* `computeReachability_forClassifier`: `forClassifier.computeReachability` equals
  `expectedForReachability` everywhere, witnessing that 1-based states 3 and 6 carry `(I, 0)`
  rather than `(I, 1)` as printed in `main.tex` L1481–1482.
* `forClassifier_stateEquiv_iff_reachability`: the 5 blocks `({1}, {2, 4, 5}, {3}, {6}, {7})`
  induced by `ρ*` already equal the exact `StateEquiv` equivalence.
* `size_minimize_forClassifier`, `size_minimizeWithReachability_forClassifier`,
  `forClassifier_initial_reachability_blocks`: confirmation that the minimal classifier has
  5 states and the reachability-initialized partition is already final.
-/

namespace Papers.arxiv_2209_10313

public section

/-- Token set `{E, I, F}` for `Ex_reachability_while_for` (`main.tex` L1457–1488). -/
inductive IdentForToken where
  /-- Error token `E`. -/
  | err
  /-- Identifier token `I`. -/
  | ident
  /-- Reserved-word `"for"` token `F`. -/
  | kwFor
  deriving DecidableEq

/-- Transition border function assigning relative offsets for digits, lower-case letters, and an
optional distinguished lower-case letter `special`. -/
private noncomputable def forTrans (dDigit dLower : Option ℤ)
    (special : Option (Ascii × ℤ)) : BorderFunc Ascii (Option ℤ) :=
  let bDigit := rangeBool ch0 ch9
  let bLower := rangeBool cha chz
  let base := (BorderFunc.prod bDigit bLower).map fun p ↦
    if p.1 then dDigit else if p.2 then dLower else none
  match special with
  | none => base
  | some (sp, dSp) =>
    (BorderFunc.prod base (singleBool sp)).map fun p ↦
      if p.2 then some dSp else p.1

private theorem eval_forTrans_none (dDigit dLower : Option ℤ) (c : Ascii) :
    (forTrans dDigit dLower none).eval c =
      if isAsciiDigit c then dDigit else if isAsciiLower c then dLower else none := by
  simp only [forTrans, BorderFunc.eval_map, BorderFunc.eval_prod, eval_rangeBool,
    decide_eq_true_eq, Fin.le_iff_val_le_val]

private theorem eval_forTrans_some (dDigit dLower : Option ℤ) (sp : Ascii) (dSp : ℤ) (c : Ascii) :
    (forTrans dDigit dLower (some (sp, dSp))).eval c =
      if c = sp then some dSp
      else if isAsciiDigit c then dDigit else if isAsciiLower c then dLower else none := by
  simp only [forTrans, BorderFunc.eval_map, BorderFunc.eval_prod, eval_rangeBool,
    eval_singleBool, decide_eq_true_eq, Fin.le_iff_val_le_val]

/-- The 7-state deterministic classifier of `Ex_reachability_while_for` (`main.tex` L1457–1488),
using 0-based states `0..6` corresponding to paper states `1..7`. -/
noncomputable def forClassifier : Classifier Ascii IdentForToken where
  states :=
    [ { eps := ∅, trans := forTrans none (some 1) (some (chf, 2)), token := .err },
      { eps := ∅, trans := forTrans (some 2) (some 3) none, token := .ident },
      { eps := ∅, trans := forTrans (some 1) (some 2) (some (cho, 3)), token := .ident },
      { eps := ∅, trans := forTrans (some 0) (some 1) none, token := .ident },
      { eps := ∅, trans := forTrans (some (-1)) (some 0) none, token := .ident },
      { eps := ∅, trans := forTrans (some (-2)) (some (-1)) (some (chr, 1)), token := .ident },
      { eps := ∅, trans := forTrans (some (-3)) (some (-2)) none, token := .kwFor } ]
  nonempty := List.cons_ne_nil _ _
  eps_valid i hi j hj := by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp at hj
    | i + 7 => simp only [List.length_cons, List.length_nil] at hi; omega
  trans_valid i hi σ _ j hfun := by
    have hev := BorderFunc.eval_eq_of_toFun_eq_some hfun
    match i with
    | 0 =>
      simp only [List.getElem_cons_zero, eval_forTrans_some] at hev
      split_ifs at hev <;> (simp only [Option.some.injEq] at hev; subst hev; simp)
    | 1 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, eval_forTrans_none] at hev
      split_ifs at hev <;> (simp only [Option.some.injEq] at hev; subst hev; simp)
    | 2 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, eval_forTrans_some] at hev
      split_ifs at hev <;> (simp only [Option.some.injEq] at hev; subst hev; simp)
    | 3 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, eval_forTrans_none] at hev
      split_ifs at hev <;> (simp only [Option.some.injEq] at hev; subst hev; simp)
    | 4 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, eval_forTrans_none] at hev
      split_ifs at hev <;> (simp only [Option.some.injEq] at hev; subst hev; simp)
    | 5 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, eval_forTrans_some] at hev
      split_ifs at hev <;> (simp only [Option.some.injEq] at hev; subst hev; simp)
    | 6 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, eval_forTrans_none] at hev
      split_ifs at hev <;> (simp only [Option.some.injEq] at hev; subst hev; simp)
    | i + 7 => simp only [List.length_cons, List.length_nil] at hi; omega

theorem size_forClassifier : forClassifier.size = 7 := by
  rfl

theorem isDeterministic_forClassifier : forClassifier.IsDeterministic := by
  rw [Classifier.isDeterministic_iff]
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | i + 7 => rw [size_forClassifier] at hi; omega

private def fState (n : ℕ) (h : n < 7 := by decide) : Fin forClassifier.size :=
  ⟨n, by rw [size_forClassifier]; exact h⟩

private theorem token_fState (k : ℕ) (hk : k < 7) :
    forClassifier.token (fState k hk) =
      match k with
      | 0 => .err
      | 6 => .kwFor
      | _ => .ident := by
  rw [Classifier.token_eq]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

private theorem stepDet_of_eval_some {i q : Fin forClassifier.size} {c : Ascii} (d : ℤ)
    (hi : i.val < forClassifier.states.length)
    (hd : (forClassifier.states[i.val]'hi).trans.eval c = some d)
    (hsum : (q.val : ℤ) = (i.val : ℤ) + d) :
    forClassifier.stepDet i c = some q :=
  (Classifier.stepDet_eq_some_iff forClassifier i q c).2 ⟨d, hd, hsum⟩

private theorem stepDet_of_eval_none {i : Fin forClassifier.size} {c : Ascii}
    (hi : i.val < forClassifier.states.length)
    (hd : (forClassifier.states[i.val]'hi).trans.eval c = none) :
    forClassifier.stepDet i c = none := by
  cases hs : forClassifier.stepDet i c with
  | none => rfl
  | some q =>
    obtain ⟨d, hd', _⟩ := (Classifier.stepDet_eq_some_iff ..).1 hs
    rw [hd] at hd'; simp at hd'

private theorem stepDet_fState_0 (c : Ascii) :
    forClassifier.stepDet (fState 0) c =
      if c = chf then some (fState 2) else if isAsciiLower c then some (fState 1) else none := by
  have hi_len : (fState 0).val < forClassifier.states.length := (fState 0).isLt
  have hev : (forClassifier.states[(fState 0).val]'hi_len).trans.eval c =
      if c = chf then some 2 else if isAsciiLower c then some 1 else none := by
    simp only [fState, forClassifier, List.getElem_cons_zero, eval_forTrans_some]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; omega
    · rfl
    · rfl
    · rfl
  split_ifs with h1 h2
  · exact stepDet_of_eval_some 2 hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_some 1 hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_none hi_len (hev.trans (by split_ifs; rfl))

private theorem stepDet_fState_134 (i : Fin forClassifier.size)
    (hi : i = fState 1 ∨ i = fState 3 ∨ i = fState 4) (c : Ascii) :
    forClassifier.stepDet i c =
      if isAsciiDigit c then some (fState 3)
      else if isAsciiLower c then some (fState 4) else none := by
  have hi_len : i.val < forClassifier.states.length := i.isLt
  rcases hi with rfl | rfl | rfl
  · have hev : (forClassifier.states[(fState 1).val]'hi_len).trans.eval c =
        if isAsciiDigit c then some 2 else if isAsciiLower c then some 3 else none := by
      simp only [fState, forClassifier, List.getElem_cons_succ, List.getElem_cons_zero,
        eval_forTrans_none]
    split_ifs with h1 h2
    · exact stepDet_of_eval_some 2 hi_len
        (hev.trans (by split_ifs; rfl)) (by simp [fState])
    · exact stepDet_of_eval_some 3 hi_len
        (hev.trans (by split_ifs; rfl)) (by simp [fState])
    · exact stepDet_of_eval_none hi_len (hev.trans (by split_ifs; rfl))
  · have hev : (forClassifier.states[(fState 3).val]'hi_len).trans.eval c =
        if isAsciiDigit c then some 0 else if isAsciiLower c then some 1 else none := by
      simp only [fState, forClassifier, List.getElem_cons_succ, List.getElem_cons_zero,
        eval_forTrans_none]
    split_ifs with h1 h2
    · exact stepDet_of_eval_some 0 hi_len
        (hev.trans (by split_ifs; rfl)) (by simp [fState])
    · exact stepDet_of_eval_some 1 hi_len
        (hev.trans (by split_ifs; rfl)) (by simp [fState])
    · exact stepDet_of_eval_none hi_len (hev.trans (by split_ifs; rfl))
  · have hev : (forClassifier.states[(fState 4).val]'hi_len).trans.eval c =
        if isAsciiDigit c then some (-1) else if isAsciiLower c then some 0 else none := by
      simp only [fState, forClassifier, List.getElem_cons_succ, List.getElem_cons_zero,
        eval_forTrans_none]
    split_ifs with h1 h2
    · exact stepDet_of_eval_some (-1) hi_len
        (hev.trans (by split_ifs; rfl)) (by simp [fState])
    · exact stepDet_of_eval_some 0 hi_len
        (hev.trans (by split_ifs; rfl)) (by simp [fState])
    · exact stepDet_of_eval_none hi_len (hev.trans (by split_ifs; rfl))

private theorem stepDet_fState_2 (c : Ascii) :
    forClassifier.stepDet (fState 2) c =
      if c = cho then some (fState 5)
      else if isAsciiDigit c then some (fState 3)
      else if isAsciiLower c then some (fState 4) else none := by
  have hi_len : (fState 2).val < forClassifier.states.length := (fState 2).isLt
  have hev : (forClassifier.states[(fState 2).val]'hi_len).trans.eval c =
      if c = cho then some 3 else if isAsciiDigit c then some 1
      else if isAsciiLower c then some 2 else none := by
    simp only [fState, forClassifier, List.getElem_cons_succ, List.getElem_cons_zero,
      eval_forTrans_some]
  split_ifs with h1 h2 h3
  · exact stepDet_of_eval_some 3 hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_some 1 hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_some 2 hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_none hi_len (hev.trans (by split_ifs; rfl))

private theorem stepDet_fState_5 (c : Ascii) :
    forClassifier.stepDet (fState 5) c =
      if c = chr then some (fState 6)
      else if isAsciiDigit c then some (fState 3)
      else if isAsciiLower c then some (fState 4) else none := by
  have hi_len : (fState 5).val < forClassifier.states.length := (fState 5).isLt
  have hev : (forClassifier.states[(fState 5).val]'hi_len).trans.eval c =
      if c = chr then some 1 else if isAsciiDigit c then some (-2)
      else if isAsciiLower c then some (-1) else none := by
    simp only [fState, forClassifier, List.getElem_cons_succ, List.getElem_cons_zero,
      eval_forTrans_some]
  split_ifs with h1 h2 h3
  · exact stepDet_of_eval_some 1 hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_some (-2) hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_some (-1) hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_none hi_len (hev.trans (by split_ifs; rfl))

private theorem stepDet_fState_6 (c : Ascii) :
    forClassifier.stepDet (fState 6) c =
      if isAsciiDigit c then some (fState 3)
      else if isAsciiLower c then some (fState 4) else none := by
  have hi_len : (fState 6).val < forClassifier.states.length := (fState 6).isLt
  have hev : (forClassifier.states[(fState 6).val]'hi_len).trans.eval c =
      if isAsciiDigit c then some (-3) else if isAsciiLower c then some (-2) else none := by
    simp only [fState, forClassifier, List.getElem_cons_succ, List.getElem_cons_zero,
      eval_forTrans_none]
  split_ifs with h1 h2
  · exact stepDet_of_eval_some (-3) hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_some (-2) hi_len
      (hev.trans (by split_ifs; rfl)) (by simp [fState])
  · exact stepDet_of_eval_none hi_len (hev.trans (by split_ifs; rfl))

/-- Expected optimal reachability function `ρ*` for `forClassifier` (`Ex_reachability_while_for`):
states 3 and 6 (0-based 2 and 5) have token `I ≠ E`, hence `(I, 0)` (not `(I, 1)` as printed in
`main.tex` L1481–1482). -/
def expectedForReachability : Classifier.ReachabilityFunc forClassifier := fun i t ↦
  match i.val, t with
  | 0, .ident => some 1
  | 0, .kwFor => some 3
  | 1, .ident => some 0
  | 2, .ident => some 0
  | 2, .kwFor => some 2
  | 3, .ident => some 0
  | 4, .ident => some 0
  | 5, .ident => some 0
  | 5, .kwFor => some 1
  | 6, .ident => some 1
  | 6, .kwFor => some 0
  | _, _ => none

private theorem forClassifier_ident_closed (i : Fin forClassifier.size)
    (hi : i = fState 1 ∨ i = fState 3 ∨ i = fState 4) (w : List Ascii) :
    ∀ q : Fin forClassifier.size, forClassifier.runDet i w = some q →
      q = fState 1 ∨ q = fState 3 ∨ q = fState 4 := by
  induction w generalizing i with
  | nil =>
    intro q hrun
    rw [Classifier.runDet_nil] at hrun
    exact Option.some_injective _ hrun ▸ hi
  | cons c u ih =>
    intro q hrun
    rw [Classifier.runDet_cons, stepDet_fState_134 i hi c] at hrun
    split_ifs at hrun
    · exact ih (fState 3) (Or.inr (Or.inl rfl)) q hrun
    · exact ih (fState 4) (Or.inr (Or.inr rfl)) q hrun
    · simp at hrun

private theorem forClassifier_no_kwFor_of_134 (i : Fin forClassifier.size)
    (hi : i = fState 1 ∨ i = fState 3 ∨ i = fState 4) (m : ℕ) :
    ¬ forClassifier.HasTokenPath i IdentForToken.kwFor m := by
  intro hp
  obtain ⟨_, w, _, q, hrun, htok⟩ := Classifier.hasTokenPath_iff.1 hp
  rcases forClassifier_ident_closed i hi w q hrun with rfl | rfl | rfl
  · rw [token_fState 1 (by decide)] at htok; cases htok
  · rw [token_fState 3 (by decide)] at htok; cases htok
  · rw [token_fState 4 (by decide)] at htok; cases htok

/-- Exact optimal reachability table for `Ex_reachability_while_for`: `computeReachability` equals
`expectedForReachability` at every state and token (also witnessing that 1-based states 3 and 6
map `I ↦ some 0` rather than `some 1`). -/
theorem computeReachability_forClassifier :
    forClassifier.computeReachability = expectedForReachability := by
  refine (Classifier.computeReachability_isOptimal forClassifier).unique ?_
  have hstep_0a : forClassifier.stepDet (fState 0) cha = some (fState 1) := by
    rw [stepDet_fState_0]
    split_ifs with h1 h2
    · exact absurd h1 (by decide)
    · rfl
    · exact absurd (by decide : isAsciiLower cha) h2
  have hstep_0f : forClassifier.stepDet (fState 0) chf = some (fState 2) := by
    rw [stepDet_fState_0]; simp
  have hstep_2o : forClassifier.stepDet (fState 2) cho = some (fState 5) := by
    rw [stepDet_fState_2]; simp
  have hstep_5r : forClassifier.stepDet (fState 5) chr = some (fState 6) := by
    rw [stepDet_fState_5]; simp
  have hstep_6a : forClassifier.stepDet (fState 6) cha = some (fState 4) := by
    rw [stepDet_fState_6]
    split_ifs with h1 h2
    · exact absurd h1 (by decide)
    · rfl
    · exact absurd (by decide : isAsciiLower cha) h2
  have htok := token_fState
  have herr : forClassifier.errorToken = IdentForToken.err := by
    rw [Classifier.errorToken_eq, show forClassifier.start = fState 0 from
      Fin.ext (Classifier.start_val _)]
    exact token_fState 0 (by decide)
  have hpath0I : forClassifier.HasTokenPath (fState 0) .ident 1 :=
    Classifier.hasTokenPath_iff.2 ⟨by rw [herr]; decide, [cha], rfl, fState 1,
      by rw [Classifier.runDet_cons, hstep_0a, Option.bind_some, Classifier.runDet_nil],
      htok 1 (by decide)⟩
  have hpath5F : forClassifier.HasTokenPath (fState 5) .kwFor 1 :=
    Classifier.hasTokenPath_iff.2 ⟨by rw [herr]; decide, [chr], rfl, fState 6,
      by rw [Classifier.runDet_cons, hstep_5r, Option.bind_some, Classifier.runDet_nil],
      htok 6 (by decide)⟩
  have hpath2F : forClassifier.HasTokenPath (fState 2) .kwFor 2 :=
    Classifier.hasTokenPath_iff.2 ⟨by rw [herr]; decide, [cho, chr], rfl, fState 6,
      by rw [Classifier.runDet_cons, hstep_2o, Option.bind_some, Classifier.runDet_cons,
        hstep_5r, Option.bind_some, Classifier.runDet_nil],
      htok 6 (by decide)⟩
  have hpath0F : forClassifier.HasTokenPath (fState 0) .kwFor 3 :=
    Classifier.hasTokenPath_iff.2 ⟨by rw [herr]; decide, [chf, cho, chr], rfl, fState 6,
      by rw [Classifier.runDet_cons, hstep_0f, Option.bind_some, Classifier.runDet_cons,
        hstep_2o, Option.bind_some, Classifier.runDet_cons, hstep_5r, Option.bind_some,
        Classifier.runDet_nil],
      htok 6 (by decide)⟩
  have hpath6I : forClassifier.HasTokenPath (fState 6) .ident 1 :=
    Classifier.hasTokenPath_iff.2 ⟨by rw [herr]; decide, [cha], rfl, fState 4,
      by rw [Classifier.runDet_cons, hstep_6a, Option.bind_some, Classifier.runDet_nil],
      htok 4 (by decide)⟩
  have hno_5F0 : ¬ forClassifier.HasTokenPath (fState 5) .kwFor 0 := by
    rw [Classifier.hasTokenPath_zero_iff, htok 5 (by decide)]; simp
  have hno_2F1 : ∀ m < 2, ¬ forClassifier.HasTokenPath (fState 2) .kwFor m := by
    intro m hm hp
    match m with
    | 0 =>
      rw [Classifier.hasTokenPath_zero_iff, htok 2 (by decide)] at hp; simp at hp
    | 1 =>
      obtain ⟨_, w, hlen, q, hrun, hqtok⟩ := Classifier.hasTokenPath_iff.1 hp
      cases w with
      | nil => simp at hlen
      | cons c l =>
        have hl : l = [] := by simpa using hlen
        subst hl
        rw [Classifier.runDet_cons, stepDet_fState_2] at hrun
        split_ifs at hrun <;> simp only [Option.bind_some, Option.bind_none, Classifier.runDet_nil,
          Option.some.injEq, reduceCtorEq] at hrun
        · subst hrun; rw [htok 5 (by decide)] at hqtok; simp at hqtok
        · subst hrun; rw [htok 3 (by decide)] at hqtok; simp at hqtok
        · subst hrun; rw [htok 4 (by decide)] at hqtok; simp at hqtok
  have hno_0F2 : ∀ m < 3, ¬ forClassifier.HasTokenPath (fState 0) .kwFor m := by
    intro m hm hp
    match m with
    | 0 =>
      rw [Classifier.hasTokenPath_zero_iff, htok 0 (by decide)] at hp; simp at hp
    | m' + 1 =>
      obtain ⟨_, w, hlen, q, hrun, hqtok⟩ := Classifier.hasTokenPath_iff.1 hp
      cases w with
      | nil => simp at hlen
      | cons c l =>
        have hlen' : l.length = m' := by simp at hlen; omega
        rw [Classifier.runDet_cons, stepDet_fState_0] at hrun
        split_ifs at hrun
        · exact hno_2F1 m' (by omega)
            (Classifier.hasTokenPath_iff.2 ⟨by rw [herr]; decide, l, hlen', q, hrun, hqtok⟩)
        · exact forClassifier_no_kwFor_of_134 (fState 1) (Or.inl rfl) m'
            (Classifier.hasTokenPath_iff.2 ⟨by rw [herr]; decide, l, hlen', q, hrun, hqtok⟩)
        · simp at hrun
  rw [Classifier.isOptimalReachability_iff]
  intro i t
  have hi_lt : i.val < 7 := i.isLt
  match hival : i.val, t with
  | _, .err =>
    refine ⟨fun n hn ↦ by simp [expectedForReachability, hival] at hn, fun _ m hm ↦ ?_⟩
    exact (Classifier.hasTokenPath_iff.1 hm).1 herr.symm
  | 0, .ident =>
    have hi0 : i = fState 0 := Fin.ext hival
    subst hi0
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    refine ⟨hpath0I, fun m hm ↦ ?_⟩
    cases m with
    | zero =>
      rw [Classifier.hasTokenPath_zero_iff, htok 0 (by decide)] at hm; simp at hm
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | 0, .kwFor =>
    have hi0 : i = fState 0 := Fin.ext hival
    subst hi0
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    exact ⟨hpath0F, fun m hm ↦ not_lt.1 fun hlt ↦ hno_0F2 m hlt hm⟩
  | 1, .ident =>
    have hi1 : i = fState 1 := Fin.ext hival
    subst hi1
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    exact ⟨(Classifier.hasTokenPath_zero_iff ..).2 ⟨by rw [herr]; decide, htok 1 (by decide)⟩,
      fun _ _ ↦ Nat.zero_le _⟩
  | 1, .kwFor =>
    have hi1 : i = fState 1 := Fin.ext hival
    subst hi1
    exact ⟨fun n hn ↦ by simp [expectedForReachability, fState] at hn,
      fun _ m ↦ forClassifier_no_kwFor_of_134 (fState 1) (Or.inl rfl) m⟩
  | 2, .ident =>
    have hi2 : i = fState 2 := Fin.ext hival
    subst hi2
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    exact ⟨(Classifier.hasTokenPath_zero_iff ..).2 ⟨by rw [herr]; decide, htok 2 (by decide)⟩,
      fun _ _ ↦ Nat.zero_le _⟩
  | 2, .kwFor =>
    have hi2 : i = fState 2 := Fin.ext hival
    subst hi2
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    exact ⟨hpath2F, fun m hm ↦ not_lt.1 fun hlt ↦ hno_2F1 m hlt hm⟩
  | 3, .ident =>
    have hi3 : i = fState 3 := Fin.ext hival
    subst hi3
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    exact ⟨(Classifier.hasTokenPath_zero_iff ..).2 ⟨by rw [herr]; decide, htok 3 (by decide)⟩,
      fun _ _ ↦ Nat.zero_le _⟩
  | 3, .kwFor =>
    have hi3 : i = fState 3 := Fin.ext hival
    subst hi3
    exact ⟨fun n hn ↦ by simp [expectedForReachability, fState] at hn,
      fun _ m ↦ forClassifier_no_kwFor_of_134 (fState 3) (Or.inr (Or.inl rfl)) m⟩
  | 4, .ident =>
    have hi4 : i = fState 4 := Fin.ext hival
    subst hi4
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    exact ⟨(Classifier.hasTokenPath_zero_iff ..).2 ⟨by rw [herr]; decide, htok 4 (by decide)⟩,
      fun _ _ ↦ Nat.zero_le _⟩
  | 4, .kwFor =>
    have hi4 : i = fState 4 := Fin.ext hival
    subst hi4
    exact ⟨fun n hn ↦ by simp [expectedForReachability, fState] at hn,
      fun _ m ↦ forClassifier_no_kwFor_of_134 (fState 4) (Or.inr (Or.inr rfl)) m⟩
  | 5, .ident =>
    have hi5 : i = fState 5 := Fin.ext hival
    subst hi5
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    exact ⟨(Classifier.hasTokenPath_zero_iff ..).2 ⟨by rw [herr]; decide, htok 5 (by decide)⟩,
      fun _ _ ↦ Nat.zero_le _⟩
  | 5, .kwFor =>
    have hi5 : i = fState 5 := Fin.ext hival
    subst hi5
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    refine ⟨hpath5F, fun m hm ↦ ?_⟩
    cases m with
    | zero => exact absurd hm hno_5F0
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | 6, .ident =>
    have hi6 : i = fState 6 := Fin.ext hival
    subst hi6
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    refine ⟨hpath6I, fun m hm ↦ ?_⟩
    cases m with
    | zero =>
      rw [Classifier.hasTokenPath_zero_iff, htok 6 (by decide)] at hm; simp at hm
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | 6, .kwFor =>
    have hi6 : i = fState 6 := Fin.ext hival
    subst hi6
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp [expectedForReachability, fState] at h⟩
    simp only [expectedForReachability, fState, Option.some.injEq] at hn
    subst hn
    exact ⟨(Classifier.hasTokenPath_zero_iff ..).2 ⟨by rw [herr]; decide, htok 6 (by decide)⟩,
      fun _ _ ↦ Nat.zero_le _⟩
  | _ + 7, _ => omega

/-- The 5 equivalence classes `({1}, {2, 4, 5}, {3}, {6}, {7})` induced by `ρ*` on
`forClassifier` already form the exact `StateEquiv` congruence (`Ex_reachability_while_for`,
`main.tex` L1486–1487). -/
theorem forClassifier_stateEquiv_iff_reachability (i j : Fin forClassifier.size) :
    forClassifier.StateEquiv i j ↔
      forClassifier.computeReachability i = forClassifier.computeReachability j := by
  constructor
  · exact (Classifier.computeReachability_isOptimal forClassifier).eq_of_stateEquiv
  · intro h
    rw [computeReachability_forClassifier] at h
    have h134 : ∀ a b : Fin forClassifier.size,
        (a = fState 1 ∨ a = fState 3 ∨ a = fState 4) →
        (b = fState 1 ∨ b = fState 3 ∨ b = fState 4) →
        forClassifier.StateEquiv a b := by
      intro a b ha hb
      refine Classifier.stateEquiv_of_congruence
        (fun x y ↦ (x = fState 1 ∨ x = fState 3 ∨ x = fState 4) ∧
          (y = fState 1 ∨ y = fState 3 ∨ y = fState 4)) ?_ ?_ a b ⟨ha, hb⟩
      · intro x y ⟨hx, hy⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp only [token_fState]
      · intro x y ⟨hx, hy⟩ σ
        rw [stepDet_fState_134 x hx σ, stepDet_fState_134 y hy σ]
        split_ifs
        · exact Option.Rel.some ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        · exact Option.Rel.some ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
        · exact Option.Rel.none
    have hi_lt : i.val < 7 := i.isLt
    have hj_lt : j.val < 7 := j.isLt
    have hI := congrFun h IdentForToken.ident
    have hF := congrFun h IdentForToken.kwFor
    match hi : i.val, hj : j.val with
    | 0, 0 | 2, 2 | 5, 5 | 6, 6 =>
      have : i = j := Fin.ext (by omega)
      subst this; exact Classifier.StateEquiv.refl _ _
    | 1, 1 | 1, 3 | 1, 4 | 3, 1 | 3, 3 | 3, 4 | 4, 1 | 4, 3 | 4, 4 =>
      exact h134 i j (by
        rcases show i.val = 1 ∨ i.val = 3 ∨ i.val = 4 by omega with h1 | h3 | h4
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h3))
        · exact Or.inr (Or.inr (Fin.ext h4))) (by
        rcases show j.val = 1 ∨ j.val = 3 ∨ j.val = 4 by omega with h1 | h3 | h4
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h3))
        · exact Or.inr (Or.inr (Fin.ext h4)))
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
    | 1, 0 | 1, 2 | 1, 5 | 1, 6
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
    | 3, 0 | 3, 2 | 3, 5 | 3, 6
    | 4, 0 | 4, 2 | 4, 5 | 4, 6
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 =>
      simp [expectedForReachability, hi, hj] at hI hF
    | _ + 7, _ | _, _ + 7 => omega

private def forReps (k : Fin 5) : Fin forClassifier.size :=
  match k.val with
  | 0 => fState 0
  | 1 => fState 1
  | 2 => fState 2
  | 3 => fState 5
  | _ => fState 6

private theorem forReps_reach_inj {a b : Fin 5}
    (h : expectedForReachability (forReps a) = expectedForReachability (forReps b)) : a = b := by
  have hI := congrFun h IdentForToken.ident
  have hF := congrFun h IdentForToken.kwFor
  have ha : a.val < 5 := a.isLt
  have hb : b.val < 5 := b.isLt
  match ha' : a.val, hb' : b.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact Fin.ext (by omega)
  | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 =>
    simp [forReps, ha', hb', expectedForReachability, fState] at hI hF
  | _ + 5, _ | _, _ + 5 => omega

/-- The minimized classifier for `Ex_reachability_while_for` has exactly 5 states (`main.tex`
L1486–1487). -/
theorem size_minimize_forClassifier : forClassifier.minimize.size = 5 := by
  rw [Classifier.size_minimize]
  set P := forClassifier.hopcroftPartition forClassifier.token
  let toBlock : Fin 5 → Fin P.blocks.length := fun k ↦ P.indexOf (forReps k)
  have hinj : Function.Injective toBlock := by
    intro a b hab
    have hsame : P.SameBlock (forReps a) (forReps b) := (P.sameBlock_iff_indexOf_eq _ _).2 hab
    have heq := (Classifier.hopcroftPartition_token_sameBlock_iff forClassifier _ _).1 hsame
    have hreach := (forClassifier_stateEquiv_iff_reachability _ _).1 heq
    rw [computeReachability_forClassifier] at hreach
    exact forReps_reach_inj hreach
  have hsurj : Function.Surjective toBlock := by
    intro b
    set q := P.blockMin b
    have hq_lt : q.val < 7 := q.isLt
    have hmem : ∀ r : Fin forClassifier.size, forClassifier.StateEquiv q r → P.indexOf r = b := by
      intro r hr
      have hsame : P.SameBlock q r :=
        (Classifier.hopcroftPartition_token_sameBlock_iff forClassifier _ _).2 hr
      have hidx := (P.sameBlock_iff_indexOf_eq q r).1 hsame
      rw [← hidx]
      exact (P.indexOf_eq_iff q b).2 (P.blockMin_mem b)
    match hqv : q.val with
    | 0 =>
      exact ⟨0, hmem (fState 0) (by rw [show q = fState 0 from Fin.ext hqv]; exact .refl _ _)⟩
    | 1 =>
      exact ⟨1, hmem (fState 1) (by rw [show q = fState 1 from Fin.ext hqv]; exact .refl _ _)⟩
    | 2 =>
      exact ⟨2, hmem (fState 2) (by rw [show q = fState 2 from Fin.ext hqv]; exact .refl _ _)⟩
    | 3 =>
      refine ⟨1, hmem (fState 1) ((forClassifier_stateEquiv_iff_reachability ..).2 ?_)⟩
      rw [computeReachability_forClassifier]
      funext t; cases t <;> simp [expectedForReachability, hqv, fState]
    | 4 =>
      refine ⟨1, hmem (fState 1) ((forClassifier_stateEquiv_iff_reachability ..).2 ?_)⟩
      rw [computeReachability_forClassifier]
      funext t; cases t <;> simp [expectedForReachability, hqv, fState]
    | 5 =>
      exact ⟨3, hmem (fState 5) (by rw [show q = fState 5 from Fin.ext hqv]; exact .refl _ _)⟩
    | 6 =>
      exact ⟨4, hmem (fState 6) (by rw [show q = fState 6 from Fin.ext hqv]; exact .refl _ _)⟩
    | _ + 7 => omega
  have hcard : Fintype.card (Fin 5) = Fintype.card (Fin P.blocks.length) :=
    Fintype.card_of_bijective ⟨hinj, hsurj⟩
  simpa using hcard.symm

/-- Strategy 2 minimization (`minimizeWithReachability`) on `Ex_reachability_while_for` also has
exactly 5 states. -/
theorem size_minimizeWithReachability_forClassifier :
    forClassifier.minimizeWithReachability.size = 5 := by
  rw [Classifier.size_minimizeWithReachability, size_minimize_forClassifier]

/-- The initial partition induced by `computeReachability` on `Ex_reachability_while_for` already
has 5 blocks, matching the final minimal partition (`main.tex` L1486–1487). -/
theorem forClassifier_initial_reachability_blocks :
    (Classifier.StatePartition.ofFun forClassifier
      forClassifier.computeReachability).blocks.length = 5 := by
  set P := Classifier.StatePartition.ofFun forClassifier forClassifier.computeReachability
  let toBlock : Fin 5 → Fin P.blocks.length := fun k ↦ P.indexOf (forReps k)
  have hinj : Function.Injective toBlock := by
    intro a b hab
    have hsame : P.SameBlock (forReps a) (forReps b) := (P.sameBlock_iff_indexOf_eq _ _).2 hab
    have hreach := (Classifier.StatePartition.sameBlock_ofFun_iff ..).1 hsame
    rw [computeReachability_forClassifier] at hreach
    exact forReps_reach_inj hreach
  have hsurj : Function.Surjective toBlock := by
    intro b
    set q := P.blockMin b
    have hq_lt : q.val < 7 := q.isLt
    have hmem : ∀ r : Fin forClassifier.size,
        forClassifier.computeReachability q = forClassifier.computeReachability r →
        P.indexOf r = b := by
      intro r hr
      have hsame : P.SameBlock q r := (Classifier.StatePartition.sameBlock_ofFun_iff ..).2 hr
      have hidx := (P.sameBlock_iff_indexOf_eq q r).1 hsame
      rw [← hidx]
      exact (P.indexOf_eq_iff q b).2 (P.blockMin_mem b)
    match hqv : q.val with
    | 0 => exact ⟨0, hmem (fState 0) (by rw [show q = fState 0 from Fin.ext hqv])⟩
    | 1 => exact ⟨1, hmem (fState 1) (by rw [show q = fState 1 from Fin.ext hqv])⟩
    | 2 => exact ⟨2, hmem (fState 2) (by rw [show q = fState 2 from Fin.ext hqv])⟩
    | 3 =>
      refine ⟨1, hmem (fState 1) ?_⟩
      rw [computeReachability_forClassifier]
      funext t; cases t <;> simp [expectedForReachability, hqv, fState]
    | 4 =>
      refine ⟨1, hmem (fState 1) ?_⟩
      rw [computeReachability_forClassifier]
      funext t; cases t <;> simp [expectedForReachability, hqv, fState]
    | 5 => exact ⟨3, hmem (fState 5) (by rw [show q = fState 5 from Fin.ext hqv])⟩
    | 6 => exact ⟨4, hmem (fState 6) (by rw [show q = fState 6 from Fin.ext hqv])⟩
    | _ + 7 => omega
  have hcard : Fintype.card (Fin 5) = Fintype.card (Fin P.blocks.length) :=
    Fintype.card_of_bijective ⟨hinj, hsurj⟩
  simpa using hcard.symm

end

end Papers.arxiv_2209_10313
