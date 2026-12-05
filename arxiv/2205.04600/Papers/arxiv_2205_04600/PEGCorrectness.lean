module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Moss, Brynn Harrington, Emily Hoppe,
   "Parsing Expression GLL", arXiv:2205.04600, https://arxiv.org/abs/2205.04600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04600.Closure

/-!
# Soundness and Completeness of PEGLL for Pure PEGs

Proves exact equivalence between the PEGLL algorithm (`Papers.arxiv_2205_04600.run`,
`extractResult`, Figures 2-8 of `main.tex`) and the denotational PEG semantics of Section 2
(`Papers.arxiv_2205_04600.PEGEval`, Figure 1 `main.tex:64-97`) on all pure PEGs (`IsPurePEG`).
Also connects the single-character terminal transition of `processDesc` to the `charLexer` +
`testSelect` machinery of Section 4.1 (`Papers.arxiv_2205_04600.Lexer`).

## Main definitions

- `Papers.arxiv_2205_04600.PrefixMatch`: inductive characterization of matching the first `d`
  atoms of an alternate against `s[i..j)` under `PEGEval`.
- `Papers.arxiv_2205_04600.PurePEGSoundInv`: step-preserved soundness invariant linking every
  PEGLL descriptor, BSR element, FailCRF edge, and popped entry to `PEGEval G.toPEG`.

## Main results

- `Papers.arxiv_2205_04600.pegll_purePEG_sound`: every popped entry and complete BSR element
  produced by `run G nts s` on a pure PEG is sound with respect to `PEGEval G.toPEG`.
- `Papers.arxiv_2205_04600.pegll_purePEG_complete`: every `PEGEval G.toPEG` derivation from a
  demanded nonterminal is materialized in `popped` and (on match) as a complete BSR element.
- `Papers.arxiv_2205_04600.pegll_purePEG_exact`: exact 1:1 agreement between
  `extractResult G (run G nts s)` and `PEGEval G.toPEG (.nt G.start) s r`.
- `Papers.arxiv_2205_04600.pegll_purePEG_fullLanguage_iff`: unconditional characterization of
  `G.toPEG.fullLanguage` via `extractResult G (run G nts s) = some s.length`.
- `Papers.arxiv_2205_04600.testSelect_charLexer_iff_getElem?`: bridge between `testSelect` on
  `charLexer` and the terminal check `s[cI]? = some a` in `processDesc`.
-/

public section

namespace Papers.arxiv_2205_04600

universe u v

/-! ### Section 4.1 Bridge: `charLexer` + `testSelect` and `processDesc` -/

section LexerBridge

variable {T : Type u} [DecidableEq T]

/-- `testSelect` for a singleton terminal `{a}` under `charLexer` succeeds with right extent `r`
if and only if `a ∈ allTokens`, `s[cI]? = some a`, and `r = cI + 1` (connecting Figure 9
`main.tex:311-330` with the terminal step of Figure 6 `main.tex:200-204`). -/
theorem testSelect_charLexer_iff_getElem? (allTokens : List T) (s : List T) (cI : ℕ) (a : T)
    (r : ℕ) :
    testSelect false (fun t ↦ decide (t = a)) ((charLexer T).tokens allTokens s cI) cI = some r ↔
      a ∈ allTokens ∧ s[cI]? = some a ∧ r = cI + 1 := by
  rw [testSelect_singleton_terminal, charLexer_maxExtent_eq_some_iff]

end LexerBridge

/-! ### Prefix Matching and Denotational PEG Bridges -/

section PrefixBridge

variable {T : Type u} {NT : Type v}

/-- Inductive evidence that the first `d` atoms of sequence `seq` match `s[i..j)` under
`PEGEval G.toPEG`. -/
inductive PrefixMatch (G : PEGLLGrammar T NT) (s : List T) (seq : List (Atom T NT)) :
    ℕ → ℕ → ℕ → Prop
  | zero (i : ℕ) (hi : i ≤ s.length) : PrefixMatch G s seq 0 i i
  | stepTerm {d i j : ℕ} {a : T}
      (hprev : PrefixMatch G s seq d i j)
      (hat : seq[d]? = some (.term a))
      (hget : s[j]? = some a) :
      PrefixMatch G s seq (d + 1) i (j + 1)
  | stepNt {d i j k : ℕ} {Y : NT}
      (hprev : PrefixMatch G s seq d i j)
      (hat : seq[d]? = some (.nt Y))
      (hjk : j ≤ k) (hks : k ≤ s.length)
      (hev : PEGEval G.toPEG (.nt Y) (s.drop j) (some (s.drop k))) :
      PrefixMatch G s seq (d + 1) i k
  | stepAnd {d i j k : ℕ} {Y : NT}
      (hprev : PrefixMatch G s seq d i j)
      (hat : seq[d]? = some (.andNt Y))
      (hev : PEGEval G.toPEG (.nt Y) (s.drop j) (some (s.drop k))) :
      PrefixMatch G s seq (d + 1) i j
  | stepNot {d i j : ℕ} {Y : NT}
      (hprev : PrefixMatch G s seq d i j)
      (hat : seq[d]? = some (.notNt Y))
      (hev : PEGEval G.toPEG (.nt Y) (s.drop j) none) :
      PrefixMatch G s seq (d + 1) i j

/-- Index ordering `i ≤ j ≤ s.length` for `PrefixMatch`. -/
theorem PrefixMatch.bounds {G : PEGLLGrammar T NT} {s : List T} {seq : List (Atom T NT)}
    {d i j : ℕ} (h : PrefixMatch G s seq d i j) :
    i ≤ j ∧ j ≤ s.length := by
  induction h with
  | zero i hi => exact ⟨Nat.le_refl i, hi⟩
  | @stepTerm d i j a _ _ hget ih =>
    have hlt : j < s.length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget
    exact ⟨ih.1.trans (Nat.le_succ j), hlt⟩
  | stepNt _ _ hjk hks _ ih => exact ⟨ih.1.trans hjk, hks⟩
  | stepAnd _ _ _ ih => exact ih
  | stepNot _ _ _ ih => exact ih

/-- Helper: if `l[d]? = some x`, then `l.drop d = x :: l.drop (d + 1)`. -/
private theorem drop_eq_cons_of_getElem? {α : Type*} {l : List α} {d : ℕ} {x : α}
    (h : l[d]? = some x) : l.drop d = x :: l.drop (d + 1) := by
  have hlt : d < l.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at h
  have hel : l[d]'hlt = x := by simpa [List.getElem?_eq_getElem hlt] using h
  rw [List.drop_eq_getElem_cons hlt, hel]

/-- Helper: `[a] <+: s.drop j` if and only if `s[j]? = some a`. -/
private theorem singleton_prefix_drop_iff {s : List T} {j : ℕ} {a : T} :
    [a] <+: s.drop j ↔ s[j]? = some a := by
  constructor
  · rintro ⟨v, hv⟩
    have hlt : j < s.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)] at hv
      simp at hv
    rw [List.drop_eq_getElem_cons hlt] at hv
    simp only [List.singleton_append, List.cons.injEq] at hv
    rw [List.getElem?_eq_getElem hlt, hv.1]
  · intro hget
    exact ⟨s.drop (j + 1), by rw [drop_eq_cons_of_getElem? hget]; rfl⟩

/-- Key sequence-evaluation bridge: a matched prefix `PrefixMatch G s seq d i j` combined with an
evaluation of the remaining suffix `seq.drop d` at `s.drop j` yields an evaluation of the full
sequence `seqToPExpr seq` at `s.drop i`. -/
theorem seqToPExpr_eval_of_prefixMatch_tail {G : PEGLLGrammar T NT} {s : List T}
    {seq : List (Atom T NT)} {d i j : ℕ} {r : Option (List T)}
    (hpre : PrefixMatch G s seq d i j)
    (htail : PEGEval G.toPEG (seqToPExpr (seq.drop d)) (s.drop j) r) :
    PEGEval G.toPEG (seqToPExpr seq) (s.drop i) r := by
  induction hpre generalizing r with
  | zero i _ => simpa using htail
  | @stepTerm d i j a _ hat hget ih =>
    have hdrop : seq.drop d = .term a :: seq.drop (d + 1) := drop_eq_cons_of_getElem? hat
    have hsdrop : s.drop j = [a] ++ s.drop (j + 1) := by
      rw [drop_eq_cons_of_getElem? hget]; rfl
    apply ih
    rw [hdrop, seqToPExpr_cons, Atom.toPExpr_term]
    exact .seq_match (hsdrop ▸ .lit_match [a] (s.drop (j + 1))) htail
  | @stepNt d i j k Y _ hat _ _ hev ih =>
    have hdrop : seq.drop d = .nt Y :: seq.drop (d + 1) := drop_eq_cons_of_getElem? hat
    apply ih
    rw [hdrop, seqToPExpr_cons, Atom.toPExpr_nt]
    exact .seq_match hev htail
  | @stepAnd d i j k Y _ hat hev ih =>
    have hdrop : seq.drop d = .andNt Y :: seq.drop (d + 1) := drop_eq_cons_of_getElem? hat
    apply ih
    rw [hdrop, seqToPExpr_cons, Atom.toPExpr_andNt]
    exact .seq_match (.andPred_match hev) htail
  | @stepNot d i j Y _ hat hev ih =>
    have hdrop : seq.drop d = .notNt Y :: seq.drop (d + 1) := drop_eq_cons_of_getElem? hat
    apply ih
    rw [hdrop, seqToPExpr_cons, Atom.toPExpr_notNt]
    exact .seq_match (.notPred_match hev) htail

/-- Complete-sequence match from `PrefixMatch` at `d = seq.length`. -/
theorem seqToPExpr_eval_of_prefixMatch_end {G : PEGLLGrammar T NT} {s : List T}
    {seq : List (Atom T NT)} {d i j : ℕ}
    (hpre : PrefixMatch G s seq d i j) (hd : seq.length ≤ d) :
    PEGEval G.toPEG (seqToPExpr seq) (s.drop i) (some (s.drop j)) := by
  apply seqToPExpr_eval_of_prefixMatch_tail hpre
  rw [List.drop_eq_nil_of_le hd, seqToPExpr_nil]
  exact .eps (s.drop j)

/-- Sequence failure from `PrefixMatch` up to `d` and failure of atom `seq[d]?`. -/
theorem seqToPExpr_fail_of_prefixMatch {G : PEGLLGrammar T NT} {s : List T}
    {seq : List (Atom T NT)} {d i j : ℕ} {atom : Atom T NT}
    (hpre : PrefixMatch G s seq d i j) (hat : seq[d]? = some atom)
    (hfail : PEGEval G.toPEG atom.toPExpr (s.drop j) none) :
    PEGEval G.toPEG (seqToPExpr seq) (s.drop i) none := by
  apply seqToPExpr_eval_of_prefixMatch_tail hpre
  rw [drop_eq_cons_of_getElem? hat, seqToPExpr_cons]
  exact .seq_fail hfail

/-- Predicate stating that all alternates of `X` strictly preceding `a` fail on `s.drop cU`. -/
def EarlierAltsFail (G : PEGLLGrammar T NT) (s : List T) (X : NT) (a cU : ℕ) : Prop :=
  ∀ a' < a, ∀ seq', (G.rules X).alts[a']? = some seq' →
    PEGEval G.toPEG (seqToPExpr seq') (s.drop cU) none

/-- Ordered-choice evaluation bridge across `alts.drop a`. -/
theorem altsToPExpr_eval_of_drop {G : PEGLLGrammar T NT} {alts : List (List (Atom T NT))}
    {s' : List T} {r : Option (List T)} (a : ℕ)
    (hearlier : ∀ a' < a, ∀ seq', alts[a']? = some seq' →
      PEGEval G.toPEG (seqToPExpr seq') s' none)
    (htail : PEGEval G.toPEG (altsToPExpr (alts.drop a)) s' r) :
    PEGEval G.toPEG (altsToPExpr alts) s' r := by
  induction a generalizing alts with
  | zero => simpa using htail
  | succ a ih =>
    cases alts with
    | nil => simpa using htail
    | cons hd tl =>
      rw [altsToPExpr_cons]
      have hhd : PEGEval G.toPEG (seqToPExpr hd) s' none :=
        hearlier 0 (Nat.zero_lt_succ a) hd rfl
      refine .ordChoice_right hhd (ih ?_ htail)
      intro a' ha' seq' hseq'
      exact hearlier (a' + 1) (Nat.succ_lt_succ ha') seq' hseq'

/-- Nonterminal success when alternate `a` matches and all earlier alternates `< a` fail. -/
theorem nt_eval_some_of_alt {G : PEGLLGrammar T NT} {s : List T} {X : NT} {a cU cI : ℕ}
    {seq : List (Atom T NT)}
    (hearlier : EarlierAltsFail G s X a cU)
    (hseq : (G.rules X).alts[a]? = some seq)
    (hmatch : PEGEval G.toPEG (seqToPExpr seq) (s.drop cU) (some (s.drop cI))) :
    PEGEval G.toPEG (.nt X) (s.drop cU) (some (s.drop cI)) := by
  apply PEGEval.nt
  rw [PEGLLGrammar.toPEG_rule]
  refine altsToPExpr_eval_of_drop a hearlier ?_
  rw [drop_eq_cons_of_getElem? hseq, altsToPExpr_cons]
  exact .ordChoice_left hmatch

/-- Nonterminal failure when all alternates `< (G.rules X).alts.length` fail. -/
theorem nt_eval_none_of_all_fail {G : PEGLLGrammar T NT} {s : List T} {X : NT} {cU : ℕ}
    (hall : EarlierAltsFail G s X (G.rules X).alts.length cU) :
    PEGEval G.toPEG (.nt X) (s.drop cU) none := by
  apply PEGEval.nt
  rw [PEGLLGrammar.toPEG_rule]
  refine altsToPExpr_eval_of_drop (G.rules X).alts.length hall ?_
  rw [List.drop_eq_nil_of_le (Nat.le_refl _), altsToPExpr_nil]
  exact .fail _

end PrefixBridge

/-! ### Pure PEG Soundness Invariant -/

section PurePEGSoundness

variable {T : Type u} {NT : Type v}

/-- Soundness invariant on a single descriptor `(L, cU, cI)` for a pure PEG. -/
def SlotSound (G : PEGLLGrammar T NT) (s : List T) : Slot NT → ℕ → ℕ → Prop
  | .failSlot X, cU, cI =>
      cU = cI ∧ cU ≤ s.length ∧ EarlierAltsFail G s X (G.rules X).alts.length cU
  | .emptyDone _ _ _, _, _ => False
  | .alt X mode a d, cU, cI =>
      mode = .std ∧ cU ≤ cI ∧ cI ≤ s.length ∧ EarlierAltsFail G s X a cU ∧
      ∃ seq, (G.rules X).alts[a]? = some seq ∧ d ≤ seq.length ∧ PrefixMatch G s seq d cU cI

/-- Soundness invariant on a single BSR element `(L, i, j, k)` for a pure PEG. -/
def BSRSound (G : PEGLLGrammar T NT) (s : List T) (e : BSRElem NT) : Prop :=
  match e.slot with
  | .failSlot _ => False
  | .emptyDone X mode a =>
      mode = .std ∧ e.left = e.pivot ∧ e.pivot = e.right ∧ e.right ≤ s.length ∧
      EarlierAltsFail G s X a e.left ∧ (G.rules X).alts[a]? = some []
  | .alt X mode a d =>
      mode = .std ∧ e.ValidBounds ∧ e.right ≤ s.length ∧ EarlierAltsFail G s X a e.left ∧
      ∃ seq, (G.rules X).alts[a]? = some seq ∧ 0 < d ∧ d ≤ seq.length ∧
        PrefixMatch G s seq d e.left e.right

/-- Soundness invariant on a popped result `(X, j, res)` for a pure PEG. -/
def PopSound (G : PEGLLGrammar T NT) (s : List T) (p : PopEntry NT) : Prop :=
  p.pos ≤ s.length ∧
  match p.result with
  | none => PEGEval G.toPEG (.nt p.nt) (s.drop p.pos) none
  | some h =>
      p.pos ≤ h ∧ h ≤ s.length ∧ PEGEval G.toPEG (.nt p.nt) (s.drop p.pos) (some (s.drop h))

/-- Soundness invariant on a FailCRF match edge `((Y, j), ⟨Lm, i⟩)` for a pure PEG. -/
def MatchEdgeSound (G : PEGLLGrammar T NT) (s : List T) (e : (NT × ℕ) × CRFTarget NT) : Prop :=
  let (Y, j) := e.1
  let ⟨Lm, i⟩ := e.2
  i ≤ j ∧ j ≤ s.length ∧
  ∀ h, j ≤ h → h ≤ s.length → PEGEval G.toPEG (.nt Y) (s.drop j) (some (s.drop h)) →
    (isFailureTarget Lm = true → SlotSound G s Lm i i) ∧
    (isFailureTarget Lm = false → isLookaheadBeforeDot G Lm = true →
      BSRSound G s ⟨Lm, i, j, j⟩ ∧ SlotSound G s Lm i j) ∧
    (isFailureTarget Lm = false → isLookaheadBeforeDot G Lm = false →
      BSRSound G s ⟨Lm, i, j, h⟩ ∧ SlotSound G s Lm i h)

/-- Soundness invariant on a FailCRF fail edge `((Y, j), ⟨Lf, i⟩)` for a pure PEG. -/
def FailEdgeSound (G : PEGLLGrammar T NT) (s : List T) (e : (NT × ℕ) × CRFTarget NT) : Prop :=
  let (Y, j) := e.1
  let ⟨Lf, i⟩ := e.2
  i ≤ j ∧ j ≤ s.length ∧
  (PEGEval G.toPEG (.nt Y) (s.drop j) none →
    (isLookaheadBeforeDot G Lf = true →
      BSRSound G s ⟨Lf, i, j, j⟩ ∧ SlotSound G s Lf i j) ∧
    (isLookaheadBeforeDot G Lf = false → SlotSound G s Lf i i))

/-- Global step-preserved soundness invariant for PEGLL running on a pure PEG. -/
structure PurePEGSoundInv (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT) : Prop where
  seen_sound : ∀ d ∈ st.seen, SlotSound G s d.slot d.cU d.cI
  queue_sound : ∀ d ∈ st.queue, SlotSound G s d.slot d.cU d.cI
  bsr_sound : ∀ e ∈ st.bsr, BSRSound G s e
  pop_sound : ∀ p ∈ st.popped, PopSound G s p
  match_sound : ∀ e ∈ st.matchEdges, MatchEdgeSound G s e
  fail_sound : ∀ e ∈ st.failEdges, FailEdgeSound G s e

private theorem slotSound_firstSlot {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG) {s : List T}
    (X : NT) {j : ℕ} (hj : j ≤ s.length) :
    SlotSound G s (firstSlot G X) j j := by
  cases he : (G.rules X).alts.isEmpty with
  | true =>
    rw [firstSlot_of_alts_empty G X he]
    have hnil : (G.rules X).alts = [] := List.isEmpty_iff.mp he
    refine ⟨rfl, hj, fun a' ha' _ _ ↦ ?_⟩
    rw [hnil] at ha'; simp at ha'
  | false =>
    rw [firstSlot_of_ordered G X he ((G.isPurePEG_iff.mp hPEG) X)]
    have hne : (G.rules X).alts ≠ [] := fun h ↦ by simp [h] at he
    cases halts : (G.rules X).alts with
    | nil => exact absurd halts hne
    | cons seq0 rest =>
      refine ⟨rfl, Nat.le_refl j, hj, fun a' ha' _ _ ↦ (by omega), seq0, ?_, Nat.zero_le _,
        .zero j hj⟩
      rw [halts]; rfl

private theorem slotSound_failurePath {G : PEGLLGrammar T NT} {s : List T} {X : NT} {a cU : ℕ}
    {slotF : Slot NT} (hfp : failurePath G X .std a = some slotF)
    (hcU : cU ≤ s.length) (hfail : EarlierAltsFail G s X (a + 1) cU) :
    SlotSound G s slotF cU cU := by
  by_cases hlt : a + 1 < (G.rules X).alts.length
  · rw [failurePath_of_lt G X .std a hlt, Option.some.injEq] at hfp
    subst hfp
    refine ⟨rfl, Nat.le_refl cU, hcU, hfail, (G.rules X).alts[a + 1]'hlt,
      List.getElem?_eq_getElem hlt, Nat.zero_le _, .zero cU hcU⟩
  · rw [failurePath_std_of_ge G X a hlt, Option.some.injEq] at hfp
    subst hfp
    refine ⟨rfl, hcU, fun a' ha' seq' hseq' ↦ ?_⟩
    exact hfail a' (by omega) seq' hseq'

private theorem failurePath_isFailureTarget {G : PEGLLGrammar T NT} {X : NT} {a : ℕ}
    {slotF : Slot NT} (hfp : failurePath G X .std a = some slotF) :
    isFailureTarget slotF = true := by
  by_cases hlt : a + 1 < (G.rules X).alts.length
  · rw [failurePath_of_lt G X .std a hlt, Option.some.injEq] at hfp; subst hfp; rfl
  · rw [failurePath_std_of_ge G X a hlt, Option.some.injEq] at hfp; subst hfp; rfl

private theorem failurePath_not_lookahead {G : PEGLLGrammar T NT} {X : NT} {a : ℕ}
    {slotF : Slot NT} (hfp : failurePath G X .std a = some slotF) :
    isLookaheadBeforeDot G slotF = false := by
  by_cases hlt : a + 1 < (G.rules X).alts.length
  · rw [failurePath_of_lt G X .std a hlt, Option.some.injEq] at hfp; subst hfp; simp
  · rw [failurePath_std_of_ge G X a hlt, Option.some.injEq] at hfp; subst hfp; simp

section SoundPreservation

variable [DecidableEq NT]

private theorem addDesc_soundInv {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    (hinv : PurePEGSoundInv G s st) {d : Descriptor NT} (hd : SlotSound G s d.slot d.cU d.cI) :
    PurePEGSoundInv G s (addDesc st d) := by
  by_cases h : d ∈ st.seen
  · rw [addDesc_of_mem h]; exact hinv
  · rw [addDesc_of_not_mem h]
    exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hd) (hinv.seen_sound x),
      fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hd) (hinv.queue_sound x),
      hinv.bsr_sound, hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩

private theorem addMatch_soundInv {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    (hinv : PurePEGSoundInv G s st) {L : Slot NT} {i j h : ℕ}
    (h1 : isFailureTarget L = true → SlotSound G s L i i)
    (h2 : isFailureTarget L = false → isLookaheadBeforeDot G L = true →
      BSRSound G s ⟨L, i, j, j⟩ ∧ SlotSound G s L i j)
    (h3 : isFailureTarget L = false → isLookaheadBeforeDot G L = false →
      BSRSound G s ⟨L, i, j, h⟩ ∧ SlotSound G s L i h) :
    PurePEGSoundInv G s (addMatch G st L i j h) := by
  cases hft : isFailureTarget L with
  | true =>
    rw [addMatch_of_failureTarget G st hft]
    exact addDesc_soundInv hinv (h1 hft)
  | false =>
    cases hlk : isLookaheadBeforeDot G L with
    | true =>
      rw [addMatch_of_lookahead G st hft hlk]
      rcases h2 hft hlk with ⟨hb, hs⟩
      have hinv' : PurePEGSoundInv G s { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } :=
        ⟨hinv.seen_sound, hinv.queue_sound,
         fun e he ↦ (mem_addUnique.mp he).elim (fun hEq ↦ by subst hEq; exact hb)
           (hinv.bsr_sound e),
         hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
      exact addDesc_soundInv hinv' hs
    | false =>
      rw [addMatch_of_normal G st hft hlk]
      rcases h3 hft hlk with ⟨hb, hs⟩
      have hinv' : PurePEGSoundInv G s { st with bsr := addUnique ⟨L, i, j, h⟩ st.bsr } :=
        ⟨hinv.seen_sound, hinv.queue_sound,
         fun e he ↦ (mem_addUnique.mp he).elim (fun hEq ↦ by subst hEq; exact hb)
           (hinv.bsr_sound e),
         hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
      exact addDesc_soundInv hinv' hs

private theorem addFail_soundInv {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    (hinv : PurePEGSoundInv G s st) {L : Slot NT} {i j : ℕ}
    (h1 : isLookaheadBeforeDot G L = true → BSRSound G s ⟨L, i, j, j⟩ ∧ SlotSound G s L i j)
    (h2 : isLookaheadBeforeDot G L = false → SlotSound G s L i i) :
    PurePEGSoundInv G s (addFail G st L i j) := by
  cases hlk : isLookaheadBeforeDot G L with
  | true =>
    rw [addFail_of_lookahead G st hlk]
    rcases h1 hlk with ⟨hb, hs⟩
    have hinv' : PurePEGSoundInv G s { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } :=
      ⟨hinv.seen_sound, hinv.queue_sound,
       fun e he ↦ (mem_addUnique.mp he).elim (fun hEq ↦ by subst hEq; exact hb) (hinv.bsr_sound e),
       hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
    exact addDesc_soundInv hinv' hs
  | false =>
    rw [addFail_of_not_lookahead G st hlk]
    exact addDesc_soundInv hinv (h2 hlk)

omit [DecidableEq NT] in
private theorem foldl_soundInv {α : Type*} {G : PEGLLGrammar T NT} {s : List T}
    (f : PEGLLState NT → α → PEGLLState NT) (l : List α)
    (hf : ∀ acc a, a ∈ l → PurePEGSoundInv G s acc → PurePEGSoundInv G s (f acc a))
    {st : PEGLLState NT} (hinv : PurePEGSoundInv G s st) :
    PurePEGSoundInv G s (l.foldl f st) := by
  induction l generalizing st with
  | nil => exact hinv
  | cons a as ih =>
    exact ih (fun acc x hx ↦ hf acc x (List.mem_cons_of_mem a hx))
      (hf st a List.mem_cons_self hinv)

private theorem callEnsureNode_soundInv {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG)
    {s : List T} {st : PEGLLState NT} (hinv : PurePEGSoundInv G s st)
    {X : NT} {j : ℕ} (hj : j ≤ s.length) :
    PurePEGSoundInv G s (callEnsureNode G st X j) := by
  by_cases hv : (X, j) ∈ st.crfNodes
  · rw [callEnsureNode_of_mem G hv]; exact hinv
  · rw [callEnsureNode_of_not_mem G hv, addNt_eq_addDesc]
    have hinv' : PurePEGSoundInv G s { st with crfNodes := (X, j) :: st.crfNodes } :=
      ⟨hinv.seen_sound, hinv.queue_sound, hinv.bsr_sound, hinv.pop_sound,
       hinv.match_sound, hinv.fail_sound⟩
    exact addDesc_soundInv hinv' (slotSound_firstSlot hPEG X hj)

private theorem callAddMatchEdge_soundInv {G : PEGLLGrammar T NT} {s : List T}
    {st : PEGLLState NT} (hinv : PurePEGSoundInv G s st)
    {Lm : Slot NT} {X : NT} {i j : ℕ}
    (hme : MatchEdgeSound G s ((X, j), ⟨Lm, i⟩)) :
    PurePEGSoundInv G s (callAddMatchEdge G st Lm X i j) := by
  by_cases he : ((X, j), ⟨Lm, i⟩) ∈ st.matchEdges
  · rw [callAddMatchEdge_of_mem G he]; exact hinv
  · rw [callAddMatchEdge_of_not_mem G he]
    have hinv1 : PurePEGSoundInv G s
        { st with matchEdges := ((X, j), ⟨Lm, i⟩) :: st.matchEdges } :=
      ⟨hinv.seen_sound, hinv.queue_sound, hinv.bsr_sound, hinv.pop_sound,
       fun e he' ↦ (List.mem_cons.mp he').elim (fun hEq ↦ hEq ▸ hme) (hinv.match_sound e),
       hinv.fail_sound⟩
    refine foldl_soundInv _ st.popped (fun acc p hp hacc ↦ ?_) hinv1
    by_cases hcond : p.nt = X ∧ p.pos = j
    · rw [ite_eq_left hcond]
      have hps := hinv.pop_sound p hp
      cases hres : p.result with
      | none => exact hacc
      | some h =>
        unfold PopSound at hps
        rw [hcond.1, hcond.2, hres] at hps
        rcases hme.2.2 h hps.2.1 hps.2.2.1 hps.2.2.2 with ⟨h1, h2, h3⟩
        exact addMatch_soundInv hacc h1 h2 h3
    · simp only [hcond, ↓reduceIte]; exact hacc

private theorem callAddFailEdge_soundInv {G : PEGLLGrammar T NT} {s : List T}
    {st : PEGLLState NT} (hinv : PurePEGSoundInv G s st)
    {Lf : Slot NT} {X : NT} {i j : ℕ}
    (hfe : FailEdgeSound G s ((X, j), ⟨Lf, i⟩)) :
    PurePEGSoundInv G s (callAddFailEdge G st Lf X i j) := by
  by_cases he : ((X, j), ⟨Lf, i⟩) ∈ st.failEdges
  · rw [callAddFailEdge_of_mem G he]; exact hinv
  · rw [callAddFailEdge_of_not_mem G he]
    have hinv1 : PurePEGSoundInv G s
        { st with failEdges := ((X, j), ⟨Lf, i⟩) :: st.failEdges } :=
      ⟨hinv.seen_sound, hinv.queue_sound, hinv.bsr_sound, hinv.pop_sound, hinv.match_sound,
       fun e he' ↦ (List.mem_cons.mp he').elim (fun hEq ↦ hEq ▸ hfe) (hinv.fail_sound e)⟩
    refine foldl_soundInv _ st.popped (fun acc p hp hacc ↦ ?_) hinv1
    by_cases hcond : p.nt = X ∧ p.pos = j ∧ p.result = none
    · rw [ite_eq_left hcond]
      have hps := hinv.pop_sound p hp
      unfold PopSound at hps
      rw [hcond.1, hcond.2.1, hcond.2.2] at hps
      rcases hfe.2.2 hps.2 with ⟨h1, h2⟩
      exact addFail_soundInv hacc h1 h2
    · simp only [hcond, ↓reduceIte]; exact hacc

private theorem call_soundInv {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG) {s : List T}
    {st : PEGLLState NT} (hinv : PurePEGSoundInv G s st)
    {mTarget fTarget : Option (Slot NT)} {X : NT} {i j : ℕ} (hj : j ≤ s.length)
    (hmT : ∀ Lm, mTarget = some Lm → MatchEdgeSound G s ((X, j), ⟨Lm, i⟩))
    (hfT : ∀ Lf, fTarget = some Lf → FailEdgeSound G s ((X, j), ⟨Lf, i⟩)) :
    PurePEGSoundInv G s (call G st mTarget fTarget X i j) := by
  have h1 := callEnsureNode_soundInv (X := X) hPEG hinv hj
  cases mTarget with
  | none =>
    cases fTarget with
    | none => rw [call_none_none]; exact h1
    | some Lf => rw [call_none_some]; exact callAddFailEdge_soundInv h1 (hfT Lf rfl)
  | some Lm =>
    have h2 := callAddMatchEdge_soundInv h1 (hmT Lm rfl)
    cases fTarget with
    | none => rw [call_some_none]; exact h2
    | some Lf => rw [call_some_some]; exact callAddFailEdge_soundInv h2 (hfT Lf rfl)

private theorem rtn_soundInv {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    (hinv : PurePEGSoundInv G s st) {X : NT} {j : ℕ} {res : Option ℕ}
    (hp : PopSound G s ⟨X, j, res⟩) :
    PurePEGSoundInv G s (rtn G st X j res) := by
  by_cases hmem : ⟨X, j, res⟩ ∈ st.popped
  · rw [rtn_of_mem G hmem]; exact hinv
  · have hinv1 : PurePEGSoundInv G s { st with popped := ⟨X, j, res⟩ :: st.popped } :=
      ⟨hinv.seen_sound, hinv.queue_sound, hinv.bsr_sound,
       fun p hp' ↦ (List.mem_cons.mp hp').elim (fun hEq ↦ hEq ▸ hp) (hinv.pop_sound p),
       hinv.match_sound, hinv.fail_sound⟩
    cases res with
    | some h =>
      rw [rtn_of_not_mem_some G hmem]
      unfold PopSound at hp
      rcases hp with ⟨_, hjh, hhs, hev⟩
      refine foldl_soundInv _ st.matchEdges (fun acc e he hacc ↦ ?_) hinv1
      by_cases hme : e.1 = (X, j)
      · simp only [hme, ↓reduceIte]
        have hes := hinv.match_sound e he
        unfold MatchEdgeSound at hes
        rw [hme] at hes
        rcases hes.2.2 h hjh hhs hev with ⟨h1, h2, h3⟩
        exact addMatch_soundInv hacc h1 h2 h3
      · simp only [hme, ↓reduceIte]; exact hacc
    | none =>
      rw [rtn_of_not_mem_none G hmem]
      unfold PopSound at hp
      rcases hp with ⟨_, hev⟩
      refine foldl_soundInv _ st.failEdges (fun acc e he hacc ↦ ?_) hinv1
      by_cases hfe : e.1 = (X, j)
      · simp only [hfe, ↓reduceIte]
        have hes := hinv.fail_sound e he
        unfold FailEdgeSound at hes
        rw [hfe] at hes
        rcases hes.2.2 hev with ⟨h1, h2⟩
        exact addFail_soundInv hacc h1 h2
      · simp only [hfe, ↓reduceIte]; exact hacc

private theorem processDesc_soundInv [DecidableEq T] {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG)
    {s : List T} {st : PEGLLState NT} (hinv : PurePEGSoundInv G s st)
    {d : Descriptor NT} (hd : SlotSound G s d.slot d.cU d.cI) :
    PurePEGSoundInv G s (processDesc G s st d) := by
  rcases d with ⟨slot, cU, cI⟩
  cases slot with
  | failSlot X =>
    rw [processDesc_failSlot]
    rcases hd with ⟨_, hcU, hall⟩
    exact rtn_soundInv hinv ⟨hcU, nt_eval_none_of_all_fail hall⟩
  | emptyDone X m a =>
    rw [processDesc_emptyDone]; exact hinv
  | alt X mode a dot =>
    rcases hd with ⟨rfl, hcUI, hcIs, hearlier, seq, hseq, hdot_le, hpre⟩
    dsimp only at hcUI hcIs hearlier hpre
    cases hat : seq[dot]? with
    | none =>
      rw [processDesc_alt_end G s st hseq hat]
      dsimp only
      have hlen_le : seq.length ≤ dot := by
        by_contra hlt
        simp [List.getElem?_eq_getElem (Nat.not_le.mp hlt)] at hat
      have hmatch := seqToPExpr_eval_of_prefixMatch_end hpre hlen_le
      have hnt := nt_eval_some_of_alt hearlier hseq hmatch
      have hinv1 : PurePEGSoundInv G s { st with bsr :=
          (if seq.isEmpty then
            addUnique ⟨.emptyDone X .std a, cU, cI, cI⟩ st.bsr
          else st.bsr) } := by
        cases hem : seq.isEmpty with
        | true =>
          simp only [↓reduceIte]
          have hseq_nil : seq = [] := List.isEmpty_iff.mp hem
          have hd0 : dot = 0 := by
            rw [hseq_nil] at hdot_le
            simp only [List.length_nil] at hdot_le
            omega
          subst hd0
          have hcEq : cU = cI := by cases hpre; rfl
          have hbs : BSRSound G s ⟨.emptyDone X .std a, cU, cI, cI⟩ :=
            ⟨rfl, hcEq, rfl, hcIs, hearlier, hseq_nil ▸ hseq⟩
          exact ⟨hinv.seen_sound, hinv.queue_sound,
            fun e he ↦ (mem_addUnique.mp he).elim (fun hEq ↦ by subst hEq; exact hbs)
              (hinv.bsr_sound e),
            hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv
      have hinv2 := rtn_soundInv (X := X) (j := cU) (res := some cI) hinv1
        ⟨hcUI.trans hcIs, hcUI, hcIs, hnt⟩
      simp only [passNext_std]
      exact hinv2
    | some atom =>
      have hdot1_le : dot + 1 ≤ seq.length := by
        by_contra hgt
        rw [List.getElem?_eq_none (by omega)] at hat; cases hat
      have hEarlierNext : ∀ (hfailAtom : PEGEval G.toPEG atom.toPExpr (s.drop cI) none),
          EarlierAltsFail G s X (a + 1) cU := by
        intro hfailAtom a' ha' seq' hseq'
        by_cases hlt : a' < a
        · exact hearlier a' hlt seq' hseq'
        · have haEq : a' = a := by omega
          subst haEq
          rw [hseq] at hseq'; cases hseq'
          exact seqToPExpr_fail_of_prefixMatch hpre hat hfailAtom
      cases atom with
      | term c =>
        by_cases hm : s[cI]? = some c
        · rw [processDesc_alt_term_match G s st hseq hat hm]
          have hpre' : PrefixMatch G s seq (dot + 1) cU (cI + 1) := .stepTerm hpre hat hm
          have hbd' := hpre'.bounds
          have hbs : BSRSound G s ⟨.alt X .std a (dot + 1), cU, cI, cI + 1⟩ :=
            ⟨rfl, (BSRElem.validBounds_iff _).mpr ⟨hcUI, Nat.le_succ cI⟩, hbd'.2, hearlier,
             seq, hseq, Nat.succ_pos dot, hdot1_le, hpre'⟩
          have hsl : SlotSound G s (.alt X .std a (dot + 1)) cU (cI + 1) :=
            ⟨rfl, hbd'.1, hbd'.2, hearlier, seq, hseq, hdot1_le, hpre'⟩
          have hinv' : PurePEGSoundInv G s
              { st with bsr := addUnique ⟨.alt X .std a (dot + 1), cU, cI, cI + 1⟩ st.bsr } :=
            ⟨hinv.seen_sound, hinv.queue_sound,
             fun e he ↦ (mem_addUnique.mp he).elim (fun hEq ↦ by subst hEq; exact hbs)
               (hinv.bsr_sound e),
             hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
          exact addDesc_soundInv hinv' hsl
        · cases hfp : failurePath G X .std a with
          | none =>
            rw [processDesc_alt_term_fail_none G s st hseq hat hm hfp]; exact hinv
          | some slotF =>
            rw [processDesc_alt_term_fail_some G s st hseq hat hm hfp]
            have hnotpre : ¬ [c] <+: s.drop cI := fun hp ↦ hm (singleton_prefix_drop_iff.mp hp)
            have hfailA : PEGEval G.toPEG (Atom.term c).toPExpr (s.drop cI) none := by
              rw [Atom.toPExpr_term]; exact .lit_fail [c] (s.drop cI) hnotpre
            exact addDesc_soundInv hinv
              (slotSound_failurePath hfp (hcUI.trans hcIs) (hEarlierNext hfailA))
      | nt Y =>
        rw [processDesc_alt_nt G s st hseq hat]
        refine call_soundInv hPEG hinv hcIs ?_ ?_
        · intro Lm hLm; cases hLm
          refine ⟨hcUI, hcIs, fun h hcIh hhs hev ↦ ⟨fun hft ↦ (by cases hft), ?_, ?_⟩⟩
          · intro _ hlk
            rw [isLookaheadBeforeDot_alt_succ_nt G hseq hat] at hlk; cases hlk
          · intro _ _
            have hpre' : PrefixMatch G s seq (dot + 1) cU h :=
              .stepNt hpre hat hcIh hhs hev
            exact ⟨⟨rfl, (BSRElem.validBounds_iff _).mpr ⟨hcUI, hcIh⟩, hhs, hearlier,
              seq, hseq, Nat.succ_pos dot, hdot1_le, hpre'⟩,
              ⟨rfl, hcUI.trans hcIh, hhs, hearlier, seq, hseq, hdot1_le, hpre'⟩⟩
        · intro Lf hLf
          refine ⟨hcUI, hcIs, fun hev ↦ ⟨fun hlk ↦ ?_, fun _ ↦ ?_⟩⟩
          · rw [failurePath_not_lookahead hLf] at hlk; cases hlk
          · exact slotSound_failurePath hLf (hcUI.trans hcIs)
              (hEarlierNext (by rw [Atom.toPExpr_nt]; exact hev))
      | andNt Y =>
        rw [processDesc_alt_andNt G s st hseq hat]
        refine call_soundInv hPEG hinv hcIs ?_ ?_
        · intro Lm hLm; cases hLm
          refine ⟨hcUI, hcIs, fun h _ _ hev ↦ ⟨fun hft ↦ (by cases hft), ?_, ?_⟩⟩
          · intro _ _
            have hpre' : PrefixMatch G s seq (dot + 1) cU cI := .stepAnd hpre hat hev
            exact ⟨⟨rfl, (BSRElem.validBounds_iff _).mpr ⟨hcUI, Nat.le_refl cI⟩, hcIs, hearlier,
              seq, hseq, Nat.succ_pos dot, hdot1_le, hpre'⟩,
              ⟨rfl, hcUI, hcIs, hearlier, seq, hseq, hdot1_le, hpre'⟩⟩
          · intro _ hnlk
            rw [isLookaheadBeforeDot_alt_succ_andNt G hseq hat] at hnlk; cases hnlk
        · intro Lf hLf
          refine ⟨hcUI, hcIs, fun hev ↦ ⟨fun hlk ↦ ?_, fun _ ↦ ?_⟩⟩
          · rw [failurePath_not_lookahead hLf] at hlk; cases hlk
          · exact slotSound_failurePath hLf (hcUI.trans hcIs)
              (hEarlierNext (by rw [Atom.toPExpr_andNt]; exact .andPred_fail hev))
      | notNt Y =>
        rw [processDesc_alt_notNt G s st hseq hat]
        refine call_soundInv hPEG hinv hcIs ?_ ?_
        · intro Lm hLm
          refine ⟨hcUI, hcIs, fun h _ _ hev ↦ ⟨fun _ ↦ ?_, fun hnft ↦ ?_, fun hnft ↦ ?_⟩⟩
          · exact slotSound_failurePath hLm (hcUI.trans hcIs)
              (hEarlierNext (by rw [Atom.toPExpr_notNt]; exact .notPred_fail hev))
          · rw [failurePath_isFailureTarget hLm] at hnft; cases hnft
          · rw [failurePath_isFailureTarget hLm] at hnft; cases hnft
        · intro Lf hLf; cases hLf
          refine ⟨hcUI, hcIs, fun hev ↦ ⟨fun _ ↦ ?_, fun hnlk ↦ ?_⟩⟩
          · have hpre' : PrefixMatch G s seq (dot + 1) cU cI := .stepNot hpre hat hev
            exact ⟨⟨rfl, (BSRElem.validBounds_iff _).mpr ⟨hcUI, Nat.le_refl cI⟩, hcIs, hearlier,
              seq, hseq, Nat.succ_pos dot, hdot1_le, hpre'⟩,
              ⟨rfl, hcUI, hcIs, hearlier, seq, hseq, hdot1_le, hpre'⟩⟩
          · rw [isLookaheadBeforeDot_alt_succ_notNt G hseq hat] at hnlk; cases hnlk

private theorem stepDesc_soundInv [DecidableEq T] {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG)
    {s : List T} {st : PEGLLState NT} (hinv : PurePEGSoundInv G s st) :
    PurePEGSoundInv G s (stepDesc G s st) := by
  cases hq : st.queue with
  | nil => rw [stepDesc_of_queue_nil G s hq]; exact hinv
  | cons d rest =>
    rw [stepDesc_of_queue_cons G s hq]
    have hd := hinv.queue_sound d (hq ▸ List.mem_cons_self)
    have hinv' : PurePEGSoundInv G s { st with queue := rest } :=
      ⟨hinv.seen_sound, fun x hx ↦ hinv.queue_sound x (hq ▸ List.mem_cons_of_mem d hx),
       hinv.bsr_sound, hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
    exact processDesc_soundInv hPEG hinv' hd

private theorem initState_soundInv {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG) (s : List T) :
    PurePEGSoundInv G s (initState G) := by
  have hs := slotSound_firstSlot hPEG G.start (Nat.zero_le s.length)
  exact ⟨fun d hd ↦ by rw [initState_seen, List.mem_singleton] at hd; exact hd ▸ hs,
    fun d hd ↦ by rw [initState_queue, List.mem_singleton] at hd; exact hd ▸ hs,
    by simp, by simp, by simp, by simp⟩

private theorem runFuel_soundInv [DecidableEq T] {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG)
    {s : List T} (fuel : ℕ) {st : PEGLLState NT} (hinv : PurePEGSoundInv G s st) :
    PurePEGSoundInv G s (runFuel G s fuel st) := by
  induction fuel generalizing st with
  | zero => rw [runFuel_zero]; exact hinv
  | succ f ih =>
    cases hq : st.queue with
    | nil => rw [runFuel_succ_of_empty G s f hq]; exact hinv
    | cons d rest =>
      rw [runFuel_succ_of_cons G s f hq]
      exact ih (stepDesc_soundInv hPEG hinv)

/-- Soundness of PEGLL for pure PEGs: at the end of `run G nts s`, `PurePEGSoundInv` holds; in
particular, every popped result and every complete BSR element agrees with `PEGEval G.toPEG`. -/
theorem pegll_purePEG_sound [DecidableEq T] {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG)
    (nts : List NT) (s : List T) :
    PurePEGSoundInv G s (run G nts s) :=
  runFuel_soundInv hPEG _ (initState_soundInv hPEG s)

/-- Every complete BSR element recorded by PEGLL on a pure PEG corresponds to a genuine
`PEGEval G.toPEG` match from `e.left` to `e.right`. -/
theorem pegll_purePEG_completeBSR_sound [DecidableEq T] {G : PEGLLGrammar T NT}
    (hPEG : G.IsPurePEG) (nts : List NT) (s : List T) {e : BSRElem NT}
    (he : e ∈ (run G nts s).bsr) (hcomp : e.IsComplete G) :
    e.left ≤ e.right ∧ e.right ≤ s.length ∧
    PEGEval G.toPEG (.nt e.slot.head) (s.drop e.left) (some (s.drop e.right)) := by
  have hbs := (pegll_purePEG_sound hPEG nts s).bsr_sound e he
  rcases e with ⟨slot, i, j, k⟩
  cases slot with
  | failSlot X => simp [BSRElem.isComplete_failSlot] at hcomp
  | emptyDone X mode a =>
    rcases hbs with ⟨_, hij, hjk, hks, hearlier, hseq⟩
    dsimp only at hij hjk hearlier ⊢
    refine ⟨by omega, hks, ?_⟩
    rw [Slot.head_emptyDone, hij, hjk]
    rw [hij, hjk] at hearlier
    exact nt_eval_some_of_alt hearlier hseq (by rw [seqToPExpr_nil]; exact .eps _)
  | alt X mode a d =>
    rcases hbs with ⟨_, hvb, hks, hearlier, seq, hseq, _, _, hpre⟩
    rcases (BSRElem.isComplete_alt_iff G X mode a d i j k).mp hcomp with ⟨seq', hseq', _, rfl⟩
    rw [hseq] at hseq'; cases hseq'
    rcases (BSRElem.validBounds_iff _).mp hvb with ⟨hij, hjk⟩
    exact ⟨hij.trans hjk, hks,
      nt_eval_some_of_alt hearlier hseq (seqToPExpr_eval_of_prefixMatch_end hpre (Nat.le_refl _))⟩

end SoundPreservation

end PurePEGSoundness

/-! ### Pure PEG Completeness and Exact Characterization -/

section PurePEGCompleteness

variable {T : Type u} {NT : Type v}

/-- Helper: if `e` is `altsToPExpr alts`, it cannot be `.lit u`, `.eps`, `.andPred`, `.notPred`,
`.nt`, or `.seq`. -/
private theorem altsToPExpr_ne_lit (alts : List (List (Atom T NT))) (u : List T) :
    altsToPExpr alts ≠ .lit u := by
  cases alts <;> simp

private theorem seqToPExpr_ne_lit (seq : List (Atom T NT)) (u : List T) :
    seqToPExpr seq ≠ .lit u := by
  cases seq <;> simp

/-- Main structural completeness induction on `PEGEval G.toPEG` in any closed state `st` of a pure
PEG `G`. -/
private theorem pegll_purePEG_complete_aux {G : PEGLLGrammar T NT} (hPEG : G.IsPurePEG)
    {s : List T} {st : PEGLLState NT}
    (hcrf : CRFClosed G st)
    (hproc : ∀ d ∈ st.seen, DescProcessed G s st d)
    {e : PExpr T NT} {t : List T} {r : Option (List T)}
    (hev : PEGEval G.toPEG e t r) :
    (∀ X i, e = .nt X → i ≤ s.length → t = s.drop i → ⟨firstSlot G X, i, i⟩ ∈ st.seen →
      match r with
      | none => ⟨X, i, none⟩ ∈ st.popped
      | some v => ∃ h, i ≤ h ∧ h ≤ s.length ∧ v = s.drop h ∧ ⟨X, i, some h⟩ ∈ st.popped ∧
          ∃ b ∈ st.bsr, b.slot.head = X ∧ b.left = i ∧ b.right = h ∧ b.IsComplete G) ∧
    (∀ X a i, e = altsToPExpr ((G.rules X).alts.drop a) →
      a ≤ (G.rules X).alts.length → i ≤ s.length → t = s.drop i →
      (if a < (G.rules X).alts.length then ⟨.alt X .std a 0, i, i⟩ ∈ st.seen
       else ⟨.failSlot X, i, i⟩ ∈ st.seen) →
      match r with
      | none => ⟨X, i, none⟩ ∈ st.popped
      | some v => ∃ h, i ≤ h ∧ h ≤ s.length ∧ v = s.drop h ∧ ⟨X, i, some h⟩ ∈ st.popped ∧
          ∃ b ∈ st.bsr, b.slot.head = X ∧ b.left = i ∧ b.right = h ∧ b.IsComplete G) ∧
    (∀ X a seq d i j, e = seqToPExpr (seq.drop d) →
      (G.rules X).alts[a]? = some seq → d ≤ seq.length → i ≤ j → j ≤ s.length → t = s.drop j →
      ⟨.alt X .std a d, i, j⟩ ∈ st.seen →
      (0 < d → ∃ piv, ⟨.alt X .std a d, i, piv, j⟩ ∈ st.bsr) →
      match r with
      | none => ∀ slotF, failurePath G X .std a = some slotF → ⟨slotF, i, i⟩ ∈ st.seen
      | some v => ∃ h, j ≤ h ∧ h ≤ s.length ∧ v = s.drop h ∧ ⟨X, i, some h⟩ ∈ st.popped ∧
          ∃ b ∈ st.bsr, b.slot.head = X ∧ b.left = i ∧ b.right = h ∧ b.IsComplete G) ∧
    (∀ Y i, e = .andPred (.nt Y) → i ≤ s.length → t = s.drop i → ⟨firstSlot G Y, i, i⟩ ∈ st.seen →
      match r with
      | none => ⟨Y, i, none⟩ ∈ st.popped
      | some v => v = s.drop i ∧ ∃ h, ⟨Y, i, some h⟩ ∈ st.popped) ∧
    (∀ Y i, e = .notPred (.nt Y) → i ≤ s.length → t = s.drop i → ⟨firstSlot G Y, i, i⟩ ∈ st.seen →
      match r with
      | none => ∃ h, ⟨Y, i, some h⟩ ∈ st.popped
      | some v => v = s.drop i ∧ ⟨Y, i, none⟩ ∈ st.popped) := by
  induction hev with
  | lit_match u v =>
    refine ⟨fun _ _ he ↦ (by cases he), fun _ _ _ he ↦ absurd he.symm (altsToPExpr_ne_lit _ _),
      fun _ _ _ _ _ _ he ↦ absurd he.symm (seqToPExpr_ne_lit _ _),
      fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
  | lit_fail u _ _ =>
    refine ⟨fun _ _ he ↦ (by cases he), fun _ _ _ he ↦ absurd he.symm (altsToPExpr_ne_lit _ _),
      fun _ _ _ _ _ _ he ↦ absurd he.symm (seqToPExpr_ne_lit _ _),
      fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
  | eps s' =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_,
      fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
    · intro X a _ he; cases hdrop : (G.rules X).alts.drop a <;> rw [hdrop] at he <;> simp at he
    · intro X a seq d i j he hseq hdle hij hjs ht hseen hbsr
      have hdrop_nil : seq.drop d = [] := by
        cases hdrop : seq.drop d with
        | nil => rfl
        | cons _ _ => rw [hdrop] at he; simp at he
      have hd_eq : d = seq.length := by
        have hge : seq.length ≤ d := List.drop_eq_nil_iff.mp hdrop_nil
        omega
      have hat : seq[d]? = none := List.getElem?_eq_none (by omega)
      rcases (hproc _ hseen).alt_end hseq hat with ⟨hemp, hpop, _⟩
      refine ⟨j, Nat.le_refl j, hjs, ht, hpop, ?_⟩
      cases seq with
      | nil =>
        refine ⟨⟨.emptyDone X .std a, i, j, j⟩, hemp rfl, rfl, rfl, rfl,
          (BSRElem.isComplete_emptyDone_iff G X .std a i j j).mpr hseq⟩
      | cons hd0 tl0 =>
        have hdpos : 0 < d := by rw [hd_eq]; simp
        rcases hbsr hdpos with ⟨piv, hbm⟩
        exact ⟨⟨.alt X .std a d, i, piv, j⟩, hbm, rfl, rfl, rfl,
          (BSRElem.isComplete_alt_iff G X .std a d i piv j).mpr ⟨hd0 :: tl0, hseq, by simp, hd_eq⟩⟩
  | fail s' =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_,
      fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
    · intro X a i he hale _ _ hseen
      have hdrop_nil : (G.rules X).alts.drop a = [] := by
        cases hdrop : (G.rules X).alts.drop a with
        | nil => rfl
        | cons _ _ => rw [hdrop] at he; simp at he
      have ha_ge : (G.rules X).alts.length ≤ a := List.drop_eq_nil_iff.mp hdrop_nil
      have hnotlt : ¬ a < (G.rules X).alts.length := Nat.not_lt.mpr ha_ge
      simp only [hnotlt, ↓reduceIte] at hseen
      exact (hproc _ hseen).failSlot
    · intro _ _ seq d _ _ he; cases hdrop : seq.drop d <;> rw [hdrop] at he <;> simp at he
  | notPred_match _ ih =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_, fun _ _ he ↦ (by cases he), ?_⟩
    · intro X a _ he; cases hdrop : (G.rules X).alts.drop a <;> rw [hdrop] at he <;> simp at he
    · intro _ _ seq d _ _ he; cases hdrop : seq.drop d <;> rw [hdrop] at he <;> simp at he
    · intro Y i he hi ht hseen
      cases he
      exact ⟨ht, ih.1 Y i rfl hi ht hseen⟩
  | notPred_fail _ ih =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_, fun _ _ he ↦ (by cases he), ?_⟩
    · intro X a _ he; cases hdrop : (G.rules X).alts.drop a <;> rw [hdrop] at he <;> simp at he
    · intro _ _ seq d _ _ he; cases hdrop : seq.drop d <;> rw [hdrop] at he <;> simp at he
    · intro Y i he hi ht hseen
      cases he
      rcases ih.1 Y i rfl hi ht hseen with ⟨h, _, _, _, hpop, _⟩
      exact ⟨h, hpop⟩
  | andPred_match _ ih =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_, ?_, fun _ _ he ↦ (by cases he)⟩
    · intro X a _ he; cases hdrop : (G.rules X).alts.drop a <;> rw [hdrop] at he <;> simp at he
    · intro _ _ seq d _ _ he; cases hdrop : seq.drop d <;> rw [hdrop] at he <;> simp at he
    · intro Y i he hi ht hseen
      cases he
      rcases ih.1 Y i rfl hi ht hseen with ⟨h, _, _, _, hpop, _⟩
      exact ⟨ht, h, hpop⟩
  | andPred_fail _ ih =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_, ?_, fun _ _ he ↦ (by cases he)⟩
    · intro X a _ he; cases hdrop : (G.rules X).alts.drop a <;> rw [hdrop] at he <;> simp at he
    · intro _ _ seq d _ _ he; cases hdrop : seq.drop d <;> rw [hdrop] at he <;> simp at he
    · intro Y i he hi ht hseen
      cases he
      exact ih.1 Y i rfl hi ht hseen
  | @nt X s' r' _ ih =>
    refine ⟨?_, ?_, ?_, fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
    · intro X' i he hi ht hseen
      cases he
      have harg : if 0 < (G.rules X).alts.length then ⟨.alt X .std 0 0, i, i⟩ ∈ st.seen
          else ⟨.failSlot X, i, i⟩ ∈ st.seen := by
        cases hem : (G.rules X).alts.isEmpty with
        | true =>
          rw [firstSlot_of_alts_empty G X hem] at hseen
          have hlen0 : (G.rules X).alts.length = 0 := by rw [List.isEmpty_iff.mp hem]; rfl
          simp only [hlen0, Nat.not_lt_zero, ↓reduceIte]
          exact hseen
        | false =>
          rw [firstSlot_of_ordered G X hem ((G.isPurePEG_iff.mp hPEG) X)] at hseen
          have hpos : 0 < (G.rules X).alts.length := by
            cases halts : (G.rules X).alts with
            | nil => rw [halts] at hem; simp at hem
            | cons _ _ => simp
          simp only [hpos, ↓reduceIte]
          exact hseen
      cases r' with
      | none =>
        exact ih.2.1 X 0 i (by rw [PEGLLGrammar.toPEG_rule, List.drop_zero])
          (Nat.zero_le _) hi ht harg
      | some v =>
        exact ih.2.1 X 0 i (by rw [PEGLLGrammar.toPEG_rule, List.drop_zero])
          (Nat.zero_le _) hi ht harg
    · intro X' a _ he; cases hdrop : (G.rules X').alts.drop a <;> rw [hdrop] at he <;> simp at he
    · intro _ _ seq d _ _ he; cases hdrop : seq.drop d <;> rw [hdrop] at he <;> simp at he
  | @seq_match α β s' t' r' h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_,
      fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
    · intro X a _ he; cases hdrop : (G.rules X).alts.drop a <;> rw [hdrop] at he <;> simp at he
    · intro X a seq d i j he hseq hdle hij hjs ht hseen _
      cases hdrop : seq.drop d with
      | nil => rw [hdrop] at he; simp at he
      | cons atom rest =>
        rw [hdrop, seqToPExpr_cons] at he
        cases he
        have hdlt : d < seq.length := by
          by_contra hge
          rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)] at hdrop; cases hdrop
        have hat : seq[d]? = some atom := by
          have h1 := List.drop_eq_getElem_cons hdlt
          rw [h1] at hdrop
          cases hdrop
          exact List.getElem?_eq_getElem hdlt
        have hrest : rest = seq.drop (d + 1) := by
          have h1 := List.drop_eq_getElem_cons hdlt
          rw [h1] at hdrop
          cases hdrop; rfl
        cases atom with
        | term c =>
          rw [Atom.toPExpr_term] at h₁
          cases h₁ with
          | lit_match =>
            have hget : s[j]? = some c := singleton_prefix_drop_iff.mp ⟨t', ht⟩
            have hj1s : j + 1 ≤ s.length := by
              by_contra hgt
              rw [List.getElem?_eq_none (by omega : s.length ≤ j)] at hget
              cases hget
            have ht' : t' = s.drop (j + 1) := by
              have hdropj := drop_eq_cons_of_getElem? hget
              rw [hdropj] at ht
              simp only [List.singleton_append, List.cons.injEq] at ht
              exact ht.2
            rcases (hproc _ hseen).alt_term hseq hat with ⟨hm, _⟩
            rcases hm hget with ⟨hbsr', hseen'⟩
            have hres := ih₂.2.2.1 X a seq (d + 1) i (j + 1) (by rw [hrest]) hseq hdlt
              (hij.trans (Nat.le_succ j)) hj1s ht' hseen' (fun _ ↦ ⟨j, hbsr'⟩)
            cases r' with
            | none => exact hres
            | some v =>
              rcases hres with ⟨h, hj1h, hhs, hv, hpop, hb⟩
              exact ⟨h, (Nat.le_succ j).trans hj1h, hhs, hv, hpop, hb⟩
        | nt Y =>
          rcases (hproc _ hseen).alt_nt hseq hat with ⟨hnode, hme, _⟩
          have hYseen := hcrf.crf_demanded (Y, j) hnode
          rcases ih₁.1 Y j (Atom.toPExpr_nt Y) hjs ht hYseen with
            ⟨h, hjh, hhs, ht', hpop, _⟩
          have heff := hcrf.match_closed _ hme _ hpop rfl rfl h rfl
          have hlk := isLookaheadBeforeDot_alt_succ_nt (m := .std) G hseq hat
          rcases heff.of_regular rfl hlk with ⟨hbsr', hseen'⟩
          have hres := ih₂.2.2.1 X a seq (d + 1) i h (by rw [hrest]) hseq hdlt
            (hij.trans hjh) hhs ht' hseen' (fun _ ↦ ⟨j, hbsr'⟩)
          cases r' with
          | none => exact hres
          | some v =>
            rcases hres with ⟨h', hh', hhs', hv, hpop', hb⟩
            exact ⟨h', hjh.trans hh', hhs', hv, hpop', hb⟩
        | andNt Y =>
          rcases (hproc _ hseen).alt_andNt hseq hat with ⟨hnode, hme, _⟩
          have hYseen := hcrf.crf_demanded (Y, j) hnode
          rcases ih₁.2.2.2.1 Y j (Atom.toPExpr_andNt Y) hjs ht hYseen with ⟨ht', h, hpop⟩
          have heff := hcrf.match_closed _ hme _ hpop rfl rfl h rfl
          have hlk := isLookaheadBeforeDot_alt_succ_andNt (m := .std) G hseq hat
          rcases heff.of_lookahead rfl hlk with ⟨hbsr', hseen'⟩
          exact ih₂.2.2.1 X a seq (d + 1) i j (by rw [hrest]) hseq hdlt
            hij hjs ht' hseen' (fun _ ↦ ⟨j, hbsr'⟩)
        | notNt Y =>
          rcases (hproc _ hseen).alt_notNt hseq hat with ⟨hnode, _, hfe⟩
          have hYseen := hcrf.crf_demanded (Y, j) hnode
          rcases ih₁.2.2.2.2 Y j (Atom.toPExpr_notNt Y) hjs ht hYseen with ⟨ht', hpop⟩
          have heff := hcrf.fail_closed _ hfe _ hpop rfl rfl rfl
          have hlk := isLookaheadBeforeDot_alt_succ_notNt (m := .std) G hseq hat
          rcases heff.of_lookahead hlk with ⟨hbsr', hseen'⟩
          exact ih₂.2.2.1 X a seq (d + 1) i j (by rw [hrest]) hseq hdlt
            hij hjs ht' hseen' (fun _ ↦ ⟨j, hbsr'⟩)
  | @seq_fail α β s' h₁ ih₁ =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_,
      fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
    · intro X a _ he; cases hdrop : (G.rules X).alts.drop a <;> rw [hdrop] at he <;> simp at he
    · intro X a seq d i j he hseq _ _ hjs ht hseen _ slotF hfp
      cases hdrop : seq.drop d with
      | nil => rw [hdrop] at he; simp at he
      | cons atom rest =>
        rw [hdrop, seqToPExpr_cons] at he
        cases he
        have hdlt : d < seq.length := by
          by_contra hge
          rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)] at hdrop; cases hdrop
        have hat : seq[d]? = some atom := by
          have h1 := List.drop_eq_getElem_cons hdlt
          rw [h1] at hdrop
          cases hdrop
          exact List.getElem?_eq_getElem hdlt
        cases atom with
        | term c =>
          rw [Atom.toPExpr_term] at h₁
          cases h₁ with
          | lit_fail _ _ hnot =>
            have hne : s[j]? ≠ some c := fun hget ↦
              hnot (ht ▸ singleton_prefix_drop_iff.mpr hget)
            exact (hproc _ hseen).alt_term hseq hat |>.2 hne slotF hfp
        | nt Y =>
          rcases (hproc _ hseen).alt_nt hseq hat with ⟨hnode, _, hfe⟩
          have hpop := ih₁.1 Y j (Atom.toPExpr_nt Y) hjs ht (hcrf.crf_demanded (Y, j) hnode)
          have heff := hcrf.fail_closed _ (hfe slotF hfp) _ hpop rfl rfl rfl
          exact heff.of_nonLookahead (failurePath_not_lookahead hfp)
        | andNt Y =>
          rcases (hproc _ hseen).alt_andNt hseq hat with ⟨hnode, _, hfe⟩
          have hpop := ih₁.2.2.2.1 Y j (Atom.toPExpr_andNt Y) hjs ht
            (hcrf.crf_demanded (Y, j) hnode)
          have heff := hcrf.fail_closed _ (hfe slotF hfp) _ hpop rfl rfl rfl
          exact heff.of_nonLookahead (failurePath_not_lookahead hfp)
        | notNt Y =>
          rcases (hproc _ hseen).alt_notNt hseq hat with ⟨hnode, hme, _⟩
          rcases ih₁.2.2.2.2 Y j (Atom.toPExpr_notNt Y) hjs ht
            (hcrf.crf_demanded (Y, j) hnode) with ⟨h, hpop⟩
          have heff := hcrf.match_closed _ (hme slotF hfp) _ hpop rfl rfl h rfl
          exact heff.of_failureTarget (failurePath_isFailureTarget hfp)
  | @ordChoice_left α β s' v h₁ ih₁ =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_,
      fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
    · intro X a i he _ hi ht hseen
      cases hdrop : (G.rules X).alts.drop a with
      | nil => rw [hdrop] at he; simp at he
      | cons seq rest =>
        rw [hdrop, altsToPExpr_cons] at he
        cases he
        have halt : a < (G.rules X).alts.length := by
          by_contra hge
          rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)] at hdrop; cases hdrop
        have hseq : (G.rules X).alts[a]? = some seq := by
          have h1 := List.drop_eq_getElem_cons halt
          rw [h1] at hdrop; cases hdrop
          exact List.getElem?_eq_getElem halt
        simp only [halt, ↓reduceIte] at hseen
        exact ih₁.2.2.1 X a seq 0 i i (by simp) hseq (Nat.zero_le _) (Nat.le_refl i) hi ht hseen
          (fun h0 ↦ absurd h0 (Nat.lt_irrefl 0))
    · intro _ _ seq d _ _ he; cases hdrop : seq.drop d <;> rw [hdrop] at he <;> simp at he
  | @ordChoice_right α β s' r' h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun _ _ he ↦ (by cases he), ?_, ?_,
      fun _ _ he ↦ (by cases he), fun _ _ he ↦ (by cases he)⟩
    · intro X a i he _ hi ht hseen
      cases hdrop : (G.rules X).alts.drop a with
      | nil => rw [hdrop] at he; simp at he
      | cons seq rest =>
        rw [hdrop, altsToPExpr_cons] at he
        cases he
        have halt : a < (G.rules X).alts.length := by
          by_contra hge
          rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)] at hdrop; cases hdrop
        have hseq : (G.rules X).alts[a]? = some seq := by
          have h1 := List.drop_eq_getElem_cons halt
          rw [h1] at hdrop; cases hdrop
          exact List.getElem?_eq_getElem halt
        have hrest : rest = (G.rules X).alts.drop (a + 1) := by
          have h1 := List.drop_eq_getElem_cons halt
          rw [h1] at hdrop; cases hdrop; rfl
        simp only [halt, ↓reduceIte] at hseen
        have hfail := ih₁.2.2.1 X a seq 0 i i (by simp) hseq (Nat.zero_le _) (Nat.le_refl i) hi ht
          hseen (fun h0 ↦ absurd h0 (Nat.lt_irrefl 0))
        have harg : if a + 1 < (G.rules X).alts.length then
            ⟨.alt X .std (a + 1) 0, i, i⟩ ∈ st.seen
          else ⟨.failSlot X, i, i⟩ ∈ st.seen := by
          by_cases hlt1 : a + 1 < (G.rules X).alts.length
          · simp only [hlt1, ↓reduceIte]
            exact hfail (.alt X .std (a + 1) 0) (failurePath_of_lt G X .std a hlt1)
          · simp only [hlt1, ↓reduceIte]
            exact hfail (.failSlot X) (failurePath_std_of_ge G X a hlt1)
        cases r' with
        | none => exact ih₂.2.1 X (a + 1) i (by rw [hrest]) halt hi ht harg
        | some v => exact ih₂.2.1 X (a + 1) i (by rw [hrest]) halt hi ht harg
    · intro _ _ seq d _ _ he; cases hdrop : seq.drop d <;> rw [hdrop] at he <;> simp at he

/-- Completeness of PEGLL for pure PEGs: if `PEGEval G.toPEG (.nt G.start) s r`, then
`run G nts s` records the matching `PopEntry` and (when `r = some v`) a complete start-rule BSR
element from `0` to `k` with `v = s.drop k`. -/
theorem pegll_purePEG_complete [DecidableEq T] [DecidableEq NT] {G : PEGLLGrammar T NT}
    (hPEG : G.IsPurePEG) {nts : List NT} (hnts : ∀ X : NT, X ∈ nts) {s : List T}
    {r : Option (List T)} (hev : PEGEval G.toPEG (.nt G.start) s r) :
    match r with
    | none => ⟨G.start, 0, none⟩ ∈ (run G nts s).popped
    | some v => ∃ k, k ≤ s.length ∧ v = s.drop k ∧ ⟨G.start, 0, some k⟩ ∈ (run G nts s).popped ∧
        ∃ b ∈ (run G nts s).bsr,
          b.slot.head = G.start ∧ b.left = 0 ∧ b.right = k ∧ b.IsComplete G := by
  rcases pegll_run_closed (G := G) hnts s with ⟨hstart, hcrf, hproc⟩
  have h := (pegll_purePEG_complete_aux hPEG hcrf hproc hev).1 G.start 0 rfl
    (Nat.zero_le s.length) (List.drop_zero.symm) hstart
  cases r with
  | none => exact h
  | some v =>
    rcases h with ⟨k, _, hks, hv, hpop, hb⟩
    exact ⟨k, hks, hv, hpop, hb⟩

/-- Headline exactness theorem for pure PEGs (Abstract `main.tex:50`, Section 2 & Figures 2-8):
whenever the core PEG semantics of a pure PEG `G` produces outcome `r` on input `s`, PEGLL's
extracted result `extractResult G (run G nts s)` matches `r` exactly:
- `extractResult G (run G nts s) = some k ↔ k ≤ s.length ∧ r = some (s.drop k)`
- `extractResult G (run G nts s) = none ↔ r = none`. -/
theorem pegll_purePEG_exact [DecidableEq T] [DecidableEq NT] {G : PEGLLGrammar T NT}
    (hPEG : G.IsPurePEG) {nts : List NT} (hnts : ∀ X : NT, X ∈ nts) {s : List T}
    {r : Option (List T)} (hev : PEGEval G.toPEG (.nt G.start) s r) :
    (∀ k, extractResult G (run G nts s) = some k ↔ k ≤ s.length ∧ r = some (s.drop k)) ∧
    (extractResult G (run G nts s) = none ↔ r = none) := by
  have hcomp := pegll_purePEG_complete hPEG hnts hev
  have hdrop_inj : ∀ {k₁ k₂ : ℕ}, k₁ ≤ s.length → k₂ ≤ s.length →
      s.drop k₁ = s.drop k₂ → k₁ = k₂ := by
    intro k₁ k₂ h1 h2 heq
    have := congrArg List.length heq
    simp only [List.length_drop] at this
    omega
  constructor
  · intro k
    constructor
    · intro hex
      rcases (extractResult_eq_some_iff G (run G nts s) k).mp hex with
        ⟨⟨e, he, hhead, hleft, hce, hright⟩, _⟩
      rcases pegll_purePEG_completeBSR_sound hPEG nts s he hce with ⟨_, hks, hev'⟩
      rw [hhead, hleft, hright, List.drop_zero] at hev'
      exact ⟨hright ▸ hks, hev.deterministic hev'⟩
    · rintro ⟨hks, rfl⟩
      rcases hcomp with ⟨k', hk's, hdrop, _, b, hb, hhead, hleft, hright, hcb⟩
      have hkk' : k = k' := hdrop_inj hks hk's hdrop
      subst hkk'
      refine (extractResult_eq_some_iff G (run G nts s) k).mpr
        ⟨⟨b, hb, hhead, hleft, hcb, hright⟩, ?_⟩
      intro e he hhead' hleft' hce'
      rcases pegll_purePEG_completeBSR_sound hPEG nts s he hce' with ⟨_, hes, hev'⟩
      rw [hhead', hleft', List.drop_zero] at hev'
      have hEq := Option.some.inj (hev.deterministic hev')
      exact Nat.le_of_eq (hdrop_inj hes hks hEq.symm)
  · constructor
    · intro hnone
      cases r with
      | none => rfl
      | some v =>
        rcases hcomp with ⟨k, _, _, _, b, hb, hhead, hleft, _, hcb⟩
        exact absurd ⟨hhead, hleft, hcb⟩ ((extractResult_eq_none_iff G (run G nts s)).mp hnone b hb)
    · rintro rfl
      refine (extractResult_eq_none_iff G (run G nts s)).mpr ?_
      intro e he ⟨hhead, hleft, hce⟩
      rcases pegll_purePEG_completeBSR_sound hPEG nts s he hce with ⟨_, _, hev'⟩
      rw [hhead, hleft, List.drop_zero] at hev'
      have hcontra := hev.deterministic hev'
      cases hcontra

/-- Exactness corollary for total (terminating) pure PEGs expressed in terms of `PEG.evalFn`. -/
theorem pegll_purePEG_total_exact [DecidableEq T] [DecidableEq NT] {G : PEGLLGrammar T NT}
    (hPEG : G.IsPurePEG) (hTot : G.toPEG.IsTotal) {nts : List NT} (hnts : ∀ X : NT, X ∈ nts)
    (s : List T) :
    (∀ k, extractResult G (run G nts s) = some k ↔
      k ≤ s.length ∧ G.toPEG.evalFn hTot (.nt G.start) s = some (s.drop k)) ∧
    (extractResult G (run G nts s) = none ↔ G.toPEG.evalFn hTot (.nt G.start) s = none) :=
  pegll_purePEG_exact hPEG hnts (G.toPEG.evalFn_spec hTot (.nt G.start) s)

/-- Unconditional full-string language equivalence for pure PEGs (`main.tex:118`): `s` belongs to
`G.toPEG.fullLanguage` if and only if PEGLL extracts a complete match consuming all of `s`. -/
theorem pegll_purePEG_fullLanguage_iff [DecidableEq T] [DecidableEq NT] {G : PEGLLGrammar T NT}
    (hPEG : G.IsPurePEG) {nts : List NT} (hnts : ∀ X : NT, X ∈ nts) (s : List T) :
    s ∈ G.toPEG.fullLanguage ↔ extractResult G (run G nts s) = some s.length := by
  rw [PEG.mem_fullLanguage_iff, PEGLLGrammar.toPEG_start]
  constructor
  · intro hs
    have hev : PEGEval G.toPEG (.nt G.start) s (some (s.drop s.length)) := by
      simpa [List.drop_length] using hs
    exact ((pegll_purePEG_exact hPEG hnts hev).1 s.length).mpr ⟨Nat.le_refl _, rfl⟩
  · intro hex
    rcases (extractResult_eq_some_iff G (run G nts s) s.length).mp hex with
      ⟨⟨e, he, hhead, hleft, hce, hright⟩, _⟩
    rcases pegll_purePEG_completeBSR_sound hPEG nts s he hce with ⟨_, _, hev⟩
    rw [hhead, hleft, hright, List.drop_zero, List.drop_length] at hev
    exact hev

end PurePEGCompleteness

end Papers.arxiv_2205_04600

end
