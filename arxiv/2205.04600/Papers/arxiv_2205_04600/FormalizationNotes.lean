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

public import Papers.arxiv_2205_04600.PEGCorrectness
public import Papers.arxiv_2205_04600.CFGCorrectness

/-!
# Intended-Domain Witnesses and Source-Paper Behavioral Counterexamples

Provides:
1. Unconditional, non-degenerate intended-domain joint-hypothesis witnesses for the headline
   theorems across `PEG`, `Lexer`, `BSR`, `PEGCorrectness`, and `CFGCorrectness` (including a
   non-context-free PEG for `{a^n b^n c^n | n ≥ 1}` using positive and negative lookahead, an
   ambiguous non-left-recursive Mathlib `ContextFreeGrammar`, and a multi-token overlapping
   `TokenLexer`).
2. Compiling formal counterexamples under standard Lean axioms substantiating each note in
   `Papers/arxiv_2205_04600/README.md` (`## Formalization Notes`):
   - Unfiltered `rtn` in Figure 7 (`main.tex:259-264`) breaks ordered choice;
   - Literal `addMatch` in Figure 8 (`main.tex:280-287`) breaks negative lookahead failure paths;
   - Literal `addFail` in Figure 8 (`main.tex:289-295`) omits BSR elements for `!Y` success;
   - Ambiguous unordered choice inside a sequence (Section 4.3, Figure 11, `main.tex:351-386`)
     emits both a match and a failure for the same `(X, j)`, breaking outer `!X`;
   - Left-recursive CFGs (Abstract `main.tex:50` vs. Section 6 `main.tex:411-413`) stall with
     empty result despite membership in `ContextFreeGrammar.language`.

## Main definitions

- `Papers.arxiv_2205_04600.anbncnGrammar`: non-context-free pure PEG for `{a^n b^n c^n | n ≥ 1}`.
- `Papers.arxiv_2205_04600.ambigCFG`: ambiguous non-left-recursive Mathlib `ContextFreeGrammar`.
- `Papers.arxiv_2205_04600.addMatchLiteral`, `addFailLiteral`, `runVariant`: faithful encodings
  of the literal Figure 7 / Figure 8 pseudocode variants from `main.tex`.

## Main results

- `Papers.arxiv_2205_04600.witness_anbncn_purePEG_exact`: joint non-vacuity witness for
  `pegll_purePEG_exact` and `pegll_purePEG_fullLanguage_iff`.
- `Papers.arxiv_2205_04600.witness_ambigCFG_exact`: joint non-vacuity witness for
  `pegll_cfg_exact` and `CFGNoLeftRec`.
- `Papers.arxiv_2205_04600.witness_multiToken_overlap`: non-degenerate `TokenLexer` witness
  showing overlapping shorter tokens are preserved (`main.tex:311-319`).
- `Papers.arxiv_2205_04600.literal_rtn_unfiltered_counterexample`
- `Papers.arxiv_2205_04600.literal_addMatch_notPred_counterexample`
- `Papers.arxiv_2205_04600.literal_addFail_notPred_counterexample`
- `Papers.arxiv_2205_04600.unordered_in_seq_spurious_fail_counterexample`
- `Papers.arxiv_2205_04600.left_recursive_cfg_stalls_counterexample`
-/

public section

namespace Papers.arxiv_2205_04600

/-! ### Part 1: Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Nonterminals for the classic non-context-free PEG recognizing `{a^n b^n c^n | n ≥ 1}` using
ordered choice, recursion, positive lookahead (`&`), and negative lookahead (`!`). -/
inductive AnBnCnNT : Type
  | S | A | B | Aand | As | Any
  deriving DecidableEq, Repr

/-- Complete enumeration of `AnBnCnNT`. -/
def anbncnNTs : List AnBnCnNT := [.S, .A, .B, .Aand, .As, .Any]

/-- Normalized pure PEG for `{a^n b^n c^n | n ≥ 1}`:
- `A ::= 'a' A 'b' / 'a' 'b'`
- `B ::= 'b' B 'c' / 'b' 'c'`
- `Aand ::= A 'c'`
- `As ::= 'a' As / ε`
- `Any ::= 'a' / 'b' / 'c'`
- `S ::= (&Aand) As B (!Any)`. -/
def anbncnGrammar : PEGLLGrammar Char AnBnCnNT where
  start := .S
  rules
    | .S => ⟨.ordered, [[.andNt .Aand, .nt .As, .nt .B, .notNt .Any]]⟩
    | .A => ⟨.ordered, [[.term 'a', .nt .A, .term 'b'], [.term 'a', .term 'b']]⟩
    | .B => ⟨.ordered, [[.term 'b', .nt .B, .term 'c'], [.term 'b', .term 'c']]⟩
    | .Aand => ⟨.ordered, [[.nt .A, .term 'c']]⟩
    | .As => ⟨.ordered, [[.term 'a', .nt .As], []]⟩
    | .Any => ⟨.ordered, [[.term 'a'], [.term 'b'], [.term 'c']]⟩

/-- `anbncnGrammar` is a pure PEG. -/
theorem anbncnGrammar_isPurePEG : anbncnGrammar.IsPurePEG := by
  rw [PEGLLGrammar.isPurePEG_iff]
  intro X; cases X <;> rfl

/-- Every `AnBnCnNT` appears in `anbncnNTs`. -/
theorem mem_anbncnNTs (X : AnBnCnNT) : X ∈ anbncnNTs := by
  cases X <;> simp [anbncnNTs]

private theorem anbncn_eval_aabbcc :
    PEGEval anbncnGrammar.toPEG (.nt .S) ['a', 'a', 'b', 'b', 'c', 'c'] (some []) := by
  have hA1 : PEGEval anbncnGrammar.toPEG (.nt .A) ['a', 'b', 'b', 'c', 'c']
      (some ['b', 'c', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    have hAfail : PEGEval anbncnGrammar.toPEG (.nt .A) ['b', 'b', 'c', 'c'] none := by
      apply PEGEval.nt
      simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
        seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
      exact .ordChoice_right
        (.seq_fail (.lit_fail ['a'] _ (by decide)))
        (.ordChoice_right (.seq_fail (.lit_fail ['a'] _ (by decide))) (.fail _))
    exact .ordChoice_right
      (.seq_match (.lit_match ['a'] ['b', 'b', 'c', 'c']) (.seq_fail hAfail))
      (.ordChoice_left (.seq_match (.lit_match ['a'] ['b', 'b', 'c', 'c'])
        (.seq_match (.lit_match ['b'] ['b', 'c', 'c']) (.eps _))))
  have hA2 : PEGEval anbncnGrammar.toPEG (.nt .A) ['a', 'a', 'b', 'b', 'c', 'c']
      (some ['c', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left (.seq_match (.lit_match ['a'] ['a', 'b', 'b', 'c', 'c'])
      (.seq_match hA1 (.seq_match (.lit_match ['b'] ['c', 'c']) (.eps _))))
  have hAand : PEGEval anbncnGrammar.toPEG (.nt .Aand) ['a', 'a', 'b', 'b', 'c', 'c']
      (some ['c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left (.seq_match hA2 (.seq_match (.lit_match ['c'] ['c']) (.eps _)))
  have hAs0 : PEGEval anbncnGrammar.toPEG (.nt .As) ['b', 'b', 'c', 'c']
      (some ['b', 'b', 'c', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_right (.seq_fail (.lit_fail ['a'] _ (by decide))) (.ordChoice_left (.eps _))
  have hAs1 : PEGEval anbncnGrammar.toPEG (.nt .As) ['a', 'b', 'b', 'c', 'c']
      (some ['b', 'b', 'c', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left
      (.seq_match (.lit_match ['a'] ['b', 'b', 'c', 'c']) (.seq_match hAs0 (.eps _)))
  have hAs2 : PEGEval anbncnGrammar.toPEG (.nt .As) ['a', 'a', 'b', 'b', 'c', 'c']
      (some ['b', 'b', 'c', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left
      (.seq_match (.lit_match ['a'] ['a', 'b', 'b', 'c', 'c']) (.seq_match hAs1 (.eps _)))
  have hB1 : PEGEval anbncnGrammar.toPEG (.nt .B) ['b', 'c', 'c'] (some ['c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    have hBfail : PEGEval anbncnGrammar.toPEG (.nt .B) ['c', 'c'] none := by
      apply PEGEval.nt
      simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
        seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
      exact .ordChoice_right
        (.seq_fail (.lit_fail ['b'] _ (by decide)))
        (.ordChoice_right (.seq_fail (.lit_fail ['b'] _ (by decide))) (.fail _))
    exact .ordChoice_right
      (.seq_match (.lit_match ['b'] ['c', 'c']) (.seq_fail hBfail))
      (.ordChoice_left (.seq_match (.lit_match ['b'] ['c', 'c'])
        (.seq_match (.lit_match ['c'] ['c']) (.eps _))))
  have hB2 : PEGEval anbncnGrammar.toPEG (.nt .B) ['b', 'b', 'c', 'c'] (some []) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left (.seq_match (.lit_match ['b'] ['b', 'c', 'c'])
      (.seq_match hB1 (.seq_match (.lit_match ['c'] []) (.eps _))))
  have hAnyFail : PEGEval anbncnGrammar.toPEG (.nt .Any) [] none := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term]
    exact .ordChoice_right (.seq_fail (.lit_fail ['a'] [] (by decide)))
      (.ordChoice_right (.seq_fail (.lit_fail ['b'] [] (by decide)))
        (.ordChoice_right (.seq_fail (.lit_fail ['c'] [] (by decide))) (.fail [])))
  apply PEGEval.nt
  simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
    seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_andNt, Atom.toPExpr_nt, Atom.toPExpr_notNt]
  exact .ordChoice_left (.seq_match (.andPred_match hAand)
    (.seq_match hAs2 (.seq_match hB2 (.seq_match (.notPred_match hAnyFail) (.eps [])))))

private theorem anbncn_eval_aabbc :
    PEGEval anbncnGrammar.toPEG (.nt .S) ['a', 'a', 'b', 'b', 'c'] none := by
  have hA1 : PEGEval anbncnGrammar.toPEG (.nt .A) ['a', 'b', 'b', 'c'] (some ['b', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    have hAfail : PEGEval anbncnGrammar.toPEG (.nt .A) ['b', 'b', 'c'] none := by
      apply PEGEval.nt
      simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
        seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
      exact .ordChoice_right (.seq_fail (.lit_fail ['a'] _ (by decide)))
        (.ordChoice_right (.seq_fail (.lit_fail ['a'] _ (by decide))) (.fail _))
    exact .ordChoice_right
      (.seq_match (.lit_match ['a'] ['b', 'b', 'c']) (.seq_fail hAfail))
      (.ordChoice_left (.seq_match (.lit_match ['a'] ['b', 'b', 'c'])
        (.seq_match (.lit_match ['b'] ['b', 'c']) (.eps _))))
  have hA2 : PEGEval anbncnGrammar.toPEG (.nt .A) ['a', 'a', 'b', 'b', 'c'] (some ['c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left (.seq_match (.lit_match ['a'] ['a', 'b', 'b', 'c'])
      (.seq_match hA1 (.seq_match (.lit_match ['b'] ['c']) (.eps _))))
  have hAand : PEGEval anbncnGrammar.toPEG (.nt .Aand) ['a', 'a', 'b', 'b', 'c'] (some []) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left (.seq_match hA2 (.seq_match (.lit_match ['c'] []) (.eps _)))
  have hAs0 : PEGEval anbncnGrammar.toPEG (.nt .As) ['b', 'b', 'c'] (some ['b', 'b', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_right (.seq_fail (.lit_fail ['a'] _ (by decide))) (.ordChoice_left (.eps _))
  have hAs1 : PEGEval anbncnGrammar.toPEG (.nt .As) ['a', 'b', 'b', 'c']
      (some ['b', 'b', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left
      (.seq_match (.lit_match ['a'] ['b', 'b', 'c']) (.seq_match hAs0 (.eps _)))
  have hAs2 : PEGEval anbncnGrammar.toPEG (.nt .As) ['a', 'a', 'b', 'b', 'c']
      (some ['b', 'b', 'c']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_left
      (.seq_match (.lit_match ['a'] ['a', 'b', 'b', 'c']) (.seq_match hAs1 (.eps _)))
  have hB1 : PEGEval anbncnGrammar.toPEG (.nt .B) ['b', 'c'] (some []) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    have hBfail : PEGEval anbncnGrammar.toPEG (.nt .B) ['c'] none := by
      apply PEGEval.nt
      simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
        seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
      exact .ordChoice_right (.seq_fail (.lit_fail ['b'] _ (by decide)))
        (.ordChoice_right (.seq_fail (.lit_fail ['b'] _ (by decide))) (.fail _))
    exact .ordChoice_right
      (.seq_match (.lit_match ['b'] ['c']) (.seq_fail hBfail))
      (.ordChoice_left (.seq_match (.lit_match ['b'] ['c'])
        (.seq_match (.lit_match ['c'] []) (.eps _))))
  have hB2fail : PEGEval anbncnGrammar.toPEG (.nt .B) ['b', 'b', 'c'] none := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term, Atom.toPExpr_nt]
    exact .ordChoice_right
      (.seq_match (.lit_match ['b'] ['b', 'c'])
        (.seq_match hB1 (.seq_fail (.lit_fail ['c'] [] (by decide)))))
      (.ordChoice_right
        (.seq_match (.lit_match ['b'] ['b', 'c']) (.seq_fail (.lit_fail ['c'] _ (by decide))))
        (.fail _))
  apply PEGEval.nt
  simp only [PEGLLGrammar.toPEG_rule, anbncnGrammar, altsToPExpr_cons, altsToPExpr_nil,
    seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_andNt, Atom.toPExpr_nt, Atom.toPExpr_notNt]
  exact .ordChoice_right
    (.seq_match (.andPred_match hAand) (.seq_match hAs2 (.seq_fail hB2fail)))
    (.fail _)

/-- Joint non-vacuity witness for `pegll_purePEG_exact` and `pegll_purePEG_fullLanguage_iff`:
on the non-context-free PEG `anbncnGrammar`, PEGLL accepts `"aabbcc"` (length `6`) and rejects
`"aabbc"` (`none`). -/
theorem witness_anbncn_purePEG_exact :
    anbncnGrammar.IsPurePEG ∧
    ['a', 'a', 'b', 'b', 'c', 'c'] ∈ anbncnGrammar.toPEG.fullLanguage ∧
    extractResult anbncnGrammar (run anbncnGrammar anbncnNTs ['a', 'a', 'b', 'b', 'c', 'c']) =
      some 6 ∧
    ['a', 'a', 'b', 'b', 'c'] ∉ anbncnGrammar.toPEG.fullLanguage ∧
    extractResult anbncnGrammar (run anbncnGrammar anbncnNTs ['a', 'a', 'b', 'b', 'c']) = none := by
  have hmem : ['a', 'a', 'b', 'b', 'c', 'c'] ∈ anbncnGrammar.toPEG.fullLanguage := by
    rw [PEG.mem_fullLanguage_iff, PEGLLGrammar.toPEG_start]
    exact anbncn_eval_aabbcc
  have h1 : extractResult anbncnGrammar
      (run anbncnGrammar anbncnNTs ['a', 'a', 'b', 'b', 'c', 'c']) = some 6 :=
    (pegll_purePEG_fullLanguage_iff anbncnGrammar_isPurePEG mem_anbncnNTs
      ['a', 'a', 'b', 'b', 'c', 'c']).mp hmem
  have h2 : extractResult anbncnGrammar
      (run anbncnGrammar anbncnNTs ['a', 'a', 'b', 'b', 'c']) = none :=
    (pegll_purePEG_exact anbncnGrammar_isPurePEG mem_anbncnNTs anbncn_eval_aabbc).2.mpr rfl
  refine ⟨anbncnGrammar_isPurePEG, hmem, h1, ?_, h2⟩
  intro hmem'
  have h5 := (pegll_purePEG_fullLanguage_iff anbncnGrammar_isPurePEG mem_anbncnNTs
    ['a', 'a', 'b', 'b', 'c']).mp hmem'
  rw [h2] at h5
  cases h5

/-- Nonterminals for a non-left-recursive ambiguous Mathlib `ContextFreeGrammar`:
`S → A | a S a`, `A → a S | a`. -/
inductive AmbigNT : Type
  | S | A
  deriving DecidableEq, Repr

/-- Explicit rules for `ambigCFG`. -/
@[expose]
def ambigRuleList : List (ContextFreeRule Char AmbigNT) :=
  [ ⟨.S, [.nonterminal .A]⟩,
    ⟨.S, [.terminal 'a', .nonterminal .S, .terminal 'a']⟩,
    ⟨.A, [.terminal 'a', .nonterminal .S]⟩,
    ⟨.A, [.terminal 'a']⟩ ]

/-- Ambiguous, non-left-recursive Mathlib `ContextFreeGrammar` (`S → A | a S a`, `A → a S | a`). -/
abbrev ambigCFG : ContextFreeGrammar Char where
  NT := AmbigNT
  initial := .S
  rules := ambigRuleList.toFinset

/-- Strict left-corner ranking witnessing `CFGNoLeftRec ambigCFG ambigRank`. -/
def ambigRank : AmbigNT → ℕ
  | .S => 1
  | .A => 0

private theorem ambigCFG_not_derives_nil_of_term {a : Char} {tl : List (Symbol Char AmbigNT)} :
    ¬ ambigCFG.Derives (.terminal a :: tl) [] := by
  have hgen : ∀ u v, ambigCFG.Derives u v → (∃ c rest, u = .terminal c :: rest) → v ≠ [] := by
    intro u v hder
    induction hder using Relation.ReflTransGen.head_induction_on with
    | refl => rintro ⟨c, rest, rfl⟩ h; cases h
    | head hprod _ ih =>
      rintro ⟨c, rest, rfl⟩
      rcases hprod with ⟨r, _, hrew⟩
      rcases (ContextFreeRule.rewrites_iff).mp hrew with ⟨p, q, heq, rfl⟩
      cases p with
      | nil => simp at heq
      | cons hd pt =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        exact ih ⟨c, pt ++ r.output ++ q, rfl⟩
  exact fun h ↦ hgen _ _ h ⟨a, tl, rfl⟩ rfl

/-- `ambigCFG` has no direct or indirect left recursion (`CFGNoLeftRec`). -/
theorem ambigCFG_noLeftRec : CFGNoLeftRec ambigCFG ambigRank := by
  rw [cfgNoLeftRec_iff]
  intro r hr d B hget hder
  have hmem : r ∈ ambigRuleList := List.mem_toFinset.mp hr
  simp only [ambigRuleList, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · cases d with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Symbol.nonterminal.injEq] at hget
      subst hget; decide
    | succ d' => simp at hget
  · cases d with
    | zero => simp at hget
    | succ d' => exact absurd hder ambigCFG_not_derives_nil_of_term
  · cases d with
    | zero => simp at hget
    | succ d' => exact absurd hder ambigCFG_not_derives_nil_of_term
  · cases d with
    | zero => simp at hget
    | succ d' => simp at hget

/-- Joint non-vacuity witness for `pegll_cfg_exact`: on the ambiguous non-left-recursive Mathlib
`ContextFreeGrammar` `ambigCFG`, PEGLL accepts `"aaa"` (`some 3`) and rejects `"b"` (`≠ some 1`). -/
theorem witness_ambigCFG_exact :
    CFGNoLeftRec ambigCFG ambigRank ∧
    ['a', 'a', 'a'] ∈ ambigCFG.language ∧
    extractResult (ofCFGRules ambigCFG ambigRuleList)
      (run (ofCFGRules ambigCFG ambigRuleList) [.S, .A] ['a', 'a', 'a']) = some 3 ∧
    ['b'] ∉ ambigCFG.language ∧
    extractResult (ofCFGRules ambigCFG ambigRuleList)
      (run (ofCFGRules ambigCFG ambigRuleList) [.S, .A] ['b']) ≠ some 1 := by
  have hrl : ∀ r, r ∈ ambigRuleList ↔ r ∈ ambigCFG.rules := fun r ↦ List.mem_toFinset.symm
  have hnts : ∀ X : AmbigNT, X ∈ ([.S, .A] : List AmbigNT) := fun X ↦ by cases X <;> simp
  have hmem3 : ['a', 'a', 'a'] ∈ ambigCFG.language := by
    rw [ContextFreeGrammar.mem_language_iff]
    have hp1 : ambigCFG.Produces [.nonterminal .S]
        [.terminal 'a', .nonterminal .S, .terminal 'a'] :=
      ⟨⟨.S, [.terminal 'a', .nonterminal .S, .terminal 'a']⟩,
        List.mem_toFinset.mpr (by simp [ambigRuleList]), ContextFreeRule.Rewrites.input_output⟩
    have hp2 : ambigCFG.Produces [.nonterminal .S] [.nonterminal .A] :=
      ⟨⟨.S, [.nonterminal .A]⟩,
        List.mem_toFinset.mpr (by simp [ambigRuleList]), ContextFreeRule.Rewrites.input_output⟩
    have hp3 : ambigCFG.Produces [.nonterminal .A] [.terminal 'a'] :=
      ⟨⟨.A, [.terminal 'a']⟩,
        List.mem_toFinset.mpr (by simp [ambigRuleList]), ContextFreeRule.Rewrites.input_output⟩
    have hmid : ambigCFG.Derives [.nonterminal .S] [.terminal 'a'] :=
      hp2.single.trans hp3.single
    exact hp1.single.trans ((hmid.append_right [.terminal 'a']).append_left [.terminal 'a'])
  have hnotb : ['b'] ∉ ambigCFG.language := by
    intro hb
    rw [ContextFreeGrammar.mem_language_iff] at hb
    have hreach : ∀ u, ambigCFG.Derives u [.terminal 'b'] →
        ∃ s ∈ u, s = .terminal 'b' ∨ (∃ X, s = .nonterminal X ∧ X ≠ .S ∧ X ≠ .A) := by
      intro u hder
      induction hder using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨.terminal 'b', List.mem_singleton.mpr rfl, Or.inl rfl⟩
      | head hprod _ ih =>
        rcases ih with ⟨sym, hsym, hor⟩
        rcases hprod with ⟨r, hr, hrew⟩
        rcases (ContextFreeRule.rewrites_iff).mp hrew with ⟨p, q, rfl, hEq⟩
        rw [hEq] at hsym
        simp only [List.mem_append] at hsym
        rcases hsym with (hp | hrout) | hq
        · exact ⟨sym, by simp [hp], hor⟩
        · have hrmem : r ∈ ambigRuleList := List.mem_toFinset.mp hr
          simp only [ambigRuleList, List.mem_cons, List.not_mem_nil, or_false] at hrmem
          rcases hrmem with rfl | rfl | rfl | rfl <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hrout;
             rcases hor with rfl | ⟨X, rfl, hns, hna⟩
             · simp at hrout
             · simp [hns, hna] at hrout)
        · exact ⟨sym, by simp [hq], hor⟩
    rcases hreach _ hb with ⟨sym, hsym, hor⟩
    simp only [List.mem_singleton] at hsym
    subst hsym
    rcases hor with hEq | ⟨X, hEq, hns, _⟩
    · cases hEq
    · cases hEq; exact hns rfl
  have hex3 := (pegll_cfg_exact ambigCFG hrl ambigCFG_noLeftRec hnts ['a', 'a', 'a']).2.2.mp hmem3
  have hexB : extractResult (ofCFGRules ambigCFG ambigRuleList)
      (run (ofCFGRules ambigCFG ambigRuleList) [.S, .A] ['b']) ≠ some 1 :=
    fun h ↦ hnotb ((pegll_cfg_exact ambigCFG hrl ambigCFG_noLeftRec hnts ['b']).2.2.mpr h)
  exact ⟨ambigCFG_noLeftRec, hmem3, hex3, hnotb, hexB⟩

/-- Overlapping two-token `TokenLexer` witness (Section 4.1 `main.tex:311-319`): token `false`
matches `"a"` while token `true` matches `"ab"`. At position `0` on `"ab"`, `tokens` retains both
`(false, 1)` and `(true, 2)`. -/
def overlapLexer : TokenLexer Char Bool where
  regex
    | false => .char 'a'
    | true => .comp (.char 'a') (.char 'b')

/-- Non-degenerate `TokenLexer` witness confirming overlapping shorter token retention. -/
theorem witness_multiToken_overlap :
    (false, 1) ∈ overlapLexer.tokens [false, true] ['a', 'b'] 0 ∧
    (true, 2) ∈ overlapLexer.tokens [false, true] ['a', 'b'] 0 := by
  have h1 : overlapLexer.maxExtent ['a', 'b'] 0 false = some 1 := by
    rw [TokenLexer.maxExtent_eq_some_iff]
    refine ⟨Nat.zero_le 1, by decide, ?_, ?_⟩
    · rw [listSlice_step (a := 'a') rfl]
      exact Set.mem_singleton ['a']
    · intro k _ hk2 hmatch
      have hlen : (listSlice ['a', 'b'] 0 k).length = k := by
        simpa using listSlice_length ['a', 'b'] (Nat.zero_le k) hk2
      have hEq : listSlice ['a', 'b'] 0 k = ['a'] :=
        Set.mem_singleton_iff.mp hmatch
      rw [hEq] at hlen
      simp only [List.length_singleton] at hlen
      omega
  have h2 : overlapLexer.maxExtent ['a', 'b'] 0 true = some 2 := by
    rw [TokenLexer.maxExtent_eq_some_iff]
    refine ⟨Nat.zero_le 2, by decide, ?_, ?_⟩
    · have hsl : listSlice ['a', 'b'] 0 2 = ['a', 'b'] :=
        listSlice_zero_length ['a', 'b']
      rw [hsl]
      exact ⟨['a'], Set.mem_singleton ['a'], ['b'], Set.mem_singleton ['b'], rfl⟩
    · intro k _ hk2 _
      simpa using hk2
  exact ⟨(overlapLexer.mem_tokens_iff [false, true] ['a', 'b'] 0 false 1).mpr ⟨by simp, h1⟩,
    (overlapLexer.mem_tokens_iff [false, true] ['a', 'b'] 0 true 2).mpr ⟨by simp, h2⟩⟩

end Witnesses

/-! ### Part 2: Compiling Counterexamples for `## Formalization Notes` -/

section Counterexamples

/-- Literal Figure 8 `addMatch` (`main.tex:280-287`) without the `isFailureTarget` check: when a
slot has no lookahead atom immediately before the dot (including failure-path targets `dot = 0`),
it inserts a BSR element and advances `c_I` to `h`. -/
@[expose]
def addMatchLiteral {T NT : Type} [DecidableEq NT] (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (L : Slot NT) (i j h : ℕ) : PEGLLState NT :=
  if isLookaheadBeforeDot G L then
    addDesc st ⟨L, i, j⟩
  else
    addDesc { st with bsr := addUnique ⟨L, i, j, h⟩ st.bsr } ⟨L, i, h⟩

/-- Literal Figure 8 `addFail` (`main.tex:289-295`) omitting BSR insertion on lookahead slots. -/
@[expose]
def addFailLiteral {T NT : Type} [DecidableEq NT] (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (L : Slot NT) (i j : ℕ) : PEGLLState NT :=
  if isLookaheadBeforeDot G L then
    addDesc st ⟨L, i, j⟩
  else
    addDesc st ⟨L, i, i⟩

/-- Generic parameterized PEGLL stepper allowing exact side-by-side comparison of literal Figure 7/8
subroutines against the repaired definitions in `PEGLL.lean`. -/
@[expose]
def runVariant {T NT : Type} [DecidableEq T] [DecidableEq NT]
    (G : PEGLLGrammar T NT) (s : List T) (fuel : ℕ)
    (doAddMatch : PEGLLGrammar T NT → PEGLLState NT → Slot NT → ℕ → ℕ → ℕ → PEGLLState NT)
    (doAddFail : PEGLLGrammar T NT → PEGLLState NT → Slot NT → ℕ → ℕ → PEGLLState NT)
    (unfilteredRtn : Bool) : PEGLLState NT :=
  let doCall (st : PEGLLState NT) (mT fT : Option (Slot NT)) (X : NT) (i j : ℕ) : PEGLLState NT :=
    let st₁ := callEnsureNode G st X j
    let st₂ := match mT with
      | none => st₁
      | some Lm =>
        let edge := ((X, j), ⟨Lm, i⟩)
        if edge ∈ st₁.matchEdges then st₁
        else
          let st' := { st₁ with matchEdges := edge :: st₁.matchEdges }
          st'.popped.foldl (fun acc p ↦
            if p.nt = X ∧ p.pos = j then
              match p.result with
              | some h => doAddMatch G acc Lm i j h
              | none => acc
            else acc) st'
    match fT with
    | none => st₂
    | some Lf =>
      let edge := ((X, j), ⟨Lf, i⟩)
      if edge ∈ st₂.failEdges then st₂
      else
        let st' := { st₂ with failEdges := edge :: st₂.failEdges }
        st'.popped.foldl (fun acc p ↦
          if p.nt = X ∧ p.pos = j ∧ p.result = none then
            doAddFail G acc Lf i j
          else acc) st'
  let doRtn (st : PEGLLState NT) (X : NT) (j : ℕ) (res : Option ℕ) : PEGLLState NT :=
    let entry : PopEntry NT := ⟨X, j, res⟩
    if entry ∈ st.popped then st
    else
      let st₁ := { st with popped := entry :: st.popped }
      let mEdges := if unfilteredRtn then st₁.matchEdges ++ st₁.failEdges else st₁.matchEdges
      let fEdges := if unfilteredRtn then st₁.matchEdges ++ st₁.failEdges else st₁.failEdges
      match res with
      | some h =>
        mEdges.foldl (fun acc e ↦
          if e.1 = (X, j) then doAddMatch G acc e.2.slot e.2.left j h else acc) st₁
      | none =>
        fEdges.foldl (fun acc e ↦
          if e.1 = (X, j) then doAddFail G acc e.2.slot e.2.left j else acc) st₁
  let step (st : PEGLLState NT) : PEGLLState NT :=
    match st.queue with
    | [] => st
    | d :: rest =>
      let st0 := { st with queue := rest }
      match d.slot with
      | .failSlot X => doRtn st0 X d.cU none
      | .emptyDone _ _ _ => st0
      | .alt X mode a dot =>
        match (G.rules X).alts[a]? with
        | none => st0
        | some seq =>
          match seq[dot]? with
          | none =>
            let bsr' :=
              if seq.isEmpty then
                addUnique ⟨.emptyDone X mode a, d.cU, d.cI, d.cI⟩ st0.bsr
              else st0.bsr
            let st₂ := doRtn { st0 with bsr := bsr' } X d.cU (some d.cI)
            match passNext G X mode a with
            | none => st₂
            | some Lp => addDesc st₂ ⟨Lp, d.cU, d.cU⟩
          | some atom =>
            let Lnext := Slot.alt X mode a (dot + 1)
            let Lf := failurePath G X mode a
            match atom with
            | .term c =>
              if s[d.cI]? = some c then
                let bsr' := addUnique ⟨Lnext, d.cU, d.cI, d.cI + 1⟩ st0.bsr
                addDesc { st0 with bsr := bsr' } ⟨Lnext, d.cU, d.cI + 1⟩
              else
                match Lf with
                | none => st0
                | some slotF => addDesc st0 ⟨slotF, d.cU, d.cU⟩
            | .nt Y => doCall st0 (some Lnext) Lf Y d.cU d.cI
            | .andNt Y => doCall st0 (some Lnext) Lf Y d.cU d.cI
            | .notNt Y => doCall st0 Lf (some Lnext) Y d.cU d.cI
  Nat.rec (initState G) (fun _ st ↦ if st.queue.isEmpty then st else step st) fuel

/-- Two-nonterminal pure PEG `S ::= A / b, A ::= a`. -/
@[expose]
def ordChoiceCexGrammar : PEGLLGrammar Char Bool where
  start := true
  rules
    | true => ⟨.ordered, [[.nt false], [.term 'b']]⟩
    | false => ⟨.ordered, [[.term 'a']]⟩

/-- Counterexample for literal Figure 7 unfiltered `rtn` (`main.tex:259-264`): on the pure PEG
`S ::= A / b, A ::= a` and input `"ab"`, `PEGEval` matches `"a"` (length `1`) and repaired PEGLL
returns `some 1`, whereas literal unfiltered `rtn` (with literal `addMatch`) spuriously fires the
fail-edge `(A, 0) →_f (S ::= · b, 0)` at `c_I = 1` and returns `some 2`. -/
theorem literal_rtn_unfiltered_counterexample :
    PEGEval ordChoiceCexGrammar.toPEG (.nt true) ['a', 'b'] (some ['b']) ∧
    extractResult ordChoiceCexGrammar
      (run ordChoiceCexGrammar [true, false] ['a', 'b']) = some 1 ∧
    extractResult ordChoiceCexGrammar
      (runVariant ordChoiceCexGrammar ['a', 'b'] 20 addMatchLiteral addFail true) = some 2 := by
  have hev : PEGEval ordChoiceCexGrammar.toPEG (.nt true) ['a', 'b'] (some ['b']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, ordChoiceCexGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_nt, Atom.toPExpr_term]
    have hA : PEGEval ordChoiceCexGrammar.toPEG (.nt false) ['a', 'b'] (some ['b']) := by
      apply PEGEval.nt
      simp only [PEGLLGrammar.toPEG_rule, ordChoiceCexGrammar, altsToPExpr_cons, altsToPExpr_nil,
        seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term]
      exact .ordChoice_left (.seq_match (.lit_match ['a'] ['b']) (.eps ['b']))
    exact .ordChoice_left (.seq_match hA (.eps ['b']))
  have hPure : ordChoiceCexGrammar.IsPurePEG := by
    rw [PEGLLGrammar.isPurePEG_iff]; intro X; cases X <;> rfl
  have hRep : extractResult ordChoiceCexGrammar
      (run ordChoiceCexGrammar [true, false] ['a', 'b']) = some 1 :=
    ((pegll_purePEG_exact hPure (fun X ↦ by cases X <;> simp) hev).1 1).mpr ⟨by decide, rfl⟩
  exact ⟨hev, hRep, rfl⟩

/-- Two-nonterminal pure PEG `S ::= (!A) / b, A ::= a`. -/
@[expose]
def notPredFailCexGrammar : PEGLLGrammar Char Bool where
  start := true
  rules
    | true => ⟨.ordered, [[.notNt false], [.term 'b']]⟩
    | false => ⟨.ordered, [[.term 'a']]⟩

/-- Counterexample for literal Figure 8 `addMatch` (`main.tex:214, 280-287`): on the pure PEG
`S ::= (!A) / b, A ::= a` and input `"ab"`, `PEGEval` fails (`none`) and repaired PEGLL returns
`none`, whereas literal `addMatch` without the failure-target guard advances `c_I` to `1` along
`(A, 0) →_m (S ::= · b, 0)` and falsely returns `some 2`. -/
theorem literal_addMatch_notPred_counterexample :
    PEGEval notPredFailCexGrammar.toPEG (.nt true) ['a', 'b'] none ∧
    extractResult notPredFailCexGrammar
      (run notPredFailCexGrammar [true, false] ['a', 'b']) = none ∧
    extractResult notPredFailCexGrammar
      (runVariant notPredFailCexGrammar ['a', 'b'] 20 addMatchLiteral addFail false) = some 2 := by
  have hev : PEGEval notPredFailCexGrammar.toPEG (.nt true) ['a', 'b'] none := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, notPredFailCexGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_notNt, Atom.toPExpr_term]
    have hA : PEGEval notPredFailCexGrammar.toPEG (.nt false) ['a', 'b'] (some ['b']) := by
      apply PEGEval.nt
      simp only [PEGLLGrammar.toPEG_rule, notPredFailCexGrammar, altsToPExpr_cons, altsToPExpr_nil,
        seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term]
      exact .ordChoice_left (.seq_match (.lit_match ['a'] ['b']) (.eps ['b']))
    exact .ordChoice_right (.seq_fail (.notPred_fail hA))
      (.ordChoice_right (.seq_fail (.lit_fail ['b'] _ (by decide))) (.fail _))
  have hPure : notPredFailCexGrammar.IsPurePEG := by
    rw [PEGLLGrammar.isPurePEG_iff]; intro X; cases X <;> rfl
  have hRep : extractResult notPredFailCexGrammar
      (run notPredFailCexGrammar [true, false] ['a', 'b']) = none :=
    (pegll_purePEG_exact hPure (fun X ↦ by cases X <;> simp) hev).2.mpr rfl
  exact ⟨hev, hRep, rfl⟩

/-- Two-nonterminal pure PEG `S ::= !A, A ::= a`. -/
@[expose]
def notPredSuccCexGrammar : PEGLLGrammar Char Bool where
  start := true
  rules
    | true => ⟨.ordered, [[.notNt false]]⟩
    | false => ⟨.ordered, [[.term 'a']]⟩

/-- Counterexample for literal Figure 8 `addFail` (`main.tex:289-295`): on the pure PEG
`S ::= !A, A ::= a` and input `"b"`, `PEGEval` succeeds with `some ['b']` (length `0`) and
repaired PEGLL returns `some 0`, whereas literal `addFail` omits BSR insertion for `!A`, leaving
`bsr = []` and `extractResult = none`. -/
theorem literal_addFail_notPred_counterexample :
    PEGEval notPredSuccCexGrammar.toPEG (.nt true) ['b'] (some ['b']) ∧
    extractResult notPredSuccCexGrammar
      (run notPredSuccCexGrammar [true, false] ['b']) = some 0 ∧
    (runVariant notPredSuccCexGrammar ['b'] 20 addMatch addFailLiteral false).bsr = [] ∧
    extractResult notPredSuccCexGrammar
      (runVariant notPredSuccCexGrammar ['b'] 20 addMatch addFailLiteral false) = none := by
  have hev : PEGEval notPredSuccCexGrammar.toPEG (.nt true) ['b'] (some ['b']) := by
    apply PEGEval.nt
    simp only [PEGLLGrammar.toPEG_rule, notPredSuccCexGrammar, altsToPExpr_cons, altsToPExpr_nil,
      seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_notNt]
    have hA : PEGEval notPredSuccCexGrammar.toPEG (.nt false) ['b'] none := by
      apply PEGEval.nt
      simp only [PEGLLGrammar.toPEG_rule, notPredSuccCexGrammar, altsToPExpr_cons, altsToPExpr_nil,
        seqToPExpr_cons, seqToPExpr_nil, Atom.toPExpr_term]
      exact .ordChoice_right (.seq_fail (.lit_fail ['a'] _ (by decide))) (.fail _)
    exact .ordChoice_left (.seq_match (.notPred_match hA) (.eps ['b']))
  have hPure : notPredSuccCexGrammar.IsPurePEG := by
    rw [PEGLLGrammar.isPurePEG_iff]; intro X; cases X <;> rfl
  have hRep : extractResult notPredSuccCexGrammar
      (run notPredSuccCexGrammar [true, false] ['b']) = some 0 :=
    ((pegll_purePEG_exact hPure (fun X ↦ by cases X <;> simp) hev).1 0).mpr ⟨Nat.zero_le _, rfl⟩
  exact ⟨hev, hRep, rfl, rfl⟩

/-- Nonterminals for the Section 4.3 mixed unordered/lookahead counterexample:
`Y ::= a | a b`, `X ::= Y c | d`, `S ::= (!X) a`. -/
inductive UnordCexNT : Type
  | S | X | Y
  deriving DecidableEq, Repr

/-- Mixed grammar illustrating Figure 11's interaction with negative lookahead (`main.tex:351-386`):
- `Y ::= 'a' | 'a' 'b'` (unordered)
- `X ::= Y 'c' | 'd'` (unordered)
- `S ::= (!X) 'a'` (ordered). -/
@[expose]
def unordCexGrammar : PEGLLGrammar Char UnordCexNT where
  start := .S
  rules
    | .S => ⟨.ordered, [[.notNt .X, .term 'a']]⟩
    | .X => ⟨.unordered, [[.nt .Y, .term 'c'], [.term 'd']]⟩
    | .Y => ⟨.unordered, [[.term 'a'], [.term 'a', .term 'b']]⟩

/-- Counterexample for Section 4.3 (`main.tex:351-386`, Figure 11): on input `"abc"`, `Y` returns
both `1` (`"a"`) and `2` (`"ab"`). The `2` branch matches `Y 'c'` (`⟨.X, 0, some 3⟩ ∈ popped`),
while the `1` branch fails on `'c'` and drives `X_fail` through `'d'` to `.failSlot .X`
(`⟨.X, 0, none⟩ ∈ popped`). Consequently, outer `!X` fires on the spurious failure and `S` returns
`some 1` even though `X` matched `"abc"`. -/
theorem unordered_in_seq_spurious_fail_counterexample :
    let st := runFuel unordCexGrammar ['a', 'b', 'c'] 60 (initState unordCexGrammar)
    st.queue = [] ∧
    ⟨.X, 0, some 3⟩ ∈ st.popped ∧
    ⟨.X, 0, none⟩ ∈ st.popped ∧
    extractResult unordCexGrammar st = some 1 := by
  decide

/-- Explicit rules for the left-recursive CFG `S → S a | b`. -/
@[expose]
def leftRecRuleList : List (ContextFreeRule Char Unit) :=
  [ ⟨(), [.nonterminal (), .terminal 'a']⟩,
    ⟨(), [.terminal 'b']⟩ ]

/-- Left-recursive Mathlib `ContextFreeGrammar` `S → S a | b`. -/
abbrev leftRecCFG : ContextFreeGrammar Char where
  NT := Unit
  initial := ()
  rules := leftRecRuleList.toFinset

/-- Counterexample confirming Section 6 (`main.tex:411-413`, qualifying Abstract `main.tex:50`):
for the left-recursive CFG `S → S a | b`, `"ba" ∈ leftRecCFG.language` holds under Mathlib's
`ContextFreeGrammar.language`, yet PEGLL stalls on the self-call `(S, 0)` before reaching `| b`,
terminating with `bsr = []` and `extractResult = none`. -/
theorem left_recursive_cfg_stalls_counterexample :
    ['b', 'a'] ∈ leftRecCFG.language ∧
    (runFuel (ofCFGRules leftRecCFG leftRecRuleList) ['b', 'a'] 20
      (initState (ofCFGRules leftRecCFG leftRecRuleList))).queue = [] ∧
    extractResult (ofCFGRules leftRecCFG leftRecRuleList)
      (runFuel (ofCFGRules leftRecCFG leftRecRuleList) ['b', 'a'] 20
        (initState (ofCFGRules leftRecCFG leftRecRuleList))) = none := by
  refine ⟨?_, by decide, by decide⟩
  rw [ContextFreeGrammar.mem_language_iff]
  have hp1 : leftRecCFG.Produces [.nonterminal ()] [.nonterminal (), .terminal 'a'] :=
    ⟨⟨(), [.nonterminal (), .terminal 'a']⟩,
      List.mem_toFinset.mpr (by simp [leftRecRuleList]), ContextFreeRule.Rewrites.input_output⟩
  have hp2 : leftRecCFG.Produces [.nonterminal ()] [.terminal 'b'] :=
    ⟨⟨(), [.terminal 'b']⟩,
      List.mem_toFinset.mpr (by simp [leftRecRuleList]), ContextFreeRule.Rewrites.input_output⟩
  exact hp1.single.trans (hp2.single.append_right [.terminal 'a'])

end Counterexamples

end Papers.arxiv_2205_04600

end
