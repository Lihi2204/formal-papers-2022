# Parsing Expression GLL (`arXiv:2205.04600v1`)

Lean 4 (`v4.36.0`) formalization of *Parsing Expression GLL* by Aaron Moss, Brynn Harrington, and
Emily Hoppe. All declarations reside in `namespace Papers.arxiv_2205_04600` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Parsing Expression GLL*
- **Author(s)**: Aaron Moss, Brynn Harrington, Emily Hoppe
- **Copyright**: Copyright © 2022 Aaron Moss, Brynn Harrington, Emily Hoppe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04600v1 (`arXiv:2205.04600v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The paper introduces **PEGLL**, a GLL-style generalized top-down parsing algorithm extended with
a failure-tracking Call-Return Forest (**FailCRF**) and Binary Subtree Representation (**BSR**)
output, designed to parse both Parsing Expression Grammars (**PEGs**) and non-left-recursive
Context-Free Grammars (**CFGs**) with multi-token regular-expression lexing and PEG syntactic
sugar. All formalizations build directly on Mathlib's `ContextFreeGrammar`, `Language`, and
`RegularExpression` carriers.

| Module | Paper Section / Figures | Main Formalized Content |
| :--- | :--- | :--- |
| `PEG.lean` | Sec. 2 (Fig. 1), Sec. 4.2 (Fig. 10) | Core `PExpr`, `PEG`, `PEGEval` (determinism, suffix/drop laws, total `evalFn`), `SugarPExpr` / `SugarEval` / `desugarPEG` (`desugarPEG_eval_iff`, `star_greedy_of_consuming`, `star_eps_no_eval`) |
| `Lexer.lean` | Sec. 4.1 (Fig. 9) | Standalone multi-token `TokenLexer` on Mathlib `RegularExpression`, `listSlice`, `maxExtent`, `tokens`, `charLexer`, and `testSelect` (`testSelect_eq_none_iff`, `testSelect_eq_some_spec`, `testSelect_singleton_terminal`) |
| `BSR.lean` | Sec. 3, Sec. 4 (Figs. 3–6, 11) | `Atom`, `RuleKind`, `PEGLLGrammar`, `Slot`, `BSRElem` (`ValidBounds`, `IsComplete`, `IsPredecessor`, `IsChild`), `ParseTree`/`SeqTree` (`toBSR_validBounds`, `reconstruct_of_bsrClosed`), `toPEG`, `ofCFGRules` (`ofCFGRules_derives_iff_parseTree`, `ofCFGRules_mem_language_iff`) |
| `PEGLL.lean` | Sec. 4 (Figs. 2–8, 11) | Computable FailCRF + descriptor-queue state machine (`addDesc`, `addNt`, `addMatch`, `addFail`, `call`, `rtn`, `processDesc` in the scannerless single-symbol specialization, `stepDesc`, `runFuel`, `extractResult`), semantic API lemmas, monotonicity (`StateLe`), and extraction specs |
| `Termination.lean` | Sec. 3, Sec. 4 (Fig. 2) | Bounded total execution (`run`), `BoundsInv`, `termMeasure`, unconditional termination (`pegll_terminates`), and BSR index bounds (`pegll_bsr_validBounds`) |
| `Closure.lean` | Sec. 4 (Figs. 2, 7, 8) | Fixed-point closure invariants (`AddMatchEffect`, `AddFailEffect`, `DescProcessed`, `CRFClosed`, `pegll_run_closed`) |
| `PEGCorrectness.lean` | Abstract, Sec. 2, Sec. 4 (Figs. 1–9) | `PrefixMatch`, `PurePEGSoundInv`, `pegll_purePEG_sound`, `pegll_purePEG_complete`, `pegll_purePEG_exact`, `pegll_purePEG_total_exact`, `pegll_purePEG_fullLanguage_iff`, `testSelect_charLexer_iff_getElem?` |
| `CFGCorrectness.lean` | Abstract, Sec. 4.3 (Fig. 11), Sec. 6 | `CFGSoundInv`, `pegll_cfg_sound`, `CFGNoLeftRec`, `pegll_cfg_complete`, `pegll_cfg_exact`, `pegll_unordered_choice_complete` |
| `FormalizationNotes.lean` | Sec. 4, Sec. 6 | Concrete intended-domain joint witnesses (`witness_anbncn_purePEG_exact`, `witness_ambigCFG_exact`, `witness_multiToken_overlap`) and compiling counterexamples for the five notes below |

## Paper-to-Lean Traceability

| Paper Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2205_04600.*`) |
| :--- | :--- |
| Abstract (`main.tex:50`) & Sec. 2–4 pure PEG claim | `pegll_purePEG_exact`, `pegll_purePEG_total_exact`, `pegll_purePEG_fullLanguage_iff` |
| Abstract (`main.tex:50`), Sec. 4.3, Sec. 6 (`main.tex:411-413`) CFG claim | `pegll_cfg_sound`, `pegll_cfg_complete`, `pegll_cfg_exact` |
| Sec. 2, Fig. 1 (`main.tex:64-97`) | `PExpr`, `PEG`, `PEGEval`, `PEGEval.deterministic`, `PEGEval.suffix_of_some`, `PEG.evalFn_*` |
| Sec. 3 (`main.tex:99-112`) | `BSRElem`, `BSRElem.ValidBounds`, `BSRElem.IsComplete`, `BSRElem.IsPredecessor`, `BSRElem.IsChild`, `ParseTree.toBSR_validBounds`, `ParseTree.reconstruct_of_bsrClosed` |
| Sec. 4, Fig. 2 (`main.tex:120-140`) | `PEGLLState`, `initState`, `stepDesc`, `runFuel`, `run`, `extractResult`, `pegll_terminates`, `pegll_bsr_validBounds`, `extractResult_eq_some_iff`, `extractResult_eq_none_iff` |
| Sec. 4, Figs. 3–6 (`main.tex:143-217`) | `firstSlot`, `failurePath`, `processDesc`, `pegll_run_closed` |
| Sec. 4, Fig. 7 (`main.tex:219-269`) | `callEnsureNode`, `callAddMatchEdge`, `callAddFailEdge`, `call`, `rtn`, `CRFClosed` |
| Sec. 4, Fig. 8 (`main.tex:271-309`) | `addDesc`, `addNt`, `addMatch`, `addFail`, `isLookaheadBeforeDot`, `isFailureTarget` |
| Sec. 4.1, Fig. 9 (`main.tex:311-330`) | `TokenLexer`, `TokenLexer.maxExtent`, `TokenLexer.tokens`, `charLexer`, `testSelect`, `testSelect_eq_some_spec`, `testSelect_singleton_terminal`, `testSelect_charLexer_iff_getElem?` |
| Sec. 4.2, Fig. 10 (`main.tex:332-349`) | `SugarPExpr`, `SugarPEG`, `SugarEval`, `desugarPEG`, `desugarPEG_eval_iff`, `star_greedy_of_consuming`, `star_eps_no_eval` |
| Sec. 4.3, Fig. 11 (`main.tex:351-386`) | `AltMode`, `passNext`, `pegll_unordered_choice_complete`, `ofCFGRules_mem_language_iff`, `pegll_cfg_exact` |

## Formalization Notes

During formalization of *Parsing Expression GLL* (`arXiv:2205.04600v1`), five concrete
discrepancies or boundary conditions in the pseudocode and prose were identified and verified by
compiling Lean theorems under standard Lean axioms in
`Papers/arxiv_2205_04600/FormalizationNotes.lean`, alongside one architectural scope note on
lexing integration:

1. **BSR destination typo in Figure 6 (`main.tex:201`)**: In the terminal-matching branch of
   Figure 6 (`main.tex:201`), the line reads
   `$R \gets R \cup (X ::= \alpha a \cdot \beta, c_U, c_I, r)$`, inserting a 4-tuple BSR element
   into the descriptor queue $R$ rather than the BSR set $T$ (compare lines 170 and 281). Our
   formalization inserts the 4-tuple into `st.bsr` ($T$) in `processDesc`.

2. **Unfiltered FailCRF child iteration in Figure 7 (`main.tex:259-264`)**: Although the prose at
   `main.tex:220-222` states that FailCRF edges are labeled as match edges or fail edges, the
   pseudocode for `rtn(X, j, h)` in Figure 7 (`main.tex:259-264`) iterates over all children
   `(L, i) ∈ children((X, j))` without filtering by edge label. Under literal unfiltered `rtn`,
   the pure PEG `S ::= A / b, A ::= a` on `"ab"` spuriously follows the fail edge
   `(A, 0) →_f (S ::= · b, 0)` when `A` succeeds at `1`, yielding `some 2` instead of `some 1`
   (`Papers.arxiv_2205_04600.literal_rtn_unfiltered_counterexample`). Filtering `rtn` over
   `matchEdges` for `some h` and `failEdges` for `none` restores exact PEG semantics
   (`pegll_purePEG_exact`).

3. **Negative lookahead handling in Figures 6 and 8 (`main.tex:214, 280-295`)**:
   - In Figure 6 (`main.tex:214`), `!Y` invokes `call(L_f, X ::= α !Y · β, Y, c_U, c_I)`, passing
     failure path `L_f` (whose dot is at position `0`) as the match target `L_m`. Literal Figure 8
     `addMatch` (`main.tex:280-287`) only checks whether a lookahead atom immediately precedes the
     dot, so on `L_f` it inserts a spurious BSR element and advances `c_I` to `h` instead of
     resetting `c_I` to `c_U`. On `S ::= (!A) / b, A ::= a` and `"ab"`, literal `addMatch` returns
     `some 2` instead of `none`
     (`Papers.arxiv_2205_04600.literal_addMatch_notPred_counterexample`).
   - Conversely, when `Y` fails so `!Y` succeeds, `call` invokes `addFail(X ::= α !Y · β, c_U, c_I)`.
     Literal Figure 8 `addFail` (`main.tex:289-295`) enqueues `(L, i, j)` without recording the
     zero-consumption BSR element `(L, i, j, j)` in $T$. On `S ::= !A, A ::= a` and `"b"`, literal
     `addFail` leaves `bsr = []` and `extractResult = none` instead of `some 0`
     (`Papers.arxiv_2205_04600.literal_addFail_notPred_counterexample`).
   - Guarding failure-target slots via `isFailureTarget` in `addMatch` and recording `(L, i, j, j)`
     for lookahead slots in both `addMatch` and `addFail` restores exact equivalence for all pure
     PEGs (`pegll_purePEG_exact`).

4. **Mixed unordered choice inside a sequence under negative lookahead (Section 4.3, Figure 11,
   `main.tex:351-386`)**: Figure 11's `fail`/`pass` alternate duplication is exact for all
   non-left-recursive pure CFGs (`pegll_cfg_exact`) and propagates every alternate match and
   all-alternates failure (`pegll_unordered_choice_complete`). However, when an ambiguous
   unordered nonterminal `Y ::= a | a b` appears inside a sequence of another unordered rule
   `X ::= Y c | d` on `"abc"`, the `"ab"` branch succeeds (`⟨X, 0, some 3⟩ ∈ popped`) while the
   `"a"` branch fails on `'c'` and drives the `X_fail` chain through `'d'` to `.failSlot X`
   (`⟨X, 0, none⟩ ∈ popped`). Wrapping `X` in an outer negative lookahead `S ::= (!X) a` therefore
   matches `"a"` (`extractResult = some 1`) even though `X` matched `"abc"`
   (`Papers.arxiv_2205_04600.unordered_in_seq_spurious_fail_counterexample`).

5. **Left-recursive context-free grammars (Abstract `main.tex:50` vs. Section 6 `main.tex:411-413`)**:
   As the authors note in Section 6 (`main.tex:411-413`), chaining unordered alternates
   sequentially does not handle left-recursive CFGs: for `S → S a | b`, `"ba"` belongs to
   `ContextFreeGrammar.language`, yet PEGLL stalls on the cyclic call `(S, 0)` before exploring
   `| b` and returns `none` (`Papers.arxiv_2205_04600.left_recursive_cfg_stalls_counterexample`).
   Under acyclicity of the nullable-prefix left-corner relation (`CFGNoLeftRec`), PEGLL is exact
   for every Mathlib `ContextFreeGrammar` (`pegll_cfg_exact`).

6. **Scannerless specialization of `processDesc` (Section 4, Figure 5, Section 4.1, Figure 9)**:
   In `Papers/arxiv_2205_04600/PEGLL.lean`, `processDesc` implements the scannerless single-symbol
   specialization of PEGLL—matching terminal atoms directly against the input list (bridged to
   `charLexer` via `testSelect_charLexer_iff_getElem?` in `PEGCorrectness.lean`)—and omits
   Figure 5's `FIRST`-set `testSelect` lookahead pre-check. The general multi-token maximal-munch
   regular-expression lexer (`TokenLexer`, `TokenLexer.maxExtent`, `TokenLexer.tokens`) and
   Figure 9's `testSelect` function are formalized standalone with their full specifications in
   `Papers/arxiv_2205_04600/Lexer.lean` (`testSelect_eq_none_iff`, `testSelect_eq_some_spec`,
   `testSelect_singleton_terminal`).
