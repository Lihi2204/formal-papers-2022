# Removing Qualified Names in Modular Languages (`arXiv:2210.03413`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Keehang Kwon and Daeseong Kang, *"Removing Qualified Names in Modular Languages"* (`arXiv:2210.03413`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Removing Qualified Names in Modular Languages*
- **Author(s)**: Keehang Kwon, Daeseong Kang
- **Copyright**: Copyright © 2022 Keehang Kwon, Daeseong Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03413 (`arXiv:2210.03413v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2210_03413` and are re-exported by `Papers/arxiv_2210_03413.lean`, reusing `Cslib.Foundations.Syntax.Context` (`Cslib.HasContext`) and `Cslib.Foundations.Syntax.HasSubstitution` (`Cslib.HasSubstitution`):

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2210_03413/Syntax.lean` | Abstract syntax (`Term`, `Val`, `Expr`, `Decl`), one-hole declaration contexts (`DeclCtx`), module environments (`ModEnv`), shadowing-respecting substitution, and parameter matching (`MatchesParams`). |
| `Papers/arxiv_2210_03413/Semantics.lean` | Definition 1 (`Bc`, `Eval`, `EvalArgs` for Rules 1–11), mutual induction principle, inversion theorems, monotonicity, conjunction algebra, pure-DI currying, two-phase preprocessing soundness, failure semantics, and core determinism. |
| `Papers/arxiv_2210_03413/ModuleWeakening.lean` | Consequence admissibility (`eval_of_subsumed`), soundness of module weakening relative to full MI import, declaration-footprint bounds (`defCount`), non-interference / determinism preservation, and exact query adequacy (`eval_modQuery_var_iff`). |
| `Papers/arxiv_2210_03413/QualifiedNames.lean` | Qualified-name language (`QExpr`, `QDecl`, `QEval`) with `m.f(E₁,…,Eₙ)` calls, compilation (`compileExpr`, `compileDecl`, `compileModEnv`) into unqualified DI/MQ syntax, and exact equivalence (`removeQualified_iff`). |
| `Papers/arxiv_2210_03413/Examples.lean` | Section 1 Fibonacci query, Section 3 Fibonacci/Prime DI+MI and DI+MQ examples, memory-footprint comparison, nested module queries, dependent-query and scope-isolation separations, failure witnesses, and joint non-vacuity witnesses. |

## Source-to-Lean Correspondence (`arXiv:2210.03413`, `main.tex`)

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2210_03413` | Summary |
| :--- | :--- | :--- |
| Abstract & §1: MI `/m` & MQ `(f(t₁,…,tₙ)=V)^{/m}` (`L322–398`) | `Decl.modImport`, `Decl.modQuery`, `eval_modQuery_var_iff`, `eval_app_terms_vars_eq_nil` | Exact syntax, query adequacy, and automatic groundness/freshness of derivable query arguments. |
| §1 Query example `(fib(3)=V)^{/mf}` (`L394–398`) | `example_sec1_fib_query` | Evaluates `(fib(3) = v)^{/mf} → v` to `2` via `/mf`. |
| §2 DI expressions `D → E` & preprocessing (`L411–422`, `L503–507`) | `Expr.imp`, `PreprocessDecl`, `EvalTwoPhase`, `evalTwoPhase_sound` | Soundness of two-phase MI/MQ preprocessing into Definition 1. |
| §3 Modules `/mf`, `/mp` & Example 1 DI+MI (`L433–463`) | `fibMod`, `primeMod`, `mwMIMod`, `example_sec3_primefib_MI_3`, `example_sec3_primefib_MI_6` | Recursive Fibonacci and trial-division primality; `primefib(3) = true`, `primefib(6) = false`. |
| §3 Example 2 DI+MQ & footprint savings (`L465–477`, `L327–328`) | `mwMQMod`, `example_sec3_primefib_MQ_3`, `example_sec3_primefib_MQ_6`, `example_sec3_footprint_savings`, `moduleWeakening_defCount_lt_import` | Module weakening adds only `fib(3)=2` and `prime(2)=true` (`3 < 23` definitions) while preserving evaluation. |
| §4 Grammar of `E` and `D` (`L486–498`) | `Term`, `Val`, `Expr`, `Decl`, `DeclCtx`, `ModEnv` | Universe-polymorphic abstract syntax and one-hole declaration contexts. |
| §4 Definition 1 (, Rules 1–11, `L535–598`) | `Bc`, `Eval`, `EvalArgs`, `eval_app_const_iff_bc`, `eval_app_iff`, `bc_iff` | Exact 11-rule mutually inductive operational semantics and complete inversions. |
| §4 Nested queries (`L600`) & failure (`L602`) | `example_sec4_nested_module_query`, `not_eval_app_of_not_defined`, `not_eval_modQuery_var_of_none`, `example_sec4_undef_fun_fails`, `example_sec4_undef_mod_fails` | Queried modules can themselves query other modules; missing definitions/modules have no derivation. |
| Module weakening soundness & isolation (Abstract & §1–§4) | `eval_of_subsumed`, `moduleWeakening_sound`, `moduleWeakening_imp_sound`, `moduleWeakening_chain_sound`, `eval_deterministic_conj_modQuery`, `example_mi_name_clash_ambiguous`, `example_mq_isolation_unique` | Every MQ derivation is sound under MI, and MQ avoids internal helper name collisions. |
| Removing qualified names `m.f` (Title & §1 `L345–355`) | `QExpr`, `QEval`, `compileExpr`, `removeQualified_iff`, `mi_eliminates_qualified_call`, `example_removed_qualified_primefib_3` | Exact semantic preservation (`↔`) compiling arbitrary nested qualified calls into DI + MQ. |

## Implementation Notes

- **One-hole declaration contexts (`DeclCtx`) in Rules (10)–(11)**: Definition 1 writes `D₁ ∧ /m ∧ D₂ → E` and `D₁ ∧ (f(t₁,…,tₙ) = v)^m ∧ D₂ → E` (`main.tex:587-595`), while Section 3 uses standalone imports `/mf → …` (`L457`) and standalone queries `(fib(n) = v)^{/mf} → …` (`L470`). Formalizing the context via `DeclCtx` (`Cslib.HasContext`) uniformly captures both empty and non-empty surrounding conjunctions (`Eval.modImport_single`, `Eval.modImport_mid`, `Eval.modQuery_single`, `Eval.modQuery_mid`).
- **Evaluation values (`Val`) and `⊤`**: Rules (5)–(6) evaluate both `⊤` and constants `c`, whereas `Term` syntax (`main.tex:496`) admits only constants and variables. Separating `Val` (`const c | top`) from `Term` (`const c | var x`) and defining `substExprVal` to be total on constants and partial only when attempting to substitute `⊤` into a `Term` argument preserves exact syntactic well-formedness.
- **Section 3 Example 1 parameter variable**: In `main.tex:456-457`, the head of `primefib` is printed as `primefib(X)` while its body refers to `n` (`prime(fib(n))`); `mwMIMod` aligns the parameter and body variable consistently (`ExVar.vn`), matching Example 2 (`main.tex:470-471`).
- **Dependent queries require nested `→`**: Because Rule (11) substitutes `w` for `v` into `E` rather than into sibling conjuncts `D₂`, sequential queries such as Example 2 must nest `→` (`example_sec4_nested_mq_succeeds`) rather than conjoining them with `∧` (`example_sec4_conj_mq_fails`).
