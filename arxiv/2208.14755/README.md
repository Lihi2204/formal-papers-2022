# Python Type Hints are Turing Complete (`arXiv:2208.14755`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ori Roth, *Python Type Hints are Turing Complete* (`arXiv:2208.14755`,
2022), proving that nominal subtyping with declaration-site variance and expansively recursive
inheritance—as permitted by Python PEP 484 type hints—is undecidable and Turing complete via a
real-time (`O(1)` subtyping deductions per Turing machine step) reduction from the Halting Problem.

All mathematical results in Sections 1–4 of `arXiv:2208.14755` are formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section
4's empirical Mypy call-stack-size measurements (`figure:Turing:graphs`) are experimental
benchmarks outside formal proof; the underlying palindrome Turing machine and the real-time
deduction complexity bound (`≤ 8` deductions per TM transition) are formally verified.

## Source & Attribution

- **Title**: *Python Type Hints are Turing Complete*
- **Author(s)**: Ori Roth
- **Copyright**: Copyright © 2022 Ori Roth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14755 (`arXiv:2208.14755v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Modules

All declarations live in `namespace Papers.arxiv_2208_14755` and are re-exported by
[`Papers/arxiv_2208_14755.lean`](Papers/arxiv_2208_14755/). Upstream computability machinery is
reused directly from Mathlib (`Mathlib.Computability.TuringMachine.PostTuringMachine`,
`Mathlib.Computability.Halting`, `Mathlib.Computability.Reduce`) and `CslibFrontier`
(`CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal`).

| Module | Role |
| :--- | :--- |
| [`NominalSubtyping.lean`](Papers/arxiv_2208_14755/NominalSubtyping.lean) | PEP 484 nominal class tables, variance validity (`IsPythonValid`), expansively recursive inheritance (`IsExpansive`), subtyping relations (`AlgSubAny`, `AlgSubBot`, `AlgSubPure`, `DeclSub`, `DeclSubPure`), cut elimination (`declSub_iff_algSubBot`, `declSubPure_iff_algSubPure`), and `Primcodable` encodings. |
| [`InfiniteSubtyping.lean`](Papers/arxiv_2208_14755/InfiniteSubtyping.lean) | Section 1.1 introductory subtyping examples and Section 2 Listing 1 (`lst:infinite:subtyping`) infinite subtyping cycle, expansiveness, and non-subtyping proofs. |
| [`TuringMachine.lean`](Papers/arxiv_2208_14755/TuringMachine.lean) | Roth's Turing machine model (`RothTM`), oriented half-tape configuration semantics (`RothTM.OrientedCfg`), and faithful simulation of Mathlib's `Turing.TM0.Machine` (`RothTM.ofTM0`, `RothTM.tm0_eval_dom_iff_accepts`). |
| [`RealTimeTable.lean`](Papers/arxiv_2208_14755/RealTimeTable.lean) | Section 3 Table 1 (`table:new:encoding`) 20-rule real-time subtyping class hierarchy `Δ_M`, Equation (2) (`eq:new:initial:query`), wildcard-free acceptance variant, and PEP 484 validity proofs. |
| [`RealTimeSimulation.lean`](Papers/arxiv_2208_14755/RealTimeSimulation.lean) | Cases I–IV forward simulation (`3`, `7`, or `8` deductions per step), forced-step backward soundness inversion, exact acceptance equivalences (`AlgSubAny`, `AlgSubBot`, `DeclSub`, `AlgSubPure`, `DeclSubPure`), and real-time deduction bounds (`3t + 3 ≤ n ≤ 8t + 3` and wildcard-free `≤ 11t + 3|w| + 1`). |
| [`Undecidability.lean`](Papers/arxiv_2208_14755/Undecidability.lean) | Expansiveness of `Δ_M`, fixed universal class tables `universalClassTable` and `universalPureClassTable`, primitive recursive many-one reductions (`≤₀`) from `ComputablePred.halting_problem`, and undecidability theorems. |
| [`Witnesses.lean`](Papers/arxiv_2208_14755/Witnesses.lean) | Concrete Section 4 palindrome Turing machine over `{a, b}` (`palindromeTM`), verified accepting and rejecting runs, real-time deduction bounds, and positive/negative joint non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Lean Declaration(s) (in `Papers.arxiv_2208_14755`) |
| :--- | :--- |
| §1.1 Nominal subtyping with variance & examples (lines 146–191) | `Variance`, `ClassTable`, `ClassTable.IsPythonValid`, `ClassTable.IsExpansive`, `introTable_isPythonValid`, `str_subtype_object`, `not_object_subtype_str`, `box_object_subtype_box_int` |
| §2 Listing 1 (`lst:infinite:subtyping`, lines 297–304) | `infiniteSubtypingTable`, `infiniteSubtypingTable_isPythonValid`, `infiniteSubtypingTable_isExpansive`, `listing1_four_step_cycle`, `listing1_infinite_loop`, `not_algSubAny_listing1`, `not_declSub_listing1` |
| §3 Turing machine definition (lines 326–331) | `RothTM`, `RothTM.step`, `RothTM.AcceptsIn`, `RothTM.Accepts`, `RothTM.RejectsIn`, `RothTM.ofTM0`, `RothTM.tm0_eval_dom_iff_accepts` |
| §3 Table 1 (`table:new:encoding`, lines 344–365) & Eq. (2) (`eq:new:initial:query`, lines 373–377) | `RTClass`, `encodeHalf`, `rtInitialQuery`, `rtClassTable`, `rtClassTable_isPythonValid`, `rtClassTableOfMode_isExpansive` |
| §3 Cases I–IV & acceptance/rejection (lines 396–468) | `rt_caseI_steps`, `rt_caseII_steps`, `rt_caseIII_steps`, `rt_caseIV_steps`, `rt_accept_wildcard_steps`, `rt_step_complete`, `rt_step_sound`, `rt_realtime_bound`, `rt_accepts_iff_algSubAny`, `rt_accepts_iff_algSubBot`, `rt_accepts_iff_declSub`, `rt_rejectsIn_not_algSubAny_of` |
| §3 Wildcard-free (`Any`-free) variant (lines 470–472) | `HaltMode.pure`, `rtPureClassTable`, `rtPureClassTable_isPythonValid`, `rt_pure_acceptsIn_steps`, `rt_pure_accepts_iff_algSubPure`, `rt_pure_accepts_iff_declSubPure` |
| §2 & §3 Undecidability / Turing completeness (`section:python`, `section:real`) | `PythonSubtypingHolds`, `PythonDeclSubtypingHolds`, `PurePythonSubtypingHolds`, `PurePythonDeclSubtypingHolds`, `halting_manyOneReducible_pythonSubtyping`, `not_computablePred_pythonSubtyping`, `not_computablePred_pythonDeclSubtyping`, `not_computablePred_purePythonSubtyping`, `not_computablePred_purePythonDeclSubtyping`, `not_computablePred_fixedTable_algSubAny`, `not_computablePred_fixedTable_declSub`, `not_computablePred_fixedTable_algSubPure`, `not_computablePred_fixedTable_declSubPure` |
| §4 Palindrome TM & concrete witnesses (lines 486–487) | `palindromeTM`, `palindromeTM_acceptsIn_nil`, `palindromeTM_acceptsIn_a`, `palindromeTM_acceptsIn_aba`, `palindromeTM_acceptsIn_abba`, `palindromeTM_rejectsIn_ab`, `palindromeTM_rejectsIn_ba`, `palindrome_aba_realtime_steps`, `palindrome_abba_realtime_steps`, `palindromeProgram_aba_holds`, `palindromeProgram_ab_not_holds`, `universal_holds_on_zero`, `universal_not_holds_on_diverge` |
