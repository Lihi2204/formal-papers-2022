# Decoupled Fitness Criteria for Reactive Systems (`arXiv:2212.12455`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, lemmas, theorems, corollaries, and
self-contained worked examples in Derek Egolf and Stavros Tripakis, *Decoupled Fitness Criteria
for Reactive Systems* (`arXiv:2212.12455`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Decoupled Fitness Criteria for Reactive Systems*
- **Author(s)**: Derek Egolf, Stavros Tripakis
- **Copyright**: Copyright © 2022 Derek Egolf, Stavros Tripakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12455 (`arXiv:2212.12455v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, theorem, corollary, problem statement, and
self-contained worked example in `main.tex` is formalized and
proved under standard Lean axioms. The empirical case-study protocol automata whose diagrams were
omitted from the arXiv LaTeX source (Figure 1, 2PC transaction managers, and ABP senders/receivers)
and the Python/Mathematica numerical benchmark tables in Section 5 are not formalized; the
parametric interval-count DFA of Section 5.1 (`intervalCountDFA` / `sendAckDFA`) and its explicit
send-ack example are formalized.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2212_12455.Framework` | Multisets, abstract system denotations, extended fitness codomain `ℝ≥0 ∪ {∞, ⊥}`, comparison relations, fitness-optimality, concrete aggregates, conditional representations, and Lemma 1 (`thm_avg_agg_cond_comp_separable`). |
| `Papers.arxiv_2212_12455.Syntactic` | Finite LTS path relation and denotation (`Cslib.Automata.NA`, `Cslib.LTS.Execution`), DFA counting fitness functions (`Cslib.Automata.DA.FinAcc`), compatibility, Lemma 2 (`thm_rate_sat_pred`), non-compatibility witness, and Problem 1 (`prob_`). |
| `Papers.arxiv_2212_12455.MatrixReduction` | Synchronous product `M \| f_i` (`Cslib.Automata.NA.FinAcc`), matrices `D`, `A`, `ξ`, initial vector `v` (block-indexed and `Fin (2N + 1)`-indexed), Lemmas 3–4 (`lemma:beta-D`, `lemma:alpha-AD`), Theorem 1 (`thm:main-correctness`), and Corollary 1 (`cor:main-correctness`). |
| `Papers.arxiv_2212_12455.Examples` | Worked examples from Sections 2, 3.1, 3.2, 4.1, 4.2, 5.1, Appendix A.1, and Appendix A.3; exact closed form and golden-ratio limit `2 / (1 + √5)` for the Section 4.1–4.2 toy product; oscillating system with score `⊥`; formalization-note witnesses; and non-degenerate witness for Corollary 1. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2212_12455`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Multiset restriction, image, `sum(X, i)` (Sec. 2, L319–346) | `multisetRestrict`, `count_map_eq_card_multisetRestrict`, `multisetCoordSum`, `multisetCoordSum_eq_sum_toFinset` |
| Def. Abstract Denotation & System (Sec. 2, L354–367) | `AbstractDenotation`, `IsAbstractSystem`, `isAbstractSystem_iff_count` |
| Example `ex:two-systems` (Sec. 2, L372–384) | `twoSys1`, `twoSys2`, `isAbstractSystem_twoSys1`, `isAbstractSystem_twoSys2` |
| Def. `def:income-rate` & Ex. `ex:income-rate` (Sec. 3.1, L413–425) | `DollarSym`, `countDollar`, `rateDollar`, `example_incomeRate_twoSys1`, `example_incomeRate_twoSys2` |
| Def. `def:avg-rate` & Ex. `ex:avg-rate` (Sec. 3.1, L431–454) | `avgRate`, `avgRateAgg`, `example_avgRate_multiplicity`, `example_avgRate_twoSys1`, `example_avgRate_twoSys2` |
| Def. `def:max-rate` & Ex. (Sec. 3.1, L457–465) | `maxRate`, `maxRate_eq_iff`, `example_maxRate` |
| Def. Lexicographic & Ex. `ex:lex-rate` (Sec. 3.1, L468–485) | `lexAvgMaxAgg`, `lexGeComp`, `example_lexRate` |
| Def. `def_fitnessscore` & Eq. `def:cleq-form` (Sec. 3.1, L490–541) | `FitnessVal`, `seqLimit`, `seqLimitVec`, `fitnessScore`, `ComparisonRel`, `realGeComp`, `example_fitnessScore_twoSys1`, `example_fitnessScore_twoSys2`, `example_prefer_twoSys1_over_twoSys2` |
| Def. Finite LTS & Denotation (Sec. 3.2, L562–590) | `Cslib.Automata.NA`, `ltsPathRel`, `LtsRun`, `ltsDenotation`, `count_ltsDenotation_eq_card_paths`, `isAbstractSystem_ltsDenotation` |
| Def. DFA & Counting Fitness (Sec. 3.2, L597–616) | `Cslib.Automata.DA.FinAcc`, `dfaRunStates`, `dfaFitness`, `dfaTupleFitness` |
| Ex. `ex_rate_DFA` & App. A.3 (L625–631, L1205–1217) | `dollarCountDFA`, `wordLengthDFA`, `rateDFAs`, `dfaTupleFitness_rateDFAs`, `example_rateDFA_appendix` |
| Def. `defcondcomposep` (Sec. 2 & 3.2, L306, L635, L643–656) | `ScalarArithExpr`, `IsScalarArithFunc`, `IsFaithfulRepr`, `IsConditionalRepr`, `IsCompatible` |
| Lemma 1 (`thm_avg_agg_cond_comp_separable`, L659–667) | `psiRate`, `avgRate_eq_coordSum_div`, `isConditionalRepr_avgRate` |
| Lemma 2 (`thm_rate_sat_pred`, L668–672) | `psiRate_map_rateDollar_ltsDenotation`, `isCompatible_rateDollar_avgRate` |
| Non-compatible `(#_$, #_0)` remark (Sec. 3.2, L685–686) | `rateDollarPerZero`, `not_isCompatible_rateDollarPerZero` |
| Problem 1 (`prob_`, Sec. 3.2, L696–705) | `FitnessEvaluationInstance` |
| Product `M \| f_i`, `D`, `A`, `ξ`, `v` (Sec. 4.1, L714, L883–931) | `ltsDfaProduct`, `betaVec`, `alphaVec`, `alphaTotal`, `predecessorMatrix`, `acceptingMatrix`, `recurrenceMatrix`, `recurrenceInitVec`, `recurrenceMatrixFin`, `recurrenceInitVecFin` |
| Lemma 3 (`lemma:beta-D`, App. A.4, L1223–1259) | `betaVec_succ_eq_mulVec` |
| Lemma 4 (`lemma:alpha-AD`, App. A.4, L1261–1267) | `alphaVec_succ_eq_mulVec` |
| Theorem 1 (`thm:main-correctness`, Sec. 4.1, L937–946) | `recurrenceMatrix_pow_succ_mulVec`, `recurrenceMatrix_pow_succ_mulVec_zero_eq_coordSum`, `recurrenceMatrixFin_pow_succ_mulVec_zero` |
| Corollary 1 (`cor:main-correctness`, Sec. 4.1, L948–954) | `fitnessScore_eq_limit_recurrenceMatrix`, `fitnessScore_eq_limit_recurrenceMatrixFin` |
| Toy product `P_1` & symbolic limit (Sec. 4.1–4.2, L747–865, L960–982) | `toyProd`, `toyProd_recurrenceMatrixFin_eq`, `toyProd_recurrenceInitVecFin_eq`, `example_toyProd_values`, `toyG1_closed_form`, `tendsto_toyG1_ratio` |
| Case Study #1 send-ack DFA (Sec. 5.1, L1040–1060) | `ProtoSym`, `intervalCountDFA`, `sendAckDFA`, `example_sendAck_count` |
| Example `ex:osc-fitness` (App. A.1, L1163–1184) | `oscBlock`, `oscHalf`, `oscWord`, `oscSystem`, `isAbstractSystem_oscSystem`, `oscSystem_fitnessScore_bot` |
| Def. `def:optimality` (App. A.2, L1193–1197) | `IsFitnessOptimal` |

## Formalization Notes

All core lemmas, Theorem 1, and Corollary 1 hold exactly as stated in `arXiv:2212.12455`. During
formalization of the Section 4 worked example (`toyProd`), two minor typographical discrepancies
were noted in the compiled LaTeX source (`main.tex`,
`arXiv:2212.12455`):

1. **Printed numeric initial vector `v_1` (Section 4.1, `main.tex:846–853`):** The symbolic
   equation lists `v_1 = (α_∅, α_0^{s_0}, α_0^{s_1}, β_0^{s_0}, β_0^{s_1})^T`, which evaluates by
   Equations (2)–(6) (`main.tex:768–785`) and the general extraction rules (`main.tex:926–930`) to
   `[0, 0, 0, 1, 0]^T` (`toyProd_recurrenceInitVecFin_eq`). The adjacent numeric display
   (`main.tex:851–853`) prints `[0, 0, 1, 0, 0]^T`, shifting the `1` into the `α_0^{s_1}` entry.
   As witnessed by `Papers.arxiv_2212_12455.toyInitVec_printed_counterexample`, multiplying
   `ξ_1` by the printed vector `[0, 0, 1, 0, 0]^T` yields `(ξ_1 v_printed)_0 = 1 ≠ 0 = α_0`,
   whereas `v_1 = [0, 0, 0, 1, 0]^T` satisfies Theorem 1 for every `n ≥ 0`.
2. **Overall sign of the closed-form expression for `g_1(n)` (Section 4.2, `main.tex:970–976`):**
   With `c_1 = 1 + √5` and `k_1 = 1 - √5`, the displayed closed-form expression
   `toyPrintedClosedForm n` equals `-g_1(n)` for every `n ∈ ℕ` (for example, evaluating to `-1`
   rather than `1` at `n = 1`), as witnessed by
   `Papers.arxiv_2212_12455.toyClosedForm_printed_neg`. Because the opposite sign cancels in
   the ratio `g_1(n) / g_1(n + 1)`, the claimed limit `2 / (1 + √5)` (`main.tex:980`) is
   unaffected and proved in `Papers.arxiv_2212_12455.tendsto_toyG1_ratio`.
