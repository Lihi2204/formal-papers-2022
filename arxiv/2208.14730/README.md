# Quasi-deterministic $5' \to 3'$ Watson-Crick Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Benedek Nagy, *"Quasi-deterministic $5' \to 3'$ Watson-Crick Automata"* (`arXiv:2208.14730`, EPTCS 367, 2022, pp. 137–151), covering all 26 numbered propositions, lemmas, theorems, and corollaries and all 4 examples in `main.tex` inside `namespace Papers.arxiv_2208_14730`.

## Source & Attribution

- **Title**: *Quasi-deterministic 5' -> 3' Watson-Crick Automata*
- **Author(s)**: Benedek Nagy
- **Copyright**: Copyright © 2022 Benedek Nagy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14730 (`arXiv:2208.14730v1`); DOI: https://doi.org/10.4204/EPTCS.367.11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- Conjecture axioms: None.

## Modules

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2208_14730.lean` | Root export module re-exporting all submodules below. |
| `Papers/arxiv_2208_14730/FiniteAutomata.lean` | Finite automata with $\lambda$-transitions (`FiniteAutomaton`, `PartialDFA`), bridges to Mathlib `εNFA` and `DFA`, Section 3 Propositions 1–2, Example 1, Lemma 1, and `qDFALang_eq_regLang`. |
| `Papers/arxiv_2208_14730/Defs.lean` | Sensing $5' \to 3'$ WK automata (`SensingWKAutomaton`), `Step`, `Reaches`, `Trace`, `maxReadLen`, modulo-$\lambda$ equivalence (`LangEquivModEmpty`, `modEmptyClass`), all variants (`N`, `F`, `S`, `1`, `D`, `sD`, `qD`), language classes, Propositions 3–5, Corollary 2, Corollary 8. |
| `Papers/arxiv_2208_14730/LinearLanguages.lean` | Linear context-free grammars over Mathlib's `ContextFreeGrammar` and `linLang_eq_linearContextFree` (`LIN`). |
| `Papers/arxiv_2208_14730/DetToOneLimited.lean` | Self-contained proof of `twoDetLIN_eq_d1Lang` (`2detLIN = D1`), Section 4.3 Theorem 3 (`twoDetLIN_subset_qD1Lang`), and the `D1`/`qD1` single-head characterization. |
| `Papers/arxiv_2208_14730/RegularRelation.lean` | Section 4.2 Proposition 7 (`qDNS ⊆ REG`), Example 4 (`{a^n b^n}`), Proposition 8 (`REG ⊆ qD1`, palindromes), and Lemma 2 (`b^* a b^* ∉ qDF`). |
| `Papers/arxiv_2208_14730/MainSeparations.lean` | Step-indexed `TraceRun` machinery, Example 2 (`L_o ∈ qDN \ 2detLIN`), and Example 3 (`b^* a b^* + b^* ∈ qDF1 \ sD`). |
| `Papers/arxiv_2208_14730/Theorem2Separation.lean` | Theorem 2 and Corollary 1 witness (`{a^n b^n} ∪ {a^n b^{2n}} ∈ LIN \ qD`). |
| `Papers/arxiv_2208_14730/VariantSeparations.lean` | Length-1 property for `qDF1` automata and witnesses for Corollary 3, Propositions 9–12, and Corollary 6. |
| `Papers/arxiv_2208_14730/Hierarchy.lean` | Complete hierarchy assembly (Theorems 1–2, Corollaries 1, 3–7, Propositions 6–13), modulo-$\lambda$ strict inclusions, and binary-alphabet non-vacuity witness `hierarchy_nonvacuous_bool`. |

## Formalized Results

All names live in `namespace Papers.arxiv_2208_14730`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| Sec. 2 (`L166-167`): `LIN` = linear CF languages | `linLang_eq_linearContextFree` |
| Sec. 3, Prop. 1 (`L225-227`): $\lambda$-free qD NFA $\Rightarrow$ det | `FiniteAutomaton.isDeterministic_of_isQuasiDeterministic_of_isLambdaFree` |
| Sec. 3, Prop. 2 (`L236-238`): sD NFA+$\lambda$ $\Rightarrow$ qD | `FiniteAutomaton.isQuasiDeterministic_of_isStateDeterministic` |
| Sec. 3, Ex. 1 (`L249-262`): binary-integer qDFA | `binaryIntAutomaton`, `binaryIntAutomaton_isQuasiDeterministic`, `binaryIntAutomaton_not_isDeterministic`, `binaryIntAutomaton_not_isStateDeterministic` |
| Sec. 3, Lemma 1 (`L268-278`) & `qDFA = REG` | `FiniteAutomaton.quasiDet_state_partition`, `qDFALang_eq_regLang` |
| Sec. 4, Prop. 3 (`L308-310`): det WK $\Rightarrow$ qD WK | `SensingWKAutomaton.isQuasiDeterministic_of_isDeterministic` |
| Sec. 4, Prop. 4 (`L315-317`): sD WK $\Rightarrow$ qD WK | `SensingWKAutomaton.isQuasiDeterministic_of_isStateDeterministic` |
| Sec. 4, Ex. 2 (`L327-343`): $L_o \in L(\mathrm{qDN}) \setminus \mathrm{2detLIN}$ | `langLo_mem_qDNLang`, `langLo_not_mem_twoDetLIN_modEmpty`, `langLo_not_mem_twoDetLIN` |
| Sec. 4, Ex. 3 (`L345-355`): $b^*ab^* + b^* \in L(\mathrm{qDF1}) \setminus L(\mathrm{sD})$ | `langBabOrB_isRegular`, `langBabOrB_mem_qDF1Lang`, `langBabOrB_not_mem_sDLang_modEmpty`, `langBabOrB_not_mem_sDLang` |
| Sec. 4, Thm. 1 (`L359-363`): $\mathrm{2detLIN} \subsetneq L(\mathrm{qD})$, $L(\mathrm{sD}) \subsetneq L(\mathrm{qD})$ | `twoDetLIN_ssubset_qDLang`, `sDLang_ssubset_qDLang` (and `modEmptyClass_*` forms) |
| Sec. 4, Thm. 2 (`L372-376`): $L(\mathrm{qD}) \subsetneq \mathrm{LIN}$ | `qDLang_ssubset_linLang`, `qDLang_ssubset_linearContextFree`, `modEmptyClass_qDLang_ssubset_linLang` |
| Sec. 4, Cor. 1 (`L408-411`): $L(\mathrm{qD})$ not closed under union | `qDLang_not_closed_under_union`, `qDLang_not_closed_under_union_modEmpty` |
| Sec. 4.1, Prop. 5 (`L431-433`): stateless WK $\Rightarrow$ qD WK | `SensingWKAutomaton.isQuasiDeterministic_of_isStateless` |
| Sec. 4.1, Cor. 2 (`L440-446`): `N = qDN`, `NS = qDNS`, `N1 = qDN1` | `SensingWKAutomaton.isStateless_iff_isQDN`, `SensingWKAutomaton.isNS_iff_isQDNS`, `SensingWKAutomaton.isN1_iff_isQDN1`, `nLang_eq_qDNLang`, `nsLang_eq_qDNSLang`, `n1Lang_eq_qDN1Lang` |
| Sec. 4.1, Cor. 3 (`L450-456`): $L(\mathrm{qDN1}) \subsetneq L(\mathrm{qDNS}) \subsetneq L(\mathrm{qDN})$ | `qDN1Lang_ssubset_qDNSLang`, `qDNSLang_ssubset_qDNLang` |
| Sec. 4.1, Prop. 6 (`L463-467`): $L(\mathrm{qDN}) \subsetneq L(\mathrm{qD})$ | `qDNLang_ssubset_qDLang` |
| Sec. 4.2, Prop. 7 (`L476-478`): $L(\mathrm{qDNS}) \subsetneq \mathrm{REG}$ | `qDNS_language_eq_kstar_mul_kstar`, `qDNSLang_subset_regLang`, `qDNSLang_ssubset_regLang` |
| Sec. 4.2, Ex. 4 (`L488-491`): $\{a^n b^n\} \in L(\mathrm{qDN}) \setminus \mathrm{REG}$ | `langAnBn_mem_qDNLang`, `langAnBn_not_isRegular_modEmpty`, `langAnBn_not_mem_regLang` |
| Sec. 4.2, Cor. 4 (`L493-495`): $L(\mathrm{qDN})$ and $\mathrm{REG}$ incomparable | `qDNLang_incomparable_regLang` |
| Sec. 4.2, Prop. 8 (`L500-502`): $\mathrm{REG} \subsetneq L(\mathrm{qD1})$ | `regLang_subset_qD1Lang`, `langPalindromes_mem_qDF1Lang`, `langPalindromes_not_isRegular_modEmpty`, `regLang_ssubset_qD1Lang` |
| Sec. 4.2, Lemma 2 (`L518-520`): $b^* a b^* \notin L(\mathrm{qDF})$ | `langBab_not_mem_qDFLang_modEmpty`, `langBab_not_mem_qDFLang` |
| Sec. 4.2, Cor. 5 (`L530-536`): `qDF`, `qDFS`, `qDF1` incomparable with `REG` | `qDFLang_incomparable_regLang`, `qDFSLang_incomparable_regLang`, `qDF1Lang_incomparable_regLang` |
| Sec. 4.3, Prop. 9 (`L545-548`): $L(\mathrm{qDN1}) \subsetneq L(\mathrm{qDF1})$ | `langBaStarOrAStar_mem_qDF1Lang`, `langBaStarOrAStar_not_mem_qDNLang_modEmpty`, `qDN1Lang_ssubset_qDF1Lang` |
| Sec. 4.3, Prop. 10 (`L560-563`): $L(\mathrm{qDF1}) \subsetneq L(\mathrm{qDFS})$ | `exists_length_one_of_isAllFinal_isOneLimited`, `langEvenAnBn_mem_qDFSLang`, `langEvenAnBn_not_mem_qDF1Lang_modEmpty`, `qDF1Lang_ssubset_qDFSLang` |
| Sec. 4.3, Cor. 6 (`L575-578`): $L(\mathrm{qDF1})$ and $L(\mathrm{qDN})$ incomparable | `langAnBn_not_mem_qDF1Lang_modEmpty`, `qDF1Lang_incomparable_qDNLang` |
| Sec. 4.3, Cor. 7 (`L583-586`): $L(\mathrm{qDF1}) \subsetneq L(\mathrm{qD1})$ | `qDF1Lang_ssubset_qD1Lang` |
| Sec. 4.3, Prop. 11 (`L588-594`): $L(\mathrm{qDNS}) \subsetneq L(\mathrm{qDFS})$, $L(\mathrm{qDN}) \subsetneq L(\mathrm{qDF})$ | `qDNSLang_ssubset_qDFSLang`, `qDNLang_ssubset_qDFLang` |
| Sec. 4.3, Prop. 12 (`L603-606`): $L(\mathrm{qDFS}) \subsetneq L(\mathrm{qDF})$ | `langAaaAbStarBbbOrNil_mem_qDFLang`, `langAaaAbStarBbb_not_mem_qDFSLang_modEmpty`, `qDFSLang_ssubset_qDFLang`, `modEmptyClass_qDFSLang_ssubset_qDFLang` |
| Sec. 4.3, Cor. 8 (`L619-622`): $L(\mathrm{qD1}) \subseteq L(\mathrm{qDS})$ | `qD1Lang_subset_qDSLang` |
| Sec. 4.3, Prop. 13 (`L627-630`): $L(\mathrm{qDFS}) \subsetneq L(\mathrm{qDS})$ | `langBab_mem_qD1Lang`, `qDFSLang_ssubset_qDSLang` |
| Sec. 4.3, Thm. 3 (`L643-646`) & `D1`/`qD1` remark (`L653-654`) | `twoDetLIN_eq_d1Lang`, `twoDetLIN_subset_qD1Lang`, `SensingWKAutomaton.isDeterministic_iff_singleHead_of_isOneLimited` |

## Upstream Dependencies

- **Mathlib**: `Mathlib.Computability.Language` (`Language`), `Mathlib.Computability.DFA` (`DFA`, `Language.IsRegular`, `DFA.pumping_lemma`), `Mathlib.Computability.NFA`, `Mathlib.Computability.EpsilonNFA` (`εNFA`), `Mathlib.Computability.ContextFreeGrammar` (`ContextFreeGrammar`, `ContextFreeRule`).
- **Cslib**: `Cslib.Computability.Languages.RegularLanguage` (`Cslib.Language.IsRegular.{zero, one, char, add, mul, kstar}`).

## Scope & Implementation Notes

- **Exact vs. modulo-$\lambda$ equality (`main.tex:165`)**: Every class inclusion is proved under exact language equality (`L(A) = L`), and every non-membership witness is proved in the stronger modulo-$\lambda$ form (`L ∉ modEmptyClass 𝒞`), which entails exact non-membership. For Proposition 12 (`main.tex:611`), the 2-state all-final automaton accepts $\{\lambda\} \cup aaa(ab)^*bbb$ (`langAaaAbStarBbbOrNil`), which coincides with $aaa(ab)^*bbb$ modulo $\lambda$ and witnesses both `qDFSLang T ⊂ qDFLang T` and `modEmptyClass (qDFSLang T) ⊂ modEmptyClass (qDFLang T)`.
- **Alphabet hypotheses**: Automaton-level results and structural inclusions hold for any alphabet `T : Type u`. The embedding `regLang_subset_qD1Lang` (Proposition 8) takes `[Finite T]` so that the total transition function of Mathlib's `DFA` yields a finite-support sensing WK transition table. Two-symbol separation theorems take `[Nontrivial T]` (and unary witnesses take `[Nonempty T]`); `hierarchy_nonvacuous_bool` witnesses joint non-vacuity on `Bool`.
- **Self-contained proof of Theorem 3**: The cited theorem $\mathrm{2detLIN} = L(\mathrm{D1})$ (Nagy–Parchami, *Acta Informatica* 58, 2021) is proved from scratch in `DetToOneLimited.lean` (`twoDetLIN_eq_d1Lang`) under standard Lean axioms.
- **Proof-level details**: In Proposition 9 (`main.tex:554`), the 2-state `qDF1` automaton for $ba^* + a^*$ transitions `{p} = δ(q, λ, b)` (rather than the printed `{q} = δ(q, λ, b)`, which would leave `p` unreachable). In Proposition 12 (`main.tex:615`), the non-membership proof in `qDFS` uses index-parity comparisons on $aaa(ab)^n bbb$ for $2n + 6 > \mathrm{maxReadLen}$, handling arbitrary prefix/suffix transitions from the initial state.
