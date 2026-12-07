# Formalization of *A Fibonacci analogue of the two's complement numeration system* (`arXiv:2205.02574v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Fibonacci analogue of the two's complement numeration system*
- **Author(s)**: Sébastien Labbé, Jana Lepšová
- **Copyright**: Copyright © 2022 Sébastien Labbé, Jana Lepšová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02574 (`arXiv:2205.02574v5`); DOI: https://doi.org/10.1051/ita/2023007; RAIRO - Theoretical Informatics and Applications 57 (2023) 12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2205.02574v5` inside `namespace Papers.arxiv_2205_02574` (`Papers/arxiv_2205_02574/*.lean`).

Canonical shared types and theorems reused from `Mathlib` and `PaperLib`:
- `PaperLib.Data.Nat.Zeckendorf` (`List.IsZeckendorfRep`, `Nat.zeckendorf`, `Nat.zeckendorfEquiv`, `Nat.zeckendorfOrderIso`, and Fibonacci identities `Nat.fib_add_two_mul_fib_sub_sq`, `Nat.fib_mul_fib_succ_sub`).
- `PaperLib.Computability.Automata.MealyTransducer` (`Computability.SequentialTransducer`, wrapped by `MealyMachine` with terminal extra output $\phi$ and bridged directly via `berstelMealyTransducer` and `quotientBerstelMealyTransducer`).
- `Mathlib.Data.List.Shortlex` (`List.Shortlex (· < ·)` underlying `radixLt` on binary and ternary words).
- `Mathlib.Data.Int.ModEq` (`[ZMOD 2 ^ w.length]` for Equation (1) congruence `valTwoC_modEq_valTwo`).

## Module Architecture

| Module | Contents (`arXiv:2205.02574v5`) |
| --- | --- |
| `Papers/arxiv_2205_02574/Basic.lean` | Shifted Fibonacci numbers `fibSeq` / `fibInt`, Lemma 6.1 (`lem_Fibo_identities`), two's complement `valTwo`, `valTwoC`, `valTwoC_modEq_valTwo`, `twosComplLang`, `valTwoC_bijective`, `repTwoC`, and Section 1 sum example |
| `Papers/arxiv_2205_02574/FibonacciComplement.lean` | Valuations `valF` & `valFc`, Equations (2)–(3) (`eq_valFc_vs_valF`), Lemma 2.1 (`lem_neutral_prefix`), Definition 2.2 (`neutralPrefix`), Definition 2.5 (`padTo`, `pad`), Definition 2.7 (`digitAdd`, `sumF`), Lemma 2.8 (`lem_neutral_prefix_2`), languages `zeckendorfLang`, `fibComplLang`, `berstelStateWords`, and Definition 5.6 orders (`radixLt`, `revRadixLt`, `fibComplLt`) |
| `Papers/arxiv_2205_02574/CanonicalTranslation.lean` | Section 6 proof machinery: Lemma 6.2 (`lem_append0_change_at_most_1`), Lemma 6.3 (`lem_tree_structure`), Proposition 6.4 & Eq. (8) (`prop_uniqueness_new`, `eq_uniqueness_reformulated`), Definition 6.5 (`berstelWordEquiv`, `berstelWordSetoid`), Definition 6.6 (`deltaMap`), Lemma 6.7 (`lem_expression_for_Delta`), Lemma 6.8 (`lem_equivalence_vs_Delta`), Eq. (9) (`eq_identity_for_Delta_ua`), and Lemma 6.9 (`lem_children_inherit_equivalence`) |
| `Papers/arxiv_2205_02574/BerstelAdder.lean` | Sequential Mealy machine `MealyMachine` (Eqs. (4)–(5)), quotient transducer `quotientBerstelAdder` ($\mathcal{Z}$), 10-state Berstel adder `berstelAdder` ($\mathcal{B}$, Figure 1), state-space equivalence `quotientBerstelEquiv` (`card = 10`), Figure 3 tree edges & minimal representatives (`fig_tree_edges`, `BerstelState.minRep_minimal`, `deltaMap_bounds`), Theorem 3.1 (`thm_Berstel`), Examples 3.2 & 3.3 (including traces), and Table 3 checks for $\mathcal{B}$ |
| `Papers/arxiv_2205_02574/ZeckendorfBijection.lean` | Section 5.1 Zeckendorf intervals (Lemma 5.1 `lem_Fibo_intervals`), bijection `repF` (Lemma 5.2 `lem_Fibo_bijection`, `valFEquiv`), increasing order isomorphism `valFRelIso` (Lemma 5.3 `lem_valF_is_increasing`), canonical `Nat.zeckendorfOrderIso` bridge (`zeckendorfIndices_repF`, `coe_zeckendorfOrderIso_eq_zeckendorfIndices_repF`), and Table 1 (`table_repF_check`) |
| `Papers/arxiv_2205_02574/IncreasingBijection.lean` | Section 5.2–5.3 interval bounds (`lem_intervals_of_values`, `lem_excercise_on_Fibo_*`), Proposition 2.3 (`prop_Frep`, `valFcEquiv`), Definition 2.4 (`repFc`), Definition 2.6 (`repFcZ2`, `valFc_sumF_repFcZ2`), Figure 2 (`fig_numeration_system_F_check`), Lemma 5.7 (`lem_valFc_is_increasing`, `valFcRelIso`), Theorem B (`thm_repF_is_increasing`), and Table 2 (`table_repFc_check`) |
| `Papers/arxiv_2205_02574/ModifiedBerstelAdder.lean` | Section 4 11-state modified Berstel adder `modifiedBerstelAdder` ($\mathcal{T}$), Lemma 4.1 (`lem_properties_of_T`), Eq. (6) & Lemma 4.2 (`lem_relation_T_B`), Theorem A (`theorem_main`), signed addition corollaries (`valFc_modifiedBerstelAdder_sumF`, `valFc_modifiedBerstelAdder_sumF_repFc`, `valFc_modifiedBerstelAdder_repFcZ2`), Examples 4.3 & 4.4 (full step traces), and Table 3 checks for $\mathcal{T}$ (`table3_modifiedBerstelAdder_all`, `table_modifiedBerstelAdder_le_three`) |

## Source-to-Lean Correspondence (`arXiv:2205.02574v5`)

| Paper Label / Result | Source (`main.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2205_02574`) | Module | Status | Fidelity | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Sec. 1 Eq. (1) & two's complement bijection | `main.tex:168-222` | `valTwo`, `valTwoC`, `valTwoC_modEq_valTwo`, `twosComplLang`, `valTwoC_bijective`, `repTwoC`, `example_twos_complement_sum` | `Basic.lean` | Proved | Exact | Includes `valTwoC w ≡ valTwo w [ZMOD 2 ^ w.length]` and example |
| Sec. 1 $\mathrm{val}_{\mathcal{F}}, \mathrm{val}_{\mathcal{F}c}, S, D$ | `main.tex:224-430` | `valF`, `valFc`, `zeckendorfLang`, `fibComplLang`, `eq_valFc_vs_valF` | `FibonacciComplement.lean` | Proved | Exact | Equations (2)–(3) |
| Theorem A | `main.tex:592-601`, `1559-1609` | `theorem_main`, `valFc_modifiedBerstelAdder_sumF`, `valFc_modifiedBerstelAdder_sumF_repFc` | `ModifiedBerstelAdder.lean` | Proved | Exact | $|\mathcal{T}(u)\mathcal{T}_{\downarrow}(u)| = |u| + 2$ and $\mathrm{val}_{\mathcal{F}c}$ preservation |
| Lemma 2.1 | `main.tex:756-781` | `lem_neutral_prefix`, `valFc_zero_zero_zero_cons`, `valFc_one_zero_one_cons` | `FibonacciComplement.lean` | Proved | Exact | Neutral $\mathtt{00}$ / $\mathtt{10}$ prefixes |
| Definition 2.2 | `main.tex:786-792` | `neutralPrefix`, `valFc_neutralPrefix_append` | `FibonacciComplement.lean` | Proved | Exact | Neutral prefix map |
| Figure 2 | `main.tex:798-892` | `fig_numeration_system_F_check` | `IncreasingBijection.lean` | Proved | Exact | All 34 words $\mathrm{rep}_{\mathcal{F}c}(n)$ for $-13 \le n \le 20$ |
| Proposition 2.3 | `main.tex:910-920`, `1835-2032` | `prop_Frep`, `valFcEquiv`, `existsUnique_fibComplLang` | `IncreasingBijection.lean` | Proved | Exact | Bijection $\mathrm{val}_{\mathcal{F}c} : D \to \mathbb{Z}$ |
| Definition 2.4 | `main.tex:924-929` | `repFc`, `valFc_repFc`, `repFc_valFc` | `IncreasingBijection.lean` | Proved | Exact | Canonical representation on $\mathbb{Z}$ |
| Definition 2.5 (Pad function) | `main.tex:941-958` | `padTo`, `pad`, `valFc_padTo`, `valFc_pad_fst`, `valFc_pad_snd` | `FibonacciComplement.lean` | Proved | Exact | Equal-length odd padding |
| Definition 2.6 | `main.tex:966-977` | `repFcZ2`, `valFc_sumF_repFcZ2`, `valFc_modifiedBerstelAdder_repFcZ2` | `IncreasingBijection.lean`, `ModifiedBerstelAdder.lean` | Proved | Exact | Two-dimensional system on $\mathbb{Z}^2$ |
| Definition 2.7 | `main.tex:979-990` | `digitAdd`, `sumF`, `valFc_sumF`, `length_sumF` | `FibonacciComplement.lean` | Proved | Exact | Digitwise sum on ternary alphabet |
| Lemma 2.8 | `main.tex:996-1013` | `lem_neutral_prefix_2`, `valFc_a_zero_a_cons` | `FibonacciComplement.lean` | Proved | Exact | $\mathrm{val}_{\mathcal{F}c}(a\mathtt{0}av) = \mathrm{val}_{\mathcal{F}c}(av)$ |
| Equations (4)–(5) & Figure 1 | `main.tex:488-499`, `1090-1172` | `MealyMachine`, `BerstelState`, `berstelDelta`, `berstelEtaDigit`, `berstelAdder`, `berstelMealyTransducer` | `BerstelAdder.lean` | Proved | Exact | Wraps `Computability.SequentialTransducer` |
| Theorem 3.1 | `main.tex:1174-1182` | `thm_Berstel`, `berstelAdder_output_eq_quotientBerstelAdder` | `BerstelAdder.lean` | Proved | Exact | $\mathrm{val}_{\mathcal{F}}(u) = \mathrm{val}_{\mathcal{F}}(\mathcal{B}(u)\mathcal{B}_{\downarrow}(u))$ |
| Table 3 | `main.tex:1184-1245` | `table_berstelAdder_le_three`, `table3_berstelAdder_all`, `table_modifiedBerstelAdder_le_three`, `table3_modifiedBerstelAdder_all` | `BerstelAdder.lean`, `ModifiedBerstelAdder.lean` | Proved | Exact | All 39 ternary words $1 \le \|u\| \le 3$ for $\mathcal{B}$ and $\mathcal{T}$ |
| Examples 3.2 & 3.3 | `main.tex:1250-1308` | `example_berstel_addition`, `example_berstel_addition_trace`, `example_berstel_addition_2`, `example_berstel_addition_2_trace` | `BerstelAdder.lean` | Proved | Exact | Full step traces & $\Delta(u)$ identities |
| Lemma 4.1 | `main.tex:1390-1406` | `lem_properties_of_T_one`, `lem_properties_of_T_two`, `lem_properties_of_T` | `ModifiedBerstelAdder.lean` | Proved | Exact | Leading output digit of $\mathcal{T}$ |
| Eq. (6) & Lemma 4.2 | `main.tex:1411-1469` | `lem_relation_T_B_one`, `lem_relation_T_B_two`, `lem_relation_T_B_three`, `lem_relation_T_B` | `ModifiedBerstelAdder.lean` | Proved | Exact | Prefix-shift relations between $\mathcal{B}$ and $\mathcal{T}$ |
| Examples 4.3 & 4.4 | `main.tex:1616-1677` | `example_Tcal_addition`, `example_Tcal_addition_trace`, `example_Tcal_addition_2`, `example_Tcal_addition_2_trace` | `ModifiedBerstelAdder.lean` | Proved | Exact | Full 7-step traces (v5 fixed `100.6` initial step) |
| Lemma 5.1 | `main.tex:1703-1734` | `lem_Fibo_intervals`, `lem_Fibo_intervals_zero` | `ZeckendorfBijection.lean` | Proved | Exact | Zeckendorf length intervals |
| Lemma 5.2 | `main.tex:1737-1785` | `lem_Fibo_bijection`, `valFEquiv`, `repF`, `existsUnique_zeckendorfLang` | `ZeckendorfBijection.lean` | Proved | Exact | Bijection $\mathrm{val}_{\mathcal{F}} : S \to \mathbb{N}$ |
| Lemma 5.3 & Table 1 | `main.tex:1797-1827` | `lem_valF_is_increasing`, `valFRelIso`, `coe_zeckendorfOrderIso_eq_zeckendorfIndices_repF`, `table_repF_check` | `ZeckendorfBijection.lean` | Proved | Exact | Bridges to `Nat.zeckendorfOrderIso` |
| Lemma 5.4 | `main.tex:1841-1887` | `lem_intervals_of_values_one`, `lem_intervals_of_values_two`, `lem_intervals_of_values` | `IncreasingBijection.lean` | Proved | Exact | Parity sign intervals for $\mathrm{val}_{\mathcal{F}c}$ |
| Lemma 5.5 | `main.tex:1897-1963` | `lem_excercise_on_Fibo_one`, `lem_excercise_on_Fibo_two`, `lem_excercise_on_Fibo_three`, `lem_excercise_on_Fibo_two_all`, `cex_lem_excercise_on_Fibo_two_zero` | `IncreasingBijection.lean` | Refined | Boundary at $k=0$ | Item 1 exact; item 2 refined at $k=0$ (see Formalization Notes) |
| Definition 5.6 | `main.tex:2099-2107` | `radixLt`, `revRadixLt`, `fibComplLt` | `FibonacciComplement.lean` | Proved | Exact | Uses `List.Shortlex` |
| Lemma 5.7 & Table 2 | `main.tex:2112-2145` | `lem_valFc_is_increasing`, `valFcRelIso`, `table_repFc_check` | `IncreasingBijection.lean` | Proved | Exact | Order isomorphism $(D, \prec) \simeq_r (\mathbb{Z}, <)$ |
| Theorem B | `main.tex:2150-2178` | `thm_repF_is_increasing`, `thm_repF_is_increasing_word` | `IncreasingBijection.lean` | Proved | Exact | Uniqueness of increasing bijection |
| Lemma 6.1 | `main.tex:2246-2291` | `lem_Fibo_identities_one`, `lem_Fibo_identities_two`, `lem_Fibo_identities_three`, `lem_Fibo_identities` | `Basic.lean` | Proved | Exact | Two-sided `fibInt` identities for $k \ge 0$ |
| Lemma 6.2 | `main.tex:2304-2456` | `lem_append0_change_at_most_1_one`, `lem_append0_change_at_most_1_two`, `lem_append0_change_at_most_1_three`, `lem_append0_change_at_most_1` | `CanonicalTranslation.lean` | Proved | Exact | Bound $\|\mathrm{val}_{\mathcal{F}}(u\mathtt{0}) - \mathrm{val}_{\mathcal{F}}(w\mathtt{0})\| \le 1$ |
| Lemma 6.3 | `main.tex:2468-2517` | `stateWordOfMod5`, `decodeDigitAndState`, `lem_tree_structure` | `CanonicalTranslation.lean` | Proved | Exact | Unique $(b, s)$ mod-5 decomposition |
| Proposition 6.4 & Eq. (8) | `main.tex:2522-2606` | `canonicalW`, `canonicalS`, `canonicalLambda`, `prop_uniqueness_new`, `eq_uniqueness_reformulated` | `CanonicalTranslation.lean` | Proved | Exact | Existence & uniqueness of $(w_u, s_u)$ |
| Definition 6.5 | `main.tex:2671-2678` | `berstelWordEquiv`, `berstelWordSetoid`, `canonicalS_insufficient_example` | `CanonicalTranslation.lean` | Proved | Exact | Right-congruence equivalence $u \equiv v$ |
| Definition 6.6 & Lemma 6.7 | `main.tex:2708-2742` | `deltaMap`, `lem_expression_for_Delta`, `deltaMap_bounds_prelim` | `CanonicalTranslation.lean` | Proved | Exact | $\Delta(u) = \mathrm{val}_{\mathcal{F}}(\lambda_{ua} s_{ua}) - a$ |
| Lemma 6.8 | `main.tex:2744-2781` | `lem_equivalence_vs_Delta` | `CanonicalTranslation.lean` | Proved | Exact | $u \equiv v \iff s_u = s_v \land \Delta(u) = \Delta(v)$ |
| Eq. (9) & Lemma 6.9 | `main.tex:2786-2819` | `eq_identity_for_Delta_ua`, `lem_children_inherit_equivalence` | `CanonicalTranslation.lean` | Proved | Exact | $u \equiv v \implies ua \equiv va$ |
| Quotient $\mathcal{Z} \simeq \mathcal{B}$ & Figure 3 | `main.tex:2837-2990` | `quotientBerstelAdder`, `quotientBerstelEquiv`, `card_quotientBerstelWordSetoid`, `BerstelState.minRep_minimal`, `deltaMap_bounds`, `fig_tree_edges` | `BerstelAdder.lean` | Proved | Exact | Finite tree exploration ($10$ classes, $0 \le \Delta(u) \le 7$) |

## Formalization Notes

- **Boundary condition at $k = 0$ in Lemma 5.5, item 2 (`main.tex:1897-1906`, `arXiv:2205.02574v5`)**: The paper states for all $w \in D$ and $k \in \mathbb{N}$ that $w \in \mathtt{1}\Sigma^{2k} \iff \mathrm{val}_{\mathcal{F}c}(w) \in [-F_{2k-1}, -F_{2k-3})$, using $F_{-1} = 1$ and $F_{-3} = 1$. At $k = 0$, this right-hand interval $[-F_{-1}, -F_{-3}) = [-1, -1)$ is empty, whereas the singleton word $w = \mathtt{1} \in D \cap \mathtt{1}\Sigma^0$ satisfies $\mathrm{val}_{\mathcal{F}c}(\mathtt{1}) = -1$. In `Papers/arxiv_2205_02574/IncreasingBijection.lean`:
  - `Papers.arxiv_2205_02574.cex_lem_excercise_on_Fibo_two_zero` witnesses the $k = 0$ counterexample ($w = [\mathtt{1}]$).
  - `Papers.arxiv_2205_02574.lem_excercise_on_Fibo_two` formalizes the exact equivalence for all $k \ge 1$.
  - `Papers.arxiv_2205_02574.lem_excercise_on_Fibo_three` formalizes the $k = 0$ case ($w \in \mathtt{1}\Sigma^0 \iff \mathrm{val}_{\mathcal{F}c}(w) = -1$), and `Papers.arxiv_2205_02574.lem_excercise_on_Fibo_two_all` combines all $k \in \mathbb{N}$ uniformly. All downstream proofs of Proposition 2.3 and Section 5.3 hold cleanly using these sharp characterizations.
