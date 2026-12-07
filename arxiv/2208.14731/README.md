# On the Accepting State Complexity of Operations on Permutation Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Accepting State Complexity of Operations on Permutation Automata*
- **Author(s)**: Christian Rauch, Markus Holzer
- **Copyright**: Copyright © 2022 Christian Rauch, Markus Holzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14731v1 (`arXiv:2208.14731v1`); DOI: https://doi.org/10.4204/EPTCS.367.12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, examples, lemmas, theorems, corollaries, and open
conjectures of Christian Rauch and Markus Holzer, *"On the Accepting State Complexity of Operations
on Permutation Automata"* (`arXiv:2208.14731v1`, NCMA 2022, EPTCS 367), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds on Mathlib's `DFA` (`Mathlib.Computability.DFA`, including `DFA.inter`),
`Language` (`Mathlib.Computability.Language`), and Myhill–Nerode automaton `Language.toDFA`
(`Mathlib.Computability.MyhillNerode`), together with `Cslib.Computability.Languages.RegularLanguage`
(`Cslib.Language.IsRegular.kstar`, `mul`). All new definitions and proofs reside inside
`namespace Papers.arxiv_2208_14731`.

## Module Structure

- `Papers/arxiv_2208_14731/Defs.lean`: permutation DFAs (`IsPermutationDFA`), p-regular languages
  (`IsPRegular`), state complexity (`stateComplexity`), accepting state complexity
  (`acceptingStateComplexity`), minimal and a-minimal DFAs (`IsMinimalDFA`, `IsAMinimalDFA`),
  operations (`kleenePlus`, `rightQuotient`, `leftQuotientLang`), operational complexity range
  sets (`gScCompl*`, `gCompl*`, `gStar*`, `gPlus*`, `gUnion*`, `gDiff*`, `gInter*`, `gRev*`,
  `gQuot*`), and automaton constructions (`cyclicPFA`, `wordPFA`, `revPFA`, `quotDFA`).
- `Papers/arxiv_2208_14731/Foundations.lean`: Myhill–Nerode minimality, Theorem 1 (Dassow's
  theorem), cyclic unary PFA representation, Lemma 4 (`lem_pfa_language`), the divisor lemma for
  cyclic unary PFAs, and cyclic-PFA minimality criteria.
- `Papers/arxiv_2208_14731/ComplementStar.lean`: Section 3.1 (complementation: Example 2, Theorem 3)
  and Section 3.2 (Kleene star and plus: Theorem 5 with `m = 1, α = 2` analysis, Corollary 6).
- `Papers/arxiv_2208_14731/UnionRange.lean`: Section 3.3 upper and lower ranges (Theorem 7,
  Lemmas 8–9, Theorem 10).
- `Papers/arxiv_2208_14731/UnionMid.lean`: Section 3.3 middle range and complete characterization
  (Theorem 11, Corollary 12 with disproof of transposed zero branches).
- `Papers/arxiv_2208_14731/Difference.lean`: Section 3.4 set difference (Lemmas 13–15, Corollary 16).
- `Papers/arxiv_2208_14731/Intersection.lean`: Section 3.5 intersection (Lemma 17, Conjecture 18,
  Lemma 19, Theorem 20, Corollary 21, Lemma 22).
- `Papers/arxiv_2208_14731/Reversal.lean`: Section 3.6 reversal (Lemmas 23–25 with disproofs for
  empty accepting sets and non-minimal PFAs, Theorem 26, Conjecture 27).
- `Papers/arxiv_2208_14731/Quotient.lean`: Section 3.7 right/left quotient on unary PFAs
  (Lemmas 28–31, Corollary 32).

## Main Results

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2208_14731` |
| :--- | :--- |
| Theorem 1 (`main.tex:252-255`, Dassow) | `asc_eq_acceptCount_of_isMinimal`, `IsMinimalDFA.isAMinimalDFA` |
| Example 2 (`exa:asc-for-complementation`, `main.tex:272-295`) | `exa_sc_compl`, `exa_sc_compl_unary`, `exa_asc_compl`, `exa_asc_compl_unary` |
| Theorem 3 (`thm:complement`, `main.tex:334-343`) | `thm_complement` |
| Lemma 4 (`lem:pfa-language`, `main.tex:349-358`) | `cyclicPFA_accepts_eq_iUnion`, `lem_pfa_language` |
| Theorem 5 (`thm:star`, `main.tex:379-423`) | `two_notMem_gStarPFAUnary_one`, `two_mem_gStarUnary_one`, `gStarPFAUnary_one_ne_gStarUnary_one`, `thm_star_pfa_unary`, `thm_star_unary` |
| Corollary 6 (`cor:plus`, `main.tex:430-438`) | `cor_plus` |
| Theorem 7 (`thm:union-upper-range`, `main.tex:468-471`) | `thm_union_upper_range` |
| Lemma 8 (`lem:union-upper-range`, `main.tex:478-482`) | `lem_union_upper_range` |
| Lemma 9 (`lem:union-upper-range-union`, `main.tex:488-491`) | `lem_union_upper_range_union` |
| Theorem 10 (`thm:union-lower-range`, `main.tex:498-502`) | `thm_union_lower_range` |
| Theorem 11 (`thm:union-mid-range`, `main.tex:513-517`) | `thm_union_mid_range` |
| Corollary 12 (`cor:union`, `main.tex:524-534`) | `cor_union_swapped_disproof`, `cor_union` |
| Lemma 13 (`lem:diff-lower-range`, `main.tex:567-571`) | `lem_diff_lower_range` |
| Lemma 14 (`lem:diff-upper-range-less`, `main.tex:586-591`) | `lem_diff_upper_range_less` |
| Lemma 15 (`lem:diff-upper-range-n-1`, `main.tex:604-608`) | `lem_diff_upper_range_n_1` |
| Corollary 16 (`cor:set-minus`, `main.tex:613-623`) | `cor_set_minus` |
| Lemma 17 (`lem:intersection-lower-interval`, `main.tex:642-646`) | `lem_intersection_lower_interval` |
| Conjecture 18 (`main.tex:661-670`) | `intersectionMagicConjecture` (`Prop` definition) |
| Lemma 19 (`lem:intersection-reachability`, `main.tex:678-684`) | `lem_intersection_reachability` |
| Theorem 20 (`thm:unary-intersection-upper-interval`, `main.tex:707-711`) | `thm_unary_intersection_upper_interval_disjoint`, `thm_unary_intersection_upper_interval` |
| Corollary 21 (`cor:unary-intersection-dfa`, `main.tex:732-736`) | `cor_unary_intersection_dfa_disjoint`, `cor_unary_intersection_dfa` |
| Lemma 22 (`lem:unary-intersection-nm`, `main.tex:739-743`) | `lem_unary_intersection_nm` |
| Lemma 23 (`lem:number-AR`, `main.tex:794-798`) | `lem_number_AR_empty_disproof`, `lem_number_AR` |
| Lemma 24 (`lem:AR-pfa-property`, `main.tex:817-820`) | `lem_AR_pfa_property` |
| Lemma 25 (`lem:reversal-number-one`, `main.tex:833-837`) | `lem_reversal_number_one_nonminimal_disproof`, `lem_reversal_number_one` |
| Theorem 26 (`thm:reversal`, `main.tex:847-858`) | `thm_reversal` |
| Conjecture 27 (`con:reversal`, `main.tex:868-877`) | `reversalMagicConjecture` (`Prop` definition) |
| Lemma 28 (`lem:quotient-n-equal-one-construct`, `main.tex:912-914`) | `lem_quotient_n_equal_one_construct` |
| Lemma 29 (`lem:quotient-n-equal-one-magic`, `main.tex:955-957`) | `lem_quotient_n_equal_one_magic` |
| Lemma 30 (`lem:quotient-n-equal-one-construct-geq2`, `main.tex:985-988`) | `lem_quotient_n_equal_one_construct_geq2` |
| Lemma 31 (`lem:quotient-n-equal-one-magic-geq2`, `main.tex:1002-1004`) | `lem_quotient_n_equal_one_magic_geq2` |
| Corollary 32 (`cor:quotient`, `main.tex:1013-1024`) | `cor_quotient` |

## Formalization Notes

During formalization of `arXiv:2208.14731v1`, four statements in `main.tex` required minor boundary
or hypothesis clarifications relative to their literal wording (items 1–4 below, each accompanied
by a compiling theorem under standard Lean axioms witnessing the literal discrepancy together with
the sharp repaired statement), and several boundary lemmas state explicit positive-integer or
nonempty-interval guards matching Section 2 (item 5):

1. **Theorem 5 (`thm:star`, `main.tex:379-423`, `arXiv:2208.14731v1`) — Kleene star at `m = 1, α = 2`**:
   The literal statement claims `g^{asc,u}_{*,PFA}(m) = g^{asc,u}_*(m)` for all `m`, with value
   `ℕ = {1, 2, 3, ...}` for `m ≥ 1`. However, when `m = 1`, no unary p-regular language `L` with
   `asc(L) = 1` satisfies `asc(L∗) = 2` (`Papers.arxiv_2208_14731.two_notMem_gStarPFAUnary_one`):
   every minimal unary PFA with one accepting state accepts `a^i (a^j)∗` for some `0 ≤ i < j`,
   whose Kleene star never has accepting state complexity `2` (the paper's Case 4 witness
   `L = a^2 (a^{2α - 1})∗` at `α = 2` is `a^2 (a^3)∗`, whose Kleene star is
   `{ε, a^2} ∪ a^4 Σ∗` with `asc(L∗) = 3` rather than `{ε} ∪ a^2 Σ∗` with `asc = 2`). In contrast,
   the non-p-regular unary language `a^2 a∗` achieves `asc(L) = 1` and `asc(L∗) = 2`
   (`Papers.arxiv_2208_14731.two_mem_gStarUnary_one`), so `gStarPFAUnary 1 ≠ gStarUnary 1` and
   `gStarPFAUnary 1 ≠ posNat` (`Papers.arxiv_2208_14731.gStarPFAUnary_one_ne_gStarUnary_one`). We
   prove the exact repaired characterization `gStarPFAUnary 1 = posNat \ {2}` (with
   `gStarPFAUnary m = posNat` for all `m ≥ 2` and `{1}` for `m = 0`) in
   `Papers.arxiv_2208_14731.thm_star_pfa_unary`, the general unary DFA result
   `gStarUnary m = if m = 0 then {1} else posNat` in `Papers.arxiv_2208_14731.thm_star_unary`, and
   note that Corollary 6 (`Papers.arxiv_2208_14731.cor_plus`) holds as stated without exception.

2. **Corollary 12 (`cor:union`, `main.tex:524-534`, `arXiv:2208.14731v1`) — Transposed zero cases**:
   The displayed piecewise formula prints `{n}` if `n = 0` and `{m}` if `m = 0`. For `(m, n) = (1, 0)`,
   taking `L₁ = ⊤` (`asc(L₁) = 1`) and `L₂ = ∅` (`asc(L₂) = 0`) gives `L₁ ∪ L₂ = ⊤` with `asc = 1`,
   refuting `gUnionPFAUnary 1 0 = {0}` and `gUnionUnary 1 0 = {0}`
   (`Papers.arxiv_2208_14731.cor_union_swapped_disproof`). The repaired characterization with
   `{m}` if `n = 0` and `{n}` if `m = 0` is proved in `Papers.arxiv_2208_14731.cor_union`.

3. **Lemma 23 (`lem:number-AR`, `main.tex:794-798`, `arXiv:2208.14731v1`) — Empty accepting set**:
   The lemma asks for an integer `x ≥ 1` counting initially reachable states of `A_R` containing
   each state `q` of a minimal PFA `A`. For the minimal 1-state PFA `cyclicPFA 1 _ ∅` accepting `∅`,
   every state `R` of `A_R` satisfies `R.1 = ∅`, so `0` reachable states of `A_R` contain state `0`,
   refuting `x ≥ 1` (`Papers.arxiv_2208_14731.lem_number_AR_empty_disproof`). Adding the
   nonemptiness hypothesis `A.accept.Nonempty` yields the repaired uniform-count theorem
   `Papers.arxiv_2208_14731.lem_number_AR`.

4. **Lemma 25 (`lem:reversal-number-one`, `main.tex:833-837`, `arXiv:2208.14731v1`) — Minimality of `A`**:
   The literal wording quantifies over arbitrary PFAs `A` with `asc(A) = m ≥ 2` without requiring
   minimality. For every `m ≥ 2`, the non-minimal `m`-state cyclic PFA `cyclicPFA m _ Finset.univ`
   has `acceptCount A = m`, yet both `acceptCount (revPFA A hA) = 1` and
   `acceptingStateComplexity (revPFA A hA).accepts = 1`
   (`Papers.arxiv_2208_14731.lem_reversal_number_one_nonminimal_disproof`). Under the intended
   hypothesis `IsMinimalDFA A`, both quantities are proved distinct from `1` in
   `Papers.arxiv_2208_14731.lem_reversal_number_one`, yielding Theorem 26
   (`Papers.arxiv_2208_14731.thm_reversal`) unconditionally.

5. **Positive-integer and nonempty-interval guards (Lemmas 9, 17, 29, 31; Theorems 20, 26; Corollaries 21, 32)**:
   In Section 2 (`main.tex:211`), the paper defines `ℕ` as the positive integers `{1, 2, 3, ...}`.
   Because Lean's `ℕ` includes `0`, the positive-integer bounds `1 ≤ m` and `1 ≤ n` are stated
   explicitly where `0` causes degenerate failures: in Lemma 9 (`lem_union_upper_range_union`,
   requiring `1 ≤ n` since `n = 0` collapses the union to `{m}`), Lemma 17
   (`lem_intersection_lower_interval`, requiring `1 ≤ m, 1 ≤ n` since `m = 0` or `n = 0` gives
   `gInterPFAUnary m n = {0}`), the separation clause of Theorem 26 (`thm_reversal`, requiring
   `1 ≤ m` since `gRevPFA 0 = {0} = gRev 0`), Lemmas 29 and 31 (`lem_quotient_n_equal_one_magic` and
   `lem_quotient_n_equal_one_magic_geq2`, requiring `1 ≤ m` and `1 ≤ n` since `[1, 0] = ∅ ≠ {0}`),
   and the separation clause of Corollary 32 (`cor_quotient`, requiring `1 ≤ m, 1 ≤ n` since
   `gQuotPFAUnary m n = gQuotUnary m n = {0}` when `m = 0` or `n = 0`). Similarly, the subset-negation
   statements of Theorem 20 (`thm_unary_intersection_upper_interval`) and Corollary 21
   (`cor_unary_intersection_dfa`) require `2 ≤ min n m` and `3 ≤ min n m` respectively so the
   left-hand interval is nonempty; the unconditional disjointness forms
   `thm_unary_intersection_upper_interval_disjoint` and `cor_unary_intersection_dfa_disjoint` are
   also proved for all `m, n : ℕ`.

## Conditional Hypotheses

- **Explicit open-conjecture definitions (not kernel axioms):**
  `Papers.arxiv_2208_14731.intersectionMagicConjecture` (Conjecture 18, `main.tex:661-670`) and
  `Papers.arxiv_2208_14731.reversalMagicConjecture` (Conjecture 27, `main.tex:868-877`) are
  defined strictly as `Prop` predicates and are not assumed as axioms.
