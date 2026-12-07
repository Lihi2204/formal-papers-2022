# A Note on the Lie Complexity and Beyond (`arXiv:2207.05859v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shuo Li, *A note on the Lie complexity and beyond* (`arXiv:2207.05859v1`; *Theoretical Computer Science* **988** (2024), 114343), proved under standard Lean axioms inside `namespace Papers.arxiv_2207_05859`.

## Formalization Notes

- **Author**: Shuo Li
- **Preprint**: `arXiv:2207.05859v1` (https://arxiv.org/abs/2207.05859; published in *Theoretical Computer Science* **988** (2024), 114343, DOI: https://doi.org/10.1016/j.tcs.2023.114343)

All discrepancies documented below are minor, locally repairable boundary or typographical slips in auxiliary statements or an illustrative figure; every main theorem in the paper holds unconditionally as stated once these local hypotheses are restored, and both the counterexamples and amended statements are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 11 (`quasi-small.tex:33-36`, `arXiv:2207.05859v1`): Boundary Case $n = 0$, $|p| = |q| = 1$

- **Printed statement**: Let $p, q$ be two primitive words such that $|p| = |q|$. Then for any integer $n$ such that $n \ge |p| - 1$, we have $|[p]_n| = |p|$, and $[p]_n = [q]_n$ if and only if $p$ and $q$ are conjugate.
- **Boundary counterexample**: When $|p| = |q| = 1$ and $n = 0$, the inequality $n \ge |p| - 1 = 0$ holds, yet over $\{0, 1\}$ the single-letter words $p = 0$ and $q = 1$ are primitive and non-conjugate while $[0]_0 = \{\varepsilon\} = [1]_0$. (In the proof on `quasi-small.tex:42`, summing letter counts over $[p]_{|p|-1}$ gives $(|p| - 1)|p|_a$, which vanishes identically when $|p| = 1$.)
  - **Lean counterexample**: `Papers.arxiv_2207_05859.fracPowClass_zero_counterexample` (`Papers/arxiv_2207_05859/WordConjugacy.lean`).
- **Formalization**: Require $n \ge 1$ in addition to $n \ge |p| - 1$ for the injectivity equivalence $[p]_n = [q]_n \iff p \sim q$ (note that $|[p]_n| = |p|$ already holds at $n = 0$, $|p| = 1$ since $|\{\varepsilon\}| = 1$). Every downstream application in the paper either assumes $n \ge |p| \ge 1$ or applies Lemma 11 inside $\Gamma_{n-1}(w)$ (`quasi-small.tex:54-56`) when $n \ge |p|$ (`Papers.arxiv_2207_05859.fracPowClass_eq_iff_isConjugate_of_le`).
  - **Formalization**: `Papers.arxiv_2207_05859.ncard_fracPowClass`, `Papers.arxiv_2207_05859.fracPowClass_eq_iff` (`Papers/arxiv_2207_05859/WordConjugacy.lean`), and `Papers.arxiv_2207_05859.fracPowClass_eq_iff_isConjugate_of_le` (`Papers/arxiv_2207_05859/ExtendedPrefixLie.lean`).

---

### 2. Example 8 (`Rauzy.tex:46-101`, `arXiv:2207.05859v1`): Duplicate Nodes and Arcs in the TikZ Diagram of $\Gamma_4((abaaabaaaaba)^\omega)$

- **Printed statement**: For $u = abaaabaaaaba$, `Rauzy.tex:100` states that $\Gamma_4(u^\omega)$ has $8$ vertices and $10$ edges, and concludes that the upper bound of Theorem 2 is $10 - 8 + 1 = 3$, matching the $3$ quasi-small circuits of $\Gamma_4(u^\omega)$.
- **Source of discrepancy**: In the TikZ drawing (`Rauzy.tex:48-98`), the vertices `abaa` (nodes `2` and `6`) and `baaa` (nodes `3` and `7`) are each drawn twice, and the directed edges labeled `aabaa` and `abaaa` are correspondingly drawn twice. In the actual Rauzy graph $\Gamma_4(u^\omega)$ defined on the set of distinct length-$4$ factors (`Rauzy.tex:3-6`), the vertex set $\mathrm{Fac}_4(u^\omega) = \{aaaa, aaab, aaba, abaa, baaa, baab\}$ has cardinality $C_{u^\omega}(4) = 6$ and the edge set $\mathrm{Fac}_5(u^\omega)$ has cardinality $C_{u^\omega}(5) = 8$.
  - **Lean discrepancy proof**: `Papers.arxiv_2207_05859.ex4_vertex_edge_counts_ne` (`Papers/arxiv_2207_05859/ExtendedPrefixLie.lean`).
- **Formalization**: Using the true factor complexities $C_{u^\omega}(4) = 6$ and $C_{u^\omega}(5) = 8$, the upper bound $C_{u^\omega}(5) - C_{u^\omega}(4) + 1 = 8 - 6 + 1 = 3$ still equals $3$, and $\Gamma_4(u^\omega)$ has exactly $3$ quasi-small circuits (`C(a, 4)`, `C(abaa, 4)`, and `C(abaaa, 4)`), confirming sharpness of Theorem 2 on this word.
  - **Formalization**: `Papers.arxiv_2207_05859.oneSidedComplexity_ex4Word_four`, `Papers.arxiv_2207_05859.oneSidedComplexity_ex4Word_five`, `Papers.arxiv_2207_05859.ex4_circuits_eq`, `Papers.arxiv_2207_05859.quasiSmallComplexity_ex4Word_four`, and `Papers.arxiv_2207_05859.ex4_bound_tight` (`Papers/arxiv_2207_05859/ExtendedPrefixLie.lean`).

---

### 3. Lemmas 15 and 16 (`quasi-small.tex:116-121, 128-133`, `arXiv:2207.05859v1`): Omitted Divisibility Condition $|p| \mid n$ on the Target Circuit Set

- **Printed statements**: Lemma 15 ($n > 3$, $k = 2$) and Lemma 16 ($n > 5$, $k = 3$) state a bijection between
  $$\bigcup_{i \mid n,\, 1 \le i < n} \{[p]_n \mid [p]_n \subseteq \mathrm{Fac}(w),\, p \in \mathrm{Prim}(w),\, |p| = i\}$$
  and
  $$\{C(p, n - k) \mid [p]_n \subseteq \mathrm{Fac}(w),\, p \in \mathrm{Prim}(w),\, |p| < n\},$$
  omitting $|p| \mid n$ in the set-builder condition on the right-hand side.
- **Counterexamples**: On the periodic word $w = (aba)^\omega$ (`abaWord`), the unique primitive root of factors up to conjugacy of length $\ge 3$ has length $3$. At $n = 4 > 3$ (for Lemma 15) and $n = 7 > 5$ (for Lemma 16), $3 \nmid n$, so the left-hand side is empty, whereas $[aba]_n \subseteq \mathrm{Fac}((aba)^\omega)$ and $|aba| = 3 < n$, so $C(aba, n - k)$ belongs to the unguarded right-hand side.
  - **Lean counterexamples**: `Papers.arxiv_2207_05859.lemma_length2_unguarded_counterexample` and `Papers.arxiv_2207_05859.lemma_length3_unguarded_counterexample` (`Papers/arxiv_2207_05859/MoreFacts.lean`).
- **Formalization**: Restore $|p| \mid n$ on the right-hand side (matching the proof on `quasi-small.tex:125`, *"For any word $p$ such that $|p| \mid n$ and $|p| < n$, $|p| \le \frac{n}{2}$"*, and the definitions of $S_{n+1}, S_{n+2}$ in the proofs of Theorems 3 and 4 on `quasi-small.tex:166, 189`). With $|p| \mid n$ included, both bijections hold for all $n \ge 2$ and $n \ge 3$ respectively, and Theorems 3 and 4 hold unconditionally as stated.
  - **Lean repairs and downstream theorems**: `Papers.arxiv_2207_05859.properDivFracPowClassSet_equiv_circuits_sub_two`, `Papers.arxiv_2207_05859.properDivFracPowClassSet_equiv_circuits_sub_three`, `Papers.arxiv_2207_05859.lieComplexity_add_succ_le`, and `Papers.arxiv_2207_05859.lieComplexity_add_succ_add_two_le` (`Papers/arxiv_2207_05859/MoreFacts.lean`).

## Source & Attribution

- **Title**: *A note on the Lie complexity and beyond*
- **Author(s)**: Shuo Li
- **Copyright**: Copyright © 2024 Shuo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.05859 (`arXiv:2207.05859v1`); DOI: https://doi.org/10.1016/j.tcs.2023.114343; Theoretical Computer Science
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`Papers/arxiv_2207_05859/`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2207_05859` (`Papers/arxiv_2207_05859.lean`) | Root umbrella re-exporting all paper modules |
| `Papers.arxiv_2207_05859.WordConjugacy` | Word conjugacy, Lyndon–Schützenberger theorems, unique primitive roots, fractional powers $u^{n/|u|}$, Lemma 11, and Example 5 ($u = aba$) |
| `Papers.arxiv_2207_05859.LieComplexities` | Definitions and finiteness/divisor decompositions for $L_w(n)$, $p(n)$, $eL_w(n)$, $pL_w(n)$, and $\Delta pL_w(n)$ |
| `Papers.arxiv_2207_05859.RauzyGraph` | Finite-word and infinite-word Rauzy graphs $\Gamma_n$, primitive and quasi-small circuits, Lemma 7, Theorem 2, and Theorem 1 |
| `Papers.arxiv_2207_05859.ExtendedPrefixLie` | Example 8 ($\Gamma_4((abaaabaaaaba)^\omega)$), Lemma 12, Theorem 9, Example 10 ($v = (aba)^\omega$), Theorem 13, and Corollary 14 |
| `Papers.arxiv_2207_05859.MoreFacts` | Lemmas 15, 16, and 17, Theorem 3, and Theorem 4 |
| `Papers.arxiv_2207_05859.Automaticity` | Theorem 19 (Charlier–Rampersad–Shallit), all 14 first-order word predicates, and Theorem 18 |
| `Papers.arxiv_2207_05859.ThueMorseCombinatorics` | Synchronization, overlap-freeness, and complete classification of conjugacy and fractional-power classes in `TauCeti.thueMorse` |
| `Papers.arxiv_2207_05859.ThueMorseExample` | Example 20: the 8-state and 9-state Walnut DFAOs for $eL_t$ and $\Delta pL_t$ and exact equivalence proofs |

### Reusable Foundational Modules (`PaperLib/Computability/AutomaticSequence/`)

- `PaperLib.Computability.AutomaticSequence.BuchiArithmetic`: Synchronous base-$k$ digit encodings, Büchi DFA closure under Boolean operations, reindexing, and existential projection, and automaticity of first-order Presburger + automatic-sequence relations `IsAutomaticRel`.
- `PaperLib.Computability.AutomaticSequence.AutomatonCounting`: MSD-first linear representations `IsRegularSeq`, equivalence with `(ℤ, k)`-kernel regularity `TauCeti.IsKRegular ℤ k`, bounded-range regular-to-automatic theorem, and fiber-cardinality regularity for `IsAutomaticRel`.
- `PaperLib.Computability.AutomaticSequence.EffectiveBuchi`: Inductive first-order syntax `EffectiveBuchiFormula` and computable DFA compilation and sentence decision procedures (`compileFinDFA`, `decideSentence`).
- `PaperLib.Computability.AutomaticSequence.ComplexityDifference`: Uniform boundedness of first differences $C_w(n + 1) - C_w(n)$ of factor complexity for $k$-automatic sequences.

## Source-to-Lean Correspondence

| Paper Item & Source Location | Lean Declaration(s) in `namespace Papers.arxiv_2207_05859` |
|:--- |:--- |
| Theorem 1 (`Introduction.tex:9-12`) | `lieComplexity_le_complexity_sub_add_one` (`RauzyGraph.lean`) |
| Theorem 2 (`Introduction.tex:16-21`, `Rauzy.tex:38-44`) | `quasiSmallComplexity_le_complexity_sub_add_one` (`RauzyGraph.lean`) |
| Theorem 3 (`Introduction.tex:27-30`, `quasi-small.tex:150-179`) | `lieComplexity_add_succ_le` (`MoreFacts.lean`) |
| Theorem 4 (`Introduction.tex:33-36`, `quasi-small.tex:181-204`) | `lieComplexity_add_succ_add_two_le` (`MoreFacts.lean`) |
| Example 5 ($u = aba$, `Preliminaries.tex:19-21`) | `example1_fracPow_five_thirds`, `example1_fracPow_two_thirds`, `example1_conjClass`, `example1_fracPowClass_one`, `example1_fracPowClass_two`, `example1_fracPowClass_five` (`WordConjugacy.lean`) |
| Definitions in Section 2 (`Preliminaries.tex:1-109`) | `IsConjugate`, `conjClass`, `fracPow`, `fracPowClass` (`WordConjugacy.lean`); `lieComplexity`, `primLieComplexity`, `extLieComplexity`, `prefixLieComplexity`, `diffPrefixLieComplexity` (`LieComplexities.lean`) |
| Remark 6 (`Rauzy.tex:20-22`) | `circuitOfPrim`, `isQuasiSmallCircuit_circuitOfPrim` (`RauzyGraph.lean`) |
| Lemma 7 (`Rauzy.tex:26-36`) | `rauzyCircuit_exists_primitive_and_unique`, `rauzyCircuitFinite_exists_primitive_and_unique`, `circuitOfPrim_eq_iff` (`RauzyGraph.lean`) |
| Example 8 ($\Gamma_4((abaaabaaaaba)^\omega)$, `Rauzy.tex:46-101`) | `ex4Word`, `oneSidedComplexity_ex4Word_four`, `oneSidedComplexity_ex4Word_five`, `ex4_vertex_edge_counts_ne`, `ex4_circuits_eq`, `quasiSmallComplexity_ex4Word_four`, `ex4_bound_tight` (`ExtendedPrefixLie.lean`) |
| Theorem 9 (`quasi-small.tex:10-13`) | `extLieComplexity_le_complexity_sub_add_one` (`ExtendedPrefixLie.lean`) |
| Example 10 ($v = (aba)^\omega$, `quasi-small.tex:15-29`) | `abaWord`, `lieComplexity_abaWord`, `extLieComplexity_abaWord`, `lieComplexity_le_extLieComplexity_abaWord` (`ExtendedPrefixLie.lean`) |
| Lemma 11 (`quasi-small.tex:33-44`) | `ncard_fracPowClass`, `fracPowClass_eq_iff`, `fracPowClass_zero_counterexample` (`WordConjugacy.lean`); `fracPowClass_eq_iff_isConjugate_of_le` (`ExtendedPrefixLie.lean`) |
| Lemma 12 (`quasi-small.tex:47-57`) | `circuitOfPrim_pred_isQuasiSmall`, `circuitOfPrim_pred_eq_iff`, `extLieClassSetEquivQuasiSmall` (`ExtendedPrefixLie.lean`) |
| Theorem 13 (`quasi-small.tex:68-83`) | `prefixLieComplexityFinite_mono`, `prefixLieComplexityFinite_succ_sub_le_one`, `prefixLieComplexityFinite_step_bounds` (`ExtendedPrefixLie.lean`) |
| Corollary 14 (`quasi-small.tex:89-92`) | `diffPrefixLieComplexity_le_one`, `diffPrefixLieComplexity_eq_zero_or_one` (`ExtendedPrefixLie.lean`) |
| Lemma 15 (`quasi-small.tex:116-126`) | `properDivFracPowClassSet_equiv_circuits_sub_two`, `lemma_length2_unguarded_counterexample` (`MoreFacts.lean`) |
| Lemma 16 (`quasi-small.tex:128-137`) | `properDivFracPowClassSet_equiv_circuits_sub_three`, `lemma_length3_unguarded_counterexample` (`MoreFacts.lean`) |
| Lemma 17 (`quasi-small.tex:139-148`) | `primLengthFracPowClassSet_equiv_circuits_sub_one` (`MoreFacts.lean`) |
| Theorem 18 (`Few.tex:8-11`) | `isAutomatic_extLieComplexity`, `isAutomatic_diffPrefixLieComplexity`, `isRegularSeq_prefixLieComplexity`, `isKRegular_prefixLieComplexity`, `automaticity_lieComplexities` (`Automaticity.lean`) |
| Theorem 19 (Charlier–Rampersad–Shallit, `Few.tex:14-20`) | `crsDecideSentence`, `crsDecideSentence_eq_true_iff`, `crsCompileAutomaton`, `crsCompileAutomaton_accepts_iff`, `crsAutomaticRel_of_buchiFormula`, `crsCounting_isRegularSeq`, `crsCounting_isKRegular` (`Automaticity.lean`) |
| First-order predicates (`Few.tex:24-92`) | `foFactorEq`, `foPrim`, `foPower`, `foPerFac`, `foShift`, `foConj`, `foLessThan`, `foLessThanEq`, `foAllConj`, `foAllConjPref`, `foAllPower`, `foLexLeast`, `foExtLieRep`, `foPrefixLieRep` (`Automaticity.lean`) |
| Example 20 (Thue–Morse Walnut DFAOs, `Few.tex:97-252`) | `thueMorseExtLieDFAO`, `thueMorseExtLieSeq`, `isAutomatic_thueMorseExtLieSeq`, `thueMorseExtLieSeq_eq_extLieComplexity`, `extLieComplexity_thueMorse_zero`, `thueMorseExtLieSeq_zero_ne`, `thueMorseDiffPrefixLieDFAO`, `thueMorseDiffPrefixLieSeq`, `isAutomatic_thueMorseDiffPrefixLieSeq`, `thueMorseDiffPrefixLieSeq_eq_diffPrefixLieComplexity` (`ThueMorseExample.lean`) |

## Notes on Conventions

1. **Walnut `n = 0` start-state output (`ThueMorseExample.lean`, Example 20)**: On `n = 0` (empty MSD-first base-2 expansion `[]`), the 8-state Walnut DFAO for `eL_t` (`Few.tex:105-169`) outputs `1` at its initial state (which carries a `0`-self-loop for leading zeros), whereas `extLieComplexity thueMorse 0 = 0` since primitive words are nonempty. Both `thueMorseExtLieSeq_zero_ne` (`n = 0`) and `thueMorseExtLieSeq_eq_extLieComplexity` (all `n ≥ 1`) are proved explicitly; the 9-state Walnut DFAO for `ΔpL_t` agrees with `diffPrefixLieComplexity thueMorse n` for all `n : ℕ` including `n = 0`.
2. **Canonical 2-track representative fibers in the proof of Theorem 18 (`Automaticity.lean`)**: In `Few.tex:24-36, 89-92`, existentially quantifying `m` inside `e-lie(i, n)` and `p-lie(i, n)` before counting `i` can merge distinct classes sharing the same earliest starting index `i` (such as `[0]_2` and `[01]_2` at `i = 0` in the Thue–Morse word), `allpower` requires `allconj(i, m)`, and `{[]}` contributes `+ 1` to `pL_w(n)`. `foExtLieRep` and `foPrefixLieRep` retain `(i, m)` as a 2-track fiber counted via `IsAutomaticRel.isRegularSeq_ncard`.
3. **Formalization notes (`## Formalization Notes`)**: See `## Formalization Notes` for details on the three local boundary/typographical discrepancies (Lemma 11 at `n = 0, |p| = 1`; duplicate nodes/edges in the TikZ figure of Example 8 for $\Gamma_4((abaaabaaaaba)^\omega)$; and the omitted $|p| \mid n$ condition on the RHS of Lemmas 15 and 16), together with their Lean counterexamples and adjusted formulations.
