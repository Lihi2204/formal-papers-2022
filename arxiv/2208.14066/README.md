# Achievable Rates and Algorithms for Group Testing with Runlength Constraints

Lean 4 formalization of Stefano Della Fiore, Marco Dalai, and Ugo Vaccaro,
*Achievable Rates and Algorithms for Group Testing with Runlength Constraints*
(`arXiv:2208.14066v1`, https://arxiv.org/abs/2208.14066).

## Source & Attribution

- **Title**: *Achievable Rates and Algorithms for Group Testing with Runlength Constraints*
- **Author(s)**: Stefano Della Fiore, Marco Dalai, Ugo Vaccaro
- **Copyright**: Copyright © 2022 Stefano Della Fiore, Marco Dalai, Ugo Vaccaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14066 (`arXiv:2208.14066v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2208.14066v1` are
formalized inside `namespace Papers.arxiv_2208_14066` with zero omitted downstream results. The
unnumbered Moser–Tardos $O(n^k)$ expected-time algorithmic remarks at `main.tex:255-256` and
`main.tex:360` are prose remarks citing Moser and Tardos, while constructive existence of explicit
boolean matrices is proved unconditionally; see [`## Formalization Notes`](#formalization-notes)
for the six boundary-condition and exponent repairs.

## Formalization Notes

During the Lean 4 formalization of `arXiv:2208.14066v1` (`main.tex`),
the following boundary conditions and sharp repairs were established (all counterexamples and
repaired statements compile under standard Lean axioms inside `namespace Papers.arxiv_2208_14066`):

1. **Symmetric Lovász Local Lemma condition at $d = 0$ (Lemma 2.6, `main.tex:154-160`, `arXiv:2208.14066v1`)**:
   Lemma 2.6 writes the condition $e d p \le 1$, where $d$ is the maximum number of *other*
   events on which each $E_i$ depends, rather than the standard Alon–Spencer condition
   $e (d + 1) p \le 1$. At $d = 0$, a single event $E_1$ with $\Pr(E_1) = 1$ (taking $p = 1$)
   satisfies $e \cdot 0 \cdot 1 = 0 \le 1$ while $\Pr(\overline{E}_1) = 0$.
   `Papers.arxiv_2208_14066.not_lovasz_local_lemma_unshifted_zero` provides this counterexample;
   `Papers.arxiv_2208_14066.lovasz_local_lemma_symmetric_pos` proves the standard Alon–Spencer
   form under `e * (d + 1) * p ≤ 1` for all $d$, and
   `Papers.arxiv_2208_14066.lovasz_local_lemma_symmetric_pos_of_one_le` proves the unshifted
   `e * d * p ≤ 1` bound for $d \ge 1$ on symmetric dependency graphs. All downstream applications
   in Equations (4), (12), (16), and (20) already include the $+1$
   self-count inside their degree factor $f$.

2. **Independent-event count in the proof of Theorem 2.7 (`main.tex:164-200`, `arXiv:2208.14066v1`)**:
   In the proof of Theorem 2.7 (line 189), event $E_{i, A}$ is stated to be mutually independent of
   all events $E_{j, C}$ with $C \subseteq [1, n] \setminus (A \cup \{i\})$ and $j \notin C$,
   counting $\binom{n - k}{k - 1}(n - k + 1) = k \binom{n - k + 1}{k}$ such events and obtaining
   degree bound $f = k\left[\binom{n}{k} - \binom{n - k + 1}{k}\right]$ in Equation (4)
   and Equation (8).
   However, this permits $j \in A \cup \{i\}$, where $E_{j, C}$ shares column $\mathbf{c}_j$ with
   $E_{i, A}$ and the events are not mutually independent.
   `Papers.arxiv_2208_14066.not_indep_colCoveredEvent_of_mem_support` verifies at
   $(n, k, d, w, t) = (5, 3, 1, 1, 3)$ with $i = 0$, $A = \{1, 2\}$, and $C = \{3, 4\}$ that
   $E_{0, \{1, 2\}}$ and $E_{1, \{3, 4\}} \cap E_{2, \{3, 4\}}$ satisfy
   $C \subseteq [1, 5] \setminus (A \cup \{i\})$ and $1, 2 \notin C$, yet have probabilities
   $5 / 9$, $1 / 3$, and joint probability $13 / 81 \neq (5 / 9)(1 / 3) = 15 / 81$. Requiring
   disjoint column supports $(C \cup \{j\}) \cap (A \cup \{i\}) = \emptyset$ yields
   $\binom{n - k}{k - 1}(n - 2k + 1) = k \binom{n - k}{k}$ independent events and repaired degree
   bound $k\left[\binom{n}{k} - \binom{n - k}{k}\right]$ (matching the degree bound in Theorem 3.3
   at $p = k$), proved in
   `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_lll_bound` and
   `Papers.arxiv_2208_14066.exists_min_length_isWeightedRunlengthSuperimposedCode_of_lll_bound`
   (and used in Corollaries 2.9–2.10 and Theorem 2.11), while
   `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_two_of_standBound` and
   `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_one_of_standBound` verify
   Equation (4) as written for $k = 2$ and $w = 1$. Additionally, while Definition 2.1 permits
   $k \ge 1$ and the statements omit explicit denominator-positivity constraints, the
   binomial-approximation bounds in Theorem 2.7, Remark 2.8, and Corollary 2.9 require $k \ge 2$ and
   $(w - 1) d + (w - 1) / 2 < t$ (and Equation (10) requires $(2 d + 1)(w - 1) < t$, holding for all
   $k \ge 1$): at $(k, n, d, w, t) = (1, 2, 1, 3, 4)$ (and $(1, 2, 1, 3)$ in Corollary 2.9) all
   bound conditions hold while any $(1, 2, 1, 3)$-code needs $t \ge 5$, and at
   $(k, n, d, w, t) = (2, 2, 1, 3, 1)$ negative denominators make all four LHS expressions
   $\le 1$ while $w = 3 > 1 = t$
   (`Papers.arxiv_2208_14066.counterexample_superimposed_k_one`,
   `Papers.arxiv_2208_14066.counterexample_cor_impBound_k_one`,
   `Papers.arxiv_2208_14066.counterexample_superimposed_neg_denom`).

3. **Parameter scopes $k \ge 2$ in Corollary 2.10 (`main.tex:236-252`) and $k \le n / e$ in Theorem 2.11 (`main.tex:265-272`, `arXiv:2208.14066v1`)**:
   While Definition 2.1 allows $k \ge 1$, the bound in Corollary 2.10 uses $k - 3/2 \ge 0$ when
   bounding the $(k e^k)^{1 / (k \ln(n/k))}$ factor. At $k = 1, d = 1$,
   `corImpBound2MainTerm 1 n 1` diverges to $-\infty$ as $n \to \infty$
   (`Papers.arxiv_2208_14066.not_corImpBound2_at_k_one`), whereas any $(1, n, 1)$-superimposed
   code with $n \ge 1$ requires $t \ge 1$. Moreover, Theorem 2.11 (`main.tex:265-270`) omits the
   assumption $k \le n / e$ stated in Corollary 2.10 (`main.tex:237`) and used in line 261
   ($w = k \ln(n/k)$); without $k \le n / e$, at $k = 2, n = 2$ one has
   `olgicaThmMainTerm 2 2 d = -2 * d → -∞` as $d \to \infty$ while every $(2, 2, d)$-code
   requires $t \ge 2$ (`Papers.arxiv_2208_14066.not_olgicaThm_without_exp_bound`). Under
   $k \le n / e$, Corollary 2.10 is proved for all $k \ge 2$
   (`Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_impBound2`,
   `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_impBound2_O1`), and Theorem 2.11 is
   proved both for $k \ge 2$ and in full $k \ge 1$ generality
   (`Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_olgicaThm_of_one_le`,
   `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_olgicaThm_O1`).

4. **Small-$k$ comparison $1 + (k - 1)(d + 1) \ge e k$ following Remark 2.12 (`main.tex:282`, `arXiv:2208.14066v1`)**:
   Line 282 states $1 + (k - 1)(d + 1) \ge e k$ for every $k, d \ge 2$. At $k = 2, d = 2$,
   $1 + 1 \cdot 3 = 4 < 2 e \approx 5.4366$
   (`Papers.arxiv_2208_14066.one_add_sub_one_mul_add_one_lt_exp_one_mul_two`).
   The exact sharp regions where the inequality holds are proved in
   `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one` ($k \ge 8, d \ge 2$),
   `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one_of_three_le` ($k \ge 3, d \ge 3$),
   `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one_of_four_le` ($k \ge 2, d \ge 4$),
   and `Papers.arxiv_2208_14066.exp_one_mul_sub_one_le_one_add_sub_one_mul_add_one` ($e(k - 1) \le 1 + (k - 1)(d + 1)$ for all $k \ge 1, d \ge 2$).

5. **Explicit Cheng bound following Theorem 2.13 and full-bound comparisons (`main.tex:287-301`, `arXiv:2208.14066v1`)**:
   Theorem 2.13 (`Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengExtension`) holds
   without $+ q$ or $+ (q + d)$ remainder terms for all $2 \le k \le n$. For the explicit Cheng
   bound following Theorem 2.13 (`main.tex:297-300`), at $(k, d) = (2, 1)$ one has
   `chengMaxRate 2 1 = 2 / 5` (`Papers.arxiv_2208_14066.chengMaxRate_two_one_eq`), so
   $(k - 1)/\ln 2 + d < 1 / B_{2, 1}$ and this explicit bound cannot hold within $+ O(1)$ of
   $L / B_k$ for small $(k, d)$
   (`Papers.arxiv_2208_14066.not_chengMaxRate_le_chengExplicitBound_add_const`). We prove the
   sharp unconditional $+ 2 L$ bound
   (`Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengExplicit_sharp`) and the
   zero-slack bound whenever $2 \le k \le d$
   (`Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengExplicit_of_le_d`). Similarly,
   the full-bound comparison between this explicit Cheng bound and Theorem 2.11 (line 301,
   qualified by "for $k$ sufficiently large") reverses at $(k, n, d) = (4, 11, 10)$
   (`Papers.arxiv_2208_14066.olgicaThmMainTerm_lt_chengExplicitBound_four_eleven_ten`), while
   the explicit Cheng bound strictly improves on Theorem 2.11 for $4 \le k$ whenever $d \le 2 k$
   (`Papers.arxiv_2208_14066.chengExplicitBound_lt_olgicaThmMainTerm_of_le`) or $91 k \le n$
   (`Papers.arxiv_2208_14066.chengExplicitBound_lt_olgicaThmMainTerm_of_large_n`), and
   Corollary 2.10 improves on the explicit Cheng bound for $25 k \le d$
   (`Papers.arxiv_2208_14066.corImpBound2MainTerm_le_chengExplicitBound_of_le`).

6. **Exponent $w(k - p + 1)$ and boundary conditions in Theorem 3.3 (Equation (16)) and Corollary 3.4 (Equation (20)) (`main.tex:325-358`, `arXiv:2208.14066v1`)**:
   In Equations (17)–(18) of the proof of Theorem 3.3, the probability of event $E_{B_1, B_2}$ is
   upper bounded by raising the single-column covering bound to the power $|B_1| = k - p + 1$.
   For $p < k$, covering events for distinct columns in $B_1$ are positively correlated because
   columns in $B_1$ can cover one another (e.g., when two columns in $B_1$ are equal). At
   $(k, n, d, p, w) = (2, 6, 1, 1, 1)$ and $t = 5$, Equation (16)
   evaluates to $9 e / 25 < 1$ and the ceiling in Equation (20)
   evaluates to $\lceil 3 \sqrt{e} \rceil = 5$ as the minimum positive integer solution, yet every
   $(2, 6, 1, 1, 1)$-selector requires distinct weight-$1$ columns and therefore $t \ge n = 6$
   (`Papers.arxiv_2208_14066.cols_le_length_of_isWeightedRunlengthSelector_two_one_one`,
   `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_unamended`,
   `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_min_int`, using
   `Papers.arxiv_2208_14066.selectorLLLBoundLHS`). Boundary necessity of $2 \le k$ and
   denominator positivity $(w - 1) d + (w - 1) / 2 < t$ is verified at $(1, 2, 1, 1, 3, 4)$,
   $(2, 2, 1, 2, 3, 1)$, and $(1, 2, 1, 1, 3)$ by
   `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_k_one`,
   `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_neg_denom`, and
   `Papers.arxiv_2208_14066.counterexample_cor_selBoundOnT_k_one`. Using the single-column
   covering bound replaces the exponent $w(k - p + 1)$ by $w$ in Theorem 3.3
   (`Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_of_lll_bound`,
   `Papers.arxiv_2208_14066.exists_min_length_isWeightedRunlengthSelector_of_lll_bound`) and
   $1 / (w(k - p + 1))$ by $1 / w$ in Corollary 3.4
   (`Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_ceil_bound`), while for $p = k$
   Equations (16) and (20) hold verbatim
   (`Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_self_of_llSelBound`,
   `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_self_ceil_bound`). Moreover,
   Corollary 3.5 holds verbatim with the exact $1 / (k - p + 1)$
   denominator and $e^{3 + 1/e}$ constant via a trimmed $q$-ary block expansion and inductive
   exponential-generating-function moment bound
   (`Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound`), yielding Equation (21)
   (`Papers.arxiv_2208_14066.exists_twoStage_selector_bound`).

## Section-to-Module Mapping

| Paper Section / Item (`main.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2208_14066`) |
| :--- | :--- | :--- |
| Section II, Definition 2.1 (lines 95–98): `(k, n, d)`-superimposed codes | `Papers/arxiv_2208_14066/Basic.lean` | `IsRunlengthVector`, `IsColIsolatedIn`, `IsRunlengthSuperimposedCode`, `isRunlengthSuperimposedCode_iff_embedding` |
| Section II, Definition 2.2 (lines 100–102): `(k, n, d, w)`-superimposed codes | `Papers/arxiv_2208_14066/Basic.lean` | `hammingWeight`, `IsWeightedRunlengthSuperimposedCode`, `isWeightedRunlengthSuperimposedCode_diagBoolMatrix`, `exists_isWeightedRunlengthSuperimposedCode_of_mul_le` |
| Section II, Lemma 2.3 (lines 106–116): enumerative formula for `d`-runlength weight-`w` binary vectors | `Papers/arxiv_2208_14066/Basic.lean` | `runlengthWeightFinset`, `runlengthWeightEquiv`, `card_runlengthWeightFinset` |
| Section II, Lemma 2.4 (lines 120–128): two-factor ratio inequality | `Papers/arxiv_2208_14066/BinomialBounds.lean` | `div_mul_sub_div_sub_le_sq` |
| Section II, Corollary 2.5 (Equation (1), lines 130–150): binomial-coefficient ratio upper bound | `Papers/arxiv_2208_14066/BinomialBounds.lean` | `choose_div_choose_le_pow`, `choose_div_choose_lt_pow` |
| Section II, Lemma 2.6 (lines 154–160): symmetric Lovász Local Lemma | `Papers/arxiv_2208_14066/SuperimposedBounds.lean` | `lovasz_local_lemma_symmetric_pos`, `lovasz_local_lemma_symmetric_pos_of_one_le`, `not_lovasz_local_lemma_unshifted_zero` |
| Section II, Theorem 2.7 (Equations (4), (6)–(8), lines 164–200): Lovász Local Lemma existence bound for `(k, n, d, w)`-superimposed codes | `Papers/arxiv_2208_14066/SuperimposedBounds.lean`, `Papers/arxiv_2208_14066/TwoStageGroupTesting.lean` | `card_coveredRunlengthFinset_div_le_choose_div`, `card_coveredRunlengthFinset_div_le_pow`, `not_indep_colCoveredEvent_of_mem_support`, `exists_isWeightedRunlengthSuperimposedCode_of_lll_bound`, `exists_min_length_isWeightedRunlengthSuperimposedCode_of_lll_bound`, `exists_isWeightedRunlengthSuperimposedCode_two_of_standBound`, `exists_isWeightedRunlengthSuperimposedCode_one_of_standBound`, `counterexample_superimposed_k_one`, `counterexample_superimposed_neg_denom` |
| Section II, Remark 2.8 (Equation (9), lines 202–207) and Equations (10)–(11) (lines 209–225): union bound and comparison with Agarwal et al. | `Papers/arxiv_2208_14066/SuperimposedBounds.lean` | `exists_isWeightedRunlengthSuperimposedCode_of_union_bound`, `exists_isWeightedRunlengthSuperimposedCode_of_union_bound_le`, `superimposed_ratio_le_olgica_ratio`, `exists_isWeightedRunlengthSuperimposedCode_of_olgica_bound`, `exp_mul_choose_sub_choose_le_mul_choose`, `exp_mul_choose_sub_choose_sub_le_mul_choose` |
| Section II, Corollary 2.9 (Equation (12), lines 226–234): combined LLL / union-bound exact ceiling length bound | `Papers/arxiv_2208_14066/ExplicitBounds.lean` | `weightedSuperimposedBoundReal`, `exists_isWeightedRunlengthSuperimposedCode_ceil_lll`, `exists_isWeightedRunlengthSuperimposedCode_of_le_bound`, `exists_isWeightedRunlengthSuperimposedCode_of_gt_bound`, `exists_isWeightedRunlengthSuperimposedCode_ceil_bound`, `counterexample_cor_impBound_k_one` |
| Section II, Corollary 2.10 (Equation (13), lines 236–252) and Theorem 2.11 (lines 265–272): explicit weight specialization with `+ O(1)` slack | `Papers/arxiv_2208_14066/ExplicitBounds.lean` | `explicitSuperimposedBound`, `corImpBound2MainTerm`, `olgicaThmMainTerm`, `explicitBoundO1Const`, `explicitSuperimposedBound_le_corImpBound2MainTerm`, `explicitSuperimposedBound_lt_olgicaThmMainTerm`, `exists_isRunlengthSuperimposedCode_explicitBound`, `exists_isRunlengthSuperimposedCode_impBound2`, `exists_isRunlengthSuperimposedCode_olgicaThm`, `exists_isRunlengthSuperimposedCode_explicitBound_O1`, `exists_isRunlengthSuperimposedCode_impBound2_O1`, `exists_isRunlengthSuperimposedCode_olgicaThm_O1`, `not_corImpBound2_at_k_one`, `exists_isRunlengthSuperimposedCode_olgicaThm_of_one_le`, `not_olgicaThm_without_exp_bound` |
| Section II, Remark 2.12 (lines 274–282): minimum-length lower bound `t ≥ min(n, 1 + (k - 1)(d + 1))` | `Papers/arxiv_2208_14066/BinomialBounds.lean` | `min_le_length_of_isRunlengthSuperimposedCode`, `cols_le_length_of_isRunlengthSuperimposedCode`, `exp_one_mul_le_one_add_sub_one_mul_add_one`, `exp_one_mul_le_one_add_sub_one_mul_add_one_of_three_le`, `exp_one_mul_le_one_add_sub_one_mul_add_one_of_four_le`, `one_add_sub_one_mul_add_one_lt_exp_one_mul_two` |
| Section II, Theorem 2.13 (Equation (14) and the explicit Cheng bound, lines 285–301): Cheng's `q`-ary block-expansion construction, maximum rate `B_k`, linear maximizer, verbatim remainder elimination, and full-bound comparisons | `Papers/arxiv_2208_14066/ChengBounds.lean`, `Papers/arxiv_2208_14066/ChengExplicitBounds.lean` | `chengRate`, `chengMaxRate`, `chengExplicitBound`, `chengExpandMatrix`, `chengExpandMatrixTrimmed`, `isRunlengthSuperimposedCode_chengExpandMatrix`, `exists_chengRate_eq_chengMaxRate`, `exists_isRunlengthSuperimposedCode_chengMaxRate`, `exists_isRunlengthSuperimposedCode_chengExplicit`, `chengMaximizer_linear_in_k`, `cheng_quad_coeff_lt_corImpBound2`, `cheng_quad_coeff_lt_olgica_limit`, `corImpBound2_dk_coeff_lt_cheng`, `exists_isRunlengthSuperimposedCode_chengExtension`, `exists_isRunlengthSuperimposedCode_chengExtension_of_le`, `chengMaxRate_two_one_eq`, `not_chengMaxRate_le_chengExplicitBound_add_const`, `exists_isRunlengthSuperimposedCode_chengExplicit_sharp`, `exists_isRunlengthSuperimposedCode_chengExplicit_of_le_d`, `corImpBound2MainTerm_le_chengExplicitBound_of_le`, `olgicaThmMainTerm_lt_chengExplicitBound_four_eleven_ten`, `chengExplicitBound_lt_olgicaThmMainTerm_of_le`, `chengExplicitBound_lt_olgicaThmMainTerm_of_large_n` |
| Section III, Definitions 3.1–3.2 (lines 309–323): `(k, n, d, p)`- and `(k, n, d, p, w)`-selectors and coalitional equivalence | `Papers/arxiv_2208_14066/Selectors.lean` | `isolatedColsIn`, `IsRunlengthSelector`, `isRunlengthSelector_iff_embedding`, `IsWeightedRunlengthSelector`, `isRunlengthSelector_iff_forall_coalition`, `isRunlengthSelector_iff_forall_disjoint_pairs` |
| Section III, Theorem 3.3 (Equations (16)–(19), lines 325–348): Lovász Local Lemma existence bound for `(k, n, d, p, w)`-selectors | `Papers/arxiv_2208_14066/Selectors.lean`, `Papers/arxiv_2208_14066/TwoStageGroupTesting.lean` | `selectorLLLBoundLHS`, `exists_isWeightedRunlengthSelector_of_lll_bound`, `exists_min_length_isWeightedRunlengthSelector_of_lll_bound`, `exists_isWeightedRunlengthSelector_self_of_llSelBound`, `cols_le_length_of_isWeightedRunlengthSelector_two_one_one`, `counterexample_th_LLSelectors_unamended`, `counterexample_th_LLSelectors_min_int`, `counterexample_th_LLSelectors_k_one`, `counterexample_th_LLSelectors_neg_denom` |
| Section III, Corollary 3.4 (Equation (20), lines 350–358): ceiling length bound for `(k, n, d, p, w)`-selectors | `Papers/arxiv_2208_14066/TwoStageGroupTesting.lean` | `exists_isWeightedRunlengthSelector_ceil_bound`, `exists_isWeightedRunlengthSelector_self_ceil_bound`, `counterexample_cor_selBoundOnT_k_one`, `rpow_inv_self_le_exp_inv_exp` |
| Section III, Corollary 3.5 (lines 364–376): verbatim closed-form explicit length bound for `(k, n, d, p)`-selectors | `Papers/arxiv_2208_14066/SelectorExplicitBounds.lean` | `trimmedChengExpandMatrix`, `isRunlengthSelector_trimmedChengExpandMatrix`, `exists_isRunlengthSelector_explicit_bound`, `exists_isRunlengthSelector_explicit_bound_logb`, `exists_isRunlengthSelector_explicit_bound_bigo`, `exists_isRunlengthSelector_explicit_bound_logb_bigo` |
| Section III-A, Lemma 3.6 (lines 381–394, Equation (21)): two-stage group testing with `(2k, n, d, k + 1)`-selectors | `Papers/arxiv_2208_14066/TwoStageGroupTesting.lean` | `syndromeVec`, `coveredCols`, `subset_coveredCols_syndromeVec`, `card_coveredCols_sdiff_le_of_isRunlengthSelector`, `card_coveredCols_sdiff_le_sub_of_card_eq`, `card_coveredCols_le_of_isRunlengthSelector`, `twoStage_candidate_pool_bounds`, `exists_twoStage_selector_bound`, `exists_twoStage_selector_bound_bigo` |
| Intended-domain non-vacuity witnesses (`t < n`) | `Papers/arxiv_2208_14066/TwoStageGroupTesting.lean` | `nonvacuity_superimposed_lll_and_bounds`, `nonvacuity_selectors_and_twoStage` |
