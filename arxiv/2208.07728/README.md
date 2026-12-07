# Simple Deterministic $\mathcal{O}(n \log n)$ Algorithm Finding a Solution of Erdős–Ginzburg–Ziv Theorem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2208.07728v2` by Seokhwan Choi, Hanpil Kang, and Dongjae Lim.

## Source & Attribution

- **Title**: *Simple deterministic O(n log n) algorithm finding a solution of Erd\H{o}s-Ginzburg-Ziv theorem*
- **Author(s)**: Seokhwan Choi, Hanpil Kang, Dongjae Lim
- **Copyright**: Copyright © 2022 Seokhwan Choi, Hanpil Kang, Dongjae Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07728 (`arXiv:2208.07728v2`); arXiv cs.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, algorithmic procedures, and the
tree example of Figure 1 in `arXiv:2208.07728v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 1 (`Papers/arxiv-2208.07728/Section1PrimeAndComposite.lean`)**:
  - Formalizes Erdős–Ginzburg–Ziv solutions as both $n$-element index subsets
    (`IsEgzSolution`) and $0$–$1$ indicator arrays (`IsEgzIndicator`), together with the
    proposition $\mathrm{EGZ}(n)$ (`EgzProp`) and its equivalence with nonemptiness of the
    canonical zero-sum subsequence family `AddCommMonoid.zeroSumSubseqs` over `ZMod n`.
  - Formalizes remainder sorting modulo $p$ (`modRem`, `IsModSorted`, `exists_perm_isModSorted`),
    contiguous equal-remainder windows (`windowFinset`,
    `isEgzSolution_windowFinset_of_isModSorted`), paired differences $d_j = b_{j+p} - b_j$
    (`pairDiff`), prefix remainder sets $S_i$ (`prefixRemainderSet`), and modular sumsets
    $X \oplus_p Y$ (`modSumset`).
  - Proves **Lemma 1** (`prefixRemainderSet_succ`: $S_i = S_{i-1} \oplus_p \{0, d_{i-1}\}$),
    **Lemma 2** (`ssubset_modSumset_pair`: $S \subsetneq S \oplus_p \{0, a\}$ for nonempty proper
    subsets $S \subsetneq \mathbb{Z}/p\mathbb{Z}$ and $p \nmid a$, alongside the counterexamples
    `not_ssubset_modSumset_univ` and `lemma2_literal_counterexample` for $S = \mathrm{univ}$),
    **Lemma 3** (`le_card_prefixRemainderSet`: $|S_i| \ge i$), **Theorem 1** (`egzProp_prime`:
    $\mathrm{EGZ}(p)$ for prime $p$), **Theorem 2** (`egzProp_mul`:
    $\mathrm{EGZ}(p) \wedge \mathrm{EGZ}(q) \to \mathrm{EGZ}(p q)$), and **Theorem 3**
    (`egzProp_of_pos`: $\mathrm{EGZ}(n)$ for all $n \ge 1$).
- **Subsection 2.1 (`Find_t`: `Papers/arxiv-2208.07728/Section2FindT.lean`)**:
  - Formalizes the subset chain $T_1 \subset T_2 \subset \dots \subset T_p$ with $T_i \subseteq S_i$
    and $|T_i| = i$ (`insert_step_subset_prefixRemainderSet`) and the modified binary search
    dichotomy (`exists_boundary_in_Ico`, `midpoint_search_dichotomy`).
  - Formalizes the extended Euclidean algorithm for $d^{-1} \bmod p$ (`extGcd`, `extGcd_bezout`,
    `euclidSteps`, `euclidSteps_le_two_mul_log`, `modInv`, `modInv_eq_inv`), **Procedure 1
    (`Find_t`)** (`findTInitL`, `findTInitH`, `findTLoop`, `findT`, `findTSteps`, `findTTimeCost`),
    and **Theorem 4** (`findT_correct`, `findTLoop_steps_le_clog`, `findTSteps_le_clog`,
    `findTSteps_le_log`, `findTTimeCost_le`, `findTTimeCost_le_mul_log`, `findTWorstCaseTime`,
    `findTWorstCaseTime_le`, `findTWorstCaseTime_isBigO`), establishing functional correctness,
    $\lceil \log_2(h - l) \rceil \le \lceil \log_2(2p) \rceil$ loop iterations, and
    $\mathcal{O}(\log p)$ worst-case total time complexity.
- **Subsection 2.1 (`EGZ_prime`: `Papers/arxiv-2208.07728/Section2PrimeAlgorithm.lean`)**:
  - Formalizes the single-element swap tree representation (`choiceFinset_insert_eq_swap`,
    `sum_choiceFinset_insert_mod`), verifies **Figure 1** (`figure1_tree_verification`,
    `figure1_c5_erratum`, `figure1_egzPrimeRunSteps`, `figure1_egzPrime_eq`) on $p = 5$ and
    $A = [0, 1, 6, 2, 7, 3, 8, 4, 9]$, and formalizes **Procedure 2 (`EGZ_prime`)** with
    parent-pointer backtracking (`EgzPrimeLoopState`, `egzPrimeRunSteps`, `egzPrimeBacktrack`,
    `egzPrimeBacktrack_spec`, `egzPrime`, `egzPrimeFindTCalls`, `egzPrimeTimeCost`,
    `egzPrime_isEgzIndicator`, `egzPrime_calls_findT_le`, `egzPrimeTimeCost_le`,
    `egzPrimeTimeCost_le_mul_log`).
- **Subsections 2.2–2.3 (`Papers/arxiv-2208.07728/Section2CompositeAndComplexity.lean`)**:
  - Formalizes the rolling $(p - 1)$-element pool extraction, correctness, and elementary step
    count of **Procedure 3 (`EGZ_composite`)** (`egzCompositePoolSteps`, `egzComposite`,
    `egzComposite_isEgzIndicator`, `egzCompositeStepWork`, `egzCompositePoolWork`,
    `egzCompositeTimeSteps`) and the full recursive solver **Procedure 4 (`EGZ`)** (`egzAlg`,
    `egzAlg_isEgzIndicator`, `egzAlg_isEgzSolution`, `egzAlg_mem_zeroSumSubseqs`, `egzTimeSteps`).
  - Proves **Theorem 5** (`hasDerivAt_mul_log_div_sub_one`, `deriv_mul_log_div_sub_one_nonneg`,
    `monotoneOn_mul_log_div_sub_one`, `sub_one_mul_log_sub_le_zero`,
    `egz_composite_recurrence_identity`, `egz_composite_recurrence_step`,
    `egz_time_bound_of_recurrence`, `egzTimeSteps_le_mul_log_sub`, `egzWorstCaseTime`,
    `egzWorstCaseTime_le_mul_log_sub`, `egzWorstCaseTime_isBigO`), establishing monotonicity of
    $x \mapsto \frac{x \log x}{x - 1}$ on $[2, \infty)$, the inequality
    $(q - 1) p \log p - (p - 1) q \log q \le 0$ for $2 \le p \le q$, and the strong-induction
    worst-case bound $T(n) \le \frac{35}{\ln 2} n \log n - 11 n = \mathcal{O}(n \log n)$.

## Formalization Notes

- **Lemma 2 (`egz.tex`, lines 128–136, `arXiv:2208.07728v2`)**:
  The displayed statement writes "For non-empty subset $S$ of $\{0, 1, \cdots, p-1\}$ and integer
  $a$ which is not multiple of $p$, $S \subsetneq S \oplus_p \{0, a\}$" without explicitly stating
  $S \neq \{0, 1, \dots, p - 1\}$ ($|S| < p$). In the proof on line 136, the authors explicitly
  invoke properness ("$S$ is non-trivial subset of $\{0, 1, \cdots, p - 1\}$, so there exists
  $x, y \in \{0, 1, \cdots, p - 1\}$ such that $x \in S$ and $y \not\in S$"), and in Lemma 3
  (lines 153–155) they explicitly case-split on $|S_{i-1}| = p$ versus $|S_{i-1}| \neq p$. The
  counterexample for $S = \mathbb{Z}/p\mathbb{Z}$ is verified in
  `Papers.arxiv_2208_07728.not_ssubset_modSumset_univ` and
  `Papers.arxiv_2208_07728.lemma2_literal_counterexample`, and the repaired theorem with
  `hproper : S ≠ Finset.univ` is proved in `Papers.arxiv_2208_07728.ssubset_modSumset_pair`.
- **Figure 1 (`egz.tex`, line 264, `arXiv:2208.07728v2`)**: For
  $p = 5$ and $A = \{0, 1, 6, 2, 7, 3, 8, 4, 9\}$, node $i = 5$ ($t_5 = 0$) is obtained from
  $C_3 = \{0, 8, 6, 2, 7\}$ by replacing $b_4 = 2$ with $b_9 = 9$, giving
  $C_5 = \{0, 8, 6, 9, 7\}$ with sum $30 \equiv 0 \pmod{5}$; the figure prints `4` instead of
  `9`. Verified in `Papers.arxiv_2208_07728.figure1_c5_erratum` and
  `Papers.arxiv_2208_07728.figure1_egzPrime_eq`.
