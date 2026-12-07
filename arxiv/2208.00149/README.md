# Vector Valued Switching in Signed Graphs (`arXiv:2208.00149`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shahul Hameed K, Albin Mathew, Germina K A, and Thomas Zaslavsky, *Vector Valued Switching in Signed Graphs* (`arXiv:2208.00149`, submitted 2022-07-30).

## Formalization Notes

The following discrepancies were identified in the compiled source `main.tex` (`arXiv:2208.00149`, submitted 2022-07-30). Each discrepancy is repairable; in every case, both a counterexample to the literal statement and a sharp amended theorem are formalized under standard Lean axioms in `Papers/arxiv_2208_00149/`.

1. **Theorem 2.4 (, part 2, `main.tex:167`) vs. Definition 2.3 (`main.tex:158`)**
   - **Note**: Definition 2.3 (`main.tex:158`) defines $\operatorname{sbdim}(\Sigma) = 1$ whenever $\Sigma$ is all-positive. Under this override, every all-positive signed graph—for example, $+K_2$—satisfies $\operatorname{sbdim}(\Sigma) = 1$, contradicting the literal "if and only if" five-graph list $K_1, K_1 \cup K_1, K_1 \cup K_1 \cup K_1, -K_2, -K_2 \cup K_1$ in Theorem 2.4 (`main.tex:167`).
   - **Formalized counterexample**: `Papers.arxiv_2208_00149.thm4_sbdim_counterexample` (`Papers/arxiv_2208_00149/Switching.lean`) shows that $+K_2$ has $\operatorname{sbdim}(+K_2) = 1$ while not being isomorphic to any of the five listed graphs.
   - **Formalized adjusted formulations**: `Papers.arxiv_2208_00149.thm4_hasStrongKPositive_one_iff` proves that the exact five-graph list characterizes the existence of a strongly $1$-positive switching function (equivalently `pureSbdim S = 1`), and `Papers.arxiv_2208_00149.thm4_sbdim_repaired` proves that under Definition 2.3, $\operatorname{sbdim}(\Sigma) = 1$ if and only if $\Sigma$ is all-positive or isomorphic to $-K_2$ or $-K_2 \cup K_1$.

2. **Remark 2.10 (`main.tex:283-285`)**
   - **Note**: To illustrate that strong balancing dimension need not equal the maximum over connected components, the remark claims that $3 C_3^-$ (three disjoint copies of the negative triangle, $9$ vertices) admits no injective switching function into $\Omega^3$. In fact, $|\Omega^3 \setminus \{0\}| = 26 \ge 9$, and an explicit injective $3$-positive switching function into $\Omega^3$ exists, so $\operatorname{sbdim}(3 C_3^-) = 3 = \operatorname{sbdim}(C_3^-)$.
   - **Formalized counterexample**: `Papers.arxiv_2208_00149.rmk_three_C3_counterexample` (`Papers/arxiv_2208_00149/CyclesAndWheels.lean`) constructs an explicit injective $3$-positive switching `threeC3Zeta` and proves `sbdim (disjointCopies 3 (negCycle 3)) = 3`.
   - **Formalized adjusted formulations**: The qualitative conclusion—that $\operatorname{sbdim}$ of a disconnected signed graph can strictly exceed the maximum $\operatorname{sbdim}$ of its components—holds via `Papers.arxiv_2208_00149.rmk_sbdim_components_counterexample_C4` ($\operatorname{sbdim}(3 C_4^-) \ge 3 > 2 = \operatorname{sbdim}(C_4^-)$) and `Papers.arxiv_2208_00149.rmk_sbdim_components_counterexample_9C3` ($\operatorname{sbdim}(9 C_3^-) \ge 4 > 3 = \operatorname{sbdim}(C_3^-)$).

3. **Theorem 2.12 (, `main.tex:319-321`)**
   - **Note**: The inequalities $\operatorname{bdim}(\Sigma) \le m$ and $\operatorname{sbdim}(\Sigma) \le m$ fail when $m = 0$ (an edgeless graph), because $\operatorname{bdim}(\Sigma) \ge 1$ by Definition 2.1 (`main.tex:146`).
   - **Formalized counterexample**: `Papers.arxiv_2208_00149.thm7_counterexample_zero_edges` (`Papers/arxiv_2208_00149/Bounds.lean`) verifies that $K_1$ has $m = 0$ edges while $\operatorname{bdim}(K_1) = \operatorname{sbdim}(K_1) = 1$.
   - **Formalized adjusted formulation**: Requiring $m \ge 1$ yields `Papers.arxiv_2208_00149.thm7` (together with `thm7_bdim_le_edges`, `thm7_pureSbdim_le_edges`, and `thm7_sbdim_le_edges`).

4. **Theorem 2.14 (, `main.tex:379-384`)**
   - **Note**: The stated lower bound $\operatorname{bdim}(\Sigma) \ge \lambda^{-1}(\lceil \frac{1}{2}\omega(G) \rceil)$ is false for ordinary balancing dimension $\operatorname{bdim}$ because a positive $k$-switching function need not be injective on a clique (vertices joined by a positive edge may be assigned the same vector). This fails both for balanced graphs (e.g., $+K_3$ has $\operatorname{bdim} = 1 < 2 = \lambda^{-1}(2)$) and for unbalanced graphs (e.g., $K_{27}$ with one negative edge is unbalanced with $\operatorname{bdim} = 3$, whereas $2\lambda(3) \le 3^3 - 1 = 26$, so $\lambda(3) \le 13 < 14 = \lceil 27/2 \rceil$ and $\lambda^{-1}(14) \ge 4 > 3$).
   - **Formalized counterexamples**: `Papers.arxiv_2208_00149.cliquebound_counterexample_allPos` and `Papers.arxiv_2208_00149.cliquebound_counterexample_unbalanced` (`Papers/arxiv_2208_00149/Bounds.lean`).
   - **Formalized adjusted formulations**: The proof's argument holds for injective positive switching functions: unconditionally for `pureSbdim` (`Papers.arxiv_2208_00149.cliquebound_pureSbdim`) and for `sbdim` whenever $\Sigma$ is not all-positive (`Papers.arxiv_2208_00149.cliquebound_sbdim`).

5. **Theorem 2.16 (, `main.tex:407-409`)**
   - **Note**: Under the all-positive override in Definition 2.3 (`main.tex:158`), an all-positive signed graph with $n \ge 3$ non-isolated vertices (such as $+K_3$) has $\operatorname{sbdim}(+K_3) = 1 < \log_3(4)$, contradicting the literal statement $\operatorname{sbdim}(\Sigma) \ge \log_3(n+1)$ without an exclusion for all-positive graphs.
   - **Formalized counterexample**: `Papers.arxiv_2208_00149.logbound_counterexample_allPos` (`Papers/arxiv_2208_00149/Bounds.lean`).
   - **Formalized adjusted formulations**: `Papers.arxiv_2208_00149.logbound_pureSbdim` (unconditional for `pureSbdim`, along with `logbound_nat_pureSbdim`) and `Papers.arxiv_2208_00149.logbound_sbdim` (for `sbdim` assuming `¬ IsAllPos S`).

6. **Table of $\bar{\nu}(n)$ (`main.tex:513-517`)**
   - **Note**: Three entries in the printed table of $\bar{\nu}(n)$ are incorrect: the table reports $\bar{\nu}(2) = 2$, $\bar{\nu}(6) = 5$, and $\bar{\nu}(7) = 5$. In fact, $\nu(1) = 2$ (witnessed by $\{(1), (-1)\} \subset \Omega^1$) gives $\bar{\nu}(2) = 1$; and $\nu(5) = \nu(6) = 5$ together with $\nu(7) = 8$ give $\bar{\nu}(6) = 7$ and $\bar{\nu}(7) = 7$ (already $\bar{\nu}(7) \ge 6$ follows from Lemma 3.12's bound $\bar{\nu}(n) \ge n - 1$).
   - **Formalized corrections**: `Papers.arxiv_2208_00149.nu_one`, `nu_five`, `nu_six`, `nu_seven`, `nuBar_two`, `nuBar_six`, `nuBar_seven`, and `six_le_nuBar_seven` (`Papers/arxiv_2208_00149/NIP.lean`).

## Source & Attribution

- **Title**: *Vector Valued Switching in Signed Graphs*
- **Author(s)**: Shahul Hameed K, Albin Mathew, Germina K A, Thomas Zaslavsky
- **Copyright**: Copyright © 2022 Shahul Hameed K, Albin Mathew, Germina K A, Thomas Zaslavsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00149 (`arXiv:2208.00149v3`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, example, remark, and conclusion of `main.tex` is formalized in `namespace Papers.arxiv_2208_00149` on top of the canonical carriers `SimpleGraph.SignedGraph` (`PaperLib.Combinatorics.SignedGraph.Simple`), `EuclideanSpace ℝ (Fin k)`, `SimpleGraph.cycleGraph`, and `SimpleGraph.cliqueNum`. All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

Six local discrepancies in the compiled preprint—affecting Theorem 2.4 (`thm4`), Remark 2.10 (`3 C_3^-`), Theorem 2.12 (`thm7`), Theorem 2.14 (`cliquebound`), Theorem 2.16 (`logbound`), and the $\bar{\nu}(n)$ table—are documented in `## Formalization Notes` and proved via explicit counterexamples together with sharp amended theorems.

## Module Structure

- [`Papers/arxiv_2208_00149.lean`](Papers/arxiv_2208_00149/): Root umbrella importing all six paper modules.
- [`Papers/arxiv_2208_00149/Defs.lean`](Papers/arxiv_2208_00149/Defs.lean): Ternary alphabet `Ω = {-1, 0, 1}` (`IsOmegaCoord`, `IsOmegaVec`), inner product `dotProd` and Euclidean embedding `toEuclidean`, `walkSign`, `IsBalanced`, `IsAntibalanced`, `IsAllPos`, `IsKSwitching`, `switchByVec`, `IsKPositive`, `IsStrongKPositive`, `bdim`, `pureSbdim`, `sbdim`, and `SignedEmb`.
- [`Papers/arxiv_2208_00149/Switching.lean`](Papers/arxiv_2208_00149/Switching.lean): Section 1 (`thm1_isBalanced_iff`, `isAntibalanced_iff_exists_switchBy_toAllNeg`, `rmk_zero`, `thm2`) and Section 2.1 (`lem_up`, incidence-matrix construction `incidenceVec`, `thm4_bdim`, `thm4_hasStrongKPositive_one_iff`, `thm4_sbdim_counterexample`, `thm4_sbdim_repaired`, `thm5_bdim_one_switching`, `thm5_bdim_switchBy`, `thm6_bdim_le_of_emb`, `thm6_sbdim_le_of_emb`, `thm_components`, `thm9_add_pendant`).
- [`Papers/arxiv_2208_00149/Bounds.lean`](Papers/arxiv_2208_00149/Bounds.lean): Section 2.2 (`thm7_counterexample_zero_edges`, `thm7`, `ex_fig4`, `negtriangle`, `maxNonOrthogLines`, `maxNonOrthogVecs_eq_two_mul`, `maxNonOrthogLines_two`, `lambdaInv`, `cliquebound_counterexample_allPos`, `cliquebound_counterexample_unbalanced`, `cliquebound_pureSbdim`, `cliquebound_sbdim`, `logbound_pureSbdim`, `logbound_sbdim`, `logbound_counterexample_allPos`, `ex_negCycle8_logbound`).
- [`Papers/arxiv_2208_00149/CyclesAndWheels.lean`](Papers/arxiv_2208_00149/CyclesAndWheels.lean): Section 2.1 examples/remarks (`ex1_C4`, `card_omega2_neg_dotProd_eq_three`, `rmk_fig2_fig3_sbdim_not_one_switching_invariant`, `rmk_three_C3_counterexample`, `rmk_sbdim_components_counterexample_C4`, `rmk_sbdim_components_counterexample_9C3`) and Section 3.1 (`prop_lem1`, `rmk_C3_sbdim`, `ex2_unicyclic`, `prop1_antibalanced_wheel`, `rmk_W4_sbdim`).
- [`Papers/arxiv_2208_00149/NIP.lean`](Papers/arxiv_2208_00149/NIP.lean): Section 3.2 NIP sets (`IsNIPSet`, `IsNIPOmegaSet`), Lemma 3.10 (`lem4`, `lem4_ncard`, `lem4_euclidean`, `lem4_omega`), extremal functions `nu` and `nuBar`, Lemma 3.12 (`lem_NIPnu_iff`, `lem_NIPnu_lower`), Hadamard-parity bound (`nu_le_of_mod_four_ne_three`), and complete exact table values and corrections (`nu_one`, `nu_two`, `nu_three`, `nu_four`, `nu_five`, `nu_six`, `nu_seven`, `nuBar_two`, `nuBar_three`, `nuBar_four`, `nuBar_five`, `nuBar_six`, `nuBar_seven`, `nuBar_eight`, `six_le_nuBar_seven`).
- [`Papers/arxiv_2208_00149/CompleteAndNIP.lean`](Papers/arxiv_2208_00149/CompleteAndNIP.lean): Section 3.2 complete and antibalanced signed graphs (`exists_negTriangle_of_unbalanced_complete`, `bdim_ge_three_of_unbalanced_complete`, `ex_knone`, `ex_lem3`, `ex_neg_bipartite`, `ex_neg_tree_sbdim`, `ex_neg_odd_cycle`, `thm8`, `thm8_sbdim_allNeg`, `ex_knsw`, `conclusion1_bdim_not_k_switching_invariant`, `ex_knsw_changes_cycle_sign`, `conclusion2_k_switching_changes_cycle_sign`).

## Paper-to-Lean Index

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2208_00149.*`) |
|---|---|
| Theorem 1.1 (`thm1`, L118) | `thm1_isBalanced_iff`, `isAntibalanced_iff_exists_switchBy_toAllNeg` |
| Definition 1.2 (L126) | `IsKSwitching`, `switchByVec` |
| Remark 1.3 (`zero`, L130) | `rmk_zero` |
| Theorem 1.4 (`thm2`, L136) | `thm2` |
| Definition 2.1 (L146) | `IsKPositive`, `HasKPositive`, `bdim` |
| Lemma 2.2 (`up`, L150) | `lem_up` |
| Definition 2.3 (L157) | `IsStrongKPositive`, `HasStrongKPositive`, `pureSbdim`, `sbdim` |
| Theorem 2.4 (`thm4`, L165) | `thm4_bdim`, `thm4_hasStrongKPositive_one_iff`, `thm4_sbdim_counterexample`, `thm4_sbdim_repaired` |
| Example 2.5 (`ex1`, Fig. 1, L175) | `ex1_C4` |
| Theorem 2.6 (`thm5`, L201) | `thm5_bdim_one_switching`, `thm5_bdim_switchBy` |
| Remark 2.7 (Figs. 2–3, L206) | `card_omega2_neg_dotProd_eq_three`, `rmk_fig2_fig3_sbdim_not_one_switching_invariant` |
| Theorem 2.8 (`thm6`, L268) | `thm6_bdim_le_of_emb`, `thm6_pureSbdim_le_of_emb`, `thm6_sbdim_le_of_emb` |
| Theorem 2.9 (L274) | `thm_components`, `thm_components_exists` |
| Remark 2.10 (L283) | `rmk_three_C3_counterexample`, `rmk_sbdim_components_counterexample_C4`, `rmk_sbdim_components_counterexample_9C3` |
| Theorem 2.11 (`thm9`, L286) | `thm9_add_pendant` |
| Incidence matrix Properties (i)–(ii) (L293) | `incidenceVec_property_i`, `incidenceVec_property_ii`, `incidenceVec_isKPositive` |
| Theorem 2.12 (`thm7`, L319) | `thm7_counterexample_zero_edges`, `thm7`, `thm7_bdim_le_edges`, `thm7_sbdim_le_edges` |
| Example 2.13 (Fig. 4, L327) | `ex_fig4` |
| $\lambda(k)$ & Theorem 2.14 (`cliquebound`, L377) | `maxNonOrthogLines`, `maxNonOrthogVecs_eq_two_mul`, `maxNonOrthogLines_two`, `cliquebound_counterexample_allPos`, `cliquebound_counterexample_unbalanced`, `cliquebound_pureSbdim`, `cliquebound_sbdim` |
| Theorem 2.15 (`negtriangle`, L388) | `negtriangle` |
| Theorem 2.16 (`logbound`, L407) & $C_8^-$ (L415) | `logbound_counterexample_allPos`, `logbound_pureSbdim`, `logbound_sbdim`, `ex_negCycle8_logbound` |
| Proposition 3.1 (`lem1`, L425) | `prop_lem1` |
| Remark 3.2 (L438) | `rmk_C3_sbdim` |
| Example 3.3 (`ex2`, L444) | `ex2_unicyclic` |
| Proposition 3.4 (`prop1`, L449) & Remark 3.5 (L459) | `prop1_antibalanced_wheel`, `rmk_W4_sbdim` |
| Unbalanced complete graphs (L465) | `exists_negTriangle_of_unbalanced_complete`, `bdim_ge_three_of_unbalanced_complete` |
| Example 3.6 (`knone`, L466) | `ex_knone` |
| Example 3.7 (`lem3`, L471) | `ex_lem3` |
| Example 3.8 (L482) | `ex_neg_bipartite`, `ex_neg_tree_sbdim`, `ex_neg_odd_cycle` |
| Definition 3.9 & Lemma 3.10 (`lem4`, L491) | `IsNIPSet`, `IsNIPOmegaSet`, `lem4`, `lem4_ncard`, `lem4_euclidean`, `lem4_omega` |
| Definition 3.11 & Tables (L498) | `nu`, `nuBar`, `nu_le_of_mod_four_ne_three`, `nu_one`–`nu_seven`, `nuBar_two`–`nuBar_eight`, `six_le_nuBar_seven` |
| Lemma 3.12 (`NIPnu`, L520) | `lem_NIPnu_iff`, `lem_NIPnu_lower` |
| Theorem 3.13 (`thm8`, L529) | `thm8`, `thm8_sbdim_allNeg` |
| Example 3.14 (`knsw`, L537) & Conclusions 1–2 (L541) | `ex_knsw`, `conclusion1_bdim_not_k_switching_invariant`, `ex_knsw_changes_cycle_sign`, `conclusion2_k_switching_changes_cycle_sign` |
