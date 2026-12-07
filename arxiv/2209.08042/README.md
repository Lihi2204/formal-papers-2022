# Decision Tree Complexity versus Block Sensitivity and Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Decision Tree Complexity versus Block Sensitivity and Degree* by Rahul Chugh, Supartha Podder, and Swagato Sanyal (`arXiv:2209.08042v1`).

## Source & Attribution

- **Title**: *Decision Tree Complexity versus Block Sensitivity and Degree*
- **Author(s)**: Rahul Chugh, Supartha Podder, Swagato Sanyal
- **Copyright**: Copyright © 2022 Rahul Chugh, Supartha Podder, Swagato Sanyal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08042 (`arXiv:2209.08042v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2209_08042` and are re-exported by [`Papers/arxiv_2209_08042.lean`](Papers/arxiv_2209_08042/):

- [`Basic.lean`](Papers/arxiv_2209_08042/Basic.lean): standard Boolean functions (`TRIBES`, `IND`, `MAJ`, composition `f ∘ g`), fractional block sensitivity `fbs`, minimum and maximin certificate complexities `C_min` and `C_min^*`, variable restriction/identification, and Proposition A.16 parts (1)–(8).
- [`Symmetric.lean`](Papers/arxiv_2209_08042/Symmetric.lean): Turán's sensitivity bound and the von Zur Gathen–Roche prime and asymptotic degree bounds for non-constant symmetric Boolean functions (Proposition A.16 (9)), together with a compiling 11-bit counterexample to the literal equality `bs(f) = s(f)` and the repaired bound `⌈(n + 1) / 2⌉ ≤ s(f) ≤ bs(f)`.
- [`GraphProperty.lean`](Papers/arxiv_2209_08042/GraphProperty.lean): graph properties on `n`-vertex simple graphs (`IsGraphProperty`), Lemma 1.2, Theorem 1.1, and a non-triviality witness via graph connectivity on 4 vertices.
- [`MaximinCertificate.lean`](Papers/arxiv_2209_08042/MaximinCertificate.lean): Lemma 1.8 (`D(f) ≤ C_min^*(f) (bs_0(f) + bs_1(f)) ≤ 2 C_min^*(f) bs(f)` and `D(f) ≤ C_min^*(f) deg(f)`).
- [`Alternation.lean`](Papers/arxiv_2209_08042/Alternation.lean): monotone paths, alternation number `alt(f)`, zebra functions and stripe decomposition (Observations 2.2 and 2.3, Propositions 4.2 and 4.4, Lemma 4.5), Theorem 1.3, Theorem 1.4, and a non-monotone, non-symmetric 3-bit zebra witness.
- [`CommunicationModels.lean`](Papers/arxiv_2209_08042/CommunicationModels.lean): bi-partition deterministic communication complexity `CC(f)`, Observation 1.5, decision tree rank `rank(f)`, subcube and parity decision trees `D^{sc}(f)` and `PDT(f)`, Proposition 6.1, and `CC(f) ≤ 2 PDT(f)`.
- [`Communication.lean`](Papers/arxiv_2209_08042/Communication.lean): Tal's degree composition theorem (Proposition 6.3), `deg(IND_{m + 2^m}) = m + 1`, `bs(f ∘ IND_{m + 2^m}) ≤ (m + 1) fbs(f)`, index-gadget lifting (Theorem 6.2), Theorem 1.6, and Theorem 1.7.

## Main Formalized Results

| Paper reference | Summary | Lean declaration (`Papers.arxiv_2209_08042.*`) |
| --- | --- | --- |
| Theorem 1.1 | `D(P) ≤ 8 bs(P)²`, `D(P) ≤ 8 deg(P)²` | `thm_graph_property` |
| Lemma 1.2 | `n ≤ 4 bs(P)`, `n ≤ 4 deg(P)` | `lemma_graph_key` |
| Theorem 1.3 (1)–(2) | `D(f) ≤ 2 bs(f)²`, `C(f) ≤ 4 deg(f)²` | `thm_zebra_d_bs`, `thm_zebra_c_deg` |
| Theorem 1.4 (1)–(2) | `D(f) ≤ 2 alt(f) bs(f)²`, `D(f) ≤ alt(f) deg(f)²` | `thm_k_alternation_d_bs`, `thm_k_alternation_d_deg` |
| Observation 1.5 | `CC(f) ≤ D(f)` and quadratic implications | `commComplexity_le_complexity`, `obs_cc_le_D` |
| Theorem 1.6 (1)–(2) | `CC` polylog-quadratic bounds imply `D` bounds | `thm_cc_deg_implication`, `thm_cc_bs_implication` |
| Theorem 1.7 | Same implications for `rank` and `PDT` | `thm_corollary_of_main_cc_rank`, `thm_corollary_of_main_cc_pdt` |
| Lemma 1.8 (1)–(2) | `D(f) ≤ 2 C_min^*(f) bs(f)`, `D(f) ≤ C_min^*(f) deg(f)` | `lemma_d_n_cstar_bs`, `lemma_d_n_cstar_deg` |
| Observations 2.2, 2.3 | Monotone path existence and restriction monotonicity | `obs_path`, `obs_alt_restr` |
| Proposition 4.2 | Path-independence of `alt_f(x)` for zebra functions | `prop_groundwork_for_stripes` |
| Proposition 4.4 (1)–(5) | Stripes partition, alternation, min/max points, closure | `prop_zebra_useful_facts_part1`, `part2`, `part3`, `part4_min`, `part4_max`, `part5` |
| Lemma 4.5 | `C(f_i) ≤ s(f) ≤ 2 deg(f)²` | `certificateComplexity_stripeThreshold_le_sensitivity`, `lemma_C_of_f_i` |
| Proposition 6.1 (1)–(2) | `CC ≤ 2 D^{sc} ≤ 2 D`, `rank ≤ D^{sc} ≤ rank (⌊log₂ n⌋ + 1)` | `prop_lifting_cc_subcube_dt`, `prop_lifting_rank_subcube` |
| Theorem 6.2 | `D(f) k ≤ 4 CC(f ∘ IND)`, `CC(f ∘ IND) ≤ D(f) (k + 1)` | `thm_lifting_gpw` |
| Proposition 6.3 | `deg(f ∘ g) = deg(f) deg(g)` | `prop_tal_deg_composition` |
| Section 6 composition bounds | `deg(IND_{m + 2^m}) = m + 1`, `bs(f ∘ IND) ≤ (m + 1) fbs(f)` | `degree_indexFunc`, `blockSensitivity_compose_indexFunc_le` |
| Proposition A.16 (1)–(8) | Chain, polynomial bounds, restriction, identification | `prop_basic_facts_chain`, `prop_basic_facts_poly`, `prop_basic_facts_restrict`, `prop_basic_facts_identify` |
| Proposition A.16 (9) | Symmetric `s`, `bs` (repaired), and `deg = n - o(n)` | `ceil_half_succ_le_sensitivity_of_isSymmetric`, `ceil_half_succ_le_blockSensitivity_of_isSymmetric`, `prime_sub_one_le_degree_of_isSymmetric`, `degree_symmetric_asymptotic` |

## Formalization Notes

- **Proposition A.16 (9) (`arXiv:2209.08042v1`)**: The preprint states that every non-constant symmetric Boolean function $f : \{0,1\}^n \to \{0,1\}$ satisfies $\mathrm{bs}(f) = \mathrm{s}(f) \ge \lceil (n + 1)/2 \rceil$. While Turán's lower bound $\mathrm{s}(f) \ge \lceil (n + 1)/2 \rceil$ and the resulting inequality $\mathrm{bs}(f) \ge \mathrm{s}(f) \ge \lceil (n + 1)/2 \rceil$ hold unconditionally, the literal equality $\mathrm{bs}(f) = \mathrm{s}(f)$ does not hold for all non-constant symmetric functions. On $n = 11$ bits, the symmetric function $f(x) = \mathbf{1}_{|x| \notin \{5, 6\}}$ (`Papers.arxiv_2209_08042.symmetricBsNeSCounterexample`) has sensitivity $\mathrm{s}(f) = 7$ (attained at weights $4$ and $7$), whereas on any weight-$5$ input flipping any of the five $1$-bits individually or any of three disjoint pairs of $0$-bits flips $f$, giving $\mathrm{bs}(f) \ge 8 > 7 = \mathrm{s}(f)$. This counterexample is formally proved in `Papers.arxiv_2209_08042.exists_isSymmetric_not_isConst_blockSensitivity_ne_sensitivity`, and the repaired inequality $\lceil (n + 1)/2 \rceil \le \mathrm{s}(f) \le \mathrm{bs}(f)$ is proved in `ceil_half_succ_le_sensitivity_of_isSymmetric` and `ceil_half_succ_le_blockSensitivity_of_isSymmetric`; only the lower bound $\lceil (n + 1)/2 \rceil \le \mathrm{bs}(f)$ is used downstream in Lemma 1.2 and Theorem 1.1.
