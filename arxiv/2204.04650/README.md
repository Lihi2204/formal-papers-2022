# Maximum Principal Ratio of the Signless Laplacian of Graphs (`arXiv:2204.04650`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Maximum principal ratio of the signless Laplacian of graphs*
- **Author(s)**: Lele Liu, Shengming Hu, Changxiang He
- **Copyright**: Copyright © 2022 Lele Liu, Shengming Hu, Changxiang He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.04650 (`arXiv:2204.04650v1`); DOI: https://doi.org/10.1016/j.laa.2022.08.026; *Linear Algebra and its Applications* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the compiled LaTeX manuscript `main.tex` (`arXiv:2204.04650`), covering all definitions, lemmas, claims, remarks, and theorems of Sections 1–3, culminating in Theorem 1.1 (`thm_Main`): for sufficiently large $n$, every connected graph $G$ on $n$ vertices maximizing the signless Laplacian principal ratio $\gamma(G)$ is a kite graph $P_k \cdot K_{n-k+1}$.

All declarations in `Papers/arxiv_2204_04650/` live inside `namespace Papers.arxiv_2204_04650` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.signlessLapMatrix`, `SimpleGraph.signlessLapSpectralRadius`, and Perron–Frobenius theory for irreducible nonnegative matrices).

Concrete existence and non-vacuity of extremal connected graphs on `Fin n` are proved in `exists_isMaxPrincipalRatio` and `exists_isMaxPrincipalRatio_isKiteGraph` (`Main.lean`).

## Section-to-Module Mapping

| Paper Section | Source Items (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1–§2 | Perron–Frobenius for $Q(G)$, $\gamma(G) \ge 1$ with equality iff regular, kite graphs $P_r \cdot K_s$, $\sigma(q)$, $U_i(q)$ | `Defs.lean` | `principalQVec`, `normalizedQVec`, `principalRatio`, `principalRatio_ge_one`, `principalRatio_eq_one_iff`, `kiteGraph`, `IsKiteGraph`, `IsShortestPath`, `IsPendantPath`, `sigma`, `USeq`, `IsMaxPrincipalRatio` |
| §2, §3 intro | Lemma 2.1, Remark 2.1, Lemma 2.2, $q_1(G) > 4$ | `Preliminaries.lean` | `lem_gamma`, `lem_gamma_eq_of_pendantPath`, `kiteGraph_principalRatio_eq`, `lem_bound_Ui`, `lem_bound_Ui_strict`, `extremal_q_gt_four` |
| §3.1 | Lemma 3.1, Lemma 3.2, Lemma 3.3, Lemma 3.4 | `Auxiliary.lean` | `lem_auxiliary_results_deg`, `lem_auxiliary_results_neighborFinset`, `lem_auxiliary_results_q`, `lem_auxiliary_results_pendant`, `lem_n_k_value`, `lem_x_norm_of_bounds`, `lem_x_norm`, `lem_U_bound` |
| §3.2 | Claim 3.1, Claim 3.2, Lemma 3.5 | `DegreeVk2.lean` | `claim_sum_x_lt_one`, `claim_degree_k_2_le_three`, `lem_degree_k_2_eq_two` |
| §3.3 (part 1) | Claim 3.3, Claim 3.4, Claim 3.5, Lemma 3.6, Lemma 3.7 | `SmallQ.lean` | `claim_xu_large`, `claim_exists_nonadj_C`, `claim_xplus_sub_x`, `lem_small_q_of_deg_k2`, `lem_xk_1_upper_bound_of_deg_k2` |
| §3.3 (part 2) | Lemma 3.8 | `DegreeVk1.lean` | `at_most_one_small_in_C`, `lem_degree_vk_1_eq_two_of_bounds` |
| §1, §3.3 | Unconditioned Lemmas 3.6–3.8, Theorem 1.1, non-vacuity witnesses | `Main.lean` | `lem_small_q`, `lem_xk_1_upper_bound`, `lem_degree_vk_1_eq_two`, `thm_Main`, `thm_Main_fintype`, `exists_isMaxPrincipalRatio`, `exists_isMaxPrincipalRatio_isKiteGraph` |
