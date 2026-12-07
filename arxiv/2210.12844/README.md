# Assorted Inequalities for Pattern Occurrences (`arXiv:2210.12844v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Assorted inequalities for pattern occurrences*
- **Author(s)**: Reza Rastegar
- **Copyright**: Copyright © 2022 Reza Rastegar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12844 (`arXiv:2210.12844v4`, submitted 2022-10-23 as `arXiv:2210.12844v4`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Reza Rastegar's paper *Assorted inequalities for pattern occurrences* (`arXiv:2210.12844v4`, 2022). Every definition, main theorem, lemma, proof step, and concrete example in the source paper is formalized inside `namespace Papers.arxiv_2210_12844` and re-exported by `Papers/arxiv_2210_12844.lean`.

## Module Structure

| Module | Paper Coverage | Description |
|:--- |:--- |:--- |
| `Papers/arxiv_2210_12844/Defs.lean` | Section 1 (notations, decompositions, examples) | Subsequences $\pi(A)$, order-isomorphic standardization $\mathrm{red}$, pattern occurrence sets $\mathcal{B}_\pi(v) \subseteq [n]_d$, occurrence counts $\mathrm{occ}_v(\pi)$, enumeration sets $F_r^v(S_n)$, $C_d(\pi)$, $F^v_{\mathcal{B}}(S_n)$, $F_0^{w\mid u}(S_n)$, partition identities, and Section 1 examples (`284 -> 132`, `12435`, `1324`, `1234`, and the `143265` subset chain). |
| `Papers/arxiv_2210_12844/EntropyBounds.lean` | Section 1 (Theorem 1.1, binomial & Figure 1 examples) & Section 2 | Discrete Shannon entropy boundedness, indexed and multiset Shearer's lemma, projection bounds $c_d(\pi; A) \le \binom{d}{\ell} c_\ell(\pi)$, Theorem 1.1(a), Theorem 1.1(b), the binomial specialization $\binom{n}{d} \le \binom{n}{d-1}^{d/(d-1)}$, and concrete witnesses including the Figure 1 patterns `5274316` and `1234765`. |
| `Papers/arxiv_2210_12844/CorrelationBounds.lean` | Section 1 (Bernoulli measure, Theorem 1.2) & Section 3 (FKG & Lemma 3.1) | Finite-family FKG correlation inequalities on finite distributive lattices, log-supermodularity of the Bernoulli subset probability measure $\mu(A) = p^{|A|}(1-p)^{n-|A|}$, Theorem 1.2(a), Theorem 1.2(b), Lemma 3.1, and intended-domain non-vacuity witnesses. |
| `Papers/arxiv_2210_12844.lean` | Full paper | Public umbrella module re-exporting all three modules. |

## Main Theorem Correspondence

| Paper Result | Lean Declaration(s) (`Papers.arxiv_2210_12844`) |
|:--- |:--- |
| Section 1 examples ($284 \to 132$, $21$ in $12435$, $C_3(1324)$, $C_3(1234)$, $C_1(\pi)$, $143265$ chain) | `redTuple_word284`, `occSets_perm12435_perm21`, `occCount_perm12435_perm21`, `containedPatterns_three_perm1324`, `containedPatterns_three_perm1234`, `cardContainedPatterns_one`, `redSubpermOfCard_exampleChain143265_zero`, `redSubpermOfCard_exampleChain143265` |
| Theorem 1.1(a) | `cardContainedPatterns_le_rpow`, `cardContainedPatterns_le_rpow_of_le` |
| Theorem 1.1(b) | `occCount_le_prod_rpow`, `occCount_le_prod_rpow_of_le` |
| Identity specialization $\binom{n}{d} \le \binom{n}{d-1}^{d/(d-1)}$ | `choose_le_choose_pred_rpow` |
| Bernoulli subset measure log-supermodularity | `bernoulliSubsetPMF`, `isLogSupermodular_bernoulliSubsetPMF`, `isLogSupermodular_bernoulliSubsetWeight` |
| Theorem 1.2(a) | `prod_avoidingSubsetsPMFMass_pow_le`, `prod_avoidingSubsetsMass_pow_le`, `prod_avoidingSubsetsMeasure_pow_le`, `prod_injTuple_avoidingSubsetsPMFMass_pow_le`, `prod_tuple_avoidingSubsetsPMFMass_pow_le` |
| Theorem 1.2(b) | `prod_chain_avoiding_pow_le_of_pmf`, `prod_chain_avoiding_pow_le`, `prod_strictMonoChain_avoiding_pow_le`, `prod_chain_avoiding_pow_le_strong` |
| Section 2 entropy & Shearer's lemma | `pmfShannonEntropyReal_le_log_card_support`, `shannonEntropyReal_shearer_indexed`, `shannonEntropyReal_shearer_multiset` |
| Section 3 finite-family FKG | `fkg_prod_sum_le_of_monotone`, `fkg_prod_sum_le_of_antitone`, `fkg_pmf_prod_sum_le_of_monotone`, `fkg_pmf_prod_sum_le_of_antitone` |
| Lemma 3.1 (Section 3, lines 432–434) | `prod_containedPatterns_avoidingSubsetsPMFMass_le`, `prod_containedPatterns_avoidingSubsetsMass_le`, `prod_containedPatterns_avoidingSubsetsMeasure_le` |
