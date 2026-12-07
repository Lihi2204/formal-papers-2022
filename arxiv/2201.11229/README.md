# On the Absence of Global Weak Solutions for a Nonlinear Time-Fractional Schrödinger Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

* **Title**: *On the absence of global weak solutions for a nonlinear time-fractional Schrödinger equation*
* **Author(s)**: Munirah Alotaibi, Mohamed Jleli, Maria Alessandra Ragusa, Bessem Samet
* **Copyright / Dedication**: Public domain dedication under CC0 1.0 Universal (`https://creativecommons.org/publicdomain/zero/1.0/`).
* **Source**: [`arXiv:2201.11229v1`](https://arxiv.org/abs/2201.11229) (2022-01-26)
* **Source Paper License**: CC0 1.0 Universal — Public Domain Dedication ([canonical URL](https://creativecommons.org/publicdomain/zero/1.0/), [legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
* **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 4(b) of CC0 1.0 at `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2201_11229/Umbrella.lean` and `Papers/arxiv_2201_11229/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Mathematical Overview

This formalization establishes all results of `arXiv:2201.11229v1` on the absence of global weak solutions to the nonlinear time-fractional Schrödinger Cauchy problem
$$i^\alpha \mathcal{D}_{a|t}^\alpha u + \Delta u = \lambda \left(\ln \frac{t}{a}\right)^\gamma |u|^p, \qquad t > a,\quad x \in \mathbb{R}^N, \qquad u(a, x) = f(x),$$
where $N \ge 1$, $a > 0$, $0 < \alpha < 1$, $\lambda \in \mathbb{C} \setminus \{0\}$, $\gamma \in \mathbb{R}$, $p > 1$, $f \in L^1(\mathbb{R}^N, \mathbb{C})$, and $\mathcal{D}_{a|t}^\alpha$ denotes the left-sided Hadamard–Caputo fractional derivative of order $\alpha$.

All definitions, lemmas, propositions, theorems, remarks, corollaries, and concrete initial-value examples in the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Section-to-Module Map

| Paper Section / Item | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (`Lemma 2.1`–`Lemma 2.3`, `Remark 2.1`) | `Papers/arxiv_2201_11229/Preliminaries.lean` | `lemma_2_1`, `remark_2_1`, `lemma_2_2`, `lemma_2_3_pp1`, `lemma_2_3_pp2`, `lemma_2_3` |
| Section 3 (`(3.1)`, `Definition 3.1`) | `Papers/arxiv_2201_11229/TestFunctions.lean` | `exists_radial_cutoff_family`, `phiTest`, `IsTestFunction`, `isTestFunction_phiTest`, `IsGlobalWeakSolution` |
| Section 3 (`(3.5)`, `Examples 3.1`–`3.3` data) | `Papers/arxiv_2201_11229/Examples.lean` | `InitialSignCondition`, `example1Initial`, `example2Initial`, `example3Initial`, `initialSignCondition_example1Initial`, `initialSignCondition_example2Initial`, `initialSignCondition_example3Initial` |
| Section 4 (`(4.3)`–`(4.4)`, `(4.7)`–`(4.14)`) | `Papers/arxiv_2201_11229/Estimates.lean` | `eps_young_ineq`, `k1Integral_le`, `k2Integral_le` |
| Section 4 (`(4.5)`, `(4.15)`–`(4.16)`) | `Papers/arxiv_2201_11229/BlowupBounds.lean` | `aPriori_test_bound_re`, `aPriori_test_bound_im`, `aPriori_cutoff_bound_re`, `aPriori_cutoff_bound_im` |
| Sections 3–4 (`Theorem 3.1`, `Remark 3.1`, `Theorem 3.2`, `Corollary 3.1`, `Remark 3.2`, `Examples 3.1`–`3.3`) | `Papers/arxiv_2201_11229/MainResults.lean` | `theorem_3_1`, `remark_3_1`, `theorem_3_2`, `corollary_3_1`, `remark_3_2_i`, `remark_3_2_ii`, `example_3_1`, `example_3_2`, `example_3_3`, `isGlobalWeakSolution_zero` |
| Root module | `Papers/arxiv_2201_11229/Umbrella.lean` | Imports all paper modules under `Papers.arxiv_2201_11229` |

General definitions and identities for left/right Hadamard fractional integrals and Hadamard–Caputo fractional derivatives are contributed in `PaperLib/Analysis/SpecialFunctions/HadamardFractional.lean`.
