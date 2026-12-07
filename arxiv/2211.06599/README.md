# Slow Convergences of Ergodic Averages (`arXiv:2211.06599v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Valery V. Ryzhikov, *"Slow convergences of ergodic averages"* (`arXiv:2211.06599v1`, `main.tex`, compiled up to `\end{document}`).

## Formalization Notes

None.

All compiled statements and proofs in `main.tex` (`arXiv:2211.06599v1`, compiled up to `\end{document}`) were formalized directly with no formalization notes required.

## Source & Attribution

- **Title**: *Slow convergences of ergodic averages*
- **Author(s)**: Valery V. Ryzhikov
- **Copyright**: Copyright © 2022 Valery V. Ryzhikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06599 (`arXiv:2211.06599v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper establishes two slow-convergence phenomena for Birkhoff ergodic time averages
$$f_N(T, x) := \frac{1}{N} \sum_{i=1}^N f(T^i x)$$
of indicator functions $f = \chi_A$ on a probability space $(X, \mu)$:

1. **Krengel's theorem on slow $L^1$ norm convergence (Theorem 1)**: Given any positive sequence $\psi(N) \to +0$ and any ergodic measure-preserving automorphism $T$ of an atomless standard Borel probability space $(X, \mu)$, there exists a measurable set $A$ of measure $a = \mu(A) = 1/2$ such that
   $$\limsup_{N \to \infty} \frac{\|f_N - a\|_{L^1}}{\psi(N)} = \infty.$$
   Ryzhikov's proof constructs $A = X_1$ as the first tower in a countable Alpern multitower decomposition $X = \bigsqcup_{j \ge 1} X_j$ (Theorem 2) with rapidly growing coprime heights $h(j)$.
2. **Alpern's countable multitower theorem (Theorem 2)**: For any aperiodic automorphism $T$ of a standard Borel probability space, any family of positive probabilities $(a_j)_{j \ge 1}$ with $\sum_j a_j = 1$, and any sequence of heights $(h(j))_{j \ge 1}$ with $\gcd_{j \ge 1} h(j) = 1$, there exists a measurable partition $X = \bigsqcup_{j \ge 1} X_j$ where each $X_j$ is a Rokhlin tower of height $h(j)$ and total measure $\mu(X_j) = a_j$.
3. **Answer to Podvigin's question on slow almost-everywhere convergence (Theorem 3)**: Given any positive sequence $\psi(N) \to +0$ and any target measure $a \in (0, 1)$, on every atomless standard Borel probability space $(X, \mu)$ there exist a measurable set $A$ with $\mu(A) = a$ and an ergodic measure-preserving automorphism $T$ such that for $f = \chi_A$ and $\mu$-almost every $x \in X$,
   $$\limsup_{N \to \infty} \frac{|f_N(T, x) - \mu(A)|}{\psi(N)} = \infty.$$
   The proof decomposes $X = \bigsqcup_{j \ge 0} A_j$ with $\mu(A_0) = a$, starts from a piecewise-ergodic automorphism $T_0$ preserving each $A_j$, and iteratively modifies $T_j \mapsto T_{j+1}$ on top levels of Rokhlin–Alpern towers inside $U_j \cup A_{j+1}$ so that $T_{j+1}$ is ergodic on $U_{j+1} = \bigsqcup_{i \le j+1} A_i$ while preserving prior finite-horizon Birkhoff concentration bounds up to a convergent Borel–Cantelli error tail.

## Module Map

| Module | Role |
|:--- |:--- |
| [`Papers/arxiv-2211.06599.lean`](Papers/arxiv_2211_06599/) | Root public export importing all paper modules |
| [`Papers/arxiv-2211.06599/Defs.lean`](Papers/arxiv_2211_06599/Defs.lean) | Definitions of `ergodicAverage`, `ergodicAverageL1Error`, `IsPositiveNullSeq`, Birkhoff pointwise/measure convergence, and finite-horizon perturbation bounds |
| [`Papers/arxiv-2211.06599/AlpernTower.lean`](Papers/arxiv_2211_06599/AlpernTower.lean) | Theorem 2 (`theorem2_alpern_countable_tower`) |
| [`Papers/arxiv-2211.06599/KrengelNorm.lean`](Papers/arxiv_2211_06599/KrengelNorm.lean) | Inductive tower-height selection and Theorem 1 (`theorem1_krengel_slow_norm_convergence`) |
| [`Papers/arxiv-2211.06599/ErgodicSurgery.lean`](Papers/arxiv_2211_06599/ErgodicSurgery.lean) | Ergodic automorphisms on atomless standard Borel spaces, Kakutani induced equivalences, countable measure partitions, and top-level Rokhlin–Alpern tower surgery |
| [`Papers/arxiv-2211.06599/PointwiseLimit.lean`](Papers/arxiv_2211_06599/PointwiseLimit.lean) | Countable generating $\pi$-systems, uniform Birkhoff horizons on invariant subsets, and measure-preserving ergodic limits of disjointly supported perturbations |
| [`Papers/arxiv-2211.06599/PodviginPointwise.lean`](Papers/arxiv_2211_06599/PodviginPointwise.lean) | Inductive perturbation sequence and Theorem 3 (`theorem3_podvigin_slow_pointwise_convergence`) |

## Main Formalized Results

| Paper Result | Lean Declaration | Module |
|:--- |:--- |:--- |
| Section 1 (`f_N(T, x)`) | `Papers.arxiv_2211_06599.ergodicAverage` | `Defs.lean` |
| Section 1 (`‖f_N - a‖_{L^1}`) | `Papers.arxiv_2211_06599.ergodicAverageL1Error` | `Defs.lean` |
| Section 1 (`ψ(N) → +0`) | `Papers.arxiv_2211_06599.IsPositiveNullSeq` | `Defs.lean` |
| Theorem 1 (Krengel) | `Papers.arxiv_2211_06599.theorem1_krengel_slow_norm_convergence` | `KrengelNorm.lean` |
| Theorem 2 (Alpern) | `Papers.arxiv_2211_06599.theorem2_alpern_countable_tower` | `AlpernTower.lean` |
| Theorem 3 (Podvigin question) | `Papers.arxiv_2211_06599.theorem3_podvigin_slow_pointwise_convergence` | `PodviginPointwise.lean` |

## Upstream Reusable Prerequisites (`PaperLib/`)

- `PaperLib.Dynamics.Ergodic.RokhlinAlpern.SetwiseFrobenius`: setwise Frobenius coin-exchange decomposition for coprime height tuples.
- `PaperLib.Dynamics.Ergodic.RokhlinAlpern.InducedMap`: first return times, orbit saturation, exhaustive sets, and Kakutani induced measurable automorphisms.
- `PaperLib.Dynamics.Ergodic.RokhlinAlpern.AlpernStage`: finite Rokhlin towers and single-stage Alpern coprime two-tower splitting.
- `PaperLib.Dynamics.Ergodic.RokhlinAlpern.AlpernStep`: inductive multi-height Alpern step and positive-measure tail residual lemma.
- `PaperLib.Dynamics.Ergodic.RokhlinAlpern.CountableAlpern`: countable Alpern multitower partition theorem (`MeasureTheory.exists_countable_alpern_tower`).

## Scope

- Every compiled definition and theorem (Theorems 1, 2, and 3) in `main.tex` (up to `\end{document}`) is formalized and proved with zero `sorry`s.
- All declarations depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
