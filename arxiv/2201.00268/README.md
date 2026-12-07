# Double Algebraic Genericity of Universal Harmonic Functions on Trees (`arXiv:2201.00268`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. A. Konidas, *"Double algebraic genericity of universal harmonic
functions on trees"*, `arXiv:2201.00268` (`math.FA`, 2022-01-01).

## Source & Attribution

- **Title**: *Double algebraic genericity of universal harmonic functions on trees*
- **Author(s)**: C. A. Konidas
- **Copyright**: Copyright © 2022 C. A. Konidas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00268 (`arXiv:2201.00268v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, propositions, lemmas, and theorems in `article.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2201_00268`. In accordance with the standing assumptions introduced in Section 2 of the preprint, topological and algebraic statements on $L^0(\partial T, E)$ and $H(T, E)$ make explicit the separability of the metrizable complex topological vector space $E$ (`[SeparableSpace E]`), and the non-isolation and disjointness results (`not_isolatedPt_L0Boundary`, `disjoint_isFrequentlyUniversal_isUpperDensityOne`) carry the nontriviality hypothesis `[Nontrivial E]` required when $E \ne \{0\}$.

Let $(T, x_0)$ be a locally finite rooted tree in which every vertex $x$ has finite child set $S(x)$ of cardinality $\lvert S(x) \rvert \ge 2$, equipped with positive transition probabilities $q(x, y) > 0$ ($\sum_{y \in S(x)} q(x, y) = 1$) and nonzero complex harmonic weights $w(x, y) \in \mathbb{C} \setminus \{0\}$ ($\sum_{y \in S(x)} w(x, y) = 1$). Writing $\mathbb{P}$ for the completed Ionescu–Tulcea probability measure on the tree boundary $\partial T$, $L^0(\partial T, E)$ for convergence-in-probability classes of measurable boundary functions, $H(T, E)$ for $w$-harmonic functions $T \to E$, and $\omega_n(f) \in L^0(\partial T, E)$ for level-$n$ boundary evaluations:

- **Universal harmonic functions** $U(T, E)$: $\{\omega_n(f)\}_{n \ge 1}$ is dense in $L^0(\partial T, E)$.
- **Frequently universal harmonic functions** $U_{FM}(T, E)$: $\{n \ge 1 \mid \omega_n(f) \in V\}$ has strictly positive lower asymptotic density for every nonempty open $V \subseteq L^0(\partial T, E)$.
- **Upper-density-one class** $X(T, E)$: $\{n \ge 1 \mid \omega_n(f) \in V\}$ has upper natural density equal to $1$ for every nonempty open $V \subseteq L^0(\partial T, E)$.

The formalization establishes that $U_{FM}(T, E)$ and $X(T, E)$ are disjoint, that $X(T, E)$ is a dense $G_\delta$ subset of $H(T, E)$ for any separable metrizable complex topological vector space $E$, and that both $U_{FM}(T, E) \cup \{0\}$ and $X(T, E) \cup \{0\}$ contain dense $\mathbb{C}$-vector subspaces of $H(T, E)$ whenever $E$ is a separable complex normed space, yielding double algebraic genericity for $U(T, E)$ and for $U(T) = U(T, \mathbb{C})$.

## Source-to-Lean Correspondence

| Source item (`article.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, boundary measure $(\partial T, \mathcal{M}, \mathbb{P})$ | `boundarySector`, `levelSigma`, `cylinderSigma`, `boundaryPreProb`, `CompletedBoundary`, `boundaryProb` | `BoundaryMeasure.lean` |
| Section 1, metric $P$ on $L^0(\partial T, E)$ and $\rho$ on $E^T$ | `boundedDist`, `seqProdMetricSpace`, `vertexProdMetricSpaceScoped`, `L0Prob`, `probDist` | `BoundedMetric.lean`, `HarmonicSpace.lean` |
| Section 1, Theorem (algebraic genericity of $U(T)$) | `exists_dense_submodule_universal_complex` | `DoubleGenericity.lean` |
| Section 1, Theorem (, double algebraic genericity of $U(T)$) | `exists_two_dense_submodules_universal_complex` | `DoubleGenericity.lean` |
| Section 2, Definition (generalized harmonic functions $H(T, E)$) | `IsHarmonic`, `harmonicSubmodule` | `HarmonicSpace.lean` |
| Section 2, Proposition ((i)–(iv), structure of $L^0(\partial T, E)$) | `not_isolatedPt_L0Boundary`, `isVectorSpace_L0Boundary`, `continuousAdd_L0Boundary_of_translationInvariant`, `continuousSMul_L0Boundary_of_normed` | `HarmonicSpace.lean` |
| Section 2, Definition (universal functions $U(T, E)$) | `IsUniversal` | `HarmonicSpace.lean` |
| Section 2, Theorem (algebraic genericity of $U(T, E)$ for separable metrizable TVS) | `exists_dense_submodule_universal` | `FrequentUniversality.lean` |
| Section 2, Definitions ($U_{FM}(T, E)$ and $X(T, E)$) | `IsFrequentlyUniversal`, `IsUpperDensityOne` | `HarmonicSpace.lean` |
| Section 2, Theorem (, $X(T, E)$ is $G_\delta$ and dense in $H(T, E)$) | `isGδ_isUpperDensityOne`, `dense_isUpperDensityOne`, `isGδ_and_dense_isUpperDensityOne` | `UpperDensityClass.lean` |
| Section 2, Proposition (, $U_{FM}(T, E) \cap X(T, E) = \varnothing$) | `isUpperDensityOne_iff_forall_not_dense_isOpen`, `disjoint_isFrequentlyUniversal_isUpperDensityOne` | `HarmonicSpace.lean` |
| Section 3, Theorem (, algebraic genericity of $U_{FM}(T, E)$) | `exists_dense_submodule_frequentlyUniversal_of_tvs`, `exists_dense_submodule_frequentlyUniversal` | `FrequentUniversality.lean` |
| Section 3, Lemma (, span in $X(T, E) \cup \{0\}$) | `span_subset_isUpperDensityOne_union_zero` | `UpperDensityClass.lean` |
| Section 3, Lemma (, dense sequence in $X(T, E^{\mathbb{N}})$) | `exists_dense_seq_in_isUpperDensityOne` | `UpperDensityClass.lean` |
| Section 3, Theorem (, algebraic genericity of $X(T, E)$) | `exists_dense_submodule_upperDensityOne` | `UpperDensityClass.lean` |
| Section 3, Theorem (double algebraic genericity of $U(T, E)$) | `exists_two_dense_submodules_universal` | `DoubleGenericity.lean` |

## Module Structure

- `Papers/arxiv_2201_00268.lean`: umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2201_00268/BoundedMetric.lean`: bounded quotient metric, countable product metrics on $\mathbb{N} \to E$ and $V \to E$, `L0Prob`, convergence-in-measure equivalence, and countable-product homeomorphism `piNatHomeomorph`.
- `Papers/arxiv_2201_00268/BoundaryMeasure.lean`: rooted tree level structure, boundary sectors, level $\sigma$-algebras, completed Ionescu–Tulcea probability measure on $\partial T$, and level-constant approximation in $L^0(\partial T, E)$.
- `Papers/arxiv_2201_00268/HarmonicSpace.lean`: topological vector space properties of $L^0(\partial T, E)$, generalized harmonic functions $H(T, E)$, level evaluations $\omega_n$, father-extension truncation, universality classes, and disjointness of $U_{FM}(T, E)$ and $X(T, E)$.
- `Papers/arxiv_2201_00268/DyadicBlocks.lean`: dyadic sub-block decomposition of $[2^m, 2^{m+1})$ and buffered active task sets with explicit lower asymptotic density bounds.
- `Papers/arxiv_2201_00268/TreeExtension.lean`: absorbing-child harmonic extensions and geometric $1/2$-contraction concentration bounds in $L^0(\partial T, E)$.
- `Papers/arxiv_2201_00268/UpperDensityClass.lean`: $G_\delta$ and density of $X(T, E)$ in $H(T, E)$, coordinate-span linearity, dense sequence in $X(T, E^{\mathbb{N}})$, and algebraic genericity of $X(T, E)$.
- `Papers/arxiv_2201_00268/FrequentUniversality.lean`: coordinatewise dyadic-block harmonic construction proving algebraic genericity of $U_{FM}(T, E)$ and $U(T, E)$.
- `Papers/arxiv_2201_00268/DoubleGenericity.lean`: double algebraic genericity of $U(T, E)$ and $U(T)$.
- `Papers/arxiv_2201_00268/Witnesses.lean`: concrete binary-tree (`SimpleGraph.homogeneousTree 2`) and complex-weight witnesses verifying joint hypothesis consistency and nontriviality of the resulting universal subspaces.
