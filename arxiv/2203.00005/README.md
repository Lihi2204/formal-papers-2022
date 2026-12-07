# Uniform Convergence of Translation Operators (`arXiv:2203.00005v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolaos Tsirivas, *Uniform convergence of translation operators* (`arXiv:2203.00005v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Uniform convergence of translation operators*
- **Author(s)**: Nikolaos Tsirivas
- **Copyright**: Copyright © 2022 Nikolaos Tsirivas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00005 (`arXiv:2203.00005v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, corollary, and theorem in `arXiv:2203.00005v1` — together with the cited universality result of G. Costakis for uniform arc-radial approximation of constant functions and the orbit/accumulation-point identities stated in the Abstract and Section 1 — is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

Let $\theta \in (0, 1)$ and let $\lambda = (\lambda_n)_{n \in \mathbb{N}}$ be a sequence of non-zero complex numbers with $|\lambda_n| \to +\infty$. Working on the Fréchet algebra $\mathcal{H}(\mathbb{C}) = \mathrm{TauCeti.holomorphicFunctions}\ (\top : \mathrm{Opens}\ \mathbb{C})$ of entire functions and the space $C([0, \theta] \times \mathbb{C}, \mathbb{C})$ equipped with the compact-open topology and explicit metric $\rho$ (`compactOpenRho`), the formalization establishes:

- **Main Non-Existence Theorem (Theorem 4.2)**: For every non-constant entire function $G$, the set $\mathcal{U}(\lambda, \theta, G)$ of entire functions $f$ admitting a sequence $(m_n)$ in $\{\lambda_n : n \in \mathbb{N}\}$ such that $\sup_{(t, z) \in [0, \theta] \times L} |f(z + m_n e^{2\pi i t}) - G(z)| \to 0$ on every compact $L \subseteq \mathbb{C}$ is empty (`uniformTransSet_eq_empty`, `entireUniformTransSet_eq_empty`).
- **Metric Equation Dichotomy (Abstract)**: For $f \in \mathcal{H}(\mathbb{C}) \setminus C$, the equation $\lim_{n \to +\infty} \rho(x \circ g_{y_n}, \bar f) = 0$ admits no solution $(x, y_n)$ with $x \in \mathcal{H}(\mathbb{C})$ and strictly increasing $(y_n)$ (`not_exists_solution_compactOpenRho`), whereas for constant $f \in C$ it admits infinitely many entire solutions $x$ (`infinite_solutions_compactOpenRho_of_mem_constantEntireSet`, `abstract_dichotomy_compactOpenRho`).
- **Costakis's Constant-Approximation Theorem & Orbit Identities (Section 1)**: The universal set $\mathcal{U}_{\mathbb{C}}(\lambda)$ is a $G_\delta$ and dense subset of $\mathcal{H}(\mathbb{C})$ (`isGδ_and_dense_costakisUniversalSet`), and the orbits $\mathcal{O}(f, T_n)$ and their derived sets $\mathcal{O}(f, T_n)'$ satisfy $(\bigcup_{f \in \mathcal{H}(\mathbb{C})} \mathcal{O}(f, T_n)) \cap R = \widetilde{C}$, $(\bigcup_{f \in \mathcal{H}(\mathbb{C})} \mathcal{O}(f, T_n)') \cap R = \widetilde{C}$, and $\mathcal{O}(f, T_n) \cap \mathcal{O}(f, T_n)' = \emptyset$ for all $f \in \mathcal{H}(\mathbb{C}) \setminus C$ (`orbit_and_derivedSet_identities`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Abstract & Section 1 (Operators, metric $\rho$, orbits) | `Papers/arxiv_2203_00005/Defs.lean` | `arcShiftMap`, `arcTransOp`, `constTimeLift`, `compactOpenRho`, `arcOrbit`, `liftedEntireRange`, `liftedConstantSet`, `costakisUniversalSet` |
| Section 1 (Costakis universality & constant-target solutions) | `Papers/arxiv_2203_00005/Costakis.lean` | `isGδ_costakisUniversalSet`, `dense_costakisUniversalSet`, `isGδ_and_dense_costakisUniversalSet`, `infinite_solutions_compactOpenRho_of_mem_constantEntireSet`, `iUnion_arcOrbit_inter_liftedEntireRange_eq` |
| Section 2 (Proposition 2.1: $G(0) = 0$, $G'(0) \neq 0$) | `Papers/arxiv_2203_00005/Defs.lean`, `Papers/arxiv_2203_00005/Lemmas.lean` | `unitArc`, `segmentIntegral`, `originPrimitive`, `arcPrimitiveSeq`, `uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero`, `entireUniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero` |
| Section 3 (Lemmas 3.1–3.5) | `Papers/arxiv_2203_00005/Defs.lean`, `Papers/arxiv_2203_00005/Lemmas.lean` | `infinite_range_and_exists_strictMono_subseq_of_hasArcUniformLimit`, `hasArcUniformLimit_deriv`, `continuous_paramOriginPrimitive`, `tendstoUniformlyOn_paramOriginPrimitive`, `not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero` |
| Section 4 (Corollary 4.1, Theorem 4.2, orbit derived-set identities & sharpness) | `Papers/arxiv_2203_00005/Lemmas.lean`, `Papers/arxiv_2203_00005/MainTheorem.lean` | `hasArcUniformLimit_iteratedDeriv`, `uniformTransSet_eq_empty`, `entireUniformTransSet_eq_empty`, `entireUniformTransSet_nonempty_iff_mem_constantEntireSet`, `not_exists_solution_compactOpenRho`, `constTimeLift_notMem_derivedSet_arcOrbit`, `iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq`, `arcOrbit_inter_derivedSet_eq_empty`, `orbit_and_derivedSet_identities`, `intendedDomain_witness_nonempty_and_obstruction` |
