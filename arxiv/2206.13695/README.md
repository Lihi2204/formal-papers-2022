# Critical Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sandro Gallo and Caio Pena, *Critical Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime* (`arXiv:2206.13695`).

## Source & Attribution

- **Title**: *Critical Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime*
- **Author(s)**: Sandro Gallo, Caio Pena
- **Copyright**: Copyright © 2022 Sandro Gallo, Caio Pena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13695 (`arXiv:2206.13695v1`); DOI: https://doi.org/10.1007/s10955-022-03049-4; *Journal of Statistical Physics* 190 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, theorems, and literature comparisons in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Model & Critical Parameters (Sections 1 & 3.1)**: On the $(d+1)$-regular homogeneous tree $\mathbb{T}_d$ (`SimpleGraph.regularTreeBranchGraph d`) with one frog per site (initially active only at the root) performing independent simple symmetric random walks with geometric lifetime parameter $1 - p$ ($\mathbb{P}(\text{make } n \ge 0 \text{ steps}) = (1 - p) p^n$), we construct the product probability space `frogMeasure d p`, general and oriented activation chains, survival events `FrogSurvives d` and `OrientedFrogSurvives d`, monotonicity in $p \in [0, 1]$, boundary values at $p = 0$ and $p = 1$, and $p_c(d) \le \hat{p}_c(d)$.
- **Main Bounds (Theorem 1, )**: For every integer $d \ge 2$,
  $$\frac{2(d+1)}{\sqrt{4d^2+4d-3}+2d+1} \le p_c(d) \le \frac{(d+1)\left(2 - \frac{1}{14d^2} - 4d\right)(5d - 8d^2)}{(5d - 8d^2)^2 + d\left(2 - \frac{1}{14d^2} - 4d\right)^2}.$$
- **Lower Bound via Two-Type Branching Domination (Section 2)**: Sequential exploration of the frog model on $\mathbb{T}_d$ starting from $|\mathcal{T}_0| = d + 3$, classification of active frogs into Type 1 (tips of $\mathcal{T}_t$) and Type 2 ($\le d - 1$ unvisited neighbors, with $a \ge 1$ and $a + b \ge 2$), monotone uniform coupling via the interval partitions $\mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_{(a,b)}$ (Figure 1), and almost-sure extinction when $p \le \frac{2(d+1)}{\sqrt{4d^2+4d-3}+2d+1}$.
- **Upper Bound via Oriented Renewal Series & Polynomial Root Sandwiching (Sections 3 & Appendix)**: Automorphism invariance of `frogMeasure`, exact single-frog hitting probability $\mathbb{P}_p(v \to v') = r(p, d)^{\mathrm{dist}(v, v')}$, renewal recursion for $u_n(p, d)$, characterization of $\hat{p}_c(d)$ as the root of $\sum_{k \ge 1} d^k r^k \prod_{i=1}^{k-1}(1 - r^i) = 1$ (Theorem 2, ), root sandwiching $\underline{r}(d) \le r(\hat{p}_c(d), d) \le \overline{r}(d)$ between the unique roots in $(0, 1/d)$ of $L(r) = -d^3 r^6 + d^3 r^5 + d^2 r^3 - 2dr + 1$ and $U(r) = d^3 r^5 + d^2 r^3 - 2dr + 1$ (Proposition 3), and explicit rational bounds $r_L(d) \le \underline{r}(d)$ and $\overline{r}(d) \le r_U(d)$ (Lemma 4).
- **Literature & Cross-Dimension Comparisons (Sections 1 & 4.2)**: Strict improvement over Alves–Machado–Popov (2002), Lebensztayn–Machado–Popov (2005), and Lebensztayn–Utria (2019), together with strict cross-dimension monotonicity $p_c(m) < p_c(d)$ whenever $d \ge 2$ and $4m \ge 7d$ (in particular $p_c(2) > p_c(4) > p_c(7) > p_c(13)$).

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1 & 3.1 (Frog model, oriented frog model, $p_c(d) \le \hat{p}_c(d)$) | `Papers/arxiv_2206_13695/Model.lean` | `frogMeasure`, `FrogSurvives`, `OrientedFrogSurvives`, `pCrit`, `pCritOriented`, `pCrit_le_pCritOriented` |
| Subsections 3.2–3.3 (Parameter bijection $r(p, d)$, renewal series, Proposition 3) | `Papers/arxiv_2206_13695/RootBounds.lean` | `paramR`, `paramP`, `graalSeries`, `polyL`, `polyU`, `root_polyL_le_of_graalSeries_eq_one`, `le_root_polyU_of_graalSeries_eq_one` |
| Subsection 3.4, Section 4.2 & Appendix (Lemma 4, literature comparisons) | `Papers/arxiv_2206_13695/ExplicitBounds.lean` | `explicitRL`, `explicitRU`, `explicitRL_le_root_polyL`, `root_polyU_le_explicitRU`, `theoremLowerBound`, `theoremUpperBound`, `lebensztaynUtriaPoly_explicitRU_neg` |
| Subsection 3.2 (Automorphism invariance & single-frog hitting $\mathbb{P}_p(v \to v') = r^{\mathrm{dist}(v,v')}$) | `Papers/arxiv_2206_13695/DirectVisitProb.lean` | `rayVertex`, `measurePreserving_autSampleMap`, `measureReal_directVisits_eq_paramR_pow` |
| Subsection 3.2 (Renewal recursion & Galton–Watson block dominance) | `Papers/arxiv_2206_13695/OrientedRenewal.lean` | `orientedRayProb`, `orientedRayProb_succ`, `measureReal_orientedFrogSurvives_eq_zero_of_tendsto_mul_orientedRayProb`, `measureReal_orientedFrogSurvives_pos_of_exists_one_lt` |
| Subsection 3.2 (Theorem 2, ) | `Papers/arxiv_2206_13695/OrientedCritical.lean` | `graalSeries_paramR_pCritOriented_eq_one` |
| Subsection 2.1 (Two-type branching process, ) | `Papers/arxiv_2206_13695/TwoTypeBranching.lean` | `ttbpOffspring1`, `ttbpOffspring2`, `ttbpMeanMatrix`, `ttbpSpectralRadius`, `ttbpTraj_ae_eventually_zero` |
| Subsections 2.2–2.3 (FMBP type classification & partitions $\mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_{(a,b)}$) | `Papers/arxiv_2206_13695/FrogBranching.lean` | `IsRootedSubtree`, `one_le_typeTwoNeighborCount_of_isTypeTwo`, `ttbpPart1`, `ttbpPart2`, `fmbpPart`, `coupling_step_le` |
| Subsection 2.3 (Sequential exploration & monotone coupling domination) | `Papers/arxiv_2206_13695/FrogExploration.lean` | `ExploreState`, `exploreTraj`, `decodeStep`, `neighborOrder`, `uExploreTraj`, `uExploreTraj_ae_eventually_empty` |
| Subsection 2.3 (Measure-preserving coupling & Theorem 1 lower bound) | `Papers/arxiv_2206_13695/LowerBound.lean` | `coupleHorizon`, `map_coupleHorizon_eq`, `measureReal_frogSurvives_eq_zero_of_le_theoremLowerBound`, `theoremLowerBound_le_pCrit` |
| Section 1 (Theorem 1  & cross-dimension monotonicity) | `Papers/arxiv_2206_13695/Main.lean` | `theorem_bounds`, `theorem_bounds_explicit`, `pCritOriented_le_theoremUpperBound`, `pCrit_lt_pCrit_of_seven_mul_le`, `pCrit_four_lt_pCrit_two` |
| Umbrella export | `Papers/arxiv_2206_13695.lean` | Re-exports all modules in `Papers.arxiv_2206_13695` |
