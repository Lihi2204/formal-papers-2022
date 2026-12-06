# Planning Problem for Continuous-Time Finite-State Mean Field Game with Compact Action Space (`arXiv:2204.08736v1`)

## Source & Attribution

- **Title**: *Planning problem for continuous-time finite state mean field game with compact action space*
- **Author(s)**: Yurii Averboukh, Aleksei Volkov
- **Copyright**: Copyright © 2022 Yurii Averboukh, Aleksei Volkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08736v1 (`arXiv:2204.08736v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a Lean 4 formalization of
`PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`) proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
extra axioms:

- **Sound sections (Sections 2–3, repaired Section 4, Sections 5–6, and population-flow uniqueness in Section 7)**: All
  definitions, intermediate results, and main theorems (Theorem 5.1, Remark 5.3,
  Theorem 6.2, the repaired Section 4 nonexistence counterexample, and $m^1 = m^2$ under
  `(U1)–(U3)(i)`) are proved in full.
- **Refuted key claims (Section 7)**: Under standing assumptions, Proposition 7.1
  ($\varphi^1 = \varphi^2$ under `(U3)(i)`) and both assertions of Corollary 7.2 under
  `(U3)(i)` are refuted by explicit counterexamples, and hypothesis `(U3)(ii)` (strict concavity of
  the reduced Hamiltonian $H^0_i(t, \cdot)$) is proved impossible for every $d \ge 1$ and compact
  nonempty action space $U$. Dependent `(U3)(ii)` conclusions are omitted accordingly (see below
  and [Formalization Notes](#formalization-notes)).

## Refuted Key Results

- Proposition 7.1 ($\varphi^1 = \varphi^2$ under `(U3)(i)`, PPMarkovMFG_a_arxiv.tex:685, arXiv:2204.08736v1): refuted by `Papers.arxiv_2204_08736.not_prop_uniqueness_phi_under_U3i` and `Papers.arxiv_2204_08736.not_prop_uniqueness_phi_upToConst_under_U3i` (the sound $m^1 = m^2$ assertion is proved in `Papers.arxiv_2204_08736.FiniteStateMFG.eqOn_m_of_isStrictLasryLionsMonotone`).
- Corollary 7.2 (unique $(m, \varphi)$ per $\nu \in \mathbf{C}$ under `(U3)(i)`, PPMarkovMFG_a_arxiv.tex:716, arXiv:2204.08736v1): refuted by `Papers.arxiv_2204_08736.not_corollary_unique_pair_under_U3i`.
- Corollary 7.2 ($\mu_0\text{-}\mathbf{MR} = \mathbf{C}$ under `(U3)(i)`, PPMarkovMFG_a_arxiv.tex:719, arXiv:2204.08736v1): refuted by `Papers.arxiv_2204_08736.not_corollary_MR_eq_C_under_U3i` (via `Papers.arxiv_2204_08736.uniqExGammaStar` $\in \mu_0\text{-}\mathbf{MR} \setminus \mathbf{C}$).
- Condition `(U3)(ii)` (strict concavity of $H^0_i(t, \cdot)$, PPMarkovMFG_a_arxiv.tex:673, arXiv:2204.08736v1): proved impossible by `Papers.arxiv_2204_08736.not_strictConcaveOn_hamiltonian0`, `Papers.arxiv_2204_08736.FiniteStateMFG.not_U3ii_strictConcaveOn`, and `Papers.arxiv_2204_08736.FiniteStateMFG.not_U3ii_strictConvexOn`.

All refutations above are proved strictly under standard Lean axioms in
[UniquenessRefutations.lean](Papers/arxiv_2204_08736/UniquenessRefutations.lean) and
[UniquenessAnalysis.lean](Papers/arxiv_2204_08736/UniquenessAnalysis.lean), with standing-hypothesis non-vacuity witnessed by
`Papers.arxiv_2204_08736.uniquenessCounterexample_standing_hypotheses` (see [Formalization Notes](#formalization-notes)).
Downstream results not formalized (depend on refuted/impossible `(U3)(ii)`): the `(U3)(ii)`
uniqueness and pure-feedback determinism clauses of Proposition 7.1
(PPMarkovMFG_a_arxiv.tex:686, arXiv:2204.08736v1) and Corollary 7.2
(PPMarkovMFG_a_arxiv.tex:721, arXiv:2204.08736v1, claiming $\mu_0\text{-}\mathbf{MR} = \mathbf{C} = \{\nu\}$).

## Module Map

- [Defs.lean](Papers/arxiv_2204_08736/Defs.lean) — `(C1)–(C3)`, `FiniteStateMFG`, `relaxedQ`, `relaxedG`, `hamiltonian`,
  `IsOptimalControl`, `IsWeaklyMeasurableStrategy`, `timeProb`, and `YoungStrategy`.
- [PlanningDefs.lean](Papers/arxiv_2204_08736/PlanningDefs.lean) — Kolmogorov, Bellman, and linear Kolmogorov ODE predicates,
  `regretFunctional`, `IsReachable` (`(C4)`), `IsClassicalSolution`, `IsMinimalRegretSolution`,
  and Section 7 conditions `(U1)–(U3)`.
- [YoungCompactness.lean](Papers/arxiv_2204_08736/YoungCompactness.lean) — weak measurability equivalence with `IsYoungMeasure`,
  disintegration equivalence, Prokhorov compactness of `YoungStrategy`, and dense-sequence metric
  `strategyDist`.
- [CaratheodoryODE.lean](Papers/arxiv_2204_08736/CaratheodoryODE.lean) — Carathéodory ODE existence, uniqueness, simplex
  invariance, positivity preservation (`μ_i(t) > 0`), and $C^1$ Bellman regularity.
- [NonexistenceExample.lean](Papers/arxiv_2204_08736/NonexistenceExample.lean) — Section 4 example:
  literal vs repaired terminal distribution, reachability `(C4)`, and $\mathbf{C} = \emptyset$ for both
  $g_1 = -u^2$ and $g_1 = -u^2 / 2$.
- [ContinuousDependence.lean](Papers/arxiv_2204_08736/ContinuousDependence.lean) — continuous dependence of `kolmogorovAt`,
  `bellmanAt`, `linearKolmogorovAt`, and `regretAt` on `(η, φ(T))`, and compactness of bounded
  admissible slices.
- [EquivalenceAndRegret.lean](Papers/arxiv_2204_08736/EquivalenceAndRegret.lean) — Section 5 (`regret_nonneg`,
  Theorem 5.1, and Remark 5.3 counterexample); Section 6 existence of bounded minimizers and all
  three claims of Theorem 6.2.
- [UniquenessAnalysis.lean](Papers/arxiv_2204_08736/UniquenessAnalysis.lean) — Section 7 Lasry–Lions identity, uniqueness of
  population flows $m^1 = m^2$ under `(U1)–(U3)(i)`, convexity of `hamiltonian0`, and impossibility
  of `(U3)(ii)`.
- [UniquenessRefutations.lean](Papers/arxiv_2204_08736/UniquenessRefutations.lean) — concrete Section 7 counterexample
  (`uniqExGame`) refuting Proposition 7.1 ($\varphi^1 = \varphi^2$) and both parts of
  Corollary 7.2 under `(U3)(i)`.

See [Formalization Notes](#formalization-notes) for the full source-discrepancy and formulation log
(including the Section 4 terminal distribution typo, Section 6 proof bound repair, Lebesgue-a.e.
`ArgMax` formulation, and $\ell^\infty$ terminal norm choice).

## Formalization Notes

Source paper: Yurii Averboukh and Aleksei Volkov, *"Planning problem for continuous-time finite
state mean field game with compact action space"*, `arXiv:2204.08736v1` (2022-04-19),
`PPMarkovMFG_a_arxiv.tex` (note that Remark 5.3 and Section 7 are present in this `v1` manuscript).

All counterexamples and refutations below are proved in Lean 4 strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lebesgue-a.e. `ArgMax` Optimality and Terminal Norm Choice

- **Locations**: `PPMarkovMFG_a_arxiv.tex:322-340` (Definition 3.2), `PPMarkovMFG_a_arxiv.tex:501-524`
  (proof of Theorem 5.1), and `PPMarkovMFG_a_arxiv.tex:565-573` (Definition 6.1).
- **Lebesgue-a.e. `ArgMax` optimality**: Definition 3.2(iii) (`PPMarkovMFG_a_arxiv.tex:334-337`)
  writes $\nu^*(t) \in \ArgMax(\dots)$ without explicitly specifying "a.e.", and the proof of
  Theorem 5.1 (`PPMarkovMFG_a_arxiv.tex:517-524`) deduces pointwise equality for every
  $t \in [0, T]$ from $\int_0^T \mu^*(t)[\dots]\,dt = 0$. In the Carathéodory / Lebesgue setting
  and for Young-measure disintegrations `YoungStrategy.kernel` (unique only up to null sets),
  integrability and vanishing of a nonpositive integral yield `ArgMax` optimality Lebesgue-a.e. on
  $(0, T]$. Accordingly, `IsClassicalSolution` and `IsClassicalSolutionWith` formalize condition
  (iii) Lebesgue-a.e. on `(0, T]`, which is necessary and sufficient for Theorem 5.1
  (`Papers.arxiv_2204_08736.FiniteStateMFG.isClassicalSolution_iff_exists_isOptimalControlTuple`).
- **Norm in bounded regret minimization**: Definition 6.1 (`PPMarkovMFG_a_arxiv.tex:568`) imposes
  $\|\varphi^n(T)\| \le \alpha^n$ without fixing a specific norm on $\mathbb{R}^d$.
  `IsBoundedOptimalControlTuple` uses Lean's canonical `Pi.norm` ($\ell^\infty$ norm
  $\max_i |\varphi_i(T)|$).
- **General nonnegativity of regret**: `Papers.arxiv_2204_08736.FiniteStateMFG.regret_nonneg`
  proves $J(m, \varphi, \mu, \nu) \ge 0$ for any continuous simplex-valued curve $m$ on $[0, T]$,
  Bellman solution $\varphi$, weakly measurable strategy $\nu$, and linear Kolmogorov solution $\mu$,
  with `Papers.arxiv_2204_08736.FiniteStateMFG.regret_nonneg_of_admissible` as its specialization
  to admissible 4-tuples.

### 2. Section 4 Counterexample: Terminal Distribution and Payoff Factor

- **Location**: `PPMarkovMFG_a_arxiv.tex:362` and `PPMarkovMFG_a_arxiv.tex:368-372,405-407`
  (Section 4).
- **Discrepancy (terminal distribution $m_T$)**: Line 362 writes the terminal distribution as
  $m_T = (1 - e^{-1/3}, e^{-1/3}, 0)$. However, integrating the Kolmogorov ODE for state $1$ under
  the unique switching control $\tilde{u}$ (`PPMarkovMFG_a_arxiv.tex:391-395,400`) gives
  $m_1(1) = \exp(-\int_{2/3}^1 1\,d\tau) = e^{-1/3}$ and $m_2(1) = 1 - e^{-1/3}$. Because
  $1 - e^{-1/3} < 1/2 < e^{-1/3}$ while every admissible Kolmogorov trajectory satisfies
  $m_1(1) \ge e^{-1/3}$ when $m_3(1) = 0$, the literal $m_T$ at line 362 violates reachability
  condition `(C4)`.
- **Lean disproofs & repair** (`Papers/arxiv_2204_08736/NonexistenceExample.lean`):
  - Literal unreachability: `Papers.arxiv_2204_08736.not_isReachable_exampleMTLiteral` and
    `Papers.arxiv_2204_08736.not_isReachable_exampleGameHalf_literal`.
  - Sharp repair: `exampleMTRepaired` $= (e^{-1/3}, 1 - e^{-1/3}, 0)$ satisfies `(C1)–(C4)`
    (`Papers.arxiv_2204_08736.isReachable_exampleMTRepaired`,
    `Papers.arxiv_2204_08736.isReachable_exampleGameHalf`).
- **Discrepancy (running payoff factor)**: Line 369 specifies $g_1(t, m, u) = -u^2$, whereas the
  Section 4 Bellman equation (line 406) writes $-u^2 / 2$. Nonexistence of classical
  planning solutions ($\mathbf{C} = \emptyset$) holds under both specifications and is proved for
  both in `Papers.arxiv_2204_08736.classicalSolutionSet_exampleGame_empty` ($g_1 = -u^2$) and
  `Papers.arxiv_2204_08736.classicalSolutionSet_exampleGameHalf_empty` ($g_1 = -u^2 / 2$).

### 3. Section 6 Proof Detail: Divergence of Terminal Bound Sequence

- **Location**: `PPMarkovMFG_a_arxiv.tex:628` (proof of Theorem 6.2(3)).
- **Discrepancy**: The proof sets $\alpha^n = n \|\varphi(T)\|$ to witness $\nu \in \mu_0\text{-}\mathbf{MR}$
  for $\nu \in \mathbf{C}$. If $\varphi(T) = 0$, then $n \|\varphi(T)\| \equiv 0$, failing
  $\alpha^n \uparrow +\infty$.
- **Resolution**: Using $\alpha^n = n + \|\varphi(T)\|$ preserves admissibility, strict monotonicity,
  and divergence $\alpha^n \uparrow +\infty$ for every $\varphi(T) \in \mathbb{R}^d$. Proved in
  `Papers.arxiv_2204_08736.FiniteStateMFG.classicalSolutionSet_subset_minimalRegret`, leaving
  Theorem 6.2 true as stated.

### 4. Section 7 Uniqueness Claims: Refuted Statements Under `(U3)(i)` and Impossible `(U3)(ii)`

Under standing assumptions `(C1)–(C4)`, `(U1)`, `(U2)` (continuous $g^0, g^1$), `(U3)(i)`
(strict Lasry–Lions monotonicity), strictly positive $\mu_0$, and $\mathbf{C} \neq \emptyset$
(jointly witnessed by `Papers.arxiv_2204_08736.uniquenessCounterexample_standing_hypotheses` in
`Papers/arxiv_2204_08736/UniquenessRefutations.lean`):

1. **Sound partial result**: Uniqueness of the mean-field population flow $m^1 = m^2$ on $[0, T]$
   holds and is proved in
   `Papers.arxiv_2204_08736.FiniteStateMFG.eqOn_m_of_isStrictLasryLionsMonotone`.
2. **Refuted: Proposition 7.1 value-function uniqueness (`PPMarkovMFG_a_arxiv.tex:685-687`)**:
   - The claim $\varphi^1(\cdot) = \varphi^2(\cdot)$ under `(U3)(i)` does not hold: adding any
     constant vector $c \mathbf{1}$ to $\varphi$ leaves both the Bellman ODE and the `ArgMax`
     condition invariant (`hamiltonian_add_const`), and distinct classical strategies
     `uniqExEta 0 ≠ uniqExEta 1` can furthermore induce value functions that do not even differ by
     an additive constant.
   - Refuted by `Papers.arxiv_2204_08736.not_prop_uniqueness_phi_under_U3i` and
     `Papers.arxiv_2204_08736.not_prop_uniqueness_phi_upToConst_under_U3i`.
3. **Refuted: Corollary 7.2 under `(U3)(i)` (`PPMarkovMFG_a_arxiv.tex:716-723`)**:
   - **Pair uniqueness per $\nu \in \mathbf{C}$**: Refuted by
     `Papers.arxiv_2204_08736.not_corollary_unique_pair_under_U3i`.
   - **Set equality $\mu_0\text{-}\mathbf{MR} = \mathbf{C}$**: Under `(U3)(i)`, $\mathbf{C}$ need
     not be closed (for `uniqExGame`, `uniqExEta k ∈ 𝐂` converges to `uniqExGammaStar ∈ μ₀-MR \ 𝐂`,
     so $\mu_0\text{-}\mathbf{MR} \neq \mathbf{C}$). Refuted by
     `Papers.arxiv_2204_08736.not_corollary_MR_eq_C_under_U3i`.
4. **Impossible hypothesis `(U3)(ii)` (`PPMarkovMFG_a_arxiv.tex:672-678`) and omitted dependents**:
   - Condition `(U3)(ii)` requires $H^0_i(t, \phi) = \max_{u \in U} [\sum_j Q_{ij}(t, u)\phi_j + g^0_i(t, u)]$
     to be strictly concave on $\mathbb{R}^d$. As a pointwise supremum of affine functions,
     $H^0_i(t, \cdot)$ is always convex on $\mathbb{R}^d$
     (`Papers.arxiv_2204_08736.convexOn_hamiltonian0`), hence can never be strictly concave on
     $\mathbb{R}^d$ for any $d \ge 1$ and compact nonempty $U$
     (`Papers.arxiv_2204_08736.not_strictConcaveOn_hamiltonian0`,
     `Papers.arxiv_2204_08736.FiniteStateMFG.not_U3ii_strictConcaveOn`). Because row sums of
     Kolmogorov matrices vanish, $H^0_i(t, \phi + c\mathbf{1}) = H^0_i(t, \phi)$, so $H^0_i(t, \cdot)$
     cannot be strictly convex on $\mathbb{R}^d$ either
     (`Papers.arxiv_2204_08736.FiniteStateMFG.not_U3ii_strictConvexOn`).
   - **Downstream results not formalized (depend on impossible condition `(U3)(ii)`)**:
     - Proposition 7.1 `(U3)(ii)` clause (`PPMarkovMFG_a_arxiv.tex:686-687`):
       $\nu^1 = \nu^2$ and determinism of optimal strategies.
     - Corollary 7.2 `(U3)(ii)` clause (`PPMarkovMFG_a_arxiv.tex:721-722`):
       $\mu_0\text{-}\mathbf{MR} = \mathbf{C} = \{\nu\}$ with pure feedback $\nu$.
