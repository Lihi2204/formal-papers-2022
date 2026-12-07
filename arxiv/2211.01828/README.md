# Erdős–Rényi Poissonized (`arXiv:2211.01828`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicolas Curien's *Erdős–Rényi Poissonized* (`arXiv:2211.01828`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero additional axioms.

## Formalization Notes

All section and line references below refer to the arXiv LaTeX source
`PoissonER.tex` (Nicolas Curien, *Erdős–Rényi Poissonized*,
`arXiv:2211.01828`, submitted `2022-11-03`, updated `2022-11-10`; no explicit `vN` version suffix
is recorded in the source distribution, while the Acknowledgments on line 305 reference feedback on
a first version of the note). None of the items below affects the truth of the paper's main
propositions or corollaries; each is a localized index, count, or sign discrepancy inside an
intermediate proof step or auxiliary formula, accompanied by a compiling Lean witness on the
paper's probability space and a formal proof of the repaired statement.

### 1. Excursion start index and core component split count in the proof of Corollary 3

- **Source location**: `PoissonER.tex` (`arXiv:2211.01828`), Section 2.1, proof of Corollary 3,
  line 251.

#### 1(a). Lower bound `1 ≤ j ≤ ε n` vs. `0 ≤ j ≤ ε n` in the definition of `I^{(n)}`

- **Note**: Line 251 defines
  $$I^{(n)} = \inf \left\{ i \le \varepsilon n : \mathbb{S}^{(n)}_i = \inf_{1 \le j \le \varepsilon n} \mathbb{S}^{(n)}_j \right\}$$
  and asserts that $\mathbb{S}^{(n)}$ performs an excursion above its running infimum over
  $[I^{(n)}, J^{(n)}]$. Because the inner infimum starts at $j = 1$ rather than $j = 0$ (where
  $\mathbb{S}^{(n)}_0 = 0$), whenever $\mathbb{S}^{(n)}_j > 0$ for all $1 \le j \le \lfloor \varepsilon n \rfloor$,
  the resulting index $I^{(n)}$ satisfies $\mathbb{S}^{(n)}_{I^{(n)}} > \mathbb{S}^{(n)}_0$ and is
  therefore not a running minimum of the walk starting at $0$.
- **Lean witness**: `Papers.arxiv_2211_01828.erratum_argmin_from_one_not_running_min`
  (`Papers/arxiv_2211_01828/FluidLimit.lean`) shows that for every $\alpha > 0$ and $p > 0$, there
  is a measurable event of strictly positive `poissonErdosRenyi α p`-measure on which
  `earliestArgminOn (lukasiewiczWalk g) 1 1 = 1` satisfies
  `lukasiewiczWalk g 0 < lukasiewiczWalk g 1`, failing the strict running-minimum property.
- **Formalized statement**: Taking the earliest argmin over $0 \le j \le \lfloor \varepsilon n \rfloor$
  (`giantStartIndex`, `FluidLimit.lean`) always yields a strict running minimum (`earliestArgminOn_lt`),
  so $[I^{(n)}, J^{(n)}]$ is genuinely a stack-component excursion and yields all conclusions of
  Corollary 3 (`cor_giant_supercritical_max`, `cor_giant_supercritical_second`,
  `cor_giant_supercritical_unique`).

#### 1(b)–(c). Off-by-one step index and exact count in `ΔS_{I^{(n)}} + 1` core subcomponents

- **Note**: Line 251 states that the stack component $\mathcal{C}^{(n)}$ explored over
  $[I^{(n)}, J^{(n)}]$ "is further split into $\Delta \mathbb{S}_{I^{(n)}} + 1$ components inside
  the core".
  1. Under the paper's increment convention $\Delta \mathbb{S}_k = \mathbb{S}_k - \mathbb{S}_{k-1}$
     (line 214), the core neighbors of the stack vertex explored at time $I^{(n)}$ are discovered at
     step $I^{(n)} + 1$, giving $\Delta \mathbb{S}_{I^{(n)} + 1} + 1$ sub-excursions rather than
     $\Delta \mathbb{S}_{I^{(n)}} + 1$. Whenever $I^{(n)} \ge 1$ is a strict running minimum,
     $\Delta \mathbb{S}_{I^{(n)}} = -1$, so $\Delta \mathbb{S}_{I^{(n)}} + 1 = 0$ even when the
     excursion explores nonempty core components.
  2. Moreover, edges within the core between vertices discovered in different sub-excursions can
     merge sub-excursions into fewer connected components of the core, so the number of core
     connected components inside $\mathcal{C}^{(n)}$ is at most $\Delta \mathbb{S}_{I^{(n)} + 1} + 1$
     rather than necessarily equal to it (for example, a root stack vertex adjacent to two
     mutually adjacent core vertices yields $\Delta \mathbb{S}_1 + 1 = 2$ sub-excursions but only
     $1$ core connected component).
- **Lean witness**: `Papers.arxiv_2211_01828.erratum_core_split_index_and_count`
  (`Papers/arxiv_2211_01828/FluidLimit.lean`) constructs, for every $\alpha > 0$ and $0 < p < 1$,
  two measurable events of strictly positive `poissonErdosRenyi α p`-measure exhibiting both
  phenomena directly on `coreGraph g` and `lukasiewiczWalk g`.
- **Formalized statement**: Each sub-excursion $[\tilde{I}^{(n)}, \tilde{J}^{(n)}]$ still explores a
  connected core subgraph inside a single connected component $C_0$ of `coreGraph g` satisfying
  $\tilde{J}^{(n)} - \tilde{I}^{(n)} \le |C_0| \le J^{(n)} - I^{(n)} - 1$
  (`subexcursion_connected_and_card_le`, `argmin_excursion_component_card_ge`), which suffices to
  establish Corollary 3 and the giant component CLT (`eq_clt_giant_core_size`).

### 2. Sign of `K_c = 𝒩(c · ℐ) - ℐ` in Section 2.2 ("CLT for the giant")

- **Source location**: `PoissonER.tex` (`arXiv:2211.01828`), Section 2.2 ("Refined estimates — CLT for the giant"),
  line 265.
- **Note**: For $c > 1$, line 265 defines
  $\mathcal{I} := \mathrm{argmin}\{\mathcal{N}(c \cdot k) - k : k \ge 0\}$ and writes that the
  number of connected components of $\mathrm{G_{Poi}}$ explored before finding the giant converges
  to $K_c = \mathcal{N}(c \cdot \mathcal{I}) - \mathcal{I}$, stating that $K_c$ is a geometric
  random variable with success parameter $\beta(c)$. Because $\mathcal{N}(0) - 0 = 0$, the minimum
  value $\mathcal{N}(c \cdot \mathcal{I}) - \mathcal{I}$ is everywhere $\le 0$ and strictly
  negative with probability $1 - \beta(c) > 0$, so it carries the opposite sign to the nonnegative
  component count.
- **Lean witness**: `Papers.arxiv_2211_01828.erratum_Kc_sign_negative`
  (`Papers/arxiv_2211_01828/GiantLimitWalk.lean`) proves that for every $c > 1$, the literal
  quantity `limitWalk c ω (limitGiantStart c ω) = (stdPoissonProcess (c * ℐ) ω : ℤ) - (ℐ ω : ℤ)`
  satisfies `≤ 0` everywhere on `stdExpSpace` and is `< 0` with exact probability
  `ENNReal.ofReal (1 - giantFraction c) > 0`.
- **Formalized statement**: Replacing $K_c$ by its negation
  $\mathcal{I} - \mathcal{N}(c \cdot \mathcal{I}) = -\min_{k \ge 0}(\mathcal{N}(c \cdot k) - k)$
  (`limitComponentsBeforeGiant`, `GiantLimitWalk.lean`), the pre-giant component count
  $-\mathbb{S}^{(n)}_{I^{(n)}}$ (`componentsBeforeGiant`) converges in distribution to
  `limitComponentsBeforeGiant c` (`tendstoInDistribution_componentsBeforeGiant`), and
  `limitComponentsBeforeGiant c` has exact law `ProbabilityTheory.geometricMeasure β(c)`
  (`hasLaw_limitComponentsBeforeGiant`).

## Source & Attribution

- **Title**: *Erdős–Rényi Poissonized*
- **Author(s)**: Nicolas Curien
- **Copyright**: Copyright © 2022 Nicolas Curien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01828 (`arXiv:2211.01828v2`, submitted `2022-11-03`, updated `2022-11-10`); arXiv math.PR, math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Source Version Note**: The source LaTeX file (`PoissonER.tex`) corresponds to `arXiv:2211.01828`
  (submitted `2022-11-03`, updated `2022-11-10`; no explicit `vN` version suffix is recorded in the
  source distribution, while the Acknowledgments on line 305 thank Svante Janson for feedback on a
  first version of the note). All line references below and in `## Formalization Notes` refer to
  `PoissonER.tex`.

## Scope & Foundations

Every definition, lemma, proposition, corollary, and main calculation in `PoissonER.tex` is
formalized faithfully under standard Lean axioms inside `namespace Papers.arxiv_2211_01828`, using
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Finite and countable binomial random graphs: `SimpleGraph.binomialRandom` and
  `SimpleGraph.ConnectedComponent` (`Mathlib`).
- Poisson and geometric laws: `ProbabilityTheory.poissonMeasure` and
  `ProbabilityTheory.geometricMeasure` (`Mathlib`, `TauCeti`).
- Unit-rate Poisson counting process, strong/compact-uniform laws of large numbers, and functional
  CLT (Equation (2)) in half-line Skorokhod space `SkorokhodSpace ℝ`:
  `PaperLib.Probability.FunctionalLimit.{TimeChange,HalfLineDonsker,PoissonLimit}`.

Two minor statement/sign discrepancies in `PoissonER.tex` (lines 251 and 265) are documented with
formal positive-probability witnesses and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Source section (`PoissonER.tex`) | Module | Main results |
|:--- |:--- |:--- |
| §1: Model `G_{Poi}(α, p)` & Lemma 1 (lines 196–212) | `Papers.arxiv_2211_01828.PoissonModel` | `PoissonERGraph`, `poissonErdosRenyi`, `coreGraph`, `corePlusRootGraph`, `map_exploreStepAt_poissonErdosRenyi`, `hasLaw_stackCoreDegree_poissonErdosRenyi`, `indepFun_stackCoreDegree_exploreStepAt` |
| §1: Lukasiewicz exploration & excursion invariants (lines 213–226, 251–252) | `Papers.arxiv_2211_01828.Exploration` | `explorationState`, `stepDiscovery`, `lukasiewiczWalk`, `excursion_visitedCore_sdiff_union_components`, `subexcursion_connected_and_card_le`, `argmin_excursion_component_card_ge`, `connectedComponent_excursion_or_disjoint` |
| §1: Root connectedness & Equation (1) (lines 213–226) | `Papers.arxiv_2211_01828.WalkRepresentation` | `corePlusRootGraph_connectedComponent_root`, `corePlusRootGraph_connected_iff`, `ae_corePlusRootGraph_connected_iff`, `iIndepFun_stepDiscovery`, `identDistrib_lukasiewiczWalk_of_poissonProcess`, `identDistrib_lukasiewiczWalk_renewalCountNat` |
| §2.1: Proposition 2 & giant indices (lines 232–253) | `Papers.arxiv_2211_01828.FluidLimit` | `fluidDrift`, `giantFraction`, `prop_fluid_limit`, `prop_fluid_limit_iSup`, `tendsto_prob_giantStartIndex_div`, `tendsto_prob_giantEndIndex_div`, `tendsto_prob_coreGiantStartIndex_div`, `tendsto_prob_coreGiantEndIndex_div`, `erratum_argmin_from_one_not_running_min`, `erratum_core_split_index_and_count` |
| §2.1: Corollary 3 (lines 248–253) | `Papers.arxiv_2211_01828.GiantComponent` | `maxComponentSize`, `secondMaxComponentSize`, `cor_giant_subcritical`, `cor_giant_supercritical_max`, `cor_giant_supercritical_second`, `cor_giant_supercritical_unique` |
| §2.1: Depoissonization Equation (3) & `G(n, c / n)` (lines 259–261) | `Papers.arxiv_2211_01828.GiantSandwich` | `sandwichMeasure`, `eq_sandwich_coupling`, `erdos_renyi_subcritical_giant`, `erdos_renyi_supercritical_max`, `erdos_renyi_supercritical_second`, `erdos_renyi_supercritical_unique` |
| §2.2: Fixed-horizon limit, `ℐ`, & geometric `K_c` (lines 262–265) | `Papers.arxiv_2211_01828.GiantLimitWalk` | `tendstoInDistribution_lukasiewiczWalk_limitWalk`, `tendstoInDistribution_giantStartIndex`, `tendstoInDistribution_componentsBeforeGiant`, `hasLaw_limitComponentsBeforeGiant`, `erratum_Kc_sign_negative` |
| §2.2: Giant component CLT Equation (4) (lines 265–267) | `Papers.arxiv_2211_01828.GiantCLT` | `eq_clt_giant_end`, `eq_clt_giant_stack_size`, `eq_clt_giant_core_end`, `eq_clt_giant_core_subexcursion_size`, `eq_clt_giant_core_size` |
| §2.2: Proposition 4 (lines 270–281) | `Papers.arxiv_2211_01828.AldousCritical` | `nearCriticalProb`, `rescaledNearCriticalWalk`, `aldousLimitPath`, `prop_aldous_near_critical` |
| §3: Hitting-time CLT Equation (5) (lines 287–293) | `Papers.arxiv_2211_01828.ConnectednessHit` | `connThresholdProb`, `hitNegOne`, `tendstoInDistribution_hitNegOne_general`, `eq_tau_neg_one_clt` |
| §3: Connectedness threshold Proposition 5 (lines 287–302) | `Papers.arxiv_2211_01828.Connectedness` | `prob_corePlusRootGraph_connected_eq_integral`, `tendsto_prob_corePlusRootGraph_connected`, `erConnectedProb_succ_ge`, `erConnectedProb_add_ge_exp`, `prop_erdos_renyi_connectedness` |

## Entry Point

Import `Papers.arxiv_2211_01828` (`Papers/arxiv_2211_01828.lean`) to access all formalized
results.
