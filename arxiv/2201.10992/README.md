# *Unpredictable dynamics in congestion games: memory loss can prevent chaos* (`arXiv:2201.10992v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski,
Michał Misiurewicz, and Georgios Piliouras, *Unpredictable dynamics in congestion games:
memory loss can prevent chaos* (`arXiv:2201.10992v2`).

All definitions, intermediate lemmas, propositions, theorems, and corollaries in Sections 3--4 of
`arXiv:2201.10992v2` are formalized **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or conjectural
hypotheses. A minor statement discrepancy in Lemma 4.4 (omitted $\sigma > 0$ condition and typo
$(1 - 2x)$ for $(1 - 2\overline{x})$), along with domain and scope clarifications for
Definition 3.2 and Theorems 4.20, 4.21, and 4.24, is documented in `## Formalization Notes`. (The
reusable Block--Guckenheimer--Misiurewicz--Young period-3 entropy bound
$\log\varphi \le h_{\mathrm{top}}$ is formalized in the shared library leaf
`PaperLib/Dynamics/Interval/PeriodThreeEntropy.lean` under standard Lean axioms.)

## Formalization Notes

All discrepancies listed below are from the compiled LaTeX source of
Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, and Georgios Piliouras,
*Unpredictable dynamics in congestion games: memory loss can prevent chaos* (`arXiv:2201.10992v2`).

### 1. Statement Discrepancy in Lemma 4.4 (Repaired)

- **Source location**: Lemma 4.4 (`sigma-jet-arxiv.tex:615-639`, Section 4.3 of
  `arXiv:2201.10992v2`).
- **Compiled statement**:
  "If $b \in (0, 1/2)$, then $\frac{d\overline{x}}{da} < 0$; if $b \in (1/2, 1)$, then
  $\frac{d\overline{x}}{da} > 0$. In particular, if $b \in (0, 1) \setminus \{1/2\}$ then
  $(1 - 2x)\frac{d\overline{x}}{da} < 0$."
- **Note**:
  1. *Omitted positivity condition $\sigma > 0$*: Under the standing assumptions of Section 4.1
     (`sigma-jet-arxiv.tex:502`: $a > 0$, $b \in (0, 1)$, $\sigma \in [0, 1]$), the boundary value
     $\sigma = 0$ yields $\overline{x}(a, b, 0) = b$ identically for all $a > 0$, so
     $\frac{d\overline{x}}{da} = 0$ rather than strictly negative ($b \in (0, 1/2)$) or strictly
     positive ($b \in (1/2, 1)$).
  2. *Variable typo $(1 - 2x)$*: The factor $1 - 2x$ in the second sentence is a typographical
     slip for $1 - 2\overline{x}$ (used in the proof of Proposition 4.10 at
     `sigma-jet-arxiv.tex:761-771`).
- **Counterexample & adjusted formulation in Lean (under standard Lean axioms)**:
  - `Papers.arxiv_2201_10992.deriv_ewaEquilibrium_sigma_zero`,
    `Papers.arxiv_2201_10992.ewaEquilibrium_monotonic_counterexample`, and
    `Papers.arxiv_2201_10992.not_one_sub_two_mul_deriv_lt_zero_sigma_zero` (in
    `Papers/arxiv_2201_10992/EquilibriumStability.lean`) show that at $\sigma = 0$ the derivative
    vanishes for every $a > 0$ and $b \in (0, 1)$, giving a counterexample to the unqualified
    literal statement.
  - Adding the explicit hypothesis $0 < \sigma$ and reading $(1 - 2\overline{x})$ gives the sharp
    repair proved in `Papers.arxiv_2201_10992.hasDerivAt_ewaEquilibrium`,
    `Papers.arxiv_2201_10992.deriv_ewaEquilibrium_eq` (Eq. (15), `sigma-jet-arxiv.tex:634`),
    `Papers.arxiv_2201_10992.deriv_ewaEquilibrium_lt_zero_of_lt_half`,
    `Papers.arxiv_2201_10992.deriv_ewaEquilibrium_gt_zero_of_half_lt`, and
    `Papers.arxiv_2201_10992.one_sub_two_mul_ewaEquilibrium_mul_deriv_lt_zero`.
  - Downstream Proposition 4.10 (`ewaEquilibrium_stability_threshold`) holds
    for all $\sigma \in [0, 1]$, handling $\sigma = 0$ directly from
    $f'_{a,b,0}(b) = 1 - a b (1 - b)$.

### 2. Domain and Scope Clarifications

- **Perturbed equilibria (Definition 3.2, `sigma-jet-arxiv.tex:325-327`, and Section 4.1,
  `sigma-jet-arxiv.tex:506, 516`)**: `IsEwaPerturbedEquilibrium a b σ x` is defined over all
  $x \in [0, 1]$ satisfying $f_{a,b,\sigma}(x) = x$, capturing the boundary equilibria $0$ and $1$
  when $\sigma \in [0, 1)$ (`isEwaPerturbedEquilibrium_iff_of_sigma_lt_one`,
  `isEwaPerturbedEquilibrium_sigma_zero_iff_eq`) as well as the unique equilibrium $\overline{x}$
  when $\sigma = 1$ (`isEwaPerturbedEquilibrium_sigma_one_iff`). The unique interior perturbed
  equilibrium $\overline{x} \in (0, 1)$ (`ewaEquilibrium`) is characterized by
  `isEwaPerturbedEquilibrium_ewaEquilibrium` (Remark 4.3, `sigma-jet-arxiv.tex:602-604`) and
  `isEwaPerturbedEquilibrium_iff_eq_ewaEquilibrium`.
- **Global period-2 attraction for $F$ (Theorem 4.20, `sigma-jet-arxiv.tex:1149-1193`)**:
  The statement in `sigma-jet-arxiv.tex:1153` writes "all points from $(0, 1)$", whereas the
  proof (`sigma-jet-arxiv.tex:1190-1191`) establishes global attraction for all $y \in \mathbb{R}$
  outside the countable preimage set $S$ of $\overline{y}$ (which is also required for the
  conjugacy transfer to $f_{a,b,\sigma}$ on $(0, 1)$ in Theorem 4.13).
  `exists_threshold_attracting_period_two_ewaConjugateMap` formalizes the full $\mathbb{R}$
  statement (strictly implying the $(0, 1)$ restriction).
- **Boundary $\sigma = 0$ in the chaotic regime (Theorems 4.21 & 4.24,
  `sigma-jet-arxiv.tex:1210-1214, 1260-1265`)**: While Theorems 4.21 and 4.24 write $\sigma > 0$,
  Corollary 4.25 (`sigma-jet-arxiv.tex:1277-1279`) applies them to $\sigma \in [0, 1)$.
  `exists_threshold_liYorke_and_coverEntropy_ewaMap` and
  `exists_minimalPeriod_three_ewaConjugateMap` generalize the hypothesis to $\sigma \in [0, 1]$
  and $\sigma < 1$, respectively.

## Source & Attribution

- **Title**: *Unpredictable dynamics in congestion games: memory loss can prevent chaos*
- **Author(s)**: Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras
- **Copyright**: Copyright © 2022 Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10992 (`arXiv:2201.10992v2`); arXiv cs.GT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_10992/Model.lean` | Congestion game, potential $\Phi_{a,b}$, EWA map $f_{a,b,\sigma}$, discounted MWU derivation, perturbed equilibria | §3.1--3.3, §3.5, Fig. 2 |
| `Papers/arxiv_2201_10992/ConjugateMap.lean` | Conjugate map $F_{a,b,\sigma}$, derivatives 1--3, negative Schwarzian (Lemma 4.2), critical points & limits | §4.2, Lemma 4.2 |
| `Papers/arxiv_2201_10992/DynamicsAndConjugacy.lean` | Topological attraction/repulsion, derivative tests, $0/1$ repulsion, derivatives & monotonicity of $f_{a,b,\sigma}$, conjugacy $(0,1) \simeq_t \mathbb{R}$ (Remark 4.1) | §3.4, §4.1, §4.2 |
| `Papers/arxiv_2201_10992/ConjugateFixedPoint.lean` | Unique fixed point $\overline{y}$, half-line global attraction (Lemma 4.8), local-to-global attraction (Lemma 4.9) | Lemmas 4.8--4.9 |
| `Papers/arxiv_2201_10992/ConjugateAsymptotics.lean` | Linear comparison maps (Lemmas 4.15--4.16), $I_\pm$ trapping (Lemmas 4.17--4.19), period-2 theorem (Theorem 4.20), period-3 orbit (Lemmas 4.22--4.23, Theorem 4.24) | §4.5 (on $F$) |
| `Papers/arxiv_2201_10992/EquilibriumStability.lean` | Interior equilibrium (Proposition 4.5), monotonicity (Lemma 4.4 formalization note + repair), global attraction (Theorem 4.7), stability threshold (Propositions 4.10--4.11), logit dichotomy (Proposition 4.12) | §4.1, §4.3, §4.4 |
| `Papers/arxiv_2201_10992/PeriodTwoAndChaos.lean` | Attracting period-2 regime (Theorem 4.13, Corollary 4.14), Sharkovskii periods, Li--Yorke chaos & entropy $\ge \log\frac{1+\sqrt{5}}{2}$ (Theorem 4.21, Corollary 4.25), joint congestion-game witnesses | §4.5 (on $f_{a,b,\sigma}$) |

## Key Formalized Results

- **Model & Discounted MWU Derivation (`Model.lean`)**:
  `ewaCostFirst`, `ewaCostSecond`, `IsEwaNashEquilibrium`, `isEwaNashEquilibrium_iff_eq`,
  `ewaPotential`, `isMinOn_ewaPotential`, `ewaMap`, `ewaWeightFirst`, `ewaWeightSecond`,
  `ewaWeight_ratio_succ_eq_ewaMap`, `IsEwaPerturbedEquilibrium`,
  `isEwaPerturbedEquilibrium_sigma_zero_iff_eq`,
  `isEwaPerturbedEquilibrium_iff_eq_add_log`, `isEwaPerturbedEquilibrium_iff_cost_diff`,
  `isEwaPerturbedEquilibrium_iff_cost_diff_of_add_eq_one`.
- **Stability, Conjugacy & Schwarzian Theory (`ConjugateMap.lean`, `DynamicsAndConjugacy.lean`, `ConjugateFixedPoint.lean`)**:
  `IsAttractingFixedPtOn`, `IsRepellingFixedPtOn`, `IsAttractingPeriodicPtOn`,
  `IsRepellingPeriodicPtOn`, `isRepellingFixedPtOn_ewaMap_zero`,
  `isRepellingFixedPtOn_ewaMap_one`, `hasNegSchwarzianOn_ewaConjugateMap` (Lemma 4.2),
  `ewaConjugacyHomeomorph` (Remark 4.1), `tendsto_iterate_ewaConjugateMap_of_Iio_attracted` /
  `_of_Ioi_attracted` (Lemma 4.8), `tendsto_iterate_ewaConjugateMap_of_isAttracting` (Lemma 4.9).
- **Equilibrium & Threshold Analysis (`EquilibriumStability.lean`)**:
  `isEwaPerturbedEquilibrium_ewaEquilibrium` (Remark 4.3),
  `isEwaPerturbedEquilibrium_iff_of_sigma_lt_one`, `isEwaPerturbedEquilibrium_sigma_one_iff`,
  `ewaEquilibrium_monotonic_counterexample` / `hasDerivAt_ewaEquilibrium` /
  `one_sub_two_mul_ewaEquilibrium_mul_deriv_lt_zero` (Lemma 4.4),
  `ewaEquilibrium_mem_Ioo_of_lt_half` / `tendsto_ewaEquilibrium_nhdsGT_zero` /
  `tendsto_ewaEquilibrium_atTop` (Proposition 4.5),
  `tendsto_ewaEquilibrium_sigma_nhdsGE_zero` (Remark 4.6),
  `tendsto_iterate_ewaMap_Ioo_of_isAttracting` / `_Icc_of_isAttracting_sigma_one` (Theorem 4.7),
  `ewaEquilibrium_stability_threshold` (Proposition 4.10),
  `exists_uniform_repelling_threshold_of_sigma_pos` / `exists_attracting_nash_of_sigma_zero`
  (Proposition 4.11), `ewaMap_sigma_one_dichotomy` (Proposition 4.12).
- **Period-Two Trapping, Chaos & Entropy Bounds (`ConjugateAsymptotics.lean`, `PeriodTwoAndChaos.lean`)**:
  `exists_threshold_attracting_period_two_ewaConjugateMap` (Theorem 4.20),
  `exists_minimalPeriod_three_ewaConjugateMap` (Theorem 4.24),
  `exists_threshold_attracting_period_two_ewaMap` (Theorem 4.13),
  `exists_threshold_attracting_period_two_ewaMap_of_mem` (Corollary 4.14),
  `exists_threshold_liYorke_and_coverEntropy_ewaMap` (Theorem 4.21),
  `exists_threshold_chaos_ewaMap_of_mem` (Corollary 4.25),
  and `exists_congestion_game_regime_transition_witness`.
