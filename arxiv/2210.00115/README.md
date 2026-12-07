# A Geometric Framework for Asymptoticity and Expansivity in Topological Dynamics

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastián Donoso, Alejandro Maass, and Samuel Petite,
*A geometric framework for asymptoticity and expansivity in topological dynamics*
(`arXiv:2210.00115`, published in *Transactions of the American Mathematical Society*,
https://doi.org/10.1090/tran/9269).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero `sorry`s.

## Scope and Section-to-Module Mapping

The formalization covers all main theorems, propositions, lemmas, and corollaries of Sections 1–6
of `arXiv:2210.00115`:

| Paper section & results | Lean module | Main declarations |
|---|---|---|
| Section 2: horofunctions, horoballs, Prop 2.1 (`lem:BigHoroball`), Lemmas 2.2–2.5 (`lem:NonemptyHoroball`, `lem:geomHoroball`, `lem:geomHoroball2`, `lem:geomHoroball3`) | `Papers/arxiv-2210.00115/Horoballs.lean` | `subsetHoroboundary`, `groupHoroboundary`, `horoball`, `rightWordMetricSpace`, `exists_ball_subset_horoball_of_unbounded_below`, `exists_ball_subset_horoball_rightWordMetric`, `exists_horoball_inter_ball_nonempty`, `exists_horoball_closure_inter_closedBall_mul_subset_one`, `exists_horoball_closure_inter_closedBall_mul_subset`, `exists_subset_inter_ball_mul_subset_ball` |
| Section 3: Thm 1.2 / Thm 3.1 (`theo:SchwartzmannVersionAbstraite`), Def 3.3, Thm 3.4 (`thm:directed_RC`) | `Papers/arxiv-2210.00115/RobinsonCrusoe.lean` | `robinson_crusoe_dist`, `robinson_crusoe`, `IsPointwiseRepulsed`, `directed_robinson_crusoe_dist`, `directed_robinson_crusoe` |
| Section 4.1: Thm 1.1 (`thm_1_intro`), Thm 4.3 (`theo:factors_general1`), Thm 4.4 (`theo:factors_general`), Thm 4.5 (`theo:factors_general2`) | `Papers/arxiv-2210.00115/Asymptotics.lean` | `IsAsymptoticPairRel`, `IsAsymptoticPair`, `IsBoundedToOne`, `isBoundedToOne_or_exists_asymptotic_pair_rel`, `exists_asymptotic_pair_of_infinite`, `exists_directed_asymptotic_pair_rel_general`, `exists_directed_asymptotic_pair_rel` |
| Section 4.2: Cor 4.7 (`cor:lemIII`) | `Papers/arxiv-2210.00115/Continua.lean` | `ConnectedCompacts`, `exists_horoball_connected_diam_lt` |
| Section 5: Def 5.1 (`def:NDhoroball`), Lemma 5.2 (`lem:BLclosdness`), non-$H$-expansivity corollary, Theorem 5.5 (`theo:half_space_nonexpansive`), Corollary 5.6 (`cor:half_space_Z2`), Thm 1.3 (`Thm:intro2`) | `Papers/arxiv-2210.00115/ZdNonexpansive.lean` | `IsNonexpansiveHoroballRel`, `IsExpansiveAlong`, `IntLattice`, `exists_unit_vec_horofunction_eq_inner`, `exists_horofunction_eq_inner_of_mem_sphere`, `ndEps`, `ndSet`, `isClosed_ndEps`, `isClosed_ndSet`, `exists_nonexpansive_l2_halfSpace`, `ndSet_inter_closedHalfSpace_nonempty`, `zero_mem_convexHull_ndSet`, `iInter_openHalfSpace_ndSet_eq_empty`, `iInter_openHalfSpace_ndSet_trivial_eq_empty` |
| Section 6 (auxiliary): relative equicontinuity, relative distality, Auslander's $\mathbf{RP}(\pi) = \Delta_X$ criterion, Ellis enveloping semigroup lifting, shift-centralizer uniform separation | `Papers/arxiv-2210.00115/RelativeDistality.lean` | `IsFactorMap`, `fiberRel`, `IsEquicontinuousFactor`, `IsDistalFactor`, `relRegionallyProximal`, `isEquicontinuousFactor_iff_relRegionallyProximal_eq_diagonal`, `ellisFactorMap`, `isAlmostPeriodicPt_fiberRel_of_isDistalFactor`, `exists_uniform_sep_centralizer_subshift`, `finite_of_isEquicontinuous_of_uniform_sep` |
| Section 6 (main): Prop 6.1 (`prop:EquivptwiseRecurrent`), Cor 6.2 (`cor:factor_distals_are_equicontinuous`), Cor 6.3 (`cor:NoDistalCantorAction`), Cor 6.4 (`cor:MeyerovitchSalo`) | `Papers/arxiv-2210.00115/CantorDynamics.lean` | `forall_isAlmostPeriodicPt_iff_isClosed_orbitClosureRel`, `isDistalFactor_iff_isEquicontinuousFactor_of_zeroDim`, `isDistal_iff_isEquicontinuous_of_zeroDim`, `finite_of_fg_centralizer_subshift_finite_orbits` |
| Formalization notes counterexamples and intended-domain non-vacuity witnesses | `Papers/arxiv-2210.00115/ErrataWitnesses.lean` | `counterexample_theo_factors_general_proof_step`, `counterexample_horoboundary_mem_range_emb`, `counterexample_compact_infinite_group_circle`, `nonvacuity_zd_fullshift`, `nonvacuity_continua_interval` |

The expository remarks, open questions (`ques:realization`, `ques:intersection_nonexpansive`,
etc.), and illustrative examples (Ledrappier's shift, Example 5.7) are not part of the numbered
theorem/proposition/lemma/corollary statements and are not formalized separately.

Three mathematical discrepancies in the compiled source text (and their compiling Lean
counterexamples and amended statements/proofs) are documented in `## Formalization Notes`.

## Building

```bash
lake build
```

## Formalization Notes

The items below record mathematical discrepancies found in the compiled LaTeX source
`main.tex` (`arXiv:2210.00115`, *A geometric framework for
asymptoticity and expansivity in topological dynamics*, by Sebastián Donoso, Alejandro Maass, and
Samuel Petite), together with compiling Lean 4 counterexamples in
`Papers/arxiv-2210.00115/ErrataWitnesses.lean` and the repaired proofs used in the formalization.

### 1. Horoboundary definition $\partial G = \overline{b(G)} \setminus b(G)$ vs. sequential limits from infinity (Section 2, lines 180–182)

- **Source location**: `main.tex`, Section 2, equation (line 180) and
  subsequent discussion of $\bigoplus_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ (line 276).
- **Note**: Line 180 defines $\partial G = \overline{b(G)} \setminus b(G)$ in the
  compact-open topology, while line 182 and the proofs of Proposition 2.1, Lemma 2.2, and the
  weighted $\bigoplus_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ example on line 276 treat
  $\partial G$ as the compact set of compact-open limits of $b_{g_n}$ along sequences
  $g_n \to \infty$ (i.e., leaving every ball around $1_G$). For a general proper right-invariant
  metric, a sequence $g_n \to \infty$ can satisfy $b_{g_n} \to b_g \in b(G)$, so
  $\overline{b(G)} \setminus b(G)$ need not contain all limits from infinity and need not be
  closed.
- **Lean counterexample**: `Papers.arxiv_2210_00115.counterexample_horoboundary_mem_range_emb` in
  `Papers/arxiv-2210.00115/ErrataWitnesses.lean` constructs the locally finite group
  $G = \bigoplus_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ (`FinSupportBool`) with the proper
  bi-invariant weighted $\ell_1$ metric $d(a, b) = \sum_{i \in a \triangle b} (i + 1)$ and proves
  that along the basis sequence $e_n = \{n\}$ (with $d(e_n, 1_G) = n + 1 \to \infty$), the
  horofunction embeddings $b_{e_n}$ converge in the horofunction compactification to
  $b_{1_G} \in b(G)$, whose horoball is empty.
- **Resolution**: Defining the horoboundary sequentially as the set of compact-open limits of
  $b_{g_n}$ along sequences $g_n \to \infty$ (`Papers.arxiv_2210_00115.groupHoroboundary`, and more
  generally `Papers.arxiv_2210_00115.subsetHoroboundary`) makes $\partial G$ closed and compact for every
  proper metric space and matches all proofs in Sections 2–6 (including Proposition 2.1 and
  Lemmas 2.2–2.5).

### 2. Intermediate inclusion $k^{-1} \in \bigcap_{H \in \mathcal{H}_{\partial G_k}} H$ in the proof of Theorem 4.4 (Section 4.1, line 662)

- **Source location**: `main.tex`, Section 4.1, proof of Theorem 4.4
  (`theo:factors_general`, line 662).
- **Note**: In the proof of Theorem 4.4, the paper defines
  $G_k = \{g \in G : k^{-1} \in B_{d(1_G, g)}(g)\}$ (equivalently $\{g \in G : b_g(k^{-1}) < 0\}$)
  and asserts that $k^{-1} \in \bigcap_{H \in \mathcal{H}_{\partial G_k}} H$. However, passing
  from the strict inequality $b_{g_n}(k^{-1}) < 0$ to a limit $j = \lim_{n \to \infty} b_{g_n}$
  only guarantees $j(k^{-1}) \le 0$, so $k^{-1}$ can lie on the boundary $\{j = 0\}$ rather than
  in the open horoball $H_j = \{j < 0\}$.
- **Lean counterexample**: `Papers.arxiv_2210_00115.counterexample_theo_factors_general_proof_step` in
  `Papers/arxiv-2210.00115/ErrataWitnesses.lean` takes $G = \mathbb{Z}^2$ with the Euclidean
  $\ell_2$ metric (`IntLattice 2`) and $k = (1, 0)$, shows that $g_n = (-1, n + 1)$ lies in $G_k$
  for every $n \in \mathbb{N}$ and diverges to infinity, and proves that its limit horofunction
  $j \in \partial G_k$ satisfies $j(k^{-1}) = 0$, whence $k^{-1} \notin H_j$.
- **Resolution**: Theorems 4.4 and 4.5 themselves hold verbatim without any additional hypotheses.
  In `Papers/arxiv-2210.00115/Asymptotics.lean`
  (`exists_directed_asymptotic_pair_rel_general` and `exists_directed_asymptotic_pair_rel`), the
  proof is repaired directly by working on the compact paired horoboundary
  $P \subseteq \overline{b(G)} \times \overline{b(G)}$ of limits of $(b_{g_n}, b_{g_n^{-1}})$
  and applying a uniform-threshold compactness argument to the closed slice
  $\{(j, j') \in P : j'(k) \ge 0\}$, bypassing the strict-to-nonstrict boundary leak on $G_k$.

### 3. "Infinite group" vs. non-compact / unbounded group in Theorems 1.1, 1.2 / 3.1, 4.3, and Corollary 4.7

- **Source location**: `main.tex`, Theorem 1.1 (`thm_1_intro`,
  line 125), Theorem 1.2 (`theo1:SchwartzmannVersionAbstraite`, line 129), Theorem 3.1
  (`theo:SchwartzmannVersionAbstraite`, line 426), Theorem 4.3
  (`theo:factors_general1`, line 595), and Corollary 4.7 (`cor:lemIII`, line 683).
- **Note**: The paper works in the general setting of second-countable locally compact
  topological groups $G$ endowed with a proper right-invariant metric (Section 2, line 156;
  Section 3, line 422; Section 4.1, line 669), and states the five results above under the
  hypothesis that $G$ is an *infinite* group. However, a compact infinite topological group
  (such as the circle group $\mathbb{S}^1 \subseteq \mathbb{C}$) is bounded for any continuous
  metric, so its horoboundary $\partial G$ is empty (as already noted on line 181: *"This set is
  not empty if $G$ is unbounded"*). Thus the existential horoball conclusions of these results
  cannot hold for compact infinite groups. (For discrete/countable groups, being infinite is
  equivalent to being non-compact.)
- **Lean counterexample**: `Papers.arxiv_2210_00115.counterexample_compact_infinite_group_circle` in
  `Papers/arxiv-2210.00115/ErrataWitnesses.lean` verifies that the unit circle group `Circle`
  ($\mathbb{S}^1 \subseteq \mathbb{C}$) with its standard chord metric is infinite, proper, and
  right-invariant, yet both its sequential horoboundary `groupHoroboundary Circle` and its
  topological horoboundary `Metric.Horoboundary (1 : Circle)` ($\overline{b(G)} \setminus b(G)$)
  are empty.
- **Resolution**: In `RobinsonCrusoe.lean`, `Asymptotics.lean`, and `Continua.lean`, the
  formalized statements assume `¬ CompactSpace G` (which for a proper metric space is equivalent
  to unboundedness and coincides with infiniteness for discrete groups). Under this assumption,
  every theorem holds without further modification.

## Source & Attribution

- **Title**: *A geometric framework for asymptoticity and expansivity in topological dynamics*
- **Authors**: Sebastián Donoso, Alejandro Maass, and Samuel Petite
- **Source**: `arXiv:2210.00115v3` (https://arxiv.org/abs/2210.00115v3); published in *Transactions
  of the American Mathematical Society*, 2024, DOI https://doi.org/10.1090/tran/9269
- **Copyright**: Copyright © 2022–2024 Sebastián Donoso, Alejandro Maass, and Samuel Petite
  (retained under the CC BY 4.0 license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of warranties**: The source work is provided as-is without warranty as specified in
  Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- **Adaptation notice**: The Lean 4 modules (`Papers/arxiv-2210.00115.lean` and
  `Papers/arxiv-2210.00115/**/*.lean`) and accompanying `README.md` are an
  AI-generated formalization adapted from the source preprint.
- **Non-endorsement**: This formalization is an independent adaptation and does not imply
  endorsement by the authors of the source paper.
