# Rational Exponents Near Two (`arXiv:2203.03375v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rational Exponents Near Two* by David Conlon and Oliver Janzer
(`arXiv:2203.03375v2`, published in *Advances in Combinatorics* 2022:9, 10 pp.).

All definitions, intermediate lemmas, and theorems in the paper — together with the cited external
results of Bukh–Conlon (random algebraic lower bound for balanced rooted powers),
Faudree–Simonovits (extremal number of uniform theta graphs), Kang–Kim–Liu (rooted-power shifting),
and Erdős–Simonovits / Jiang–Seiver (almost-regularization) — are proved in full under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or megatheorem axioms
and zero conditional conjecture hypotheses.

## Source & Attribution

- **Title**: *Rational Exponents Near Two*
- **Author(s)**: David Conlon, Oliver Janzer
- **Copyright**: Copyright © 2022 David Conlon, Oliver Janzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03375 (`arXiv:2203.03375v2`); DOI:
  https://doi.org/10.19086/aic.2022.9; *Advances in Combinatorics*, 2022:9, 10 pp.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

All paper declarations reside in `namespace Papers.arxiv_2203_03375` and are stated on Mathlib's
`SimpleGraph` and `SimpleGraph.extremalNumber` carriers together with `SimpleGraph.rootedPower`,
`SimpleGraph.rootedDensity`, `SimpleGraph.IsBalancedRooted`, `SimpleGraph.IsRealisableExponent`,
`SimpleGraph.RationalExponentsConjecture`, and `SimpleGraph.BukhConlonRootedTreeConjecture`:

| Paper Item | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| Conjecture 1.1 | Erdős–Simonovits Rational Exponents Conjecture on $[1, 2]$ | `IsRealisableExponent`, `RationalExponentsConjecture` |
| Theorem 1.2 | Every rational $2 - a/b$ with $b \ge \max(a, (a - 1)^2)$ ($b \ge 1$) is realisable | `isRealisableExponent_two_sub_div`, `isRealisableExponent_two_sub_div_of_pos`, `isRealisableExponent_rat_near_two` |
| Lemma 1.3 | Bukh–Conlon lower bound $\mathrm{ex}(n, F^t) = \Omega(n^{2 - 1/\rho})$ specialized to $F_{r,s}$ and $T_{r,s,s'}$ | `exists_le_extremalNumber_fPower`, `rpow_isBigO_extremalNumber_fPower`, `exists_le_extremalNumber_tPower` |
| Conjecture 1.4 | Bukh–Conlon Rooted Tree Conjecture | `BukhConlonConjecture` |
| Theorem 1.5 | $\mathrm{ex}(n, F_{r,s}^t) = O(n^{2 - \frac{r+1}{rs+r}})$ for $r \ge s + 2 \ge 3$, $t \ge 1$ (and matching $\Theta$ bound) | `exists_extremalNumber_fPower_le`, `extremalNumber_fPower_isBigO`, `exists_extremalNumber_fPower_isTheta` |
| Definition 2.1 | Heavy and light $(s+1)$-stars | `IsHeavyStar`, `IsLightStar` |
| Lemma 2.2 | Hypergraph Turán bound on the proportion of heavy $(s+1)$-stars | `exists_heavy_stars_fPower_le`, `exists_heavy_stars_bipartite_le` |
| Definition 2.3 | Nice labelled copies of $F_{r,s}$ (and $T_{r,s,s'}$) | `IsNiceCopy`, `IsNiceTCopy` |
| Definition 2.4 | Common branch locus $S(\dots)$ | `commonBranchLocus`, `commonBranchLocusWithExtra` |
| Definition 2.5 | $(c, k)$-rich labelled copies of $F_{r,s}$ (and $T_{r,s,s'}$) | `IsRichCopy`, `IsRichCopyWithExtra` |
| Lemma 2.6 | Many $(c, k)$-rich copies among nice copies with fixed leaves | `exists_richCopy_of_fixed_leaves`, `exists_richTCopy_of_fixed_leaves` |
| Lemma 2.7 | Linear-in-$n \delta^{rs+r}$ count of $(c, r)$-rich copies in almost-regular bipartite graphs | `exists_many_nice_richCopies`, `exists_many_nice_richTCopies` |
| Lemma 2.8 | Bipartite dependent random choice via light $(s+1)$-stars | `exists_fPower_of_bipartite_heavy_degree`, `isContained_fPower_of_bipartite_heavy_degree` |
| Theorem 2.9 | Subgraph containment $F_{r,s}^t \sqsubseteq G$ in almost-regular bipartite graphs | `exists_fPower_of_almostRegular_bipartite`, `exists_card_edgeFinset_le_of_fPower_free` |
| Theorem 3.1 | $\mathrm{ex}(n, T_{r,s,s'}^t) = O(n^{2 - \frac{r+1}{rs+r+s'}})$ for $s' \ge 1$, $s \ge s' - 1$, $r \ge s - s' + 1$, $t \ge 1$ | `exists_tPower_of_almostRegular_bipartite`, `exists_extremalNumber_tPower_le`, `extremalNumber_tPower_isBigO`, `exists_extremalNumber_tPower_isTheta` |

## Module Layout

- `Papers/arxiv_2203_03375/Defs.lean`: Core definitions, rooted tree families $T_{r,s,s'}$ and
  $F_{r,s}$, exact rooted densities, balancedness criteria, Bukh–Conlon lower bounds, and
  niceness/locus/richness predicates.
- `Papers/arxiv_2203_03375/HeavyStars.lean`: $(s+1)$-uniform hypergraph Turán bound on heavy stars
  and the bipartite dependent random choice lemma.
- `Papers/arxiv_2203_03375/RichCopies.lean`: Fixed-leaf pigeonhole extraction of rich copies and
  global counting of rich copies in almost-regular bipartite graphs.
- `Papers/arxiv_2203_03375/AlmostRegularEmbedding.lean`: Proof of the almost-regular bipartite
  embedding theorem for $F_{r,s}^t$ and the almost-regular max-cut reduction.
- `Papers/arxiv_2203_03375/ConcludingRemarks.lean`: Generalization to $T_{r,s,s'}^t$ in Section 3.
- `Papers/arxiv_2203_03375/MainTheorems.lean`: Assembly of the extremal upper bounds, tight
  $\Theta$-asymptotics, and realisability of all rational exponents $2 - a/b$ with
  $b \ge \max(a, (a - 1)^2)$ via rooted-power shifting and theta/tree families.
- `Papers/arxiv_2203_03375.lean`: Root re-export module.
