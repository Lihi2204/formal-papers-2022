# A Counterexample to a Conjecture on the Chromatic Number of $r$-Stable Kneser Hypergraphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2203.03019v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A counterexample to a conjecture on the chromatic number of $r$-stable Kneser hypergraphs*
- **Author(s)**: Hamid Reza Daneshpajouh
- **Copyright**: Copyright © 2022 Hamid Reza Daneshpajouh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03019 (`arXiv:2203.03019v2`, 6 March 2022); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, conjecture statements, propositions, proofs, footnote
generalizations, and remarks of `arXiv:2203.03019v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems. Two open conjectures discussed
in the paper — Ziegler's $r$-stable Kneser hypergraph conjecture
(`Hypergraph.ZieglerStableKneserConjecture`) and Daneshpajouh's almost-$r$-stable
colorability-defect conjecture (`Papers.arxiv_2203_03019.DaneshpajouhAlmostStableConjecture`,
specializing `Hypergraph.AlmostStableKneserConjectureAt`) — are modeled as explicit `Prop`
predicates, with the conditional implication in the closing remark proved as an explicit
implication `(h : DaneshpajouhAlmostStableConjecture) → ...` alongside the unconditional one-color
extension bound
$\chi(\mathrm{KG}^r(\mathcal{F}_{\widetilde{r\text{-}\mathrm{stab}}})) - \chi(\mathrm{KG}^r(\mathcal{F}_{r\text{-}\mathrm{stab}})) \le 1$.

Ground sets $[n] = \{1, \dots, n\}$ are modeled canonically by `Fin n` (`0`-indexed
$\{0, \dots, n - 1\}$ via the distance-preserving shift $x \mapsto x + 1$), and set systems on $[n]$
with nonempty members are modeled on `Hypergraph (Fin n)` with `V(G) = Set.univ` and
`G.HasNonemptyEdges` (with proven equivalence to arbitrary hypergraphs on `Fin n`).

## Module Mapping

| Source section | Lean module(s) | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (Preliminaries, Lovász, Schrijver, & Alon–Frankl–Lovász formulas, Ziegler's conjecture) | `PaperLib/Combinatorics/Hypergraph/{Kneser,EquitableDefect,StableKneser,ZieglerKneser}.lean` | `Hypergraph.Colorable`, `Hypergraph.chromaticNumber`, `Hypergraph.colorabilityDefect`, `Hypergraph.kneserHypergraph`, `Set.IsSStable`, `Set.IsAlmostSStable`, `Hypergraph.sStableSub`, `Hypergraph.almostSStableSub`, Lovász, Schrijver, & Alon–Frankl–Lovász formulas, `Hypergraph.ZieglerStableKneserConjecture` |
| Abstract, Section 1–2 Definitions, & Closing Remark | `Papers/arxiv_2203_03019/Defs.lean` | `FrickStableKneserBound`, `FrickStableKneserConjecture`, `FrickNonemptyStableKneserConjecture`, `DaneshpajouhAlmostStableConjecture`, closing remark one-color and conditional slack bounds, `nonStableTwoHypergraph`, `daneshpajouhHypergraph`, `strideIntervalBlock`, `strideWrapBlock` |
| Section 2, First Counterexample & Footnote 1 ($\mathcal{F}(n, r)$) | `Papers/arxiv_2203_03019/NonStableFamily.lean` | Exact modular defect `(nonStableTwoHypergraph n r).colorabilityDefect r = n % r` (`2 ≤ r ≤ n`), `n = k * r + 1` evaluation `= 1`, `r ∤ n` Footnote 1 refutation, `¬ FrickStableKneserConjecture` |
| Section 2, Second Counterexample ($\mathcal{F}_{r\text{-}\mathrm{stab}} \neq \emptyset$): $r$-Stable Subhypergraph & Interval Blocks | `Papers/arxiv_2203_03019/AugmentedFamily.lean` | `E(ℱ_{r-stab})` characterization, union size `2r - 1`, `χ(KG^r(ℱ_{r-stab})) = 1`, interval clique blocks `strideIntervalBlock`, unique `(r - 1)`-element hitting set |
| Section 2, Exact Defect, Nonempty-$r$-Stable Refutation, & Almost-$r$-Stable Evaluation | `Papers/arxiv_2203_03019/AugmentedRefutation.lean` | Wrap-around block `strideWrapBlock`, `r ≤ cd_r(ℱ)` (in fact `= r`) on `n = r(2r - 1)`, `¬ FrickNonemptyStableKneserConjecture`, `χ(KG^r(ℱ_{\widetilde{r-stab}})) = 2`, exact slack `1` |
| Paper Export | `Papers/arxiv_2203_03019.lean` | Re-exports all paper modules and documents source correspondence |
