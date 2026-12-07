# Loss Functions for Classification using Structured Entropy (`arXiv:2206.07122v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Loss Functions for Classification using Structured Entropy*
- **Author(s)**: Brian Lucena
- **Copyright**: Copyright © 2022 Brian Lucena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07122 (`arXiv:2206.07122v1`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, theorems,
loss-function derivations, and concrete structural constructions in Brian Lucena's paper
*"Loss Functions for Classification using Structured Entropy"* (`arXiv:2206.07122v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All formalizable mathematical material in `arXiv:2206.07122v1` (Sections 3–4, Appendix A.1, and
Appendix A.4) is formalized without `sorry` or extra axioms. Section 5 and Appendices A.2–A.3
consist of empirical neural-network and gradient-boosting training experiments and trajectories on
CIFAR-100 and NOAA weather data and are outside the scope of this formalization.

## Modules

- [`Papers/arxiv_2206_07122.lean`](Papers/arxiv_2206_07122/): umbrella module re-exporting all
  thirteen submodules.
- [`StructuredEntropy.lean`](Papers/arxiv_2206_07122/StructuredEntropy.lean): partition coarsenings, structured Shannon
  entropy $H(Y_Z)$, random-block conditional entropy equivalence $H(Y_Z) = H(Z(Y) \mid Z)$,
  trivial random partitions, and block-universe bound $\lvert \mathcal{T} \rvert \le 2^n - 1$.
- [`DerivedEntropies.lean`](Papers/arxiv_2206_07122/DerivedEntropies.lean): product partitions and structures, conditional
  structured entropy monotonicity $H(Y_Z \mid X_W) \le H(Y_Z)$, structured mutual information
  symmetry $I(Y_Z; X_W) = I(X_W; Y_Z)$, joint random partitions, and the joint structured entropy
  chain rule $H(X_W, Y_Z) = H(X_W) + H(Y_Z \mid X_W)$.
- [`RelativeEntropy.lean`](Papers/arxiv_2206_07122/RelativeEntropy.lean): extended and real-valued relative structured
  entropy (structured KL divergence), structured cross-entropy, structured Gibbs inequality, and
  positive-definiteness when the singleton partition lies in the support.
- [`HospitalExample.lean`](Papers/arxiv_2206_07122/HospitalExample.lean): 3-outcome hospital running example, exact law of
  the random block $Z(Y)$, and binary-entropy decomposition.
- [`HospitalMaxEntropy.lean`](Papers/arxiv_2206_07122/HospitalMaxEntropy.lean): Shannon grouping identity, unique global
  maximizer $p_1 = p_2 = \frac{1}{2(1 + 2^{-q_1})}$, and $q_1 = 1$, $q_1 \to 0$, $q_1 = 0$ limits.
- [`ConditionalLoss.lean`](Papers/arxiv_2206_07122/ConditionalLoss.lean): conditional KL divergence and cross-entropy,
  empirical marginal and conditional distributions, and the standard empirical log-loss identity.
- [`StructuredLoss.lean`](Papers/arxiv_2206_07122/StructuredLoss.lean): structured conditional KL divergence and
  cross-entropy, structured empirical cross-entropy loss identity, and a 3-sample separation
  witness.
- [`HierarchicalCutsets.lean`](Papers/arxiv_2206_07122/HierarchicalCutsets.lean): minimal root-to-leaf separating cutsets
  on finite rooted trees, antichain characterization, induced leaf partitions, and a 5-vertex
  branching tree witness.
- [`CircularStructure.lean`](Papers/arxiv_2206_07122/CircularStructure.lean): 12-month circular structure on
  `SimpleGraph.cycleGraph 12`, connected-block verification, and uniform structured entropy.
- [`GraphicalStructure.lean`](Papers/arxiv_2206_07122/GraphicalStructure.lean): connected-component partitions,
  spanning-tree $(m-1)$-edge deletion into $m$ connected blocks, variable random partitions, and a
  concrete 12-month graphical witness.
- [`Cifar100Taxonomy.lean`](Papers/arxiv_2206_07122/Cifar100Taxonomy.lean): explicit 4-level CIFAR-100 taxonomy (100
  classes, 20 superclasses, 8 categories, 4 supercategories), surjective level maps, and 5-class
  superclass fibers.
- [`Cifar100Partitions.lean`](Papers/arxiv_2206_07122/Cifar100Partitions.lean): CIFAR-100 strict refinement chain
  $\mathcal{S}_0 < \mathcal{S}_1 < \mathcal{S}_2 < \mathcal{S}_3$, uniform 4-level random
  partition, structured entropy separation bounds, and `maple`/`oak`/`trout` contrast.
- [`Cifar100Tree.lean`](Papers/arxiv_2206_07122/Cifar100Tree.lean): 133-node rooted CIFAR-100 taxonomy tree and minimal
  level-cutset partition correspondence.
- `## Formalization Notes`: formalization notes (`None.`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2206.07122v1`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (`maple` / `oak` / `trout`) | Tree vs. fish block contrast in CIFAR-100 | `Cifar100Partitions.lean` (`cifar100_maple_oak_trout`) |
| Sec. 3.1 | Partitions, coarsenings, structured entropy $H(Y_Z)$, random block $H(Z(Y) \mid Z)$, trivial random partition, block bound $\lvert \mathcal{T} \rvert \le 2^n - 1$ | `StructuredEntropy.lean` (`coarsen_shannonEntropy_le`, `structuredEntropyRV_eq_condEntropyRVReal`, `pmfStructuredEntropy_pure_bot`, `structure_blocks_card_le`) |
| Sec. 3.1 (Hospital example) | 3-outcome hospital space $\{1,2,3\}$, $Z(Y)$ law, binary-entropy formula, unique maximizer $p_1 = p_2 = \frac{1}{2(1 + 2^{-q_1})}$ and $q_1 = 1$, $q_1 \to 0$ limits | `HospitalExample.lean` (`hospitalStructure`, `hospitalRandomBlockPMF`, `hospitalStructuredEntropy_eq`), `HospitalMaxEntropy.lean` (`hospitalMaxParam`, `hospitalStructuredEntropy_eq_hospitalMaxParam_iff`, `tendsto_hospitalMaxParam_zero`) |
| Sec. 3.2 (Thms. 14, 17, 23) & App. A.1 (Thms. 24–26) | Conditional structured entropy $H(Y_Z \mid X_W) \le H(Y_Z)$, symmetric mutual information $I(Y_Z; X_W) = I(X_W; Y_Z)$, product partitions, chain rule $H(X_W, Y_Z) = H(X_W) + H(Y_Z \mid X_W)$ | `DerivedEntropies.lean` (`condStructuredEntropy_le`, `structuredMutualInfo_comm`, `prodPartition`, `jointStructure`, `jointStructuredEntropy_eq_add`) |
| Sec. 3.2 (Relative entropy) | Structured KL divergence $D_{\mathbb{S}}(Y_Z \Vert Y'_Z)$, structured cross-entropy, structured Gibbs inequality | `RelativeEntropy.lean` (`pmfStructuredKLDiv`, `pmfStructuredKLDivReal_eq_doubleSum`, `pmfStructuredCrossEntropyReal_eq_add_klDivReal`, `pmfStructuredEntropy_le_pmfStructuredCrossEntropyReal`) |
| Sec. 3.3 (Eq. 11 and unnumbered structured loss display) | Conditional KL/cross-entropy duality, empirical log-loss identity, structured conditional cross-entropy, structured empirical cross-entropy loss | `ConditionalLoss.lean` (`empMarginal`, `empCond`, `empCrossEntropyReal_eq_logLoss`), `StructuredLoss.lean` (`condStructuredCrossEntropyReal`, `condStructuredKLDivReal_eq_condStructuredCrossEntropyReal_sub`, `empStructuredCrossEntropyReal_eq`, `empStructuredCrossEntropyReal_eq_of_support_subset`) |
| Sec. 4.1 | Minimal root-to-leaf cutset partitions on finite rooted trees | `HierarchicalCutsets.lean` (`IsMinimalLeafCutset`, `isMinimalLeafCutset_iff_isAntichain`, `cutsetPartition`, `exists_cutsetPartition_strict_between`) |
| Sec. 4.1 & App. A.4 (Tables 6–8) | Explicit 100-class CIFAR-100 hierarchy, strict chain $\mathcal{S}_0 < \mathcal{S}_1 < \mathcal{S}_2 < \mathcal{S}_3$, uniform 4-level random partition, 133-node rooted tree | `Cifar100Taxonomy.lean` (`Cifar100Class`, `classToSuperclass`, `superclassToCategory`, `categoryToSupercategory`), `Cifar100Partitions.lean` (`cifar100S0`–`cifar100S3`, `cifar100RandomPartition`), `Cifar100Tree.lean` (`cifar100Tree`, `parts_cutsetPartition_cifar100LevelCutset`) |
| Sec. 4.2 | 12-month circular structure $\mathbb{S}_B$, connected blocks in `cycleGraph 12`, parameterized random partition $p_0$ | `CircularStructure.lean` (`monthStructure`, `isConnectedSet_of_mem_monthStructure`, `monthRandomPartition`, `pmfStructuredEntropy_uniform_monthRandomPartition`) |
| Sec. 4.3 | Connected-component partitions, spanning-tree $(m-1)$-edge deletion into $m$ connected blocks, variable random partition | `GraphicalStructure.lean` (`connectedComponentPartition`, `card_parts_deleteEdges_spanningTree`, `exists_deleteEdges_spanningTree_partition`, `varRandomPartition`, `cycle12VarPartition`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2206_07122'
lake exe axioms --module 'Papers.arxiv_2206_07122'
```
