# The Erdős–Falconer Distance Problem in the Tree Setting

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thang Pham, Steven Senger, and Dung The Tran, *"The Erdős–Falconer distance problem in the tree setting"*, `arXiv:2203.10423v3`.

## Formalization Notes

The notes below record discrepancies identified in the compiled LaTeX source of Thang Pham, Steven Senger, and Dung The Tran, *"The Erdős–Falconer distance problem in the tree setting"* (`arXiv:2203.10423v3`, `main.tex`), together with the corresponding repairs formalized in `Papers/arxiv-2203.10423/`.

### 1. Missing Positive-Characteristic Cutoff and Cardinality Floor in Lemma 2.5

- **Location**: `main.tex`, Lemma 2.5 (`\label{arbi}`, lines 232–255).
- **Note**:
  1. Lemma 2.5 omits the positive-characteristic cardinality restriction ($\mathrm{char}(\mathbb{F}) > 0 \Rightarrow |E| \le \mathrm{char}(\mathbb{F})^{4/3}$) required by Theorem 2.4 (`\label{tree-lm1}`, line 227) and explicitly restored in Theorem 4.1 (`\label{techArbi}`, line 320) and Theorem 1.3 (`\label{tree1}`, line 127). Moreover, its proof applies Theorem 2.4 to $A = E \cup F$, whose cardinality can be $2|E| > \mathrm{char}(\mathbb{F})^{4/3}$ even when $|E| \le \mathrm{char}(\mathbb{F})^{4/3}$. For any prime $p \equiv 3 \pmod 4$, $-1$ is not a square in $\mathbb{F}_p$, so $\mathbb{F}_p^2$ contains no isotropic lines and $E = F = \mathbb{F}_p^2$ satisfies $M = 0 < |E|/4$ vacuously; yet $|\Delta^*_x(E)| \le p - 1 < p = |E|^{1/2}$, which falls below $c |E|^{2/3}$ for every $c > 0$ once $p$ is sufficiently large.
  2. When $-1$ is not a square in $\mathbb{F}$ (for instance $\mathbb{F} = \mathbb{R}$) and $|E| = |F| = 1$ with $E = F = \{(0, 0)\}$, there are no isotropic lines, so $M = 0 < 1/4 = |E|/4$ holds while $\Delta^*_x(E) = \emptyset$. The proof's inequality $|E| - 2M + 1 \ge |E|/2$ on line 238 relies on the fact that when $-1$ is not a square, zero-distance points contribute $1$ (not $2M$), failing at $|E| = 1$ since $|E| - 1 = 0 < |E|/2$.
- **Counterexample and formalization**:
  - Counterexample over $(\mathbb{Z}/p\mathbb{Z})^2$ ($p \equiv 3 \pmod 4$): `Papers.«arxiv-2203.10423».counterexample_lemma_2_5_missing_char_cutoff` in `Papers/arxiv-2203.10423/ErrataWitnesses.lean`.
  - Counterexample at $|E| = |F| = 1$ over $\mathbb{R}^2$: `Papers.«arxiv-2203.10423».counterexample_lemma_2_5_card_one` in `Papers/arxiv-2203.10423/ErrataWitnesses.lean`.
  - Amended Lemma 2.5 (`lemma_2_5_arbitrary_field` and balanced amplification `lemma_2_5_amplified`) in `Papers/arxiv-2203.10423/PinnedLemmas.lean`: includes $\mathrm{char}(F) \neq 0 \Rightarrow |E| \le (\mathrm{char}(F))^{4/3}$ and $2 \le |E|$ (resp. $4 \le |E|$), uses a balanced 4-way partition cover in `isoscelesTriples_two_set_le_murphyConst` so Theorem 2.4 is only invoked on sets of cardinality $\le |E|$, and handles the non-isotropic vs. isotropic zero-distance bounds uniformly via `card_zero_dist_le_max_of_isotropic_bound`.

### 2. Missing Lower Cardinality Hypothesis in Theorem 4.1

- **Location**: `main.tex`, Theorem 4.1 (`\label{techArbi}`, lines 320–322).
- **Note**: Unlike Theorem 1.3 (`\label{tree1}`, line 127), which assumes $|E| \gg 1$, Theorem 4.1 omits a lower bound on $|E| = |F|$ (even though the inductive proof assumes $s = \lfloor |F| / |F_2'| \rfloor \ge 2$ on line 373 and non-empty subsets of size $\lfloor |E|/2 \rfloor$). Taking $k = 1$, $T = K_2$, $\mathbb{F} = \mathbb{R}$, and $E = F = \{(0, 0)\}$ satisfies $|E| = |F| = 1$, $\mathrm{char}(\mathbb{R}) = 0$, and the isotropic-line bound $M = \frac{1}{4} \lfloor 1/8 \rfloor = 0$ vacuously, while $\mathbb{R}^2$ contains zero injective realizations of $K_2$ with vertices in $E$ (so `pinnedTreeEdgeLengthVectors T 0 x E = ∅`).
- **Counterexample and formalization**:
  - Counterexample: `Papers.«arxiv-2203.10423».counterexample_theorem_4_1_card_one` in `Papers/arxiv-2203.10423/ErrataWitnesses.lean`.
  - Amended statement (`theorem_4_1_arbitrary_field`) in `Papers/arxiv-2203.10423/ArbitraryFieldTrees.lean`: imposes the explicit threshold $2^{3k + 3} \le |E|$, yielding Theorem 1.3 (`theorem_1_3_pinned_trees_arbitrary`) verbatim with $N_0 = 2^{3k + 3}$. (The Section 4 proof's subset-size bound $|F_2'| \ge (16K)^{-(k-1)} |F_2|^{(2/3)^{k-1}}$ is also strengthened in `exists_subset_disjoint_arbitrary` via `lemma_2_5_amplified` to a linear fraction $|F'| \ge |F|/2^k$, ensuring that the exponent $2k/3$ holds in the inductive product step.)

## Source & Attribution

- **Title**: *The Erdos-Falconer distance problem in the tree setting*
- **Author(s)**: Thang Pham, Steven Senger, Dung The Tran
- **Copyright**: Copyright © 2022 Thang Pham, Steven Senger, Dung The Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10423 (`arXiv:2203.10423v3`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Two compiled omissions in the arbitrary-field Section 2 and Section 4 statements are repaired with explicit hypotheses (and proved sharp via compiling counterexamples in `ErrataWitnesses.lean`); see `## Formalization Notes`. Theorem 1.3 (`\label{tree1}`) and Theorem 1.2 (`\label{tree0}`) hold as stated (the paper's proof of Theorem 1.3 is amended via the `1 / 2`-fraction amplification `lemma_2_5_amplified`, and the medium-to-large prime-field gap is closed directly via `lemma_2_2_medium_size_strong` using `murphy_isoscelesTriples_prime_le_cube_div`).

In Section 2, Theorem 2.1 (`\label{2.1}`) quotes Murphy–Petridis–Pham–Rudnev–Stevens (2022, Theorem 4) over $5 p^{5/4} \le |E| \le p^{4/3}$ with an unverified Remark asserting explicit constants `(1, 5, 5)`. Rather than formalizing that unverified specialization, `theorem_2_1_murphy_prime` (and the downstream prime-field bounds `lemma_2_2_medium_size`, `lemma_2_2_medium_size_strong`, `theorem_3_1_medium_size`, and `theorem_1_2_pinned_trees_prime`) formalizes the published MPPRS (2022) Theorem 4 asymptotic `∃ C > 0` ($\ll$) bound uniformly across all $E \subseteq (\mathbb{Z}/p\mathbb{Z})^2$.

## Module Map (`namespace Papers.«arxiv-2203.10423»`)

- `Papers/arxiv-2203.10423.lean`: Top-level export module.
- [`Papers/arxiv-2203.10423/Defs.lean`](Papers/arxiv_2203_10423/Defs.lean): Pinned nonzero distance sets $\Delta^*_x(E)$, isotropic lines (`IsIsotropicLine`) and zero-distance fiber bounds, pinned tree edge-length vectors (`pinnedTreeEdgeLengthVectors`), and leaf-removal and root-splitting gluing inequalities.
- [`Papers/arxiv-2203.10423/PinnedLemmas.lean`](Papers/arxiv_2203_10423/PinnedLemmas.lean): Theorem 2.1 (`theorem_2_1_murphy_prime`, asymptotic `∃ C > 0` MPPRS Theorem 4 bound), Lemma 2.2 (`lemma_2_2_medium_size` and unbounded-upper-size `lemma_2_2_medium_size_strong`), Theorem 2.4 (`murphyConst`, `theorem_2_4_murphy_arbitrary`, `isoscelesTriples_two_set_le_murphyConst`), and Lemma 2.5 (`lemma_2_5_arbitrary_field`, `lemma_2_5_amplified`).
- [`Papers/arxiv-2203.10423/MediumFieldTrees.lean`](Papers/arxiv_2203_10423/MediumFieldTrees.lean): Theorem 3.1 (`primePinnedDistConst`, `theorem_3_1_medium_size`) and Theorem 1.2 (`exists_pinned_trees_prime`, `theorem_1_2_pinned_trees_prime`).
- [`Papers/arxiv-2203.10423/LargeFieldTrees.lean`](Papers/arxiv_2203_10423/LargeFieldTrees.lean): Lemma 2.3 (`lemma_2_3_large_size_finite_field`, `lemma_2_3_large_size`), Theorem 3.3 (`theorem_3_3_large_size_finite_field`), and Theorem 3.2 (`theorem_3_2_large_size_prime`), proved under standard Lean axioms.
- [`Papers/arxiv-2203.10423/ArbitraryFieldTrees.lean`](Papers/arxiv_2203_10423/ArbitraryFieldTrees.lean): Theorem 1.1 (`theorem_1_1_ou_taylor`), `isotropicThreshold`, Theorem 4.1 (`theorem_4_1_arbitrary_field`), and Theorem 1.3 (`theorem_1_3_pinned_trees_arbitrary`).
- [`Papers/arxiv-2203.10423/ErrataWitnesses.lean`](Papers/arxiv_2203_10423/ErrataWitnesses.lean): Compiling counterexamples to the unamended statements of Lemma 2.5 and Theorem 4.1, and joint-satisfiability non-vacuity witnesses for the main theorems.

### Shared `PaperLib/` Dependencies

- `PaperLib/Combinatorics/PlanarDistance/Circle.lean`: `PlanarDistance.planarDot`, `planarNormSq`, `planarCircle`, `planarCircleAt`, `planarDistCount`.
- `PaperLib/Combinatorics/PlanarDistance/BisectorEnergy.lean`: `PlanarDistance.perpendicularBisector`, `bisectorEnergy`, `weightedPointLineIncidences_le_vinh`, `bisectorEnergy_le`, `isoscelesTriples`, `isoscelesTriples_le_of_bisectorEnergy` (standard Lean axioms).
- `PaperLib/Combinatorics/FiniteFieldIncidence/IsoscelesPillar.lean`: `FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples` (`megatheorem`) and `exists_const_card_nonzeroIsoscelesTriples_zmod_le`.
- `PaperLib/Combinatorics/PlanarDistance/IsoscelesEnergy.lean`: `PlanarDistance.isoscelesTriples_le_card_nonzeroIsoscelesTriples_add_two_mul_sq` (bridge (under standard Lean axioms)), `@[megatheorem_corollary]` bounds `murphy_isoscelesTriples_prime_le` and `murphy_isoscelesTriples_prime_le_cube_div`, `murphy_isoscelesTriples_arbitrary_field` (`megatheorem`), and under standard Lean axioms base/sharpness results.
- `PaperLib/Combinatorics/FiniteFieldIncidence/Basic.lean`: `FiniteFieldIncidence.AffineLine`, `sum_lineDiscrepancy_sq_le`.
- `PaperLib/MeasureTheory/EuclideanConfiguration/OuTaylorTree.lean`: `EuclideanGeometry.pinnedTreeEdgeLengthSet`, `ou_taylor_pinned_tree_positive_measure` (`megatheorem`), and under standard Lean axioms base/measure results.
