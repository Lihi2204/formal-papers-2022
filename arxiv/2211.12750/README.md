# Weighted Exchange Distance of Basis Pairs (`arXiv:2211.12750v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz, *Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2211_12750`.

## Source & Attribution

- **Title**: *Weighted exchange distance of basis pairs*
- **Author(s)**: Kristóf Bérczi, Bence Mátravölgyi, Tamás Schwarcz
- **Copyright**: Copyright © 2022 Kristóf Bérczi, Bence Mátravölgyi, Tamás Schwarcz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12750 (`arXiv:2211.12750v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, theorems, lemmas, conjectures, remarks, and counterexamples in Sections 1–6 of `weighted.tex` (`arXiv:2211.12750v1`). Conjecture 1 (`WeightedHamidouneConjecture`) and the conjectures of White, Gabow, and Hamidoune are formalized as explicit `Prop` predicates and proved for every matroid class established in the paper (and reconciled in [`ConjectureBridges.lean`](Papers/arxiv_2211_12750/ConjectureBridges.lean) with `PaperLib.Combinatorics.Matroid.SymmetricExchangeConjecture`). Informal algorithmic-complexity remarks in Section 6 regarding polynomial-time independence-oracle algorithms are prose discussions rather than formal complexity-theoretic claims.
- **Formalization Notes**: Two localized discrepancies identified in the source text are documented with machine-checked counterexamples and sharp repairs in [Formalization Notes](#formalization-notes); all main theorems remain valid as stated.

## Module Inventory

| Module | Contents |
| :--- | :--- |
| [`../arxiv-2211.12750.lean`](Papers/arxiv_2211_12750/) | Umbrella module re-exporting all 18 submodules below |
| [`Defs.lean`](Papers/arxiv_2211_12750/Defs.lean) | `IsBasisPair`, `IsColoring`, `AreCompatible`, `symmExchange`, `IsFeasibleExchange`, `IsExchangeSeq`, `elemUseCount`, `setWeight`, `seqWeight`, `exchangeDist`, `AreEquivalent`, `weightedExchangeDist`, `IsStrictlyMonotoneSeq`, Conjecture 1 (`WeightedHamidouneConjecture`), and conjecture implications |
| [`StronglyBaseOrderable.lean`](Papers/arxiv_2211_12750/StronglyBaseOrderable.lean) | Section 3.1 (Theorem 1) for finite-rank strongly base-orderable matroids, uniform/partition corollaries, and `U_{2,4}` witness |
| [`SplitMatroids.lean`](Papers/arxiv_2211_12750/SplitMatroids.lean) | Elementary split matroids, split matroids, finite paving matroid embedding, uniform direct-sum lifting, and `Obstruction4` |
| [`SplitDetour.lean`](Papers/arxiv_2211_12750/SplitDetour.lean) | Section 3.2 alternating `(2m + 1)`-step detour (`Obstruction4.exists_detour_isExchangeSeq`) and inequality ($\star$) (`Obstruction4.two_le_ncard_inter_sdiff`) |
| [`SplitExchange.lean`](Papers/arxiv_2211_12750/SplitExchange.lean) | Section 3.2 backward propagation, Theorem 2 for elementary split, split, and finite paving matroids, and `Fin 6` sharpness witness |
| [`WheelStructure.lean`](Papers/arxiv_2211_12750/WheelStructure.lean) | `graphicMatroid`, `wheelMatroid`, `WheelOrientation`, `wheelColoring`, `wheelBoundaryIndices`, `wheelIntervalCount`, and coloring classification |
| [`WheelExchange.lean`](Papers/arxiv_2211_12750/WheelExchange.lean) | Spoke–rim exchange maps, Lemma 3 (`exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation`), 3-coloring corollary, Remark 4 / Fig. 2 gap, and Section 6 / Fig. 5 `K₄` two-weight counterexample |
| [`WheelBoundary.lean`](Papers/arxiv_2211_12750/WheelBoundary.lean) | Characterization of feasible exchanges for `≥ 4` intervals, isomorphism weight transport, reflection duality, and cyclic interval decomposition |
| [`WheelTwoIntervals.lean`](Papers/arxiv_2211_12750/WheelTwoIntervals.lean) | Section 4, Lemma 5 two-interval opposite-orientation bounds on `wheelMatroid` |
| [`WheelFourIntervals.lean`](Papers/arxiv_2211_12750/WheelFourIntervals.lean) | Section 4, Lemma 5 four-interval opposite-orientation bound (`exists_isExchangeSeq_wheelMatroid_of_intervalCount_le_four`) |
| [`WheelSixIntervals.lean`](Papers/arxiv_2211_12750/WheelSixIntervals.lean) | Section 4, Lemma 6 simultaneous two-weight opposite-orientation bound (`exists_isExchangeSeq_wheelMatroid_two_weights_of_six_le`) |
| [`WheelMain.lean`](Papers/arxiv_2211_12750/WheelMain.lean) | Identification with `SimpleGraph.graphicMatroid`, Theorem 7 for `wheelMatroid` and arbitrary `SimpleGraph.IsWheel`, and `K₄` sharpness witness |
| [`Spikes.lean`](Papers/arxiv_2211_12750/Spikes.lean) | `SpikeFrame`, `spikeCircuitFamily`, sharp circuit-axiom equivalence + `Fin 7` counterexample, `spikeMatroid`, `IsSpikeWith`, `IsSpike`, and deletion colorings |
| [`SpikeTip.lean`](Papers/arxiv_2211_12750/SpikeTip.lean) | Section 5, Lemma 8 (`IsSpikeWith.exists_isExchangeSeq_missing_tip`) and basis classification missing the tip |
| [`SpikeNonTipBases.lean`](Papers/arxiv_2211_12750/SpikeNonTipBases.lean) | Five-type basis characterization missing a non-tip element + `Fin 7` counterexample, four-type basis-pair iff, and Lemma 9 Case 2 |
| [`SpikeBinary.lean`](Papers/arxiv_2211_12750/SpikeBinary.lean) | Remark 11 (`binarySpikeMatroid`, `2 ^ (r - 2)` non-monotone colorings) and Section 6 isomorphism of `K₄`, `wheelMatroid 3`, and tip-deleted rank-`3` binary spike |
| [`SpikeExchange.lean`](Papers/arxiv_2211_12750/SpikeExchange.lean) | Lemma 9 Case 1 and full statement, Theorem 10 (`IsSpike.exists_isExchangeSeq`), conjecture corollaries, and `Fin 7` binary spike witness |
| [`ConjectureBridges.lean`](Papers/arxiv_2211_12750/ConjectureBridges.lean) | Equivalences between `IsExchangeSeq`/paper conjecture predicates and `PaperLib.Combinatorics.Matroid.SymmetricExchangeConjecture` |

## Source-to-Lean Result Map

| Paper Item (`weighted.tex`) | Primary Lean Declaration(s) in `Papers.arxiv_2211_12750` |
| :--- | :--- |
| Conjecture 1 & implications | `WeightedHamidouneConjecture`, `WeightedHamidouneConjecture.hamidouneConjecture`, `HamidouneConjecture.whiteConjecture`, `HamidouneConjecture.gabowConjecture` |
| Strict monotonicity optimality (§1) | `isStrictlyMonotoneSeq_iff_elemUseCount`, `IsStrictlyMonotoneSeq.cast_length_eq_exchangeDist`, `IsStrictlyMonotoneSeq.weightedExchangeDist_eq` |
| Spike circuit axioms (§2) | `exists_matroid_isCircuit_spikeCircuitFamily_iff`, `spikeCircuitFamily_not_isCircuit_fin7` (Erratum 1) |
| Wheel feasible exchanges (§2) | `isColoring_wheelMatroid_iff`, `isFeasibleExchange_wheelColoring_iff_of_four_le` |
| Theorem 1 | `IsStronglyBaseOrderable.exists_isExchangeSeq_weight_le`, `IsStronglyBaseOrderable.weightedHamidouneConjecture`, `exists_isExchangeSeq_unifOn_fin4_witness` |
| Theorem 2 | `IsElementarySplitMatroid.exists_isExchangeSeq_length_weight_le`, `IsSplitMatroid.exists_isExchangeSeq_length_weight_le`, `Matroid.IsPaving.exists_isExchangeSeq_length_weight_le`, `exists_isExchangeSeq_split_fin6_witness` |
| Lemma 3 & 3-coloring property | `exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation`, `exists_isStrictlyMonotoneSeq_of_three_colorings` |
| Remark 4 & Figure 2 | `wheelGap_rank_sub_inter_and_exchangeDist_ge` |
| Lemma 5 | `exists_isExchangeSeq_wheelMatroid_of_intervalCount_le_four` |
| Lemma 6 | `exists_isExchangeSeq_wheelMatroid_two_weights_of_six_le` |
| Theorem 7 | `exists_isExchangeSeq_wheelMatroid`, `exists_isExchangeSeq_of_isWheel`, `weightedHamidouneConjecture_graphicMatroid_of_isWheel` |
| Lemma 8 | `IsSpikeWith.isBase_sdiff_tip_iff`, `IsSpikeWith.exists_isExchangeSeq_missing_tip` |
| Lemma 9 | `IsSpikeWith.isBase_sdiff_legX_iff`, `spike_isBase_sdiff_legX_not_fourTypes_fin7` (Erratum 2), `IsSpikeWith.isBasisPair_sdiff_legX_iff`, `IsSpikeWith.exists_isExchangeSeq_missing_legX`, `IsSpikeWith.exists_isExchangeSeq_missing_nonTip` |
| Theorem 10 | `IsSpikeWith.exists_isExchangeSeq`, `IsSpike.exists_isExchangeSeq`, `IsSpike.weightedHamidouneConjecture` |
| Remark 11 (binary spikes) | `ncard_isBinarySpikeEvenColoring`, `not_exists_isStrictlyMonotoneSeq_binarySpikeEvenColoring`, `binarySpike_fin7_exchange_not_strictlyMonotone` |
| Section 6 & Figure 5 | `k4_two_weight_counterexample`, `k4_wheelGraph_sharpness_witness`, `wheelMatroidThreeIsoK4`, `k4IsoDeleteTipBinarySpike`, `wheelMatroidThreeIsoDeleteTipBinarySpike` |

## Formalization Notes

This document records source-paper discrepancies identified during the Lean 4 formalization of
Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz, *Weighted exchange distance of basis pairs*
(`arXiv:2211.12750v1`), together with machine-checked counterexamples and sharp repairs proved under
standard Lean axioms.

### 1. Missing Pairwise Intersection Condition in Spike Circuit Axioms

- **Location**: `weighted.tex`, Section 2, line 173 (`arXiv:2211.12750v1`).
- **Source statement**: Defines a spike ground set $S = \{t, x_1, y_1, \dots, x_r, y_r\}$ ($r \ge 3$) with circuit families $\mathcal{C}_1$, $\mathcal{C}_2$, an arbitrary subset $\mathcal{C}_3 \subseteq \{Z \subseteq S \mid |Z| = r,\ |Z \cap \{x_i, y_i\}| = 1\ \text{for } 1 \le i \le r\}$, and $\mathcal{C}_4$, asserting that $\mathcal{C} = \mathcal{C}_1 \cup \mathcal{C}_2 \cup \mathcal{C}_3 \cup \mathcal{C}_4$ always satisfies the matroid circuit axioms.
- **Discrepancy**: If $\mathcal{C}_3$ contains two distinct transversal leg sets $Z_1 \ne Z_2$ with $|Z_1 \cap Z_2| = r - 1$ (differing in only a single leg), circuit elimination applied to any shared element $e \in Z_1 \cap Z_2$ fails to yield a member of $\mathcal{C}$ contained in $(Z_1 \cup Z_2) \setminus \{e\}$.
- **Counterexample**: For $r = 3$ on `Fin 7`, taking $Z_1 = \{x_0, x_1, x_2\}$ and $Z_2 = \{x_0, x_1, y_2\}$ gives $\mathcal{C}_3 = \{Z_1, Z_2\}$ with no member of $\mathcal{C}_1 \cup \mathcal{C}_2 \cup \mathcal{C}_3 \cup \mathcal{C}_4$ contained in $(Z_1 \cup Z_2) \setminus \{x_0\}$. Proved in `Papers.arxiv_2211_12750.spikeCircuitFamily_not_isCircuit_fin7` ([`Spikes.lean`](Papers/arxiv_2211_12750/Spikes.lean)).
- **Sharp repair**: $\mathcal{C}_1 \cup \mathcal{C}_2 \cup \mathcal{C}_3 \cup \mathcal{C}_4$ is the circuit family of a matroid on $S$ if and only if every distinct $Z_1, Z_2 \in \mathcal{C}_3$ satisfy $|Z_1 \cap Z_2| \le r - 2$. Proved in `Papers.arxiv_2211_12750.exists_matroid_isCircuit_spikeCircuitFamily_iff` ([`Spikes.lean`](Papers/arxiv_2211_12750/Spikes.lean)). Because `IsSpikeWith` requires `M` to be a matroid with circuit family `spikeCircuitFamily F C₃`, this intersection condition holds automatically for every spike `M` (as used later in Section 5, line 664).

### 2. Omitted Fifth Single-Basis Type Missing a Non-Tip Element

- **Location**: `weighted.tex`, Section 5, proof of Lemma 9, lines 632–638 (`arXiv:2211.12750v1`).
- **Source statement**: For a size-$r$ subset $Z \subseteq S \setminus \{x_1\}$, asserts that $Z$ is a basis of the spike $M$ if and only if $Z$ satisfies one of four conditions `(1)`–`(4)`:
  1. $t \in Z$, $y_1 \in Z$, one leg $\ell \ge 2$ missed, all other $i \ge 2$ split $1$;
  2. $t \in Z$, $y_1 \notin Z$, all $i \ge 2$ split $1$;
  3. $t \notin Z$, $y_1 \in Z$, all $i \ge 2$ split $1$, and $Z \notin \mathcal{C}_3$;
  4. $t \notin Z$, $y_1 \notin Z$, one leg $\ell \ge 2$ contained in $Z$, all other $i \ge 2$ split $1$.
- **Discrepancy**: For a single basis $Z \subseteq S \setminus \{x_1\}$, a fifth valid basis configuration is omitted:
  5. $t \notin Z$, $y_1 \in Z$, $\{x_k, y_k\} \subseteq Z$ and $\{x_\ell, y_\ell\} \cap Z = \emptyset$ for distinct indices $k, \ell \in \{2, \dots, r\}$, and $|Z \cap \{x_i, y_i\}| = 1$ for all $i \in \{2, \dots, r\} \setminus \{k, \ell\}$.
- **Counterexample**: For $r = 3$ on `Fin 7` (with 0-based legs `0, 1, 2` and missing `x_0`), $Z = \{y_0, x_1, y_1\}$ is a size-3 basis of the spike with $Z \subseteq S \setminus \{x_0\}$ that fails all four conditions `(1)`–`(4)` and satisfies type `(5)`. Proved in `Papers.arxiv_2211_12750.spike_isBase_sdiff_legX_not_fourTypes_fin7` ([`SpikeNonTipBases.lean`](Papers/arxiv_2211_12750/SpikeNonTipBases.lean)).
- **Sharp repair**:
  - Single-basis equivalence with all five mutually exclusive types: `Papers.arxiv_2211_12750.IsSpikeWith.isBase_sdiff_legX_iff` ([`SpikeNonTipBases.lean`](Papers/arxiv_2211_12750/SpikeNonTipBases.lean)).
  - Complementary-pair equivalence: when both $Z$ and $(S \setminus \{x_{i_0}\}) \setminus Z$ are bases, type `(5)` cannot occur (its complement has $t \in Z'$, $y_{i_0} \notin Z'$, and two elements in leg $\ell$, hence fails independence), so `(1)`–`(4)` hold for every disjoint basis pair missing $x_{i_0}$. Proved in `Papers.arxiv_2211_12750.IsSpikeWith.isBase_sdiff_legX_fourTypes_of_compl` and `Papers.arxiv_2211_12750.IsSpikeWith.isBasisPair_sdiff_legX_iff` ([`SpikeNonTipBases.lean`](Papers/arxiv_2211_12750/SpikeNonTipBases.lean)). All downstream results in Lemma 9 and Theorem 10 remain sound as stated.
