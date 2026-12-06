# Compress-Forward Schemes for General Networks (`arXiv:2209.10017v1`)

Lean 4 formalization of Jonathan Ponniah, *Compress-Forward Schemes for General Networks* (`arXiv:2209.10017v1`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified in the compiled LaTeX source of Jonathan Ponniah, *Compress-Forward Schemes for General Networks* (`arXiv:2209.10017v1`), together with the corresponding repairs and compiling genuine-carrier counterexamples formalized under standard Lean axioms in `Papers/arxiv_2209_10017/`.

### 1. Empty-Set Edge Case in Rate-Region Constraints

- **Source location**: `layerings.tex:85, 91` (the layering rate-region inequalities), `mainresult.tex:5, 8` (Eq. (11)), and `induction.tex:139-143` (the $S \setminus U$ inequality in Lemma 4 Case 2).
- **Note**: Both the layering rate-region constraints and Eq. (11) quantify the strict inequality $\hat{R}_S < \dots$ over all $S \subseteq \mathcal{S}(d)$. At $S = \emptyset$, both the rate sum $\hat{R}_\emptyset$ and the entropy upper bound vanish, making strict inequality $0 < 0$ impossible. Similarly, in Lemma 4 Case 2 ($S \cap U \neq \emptyset$), `induction.tex:139` writes strict inequality for $S \setminus U$ without assuming $S \setminus U \neq \emptyset$, whereas when $S \subseteq U$ both sides vanish and only $\le$ holds.
- **Formalization & repair**: `layerRateRegion`, `compositeRateRegion`, `orderedPartitionRateRegion`, and `IsValidSubset` quantify strict inequality `<` over nonempty relay subsets $S \subseteq \mathcal{S}(d)$ (`S.Nonempty`). At $S = \emptyset$, `rateSum_empty` (`RelayCompressForward.lean`) and `layerRateBound_empty` (`ShiftInduction.lean`) verify that both sides evaluate to $0$, giving a counterexample to $0 < 0$. In `ShiftInduction.lean` (`isValidSubset_shift_union`), the $S \setminus U$ branch proves the non-strict bound `rateSum Rhat (S \ U) ≤ layerRateBound P L' (S \ U)` uniformly by splitting on `(S \ U).Nonempty`.

### 2. Lemma 4 Equality vs. Inclusion, Claim 4.7 Inequality Direction, and Sign at `induction.tex:294`

- **Source location**: `induction.tex:1-4, 6, 259-264, 294, 322-327` (Lemma 4 and its update equation).
- **Discrepancies**:
  1. **Strict inclusion in Lemma 4 (`induction.tex:1-4, 322-327`)**: Lemma 4 states $Z' = (\mathcal{S}(d) \setminus U) \cup Z$, where $Z$ and $Z'$ are maximal valid subsets before and after shifting $U$. Shifting $U$ can also resolve violations involving subsets intersecting $U$, so in general only the inclusion $(\mathcal{S}(d) \setminus U) \cup Z \subseteq Z'$ holds.
  2. **Reversed inequality in Claim 4.7 (`induction.tex:259-264`)**: Claim 4.7 prints
     $$h[A_{l-1}(S \cap U) \mid \tilde{A}'_l(S \setminus U) \setminus A_{l-1}(S \cap U)] \ge h[A_{l-1}(S \cap U) \mid \tilde{A}_{l-1}(S \cap U)].$$
     Since line 283 establishes $\tilde{A}'_l(S \setminus U) \setminus A_{l-1}(S \cap U) \supseteq \tilde{A}_{l-1}(S \cap U)$ and additional conditioning cannot increase discrete conditional entropy, the inequality must be $\le$. After negating and adding to $\sum_{i \in S \cap U} H(X_i \hat{Y}_i)$, this $\le$ bound yields the $\ge$ direction needed in the subsequent Lemma 4 Case 2 step.
  3. **Sign discrepancy at `induction.tex:294`**: Line 294 prints `+` instead of `-` before $\sum_{l=0}^{|\mathbf{L}'_d|-1} h[A_{l-1}(S \cap U) \mid \tilde{A}_{l-1}(S \cap U)]$.
  4. **Minor notation/cross-reference notes**: `induction.tex:6` writes $V$ for $Z$; `induction.tex:95, 122` refer to `Claim 6.1` rather than Claim 4.1; `induction.tex:216` refers to `Claim 4.4` instead of Claim 4.5; and `induction.tex:141, 148, 159, 292` write $R$ instead of $\hat{R}$.
- **Genuine-carrier counterexamples (`Papers/arxiv_2209_10017/ErrataInduction.lean`)**:
  - `Papers.arxiv_2209_10017.counterexample_lemma4_strict_inclusion`: on the $4$-node chain `(fourJointPMF, fourRhat)` with $\mathbf{L}_0 = (\{1, 2\})$, $U = \{1\}$ is the unique maximal violating set and every valid set $Z$ satisfies $(\mathcal{S}(4) \setminus U) \cup Z = \{2\}$, whereas $\mathcal{S}(4) = \{1, 2\}$ is valid for $\mathrm{shift}(\mathbf{L}_0, \{1\})$.
  - `Papers.arxiv_2209_10017.counterexample_claim4_7_reversed_ge`: on the $4$-node binary XOR network `(xorJointPMF, xorLayering)` with $Y_3 = (X_1 + X_2) \bmod 2$, $\mathbf{L} = (\{1\}, \{2\})$, $S = U = \{1\}$, and $l = 1$, the LHS evaluates to $0$ bits and the RHS evaluates to $1$ bit ($0 < 1$), giving a counterexample to printed $\ge$.
  - `Papers.arxiv_2209_10017.counterexample_induction27_sign`: on `(xorJointPMF, xorLayering)` with $S = U = \{1\}$ and $\hat{\mathbf{R}} = (3/2, 1/4)$, the preceding step (`induction.tex:289-292`) holds ($1 < 3/2$), the printed `+` form at `induction.tex:294` fails ($\neg(2 < 3/2)$), and the repaired `-` form holds ($0 < 3/2$).
- **Formalization**: `ShiftInduction.lean` proves Claim 4.7 with $\le$ (`layerCondEntropy_shift_inter_le`), Lemma 4 as subset validity (`isValidSubset_shift_union`), and inductive monotonicity (`isValidSubset_validSeq`).

### 3. Corollary 1 Covering Inequality and Cut-Set Hypothesis (Eq. (13), Eq. (14), Eq. (15))

- **Source location**: `mainresult.tex:37, 44, 46-51` (Eq. (13), Eq. (14), Eq. (15)).
- **Discrepancies**:
  1. **Reversed covering inequality in Eq. (14) (`mainresult.tex:44`)**: Line 44 prints $\sum_{i \in S} I(\hat{Y}_i; Y_i \mid X_i) > \hat{R}_S$ instead of $< \hat{R}_S$ (compare `layerings.tex:16`, $\hat{R}_i > I(\hat{Y}_i; Y_i \mid X_i)$), and combines `>` with `<` in Eq. (11) to claim Eq. (15). That implication fails whenever $\hat{R}_S < \sum_{i \in S} I(\hat{Y}_i; Y_i \mid X_i) < \text{bound}$.
  2. **Position of $Y_d$ in Eq. (13) (`mainresult.tex:37`)**: The Corollary 1 statement writes the RHS as $I(X_S; \hat{Y}_{\mathcal{S}(d)\setminus S} \mid X_{\mathcal{S}(d)\setminus S} Y_d)$ instead of the derived inequality (`mainresult.tex:83`, Eq. (23), matching `introduction.tex:60`):
     $$I(\hat{Y}_S; Y_S \mid X_{\mathcal{S}(d)} \hat{Y}_{\mathcal{S}(d)\setminus S} Y_d) < I(X_S; \hat{Y}_{\mathcal{S}(d)\setminus S} Y_d \mid X_{\mathcal{S}(d)\setminus S}).$$
     At $S = \mathcal{S}(d)$, $\mathcal{S}(d) \setminus S = \emptyset$, so the RHS of printed Eq. (13) is identically $0$ for every $d \ge 3$ and every factored distribution, rendering strict $<$ unsatisfiable.
- **Genuine-carrier counterexamples (`Papers/arxiv_2209_10017/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2209_10017.counterexample_typpiecomp_boundary_not_cor1`: exhibits a $3$-node network and positive rate vector $\hat{R} = (1/2)$ satisfying both Eq. (14) and Eq. (11) while violating Eq. (15).
  - `Papers.arxiv_2209_10017.not_achievability_printed_at_relayNodes`: proves for all $d \ge 3$ and all factored distributions `cfJointPMF hd pX1 pX pYhat W` that Eq. (13) fails at $S = \mathcal{S}(d)$.
  - `Papers.arxiv_2209_10017.witness_fourNode_achievability_discrepancy`: exhibits the $4$-node relay chain where the derived condition Eq. (23) holds strictly for all nonempty $S \subseteq \mathcal{S}(4)$ and rate $R = 1/2$ is achievable, whereas printed Eq. (13) fails at $S = \mathcal{S}(4)$.
- **Formalization**: `CutSetEquivalence.lean` (`compositeRateBound_sub_sum_relayCondMI`, `exists_mem_compositeRateRegion_iff_cutSet`) and `MainResults.lean` (`isAchievableRelayMaxRate_of_cutSet`, `isAchievableRelayAvgRate_of_cutSet`, and supremum versions) formalize Corollary 1 using the derived cut-set condition Eq. (23) and covering inequality $I(\hat{Y}_i; Y_i \mid X_i) < \hat{R}_i$.

### 4. Lemma 5 Shared-Boundary Separator, Signs, and Truncated Summation Limits

- **Source location**: `lemma7.tex:13, 28-30, 58, 114, 125, 136-167, 175` (Claim 5.6 and the Lemma 5 entropy-splitting steps).
- **Discrepancies**:
  1. **Shared boundary layer `l(n)` (`lemma7.tex:28-30, 114`)**: Claim 5.6 states $U^* \subseteq \bigcup_{q=l(n)}^{|\mathbf{L}_{d,n}|-1} L_{q,n}$ and $\mathcal{S}(d) \setminus U^* \subseteq \bigcup_{q=0}^{l(n)} L_{q,n}$ with the same boundary layer index $l(n)$, and `lemma7.tex:114` substitutes $\bigcup_{k=0}^{l(n)} L_{k,n} = \mathcal{S}(d) \setminus U^*$. Whenever $L_{l(n), n}$ intersects $U^*$, that equality fails.
  2. **Sign and upper summation limit (`lemma7.tex:125, 136-167, 175`)**: The entropy-splitting equations at `lemma7.tex:125`, `136-167`, and `175` print `+` instead of `-` before the subtracted conditional entropy sums and truncate the layer index sum at $|\mathbf{L}_{d,n}| - 1$ rather than $|\mathbf{L}_{d,n}|$ (cf. `layerings.tex:91`, where $q = |\mathbf{L}_{d,n}|$ carries the compression term $\hat{Y}_{A_{|\mathbf{L}_{d,n}|-1}(S)}$).
  3. **Minor arithmetic/index notes**: `lemma7.tex:58` prints $(\mathrm{layer}_n(i)+1) + (\mathrm{layer}_n(j)+1)$ instead of $-$; `lemma7.tex:13` writes $n \ge \max_s n_s$ instead of $n \ge \max_s n_s + 1$.
- **Genuine-carrier counterexamples (`Papers/arxiv_2209_10017/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2209_10017.counterexample_FDU_overlap`: exhibits a $5$-node layering `fiveOverlapLayering = ({2}, {1}, {3})` with $U^* = \{1, 3\}$ and $l = 1$ satisfying both inclusions of Claim 5.6 (`lemma7.tex:28-30`) whose shared boundary layer $L_1 = \{1\}$ intersects $U^*$, giving a counterexample to both $\bigcup_{k=0}^1 L_k = \mathcal{S}(5) \setminus U^*$ and `lemma7.tex:114` at $q = 2$.
  - `Papers.arxiv_2209_10017.counterexample_lemma7_truncated_sum`: exhibits on `fourJointPMF` with $\mathbf{L}_1 = \mathrm{shift}(\mathrm{singleLayering}\ 4, \{1\})$ ($|\mathbf{L}_1| = 2$), $U^* = \{1\}$, and $l = 0$ that the truncated tail sum up to $|\mathbf{L}_1| - 1$ equals $0$ whereas the full tail sum up to $|\mathbf{L}_1|$ equals $1 = H(X_{U^*}\hat{Y}_{U^*} \mid X_{\mathcal{S}(4)\setminus U^*}\hat{Y}_{\mathcal{S}(4)\setminus U^*} Y_3)$.
- **Formalization**: `Convergence.lean` (`exists_separator_layer`) uses $e_n(i, j) \to \infty$ to produce an **empty separator layer** $L_{l(n),n} = \emptyset$ ($1 \le l(n)$, $l(n) + 1 < |\mathbf{L}_{d,n}|$) strictly separating $\mathcal{S}(d) \setminus U^*$ (layers $\le l(n) - 1$) from $U^*$ (layers $\ge l(n) + 1$), and `exists_shiftLayeringSeq_mem_layerRateRegion` uses the true `-` signs and full summation range $0 \le q \le |\mathbf{L}_{d,n}|$.

## Source & Attribution

- **Title**: *Compress-Forward Schemes for General Networks*
- **Author(s)**: Jonathan Ponniah
- **Copyright**: Copyright © 2022 Jonathan Ponniah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10017 (`arXiv:2209.10017v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms and completeness (standard Lean axioms only)**: The entire formalization — all definitions (`Layering`, `shiftLayering`, `layerCondEntropy`, `layerRateRegion`, `compositeRateRegion`, `violatingSeq`, `validSeq`), Claims 4.1, 4.3–4.7, 5.1, 5.3, and 5.6, Lemmas 1–5, **Theorem 1** (`Papers.arxiv_2209_10017.exists_layering_mem_layerRateRegion`), empty-layer compactification (`Compactification.lean`), the algebraic cut-set rate-region equivalence (`CutSetEquivalence.lean`), **Corollary 1** (`Papers.arxiv_2209_10017.isAchievableRelayAvgRate_of_cutSet`, `isAchievableRelayMaxRate_of_cutSet`, `isAchievableRelayAvgRate_of_lt_sSup_cutSet`, `isAchievableRelayMaxRate_of_lt_sSup_cutSet` in `MainResults.lean`), the $3$-node and $4$-node joint non-vacuity witnesses (`Witnesses.lean`, `WitnessFourNode.lean`), and all genuine-carrier formalization-notes counterexamples (`ErrataInduction.lean`, `ErrataCounterexamples.lean`) — is proved with zero `sorry`s under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or megatheorems. Formalization scope covers all mathematical definitions, claims, lemmas, and theorems in Sections III–VI of the compiled paper (`compressforward.tex`, `introduction.tex`, `layerings.tex`, `mainresult.tex`, `disjoint.tex`, `remain.tex`, `join.tex`, `induction.tex`, `lemma7.tex`); narrative motivation and literature review (Sections I, II, and VII / Conclusion) and the expository polytope diagram (Fig. 1) are not separate formal claims.
- **Corollary 1 and supporting `PaperLib` coding theorem**: **Corollary 1** (`MainResults.lean`, as well as the achievability clauses of `witness_threeNode_joint`, `witness_fourNode_twoLayer_joint`, and `witness_fourNode_achievability_discrepancy`) combines Theorem 1 (`exists_layering_mem_layerRateRegion`), empty-layer compactification (`Compactification.lean`), and `CutSetEquivalence.lean` with the Yassaee–Aref ordered-partition compress-forward achievability theorem `InformationTheory.yassaee_aref_ordered_partition_cf_achievable` (M. H. Yassaee and M. R. Aref, *Generalized compress-and-forward strategy for relay networks*, Proc. IEEE ISIT 2008, pp. 2683–2687, Theorem 1) and its codebook-expurgation maximum-error upgrade `InformationTheory.yassaee_aref_ordered_partition_cf_achievable_max`, both proved unconditionally under standard Lean axioms in `PaperLib/InformationTheory/ChannelCoding/LayeredCompressForward.lean` (via `PaperLib/InformationTheory/ChannelCapacity/Relay/CompressForwardDecoding.lean`).
- **Source discrepancies**: Compiled `arXiv:2209.10017v1` contains statement and proof discrepancies (including the conditioning position of $Y_d$ in Eq. (13), the covering sign in Eq. (14), $S = \emptyset$ vacuity, strict inclusion in Lemma 4, inequality direction in Claim 4.7, sign at `induction.tex:294`, and shared boundary layer / truncated sum limits in Lemma 5). Each discrepancy, its repair, and its compiling genuine-carrier counterexample are documented in `## Formalization Notes`.

## Module Map

### `Papers/arxiv_2209_10017/` (`namespace Papers.arxiv_2209_10017`)

- `Papers/arxiv_2209_10017/Defs.lean`: `Layering` (`(L1)`–`(L5)`), `singleLayering`, active/prefix/conditioning subsets, `shiftLayering`, Lemmas 1–3 (`activeSet_sdiff_eq_shift_of_disjoint`, `activeSet_shift_sdiff`, `activeSet_pred_inter_eq_shift`), `layerCondEntropy`, `layerRateRegion`, `compositeRateRegion`, `maxViolatingSet`, `shiftLayeringSeq`, `violatingSeq`, `validSeq`, and `liminfFinset`.
- `Papers/arxiv_2209_10017/EntropyIdentities.lean`: Congruence and boundary vanishing for `layerCondEntropy`, Claim 4.1 (`layerCondEntropy_claim1`), conditioning monotonicity (`layerCondEntropy_mono_cond`), nested-prefix telescoping (`sum_layerCondEntropy_telescope`), and full-set agreement at $S = \mathcal{S}(d)$ (`layerRateBound_full_eq_compositeRateBound`).
- `Papers/arxiv_2209_10017/Compactification.lean`: Empty-layer removal (`Layering.toOrderedRelayPartition`) and bound monotonicity (`layerRateBound_le_orderedPartitionRateBound`, `layerRateRegion_subset_orderedPartitionRateRegion`).
- `Papers/arxiv_2209_10017/ShiftInduction.lean`: Claims 4.3–4.6, amended Claim 4.7 (`layerCondEntropy_shift_inter_le`), Lemma 4 (`isValidSubset_shift_union`), and inductive validity (`isValidSubset_validSeq`).
- `Papers/arxiv_2209_10017/Convergence.lean`: Claims 5.1 and 5.3, Claim 5.6 repaired with an empty separator layer (`exists_separator_layer`), Lemma 5 (`exists_shiftLayeringSeq_mem_layerRateRegion`), and **Theorem 1** (`exists_layering_mem_layerRateRegion`).
- `Papers/arxiv_2209_10017/CutSetEquivalence.lean`: Factored input independence and Markov conditional independence under `cfJointPMF`, `compositeRateBound_sub_sum_relayCondMI`, and exact equivalence with the strict cut-set condition (`exists_mem_compositeRateRegion_of_cutSet`, `exists_mem_compositeRateRegion_iff_cutSet`).
- `Papers/arxiv_2209_10017/MainResults.lean`: **Corollary 1** under average and maximum block error (`isAchievableRelayAvgRate_of_cutSet`, `isAchievableRelayMaxRate_of_cutSet`, and `sSup` forms `isAchievableRelayAvgRate_of_lt_sSup_cutSet`, `isAchievableRelayMaxRate_of_lt_sSup_cutSet`).
- `Papers/arxiv_2209_10017/Witnesses.lean`: Support-based entropy invariance helpers and $3$-node positive-rate joint witness (`witness_threeNode_joint`).
- `Papers/arxiv_2209_10017/WitnessFourNode.lean`: $4$-node chain witness ($0 \to 1 \to 2 \to 3$) demonstrating strict separation from single-layer coding (`2 ≤ L.numLayers`, `witness_fourNode_twoLayer_joint`).
- `Papers/arxiv_2209_10017/ErrataInduction.lean`: Compiling standard-Lean-axiom counterexamples for Lemma 4 strict inclusion, Claim 4.7 inequality direction, and the `induction.tex:294` sign.
- `Papers/arxiv_2209_10017/ErrataCounterexamples.lean`: Compiling standard-Lean-axiom counterexamples for Eq. (14) + Eq. (11) $\not\Rightarrow$ Eq. (15), impossibility of Eq. (13) at $S = \mathcal{S}(d)$, shared-boundary overlap in Claim 5.6, and Lemma 5 truncated summation bounds.

### Supporting `PaperLib/` Modules (`namespace InformationTheory`)

- `PaperLib/InformationTheory/Entropy/DiscreteBits.lean`: Base-$2$ conditional entropy (`condEntropyRVBits`) and conditional mutual information (`condMutualInfoRVBits`) over `PMF`s, chain rules, conditioning monotonicity, coarsening, `Subsingleton`/`Equiv` invariance, and product-factorization characterizations.
- `PaperLib/InformationTheory/ChannelCoding/RelayNetwork.lean`: Discrete memoryless $d$-node relay networks (`sourceNode`, `destNode`, `relayNodes`), block codes, `IsAchievableRelayAvgRate`, `IsAchievableRelayMaxRate`, expurgation, and converse bounds.
- `PaperLib/InformationTheory/ChannelCoding/RelayCompressForward.lean`: Factored compress-forward distribution (`cfJointPMF`), coordinate projection random variables (`xSubRV`, `ySubRV`, `yhatSubRV`, `xySubRV`, `yDestRV`), `relayCondMI`, `nodeJointEntropyBits`, and `OrderedRelayPartition`.
- `PaperLib/InformationTheory/ChannelCoding/LayeredCompressForward.lean`: Unconditional ordered-partition compress-forward achievability theorem `yassaee_aref_ordered_partition_cf_achievable` (Yassaee & Aref, ISIT 2008 Theorem 1, proved via `PaperLib/InformationTheory/ChannelCapacity/Relay/CompressForwardDecoding.lean`), maximum-error expurgation upgrade `yassaee_aref_ordered_partition_cf_achievable_max`, Cover–El Gamal single-relay specialization, and base-case and sharpness theorems (all proved under standard Lean axioms).
