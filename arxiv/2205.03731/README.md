# Rate-Constrained Shaping Codes for Finite-State Channels With Cost (`arXiv:2205.03731v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yi Liu, Yonglong Li, Pengfei Huang, and Paul H. Siegel, *"Rate-Constrained
Shaping Codes for Finite-State Channels With Cost"* (`arXiv:2205.03731v1`, 2022), constructed in
`namespace Papers.arxiv_2205_03731` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) across 12 modules and the top-level export umbrella
[Papers/arxiv_2205_03731.lean](Papers/arxiv_2205_03731/).

## Formalization Notes

Mathematical discrepancies identified in Yi Liu, Yonglong Li, Pengfei Huang, and Paul H. Siegel,
*"Rate-Constrained Shaping Codes for Finite-State Channels With Cost"* (`arXiv:2205.03731v1`),
together with formal counterexamples and sharp amended theorems proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2205_03731`.

---

### 1. Background Equation (5): Missing Edge-Cost Factor (`paper.tex:396`)

- **Compiled claim (`paper.tex:396`, `arXiv:2205.03731v1`)**: The displayed formula for the
  maxentropic average cost is written as
  $$W(S) = \frac{1}{\lambda(S)} \sum_{i,j} P_{v_i} 2^{-S w(e_{ij})} \frac{\rho_j}{\rho_i},$$
  omitting the edge-cost factor $w(e_{ij})$ inside the sum.
- **Note**: By the right Perron eigenvector equation $D(S) \rho = \lambda(S) \rho$ and
  $\sum_i P_{v_i} = 1$, the displayed expression evaluates identically to $1$ for every positive
  Perron root $r$ and positive vector $\rho$.
- **Formal counterexample (`Papers/arxiv_2205_03731/Channel.lean`)**:
  - `Papers.arxiv_2205_03731.literalEq5RHS_eq_one` proves `literalEq5RHS ch S r P ρ = 1` for
    any right eigenvector `ρ` (`∀ i, ρ i ≠ 0`) and normalized `P` (`∑ i, P i = 1`).
  - `Papers.arxiv_2205_03731.flashMemoryChannel_eq5_discrepancy` exhibits `flashMemoryChannel`
    at `S = 0` (`r = 2`, `P ≡ 1/4`, `ρ ≡ 1`), where `literalEq5RHS flashMemoryChannel 0 2 P ρ = 1`
    whereas `repairedEq5RHS flashMemoryChannel 0 2 P ρ = 3`.
- **Repair (`Papers/arxiv_2205_03731/PerronChannel.lean`)**: Inserting the missing factor
  `ch.cost i j` defines `repairedEq5RHS`, and `Papers.arxiv_2205_03731.maxentropicAvgCost_eq_repairedEq5RHS`
  proves `maxentropicAvgCost ch S = repairedEq5RHS ch S (perronRootS ch S) (maxentropicDist ch S)
  (rightPerronVec ch S)` for every finite nonempty channel and real `S`.

---

### 2. Theorem 5 (`state::thm::type1_shaping`): Missing Rate Feasibility Interval (`paper.tex:724-747`)

- **Compiled claim (`paper.tex:724-747`, `arXiv:2205.03731v1`)**: Theorem 5 states that on any
  cost-diverse graph, the average cost of any type-I shaping code with expansion factor $f$ is lower
  bounded by $W(S)$ where $S$ satisfies $H(S) = H(\mathbf{X}) / f$, without stating feasibility
  bounds on $H(\mathbf{X}) / f$.
- **Note**: On a cost-diverse graph, $S \mapsto H(S)$ decreases strictly from
  $H(0) = \log_2 \lambda(0)$ to $H_\infty := \inf_{S \ge 0} H(S)$. When the zero-cost subgraph
  supports positive topological entropy, $H_\infty > 0$, so a valid `FSCode` can realize a rate
  $H(\mathbf{X}) / f \le H_\infty$ that no $S \ge 0$ achieves, while any negative $S < 0$ breaks
  the Gibbs lower bound $W(S) \le A(\phi)$.
- **Formal counterexample (`Papers/arxiv_2205_03731/ShapingBounds.lean`)**:
  `Papers.arxiv_2205_03731.type1_shaping_literal_counterexample` constructs `div2Channel` on
  `Fin 2` (complete digraph with `cost 1 1 = 1` and all other costs `0`, proved cost-diverse in
  `div2Channel_isCostDiverse`) and the binary zero-cost `FSCode` `div2ZeroCostCode` under
  `uniformSource Bool` ($H_2(\mathbf{X}) = 1$, $f = 2$, rate $H_2(\mathbf{X}) / f = 1 / 2$). It
  proves that no `S ≥ 0` satisfies `maxentropicEntropyRate div2Channel S = 1 / 2` (since
  $1/2 < \log_2((1+\sqrt{5})/2) \le H(S)$ for all `S ≥ 0`), and every `S < 0` gives
  `asymptoticAvgCost div2ZeroCostCode (uniformSource Bool) _ = 0 < maxentropicAvgCost div2Channel S`.
- **Repair (`Papers/arxiv_2205_03731/ShapingBounds.lean`)**:
  `Papers.arxiv_2205_03731.existsUnique_type1_exp_of_isCostDiverse` establishes unique existence
  of `S ≥ 0` solving `H(S) = R` for `maxentropicEntropyRateInf ch < R ≤ maxentropicEntropyRate ch 0`
  (with `0 < S` for `R < H(0)`), and `Papers.arxiv_2205_03731.type1_shaping_bound` and
  `type1_shaping_bound_at_zero` prove `A_min(f) = W(S) ≤ A(φ)` on the valid feasibility interval.

---

### 3. Theorem 8 (`state::thm::equivalence_type1`): Modified Cost Evaluated at Fixed `S⋆` (`paper.tex:845-861`)

- **Compiled claim (`paper.tex:845-861`, `arXiv:2205.03731v1`)**: Theorem 8 uses the fixed
  type-II modified edge cost
  $$w'(e_{ij}) = -\log_2 \frac{\hat{P}_{e_{ij}}^\star}{\hat{P}_{v_i}^\star} = S^\star w(e_{ij}) + \log_2 \rho_i - \log_2 \rho_j$$
  from Lemma 7 (`S^\star` satisfying $\lambda(S^\star) = 1$), claiming that for any $\gamma, \eta > 0$,
  there exists $\delta > 0$ such that $T_{w'}(\phi) - H(\mathbf{X}) < \delta$ implies both
  $A(\phi) - W(S) < \gamma$ and $|f' - f| < \eta$ for a given type-I expansion factor $f$.
- **Note**: For a type-I target `(S, f)` with `S ≠ S⋆` (`f ≠ f⋆`), minimizing total cost
  under the fixed `S⋆`-weighted modified cost `w'(e_{ij})` drives code parameters toward `(S⋆, f⋆)`
  rather than `(S, f)`, so `|f' - f| < η` can fail for arbitrarily small `δ > 0`.
- **Formal counterexample (`Papers/arxiv_2205_03731/Equivalence.lean`)**:
  `Papers.arxiv_2205_03731.equivalence_type1_literal_counterexample` uses `flashMemoryChannel`
  (`NoCostZeroCycle`, `IsCostDiverse`, `1 < λ(0)`) with `uniformSource Bool`, taking `S = 10`
  (`f = 1 / H(10) > 10` via `maxentropicEntropyRate_ten_flashMemoryChannel_lt`). For every `δ > 0`,
  the complete generalized Varn code at `S⋆` satisfies `T_{w'⋆}(φ) - 1 < δ` while
  `expansionFactor φ < 8 < 10 < f`, contradicting `|expansionFactor φ - f| < 1`.
- **Repair (`Papers/arxiv_2205_03731/Equivalence.lean`)**:
  `Papers.arxiv_2205_03731.equivalence_type1` and `equivalence_type1_pos` replace the fixed
  `S⋆`-kernel with the `S`-dependent modified cost channel
  `modifiedCostChannel ch (maxentropicKernel ch S)` (where
  `w'_S(e_{ij}) = S w(e_{ij}) + log₂ λ(S) + log₂ ρ_i(S) - log₂ ρ_j(S)`), proving both
  `|asymptoticAvgCost φ src hVG - W(S)| < γ` and `|expansionFactor φ src hVG - f| < η` whenever
  `codeTotalCost w'_S φ src hVG - H₂(X) < δ`.

## Source & Attribution

- **Title**: *Rate-Constrained Shaping Codes for Finite-State Channels With Cost*
- **Author(s)**: Yi Liu, Yonglong Li, Pengfei Huang, Paul H. Siegel
- **Copyright**: Copyright © 2022 Yi Liu, Yonglong Li, Pengfei Huang, Paul H. Siegel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03731 (`arXiv:2205.03731v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Standard axioms**: All 12 modules and the umbrella module
  `Papers.arxiv_2205_03731` depend only on the standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), verified via `lake exe axioms --module`.
- **Source theorem numbering**: `paper.tex` uses a single shared `[thm]` counter across `theorem`
  and `lemma` environments, giving the compiled sequence **Lemma 1** (`state::lemma::graph_equivalence`),
  **Lemma 2** (`state::lemma:asymptotic_occurrence`), **Lemma 3** (`state::lemma::entropyrate`),
  **Lemma 4** (`state::lemma::entropy_rate_bound`), **Theorem 5** (`state::thm::type1_shaping`),
  **Theorem 6** (`state::thm::type2_shaping`), **Lemma 7** (`state::lemma::equivalence_type2`),
  **Theorem 8** (`state::thm::equivalence_type1`), **Theorem 9** (`state::thm::equivalence_type1to2`),
  **Lemma 10** (`state::lemma::generalized_varn`), **Theorem 11** (`state::thm::separation_type2`),
  and **Theorem 12** (`state::thm::separation_type1`), alongside **Remarks 1–3** and **Examples 1–2**.
- **Case-1 repairs (`## Formalization Notes`)**: Three compiled discrepancies in `arXiv:2205.03731v1` have
  formal standard-axiom counterexamples and sharp amended theorems:
  1. **Background Equation (5)** (`paper.tex:396`): missing edge-cost factor $w(e_{ij})$ inside
     the sum (`literalEq5RHS_eq_one`, `flashMemoryChannel_eq5_discrepancy`, and
     `maxentropicAvgCost_eq_repairedEq5RHS`).
  2. **Theorem 5** (`state::thm::type1_shaping`, `paper.tex:724-747`): omitted feasibility interval
     $H_\infty < H_2(\mathbf{X})/f \le H(0)$ on cost-diverse graphs
     (`type1_shaping_literal_counterexample` on `div2Channel` and sharp `type1_shaping_bound`).
  3. **Theorem 8** (`state::thm::equivalence_type1`, `paper.tex:845-861`): evaluation of $w'$ at
     fixed $S^\star$ instead of the type-I exponent $S$ (`equivalence_type1_literal_counterexample`
     on `flashMemoryChannel` and sharp `equivalence_type1` / `equivalence_type1_pos`).
  See [Formalization Notes](#formalization-notes)
  for full details.
- **Empirical figures & tables**: Example 2 (`paper.tex:930-976`, Tables II–III, Fig. 3) presents
  numerical simulation values (Table III `C(000) ≈ 0.3805` vs `C(100) ≈ 0.3855` floating-point
  entries and empirical curve vs codebook size); all structural properties and asymptotic convergence
  to `1 / S⋆` on `flashMemoryChannel` are proved formally in `GeneralizedVarnExamples.lean`.

## Module Map

| Module | Paper Section | Key Declarations & Results |
|:--- |:--- |:--- |
| [Channel.lean](Papers/arxiv_2205_03731/Channel.lean) | §II (`paper.tex:309-396`) | `CostlyChannel`, `walkCost`, `IsCostUniform`, `IsCostDiverse`, `NoCostZeroCycle`, `flashMemoryChannel` (Example 1, Table I, Fig. 1), `costEnumMatrix`, `flashMemoryChannel_eq5_discrepancy` |
| [PerronChannel.lean](Papers/arxiv_2205_03731/PerronChannel.lean) | §II.A–B (`paper.tex:378-406`) | `perronRootS`, `maxentropicKernel`, `maxentropicDist`, `maxentropicEdgeDist`, `maxentropicAvgCost`, `maxentropicEntropyRate`, `IsStationaryEdgeFlow`, `edgeFlowEntropyRate_add_condKL_maxentropicKernel`, `maxentropicAvgCost_eq_repairedEq5RHS` |
| [PerronLimits.lean](Papers/arxiv_2205_03731/PerronLimits.lean) | §II.A–B (`paper.tex:358-431`) | `strictAnti_perronRootS_of_noCostZeroCycle`, `tendsto_perronRootS_atTop_zero_of_noCostZeroCycle`, `continuous_maxentropicAvgCost`, `strictAntiOn_maxentropicEntropyRate_of_isCostDiverse`, `type2ExpStar`, `probabilisticCapacityType1_maxentropicAvgCost` (Eq. (6)), `probabilisticCapacityType2_eq_type2ExpStar` (Eq. (9)), `flashMemoryChannel_type2_witness` |
| [Codes.lean](Papers/arxiv_2205_03731/Codes.lean) | §III.A (`paper.tex:437-560`) | `IIDSource`, `wordPMF`, `uniformSource`, `FSCode`, `one_lt_perronRoot_of_fscode`, `IsClosedIrredStateSet`, `codewordGraph_isIrreducible`, `codewordStationaryDist_eq`, `encodeCodewordSeq_hasLaw_markovChainLaw` (**Lemma 1**, Eqs. (14)–(15)), `expectedCodewordLength`, `expectedEdgeCount`, `expansionFactor`, `tendsto_cesaro_expectedCodewordLength`, `tendsto_cesaro_expectedEdgeCount`, `expectedEdgeCount_flowConservation` |
| [WordValuedSource.lean](Papers/arxiv_2205_03731/WordValuedSource.lean) | §III.B (`paper.tex:564-619`) | `asymptoticEdgeProb`, `isStationaryEdgeFlow_asymptoticEdgeProb`, `asymptoticStateProb`, `asymptoticAvgCost`, `totalCost`, `totalCost_eq_expectedWalkCost_div`, `tendsto_asymptoticEdgeProb`, `tendsto_asymptoticAvgCost` (**Lemma 2**) |
| [WordValuedEntropy.lean](Papers/arxiv_2205_03731/WordValuedEntropy.lean) | §III.B (`paper.tex:580, 621-631`) | `edgePrefixPMF`, `edgePrefixPMF_toMeasure_eq_map`, `toReal_edgePrefixPMF_wordValuedEdgePrefixVec`, `tendsto_codewordEntropyRate` (**Lemma 3**) |
| [WordValuedKL.lean](Papers/arxiv_2205_03731/WordValuedKL.lean) | §III.C (`paper.tex:654-698`) | `hatEdgeKernel`, `hatEdgePrefixPMF`, `prefixKLDiv`, `tendsto_asymptoticNormalizedKL` (**Lemma 4**), `tendsto_asymptoticNormalizedKL_eq_zero` (**Remark 1**), `shaping_feasibility_entropy_bound` |
| [ShapingBounds.lean](Papers/arxiv_2205_03731/ShapingBounds.lean) | §IV (`paper.tex:701-804`) | `type1MinAvgCostOpt`, `div2Channel`, `type1_shaping_literal_counterexample`, `type1_shaping_bound`, `type1_shaping_costUniform` (**Theorem 5**), `type1_shaping_optimal_markov_approx` (**Remark 2**), `type2MinTotalCostOpt_eq`, `type2_shaping_bound`, `type2MinTotalCost_antitone_of_hasCostZeroCycle` (**Theorem 6**) |
| [GeneralizedVarn.lean](Papers/arxiv_2205_03731/GeneralizedVarn.lean) | §V.B (`paper.tex:881-898`) | `modifiedCost`, `modifiedCostChannel`, `IsUnitKraftChannel`, `modifiedChannel_noCostZeroCycle`, `VarnTree`, `exists_varnTree_ge`, `varnPrune`, `generalizedVarnCode` |
| [GeneralizedVarnExamples.lean](Papers/arxiv_2205_03731/GeneralizedVarnExamples.lean) | §V.B (`paper.tex:901-976`) | `codeTotalCost`, `generalizedVarnCode_modifiedTotalCost_le`, `tendsto_generalizedVarnCode_modifiedTotalCost` (**Lemma 10**), `completeExtendFSCode`, `isClosedIrredStateSet_completeExtendFSCode`, `tendsto_completeExtendFSCode_modifiedTotalCost` (**Remark 3**), `flashMemoryChannel_generalizedVarn_witness`, `flashMemoryChannel_completeExtend_bool_witness` (**Example 2**) |
| [Equivalence.lean](Papers/arxiv_2205_03731/Equivalence.lean) | §V.A (`paper.tex:813-878`) | `equivalence_type2` (**Lemma 7**), `exists_delta_condKL_lt`, `equivalence_type1_literal_counterexample`, `equivalence_type1`, `equivalence_type1_pos` (**Theorem 8**), `equivalence_type1to2` (**Theorem 9**), `flashMemoryChannel_equivalence_witness` |
| [Separation.lean](Papers/arxiv_2205_03731/Separation.lean) | §V.C (`paper.tex:978-992`) | `padToChunks`, `isPrefixFreeCode_padToChunks`, `runWalkList`, `exists_closedIrredStateSet_of_transitions`, `concatFSCode`, `concatFSCode_codeTotalCost_le`, `separation_type2` (**Theorem 11**), `separation_type1`, `separation_type1_diverse` (**Theorem 12**), `modifiedChannel_type2_params`, `separation_type1_via_type2` (`paper.tex:992`), `flashMemoryChannel_separation_witness` |
