# Cardinal Functions, Bornologies and Strong Whitney Convergence (`arXiv:2202.02023v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tarun Kumar Chauhan and Varun Jindal**, *"Cardinal Functions, Bornologies and Strong Whitney convergence"*, `arXiv:2202.02023v1` (`math.GN`, 2022).

## Formalization Notes

Source paper: Tarun Kumar Chauhan and Varun Jindal, *"Cardinal Functions, Bornologies and Strong Whitney convergence"*, `arXiv:2202.02023v1` (`Cardinal_Functions_bornologies_SWC.tex`).

All numbered definitions, lemmas, propositions, theorems, corollaries, and examples in the compiled paper (Sections 1–5) hold as stated for metric spaces `(X, d)` and are formalized without modification under standard Lean axioms. One informal remark concerning extensions from metric spaces to arbitrary Tychonoff spaces requires a normality hypothesis for the Section 4.1 tightness and network-weight results:

### 1. Remark 4.18 (`Cardinal_Functions_bornologies_SWC.tex`, line 593)

- **Compiled statement**: Remark 4.18 states that *"all results proved in this paper related to the space $(C(X), \tau_{\mathcal{B}}^{w})$ are true for a Tychonoff space $X$ (instead of metric space $(X,d)$) with essentially the same proofs. In particular, Corollary 3.14, Corollary 4.14, and Corollary 4.17 are true for a Tychonoff space $X$."*
- **Scope that holds for all Tychonoff spaces**: Every specifically highlighted corollary (Corollary 3.14, Corollary 4.14, and Corollary 4.17), together with the Section 3 character formula (`\chi(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot w_X(\mathcal{B})`, `cardChar_tauBw_of_t35Space`), the Section 4.2 narrowness and weight-chain results (`dominationNumber_le_cardIndexNarrowness_tauBw_mul_of_topologicalSpace`, `cardWeight_tauBw_eq_chain_of_t35Space`), and the Section 5 character, density, weight, and narrowness comparisons (`cardChar_tauBw_eq_mul_tauB_of_t35Space`, `cardDensity_tauB_eq_tauBw_of_topologicalSpace`, `cardWeight_tauBw_eq_tauB_of_t35Space`, `cardIndexNarrowness_tauBw_eq_tauB_of_topologicalSpace`), indeed holds for every Tychonoff space `[T35Space X]` (separating points from closed sets suffices).
- **Discrepancy on non-normal Tychonoff spaces**: In Section 4.1, both the tightness lower bound and equality — Proposition 4.4(ii) (lines 439 and 446: `L(X, \mathcal{B}) \le t(C(X), \tau_{\mathcal{B}}^w)`) and Theorem 4.6(ii) (line 474: `t(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot L(X, \mathcal{B})`) — and the network-weight lower bound and equality — Proposition 4.8(i) (lines 488 and 492: `nw(X, \mathcal{B}) \le nw(C(X), \tau_{\mathcal{B}}^w)`, citing Holá and Novotný `[Cfbafs]`, Theorem 3.6) and Theorem 4.10(ii) (line 523: `nw(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot d(C(X), \tau_{\mathcal{B}}^w) \cdot nw(X, \mathcal{B})`) — invoke Urysohn separation of arbitrary disjoint closed sets `\overline{B}` and `X \setminus U` by continuous real-valued functions, which requires `[NormalSpace X]` rather than complete regularity alone.
- **Counterexample on a Tychonoff space (`Papers/arxiv_2202_02023/TightnessNetwork.lean`)**: Let `X = TopologicalSpace.NiemytzkyPlane` (the Niemytzky / Moore tangent-disc half-plane, which satisfies `T35Space`, `Nontrivial`, and `SeparableSpace`, and is not normal) equipped with the top bornology `\mathcal{B} = \top` (`\mathcal{P}_0(X)`, which has a closed base and satisfies `\tau_{\top}^w = \tau^w`):
  - Because `NiemytzkyPlane` is separable, `#C(NiemytzkyPlane, ℝ) \le \mathfrak{c}`, so the singleton network yields `nw(C(NiemytzkyPlane, ℝ), \tau_{\top}^w) \le \mathfrak{c}` (`cardNetworkWeight_tauBw_niemytzkyPlane_le_continuum`).
  - Meanwhile, the boundary axis `niemytzkyAxis` is closed, discrete, and of cardinality `\mathfrak{c}`. Every nonempty subset `S` of the axis is closed in `NiemytzkyPlane` and has open neighborhood `NiemytzkyPlane \setminus (\text{axis} \setminus S)`, forcing any `\top`-network `\Lambda` to separate all subsets of the axis and hence satisfy `2^{\mathfrak{c}} \le nw(NiemytzkyPlane, \top)` (`two_pow_continuum_le_bornologyNetworkWeight_niemytzkyPlane`).
  - By Cantor's theorem (`\mathfrak{c} < 2^{\mathfrak{c}}`), both Proposition 4.8(i) (`nw(X, \mathcal{B}) \le nw(C(X), \tau_{\mathcal{B}}^w)`) and Theorem 4.10(ii) (`nw(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot d(C(X), \tau_{\mathcal{B}}^w) \cdot nw(X, \mathcal{B})`) fail on `(NiemytzkyPlane, \top)` (`not_bornologyNetworkWeight_le_cardNetworkWeight_tauBw_niemytzkyPlane`, `cardNetworkWeight_tauBw_ne_mul_niemytzkyPlane`).
- **Amended generality**: Adding `[NormalSpace X]` restores Urysohn separation of disjoint closed sets, and all Section 4.1 tightness and network-weight results for `(C(X), \tau_{\mathcal{B}}^w)` are proved in that generality (`bornologyLindelof_le_cardTightness_tauBw_of_normalSpace`, `cardTightness_tauBw_of_normalSpace`, `bornologyNetworkWeight_le_cardNetworkWeight_tauBw_of_normalSpace`, `cardNetworkWeight_tauBw_of_normalSpace`).

## Source & Attribution

- **Title**: *Cardinal Functions, Bornologies and Strong Whitney convergence*
- **Author(s)**: Tarun Kumar Chauhan, Varun Jindal
- **Copyright**: Copyright © 2022 Tarun Kumar Chauhan, Varun Jindal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02023 (`arXiv:2202.02023v1`, `arXiv:2202.02023`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, proposition, theorem, corollary, remark, and concrete example in Sections 1–5 of `arXiv:2202.02023v1` is formalized inside `namespace Papers.arxiv_2202_02023` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses.

- **Shared Foundations**: Bornologies (`Bornology X`), bornology bases and closed bornologies (`Bornology.IsBase`, `Bornology.IsClosedBornology`), compact and relatively compact bornologies (`Bornology.inCompact`, `Bornology.relativelyCompact`), shields and bornologies shielded from closed sets (`Bornology.IsShield`, `Bornology.IsShieldedFromClosed`, `PaperLib.Topology.Bornology.Shield`), standard topological cardinal invariants (`PaperLib.Topology.Cardinal.Tightness`, `PaperLib.Topology.Metrizable.CardinalInvariants`), and the index of narrowness of topological groups (`TopologicalAddGroup.indexOfNarrowness`, `PaperLib.Topology.Algebra.Group.Narrowness`).
- **Tychonoff & Normal Generalizations**: As noted in `## Formalization Notes`, Remark 4.18 holds on all `[T35Space X]` for Sections 3 and 4.2 (including Corollaries 3.14, 4.14, and 4.17) and for Section 5's character, density, weight, and narrowness comparisons, whereas the Section 4.1 tightness (Proposition 4.4(ii), Theorem 4.6(ii)) and network-weight (Proposition 4.8(i), Theorem 4.10(ii)) proofs for `\tau_{\mathcal{B}}^w` invoke Urysohn separation of disjoint closed sets (`[NormalSpace X]`), with `(TopologicalSpace.NiemytzkyPlane, \top)` refuting Proposition 4.8(i) and Theorem 4.10(ii).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2202_02023.lean` | Root export module re-exporting all formalization leaves |
| `Papers/arxiv_2202_02023/Topologies.lean` | `PosContinuousMap X` ($C^+(X)$), entourages/balls, uniformities and topological group structures for `\tau_{\mathcal{B}}`, `\tau_{\mathcal{B}}^w`, `\tau_{\mathcal{B}}^s`, `\tau_{\mathcal{B}}^{sw}`, and `\tau^w` on `C(X, ℝ)`, topology comparisons, compact-enlargement boundedness, closed-discrete sequence extraction, and `$C$-embedded` positive continuous extension |
| `Papers/arxiv_2202_02023/Invariants.lean` | `\aleph_0`-floored cardinal functions (`\chi`, `t`, `d`, `w`, `L`, `c`, `nw`, `ib`), topological-group cardinal inequalities, and bornology cardinal invariants (`w_X(\mathcal{B})`, `dn_{\mathcal{B}}(X)`, `dn_{\mathcal{B}}^s(X)`, `dn(X)`, `L(X, \mathcal{B})`, `L^s(X, \mathcal{B})`, `nw(X, \mathcal{B})`) |
| `Papers/arxiv_2202_02023/Character.lean` | Section 3: compact-base equivalence for `dn_{\mathcal{B}}^s(X) = dn_{\mathcal{B}}(X) = \aleph_0`, shielded equality `dn_{\mathcal{B}}(X) = dn_{\mathcal{B}}^s(X)`, character formulas `\chi(C(X), \tau_{\mathcal{B}}^{sw}) = dn_{\mathcal{B}}^s(X) \cdot w_X(\mathcal{B})` and `\chi(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot w_X(\mathcal{B})`, Caserta's `(\mathbb{R}, \mathcal{K})` example, and first-countability TFAE |
| `Papers/arxiv_2202_02023/TightnessNetwork.lean` | Section 4.1: shielded equality `L^s(X, \mathcal{B}) = L(X, \mathcal{B})`, tightness and network-weight formulas for `\tau_{\mathcal{B}}^{sw}` and `\tau_{\mathcal{B}}^w`, integer-interval-plus-`\mathbb{N}` example, and the Niemytzky-plane counterexample + `NormalSpace` repair for Remark 4.18 |
| `Papers/arxiv_2202_02023/WeightComparison.lean` | Section 4.2 & Section 5: index-of-narrowness domination bounds, five-way weight chains for `\tau_{\mathcal{B}}^{sw}`, `\tau_{\mathcal{B}}^w`, and `\tau^w`, comparisons between `\tau_{\mathcal{B}}^{sw}` and `\tau_{\mathcal{B}}^s` (and `\tau_{\mathcal{B}}^w` vs `\tau_{\mathcal{B}}`), and the `[a, \infty)` bornology example on `\mathbb{R}` |

## Source-to-Lean Correspondence

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Preliminaries: `\tau_{\mathcal{B}}`, `\tau_{\mathcal{B}}^w`, `\tau_{\mathcal{B}}^s`, `\tau_{\mathcal{B}}^{sw}`, `\tau^w` & inclusions | `tauB`, `tauBw`, `tauBs`, `tauBsw`, `tauW`, `tauBs_le_tauB`, `tauBsw_le_tauBs`, `tauBw_le_tauB`, `tauBsw_le_tauBw`, `tauW_le_tauBsw` |
| Remark 3.3 | `dominationNumber_le_strongDominationNumber`, `strongDominationNumber_le_globalDominationNumber`, `familyDominationNumber_le_familyStrongDominationNumber` |
| Lemma 3.4 | `isBounded_image_of_isCompact_continuous` |
| Theorem 3.5 | `hasCompactBase_tfae`, `strongDominationNumber_eq_aleph0_iff_hasCompactBase`, `dominationNumber_eq_aleph0_iff_hasCompactBase` |
| Corollary 3.6 & Remark 3.7–3.8 | `globalDominationNumber_eq_aleph0_iff_compactSpace`, `globalDominationNumber_eq_aleph0_iff_isPseudocompact`, `cofinite_Icc_zero_one_domination_eq_not_boundedSpace_not_enlargementStable` |
| Theorem 3.9 | `dominationNumber_eq_strongDominationNumber_of_isShieldedFromClosed` |
| Lemma 3.11 | `exists_posContinuousMap_eq_on_isCEmbedded`, `exists_continuousMap_Ioi_restrict_eq_of_isCEmbedded` |
| Theorem 3.12 | `cardChar_tauBsw` |
| Theorem 3.13 | `cardChar_tauBw`, `cardChar_tauBw_of_t35Space` |
| Corollary 3.14 & Example 3.15 | `cardChar_tauW`, `cardChar_tauW_of_t35Space`, `counterexample_caserta_real_relativelyCompact` |
| Corollary 3.16 | `cardChar_eq_aleph0_tfae`, `cardChar_tauBsw_eq_aleph0_iff_hasCountableCompactBase`, `cardChar_tauBw_eq_aleph0_iff_hasCountableCompactBase` |
| Proposition 4.2 & Example 4.3 | `strongBornologyLindelof_eq_bornologyLindelof_of_isShieldedFromClosed`, `example_lindelof_eq_aleph0_not_shielded` |
| Propositions 4.4–4.5 & Theorem 4.6 | `strongDominationNumber_le_cardTightness_tauBsw`, `strongBornologyLindelof_le_cardTightness_tauBsw`, `cardTightness_tauBsw_le_mul`, `cardTightness_tauBsw`, `cardTightness_tauBw` |
| Propositions 4.8–4.9 & Theorem 4.10 | `bornologyNetworkWeight_le_cardNetworkWeight_tauBw`, `strongDominationNumber_le_cardNetworkWeight_tauBsw`, `cardNetworkWeight_tauBsw_le_mul`, `cardNetworkWeight_tauBsw`, `cardNetworkWeight_tauBw` |
| Proposition 4.11, Remark 4.12 & Corollaries 4.13–4.14 | `strongDominationNumber_le_cardIndexNarrowness_tauBsw_mul`, `dominationNumber_le_cardIndexNarrowness_tauBw_mul`, `globalDominationNumber_le_cardCellularity_tauW`, `globalDominationNumber_le_cardLindelof_tauW` |
| Theorems 4.15–4.16 & Corollary 4.17 | `cardWeight_tauBsw_eq_chain`, `cardWeight_tauBw_eq_chain`, `cardWeight_tauBw_eq_chain_of_t35Space`, `cardWeight_tauW_eq_chain`, `cardWeight_tauW_eq_chain_of_t35Space` |
| Remark 4.18 | `cardTightness_tauBw_of_normalSpace`, `cardNetworkWeight_tauBw_of_normalSpace`, `not_bornologyNetworkWeight_le_cardNetworkWeight_tauBw_niemytzkyPlane`, `cardNetworkWeight_tauBw_ne_mul_niemytzkyPlane` |
| Theorem 5.1 & Example 5.2 | `cardChar_tauBsw_eq_mul_tauBs`, `cardChar_tauBw_eq_mul_tauB`, `cardTightness_tauBsw_eq_mul_tauBs`, `cardTightness_tauBw_eq_mul_tauB`, `example_character_and_tightness_comparison` |
| Propositions 5.3–5.4 & Theorem 5.5 | `strongDominationNumber_le_cardDensity_tauBs`, `cardDensity_tauBsw_le_mul`, `cardDensity_tauBs_eq_tauBsw`, `cardDensity_tauB_eq_tauBw` |
| Theorem 5.6 | `cardWeight_tauBsw_eq_tauBs`, `cardWeight_tauBw_eq_tauB`, `cardNetworkWeight_tauBsw_eq_tauBs`, `cardNetworkWeight_tauBw_eq_tauB`, `cardIndexNarrowness_tauBsw_eq_tauBs`, `cardIndexNarrowness_tauBw_eq_tauB` |
