# Relative Probability on Finite Outcome Spaces (`arXiv:2212.14555v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Max Sklar, *Relative Probability on Finite Outcome Spaces: A Systematic Examination of its Axiomatization, Properties, and Applications* (`arXiv:2212.14555v3`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three statement discrepancies in the compiled source `main.tex` of Max Sklar, *Relative Probability on Finite Outcome Spaces: A Systematic Examination of its Axiomatization, Properties, and Applications* (`arXiv:2212.14555v3`), together with their compiling Lean counterexamples in `Papers/arxiv_2212_14555/Errata.lean` and the amended statements proved in the formalization.

### 1. Diagonal Value of the Indeterminate RPF (Section 4.2, Definition 4.3)

- **Compiled source location (`arXiv:2212.14555v3`)**: Section 4.2 ("Examples"), Definition 4.3 (`main.tex:391–394`): *"The indeterminate RPF has $P(h_1, h_2) = \ast$ for every pair of outcomes."*
- **Note**: On any nonempty outcome space $\Omega$, setting $P(h, h) = \ast$ conflicts with the identity axiom $P(h, h) = 1$ of Definition 4.1 (`main.tex:357`), as noted earlier in the prose discussion of self-comparisons (`main.tex:370`) and in the analogous diagonal convention for `ofPMF` (`main.tex:522`).
- **Lean counterexample**: `Papers.arxiv_2212_14555.not_id_axiom_const_wildcard` and `Papers.arxiv_2212_14555.not_exists_relProbFun_eq_const_wildcard` in `Papers/arxiv_2212_14555/Errata.lean` verify that the constant function $(h_1, h_2) \mapsto \ast$ fails $P(h, h) = 1$ on every nonempty type (such as `Fin 1`).
- **Formalized statement**: `Papers.arxiv_2212_14555.RelProbFun.indeterminate` (`Papers/arxiv_2212_14555/Basic.lean`) sets $P(h, h) = 1$ on the diagonal and $P(h_1, h_2) = \ast$ for all distinct pairs $h_1 \neq h_2$, satisfying all three fundamental axioms while making every distinct pair of outcomes incomparable (`not_totallyComparable_indeterminate`).

### 2. Component Comparability in Hierarchical Composition (Section 7, Theorem 7.1)

- **Compiled source location (`arXiv:2212.14555v3`)**: Section 7 ("Composing Relative Probability Functions"), Theorem 7.1 (`main.tex:1074–1076`, proof at `main.tex:1078–1102`): *"Composed function $P$ as defined above respects the fundamental axioms."*
- **Note**: Equation (6) (`main.tex:1068`) defines cross-branch comparisons via $P_{k_1}(h_{k_1, i}, \Omega_{k_1})$ and $P_{k_2}(\Omega_{k_2}, h_{k_2, j})$, where event-level relative probabilities are defined in Section 6, Definition 6.1 (`main.tex:941`), only for totally comparable RPFs. Even when $P_k(\Omega_k, h)$ is evaluated directly via the closed-form sum $\sum_{h' \in \Omega_k} P_k(h', h)$, if a component $P_{k_1}$ is not totally comparable, the mixed-branch triple $(h_{k_1, i_1}, h_{k_1, i_2}, h_{k_2, j})$ (two outcomes in component $k_1$ and a third in a distinct component $k_2$, a case omitted in `main.tex:1092–1101`) need not satisfy the composition axiom.
- **Lean counterexample**: `Papers.arxiv_2212_14555.not_comp_axiom_composeFun_compTwoSub` in `Papers/arxiv_2212_14555/Errata.lean` constructs a two-branch hierarchy (`compTwoOmega`, with $\Omega_0 = \mathrm{Fin}\,3$ and $\Omega_1 = \mathrm{Fin}\,1$), top-level uniform RPF $P_\top = \mathrm{uniform}(\mathrm{Fin}\,2)$, $P_1 = \mathrm{unit}(\mathrm{Fin}\,1)$, and a valid three-outcome RPF $P_0$ (`compTwoSubZero`) with $P_0(1, 0) = \infty$, $P_0(0, 1) = 0$, $P_0(2, 1) = 0$, $P_0(1, 2) = \infty$, and $P_0(0, 2) = P_0(2, 0) = \ast$. Then $P((0, 0), (1, 0)) = \ast$, whereas $P((0, 0), (0, 1)) = 0$ and $P((0, 1), (1, 0)) = 1$, so $\ast :\cong 0 \cdot 1 = 0$ fails.
- **Formalized statement**: `Papers.arxiv_2212_14555.composeRPF` (`Papers/arxiv_2212_14555/Composition.lean`) includes the hypothesis `∀ k, (P k).TotallyComparable` ensuring every component's event-level comparisons are well-defined and proves all three fundamental axioms across all five branch-incidence configurations. The unbundled `composeFun` is also retained so Theorem 7.2 (`totallyComparable_composeFun_iff`) characterizes total comparability without pre-assuming component comparability.

### 3. Boundary Inclusion in Base-Case Facet Patches (Appendix A, Definition A.2)

- **Compiled source location (`arXiv:2212.14555v3`)**: Appendix A ("Topology and Limits in Relative Probability Space"), Definition A.2 (`main.tex:1540–1547`, item 1 at `main.tex:1544`): *"If $K = 2$, an interval of the form $\{P \mid 0 < P(h_1, h_2) < a\}$ for some $a \in \mathbb{M}$."*
- **Note**: As explained in the preceding prose (`main.tex:1482`, *"including those intervals that include $0$ and $\infty$"*), in footnote 11 (`main.tex:1541`, *"A facet of a simplex is a subset where one parameter is equal to zero"*), and in Figure 11 (`main.tex:1560–1643`), facet and exterior open patches are intended to include boundary points where $P(h_1, h_2) = 0$ so that open patches form a basis covering all of $\mathrm{RPF}(K)$. Under the strict inequality $0 < P(h_1, h_2) < a$, every base-case facet patch—and by structural induction every facet, exterior, and open patch for every $K \ge 2$—consists exclusively of totally mutually possible RPFs and misses the entire boundary of $\mathrm{RPF}(K)$.
- **Lean counterexample**: `Papers.arxiv_2212_14555.totallyMutuallyPossible_of_mem_isOpenPatchLit`, `Papers.arxiv_2212_14555.not_mem_any_isOpenPatchLit`, and `Papers.arxiv_2212_14555.not_mem_sUnion_isOpenPatchLit` in `Papers/arxiv_2212_14555/Errata.lean` prove that under the literal strict inequality (`IsFacetPatchLit` / `IsOpenPatchLit`), every member of any union of open patches is totally mutually possible, so the boundary element `boundaryFinTwoRPF` ($P(1, 0) = 0$, $P(0, 1) = \infty$) in $\mathrm{RPF}(2)$ is not covered by any literal open patch.
- **Formalized statement**: `Papers.arxiv_2212_14555.IsFacetPatch.two` (`Papers/arxiv_2212_14555/OpenPatches.lean`) uses the half-open interval $\{P \in \mathrm{RPF}(2) \mid P(h_1, h_2) < a\}$ (equivalently $0 \le P(h_1, h_2) < a$ in $\mathbb{M}$), under which open patches contain boundary facets and corners (`mem_repaired_facetPatch`, `loseInfoLimitTotalRPF_mem_fig11CornerExteriorPatch`), are open in the Euclidean-induced topology (`isOpen_of_isOpenPatch`), and generate the exact Euclidean-induced topology on $\mathrm{RPF}(2)$ (`openPatchTopology_eq_induced_two`).

## Source & Attribution

- **Title**: *Relative Probability on Finite Outcome Spaces: A Systematic Examination of its Axiomatization, Properties, and Applications*
- **Author(s)**: Max Sklar
- **Copyright**: Copyright © 2022 Max Sklar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14555 (`arXiv:2212.14555v3`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, examples, and appendix constructions from `arXiv:2212.14555v3` are formalized inside `namespace Papers.arxiv_2212_14555` under standard Lean axioms, using Mathlib's `ℝ≥0∞`, `PMF`, `ProbabilityTheory.binomial`, `Convexity.StdSimplex`, `unitInterval`, and `EuclideanSpace`:

1. **Magnitudes, Wildcard Element, and Matching Relation (Section 2, `Magnitude.lean`)**:
   - The magnitude space $\mathbb{M} = [0, +\infty]$ (`Magnitude := ℝ≥0∞`) with $0^{-1} = \infty$ and $\infty^{-1} = 0$.
   - The magnitude-wildcard space $\mathbb{M}^* = \mathbb{M} \cup \{\ast\}$ (`WildcardMagnitude`) equipped with `DivisionCommMonoid`, `AddCommMonoid`, and `PartialOrder`, where $0 \cdot \infty = \infty \cdot 0 = \ast$ and $\ast$ absorbs multiplication and addition.
   - The matching relation $m_1 :\cong m_2 \iff (m_1 = m_2) \vee (m_2 = \ast)$ (`WildcardMagnitude.matchedBy`), Lemmas 2.1–2.3 (`eq_of_matchedBy_of_ne_wildcard`, `matchedBy_wildcard`, `eq_wildcard_of_wildcard_matchedBy`), and Theorem 2.4 (`matchedBy_refl`, `matchedBy_trans`, `matchedBy_antisymm`, `not_symmetric_matchedBy`).

2. **Categorical Distributions, Fundamental Axioms, and Examples (Sections 3, 4 & 5.1, `Basic.lean`)**:
   - Categorical distributions via `PMF Ω`, equivalence with `Convexity.StdSimplex ℝ Ω` (`stdSimplexEquivPMF`, `stdSimplex_fin_three_eq_convexHull`), event probabilities `pmfEventProb`, Kolmogorov event ratios `pmfEventRatio`, and Example 3.1 (`loseInfoPMF`, `ofPMF_loseInfoPMF_one_two`, `ofPMF_loseInfoPMF_at_zero_one_two`).
   - Relative probability functions (`RelProbFun Ω`) satisfying identity, inverse, and composition axioms, path composition (`path_comp_matchedBy_fin`, `path_comp_matchedBy_ne_nil`), and derivation from `PMF Ω` (`RelProbFun.ofPMF`).
   - Canonical examples: `uniform`, `indeterminate`, `IsCertain` / `extendCertain`, `empty`, `unit`, `IsFiniteGeometric` / `finiteGeometric`, and `binomial` (bridged to `ProbabilityTheory.binomial` via `binomial_eq_ofPMF_binomial` and `binomial_apply_eq_measure_div`).

3. **Comparability, Possibility, Anchors, and Possibility Classes (Section 5, `Structure.lean`)**:
   - Total comparability and characterization for categorical distributions (`totallyComparable_ofPMF_iff`).
   - Possibility, impossibility, anchors, existence of anchors for absolute and finite nonempty totally comparable RPFs (`anchored_ofPMF`, `totallyComparable_anchored`), and matching by anchor-normalized categorical distributions (`anchorToPMF`, `matchedBy_ofPMF_anchorToPMF`).
   - Mutual possibility as an equivalence relation (`equivalence_mutuallyPossible`) and equality of nonempty totally mutually possible RPFs with categorical distributions (`exists_pmf_eq_of_totallyMutuallyPossible`).
   - Possibility preorder (`possiblePreorder`), quotient partial and linear orders (`PossibilityClass`, `linearOrderPossibilityClass`), constancy of relative probabilities between distinct classes (`eq_on_possibilityClass`), and all subtype inclusions and boundary separations from Figure 2 (`not_anchored_indeterminate`, `finiteGeometric_two_zero_eq_ofPMF_pure`, `finiteGeometric_two_top_eq_ofPMF_pure`, `finiteGeometric_zero_not_mem_range_ofPMF`, `finiteGeometric_top_not_mem_range_ofPMF`).

4. **From Outcomes to Events (Section 6, `Events.lean`)**:
   - Internal anchors on nonempty events (`exists_internalAnchor`), independence of non-wildcard reference-outcome ratios (`eventRatio_eq_of_ne_wildcard`), the event-level RPF (`RelProbFun.eventRPF`), the closed-form double-sum formula (`eventRPF_eq_sum_inv_sum`), and impossibility of the empty event relative to any nonempty event (`eventRPF_empty_left`).

5. **Composing Relative Probability Functions (Section 7, `Composition.lean`)**:
   - Branch masses (`branchMass`), outcome-to-space ratios (`outcomeToSpace`), hierarchical composition (`composeFun`, `composeRPF`), and the necessary and sufficient conditions for total comparability of a composed RPF (`totallyComparable_composeFun_iff`, `totallyComparable_composeRPF_iff`).

6. **Bayesian Inference, Noisy Channel, Digital Representation, and Thin Categories (Sections 8 & 10.2, `Bayesian.lean`)**:
   - Pointwise multiplication of RPFs (`RelProbFun.instCommMonoid`) and belief-degeneration theorems (`bayesPosterior_eq_zero_or_wildcard_of_zero`, `bayesPosterior_eq_wildcard_of_wildcard`).
   - The noisy-channel model (`noisyChannelSingle`, `noisyChannelLikelihood`) and its exponential count-difference closed form (`noisyChannelLikelihood_eq_zpow`, `noisyChannelPosterior_uniform`).
   - Digital representation via possibility classes and log weights (`digitalToRPF`, `exists_digitalRepresentation`) and strict thin-category composition on totally mutually possible RPFs (`comp_eq_mul_of_totallyMutuallyPossible`).

7. **Topology, Compactness, and Open Patches (Section 9 & Appendix A, `Topology.lean`, `OpenPatches.lean`)**:
   - The inverse-odds homeomorphism `invOddsHomeomorph : ℝ≥0∞ ≃ₜ unitInterval`, Euclidean embedding `totalRPFToEuclidean : TotalRPF K → EuclideanSpace ℝ (Fin K × Fin K)`, topological closedness (`isClosed_totalRPFImage`, `mem_totalRPFImage_of_mem_closure`), compactness via the Heine–Borel theorem (`isCompact_totalRPFImage`, `instCompactSpaceTotalRPF`), and boundary limit preservation for Example 3.1 (`tendsto_loseInfoFamily`).
   - Determination of $\mathrm{RPF}(2)$ by $P(0, 1)$ (`rpfFinTwoEquiv`, `totalRPFFinTwoHomeomorph`), recursive interior, facet, and exterior open patches (`IsInteriorOpenPatch`, `IsFacetPatch`, `IsExteriorOpenPatch`, `IsOpenPatch`), openness in the Euclidean-induced topology (`isOpen_of_isOpenPatch`), equality of topologies on $\mathrm{RPF}(2)$ (`openPatchTopology_eq_induced_two`), and concrete `Fin 3` patch witnesses for Figures 10 and 11.

8. **Statement Discrepancies (`## Formalization Notes`, `Errata.lean`)**:
   - Three minor statement discrepancies in `arXiv:2212.14555v3` (the diagonal value of the indeterminate RPF, component total comparability in Theorem 7.1, and $0 \le P(h_1, h_2) < a$ in base-case facet patches) are documented in `## Formalization Notes` with compiling counterexamples in `Errata.lean`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2212.14555v3`) | Lean Module |
|:--- |:--- |
| Section 2: Preliminaries | `Papers/arxiv_2212_14555/Magnitude.lean` |
| Section 3: Categorical Distributions; Section 4: The Relative Probability Approach; Section 5.1 | `Papers/arxiv_2212_14555/Basic.lean` |
| Section 5: Concepts for Relative Probability Functions | `Papers/arxiv_2212_14555/Structure.lean` |
| Section 6: From Outcomes to Events | `Papers/arxiv_2212_14555/Events.lean` |
| Section 7: Composing Relative Probability Functions | `Papers/arxiv_2212_14555/Composition.lean` |
| Section 8: Bayesian Inference on Relative Distributions; Section 10.2: Category Theory | `Papers/arxiv_2212_14555/Bayesian.lean` |
| Section 9: Topology and Limits in Relative Probability Space | `Papers/arxiv_2212_14555/Topology.lean` |
| Appendix A: Topology and Limits in Relative Probability Space (Open Patches) | `Papers/arxiv_2212_14555/OpenPatches.lean` |
| Statement Discrepancies & Counterexamples (`## Formalization Notes`) | `Papers/arxiv_2212_14555/Errata.lean` |
| Top-level export module | `Papers/arxiv_2212_14555.lean` |
