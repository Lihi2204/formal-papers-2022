# Skeptical Binary Inferences in Multi-Label Problems with Sets of Probabilities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, corollaries,
algorithms, and illustrative examples of `arXiv:2205.00662v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following four statement- and example-level edge-case discrepancies in `arXiv:2205.00662v1`
(*Skeptical binary inferences in multi-label problems with sets of probabilities*, Yonatan Carlos
Carranza Alarcón and Sébastien Destercke) were identified during formalization, verified by
compiling Lean 4 counterexamples on canonical multi-label carriers, and resolved with sharp
amended statements.

### 1. Omitted nonemptiness condition $\mathbb{Y} \neq \emptyset$ in Lemma 2

- **Source location**: `appendix_proofs.tex`, lines 208–211, Lemma 2,
  `arXiv:2205.00662v1` (proof on lines 213–225).
- **Note**: Lemma 2 states that a subset $\mathbb{Y} \subseteq \mathcal{Y} = \{0, 1\}^m$
  belongs to the family $\mathfrak{Y}$ of subsets induced by partial binary vectors $\{0, 1, *\}^m$
  (`ML_BR_optimal.tex`, lines 182–183) if and only if for all $\bm{y}, \bm{y}' \in \mathbb{Y}$,
  every $\bm{y}'' \in \mathcal{Y}$ satisfying $y''_i = y'_i$ for all $i \in \mathcal{I}_{\bm{y} =
  \bm{y}'}$ also lies in $\mathbb{Y}$. Every partial vector $\bm{\mathfrak{y}} \in \{0, 1, *\}^m$
  induces a nonempty subset of $\mathcal{Y}$ of cardinality $2^{\lvert \mathcal{I}^* \rvert} \ge 1$,
  so $\emptyset \notin \mathfrak{Y}$. However, for $\mathbb{Y} = \emptyset$, the universally
  quantified closure condition $\forall \bm{y}, \bm{y}' \in \mathbb{Y}, \dots$ holds vacuously
  (and the converse proof on line 218 implicitly assumes $\mathbb{Y} \neq \emptyset$ when choosing
  $\bm{y}, \bm{y}' \in \mathbb{Y}$). Note that in the downstream application of Lemma 2 to
  Proposition 4, $\mathbb{Y} =
  \hat{\mathbb{Y}}^E_{\ell_H, \mathcal{P}_{BR}}$ is always nonempty whenever the marginal intervals
  are nonempty, so Proposition 4 itself is unaffected.
- **Lean counterexample**: `Papers.arxiv_2205_00662.empty_not_mem_partialVectorSets_and_coordClosed`
  in `Papers/arxiv-2205.00662/BinaryRelevance.lean` (on $\mathcal{Y} = \{0, 1\}^2$).
- **Amended statements**: `Papers.arxiv_2205_00662.mem_partialVectorSets_iff_of_nonempty`
  (adding `Y.Nonempty`) and `Papers.arxiv_2205_00662.mem_partialVectorSets_iff`
  (`Y ∈ partialVectorSets ι ↔ Y.Nonempty ∧ IsCoordAgreementClosed Y`) in
  `Papers/arxiv-2205.00662/BinaryRelevance.lean`.

### 2. Boundary-marginal failure of $\hat{\mathbb{Y}}^E_{\ell_{0/1}, \mathcal{P}_{BR}} = \hat{\mathbb{Y}}^M_{\ell_{0/1}, \mathcal{P}_{BR}}$ in Remark 4

- **Source location**: `ML_BR_optimal.tex`, lines 522–524, Remark 4 (`arXiv:2205.00662v1`).
- **Note**: Remark 4 observes that for a precise binary relevance product distribution
  (`ML_BR_optimal.tex`, Eq. (13)), the optimal prediction under the
  subset zero-one loss $\ell_{0/1}$ agrees with the Hamming-loss rule (Eq. (7)),
  and concludes that both Proposition 4 ($\hat{\mathbb{Y}}^E \in \mathfrak{Y}$) and
  Proposition 5 ($\hat{\mathbb{Y}}^E = \hat{\mathbb{Y}}^M$) remain true when $\ell_H$ is
  replaced by $\ell_{0/1}$ over a binary relevance credal set $\mathcal{P}_{BR}$ (Eq. (14)).
  While Proposition 4 holds unconditionally for $\ell_{0/1}$ over all intervals
  $[\underline{p}_i, \overline{p}_i] \subseteq [0, 1]$ (and over $\mathrm{conv}(\mathcal{P}_{BR})$),
  Proposition 5 requires the marginal intervals to avoid the degenerate boundary values $0$ and $1$.
  On the binary relevance credal set of Example 6 (`appendix_proofs.tex`, line 53) with $m = 2$,
  $P(Y_1 = 1) \in [0.6, 1]$, and $P(Y_2 = 1) \in [0, 1]$, one has
  $\hat{\mathbb{Y}}^E_{\ell_{0/1}, \mathcal{P}_{BR}} = \{(1, 0), (1, 1)\}$, whereas $(0, 0) \in
  \hat{\mathbb{Y}}^M_{\ell_{0/1}, \mathcal{P}_{BR}}$: under $\ell_{0/1}$, comparing $\bm{y}'$
  against $(0, 0)$ yields expected loss difference $P(\bm{y}') - P(0, 0)$, which vanishes at
  $(p_1, p_2) = (0.6, 1)$ for $\bm{y}' = (1, 0)$ (since $1 - p_2 = 0$ annihilates both $P(1, 0)$
  and $P(0, 0)$) and equals $-0.4 < 0$ at $(p_1, p_2) = (0.6, 0)$ for $\bm{y}' \in \{(0, 1),
  (1, 1)\}$. Consequently, $\hat{\mathbb{Y}}^E_{\ell_{0/1}, \mathcal{P}_{BR}} \subsetneq
  \hat{\mathbb{Y}}^M_{\ell_{0/1}, \mathcal{P}_{BR}} = \{0, 1\}^2$ (and similarly on
  $\mathrm{conv}(\mathcal{P}_{BR})$).
- **Lean counterexamples**:
  `Papers.arxiv_2205_00662.example6_zeroOneLoss_eAdmissible_ssubset_maximality` and
  `Papers.arxiv_2205_00662.example6_zeroOneLoss_convexHull_eAdmissible_ssubset_maximality` in
  `Papers/arxiv-2205.00662/BinaryRelevanceCriteria.lean` (on Example 6's binary relevance credal
  set and its convex hull over $\{0, 1\}^2$).
- **Amended statements**:
  `Papers.arxiv_2205_00662.eAdmissible_zeroOneLoss_brCredal_mem_partialVectorSets`,
  `Papers.arxiv_2205_00662.eAdmissible_zeroOneLoss_convexHull_brCredal_mem_partialVectorSets`
  (unconditional Proposition 4 analogues for $\ell_{0/1}$),
  `Papers.arxiv_2205_00662.eAdmissible_zeroOneLoss_brCredal_eq_maximality_of_Ioo`, and
  `Papers.arxiv_2205_00662.eAdmissible_zeroOneLoss_convexHull_brCredal_eq_maximality_of_Ioo`
  (sharp amended Proposition 5 analogues for $\ell_{0/1}$ when $0 < \underline{p}_i \le
  \overline{p}_i < 1$ for every label $i$) in `Papers/arxiv-2205.00662/BinaryRelevance.lean`.

### 3. Swapped leaf costs on the $y_1 = 1$ branch in Example 5 (Figure 5)

- **Source location**: `ML_BR_optimal.tex`, lines 562–575, Example 5, and
  `eg_infimum_expectation.tex`, lines 28, 33, 56, and 60 (Figure 5),
  `arXiv:2205.00662v1`.
- **Note**: Example 5 compares $\bm{y}^1 = (\cdot, 1)$ against $\bm{y}^2 = (\cdot, 0)$ over
  $\mathcal{I} = \{2\}$, where $a_{\{2\}} = (1)$ and $\overline{a}_{\{2\}} = (0)$. Under Eq. (12),
  $\ell^*_H(\overline{a}_{\{2\}}, (y_1, y_2)) = \mathbf{1}_{0 \neq
  y_2} = \mathbf{1}_{y_2 = 1}$, which assigns leaf costs $(1, 0, 1, 0)$ to $((1, 1), (1, 0),
  (0, 1), (0, 0))$. In Figure 5 (`eg_infimum_expectation.tex`, lines 28 and 33) and line 567 of
  `ML_BR_optimal.tex`, the two $y_1 = 1$ leaf costs are swapped to $(0, 1, 1, 0)$ (i.e.,
  $\mathbf{1}_{y_1 \neq y_2}$), leading to the conditional lower expectation $0.10$ on the $y_1 = 1$
  branch and global lower expectation $0.85 \times 0.30 + 0.10 \times 0.70 = 0.325$ (reported as
  $0.33$ on line 574). For the actual partial Hamming loss $\ell^*_H(\overline{a}_{\{2\}}, \cdot)$,
  the $y_1 = 1$ branch has conditional lower expectation $0.35$, yielding global lower expectation
  $0.85 \times 0.30 + 0.35 \times 0.70 = 0.5$. Because $0.5 \not> 0.5$, Example 5's conclusion that
  $\bm{y}^1 \not\succ_M \bm{y}^2$ continues to hold.
- **Lean counterexample**:
  `Papers.arxiv_2205_00662.lowerExp_example5Tree_partialHammingLoss_ne` in
  `Papers/arxiv-2205.00662/BinaryTree.lean` (showing the exact lower expectation of
  `partialHammingLoss {1} (fun _ ↦ false)` on `example5Tree.toCredal` is `1 / 2 ≠ 13 / 40`).
- **Amended statements**:
  `Papers.arxiv_2205_00662.lowerExp_example5Tree_partialHammingLoss` (exact value `1 / 2` for
  $\ell^*_H(\overline{a}_{\{2\}}, \cdot)$), `Papers.arxiv_2205_00662.lowerExp_example5Tree_figCost`
  (exact value `13 / 40 = 0.325` for Figure 5's displayed cost $\mathbf{1}_{y_1 \neq y_2}$),
  `Papers.arxiv_2205_00662.lowerExp_example5Tree_branches` (exact conditional lower expectations
  `17 / 20` and `7 / 20` vs `17 / 20` and `1 / 10` on the two branches), and
  `Papers.arxiv_2205_00662.not_credalDominates_example5Tree` (confirming $\bm{y}^1 \not\succ_M
  \bm{y}^2$) in `Papers/arxiv-2205.00662/BinaryTree.lean`.

### 4. Interior uniform mixture in the convex hull of Table 1(a) in Example 2 (Table 1)

- **Source location**: `ML_BR_optimal.tex`, line 188 and lines 235–269, Example 2
  (Table 1), `arXiv:2205.00662v1`.
- **Note**: Section 2.2 (line 188) defines a credal set $\mathcal{P}$ as a convex set of
  probability distributions over $\mathcal{Y}$, and Example 2 (lines 236 and 265–266) lists four
  estimated distributions $\hat{P}^1 = (0.4, 0.3, 0.1, 0.2)$, $\hat{P}^2 = (0.4, 0.3, 0.0, 0.3)$,
  $\hat{P}^3 = (0.3, 0.1, 0.1, 0.5)$, and $\hat{P}^4 = (0.1, 0.2, 0.4, 0.3)$ of $\hat{\mathcal{P}}_Y$
  and concludes $\hat{\mathbb{Y}}^E_{\ell_{0/1},\mathcal{P}} = \{00, 10, 11\} \subsetneq
  \{00, 01, 10, 11\} = \hat{\mathbb{Y}}^M_{\ell_{0/1},\mathcal{P}}$. On the finite four-element
  set $\{\hat{P}^1, \hat{P}^2, \hat{P}^3, \hat{P}^4\}$ itself, this holds verbatim. However, on its
  convex hull $\mathrm{conv}\{\hat{P}^1, \hat{P}^2, \hat{P}^3, \hat{P}^4\}$, the midpoint
  $\frac{1}{2}\hat{P}^1 + \frac{1}{2}\hat{P}^4 = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4},
  \frac{1}{4})$ is the uniform distribution on $\{0, 1\}^2$, under which every binary vector
  (including $(0, 1)$) minimizes expected zero-one loss, yielding
  $\hat{\mathbb{Y}}^E_{\ell_{0/1},\mathrm{conv}(\hat{\mathcal{P}}_Y)} = \{00, 01, 10, 11\}$.
- **Lean counterexample**: `Papers.arxiv_2205_00662.eAdmissible_convexHull_example2Credal` in
  `Papers/arxiv-2205.00662/ZeroOneLoss.lean`.
- **Amended statements**: `Papers.arxiv_2205_00662.eAdmissible_ssubset_maximality_example2`
  (on the finite four-distribution family `example2Credal`) and
  `Papers.arxiv_2205_00662.eAdmissible_ssubset_maximality_example2ConvexRepaired` (on the convex
  credal set `example2ConvexRepaired` replacing $(0.4, 0.3)$ by $(0.5, 0.2)$ in the first two
  extreme points) in `Papers/arxiv-2205.00662/ZeroOneLoss.lean`.

## Source & Attribution

- **Title**: *Skeptical binary inferences in multi-label problems with sets of probabilities*
- **Author(s)**: Yonatan Carlos Carranza Alarcón, Sébastien Destercke
- **Copyright**: Copyright © 2022 Yonatan Carlos Carranza Alarcón, Sébastien Destercke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00662 (`arXiv:2205.00662v1`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2205_00662` and depend solely on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all mathematical sections of `arXiv:2205.00662v1` — Sections 2, 3.1, 3.2,
and 4.1 of `ML_BR_optimal.tex` (together with its compiled TikZ probability-tree figures
`eg_precise_tree.tex`, `eg_prob_loss_tree.tex`, `eg_Iprob_loss_tree.tex`, and
`eg_infimum_expectation.tex`) and Appendix B (`appendix_proofs.tex`). Sections 4.2 and 5,
Appendix A (`appendix_classifier.tex`), and Appendices C–D (`supplementary_results.tex`,
`supplementary_reject.tex`, `supplementary_resampling.tex`) consist of Monte Carlo simulation
protocols, background summaries of existing credal classifiers, and benchmark dataset evaluations
without additional theorem, proposition, lemma, or definition environments, and are outside the
formalized scope.

## Canonical Shared Carriers

- Boolean label vectors $\mathcal{Y} = \{0, 1\}^m$: `ι → Bool` and `Fin m → Bool`.
- Partial binary vectors $\mathfrak{Y} = \{0, 1, *\}^m$: `Subcube ι` and vertex sets
  `Subcube.verts : Subcube ι → Set (ι → Bool)`
  (`PaperLib.Combinatorics.CubicalComplex.Subcube.Basic`).
- Hamming distance: `hammingDist` (`Mathlib.InformationTheory.Hamming`).
- Finite probability distributions and independent binary-relevance product measures:
  `ProbabilityTheory.IsProbDist` (`PaperLib.Probability.ProbabilityMassFunction.Basic`) and
  `ProbabilityTheory.prodTypeDist`
  (`PaperLib.Probability.ProbabilityMassFunction.ProductDistribution`).
- Convex credal sets: `Convex ℝ` and `convexHull ℝ` (`Mathlib.Analysis.Convex.Hull`).

## Section-to-Module Mapping

| Paper Section / Environment | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1: label vectors, marginals, partial vectors $\mathfrak{Y}$ | `Papers/arxiv-2205.00662/Defs.lean` | `complVec`, `restrictVec`, `diffIndices`, `eqIndices`, `marginalProb`, `subvectorProb`, `partialVectorSets`, `antiDiagFin2_not_mem_partialVectorSets` |
| Section 2.2 & Appendix B (Definitions 1–4): expected loss, preorders, E-admissibility, maximality, interval dominance, $\Gamma$-minimax, $\Gamma$-minimin | `Papers/arxiv-2205.00662/Defs.lean` | `expectedLoss`, `optimalPredictions`, `precisePrefers`, `lowerExp`, `upperExp`, `eAdmissible`, `credalDominates`, `maximality`, `intervalDominance`, `gammaMinimax`, `gammaMinimin`, `eAdmissible_subset_maximality`, `maximality_subset_intervalDominance`, `intervalDominance_mono`, `decisionCriteria_convexHull`, `decisionCriteria_nonVacuity` |
| Section 2.2, Example 2 (Table 1): subset zero-one loss $\ell_{0/1}$ & Table 1 | `Papers/arxiv-2205.00662/ZeroOneLoss.lean` | `zeroOneLoss`, `expectedLoss_zeroOneLoss`, `mem_optimalPredictions_zeroOneLoss_iff`, `example2Credal`, `lowerExp_example2_table`, `eAdmissible_ssubset_maximality_example2`, `eAdmissible_convexHull_example2Credal`, `example2ConvexRepaired`, `eAdmissible_ssubset_maximality_example2ConvexRepaired` |
| Section 3.1: Hamming loss, outer-approximation, Lemma 1, Propositions 1–3, Algorithm 1, Remark 1 | `Papers/arxiv-2205.00662/HammingGeneral.lean` | `hammingLoss`, `preciseHammingPred`, `mem_optimalPredictions_hammingLoss_iff`, `optimalPredictions_hammingLoss_eq_singleton_of_ne_half`, `marginalOuterApprox`, `maximality_hammingLoss_subset_marginalOuterApprox`, `expectedLoss_hammingLoss_sub`, `credalDominates_hammingLoss_iff`, `partialHammingLoss`, `sInf_sum_marginalProb_eq_lowerExp_partialHammingLoss`, `algHamMaxim`, `algHamMaxim_eq_maximality`, `algHamMaxim_eq_sdiff_algHamMaximChecks`, `credalDominates_hammingLoss_completion`, `card_algHamMaximChecks`, `hammingGeneral_nonVacuity` |
| Section 3.2 & Appendix B: Lemma 2, binary relevance $\mathcal{P}_{BR}$, Propositions 4–5, Remark 4 | `Papers/arxiv-2205.00662/BinaryRelevance.lean` | `IsCoordAgreementClosed`, `mem_partialVectorSets_iff_of_nonempty`, `brDist`, `brCredal`, `eAdmissible_hammingLoss_brCredal_mem_partialVectorSets`, `eAdmissible_hammingLoss_brCredal_eq_maximality`, `eAdmissible_zeroOneLoss_brCredal_mem_partialVectorSets`, `eAdmissible_zeroOneLoss_brCredal_eq_maximality_of_Ioo`, `eAdmissible_zeroOneLoss_convexHull_brCredal_eq`, `eAdmissible_zeroOneLoss_convexHull_brCredal_eq_maximality_of_Ioo` |
| Appendix B: Proposition 6, Example 6, Corollary 7 (Figure 1) | `Papers/arxiv-2205.00662/BinaryRelevanceCriteria.lean` | `upperExp_hammingLoss_brCredal`, `lowerExp_hammingLoss_brCredal`, `gammaMinimax_hammingLoss_brCredal_eq_gammaMinimin`, `gammaMinimax_hammingLoss_brCredal_mem_partialVectorSets`, `brDecisionImplications`, `example6Credal`, `maximality_hammingLoss_example6Credal_ssubset_intervalDominance`, `example6_zeroOneLoss_eAdmissible_ssubset_maximality`, `exists_gammaMinimax_ne_gammaMinimin`, `brCredal_interior_nonVacuity` |
| Section 4.1: imprecise binary probability trees, iterated conditional expectations (Eq. (15)), backward recursion | `Papers/arxiv-2205.00662/BinaryTreeDefs.lean` | `ImpreciseBinaryTree`, `ImpreciseBinaryTree.Valid`, `ImpreciseBinaryTree.toCredal`, `ImpreciseBinaryTree.convex_toCredal`, `ImpreciseBinaryTree.toCredal_eq_singleton_pathProb`, `ImpreciseBinaryTree.treeLowerExp`, `ImpreciseBinaryTree.lowerExp_toCredal_eq_treeLowerExp`, `condTail`, `iteratedCondExp`, `expectedLoss_eq_iteratedCondExp` |
| Section 4.1 (Eq. (16)): iterated lower expectations & Examples 1, 3, 4 (Remark 2), and 5 | `Papers/arxiv-2205.00662/BinaryTree.lean` | `condCredal`, `iteratedLowerExp`, `iteratedLowerExp_le_lowerExp`, `iteratedLowerExp_toCredal_eq_treeLowerExp`, `exists_iteratedLowerExp_lt_lowerExp`, `example1Tree`, `example3Tree`, `algHamMaxim_example3Tree`, `credalDominates_example3Tree_checks`, `maximality_hammingLoss_example3Tree`, `example5Tree`, `lowerExp_example5Tree_branches`, `lowerExp_example5Tree_partialHammingLoss`, `not_credalDominates_example5Tree` |

See `## Formalization Notes` for documented statement and example edge cases.
