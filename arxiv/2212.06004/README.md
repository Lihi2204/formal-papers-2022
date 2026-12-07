# Biorthogonal Renormalization (`arXiv:2212.06004v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Biorthogonal Renormalization* (`arXiv:2212.06004v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing `main-IOP.tex` (*Biorthogonal Renormalization*, Elisabet Edvardsson, J Lukas K König, and Marcus Stålhammar, `arXiv:2212.06004v2`), together with the verified Lean 4 counterexamples and adjusted formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Denominator conjugation in the spectral projector (Section 3.1, following Eq. (27))

- **Source location**: Section 3.1 (*Reformulation*), `main-IOP.tex`, line 336 (`arXiv:2212.06004v2`).
- **Source statement**: After writing the spectral decomposition $H = \sum_n E_n P_n$ (Eq. (27)), the preprint states that the rank-one spectral projectors satisfy $P_m P_n = \delta_{mn} P_n$ and have the representation
  $$P_n = \frac{\lvert R_n \rangle \langle L_n \rvert}{\langle R_n \vert L_n \rangle}.$$
- **Note**: With physics bra-ket inner product $\langle u \vert v \rangle$ conjugate-linear in $u$ and linear in $v$, evaluating $P_n \lvert R_n \rangle = (\langle L_n \vert R_n \rangle / \langle R_n \vert L_n \rangle)\,\lvert R_n \rangle$ equals $\lvert R_n \rangle$ if and only if $\langle L_n \vert R_n \rangle \in \mathbb{R} \setminus \{0\}$. Whenever $\operatorname{Im}\langle L_n \vert R_n \rangle \neq 0$, the expression following Eq. (27) fails both idempotence ($P_n^2 \neq P_n$) and spectral reconstruction ($\sum_n E_n P_n \neq H$), whereas replacing the denominator with $\langle L_n \vert R_n \rangle$ restores both identities as well as $G = \sum_n P_n^\dagger P_n$ (Eq. (28)), matching the Gram matrix in Eq. (26). Notice that under the normalized convention $\langle L_n \vert R_n \rangle = 1$ of Section 2.1 (Eq. (1)), both denominators coincide with $1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2212_06004.paperProjectorWrong` (`Defs.lean`) records the literal preprint formula $\lvert R_n \rangle \langle L_n \rvert / \langle R_n \vert L_n \rangle$, and `Papers.arxiv_2212_06004.spectralProjector` (`Defs.lean`) implements the repaired projector $\lvert R_n \rangle \langle L_n \rvert / \langle L_n \vert R_n \rangle$.
  - `Papers.arxiv_2212_06004.erratum_L336_counterexample` (`BasisIndependentMetric.lean`) constructs a $2 \times 2$ non-Hermitian operator on `EuclideanSpace ℂ (Fin 2)` with eigenvalues $\pm 1$ and $\langle L_0, R_0 \rangle = -i$, proving that `paperProjectorWrong R L 0` is non-idempotent and $\sum_n E_n\,\mathrm{paperProjectorWrong}_n \neq H$, while `spectralProjector` satisfies idempotence and spectral reconstruction.
  - `Papers.arxiv_2212_06004.spectralProjector_comp`, `Papers.arxiv_2212_06004.sum_spectralProjector_eq_one`, `Papers.arxiv_2212_06004.hamiltonian_eq_sum_spectralProjector` (`BasisIndependentMetric.lean`), and `Papers.arxiv_2212_06004.basisIndepMetric_eq_sum_adjoint_comp_spectralProjector` (`Defs.lean`) establish all downstream Section 3.1 results using the repaired `spectralProjector`.

---

### 2. Unqualified solvability of the position-norm preservation system (Section 3.4, Eq. (46))

- **Source location**: Section 3.4 (*The Physical Meaning of Vectors*), Eq. (46) (`main-IOP.tex`, lines 463–467, `arXiv:2212.06004v2`).
- **Source statement**: After writing the diagonal norm-preservation system
  $$\sum_n g_n^{(1)} \lvert c_{kn}^{(1)} \langle L_n^{(1)} \vert R_n^{(1)} \rangle \rvert^2 = \sum_n g_n^{(2)} \lvert c_{kn}^{(2)} \langle L_n^{(2)} \vert R_n^{(2)} \rangle \rvert^2 \qquad (k = 0, \dots, N-1),$$
  the text states without additional hypotheses that because this is an $N \times N$ system it defines the constants $g_n^{(2)}$ and that *"it is possible to preserve the norm of all position vectors $\lvert e_k \rangle$ by choosing the inner product appropriately."*
- **Note**: In terms of the matrix $M_{kn} = \lvert \langle L_n^{(2)} \vert e_k \rangle \rvert^2 \in \mathbb{R}_{\ge 0}^{N \times N}$ and the target diagonal vector $d_k^{(1)} = \langle e_k \vert G_1 \vert e_k \rangle$, the system is $M g^{(2)} = d^{(1)}$. Moreover, for $G_2 = \sum_n g_n^{(2)} \lvert L_n^{(2)} \rangle \langle L_n^{(2)} \rvert$ to define a positive-definite inner product (`IsStrictlyPositive`), the solution must also satisfy $g_n^{(2)} > 0$ for all $n$. Both conditions can fail even for $2 \times 2$ non-degenerate Hamiltonians:
  1. **Singular matrix $M$**: When two eigenmodes share identical site-probability profiles $\lvert \langle L_n^{(2)} \vert e_k \rangle \rvert^2$ (for example, the Hermitian Pauli-$X$ operator on $\mathbb{C}^2$ with $\lvert L_0^{(2)} \rangle = \frac{1}{\sqrt{2}}(1, 1)^T$, $\lvert L_1^{(2)} \rangle = \frac{1}{\sqrt{2}}(1, -1)^T$), $\det(M) = 0$ and no weights $g^{(2)} \in \mathbb{C}^2$ solve the system for $d^{(1)} = (1, 2)^T$.
  2. **Non-positive solution $M^{-1} d^{(1)}$**: Even when $\det(M) \neq 0$, the unique real solution $g^{(2)} = M^{-1} d^{(1)}$ need not lie in the open positive orthant $\mathbb{R}_{>0}^N$, yielding an indefinite operator $G_2$ rather than an inner product.
- **Counterexample and formalization**:
  - `Papers.arxiv_2212_06004.normPres_eq_mulVec` (`StateTransferAndPosition.lean`) proves the exact equivalence between diagonal position-norm preservation and the matrix equation $M *ᵥ g_2 = d_1$.
  - `Papers.arxiv_2212_06004.exists_pos_weightedGram_preserving_diagonal_of_isUnit` (`StateTransferAndPosition.lean`) proves unique existence of strictly positive weights $g_2$ and a strictly positive `weightedGramOperator` preserving all position norms under the sharp hypotheses `IsUnit M.det` and `∀ n, 0 < (M⁻¹ *ᵥ d₁) n`.
  - `Papers.arxiv_2212_06004.erratum_L467_norm_pres_counterexample` (`StateTransferAndPosition.lean`) proves both failure modes explicitly on $\mathbb{C}^2$: (a) a Hermitian Pauli-$X$ system (`±1` eigenvalues) with $\det M_a = 0$ and no complex solution $g_2$; and (b) a non-Hermitian system (`0, 1` eigenvalues) with $\det M_b = 1$ whose unique solution $g_2 = (3, -2)$ fails strict positivity (`¬ IsStrictlyPositive (weightedGramOperator L₂b g₂)`).
  - `Papers.arxiv_2212_06004.exists_pos_weightedGram_preserving_diagonal_and_not_off_diagonal` and `Papers.arxiv_2212_06004.no_weightedGram_preserving_all_inner_of_not_orthogonal` (`StateTransferAndPosition.lean`) verify the positive diagonal regime and the subsequent general off-diagonal overlap obstruction of Eq. (47).

## Source & Attribution

- **Title**: *Biorthogonal Renormalization*
- **Author(s)**: Elisabet Edvardsson, J Lukas K König, Marcus Stålhammar
- **Copyright**: Copyright © 2022 Elisabet Edvardsson, J Lukas K König, Marcus Stålhammar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06004 (`arXiv:2212.06004v2`); arXiv quant-ph (2022; updated 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- **Formalized source**: `main-IOP.tex` (`arXiv:2212.06004v2`), together with Figures 1–3 (`hatano_nelson.pdf`, `ThreeIPsBOIP.jpg`, `ThreeIPsGIP.jpg`).
- **Source statement clarifications**: Two local statement discrepancies in `main-IOP.tex` (Section 3.1, following Eq. (27), on spectral projector conjugation; and Section 3.4, Eq. (46), on unqualified solvability of the position-norm system) are paired with explicit counterexamples, adjusted formulations, and complete downstream formalizations documented in `## Formalization Notes`.
- **Figures 1–3**: Figure 1's hopping convention (`1 + γ` left, `1 - γ` right) matches `hatanoNelsonMatrix`; Figure 2's divergence among the three eigenvector normalizations is witnessed exactly at `N = 3`, `γ = 3 / 5` (`hatanoNelson_finThree_biorthogonalExpectation_separation`); and Figure 3's gauge invariance plus the `γ = 0` intercept `1` are proved for all `N` and `|γ| < 1` (`hatanoNelson_basisIndepMetric_invariant`, `hatanoNelson_gamma_zero_intercept`) rather than reproducing plotted numerical curves verbatim.

## Module Map

| Module | Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2212_06004` (`Papers/arxiv_2212_06004.lean`) | All | Root module re-exporting all nine components |
| `Papers.arxiv_2212_06004.BiorthogonalBasis` | §2, §2.1, §3.1 | `IsBiorthogonalPair`, `normalizeLeft`, `basisRight`, `basisLeft`, `sum_expansion`, `of_eigenvectors`, `exists_leftEigenvectors_of_distinct_eigenvalues` |
| `Papers.arxiv_2212_06004.Defs` | §2.1, §3.1, §3.2 | `spectralProjector`, `paperProjectorWrong`, `associatedVector`, `biorthogonalInner`, `transitionProb`, `metricTransitionProb`, `metricExpectation`, `biorthogonalExpectation`, `weightedGramOperator`, `basisIndepMetric`, `isStrictlyPositive_basisIndepMetric`, `metricAdjoint`, `IsMetricSelfAdjoint` |
| `Papers.arxiv_2212_06004.BiorthogonalAmbiguity` | §2.1–2.3 | `biorthogonalMatrix`, `biorthogonalInner_eq_metricAmended`, `transitionProb_mem_Icc`, `isHermitian_matrix_iff_isMetricSelfAdjoint`, `rescaledRight`, `rescaledLeft`, `biorthogonalInner_rescaled_eq`, `energyMeasProb_rescaled_eq`, `biorthogonalExpectation_rescaled_hamiltonian`, `ambiguity_separation_witness`, `biorthogonalExpectation_rescaled_eigenvector` |
| `Papers.arxiv_2212_06004.BasisIndependentMetric` | §3.1 | `eq_weightedGramOperator_of_orthogonal_right`, `isStrictlyPositive_weightedGramOperator_iff`, `weightedGramOperator_one_eq_biorthogonal`, `metricTransitionProb_mem_Icc`, `probAmplitude_expansion`, `spectralProjector_comp`, `hamiltonian_eq_sum_spectralProjector`, `erratum_L336_counterexample`, `basisIndepMetric_rescale`, `basisIndepMetric_eq_one_of_isSelfAdjoint`, `metricExpectation_basisIndepMetric_eigenvector` |
| `Papers.arxiv_2212_06004.MetricObservables` | §3.2, §4 | `conjIotaAlgEquiv`, `metricStateFunctional`, `isMetricSelfAdjoint_tfae`, `im_eigenvalue_eq_zero_of_isMetricSelfAdjoint`, `im_metricExpectation_eq_zero_of_isMetricSelfAdjoint`, `metricStateFunctional_cStar_properties`, `isMetricSelfAdjoint_iff_isHermitian_matrix`, `basisIndepMetric_apply_expansion`, `isMetricSelfAdjoint_basisIndepMetric_of_real_eigenvalues` |
| `Papers.arxiv_2212_06004.StateTransferAndPosition` | §3.3–3.4 | `transferEquiv`, `adjoint_symm_transferEquiv_left`, `basisIndepMetric_eq_pullbackMetric`, `transferUnitary`, `energyProb_transferEquiv_eq`, `transferConj`, `transferConj_hamiltonian`, `isMetricSelfAdjoint_transferConj_iff`, `metricExpectation_transferConj`, `normPres_eq_mulVec`, `exists_pos_weightedGram_preserving_diagonal_of_isUnit`, `no_weightedGram_preserving_all_inner_of_not_orthogonal`, `erratum_L467_norm_pres_counterexample` |
| `Papers.arxiv_2212_06004.HatanoNelson` | §2.2, §3.1 (Fig. 1) | `hatanoNelsonMatrix`, `hatanoNelsonOp`, `hatanoNelsonOp_adjoint`, `isSelfAdjoint_hatanoNelsonOp_iff`, `hnEigenvalue`, `hnRightVec`, `hnLeftVec`, `hatanoNelsonOp_hnRightVec`, `hatanoNelsonOp_adjoint_hnLeftVec`, `isBiorthogonalPair_hn`, `isMetricSelfAdjoint_hatanoNelsonOp` |
| `Papers.arxiv_2212_06004.HatanoNelsonNormalizations` | §2.2, §3.1 (Fig. 3) | `hnRightUnitR`, `hnRightUnitL`, `hnLeftUnitL`, `hnLeftUnitR`, `hnRandR`, `hnRandL`, `hatanoNelson_basisIndepMetric_invariant`, `hatanoNelson_gamma_zero_metric_eq_one`, `hatanoNelson_gamma_zero_intercept` |
| `Papers.arxiv_2212_06004.HatanoNelsonWitness` | §2.1–4 (Figs. 2–3) | `hatanoNelson_finThree_biorthogonalExpectation_separation`, `joint_nonvacuity_witness` |

## Upstream Carrier Reuse

This formalization builds directly on `Mathlib` and `PaperLib` inner-product and determinant infrastructure:
- `PaperLib.Analysis.InnerProductSpace.ExactSystem` (`InnerProductSpace.IsBiorthogonal`)
- `PaperLib.Analysis.InnerProductSpace.FiniteFrame` (`FiniteFrame.frameOp`, `FiniteFrame.isSymmetric_frameOp`)
- `PaperLib.Analysis.InnerProductSpace.MetricAmended` (`InnerProductSpace.MetricAmended`, `MetricAmended.conjIota`, `InnerProductSpace.pullbackMetric`, `MetricAmended.pullbackUnitary`, `ContinuousLinearMap.isStrictlyPositive_iff_isSymmetric_and_re_inner_nonneg_and_isUnit`)
- `PaperLib.LinearAlgebra.Determinant.UpperHessenberg` (`Matrix.tridiagonalMatrix`)

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2212_06004
```
