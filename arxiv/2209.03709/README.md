# Lean 4 Formalization of `arXiv:2209.03709v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *All eigenvalues of the power hypergraph and signed subgraphs of a graph*
- **Author(s)**: Lixiang Chen, Edwin R. van Dam, Changjiang Bu
- **Copyright**: Copyright © 2023 Lixiang Chen, Edwin R. van Dam, Changjiang Bu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03709 (`arXiv:2209.03709v2`); DOI: https://doi.org/10.1016/j.laa.2023.07.012
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

Note on paper-internal refutation: Statement  (Section 1, `powergraphsignedR.tex` lines 126–130, quoted from Cardoso–Hoppen–Trevisan 2020) is explicitly identified as incorrect by the authors and refuted in Section 3.1 (lines 261–263). It is formalized as `Papers.arxiv_2209_03709.CardosoHoppenTrevisanClaim` and disproved on `K₄^{(3)}` in [`Counterexample.lean`](Papers/arxiv_2209_03709/Counterexample.lean).

## Scope

- **Source TeX**: `powergraphsignedR.tex` (`arXiv:2209.03709v2`)
- **Status**: Complete and unconditional under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero conditional conjecture hypotheses.

## Mathematical Overview

This formalization proves under standard Lean axioms that for every finite simple graph `G` and uniformity `k ≥ 3`, a complex number `λ` is a complex adjacency tensor eigenvalue of the `k`-power hypergraph `G^{(k)}` if and only if there exists a signed subgraph `(H, π)` of `G` (required to be induced when `k = 3`) admitting a complex (equivalently, real) adjacency eigenvalue `β` such that `β^2 = λ^k`.

It formalizes the `v2` forward eigenvector construction in Lemma  (choosing `γ^2 = λ` and assuming `γ^k = β` without loss of generality by passing from `(H, π)` with eigenvalue `β` to `(H, -π)` with eigenvalue `-β` when needed), the refutation of the unsigned-subgraph claim of Cardoso–Hoppen–Trevisan (2020) on `K₄^{(3)}` via the signed complete graph `K₄⁻` (eigenvalue `√5`, yielding hypergraph eigenvalue `5^{1/3}`), the Zhou–Sun–Wang–Bu (2014) lifting corollaries and spectral reality/nonnegativity of `λ^k`, the Section 1 square-root and sign-negation remark (including a `K₃` witness for `λ = 4^{1/3}` where no single induced signed subgraph realizes both `2` and `-2`), and sharpness of dropping `H.IsInduced` for `k ≥ 4` on `K₃^{(4)}`.

## Module Inventory

### Shared Combinatorial & Spectral Modules (`PaperLib/` and `TauCeti/`)

| Module | Summary |
|:--- |:--- |
| `PaperLib/Combinatorics/Hypergraph/ComplexSpectrum.lean` | Complex adjacency contractions (`Hypergraph.contract_toComplex_adjTensor_apply`), universal `0` eigenvalue for `r ≥ 3`, and spanning hypergraph isomorphism invariance |
| `PaperLib/Combinatorics/Hypergraph/PowerHypergraph.lean` | `SimpleGraph.powerHypergraph`, size and `k`-uniformity, graph-isomorphism invariance, two-block eigenpair equations `SimpleGraph.powerHypergraph_isEigenvector_iff`, and `K₂^{(3)}` witnesses |
| `PaperLib/Combinatorics/SignedGraph/Simple.lean` | `SimpleGraph.SignedGraph`, `SimpleGraph.toAllPos`, `edgeSign`, `ext_edgeSign`, `adjMatrix`, `isSymm_adjMatrix`, `adjMatrix_neg`, `map_adjMatrix`, `charpoly_eq_charpoly`, and `spectrumMultiset` |
| `PaperLib/LinearAlgebra/NonnegativeTensor/Basic.lean` | `Hypermatrix.IsEigenvector`, `Hypermatrix.IsEigenvalue`, and `Hypermatrix.toComplex` |
| `TauCeti/LinearAlgebra/Eigenspace/Matrix.lean` | `Matrix.mem_spectrum_iff_exists_mulVec_eq_smul` |

### Paper Formalization (`Papers/arxiv_2209_03709/`, `namespace Papers.arxiv_2209_03709`)

| File | Main Contents |
|:--- |:--- |
| `Papers/arxiv_2209_03709/SignedAdj.lean` | Signed subgraph restriction `signedSubgraph`, edge-sign extension `exists_extend_sign`, sign-negation symmetries (`signedSubgraph_neg`, `isMatrixEigenvector_neg_signedGraph_iff`, `isMatrixEigenvalue_neg_signedGraph_iff`), `finsum`-based `IsMatrixEigenvector`/`IsMatrixEigenvalue`, spectral bridges, and Hermitian reality `isReal_of_isMatrixEigenvalue_signedGraph` |
| `Papers/arxiv_2209_03709/Forward.lean` | `v2` eigenvector ansatz `signedForwardVec` and forward eigenpair/eigenvalue theorems (`signedForwardVec_isEigenvector`, `exists_signedForwardVec_isEigenvector`, `isEigenvalue_powerHypergraph_of_signedSubgraph`) |
| `Papers/arxiv_2209_03709/Counterexample.lean` | Signed graph `k4Minus` (`√5`), `5^{1/3}` eigenvalue of `K₄^{(3)}`, complete-graph integrality, `CardosoHoppenTrevisanClaim`, and refutations (`not_cardosoHoppenTrevisanClaim_top_fin_four_three`, `not_forall_cardosoHoppenTrevisanClaim`) |
| `Papers/arxiv_2209_03709/MainTheorem.lean` | Backward direction (`pow_auxProd_sub_eq_zero_of_isEigenvector`, `exists_signedSubgraph_isEigenvalue_of_powerHypergraph_ne_zero`), main equivalences (`isEigenvalue_powerHypergraph_iff`, `_cases`, `_real`, `_globalSign`, `exists_signedSubgraph_isEigenvalue_eq_of_sq_eq`), Zhou–Sun–Wang–Bu corollaries, `K₃` sign-negation separation, and `K₃^{(4)}` `H.IsInduced` sharpness witness |
| `Papers/arxiv_2209_03709.lean` | Root paper module exporting `SignedAdj`, `Forward`, `Counterexample`, and `MainTheorem` |

## Source Correspondence

| Source Reference (`powergraphsignedR.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Zhou–Sun–Wang–Bu (`\cite[Thm.~16]{Zhou2014Some}`, line 120) | `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_simpleGraph`, `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_subgraph` |
| Statement  (lines 126–130) | `Papers.arxiv_2209_03709.CardosoHoppenTrevisanClaim` |
| Signed graphs, `A(G_\pi)`, signed subgraphs, eigenvalues (lines 137–150) | `SimpleGraph.SignedGraph`, `SimpleGraph.SignedGraph.adjMatrix`, `Papers.arxiv_2209_03709.signedSubgraph`, `Papers.arxiv_2209_03709.exists_extend_sign`, `Papers.arxiv_2209_03709.IsMatrixEigenvalue` |
| Theorem  (lines 151–156) | `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff`, `_cases`, `_real`, `_globalSign` |
| Square-root and sign-negation remark (line 159) | `Papers.arxiv_2209_03709.isMatrixEigenvalue_neg_signedGraph_iff`, `Papers.arxiv_2209_03709.exists_signedSubgraph_isEigenvalue_eq_of_sq_eq`, `Papers.arxiv_2209_03709.isMatrixEigenvalue_toAllPos_top_fin_three_two`, `Papers.arxiv_2209_03709.isMatrixEigenvalue_neg_toAllPos_top_fin_three_neg_two`, `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_three_three_cbrt_four`, `Papers.arxiv_2209_03709.not_exists_induced_signedSubgraph_both_two_and_neg_two_fin_three` |
| Eigenpair system `\eqref{shizi1}`–`\eqref{shizi2}` (lines 193–201) | `SimpleGraph.powerHypergraph_isEigenvector_iff` |
| Universal `0` eigenvalue (`\cite{Qi2014Heigenvalue}`, line 271) | `Hypergraph.zero_isEigenvalue_toComplex_adjTensor` |
| Lemma  & `v2` construction/odd-`k` remark (lines 216–259) | `Papers.arxiv_2209_03709.signedForwardVec`, `Papers.arxiv_2209_03709.signedForwardVec_isEigenvector`, `Papers.arxiv_2209_03709.exists_signedForwardVec_isEigenvector`, `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_signedSubgraph` |
| `K₄` counterexample (, lines 261–263) | `Papers.arxiv_2209_03709.k4Minus`, `Papers.arxiv_2209_03709.isEigenvalue_k4Minus_sqrt_five`, `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_four_three_cbrt_five`, `Papers.arxiv_2209_03709.not_cardosoHoppenTrevisanClaim_top_fin_four_three` |
| Backward proof `\eqref{signing}`–`\eqref{eigenequation}` (lines 270–305) | `Papers.arxiv_2209_03709.exists_inl_ne_zero_of_powerHypergraph_isEigenvector`, `Papers.arxiv_2209_03709.pow_auxProd_sub_eq_zero_of_isEigenvector`, `Papers.arxiv_2209_03709.exists_signedSubgraph_isEigenvalue_of_powerHypergraph_ne_zero` |
| Reality of `λ^k` and `k ≥ 4` non-induced sharpness | `Papers.arxiv_2209_03709.lam_pow_im_eq_zero_and_re_nonneg_of_isEigenvalue_powerHypergraph`, `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_three_four_fourth_root_two`, `Papers.arxiv_2209_03709.not_exists_induced_signedSubgraph_top_fin_three_sq_eq_two` |

## Verification

```bash
lake build
lake exe runLinter --no-build \
  'Papers.arxiv_2209_03709.SignedAdj' \
  'Papers.arxiv_2209_03709.Forward' \
  'Papers.arxiv_2209_03709.Counterexample' \
  'Papers.arxiv_2209_03709.MainTheorem'
lake env .lake/build/bin/module-system \
  'Papers.arxiv_2209_03709.SignedAdj' \
  'Papers.arxiv_2209_03709.Forward' \
  'Papers.arxiv_2209_03709.Counterexample' \
  'Papers.arxiv_2209_03709.MainTheorem'
```
