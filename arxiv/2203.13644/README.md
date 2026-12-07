# Formalization of Hickman–Wright (`arXiv:2203.13644v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Jonathan Hickman, James Wright, *"A non-archimedean variant of Littlewood--Paley theory for curves"*, `arXiv:2203.13644v1` ([https://arxiv.org/abs/2203.13644v1](https://arxiv.org/abs/2203.13644v1), 2022-03-25).

None.

## Source & Attribution

- **Title**: *A non-archimedean variant of Littlewood--Paley theory for curves*
- **Author(s)**: Jonathan Hickman, James Wright
- **Copyright**: Copyright © 2022 Jonathan Hickman, James Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.13644v1 (`arXiv:2203.13644v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder formalizes **Jonathan Hickman and James Wright**, *"A non-archimedean variant of Littlewood--Paley theory for curves"* (`arXiv:2203.13644v1`, submitted 2022-03-25).

All definitions, constructions, lemmas, propositions, theorems, and corollaries of the paper are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axiomatized theorems, and zero open-conjecture assumptions. All declarations live strictly inside `namespace Papers.arxiv_2203_13644`.

Main highlights:

1. **Square Function Estimate (Theorem 1.1, `square_function_estimate`)**: for a nonarchimedean local field `K` with `residueChar K > n ≥ 2`, `1 ≤ m ≤ n`, `α : ℕ`, a smooth unitary additive character `e : AddChar K ℂ` trivial on `𝒪[K]` and nontrivial on `π_K⁻¹ 𝒪[K]`, and `f : K → ℂ` integrable on `𝒪[K]`,
   $$\|Ef\|_{L^{2m}(B(x_0, q_K^{\alpha n}))} \le (m!)^{1/(2m)} \Big\|\Big(\sum_{I \in \mathcal{I}(q_K^{-\alpha})} |E_I f|^2\Big)^{1/2}\Big\|_{L^{2m}(B(x_0, q_K^{\alpha n}))},$$
   along with the explicit character construction (`exists_smoothUnitaryAddChar_padic`) and a `ℚ_[3]` witness (`square_function_estimate_witness_three`).
2. **Nonarchimedean Vinogradov Almost-Solution Rigidity (Proposition 1.2 & Corollary 1.3)**: `main_proposition` for arbitrary nonarchimedean local fields with `residueChar K > n ≥ 2`, `main_corollary_padic` for congruences in `ℤ` modulo `p ^ (n * a)` (`p > n ≥ 2`), and a `ℚ_[3]` non-vacuity witness (`main_corollary_padic_witness_three`).
3. **Sublevel Decomposition, Girard–Newton Bounds & Totally Ramified Extensions**: ultrametric Phong–Stein–Sturm sublevel decomposition (`splitMonicPoly_unitSublevel_eq_iUnion`, `splitMonicPoly_integerSublevel_eq_iUnion`), the self-referential radius identity (`pssRadius_eq_pssCluster_term`, `localPssRadius_eq_localPssCluster_term`), totally ramified degree-`d` Eisenstein extensions (`exists_totallyRamified_intermediateField`), bipartite superclusters (`Superclusters.lean`), and symmetric off-diagonal cancellation.
4. **Archimedean Appendix (Appendix A.1 & A.2)**: strong-separation Vitali lemma (`strong_separation_vitali`), archimedean matched Vitali covering lemma (`vitali_variant`), Kowalski–Wright two-sided sublevel inclusions (`iUnion_closedBall_pssRadius_subset_sublevel`, `sublevel_subset_iUnion_closedBall_pssRadius`), and archimedean Vinogradov rigidity (`archimedean_main_proposition`, `archimedean_main_real`, `archimedean_main_complex`, plus non-identity permutation witnesses over `ℝ` and `ℂ`).

## Module Map

- `Papers/arxiv-2203.13644.lean`: public entrypoint re-exporting all eight submodules.
- `Papers/arxiv-2203.13644/SublevelSets.lean`: split monic polynomials, Vieta expansion, Phong–Stein–Sturm radii/clusters, ultrametric sublevel decomposition, self-referential cluster formula, and Kowalski–Wright archimedean sublevel bounds.
- `Papers/arxiv-2203.13644/GirardNewton.lean`: Girard–Newton power-sum perturbation inequalities in ultrametric and archimedean normed fields, plus nonarchimedean local-field specializations.
- `Papers/arxiv-2203.13644/TotallyRamifiedExtension.lean`: Section 2.2 totally ramified degree-`d` extensions via `X^d - ϖ`, value-group radius rigidity in degree `n!`, and residue-field covering pigeonhole.
- `Papers/arxiv-2203.13644/Superclusters.lean`: coarse-scale bipartite supercluster decomposition and permutation extraction.
- `Papers/arxiv-2203.13644/MainProposition.lean`: Proposition 1.2 (`main_proposition`), Corollary 1.3 (`main_corollary_padic`), and `ℚ_[3]` witness.
- `Papers/arxiv-2203.13644/SquareFunction.lean`: moment-curve extension operator, `q_K ^ (-α)` ball decomposition, Córdoba–Fefferman off-diagonal orthogonality, Theorem 1.1 (`square_function_estimate`), `ℚ_[p]` character construction, and `ℚ_[3]` witness.
- `Papers/arxiv-2203.13644/ArchimedeanVitali.lean`: strong-separation Vitali lemma and matched archimedean Vitali covering variant (Appendix A.2).
- `Papers/arxiv-2203.13644/ArchimedeanMain.lean`: Appendix A.1 Vinogradov almost-solution rigidity over finite-dimensional normed `ℝ`-algebra fields, `ℝ` and `ℂ` specializations, and non-vacuity witnesses.

## Source Correspondence

| Source result (`paper.tex`) | Lean declaration (`Papers.arxiv_2203_13644`) | Module |
|:--- |:--- |:--- |
| Section 1.1, extension operator | `momentCurve`, `extensionOp` | `SquareFunction.lean` |
| Section 1.1, ball decomposition | `BallIndex`, `ballPiece`, `card_ballIndex`, `extensionOpBall`, `extensionOp_eq_sum_extensionOpBall` | `SquareFunction.lean` |
| Theorem 1.1 | `square_function_estimate`, `exists_smoothUnitaryAddChar_padic`, `square_function_estimate_witness_three` | `SquareFunction.lean` |
| Proposition 1.2 | `main_proposition` | `MainProposition.lean` |
| Corollary 1.3 | `main_corollary_padic`, `main_corollary_padic_witness_three` | `MainProposition.lean` |
| Section 2.2 (totally ramified `X^d - π_K`) | `exists_totallyRamified_intermediateField`, `normalizedAbsoluteValue_algebraMap_of_isTotallyRamified`, `exists_normalizedAbsoluteValue_eq_zpow` | `TotallyRamifiedExtension.lean` |
| Lemma 3.1 | `splitMonicPoly_unitSublevel_eq_iUnion`, `splitMonicPoly_sublevel_eq_iUnion_closedBall`, `splitMonicPoly_integerSublevel_eq_iUnion` | `SublevelSets.lean`, `GirardNewton.lean` |
| Remark 3.2 | `pssRadius_le_rpow_inv`, `pssRadius_le_one`, `localPssRadius_le_rpow_inv` | `SublevelSets.lean`, `GirardNewton.lean` |
| Lemma 3.3 | `pssCluster`, `pssRadius_eq_pssCluster_term`, `pssRadius_pow_mul_prod_eq`, `localPssRadius_eq_localPssCluster_term` | `SublevelSets.lean`, `GirardNewton.lean` |
| Section 3.2 Steps 1–2 | `esymm_norm_sub_le_of_psum_ultrametric`, `esymm_normalizedAbsoluteValue_sub_le_of_psum`, `splitMonicPoly_integerSublevel_eq_of_psum` | `GirardNewton.lean` |
| Section 3.2 Step 3 (superclusters) | `superclusterRel`, `Supercluster`, `superclusterU`, `superclusterV`, `exists_perm_of_supercluster_card_eq` | `Superclusters.lean` |
| Section 3.2 Steps 4–5 | `not_closedBall_subset_biUnion_ssubset`, `eq_of_closedBall_eq_of_mem_valueGroup`, `main_proposition` | `TotallyRamifiedExtension.lean`, `MainProposition.lean` |
| Section 4 (Córdoba–Fefferman orthogonality) | `cordoba_fefferman_orthogonality`, `square_function_estimate` | `SquareFunction.lean` |
| Appendix A.1, Proposition A.1 | `archimedean_main_proposition`, `archimedean_main_real`, `archimedean_main_complex`, `archimedean_main_witness_real`, `archimedean_main_witness_complex` | `ArchimedeanMain.lean` |
| Appendix A.1 Kowalski–Wright sublevel & dilation bounds | `iUnion_closedBall_pssRadius_subset_sublevel`, `sublevel_subset_iUnion_closedBall_pssRadius`, `rpow_inv_mul_pssRadius_le`, `pssRadius_mul_le`, `pssRadius_le_selfCluster_term`, `selfCluster_term_le_mul_pssRadius` | `SublevelSets.lean` |
| Appendix A.1 Archimedean Girard–Newton transfer | `esymm_norm_sub_le_of_psum`, `eval_splitMonicPoly_norm_sub_le_of_psum`, `closedBall_pssRadius_subset_iUnion_of_psum_normAlgebra` | `GirardNewton.lean` |
| Appendix A.2, Lemma A.2 | `vitaliVariantBound`, `vitali_variant` | `ArchimedeanVitali.lean` |
| Appendix A.2, Lemma A.4 | `strong_separation_vitali` | `ArchimedeanVitali.lean` |

## Verification

From the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2203_13644'
```
