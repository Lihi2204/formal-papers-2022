# Orthogonality for Biadjoints of Operators (`arXiv:2212.05109v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Taduri Srinivasa Siva Rama Krishna Rao,
*Orthogonality for biadjoints of operators* (`arXiv:2212.05109v1`).

## Source & Attribution

- **Title**: *Orthogonality for biadjoints of operators*
- **Author(s)**: Taduri Srinivasa Siva Rama Krishna Rao
- **Copyright**: Copyright © 2022 Taduri Srinivasa Siva Rama Krishna Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05109 (`arXiv:2212.05109v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Overview

All paper-specific declarations live strictly inside `namespace Papers.arxiv_2212_05109` and compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Statements are formulated over an arbitrary `[RCLike 𝕜]` (simultaneously covering $\mathbb{R}$ and $\mathbb{C}$) and general seminormed/normed spaces (omitting unneeded `[CompleteSpace]` and non-reflexivity hypotheses from theorems while verifying an explicit non-reflexive complete witness) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

| Module | Contents |
| :--- | :--- |
| `PaperLib/Analysis/Convex/JohannesenExtreme.lean` | Reusable Choquet slice separation (`Convex.choquet_slice_of_mem_extremePoints`) and Johannesen's extreme point theorem (`IsExtreme.exists_mem_extremePoints_of_diff_subset_iUnion`; Lima 1978, Theorem 5.8) |
| `Papers/arxiv_2212_05109/Defs.lean` | Birkhoff–James orthogonality (`x ⊥ y`, `x ⊥ Z`, `Z†`), distance characterization, Banach-space adjoints and biadjoints (`T*`, `T**`), annihilators (`Z⊥`, `Z⊥⊥`), `(Y / Z)* ≃ₗᵢ[𝕜] Z⊥`, `Y* / Z⊥ ≃ₗᵢ[𝕜] Z*`, `Z** ≃ₗᵢ[𝕜] Z⊥⊥`, `(Y / Z)** ≃ₗᵢ[𝕜] Y** / Z⊥⊥`, quotient distance identities, operator range submodules `ℒ(X, Z)` and `𝒦(X, Z)`, Gantmacher's theorem `T**(X**) ⊆ J_Y(Y)`, and `T**(X**) ⊆ J_Y(Z)` for `T ∈ 𝒦(X, Z)` with closed `Z` |
| `Papers/arxiv_2212_05109/MinimaxAndExtrema.lean` | Proposition 1 (parts 1–3), Remark 2 (compact-operator orthogonality, distance, and minimax), and Remark 3 (minimax from primal supremum) |
| `Papers/arxiv_2212_05109/ExtremalSolutions.lean` | Proposition 4 (existence of an extreme point in `X**_1` attaining both `‖T**‖` and `sup_{τ ∈ X**_1} d(T**(τ), Z⊥⊥)`) |
| `Papers/arxiv_2212_05109/WeakStarDensity.lean` | Weak*-operator closedness of `ℒ(X**, Z⊥⊥)`, projective tensor dual identifications (`ℒ(X, Y**) ≃ₗᵢ[𝕜] (X ⊗_π Y*)*` and `ℒ(X**, Z⊥⊥) ≃ₗᵢ[𝕜] (X** ⊗_π (Y* / Z⊥))*`), Lemma 5 in both weak*-operator and projective-tensor dual topologies, and weak*-operator closure `closure {T** : T ∈ ℒ(X, Z)} = ℒ(X**, Z⊥⊥)` |
| `Papers/arxiv_2212_05109/MainTheorem.lean` | Extremal norm attainment for compact operators (Harmand–Werner–Werner p. 226), quotient lifting via contractive projections, Remark 7 (compact quotient generalization, `ran(P) ⊆ Z†`, and compact-operator counterpart), Theorem 6 (main theorem and `T** ⊥ ℒ(X**, Z⊥⊥)`), and concrete finite-dimensional and non-reflexive Banach-space witnesses |
| `Papers/arxiv_2212_05109.lean` | Root entry point re-exporting all paper submodules |

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Statement | Lean Declaration |
| :--- | :--- | :--- |
| Section 1 (`lines 77–81, 104`) | $y \perp Z$, $Z^\dagger$, and $y \perp Z \iff d(y, Z) = \|y\|$ | `BirkhoffJamesOrthogonal`, `BirkhoffJamesOrthogonalSubspace`, `birkhoffJamesOrthogonalComplement`, `birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm` |
| Section 1 (`lines 81, 168, 180`) | $(Y/Z)^* \simeq Z^\bot$, $Y^*/Z^\bot \simeq Z^*$, $Z^{**} \simeq Z^{\bot\bot}$, $(Y/Z)^{**} \simeq Y^{**}/Z^{\bot\bot}$, $d(\eta, Z^{\bot\bot}) = \|\pi^{**}(\eta)\|$, $d(y, Z) = d(J_Y y, Z^{\bot\bot})$ | `quotientStrongDualEquivAnnihilator`, `strongDualQuotientAnnihilatorEquiv`, `bidualSubmoduleEquivBidualAnnihilator`, `bidualQuotientEquivQuotientBidualAnnihilator`, `isometry_dualMap_mkQL`, `range_dualMap_mkQL`, `infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL`, `infDist_inclusionInDoubleDual_bidualAnnihilator` |
| Section 1 (`line 81`) | $T \in \mathcal{L}(X, Z) \implies T^{**}(X^{**}) \subseteq Z^{\bot\bot}$; $T \in \mathcal{K}(X, Z) \implies T^{**}(X^{**}) \subseteq J_Y(Z) \subseteq J_Y(Y)$ | `biadjoint_mem_bidualAnnihilator`, `biadjoint_mem_range_inclusionInDoubleDual_of_isCompactOperator`, `biadjoint_mem_inclusionInDoubleDual_image_of_compactRangeSubmodule` |
| Section 1 (`lines 85–87`) | $\mathcal{L}(X^{**}, Z^{\bot\bot})$ is weak*-operator closed in $\mathcal{L}(X^{**}, Y^{**})$ and is the smallest such subspace containing $\{T^{**} : T \in \mathcal{L}(X, Z)\}$ | `isClosed_rangeSubmodule_bidualAnnihilator_weakStarOperator`, `closure_biadjointImage_weakStarOperator_eq`, `rangeSubmodule_bidualAnnihilator_le_of_isClosed_weakStarOperator` |
| Section 2, Proposition 1(1) (`lines 106–111`) | $\|T\| = \|T^{**}\| = \|T^{**}(\Lambda)\|$ and $T^{**}(\Lambda) \perp Z^{\bot\bot}$ imply $T^{**} \perp \mathcal{L}(X^{**}, Z^{\bot\bot})$ and $T \perp \mathcal{L}(X, Z)$ | `proposition_1_orthogonality` |
| Section 2, Proposition 1(2) (`lines 112–113`) | $\|T\| = \|T^{**}\| = d(T, \mathcal{L}(X, Z)) = d(T^{**}, \mathcal{L}(X^{**}, Z^{\bot\bot}))$ | `proposition_1_distance` |
| Section 2, Proposition 1(3) (`lines 114–115`) | $d(T^{**}, \mathcal{L}(X^{**}, Z^{\bot\bot})) = \sup_{\tau \in X^{**}_1} d(T^{**}(\tau), Z^{\bot\bot}) = d(T^{**}(\Lambda), Z^{\bot\bot})$ | `proposition_1_minimax` |
| Section 2, Remark 2 (`lines 136–140`) | Compact-operator counterparts for $\mathcal{K}(X, Z)$, $\mathcal{K}(X^{**}, Z^{\bot\bot})$, and $T^{**}(\Lambda) = J_Y y_0$ with $y_0 \perp Z$ | `remark_2_compact_orthogonality`, `remark_2_compact_distance`, `remark_2_compact_minimax` |
| Section 2, Remark 3 (`lines 141–146`) | $d(T, \mathcal{L}(X, Z)) = \sup_{x \in X_1} d(T x, Z) \implies d(T^{**}, \mathcal{L}(X^{**}, Z^{\bot\bot})) = \sup_{\tau \in X^{**}_1} d(T^{**}(\tau), Z^{\bot\bot})$ | `remark_3_minimax_of_primal_sup` |
| Section 2, Proposition 4 (`lines 154–171`) | Existence of an extreme point $\Lambda_0 \in \mathrm{ext}(X^{**}_1)$ attaining both $\|T^{**}\|$ and $\sup_{\tau \in X^{**}_1} d(T^{**}(\tau), Z^{\bot\bot})$ | `proposition_4_exists_extremePoint` |
| Section 2, Lemma 5 (`lines 172–179`) | $\mathcal{L}(X, Y^{**}) \simeq (X \otimes_\pi Y^*)^*$, $\mathcal{L}(X^{**}, Z^{\bot\bot}) \simeq (X^{**} \otimes_\pi Y^*/Z^\bot)^*$, and weak*-density of $\{T^{**} : T \in \mathcal{L}(X, Z)\}$ | `clmBidualEquivProjectiveTensorDual`, `bidualRangeEquivProjectiveTensorDual`, `elementaryTensorFunctional_eq_zero_of_forall_biadjoint_eq_zero`, `lemma_5_dense_weakStarOperator`, `lemma_5_dense_weakDual_projectiveTensor` |
| Section 2 (`line 186`, HWW p. 226) | For compact $K : X \toL[\mathbb{K}] W$, existence of $\Lambda \in \mathrm{ext}(X^{**}_1)$ and $w^* \in \mathrm{ext}(W^*_1)$ with $\|K\| = \|K^{**}(\Lambda)(w^*)\|$ | `exists_extremePoints_bidual_norm_eq_of_isCompactOperator` |
| Abstract & Section 2, Theorem 6 (`lines 64, 184–195`) | Main theorem for closed finite-codimensional $Z = \ker P$ with contractive projection $P$, including $T^{**} \perp \mathcal{L}(X^{**}, Z^{\bot\bot})$ | `theorem_6_main`, `theorem_6_biadjoint_orthogonality` |
| Section 2, Remark 7 (`lines 196–198`) | Generalization to $\pi \circ T$ compact, $\mathrm{ran}(P) \subseteq Z^\dagger$, and compact-operator minimax counterpart | `remark_7_main_compact_quotient`, `remark_7_biadjoint_orthogonality`, `remark_7_range_contractive_proj_subset_orthComplement`, `remark_7_compact_operators` |
| Verification (`MainTheorem.lean`) | Concrete intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)` and non-reflexive `BoundedContinuousFunction ℕ ℝ` | `witness_theorem_6_nonvacuous`, `witness_theorem_6_nonreflexive_banach` |

## Formalization Notes

All compiled proposition, lemma, and theorem statements in `main.tex` (`arXiv:2212.05109v1`) hold verbatim and are formalized without conditional wrappers. Three minor typographical/notational slips inside proofs and remarks of `main.tex` were resolved cleanly in Lean:

1. **Omitted biadjoint `T**` inside quotient norm (`main.tex:168`, `arXiv:2212.05109v1`)**: `main.tex:168` writes $d(T^{**}(\tau), Z^{\bot\bot}) = \|\pi^{**}(\tau)\|$ for $\tau \in X^{**}$, whereas $\pi^{**} : Y^{**} \to (Y/Z)^{**}$ has domain $Y^{**}$ and acts on $T^{**}(\tau) \in Y^{**}$. Formalized as $d(\eta, Z^{\bot\bot}) = \|\pi^{**}(\eta)\|$ for arbitrary $\eta \in Y^{**}$ in `infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL` and applied to $\eta = T^{**}(\tau)$ in `proposition_4_exists_extremePoint`.
2. **Rank-one adjoint and quotient notation in Lemma 5 (`main.tex:172–177`, `arXiv:2212.05109v1`)**: `main.tex:172, 177` identifies $Y^* / Z^\bot$ with $Z^*$ via $\pi : Y^* \to Y^* / Z^\bot$ and writes $T^* = z \otimes x^*$ with $\Lambda(T^*(\pi(y^*))) = 0 = \Lambda(x^*)$ for the rank-one operator $T(x) = x^*(x) z \in \mathcal{L}(X, Z)$ whose adjoint satisfies $T^*(y^*) = y^*(z) x^*$. Formalized directly via the quotient `StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z` and `rankOneOperator` (`biadjoint_rankOneOperator_apply`, `elementaryTensorFunctional_eq_zero_of_forall_biadjoint_eq_zero`).
3. **Domain typo in Remark 7 (`main.tex:197`, `arXiv:2212.05109v1`)**: `main.tex:197` states $\|(x - P(x)) - P(y)\| \ge \|P(y)\|$ for all $x, y \in X$, whereas the contractive projection $P$ has domain and codomain $Y$. Formalized for all $x, y \in Y$ in `remark_7_range_contractive_proj_subset_orthComplement`.
