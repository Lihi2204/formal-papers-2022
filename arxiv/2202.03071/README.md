# Distributionally Robust Fair Principal Components via Geodesic Descents

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Hieu Vu, Toan Tran, Man-Chung Yue, and Viet Anh Nguyen, *Distributionally Robust Fair Principal Components via Geodesic Descents* (`arXiv:2202.03071v1`).

## Formalization Notes

This document records mathematical statement discrepancies and formalization adjustments identified in Hieu Vu, Toan Tran, Man-Chung Yue, and Viet Anh Nguyen, *Distributionally Robust Fair Principal Components via Geodesic Descents* (`arXiv:2202.03071v1`, `iclr2022_conference.tex`), together with the corresponding Lean 4 counterexamples and amended statements in `Papers/arxiv_2202_03071/`.

### 1. Converse of Proposition 2.2 (`prop:impossibility`, `iclr2022_conference.tex:135-137`)

- **Source statement**: Proposition 2.2 (`prop:impossibility`) asserts that for any joint distribution $\mathbb{Q}$ of $(X, A)$ on $\mathbb{R}^d \times \{0, 1\}$ and $S = \mathbb{E}_{\mathbb{Q}}[X X^\top \mid A = 0] - \mathbb{E}_{\mathbb{Q}}[X X^\top \mid A = 1]$, there exists a fair projection matrix $V \in \mathrm{St}(d, k)$ relative to $\mathbb{Q}$ if and only if $\mathrm{rank}(S) \le k$.
- **Note**: The forward ("if") implication $\mathrm{rank}(S) \le k \implies \exists V \in \mathrm{St}(d, k),\ \mathrm{IsFairProjection}(\mathbb{Q}, V)$ holds (`Papers.arxiv_2202_03071.exists_isFairProjection_of_rank_le`), whereas the converse ("only if") implication does not hold when $S$ is indefinite. In the proof (`iclr2022_conference.tex:480-494`), the fairness condition reduces to $\langle I_d - V V^\top, S \rangle = \langle U U^\top, S \rangle = \mathrm{tr}(U^\top S U) = 0$ for an orthonormal complement $U \in \mathrm{St}(d, d - k)$, which does not imply $S U = 0$ unless $S$ is positive or negative semidefinite.
- **Counterexample (`Papers/arxiv_2202_03071/Impossibility.lean`)**: `Papers.arxiv_2202_03071.impossibility_converse_counterexample` constructs an explicit probability measure $\mathbb{Q}$ on $\mathbb{R}^2 \times \{0, 1\}$ ($d = 2$, $k = 1$) with positive subgroup probabilities and second-moment difference $S = \mathrm{diag}(1, -1)$ of rank $2 > 1$, for which $V = [1/\sqrt{2};\, 1/\sqrt{2}] \in \mathrm{St}(2, 1)$ satisfies $\mathrm{IsFairProjection}(\mathbb{Q}, V)$.
- **Amended characterization (`Papers/arxiv_2202_03071/Impossibility.lean`)**: `Papers.arxiv_2202_03071.exists_isFairProjection_iff_eigenvalues_sum_bounds` establishes the sharp necessary and sufficient condition for $k \le d$: writing $\sigma_1(S) \ge \cdots \ge \sigma_d(S)$ for the eigenvalues of $S$ in nonincreasing order, a fair projection $V \in \mathrm{St}(d, k)$ exists if and only if
  $$\sum_{j=1}^{d-k} \sigma_{k+j}(S) \le 0 \le \sum_{j=1}^{d-k} \sigma_j(S).$$

### 2. Omitted Baseline Term in Theorem 7.2 (`thm:refor-gen`, `iclr2022_conference.tex:683`)

- **Source statement**: In Appendix B, Theorem 7.2 (`thm:refor-gen`, `iclr2022_conference.tex:675-694`) states in an unnumbered displayed equation (line 683) that the non-binary generalized distributionally robust fair PCA inner supremum is equal to
  $$\max_{a \neq a'} \left\{ \sum_{b \in \mathcal{A}} 2 c_{a,a',b} \sqrt{\varepsilon_b \langle I_d - V V^\top, \widehat{M}_b \rangle} + \lambda \langle I_d - V V^\top, \widehat{M}_a - \widehat{M}_{a'} \rangle + \lambda (\varepsilon_a - \varepsilon_{a'}) \right\}.$$
- **Note**: The derivation on line 704 of the proof yields
  $$\max_{a \neq a'} \left\{ \sum_{b \in \mathcal{A}} \widehat{p}_b \bigl(\langle I_d - V V^\top, \widehat{M}_b \rangle + \varepsilon_b\bigr) + \sum_{b \in \mathcal{A}} 2 c_{a,a',b} \sqrt{\varepsilon_b \langle I_d - V V^\top, \widehat{M}_b \rangle} + \lambda \bigl(\langle I_d - V V^\top, \widehat{M}_a - \widehat{M}_{a'} \rangle + \varepsilon_a - \varepsilon_{a'}\bigr) \right\}.$$
  While the first sum $\sum_{b \in \mathcal{A}} \widehat{p}_b (\langle I_d - V V^\top, \widehat{M}_b \rangle + \varepsilon_b)$ is independent of the inner index pair $(a, a')$, it depends on the projection matrix $V$ and cannot be omitted from the objective value.
- **Counterexample (`Papers/arxiv_2202_03071/Reformulation.lean`)**: `Papers.arxiv_2202_03071.genReformulation_paper_eq_14_counterexample` exhibits an explicit `Fin 2` instance ($d = 2$, $k = 1$, $\lambda = 0$, $\varepsilon = 0$) where `genDroInnerVal` evaluates to $1$ while the literal unnumbered display in Theorem 7.2 (`genPaperEq14Obj`) evaluates to $0$.
- **Amended reformulation (`Papers/arxiv_2202_03071/Reformulation.lean`)**: `Papers.arxiv_2202_03071.genReformulation_eq` proves the exact identity `genDroInnerVal Phat eps lam V = genReparamObj ... V` with the baseline sum $\sum_{b \in \mathcal{A}} \widehat{p}_b (\langle I_d - V V^\top, \widehat{M}_b \rangle + \varepsilon_b)$ restored.

### 3. Adjustments in Lemma 6.1 (`lem:Lip_constants`, Appendix A.3) and Lemma 4.2 (`lem:F_Lip`, Section 4.4)

- **Matrix dimensions in Lemma 6.1 (`lem:Lip_constants`, `iclr2022_conference.tex:607`)**: The statement of Lemma 6.1 writes $M \in \mathbb{R}^{(d-k)\times(d-k)}$ where $U \in \mathcal{M} \subset \mathbb{R}^{d\times(d-k)}$; the proof (lines 617–635) and Lemma 4.2 apply the inequalities to $M \in \mathbb{R}^{d\times d}$ (`Papers.arxiv_2202_03071.abs_inner_mul_transpose_sub_le` and `Papers.arxiv_2202_03071.abs_sqrt_inner_mul_transpose_sub_le` in `Papers/arxiv_2202_03071/Subgradient.lean`).
- **Combination of the three branch Lipschitz bounds in Lemma 4.2 (`lem:F_Lip`, `iclr2022_conference.tex:644`)**: Each branch objective $F_a(U)$ (`complementSubObj`) is the sum of two square-root terms and one trace term, each individually bounded via Lemma 6.1 by $L \|U - U'\|_F$ where $L = \text{complementLipConst}$ (`eq:Lip_constant`). Line 644 takes the maximum rather than the sum of those three bounds; summing the three contributions gives the Lipschitz constant $3L$ on $\mathrm{St}(d, d - k)$ (`Papers.arxiv_2202_03071.complementObj_lipschitzOnWith` and `Papers.arxiv_2202_03071.norm_euclideanSubgrad_le` in `Papers/arxiv_2202_03071/Subgradient.lean`), while the orthogonal projection onto the Stiefel tangent space yields the sharper Riemannian subgradient norm bound $2L$ (`Papers.arxiv_2202_03071.norm_riemannianSubgrad_le`). On `d = 2, k = 1` with $M_b = I_2$, $\varepsilon_b = 1$, $p_b = 1/2$, and $\lambda = 0$, `Papers.arxiv_2202_03071.euclideanSubgrad_norm_complementLipConst_counterexample` (`Papers/arxiv_2202_03071/Convergence.lean`) explicitly shows that the Euclidean subgradient norm $\|\nabla F(U)\|_F = 4$ strictly exceeds $L = 2$.

### 4. Convergence Guarantee Adjustments in Theorem 4.3 (`thm:convergence`, Section 4.4)

- **Propagation of $L_{\mathrm{eff}} = 3L$ and stepsize parameter $\mu = 1 / (4 L_{\mathrm{eff}})$**: Because Lemma 4.2 yields the global Lipschitz and Euclidean subgradient norm bound $L_{\mathrm{eff}} = 3 \cdot \text{complementLipConst}$ (whereas $L = \text{complementLipConst}$ fails as a Euclidean subgradient norm bound by `euclideanSubgrad_norm_complementLipConst_counterexample`), Theorem 4.3 (`Papers.arxiv_2202_03071.rgd_convergence_of_hasStiefelRetractionBounds`, `rgd_convergence_polar`, and `rgd_convergence_qr` in `Papers/arxiv_2202_03071/Convergence.lean`) uses $L_{\mathrm{eff}} = 3 L$ and $\mu = 1 / (4 L_{\mathrm{eff}})$ in place of $L$ and $\mu = 1 / (4 L)$.
- **Retraction-dependent constants (polar vs. QR)**: The general bound `rgd_convergence_of_hasStiefelRetractionBounds` is parameterized by any Stiefel retraction with Boumal-type bounds $(k_1, k_2)$, giving numerator constant $2 k_2^2 L_{\mathrm{eff}}^4 + 2 k_1^2 L_{\mathrm{eff}}^3$. Instantiating with the polar retraction `polarRetraction` ($(k_1, k_2) = (1, 1)$) gives the exact paper-form constant $2 L_{\mathrm{eff}}^3 (L_{\mathrm{eff}} + 1)$ (`rgd_convergence_polar`), whereas instantiating with the thin QR retraction `qrRetraction` ($(k_1, k_2) = (2, 4)$) gives $32 L_{\mathrm{eff}}^4 + 8 L_{\mathrm{eff}}^3$ (`rgd_convergence_qr`).
- **Convex-regime restriction $0 \le \lambda \le p_b$ and $M_b \succ 0$**: Consistent with the convexity assumption stated in Section 4.1 (`iclr2022_conference.tex:293-294`), the Lean formalization of Theorem 4.3 explicitly assumes $0 \le \lambda \le p_b$ for $b \in \{0, 1\}$ and $M_b \succ 0$ (`PosDef (M b)`), which ensures convexity of $F$ on $\mathbb{R}^{d \times (d-k)}$ and strict positivity of $\langle U U^\top, M_b \rangle$ on $\mathrm{St}(d, d - k)$.

## Source & Attribution

- **Title**: Distributionally Robust Fair Principal Components via Geodesic Descents
- **Authors**: Hieu Vu, Toan Tran, Man-Chung Yue, Viet Anh Nguyen
- **Retained Copyright**: Copyright © 2022 the author(s), retained under CC BY 4.0.
- **Source**: <https://arxiv.org/abs/2202.03071> (`arXiv:2202.03071v1`, submitted 2022-02-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legalcode URL <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind; see Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode#s5>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2202_03071/*.lean`) and the accompanying documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2202.03071v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2202_03071` and build on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **`Papers/arxiv_2202_03071/Defs.lean`**: Quadratic reconstruction error $\ell(V, x) = \|x - V V^\top x\|_2^2$, complementary projection $I_d - V V^\top$, subgroup marginal weights and conditional distributions, mixture joint measures, fair projection predicate (`def:fair-PCA`), binary and generalized pairwise unfairness (`def:gen-unfair`), fairness-aware PCA objective, Bures–Wasserstein divergence (`def:Wasserstein`), moment-based Wasserstein ambiguity set, distributionally robust inner objectives, Gelbrich projection inequality, and nominal PCA recovery at $\lambda = 0, \varepsilon = 0$.
- **`Papers/arxiv_2202_03071/Impossibility.lean`**: Orthogonal complements on the real Stiefel manifold $\mathrm{St}(d, k)$, Frobenius trace characterization of fair projections via subgroup second-moment differences, sufficiency of $\mathrm{rank}(S) \le k$ (`prop:impossibility`), an explicit $\mathbb{R}^2$ counterexample to the converse of Proposition 2.2, and the sharp necessary and sufficient spectral condition in terms of the sums of the $d - k$ smallest and $d - k$ largest eigenvalues of $S$.
- **`Papers/arxiv_2202_03071/Reformulation.lean`**: Closed-form evaluation of the single-subgroup Bures–Wasserstein worst-case reconstruction error (`prop:Wass-refor`), closed-form finite-dimensional minimax reformulation for binary sensitive attributes (`thm:Wass-refor`), an explicit `Fin 2` counterexample showing that the literal unnumbered display in Theorem 7.2 omits a $V$-dependent baseline sum, and the repaired reformulation for non-binary sensitive attributes (`thm:refor-gen`).
- **`Papers/arxiv_2202_03071/Subgradient.lean`**: Reparametrization of the binary DRO objective onto the complement Stiefel manifold $\mathrm{St}(d, d - k)$, active-branch Euclidean and Riemannian subgradients (`lem:Riemannian_subgradient`), Stiefel curvature-subgradient inequality, matrix trace and square-root Lipschitz bounds (`lem:Lip_constants`), explicit Lipschitz constant (`eq:Lip_constant`), global Lipschitz continuity (`lem:F_Lip`), and Frobenius norm bounds on the Euclidean and Riemannian subgradients.
- **`Papers/arxiv_2202_03071/Convergence.lean`**: Retraction-based Riemannian subgradient descent (`alg:RGD-U`) and $O(\tau^{-1/4})$ Moreau-envelope stationarity convergence guarantees (`thm:convergence`, Theorem 4.3) instantiated for the polar retraction, thin QR retraction, and general bounded Stiefel retractions, a counterexample showing $\|\nabla F(U)\|_F$ can exceed `complementLipConst`, and a `Fin 3 × Fin 2` joint non-vacuity witness.

## Source Correspondence

| Paper Item (`arXiv:2202.03071v1`) | Lean Module | Key Lean Declarations (`Papers.arxiv_2202_03071.*`) |
| --- | --- | --- |
| Quadratic reconstruction error & PCA (Sec. 2.1, Eqs. (1)–(2)) | `Defs.lean` | `reconstructionError`, `complProj`, `integral_reconstructionError_eq_inner_secondMoment` |
| Definition 2.1 (`def:fair-PCA`, Fair projection, Sec. 2.2) | `Defs.lean` | `IsFairProjection`, `isFairProjection_iff` |
| Proposition 2.2 (`prop:impossibility`, Feasibility & impossibility, Sec. 2.2 & App. A.1) | `Impossibility.lean` | `isFairProjection_iff_inner_secondMoment_diff`, `exists_isFairProjection_of_rank_le`, `impossibility_converse_counterexample`, `exists_isFairProjection_iff_eigenvalues_sum_bounds` |
| Binary unfairness & fairness-aware PCA (Sec. 2.2, Eq. (3)) | `Defs.lean` | `unfairness`, `fairPCAObj`, `fairPCAObj_jointMeasure` |
| Distributionally robust fair PCA objective (Sec. 3, Eq. (4)) | `Defs.lean` | `droInnerVal` |
| Definition 3.1 (`def:Wasserstein`, Wasserstein-type divergence, Sec. 3.1) | `Defs.lean` | `wassersteinDiv`, `wassersteinDiv_nonneg`, `wassersteinDiv_comm`, `wassersteinDiv_self` |
| Wasserstein ambiguity set $\mathbb{B}(\widehat{\mathbb{P}})$ (Sec. 3.1, Eq. (5)) | `Defs.lean` | `ambiguitySet`, `mem_ambiguitySet_iff`, `exists_jointMeasure_of_mem_ambiguitySet` |
| Theorem 3.2 (`thm:Wass-refor`, Binary DRO reformulation, Sec. 3.2, Eqs. (6a)–(6c) & App. A.2) | `Reformulation.lean` | `reparamKappa`, `reparamTheta`, `reparamVartheta`, `reparamCostMatrix`, `reparamSubObj`, `reparamObj`, `wassReformulation_eq` |
| Proposition 3.3 (`prop:Wass-refor`, Single-subgroup supremum, Sec. 3.2 & App. A.2) | `Reformulation.lean` | `wassSingleSup`, `wassSingleSup_eq_of_nonneg`, `wassSingleSup_eq_of_neg_ge`, `wassSingleSup_eq_of_neg_lt`, `wassSingleSup_eq` |
| Remark 3.4 (Recovery of nominal PCA at $\lambda = 0, \varepsilon = 0$, Sec. 3.2) | `Defs.lean` | `droInnerVal_zero_zero` |
| Complement Stiefel reparametrization $F(U)$ (Sec. 4.1, Eq. (7)) | `Subgradient.lean` | `complementSubObj`, `complementObj`, `complementSubObj_eq_complProj`, `complementObj_eq_complProj`, `continuousOn_complementObj` |
| Lemma 4.1 (`lem:Riemannian_subgradient`, Riemannian subgradient, Sec. 4.2 & App. A.3) | `Subgradient.lean` | `activeBranch`, `euclideanSubgrad`, `riemannianSubgrad`, `riemannianSubgrad_mem_stiefelTangentSubspace`, `riemannianSubgrad_eq_stiefelTangentProj`, `inner_riemannianSubgrad_sub_le` |
| Polar and QR Stiefel retractions (Sec. 4.3, Eq. (8)) | `Convergence.lean` | `qrRetraction`, `polarRetraction`, `hasStiefelRetractionBounds_qrRetraction`, `hasStiefelRetractionBounds_polarRetraction`, `polarRetraction_eq_mul_rpow` |
| Algorithm 1 (`alg:RGD-U`, Riemannian Subgradient Descent, Sec. 4.4) | `Convergence.lean` | `rgdStepSize`, `rgdIterateSeq`, `rgdOutput`, `rgdIterateSeq_zero`, `rgdIterateSeq_succ`, `rgdIterateSeq_mem`, `rgdIterateSeq_mem_polar`, `rgdIterateSeq_mem_qr` |
| Lemma 4.2 (`lem:F_Lip` & Eq. (9), Lipschitz continuity of $F$, Sec. 4.4 & App. A.3) | `Subgradient.lean` | `complementLipConst`, `complementLipConst_pos`, `complementObj_lipschitzOnWith`, `norm_riemannianSubgrad_le`, `norm_euclideanSubgrad_le` |
| Theorem 4.3 (`thm:convergence`, $O(\tau^{-1/4})$ convergence rate, Sec. 4.4 & App. A.3) | `Convergence.lean` | `bddBelow_stiefelMoreauEnvelope_complementObj`, `sInf_stiefelMoreauEnvelope_complementObj_le`, `rgd_convergence_of_hasStiefelRetractionBounds`, `rgd_convergence_of_hasStiefelRetractionBounds_inf_le`, `rgd_convergence_polar`, `rgd_convergence_qr`, `euclideanSubgrad_norm_complementLipConst_counterexample`, `joint_nonvacuity_witness` |
| Lemma 6.1 (`lem:Lip_constants`, Trace & square-root Lipschitz bounds, Eqs. (10)–(11), App. A.3) | `Subgradient.lean` | `abs_inner_mul_transpose_sub_le`, `abs_sqrt_inner_mul_transpose_sub_le` |
| Definition 7.1 (`def:gen-unfair`, Generalized unfairness, App. B) | `Defs.lean` | `genUnfairness`, `genUnfairness_finTwo_eq_unfairness` |
| Theorem 7.2 (`thm:refor-gen`, Non-binary DRO reformulation, Eq. (12), App. B) | `Defs.lean`, `Reformulation.lean` | `genDroInnerVal`, `genReparamCoeff`, `genReparamObj`, `genPaperEq14Obj`, `genReformulation_eq`, `genReformulation_paper_eq_14_counterexample` |

## Scope

- **Mathematical Scope**: All theoretical definitions, propositions, lemmas, theorems, remarks, and algorithms in Sections 2–4, Appendix A (`A.1`–`A.3`), and Appendix B of `arXiv:2202.03071v1` are formalized. The numerical benchmark experiments and dataset evaluations in Section 5 and Appendices C–D are empirical and lie outside the formalization scope.
- **Formalization notes**: Mathematical discrepancies in `arXiv:2202.03071v1` are recorded, together with compiling Lean counterexamples and amended statements, in `## Formalization Notes`.
