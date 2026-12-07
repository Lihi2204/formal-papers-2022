# Convergence of Oja's Online Principal Component Flow (`arXiv:2202.11308`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jian-Guo Liu and Zibu Liu, *"Convergence of Oja's online principal
component flow"*, `arXiv:2202.11308` (arXiv `math.CA`, 2022-02-23; compiled LaTeX source
`convergence_analysis_of_SGA_method_in_Online_PCA.tex`).

## Source & Attribution

- **Title**: *Convergence of Oja's online principal component flow*
- **Author(s)**: Jian-Guo Liu, Zibu Liu
- **Copyright**: Copyright © 2022 Jian-Guo Liu, Zibu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11308 (`arXiv:2202.11308v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Namespace

- **Scope**: Formalizes **all** mathematical definitions, constructions, lemmas, propositions,
  theorems, corollaries, and remarks of Sections 1–5 and Appendix 6.1–6.3 of `arXiv:2202.11308v1`,
  including four concrete discrepancies whose literal printed forms fail and whose sharp repairs
  and full downstream consequences are proved (logged in [Formalization Notes](#formalization-notes)).
- **Namespace & Canonical Carriers**: All declarations live in `namespace Papers.arxiv_2202_11308`,
  reusing `Matrix.orthogonalGroup`, `Matrix.PosDef`, `Matrix.exp`, `EuclideanSpace`,
  `TauCeti.stiefel`, `TauCeti.Analysis.Matrix.Frobenius`, `TauCeti.Analysis.Matrix.HoffmanWielandt`,
  `TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic`,
  `TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow`, `ODE.globalSolution`, and
  `PaperLib.Analysis.ODE.{LyapunovComparison,OmegaLimitCompact,QuasiFejer}`.

## Module Map

| Module | Source Sections & Results | Key Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2202_11308/Defs.lean) | Sec. 1.1 (Lemma 1.1), Sec. 2.1–2.2 (Eqs. (2.2), (2.8), (2.9)), Sec. 4.1 (Eq. (4.10)), Sec. 4.3 | `ojaField`, `ojaFlowField`, `ojaUpperTri`, `ojaField_col`, `mem_orthogonalGroup_of_hasDerivAt_ojaField`, `signedPermSet`, `card_signedPermSet`, `brockettField`, `ojaLLGField`, `brockettLLGField`, `norm_sq_brockettField_eq_trace` |
| [`WielandtHoffman.lean`](Papers/arxiv_2202_11308/WielandtHoffman.lean) | Sec. 4.1 (Eqs. (4.1)–(4.2), Lemma 4.1, Proposition 4.1), App. 6.2.2 (weighted Rayleigh quotient derivative) | `rayleighQuotient_of_mem_orthogonalGroup`, `weightedRayleighQuotient`, `gradient_weightedRayleighQuotient`, `sum_sq_sortedEigenvalues_sub_le_frobenius_norm_sub_sq`, `frobenius_norm_sub_sq_eq_sum_sq_sortedEigenvalues_iff`, `weightedRayleighQuotient_eq_sum_mul_iff` |
| [`MinorPerm.lean`](Papers/arxiv_2202_11308/MinorPerm.lean) | Sec. 5.2.2 (Eqs. (5.9)–(5.10), Lemmas 5.2–5.3), Sec. 5.2.3 (example $\mathbf{Q}_1$), App. 6.2.3 | `minorPerm`, `rank_submatrix_add_card_gt_minorPerm`, `minorPivotRatio`, `minorPivotRatio_eq_neg_one_pow_mul_literalSortedMinorRatio`, `submatrix_row_eq_minorRowComb_add_minorPivotRatio`, `minorPerm_eq_refl_iff_leadingPrincipalMinor_det_ne_zero`, `swapOrthogonal2_row_ne_minorRowComb_add_literalSortedMinorRatio`, `ojaExampleQ1` |
| [`LandauLifshitzGilbert.lean`](Papers/arxiv_2202_11308/LandauLifshitzGilbert.lean) | Sec. 3.1 (Eq. (3.1)), Sec. 3.2 (Proposition 3.1), Sec. 4.2 (Definition 4.1, Proposition 4.2, Eq. (4.20)) | `llgR3Field`, `llgR3_energy_deriv_nonpos`, `llgR3_mem_sphere_of_hasDerivAt`, `llgHamiltonian`, `llgManifoldField`, `llgManifold_globalFlow_invariance_and_dissipation`, `IsStrictLyapunovField`, `nonEquilibriaOpens`, `bartaMetric`, `bartaMetric_mgradient` |
| [`StiefelManifold.lean`](Papers/arxiv_2202_11308/StiefelManifold.lean) | App. 6.1 (Lemmas 6.1–6.3: tangent/normal spaces, Riemannian gradient, Laplace–Beltrami operator), Sec. 1.2 (Eq. (1.8)) | `colFrameToMatrix`, `orthogonalGroupHomeomorphStiefel`, `stiefelEuclideanMetric`, `mem_range_stiefelTangentToMatrix_iff`, `mem_normalSpace_iff`, `stiefelTangentToMatrix_mgradient`, `stiefelLaplaceBeltrami_eq` |
| [`GlobalFlows.lean`](Papers/arxiv_2202_11308/GlobalFlows.lean) | Global well-posedness on `O(n)` (Eqs. (2.9), (4.27), (4.29)) | `existsUnique_flow_of_contDiff_mul_skew`, `ojaFlowSol`, `ojaLLGSol`, `brockettLLGSol` |
| [`CholeskyFormula.lean`](Papers/arxiv_2202_11308/CholeskyFormula.lean) | Sec. 5.2.1 & App. 6.2.3 (Lemma 5.1, Eqs. (5.5)–(5.6)) | `ojaColumnNormFactor`, `ojaFactorG`, `ojaFactorG_representation`, `ojaFactorG_mul_transpose`, `eq_ojaFactorG_of_mul_transpose_eq` |
| [`Linearization.lean`](Papers/arxiv_2202_11308/Linearization.lean) | App. 6.3 (linearization near equilibria and Hurwitz stability condition) | `ojaFieldFDeriv`, `fderiv_ojaField_permColMatrix_col`, `erratum4_printed_linearization_ne_fderiv`, `forall_ojaLinearizationBlock_diag_neg_iff_eq_one`, `forall_inner_fderiv_ojaField_signedPermColMatrix_neg_iff_eq_one` |
| [`RiccatiOrthogonalization.lean`](Papers/arxiv_2202_11308/RiccatiOrthogonalization.lean) | Sec. 2.1 Remark 2.1 (Eqs. (2.5)–(2.6)), App. 6.2.1 (explicit Riccati solution) | `riccatiGramSol`, `riccatiGram_eq_riccatiGramSol_of_hasDerivAt_ojaField`, `ojaFieldSol`, `exists_pos_posSemidef_transpose_mul_self_sub`, `norm_transpose_mul_self_sub_one_le_exp`, `tendsto_transpose_mul_self_sub_one_zero` |
| [`BartaStiefel.lean`](Papers/arxiv_2202_11308/BartaStiefel.lean) | Sec. 4.1–4.3 (Lemma 4.2, Theorem 4.1, Eqs. (4.27), (4.29)) | `hasDerivAt_neg_weightedRayleighQuotient_ojaFlowSol`, `stiefelBartaMetric`, `stiefelBartaMetric_mgradient`, `stiefelTangentToMatrix_llgManifoldField_barta`, `stiefelTangentToMatrix_llgManifoldField_euclidean`, `erratum1_weightedRayleigh_not_strictLyapunov`, `erratum2_printed_LLGg_norm_ne` |
| [`ConvergenceRate.lean`](Papers/arxiv_2202_11308/ConvergenceRate.lean) | Sec. 5.3 (Theorem 5.3, stability condition and exponential convergence rate) | `HasLeadingPrincipalMinors`, `HasAllLeadingPrincipalMinors`, `ojaExpRate`, `exists_pos_abs_sq_sub_kroneckerDelta_le_exp`, `expConv_ojaFlowSol` |
| [`GlobalConvergence.lean`](Papers/arxiv_2202_11308/GlobalConvergence.lean) | Sec. 5.1 (Theorem 5.1), Sec. 5.2.2 (Definition 5.1) | `stableManifold`, `ojaStableManifold`, `tendsto_ojaLLGSol`, `tendsto_brockettLLGSol`, `tendsto_ojaFlowSol`, `ojaLLG_nontrivial_convergence_witness` |
| [`StableManifold.lean`](Papers/arxiv_2202_11308/StableManifold.lean) | Sec. 5.2.2 (Theorem 5.2, Corollary 5.1), Sec. 5.2.3 (example $\mathbf{Q}_1$), Sec. 1.3 (Euclidean column-norm rate) | `ojaLimitMatrix`, `tendsto_ojaFlowSol_ojaLimitMatrix`, `mem_ojaStableManifold_diagonal_iff`, `minorPerm_ojaFlowSol`, `tendsto_ojaFlowSol_ojaExampleQ1`, `erratum3_ojaFlowSol_swapOrthogonal2_ne_literalSortedMinorRatio`, `exists_pos_l2Norm_col_sub_sign_single_le_exp` |
| [`RectangularFlow.lean`](Papers/arxiv_2202_11308/RectangularFlow.lean) | Sec. 5.4 (rectangular $p \le n$ Oja flow) | `rectColFrameToMatrix`, `ojaRectField`, `exists_orthogonalGroup_extension`, `ojaRectSol`, `ojaRectSol_eq_submatrix_ojaFlowSol`, `HasLeadingPrincipalMinorsRect`, `rectMinorPivotRatio`, `tendsto_ojaRectSol_col_of_hasLeadingPrincipalMinorsRect`, `expConv_ojaRectSol`, `exists_pos_l2Norm_col_sub_sign_single_le_exp_rect`, `ojaRectExample42_nontrivial_benchmark` |

## Formalization Notes

Four compiled equations or theorem statements in `arXiv:2202.11308v1` do not hold literally under
the paper's standing assumptions and require sharp repairs. For each item below, the formalization
commits a counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2202_11308`, together with the repaired statement and
all downstream consequences. Several harmless intermediate typos inside proof blocks ($g_{j,l}$ vs
$g_{l,j}$ in the Appendix 6.2.3 iteration formula, reversed $\mathbf{U}$/$\mathbf{U}^T$ in
Appendix 6.2.1, a missing $1/2$ in an intermediate Lemma 6.3 proof display, Eq. (4.23) cited in
place of Eq. (4.10) in Theorem 5.1, and index typos in the Theorem 5.3 proof) do not affect the
stated theorems and are proved directly in the corresponding modules.

---

### 1. Sign of the Weighted Rayleigh Quotient in Theorem 4.1

- **Source location**: Section 4.2, Theorem 4.1 (Eq. (4.24)) and its immediately preceding setup.
- **Printed statement**: Theorem 4.1 states $\nabla_{\tilde g} \mathcal{E} = -\mathbf{F}$ on
  $M = O(n) \setminus E$ for $\mathcal{E}(\mathbf{Q}; \mathbf{A}, \mathbf{N}) =
  \mathrm{tr}(\mathbf{N} \mathbf{Q}^T \mathbf{A} \mathbf{Q})$, matching the preceding setup which
  asserts $\langle \mathcal{E}'(\mathbf{Q}; \mathbf{A}, \mathbf{N}), \mathbf{F}(\mathbf{Q}) \rangle < 0$
  and calls $\mathcal{E}$ a strict Lyapunov function on $M$.
- **Discrepancy**: As introduced in Section 1.3 and proved in Lemma 4.2 (Eqs. (4.10)–(4.11)), the
  flow maximizes $\mathcal{E}$ over $O(n)$, so $-\mathcal{E}$ (rather than $+\mathcal{E}$) is the
  strict Lyapunov function decreasing along $\mathbf{F}$. Specifically, along $\mathbf{F}$ one has
  $\langle \mathcal{E}'(\mathbf{Q}), \mathbf{F}(\mathbf{Q}) \rangle_F =
  +2 \sum_{k < j} (\mu_k - \mu_j)(\mathbf{q}_k \cdot \mathbf{A} \mathbf{q}_j)^2 > 0$ on $M$,
  yielding $\nabla_{\tilde g}(-\mathcal{E}) = -\mathbf{F}$ (i.e., $\nabla_{\tilde g}\mathcal{E} =
  +\mathbf{F}$).
- **Lean witness**: `Papers.arxiv_2202_11308.erratum1_weightedRayleigh_not_strictLyapunov`
  (`Papers/arxiv_2202_11308/BartaStiefel.lean`) shows on $n = 2$, $\lambda = (2, 1)$, $\mu = (1, 0)$,
  and $\mathbf{Q}_0 = \begin{pmatrix} 3/5 & -4/5 \\ 4/5 & 3/5 \end{pmatrix} \in O(2)$ that
  $\mathbf{F}(\mathbf{Q}_0) \neq 0$, $\langle \nabla \mathcal{E}(\mathbf{Q}_0),
  \mathbf{F}(\mathbf{Q}_0) \rangle > 0$, and `¬ IsStrictLyapunovField` for
  `stiefelWeightedRayleigh`.
- **Repaired formalization**: `isStrictLyapunovField_stiefelOjaField_neg_weightedRayleigh` and
  `stiefelBartaMetric_mgradient` (`Papers/arxiv_2202_11308/BartaStiefel.lean`) formalize Theorem 4.1
  and downstream Theorem 5.1 with $-\mathcal{E}$.

---

### 2. Omitted Matrix Exponent in the Euclidean LLG Norm Coefficient (Eq. (4.29))

- **Source location**: Section 4.3, Eq. (4.29).
- **Printed statement**: Writes the squared-norm coefficient $\|\nabla_{g_e} \mathcal{E}(\mathbf{Q};
  \mathbf{A}, \mathbf{N})\|_{g_e}^2$ of $\mathbf{Q}\mathbf{S}(\mathbf{Q})$ in Eq. (4.29) as
  $2\,\mathrm{tr}(\mathbf{Q}^T \mathbf{A} \mathbf{Q} \mathbf{N}^2 -
  (\mathbf{Q}^T \mathbf{A} \mathbf{Q} \mathbf{N})^2)$.
- **Discrepancy**: Expanding
  $\|\mathbf{A}\mathbf{Q}\mathbf{N} - \mathbf{Q}\mathbf{N}\mathbf{Q}^T \mathbf{A} \mathbf{Q}\|_F^2$
  for $\mathbf{Q} \in O(n)$ and symmetric $\mathbf{A}, \mathbf{N}$ gives
  $\mathrm{tr}((\mathbf{M}\mathbf{N} - \mathbf{N}\mathbf{M})^T(\mathbf{M}\mathbf{N} -
  \mathbf{N}\mathbf{M})) = 2\,\mathrm{tr}(\mathbf{M}^2 \mathbf{N}^2 - (\mathbf{M}\mathbf{N})^2)$
  with $\mathbf{M} = \mathbf{Q}^T \mathbf{A} \mathbf{Q}$, where the first term carries
  $(\mathbf{Q}^T \mathbf{A} \mathbf{Q})^2$ rather than $\mathbf{Q}^T \mathbf{A} \mathbf{Q}$.
- **Lean witness**: `Papers.arxiv_2202_11308.erratum2_printed_LLGg_norm_ne`
  (`Papers/arxiv_2202_11308/BartaStiefel.lean`) shows on $n = 2$, $\lambda = (2, 1)$,
  $\mathbf{N} = \mathrm{diag}(1, 0)$, $\mathbf{Q} = \mathbf{I}_2 \in O(2)$, and
  $\mathbf{S} = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ that the printed trace equals
  $-4 \neq 0 = \|\nabla_{g_e}\mathcal{E}\|_F^2$ and produces a distinct vector field from the true
  Euclidean manifold LLG equation.
- **Repaired formalization**: `norm_sq_brockettField_eq_trace` (`Papers/arxiv_2202_11308/Defs.lean`),
  `stiefelTangentToMatrix_llgManifoldField_euclidean` (`Papers/arxiv_2202_11308/BartaStiefel.lean`),
  and `tendsto_brockettLLGSol` (`Papers/arxiv_2202_11308/GlobalConvergence.lean`) use the exact
  $(\mathbf{Q}^T \mathbf{A} \mathbf{Q})^2$ trace identity.

---

### 3. Column-Inversion Parity Sign in Eq. (5.16) (Lemma 5.3 & Theorem 5.2)

- **Source location**: Section 5.2.2, Eq. (5.16) in Lemma 5.3, and Theorem 5.2 (Eq. (5.18)); also
  Section 5.2.3 for the $4 \times 4$ example $\mathbf{Q}_1$.
- **Printed statement**: Defines
  $z_m = \det(\mathbf{Q}[1,\dots,m;\, \mathbf{i}_m]) / \det(\mathbf{Q}[1,\dots,m-1;\,
  \mathbf{i}_{m-1}])$ ($2 \le m \le n$), where $\mathbf{i}_m$ is the ascending-sorted tuple of the
  first $m$ pivot indices $\{\sigma_1(\mathbf{Q}), \dots, \sigma_m(\mathbf{Q})\}$, and states in
  Theorem 5.2 that column $\sigma_m(\mathbf{Q}_0)$ converges to $\mathrm{sgn}(z_m)\,\mathbf{e}_m$.
- **Discrepancy**: In the row-elimination equation Eq. (5.14), the coefficient $z_m$ is the
  $(m, \sigma_m(\mathbf{Q}))$ residual entry, which sits at the sorted position of $\sigma_m(\mathbf{Q})$
  within $\mathbf{i}_m$ rather than in the last column. Expanding along row $m$ therefore introduces
  the column-inversion parity factor $(-1)^{\mathrm{inv}_m}$ with
  $\mathrm{inv}_m = |\{1 \le k < m : \sigma_k(\mathbf{Q}) > \sigma_m(\mathbf{Q})\}|$:
  $$z_m = (-1)^{\mathrm{inv}_m}
    \frac{\det(\mathbf{Q}[1,\dots,m;\, \mathbf{i}_m])}{\det(\mathbf{Q}[1,\dots,m-1;\, \mathbf{i}_{m-1}])}
  = \frac{\det(\mathbf{Q}[1,\dots,m;\, (\sigma_1,\dots,\sigma_m)])}
         {\det(\mathbf{Q}[1,\dots,m-1;\, (\sigma_1,\dots,\sigma_{m-1})])}.$$
  In addition, Section 5.2.3 prints $z_4 = 2\sqrt{3}$ for the $4 \times 4$ matrix $\mathbf{Q}_1$,
  whereas $\det(\mathbf{Q}_1) = -1$ and the third minor equals $-\sqrt{3}/3$, giving
  $z_4 = (-1)/(-\sqrt{3}/3) = \sqrt{3}$ (same positive sign).
- **Lean witnesses**:
  - Static matrix witness: `Papers.arxiv_2202_11308.swapOrthogonal2_row_ne_minorRowComb_add_literalSortedMinorRatio`
    (`Papers/arxiv_2202_11308/MinorPerm.lean`) shows on the $2 \times 2$ swap matrix
    $\mathbf{Q} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in O(2)$ that the unsigned sorted-minor
    ratio gives $-1$ whereas row elimination requires $z_2 = +1$.
  - Dynamical flow witness: `Papers.arxiv_2202_11308.erratum3_ojaFlowSol_swapOrthogonal2_ne_literalSortedMinorRatio`
    (`Papers/arxiv_2202_11308/StableManifold.lean`) shows along `ojaFlowSol` from `swapOrthogonal2`
    that the trajectory stays constantly at `swapOrthogonal2`, disagreeing with the $-1$ sign
    predicted by the unsigned formula.
  - Section 5.2.3 numerical pivot ratio: `Papers.arxiv_2202_11308.minorPivotRatio_ojaExampleQ1_three`
    (`Papers/arxiv_2202_11308/MinorPerm.lean`) evaluates $z_4 = \sqrt{3}$.
- **Repaired formalization**: `minorPivotRatio`,
  `minorPivotRatio_eq_neg_one_pow_mul_literalSortedMinorRatio`, and
  `submatrix_row_eq_minorRowComb_add_minorPivotRatio` (`Papers/arxiv_2202_11308/MinorPerm.lean`), and
  `tendsto_ojaFlowSol_ojaLimitMatrix` / `tendsto_ojaFlowSol_col`
  (`Papers/arxiv_2202_11308/StableManifold.lean`).

---

### 4. Transposed Coupling Matrix Index in the Linearized ODE (Appendix 6.3)

- **Source location**: Appendix 6.3 (linearized ODE near a permutation equilibrium).
- **Printed statement**: Prints the off-diagonal coupling sum in the linearized equation for
  $\dot{\mathbf{q}}_j$ as $-2 \sum_{i=1}^{j-1} \lambda_{\tau(j)} \mathbf{E}_{\tau(j), i}(\mathbf{q}_i
  - \mathbf{e}_i)$, where $\mathbf{E}_{a, b} = \mathbf{e}_a \mathbf{e}_b^T$.
- **Discrepancy**: In the Fréchet derivative of Oja's vector field at an equilibrium satisfying
  $\tau(i) = i$ for $i < j$, the $(i, \tau(j))$ coupling term reads
  $-2 \sum_{i=1}^{j-1} \lambda_{\tau(j)} \mathbf{E}_{i, \tau(j)} (\mathbf{q}_i - \mathbf{e}_i)$
  (with indices $(i, \tau(j))$ rather than $(\tau(j), i)$, moving the $\tau(j)$-th component of
  $\mathbf{q}_i - \mathbf{e}_i$ into row $i$).
- **Lean witness**: `Papers.arxiv_2202_11308.erratum4_printed_linearization_ne_fderiv`
  (`Papers/arxiv_2202_11308/Linearization.lean`) shows on $n = 2$, $\lambda = (2, 1)$, $\tau = 1$,
  $\mathbf{Q}_* = \mathbf{I}_2$, and skew perturbation
  $\mathbf{H} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ that the printed `E_{1,0}`
  formula yields column $1$ equal to $(3, 0)^T$ whereas `fderiv ℝ (ojaField ...) 1 H` has column
  $1$ equal to $(1, 0)^T$.
- **Repaired formalization**: `fderiv_ojaField_permColMatrix_col` and
  `forall_inner_fderiv_ojaField_signedPermColMatrix_neg_iff_eq_one`
  (`Papers/arxiv_2202_11308/Linearization.lean`).
