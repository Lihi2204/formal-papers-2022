# Formalization of `arXiv:2205.11358v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`), proved under standard Lean axioms with zero `sorry`s, of:

> **A. E. Schwertner, F. N. C. Sobral**, *On complexity constants of linear and quadratic models
> for derivative-free trust-region algorithms*, `arXiv:2205.11358v2`
> (`arxiv_paper.tex`).

## Formalization Notes

A. E. Schwertner and F. N. C. Sobral, *On complexity constants of linear and quadratic models for
derivative-free trust-region algorithms* (`arxiv_paper.tex`,
`arXiv:2205.11358v2`).

---

### 1. Theorem 3.11 — Underdetermined Pseudoinverse Norm Equality

1. **Source location**: `arxiv_paper.tex` (`arXiv:2205.11358v2`),
   Section 3.1, proof of Theorem 3.11, Eqs. (19) and (20).
2. **Mathematical explanation**: In the underdetermined regime $n < p < q$, the matrix
   $\mathbf{Q}^T \in \mathbb{R}^{(n+1) \times (p+1)}$ has full row rank $n + 1 < p + 1$, so
   $\ker(\mathbf{Q}^T)$ has dimension $p - n \ge 1$. Consequently, the linear system
   $\mathbf{Q}^T w = \overline{\phi}_L(x)$ has infinitely many solutions, among which
   $\mathbf{Q}^{\dagger^T} \overline{\phi}_L(x) = (\mathbf{Q}^T)^\dagger \overline{\phi}_L(x)$ is
   the unique minimum-Euclidean-norm solution (orthogonal to $\ker(\mathbf{Q}^T)$). By contrast,
   $\lambda(x) \in \mathbb{R}^{p+1}$ is chosen to minimize the quadratic residual
   $\frac{1}{2} \|\mathbf{M}(\overline{\phi}_Q, \mathcal{Y})^T \lambda(x) -
   \overline{\phi}_Q(x)\|^2$ subject to $\mathbf{M}(\overline{\phi}_L, \mathcal{Y})^T \lambda(x)
   = \overline{\phi}_L(x)$, so $\mathbf{E}^{-T} \lambda(x)$ need not lie in $\mathrm{range}(\mathbf{Q})$.
   Therefore, neither the equivalence
   \[
     \mathbf{Q}^T \big(\mathbf{E}^{-T} \lambda(x)\big) = \overline{\phi}_L(x)
     \;\Longleftrightarrow\;
     \mathbf{E}^{-T} \lambda(x) = \mathbf{Q}^{\dagger^T} \overline{\phi}_L(x)
   \]
   nor the norm equality
   $\|\mathbf{Q}^{\dagger^T} \overline{\phi}_L(x)\| = \|\mathbf{E}^{-T} \lambda(x)\|$ holds in
   general. Instead, the minimum-norm property of the Moore–Penrose pseudoinverse gives the
   inequality
   \[
     \|(\mathbf{Q}^T)^\dagger \overline{\phi}_L(x)\| \le \|\mathbf{E}^{-T} \lambda(x)\|,
   \]
   which suffices for the remainder of the proof and leaves the stated theorem bound
   $\|\hat{\mathbf{L}}_s^\dagger\| \le \Lambda \sqrt{2(n + 1)}(p + 1)$ intact.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2205_11358.erratum_kkt_transpose_pinv_counterexample`
   (`Papers/arxiv_2205_11358/Witnesses.lean`), on the strictly underdetermined two-dimensional
   sample set $\mathcal{Y} = \{(0, 0), (1, 0), (0, 1), (\tfrac{1}{2}, \tfrac{1}{2})\} \subset
   \overline{B}(0, 1)$ ($n = 2 < p = 3 < q = 5$), which is MFN-poised and MFN $\Lambda$-poised
   on $\overline{B}(0, 1)$, evaluated at $x = (1, 0) \in \overline{B}(0, 1)$ with exact MFN
   multiplier solution $\lambda(x) = (0, 1, 0, 0)^T$: here
   $\mathbf{Q}^T (\mathbf{E}^{-T} \lambda(x)) = \overline{\phi}_L(x)$ holds, whereas
   $\mathbf{E}^{-T} \lambda(x) \neq (\mathbf{Q}^T)^\dagger \overline{\phi}_L(x)$ and
   $\|(\mathbf{Q}^T)^\dagger \overline{\phi}_L(x)\| < \|\mathbf{E}^{-T} \lambda(x)\|$.
4. **Sharp amended theorem**:
   `Papers.arxiv_2205_11358.mfn_pseudoinverse_norm_le`
   (`Papers/arxiv_2205_11358/MFNBounds.lean`) proves the exact stated bound
   $\|\hat{\mathbf{L}}_s^\dagger\| \le \Lambda \sqrt{2(n + 1)}(p + 1)$ unconditionally under MFN
   $\Lambda$-poisedness on $\overline{B}(y^0, \delta)$ using the minimum-norm inequality
   `Matrix.norm_pinv_toEuclideanLin_le`.

---

### 2. Remark 3.7 — Open Upper Endpoint on $\ell^2$-to-$\ell^\infty$ Rescaling

1. **Source location**: `arxiv_paper.tex` (`arXiv:2205.11358v2`),
   Section 3.1, Remark 3.7.
2. **Mathematical explanation**: Given $\overline{v} \in \mathbb{R}^{n+1}$ with
   $\|\overline{v}\|_2 = 1$, the remark states that there exist $\beta \in (0, \sqrt{n+1})$ and
   $v \in \mathbb{R}^{n+1}$ such that $\|v\|_\infty = 1$ and $v = \beta \overline{v}$. Because
   $\|\overline{v}\|_2 = 1$ implies $(n + 1)^{-1/2} \le \|\overline{v}\|_\infty \le 1$, the unique
   positive rescaling factor $\beta = 1 / \|\overline{v}\|_\infty$ satisfies
   $1 \le \beta \le \sqrt{n+1}$. When all $n + 1$ coordinates of $\overline{v}$ equal
   $(n + 1)^{-1/2}$, one has $\beta = \sqrt{n+1}$, which lies at the upper endpoint outside the
   open interval $(0, \sqrt{n+1})$. Because $\beta \le \sqrt{n+1}$ still yields
   $1 / \beta \ge 1 / \sqrt{n+1}$, the concluding bound
   $\max_{x \in \overline{B}(0, 1)} |\overline{v}^T \overline{\phi}(x)| \ge 1 / \sqrt{n+1}$ holds
   without modification.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2205_11358.erratum_obs01_open_interval_counterexample`
   (`Papers/arxiv_2205_11358/Witnesses.lean`), exhibiting for $n = 1$ the equal-coordinate unit
   vector $\overline{v} = (1/\sqrt{2}, 1/\sqrt{2}) \in \mathbb{R}^2$ (`Fin 1 ⊕ Fin 1 → ℝ`) with
   $\|\overline{v}\|_2 = 1$ and proving that any $\beta > 0$ with $\|\beta \overline{v}\|_\infty = 1$
   satisfies $\beta = \sqrt{2} \notin (0, \sqrt{2})$.
4. **Sharp amended theorems**:
   `Papers.arxiv_2205_11358.exists_scale_inf_norm_eq_one`,
   `Papers.arxiv_2205_11358.scale_inf_norm_eq_sqrt_of_const_unit`, and
   `Papers.arxiv_2205_11358.exists_mem_closedBall_abs_linear_unit_ge`
   (`Papers/arxiv_2205_11358/Poisedness.lean`) establish the closed rescaling interval
   $1 \le \beta \le \sqrt{n+1}$, tightness at $\beta = \sqrt{n+1}$, and the concluding
   $1 / \sqrt{n+1}$ lower bound for every $\ell^2$-unit vector $\overline{v}$.

## Source & Attribution

- **Title**: *On complexity constants of linear and quadratic models for derivative-free trust-region algorithms*
- **Author(s)**: A. E. Schwertner, F. N. C. Sobral
- **Copyright**: Copyright © 2022 A. E. Schwertner, F. N. C. Sobral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.11358 (`arXiv:2205.11358v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_2205_11358.lean` | 115 | Top-level umbrella re-exporting all six paper modules |
| `Papers/arxiv_2205_11358/NaturalBasis.lean` | 1181 | Section 1–3 setup: quadratic index `QuadIdx n`, dimension `quadDim n`, natural monomial bases (`natLinearBasis`, `natFullBasis`), `Optimization.quadraticModel` bridge (`evalFull_eq_quadraticModel`, `norm_gradHessian_evalFull_le`), sample and scaled step matrices (`sampleMatrix`, `scaledLinearStepMatrix`, `scaledQuadStepMatrix`, `scaledSubdetStepMatrix`), and elementary shift factorizations |
| `Papers/arxiv_2205_11358/Poisedness.lean` | 1465 | Section 2 Lemma 2.6 & Section 3.1 Lemma 3.6 / Remark 3.7: determined poisedness (`IsDetPoised`, `IsDetLambdaPoised`), basis and shift/scale invariance, unit-ball supremum lower bounds (`exists_sigma_inf_of_basis`, `exists_mem_closedBall_abs_natLinearVec_ge`, `exists_mem_closedBall_abs_natFullVec_ge`, `exists_mem_closedBall_abs_linear_unit_ge`), and scaled step-matrix inverse bounds (`norm_inv_scaledLinearStepMatrix_le`, `norm_inv_scaledQuadStepMatrix_le`) |
| `Papers/arxiv_2205_11358/DeterminedBounds.lean` | 637 | Section 2 Theorem 2.5: local Hessian, gradient, and function-value error bounds on $\overline{B}(y^0, \delta)$ for determined linear and quadratic models (`determined_linear_error_bounds`, `determined_quadratic_error_bounds`) |
| `Papers/arxiv_2205_11358/UnderdeterminedMFN.lean` | 1394 | Section 3 Theorem 3.3 & Section 3.1 Remark 3.4, Assumption 3.5, and Definitions 3.8–3.9: underdetermined error bounds (`underdetermined_quadratic_error_bounds`), MFN KKT matrix (`mfnKKTMatrix`, `IsMFNPoised`, `isMFNPoised_iff_injective_and_posDef`), MFN Lagrange polynomials (`IsMFNLagrangeCoeff`, `mfnLagrangePoly`), affine reproduction, relaxed MFN models (`relaxedMFNModel`), MFN $\Lambda$-poisedness (`IsMFNLambdaPoised`), multiplier duality, and shift/scale invariance |
| `Papers/arxiv_2205_11358/MFNBounds.lean` | 853 | Section 3.1 Theorems 3.10–3.11 & Section 4 Table 1: MFN Hessian operator-norm bounds (`mfn_lagrangePoly_hessian_norm_le`, `mfn_hessian_norm_le`), SVD right-singular-vector inequality (`svd_l2_opNorm_dotProduct_le`), MFN pseudoinverse norm bound (`mfn_pseudoinverse_norm_le`), and combined $\Lambda$-poisedness error-bound corollaries |
| `Papers/arxiv_2205_11358/Witnesses.lean` | 1003 | Intended-domain two-dimensional non-vacuity witnesses (`exists_determined_linear_witness_fin_two`, `exists_determined_quadratic_witness_fin_two`, `exists_underdetermined_mfn_witness_fin_two`) and compiling counterexamples for the two discrepancies in `## Formalization Notes` |

## Source-to-Lean Correspondence

| Source Item (`arxiv_paper.tex`) | Key Lean Declarations |
|:--- |:--- |
| Section 1 (Introduction) | `QuadIdx`, `quadDim`, `card_quadIdx`, `card_sum_quadIdx`, `one_add_quadDim_eq_choose` |
| Section 2, Eqs. (3)–(6) | `linearStepMatrix`, `scaledLinearStepMatrix`, `quadStepMatrix`, `scaledQuadStepMatrix`, `scaledQuadStepMatrix_eq_quadStepMatrix_scaled` |
| Section 2, Assumptions 2.1–2.4 | Explicit hypotheses in `determined_linear_error_bounds`, `determined_quadratic_error_bounds`, `underdetermined_quadratic_error_bounds`, and `mfn_hessian_norm_le` (global lower-boundedness Assumption 2.2 is unused in local ball error bounds and omitted) |
| Section 2, Theorem 2.5 | `determined_linear_error_bounds`, `determined_quadratic_error_bounds` |
| Section 2, Lemma 2.6 | `norm_inv_scaledLinearStepMatrix_le`, `norm_inv_scaledQuadStepMatrix_le` |
| Section 3, Eqs. (7)–(10) | `sampleMatrix`, `sampleLinearMatrix`, `sampleQuadMatrix`, `subdetStepMatrix`, `scaledSubdetStepMatrix` |
| Section 3, Assumptions 3.1–3.2 & Theorem 3.3 (Eqs. (11)–(12)) | `underdetermined_quadratic_error_bounds` |
| Section 3.1, Eq. (13), Remark 3.4 & Assumption 3.5 | `mfnKKTMatrix`, `mfnKKTMatrix_isSymm`, `IsMFNPoised`, `isMFNPoised_iff_injective_and_posDef`, `sampleLinearMatrix_eq_elemShiftInv_mul`, `IsMFNPoised.mulVec_subdetStepMatrix_injective` |
| Section 3.1, Lemma 3.6 | `exists_sigma_inf_of_basis`, `exists_mem_closedBall_abs_natFullVec_ge`, `exists_mem_closedBall_abs_natLinearVec_ge` |
| Section 3.1, Remark 3.7 | `exists_scale_inf_norm_eq_one`, `scale_inf_norm_eq_sqrt_of_const_unit`, `exists_mem_closedBall_abs_linear_unit_ge` |
| Section 3.1, Definition 3.8 & Eq. (14) | `IsMFNLagrangeCoeff`, `isMFNLagrangeCoeff_iff_exists_kkt`, `mfnLagrangePoly`, `IsMFNPoised.isMFNLagrangeCoeff`, `IsMFNPoised.mfnLagrangePoly_apply_sample`, `IsMFNPoised.sum_mfnLagrangePoly_mul_eq_of_mem_polynomialsDegLE_one`, `relaxedMFNModel` |
| Section 3.1, Definition 3.9 | `IsMFNMultiplierSol`, `IsMFNLambdaPoised`, `IsMFNPoised.isMFNMultiplierSol_iff_eq_mfnLagrangePoly`, `isMFNLambdaPoised_iff_abs_mfnLagrangePoly_le`, `isMFNPoised_scaled_iff`, `isMFNLambdaPoised_scaled_iff` |
| Section 3.1, Theorem 3.10 (Eqs. (15)–(16)) | `mfnScaleConst`, `mfn_lagrangePoly_hessian_norm_le`, `mfn_hessian_norm_le` |
| Section 3.1, Theorem 3.11 (Eqs. (17)–(21)) | `svd_l2_opNorm_dotProduct_le`, `mfn_pseudoinverse_norm_le` |
| Section 4, Table 1 | `table_linear_determined_bounds`, `table_quadratic_determined_bounds`, `table_mfn_underdetermined_bounds` |

## Verification

- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), `0` `sorry`s, and `0` custom axioms.
- **Scoped build, lint & axiom checks**:
  - `lake build`
  - `lake exe runLinter --no-build`
  - `lake exe module-system Papers.arxiv_2205_11358`
  - `lake exe axioms --module Papers.arxiv_2205_11358`
