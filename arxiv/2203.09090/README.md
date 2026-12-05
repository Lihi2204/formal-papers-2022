# Formalization of `arXiv:2203.09090v1`

Lean 4 formalization of Jiao Wu, Seungnyun Kim, and Byonghyo Shim, *"Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided Uplink IoT Networks"* (`arXiv:2203.09090v1`).

## Formalization Notes

The notes below record verified statement discrepancies between the compiled source preprint
(`bare_jrnl.tex`, `arXiv:2203.09090v1`) and the formalized Lean 4
results in `Papers.arxiv_2203_09090`, together with verified counterexamples (proved under
standard Lean axioms) and adjusted formulations.

---

### 1. Lemma 4 / Eq. (27b): Oblique Manifold Retraction (`bare_jrnl.tex:520`)

- **Source statement (`bare_jrnl.tex:520`, Lemma 4 Eq. (27b))**:
  For $\mathbf{W} \in \mathcal{M}_{\mathbf{W}} = \{\mathbf{W} \in \mathbb{C}^{M \times K} : \mathrm{ddiag}(\mathbf{W}^{\mathrm{H}}\mathbf{W}) = \mathbf{I}_K\}$ and $\mathbf{V} \in \mathcal{T}_{\mathbf{W}}\mathcal{M}_{\mathbf{W}}$, the paper writes
  $$\mathbf{R}_{\mathbf{W}}(\mathbf{V}) = \frac{\mathbf{W} + \mathbf{V}}{\|\mathrm{ddiag}((\mathbf{W} + \mathbf{V})^{\mathrm{H}}(\mathbf{W} + \mathbf{V}))\|_{\mathrm{F}}}.$$
- **Note**:
  Dividing the entire matrix $\mathbf{W} + \mathbf{V}$ by the single scalar Frobenius norm $\|\mathrm{ddiag}((\mathbf{W}+\mathbf{V})^{\mathrm{H}}(\mathbf{W}+\mathbf{V}))\|_{\mathrm{F}}$ fails to produce unit-norm columns in $\mathcal{M}_{\mathbf{W}}$ for two distinct reasons:
  1. When $K \ge 2$, even at $\mathbf{V} = \mathbf{0}$, $\|\mathrm{ddiag}(\mathbf{W}^{\mathrm{H}}\mathbf{W})\|_{\mathrm{F}} = \|\mathbf{I}_K\|_{\mathrm{F}} = \sqrt{K} > 1$, so the formula yields $\mathbf{W}/\sqrt{K} \notin \mathcal{M}_{\mathbf{W}}$.
  2. Even when $K = 1$, for $\mathbf{V} \neq \mathbf{0}$, the scalar Frobenius norm equals $\|\mathbf{w} + \mathbf{v}\|_2^2$ rather than $\|\mathbf{w} + \mathbf{v}\|_2$ (missing the square root).
- **Lean counterexamples**:
  - `Papers.arxiv_2203_09090.lemma4_eq27b_counterexample_at_zero` (for every $M \ge 1$ and $K \ge 2$ at $\mathbf{V} = \mathbf{0}$), and
  - `Papers.arxiv_2203_09090.lemma4_eq27b_counterexample_rank1` (for $M = 2, K = 1$ with $\mathbf{V} \neq \mathbf{0}$),
  both formalized on the literal formula `paperObliqueRetractExpr`.
- **Formalization**:
  The genuine metric projection solving Definition 2 Eq. (16) (`bare_jrnl.tex:428`) is columnwise normalization $\mathbf{R}_{\mathbf{W}}(\mathbf{V}) = (\mathbf{W} + \mathbf{V})\,\mathrm{ddiag}((\mathbf{W} + \mathbf{V})^{\mathrm{H}}(\mathbf{W} + \mathbf{V}))^{-1/2}$, formalized as `obliqueRetract` and proved to satisfy `obliqueRetract_mem` and `obliqueRetract_minimizes_dist`.

---

### 2. Lemma 5 Eqs. (32)–(35), (41) and Appendix A Eqs. (60)–(62), L975 (`bare_jrnl.tex:551–569, 942–954, 975`)

- **Source statements**:
  1. Section III-B (`bare_jrnl.tex:488`) equips $\mathcal{M}_{\boldsymbol{\theta}}$ and $\mathcal{M}_{\mathbf{W}}$ with the real inner products $g_{\boldsymbol{\theta}}(\mathbf{z}_1, \mathbf{z}_2) = \Re\{\mathbf{z}_1^{\mathrm{H}}\mathbf{z}_2\}$ and $g_{\mathbf{W}}(\mathbf{Z}_1, \mathbf{Z}_2) = \Re\,\mathrm{tr}(\mathbf{Z}_1^{\mathrm{H}}\mathbf{Z}_2)$, and Lemma 5 (`bare_jrnl.tex:551–569`) states $\nabla_{\boldsymbol{\theta}} L$ and $\nabla_{\mathbf{W}} L$ via Eqs. (33) and (41) without a factor of $2$:
     $$\frac{\partial A_{j,k}}{\partial \boldsymbol{\theta}} = \mathbf{H}_j^{\mathrm{H}}\mathbf{G}^{\mathrm{H}}\mathbf{w}_k \mathbf{w}_k^{\mathrm{H}}(\mathbf{d}_j + \mathbf{G}\mathbf{H}_j\boldsymbol{\theta}), \qquad \frac{\partial A_{j,k}}{\partial \mathbf{w}_k} = (\mathbf{d}_j + \mathbf{G}\mathbf{H}_j\boldsymbol{\theta})(\mathbf{d}_j + \mathbf{G}\mathbf{H}_j\boldsymbol{\theta})^{\mathrm{H}}\mathbf{w}_k.$$
  2. Appendix A (`bare_jrnl.tex:942–945`) writes $\mathrm{grad}_{\mathcal{M}_{\boldsymbol{\theta}}} L(\mathbf{R}_{\boldsymbol{\theta}}(\mathbf{d})) = \mathbf{P}_{\mathcal{T}_{\boldsymbol{\theta}}\mathcal{M}_{\boldsymbol{\theta}}}(\mathbf{B}\mathbf{R}_{\boldsymbol{\theta}}(\mathbf{d})+\mathbf{b}) = \mathbf{B}\mathbf{R}_{\boldsymbol{\theta}}(\mathbf{d})+\mathbf{b} - \Re\{\boldsymbol{\theta}\odot(\mathbf{B}\mathbf{R}_{\boldsymbol{\theta}}(\mathbf{d})+\mathbf{b})\}\odot\boldsymbol{\theta}$, and concludes at `bare_jrnl.tex:975` that $K_{\boldsymbol{\theta}} = 8\sup_{\mathbf{W} \in \mathcal{M}_{\mathbf{W}}}\|\mathbf{B}\|$ satisfies Proposition 1 Eq. (43).
- **Discrepancies**:
  1. Relative to the real inner products $g_{\boldsymbol{\theta}}$ and $g_{\mathbf{W}}$, Eqs. (33) and (41) (and Appendix A Eq. (61)) give the conjugate Wirtinger derivatives $\partial/\partial\boldsymbol{\theta}^*$ and $\partial/\partial\mathbf{w}_k^*$, which are $1/2$ of the real Euclidean gradients required by $Df(\mathbf{X})[\mathbf{V}] = \langle \nabla_{\mathbf{X}} f(\mathbf{X}), \mathbf{V}\rangle$.
  2. In Appendix A (`bare_jrnl.tex:943–945`), Eq. (60) projects onto $\mathcal{T}_{\boldsymbol{\theta}}\mathcal{M}_{\boldsymbol{\theta}}$ rather than $\mathcal{T}_{\mathbf{R}_{\boldsymbol{\theta}}(\mathbf{d})}\mathcal{M}_{\boldsymbol{\theta}}$ and Eq. (62) omits complex conjugation on $\boldsymbol{\theta}$. Because the projection base point is held fixed at $\boldsymbol{\theta}$, Eqs. (63)–(65) omit the projector variation term $(\mathbf{P}_{\mathcal{T}_{\mathbf{R}_{\boldsymbol{\theta}}(\mathbf{d})}\mathcal{M}_{\boldsymbol{\theta}}} - \mathbf{P}_{\mathcal{T}_{\boldsymbol{\theta}}\mathcal{M}_{\boldsymbol{\theta}}})(\nabla_{\boldsymbol{\theta}} L(\boldsymbol{\theta}))$. Consequently, when $\mathbf{B} = \mathbf{0}$ and $\mathbf{b} \neq \mathbf{0}$, Appendix A's constant $K_{\boldsymbol{\theta}} = 8\sup_{\mathbf{W}\in\mathcal{M}_{\mathbf{W}}}\|\mathbf{B}\| = 0$ fails Proposition 1 Eq. (43).
- **Lean counterexamples**:
  - `Papers.arxiv_2203_09090.lemma5_eq33_missing_factor_two`,
  - `Papers.arxiv_2203_09090.lemma5_eq41_missing_factor_two`,
  - `Papers.arxiv_2203_09090.appendixA_eq62_projection_defect`,
  - `Papers.arxiv_2203_09090.appendixA_L975_Ktheta_counterexample`.
- **Formalization**:
  - `lagrangianGradTheta` and `lagrangianGradW` include the exact factor of $2$ (`lagrangianGradTheta_eq_two_smul_paper`, `lagrangianGradW_eq_two_smul_paper`, `hasDerivAt_risLagrangianProd_prodRetract_zero`).
  - Proposition 1 (`proposition_1`, `riemannianGradL_prodRetract_lipschitz_uniform`) holds uniformly on $\mathcal{M}_{\boldsymbol{\theta}} \times \mathcal{M}_{\mathbf{W}}$ by combining Lipschitz continuity of `riemannianGradL` on the compact manifold (`lipschitz_riemannianGradL_on_manifold`) with global retraction non-expansiveness (`prodNorm_prodRetract_sub_le`).

---

### 3. Remark 1 (`bare_jrnl.tex:709–711`): Convergence to a Local Minimizer vs. Stationary Accumulation Point

- **Source statement (`bare_jrnl.tex:709–711`, Remark 1)**:
  *"Theorem 2 shows that the RCG iteration of proposed scheme converges to a local minimizer $\mathbf{\Sigma}^*$ of objective function $L(\mathbf{\Sigma})$ on the product manifold $\mathcal{M}$."*
- **Note**:
  Theorem 2 establishes $\liminf_{i\to\infty}\|\mathrm{grad}_{\mathcal{M}} L(\mathbf{\Sigma}_i)\| = 0$, which does not rule out convergence to a saddle point or local maximizer, nor does it assert convergence of the full sequence. Even under all Algorithm 2 hypotheses (Fletcher–Reeves updates, strong Wolfe conditions Eq. (40)–(41) with $c_1 = 0.0001, c_2 = 0.1$, and nonzero Riemannian gradient at every step), an explicit RCG trajectory on a valid RIS Lagrangian $L$ can converge to a strict saddle point $\mathbf{\Sigma}^* \in \mathcal{M}$.
- **Lean counterexample**:
  `Papers.arxiv_2203_09090.remark1_not_local_minimizer_counterexample` constructs an explicit $K = 1, M = 2, N = 1$ RIS instance and non-constant `IsRCGTrajectory` with `riemannianGradL ... (xSeq i) ≠ 0` for all $i$, converging to `x_star` with gradient norms converging to $0$, while every manifold neighborhood of `x_star` contains points with strictly smaller $L$.
- **Formalization**:
  `Papers.arxiv_2203_09090.theorem_2_stationary_accumulation` proves that every RCG trajectory satisfying Theorem 2 has a convergent subsequence whose limit $\mathbf{\Sigma}^* \in \mathcal{M}$ is a stationary point ($\mathrm{grad}_{\mathcal{M}} L(\mathbf{\Sigma}^*) = \mathbf{0}$).

---

### 4. Minor Formalization Notes (Non-Blocking Conventions & Proof Typos)

- **Eq. (8a) SDP objective normalization (`bare_jrnl.tex:275`)**: Because $\mathbf{Z} = \begin{bmatrix} \mathbf{Z}_1 & \mathbf{X} \\ \mathbf{X}^{\mathrm{H}} & \mathbf{Z}_2 \end{bmatrix} \succeq \mathbf{0}$ satisfies $\|\mathbf{X}\|_* \le \frac{1}{2}(\mathrm{tr}(\mathbf{Z}_1) + \mathrm{tr}(\mathbf{Z}_2))$ with equality at the optimal block, minimizing $\mathrm{tr}(\mathbf{Z})$ yields optimal value $2\|\mathbf{X}\|_*$ and the exact same minimizers $\mathbf{X}$ as Eq. (7) (`matrixNuclearNorm_eq_sInf_half_re_trace_sdp`, `isSDPOptimum_iff_isNuclearCompletionMinimizer`).
- **Tangent curve parameter (`bare_jrnl.tex:352`, Fig. 3(a))**: The prose and Fig. 3(a) write $\gamma : \mathbb{C} \to \mathcal{Y}$; as a real Riemannian manifold, the 1D curve parameter is $t \in \mathbb{R}$ (`hasDerivAt_prodRetract_zero`, `mem_prodTangentSet_of_hasDerivAt_mem`).
- **Minor proof-body typos**: Eq. (68) (`bare_jrnl.tex:970`) omits a factor of $2$ in the intermediate fraction $\frac{|1+d_n| - \Re\{1+d_n\}}{|1+d_n|}$ before restoring it in the next expression; Appendix C (`bare_jrnl.tex:1011`) writes $\beta_i = \|\mathrm{grad}_i\|^2 / \|\mathrm{grad}_{i+1}\|^2$ in prose for $\beta_{i+1} = \|\mathrm{grad}_{i+1}\|^2 / \|\mathrm{grad}_i\|^2$; Appendix D Eq. (80) (`bare_jrnl.tex:1032`) writes $\mathbf{R}_{\mathbf{\Sigma}_i}(\alpha_{i-1}\mathbf{D}_{i-1})$ for $\mathbf{R}_{\mathbf{\Sigma}_{i-1}}(\alpha_{i-1}\mathbf{D}_{i-1})$; Lemma 3 prose (`bare_jrnl.tex:511`) writes $\mathbf{d}$ for $\mathbf{u}$.
- **Section IV-A / Proposition 2 zero-gradient guard (`bare_jrnl.tex:688–692`)**: The divided form Eq. (45) requires $\mathrm{grad}_{\mathcal{M}} L(\mathbf{\Sigma}_i) \neq \mathbf{0}$ (if $\mathrm{grad}_{\mathcal{M}} L(\mathbf{\Sigma}_j) = \mathbf{0}$ at some step, `IsRCGTrajectory.eq_of_grad_eq_zero` shows the sequence remains stationary thereafter). The multiplicative bound `proposition_2_mul` holds unconditionally for all $i \in \mathbb{N}$, and `theorem_2_rcg_convergence` requires no nonzero-gradient assumption.

## Source & Attribution

- **Title**: *Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided Uplink IoT Networks*
- **Author(s)**: Jiao Wu, Seungnyun Kim, Byonghyo Shim
- **Copyright**: Copyright © 2022 Jiao Wu, Seungnyun Kim, Byonghyo Shim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09090 (`arXiv:2203.09090v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All sound compiled definitions, problem formulations, algorithms, lemmas, propositions, theorems, and asymptotic complexity bounds in Sections II–IV and Appendices A–E of `bare_jrnl.tex` (`arXiv:2203.09090v1`) are formalized, while Remark 1 (`bare_jrnl.tex:709-711`) is refuted under all standing and Algorithm 2 hypotheses (see `## Refuted Key Results` and `## Formalization Notes`). Section V (`Simulation Results`, `bare_jrnl.tex:782–914`) and Section VI (`Conclusion`) report empirical numerical experiments without mathematical theorem claims.
- **Verified statement repairs**: Lemma 4 Eq. (27b) oblique retraction scaling and Lemma 5 / Appendix A real-Euclidean gradient factor of 2 and Lipschitz constant $K_{\boldsymbol{\theta}}$ are accompanied by formal counterexamples and adjusted formulations (`obliqueRetract`, exact factor-2 `lagrangianGradTheta`/`lagrangianGradW`, and `proposition_1`) documented in `## Formalization Notes`.

## Refuted Key Results

- **Remark 1 (`bare_jrnl.tex:709-711`, `arXiv:2203.09090v1`)**: Claims that Theorem 2 implies convergence of the RCG iteration to a local minimizer $\mathbf{\Sigma}^*$ of $L(\mathbf{\Sigma})$ on $\mathcal{M}$. This claim is refuted under all standing and Algorithm 2 hypotheses by `Papers.arxiv_2203_09090.remark1_not_local_minimizer_counterexample` (and replaced with the sharp stationary-accumulation statement `Papers.arxiv_2203_09090.theorem_2_stationary_accumulation`), as logged in `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted Remark 1): None (all remaining sections of `arXiv:2203.09090v1` are independent and formalized).

## Module Overview

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_09090.lean` | Umbrella export | Re-exports all modules in `Papers.arxiv_2203_09090` |
| `Papers/arxiv_2203_09090/SystemModel.lean` | Sec. II (Eqs. (1)–(12)), Sec. III (Alg. 1, Eqs. (18)–(20), (37)–(39)) | Steering vectors, Rician channels, effective channel identity, nuclear-norm SDP duality (`matrixNuclearNorm_eq_sInf_half_re_trace_sdp`, `isSDPOptimum_iff_isNuclearCompletionMinimizer`), rate/SINR equivalence (`uplinkRate_ge_iff_channelGain`), $\mathcal{P}_1$–$\mathcal{P}_4$, dual subgradient inequality, Algorithm 1 outer monotonicity |
| `Papers/arxiv_2203_09090/ManifoldGeometry.lean` | Sec. III-A–B (Lemma 1 Eq. (13), Eqs. (22)–(25), Lemma 2) | `ComplexCircleManifold`, `ComplexObliqueManifold`, `prodInner`, compactness, smooth embedded submanifold theorems (`isEmbeddedSubmanifold_circle`, `isEmbeddedSubmanifold_oblique`, `isEmbeddedSubmanifold_productBeam`), tangent space characterizations, TauCeti Riemannian product metric bridge |
| `Papers/arxiv_2203_09090/ManifoldOperators.lean` | Sec. III-A–B (Def. 1 Eq. (15), Def. 2 Eqs. (16)–(17), Lemmas 3–4) | Orthogonal tangent projections (`circleProj`, `obliqueProj`, `prodProj`) and optimality/contraction, metric retractions (`circleRetract`, repaired `obliqueRetract`, `prodRetract`), distance minimization (`prodRetract_minimizes_dist`), global contraction (`prodNorm_prodRetract_sub_le`) |
| `Papers/arxiv_2203_09090/GradientAndSmoothness.lean` | Sec. III-A–B (Eq. (14), Lemma 5 Eqs. (30)–(35), (41), Alg. 2), Sec. IV-A (Def. 3 Eqs. (40)–(42), Prop. 1 Eq. (43)) | Product Riemannian gradient (`mgradient_prod_separable`), retraction curve derivative, exact real Euclidean & Riemannian gradients (`riemannianGradL`, `hasDerivAt_risLagrangianProd_prodRetract_zero`), `SatisfiesRiemannianStrongWolfe`, `IsRCGTrajectory`, `proposition_1` |
| `Papers/arxiv_2203_09090/ConvergenceAnalysis.lean` | Sec. IV-A (Thm. 1 Eq. (44), Prop. 2 Eq. (45), Thm. 2 Eq. (46), Remark 1 repair, Appendices B–D) | `theorem_1_zoutendijk`, `proposition_2_mul`, `proposition_2`, `theorem_2_rcg_convergence`, `theorem_2_stationary_accumulation` |
| `Papers/arxiv_2203_09090/ComplexityAnalysis.lean` | Sec. IV-B (Lemma 6, Eqs. (54)–(57), Appendix E) | Explicit per-iteration flop counts, non-asymptotic bounds, `lemma_6_alg2_complexity`, `rcgJo_complexity_isBigO`, `sdr_complexity_isBigO`, `rcgJo_isLittleO_sdr`, Table I dimension separation |
| `Papers/arxiv_2203_09090/ErrataAndWitnesses.lean` | Non-vacuity witnesses & Sec. III–IV formalization notes counterexamples | Jointly inhabited `K = 2, M = 2, N = 2` network and rank-1 SDP witnesses, dynamic non-repeating RCG trajectory witness, and disproofs for Lemma 4 Eq. (27b), Lemma 5 / Appendix A, and Remark 1 |
| `## Formalization Notes` | Verified statement discrepancies | Detailed source-to-Lean discrepancy log and adjusted formulations |

## Verification

The entire formalization compiles with zero `sorry`s and passes Lean linter and axiom audits:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2203_09090`
- `lake exe axioms --module Papers.arxiv_2203_09090`
