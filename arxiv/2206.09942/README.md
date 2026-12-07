# Formalization of `arXiv:2206.09942`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Tianshu Wen and Matthew J. Zahr,
*A globally convergent method to accelerate large-scale optimization using on-the-fly model
hyperreduction: application to shape optimization* (`arXiv:2206.09942`,
DOI `10.1016/j.jcp.2023.112082`).

## Formalization Notes

This section records verified mathematical discrepancies and explicit regularity/domain
clarifications found in the compiled source of Tianshu Wen and Matthew J. Zahr, *A globally
convergent method to accelerate large-scale optimization using on-the-fly model hyperreduction:
application to shape optimization* (`arXiv:2206.09942`, DOI `10.1016/j.jcp.2023.112082`).

### 1. Norm mismatch on the gradient-reconstruction tolerance in Corollaries 2–3

- **Location**: `hyperreduction.tex:323` (`eqn:eqp:rescon`), `hyperreduction.tex:480-493`
  (Corollary 2 / `cor:qoi_grad_errbnd`, equation `eqn:eqp:qoi_grad_errbnd2`),
  `hyperreduction.tex:495-503` (Corollary 3 / `cor:both_errbnd`), `appendix.tex:284-291`,
  and `trammo.tex:173-177, 267-275`.
- **Note**: The gradient-reconstruction EQP constraint
  $\mathcal{C}^{\mathrm{ga}}_{\Phi,\Xi,\delta_{\mathrm{ga}}}$ in `eqn:eqp:rescon`
  (`hyperreduction.tex:323`) bounds the $\ell_\infty$ norm
  $$\|\hat g_\Phi^\lambda(\hat\lambda_\Phi^\star(\mu), \hat y_\Phi^\star(\mu), \mu)
    - \tilde g_\Phi^\lambda(\hat\lambda_\Phi^\star(\mu), \hat y_\Phi^\star(\mu), \mu; \rho)\|_\infty
    \le \delta_{\mathrm{ga}},$$
  whereas Corollary 2 (`eqn:eqp:qoi_grad_errbnd2`) and its proof (`appendix.tex:287-289`)
  transfer this directly with coefficient $1$ to the ambient norm $\|\cdot\|$, which is the
  Euclidean $\ell_2$ norm $\|\cdot\|_2$ used in the trust-region subproblem (`trammo.tex:20`)
  and Theorem 1 (`eqn:eqp:qoi_grad_errbnd`). For parameter dimension $N_\mu \ge 2$, the
  conversion $\|\cdot\|_2 \le \sqrt{N_\mu}\,\|\cdot\|_\infty$ introduces a sharp factor
  $\sqrt{N_\mu} > 1$ on $\delta_{\mathrm{ga}}$, so the literal coefficient-$1$ inequality
  $$\|\nabla f(\mu) - \nabla \tilde f_\Phi(\mu; \rho)\|_2
    \le c_3'\,\delta_{\mathrm{rp}} + c_4'\,\delta_{\mathrm{ra}} + \delta_{\mathrm{ga}}$$
  does not hold in general.
- **Formal counterexample**: `Papers.arxiv_2206_09942.cor_qoi_grad_errbnd_l2_unit_coeff_false`
  (in `Papers/arxiv_2206_09942/ErrorEstimates.lean`, proved under standard Lean axioms)
  constructs an explicit two-element, two-parameter ($N_e = 2$, $N_u = n = 1$, $N_\mu = 2$)
  HDM/EQP system satisfying all of Assumptions 2 and 3 with an LP-optimal weight vector
  $\rho_0 = (1/2, 1/2)$ at $\delta_{\mathrm{rp}} = \delta_{\mathrm{ra}} = 0$ and
  $\delta_{\mathrm{ga}} = 1/2$, for which
  $$\|\nabla f(0) - \nabla \tilde f_\Phi(0; \rho_0)\|_2 = \frac{\sqrt{2}}{2} > \frac{1}{2}
    = c_3'\cdot 0 + c_4'\cdot 0 + \delta_{\mathrm{ga}}$$
  for every $c_3', c_4' \in \mathbb{R}$.
- **Adjusted formulation and downstream impact**:
  - Under the Euclidean $\ell_2$ norm, the sharp amended bound has $\sqrt{N_\mu}\,\delta_{\mathrm{ga}}$
    in place of $\delta_{\mathrm{ga}}$: proved in
    `Papers.arxiv_2206_09942.cor_qoi_grad_errbnd_l2` and
    `Papers.arxiv_2206_09942.cor_both_errbnd_l2`.
  - Under the $\ell_\infty$ norm, the literal unit coefficient $1$ holds without change: proved in
    `Papers.arxiv_2206_09942.cor_qoi_grad_errbnd_linfty` and
    `Papers.arxiv_2206_09942.cor_both_errbnd_linfty`.
  - Theorem 2 (`trammo.tex:253-278`, `eqn:tr:inf_mk`) holds verbatim without any change to its
    hypotheses or conclusion, absorbing the dimension factor into the asymptotic error constant
    $\xi = \hat\kappa\bigl(c_3'/(3\kappa_1) + c_4'/(3\kappa_2) + \sqrt{N_\mu}/(3\kappa_3)\bigr)$
    (proved in `Papers.arxiv_2206_09942.eqp_tr_global_convergence`).

### 2. Explicit regularity, domain, and uniformity hypotheses in Appendix A and Theorem 2

- **Location**: `appendix.tex:5-100` (Assumptions 2–3, `assum:hdm`, `assum:eqp`),
  `appendix.tex:130-170` (Lemmas 1–2, `lem:hdm_diff`, `lem:eqp_diff`), and
  `trammo.tex:46, 253-278` (Algorithm 1 domain and Theorem 2, `eqn:tr:inf_mk`).
- **Explicit hypotheses made in Lean**:
  - **Convexity of state domains (`hU_conv` in `ModelRegularity`,
    `AssumptionsAndLemmas.lean:130`)**: `(AH8)` and `(AR9)` (`appendix.tex:39, 88`) integrate
    $\partial_{\mathbf{u}}\mathbf{r}(\mathbf{u}_2 + t(\mathbf{u}_1 - \mathbf{u}_2), \boldsymbol{\mu})$
    along the segment $[\mathbf{u}_2, \mathbf{u}_1]$ for $\mathbf{u}_1, \mathbf{u}_2 \in \mathcal{U}$
    (resp. $\mathcal{Y}$); convexity ensures the segment stays in the $C^1$ domain $\mathcal{U}$
    (resp. $\mathcal{Y}$) of `(AH1)`/`(AR1)`.
  - **Solution-manifold containment (`hsol_mem` in `ModelRegularity`,
    `AssumptionsAndLemmas.lean:166`)**: `(AH1)`–`(AH8)` quantify over an open bounded subset
    $\mathcal{U}$ while `(AH9)` (`appendix.tex:42-48`; similarly `(AR9)` at `appendix.tex:91-97`)
    states that the solution set is bounded; `hsol_mem` makes explicit that $\mathcal{U}$
    (resp. $\mathcal{Y}$) contains the primal solution manifold so Lemmas 1–2 apply at
    $\mathbf{u}^\star(\boldsymbol{\mu})$ and $\tilde{\mathbf{y}}^\star(\boldsymbol{\mu};\boldsymbol{\rho})$.
  - **Uniform bound on $\partial_{\boldsymbol{\mu}}\mathbf{r}$ (`hrμ_bdd` in `ModelRegularity`,
    `AssumptionsAndLemmas.lean:157`)**: `(AH1)` and `(AH6)` assume $C^1$ regularity and
    state-Lipschitzness of $\partial_{\boldsymbol{\mu}}\mathbf{r}$ on the open bounded set
    $\mathcal{U} \times \mathcal{D}$, which alone does not force $\partial_{\boldsymbol{\mu}}\mathbf{r}$
    to be bounded across $\mathcal{D}$ (for instance, $r(u,\mu) = u - \frac{1}{2}\sqrt{\mu}$ and
    $j(u,\mu) = \frac{1}{2}u^2$ on $\mathcal{U}=(-2,2)$, $\mathcal{D}=(0,1)$, $\Lambda=(-2,2)$
    satisfy `(AH1)`–`(AH9)` with $u^\star(\mu) = \lambda^\star(\mu) = \frac{1}{2}\sqrt{\mu}$, yet
    $|g^\lambda(\lambda^\star(\mu), u^\star(\mu), \mu) - g^\lambda(0,0,\mu)| = \frac{1}{8}$ while
    $\|r(0,\mu)\| = \frac{1}{2}\sqrt{\mu} \to 0$ and $r^\lambda(0,0,\mu) = 0$). Adding `hrμ_bdd`
    closes this gap in Lemmas 1–2; `exists_bound_partDeriv₂_of_contDiff` shows `hrμ_bdd` holds
    automatically whenever $r$ is globally $C^1$ on $\mathbb{R}^{N_u}\times\mathbb{R}^{N_\mu}$.
  - **Uniform-in-$k$ EQP regularity (`UniformEQPAssumptions`,
    `GlobalConvergence.lean:233-264`)**: Theorem 2 (`trammo.tex:253-278`) applies Corollary 2 at
    every iteration $k$ with varying reduced basis $\Phi_k \in \mathbb{R}^{N_u \times n_k}$ and
    uses a $k$-independent error constant $\xi$. While `rank_le_ambient_dim` proves $n_k \le N_u$
    without assumption, `UniformEQPAssumptions` makes explicit that the Assumption 3 constants
    and adjoint domain bound $B_Z$ hold uniformly across $k$.
  - **Bounded open parameter domain containing the iterates (`hD_open`, `hμ_mem_D`,
    `GlobalConvergence.lean:537, 554`)**: `trammo.tex:46` states Algorithm 1 with
    $\mathcal{D} = \mathbb{R}^{N_\mu}$ globally, whereas `appendix.tex:137, 157` states Lemmas 1–2
    on a bounded parameter subset $\mathcal{D}$ and `pdeopt.tex:180` differentiates on
    $\mathcal{D}$. In `eqp_tr_global_convergence`, `(AT1)`–`(AT3)` hold globally on
    $\mathbb{R}^{N_\mu}$ while Assumptions 2–3 hold on an open bounded set $D$ containing the
    iterates $\{\mu_k\}$.

### 3. Minor notation clarifications in the compiled TeX

- In `appendix.tex:20, 32` (`(AH5)`, `(AH7)`), the state and parameter derivatives are written
  $\partial f / \partial \mathbf{u}$ and $\partial f / \partial \boldsymbol{\mu}$ in place of
  $\partial j / \partial \mathbf{u}$ and $\partial j / \partial \boldsymbol{\mu}$; the
  formalization uses `partGrad₁ (j ρ)` and `partGrad₂ (j ρ)`.
- In `appendix.tex:67-79`, Assumption 3 skips the label `(AR6)` between `(AR5)` and `(AR7)`.
- In `hyperreduction.tex:438` (`eqn:eqp:qoi_grad_errbnd`), $\tilde{\mathbf{r}}_\Phi$ is written
  at $\hat{\mathbf{y}}_\Phi^\star(\boldsymbol{\mu};\boldsymbol{\rho})$ instead of
  $\hat{\mathbf{y}}_\Phi^\star(\boldsymbol{\mu})$ (cf. `appendix.tex:242`); the formalization
  uses `yHatStar μ` matching the proof in Appendix B.

## Source & Attribution

- **Title**: *A globally convergent method to accelerate large-scale optimization using on-the-fly model hyperreduction: application to shape optimization*
- **Author(s)**: Tianshu Wen, Matthew J. Zahr
- **Copyright**: Copyright © 2022 Tianshu Wen, Matthew J. Zahr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09942 (`arXiv:2206.09942v1`); DOI: https://doi.org/10.1016/j.jcp.2023.112082; *Journal of Computational Physics* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, remarks, lemmas, theorems, and corollaries in Sections 2–4 and
Appendices A–B of `arXiv:2206.09942` are formalized and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or unproved assumptions
(see `## Formalization Notes` for the norm repair in Corollaries 2–3 and explicit
regularity/domain hypotheses). Section 5 (`numexp.tex`) and Section 6 (`conclusion.tex`) consist
of empirical CFD shape optimization experiments and concluding discussion and contain no formal
mathematical claims.

The general Hilbert-space trust-region convergence theorem for models with inexact gradients and
asymptotic error bounds (Algorithm 1 and Assumption 1 of `trammo.tex`, citing Kouri et al. 2013,
Theorem 4.3) is proved in the reusable `PaperLib` leaf
`PaperLib/Optimization/TrustRegion/InexactGradient.lean` and instantiated here on
`EuclideanSpace ℝ (Fin Nμ)`.

## Module Map

- `Papers/arxiv_2206_09942/Defs.lean`: $\ell_\infty$ and matrix max-norm inequalities, partial
  Fréchet derivatives and partial gradients, HDM and Galerkin ROM residuals and quantities of
  interest, adjoint and sensitivity residuals, gradient reconstruction, adjoint gradient theorem
  (`gradient_reducedQoI_eq_gradReconstruct`), and ROM projection identities (§2–§3.1).
- `Papers/arxiv_2206_09942/HyperreductionDefs.lean`: Unassembled element-sum HDM and EQP
  operators, unit-weight ROM recovery (`rem:eqp:recon_rom`, `rem:eqp:recon_other_rom`),
  zero-weight vanishing, and element-sum derivative identities (§3.2).
- `Papers/arxiv_2206_09942/EQPConstraints.lean`: EQP linear-program constraint sets
  (`eqn:eqp:rescon`), simplified residual constraints (`rem:eqp:rescon_simple`), feasibility,
  LP sum bounds, and nonzero-weight / exact-DG remarks (`rem:eqp:props`:
  `eqp_lp_feasible`, `eqp_lp_sum_le_card`, `ne_zero_of_mem_eqpVolSet`,
  `ne_zero_of_mem_eqpGradSet`, `ne_zero_of_mem_eqpQoISet`,
  `eqpPrimalResSet_eq_univ_of_elem_eq_zero`), and reduced linear-elasticity mesh motion
  (§3.2, §3.4).
- `Papers/arxiv_2206_09942/AssumptionsAndLemmas.lean`: Integral mean-value Jacobian FTC,
  Assumptions 2 (`assum:hdm`) and 3 (`assum:eqp`), Remark 29 (`rom_regularity_of_hdm`),
  Lemma 1 (`hdm_diff_state_adjoint`, `hdm_diff_qoi_grad`), and Lemma 2
  (`eqp_diff_state_adjoint`, `eqp_diff_qoi_grad`) (Appendix A).
- `Papers/arxiv_2206_09942/ErrorEstimates.lean`: Theorem 1 (`qoi_error_bound_of_residuals`,
  `grad_error_bound_of_residuals`), exact ROM primal and adjoint recovery
  (`rom_primal_exact_of_mem_range`, `rom_adjoint_exact_of_mem_range`), Corollaries 1–3
  (`cor_qoi_errbnd`, `cor_qoi_grad_errbnd_l2`, `cor_qoi_grad_errbnd_linfty`,
  `cor_both_errbnd_l2`, `cor_both_errbnd_linfty`), and the Corollary 2 unit-coefficient
  counterexample (`cor_qoi_grad_errbnd_l2_unit_coeff_false`) (§3.3, Appendix B).
- `Papers/arxiv_2206_09942/GlobalConvergence.lean`: Quadratic hyperreduced trust-region model
  (`eqpQuadraticModel`), split tolerance error indicator (`eqpGradIndicator`,
  `eqpGradIndicator_le_of_strong_cond`, `asymptotic_grad_err_of_strong_cond`), ambient dimension
  rank bound (`rank_le_ambient_dim`), uniform EQP regularity (`UniformEQPAssumptions`), Theorem 2
  (`eqp_tr_global_convergence`), and a non-degenerate strictly inexact intended-domain witness
  (`eqp_tr_global_convergence_witness`) (§4).
- `PaperLib/Optimization/TrustRegion/InexactGradient.lean`: Reusable Hilbert-space trust-region
  convergence under inexact model gradients and asymptotic error bounds (Kouri et al. 2013,
  Theorem 4.3).
