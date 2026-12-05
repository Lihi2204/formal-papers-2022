# Formalization of `arXiv:2206.09942`

Lean 4 formalization of the mathematical theory in Tianshu Wen and Matthew J. Zahr,
*A globally convergent method to accelerate large-scale optimization using on-the-fly model
hyperreduction: application to shape optimization* (`arXiv:2206.09942`,
DOI `10.1016/j.jcp.2023.112082`).

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled source of
Tianshu Wen and Matthew J. Zahr, *A globally convergent method to accelerate large-scale
optimization using on-the-fly model hyperreduction: application to shape optimization*
(`arXiv:2206.09942`, DOI `10.1016/j.jcp.2023.112082`).

### 1. Norm mismatch on the gradient-reconstruction tolerance in Corollary 1.2

- **Location**: `hyperreduction.tex:323` (`eqn:eqp:rescon`), `hyperreduction.tex:480-493`
  (Corollary 1.2, `cor:qoi_grad_errbnd`, equation `eqn:eqp:qoi_grad_errbnd2`),
  `hyperreduction.tex:495-503` (Corollary 1.3, `cor:both_errbnd`), `appendix.tex:284-291`,
  and `trammo.tex:173-177, 267-275`.
- **Note**: The gradient-reconstruction EQP constraint
  $\mathcal{C}^{\mathrm{ga}}_{\Phi,\Xi,\delta_{\mathrm{ga}}}$ in `eqn:eqp:rescon`
  (`hyperreduction.tex:323`) bounds the $\ell_\infty$ norm
  $$\|\hat g_\Phi^\lambda(\hat\lambda_\Phi^\star(\mu), \hat y_\Phi^\star(\mu), \mu)
    - \tilde g_\Phi^\lambda(\hat\lambda_\Phi^\star(\mu), \hat y_\Phi^\star(\mu), \mu; \rho)\|_\infty
    \le \delta_{\mathrm{ga}},$$
  whereas Corollary 1.2 (`eqn:eqp:qoi_grad_errbnd2`) and its proof (`appendix.tex:287-289`)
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
  HDM/EQP system satisfying all of Assumptions A.1 and A.2 with an LP-optimal weight vector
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

## Source & Attribution

- **Title**: *A globally convergent method to accelerate large-scale optimization using on-the-fly model hyperreduction: application to shape optimization*
- **Author(s)**: Tianshu Wen, Matthew J. Zahr
- **Copyright**: Copyright © 2022 Tianshu Wen, Matthew J. Zahr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09942 (`arXiv:2206.09942`); DOI: https://doi.org/10.1016/j.jcp.2023.112082; *Journal of Computational Physics* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, remarks, lemmas, theorems, and corollaries in Sections 2–4 and
Appendices A–B of `arXiv:2206.09942` are formalized and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or unproved assumptions.
Section 5 (`numexp.tex`) and Section 6 (`conclusion.tex`) consist of empirical CFD shape
optimization experiments and concluding discussion and contain no formal mathematical claims.

The general Hilbert-space trust-region convergence theorem for models with inexact gradients and
asymptotic error bounds (Algorithm 1 and Assumption 1 of `trammo.tex`, citing Kouri et al. 2013,
Theorem 4.3) is proved in the reusable `PaperLib` leaf
`PaperLib/Optimization/TrustRegion/InexactGradient.lean` and instantiated here on
`EuclideanSpace ℝ (Fin Nμ)`.

### Source Discrepancy Note (Corollary 1.2)

In Corollary 1.2 (`cor:qoi_grad_errbnd`, `hyperreduction.tex:480-493`) and Corollary 1.3
(`cor:both_errbnd`), the EQP gradient-reconstruction constraint (`hyperreduction.tex:323`) bounds
the $\ell_\infty$ norm while the conclusion is stated in the ambient Euclidean $\ell_2$ norm with
coefficient $1$ on $\delta_{\mathrm{ga}}$. For $N_\mu \ge 2$, the literal unit coefficient fails
in $\ell_2$ norm (`Papers.arxiv_2206_09942.cor_qoi_grad_errbnd_l2_unit_coeff_false`). We prove
both the sharp repaired Euclidean bound with $\sqrt{N_\mu}\,\delta_{\mathrm{ga}}$
(`cor_qoi_grad_errbnd_l2`, `cor_both_errbnd_l2`) and the literal unit-coefficient $\ell_\infty$
bound (`cor_qoi_grad_errbnd_linfty`, `cor_both_errbnd_linfty`). Theorem 2 (`eqn:tr:inf_mk`) holds
verbatim; see `## Formalization Notes` for full details.

## Module Map

- `Papers/arxiv_2206_09942.lean`: Public umbrella importing all six modules below.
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
  Assumptions A.1 (`assum:hdm`) and A.2 (`assum:eqp`), Remark A.1 (`rom_regularity_of_hdm`),
  Lemma A.1 (`hdm_diff_state_adjoint`, `hdm_diff_qoi_grad`), and Lemma A.2
  (`eqp_diff_state_adjoint`, `eqp_diff_qoi_grad`) (Appendix A).
- `Papers/arxiv_2206_09942/ErrorEstimates.lean`: Theorem 1 (`qoi_error_bound_of_residuals`,
  `grad_error_bound_of_residuals`), exact ROM primal and adjoint recovery
  (`rom_primal_exact_of_mem_range`, `rom_adjoint_exact_of_mem_range`), Corollaries 1.1–1.3
  (`cor_qoi_errbnd`, `cor_qoi_grad_errbnd_l2`, `cor_qoi_grad_errbnd_linfty`,
  `cor_both_errbnd_l2`, `cor_both_errbnd_linfty`), and the Corollary 1.2 unit-coefficient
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
