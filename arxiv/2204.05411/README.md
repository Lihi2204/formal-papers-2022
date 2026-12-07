# Formalization of `arXiv:2204.05411`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for Multi-Objective Bayesian Optimization* by Jixiang Qing, Henry B. Moss, Tom Dhaene, and Ivo Couckuyt (`arXiv:2204.05411`, AISTATS 2023 accepted revision, updated 2023-02-21).

## Scope

- Every mathematical definition, identity, remark, lemma, proposition, and derivation in the AISTATS 2023 accepted revision of `arXiv:2204.05411` (updated 2023-02-21) is formalized and proved in `namespace Papers.arxiv_2204_05411` solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems.
- One minor sign-flip discrepancy in the Appendix E.2 Eq. (22) out-of-sample feasibility tail probability formula is documented with a formal counterexample and sharp repair in [Formalization Notes](#formalization-notes).
- Purely empirical benchmarking, runtime tables, hyperparameter sensitivity plots, and engineering design experiments (Section 5, Appendix B plots, Appendix E.1/E.3 tables, Appendices F–I) are not theorem-proving claims and are outside formal proof scope.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv_2204_05411.lean`](Papers/arxiv_2204_05411/) | Umbrella export module |
| [`Defs.lean`](Papers/arxiv_2204_05411/Defs.lean) | CMOO/MOO Pareto sets and frontiers (Section 2.1, Eq. 1), GP posterior mean/variance (Section 2.2, Eq. 2), dominated/non-dominated regions (Section 3.1, Fig. 1), acquisition functions, Gaussian product measures, axis-aligned boxes, frontier shifts, spacing shift, and sigmoid relaxation |
| [`VariationalBound.lean`](Papers/arxiv_2204_05411/VariationalBound.lean) | GP posterior covariance Schur complement, PSD/PD and Cholesky factor (Section 2.2, Eq. 2); variational lower bound of mutual information, exact KL gap identity, truncated conditional distribution, tightness characterization, and MOO/CMOO specializations (Section 3.1, Eq. 4–6) |
| [`BatchVariationalBound.lean`](Papers/arxiv_2204_05411/BatchVariationalBound.lean) | Batch variational lower bound and exact KL gap identity (Appendix C.1, Eq. 16–18), multivariate Gaussian Cholesky reparameterization (Appendix C.2, L826), and continuous Gaussian non-vacuity witnesses |
| [`MopiConnection.lean`](Papers/arxiv_2204_05411/MopiConnection.lean) | Generic MOO acquisition function (Appendix A, Eq. 15), Remark 1.1–1.2 maximizer equivalence with MOPI and MOPI × PoF (Section 3.1 & Appendix A), batch MOPI equivalence (Section 4.1, L479), Gaussian box/tail formulas and 2D hypervolume partition (Section 4, Eq. 7–9 & Fig. 1b–c), 1D batch specialization (Appendix C.1, Fig. 7), and Appendix E.2 Eq. (22) tail-sign discrepancy witness |
| [`ParallelBatch.lean`](Papers/arxiv_2204_05411/ParallelBatch.lean) | Batch event union decomposition (Section 4.1, Eq. 11–12 & Appendix C.1, Eq. 19–20), sigmoid relaxation bounds and sharp $\tau \to 0^+$ limit, diagonal/Cholesky reparameterization, and chain-rule differentiability for $\tilde{\alpha}_{\text{q-}\{\text{PF}\}^2\text{ES}}$ (Appendix C.2, L826) |
| [`SpacingLowerBound.lean`](Papers/arxiv_2204_05411/SpacingLowerBound.lean) | Unshifted finite-frontier overestimation (Section 4, L387), 2D Pareto frontier strict ordering and shift-invariance of `maxSpacingShift`, and Appendix D Lemma 1 (L924–926) and Lemma 2 (L934–937, including strict, bounding-box, and CMOO extensions) |
| [`SpacingPropAndWitnesses.lean`](Papers/arxiv_2204_05411/SpacingPropAndWitnesses.lean) | Appendix D Proposition 1 (L913–916, L953–955: pointwise, expectation, CMOO, and SLLN Monte Carlo limit as $|\tilde{\mathbf{F}}| \to \infty$), Algorithms 1–2 (`{PF}²ES-c` and `{PF}²ES-lb`, L976–1017), the $M = 3$ counterexample showing failure of `maxSpacingShift` containment for $M > 2$ (L955), and a continuous 2D Gaussian non-vacuity witness |

## Source & Attribution

- **Title**: *$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for Multi-Objective Bayesian Optimization*
- **Author(s)**: Jixiang Qing, Henry B. Moss, Tom Dhaene, Ivo Couckuyt
- **Copyright**: Copyright © 2022–2023 Jixiang Qing, Henry B. Moss, Tom Dhaene, Ivo Couckuyt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05411 (`arXiv:2204.05411v2`, AISTATS 2023 accepted revision, updated 2023-02-21; originally submitted 2022-04-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Appendix E.2, Eq. (22) (`arXiv:2204.05411`, AISTATS 2023 accepted revision) — Sign flip in the out-of-sample Gaussian feasibility probability**:
   - **Compiled statement**: In the out-of-sample recommendation problem (Eq. 22), the feasibility constraint for a Gaussian constraint posterior $g_c(\mathbf{x}) \sim \mathcal{N}(m^{M+c}, (\sigma^{M+c})^2)$ is written as
     $$1 - \Phi\!\left(\frac{m^{M+c} - \eta^c}{\sigma^{M+c}}\right) \ge C_{\mathrm{Fea}}$$
     (with $C_{\mathrm{Fea}} = 0.95$ and small positive tolerance $\eta^c$).
   - **Discrepancy**: For $g \sim \mathcal{N}(m, \sigma^2)$ with $\sigma > 0$, we have $1 - \Phi\!\left(\frac{m - \eta}{\sigma}\right) = \Phi\!\left(\frac{\eta - m}{\sigma}\right) = \mathbb{P}(g \le \eta)$, which is the probability of constraint *violation* rather than feasibility $\mathbb{P}(g \ge \eta)$.
   - **Formal counterexample**: `Papers.arxiv_2204_05411.errata_outOfSample_tail_sign_flip` (in `Papers/arxiv_2204_05411/MopiConnection.lean`, proved under standard Lean axioms) exhibits a strongly feasible Gaussian constraint $g \sim \mathcal{N}(5, 1)$ with $\eta = 0$ and $C_{\mathrm{Fea}} = 0.95$, proving $\mathbb{P}(g \ge 0) \ge 0.95$ while $1 - \Phi((5 - 0)/1) \le 1/25 < 0.95$.
   - **Repair**: The feasibility probability $\mathbb{P}(g \ge \eta)$ equals $\Phi\!\left(\frac{m - \eta}{\sigma}\right) = 1 - \Phi\!\left(\frac{\eta - m}{\sigma}\right)$, formally established in `Papers.arxiv_2204_05411.gaussianReal_Ici_real_eq_standardNormalCDF` and `Papers.arxiv_2204_05411.gaussianReal_Ici_real_eq_standardNormalCDF_sub`.
