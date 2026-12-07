> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Communication Optimal Transport Approach to the Computation of Rate Distortion Functions*
- **Author(s)**: Shitong Wu, Wenhao Ye, Hao Wu, Huihui Wu, Wenyi Zhang, Bo Bai
- **Copyright**: Copyright © 2022 Shitong Wu, Wenhao Ye, Hao Wu, Huihui Wu, Wenyi Zhang, Bo Bai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.10098 (`arXiv:2212.10098v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

# Formalization of `arXiv:2212.10098v1`

Lean 4 formalization of Shitong Wu, Wenhao Ye, Hao Wu, Huihui Wu, Wenyi Zhang, and Bo Bai,
*A Communication Optimal Transport Approach to the Computation of Rate Distortion Functions*
(`arXiv:2212.10098v1`), built on canonical finite-alphabet discrete rate-distortion carriers
(`InformationTheory.DiscreteChannel`, `PMF`, `InformationTheory.channelOutputPMF`,
`InformationTheory.channelMutualInfoNat`, `InformationTheory.expectedDistortion`,
`InformationTheory.rdFeasibleChannels`, and `InformationTheory.rateDistortion`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [Papers/arxiv_2212_10098.lean](Papers/arxiv_2212_10098/): Root umbrella re-exporting all formalization modules.
- [CommOTModel.lean](Papers/arxiv_2212_10098/CommOTModel.lean): Communication Optimal Transport (CommOT) primal objective and feasible set (Section II, eqs. (1)–(3)), automatic output-marginal simplex normalization, Kullback–Leibler divergence identity for auxiliary marginals, and exact infimal equivalence `commOTRateDistortion_eq_rateDistortion` and `classicalRDMatrixRateDistortion_eq_commOTMatrixRateDistortion` with the classical rate-distortion problem (Sections II and III-C).
- [AlternatingSinkhorn.lean](Papers/arxiv_2212_10098/AlternatingSinkhorn.lean): CommOT Lagrangian (Section III, eq. (4)), partial derivatives with respect to transition probabilities $w_{ij}$ and auxiliary marginals $r_j$, exponential Gibbs–Sinkhorn parameterization $w_{ij} = \phi_i K_{ij} \psi_j r_j$ (Section III-A, eq. (5)), equivalence to the Sinkhorn scaling fixed-point equations (eqs. (6)–(7)), Algorithm 1 objective simplification, strict antitonicity and root uniqueness of the distortion dual function $G(\lambda)$ (eq. (8)), and strict antitonicity together with existence and uniqueness of the root of the rational dual function $F(\eta)$ in $(\max_j \beta_j, +\infty)$ (Section III-B, eqs. (9)–(10)).
- [KKTAndExamples.lean](Papers/arxiv_2212_10098/KKTAndExamples.lean): Karush–Kuhn–Tucker (KKT) absolute residual functionals $r_\psi, r_\phi, r_\lambda, r_\eta$ (Section IV-B), primal CommOT feasibility and global optimality from vanishing KKT residuals (`commOTMatrixObj_le_of_kkt`), and the $2 \times 3$ bifurcation benchmark problem (Section IV-C, proving `commOTRateDistortion_bifurcation_eq_zero_of_le` for $D \ge 0.3$).

## Scope

The formalization proves the CommOT/RD model equivalences, Lagrangian partial derivatives, Gibbs–Sinkhorn scaling characterizations, strict antitonicity and root uniqueness for $G(\lambda)$, strict antitonicity together with pole-interval root existence and uniqueness for $F(\eta)$, KKT residual characterizations and global optimality, and the zero-rate threshold $R(D) = 0$ for $D \ge 0.3$ on the $2 \times 3$ benchmark problem from Sections II–IV of `arXiv:2212.10098v1`, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

The following items from the paper are outside the scope of this formalization:

- **Root existence for $G(\lambda)$**: For the distortion dual function $G(\lambda)$ (eq. (8)), only strict antitonicity on $\mathbb{R}$ and root uniqueness (`distortionDualFn_root_unique`) are proved; existence of a root $\lambda \in \mathbb{R}^+$ is not formalized.
- **Algorithm 1 iterative loop and convergence**: The iterative Alternating Sinkhorn loop in Algorithm 1, step-wise feasibility of Sinkhorn iterations, and convergence of the iterates are not formalized (only the per-step stationarity equations, objective simplification, and KKT optimality of stationary points are proved).
- **Direct `sInf` bridge between canonical and matrix-coordinate models**: We prove exact infimal equivalence on canonical channels (`commOTRateDistortion_eq_rateDistortion`), exact infimal equivalence in matrix coordinates (`classicalRDMatrixRateDistortion_eq_commOTMatrixRateDistortion`), and the pointwise objective bridge (`classicalRDMatrixObj_channel_eq_channelMutualInfoNat`), without separately stating a direct `sInf` equality between `commOTRateDistortion` and the matrix-coordinate `sInf` of `commOTMatrixObj`.
- **Bifurcation thresholds and linear segment (Section IV-C)**: For the $2 \times 3$ benchmark example, only the zero-rate bound $R(D) = 0$ for $D \ge 0.3$ (`commOTRateDistortion_bifurcation_eq_zero_of_le`) is proved; the bifurcation points $D_1 \approx 0.14$ and $D_2 \approx 0.25$ and the linear-segment behavior between them are not formalized.
- **Empirical evaluations (Section IV)**: Numerical experiments, wall-clock timings, iteration plots, and floating-point residual trajectories are outside the scope of formal proof.

## Divergences and Scope Clarifications

Where the formalization makes implicit regularity conditions explicit or repairs minor omissions in the source preprint, those adjustments are recorded below:

1. **Nondegeneracy hypothesis for $G'(\lambda) < 0$ (Section III-A, eq. (8))**: The paper states unconditionally that $G'(\lambda) = -\sum_{i,j} \phi_i \psi_j p_i r_j d_{ij}^2 \mathrm{e}^{-\lambda d_{ij}} < 0$. If no active entry has positive weights and nonzero distortion, then $G'(\lambda) = 0$ identically and roots of $G(\lambda) = 0$ need not be unique. In `AlternatingSinkhorn.lean`, `distortionDualFnDeriv_nonpos` and `antitone_distortionDualFn` hold for all $\phi, \psi, r \ge 0$, while `distortionDualFnDeriv_neg`, `strictAnti_distortionDualFn`, and `distortionDualFn_root_unique` add the explicit nondegeneracy hypothesis `hact : ∃ x y, 0 < φ x ∧ 0 < ψ y ∧ 0 < (p x).toReal ∧ 0 < r y ∧ d x y ≠ 0`.
2. **Column-weight positivity typo and nonemptiness for $F(\eta)$ (Section III-B, eqs. (9)–(10))**: In Section III-B, the source paper states the positivity condition as $\sum_i w_{ij} p_j > 0$, which is an index typo for $\sum_i w_{ij} p_i > 0$. In `AlternatingSinkhorn.lean`, `existsUnique_root_marginalDualFn_Ioi` (and its supporting lemmas `marginalDualFnDeriv_neg_on_Ioi`, `strictAntiOn_marginalDualFn_Ioi`, `exists_marginalDualFn_pos_right`, `exists_marginalDualFn_neg_large`, and `r_pos_and_sum_one_of_marginalDualFn_eq_zero`) uses the corrected hypothesis `∀ y : Y, 0 < ∑ x : X, w x y * (p x).toReal` together with `[Nonempty Y]` so that $\max_{j \in \mathcal{Y}} \beta_j$ (`betaMax`) is well-defined.
3. **Support assumption in the KL-divergence identity (Sections II and III-C)**: In `CommOTModel.lean`, `commOTObjective_sub_channelMutualInfoNat_eq_discreteKLDiv` includes the explicit support assumption `hsupp : ∀ y : Y, channelOutputPMF p W y ≠ 0 → r y ≠ 0`, ensuring that the identity $\mathrm{commOTObjective}(p, W, r) - I(X; Y) = D_{\mathrm{KL}}(pW \Vert r)$ holds genuinely in $\mathbb{R}$ without relying on Lean's `Real.log 0 = 0` convention.
4. **Interior positivity conditions for log differentiation and Sinkhorn scaling (Section III-A–B, eqs. (4)–(9))**: Standard interior non-vanishing/positivity assumptions (`w x₀ y₀ ≠ 0`, `r y₀ ≠ 0`, `0 < (p x).toReal`, `0 < w x y`, `0 < r y` or `r y ≠ 0`, and `eta ≠ β y`) are stated explicitly in the corresponding derivative and factorization theorems in `AlternatingSinkhorn.lean`.
