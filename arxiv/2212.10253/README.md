# Material Surfaces in Stochastic Flows: Integrals of Motion and Intermittency

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin, *"Material surfaces in stochastic flows: integrals of motion and intermittency"* (`arXiv:2212.10253v1`).

## Source & Attribution

- **Title**: *Material surfaces in stochastic flows: integrals of motion and intermittency*
- **Author(s)**: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K. P. Zybin
- **Copyright**: Copyright © 2022 A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K. P. Zybin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.10253 (`arXiv:2212.10253v1`); DOI: https://doi.org/10.1103/PhysRevE.107.L023101; *Phys. Rev. E* **107**, L023101 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. In keeping with Section IV of the preprint—which takes the large-deviations generalized Lyapunov exponent (Eq. (11)) and the isotropic cumulant-generating-function shift identity (Eq. (12), cited from Il'yn–Sirota–Zybin 2016 and 2022) as its statistical starting point—these two asymptotic properties are formulated explicitly as hypotheses on the cumulant generating function $w_A$ and moment asymptotics, while every algebraic, geometric, differential, convex-analytic, combinatorial, recursive, and 3-dimensional theorem of Sections II–VI is proved unconditionally under standard Lean axioms.

## Section-to-Module Mapping

| Paper Section & Equations (`arXiv:2212.10253v1`) | Lean Module (`Papers.arxiv_2212_10253`) | Key Declarations |
|:--- |:--- |:--- |
| **Sec. II**: Lagrangian flow, Cartan $k$-forms & norms (Eqs. (1)–(5)) | `CartanEvolution` | `IsLagrangianFlow`, `cartanVector`, `cartanForm`, `cartanGram`, `cartanFormNorm`, `IsLagrangianFlow.det_eq_one_of_trace_eq_zero` |
| **Sec. II.A**: Note on intermittency (decay on $(-d, 0)$, growth on $(-\infty, -d) \cup (0, \infty)$) | `IntermittencyAndRecursion` | `cartanMomentGrowthRate`, `cartanMomentGrowthRate_neg_dim`, `intermittency_exponent_sign` |
| **Sec. II & VI**: Hypersurface density representation (Eqs. (8), (17)) | `IntermittencyAndRecursion` | `surfaceDensity`, `surfaceDensity_integral_eq`, `surfaceDensity_normalized_integral_eq` |
| **Sec. III**: Iwasawa decomposition $\mathbf{Q} = \mathbf{R}\mathbf{D}\mathbf{Z}$ & norm factorization (Eq. (9)) | `CartanEvolution` | `cartanFormNorm_eq_prod_iwasawaDiag`, `iwasawaDiag_zero_eq_cartanFormNorm`, `iwasawaDiag_succ_eq_div_cartanFormNorm` |
| **Sec. IV**: Iwasawa diagonal ODE & exponential integral (Eq. (10)) | `CartanEvolution` | `hasDerivAt_iwasawaDiag_eq_diag_conj`, `iwasawaDiag_eq_exp_integral` |
| **Sec. IV–V**: Fenchel–Legendre GLE & isotropic shift (Eqs. (11)–(15)) | `UniversalInvariants` | `gleFromAction`, `isotropicShiftVec`, `isotropicGle`, `isotropicGle_permDiagExp_eq_zero` |
| **Sec. V**: Monomial conversion, $d! - 1$ distinct invariants & $d - 1$ cyclic integrals (Eqs. (6), (7), (16)) | `CartanEvolution`, `UniversalInvariants` | `prod_iwasawaDiag_zpow_eq_cartanFormNorm_incompressible`, `asymptotic_incompressible_cartan_invariant`, `permCartanExp_injective`, `card_nontrivial_permCartanExp`, `cyclicPerm_cartanExp` |
| **Sec. VI**: $(d \to d+1)$ cyclic-insertion recursion, 3D classification & moment-ratio invariants | `IntermittencyAndRecursion` | `liftPerm`, `cyclicInsertPerm`, `recurrent_beta_lt`, `recurrent_beta_at`, `recurrent_beta_gt`, `sum_weighted_fullPermExp`, `cyclicInsertPerm_bijective`, `threeDim_invariants_classification`, `asymptotic_moment_ratio_invariant` |
