# Formalization of `arXiv:2209.02853`

Lean 4 formalization of John Carter, Daozhi Han, and Nan Jiang, *"Second Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics Equations"* (`arXiv:2209.02853`, *Journal of Scientific Computing*, 2023; DOI: `10.1007/s10915-022-02091-4`).

## Source & Attribution

- **Title**: *Second Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics Equations*
- **Author(s)**: John Carter, Daozhi Han, Nan Jiang
- **Copyright**: Copyright © 2023 John Carter, Daozhi Han, Nan Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02853 (`arXiv:2209.02853`); DOI: https://doi.org/10.1007/s10915-022-02091-4; Journal of Scientific Computing (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This development formalizes the complete mathematical content of Sections 1–4 and the analytical benchmark constructions of Section 5 of `MHD_submit.tex` on canonical `Mathlib`, `TauCeti`, and `PaperLib` Sobolev, saddle-point, and PDE carriers inside `namespace Papers.arxiv_2209_02853`:

- **Section 1 (Introduction)**: ensemble means, fluctuations, and maxima (`Defs.lean`); strong-form MHD equations (`eq:MHD`, in general dimension and 3D with explicit curl), shifted kinetic energy, GPAV auxiliary-variable pairs (`GPAVPair` and `quadraticGPAVPair`), continuous GPAV chain rule and repaired integration-by-parts energy identity on boxes, and strong-form Crank–Nicolson (`Algorithm 1` / `AlgoCN`) and BDF2 (`Algorithm 2` / `AlgoBDF2`) schemes (`ContinuousMHD.lean`).
- **Section 2 (Notation and preliminaries)**: space-time Sobolev norms (`Witnesses.lean`), weak MHD formulation on `SobolevH10Vec Ω` and `l2ZeroMeanSubmodule Ω`, regularized modified MHD equations (`eq:MHDmod`) and modified kinetic energy, and the full finite-element discretizations with artificial viscosity regularization — Crank–Nicolson (`Algorithm 3` / `AlgoCND`) and BDF2 (`Algorithm 4` / `AlgoBDFD`) (`DiscreteSchemes.lean`, `ContinuousMHD.lean`).
- **Section 3 (Stability of the method)**: general-forcing and zero-forcing one-step modified-energy identities, unconditional energy stability for Crank–Nicolson (`Theorem 3.1`, ), unconditional energy stability for BDF2 (`Theorem 3.2`, ), and the sharp quadratic GPAV analysis (`Stability.lean`).
- **Section 4 (Implementation)**: strong-form and weak Galerkin superposition splittings for Crank–Nicolson (`Algorithm 5` / `effAlgCN`) and BDF2 (`Algorithm 6` / `effAlgBDF2`), inhomogeneous Dirichlet boundary superposition (`Remark`, Section 4.1), unique solvability of both shared-operator Stokes-type subproblems via Brezzi's saddle-point theorem, scalar and auxiliary-variable updates, and guaranteed positivity at all timesteps (`Theorem 4.1` / , `Theorem 4.2`) (`ImplementationCN.lean`, `ImplementationBDF2.lean`).
- **Section 5 (Numerical tests)**: exact analytical benchmark fields for the convergence and stability tests (`convTestU`, `convTestP`, `convTestB`, `stabTestU0`, `stabTestP0`, `stabTestB0` in `ContinuousMHD.lean`), the traditional semi-implicit comparison scheme (`IsPrimitiveStep` for `\eqref{primitive}` in `DiscreteSchemes.lean`), and non-degenerate inhabitation witnesses on canonical bounded domains (`Witnesses.lean`, `DiscreteWitnesses.lean`). The empirical FEniCS convergence tables and chamber-flow simulation plots of Section 5 are computational experiments rather than theorems.

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2209_02853.lean` | Public re-export umbrella for `Papers.arxiv_2209_02853`. |
| `Papers/arxiv_2209_02853/Defs.lean` | Ensemble statistics, CN/BDF2 extrapolations and recovery maps, shifted energies, `GPAVPair` / `quadraticGPAVPair`, weak/FEM pairings, and boundary forcing `boundaryForcingTerm`. |
| `Papers/arxiv_2209_02853/ContinuousMHD.lean` | Strong MHD (`eq:MHD`), modified MHD (`eq:MHDmod`), continuous GPAV chain rule, repaired IBP energy identity on boxes, strong-form Algorithms 1–2, and Section 5 analytical test solutions. |
| `Papers/arxiv_2209_02853/DiscreteSchemes.lean` | Weak MHD formulation (`Section 2`), full finite-element Algorithms 3–4 (`IsAlgoCNDStep`, `IsAlgoBDFDStep`), and the Section 5.3 primitive scheme (`IsPrimitiveStep`). |
| `Papers/arxiv_2209_02853/Stability.lean` | Section 3 general-forcing and zero-forcing energy identities, `Theorem 3.1`, `Theorem 3.2`, and the sharp quadratic GPAV remark. |
| `Papers/arxiv_2209_02853/ImplementationCN.lean` | Section 4.1 Crank–Nicolson splitting (`Algorithm 5`), inhomogeneous Dirichlet superposition, Brezzi well-posedness, scalar updates, and `Theorem 4.1`. |
| `Papers/arxiv_2209_02853/ImplementationBDF2.lean` | Section 4.2 BDF2 splitting (`Algorithm 6`), Brezzi well-posedness, scalar updates, and `Theorem 4.2`. |
| `Papers/arxiv_2209_02853/Witnesses.lean` | Space-time Sobolev norms (`Section 2`), nontrivial finite-dimensional LBB pair on `unitBall2`, and continuous strong-form solution witnesses (2D, 3D, and modified MHD). |
| `Papers/arxiv_2209_02853/DiscreteWitnesses.lean` | Non-degenerate weak MHD solution witness, infinite Crank–Nicolson and BDF2 trajectory witnesses, and primitive-scheme step witness. |
| `Papers/arxiv_2209_02853/Errata.lean` | Explicit counterexamples on canonical carriers for the source discrepancies documented in `## Formalization Notes` below. |

## Paper-to-Lean Mapping

| Paper Reference (`MHD_submit.tex`) | Lean Declaration(s) (`Papers.arxiv_2209_02853.*`) |
| :--- | :--- |
| Eq. `\eqref{eq:MHD}` (L248–263) | `IsStrongMHDSolution`, `IsStrongMHD3DSolution` |
| Mean / fluctuation / max (L280–285) | `ensembleMean`, `ensembleFluctuation`, `ensembleMaxFluctuation`, `ensembleMeanFn`, `ensembleFluctuationFn`, `ensembleMaxFluctuationOn` |
| CN & BDF2 extrapolations (L287–291) | `cnAvg`, `cnExtrap`, `bdf2ExtrapHalf`, `bdf2ExtrapNext`, `bdf2Diff`, `bdf2RecoverR` |
| Shifted energy & GPAV pair (L294–306) | `shiftedEnergy`, `strongShiftedEnergy`, `GPAVPair`, `quadraticGPAVPair` |
| Continuous GPAV & IBP identity (L308–352) | `continuous_gpav_chain_rule`, `continuous_ibp_integrand_identity`, `continuous_ibp_energy_identity_repaired`, `continuous_modified_energy_identity` |
| Algorithm 1 (`AlgoCN`, L356–387) | `IsAlgoCNStep` |
| Algorithm 2 (`AlgoBDF2`, L390–424) | `IsAlgoBDF2Step` |
| Space-time norms (L432–439) | `spacetimeEssSupNorm`, `spacetimeLpNorm`, `spacetimeSupHkNorm`, `spacetimeLpHkNorm`, `spacetimeSupWkpNorm`, `spacetimeLpWkpNorm` |
| Weak MHD formulation (L447–453) | `IsWeakMHDState`, `IsWeakMHDSolution` |
| Algorithm 3 (`AlgoCND`, L469–506) | `IsAlgoCNDStep` |
| Algorithm 4 (`AlgoBDFD`, L510–547) | `IsAlgoBDFDStep` |
| Modified MHD & energy (`eq:MHDmod`, L566–585) | `IsStrongModifiedMHDSolution`, `modifiedKineticEnergy` |
| **Theorem 3.1** (, L591–615) | `theorem_3_1_stability_CN`, `theorem_3_1_stability_CN_init`, `theorem_3_1_stability_CN_of_F_pos`, `algoCND_forcing_energy_eq`, `algoCND_zero_forcing_energy_eq` |
| **Theorem 3.2** (, L618–641) | `theorem_3_2_stability_BDF2`, `theorem_3_2_stability_BDF2_of_F_pos`, `algoBDFD_forcing_energy_eq_repaired`, `algoBDFD_zero_forcing_energy_eq` |
| Quadratic GPAV remark (L643) | `bdf2_quadratic_nonneg_decay`, `bdf2_quadratic_pos_decay_of_ne_zero`, `bdf2_quadratic_pos_iff_ne_zero`, `bdf2_quadratic_zero_eq_zero` |
| Algorithm 5 (`effAlgCN`, L654–676) | `IsEffAlgoCNSubproblem1`, `IsEffAlgoCNSubproblem2`, `effAlgCN_superposition_equiv`, `isAlgoCNStep_of_effAlgCN`, `IsWeakEffAlgoCNSubproblem1`, `IsWeakEffAlgoCNSubproblem2`, `existsUnique_weakEffAlgoCNSubproblem1`, `existsUnique_weakEffAlgoCNSubproblem2`, `weak_effAlgCN_superposition` |
| Remark (inhomogeneous Dirichlet, L677–682) | `inhomog_dirichlet_superposition` |
| **Theorem 4.1** (, L702–709) | `theorem_4_1_posInCN`, `theorem_4_1_posInCN_init`, `theorem_4_1_posInCN_of_F_pos`, `effCNScalarXi`, `effCNUpdateR` |
| Algorithm 6 (`effAlgBDF2`, L713–732) | `IsEffAlgoBDF2Subproblem1`, `IsEffAlgoBDF2Subproblem2`, `effAlgBDF2_superposition_equiv`, `isAlgoBDF2Step_of_effAlgBDF2`, `IsWeakEffAlgoBDF2Subproblem1`, `IsWeakEffAlgoBDF2Subproblem2`, `existsUnique_weakEffAlgoBDF2Subproblem1`, `existsUnique_weakEffAlgoBDF2Subproblem2`, `weak_effAlgBDF2_superposition` |
| **Theorem 4.2** (BDF2 positivity, L753–760) | `theorem_4_2_posInBDF2`, `theorem_4_2_posInBDF2_init`, `theorem_4_2_posInBDF2_of_F_pos`, `effBDF2ScalarXi`, `effBDF2UpdateRStar`, `effBDF2UpdateR` |
| Sec. 5 test fields & primitive scheme (L766–774, L998–1004, L1035–1048) | `convTestU`, `convTestP`, `convTestB`, `stabTestU0`, `stabTestP0`, `stabTestB0`, `IsPrimitiveStep` |
| Non-vacuity witnesses | `witness_exists_lbb_pair`, `witness_strong_mhd_2d`, `witness_strong_mhd_3d`, `witness_modified_mhd_and_energy_identity`, `witness_weak_mhd_solution`, `witness_full_cn_trajectory`, `witness_full_bdf2_trajectory`, `witness_primitive_step` |

## Formalization Notes

Three minor source discrepancies in `MHD_submit.tex` (`arXiv:2209.02853`) affect intermediate equations or boundary remarks without invalidating Theorems 3.1, 3.2, 4.1, or 4.2. For each case, we formalized an explicit counterexample to the literal printed statement alongside the repaired identity/statement and all downstream proofs:

1. **Continuous integration-by-parts energy identity (`MHD_submit.tex:315–337, 342`)**:
   - In the intermediate reformulation (L325–326, L330), the viscous and pressure terms $\nu_j \Delta \boldsymbol{u}_j - \nabla p_j$ and $\gamma_j \Delta \boldsymbol{B}_j - \nabla \lambda_j$ are omitted from the left-hand side of L330, and the coupling factor $s$ is omitted in front of $\boldsymbol{B}_j \cdot \nabla \boldsymbol{B}_j$ (L315, L319, L325, L330, L342). In addition, L331 writes $\int_\Gamma B_S(\boldsymbol{u}_j, \boldsymbol{B}_j)\,d\Gamma$ even though L335–336 defines $B_S$ as already being the boundary integral over $\Gamma$.
   - Counterexamples to the literal printed expressions are proved in `Papers.arxiv_2209_02853.erratum1_unrepaired_ibp_missing_viscous_counterexample` and `Papers.arxiv_2209_02853.erratum1_unrepaired_ibp_missing_s_counterexample`.
   - The repaired identity restoring $\nu_j \Delta \boldsymbol{u}_j - \nabla p_j$, $\gamma_j \Delta \boldsymbol{B}_j - \nabla \lambda_j$, the coupling factor $s$, and the single boundary integral is proved in `Papers.arxiv_2209_02853.continuous_ibp_energy_identity_repaired` and `Papers.arxiv_2209_02853.continuous_modified_energy_identity`.

2. **BDF2 general-forcing identity (`MHD_submit.tex:630`)**:
   - Solving L625–626 for $\mathcal{F}(R_{j,h}^{*,n+3/2})$ yields numerator $\mathcal{F}(R_{j,h}^{*,n+1/2}) + |S_0|\Delta t$, matching the Crank–Nicolson formula (L604) and the BDF2 scalar update (L740). Line 630 prints $\mathcal{F}(R_{j,h}^{*,n+1/2}) + |S_0|$ without the factor $\Delta t$.
   - A counterexample for $\Delta t = 2$ and $S_0 > 0$ is proved in `Papers.arxiv_2209_02853.erratum2_bdf2_missing_dt_counterexample`.
   - The repaired identity with $|S_0|\Delta t$ is proved in `Papers.arxiv_2209_02853.algoBDFD_forcing_energy_eq_repaired`; Theorem 3.2 sets $S_0 = 0$ and is unaffected.

3. **Quadratic GPAV remark (`MHD_submit.tex:643`)**:
   - For $\mathcal{F}(\chi) = \chi^2$, line 643 states that `\eqref{FineqBDF}` (which includes the strict inequality $0 < \mathcal{F}(R_{j,h}^{*,n+3/2})$) holds regardless of whether $R_{j,h}^{*,1/2} > 0$. When $R_{j,h}^{*,1/2} = 0$, the update yields $\mathcal{F}(R_{j,h}^{*,n+3/2}) = 0$ at every step, so strict positivity fails while non-negativity and monotonicity $0 \le \mathcal{F}(R_{j,h}^{*,n+3/2}) \le \mathcal{F}(R_{j,h}^{*,n+1/2})$ still hold unconditionally.
   - A counterexample to strict positivity when $R_{j,h}^{*,1/2} = 0$ is proved in `Papers.arxiv_2209_02853.erratum3_quadratic_gpav_strict_pos_counterexample`.
   - The sharp repaired statements are proved in `Papers.arxiv_2209_02853.bdf2_quadratic_nonneg_decay`, `Papers.arxiv_2209_02853.bdf2_quadratic_pos_decay_of_ne_zero`, and `Papers.arxiv_2209_02853.bdf2_quadratic_pos_iff_ne_zero`.

4. **Notation normalizations in algorithm displays**:
   - Obvious typographical misprints in algorithm displays were normalized to match the surrounding proofs and consistent indices: L451 ($\nabla \boldsymbol{u}_j \to \nabla \boldsymbol{B}_j$ in the weak magnetic induction term), L492 ($\nabla \boldsymbol{v}_h \to \nabla \boldsymbol{u}_{j,h}^{n+1/2}$), L496 ($\tilde{\boldsymbol{B}}_{j,h}^{n+1} \to \tilde{\boldsymbol{B}}_{j,h}^{n+1/2}$), L524 ($n+1 \to n+3/2$ in `\eqref{scalarBDFD}`), L533/L537 ($\nabla \boldsymbol{v}_h, \nabla \boldsymbol{\chi}_h \to \nabla \boldsymbol{u}_{j,h}^{n+1}, \nabla \boldsymbol{B}_{j,h}^{n+1}$), L717/L719 (truncated $\Delta \to \Delta \tilde{\boldsymbol{u}}_j^{n+1}, \Delta \tilde{\boldsymbol{B}}_j^{n+1}$), and L727/L729 ($\hat{\cdot} \to \breve{\cdot}$ in Sub-problem 2 divergence constraints).
