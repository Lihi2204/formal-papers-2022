# Ill-Posedness for the Two-Component Degasperis–Procesi Equation in Critical Besov Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Ill-posedness for the two component Degasperis-Procesi equation in critical Besov space*
- **Author(s)**: Jinlu Li, Min Li, Weipeng Zhu
- **Copyright**: Copyright © 2022–2023 Jinlu Li, Min Li, Weipeng Zhu (preprint `arXiv:2204.14151v1` submitted 2022-04-29; published journal version 2023; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.14151 (`arXiv:2204.14151v1`, submitted 2022-04-29); published in *Monatshefte für Mathematik* (2023), DOI: https://doi.org/10.1007/s00605-023-01882-7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Formalization Attribution & License**: Formalized in Lean 4 by Google DeepMind / The Formal Papers contributors and released under the Apache 2.0 License.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization (namespace `Papers.arxiv_2204_14151`) of Li–Li–Zhu (`arXiv:2204.14151v1`), proving norm inflation and Hadamard ill-posedness in the critical Besov space $B^1_{\infty,1}(\mathbb{R}) \times B^0_{\infty,1}(\mathbb{R})$ for the coupled two-component Degasperis–Procesi equation:

$$\begin{cases}
\partial_t m + 3 m u_x + m_x u + \rho \rho_x = 0, & m = u - u_{xx}, \\
\partial_t \rho + u \rho_x + 2 u_x \rho = 0,
\end{cases}$$

and its equivalent nonlocal hyperbolic form

$$\begin{cases}
\partial_t u + u u_x = -\partial_x (1 - \partial_x^2)^{-1}\!\left(\tfrac{3}{2} u^2 + \tfrac{1}{2} \rho^2\right), \\
\partial_t \rho + u \rho_x = -2 u_x \rho.
\end{cases}$$

Following Theorem 1.1 and Remark 1.1 of the paper, `norm_inflation_twoComponentDP`, `norm_inflation_twoComponentDP_hamiltonian`, and `norm_inflation_twoComponentDP_velocity` construct smooth Schwartz initial data $(u_0, \rho_0) \in H^3(\mathbb{R}) \times H^2(\mathbb{R})$ with $\|u_0\|_{B^1_{\infty,1}} + \|\rho_0\|_{B^0_{\infty,1}} \le (\log\log n)^{-1}$, prove existence and uniqueness of the solution $(u, \rho) \in C([0, 1]; H^3 \times H^2)$ on $[0, 1]$ (via the Yan–Yin local well-posedness and $W^{1,\infty} \times L^\infty$ continuation pillars in `PaperLib.Analysis.PDE.TwoComponentDP.WellPosedness` together with the proved energy uniqueness and Riccati a priori bootstrap), and show $\|u(t_0)\|_{B^1_{\infty,1}} + \|\rho(t_0)\|_{B^0_{\infty,1}} \ge \log\log n$ at some $t_0 \in (0, (\log n)^{-1}]$, yielding Hadamard discontinuity at $(0, 0)$ (`hadamard_illPosedness_twoComponentDP`).

Note on Fourier and Besov normalizations: `Mathlib`'s Fourier transform uses $e^{-2\pi i x \xi}$, so the oscillatory carrier in `InitialData.lean` uses $\sin(2\pi \cdot \frac{17}{24} x)$ and $\sin(2\pi \cdot \frac{17}{12} 2^n x)$ to place frequencies in the exact same dyadic bands. In `TauCeti.BesovSpace`, block $k = j + 1$ ($j \ge 0$) carries weight $2^{s(j+1)}$ rather than $2^{sj}$; for $s = 0$ the norms coincide identically, while for $s = 1$ the `TauCeti` norm is $2$ times the $j \ge -1$ norm. `norm_inflation_twoComponentDP_velocity` establishes the factor-$2$ lower bound $2 \log\log n \le \|u(t_0)\|_{B^1_{\infty,1}}$ with $u_0 = 0$, so Theorem 1.1 holds simultaneously under both conventions.

## Section-to-Module Map

All paper-specific declarations live in the Lean namespace `Papers.arxiv_2204_14151`.

| Source section / result | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 2: Inhomogeneous Littlewood–Paley decomposition & Besov spaces | `Papers/arxiv_2204_14151/LittlewoodPaley.lean` | `paperBall`, `paperAnnulus`, `paperChi`, `paperPhi`, `paperBlock`, `paperChi_add_tsum_paperPhi`, `tendsto_sum_paperBlock_Icc` |
| Section 2: Besov embeddings, derivative operator, $\Delta_{-1}$ truncation, Lipschitz & commutator helpers | `Papers/arxiv_2204_14151/BesovOperators.lean` | `lpToBesov0CLM`, `besovDeriv1DCLM`, `besovTruncZeroCLM`, `exists_lipschitz_rep_of_isVanishingOn_fourier_1d`, `exists_lp_commutator_block_le` |
| Section 2: Lemma 2.1 (Bernstein inequalities) | `Papers/arxiv_2204_14151/Bernstein.lean` | `bernstein_ball`, `bernstein_annulus`, `exists_paraproduct_lp_besov_one` |
| Section 2: Lemma 2.2 (Besov commutator estimate) | `Papers/arxiv_2204_14151/Commutator.lean` | `exists_besov_commutator_nat_le`, `exists_besov_commutator_le` |
| Section 3.1: Initial data $(u_0, \rho_0)$, Lemma 3.1, Lemma 3.2 | `Papers/arxiv_2204_14151/InitialData.lean` | `theta`, `phi`, `indexSetN`, `besovWindowNorm`, `uZeroWkp`, `rhoZeroWkp`, `rhoZeroBesov`, `exists_rhoZero_linfty_and_besov_le`, `exists_besovWindowNorm_rhoZeroSq_ge` |
| Section 1 & 3.2: Sobolev/Besov bridges, Helmholtz Green kernel, $W^{1,\infty}$ / $L^\infty$ algebra | `Papers/arxiv_2204_14151/EquationsAndFlow.lean` | `RealHk`, `lInftyNormHk`, `w1InftyNormH3`, `realHk3ToBesov1`, `realHk2ToBesov0`, `lInftyNormHk_helmholtzResolvent1D_le`, `lInftyNormHk_helmholtzDerivResolvent1D_le` |
| Section 3.2: Nonlocal operators $F, E, G$, lower bound (3.14) and commutator bounds (3.15) / Step 2 | `Papers/arxiv_2204_14151/Nonlinearities.lean` | `dpNonlinF`, `dpNonlinE`, `dpNonlinG`, `exists_block_dpNonlinF_le`, `exists_besov1_inf_dpNonlinE_le`, `exists_block_dpNonlinG_le`, `exists_window_dpNonlinE_rhoZero_ge`, `exists_realHk_commutator_l1_le`, `exists_realHk_commutator_dpNonlinE_le` |
| Section 1 & 3.2: Systems (1.1)–(1.2), uniqueness, Lagrangian flow $\psi$ (3.7), Duhamel formula (3.9), transport equation (3.17) | `Papers/arxiv_2204_14151/LagrangianFlow.lean` | `IsTwoComponentDPSolutionOn`, `IsTwoComponentDPHamiltonianSolutionOn`, `isTwoComponentDPSolutionOn_iff`, `eqOn_of_isTwoComponentDPSolutionOn`, `lagrangianFlow`, `lagrangianFlowEquiv`, `lpBlockEval_comp_lagrangianFlow_eq_integral`, `hasDerivWithinAt_dpNonlinE` |
| Section 3.2: A priori estimates (3.10)–(3.11), small-data existence on $[0, 1]$, and Step 2 perturbation bound | `Papers/arxiv_2204_14151/APriori.lean` | `apriori_w1Infty_add_linfty_le`, `apriori_u_linfty_le_of_u0_zero`, `existsUnique_twoComponentDPSolutionOn_of_small_w1Infty`, `exists_step2_dpNonlinE_diff_le` |
| Section 1 & 3.2: Step 1 combined lower bound, Theorem 1.1 (norm inflation), and Remark 1.1 (Hadamard ill-posedness) | `Papers/arxiv_2204_14151/NormInflation.lean` | `exists_step1_window_lower_bound`, `norm_inflation_twoComponentDP_velocity`, `norm_inflation_twoComponentDP_hamiltonian`, `norm_inflation_twoComponentDP`, `hadamard_illPosedness_twoComponentDP_hamiltonian`, `hadamard_illPosedness_twoComponentDP` |
| Shared PDE carriers, Helmholtz resolvents, uniqueness, and Yan–Yin well-posedness | `PaperLib/Analysis/PDE/TwoComponentDP/*.lean` | `PDE.TwoComponentDP.RealHk`, `PDE.TwoComponentDP.IsSolutionOn`, `PDE.TwoComponentDP.IsHamiltonianSolutionOn`, `PDE.TwoComponentDP.eqOn_of_isHamiltonianSolutionOn_Icc`, `PDE.TwoComponentDP.exists_solutionOn_Icc_zero_one_of_small_w1Infty` |
| Top-level export | `Papers/arxiv_2204_14151.lean` | Re-exports all ten submodules |

## Formalization Notes

None.
