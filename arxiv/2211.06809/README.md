# Formalization of `arXiv:2211.06809v1` — *Stochastic optimization: Glauber dynamics versus stochastic cellular automata*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, and Akira Sakai, *Stochastic optimization: Glauber dynamics versus stochastic cellular automata* ([arXiv:2211.06809v1](https://arxiv.org/abs/2211.06809), `arXiv:2211.06809v1`)
- **Source**: `ISCIE.tex`
- **Root module**: `Papers/arxiv_2211_06809.lean` (`Papers.arxiv_2211_06809`)
- **Reused upstream foundations**:
  - `PaperLib.Probability.StatisticalMechanics.IsingGlauber`
  - `PaperLib.Probability.MarkovChain.OcinneidePerturbation`
  - `PaperLib.Probability.MarkovChain.FiniteMixing`
  - `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`
- **Scope & Axioms**: All mathematical definitions, lemmas, and theorems in Sections 1–2 and the Max-Cut Ising equivalence of Section 3 Item 2 are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3 empirical Monte Carlo histograms and numerical success-rate tables ($N = 100$, $1000$ trials, $10^4$ steps) are empirical simulations outside the scope of formal mathematical proof.

## Formalization Notes

None. (See `## Formalization Notes`.)

## Source & Attribution

- **Title**: *Stochastic optimization: Glauber dynamics versus stochastic cellular automata*
- **Author(s)**: Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai
- **Copyright**: Copyright © 2022 Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06809 (`arXiv:2211.06809v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Ising Ground States, Zero-Temperature Gibbs Limit & Cavity Fields (`Hamiltonian.lean`)**:
   - Formalizes `IsIsingGroundState`, `isingMinEnergy`, `isingGroundStateFinset`, and the zero-temperature uniform ground-state distribution `isingGroundUniformVec` ($\pi^{\mathrm{G}}_\infty$), proving pointwise and total-variation convergence `tendsto_isingGibbsVec_atTop` and `tendsto_tvDistVec_isingGibbsVec_atTop` as $\beta \to +\infty$.
   - Formalizes local cavity fields `isingCavityField` ($\tilde h_x(\boldsymbol{\sigma}) = \sum_{y \in V} J_{x,y} \sigma_y + h_x$) and proves the exact single-site spin-flip energy increment `isingHamiltonian_isingFlipSite_sub` for symmetric zero-diagonal couplings.
2. **Pinned SCA and $\varepsilon$-SCA Transition Kernels & Stationary Distributions (`Dynamics.lean`)**:
   - Formalizes the pinned stochastic cellular automaton kernel `isingSCAMatrix` ($P^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$), the symmetric pairwise Hamiltonian `isingSCAPairEnergy` ($H^{\mathrm{SCA}}_{J, h, q}$), and the reversible stationary distribution `isingSCAGibbsVec` ($\pi^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$), establishing strict positivity, irreducibility, primitivity, reversibility (`isReversibleMeasure_isingSCAMatrix`), and uniqueness (`eq_isingSCAGibbsVec`).
   - Formalizes the attenuated $\varepsilon$-SCA flip probability `isingEpsFlipProb` ($p_x(\boldsymbol{\sigma})$), local transition rule `isingEpsSCALocalProb` ($\tilde p_{x, \varepsilon}$), and transition matrix `isingEpsSCAMatrix` ($P_{\beta, \varepsilon}$), proving the product factorization `isingEpsSCAMatrix_eq_prod_local`, the heat-bath Glauber identity `isingEpsFlipProb_eq_isingGlauberFlipRate`, existence and uniqueness of the stationary distribution `isingEpsSCAStationaryVec` via directed-tree weights (`treeWeightSum`), and the specialization `isingEpsSCAStationaryVec_one_eq_isingSCAGibbsVec` at $\varepsilon = 1$.
3. **Path-Coupling Rapid Mixing Bounds (`MixingTime.lean`)**:
   - Proves the hyperbolic tangent contraction inequalities `abs_tanh_add_sub_tanh_sub_le` ($|\tanh(a + b) - \tanh(a - b)| \le 2 \tanh |b|$) and `tanh_add_le_tanh_add_tanh` ($\tanh(u + v) \le \tanh u + \tanh v$ for $u, v \ge 0$), constructs the coordinatewise monotone coupling `prodBernoulliCoupling` with exact expected Hamming distance `sum_prodBernoulliCoupling_mul_hammingDist`, and proves $O(\log |V|)$ mixing-time upper bounds for both pinned SCA (`mixingTime_isingSCAMatrix_le`, Theorem 2.1) and $\varepsilon$-SCA (`mixingTime_isingEpsSCAMatrix_le`, Theorem 2.2) in the high-temperature Dobrushin regime, plus the $r = 0$ boundary cases.
4. **Spectral Pinning Threshold & Zero-Temperature SCA Limit (`ZeroTempLimit.lean`)**:
   - Defines $\lambda = \lambda_{\max}(-J)$ (`isingNegCouplingMaxEig`) via the spectral theorem for real Hermitian matrices, proves the Rayleigh quotient bound `sum_neg_coupling_mul_le`, and establishes the agreement-subcube decomposition `isingSCAPairEnergy_eq_subcube_avg_add`.
   - Proves that under $q_x \ge \lambda / 2$, $H^{\mathrm{SCA}}_{J, h, q}(\boldsymbol{\sigma}, \boldsymbol{\tau}) \ge E_{\min}$ (`isingMinEnergy_le_isingSCAPairEnergy`), every ground state has a constant positive number $m_0 > 0$ of minimizing partners (`exists_card_isingSCAPairEnergy_eq_isingMinEnergy_const`, handling both $\lambda > 0$ and $J = 0$), $\pi^{\mathrm{SCA}}_{\beta, \boldsymbol{q}} \to \pi^{\mathrm{G}}_\infty$ in total variation (`tendsto_tvDistVec_isingSCAGibbsVec_atTop`), and the quantitative adjacent-temperature total-variation variation bound `exists_isingSCAGibbsVec_tvDist_sub_le`.
5. **Simulated Annealing Weak Ergodicity for Pinned SCA (`InhomogeneousErgodicity.lean`, `SimulatedAnnealing.lean`)**:
   - Proves Dobrushin minorization contraction (`tvDistVec_vecMul_le_of_entry_ge`), the $O(1/k)$ telescoping ergodic convergence theorem (`tendsto_sup_tvDistVec_inhomogMarkovProd_of_doeblin`), the uniform Doeblin lower bound $P^{\mathrm{SCA}}_{\beta_t, \boldsymbol{q}}(\boldsymbol{\sigma}, \boldsymbol{\tau}) \ge 2^{-|V|} t^{-1}$ under $\beta_t = \log t / \Gamma$ (`isingSCAMatrix_isingAnnealingBeta_ge`), and uniform-over-initial-distribution simulated annealing convergence `tendsto_sup_tvDistVec_isingSCAMatrix_annealing` (Theorem 2.3), including the zero-Hamiltonian limit $\Gamma = 0$.
6. **Max-Cut Ising Equivalence, Joint Non-Vacuity & Pinning Sharpness (`MaxCutAndWitnesses.lean`)**:
   - Proves the exact affine identity $H_{J_G, 0}(\boldsymbol{\sigma}) = |E(G)| - 2 |\mathrm{cut}_G(\boldsymbol{\sigma})|$ (`isingHamiltonian_maxCutCouplingMatrix`) and ground-state equivalence (`isIsingGroundState_maxCutCouplingMatrix_iff`) for Max-Cut on simple graphs (Section 3 Item 2).
   - Exhibits a concrete joint non-vacuity witness on antiferromagnetic $K_3$ (`exists_joint_witness_triangle`, `joint_witness_triangle_bounds`) satisfying the hypotheses of Theorems 2.1, 2.2, and 2.3 simultaneously, and proves sharpness of the spectral pinning threshold $q_x \ge \lambda_{\max}(-J)/2$ below $1/2$ via period-2 deterministic flip oscillation on $K_2$ (`antiferro_fin_two_oscillation_of_lt_half`) and non-convergence to $\pi^{\mathrm{G}}_\infty$ on $K_2$ and $K_3$ (`tendsto_tvDistVec_isingSCAGibbsVec_dimerAntiferroJ_zero`, `tendsto_tvDistVec_isingSCAGibbsVec_triangleAntiferroJ_of_lt_half`).

## Source-to-Lean Correspondence

| Paper Item (`ISCIE.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1.1) (`\label{eq:Hamiltonian}`, lines 149–153) & $\pi^{\mathrm{G}}_\infty$ | `Hamiltonian.lean` | `IsIsingGroundState`, `isingMinEnergy`, `isingGroundStateFinset`, `isingGroundUniformVec`, `tendsto_isingGibbsVec_atTop`, `tendsto_tvDistVec_isingGibbsVec_atTop` |
| Sec. 1, Cavity fields $\tilde h_x(\boldsymbol{\sigma})$ (line 163) | `Hamiltonian.lean` | `isingCavityField`, `isingCavityField_isingFlipSite_same`, `isingCavityField_eq_sum_erase_add`, `isingCavityField_isingFlipSite_of_ne`, `isingHamiltonian_isingFlipSite_sub` |
| Sec. 1, Eq. (1.2)–(1.3) (`\label{eq:PSCAdef}`, lines 158–166) | `Dynamics.lean` | `isingSCALocalProb`, `isingSCAMatrix`, `isingSCAPairEnergy`, `isingSCABoltzmannWeight`, `isingSCAPartition`, `isingSCAGibbsVec`, `isReversibleMeasure_isingSCAMatrix`, `isStationaryMeasure_isingSCAMatrix`, `eq_isingSCAGibbsVec` |
| Sec. 1, Eq. (1.4)–(1.6) (`\label{eq:flipprobability}`, lines 173–188) | `Dynamics.lean` | `isingEpsFlipProb`, `isingEpsFlipProb_eq_isingGlauberFlipRate`, `isingEpsSCAMatrix`, `isingEpsSCALocalProb`, `isingEpsSCAMatrix_eq_prod_local`, `isingEpsSCAStationaryVec`, `isStationaryMeasure_isingEpsSCAStationaryVec`, `eq_isingEpsSCAStationaryVec`, `isingEpsSCAStationaryVec_one_eq_isingSCAGibbsVec` |
| Sec. 2, Theorem 2.1 (`\label{thm:mixing}`, lines 195–207) | `MixingTime.lean` | `tvDistVec_vecMul_pow_isingSCAMatrix_le`, `mixingTime_isingSCAMatrix_le`, `mixingTime_isingSCAMatrix_le_one_of_eq_zero` |
| Sec. 2, Theorem 2.2 (`\label{thm:emixing}`, lines 209–271) | `MixingTime.lean` | `abs_tanh_add_sub_tanh_sub_le`, `prodBernoulliCoupling`, `sum_prodBernoulliCoupling_mul_hammingDist`, `tvDistVec_vecMul_pow_isingEpsSCAMatrix_le`, `mixingTime_isingEpsSCAMatrix_le`, `mixingTime_isingEpsSCAMatrix_le_one_of_eq_zero` |
| Sec. 2, Theorem 2.3 (`\label{thm:SAforSCA}`, lines 275–288) | `ZeroTempLimit.lean`, `InhomogeneousErgodicity.lean`, `SimulatedAnnealing.lean` | `isingNegCouplingMaxEig`, `isingSCAPairEnergy_eq_subcube_avg_add`, `tendsto_tvDistVec_isingSCAGibbsVec_atTop`, `exists_isingSCAGibbsVec_tvDist_sub_le`, `inhomogMarkovProd`, `tendsto_sup_tvDistVec_inhomogMarkovProd_of_doeblin`, `isingAnnealingScale`, `isingAnnealingBeta`, `isingSCAMatrix_isingAnnealingBeta_ge`, `tendsto_sup_tvDistVec_isingSCAMatrix_annealing`, `tendsto_tvDistVec_vecMul_inhomogMarkovProd_isingSCAMatrix_annealing`, `tendsto_sup_tvDistVec_triangleAntiferroJ_annealing` |
| Sec. 2, Pinning-threshold oscillation below $\lambda/2$ (lines 290–292) | `MaxCutAndWitnesses.lean` | `dimerAntiferroJ`, `triangleAntiferroJ`, `antiferro_fin_two_oscillation_of_lt_half`, `tendsto_tvDistVec_isingSCAGibbsVec_dimerAntiferroJ_zero`, `tendsto_tvDistVec_isingSCAGibbsVec_triangleAntiferroJ_of_lt_half` |
| Sec. 3, Item 2, Max-Cut Ising formulation (line 300) | `MaxCutAndWitnesses.lean` | `maxCutCouplingMatrix`, `simpleGraphCutSize`, `isingHamiltonian_maxCutCouplingMatrix`, `isIsingGroundState_maxCutCouplingMatrix_iff` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2211_06809/Hamiltonian.lean` | 313 |
| `Papers/arxiv_2211_06809/Dynamics.lean` | 570 |
| `Papers/arxiv_2211_06809/MixingTime.lean` | 860 |
| `Papers/arxiv_2211_06809/ZeroTempLimit.lean` | 946 |
| `Papers/arxiv_2211_06809/InhomogeneousErgodicity.lean` | 545 |
| `Papers/arxiv_2211_06809/SimulatedAnnealing.lean` | 389 |
| `Papers/arxiv_2211_06809/MaxCutAndWitnesses.lean` | 863 |
| `Papers/arxiv_2211_06809.lean` | 115 |
| **Total (`Papers/arxiv-2211.06809*`)** | **4,601** |
