# Twisted quantum walks, generalised Dirac equation and Fermion doubling

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in *Twisted quantum walks, generalised Dirac equation and Fermion doubling* by Nicolas Jolly and Giuseppe Di Molfetta (`arXiv:2212.13859`, DOI `10.1140/epjd/s10053-023-00659-9`).

All analytical definitions, propositions, theorems, and corollaries across Sections 2–4 and Annex Sections 5.1–5.4 are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Discrete-time numerical plots and empirical convergence heuristics (such as Figs. 6–11 and the $\tau_{5\%}$ simulation observations in Annex Sections 5.3–5.4) are experimental simulations rather than formal theorems and are outside the scope of theorem proving.

## Source & Attribution

- **Title**: *Twisted quantum walks, generalised Dirac equation and Fermion doubling*
- **Author(s)**: Nicolas Jolly, Giuseppe Di Molfetta
- **Copyright**: Copyright © 2022 Nicolas Jolly, Giuseppe Di Molfetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13859 (`arXiv:2212.13859v3`); DOI: https://doi.org/10.1140/epjd/s10053-023-00659-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Modules

All declarations live in `namespace Papers.arxiv_2212_13859` and are exported via `Papers.arxiv_2212_13859` (`Papers/arxiv_2212_13859.lean`).

| Module | Source sections (`main.tex`) | Key definitions & results |
| :--- | :--- | :--- |
| `Model.lean` | §2, §3.1 (`118–154`, `205–214`) | `sigmaX`, `sigmaY`, `sigmaZ` (via `TauCeti.pauli`), `rotX`, `rotY`, `rotZ`, `coinOp`, `massOp`, `shiftOp`, `latticeWalkG`, `fourierTransform_latticeWalkG`, `twistedWalkG`, `twistedWalkU`, `su2_trace_real_and_bound`, `su2_charpoly_roots`, `effectiveSpectrum` |
| `HomogeneousYY.lean` | §3 (`155–285`) | `coinAlphaYY`, `coinBetaYY`, `walkGY`, `walkYY`, `walkGY_sq_sub_one`, `trace_walkGY`, `d0YY`, `trace_half_walkYY_eq`, `d0YY_add_pi`, `d0YY_symmetric_iff`, `hamiltonianYY`, `tendsto_effectiveSpectrum_walkYY`, `tendsto_continuousHamiltonian_walkYY`, `hasDerivAt_continuousEvolutionYY` |
| `AlternateXI.lean` | §4 (`319–384`) | `walkGXI1`, `walkGXI2`, `walkXI`, `d0XI`, `walkGXI1_sub_walkGXI2`, `trace_half_walkXI_eq`, `effectiveSpectrum_walkXI_pi_div_two`, `hamiltonianXI`, `tendsto_effectiveSpectrum_walkXI`, `tendsto_continuousHamiltonian_walkXI`, `hasDerivAt_continuousEvolutionXI` |
| `ContinuousLimitExpansion.lean` | Annex §5.1, §5.2.1–5.2.2 (`472–511`, `555–769`) | `HomogeneousYParams`, `section3Params`, `generalGY`, `generalUYY`, `HasSecondOrderExpansion`, `hasSecondOrderExpansion_generalUYY`, `tendsto_generalUYY_iff`, `det_constraint_of_U0`, `U12_eq_split_of_U0`, `case1_fixed_theta_constraints`, `case1_no_free_theta`, `case1_angle_constraints_iff`, `case1_hamiltonian_dirac` |
| `ContinuousLimitTheorem.lean` | Annex §5.1 Thm & Cor, §5.2.3 (`512–553`, `771–846`) | `HasFreeContinuousLimit`, `hasFreeContinuousLimit_iff`, `PaperFreeConditions`, `paperFreeConditions_imp_hasFreeContinuousLimit`, `hasFreeContinuousLimit_iff_paperFreeConditions_of_sin_ne_zero`, `hasFreeContinuousLimit_iff_angles`, `hamiltonian_of_hasFreeContinuousLimit`, `hamiltonian_of_paperFreeConditions_matched`, `corollary_sin_phi_zero`, `corollary_sin_theta_zero`, `section3Params_hamiltonian_eq` |
| `Moments.lean` | §3 (`193`, `288–301`) | `gaussianPos`, `gaussianMomentum`, `fourierTransform_gaussianPos`, `integral_norm_sq_gaussianMomentum`, `unitaryY`, `IsUnitSpinor`, `evolvedStateYY`, `evolvedStateXI`, `firstMomentYY_eq`, `varianceYY_eq`, `abs_im_spinor_le_half`, `varianceYY_eigenstateYPos`, `varianceYY_eigenstateYNeg` |
| `Entropy.lean` | Annex §5.3–5.4 (`847–980`) | `reducedDensityMatrix`, `reducedDensityMatrixYY`, `reducedDensityMatrixXI`, `coherenceYY`, `coherenceXI`, `norm_sq_coherenceYY`, `norm_sq_coherenceXI`, `lambdaYYPos`, `lambdaXIPos`, `isDensityMatrix_reducedDensityMatrixYY`, `isDensityMatrix_reducedDensityMatrixXI`, `vonNeumannEntropy_reducedDensityMatrixYY_eq`, `vonNeumannEntropy_reducedDensityMatrixXI_eq`, `monotoneOn_vonNeumannEntropy_YY`, `monotoneOn_vonNeumannEntropy_XI`, `tendsto_vonNeumannEntropy_YY`, `tendsto_vonNeumannEntropy_XI`, `tendsto_vonNeumannEntropy_YY_blochNorth`, `tendsto_vonNeumannEntropy_XI_blochNorth` |

### Upstream Library Reuse

- **`TauCeti`**: `TauCeti.pauli`, `isHermitian_pauli`, `trace_pauli`, `pauli_mul_self`, `det_pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`).
- **`CslibFrontier`**: `Cslib.Quantum.IsDensityMatrix`, `IsDensityMatrix.conj_unitary`, `Cslib.Quantum.vonNeumannEntropy`, `vonNeumannEntropy_diagonal`, `vonNeumannEntropy_conj_isometry` (`CslibFrontier.Foundations.Quantum.DensityMatrix`, `CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo`).
- **`Mathlib`**: `NormedSpace.exp`, `Matrix.unitaryGroup`, `Real.binEntropy`, `integral_cexp_quadratic`, `integral_gaussian`, `MeasureTheory.integral_of_hasDerivAt_of_tendsto`.

## Formalization Notes

During formalization of `arXiv:2212.13859`, seven minor sign, factor, or boundary-case discrepancies were identified between literal formulas in the compiled TeX source (`main.tex`) and the exact mathematical identities implied by the paper's definitions. In each case, the Lean development proves both a public counterexample to the literal formula under the paper's standing assumptions and the repaired statement together with all downstream results:

1. **Coin operator $C_\alpha$ rotation sign (`main.tex:183`, `arXiv:2212.13859`)**:
   Under the Euler parameterization $C(\delta,\theta,\phi,\zeta) = e^{i\delta} R_z(\zeta) R_y(\theta) R_z(\phi)$ (`main.tex:125`), setting $\delta = \pi/2, \theta = -2\alpha, \phi = \pi/2, \zeta = -\pi/2$ yields $C_\alpha = \sigma_y R_x(-2\alpha)$ rather than $\sigma_y R_x(2\alpha)$ as written at `main.tex:183`.
   - Counterexample: `Papers.arxiv_2212_13859.coinAlphaYY_eq_sigmaY_mul_rotX_false`
   - Repaired identity: `Papers.arxiv_2212_13859.coinAlphaYY_eq_sigmaY_mul_rotX_neg`

2. **Square-root branch sign in $d_0$ (`main.tex:220`, `arXiv:2212.13859`)**:
   The text writes $d_0 = 2(A^2 - 1) + 2B\sqrt{1-A^2} + 1$ with $A = \cos(4\alpha)$, noting $\sqrt{1-A^2} = |\sin(4\alpha)|$, whereas the exact trace identity $\tfrac{1}{2}\operatorname{Tr}(U_{YY})$ produces $+2B\sin(4\alpha)$, which differs in sign when $\sin(4\alpha) < 0$ (e.g., $\alpha = 3\pi/8, \theta = \pi/2, k = \pi/4$).
   - Counterexample: `Papers.arxiv_2212_13859.d0YY_literal_sqrt_false`
   - Repaired identities: `Papers.arxiv_2212_13859.trace_half_walkYY_eq` (exact for all $\alpha$) and `Papers.arxiv_2212_13859.trace_half_walkYY_eq_literal_sqrt` (matching the $\sqrt{1-A^2}$ form whenever $\sin(4\alpha) \ge 0$)

3. **Brillouin-zone edge energy factor of $1/2$ in the $X\text{-}I$ walk (`main.tex:341-342`, `arXiv:2212.13859`)**:
   Under the effective-spectrum definition $\lambda_{\mathrm{eff}} = \pm\arccos(d_0)/(2\Delta_t)$ (`main.tex:212`) with $\theta = \sqrt{\varepsilon}\theta_1$ and $\Delta_t = \varepsilon$, evaluating at $k = \pm\pi/2$ gives $d_0 = \cos(\sqrt{\varepsilon}\theta_1)$, hence $|\lambda_{\mathrm{eff}}| = |\theta_1| / (2\sqrt{\varepsilon})$ rather than $\theta_1 / \sqrt{\varepsilon}$ (missing the factor $1/2$ from the two-step period $2\Delta_t$).
   - Counterexample: `Papers.arxiv_2212_13859.effectiveSpectrum_walkXI_edge_literal_false`
   - Repaired theorem: `Papers.arxiv_2212_13859.effectiveSpectrum_walkXI_pi_div_two`

4. **Missing $+\pi$ shift in Annex Case 1 branch 1 (`main.tex:688, 742`, `arXiv:2212.13859`)**:
   In Subsection 5.2.2 (`U^{(0)} = I_2` with $G^{(0)} = \pm I_2$), the condition $G^{(0)} = \pm I_2$ and $U^{(1/2)} = 0$ on the first branch requires $\theta = -\theta_\alpha^{(0)} + \pi + 2t\pi$ (so that $R_y(\theta) = \pm R_y(\pi - \theta_\alpha^{(0)})$), whereas `main.tex:688, 742` omits the $+\pi$ term; without $+\pi$, $U^{(1/2)} \neq 0$ at $\theta_\alpha^{(0)} = \pi/4, \theta = -\pi/4$.
   - Counterexample: `Papers.arxiv_2212_13859.case1_literal_branch1_false`
   - Repaired classification and Dirac Hamiltonian: `Papers.arxiv_2212_13859.case1_angle_constraints_iff`, `Papers.arxiv_2212_13859.case1_hamiltonian_dirac`

5. **Euler gimbal-lock boundary in Theorem `thm:homo_yy_constant_free` (`main.tex:516-531`, `arXiv:2212.13859`)**:
   The angle conditions in `PaperFreeConditions` (`main.tex:516-531`) are always sufficient for a twist-angle-free continuous limit and are necessary whenever $\sin\theta_\alpha^{(0)} \neq 0$. At Euler gimbal lock $\theta_\alpha^{(0)} = u\pi$ ($\sin\theta_\alpha^{(0)} = 0$), however, $R_z(\zeta_\beta) R_y(\theta_\beta^{(0)}) R_z(\phi_\beta)$ depends only on $\zeta_\beta \mp \phi_\beta$, so additional valid parameter choices exist (e.g., shifting $\zeta_\beta$ and $\phi_\beta$ together while preserving $\theta_\alpha^{(1/2)}\cos\phi_\alpha + \theta_\beta^{(1/2)}\cos\zeta_\beta = 0$) that do not satisfy the separated $\zeta_\beta$ and $\phi_\beta$ congruences individually.
   - Counterexample: `Papers.arxiv_2212_13859.paperFreeConditions_not_necessary_at_gimbal_lock`
   - Exact equivalence away from gimbal lock and full equivalence including gimbal lock: `Papers.arxiv_2212_13859.hasFreeContinuousLimit_iff_paperFreeConditions_of_sin_ne_zero`, `Papers.arxiv_2212_13859.hasFreeContinuousLimit_iff_angles`

6. **Hamiltonian sign convention and unmatched $\phi_\alpha = \pi/2$ branch (`main.tex:537-538, 766, 840-842`, `arXiv:2212.13859`)**:
   With the time-evolution convention $U = e^{-2i\varepsilon\mathcal{H}} = I_2 - 2i\varepsilon\mathcal{H} + o(\varepsilon)$ used in Sections 3 and 4, the continuous-limit Hamiltonian is $\mathcal{H} = \tfrac{i}{2} U^{(1)}$ (lines 766 and 840 also contain a typographical $\varepsilon$ in the denominator and the opposite overall sign relative to Sections 3–4). Moreover, when $\phi_\alpha = \pi/2 + v\pi$ and $\theta_\alpha^{(1/2)} \neq (-1)^r \theta_\beta^{(1/2)}$ (which is permitted by `main.tex:521`), the linear-in-$k$ coefficient depends on both $\theta_\alpha^{(1/2)}$ and $\theta_\beta^{(1/2)}$ via $\tfrac{1}{2}(\theta_\alpha^{(1/2)}\sin\phi_\alpha - \theta_\beta^{(1/2)}\sin\zeta_\beta)\cos\theta_\alpha^{(0)} - \tfrac{1}{2}(\theta_\alpha^{(1/2)}\sin\phi_\alpha + \theta_\beta^{(1/2)}\sin\zeta_\beta)\cos\theta$, so Eq. 537 fails even up to an overall $\pm$ sign on that unmatched branch.
   - Counterexample: `Papers.arxiv_2212_13859.thm_hamiltonian_unmatched_phi_half_false`
   - Repaired general Hamiltonian and matched specialization: `Papers.arxiv_2212_13859.hamiltonian_of_hasFreeContinuousLimit`, `Papers.arxiv_2212_13859.hamiltonian_of_paperFreeConditions_matched`

7. **Reduced-density-matrix eigenvalue formulas in Annex Eq. 925 and Eq. 971 (`main.tex:925, 971`, `arXiv:2212.13859`)**:
   - In Annex Eq. 925 (`main.tex:925`), the factor multiplying the coherence decay is written in terms of computational-basis components $|\psi_+^0|^2|\psi_-^0|^2$ (and with $\sigma = 1$ specialized) rather than the $\sigma_y$-eigenbasis product $|c_+|^2|c_-|^2 = \tfrac{1}{4}(1 - 4\operatorname{Im}(\psi_+^0\overline{\psi_-^0})^2)$; on the Bloch north pole $(1,0)^T$, the literal formula yields $\lambda_+ = 1$ (zero entropy), contradicting the positive entropy proved and plotted for the Bloch poles (`main.tex:874, 882`).
   - In Annex Eq. 971 (`main.tex:971`), the leading term under the square root omits the factor $4$ on $\operatorname{Im}(\psi_+^0\overline{\psi_-^0})^2$, giving $\lambda_+ = 3/4 \neq 1$ on the $\sigma_y$ eigenstate $(1/\sqrt{2})(1,i)^T$ even at $t = 0$.
   - Counterexamples: `Papers.arxiv_2212_13859.entropyYY_literal_eq925_false`, `Papers.arxiv_2212_13859.entropyXI_literal_eq971_false`
   - Repaired eigenvalues and exact `Cslib.Quantum.vonNeumannEntropy` evaluations: `Papers.arxiv_2212_13859.vonNeumannEntropy_reducedDensityMatrixYY_eq`, `Papers.arxiv_2212_13859.vonNeumannEntropy_reducedDensityMatrixXI_eq`
