# Entropic Dynamics and Quantum "Measurement"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ariel Caticha, *Entropic Dynamics and Quantum "Measurement"*, `arXiv:2208.02156v1`.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Ariel Caticha, *Entropic Dynamics and Quantum "Measurement"*, `arXiv:2208.02156v1` ([https://arxiv.org/abs/2208.02156](https://arxiv.org/abs/2208.02156)).

---

### 1. Pointer Translation Sign in `Eqs. (18)–(22)`

- **Source location**: Section 4, `Eqs. (18)–(22)`, `main.tex`, lines 464–498 (`arXiv:2208.02156v1`).
- **Note**:
  In `Eq. (19)` (`main.tex:471`), the pointer momentum operator $\hat{P}$ is defined as the generator of active right translations on position kets:
  $$e^{-i\hat{P}\alpha/\hbar}|X\rangle = |X + \alpha\rangle.$$
  In the position representation $|\phi\rangle = \int dX\,\phi(X)|X\rangle$, a change of integration variables shows that this unitary acts on wave functions via
  $$\langle X \mid e^{-i\hat{P}\alpha/\hbar} \mid \phi \rangle = \phi(X - \alpha),$$
  so replacing $\alpha$ by $-\alpha$ yields $\langle X \mid e^{+i\hat{P}\alpha/\hbar} \mid \phi \rangle = \phi(X + \alpha)$.
  Immediately afterward, `Eq. (18)` (`main.tex:465`) chooses the interaction Hamiltonian $\hat{H}_M = -g(t)\hat{P}\hat{M}$ with $\int g(t)\,dt = 1$, which gives the time-evolution operator
  $$\hat{U}_M = \exp\!\left(-\frac{i}{\hbar}\int \hat{H}_M\,dt\right) = \exp\!\left(+\frac{i}{\hbar}\hat{P}\hat{M}\right)$$
  in `Eq. (21)` (`main.tex:490–492`). Because the exponent carries $+i\hat{P}\alpha_k/\hbar$ rather than $-i\hat{P}\alpha_k/\hbar$ on each eigenstate $|s_k\rangle$ of $\hat{M}$, applying `Eq. (21)` under the convention `Eq. (19)` produces the shifted wave function $\pi(X_f + \alpha_k)$ (a Gaussian centered at $X_f = -\alpha_k$) rather than $\pi(X_f - \alpha_k)$ (centered at $X_f = +\alpha_k$) as written in `Eq. (22)` (`main.tex:496–498`). To obtain a positive shift $+\alpha_k$, either `Eq. (18)` must carry the positive sign $\hat{H}_M = +g(t)\hat{P}\hat{M}$ (giving $\hat{U}_M = \exp(-\frac{i}{\hbar}\hat{P}\hat{M})$) or `Eq. (19)` must be defined with $+i\hat{P}\alpha/\hbar$.
- **Counterexample and formalization**:
  - Counterexamples: [`Papers.arxiv_2208_02156.vonNeumann_sign_discrepancy`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) proves on 1-dimensional pointer space $L^2(\mathbb{R}, \mathbb{C})$ at $\alpha_k = 1$, $\sigma_\pi = 1$, and $X_f = 1$ that the two pointer wave functions $\pi(X_f - (-1)\cdot u)$ and $\pi(X_f - (+1)\cdot u)$ are distinct (`gaussianReadyWavefn 1 1 (X_f - (-1 : ℝ) • u) ≠ gaussianReadyWavefn 1 1 (X_f - (1 : ℝ) • u)`), and [`Papers.arxiv_2208_02156.jointVonNeumannUnitary_sign_discrepancy`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) lifts this to an operator-level inequality on $L^2(\mathrm{Fin}\,1 \times \mathbb{R}, \mathbb{C})$ showing `jointVonNeumannUnitary` with $\alpha_0 = -1$ produces a strictly different state from $\alpha_0 = +1$.
  - Amended formulation: [`Papers.arxiv_2208_02156.pointerShiftUnitary`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) models the active right-translation unitary $(\hat{T}_a \phi)(X) = \phi(X - a)$ matching `Eq. (19)`, [`Papers.arxiv_2208_02156.jointVonNeumannUnitary`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) models $\hat{U}_M = \exp(-\frac{i}{\hbar}\hat{P}\hat{M})$, and [`Papers.arxiv_2208_02156.jointVonNeumannUnitary_gaussianReadyState`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) proves the exact $L^2$-isometric equivalence with the positive shift $\alpha_k \hat{u}$, preserving `Eqs. (22)–(23)` intact.

---

### 2. Pointer Dimension, Normalization Prefactor, and Unit Pointer Direction in `Eqs. (20)–(23)`

- **Source location**: Section 4, `Eqs. (20)`, `(22)`, and `(23)`, `main.tex`, lines 481–506 (`arXiv:2208.02156v1`).
- **Note**:
  1. **Dimension-dependent Gaussian prefactor (`Eq. (20)`, `main.tex:482–485`)**: The ready state is written with a single-variable integral $|\pi\rangle = N_X \int dX_i\, e^{-X_i^2 / 4\sigma_\pi^2}|X\rangle$ alongside the 3-dimensional normalization constant $N_X = (2\pi\sigma_\pi^2)^{-3/4}$ (and the corresponding $3$-dimensional probability prefactor $(2\pi\sigma_\pi^2)^{-3/2}$ in `Eq. (23)`). In $d$ Euclidean dimensions with standard Lebesgue measure $d^d X$, the integral $\int_{\mathbb{R}^d} \exp(-\|X\|^2 / 2\sigma_\pi^2)\,d^d X = (2\pi\sigma_\pi^2)^{d/2}$ requires the dimension-matched prefactor $N_{X,d} = (2\pi\sigma_\pi^2)^{-d/4}$. In particular, $(2\pi\sigma_\pi^2)^{-3/4}$ yields unit $L^2(\mathbb{R}^3)$ norm when $X \in \mathbb{R}^3$ is integrated against $d^3 X$, whereas on $1$-dimensional pointer space $L^2(\mathbb{R}, \mathbb{C})$ with measure $dX$ it yields squared norm $(2\pi\sigma_\pi^2)^{-1} \ne 1$.
  2. **Unit pointer direction in $d = 3$ dimensions (`Eqs. (22)–(23)`, `main.tex:497, 505`)**: When the pointer position $X_f \in \mathbb{R}^3$ is 3-dimensional (as required by the $(2\pi\sigma_\pi^2)^{-3/4}$ and $(2\pi\sigma_\pi^2)^{-3/2}$ prefactors), writing $X_f - \alpha_k$ as a coordinatewise difference subtracts the scalar $\alpha_k$ from all three Cartesian coordinates simultaneously—shifting the pointer mean along the diagonal $(1, 1, 1)$ by Euclidean distance $\sqrt{3}\,|\alpha_k|$ rather than $|\alpha_k|$, unless the scalar $\alpha_k$ multiplies a unit pointer direction $\hat{u} \in \mathbb{R}^d$ with $\|\hat{u}\| = 1$ (for instance $\hat{u} = (1, 0, 0)$).
- **Counterexample and formalization**:
  - Counterexamples:
    - [`Papers.arxiv_2208_02156.vonNeumann_norm_discrepancy_1d`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) proves on $L^2(\mathbb{R}, \mathbb{C})$ ($\sigma_\pi = 1$) that the wave function with prefactor $(2\pi\sigma_\pi^2)^{-3/4}$ has $L^2$ squared norm $(2\pi)^{-1} \ne 1$.
    - [`Papers.arxiv_2208_02156.vonNeumann_norm_discrepancy_3d`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) proves on $\mathbb{R}^3$ that shifting along $(1, 1, 1)$ has squared norm $3$, whereas shifting along any unit vector $\hat{u} \in \mathbb{R}^3$ ($\|\hat{u}\| = 1$) has squared norm $1$.
  - Amended formulation: [`Papers.arxiv_2208_02156.gaussianNormConst`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) defines $(2\pi\sigma_\pi^2)^{-d/4}$ for arbitrary dimension $d \in \mathbb{N}$ (recovering $(2\pi\sigma_\pi^2)^{-3/4}$ for $d = 3$), [`Papers.arxiv_2208_02156.isNormalizedState_gaussianReadyState`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) proves unit $L^2(\mathbb{R}^d)$ norm for every $d \in \mathbb{N}$ and $\sigma_\pi > 0$, [`Papers.arxiv_2208_02156.vonNeumannPointerDensity`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) shifts along $\alpha_k \hat{u}$ for a unit pointer direction $\hat{u} \in \mathbb{R}^d$ ($\|\hat{u}\| = 1$), and [`Papers.arxiv_2208_02156.integral_vonNeumannPointerDensity_eq_tsum`](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) proves total probability conservation $\int_{\mathbb{R}^d} \Pr(X_f)\,d^d X_f = \sum_k |c_k|^2$ in every dimension $d \in \mathbb{N}$.

## Source & Attribution

- **Title**: Entropic Dynamics and Quantum "Measurement"
- **Author**: Ariel Caticha (Physics Department, University at Albany–SUNY)
- **Copyright**: Copyright © 2022 Ariel Caticha (retained by the author under CC BY 4.0)
- **Source**: [arXiv:2208.02156](https://arxiv.org/abs/2208.02156) (`arXiv:2208.02156v1`, submitted 3 August 2022)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis without warranties or conditions of any kind, either express or implied (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 files under `Papers/arxiv_2208_02156/` are an AI-generated formalization adapted from `arXiv:2208.02156v1`, translating and formally proving the mathematical definitions, derivations, and counterexamples in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

This formalization covers all mathematical derivations and models in `arXiv:2208.02156v1` (Sections 2–5 and the Appendix, `Eqs. (1)–(37)`) in Lean 4 (`v4.36.0`, `module` system). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Upfront Formalization Notes

Two statement discrepancies in Section 4 (`Eqs. (18)–(23)` of `arXiv:2208.02156v1`) are documented in full detail in `## Formalization Notes` with formal Lean counterexamples and adjusted formulations in [VonNeumannMeasurement.lean](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean):

1. **Pointer translation sign in `Eqs. (18)–(22)`**: Under the translation-generator convention $e^{-i\hat{P}\alpha/\hbar}|X\rangle = |X+\alpha\rangle$ (`Eq. (19)`) and $\hat{H}_M = -g(t)\hat{P}\hat{M}$ (`Eq. (18)`) with $\int g(t)\,dt = 1$, the time-evolution unitary $\hat{U}_M = \exp(+\frac{i}{\hbar}\hat{P}\hat{M})$ (`Eq. (21)`) shifts the pointer Gaussian center by $-\alpha_k$ rather than $+\alpha_k$ (`Eq. (22)`). The formalization proves both the pointwise and operator-level counterexamples (`vonNeumann_sign_discrepancy`, `jointVonNeumannUnitary_sign_discrepancy`) and the sign-consistent unitary shift (`jointVonNeumannUnitary_gaussianReadyState`).
2. **Dimension-matched normalization and unit pointer direction in `Eqs. (20)–(23)`**: For general pointer dimension $d \in \mathbb{N}$, unit $L^2(\mathbb{R}^d)$ normalization requires prefactor $(2\pi\sigma_\pi^2)^{-d/4}$ (`(2\pi\sigma_\pi^2)^{-3/4}` for $d = 3$, whereas on $d = 1$ with Lebesgue measure $dX$ that prefactor yields squared norm $(2\pi\sigma_\pi^2)^{-1} \ne 1$), and shifting by $\alpha_k$ along a fixed axis requires a unit pointer vector $\hat{u} \in \mathbb{R}^d$ with $\|\hat{u}\| = 1$ (subtracting scalar $\alpha_k$ from all three Cartesian coordinates shifts the $3$-dimensional Euclidean mean by $\sqrt{3}\,|\alpha_k|$ rather than $|\alpha_k|$). Both points are proved in `vonNeumann_norm_discrepancy_1d` and `vonNeumann_norm_discrepancy_3d`, and repaired in general dimension $d$ (`isNormalizedState_gaussianReadyState`, `integral_vonNeumannPointerDensity_eq_tsum`).

## Section-to-Module Mapping

| Source Section | Module | Summary of Formalized Content |
|:--- |:--- |:--- |
| Section 1 (Introduction) | — | Conceptual motivation and overview of Bayesian/entropic quantum measurement. |
| Section 2 (Configuration-space calculus) | [ConfigSpaceCalculus.lean](Papers/arxiv_2208_02156/ConfigSpaceCalculus.lean) | $3N$-dimensional configuration space $\mathcal{X} = (\mathbb{R}^3)^N$, $L^2(\mathcal{X}, \mathbb{C})$, partial derivatives `partialDeriv`, particle gradients `particleGrad` and Laplacians `particleLaplacian`, divergence `configDiv`, and compactly supported integration by parts. |
| Section 2 (`Eqs. (1)–(3)`) | [EntropicDynamics.lean](Papers/arxiv_2208_02156/EntropicDynamics.lean) | Inverse mass tensor `invMassVec`, drift velocity `driftVelocity` ($v^A = m^{AB}\partial_B\phi$), probability current `probCurrent`, continuity equation `IsContinuitySolution`, Gateaux functional derivatives `HasFunctionalDeriv`, ensemble Hamiltonian `epistemicHamiltonian`, quantum potential `quantumPotential`, and epistemic Hamilton equations. |
| Section 2 (`Eqs. (4)–(7)`) | [MadelungSchrodinger.lean](Papers/arxiv_2208_02156/MadelungSchrodinger.lean) | Polar wave function `madelungWavefn`, Fisher-information kinetic energy split `madelung_kinetic_energy_split`, Hermitian kernel bilinear energy `bilinearKernelEnergy`, nonlocal Schrödinger probability conservation, local Schrödinger–Madelung–Hamilton equivalence `madelung_localSchrodinger_iff`, and $L^2$ Dirac/Hilbert–Schmidt bridge (`madelungL2`, `integralKernelOperator`). |
| Section 3 (`Eq. (8)`) | [PositionAmplification.lean](Papers/arxiv_2208_02156/PositionAmplification.lean) | Bayesian position amplification $P(x \mid a) = P(x)\frac{P(a \mid x)}{P(a)}$ via Markov-kernel disintegration (`posteriorPositionKernel_eq_withDensity`), Lebesgue density updating (`bayesPosteriorDensity`, `withDensity_bayesPosteriorDensity_eq_posterior`), and discrete `PMF` specialization with noiseless injective recovery (`bayesPosteriorPMF_noiseless`). |
| Section 4 (`Eqs. (9)–(17)`) | [ObservableMeasurement.lean](Papers/arxiv_2208_02156/ObservableMeasurement.lean) | Discrete polar amplitudes `discretePolarWavefn`, `HilbertBasis` Born probabilities `bornProb_eq_norm_sq`, unitary measurement device $\hat{U}_M$ and pre-measurement basis $|s_k\rangle = \hat{U}_M^{-1}|x_k\rangle$ (`preMeasBasis`, `completeness_preMeasBasis`, `bornProb_unitary_eq`), densely defined unbounded inferable operators $\hat{M} = \sum_k \alpha_k |s_k\rangle\langle s_k|$ (`inferableOp : H →ₗ.[ℂ] H` for arbitrary scalars $\alpha : \kappa \to \mathbb{C}$, self-adjointness `adjoint_inferableOp_eq_self`, expectation series, eigenstate variance, and bounded-spectrum specialization `inferableOpCLM`). |
| Section 4 (`Eqs. (18)–(23)`) | [VonNeumannMeasurement.lean](Papers/arxiv_2208_02156/VonNeumannMeasurement.lean) | Joint system-pointer Hilbert space `JointVonNeumannL2`, normalized $d$-dimensional Gaussian ready state `gaussianReadyState`, active shift unitary `pointerShiftUnitary`, entangled measurement evolution `jointVonNeumannUnitary_gaussianReadyState`, final Gaussian pointer mixture `vonNeumannPointerDensity`, and formal Section 4 discrepancy counterexamples and repairs. |
| Section 5 (`Eqs. (24)–(31)`) | [OntologicalEvasion.lean](Papers/arxiv_2208_02156/OntologicalEvasion.lean) | Prepare-and-measure channels (`PrepareMeasureChannel`), Bell causality (`IsBellCausal`), ontological response (`IsOntologicalResponse`), Harrigan–Spekkens mutual singularity for orthogonal states, Bohmian ontic response (`bohmianChannel`), entropic dynamics as a Bell-causal $\psi$-epistemic model (`entropicDynamicsChannel`, explicitly factoring preparation dependence through `epistemicWave : Prep → Wave` and `bornKernel : Kernel (Meas × Wave) Outcome`) violating `IsOntologicalResponse`, and explicit $L^2(\mathbb{R}, \mathbb{C})$ orthogonal-state overlap witnesses (`norm_sq_integral_inner_psiEpistemicPair`, `psiEpistemic_orthogonal_overlap_witness`). |
| Section 6 (Conclusion) | — | Conceptual synthesis of epistemic quantum states and classical measurement pointers. |
| Appendix (`Eqs. (32)–(37)`) | [AppendixBayesianInference.lean](Papers/arxiv_2208_02156/AppendixBayesianInference.lean) | Direct and indirect Bayesian measurement joint densities (`directMeasurementJointDensity`, `indirectMeasurementJointDensity`), discrete eigenvalue posterior $p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f)$ (`bayesEigenvaluePosterior`), probability normalization, quantitative tail bound, and the strong-measurement limit $\lim_{\sigma_\pi \to 0^+} p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f) = 1$. |
| Concrete Model Instantiations | [Witnesses.lean](Papers/arxiv_2208_02156/Witnesses.lean) | Concrete non-degenerate instantiations: $N = 2$ unequal-mass 3D anisotropic harmonic oscillator ground state, asymmetric binary Bayesian amplifier, $3$-level 3D von Neumann pointer experiment, `Wave`-factored $\psi$-epistemic entropic dynamics channel, and unbounded self-adjoint inferable operator (`unboundedInferableOpWitness`). |

## Verification

Build all modules in `Papers/arxiv_2208_02156/` and inspect linters, module visibility, and axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system
```
