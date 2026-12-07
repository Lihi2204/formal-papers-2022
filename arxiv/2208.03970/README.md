# Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter Environments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, semidefinite relaxations, rank-one beamformer reconstructions, dedicated-sensing optimality analysis, phase-shift optimization, and alternating-optimization algorithms from **arXiv:2208.03970v1**.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`) of Chikun Liao, Feng Wang, and Vincent K. N. Lau, *Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter Environments* (`arXiv:2208.03970v1`), together with their repairs and compiling counterexamples on physical channels in `Papers/arxiv_2208_03970/ConcreteExamplesAndErrata.lean`.

### 1. Complex Conjugation of the IRS Phase Vector in Augmented Quadratic Forms

- **Source location**: `arXiv:2208.03970v1`, Section III.B, eqs. (14)–(15) (`main.tex`, lines 227, 239–249), and Section IV.B, eq. (20) (`main.tex`, lines 333–343).
- **Note**: Section II defines $\boldsymbol{\Phi} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$ and writes effective channels with $\boldsymbol{\Phi}^H$, namely $\boldsymbol{h}_{\text{CU},k} = \boldsymbol{G}^H \boldsymbol{\Phi}^H \boldsymbol{h}_{iu,k} + \boldsymbol{h}_{bu,k}$, $\boldsymbol{h}_{\text{target},l} = \boldsymbol{G}^H \boldsymbol{\Phi}^H \boldsymbol{\alpha}(\theta_l)$, and $\boldsymbol{g}_{\text{clutter},q} = \boldsymbol{G}^H \boldsymbol{\Phi}^H \boldsymbol{g}_{ic,q} + \boldsymbol{g}_{bc,q}$ (`main.tex`, lines 112, 137, 157). Because $\boldsymbol{\Phi}^H \boldsymbol{v} = \mathrm{diag}(\boldsymbol{v})\,\boldsymbol{\phi}^*$ with $\boldsymbol{\phi}^* = [e^{-j\phi_1}, \dots, e^{-j\phi_N}]^T$, the Hermitian quadratic forms in eqs. (13)–(15) and (19)–(20) require the conjugated phase vector $\bar{\boldsymbol{\phi}} = [(\boldsymbol{\phi}^*)^T, 1]^T = [e^{-j\phi_1}, \dots, e^{-j\phi_N}, 1]^T$ (or equivalently complex-conjugating the block matrices in eqs. (13) and (19)). Defining $\bar{\boldsymbol{\phi}} = [e^{j\phi_1}, \dots, e^{j\phi_N}, 1]^T$ without conjugation evaluates the objective and constraints at $-\boldsymbol{\varphi}$ rather than $\boldsymbol{\varphi}$.
- **Counterexample**: `Papers.arxiv_2208_03970.erratum1_unconjugated_phase_counterexample` constructs a physical channel (`M = 2, N = 2, K = 2, Q = 2, L = 2`) with $\boldsymbol{\varphi} = [\pi/2, 0]^T$ and $\boldsymbol{w}_0 = [1, 1]^T$, where the unconjugated vector $[e^{j\phi_1}, e^{j\phi_2}, 1]^T$ gives $\bar{\boldsymbol{\phi}}^H \bar{\boldsymbol{R}}^{\text{target}}(\theta_0) \bar{\boldsymbol{\phi}} = 0$ while the true target beampattern gain is $\rho(\theta_0) = 4$.
- **Formalization**: Formalize the augmented phase vector using `conjPhaseVec` ($\boldsymbol{\phi}^* = [e^{-j\phi_1}, \dots, e^{-j\phi_N}]^T$) in `PhaseLifting.lean` (`augPhaseVec`), yielding exact algebraic equality with the target, CU, and clutter quadratic forms (`quadFormRe_linear_eq_augBlockMatrix`, `quadFormRe_affine_eq_augBlockMatrix`).

### 2. Real Part of the Upper-Triangular Target Cross-Correlation Pattern

- **Source location**: `arXiv:2208.03970v1`, Section II.B, eq. (8) (`main.tex`, lines 140–147), and Section III.A, eq. (11e) (`main.tex`, line 201).
- **Note**: Equation (8) defines $P^{\text{cross}} = \frac{2}{L(L-1)} \sum_{l=1}^{L-1} \sum_{i=l+1}^{L} P(\theta_l, \theta_i)$ over strictly upper-triangular pairs $l < i$ and constrains $P^{\text{cross}} \le \xi$ in eqs. (9e) and (11e). Because $P(\theta_i, \theta_l) = P(\theta_l, \theta_i)^*$, each off-diagonal cross-correlation coefficient $P(\theta_l, \theta_i)$ ($l < i$) is in general strictly complex-valued, so the upper-triangular sum is not real-valued unless either symmetrized over all $l \neq i$ (taking $\operatorname{Re} P(\theta_l, \theta_i)$) or summed as squared magnitudes $|P(\theta_l, \theta_i)|^2$ (as in the cited reference).
- **Counterexample**: `Papers.arxiv_2208_03970.erratum2_complex_crossCorr_counterexample` exhibits a physical channel with target angles $\theta_0 = 0$ and $\theta_1 = \pi/6$ for which $\operatorname{Im}(P^{\text{cross}}) = 1 \neq 0$.
- **Formalization**: Formalize both the symmetrized real cross-correlation (`crossCorrRe`, defined as $\frac{2}{L(L-1)} \sum_{l < i} \operatorname{Re}(P(\theta_l, \theta_i))$ and proved equal to $\frac{1}{L(L-1)} \sum_{l \neq i} P(\theta_l, \theta_i)$ in `crossCorrRe_eq_sum_offDiag`) and the mean-squared cross-correlation (`meanSqCrossCorr`, $\frac{2}{L(L-1)} \sum_{l < i} |P(\theta_l, \theta_i)|^2$) in `SystemModel.lean`.

### 3. Dedicated Sensing Covariance Multiplicity in the Type-II SINR Constraint of `(P2.1)`

- **Source location**: `arXiv:2208.03970v1`, Section IV.A, eq. (18b) (`main.tex`, line 292).
- **Note**: In Section II.A, eq. (5) (`main.tex`, line 121), the Type-II CU SINR denominator contains the dedicated sensing interference term $|\boldsymbol{h}_{\text{CU},k}^H \boldsymbol{x}_0|^2 = \mathrm{tr}(\boldsymbol{h}_{\text{CU},k}\boldsymbol{h}_{\text{CU},k}^H \boldsymbol{R}_0)$ with coefficient $1$. Equation (18b) writes $\sum_{j=1, j \neq k}^K \mathrm{tr}(\boldsymbol{h}_{\text{CU},k}\boldsymbol{h}_{\text{CU},k}^H (\boldsymbol{W}_j + \boldsymbol{R}_0))$, which sums $\boldsymbol{R}_0$ a total of $K - 1$ times instead of once whenever $K \neq 2$.
- **Counterexample**: `Papers.arxiv_2208_03970.erratum3_typeIISdr_multiplicity_counterexample` exhibits a physical channel with $K = 3$ Type-II CUs where $\gamma_0^{\text{II}} = 1 \ge \Gamma_0 = 1$ holds in `(P2)` while the left-hand side of eq. (18b) equals $-1 < 0$.
- **Formalization**: Place the dedicated sensing interference term $\mathrm{tr}(\boldsymbol{h}_{\text{CU},k}\boldsymbol{h}_{\text{CU},k}^H \boldsymbol{R}_0)$ outside the $j \neq k$ sum with coefficient $1$ in `FeasibleTypeIISdr` (`TypeIISdr.lean`).

### 4. Direct BS-to-CU Sensing Interference Term in $c_k^{\text{II}}$ for `(P2.2)`

- **Source location**: `arXiv:2208.03970v1`, Section IV.B, eq. (20) (`main.tex`, line 343).
- **Note**: Expanding $\boldsymbol{h}_{\text{CU},k}^H \boldsymbol{R}_0 \boldsymbol{h}_{\text{CU},k}$ with $\boldsymbol{h}_{\text{CU},k} = \boldsymbol{G}^H \boldsymbol{\Phi}^H \boldsymbol{h}_{iu,k} + \boldsymbol{h}_{bu,k}$ yields $\bar{\boldsymbol{\phi}}^H \bar{\boldsymbol{F}}_{k,k}^{\text{CU}} \bar{\boldsymbol{\phi}} + \boldsymbol{h}_{bu,k}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,k}$. Equation (20) (`main.tex`, line 343) defines $c_k^{\text{II}}$ identically to $c_k^{\text{I}}$, omitting the $\boldsymbol{\Phi}$-independent direct-link sensing interference $+\,\boldsymbol{h}_{bu,k}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,k}$.
- **Counterexample**: `Papers.arxiv_2208_03970.erratum4_typeIIPhaseRhs_counterexample` exhibits a physical channel with $\boldsymbol{h}_{bu,0}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,0} = 1 > 0$ where a design satisfies the un-shifted inequality using $c_0^{\text{I}}$ while violating $\gamma_0^{\text{II}} \ge \Gamma_0$.
- **Formalization**: Define `typeIIPhaseRhs` in `TypeIIPhaseOpt.lean` as $c_k^{\text{I}} + \operatorname{Re}(\boldsymbol{h}_{bu,k}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,k})$, restoring exact equivalence between `(P2)` at fixed $(\{\boldsymbol{w}_k\}, \boldsymbol{R}_0)$ and the rank-one phase problem (`feasibleTypeII_iff_feasibleTypeIIPhaseAngles`).

### Typographical Notation Notes

Two minor inline typographical slips in `main.tex` are also resolved directly to match the surrounding equations:
- On `main.tex` line 298, the normalization factor in $\tilde{\boldsymbol{w}}_k^{\text{II}*} = \frac{1}{\sqrt{\boldsymbol{h}_{\text{CU},k}^H \boldsymbol{W}_k^{\text{II}*} \boldsymbol{h}_{\text{CU},k}}} \boldsymbol{W}_k^{\text{II}*} \boldsymbol{h}_{\text{CU},k}$ omits the square root printed in Lemma 1, eq. (12a) (`main.tex`, line 213).
- In eq. (11e) (`main.tex`, line 201), $\boldsymbol{h}_{\text{target},i}^H$ carries a redundant Hermitian transpose relative to eq. (8b) (`main.tex`, line 145).

## Source & Attribution

- **Title**: *Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter Environments*
- **Author(s)**: Chikun Liao, Feng Wang, Vincent K. N. Lau
- **Copyright**: Copyright © 2022 Chikun Liao, Feng Wang, Vincent K. N. Lau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03970 (`arXiv:2208.03970v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly inside `namespace Papers.arxiv_2208_03970` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

The formalization covers all mathematical definitions, formulations, lemmas, propositions, and convergence theorems in `arXiv:2208.03970v1` (Sections I–IV and Appendices A–B):
- **System, Stochastic Signal & Channel Model** (`ChannelModel.lean`, `SignalModel.lean`, `SystemModel.lean`): physical IRS-assisted ISAC channels, uniform linear array (ULA) steering vectors, diagonal unit-modulus phase-shift matrices, effective BS-to-CU/target/clutter channels, Bochner-integral expectations for transmit power and received CU signal power, Type-I (sensing-canceling) and Type-II (non-canceling) SINRs, target sensing beampattern gain, target cross-correlation pattern, clutter interference power, max-min design problems `(P1)` and `(P2)`, and `(P2)` vs. `(P1)` dominance.
- **Type-I Beamforming & Sensing SDR** (`TypeISdr.lean`): semidefinite relaxation `(P1.1)`, convexity, compactness and attainment of optimal solutions, eigenvalue rank-one extraction, Lemma 1 rank-one reconstruction (`lemma1_rankOne_reconstruction`), and zero SDR optimality gap (`optValTypeISdr_eq_optValTypeIFixedPhase`).
- **Type-I IRS Phase Optimization** (`PhaseLifting.lean`, `TypeIPhaseOpt.lean`): conjugated IRS phase vector, augmented $(N+1) \times (N+1)$ Hermitian block matrices, equivalent reformulation `(P1.2)`, semidefinite relaxation `(P1.3)`, convexity, compactness and attainment, and Gaussian randomization projection onto unit-modulus phases in $(0, 2\pi]$.
- **Type-II Beamforming & Sensing SDR** (`TypeIISdr.lean`): semidefinite relaxation `(P2.1)`, Proposition 1 showing that dedicated sensing covariance $\boldsymbol{R}_0 = \boldsymbol{0}$ is optimal on relaxed `(P2.1)` (`prop1_relaxed_exists_zero_sensingCov`), Type-II rank-one reconstruction, and zero SDR optimality gap.
- **Type-II IRS Phase Optimization** (`TypeIIPhaseOpt.lean`): augmented $(N+1) \times (N+1)$ sensing interference matrices, semidefinite relaxation `(P2.2)`, convexity, compactness and attainment, and rank-one phase recovery.
- **Alternating-Optimization Algorithms & Convergence** (`AlternatingAlgorithms.lean`): Algorithms 1 and 2 (`alg1Iter`, `alg2Iter`), monotone non-decreasing objective values across alternating updates, boundedness and convergence to a limit, and finite-step $\epsilon$-termination.
- **Intended-Domain Witnesses & Formalization notes Counterexamples** (`ConcreteExamplesAndErrata.lean`): concrete physical channels verifying joint feasibility of `(P1)` and `(P2)`, strict improvement of minimum target beampattern gain from dedicated sensing covariance $\boldsymbol{R}_0 \succ \boldsymbol{0}$ in the Type-I regime, and compiling counterexamples for the compiled source discrepancies documented in `## Formalization Notes`.

Section V of the preprint reports Monte Carlo simulation curves (Figs. 2–6) and asymptotic interior-point solver runtime orders, which are empirical/algorithmic remarks rather than formal mathematical theorems.

## Module Map

- `Papers/arxiv_2208_03970.lean`: Root module re-exporting all 10 formalization modules.
- `Papers/arxiv_2208_03970/ChannelModel.lean`: Channel parameters, physicality conditions, phase matrices, ULA steering vectors, effective channels, Hermitian quadratic/sesquilinear forms, and PSD rank-one lemmas.
- `Papers/arxiv_2208_03970/SignalModel.lean`: Closedness and compactness of bounded-trace and unit-diagonal PSD matrix sets, transmit covariance, and Bochner-integral signal power identities.
- `Papers/arxiv_2208_03970/SystemModel.lean`: Type-I/Type-II SINRs, target beampattern gain, cross-correlation, clutter power, `(P1)` and `(P2)` feasibility and optimal values, and dominance inequalities.
- `Papers/arxiv_2208_03970/TypeISdr.lean`: Semidefinite relaxation `(P1.1)`, convexity/compactness/attainment, Lemma 1 rank-one reconstruction, and zero SDR gap.
- `Papers/arxiv_2208_03970/PhaseLifting.lean`: Conjugated phase vector, augmented $(N+1) \times (N+1)$ block matrices, quadratic-form lifting identities, and Gaussian randomization projection.
- `Papers/arxiv_2208_03970/TypeIPhaseOpt.lean`: Augmented Type-I phase problems `(P1.2)` and `(P1.3)`, convexity/compactness/attainment, and rank-one phase extraction.
- `Papers/arxiv_2208_03970/TypeIISdr.lean`: Semidefinite relaxation `(P2.1)`, Proposition 1 ($\boldsymbol{R}_0 = \boldsymbol{0}$ optimality), Type-II rank-one reconstruction, and zero SDR gap.
- `Papers/arxiv_2208_03970/TypeIIPhaseOpt.lean`: Augmented Type-II phase relaxation `(P2.2)`, dedicated sensing interference lifting, convexity/compactness/attainment, and rank-one phase extraction.
- `Papers/arxiv_2208_03970/AlternatingAlgorithms.lean`: Algorithms 1 and 2, monotone objective improvement, convergence, and finite-step $\epsilon$-termination.
- `Papers/arxiv_2208_03970/ConcreteExamplesAndErrata.lean`: Joint non-vacuity witnesses on physical channels and compiling counterexamples for `## Formalization Notes`.
- `## Formalization Notes`: Mathematical discrepancies identified in `arXiv:2208.03970v1` and their formal repairs.
