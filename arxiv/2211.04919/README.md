# Thermodynamic Formalism for General Iterated Function Systems with Measures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the results in Sections 2–7 of *Thermodynamic formalism for general iterated function systems with measures* (`arXiv:2211.04919v1`).

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing Jader E. Brasil, Elismar R. Oliveira, and Rafael Rigão Souza, *Thermodynamic formalism for general iterated function systems with measures* (`arXiv:2211.04919v1`, `therm_form_gen_ifs_arxiv.tex`), together with compiling Lean counterexamples on genuine carriers and sharp amended statements.

### 1. Unit-Fiber-Mass Hypothesis for Holonomic Liftings (Section 4, lines 780–803)

- **Source location**: `arXiv:2211.04919v1`, `therm_form_gen_ifs_arxiv.tex`, Section 4 (lines 780–803).
- **Note**: Given a general (not necessarily normalized) `IFSm` $\mathcal{R} = (X, \Theta, \tau, q)$ and an eigenprobability $\nu \in \mathcal{G}^*(q, 1)$ (i.e. $\mathcal{L}_q(\nu) = \nu$), Section 4 introduces the lifted measure $d\hat{\nu}(x, \theta) = dq_x(\theta)\,d\nu(x)$ on $X \times \Theta$ and states that $\hat{\nu} \in \mathcal{H}(\mathcal{R})$, so in particular $\hat{\nu}$ is a holonomic probability measure on $X \times \Theta$ with first-coordinate marginal $\nu$. When $q$ is not normalized ($q_x(\Theta) \not\equiv 1$), even if $\mathcal{L}_q(\nu) = \nu$, the first marginal of $dq_x(\theta)\,d\nu(x)$ is $q_x(\Theta)\,d\nu(x)$ rather than $\nu$, and for $\varphi \in C(X, \mathbb{R})$ we have
  $$
  \int_{X \times \Theta} \bigl(\varphi(\tau_\theta(x)) - \varphi(x)\bigr)\,dq_x(\theta)\,d\nu(x)
  = \int_X \varphi(x)\bigl(1 - q_x(\Theta)\bigr)\,d\nu(x),
  $$
  which need not vanish unless $q_x(\Theta) = 1$ for $\nu$-almost every $x \in X$.
- **Compiling Lean counterexample** ([`HolonomicLifting.lean`](Papers/arxiv_2211_04919/HolonomicLifting.lean)):
  - On the compact metric Borel spaces $X = \Theta = [0, 1]$ (`unitInterval`), define $\tau_\theta(x) = 1 - x$ (`counterexampleIFSBranch`) and $q_x = \bigl(\frac{1}{2} + \frac{3}{2} x\bigr)\delta_0$ (`counterexampleIFSMass`), which satisfies every hypothesis of an `IFSm` (`isMeasuredIFS_counterexample`, with $0 < \frac{1}{2} \le q_x([0, 1]) \le 2$ and continuous fiber integrals).
  - For $\nu = \frac{2}{3}\delta_0 + \frac{1}{3}\delta_1 \in \mathcal{P}([0, 1])$ (`counterexampleEigenprob`), we have $\mathcal{L}_q(\nu) = \frac{2}{3}\cdot\frac{1}{2}\delta_1 + \frac{1}{3}\cdot 2\delta_0 = \nu$ (`counterexampleEigenprob_mem_ifsEigenprobSet_one`).
  - Nevertheless, the lifted measure $\hat{\nu} = \frac{1}{3}\delta_{(0, 0)} + \frac{2}{3}\delta_{(1, 0)}$ satisfies $\int (\varphi(\tau_\theta(x)) - \varphi(x))\,d\hat{\nu}(x, \theta) = -\frac{1}{3} \ne 0$ for $\varphi(x) = x$ and has first marginal $\frac{1}{3}\delta_0 + \frac{2}{3}\delta_1 \ne \nu$ (`counterexample_holonomicLifting_notMem_and_fstMarginal_ne`, `exists_nonHolonomic_holonomicLifting_counterexample`).
- **Sharp amended statements** ([`HolonomicLifting.lean`](Papers/arxiv_2211_04919/HolonomicLifting.lean)):
  - `holonomicLifting_mem_holonomicProbSet_iff`: for any `IFSm` $(X, \Theta, \tau, q)$ and any $\nu \in \mathcal{G}^*(q, 1)$, the lifted measure $dq_x(\theta)\,d\nu(x)$ belongs to $\mathcal{H}(\mathcal{R})$ if and only if $q_x(\Theta) = 1$ for $\nu$-almost every $x \in X$.
  - `holonomicLiftingOfNormalized`: for every normalized `IFSm` ($q_x(\Theta) = 1$ for all $x \in X$) and every $\mathcal{L}_q$-invariant probability measure $\nu$, the lifted measure belongs to $\mathcal{H}(\mathcal{R})$, has first marginal $\nu$, and disintegrates via $x \mapsto q_x$.

## Source & Attribution

- **Title**: *Thermodynamic formalism for general iterated function systems with measures*
- **Authors**: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza
- **Copyright**: Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza (retained under CC BY 4.0)
- **Source**: [`arXiv:2211.04919v1`](https://arxiv.org/abs/2211.04919) (`arXiv math.DS`, 2022-11-09)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, the source work and this adaptation are provided as-is without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: This directory and [`Papers/arxiv_2211_04919.lean`](Papers/arxiv_2211_04919/) contain an AI-generated Lean 4 formalization adapted from `arXiv:2211.04919v1`. Mathematical definitions, statements, and proofs have been translated into Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Scope**: Formalizes all mathematical definitions, propositions, lemmas, theorems, and corollaries across Sections 2–7 of `arXiv:2211.04919v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), exported through [`Papers/arxiv_2211_04919.lean`](Papers/arxiv_2211_04919/). In Section 7, the illustrative chaos-game plot (`PCplot.eps`) is visual exposition, while the underlying four-symbol contractive IFS on $[0, 1]^2$, dyadic partitions, visitation frequencies, empirical measures, and continuous-parameter place-dependent generalization are formalized in [`EconomicsApplication.lean`](Papers/arxiv_2211_04919/EconomicsApplication.lean).
- **Formalization notes**: One statement discrepancy in Section 4 concerning the unit-fiber-mass condition $q_x(\Theta) = 1$ required for the holonomic lifting $dq_x(\theta)\,d\nu(x)$ of an eigenprobability $\nu \in \mathcal{G}^*(q, 1)$ to be a holonomic probability measure is documented with a compiling Lean counterexample and sharp `iff` repair in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2211.04919v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2: `IFSm` basics, orbits, measurability (Def. 2.1, Prop. 2.4) | [`IFSm.lean`](Papers/arxiv_2211_04919/IFSm.lean) | `IsContinuousIFS`, `ifsOrbit`, `ifsStepOrbit`, `supMass`, `infMass`, `IsMeasuredIFS`, `IsNormalizedMeasuredIFS`, `IsMeasuredIFS.measurable_setIntegral_comp` |
| Section 2: Ruelle-type transfer operator $B_q$ | [`TransferOperator.lean`](Papers/arxiv_2211_04919/TransferOperator.lean) | `ifsTransferOp`, `ifsConstTransferOp`, `norm_eq_norm_one_of_nonneg`, positivity, monotonicity, operator norm |
| Section 2: Path space & iterate expectations (Prop. 2.2, Rem. 2.3) | [`PathMeasure.lean`](Papers/arxiv_2211_04919/PathMeasure.lean) | `ifsPathKernel`, `ifsPathMeasure`, `ifsTransferOp_pow_one_eq_integral_ifsPathMeasure` |
| Section 2: Spectral radius & growth rate (Thm. 2.5) | [`SpectralRadius.lean`](Papers/arxiv_2211_04919/SpectralRadius.lean) | `eigenNormalizedMeasure`, `tendstoUniformly_inv_mul_log_ifsTransferOp_pow_one`, `gelfandRadius_ifsTransferOp_eq_of_eigenfunction`, `spectralRadius_real_ifsTransferOp_eq_of_eigenfunction` |
| Section 2: Variable discounting & Matkowski fixed point | [`VariableDiscounting.lean`](Papers/arxiv_2211_04919/VariableDiscounting.lean) | `IsVariableDiscountFun`, `contractionModulus`, Matkowski contraction fixed point, `IsAdmissibleDiscountSeq`, `discountedLogTransferOp`, `discountedFixedPoint` |
| Section 2: Positive eigenfunction existence (Thm. 2.6) | [`EigenfunctionExistence.lean`](Papers/arxiv_2211_04919/EigenfunctionExistence.lean) | `IsUniformlyDeltaBounded`, `IsUniformlyDeltaDominated`, `exists_pos_eigenfunction_ifsTransferOp`, contractive + Hölder log-density sufficiency |
| Section 3: Dual Markov operator $\mathcal{L}_q$ (Def. 3.1) | [`MarkovOperator.lean`](Papers/arxiv_2211_04919/MarkovOperator.lean) | `signedMeasureEquivRegular`, `ifsMarkovMeasure`, `ifsMarkovProb`, `ifsMarkovOp` |
| Section 3: Eigenprobabilities & invariant measures (Thm. 3.2) | [`Eigenmeasures.lean`](Papers/arxiv_2211_04919/Eigenmeasures.lean) | Mass bounds, `ifsEigenprobSet`, `exists_eigenprob_ifsMarkovOp`, `exists_invariant_prob_of_normalized` |
| Section 4: Holonomic probabilities & disintegration (Def. 4.1, Thm. 4.2) | [`Holonomic.lean`](Papers/arxiv_2211_04919/Holonomic.lean) | `thetaDiff`, `IsHolonomicProb`, `holonomicProbSet` (compactness, convexity, nonemptiness via `ifsEmpiricalHolonomicProb`), `exists_disintegration_compactMetric`, `fstMarginal`, `fstCondKernel` |
| Section 4: Holonomic lifting & unit-mass characterization | [`HolonomicLifting.lean`](Papers/arxiv_2211_04919/HolonomicLifting.lean) | `holonomicLifting`, `normalizedLifting`, `holonomicLifting_mem_holonomicProbSet_iff`, `holonomicLiftingOfNormalized`, `exists_nonHolonomic_holonomicLifting_counterexample` |
| Section 5: Variational & average entropy (Defs. 5.1–5.4, Prop. 5.5, Thm. 5.6) | [`Entropy.lean`](Papers/arxiv_2211_04919/Entropy.lean) | `variationalEntropy`, `IsAEAbsolutelyContinuous`, `kernelRadonNikodym`, `averageEntropy`, `IsOptimalFunction`, `integral_neg_log_le_of_prob_densities`, `averageEntropy_le_variationalEntropy`, `averageEntropy_eq_variationalEntropy_of_isOptimalFunction` |
| Section 5: Topological pressure & equilibrium states (Defs. 5.8, 5.11, Lem. 5.9, 5.12, Rem. 5.10, 5.14, Thm. 5.13) | [`Pressure.lean`](Papers/arxiv_2211_04919/Pressure.lean) | `potentialFiberMeasure`, `ifsPressure`, `ifsPressure_eq_iSup_variationalEntropy_add_integral`, `IsIFSEquilibriumState`, `exists_equilibriumState`, `ifsPressure_and_equilibriumState_of_eigenfunction`, `shiftInvBranch`, `ruelleTransferOp` |
| Section 6: Pressure Gâteaux differentiability & uniqueness (Thm. 6.1, Cor. 6.2) | [`Uniqueness.lean`](Papers/arxiv_2211_04919/Uniqueness.lean) | `logPressureFunctional`, `mul_slope_le_mul_slope_logPressureFunctional`, `rightDerivPressure`, `ifsPressureSubdiff`, `teo_gateaux_unicidade`, `unique_fstMarginal_equilibriumStates_of_hasGateauxDerivAt` |
| Section 7: Economic chaos-game IFS & continuous-parameter instantiation | [`EconomicsApplication.lean`](Papers/arxiv_2211_04919/EconomicsApplication.lean) | `GuptaState`, `GuptaSymbol`, `guptaBranch`, `contractingWith_guptaBranch`, `guptaAttractor_eq_univ`, `guptaCylinder`, `guptaVisitationFreq`, `guptaEmpiricalProb`, `exists_invariant_and_equilibrium_continuousEcon` |
