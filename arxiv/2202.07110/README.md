# Formalization of `arXiv:2202.07110`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nilay Duruk Mutlubas and Igor Leite Freire, *"The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm equation"*, `arXiv:2202.07110v1` (DOI: [10.1080/00036811.2022.2057304](https://doi.org/10.1080/00036811.2022.2057304), *Applicable Analysis*, 2022).

## Overview

The paper studies the three-parameter family of generalized Camassa–Holm equations on the unit circle $\mathbb{S} \simeq \mathbb{R}/\mathbb{Z}$ with $(p+1)$-order nonlinearities (`1.0.1`):
$$u_t - u_{txx} + (b+c)u^p u_x = b u^{p-1} u_x u_{xx} + c u^p u_{xxx}, \qquad b \ge 0,\ c > 0,\ p \in \mathbb{N}_{\ge 1},$$
and in particular the periodic $0$-equation `(2.2.1)` ($b = 0, p = 1$). Every compiled definition, equation, lemma, proposition, theorem, and corollary in `template.tex` is formalized in `namespace Papers.arxiv_2202_07110` using canonical periodic and fractional torus Sobolev spaces (`UnitAddTorus.PeriodicSobolev 1 1 m` and `UnitAddTorus.RealFracSobolev (Fin 1) s`), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title:** The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm equation
- **Authors:** Nilay Duruk Mutlubas, Igor Leite Freire
- **Publication:** *Applicable Analysis*, 2022 (`arXiv:2202.07110v1`, https://arxiv.org/abs/2202.07110v1, DOI: https://doi.org/10.1080/00036811.2022.2057304)
- **Copyright & License:** Original paper copyright (c) 2022 the author(s), distributed under the Creative Commons Attribution 4.0 International License (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
- **Adaptation & Non-Endorsement:** This directory contains an AI-generated Lean 4 formalization adapting the mathematical definitions, statements, and proofs into Lean 4. No endorsement by the original authors is implied.

## Theorem & Result Map

| Source Label (`template.tex`) | Lean Declaration (`Papers.arxiv_2202_07110.*`) | Module |
| :--- | :--- | :--- |
| `(1.0.1)`, `(2.2.1)`, `(3.0.1)`, `(6.0.5)` | `IsStrongSolutionOn`, `IsZeroEqSolutionOn`, `IsMomentumSolutionOn`, `IsNonlocalSolutionOn` | `Defs.lean` |
| `(3.0.4)`, `(3.0.5)`, `(4.0.4)`, `(6.0.1)`–`(6.0.2)` | `conservedH1`, `conservedH2`, `functionalI`, `nonlocalDensity`, `nonlocalInvDensity`, `nonlocalFlux` | `Defs.lean` |
| `(1.0.1)` $\iff$ `(3.0.1)` $\iff$ `(6.0.5)` | `isStrongSolutionOn_iff_isMomentumSolutionOn`, `isStrongSolutionOn_iff_isNonlocalSolutionOn` | `Equivalences.lean` |
| `(3.0.4)`, `(3.0.5)`, `(3.0.6)` | `conservedH1_eq_of_isStrongSolutionOn`, `conservedH2_eq_of_isStrongSolutionOn`, `integral_evalLift_momentum_eq_of_isStrongSolutionOn` | `ConservationLaws.lean` |
| `thm3.1` (`L252`) | `thm3_1`, `thm3_1_global` | `LagrangianODE.lean` |
| `cor3.1` (`L296`) | `cor3_1`, `cor3_1_strict` | `LagrangianODE.lean` |
| `thm3.2` (`L335`) | `thm3_2_of_u_nonSignChanging`, `thm3_2_of_m0_nonSignChanging`, `thm3_2` | `ConservationLaws.lean`, `GlobalAndBlowUp.lean` |
| `cor3.2` (`L343`) | `cor3_2` | `GlobalAndBlowUp.lean` |
| `lem4.1` (`L365`) | `lem4_1_sharp`, `lem4_1`, `lem4_1_ici` | `GlobalAndBlowUp.lean` |
| `(4.0.1)`–`(4.0.4)` (`L409`–`L429`) | `hasDerivWithinAt_conservedH1_half_of_isZeroEqSolutionOn`, `hasDerivWithinAt_ux_h1_sq_of_isZeroEqSolutionOn`, `hasDerivWithinAt_uxx_h1_sq_of_isZeroEqSolutionOn`, `hasDerivWithinAt_functionalI_of_isZeroEqSolutionOn` | `H3EnergyIdentity.lean` |
| `lem4.2` (`L401`) | `lem4_2_of_deriv_bdd`, `lem4_2_explicit`, `lem4_2`, `lem4_2_functionalI`, `lem4_2_ici` | `GlobalAndBlowUp.lean` |
| `lem5.1` (`L452`) | `lem5_1_of_deriv_bdd`, `lem5_1` | `GlobalAndBlowUp.lean` |
| `thm2.2` (`L211`) | `thm2_2_finite`, `thm2_2`, `thm2_2_continuation` | `GlobalAndBlowUp.lean`, `GlobalExistence.lean` |
| `thm2.1` (`L192`) | `thm2_1`, `thm2_1_extend` | `GlobalExistence.lean` |
| `prop6.1` (`L532`) | `prop6_1_isH1`, `prop6_1_isH2_odd`, `prop6_1_isH2_even_of_nonSignChanging`, `prop6_1` | `UniqueContinuation.lean` |
| `cor6.1` (`L551`) | `cor6_1`, `cor6_1_strong` | `UniqueContinuation.lean` |
| `prop6.2` (`L561`) | `prop6_2_core`, `prop6_2` | `UniqueContinuation.lean` |
| `thm2.3` (`L225`) | `thm2_3` | `UniqueContinuation.lean` |
| `thm2.4` (`L237`) | `thm2_4`, `thm2_4'` | `UniqueContinuation.lean` |
| `thm6.1` (`L601`) | `thm6_1`, `thm6_1_ici` | `UniqueContinuation.lean` |
| Joint-hypothesis witnesses | `witness_global_positiveWave`, `witness_thm2_2`, `witness_unique_continuation_nondegenerate`, `witness_thm2_3_and_thm2_4_hypotheses` | `GlobalExistence.lean` |

## Module Structure

- `Papers/arxiv_2202_07110.lean`: Public re-export umbrella.
- `Papers/arxiv_2202_07110/Defs.lean`: Standing parameter predicates (`StandingParams`, `IsZeroEqParams`, `IsH1`, `IsH2`), `fracEval`, `fracDeriv`, zero-order multiplier operators, conserved functionals, and solution predicates.
- `Papers/arxiv_2202_07110/Equivalences.lean`: Functional norm equivalence `(4.0.4)`, spectral commutation identities, and equivalences among `(1.0.1)`, `(3.0.1)`, and `(6.0.5)`.
- `Papers/arxiv_2202_07110/ConservationLaws.lean`: Conservation of $\mathcal{H}_1$, $\mathcal{H}_2$, total momentum `(3.0.6)`, sharp divergence identity repairing `template.tex:322`, and the $u$-sign half of Theorem 3.2.
- `Papers/arxiv_2202_07110/LagrangianODE.lean`: Characteristic flow ODE `(3.0.2)`–`(3.0.3)`, positive Jacobian, increasing diffeomorphism property, momentum transport, Theorem 3.1, and Corollary 3.1.
- `Papers/arxiv_2202_07110/PeriodicConvolution.lean`: Uniform-in-$\varepsilon$ $L^2$ bounds for periodic mollifiers and Friedrichs commutators.
- `Papers/arxiv_2202_07110/FracAlgebra.lean`: Banach-algebra pointwise multiplication and Helmholtz convolution bridges in `RealFracSobolev (Fin 1) σ` (`σ > 1/2`).
- `Papers/arxiv_2202_07110/FracEstimates.lean`: Commutator and bilinear $H^{s-1}$ energy estimates for nonlocal solutions.
- `Papers/arxiv_2202_07110/EnergyUniqueness.lean`: Time-reversal invariance and forward/backward uniqueness in $H^s(\mathbb{S})$ (`s > 3/2`) and $H^3(\mathbb{S})$.
- `Papers/arxiv_2202_07110/GalerkinApprox.lean`: Finite-mode Galerkin ODE system on `[-N, N]` and uniform $H^3$ energy ball bounds for `(2.2.1)`.
- `Papers/arxiv_2202_07110/H3EnergyIdentity.lean`: Mollified $H^3(\mathbb{S})$ energy identities `(4.0.1)`–`(4.0.4)` and exponential Grönwall estimates.
- `Papers/arxiv_2202_07110/LocalWellPosedness.lean`: Local existence, two-sided existence, gluing, and $H^3$-bounded continuation for `(2.2.1)`.
- `Papers/arxiv_2202_07110/GlobalAndBlowUp.lean`: Theorem 3.2 ($m_0$ half), Corollary 3.2, Lemma 4.1, Lemma 4.2, Lemma 5.1, and Theorem 2.2.
- `Papers/arxiv_2202_07110/UniqueContinuation.lean`: Sharp Proposition 6.1 (plus $b=0$ counterexample), Corollary 6.1, Proposition 6.2, Theorem 2.3, Theorem 2.4, and Theorem 6.1.
- `Papers/arxiv_2202_07110/GlobalExistence.lean`: Theorem 2.1 (global existence and uniqueness in $H^3(\mathbb{S})$), blow-up continuation criterion, and unconditional non-degenerate joint-hypothesis witnesses.

## Formalization Notes

1. **Momentum divergence flux coefficient (`template.tex:322`)**: At `template.tex:322`, the divergence identity for $\partial_t(u - u_{xx})$ lists the leading power-term coefficient as $\frac{c}{p+1} u^{p+1}$ instead of $\frac{b+c}{p+1} u^{p+1}$. When $b \ne 0$, the literal identity with $\frac{c}{p+1}$ fails under standing hypotheses `StandingParams`, `IsH1`, and `IsH2` at $(b, c, p) = (1, 1, 1)$ on $u(x) = 2 + \cos(2\pi x)$, as verified in `Papers.arxiv_2202_07110.template_322_div_identity_counterexample`. The exact identity with $\frac{b+c}{p+1}$ is proved in `Papers.arxiv_2202_07110.momentum_divergence_eq`, and the integrated conservation law `(3.0.6)` (`integral_evalLift_momentum_eq_of_isStrongSolutionOn`) holds identically.
2. **Non-zero constant solutions in Proposition 6.1 at $b = 0$ (`template.tex:540`)**: Under **H1** ($p = 1$, $b \in [0, 3c]$) with $b = 0$, the nonlocal density `(6.0.1)` reduces to $f_t(x) = \frac{3c}{2} u_x(t,x)^2$. Consequently, any nonzero constant solution $u(t, x) \equiv \alpha \ne 0$ satisfies $f_t \equiv 0$ and $\Lambda^{-2} f_t \equiv 0$ everywhere even though $u \ne 0$, refuting the literal equivalence $u(t, \cdot) = 0 \Leftrightarrow f_t = 0$ at $b = 0$ (`Papers.arxiv_2202_07110.prop6_1_b_zero_counterexample`, `prop6_1_b_zero_counterexample_strong`). The sharp classification proved in `Papers.arxiv_2202_07110.prop6_1` (`prop6_1_isH1`) shows $f_t \equiv 0 \iff u(t, \cdot) = 0$ when $b > 0$ and $f_t \equiv 0 \iff u_x(t, \cdot) = 0$ when $b = 0$; downstream Proposition 6.2 and Theorems 2.3–2.4 remain valid at $b = 0$ because vanishing on $[x_0, x_1]$ pins the spatial constant to $0$ (and nonzero constants persist globally by `eq_const_of_isNonlocalSolutionOn_const_at`).
3. **Domain notation and norm equivalence details (`template.tex:226, 238, 336, 440`)**: The statements of Theorem 2.3 (`thm2.3`), Theorem 2.4 (`thm2.4`), and Theorem 3.2 (`thm3.2`) in `template.tex` write $H^s(\mathbb{R})$ / $H^3(\mathbb{R})$ by typographical slip for the periodic spaces $H^s(\mathbb{S})$ / $H^3(\mathbb{S})$ specified in Section 2.1 and used throughout the proofs; the formalization uses the periodic Sobolev spaces on $\mathbb{S}$. In Lemma 4.2 (`lem4.2`), differentiating $\|u(t)\|_{H^3(\mathbb{S})}^2$ directly alongside $I(u(t))$ yields $\|u(t)\|_{H^3(\mathbb{S})} \le e^{c A t}\|u_0\|_{H^3(\mathbb{S})}$ cleanly with $A = \frac{1}{2}\|u_0\|_{L^1(\mathbb{S})}$.
