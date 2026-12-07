# Lean 4 Formalization: Non-Invertible Two-Dimensional Border-Collision Normal Form (`arXiv:2210.14445v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

> Hammed Olawale Fatoyinbo and David J. W. Simpson, *A synopsis of the non-invertible,
> two-dimensional, border-collision normal form with applications to power converters*,
> `arXiv:2210.14445v1` (DOI: `10.1142/S0218127423300197`).

## Overview & Verification Scope

All definitions, algebraic derivations, bifurcation boundary characterizations, symbolic periodic-orbit
existence theorems, exact boost-converter ODE flows and Jacobians, and certified rational Taylor
enclosures are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

- **Mathematical coverage**:
  - **Section 2**: General two-dimensional continuous piecewise-$C^2$ border-collision
    map (Eq. (2)), transversality condition $c = (1 - a_{22}) b_1 + a_{12} b_2 \ne 0$
    (Eq. (3)), leading-order fixed-point formulas (Eqs. (4)–(5)),
    $O(\eta^2)$ persistence and $C^2$ implicit-function uniqueness of fixed-point branches for
    piecewise-$C^2$ maps (`NormalFormNonlinear.lean`), full $O(\|(\eta, x, y)\|^2)$ normalizing
    affine conjugacy (Eqs. (8)–(10)), parameter scaling ($\mu \mapsto \pm 1$),
    bifurcation at $\mu = 0$, sign-reversal involution $(x, y, \mu) \mapsto (-x, -y, -\mu)$ reducing
    $\delta_L \delta_R < 0$ to the open fourth quadrant $Q_4$, upper half-plane invariance, and
    the benchmark transition (Eq. (11)) from a stable $LRR$-cycle ($\mu < 0$) to a
    stable $LRRR$-cycle ($\mu > 0$).
  - **Section 3 & Appendix A**: Dynamics for $\mu < 0$, vertical fixed-point
    stability strip $-\delta_L - 1 < \tau_L < \delta_L + 1$, unit-circle non-real complex-conjugate
    eigenvalues on $\delta_L = 1$ ($-2 < \tau_L < 2$, noting the source's loose `"purely imaginary"`
    terminology), period-2 $LR$-cycle stability region and boundary curves, exhaustive seven-subset
    partition `(i)`–`(vii)` of $Q_4$ off the dividing curves, instability of $LRR$-cycles below
    $\gamma_3$, Farey period-adding mediant bounds, $LRR$-cycle boundary curves
    Eqs. (24)–(25), cubic vertex elimination Eq. (26), discriminant
    curve $\zeta_3$, non-emptiness and constructive existence of strictly admissible Schur-stable
    upper $LRR$-cycles throughout subset `(i)` ($\zeta_3 > 0$), emptiness of the upper region
    throughout subset `(vii)` ($\zeta_3 < 0$), and full characterization of admissible Schur-stable
    $LRR$-cycles across subsets `(i)`, `(ii)`, `(iii)`, and `(vii)`.
  - **Section 4**: Dynamics for $\mu > 0$, horizontal fixed-point stability strip
    $-\delta_R - 1 < \tau_R < \delta_R + 1$, stability strip of $M_p = A_R A_L^{p-1}$, family of
    curves $\gamma_p$ ($\delta_R = -1/\delta_L^{p-1}$), strict monotonicity in $p$ for both
    $0 < \delta_L < 1$ and $1 < \delta_L$, strict monotonicity in $\delta_L$, limiting behavior as
    $p \to \infty$ ($\gamma_p \to 0$ for $\delta_L > 1$, $\gamma_p \to -\infty$ for $0 < \delta_L < 1$,
    and $\delta_L(p) \to 1$), impossibility below $\gamma_p$, and constructive existence of
    strictly admissible Schur-stable $L^{p-1} R$-cycles for every $p \ge 2$ above $\gamma_p$.
  - **Section 5**: Current-mode controlled boost converter model of Deane
    (Eqs. (15)–(20)), exact closed/open ODE solutions, continuity of the
    stroboscopic return map $g$, analytical Jacobians of $g_L$, $g_R$, $g_R \circ g_R$, and
    $g_R \circ g_L$, non-invertibility ($\det Dg_R < 0 < \det Dg_L$), piecewise second-iterate
    map `boostSecondIterate` (Eq. (21)), local coincidence $g^{[2]} = f$ near
    the grazing point, sign-reversing $O(\|q\|^2)$ conjugacy to `bcnfMap` with exact transversality
    $c = \Delta > 0$, certified rational Taylor enclosures on `R ∈ [16, 20]` (verifying
    period-2 grazing orbits, `inQ4Subset .vii`, red-strip stability, non-invertibility, and full
    `criticality_flip_bcnf` conclusions), nominal bounds at `R = 20`, criticality flips at `R = 18`
    and `R = 16`, and intermediate-value existence of the crossing $R_* \in (16.86, 16.87)$ across
    $\tau_R = (1 + \delta_L)(1 + \delta_R)/\tau_L$.
- **Boundary-label erratum**: Section 3.2 of `arXiv:2210.14445v1` transposes the $+1$ and $-1$
  eigenvalue labels on the lower and upper boundaries of the $LR$-cycle region; exact characterizations
  are formalized in [`BifurcationRegimes.lean`](Papers/arxiv_2210_14445/BifurcationRegimes.lean) and explicit `inQ4Subset .i`
  counterexamples are verified in [`Errata.lean`](Papers/arxiv_2210_14445/Errata.lean) and documented in [Formalization Notes](#formalization-notes).
- **Numerical illustrations**: Two-dimensional grid-sampling color maps, time-series trajectories,
  and numerical parameter sweeps in the paper's figures serve as visual illustrations; all
  analytical theorems, symbolic cycle constructions, asymptotic normal-form reductions, and
  certified parameter bounds in the paper are proved formally.

## Module Map

| File | Description |
| :--- | :--- |
| [`Papers/arxiv_2210_14445.lean`](Papers/arxiv_2210_14445/) | Root umbrella module re-exporting all 10 formalization modules. |
| [`Defs.lean`](Papers/arxiv_2210_14445/Defs.lean) | Core definitions (`bcnfMap`, `leftPieceMatrix`, `rightPieceMatrix`, `IsSchurMatrix2`, `fourthQuadrant`, `gammaTwoCurve`, `gammaThreeCurve`, `gammaPCurve`, `zetaThreeCubicPoly`, `zetaThreeDiscriminant`, `BoostConverter`, `boostStroboscopicMap`, `deaneBoostParams`) and `@[simp]` API. |
| [`NormalFormDerivation.lean`](Papers/arxiv_2210_14445/NormalFormDerivation.lean) | Section 2 (Part I): piecewise-linear truncation (Eq. (2)), `IsGeneralBCBMap`, transversality, leading-order fixed points, normalizing coordinate change, symmetries, and benchmark (Eq. (11)). |
| [`NormalFormNonlinear.lean`](Papers/arxiv_2210_14445/NormalFormNonlinear.lean) | Section 2 (Part II): piecewise-`C^2` Taylor extraction, `O(η^2)` fixed-point branch persistence and `C^2` implicit-function uniqueness, and full `O(‖q‖^2)` normal-form conjugacy for `IsGeneralBCBMap`. |
| [`BifurcationRegimes.lean`](Papers/arxiv_2210_14445/BifurcationRegimes.lean) | Section 3 ($\mu < 0$): fixed-point strip, `δ_L = 1` unit-circle eigenvalues, `LR`-cycle cyan region, 7-subset partition of `Q_4`, `LRR`-cycle instability below `γ_3`, and Farey mediant ordering. |
| [`CubicLRR.lean`](Papers/arxiv_2210_14445/CubicLRR.lean) | Appendix A: `LRR`-cycle boundaries (Eqs. (24)–(25)), cubic elimination (Eq. (26)), `ζ_3` sign on `γ_3 < δ_R ≤ -1`, exhaustive partition, `(i)` non-emptiness vs `(vii)` emptiness, and full `Q_4` subset characterization. |
| [`PeriodIncrementing.lean`](Papers/arxiv_2210_14445/PeriodIncrementing.lean) | Section 4 ($\mu > 0$): horizontal fixed-point strip, `M_p` stability strip, `γ_p` monotonicity (`0 < δ_L < 1`, `1 < δ_L`, in `δ_L`), `p → ∞` limits, instability below `γ_p`, and constructive `L^(p-1) R`-cycles for `p ≥ 2`. |
| [`BoostConverter.lean`](Papers/arxiv_2210_14445/BoostConverter.lean) | Section 5 (Part I): closed/open ODE flows, stroboscopic map continuity, analytical Jacobians, `det Dg_R < 0 < det Dg_L`, second-iterate map `boostSecondIterate`, sign-reversing conjugacy, and `criticality_flip_bcnf`. |
| [`BoostConverterIntervals.lean`](Papers/arxiv_2210_14445/BoostConverterIntervals.lean) | Section 5 (Part IIa): Deane's circuit parameter family, period-2 grazing `RR`-cycle verification, and certified rational alternating Taylor enclosures (`deane_point_certified`, `deane_interval_box_certified`). |
| [`BoostConverterDeane.lean`](Papers/arxiv_2210_14445/BoostConverterDeane.lean) | Section 5 (Part IIb): uniform `R ∈ [16, 20]` regime certification, transversality `c = grazingSystemDet P`, `R = 20` conjugacy and bounds, `R = 16, 18` criticality, and existence of `R_* ∈ (16.86, 16.87)`. |
| [`Errata.lean`](Papers/arxiv_2210_14445/Errata.lean) | Concrete `inQ4Subset .i` counterexamples verifying the transposed `LR`-cycle boundary eigenvalue labels in Section 3.2. |
| [Formalization Notes](#formalization-notes) | Detailed mathematical note on the Section 3.2 boundary eigenvalue label transposition. |

## Source & Attribution

- **Title**: *A synopsis of the non-invertible, two-dimensional, border-collision normal form with applications to power converters*
- **Author(s)**: Hammed Olawale Fatoyinbo, David J. W. Simpson
- **Copyright**: Copyright © 2022 Hammed Olawale Fatoyinbo, David J. W. Simpson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14445 (`arXiv:2210.14445v1`); DOI: https://doi.org/10.1142/S0218127423300197; arXiv nlin.CD (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records a mathematical discrepancy identified in the compiled source of
H. O. Fatoyinbo and D. J. W. Simpson, *A synopsis of the non-invertible, two-dimensional,
border-collision normal form with applications to power converters* (`arXiv:2210.14445v1`,
`NoninvertibleBCNF1.tex`), together with its Lean 4 verification in
[`Papers/arxiv_2210_14445/Errata.lean`](Papers/arxiv_2210_14445/Errata.lean).

### 1. Transposed Eigenvalue Labels on the `LR`-Cycle Stability Boundaries (Section 3.2)

- **Compiled source location**: `NoninvertibleBCNF1.tex`, Section 3.2 (lines 461–465).
- **Source statement**: For the period-2 `LR`-cycle stability region in subset `(i)` of the
  fourth quadrant $Q_4 = \{(\delta_L, \delta_R) \mid \delta_L > 0,\, \delta_R < 0\}$ (with
  $\tau_L < 0$), the text states that the region is bounded below by
  $$\tau_R = \frac{(1 + \delta_L)(1 + \delta_R)}{\tau_L},$$
  where the $LR$-cycle is said to have an eigenvalue of $-1$, and bounded above by
  $$\tau_R = \frac{(\delta_L - 1)(1 - \delta_R)}{\tau_L},$$
  where it is said to have an eigenvalue of $1$.
- **Discrepancy**: The two eigenvalue labels ($-1$ vs. $+1$) are transposed. The stability
  multipliers of an admissible $LR$-cycle are the eigenvalues of $M = A_R A_L$, which has
  $\operatorname{tr}(M) = \tau_L \tau_R - \delta_L - \delta_R$ and
  $\det(M) = \delta_L \delta_R$. Evaluating the characteristic polynomial
  $p(\lambda) = \lambda^2 - \operatorname{tr}(M)\lambda + \det(M)$ at $\lambda = \pm 1$ yields:
  - $p(1) = 1 - \operatorname{tr}(M) + \det(M) = (1 + \delta_L)(1 + \delta_R) - \tau_L \tau_R$, so
    $M$ has eigenvalue $+1$ (fold/saddle-node border collision) if and only if
    $\tau_R = \frac{(1 + \delta_L)(1 + \delta_R)}{\tau_L}$ (note that Section 5, line 969
    correctly identifies this same curve as the locus where the $LR$-cycle attains eigenvalue $1$);
  - $p(-1) = 1 + \operatorname{tr}(M) + \det(M) = \tau_L \tau_R - (\delta_L - 1)(1 - \delta_R)$, so
    $M$ has eigenvalue $-1$ (period-doubling flip) if and only if
    $\tau_R = \frac{(\delta_L - 1)(1 - \delta_R)}{\tau_L}$.
- **Formal verification & counterexamples** (all proved under standard Lean axioms in
  [`BifurcationRegimes.lean`](Papers/arxiv_2210_14445/BifurcationRegimes.lean) and [`Errata.lean`](Papers/arxiv_2210_14445/Errata.lean)):
  - `Papers.arxiv_2210_14445.lrCycle_eigenvalue_one_iff` and
    `Papers.arxiv_2210_14445.lrCycle_eigenvalue_neg_one_iff` in `BifurcationRegimes.lean`
    establish the exact algebraic equivalences for all $\tau_L \ne 0$.
  - `Papers.arxiv_2210_14445.erratum_lrCycle_lowerBoundary_eigenvalue_one` in `Errata.lean`
    explicitly verifies `inQ4Subset .i (2/5, -2/25)` for the concrete parameter point
    $(\tau_L, \delta_L, \tau_R, \delta_R) = (-4, 2/5, -161/500, -2/25)$ on the lower boundary
    $\tau_R = (1 + \delta_L)(1 + \delta_R)/\tau_L$, proving that $A_R A_L$ has eigenvalue $+1$ and
    does not have eigenvalue $-1$.
  - `Papers.arxiv_2210_14445.erratum_lrCycle_upperBoundary_eigenvalue_neg_one` in `Errata.lean`
    explicitly verifies `inQ4Subset .i (2/5, -2/25)` for the concrete parameter point
    $(\tau_L, \delta_L, \tau_R, \delta_R) = (-4, 2/5, 81/500, -2/25)$ on the upper boundary
    $\tau_R = (\delta_L - 1)(1 - \delta_R)/\tau_L$, together with the explicit admissible period-2
    $LR$-cycle $(-541/968, 13/121) \mapsto (325/242, 541/2420) \mapsto (-541/968, 13/121)$ for
    $\mu = -1$, proving that $A_R A_L$ has eigenvalue $-1$ and does not have eigenvalue $+1$.
