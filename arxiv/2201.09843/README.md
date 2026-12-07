# Constant Sign Green's Function of a Second-Order Perturbed Periodic Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alberto Cabada, Lucía López-Somoza, and Mouhcine Yousfi,
*Constant sign Green's function of a second order perturbed periodic problem*
(`arXiv:2201.09843v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical inaccuracies found in Alberto Cabada, Lucía López-Somoza, and
Mouhcine Yousfi, *Constant sign Green's function of a second order perturbed periodic problem*
(`arXiv:2201.09843v1`, `Cabada-Somoza-Yousfi.tex`), together with
formal counterexamples and amended theorems in `Papers/arxiv_2201_09843/`.

### 1. Lemma 4.4, Items 2 and 3 (`Cabada-Somoza-Yousfi.tex`, lines 422–423)

- **Original statement**:
  - Item 2: *"If $0 \le \delta_2 < M \le \pi^2$ then $G_{M, 0, \delta_2}$ is positive on $I \times I$."*
  - Item 3: *"If $M = \pi^2$ and $0 \le \delta_2 < M$ then $G_{M, 0, \delta_2}$ vanishes at the set $A := \{(0, 0), (0, 1), (1, 0), (1, 1)\}$ and is positive on $(I \times I) \setminus A$."*
- **Issue**: Both statements fail at the boundary case $M = \pi^2$ with $\delta_2 = 0$. When
  $M = \pi^2$ and $\delta_2 = 0$, the explicit Green's function is
  $$G_{\pi^2, 0, 0}(t, s) = \frac{1}{2\pi} \cos\!\left(\pi\!\left(\frac{1}{2} - |t - s|\right)\right) = \frac{1}{2\pi} \sin(\pi |t - s|),$$
  which vanishes along the entire diagonal $\{(t, t) : t \in [0, 1]\}$, not merely at the four
  corners $A$. In particular, $G_{\pi^2, 0, 0}(1/2, 1/2) = 0$ while $(1/2, 1/2) \in [0, 1]^2 \setminus A$.
- **Formal counterexample**: `Papers.arxiv_2201_09843.erratum_lemma4_4_counterexample` in
  [`Delta1Zero.lean`](Papers/arxiv_2201_09843/Delta1Zero.lean) proves $G_{\pi^2, 0, 0}(1/2, 1/2) = 0$ with
  $(1/2, 1/2) \in [0, 1]^2 \setminus \{(0, 0), (0, 1), (1, 0), (1, 1)\}$.
- **Formal repair**:
  - `Papers.arxiv_2201_09843.greenFun_delta1_zero_pos_of_nonneg_lt` proves strict positivity on
    $[0, 1] \times [0, 1]$ under the strict upper bound $0 \le \delta_2 < M < \pi^2$.
  - `Papers.arxiv_2201_09843.greenFun_delta1_zero_pi_sq` proves vanishing precisely on $A$ and
    strict positivity on $([0, 1] \times [0, 1]) \setminus A$ for $M = \pi^2$ and $0 < \delta_2 < \pi^2$.

### 2. Theorem 4.10 (`Cabada-Somoza-Yousfi.tex`, lines 512–514)

- **Original statement**: *"Let $M = -m^2$ with $m \in (0, \infty)$, then the Green's function related to problem (9) is strictly positive on $I \times I$ if and only if $\delta_2 > -\dfrac{m^2(1 + e^m)}{1 + e^m - 2e^{m/2}}$."*
- **Issue**: The standing regime $\delta_2 < -m^2 < 0$ stated in the introductory sentence on line 511
  was omitted from the formal statement of Theorem 4.10. Without the upper bound $\delta_2 < -m^2$,
  taking $\delta_2 = 0 > -m^2 > -\frac{m^2(1 + e^m)}{1 + e^m - 2e^{m/2}}$ yields $G_{-m^2, 0, 0} < 0$
  everywhere on $[0, 1] \times [0, 1]$.
- **Formal counterexample**: `Papers.arxiv_2201_09843.erratum_thm4_10_counterexample` in
  [`Delta1Zero.lean`](Papers/arxiv_2201_09843/Delta1Zero.lean) proves at $m = 1$ and $\delta_2 = 0$ that
  $\delta_2 > -\frac{m^2(1 + e^m)}{1 + e^m - 2e^{m/2}}$ holds while $G_{-1, 0, 0}(0, 0) < 0$.
- **Formal repair**: `Papers.arxiv_2201_09843.greenFun_delta1_zero_pos_iff_of_neg` in
  [`Delta1Zero.lean`](Papers/arxiv_2201_09843/Delta1Zero.lean) establishes the equivalence under the intended regime
  $\delta_2 < -m^2$.

### 3. Corollary 5.9, Item 2 (`Cabada-Somoza-Yousfi.tex`, line 972)

- **Original statement**: *"If $M = -m^2 < 0$, then $G_{M, \delta_1, 0} < 0$ on $I \times I$ if and only if $|\delta_1| < \dfrac{2m e^{m/2}}{1 - e^m}$."*
- **Issue**: For $m > 0$, $1 - e^m < 0$, so $\frac{2m e^{m/2}}{1 - e^m} < 0$ and the inequality
  $|\delta_1| < \frac{2m e^{m/2}}{1 - e^m}$ is vacuous, whereas $G_{-m^2, \delta_1, 0} < 0$ holds
  on $[0, 1] \times [0, 1]$ whenever $|\delta_1| < \frac{2m e^{m/2}}{e^m - 1}$ (including at
  $\delta_1 = 0$). The denominator $1 - e^m$ is a sign typo for $e^m - 1$.
- **Formal counterexample**: `Papers.arxiv_2201_09843.erratum_cor5_9_counterexample` in
  [`GeneralDelta1Pos.lean`](Papers/arxiv_2201_09843/GeneralDelta1Pos.lean) proves at $m = 1$ and $\delta_1 = 0$ that
  $G_{-1, 0, 0}(t, s) < 0$ for all $(t, s) \in [0, 1] \times [0, 1]$ while
  $\frac{2m e^{m/2}}{1 - e^m} < |\delta_1| = 0$.
- **Formal repair**: `Papers.arxiv_2201_09843.greenFun_delta2_zero_neg_iff` in
  [`GeneralDelta1Pos.lean`](Papers/arxiv_2201_09843/GeneralDelta1Pos.lean) proves the sharp equivalence
  $G_{-m^2, \delta_1, 0} < 0$ on $[0, 1] \times [0, 1]$ if and only if
  $|\delta_1| < \frac{2m e^{m/2}}{e^m - 1}$.

## Source & Attribution

- **Title**: *Constant sign Green's function of a second order perturbed periodic problem*
- **Author(s)**: Alberto Cabada, Lucía López-Somoza, Mouhcine Yousfi
- **Copyright**: Copyright © 2022 Alberto Cabada, Lucía López-Somoza, Mouhcine Yousfi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09843 (`arXiv:2201.09843`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

General second-order and $n$-th order nonlocal two-point boundary value problem abstractions are
factored into reusable modules in `PaperLib.Analysis.ODE.NonlocalLinearBVP`:

- `PaperLib.Analysis.ODE.NonlocalLinearBVP.Basic`: Solution predicates (`ODE.IsHomTwoPointBVPSol`,
  `ODE.IsInhomTwoPointBVPSol`, `ODE.IsNonlocalTwoPointBVPSol`) and Green's function specification
  (`ODE.IsHomGreenFunctionOn`).
- `PaperLib.Analysis.ODE.NonlocalLinearBVP.Green`: Uniqueness, joint continuity, and existence
  criteria for homogeneous two-point Green's functions (`ODE.existsUnique_isHomGreenFunctionOn_iff`).
- `PaperLib.Analysis.ODE.NonlocalLinearBVP.Perturbation`: Explicit rank-one Sherman–Morrison
  Green's function (`ODE.nonlocalGreenFunction`) and well-posedness for nonlocal integral
  perturbations (`ODE.existsUnique_isNonlocalTwoPointBVPSol`).

The paper-specific formalization lives inside `namespace Papers.arxiv_2201_09843` across six
modules exported by `Papers/arxiv_2201_09843.lean`:

- [`Papers/arxiv_2201_09843/Defs.lean`](Papers/arxiv_2201_09843/Defs.lean): Perturbed periodic BVP (`IsPerturbedPeriodicSol`),
  bridge to `ODE.IsNonlocalTwoPointBVPSol` (`isPerturbedPeriodicSol_iff_isNonlocalTwoPointBVPSol`),
  non-resonant spectrum predicate (`IsNonResonant`), explicit piecewise Green's function
  `greenFun` ($G_{M, \delta_1, \delta_2}$) across $M > 0$, $M < 0$, and $M = 0$, regularity and
  integral identities (`continuous_greenFun`, `integral_greenFun_t`), and threshold functions
  `negUpperBound` ($f(M)$), `posLowerBound` ($g(M)$), and `posSplitBound` ($k(M)$).
- [`Papers/arxiv_2201_09843/Spectrum.lean`](Papers/arxiv_2201_09843/Spectrum.lean): Exact spectral characterization of
  uniqueness (`isPerturbedPeriodicSol_hom_unique_iff`, Section 4 spectrum characterization) and
  representation of the unique solution by the Green's integral (`isPerturbedPeriodicSol_greenIntegral`).
- [`Papers/arxiv_2201_09843/GreenSymmetry.lean`](Papers/arxiv_2201_09843/GreenSymmetry.lean): Uniqueness of the Green's
  kernel (`eq_greenFun_of_isGreenKernel`), symmetry $G_{M, \delta_1, \delta_2}(t, s) =
  G_{M, -\delta_1, \delta_2}(1 - t, 1 - s)$ (`greenFun_symm`, Lemma 3.1), and boundary/diagonal
  vanishing of constant-sign Green's functions (`vanish_point_of_constant_sign`, Lemma 3.2).
- [`Papers/arxiv_2201_09843/Delta1Zero.lean`](Papers/arxiv_2201_09843/Delta1Zero.lean): Complete characterization of
  constant-sign regions for $\delta_1 = 0$ (Lemmas 4.1–4.4 and Theorems 4.5–4.10), together with
  formal counterexamples (`erratum_lemma4_4_counterexample`, `erratum_thm4_10_counterexample`) and
  amended statements for the boundary/regime omissions noted in `## Formalization Notes`.
- [`Papers/arxiv_2201_09843/GeneralDelta1Neg.lean`](Papers/arxiv_2201_09843/GeneralDelta1Neg.lean): Sign dichotomy and
  vanishing criteria for general $\delta_1$ (Corollary 5.1, Lemmas 5.2–5.3) and exact
  characterization of strictly negative Green's functions for $M \neq 0$ and $M = 0$
  (`greenFun_neg_iff_of_ne_zero`, Theorem 5.4; `greenFun_zero_neg_iff`, Theorem 5.5).
- [`Papers/arxiv_2201_09843/GeneralDelta1Pos.lean`](Papers/arxiv_2201_09843/GeneralDelta1Pos.lean): Exact characterization
  of strictly positive Green's functions for $M = m^2 > 0$, $M = -m^2 < 0$, and $M = 0$
  (`greenFun_pos_iff_of_pos`, Theorem 5.6; `greenFun_pos_iff_of_neg`, Theorem 5.7;
  `greenFun_zero_pos_iff`, Theorem 5.8), the $\delta_2 = 0$ specialization (`greenFun_delta2_zero_pos_iff`
  and `greenFun_delta2_zero_neg_iff`, Corollary 5.9, with formal counterexample
  `erratum_cor5_9_counterexample`), and non-vacuity witnesses (`nonvacuous_pos_region_witness`,
  `nonvacuous_neg_region_witness`).

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2201.09843v1`) | Lean Declaration (`Papers.arxiv_2201_09843.*` unless qualified) | Module |
|---|---|---|
| Problem (1) | `IsPerturbedPeriodicSol`, `isPerturbedPeriodicSol_iff_isNonlocalTwoPointBVPSol` | `Defs.lean` |
| Lemma 2.1 | `ODE.existsUnique_isHomGreenFunctionOn_iff` | `PaperLib.Analysis.ODE.NonlocalLinearBVP.Green` |
| Theorem 2.2 | `ODE.existsUnique_isNonlocalTwoPointBVPSol`, `ODE.nonlocalGreenFunction` | `PaperLib.Analysis.ODE.NonlocalLinearBVP.Perturbation` |
| Section 4 spectrum characterization | `isPerturbedPeriodicSol_hom_unique_iff` | `Spectrum.lean` |
| Explicit Green's function $G_{M,\delta_1,\delta_2}$ | `greenFun`, `isPerturbedPeriodicSol_greenIntegral` | `Defs.lean`, `Spectrum.lean` |
| Lemma 3.1 | `greenFun_symm` | `GreenSymmetry.lean` |
| Lemma 3.2 | `vanish_point_of_constant_sign` | `GreenSymmetry.lean` |
| Lemma 4.1 | `vanish_diag_of_delta1_zero_nonneg` | `Delta1Zero.lean` |
| Lemma 4.2 | `vanish_boundary_of_delta1_zero_nonpos` | `Delta1Zero.lean` |
| Lemma 4.3 | `not_constant_sign_delta1_zero_of_gt_pi_sq` | `Delta1Zero.lean` |
| Lemma 4.4 (repaired) | `greenFun_delta1_zero_neg_of_lt_le_zero`, `greenFun_delta1_zero_pos_of_nonneg_lt`, `greenFun_delta1_zero_pi_sq` | `Delta1Zero.lean` |
| Theorem 4.5 | `greenFun_delta1_zero_pos_iff_of_pos` | `Delta1Zero.lean` |
| Theorem 4.6 | `greenFun_delta1_zero_neg_iff_of_neg` | `Delta1Zero.lean` |
| Theorem 4.7 | `greenFun_zero_delta1_zero_neg_iff` | `Delta1Zero.lean` |
| Theorem 4.8 | `greenFun_zero_delta1_zero_pos_iff` | `Delta1Zero.lean` |
| Theorem 4.9 | `greenFun_delta1_zero_neg_iff_of_pos` | `Delta1Zero.lean` |
| Theorem 4.10 (repaired) | `greenFun_delta1_zero_pos_iff_of_neg` | `Delta1Zero.lean` |
| Corollary 5.1 | `sign_dichotomy_of_delta1_zero_pos`, `sign_dichotomy_of_delta1_zero_neg` | `GeneralDelta1Neg.lean` |
| Lemma 5.2 | `sign_change_of_delta1_zero_sign_change` | `GeneralDelta1Neg.lean` |
| Lemma 5.3 | `vanish_right_or_diag_of_delta1_pos` | `GeneralDelta1Neg.lean` |
| Theorem 5.4 | `greenFun_neg_iff_of_ne_zero` | `GeneralDelta1Neg.lean` |
| Theorem 5.5 | `greenFun_zero_neg_iff` | `GeneralDelta1Neg.lean` |
| Theorem 5.6 | `greenFun_pos_iff_of_pos` | `GeneralDelta1Pos.lean` |
| Theorem 5.7 | `greenFun_pos_iff_of_neg` | `GeneralDelta1Pos.lean` |
| Theorem 5.8 | `greenFun_zero_pos_iff` | `GeneralDelta1Pos.lean` |
| Corollary 5.9 (repaired) | `greenFun_delta2_zero_pos_iff`, `greenFun_delta2_zero_neg_iff` | `GeneralDelta1Pos.lean` |
