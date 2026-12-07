# Formalization of `arXiv:2211.02512v7`

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *On some collinear configurations in the planar three-body problem*
**Author**: Alexei Tsygvintsev (UMPA, École Normale Supérieure de Lyon; revised 15 June 2023)
**Source**: `arxiv29sep.tex`
**Lean Entrypoint**: `'Papers.arxiv_2211_02512'` ([`Papers/arxiv_2211_02512.lean`](Papers/arxiv_2211_02512/))

---

## Source & Attribution

- **Title**: *On some collinear configurations in the planar three-body problem*
- **Author(s)**: Alexei Tsygvintsev
- **Copyright**: Copyright © 2022 Alexei Tsygvintsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02512 (`arXiv:2211.02512v7`); DOI: https://doi.org/10.1088/1361-6544/ad073d; Nonlinearity 36 6827, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Architecture & Module Overview

This formalization uses canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- **`Mathlib`**: Complex normed geometry, `Collinear ℝ`, `Real.rpow` and Hölder's inequality (`Mathlib.Analysis.MeanInequalities`), real calculus derivatives, and interval FTC (`intervalIntegral.integral_pos`).
- **`TauCeti`**: Matrix Frobenius inner product (`TauCeti.Analysis.Matrix.Frobenius`: `⟪·, ·⟫_ℝ`, `Matrix.frobenius_real_inner_eq_sum_mul`).
- **`PaperLib`**:
  - [`PaperLib/Dynamics/Hamiltonian/McGehee/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Hamiltonian/McGehee/Basic.lean) & [`Potential.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Hamiltonian/McGehee/Potential.lean): `Dynamics.IsCollisionFree`, `Dynamics.massNormSq`, `Dynamics.newtonianPotential`, `Dynamics.newtonianGrad`, `Dynamics.newtonianEnergy`.
  - [`PaperLib/Dynamics/NBody/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/NBody/Basic.lean) & [`Homothetic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/NBody/Homothetic.lean): `Dynamics.totalMass`, `Dynamics.barycenter`, `Dynamics.IsNewtonianSolutionOn`.
  - [`PaperLib/Dynamics/NBodyConservation/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Hamiltonian/NBodyConservation/Basic.lean): `Dynamics.linearMomentum`, `Dynamics.complexAreaCLM`, `Dynamics.angularMomentumComplex`, barycenter/momentum/energy/angular-momentum conservation, and collinearity criteria.
  - [`PaperLib/Analysis/ODE/Sturm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/Sturm.lean): Sturm–Liouville quasi-derivative systems (`ODE.IsSturmLiouvilleSolOn`) and Sturm–Picone comparison (`ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint`).
- **`Papers.arxiv_2211_02512`** (all paper declarations isolated strictly in `namespace Papers.arxiv_2211_02512`):
  - [`Basic.lean`](Papers/arxiv_2211_02512/Basic.lean): Inverse-cubed mutual distances, Wintner–Conley coordinates & $2 \times 2$ position/force matrices, constant basis matrices $A_k$, syzygy & generalised-syzygy definitions and equivalences, and the matrix ODE $\ddot X = A X$.
  - [`WintnerSystem.lean`](Papers/arxiv_2211_02512/WintnerSystem.lean): Adjugate product $\dot X \tilde X$, Riccati equation $\dot C + C^2 = A$, second-order area ODE $\ddot\Delta_1 = \mathrm{Tr}(A)\Delta_1 + 2\Delta_2$, matrix angular momentum $L$ and Frobenius pairing $I = \langle \dot X \tilde X, L \rangle$, deviatoric basis $\tilde A_k$ and reduced ODE, general angular-momentum decomposition, and syzygy/collinearity witnesses.
  - [`PotentialBound.lean`](Papers/arxiv_2211_02512/PotentialBound.lean): Mass constant $\Sigma$, exact Lagrange-multiplier extremizer evaluation, sharp Hölder potential–trace inequality $U^3 \le -\mathrm{Tr}(A)\Sigma^2$, `Lem \ref{lemmm1}`, and equality/strictness/sharpness witnesses.
  - [`PeriodicRigidity.lean`](Papers/arxiv_2211_02512/PeriodicRigidity.lean): Body-wise oriented areas $S_k$, $I = \sum_k S_k / m_k$, `thetaRigiditySum`, `IsThetaRigidWith` / `IsThetaRigid`, pairwise distance criteria, and `Thm \ref{Theorem2}`.
  - [`PeriodicOrbits.lean`](Papers/arxiv_2211_02512/PeriodicOrbits.lean): Explicit Euler collinear and Lagrange equilateral periodic orbit constructions, conserved invariants, $\theta$-rigidity/non-rigidity proofs, and the joint-hypothesis non-vacuity witness for `Thm \ref{Theorem2}`.
  - [`ZeroAngularMomentum.lean`](Papers/arxiv_2211_02512/ZeroAngularMomentum.lean): Traceless zero-AM matrix $R$, discriminant inequality $\dot\Delta_1^2 - 4\Delta_1\Delta_2 \ge 0$, critical time $T_1(m,\alpha)$, Sturm–Liouville reduction for $\delta = \sqrt{\sigma\Delta_1}$, `Thm \ref{T2}`, and active / trajectory / sharpness witnesses.
  - [`AntisymmetricSyzygy.lean`](Papers/arxiv_2211_02512/AntisymmetricSyzygy.lean): `IsAntisymmetricPair` / `IsAntisymmetricConfig` / `IsAntisymmetricAt`, `Prop \ref{R}`, Wintner coordinate invariance, Hill ODE for $\Delta_1$, critical time $T(\alpha)$, `Thm \ref{T}`, and active / negative-energy / sharpness witnesses.

---

## Source-to-Lean Correspondence

All paper-local declarations below live in `namespace Papers.arxiv_2211_02512`.

| Source Reference | Topic | Primary Lean Declarations | Module |
| :--- | :--- | :--- | :--- |
| Sec 1, `\eqref{PLC}` | Complex 3-body ODEs | `isNewtonianSolutionOn_fin_three_complex_iff` | `Basic.lean` |
| Sec 1, `\eqref{sums}` | Zero linear momentum & barycenter | `Dynamics.linearMomentum_pos_eq_zero_of_isNewtonianSolutionOn`, `Dynamics.barycenter_eq_zero_of_isNewtonianSolutionOn` | `PaperLib.Dynamics.NBodyConservation.Basic` |
| Sec 1, `Def \ref{D}` | Syzygies & generalised syzygies | `IsSyzygy`, `IsCollinearOrigin`, `IsGeneralisedSyzygy`, `posAreaDet_eq_zero_iff_isSyzygy`, `isGeneralisedSyzygy_iff_posAreaDet_eq_zero` | `Basic.lean` |
| Sec 2, `\eqref{bnb}`–`\eqref{EQ}` | Wintner–Conley matrix equation $\ddot X = AX$ | `wintnerCoord`, `wintnerMat`, `wintnerForceMat`, `hasDerivAt_deriv_wintnerMat` | `Basic.lean` |
| Sec 2, `\eqref{l}`–`\eqref{eqdf}` | Second derivative $\ddot \Delta_1 = \mathrm{Tr}(A)\Delta_1 + 2\Delta_2$ | `posAreaDet`, `hasDerivWithinAt_deriv_posAreaDet`, `hasDerivAt_deriv_posAreaDet` | `Basic.lean`, `WintnerSystem.lean` |
| Sec 2, `\eqref{FO}`, `Lem \ref{lemmm1}` | $\Sigma$ constant, minimizer $r^*$, and $\mathrm{Tr}(A) \le -\alpha^3/\Sigma^2$ | `sigmaMass`, `sigmaMass_minimizer_eval`, `newtonianPotential_cube_le_neg_trace_mul_sigmaMass_sq`, `trace_wintnerForceMat_le_of_isNewtonianSolutionOn` | `PotentialBound.lean` |
| Sec 2, `\eqref{RIC}`–`\eqref{Trace2}` | Matrix Riccati & $\dot X \tilde X$ equations | `wintnerRiccatiMat`, `wintnerAdjMul`, `hasDerivAt_wintnerRiccatiMat_add_trace`, `hasDerivAt_wintnerAdjMul` | `WintnerSystem.lean` |
| Sec 2, `\eqref{fff1}`–`\eqref{meqs}` | Constant basis matrices $A_k$ and $-\sum A_k = MI_2$ | `wintnerForceBasis`, `wintnerForceMat_eq_sum`, `neg_sum_wintnerForceBasis`, `linearIndependent_wintnerForceBasis`, `hasDerivAt_wintnerAdjMul_eq_basis` | `Basic.lean`, `WintnerSystem.lean` |
| Sec 2, unlabelled $L, I$ | Matrix angular momentum $I = \langle \dot X \tilde X, L \rangle = \sum S_k/m_k$ | `angularMomentumMatrixL`, `inner_angularMomentumMatrixL_wintnerForceBasis`, `inner_wintnerAdjMul_angularMomentumMatrixL`, `hasDerivAt_inner_wintnerAdjMul_angularMomentumMatrixL`, `sum_wintnerBodyArea_div_mass_eq_angularMomentumComplex` | `WintnerSystem.lean`, `PeriodicRigidity.lean` |
| Sec 2, `\eqref{MMM3}`–`\eqref{finalreduced}` | Deviatoric equation with $\tilde A_k$ | `wintnerForceDevBasis`, `hasDerivAt_wintnerAdjMul_sub_half_deriv` | `WintnerSystem.lean` |
| Sec 2, `\eqref{trdet}`–`\eqref{form}` | Trace/det of $\dot X\tilde X$ & general AM decomposition | `trace_wintnerAdjMul`, `det_wintnerAdjMul`, `diagSignMat`, `wintnerAdjMul_sub_half_trace_eq_angularMomentumComplex` | `WintnerSystem.lean` |
| Sec 2, `\eqref{longer}`–`\eqref{deltain}` | Traceless $R$, $\det R \le 0$, discriminant $\dot\Delta_1^2 - 4\Delta_1\Delta_2 \ge 0$ | `wintnerTracelessR`, `neg_det_wintnerTracelessR`, `det_wintnerTracelessR_nonpos`, `deriv_posAreaDet_sq_sub_nonneg` | `ZeroAngularMomentum.lean` |
| Sec 2, `\eqref{eqq}`, `\eqref{rt1}`, `Thm \ref{T2}` | Syzygy in $[0, T_1]$ under zero angular momentum | `criticalTimeZeroAM`, `isSturmLiouvilleSolOn_sqrt_posAreaDet`, `exists_mem_Icc_isSyzygy_of_zero_angularMomentum` | `ZeroAngularMomentum.lean` |
| Sec 3, `Def \ref{DEF22}`, `\eqref{theta}`, `\eqref{ineq23}` | $\theta$-rigidity and pairwise comparison criterion | `thetaRigiditySum`, `IsThetaRigidWith`, `IsThetaRigid`, `isThetaRigidWith_unitTwo_of_dist_lt` | `PeriodicRigidity.lean` |
| Sec 3, lines 488–490 | Euler collinear & Lagrange equilateral periodic orbits | `eulerCollinearOrbit`, `isThetaRigidWith_eulerCollinearOrbit`, `periodicRigidity_euler_witness`, `lagrangeEquilateralOrbit`, `not_isThetaRigid_lagrangeEquilateralOrbit` | `PeriodicOrbits.lean` |
| Sec 3, `\eqref{systemof3}`, `\eqref{INT}`, `Thm \ref{Theorem2}` | Syzygy for $\theta$-rigid periodic solutions | `wintnerBodyArea`, `hasDerivAt_wintnerBodyArea`, `hasDerivAt_sum_theta_div_mass_mul_wintnerBodyArea`, `exists_mem_Ico_isSyzygy_of_periodic_of_isThetaRigid`, `exists_isSyzygy_of_periodic_of_isThetaRigid` | `PeriodicRigidity.lean` |
| Sec 4, `Def \ref{D1}`, `\eqref{cond}` | Antisymmetric configurations | `IsAntisymmetricPair`, `IsAntisymmetricConfig`, `IsAntisymmetricAt`, `IsAntisymmetricAt.not_isGeneralisedSyzygy` | `AntisymmetricSyzygy.lean` |
| Sec 4, `Prop \ref{R}`, `\eqref{formulas}`–`\eqref{r}` | Pair independence of antisymmetry | `posAreaDet_mul_lt_zero_iff_isAntisymmetricConfig`, `isAntisymmetricPair_iff_of_ne`, `isAntisymmetricConfig_iff_forall_ne` | `AntisymmetricSyzygy.lean` |
| Sec 4, unlabelled Prop (lines 637–669) | Wintner–Conley invariance | `isAntisymmetricPair_wintnerCoord_iff`, `isGeneralisedSyzygy_and_isAntisymmetricAt_wintnerCoord_iff` | `AntisymmetricSyzygy.lean` |
| Sec 4, `\eqref{FO1}`, `\eqref{yu}`–`\eqref{equation}`, `Thm \ref{T}` | Hill ODE and generalised syzygy in $(0, T(\alpha)]$ | `criticalTimeAntisymmetric`, `hasDerivWithinAt_deriv_posAreaDet_eq_hill`, `isSturmLiouvilleSolOn_posAreaDet`, `exists_mem_Ioc_isGeneralisedSyzygy_of_isAntisymmetricAt`, `exists_mem_Icc_isGeneralisedSyzygy_of_isAntisymmetricAt` | `AntisymmetricSyzygy.lean` |

---

## Formalization Notes

See [Formalization Notes](#formalization-notes) (none).

All compiled definitions, lemmas, propositions, and theorems in
`arxiv29sep.tex` (`arXiv:2211.02512v7`) formalize
faithfully inside `namespace Papers.arxiv_2211_02512` without any repair hypotheses.

Notes on explicit framing and natural generalizations (non-errata):
1. Standing Section 1 hypotheses (`\eqref{sums}`, zero total linear momentum and
   barycenter at the origin, together with nonzero/positive body masses) are
   stated explicitly where needed (`Prop \ref{R}`, `Thm \ref{T2}`, `Thm \ref{T}`).
   In Section 3 (`Thm \ref{Theorem2}`), Lean removes `\eqref{sums}` altogether by
   translating to the barycenter and generalizes mass positivity to
   `∀ k, m k ≠ 0` and `Dynamics.totalMass m ≠ 0`.
2. In `Lem \ref{lemmm1}`, `Thm \ref{T2}`, and `Thm \ref{T}`, the equality energy
   assumption `H = -α` (`α > 0`) generalizes directly to `H ≤ -α`.
3. In `Thm \ref{T}`, line 685 writes `$t \in [0, T]$` for `$t_0 \in [0, T]$`
   (clarified as `$0 < t \le T$` on line 699); Lean states both
   `∃ t₀ ∈ Set.Ioc 0 (criticalTimeAntisymmetric m α), IsGeneralisedSyzygy z t₀`
   and the `Set.Icc` version.
