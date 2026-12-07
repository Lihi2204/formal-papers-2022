# The $\mu$-Neutral Fractional Multi-Delayed Differential Equations (`arXiv:2206.10002v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mustafa Aydin and Nazim I. Mahmudov, *"The $\mu$-neutral fractional multi-delayed differential equations"* (`arXiv:2206.10002v1`, submitted 20 June 2022, `math.DS`).

## Overview & Scope

This formalization covers all mathematical definitions, analytical constructions, solution representations, well-posedness and Ulam–Hyers stability theorems, and the Section 3 worked example of `arXiv:2206.10002v1`, together with sharp repaired statements and compiling counterexamples for the compiled-source mathematical discrepancies recorded in [Formalization Notes](#formalization-notes). All theorems are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers from `Mathlib` (`ContinuousLinearMap`, `Matrix`, `MeasureTheory`, `Metric.ContractingWith`) and `PaperLib` (`PaperLib.Analysis.FractionalCalculus.PsiVolterra`, `PaperLib.Analysis.SpecialFunctions.MittagLeffler`).

## Paper-to-Module Mapping

| Paper Section / Result | Source Reference | Lean Module & Key Declarations |
| --- | --- | --- |
| **Section 1**: $\mu$-Riemann–Liouville integral, $\mu$-Caputo derivative, linear & semilinear neutral multi-delayed systems, superposition | Eqs. (4)–(6) (and Section 1 $\mu$-RL integral/derivative definitions), Remark 1 | [`SystemDefs.lean`](Papers/arxiv_2206_10002/SystemDefs.lean): `delayRadius`, `neutralDiff`, `neutralLinearRhs`, `neutralSemilinearRhs`, `IsLinearNeutralSol`, `IsSemilinearNeutralSol`, `isLinearNeutralSol_iff_volterra`, `isSemilinearNeutralSol_iff_volterra`, `isLinearNeutralSol_add_of_zero` |
| **Section 2.1**: Matrix recurrence $Q_{j+1}(s_1,\dots,s_d)$ and $\mu$-neutral multi-delayed Mittag-Leffler matrix function $\mathcal{X}_\mu^{\alpha,\beta}(t,s)$ | Eq. (7), Definition 2 (Eq. (8)), Remark 3 | [`KernelMatrix.lean`](Papers/arxiv_2206_10002/KernelMatrix.lean): `neutralResolve`, `delayedMatrixCoeff`, `delayedMatrixCoeff_succ_eq_recurrence`, `delayedMittagLeffler`, `summable_delayedMittagLefflerTerm`, `norm_delayedMittagLeffler_le`, `delayedMittagLeffler_affine_shift`, `delayedMittagLeffler_zero_delays`, `delayedMittagLeffler_non_neutral` |
| **Section 2.2**: Fundamental kernel identity, iterated Beta/Fubini lemma, and variation-of-constants representation | Theorem 4, Corollary 5, Lemma 6, Theorems 7–8, Corollary 9 | [`LinearRepresentation.lean`](Papers/arxiv_2206_10002/LinearRepresentation.lean): `IsAffineScale`, `lemmaEssential_volterra`, & `lemmaEssential_psiRiemannLiouvilleDeriv_of_not_mem_lattice` (repaired Theorem 4); [`VariationOfConstants.lean`](Papers/arxiv_2206_10002/VariationOfConstants.lean): `inhomNeutralSol`, `psiRiemannLiouvilleIntegral_inhomNeutralSol_series`, `temelRemark2_fubini_beta` (Lemma 6); [`FullRepresentation.lean`](Papers/arxiv_2206_10002/FullRepresentation.lean): `constHistoryKernelSol`, `historyForcing`, `homHistoryKernelSol`, `variationOfConstantsSol`, `homHistoryKernelSol_eq_constHistory_add_inhom`; [`RepresentationTheorems.lean`](Papers/arxiv_2206_10002/RepresentationTheorems.lean): `inhomNeutralSol_volterra`, `continuousOn_inhomNeutralSol`, `isLinearNeutralSol_inhom_of_isAffineScale` (repaired Theorem 7); [`HomogeneousRepresentations.lean`](Papers/arxiv_2206_10002/HomogeneousRepresentations.lean): `continuousOn_constHistoryKernelSol`, `isLinearNeutralSol_const_history` (repaired Corollary 5 for arbitrary $T \ge 0$ and noncommutative $A_m, B$), `isLinearNeutralSol_hom_history_of_const`, `isLinearNeutralSol_hom_history_of_le_delay`, `isLinearNeutralSol_hom_history_of_lt_delay`, & `isLinearNeutralSol_hom_history_of_zero_neutral` (repaired Theorem 8), `isLinearNeutralSol_variationOfConstants_of_const`, `isLinearNeutralSol_variationOfConstants_of_le_delay`, `isLinearNeutralSol_variationOfConstants_of_lt_delay`, `isLinearNeutralSol_variationOfConstants_of_zero_neutral`, `isSemilinearNeutralSol_iff_variationOfConstants_of_const`, `isSemilinearNeutralSol_iff_variationOfConstants_of_le_delay`, & `isSemilinearNeutralSol_iff_variationOfConstants_of_zero_neutral` (repaired Corollary 9); [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean); [`BoundaryCounterexamples.lean`](Papers/arxiv_2206_10002/BoundaryCounterexamples.lean) |
| **Section 2.3**: Integral norm estimate, global existence, and uniqueness | Remark 10, Lemma 11, Theorem 12 | [`LinearRepresentation.lean`](Papers/arxiv_2206_10002/LinearRepresentation.lean): `norm_psiIntegral_delayedMittagLeffler_le` (repaired Lemma 11); [`SemilinearWellPosedness.lean`](Papers/arxiv_2206_10002/SemilinearWellPosedness.lean): `exists_semilinearNeutralSol`, `eqOn_semilinearNeutralSol`, `exists_unique_semilinearNeutralSol`, `exists_unique_linearNeutralSol` |
| **Section 2.4**: Ulam–Hyers residual inequality and stability | Definition 13, Eq. (12), Remark 14, Theorem 15, Remark 16 | [`SystemDefs.lean`](Papers/arxiv_2206_10002/SystemDefs.lean): `IsUlamHyersResidual`, `IsUlamHyersStable`, `isUlamHyersResidual_of_contDiffOn`, `isUlamHyersResidual_exists_perturbation`, & `isUlamHyersResidual_iff_exists_perturbation`; [`SemilinearWellPosedness.lean`](Papers/arxiv_2206_10002/SemilinearWellPosedness.lean): `isUlamHyersStable_semilinear`, `isUlamHyersStable_weak_semilinear`, `isUlamHyersStable_linear` |
| **Section 3**: Worked $2 \times 2$ noncommutative example | Eq. (15) | [`IllustratedExample.lean`](Papers/arxiv_2206_10002/IllustratedExample.lean): `exA₁`, `exA₂`, `exB`, `exF₁`, `exF₁Fixed`, `exPhi`, `exG`, `ex_noncomm`, `norm_matrixOp_exA₁`, `norm_matrixOp_exA₂`, `norm_matrixOp_exB`, `norm_matrixOp_exF₁`, `norm_matrixOp_exF₁Fixed`, `exists_unique_ex_sqrt_shift`, `isUlamHyersStable_ex_sqrt_shift`, `exists_unique_ex_id`, `isUlamHyersStable_ex_id`, `ex_majorant_bound_gt_paper` |
| **Compiled-Source Notes** | See [Formalization Notes](#formalization-notes) | [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean): `paperLiteralCoeff_boundary_contradiction`, `thm_lemmaessential_counterexample_at_lattice`, `cor1_counterexample_*`, `thm_essential_counterexample_nonlinear_scale`, `thm_essential2_counterexample_*`, `soncor_counterexample_*`, `lemma_eql_counterexample_*`, `remarkkk_counterexample_*`; [`BoundaryCounterexamples.lean`](Papers/arxiv_2206_10002/BoundaryCounterexamples.lean): `homHistoryKernelSol_counterexample_nonconst_phi_gt_delay`, `variationOfConstantsSol_counterexample_nonconst_phi_gt_delay` |

## Source & Attribution

- **Title**: *The $\mu$-neutral fractional multi-delayed differential equations*
- **Author(s)**: Mustafa Aydin, Nazim I. Mahmudov
- **Copyright**: Copyright © 2022 Mustafa Aydin, Nazim I. Mahmudov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10002 (`arXiv:2206.10002v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2206.10002v1`) during formalization, together with references to compiling Lean 4 counterexamples on genuine carriers (`ErrataCounterexamples.lean`, `BoundaryCounterexamples.lean`, `IllustratedExample.lean`) and sharp repaired statements (`KernelMatrix.lean`, `LinearRepresentation.lean`, `VariationOfConstants.lean`, `FullRepresentation.lean`, `RepresentationTheorems.lean`, `HomogeneousRepresentations.lean`, `SemilinearWellPosedness.lean`, `SystemDefs.lean`).

---

### 1. Boundary Condition in the Matrix Recurrence (Eq. (7), `arXiv:2206.10002v1`, `main.tex` lines 214–220)

- **Source statement**: Eq. (7) in `arXiv:2206.10002v1` defines $Q_{j+1}(s_1,\dots,s_d)$ for $j \ge 0$ by
  $$Q_{j+1}(s_1,\dots,s_d) = B Q_j(s_1,\dots,s_d) + \sum_{i=1}^d F_i Q_j(s_1,\dots,s_i - r_i,\dots,s_d) + \sum_{i=1}^d A_i Q_{j+1}(s_1,\dots,s_i - r_i,\dots,s_d)$$
  with $Q_0(s_1,\dots,s_d) = \Theta$ and $Q_1(0,\dots,0) = I$, $Q_1(s_1,\dots,s_d) = \Theta$ whenever $s_i \ne 0$.
- **Discrepancy**: Setting $j = 0$ and $(s_1,\dots,s_d) = (r_1, 0, \dots, 0)$ with $A_1 \ne \Theta$ yields $Q_1(r_1, 0, \dots, 0) = A_1 Q_1(0,\dots,0) = A_1 \ne \Theta$ from the recurrence (`j = 0`), contradicting the prescribed boundary condition $Q_1(s_1,\dots,s_d) = \Theta$ for $s_1 \ne 0$. In the neutral setting ($A_i \ne \Theta$), $Q_1$ must propagate along the neutral recurrence $(I - \sum_i A_i \tau_i) Q_1 = \delta_0 I$ rather than vanishing off $(0,\dots,0)$.
- **Formalization**:
  - Counterexample: `paperLiteralCoeff_boundary_contradiction` in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean).
  - Repaired definition & recurrence: `delayedMatrixCoeff` and `delayedMatrixCoeff_succ_eq_recurrence` in [`KernelMatrix.lean`](Papers/arxiv_2206_10002/KernelMatrix.lean) (verified on the boundary case in `delayedMatrixCoeff_boundary_satisfies`).

---

### 2. Differentiability at Delay Lattice Points (Theorem 4, `arXiv:2206.10002v1`, `main.tex` lines 262–302)

- **Source statement**: Theorem 4 in `arXiv:2206.10002v1` asserts the pointwise identity
  $${}_{0^+}^{C}\beth_\mu^\alpha \left[\mathcal{X}_\mu^{\alpha,1}(t,0) - \sum_{j=1}^d A_j \mathcal{X}_\mu^{\alpha,1}(t,r_j)\right] = B \mathcal{X}_\mu^{\alpha,1}(t,0) + \sum_{j=1}^d F_j \mathcal{X}_\mu^{\alpha,1}(t,r_j)$$
  without restricting $t$ away from the delay lattice $\{\sum_{m=1}^d \iota_m r_m : \iota \in \mathbb{N}^d\}$.
- **Discrepancy**: For $\alpha \in (0, 1)$, the function $t \mapsto [\mu(t) - \mu(c)]_+^\alpha$ is not differentiable at $t = c$ (its left derivative is $0$ while its right derivative is $+\infty$), so the classical pointwise $\mu$-Caputo derivative does not exist at lattice times $t = \sum_m \iota_m r_m$. In addition, line 280 contains a typographical symbol $\mathcal{P}_{\alpha,1}^\mu$ for $\mathcal{X}_\mu^{\alpha,1}$ and line 298 sums over $k=1,\dots,d$ with summand index $j$.
- **Formalization**:
  - Counterexample: `thm_lemmaessential_counterexample_at_lattice` in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean) (for $d = 1$, $r_1 = 1$, $\mu(t) = t$, $\alpha = 1/2$, $A_1 = 0$, $B = 0$, $F_1 = 1$ at $t = 1$).
  - Repaired theorems: `lemmaEssential_volterra` in [`LinearRepresentation.lean`](Papers/arxiv_2206_10002/LinearRepresentation.lean) proves the exact $\mu$-Riemann–Liouville Volterra integral identity on all $t \in [0, T]$, and `lemmaEssential_psiRiemannLiouvilleDeriv_of_not_mem_lattice` proves the pointwise regularized $\psi$-Caputo derivative identity at every non-lattice point $t \in (0, T)$ where $\sum_{m=1}^d \iota_m r_m \neq t$ for all $\iota \in \mathrm{delayBox}(r, T)$.

---

### 3. Non-Affine Scale $\mu$, Nonzero $F$ or $\daleth$, and Nonconstant Initial History (Corollary 5, `arXiv:2206.10002v1`, `main.tex` lines 305–318)

- **Source statement**: Corollary 5 in `arXiv:2206.10002v1` claims that for every initial function $\varphi$ on $[-r, 0]$,
  $$w(t) = \left[\mathcal{X}_\mu^{\alpha,1}(t,0) - \sum_{j=1}^d \mathcal{X}_\mu^{\alpha,1}(t,r_j) A_j\right]\varphi(0)$$
  solves Eq. (4) with $w(t) = \varphi(t)$ on $[-r, 0]$.
- **Positive scope (noncommutative & arbitrary $T \ge 0$)**: With the paper's right-multiplied neutral term $\mathcal{X}_\mu^{\alpha,1}(t, r_j) A_j$, whenever $\varphi(t) \equiv \varphi(0)$ is constant, $F_j = \Theta$, $\daleth = 0$, and $\mu$ is strictly increasing and affine, $w(t)$ is continuous across all delay lattice points (since $Q_1(\iota) = \sum_{j : \iota_j > 0} Q_1(\iota - e_j) A_j$ holds without commutativity) and solves Eq. (4) on $[0, T]$ for **all** $T \ge 0$ and **arbitrary noncommutative** operators $A_m, B$.
- **Discrepancy**:
  1. *Non-affine $\mu$*: Even for constant $\varphi(t) \equiv \varphi(0)$ and $F = 0, \daleth = 0$, the shifted kernel $\mathcal{X}_\mu^{\alpha,1}(t, r_1)$ uses $\mu(t) - \mu(r_1 + s)$, which fails to satisfy the $\mu$-Caputo equation on $(r_1, T]$ for general nonlinear admissible scales such as $\mu(t) = t^2 + t$ when $A_1 \ne \Theta$.
  2. *Nonzero delayed term $F$*: When $F \ne \Theta$, the formula omits the history integral $\sum_j \int_{-r_j}^0 \mathcal{X}_\mu^{\alpha,\alpha}(t, s + r_j) F_j \varphi(s)\,d\mu(s)$.
  3. *Nonzero forcing $\daleth$*: When $\daleth \ne 0$, the formula omits the inhomogeneous Volterra term $\int_0^t \mathcal{X}_\mu^{\alpha,\alpha}(t, s)\,\daleth(s)\,d\mu(s)$.
  4. *Nonconstant $\varphi$*: When $\varphi$ is nonconstant on $[-r, 0]$ and $A \ne \Theta$, the formula depends only on $\varphi(0)$ and omits $A_j ({}_{(-r_j)^+}^C \beth_\mu^\alpha \varphi)(t - r_j)$ on $(0, r_j)$.
- **Formalization**:
  - Counterexamples: `cor1_counterexample_nonlinear_scale` ($d = 1$, $r_1 = 1$, $n = 2$, $A_1 = E_{0,1}$, $B = E_{1,1}$, $F_1 = 0$, $\mu(t) = t^2 + t$, $\alpha = 1/2$, $T = 3/2$, $\varphi \equiv e_1$), `cor1_counterexample_nonzero_F` ($A_1 = B = 0$, $F_1 = 1$, $\mu(t) = t$, $T = 2$, $\varphi \equiv 1$), `cor1_counterexample_nonzero_g` ($A_1 = B = F_1 = 0$, $\varphi \equiv 0$, $\daleth \equiv 1$, $\mu(t) = t$, $T = 1$), and `cor1_counterexample_nonconst_phi` ($A_1 = 1$, $B = F_1 = 0$, $\varphi(t) = t$, $\mu(t) = t$, $T = 1$) in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean).
  - Repaired theorem: `isLinearNeutralSol_const_history` in [`HomogeneousRepresentations.lean`](Papers/arxiv_2206_10002/HomogeneousRepresentations.lean) proves the exact homogeneous solution (`F = 0`, $\daleth = 0$, constant $\varphi$, affine $\mu$) on $[0, T]$ for **all** $T \ge 0$ and **arbitrary noncommutative** operators $A_m, B$.

---

### 4. Non-Affine Scale Shift Invariance in the Inhomogeneous Formula (Theorem 7, `arXiv:2206.10002v1`, `main.tex` lines 345–401)

- **Source statement**: Theorem 7 in `arXiv:2206.10002v1` asserts that $w(t) = \int_0^t \mathcal{X}_\mu^{\alpha,\alpha}(t, s)\,\daleth(s)\,d\mu(s)$ solves Eq. (4) with zero initial data $w(t) = 0$ on $[-r, 0]$ for any admissible scale $\mu$.
- **Discrepancy**: On line 373, the proof invokes shift invariance $\mathcal{X}_\mu^{\alpha,\alpha}(t, x + r_j) = \mathcal{X}_\mu^{\alpha,\alpha}(t - r_j, x)$ (and lines 393 and 397 also contain typographical substitutions $t + r_j$ and $x + j_k$ for $x + r_j$). For a nonlinear admissible scale such as $\mu(t) = e^t$, $\mu(t) - \mu(x + r_j) \ne \mu(t - r_j) - \mu(x)$, so $w(t - r_j)$ does not match the shifted kernel integral.
- **Formalization**:
  - Counterexample: `thm_essential_counterexample_nonlinear_scale` in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean) (for $\mu(t) = e^t$, $d = 1$, $n = 2$, $r_1 = 1$, $A_1 = E_{0,1}$, $B = F_1 = 0$, $\alpha = 1/2$, $T = 3/2$, $\daleth(t) \equiv e_1$).
  - Repaired theorems: `temelRemark2_fubini_beta` (Lemma 6) in [`VariationOfConstants.lean`](Papers/arxiv_2206_10002/VariationOfConstants.lean), `IsAffineScale.delayedMittagLeffler_shift` in [`LinearRepresentation.lean`](Papers/arxiv_2206_10002/LinearRepresentation.lean), and `isLinearNeutralSol_inhom_of_isAffineScale` (Theorem 7) in [`RepresentationTheorems.lean`](Papers/arxiv_2206_10002/RepresentationTheorems.lean).

---

### 5. Omitted $\varphi(0)$ Term, Lower-Limit Anchor, and Truncated Neutral History Tail (Theorem 8 & Corollary 9, `arXiv:2206.10002v1`, `main.tex` lines 410–463)

- **Source statement**: Theorem 8 in `arXiv:2206.10002v1` states that
  $$w(t) = \sum_{j=1}^d \int_{-r_j}^0 \mathcal{X}_\mu^{\alpha,\alpha}(t, r_j + s)\left[F_j \varphi(s) + A_j ({}_{0^+}^C \beth_\mu^\alpha \varphi)(s)\right] d\mu(s)$$
  solves Eq. (4) with $w(t) = \varphi(t)$ on $[-r, 0]$ and $\daleth = 0$. Corollary 9 adds the Corollary 5 term to form the full representation.
- **Discrepancy**:
  1. In Theorem 8, evaluating at $t = 0$ gives $w(0) = 0$ (since $r_j + s \in (0, r_j)$ on the open integration interval $(-r_j, 0)$, so $0 = t < r_j + s$ and hence $\mathcal{X}_\mu^{\alpha,\alpha}(0, r_j + s) = \Theta$ everywhere on $(-r_j, 0)$), which fails $w(0) = \varphi(0)$ whenever $\varphi(0) \ne 0$.
  2. In both Theorem 8 and Corollary 9, the integrand applies ${}_{0^+}^C \beth_\mu^\alpha \varphi(s)$ anchored at $0^+$ for $s \in [-r_m, 0]$ (requiring $\mu$ to be defined on $[-r_m, 0]$ and reversing the integration limits relative to $0^+$), and the general multi-delay representation theorems require $\mu$ to be affine (`IsAffineScale`, whereas a single-delay system with commensurate delay such as $r_1 = 1$ can also admit non-affine scales with $1$-periodic increments $\mu(t + 1) - \mu(t) = 1$, e.g., $\mu(t) = t + \frac{1}{10}\sin(2\pi t)$). With the left-endpoint anchor ${}_{(-r_m)^+}^C \beth_\mu^\alpha \varphi$ and the $\varphi(0)$ term on an affine scale $\mu$, both `homHistoryKernelSol` and `variationOfConstantsSol` hold for **all** $T \ge 0$ and **arbitrary noncommutative** $A_m, B, F_m$ whenever $\varphi$ is **constant**, for arbitrary $T \ge 0$ and arbitrary $C^1$ $\varphi$ when $A = 0$, and on $[0, T]$ with $T \le r_m$ for arbitrary $C^1$ $\varphi$ and noncommutative $A_m, B, F_m$; however, when $A \ne \Theta$, $\varphi$ is nonconstant, and $t > r_m$, even the repaired `-r_m`-anchored kernel formula fails in the 1D scalar commutative case: while on $[0, r_m]$ the truncated fractional integral reproduces $\varphi(t - r_m) - \varphi(-r_m)$, for $t > r_m$ ($t - r_m > 0$ lies outside the history domain $[-r, 0]$) the neutral-difference cancellation requires it to equal the constant $\varphi(0) - \varphi(-r_m)$, which $\int_0^{r_m} (\mu(t) - \mu(s))^{\alpha-1} ({}_{(-r_m)^+}^C \beth_\mu^\alpha \varphi)(s - r_m)\,d\mu(s)/\Gamma(\alpha)$ fails to maintain (for instance, at $t = 2$ with $r_1 = 1$, $A_1 = 1$, $\alpha = 1/2$, $\mu(t) = t$, $\varphi(t) = t$, it yields $w(2) - w(1) \le 2/\pi < 1 = \varphi(0) - \varphi(-1)$).
  3. Line 432 uses $C_m$ in place of $F_m$, and lines 445–446 contain typographical variants $\mathcal{P}_{\alpha,\alpha}$ and $\mathcal{X}\alpha,\alpha^\mu$.
- **Formalization**:
  - Counterexamples: `thm_essential2_counterexample_missing_phi0`, `thm_essential2_counterexample_caputo_anchor`, `soncor_counterexample_caputo_anchor`, and `soncor_counterexample_nonlinear_scale_const_phi` in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean), plus `homHistoryKernelSol_counterexample_nonconst_phi_gt_delay` and `variationOfConstantsSol_counterexample_nonconst_phi_gt_delay` ($d = 1$, $r_1 = 1$, $A_1 = 1$, $B = F_1 = 0$, $\mu(t) = t$, $\alpha = 1/2$, $T = 2$, $\varphi(t) = t$) in [`BoundaryCounterexamples.lean`](Papers/arxiv_2206_10002/BoundaryCounterexamples.lean).
  - Repaired theorems: `isLinearNeutralSol_hom_history_of_const`, `isLinearNeutralSol_hom_history_of_le_delay`, `isLinearNeutralSol_hom_history_of_lt_delay`, & `isLinearNeutralSol_hom_history_of_zero_neutral` (`homHistoryKernelSol`, Theorem 8) and `isLinearNeutralSol_variationOfConstants_of_const`, `isLinearNeutralSol_variationOfConstants_of_le_delay`, `isLinearNeutralSol_variationOfConstants_of_lt_delay`, `isLinearNeutralSol_variationOfConstants_of_zero_neutral`, `isSemilinearNeutralSol_iff_variationOfConstants_of_const`, `isSemilinearNeutralSol_iff_variationOfConstants_of_le_delay`, & `isSemilinearNeutralSol_iff_variationOfConstants_of_zero_neutral` (`variationOfConstantsSol`, Corollary 9) in [`HomogeneousRepresentations.lean`](Papers/arxiv_2206_10002/HomogeneousRepresentations.lean).

---

### 6. Kernel Norm Inequality (Lemma 11, `arXiv:2206.10002v1`, `main.tex` lines 494–504)

- **Source statement**: Lemma 11 in `arXiv:2206.10002v1` states that for any $\alpha, \beta > 0$ and $t \ge 0$,
  $$\int_0^t \left\|\mathcal{X}_\mu^{\alpha,\beta}(t,s)\right\| d\mu(s) \le (\mu(t) - \mu(0)) \left\|\mathcal{X}_\mu^{\alpha,\beta}(t,0)\right\|.$$
- **Discrepancy**:
  1. *Singular exponent $\beta < 1$*: In the well-posedness and stability theorems (Theorem 12 and Theorem 15), Lemma 11 is applied with $\beta = \alpha \in (0, 1)$. Because $\mu$ is strictly increasing, $\mu(t) - \mu(s)$ decreases toward $0^+$ as $s \to t^-$; since $\alpha - 1 < 0$, the leading $k = 0$ term $[\mu(t) - \mu(s)]^{\alpha - 1} / \Gamma(\alpha)$ is **increasing** in $s$ on $[0, t)$ and diverges to $+\infty$ as $s \to t^-$, so $\|\mathcal{X}_\mu^{\alpha,\alpha}(t,s)\|$ is not bounded above by $\|\mathcal{X}_\mu^{\alpha,\alpha}(t,0)\|$.
  2. *Non-monotonicity of operator norm*: Even for $\beta = 1$ (e.g., $d = 1$, $r_1 = 1/2$, $\mu(t) = t$, $\alpha = 1/2$, $A_1 = -1$, $B = F_1 = 0$ at $t = 4/5$), alternating signs in the neutral recurrence ($Q_1(0) + Q_1(1) = 1 + (-1) = 0$) yield $\mathcal{X}_{\mathrm{id}}^{1/2,1}(4/5, 0) = 0$, whereas $\mathcal{X}_{\mathrm{id}}^{1/2,1}(4/5, s) = 1$ for $s \in (3/10, 4/5]$.
- **Formalization**:
  - Counterexamples: `lemma_eql_counterexample_singular` and `lemma_eql_counterexample_negative_A` in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean).
  - Repaired bound: `norm_psiIntegral_delayedMittagLeffler_le` in [`LinearRepresentation.lean`](Papers/arxiv_2206_10002/LinearRepresentation.lean) establishes the valid $\beta$-power bound $\exists\, C \ge 0,\ \forall t \in [0, T],\ \int_0^t \|\mathcal{X}_\mu^{\alpha,\beta}(t,s)\|\,\mu'(s)\,ds \le C (\mu(t) - \mu(0))^\beta$ for all $\alpha, \beta > 0$ on every $C^1$ fractional scale $\mu$.

---

### 7. Unweighted Supremum-Norm Contraction (Theorem 12 & Theorem 15, `arXiv:2206.10002v1`, `main.tex` lines 507–585)

- **Source statement**: Theorem 12 and Theorem 15 in `arXiv:2206.10002v1` assume $L_\daleth (\mu(T) - \mu(0)) \|\mathcal{X}_\mu^{\alpha,\alpha}(T,0)\| < 1$ (using Lemma 11 at $\beta = \alpha$) to prove that the Volterra operator $\mathcal{G}$ is a contraction in the unweighted supremum norm $\| \cdot \|_C$ on $[-r, T]$. (Theorem 12 also writes $[-d, T]$ on line 508 for $[-r, T]$.)
- **Discrepancy**: Because Lemma 11 fails at $\beta = \alpha \in (0, 1)$, the unweighted supremum-norm contraction estimate on line 520 is invalid under the stated smallness condition alone; moreover, in a neutral system ($A_i \ne \Theta$), the Volterra operator couples $w(t)$ to $w(t - r_i)$ instantaneously, so unweighted supremum contraction without smallness of $\sum_i \|A_i\|$ can fail even for $L_\daleth = 0$.
- **Formalization**:
  - Repaired theorems: [`SemilinearWellPosedness.lean`](Papers/arxiv_2206_10002/SemilinearWellPosedness.lean) proves unconditional global existence, uniqueness (`exists_unique_semilinearNeutralSol`, `exists_unique_linearNeutralSol`), and Ulam–Hyers stability (`isUlamHyersStable_semilinear`, `isUlamHyersStable_linear`) for **all** Lipschitz constants $L \ge 0$ and **all** matrix norms on any compact interval $[0, T]$ by conjugating the equivalent $\psi$-Riemann–Liouville Volterra operator on the closed history-matching subspace of $C([-r, T], E)$ with the two-parameter Bielecki exponential weight $\omega(t) = \exp(M \max(0, t) + \lambda (\mu(\max(0, t)) - \mu(0)))$—where $M \ge 0$ damps the neutral delay terms across $r_m > 0$ and $\lambda \ge 0$ damps the $\mu$-fractional integral kernel—yielding a global $1/2$-contraction (`Metric.ContractingWith (1 / 2)`).

---

### 8. Ulam–Hyers Stability Predicates (Definition 13, `arXiv:2206.10002v1`, `main.tex` lines 530–539)

- **Source statement**: Definition 13 in `arXiv:2206.10002v1` fixes $\varepsilon > 0$, quantifies over $w \in C([0, T], \mathbb{R}^n)$ satisfying the residual inequality Eq. (12), and asserts the existence of a solution $w_0 \in C([0, T], \mathbb{R}^n)$ and $\eta > 0$ such that $\|w(t) - w_0(t)\| \le \eta \varepsilon$ for $t \in [0, T]$ (without stating $w(t) = \varphi(t)$ on $[-r, 0]$ inside Definition 13, though it is assumed in the proof of Theorem 15 on line 559).
- **Adjustments in formalization**: Compared with `main.tex` lines 530–539, [`SystemDefs.lean`](Papers/arxiv_2206_10002/SystemDefs.lean) introduces three explicit specifications in `IsUlamHyersResidual` and `IsUlamHyersStable`:
  1. *Uniform stability constant*: `IsUlamHyersStable` uses the stronger uniform quantifier order $\exists\, \eta > 0,\ \forall \varepsilon > 0,\ \forall w$, matching what the contraction proof establishes; `isUlamHyersStable_weak` derives the literal per-$(\varepsilon, w)$ quantifier order $\forall \varepsilon > 0,\ \forall w,\ \dots \to \exists w_0, \exists \eta > 0, \dots$ from `IsUlamHyersStable`.
  2. *History domain and matching*: `IsUlamHyersResidual` requires continuity of $w$ on $[-r, T]$ (since Eq. (12) evaluates $w(t - r_i)$ for $t \in [0, T]$), and `IsUlamHyersStable` explicitly assumes `EqOn w φ (Icc (-delayRadius r) 0)` matching the Theorem 15 proof (`main.tex` line 559).
  3. *Continuous extension of the regularized derivative*: `IsUlamHyersResidual` pairs pointwise differentiability and the residual bound on $(0, T)$ with the existence of a continuous extension `∃ D, ContinuousOn D (Icc 0 T) ∧ EqOn D (psiRiemannLiouvilleDeriv ...) (Ioo 0 T)` so that a continuous perturbation $z \in C([0, T], E)$ exists for the integral representation in Theorem 15 and Remark 14.

---

### 9. Strict Inequality and $C^1$ Regularity in Ulam–Hyers Perturbation (Remark 14, `arXiv:2206.10002v1`, `main.tex` lines 541–543)

- **Source statement**: Remark 14 in `arXiv:2206.10002v1` states that $w \in C^1([0, T], \mathbb{R}^n)$ satisfies the non-strict inequality Eq. (12) ($\| \cdots \| \le \varepsilon$) if and only if there exists $z \in C^1([0, T], \mathbb{R}^n)$ with **strict** inequality $\|z(t)\| < \varepsilon$ solving the perturbed equation.
- **Discrepancy**:
  1. When the residual $z(t)$ attains $\|z(t_0)\| = \varepsilon$ at some $t_0 \in [0, T]$ (for example, $z(t) \equiv \varepsilon$), the non-strict inequality Eq. (12) holds while no perturbation satisfies $\|z(t)\| < \varepsilon$ everywhere on $[0, T]$.
  2. Even for a $C^1$ function $w$ and $C^1$ scale $\mu$, the $\mu$-Caputo derivative ${}_{0^+}^C \beth_\mu^\alpha$ maps $C^1$ into continuous functions rather than $C^1$ (for instance, ${}_{0^+}^C \beth_t^{1/2}(t) = \frac{2}{\sqrt{\pi}}\sqrt{t} \notin C^1([0, 1])$).
- **Formalization**:
  - Counterexamples: `remarkkk_counterexample_strict_ineq` and `remarkkk_counterexample_not_contDiff` in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_10002/ErrataCounterexamples.lean).
  - Repaired characterization: `isUlamHyersResidual_of_contDiffOn`, `isUlamHyersResidual_exists_perturbation`, and the exact biconditional `isUlamHyersResidual_iff_exists_perturbation` in [`SystemDefs.lean`](Papers/arxiv_2206_10002/SystemDefs.lean) use the non-strict bound $\|z(t)\| \le \varepsilon$ and continuity of $z$ on $[0, T]$.

---

### 10. Regularity of $\mu(t) = \sqrt{t}$ at $0$ and Numerical Constants (Section 3, Eq. (15), `arXiv:2206.10002v1`, `main.tex` lines 591–622)

- **Source statement**: Section 3 (Eq. (15)) in `arXiv:2206.10002v1` chooses $\mu(t) = \sqrt{t}$ on $[0, 0.6]$, defines $F_1 = \begin{pmatrix} 0.43 & 470 \\ 0.03 & 0.125 \end{pmatrix}$ with $\|F_1\|_\infty = 1$, and reports $L_\daleth (\mu(0.6) - \mu(0)) \mathcal{X}_{\mu,0.8,0.8}^{\|A_1+A_2\|_\infty,\|B\|_\infty,\|F_1\|_\infty}(0.6, 0) \cong 0.0509175 < 1$.
- **Discrepancy**:
  1. $\mu(t) = \sqrt{t}$ has $\mu'(t) = \frac{1}{2\sqrt{t}} \to +\infty$ as $t \to 0^+$, violating the paper's standing hypothesis (lines 169–180) that $\mu \in C^1([0, T])$ with $\mu'(t) \ne 0$ for every $t \in [0, T]$. Shifting the time origin to $\mu(t) = \sqrt{t + t_0}$ ($t_0 > 0$) restores $C^1$ regularity on $[0, 0.6]$.
  2. The $(1, 2)$ entry of $F_1$ is printed as `470` (giving $\|F_1\|_\infty = 470.43 \ne 1$); restoring the decimal point to `0.470` (`exF₁Fixed`) gives $\|F_1^{\mathrm{fixed}}\|_\infty = 0.43 + 0.470 = 0.90 \le 1$ (whereas achieving $\|F_1\|_\infty = 1$ exactly would require `0.570`).
  3. Even with $\|A_1 + A_2\|_\infty = 2$, $\|B\|_\infty = 0.33$, $\|F_1\|_\infty = 0.9$, $L_\daleth = 0.25$, and $\mu(0.6) - \mu(0) = \sqrt{0.6}$, the $k = 0$, $(i_1, i_2) = (0, 0)$ term alone already gives $0.25 \cdot \sqrt{0.6} \cdot (\sqrt{0.6})^{-0.2} / \Gamma(0.8) = 0.25 \cdot 0.6^{0.4} / \Gamma(0.8) \approx 0.17505 > 0.0509175$.
- **Formalization**:
  - Formalized in [`IllustratedExample.lean`](Papers/arxiv_2206_10002/IllustratedExample.lean): `not_isFractionalScale_sqrt`, `norm_matrixOp_exF₁` ($47043 / 100$), `norm_matrixOp_exF₁Fixed` ($9 / 10$), `ex_majorant_bound_gt_paper`, and full existence, uniqueness, and Ulam–Hyers stability for both the concrete shifted scale $\mu(t) = \sqrt{t + 1}$ (`exists_unique_ex_sqrt_shift`, `isUlamHyersStable_ex_sqrt_shift`, `exists_unique_exFixed_sqrt_shift`, `isUlamHyersStable_exFixed_sqrt_shift`) and $\mu(t) = t$ (`exists_unique_ex_id`, `isUlamHyersStable_ex_id`).
