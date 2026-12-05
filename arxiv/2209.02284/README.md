# Formalization of `arXiv:2209.02284v1`

This directory contains a Lean 4 formalization of Xiao Tan and Dimos V. Dimarogonas, *Compatibility
checking of multiple control barrier functions for input constrained systems* (`arXiv:2209.02284v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor discrepancies and implicit regularity conventions were identified in the
compiled LaTeX source (`main.tex`, lines 165–679) of Xiao Tan and Dimos V. Dimarogonas,
*Compatibility checking of multiple control barrier functions for input constrained systems*
(`arXiv:2209.02284v1`). Each of the four discrepancies is accompanied by a compiling Lean 4
counterexample on genuine control-affine carriers in `Papers/arxiv_2209_02284/Errata.lean` and
the corresponding amended statement.

---

### 1. Lattice Index Set in Eq. (9) vs. Proposition 2 (`main.tex`, lines 331–333 and 360–366)

- **Source location**: Section III.A, Eq. (9) (lines 331–333) and Proposition 2 (lines 360–366).
- **Note**: Eq. (9) defines the regular lattice around $\mathbf{x}$ with spacing $r > 0$ as
  $$P_{\mathrm{lattice}}(\mathbf{x}, r) = \Bigl\{\mathbf{y} \in \mathbb{R}^n : \mathbf{y} = \mathbf{x} + \sum_{i \in \{1,\dots,n\}} a_i r \mathbf{e}_i,\ \forall a_i \in \mathbb{N}\Bigr\},$$
  restricting the integer multipliers $a_i$ to $\mathbb{N}$ rather than $\mathbb{Z}$. In Algorithm 1
  (Line 2, line 351), the lattice is anchored at the midpoint of the bounding hyperrectangle, so
  restricting $a_i \in \mathbb{N}$ covers only the nonnegative orthant relative to the center
  (whereas Figure 1, `image/gridSampling2D.pdf`, depicts lattice points across all quadrants).
  Consequently, Proposition 2 ($\mathcal{S} \subseteq \bigcup_{\mathbf{p} \in P} B(\mathbf{p}, r)$)
  does not hold when $P_{\mathrm{lattice}}$ is indexed by $\mathbb{N}$.
- **Counterexample (`Papers/arxiv_2209_02284/Errata.lean`)**:
  For the 1D compact safe set $\mathcal{S} = [-1, 1] \subset \mathbb{R}^1$ defined by the smooth
  CBF $h(x) = 1 - x_0^2$ (`err1Barrier`, `err1Set`) and spacing $r = 1$, the midpoint is $0$,
  the literal $\mathbb{N}$-indexed candidate set `candLatticeNat err1Set 1` contains only $\{0, 1\}$,
  and `err1Point = ![-1] ∈ err1Set` is uncovered (`err1Point_notMem_candLatticeNat_iUnion`,
  `not_err1Set_subset_candLatticeNat_iUnion`).
- **Formalized statement**: Indexing $P_{\mathrm{lattice}}(\mathbf{x}, r)$ by $a \in \mathbb{Z}^n$
  (`latticePoints`, `candLattice`, `gridPoints` in `Papers/arxiv_2209_02284/GridSampling.lean`)
  restores Proposition 2 for every compact set $\mathcal{S} \subset \mathbb{R}^n$ and $r > 0$
  (`subset_iUnion_nCube_gridPoints`, `err1Set_subset_gridPoints_iUnion`).

---

### 2. Quantifier Order in Definitions 1 and 2 (`main.tex`, lines 240–243 and 261–264)

- **Source location**: Section II, Definition 1 (Eq. (3), lines 240–243) and Definition 2 (Eq. (5),
  lines 261–264).
- **Note**: Eq. (3) writes the compatibility condition as
  $$\forall \mathbf{x} \in \mathcal{D},\ \forall i \in \mathcal{I},\ \exists \mathbf{u} \in \mathbb{U},\ L_{\mathfrak{f}} h_i(\mathbf{x}) + L_{\mathfrak{g}} h_i(\mathbf{x})\mathbf{u} + \alpha_i(h_i(\mathbf{x})) \ge 0$$
  (and similarly with $\ge \eta$ in Eq. (5)), placing $\forall i \in \mathcal{I}$ outside
  $\exists \mathbf{u} \in \mathbb{U}$. Allowing $\mathbf{u}$ to depend on the barrier index $i$
  does not imply that the simultaneous admissible control set $\mathcal{K}(\mathbf{x})$ in Eq. (4)
  (line 250) is nonempty, nor does it guarantee forward invariance of $\mathcal{C}$ in
  Proposition 1 (line 253).
- **Counterexample (`Papers/arxiv_2209_02284/Errata.lean`)**:
  For the 2D control-affine system $\dot{x} = (-1, -1)^\top + (1, -1)^\top u$ with compact
  convex input set $\mathbb{U} = [-2, 2]$ and four affine CBFs
  $h_1(x) = x_1$, $h_2(x) = x_2$, $h_3(x) = 1 - x_1$, $h_4(x) = 1 - x_2$ defining the compact
  unit square $\mathcal{C} = [0, 1]^2$ (`err2Drift`, `err2InputMat`, `err2Barrier`, `err2InputSet`),
  each individual CBF inequality is satisfied on $\mathcal{D} = (-1/2, 3/2)^2$ with margin
  $\eta = 1/2$ using $u = 2$ for $i \in \{1, 4\}$ and $u = -2$ for $i \in \{2, 3\}$
  (`err2_areLiterallyRobustlyCompatibleCBFs`, `err2_areLiterallyCompatibleCBFs`). However, at
  $\mathbf{x} = (0, 0) \in \mathcal{C}$, $h_1$ requires $u \ge 1$ while $h_2$ requires $u \le -1$,
  so $\mathcal{K}(0) = \emptyset$ (`err2_cbfAdmissibleSet_zero_eq_empty`) and simultaneous
  (robust) compatibility fails (`err2_not_areCompatibleCBFs`, `err2_not_areRobustlyCompatibleCBFs`).
- **Formalized statement**: Placing $\exists \mathbf{u} \in \mathbb{U}$ before
  $\forall i \in \mathcal{I}$, i.e., $\mathcal{K}(\mathbf{x}) \neq \emptyset$ for all
  $\mathbf{x} \in \mathcal{D}$ (`AreCompatibleCBFs`, `AreRobustlyCompatibleCBFs` in
  `Papers/arxiv_2209_02284/Prelims.lean`), matches Eq. (4), Eqs. (7)–(8), and Proposition 1
  (`proposition1_forward_invariance`).

---

### 3. Non-Compact Set Difference $B(\mathbf{x}, r) \setminus B(\mathbf{x}, \rho)$ in Algorithm 2 (`main.tex`, line 460)

- **Source location**: Section III.B, Algorithm 2 (Line 12, line 460) and Theorem 1 (lines 474–501).
- **Note**: Line 12 of Algorithm 2 calls $\texttt{GS}(B(\mathbf{x}, r) \setminus B(\mathbf{x}, \rho), r')$,
  even though Algorithm 1 (`GridSampling`) requires a compact input set (line 349) and
  $B(\mathbf{x}, r) \setminus B(\mathbf{x}, \rho)$ is not closed whenever $\rho \ge 0$. Moreover,
  when $\rho = 0$ (which occurs at boundary points with $c(\mathbf{x}) = 0$),
  $B(\mathbf{x}, r) \setminus B(\mathbf{x}, 0) = B(\mathbf{x}, r) \setminus \{\mathbf{x}\}$ has the
  same bounding box as $B(\mathbf{x}, r)$, so its sampled child cubes can extend beyond
  $\mathrm{Bound}(\mathcal{C})$ where the Lipschitz constants $L_{A,\infty}, L_{b,\infty}$ of
  Eq. (12) are not assumed to hold.
- **Counterexample (`Papers/arxiv_2209_02284/Errata.lean`)**:
  For the 1D system $\dot{x} = u$ with $\mathbb{U} = \{0\}$, $h(x) = -x_0^2$, $\alpha(v) = v$,
  $r_0 = 1$, and $\lambda = 1/2$ (`err3Drift`, `err3InputMat`, `err3Barrier`, `err3Alpha`,
  `err3InputSet`), $\mathcal{C} = \{0\}$ is compact and nonempty, and the round-0 center is $x = 0$
  with $c(0) = 0$ and $\rho(0) = 0$. The literal Line 12 update (`literalActiveCenters`)
  samples $B(0, 1) \setminus B(0, 0)$ at spacing $r' = 1/2$, producing the child center
  `err3Outlier = ![1 / 2]` (`err3Outlier_mem_literalActiveCenters_one`), which lies outside
  `checkingKernel err3SafeSet 1 (1 / 2) ⊆ [-1/4, 1/4]` (`err3Outlier_notMem_checkingKernel`).
- **Formalized statement**: Restricting each refinement step to the compact closure
  $\overline{(B(\mathbf{x}, r) \cap \mathcal{K}_0) \setminus B(\mathbf{x}, \rho)}$ inside the
  bounded checking kernel $\mathcal{K}_0 \subseteq \mathrm{Bound}(\mathcal{C})$ (`checkingKernel`,
  `activeCenters` in `Papers/arxiv_2209_02284/Verification.lean`) preserves compactness at every
  call to `gridSampling`, keeps all centers inside $\mathrm{Bound}(\mathcal{C})$, and preserves all
  three parts of Theorem 1 (`theorem1_part1_sound_true`, `theorem1_part1_sound_false`,
  `theorem1_part2_termination`, `theorem1_part3_lower_bound`).

---

### 4. Zero-Denominator Singularity in Eq. (13) and Gradient Bound in Example 2 (`main.tex`, lines 409 and 642)

- **Source location**: Section III.B, Proposition 3, Eq. (13) (line 409); and Section V, Example 2
  (line 642).
- **Note**:
  1. In Eq. (13), $\rho(\mathbf{x}) = \frac{2c(\mathbf{x})}{L_{A,\infty}\|\mathbf{u}^\star(\mathbf{x})\|_\infty + L_{b,\infty}}$
     has a zero denominator when $L_{A,\infty}\|\mathbf{u}^\star(\mathbf{x})\|_\infty + L_{b,\infty} = 0$
     (e.g., when $A(\mathbf{x})$ and $b(\mathbf{x})$ are constant, so $L_{A,\infty} = L_{b,\infty} = 0$).
     Under totalized real division ($a / 0 = 0$), Eq. (13) evaluates to $0$ even when $c(\mathbf{x}) > 0$,
     whereas geometrically the CBF condition holds globally when $L_{A,\infty} = L_{b,\infty} = 0$.
  2. In Example 2, the text states that choosing $L_{b,\infty} \ge \max_{i=1,2} \max_{\mathbf{v} \in \mathrm{Bound}(\mathcal{C})} \|\nabla b_i(\mathbf{v})\|_\infty$
     on $\mathrm{Bound}(\mathcal{C}) = [-2.2, 2.2] \times [-2.8, 2.8]$ yields $L_{b,\infty} = 13$.
     However, for $b_1(x_1, x_2) = 1.5 x_1^2 + 1.4 x_1 x_2 + 0.5 x_2^2 - 0.1 x_1^3 - 0.3 x_1^2 x_2 - 1$,
     at the corner $\mathbf{v} = (-2.2, -2.8) \in \mathrm{Bound}(\mathcal{C})$,
     $\partial_{x_1} b_1(-2.2, -2.8) = -15.668$, so $\|\nabla b_1(-2.2, -2.8)\|_\infty = 15.668 > 13$.
     (A valid upper bound across $[-2.2, 2.2] \times [-2.8, 2.8]$ is $L_{b,\infty} = 20$, which is used
     in `Papers/arxiv_2209_02284/CaseStudies.lean`.)
- **Counterexamples (`Papers/arxiv_2209_02284/Errata.lean`)**:
  - Part (a): `expandRadiusReal_zero_lipschitz` and `err4_constant_system_zero_lipschitz` construct
    a constant control-affine system with $L_{A,\infty} = L_{b,\infty} = 0$ and $c(0) = 1 > 0$,
    showing that the literal real quotient evaluates to $0$ while `expandRadius` in `WithTop ℝ`
    evaluates to $\top$ (`expandRadius_zero_lipschitz`).
  - Part (b): `ex2B1_eq_cbfVector`, `ex2B1_partial_x0_at_sample`, `ex2B1_grad_norm_gt_13`, and
    `not_ex2B1_grad_bound_13` verify that at `ex2SamplePoint = (-2.2, -2.8) ∈ ex2BoundBox`,
    $\partial_{x_1} b_1(\mathbf{v}) = -3917/250 = -15.668$ and $\|\nabla b_1(\mathbf{v})\| > 13$.
- **Amended statements**: Encoding $\rho(\mathbf{x})$ in `WithTop ℝ` (`expandRadius` in
  `Papers/arxiv_2209_02284/Verification.lean`, returning $\top$ when the denominator is $0$ and
  $c(\mathbf{x}) > 0$) makes Proposition 3 (`proposition3_probe_and_expand`) and Theorem 1
  unconditionally valid even when $L_{A,\infty} = L_{b,\infty} = 0$; and taking $L_{b,\infty} = 20$
  on $[-2.2, 2.2] \times [-2.8, 2.8]$ (`exCbfVector_lipschitzOn_paperBox`,
  `exHasCbfLipschitzBoundsOn` in `Papers/arxiv_2209_02284/CaseStudies.lean`) restores a sound
  Lipschitz certificate for Example 2.

---

### 5. Implicit Regularity Assumptions Made Explicit

- **Compactness and nonemptiness of $\mathbb{U}$ for Eq. (11)**: The optimization problem
  $c(\mathbf{x}) = \max_{\mathbf{u} \in \mathbb{U}, t} t$ in Eq. (11) and the existence of an
  attaining optimal input $\mathbf{u}^\star(\mathbf{x}) \in \mathbb{U}$ implicitly assume that
  $\mathbb{U}$ is nonempty and compact. In `Papers/arxiv_2209_02284/Verification.lean` and
  `Papers/arxiv_2209_02284/AdaptiveRefinement.lean`, these hypotheses are stated explicitly as
  `U.Nonempty` and `IsCompact U` whenever `compatMargin` maximum attainment or `optimalInput` is
  used (including Proposition 3 and Theorem 1).
- **Strict positivity in Section IV.D adaptive step size**: For the adaptive refinement rule
  $r' \leftarrow \min(\rho(\mathbf{x}), \lambda r)$ in Section IV.D, when $c(\mathbf{x}) = 0$ one
  has $\rho(\mathbf{x}) = 0$ and hence $r' = 0$. Under strict positivity $c(\mathbf{x}) > 0$ (in
  particular, under robust compatibility $\eta > 0$), $r' > 0$ holds at every refinement step
  (`adaptiveStepRadius_pos` in `Papers/arxiv_2209_02284/AdaptiveRefinement.lean`).

## Source & Attribution

- **Title**: *Compatibility checking of multiple control barrier functions for input constrained systems*
- **Author(s)**: Xiao Tan, Dimos V. Dimarogonas
- **Copyright**: Copyright © 2022 Xiao Tan, Dimos V. Dimarogonas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02284 (`arXiv:2209.02284v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, propositions, algorithms, main theorems, discussion extensions, and numerical
case studies from the compiled manuscript (`main.tex`, lines 165–679)
are formalized in `namespace Papers.arxiv_2209_02284` under standard Lean axioms:

- **Control-affine CBF compatibility & forward invariance (Section II)**: class $\mathcal{K}$ and
  extended class $\mathcal{K}$ functions, control-affine dynamics $\dot{\mathbf{x}} = \mathfrak{f}(\mathbf{x}) + \mathfrak{g}(\mathbf{x})\mathbf{u}$,
  safe sets $\mathcal{C}$, admissible input sets $\mathcal{K}(\mathbf{x})$, compatible and robustly
  compatible CBFs, forward invariance (`proposition1_forward_invariance`), and disturbance
  robustness (`mem_safeSet_perturbed_of_robust_cbf`).
- **Grid sampling using $n$-cubes (Section III.A)**: closed $\ell_\infty$-cubes $B(\mathbf{x}, r)$,
  regular integer lattices $P_{\mathrm{lattice}}(\mathbf{x}, r)$, bounding boxes
  $\mathrm{Bound}(\mathcal{S})$, `gridSampling` (Algorithm 1), finiteness (`finite_gridSampling`),
  and compact (interior) over-approximation (`subset_iUnion_nCube_gridPoints`,
  `subset_interior_iUnion_nCube_gridPoints`).
- **Compatibility verification algorithm & guarantees (Section III.B)**: pointwise compatibility
  margin $c(\mathbf{x})$ (`compatMargin`), guaranteed compatible cube side length $\rho(\mathbf{x})$
  (`expandRadius`), probe-and-expand certificate (`proposition3_probe_and_expand`), adaptive grid
  refinement `activeCenters` (Algorithm 2), and all three parts of Theorem 1: soundness upon
  `True`/`False` termination (`theorem1_part1_sound_true`, `theorem1_part1_sound_false`),
  finite-step termination under robust compatibility (`theorem1_part2_termination`), and
  lower-bound stopping with robustness upper bound $\eta'$ (`theorem1_part3_lower_bound`).
- **Discussions & extensions (Sections IV.A–IV.D)**: boundary-shell forward invariance
  (`isForwardInvariantOn_safeSet_of_boundary_shell`) and inner-set comparison-function dominance
  (`exists_linear_extendedClassK_dominating_on_innerSafeSet`), time-varying state-time augmentation
  (`timeVarying_cbf_invariance`), $\ell_2$-sphere probe-and-expand (`probe_and_expand_ell2`),
  local Lipschitz bounds (`localExpandRadius_ge_global`, `proposition3_local_probe_and_expand`), and
  adaptive step-size refinement $r' \leftarrow \min(\rho, \lambda r)$
  (`adaptive_theorem1_part1_sound_true`, `adaptive_theorem1_part1_sound_false`,
  `adaptive_theorem1_part2_termination`, `adaptive_theorem1_part3_lower_bound`).
- **Case studies & formalization notes (Example 1, Section V Examples 2–4)**: full formal verification of
  the 2D annular ellipsoidal benchmark system, Example 1 bounding box and grid cover, Example 2
  Lipschitz constants and 3-iteration compatibility verification, Example 3 incompatibility witness
  at $(-1.5, -1.25)$, Example 4 stopping round $M = 2$ with $\underline{r} = 0.016$, and compiling
  Lean 4 counterexamples for four minor discrepancies documented in
  `## Formalization Notes`.

## Module Structure

| File | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2209_02284.lean` | Umbrella | Re-exports all seven formalization modules |
| `Papers/arxiv_2209_02284/Prelims.lean` | Section II | `IsClassKOn`, `IsExtendedClassKOn`, `IsExtendedClassK`, `controlAffineRHS`, `lieDerivF`, `lieDerivG`, `safeSet`, `cbfAdmissibleSet`, `AreCompatibleCBFs`, `AreRobustlyCompatibleCBFs`, `proposition1_forward_invariance`, `mem_safeSet_perturbed_of_robust_cbf` |
| `Papers/arxiv_2209_02284/GridSampling.lean` | Section III.A | `nCube`, `latticePoints`, `coordMin`, `coordMax`, `boundingCenter`, `boundBox`, `candLattice`, `gridPoints`, `gridSampling`, `finite_gridSampling`, `subset_iUnion_nCube_gridPoints`, `subset_interior_iUnion_nCube_gridPoints` |
| `Papers/arxiv_2209_02284/Verification.lean` | Section III.B | `matrixLinftyNorm`, `matrixL1Norm`, `cbfPointwiseMargin`, `compatMargin`, `optimalInput`, `HasCbfLipschitzBoundsOn`, `expandRadius`, `proposition3_probe_and_expand`, `checkingKernel`, `activeCenters`, `theorem1_part1_sound_true`, `theorem1_part1_sound_false`, `theorem1_part2_termination`, `theorem1_part3_lower_bound` |
| `Papers/arxiv_2209_02284/Discussions.lean` | Sections IV.A–IV.C | `innerSafeSet`, `boundaryShell`, `isForwardInvariantOn_safeSet_of_boundary_shell`, `exists_linear_extendedClassK_dominating_on_innerSafeSet`, `augState`, `augDrift`, `augInputMat`, `augBarrier`, `timeVarying_cbf_invariance`, `nSphere`, `probe_and_expand_ell2` |
| `Papers/arxiv_2209_02284/AdaptiveRefinement.lean` | Section IV.D | `localExpandRadius_ge_global`, `proposition3_local_probe_and_expand`, `adaptiveStepRadius`, `adaptiveActiveCells`, `adaptive_theorem1_part1_sound_true`, `adaptive_theorem1_part1_sound_false`, `adaptive_theorem1_part2_termination`, `adaptive_theorem1_part3_lower_bound` |
| `Papers/arxiv_2209_02284/CaseStudies.lean` | Example 1 & Section V | `exQ`, `exDrift`, `exInputMat`, `exBarrier`, `exSafeSet`, `exInputSet2`, `exInputSet3`, `boundBox_exSafeSet_subset_paperBox`, `exHasCbfLipschitzBoundsOn`, `ex2_areCompatibleCBFs`, `ex2_areRobustlyCompatibleCBFs`, `ex2_finite_step_termination`, `not_areCompatibleCBFsWithAlpha_exInputSet3`, `example4_lower_bound_round_two`, `not_forall_boundBox_compatMargin_gt_etaPrime` |
| `Papers/arxiv_2209_02284/Errata.lean` | Formalization Notes | `not_err1Set_subset_candLatticeNat_iUnion`, `err2_areLiterallyRobustlyCompatibleCBFs`, `err2_not_areCompatibleCBFs`, `err3Outlier_mem_literalActiveCenters_one`, `err3Outlier_notMem_checkingKernel`, `err4_constant_system_zero_lipschitz`, `not_ex2B1_grad_bound_13` |

## Building

```bash
lake build
```
