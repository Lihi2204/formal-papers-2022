# Inverse Moving Point Source Problem for the Wave Equation (`arXiv:2203.07164`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the uniqueness, algebraic reconstruction, and Lipschitz stability theory
for identifying a subsonic moving point source trajectory in the three-dimensional scalar wave
equation from six boundary observations.

## Formalization Notes

The notes below record three statement discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2203.07164v1`; DOI
`10.1088/1361-6420/ac9999`, *Inverse Problems*, 2022) under the paper's standing assumptions.
Each item is accompanied by a compiling counterexample on genuine intended-domain carriers and the
amended statement proved in the formalization. Equation numbers `(1.1)`–`(4.24)` follow the
compiled numbering of `main.tex` (where the equation counter runs continuously across sections
with section prefixes).

---

### 1. Extraneous $1/c$ prefactor in the Liénard–Wiechert formula (Eq. (1.3), line 213)

- **Source location**: Section 1, Eq. (1.3), `main.tex` (line 213).
- **Statement in source**: The unique causal solution of the three-dimensional wave equation
  Eq. (1.1) (line 190),
  $$\frac{1}{c^2}\phi_{tt} - \Delta\phi = \lambda \delta(\mathbf{x} - b(t)),$$
  is printed as
  $$\phi(\mathbf{x}, t) = \frac{\lambda}{4\pi c} \frac{Y(r)}{|\mathbf{x} - b(r)|\,h(\mathbf{x}, r)}.$$
- **Note**: For the operator $\square_c = c^{-2}\partial_t^2 - \Delta$, the causal
  Liénard–Wiechert fundamental solution carries the prefactor $\lambda / (4\pi)$, not
  $\lambda / (4\pi c)$. Including the extra $c$ in the denominator scales $\square_c \phi$ to
  $(\lambda / c)\delta(\mathbf{x} - b(t))$ whenever $c \neq 1$, and violates the Section 2 ODE
  Eq. (2.10) (line 264), whose coefficient $\frac{4\pi c\,\phi(\mathbf{x}, t)}{\lambda}$
  requires $\phi = \frac{\lambda}{4\pi |\mathbf{x} - b(r)|\,h(\mathbf{x}, r)}$ so that
  $\frac{4\pi c\,\phi}{\lambda}(t - r) = \frac{1}{h} = \partial_t r$. Consistently, the proof of
  Theorem 4.1 (Section 4, line 394) uses the corrected formula without $c$ in the denominator.
- **Compiling counterexample**:
  `Papers.arxiv_2203_07164.erratum1_sln_prefactor_disproof` in
  `Papers/arxiv_2203_07164/RetardedODE.lean`. On the smooth bounded domains
  $\Omega = B(0, 3) \supset \overline{B(0, 1)} = \overline{D}$ with $c = 2$, $c_0 = 1$,
  $\lambda = 1$, $T = 4 > T_0$, stationary $C^2$ subsonic trajectory $b \equiv 0$, and boundary
  point $x = (3, 0, 0) \in \partial\Omega$, the literal $c^{-1}$-scaled potential
  `paperTypoPotentialFun 2 1 b` satisfies neither $\square_2 U = \delta(x - b(t))$ in
  $\mathcal{D}'(\mathbb{R}^3 \times \mathbb{R})$ nor the ODE Eq. (2.10) for $r(t) = t - 3/2$
  at any $t > 3/2$.
- **Formalized statement**: `LienardWiechert.lienardWiechertFun`
  (`PaperLib/Analysis/Wave/LienardWiechert/Potential.lean`) and
  `Papers.arxiv_2203_07164.movingSourceField` (`Papers/arxiv_2203_07164/RetardedODE.lean`) use
  the exact prefactor $\lambda / (4\pi)$, under which `waveOpDist_movingSourceDist`,
  `isRetardedODESolOn_retardedTime`, and all theorems of Sections 2–4 hold.

---

### 2. Regularity of $\phi$ across the initial wavefront (lines 211 and 282)

- **Source location**: Section 1, line 211, and Section 2, proof of Proposition 2.2, line 282 of `main.tex`.
- **Statement in source**: Line 211 states
  $\phi \in C([0, T]; L^2_{\mathrm{loc}}(\mathbb{R}^3)) \cap C^1([0, T] \times (\mathbb{R}^3 \setminus D))$,
  and the proof of Proposition 2.2 (line 282) invokes
  $\phi \in C^1([0, T_{\mathrm{obs}}] \times (\mathbb{R}^3 \setminus D))$ to apply the
  Cauchy–Lipschitz theorem to Eq. (2.10).
- **Note**: Because the causal field includes the Heaviside cutoff $Y(r)$, at every
  boundary point $\mathbf{x} \in \partial\Omega$ the wavefront arrival time
  $t_{\mathbf{x}} = |\mathbf{x} - b(0)| / c$ lies strictly inside $(0, T)$ under Eq. (1.7).
  The time trace $t \mapsto \phi(\mathbf{x}, t)$ vanishes for $t < t_{\mathbf{x}}$ and jumps to
  $\frac{\lambda}{4\pi |\mathbf{x} - b(0)|\,h(\mathbf{x}, 0)} > 0$ at $t = t_{\mathbf{x}}$, so it
  is neither continuous nor $C^1$ on $[0, T]$ (or $[0, T_{\mathrm{obs}}]$).
- **Compiling counterexample**:
  `Papers.arxiv_2203_07164.erratum1_wavefront_not_contDiffOn_disproof` in
  `Papers/arxiv_2203_07164/RetardedODE.lean`. For every admissible domain pair
  $\overline{D} \subset \Omega$, horizon $T > T_0$, wave speed $c > 0$, subsonic bound $c_0 < c$,
  intensity $\lambda > 0$, trajectory $b$, and boundary point $x \in \partial\Omega$,
  `movingSourceField c lam T b x` is neither `ContinuousOn` nor `ContDiffOn ℝ 1` on `[0, T]`.
- **Formalized statement**: The formalization verifies
  $\phi \in C([0, T]; L^2_{\mathrm{loc}}(\mathbb{R}^3))$
  (`continuous_timeSlice_movingSourceField_memLp_two`), classical $C^1$ regularity off the
  initial wavefront $\{r = 0\}$ and worldline $\{x = b(r)\}$
  (`LienardWiechert.contDiffOn_lienardWiechertFun`), and post-wavefront continuity of
  $t \mapsto \phi(x, t)$ on the ODE interval $[t_x, T_x]$
  (`continuousOn_movingSourceField_postWavefront`), which suffices to prove existence and
  integrating-factor uniqueness for Proposition 2.2 (`existsUnique_isRetardedODESolOn`).

---

### 3. Observation-point dependence of the stability constant in Theorem 4.3 (Eq. (4.23), line 453)

- **Source location**: Section 4, Theorem 4.3 (Eq. (4.23)), `main.tex` (lines 445–454, specifically line 453; cf. line 495).
- **Statement in source**: Theorem 4.3 states that for trajectories $b, \tilde{b}$ observed at
  six boundary points $\{\mathbf{x}_i\}_{1 \le i \le 6} \subset \Gamma$ with invertible difference
  matrix $X$,
  $$\|b - \tilde{b}\|_{L^\infty(0, T)} \le C \sup_{i = 1, 3, 5}
    \Bigl(\|\tilde{\phi}(\mathbf{x}_i, \cdot) - \phi(\mathbf{x}_i, \cdot)\|_{L^\infty(0, T_{\mathrm{obs}})}
    + \|\tilde{\phi}(\mathbf{x}_{i+1}, \cdot) - \phi(\mathbf{x}_{i+1}, \cdot)\|_{L^\infty(0, T_{\mathrm{obs}})}\Bigr)$$
  for some $C = C(\Omega, \lambda, T, c, c_0, D) > 0$.
- **Note**: The declared parameter list $C(\Omega, \lambda, T, c, c_0, D)$ omits dependence
  on the six observation points $\{\mathbf{x}_i\}_{1 \le i \le 6}$, whereas the final inequality
  of the proof (line 495) contains the factor $\|X^{-1}\|_\infty$. By choosing an invertible
  boundary configuration on $\partial\Omega$ with two paired points arbitrarily close together
  ($|\mathbf{x}_2 - \mathbf{x}_1| = O(\varepsilon) \to 0$) and reflection-symmetric trajectories
  across the bisecting plane of $(\mathbf{x}_1, \mathbf{x}_2)$, all six boundary field
  differences shrink as $O(\varepsilon)$ while $\|b - \tilde{b}\|_{L^\infty(0, T)}$ remains
  bounded below by a positive constant independent of $\varepsilon$. Thus no constant $C > 0$
  independent of $\{\mathbf{x}_i\}_{1 \le i \le 6}$ can exist.
- **Compiling counterexample**:
  `Papers.arxiv_2203_07164.erratum2_stability_const_depends_on_obsPoints_disproof` in
  `Papers/arxiv_2203_07164/StabilitySharpness.lean`. On $\Omega = B(0, 3)$, $D = B(0, 1)$,
  $c = 2$, $c_0 = 1$, $\lambda = 1$, $T = 4$, using the globally $C^2$ subsonic trajectories
  $b(s) = (-s/16, 0, 0)$ and $\tilde{b}(s) = (s/16, 0, 0)$ and the invertible boundary family
  `rationalSphereSixPoints 3 ε` on $\partial B(0, 3)$, the theorem proves that no $C > 0$
  independent of the six observation points satisfies Eq. (4.23).
- **Formalized statement**: `Papers.arxiv_2203_07164.stability_trajectory` and
  `Papers.arxiv_2203_07164.eLpNorm_trajectory_sub_le` in `Papers/arxiv_2203_07164/Stability.lean`
  prove the sharp stability estimate with explicit constant
  $C = C(\Omega, \lambda, T, c, c_0, D, \{\mathbf{x}_i\}_{1 \le i \le 6}) > 0$
  (`trajectoryStabilityConst`), depending on the boundary points through
  $\sum_{i, k} |(X^{-1})_{ik}|$.

## Source & Attribution

- **Title**: *Inverse moving point source problem for the wave equation*
- **Author(s)**: Hanin Al Jebawy, Abdellatif El Badia, Faouzi Triki
- **Copyright**: Copyright © 2022 Hanin Al Jebawy, Abdellatif El Badia, Faouzi Triki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07164 (`arXiv:2203.07164v1`); DOI: https://doi.org/10.1088/1361-6420/ac9999; *Inverse Problems* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized from the compiled body (lines 1–552, up to `\end{document}`) of
  `main.tex` (`arXiv:2203.07164v1`, published in *Inverse Problems*
  2022, DOI `10.1088/1361-6420/ac9999`). The 37 trailing lines after `\end{document}` in `main.tex`
  are uncompiled and excluded.
- **Mathematical completeness**: Every compiled mathematical result in Sections 1–4 is formalized
  with full proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  including the forward causal distributional moving point source wave equation
  $\square_c \Phi = \lambda H(t)\delta(x - b(t))$, wavefront arrival characterization
  $|x - b(0)| = c t_x$, Section 2 retarded-time ODE existence and uniqueness (Remark 2.1 and
  Proposition 2.2), Section 3 six-point algebraic reconstruction and uniqueness (Theorem 3.1),
  Section 4 Lipschitz stability estimates for arrival times, retarded times, and trajectories
  (Theorems 4.1–4.3), compiling counterexamples and adjusted formulations for the three statement
  discrepancies documented in `## Formalization Notes`, and a joint curved-$C^2$ intended-domain
  non-vacuity witness (`joint_nonvacuity_movingSource_setup`). In the Section 4 stability theorems
  (Theorems 4.1–4.3), trajectories $b, \tilde{b}$ are taken on $[0, T_{\mathrm{obs}}]$, matching
  the Section 4 setting where boundary observations and retarded times are compared over
  $[0, T_{\mathrm{obs}}]$.

## Module Structure

### Paper modules (`namespace Papers.arxiv_2203_07164`)

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2203_07164.lean` | Public umbrella exporting all five paper modules. |
| `Papers/arxiv_2203_07164/ObservationMatrix.lean` | Six-point boundary difference matrix $X$, spherical-difference reconstruction $b(\tau) = \frac{1}{2}X^{-1}A$, existence of invertible boundary configurations, matrix perturbation bounds, and the rational sphere family `rationalSphereSixPoints`. |
| `Papers/arxiv_2203_07164/RetardedODE.lean` | Geometry and observation horizons ($T_0$, $T_{\mathrm{obs}}$, $T_x$), forward field and causal wave-PDE characterization, wavefront arrival time $t_x$, post-wavefront bounds, retarded-time ODE existence/uniqueness (Proposition 2.2), and disproofs for the Eq. (1.3) prefactor and wavefront $C^1$ regularity discrepancies. |
| `Papers/arxiv_2203_07164/Reconstruction.lean` | Section 3 five-step reconstruction algorithm and six-point trajectory uniqueness (Theorem 3.1), including the bridge from causal distributional solutions of Eq. (1.1). |
| `Papers/arxiv_2203_07164/Stability.lean` | Section 4 Lipschitz stability estimates for wavefront arrival times (Theorem 4.1), retarded times (Theorem 4.2), and trajectories (Theorem 4.3, repaired with observation-point dependence), for trajectories defined on $[0, T_{\mathrm{obs}}]$. |
| `Papers/arxiv_2203_07164/StabilitySharpness.lean` | Sharpness disproof showing that the Theorem 4.3 constant must depend on the observation points, plus the joint curved-$C^2$ intended-domain non-vacuity witness. |

### Shared library modules (`namespace LienardWiechert`)

| Module | Summary |
|:--- |:--- |
| `PaperLib/Analysis/Wave/LienardWiechert/RetardedTime.lean` | Banach contraction for subsonic retarded time in real inner product spaces, inverse arrival homeomorphism, Doppler bounds, joint $C^1$ regularity off the worldline, interval clamping, and supersonic non-uniqueness sharpness. |
| `PaperLib/Analysis/Wave/LienardWiechert/CausalUniqueness.lean` | Constant-speed wave operator $\square_c = c^{-2}\partial_t^2 - \Delta_x$ on $\mathbb{R}^3 \times \mathbb{R}$, backward Duhamel–Kirchhoff test-function solver via spherical means and Darboux's identity, global and finite-horizon causal distributional uniqueness, and past-vanishing sharpness. |
| `PaperLib/Analysis/Wave/LienardWiechert/Potential.lean` | Velocity-clamped $C^1$ extension `tangentExtendIcc`, causal moving point-source impulse $\lambda H(t)\delta(x - b(t))$, Liénard–Wiechert field and distribution, $L^1_{\mathrm{loc}}/L^2_{\mathrm{loc}}$ integrability, $C(\mathbb{R}; L^2_{\mathrm{loc}}(\mathbb{R}^3))$ time continuity, $C^1$ regularity off the wavefront/worldline, wavefront jump discontinuity, and distributional PDE $\square_c \Phi = \lambda H(t)\delta(x - b(t))$. |

## Source-to-Lean Correspondence

| Compiled source (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.1), (1.3), lines 188–229) | `waveOpDist_movingSourceDist`, `isVanishingOn_sub_movingSourceDist_of_waveOpDist`, `continuous_timeSlice_movingSourceField_memLp_two`, `dopplerFactorWithin_bounds_of_subsonic`, `derivWithin_retardedTime_movingSource` | Repaired `4π` prefactor and post-wavefront regularity (see `## Formalization Notes`); generalized to $C^1$ trajectories. |
| Section 1 (Eqs. (1.7)–(1.9), lines 233–250) | `propagationThreshold`, `wavefrontArrivalTime`, `wavefrontArrivalTime_movingSourceField`, `wavefrontArrivalTime_mem_Ioo`, `norm_sub_zero_eq_mul_wavefrontArrivalTime` | Exact arrival time characterization on $(0, S)$. |
| Remark 2.1 (Eq. (2.11), lines 270–275) | `obsHorizon`, `exitArrivalTime_le_obsHorizon`, `add_sSup_frontier_le_obsHorizon` | Extended horizon $T_{\mathrm{obs}} = T + T_0$. |
| Proposition 2.2 (Eq. (2.10), lines 262–283) | `IsRetardedODESolOn`, `exists_isRetardedODESolOn`, `eqOn_of_isRetardedODESolOn`, `existsUnique_isRetardedODESolOn` | Proved via post-wavefront continuity and integrating factor. |
| Section 3 (Steps 1–5, Eqs. (3.12)–(3.20), lines 292–364) | `exists_frontier_sixPoints_isUnit_obsMatrix`, `obsMatrix`, `reconstructPoint`, `existsUnique_retardedTime_eq_of_mem_Ioo`, `eq_reconstructPoint_of_isRetardedODESolOn` | Invertible boundary points proved for arbitrary nonempty bounded open $\Omega$. |
| Theorem 3.1 (lines 366–368) | `trajectory_eqOn_of_movingSourceField_eqOn`, `trajectory_eqOn_of_movingSourceField_obsHorizon_eqOn`, `trajectory_eqOn_of_waveOpDist_eq` | Uniqueness on $[0, T]$ from six boundary observations on $[0, T_{\mathrm{obs}}]$. |
| Theorem 4.1 (Eq. (4.21), lines 376–400) | `abs_wavefrontArrivalTime_sub_le`, `stability_wavefrontArrivalTime` | Exact constant $8\pi T_{\mathrm{obs}}\,\mathrm{diam}(\Omega) / \lambda$; trajectories on $[0, T_{\mathrm{obs}}]$. |
| Theorem 4.2 (lines 401–444) | `retardedTimeStabilityConst`, `abs_retardedTime_sub_le`, `abs_reconstructedRetardedTime_sub_le`, `eLpNorm_retardedTime_sub_le`, `stability_retardedTime` | Integrating-factor proof with explicit constant independent of $x, b, \tilde{b}$; trajectories on $[0, T_{\mathrm{obs}}]$. |
| Theorem 4.3 (Eq. (4.23), lines 445–499) | `trajectoryStabilityConst`, `norm_trajectory_sub_le`, `eLpNorm_trajectory_sub_le`, `stability_trajectory` | Repaired with explicit dependence on $\{x_i\}_{1 \le i \le 6}$ via $\sum_{i,k}\lvert(X^{-1})_{ik}\rvert$ (see `## Formalization Notes`); trajectories on $[0, T_{\mathrm{obs}}]$. |
| Formalization notes disproofs & joint non-vacuity | `erratum1_sln_prefactor_disproof`, `erratum1_wavefront_not_contDiffOn_disproof`, `erratum2_stability_const_depends_on_obsPoints_disproof`, `joint_nonvacuity_movingSource_setup` | Compiling counterexamples on intended-domain carriers and curved-$C^2$ joint inhabitation witness. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2203_07164
```
