# $(\omega,{\rho})$-Periodic solutions of abstract integro-differential impulsive equations on Banach space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified in the compiled source `main.tex` (`arXiv:2203.05110`, dated 2022-03-09) during formalization and repaired in the Lean 4 development.

---

### 1. Exponential Factor for $\gamma < 0$ in Lemma 2.7 (lines 482–483)

- **Source location**: `main.tex`, Lemma 2.7 (lines 482–483, proof lines 511–514, `arXiv:2203.05110`).
- **Note**: For $\gamma \ne 0$, the source defines
  $$C_2 = \left\{M\max\Biggl\{\Biggl\|\prod_{k=1}^{i(0,\omega)}(E+B_k)^2\Biggr\|, 1\Biggr\}\|R_\omega^{-1}\|e^{\gamma\omega} + \max\Biggl\{\Biggl\|\prod_{k=1}^{i(0,\omega)}(E+B_k)\Biggr\|, 1\Biggr\}\right\} M\frac{e^{\gamma\omega}-1}{\gamma}.$$
  When $\gamma < 0$, one has $e^{\gamma\omega} < 1$, whereas the proof (lines 511–514) replaces $e^{\gamma t}\frac{e^{\gamma\omega}-1}{\gamma} = \frac{e^{\gamma(t+\omega)} - e^{\gamma t}}{\gamma}$ by $e^{\gamma\omega}\frac{e^{\gamma\omega}-1}{\gamma}$, using $e^{\gamma t} \le e^{\gamma\omega}$ instead of $e^{\gamma t} \le \max\{e^{\gamma\omega}, 1\}$ on $t \in (0, \omega)$. This underestimates $\int_0^\omega \|H(t, \tau)\|\,d\tau$ when $\gamma < 0$.
- **Lean counterexample**: `Papers.arxiv_2203_05110.counterexample_est2_neg_gamma` in `Papers/arxiv_2203_05110/WitnessesAndErrata.lean` exhibits $X = \mathbb{C}$, $\omega = 1$, $m = 1$, $\tau_0 = 1/2$, $B_0 = 0$, $T(t)z = e^{-10t}z$ ($M = 1$, $\gamma = -10$), $\rho = (\frac{1}{2} + e^{-10})\,\mathrm{id}$, $R_\omega^{-1} = 2\,\mathrm{id}$, and $t = 1/1000 \in (0, 1)$, proving
  $$\left(M\cdot 1^2\cdot \|R_\omega^{-1}\| e^{-10} + 1\right) M \frac{e^{-10}-1}{-10} < \int_0^1 \|H(1/1000, \tau)\|\,d\tau.$$
- **Amended formalization**: `boundC2` in `Papers/arxiv_2203_05110/Defs.lean` replaces $e^{\gamma\omega}$ by $\max\{e^{\gamma\omega}, 1\}$ (and the subproduct norm by `impulseProdBound G B`), proved in `integral_norm_greenKernel_le` (`Papers/arxiv_2203_05110/GreenEstimates.lean`).

---

### 2. Impulse Summation Range and Subproduct Bound in Lemmas 2.5 and 2.6 (lines 373, 375; line 440)

- **Source location**: `main.tex`, Lemma 2.5 (lines 373, 375) and Lemma 2.6 (line 440, `arXiv:2203.05110`).
- **Note**:
  1. The impulse sums in $C_1$ and $C'_1$ are written $\sum_{1 < i < m}$ instead of $\sum_{i=1}^m$, omitting the boundary impulses $i = 1$ and $i = m$ (and vanishing identically when $m \le 2$).
  2. The subproduct factor in $C_1$ is written $\max\{\|\prod_{k=1}^m (E+B_k)^2\|, 1\}$, whereas splitting $\prod_{k=1}^{i(0,\omega)} (E+B_k)$ into two subproducts requires $(\prod_{k=1}^m \max\{\|E+B_k\|, 1\})^2$ when some factors $E + B_k$ have norm $> 1$ and others have norm $< 1$.
- **Lean counterexample**: `Papers.arxiv_2203_05110.counterexample_est1_sum_range` in `Papers/arxiv_2203_05110/WitnessesAndErrata.lean` constructs $X = \mathbb{C}$, $\omega = 1$, $m = 1$, $\tau_0 = 1/2$, $T(t) = \mathrm{id}$, $B_0 = 0$, $d_0 = 1$, $\rho = 2\,\mathrm{id}$, and $R_\omega^{-1} = \mathrm{id}$, proving that the strict range $1 < i < m$ sums to $0$ while $\sum_{i=1}^m \|H(1/4, \tau_i)\|\,\|d_i\| = 1 > 0$.
- **Amended formalization**: `boundC1` and `boundC1'` in `Papers/arxiv_2203_05110/Defs.lean` sum over all $m$ impulses (`i : Fin G.numImpulses`) and bound subproducts via `impulseProdBound G B`, proved in `sum_norm_greenKernel_impulse_le` and `sum_norm_greenKernelComm_impulse_le` (`Papers/arxiv_2203_05110/GreenEstimates.lean`).

---

### 3. Typographical Substitutions in Lemmas 2.3, 2.6, and 2.8 (lines 265–266; lines 438, 440; lines 536, 538)

- **Source location**: `main.tex`, Lemma 2.3 (lines 265–266), Lemma 2.6 (lines 438, 440), and Lemma 2.8 (lines 536, 538, `arXiv:2203.05110`).
- **Note**:
  1. In the statement of Lemma 2.3 (lines 265–266), the trailing impulse products in $H(t, \tau)$ are printed with index counts $i(0, t)$ and $i(t, \omega)$ rather than $i(\tau, t)$ and $i(\tau, \omega)$, whereas the proof of Lemma 2.3 (lines 299–303) and Lemma 2.5–2.8 consistently use $i(\tau, t)$ and $i(\tau, \omega)$.
  2. In the commutative-resolvent estimates $C'_1$ and $C'_2$, the operator norm of the periodicity isomorphism $\rho$ is printed as $\|T\|$ rather than $\|\rho\|$.
- **Amended formalization**: `greenKernel` (`Defs.lean`) uses the impulse products over $(\tau, t)$ and $(\tau, \omega)$ matching lines 299–303; `boundC1'` and `boundC2'` (`Defs.lean`) use `‖(ρ : X →L[ℂ] X)‖`, proved in `sum_norm_greenKernelComm_impulse_le` and `integral_norm_greenKernelComm_le` (`Papers/arxiv_2203_05110/GreenEstimates.lean`).

---

### 4. Pairwise Commutativity of Impulse Operators in Lemma 2.4 (`main.tex`, lines 309–325)

- **Source location**: `main.tex`, Lemma 2.4 (lines 309–325, `arXiv:2203.05110`).
- **Note**: Lemma 2.4 states the simplified Green's kernel formula assuming only `(A1)–(A4)` and $R_\omega^{-1} T(t) = T(t) R_\omega^{-1}$. Without pairwise commutativity $B_i B_j = B_j B_i$, reordering the subproducts $\prod_{k=1}^{i(0,t)} (E+B_k)$ and $\prod_{k=1}^{i(t,\omega)} (E+B_k)$ fails.
- **Lean counterexample**: `Papers.arxiv_2203_05110.counterexample_lem24_noncomm_B` in `Papers/arxiv_2203_05110/Counterexamples.lean` constructs $X = \mathbb{C}^2$ with $\omega = 1$, $m = 2$, $\tau = (1/4, 3/4)$, $T(t) = I$, $\rho = 10 I$, and non-commuting shears $B_0(x_0, x_1) = (x_1, 0)$, $B_1(x_0, x_1) = (0, x_0)$, satisfying all stated hypotheses yet with $H(1/2, 1/8) \neq H_{\mathrm{comm}}(1/2, 1/8)$.
- **Amended formalization**: `greenKernel_eq_greenKernelComm` and `existsUnique_omegaRhoPeriodic_linear_comm` in `Papers/arxiv_2203_05110/GreenRepresentation.lean` explicitly assume pairwise commutativity `(B i).comp (B j) = (B j).comp (B i)`.

---

### 5. Bounded Invertibility in `(A4)`, Domain Range in `(A6)`, Regularity of $g$ in Lemma 2.1, Local Lipschitz Radius in Theorem 3.1, and Continuity in Theorem 3.2

- **Source locations**: `main.tex`, Assumption `(A4)` (line 133), Assumption `(A6)` (line 138), Lemma 2.1 (lines 176–189), Theorem 3.1 (line 588), and Theorem 3.2 (lines 645–647, `arXiv:2203.05110`).
- **Discrepancies, Lean counterexamples, and repairs**:
  1. **Bounded invertibility of $R_\omega$ (`(A4)`)**: Assumption `(A4)` states only that $R_\omega = \rho - T(\omega)\prod_{k=1}^m (E+B_k)$ is injective, whereas Lemmas 2.3–2.8 and Theorems 3.1–3.2 apply its bounded linear inverse $R_\omega^{-1} \in \mathcal{L}(X)$. `Papers.arxiv_2203_05110.counterexample_A4_injective_not_surjective` (`Counterexamples.lean`) exhibits the right-shift monodromy operator on $\ell^\infty(\mathbb{N}, \mathbb{C}) = C_b(\mathbb{N}, \mathbb{C})$, which is injective without any bounded right inverse. The formalization supplies a bounded two-sided inverse `Rinv : X →L[ℝ] X`.
  2. **Subproduct operator norm in Lemmas 2.5 and 2.7**: `Papers.arxiv_2203_05110.counterexample_est1_subproduct` (`Counterexamples.lean`) exhibits $B_0 = 3I$, $B_1 = -\frac{3}{4}I$ on $\mathbb{C}$ whose full product cancels to $I$ while an intermediate subproduct has norm $4$, refuting $\max\{\|\prod (E+B_k)^2\|, 1\}$ and confirming `impulseProdBound G B`.
  3. **Domain of equivariance for $g$ (`(A6)`) and regularity of $g$ in Lemma 2.1**:
     - Assumption `(A6)` states $g(t+\omega, s, \rho y) = \rho g(t, s, y)$ for $0 \le s \le t$, whereas Lemma 2.1 (line 199) and Section 3 integrate $s$ over $[0, t+\omega]$. `Papers.arxiv_2203_05110.counterexample_lem1_A6_domain` (`Counterexamples.lean`) shows that restricting `(A6)` to $0 \le s \le t$ is insufficient for Lemma 2.1; Lemma 2.1 (`LinearImpulsive.lean`) and Theorems 3.1–3.2 (`NonlinearExistence.lean`) assume `(A6)` on $0 \le s \le t + \omega$ and continuity of $g$ on $[0, \infty) \times [0, \infty) \times X$ (closed domain matching this $[0, t + \omega]$ integration range).
     - Lemma 2.1 (lines 176–189) assumes continuity and local Lipschitzness of $f$ in its last two coordinates, but omits local Lipschitzness of $g$ in $y$, which is required for ODE uniqueness in its proof (line 207). `Papers.arxiv_2203_05110.counterexample_lem1_nonlip_g` (`Counterexamples.lean`) constructs a Peano non-uniqueness counterexample on $X = \mathbb{C}$ ($\omega = 1$, $\rho = I$, $f(t, x, z) = z$, $g(t, s, y) = \sin(2\pi s)\cdot 2\sqrt{\max(\mathrm{Re}\,y, 0)}$) satisfying all stated hypotheses and $y(1) = \rho y(0)$ while failing $(1, I)$-periodicity ($y(2) = \frac{1}{4\pi^2} \ne 0 = y(1)$). `isOmegaRhoPeriodic_ode_iff_endpoint` (`LinearImpulsive.lean`) explicitly assumes continuity of $g$ on $[0, \infty) \times [0, \infty) \times X$ and local Lipschitzness of $g$ in $y$ on $0 \le s \le t$.
  4. **Composite Lipschitz constant and local ball radius in Theorem 3.1**: Line 588 writes $L = L_f(\nu) + M_1 L_g(\nu)$ instead of $L = L_f(\nu)(1 + \omega L_g(\nu))$ (line 614) and claims global uniqueness from a local Lipschitz constant on a ball of radius $\nu$. `Papers.arxiv_2203_05110.counterexample_thm1_local_radius` (`Counterexamples.lean`) exhibits $f(t, x, z) = \frac{1}{10}x + x^2$, $g = 0$ on $\mathbb{C}$ ($m = 1$, $\tau_0 = 1/2$, $B_0 = 0$, $d_0 = 0$), which satisfies `(A1)–(A7)` and `(A9)` with contraction on the ball $\nu = 1/100$ yet admits two distinct $(1, I)$-periodic mild solutions $y_1 \equiv 0$ and $y_2 \equiv 9/10$. `existsUnique_omegaRhoPeriodic_contraction` assumes `(A7)`'s local Lipschitz bound on $f$ almost everywhere on $[0, \omega]$ (`∀ᵐ t ∂volume.restrict (Icc 0 G.omega)`) and continuity of $g$ on $[0, \infty) \times [0, \infty) \times X$, and proves existence and uniqueness in the ball of radius $r = (\|f\|_0 C_2 + C_1)/(1 - L C_2)$ under the self-mapping conditions $r \le \nu$ and $\omega(L_g(\nu) r + g_0) \le \nu$ with $L = L_f(\nu)(1 + \omega L_g(\nu))$; `existsUnique_omegaRhoPeriodic_contraction_global` establishes global uniqueness when `(A7)` holds globally in the state variables (still a.e. in $t$ on $[0, \omega]$).
  5. **Continuity of forcing in Theorem 3.2**: Theorem 3.2 (lines 645–647) omits continuity of $f$ and $g$ from its statement while using uniform convergence $f_n \to f$ in Step 2 (lines 659–665). `Papers.arxiv_2203_05110.counterexample_thm2_discontinuous_f` (`Counterexamples.lean`) exhibits a discontinuous forcing $f(t, x, z) = \mathbf{1}_{x = 0}$ ($m = 1$, $\tau_0 = 1/2$, $B_0 = 0$, $d_0 = 0$) satisfying `(A1)–(A6)` and `(A8)–(A10)` with $0 < \beta C_2 < 1$ that admits no $(1, I)$-periodic mild solution. `exists_omegaRhoPeriodic_schauder` (`NonlinearExistence.lean`) explicitly assumes joint continuity of $f$ on $[0, \infty) \times X \times X$ and $g$ on $[0, \infty) \times [0, \infty) \times X$.

## Source & Attribution

- **Title**: *$(\omega,{\rho})$-Periodic solutions of abstract integro-differential impulsive equations on Banach space*
- **Author(s)**: Michal Fečkan, Marko Kostić, Daniel Velinov
- **Copyright**: Copyright © 2022 Michal Fečkan, Marko Kostić, Daniel Velinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05110 (`arXiv:2203.05110v1`); arXiv math.FA (2022-03-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all definitions, lemmas, and theorems in Sections 1–3 of `arXiv:2203.05110` (`main.tex`) with full half-line mild solution predicates on $[0, \infty)$:

- **Section 1 (Preliminaries & Problem Setup)**: Impulsive time grids $0 < \tau_1 < \dots < \tau_m < \omega$, the Banach space $\Psi = \mathcal{PC}([0, \omega] : X)$ of left-continuous piecewise continuous functions with finite right limits at the impulse times, piecewise Arzelà–Ascoli compactness in finite dimensions, $(\omega, \rho)$-periodicity on $[0, \infty)$ ($\Phi_{\omega, \rho}$), periodic extension $\tilde{y}(t) = \rho^n(y(t - n\omega))$, and full half-line mild solution predicates (`IsHomLinearImpulsiveMildSol`, `IsLinearImpulsiveMildSol`, `IsSemilinearImpulsiveMildSol`).
- **Section 2 (Nonhomogeneous Linear Impulsive Problem)**:
  - **Lemma 2.1**: Characterization of $(\omega, \rho)$-periodicity for classical solutions of $y'(t) = f(t, y(t), \int_0^t g(t, s, y(t))\,ds)$ via $y(\omega) = \rho y(0)$ and Grönwall uniqueness.
  - **Semigroup–generator commutation**: Equivalence between $\rho T(t) = T(t) \rho$ ($t \ge 0$) and $\rho A = A \rho$ (`commutesSemigroupRho_iff_generator_comm`).
  - **Lemma 2.2**: Characterization of $(\omega, \rho)$-periodicity for full half-line mild solutions of the homogeneous linear impulsive evolution problem via $y(\omega) = \rho y(0)$ and the monodromy equation $R_\omega y(0) = \sum_{i=1}^m T(\omega - \tau_i) \prod_{j > i} (E + B_j) d_i$ (endpoint, algebraic, and existential forms).
  - **Lemma 2.3**: Equivalence between $y(\omega) = \rho y(0)$ and Green's integral representation $y(t) = \int_0^\omega H(t, \tau) f(\tau)\,d\tau + \sum_{i=1}^m H(t, \tau_i) d_i$, together with existence and uniqueness of full half-line mild solutions $y \in \Phi_{\omega, \rho}$.
  - **Lemma 2.4**: Simplified Green's kernel $H(t, \tau)$ and full half-line solution representation when $R_\omega^{-1}$ commutes with $T(t)$ and the impulse operators $B_i$ pairwise commute.
  - **Lemmas 2.5–2.8**: Operator-norm and $L^1$ estimates $C_1, C'_1, C_2, C'_2$ for Green's kernel and impulse sums (with sharp amended bounds documented in `## Formalization Notes`).
- **Section 3 (Semilinear Integro-Differential Impulsive Problem)**:
  - **Theorem 3.1**: Existence, uniqueness, and a priori norm bound $\|y\| \le (\|f\|_0 C_2 + C_1)/(1 - L C_2)$ for full half-line $(\omega, \rho)$-periodic mild solutions via the Banach contraction mapping principle.
  - **Theorem 3.2**: Existence of full half-line $(\omega, \rho)$-periodic mild solutions in finite-dimensional Banach spaces via Schauder's fixed-point theorem and piecewise Arzelà–Ascoli compactness.

All declarations live inside `namespace Papers.arxiv_2203_05110` and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1.1: Grid, $\Psi = \mathcal{PC}([0,\omega] : X)$, $\Phi_{\omega,\rho}$, kernels, constants $C_1, C'_1, C_2, C'_2$, solution predicates | `Papers/arxiv_2203_05110/Defs.lean` | `ImpulsiveGrid`, `PiecewiseContOn`, `PiecewiseContOn.isCompact_closure_of_piecewise_equicontinuous`, `IsOmegaRhoPeriodic`, `PhiOmegaRho`, `periodicExtend`, `impulseProd`, `monodromyOp`, `greenKernel`, `greenKernelComm`, `boundC1`, `boundC1'`, `boundC2`, `boundC2'`, `IsIntegroDiffOdeSol`, `IsHomLinearImpulsiveMildSol`, `IsLinearImpulsiveMildSol`, `IsSemilinearImpulsiveMildSol` |
| Section 2, Lemma 2.1, generator commutation, Lemma 2.2 | `Papers/arxiv_2203_05110/LinearImpulsive.lean` | `isOmegaRhoPeriodic_ode_iff_endpoint`, `commutesSemigroupRho_iff_generator_comm`, `isOmegaRhoPeriodic_homLinear_iff_endpoint`, `isOmegaRhoPeriodic_homLinear_iff_algebraic`, `exists_omegaRhoPeriodic_homLinear_iff` |
| Section 2, Lemmas 2.3 & 2.4 (full half-line bridge) | `Papers/arxiv_2203_05110/GreenRepresentation.lean` | `isLinearImpulsiveMildSolOn_of_mildSol`, `isLinearImpulsiveMildSol_of_mildSolOn`, `mildSolution_linear_eq_green`, `existsUnique_omegaRhoPeriodic_linear`, `greenKernel_eq_greenKernelComm`, `existsUnique_omegaRhoPeriodic_linear_comm` |
| Section 2, Lemmas 2.5–2.8 | `Papers/arxiv_2203_05110/GreenEstimates.lean` | `sum_norm_greenKernel_impulse_le`, `sum_norm_greenKernelComm_impulse_le`, `norm_greenKernel_le`, `integral_norm_greenKernel_le`, `integral_norm_greenKernelComm_le` |
| Section 3, Green's operator bounds & piecewise equicontinuity | `Papers/arxiv_2203_05110/GreenOperator.lean` | `greenOpApply`, `greenOpPiecewise`, `norm_greenOpPiecewise_le`, `equicontinuous_greenOpPiecewise_toPieceCont` |
| Section 3, Theorem 3.1 & Theorem 3.2 | `Papers/arxiv_2203_05110/NonlinearExistence.lean` | `nemytskiiIntegro`, `isOmegaRhoPeriodic_nemytskiiIntegro`, `existsUnique_omegaRhoPeriodic_contraction`, `existsUnique_omegaRhoPeriodic_contraction_global`, `exists_omegaRhoPeriodic_schauder` |
| Intended-domain witnesses & kernel-estimate counterexamples | `Papers/arxiv_2203_05110/WitnessesAndErrata.lean` | `exampleSystem_intended_domain_nonvacuous`, `exampleSystem_linear_solution_exists`, `exampleSystem_contraction_solution_exists`, `exampleSystem_schauder_solution_exists`, `counterexample_est2_neg_gamma`, `counterexample_est1_sum_range` |
| Formalization-note counterexamples | `Papers/arxiv_2203_05110/Counterexamples.lean` | `counterexample_lem24_noncomm_B`, `counterexample_est1_subproduct`, `counterexample_A4_injective_not_surjective`, `counterexample_lem1_A6_domain`, `counterexample_lem1_nonlip_g`, `counterexample_thm1_local_radius`, `counterexample_thm2_discontinuous_f` |

---
