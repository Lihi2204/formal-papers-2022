# Sampling the Lowest Eigenfunction to Recover a 1D Schrödinger Potential (`arXiv:2202.08191v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled source
`paper.tex` of Rob Rahm, *"Sampling The Lowest Eigenfunction to
Recover the Potential in a One-Dimensional Schrödinger Equation"* (`arXiv:2202.08191v1`,
`2022-02-16`), together with machine-checked Lean 4 counterexamples on genuine carriers and sharp
amended theorems inside `namespace Papers.arxiv_2202_08191`.

---

### 1. Section 3.1 (`paper.tex` lines 356–360): $L^2([0, 1]) \to C^2([0, 1])$ Codomain Statement for $q \mapsto y_2(\cdot, \lambda, q)$

- **Source statement** (`arXiv:2202.08191v1`, Section 3.1, lines 356–360):
  Defines $T : L^2([0, 1]) \to C^2([0, 1])$ by $Tq(x) = y_2(x, \lambda, q)$, where $y_2$ solves
  $-y'' + qy = \lambda y$ with $y(0) = 0$ and $y'(0) = 1$.
- **Mathematical note**: For a general potential $q \in L^2([0, 1])$, the Carathéodory solution
  $y_2(\cdot, \lambda, q)$ satisfies $y_2'' = (q - \lambda) y_2 \in L^2([0, 1])$ almost everywhere,
  giving $H^2([0, 1]) \subset C^1([0, 1])$ regularity rather than $C^2([0, 1])$. Classical
  $C^2([0, 1])$ regularity holds when $q \in C^0([0, 1])$.
- **Counterexample & amended theorems**:
  - **Counterexample**: `Papers.arxiv_2202_08191.exists_not_contDiffOn_two_schrodingerY2`
    (`InverseRegularization.lean`) constructs the step potential
    $q = \mathbf{1}_{(1/2, 1]} \in L^2([0, 1])$ at $\lambda = 0$ and proves
    $\neg\,\mathrm{ContDiffOn}\;\mathbb{R}\;2\;(y_2(\cdot, 0, q))\;[0, 1]$ (its derivative $y_2'$
    has left slope $0$ and right slope $1/2$ at $x = 1/2$).
  - **Amended theorems**: `Papers.arxiv_2202_08191.isSchrodingerIVPSolOn_schrodingerSol`
    (`SchrodingerIVP.lean`) establishes Carathéodory $W^{2,1}$ / $C^1$ well-posedness for all
    $q \in L^2([0, 1])$, while
    `Papers.arxiv_2202_08191.IsSchrodingerSolOn.classical_regularity_of_continuousOn` and
    `Papers.arxiv_2202_08191.IsSchrodingerSolOn.schrodingerOp_eq_mul_of_continuousOn` prove
    $y \in C^2([0, 1])$ and $\mathrm{ODE.schrodingerOp}\;q\;y = \lambda y$ whenever $q$ is
    continuous on $[0, 1]$.

### 2. Section 3.1 (`paper.tex` lines 513–523) vs. Section 3.2 (`lines 641–649`) & Section 4 (`lines 980–1039`): Sampled Jacobian Argument & Linearized RHS

- **Source statement** (`arXiv:2202.08191v1`, Section 3.1, lines 513–523):
  After writing the sampled linearization with kernel $s_\lambda(t) s_\lambda(x_j - t)$ on lines
  506–510, lines 515–522 define the $(j, l)$ entry of $J$ as
  $\int_0^{x_j} s_\lambda(t)\,s_\lambda(1 - t)\,\varphi_l(t)\,dt$ (with $1 - t$ in place of
  $x_j - t$) and write the matrix equation as $\vec{0} = \vec{y}_2(1, \lambda, q_k) + J\vec{d}$
  (evaluating at $1$ rather than $X$ and omitting the target vector $\vec{y}_2(X, \lambda, q)$).
  Section 3.2 (`line 643`) states the intended $(j, l)$ entry
  $\int_0^{x_j} s_\lambda(t)\,s_\lambda(x_j - t)\,\varphi_l(t)\,dt$, while the Appendix MATLAB
  listings (`lines 980–1002, 1017–1039`) integrate
  $\sin(\sqrt{\lambda}\,t)\sin(\sqrt{\lambda}(t - x_j))\varphi_l(t)/\lambda = -s_\lambda(t)s_\lambda(x_j - t)\varphi_l(t)$
  and form `rhs(row) = u(end,1) - Y(row)`, `delta = mati*rhs`, `coefs = coefs + delta`.
- **Counterexample & amended theorems**:
  - **Counterexample**: `Papers.arxiv_2202_08191.erratum_sec31_jacobian_arg_counterexample`
    (`JacobianMatrix.lean`) evaluates at $\lambda = \pi^2$, $X = (1/2, 1)$, and the orthonormal
    even cosine basis $\varphi_0 \equiv 1$, proving that at $(j, l) = (0, 0)$ ($x_0 = 1/2$) the
    printed integral $\int_0^{1/2} s_{\pi^2}(t)s_{\pi^2}(1 - t)\,dt = \frac{1}{4\pi^2}$ differs
    from the true Fréchet Jacobian entry `freeJacobian (π²) ![1/2, 1] φ 0 0` $= \frac{1}{2\pi^3}$,
    and that $y_2(1/2, \pi^2, 0) = 1/\pi \ne 0 = y_2(1, \pi^2, 0)$.
  - **Amended theorems**: `Papers.arxiv_2202_08191.frechetJacobian_zero_eq_freeJacobian` and
    `Papers.arxiv_2202_08191.frechetJacobian_mulVec_eq_schrodingerFrechetCLM`
    (`JacobianMatrix.lean`) identify `freeJacobian` with the exact sampled Fréchet derivative at
    $p = 0$. Moreover, `Papers.arxiv_2202_08191.appendixJacobian_eq_neg_freeJacobian` and
    `Papers.arxiv_2202_08191.appendixQuasiNewtonStep_eq_quasiNewtonStep`
    (`QuasiNewtonReconstruction.lean`) prove `appendixJacobian = -freeJacobian` and show that the
    paired sign negation in `rhs(row) = u(end,1) - Y(row)` cancels identically, reproducing
    `quasiNewtonStep`.

### 3. Section 3.2 (`paper.tex` lines 628–630): Unqualified $1 / N$ Cosine Fourier Truncation Bound

- **Source statement** (`arXiv:2202.08191v1`, Section 3.2, lines 628–630):
  For $q(x) = \sum_{l=0}^{\infty} a_l \cos(l\pi x)$ (printed with $\cos(l\pi k)$ on line 628) and
  $q_N(x) = \sum_{l=0}^{N-1} a_l \cos(l\pi x)$, states $\|q - q_N\| \le \frac{1}{N}$ without a
  regularity hypothesis on $q$ or a factor of $\|q'\|_{L^2([0, 1])}$.
- **Mathematical note**: Even for smooth functions on $[0, 1]$, $\|q - q_N\|_{L^2}$ scales
  homogeneously with $q$, and cosine modes of index $l \ge N$ lie in the orthogonal complement of
  the first $N$ modes.
- **Counterexample & amended theorems**:
  - **Counterexample**: `Papers.arxiv_2202_08191.erratum_cosineTruncation_counterexample`
    (`BasisSelection.lean`) proves that for every $N \ge 1$, the smooth potential
    $q(x) = 2\cos(N\pi x)$ satisfies `cosinePartialSum01 q N = 0` and
    $\sqrt{\int_0^1 (q(x) - q_N(x))^2\,dx} = \sqrt{2} > 1 \ge 1/N$.
  - **Sharp amended theorems**: `Papers.arxiv_2202_08191.sqrt_integral_sub_cosinePartialSum01_le`
    and `Papers.arxiv_2202_08191.sqrt_integral_sub_cosinePartialSum01_eq_sharp`
    (`BasisSelection.lean`) prove that for every $q \in C^1([0, 1])$ and $N \ge 1$,
    $$\sqrt{\int_0^1 (q(x) - q_N(x))^2\,dx} \le \frac{\sqrt{\int_0^1 q'(x)^2\,dx}}{\pi N},$$
    with equality attained at $q(x) = \cos(N\pi x)$.

### 4. Section 3.2 (`paper.tex` lines 651–655): Evenly Spaced Jacobian Injectivity Claim at $\sqrt{\lambda} = k\pi$

- **Source statement** (`arXiv:2202.08191v1`, Section 3.2, lines 651–655):
  States that for evenly spaced sample points at $\sqrt{\lambda} = k\pi$, the free-potential
  Jacobian matrix $J$ is injective.
- **Mathematical note**: At the second Dirichlet mode $k = 2$ ($\lambda = (2\pi)^2$), any evenly
  spaced mesh containing both $x_i = 1/2$ and $x_j = 1$ (such as $X = (1/2, 1)$ for $n = 2$) has
  $$s_{(2\pi)^2}(t)\,s_{(2\pi)^2}(1/2 - t) = \frac{\sin^2(2\pi t)}{(2\pi)^2}, \qquad
    s_{(2\pi)^2}(t)\,s_{(2\pi)^2}(1 - t) = -\frac{\sin^2(2\pi t)}{(2\pi)^2}.$$
  For every continuous basis symmetric about $1/2$ ($\varphi_l(1 - t) = \varphi_l(t)$, including
  the even cosine and even shifted Legendre bases used in the paper), row $j$ of $J$ equals $-2$
  times row $i$, so $\det J = 0$ and $J$ is singular. At the lowest mode $k = 1$
  ($\lambda = \pi^2$), $X = (1/2, 1)$ yields an invertible Jacobian.
- **Counterexamples & amended theorems**:
  - **Counterexamples at $k = 2$**:
    `Papers.arxiv_2202_08191.freeJacobian_two_pi_sq_row_eq_neg_two_smul`,
    `Papers.arxiv_2202_08191.det_freeJacobian_two_pi_sq_evenCosineUnnorm_eq_zero`, and
    `Papers.arxiv_2202_08191.det_freeJacobian_two_pi_sq_evenShiftedLegendre_eq_zero`
    (`JacobianMatrix.lean`).
  - **Invertibility at $k = 1$ & open-neighborhood stability**:
    `Papers.arxiv_2202_08191.isUnit_freeJacobian_pi_sq_evenCosineUnnorm`,
    `Papers.arxiv_2202_08191.isUnit_freeJacobian_pi_sq_evenCosineMode`, and
    `Papers.arxiv_2202_08191.exists_isUnit_frechetJacobian_nhds_pi_sq` (`JacobianMatrix.lean`).

### 5. Section 3.2 (`paper.tex` lines 674–678): Omitted Exponent $2$ in Parseval Identity

- **Source statement** (`arXiv:2202.08191v1`, Section 3.2, lines 674–678):
  Displays $\|q\|_{L^2} = \sum_{l=1}^{\infty} (\langle q, \varphi_l \rangle)^2 = \sum_{l=1}^{\infty} (\langle q, \psi_l \rangle)^2$
  for orthonormal bases $\{\varphi_l\}$ and $\{\psi_l\}$, omitting the square on $\|q\|_{L^2}$.
- **Counterexample & amended theorems**:
  - **Counterexample**: `Papers.arxiv_2202_08191.erratum_parseval_unsquared_counterexample`
    (`BasisSelection.lean`) proves that for the constant potential $q \equiv 2$ on $[0, 1]$ and any
    orthonormal basis of $L^2([0, 1])$, $\sum_l \langle q, \varphi_l \rangle^2 = 4 \ne 2 = \|q\|_{L^2}$.
  - **Amended theorems**: `Papers.arxiv_2202_08191.parseval_norm_sq` and
    `Papers.arxiv_2202_08191.parseval_sum_sq_eq` (`BasisSelection.lean`) prove
    $\|q\|^2 = \sum_l \langle q, \varphi_l \rangle^2 = \sum_l \langle q, \psi_l \rangle^2$.

### 6. Section 3.3 Example 4 (`paper.tex` lines 849–868): Degree-Four Wording for Four-Term Even Legendre Basis

- **Source statement** (`arXiv:2202.08191v1`, Section 3.3, Example 4, lines 849–868):
  Defines $q(x) = p(x - 0.5)$ with $p(x) = (2x)^6 - 3(2x)^4 + (2x)^2 - 1$ using the even Legendre
  polynomial basis, and states on lines 866–868: *"In the second case we use four optimally spaced
  points and the first eigenfunction. Of course, this means we are using degree four Legendre
  polynomials and so the recovery is perfect."*
- **Mathematical note**: $q(x)$ has degree $6$ and does not agree on $[0, 1]$ with any polynomial
  of degree $\le 4$. Four sample points in the **even** shifted Legendre basis
  $\{P_0^*, P_2^*, P_4^*, P_6^*\}$ span reflection-symmetric polynomials up to degree $6$, which
  accounts for exact 4-term recovery.
- **Counterexample & amended theorems**:
  - **Counterexample**: `Papers.arxiv_2202_08191.natDegree_example4Poly` and
    `Papers.arxiv_2202_08191.example4_not_eqOn_deg_le_four` (`Examples.lean`) prove
    $\deg q = 6$ and $\neg\,\mathrm{EqOn}\;p\;q\;[0, 1]$ for every polynomial $p$ of degree $\le 4$.
  - **Amended theorems**: `Papers.arxiv_2202_08191.example4_eq_sum_evenShiftedLegendre` and
    `Papers.arxiv_2202_08191.orthoProj_evenShiftedLegendre_example4PotentialLp` (`Examples.lean`)
    prove exact 4-term representation in $\{P_0^*, P_2^*, P_4^*, P_6^*\}$.

### 7. Section 3.3 Example 7 (`paper.tex` lines 905–921): Reported $L^2$ Norm Values `1.7306` and `2`

- **Source statement** (`arXiv:2202.08191v1`, Section 3.3, Example 7, lines 905–921):
  For $q(x) = 1 + \frac{1}{2}\sin(4\pi x)$, states on lines 919–920 that *"The $L^2$ norm of the
  potential recovered using the Legendre basis is $1.7306$ and the one using the trigonometric
  basis is $2$."*
- **Mathematical note**: On $[0, 1]$, $\int_0^1 q(x)^2\,dx = 1 + \frac{1}{8} = \frac{9}{8}$, so the
  exact potential (and its exact trigonometric projection) has
  $\|q\|_{L^2([0, 1])} = \sqrt{9/8} = \frac{3\sqrt{2}}{4} \approx 1.06066$, and every orthogonal
  Legendre projection satisfies $\|\Pi_n q\|_{L^2([0, 1])} \le \sqrt{9/8} < 1.7306$ (the reported
  numbers appear to reflect unnormalized discrete vector norms).
- **Counterexamples & amended theorems**:
  - **Counterexamples**: `Papers.arxiv_2202_08191.norm_example7PotentialLp`,
    `Papers.arxiv_2202_08191.erratum_example7_l2_norm_ne_two`,
    `Papers.arxiv_2202_08191.norm_example7PotentialLp_lt`, and
    `Papers.arxiv_2202_08191.sqrt_integral_legendreProj_example7_lt` (`Examples.lean`) prove
    $\|q\|_{L^2([0, 1])} = \sqrt{9/8} < 1.7306 < 2$ and $\|\Pi_n q\|_{L^2([0, 1])} < 1.7306$ for
    all $n$.
  - **Amended comparison theorems**:
    `Papers.arxiv_2202_08191.orthoProj_trig_example7PotentialLp_four`,
    `Papers.arxiv_2202_08191.example7_trig_strictly_beats_legendre`, and
    `Papers.arxiv_2202_08191.example7_trig_four_strictly_beats_legendre` (`Examples.lean`) prove
    exact 4-mode trigonometric recovery and strict $L^2$ superiority over every degree-$n$ Legendre
    projection.

### 8. Section 3.3 Example 8 (`paper.tex` lines 925–938): Magnitude Ordering of Shifted Legendre Inner Products

- **Source statement** (`arXiv:2202.08191v1`, Section 3.3, Example 8, lines 925–938):
  For $q(x) = 1 + (x - 0.5)^2 + \frac{1}{2}\sin(4\pi x)$ (printed with $t - 0.5$ on line 927),
  lines 936–938 state that the four largest coefficients across the Legendre and trigonometric
  bases correspond to the constant function from both bases, the quadratic Legendre polynomial
  $P_2^*$, and $\sin(4\pi x)$.
- **Mathematical note**: While the even polynomial component
  $1 + (x - 1/2)^2 = \frac{13}{12}P_0^* + \frac{1}{6\sqrt{5}}P_2^*$ is orthogonal to
  $P_1^*(x) = \sqrt{3}(2x - 1)$, the odd term $\frac{1}{2}\sin(4\pi x)$ has nonzero inner product
  $-\frac{\sqrt{3}}{4\pi}$ with $P_1^*$, giving
  $|\langle q, P_1^* \rangle| = \frac{\sqrt{3}}{4\pi} \approx 0.1378 > \frac{1}{6\sqrt{5}} \approx 0.0745 = |\langle q, P_2^* \rangle|$.
- **Counterexample & amended theorems**:
  - **Counterexample**: `Papers.arxiv_2202_08191.inner_example8PotentialLp_shiftedLegendreLp_one`,
    `Papers.arxiv_2202_08191.inner_example8PotentialLp_shiftedLegendreLp_two`, and
    `Papers.arxiv_2202_08191.abs_inner_example8PotentialLp_shiftedLegendreLp_two_lt_one`
    (`Examples.lean`) prove $|\langle q, P_2^* \rangle| < |\langle q, P_1^* \rangle|$.
  - **Amended theorems**: `Papers.arxiv_2202_08191.legendreCoeff_example8PolyPart_one`,
    `Papers.arxiv_2202_08191.example8PotentialLp_eq_hybrid`, and
    `Papers.arxiv_2202_08191.orthoProj_example8HybridBasis_example8PotentialLp` (`Examples.lean`)
    prove that $\langle 1 + (x - 1/2)^2, P_1^* \rangle = 0$ and that the 3-element orthonormal
    hybrid basis $\{P_0^*, P_2^*, \sqrt{2}\sin(4\pi x)\}$ spans $q$ exactly in $L^2([0, 1])$.

## Source & Attribution

- **Title**: *Sampling The Lowest Eigenfunction to Recover the Potential in a One-Dimensional Schrödinger Equation*
- **Author(s)**: Rob Rahm
- **Copyright**: Copyright © 2022 Rob Rahm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08191 (`arXiv:2202.08191v1`, `arXiv:2202.08191`, 2022-02-16); arXiv math.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization of `arXiv:2202.08191v1` (`2022-02-16`),
exported via `Papers/arxiv_2202_08191.lean` with all declarations isolated inside
`namespace Papers.arxiv_2202_08191`.

- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero external megatheorems and zero open-conjecture or preprint hypotheses.
- **Scope**: Covers the 1D Schrödinger Dirichlet boundary-value and initial-value theory on
  $L^2([0, 1])$, high-energy eigenvalue asymptotics, Pöschel–Trubowitz Fréchet differentiability and
  quadratic Taylor remainder, orthonormal trigonometric and shifted Legendre bases and the Basis
  Selection Criterion, sampled Fréchet and free-potential Jacobian continuity/invertibility,
  SVD-thresholded Moore–Penrose regularization, local quasi-Newton contraction and inverse sampling
  stability, all seven non-empty Section 3.3 analytical potential examples (Example 3 is an empty
  environment in `paper.tex`), and the Section 4 Appendix MATLAB algorithm (`inverse_full` / `jac`).
  Empirical MATLAB figure renders (`*.eps`) are outside formal theorem scope, while the analytical
  potentials, basis projections, norms, and iterative updates they illustrate are formalized.
- **Canonical shared carriers**:
  - `MeasureTheory.Lp 𝕜 2` on `volume.restrict (Set.Icc (0 : ℝ) 1)` (`L2Unit 𝕜`),
  - `ODE.IsCaratheodoryLipschitzOn` (`PaperLib.Analysis.ODE.Caratheodory`) and
    `ODE.schrodingerOp` (`PaperLib.Analysis.ODE.CrumDarboux`),
  - `Polynomial.shiftedLegendreOrthonormal` and `Polynomial.legendreProj`
    (`PaperLib.Analysis.Approximation.LegendreProjection`),
  - `Submodule.starProjection` (`Mathlib.Analysis.InnerProductSpace.Projection.Basic`),
  - `Matrix.FullSVD` / `Matrix.canonicalFullSVD` (`PaperLib.Analysis.Matrix.CompactSVD`),
  - `Matrix.IsMoorePenroseInverse` / `Matrix.pinv`
    (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`),
  - `LinearMap.moorePenroseInverse` (`TauCeti.Analysis.InnerProductSpace.MoorePenrose`), and
  - `TauCeti.conditionNumber` (`TauCeti.Analysis.Normed.Ring.StableSequence`).
- **Formalization notes**: Eight statement discrepancies in `paper.tex` (`L356–360` $L^2 \to C^2$
  codomain, `L513–523` Jacobian kernel/RHS misprints, `L628–630` unqualified $1/N$ cosine bound,
  `L651–655` singular Jacobian at $\sqrt{\lambda} = 2\pi$, `L674–678` unsquared Parseval norm,
  `L849–868` Example 4 degree-4 wording for 4-term even degree-6 Legendre recovery, `L905–921`
  Example 7 reported $L^2$ norms, and `L925–938` Example 8 $P_1^*$ vs. $P_2^*$ inner product) are
  paired with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.
  (In Example 2, `L826–827`, the two closed indicator intervals overlap at the single point
  $x = 1/2$, which agrees almost everywhere on $[0, 1]$ with the continuous tent function and
  induces the identical `L2Unit ℝ` element; see `example2Potential_ae_eq_continuous`.)

---

## Module Layout

| File | Scope (`paper.tex` Sections) |
|:--- |:--- |
| `Papers/arxiv_2202_08191/SchrodingerIVP.lean` | §1, §3.1, §4: `L2Unit`, Carathéodory IVP & Dirichlet BVP well-posedness, $C^2$ bridge to `ODE.schrodingerOp`, `schrodingerY1`/`schrodingerY2`, Wronskian, Grönwall bounds, shift equivariance, free-potential closed forms |
| `Papers/arxiv_2202_08191/FrechetAndAsymptotics.lean` | §2, §3.1, §3.2: variation of parameters, Pöschel–Trubowitz Fréchet derivative `hasFDerivAt_schrodingerY2`, quadratic remainder, Dirichlet eigenvalue existence & $(k\pi)^2 + \bar{q} + \alpha_k$ asymptotics, $k = 10$ bound |
| `Papers/arxiv_2202_08191/BasisSelection.lean` | §3.1, §3.2, §3.3: `orthoProj`, Basis Selection Criterion, Parseval identity, complete trigonometric & shifted Legendre Hilbert bases, even subbases, repaired $H^1$ cosine truncation bound & counterexamples |
| `Papers/arxiv_2202_08191/JacobianMatrix.lean` | §2, §3.1, §3.2, §4: eigenfunction slope normalization, joint $(q, \lambda)$-stability, `frechetJacobian`/`freeJacobian`/`appendixJacobian`, determinant continuity, open-ball invertibility at $\sqrt{\lambda} = \pi$, singularity refutation at $\sqrt{\lambda} = 2\pi$ |
| `Papers/arxiv_2202_08191/InverseRegularization.lean` | §3.1, §3.2, §4: `Submodule.starProjection` bridge, step-potential $L^2 \not\to C^2$ counterexample, singular-value formula for `TauCeti.conditionNumber`, `svdThreshold` & `svdThresholdPinv` Moore–Penrose theory |
| `Papers/arxiv_2202_08191/QuasiNewtonReconstruction.lean` | §3.1, §3.2, §4: `basisComb`, `sampleY2`, `quasiNewtonStep`/`quasiNewtonSeq`, exact Appendix step equivalence, local $(1/2)$-contraction, in-subspace & out-of-subspace geometric convergence, inverse sampling stability, observable recovery error bound, concrete `Fin 2` witnesses, `qbarEst` shift reduction |
| `Papers/arxiv_2202_08191/Examples.lean` | §3.3: Examples 1, 2, 4, 5, 6, 7, 8 (Example 3 is empty in `paper.tex`), symmetries, exact finite-basis projections, non-exactness theorems, and Example 4/7/8 formalization notes proofs |
| `Papers/arxiv_2202_08191.lean` | Root umbrella re-exporting all seven submodules |

---

## Theorem & Construction Summary

| Source Location (`paper.tex`) | Informal Content | Lean Declaration(s) (`Papers.arxiv_2202_08191`) | Module |
|:--- |:--- |:--- |:--- |
| §1 `L173–215` (`\eqref{E:SE}`) | 1D Schrödinger Dirichlet BVP $-y'' + qy = \lambda y$, $y(0)=y(1)=0$, fundamental IVP basis $y_1, y_2$, and linear superposition $y_0 y_1 + y_0' y_2$ | `IsSchrodingerSolOn`, `IsSchrodingerIVPSolOn`, `IsSchrodingerDirichletEigenpair`, `IsSchrodingerSolOn.classical_regularity_of_continuousOn`, `IsSchrodingerSolOn.schrodingerOp_eq_mul_of_continuousOn`, `schrodingerY1`, `schrodingerY2`, `schrodingerSol_eq_add`, `wronskian_schrodingerY1_schrodingerY2`, `isSchrodingerDirichletEigenpair_schrodingerY2_iff`, `exists_isSchrodingerDirichletEigenpair_iff` | `SchrodingerIVP.lean` |
| §2 `L295–317` | High-energy $y_2$ expansion, Dirichlet eigenvalue asymptotics $\lambda_k = (k\pi)^2 + \int_0^1 q + \alpha_k$, $C^1$ cosine decay, and $k=10$ error estimate | `abs_schrodingerY2_sub_freeKernelSin_le`, `abs_mu_mul_schrodingerY2_one_expansion_le`, `exists_dirichletEigenvalue_near_sq_pi`, `exists_dirichletEigenvalueSeq_asymptotic`, `abs_cos_coeff_le_of_hasDerivAt`, `tenth_eigenvalue_precision_lt` | `FrechetAndAsymptotics.lean` |
| §2 `L324–326` | Eigenfunction initial-slope normalization $y_2(x,\lambda,q) = y(x)/y'(0)$ with $y'(0) \ne 0$ | `schrodingerY2_eq_inv_deriv_mul_of_eigenpair` | `JacobianMatrix.lean` |
| §3.1 `L356–398` | Variation of parameters, Pöschel–Trubowitz Fréchet derivative $d_q y_2(v) = \int_0^x K_p(t,x;\lambda)v(t)\,dt$, quadratic remainder, and free kernel $K_0(t,x;\lambda) = s_\lambda(t)s_\lambda(x-t)$ | `exists_not_contDiffOn_two_schrodingerY2`, `schrodingerY2_sub_eq_integral`, `schrodingerFrechetCLM`, `hasFDerivAt_schrodingerY2`, `exists_norm_schrodingerY2_sub_frechet_le_sq`, `frechetKernel_zero`, `schrodingerY2_zero_of_pos` | `InverseRegularization.lean`, `FrechetAndAsymptotics.lean`, `SchrodingerIVP.lean` |
| §3.1 `L399–414, 493–523` | Finite-basis ansatz $\sum_{l=1}^n c_l \varphi_l$, sampled Jacobian $J$, and quasi-Newton iteration $c_{k+1} = c_k + J^+(y_{\text{target}} - y_2(X,\lambda,q_k))$ | `basisComb`, `norm_basisComb_eq`, `sampleY2`, `frechetJacobian`, `freeJacobian`, `frechetJacobian_mulVec_eq_schrodingerFrechetCLM`, `erratum_sec31_jacobian_arg_counterexample`, `quasiNewtonStep`, `quasiNewtonSeq`, `quasiNewtonStep_fixedPoint_iff` | `JacobianMatrix.lean`, `QuasiNewtonReconstruction.lean` |
| §3.2 `L622–640` | Free-kernel bound $\|K_0\| \le 1/4 \le 1$, cosine truncation error, local quasi-Newton contraction, inverse sampling stability, and out-of-subspace projection recovery | `abs_frechetKernel_zero_le_one_fourth`, `erratum_cosineTruncation_counterexample`, `sqrt_integral_sub_cosinePartialSum01_le`, `sqrt_integral_sub_cosinePartialSum01_eq_sharp`, `norm_schrodingerY2_sub_freeFrechet_le`, `localContractionRadius`, `quasiNewtonStep_lipschitz`, `inverse_sampling_stability`, `norm_sampleY2_sub_le`, `recovered_potential_sub_target_le`, `exists_quasiNewton_linear_convergence`, `generalTargetRadius`, `exists_quasiNewton_general_convergence`, `concrete_quasiNewton_reconstruction_pi_sq_fin_two`, `concrete_out_of_subspace_reconstruction_pi_sq_fin_two` | `JacobianMatrix.lean`, `BasisSelection.lean`, `QuasiNewtonReconstruction.lean` |
| §3.2 `L632–661, 668–683` | Orthogonal projection onto $\mathrm{span}\{\varphi_l\}$, Euclidean condition number $\sigma_{\max}/\sigma_{\min}$, and inverse matrix stability | `orthoProj_eq_starProjection`, `tauCeti_conditionNumber_eq_div_singularValues`, `norm_euclidean_mulVec_inv_le`, `norm_euclidean_le_opNorm_inv_mulVec` | `InverseRegularization.lean` |
| §3.2 `L641–656` | Continuity of $\det J(p, \lambda)$, open-neighborhood invertibility, $\sqrt{\lambda} = \pi$ invertibility, and $\sqrt{\lambda} = 2\pi$ evenly spaced singularity | `continuous_frechetJacobian`, `continuous_frechetJacobian_det`, `isOpen_isUnit_frechetJacobian`, `exists_isUnit_frechetJacobian_nhds`, `isUnit_freeJacobian_pi_sq_evenCosineMode`, `exists_isUnit_frechetJacobian_nhds_pi_sq`, `freeJacobian_two_pi_sq_row_eq_neg_two_smul` | `JacobianMatrix.lean` |
| §3.2 `L663–683` | Pythagorean projection decomposition, Parseval identity, and Basis Selection Criterion ($\sum_{i \in S_1} \langle q,\varphi_i\rangle^2 \ge \sum_{j \in S_2} \langle q,\psi_j\rangle^2$) | `orthoProj`, `norm_sub_orthoProj_sq_add_norm_orthoProj_sq`, `basisSelection_norm_le_iff`, `basisSelection_le_iff`, `basisSelection_lt_iff`, `parseval_norm_sq`, `parseval_sum_sq_eq`, `erratum_parseval_unsquared_counterexample`, `trigBasisHilbertBasis`, `shiftedLegendreHilbertBasis` | `BasisSelection.lean` |
| §3.3 `L780–942` | Examples 1, 2, 4, 5, 6, 7, 8 (Gaussian bump, tent, even deg-6 poly, mixed alg-trig, asymmetric deg-6 poly, pure trig, hybrid quad-trig) | `example1Potential`..`example8Potential`, `example1PotentialLp`..`example8PotentialLp`, `example2Potential_ae_eq_continuous`, `example4_not_eqOn_deg_le_four`, `orthoProj_evenShiftedLegendre_example4PotentialLp`, `orthoProj_shiftedLegendre_example6PotentialLp`, `norm_example7PotentialLp`, `erratum_example7_l2_norm_ne_two`, `example7_trig_four_strictly_beats_legendre`, `abs_inner_example8PotentialLp_shiftedLegendreLp_two_lt_one`, `orthoProj_example8HybridBasis_example8PotentialLp` | `Examples.lean` |
| §4 `L962–1039` | Appendix MATLAB `inverse_full`: mean-potential estimator $\bar{q}_{\text{est}} = \lambda_k - (k\pi)^2$, constant-shift reduction, SVD cutoff pseudoinverse, and sign equivalence | `qbarEst`, `abs_qbarEst_sub_integral_le_of_asymptotic`, `schrodingerY2_shift_reconstruction`, `appendixJacobian`, `appendixJacobian_eq_neg_freeJacobian`, `svdThreshold`, `svdThresholdPinv`, `isMoorePenroseInverse_svdThreshold`, `l2_opNorm_sub_svdThreshold_le`, `exists_svdThreshold_pi_sq_fin_two`, `appendixQuasiNewtonStep_eq_quasiNewtonStep` | `JacobianMatrix.lean`, `InverseRegularization.lean`, `QuasiNewtonReconstruction.lean` |

---

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2202_08191'
lake exe axioms --module 'Papers.arxiv_2202_08191'
```
