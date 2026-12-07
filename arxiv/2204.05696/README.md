# Formalization of `arXiv:2204.05696v3` — *Positive definite functions on a regular domain*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Buhmann and Yuan Xu, *Positive definite functions on a regular domain* (`arXiv:2204.05696v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Formalization Notes

The notes below record statement and formula discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2204.05696v3`, Martin Buhmann and Yuan Xu,
*Positive definite functions on a regular domain*), together with their mathematical explanations,
compiling Lean 4 counterexamples on canonical carriers in `namespace Papers.arxiv_2204_05696`,
and sharp amended theorems proved under standard Lean axioms.

---

### 1. Normalization Prefactors in Section 2.1, Eq. (2.1)

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 2.1, Eq. (2.1).
2. **Explanation**:
   Line 294 defines $c_\lambda = \Gamma(\lambda + \frac{1}{2})\Gamma(\frac{1}{2}) / \Gamma(\lambda)$
   (reciprocal to the unit-integral constant $\Gamma(\lambda + 1) / (\Gamma(\lambda + 1/2)\Gamma(1/2))$
   without the factor $\lambda$), and line 302 writes $[h_n^\lambda]^{-1/2}$ in place of
   $[h_n^\lambda]^{-1}$ in $\hat{f}_n^\lambda = [h_n^\lambda]^{-1/2} c_\lambda \int_0^\pi f(\cos\theta) C_n^\lambda(\cos\theta)(\sin\theta)^{2\lambda}\,\mathrm{d}\theta$.
   At $\lambda = 1/2$, $f \equiv 1$, and $n = 0$, $C_0^{1/2} = 1$ and $h_0^{1/2} = 1$, so the printed
   expression evaluates to $1 \cdot (\Gamma(1)\Gamma(1/2)/\Gamma(1/2)) \cdot \int_0^\pi \sin\theta\,\mathrm{d}\theta = 2$,
   whereas the expansion coefficient in $1 = \sum_{n=0}^\infty \hat{f}_n^{1/2} C_n^{1/2}$ is $1$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2204.05696/SphereBridges.lean`):
   - `Papers.arxiv_2204_05696.fourierGegenbauer_unnormalized_typo_counterexample`
4. **Sharp amended theorems** (`PaperLib/Analysis/PositiveDefinite/GegenbauerCoeff.lean`):
   - `Polynomial.gegenbauerCoeff`, `Polynomial.gegenbauerCoeff_gegenbauerPoly`
   - `Polynomial.gegenbauerCoeff_eq_integral_cos`, `Polynomial.gegenbauerCoeff_eq_integral_toSphere`
   - `Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly`

---

### 2. Parameter Domain in the Gegenbauer Addition Formula (Section 2.1, Eq. (2.7))

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 2.1, Eq. (2.7), and Section 3, proof of Theorem 3.2.
2. **Explanation**:
   Section 2.1 states Eq. (2.7) for all $\lambda > 0$ with positive coefficients $b_{k,n}^\lambda > 0$,
   and the proof of Theorem 3.2 applies it for $d \ge 2$ ($\lambda = (d-1)/2 \ge 1/2$, including
   $\lambda = 1/2$ at $d = 2$). Under the paper's normalization $C_k^\mu(1) = (2\mu)_k / k!$,
   $C_k^0 \equiv 0$ for all $k \ge 1$. Consequently, at $\lambda = 1/2 > 0$, the right-hand side of
   Eq. (2.7) at $n = 1$ depends only on $k = 0$ and cannot match
   $\cos\theta\cos\phi + u\sin\theta\sin\phi$ for any choice of coefficients $(b_k)$; furthermore,
   at $\lambda = 1/4 \in (0, 1/2)$, $b_{1,1}^{1/4} = -1 < 0$. Both the expansion identity and
   positivity $b_{k,n}^\lambda > 0$ ($0 \le k \le n$) hold for all $\lambda > 1/2$ (i.e., $d \ge 3$).
3. **Compiling Lean counterexamples** (`Papers/arxiv-2204.05696/SphereBridges.lean`,
   `PaperLib/Analysis/OrthogonalPolynomials/GegenbauerAddition.lean`):
   - `Papers.arxiv_2204_05696.gegenbauer_addition_pos_lam_counterexample`
   - `Polynomial.not_exists_gegenbauer_addition_at_half`,
     `Polynomial.not_gegenbauer_addition_at_half`,
     `Polynomial.gegenbauerAdditionCoeff_quarter_one_one_neg`
4. **Sharp amended theorems** (`Papers/arxiv-2204.05696/SphereBridges.lean`,
   `PaperLib/Analysis/OrthogonalPolynomials/GegenbauerAddition.lean`):
   - `Papers.arxiv_2204_05696.gegenbauerPoly_addition_sphere`,
     `Papers.arxiv_2204_05696.gegenbauerAdditionCoeff_sphere_pos`
   - `Polynomial.gegenbauerPoly_eval_cos_mul_cos_add`,
     `Polynomial.gegenbauerAdditionCoeff_pos`

---

### 3. Converse Direction of $\Phi(\bar{\mathbb{S}}^d_{d+1,+}) = \Phi(\mathbb{S}^d)$ for Non-Even Profiles (Section 3, Theorem 3.1)

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 3, Theorem 3.1 and Eq. (3.1).
2. **Explanation**:
   Theorem 3.1 states that when $k = d + 1$ (the closed upper hemisphere $\bar{\mathbb{S}}^d_{d+1,+}$),
   every continuous $f \in \Phi(\bar{\mathbb{S}}^d_{d+1,+})$ satisfies $\hat{f}_n^\lambda \ge 0$ for all
   $n$, yielding $\Phi(\bar{\mathbb{S}}^d_{d+1,+}) = \Phi(\mathbb{S}^d)$. In the proof, Eq. (3.1)
   is established under the hypothesis that the integrand is *even* and in
   $\Phi(\bar{\mathbb{S}}^d_{d+1,+})$, and is then applied directly to $f C_n^\lambda$ without
   verifying evenness of $f C_n^\lambda$. When $f$ is not even, $f C_n^\lambda$ need not be even
   (for instance, at $n = 0$, $C_0^\lambda \equiv 1$), so Eq. (3.1) does not apply. Explicitly, on
   $\bar{\mathbb{S}}^2_{3,+}$ ($d = 2, \lambda = 1/2$),
   $$
   f(t) = -\frac{1}{100} + \sum_{n=1}^{\infty} \left(\frac{1}{n^2} - \frac{1}{(n+1)^2}\right) P_n(t)
   $$
   is continuous on $[-1, 1]$ and positive semidefinite on $\bar{\mathbb{S}}^2_{3,+}$ (using harmonic
   parity separation against the positive-definite odd modes on the upper hemisphere), yet has
   degree-$0$ Legendre coefficient $\hat{f}_0^{1/2} = -1/100 < 0$ and therefore does not belong to
   $\Phi(\mathbb{S}^2)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2204.05696/QuadrantStrictPosDef.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `hemisphereCounterexampleFn`
   - `gegenbauerCoeff_hemisphereCounterexampleFn_zero`
   - `isPosDefOnDomain_upperHemisphere_hemisphereCounterexampleFn`
   - `not_isPosDefOnDomain_sphere_hemisphereCounterexampleFn`
   - `exists_posDefOnDomain_upperHemisphere_not_sphere`
4. **Sharp amended theorems** (`Papers/arxiv-2204.05696/SphereQuadrants.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg` (sufficiency on all $\mathbb{S}^d_{k,+}$)
   - `gegenbauerCoeff_nonneg_of_isPosDefOnDomain_upperHemisphere_of_even`
   - `isPosDefOnDomain_upperHemisphere_iff_of_even` and
     `isPosDefOnDomain_upperHemisphere_iff_sphere_of_even` (full equivalence on
     $\mathbb{S}^d_{d+1,+}$ for all even continuous profiles)

---

### 4. Open-vs-Closed Domain Mismatch and Index Typo in Section 3, Theorem 3.2

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 3, Theorem 3.2 and its proof.
2. **Explanation**:
   Theorem 3.2 states the $\mathrm{S}\Phi$ trichotomy on $\mathbb{S}^d_{k,+}$ (defined earlier in
   Section 3 as the open quadrant $\{\xi \in \mathbb{S}^d : \xi_k > 0, \dots, \xi_{d+1} > 0\}$),
   with item (ii) mislabeled `(i)` and item (iii) written as $2 \le k \le d + 1$ instead of
   $3 \le k \le d + 1$. However, the proof's antipodal-pair analysis ($k = 1$: no antipodes;
   $k = 2$: single antipodal pair $\pm e_1$; $k > 2$: infinitely many antipodal pairs) applies to
   the *closed* quadrant $\bar{\mathbb{S}}^d_{k,+}$ (since $\pm e_1$ and the equatorial circle have
   coordinates $k, \dots, d + 1$ equal to $0$), whereas the sufficiency argument assumes
   $\mathbb{S}^d_{k,+}$ is *open* (antipode-free for all $1 \le k \le d + 1$). Consequently, on open
   quadrants $\mathring{\mathbb{S}}^d_{k,+}$ ($1 \le k \le d + 1$), infinite $\mathcal{F}$ is both
   necessary and sufficient; on closed quadrants $\bar{\mathbb{S}}^d_{k,+}$, the exact trichotomy
   holds across $k = 1$, $k = 2$, and $3 \le k \le d + 1$. In particular, on closed
   $\bar{\mathbb{S}}^d_{k,+}$ for every $2 \le k \le d + 1$, the even function
   $f(t) = \cosh(t) \in \Phi(\mathbb{S}^d)$ has $\hat{f}_{2m}^\lambda > 0$ for all $m \ge 0$
   (infinite $\mathcal{F}$), yet its $2 \times 2$ nodal matrix at $\{e_1, -e_1\}$ is
   $\cosh(1)\bigl(\begin{smallmatrix}1 & 1 \\ 1 & 1\end{smallmatrix}\bigr)$, which is singular;
   moreover, $t + \cosh(t) \in \mathrm{S}\Phi(\bar{\mathbb{S}}^3_{2,+})$ whereas
   $t + \cosh(t) \notin \mathrm{S}\Phi(\bar{\mathbb{S}}^3_{3,+})$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2204.05696/QuadrantStrictPosDef.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `not_isStrictlyPosDefOnDomain_cosh_sphereQuadrant_of_two_le`
   - `add_cosh_sphereQuadrant_witness`
4. **Sharp amended theorems** (`Papers/arxiv-2204.05696/QuadrantStrictPosDef.lean`, in `namespace Papers.arxiv_2204_05696`):
   - Open quadrants ($1 \le k \le d + 1$): `isStrictlyPosDefOnDomain_openSphereQuadrant_iff`
   - Closed positive orthant ($k = 1$): `isStrictlyPosDefOnDomain_sphereQuadrant_one_iff`
   - Closed $k = 2$ quadrant: `isStrictlyPosDefOnDomain_sphereQuadrant_two_iff`
     ($\mathcal{F}$ infinite $\land$ at least one positive even $\hat{f}_n^\lambda$ $\land$ at least one positive odd $\hat{f}_n^\lambda$)
   - Closed $3 \le k \le d + 1$ quadrants: `isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le`
     (infinitely many positive even and infinitely many positive odd $\hat{f}_n^\lambda$)

---

### 5. Closed-Ball Boundary Antipodes and Opposite-Hemisphere Equality Criterion (Section 4.1, Theorem 4.1)

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 4.1, Theorem 4.1 and the opposite-hemisphere
   discussion at the end of Section 4.1.
2. **Explanation**:
   Because $\mathbb{B}^d$ is isometric to the closed upper hemisphere $\bar{\mathbb{S}}^d_{d+1,+}$
   via $x \mapsto (x, \sqrt{1 - \|x\|^2})$, Theorem 4.1 inherits the non-even PDF counterexample
   from Section 3 (`hemisphereCounterexampleFn` belongs to $\Phi(\mathbb{B}^2)$ despite having
   $\hat{f}_0^{1/2} = -1/100 < 0$), and attaches the closed-ball $\mathrm{S}\Phi(\mathbb{B}^d)$
   condition (infinitely many positive $a_{2n}$ and $a_{2n+1}$) to the open ball
   $\mathring{\mathbb{B}}^d$ (on $\mathring{\mathbb{B}}^d$, infinite $\mathcal{F}$ suffices,
   whereas $\cosh \in \Phi(\mathbb{B}^d)$ fails $\mathrm{S}\Phi(\mathbb{B}^d)$ at boundary
   antipodes $\pm e_1 \in \partial\mathbb{B}^d$). In addition, the end of Section 4.1 writes the
   strict inequality
   $\langle x_i, x_j \rangle - \sqrt{1 - \|x_i\|^2}\sqrt{1 - \|x_j\|^2} \ne \cos\mathsf{d}_{\mathbb{B}}(x_i, x_j)$
   for arbitrary distinct $x_i, x_j \in \mathbb{B}^d$, whereas equality holds whenever
   $\|x_i\| = 1$ or $\|x_j\| = 1$ (since $\sqrt{1 - \|x\|^2} = 0$ on $\partial\mathbb{B}^d$).
3. **Compiling Lean counterexamples** (`Papers/arxiv-2204.05696/UnitBallPDF.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `isPosDefOnDomain_unitBall_hemisphereCounterexampleFn`
   - `not_isStrictlyPosDefOnDomain_cosh_unitBall`
   - `inner_upperHemisphere_lowerHemisphere_ne_unitBallCosDist_iff`
4. **Sharp amended theorems** (`Papers/arxiv-2204.05696/UnitBallPDF.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `isPosDefOnDomain_unitBall_of_hasSum` and `isPosDefOnDomain_unitBall_iff_of_even`
   - `isStrictlyPosDefOnDomain_openUnitBall_iff` and `isStrictlyPosDefOnDomain_unitBall_iff`
   - `inner_upperHemisphere_lowerHemisphere_ne_unitBallCosDist_iff` and
     `exists_distinct_oppositeHemisphere_ne_unitBallCosDist`

---

### 6. Hyperbolic Surface Double-Cone Apex, Closed-Sheet Antipodes, Weight Radicand, and Sign Factor in Section 4.2 (Theorem 4.2, Eq. (4.3), Eq. (4.4))

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 4.2, Eq. (4.3), Theorem 4.2, and Eq. (4.4).
2. **Explanation**:
   - **Double-cone apex at $\varrho = 0$**: Defining ${}_\varrho\mathbb{X}_{0,\pm}^{d+1}$
     by $\mathrm{sign}(t) = \pm 1$ with standard $\mathrm{sign}(0) = 0$ omits the cone apex
     $(0, 0)$ from both sheets when $\varrho = 0$, so that
     ${}_0\mathbb{X}_0^{d+1} \ne {}_0\mathbb{X}_{0,+}^{d+1} \cup {}_0\mathbb{X}_{0,-}^{d+1}$ and
     Eq. (4.3) misses the north pole $(0, 1) \in \bar{\mathbb{S}}^d_{d+1,+}$.
   - **Closed-sheet PDF/SPDF (Theorem 4.2)**: Inherits both closed-hemisphere counterexamples via
     ${}_\varrho\mathbb{X}_{0,\pm}^{d+1} \simeq \bar{\mathbb{S}}^d_{d+1,+}$, and Theorem 4.2
     writes $\mathrm{S}\Phi(\mathbb{B}^d)$ in place of
     $\mathrm{S}\Phi({}_\varrho\mathbb{X}_{0,\pm}^{d+1})$.
   - **Weight & $\mathrm{sign}(ts)$ factor in Eq. (4.4)**: Section 4.2 writes
     $w_0(t) = 1 / \sqrt{1 - t^2}$ and Eq. (4.4) writes
     $Z_n^{(d-1)/2}(\langle x, y \rangle \mathrm{sign}(ts) \pm \sqrt{1 - t^2}\sqrt{1 - s^2})$, both
     omitting $\varrho^2$ ($1 - t^2 < 0$ for $\varrho > 1$, or at $t = \sqrt{1 + \varrho^2}$ for any
     $\varrho > 0$) and multiplying $\langle x, y \rangle$ by $\mathrm{sign}(ts)$. Because
     $Q(x, t) = x_0 \in \mathcal{V}_1^E({}_1\mathbb{X}_0^3)$ is even in $t$ while
     $\langle x, y \rangle \mathrm{sign}(ts)$ is odd in $s$, integrating the sign-twisted kernel
     against $Q$ over ${}_1\mathbb{X}_0^3$ yields $0 \ne 1 = Q(e_0, \sqrt{2})$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2204.05696/HyperbolicSurface.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `apex_notMem_paperSignPos`, `apex_notMem_paperSignNeg`
   - `isPosDefOnDomain_upperHyperbolicSurface_hemisphereCounterexampleFn`
   - `not_isStrictlyPosDefOnDomain_cosh_upperHyperbolicSurface`
   - `paperHyperbolicSurfaceWeight_neg_radicand_witness`
   - `hyperbolicSurface_paperSignKernel_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv-2204.05696/HyperbolicSurface.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `upperHyperbolicSurface`, `lowerHyperbolicSurface`,
     `upperHyperbolicSurfaceEquivUpperHemisphere`
   - `isPosDefOnDomain_upperHyperbolicSurface_iff_of_even`,
     `isStrictlyPosDefOnDomain_openUpperHyperbolicSurface_iff`,
     `isStrictlyPosDefOnDomain_upperHyperbolicSurface_iff`
   - `hyperbolicSurfaceChebyshevWeight_eq_unitBallChebyshevWeight`,
     `map_fst_hyperbolicSurfaceChebyshevMeasure`
   - `isReproducingKernelOn_hyperbolicSurfaceEvenReprodKernel`

---

### 7. Solid Hyperboloid Ambient Sphere Dimension (Eq. (4.5), Theorem 4.3), Weight Formula, and Eq. (4.6)

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 4.3, Eq. (4.5), Theorem 4.3, and Eq. (4.6).
2. **Explanation**:
   - **Ambient sphere dimension in Eq. (4.5) and Gegenbauer parameter in Theorem 4.3**:
     For $(x, t) \in {}_\varrho\mathbb{X}_+^{d+1} \subset \mathbb{R}^d \times \mathbb{R}$, the lift
     $\xi(x, t) = (x, \sqrt{t^2 - \varrho^2 - \|x\|^2}, \sqrt{1 + \varrho^2 - t^2})$ has $d + 2$
     coordinates and maps bijectively onto $\mathbb{S}^{d+1}_{d+1,+} \subset \mathbb{R}^{d+2}$
     (sphere dimension $d + 1$, ultraspherical parameter $\lambda = ((d+1)-1)/2 = d/2$), rather than
     $\mathbb{S}^d_{d,+} \subset \mathbb{R}^{d+1}$ ($\lambda = (d-1)/2$). Using $C_n^{(d-1)/2}$ in
     Theorem 4.3 fails:
     - At $d = 2$, $C_2^{(2-1)/2}(u) = C_2^{1/2}(u) = \frac{3}{2}u^2 - \frac{1}{2}$ fails
       $\Phi({}_\varrho\mathbb{X}_+^3)$ on the preimages of the 4 orthonormal basis vectors
       $e_0, e_1, e_2, e_3 \in \mathbb{S}^3_{3,+}$ with weights $(1, 1, 1, 1)$ (quadratic form
       $4 \cdot 1 + 12 \cdot (-1/2) = -2 < 0$).
     - At $d = 1$, $(d - 1)/2 = 0$ makes $C_n^0 = 0$ for all $n \ge 1$, so
       $\sum_{n=0}^\infty 2^{-n} C_n^0(u) \equiv 1$ has infinitely many positive $a_n$ yet fails
       $\mathrm{S}\Phi({}_\varrho\mathbb{X}_+^2)$.
     - On closed sheets ${}_\varrho\mathbb{X}_\pm^{d+1}$, boundary antipodes also provide a counterexample to
       $\cosh \in \mathrm{S}\Phi({}_\varrho\mathbb{X}_+^{d+1})$.
   - **Double-cone apex & Chebyshev weight formula**: Analogous $\mathrm{sign}(0) = 0$ apex omission
     at $\varrho = 0$. The weight formula writes
     $W_{0,0}(x, t) = |t| / (\sqrt{1 - t^2}\sqrt{1 - \|x\|^2})$, which has negative radicand
     $1 - t^2 = -3 < 0$ at $(0, 2) \in {}_2\mathbb{X}^{d+1}$ and fails to equal the true
     Chebyshev pushforward density $W_{0,0}^\varrho(x, t) = |t| / (\sqrt{1 + \varrho^2 - t^2}
     \sqrt{t^2 - \varrho^2 - \|x\|^2})$ for any constant multiple even at $\varrho = 0$ on ${}_0\mathbb{X}^2$.
   - **Single-branch reproduction & $\mathrm{sign}(ts)$ factor in Eq. (4.6)**:
     Eq. (4.6) uses $Z_n^{(d-1)/2}$ instead of $Z_n^{d/2}$ and inserts $\mathrm{sign}(ts)$, causing
     $Q(x, t) = x_0 \in \mathcal{V}_1^E({}_1\mathbb{X}^2)$ to integrate to $0 \ne 1$. Furthermore,
     the discussion after Eq. (4.6) claims that the single branch $\mathsf{P}_n^{+,+}$ satisfies
     the reproducing property on $\mathcal{V}_n^E({}_\varrho\mathbb{X}^{d+1})$; even after
     repairing $\lambda = d/2$ and omitting $\mathrm{sign}(ts)$, $\mathsf{P}_1^{+,+}$ is not a
     polynomial and at $d = 1, n = 2$ the $(+,+)$-branch fails to reproduce
     $Q(x, t) = 3x_0^2 - 1 \in \mathcal{V}_2^E({}_\varrho\mathbb{X}^2)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2204.05696/SolidHyperboloidPDF.lean`,
   `SolidHyperboloidMeasure.lean`, `SolidHyperboloid.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `SolidHyperboloidPDF.lean`: `apex_notMem_solidHyperboloid_signPos`,
     `apex_notMem_solidHyperboloid_signNeg`,
     `not_isPosDefOnDomain_upperSolidHyperboloid_gegenbauer_half_two`,
     `not_isStrictlyPosDefOnDomain_upperSolidHyperboloid_param_zero`,
     `not_isStrictlyPosDefOnDomain_cosh_upperSolidHyperboloid`,
     `paperChebyshevWeight_neg_radicand_witness`,
     `solidHyperboloidBranchPlusPlus_one_notMem_evenPolySubmodule`
   - `SolidHyperboloidMeasure.lean`: `paperSolidHyperboloidWeight_zero_not_withDensity`
   - `SolidHyperboloid.lean`: `solidHyperboloid_paperSignKernel_counterexample`,
     `solidHyperboloid_branchPlusPlus_not_reproducing_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv-2204.05696/SolidHyperboloidPDF.lean`,
   `SolidHyperboloidMeasure.lean`, `SolidHyperboloid.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `upperSolidHyperboloidEquiv`, `openUpperSolidHyperboloidEquiv`
   - `isPosDefOnDomain_upperSolidHyperboloid_of_gegenbauerCoeff_nonneg`,
     `isPosDefOnDomain_upperSolidHyperboloid_of_hasSum`
   - `isStrictlyPosDefOnDomain_openUpperSolidHyperboloid_iff`,
     `isStrictlyPosDefOnDomain_upperSolidHyperboloid_one_iff` ($d = 1$),
     `isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff` ($d \ge 2$)
   - `map_coe_solidHyperboloidChebyshevMeasure`
   - `isReproducingKernelOn_solidHyperboloidEvenReprodKernel`,
     `isWeightedReproducingKernelOn_solidHyperboloidEvenReprodKernel`

---

### 8. Conic Surface Squaring Map (Eq. (4.7)), Half-Cone Restriction for Theorem 4.5, and Sign Placement in Eq. (4.8)

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 4.4, Proposition 4.4 (Eq. (4.7)), Theorem 4.5, and
   Eq. (4.8).
2. **Explanation**:
   - **Proposition 4.4 (Eq. (4.7)) on $\mathbb{V}_0^3$**:
     With $\mathrm{sign}(0) = 0$, $\xi(-1, 0, 1) = (0, 0, 0) \notin \mathbb{S}^2$; the inverse
     squaring map $(\xi_1, \xi_2, \xi_3) \mapsto (\xi_2^2 - \xi_1^2, 2\xi_1\xi_2, 1 - \xi_3^2)$ is
     2-to-1 along $\xi_2 = 0$, sending both $(\pm 1, 0, 0) \in \mathbb{S}^2_{2,+}$ to $(-1, 0, 1)$;
     and at smooth points $p = (-3/5, 4/5, 1)$ and $q = (-3/5, -4/5, 1)$ in $\mathbb{V}_0^3$,
     $\cos\mathsf{d}_{\mathbb{V}_0}(p, q) = +3/5$ whereas $\langle \xi(p), \xi(q) \rangle = -3/5 \ne +3/5$
     (squaring drops the sign of
     $\frac{1}{2}(\sqrt{(t+x_1)(s+y_1)} + \mathrm{sign}(x_2 y_2)\sqrt{(t-x_1)(s-y_1)}) = \sqrt{ts}\cos\frac{\theta_1 - \theta_2}{2}$
     when $|\theta_1 - \theta_2| > \pi$).
   - **Theorem 4.5 on the full cone $\mathbb{V}_0^3$**:
     Because $|\cos((\theta_1 - \theta_2)/2)|$ has negative second Fourier mode $-\frac{4}{15} < 0$,
     evaluating $P_2(\cos\mathsf{d}_{\mathbb{V}_0}(p_i, p_j))$ on the 4 interior cone points
     $((1/2, 0), 1/2)$, $((0, 1/2), 1/2)$, $((-1/2, 0), 1/2)$, $((0, -1/2), 1/2)$ with weights
     $(1, -1, 1, -1)$ yields $3 - 3\sqrt{2} < 0$, so $P_2 \notin \Phi(\mathbb{V}_0^3)$ (and likewise
     $\mathsf{P}_1^{+,+} = 5 P_2(\cos\mathsf{d}_{\mathbb{V}_0})$ is not positive
     semidefinite on $\mathbb{V}_0^3$). Adding $\frac{1}{10}\cosh(u)$ yields an even profile with
     $a_{2n} > 0$ for every $n \in \mathbb{N}_0$ that fails both $\Phi(\mathbb{V}_0^3)$ and
     $\mathrm{S}\Phi(\mathbb{V}_0^3)$ (and Theorem 4.5 also writes $\mathrm{S}\Phi(\mathbb{V}^3)$
     in place of $\mathrm{S}\Phi(\mathbb{V}_0^3)$).
   - **Sign placement & reflection indices in Eq. (4.8)**:
     Eq. (4.8) writes $Z_{2n}^{1/2}\bigl(\sqrt{\frac{ts \pm (x_1 y_1 + x_2 y_2)}{2}} \pm \sqrt{1-t}\sqrt{1-s}\bigr)$
     with the first $\pm$ inside the square root rather than outside
     ($\pm \sqrt{\frac{ts + (x_1 y_1 + x_2 y_2)}{2}} \pm \sqrt{1-t}\sqrt{1-s}$). At $n = 1$,
     averaging $(ts + \langle x, y \rangle)/2$ and $(ts - \langle x, y \rangle)/2$ cancels
     $\langle x, y \rangle$, so $Q(x, t) = x_0 \in \mathcal{V}_1(\mathbb{V}_0^3)$ integrates to
     $0 \ne 1 = Q((1, 0), 1)$. In addition, the discussion below Eq. (4.8) writes $Z_n^{1/2}$ in
     place of $Z_{2n}^{1/2}$ and $(\xi_1, \pm \xi_2, \pm \xi_3)$ in place of the synchronous
     reflections $(\pm \xi_1, \pm \xi_2, \pm \xi_3)$ matching $\xi_1 \mapsto -\xi_1,
     \xi_2 \mapsto -\xi_2$ simultaneously.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2204.05696/ConicSurfacePDF.lean`,
   `Papers/arxiv-2204.05696/ConicSurface.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `paperConicLiftVec_notMem_sphere_slit`
   - `sphereToConicSurface_not_injective_on_quadrant`
   - `conicSurface_not_isometry_counterexample`
   - `not_isPosDefOnDomain_conicSurface_legendre_two`
   - `not_isStrictlyPosDefOnDomain_conicSurface_even_infinite`
   - `conicSurface_paperAdditionKernel_counterexample`
   - `not_posSemidef_conicBranchPlusPlus_one`
4. **Sharp amended theorems** (`Papers/arxiv-2204.05696/ConicSurfacePDF.lean`,
   `Papers/arxiv-2204.05696/ConicSurface.lean`, in `namespace Papers.arxiv_2204_05696`):
   - Slit bijection & pairwise distance criterion:
     `conicSurfaceEquivSlitQuadrant`, `inner_conicLiftSphere_eq_cosDist_iff`
   - Isometric bijections & $\Phi$/$\mathrm{S}\Phi$ characterizations on every closed half-cone
     sector $\mathbb{V}_{0,u}^3 = \{(x, t) \in \mathbb{V}_0^3 : \langle x, u \rangle \ge 0\}$
     (mapped onto antipode-free $\mathbb{S}^2_{1,+}$) and $\Phi$ on the full rim $t = 1$:
     `upperHalfConicSurfaceEquiv`, `conicHalfSectorEquiv`,
     `isPosDefOnDomain_conicHalfSector_of_even_hasSum`,
     `isStrictlyPosDefOnDomain_conicHalfSector_even_hasSum_iff`,
     `isPosDefOnDomain_conicRim_of_even`
   - Repaired reproducing kernel on all of $\mathbb{V}_0^3$:
     `syncReflect`, `conicReprodKernel_eq_two_branch`, `conicReprodKernel_comp_sphereTo`,
     `isReproducingKernelOn_conicReprodKernel`, `isWeightedReproducingKernelOn_conicReprodKernel`,
     `posSemidef_conicReprodKernel`

---

### 9. Dimension Hypothesis $d \ge 2$ in Section 4.5, Theorem 4.6, and Radical Exponent in the Simplex Addition Formula

1. **Source location**:
   `main.tex` (`arXiv:2204.05696v3`), Section 4.5, Theorem 4.6 and the simplex addition formula.
2. **Explanation**:
   - **Dimension condition $d \ge 2$ in Theorem 4.6**: Unlike Theorems 2.1, 2.2, 3.1, 3.2,
     4.1, and 4.2, Theorem 4.6 omits $d \ge 2$. At $d = 1$, $(d - 1)/2 = 0$ gives $C_{2n}^0 = 0$ for
     all $n \ge 1$ under the paper's normalization $C_n^\lambda(1) = (2\lambda)_n / n!$, so
     $f(u) = \sum_{n=0}^\infty 2^{-n} C_{2n}^0(u) \equiv 1$ has infinitely many positive $a_{2n}$ yet
     fails $\mathrm{S}\Phi(\mathbb{T}^1)$ on $\mathbb{T}^1 = [0, 1]$. For all $d \ge 2$, by
     contrast, $\mathbb{T}^d \simeq \bar{\mathbb{S}}^d_{1,+}$ is antipode-free even on $\partial\mathbb{T}^d$,
     so Theorem 4.6 holds in full on the closed simplex $\mathbb{T}^d$.
   - **Radical term $\sqrt{1 - |y|^2}$ & sphere-lift reflection**: The simplex addition formula
     writes $\sqrt{1 - |x|}\sqrt{1 - |y|^2}$ in place of $\sqrt{1 - |x|}\sqrt{1 - |y|}$. At
     $d = 2, n = 1$, this expression is asymmetric between $x_0 = (0, 0)$ and $y_0 = (1/2, 0)$
     ($25/8 \ne 5/4$) and thus is not a reproducing kernel of $\mathcal{V}_1(\mathbb{T}^2)$. In the
     reflection remark, coordinate-plane reflection $\varepsilon y$ leaves $\mathbb{T}^d$ when $y_i > 0$ and
     $\varepsilon_i = -1$; the reflections act on the sphere lift $T(y) \in \mathbb{S}^d$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2204.05696/SimplexPDF.lean`,
   `Papers/arxiv-2204.05696/Simplex.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `SimplexPDF.lean`: `not_isStrictlyPosDefOnDomain_unitSimplex_one_param_zero`
   - `Simplex.lean`: `unitSimplex_paperSqTypo_counterexample`, `unitSimplex_coordFlip_notMem`
4. **Sharp amended theorems** (`Papers/arxiv-2204.05696/SimplexPDF.lean`,
   `Papers/arxiv-2204.05696/Simplex.lean`, in `namespace Papers.arxiv_2204_05696`):
   - `SimplexPDF.lean`: `unitSimplexEquivSphereQuadrant`,
     `isPosDefOnDomain_unitSimplex_of_even_hasSum`, `isStrictlyPosDefOnDomain_unitSimplex_iff`,
     `isStrictlyPosDefOnDomain_unitSimplex_even_hasSum_iff`,
     `isStrictlyPosDefOnDomain_cosh_unitSimplex`
   - `Simplex.lean`: `map_coe_unitSimplexChebyshevMeasure`, `unitSimplex_sphereReflection_inner`,
     `unitSimplexReprodKernel_comp_sphereTo`, `isReproducingKernelOn_unitSimplexReprodKernel`,
     `isWeightedReproducingKernelOn_unitSimplexReprodKernel`

## Source & Attribution

- **Title**: *Positive definite functions on a regular domain*
- **Author(s)**: Martin Buhmann, Yuan Xu
- **Copyright**: Copyright © 2024 Martin Buhmann, Yuan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05696 (`arXiv:2204.05696v3`); DOI: https://doi.org/10.1093/imanum/drae074; IMA Journal of Numerical Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Formalized Source**: `main.tex` (`arXiv:2204.05696v3`, Sections 1–4 in full)
- **Root Umbrella**: `Papers/arxiv-2204.05696.lean` (`namespace Papers.arxiv_2204_05696`)
- **Shared `PaperLib` Modules Added**:
  - `PaperLib.Analysis.PositiveDefinite.GegenbauerCoeff`
  - `PaperLib.Analysis.PositiveDefinite.Spherical`
  - `PaperLib.Analysis.OrthogonalPolynomials.GegenbauerAddition`
- **Axioms**: Verified under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

1. **Spherical Positive-Definite Kernels & Gegenbauer Addition Theory (`PaperLib`)**:
   - Proves Schoenberg's (1942) four-way characterization of continuous zonal positive-semidefinite kernels on $\mathbb{S}^d$ ($d \ge 2$), Gasper–Schoenberg uniform convergence of nonnegative Fourier–Gegenbauer series, Chen–Menegatto–Sun's (2003) parity characterization of strictly positive-definite zonal kernels on $\mathbb{S}^d$, antipode-free and single-antipodal nodal strict positivity criteria, and Gegenbauer's addition and product formulas.
2. **Domain Cones $\Phi(\Omega)$, $\mathrm{S}\Phi(\Omega)$ & Sphere Quadrants (`Defs.lean`, `SphereBridges.lean`, `SphereQuadrants.lean`, `QuadrantStrictPosDef.lean`)**:
   - Formalizes nodal interpolation matrices, unique solvability of scattered-data interpolation, Schur product closure, isometric pullback transfers, and measure-theoretic reproducing kernels.
   - Establishes domain-level sphere PDF/SPDF bridges, the Gegenbauer addition formula bridge with $\lambda \le 1/2$ counterexamples (`gegenbauer_addition_pos_lam_counterexample`), the hemisphere reflection identity Eq. (3.1), repaired even-profile necessity on $\bar{\mathbb{S}}^d_{d+1,+}$ alongside an explicit continuous counterexample $f \in \Phi(\bar{\mathbb{S}}^2_{3,+}) \setminus \Phi(\mathbb{S}^2)$, the open-quadrant SPDF characterization ($1 \le k \le d + 1$), and the closed-quadrant trichotomy across $k = 1$, $k = 2$, and $3 \le k \le d + 1$.
3. **Regular Domains & Reflection-Averaged Reproducing Kernels (`UnitBallPDF.lean`, `UnitBall.lean`, `HyperbolicSurface.lean`, `SolidHyperboloidPDF.lean`, `SolidHyperboloidMeasure.lean`, `SolidHyperboloid.lean`, `ConicSurfacePDF.lean`, `ConicSurface.lean`, `SimplexPDF.lean`, `Simplex.lean`)**:
   - Formalizes all five regular domains—the unit ball $\mathbb{B}^d$, hyperbolic surface ${}_\varrho\mathbb{X}_0^{d+1}$, solid hyperboloid ${}_\varrho\mathbb{X}^{d+1}$, conic surface $\mathbb{V}_0^{d+1}$, and solid simplex $\mathbb{T}^d$—together with their distance-preserving sphere-quadrant embeddings, $\Phi$/$\mathrm{S}\Phi$ characterizations, Chebyshev orthogonal polynomial spaces, weighted Lebesgue `withDensity` pushforward correspondences, and reflection-averaged reproducing kernel addition formulas.
   - Identifies nine groups of statement and formula discrepancies in `arXiv:2204.05696v3`—including the $\lambda > 1/2$ domain condition in Eq. (2.7), the solid-hyperboloid dimension/parameter shift ($\mathbb{S}^{d+1}_{d+1,+}$, $\lambda = d/2$ vs $\lambda = (d-1)/2$) and single-branch non-reproduction, the global failure of Proposition 4.4 and Theorem 4.5 on the full cone $\mathbb{V}_0^3$ (repaired via isometric half-cone sector bijections $\mathbb{V}_{0,u}^3 \simeq \mathbb{S}^2_{1,+}$), and weight/sign/radicand discrepancies in the hyperbolic, conic, and simplex formulas—with compiling counterexamples and sharp amended theorems.

## Source-to-Lean Correspondence

All declarations in `Papers/arxiv-2204.05696/` reside in `namespace Papers.arxiv_2204_05696`:

| Paper Item (`arXiv:2204.05696v3`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Def. 1.1), Sec. 2.2–2.3 (Def. 2.3, Eq. (2.8)) | `Defs.lean` | `cosDistMatrix`, `IsPosDefOnDomain`, `IsStrictlyPosDefOnDomain`, `IsStrictlyPosDefOnDomain.existsUnique_interpolation`, `IsReproducingKernelOn`, `IsWeightedReproducingKernelOn`, `orthoBasisKernel` |
| Sec. 2.1 (Thm. 2.1, Thm. 2.2, Eq. (2.5), Eq. (2.7)) | `GegenbauerCoeff.lean`, `Spherical.lean`, `GegenbauerAddition.lean`, `SphereBridges.lean` | `isPosDefOnDomain_sphere_iff`, `isStrictlyPosDefOnDomain_sphere_iff`, `scaledGegenbauerPoly`, `isReproducingKernelOn_scaledGegenbauerPoly_sphere`, `gegenbauerPoly_addition_sphere`, `gegenbauer_addition_pos_lam_counterexample`, `Polynomial.gegenbauerPoly_eval_cos_mul_cos_add` |
| Sec. 3 (Thm. 3.1, Eq. (3.1), Thm. 3.2) | `SphereQuadrants.lean`, `QuadrantStrictPosDef.lean` | `sphereQuadrant`, `integral_toSphere_eq_four_mul_hemisphere_of_even`, `isPosDefOnDomain_upperHemisphere_iff_of_even`, `exists_posDefOnDomain_upperHemisphere_not_sphere`, `isStrictlyPosDefOnDomain_openSphereQuadrant_iff`, `isStrictlyPosDefOnDomain_sphereQuadrant_one_iff`, `isStrictlyPosDefOnDomain_sphereQuadrant_two_iff`, `isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le` |
| Sec. 4.1 (Eq. (4.1), Thm. 4.1, Eq. (4.2)) | `UnitBallPDF.lean`, `UnitBall.lean` | `unitBallEquivUpperHemisphere`, `isPosDefOnDomain_unitBall_iff_of_even`, `isStrictlyPosDefOnDomain_openUnitBall_iff`, `isStrictlyPosDefOnDomain_unitBall_iff`, `map_coe_unitBallChebyshevMeasure`, `isReproducingKernelOn_unitBallReprodKernel`, `isWeightedReproducingKernelOn_unitBallReprodKernel` |
| Sec. 4.2 (Eq. (4.3), Thm. 4.2, Eq. (4.4)) | `HyperbolicSurface.lean` | `upperHyperbolicSurfaceEquivUpperHemisphere`, `isStrictlyPosDefOnDomain_openUpperHyperbolicSurface_iff`, `paperHyperbolicSurfaceWeight_neg_radicand_witness`, `map_fst_hyperbolicSurfaceChebyshevMeasure`, `isReproducingKernelOn_hyperbolicSurfaceEvenReprodKernel`, `hyperbolicSurface_paperSignKernel_counterexample` |
| Sec. 4.3 (Eq. (4.5), Thm. 4.3, Eq. (4.6)) | `SolidHyperboloidPDF.lean`, `SolidHyperboloidMeasure.lean`, `SolidHyperboloid.lean` | `upperSolidHyperboloidEquiv`, `not_isPosDefOnDomain_upperSolidHyperboloid_gegenbauer_half_two`, `isStrictlyPosDefOnDomain_openUpperSolidHyperboloid_iff`, `map_coe_solidHyperboloidChebyshevMeasure`, `paperSolidHyperboloidWeight_zero_not_withDensity`, `isReproducingKernelOn_solidHyperboloidEvenReprodKernel`, `isWeightedReproducingKernelOn_solidHyperboloidEvenReprodKernel`, `solidHyperboloid_branchPlusPlus_not_reproducing_counterexample` |
| Sec. 4.4 (Prop. 4.4, Eq. (4.7), Thm. 4.5, Eq. (4.8)) | `ConicSurfacePDF.lean`, `ConicSurface.lean` | `conicHalfSectorEquiv`, `not_isPosDefOnDomain_conicSurface_legendre_two`, `isStrictlyPosDefOnDomain_conicHalfSector_even_hasSum_iff`, `map_fst_conicChebyshevMeasure`, `conicChebyshevMeasure_eq_withDensity`, `conicSurface_paperAdditionKernel_counterexample`, `not_posSemidef_conicBranchPlusPlus_one`, `isReproducingKernelOn_conicReprodKernel`, `isWeightedReproducingKernelOn_conicReprodKernel` |
| Sec. 4.5 (Thm. 4.6, addition formula) | `SimplexPDF.lean`, `Simplex.lean` | `unitSimplexEquivStdSimplex`, `unitSimplexEquivSphereQuadrant`, `isStrictlyPosDefOnDomain_unitSimplex_even_hasSum_iff`, `map_coe_unitSimplexChebyshevMeasure`, `unitSimplex_paperSqTypo_counterexample`, `isReproducingKernelOn_unitSimplexReprodKernel`, `isWeightedReproducingKernelOn_unitSimplexReprodKernel` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Analysis/PositiveDefinite/GegenbauerCoeff.lean` | 858 |
| `PaperLib/Analysis/PositiveDefinite/Spherical.lean` | 1,379 |
| `PaperLib/Analysis/OrthogonalPolynomials/GegenbauerAddition.lean` | 1,208 |
| `Papers/arxiv-2204.05696.lean` | 167 |
| `Papers/arxiv-2204.05696/Defs.lean` | 999 |
| `Papers/arxiv-2204.05696/SphereQuadrants.lean` | 966 |
| `Papers/arxiv-2204.05696/QuadrantStrictPosDef.lean` | 1,192 |
| `Papers/arxiv-2204.05696/SphereBridges.lean` | 431 |
| `Papers/arxiv-2204.05696/UnitBallPDF.lean` | 587 |
| `Papers/arxiv-2204.05696/UnitBall.lean` | 1,473 |
| `Papers/arxiv-2204.05696/HyperbolicSurface.lean` | 1,276 |
| `Papers/arxiv-2204.05696/SolidHyperboloidPDF.lean` | 1,489 |
| `Papers/arxiv-2204.05696/SolidHyperboloidMeasure.lean` | 681 |
| `Papers/arxiv-2204.05696/SolidHyperboloid.lean` | 1,386 |
| `Papers/arxiv-2204.05696/ConicSurfacePDF.lean` | 1,177 |
| `Papers/arxiv-2204.05696/ConicSurface.lean` | 1,448 |
| `Papers/arxiv-2204.05696/SimplexPDF.lean` | 602 |
| `Papers/arxiv-2204.05696/Simplex.lean` | 1,008 |
