# Formalization of `arXiv:2202.07772` — *Universal properties of the isotropic Laplace operator on homogeneous trees*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, under standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of Joel M. Cohen, Mauro Pagliacci, and Massimo A. Picardello's paper *Universal properties of the isotropic Laplace operator on homogeneous trees* (`main.tex`), exported via `Papers/arxiv_2202_07772.lean` (`Papers.«arxiv_2202_07772»`).

## Formalization Notes

Source audited: `main.tex` (arXiv:2202.07772v2, *Universal properties of the isotropic Laplace operator on homogeneous trees*, by Joel M. Cohen, Mauro Pagliacci, and Massimo A. Picardello). Note that Section 2, Remark 2.1 (`main.tex`, lines 202–205) defines the horospherical index as $\hor(x, \xi) = |x \wedge \xi| - \dist(x, x \wedge \xi) = 2|x \wedge \xi| - |x|$, which matches `SimpleGraph.IsTree.horIndex` and `SimpleGraph.IsTree.horIndex_eq_sub_dist` directly. The four substantive formalization adjustments and repairs relative to `main.tex` are documented below.

---

### Note 1 — Spurious Alternating Sign $(-1)^r$ in $(P - \lambda I) K^{(r)}$ and the Right Inverse

1. **Exact source location**:
   `main.tex` (v2):
   - Section 2(i), Eq. (2.5), lines 285–287:
     $$(P - \lambda \mathbb{I}) K^{(r)}(x, \xi \mid \lambda) = (-1)^r r\, K^{(r-1)}(x, \xi \mid \lambda).$$
   - Section 3, Proof of Corollary 3.1, Eq. (3.1), lines 393–395:
     $$\sum_{r=0}^{n} \mathbf{K}_\lambda^{(r)}(\sigma_r) = (P - \lambda \mathbb{I}) \sum_{r=0}^{n} (-1)^{r+1} \frac{1}{r+1} \mathbf{K}_\lambda^{(r+1)}(\sigma_r).$$
   - Section 3, Proof of Proposition 3.6 (lines 488–490) and the construction of $f_h$ preceding Lemma 3.7 (lines 506–509): propagate the alternating factors $(-1)^r$ and $(-1)^{r+1}$.

2. **Mathematical explanation and counterexample**:
   Differentiating the eigenvalue identity $(P - \lambda \mathbb{I}) K(x, \xi \mid \lambda) = 0$ with respect to $\lambda$ $r$ times via the Leibniz rule for the product $(\lambda \mapsto P - \lambda \mathbb{I}) \cdot (\lambda \mapsto K(x, \xi \mid \lambda))$ gives
   $$
   0 = \frac{d^r}{d\lambda^r}\bigl[(P - \lambda \mathbb{I}) K(\cdot, \xi \mid \lambda)\bigr] = (P - \lambda \mathbb{I}) K^{(r)}(\cdot, \xi \mid \lambda) - r K^{(r-1)}(\cdot, \xi \mid \lambda),
   $$
   because $\frac{d}{d\lambda}(P - \lambda \mathbb{I}) = -\mathbb{I}$ and all higher derivatives of $P - \lambda \mathbb{I}$ vanish. Hence
   $$
   (P - \lambda \mathbb{I}) K^{(r)}(\cdot, \xi \mid \lambda) = + r\, K^{(r-1)}(\cdot, \xi \mid \lambda)
   $$
   with a positive sign $+r$ for **every** $r \ge 1$, **never** $(-1)^r r$.
   For example, at $r = 1$ and $x = o$: since $K(o, \xi \mid \lambda) \equiv 1$ for all $\lambda$, we have $K^{(0)}(o, \xi \mid \lambda) = 1$ and $K^{(1)}(o, \xi \mid \lambda) = 0$. On the $(q+1)$-regular tree, differentiating $P K(o, \xi \mid \lambda) = \lambda K(o, \xi \mid \lambda) = \lambda$ at $o$ gives $((P - \lambda \mathbb{I}) K^{(1)}(\cdot, \xi \mid \lambda))(o) = +1$, whereas $(-1)^1 \cdot 1 \cdot K^{(0)}(o, \xi \mid \lambda) = -1$. Correspondingly, the right inverse of $P - \lambda \mathbb{I}$ on $\sum_{r=0}^n \mathbf{K}_\lambda^{(r)}(\sigma_r)$ is $\sum_{r=0}^n \frac{1}{r+1} \mathbf{K}_\lambda^{(r+1)}(\sigma_r)$ without $(-1)^{r+1}$.

3. **Compiling Lean counterexample**:
   - `Papers/arxiv_2202_07772/SpectralKernel.lean`: `Papers.«arxiv_2202_07772».kernelDerivPow_step_ne_alternating_sign` proves that the literal alternating-sign claim fails for `kernelDerivPow` at `r = 1`, `h = 0`.
   - `Papers/arxiv_2202_07772/Polyharmonic.lean`: `Papers.«arxiv_2202_07772».transitionSub_poissonKernelDeriv_one_ne_neg` proves on every $(q+1)$-regular tree (`2 ≤ q`) that
     `((isotropicTransition G q - lam • LinearMap.id) (fun y ↦ poissonKernelDeriv hG q 1 o y ξ lam)) o ≠ (-1 : ℂ) ^ 1 * 1 * poissonKernelDeriv hG q 0 o o ξ lam`.

4. **Sharp amended definition and theorems**:
   - `Papers/arxiv_2202_07772/SpectralKernel.lean`: `Papers.«arxiv_2202_07772».kernelDerivPow_step` proves the exact identity with `+ (r + 1)`.
   - `Papers/arxiv_2202_07772/Polyharmonic.lean`: `Papers.«arxiv_2202_07772».transitionSub_poissonKernelDeriv` proves $(P - \lambda \mathbb{I}) K^{(r+1)}(\cdot, \xi \mid \lambda) = (r + 1) K^{(r)}(\cdot, \xi \mid \lambda)$, `Papers.«arxiv_2202_07772».transitionSub_poissonTransformDist` proves the distributional intertwining, `Papers.«arxiv_2202_07772».surjective_transitionSub_polyharmonicSubmodule` and `Papers.«arxiv_2202_07772».surjective_laplacianSub_polyharmonicSubmodule` prove Corollary 3.1 without the spurious alternating sign, and `Papers/arxiv_2202_07772/MainTheorems.lean` proves `Papers.«arxiv_2202_07772».transitionSubOp_transitionSubRightInv` using $(R_{\mathrm{inv}} \sigma)_{j+1} = (j+1)^{-1} \sigma_j$.

---

### Note 2 — Equality vs Strict Inequality in Corollary 2.2(ii)

1. **Exact source location**:
   `main.tex` (v2), Section 2, Corollary 2.2(ii), Eq. (2.11), lines 349–351:
   $$\max_{\xi\in \partial T} |K^{(r)}(x,\xi\mid \lambda)| = q^{|x|\mathrm{Re}\, z}\, \mathcal{A}(\lambda)\, \biggl( \sum_{k=1}^r |x|^{2k} \biggr)^\frac{1}{2}.$$

2. **Mathematical explanation and counterexample**:
   The proof (lines 358–364) derives Eq. (2.11) from Eq. (2.8) ($K^{(r)}(x, \xi \mid \lambda) = K(x, \xi \mid \lambda) \sum_{k=1}^r \hor(x, \xi)^k a_{k,r}(\lambda)$), Eq. (2.1), and Eq. (2.2) by applying Cauchy–Schwarz to $\sum_{k=1}^r \hor(x, \xi)^k a_{k,r}(\lambda)$ and bounding the $\ell^2$ column norm $\|a_{\cdot, r}(\lambda)\|_2 \le \|A_{n-1}(\lambda)\|_{\mathrm{op}}$. This yields an upper bound $\le$, not an equality $=$.
   Concretely, at $q = 2$, $\lambda = 2$ (where $\zeta(2) = 3 + \sqrt{7} > \sqrt{2}$), $r = 2$, $n = 3$, and any vertex $x$ with $|x| = 1$, we have $a_{1,2}(2) < 0 < a_{2,2}(2)$ (since $(\zeta'/\zeta)'(2) < 0$ while $(\zeta'/\zeta)(2)^2 > 0$) and $|a_{1,2}(2)| \neq |a_{2,2}(2)|$. For $\hor(x, \xi) = +1$, opposite signs give $|a_{1,2}(2) + a_{2,2}(2)| < (|a_{1,2}(2)|^2 + |a_{2,2}(2)|^2)^{1/2} \sqrt{2}$, while for $\hor(x, \xi) = -1$ the factor $|K(x, \xi \mid 2)| = \zeta(2)^{-1} < \zeta(2) = 2^{|x|\mathrm{Re}(z)}$ is strictly smaller. Thus for every $\xi \in \partial T$,
   $$
   |K^{(2)}(x, \xi \mid 2)| < 2^{|x|\mathrm{Re}(z)} \|A_2(2)\|_{\mathrm{op}} \biggl(\sum_{k=1}^2 |x|^{2k}\biggr)^{1/2},
   $$
   so $\max_{\xi \in \partial T} |K^{(2)}(x, \xi \mid 2)| < 2^{|x|\mathrm{Re}(z)} \|A_2(2)\|_{\mathrm{op}} (\sum_{k=1}^2 |x|^{2k})^{1/2}$ strictly.

3. **Compiling Lean counterexample**:
   - `Papers/arxiv_2202_07772/SpectralKernel.lean`: `Papers.«arxiv_2202_07772».norm_kernelDerivPow_strict_lt_cauchy_schwarz_two` proves strict inequality `‖kernelDerivPow 2 2 1 2‖ < ‖outerRoot 2 2‖ * Real.sqrt (‖kernelCoeff 2 1 2 2‖ ^ 2 + ‖kernelCoeff 2 2 2 2‖ ^ 2) * Real.sqrt 2`.
   - `Papers/arxiv_2202_07772/Polyharmonic.lean`: `Papers.«arxiv_2202_07772».exists_norm_poissonKernelDeriv_strict_lt` constructs a vertex `x` at distance `1` from `o` on any `3`-regular tree (`q = 2`) where for every `ξ : hG.GeodesicRay o`,
     `‖poissonKernelDeriv hG 2 2 o x ξ 2‖ < (2 : ℝ) ^ ((G.vertexLength o x : ℝ) * z.re) * ‖(kernelCoeffMatrix 2 3 2).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (∑ k ∈ Finset.Icc 1 2, (G.vertexLength o x : ℝ) ^ (2 * k))`.

4. **Sharp amended definition and theorems**:
   - `Papers/arxiv_2202_07772/Polyharmonic.lean`: `Papers.«arxiv_2202_07772».norm_poissonKernelDeriv_le` proves the sharp upper bound `≤` for all `1 ≤ r < n`, all vertices `x : V`, all `ξ : hG.GeodesicRay o`, and all `lam = eigenvalueMap q z` with `1 / 2 < z.re`.

---

### Note 3 — Unscaled Norm Convergence to Imply Pointwise Convergence at $\lambda = 1$

1. **Exact source location**:
   `main.tex` (v2), Section 3:
   - Definition 3.2, Eq. (3.2), lines 403–409:
     $$\vertiii{f} = \sum_{j=0}^{m} j!\, \|\sigma_j\|.$$
   - Eq. (3.3) (lines 414–420) and Proposition 3.3 (lines 426–461):
     > Every Cauchy sequence in the norm of Eq. (3.2) has a pointwise limit.
     with lines 419–420 claiming that $C_m(x, \lambda) = \mathcal{A}(\lambda)\, q^{|x|\mathrm{Re}\,z} \sqrt{m}\, |x|^m$ satisfies $C_m(x, \lambda) \le C(x, \lambda)\, m!$ for a constant $C(x, \lambda)$ independent of $m$.

2. **Mathematical explanation and counterexample**:
   In Corollary 2.2(ii), $\mathcal{A}(\lambda) = \|A_m(\lambda)\|$ depends on the order $m$ and grows like $1 / \mathrm{dist}(\lambda, \spec(P))^m$. Specifically, $K(x, \xi \mid \lambda) = \zeta(\lambda)^{\hor(x, \xi)}$ is analytic on $\mathbb{C} \setminus [-\rho, \rho]$ with square-root algebraic branch points at $\pm \rho = \pm \frac{2\sqrt{q}}{q+1}$. By Cauchy's formula and analytic continuation, the Taylor series
   $$
   \sum_{j=0}^\infty \frac{r_0^j}{j!} K^{(j)}(x, \xi \mid \lambda)
   $$
   has radius of convergence at most $\mathrm{dist}(\lambda, \{-\rho, \rho\})$ (`branchDist q lam`) for $\hor(x, \xi) = 1$, and **diverges** whenever $r_0 > \mathrm{dist}(\lambda, \{-\rho, \rho\})$.
   For $q \ge 2$ at the harmonic eigenvalue $\lambda = 1$, we have $\rho = \frac{2\sqrt{q}}{q+1} < 1$, so $\mathrm{dist}(1, \{-\rho, \rho\}) = 1 - \rho = \frac{(\sqrt{q}-1)^2}{q+1} < 1$ (e.g., for $q = 2$, $1 - \frac{2\sqrt{2}}{3} \approx 0.057 < 1$). Choosing any $r_0 \in (1 - \rho, 1)$, the finite-order sequence
   $$
   f_N(x) = \sum_{j=0}^{N-1} \frac{r_0^j}{j!} K^{(j)}(x, \xi_0 \mid 1) = \sum_{j=0}^{N-1} \mathbf{K}_1^{(j)}\!\left(\frac{r_0^j}{j!}\delta_{\xi_0}\right)(x)
   $$
   has $\vertiii{f_M - f_N} = \sum_{j=N}^{M-1} r_0^j \to 0$ (hence is Cauchy in the unscaled norm $R = 1$), yet at any neighbor $x_0 = \xi_0(1)$ with $\hor(x_0, \xi_0) = 1$, $f_N(x_0)$ is the $N$-th partial sum of a Taylor series evaluated outside its disk of convergence and **fails to converge** in $\mathbb{C}$.
   Introducing a scale radius $0 < R < \mathrm{dist}(\lambda, [-\rho, \rho])$ in the weighted norm
   $$
   \vertiii{\sigma}_R = \sum_{j=0}^\infty j!\, R^{-j} \|\sigma_j\|
   $$
   makes $R^{-1}$ beat the Cauchy growth $M^j r_1^{-j}$ for $R < r_1 < \mathrm{dist}(\lambda, [-\rho, \rho])$, restoring pointwise convergence of $\sum_{j=0}^\infty \mathbf{K}_\lambda^{(j)}(\sigma_j)(x)$ (and also leaving the unscaled norm $R = 1$ valid whenever $1 \le \mathrm{dist}(\lambda, [-\rho, \rho])$). Note that on $\ell^1_R$, $P - \lambda \mathbb{I}$ acts with operator norm $\le R$ (hence $\le 1$ whenever $R \le 1$, so Proposition 4.2 holds for all $0 < R \le 1$), while surjectivity and Theorem 4.3 hold for every $0 < R < \mathrm{dist}(\lambda, [-\rho, \rho])$.

3. **Compiling Lean counterexample**:
   - `Papers/arxiv_2202_07772/SpectralKernel.lean`: `Papers.«arxiv_2202_07772».branchDist_one_lt_one` proves `branchDist q 1 < 1` for every `2 ≤ q`, `Papers.«arxiv_2202_07772».not_summable_kernelDerivPow_of_branchDist_lt` proves divergence of $\sum_j \frac{r_0^j}{j!} K^{(j)}(\cdot, \xi \mid \lambda)$ whenever `branchDist q lam < r₀`, and `Papers.«arxiv_2202_07772».not_tendsto_partialSums_kernelDerivPow_of_branchDist_lt` proves non-convergence of the partial sums.
   - `Papers/arxiv_2202_07772/FunctionSpace.lean`: `Papers.«arxiv_2202_07772».exists_cauchySeq_polyharmonic_no_pointwise_limit` and `Papers.«arxiv_2202_07772».exists_cauchySeq_polyharmonic_no_pointwise_limit_at_one` construct, for any `(q+1)`-regular tree (`2 ≤ q`), an explicit Cauchy sequence of finitely supported polyharmonic functions in the unscaled norm ($R = 1$) whose evaluation at `x₀ = ξ₀ 1` has no limit in `ℂ`.

4. **Sharp amended definition and theorems**:
   - `Papers/arxiv_2202_07772/WeightedSpace.lean`: `Papers.«arxiv_2202_07772».WeightedSeqSpace E R` with norm $\sum_{j=0}^\infty j!\, R^{-j} \|\sigma_j\|$.
   - `Papers/arxiv_2202_07772/FunctionSpace.lean`: `Papers.«arxiv_2202_07772».cauchySeq_evalPoissonSeries_of_lt_specDist` proves pointwise convergence for every $0 < R < \mathrm{specDist}\, q\, \lambda$; `Papers.«arxiv_2202_07772».cauchySeq_evalPoissonSeries_one` recovers the unscaled $R = 1$ case under the sharp condition `1 ≤ specDist q lam`; `Papers.«arxiv_2202_07772».PolyharmonicBanachSpace` realizes $Y_{\lambda, R}(E)$ as a genuine Banach space of functions $V \to \mathbb{C}$.

---

### Note 4 — Non-Separability of the Full Space of Complex Borel Measures in Theorem 4.3

1. **Exact source location**:
   `main.tex` (v2), Section 4, Theorem 4.3, lines 549–551 (and proof lines 553–559):
   > Let $\lambda \notin \spec(P)$. Then $U = e^{t(P - \lambda \mathbb{I})} = e^{t(\Delta - \gamma \mathbb{I})}$ is hypercyclic on $Y_\lambda$ for every $t \neq 0$.

   with the proof relying on Theorem 1 of Herzog–Schmoeger (`[HS]`):
   > Then it follows from `[HS]` (Theorem 1) that $\psi(U)$ is hypercyclic if $\psi$ is a non-constant function analytic in a neighborhood of $\sigma$ with $|\psi(0)| = 1$ and $0 \notin \psi(\sigma)$.

2. **Mathematical explanation and counterexample**:
   Herzog–Schmoeger's theorem (and the underlying Godefroy–Shapiro eigenvector-span criterion) **requires the Banach space to be separable**: no non-separable Banach space admits any hypercyclic operator, because the orbit $\{U^n x : n \in \mathbb{N}\}$ of any vector is countable and hence cannot be dense in a non-separable space.
   On a $(q+1)$-regular tree with $q \ge 2$, the boundary $\partial T \cong \{0,\dots,q\} \times \{0,\dots,q-1\}^\mathbb{N}$ is uncountable. If the coefficient space $E$ is taken to be the **full** Banach space of complex Borel measures $M(\partial T)$ equipped with the total-variation norm (as written in Section 3, Proof of Proposition 3.3, line 442: "the sequence $n \mapsto \sigma_k^{(n)}$ is a Cauchy sequence in the space of measures", with $\|\sigma_j\|$ the total-variation measure norm), then distinct Dirac masses satisfy $\|\delta_\xi - \delta_\eta\| = 2$ for all $\xi \neq \eta \in \partial T$. This yields an uncountable $2$-separated family $\{K(\cdot, \xi \mid \lambda) : \xi \in \partial T\}$ inside $Y_{\lambda, R}(M(\partial T))$, so $Y_{\lambda, R}(M(\partial T))$ is **non-separable** and **no** continuous linear operator on it (in particular not $e^{t(P - \lambda \mathbb{I})}$) is hypercyclic!
   Topological mixing (`IsTopologicallyMixing`) **does** still hold via Godefroy–Shapiro without separability, while genuine hypercyclicity (`IsHypercyclic`) is restored as soon as $E$ is a **separable** closed subspace of $M(\partial T)$, canonically $L^1(\partial T, \nu_o)$ embedded into $M(\partial T)$ via $f \mapsto f\, d\nu_o$ (whose image has total-variation norm $\|f\, d\nu_o\|_{\mathrm{TV}} = \|f\|_{L^1(\nu_o)}$).

3. **Compiling Lean counterexample**:
   - `PaperLib/Combinatorics/SimpleGraph/TreeBoundary.lean`: `SimpleGraph.IsTree.not_countable_geodesicRay` proves uncountability of `hG.GeodesicRay o` for `2 ≤ q`.
   - `Papers/arxiv_2202_07772/WeightedSpace.lean`: `Papers.«arxiv_2202_07772».norm_diracMeasure_sub_of_ne` proves `‖diracMeasure ξ 1 - diracMeasure η 1‖ = 2` for `ξ ≠ η`, and `Papers.«arxiv_2202_07772».not_separableSpace_complexMeasureBanach_geodesicRay` proves `¬ SeparableSpace (ComplexMeasureBanach (hG.GeodesicRay o))`.
   - `Papers/arxiv_2202_07772/MainTheorems.lean`:
     - `Papers.«arxiv_2202_07772».not_separableSpace_fullMeasureSpace` proves non-separability of `PolyharmonicBanachSpace` over `ComplexMeasureBanach (hG.GeodesicRay o)`.
     - `Papers.«arxiv_2202_07772».dist_poissonKernel_fullMeasureSpace_of_ne` proves `dist` of any two distinct Poisson kernels is `2`.
     - `Papers.«arxiv_2202_07772».not_isHypercyclic_any_fullMeasureSpace` and `Papers.«arxiv_2202_07772».not_isHypercyclic_exp_fullMeasureSpace` prove that **no** continuous linear operator (and in particular not `NormedSpace.exp (t • transitionSubOp)`) is hypercyclic on $Y_{\lambda, R}(M(\partial T))$.

4. **Sharp amended definition and theorems**:
   - `Papers/arxiv_2202_07772/FunctionSpace.lean`: `Papers.«arxiv_2202_07772».PolyharmonicLpOneSpace` instantiates `PolyharmonicBanachSpace` with $E = L^1(\partial T, \nu_o)$ isometrically embedded via `boundaryUniformLpOneToComplexMeasure`.
   - `Papers/arxiv_2202_07772/MainTheorems.lean`:
     - `Papers.«arxiv_2202_07772».isTopologicallyMixing_exp_transitionSubOp` proves topological mixing for **all** complex Banach spaces $E$ (`[CompleteSpace E]`).
     - `Papers.«arxiv_2202_07772».isHypercyclic_exp_transitionSubOp` proves hypercyclicity for **every separable** complex Banach space $E$ (`[CompleteSpace E] [TopologicalSpace.SeparableSpace E]`).
     - `Papers.«arxiv_2202_07772».isHypercyclic_exp_transitionSubOp_lpOne` and `Papers.«arxiv_2202_07772».regularTree_polyharmonic_hypercyclicity` establish genuine hypercyclicity (and non-hypercyclicity of $P - \lambda \mathbb{I}$ for $R \le 1$) on `PolyharmonicLpOneSpace` and explicitly on `SimpleGraph.regularTreeGraph (q + 1)`.

## Source & Attribution

- **Title**: *Universal properties of the isotropic Laplace operator on homogeneous trees*
- **Author(s)**: Joel M. Cohen, Mauro Pagliacci, Massimo A Picardello
- **Source**: [https://arxiv.org/abs/2202.07772](https://arxiv.org/abs/2202.07772) (latest arXiv record: [`arXiv:2202.07772v2`](https://arxiv.org/abs/2202.07772v2), 2022-03-24); DOI: [10.1016/j.aim.2022.108311](https://doi.org/10.1016/j.aim.2022.108311)
- **Copyright**: Copyright © 2022 Joel M. Cohen, Mauro Pagliacci, Massimo A Picardello (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2202_07772.lean` and `Papers/arxiv_2202_07772/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Architecture & Module Layout

### Layer 3 — Reusable `PaperLib` Infrastructure

| Module | Scope |
|:--- |:--- |
| `PaperLib/Combinatorics/SimpleGraph/TreeBoundary.lean` | Profinite geodesic-ray boundary `GeodesicRay`, clopen sectors `boundarySector`, Borel generation, horospherical index `horIndex`, Cantor-product homeomorphism `cantorHomeomorph`, uncountability for `2 ≤ q`, uniform boundary measure `boundaryUniformMeasure`, and separability of $L^p(\partial T, \nu_o)$ (`PaperLib/Combinatorics/SimpleGraph`). |
| `PaperLib/MeasureTheory/VectorMeasure/BoundedVariation.lean` | Total-variation Banach completeness of bounded-variation vector measures (`VectorMeasure.boundedVariationSubmodule`) (`PaperLib/MeasureTheory/VectorMeasure`). |
| `PaperLib/Dynamics/LinearDynamics/Chaos/GodefroyShapiro.lean` | Hypercyclicity obstructions (separability and zero orbits), Godefroy–Shapiro eigenvector-span criterion, Herzog–Schmoeger exponential hypercyclicity, and $\ell^1 / \ell^\infty$ witnesses (`PaperLib/Dynamics/LinearDynamics`). |
| `PaperLib/Probability/ContactProcessPhaseTransition/RegularTree.lean` | Canonical $(q+1)$-regular tree `SimpleGraph.regularTreeGraph (q + 1)` rooted at `SimpleGraph.regularTreeRoot (q + 1)` used for non-vacuity realization. |

### Layer 4 — Paper Formalization (`Papers/arxiv_2202_07772/`)

| File | Scope & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2202_07772/SpectralKernel.lean` | Spectral radius $\rho = 2\sqrt{q}/(q+1)$, $\ell^2$ spectrum $[-\rho, \rho]$, two-to-one eigenvalue map $\gamma(z)$, outer root $\zeta(\lambda)$, iterated $\lambda$-derivatives `kernelDerivPow`, upper-triangular Bell-type matrix `kernelCoeffMatrix`, Cauchy derivative bounds, and branch-point divergence witnesses (Remark 2.1, Eq. (2.3), Eq. (2.5), Eq. (2.7)–(2.8), Eq. (2.11)). |
| `Papers/arxiv_2202_07772/Polyharmonic.lean` | Isotropic transition operator $P$, Laplacian $\Delta = P - \mathbb{I}$, generalized Poisson transforms `poissonTransformDist` and `poissonTransformMeasure`, order-$n$ representation & uniqueness (Eq. (2.6)), horospherical polynomial expansion, Corollary 2.2 bounds, Corollary 3.1 surjectivity on $\mathcal{H}_\lambda$, `horIndex` orientation check, and Notes #1–#2 counterexamples. |
| `Papers/arxiv_2202_07772/WeightedSpace.lean` | Total-variation Banach space `ComplexMeasureBanach`, isometric embedding `lpOneToComplexMeasure`, non-separability on `GeodesicRay`, weighted factorial space `WeightedSeqSpace E R`, backward shift `weightedShift` and right inverse `weightedRightInv`, and abstract hypercyclicity dichotomy. |
| `Papers/arxiv_2202_07772/FunctionSpace.lean` | Absolute summability and continuity of `evalPoissonSeries`, Cauchy pointwise convergence for $0 < R < \mathrm{specDist}\,q\,\lambda$ and $(R = 1, 1 \le \mathrm{specDist}\,q\,\lambda)$, Note #3 witness at $\lambda = 1$, injectivity of $\Phi$, faithful Banach function space `PolyharmonicBanachSpace` ($Y_{\lambda, R}(E)$), density of $\mathcal{H}_\lambda$, and canonical separable space `PolyharmonicLpOneSpace`. |
| `Papers/arxiv_2202_07772/MainTheorems.lean` | Restricted operator `transitionSubOp`, norm bound $\le R$, right inverse `transitionSubRightInv`, surjectivity (Lemma 3.7), non-hypercyclicity of $P - \lambda \mathbb{I}$ for $0 < R \le 1$, topological mixing & hypercyclicity of $\exp(t(P - \lambda \mathbb{I}))$ (Theorem 4.3), Note #4 non-separability proof on full Borel measures, and `SimpleGraph.regularTreeGraph (q + 1)` realization. |
| `## Formalization Notes` | 4 formalization notes with compiling Lean counterexamples (spurious $(-1)^r$ sign in Eq. (2.5)/Eq. (3.1), `=` vs `<` in Cor. 2.2(ii), unscaled norm $R = 1$ divergence at $\lambda = 1$, and non-separability of full complex Borel measures in Thm. 4.3). |

## Verification

```bash
lake build
lake exe runLinter --no-build
```
