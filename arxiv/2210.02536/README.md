# Formalization of *An hybrid deterministic-stochastic iterative procedure to solve the heat equation* (`arXiv:2210.02536v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of Fouad Maouche's paper *An hybrid deterministic-stochastic iterative procedure to solve the heat equation* (`arXiv:2210.02536v1`, compiled source `articlef.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Fouad Maouche, *An hybrid deterministic-stochastic iterative procedure to solve the heat equation* (`arXiv:2210.02536v1`, compiled source `articlef.tex`).

### 1. Convergence Rate Exponent in Corollary 1 (Eq. (23), Lines 628–632 and 655–660)

- **Source statement (`articlef.tex`, Corollary 1, Eq. (23), line 630)**:
  Under the hypotheses of Theorem 1, the paper states:
  $$\|X_{(k+1)} - X_{(ex)}\| = O(k^{-2p}), \quad p > \frac{1}{2},$$
  arguing on lines 655–660 that setting $A = \varepsilon k^{2p}$ (i.e., substituting $\varepsilon_k = A k^{-2p}$) into the exponential tail series (Eq. (24)) yields $\sum_{k=1}^{+\infty} \mathbb{P}(\|X_{(k+1)} - X_{(ex)}\| > A k^{-2p}) < +\infty$.
- **Note**:
  In Theorem 1 (Eq. (15), line 511), the exponential tail bound is
  $$\mathbb{P}\bigl(\|X_{(k+1)} - X_{(ex)}\| > \varepsilon\bigr) \le 2 \exp\left(-\frac{(k+1)^{2p}\varepsilon^2}{\alpha}\right).$$
  When $\varepsilon$ is allowed to depend on $k$ as $\varepsilon_k = A k^{-r}$, the exponent becomes
  $$\frac{(k+1)^{2p} \varepsilon_k^2}{\alpha} = \frac{A^2}{\alpha} \frac{(k+1)^{2p}}{k^{2r}} \sim \frac{A^2}{\alpha} k^{2(p - r)}.$$
  For $r = 2p$ and $p > 1/2$, we have $2(p - r) = -2p < 0$, so the exponent tends to $0$ rather than $+\infty$, and the upper-bound series $\sum_{k=1}^\infty 2 \exp(-(k+1)^{2p} A^2 k^{-4p} / \alpha)$ diverges. In fact, the conclusion $\|X_{(k+1)} - X_{(ex)}\| = O(k^{-2p'})$ fails for **every** $p' > 1/2$ even in one dimension with symmetric bounded i.i.d. noise, where the central limit / law-of-the-iterated-logarithm fluctuation scale is $\Theta(k^{-1/2})$ and strictly slower than $O(k^{-2p'})$.
- **Compiling Counterexample (`Papers/arxiv_2210_02536/ErrataCounterexamples.lean`)**:
  `corollaryOne_vcon_literal_rate_counterexample` constructs $H = \mathbb{R}$, $A = \mathrm{Id}_{\mathbb{R}}$ (spectrum $\{1\}$, so $\inf \mathrm{Re}\,\sigma(A) = 1 > 0$ and Lemma 1 holds with $\gamma = 1$, $p = 1 > 1/2$), $\mathrm{rhs} = 0$, $X_{(ex)} = 0$, $X_{(1)} = 0$, and i.i.d. (`iIndepFun` and `IdentDistrib`) symmetric Rademacher noise $\xi_{(k)} \in \{-1, +1\}$ ($b = 2$). Then $X_{(k+1)} = k^{-1} \sum_{i=1}^k \xi_{(i)}$, and at every odd step $k = 2m + 1$ the integer sum $\sum_{i=1}^{2m+1} \xi_{(i)}(\omega)$ is odd and hence nonzero, so
  $$|X_{(2m+2)}(\omega) - X_{(ex)}| \ge \frac{1}{2m + 1} \qquad \text{for every } \omega \in \Omega.$$
  Consequently, for **every** $p' > 1/2$, $\|X_{(k+1)}(\omega) - X_{(ex)}\| = O(k^{-2p'})$ fails for every $\omega \in \Omega$, and $\sum_{k=1}^\infty \mathbb{P}(\|X_{(k+1)} - X_{(ex)}\| > A_0 k^{-2p'}) = +\infty$ for every $A_0 > 0$.
- **Formalized Repair (`Papers/arxiv_2210_02536/Convergence.lean`)**:
  Taking $\varepsilon_k = A_0 (k + 1)^{-r}$ with **$0 < r < p$** gives $2(p - r) > 0$, making the tail probabilities $\mathbb{P}(\|X_{(k+1)} - X_{(ex)}\| > A_0 (k + 1)^{-r})$ summable for every $A_0 > 0$ and yielding $\|X_{(k+1)} - X_{(ex)}\| = O(k^{-r})$ almost surely for every $0 < r < p$ (`robbinsMonro_polynomial_rate`).

### 2. Exponent Restriction in Lemma 2 (Eq. (11), Lines 416–483)

- **Source proof (`articlef.tex`, Lemma 2, lines 442–482)**:
  The proof bounds $\sum_{i=1}^k \left\|\prod_{j=i+1}^k (I - j^{-1} A_{m+1}) i^{-1}\right\|^2 \le \frac{\gamma^2}{(k+1)^{2p}} \sum_{i=1}^k \frac{(i+1)^{2p}}{i^2}$ and estimates the right-hand side by $C \gamma^2 / (k + 1)^{2p}$ for a constant $C$ independent of $k$.
- **Formalization note (`Papers/arxiv_2210_02536/PreliminaryDecay.lean`)**:
  The partial sums $\sum_{i=1}^k \frac{(i+1)^{2p}}{i^2}$ are uniformly bounded in $k$ precisely when $2 - 2p > 1$, i.e., $0 < p < 1/2$ (for $p > 1/2$, the partial sum grows as $\Theta(k^{2p-1})$). Because $(i + 1)/(k + 1) \in (0, 1]$ for all $1 \le i \le k$, lowering any exponent $p_0 > 0$ from Lemma 1 (Eq. (7)) to $p = \min(p_0, 1/4) \in (0, 1/2)$ preserves Lemma 1 while ensuring $\sum_{i=1}^\infty \frac{(i+1)^{2p}}{i^2} < \infty$. Thus the existential statement of Lemma 2 (Eq. (11)) holds unconditionally as stated (`sum_eulerProduct_div_sq_le`).

### 3. Tacit Zero-Mean Noise and Tail Constant in Theorem 1 (Eq. (15), Lines 320–339 and 505–541)

- **Source statement (`articlef.tex`, Section 1, lines 325–339; Theorem 1, lines 505–519)**:
  The paper assumes $(\xi_{(k)})$ are bounded i.i.d. random variables without explicitly writing $\mathbb{E}[\xi_{(k)}] = 0$, and in Theorem 1's proof (lines 538–541) writes $\exists \varepsilon > 0$ for the deterministic initial-error bound $\| \prod_{i=1}^k (I - i^{-1} A)(X_{(1)} - X_{(ex)}) \| \le \varepsilon / 2$.
- **Formalization note (`Papers/arxiv_2210_02536/Convergence.lean`)**:
  Zero-mean noise is mathematically necessary (constant noise $\xi_{(k)} \equiv c \neq 0$ shifts the limit to $X_{(ex)} + A^{-1} c$) and required by the Pinelis–Hoeffding inequality (`articlef.tex`, lines 581–593), so `robbinsMonro_tail_bound` and its corollaries make $\mathbb{E}[\xi_{(k)}] = 0$ explicit (`∀ k, ∫ ω, ξ k ω ∂P = 0`). No separability hypothesis is imposed on the real Hilbert space $H$: strong measurability (`AEStronglyMeasurable`) already confines each finite partial sum almost surely to a separable closed subspace. The formalization also weakens strict boundedness $\|\xi_{(k)}\| < b$ (`articlef.tex`, line 333) to $\|\xi_{(k)}\| \le b$ a.s., allows a random bounded initial error $\|X_{(1)} - X_{(ex)}\| \le R$ a.s., and sets $\alpha = \max\bigl(8 C (\gamma b)^2,\; 4^{p+1} C_1^2 R^2 / \ln 2\bigr) + 1$ so Eq. (15) holds for **all** $\varepsilon > 0$ and **all** $k \ge 1$.

### 4. Minor Source Notation and Counter Adjustments (`articlef.tex`, Lines 279, 300, 346, and 505)

- **Boundary vector entry (`articlef.tex`, line 279)**: $w_m$ prints its final component as $a_{N,m}$ instead of $a u_{N,m}$; `crankNicolsonBoundaryRHS` uses $a u_{N,m}$.
- **Initial iterate index (`articlef.tex`, lines 300 and 346)**: Eq. (4) lists $X_{(0)} \in \mathbb{R}^{N-1}$ with $k = 1, 2, \dots$, while Eq. (6) unrolls from $X_1$; `robbinsMonroSeq` initializes both index `0` and index `1` at $x_1$.
- **LaTeX theorem counter (`articlef.tex`, lines 492, 505, and 618)**: `Definition` shares the `theorem` counter, so the compiled counter at line 505 is `Theorem 2` while Corollary 1 (line 618) refers to it as `Theorem 1`.

## Source & Attribution

- **Title**: *An hybrid deterministic-stochastic iterative procedure to solve the heat equation*
- **Author(s)**: Fouad Maouche
- **Copyright**: Copyright © 2022 Fouad Maouche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02536 (`arXiv:2210.02536v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All definitions, finite-difference and matrix-vector formulations, preliminary operator estimates, exponential tail bounds, and convergence results in `arXiv:2210.02536v1` are formalized under standard Lean axioms (making explicit the paper's tacit zero-mean noise condition $\mathbb{E}[\xi_{(k)}] = 0$ in the tail and convergence theorems, without requiring separability of the Hilbert space $H$):

- **Heat Equation & Crank–Nicolson Discretization (Introduction, Eq. (1); Section 1, Eqs. (2)–(3))**: defines the 1-D heat equation initial-value problem $\partial_t u - D \partial_x^2 u = 0$ (`heatEquationResidual`, `IsHeatEquationSolution`, requiring differentiability in $t$ and twice in $x$), the Crank–Nicolson finite-difference stencil with mesh ratio $a = D\,\Delta t / \Delta x^2$, and the $(N - 1) \times (N - 1)$ symmetric tridiagonal operators $A_{m+1}$ and $B_m$ on `EuclideanSpace ℝ (Fin M)` ($M = N - 1$), proving exact equivalence between the finite-difference stencil and the matrix system $A_{m+1} u_{m+1} + r_{m+1} = B_m u_m + w_m \iff A_{m+1} u_{m+1} = B_m u_m + w_m - r_{m+1}$, as well as the coercivity bound $\langle v, A_{m+1} v \rangle \ge 2 \|v\|^2$ and spectral abscissa lower bound $\mathrm{Re}(z) \ge 2 > 0$ on $\sigma_{\mathbb{C}}((A_{m+1})_{\mathbb{C}})$ for all $a \ge 0$.
- **Robbins–Monro Recursion & Preliminary Decay (Section 1, Eq. (4); Section 2, Eq. (6), Lemma 1 Eq. (7), Eq. (10), Lemma 2 Eq. (11))**: establishes the unrolled error decomposition, the Walk–Zsidó operator Euler-product decay bound $\left\|\prod_{j=i+1}^k (I - j^{-1} A)\right\| \le \gamma ((i + 1)/(k + 1))^p$, asymptotic convergence of the full product to $0$, and the weighted squared-sum bound $\sum_{i=1}^k \left\|i^{-1} \prod_{j=i+1}^k (I - j^{-1} A)\right\|^2 \le C \gamma^2 / (k + 1)^{2p}$ for $0 < p < 1/2$.
- **Hoeffding–Pinelis Tail Bounds & Almost Complete Convergence (Section 3, Definition 1, Theorem 1 Eq. (15), Corollary 1 Eqs. (22)–(23))**: formalizes almost complete convergence (`a.co`) and its implication to almost sure convergence via the Borel–Cantelli lemma, proves the exponential tail inequality $\mathbb{P}(\|X_{(k+1)} - X_{(ex)}\| > \varepsilon) \le 2 \exp(-(k + 1)^{2p} \varepsilon^2 / \alpha)$, establishes almost complete and almost sure convergence of the hybrid Crank–Nicolson / Robbins–Monro procedure, and proves the sharp polynomial convergence rate $\|X_{(k+1)} - X_{(ex)}\| = O(k^{-r})$ for all $0 < r < p$ (see `## Formalization Notes` for the statement discrepancy regarding the literal rate $O(k^{-2p})$ with $p > 1/2$ in Corollary 1, Eq. (23)).

## Module Map

### Paper Modules (`Papers/arxiv_2210_02536/`)

- [`Papers/arxiv_2210_02536/CrankNicolson.lean`](Papers/arxiv_2210_02536/CrankNicolson.lean): 1-D heat equation PDE operator (`heatEquationResidual`, `IsHeatEquationSolution`), Crank–Nicolson finite-difference stencil and tridiagonal matrix system (`crankNicolsonLHS`, `crankNicolsonRHS`, `crankNicolson_matrix_system_iff_stencil`), spectral abscissa lower bound (`crankNicolsonLHS_complexify_spectralAbscissa_ge_two`), and Robbins–Monro recursion (`robbinsMonroSeq`, `robbinsMonroSeq_sub_exact`).
- [`Papers/arxiv_2210_02536/PreliminaryDecay.lean`](Papers/arxiv_2210_02536/PreliminaryDecay.lean): Lemma 1 (`eulerProduct_norm_le_of_spectralAbscissa_pos`), asymptotic product vanishing (`tendsto_eulerProduct_zero_norm_zero`), and Lemma 2 (`sum_eulerProduct_div_sq_le`).
- [`Papers/arxiv_2210_02536/Convergence.lean`](Papers/arxiv_2210_02536/Convergence.lean): almost complete convergence (`TendstoAlmostCompletely`, `TendstoAlmostCompletely.tendsto_ae`), Theorem 1 (`robbinsMonro_tail_bound`), Corollary 1 (`robbinsMonro_tendstoAlmostCompletely`, `robbinsMonro_tendsto_ae`, `robbinsMonro_polynomial_rate`), the end-to-end hybrid convergence theorem (`hybrid_crankNicolson_robbinsMonro_convergence`), and the non-degenerate joint-satisfiability witness (`hybrid_crankNicolson_robbinsMonro_nondegenerate_witness`).
- [`Papers/arxiv_2210_02536/ErrataCounterexamples.lean`](Papers/arxiv_2210_02536/ErrataCounterexamples.lean): compiling counterexample (`corollaryOne_vcon_literal_rate_counterexample`) showing that the literal $O(k^{-2p})$ ($p > 1/2$) rate in Corollary 1 (Eq. (23)) does not hold in general.

### Supporting Reusable Modules (`PaperLib/`)

- [`PaperLib/Analysis/Spectral/EulerProductDecay.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Spectral/EulerProductDecay.lean): analytic semigroup exponential decay (`NormedSpace.norm_exp_neg_smul_le_of_spectralAbscissa_pos`) and operator Euler-product decay (`NormedSpace.norm_eulerProduct_le_of_spectralAbscissa_pos`, `ContinuousLinearMap.norm_eulerProduct_le_of_complexify_spectralAbscissa_pos`) from positive spectral abscissa.
- [`PaperLib/Probability/Concentration/HilbertHoeffding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/HilbertHoeffding.lean): Pinelis–Hoeffding hyperbolic cosine MGF and dimension-free exponential tail inequalities (`ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_le_of_norm_le`, `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_norm_le`, `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_of_norm_le`) in separable real Hilbert spaces.
