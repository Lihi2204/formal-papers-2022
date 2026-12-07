# Pattern-Division Multiplexing for Continuous-Aperture MIMO (`arXiv:2203.14264v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of the paper:

- **Title**: Pattern-Division Multiplexing for Continuous-Aperture MIMO
- **Authors**: Zijian Zhang, Linglong Dai
- **Preprint**: [`arXiv:2203.14264v1`](https://arxiv.org/abs/2203.14264) (submitted 27 March 2022)
- **Publication**: *IEEE International Conference on Communications (ICC)*, Gangnam-gu, Seoul,
  South Korea, May 2022, DOI:
  [`10.1109/ICC45855.2022.9839220`](https://doi.org/10.1109/ICC45855.2022.9839220)

---

## Formalization Notes

The notes below record statement and notation discrepancies identified in the compiled LaTeX source
(`CAP-MIMO-conference.tex`) of Zijian Zhang and Linglong Dai,
*"Pattern-Division Multiplexing for Continuous-Aperture MIMO"*, `arXiv:2203.14264v1` (IEEE
International Conference on Communications (ICC) 2022,
DOI: `https://doi.org/10.1109/ICC45855.2022.9839220`), together with their compiling Lean 4
counterexamples and amended theorems.

---

### 1. Section III-A, Lemma 1 (Eqs. (9), (10a), (10b)): Pointwise 1D Fourier Series Expansion on $[a, b]$ and Periodic Boundary Conditions

#### Source Location

Section III-A, Lemma 1 (*Fourier series expansion*,
`CAP-MIMO-conference.tex`, lines 234–246, Eqs. (9), (10a), (10b)):

> For any arbitrary continuous function $f(t) \in \mathbb{C}$ defined in $t \in [a, b] \in
> \mathbb{R}$, if $f(t)$ is absolutely integrable, $f(t)$ can be equivalently rewritten as
> $$f(t) = \sum_{n=-\infty}^\infty F_n \Psi_n(t),$$
> where the projection length $F_n \in \mathbb{C}$ and the Fourier basis $\Psi_n(t) \in \mathbb{C}$
> are respectively given by
> $$F_n = \frac{1}{\sqrt{b - a}} \int_a^b f(t)\,e^{-\frac{\mathrm{j}2\pi n}{b - a}\left(t - \frac{b - a}{2}\right)}\,\mathrm{d}t, \qquad \Psi_n(t) = \frac{1}{\sqrt{b - a}}\,e^{\frac{\mathrm{j}2\pi n}{b - a}\left(t - \frac{b - a}{2}\right)}.$$

#### Mathematical Analysis

For $a < b$, the functions $\{\Psi_n\}_{n \in \mathbb{Z}}$ form an orthonormal Hilbert basis of
$L^2([a, b]; \mathbb{C})$, so every continuous function $f : [a, b] \to \mathbb{C}$ satisfies the
$L^2$ Parseval identity $\int_a^b |f(t)|^2\,\mathrm{d}t = \sum_{n=-\infty}^\infty |F_n|^2$ and is
uniquely determined on $[a, b]$ by its sequence of projection lengths $(F_n)_{n \in \mathbb{Z}}$.

However, for pointwise equality $f(t) = \sum_{n=-\infty}^\infty F_n \Psi_n(t)$ to hold at every
point $t \in [a, b]$ (including both endpoints $t = a$ and $t = b$), $f$ must satisfy the periodic
boundary condition $f(a) = f(b)$ (together with summability of the Fourier series, e.g.,
$\sum_{n \in \mathbb{Z}} |F_n| < \infty$). Indeed, for every $n \in \mathbb{Z}$,
$$\Psi_n(b) = \frac{1}{\sqrt{b - a}}\,e^{\frac{\mathrm{j}2\pi n}{b - a}\left(a - \frac{b - a}{2}\right) + \mathrm{j}2\pi n} = \Psi_n(a),$$
so for any coefficient sequence $(c_n)_{n \in \mathbb{Z}}$, every symmetric partial sum
$\sum_{n=-N}^N c_n \Psi_n(t)$ and series $\sum_{n=-\infty}^\infty c_n \Psi_n(t)$ takes identical
values at $t = a$ and $t = b$. If $f(a) \neq f(b)$ (for example, $f(t) = t$ on $[0, 1]$, which is
continuous and absolutely integrable on $[0, 1]$), no coefficient sequence can converge pointwise to
$f$ at both endpoints simultaneously.

#### Lean 4 Formalization

- **Module**: `Papers.arxiv_2203_14264.FourierExpansion`
- **Endpoint periodicity and compiling counterexample**:
  - `fourierBasis1D_endpoints_eq`, `symmetricPartialSum_fourierBasis1D_endpoints_eq`,
    `tsum_fourierBasis1D_endpoints_eq`: Prove $\Psi_n(b) = \Psi_n(a)$ and endpoint equality for all
    symmetric partial sums and `tsum`s.
  - `errata_lemma1_nonperiodic_counterexample`: Proves that for $a = 0 < 1 = b$ and $f(t) = t$, $f$
    is continuous and Lebesgue integrable on $[0, 1]$, yet no sequence $c : \mathbb{Z} \to \mathbb{C}$
    has its symmetric partial sums converge pointwise to $f(t)$ on $[0, 1]$, nor can
    $(t : \mathbb{C}) = \sum'_{n \in \mathbb{Z}} c_n \Psi_n(t)$ hold on $[0, 1]$.
- **Amended theorems and $L^2$ Parseval identities**:
  - `hasSum_fourierBasis1D_expansion`, `fourier_series_expansion_1d`: Prove uniform and pointwise
    convergence on $[a, b]$ under $f(a) = f(b)$ and `Summable (fourierProj1D a b f)`.
  - `integral_conj_fourierBasis1D_mul`, `hasSum_norm_fourierProj1D_sq`, `tsum_norm_fourierProj1D_sq`,
    `tsum_norm_fourierProj1D_sq_of_continuousOn`, `eqOn_Icc_of_fourierProj1D_eq`: Prove $L^2([a, b])$
    orthonormality, Parseval energy identity, and continuous uniqueness without requiring
    $f(a) = f(b)$.

---

### 2. Section III-B.3, Subproblems $\mathcal{P}_3, \mathcal{P}_4, \mathcal{P}_5$ (Eqs. (21a), (23a), (25a)): Maximization vs. Minimization Sign Convention

#### Source Location

Section III-B.3 (*Fix $\bm{\rho}$ and $\bm{\psi}$, then optimize $\bm{\theta}(\mathbf{s})$*,
`CAP-MIMO-conference.tex`, lines 351–385, Eqs. (21a), (22), (23a),
(24), (25a)):

$$\mathcal{P}_3:\ \max_{\bm{\theta}(\mathbf{s})}\ \sum_{k=1}^K \rho_k g_k(\bm{\theta}(\mathbf{s})), \qquad \mathcal{P}_4:\ \max_{\mathbf{w}}\ \sum_{k=1}^K \rho_k \hat{g}_k(\mathbf{w}),$$
$$\mathcal{P}_5:\ \max_{\mathbf{w}}\ \sum_{k=1}^K \rho_k \left(\sum_{j=1}^K |\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j|^2 - 2\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_k\}\right),$$
where
$$g_k(\bm{\theta}(\mathbf{s})) = \sum_{j=1}^K \left|\int_{\mathcal{S}_{\mathrm{T}}} \bm{\psi}_k^{\mathrm{H}}\mathbf{G}_k(\mathbf{s})\bm{\theta}_j(\mathbf{s})\,\mathrm{d}\mathbf{s}\right|^2 - 2\,\mathrm{Re}\left\{\int_{\mathcal{S}_{\mathrm{T}}} \bm{\psi}_k^{\mathrm{H}}\mathbf{G}_k(\mathbf{s})\bm{\theta}_k(\mathbf{s})\,\mathrm{d}\mathbf{s}\right\}.$$

#### Mathematical Analysis

From the definition of the MSE $E_k$ in Eq. (18), expanding
$\left|1 - \int_{\mathcal{S}_{\mathrm{T}}} \bm{\psi}_k^{\mathrm{H}}\mathbf{G}_k(\mathbf{s})
\bm{\theta}_k(\mathbf{s})\,\mathrm{d}\mathbf{s}\right|^2$ yields
$$E_k(\bm{\theta}) = 1 + \sigma^2\|\bm{\psi}_k\|^2 + g_k(\bm{\theta}).$$
Substituting this decomposition into the WMMSE objective $R_{\mathrm{sum}}'$ in Eq. (17a) gives
$$R_{\mathrm{sum}}'(\bm{\rho}, \bm{\psi}, \bm{\theta}) = \left(\sum_{k=1}^K \log_2 \rho_k + \frac{K}{\ln 2} - \frac{1}{\ln 2}\sum_{k=1}^K \rho_k(1 + \sigma^2\|\bm{\psi}_k\|^2)\right) - \frac{1}{\ln 2}\sum_{k=1}^K \rho_k g_k(\bm{\theta}).$$
Because $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$ appears with a **negative** multiplier
$-(\ln 2)^{-1} < 0$, **maximizing** $R_{\mathrm{sum}}'$ with respect to $\bm{\theta}$ (or
$\mathbf{w}$) for fixed $\bm{\rho} \in \mathbb{R}_+^K$ and $\bm{\psi}$ is equivalent to
**minimizing** $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$ (and minimizing
$\sum_{k=1}^K \rho_k \hat{g}_k(\mathbf{w})$ in $\mathcal{P}_4$ and $\mathcal{P}_5$), rather than
maximizing it. Indeed, the closed-form Lagrangian update in Eq. (26) has a positive sign
$+\rho_k (\dots)^{-1}\mathbf{h}_k$, which is the unique global **minimizer** of the convex
quadratic objective plus $\zeta \sum_{k=1}^K \|\mathbf{w}_k\|^2$.

#### Lean 4 Formalization

- **Modules**: `Papers.arxiv_2203_14264.WmmseEquivalence`,
  `Papers.arxiv_2203_14264.WmmseOptimality`, and `Papers.arxiv_2203_14264.PatternDesign`
- **Exact decompositions and repaired equivalence theorems**:
  - `userMSE_eq_one_add_noise_add_patternSubObjG`: Proves
    $E_k(\bm{\theta}) = 1 + \sigma^2\|\bm{\psi}_k\|^2 + g_k(\bm{\theta})$.
  - `wmmseObjective_eq_const_sub_sum_patternSubObjG` and `wmmseObjective_truncatedPattern_eq`:
    Prove $R_{\mathrm{sum}}'(\bm{\rho}, \bm{\psi}, \bm{\theta}) = \mathrm{const}(\bm{\rho},
    \bm{\psi}) - \frac{1}{\ln 2}\sum_{k=1}^K \rho_k g_k(\bm{\theta})$.
  - `wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le`,
    `IsPatternSubproblemOptimal`, `isPatternSubproblemOptimal_iff_max_wmmseObjective`,
    `IsPatternSubproblemLiteralMax`, `isPatternSubproblemLiteralMax_iff_min_wmmseObjective`:
    Formalize the opposite optimization senses of minimization vs. literal maximization.
- **Compiling counterexamples**:
  - `errata_p3_max_vs_min_counterexample` (`WmmseEquivalence`) and the continuous 2D Lebesgue
    planar-aperture theorem `errata_p3_planarAperture2D_counterexample` (`WmmseOptimality`, on
    `(planarAperture2D 1 1, planarApertureMeasure 1 1)`): Exhibit two $L^2$-power-feasible
    patterns $\bm{\theta}^+, \bm{\theta}^-$ where $\bm{\theta}^+$ achieves strictly smaller
    $\rho_0 g_0$ ($-1 < 3$), strictly larger $R_{\mathrm{sum}}'$, and strictly smaller MSE ($1 < 5$)
    than $\bm{\theta}^-$, and prove `¬ ∃ θ_max, IsPatternSubproblemLiteralMax ... θ_max ∧
    IsPatternSubproblemOptimal ... θ_max`.

---

### 3. Section III-B.3, Eq. (26): Factoring of Weight $\rho_k$ in the QCQP Stationary-Point Matrix

#### Source Location

Section III-B.3, Eq. (26) (`CAP-MIMO-conference.tex`, lines 387–391):

$$\mathbf{w}_k^{\mathrm{opt}} = \rho_k \left(\rho_k \sum_{j=1}^K \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} + \zeta \mathbf{I}_{3N_F}\right)^{-1}\mathbf{h}_k.$$

#### Mathematical Analysis

In subproblem $\mathcal{P}_5$ (Eqs. (25a)–(25b)), the Lagrangian for minimizing the weighted
quadratic objective subject to the power constraint $\sum_{k=1}^K \|\mathbf{w}_k\|^2 \le
P_{\mathrm{T}}$ with multiplier $\zeta \ge 0$ is
$$\mathcal{L}(\mathbf{w}, \zeta) = \sum_{k=1}^K \rho_k \left(\sum_{j=1}^K |\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j|^2 - 2\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_k\}\right) + \zeta \left(\sum_{k=1}^K \|\mathbf{w}_k\|^2 - P_{\mathrm{T}}\right).$$
In the double sum $\sum_{k=1}^K \rho_k \sum_{j=1}^K |\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j|^2 =
\sum_{k=1}^K \sum_{j=1}^K \rho_k \mathbf{w}_j^{\mathrm{H}}\mathbf{h}_k\mathbf{h}_k^{\mathrm{H}}
\mathbf{w}_j$, interchanging the summation indices $k$ and $j$ collects all quadratic terms in a
given vector $\mathbf{w}_k$:
$$\mathcal{L}(\mathbf{w}, \zeta) = \sum_{k=1}^K \left(\mathbf{w}_k^{\mathrm{H}}\left(\sum_{j=1}^K \rho_j \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} + \zeta \mathbf{I}_{3N_F}\right)\mathbf{w}_k - 2\rho_k\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_k\}\right) - \zeta P_{\mathrm{T}}.$$
Setting the gradient with respect to $\mathbf{w}_k^{\mathrm{H}}$ to zero yields the unique global
minimizer
$$\mathbf{w}_k^*(\zeta) = \rho_k \left(\sum_{j=1}^K \rho_j \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} + \zeta \mathbf{I}_{3N_F}\right)^{-1}\mathbf{h}_k,$$
where each rank-one term $\mathbf{h}_j\mathbf{h}_j^{\mathrm{H}}$ inside the inverted Hessian matrix
is weighted by receiver $j$'s own weight $\rho_j$. In Eq. (26), $\rho_k$ is factored outside the
sum over $j$ as $\rho_k \sum_{j=1}^K \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}}$. The two formulas
coincide whenever all user weights are equal ($\rho_j = \rho_k$ for all $j$, and in particular for
$K = 1$), but differ for $K \ge 2$ users with distinct weights $\rho_j$.

#### Lean 4 Formalization

- **Modules**: `Papers.arxiv_2203_14264.PatternDesign` and
  `Papers.arxiv_2203_14264.LagrangeMultiplier`
- **Amended and literal definitions and optimality theorems**:
  - `wmmseQcqpMatrix`, `optWmmseFourierVec`: The true Hessian matrix and stationary point
    $\rho_k \left(\sum_{j=1}^K \rho_j \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} +
    \zeta \mathbf{I}_{3N_F}\right)^{-1}\mathbf{h}_k$.
  - `paperQcqpMatrix`, `optPaperFourierVec`: The literal matrix and update vector printed in
    Eq. (26).
  - `qcqpObjective_eq_sum_separable`, `qcqpLagrangian_eq_min_add_quad`,
    `qcqpLagrangian_optWmmseFourierVec_le`, `qcqpLagrangian_eq_optWmmseFourierVec_iff`,
    `qcqpObjective_optWmmseFourierVec_le_of_kkt`: Global Lagrangian and KKT optimality of
    `optWmmseFourierVec`.
  - `paperQcqpMatrix_eq_wmmseQcqpMatrix_of_const_rho`,
    `optPaperFourierVec_eq_optWmmseFourierVec_of_const_rho`,
    `optPaperFourierVec_eq_optWmmseFourierVec_subsingleton`: Coincidence under equal weights or
    $K \le 1$.
- **Compiling counterexamples**:
  - `errata_eq26_distinct_rho_counterexample` (`PatternDesign`): $K = 2$, $\bm{\rho} = (1, 2)$,
    $\zeta = 1$, $P_{\mathrm{T}} = 1$, $\mathbf{h}_0 = \mathbf{h}_1 = \mathbf{e}_0$, showing
    `optPaperFourierVec` differs from `optWmmseFourierVec` and yields strictly worse Lagrangian.
  - `errata_eq26_distinct_rho_constrained_counterexample` (`LagrangeMultiplier`): For $P_{\mathrm{T}}
    = 5/16$, proves `optLagrangeMultiplier N ρ H (5/16) = 1`, `optWmmseFourierVec` achieves tight
    power $5/16$ and objective $-25/16$, while `optPaperFourierVec` at $\zeta = 1$ is also
    power-feasible ($61/225 \le 5/16$) yet yields strictly worse objective $-327/225$, and remains
    strictly suboptimal in `qcqpObjective` for every $\zeta \in \mathbb{R}$ satisfying the power
    constraint.

---

### 4. Section III-B.3 / Section IV-A (Line 379 vs. Lines 293, 392, 412): Mode-Index Set Notation

#### Source Location

Section III-B.3 (`CAP-MIMO-conference.tex`, line 379 vs. Proposition
1 line 293, line 392, and Section IV-A line 412):

- Line 293 defines $\sum_{\mathbf{n}}^{\mathbf{N}} := \sum_{n_x = \lfloor -N_x/2 \rfloor}^{\lfloor N_x/2 \rfloor} \sum_{n_y = \lfloor -N_y/2 \rfloor}^{\lfloor N_y/2 \rfloor} \sum_{n_z = \lfloor -N_z/2 \rfloor}^{\lfloor N_z/2 \rfloor}$, which has $(N_x + 1)(N_y + 1)(N_z + 1)$ terms.
- Lines 392 and 412 state $N_F := (N_x + 1)(N_y + 1)(N_z + 1)$ and $N_x = 5, N_y = 5, N_z = 0 \implies N_F = 36$.
- Line 379 prints $\mathbf{n} \in \{\{-N_x,\dots,N_x\},\{-N_y,\dots,N_y\},\{-N_z,\dots,N_z\}\}$, whose Cartesian box would have $(2N_x + 1)(2N_y + 1)(2N_z + 1)$ elements ($121 \neq 36$ for $N_x = N_y = 5, N_z = 0$).

#### Lean 4 Formalization

- **Modules**: `Papers.arxiv_2203_14264.FourierExpansion` (`modeRange1D`, `modeBox3D`,
  `numFourierModes`, `numFourierModes_sim_eq_36`) and `Papers.arxiv_2203_14264.Benchmarks`
  (`errata_modeBox_symm_finset_card_eq`, `errata_modeBox_symm_card_neq_36`, proving
  $(2\cdot 5 + 1)(2\cdot 5 + 1)(2\cdot 0 + 1) = 121 \neq \mathrm{numFourierModes}\;![5, 5, 0] = 36$).

---

### 5. Section III-B, Algorithm 1 (`CAP-MIMO-conference.tex`, lines 308–311): Update Order of $\bm{\rho}$ and $\bm{\psi}$

#### Source Location

Section III-B, Algorithm 1 (`CAP-MIMO-conference.tex`, lines 306–312):

- Line 306: `Initialize ψ and θ(s);`
- Line 308: `Update ρ by (19);`
- Line 309: `Update ψ by (20);`
- Line 310: `Update w by (26) and (27);`
- Line 311: `Update θ(s) by (28);`

#### Mathematical Analysis

In the literal printed order of lines 308–311, updating $\bm{\rho}^{\mathrm{next}} =
\bm{\rho}^{\mathrm{opt}}(\bm{\theta}^{\mathrm{curr}}, \bm{\psi}^{\mathrm{curr}})$ using the
previous iteration's combiner $\bm{\psi}^{\mathrm{curr}}$, followed by $\bm{\psi}^{\mathrm{next}} =
\bm{\psi}^{\mathrm{mmse}}(\bm{\theta}^{\mathrm{curr}})$ and updating $\bm{\theta}^{\mathrm{next}}$
to minimize $\sum_{k=1}^K \rho_k^{\mathrm{next}} g_k(\bm{\theta})$, guarantees nondecreasing
monotonicity of the WMMSE **surrogate** objective
$$R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{curr}}, \bm{\psi}^{\mathrm{curr}}, \bm{\theta}^{\mathrm{curr}}) \le R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{next}}, \bm{\psi}^{\mathrm{next}}, \bm{\theta}^{\mathrm{next}}) \le R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}}).$$
However, unless $\bm{\psi}^{\mathrm{curr}} = \bm{\psi}^{\mathrm{mmse}}(\bm{\theta}^{\mathrm{curr}})$,
single-step monotonicity of the original **sum-rate** $R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}})
\le R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$ can fail in this printed order because
$R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{next}}, \bm{\psi}^{\mathrm{next}},
\bm{\theta}^{\mathrm{curr}})$ need not dominate $R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}})$.
Swapping lines 308 and 309 to update $\bm{\psi}^{\mathrm{next}} =
\bm{\psi}^{\mathrm{mmse}}(\bm{\theta}^{\mathrm{curr}})$ **before** $\bm{\rho}^{\mathrm{next}} =
\bm{\rho}^{\mathrm{opt}}(\bm{\theta}^{\mathrm{curr}}, \bm{\psi}^{\mathrm{next}})$ (the standard
WMMSE order) yields exact equality $R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{next}},
\bm{\psi}^{\mathrm{next}}, \bm{\theta}^{\mathrm{curr}}) = R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}})$
and guarantees single-step sum-rate monotonicity
$R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}}) \le R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$.

#### Lean 4 Formalization

- **Modules**: `Papers.arxiv_2203_14264.PatternDesign` and
  `Papers.arxiv_2203_14264.LagrangeMultiplier`
- **Literal printed order**:
  - `wmmseObjective_le_of_printed_alternating_step` (`PatternDesign`): Proves WMMSE surrogate
    monotonicity $R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{curr}}, \bm{\psi}^{\mathrm{curr}},
    \bm{\theta}^{\mathrm{curr}}) \le R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{next}},
    \bm{\psi}^{\mathrm{next}}, \bm{\theta}^{\mathrm{next}}) \le
    R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$ under the printed $\bm{\rho}$-before-$\bm{\psi}$
    order.
  - `errata_alg1_printed_order_sumRate_decrease_counterexample` (`LagrangeMultiplier`): On the
    genuine 2D planar Lebesgue aperture `(planarAperture2D 1 1, planarApertureMeasure 1 1)` with
    $K = 2$, $N_F = 2$ (`N = ![1, 0, 0]`), $\sigma = 1$, $P_{\mathrm{T}} = 1/2$, initial
    power-feasible pattern $\bm{\theta}^{\mathrm{curr}}$, and initial combiner
    $\bm{\psi}^{\mathrm{curr}} = ((-2 + 2\mathrm{i})\mathbf{e}_0, 0)$, proves that updating
    $\bm{\rho}$ before $\bm{\psi}$ and solving the exact KKT problem $\mathcal{P}_5$ ($\zeta^{\mathrm{opt}}
    = 3/7$) yields a power-feasible iterate $\bm{\theta}^{\mathrm{next}}$ with strictly smaller
    sum-rate $R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}}) = \log_2(1924/625) < \log_2 4 =
    R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}})$.
- **Amended standard WMMSE order ($\bm{\psi}$ before $\bm{\rho}$)**:
  - `sumRate_le_of_alternating_step`, `sumRate_le_reconstructOptPattern_of_kkt` (`PatternDesign`),
    and `exists_algorithm1_kkt_step_planarAperture2D` (`LagrangeMultiplier`): Prove single-step
    sum-rate monotonicity $R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}}) \le
    R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$ and construct a concrete multi-user
    continuous-aperture witness.

---

### 6. Section II-B Eq. (8b) and Section III-B.3 Eq. (27): Technical Totalization Guards (`MemLp 2` and $\zeta > 0$)

#### Source Location

- Section II-B, Eq. (8b) (`CAP-MIMO-conference.tex`, line 221):
  $$\sum_{k=1}^K \int_{\mathcal{S}_{\mathrm{T}}} \|\bm{\theta}_k(\mathbf{s})\|^2\,\mathrm{d}\mathbf{s} \le P_{\mathrm{T}}.$$
- Section III-B.3, Eq. (27) (`CAP-MIMO-conference.tex`, line 394):
  $$\zeta^{\mathrm{opt}} = \min \left\{\zeta \ge 0 : \sum_{k=1}^K \|\mathbf{w}_k\|^2 \le P_{\mathrm{T}}\right\}.$$

#### Mathematical Analysis & Lean 4 Formalization

1. **$L^2$ square-integrability guard in `IsPowerFeasible` (`Papers.arxiv_2203_14264.SystemModel`)**:
   In Lean/Mathlib, the Bochner integral is totalized to `0` on non-integrable functions. A naive
   formalization of Eq. (8b) without a square-integrability requirement would spuriously accept
   arbitrary non-$L^2$ functions whose physical transmit power is undefined or infinite.
   `IsPowerFeasible μ S_T P_T θ` therefore enforces both `∀ k, MemLp (θ k) 2 (μ.restrict S_T)` and
   `totalTransmitPower μ S_T θ ≤ P_T`, which holds automatically for all continuous patterns on
   compact apertures (`isPowerFeasible_of_isCompact_continuousOn`) and all Fourier-reconstructed
   patterns (`memLp_two_reconstructOptPattern`).
2. **Strict positivity guard $\zeta > 0$ in `feasibleMultiplierSet` (`Papers.arxiv_2203_14264.LagrangeMultiplier`)**:
   In Eq. (26), the optimal Fourier vector inverts $\mathbf{H}_{\mathrm{qcqp}}(\zeta) =
   \sum_{j=1}^K \rho_j \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} + \zeta \mathbf{I}_{3N_F}$. Whenever
   $\mathbf{H}_{\mathrm{qcqp}}(0)$ is singular—including every underdetermined configuration $K <
   3N_F$, such as Section IV-A ($K = 8 < 3 \cdot 36 = 108$)—Mathlib's totalized `Matrix.inv`
   evaluates $\mathbf{H}_{\mathrm{qcqp}}(0)^{-1} = \mathbf{0}$, which would falsely place $\zeta =
   0$ in $\{\zeta \ge 0 \mid \sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2 \le P_{\mathrm{T}}\}$
   and collapse its infimum to `0` (`zero_mem_nonneg_totalized_multiplierSet_of_not_isUnit`).
   Restricting `feasibleMultiplierSet` to $\zeta > 0$ guarantees positive-definite invertibility
   across the entire feasibility set (`isUnit_wmmseQcqpMatrix_of_mem_feasibleMultiplierSet`), while
   still yielding `optLagrangeMultiplier = 0` in the unconstrained regime
   (`optLagrangeMultiplier_eq_zero_of_forall_pos_le`) and coinciding identically with the $\zeta \ge
   0$ infimum whenever $\mathbf{H}_{\mathrm{qcqp}}(0)$ is invertible
   (`optLagrangeMultiplier_eq_sInf_nonneg_of_isUnit`).


## Source & Attribution

- **Title**: *Pattern-Division Multiplexing for Continuous-Aperture MIMO*
- **Author(s)**: Zijian Zhang, Linglong Dai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2203.14264 (`arXiv:2203.14264v1`); DOI:
  https://doi.org/10.1109/ICC45855.2022.9839220; IEEE ICC'22, Gangnam-gu, Seoul, South Korea,
  May 2022
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This formalization covers all analytical definitions, lemmas, corollaries, propositions, problem
transformations ($\mathcal{P}_o \to \mathcal{P}_1 \to \mathcal{P}_3 \to \mathcal{P}_4 \to
\mathcal{P}_5$), closed-form alternating optimization updates (Algorithm 1), Lagrange multiplier
existence and KKT optimality, and the continuous Section IV-A channel/mode configuration of
`arXiv:2203.14264v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms, zero external megatheorems, and zero unproven conjecture assumptions. (Empirical
numerical simulation curves and percentage comparisons in Figs. 2–4 and Section IV-B are
experimental plots outside formal theorem statements.)

1. **Section II — Continuous-Aperture MIMO System Model and Free-Space Dyadic Green Tensor**
   (`Papers.arxiv_2203_14264.SystemModel`, `Papers.arxiv_2203_14264.DyadicGreen`):
   - **3D complex vector/matrix algebra**: Matrix-vector action `matVecMul` on
     `EuclideanSpace ℂ (Fin 3)`, rank-one outer product `outerProd`, Hermitian and positive
     semidefinite properties, integral-CLM commutativity (`integral_matVecMul`,
     `setIntegral_matVecMul`), and rank-1 Sylvester determinant identities
     (`det_one_add_outerProd`, `det_one_add_outerProd_self_mul_of_isHermitian`).
   - **Electromagnetic radiation and free-space dyadic Green tensor (Eqs. (1)–(4))**: Linear
     pattern superposition `currentDist`, electric field integral `electricField`, free-space
     dyadic Green tensor `freeSpaceGreen` via `spatialHessian`, canonical $C^2$ Fréchet Hessian
     equivalence (`spatialHessian_eq_iteratedFDeriv`), closed-form dyadic tensor identity
     (`freeSpaceGreen_eq_dyadicFormula`), continuity away from the receiver
     (`continuousOn_freeSpaceGreen`), $L^2$ and `IntegrableOn` regularity on compact apertures
     (`integrableOn_freeSpaceGreen_of_isCompact`, `memLp_two_freeSpaceGreen_of_isCompact`),
     transpose symmetry, reciprocity, and translation invariance, plus exact downlink signal
     decomposition (`receivedSignal_eq_desired_add_interference_add_noise`).
   - **Sum-rate capacity, interference-free bound, and $L^2$-guarded problem $\mathcal{P}_o$
     (Eqs. (5)–(8), Eq. (29))**: `alphaVec`, `interferenceNoiseCov` ($\mathbf{J}_k \succ 0$ for
     $\sigma \neq 0$), `userSINR`, `userRate_eq_logb_one_add_userSINR`, `sumRate`,
     `sumRate_le_interferenceFreeSumRate`, `patternPower`, `totalTransmitPower`, $L^2$-guarded
     power feasibility `IsPowerFeasible` (`∀ k, MemLp (θ k) 2 (μ.restrict S_T)` and
     `totalTransmitPower μ S_T θ ≤ P_T`; see `## Formalization Notes` Item 6),
     `IsOriginalSumRateOptimal`, and aperture geometries `apertureBox3D` and `planarAperture2D`.

2. **Section III-A — Pattern-Division Multiplexing and Continuous $L^2$ Aperture Fourier Theory**
   (`Papers.arxiv_2203_14264.FourierExpansion`, `Papers.arxiv_2203_14264.ApertureFourier`):
   - **1D Fourier series expansion (Lemma 1, Eqs. (9)–(10b))**: 1D Fourier basis `fourierBasis1D`
     and projection `fourierProj1D` bridged to `AddCircle (b - a)` and `fourierCoeffOn`, exact
     orthonormality (`integral_conj_fourierBasis1D_mul`), 1D Parseval identity
     (`hasSum_norm_fourierProj1D_sq`, `tsum_norm_fourierProj1D_sq_of_continuousOn`), continuous
     uniqueness (`eqOn_Icc_of_fourierProj1D_eq`), pointwise expansion under periodic boundary
     conditions and summability (`fourier_series_expansion_1d`), and the boundary periodicity
     counterexample (`errata_lemma1_nonperiodic_counterexample`; see `## Formalization Notes` Item 1).
   - **Finite-item Fourier truncation (Proposition 1, Eqs. (16a)–(16b))**: Symmetric 1D/3D mode
     boxes `modeRange1D` and `modeBox3D`, exact mode count $N_F = (N_x + 1)(N_y + 1)(N_z + 1)$
     (`numFourierModes`, `card_modeBox3D`, `numFourierModes_sim_eq_36`), finite-mode synthesis
     `truncatedPattern`, exact finite-mode and dominated-convergence infinite-series identities
     (`channelGainVec_truncatedPattern_eq`, `patternPower_truncatedPattern_eq`,
     `channelGainVec_patternFromCoeffs_eq_tsum`, `patternPower_patternFromCoeffs_eq_tsum`), Bessel
     tail bounds, and asymptotic convergence (`tendsto_truncatedChannelGain_atTop`,
     `tendsto_truncatedPower_atTop`).
   - **Genuine continuous Lebesgue $L^2$ theory on 3D boxes and 2D planar apertures (Corollaries 1–2,
     Eqs. (11)–(15))**: 3D Fourier projections `fourierProj3D`, genuine 2D planar Lebesgue surface
     measure `planarApertureMeasure` (`planarApertureMeasure_real_planarAperture2D`,
     `setIntegral_planarApertureMeasure`), full $L^2$ orthonormality, Parseval energy (Corollary 2),
     and continuous-discrete electromagnetic wave transformation (Corollary 1) via `UnitAddTorus`
     on `(apertureBox3D L, volume)` (`isOrthonormalModeSet_volume_apertureBox3D`,
     `patternPower_eq_tsum_fourierProj3D_apertureBox3D`,
     `channelGainVec_eq_tsum_greenFourierCoeff_apertureBox3D`) and `(planarAperture2D L_x L_y,
     planarApertureMeasure L_x L_y)` (`isOrthonormalModeSet_planarApertureMeasure_modeBox3D`,
     `patternPower_eq_tsum_fourierProj3D_planarAperture2D`,
     `channelGainVec_eq_tsum_greenFourierCoeff_planarAperture2D`), plus $L^2$ regularity and
     Corollary 1 exactness of `freeSpaceGreen` for all off-plane receivers $r_z \neq 0$
     (`memLp_two_freeSpaceGreen_planarAperture2D`, `integrableOn_freeSpaceGreen_planarAperture2D`,
     `channelGainVec_freeSpaceGreen_eq_tsum_planarAperture2D`).

3. **Section III-B — WMMSE Equivalence, Probabilistic MSE, and Continuous Optimality**
   (`Papers.arxiv_2203_14264.WmmseEquivalence`, `Papers.arxiv_2203_14264.WmmseOptimality`):
   - **MSE, probabilistic derivation, and WMMSE objective (Lemma 2, Eqs. (17a)–(18))**: Detection
     MSE `userMSE`, WMMSE objective `wmmseObjective`, second-order expectation derivation
     $E_k = \mathbb{E}_{\mathbf{x},\mathbf{n}}[|\hat{x}_k - x_k|^2]$
     (`integral_norm_combiner_receivedSignal_sub_eq_userMSE`), and concrete instantiation on
     `TauCeti.Probability.properComplexGaussianMeasure` (`symbolNoiseMeasure`,
     `properComplexGaussian_userMSE_eq`).
   - **Weight/combiner updates and $\mathcal{P}_o \leftrightarrow \mathcal{P}_1$ equivalence
     (Eqs. (19)–(20))**: `optWeight` ($\rho_k^{\mathrm{opt}} = E_k^{-1}$), `totalCovMatrix`,
     `combinerMatrix`, `optCombiner`, `mmseCombiner`, Sherman–Morrison–Woodbury matrix inverse
     via `PaperLib.LinearAlgebra.Matrix.Woodbury` (`totalCovMatrix_inv_eq_sub_smul_outerProd`),
     $E_k^{\mathrm{min}} = (1 + \mathrm{SINR}_k)^{-1}$ (`userMSE_mmseCombiner_eq_inv_one_add_userSINR`),
     and `isOriginalSumRateOptimal_iff_isWmmseOptimal`.
   - **Continuous subproblem $\mathcal{P}_3$ and global optimality witnesses (Eqs. (21a)–(22))**:
     `patternSubObjG`, `wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le`,
     `isPatternSubproblemOptimal_iff_max_wmmseObjective`, sign-error counterexamples
     (`errata_p3_max_vs_min_counterexample`, continuous `errata_p3_planarAperture2D_counterexample`;
     see `## Formalization Notes` Item 2), and intended-domain global optimality witnesses on
     `(planarAperture2D 1 1, planarApertureMeasure 1 1)`
     (`exists_originalSumRateOptimal_planarAperture2D`, `exists_wmmseOptimal_planarAperture2D`,
     `exists_patternSubproblemOptimal_planarAperture2D`).

4. **Section III-B.3 & Section IV — QCQP Design ($\mathcal{P}_4, \mathcal{P}_5$), Lagrange
   Multipliers, Algorithm 1, and Simulation Setup** (`Papers.arxiv_2203_14264.PatternDesign`,
   `Papers.arxiv_2203_14264.LagrangeMultiplier`, `Papers.arxiv_2203_14264.Benchmarks`):
   - **Discrete QCQP formulation and Eq. (26) analysis (Eqs. (23a)–(26))**: `effChannelMode`,
     `discreteSubObjGHat`, `FourierVec`, `packFourierVec`, `unpackFourierVec`, `qcqpObjective`,
     `qcqpTotalPower`, `wmmseQcqpMatrix`, `optWmmseFourierVec`, `paperQcqpMatrix`,
     `optPaperFourierVec`, `qcqpLagrangian_optWmmseFourierVec_le`,
     `qcqpObjective_optWmmseFourierVec_le_of_kkt`, `errata_eq26_distinct_rho_counterexample`, and
     universal constrained suboptimality `errata_eq26_distinct_rho_constrained_counterexample` (see
     `## Formalization Notes` Item 3).
   - **Guarded Lagrange multiplier search and Algorithm 1 monotonicity (Eqs. (27)–(28), Algorithm
     1)**: Strictly positive feasibility set `feasibleMultiplierSet` ($\zeta > 0$, avoiding
     singular-matrix zero inversion at $\zeta = 0$ when $K < 3N_F$ via
     `zero_mem_nonneg_totalized_multiplierSet_of_not_isUnit` and agreeing with the $\zeta \ge 0$
     infimum whenever `wmmseQcqpMatrix N ρ H 0` is invertible via
     `optLagrangeMultiplier_eq_sInf_nonneg_of_isUnit`; see `## Formalization Notes` Item 6),
     `optLagrangeMultiplier`, $O(\zeta^{-2})$ decay `qcqpTotalPower_optWmmseFourierVec_le`,
     antitonicity and strict antitonicity (`qcqpTotalPower_optWmmseFourierVec_strictAntiOn`),
     continuity on $(0, \infty)$ (`continuousOn_optWmmseFourierVec`,
     `continuousOn_qcqpTotalPower_optWmmseFourierVec`), IVT KKT root existence and uniqueness
     (`exists_pos_kkt_multiplier_of_lt_power`), `reconstructOptPattern`,
     `wmmseObjective_le_of_printed_alternating_step`,
     `errata_alg1_printed_order_sumRate_decrease_counterexample`,
     `sumRate_le_of_alternating_step`, `sumRate_le_reconstructOptPattern_of_kkt`, and
     `exists_algorithm1_kkt_step_planarAperture2D` (see `## Formalization Notes` Item 5).
   - **Continuous benchmark and Section IV-A simulation setup**: Continuous $K = 2$-user,
     $N_F = 2$-mode witness (`exists_multiUser_multiMode_capMimo_witness`), exact Section IV-A
     $K = 8$-receiver, $N_F = 36$-mode setup on `planarAperture2D 0.5 0.5` with
     `planarApertureMeasure 0.5 0.5`, $N_F = 36$ mode orthonormality (`simModes_isOrthonormalModeSet`),
     $L^2$ regularity and Corollary 1 exactness of `freeSpaceGreen` at all 8 receivers
     (`memLp_two_simFreeSpaceGreen`, `simChannelGainVec_freeSpaceGreen_eq_tsum`), and
     mode-box notation comparison (`errata_modeBox_symm_card_neq_36`; see `## Formalization Notes` Item 4).

---

## Section-to-Module Mapping

| Module | Paper Section(s) (`CAP-MIMO-conference.tex`) | Description |
|:--- |:--- |:--- |
| `Papers.arxiv_2203_14264.SystemModel` | Section II (Eqs. (1)–(8)), Section IV-A (Eq. (29)) | 3D matrix/vector algebra, rank-1 Sylvester determinant identity, free-space dyadic Green tensor, signal decomposition, covariance $\mathbf{J}_k$, sum-rate capacity, $L^2$-guarded power constraint, and 2D/3D apertures |
| `Papers.arxiv_2203_14264.DyadicGreen` | Section II-A (Eq. (3)) | $C^2$ Fréchet spatial Hessian identity, closed-form dyadic Green formula, continuity off-aperture, $L^2$ and `IntegrableOn` regularity on compact apertures |
| `Papers.arxiv_2203_14264.FourierExpansion` | Section III-A (Lemma 1, Proposition 1, Eqs. (9)–(16)) | 1D Fourier basis, Parseval identity, boundary periodicity analysis, 3D Fourier basis, symmetric mode boxes ($N_F = (N_x+1)(N_y+1)(N_z+1)$), finite truncation, tail bounds, and convergence |
| `Papers.arxiv_2203_14264.ApertureFourier` | Section III-A (Corollaries 1–2, Eqs. (11)–(15)), Section IV-A | 2D Lebesgue surface measure `planarApertureMeasure`, `UnitAddTorus` $L^2$ orthonormality, Corollary 1 & Corollary 2 on `apertureBox3D` and `planarAperture2D`, and off-plane `freeSpaceGreen` $L^2$ Fourier series |
| `Papers.arxiv_2203_14264.WmmseEquivalence` | Section III-B (Lemma 2, Subsections III-B.1–III-B.3, Eqs. (17)–(22)) | Detection MSE, WMMSE surrogate $R_{\mathrm{sum}}'$, weight/combiner updates, $\mathcal{P}_o \leftrightarrow \mathcal{P}_1$ equivalence, and continuous pattern subproblem $\mathcal{P}_3$ |
| `Papers.arxiv_2203_14264.WmmseOptimality` | Section III-B (Eqs. (17)–(21)) | `PaperLib.LinearAlgebra.Matrix.Woodbury` inverse of $\mathbf{C}_k$, probabilistic MSE derivation on `TauCeti.Probability.properComplexGaussianMeasure`, continuous $\mathcal{P}_3$ refutation, and `planarAperture2D` global optimality witnesses |
| `Papers.arxiv_2203_14264.PatternDesign` | Section III-B.3 (Eqs. (23)–(26), (28)), Algorithm 1 | Discrete $\mathcal{P}_4$ and vectorized $\mathcal{P}_5$ QCQP equivalence, Lagrangian completing-the-square, KKT optimality, Eq. (26) discrepancy analysis, `reconstructOptPattern`, and Algorithm 1 sum-rate/surrogate monotonicity |
| `Papers.arxiv_2203_14264.LagrangeMultiplier` | Section III-B.3 (Eqs. (26)–(27)), Algorithm 1 | Guarded ($\zeta > 0$) Lagrange multiplier feasibility set, $O(\zeta^{-2})$ decay, antitonicity, continuity, IVT KKT root existence/uniqueness, constrained Eq. (26) counterexample, Algorithm 1 printed-order counterexample, and continuous step witness |
| `Papers.arxiv_2203_14264.Benchmarks` | Section IV, Section IV-A | Continuous $K = 2$-user, $N_F = 2$-mode CAP-MIMO witness, Section IV-A 8-receiver $N_F = 36$ free-space model on `planarAperture2D 0.5 0.5`, and mode-index notation comparison |

---
