# Multiple Packing: Lower and Upper Bounds (`arXiv:2211.04406`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yihan Zhang and Shashank Vatedka, *Multiple Packing: Lower and Upper Bounds* (`arXiv:2211.04406`), exported through [`Papers/arxiv-2211.04406.lean`](Papers/arxiv_2211_04406/).

## Source & Attribution

- **Title**: *Multiple Packing: Lower and Upper Bounds*
- **Author(s)**: Yihan Zhang, Shashank Vatedka
- **Copyright**: Copyright © 2022 Yihan Zhang, Shashank Vatedka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04406 (`arXiv:2211.04406v2`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, facts, theorems, and corollaries of `multipack-misc-journal.tex` (`arXiv:2211.04406`). Every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`s.

Seven discrepancies in the compiled source statements are documented in [Formalization Notes](#formalization-notes), each accompanied by a compiling counterexample on genuine Euclidean and probabilistic carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2211_04406/ErrataCounterexamples.lean) and a proved repaired statement in the corresponding module.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2211_04406` and are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `Metric.closedBall`, `Metric.sphere`, `Metric.closedSphericalCap`, `TauCeti.Probability.multivariateGaussian`, `TauCeti.Probability.uniformSphereMeasure`, `TauCeti.Probability.uniformBallMeasure`, `TauCeti.Probability.chiSquaredMeasure`, and `SimpleGraph.multicolorCliqueRamsey`).

| Paper section | Lean module | Key formalized results |
| :--- | :--- | :--- |
| §9 | [`Defs.lean`](Papers/arxiv_2211_04406/Defs.lean), [`Capacity.lean`](Papers/arxiv_2211_04406/Capacity.lean) | Bounded/unbounded standard and average-radius multiple packings, Chebyshev and average squared radii, `EReal` rates, finite-$L$ and large-$L$ capacities |
| §8 | [`Preliminaries.lean`](Papers/arxiv_2211_04406/Preliminaries.lean) | Gamma integral, Stirling asymptotics, unit ball volume asymptotics, Markov/Chebyshev inequalities, Cramér LDP, positive-definite Gaussian integral, matrix determinant lemma |
| §9.2–9.3 | [`RadiiAndReduction.lean`](Papers/arxiv_2211_04406/RadiiAndReduction.lean) | Centroid variance identity, Chebyshev vs. average radius, pairwise-distance and inner-product representations (Theorem 12), repaired ball-to-spherical reduction (Theorem 13) |
| §10 | [`RandomCoding.lean`](Papers/arxiv_2211_04406/RandomCoding.lean) | Finite-$n$ probabilistic expurgation and repaired random-coding capacity lower bounds (Theorem 14) |
| §11 | [`GaussianLowerBound.lean`](Papers/arxiv_2211_04406/GaussianLowerBound.lean) | $\chi^2(k)$ MGF and LDP tails, centering-matrix idempotent quadratic form, Gaussian-code lower bound (Theorem 15) |
| §12, §12.1 | [`NormalApproxConvolution.lean`](Papers/arxiv_2211_04406/NormalApproxConvolution.lean), [`BallNormalApprox.lean`](Papers/arxiv_2211_04406/BallNormalApprox.lean), [`SphericalNormalApprox.lean`](Papers/arxiv_2211_04406/SphericalNormalApprox.lean) | Convolution density ratio kernels, MolavianJazi–Laneman normal approximation (Lemma 20), spherical upper-tail normal approximation, Proof 1 of Theorem 18, Section 12 remarks |
| §12.2–12.3 | [`SphericalKhinchin.lean`](Papers/arxiv_2211_04406/SphericalKhinchin.lean) | Repaired spherical and ball Khintchine inequalities for $p \ge 2$ (Theorems 21 and 23), Archimedes ball-to-sphere moment identity (Theorem 22), Proof 2 of Theorem 18, ball-code sum upper-tail exponent |
| §12.4 | [`SphericalImproved.lean`](Papers/arxiv_2211_04406/SphericalImproved.lean) | Thin-shell normalization asymptotics (Lemma 24), Gallager's trick and determinant evaluation, improved spherical-code lower bound (Theorem 19) and large-$L$ gap (Remark after Theorem 19) |
| §13 | [`SpherePackingReduction.lean`](Papers/arxiv_2211_04406/SpherePackingReduction.lean) | Sphere-packing to multiple-packing reductions (Lemmas 25 and 30), Blachman and Minkowski sphere-packing bounds (Theorems 26 and 28), bounded and unbounded Blachman–Few bounds (Theorems 27, 29, 31, and 32) |
| §14.1 | [`PlotkinBound.lean`](Papers/arxiv_2211_04406/PlotkinBound.lean) | Repaired multicolor Ramsey bound for $N \ge 2$ (Theorem 34), Ramsey subcode extraction (Lemma 35), double-counting, repaired spherical-cap Plotkin bound for $0 < \alpha \le \pi/2$ (Theorem 33), zero-capacity threshold |
| §14.2 | [`EliasBassalygo.lean`](Papers/arxiv_2211_04406/EliasBassalygo.lean) | Asymptotic spherical cap covering (Lemma 36), bounded Elias–Bassalygo upper bound (Theorem 37), large-$L$ gap (Remark after Theorem 37), translation-averaging unbounded reduction and unbounded Elias–Bassalygo bound (Theorem 38) |
| §3.2 (Eq. (10)) | [`UnboundedPeriodicBound.lean`](Papers/arxiv_2211_04406/UnboundedPeriodicBound.lean) | Exact finite-$L$ unbounded average-radius lower bound via uniform cube sampling, orthogonal centering split, expurgation, and periodic $(A\sqrt{n})\mathbb{Z}^n$ tiling |
| §4 | [`LargeListCapacity.lean`](Papers/arxiv_2211_04406/LargeListCapacity.lean) | Bounded and unbounded large-$L$ list-decoding capacities and exponential list-size converses (Theorem 1, repaired Theorem 2, Theorem 3, and Theorem 4) |
| Errata & Non-vacuity | [`ErrataCounterexamples.lean`](Papers/arxiv_2211_04406/ErrataCounterexamples.lean) | Compiling counterexamples for all seven items in [Formalization Notes](#formalization-notes) and concrete intended-domain non-vacuity witnesses at $P = 4, N = 1, L = 3$ |

### Supporting Library Modules (`PaperLib`)

Four general, paper-independent library modules were added under `PaperLib/` to provide reusable textbook results:

- `PaperLib.Probability.LargeDeviations.ChiSquaredTail` — Cramér rate function, upper/lower tail LDP limits, and thin-shell asymptotics for $\chi^2(k)$.
- `PaperLib.Probability.Concentration.SphericalKhintchine` — König–Kwapień (2001) sharp Khintchine inequality for independent uniform spherical vectors ($n \ge 2, p \ge 2$).
- `PaperLib.Probability.Concentration.BallKhintchine` — Archimedes ball-to-sphere projection identity ($p > 0$) and sharp Khintchine inequality for independent uniform ball vectors ($n \ge 1, p \ge 2$).
- `PaperLib.Geometry.Sphere.AsymptoticCovering` — Spherical cap measure asymptotics, asymptotic cap covering bound, and Blachman (1962) greedy spherical packing lower bound.

## Formalization Notes

All references below are to the compiled LaTeX source `multipack-misc-journal.tex` of Yihan Zhang and Shashank Vatedka, *Multiple Packing: Lower and Upper Bounds* (`arXiv:2211.04406`). Every item below is accompanied by a compiling counterexample on genuine Euclidean and probabilistic carriers in `Papers/arxiv-2211.04406/ErrataCounterexamples.lean` and a proved repaired statement in the corresponding module, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Sign discrepancy in the summary formula for the Gaussian lower bound

- **Source location**: Section 3.1, Eq. (3) (`multipack-misc-journal.tex`, line 188) of `arXiv:2211.04406`.
- **Discrepancy**: Eq. (3) prints `+ 1` inside the bracket:
  $$\overline{C}_{L-1}(P, N) \ge \frac{1}{2}\left[\ln\frac{(L-1)P}{LN} + \frac{LN}{(L-1)P} + 1\right],$$
  whereas Theorem 15 (`multipack-misc-journal.tex`, line 1260) states `- 1`. At the Plotkin threshold $L = 2$, $P = 2$, $N = 1$, we have $\overline{C}_1(2, 1) = 0$ by the Elias–Bassalygo bound, while the printed `+ 1` expression evaluates to $1 > 0$.
- **Counterexample**: `Papers.arxiv_2211_04406.erratum_compare_lb_gaussian_counterexample` (`ErrataCounterexamples.lean`).
- **Repaired statement**: `Papers.arxiv_2211_04406.lb_gaussian` (`GaussianLowerBound.lean`), matching Theorem 15 with `- 1`.

---

### 2. Missing $N \le P$ condition in bounded large-$L$ average-radius capacity

- **Source location**: Section 4, Theorem 2 (`multipack-misc-journal.tex`, line 389) of `arXiv:2211.04406`.
- **Discrepancy**: Theorem 2 states $\overline{C}_{\mathrm{LD}}(P, N) = \frac{1}{2}\ln\frac{P}{N}$ "for any $P, N > 0$", omitting the assumption $N \le P$ (which is present in Theorem 1, line 368). When $0 < P < N$, we have $N > \frac{L-1}{L} P$ for every $L \ge 2$, so the Plotkin bound gives $\overline{C}_{L-1}(P, N) = 0$ for all $L \ge 2$ and hence $\overline{C}_{\mathrm{LD}}(P, N) = 0 \ne \frac{1}{2}\ln\frac{P}{N} < 0$.
- **Counterexample**: `Papers.arxiv_2211_04406.erratum_avgrad_listdec_cap_large_bdd_counterexample` (`ErrataCounterexamples.lean`) at $P = 1, N = 2$.
- **Repaired statements**: `Papers.arxiv_2211_04406.largeLBoundedAvgRadCapacity_eq` for $0 < N \le P$ and `Papers.arxiv_2211_04406.largeLBoundedAvgRadCapacity_eq_zero_of_lt` for $0 < P < N$ (`LargeListCapacity.lean`).

---

### 3. Noise parameter and finite-$n$ rate scaling in the ball-to-spherical reduction

- **Source location**: Section 9.3, Theorem 13 (`multipack-misc-journal.tex`, line 1113) of `arXiv:2211.04406`.
- **Discrepancy**:
  1. The theorem statement writes the reduced noise parameter as $\frac{nN}{N+1}$ rather than $\frac{nN}{n+1}$ (which is the formula derived in the proof at line 1145). When $N < n$, $\frac{nN}{N+1} > \frac{nN}{n+1}$ is strictly too large: for $n = 4, L = 2, P = 4, N = 1$, the augmented antipodal code fails to be $(4, 2, 1)$-list-decodable; moreover, at $n = 4, L = 2, P = 1, N = 1/2$, no code in $\mathbb{R}^5$ of positive rate can satisfy the printed noise parameter $4/3 > 1$.
  2. The theorem statement asserts that the augmented spherical code in $\mathbb{R}^{n+1}$ has the same finite-$n$ rate $R$ as the input ball code in $\mathbb{R}^n$, whereas appending one coordinate preserves cardinality $|\mathcal{C}'| = |\mathcal{C}|$ and therefore scales the finite-$n$ rate to $\frac{n}{n+1} R$ (which approaches $R$ asymptotically as $n \to \infty$). Even existentially over all spherical codes in $\mathbb{R}^{n+1}$ with the repaired noise $\frac{nN}{n+1}$, exact finite-$n$ rate preservation fails at $n = 1, P = 1, N = 9/10, L = 8$.
- **Counterexamples**: `erratum_reduction_noise_counterexample`, `erratum_reduction_noise_existential_counterexample`, `erratum_reduction_rate_counterexample`, and `erratum_reduction_rate_existential_counterexample` (`ErrataCounterexamples.lean`).
- **Repaired statements**: `Papers.arxiv_2211_04406.reduction_ball_to_spherical` and `Papers.arxiv_2211_04406.reduction_ball_to_spherical_avgRad` (`RadiiAndReduction.lean`), stating the exact noise $\frac{nN}{n+1}$ and preserved cardinality $|\mathcal{C}'| = |\mathcal{C}|$ (hence rate $\frac{n}{n+1} R$).

---

### 4. Reversed exponent inequalities in random coding with expurgation

- **Source location**: Section 10, Theorem 14 (`multipack-misc-journal.tex`, lines 1194–1195) of `arXiv:2211.04406`.
- **Discrepancy**: Although line 1192 describes $E(P, N, L)$ and $\overline{E}(P, N, L)$ as "lower bounds on the exponents", the displayed equations at lines 1194–1195 reverse the inequality signs to
  $$E(P, N, L) \ge \lim_{n \to \infty} -\frac{1}{n}\ln \Pr\bigl[\operatorname{rad}^2(\mathbf{x}_1, \dots, \mathbf{x}_L) \le nN\bigr]$$
  (and similarly for $\overline{E}$). With $\ge$, arbitrarily large values of $E$ satisfy the hypothesis even when the exponent limit is $0$ (for example, the Dirac distribution at $0$ with $P = 2, N = 3/2, L = 2$, where both capacities vanish).
- **Counterexample**: `Papers.arxiv_2211_04406.erratum_rand_cod_expurg_counterexample` (`ErrataCounterexamples.lean`).
- **Repaired statements**: `Papers.arxiv_2211_04406.rand_cod_expurg_boundedCapacity` and `Papers.arxiv_2211_04406.rand_cod_expurg_boundedAvgRadCapacity` (`RandomCoding.lean`), using the intended $\le$ exponent lower-bound hypotheses.

---

### 5. Exponent range $1 \le p < \infty$ in the spherical and ball Khintchine inequalities

- **Source location**: Sections 12.2 and 12.3, Theorem 21 (`multipack-misc-journal.tex`, line 1615) and Theorem 23 (`multipack-misc-journal.tex`, line 1708) of `arXiv:2211.04406`.
- **Discrepancy**: Both theorems state $1 \le p < \infty$ when quoting König and Kwapień (2001, Theorems 3 and 5). Those sharp upper bounds with Gaussian constants $C_{n,p}$ and $\widetilde{C}_{n,p}$ hold for $2 \le p < \infty$ (as used in the paper's proof, where $p = \alpha n \to \infty$) and fail for $1 \le p < 2$: at $p = 1, k = 1, \alpha = (1)$, for $n = 2$ on the unit sphere $\mathbb{E}\|\mathbf{x}\|_2 = 1 > \frac{\sqrt{\pi}}{2} = C_{2,1}$, and for $n = 1$ on the unit ball $\mathbb{E}\|\mathbf{x}\|_2 = \frac{1}{2} > \sqrt{\frac{2}{3\pi}} = \widetilde{C}_{1,1}$.
- **Counterexamples**: `Papers.arxiv_2211_04406.erratum_khinchin_spherical_p_one` and `Papers.arxiv_2211_04406.erratum_khinchin_ball_p_one` (`ErrataCounterexamples.lean`).
- **Repaired statements**: `Papers.arxiv_2211_04406.khinchin_spherical` and `Papers.arxiv_2211_04406.khinchin_ball` for $2 \le p$ (`SphericalKhinchin.lean`), proved from `PaperLib.Probability.Concentration.SphericalKhintchine` and `PaperLib.Probability.Concentration.BallKhintchine`.

---

### 6. Base case $N = 1$ in the multicolor Ramsey number upper bound

- **Source location**: Section 14.1, Theorem 34 (`multipack-misc-journal.tex`, lines 2021–2022) of `arXiv:2211.04406`.
- **Discrepancy**: The theorem states $R_N(M) \le 2^{N \cdot M^{N-1}}$ for all $N, M \in \mathbb{Z}_{\ge 1}$. For $N = 1$ color, $R_1(M) = M$, whereas $2^{1 \cdot M^0} = 2$, so the bound fails for every $M \ge 3$ (e.g., $R_1(3) = 3 > 2$).
- **Counterexample**: `Papers.arxiv_2211_04406.erratum_bound_ramsey_number_counterexample` (`ErrataCounterexamples.lean`) at $N = 1, M = 3$.
- **Repaired statement**: `Papers.arxiv_2211_04406.diagonalRamsey_le_two_pow` for $N \ge 2$ and $M \ge 1$ (`PlotkinBound.lean`).

---

### 7. Obtuse angular radius $\alpha \in (\pi/2, \pi)$ in the spherical-cap Plotkin bound

- **Source location**: Section 14.1, Theorem 33 (`multipack-misc-journal.tex`, line 2003) of `arXiv:2211.04406`.
- **Discrepancy**: Theorem 33 states $0 < \alpha < \pi$, whereas for obtuse angles $\alpha \in (\pi/2, \pi)$ a spherical cap of angular radius $\alpha$ on $\mathbb{S}^{n-1}(\sqrt{nP})$ contains an entire equatorial sphere of radius $\sqrt{nP}$ (larger than $\sqrt{nP} \sin\alpha$). At $\alpha = 3\pi/4$, $L = 2$, $P = 1$, $N = 1/3$, $\rho = 1/3$, the threshold $\frac{N}{P} = \frac{1}{3} \ge \frac{1}{2}\sin^2(3\pi/4)(1 + \rho)$ holds, yet the orthogonal code $\{\sqrt{n}\, e_{j+1} : 1 \le j \le n - 1\}$ lies on the cap around $e_0$, is $(1, 1/3, 1)$-list-decodable, and has unbounded size $n - 1$ as $n \to \infty$.
- **Counterexample**: `Papers.arxiv_2211_04406.erratum_plotkin_obtuse_alpha_counterexample` (`ErrataCounterexamples.lean`).
- **Repaired statements**: `Papers.arxiv_2211_04406.plotkin_bound_ballCap` and `Papers.arxiv_2211_04406.plotkin_bound_sphericalCap` for $0 < \alpha \le \pi/2$, together with the full-ball zero-capacity corollary `Papers.arxiv_2211_04406.plotkin_boundedCapacity_eq_zero` (`PlotkinBound.lean`).
