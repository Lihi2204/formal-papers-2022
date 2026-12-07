# Improving Exploration Strategies in Large Dimensions and Rate of Convergence of Global Random Search Algorithms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jack Noonan and Anatoly Zhigljavsky**, *"Improving exploration strategies in large dimensions and rate of convergence of global random search algorithms"*, `arXiv:2208.11542v2` (`2022-08-24`).

## Formalization Notes

The notes below record six statement discrepancies identified in the compiled LaTeX source `global_random_search.tex` of Jack Noonan and Anatoly Zhigljavsky, *"Improving exploration strategies in large dimensions and rate of convergence of global random search algorithms"*, `arXiv:2208.11542v2` (`2022-08-24`). Each item below gives the compiled source location, a concise mathematical explanation, a compiling counterexample on the intended canonical carriers inside `namespace Papers.arxiv_2208_11542`, and the corresponding amended statement proved under standard Lean axioms.

---

### 1. Sublevel-to-Minimizer-Neighborhood Inclusion Requires Lower Semicontinuity on $\mathcal{X}$

- **Source location**: `global_random_search.tex`, Section 2.2 (lines 350–355 and 376–382).
- **Source statement**: Assuming $f_* = \inf_{x \in \mathcal{X}} f(x) > -\infty$, $\mathcal{X}_* = \{x_* \in \mathcal{X} : f(x_*) = f_*\}$ is nonempty and finite, and $f$ is continuous on $W(\delta_0) = \{x \in \mathcal{X} : f(x) - f_* \le \delta_0\}$ for some $\delta_0 > 0$, the text states that arrival of a sequence $(x_j)$ in $W(\delta)$ for every $\delta > 0$ is equivalent to arrival in $B_*(\varepsilon) = \bigcup_{x_* \in \mathcal{X}_*} B(x_*, \varepsilon)$ for every $\varepsilon > 0$.
- **Note**: Local continuity on $W(\delta_0)$ (or in a neighborhood of $\mathcal{X}_*$) suffices for $B_*(\varepsilon) \subseteq W(\delta)$ (`exists_minimizerBalls_subset_sublevelSet`), but does not prevent an infimizing sequence $(y_k) \subset \mathcal{X}$ from approaching $f_*$ near a point $z \in \mathcal{X} \setminus \mathcal{X}_*$ where $f$ jumps upward ($f(z) > f_* + \delta_0$). Note that $W(\delta_0)$ need not equal a metric neighborhood of $\mathcal{X}_*$ under local continuity alone: on $\mathcal{X} = [0, 1]^{10}$, setting $f(x) = \lVert x \rVert$ for $\lVert x \rVert \le 1/4$, $f(\mathbf{1}) = 1$, and $f(x) = \lVert x - \mathbf{1} \rVert$ otherwise gives $f_* = 0$, $\mathcal{X}_* = \{\mathbf{0}\}$, and continuity of $f$ at every point of $W(1/8)$, yet $y_j = (1 - \frac{1}{j+2})\mathbf{1} \in [0, 1]^{10}$ eventually enters $W(\delta)$ for every $\delta > 0$ while remaining at distance $> 1$ from $\mathcal{X}_*$.
- **Lean counterexample & repair** (`Papers/arxiv-2208.11542/CoveringAndGRS.lean`):
  - Counterexample: `counterexample_sublevelSet_not_subset_minimizerBalls`
  - Repaired converse and equivalence (under `LowerSemicontinuousOn f X` on nonempty compact `X`): `exists_sublevelSet_subset_minimizerBalls_of_lowerSemicontinuousOn`, `sublevelSet_visits_iff_minimizerBalls`.

---

### 2. Range $\frac{1}{2} \le \delta \le 1$ for the Orthant-Folded $\mathbf{3/4}$ Jensen Upper Bound on $C_\delta$

- **Source location**: `global_random_search.tex`, Section 4.1 (lines 909–910), referencing Section 3.2 (Equations `(3.8)`–`(3.10)`, lines 702–719; specifically Equation `(3.9)` at lines 713–715).
- **Source statement**: Section 4.1 states that the Jensen bounds of Section 3.2 continue to apply when $X_n$ is sampled uniformly in the $\delta$-cube $C_\delta = [\frac{1-\delta}{2}, \frac{1+\delta}{2}]^d$ simply by replacing $X \sim \mathrm{Unif}([0, 1]^d)$ with $X \sim \mathrm{Unif}(C_\delta)$.
- **Note**: The midpoint bound `(3.8)` (lines 708–710) at $\mathbf{1/2}$ and the average-intersection upper bound corresponding to `(3.10)` (lines 717–719; presented in the paper as an approximation and proved to be a general upper bound in `expectedCoverage_le_average_jensen`) extend to all $0 < \delta \le 1$, because $u \mapsto \mathbb{P}_{X \sim \mathrm{Unif}(C_\delta)}(\lVert u - X \rVert \le r)$ is symmetric and unimodal around $1/2$ in each coordinate. However, the refined bound `(3.9)` (lines 713–715) evaluates at the orthant center $\mathbf{3/4}$ by applying Jensen's inequality on $[\frac{1}{2}, 1]^d$. For $0 < \delta < \frac{1}{2}$, the point $\frac{3}{4}$ lies outside the support $[\frac{1-\delta}{2}, \frac{1+\delta}{2}]$ of $C_\delta$, so $u \mapsto \mathbb{P}_{X \sim \mathrm{Unif}(C_\delta)}(\lVert u - X \rVert \le r)$ is no longer concave on $[\frac{1}{2}, 1]^d$ (and can vanish identically at $U = \mathbf{3/4}$ while expected coverage on $[0, 1]^d$ is strictly positive for every $n \ge 1$, e.g. at $d = 50$, $\delta = \frac{2}{5}$, $r = \frac{3}{10}$). For $\frac{1}{2} \le \delta \le 1$, concavity of the anti-derivative of a step density on $[\frac{1}{2}, \frac{1+\delta}{2}]$ restores the $\mathbf{3/4}$ bound.
- **Lean counterexample & repair** (`Papers/arxiv-2208.11542/JensenBounds.lean`):
  - Counterexample (`0 < δ < 1 / 2`): `ballCubeProb_counterexample_eq_zero`, `counterexample_refined_jensen_lt_half`
  - Amended bounds: `expectedCoverage_deltaCube_le_naive_jensen` (`0 < δ`), `expectedCoverage_deltaCube_le_refined_jensen` (`1 / 2 ≤ δ`), `jensen_bounds_chain`.

---

### 3. Extraneous Factor of $4$ in the One-Dimensional Third Central Moment Equation `(5.5)`

- **Source location**: `global_random_search.tex`, Section 5, Equation `(5.5)` (lines 1160–1163).
- **Source statement**: For $\eta_{u,\delta} = (u - x)^2$ with $x \sim \mathrm{Unif}([\frac{1-\delta}{2}, \frac{1+\delta}{2}])$, Equation `(5.5)` writes
  $$\mu_u^{(3)} = \mathbb{E}\bigl[\eta_{u,\delta} - \mu_u^{(1)}\bigr]^3 = \frac{4\delta^4}{15}\left[\left(u - \frac{1}{2}\right)^2 + \frac{\delta^2}{252}\right].$$
- **Note**: Direct integration gives $\mu_u^{(3)} = \frac{\delta^4}{15}\bigl[(u - \frac{1}{2})^2 + \frac{\delta^2}{252}\bigr]$ without the factor of $4$; at $\delta = 1$ and $u = \frac{1}{2}$, $\mathbb{E}[((x - \frac{1}{2})^2 - \frac{1}{12})^3] = \frac{1}{3780}$ rather than $\frac{4}{3780} = \frac{1}{945}$. Notably, the immediately following $d$-dimensional sum in Equation `(5.6)` (lines 1185–1190) already omits the extraneous factor of $4$ and states the exact coefficient $\frac{\delta^4}{15}$.
- **Lean counterexample & repair** (`Papers/arxiv-2208.11542/BallCubeMoments.lean`):
  - Counterexample: `coordCentralMoment_three_one_half`, `counterexample_coordCentralMoment_three_paper_formula`
  - Amended formula (matching Equation `(5.6)` upon summing): `coordCentralMoment_three_eq`, `ballSqThirdCentralMoment_eq`.

---

### 4. Subscript $1$ vs. $d$ in the i.i.d. Standardized Cumulant Simplification

- **Source location**: `global_random_search.tex`, Section 5 (line 1234).
- **Source statement**: For $U = \mathbf{1/2}$ or $U = \mathbf{3/4}$, where the summands $(u_j - x_j)^2$ are i.i.d. with common cumulants $\gamma_\nu$, the text notes that $\lambda_{\nu,d}$ is independent of $d$ and writes $\lambda_{\nu,d} = \lambda_\nu = \gamma_\nu / \sigma_{d,\delta,U}^\nu$.
- **Note**: Since $\sigma_{d,\delta,U} = \sqrt{d}\,\sigma_{1,\delta,u}$ when $U = (u, \dots, u)$, substituting $\sum_{j=1}^d \gamma_{\nu,j} = d\,\gamma_\nu$ into $\lambda_{\nu,d} = \frac{d^{(\nu-2)/2}}{\sigma_{d,\delta,U}^\nu} \sum_{j=1}^d \gamma_{\nu,j}$ yields the dimension-free expression $\lambda_{\nu,d} = \gamma_\nu / \sigma_{1,\delta,u}^\nu$, whereas $\gamma_\nu / \sigma_{d,\delta,U}^\nu = d^{-\nu/2} \gamma_\nu / \sigma_{1,\delta,u}^\nu$ depends on $d$ and differs by a factor of $d^{\nu/2}$ for $d \ge 2$ and $\nu \ge 1$ (e.g. at $d = 10$, $\delta = 1$, $U = \mathbf{1/2}$, $\nu = 3$).
- **Lean counterexample & repair** (`Papers/arxiv-2208.11542/PetrovSeries.lean`):
  - Counterexample: `counterexample_petrovStdCumulant_iid_paper_formula`
  - Repaired i.i.d. formula and dimension invariance: `petrovStdCumulant_constVec`, `petrovStdCumulant_constVec_indep_of_dim`.

---

### 5. Pairwise Hamming Separation Bound on $\{\frac{1}{4}, \frac{3}{4}\}^d$ vs. the Binary Plotkin Bound

- **Source location**: `global_random_search.tex`, Section 6 (lines 1318–1320).
- **Source statement**: For $d > 20$ and $1 < n_{\max} < 2^d$, Section 6 proposes placing $x_1 = \mathbf{1/2}$ and choosing $x_2, \dots, x_{n_{\max}} \in \{\frac{1}{4}, \frac{3}{4}\}^d$ without replacement so that the pairwise Hamming distance between these cube vertices is at least $\lfloor d - \log_2(n_{\max} - 1) \rfloor + 1$.
- **Note**: Identifying $\{\frac{1}{4}, \frac{3}{4}\}^d \cong \{0, 1\}^d$ maps $x_2, \dots, x_{n_{\max}}$ to a binary code of size $M = n_{\max} - 1$ and minimum Hamming distance $k$. By the binary Plotkin bound, whenever $M \ge 2$ any such code satisfies $2 k (M - 1) \le d M$, i.e. $k \le \frac{d}{2} \cdot \frac{n_{\max} - 1}{n_{\max} - 2} < d$ for $n_{\max} \ge 4$, whereas $\lfloor d - \log_2(n_{\max} - 1) \rfloor + 1$ grows like $d - O(\log n_{\max})$. In particular, at $d = 21 > 20$ and $n_{\max} = 5 \in (1, 2^{21})$, the literal formula gives $\lfloor 21 - \log_2 4 \rfloor + 1 = 20$, while the Plotkin bound forbids any design with $k \ge 15$ ($2 \cdot 15 \cdot 3 = 90 > 84 = 21 \cdot 4$) and the $[21, 2, 14]$ binary simplex code achieves the sharp maximum $k = 14$. More generally, greedy sequential selection maintains pairwise Hamming distance $\ge k$ whenever the Gilbert–Varshamov sphere-covering condition $(n_{\max} - 2) \sum_{j=0}^{k-1} \binom{d}{j} < 2^d$ holds.
- **Lean counterexample & repair** (`Papers/arxiv-2208.11542/BetaAndDesigns.lean`):
  - Counterexample at $(d, n_{\max}) = (21, 5)$: `paperHammingBound_twentyOne_five`, `paperHammingBound_int_twentyOne_five`, `counterexample_paper_hamming_bound_d21_n5`
  - Sharp Plotkin upper bounds, $k = 14$ witness, and Gilbert–Varshamov nested existence: `plotkin_bound_nestedQuarterCubeDesign`, `plotkin_bound_nestedQuarterCubeDesign_even`, `plotkin_bound_nestedQuarterCubeDesign_odd`, `exists_nestedQuarterCubeDesign_d21_n5_k14`, `exists_extend_nestedQuarterCubeDesign`, `exists_nestedQuarterCubeDesign_gilbert_varshamov`.

---

### 6. Boundary Volume Truncation Threshold for $n_\gamma > n_\gamma^{\mathrm{as}}$ in Pure Random Search

- **Source location**: `global_random_search.tex`, Section 2.3 (line 552, referencing Equations `(2.4)`–`(2.6)`, lines 518–544).
- **Source statement**: With $\mathrm{vol}(\mathcal{X}) = 1$ and $B = B(x_*, \varepsilon)$, line 552 asserts that whenever boundary truncation forces $\mathrm{vol}(B(x_*, \varepsilon)) < \varepsilon^d V_d$, the true PRS sample threshold $n_\gamma = \lceil \ln \gamma / \ln(1 - \mathrm{vol}(B(x_*, \varepsilon))) \rceil$ is larger than the asymptotic threshold $n_\gamma^{\mathrm{as}} = -\ln \gamma / (\varepsilon^d V_d)$.
- **Note**: For $0 < p < 1$, $-\ln(1 - p) > p$, so passing from $\ln \gamma / \ln(1 - p)$ to the small-$p$ approximation $-\ln \gamma / p$ shifts the threshold upward and can outweigh a small boundary truncation. Indeed, $\ln \gamma / \ln(1 - p) > -\ln \gamma / u$ (for $u = \varepsilon^d V_d > 0$ and $\gamma \in (0, 1)$) holds if and only if $-\ln(1 - p) < u$, i.e. $p < 1 - e^{-u} < u$. On the unit-volume compact convex domain $\mathcal{X} = [0, 1] \subset \mathbb{R}^1$ with $x_* = \frac{7}{10} \in \mathcal{X}$, $\varepsilon = \frac{2}{5}$, and $\gamma = \frac{1}{100}$, the ball protrudes past $1$ so $\mathrm{vol}(B(x_*, \varepsilon)) = \frac{7}{10} < \frac{4}{5} = \varepsilon V_1$, yet $n_\gamma = \lceil \ln(0.01) / \ln(0.3) \rceil = 4 < 5.756\ldots = -\ln(0.01) / 0.8 = n_\gamma^{\mathrm{as}}$. The boundary comparison does hold unconditionally against the unapproximated interior threshold $\lceil \ln \gamma / \ln(1 - \varepsilon^d V_d) \rceil$ whenever $\varepsilon^d V_d < 1$, and against $n_\gamma^{\mathrm{as}}$ under the sharp condition $\mathrm{vol}(B(x_*, \varepsilon)) < 1 - e^{-\varepsilon^d V_d}$ (or $\le$ for $n_\gamma^{\mathrm{as}} \le n_\gamma$).
- **Lean counterexample & repair** (`Papers/arxiv-2208.11542/ConvergenceRates.lean`):
  - Counterexample on `EuclideanSpace.unitCube 1` (`x_star = constVec 1 (7 / 10)`, `ε = 2 / 5`, `γ = 1 / 100`): `counterexample_prsSampleThreshold_lt_asymptoticPrsThreshold`
  - Unconditional exact interior comparison (`ε ^ d * V_d < 1`) and repaired asymptotic comparison: `exactInteriorPrsThreshold_le_prsSampleThreshold`, `asymptoticPrsThreshold_le_prsSampleThreshold`, `asymptoticPrsThreshold_lt_prsSampleThreshold`.

## Source & Attribution

- **Title**: *Improving exploration strategies in large dimensions and rate of convergence of global random search algorithms*
- **Authors**: Jack Noonan and Anatoly Zhigljavsky
- **Copyright**: Copyright © 2022 Jack Noonan and Anatoly Zhigljavsky (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2208.11542 (`arXiv:2208.11542v2`, posted `2022-08-24`; LaTeX source preserved in `global_random_search.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed "as-is" and "as-available" without representations or warranties of any kind, as set out in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files (`Papers/arxiv-2208.11542.lean` and `Papers/arxiv-2208.11542/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2208.11542v2` by translating and formalizing its mathematical definitions, constructions, statements, and proofs in Lean 4 (including the statement clarifications and repairs documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, lemmas, theorems, asymptotic limits, and quantitative error bounds from the compiled LaTeX source `global_random_search.tex` (`arXiv:2208.11542v2`, lines 1–1445) are formalized inside `namespace Papers.arxiv_2208_11542` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero unproved conjecture or preprint hypotheses.

- **Empirical figures and numerical tables**: The 30 figure panels across 15 figure environments and 3 numerical tables (`Tables 1–3`) in compiled `arXiv:2208.11542v2` numerically illustrate the analytical bounds, ball–cube approximations, and high-dimensional concentration phenomena proved across Sections 1–6; the underlying mathematical formulas, inequalities, and limit theorems they illustrate are formalized directly in the modules below.
- **Statement clarifications and repairs**: Six statement discrepancies in `arXiv:2208.11542v2` are recorded in `## Formalization Notes`, each accompanied by a compiling genuine-carrier counterexample to the literal text and a proof of the sharp amended theorem under standard Lean axioms.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2208.11542/Defs.lean` | Sections 1–6 | Euclidean cubes (`deltaCube`, `upperHalfCube`, `quarterCubeVertices`) bridging `EuclideanSpace.unitCube`, weak coverings (`IsWeakCovering`), `EuclideanSpace.unitBallVolume`, `coveringRadius` (`Metric.fillDistance`), uniform laws (`lebesgueUniformOn`, `coordUniformMeasure` via `TauCeti.Probability.uniformMeasure`, `deltaCubeMeasure` bridging `EuclideanSpace.unitCubeMeasure`), `expectedCoverage`, and `ballCubeProb`. |
| `Papers/arxiv-2208.11542/CoveringAndGRS.lean` | Sections 1, 2.1–2.2 | Weak-covering characterization, Sukharev minimax lower bound and `L_∞` sharpness, sublevel-to-minimizer ball equivalence, Theorem 1 (general GRS convergence via conditional Borel–Cantelli), almost-sure and `L^p` record-value convergence, and dense mixture sampling. |
| `Papers/arxiv-2208.11542/ConvergenceRates.lean` | Section 2.3 & Section 3.1 | Pure random search (PRS) miss/hit probabilities, exact and logarithmic sample-size thresholds, sharp boundary comparison (Note #6), harmonic bounds for adaptive GRS, integral representations of expected coverage, and Lemma 1 (uniform Weibull limit on `TauCeti.Probability.weibullMeasure`, plus asymptotic covering quantiles). |
| `Papers/arxiv-2208.11542/JensenBounds.lean` | Section 3.2 & Section 4.1 | Conditional coverage identity, average-volume, naive center-point (`1 / 2`), and orthant-folded (`3 / 4`) Jensen bounds, strict improvement at `r = 1 / 2`, and sharp `1 / 2 ≤ δ` validity on `C_δ`. |
| `Papers/arxiv-2208.11542/DeltaEffect.lean` | Section 3.3 & Sections 4.1–4.2 | Enlarged-cube coverage bound on `C_δ`, `√d`-scale high-dimensional dichotomy (`C_δ → 1` vs. `[0, 1]^d → 0`), failure of asymptotic Weibull radius calibration on `[0, 1]^d` as `d → ∞`, weak-covering radius/sample-size superiority of `C_δ`, and `O(n / d)` ceiling for arbitrary deterministic `n`-point designs. |
| `Papers/arxiv-2208.11542/BallCubeMoments.lean` | Section 5, Eqs. `(5.1)–(5.8)` | Closed-form 1D and `d`-dimensional moments and cumulants of `‖U - X‖^2`, uniform `O(d^{-1 / 2})` Berry–Esseen normal approximation bounds for `ballCubeProb`, and definitions of `petrovStdCumulant`, `petrovPartitionSet`, `petrovPoly`, and `petrovExpansion`. |
| `Papers/arxiv-2208.11542/PetrovSeries.lean` | Section 5, Eq. `(5.8)` | Bijection between `petrovPartitionSet ν` and `Nat.Partition ν`, exact partition counts `p(0), ..., p(13)`, Euler's infinite-product generating function on `|x| < 1`, closed forms of `Q_{1, d}` and `Q_{2, d}`, Fourier transforms of Hermite–Gaussian derivatives, and dimension-invariance of i.i.d. standardized cumulants along `constVec d a`. |
| `Papers/arxiv-2208.11542/PetrovCramer.lean` | Section 5, Eq. `(5.8)` | Pushforward law `stdBallSqLaw`, `petrovBallCubeApprox` (`K = 0, 1`), uniform cumulant bounds, small-frequency sub-Gaussian modulus envelope, and van der Corput / Cramér non-lattice characteristic-function bounds. |
| `Papers/arxiv-2208.11542/PetrovSmoothing.lean` | Section 5, Eq. `(5.8)` | Uniform supremum and global Lipschitz bounds for `petrovExpansion d δ U K`, Fourier-side Chebyshev–Hermite terms `petrovFourierTerm`, and Fejér–Parseval convolution inequality on `[-T, T]`. |
| `Papers/arxiv-2208.11542/PetrovCumulantPoly.lean` | Section 5, Eq. `(5.8)` | `N`-term cumulant exponential polynomial Taylor remainder via the Bell moment-cumulant recurrence, rescaled coordinate characteristic identity, and Zone-1 (`|ξ| ≤ d^{1 / 6}`) exponential-to-polynomial expansion remainder. |
| `Papers/arxiv-2208.11542/PetrovEdgeworth.lean` | Section 5, Eq. `(5.8)` | Three-zone proof of Petrov's uniform `O(d^{-(K + 1) / 2})` and `o(d^{-K / 2})` Edgeworth expansion for all `K : ℕ`, uniform `O(d^{-1})` accuracy of the one-term Petrov ball–cube approximation on `[0, 1]^d`, and matching `Ω(d^{-1 / 2})` normal CLT lower bound along `constVec d a`. |
| `Papers/arxiv-2208.11542/BetaAndDesigns.lean` | Section 4.3 & Section 6 | Scaled symmetric `Beta(α, α)` (`ProbabilityTheory.fourParamBetaMeasure`) and arcsine product laws on `C_δ`, their exact coordinate moments and `√d`-scale high-dimensional coverage dichotomy, and nested exploration designs on `{1 / 4, 3 / 4}^d` (binary Plotkin upper bounds, `[21, 2, 14]` simplex-code witness, and greedy Gilbert–Varshamov nested extension). |
