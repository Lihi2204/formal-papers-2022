# Spectral Radius of Biased Random Walks on Regular Trees (`arXiv:2207.06685v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document statement discrepancies in the compiled source `Spectral.tex` (`arXiv:2207.06685v1`, 2022-07-14). Each item is paired with a compiling counterexample on genuine graphs satisfying all standing paper assumptions in `Papers/arxiv_2207_06685/ErrataCounterexamples.lean` and an amended theorem proved in Lean under standard Lean axioms.

---

### 1. Submultiplicativity of Sphere Cardinalities (`Spectral.tex`, line 181)

- **Source text (`arXiv:2207.06685v1`, Section 1, line 181)**: For a general locally finite, connected, infinite rooted graph $(G, o)$ where $o$ has at least one neighbor and $M_n = |\partial B_G(n)|$, the text states: *"Since the sequence $\{M_n\}_{n=0}^\infty$ is submultiplicative, the limit $\mathrm{gr}(G)=\lim_{n\to\infty}\sqrt[n]{M_n}$ exists indeed."*
- **Note**: On a general locally finite, connected, infinite rooted graph, $\{M_n\}$ need not be submultiplicative ($M_{m+n} \le M_m M_n$). For example, attaching a root `none` via a single edge to the root of the $3$-regular tree `regularTreeGraph 3` yields a locally finite, connected, infinite graph with root degree $1$, $M_1 = 1$, and $M_2 = 3 > 1 = M_1^2$.
- **Counterexample**: `Papers.arxiv_2207_06685.plantedRegularTreeThree` and `Papers.arxiv_2207_06685.plantedRegularTreeThree_counterexample_submultiplicative` (`Papers/arxiv_2207_06685/ErrataCounterexamples.lean`).
- **Amended formalization**: `Papers.arxiv_2207_06685.graphGrowthRate` is defined via $\liminf_{n\to\infty} M_n^{1/n}$ as in line 180; on $d$-regular trees ($d \ge 2$), submultiplicativity and existence of the limit $d - 1$ are proved in `Papers.arxiv_2207_06685.ncard_metricSphere_mul_le_of_isTree_isRegularOfDegree`, `Papers.arxiv_2207_06685.tendsto_ncard_metricSphere_rpow_of_isTree_isRegularOfDegree`, and `Papers.arxiv_2207_06685.graphGrowthRate_of_isTree_isRegularOfDegree` (`Papers/arxiv_2207_06685/BiasedWalk.lean`).

---

### 2. Leading Constant in First-Return Asymptotic Eq. (1.2) (`Spectral.tex`, lines 204–209 & 295)

- **Source text (`arXiv:2207.06685v1`, Theorem 1.1, Eq. (1.2), lines 204–209 & Section 2, line 295)**:
  $$f^{(2n)}_\lambda(o, o) \sim \frac{1}{\sqrt{\pi}} \left(\frac{2\sqrt{(d - 1)\lambda}}{d - 1 + \lambda}\right)^{2n} n^{-3/2}.$$
- **Note**: Substituting the exact Catalan formula at line 292,
  $$f^{(2n)}_\lambda(o, o) = c_{n-1}\left(\frac{d-1}{d-1+\lambda}\right)^{n-1}\left(\frac{\lambda}{d-1+\lambda}\right)^n,$$
  together with $c_{n-1} \sim \frac{4^{n-1}}{\sqrt{\pi}\,n^{3/2}}$ produces an additional parameter factor $\frac{d - 1 + \lambda}{4(d - 1)}$ (which equals $\frac{3}{8}$ at $d = 3$, $\lambda = 1$, rather than $1$).
- **Counterexample**: `Papers.arxiv_2207_06685.regularTreeGraph_three_counterexample_firstReturn_prefactor` (`Papers/arxiv_2207_06685/ErrataCounterexamples.lean`), showing the ratio to the claimed expression converges to $\frac{3}{8} \ne 1$ on `regularTreeGraph 3` at $\lambda = 1$.
- **Amended formalization**: `Papers.arxiv_2207_06685.isEquivalent_firstReturnProb_biasedWalkKernel_two_mul` (`Papers/arxiv_2207_06685/RadialCatalan.lean`) proves
  $$f^{(2n)}_\lambda(o, o) \sim \frac{d - 1 + \lambda}{4(d - 1)\sqrt{\pi}} \left(\frac{2\sqrt{(d - 1)\lambda}}{d - 1 + \lambda}\right)^{2n} n^{-3/2}.$$

---

### 3. Leading Constant in Transient Return Asymptotic Eq. (1.3) (`Spectral.tex`, lines 215 & 413–420)

- **Source text (`arXiv:2207.06685v1`, Theorem 1.1, Eq. (1.3), line 215 & Section 2, lines 413–420)**: For $\lambda \in (0, d - 1)$,
  $$p^{(2n)}_\lambda(o, o) \sim \frac{(d - 1 - \lambda)^2}{16(\pi\lambda)^{1/2}(d - 1)^{3/2}}\,\rho_{\mathbb{T}_d}(\lambda)^{2n} n^{-3/2},$$
  derived at line 417 from $\left(\frac{c_1(\lambda)}{2\pi \rho(\lambda) c_2(\lambda)}\right)^{1/2} \rho(\lambda)^{2n} (2n)^{-3/2}$.
- **Note**: Theorem 5 of Bender (1974) uses $\left(\frac{u_0 c_2}{2\pi c_1}\right)^{1/2}$ (here $u_0 = \rho(\lambda)^{-1}$, so $c_2 / c_1$ rather than $c_1 / c_2$), and because $\mathbb{G}_\lambda(o, o \mid z)$ is an even function of $z$ with two symmetric dominant singularities at $\pm \rho(\lambda)^{-1}$, each contributing equally at even indices $2n$ (equivalently applying Bender's theorem to $w = z^2$), the total asymptotic acquires an additional factor of $2$. Together these change the prefactor from $\frac{(d - 1 - \lambda)^2}{16\sqrt{\pi\lambda}(d - 1)^{3/2}}$ to $\frac{(d - 1)(d - 1 + \lambda)}{(d - 1 - \lambda)^2 \sqrt{\pi}}$. At $d = 3$, $\lambda = 1$, the true prefactor is $\frac{6}{\sqrt{\pi}}$, whereas the source formula evaluates to $\frac{1}{32\sqrt{2\pi}}$.
- **Counterexample**: `Papers.arxiv_2207_06685.regularTreeGraph_three_counterexample_transProbPow_prefactor` (`Papers/arxiv_2207_06685/ErrataCounterexamples.lean`).
- **Amended formalization**: `Papers.arxiv_2207_06685.isEquivalent_transProbPow_biasedWalkKernel_two_mul_of_lt` (`Papers/arxiv_2207_06685/ReturnAsymptotics.lean`) proves
  $$p^{(2n)}_\lambda(o, o) \sim \frac{(d - 1)(d - 1 + \lambda)}{(d - 1 - \lambda)^2 \sqrt{\pi}}\,\rho_{\mathbb{T}_d}(\lambda)^{2n} n^{-3/2}$$
  for all $d \ge 2$ and $\lambda \in (0, d - 1)$.

---

### 4. Derivative Expression in Remark 1.3 (`Spectral.tex`, lines 239–244)

- **Source text (`arXiv:2207.06685v1`, Remark 1.3, lines 239–244)**: For $\lambda \in (0, d - 1)$,
  $$\rho'_{\mathbb{T}_d}(\lambda) = \frac{\sqrt{(d - 1)/\lambda}\,(d - 1 + \lambda)}{(d - 1 - \lambda)^2} > 0.$$
- **Note**: Differentiating $\rho_{\mathbb{T}_d}(\lambda) = \frac{2\sqrt{(d - 1)\lambda}}{d - 1 + \lambda}$ by the quotient rule gives $(d - 1 - \lambda)$ in the numerator and $(d - 1 + \lambda)^2$ in the denominator, rather than the reversed placement in lines 239–244. At $d = 3$, $\lambda = 1$, the true derivative is $\frac{\sqrt{2}}{9}$, whereas the displayed formula evaluates to $3\sqrt{2}$. (Positivity and strict monotonicity on $(0, d - 1)$ remain valid.)
- **Counterexample**: `Papers.arxiv_2207_06685.regularTreeGraph_three_counterexample_remark13_deriv` (`Papers/arxiv_2207_06685/ErrataCounterexamples.lean`).
- **Amended formalization**: `Papers.arxiv_2207_06685.hasDerivAt_rhoTree`, `Papers.arxiv_2207_06685.hasDerivAt_spectralRadius_biasedWalkKernel`, and `Papers.arxiv_2207_06685.strictMonoOn_spectralRadius_biasedWalkKernel` (`Papers/arxiv_2207_06685/MainTheorems.lean`).

## Source & Attribution

- **Title**: Spectral Radius of Biased Random Walks on Regular Trees
- **Author**: Song He (listed as He Song in arXiv metadata)
- **Copyright**: Copyright © 2022 Song He (retained by the author under the CC BY 4.0 license)
- **Source**: <https://arxiv.org/abs/2207.06685> (`arXiv:2207.06685v1`, 2022-07-14; compiled LaTeX source `Spectral.tex`, lines 65–445)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided as-is and without warranties of any kind (see Section 5 of the CC BY 4.0 license at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2207.06685v1`, translating its definitions, theorems, and proofs into Lean 4 (with statement discrepancies recorded and repaired as noted in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This directory formalizes Song He's paper *"Spectral Radius of Biased Random Walks on Regular Trees"* (`arXiv:2207.06685v1`) completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering every compiled definition, theorem, remark, and equation in Sections 1 and 2 of `Spectral.tex`.

Four statement discrepancies present in `arXiv:2207.06685v1` (`Spectral.tex` lines 181, 204–209 & 295, 215 & 413–420, and 239–244) are proved not holding as written on genuine rooted trees in `ErrataCounterexamples.lean` and formalized in their sharp, true form in `BiasedWalk.lean`, `RadialCatalan.lean`, `MainTheorems.lean`, and `ReturnAsymptotics.lean` (see `## Formalization Notes`).

All statements are verified on genuine graphs (`SimpleGraph`), countable Markov kernels (`ProbabilityTheory.Kernel`), path-space laws (`markovChainLaw`), Dyck paths (`DyckWord`), and canonical $d$-regular trees (`SimpleGraph.regularTreeGraph d`), with concrete joint verification on `SimpleGraph.regularTreeGraph 3` (`d = 3`) across transient ($\lambda = 1$), critical ($\lambda = 2$), and supercritical ($\lambda = 3$) regimes.

## Module Architecture

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers.arxiv_2207_06685.BiasedWalk` | Section 1: metric balls `metricBall`, spheres `metricSphere`, growth rate `graphGrowthRate`, biased conductances `biasedConductance`, Rayleigh monotonicity, Markov kernel `biasedWalkKernel`, Eq. (1.1), irreducibility, critical parameter `biasedCriticalParam` ($\ge 1$), and `regularTreeGraph 3` witness. |
| `Papers.arxiv_2207_06685.GreenSpectral` | Sections 1–2: directional/diagonal spectral radius `spectralRadiusAt` / `spectralRadius`, convergence radius `greenConvRadius`, Green functions `greenGenFun` / `greenGenFunReal`, Cauchy–Hadamard root test, irreducibility independence, first-return probabilities `firstReturnProb`, generating functions `firstReturnGenFun` / `firstReturnGenFunReal`, strong-Markov renewal equation, and recurrence spectral radius `1`. |
| `Papers.arxiv_2207_06685.CatalanSeries` | Section 2: Stirling asymptotics for $\binom{2n}{n} 4^{-n}$ and Catalan numbers $C_n 4^{-n}$, boundary Catalan sum $\sum C_k 4^{-k} = 2$, complex/real generating function Eq. (2.1), and central-binomial generating function $\sum \binom{2n}{n} x^n = (1 - 4x)^{-1/2}$. |
| `Papers.arxiv_2207_06685.RadialCatalan` | Section 2 (lines 248–296) & Theorem 1.1 (Eq. (1.2)): radial birth-and-death kernel `radialTreeWalkKernel`, path-law identity `map_dist_markovChainLaw_biasedWalkKernel`, parity vanishing for return and first-return probabilities, exact Catalan formula for $f_\lambda^{(2n)}(o, o)$ via bijection with `DyckWord`, and repaired first-return asymptotic Eq. (1.2). |
| `Papers.arxiv_2207_06685.MainTheorems` | Theorem 1.1 (critical parameter $\lambda_c(\mathbb{T}_d) = d - 1$ and spectral radius $\rho_{\mathbb{T}_d}(\lambda)$), Remarks 1.2–1.3 (continuity on $(0, \infty)$, repaired derivative `hasDerivAt_rhoTree` / `hasDerivAt_spectralRadius_biasedWalkKernel`, and strict monotonicity on $(0, d - 1]$); Section 2 (lines 297–411): closed-form Eq. (2.2) for $U_\lambda(o, o \mid z)$, return probability $\min(\lambda, d - 1)/(d - 1)$, closed-form Eq. (2.3) for $\mathbb{G}_\lambda(o, o \mid z)$, divergence outside $R_{\mathbb{G}}$, and Darboux parameterization (`rhoParamA`, `rhoParamB`, `darbouxPhi`, `darbouxPsi`). |
| `Papers.arxiv_2207_06685.ReturnAsymptotics` | Theorem 1.1 (`theorem_1_1`, Eq. (1.3)) & Section 2 (lines 352–359, 413–433): complex Darboux-parameter form `greenGenFun_biasedWalkKernel_eq_div_param_of_lt`; critical case ($\lambda = d - 1$) exact formula $p_{d-1}^{(2n)}(o, o) = \binom{2n}{n} 4^{-n} = \frac{(2n)!}{2^{2n}(n!)^2} \sim (\pi n)^{-1/2}$; transient case ($\lambda \in (0, d - 1)$) exact shifted-geometric subordination reduction and repaired asymptotic via Kesten's theorem; joint witness on `regularTreeGraph 3`. |
| `Papers.arxiv_2207_06685.ErrataCounterexamples` | Compiling counterexamples on `plantedRegularTreeThree` and `regularTreeGraph 3` refuting the four uncorrected assertions listed in `## Formalization Notes`. |
| `Papers.arxiv_2207_06685` | Umbrella module re-exporting all seven component modules. |
